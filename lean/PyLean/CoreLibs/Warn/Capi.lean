import PyLean.CoreLibs.Warn.WarnCall
import PyLean.CoreLibs.Warn.Filters
import PyLean.CoreLibs.Warn.Unawaited
import PyLean.UnicodeObj.CodecUtf8

/-!
The C API of Python/_warnings.c (CPython 3.15.2) and the helpers around it:
`_PyWarnings_BeforeFork` / `_PyWarnings_AfterFork` (:280-299), `get_source_line` (:1213-1296),
`warn_unicode` (:1381-1396), `_PyErr_WarnFormatV` (:1398-1413), `PyErr_WarnFormat` (:1415-1426),
`_PyErr_WarnFormat` (:1428-1439), `PyErr_ResourceWarning` (:1441-1453), `PyErr_WarnEx`
(:1456-1466), `PyErr_WarnExplicitObject` (:1480-1501),
`PyErr_WarnExplicit` (:1503-1533), `PyErr_WarnExplicitFormat` (:1535-1577),
`_PyErr_WarnUnawaitedAgenMethod` (:1579-1591) and `_PyErr_WarnUnawaitedCoroutine` (:1594-1643).

Scope:
* `do_warn` and `warn_explicit` are the models of `WarnCall.lean` and `Model.lean`; a C caller has
  no frame of its own, so the stack `setup_context` walks starts at the Python frame running when
  the C function is called. A category pointer is `none` (`NULL`) or an object id; nothing here
  checks that it is a Warning subclass (`category(message)` and the filters' `issubclass` are the
  callbacks of those models).
* A C string is a list of bytes (no NUL). `PyUnicode_FromString` is strict UTF-8
  (`UnicodeObj.utf8Decode`); `PyUnicode_DecodeFSDefault` is the interpreter's filesystem codec, a
  callback that can fail.
* `PyUnicode_FromFormatV` (Objects/unicodeobject.c:3169-3180, with `unicode_from_format`
  :3115-3167 and `unicode_fromformat_arg` :2698-3113) is modelled for the conversions the C
  callers here use, without width or precision: `%%`, `%s` (`unicode_fromformat_write_utf8`,
  UTF-8 with the `replace` handler, :2622-2661), `%d` (a C `int`), `%U`, `%S` and `%R` (`str()` /
  `repr()`, callbacks that can raise).
* `source` is `none` (`NULL` or `None`, which `warn_explicit` turns into `NULL`, :839-841) or an
  object id; the result records the `source` `WarningMessage` got when the warning was shown
  through `_showwarnmsg` (`call_show_warning`, :774-777).
* `PyErr_FormatUnraisable` (Python/errors.c:1672-1760) passes the exception and its formatted
  `err_msg` (`None` when formatting failed, :1709-1713) to `sys.unraisablehook`, modelled as a
  record that cannot fail.
* `get_source_line`'s `importlib._bootstrap_external._bless_my_loader(module_globals)`
  (Lib/importlib/_bootstrap_external.py:618-668) is a callback that can raise; it gives the loader,
  modelled as its `get_source` attribute as `PyObject_GetOptionalAttr` finds it.
-/

namespace PyLean.CoreLibs.Warn

open PyLean

/-! ## fork -/

/-- `_PyWarnings_BeforeFork`, :286-291: whether the forking thread `t` owns the lock
(`_PyRecursiveMutex_IsLockedByCurrentThread`, Python/lock.c:395-399), saved in
`warnings_lock_held_at_fork`. -/
def cBeforeFork (t : Nat) (l : LockSt) : Bool := decide (l.owner = some t)

/-- `_PyWarnings_AfterFork`, :293-298, in the child, where `t` is the only thread:
`_PyRecursiveMutex_at_fork_reinit(&st->lock, held)` (Python/lock.c:462-472: locked by `t` with the
level kept when `held`, else all zero), then `warnings_lock_held_at_fork = false`. -/
def cAfterFork (held : Bool) (t : Nat) (l : LockSt) : LockSt × Bool :=
  (if held then ⟨some t, l.level⟩ else ⟨none, 0⟩, false)

/-- The child's lock after `os.fork()` from thread `t` (`PyOS_BeforeFork` runs
`_PyWarnings_BeforeFork`, Modules/posixmodule.c:704-713; `PyOS_AfterFork_Child` runs
`_PyWarnings_AfterFork`, :785). -/
def forkChild (t : Nat) (l : LockSt) : LockSt := (cAfterFork (cBeforeFork t l) t l).1

/-! ## `str.splitlines()` -/

/-- `STRINGLIB(splitlines)` with `keepends == 0`, Objects/stringlib/split.h:336-388: scan to the
next line break (`BLOOM_LINEBREAK`, the `Unaw.isLB` characters), read `\r\n` as one break, append
the line without it; a last line with no break is appended too. `cur` is the line read so far. -/
def splitNoEnds : List Char → List Char → List (List Char)
  | [], cur => if cur.isEmpty then [] else [cur]
  | '\r' :: '\n' :: cs, cur => cur :: splitNoEnds cs []
  | c :: cs, cur => if Unaw.isLB c then cur :: splitNoEnds cs [] else splitNoEnds cs (cur ++ [c])

/-! ## `get_source_line` -/

/-- An object used as a module name: `None`, a str, or another object (an id). -/
inductive NmO where
  | none
  | str (s : String)
  | obj (k : Nat)
  deriving DecidableEq

/-- What `get_source(name)` returns: `None`, a str (or str subclass), or another object (its `%T`
name). -/
inductive SrcO where
  | none
  | str (s : String)
  | obj (tp : String)

/-- `PyDict_GetItemRef(module_globals, key)`: missing, the value, or an error (a stored key's
`__eq__` raising). -/
inductive DLook (α : Type) where
  | missing
  | val (a : α)
  | raises (e : PyExc)

structure GsEnv where
  hier : Hier
  /-- `_bless_my_loader(module_globals)`; the loader is its `get_source` attribute -/
  bless : Py (AttrR (NmO → Py SrcO))
  /-- `module_globals['__spec__']`, as its `name` attribute (`None` has none) -/
  spec : DLook (AttrR NmO)
  /-- `module_globals['__name__']` -/
  name : DLook NmO

/-- `PyObject_GetOptionalAttr`: an error whose class is under `AttributeError` is cleared. -/
def optAttr {α : Type} (H : Hier) : AttrR α → Py (Option α)
  | .found a => .ok (some a)
  | .missing => .ok none
  | .raises e => if isA H e "AttributeError" then .ok none else .error e

def mustBeStr (tp : String) : PyExc := .typeError s!"must be str, not {tp}"

/-- The module name, :1229-1254: `__spec__.name` unless the lookup finds nothing or `None`, then
`__name__`; `.ok none` is `NULL` with no error (no `__name__`). -/
def cModName (G : GsEnv) : Py (Option NmO) :=
  -- :1231-1234
  match G.spec with
  | .raises e => .error e
  | sp =>
    -- :1236-1246
    let fromSpec : Py (Option NmO) := match sp with
      | .val s => (optAttr G.hier s).map (fun r => match r with
          | some .none => none
          | r => r)
      | _ => .ok none
    match fromSpec with
    | .error e => .error e
    | .ok (some n) => .ok (some n)
    | .ok none =>
      -- :1247-1254
      match G.name with
      | .val n => .ok (some n)
      | .missing => .ok none
      | .raises e => .error e

/-- `get_source_line(interp, module_globals, lineno)`, :1213-1296: `.ok none` is `NULL` with no
error. -/
def cGetSourceLine (G : GsEnv) (lineno : Int) : Py (Option String) :=
  -- :1223-1227
  match G.bless with
  | .error e => .error e
  | .ok loader =>
  match cModName G with
  | .error e => .error e
  | .ok none => .ok none
  | .ok (some mn) =>
  -- :1257-1262: the lookup's return value is ignored, so an error it leaves set is returned
  match optAttr G.hier loader with
  | .error e => .error e
  | .ok none => .ok none
  | .ok (some getSource) =>
  -- :1264-1274: an `ImportError` (or subclass) is cleared
  match getSource mn with
  | .error e => if isA G.hier e "ImportError" then .ok none else .error e
  -- :1275-1278
  | .ok .none => .ok none
  -- :1281-1285: `PyUnicode_Splitlines` refuses a non-str (`_PyUnicode_EnsureUnicode`)
  | .ok (.obj tp) => .error (mustBeStr tp)
  | .ok (.str src) =>
    let ls := splitNoEnds src.toList []
    -- :1288-1291
    if lineno < 1 ∨ lineno > ls.length then .ok none
    else .ok (some (String.ofList (ls.getD (lineno - 1).toNat [])))

/-! ## Building messages -/

/-- `PyUnicode_FromString(s)`: strict UTF-8 (`unicode_decode_utf8`). -/
def fromCStr (b : List Nat) : Py String :=
  (UnicodeObj.utf8Decode b .strict).map UnicodeObj.toLeanString

/-- One piece of a format string: literal bytes (no `%`), or a conversion and its argument. -/
inductive FPiece where
  | lit (b : List Nat)
  | pct
  | s (b : List Nat)
  | d (v : Int)
  | U (s : String)
  | S (r : Py String)
  | R (r : Py String)

/-- The bytes of the format string a piece contributes that can be non-ASCII (a conversion
specifier is ASCII). -/
def FPiece.lits : FPiece → List Nat
  | .lit b => b
  | _ => []

def hex2 (b : Nat) : String :=
  let h := fun (n : Nat) => if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)
  String.ofList [h (b / 16 % 16), h (b % 16)]

def nonAsciiErr (b : Nat) : PyExc :=
  .valueError s!"PyUnicode_FromFormatV() expects an ASCII-encoded format string, got a non-ASCII byte: 0x{hex2 b}"

/-- A literal piece from ASCII text. -/
def litS (s : String) : FPiece := .lit (s.toList.map Char.toNat)

/-- One step of the loop of `unicode_from_format` (Objects/unicodeobject.c:3139-3160): a literal
run is written as ASCII (:3145-3159), a `%` goes to `unicode_fromformat_arg` (:3140-3144), whose
cases are, in Objects/unicodeobject.c: `%%` :2710-2715; `%d` the `case 'd'` block :2835-2921
(`sprintf("%d")` of a C `int`, no width or precision); `%s` :2946-2960 (`unicode_fromformat_write_utf8`,
:2622-2661); `%U` :2962-2970; `%S` :3001-3015 (`PyObject_Str`, whose failure returns `NULL`);
`%R` :3017-3031 (`PyObject_Repr`, likewise). -/
def fmtStep : FPiece → Py String
  | .lit b => .ok (String.ofList (b.map Char.ofNat))
  | .pct => .ok "%"
  | .s b => (UnicodeObj.utf8Decode b .replace).map UnicodeObj.toLeanString
  | .d v => .ok (toString v)
  | .U s => .ok s
  | .S r => r
  | .R r => r

def fmtLoop : List FPiece → String → Py String
  | [], acc => .ok acc
  | p :: ps, acc =>
    match fmtStep p with
    | .error e => .error e
    | .ok t => fmtLoop ps (acc ++ t)

/-- `PyUnicode_FromFormatV`, Objects/unicodeobject.c:3169-3180, and `unicode_from_format`,
:3115-3167: the whole format string must be ASCII (checked before any argument is read,
:3128-3137), then the loop (:3139-3160). -/
def fromFormat (ps : List FPiece) : Py String :=
  match (ps.flatMap FPiece.lits).find? (fun b => decide (128 ≤ b)) with
  | some b => .error (nonAsciiErr b)
  | none => fmtLoop ps ""

/-! ## The `do_warn` family -/

/-- What a C API call leaves: the `warn` result, and the `source` `WarningMessage` got if the
warning was shown through `_showwarnmsg`. -/
structure CRes where
  w : WRes
  src : Option (Option Nat)

def withSrc (E : Env) (src : Option Nat) (r : WRes) : CRes :=
  ⟨r, if isShown r.out && !cFallback E then some src else none⟩

/-- A failure before any warning code runs. -/
def errC (K : WCfg) (e : PyExc) : CRes := ⟨⟨.error e, none, onceReg K.once, none⟩, none⟩

/-- `do_warn(message, category, stack_level, source, NULL)`, :1146-1170, for a str message:
`setup_context` with no prefixes (:1015-1116), then `warn_explicit` with no `sourceline`. -/
def cDoWarn (W : WEnv) (E : Env) (K : WCfg) (fs : List Item) (ver : Int)
    (text : String) (cat : Nat) (s : Int) (src : Option Nat) : CRes :=
  withSrc E src (finish ((cSetup W s none).map (fun x => (cat, x))) W (.str text .own)
    (fun call reg => cWarnExplicit E K fs ver call reg) (onceReg K.once))

/-- `warn_unicode(category, message, stack_level, source)`, :1381-1396: `NULL` is
`RuntimeWarning` (`rw`). -/
def warnUnicode (rw : Nat) (W : WEnv) (E : Env) (K : WCfg) (fs : List Item) (ver : Int)
    (cat : Option Nat) (text : String) (s : Int) (src : Option Nat) : CRes :=
  let category := match cat with
    | none => rw
    | some k => k
  cDoWarn W E K fs ver text category s src

/-- `_PyErr_WarnFormatV(source, category, stack_level, format, vargs)`, :1398-1413. -/
def warnFormatV (rw : Nat) (W : WEnv) (E : Env) (K : WCfg) (fs : List Item) (ver : Int)
    (src : Option Nat) (cat : Option Nat) (s : Int) (ps : List FPiece) : CRes :=
  match fromFormat ps with
  | .error e => errC K e
  | .ok m => warnUnicode rw W E K fs ver cat m s src

/-- `PyErr_WarnFormat(category, stack_level, format, ...)`, :1415-1426. -/
def pyErrWarnFormat (rw : Nat) (W : WEnv) (E : Env) (K : WCfg) (fs : List Item) (ver : Int)
    (cat : Option Nat) (s : Int) (ps : List FPiece) : CRes :=
  warnFormatV rw W E K fs ver none cat s ps

/-- `_PyErr_WarnFormat(source, category, stack_level, format, ...)`, :1428-1439. -/
def privWarnFormat (rw : Nat) (W : WEnv) (E : Env) (K : WCfg) (fs : List Item) (ver : Int)
    (src : Option Nat) (cat : Option Nat) (s : Int) (ps : List FPiece) : CRes :=
  warnFormatV rw W E K fs ver src cat s ps

/-- `PyErr_ResourceWarning(source, stack_level, format, ...)`, :1441-1453: category
`ResourceWarning` (`resw`). -/
def pyErrResourceWarning (rw resw : Nat) (W : WEnv) (E : Env) (K : WCfg) (fs : List Item) (ver : Int)
    (src : Option Nat) (s : Int) (ps : List FPiece) : CRes :=
  warnFormatV rw W E K fs ver src (some resw) s ps

/-- `PyErr_WarnEx(category, text, stack_level)`, :1456-1466. -/
def pyErrWarnEx (rw : Nat) (W : WEnv) (E : Env) (K : WCfg) (fs : List Item) (ver : Int)
    (cat : Option Nat) (text : List Nat) (s : Int) : CRes :=
  match fromCStr text with
  | .error e => errC K e
  | .ok m => warnUnicode rw W E K fs ver cat m s none

/-! ## The `warn_explicit` family -/

/-- The result of an explicit call: the `warn_explicit` result, and the `source` `WarningMessage`
got (always `None` here). -/
structure XRes where
  r : Res
  src : Option (Option Nat)

def errX (K : WCfg) (e : PyExc) : XRes := ⟨⟨.error e, none, onceReg K.once⟩, none⟩

/-- The message of an explicit call: a str, or a Warning instance (its class and `str()`). -/
inductive XMsg where
  | str (s : String)
  | warn (cls : Nat) (text : String)

/-- The call `warn_explicit` gets: for a str message `message = category(message)`
(`mk category`), for a Warning instance its class is the category (:822-833). -/
def callX (mk : Nat → Py Unit) (cat : Nat) (m : XMsg) (fn : String) (ln : Int) (mod : ModArg) : Call :=
  match m with
  | .str t => ⟨t, cat, fn, .int ln, mod, mk cat, .none, .ok (), false, .own⟩
  | .warn k t => ⟨t, k, fn, .int ln, mod, .ok (), .none, .ok (), true, .own⟩

/-- `PyErr_WarnExplicitObject(category, message, filename, lineno, module, registry)`,
:1480-1501: `NULL` category is `RuntimeWarning`; `module` `NULL` is `.omitted`, `registry` `NULL`
is `.none` (both mean no registry to `warn_explicit`, :848). -/
def pyErrWarnExplicitObject (rw : Nat) (E : Env) (K : WCfg) (fs : List Item) (ver : Int)
    (mk : Nat → Py Unit) (cat : Option Nat) (m : XMsg) (filename : String) (lineno : Int)
    (module : ModArg) (reg : RegArg) : XRes :=
  let category := match cat with
    | none => rw
    | some k => k
  let r := cWarnExplicit E K fs ver (callX mk category m filename lineno module) reg
  ⟨r, if isShown r.out && !cFallback E then some none else none⟩

/-- `PyErr_WarnExplicit(category, text, filename_str, lineno, module_str, registry)`,
:1503-1533: the message, then the filename (`fsDec`), then the module are decoded. -/
def pyErrWarnExplicit (rw : Nat) (E : Env) (K : WCfg) (fs : List Item) (ver : Int)
    (mk : Nat → Py Unit) (fsDec : List Nat → Py String) (cat : Option Nat) (text : List Nat)
    (filename : List Nat) (lineno : Int) (module : Option (List Nat)) (reg : RegArg) : XRes :=
  match fromCStr text with
  | .error e => errX K e
  | .ok msg =>
  match fsDec filename with
  | .error e => errX K e
  | .ok fn =>
  let modR : Py ModArg := match module with
    | none => .ok .omitted
    | some b => (fromCStr b).map ModArg.some
  match modR with
  | .error e => errX K e
  | .ok mod => pyErrWarnExplicitObject rw E K fs ver mk cat (.str msg) fn lineno mod reg

/-- What `PyObject_CallOneArg(NULL, message)` does: the call dereferences the `NULL` callable
(`_PyObject_VectorcallTstate`, Include/internal/pycore_call.h); measured on 3.15.2 as SIGSEGV. -/
def segvNullCategory : PyExc := .named "SIGSEGV" "PyObject_CallOneArg(NULL, message)"

/-- `PyErr_WarnExplicitFormat(category, filename_str, lineno, module_str, registry, format,
...)`, :1535-1577: the filename, the module, then the message; the category is passed as it is
to `warn_explicit` (:1562-1563). There a `NULL` category is first used by
`PyObject_CallOneArg(category, message)` (:830), after the two checks before it: `module == None`
(:812-813; never here, `module` is a str or `NULL`, :1549-1553) and the registry type check
(:815-818), so a registry that is neither a dict nor `None` raises `TypeError` and any other dies
in the call. -/
def pyErrWarnExplicitFormat (E : Env) (K : WCfg) (fs : List Item) (ver : Int)
    (mk : Nat → Py Unit) (fsDec : List Nat → Py String) (cat : Option Nat) (filename : List Nat)
    (lineno : Int) (module : Option (List Nat)) (reg : RegArg) (ps : List FPiece) : XRes :=
  -- :1543-1548
  match fsDec filename with
  | .error e => errX K e
  | .ok fn =>
  -- :1549-1553
  let modR : Py ModArg := match module with
    | none => .ok .omitted
    | some b => (fromCStr b).map ModArg.some
  match modR with
  | .error e => errX K e
  | .ok mod =>
  -- :1555-1557
  match fromFormat ps with
  | .error e => errX K e
  | .ok msg =>
  match cat with
  | none =>
    -- warn_explicit :815-818, then :830
    match reg with
    | .obj | .mapping _ => errX K regTypeErr
    | .none | .dict _ => errX K segvNullCategory
  | some k =>
    -- :1558-1569
    let r := cWarnExplicit E K fs ver (callX mk k (.str msg) fn lineno mod) reg
    ⟨r, if isShown r.out && !cFallback E then some none else none⟩

/-! ## Unawaited coroutines -/

/-- One call of `sys.unraisablehook`: the exception and `err_msg` (`None` when formatting it
failed). -/
structure Unr where
  exc : PyExc
  msg : Option String
  deriving DecidableEq

/-- `PyErr_FormatUnraisable(pfx ++ "%R", obj)`. -/
def unr (pfx : String) (objRepr : Py String) (e : PyExc) : Unr :=
  ⟨e, match objRepr with
    | .ok r => some (pfx ++ r)
    | .error _ => none⟩

def agenPfx : String := "Exception ignored while finalizing async generator "
def coroPfx : String := "Exception ignored while finalizing coroutine "

/-- `_PyErr_WarnUnawaitedAgenMethod(agen, method)`, :1579-1591: the pending exception is saved
and restored around `_PyErr_WarnFormat(agen, RuntimeWarning, 1, "coroutine method %R of %R was
never awaited", method, agen->ag_qualname)`; its failure goes to the unraisable hook.
`methodRepr` and `qualRepr` are `repr()` of the two (callbacks), `agenRepr` that of `agen`. -/
def cUnawaitedAgen (rw : Nat) (W : WEnv) (E : Env) (K : WCfg) (fs : List Item) (ver : Int)
    (agen : Nat) (methodRepr qualRepr agenRepr : Py String) (pending : Option PyExc) :
    CRes × List Unr × Option PyExc :=
  -- :1582
  let exc := pending
  -- :1583-1585
  let r := privWarnFormat rw W E K fs ver (some agen) (some rw) 1
    [litS "coroutine method ", .R methodRepr, litS " of ", .R qualRepr, litS " was never awaited"]
  -- :1586-1589
  let us := match r.w.out with
    | .error e => [unr agenPfx agenRepr e]
    | .ok _ => []
  -- :1590
  (r, us, exc)

/-- `_PyErr_WarnUnawaitedCoroutine(coro)`, :1594-1643: `warnings._warn_unawaited_coroutine`
looked up with `GET_WARNINGS_ATTR(interp, _warn_unawaited_coroutine, 1)` (`fnAttr`, after the
import `E.importW`) and called (`call`); `warned` when it returns or raises a `RuntimeWarning`
(or subclass); any error goes to the unraisable hook; without `warned`, the fallback
`_PyErr_WarnFormat(coro, RuntimeWarning, 1, "coroutine '%S' was never awaited", cr_qualname)`,
whose failure goes to the hook too. `qualStr` is `str()` of `cr_qualname`, `coroRepr` `repr()`
of the coroutine. The result is the fallback's outcome (if it ran) and the hook calls. -/
def cUnawaitedCoro (rw : Nat) (W : WEnv) (E : Env) (K : WCfg) (fs : List Item) (ver : Int)
    (coro : Nat) (fnAttr : AttrR Unit) (call : Py Unit) (qualStr coroRepr : Py String) :
    Option CRes × List Unr :=
  -- :1619-1627
  let (warned, err) : Bool × Option PyExc :=
    match getWarningsAttr E.hier true E.importW true fnAttr with
    | .error e => (false, some e)
    | .ok none => (false, none)
    | .ok (some ()) =>
      match call with
      | .ok () => (true, none)
      | .error e => (isA E.hier e "RuntimeWarning", some e)
  -- :1629-1632
  let us1 := match err with
    | some e => [unr coroPfx coroRepr e]
    | none => []
  -- :1634-1642
  if warned then (none, us1)
  else
    let r := privWarnFormat rw W E K fs ver (some coro) (some rw) 1
      [litS "coroutine '", .S qualStr, litS "' was never awaited"]
    (some r, us1 ++ match r.w.out with
      | .error e => [unr coroPfx coroRepr e]
      | .ok _ => [])

end PyLean.CoreLibs.Warn

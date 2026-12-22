import PyLean.TextLibs.ReSre
import PyLean.UnicodeObj.Ctype

/-!
The object protocol of `Modules/_sre/sre.c`, CPython 3.15.2: `repr`, `hash` and comparison of
pattern objects, `groupindex`, `_sre.compile`, the `Match` getters and `repr`, and the case helpers
of the module. Same scope as `TextLibs/ReSre.lean`.
-/

namespace PyLean.TextLibs.Re.Sre

open PyLean PyLean.TextLibs.Re

/-! ### `pattern_repr` -/

/-- A C `int` as the `unsigned int` that `%x` prints and `&`/`&= ~` act on. -/
def u32 (x : Int) : Nat := (x % 2 ^ 32).toNat

/-- The flag loop of `pattern_repr`, `Modules/_sre/sre.c:1552-1565`: the names found and the bits
left. -/
def flagItems (flags : Nat) : List String × Nat :=
  flagNames.foldl (fun acc x =>
    if acc.2 &&& x.2 ≠ 0 then (acc.1 ++ [x.1], acc.2 &&& (2 ^ 32 - 1 - x.2)) else acc) ([], flags)

/-- `pattern_repr`, `Modules/_sre/sre.c:1520-1598`. `rep` is `repr(self->pattern)`
(`PyObject_Repr` through `%R`, which may raise), cut to 200 characters by `%.200R`. -/
def patternRepr (p : PatO) (rep : Py (List Nat)) : Py (List Nat) := do
  let fl := u32 p.flags
  let fl := if p.isbytes = 0 ∧ fl &&& (4 ||| 32 ||| 256) = 32 then fl &&& (2 ^ 32 - 1 - 32) else fl
  let (names, rest) := flagItems fl
  let items := if rest ≠ 0 then names ++ ["0x" ++ hexOf rest] else names
  let shown := (← rep).take 200
  if items.isEmpty then return asciiNats "re.compile(" ++ shown ++ asciiNats ")"
  else return asciiNats "re.compile(" ++ shown ++ asciiNats ", " ++
    asciiNats (String.intercalate "|" items) ++ asciiNats ")"

/-- `repr` of the pattern objects the tests use: `None`, `str` (and a subclass that keeps
`str.__repr__`), `bytes` (likewise), `bytearray`. -/
def reprOf : Option SObj → Py (List Nat)
  | none => .ok (asciiNats "None")
  | some (.str cs _ _) => .ok (PyLean.UnicodeObj.unicodeRepr cs)
  | some (.buf bs .other _ "bytearray") => .ok (asciiNats "bytearray(" ++ bytesRepr bs ++ asciiNats ")")
  | some (.buf bs _ _ _) => .ok (bytesRepr bs)
  | some (.badbuf ..) | some (.other _) => .error (.named "Harness" "repr")

/-! ### `groupindex` -/

/-- What `p.groupindex` returns: a new empty `dict`, or a `mappingproxy` over the pattern's own
`dict` (its identity and items). -/
inductive GIView where
  | newEmpty
  | proxy (dict : Nat) (items : List (List Nat × Int))
  deriving Repr, DecidableEq

/-- `pattern_groupindex`, `Modules/_sre/sre.c:1604-1610`. -/
def patternGroupindex (p : PatO) : GIView :=
  match p.groupindex with
  | none => .newEmpty
  | some (d, items) => .proxy d items

/-! ### `pattern_hash` and `pattern_richcompare` -/

/-- `a ^ b` on `Py_hash_t` (64-bit two's complement). -/
def xor64 (a b : Int) : Int :=
  let r : Nat := (a % 2 ^ 64).toNat ^^^ (b % 2 ^ 64).toNat
  if r ≥ 2 ^ 63 then (r : Int) - 2 ^ 64 else r

/-- The code as the bytes `Py_HashBuffer` reads: each `SRE_CODE` little-endian. -/
def codeBytes (c : Array Nat) : List Nat :=
  c.toList.flatMap fun w => [w % 256, w / 256 % 256, w / 65536 % 256, w / 16777216 % 256]

/-- `pattern_hash`, `Modules/_sre/sre.c:3089-3111`. `hp` is `PyObject_Hash(self->pattern)` (it may
raise) and `hb` is `Py_HashBuffer`, a function of the bytes. -/
def patternHash (hb : List Nat → Int) (p : PatO) (hp : Py Int) : Py Int := do
  let h ← hp
  let h := xor64 h (hb (codeBytes p.code))
  let h := xor64 h p.flags
  let h := xor64 h p.isbytes
  let h := xor64 h p.code.size
  return if h = -1 then -2 else h

inductive CmpOp where
  | lt | le | eq | ne | gt | ge
  deriving Repr, DecidableEq

/-- The right operand: a pattern object, or an object of another type. -/
inductive Other where
  | pat (q : PatO)
  | other
  deriving Repr, Inhabited

/-- `pattern_richcompare`, `Modules/_sre/sre.c:3114-3160`: `none` is `NotImplemented`. `peq` is
`PyObject_RichCompareBool(left->pattern, right->pattern, Py_EQ)` (identity first, then `__eq__`,
which may raise). -/
def patternRichcompare (a : PatO) (b : Other) (op : CmpOp) (peq : Py Bool) : Py (Option Bool) :=
  if op ≠ .eq ∧ op ≠ .ne then .ok none
  else match b with
    | .other => .ok none
    | .pat q =>
      if a.id = q.id then .ok (some (op = .eq))
      else do
        let cmp := a.flags = q.flags ∧ a.isbytes = q.isbytes ∧ a.code.size = q.code.size
        let cmp := cmp ∧ a.code = q.code
        let cmp ← if cmp then peq else pure false
        return some (if op = .ne then !cmp else cmp)

/-! ### `_sre.compile` -/

/-- An item of the `code` list: an `int` or another object. -/
inductive CodeItem where
  | int (v : Int)
  | other (cls : String)
  deriving Repr, Inhabited, DecidableEq

/-- `PyLong_AsUnsignedLong` (`Objects/longobject.c:757-804`) then the `SRE_CODE` narrowing,
`Modules/_sre/sre.c:1654-1666`. -/
def codeWord : CodeItem → Py Nat
  | .int v =>
    if v < 0 then .error (.overflowError "can't convert negative value to unsigned int")
    else if v ≥ 2 ^ 64 then .error (.overflowError "Python int too large to convert to C unsigned long")
    else if v ≥ 2 ^ 32 then .error (.overflowError "regular expression code size limit exceeded")
    else .ok v.toNat
  | .other _ => .error (.typeError "an integer is required")

/-- An argument that clinic type-checks: the value, or the `tp_name` of a wrong type. -/
abbrev Typed (α : Type) := Except String α

/-- `_PyArg_BadArgument` (`Python/getargs.c`): `None` for `Py_None`, else `tp_name`. -/
def badArg (what expected cls : String) : PyExc :=
  .typeError ("compile() " ++ what ++ " must be " ++ expected ++ ", not " ++
    (if cls = "NoneType" then "None" else cls))

/-- `_sre.compile`, its clinic wrapper (`Modules/_sre/clinic/sre.c.h`: `flags` by `PyLong_AsInt`,
the `list` check of `code`, `groups` as `Py_ssize_t`, the `dict` and `tuple` checks) and
`_sre_compile_impl`, `Modules/_sre/sre.c:1627-1710`. `groupindex` is the dict's identity and items. -/
def sreCompile (id : Nat) (pattern : Option SObj) (flags : IArg) (code : Typed (List CodeItem))
    (groups : IArg) (groupindex : Typed (Nat × List (List Nat × Int))) (indexgroup : Typed (List IGItem)) :
    Py PatO := do
  let flags ← intArg flags
  let code ← match code with
    | .ok c => pure c
    | .error cls => throw (badArg "argument 'code'" "list" cls)
  let groups ← ssizeArg groups
  let gi ← match groupindex with
    | .ok d => pure d
    | .error cls => throw (badArg "argument 'groupindex'" "dict" cls)
  let ig ← match indexgroup with
    | .ok t => pure t
    | .error cls => throw (badArg "argument 'indexgroup'" "tuple" cls)
  let words ← code.mapM codeWord
  let isbytes ← match pattern with
    | none => pure (-1 : Int)
    | some o => do
      let g ← getstring o
      pure (if g.isbytes then 1 else 0)
  let gi' := if gi.2.isEmpty then none else some gi
  let ig' := if gi.2.isEmpty ∨ ig.isEmpty then none else some ig
  validate words.toArray groups
  return ⟨id, pattern, flags, words.toArray, groups.toNat, gi', ig', isbytes⟩

/-! ### Match getters -/

/-- `match_lastindex_get`, `Modules/_sre/sre.c:2675-2681`: `none` is `None`. -/
def matchLastindex (m : MObj) : Option Int :=
  if m.lastindex ≥ 0 then some m.lastindex else none

/-- `match_lastgroup_get`, `Modules/_sre/sre.c:2684-2696`: the `indexgroup` item, or `None`. -/
def matchLastgroup (m : MObj) : IGItem :=
  match m.pat.indexgroup with
  | some ig =>
    if 0 ≤ m.lastindex ∧ m.lastindex < ig.length then ig.getD m.lastindex.toNat none else none
  | none => none

/-- `_pair`, `Modules/_sre/sre.c:2574-2587`: `PyLong_FromSsize_t(i1)`, then `PyLong_FromSsize_t(i2)`
(each `NULL` only when allocation fails, which is out of the model), then the 2-tuple
`(i1, i2)` (`_PyTuple_FromPairSteal`). -/
def pair (i1 i2 : Int) : Int × Int := (i1, i2)

/-- `match_regs`, `Modules/_sre/sre.c:2614-2636`: a tuple of `self->groups` items, item `index`
being `_pair(self->mark[index*2], self->mark[index*2+1])` (`:2624-2631`); `MObj.mark` holds those
two marks as its `index`th pair. -/
def matchRegs (m : MObj) : List (Int × Int) := m.mark.map fun x => pair x.1 x.2

/-- `match_regs_get`, `Modules/_sre/sre.c:2699-2706`, with `match_regs` (`:2614-2636`): the cached
tuple, or a new one that is cached (`:2633`). The flag says whether the tuple is the cached object. -/
def matchRegsGet (m : MObj) : (List (Int × Int) × Bool) × MObj :=
  match m.regs with
  | some r => ((r, true), m)
  | none => ((matchRegs m, false), { m with regs := some (matchRegs m) })

/-- `match_repr`, `Modules/_sre/sre.c:2709-2722`: `re.Match` is `Py_TYPE(self)->tp_name`;
`group0` is `match_getslice_by_index(self, 0, None)` and `%.50R` its `repr` cut to 50. -/
def matchRepr (m : MObj) : Py (List Nat) := do
  let g ← getsliceByIndex m 0
  let rep : List Nat := match g with
    | some ⟨.str cs _ _, _⟩ => PyLean.UnicodeObj.unicodeRepr cs
    | some ⟨.buf bs _ _ _, _⟩ => bytesRepr bs
    | some ⟨.badbuf .., _⟩ | some ⟨.other _, _⟩ => []
    | none => asciiNats "None"
  let (a, b) := m.mark.getD 0 (-1, -1)
  return asciiNats "<re.Match object; span=(" ++ decNats a ++ asciiNats ", " ++ decNats b ++
    asciiNats "), match=" ++ rep.take 50 ++ asciiNats ">"

/-! ### `match_getitem` -/

/-- What `m[key]` is given. `index` is an object that `PyIndex_Check` accepts (`int`, `bool`, a class
with `__index__`; its `__index__` may raise or return a non-`int`); the others are not. `str` is a
`str` key, `other` a hashable object that equals no key, `raises` a key on which
`PyDict_GetItemWithError` raises (an unhashable object, or a `__hash__` that raises). A `groupindex`
value is an `int` (what `re` and the difftest pass to `_sre.compile`); a non-`int` value (`:2350`) is
out of the model. -/
inductive GKey where
  | index (a : IArg)
  | str (s : List Nat)
  | other
  | raises (e : PyExc)

/-- `PyNumber_AsSsize_t(item, NULL)`, `Objects/abstract.c:1467-1515`: `_PyNumber_Index`, then an
`int` outside `Py_ssize_t` clipped to its sign's bound (`:1495-1503`). -/
def numberAsSsizeClip (a : IArg) : Py Int := do
  let v ← numberIndex a
  return if v < PY_SSIZE_T_MIN then PY_SSIZE_T_MIN else if v > PY_SSIZE_T_MAX then PY_SSIZE_T_MAX else v

/-- `match_getindex`, `Modules/_sre/sre.c:2333-2366`, for a non-`NULL` index: `__index__` when
`PyIndex_Check` (`:2342-2343`), else `-1` unless `groupindex` holds the key as an `int`
(`:2345-2353`, `PyLong_AsSsize_t` raising `OverflowError`); a pending error is returned as is, else
`IndexError` out of `[0, groups)` (`:2355-2361`). `self->groups` is `m.mark.length`. -/
def matchGetindexO (m : MObj) (k : GKey) : Py Nat := do
  let i : Int ← match k with
    | .index a => numberAsSsizeClip a
    | k =>
      match m.pat.groupindex with
      | none => pure (-1)
      | some (_, items) =>
        match k with
        | .str s =>
          match items.lookup s with
          | some v => asSsize v
          | none => pure (-1)
        | .raises e => throw e
        | _ => pure (-1)
  if i < 0 ∨ i ≥ m.mark.length then throw (.indexError "no such group")
  return i.toNat

/-- `match_getitem`, `Modules/_sre/sre.c:2439-2444`, through `match_getslice` (`:2368-2378`):
`none` is the default `Py_None`. -/
def matchGetitem (m : MObj) (k : GKey) : Py (Option Val) := do
  getsliceByIndex m (← matchGetindexO m k)

/-! ### The Unicode case helpers -/

/-- `(unsigned int)character`. -/
def cUint (c : Int) : Nat := (c % 2 ^ 32).toNat

/-- An `unsigned int` returned as a C `int`. -/
def cInt (u : Nat) : Int := if u ≥ 2 ^ 31 then (u : Int) - 2 ^ 32 else u

/-- `sre_lower_unicode`, `Modules/_sre/sre.c:173-176`: `Py_UNICODE_TOLOWER`. -/
def sreLowerUnicode (ch : Nat) : Nat := PyLean.UnicodeObj.toLowercase ch

/-- `sre_upper_unicode`, `Modules/_sre/sre.c:178-181`: `Py_UNICODE_TOUPPER`. -/
def sreUpperUnicode (ch : Nat) : Nat := PyLean.UnicodeObj.toUppercase ch

/-- `_sre_unicode_iscased_impl`, `Modules/_sre/sre.c:450-455`, after `PyLong_AsInt`. -/
def unicodeIscased (character : Int) : Bool :=
  let ch := cUint character
  ch != sreLowerUnicode ch || ch != sreUpperUnicode ch

/-- `_sre_unicode_tolower_impl`, `Modules/_sre/sre.c:481-485`, after `PyLong_AsInt`. -/
def unicodeTolower (character : Int) : Int := cInt (sreLowerUnicode (cUint character))

/-- `_sre.unicode_iscased(x)` and `_sre.unicode_tolower(x)` with their clinic wrappers
(`PyLong_AsInt`; `Modules/_sre/clinic/sre.c.h:83-100`, `:147-167`). -/
def unicodeIscasedF (a : IArg) : Py Bool := do return unicodeIscased (← intArg a)
def unicodeTolowerF (a : IArg) : Py Int := do return unicodeTolower (← intArg a)

/-- `_sre.ascii_iscased`/`_sre.ascii_tolower` (`Modules/_sre/sre.c:434-439`, `:466-470`), the
ASCII twins. -/
def asciiIscased (character : Int) : Bool :=
  let ch := cUint character
  decide (ch < 128) && isLetter ch
def asciiTolower (character : Int) : Int := cInt (if cUint character < 128 then lowerAscii (cUint character) else cUint character)

end PyLean.TextLibs.Re.Sre

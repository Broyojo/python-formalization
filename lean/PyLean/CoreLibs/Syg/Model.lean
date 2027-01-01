import PyLean.CoreLibs.Cwx.Model
import PyLean.CoreLibs.Gta.Model
import PyLean.Binary64.Model

/-! Settings of the interpreter and questions about an object, as sys gives them. Python/sysmodule.c:924-1054, 1299-1415, 1605-1619, 1833-2033, 3519-3581, 4729-4752, CPython 3.15.2, as it is written -/

namespace PyLean.CoreLibs.Syg
open PyLean.CoreLibs.Flp (T cs)
open PyLean.CoreLibs.Cwx (Err)
open PyLean.CoreLibs.Gta (cutUtf8)
open PyLean.Binary64 (F64)

/-- What these functions read and write: interp->ceval.recursion_limit; py_recursion_limit and py_recursion_remaining of this thread and of the others; coroutine_origin_tracking_depth; the flags for dlopen(); long_state.max_str_digits; config.int_max_str_digits; gil->interval in
microseconds; the items of struct sequences, `none` for NULL. S is the rest. -/
structure St (O S : Type) where
  limit : Int
  thread : Int × Int
  others : List (Int × Int)
  origin : Int
  dlopen : Int
  maxDigits : Int
  configDigits : Int
  interval : Nat
  items : O → List (Option O)
  out : S
/-- What is outside. An answer comes with the state after it where it can run Python code. -/
structure World (O S : Type) where
  /-- the str 'utf-8' that the interpreter keeps -/
  utf8 : O
  nothing : O
  /-- config->filesystem_encoding, config->filesystem_errors -/
  fsEncoding : T
  fsErrors : T
  /-- PyUnicode_FromWideChar(); _PyUnicode_InternImmortal(), _PyUnicode_InternMortal() -/
  str : T → S → Except Err O × S
  internImmortal : O → S → O × S
  intern : O → S → O × S
  /-- PyUnicode_CheckExact(); the field state.interned of a str; PyUnstable_IsImmortal(); ob_refcnt; tp_name of the type -/
  exactStr : O → Bool
  interned : O → S → Nat
  immortal : O → S → Int
  refcnt : O → S → Nat
  typeName : O → T
  /-- PyLong_FromLong() -/
  int : Int → S → Except Err O × S
  /-- PySys_GetAttr('flags'), PyStructSequence_New() for sys.flags, _PySys_SetAttr('flags', value) -/
  flags : S → Except Err O × S
  newFlags : S → Except Err O × S
  setFlags : O → S → Except Err Unit × S
  /-- how many fields sys.flags has -/
  nflags : Nat
  /-- PyType_Ready(type(o)); _PyObject_LookupSpecial(o, '__sizeof__'), `none` when there is none; the call; PyLong_AsSsize_t() -/
  ready : O → S → Except Err Unit × S
  sizeof : O → S → Except Err (Option O) × S
  call : O → S → Except Err O × S
  ssize : O → S → Except Err Int × S
  /-- The type of o is `type`, and o is no heap type; _PyType_PreHeaderSize(type(o)) -/
  staticType : O → Bool
  preHeader : O → Nat
  isTypeError : Err → Bool
  /-- PyArg_ParseTupleAndKeywords(args, kwds, format, kwlist, &o, &dflt), entry getargs-kw-format: what it stores in o and in dflt, which stays NULL (`none`) when this argument is left out -/
  parse : O → Option O → T → List T → S → Except Err (O × Option O) × S

section
variable {O S : Type} (W : World O S)
abbrev R (A O S : Type) := Except Err A × St O S
def St.with (s : St O S) (x : S) : St O S := { s with out := x }
/-- get_utf8_unicode() (:924-931), sys_getdefaultencoding_impl() (:933-944) -/
def utf8_ (s : St O S) : R O O S := (.ok W.utf8, s)
def defaultEncoding_ (s : St O S) : R O O S := utf8_ W s
/-- sys_getfilesystemencoding_impl() (:946-969), sys_getfilesystemencodeerrors_impl() (:971-989) -/
def wide_ (t : T) (s : St O S) : R O O S := match W.str t s.out with
  | (.error e, x) => (.error e, s.with x)
  | (.ok u, x) => let r := W.internImmortal u x; (.ok r.1, s.with r.2)
def fsEncoding_ (s : St O S) : R O O S := if W.fsEncoding = cs "utf-8" then utf8_ W s else wide_ W W.fsEncoding s
def fsErrors_ (s : St O S) : R O O S := wide_ W W.fsErrors s
/-- sys_intern_impl() (:991-1019) -/
def intern_ (o : O) (s : St O S) : R O O S :=
  if W.exactStr o = true then let r := W.intern o s.out; (.ok r.1, s.with r.2)
  else (.error ("TypeError", cs "can't intern " ++ cutUtf8 400 (W.typeName o)), s)
/-- sys__is_interned_impl() (:1022-1036), sys__is_immortal_impl() (:1038-1054), sys_getrefcount_impl() (:2014-2033) -/
def isInterned_ (o : O) (s : St O S) : Nat := W.interned o s.out
def isImmortal_ (o : O) (s : St O S) : Int := W.immortal o s.out
def refcount_ (o : O) (s : St O S) : Nat := W.refcnt o s.out
/-- sys_setswitchinterval_impl() (:1297-1325); `none`: the double does not fit into an unsigned long, for which C gives no answer. -/
def million : F64 := F64.ofBits 0x412e848000000000
def millionth : F64 := F64.ofBits 0x3eb0c6f7a0b5ed8d
def setSwitch_ (interval : F64) (s : St O S) : Option (R O O S) :=
  if F64.le interval (F64.zero false) = true then some (.error ("ValueError", cs "switch interval must be strictly positive"), s) else
  let v := F64.mul million interval
  if v.isFinite = true ∧ v.truncInt < 2 ^ 64 then some (.ok W.nothing, { s with interval := v.truncInt.toNat }) else none
/-- sys_getswitchinterval_impl() (:1328-1339) -/
def getSwitch_ (s : St O S) : F64 := F64.mul millionth (F64.ofInt s.interval)
/-- sys_setrecursionlimit_impl() (:1341-1379) with Py_SetRecursionLimit() (Python/ceval.c:18-31), and sys_getrecursionlimit_impl() (:1604-1619) -/
def setLimit_ (new : Int) (s : St O S) : R O O S :=
  if new < 1 then (.error ("ValueError", cs "recursion limit must be greater or equal than 1"), s) else
  let depth := s.thread.1 - s.thread.2
  if depth ≥ new then (.error ("RecursionError", cs "cannot set the recursion limit to " ++ Cwx.int new ++ cs " at the recursion depth " ++ Cwx.int depth ++ cs ": the limit is too low"), s) else
  let move (p : Int × Int) : Int × Int := let depth := p.1 - p.2; (new, new - depth)
  (.ok W.nothing, { s with limit := new, thread := move s.thread, others := s.others.map move })
def getLimit_ (s : St O S) : Int := s.limit
/-- sys_set_coroutine_origin_tracking_depth_impl() (:1381-1402) with _PyEval_SetCoroutineOriginTrackingDepth() (Python/ceval.c:2551-2561), sys_get_coroutine_origin_tracking_depth_impl() (:1404-1415) -/
def setOrigin_ (depth : Int) (s : St O S) : R O O S :=
  if depth < 0 then (.error ("ValueError", cs "depth must be >= 0"), s) else (.ok W.nothing, { s with origin := depth })
def getOrigin_ (s : St O S) : Int := s.origin
/-- sys_setdlopenflags_impl() (:1828-1851), sys_getdlopenflags_impl() (:1854-1869) -/
def setDlopen_ (new : Int) (s : St O S) : R O O S := (.ok W.nothing, { s with dlopen := new })
def getDlopen_ (s : St O S) : Int := s.dlopen
/-- sys_get_int_max_str_digits_impl() (:1895-1909) -/
def getDigits_ (s : St O S) : Int := s.maxDigits
/-- sys_set_flag() (:3519-3528) -/
def setFlag_ [DecidableEq O] (flags : O) (pos : Nat) (value : Option O) (s : St O S) : St O S := { s with items := fun o => if o = flags then (s.items flags).set pos value else s.items o }
/-- The loop of _PySys_SetFlagObj() (:3547-3556), k fields from i on -/
def copyFlags_ [DecidableEq O] (old new : O) (pos : Nat) (value : O) : Nat → Nat → St O S → St O S
  | 0, _, s => s
  | k + 1, i, s => copyFlags_ old new pos value k (i + 1) (setFlag_ new i (if i ≠ pos then ((s.items old)[i]?).getD none else some value) s)
/-- _PySys_SetFlagObj() (:3531-3567); `none`: sys.flags is another object, with fewer items, and is read behind its end. -/
def setFlagObj_ [DecidableEq O] (pos : Nat) (value : O) (s : St O S) : Option (R Unit O S) := match W.flags s.out with
  | (.error e, x) => some (.error e, s.with x)
  | (.ok old, x) =>
    if (s.items old).length < W.nflags then none else match W.newFlags x with
    | (.error e, x) => some (.error e, s.with x)
    | (.ok new, x) =>
      let s := copyFlags_ old new pos value W.nflags 0 { s.with x with items := fun o => if o = new then List.replicate W.nflags none else s.items o }
      let r := W.setFlags new s.out
      some (r.1, s.with r.2)
/-- _PySys_SetFlagInt() (:3570-3581) -/
def setFlagInt_ [DecidableEq O] (pos : Nat) (value : Int) (s : St O S) : Option (R Unit O S) := match W.int value s.out with
  | (.error e, x) => some (.error e, s.with x)
  | (.ok o, x) => setFlagObj_ W pos o (s.with x)
/-- _PySys_SetIntMaxStrDigits() (:4729-4752) -/
def setDigits_ [DecidableEq O] (n : Int) (s : St O S) : Option (R Unit O S) :=
  if n ≠ 0 ∧ n < 640 then some (.error ("ValueError", cs "maxdigits must be >= " ++ Cwx.int 640 ++ cs " or 0 for unlimited"), s) else
  match setFlagInt_ W 17 n s with
  | none => none
  | some (.error e, s) => some (.error e, s)
  | some (.ok _, s) => some (.ok (), { s with maxDigits := n, configDigits := n })
/-- sys_set_int_max_str_digits_impl() (:1912-1929) -/
def setDigitsPy_ [DecidableEq O] (n : Int) (s : St O S) : Option (R O O S) := match setDigits_ W n s with
  | none => none
  | some (.error e, s) => some (.error e, s)
  | some (.ok _, s) => some (.ok W.nothing, s)
/-- _PySys_GetSizeOf() (:1931-1980): a size_t, or -1 with an exception -/
def sizeOf_ (o : O) (s : S) : Except Err Nat × S := match W.ready o s with
  | (.error e, s) => (.error e, s)
  | (.ok _, s) =>
    let res : Except Err O × S := match W.sizeof o s with
      | (.error e, s) => (.error e, s)
      | (.ok none, s) => (.error ("TypeError", cs "Type " ++ cutUtf8 100 (W.typeName o) ++ cs " doesn't define __sizeof__"), s)
      | (.ok (some method), s) => W.call method s
    match res with
    | (.error e, s) => (.error e, s)
    | (.ok res, s) => match W.ssize res s with
      | (.error e, s) => (.error e, s)
      | (.ok size, s) =>
        if size < 0 then (.error ("ValueError", cs "__sizeof__() should return >= 0"), s) else
        let presize := if W.staticType o = false then W.preHeader o else 0
        (.ok ((size.toNat + presize) % 2 ^ 64), s)
/-- kwlist of sys_getsizeof() (:1985) -/
def sizeNames : List T := [cs "object", cs "default"]
/-- sys_getsizeof() (:1982-2009): args is a tuple, kwds a dict or NULL. The answer is an int or the default. -/
def getSizeOf_ (args : O) (kwds : Option O) (s : S) : Except Err (Nat ⊕ O) × S := match W.parse args kwds (cs "O|O:getsizeof") sizeNames s with
  | (.error e, s) => (.error e, s)
  | (.ok (o, dflt), s) => match sizeOf_ W o s with
    | (.error e, s) => match dflt with
      | some d => if W.isTypeError e = true then (.ok (.inr d), s) else (.error e, s)
      | none => (.error e, s)
    | (.ok n, s) => (.ok (.inl n), s)
end
end PyLean.CoreLibs.Syg

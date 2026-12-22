import PyLean.TextLibs.ReApi

/-!
The Python-facing layer of `Modules/_sre/sre.c`, CPython 3.15.2, around an abstract engine.

Scope.
* The matching engine (`Modules/_sre/sre_lib.h`, reached through `sre_match` and `sre_search`,
  `Modules/_sre/sre.c:748-767`) is an oracle `Eng`: the `k`th engine call of a method, told whether
  it is a search, the fixed part of `SRE_STATE` (`Env`) and the changing part (`SSt`), returns an
  exception (`PyErr_Occurred()` after the call) or a status, each with the state the engine left.
  Every theorem holds for every oracle. The difftest instantiates it with the engine model of
  `TextLibs/ReEngine.lean`.
* Allocation failures (`PyMem_New`, `PyList_New`, `PyObject_GC_New...` returning `NULL`) are out
  of the model: they need the process to run out of memory.
* `str` and `bytes` subclasses that override `__eq__`, `__hash__` or `__repr__` are out of scope;
  where `sre.c` calls such a slot the model takes its outcome as a parameter.
* An `SObj` is an argument as the C code sees it: its characters or bytes now, whether its type is
  exactly `str`/`bytes`, and its `tp_name`. Identity of a result with an argument is the `Ident` tag,
  never `=` on values.
-/

namespace PyLean.TextLibs.Re.Sre

open PyLean PyLean.TextLibs.Re

/-! ### Objects -/

/-- What `PyBytes_Check` says of a buffer exporter: exactly `bytes`, a `bytes` subclass, or not
`bytes` at all (`bytearray`, `memoryview`, `array.array`, ...). -/
inductive BKind where
  | bytes | bytesSub | other
  deriving Repr, Inhabited, DecidableEq

/-- An argument object. -/
inductive SObj where
  /-- A `str` instance: its code points, whether its type is exactly `str`, and `tp_name`. -/
  | str (cs : List Nat) (exact : Bool) (cls : String)
  /-- An object whose `PyObject_GetBuffer(obj, view, PyBUF_SIMPLE)` succeeds: its bytes, what
  `PyBytes_Check` says, whether the view's `buf` is `NULL`, and `tp_name`. -/
  | buf (bs : List Nat) (bk : BKind) (null : Bool) (cls : String)
  /-- An object with the buffer slot whose `PyBUF_SIMPLE` request fails (a released or
  non-contiguous `memoryview`): `tp_name`, and what `PyBytes_FromObject` gives for it. -/
  | badbuf (cls : String) (copy : Py (List Nat))
  /-- Any other object: no `str`, no buffer slot. -/
  | other (cls : String)
  deriving Repr, Inhabited, DecidableEq

def SObj.tpName : SObj → String
  | .str _ _ c | .buf _ _ _ c | .badbuf c _ | .other c => c

def SObj.isStr : SObj → Bool
  | .str .. => true
  | _ => false

def SObj.isExactStr : SObj → Bool
  | .str _ e _ => e
  | _ => false

def SObj.isExactBytes : SObj → Bool
  | .buf _ .bytes _ _ => true
  | _ => false

/-- `PyBytes_Check`. -/
def SObj.isBytes : SObj → Bool
  | .buf _ .bytes _ _ | .buf _ .bytesSub _ _ => true
  | _ => false

/-- `PyObject_CheckBuffer`. -/
def SObj.hasBuffer : SObj → Bool
  | .buf .. | .badbuf .. => true
  | _ => false

/-- A new exact `str` or `bytes` with these characters. -/
def mkStr (cs : List Nat) : SObj := .str cs true "str"
def mkBytes (bs : List Nat) : SObj := .buf bs .bytes false "bytes"

/-- `%.Ns`: the first `n` characters. -/
def trunc (n : Nat) (s : String) : String := String.ofList (s.toList.take n)

/-- What `getstring` reports. `held` is `view->buf != NULL`: an export of the buffer is held until
`PyBuffer_Release`. -/
structure GS where
  data : List Nat
  length : Nat
  isbytes : Bool
  charsize : Nat
  held : Bool
  deriving Repr, Inhabited, DecidableEq

/-- `PyUnicode_KIND`: CPython keeps every `str` in the narrowest of the three layouts. -/
def kindOf (cs : List Nat) : Nat :=
  if cs.all (· < 256) then 1 else if cs.all (· < 65536) then 2 else 4

/-- `getstring`, `Modules/_sre/sre.c:502-537`. -/
def getstring : SObj → Py GS
  | .str cs _ _ => .ok ⟨cs, cs.length, false, kindOf cs, false⟩
  | .buf bs _ null _ =>
    if null then .error (.valueError "Buffer is NULL")
    else .ok ⟨bs, bs.length, true, 1, true⟩
  | .badbuf cls _ | .other cls =>
    .error (.typeError ("expected string or bytes-like object, got '" ++ trunc 200 cls ++ "'"))

/-! ### Integer arguments -/

/-- An argument for a `Py_ssize_t` or C `int` parameter: an `int` (subclasses included), an object
whose `__index__` returns an `int` or raises, one whose `__index__` returns a non-`int` (its `%T`
and the result's), or an object without `__index__` (its `tp_name`). -/
inductive IArg where
  | int (v : Int)
  | index (r : Py Int)
  | indexBad (cls rcls : String)
  | noIndex (cls : String)
  deriving Repr, Inhabited, DecidableEq

/-- `_PyNumber_Index`, `Objects/abstract.c:1410-1449` (the `DeprecationWarning` for an `int`
subclass returned by `__index__` is out of the model). -/
def numberIndex : IArg → Py Int
  | .int v => .ok v
  | .index r => r
  | .indexBad cls rcls => .error (.typeError (cls ++ ".__index__() must return an int, not " ++ rcls))
  | .noIndex cls => .error (.typeError ("'" ++ trunc 200 cls ++ "' object cannot be interpreted as an integer"))

def PY_SSIZE_T_MAX : Int := 2 ^ 63 - 1
def PY_SSIZE_T_MIN : Int := -2 ^ 63

/-- `PyLong_AsSsize_t` on an `int`, `Objects/longobject.c:708-751`. -/
def asSsize (v : Int) : Py Int :=
  if v < PY_SSIZE_T_MIN ∨ v > PY_SSIZE_T_MAX then
    .error (.overflowError "Python int too large to convert to C ssize_t")
  else .ok v

/-- The `Py_ssize_t` converter of Argument Clinic (`Modules/_sre/clinic/sre.c.h:228-238`):
`_PyNumber_Index`, then `PyLong_AsSsize_t`. -/
def ssizeArg (a : IArg) : Py Int := do asSsize (← numberIndex a)

/-- `PyLong_AsInt` (`Objects/longobject.c`): `__index__`, then the C `int` range. -/
def intArg (a : IArg) : Py Int := do
  let v ← numberIndex a
  if v < -2 ^ 31 ∨ v > 2 ^ 31 - 1 then
    .error (.overflowError "Python int too large to convert to C int")
  else .ok v

/-! ### Pattern objects -/

/-- An item of `indexgroup`: a name or `None`. -/
abbrev IGItem := Option (List Nat)

/-- `PatternObject`, `Modules/_sre/sre.h:27-45`. `pattern` is `none` for `Py_None`; `groupindex` is
`none` when `self->groupindex` is `NULL` (an empty dict was passed), else the dict's identity and
items; likewise `indexgroup`. -/
structure PatO where
  id : Nat
  pattern : Option SObj
  flags : Int
  code : Array Nat
  groups : Nat
  groupindex : Option (Nat × List (List Nat × Int))
  indexgroup : Option (List IGItem)
  isbytes : Int
  deriving Repr, Inhabited

/-! ### The search state -/

/-- `SRE_STATE` after `state_init`: the subject as `getstring` read it, the subject object, the
clamped `pos`/`endpos`, `match_all`, and the changing part. -/
structure State where
  g : GS
  string : SObj
  pos : Nat
  endpos : Nat
  matchAll : Bool
  st : SSt
  deriving Repr, Inhabited

/-- The boundary adjustment of `state_init`, `Modules/_sre/sre.c:575-584`. -/
def clamp (n : Int) (len : Nat) : Nat :=
  if n < 0 then 0 else if n > (len : Int) then len else n.toNat

/-- `state_init`, `Modules/_sre/sre.c:540-616`: `getstring`, the two type checks, the clamping.
Every failure releases what it took (`:607-615`), so no export is left held. -/
def stateInit (p : PatO) (string : SObj) (start end_ : Int) : Py State := do
  let g ← getstring string
  if g.isbytes ∧ p.isbytes = 0 then
    throw (.typeError "cannot use a string pattern on a bytes-like object")
  if !g.isbytes ∧ p.isbytes > 0 then
    throw (.typeError "cannot use a bytes pattern on a string-like object")
  let a := clamp start g.length
  let b := clamp end_ g.length
  return ⟨g, string, a, b, false, { ptr := a, start := a, mark := Array.replicate (2 * p.groups) none }⟩

/-- `state_reset`, `Modules/_sre/sre.c:488-499`: `lastmark` and `lastindex` to `-1` (`:493-494`), no
`repeat` (`:496`), and the data stack dropped (`data_stack_dealloc`, `:498`); the marks stay
(`:490-491`). -/
def stateReset (st : SSt) : SSt :=
  { st with lastmark := -1, lastindex := -1, repeat_ := none, reps := #[] }

/-- The fixed part of the state the engine reads. -/
def State.env (s : State) (p : PatO) : Env := ⟨p.code, s.g.data.toArray, s.endpos, s.matchAll, true⟩

/-- What the engine leaves: an exception set, or a status; and the state either way. -/
inductive EOut where
  | exc (e : PyExc) (st : SSt)
  | done (status : Int) (st : SSt)
  deriving Repr, Inhabited

/-- The engine: `eng k search env st` is the `k`th engine call of a method (`sre_search` when
`search`, else `sre_match`). -/
abbrev Eng := Nat → Bool → Env → SSt → EOut

/-- `pattern_error`, `Modules/_sre/sre.c:684-707`. `SRE_ERROR_INTERRUPTED` sets nothing: the engine
only returns it with an exception set, which the callers test first; without one, the call returns
`NULL` with no exception and the interpreter raises `SystemError`. -/
def patternError (status : Int) : PyExc :=
  if status = -3 then .named "RecursionError" "maximum recursion limit exceeded"
  else if status = -9 then .named "MemoryError" ""
  else if status = -10 then .named "SystemError" "~returned NULL without setting an exception"
  else .named "RuntimeError" "internal error in regular expression engine"

def wrongSpan : PyExc :=
  .named "SystemError" "The span of capturing group is wrong, please report a bug for the re module."

/-! ### Slices -/

/-- Who a result object is: the subject, the `repl` argument, the object the `k`th call of a
callable `repl` returned, a template's literal, or a new object. -/
inductive Ident where
  | subject | repl | ret (k : Nat) | tlit (i : Nat) | fresh
  deriving Repr, Inhabited, DecidableEq

/-- A result object and who it is. -/
structure Val where
  o : SObj
  id : Ident
  deriving Repr, Inhabited, DecidableEq

/-- `getslice`, `Modules/_sre/sre.c:637-651`, with `PyBytes_FromStringAndSize` (`Objects/bytesobject.c:124-149`)
and `PyUnicode_Substring` (`Objects/unicodeobject.c:12388-12419`, `unicode_result_unchanged` :750-758). -/
def getslice (isbytes : Bool) (data : List Nat) (string : SObj) (start end_ : Int) : Py Val :=
  if isbytes then
    if string.isExactBytes ∧ start = 0 ∧ end_ = data.length then .ok ⟨string, .subject⟩
    else if end_ - start < 0 then
      .error (.named "SystemError" "Negative size passed to PyBytes_FromStringAndSize")
    else .ok ⟨mkBytes (slice data start.toNat end_.toNat), .fresh⟩
  else
    let length : Int := data.length
    let e := min end_ length
    if start = 0 ∧ e = length then
      .ok (if string.isExactStr then ⟨string, .subject⟩ else ⟨mkStr data, .fresh⟩)
    else if start < 0 ∨ e < 0 then .error (.indexError "string index out of range")
    else if start ≥ length ∨ e < start then .ok ⟨mkStr [], .fresh⟩
    else .ok ⟨mkStr (slice data start.toNat e.toNat), .fresh⟩

/-- `self->mark[i]` of a `SSt`. -/
def markAt (st : SSt) (i : Nat) : Option Nat := st.mark.getD i none

/-- `state_getslice`, `Modules/_sre/sre.c:654-681` (`string` is never `None` here: `state_init`
refuses `None`). `none` is `Py_None`. -/
def stateGetslice (s : State) (st : SSt) (index : Nat) (empty : Bool) : Py (Option Val) :=
  let i : Nat := (index - 1) * 2
  if (i : Int) ≥ st.lastmark ∨ (markAt st i).isNone ∨ (markAt st (i + 1)).isNone then
    if empty then some <$> getslice s.g.isbytes s.g.data s.string 0 0 else .ok none
  else
    let a := (markAt st i).getD 0
    let b := (markAt st (i + 1)).getD 0
    if a > b then .error wrongSpan
    else some <$> getslice s.g.isbytes s.g.data s.string a b

/-! ### Match objects -/

/-- `MatchObject`, `Modules/_sre/sre.h:49-58`: `mark` holds `(mark[2i], mark[2i+1])` for group `i`,
group 0 first, `-1` for an undefined group; `regs` is the cached `regs` tuple. -/
structure MObj where
  pat : PatO
  string : SObj
  pos : Nat
  endpos : Nat
  lastindex : Int
  mark : List (Int × Int)
  regs : Option (List (Int × Int)) := none
  deriving Repr, Inhabited

/-- The group loop of `pattern_new_match`, `Modules/_sre/sre.c:2764-2778`: a set group's two marks,
`SystemError` when its start is past its end (`:2770-2776`), else `(-1, -1)` (`:2777-2778`). -/
def groupMarks (p : PatO) (st : SSt) : Py (List (Int × Int)) :=
  (List.range p.groups).mapM fun i =>
    let j : Nat := 2 * i
    if (j : Int) + 1 ≤ st.lastmark ∧ (markAt st j).isSome ∧ (markAt st (j + 1)).isSome then
      let a := (markAt st j).getD 0
      let b := (markAt st (j + 1)).getD 0
      if a > b then .error wrongSpan else .ok ((a : Int), (b : Int))
    else .ok (-1, -1)

/-- `pattern_new_match`, `Modules/_sre/sre.c:2726-2798`. -/
def newMatch (p : PatO) (s : State) (status : Int) (st : SSt) : Py (Option MObj) :=
  if status > 0 then do
    let gm ← groupMarks p st
    return some ⟨p, s.string, s.pos, s.endpos, st.lastindex, ((st.start : Int), (st.ptr : Int)) :: gm, none⟩
  else if status = 0 then .ok none
  else .error (patternError status)

/-! ### `prefixmatch` (also `match`), `fullmatch`, `search` -/

inductive Mode where
  | prefix | full | search
  deriving Repr, Inhabited, DecidableEq

/-- The `pos`/`endpos` defaults of the clinic signatures: `0` and `sys.maxsize`. -/
def posDefault : IArg := .int 0
def endposDefault : IArg := .int PY_SSIZE_T_MAX

/-- `_sre_SRE_Pattern_prefixmatch_impl` (`Modules/_sre/sre.c:782-811`), `_sre_SRE_Pattern_fullmatch_impl`
(`:827-857`) and `_sre_SRE_Pattern_search_impl` (`:875-903`), with their clinic wrappers
(`Modules/_sre/clinic/sre.c.h`: `pos` converted before `endpos`). `search` passes no `ptr`
(`SRE(search)` starts from `state->start`); the model passes `start`. -/
def matchLike (eng : Eng) (mode : Mode) (p : PatO) (string : SObj) (pos endpos : IArg) :
    Py (Option MObj) := do
  let pos ← ssizeArg pos
  let endpos ← ssizeArg endpos
  let s ← stateInit p string pos endpos
  let s := { s with matchAll := mode == .full }
  match eng 0 (mode == .search) (s.env p) s.st with
  | .exc e _ => .error e
  | .done status st => newMatch p s status st

/-! ### `findall` -/

/-- What `findall` appends: one object or a tuple. -/
inductive FItem where
  | one (v : Val)
  | tuple (vs : List Val)
  deriving Repr, Inhabited, DecidableEq

/-- The `switch (self->groups)` of `findall`, `Modules/_sre/sre.c:954-981`. -/
def findItem (p : PatO) (s : State) (st : SSt) : Py FItem :=
  if p.groups = 0 then FItem.one <$> getslice s.g.isbytes s.g.data s.string st.start st.ptr
  else if p.groups = 1 then do
    return .one ((← stateGetslice s st 1 true).getD default)
  else do
    let vs ← (List.range p.groups).mapM fun i => stateGetslice s st (i + 1) true
    return .tuple (vs.map (·.getD default))

/-- The loop of `findall`, `Modules/_sre/sre.c:934-990`: `state_reset`, `ptr = start`, `sre_search`
(`:938-944`), the status (`:946-951`), the item (`:954-986`), `must_advance` and `start`
(`:988-989`). -/
def findallLoop (eng : Eng) (p : PatO) (s : State) : (fuel k : Nat) → SSt → Py (List FItem)
  | 0, _, _ => .error .modelFuel
  | fuel + 1, k, st =>
    if st.start > s.endpos then .ok []
    else
      match eng k true (s.env p) (stateReset { st with ptr := st.start }) with
      | .exc e _ => .error e
      | .done status st =>
        if status ≤ 0 then (if status = 0 then .ok [] else .error (patternError status))
        else do
          let item ← findItem p s st
          let rest ← findallLoop eng p s fuel (k + 1)
            { st with mustAdvance := st.ptr == st.start, start := st.ptr }
          return item :: rest

/-- The fuel of the loops: an engine that advances (`textlibs-re-endpos-before-pos-search` and the
`must_advance` rule) ends them within `2 * len + 2` rounds. -/
def loopFuel (s : State) : Nat := 2 * s.g.length + 4

/-- `_sre_SRE_Pattern_findall_impl`, `Modules/_sre/sre.c:916-1000`, with its clinic wrapper. -/
def findall (eng : Eng) (p : PatO) (string : SObj) (pos endpos : IArg) : Py (List FItem) := do
  let pos ← ssizeArg pos
  let endpos ← ssizeArg endpos
  let s ← stateInit p string pos endpos
  findallLoop eng p s (loopFuel s) 0 s.st

/-! ### `split` -/

/-- The loop of `split`, `Modules/_sre/sre.c:1101-1145`: the items and `last`. -/
def splitLoop (eng : Eng) (p : PatO) (s : State) (maxsplit : Int) :
    (fuel k : Nat) → (n : Int) → (last : Nat) → SSt → Py (List (Option Val) × Nat)
  | 0, _, _, _, _ => .error .modelFuel
  | fuel + 1, k, n, last, st =>
    if ¬ (maxsplit = 0 ∨ n < maxsplit) then .ok ([], last)
    else
      match eng k true (s.env p) (stateReset { st with ptr := st.start }) with
      | .exc e _ => .error e
      | .done status st =>
        if status ≤ 0 then (if status = 0 then .ok ([], last) else .error (patternError status))
        else do
          let seg ← getslice s.g.isbytes s.g.data s.string last st.start
          let gs ← (List.range p.groups).mapM fun i => stateGetslice s st (i + 1) false
          let (rest, l) ← splitLoop eng p s maxsplit fuel (k + 1) (n + 1) st.ptr
            { st with mustAdvance := st.ptr == st.start, start := st.ptr }
          return (some seg :: gs ++ rest, l)

/-- `_sre_SRE_Pattern_split_impl`, `Modules/_sre/sre.c:1075-1166`, with its clinic wrapper. -/
def split (eng : Eng) (p : PatO) (string : SObj) (maxsplit : IArg) : Py (List (Option Val)) := do
  let maxsplit ← ssizeArg maxsplit
  let s ← stateInit p string 0 PY_SSIZE_T_MAX
  let (items, last) ← splitLoop eng p s maxsplit (loopFuel s) 0 0 s.st.start s.st
  let tail ← getslice s.g.isbytes s.g.data s.string last s.endpos
  return items ++ [some tail]

/-! ### Templates -/

/-- An item of the list given to `_sre.template`: an `int` (subclasses included) or another
object. -/
inductive TArg where
  | int (v : Int)
  | obj (o : SObj)
  deriving Repr, Inhabited, DecidableEq

/-- `TemplateObject`, `Modules/_sre/sre.h:60-69`: `literal`, then `(index, literal or NULL)` per
group reference; `chunks` counts the group references and the non-`NULL` literals. -/
structure TplO where
  literal : TArg
  items : List (Int × Option TArg)
  chunks : Int
  deriving Repr, Inhabited, DecidableEq

/-- The empty-literal test of `_sre_template_impl`, `Modules/_sre/sre.c:1758-1760`. -/
def emptyLit : TArg → Bool
  | .obj (.str [] _ _) => true
  | .obj o => o.isBytes && (match o with
      | .buf [] _ _ _ => true
      | _ => false)
  | .int _ => false

/-- The `for` loop of `_sre_template_impl`, `Modules/_sre/sre.c:1744-1766`, from pair `i`:
`PyLong_AsSsize_t` of the index (`:1745`; `TypeError('an integer is required')` for a non-`int`,
`OverflowError` past `Py_ssize_t`, both returned at `:1746-1750`), a negative index is
`invalid template` (`:1751-1754`). -/
def templateItems : List TArg → Py (List (Int × Option TArg))
  | idx :: lit :: rest => do
    let index ← match idx with
      | .int v => asSsize v
      | .obj _ => .error (.typeError "an integer is required")
    if index < 0 then throw (.typeError "invalid template")
    let l := if emptyLit lit then none else some lit
    return (index, l) :: (← templateItems rest)
  | _ => .ok []

/-- `_sre_template_impl`, `Modules/_sre/sre.c:1725-1774`. -/
def templateImpl (t : List TArg) : Py TplO :=
  if t.length % 2 = 0 ∨ t.length < 1 then .error (.typeError "invalid template")
  else match t with
    | [] => .error (.typeError "invalid template")
    | lit :: rest => do
      let items ← templateItems rest
      return ⟨lit, items, 1 + 2 * items.length - (items.filter (·.2.isNone)).length⟩

/-- An object made by a template, for the join: a `TArg` literal is an object too. -/
def TArg.val (i : Nat) : TArg → Val
  | .obj o => ⟨o, .tlit i⟩
  | .int _ => ⟨.other "int", .tlit i⟩

/-- `PyUnicode_Join` / `_PyUnicode_JoinArray` with an empty separator, `Objects/unicodeobject.c:10045-10209`:
one exact `str` is returned as is. -/
def unicodeJoin (items : List Val) : Py Val :=
  match items with
  | [] => .ok ⟨mkStr [], .fresh⟩
  | [x] => if x.o.isExactStr then .ok x else go items 0 []
  | _ => go items 0 []
where
  go : List Val → Nat → List Nat → Py Val
    | [], _, acc => .ok ⟨mkStr acc, .fresh⟩
    | x :: r, i, acc =>
      match x.o with
      | .str cs _ _ => go r (i + 1) (acc ++ cs)
      | o => .error (.typeError ("sequence item " ++ toString i ++ ": expected str instance, " ++
          trunc 80 o.tpName ++ " found"))

/-- `PyBytes_Join` (`Objects/stringlib/join.h:7-154`, `:156-172`): one exact `bytes` is returned as is; every
other item goes through the buffer protocol. -/
def bytesJoin (items : List Val) : Py Val :=
  match items with
  | [] => .ok ⟨mkBytes [], .fresh⟩
  | [x] => if x.o.isExactBytes then .ok x else go items 0 []
  | _ => go items 0 []
where
  go : List Val → Nat → List Nat → Py Val
    | [], _, acc => .ok ⟨mkBytes acc, .fresh⟩
    | x :: r, i, acc =>
      match x.o with
      | .buf bs _ _ _ => go r (i + 1) (acc ++ bs)
      | o => .error (.typeError ("sequence item " ++ toString i ++ ": expected a bytes-like object, " ++
          trunc 80 o.tpName ++ " found"))

/-- `match_getslice_by_index`, `Modules/_sre/sre.c:2302-2331`: `none` is the default `None`. -/
def getsliceByIndex (m : MObj) (index : Nat) : Py (Option Val) :=
  let (a, b) := m.mark.getD index (-1, -1)
  if a < 0 then .ok none
  else do
    let g ← getstring m.string
    let i := min a g.length
    let j := min b g.length
    some <$> getslice g.isbytes g.data m.string i j

/-- The item loop of `expand_template`, `Modules/_sre/sre.c:3046-3065`, from item `i`: the index check
(`:3048-3051`), the group's slice or nothing for `None` (`:3052-3059`), the literal when not `NULL`
(`:3061-3064`). -/
def expandItems (m : MObj) : List (Int × Option TArg) → Nat → Py (List Val)
  | [], _ => .ok []
  | (index, lit) :: rest, i => do
    if index ≥ (m.mark.length : Int) then throw (.indexError "no such group")
    let item ← getsliceByIndex m index.toNat
    let tl ← expandItems m rest (i + 1)
    return item.toList ++ (match lit with
      | some l => [l.val (i + 1)]
      | none => []) ++ tl

/-- `expand_template`, `Modules/_sre/sre.c:3022-3085`. -/
def expandTemplate (t : TplO) (m : MObj) : Py Val := do
  if t.items.isEmpty then return t.literal.val 0
  let out := t.literal.val 0 :: (← expandItems m t.items 0)
  match t.literal with
  | .obj (.str ..) => unicodeJoin out
  | _ => bytesJoin out

/-- What `re._compile_template(pattern, repl)` returned: a template object, or an object of
another type. -/
inductive CTOut where
  | tpl (t : TplO)
  | other (cls : String)
  deriving Repr, Inhabited

/-- `compile_template`, `Modules/_sre/sre.c:1169-1223`. `ct` is `re._compile_template` (its first
lookup, `PyImport_ImportModuleAttrString`, is assumed to succeed). A `TypeError` (the `lru_cache`
key of an unhashable `repl`) makes a `str` subclass into an exact `str`, or another buffer that is
not exactly `bytes` into `bytes`, and calls again; anything else propagates. -/
def compileTemplate (ct : SObj → Py CTOut) (template : SObj) : Py TplO := do
  let r ← match ct template with
    | .error (.typeError msg) =>
      match template with
      | .str cs false _ => ct (mkStr cs)
      | .buf bs bk _ _ => if bk != .bytes then ct (mkBytes bs) else .error (.typeError msg)
      | .badbuf _ copy => do ct (mkBytes (← copy))
      | _ => .error (.typeError msg)
    | r => r
  match r with
  | .tpl t => return t
  | .other cls => throw (.named "RuntimeError" ("the result of compiling a replacement string is " ++ trunc 200 cls))

/-- `_sre_SRE_Match_expand_impl`, `Modules/_sre/sre.c:2390-2401`. -/
def matchExpand (ct : SObj → Py CTOut) (m : MObj) (template : SObj) : Py Val := do
  expandTemplate (← compileTemplate ct template) m

/-! ### `sub` and `subn` -/

/-- The `repl` argument: a callable (`f k m` is its `k`th call, on the match object `m`; what it
returns is any object, or `None`), or any other object. -/
inductive Repl where
  | callable (f : Nat → MObj → Py (Option SObj))
  | obj (o : SObj)

/-- What `pattern_subx` does at each match. -/
inductive Filter where
  | literal (v : Val)
  | template (t : TplO)
  | callable (f : Nat → MObj → Py (Option SObj))

/-- The filter set-up of `pattern_subx`, `Modules/_sre/sre.c:1249-1288`: a callable as is; else a
`str` or buffer without a backslash (`memchr` or `PyUnicode_FindChar`) is a literal, and anything
else (a failing `getstring` included, its error cleared) goes to `compile_template`, whose
template with no group reference is its literal. -/
def subFilter (ct : SObj → Py CTOut) : Repl → Py Filter
  | .callable f => .ok (.callable f)
  | .obj o =>
    let literal := match getstring o with
      | .ok g => !g.data.contains 92
      | .error _ => false
    if literal then .ok (.literal ⟨o, .repl⟩)
    else do
      let t ← compileTemplate ct o
      if t.items.isEmpty then return .literal (t.literal.val 0)
      else return .template t

/-- The segment before a match, `Modules/_sre/sre.c:1324-1335`: only when the match starts after
`i`. -/
def subPre (s : State) (i b : Nat) : Py (List Val) :=
  if i < b then (fun v => [v]) <$> getslice s.g.isbytes s.g.data s.string i b else pure []

/-- The replacement of one match, `Modules/_sre/sre.c:1337-1356`, and the count of callable calls
(a `None` result is not appended, `:1359-1365`, in `subLoop`). -/
def subItem (p : PatO) (s : State) (f : Filter) (c : Nat) (st : SSt) : Py (Option Val × Nat) :=
  match f with
  | .literal v => pure (some v, c)
  | .template t => do
    let m ← newMatch p s 1 st
    let v ← expandTemplate t (m.getD default)
    pure (some v, c)
  | .callable g => do
    let m ← newMatch p s 1 st
    let r ← g c (m.getD default)
    pure (r.map (fun o => ⟨o, .ret c⟩), c + 1)

/-- The loop of `pattern_subx`, `Modules/_sre/sre.c:1304-1370`: the list, `i` and `n`. `c` counts
the calls of a callable filter. -/
def subLoop (eng : Eng) (p : PatO) (s : State) (f : Filter) (count : Int) :
    (fuel k c : Nat) → (i : Nat) → (n : Int) → SSt → Py (List Val × Nat × Int)
  | 0, _, _, _, _, _ => .error .modelFuel
  | fuel + 1, k, c, i, n, st =>
    if ¬ (count = 0 ∨ n < count) then .ok ([], i, n)
    else
      match eng k true (s.env p) (stateReset { st with ptr := st.start }) with
      | .exc e _ => .error e
      | .done status st =>
        if status ≤ 0 then (if status = 0 then .ok ([], i, n) else .error (patternError status))
        else do
          let pre ← subPre s i st.start
          let (item, c') ← subItem p s f c st
          let (rest, i2, n2) ← subLoop eng p s f count fuel (k + 1) c' st.ptr (n + 1)
            { st with mustAdvance := st.ptr == st.start, start := st.ptr }
          return (pre ++ item.toList ++ rest, i2, n2)

/-- The end of `pattern_subx`, `Modules/_sre/sre.c:1372-1407`: the rest of the subject after the
last match, then the join (an empty list gives the empty slice, the joiner). -/
def subxFinish (s : State) (items : List Val) (i : Nat) : Py Val := do
  let tail ← if (i : Int) < s.endpos then (fun v => [v]) <$> getslice s.g.isbytes s.g.data s.string i s.endpos
    else pure []
  let list := items ++ tail
  let joiner ← getslice s.g.isbytes s.g.data s.string 0 0
  if list.isEmpty then return joiner
  if s.g.isbytes then bytesJoin list else unicodeJoin list

/-- `pattern_subx`, `Modules/_sre/sre.c:1228-1420`, after the clinic wrapper of `sub`/`subn`
(`count` converted first). The second component is `n`, which `subn` returns. -/
def subx (eng : Eng) (ct : SObj → Py CTOut) (p : PatO) (repl : Repl) (string : SObj) (count : IArg) :
    Py (Val × Int) := do
  let count ← ssizeArg count
  let f ← subFilter ct repl
  let s ← stateInit p string 0 PY_SSIZE_T_MAX
  let (items, i, n) ← subLoop eng p s f count (loopFuel s) 0 0 0 0 s.st
  let r ← subxFinish s items i
  return (r, n)

/-- `_sre_SRE_Pattern_sub_impl`, `Modules/_sre/sre.c:1436-1443`. -/
def sub (eng : Eng) (ct : SObj → Py CTOut) (p : PatO) (repl : Repl) (string : SObj) (count : IArg) :
    Py Val := Prod.fst <$> subx eng ct p repl string count

/-- `_sre_SRE_Pattern_subn_impl`, `Modules/_sre/sre.c:1459-1467`. -/
def subn (eng : Eng) (ct : SObj → Py CTOut) (p : PatO) (repl : Repl) (string : SObj) (count : IArg) :
    Py (Val × Int) := subx eng ct p repl string count

/-! ### Scanner objects -/

/-- `ScannerObject`, `Modules/_sre/sre.h:116-121`: the pattern, the state (`start = none` is
`state->start == NULL`), the `executing` flag, and whether the state still holds the subject's
buffer. -/
structure ScanO where
  pat : PatO
  s : State
  start : Option Nat
  executing : Bool
  held : Bool
  deriving Repr, Inhabited

/-- `pattern_scanner`, `Modules/_sre/sre.c:2957-2983`. -/
def patternScanner (p : PatO) (string : SObj) (pos endpos : Int) : Py ScanO := do
  let s ← stateInit p string pos endpos
  return ⟨p, s, some s.st.start, false, s.g.held⟩

/-- `_sre_SRE_Pattern_scanner_impl`, `Modules/_sre/sre.c:1055-1063`, with its clinic wrapper. -/
def scanner (p : PatO) (string : SObj) (pos endpos : IArg) : Py ScanO := do
  let pos ← ssizeArg pos
  let endpos ← ssizeArg endpos
  patternScanner p string pos endpos

/-- `scanner_begin`, `Modules/_sre/sre.c:2834-2848` (the GIL build). -/
def scannerBegin (sc : ScanO) : Py ScanO :=
  if sc.executing then .error (.valueError "regular expression scanner already executing")
  else .ok { sc with executing := true }

/-- `scanner_end`, `Modules/_sre/sre.c:2851-2855`. -/
def scannerEnd (sc : ScanO) : ScanO := { sc with executing := false }

/-- `_sre_SRE_Scanner_prefixmatch_impl` (`search = false`, `Modules/_sre/sre.c:2866-2904`) and
`_sre_SRE_Scanner_search_impl` (`search = true`, `:2916-2954`): the `k`th engine call of this
scanner. The state the engine left is kept, an exception included. -/
def scanStep (eng : Eng) (k : Nat) (search : Bool) (sc : ScanO) : Py (Option MObj) × ScanO :=
  match scannerBegin sc with
  | .error e => (.error e, sc)
  | .ok sc =>
    match sc.start with
    | none => (.ok none, scannerEnd sc)
    | some a =>
      let st := stateReset { sc.s.st with ptr := a, start := a }
      match eng k search (sc.s.env sc.pat) st with
      | .exc e st => (.error e, scannerEnd { sc with s := { sc.s with st }, start := some st.start })
      | .done status st =>
        let m := newMatch sc.pat sc.s status st
        let st' := if status = 0 then st else { st with mustAdvance := st.ptr == st.start, start := st.ptr }
        let start := if status = 0 then none else some st.ptr
        (m, scannerEnd { sc with s := { sc.s with st := st' }, start })

/-- `scanner_dealloc`, `Modules/_sre/sre.c:2822-2831`: `state_fini` releases the buffer. -/
def scannerDealloc (sc : ScanO) : ScanO := { sc with held := false }

/-- The iterator `finditer` returns: the scanner and whether the callable iterator has met its
sentinel (`Objects/iterobject.c`, `calliter_iternext`). -/
structure FIter where
  sc : ScanO
  done : Bool
  deriving Repr, Inhabited

/-- `_sre_SRE_Pattern_finditer_impl`, `Modules/_sre/sre.c:1018-1041`: `pattern_scanner`, its bound
`search`, and `PyCallIter_New(search, None)`. -/
def finditer (p : PatO) (string : SObj) (pos endpos : IArg) : Py FIter := do
  let pos ← ssizeArg pos
  let endpos ← ssizeArg endpos
  let sc ← patternScanner p string pos endpos
  return ⟨sc, false⟩

/-- `next()` of that iterator: `search()`; `None` ends it (`StopIteration`, and every later `next`
too). -/
def finditerNext (eng : Eng) (k : Nat) (it : FIter) : Py MObj × FIter :=
  if it.done then (.error .stopIteration, it)
  else
    let (r, sc) := scanStep eng k true it.sc
    match r with
    | .ok (some m) => (.ok m, ⟨sc, false⟩)
    | .ok none => (.error .stopIteration, ⟨sc, true⟩)
    | .error e => (.error e, ⟨sc, false⟩)

end PyLean.TextLibs.Re.Sre

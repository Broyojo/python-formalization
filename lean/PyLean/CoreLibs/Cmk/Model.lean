import PyLean.CoreLibs.Cin.Model

/-! A code object is made: intern_constants(), init_code(), intern_code_constants(), _PyCode_New(), PyCode_NewEmpty(). Objects/codeobject.c:200-304, 510-595, 688-761, 940-1012, CPython 3.15.2, as it is written -/

namespace PyLean.CoreLibs.Cmk
open PyLean.CoreLibs.Flp (T cs)
open PyLean.CoreLibs.Cwx (Err)
open PyLean.CoreLibs.Cln (put memory)
open PyLean.CoreLibs.Cin (wrap32)

/-- A code unit: the opcode and its argument, a byte each -/
abbrev Unit2 := Nat × Nat
def unitsOf : List Nat → List Unit2
  | a :: b :: l => (a, b) :: unitsOf l
  | _ => []
/-- What intern_constants() asks an object for: an exact str, tuple or frozenset, or another one (subclasses too) -/
inductive Sort_ | str | tuple | frozen | other
  deriving DecidableEq
/-- struct _PyCodeConstructor (Include/internal/pycore_code.h); P is O, or Option O where a pointer can be NULL. -/
structure Con (P : Type) where
  filename : P
  name : P
  qualname : P
  flags : Int
  code : P
  firstlineno : Int
  linetable : P
  consts : P
  names : P
  lnames : P
  lkinds : P
  argcount : Int
  posonly : Int
  kwonly : Int
  stacksize : Int
  exctable : P
  deriving DecidableEq
/-- A code object (Include/cpython/code.h:60-165). `extras` stands for the fields that are NULL or 0 in a new one: _co_monitoring, _co_instrumentation_version, co_weakreflist, co_extra, _co_cached, co_executors; true when they all are. -/
structure Code (O : Type) where
  consts : O
  names : O
  exctable : O
  flags : Int
  argcount : Int
  posonly : Int
  kwonly : Int
  stacksize : Int
  firstlineno : Int
  nlocalsplus : Nat
  framesize : Int
  nlocals : Nat
  ncellvars : Nat
  nfreevars : Nat
  version : Nat
  lnames : O
  lkinds : O
  filename : O
  name : O
  qualname : O
  linetable : O
  extras : Bool
  firsttraceable : Nat
  units : List Unit2
  deriving DecidableEq
/-- What the objects hold: the places of tuples, `none` for NULL, the bytes of bytes objects, the fields of code objects; interp->func_state.next_version; S is the rest. -/
structure St (O S : Type) where
  tup : O → List (Option O)
  byt : O → List Nat
  code : O → Option (Code O)
  version : Nat
  out : S
/-- What is outside -/
structure World (O S : Type) where
  sort : O → Sort_
  /-- the text of a str -/
  text : O → T
  /-- _PyUnicode_InternMortal(): the str that stands for this text from now on; an object that is no exact str stays. -/
  intern : O → S → O × S
  /-- PySequence_Tuple() of a frozenset: a new tuple, and its items in the order of the set -/
  toTuple : O → S → Except Err (O × List O) × S
  /-- PyFrozenSet_New() of a tuple with these items -/
  newSet : O → List (Option O) → S → Except Err O × S
  /-- intern_strings(), entry codeparts-intern-names -/
  strings : O → St O S → Except Err Unit × St O S
  /-- _Py_GetConfig()->code_debug_ranges, and interp->opt_config.specialization_enabled -/
  ranges : S → Bool
  special : S → Bool
  /-- remove_column_info(), entry loctable-bare -/
  removeColumns : O → St O S → Except Err O × St O S
  /-- PyObject_NewVar() for a code object of so many units -/
  newCode : Nat → S → Option O × S
  /-- _PyCode_Quicken(units, size, enable_counters, flags): the units afterwards -/
  quicken : List Unit2 → Nat → Bool → Int → List Unit2
  /-- notify_code_watchers(), entry codewatch-notify -/
  notify : Cwx.Event → O → St O S → St O S
  /-- PyTuple_New(0), PyUnicode_FromString(), PyUnicode_DecodeFSDefault(), PyBytes_FromStringAndSize(); the one empty bytes object -/
  emptyTuple : S → Option O × S
  fromString : List Nat → S → Except Err O × S
  decodeFS : List Nat → S → Except Err O × S
  newBytes : List Nat → S → Option O × S
  noBytes : O

section
variable {O S : Type} [DecidableEq O] (W : World O S)
/-- The answer of intern_constants(), *modified (`none` when the pointer is NULL) and the state. `none`: no answer. -/
abbrev Res (O S : Type) := Option (Except Err Unit × Option Bool × St O S)
def St.set (s : St O S) (t : O) (i : Nat) (v : O) : St O S := { s with tup := put s.tup t ((s.tup t).set i (some v)) }
/-- The loop of intern_constants() (:207-302) without the parts for Py_GIL_DISABLED; i places are left. rec_ is the call for an object inside. A NULL in the tuple is read through. -/
def loop_ (rec_ : O → Option Bool → St O S → Res O S) (t : O) : Nat → Option Bool → St O S → Res O S
  | 0, m, s => some (.ok (), m, s)
  | i + 1, m, s => match (s.tup t).getD i none with
    | none => none
    | some v => match W.sort v with
      | .str =>
        if Cin.should_ (W.text v) ≠ 0 then
          let w := v
          let r := W.intern v s.out
          let s := { s with out := r.2 }
          if w ≠ r.1 then loop_ rec_ t i (m.map fun _ => true) (s.set t i r.1) else loop_ rec_ t i m s
        else loop_ rec_ t i m s
      | .tuple => match rec_ v none s with
        | none => none
        | some (.error e, _, s) => some (.error e, m, s)
        | some (.ok _, _, s) => loop_ rec_ t i m s
      | .frozen => match W.toTuple v s.out with
        | (.error e, x) => some (.error e, m, { s with out := x })
        | (.ok (tmp, l), x) => match rec_ tmp (some false) { s with tup := put s.tup tmp (l.map some), out := x } with
          | none => none
          | some (.error e, _, s) => some (.error e, m, s)
          | some (.ok _, m', s) =>
            if m' = some true then match W.newSet tmp (s.tup tmp) s.out with
              | (.error e, x) => some (.error e, m, { s with out := x })
              | (.ok v, x) => loop_ rec_ t i (m.map fun _ => true) ({ s with out := x }.set t i v)
            else loop_ rec_ t i m s
      | .other => loop_ rec_ t i m s
/-- intern_constants() (:203-304); the first number is how deep it may call itself. -/
def consts_ : Nat → O → Option Bool → St O S → Res O S
  | 0, _, _, _ => none
  | n + 1, t, m, s => loop_ W (consts_ n) t (s.tup t).length m s

/-- intern_code_constants() (:688-711) -/
def internCode_ (depth : Nat) (con : Con O) (s : St O S) : Option (Except Err Unit × St O S) :=
  match W.strings con.names s with
  | (.error e, s) => some (.error e, s)
  | (.ok _, s) => match consts_ W depth con.consts none s with
    | none => none
    | some (.error e, _, s) => some (.error e, s)
    | some (.ok _, _, s) => some (W.strings con.lnames s)

/-- The search for the first traceable instruction (:572-580), n units from i on -/
def entry_ (units : List Unit2) : Nat → Nat → Nat
  | 0, i => i
  | n + 1, i => if (units.getD i (0, 0)).1 = 128 ∧ (units.getD i (0, 0)).2 &&& 7 ≠ 4 then i else entry_ units n (i + 1)
/-- init_code() (:510-595) in the build with the GIL: what con is afterwards, and the state. It returns 0. -/
def init_ (co : O) (con : Con O) (s : St O S) : Con O × St O S :=
  let nlocalsplus := (s.tup con.lnames).length
  let c := Cln.counts_ nlocalsplus (s.byt con.lkinds) (some 0) (some 0) (some 0)
  let con := if con.stacksize = 0 then { con with stacksize := 1 } else con
  let a := W.intern con.filename s.out
  let b := W.intern con.name a.2
  let d := W.intern con.qualname b.2
  let version := s.version
  let next := if version ≠ 0 then (version + 1) % 2 ^ 32 else version
  let units := unitsOf (s.byt con.code)
  let first := entry_ units units.length 0
  let units := W.quicken units units.length (W.special d.2) con.flags
  let code : Code O := {
    filename := a.1, name := b.1, qualname := d.1, flags := con.flags, firstlineno := con.firstlineno, linetable := con.linetable, consts := con.consts, names := con.names
    lnames := con.lnames, lkinds := con.lkinds, argcount := con.argcount, posonly := con.posonly, kwonly := con.kwonly, stacksize := con.stacksize, exctable := con.exctable
    nlocalsplus := nlocalsplus, nlocals := c.1.getD 0, framesize := wrap32 (nlocalsplus + con.stacksize + 10), ncellvars := c.2.1.getD 0, nfreevars := c.2.2.getD 0
    version := version, extras := true, firsttraceable := first, units := units }
  (con, W.notify .create co { s with code := put s.code co (some code), version := next, out := d.2 })
/-- _PyCode_New() (:713-761) -/
def new_ (depth : Nat) (con : Con O) (s : St O S) : Option (Except Err O × St O S) :=
  match internCode_ W depth con s with
  | none => none
  | some (.error e, s) => some (.error e, s)
  | some (.ok _, s) =>
    let r := if W.ranges s.out = false then W.removeColumns con.linetable s else (.ok con.linetable, s)
    match r with
    | (.error e, s) => some (.error e, s)
    | (.ok lines, s) =>
      let con := { con with linetable := lines }
      match W.newCode ((s.byt con.code).length / 2) s.out with
      | (none, x) => some (.error memory, { s with out := x })
      | (some co, x) => some (.ok co, (init_ W co con { s with out := x }).2)
/-- assert0 (:943-948) and linetable (:950-955) -/
def assert0 : List Nat := [128, 0, 0, 0, 80, 0, 103, 1]
def lines0 : List Nat := [1 <<< 7 ||| 13 <<< 3 ||| (4 - 1), 0]
/-- PyCode_NewEmpty() (:957-1012) -/
def empty_ (depth : Nat) (filename funcname : List Nat) (firstlineno : Int) (s : St O S) : Option (Except Err O × St O S) :=
  match W.emptyTuple s.out with
  | (none, x) => some (.error memory, { s with out := x })
  | (some nulltuple, x) => match W.fromString funcname x with
    | (.error e, x) => some (.error e, { s with out := x })
    | (.ok func, x) => match W.decodeFS filename x with
      | (.error e, x) => some (.error e, { s with out := x })
      | (.ok file, x) => match W.newBytes assert0 x with
        | (none, x) => some (.error memory, { s with out := x })
        | (some code, x) => match W.newBytes lines0 x with
          | (none, x) => some (.error memory, { s with out := x })
          | (some lines, x) =>
            new_ W depth { filename := file, name := func, qualname := func, flags := 0, code := code, firstlineno := firstlineno, linetable := lines, consts := nulltuple, names := nulltuple, lnames := nulltuple
                           lkinds := W.noBytes, exctable := W.noBytes, argcount := 0, posonly := 0, kwonly := 0, stacksize := 1 }
              { s with tup := put s.tup nulltuple [], byt := put (put (put s.byt code assert0) lines lines0) W.noBytes [], out := x }
end
end PyLean.CoreLibs.Cmk

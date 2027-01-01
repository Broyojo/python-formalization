import PyLean.CoreLibs.Cmk.Model

/-! The constructors of a code object: PyUnstable_Code_NewWithPosOnlyArgs(), PyUnstable_Code_New(), code.__new__() and code.replace(). Objects/codeobject.c:768-938, 2254-2371, 2728-2840, CPython 3.15.2, as it is written -/

namespace PyLean.CoreLibs.Cnw
open PyLean.CoreLibs.Flp (T cs)
open PyLean.CoreLibs.Cwx (Err)
open PyLean.CoreLibs.Cln (put memory setInfo_)
open PyLean.CoreLibs.Cin (wrap32)
open PyLean.CoreLibs.Cmk (Unit2 unitsOf Con Code St)

/-- The arguments of PyUnstable_Code_NewWithPosOnlyArgs(); an object is `none` for NULL. -/
structure Args (O : Type) where
  argcount : Int
  posonly : Int
  kwonly : Int
  nlocals : Int
  stacksize : Int
  flags : Int
  code : Option O
  consts : Option O
  names : Option O
  varnames : Option O
  freevars : Option O
  cellvars : Option O
  filename : Option O
  name : Option O
  qualname : Option O
  firstlineno : Int
  linetable : Option O
  exctable : Option O
  deriving DecidableEq
/-- An argument of an audit event: an object, or a C int -/
inductive Arg (O : Type) | obj (o : Option O) | int (n : Int)
  deriving DecidableEq
/-- What is outside. An answer comes with the state after it. -/
structure World (O S : Type) where
  /-- PyTuple_Check(), PyBytes_Check() -/
  isTuple : O → Bool
  isBytes : O → Bool
  /-- _PyOpcode_Caches -/
  caches : Nat → Nat
  /-- PyUnicode_Compare(a, b) == 0; the TypeError that it sets when a or b is no str (it returns -1 then) -/
  same : O → O → Bool
  unlike : O → O → Option Err
  /-- PyTuple_New(), PyBytes_FromStringAndSize(NULL, n), NULL with a MemoryError when there is no memory -/
  newTuple : Nat → S → Option O × S
  newBytes : Nat → S → Option O × S
  /-- _PyTuple_Resize(), _PyBytes_Resize(): the object from now on. What is called from here on gets first the exception that is set when it is called. -/
  cutTuple : Option Err → O → Nat → S → Except Err O × S
  cutBytes : Option Err → O → Nat → S → Except Err O × S
  /-- _PyCode_Validate(), entry codeparts-validate -/
  validate : Option Err → Con (Option O) → St O S → Except Err Unit
  /-- _PyCode_New(), entry codemake-new; `none`: no answer -/
  new : Option Err → Con (Option O) → St O S → Option (Except Err O × St O S)
  /-- PySys_Audit(event, format, ...) -/
  audit : T → List (Arg O) → St O S → Except Err Unit × St O S
  /-- validate_and_copy_tuple(), entry codeparts-copy-names -/
  copy : O → St O S → Except Err O × St O S
  /-- _PyCode_GetCode(), entry codebytes-plain -/
  getCode : O → St O S → Except Err O × St O S
  /-- get_localsplus_names(co, kind, num), entry codenames-kinds -/
  localNames : O → Nat → Nat → St O S → Except Err O × St O S

section
variable {O S : Type} [DecidableEq O] (W : World O S)
def bad (ok : O → Bool) : Option O → Bool | none => true | some o => !ok o
/-- The items of a tuple, where none is NULL -/
def items (s : St O S) (t : Option O) : List O := match t with | none => [] | some t => (s.tup t).filterMap id
/-- The loops over varnames (:804-808) and freevars (:832-836) -/
def fill_ (kind : Nat) : List O → Nat → List (Option O) × List Nat → List (Option O) × List Nat
  | [], _, a => a
  | name :: l, offset, a => fill_ kind l (offset + 1) (setInfo_ offset name kind a.1 a.2)
/-- The exception that is set after a call that sets e, or that sets none and leaves the one of before -/
def after_ (e before : Option Err) : Option Err := match e with | some e => some e | none => before
/-- The inner loop over varnames (:812-820), from j on: the place, or -1, and the exception that is set; the last argument is the one that is set before. The assert is not there in this build. -/
def find_ (name : O) : List O → Nat → Option Err → Int × Option Err
  | [], _, e => (-1, e)
  | v :: l, j, e => if W.same v name = true then (j, e) else find_ name l (j + 1) (after_ (W.unlike v name) e)
/-- The loop over cellvars (:809-831): offset, nlocalsplus, the names and the kinds; and the exception that is set -/
def cells_ (vars : List O) : List O → Nat × Nat × List (Option O) × List Nat → Option Err → (Nat × Nat × List (Option O) × List Nat) × Option Err
  | [], a, e => (a, e)
  | name :: l, (offset, n, names, kinds), e =>
    let r := find_ W name vars 0 e
    let argoffset := r.1
    let e := r.2
    if argoffset ≥ 0 then cells_ vars l (offset, n - 1, names, kinds.set argoffset.toNat (kinds.getD argoffset.toNat 0 ||| 0x40)) e
    else let r := setInfo_ offset name 0x40 names kinds; cells_ vars l (offset + 1, n, r.1, r.2) e
/-- The loop over the instructions (:844-864), at most k rounds from unit i on: the kinds, or the ValueError; `none`: a kind in front of the bytes is read and written. extended_arg is a C int. -/
def hidden_ (units : List Unit2) (n : Nat) : Nat → Nat → Int → List Nat → Option (Except Err (List Nat))
  | 0, _, _, kinds => some (.ok kinds)
  | k + 1, i, ext, kinds =>
    if i < units.length then
      let u := units.getD i (0, 0)
      let next := i + (1 + W.caches u.1)
      let oparg := wrap32 (wrap32 (ext * 256) + u.2)
      if u.1 = 67 then hidden_ units n k next oparg kinds else
      if u.1 = 84 then
        if oparg ≥ n then some (.error ("ValueError", cs "code: LOAD_FAST_AND_CLEAR oparg " ++ Cwx.int oparg ++ cs " out of range")) else
        if oparg < 0 then none else
        hidden_ units n k next 0 (kinds.set oparg.toNat (kinds.getD oparg.toNat 0 ||| 0x10))
      else hidden_ units n k next 0 kinds
    else some (.ok kinds)
/-- What follows when names and kinds are there (:874-920); exc is the exception that is set. -/
def finish_ (a : Args O) (nvars : Nat) (names kinds : O) (exc : Option Err) (s : St O S) : Option (Except Err O × St O S) :=
  let con : Con (Option O) := {
    filename := a.filename, name := a.name, qualname := a.qualname, flags := a.flags, code := a.code, firstlineno := a.firstlineno, linetable := a.linetable, consts := a.consts, names := a.names
    lnames := some names, lkinds := some kinds, argcount := a.argcount, posonly := a.posonly, kwonly := a.kwonly, stacksize := a.stacksize, exctable := a.exctable }
  match W.validate exc con s with
  | .error e => some (.error e, s)
  | .ok _ => if a.nlocals ≠ nvars then some (.error ("ValueError", cs "code: co_nlocals != len(co_varnames)"), s) else W.new exc con s
/-- PyUnstable_Code_NewWithPosOnlyArgs() (:768-920); file is the name __FILE__ of the source -/
def pos_ (file : T) (a : Args O) (s : St O S) : Option (Except Err O × St O S) :=
  if bad W.isTuple a.varnames ∨ bad W.isTuple a.cellvars ∨ bad W.isTuple a.freevars then some (.error ("SystemError", file ++ cs ":787: bad argument to internal function"), s) else
  let vars := items s a.varnames
  let cells := items s a.cellvars
  let free := items s a.freevars
  let total := vars.length + cells.length + free.length
  match W.newTuple total s.out with
  | (none, x) => some (.error memory, { s with out := x })
  | (some tn, x) => match W.newBytes total x with
    | (none, x) => some (.error memory, { s with out := x })
    | (some tk, x) =>
      let s := { s with out := x }
      let r := fill_ 0x20 vars 0 (List.replicate total none, List.replicate total 0)
      let ((offset, n, names, kinds), exc) := cells_ W vars cells (vars.length, total, r.1, r.2) none
      let r := fill_ 0x80 free offset (names, kinds)
      let h : Option (Except Err (List Nat)) :=
        if a.flags % 2 = 0 then
          match a.code with
          | none => none
          | some c => if W.isBytes c = false then none else let units := unitsOf (s.byt c); hidden_ W units n units.length 0 0 r.2
        else some (.ok r.2)
      match h with
      | none => none
      | some (.error e) => some (.error e, s)
      | some (.ok kinds) =>
        if n ≠ total then
          match W.cutTuple exc tn n s.out with
          | (.error e, x) => some (.error e, { s with out := x })
          | (.ok tn, x) => match W.cutBytes exc tk n x with
            | (.error e, x) => some (.error e, { s with out := x })
            | (.ok tk, x) => finish_ W a vars.length tn tk exc { s with tup := put s.tup tn (r.1.take n), byt := put s.byt tk (kinds.take n), out := x }
        else finish_ W a vars.length tn tk exc { s with tup := put s.tup tn r.1, byt := put s.byt tk kinds }
/-- PyUnstable_Code_New() (:922-938): the same arguments without posonlyargcount -/
def plain_ (file : T) (a : Args O) (s : St O S) : Option (Except Err O × St O S) := pos_ W file { a with posonly := 0 } s

/-- validate_and_copy_tuple() for freevars or cellvars of code.__new__(), or a new empty tuple for NULL (:2337-2348) -/
def copyOr_ (t : Option O) (s : St O S) : Except Err O × St O S := match t with
  | some t => W.copy t s
  | none => match W.newTuple 0 s.out with
    | (none, x) => (.error memory, { s with out := x })
    | (some t, x) => (.ok t, { s with tup := put s.tup t [], out := x })
/-- code_new_impl() (:2287-2371): code.__new__() after Argument Clinic, which gives NULL for freevars and cellvars when they are left out. The type is not looked at. -/
def init_ (file : T) (a : Args O) (s : St O S) : Option (Except Err O × St O S) :=
  let negative (what : String) := some (.error ("ValueError", cs "code: " ++ cs what ++ cs " must not be negative"))
  match W.audit (cs "code.__new__") [.obj a.code, .obj a.filename, .obj a.name, .int a.argcount, .int a.posonly, .int a.kwonly, .int a.nlocals, .int a.stacksize, .int a.flags] s with
  | (.error e, s) => some (.error e, s)
  | (.ok _, s) =>
    if a.argcount < 0 then (negative "argcount").map (·, s) else
    if a.posonly < 0 then (negative "posonlyargcount").map (·, s) else
    if a.kwonly < 0 then (negative "kwonlyargcount").map (·, s) else
    if a.nlocals < 0 then (negative "nlocals").map (·, s) else
    let copied (t : Option O) (s : St O S) : Option (Except Err O × St O S) := t.map fun t => W.copy t s
    match copied a.names s with
    | none => none
    | some (.error e, s) => some (.error e, s)
    | some (.ok names, s) => match copied a.varnames s with
      | none => none
      | some (.error e, s) => some (.error e, s)
      | some (.ok varnames, s) => match copyOr_ W a.freevars s with
        | (.error e, s) => some (.error e, s)
        | (.ok freevars, s) => match copyOr_ W a.cellvars s with
          | (.error e, s) => some (.error e, s)
          | (.ok cellvars, s) => pos_ W file { a with names := some names, varnames := some varnames, freevars := some freevars, cellvars := some cellvars } s

/-- The keyword arguments of code.replace(), `none` when one is left out -/
structure Changes (O : Type) where
  argcount : Option Int := none
  posonly : Option Int := none
  kwonly : Option Int := none
  nlocals : Option Int := none
  stacksize : Option Int := none
  flags : Option Int := none
  firstlineno : Option Int := none
  code : Option O := none
  consts : Option O := none
  names : Option O := none
  varnames : Option O := none
  freevars : Option O := none
  cellvars : Option O := none
  filename : Option O := none
  name : Option O := none
  qualname : Option O := none
  linetable : Option O := none
  exctable : Option O := none
/-- get_localsplus_names() where the argument is NULL (:2799-2819) -/
def namesOr_ (self : O) (t : Option O) (kind num : Nat) (s : St O S) : Except Err O × St O S := match t with
  | some t => (.ok t, s)
  | none => W.localNames self kind num s
/-- _PyCode_GetCode() where code is NULL (:2780-2787) -/
def codeOr_ (self : O) (t : Option O) (s : St O S) : Except Err O × St O S := match t with
  | some b => (.ok b, s)
  | none => W.getCode self s
/-- code_replace_impl() (:2756-2840) with the defaults (c_default, :2732-2749), for a code object with the fields co -/
def replace_ (file : T) (self : O) (co : Code O) (c : Changes O) (s : St O S) : Option (Except Err O × St O S) :=
  let argcount := c.argcount.getD co.argcount
  let posonly := c.posonly.getD co.posonly
  let kwonly := c.kwonly.getD co.kwonly
  let nlocals := c.nlocals.getD co.nlocals
  let stacksize := c.stacksize.getD co.stacksize
  let flags := c.flags.getD co.flags
  let firstlineno := c.firstlineno.getD co.firstlineno
  let positive (what : String) : Option (Except Err O × St O S) := some (.error ("ValueError", cs what ++ cs " must be a positive integer"), s)
  if argcount < 0 then positive "co_argcount" else
  if posonly < 0 then positive "co_posonlyargcount" else
  if kwonly < 0 then positive "co_kwonlyargcount" else
  if nlocals < 0 then positive "co_nlocals" else
  if stacksize < 0 then positive "co_stacksize" else
  if flags < 0 then positive "co_flags" else
  if firstlineno < 0 then positive "co_firstlineno" else
  match codeOr_ W self c.code s with
  | (.error e, s) => some (.error e, s)
  | (.ok code, s) =>
    let filename := c.filename.getD co.filename
    let name := c.name.getD co.name
    match W.audit (cs "code.__new__") [.obj (some code), .obj (some filename), .obj (some name), .int argcount, .int posonly, .int kwonly, .int nlocals, .int stacksize, .int flags] s with
    | (.error e, s) => some (.error e, s)
    | (.ok _, s) => match namesOr_ W self c.varnames 0x20 co.nlocals s with
      | (.error e, s) => some (.error e, s)
      | (.ok varnames, s) => match namesOr_ W self c.cellvars 0x40 co.ncellvars s with
        | (.error e, s) => some (.error e, s)
        | (.ok cellvars, s) => match namesOr_ W self c.freevars 0x80 co.nfreevars s with
          | (.error e, s) => some (.error e, s)
          | (.ok freevars, s) =>
            pos_ W file {
              argcount := argcount, posonly := posonly, kwonly := kwonly, nlocals := nlocals, stacksize := stacksize, flags := flags, code := some code, consts := some (c.consts.getD co.consts), names := some (c.names.getD co.names)
              varnames := some varnames, freevars := some freevars, cellvars := some cellvars, filename := some filename, name := some name, qualname := some (c.qualname.getD co.qualname), firstlineno := firstlineno
              linetable := some (c.linetable.getD co.linetable), exctable := some (c.exctable.getD co.exctable) } s
end
end PyLean.CoreLibs.Cnw

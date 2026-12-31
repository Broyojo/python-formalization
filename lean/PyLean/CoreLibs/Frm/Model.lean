import PyLean.CoreLibs.Flp.Model

/-! The frame object, Objects/frameobject.c (:972-1167, 1553-1629, 1854-2451), CPython 3.15.2, as it is written. The proxy of f_locals is in Flp, the setter of f_lineno in Bytecode/FrameObj.lean. -/

namespace PyLean.CoreLibs.Frm

open PyLean.CoreLibs.Flp (Exc T cs num)
/-- A number as %d writes it -/
def int (n : Int) : T := cs (toString n)

/-- _PyInterpreterFrame, what the functions read of it. owner: 0 a thread, 1 a generator, 2 the frame object, 3 the interpreter. fast: the places of co_localsplusnames; sp: stackpointer as a distance from the first of them, `none` for NULL; lasti: the number of the code unit at instr_ptr; closure: `none` when f_funcobj is no function; gen and gstate: the generator that the frame is a part of and its gi_frame_state, for owner 1. -/
structure IFr (O : Type) where
  owner : Nat
  code : O
  globals : Option O
  builtins : Option O
  locals : Option O
  fast : List (Option O)
  sp : Option Nat
  lasti : Int
  closure : Option (List O)
  obj : Option O
  gen : O
  gstate : Nat
  deriving DecidableEq
/-- PyFrameObject: frame is f_frame -/
structure FObj (O : Type) where
  frame : O
  back : Option O
  trace : Option O
  lines : Bool
  opcodes : Bool
  lineno : Int
  extra : Option O
  cache : Option O
  saved : Option O
  deriving DecidableEq
structure St (O S : Type) where
  ifr : O → IFr O
  objs : O → FObj O
  cells : O → Option O
  out : S
abbrev Op (O S α : Type) := St O S → Except (Exc O) α × St O S

/-- The outside. The first group cannot change; each call of the second one can raise and can change the state. -/
structure World (O S : Type) where
  none : O
  true : O
  false : O
  isStr : O → Bool
  isCell : O → Bool
  /-- the characters of a str -/
  text : O → T
  /-- tp_name -/
  typeName : O → T
  /-- of a code object: co_localsplusnames, co_localspluskinds, CO_OPTIMIZED, co_nfreevars, whether the first instruction is COPY_FREE_VARS, _co_firsttraceable, co_stacksize, co_framesize, co_filename, co_name -/
  names : O → List O
  kinds : O → List Nat
  optimized : O → Bool
  nfree : O → Nat
  copyFree : O → Bool
  firstTraceable : O → Nat
  stacksize : O → Nat
  framesize : O → Nat
  filename : O → O
  cname : O → O
  /-- PyCode_Addr2Line() -/
  line : O → Int → Int
  /-- the address of a frame object, as %p writes it -/
  address : O → T
  /-- the frames that `previous` leads to, from one to the next -/
  prevs : O → List O
  newDict : Op O S O
  /-- _PyFrame_MakeAndSetFrameObject() -/
  makeObject : O → Op O S O
  /-- _PyEval_SetOpcodeTrace() -/
  opcodeTrace : O → Bool → Op O S Unit
  /-- PySys_Audit("object.__getattr__", "Os", self, "f_code") -/
  audit : O → Op O S Unit
  repr : O → Op O S T
  str : O → Op O S T
  /-- what _PyGen_ClearFrame() does with a generator that was not started -/
  clearGen : O → Op O S Unit
  /-- _PyDict_LoadBuiltinsFromGlobals() and _PyFunction_FromConstructor() -/
  builtinsOf : O → Op O S O
  /-- PyUnicode_FromString() -/
  decode : List Nat → Op O S O

variable {O S : Type} [DecidableEq O]
/-- f_locals: an object, or a new proxy of a frame object -/
inductive Loc (O : Type) | obj (o : O) | proxy (f : O)
  deriving DecidableEq

def St.onFrame (s : St O S) (f : O) (g : IFr O → IFr O) : St O S := { s with ifr := fun x => if x = f then g (s.ifr f) else s.ifr x }
def St.onObj (s : St O S) (o : O) (g : FObj O → FObj O) : St O S := { s with objs := fun x => if x = o then g (s.objs o) else s.objs x }
/-- `o->f_frame` -/
def St.of (s : St O S) (o : O) : IFr O := s.ifr (s.objs o).frame

section
variable (W : World O S)

/-- framelocalsproxy_getval() (:43-82) of an interpreter frame -/
def getval_ (r : IFr O) (i : Nat) (s : St O S) : Option O := match r.fast.getD i none with
  | none => none
  | some v => if ((W.kinds r.code).getD i 0 = 0x80 ∨ (W.kinds r.code).getD i 0 &&& 0x40 ≠ 0) ∧ W.isCell v = true then s.cells v else some v
/-- _PyFrame_HasHiddenLocals() (:2249-2269), from the place i on -/
def hiddenLoop_ (r : IFr O) (s : St O S) : Nat → Nat → Bool
  | 0, _ => false
  | n + 1, i => if (W.kinds r.code).getD i 0 &&& 0x10 ≠ 0 then (if (getval_ W r i s).isSome = true then true else hiddenLoop_ r s n (i + 1)) else hiddenLoop_ r s n (i + 1)
def hasHidden_ (f : O) (s : St O S) : Bool := hiddenLoop_ W (s.ifr f) s (W.names (s.ifr f).code).length 0
/-- What frame_locals_get_impl() and _PyFrame_GetLocals() do for a frame without a proxy -/
def dictOf_ (f : O) (s : St O S) : Except (Exc O) (Loc O) × St O S := match (s.ifr f).locals with
  | some d => (.ok (.obj d), s)
  | none => match W.newDict s with
    | (.error e, s) => (.error e, s)
    | (.ok d, s) => (.ok (.obj d), s.onFrame f fun r => { r with locals := some d })
/-- frame_locals_get_impl() (:972-994) -/
def localsGet_ (o : O) (s : St O S) : Except (Exc O) (Loc O) × St O S :=
  if W.optimized (s.of o).code = false ∧ hasHidden_ W (s.objs o).frame s = false then dictOf_ W (s.objs o).frame s else (.ok (.proxy o), s)
/-- PyFrame_GetLocals() (:2413-2418) -/
def cLocals_ (o : O) (s : St O S) : Except (Exc O) (Loc O) × St O S := localsGet_ W o s
/-- _PyFrame_GetFrameObject() -/
def frameObject_ (f : O) (s : St O S) : Except (Exc O) O × St O S := match (s.ifr f).obj with | some o => (.ok o, s) | none => W.makeObject f s
/-- _PyFrame_GetLocals() (:2272-2298) of an interpreter frame -/
def getLocals_ (f : O) (s : St O S) : Except (Exc O) (Loc O) × St O S :=
  if W.optimized (s.ifr f).code = false ∧ hasHidden_ W f s = false then dictOf_ W f s else match frameObject_ W f s with
  | (.error e, s) => (.error e, s)
  | (.ok o, s) => (.ok (.proxy o), s)

/-- PyUnstable_InterpreterFrame_GetLine() (Python/frame.c:147-151) -/
def line_ (o : O) (s : St O S) : Int := W.line (s.of o).code ((s.of o).lasti * 2)
/-- PyFrame_GetLineNumber() (:996-1014) -/
def lineNumber_ (o : O) (s : St O S) : Int × St O S :=
  if (s.objs o).lineno = -1 then
    let l := line_ W o s
    let s := s.onObj o fun r => { r with lineno := l }
    if l < 0 then (-1, s.onObj o fun r => { r with lineno := 0 })
    else if l > 0 then (l, s) else (line_ W o s, s)
  else if (s.objs o).lineno > 0 then ((s.objs o).lineno, s) else (line_ W o s, s)
/-- frame_lineno_get_impl() (:1024-1033): `none` is None. -/
def linenoGet_ (o : O) (s : St O S) : Option Int × St O S := match lineNumber_ W o s with | (n, s) => if n < 0 then (none, s) else (some n, s)
/-- frame_lasti_get_impl() (:1043-1052), PyFrame_GetLasti() (:2434-2444) -/
def lastiGet_ (o : O) (s : St O S) : Int := if (s.of o).lasti * 2 < 0 then -1 else (s.of o).lasti * 2
def getLasti_ (o : O) (s : St O S) : Int := if (s.of o).lasti < 0 then -1 else (s.of o).lasti * 2

/-- frame_globals_get_impl() (:1062-1071), frame_builtins_get_impl() (:1081-1090) -/
def globalsGet_ (o : O) (s : St O S) : O := match (s.of o).globals with | none => W.none | some g => g
def builtinsGet_ (o : O) (s : St O S) : O := match (s.of o).builtins with | none => W.none | some g => g
/-- PyFrame_GetGlobals(), PyFrame_GetBuiltins() (:2420-2432) -/
def cGlobals_ (o : O) (s : St O S) : O := globalsGet_ W o s
def cBuiltins_ (o : O) (s : St O S) : O := builtinsGet_ W o s
/-- PyFrame_GetCode() (:2381-2391), frame_code_get_impl() (:1099-1107) -/
def getCode_ (o : O) (s : St O S) : O := (s.of o).code
def codeGet_ (o : O) (s : St O S) : Except (Exc O) O × St O S := match W.audit o s with | (.error e, s) => (.error e, s) | (.ok (), s) => (.ok (getCode_ o s), s)
/-- frame_generator_get_impl() (:1898-1907), PyFrame_GetGenerator() (:2446-2451) -/
def generatorGet_ (o : O) (s : St O S) : O := if (s.of o).owner = 1 then (s.of o).gen else W.none
def cGenerator_ (o : O) (s : St O S) : O := generatorGet_ W o s

/-- _PyFrame_IsIncomplete() and _PyFrame_GetFirstComplete() (Include/internal/pycore_interpframe.h:259-277) -/
def incomplete_ (f : O) (s : St O S) : Bool := if (s.ifr f).owner ≥ 3 then true else decide ((s.ifr f).owner ≠ 1 ∧ (s.ifr f).lasti < W.firstTraceable (s.ifr f).code)
def firstComplete_ (s : St O S) : List O → Option O
  | [] => none
  | f :: l => if incomplete_ W f s = true then firstComplete_ s l else some f
/-- PyFrame_GetBack() (:2394-2411): `none` is NULL without an exception. frame_back_get_impl() (:1115-1124) -/
def getBack_ (o : O) (s : St O S) : Except (Exc O) (Option O) × St O S := match (s.objs o).back with
  | some b => (.ok (some b), s)
  | none => match firstComplete_ W s (W.prevs (s.objs o).frame) with
    | none => (.ok none, s)
    | some f => match frameObject_ W f s with
      | (.error e, s) => (.error e, s)
      | (.ok b, s) => (.ok (some b), s)
def backGet_ (o : O) (s : St O S) : Except (Exc O) O × St O S := match getBack_ W o s with
  | (.error e, s) => (.error e, s)
  | (.ok none, s) => (.ok W.none, s)
  | (.ok (some b), s) => (.ok b, s)
/-- _PyFrame_IsEntryFrame() (:2372-2379) -/
def isEntry_ (o : O) (s : St O S) : Bool := match W.prevs (s.objs o).frame with | [] => false | f :: _ => decide ((s.ifr f).owner = 3)

/-- frame_trace_get_impl() (:1854-1863), frame_trace_set_impl() (:1873-1887); the value is NULL to delete. -/
def traceGet_ (o : O) (s : St O S) : O := match (s.objs o).trace with | none => W.none | some t => t
def traceSet_ (o : O) (value : Option O) (s : St O S) : Except (Exc O) Unit × St O S :=
  let value := if value = some W.none then none else value
  if value ≠ (s.objs o).trace then
    let s := s.onObj o fun r => { r with trace := value }
    if value ≠ none ∧ (s.objs o).opcodes = true then W.opcodeTrace o true s else (.ok (), s)
  else (.ok (), s)
/-- frame_trace_opcodes_get_impl() (:1134-1139), frame_trace_opcodes_set_impl() (:1147-1167) -/
def opcodesGet_ (o : O) (s : St O S) : O := if (s.objs o).opcodes = true then W.true else W.false
def opcodesSet_ (o value : O) (s : St O S) : Except (Exc O) Unit × St O S :=
  if ¬(value = W.true ∨ value = W.false) then (.error (.msg "TypeError" (cs "attribute value type must be bool")), s)
  else if value = W.true then
    let s := s.onObj o fun r => { r with opcodes := true }
    if (s.objs o).trace ≠ none then W.opcodeTrace o true s else (.ok (), s)
  else W.opcodeTrace o false (s.onObj o fun r => { r with opcodes := false })

/-- frame_is_suspended() (:1621-1629) -/
def isSuspended_ (o : O) (s : St O S) : Bool := if (s.of o).owner = 1 then decide ((s.of o).gstate ≥ 1 ∧ (s.of o).gstate ≤ 3) else false
/-- frame_tp_clear() (:1976-1996): the loop takes away what stands below stackpointer, from the top on. -/
def dropLoop_ : Nat → List (Option O) → List (Option O)
  | 0, l => l
  | n + 1, l => dropLoop_ n (l.set n none)
def tpClear_ (o : O) (s : St O S) : St O S :=
  let s := s.onObj o fun r => { r with trace := none, extra := none, cache := none, saved := none }
  s.onFrame (s.objs o).frame fun r => { r with fast := dropLoop_ (r.sp.getD 0) r.fast, sp := some 0, locals := none }
/-- frame_clear_impl() (:2005-2025), with _PyGen_ClearFrame() (Objects/genobject.c:178-203) -/
def clear_ (o : O) (s : St O S) : Except (Exc O) O × St O S :=
  if (s.of o).owner = 1 then
    let g := (s.of o).gstate
    if g = 5 then (.ok W.none, s)
    else if g = 4 then (.error (.msg "RuntimeError" (cs "cannot clear an executing frame")), s)
    else if g ≥ 1 ∧ g ≤ 3 then (.error (.msg "RuntimeError" (cs "cannot clear an suspended frame")), s)
    else match W.clearGen (s.of o).gen s with | (.error e, s) => (.error e, s) | (.ok (), s) => (.ok W.none, s)
  else if (s.of o).owner = 0 then (.error (.msg "RuntimeError" (cs "cannot clear an executing frame")), s)
  else (.ok W.none, tpClear_ o s)

/-- frame___sizeof___impl() (:2034-2043): offsetof(PyFrameObject, _f_frame_data) is 72 and offsetof(_PyInterpreterFrame, localsplus) is 80, so FRAME_SPECIALS_SIZE is 10. -/
def sizeof_ (o : O) (s : St O S) : Int := 72 + 80 + ((W.framesize (s.of o).code : Int) - 10) * 8
/-- frame_repr() (:2045-2058) -/
def repr_ (o : O) (s : St O S) : Except (Exc O) T × St O S := match lineNumber_ W o s with
  | (n, s) => let code := (s.of o).code; match W.repr (W.filename code) s with
    | (.error e, s) => (.error e, s)
    | (.ok file, s) => match W.str (W.cname code) s with
      | (.error e, s) => (.error e, s)
      | (.ok name, s) => (.ok (cs "<frame at " ++ W.address o ++ cs ", file " ++ file ++ cs ", line " ++ int n ++ cs ", code " ++ name ++ cs ">"), s)

/-- _PyFrame_New_NoTrack() (:2111-2129): the number of places behind the head, and the fields that are set -/
def newNoTrack_ (code data : O) : Nat × FObj O :=
  ((W.names code).length + W.stacksize code, { frame := data, back := none, trace := none, lines := true, opcodes := false, lineno := 0, extra := none, cache := none, saved := none })
/-- init_frame() (:2102-2109) with _PyFrame_Initialize() (Include/internal/pycore_interpframe.h:186-216) -/
def initFrame_ (code globals builtins : O) (locals : Option O) : IFr O :=
  { owner := 0, code := code, globals := some globals, builtins := some builtins, locals := locals, fast := List.replicate (W.names code).length none, sp := some (W.names code).length, lasti := 0, closure := some [], obj := none, gen := W.none, gstate := 0 }
/-- PyFrame_New() (:2131-2169): a new frame object with the frame in it, data -/
def new_ (code globals : O) (locals : Option O) (data : O) (s : St O S) : Except (Exc O) (FObj O × IFr O) × St O S := match W.builtinsOf globals s with
  | (.error e, s) => (.error e, s)
  | (.ok b, s) =>
    let f := (newNoTrack_ W code data).2
    let r := initFrame_ W code globals b locals
    (.ok (f, { r with owner := 2, lasti := W.firstTraceable code + 1 }), s)

/-- frame_init_get_vars() (:2171-2197); PyUnstable_Code_GetFirstFree() is co_nlocalsplus - co_nfreevars. -/
def fillLoop_ (offset : Nat) : List O → Nat → List (Option O) → List (Option O)
  | [], _, l => l
  | c :: cs, i, l => fillLoop_ offset cs (i + 1) (l.set (offset + i) (some c))
def initVars_ (f : O) (s : St O S) : St O S :=
  let r := s.ifr f
  match r.closure with
  | none => s
  | some c => if ¬(r.lasti < 0 ∧ W.copyFree r.code = true) then s else
    s.onFrame f fun r => { r with fast := fillLoop_ ((W.names r.code).length - W.nfree r.code) (c.take (W.nfree r.code)) 0 r.fast, lasti := 0 }
/-- frame_get_var() (:2200-2246): `none` is 0, else what is put to *pvalue. -/
def getVar_ (f : O) (i : Nat) (s : St O S) : Option (Option O) :=
  let r := s.ifr f
  let kind := (W.kinds r.code).getD i 0
  if kind &&& 0x80 ≠ 0 ∧ W.optimized r.code = false then none else
  some (if r.sp = none ∨ r.sp.getD 0 > i then
    let value := r.fast.getD i none
    if kind &&& 0x80 ≠ 0 then value.bind s.cells
    else if kind &&& 0x40 ≠ 0 then value.bind fun v => if W.isCell v = true then s.cells v else some v
    else value
  else none)
/-- PyFrame_GetVar() (:2301-2332) -/
def missing_ (name : O) (s : St O S) : Except (Exc O) O × St O S := match W.repr name s with
  | (.error e, s) => (.error e, s)
  | (.ok t, s) => (.error (.msg "NameError" (cs "variable " ++ t ++ cs " does not exist")), s)
def varLoop_ (f name : O) (s : St O S) : List (O × Nat) → Except (Exc O) O × St O S
  | [] => missing_ W name s
  | (n, i) :: l => if W.text n ≠ W.text name then varLoop_ f name s l else match getVar_ W f i s with
    | none => missing_ W name s
    | some none => missing_ W name s
    | some (some v) => (.ok v, s)
def getVarNamed_ (o name : O) (s : St O S) : Except (Exc O) O × St O S :=
  if W.isStr name = false then (.error (.msg "TypeError" (cs "name must be str, not " ++ W.typeName name)), s) else
  let f := (s.objs o).frame
  let s := initVars_ W f s
  varLoop_ W f name s (W.names (s.ifr f).code).zipIdx
/-- PyFrame_GetVarString() (:2335-2345) -/
def getVarString_ (o : O) (name : List Nat) (s : St O S) : Except (Exc O) O × St O S := match W.decode name s with
  | (.error e, s) => (.error e, s)
  | (.ok n, s) => getVarNamed_ W o n s

/-- PyFrame_FastToLocalsWithError(), PyFrame_FastToLocals(), PyFrame_LocalsToFast() (:2348-2370): the bodies are constant. -/
def fastToLocalsWithError_ (_ : O) (s : St O S) : Int × St O S := (0, s)
def fastToLocals_ (_ : O) (s : St O S) : Unit × St O S := ((), s)
def localsToFast_ (_ : O) (_ : Int) (s : St O S) : Unit × St O S := ((), s)
end

/-- explain_incompatible_stack() (:1553-1578): `none` where Py_UNREACHABLE() stands. The kind of the top is the three lowest bits; UNINITIALIZED is -2, OVERFLOWED -1. -/
def explain_ (to : Int) : Option String :=
  if to = -1 then some "stack is too deep to analyze"
  else if to = -2 then some "can't jump into an exception handler, or code may be unreachable"
  else match to % 8 with
    | 2 => some "can't jump into an 'except' block as there's no exception"
    | 5 => some "can't jump into a re-raising block as there's no location"
    | 3 => some "incompatible stacks"
    | 4 => some "incompatible stacks"
    | 1 => some "can't jump into the body of a for loop"
    | _ => none
end PyLean.CoreLibs.Frm

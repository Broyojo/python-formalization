import PyLean.CoreLibs.Exs.Deep

/-! Python/traceback.c, CPython 3.15.2, as it is written: the traceback object, and how a frame gets into the traceback of an exception -/

namespace PyLean.CoreLibs.Tbo

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt PyLean.CoreLibs.Exs
open PyLean.CoreLibs.Cvar (step)
open PyLean.CoreLibs.Osv (u8)

variable {O S α β : Type}

structure World (O S : Type) extends Exs.World O S where
  valueError : O
  /-- PyTraceBack_Check(), PyFrame_Check() -/
  isTb : O → St O S → Bool
  isFrame : O → St O S → Bool
  /-- The fields of a traceback: tb_next (NULL is `none`), tb_frame, tb_lasti, tb_lineno; `self->tb_next = v` -/
  next : O → St O S → Option O
  frame : O → St O S → O
  lasti : O → St O S → Int
  lineno : O → St O S → Int
  setNext : O → Option O → St O S → St O S
  /-- PyObject_GC_New() with tb_next, tb_frame, tb_lasti, tb_lineno -/
  newTb : Option O → O → Int → Int → Fx O S O
  /-- PyCode_Addr2Line() of the code of a frame; _PyInterpreterFrame_LASTI() of a frame, in instructions -/
  lineAt : O → Int → St O S → Int
  instr : O → St O S → Int
  /-- PyLong_FromLong(); Py_BuildValue() of a list of str -/
  int : Int → Fx O S O
  strList : List String → Fx O S O
  /-- PyDict_New(); PyCode_NewEmpty(filename, funcname, line); PyFrame_New(tstate, code, globals, NULL); `frame->f_lineno = line` -/
  newDict : Fx O S O
  newCode : (file func : List Nat) → Int → Fx O S O
  newFrame : (code globals : O) → Fx O S O
  setLine : O → Int → St O S → St O S

section
variable [DecidableEq O] (W : World O S)
/-- tb_create_raw() (:79-98) -/
def create_ (next frame : Option O) (lasti lineno : Int) : P O S (Option O) := withS fun s =>
  let bad : P O S (Option O) := do badCallAt_ W.toWorld (u8 "Python/traceback.c") 86; return none
  match frame with
  | none => bad
  | some f => if (∃ n, next = some n ∧ W.isTb n s = false) ∨ W.isFrame f s = false then bad else call_ (W.newTb next f lasti lineno)
/-- tb_new_impl() (:112-127) -/
def new_ (next : O) (frame : Option O) (lasti lineno : Int) : P O S (Option O) := withS fun s =>
  if next = W.none then create_ W none frame lasti lineno
  else if W.isTb next s = false then format_ W.toWorld W.typeError [.t "expected traceback object or None, got '", .t (W.tpName (W.typeOf next s) s), .t "'"]
  else create_ W (some next) frame lasti lineno
/-- tb_dir() (:129-134) -/
def dir_ : P O S (Option O) := call_ (W.strList ["tb_frame", "tb_next", "tb_lasti", "tb_lineno"])
/-- traceback_tb_next_get_impl() (:142-151) -/
def getNext_ (t : O) (s : St O S) : O := (W.next t s).getD W.none
/-- tb_get_lineno() (:153-160) -/
def codeLine_ (t : O) (s : St O S) : Int := W.lineAt (W.frame t s) (W.lasti t s) s
/-- tb_lineno_get() (:162-174) -/
def getLineno_ (t : O) : P O S (Option O) := withS fun s =>
  if W.lineno t s = -1 then
    let n := codeLine_ W t s
    if n < 0 then return some W.none else call_ (W.int n)
  else call_ (W.int (W.lineno t s))
/-- `while (cursor)` (:203-214): whether it comes to self -/
def meets_ (self : O) (v : Option O) : P O S Bool := loop (fun c => withS fun s => match c with
  | none => return .inr false
  | some c => if c = self then return .inr true else return .inl (W.next c s)) v
/-- traceback_tb_next_set_impl() (:183-221): 0, or -1 with an exception. NULL is the value of `del`. -/
def setNext_ (self : O) (v : Option O) : P O S Int := withS fun s => match v with
  | none => do let _ ← format_ W.toWorld W.typeError [.t "can't delete tb_next attribute"]; return -1
  | some v =>
    let go (v : Option O) : P O S Int := do
      if ← meets_ W self v then do let _ ← format_ W.toWorld W.valueError [.t "traceback loop detected"]; return -1
      else do step (W.setNext self v); return 0
    if v = W.none then go none
    else if W.isTb v s = false then do
      let _ ← format_ W.toWorld W.typeError [.t "expected traceback object, got '", .t (W.tpName (W.typeOf v s) s), .t "'"]
      return -1
    else go (some v)
/-- _PyTraceBack_FromFrame() (:311-318); a code unit has two bytes. -/
def fromFrame_ (next : Option O) (frame : O) : P O S (Option O) := withS fun s => create_ W next (some frame) (W.instr frame s * 2) (-1)
/-- PyTraceBack_Here() (:321-337) -/
def here_ (frame : O) : P O S Int := do
  match ← getRaised_ W.toWorld with
  | none => crash
  | some e => withS fun s => do
    match ← fromFrame_ W (W.tb e s) frame with
    | none => do chain1_ W.toWorld (some e); return -1
    | some b => do
      let _ ← call_ (W.setTb e b)
      setRaised_ W.toWorld (some e)
      return 0
/-- _PyTraceback_Add() (:340-374) -/
def add_ (func file : List Nat) (line : Int) : P O S Unit := do
  let e ← getRaised_ W.toWorld
  match ← call_ W.newDict with
  | none => chain1_ W.toWorld e
  | some g => match ← call_ (W.newCode file func line) with
    | none => chain1_ W.toWorld e
    | some c => match ← call_ (W.newFrame c g) with
      | none => chain1_ W.toWorld e
      | some f => do
        step (W.setLine f line)
        setRaised_ W.toWorld e
        let _ ← here_ W f
        return ()
end
end PyLean.CoreLibs.Tbo

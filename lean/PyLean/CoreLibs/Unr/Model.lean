import PyLean.CoreLibs.Exs.Deep

/-! Python/errors.c, CPython 3.15.2, as it is written: exceptions that nobody can handle, sys.unraisablehook and its default -/

namespace PyLean.CoreLibs.Unr

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt PyLean.CoreLibs.Exs
open PyLean.CoreLibs.Cvar (step)
open PyLean.CoreLibs.Osv (u8)

variable {O S α β : Type}

structure World (O S : Type) extends Exs.World O S where
  /-- _PyStructSequence_InitBuiltin() with name, doc and field names; PyStructSequence_New() of that type with these fields; Py_IS_TYPE(); the fields -/
  initArgs : String → String → List (String × String) → Nat → Fx O S Unit
  newArgs : O × O × O × O × O → Fx O S O
  isArgs : O → St O S → Bool
  fields : O → St O S → O × O × O × O × O
  /-- PyFile_WriteObject(x, file, Py_PRINT_RAW if raw), PyFile_WriteString(), _PyFile_Flush(), PyTraceBack_Print() -/
  write : (file x : O) → (raw : Bool) → Fx O S Unit
  writeStr : (file : O) → String → Fx O S Unit
  flush : O → Fx O S Unit
  tbPrint : (tb file : O) → Fx O S Unit
  /-- traceback._print_exception_bltin; PyCallable_Check(); a call with two arguments -/
  printFn : Fx O S O
  callable : O → St O S → Bool
  call2 : O → O → O → Fx O S O
  isTb : O → St O S → Bool
  isType : O → St O S → Bool
  moduleOf : O → Fx O S O
  qualname : O → Fx O S O
  isStr : O → St O S → Bool
  eqStr : O → String → St O S → Bool
  /-- PySys_GetOptionalAttr() of stderr and of unraisablehook: NULL when sys has none -/
  stderr : Fx O S (Option O)
  hook : Fx O S (Option O)
  audit : (hook args : O) → Fx O S Unit
  /-- PyThreadState_GetFrame(), and _PyTraceBack_FromFrame(NULL, frame) of it -/
  frameTb : St O S → Option (Fx O S O)

def argsDoc : String := "UnraisableHookArgs\n\nType used to pass arguments to sys.unraisablehook."
def argsFields : List (String × String) := [("exc_type", "Exception type"), ("exc_value", "Exception value"), ("exc_traceback", "Exception traceback"), ("err_msg", "Error message"), ("object", "Object causing the exception")]

section
variable [DecidableEq O] (W : World O S)
/-- _PyErr_InitTypes() (:1408-1417): nothing, or the text of the status -/
def initTypes_ : P O S (Option String) := do
  match ← call_ (W.initArgs "UnraisableHookArgs" argsDoc argsFields 5) with
  | none => return some "failed to initialize UnraisableHookArgs type"
  | some _ => return none
/-- make_unraisable_hook_args() (:1427-1459) -/
def makeArgs_ (t v b msg obj : Option O) : P O S (Option O) := do
  match ← call_ (W.newArgs (t.getD W.none, v.getD W.none, b.getD W.none, msg.getD W.none, obj.getD W.none)) with
  | none => return none
  | some a => withS fun s => match s.cur with | some _ => return none | none => return some a
/-- `x != NULL && x != Py_None` -/
def obj_ (x : Option O) (p : P O S α) (q : O → P O S α) : P O S α := match x with | none => p | some x => if x = W.none then p else q x
/-- `if (f < 0) return -1;`, and what comes behind it -/
def wr_ (f : Fx O S Unit) (k : P O S Bool) : P O S Bool := do match ← call_ f with | none => return false | some _ => k
def clr_ (k : P O S α) : P O S α := do step (fun s => s.set none); k
/-- :1580-1608 -/
def end_ (v : Option O) (f : O) : P O S Bool :=
  let fin := wr_ (W.writeStr f "\n") (wr_ (W.flush f) (return true))
  obj_ W v fin fun v => wr_ (W.writeStr f ": ") (do
    match ← call_ (W.write f v true) with
    | none => clr_ (wr_ (W.writeStr f "<exception str() failed>") fin)
    | some _ => fin)
/-- :1562-1578 -/
def qual_ (t : O) (v : Option O) (f : O) : P O S Bool := withS fun s => if W.isType t s = false then crash else do
  let unknown := clr_ (wr_ (W.writeStr f "<unknown>") (end_ W v f))
  match ← call_ (W.qualname t) with
  | none => unknown
  | some q => withS fun s => if W.isStr q s = false then unknown else wr_ (W.write f q true) (end_ W v f)
/-- :1532-1560 -/
def class_ (t : O) (v : Option O) (f : O) : P O S Bool := do
  let unknown := clr_ (wr_ (W.writeStr f "<unknown>") (qual_ W t v f))
  match ← call_ (W.moduleOf t) with
  | none => unknown
  | some m => withS fun s => if W.isStr m s = false then unknown else
    if W.eqStr m "builtins" s = true ∨ W.eqStr m "__main__" s = true then qual_ W t v f else wr_ (W.write f m true) (wr_ (W.writeStr f ".") (qual_ W t v f))
/-- :1515-1530 -/
def byC_ (t v b : Option O) (f : O) : P O S Bool :=
  let rest := obj_ W t (return false) fun t => class_ W t v f
  clr_ (obj_ W b rest fun b => do match ← call_ (W.tbPrint b f) with | none => clr_ rest | some _ => rest)
/-- :1495-1514 -/
def print_ (t v b : Option O) (f : O) : P O S Bool := do
  match ← call_ W.printFn with
  | none => byC_ W t v b f
  | some g => withS fun s => if W.callable g s = false then byC_ W t v b f else match v with
    | none => crash
    | some x => do match ← call_ (W.call2 g x f) with | none => byC_ W t v b f | some _ => return true
/-- write_unraisable_exc_file() (:1469-1608) -/
def file_ (t v b msg obj : Option O) (f : O) : P O S Bool :=
  let print := print_ W t v b f
  obj_ W obj (obj_ W msg print fun m => wr_ (W.write f m true) (wr_ (W.writeStr f ":\n") print)) fun o =>
    let nl := wr_ (W.writeStr f "\n") print
    let body : P O S Bool := do match ← call_ (W.write f o false) with | none => clr_ (wr_ (W.writeStr f "<object repr() failed>") nl) | some _ => nl
    obj_ W msg (wr_ (W.writeStr f "Exception ignored in: ") body) fun m => wr_ (W.write f m true) (wr_ (W.writeStr f ": ") body)
/-- write_unraisable_exc() (:1611-1630) -/
def exc_ (t v b msg obj : Option O) : P O S Bool := do
  match ← call_ W.stderr with
  | none => return false
  | some f => obj_ W f (return true) (file_ W t v b msg obj)
/-- _PyErr_WriteUnraisableDefaultHook() (:1633-1656) -/
def default_ (a : O) : P O S (Option O) := withS fun s => if W.isArgs a s = false then do
    setString_ W.toWorld W.typeError (u8 "sys.unraisablehook argument type must be UnraisableHookArgs"); return none
  else do
    let (t, v, b, msg, obj) := W.fields a s
    if ← exc_ W (some t) (some v) (some b) (some msg) (some obj) then return some W.none else return none
/-- :1767-1779 -/
def last_ (t v b msg obj : Option O) : P O S Unit := do let _ ← exc_ W t v b msg obj; clr_ (return ())
/-- :1756-1766 -/
def error_ (m : String) (obj : Option O) : P O S Unit := do
  let msg ← call_ (W.fromString (u8 m))
  let r ← fetch_ W.toWorld
  last_ W r.1 r.2.1 r.2.2 msg obj
/-- :1713-1753 -/
def hook_ (t v b msg obj : Option O) : P O S Unit := do
  match ← makeArgs_ W t v b msg obj with
  | none => error_ W "Exception ignored while building sys.unraisablehook arguments" obj
  | some a => match ← call_ W.hook with
    | none => error_ W "Exception ignored in sys.unraisablehook" none
    | some none => last_ W t v b msg obj
    | some (some h) => match ← call_ (W.audit h a) with
      | none => error_ W "Exception ignored in audit hook" none
      | some _ => if h = W.none then last_ W t v b msg obj else do
        match ← call_ (W.callOne h a) with
        | none => error_ W "Exception ignored in sys.unraisablehook" (some h)
        | some _ => clr_ (return ())
/-- :1706-1711 -/
def text_ (f : Option (List (Pc O))) (t v b obj : Option O) : P O S Unit := match f with
  | none => hook_ W t v b none obj
  | some f => do match ← call_ (W.fmt f) with | none => clr_ (hook_ W t v b none obj) | some m => hook_ W t v b (some m) obj
/-- format_unraisable_v() (:1671-1779) -/
def unraisable_ (d : Nat) (f : Option (List (Pc O))) (obj : Option O) : P O S Unit := do
  let r ← fetch_ W.toWorld
  if r.1 = none then last_ W none r.2.1 r.2.2 none obj else
    let go (b : Option O) : P O S Unit := do
      let r ← normalize_ W.toWorld d r.1 r.2.1 b
      obj_ W r.2.2 (text_ W f r.1 r.2.1 r.2.2 obj) fun b => withS fun s => if W.isTb b s = false then text_ W f r.1 r.2.1 (some b) obj else match r.2.1 with
        | none => crash
        | some v => do match ← call_ (W.setTb v b) with | none => clr_ (text_ W f r.1 (some v) (some b) obj) | some _ => text_ W f r.1 (some v) (some b) obj
    match r.2.2 with
    | some b => go (some b)
    | none => withS fun s => match W.frameTb s with
      | none => go none
      | some g => do match ← call_ g with | none => clr_ (go none) | some b => go (some b)
/-- PyErr_FormatUnraisable() (:1781-1789), format_unraisable() (:1791-1799), PyErr_WriteUnraisable() (:1801-1805) -/
def formatUnraisable_ (d : Nat) (f : Option (List (Pc O))) : P O S Unit := unraisable_ W d f none
def formatObj_ (d : Nat) (obj : Option O) (f : Option (List (Pc O))) : P O S Unit := unraisable_ W d f obj
def writeUnraisable_ (d : Nat) (obj : Option O) : P O S Unit := formatObj_ W d obj none
end
end PyLean.CoreLibs.Unr

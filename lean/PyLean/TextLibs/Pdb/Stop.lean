import PyLean.TextLibs.Pdb.Chain

/-! Lib/pdb.py: what the Bdb calls when the program stops, set_trace, the handler of SIGINT, and interaction -/

namespace PyLean.TextLibs.Pdb

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T E err W numE dget dset ddel strip)

/-- `set_trace` (:573-581) and that of the Bdb, whose self.reset() is the one of Pdb; caller is sys._getframe().f_back, which is always a frame -/
def setTraceP (env : Env) (caller : Nat) (frame : Option Nat) (commands : Option (List T)) : C Unit := do
  modify fun s => { s with last := true }
  let frame := frame.getD caller
  match commands with
  | some c => modify fun s => { s with rc := s.rc ++ c }
  | none => pure ()
  if (← get).w.enter ≠ none then return ()
  modify fun s => { s with w := Bd.setTrace (some caller) (some frame) s.w }
  forget env
/-- `sigint_handler` (:634-639); self is the frame of the handler itself. -/
def sigint (env : Env) (self : Nat) (frame : Option Nat) : C Unit := do
  if (← get).allowInt = true then raise ⟨"KeyboardInterrupt", []⟩ else
  message (cs "\nProgram interrupted. (Use 'cont' to resume).")
  modify fun s => { s with w := Bd.setStep s.w }
  setTraceP env self frame none
/-- self.interaction -/
abbrev Inter := Option Nat → Option (List TbE) ⊕ Nat → C Unit
/-- `user_call` (:696-703); the argument list is not read. -/
def userCall (d : Bd.Dbg) (inter : Inter) (f : Nat) : C Unit := do
  let s ← get
  if s.waitMain = true then return ()
  if Bd.stopHere d f s.w = true then
    message (cs "--Call--")
    inter (some f) (.inl none)
/-- `user_line` and `user_opcode` (:705-721) -/
def userLine (env : Env) (inter : Inter) (f : Nat) : C Unit := do
  let s ← get
  let go : C Unit := do
    if (← get).w.opcodes = true ∧ env.noLine f = true then modify fun s => { s with w := Bd.setStepinstr s.w }
    else do bpCommands; inter (some f) (.inl none)
  if s.waitMain = true then
    let (file, w) := Bd.canonic (s.w.fr f).code.file s.w
    modify fun s => { s with w := w }
    if s.main ≠ file then return ()
    modify fun s => { s with waitMain := false }
    go
  else go
def setLoc (f : Nat) (k : T) (v : List Nat) : C Unit := modify fun s => { s with locs := dset f (dset k v ((dget f s.locs).getD [])) s.locs }
/-- `user_return` (:738-745) -/
def userReturn (env : Env) (inter : Inter) (f v : Nat) : C Unit := do
  if (← get).waitMain = true then return ()
  setLoc f (cs "__return__") [v]
  setConv env f (cs "_retval") v
  message (cs "--Return--")
  inter (some f) (.inl none)
/-- `user_exception` (:747-764); stop says that the type is StopIteration. -/
def userException (env : Env) (inter : Inter) (f : Nat) (stop : Bool) (type value : Nat) (tb : Option (List TbE)) : C Unit := do
  if (← get).waitMain = true then return ()
  setLoc f (cs "__exception__") [type, value]
  setConv env f (cs "_exception") value
  let pre := if tb.isNone = true ∧ stop = true then cs "Internal " else []
  let l ← orRaise (← ask (env.excLines · value))
  message (pre ++ formatExc l)
  inter (some f) (.inl tb)
/-- `_get_asyncio_task` (:904-909) -/
def asyncTask (env : Env) : C (Option Nat) := match env.taskNow with
  | .ok t => pure t
  | .error (e, b) => if b = true then pure none else raise e
def statusCmd : T := cs "_pdbcmd_print_frame_status"
/-- The body of the with statement (:926-938); loop is self._cmdloop. -/
def stopped (env : Env) (loop : C Unit) (f : Option Nat) (tb : Option (List TbE)) : C Unit := do
  setup env f tb
  modify fun s => { s with queue := s.queue ++ [statusCmd] }
  loop
  modify fun s => if s.queue ≠ [] ∧ s.queue.getLast? = some statusCmd then { s with queue := s.queue.dropLast } else s
  forget env
/-- The handler of SIGINT that was there before pdb comes back (:913-919). -/
def giveBack (env : Env) : C Unit := do
  match (← get).previous with
  | some h => if env.falsy h = true then pure () else match env.sigErr with
    | some e => if e.cls = "ValueError" then pure () else raise e
    | none => modify fun s => { s with handler := h, previous := none }
  | none => pure ()
/-- `interaction` (:911-938) -/
def interaction (env : Env) (loop : C Unit) (f : Option Nat) (x : Option (List TbE) ⊕ Nat) : C Unit := do
  giveBack env
  let t ← asyncTask env
  modify fun s => { s with task := t }
  let (l, tb) ← tbAndExceptions env x
  if x.isRight = true ∧ tb.isNone = true then raise (err "AssertionError" (cs "main exception must have a traceback")) else
  hold l (stopped env loop f tb)
end PyLean.TextLibs.Pdb

import PyLean.TextLibs.Pdb.CmdDef
import PyLean.TextLibs.ShlexObj

/-! Lib/pdb.py: the commands that move in the stack and that let the program run. The answer of a command is None or 1. -/

namespace PyLean.TextLibs.Pdb

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T E err W numE dget dset strip)

/-- `t.split(sep, 1)` for a sep that is not empty: what is before the first sep, and behind it -/
def cutSub (sep : T) : T → Option (T × T)
  | [] => if sep = [] then some ([], []) else none
  | c :: r => if sep.isPrefixOf (c :: r) = true then some ([], (c :: r).drop sep.length) else (cutSub sep r).map fun p => (c :: p.1, p.2)
/-- `format_stack_entry` of the Bdb, with a repr that can raise -/
def entryText (env : Env) (f : Nat) (l : Option Int) (pre : T) : C T := fun s =>
  match env.rv f with
  | .ok rv => bd (Bd.formatEntry f l rv pre) s
  | .error e => match bd (Bd.formatEntry f l none pre) s with | (.ok _, s) => (.error e, s) | r => r
/-- `print_stack_entry` (:2648-2664) -/
def printEntry (env : Env) (x : Nat × Option Int) (pre : Option T := none) : C Unit := do
  let pre := pre.getD env.linePrefix
  let first := if some x.1 = (← get).cur then cs "> " else cs "  "
  let entry ← entryText env x.1 x.2 pre
  let entry ← if (← get).colorize = true then
      if pre = [] then raise (err "ValueError" (cs "empty separator")) else
      pure (match cutSub pre entry with | some (a, b) => a ++ pre ++ env.color b | none => entry)
    else pure entry
  message (first ++ entry)
/-- `print_stack_trace` (:2633-2646) -/
def printEntries (env : Env) : List (Nat × Option Int) → C Unit
  | [] => pure ()
  | x :: r => do printEntry env x; printEntries env r
def printTrace (env : Env) (count : Option Int := none) : C Unit := do
  let s ← get
  let l ← match count with
    | none => pure s.stack
    | some n =>
      if n = 0 then (match s.stack[s.index]? with | some x => pure [x] | none => raise (err "IndexError" (cs "list index out of range")))
      else if n < 0 then pure (s.stack.take (-n).toNat) else pure (s.stack.drop (s.stack.length - n.toNat))
  fun s => match printEntries env l s with
    | (.error e, s) => if e.cls = "KeyboardInterrupt" then (.ok (), s) else (.error e, s)
    | r => r
/-- `do_where` (:1902-1920) -/
def doWhere (env : Env) (arg : T) : C Unit :=
  if arg = [] then printTrace env else match int arg with
  | none => error (cs "Invalid count (" ++ arg ++ cs ")")
  | some n => printTrace env (some n)
/-- `set_convenience_variable` (:1285-1288); g is the dict f_globals of the frame. -/
def setConv (env : Env) (frame : Nat) (name : T) (value : Nat) : C Unit := modify fun s =>
  let g := env.globals frame
  { s with conv := dset g (dset name value ((dget g s.conv).getD [])) s.conv }
/-- `_select_frame` (:1924-1930) -/
def selectFrame (env : Env) (number : Int) : C Unit := do
  let s ← get
  if ¬(0 ≤ number ∧ number < s.stack.length) then raise ⟨"AssertionError", []⟩ else
  match s.stack[number.toNat]? with
  | none => raise ⟨"AssertionError", []⟩
  | some x =>
    modify fun s => { s with index := number.toNat, cur := some x.1 }
    setConv env x.1 (cs "_frame") x.1
    printEntry env x
    modify fun s => { s with lineno := none }
/-- `do_up` (:1979-1997) and `do_down` (:2000-2018) -/
def doUp (env : Env) (arg : T) : C Unit := do
  let s ← get
  if s.index = 0 then error (cs "Oldest frame") else
  match if arg = [] then some 1 else int arg with
  | none => error (cs "Invalid frame count (" ++ arg ++ cs ")")
  | some count => selectFrame env (if count < 0 then 0 else max 0 (s.index - count))
def doDown (env : Env) (arg : T) : C Unit := do
  let s ← get
  if s.index + 1 = s.stack.length then error (cs "Newest frame") else
  match if arg = [] then some 1 else int arg with
  | none => error (cs "Invalid frame count (" ++ arg ++ cs ")")
  | some count => selectFrame env (if count < 0 then s.stack.length - 1 else min (s.stack.length - 1) (s.index + count))

/-! ### Running -/
abbrev Answer := Option Int
def step (f : W → W) : C Answer := do modify fun s => { s with w := f s.w }; return some 1
/-- `do_until` (:2021-2043) -/
def saying (c : C Unit) : C Answer := do c; return none
def doUntil (env : Env) (arg : T) : C Answer := fun s =>
  if arg = [] then match s.cur with
    | none => raise (noneAttr "f_lineno") s
    | some f => match lineOf env f s with
      | none => (.error (err "TypeError" (cs "unsupported operand type(s) for +: 'NoneType' and 'int'")), s)
      | some _ => step (Bd.setUntil f none) s
  else match int arg with
    | none => saying (error (cs "Error in argument: " ++ quoted arg)) s
    | some l => match s.cur with
      | none => raise (noneAttr "f_lineno") s
      | some f => match lineOf env f s with
        | none => (.error (err "TypeError" (cs "'<=' not supported between instances of 'int' and 'NoneType'")), s)
        | some line => if l ≤ line then saying (error (cs "\"until\" line number is smaller than current line number")) s else step (Bd.setUntil f (some l)) s
/-- `do_step` (:2046-2057), `do_next` (:2060-2070), `do_return` (:2100-2109) -/
def doStep (env : Env) (arg : T) : C Answer :=
  if arg ≠ [] then saying (invalidArg env (cs "do_step") arg) else step Bd.setStep
def doNext (env : Env) (arg : T) : C Answer := fun s =>
  if arg ≠ [] then saying (invalidArg env (cs "do_next") arg) s else match s.cur with
  | none => raise (noneAttr "f_lineno") s
  | some f => step (Bd.setNext f) s
def doReturn (env : Env) (arg : T) : C Answer := fun s =>
  if arg ≠ [] then saying (invalidArg env (cs "do_return") arg) s else match s.cur with
  | none => raise (noneAttr "f_code") s
  | some f => step (Bd.setReturn f) s
/-- `do_continue` (:2112-2131) -/
def doContinue (env : Env) (arg : T) : C Answer := fun s =>
  if arg ≠ [] then saying (invalidArg env (cs "do_continue") arg) s else
  if s.nosigint = true then step (Bd.setContinue env.caller) s else
  match env.sigErr with
  | none => step (Bd.setContinue env.caller) { s with previous := some s.handler, handler := 0 }
  | some e => if e.cls = "ValueError" then step (Bd.setContinue env.caller) s else raise e s
/-- `shlex.split(arg)`: the words, or the text of the ValueError -/
def shlexSplit (t : T) : Except T (List T) := match Shlex.split (some (.str t)) false true with
  | .ok l => .ok (l.map (·.getD []))
  | .error (.valueError m) => .error (cs m)
  | .error _ => .error []
def restart : E := ⟨"Restart", []⟩
/-- `do_run` (:2073-2096) -/
def doRun (arg : T) : C Answer := fun s =>
  if s.mode = some (cs "inline") then
    saying (error (cs "run/restart command is disabled when pdb is running in inline mode.\nUse the command line interface to enable restarting your program\ne.g. \"python -m pdb myscript.py\"")) s
  else if arg = [] then raise restart s else
  match shlexSplit arg with
  | .error m => saying (error (cs "Cannot run " ++ arg ++ cs ": " ++ m)) s
  | .ok l => raise restart { s with argv := s.argv.take 1 ++ l }
/-- The text of an exception with one text -/
def E.str (e : E) : T := match e.args with | [.s m] => m | _ => []
/-- The body of the try in do_jump (:2157-2162) -/
def jumpTo (env : Env) (n : Int) : C Unit := fun s => match s.cur with
  | none => raise (err "AttributeError" (cs "'NoneType' object has no attribute 'f_lineno' and no __dict__ for setting new attributes")) s
  | some f => match env.setline f n with
    | .error e => (.error e, s)
    | .ok l =>
      let s := { s with w := s.w.setFr f fun x => { x with line := l } }
      match s.stack[s.index]? with
      | none => raise (err "IndexError" (cs "list index out of range")) s
      | some x => printEntry env (x.1, some n) none { s with stack := s.stack.set s.index (x.1, some n) }
/-- `do_jump` (:2134-2164) -/
def doJump (env : Env) (arg : T) : C Answer := fun s =>
  if arg = [] then saying (invalidArg env (cs "do_jump") arg) s else
  if s.index + 1 ≠ s.stack.length then saying (error (cs "You can only jump within the bottom frame")) s else
  match int arg with
  | none => saying (error (cs "The 'jump' command requires a line number")) s
  | some n => match jumpTo env n s with
    | (.error e, s) => if e.cls = "ValueError" then saying (error (cs "Jump failed: " ++ E.str e)) s else (.error e, s)
    | (.ok _, s) => (.ok none, s)
/-- `sys.exit(1)`; the argument is the int 1. -/
def exit1 : E := ⟨"SystemExit", [.s (cs "1")]⟩
/-- The loop of do_quit (:2205-2218): true to go on with quitting, false for 'n' -/
def askQuit : List (Except E T) → P → Except E Unit × P
  | [], s => (.error exit1, say [] { s with replies := [] })
  | .error e :: r, s => if e.cls = "EOFError" then (.error exit1, say [] { s with replies := r }) else (.error e, { s with replies := r })
  | .ok t :: r, s =>
    let t := strip (CoreLibs.HttpMod.lower t)
    if t = cs "y" ∨ t = [] then (.error exit1, { s with replies := r }) else
    if CoreLibs.HttpMod.lower t = cs "n" then (.ok (), { s with replies := r }) else askQuit r s
/-- `do_quit` (:2196-2222) and `do_EOF` (:2224-2230) -/
def doQuit (env : Env) (_arg : T) : C Answer := fun s =>
  if s.mode = some (cs "inline") ∧ env.ps1 = false then saying (askQuit s.replies) s
  else (.ok (some 1), { s with userQuit := true, w := Bd.setQuit s.w })
def doEOF (env : Env) (arg : T) : C Answer := do message []; doQuit env arg

/-! ### Lines -/
/-- `bp_commands` (:723-736) -/
def bpCommands : C Unit := modify fun s => match s.w.current with
  | none | some 0 => s
  | some b => match dget (b : Int) s.cmds with
    | none => s
    | some l => { s with w := { s.w with current := some 0 }, queue := s.queue ++ l ++ [cs "_pdbcmd_restore_lastcmd " ++ s.lastcmd] }
/-- `onecmd` (:1224-1238). `base` is cmd.Cmd.onecmd, `attr` gives the method of a name; what they answer is any object. -/
def onecmd {β : Type} (env : Env) (base : T → C β) (attr : T → Option (T → C β)) (line : T) : C (β ⊕ Bool) := do
  if (← get).defining = true then return .inr (← defLine env line)
  if (cs "_pdbcmd").isPrefixOf line = true then
    match parseline line with
    | none => raise (err "TypeError" (cs "attribute name must be string, not 'NoneType'"))
    | some (c, a) => match attr c with
      | some f => return .inl (← f a)
      | none => return .inl (← base (strip line))
  else return .inl (← base line)
end PyLean.TextLibs.Pdb

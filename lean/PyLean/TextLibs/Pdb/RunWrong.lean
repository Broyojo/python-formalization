import PyLean.TextLibs.Pdb.RunCmd
import PyLean.TextLibs.Pdb.CmdWrong

/-! Wrong functions for the laws of Pdb/RunLaw.lean and Pdb/RunCmd.lean, and the statements of the entries -/

namespace PyLean.TextLibs.Pdb

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T E err W numE dget dset strip)

/-- What is compared of a result: the answer or the exception, what was written, the fields of the debugger that these commands touch, those of the Bdb, and the first three frames -/
structure Shown (α : Type) where
  answer : Except E α
  out : T
  stack : List (Nat × Option Int)
  index : Nat
  cur : Option Nat
  lineno : Option Int
  userQuit : Bool
  conv : List (Nat × List (T × Nat))
  argv : List T
  handler : Nat
  previous : Option Nat
  replies : Nat
  queue : List T
  lastcmd : T
  cmds : List (Int × List T)
  bdb : List (Option Nat) × Int × Bool × Option Int × Option Nat × Bool
  frames : List (Int × Bool)
def shown {α : Type} (x : Except E α × P) : Shown α :=
  let s := x.2; let w := s.w
  ⟨x.1, s.out, s.stack, s.index, s.cur, s.lineno, s.userQuit, s.conv, s.argv, s.handler, s.previous, s.replies.length, s.queue, s.lastcmd, s.cmds,
    ([w.stopf, w.retf, w.cmdf], w.stopl, w.quitting, w.cmdl, w.current, w.on.isSome), [0, 1, 2].map fun i => ((w.fr i).line, (w.fr i).trace)⟩
instance {α : Type} [DecidableEq α] : DecidableEq (Except E α)
  | .ok a, .ok b => if h : a = b then isTrue (by rw [h]) else isFalse fun e => h (Except.ok.inj e)
  | .error a, .error b => if h : a = b then isTrue (by rw [h]) else isFalse fun e => h (Except.error.inj e)
  | .ok _, .error _ => isFalse fun e => nomatch e
  | .error _, .ok _ => isFalse fun e => nomatch e
deriving instance DecidableEq for Shown

/-! ### An environment and a state: three frames, the second is the current one -/
def R1 : Env := { E0 with
  rv := fun f => if f = 2 then .ok (some (cs "9")) else .ok none
  color := fun t => cs "<" ++ t ++ cs ">"
  caller := some 2
  globals := fun f => if f = 2 then 5 else 4
  setline := fun _ n => if n = 7 then .error (err "ValueError" (cs "no")) else if n = 8 then .error ⟨"RuntimeError", []⟩ else .ok (n + 1) }
/-- The repr of the return value raises -/
def R2 : Env := { R1 with rv := fun f => if f = 1 then .error ⟨"KeyboardInterrupt", []⟩ else if f = 2 then .error ⟨"SystemExit", []⟩ else .ok none }
def Q0 : P := {
  w := { files := fun f => if f = cs "/a.py" then [cs "x\n", cs " y -> z\n", cs "\n"] else [], bot := some 0, enter := some 2, on := some .dispatch, current := some 1,
         fr := fun i => { back := if i = 0 then none else some (i - 1), line := i + 1, trace := true, code := ⟨cs "/a.py", if i = 0 then [] else cs "f", 1, i = 2, []⟩ } }
  stack := [(0, some 1), (1, some 2), (2, some 3)], index := 1, cur := some 1, lineno := some 5, argv := [cs "prog", cs "x"]
  cmds := [(1, [cs "p x", cs "c"])], queue := [cs "n"], lastcmd := cs "s" }
/-- The last frame is the current one. -/
def Q1 : P := { Q0 with index := 2, cur := some 2 }

/-! ### The stack -/
theorem entry_wrong {p : Env → Nat × Option Int → Option T → C Unit} (env x pre s) (h : shown (p env x pre s) ≠ shown (entryO env x pre s)) : ¬EntryLaw p := fun L => h (by rw [entry_only L])
/-- The current entry is not marked -/
theorem entry_wrong1 : ¬EntryLaw (fun env x pre s => entryO env x pre { s with cur := none }) := entry_wrong R1 (1, some 2) none { Q0 with cur := some 1 } (by decide +kernel)
/-- prompt_prefix is not read -/
theorem entry_wrong2 : ¬EntryLaw (fun env x _ => entryO env x none) := entry_wrong R1 (1, some 2) (some (cs ": ")) Q0 (by decide +kernel)
/-- No colors -/
theorem entry_wrong3 : ¬EntryLaw (fun env x pre => entryO { env with color := id } x pre) := entry_wrong R1 (1, some 2) none { Q0 with colorize := true } (by decide +kernel)
/-- The last prefix divides the entry -/
theorem entry_wrong4 : ¬EntryLaw (fun env x pre s => match entryO { env with color := id } x pre s with
    | (.ok _, s') => if s.colorize = true then (.ok (), { s' with out := match cutR 62 s'.out with | some (a, b) => a ++ [62] ++ env.color b | none => s'.out }) else (.ok (), s')
    | r => r) := entry_wrong R1 (1, some 2) none { Q0 with colorize := true } (by decide +kernel)
/-- What the repr raises is lost -/
theorem entry_wrong5 : ¬EntryLaw (fun env x pre s => match entryO env x pre s with | (.error _, s) => (.ok (), s) | r => r) := entry_wrong R2 (1, some 2) none Q0 (by decide +kernel)
theorem text_only {p : Env → Nat → Option Int → T → C T} (L : TextLaw p) : p = entryText := by
  funext env f l pre s
  have a := L env f l pre s; have b := text_proven env f l pre s
  cases h : env.rv f with
  | ok rv => rcases hr : Bd.formatEntry f l rv pre s.w with ⟨r, w⟩; rw [a.1 rv h r w hr, b.1 rv h r w hr]
  | error e =>
    rcases hr : Bd.formatEntry f l none pre s.w with ⟨r, w⟩
    cases r with
    | error e' => rw [(a.2 e h _ w hr).1 e' rfl, (b.2 e h _ w hr).1 e' rfl]
    | ok t => rw [(a.2 e h _ w hr).2 t rfl, (b.2 e h _ w hr).2 t rfl]
theorem text_wrong {p : Env → Nat → Option Int → T → C T} (env f l pre s) (h : shown (p env f l pre s) ≠ shown (entryText env f l pre s)) : ¬TextLaw p := fun L => h (by rw [text_only L])
/-- The return value is dropped -/
theorem text_wrong1 : ¬TextLaw (fun env => entryText { env with rv := fun _ => .ok none }) := text_wrong R1 2 (some 3) [] Q0 (by decide +kernel)
/-- The prefix is dropped -/
theorem text_wrong2 : ¬TextLaw (fun env f l _ => entryText env f l []) := text_wrong R1 1 (some 2) (cs ": ") Q0 (by decide +kernel)
/-- The line of the frame for that of the entry -/
theorem text_wrong3 : ¬TextLaw (fun env f _ pre s => entryText env f (some (s.w.fr f).line) pre s) := text_wrong R1 1 (some 1) [] Q0 (by decide +kernel)
theorem trace_wrong {p : Env → Option (Option Int) → C Unit} (env c s) (h : shown (p env c s) ≠ shown (traceO env c s)) : ¬TraceLaw p := fun L => h (by rw [trace_only L])
/-- 0 when the count is left out -/
theorem trace_wrong1 : ¬TraceLaw (fun env c => traceO env (some (some ((c.getD none).getD 0)))) := trace_wrong R1 none Q0 (by decide +kernel)
/-- The sign changes its meaning -/
theorem trace_wrong2 : ¬TraceLaw (fun env c => traceO env (c.map fun n => n.map (- ·))) := trace_wrong R1 (some (some 1)) Q0 (by decide +kernel)
/-- A KeyboardInterrupt goes on -/
theorem trace_wrong3 : ¬TraceLaw (fun env c s => match c with | none => printEntries env s.stack s | c => traceO env c s) := trace_wrong R2 none { Q0 with stack := [(1, some 2)] } (by decide +kernel)
/-- Every exception ends it without a word -/
theorem trace_wrong4 : ¬TraceLaw (fun env c s => match traceO env c s with | (_, s) => (.ok (), s)) := trace_wrong R2 (some (some 1)) Q0 (by decide +kernel)
/-- 0 is the last entry -/
theorem trace_wrong5 : ¬TraceLaw (fun env c => traceO env (if c = some (some 0) then some (some 1) else c)) := trace_wrong R1 (some (some 0)) Q0 (by decide +kernel)
theorem where_wrong {p : Env → T → C Unit} (env a s) (h : shown (p env a s) ≠ shown (doWhere env a s)) : ¬WhereLaw p := fun L => h (by rw [where_only L])
/-- The argument is not read -/
theorem where_wrong1 : ¬WhereLaw (fun env _ => doWhere env []) := where_wrong R1 (cs "1") Q0 (by decide +kernel)
/-- A bad count prints all -/
theorem where_wrong2 : ¬WhereLaw (fun env a => if int a = none then doWhere env [] else doWhere env a) := where_wrong R1 (cs "x") Q0 (by decide +kernel)
/-- 0 for an empty argument -/
theorem where_wrong3 : ¬WhereLaw (fun env a => if a = [] then doWhere env (cs "0") else doWhere env a) := where_wrong R1 [] Q0 (by decide +kernel)
theorem conv_wrong {p : Env → Nat → T → Nat → C Unit} (f n v s) (h : shown (p R1 f n v s) ≠ shown (setConv R1 f n v s)) : ¬ConvLaw p := fun L => h (by rw [conv_only L])
/-- The other variables are lost -/
theorem conv_wrong1 : ¬ConvLaw (fun env f n v => modify fun s => { s with conv := dset (env.globals f) [(n, v)] s.conv }) := conv_wrong 0 (cs "a") 1 { Q0 with conv := [(4, [(cs "b", 2)])] } (by decide +kernel)
/-- One dict for all globals -/
theorem conv_wrong2 : ¬ConvLaw (fun env _ n v => setConv env 0 n v) := conv_wrong 2 (cs "a") 1 Q0 (by decide +kernel)
/-- A name that is there keeps its value -/
theorem conv_wrong3 : ¬ConvLaw (fun env f n v s => if ((dget (env.globals f) s.conv).bind (dget n ·)).isSome then (.ok (), s) else setConv env f n v s) := conv_wrong 0 (cs "a") 1 { Q0 with conv := [(4, [(cs "a", 2)])] } (by decide +kernel)
theorem select_wrong {p : Env → Int → C Unit} (env n s) (h : shown (p env n s) ≠ shown (selectFrame env n s)) : ¬SelectLaw p := fun L => h (by rw [select_only L])
/-- A negative number counts from the end -/
theorem select_wrong1 : ¬SelectLaw (fun env n s => selectFrame env (if n < 0 then n + s.stack.length else n) s) := select_wrong R1 (-1) Q0 (by decide +kernel)
/-- self.lineno stays -/
theorem select_wrong2 : ¬SelectLaw (fun env n s => match selectFrame env n s with | (r, s') => (r, { s' with lineno := s.lineno })) := select_wrong R1 0 Q0 (by decide +kernel)
/-- `$_frame` stays -/
theorem select_wrong3 : ¬SelectLaw (fun env n s => match selectFrame env n s with | (r, s') => (r, { s' with conv := s.conv })) := select_wrong R1 0 Q0 (by decide +kernel)
/-- self.lineno is None also when the entry cannot be printed -/
theorem select_wrong4 : ¬SelectLaw (fun env n s => match selectFrame env n s with | (r, s') => (r, { s' with lineno := none })) := select_wrong R2 1 Q0 (by decide +kernel)
theorem up_wrong {p : Env → T → C Unit} (a s) (h : shown (p R1 a s) ≠ shown (doUp R1 a s)) : ¬UpLaw p := fun L => h (by rw [up_only L])
/-- Always one -/
theorem up_wrong1 : ¬UpLaw (fun env _ => doUp env []) := up_wrong (cs "2") Q1 (by decide +kernel)
/-- A negative count goes down -/
theorem up_wrong2 : ¬UpLaw (fun env a s => match int a with | some n => (if n < 0 then selectFrame env (s.index - n) s else doUp env a s) | none => doUp env a s) := up_wrong (cs "-1") Q0 (by decide +kernel)
/-- An error for a count that is too large -/
theorem up_wrong3 : ¬UpLaw (fun env a s => match int a with | some n => (if s.index < n then (.ok (), complain (cs "Oldest frame") s) else doUp env a s) | none => doUp env a s) := up_wrong (cs "9") Q0 (by decide +kernel)
/-- At the first frame the count is looked at -/
theorem up_wrong4 : ¬UpLaw (fun env a s => if a ≠ [] ∧ int a = none then (.ok (), complain (cs "Invalid frame count (" ++ a ++ cs ")") s) else doUp env a s) := up_wrong (cs "x") { Q0 with index := 0 } (by decide +kernel)
theorem down_wrong {p : Env → T → C Unit} (a s) (h : shown (p R1 a s) ≠ shown (doDown R1 a s)) : ¬DownLaw p := fun L => h (by rw [down_only L])
/-- Always one -/
theorem down_wrong1 : ¬DownLaw (fun env _ => doDown env []) := down_wrong (cs "2") { Q0 with index := 0 } (by decide +kernel)
/-- up -/
theorem down_wrong2 : ¬DownLaw doUp := down_wrong [] Q0 (by decide +kernel)
/-- A bad count is one -/
theorem down_wrong3 : ¬DownLaw (fun env a => doDown env (if int a = none then [] else a)) := down_wrong (cs "x") Q0 (by decide +kernel)
/-- A negative count goes to the first frame -/
theorem down_wrong4 : ¬DownLaw (fun env a s => match int a with | some n => (if n < 0 then selectFrame env 0 s else doDown env a s) | none => doDown env a s) := down_wrong (cs "-1") Q0 (by decide +kernel)

/-! ### Running -/
theorem until_wrong {p : Env → T → C Answer} (a s) (h : shown (p R1 a s) ≠ shown (doUntil R1 a s)) : ¬UntilLaw p := fun L => h (by rw [until_only L])
/-- The number is not read -/
theorem until_wrong1 : ¬UntilLaw (fun env _ => doUntil env []) := until_wrong (cs "9") Q0 (by decide +kernel)
/-- The current line is allowed -/
theorem until_wrong2 : ¬UntilLaw (fun env a s => match int a, s.cur with | some l, some f => (if l = (s.w.fr f).line then go (Bd.setUntil f (some l)) s else doUntil env a s) | _, _ => doUntil env a s) := until_wrong (cs "2") Q0 (by decide +kernel)
/-- The answer is None -/
theorem until_wrong3 : ¬UntilLaw (fun env a s => match doUntil env a s with | (.ok _, s) => (.ok none, s) | r => r) := until_wrong [] Q0 (by decide +kernel)
/-- '%s' for the bad argument -/
theorem until_wrong4 : ¬UntilLaw (fun env a s => if a ≠ [] ∧ int a = none then no (cs "Error in argument: " ++ a) s else doUntil env a s) := until_wrong (cs "x") Q0 (by decide +kernel)
/-- None is read as a number -/
theorem until_wrong5 : ¬UntilLaw (fun env => doUntil { env with noLine := fun _ => false }) := fun L => absurd (congrArg (fun p => shown (p { R1 with noLine := fun _ => true } [] Q0)) (until_only L)) (by decide +kernel)
theorem until_wrong6 : ¬UntilLaw (fun env a => if a = [] then doUntil env a else doUntil { env with noLine := fun _ => false } a) := fun L => absurd (congrArg (fun p => shown (p { R1 with noLine := fun _ => true } (cs "9") Q0)) (until_only L)) (by decide +kernel)
theorem step_wrong {p : Env → T → C Answer} (a s) (h : shown (p R1 a s) ≠ shown (doStep R1 a s)) : ¬StepLaw p := fun L => h (by rw [step_only L])
/-- next -/
theorem step_wrong1 : ¬StepLaw doNext := step_wrong [] Q0 (by decide +kernel)
/-- An argument is not looked at -/
theorem step_wrong2 : ¬StepLaw (fun env _ => doStep env []) := step_wrong (cs "2") Q0 (by decide +kernel)
/-- The answer is None -/
theorem step_wrong3 : ¬StepLaw (fun env a s => match doStep env a s with | (.ok _, s) => (.ok none, s) | r => r) := step_wrong [] Q0 (by decide +kernel)
theorem next_wrong {p : Env → T → C Answer} (a s) (h : shown (p R1 a s) ≠ shown (doNext R1 a s)) : ¬NextLaw p := fun L => h (by rw [next_only L])
/-- step -/
theorem next_wrong1 : ¬NextLaw doStep := next_wrong [] Q0 (by decide +kernel)
/-- The last frame for the current one -/
theorem next_wrong2 : ¬NextLaw (fun env a s => if a = [] then go (Bd.setNext 2) s else doNext env a s) := next_wrong [] Q0 (by decide +kernel)
/-- Without a frame it goes on -/
theorem next_wrong3 : ¬NextLaw (fun env a s => if a = [] ∧ s.cur = none then go Bd.setStep s else doNext env a s) := next_wrong [] { Q0 with cur := none } (by decide +kernel)
theorem return_wrong {p : Env → T → C Answer} (a s) (h : shown (p R1 a s) ≠ shown (doReturn R1 a s)) : ¬ReturnLaw p := fun L => h (by rw [return_only L])
/-- next -/
theorem return_wrong1 : ¬ReturnLaw doNext := return_wrong [] Q0 (by decide +kernel)
/-- The frame that called it for the current one -/
theorem return_wrong2 : ¬ReturnLaw (fun env a s => match s.cur with | some f => (if a = [] then go (Bd.setReturn ((s.w.fr f).back.getD f)) s else doReturn env a s) | none => doReturn env a s) := return_wrong [] Q0 (by decide +kernel)
/-- An argument is not looked at -/
theorem return_wrong3 : ¬ReturnLaw (fun env _ => doReturn env []) := return_wrong (cs "x") Q0 (by decide +kernel)
theorem continue_wrong {p : Env → T → C Answer} (env a s) (h : shown (p env a s) ≠ shown (doContinue env a s)) : ¬ContinueLaw p := fun L => h (by rw [continue_only L])
/-- The handler is set also with nosigint -/
theorem continue_wrong1 : ¬ContinueLaw (fun env a s => doContinue env a { s with nosigint := false }) := continue_wrong R1 [] Q0 (by decide +kernel)
/-- The handler before is not kept -/
theorem continue_wrong2 : ¬ContinueLaw (fun env a s => match doContinue env a s with | (r, s') => (r, { s' with previous := s.previous })) := continue_wrong R1 [] { Q0 with nosigint := false } (by decide +kernel)
/-- A ValueError of signal ends the command -/
theorem continue_wrong3 : ¬ContinueLaw (fun env a s => match env.sigErr with | some e => (if a = [] ∧ s.nosigint = false then (.error e, s) else doContinue env a s) | none => doContinue env a s) := continue_wrong { R1 with sigErr := some (err "ValueError" []) } [] { Q0 with nosigint := false } (by decide +kernel)
/-- The frames keep their trace functions -/
theorem continue_wrong4 : ¬ContinueLaw (fun env => doContinue { env with caller := none }) := continue_wrong R1 [] Q0 (by decide +kernel)
theorem run_wrong {p : T → C Answer} (a s) (h : shown (p a s) ≠ shown (doRun a s)) : ¬RunLaw p := fun L => h (by rw [run_only L])
/-- The name of the program is lost -/
theorem run_wrong1 : ¬RunLaw (fun a s => match doRun a s, shlexSplit a with | (r, s'), .ok l => (r, if a = [] then s' else { s' with argv := l }) | r, _ => r) := run_wrong (cs "a") Q0 (by decide +kernel)
/-- The words are split at white space -/
theorem run_wrong2 : ¬RunLaw (fun a s => if a = [] ∨ s.mode = some (cs "inline") then doRun a s else (.error restart, { s with argv := s.argv.take 1 ++ words a })) := run_wrong (cs "'a b'") Q0 (by decide +kernel)
/-- An argument that cannot be split restarts all the same -/
theorem run_wrong3 : ¬RunLaw (fun a s => match doRun a s with | (.ok _, s) => (.error restart, s) | r => r) := run_wrong (cs "'a") Q0 (by decide +kernel)
/-- An empty argument takes the old ones away -/
theorem run_wrong4 : ¬RunLaw (fun a s => match doRun a s with | (r, s') => (r, if a = [] then { s' with argv := s.argv.take 1 } else s')) := run_wrong [] Q0 (by decide +kernel)
/-- Inline too -/
theorem run_wrong5 : ¬RunLaw (fun a s => doRun a { s with mode := none }) := run_wrong [] { Q0 with mode := some (cs "inline") } (by decide +kernel)
theorem jump_wrong {p : Env → T → C Answer} (a s) (h : shown (p R1 a s) ≠ shown (doJump R1 a s)) : ¬JumpLaw p := fun L => h (by rw [jump_only L])
/-- In any frame -/
theorem jump_wrong1 : ¬JumpLaw (fun env a s => match int a with | some n => (match jumpTo env n s with | (.ok _, s) => (.ok none, s) | _ => doJump env a s) | none => doJump env a s) := jump_wrong (cs "3") Q0 (by decide +kernel)
/-- The entry of the stack stays -/
theorem jump_wrong2 : ¬JumpLaw (fun env a s => match doJump env a s with | (r, s') => (r, { s' with stack := s.stack })) := jump_wrong (cs "1") Q1 (by decide +kernel)
/-- A ValueError goes on -/
theorem jump_wrong3 : ¬JumpLaw (fun env a s => match int a, s.cur with | some n, some f => (match env.setline f n with | .error e => (.error e, s) | .ok _ => doJump env a s) | _, _ => doJump env a s) := jump_wrong (cs "7") Q1 (by decide +kernel)
/-- Every exception is told -/
theorem jump_wrong4 : ¬JumpLaw (fun env a s => match doJump env a s with | (.error e, s) => no (cs "Jump failed: " ++ E.str e) s | r => r) := jump_wrong (cs "8") Q1 (by decide +kernel)
/-- The answer is 1 -/
theorem jump_wrong5 : ¬JumpLaw (fun env a s => match doJump env a s with | (.ok _, s) => (.ok (some 1), s) | r => r) := jump_wrong (cs "1") Q1 (by decide +kernel)
theorem quit_wrong {p : Env → T → C Answer} (a s) (h : shown (p R1 a s) ≠ shown (doQuit R1 a s)) : ¬QuitLaw p := fun L => h (by rw [quit_only L])
def inl (r : List (Except E T)) : P := { Q0 with mode := some (cs "inline"), replies := r }
/-- No question is put -/
theorem quit_wrong1 : ¬QuitLaw (fun env a s => doQuit env a { s with mode := none }) := quit_wrong [] (inl [.ok (cs "n")]) (by decide +kernel)
/-- An empty reply is a no -/
theorem quit_wrong2 : ¬QuitLaw (fun env a s => doQuit env a { s with replies := s.replies.map fun r => match r with | .ok [] => .ok (cs "n") | r => r }) := quit_wrong [] (inl [.ok []]) (by decide +kernel)
/-- Any other reply is a no -/
theorem quit_wrong3 : ¬QuitLaw (fun env a s => doQuit env a { s with replies := s.replies.map fun r => match r with | .ok t => if said t = cs "y" ∨ said t = [] then .ok t else .ok (cs "n") | r => r }) := quit_wrong [] (inl [.ok (cs "yes"), .ok (cs "y")]) (by decide +kernel)
/-- _user_requested_quit stays -/
theorem quit_wrong4 : ¬QuitLaw (fun env a s => match doQuit env a s with | (r, s') => (r, { s' with userQuit := s.userQuit })) := quit_wrong [] Q0 (by decide +kernel)
theorem eof_wrong {p : Env → T → C Answer} (a s) (h : shown (p R1 a s) ≠ shown (doEOF R1 a s)) : ¬EofLaw p := fun L => h (by rw [L R1 a s]; rfl)
/-- No line end -/
theorem eof_wrong1 : ¬EofLaw doQuit := eof_wrong [] Q0 (by decide +kernel)
/-- The answer is None -/
theorem eof_wrong2 : ¬EofLaw (fun env a => do let _ ← doEOF env a; return none) := eof_wrong [] Q0 (by decide +kernel)
/-- It goes on -/
theorem eof_wrong3 : ¬EofLaw (fun env a => do message []; doContinue env a) := eof_wrong [] Q0 (by decide +kernel)
theorem hits_wrong {p : C Unit} (s) (h : shown (p s) ≠ shown (bpCommands s)) : ¬HitsLaw p := fun L => h (by rw [hits_only L])
/-- Before the queue -/
theorem hits_wrong1 : ¬HitsLaw (fun s => match bpCommands s with | (r, s') => (r, { s' with queue := s'.queue.drop s.queue.length ++ s.queue })) := hits_wrong Q0 (by decide +kernel)
/-- lastcmd is not given back -/
theorem hits_wrong2 : ¬HitsLaw (fun s => match bpCommands s with | (r, s') => (r, { s' with queue := s'.queue.dropLast })) := hits_wrong Q0 (by decide +kernel)
/-- currentbp stays, and the commands run again -/
theorem hits_wrong3 : ¬HitsLaw (fun s => match bpCommands s with | (r, s') => (r, { s' with w := s.w })) := hits_wrong Q0 (by decide +kernel)
/-- currentbp becomes 0 without commands too -/
theorem hits_wrong4 : ¬HitsLaw (fun s => match bpCommands s with | (r, s') => (r, { s' with w := { s'.w with current := some 0 } })) := hits_wrong { Q0 with cmds := [] } (by decide +kernel)
def base0 (t : T) : C Nat := do message t; return 7
def attr0 (n : T) : Option (T → C Nat) := if n = cs "_pdbcmd_x" then some fun t => do message (cs "x" ++ t); return 8 else none
theorem onecmd_wrong {p : Env → (T → C Nat) → (T → Option (T → C Nat)) → T → C (Nat ⊕ Bool)} (l s) (h : shown (p E0 base0 attr0 l s) ≠ shown (onecmd E0 base0 attr0 l s)) : ¬OnecmdLaw Nat p := fun L => h (by rw [onecmd_only L])
/-- Commands for a breakpoint run at once -/
theorem onecmd_wrong1 : ¬OnecmdLaw Nat (fun env b a l s => onecmd env b a l { s with defining := false }) := onecmd_wrong (cs "p x") { Q0 with defining := true, bnum := some 1 } (by decide +kernel)
/-- The internal commands go to cmd.Cmd -/
theorem onecmd_wrong2 : ¬OnecmdLaw Nat (fun env b _ l => onecmd env b (fun _ => none) l) := onecmd_wrong (cs "_pdbcmd_x a") Q0 (by decide +kernel)
/-- Their argument is dropped -/
theorem onecmd_wrong3 : ¬OnecmdLaw Nat (fun env b a l => onecmd env b (fun n => (a n).map fun f _ => f []) l) := onecmd_wrong (cs "_pdbcmd_x a") Q0 (by decide +kernel)
/-- The answer is dropped -/
theorem onecmd_wrong4 : ¬OnecmdLaw Nat (fun env b a l => do let _ ← onecmd env b a l; return .inr false) := onecmd_wrong (cs "p x") Q0 (by decide +kernel)

/-- until without an argument is carried out in every frame. -/
def UntilGoes : Prop := ∀ env s f, s.cur = some f → ∃ a s2, doUntil env [] s = (.ok a, s2)
theorem untilGoes_refuted : ¬UntilGoes := fun h => by
  obtain ⟨a, s2, k⟩ := h { R1 with noLine := fun _ => true } { Q0 with cur := some 1 } 1 rfl
  cases k

/-! ### The statements of the entries -/
def StackHere : Prop := EntryLaw entryO ∧ TextLaw entryText ∧ TraceLaw traceO ∧ WhereLaw doWhere
theorem stackHere : StackHere := ⟨entry_proven, text_proven, trace_proven, where_proven⟩
def MoveHere : Prop := ConvLaw setConv ∧ SelectLaw selectFrame ∧ UpLaw doUp ∧ DownLaw doDown
theorem moveHere : MoveHere := ⟨conv_proven, select_proven, up_proven, down_proven⟩
def GoHere : Prop := UntilLaw doUntil ∧ StepLaw doStep ∧ NextLaw doNext ∧ ReturnLaw doReturn ∧ ContinueLaw doContinue
theorem goHere : GoHere := ⟨until_proven, step_proven, next_proven, return_proven, continue_proven⟩
def QuitHere : Prop := RunLaw doRun ∧ QuitLaw doQuit ∧ EofLaw doEOF
theorem quitHere : QuitHere := ⟨run_proven, quit_proven, eof_proven⟩
def JumpHere : Prop := JumpLaw doJump
theorem jumpHere : JumpHere := jump_proven
def LinesRun : Prop := HitsLaw bpCommands ∧ ∀ β, OnecmdLaw β onecmd
theorem linesRun : LinesRun := ⟨hits_proven, fun _ => onecmd_proven⟩
end PyLean.TextLibs.Pdb

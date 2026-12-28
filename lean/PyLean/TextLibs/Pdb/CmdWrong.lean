import PyLean.TextLibs.Pdb.CmdDef

/-! Wrong functions for the laws of the commands for breakpoints, and the statements of the entries -/

namespace PyLean.TextLibs.Pdb

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T E err W BP Num num numE bnd dget dset ddel canonic getByNumber strip)

/-- What is compared of a result: the answer or the class of the exception, what was written, the first two breakpoints, the numbers that are left, and the rest of the debugger -/
structure View where
  exc : Option String
  out : T
  bp0 : BP
  bp1 : BP
  bynum : List (Option Nat)
  breaks : List (T × List Int)
  cmds : List (Int × List T)
  defining : Bool
  bnum : Option Int
  prompt : T
  queue : List T
  lastcmd : T
  deriving DecidableEq
def view {α : Type} (x : Except E α × P) : View :=
  ⟨match x.1 with | .error e => some e.cls | .ok _ => none, x.2.out, x.2.w.bp 0, x.2.w.bp 1, x.2.w.bynum, x.2.w.breaks, x.2.cmds, x.2.defining, x.2.bnum, x.2.prompt, x.2.queue, x.2.lastcmd⟩
def value {α : Type} (x : Except E α × P) : Option α := match x.1 with | .ok a => some a | .error _ => none

/-! ### An environment and a state -/
def gCode : CodeO := ⟨cs "/a.py", ⟨cs "g", 1, [⟨cs "RESUME", some 1⟩, ⟨cs "NOP", some 4⟩]⟩⟩
def E0 : Env := {
  io := ⟨fun f => if f = cs "/a.py" ∨ f = cs "/d/m.py" then .lines [cs "def h():\n"] none else .os, fun _ => [], fun _ _ _ => .code [⟨cs "h", 1, []⟩]⟩
  compile := fun t f m => if t = cs "bad" ∧ f = cs "<stdin>" ∧ m = cs "eval" then some ⟨⟨"SyntaxError", []⟩, true, [cs "x\n", cs " bad \n"]⟩ else if t = cs "stop" then some ⟨⟨"KeyboardInterrupt", []⟩, false, [cs "k\n"]⟩ else none
  eval := fun t f => if t = cs "g" ∧ f = 0 then some (.mk .no (.has gCode) (.has 7)) else if t = cs "o.g" then some (.mk (.has (.mk .no (.has gCode) (.has 7))) .no .no) else if t = cs "n" then some (.mk .no .no .no) else none
  path := [cs "/none", cs "/l", cs "/d"]
  exists_ := fun t => t = cs "/d/m.py" ∨ t = cs "/a.py" ∨ t = cs "/d/p/q.py"
  link := fun t => if t = cs "/l" then some (cs "/k") else none
  lines := fun f g => if f = cs "/a.py" ∨ f = cs "/d/m.py" then [cs "x\n", cs "  \n", cs " # c\n", cs "y\n"] else if g = some 7 then [cs "v\n"] else []
  doc := fun t => if t = cs "do_x" then none else some (cs "u a\n b\n\nmore")
  input := fun t => if t = cs "Clear all breaks? " then .ok (cs " YES\n") else .error ⟨"EOFError", []⟩
  method := fun t => if t = cs "do_c" then some (cs "do_continue") else if t = cs "do_p" then some (cs "do_p") else none }
def W0 : W := { files := fun f => E0.lines f none, cwd := cs "/", fr := fun _ => { line := 1, code := ⟨cs "/a.py", [], 1, false, []⟩ } }
/-- A frame, and no breakpoint -/
def S0 : P := { w := W0, cur := some 0 }
/-- Two breakpoints, on lines 1 and 4 of /a.py -/
def S1 : P := { S0 with w := (Bd.setBreak (cs "/a.py") 4 true (some (cs "c")) none (Bd.setBreak (cs "/a.py") 1 false none none W0).2).2, cmds := [(1, [cs "p"]), (2, [])] }
/-- The first is deleted. -/
def S2 : P := { S1 with w := (Bd.clearByNumber (.text (cs "1")) S1.w).2 }

/-! ### Messages -/
theorem message_wrong {p : T → Option T → C Unit} (m e s) (h : view (p m e s) ≠ view (messageO m e s)) : ¬MessageLaw p := fun L => h (by rw [message_only L])
/-- No line end when `end` is left out -/
theorem message_wrong1 : ¬MessageLaw (fun m e => message m (e.getD [])) := message_wrong (cs "a") none S0 (by decide +kernel)
/-- `end` is not read -/
theorem message_wrong2 : ¬MessageLaw (fun m _ => message m) := message_wrong (cs "a") (some []) S0 (by decide +kernel)
/-- What was written before is lost -/
theorem message_wrong3 : ¬MessageLaw (fun m e => modify fun s => { s with out := m ++ e.getD [10] }) := message_wrong (cs "a") none { S0 with out := cs "b" } (by decide +kernel)
theorem error_wrong {p : T → C Unit} (m s) (h : view (p m s) ≠ view (error m s)) : ¬ErrorLaw p := fun L => h (by rw [error_only L])
/-- Two stars -/
theorem error_wrong1 : ¬ErrorLaw (fun m => message (cs "** " ++ m)) := error_wrong (cs "a") S0 (by decide +kernel)
/-- An empty text writes nothing -/
theorem error_wrong2 : ¬ErrorLaw (fun m => if m = [] then pure () else error m) := error_wrong [] S0 (by decide +kernel)
/-- Without the blank -/
theorem error_wrong3 : ¬ErrorLaw (fun m => message (cs "***" ++ m)) := error_wrong (cs "a") S0 (by decide +kernel)
theorem format_wrong {p : List T → T} (i l) (h : p (i ++ [l]) ≠ strip l) : ¬FormatLaw p := fun L => h (L i l)
/-- The first line -/
theorem format_wrong1 : ¬FormatLaw (fun l => strip (l.head?.getD [])) := format_wrong [cs "a"] (cs "b") (by decide +kernel)
/-- Not stripped -/
theorem format_wrong2 : ¬FormatLaw (fun l => l.getLast?.getD []) := format_wrong [] (cs "b\n") (by decide +kernel)
/-- Stripped at its end only -/
theorem format_wrong3 : ¬FormatLaw (fun l => rstrip (l.getLast?.getD [])) := format_wrong [] (cs " b\n") (by decide +kernel)
theorem compile_wrong {p : Env → T → C Str} (x s) (h : (value (p E0 x s), view (p E0 x s)) ≠ (value (compileO E0 x s), view (compileO E0 x s))) : ¬CompileLaw p := fun L => h (by rw [compile_only L])
/-- An exception that is no Exception becomes a text -/
theorem compile_wrong1 : ¬CompileLaw (fun env x => match env.compile x (cs "<stdin>") (cs "eval") with | some r => pure (.rstr (formatExc r.lines)) | none => pure (.str [])) := compile_wrong (cs "stop") S0 (by decide +kernel)
/-- The mode is 'exec' -/
theorem compile_wrong2 : ¬CompileLaw (fun env x => match env.compile x (cs "<stdin>") (cs "exec") with | some r => if r.exc = true then pure (.rstr (formatExc r.lines)) else raise r.e | none => pure (.str [])) := compile_wrong (cs "bad") S0 (by decide +kernel)
/-- Another file name -/
theorem compile_wrong3 : ¬CompileLaw (fun env x => match env.compile x (cs "<string>") (cs "eval") with | some r => if r.exc = true then pure (.rstr (formatExc r.lines)) else raise r.e | none => pure (.str [])) := compile_wrong (cs "bad") S0 (by decide +kernel)
/-- The failure goes on -/
theorem compile_wrong4 : ¬CompileLaw (fun env x => match env.compile x (cs "<stdin>") (cs "eval") with | some r => raise r.e | none => pure (.str [])) := compile_wrong (cs "bad") S0 (by decide +kernel)
/-- A plain str for an Exception: break and condition would write it in quotes -/
def plainStr (env : Env) (x : T) : C Str := match env.compile x (cs "<stdin>") (cs "eval") with | some r => if r.exc = true then pure (.str (formatExc r.lines)) else raise r.e | none => pure (.str [])
theorem compile_wrong5 : ¬CompileLaw plainStr := compile_wrong (cs "bad") S0 (by decide +kernel)
theorem used_wrong1 : ¬CompileUsed plainStr := fun L => absurd (congrArg (fun x : Except E T × P => value x) (L E0 (cs "bad") S0)) (by decide +kernel)
theorem help_wrong {p : T → Option Bool → P → T} (d o s) (h : p d o s ≠ helpO d o s) : ¬HelpLaw p := fun L => h (by rw [help_only L])
def doc0 : T := cs "u a\n b\n\nmore"
/-- usage_only is True when it is left out -/
theorem help_wrong1 : ¬HelpLaw (fun d o s => helpDoc d (o.getD true) s) := help_wrong doc0 none S0 (by decide +kernel)
/-- The usage is one line -/
theorem help_wrong2 : ¬HelpLaw (fun d o s => Tb.join (helpLines (List.replicate s.prompt.length 32) (o.getD false) 1 0 (docLines d))) := help_wrong doc0 (some true) S0 (by decide +kernel)
/-- Not moved in by the length of the prompt -/
theorem help_wrong3 : ¬HelpLaw (fun d o s => helpO d o { s with prompt := [] }) := help_wrong doc0 none S0 (by decide +kernel)
/-- Nothing for an empty text -/
theorem help_wrong4 : ¬HelpLaw (fun d o s => if docLines d = [] then [] else helpO d o s) := help_wrong (cs " \n") none S0 (by decide +kernel)
theorem invalid_wrong {p : Env → T → T → C Unit} (c a s) (h : view (p E0 c a s) ≠ view (invalidArg E0 c a s)) : ¬InvalidLaw p := fun L => h (by rw [invalid_only L])
/-- No word for an empty argument -/
theorem invalid_wrong1 : ¬InvalidLaw (fun env c a => do error (cs "Invalid argument: " ++ a); (match env.doc c with | some d => do message (helpDoc d true (← get)) | none => pure ())) := invalid_wrong (cs "do_enable") [] S0 (by decide +kernel)
/-- All of the help -/
theorem invalid_wrong2 : ¬InvalidLaw (fun env c a => do error (cs "Invalid argument: " ++ a); (match env.doc c with | some d => do message (helpDoc d false (← get)) | none => pure ())) := invalid_wrong (cs "do_enable") (cs "x") S0 (by decide +kernel)
/-- A line also when there is no doc -/
theorem invalid_wrong3 : ¬InvalidLaw (fun env c a => do error (cs "Invalid argument: " ++ a); message (helpDoc ((env.doc c).getD []) true (← get))) := invalid_wrong (cs "do_x") (cs "x") S0 (by decide +kernel)
theorem silence_wrong {p : T → C Unit} (a s) (h : view (p a s) ≠ view (silence a s)) : ¬SilenceLaw p := fun L => h (by rw [silence_only L])
/-- The last goes, whatever it is -/
theorem silence_wrong1 : ¬SilenceLaw (fun _ => modify fun s => { s with queue := s.queue.dropLast }) := silence_wrong [] { S0 with queue := [cs "x"] } (by decide +kernel)
/-- Every one goes -/
theorem silence_wrong2 : ¬SilenceLaw (fun _ => modify fun s => { s with queue := s.queue.filter (· ≠ cs "_pdbcmd_print_frame_status") }) := silence_wrong [] { S0 with queue := [cs "_pdbcmd_print_frame_status", cs "x"] } (by decide +kernel)
/-- Nothing goes -/
theorem silence_wrong3 : ¬SilenceLaw (fun _ => pure ()) := silence_wrong [] { S0 with queue := [cs "_pdbcmd_print_frame_status"] } (by decide +kernel)
theorem restore_wrong {p : T → C Unit} (a s) (h : view (p a s) ≠ view (restoreLast a s)) : ¬RestoreLaw p := fun L => h (by rw [L a s]; rfl)
/-- The argument is not read -/
theorem restore_wrong1 : ¬RestoreLaw (fun _ => modify fun s => { s with lastcmd := [] }) := restore_wrong (cs "a") S0 (by decide +kernel)
/-- An empty one is passed over -/
theorem restore_wrong2 : ¬RestoreLaw (fun a => if a = [] then pure () else restoreLast a) := restore_wrong [] { S0 with lastcmd := cs "a" } (by decide +kernel)
/-- It is put in the queue -/
theorem restore_wrong3 : ¬RestoreLaw (fun a => modify fun s => { s with queue := s.queue ++ [a] }) := restore_wrong (cs "a") S0 (by decide +kernel)

/-! ### Places -/
/-- For E0 the law leaves one answer. -/
theorem lookup_E0 {p : Env → Nat → T → Option T} (L : LookupLaw p) (name : T) (env : Env) (he : env = E0 ∨ env = { E0 with path := [] }) (h : p env 9 name ≠ lookup env 9 name) : False := h (by
  have l := L env 9 name; have m := lookup_proven env 9 name
  simp only at l m
  generalize fileName name = file at l m
  have hl : ∀ a ∈ env.path, ∃ e, Leads env.link 9 a e := by
    rcases he with he | he <;> subst he
    · intro a ha
      have ha : a = cs "/none" ∨ a = cs "/l" ∨ a = cs "/d" := by simpa [E0] using ha
      rcases ha with h | h | h <;> subst h
      · exact ⟨_, .stop (by decide +kernel)⟩
      · exact ⟨cs "/k", .step (d' := cs "/k") (by decide +kernel) (.stop (by decide +kernel))⟩
      · exact ⟨_, .stop (by decide +kernel)⟩
    · intro a ha; cases ha
  by_cases h1 : file.head? = some 47
  · cases h2 : env.exists_ file with
    | true => rw [(l.1 h1).1 h2, (m.1 h1).1 h2]
    | false => rw [(l.1 h1).2 h2, (m.1 h1).2 h2]
  · have l := l.2 h1; have m := m.2 h1
    have key : ∀ bs as, env.path = as ++ bs → (∀ a ∈ as, ∃ e, Leads env.link 9 a e ∧ env.exists_ (PyLean.TextLibs.Path.glue e file) = false) → p env 9 name = lookup env 9 name := by
      intro bs
      induction bs with
      | nil => intro as h2 h3; rw [List.append_nil] at h2; rw [l.2 (h2 ▸ h3), m.2 (h2 ▸ h3)]
      | cons d bs ih =>
        intro as h2 h3
        obtain ⟨e, h4⟩ := hl d (by rw [h2]; simp)
        cases h5 : env.exists_ (PyLean.TextLibs.Path.glue e file) with
        | true => rw [l.1 as d bs e h2 h3 h4 h5, m.1 as d bs e h2 h3 h4 h5]
        | false =>
          refine ih (as ++ [d]) (by rw [h2]; simp) (fun a ha => ?_)
          rcases List.mem_append.1 ha with ha | ha
          · exact h3 a ha
          · cases List.mem_singleton.1 ha; exact ⟨e, h4, h5⟩
    exact key env.path [] rfl (by simp))
/-- The dots stay -/
theorem lookup_wrong1 : ¬LookupLaw (fun env n name => firstFound env n (name ++ cs ".py") env.path) := fun L => lookup_E0 L (cs "p.q") E0 (.inl rfl) (by decide +kernel)
/-- '.py' is put behind a name that has it -/
theorem lookup_wrong2 : ¬LookupLaw (fun env n name => lookup env n (name.map (fun c => if c = 46 then 47 else c) ++ cs ".py")) := fun L => lookup_E0 L (cs "m.py") E0 (.inl rfl) (by decide +kernel)
/-- An absolute name is given back without a look -/
theorem lookup_wrong3 : ¬LookupLaw (fun env n name => if (fileName name).head? = some 47 then some (fileName name) else lookup env n name) := fun L => lookup_E0 L (cs "/x.py") E0 (.inl rfl) (by decide +kernel)
/-- Only the first directory -/
theorem lookup_wrong4 : ¬LookupLaw (fun env n name => lookup { env with path := env.path.take 1 } n name) := fun L => lookup_E0 L (cs "m") E0 (.inl rfl) (by decide +kernel)
/-- The file name when nothing is found -/
theorem lookup_wrong5 : ¬LookupLaw (fun env n name => some ((lookup env n name).getD (fileName name))) := fun L => lookup_E0 L (cs "x") E0 (.inl rfl) (by decide +kernel)
theorem default_wrong {p : C T} (s) (h : (value (p s), view (p s)) ≠ (value (defaultFile s), view (defaultFile s))) : ¬DefaultLaw p := fun L => h (by rw [default_only L])
def strS : P := { S0 with w := { W0 with fr := fun _ => { line := 1, code := ⟨cs "<string>", [], 1, false, []⟩ } } }
/-- mainpyfile always -/
theorem default_wrong1 : ¬DefaultLaw (fun s => match s.cur with | none => defaultFile s | some _ => (.ok s.main, s)) := default_wrong S0 (by decide +kernel)
/-- mainpyfile also when it is empty -/
theorem default_wrong2 : ¬DefaultLaw (fun s => match s.cur with | none => defaultFile s | some f => (.ok (if (s.w.fr f).code.file = cs "<string>" then s.main else (s.w.fr f).code.file), s)) := default_wrong strS (by decide +kernel)
/-- mainpyfile without a frame -/
theorem default_wrong3 : ¬DefaultLaw (fun s => match s.cur with | none => (.ok s.main, s) | some _ => defaultFile s) := default_wrong { S0 with cur := none } (by decide +kernel)
/-- '<string>' as it is -/
theorem default_wrong4 : ¬DefaultLaw (fun s => match s.cur with | none => defaultFile s | some f => (.ok (s.w.fr f).code.file, s)) := default_wrong { strS with main := cs "/m.py" } (by decide +kernel)
theorem lineinfo_wrong {p : Env → Nat → T → C (Option (T × T × Int))} (t s) (h : (value (p E0 9 t s), view (p E0 9 t s)) ≠ (value (lineinfo E0 9 t s), view (lineinfo E0 9 t s))) : ¬LineinfoLaw p := fun L => h (by rw [lineinfo_only L])
/-- Quotes are not read -/
theorem lineinfo_wrong1 : ¬LineinfoLaw (fun env n t => if 39 ∈ t then pure none else lineinfo env n t) := lineinfo_wrong (cs "'h'") S0 (by decide +kernel)
/-- 'self' is not passed over -/
theorem lineinfo_wrong2 : ¬LineinfoLaw (fun env n t => if (cs "self.").isPrefixOf t then pure none else lineinfo env n t) := lineinfo_wrong (cs "self.h") S0 (by decide +kernel)
/-- The module is dropped, and the default file read -/
theorem lineinfo_wrong3 : ¬LineinfoLaw (fun env n t => match cutR 46 t with | some (_, i) => lineinfo env n i | none => lineinfo env n t) := lineinfo_wrong (cs "zz.h") S0 (by decide +kernel)
/-- Without a frame there is no answer instead of the AttributeError -/
theorem lineinfo_wrong4 : ¬LineinfoLaw (fun env n t s => if s.cur = none then (.ok none, s) else lineinfo env n t s) := lineinfo_wrong (cs "m.h") { S0 with cur := none } (by decide +kernel)
/-- The last part is taken for the function -/
theorem lineinfo_wrong5 : ¬LineinfoLaw (fun env n t => match splitC 46 t with | [a, _, c] => lineinfo env n (a ++ cs "." ++ c) | _ => lineinfo env n t) := lineinfo_wrong (cs "m.C.h") S0 (by decide +kernel)
theorem checkline_wrong {p : Env → T → Int → Option Nat → C Int} (f l g s) (h : (value (p E0 f l g s), view (p E0 f l g s)) ≠ (value (checkline E0 f l g s), view (checkline E0 f l g s))) : ¬ChecklineLaw p := fun L => h (by rw [checkline_only L])
/-- The globals are not given on -/
theorem checkline_wrong1 : ¬ChecklineLaw (fun env f l _ => checkline env f l none) := checkline_wrong (cs "/v") 1 (some 7) S0 (by decide +kernel)
/-- Lines are counted from 0 -/
theorem checkline_wrong2 : ¬ChecklineLaw (fun env f l g => checkline env f (l + 1) g) := checkline_wrong (cs "/a.py") 1 none S0 (by decide +kernel)
/-- A comment is a line -/
theorem checkline_wrong3 : ¬ChecklineLaw (fun env f l g s => if (strip (lineAt (env.lines f g) l)).head? = some 35 then (.ok l, s) else checkline env f l g s) := checkline_wrong (cs "/a.py") 3 none S0 (by decide +kernel)
/-- The same words at the end of the file as for a blank line -/
theorem checkline_wrong4 : ¬ChecklineLaw (fun env f l g s => if lineAt (env.lines f g) l = [] then (.ok 0, complain (cs "Blank or comment") s) else checkline env f l g s) := checkline_wrong (cs "/a.py") 9 none S0 (by decide +kernel)

/-! ### break -/
theorem place_wrong {p : Env → Nat → T → C (Option Place)} (a s) (h : (value (p E0 9 a s), view (p E0 9 a s)) ≠ (value (place E0 9 a s), view (place E0 9 a s))) : ¬PlaceLaw p := fun L => h (by rw [place_only L])
/-- The globals of the function are dropped -/
theorem place_wrong1 : ¬PlaceLaw (fun env n a => do return (← place env n a).map fun x => { x with globals := none }) := place_wrong (cs "g") S0 (by decide +kernel)
/-- co_firstlineno for the first line of the body -/
theorem place_wrong2 : ¬PlaceLaw (fun env n a s => match (s.cur.bind (env.eval a)).bind ofObj with | some (name, _, file, g) => (.ok (some ⟨file, 1, some name, some g⟩), s) | none => place env n a s) := place_wrong (cs "g") S0 (by decide +kernel)
/-- `__func__` is not read -/
theorem place_wrong3 : ¬PlaceLaw (fun env n a => place { env with eval := fun t f => match env.eval t f with | some (.mk _ c g) => some (.mk .no c g) | none => none } n a) := place_wrong (cs "o.g") S0 (by decide +kernel)
theorem set_wrong {p : Env → Bool → Option T → Place → C Unit} (t c x s) (h : view (p E0 t c x s) ≠ view (setAt E0 t c x s)) : ¬SetLaw p := fun L => h (by rw [set_only L])
/-- The name of the function is dropped -/
theorem set_wrong1 : ¬SetLaw (fun env t c x => setAt env t c { x with func := none }) := set_wrong false none ⟨cs "/a.py", 1, some (cs "g"), none⟩ S0 (by decide +kernel)
/-- The first breakpoint of the line is told -/
theorem set_wrong2 : ¬SetLaw (fun env t c x s => match setAt env t c x s with | (r, s') => if s.w.bynum.length = 3 then (r, say (cs "Breakpoint 1 at /a.py:1") s) else (r, s')) := set_wrong false none ⟨cs "/a.py", 1, none, none⟩ S1 (by decide +kernel)
/-- The line is not checked -/
theorem set_wrong3 : ¬SetLaw (fun env t c x => setAt { env with lines := fun _ _ => List.replicate 9 (cs "x\n") } t c x) := set_wrong false none ⟨cs "/a.py", 3, none, none⟩ S0 (by decide +kernel)
theorem spot_only {p : Env → Nat → T → Bool → Option T → C Unit} (L : SpotLaw p) : p = spot := by
  funext env n a t c s
  rcases h : place env n a s with ⟨r, s'⟩
  have l := L env n a t c s r s' h; have m := spot_proven env n a t c s r s' h
  match r with
  | .error e => rw [l.1 e rfl, m.1 e rfl]
  | .ok none => rw [l.2.1 rfl, m.2.1 rfl]
  | .ok (some x) => rw [l.2.2 x rfl, m.2.2 x rfl]
theorem spot_wrong {p : Env → Nat → T → Bool → Option T → C Unit} (a t c s) (h : view (p E0 9 a t c s) ≠ view (spot E0 9 a t c s)) : ¬SpotLaw p := fun L => h (by rw [spot_only L])
/-- The condition is dropped -/
theorem spot_wrong1 : ¬SpotLaw (fun env n a t _ => spot env n a t none) := spot_wrong (cs "1") false (some (cs "c")) S0 (by decide +kernel)
/-- temporary is dropped -/
theorem spot_wrong2 : ¬SpotLaw (fun env n a _ c => spot env n a false c) := spot_wrong (cs "1") true none S0 (by decide +kernel)
/-- Without a place the default file and line 1 are taken -/
theorem spot_wrong3 : ¬SpotLaw (fun env n a t c => do match ← place env n a with | some x => setAt env t c x | none => setAt env t c ⟨[], 1, none, none⟩) := spot_wrong (cs "m:x") false none S0 (by decide +kernel)
theorem break_wrong {p : Env → Nat → T → Option Bool → C Unit} (a t s) (h : view (p E0 9 a t s) ≠ view (breakO E0 9 a t s)) : ¬BreakLaw p := fun L => h (by rw [break_only L])
/-- temporary is True when it is left out -/
theorem break_wrong1 : ¬BreakLaw (fun env n a t => doBreak env n a (t.getD true)) := break_wrong (cs "1") none S0 (by decide +kernel)
/-- The last comma begins the condition -/
theorem break_wrong2 : ¬BreakLaw (fun env n a t => match cutR 44 a with | some (x, c) => spot env n (rstrip x) (t.getD false) (some (lstrip c)) | none => breakO env n a t) := break_wrong (cs "1, x,y") none S0 (by decide +kernel)
/-- The condition is not compiled -/
theorem break_wrong3 : ¬BreakLaw (fun env n a t => breakO { env with compile := fun _ _ _ => none } n a t) := break_wrong (cs "1, bad") none S0 (by decide +kernel)
/-- An exception that is no Exception, from the condition, is lost -/
theorem break_wrong4 : ¬BreakLaw (fun env n a t s => match breakO env n a t s with | (.error _, s) => (.ok (), s) | r => r) := break_wrong (cs "1, stop") none S0 (by decide +kernel)
/-- The head of the table also when there is no breakpoint -/
theorem break_wrong5 : ¬BreakLaw (fun env n a t => if a = [] then (do message (cs "Num Type         Disp Enb   Where"); listAll (← get).w.bynum) else breakO env n a t) := break_wrong [] none S0 (by decide +kernel)
/-- The breakpoints that were deleted are told too -/
theorem break_wrong6 : ¬BreakLaw (fun env n a t s => if a = [] then saysAll (.ok (cs "Num Type         Disp Enb   Where") :: [0, 1].map fun i => Bd.bpformat (s.w.bp i)) s else breakO env n a t s) := break_wrong [] none S2 (by decide +kernel)
theorem tbreak_wrong {p : Env → Nat → T → C Unit} (a s) (h : view (p E0 9 a s) ≠ view (doTbreak E0 9 a s)) : ¬TbreakLaw p := fun L => h (by rw [L]; rfl)
/-- A breakpoint that stays -/
theorem tbreak_wrong1 : ¬TbreakLaw (fun env n a => doBreak env n a) := tbreak_wrong (cs "1") S0 (by decide +kernel)
/-- The condition is cut off -/
theorem tbreak_wrong2 : ¬TbreakLaw (fun env n a => doBreak env n (a.takeWhile (· ≠ 44)) true) := tbreak_wrong (cs "1, c") S0 (by decide +kernel)
/-- An empty argument is an error -/
theorem tbreak_wrong3 : ¬TbreakLaw (fun env n a => if a = [] then invalidArg env (cs "do_tbreak") a else doBreak env n a true) := tbreak_wrong [] S1 (by decide +kernel)

/-! ### enable, disable, condition, ignore, clear -/
theorem enable_wrong {p : Env → T → C Unit} (a s) (h : view (p E0 a s) ≠ view (doEnable E0 a s)) : ¬EnableLaw p := fun L => h (by rw [switch_only L enable_proven])
/-- The flag becomes False -/
theorem enable_wrong1 : ¬EnableLaw doDisable := enable_wrong (cs "1") S1 (by decide +kernel)
/-- Only the first number -/
theorem enable_wrong2 : ¬EnableLaw (fun env a => doEnable env (a.takeWhile (· ≠ 32))) := enable_wrong (cs "1 2") S1 (by decide +kernel)
/-- It stops at the first bad number -/
theorem enable_wrong3 : ¬EnableLaw (fun env a => match words a with | i :: r => (do match getByNumber (.text i) (← get).w with | .error m => error m | .ok _ => doEnable env a) | [] => doEnable env a) := enable_wrong (cs "x 1") S1 (by decide +kernel)
/-- Nothing is told for an empty argument -/
theorem enable_wrong4 : ¬EnableLaw (fun env a => if a = [] then pure () else doEnable env a) := enable_wrong [] S1 (by decide +kernel)
theorem disable_wrong {p : Env → T → C Unit} (a s) (h : view (p E0 a s) ≠ view (doDisable E0 a s)) : ¬DisableLaw p := fun L => h (by rw [switch_only L disable_proven])
/-- The flag becomes True -/
theorem disable_wrong1 : ¬DisableLaw doEnable := disable_wrong (cs "1") S1 (by decide +kernel)
/-- Bad numbers are passed over without a word -/
theorem disable_wrong2 : ¬DisableLaw (fun env a => if a = [] then doDisable env a else do for i in words a do match getByNumber (.text i) (← get).w with | .error _ => pure () | .ok _ => doDisable env i) := disable_wrong (cs "9") S1 (by decide +kernel)
/-- The usage of enable -/
theorem disable_wrong3 : ¬DisableLaw (fun env a => if a = [] then invalidArg env (cs "do_x") a else doDisable env a) := disable_wrong [] S1 (by decide +kernel)
theorem condition_wrong {p : Env → T → C Unit} (a s) (h : view (p E0 a s) ≠ view (doCondition E0 a s)) : ¬ConditionLaw p := fun L => h (by rw [condition_only L])
/-- The condition is stripped -/
theorem condition_wrong1 : ¬ConditionLaw (fun env a => match cutL 32 a with | some (n, c) => doCondition env (n ++ cs " " ++ strip c) | none => doCondition env a) := condition_wrong (cs "1  c") S1 (by decide +kernel)
/-- Without a condition the old one stays -/
theorem condition_wrong2 : ¬ConditionLaw (fun env a => if 32 ∈ a then doCondition env a else do match getByNumber (.text a) (← get).w with | .error m => error m | .ok _ => message (cs "Breakpoint " ++ a ++ cs " is now unconditional.")) := condition_wrong (cs "2") S1 (by decide +kernel)
/-- A condition that does not compile is set -/
theorem condition_wrong3 : ¬ConditionLaw (fun env a => doCondition { env with compile := fun _ _ _ => none } a) := condition_wrong (cs "1 bad") S1 (by decide +kernel)
/-- The number is looked at first -/
theorem condition_wrong4 : ¬ConditionLaw (fun env a => match cutL 32 a with | some (n, _) => (do match getByNumber (.text (strip n)) (← get).w with | .error m => error m | .ok _ => doCondition env a) | none => doCondition env a) := condition_wrong (cs "9 bad") S1 (by decide +kernel)
theorem ignore_wrong {p : Env → T → C Unit} (a s) (h : view (p E0 a s) ≠ view (doIgnore E0 a s)) : ¬IgnoreLaw p := fun L => h (by rw [ignore_only L])
/-- 1 when the count is left out -/
theorem ignore_wrong1 : ¬IgnoreLaw (fun env a => match words a with | [n] => ignoreGo n 1 | _ => doIgnore env a) := ignore_wrong (cs "1") S1 (by decide +kernel)
/-- A negative count becomes 0 -/
theorem ignore_wrong2 : ¬IgnoreLaw (fun env a => match words a with | [n, c] => (match int c with | some c => ignoreGo n (max c 0) | none => doIgnore env a) | _ => doIgnore env a) := ignore_wrong (cs "1 -2") S1 (by decide +kernel)
/-- '1 crossings' -/
theorem ignore_wrong3 : ¬IgnoreLaw (fun env a s => match doIgnore env a s with | (r, s') => if words a = [cs "1", cs "1"] then (r, say (cs "Will ignore next 1 crossings of breakpoint 1.") { s' with out := s.out }) else (r, s')) := ignore_wrong (cs "1 1") S1 (by decide +kernel)
/-- A third word is dropped -/
theorem ignore_wrong4 : ¬IgnoreLaw (fun env a => match words a with | x :: y :: _ => doIgnore env (x ++ cs " " ++ y) | _ => doIgnore env a) := ignore_wrong (cs "1 2 3") S1 (by decide +kernel)
theorem confirm_wrong {p : Env → T → T → C T} (q d s) (h : (value (p E0 q d s), view (p E0 q d s)) ≠ (value (confirm E0 q d s), view (confirm E0 q d s))) : ¬ConfirmLaw p := fun L => h (by rw [confirm_only L])
/-- The reply as it is -/
theorem confirm_wrong1 : ¬ConfirmLaw (fun env q d => match env.input q with | .ok r => pure r | .error _ => confirm env q d) := confirm_wrong (cs "Clear all breaks? ") (cs "no") S0 (by decide +kernel)
/-- The default is not read -/
theorem confirm_wrong2 : ¬ConfirmLaw (fun env q _ => confirm env q (cs "no")) := confirm_wrong (cs "?") (cs "yes") S0 (by decide +kernel)
/-- The EOFError goes on -/
theorem confirm_wrong3 : ¬ConfirmLaw (fun env q d => match env.input q with | .ok _ => confirm env q d | .error e => raise e) := confirm_wrong (cs "?") (cs "yes") S0 (by decide +kernel)
/-- The question is not put -/
theorem confirm_wrong4 : ¬ConfirmLaw (fun env _ d => confirm env [] d) := confirm_wrong (cs "Clear all breaks? ") (cs "no") S0 (by decide +kernel)
theorem clear_wrong {p : Env → T → C Unit} (a s) (h : view (p E0 a s) ≠ view (doClear E0 a s)) : ¬ClearLaw p := fun L => h (by rw [clear_only L])
/-- No question is put -/
theorem clear_wrong1 : ¬ClearLaw (fun env a => doClear (if a = [] then { env with input := fun _ => .ok (cs "no") } else env) a) := clear_wrong [] S1 (by decide +kernel)
/-- The breakpoints are not told -/
theorem clear_wrong2 : ¬ClearLaw (fun env a s => match doClear env a s with | (r, s') => (r, { s' with out := s.out })) := clear_wrong (cs "1") S1 (by decide +kernel)
/-- The first colon ends the file name -/
theorem clear_wrong3 : ¬ClearLaw (fun env a => match cutL 58 a with | some (_, n) => (if int n = none then error (cs "Invalid line number (" ++ n ++ cs ")") else doClear env a) | none => doClear env a) := clear_wrong (cs "C:/a.py:1") S1 (by decide +kernel)
/-- A number stands for a line of the current file -/
theorem clear_wrong4 : ¬ClearLaw (fun env a => doClear env (if a ≠ [] ∧ 58 ∉ a then cs "/a.py:" ++ a else a)) := clear_wrong (cs "2") S1 (by decide +kernel)

/-! ### commands -/
theorem def_wrong {p : Env → T → C Bool} (l s) (h : (value (p E0 l s), view (p E0 l s)) ≠ (value (defLine E0 l s), view (defLine E0 l s))) : ¬DefLaw p := fun L => h (by rw [def_only L])
def D1 : P := { S1 with bnum := some 1, defining := true }
/-- A command that lets the program run does not end the list -/
theorem def_wrong1 : ¬DefLaw (fun env l s => match defLine env l s with | (.ok _, s') => (.ok (decide (strip l = cs "end")), s') | r => r) := def_wrong (cs "c") D1 (by decide +kernel)
/-- The argument is dropped -/
theorem def_wrong2 : ¬DefLaw (fun env l => defLine env (l.takeWhile (· ≠ 32))) := def_wrong (cs "p x") D1 (by decide +kernel)
/-- 'silent' is stored as it is -/
theorem def_wrong3 : ¬DefLaw (fun env l s => match parseline l, s.bnum with | some (w, _), some b => if w = cs "silent" then (.ok false, { s with cmds := dset b (((dget b s.cmds).getD []) ++ [w]) s.cmds }) else defLine env l s | _, _ => defLine env l s) := def_wrong (cs "silent") D1 (by decide +kernel)
/-- Commands without a list are dropped instead of the KeyError -/
theorem def_wrong4 : ¬DefLaw (fun env l s => match defLine env l s with | (.error _, s') => (.ok false, s') | r => r) := def_wrong (cs "p x") S1 (by decide +kernel)
/-- No line end after EOF -/
theorem def_wrong5 : ¬DefLaw (fun env l s => if l = cs "EOF" then (.ok true, s) else defLine env l s) := def_wrong (cs "EOF") D1 (by decide +kernel)
theorem commands_wrong {p : Env → C Unit → T → C Unit} (loop a s) (h : view (p E0 loop a s) ≠ view (doCommands E0 loop a s)) : ¬CommandsLaw p := fun L => h (by rw [commands_only L])
/-- A loop that reads one line, and one that is interrupted after it -/
def one : C Unit := do let _ ← defLine E0 (cs "p x")
def cutBy (cls : String) : C Unit := do one; raise ⟨cls, []⟩
/-- After an interrupt the new commands stay -/
theorem commands_wrong1 : ¬CommandsLaw (fun env loop a => doCommands env (fun s => match loop s with | (_, s) => (.ok (), s)) a) := commands_wrong (cutBy "KeyboardInterrupt") (cs "1") S1 (by decide +kernel)
/-- The first breakpoint when none is given -/
theorem commands_wrong2 : ¬CommandsLaw (fun env loop a => doCommands env loop (if a = [] then cs "1" else a)) := commands_wrong one [] S1 (by decide +kernel)
/-- After another exception the prompt is not given back -/
theorem commands_wrong3 : ¬CommandsLaw (fun env loop a s => match doCommands env loop a s with | (.error e, s) => (.error e, { s with prompt := cs "(com) " }) | r => r) := commands_wrong (cutBy "SystemExit") (cs "1") S1 (by decide +kernel)
/-- The new commands are put behind the old ones -/
theorem commands_wrong4 : ¬CommandsLaw (fun env loop a s => doCommands env (do modify (fun q => { q with cmds := s.cmds }); loop) a s) := commands_wrong one (cs "1") S1 (by decide +kernel)
/-- A number without a breakpoint gets its commands -/
theorem commands_wrong5 : ¬CommandsLaw (fun env loop a s => match int a with | some 9 => (do modify (fun q => { q with bnum := some 9, cmds := dset 9 [] q.cmds }); loop) s | _ => doCommands env loop a s) := commands_wrong one (cs "9") S1 (by decide +kernel)
/-- An entry that the loop has taken out already does not matter -/
def outBy : C Unit := do modify fun q => { q with cmds := ddel 1 q.cmds }; raise ⟨"KeyboardInterrupt", []⟩
theorem commands_wrong6 : ¬CommandsLaw (fun env loop a s => match doCommands env loop a s with
    | (.error e, s) => if e.cls = "KeyError" then (.ok (), complain (cs "command definition aborted, old commands restored") s) else (.error e, s)
    | r => r) := commands_wrong outBy (cs "1") { S1 with cmds := [] } (by decide +kernel)

/-! ### The statements of the entries -/
def SayHere : Prop := MessageLaw messageO ∧ ErrorLaw error
theorem sayHere : SayHere := ⟨message_proven, error_proven⟩
def UsageHere : Prop := FormatLaw formatExc ∧ CompileLaw compileO ∧ CompileUsed compileO ∧ HelpLaw helpO ∧ InvalidLaw invalidArg
theorem usageHere : UsageHere := ⟨format_proven, compile_proven, compile_used, help_proven, invalid_proven⟩
def QueueHere : Prop := SilenceLaw silence ∧ RestoreLaw restoreLast
theorem queueHere : QueueHere := ⟨silence_proven, restore_proven⟩
def FileHere : Prop := LookupLaw lookup ∧ DefaultLaw defaultFile
theorem fileHere : FileHere := ⟨lookup_proven, default_proven⟩
def LineHere : Prop := LineinfoLaw lineinfo ∧ ChecklineLaw checkline
theorem lineHere : LineHere := ⟨lineinfo_proven, checkline_proven⟩
def BreakHere : Prop := BreakLaw breakO ∧ SpotLaw spot ∧ PlaceLaw place ∧ SetLaw setAt ∧ TbreakLaw doTbreak
theorem breakHere : BreakHere := ⟨break_proven, spot_proven, place_proven, set_proven, tbreak_proven⟩
def SwitchHere : Prop := EnableLaw doEnable ∧ DisableLaw doDisable
theorem switchHere : SwitchHere := ⟨enable_proven, disable_proven⟩
def ConditionHere : Prop := ConditionLaw doCondition ∧ IgnoreLaw doIgnore
theorem conditionHere : ConditionHere := ⟨condition_proven, ignore_proven⟩
def ClearHere : Prop := ConfirmLaw confirm ∧ ClearLaw doClear
theorem clearHere : ClearHere := ⟨confirm_proven, clear_proven⟩
def CommandsHere : Prop := CommandsLaw doCommands ∧ DefLaw defLine
theorem commandsHere : CommandsHere := ⟨commands_proven, def_proven⟩
end PyLean.TextLibs.Pdb

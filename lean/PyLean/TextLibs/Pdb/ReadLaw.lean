import PyLean.TextLibs.Pdb.ExecLaw

/-! The laws of _exec_in_closure, _exec_await, _read_code, default, do_debug, do_interact and set_trace_async -/

namespace PyLean.TextLibs.Pdb.Out

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### Values of a kind; other answers are outside, and the model marks them -/
def IsList {β : Type} (v : V) (s : S) (y : R β) (K : List V → Prop) : Prop := (∀ l, v.members = some l → K l) ∧ (v.members = none → y = (.error badShape, s))
theorem isList_iff {β : Type} {v} {s : S} {y : R β} {K} {k : List V → S → R β} {w} (h : ∀ l, K l ↔ y = k l s) : IsList v s y K ↔ y = Then (listM v w s) k := by
  unfold IsList listM
  cases v.members with
  | none => exact ⟨fun l => l.2 rfl, fun l => ⟨fun _ q => (by cases q), fun _ => l⟩⟩
  | some m => exact ⟨fun l => (h m).1 (l.1 m rfl), fun l => ⟨fun _ q => (by cases q; exact (h m).2 l), fun q => by cases q⟩⟩
def IsNames {β : Type} (v : V) (s : S) (y : R β) (K : Names → Prop) : Prop := (∀ l, namesOf v = some l → K l) ∧ (namesOf v = none → y = (.error badShape, s))
theorem isNames_iff {β : Type} {v} {s : S} {y : R β} {K} {k : Names → S → R β} {w} (h : ∀ l, K l ↔ y = k l s) : IsNames v s y K ↔ y = Then (namesM v w s) k := by
  unfold IsNames namesM
  cases namesOf v with
  | none => exact ⟨fun l => l.2 rfl, fun l => ⟨fun _ q => (by cases q), fun _ => l⟩⟩
  | some m => exact ⟨fun l => (h m).1 (l.1 m rfl), fun l => ⟨fun _ q => (by cases q; exact (h m).2 l), fun q => by cases q⟩⟩
def IsPair {β : Type} (v : V) (s : S) (y : R β) (K : V → V → Prop) : Prop := (∀ a b, v = V.list [a, b] → K a b) ∧ ((∀ a b, v ≠ V.list [a, b]) → y = (.error badShape, s))
theorem isPair_iff {β : Type} {v} {s : S} {y : R β} {K} {k : V × V → S → R β} {w} (h : ∀ a b, K a b ↔ y = k (a, b) s) : IsPair v s y K ↔ y = Then (pair v w s) k := by
  unfold IsPair
  by_cases e : ∃ a b, v = V.list [a, b]
  · obtain ⟨a, b, e⟩ := e; subst e
    exact ⟨fun l => (h a b).1 (l.1 a b rfl), fun l => ⟨fun _ _ q => (by cases q; exact (h a b).2 l), fun q => absurd rfl (q a b)⟩⟩
  · have e' : pair v w s = (.error badShape, s) := by
      unfold pair; split
      · exact absurd ⟨_, _, rfl⟩ e
      · rfl
    rw [e']
    exact ⟨fun l => l.2 fun a b q => e ⟨a, b, q⟩, fun l => ⟨fun a b q => absurd ⟨a, b, q⟩ e, fun _ => l⟩⟩

/-! ### _exec_in_closure -/
/-- The text that is compiled for the source, line by line: __pdb_outer has each name as a variable of its own, so that __pdb_scope, which runs the source in a try statement, takes them from outside; its finally clause keeps the names at the end. -/
def ScopeLines (names : List T) (src : T) : List T :=
  [cs "def __pdb_outer():"] ++ names.map (fun n => cs "  " ++ n ++ cs " = None") ++ [cs "  def __pdb_scope():"] ++ names.map (fun n => cs "    nonlocal " ++ n) ++
  [indented (cs "    ") (joined [cs "try:", indented (cs "  ") src, cs "finally:", cs "  __pdb_eval__['write_back'] = locals()"]), cs "  return __pdb_scope.__code__"]
theorem joined_cons (a b : T) (l : List T) : joined (a :: b :: l) = a ++ 10 :: joined (b :: l) := by simp [joined, List.intercalate]
theorem joined_append : ∀ (a : List T) {b : List T}, a ≠ [] → b ≠ [] → joined (a ++ b) = joined a ++ 10 :: joined b
  | [], _, h, _ => absurd rfl h
  | [x], y :: b, _, _ => by rw [List.singleton_append, joined_cons]; simp [joined, List.intercalate]
  | x :: z :: a, y :: b, _, h => by
    have := joined_append (z :: a) (b := y :: b) (by simp) h
    rw [List.cons_append, List.cons_append, joined_cons, ← List.cons_append, this, joined_cons]; simp
theorem closureText_lines {names : List T} (h : names ≠ []) (src : T) : closureText names (tried src) = joined (ScopeLines names src) := by
  have e1 : cs "def __pdb_outer():\n" = cs "def __pdb_outer():" ++ [10] := by decide +kernel
  have e2 : cs "  def __pdb_scope():\n" = cs "  def __pdb_scope():" ++ [10] := by decide +kernel
  have e3 : cs "\n" = [10] := by decide +kernel
  have e4 : cs "try:\n" = cs "try:" ++ [10] := by decide +kernel
  have e5 : cs "finally:\n" = cs "finally:" ++ [10] := by decide +kernel
  have one : ∀ t : T, joined [t] = t := fun t => by simp [joined, List.intercalate]
  have k : tried src = joined [cs "try:", indented (cs "  ") src, cs "finally:", cs "  __pdb_eval__['write_back'] = locals()"] := by
    rw [joined_cons, joined_cons, joined_cons, one]; unfold tried; rw [e3, e4, e5]; simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
  unfold ScopeLines closureText
  rw [← k, joined_append _ (by simp) (by simp), joined_append _ (by simp) (by simpa using h), joined_append _ (by simp) (by simp), joined_append _ (by simp) (by simpa using h), joined_cons, one, one, one, e1, e2, e3]
  simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
/-- What stands behind the code that ran: write_back without __pdb_eval__ goes into the locals (a KeyError when it is not there), a result that is not None is told, as repr gives it, and the answer is True. -/
def WroteAt (locals left : V) (w : World) (s : S) (y : R V) : Prop := IsPair left s y fun result back => IsNames back s y fun back =>
  (evalName ∉ names back → y = (.error (builtinX "KeyError" ["LookupError"] (cs "'__pdb_eval__'")), s)) ∧ (¬evalName ∉ names back →
    On (w.ask "update" [locals, dictV (back.filter fun x => x.1 != evalName)] s) y fun _ s =>
      (result ≠ .none → On (w.ask "repr" [result] s) y fun t s => On (w.ask "self.message" [t] s) y fun _ s => y = (.ok (.bool true), s)) ∧ (¬result ≠ .none → y = (.ok (.bool true), s)))
theorem wrote_iff {l left w s y} : WroteAt l left w s y ↔ y = writeBack l left w s := by
  have e : noKey evalName = builtinX "KeyError" ["LookupError"] (cs "'__pdb_eval__'") := by decide +kernel
  unfold writeBack
  simp only [bind_run, ask_run, ite_run, pure_run, raise_run, e]
  exact isPair_iff fun _ _ => isNames_iff fun _ => if_iff Iff.rfl (on_iff fun _ _ => if_iff (on_iff fun _ _ => on_iff fun _ _ => Iff.rfl) Iff.rfl)
/-- src runs with cells for the names that it takes from outside, each with the value of copy, None when copy has it not; False when making the code or running it raises an Exception. -/
def ScopeAt (copy : Names) (src : T) (globals locals : V) (w : World) (s : S) (y : R V) : Prop :=
  Or (w.ask "exec" [.str (joined (ScopeLines (names copy) src)), .dict .nil, .dict .nil] s) ["Exception"] y (fun _ s => y = (.ok (.bool false), s)) fun _ s =>
  On (w.ask "__pdb_outer" [] s) y fun code s => On (w.ask "co_freevars" [code] s) y fun free s => IsList free s y fun free =>
  Or (w.ask "exec" [code, globals, dictV copy] s [(cs "closure", V.list (free.map fun v => V.list [match v with | .str n => (copy.lookup n).getD .none | _ => .none]))]) ["Exception"] y (fun _ s => y = (.ok (.bool false), s)) fun left s =>
  WroteAt locals left w s y
theorem attempt_then {β : Type} (m : M V) (k : Option V → M β) (w s) : Then (attempt m w s) (fun a s => k a w s) = Else (m w s) ["Exception"] (fun _ s => k none w s) fun a s => k (some a) w s := by
  unfold attempt; rw [try_run, bind_run]
  rcases m w s with ⟨e | a, s⟩
  · simp only [then_error, Else]; split <;> rfl
  · rfl
theorem scope_iff {copy src g l w s y} (h : names copy ≠ []) : ScopeAt copy src g l w s y ↔ y = inScope copy src g l w s := by
  unfold inScope
  have k : closureText (copy.map (·.1)) (tried src) = joined (ScopeLines (names copy) src) := closureText_lines h src
  rw [bind_run, attempt_then, k]
  refine or_iff (fun _ _ => Iff.rfl) fun _ s => ?_
  simp only [bind_run, ask_run]
  refine on_iff fun _ _ => on_iff fun _ _ => isList_iff fun _ => ?_
  rw [attempt_then]
  exact or_iff (fun _ _ => Iff.rfl) fun _ _ => wrote_iff
/-- `_exec_in_closure`: False when the code has no code object among its constants; else the names are a copy of the locals with __pdb_eval__, and the source is made to keep its value when it can be compiled as an expression. -/
def ClosureAt (src : T) (globals locals : V) (w : World) (s : S) (y : R V) : Prop :=
  On (w.ask "compile" [.str src, st "<string>", st "exec"] s) y fun code s => On (w.ask "co_consts" [code] s) y fun consts s => IsList consts s y fun consts =>
  (consts.any isCode = false → y = (.ok (.bool false), s)) ∧ (¬consts.any isCode = false → On (w.ask "dict" [locals] s) y fun copy s => IsNames copy s y fun copy =>
    Or (w.ask "compile" [.str src, st "<string>", st "eval"] s) ["SyntaxError"] y
      (fun _ s => ScopeAt (upd copy evalName (dictV [(cs "result", .none), (cs "write_back", .dict .nil)])) src globals locals w s y)
      fun _ s => ScopeAt (upd copy evalName (dictV [(cs "result", .none), (cs "write_back", .dict .nil)])) (cs "__pdb_eval__['result'] = " ++ src) globals locals w s y)
theorem upd_ne (l n v) : names (upd l n v) ≠ [] := by
  rw [names_upd]; split
  · rename_i h; intro e; rw [e] at h; cases h
  · simp
theorem closure_iff {src g l w s y} : ClosureAt src g l w s y ↔ y = execInClosure src g l w s := by
  unfold execInClosure
  simp only [bind_run, ask_run, ite_run, pure_run]
  refine on_iff fun _ _ => on_iff fun _ _ => isList_iff fun _ => if_iff Iff.rfl (on_iff fun _ _ => isNames_iff fun copy => ?_)
  have e : ∀ (k : T → S → R V) s, Then (asResult src w s) k = Else (w.ask "compile" [.str src, st "<string>", st "eval"] s) ["SyntaxError"] (fun _ s => k src s) fun _ s => k (cs "__pdb_eval__['result'] = " ++ src) s := fun k s => by
    unfold asResult; rw [try_run, bind_run, ask_run]
    rcases w.ask "compile" [.str src, st "<string>", st "eval"] s with ⟨e | a, s⟩
    · simp only [then_error, Else]; split <;> rfl
    · rfl
  rw [e]
  exact or_iff (fun _ _ => scope_iff (upd_ne _ _ _)) fun _ _ => scope_iff (upd_ne _ _ _)

/-! ### _exec_await -/
/-- `_exec_await`: the source is the body of an async function __pdb_await, which puts its names into __pdb_locals at its end; it is made with the globals and the locals, and __pdb_locals, which is the locals; what the function gives becomes async_awaitable. -/
def AwaitAt (src : T) (globals locals : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "|" [globals, locals] s) y fun ns s => IsNames ns s y fun ns =>
  On (w.ask "exec" [.str (joined [cs "async def __pdb_await():", indented (cs "    ") src, cs "    __pdb_locals.update(locals())"]), dictV (upd ns (cs "__pdb_locals") locals)] s) y fun _ s =>
  On (w.ask "__pdb_await" [] s) y fun a s => y = (.ok .none, s.put [(cs "self.async_awaitable", a)])
theorem await_iff {src g l w s y} : AwaitAt src g l w s y ↔ y = execAwait src g l w s := by
  have e : awaitText src = joined [cs "async def __pdb_await():", indented (cs "    ") src, cs "    __pdb_locals.update(locals())"] := by
    have e1 : cs "async def __pdb_await():\n" = cs "async def __pdb_await():" ++ [10] := by decide +kernel
    have e3 : cs "\n" = [10] := by decide +kernel
    have one : ∀ t : T, joined [t] = t := fun t => by simp [joined, List.intercalate]
    unfold awaitText; rw [joined_cons, joined_cons, one, e1, e3]; simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
  unfold execAwait
  simp only [bind_run, ask_run, pure_run, set_run, then_ok, e]
  exact on_iff fun _ _ => isNames_iff fun _ => on_iff fun _ _ => on_iff fun _ _ => Iff.rfl

/-! ### _read_code -/
/-- The next line: input with the prompt when use_rawinput is true, where an EOFError or a KeyboardInterrupt means that there is none; else the prompt is written and flushed, and a line is read, without its line end; an empty one means that there is none. When there is none, lastcmd is empty and a line end is written. -/
def NextAt (w : World) (s : S) (r : R (Option T)) : Prop := Get s "self.use_rawinput" "Pdb" r fun u =>
  (u.truth = true → ∀ x : R T, On (w.ask "input" [st "...   "] s) x (fun v s => IsText v s x fun t => x = (.ok t, s)) →
    Or x ["EOFError", "KeyboardInterrupt"] r (fun _ s => On (w.ask "print" [st "\n"] (s.put [(cs "self.lastcmd", .str [])])) r fun _ s => r = (.ok none, s)) fun t s => r = (.ok (some t), s)) ∧
  (¬u.truth = true → Get s "self.stdout" "Pdb" r fun o => On (w.ask "write" [o, st "...   "] s) r fun _ s => Get s "self.stdout" "Pdb" r fun o => On (w.ask "flush" [o] s) r fun _ s =>
    Get s "self.stdin" "Pdb" r fun i => On (w.ask "readline" [i] s) r fun l s => IsText l s r fun l =>
      (l.length = 0 → Get (s.put [(cs "self.lastcmd", .str [])]) "self.stdout" "Pdb" r fun o => On (w.ask "write" [o, st "\n"] (s.put [(cs "self.lastcmd", .str [])])) r fun _ s => Get s "self.stdout" "Pdb" r fun o => On (w.ask "flush" [o] s) r fun _ s => r = (.ok none, s)) ∧
      (¬l.length = 0 → r = (.ok (some (l.reverse.dropWhile fun c => c = 13 ∨ c = 10).reverse), s)))
theorem next_iff {w s r} : NextAt w s r ↔ r = nextLine w s := by
  unfold nextLine
  simp only [bind_run, ask_run, ite_run, pure_run, try_run, set_run, then_ok]
  refine get_iff fun u => if_iff ?_ ?_
  · have k : ∀ x : R T, On (w.ask "input" [st "...   "] s) x (fun v s => IsText v s x fun t => x = (.ok t, s)) ↔ x = Then (w.ask "input" [st "...   "] s) fun v s => Then (text v w s) fun t s => (.ok t, s) := fun x => on_iff fun _ _ => isText_iff fun _ => Iff.rfl
    have e : (Else (Then (w.ask "input" [st "...   "] s) fun v s => Then (text v w s) fun t s => (.ok (some t), s)) ["EOFError", "KeyboardInterrupt"]
        (fun _ s => Then (w.ask "print" [st "\n"] (s.put [(cs "self.lastcmd", .str [])])) fun _ s => (.ok none, s)) fun a s => (.ok a, s)) =
        Else (Then (w.ask "input" [st "...   "] s) fun v s => Then (text v w s) fun t s => (.ok t, s)) ["EOFError", "KeyboardInterrupt"]
        (fun _ s => Then (w.ask "print" [st "\n"] (s.put [(cs "self.lastcmd", .str [])])) fun _ s => (.ok none, s)) fun a s => ((.ok (some a), s) : R (Option T)) := by
      simp only [else_then, else_ok]
    rw [e]
    have o := @or_iff T (Option T) (Then (w.ask "input" [st "...   "] s) fun v s => Then (text v w s) fun t s => (.ok t, s)) ["EOFError", "KeyboardInterrupt"] r _ _ _ _
      (fun _ s => on_iff (r := w.ask "print" [st "\n"] (s.put [(cs "self.lastcmd", .str [])])) fun _ s => Iff.rfl (a := r = (.ok none, s))) (fun t s => Iff.rfl (a := r = (.ok (some t), s)))
    exact ⟨fun l => o.1 (l _ ((k _).2 rfl)), fun l x hx => by rw [(k x).1 hx]; exact o.2 l⟩
  · exact get_iff fun _ => on_iff fun _ _ => get_iff fun _ => on_iff fun _ _ => get_iff fun _ => on_iff fun _ _ => isText_iff fun _ => if_iff (get_iff fun _ => on_iff fun _ _ => get_iff fun _ => on_iff fun _ _ => Iff.rfl) Iff.rfl
/-- One turn of the loop, with the text so far: its code when it is complete; else the next line comes behind it, as an empty one when it is blank. -/
def ReadTurn (b : T) (w : World) (s : S) (r : R (T ⊕ Option V)) : Prop := On (w.ask "codeop.compile_command" [.str b, st "<stdin>", st "single"] s) r fun code s =>
  (code ≠ .none → r = (.ok (.inr (some code)), s)) ∧ (¬code ≠ .none → Step (NextAt w s) r fun l s =>
    (l = none → r = (.ok (.inr none), s)) ∧ ∀ t, l = some t → r = (.ok (.inl (b ++ 10 :: if isspace t = true then [] else t)), s))
theorem readTurn_iff {b w s r} : ReadTurn b w s r ↔ r = readTurn b w s := by
  unfold readTurn compileC
  simp only [bind_run, ask_run, ite_run, pure_run]
  refine on_iff fun _ _ => if_iff Iff.rfl (step_iff (fun _ => next_iff) fun l s => ?_)
  cases l with
  | none => exact ⟨fun l => l.1 rfl, fun l => ⟨fun _ => l, fun _ q => by cases q⟩⟩
  | some t =>
    have e : (if isspace t = true then b ++ cs "\n" else b ++ (cs "\n" ++ t)) = b ++ 10 :: if isspace t = true then [] else t := by split <;> rfl
    simp only [pure_run, e]
    exact ⟨fun l => l.2 t rfl, fun l => ⟨fun q => (by cases q), fun _ q => by cases q; exact l⟩⟩
/-- A SyntaxError: in an async shim, one that says 'await' outside function gives (code, the text, True), with the code that there is by then; another one goes on. -/
def Refused (code : V) (b : T) (e : X) (w : World) (s : S) (y : R V) : Prop := Get s "self.async_shim_frame" "Pdb" y fun f =>
  ((f ≠ .none ∧ e.text = cs "'await' outside function") → y = (.ok (V.list [code, .str b, .bool true]), s)) ∧ (¬(f ≠ .none ∧ e.text = cs "'await' outside function") → y = (.error e, s))
theorem refused_iff {c b e w s y} : Refused c b e w s y ↔ y = refused c b e w s := by
  unfold refused; simp only [bind_run, ite_run, pure_run, raise_run]
  exact get_iff fun _ => if_iff Iff.rfl Iff.rfl
/-- What comes behind the loop: with code, lastcmd is the whole text, the with statement is left, and the answer is the code with this text; when leaving it raises a SyntaxError, this code is still there. Without a line it is left, and the answer is (None, None, False). -/
def ReadEnd (b : T) (r : R (Option V)) (w : World) (y : R V) : Prop :=
  (∀ code s, r = (.ok (some code), s) → ∀ q : R (Option V), Left "_enable_multiline_input" w (.ok (some code), s.put [(cs "self.lastcmd", .str b)]) q →
    Or q ["SyntaxError"] y (fun e s => Refused code b e w s y) fun _ s => y = (.ok (V.list [code, .str b, .bool false]), s)) ∧
  ((∀ code s, r ≠ (.ok (some code), s)) → ∀ q : R (Option V), Left "_enable_multiline_input" w r q →
    Or q ["SyntaxError"] y (fun e s => Refused .none b e w s y) fun _ s => y = (.ok (V.list [.none, .none, .bool false]), s))
theorem readEnd_iff {b r w y} : ReadEnd b r w y ↔ y = readEnd b r w := by
  have o : ∀ (c v : V) (r : R (Option V)), (∀ q : R (Option V), Left "_enable_multiline_input" w r q → Or q ["SyntaxError"] y (fun e s => Refused c b e w s y) fun _ s => y = (.ok v, s)) ↔
      y = Else (leaving "_enable_multiline_input" w r) ["SyntaxError"] (fun e s => refused c b e w s) fun _ s => (.ok v, s) := fun c v r =>
    ⟨fun l => (or_iff (fun _ _ => refused_iff) fun _ _ => Iff.rfl).1 (l _ (left_iff.2 rfl)), fun l q h => by rw [left_iff.1 h]; exact (or_iff (fun _ _ => refused_iff) fun _ _ => Iff.rfl).2 l⟩
  rcases r with ⟨e | _ | code, s⟩
  · exact ⟨fun l => (o _ _ _).1 (l.2 fun _ _ q => by cases q), fun l => ⟨fun _ _ q => (by cases q), fun _ => (o _ _ _).2 l⟩⟩
  · exact ⟨fun l => (o _ _ _).1 (l.2 fun _ _ q => by cases q), fun l => ⟨fun _ _ q => (by cases q), fun _ => (o _ _ _).2 l⟩⟩
  · exact ⟨fun l => (o _ _ _).1 (l.1 code s rfl), fun l => ⟨fun _ _ q => (by cases q; exact (o _ _ _).2 l), fun q => absurd rfl (q code s)⟩⟩
/-- `_read_code`: code of the line with a line end when this is complete; else, with the input for more lines, the loop from the line alone. A SyntaxError, whatever raises it, is looked at with the text and the code of that time. -/
def ReadAt (line : T) (w : World) (s : S) (y : R V) : Prop :=
  Or (w.ask "codeop.compile_command" [.str (line ++ cs "\n"), st "<stdin>", st "single"] s) ["SyntaxError"] y (fun e s => Refused .none line e w s y) fun code s =>
  (code ≠ .none → y = (.ok (V.list [code, .str line, .bool false]), s)) ∧ (¬code ≠ .none →
    Or (w.ask "enter _enable_multiline_input" [] s) ["SyntaxError"] y (fun e s => Refused .none line e w s y) fun _ s => ∃ b r, Turns ReadTurn w line s b r ∧ ReadEnd b r w y)
/-- p has a bound for the turns of its loop. -/
def ReadLaw (p : Nat → T → World → S → Option (R V)) : Prop := ∀ line w s, Fin (fun n => p n line w s) (ReadAt line w s)
theorem read_proven : ReadLaw readCode := fun line w s => fin_else (fun _ _ _ => refused_iff) fun _ _ => fin_if (fin_const fun _ => Iff.rfl) (fin_else (fun _ _ _ => refused_iff) fun _ _ => fin_loop (t := readTurn) (P := ReadTurn) (k := fun b r => readEnd b r w) (K := fun y b r => ReadEnd b r w y) (fun _ _ _ _ => readTurn_iff) fun _ _ _ => readEnd_iff)

/-! ### default -/
/-- f_locals or f_globals of the current frame; an AttributeError without one -/
def FrameAt {β : Type} (what : String) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := Get s "self.curframe" "Pdb" y fun f =>
  (f = .none → y = (.error (builtinX "AttributeError" [] (cs "'NoneType' object has no attribute '" ++ cs what ++ cs "'")), s)) ∧ (¬f = .none → On (w.ask what [f] s) y K)
theorem frame_iff {β : Type} {what w s} {y : R β} {K} {k : V → S → R β} (h : ∀ a s, K a s ↔ y = k a s) : FrameAt what w s y K ↔ y = Then (ofFrame what w s) k := by
  unfold ofFrame; simp only [bind_run, ite_run, raise_run, ask_run, then_then, then_ite, then_error]
  exact get_iff fun _ => if_iff Iff.rfl (on_iff h)
/-- The code runs with sys.stdin, sys.stdout and sys.displayhook of this object: an await in the async function, with the answer True; else in a closure, and by exec when this was not done. -/
def RunsAt (code buffer aw globals locals : V) (w : World) (s : S) (x : R V) : Prop := Get s "self.stdin" "Pdb" x fun i => Get (s.put [(cs "sys.stdin", i)]) "self.stdout" "Pdb" x fun o =>
  (aw.truth = true → On (w.ask "self._exec_await" [buffer, globals, locals] (s.put [(cs "sys.stdin", i), (cs "sys.stdout", o), (cs "sys.displayhook", .meth (cs "displayhook"))])) x fun _ s => x = (.ok (.bool true), s)) ∧
  (¬aw.truth = true → On (w.ask "self._exec_in_closure" [buffer, globals, locals] (s.put [(cs "sys.stdin", i), (cs "sys.stdout", o), (cs "sys.displayhook", .meth (cs "displayhook"))])) x fun v s =>
    (v.truth = false → On (w.ask "exec" [code, globals, locals] s) x fun _ s => x = (.ok .none, s)) ∧ (¬v.truth = false → x = (.ok .none, s)))
theorem runs_iff {c b a g l w s x} : RunsAt c b a g l w s x ↔ x = runIn c b a g l w s := by
  unfold runIn
  simp only [bind_run, set_run, then_ok, ite_run, ask_run, pure_run, put_put, List.singleton_append, List.cons_append, List.nil_append]
  exact get_iff fun _ => get_iff fun _ => if_iff (on_iff fun _ _ => Iff.rfl) (on_iff fun _ _ => if_iff (on_iff fun _ _ => Iff.rfl) Iff.rfl)
/-- The line is read; nothing more when there is no text; else it runs, and whatever happened, the three attributes of sys are what they were. -/
def LineAt (line : T) (globals locals : V) (w : World) (s : S) (x : R V) : Prop := On (w.ask "self._read_code" [.str line] s) x fun v s => IsTriple v s x fun code buffer aw =>
  (buffer = .none → x = (.ok .none, s)) ∧ (¬buffer = .none → ∀ r s1, RunsAt code buffer aw globals locals w s (r, s1) →
    x = (r, s1.put [(cs "sys.stdout", sysV s "sys.stdout"), (cs "sys.stdin", sysV s "sys.stdin"), (cs "sys.displayhook", sysV s "sys.displayhook")]))
theorem line_run_iff {t g l w s x} : LineAt t g l w s x ↔ x = runLine t g l w s := by
  unfold runLine; simp only [bind_run, ask_run, ite_run, pure_run]
  exact on_iff fun _ _ => isTriple_iff fun _ _ _ => if_iff Iff.rfl (fin_puts fun _ => runs_iff)
/-- `default`: a '!' at the start of the line is taken off, and then the blanks at both ends. f_locals and f_globals of the frame are asked for first; whatever the rest raises is told by _error_exc, and the answer is None then. -/
def DefaultAt (line : T) (w : World) (s : S) (y : R V) : Prop := ∀ t, (∀ r, line = 33 :: r → t = Bd.strip r) → (line.head? ≠ some 33 → t = line) →
  FrameAt "f_locals" w s y fun locals s => FrameAt "f_globals" w s y fun globals s => ∀ x, LineAt t globals locals w s x →
    Or x ["BaseException"] y (fun e s => On (w.ask "self._error_exc" [] s (handling e)) y fun _ s => y = (.ok .none, s)) fun v s => y = (.ok v, s)
theorem default_iff {line w s y} : DefaultAt line w s y ↔ y = pdbDefault line w s := by
  unfold pdbDefault
  generalize ht : (if line.take 1 = [33] then Bd.strip (line.drop 1) else line) = t0
  have h1 : ∀ r, line = 33 :: r → t0 = Bd.strip r := fun r e => by subst e; exact ht.symm
  have h2 : line.head? ≠ some 33 → t0 = line := fun h => by
    cases line with
    | nil => exact ht.symm
    | cons c r => rw [← ht, if_neg (by simpa using h)]
  have one : ∀ t, (∀ r, line = 33 :: r → t = Bd.strip r) → (line.head? ≠ some 33 → t = line) → t = t0 := fun t k1 k2 => by
    by_cases h : line.head? = some 33
    · cases line with
      | nil => cases h
      | cons c r => cases h; rw [k1 r rfl, h1 r rfl]
    · rw [k2 h, h2 h]
  simp only [bind_run, try_run, ask_run, pure_run]
  have k : (FrameAt "f_locals" w s y fun locals s => FrameAt "f_globals" w s y fun globals s => ∀ x, LineAt t0 globals locals w s x →
      Or x ["BaseException"] y (fun e s => On (w.ask "self._error_exc" [] s (handling e)) y fun _ s => y = (.ok .none, s)) fun v s => y = (.ok v, s)) ↔ _ :=
    frame_iff fun l s => frame_iff fun g s => ⟨fun h => (or_iff (fun _ _ => on_iff fun _ _ => Iff.rfl) fun _ _ => Iff.rfl).1 (h _ (line_run_iff.2 rfl)), fun h x hx => by rw [line_run_iff.1 hx]; exact (or_iff (fun _ _ => on_iff fun _ _ => Iff.rfl) fun _ _ => Iff.rfl).2 h⟩
  exact ⟨fun l => k.1 (l t0 h1 h2), fun l t k1 k2 => by rw [one t k1 k2]; exact k.2 l⟩

/-! ### debug and interact -/
/-- `_create_recursive_debugger`: a Pdb with the completekey, the stdin and the stdout of this one, and no more -/
def NewAt (w : World) (s : S) (y : R V) : Prop := Get s "self.completekey" "Pdb" y fun c => Get s "self.stdin" "Pdb" y fun i => Get s "self.stdout" "Pdb" y fun o => y = w.ask "Pdb" [c, i, o] s
theorem new_iff {w s y} : NewAt w s y ↔ y = newDebugger w s := by
  unfold newDebugger; simp only [bind_run, ask_run]
  exact get_iff fun _ => get_iff fun _ => get_iff fun _ => Iff.rfl
/-- `do_debug`, for any text: without one it is told that the argument is wrong. Else tracing stops; the new debugger gets the prompt of this one without blanks at its ends, in one more pair of brackets, and runs the text by call_tracing, where an Exception is told by _error_exc; then tracing starts again, and lastcmd is that of the new debugger. -/
def DebugAt (arg : T) (w : World) (s : S) (y : R V) : Prop := (arg = [] → On (w.ask "self._print_invalid_arg" [.str arg] s) y fun _ s => y = (.ok .none, s)) ∧ (¬arg = [] →
  On (w.ask "self.stop_trace" [] s) y fun _ s => FrameAt "f_globals" w s y fun globals s => FrameAt "f_locals" w s y fun locals s =>
  On (w.ask "self._create_recursive_debugger" [] s) y fun p s => Get s "self.prompt" "Pdb" y fun prompt => IsText prompt s y fun prompt =>
  On (w.ask "setattr" [p, st "prompt", .str (cs "(" ++ Bd.strip prompt ++ cs ") ")] s) y fun _ s => On (w.ask "self.message" [st "ENTERING RECURSIVE DEBUGGER"] s) y fun _ s =>
  Step (fun x => ∀ r : R V, On (w.ask "run" [p] s) r (fun f s => r = w.ask "sys.call_tracing" [f, V.list [.str arg, globals, locals]] s) → Or r ["Exception"] x (fun e s => x = w.ask "self._error_exc" [] s (handling e)) fun v s => x = (.ok v, s)) y fun _ s =>
  On (w.ask "self.message" [st "LEAVING RECURSIVE DEBUGGER"] s) y fun _ s => On (w.ask "self.start_trace" [] s) y fun _ s =>
  On (w.ask "lastcmd" [p] s) y fun c s => y = (.ok .none, s.put [(cs "self.lastcmd", c)]))
theorem debug_iff {arg w s y} : DebugAt arg w s y ↔ y = doDebug arg w s := by
  unfold doDebug; simp only [bind_run, ask_run, ite_run, pure_run, set_run, then_ok, try_run]
  refine if_iff (on_iff fun _ _ => Iff.rfl) (on_iff fun _ _ => frame_iff fun _ _ => frame_iff fun _ _ => on_iff fun _ _ => get_iff fun _ => isText_iff fun _ => on_iff fun _ _ => on_iff fun _ s => ?_)
  refine step_iff (fun x => ?_) fun _ _ => on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => Iff.rfl
  exact ⟨fun l => (or_iff (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl).1 (l _ ((on_iff fun _ _ => Iff.rfl).2 rfl)), fun l r hr => by rw [(on_iff fun _ _ => Iff.rfl).1 hr]; exact (or_iff (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl).2 l⟩
/-- `do_interact`, for any argument: the console gets the globals with the locals over them, and message; with pyrepl_input it is run by run_multiline_interactive_console between the two messages, where a SystemExit only ends it; without, by its interact, which gets both, within _enable_rlcompleter for the names. -/
def InteractAt (w : World) (s : S) (y : R V) : Prop := FrameAt "f_globals" w s y fun g s => IsNames g s y fun g => FrameAt "f_locals" w s y fun l s => IsNames l s y fun l =>
  On (w.ask "_PdbInteractiveConsole" [dictV (merged g l)] s [(cs "message", .meth (cs "message"))]) y fun c s => Get s "self.pyrepl_input" "Pdb" y fun i =>
  (i ≠ .none → On (w.ask "import _pyrepl.simple_interact" [] s) y fun _ s => On (w.ask "self.message" [st "*pdb interact start*"] s) y fun _ s =>
    Step (fun x : R V => Or (w.ask "run_multiline_interactive_console" [c] s) ["SystemExit"] x (fun _ s => x = (.ok .none, s)) fun v s => x = (.ok v, s)) y fun _ s =>
    On (w.ask "self.message" [st "*exit from pdb interact command*"] s) y fun _ s => y = (.ok .none, s)) ∧
  (¬i ≠ .none → Step (Within "_enable_rlcompleter" [dictV (merged g l)] (fun s r => r = w.ask "interact" [c] s [(cs "banner", st "*pdb interact start*"), (cs "exitmsg", st "*exit from pdb interact command*")]) w s) y fun _ s => y = (.ok .none, s))
theorem interact_iff {a w s y} : InteractAt w s y ↔ y = doInteract a w s := by
  unfold doInteract; simp only [bind_run, ask_run, ite_run, pure_run, try_run]
  refine frame_iff fun _ _ => isNames_iff fun _ => frame_iff fun _ _ => isNames_iff fun _ => on_iff fun _ _ => get_iff fun _ => if_iff ?_ ?_
  · exact on_iff fun _ _ => on_iff fun _ _ => step_iff (fun _ => or_iff (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl) fun _ _ => on_iff fun _ _ => Iff.rfl
  · exact step_iff (fun _ => within_iff fun _ _ => Iff.rfl) fun _ _ => Iff.rfl

/-! ### set_trace_async -/
def AwaitedAt (w : World) (s : S) (r : R (Unit ⊕ Unit)) : Prop := Get s "self.async_awaitable" "Pdb" r fun a => On (w.ask "await" [a] s) r fun _ s => r = (.ok (.inl ()), s)
/-- With breaks, set_continue is called within set_enterframe, and tracing starts, before what the await command gave is waited for. -/
def AwakeAt (frame : V) (w : World) (s : S) (r : R (Unit ⊕ Unit)) : Prop := Get s "self.breaks" "Pdb" r fun b =>
  (b.truth = true → Step (Within "set_enterframe" [frame] (fun s r => r = w.ask "self.set_continue" [] s) w s) r fun _ s => On (w.ask "self.start_trace" [] s) r fun _ s => AwaitedAt w s r) ∧ (¬b.truth = true → AwaitedAt w s r)
theorem awaited_iff {w s r} : AwaitedAt w s r ↔ r = awaited w s := by unfold awaited; simp only [bind_run, ask_run]; exact get_iff fun _ => on_iff fun _ _ => Iff.rfl
theorem awake_iff {f w s r} : AwakeAt f w s r ↔ r = awake f w s := by
  unfold awake; simp only [bind_run, ask_run, ite_run]
  exact get_iff fun _ => if_iff (step_iff (fun _ => within_iff fun _ _ => Iff.rfl) fun _ _ => on_iff fun _ _ => awaited_iff) awaited_iff
/-- One turn: trace_dispatch gets the frame, 'opcode' and None. When this left nothing to wait for, the loop is over; else it is waited for, an Exception is told by _error_exc, and there is another turn. -/
def AsyncTurn (frame : V) (_ : Unit) (w : World) (s : S) (r : R (Unit ⊕ Unit)) : Prop := On (w.ask "self.trace_dispatch" [frame, st "opcode", .none] (s.put [(cs "self.async_awaitable", .none)])) r fun _ s =>
  Get s "self.async_awaitable" "Pdb" r fun a => (a ≠ .none → ∀ x, AwakeAt frame w s x → Or x ["Exception"] r (fun e s => On (w.ask "self._error_exc" [] s (handling e)) r fun _ s => r = (.ok (.inl ()), s)) fun v s => r = (.ok v, s)) ∧
    (¬a ≠ .none → r = (.ok (.inr ()), s))
theorem asyncTurn_iff {f u w s r} : AsyncTurn f u w s r ↔ r = asyncTurn f u w s := by
  unfold asyncTurn; simp only [bind_run, ask_run, ite_run, set_run, then_ok, pure_run, try_run]
  refine on_iff fun _ s => get_iff fun _ => if_iff ?_ Iff.rfl
  exact ⟨fun l => (or_iff (fun _ _ => on_iff fun _ _ => Iff.rfl) fun _ _ => Iff.rfl).1 (l _ (awake_iff.2 rfl)), fun l x hx => by rw [awake_iff.1 hx]; exact (or_iff (fun _ _ => on_iff fun _ _ => Iff.rfl) fun _ _ => Iff.rfl).2 l⟩
/-- Behind the loop async_shim_frame is None, and tracing starts, unless returnframe is None, stoplineno is -1 and there are no breaks. -/
def AsyncEnd (w : World) (s : S) (y : R V) : Prop := ∀ s1, s1 = s.put [(cs "self.async_shim_frame", .none)] → Get s1 "self.returnframe" "Pdb" y fun r =>
  (r ≠ .none → On (w.ask "self.start_trace" [] s1) y fun _ s => y = (.ok .none, s)) ∧ (¬r ≠ .none → Get s1 "self.stoplineno" "Pdb" y fun l =>
    (l ≠ .int (-1) → On (w.ask "self.start_trace" [] s1) y fun _ s => y = (.ok .none, s)) ∧ (¬l ≠ .int (-1) → Get s1 "self.breaks" "Pdb" y fun b =>
      (b.truth = false → y = (.ok .none, s1)) ∧ (¬b.truth = false → On (w.ask "self.start_trace" [] s1) y fun _ s => y = (.ok .none, s))))
theorem asyncEnd_iff {w s y} : AsyncEnd w s y ↔ y = asyncEnd w s := by
  have e : asyncEnd w s = Then (getA (cs "self.returnframe") "Pdb" w (s.put [(cs "self.async_shim_frame", .none)])) fun r s =>
      if r ≠ .none then Then (w.ask "self.start_trace" [] s) fun _ s => (.ok .none, s) else Then (getA (cs "self.stoplineno") "Pdb" w s) fun l s =>
      if l ≠ .int (-1) then Then (w.ask "self.start_trace" [] s) fun _ s => (.ok .none, s) else Then (getA (cs "self.breaks") "Pdb" w s) fun b s =>
      if b.truth = false then (.ok .none, s) else Then (w.ask "self.start_trace" [] s) fun _ s => (.ok .none, s) := by
    unfold asyncEnd goesOn
    simp only [bind_run, set_run, then_ok, ite_run, pure_run, then_then, then_ite, ask_run, Bool.false_eq_true, if_false]
    congr 1; funext r s; split
    · rfl
    · congr 1; funext l s; split
      · rfl
      · congr 1; funext b s; cases b.truth <;> rfl
  rw [e]
  have o : ∀ s1 : S, On (w.ask "self.start_trace" [] s1) y (fun _ s => y = (.ok .none, s)) ↔ y = Then (w.ask "self.start_trace" [] s1) fun _ s => (.ok .none, s) := fun _ => on_iff fun _ _ => Iff.rfl
  constructor
  · intro l; exact (get_iff fun _ => if_iff (o _) (get_iff fun _ => if_iff (o _) (get_iff fun _ => if_iff Iff.rfl (o _)))).1 (l _ rfl)
  · intro l s1 h; subst h; exact (get_iff fun _ => if_iff (o _) (get_iff fun _ => if_iff (o _) (get_iff fun _ => if_iff Iff.rfl (o _)))).2 l
def CallerAt (frame : V) (w : World) (s : S) (f : R V) : Prop := (frame = .none → On (w.ask "sys._getframe" [] s) f fun g s => f = w.ask "f_back" [g] s) ∧ (¬frame = .none → f = (.ok frame, s))
theorem caller_iff {frame w s f} : CallerAt frame w s f ↔ f = callerOf frame w s := by
  unfold callerOf; simp only [ite_run, bind_run, ask_run]
  exact if_iff (on_iff fun _ _ => Iff.rfl) Iff.rfl
/-- `set_trace_async`: nothing while there is an awaitable. Else set_trace gets the frame, or that of the caller for None, and the commands; stopframe is the frame, tracing stops, and async_shim_frame is the frame of this function; then the loop, and what stands behind it. -/
def AsyncAt (frame commands : V) (w : World) (s : S) (y : R V) : Prop := Get s "self.async_awaitable" "Pdb" y fun a => (a ≠ .none → y = (.ok .none, s)) ∧ (¬a ≠ .none →
  Step (CallerAt frame w s) y fun f s => On (w.ask "self.set_trace" [f] s [(cs "commands", commands)]) y fun _ s => On (w.ask "self.stop_trace" [] (s.put [(cs "self.stopframe", f)])) y fun _ s => On (w.ask "sys._getframe" [] s) y fun g s =>
  ∃ u r, Turns (AsyncTurn f) w () (s.put [(cs "self.async_shim_frame", g), (cs "self.async_awaitable", .none)]) u r ∧ On r y fun _ s => AsyncEnd w s y)
def AsyncLaw (p : Nat → V → V → World → S → Option (R V)) : Prop := ∀ frame commands w s, Fin (fun n => p n frame commands w s) (AsyncAt frame commands w s)
theorem thenO_get {β : Type} {f : Nat → V → S → Option (R β)} {n c} {w : World} {s : S} {K : R β → V → Prop} (h : ∀ v, Fin (fun n => f n v s) (fun y => K y v)) : Fin (fun m => ThenO (getA (cs n) c w s) (f m)) (fun y => Get s n c y (K y)) := by
  unfold getA Get
  cases s.attrs (cs n) with
  | none => exact fin_const fun y => ⟨fun l => l.1 rfl, fun l => ⟨fun _ => l, fun _ q => by cases q⟩⟩
  | some v => exact ⟨fun y l => (h v).1 y (l.2 v rfl), fun n y e => ⟨fun q => (by cases q), fun _ q => by cases q; exact (h v).2 n y e⟩⟩
theorem thenO_then {α β γ : Type} (r : R α) (k : α → S → R β) (l : β → S → Option (R γ)) : ThenO (Then r k) l = ThenO r fun a s => ThenO (k a s) l := by rcases r with ⟨_ | _, _⟩ <;> rfl
theorem async_proven : AsyncLaw (fun n frame commands => setTraceAsync n frame commands) := fun frame commands w s => by
  show Fin (fun n => setTraceAsync n frame commands w s) _
  unfold setTraceAsync asyncStart
  simp only [bind_run, ask_run, set_run, puts_run, pure_run, then_ok, thenO_then]
  refine thenO_get fun a => fin_if (fin_const fun _ => Iff.rfl) ?_
  refine fin_step (fun _ => caller_iff) fun f s => fin_then fun _ s => fin_then fun _ s => fin_then fun g s => ?_
  exact fin_loop (k := fun _ r => Then r fun _ s => asyncEnd w s) (fun _ _ _ _ => asyncTurn_iff) fun _ _ _ => on_iff fun _ _ => asyncEnd_iff
/-- With each argument given or left out: None is the default of both. -/
def AsyncArgs (p : Nat → Option V → Option V → World → S → Option (R V)) : Prop := ∀ frame commands f c, Arg frame .none f → Arg commands .none c → ∀ w s, Fin (fun n => p n frame commands w s) (AsyncAt f c w s)
theorem asyncArgs_proven : AsyncArgs setTraceAsyncA := fun _ _ _ _ h1 h2 w s => by rw [arg_iff.1 h1, arg_iff.1 h2]; exact async_proven _ _ w s
end PyLean.TextLibs.Pdb.Out

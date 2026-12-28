import PyLean.TextLibs.Pdb.LoopLaw

/-! The laws of the input with _pyrepl, of the console of interact, and of `Pdb.__init__` -/

namespace PyLean.TextLibs.Pdb.Out

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- A step with the results that P allows (there is one each time) -/
def Step {α β : Type} (P : R α → Prop) (y : R β) (K : α → S → Prop) : Prop := ∀ r, P r → On r y K
theorem step_iff {α β : Type} {P : R α → Prop} {y : R β} {K} {r : R α} {k : α → S → R β} (h1 : ∀ x, P x ↔ x = r) (h : ∀ a s, K a s ↔ y = k a s) : Step P y K ↔ y = Then r k :=
  ⟨fun l => (on_iff h).1 (l r ((h1 r).2 rfl)), fun l x hx => by rw [(h1 x).1 hx]; exact (on_iff h).2 l⟩
theorem else_then {α β γ : Type} (r : R α) (f : α → S → R β) (c) (g : X → S → R γ) (k : β → S → R γ) : Else (Then r f) c g k = Else r c g fun a s => Else (f a s) c g k := by rcases r with ⟨_ | _, _⟩ <;> rfl
theorem else_ok {α γ : Type} (a : α) (s c) (g : X → S → R γ) (k : α → S → R γ) : Else (.ok a, s) c g k = k a s := rfl
theorem puts_run (l) (w : World) (s) : puts l w s = (.ok (), s.put l) := rfl

/-! ### _pyrepl -/
/-- `_pyrepl_available`: False when PYTHON_BASIC_REPL is set to a text that is not empty, and when there is no module _pyrepl.main; else CAN_USE_PYREPL of it. -/
def Available (w : World) (s : S) (y : R V) : Prop := On (w.ask "os.getenv" [st "PYTHON_BASIC_REPL"] s) y fun v s =>
  (v.truth = true → y = (.ok (.bool false), s)) ∧ (¬v.truth = true → Or (w.ask "import _pyrepl.main CAN_USE_PYREPL" [] s) ["ModuleNotFoundError"] y (fun _ s => y = (.ok (.bool false), s)) fun v s => y = (.ok v, s))
theorem available_iff {w s y} : Available w s y ↔ y = pyreplAvailable w s := by
  unfold pyreplAvailable; rw [bind_run]
  refine on_iff fun v s => ?_
  rw [ite_run]
  refine if_iff Iff.rfl ?_
  rw [try_run]
  exact or_iff (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
/-- `PdbPyReplInput.__init__`: _pyrepl.readline has to be there; pdb_instance, prompt and a new console are kept; a ValueError when stdin is no terminal; the wrapper gets the two numbers of the files and the delimiters, and its reader the method gen_colors. -/
def ReplMade (pdb stdin stdout prompt : V) (w : World) (s : S) (y : R V) : Prop :=
  On (w.ask "import _pyrepl.readline" [] s) y fun _ s =>
  On (w.ask "_PdbInteractiveConsole" [] (s.put [(cs "self.pdb_instance", pdb), (cs "self.prompt", prompt)])) y fun c s =>
  On (w.ask "fileno" [stdin] (s.put [(cs "self.console", c)])) y fun n s =>
  On (w.ask "os.isatty" [n] s) y fun v s =>
    (v.truth = false → y = (.error (builtinX "ValueError" [] (cs "stdin is not a TTY")), s)) ∧ (¬v.truth = false →
      On (w.ask "fileno" [stdin] s) y fun i s =>
      On (w.ask "fileno" [stdout] s) y fun o s =>
      On (w.ask "ReadlineConfig" [] s [(cs "completer_delims", .str delimSet)]) y fun c s =>
      On (w.ask "_ReadlineWrapper" [] s [(cs "f_in", i), (cs "f_out", o), (cs "config", c)]) y fun r s =>
      On (w.ask "get_reader" [r] (s.put [(cs "self.readline_wrapper", r)])) y fun d s =>
      On (w.ask "setattr" [d, st "gen_colors", .meth (cs "gen_colors")] s) y fun _ s => y = (.ok .none, s))
theorem get_put (w : World) (s : S) (n v c) : getA n c w (s.put [(n, v)]) = (.ok v, s.put [(n, v)]) := by unfold getA; simp [S.put]
theorem replMade_iff {a b c d w s y} : ReplMade a b c d w s y ↔ y = replInit a b c d w s := by
  unfold replInit
  simp only [bind_run, set_run, then_ok, ask_run, put_put, List.singleton_append, List.cons_append, List.nil_append, ite_run, raise_run, pure_run, get_put]
  refine on_iff fun _ s => on_iff fun _ s => on_iff fun _ s => on_iff fun v s => if_iff Iff.rfl ?_
  exact on_iff fun _ s => on_iff fun _ s => on_iff fun _ s => on_iff fun _ s => on_iff fun _ s => on_iff fun _ s => Iff.rfl
/-- more_lines in readline: EOFError for Ctrl-Z alone; no more lines for a line without a command word and for one whose word is a command of pdb, that is, do_ and the word is an attribute that is not None; else what more_lines of the console says. -/
def More (t : T) (w : World) (s : S) (y : R V) : Prop :=
  (Bd.strip t = [26] → y = (.error (builtinX "EOFError" []), s)) ∧ (¬Bd.strip t = [26] → On (w.ask "parseline" [.str t] s) y fun v s => IsTriple v s y fun cmd _ line =>
    ((line.truth = false ∨ cmd.truth = false) → y = (.ok (.bool false), s)) ∧ (¬(line.truth = false ∨ cmd.truth = false) → IsText cmd s y fun c =>
      ((s.attrs (cs "pdb.do_" ++ c)).getD .none ≠ .none → y = (.ok (.bool false), s)) ∧ (¬(s.attrs (cs "pdb.do_" ++ c)).getD .none ≠ .none → y = w.ask "console.more_lines" [.str t] s)))
theorem more_iff {t w s y} : More t w s y ↔ y = moreLines t w s := by
  unfold moreLines
  simp only [bind_run, ite_run, raise_run, pure_run, ask_run, then_ite, then_then]
  refine if_iff Iff.rfl (on_iff fun v s => isTriple_iff fun a b c => ?_)
  refine if_iff Iff.rfl (isText_iff fun c => ?_)
  exact if_iff Iff.rfl Iff.rfl
/-- The line that multiline_input gives, with a line end, after the completer of this object was set; the prompt of further lines is '... ', as wide as the prompt is, if that is wider -/
def Line (w : World) (s : S) (x : R V) : Prop := Get s "self.readline_wrapper" "PdbPyReplInput" x fun r => On (w.ask "set_completer" [r, .meth (cs "complete")] s) x fun _ s =>
    Get s "self.readline_wrapper" "PdbPyReplInput" x fun r => Get s "self.prompt" "PdbPyReplInput" x fun p => IsText p s x fun p =>
    On (w.ask "multiline_input" [r, .meth (cs "more_lines"), .str p, .str (cs "... " ++ List.replicate (p.length - 4) 32)] s) x fun t s => IsText t s x fun t => x = (.ok (.str (t ++ [10])), s)
/-- The same with 'EOF' for an EOFError -/
def Typed (w : World) (s : S) (z : R V) : Prop := ∀ x : R V, Line w s x → Or x ["EOFError"] z (fun _ s => z = (.ok (st "EOF"), s)) fun v s => z = (.ok v, s)
/-- `readline`: the completer that was there is asked for first; when that raises, the finally clause has nothing to give back, and the exception is an UnboundLocalError. Else, whatever happened, it is set again, and what this raises is what comes out. -/
def ReadlineLaw (p : M V) : Prop := ∀ w s,
  (s.attrs (cs "self.readline_wrapper") = none → p w s = (.error unbound, s)) ∧
  ∀ r, s.attrs (cs "self.readline_wrapper") = some r →
    (∀ e s1, w.ask "get_completer" [r] s = (.error e, s1) → p w s = (.error unbound, s1)) ∧
    ∀ old s1, w.ask "get_completer" [r] s = (.ok old, s1) → ∀ z s2, Typed w s1 (z, s2) →
      Get s2 "self.readline_wrapper" "PdbPyReplInput" (p w s) fun r => On (w.ask "set_completer" [r, old] s2) (p w s) fun _ s3 => p w s = (z, s3)
def lineM : M V := do
  let _ ← call "set_completer" [← getA (cs "self.readline_wrapper") "PdbPyReplInput", .meth (cs "complete")]
  let wr ← getA (cs "self.readline_wrapper") "PdbPyReplInput"
  let p ← text (← getA (cs "self.prompt") "PdbPyReplInput")
  let t ← text (← call "multiline_input" [wr, .meth (cs "more_lines"), .str p, .str (cs "... " ++ List.replicate (p.length - 4) 32)])
  return .str (t ++ [10])
theorem line_iff {w s x} : Line w s x ↔ x = lineM w s := by
  unfold lineM
  simp only [bind_run, ask_run, pure_run, then_then]
  refine get_iff fun r => on_iff fun _ s => ?_
  refine get_iff fun r => ?_
  refine get_iff fun p => ?_
  refine isText_iff fun p => on_iff fun t s => ?_
  exact isText_iff fun t => Iff.rfl
def typed : M V := tryX lineM ["EOFError"] fun _ => return st "EOF"
theorem typed_iff {w s z} : Typed w s z ↔ z = typed w s := by
  unfold typed; rw [try_run]
  exact ⟨fun l => (or_iff (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl).1 (l _ (line_iff.2 rfl)), fun l x hx => by rw [line_iff.1 hx]; exact (or_iff (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl).2 l⟩
theorem readline_eq (w s) : replReadline w s = match s.attrs (cs "self.readline_wrapper") with
    | none => (.error unbound, s)
    | some r => match w.ask "get_completer" [r] s with
      | (.error _, s) => (.error unbound, s)
      | (.ok old, s1) => Then (getA (cs "self.readline_wrapper") "PdbPyReplInput" w (typed w s1).2) fun r s2 => Then (w.ask "set_completer" [r, old] s2) fun _ s3 => ((typed w s1).1, s3) := by
  unfold replReadline
  simp only [bind_run, getA]
  cases s.attrs (cs "self.readline_wrapper") with
  | none => rfl
  | some r =>
    simp only [then_ok, ask_run]
    rcases w.ask "get_completer" [r] s with ⟨_ | old, s1⟩
    · rfl
    · simp only
      show finally_ typed _ w s1 = _
      unfold finally_
      rcases typed w s1 with ⟨z, s2⟩
      simp only [bind_run, getA, pure_run, ask_run, then_then, then_ok]
theorem back_iff {w : World} {s2 : S} {old : V} {z : Except X V} {y : R V} : (Get s2 "self.readline_wrapper" "PdbPyReplInput" y fun r => On (w.ask "set_completer" [r, old] s2) y fun _ s => y = (z, s)) ↔
    y = Then (getA (cs "self.readline_wrapper") "PdbPyReplInput" w s2) fun r s2 => Then (w.ask "set_completer" [r, old] s2) fun _ s3 => (z, s3) := by
  refine get_iff fun r => ?_
  exact on_iff fun _ _ => Iff.rfl
theorem readline_proven : ReadlineLaw replReadline := fun w s => by
  refine ⟨fun h => by rw [readline_eq, h], fun r h => ⟨fun e s1 h1 => by rw [readline_eq, h]; simp only [h1], fun old s1 h1 z s2 h2 => ?_⟩⟩
  have h2 := typed_iff.1 h2
  refine back_iff.2 ?_
  rw [readline_eq, h]; simp only [h1, ← h2]
theorem readline_only {p} (L : ReadlineLaw p) : p = replReadline := by
  funext w s
  have l := L w s; have m := readline_proven w s
  cases h : s.attrs (cs "self.readline_wrapper") with
  | none => rw [l.1 h, m.1 h]
  | some r =>
    have l := l.2 r h; have m := m.2 r h
    rcases h1 : w.ask "get_completer" [r] s with ⟨e | old, s1⟩
    · rw [l.1 e s1 h1, m.1 e s1 h1]
    · have a := back_iff.1 (l.2 old s1 h1 _ _ (typed_iff.2 rfl))
      have b := back_iff.1 (m.2 old s1 h1 _ _ (typed_iff.2 rfl))
      rw [a, b]

/-- `l[i]`: numbers from 0 count from the front, those below from the end -/
def Item (l : List V) (i : Int) (v : Option V) : Prop :=
  (∀ n : Nat, i = n → v = l[n]?) ∧ (∀ n : Nat, i = -(n + 1 : Nat) → (n < l.length → v = l[l.length - (n + 1)]?) ∧ (l.length ≤ n → v = none))
theorem item_iff {l i v} : Item l i v ↔ v = item l i := by
  unfold Item item
  rcases Int.lt_or_le i 0 with h | h
  · obtain ⟨n, hn⟩ : ∃ n : Nat, i = -(n + 1 : Nat) := ⟨(-i - 1).toNat, by omega⟩
    subst hn
    rw [if_pos h]
    by_cases k : n < l.length
    · rw [if_pos (by omega), show (-((n + 1 : Nat) : Int) + l.length).toNat = l.length - (n + 1) by omega]
      exact ⟨fun q => (q.2 n rfl).1 k, fun q => ⟨fun m hm => by omega, fun m hm => (by have e : m = n := (by omega); subst e; exact ⟨fun _ => q, fun k' => absurd k (by omega)⟩)⟩⟩
    · rw [if_neg (by omega)]
      exact ⟨fun q => (q.2 n rfl).2 (by omega), fun q => ⟨fun m hm => by omega, fun m hm => (by have e : m = n := (by omega); subst e; exact ⟨fun k' => absurd k' k, fun _ => q⟩)⟩⟩
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [if_neg (by omega)]
    exact ⟨fun q => q.1 n rfl, fun q => ⟨fun m hm => (by have e : n = m := (by omega); subst e; exact q), fun m hm => by omega⟩⟩
/-- Which method completes: at the start of the line completenames; else complete_ and the command word, when there is a word and pdb has the attribute, and completedefault when not -/
def Completer (line : T) (begidx : Int) (w : World) (s : S) (y : R T) : Prop :=
  (begidx > 0 → On (w.ask "parseline" [.str line] s) y fun v s => IsTriple v s y fun cmd _ _ =>
    (cmd.truth = false → y = (.ok (cs "completedefault"), s)) ∧ (¬cmd.truth = false → IsText cmd s y fun c =>
      (s.attrs (cs "pdb." ++ (cs "complete_" ++ c)) = none → y = (.ok (cs "completedefault"), s)) ∧ (¬s.attrs (cs "pdb." ++ (cs "complete_" ++ c)) = none → y = (.ok (cs "complete_" ++ c), s)))) ∧
  (¬begidx > 0 → y = (.ok (cs "completenames"), s))
theorem completer_iff {l b w s y} : Completer l b w s y ↔ y = completerFor l b w s := by
  unfold completerFor
  rw [ite_run]
  refine if_iff ?_ Iff.rfl
  simp only [bind_run, ite_run, raise_run, pure_run, ask_run, then_ite, then_then, attr_run, then_ok]
  refine on_iff fun v s => isTriple_iff fun a b c => if_iff Iff.rfl (isText_iff fun c => ?_)
  exact if_iff Iff.rfl Iff.rfl
/-- The answer from the matches: the item, None when there is none, and a TypeError when they are None -/
def Picked (state : Int) (s : S) (y : R V) : Prop := Get s "self.completion_matches" "PdbPyReplInput" y fun v =>
  (v = .none → y = (.error notSub, s)) ∧ (¬v = .none → (∀ l, v = V.list l → ∀ r, Item l state r → y = (.ok (r.getD .none), s)) ∧ ((∀ l, v ≠ V.list l) → y = (.error badShape, s)))
theorem members_list : ∀ l, (V.list l).members = some l
  | [] => rfl
  | v :: l => by show ((V.list l).members).map _ = _; rw [members_list l]; rfl
theorem members_some : ∀ {v l}, V.members v = some l → v = V.list l
  | .nil, l, h => by cases h; rfl
  | .cons a t, l, h => by
    unfold V.members at h
    cases ht : t.members with
    | none => rw [ht] at h; cases h
    | some m => rw [ht] at h; cases h; rw [members_some ht]; rfl
  | .none, _, h | .bool _, _, h | .int _, _, h | .str _, _, h | .obj _, _, h | .meth _, _, h | .dict _, _, h => by cases h
def picked (state : Int) : M V := do
  let v ← getA (cs "self.completion_matches") "PdbPyReplInput"
  if v = .none then raise notSub else match v.members with
    | some l => return (item l state).getD .none
    | none => raise badShape
theorem picked_iff {i w s y} : Picked i s y ↔ y = picked i w s := by
  unfold picked; rw [bind_run]
  refine get_iff fun v => ?_
  rw [ite_run]
  refine if_iff Iff.rfl ?_
  cases h : v.members with
  | none => exact ⟨fun l => l.2 fun a q => (by rw [q, members_list] at h; cases h), fun l => ⟨fun a q => (by rw [q, members_list] at h; cases h), fun _ => l⟩⟩
  | some m =>
    have e := members_some h
    exact ⟨fun l => l.1 m e _ (item_iff.2 rfl), fun l => ⟨fun a q r hr => (by rw [q, members_list] at h; cases h; rw [item_iff.1 hr]; exact l), fun q => absurd e (q m)⟩⟩
/-- `complete`: for the state 0 the matches are made: the method gets the text, the line without the blanks it begins with, and the two places less the number of these blanks. Then, for any state, the one of that number. -/
def CompleteAt (t : V) (state : Int) (w : World) (s : S) (y : R V) : Prop :=
  (state = 0 → Get s "self.readline_wrapper" "PdbPyReplInput" y fun r => On (w.ask "get_line_buffer" [r] s) y fun o s => IsText o s y fun o =>
    let k : Int := o.length - (lstrip o).length
    Get s "self.readline_wrapper" "PdbPyReplInput" y fun r => On (w.ask "get_begidx" [r] s) y fun b s => IsNumber b s y fun b =>
    Get s "self.readline_wrapper" "PdbPyReplInput" y fun r => On (w.ask "get_endidx" [r] s) y fun e s => IsNumber e s y fun e =>
    Step (Completer (lstrip o) (b - k) w s) y fun f s => On (w.call ⟨f, [t, .str (lstrip o), .int (b - k), .int (e - k)], []⟩ s) y fun m s => Picked state (s.put [(cs "self.completion_matches", m)]) y) ∧
  (¬state = 0 → Picked state s y)
theorem complete_iff {t i w s y} : CompleteAt t i w s y ↔ y = replComplete t i w s := by
  have pk : (do match ← getA (cs "self.completion_matches") "PdbPyReplInput" with
      | .none => raise notSub
      | v => match v.members with
        | some l => return (item l i).getD .none
        | none => raise badShape : M V) = picked i := by
    funext w s; unfold picked; simp only [bind_run]; congr 1; funext v s; cases v <;> rfl
  have e : replComplete t i = if i = 0 then (do
      let orig ← text (← call "get_line_buffer" [← getA (cs "self.readline_wrapper") "PdbPyReplInput"])
      let b ← number (← call "get_begidx" [← getA (cs "self.readline_wrapper") "PdbPyReplInput"])
      let e ← number (← call "get_endidx" [← getA (cs "self.readline_wrapper") "PdbPyReplInput"])
      let f ← completerFor (lstrip orig) (b - (orig.length - (lstrip orig).length : Int))
      let m ← callT f [t, .str (lstrip orig), .int (b - (orig.length - (lstrip orig).length : Int)), .int (e - (orig.length - (lstrip orig).length : Int))]
      set "self.completion_matches" m
      picked i) else picked i := by
    rw [← pk]; unfold replComplete; split <;> rfl
  rw [e, ite_run]
  refine if_iff ?_ picked_iff
  simp only [bind_run, ask_run, then_then, set_run, callT_run, then_ok]
  refine get_iff fun r => on_iff fun o s => isText_iff fun o => ?_
  refine get_iff fun r => on_iff fun b s => isNumber_iff fun b => ?_
  refine get_iff fun r => on_iff fun e s => isNumber_iff fun e => ?_
  exact step_iff (fun _ => completer_iff) fun f s => on_iff fun m s => picked_iff
end PyLean.TextLibs.Pdb.Out

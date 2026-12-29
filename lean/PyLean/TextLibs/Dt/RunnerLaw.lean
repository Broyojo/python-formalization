import PyLean.TextLibs.Dt.Runner

/-! The laws of DocTestRunner -/

namespace PyLean.TextLibs.Pdb.Out.Dt

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- self.n of the runner -/
def Mine {β : Type} (s : S) (n : String) (y : R β) (K : V → Prop) : Prop := Get s n "DocTestRunner" y K
/-- One of two values -/
theorem pick_iff {α : Type} {c : Prop} [Decidable c] {a b : α} {P : α → Prop} : (∃ f, (c → f = a) ∧ (¬c → f = b) ∧ P f) ↔ P (if c then a else b) := by by_cases h : c <;> simp [h]
theorem puts_run (l) (w : World) (s) : puts l w s = (.ok (), s.put l) := rfl
theorem mine_iff {β : Type} {s : S} {n} {y : R β} {K} {k : V → S → R β} {w} (h : ∀ v, K v ↔ y = k v s) : Mine s n y K ↔ y = Then (rn n w s) k := get_iff h
/-- An int that is not below 0 -/
def IsNat {β : Type} (v : V) (s : S) (y : R β) (K : Nat → Prop) : Prop := (∀ n : Nat, v = .int n → K n) ∧ ((∀ n : Nat, v ≠ .int n) → y = (.error badShape, s))
theorem isNat_iff {β : Type} {v} {s : S} {y : R β} {K} {k : Nat → S → R β} {w} (h : ∀ n, K n ↔ y = k n s) : IsNat v s y K ↔ y = Then (natM v w s) k := by
  have no : (∀ n : Nat, v ≠ .int n) → natM v w s = (.error badShape, s) → (IsNat v s y K ↔ y = Then (natM v w s) k) := fun h1 h2 => by
    rw [h2]; exact ⟨fun l => l.2 h1, fun l => ⟨fun n q => absurd q (h1 n), fun _ => l⟩⟩
  match v with
  | .int (.ofNat n) => exact ⟨fun l => (h n).1 (l.1 n rfl), fun l => ⟨fun m q => (by cases q; exact (h n).2 l), fun q => absurd rfl (q n)⟩⟩
  | .int (.negSucc n) => exact no (fun m q => by cases q) rfl
  | .none | .bool _ | .str _ | .obj _ | .meth _ | .nil | .cons _ _ | .dict _ => exact no (fun m q => by cases q) rfl
/-- f is called with args. -/
def ap (w : World) (f : V) (args : List V) (s : S) : R V := w.ask "call" (f :: args) s
/-- out is called with a text; the answer is None. -/
def SayAt (out : V) (t : T) (w : World) (s : S) (y : R V) : Prop := On (ap w out [.str t] s) y fun _ s => y = (.ok .none, s)
theorem say_iff {out t w s y} : SayAt out t w s y ↔ y = sayOut out t w s := on_iff fun _ _ => Iff.rfl
def IndentAt (v : V) (w : World) (s : S) (y : R V) (K : T → S → Prop) : Prop := On (w.ask "_indent" [v] s) y fun r s => IsText r s y fun t => K t s
theorem indentAt_iff {v w s y K} {k : T → S → R V} (h : ∀ t s, K t s ↔ y = k t s) : IndentAt v w s y K ↔ y = Then (indentV v w s) k := by
  unfold indentV; rw [bind_run, ask_run, then_then]; exact on_iff fun _ _ => isText_iff fun _ => h _ _

/-! ### __init__ and the reports -/
def RunnerInitAt (checker verbose flags : V) (w : World) (s : S) (y : R V) : Prop :=
  let Rest := fun (c : V) (s : S) =>
    let More := fun (v : V) => On (w.ask "_SpoofOut" [] ((s.put [(cs "self._checker", c)]).put [(cs "self._verbose", v), (cs "self.optionflags", flags), (cs "self.original_optionflags", flags), (cs "self.tries", .int 0), (cs "self.failures", .int 0), (cs "self.skips", .int 0), (cs "self._stats", dictV [])])) y fun o s =>
      y = (.ok .none, s.put [(cs "self._fakeout", o)])
    (verbose = .none → OfMod (s.put [(cs "self._checker", c)]) "sys" "argv" y fun l => IsList l (s.put [(cs "self._checker", c)]) y fun l => ∃ v, (st "-v" ∈ l → v = .bool true) ∧ (¬st "-v" ∈ l → v = .bool false) ∧ More v) ∧ (¬verbose = .none → More verbose)
  (checker.truth = true → Rest checker s) ∧ (¬checker.truth = true → On (w.ask "OutputChecker" [] s) y Rest)
theorem two_iff {c : Prop} [Decidable c] : (if c then V.bool true else V.bool false) = .bool (decide c) := by by_cases h : c <;> simp [h]
theorem runnerInit_iff {a b c w s y} : RunnerInitAt a b c w s y ↔ y = runnerInit a b c w s := by
  unfold RunnerInitAt runnerInit; simp only [bind_run, ite_run, then_ite, pure_run, then_ok, set_run, puts_run, ask_run, then_then, pick_iff, two_iff]
  exact if_iff (if_iff (ofMod_iff fun _ => isList_iff fun _ => on_iff fun _ _ => Iff.rfl) (on_iff fun _ _ => Iff.rfl)) (on_iff fun _ _ => if_iff (ofMod_iff fun _ => isList_iff fun _ => on_iff fun _ _ => Iff.rfl) (on_iff fun _ _ => Iff.rfl))
/-- The body is empty: None, and nothing is looked at or changed. -/
def SkipLaw (p : V → V → V → M V) : Prop := ∀ a b c w s, p a b c w s = (.ok .none, s)
def StartAt_ (out exampl : V) (w : World) (s : S) (y : R V) : Prop := Mine s "self._verbose" y fun v => (v.truth = true → Read exampl "want" w s y fun t s =>
    (t.truth = true → Read exampl "source" w s y fun a s => IndentAt a w s y fun a s => Read exampl "want" w s y fun b s => IndentAt b w s y fun b s => SayAt out (cs "Trying:\n" ++ (a ++ (cs "Expecting:\n" ++ b))) w s y) ∧
    (¬t.truth = true → Read exampl "source" w s y fun a s => IndentAt a w s y fun a s => SayAt out (cs "Trying:\n" ++ (a ++ cs "Expecting nothing\n")) w s y)) ∧ (¬v.truth = true → y = (.ok .none, s))
theorem start__iff {a b c w s y} : StartAt_ a c w s y ↔ y = reportStart a b c w s := by
  unfold reportStart; simp only [bind_run, ite_run]
  exact mine_iff fun _ => if_iff (read_iff fun _ _ => if_iff (read_iff fun _ _ => indentAt_iff fun _ _ => read_iff fun _ _ => indentAt_iff fun _ _ => say_iff) (read_iff fun _ _ => indentAt_iff fun _ _ => say_iff)) Iff.rfl
def SuccessAt (out : V) (w : World) (s : S) (y : R V) : Prop := Mine s "self._verbose" y fun v => (v.truth = true → SayAt out (cs "ok\n") w s y) ∧ (¬v.truth = true → y = (.ok .none, s))
theorem success_iff {a b c d w s y} : SuccessAt a w s y ↔ y = reportSuccess a b c d w s := by
  unfold reportSuccess; simp only [bind_run, ite_run]; exact mine_iff fun _ => if_iff say_iff Iff.rfl
def FailureAt (out test exampl got : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "self._failure_header" [test, exampl] s) y fun h s => IsText h s y fun h => Mine s "self._checker" y fun c => Mine s "self.optionflags" y fun o =>
  On (w.ask "output_difference" [c, exampl, got, o] s) y fun d s => IsText d s y fun d => SayAt out (h ++ d) w s y
theorem failure_iff {a b c d w s y} : FailureAt a b c d w s y ↔ y = reportFailure a b c d w s := by
  unfold reportFailure; simp only [bind_run, ask_run]
  exact on_iff fun _ _ => isText_iff fun _ => mine_iff fun _ => mine_iff fun _ => on_iff fun _ _ => isText_iff fun _ => say_iff
def UnexpectedAt (out test exampl info : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "self._failure_header" [test, exampl] s) y fun h s => IsText h s y fun h =>
  On (w.ask "_exception_traceback" [info] s) y fun t s => IndentAt t w s y fun t s => SayAt out (h ++ (cs "Exception raised:\n" ++ t)) w s y
theorem unexpected_iff {a b c d w s y} : UnexpectedAt a b c d w s y ↔ y = reportUnexpected a b c d w s := by
  unfold reportUnexpected; simp only [bind_run, ask_run]
  exact on_iff fun _ _ => isText_iff fun _ => on_iff fun _ _ => indentAt_iff fun _ _ => say_iff

/-! ### _failure_header -/
def LineAt (test exampl : V) (w : World) (s : S) (y : R V) : Prop := Read test "lineno" w s y fun a s => (a ≠ .none → Read exampl "lineno" w s y fun b s =>
    (b ≠ .none → Read test "lineno" w s y fun a s => IsNumber a s y fun a => Read exampl "lineno" w s y fun b s => IsNumber b s y fun b => y = (.ok (.int (a + b + 1)), s)) ∧ (¬b ≠ .none → y = (.ok (st "?"), s))) ∧
  (¬a ≠ .none → y = (.ok (st "?"), s))
theorem lineAt_iff {a b w s y} : LineAt a b w s y ↔ y = lineOf a b w s := by
  unfold lineOf; simp only [bind_run, ite_run]
  exact read_iff fun _ _ => if_iff (read_iff fun _ _ => if_iff (read_iff fun _ _ => isNumber_iff fun _ => read_iff fun _ _ => isNumber_iff fun _ => Iff.rfl) Iff.rfl) Iff.rfl
/-- The second line, with the file or without -/
def HeadAt (test exampl : V) (w : World) (s : S) (y : R T) : Prop := Read test "filename" w s y fun f s =>
  (f.truth = true → Step (LineAt test exampl w s) y fun l s => Read test "filename" w s y fun f s => Str f w s y fun f s => Str l w s y fun l s => Read test "name" w s y fun n s => Str n w s y fun n s =>
    y = (.ok (cs "File \"" ++ (f ++ (cs "\", line " ++ (l ++ (cs ", in " ++ n))))), s)) ∧
  (¬f.truth = true → Read exampl "lineno" w s y fun l s => (l = .none → y = (.error noneAdd, s)) ∧ (¬l = .none → IsNumber l s y fun l => IsNumT (l + 1) s y fun l => Read test "name" w s y fun n s => Str n w s y fun n s =>
    y = (.ok (cs "Line " ++ (l ++ (cs ", in " ++ n))), s)))
theorem head_iff {a b w s y} : HeadAt a b w s y ↔ y = headLine a b w s := by
  unfold headLine; simp only [bind_run, ite_run]
  exact read_iff fun _ _ => if_iff (step_iff (fun _ => lineAt_iff) fun _ _ => read_iff fun _ _ => str_iff fun _ _ => str_iff fun _ _ => read_iff fun _ _ => str_iff fun _ _ => Iff.rfl)
    (read_iff fun _ _ => if_iff Iff.rfl (isNumber_iff fun _ => isNumT_iff fun _ => read_iff fun _ _ => str_iff fun _ _ => Iff.rfl))
def RestAt (test exampl : V) (divider : T) (w : World) (s : S) (y : R V) : Prop := Step (HeadAt test exampl w s) y fun h s => Read exampl "source" w s y fun v s => IndentAt v w s y fun i s =>
  y = (.ok (.str (divider ++ (10 :: (h ++ (cs "\nFailed example:\n" ++ i))))), s)
def HeaderAt (test exampl : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "can_colorize" [] s) y fun c s =>
  (c.truth = true → Mine s "self.DIVIDER" y fun d => Shown d w s y fun d s => RestAt test exampl (27 :: cs "[31m" ++ (d ++ 27 :: cs "[0m")) w s y) ∧ (¬c.truth = true → Mine s "self.DIVIDER" y fun d => Shown d w s y fun d s => RestAt test exampl d w s y)
theorem rest_iff {a b d w s y} : RestAt a b d w s y ↔ y = restHeader a b d w s := by
  unfold restHeader; simp only [bind_run]
  exact step_iff (fun _ => head_iff) fun _ _ => read_iff fun _ _ => indentAt_iff fun _ _ => Iff.rfl
theorem header_iff {a b w s y} : HeaderAt a b w s y ↔ y = failureHeader a b w s := by
  unfold failureHeader; simp only [bind_run, ite_run, ask_run]
  exact on_iff fun _ _ => if_iff (mine_iff fun _ => shown_iff fun _ _ => rest_iff) (mine_iff fun _ => shown_iff fun _ _ => rest_iff)

/-! ### __run -/
theorem has_iff {o i : Nat} : has o i = true ↔ o.testBit i = true := by
  unfold has; rw [bne_iff_ne]
  constructor
  · intro h; cases hb : o.testBit i with
    | true => rfl
    | false =>
      refine absurd (Nat.eq_of_testBit_eq fun j => ?_) h
      rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases e : i = j
      · subst e; rw [hb]; rfl
      · simp [e]
  · intro h q
    have := congrArg (Nat.testBit · i) q
    simp [Nat.testBit_and, h] at this
def Flags_ {β : Type} (s : S) (y : R β) (K : Nat → Prop) : Prop := Mine s "self.optionflags" y fun o => IsNat o s y K
theorem flags_iff {β : Type} {s : S} {y : R β} {K} {k : Nat → S → R β} {w} (h : ∀ n, K n ↔ y = k n s) : Flags_ s y K ↔ y = Then (flagsNow w s) k := by
  unfold flagsNow; rw [bind_run, then_then]; exact mine_iff fun _ => isNat_iff h
/-- An option that is true sets its bits, another clears them. -/
def OptionAt (w : World) (flag val : V) (s : S) (y : R V) : Prop := IsNat flag s y fun f => Flags_ s y fun o => ∀ n : Nat, (∀ i, n.testBit i = if val.truth = true then o.testBit i || f.testBit i else o.testBit i && !f.testBit i) →
  y = (.ok .none, s.put [(cs "self.optionflags", .int n)])
theorem bits_iff (o f : Nat) (b : Bool) (n : Nat) : (∀ i, n.testBit i = if b = true then o.testBit i || f.testBit i else o.testBit i && !f.testBit i) ↔ n = if b = true then o ||| f else o ^^^ (o &&& f) := by
  have e : ∀ i, (if b = true then o ||| f else o ^^^ (o &&& f)).testBit i = if b = true then o.testBit i || f.testBit i else o.testBit i && !f.testBit i := fun i => by
    cases b
    · simp only [Bool.false_eq_true, if_false, Nat.testBit_xor, Nat.testBit_and]; cases o.testBit i <;> cases f.testBit i <;> rfl
    · simp
  exact ⟨fun h => Nat.eq_of_testBit_eq fun i => (h i).trans (e i).symm, fun h i => by rw [h]; exact e i⟩
theorem option_iff {w a b s y} : OptionAt w a b s y ↔ y = takeOption a b w s := by
  unfold OptionAt takeOption; simp only [the_iff (bits_iff _ _ _), bind_run]
  exact isNat_iff fun _ => flags_iff fun _ => Iff.rfl
def MergeOptAt (original : Nat) (exampl : V) (w : World) (s : S) (y : R V) : Prop := Read exampl "options" w (s.put [(cs "self.optionflags", .int original)]) y fun o s =>
  (o.truth = true → Read exampl "options" w s y fun o s => On (w.ask "items" [o] s) y fun l s => IsList l s y fun l => Each (OptionAt w) y (fun s => y = (.ok .none, s)) l s) ∧ (¬o.truth = true → y = (.ok .none, s))
theorem each_none {body : V → V → M V} {w} : ∀ l s, Then (eachM body l w s) (fun _ s => (.ok V.none, s)) = eachM body l w s
  | [], _ => rfl
  | x :: l, s => by unfold eachM; simp only [bind_run, then_then, each_none l]
theorem mergeOpt_iff {o e w s y} : MergeOptAt o e w s y ↔ y = mergeOptions o e w s := by
  unfold mergeOptions; simp only [bind_run, ite_run, ask_run, set_run, then_ok]
  refine read_iff fun _ _ => if_iff (read_iff fun _ _ => on_iff fun _ _ => isList_iff fun l => ?_) Iff.rfl
  refine (each_iff (body := takeOption) (k := fun s => (.ok .none, s)) (fun _ _ _ _ => option_iff) (fun _ => Iff.rfl) l _).trans (iff_of_eq (congrArg (y = ·) ?_))
  exact each_none l _
def ExecuteAt (test exampl flags : V) (filename : T) (w : World) (s : S) (x : R V) : Prop := Read exampl "source" w s x fun src s => On (w.ask "compile" [src, .str filename, st "single", flags, .bool true] s) x fun code s =>
  Read test "globs" w s x fun g s => On (w.ask "exec" [code, g] s) x fun _ s => Mine s "self.debugger" x fun d => On (w.ask "set_continue" [d] s) x fun _ s => x = (.ok .none, s)
/-- A KeyboardInterrupt goes on; another exception is kept, and the debugger is told then, while it is handled. -/
def OneAt (test exampl flags : V) (filename : T) (w : World) (s : S) (y : R (Option X)) : Prop := ∀ x, ExecuteAt test exampl flags filename w s x →
  (∀ v s, x = (.ok v, s) → y = (.ok none, s)) ∧ ∀ e s, x = (.error e, s) → (e.is "KeyboardInterrupt" = true → y = (.error e, s)) ∧
    (¬e.is "KeyboardInterrupt" = true → Mine s "self.debugger" y fun d => On (w.ask "set_continue" [d] s (handling e)) y fun _ s => y = (.ok (some e), s))
theorem execute_iff {a b c f w s x} : ExecuteAt a b c f w s x ↔ x = execute a b c f w s := by
  unfold execute; simp only [bind_run, ask_run]
  exact read_iff fun _ _ => on_iff fun _ _ => read_iff fun _ _ => on_iff fun _ _ => mine_iff fun _ => on_iff fun _ _ => Iff.rfl
theorem one_iff {a b c f w s y} : OneAt a b c f w s y ↔ y = runOne a b c f w s := by
  unfold OneAt runOne; rw [the_iff fun _ => execute_iff]
  rcases execute a b c f w s with ⟨e | v, s1⟩
  · have k := if_iff (c := e.is "KeyboardInterrupt" = true) (y := y) (a := (.error e, s1)) Iff.rfl (mine_iff (s := s1) (n := "self.debugger") (y := y) (w := w) (K := fun d => On (w.ask "set_continue" [d] s1 (handling e)) y fun _ s => y = (.ok (some e), s)) (k := fun d s => Then (w.ask "set_continue" [d] s (handling e)) fun _ s => (.ok (some e), s)) fun d => on_iff fun _ _ => Iff.rfl)
    exact ⟨fun l => k.1 (l.2 e s1 rfl), fun l => ⟨fun _ _ q => (by cases q), fun _ _ q => by cases q; exact k.2 l⟩⟩
  · exact ⟨fun l => l.1 v s1 rfl, fun l => ⟨fun _ _ q => (by cases q; exact l), fun _ _ q => by cases q⟩⟩
def VerdictAt {β : Type} (check want got : V) (w : World) (s : S) (y : R β) (K : Outcome → S → Prop) : Prop := Mine s "self.optionflags" y fun o => On (ap w check [want, got, o] s) y fun b s =>
  (b.truth = true → K .success s) ∧ (¬b.truth = true → K .failure s)
theorem verdict_iff {β : Type} {a b c w s} {y : R β} {K} {k : Outcome → S → R β} (h : ∀ o s, K o s ↔ y = k o s) : VerdictAt a b c w s y K ↔ y = Then (verdict a b c w s) k := by
  unfold verdict callV; simp only [bind_run, ask_run, ite_run, then_then, then_ite, pure_run, then_ok]
  exact mine_iff fun _ => on_iff fun _ _ => if_iff (h _ _) (h _ _)
/-- l from its first line on that begins with q: or m.q: -/
def FromFirst (a m q : T) (l r : List T) : Prop := ∃ before x r', l = before ++ r ∧ r = x :: r' ∧ (a ++ cs ":" <+: x ∨ m ++ (46 :: (q ++ cs ":")) <+: x) ∧ ∀ z ∈ before, ¬(a ++ cs ":" <+: z ∨ m ++ (46 :: (q ++ cs ":")) <+: z)
def NameAt_ {β : Type} (e : X) (l : List T) (w : World) (s : S) (y : R β) (K : List T → S → Prop) : Prop := (e.is "SyntaxError" = true → let c := V.meth (e.mro.headD [])
    Read c "__qualname__" w s y fun a s => Shown a w s y fun a s => Read c "__module__" w s y fun m s => Shown m w s y fun m s => Read c "__qualname__" w s y fun q s => Shown q w s y fun q s =>
      (∀ r, FromFirst a m q l r → K r s) ∧ ((¬∃ r, FromFirst a m q l r) → y = (.error (builtinX "StopIteration" []), s))) ∧ (¬e.is "SyntaxError" = true → K l s)
theorem first_iff (a m q : T) : ∀ (l r : List T), FromFirst a m q l r ↔ r ≠ [] ∧ r = l.dropWhile fun x => !((a ++ cs ":").isPrefixOf x || (m ++ (46 :: (q ++ cs ":"))).isPrefixOf x)
  | [], r => ⟨fun ⟨b, x, r', h, h2, _⟩ => by have := List.append_eq_nil_iff.1 h.symm; rw [this.2] at h2; (cases h2), fun h => absurd h.2 h.1⟩
  | z :: l, r => by
    have hz : ((a ++ cs ":").isPrefixOf z || (m ++ (46 :: (q ++ cs ":"))).isPrefixOf z) = true ↔ (a ++ cs ":" <+: z ∨ m ++ (46 :: (q ++ cs ":")) <+: z) := by rw [Bool.or_eq_true, List.isPrefixOf_iff_prefix, List.isPrefixOf_iff_prefix]
    by_cases hp : ((a ++ cs ":").isPrefixOf z || (m ++ (46 :: (q ++ cs ":"))).isPrefixOf z) = true
    · rw [List.dropWhile_cons_of_neg (by simp only [hp]; decide)]
      constructor
      · rintro ⟨b, x, r', h, h2, h3, h4⟩
        cases b with
        | nil => exact ⟨by rw [h2]; simp, h.symm⟩
        | cons b0 b => cases h; exact absurd (hz.1 hp) (h4 _ List.mem_cons_self)
      · rintro ⟨_, rfl⟩; exact ⟨[], z, l, rfl, rfl, hz.1 hp, by simp⟩
    · rw [List.dropWhile_cons_of_pos (by simp only [Bool.not_eq_true] at hp; rw [hp]; rfl), ← first_iff a m q l r]
      constructor
      · rintro ⟨b, x, r', h, h2, h3, h4⟩
        cases b with
        | nil => rw [List.nil_append] at h; rw [h2] at h; cases h; exact absurd (hz.2 h3) hp
        | cons b0 b => cases h; exact ⟨b, x, r', rfl, h2, h3, fun u hu => h4 u (List.mem_cons_of_mem _ hu)⟩
      · rintro ⟨b, x, r', rfl, h2, h3, h4⟩
        exact ⟨z :: b, x, r', rfl, h2, h3, fun u hu => by rcases List.mem_cons.1 hu with rfl | hu; exact fun q => hp (hz.2 q); exact h4 u hu⟩
theorem name__iff {β : Type} {e l w s} {y : R β} {K} {k : List T → S → R β} (h : ∀ r s, K r s ↔ y = k r s) : NameAt_ e l w s y K ↔ y = Then (fromName e l w s) k := by
  unfold NameAt_ fromName; simp only [bind_run, ite_run, then_ite, then_then]
  refine if_iff (read_iff fun _ _ => shown_iff fun a _ => read_iff fun _ _ => shown_iff fun m _ => read_iff fun _ _ => shown_iff fun q s => ?_) (h _ _)
  simp only [first_iff]
  cases hd : l.dropWhile fun x => !((a ++ cs ":").isPrefixOf x || (m ++ (46 :: (q ++ cs ":"))).isPrefixOf x) with
  | nil => exact ⟨fun l => l.2 fun ⟨r, h1, h2⟩ => h1 h2, fun l => ⟨fun r h1 => absurd h1.2 h1.1, fun _ => l⟩⟩
  | cons x r => exact ⟨fun l => (h _ _).1 (l.1 _ ⟨by simp, rfl⟩), fun l => ⟨fun r h1 => h1.2 ▸ (h _ _).2 l, fun n => absurd ⟨_, by simp, rfl⟩ n⟩⟩
/-- msg stands for the exception: without exc_msg the example has failed badly; else check compares the two, and with IGNORE_EXCEPTION_DETAIL what is left of both without the details. -/
def CompareAt (check exampl : V) (msg got : T) (w : World) (s : S) (y : R (Outcome × T)) : Prop := Read exampl "exc_msg" w s y fun m s => (m = .none → y = (.ok (.boom, got), s)) ∧ (¬m = .none → Read exampl "exc_msg" w s y fun m s => VerdictAt check m (.str msg) w s y fun v s =>
    (v = .success → y = (.ok (.success, got), s)) ∧ (¬v = .success → Flags_ s y fun o => (o.testBit 5 = true → Read exampl "exc_msg" w s y fun m s => On (w.ask "_strip_exception_details" [m] s) y fun a s =>
      On (w.ask "_strip_exception_details" [.str msg] s) y fun b s => VerdictAt check a b w s y fun v s => y = (.ok (v, got), s)) ∧ (¬o.testBit 5 = true → y = (.ok (.failure, got), s))))
theorem compare_iff {c x m g w s y} : CompareAt c x m g w s y ↔ y = compareRaised c x m g w s := by
  unfold CompareAt compareRaised; simp only [← has_iff, bind_run, ite_run, ask_run]
  exact read_iff fun _ _ => if_iff Iff.rfl (read_iff fun _ _ => verdict_iff fun _ _ => if_iff Iff.rfl (flags_iff fun _ => if_iff (read_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => verdict_iff fun _ _ => Iff.rfl) Iff.rfl))
def RaisedAt (check exampl : V) (quiet : Bool) (got : T) (e : X) (w : World) (s : S) (y : R (Outcome × T)) : Prop := On (w.ask "traceback.format_exception_only" [.meth (e.mro.headD []), excObj e] s) y fun l s => IsTexts l s y fun l => NameAt_ e l w s y fun l s =>
  (quiet = true → CompareAt check exampl l.flatten got w s y) ∧ (¬quiet = true → On (w.ask "_exception_traceback" [excInfo e] s) y fun t s => IsText t s y fun t => CompareAt check exampl l.flatten (got ++ t) w s y)
theorem raised_iff {c x q g e w s y} : RaisedAt c x q g e w s y ↔ y = judgeRaised c x q g e w s := by
  unfold judgeRaised; simp only [bind_run, ite_run, ask_run]
  exact on_iff fun _ _ => isTexts_iff fun _ => name__iff fun _ _ => if_iff compare_iff (on_iff fun _ _ => isText_iff fun _ => compare_iff)
def JudgeAt (check exampl : V) (quiet : Bool) (raised : Option X) (w : World) (s : S) (y : R (Outcome × T)) : Prop := Mine s "self._fakeout" y fun o => On (w.ask "getvalue" [o] s) y fun g s => IsText g s y fun got => Mine s "self._fakeout" y fun o => On (w.ask "truncate" [o, .int 0] s) y fun _ s =>
  match raised with
  | none => Read exampl "want" w s y fun t s => VerdictAt check t (.str got) w s y fun v s => y = (.ok (v, got), s)
  | some e => RaisedAt check exampl quiet got e w s y
theorem judge_iff {c x q r w s y} : JudgeAt c x q r w s y ↔ y = judge c x q r w s := by
  unfold judge; simp only [bind_run, ask_run]
  refine mine_iff fun _ => on_iff fun _ _ => isText_iff fun _ => mine_iff fun _ => on_iff fun _ _ => ?_
  cases r with
  | none => exact read_iff fun _ _ => verdict_iff fun _ _ => Iff.rfl
  | some e => exact raised_iff
/-- What is reported, unless it is quiet; K gets whether it is a failure. -/
def ReportAt (out test exampl : V) (quiet : Bool) (raised : Option X) (r : Outcome × T) (w : World) (s : S) (y : R Bool) : Prop :=
  (quiet = true → y = (.ok (decide (r.1 ≠ .success)), s)) ∧ (¬quiet = true → match r.1 with
    | .success => On (w.ask "self.report_success" [out, test, exampl, .str r.2] s) y fun _ s => y = (.ok false, s)
    | .failure => On (w.ask "self.report_failure" [out, test, exampl, .str r.2] s) y fun _ s => y = (.ok true, s)
    | .boom => On (w.ask "self.report_unexpected_exception" [out, test, exampl, match raised with | some e => excInfo e | none => .none] s) y fun _ s => y = (.ok true, s))
theorem report_iff {o t x q e r w s y} : ReportAt o t x q e r w s y ↔ y = report o t x q e r w s := by
  unfold ReportAt report; simp only [ite_run]
  refine if_iff ?_ ?_
  · rcases r with ⟨r, g⟩; cases r <;> exact Iff.rfl
  · rcases r with ⟨r, g⟩; cases r <;> exact on_iff fun _ _ => Iff.rfl
def StartedAt (test flags out check exampl : V) (num : Nat) (quiet : Bool) (failures skips : Nat) (w : World) (s : S) (y : R After) : Prop :=
  Read test "name" w s y fun n s => Str n w s y fun n s => Step (OneAt test exampl flags (cs "<doctest " ++ (n ++ (91 :: (Bd.num num ++ cs "]>")))) w s) y fun raised s =>
    Step (JudgeAt check exampl quiet raised w s) y fun r s => Step (ReportAt out test exampl quiet raised r w s) y fun bad s => ∃ f, (bad = true → f = failures + 1) ∧ (¬bad = true → f = failures) ∧
      ((f > 0 → Flags_ s y fun o => y = (.ok (o.testBit 10, f, skips), s)) ∧ (¬f > 0 → y = (.ok (false, f, skips), s)))
def TryAt (test flags out check exampl : V) (num : Nat) (quiet : Bool) (failures skips : Nat) (w : World) (s : S) (y : R After) : Prop :=
  (quiet = true → StartedAt test flags out check exampl num quiet failures skips w s y) ∧ (¬quiet = true → On (w.ask "self.report_start" [out, test, exampl] s) y fun _ s => StartedAt test flags out check exampl num quiet failures skips w s y)
theorem has_eq (o i : Nat) : o.testBit i = has o i := by have := has_iff (o := o) (i := i); cases h : o.testBit i <;> cases h2 : has o i <;> simp_all
theorem started_iff {t fl o c x n q f k w s y} : StartedAt t fl o c x n q f k w s y ↔ y = tryStarted t fl o c x n q f k w s := by
  unfold StartedAt tryStarted; simp only [has_eq, pick_iff, bind_run, ite_run]
  exact read_iff fun _ _ => str_iff fun _ _ => step_iff (fun _ => one_iff) fun _ _ => step_iff (fun _ => judge_iff) fun _ _ => step_iff (fun _ => report_iff) fun _ _ => if_iff (flags_iff fun _ => Iff.rfl) Iff.rfl
theorem try_iff {t fl o c x n q f k w s y} : TryAt t fl o c x n q f k w s y ↔ y = tryExample t fl o c x n q f k w s := by
  unfold tryExample; simp only [bind_run, ite_run, ask_run]; exact if_iff started_iff (on_iff fun _ _ => started_iff)
/-- One example: quiet says that REPORT_ONLY_FIRST_FAILURE (bit 9) is set and something has failed; an example with SKIP (bit 4) is reported and counted only; FAIL_FAST is bit 10, IGNORE_EXCEPTION_DETAIL bit 5. -/
def ExampleAt (original : Nat) (test flags out check exampl : V) (num failures skips : Nat) (w : World) (s : S) (y : R After) : Prop := Flags_ s y fun o => ∀ quiet, (quiet = true ↔ o.testBit 9 = true ∧ failures > 0) →
  Step (MergeOptAt original exampl w s) y fun _ s => Flags_ s y fun o => (o.testBit 4 = true → (quiet = true → y = (.ok (false, failures, skips + 1), s)) ∧ (¬quiet = true → On (w.ask "self.report_skip" [out, test, exampl] s) y fun _ s => y = (.ok (false, failures, skips + 1), s))) ∧
    (¬o.testBit 4 = true → TryAt test flags out check exampl num quiet failures skips w s y)
theorem oneExample_iff {r t fl o c x n f k w s y} : ExampleAt r t fl o c x n f k w s y ↔ y = oneExample r t fl o c x n f k w s := by
  have q : ∀ (o : Nat) (b : Bool), (b = true ↔ has o 9 = true ∧ f > 0) ↔ b = (has o 9 && decide (f > 0)) := fun o b => by cases b <;> cases has o 9 <;> simp <;> omega
  unfold ExampleAt oneExample; simp only [has_eq, the_iff (q _), bind_run, ite_run, then_ite, pure_run, then_ok, ask_run]
  exact flags_iff fun _ => step_iff (fun _ => mergeOpt_iff) fun _ _ => flags_iff fun _ => if_iff (if_iff Iff.rfl (on_iff fun _ _ => Iff.rfl)) try_iff
/-- The examples one after the other, each with its number, until one says that the loop ends -/
def LoopAt (original : Nat) (test flags out check : V) (w : World) (y : R (Nat × Nat × Nat)) : List V → Nat → Nat → Nat → S → Prop
  | [], num, f, k, s => y = (.ok (f, num, k), s)
  | x :: l, num, f, k, s => Step (ExampleAt original test flags out check x num f k w s) y fun r s => (r.1 = true → y = (.ok (r.2.1, num + 1, r.2.2), s)) ∧ (¬r.1 = true → LoopAt original test flags out check w y l (num + 1) r.2.1 r.2.2 s)
theorem loop__iff {r t fl o c w y} : ∀ (l : List V) (n f k : Nat) (s : S), LoopAt r t fl o c w y l n f k s ↔ y = runLoop r t fl o c l n f k w s
  | [], _, _, _, _ => Iff.rfl
  | x :: l, n, f, k, s => by
    unfold LoopAt runLoop; simp only [bind_run, ite_run]
    exact step_iff (fun _ => oneExample_iff) fun _ _ => if_iff Iff.rfl (loop__iff l _ _ _ _)
def InnerAt (test flags out : V) (w : World) (s : S) (y : R V) : Prop := Flags_ s y fun original => Mine s "self._checker" y fun c => Read c "check_output" w s y fun check s => Read test "examples" w s y fun l s => IsList l s y fun l =>
  Step (fun x => LoopAt original test flags out check w x l 0 0 0 s) y fun r s => On (w.ask "self._DocTestRunner__record_outcome" [test, .int r.1, .int r.2.1, .int r.2.2] (s.put [(cs "self.optionflags", .int original)])) y fun _ s =>
    y = w.ask "TestResults" [.int r.1, .int r.2.1] s [(cs "skipped", .int r.2.2)]
theorem inner_iff {a b c w s y} : InnerAt a b c w s y ↔ y = runInner a b c w s := by
  unfold runInner; simp only [bind_run, ask_run, set_run, then_ok]
  exact flags_iff fun _ => mine_iff fun _ => read_iff fun _ _ => read_iff fun _ _ => isList_iff fun _ => step_iff (fun _ => loop__iff _ _ _ _ _) fun _ _ => on_iff fun _ _ => Iff.rfl
end PyLean.TextLibs.Pdb.Out.Dt

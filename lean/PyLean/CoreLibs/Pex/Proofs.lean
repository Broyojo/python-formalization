import PyLean.CoreLibs.Pex.Laws

/-! The functions of Pex do what the laws say, and a function that obeys the laws gives the same answers. -/

namespace PyLean.CoreLibs.Pex
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

section
variable {O S : Type}
@[simp] theorem ok_f {s : St O S} {f g} : Ok (false, s) f g ↔ f s := by simp [Ok]
@[simp] theorem ok_t {s : St O S} {f g} : Ok (true, s) f g ↔ g s := by simp [Ok]
@[simp] theorem then_n {A : Type} {s : St O S} {f} {g : A → St O S → Prop} : Then (none, s) f g ↔ f s := by simp [Then]
@[simp] theorem then_s {A : Type} {s : St O S} {a : A} {f g} : Then (some a, s) f g ↔ g a s := by simp [Then]
@[simp] theorem look_b {s : St O S} {f m g} : Look (.bad, s) f m g ↔ f s := by simp [Look]
@[simp] theorem look_m {s : St O S} {f m g} : Look (.missing, s) f m g ↔ m s := by simp [Look]
@[simp] theorem look_f {s : St O S} {a : O} {f m g} : Look (.found a, s) f m g ↔ g a s := by simp [Look]
variable [DecidableEq O] {W : World O S}
/-- Steps as a function -/
def steps (W : World O S) : List (Try O) → St O S → Int × St O S
  | [], s => (0, s)
  | t :: l, s => match W.try_ t s with | (false, s) => (-1, s) | (true, s) => steps W l s
theorem steps_iff {r : Int × St O S} {l : List (Try O)} {s : St O S} : Steps W r l s ↔ r = steps W l s := by
  induction l generalizing s with
  | nil => rfl
  | cons t l ih => unfold Steps steps; rcases W.try_ t s with ⟨_ | _, s'⟩ <;> simp [ih]
theorem ok_iff {c : Bool × St O S} {A : Type} {r : A} {f g : St O S → A} {p q : St O S → Prop} (hp : ∀ s, p s ↔ r = f s) (hq : ∀ s, q s ↔ r = g s) : Ok c p q ↔ r = (match c with | (false, s) => f s | (true, s) => g s) := by
  rcases c with ⟨_ | _, s⟩ <;> simp [hp, hq]
theorem then_iff {B : Type} {c : Option B × St O S} {A : Type} {r : A} {f : St O S → A} {g : B → St O S → A} {p : St O S → Prop} {q : B → St O S → Prop} (hp : ∀ s, p s ↔ r = f s) (hq : ∀ b s, q b s ↔ r = g b s) : Then c p q ↔ r = (match c with | (none, s) => f s | (some b, s) => g b s) := by
  rcases c with ⟨_ | _, s⟩ <;> simp [hp, hq]
theorem look_iff {c : Got O × St O S} {A : Type} {r : A} {f m : St O S → A} {g : O → St O S → A} {p n : St O S → Prop} {q : O → St O S → Prop} (hp : ∀ s, p s ↔ r = f s) (hn : ∀ s, n s ↔ r = m s) (hq : ∀ b s, q b s ↔ r = g b s) : Look c p n q ↔ r = (match c with | (.bad, s) => f s | (.missing, s) => m s | (.found b, s) => g b s) := by
  rcases c with ⟨_ | _ | _, s⟩ <;> simp [hp, hq, hn]
theorem after_iff {c : Int × St O S} {A : Type} {r : A} {f g : St O S → A} {p q : St O S → Prop} (hp : ∀ s, p s ↔ r = f s) (hq : ∀ s, q s ↔ r = g s) : After c p q ↔ r = (if c.1 < 0 then f c.2 else g c.2) := by
  unfold After; by_cases h : c.1 < 0
  · simp [h, hp, show ¬0 ≤ c.1 by omega]
  · simp [h, hq, show 0 ≤ c.1 by omega]
theorem alt_iff {p : Prop} [Decidable p] {A : Type} {r a b : A} {P Q : Prop} (hp : P ↔ r = a) (hq : Q ↔ r = b) : ((p → P) ∧ (¬p → Q)) ↔ r = (if p then a else b) := by by_cases h : p <;> simp [h, hp, hq]
theorem bool_iff {x : Bool} {A : Type} {r a b : A} {P Q : Prop} (hp : P ↔ r = a) (hq : Q ↔ r = b) : ((x = true → P) ∧ (x = false → Q)) ↔ r = (if x then a else b) := by cases x <;> simp [hp, hq]

theorem parse_iff {code : O} {s : St O S} {r} : ParseSays W code s r ↔ r = parse_ W code s := by
  unfold ParseSays parse_
  rcases h : W.intOf code with _ | i
  · by_cases h1 : code = W.none_
    · simp only [h1, ne_eq, not_true_eq_false, false_imp_iff, reduceCtorEq, implies_true, true_and, and_true, true_imp_iff, ite_true]
    · simp only [h1, ne_eq, not_false_eq_true, false_imp_iff, reduceCtorEq, implies_true, true_and, true_imp_iff, ite_false]
  · simp only [Option.some.injEq, forall_eq', reduceCtorEq, false_imp_iff, and_true]
    by_cases h1 : i < -2 ^ 63 ∨ 2 ^ 63 ≤ i
    · rw [ite_eq_left h1]; constructor
      · intro h; exact h.1 h1
      · rintro rfl; exact ⟨fun _ => rfl, fun k c h2 h3 h4 h5 h6 => by omega⟩
    · rw [ite_eq_right h1]
      have hc : i = 2 ^ 32 * ((i + 2 ^ 31) / 2 ^ 32) + toInt i := by unfold toInt; omega
      have h2 : -2 ^ 31 ≤ toInt i := by unfold toInt; omega
      have h3 : toInt i < 2 ^ 31 := by unfold toInt; omega
      have h6 : ¬(toInt i = -1 ∧ s.exc ≠ none) → toInt i ≠ -1 ∨ s.exc = none := fun h => by
        rcases Decidable.em (toInt i = -1) with a | a
        · right; rcases h7 : s.exc with _ | e
          · rfl
          · exact absurd ⟨a, by rw [h7]; exact Option.some_ne_none e⟩ h
        · exact .inl a
      constructor
      · intro h
        have h4 := h.2 _ _ hc h2 h3 (by omega) (by omega)
        by_cases h5 : toInt i = -1 ∧ s.exc ≠ none
        · rw [ite_eq_left h5]; exact h4.1 h5
        · rw [ite_eq_right h5]; exact h4.2 (h6 h5)
      · intro h
        refine ⟨fun h => absurd h h1, fun k c h4 h5 h7 h8 h10 => ?_⟩
        have h9 : c = toInt i := by unfold toInt; omega
        rw [h9]
        by_cases h5 : toInt i = -1 ∧ s.exc ≠ none
        · rw [ite_eq_left h5] at h; exact ⟨fun _ => h, fun h6 => h6.elim (fun a => absurd h5.1 a) fun a => absurd a h5.2⟩
        · rw [ite_eq_right h5] at h; exact ⟨fun h6 => absurd h6 h5, fun _ => h⟩
theorem show_iff {v : O} {s : St O S} {r} : ShowSays W v s r ↔ r = show_ W v s := by
  unfold ShowSays show_
  rcases W.look (.sys (u "stderr")) s with ⟨_ | _ | f, s⟩
  · simp
  · simp only [look_m]; rcases W.try_ (.print v) s with ⟨_ | _, s⟩ <;> simp [quiet]
  · simp only [look_f]
    by_cases h : f = W.none_
    · simp only [h, ne_eq, not_true_eq_false, false_imp_iff, and_true, true_imp_iff, ite_true]; rcases W.try_ (.print v) s with ⟨_ | _, s⟩ <;> simp [quiet]
    · simp only [h, ne_eq, not_false_eq_true, false_imp_iff, true_and, true_imp_iff, ite_false]; rcases W.try_ (.write (.obj v) f) s with ⟨_ | _, s⟩ <;> simp [quiet]
theorem handle_iff {s : St O S} {r} : HandleSays fns W s r ↔ r = handle_ W s := by
  unfold HandleSays handle_
  rcases h : s.exc with _ | e
  · simp
  · simp only [Option.some.injEq, forall_eq', reduceCtorEq, false_imp_iff, true_and]
    by_cases h1 : W.isA .keyboardInterrupt e = true
    · simp [h1]
    · by_cases h2 : W.inspect s.out = true
      · simp [h1, h2]
      · by_cases h3 : W.isA .systemExit e = true
        · simp only [h1, h2, h3, Bool.false_eq_true, false_imp_iff, true_and, true_imp_iff, or_false, ite_false, reduceCtorEq, and_self]
          rcases W.call (.attr e (u "code")) (does W .flushStdout s).clear with ⟨_ | c, s⟩
          · simp [show_iff]
          · simp only [then_s, fns]
            by_cases h4 : (parse_ W c s).1.1 = 0 <;> simp [h4, show_iff]
        · simp [h1, h2, h3]
theorem exit_iff {s : St O S} {r : End × St O S} : (((handle_ W s).1.1 ≠ 0 → r = (.exits (handle_ W s).1.2, (handle_ W s).2)) ∧ ((handle_ W s).1.1 = 0 → r = (.returns, (handle_ W s).2))) ↔ r = exit_ W s := by
  unfold exit_; by_cases h : (handle_ W s).1.1 = 0 <;> simp [h]
theorem invalid_iff {f v : O} {s : St O S} {r} : InvalidSays W f v s r ↔ r = invalid_ W f v s := by
  unfold InvalidSays invalid_
  refine ok_iff (fun _ => Iff.rfl) fun s => ?_
  rw [steps_iff]; rfl
theorem traceback_iff {f v : O} {s : St O S} {r} : ((W.tb v s.out = none ∨ W.tb v s.out = some W.none_ → r = (0, s)) ∧
    ∀ t, W.tb v s.out = some t → t ≠ W.none_ → Steps W r [.traceback t (u "Traceback (most recent call last):\n") f] s) ↔ r = traceback_ W f v s := by
  unfold traceback_
  rcases W.tb v s.out with _ | t
  · simp
  · by_cases h : t = W.none_
    · simp [h]
    · simp only [reduceCtorEq, Option.some.injEq, h, or_self, false_imp_iff, true_and, forall_eq', ne_eq, not_false_eq_true, true_imp_iff, ite_false, steps_iff]; rfl
theorem fileLine_iff {f v : O} {s : St O S} {r} : FileLineSays W f v s r ↔ r = fileLine_ W f v s := by
  unfold FileLineSays fileLine_
  rcases W.look (.attr v (u "print_file_and_line")) s with ⟨_ | _ | x, s⟩
  · simp
  · simp
  · simp only [look_f]
    rcases W.call (.attr v (u "filename")) s with ⟨_ | n, s⟩
    · simp
    · simp only [then_s]
      by_cases h : n = W.none_
      · simp only [h, ne_eq, not_true_eq_false, false_imp_iff, and_true, true_imp_iff, ite_true]
        rcases W.strOf (.text (u "<string>")) s with ⟨_ | t, s⟩
        · simp
        · simp only [then_s, steps_iff]; rfl
      · simp only [h, ne_eq, not_false_eq_true, false_imp_iff, true_and, true_imp_iff, ite_false]
        rcases W.strOf (.obj n) s with ⟨_ | t, s⟩
        · simp
        · simp only [then_s, steps_iff]; rfl
theorem says_iff {f v : O} {s : St O S} {r} : ((v = W.none_ → r = (0, s)) ∧ (v ≠ W.none_ → Then (W.call (.str v) s) (fun s => Steps W r [.writeString (u ": <exception str() failed>") f] s.clear) fun x s =>
    (W.textOf x = some [] → Steps W r [.write (.obj x) f] s) ∧ (W.textOf x ≠ some [] → Steps W r [.writeString (u ": ") f, .write (.obj x) f] s))) ↔ r = says_ W f v s := by
  unfold says_
  by_cases h : v = W.none_
  · simp only [h, ne_eq, not_true_eq_false, false_imp_iff, and_true, true_imp_iff, ite_true]
  · simp only [h, ne_eq, not_false_eq_true, false_imp_iff, true_and, true_imp_iff, ite_false]
    rcases W.call (.str v) s with ⟨_ | x, s⟩
    · simp only [then_n, steps_iff]; rfl
    · simp only [then_s, steps_iff]
      by_cases h1 : W.textOf x = some []
      · simp only [h1, not_true_eq_false, false_imp_iff, and_true, true_imp_iff, ite_true]; rfl
      · simp only [h1, not_false_eq_true, false_imp_iff, true_and, true_imp_iff, ite_false]; rfl
theorem name_iff {f typ : O} {s : St O S} {r} {text : St O S → Prop} {t : St O S → Int × St O S} (ht : ∀ s, text s ↔ r = t s) :
    (Then (W.call (.qualname typ) s) (fun s => Ok (W.try_ (.writeString (u "<unknown>") f) s.clear) (fun s => r = (-1, s)) text) fun q s =>
      (W.textOf q = none → Ok (W.try_ (.writeString (u "<unknown>") f) s.clear) (fun s => r = (-1, s)) text) ∧ (W.textOf q ≠ none → Ok (W.try_ (.write (.obj q) f) s) (fun s => r = (-1, s)) text)) ↔
    r = (let b := qualname_ W f typ s; if b.1 < 0 then b else t b.2) := by
  have un : ∀ s : St O S, Ok (W.try_ (.writeString (u "<unknown>") f) s.clear) (fun s => r = (-1, s)) text ↔ r = (let b := qualname_.unknown W f s; if b.1 < 0 then b else t b.2) := fun s => by
    unfold qualname_.unknown; rcases W.try_ (.writeString (u "<unknown>") f) s.clear with ⟨_ | _, s⟩ <;> simp [ht]
  unfold qualname_
  rcases W.call (.qualname typ) s with ⟨_ | q, s⟩
  · simp only [then_n]; exact un s
  · simp only [then_s]
    by_cases h : W.textOf q = none
    · simp only [h, ne_eq, not_true_eq_false, false_imp_iff, and_true, true_imp_iff, ite_true]; exact un s
    · simp only [h, ne_eq, not_false_eq_true, false_imp_iff, true_and, true_imp_iff, ite_false]
      rcases W.try_ (.write (.obj q) f) s with ⟨_ | _, s⟩ <;> simp [ht]
theorem message_iff {f typ v : O} {s : St O S} {r} : MessageSays W f typ v s r ↔ r = message_ W f typ v s := by
  unfold MessageSays message_
  simp only [says_iff, name_iff (fun s => Iff.rfl)]
  by_cases h : W.isA .memoryError v = true
  · simp [h]
  · simp only [h, false_imp_iff, true_and, true_imp_iff, ite_false, Bool.false_eq_true]
    unfold module_
    have un : ∀ s : St O S, Ok (W.try_ (.writeString (u "<unknown>.") f) s.clear) (fun s => r = (-1, s)) (fun s => r = (let b := qualname_ W f typ s; if b.1 < 0 then b else says_ W f v b.2)) ↔
        r = (let a : Int × St O S := (match W.try_ (.writeString (u "<unknown>.") f) s.clear with | (false, s) => (-1, s) | (true, s) => (0, s)); if a.1 < 0 then a else let b := qualname_ W f typ a.2; if b.1 < 0 then b else says_ W f v b.2) := fun s => by
      rcases W.try_ (.writeString (u "<unknown>.") f) s.clear with ⟨_ | _, s⟩ <;> simp
    rcases W.call (.attr typ (u "__module__")) s with ⟨_ | m, s⟩
    · simp only [then_n]; exact un s
    · simp only [then_s]
      rcases h1 : W.textOf m with _ | t
      · simp only [true_imp_iff, reduceCtorEq, false_imp_iff, implies_true, and_true]; exact un s
      · simp only [reduceCtorEq, false_imp_iff, true_and, Option.some.injEq, forall_eq']
        by_cases h2 : t = u "builtins" ∨ t = u "__main__"
        · simp only [h2, true_imp_iff, ite_true]
          constructor
          · intro h; simpa using h.1
          · intro h; refine ⟨by simpa using h, fun a b => ?_⟩
            rcases h2 with h2 | h2
            · exact absurd h2 a
            · exact absurd h2 b
        · have h3 := not_or.1 h2
          simp only [h2, h3.1, h3.2, false_imp_iff, true_and, ne_eq, not_false_eq_true, true_imp_iff, ite_false]
          rcases W.try_ (.write (.obj m) f) s with ⟨_ | _, s⟩
          · simp
          · simp only [ok_t]; rcases W.try_ (.writeString (u ".") f) s with ⟨_ | _, s⟩ <;> simp
theorem print_iff {f v : O} {s : St O S} {r} : PrintSays fns W f v s r ↔ r = print_ W f v s := by
  unfold PrintSays print_
  by_cases h : W.isExc v = true
  · simp only [h, reduceCtorEq, false_imp_iff, true_and, true_imp_iff, ite_false, fns, Bool.true_eq_false]
    simp only [steps_iff]; unfold After
    by_cases h1 : (traceback_ W f v (does W .flushStdout s)).1 < 0
    · simp [h1, Int.not_le.2 h1]
    · simp only [h1, Int.not_lt.1 h1, false_imp_iff, true_and, true_imp_iff, ite_false]
      generalize (traceback_ W f v (does W .flushStdout s)).2 = s
      by_cases h2 : (fileLine_ W f v s).1 < 0
      · simp [h2, Int.not_le.2 h2]
      · simp only [h2, Int.not_lt.1 h2, false_imp_iff, true_and, true_imp_iff, ite_false]
        generalize (fileLine_ W f v s).2 = s'
        by_cases h3 : (message_ W f (W.typeOf v s.out) v s').1 < 0
        · simp [h3, Int.not_le.2 h3]
        · simp only [h3, Int.not_lt.1 h3, false_imp_iff, true_and, true_imp_iff, ite_false]; rfl
  · simp [h, fns]
theorem chained_iff {rec : Rec O S} {f v : O} {message tag : Str} {s : St O S} {r} : ChainedSays W rec f v message s r ↔ r = chained_ W rec f v message tag s := by
  unfold ChainedSays chained_
  rcases W.try_ (.enter (u " in print_chained")) s with ⟨_ | _, s⟩
  · simp
  · simp only [ok_t]
    simp only [steps_iff]; unfold After
    by_cases h1 : (rec f v s).1 < 0
    · simp [h1, Int.not_le.2 h1]
    · simp only [h1, Int.not_lt.1 h1, false_imp_iff, true_and, true_imp_iff, ite_false]; rfl
theorem seen_iff {v : O} {s : St O S} {r} : SeenSays W v s r ↔ r = seen_ W v s := by
  unfold SeenSays seen_
  rcases W.try_ (.idOf v) s with ⟨_ | _, s⟩
  · simp
  · simp only [ok_t]; rcases W.try_ (.contains v) s with ⟨_ | _, s⟩
    · simp
    · simp only [ok_t]; rcases h : s.seen with _ | l
      · simp
      · by_cases h1 : v ∈ l <;> simp [h1]
theorem causeContext_iff {rec : Rec O S} {f v : O} {s : St O S} {r} : ChainSays fns W rec f v s r ↔ r = causeContext_ W rec f v s := by
  unfold ChainSays causeContext_
  rcases W.try_ (.idOf v) s with ⟨_ | _, s⟩
  · simp
  · simp only [ok_t]; rcases W.try_ (.add v) s with ⟨_ | _, s⟩
    · simp
    · simp only [ok_t, forall_eq, fns]
      by_cases h : W.isExc v = true
      · simp only [h, reduceCtorEq, false_imp_iff, true_and, true_imp_iff, ite_false, Bool.true_eq_false]
        rcases W.cause v s.out with _ | c
        · simp only [reduceCtorEq, false_imp_iff, implies_true, true_and, true_imp_iff]
          by_cases h1 : W.suppress v s.out = true
          · simp [h1]
          · simp only [h1, false_or, ite_false, true_imp_iff, Bool.false_eq_true]
            rcases W.context v s.out with _ | c
            · simp
            · simp only [reduceCtorEq, false_imp_iff, true_and, Option.some.injEq, forall_eq']; exact bool_iff Iff.rfl Iff.rfl
        · simp only [reduceCtorEq, false_imp_iff, and_true, Option.some.injEq, forall_eq']; exact bool_iff Iff.rfl Iff.rfl
      · simp [h]
theorem recursive_iff {rec : Rec O S} {f v : O} {s : St O S} {r} : RecursiveSays fns W rec f v s r ↔ r = recursive_ W rec f v s := by
  unfold RecursiveSays recursive_
  rcases W.try_ (.enter (u " in print_exception_recursive")) s with ⟨_ | _, s⟩
  · simp
  · simp only [ok_t, fns]
    have self : ∀ s : St O S, After (print_ W f v s) (fun s => r = (-1, does W .leave s)) (fun s => r = (0, does W .leave s)) ↔ r = (if (print_ W f v s).1 < 0 then -1 else 0, does W .leave (print_ W f v s).2) := fun s => by
      unfold After; by_cases h : (print_ W f v s).1 < 0
      · simp [h, Int.not_le.2 h]
      · simp [h, Int.not_lt.1 h]
    rcases h : s.seen with _ | l
    · simp [self]
    · simp only [reduceCtorEq, false_imp_iff, true_and, ne_eq, not_false_eq_true, true_imp_iff, ite_true]
      unfold After; by_cases h1 : (causeContext_ W rec f v s).1 < 0
      · simp [h1, Int.not_le.2 h1]
      · simp only [h1, false_imp_iff, true_and, Int.not_lt.1 h1, true_imp_iff, ite_false]; exact self _
theorem flush_iff {f : O} {old} {s r : St O S} : Ok (W.try_ (.flush f) { s with seen := old }) (fun s => r = s.clear) (fun s => r = s) ↔ r = quiet (W.try_ (.flush f) { s with seen := old }) := by
  rcases W.try_ (.flush f) { s with seen := old } with ⟨_ | _, s⟩ <;> simp [quiet]
theorem fallback_iff {rec : Rec O S} {f v : O} {s r : St O S} : FallbackSays W rec f v s r ↔ r = fallback_ W rec f v s := by
  unfold FallbackSays fallback_
  have prints : ∀ x : St O S, After (rec f v x) (fun y => Ok (W.try_ (.flush f) { does W (.cstderr (u "lost sys.stderr\n")) (does W (.dump (some v)) y.clear) with seen := s.seen }) (fun s => r = s.clear) fun s => r = s) (fun y => Ok (W.try_ (.flush f) { y with seen := s.seen }) (fun s => r = s.clear) fun s => r = s) ↔
      r = quiet (W.try_ (.flush f) { (if (rec f v x).1 < 0 then does W (.cstderr (u "lost sys.stderr\n")) (does W (.dump (some v)) (rec f v x).2.clear) else (rec f v x).2) with seen := s.seen }) := fun x => by
    simp only [flush_iff]; unfold After; by_cases h : (rec f v x).1 < 0
    · simp [h, Int.not_le.2 h]
    · simp [h, Int.not_lt.1 h]
  rcases W.try_ .newSet s.clear with ⟨_ | _, x⟩
  · simp only [ok_f]; exact prints _
  · simp only [ok_t]; exact prints _
theorem display_iff {rec : Rec O S} {f v : O} {un : Option O} {tb : Option O} {s r : St O S} : DisplaySays W rec f v tb s r ↔ r = display_ W rec f un v tb s := by
  have key : ∀ x : St O S, (Then (W.call (.import_ (u "traceback") (u "_print_exception_bltin")) x) (fun s => FallbackSays W rec f v s r) fun p s =>
      (W.callable p s.out = false → FallbackSays W rec f v s r) ∧ (W.callable p s.out = true → Then (W.call (.one p v) s) (fun s => FallbackSays W rec f v s r) fun _ s => r = s)) ↔
      r = (match W.call (.import_ (u "traceback") (u "_print_exception_bltin")) x with
        | (none, s) => fallback_ W rec f v s
        | (some p, s) => if W.callable p s.out = false then fallback_ W rec f v s else match W.call (.one p v) s with
          | (none, s) => fallback_ W rec f v s
          | (some _, s) => s) := fun x => by
    rcases W.call (.import_ (u "traceback") (u "_print_exception_bltin")) x with ⟨_ | p, s⟩
    · simp [fallback_iff]
    · simp only [then_s]; rcases W.callable p s.out
      · simp [fallback_iff]
      · simp only [reduceCtorEq, false_imp_iff, true_and, true_imp_iff, ite_false, Bool.true_eq_false]; rcases W.call (.one p v) s with ⟨_ | _, s⟩ <;> simp [fallback_iff]
  unfold DisplaySays display_
  dsimp only
  simp only [key]
  rcases tb with _ | t
  · simp; exact Iff.rfl
  · simp only [Option.some.injEq, forall_eq']
    by_cases h : W.isExc v = true ∧ W.isTb t = true ∧ W.tb v s.out = none
    · simp only [h, true_imp_iff, ne_eq, not_true_eq_false, false_imp_iff, and_true, and_self, ite_true]; exact Iff.rfl
    · simp only [h, ite_false]
      constructor
      · intro a; exact a.2 fun h1 h2 h3 => h ⟨h1, h2, h3⟩
      · intro a; exact ⟨fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h, fun _ => a⟩
theorem pyDisplay_iff {rec : Rec O S} {v : O} {un tb : Option O} {s r : St O S} : PyDisplaySays fns W rec v tb s r ↔ r = pyDisplay_ W rec un v tb s := by
  unfold PyDisplaySays pyDisplay_
  refine look_iff (fun _ => Iff.rfl) (fun _ => Iff.rfl) fun f s => ?_
  exact alt_iff Iff.rfl Iff.rfl
theorem hook_iff {rec : Rec O S} {hook : Option O} {typ e tb : O} {s : St O S} {r} : HookSays fns W rec hook typ e tb r s ↔ r = hooked_ W rec hook typ e tb s := by
  unfold HookSays hooked_
  rcases hook with _ | h
  · simp [fns]
  · simp only [reduceCtorEq, false_imp_iff, true_and, Option.some.injEq, forall_eq', fns]
    rcases W.call (.hook h typ e tb) s with ⟨_ | _, s⟩
    · simp only [then_n]
      rcases exit_ W s with ⟨_ | _ | _, s⟩
      · simp only [ne_eq, not_true_eq_false, false_imp_iff, true_and, true_imp_iff]
        rcases s.exc with _ | e2 <;> simp
      · simp
      · simp
    · simp
theorem printEx_iff {rec : Rec O S} {n : Int} {s : St O S} {r} : PrintExSays fns W rec n s r ↔ r = printEx_ W rec n s := by
  unfold PrintExSays printEx_
  simp only [hook_iff]
  simp only [fns]
  rcases exit_ W s with ⟨_ | _ | _, s⟩
  rotate_left
  · simp
  · simp
  simp only [ne_eq, not_true_eq_false, false_imp_iff, true_and, true_imp_iff]
  rcases s.exc with _ | e
  · simp
  simp only [reduceCtorEq, false_imp_iff, true_and, Option.some.injEq, forall_eq']
  have ht : ∀ P : O → O → Prop, (∀ typ tb, typ = W.typeOf e s.out → (W.tb e s.out = none → tb = W.none_) → (∀ t, W.tb e s.out = some t → tb = t) → P typ tb) ↔ P (W.typeOf e s.out) ((W.tb e s.out).getD W.none_) := fun P => by
    rcases W.tb e s.out with _ | t
    · constructor
      · intro h; exact h _ _ rfl (fun _ => rfl) (fun t h => by simp at h)
      · rintro h _ _ rfl h1 _; rw [h1 rfl]; exact h
    · constructor
      · intro h; exact h _ _ rfl (fun h => by simp at h) (fun t h => by simpa using h)
      · rintro h _ _ rfl _ h1; rw [h1 t rfl]; exact h
  rw [ht]
  generalize W.typeOf e s.out = typ
  generalize (W.tb e s.out).getD W.none_ = tb
  have audited : ∀ (hook : Option O) (x : St O S), Ok (W.try_ (.audit (hook.getD W.none_) typ e tb) x) (fun s => ((∃ x, s.exc = some x ∧ W.isA .runtimeError x = true) → r = (End.returns, s.clear)) ∧
      ((∀ x, s.exc = some x → W.isA .runtimeError x = false) → r = hooked_ W rec hook typ e tb (does W (.unraisable s.exc (u "Exception ignored in audit hook")) s.clear))) (fun s => r = hooked_ W rec hook typ e tb s) ↔
      r = (match W.try_ (.audit (hook.getD W.none_) typ e tb) x with
        | (true, s) => hooked_ W rec hook typ e tb s
        | (false, s) => if s.exc.any (W.isA .runtimeError) then (.returns, s.clear) else hooked_ W rec hook typ e tb (does W (.unraisable s.exc (u "Exception ignored in audit hook")) s.clear)) := fun hook x => by
    rcases W.try_ (.audit (hook.getD W.none_) typ e tb) x with ⟨_ | _, s⟩
    · simp only [ok_f]; rcases h : s.exc with _ | y
      · simp
      · rcases h1 : W.isA .runtimeError y <;> simp [h1]
    · simp
  have look : ∀ x : St O S, Look (W.look (.sys (u "excepthook")) x) (fun s => r = (match W.try_ (.audit W.none_ typ e tb) s.clear with
        | (true, s) => hooked_ W rec none typ e tb s
        | (false, s) => if s.exc.any (W.isA .runtimeError) then (.returns, s.clear) else hooked_ W rec none typ e tb (does W (.unraisable s.exc (u "Exception ignored in audit hook")) s.clear)))
      (fun s => r = (match W.try_ (.audit W.none_ typ e tb) s with
        | (true, s) => hooked_ W rec none typ e tb s
        | (false, s) => if s.exc.any (W.isA .runtimeError) then (.returns, s.clear) else hooked_ W rec none typ e tb (does W (.unraisable s.exc (u "Exception ignored in audit hook")) s.clear)))
      (fun h s => r = (match W.try_ (.audit h typ e tb) s with
        | (true, s) => hooked_ W rec (some h) typ e tb s
        | (false, s) => if s.exc.any (W.isA .runtimeError) then (.returns, s.clear) else hooked_ W rec (some h) typ e tb (does W (.unraisable s.exc (u "Exception ignored in audit hook")) s.clear))) ↔
      r = (let (hook, s) : Option O × St O S := match W.look (.sys (u "excepthook")) x with | (.bad, s) => (none, s.clear) | (.missing, s) => (none, s) | (.found h, s) => (some h, s)
        match W.try_ (.audit (hook.getD W.none_) typ e tb) s with
        | (true, s) => hooked_ W rec hook typ e tb s
        | (false, s) => if s.exc.any (W.isA .runtimeError) then (.returns, s.clear) else hooked_ W rec hook typ e tb (does W (.unraisable s.exc (u "Exception ignored in audit hook")) s.clear)) := fun x => by
    rcases W.look (.sys (u "excepthook")) x with ⟨_ | _ | h, s⟩ <;> simp
  have a0 := audited none
  have a1 := fun h => audited (some h)
  simp only [Option.getD_none, Option.getD_some] at a0 a1
  simp only [a0, a1, look]
  by_cases h : n = 0
  · simp only [h, not_true_eq_false, false_imp_iff, and_true, true_imp_iff, ite_false]; exact Iff.rfl
  · simp only [h, not_false_eq_true, false_imp_iff, true_and, true_imp_iff, ite_true]; rfl
end

theorem law : Law fns where
  parse _ _ _ := parse_iff.2 rfl
  handle _ _ := handle_iff.2 rfl
  exit _ _ := exit_iff.2 rfl
  invalid _ _ _ _ := invalid_iff.2 rfl
  traceback _ _ _ _ := traceback_iff.2 rfl
  fileLine _ _ _ _ := fileLine_iff.2 rfl
  message _ _ _ _ _ := message_iff.2 rfl
  print _ _ _ _ := print_iff.2 rfl
  chained _ _ _ _ _ tag _ := (chained_iff (tag := tag)).2 rfl
  seen _ _ _ := seen_iff.2 rfl
  causeContext _ _ _ _ _ := causeContext_iff.2 rfl
  recursive _ _ _ _ _ := recursive_iff.2 rfl
  run _ _ := ⟨rfl, fun _ => rfl⟩
  display _ _ _ un _ _ _ := (display_iff (un := un)).2 rfl
  pyDisplay _ _ un _ _ _ := (pyDisplay_iff (un := un)).2 rfl
  displayExc _ _ _ _ _ := rfl
  pyDisplayExc _ _ _ _ := rfl
  printEx _ _ _ _ := printEx_iff.2 rfl
  pyPrintEx _ _ _ _ := rfl
  print1 _ _ _ := rfl
  pyPrint _ _ _ := rfl

section
variable {F : Fns} (q : Law F) {O S : Type} [DecidableEq O] (W : World O S)
include q
theorem parse_det (code : O) (s : St O S) : F.parse W code s = parse_ W code s := parse_iff.1 (q.parse W code s)
theorem handle_det (s : St O S) : F.handle W s = handle_ W s := by
  apply handle_iff.1; have h := q.handle W s; unfold HandleSays at h ⊢; simpa only [parse_det q, fns] using h
theorem exit_det (s : St O S) : F.exit W s = exit_ W s := by
  apply exit_iff.1; have h := q.exit W s; simpa only [handle_det q] using h
theorem invalid_det (f v : O) (s : St O S) : F.invalid W f v s = invalid_ W f v s := invalid_iff.1 (q.invalid W f v s)
theorem traceback_det (f v : O) (s : St O S) : F.traceback W f v s = traceback_ W f v s := traceback_iff.1 (q.traceback W f v s)
theorem fileLine_det (f v : O) (s : St O S) : F.fileLine W f v s = fileLine_ W f v s := fileLine_iff.1 (q.fileLine W f v s)
theorem message_det (f typ v : O) (s : St O S) : F.message W f typ v s = message_ W f typ v s := message_iff.1 (q.message W f typ v s)
theorem print_det (f v : O) (s : St O S) : F.print W f v s = print_ W f v s := by
  apply print_iff.1; have h := q.print W f v s; unfold PrintSays at h ⊢; simpa only [invalid_det q, traceback_det q, fileLine_det q, message_det q, fns] using h
theorem chained_det (rec : Rec O S) (f v : O) (m t : Str) (s : St O S) : F.chained W rec f v m t s = chained_ W rec f v m t s := chained_iff.1 (q.chained W rec f v m t s)
theorem seen_det (v : O) (s : St O S) : F.seen W v s = seen_ W v s := seen_iff.1 (q.seen W v s)
theorem causeContext_det (rec : Rec O S) (f v : O) (s : St O S) : F.causeContext W rec f v s = causeContext_ W rec f v s := by
  apply causeContext_iff.1; have h := q.causeContext W rec f v s; unfold ChainSays at h ⊢; simpa only [seen_det q, chained_det q, fns] using h
theorem recursive_det (rec : Rec O S) (f v : O) (s : St O S) : F.recursive W rec f v s = recursive_ W rec f v s := by
  apply recursive_iff.1; have h := q.recursive W rec f v s; unfold RecursiveSays at h ⊢; simpa only [print_det q, causeContext_det q, fns] using h
theorem run_det (deep : Rec O S) (n : Nat) (f v : O) (s : St O S) : F.run W deep n f v s = run_ W deep n f v s := by
  have h : F.run W deep n = run_ W deep n := by
    induction n with
    | zero => exact (q.run W deep).1
    | succ n ih => rw [(q.run W deep).2 n, ih]; funext f v s; exact recursive_det q W _ f v s
  rw [h]
theorem display_det (rec : Rec O S) (f : O) (un : Option O) (v : O) (tb : Option O) (s : St O S) : F.display W rec f un v tb s = display_ W rec f un v tb s := display_iff.1 (q.display W rec f un v tb s)
theorem pyDisplay_det (rec : Rec O S) (un : Option O) (v : O) (tb : Option O) (s : St O S) : F.pyDisplay W rec un v tb s = pyDisplay_ W rec un v tb s := by
  apply pyDisplay_iff.1; have h := q.pyDisplay W rec un v tb s; unfold PyDisplaySays at h ⊢; simpa only [display_det q, fns] using h
theorem displayExc_det (rec : Rec O S) (f v : O) (s : St O S) : F.displayExc W rec f v s = displayExc_ W rec f v s := (q.displayExc W rec f v s).trans (display_det q W rec f none v none s)
theorem pyDisplayExc_det (rec : Rec O S) (v : O) (s : St O S) : F.pyDisplayExc W rec v s = pyDisplayExc_ W rec v s := (q.pyDisplayExc W rec v s).trans (pyDisplay_det q W rec none v none s)
theorem hook_same (rec : Rec O S) (hook : Option O) (typ e tb : O) (r) : HookSays F W rec hook typ e tb r = HookSays fns W rec hook typ e tb r := by
  funext s; unfold HookSays; simp only [exit_det q, pyDisplayExc_det q, fns]
theorem printEx_det (rec : Rec O S) (n : Int) (s : St O S) : F.printEx W rec n s = printEx_ W rec n s := by
  apply printEx_iff.1; have h := q.printEx W rec n s; unfold PrintExSays at h ⊢; simpa only [exit_det q, hook_same q, fns] using h
theorem pyPrintEx_det (rec : Rec O S) (n : Int) (s : St O S) : F.pyPrintEx W rec n s = pyPrintEx_ W rec n s := (q.pyPrintEx W rec n s).trans (printEx_det q W rec n s)
theorem print1_det (rec : Rec O S) (s : St O S) : F.print1 W rec s = print1_ W rec s := (q.print1 W rec s).trans (printEx_det q W rec 1 s)
theorem pyPrint_det (rec : Rec O S) (s : St O S) : F.pyPrint W rec s = pyPrint_ W rec s := (q.pyPrint W rec s).trans (pyPrintEx_det q W rec 1 s)
end
end PyLean.CoreLibs.Pex

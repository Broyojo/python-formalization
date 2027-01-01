import PyLean.CoreLibs.Lzo.Laws

/-! The functions of Lzo do what the laws say, and a function that obeys the laws gives the same answers. -/

namespace PyLean.CoreLibs.Lzo
set_option linter.unusedSectionVars false

section
variable {O S : Type}
@[simp] theorem ok_f {s : St O S} {f g} : Ok (false, s) f g ↔ f s := by simp [Ok]
@[simp] theorem ok_t {s : St O S} {f g} : Ok (true, s) f g ↔ g s := by simp [Ok]
@[simp] theorem then_n {A : Type} {s : St O S} {f} {g : A → St O S → Prop} : Then (none, s) f g ↔ f s := by simp [Then]
@[simp] theorem then_s {A : Type} {s : St O S} {a : A} {f g} : Then (some a, s) f g ↔ g a s := by simp [Then]
@[simp] theorem look_b {A : Type} {s : St O S} {f m} {g : A → St O S → Prop} : Look (.bad, s) f m g ↔ f s := by simp [Look]
@[simp] theorem look_m {A : Type} {s : St O S} {f m} {g : A → St O S → Prop} : Look (.missing, s) f m g ↔ m s := by simp [Look]
@[simp] theorem look_f {A : Type} {s : St O S} {a : A} {f m g} : Look (.found a, s) f m g ↔ g a s := by simp [Look]
variable [DecidableEq O] {W : World O S}
theorem makes_iff {t : Str} {s : St O S} {r} : Makes W t s r ↔ r = mk W t s := by
  unfold Makes mk
  rcases W.try_ (.str t) s with ⟨_ | _, s⟩ <;> simp
theorem ends_iff {a : Option (Obj O)} {s : St O S} {r} : Ends W r a s ↔ r = (a, if s.exc.any W.isException then { s with exc := none } else s) := by
  obtain ⟨b, t⟩ := r
  unfold Ends
  by_cases h : s.exc.any W.isException = true <;> simp [h]
theorem fresh_iff {z : Nat → Lz O} {s : St O S} {r} : Fresh W z s r ↔ r = (match W.new s with | (none, s) => some (none, s) | (some i, s) => some (some (z i), { s with active := fun j => if j = i then false else s.active j })) := by
  unfold Fresh
  rcases W.new s with ⟨_ | i, s⟩ <;> simp
theorem listed_iff {l : FromArg O} {a : Option (Attr O)} : Listed W l a ↔ listed W l = some a := by
  unfold Listed listed
  rcases l with _ | x | x
  · simp [eq_comm]
  · simp [eq_comm]
  · rcases h : strOf W x with _ | t
    · simp [h]
    · simp [h, eq_comm]
theorem new_says {frame builtins name fromlist} {s : St O S} : NewSays W frame builtins name fromlist s (new_ W frame builtins name fromlist s) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (rfl | ⟨o, rfl, h⟩)
    · simp [new_]
    · simp [new_, h]
  · rintro h ⟨x, rfl, hx⟩
    have hl : listed W (.other x) = none := by simp [listed, hx]
    rcases h with ⟨y, t, rfl, h⟩ | ⟨z, rfl⟩
    · rcases y with t | z | o
      · simp [new_, hl]
      · simp [strOf] at h
      · simp only [strOf] at h; simp [new_, hl, h]
    · simp [new_, hl]
  · intro c f a h1 h2 hl
    rw [listed_iff] at hl
    have hc : frame.map (·.1) = c := by rcases frame with _ | x; · simp [(h1 rfl).1]
                                        · simp [(h2 x rfl).1]
    have hf : (frame.map (·.2)).getD (-1) = f := by rcases frame with _ | x; · simp [(h1 rfl).2]
                                                    · simp [(h2 x rfl).2]
    refine ⟨?_, ?_⟩
    · rintro x n b rfl hx rfl
      rcases x with t | z | o
      · simp only [strOf, Option.some.injEq] at hx; subst hx
        rw [fresh_iff, new_]; simp only [hc, hf, hl]; rcases W.new s with ⟨_ | _, _⟩ <;> rfl
      · simp [strOf] at hx
      · simp only [strOf] at hx
        rw [fresh_iff, new_]; simp only [hc, hf, hl, hx]; rcases W.new s with ⟨_ | _, _⟩ <;> rfl
    · rintro z t rfl rfl rfl; rw [fresh_iff, new_]; simp only [hc, hf, hl, ite_true]; rcases W.new s with ⟨_ | _, _⟩ <;> rfl
theorem loaded_iff {name attr : Str} {s : St O S} {r} : LoadedSays W name attr s r ↔ r = loaded_ W name attr s := by
  unfold LoadedSays loaded_
  rcases h0 : W.modules s.out with _ | ms
  · simp
  rcases h1 : W.get (.item ms name) s with ⟨_ | _ | m, s1⟩
  · simp [h1, ends_iff]
  · simp [h1, ends_iff]
  by_cases h2 : W.isModule m s1.out = true
  · have key : ∀ (x : Option (Obj O)) (v : St O S), (let i := W.num (.isInitializing x) v
        (i.1 ≠ 0 → Ends W r none i.2) ∧ (i.1 = 0 → (W.modules i.2.out ≠ some ms → Ends W r none i.2) ∧ (W.modules i.2.out = some ms → Look (W.get (.item ms name) i.2) (Ends W r none) (Ends W r none) fun c s =>
          (c ≠ m → Ends W r none s) ∧ (c = m → Look (W.get (.dictItem (W.dict m) attr) s) (Ends W r none) (Ends W r none) fun a s => (∀ z, a = .lazy z → Ends W r none s) ∧ ((∀ z, a ≠ .lazy z) → Ends W r (some a) s))))) ↔
        r = (let done (a : Option (Obj O)) (s : St O S) : R O S (Obj O) := (a, if s.exc.any W.isException then { s with exc := none } else s)
          let i := W.num (.isInitializing x) v
          if i.1 ≠ 0 then done none i.2 else
          if W.modules i.2.out ≠ some ms then done none i.2 else match W.get (.item ms name) i.2 with
          | (.found c, s) => if c ≠ m then done none s else match W.get (.dictItem (W.dict m) attr) s with
            | (.found (.lazy _), s) => done none s
            | (.found a, s) => done (some a) s
            | (_, s) => done none s
          | (_, s) => done none s) := by
      intro x v
      rcases h4 : W.num (.isInitializing x) v with ⟨i, s3⟩
      by_cases h5 : i = 0
      · by_cases h6 : W.modules s3.out = some ms
        · rcases h7 : W.get (.item ms name) s3 with ⟨_ | _ | c, s4⟩
          · simp [h5, h6, h7, ends_iff]
          · simp [h5, h6, h7, ends_iff]
          · by_cases h8 : c = m
            · rcases h9 : W.get (.dictItem (W.dict m) attr) s4 with ⟨_ | _ | (a | a | a), s5⟩ <;> simp [h5, h6, h7, h8, h9, ends_iff]
            · simp [h5, h6, h7, h8, ends_iff]
        · simp [h5, h6, ends_iff]
      · simp [h5, ends_iff]
    rcases h3 : W.get (.attr m (u "__spec__")) s1 with ⟨_ | _ | x, s2⟩
    · simp [h1, h2, h3, ends_iff]
    · simp only [reduceCtorEq, false_imp_iff, true_and, Option.some.injEq, forall_eq', h1, h2, h3, look_f, look_m, Bool.true_eq_false, ite_false, true_imp_iff]
      exact key none s2
    · simp only [reduceCtorEq, false_imp_iff, true_and, Option.some.injEq, forall_eq', h1, h2, h3, look_f, Bool.true_eq_false, ite_false, true_imp_iff]
      exact key (some x) s2
  · simp [h1, h2, ends_iff]
theorem lazyFrom_iff {frame} {z : Lz O} {name : Str} {s : St O S} {r} : LazyFromSays fns W frame z name s r ↔ r = lazyFrom_ W frame z name s := by
  unfold LazyFromSays lazyFrom_
  rcases z with ⟨i, b, n, a, c, f⟩ | ⟨i, z, a, c, f⟩
  · rcases a with _ | (t | ⟨o, _ | k⟩)
    · simp [isTuple, fns]
    · simp [isTuple, fns]
    · simp [isTuple, fns]
    · have red : ∀ (P : Nat → O → Str → O → Nat → Option O → Int → Prop), (∀ i' b' n' o' k' c' f', Lz.root i b n (some (.tuple o (k + 1))) c f = .root i' b' n' (some (.tuple o' (k' + 1))) c' f' → P i' b' n' o' k' c' f') ↔ P i b n o k c f := by
        intro P; constructor
        · intro q; exact q _ _ _ _ _ _ _ rfl
        · intro q i' b' n' o' k' c' f' e; injection e with e1 e2 e3 e4 e5 e6; injection e4 with e4; injection e4 with e7 e8; injection e8 with e8
          subst e1 e2 e3 e5 e6 e7 e8; exact q
      have no : ¬∀ i' b' n' o' k' c' f', Lz.root i b n (some (.tuple o (k + 1))) c f ≠ .root i' b' n' (some (.tuple o' (k' + 1))) c' f' := fun q => q _ _ _ _ _ _ _ rfl
      dsimp only
      rw [red, and_iff_left (fun q => absurd q no)]
      rcases h : loaded_ W n name s with ⟨_ | x, s1⟩
      · by_cases h2 : s1.exc = none <;> simp [isTuple, fns, h, h2]
      · simp [isTuple, fns, h]
  · simp [fns]
theorem top_unique {n t rest : Str} (h : n = t ++ 46 :: rest) (h2 : 46 ∉ t) : top n = t := by
  unfold top
  subst h
  rw [List.takeWhile_append_of_pos]
  · simp
  · intro x hx; simp only [ne_eq, decide_not, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]; rintro rfl; exact h2 hx
theorem top_split {n : Str} (h : 46 ∈ n) : ∃ rest, n = top n ++ 46 :: rest ∧ 46 ∉ top n := by
  unfold top
  induction n with
  | nil => simp at h
  | cons x l ih =>
    by_cases e : x = 46
    · subst e; exact ⟨l, by simp, by simp⟩
    · obtain ⟨rest, h1, h2⟩ := ih (by simpa [Ne.symm e] using h)
      refine ⟨rest, ?_, ?_⟩
      · rw [List.takeWhile_cons_of_pos (by simpa using e), List.cons_append, ← h1]
      · rw [List.takeWhile_cons_of_pos (by simpa using e)]
        intro q; rcases List.mem_cons.1 q with q | q
        · exact e q.symm
        · exact h2 q
theorem path_iff {z : Lz O} {s : St O S} {r} : PathSays fns W z s r ↔ r = path_ W z s := by
  rcases z with ⟨i, b, n, a, c, f⟩ | ⟨i, z, a, c, f⟩
  · unfold PathSays path_
    by_cases h : named a = true
    · simp [h]
    · rcases h1 : W.try_ (.find n) s with ⟨_ | _, s1⟩
      · simp [h, h1]
      · by_cases h2 : 46 ∈ n
        · obtain ⟨rest, h3, h4⟩ := top_split h2
          simp only [h, h1, h2, ok_t, not_true, false_imp_iff, true_and, Bool.false_eq_true, ite_true, ite_false, true_imp_iff]
          constructor
          · intro q; exact makes_iff.1 (q _ rest h3 h4)
          · rintro q top rest' e1 e2; rw [makes_iff, ← top_unique e1 e2]; exact q
        · simp only [h, h1, h2, ok_t, not_false_iff, true_imp_iff, Bool.false_eq_true, ite_false, false_imp_iff, true_and]
          constructor
          · intro q; exact q.1
          · intro q; refine ⟨q, ?_⟩; rintro top rest e; exact absurd (by rw [e]; simp) h2
  · unfold PathSays path_
    rcases h1 : W.try_ (.enter (u " while getting the name of a lazy import")) s with ⟨_ | _, s1⟩
    · simp [h1]
    · rcases h2 : path_ W z s1 with ⟨_ | b, s2⟩
      · simp [h1, fns, h2]
      · simp only [h1, ok_t, fns, h2, then_s, makes_iff]
theorem name_iff {z : Lz O} {s : St O S} {r} : NameSays fns W z s r ↔ r = name_ W z s := by
  rcases z with ⟨i, b, n, a, c, f⟩ | ⟨i, z, a, c, f⟩
  · unfold NameSays name_
    by_cases h : named a = true <;> simp [h, makes_iff]
  · simp [NameSays, name_, fns]
theorem repr_says {z : Lz O} {s : St O S} {r} : (Then (name_ W z s) (fun u => r = (none, u)) fun n v => Makes W (u "<lazy_import '" ++ n ++ u "'>") v r) ↔ r = repr_ W z s := by
  unfold repr_
  rcases name_ W z s with ⟨_ | n, s1⟩ <;> simp [makes_iff]
theorem getattro_says {z : Lz O} {name : Obj O} {s : St O S} {r} : (Then (W.call (.generic z name) s) (fun v => (v.exc ≠ none → r = (none, v)) ∧ (v.exc = none → Then (name_ W z v) (fun v => r = (none, v)) fun n v =>
    Then (W.repr name v) (fun v => r = (none, v)) fun q v => r = (none, W.eff (.error .attributeError (u "cannot access attribute " ++ q ++ u " on unresolved lazy import " ++ W.reprStr n)) v))) fun x v => r = (some x, v)) ↔ r = getattro_ W z name s := by
  unfold getattro_
  rcases W.call (.generic z name) s with ⟨_ | x, s1⟩
  · by_cases h : s1.exc = none
    · rcases h1 : name_ W z s1 with ⟨_ | n, s2⟩
      · simp [h, h1]
      · rcases h2 : W.repr name s2 with ⟨_ | q, s3⟩ <;> simp [h, h1, h2]
    · simp [h]
  · simp
omit [DecidableEq O] in
theorem resolving_says {z : Lz O} {s : St O S} {r} : (((∃ l, s.resolving = some l ∧ z.id ∈ l) → r = 1) ∧ ((∀ l, s.resolving = some l → z.id ∉ l) → r = 0)) ↔ r = isResolving_ z s := by
  unfold isResolving_
  rcases s.resolving with _ | l
  · simp
  · by_cases h : z.id ∈ l <;> simp [h]
omit [DecidableEq O] in
theorem active_says {z : Lz O} {s : St O S} {r} : ((s.active z.id = true → r = 1) ∧ (s.active z.id = false → r = 0)) ↔ r = isActive_ z s := by
  unfold isActive_
  rcases s.active z.id <;> simp
omit [DecidableEq O] in
theorem result_other {load : Load O S} {o : Obj O} {s : St O S} (h : ∀ z, o ≠ .lazy z) : result_ load (some o) s = (some o, s) := by
  rcases o with a | z | a
  · rfl
  · exact absurd rfl (h z)
  · rfl
theorem replay_says {load : Load O S} {mod : Obj O} (i : Nat) {z : Lz O} {a : Str} (c : Option O) (f : Int) {s : St O S} {r} : (Ok (W.try_ (.enter (u " while resolving a lazy import")) s) (fun s => r = (none, s)) fun s => Then (replay_ W load mod z s) (fun s => r = (none, W.eff .leave s)) fun o s => r = result_ load (W.call (.importFrom o a) (W.eff .leave s)).1 (W.call (.importFrom o a) (W.eff .leave s)).2) ↔ r = replay_ W load mod (.proj i z a c f) s := by
  rw [replay_]
  rcases W.try_ (.enter (u " while resolving a lazy import")) s with ⟨_ | _, s1⟩
  · simp
  · rcases h : replay_ W load mod z s1 with ⟨_ | o, s2⟩ <;> simp [h]
theorem cause_iff {z : Lz O} {s r : St O S} : CauseSays fns W z s r ↔ r = cause_ W z s := by
  unfold CauseSays cause_
  rcases h1 : s.exc with _ | e
  · simp
  rcases h2 : z.code with _ | c
  · simp
  by_cases h3 : z.offset < 0
  · have : ¬0 ≤ z.offset := by omega
    simp [h3, this]
  have h3' : 0 ≤ z.offset := by omega
  simp only [h3, h3', fns, reduceCtorEq, false_or, or_self, false_imp_iff, true_and, Option.some.injEq, ite_false]
  have red : ∀ (P : O → O → Prop), (∀ e' c', e = e' → c = c' → 0 ≤ z.offset → P e' c') ↔ P e c := by
    intro P; constructor
    · intro q; exact q e c rfl rfl h3'
    · rintro q _ _ rfl rfl _; exact q
  have red' : ∀ (P : O → O → Prop), (∀ e' c', e = e' → c = c' → True → P e' c') ↔ P e c := by
    intro P; constructor
    · intro q; exact q e c rfl rfl trivial
    · rintro q _ _ rfl rfl _; exact q
  rw [red']
  rcases h4 : name_ W z { s with exc := none } with ⟨_ | n, s1⟩
  · simp
  rcases h5 : W.try_ (.utf8 (W.fileOf c)) s1 with ⟨_ | _, s2⟩
  · simp [h5]
  rcases h6 : W.try_ (.utf8 (W.funcOf c)) s2 with ⟨_ | _, s3⟩
  · simp [h5, h6]
  by_cases h7 : W.chained e s3.out = true
  · simp only [then_s, h5, h6, ok_t, h7, ite_true, true_imp_iff, Bool.true_eq_false, false_imp_iff, and_true, mk]
    generalize u "lazy import of '" ++ n ++ u "' declared in " ++ cstr (W.funcOf c) ++ u " at " ++ cstr (W.fileOf c) ++ u ":" ++ dec (W.line c z.offset) = t
    rcases h8 : W.try_ (.str t) s3 with ⟨_ | _, s4⟩
    · simp
    rcases h9 : W.get (.attr (.other e) (u "__notes__")) s4 with ⟨_ | _ | l, s5⟩
    · simp [h9]
    · simp [h9]
    · by_cases h10 : (W.num (.notesContain l t) s5).1 = 0 <;> simp [h9, h10]
  · have h7' : W.chained e s3.out = false := by simpa using h7
    simp only [then_s, h5, h6, ok_t, h7', ite_false, false_imp_iff, true_and, mk, Bool.false_eq_true, true_imp_iff]
    generalize u "lazy import of '" ++ n ++ u "' raised an exception during resolution" = t
    rcases h8 : W.try_ (.str t) s3 with ⟨_ | _, s4⟩
    · simp
    rcases h9 : W.call (.importError t) s4 with ⟨_ | (x | x | x), s5⟩ <;> simp [h9]
theorem walk_iff {n : Str} {k : Bool → Bool → St O S → Prop} {l : List Nat} {s : St O S} : Walk fns W n k l s ↔ k (walk_ W n l s).1.1 (walk_ W n l s).1.2 (walk_ W n l s).2 := by
  induction l generalizing s with
  | nil => simp [Walk, walk_]
  | cons i l ih =>
    unfold Walk walk_ mk
    rcases h1 : W.try_ (.str (n.take i)) s with ⟨_ | _, s1⟩
    · simp
    rcases h2 : loaded_ W (n.take i) (u "__name__") s1 with ⟨_ | c, s2⟩
    · simp [fns, h2]
    rcases h3 : loaded_ W (n.take i) (u "__path__") s2 with ⟨_ | p, s3⟩
    · simp [fns, h2, h3]
    · by_cases h4 : same W c (n.take i) = true
      · rcases h5 : W.try_ (.find n) s3 with ⟨_ | _, s4⟩
        · simp [fns, h2, h3, h4, h5]
        · have := @ih s4
          simp only [fns] at this
          simp [fns, h2, h3, h4, h5, this]
      · simp [fns, h2, h3, h4]
theorem short_iff {n : Str} {s : St O S} {null : St O S → Prop} {k : Str → St O S → Prop} : Short fns W n s null k ↔ match short_ W n s with | (none, s) => null s | (some n, s) => k n s := by
  unfold Short short_
  rcases h1 : W.try_ (.find n) s with ⟨_ | _, s1⟩
  · simp
  by_cases h2 : 46 ∈ n
  · simp only [ok_t, h2, not_true, false_imp_iff, true_and, true_imp_iff, ite_false, walk_iff]
    rcases walk_ W n (dots n) s1 with ⟨⟨a, b⟩, s2⟩
    rcases h3 : loaded_ W n (u "__name__") s2 with ⟨x, s3⟩
    by_cases h4 : s3.exc = none
    · by_cases h5 : a = true ∧ (b = false ∨ x = none)
      · rcases h6 : W.try_ (.str (top n)) s3 with ⟨_ | _, s4⟩
        · by_cases h7 : s4.exc = none <;> simp [fns, h3, h4, h5, mk, h6, h7]
        · by_cases h7 : s4.exc = none <;> simp [fns, h3, h4, h5, mk, h6, h7]
      · simp only [fns, h3, h4, h5, ne_eq, not_true, false_imp_iff, true_and, true_imp_iff, not_false_iff, and_false, ite_false]
    · simp [fns, h3, h4]
  · simp [h2]
theorem finish_iff {z : Lz O} {held : Bool} {o : Option (Obj O)} {s : St O S} {k : Option (Obj O) → St O S → Prop} : Finish fns W z held o s k ↔ k (done_ W z held o s).1 (done_ W z held o s).2 := by
  unfold Finish done_
  have drop : ∀ (o : Option (Obj O)) (s : St O S), ((held = false → k o (W.eff .leave s)) ∧ (held = true → Ok (W.try_ (.discard z.id) s) (fun s => k none (W.eff .leave s)) fun s => k o (W.eff .leave { s with resolving := without z.id s.resolving }))) ↔
      let t : R O S (Obj O) := if held = false then (o, s) else match W.try_ (.discard z.id) s with
        | (false, s) => (none, s)
        | (true, s) => (o, { s with resolving := without z.id s.resolving })
      k t.1 (W.eff .leave t.2) := by
    intro o s
    cases held
    · simp
    · rcases W.try_ (.discard z.id) s with ⟨_ | _, s1⟩ <;> simp
  simp only [drop]
  rcases o with _ | v
  · simp [fns]; exact Iff.rfl
  · rcases h1 : path_ W z s with ⟨_ | p, s1⟩
    · simp [fns, h1]; exact Iff.rfl
    · by_cases h2 : (W.num (.discardLazy p) s1).1 < 0
      · have h2' : ¬0 ≤ (W.num (.discardLazy p) s1).1 := by omega
        simp [fns, h1, h2, h2']; exact Iff.rfl
      · have h2' : 0 ≤ (W.num (.discardLazy p) s1).1 := by omega
        simp [fns, h1, h2, h2']; exact Iff.rfl
theorem second_iff {load : Load O S} {z : Lz O} {want : Bool} {f : Obj O} {o : Option (Obj O)} {s : St O S} {k : Option (Obj O) → Option (Obj O) → St O S → Prop} :
    Second fns W load z want f k o s ↔ k (second_ W load z want f o s).1.1 (second_ W load z want f o s).1.2 (second_ W load z want f o s).2 := by
  unfold Second second_
  simp only [fns]
  rcases result_ load o s with ⟨_ | x, s1⟩
  · simp
  · by_cases q : want = true ∧ W.isModule x s1.out = true ∧ W.isDefault f s1.out = true
    · simp only [then_s, q, and_self, true_imp_iff, not_true, false_imp_iff, and_true, ite_true]
      by_cases h : z.first = none <;> simp [h]
    · simp only [then_s, q, true_imp_iff, not_false_iff, false_imp_iff, true_and, ite_false]
      by_cases h : z.first = none <;> simp [h]
theorem fetch_iff {load : Load O S} {z : Lz O} {want : Bool} {f : Obj O} {g : Option O} {fl : From O} {n : Str} {s : St O S} {k : Option (Obj O) → Option (Obj O) → St O S → Prop} :
    Fetch fns W load z want f g fl n s k ↔ k (fetch_ W load z want f g fl n s).1.1 (fetch_ W load z want f g fl n s).1.2 (fetch_ W load z want f g fl n s).2 := by
  unfold Fetch fetch_
  simp only [second_iff]
  rcases W.call (.import_ f g n fl) s with ⟨_ | o, s1⟩
  · simp [second_iff]
  by_cases h2 : n = z.rootName
  · subst h2
    by_cases h3 : W.isDefault f s1.out = true
    · by_cases h4 : (W.num (.clearSub z.rootName) s1).1 < 0
      · have h4' : ¬0 ≤ (W.num (.clearSub z.rootName) s1).1 := by omega
        simp [second_iff, h3, h4, h4']
      · have h4' : 0 ≤ (W.num (.clearSub z.rootName) s1).1 := by omega
        simp [second_iff, h3, h4, h4']
    · simp [second_iff, h3]
  · simp only [then_s, ne_eq, h2, not_false_iff, true_imp_iff, false_imp_iff, and_true, ite_true, forall_eq]
    by_cases h3 : W.isExactModule o s1.out = true
    · simp only [h3, Bool.true_eq_false, false_imp_iff, true_and, true_imp_iff, ite_false]
      generalize W.num (.contains (W.dict o) (u "__path__")) _ = p
      rcases Int.lt_trichotomy p.1 0 with h4 | h4 | h4
      · have a : ¬p.1 = 0 := by omega
        have b : ¬0 < p.1 := by omega
        simp only [h4, a, b, true_imp_iff, false_imp_iff, and_true, ite_true]
      · simp [second_iff, h4, again_]
      · have a : ¬p.1 < 0 := by omega
        have b : ¬p.1 = 0 := by omega
        simp only [h4, a, b, true_imp_iff, false_imp_iff, true_and, ite_false]
    · simp [second_iff, h3, again_]
theorem failed_iff {z : Lz O} {held : Bool} {s : St O S} {r} : Failed fns W z held r s ↔ r = fails_ W z held s := by
  unfold Failed fails_; rw [finish_iff]
theorem import_iff {load : Load O S} {z : Lz O} {want : Bool} {fl : From O} {s : St O S} {r} : Import fns W load z want r fl s ↔ r = import_ W load z want fl s := by
  unfold Import import_
  rcases W.get (.item z.builtins (u "__import__")) s with ⟨_ | _ | f, s1⟩
  · simp [failed_iff]
  · simp [failed_iff]
  · simp only [look_f, short_iff, failed_iff, fetch_iff, finish_iff]
    by_cases h : z.first = none ∧ noNames z.rootAttr = true ∧ W.isDefault f s1.out = true ∧ z.builtins = W.interpBuiltins s1.out
    · rw [ite_eq_left h]
      simp only [h, not_true, false_imp_iff, and_true, true_imp_iff, and_self]
      rcases short_ W z.rootName s1 with ⟨_ | n, s2⟩ <;> exact Iff.rfl
    · rw [ite_eq_right h]
      simp only [h, not_false_iff, false_imp_iff, true_and, true_imp_iff]
theorem run_iff {load : Load O S} {z : Lz O} {want : Bool} {s : St O S} {r} : Run fns W load z want r s ↔ r = run_ W load z want s := by
  unfold Run run_
  rcases W.try_ (.setAdd z.id) s with ⟨_ | _, s1⟩
  · simp [failed_iff]
  · simp only [ok_t, failed_iff, import_iff]
    generalize ({ s1 with resolving := s1.resolving.map (z.id :: ·) } : St O S) = s2
    rcases z.first with _ | a
    · rcases z.rootAttr with _ | x <;> simp
    · rcases h : isTuple z.rootAttr
      · rcases z.rootAttr with _ | x <;> simp
      · rcases h2 : W.try_ (.tuple a) s2 with ⟨_ | _, s3⟩ <;> simp [h2, failed_iff, import_iff]
theorem resolve_iff {load : Load O S} {z : Lz O} {want : Bool} {s : St O S} {r} : ResolveSays fns W load z want s r ↔ r = resolve_ W load z want s := by
  unfold ResolveSays resolve_
  simp only [fns]
  by_cases h : isResolving_ z s = 0
  · simp only [h, ne_eq, not_true, false_imp_iff, true_and, true_imp_iff, ite_false]
    rcases W.try_ (.enter (u " while resolving a lazy import")) s with ⟨_ | _, s1⟩
    · simp
    · by_cases h2 : s1.resolving = none
      · rcases h3 : W.try_ .newSet s1 with ⟨_ | _, s2⟩
        · simp only [ok_t, h2, h3, ok_f, not_true, false_imp_iff, true_and, true_imp_iff, ite_true]; exact failed_iff
        · simp only [ok_t, h2, h3, not_true, false_imp_iff, true_and, true_imp_iff, ite_true]; exact run_iff
      · simp only [ok_t, h2, not_false_iff, true_imp_iff, false_imp_iff, and_true, ite_false]; exact run_iff
  · simp only [h, ne_eq, not_false_iff, true_imp_iff, false_imp_iff, and_true, ite_true]
    rcases name_ W z s with ⟨_ | n, s1⟩
    · simp
    · simp only [then_s]
      rcases W.try_ (.str (u "cannot import name " ++ W.reprStr n ++ u " (most likely due to a circular import)")) s1 with ⟨_ | _, s2⟩ <;> simp
theorem chain_iff {n : Str} {null : St O S → Prop} {k : Lz O → St O S → Prop} {l : List (Nat × Nat)} {z : Lz O} {s : St O S} :
    Chain fns W n null k l z s ↔ match chain_ W z n l s with | (none, s) => null s | (some z, s) => k z s := by
  induction l generalizing z s with
  | nil => simp [Chain, chain_]
  | cons p l ih =>
    obtain ⟨a, b⟩ := p
    unfold Chain chain_ mk
    rcases W.try_ (.find n) s with ⟨_ | _, s1⟩
    · simp
    rcases h : W.try_ (.str ((n.take b).drop a)) s1 with ⟨_ | _, s2⟩
    · simp [h]
    have made : ∃ c, new_ W none none (some (.lazy z)) (.attr (.str ((n.take b).drop a))) s2 = some c := by
      unfold new_; rcases W.new s2 with ⟨_ | i, s3⟩ <;> exact ⟨_, rfl⟩
    obtain ⟨⟨c, s3⟩, hc⟩ := made
    rcases c with _ | c
    · simp [fns, h, hc]
    · have := @ih c s3
      simp only [fns] at this
      simp [fns, h, hc, this]
theorem child1_iff {load : Load O S} {b : O} {c : Option O} {f : Int} {n : Str} {s : St O S} {k : Option (Obj O) → St O S → Prop} : Child1 fns W load b c f n s k ↔ k (child1_ W load b c f n s).1 (child1_ W load b c f n s).2 := by
  unfold Child1 child1_
  have made : ∃ c, new_ W none (some b) (some (.str n)) .null s = some c := by
    unfold new_; rcases W.new s with ⟨_ | i, s3⟩ <;> exact ⟨_, rfl⟩
  obtain ⟨⟨z, s1⟩, hz⟩ := made
  simp only [fns, hz, Option.some.injEq, forall_eq']
  rcases h : W.try_ (.find n) s1 with ⟨_ | _, s2⟩
  · simp
  rcases z with _ | z
  · simp
  · have := @chain_iff O S _ W n (k none) (fun z s => k (load (z.at c f) s).1 (load (z.at c f) s).2) (parts n) z s2
    simp only [fns] at this
    simp only [ok_t, reduceCtorEq, false_imp_iff, true_and, Option.some.injEq, forall_eq', this]
    rcases chain_ W z n (parts n) s2 with ⟨_ | q, s3⟩ <;> exact Iff.rfl
theorem child_iff {load : Load O S} {b : O} {src : Str} {c : Option O} {f : Int} {n : Str} {s : St O S} {r} : ChildSays fns W load b src c f n s r ↔ r = child_ W load b src c f n s := by
  unfold ChildSays child_
  rw [child1_iff]
  rcases child1_ W load b c f n s with ⟨_ | x, s1⟩
  · simp
  · simp only [reduceCtorEq, false_imp_iff, true_and, Option.some.injEq, forall_eq', child1_iff]
    by_cases h : W.isModule x s1.out = true
    · by_cases h2 : src = n
      · simp [h, h2]
      · by_cases h3 : (W.num (.contains (W.dict x) (u "__path__")) s1).1 = 0 <;> simp [h, h2, h3]
    · simp [h]
theorem first_none {z : Lz O} : z.first = none ↔ ∃ i b n a c f, z = .root i b n a c f := by
  rcases z with ⟨i, b, n, a, c, f⟩ | ⟨i, z, a, c, f⟩
  · simp [Lz.first]
  · simp [Lz.first]
theorem last_unique {n parent last : Str} (h : n = parent ++ 46 :: last) (h2 : 46 ∉ last) : lastPart n = last ∧ n.take (n.length - last.length - 1) = parent := by
  have e : top n.reverse = last.reverse := top_unique (rest := parent.reverse) (by simp [h]) (by simpa using h2)
  refine ⟨by unfold lastPart; rw [e, List.reverse_reverse], ?_⟩
  subst h
  rw [show (parent ++ 46 :: last).length - last.length - 1 = parent.length by simp; omega, List.take_left]
theorem last_split {n : Str} (h : 46 ∈ n) : ∃ parent, n = parent ++ 46 :: lastPart n ∧ 46 ∉ lastPart n := by
  unfold lastPart
  obtain ⟨rest, h1, h2⟩ := top_split (n := n.reverse) (by simpa using h)
  refine ⟨rest.reverse, ?_, by simpa using h2⟩
  have := congrArg List.reverse h1
  simpa using this
theorem replace_iff {z : Lz O} {name : Str} {space : O} {child value : Obj O} {s : St O S} {r} : ReplaceSays W z name space child value s r ↔ r = replace_ W z name space child value s := by
  rcases z with ⟨i, b, n, a, c, f⟩ | ⟨i, z, a, c, f⟩
  · simp [ReplaceSays, replace_, Lz.first]
  unfold ReplaceSays replace_ mk
  generalize hz : Lz.proj i z a c f = q
  have hf : q.first ≠ none := by subst hz; simp [Lz.first]
  subst hz
  simp only [hf, false_imp_iff, true_and, ne_eq, not_false_iff, true_imp_iff]
  generalize (Lz.proj i z a c f).rootName = n
  rcases W.try_ (.find n) s with ⟨_ | _, s1⟩
  · simp
  by_cases h : 46 ∈ n
  · obtain ⟨parent, h1, h2⟩ := last_split h
    generalize hl : lastPart n = last at h1 h2
    have red : ∀ (P : Str → Str → Prop), (∀ p l, n = p ++ 46 :: l → 46 ∉ l → P p l) ↔ P parent last := by
      intro P; constructor
      · intro q; exact q _ _ h1 h2
      · intro q p l e1 e2
        obtain ⟨a1, a2⟩ := last_unique e1 e2
        obtain ⟨b1, b2⟩ := last_unique h1 h2
        have e : l = last := by rw [← a1, hl]
        subst e; rw [← a2, b2]; exact q
    have hp : n.take (n.length - last.length - 1) = parent := (last_unique h1 h2).2
    simp only [ok_t, h, not_true, false_imp_iff, true_and, red, ite_false, hl, hp]
    by_cases h3 : last.length = name.length
    · rcases h4 : W.try_ (.tail n) s1 with ⟨_ | _, s2⟩
      · simp [h3]
      by_cases h5 : last = name
      · rcases h6 : W.try_ (.str parent) s2 with ⟨_ | _, s3⟩
        · simp [h5, h6]
        rcases h7 : W.modules s3.out with _ | ms
        · simp [h5, h6, h7]
        rcases h8 : W.get (.item ms parent) s3 with ⟨_ | _ | p, s4⟩
        · simp [h5, h6, h7, h8]
        · simp [h5, h6, h7, h8]
        · by_cases h9 : W.isModule p s4.out = true ∧ W.dict p = space
          · simp [h5, h6, h7, h8, h9]
          · have h9' : W.isModule p s4.out = true → ¬W.dict p = space := fun a b => h9 ⟨a, b⟩
            simp only [ok_t, h4, h3, h5, h6, h7, h8, h9]; simp [h8]; exact ⟨fun q => q.2 h9', fun e => ⟨fun a b => absurd b (h9' a), fun _ => e⟩⟩
      · simp [h3, h5]
    · simp [h3]
  · have no : ∀ p l, n ≠ p ++ 46 :: l := by rintro p l e; exact h (by rw [e]; simp)
    simp [h, no]
theorem reify_iff {load : Load O S} {z : Lz O} {name : Str} {space : O} {s : St O S} {r} : ReifySays fns W load z name space s r ↔ r = reify_ W load z name space s := by
  unfold ReifySays reify_
  simp only [fns]
  rcases resolve_ W load z true s with ⟨⟨_ | x, m⟩, s1⟩
  · simp
  have ends : ∀ (c : Int × St O S), ((c.1 < 0 → r = (none, c.2)) ∧ (0 ≤ c.1 → r = (some x, c.2))) ↔ r = ((if c.1 < 0 then none else some x), c.2) := by
    intro c
    by_cases h : c.1 < 0
    · have h' : ¬0 ≤ c.1 := by omega
      simp [h, h']
    · have h' : 0 ≤ c.1 := by omega
      simp [h, h']
  simp only [ends, reduceCtorEq, false_imp_iff, true_and, Option.some.injEq, forall_eq']
  rcases h : W.space space
  · rcases m with _ | m
    · simp
    · by_cases h2 : (W.num (.replaceIf space name (.lazy z) x) s1).1 = 0 <;> simp [h2]
  · simp
  · rcases h2 : W.get (.item space name) s1 with ⟨_ | _ | c, s2⟩
    · simp [h2]
    · simp [h2]
    · by_cases h3 : c = .lazy z <;> simp [h2, h3]
end

theorem law : Law fns where
  new W frame builtins name fromlist s := new_says
  loaded W name attr s := loaded_iff.2 rfl
  lazyFrom W frame z name s := lazyFrom_iff.2 rfl
  path W z s := path_iff.2 rfl
  name W z s := name_iff.2 rfl
  repr W z s := repr_says.2 rfl
  getattro W z name s := getattro_says.2 rfl
  isResolving z s := resolving_says.2 rfl
  isActive z s := active_says.2 rfl
  result load s := ⟨rfl, fun _ => rfl, fun _ h => result_other h⟩
  replay W load mod s := ⟨fun _ _ _ _ _ _ => rfl, fun i _ _ c f => (replay_says i c f).2 rfl⟩
  cause W z s := cause_iff.2 rfl
  resolve W load z want s := resolve_iff.2 rfl
  load W deep z s := ⟨rfl, fun _ => rfl⟩
  method load z args s := rfl
  child W load b src c f n s := child_iff.2 rfl
  replace W z name space child value s := replace_iff.2 rfl
  reify W load z name space s := reify_iff.2 rfl

section
variable {F : Fns} (q : Law F) {O S : Type} [DecidableEq O] (W : World O S)
include q
/-- For the arguments that the assertions allow -/
theorem new_det (frame : Option (O × Int)) (builtins : Option O) (name : Option (Obj O)) (fromlist : FromArg O) (s : St O S) (h : new_ W frame builtins name fromlist s ≠ none) : F.new W frame builtins name fromlist s = new_ W frame builtins name fromlist s := by
  have p := q.new W frame builtins name fromlist s
  have p' : NewSays W frame builtins name fromlist s (new_ W frame builtins name fromlist s) := new_says
  obtain ⟨a, b, c⟩ := p
  obtain ⟨a', b', c'⟩ := p'
  have hn : ∀ l, listed W fromlist = none → (∃ x t, name = some x ∧ strOf W x = some t) ∨ (∃ z, name = some (.lazy z)) → l = new_ W frame builtins name fromlist s → F.new W frame builtins name fromlist s = l := by
    intro l h1 h2 h3
    have h4 : ∃ x, fromlist = .other x ∧ strOf W x = none := by
      rcases fromlist with _ | x | x
      · simp [listed] at h1
      · simp [listed] at h1
      · exact ⟨x, rfl, by simpa [listed] using h1⟩
    rw [h3, b h2 h4, b' h2 h4]
  have hy : ∀ l, listed W fromlist = some l → _ := fun l h1 => c (frame.map (·.1)) ((frame.map (·.2)).getD (-1)) l (by rintro rfl; exact ⟨rfl, rfl⟩) (by rintro x rfl; exact ⟨rfl, rfl⟩) (listed_iff.2 h1)
  have hy' : ∀ l, listed W fromlist = some l → _ := fun l h1 => c' (frame.map (·.1)) ((frame.map (·.2)).getD (-1)) l (by rintro rfl; exact ⟨rfl, rfl⟩) (by rintro x rfl; exact ⟨rfl, rfl⟩) (listed_iff.2 h1)
  have str : ∀ x t, name = some x → strOf W x = some t → F.new W frame builtins name fromlist s = new_ W frame builtins name fromlist s := by
    intro x t h1 h2
    rcases hl : listed W fromlist with _ | l
    · exact hn _ hl (.inl ⟨x, t, h1, h2⟩) rfl
    · rcases hb : builtins with _ | y
      · subst h1 hb
        exfalso; apply h
        rcases x with t' | z | o
        · simp [new_, hl]
        · simp [strOf] at h2
        · simp only [strOf] at h2; simp [new_, hl, h2]
      · rw [← hb, fresh_iff.1 ((hy l hl).1 x t y h1 h2 hb), fresh_iff.1 ((hy' l hl).1 x t y h1 h2 hb)]
  rcases name with _ | (t | z | o)
  · rw [a (.inl rfl), a' (.inl rfl)]
  · exact str _ t rfl rfl
  · rcases hl : listed W fromlist with _ | (_ | (t | _))
    · exact hn _ hl (.inr ⟨z, rfl⟩) rfl
    · exact absurd (by simp [new_, hl]) h
    · rcases hb : builtins with _ | y
      · rw [← hb, fresh_iff.1 ((hy _ hl).2 z t rfl hb rfl), fresh_iff.1 ((hy' _ hl).2 z t rfl hb rfl)]
      · exact absurd (by simp [new_, hl, hb]) h
    · exact absurd (by simp [new_, hl]) h
  · rcases ho : W.textOf o with _ | t
    · rw [a (.inr ⟨o, rfl, ho⟩), a' (.inr ⟨o, rfl, ho⟩)]
    · exact str _ t rfl ho
theorem new_proj (frame : Option (O × Int)) (z : Lz O) (a : Str) (s : St O S) : F.new W frame none (some (.lazy z)) (.attr (.str a)) s = new_ W frame none (some (.lazy z)) (.attr (.str a)) s := by
  apply new_det q; unfold new_; rcases W.new s with ⟨_ | _, _⟩ <;> simp [listed]
theorem new_root (b : O) (n : Str) (s : St O S) : F.new W none (some b) (some (.str n)) .null s = new_ W none (some b) (some (.str n)) .null s := by
  apply new_det q; unfold new_; rcases W.new s with ⟨_ | _, _⟩ <;> simp [listed]
theorem loaded_det (name attr : Str) (s : St O S) : F.loaded W name attr s = loaded_ W name attr s := loaded_iff.1 (q.loaded W name attr s)
theorem lazyFrom_det (frame : Option (O × Int)) (z : Lz O) (name : Str) (s : St O S) : F.lazyFrom W frame z name s = lazyFrom_ W frame z name s := by
  have h := q.lazyFrom W frame z name s
  apply lazyFrom_iff.1
  unfold LazyFromSays at h ⊢
  simpa only [new_proj q, loaded_det q, fns] using h
theorem path_det (z : Lz O) (s : St O S) : F.path W z s = path_ W z s := by
  induction z generalizing s with
  | root i b n a c f => exact path_iff.1 (q.path W (.root i b n a c f) s)
  | proj i z a c f ih =>
    have h := q.path W (.proj i z a c f) s
    apply path_iff.1
    unfold PathSays at h ⊢
    simpa only [ih, fns] using h
theorem name_det (z : Lz O) (s : St O S) : F.name W z s = name_ W z s := by
  have h := q.name W z s
  apply name_iff.1
  cases z <;> unfold NameSays at h ⊢ <;> simpa only [path_det q, fns] using h
theorem repr_det (z : Lz O) (s : St O S) : F.repr W z s = repr_ W z s := by
  have h := q.repr W z s; simp only [name_det q] at h; exact repr_says.1 h
theorem getattro_det (z : Lz O) (name : Obj O) (s : St O S) : F.getattro W z name s = getattro_ W z name s := by
  have h := q.getattro W z name s; simp only [name_det q] at h; exact getattro_says.1 h
omit [DecidableEq O] in
theorem isResolving_det (z : Lz O) (s : St O S) : F.isResolving z s = isResolving_ z s := resolving_says.1 (q.isResolving z s)
omit [DecidableEq O] in
theorem isActive_det (z : Lz O) (s : St O S) : F.isActive z s = isActive_ z s := active_says.1 (q.isActive z s)
omit [DecidableEq O] in
theorem result_det (load : Load O S) (o : Option (Obj O)) (s : St O S) : F.result load o s = result_ load o s := by
  obtain ⟨a, b, c⟩ := q.result load s
  rcases o with _ | (x | x | x)
  · exact a
  · exact c _ (by simp)
  · exact b x
  · exact c _ (by simp)
theorem replay_det (load : Load O S) (mod : Obj O) (z : Lz O) (s : St O S) : F.replay W load mod z s = replay_ W load mod z s := by
  induction z generalizing s with
  | root i b n a c f => exact (q.replay W load mod s).1 i b n a c f
  | proj i z a c f ih =>
    have h := (q.replay W load mod s).2 i z a c f
    apply (replay_says i c f).1
    simpa only [ih, result_det q] using h
theorem cause_det (z : Lz O) (s : St O S) : F.cause W z s = cause_ W z s := by
  have h := q.cause W z s
  apply cause_iff.1
  unfold CauseSays at h ⊢
  simpa only [name_det q, fns] using h
theorem walk_same (n : Str) (k : Bool → Bool → St O S → Prop) (l : List Nat) (s : St O S) : Walk F W n k l s ↔ Walk fns W n k l s := by
  induction l generalizing s with
  | nil => exact Iff.rfl
  | cons i l ih =>
    have e : Walk F W n k l = Walk fns W n k l := funext fun s => propext (ih s)
    unfold Walk; simp only [loaded_det q, e, fns]
theorem finish_same (z : Lz O) (held : Bool) (o : Option (Obj O)) (s : St O S) (k : Option (Obj O) → St O S → Prop) : Finish F W z held o s k ↔ Finish fns W z held o s k := by
  unfold Finish; simp only [cause_det q, path_det q, fns]
theorem failed_same (z : Lz O) (held : Bool) (r) : Failed F W z held r = Failed fns W z held r := funext fun s => propext (finish_same q W z held none s _)
theorem short_same (n : Str) (s : St O S) (null : St O S → Prop) (k : Str → St O S → Prop) : Short F W n s null k ↔ Short fns W n s null k := by
  unfold Short; simp only [walk_same q, loaded_det q, fns]
theorem second_same (load : Load O S) (z : Lz O) (want : Bool) (f : Obj O) (k : Option (Obj O) → Option (Obj O) → St O S → Prop) : Second F W load z want f k = Second fns W load z want f k := by
  funext o s; unfold Second; simp only [result_det q, replay_det q, fns]
theorem fetch_same (load : Load O S) (z : Lz O) (want : Bool) (f : Obj O) (g : Option O) (fl : From O) (n : Str) (s : St O S) (k : Option (Obj O) → Option (Obj O) → St O S → Prop) : Fetch F W load z want f g fl n s k ↔ Fetch fns W load z want f g fl n s k := by
  unfold Fetch; simp only [second_same q]
theorem import_same (load : Load O S) (z : Lz O) (want : Bool) (r) (fl : From O) : Import F W load z want r fl = Import fns W load z want r fl := by
  funext s; unfold Import; simp only [failed_same q, fetch_same q, finish_same q, short_same q]
theorem run_same (load : Load O S) (z : Lz O) (want : Bool) (r) : Run F W load z want r = Run fns W load z want r := by
  funext s; unfold Run; simp only [failed_same q, import_same q]
theorem resolve_det (load : Load O S) (z : Lz O) (want : Bool) (s : St O S) : F.resolve W load z want s = resolve_ W load z want s := by
  have h := q.resolve W load z want s
  apply resolve_iff.1
  unfold ResolveSays at h ⊢
  rw [show fns.isResolving z s = isResolving_ z s from rfl, show fns.name W z s = name_ W z s from rfl]
  simpa only [isResolving_det q, name_det q, failed_same q, run_same q] using h
theorem load_det (deep : Load O S) (n : Nat) : F.load W deep n = load_ W deep n := by
  induction n with
  | zero => funext z s; exact (q.load W deep z s).1
  | succ n ih => funext z s; rw [(q.load W deep z s).2 n, ih, resolve_det q]; rfl
omit [DecidableEq O] in
theorem method_det (load : Load O S) (z : Lz O) (args : Option O) (s : St O S) : F.method load z args s = method_ load z args s := q.method load z args s
theorem chain_same (n : Str) (null : St O S → Prop) (k : Lz O → St O S → Prop) (l : List (Nat × Nat)) : Chain F W n null k l = Chain fns W n null k l := by
  induction l with
  | nil => rfl
  | cons p l ih => funext z s; unfold Chain; simp only [new_proj q, ih, fns]
theorem child1_same (load : Load O S) (b : O) (c : Option O) (f : Int) (n : Str) (s : St O S) (k : Option (Obj O) → St O S → Prop) : Child1 F W load b c f n s k ↔ Child1 fns W load b c f n s k := by
  unfold Child1; simp only [new_root q, chain_same q]; exact Iff.rfl
theorem child_det (load : Load O S) (b : O) (src : Str) (c : Option O) (f : Int) (n : Str) (s : St O S) : F.child W load b src c f n s = child_ W load b src c f n s := by
  have h := q.child W load b src c f n s
  apply child_iff.1
  unfold ChildSays at h ⊢
  simpa only [child1_same q] using h
theorem replace_det (z : Lz O) (name : Str) (space : O) (child value : Obj O) (s : St O S) : F.replace W z name space child value s = replace_ W z name space child value s := replace_iff.1 (q.replace W z name space child value s)
theorem reify_det (load : Load O S) (z : Lz O) (name : Str) (space : O) (s : St O S) : F.reify W load z name space s = reify_ W load z name space s := by
  have h := q.reify W load z name space s
  apply reify_iff.1
  unfold ReifySays at h ⊢
  simpa only [resolve_det q, replace_det q, fns] using h
end
end PyLean.CoreLibs.Lzo

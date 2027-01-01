import PyLean.CoreLibs.Iml.Laws

/-! Iml: the functions as they are written have the laws, and the laws leave one answer. -/

namespace PyLean.CoreLibs.Iml
open PyLean.CoreLibs.Flp (T cs)

theorem micros_is (t : Int) : Ceiling t (micros_ t) := by
  unfold Ceiling micros_
  by_cases h : 0 ≤ t
  · simp only [if_pos h, Int.tdiv_eq_ediv_of_nonneg h, Int.tmod_eq_emod_of_nonneg h]
    split <;> omega
  · have e : t.tdiv 1000 = -((-t) / 1000) := by
      have k : (-(-t)).tdiv 1000 = -((-t).tdiv 1000) := Int.neg_tdiv _ _
      rw [Int.neg_neg, Int.tdiv_eq_ediv_of_nonneg (a := -t) (by omega)] at k
      exact k
    simp only [if_neg h, e]
    omega
theorem ceiling_one {t m n : Int} (h : Ceiling t m) (k : Ceiling t n) : m = n := by
  unfold Ceiling at h k
  omega
theorem dot_none : ∀ {l : List Nat}, 46 ∉ l → dot_ l = none
  | [], _ => rfl
  | c :: l, h => by
    have n : c ≠ 46 := fun q => h (by rw [q]; exact List.mem_cons_self)
    rw [dot_, if_neg n, dot_none fun q => h (List.mem_cons_of_mem _ q)]
    rfl
theorem dot_some : ∀ {a b : List Nat}, 46 ∉ a → dot_ (a ++ 46 :: b) = some a.length
  | [], _, _ => by simp [dot_]
  | c :: a, b, h => by
    have n : c ≠ 46 := fun q => h (by rw [q]; exact List.mem_cons_self)
    rw [List.cons_append, dot_, if_neg n, dot_some fun q => h (List.mem_cons_of_mem _ q)]
    rfl
theorem dot_split : ∀ (l : List Nat), 46 ∉ l ∨ ∃ a b, l = a ++ 46 :: b ∧ 46 ∉ a
  | [] => .inl List.not_mem_nil
  | c :: l => by
    by_cases n : c = 46
    · exact .inr ⟨[], l, by rw [n]; rfl, List.not_mem_nil⟩
    · rcases dot_split l with h | ⟨a, b, h, k⟩
      · exact .inl fun q => (List.mem_cons.1 q).elim (fun q => n q.symm) h
      · exact .inr ⟨c :: a, b, by rw [h]; rfl, fun q => (List.mem_cons.1 q).elim (fun q => n q.symm) k⟩

section
variable {O S : Type} {W : World O S}
theorem then_none {A : Type} {c : Option A × St O S} {bad next s} (h : c = (none, s)) (b : bad s) : Then c bad next := by
  subst h; exact ⟨fun _ => b, fun _ h => (by cases h)⟩
theorem then_some {A : Type} {c : Option A × St O S} {bad next a s} (h : c = (some a, s)) (n : next a s) : Then c bad next := by
  subst h; exact ⟨fun h => (by cases h), fun _ h => (by cases h; exact n)⟩
theorem then_none_of {A : Type} {c : Option A × St O S} {bad next s} (h : c = (none, s)) (t : Then c bad next) : bad s := by subst h; exact t.1 rfl
theorem then_some_of {A : Type} {c : Option A × St O S} {bad next a s} (h : c = (some a, s)) (t : Then c bad next) : next a s := by subst h; exact t.2 a rfl
variable [DecidableEq O]
theorem fin_none {r : Option O × St O S} {s} (h : r = final_ W (none, s)) : Fails W s r := h.trans (if_pos rfl)
theorem fin_some {r : Option O × St O S} {o s} (h : r = final_ W (some o, s)) : r = (some o, s) := h.trans (if_neg fun q => by cases q)
theorem found_is (a : O) (s : St O S) : Found W (load_ W) a s (module_ W a s) := by
  unfold module_
  refine ⟨fun h1 h2 => if_pos ⟨h1, h2⟩, fun h => ?_, fun mod h1 h2 => ?_⟩
  · rcases h with ⟨h1, h2⟩ | h1
    · dsimp only
      rw [if_neg fun q => q.2 h2, h1]
    · dsimp only
      rw [if_neg (fun q => by rw [h1] at q; cases q.1), h1]
      exact if_pos rfl
  · dsimp only
    rw [if_neg (fun q => by rw [h1] at q; cases q.1), h1]
    dsimp only
    rw [if_neg h2]
    refine ⟨fun h => if_pos h, fun h => ?_⟩
    rw [if_neg (Int.not_lt.2 h)]
    refine ⟨fun c => ?_, fun c => ?_⟩
    · rw [if_pos c]
      exact ⟨fun e => if_pos e, fun e => if_neg fun q => q e⟩
    · rw [if_neg fun q => q c]
      refine ⟨fun e => if_neg fun q => e.elim (fun e => e q.1) q.2, fun e1 e2 => ?_⟩
      rw [if_pos ⟨e1, e2⟩]
      exact ⟨fun l => if_pos l, fun l => if_neg (Int.not_lt.2 l)⟩
theorem found_one {load : O → St O S → Option O × St O S} {a : O} {s : St O S} {r r' : Option O × St O S} (h : Found W load a s r) (k : Found W load a s r') : r = r' := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨k1, k2, k3⟩ := k
  cases hm : (W.call (.lookup a) s).1 with
  | none =>
    by_cases e : (W.call (.lookup a) s).2.exc = none
    · exact (h2 (.inl ⟨hm, e⟩)).trans (k2 (.inl ⟨hm, e⟩)).symm
    · exact (h1 hm e).trans (k1 hm e).symm
  | some mod =>
    by_cases e : mod = W.nothing
    · exact (h2 (.inr (by rw [hm, e]))).trans (k2 (.inr (by rw [hm, e]))).symm
    · have h3 := h3 mod hm e
      have k3 := k3 mod hm e
      by_cases i : 0 ≤ (W.num (.ensure mod a) (W.call (.lookup a) s).2).1
      · have h3 := h3.2 i
        have k3 := k3.2 i
        by_cases c : (W.call (.lookup a) (W.num (.ensure mod a) (W.call (.lookup a) s).2).2).1 = some mod
        · have h3 := h3.2 c
          have k3 := k3.2 c
          by_cases j : (W.num (.ensure mod a) (W.call (.lookup a) s).2).1 = 0
          · by_cases l : (W.call (.lookup a) (W.num (.ensure mod a) (W.call (.lookup a) s).2).2).2.hasLazy = 0
            · exact (h3.1 (.inr l)).trans (k3.1 (.inr l)).symm
            · have h3 := h3.2 j l
              have k3 := k3.2 j l
              rcases Int.lt_or_le (W.num (.clearLazy a 1) (W.call (.lookup a) (W.num (.ensure mod a) (W.call (.lookup a) s).2).2).2).1 0 with n | n
              · exact (h3.1 n).trans (k3.1 n).symm
              · exact (h3.2 n).trans (k3.2 n).symm
          · exact (h3.1 (.inl j)).trans (k3.1 (.inl j)).symm
        · have h3 := h3.1 c
          have k3 := k3.1 c
          by_cases x : (W.call (.lookup a) (W.num (.ensure mod a) (W.call (.lookup a) s).2).2).2.exc = none
          · exact (h3.2 x).trans (k3.2 x).symm
          · exact (h3.1 x).trans (k3.1 x).symm
      · exact (h3.1 (Int.not_le.1 i)).trans (k3.1 (Int.not_le.1 i)).symm
theorem from_is (f : Option O) (s : St O S) : From W f s (hasFrom_ W f s) := by
  unfold hasFrom_
  refine ⟨fun h => ?_, fun g h1 h2 => ?_⟩
  · rcases h with h | h <;> subst h
    · rfl
    · exact if_pos rfl
  · subst h1
    dsimp only
    rw [if_neg h2]
    refine ⟨fun h => if_pos h, fun h => ?_, fun h => ?_⟩
    · rw [if_neg (by omega), decide_eq_false (by omega)]
    · rw [if_neg (by omega), decide_eq_true (by omega)]
omit [DecidableEq O] in
theorem from_one {f : Option O} {s : St O S} {r r' : Option Bool × St O S} (h : From W f s r) (k : From W f s r') : r = r' := by
  cases f with
  | none => exact (h.1 (.inl rfl)).trans (k.1 (.inl rfl)).symm
  | some g =>
    by_cases e : g = W.nothing
    · exact (h.1 (.inr (by rw [e]))).trans (k.1 (.inr (by rw [e]))).symm
    · have h := h.2 g rfl e
      have k := k.2 g rfl e
      rcases Int.lt_trichotomy (W.num (.isTrue g) s).1 0 with n | n | n
      · exact (h.1 n).trans (k.1 n).symm
      · exact (h.2.1 n).trans (k.2.1 n).symm
      · exact (h.2.2 n).trans (k.2.2 n).symm

/-- A name without '.' needs no second call of the function. -/
theorem deep (again other : O → St O S → Option O × St O S) (o : O) (h : ∀ t, W.text o = some t → 46 ∉ t) (s : St O S) :
    body_ W again (some o) none none none 0 s = body_ W other (some o) none none none 0 s := by
  unfold body_
  dsimp only
  cases ht : W.text o with
  | none => rfl
  | some t =>
    have d := dot_none (h t ht)
    simp only [front_, ht, Option.getD_some, d]
/-- What one call of the function does; `again` is the call for the first name. -/
theorem body_is (again : O → St O S → Option O × St O S) (name globals locals fromlist : Option O) (level : Int) (s : St O S) (r : Option O × St O S)
    (hr : r = final_ W (body_ W again name globals locals fromlist level s)) :
    Says W (load_ W) again name globals fromlist level s r := by
  refine ⟨fun h => ?_, fun n h => ?_⟩
  · subst h; exact fin_none hr
  subst h
  refine ⟨fun h => ?_, fun text ht => ?_⟩
  · simp only [body_, h, if_true] at hr
    exact fin_none hr
  simp only [body_, ht, reduceCtorEq, if_false] at hr
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [if_pos h] at hr; exact fin_none hr
  rw [if_neg (Int.not_lt.2 h)] at hr
  rcases ha : W.call (.absName n globals level) s with ⟨_ | absName, s1⟩ <;> simp only [ha] at hr
  · exact then_none rfl (fin_none hr)
  refine then_some rfl fun m hm => ?_
  cases found_one (found_is absName s1) hm
  rcases hm : module_ W absName s1 with ⟨_ | mod, s2⟩ <;> simp only [hm] at hr
  · exact then_none rfl (fin_none hr)
  refine then_some rfl fun b hb => ?_
  cases from_one (from_is fromlist s2) hb
  rcases hb : hasFrom_ W fromlist s2 with ⟨_ | b, s3⟩ <;> simp only [hb] at hr
  · exact then_none rfl (fin_none hr)
  refine then_some rfl ⟨fun e => ?_, fun e => ?_⟩
  · subst e
    dsimp only [from_] at hr
    rcases hp : W.num (.hasAttr mod (W.id (cs "__path__"))) s3 with ⟨p, s4⟩
    simp only [hp] at hr
    dsimp only
    refine ⟨fun h => ?_, fun h => ?_, fun h f args hf a1 a2 => ?_⟩
    · rw [if_pos h] at hr; exact fin_none hr
    · subst h; exact fin_some hr
    · rw [if_neg (by omega), if_pos (by omega)] at hr
      subst hf
      have e : [mod, (some f).getD W.nothing] ++ s4.importFunc.toList = args := by
        cases hi : s4.importFunc with
        | none => rw [a1 hi]; rfl
        | some i => rw [a2 i hi]; rfl
      rw [e] at hr
      rcases hc : W.call (.method W.importlib (W.id (cs "_handle_fromlist")) args) s4 with ⟨_ | o, s5⟩ <;> rw [hc] at hr
      · exact then_none rfl (fin_none hr)
      · exact then_some rfl (fin_some hr)
  · subst e
    simp only [front_, ht, Option.getD_some] at hr
    refine ⟨fun h1 h2 => ?_, fun h1 => ?_⟩
    · subst h2
      rw [if_neg (by simp; omega)] at hr
      exact fin_some hr
    · have len : level = 0 ∨ (text.length : Int) > 0 := h1.imp id fun h => by
        have := List.length_pos_iff.2 h
        omega
      rw [if_pos len] at hr
      rcases hl : W.looks n s3 with ⟨w, s4⟩
      simp only [hl] at hr
      dsimp only
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [if_pos h] at hr; exact fin_none hr
      rw [if_neg (by rw [h]; decide)] at hr
      refine ⟨fun d => ?_, fun front rest e d => ?_⟩
      · simp only [dot_none d] at hr
        exact fin_some hr
      subst e
      simp only [dot_some d] at hr
      refine ⟨fun z => ?_, fun z whole hw => ?_⟩
      · rw [if_pos z] at hr
        rcases hc : W.call (.substring n 0 (front.length : Nat)) s4 with ⟨_ | o, s5⟩ <;> simp only [hc] at hr
        · exact then_none rfl (fin_none hr)
        refine then_some rfl ?_
        rcases hg : again o s5 with ⟨_ | x, s6⟩ <;> rw [hg] at hr
        · exact then_none rfl (fin_none hr)
        · exact then_some rfl (fin_some hr)
      · rw [if_neg (by omega)] at hr
        have e : ((W.text absName).getD []).length - (((front ++ 46 :: rest).length : Int) - front.length) = (whole.length : Int) - (rest.length + 1) := by
          rw [hw]; simp; omega
        rw [e] at hr
        rcases hc : W.call (.substring absName 0 ((whole.length : Int) - (rest.length + 1))) s4 with ⟨_ | o, s5⟩ <;> simp only [hc] at hr
        · exact then_none rfl (fin_none hr)
        refine then_some rfl ?_
        rcases hg : W.call (.lookup o) s5 with ⟨_ | x, s6⟩ <;> simp only [hg] at hr
        · refine ⟨fun _ h => (by cases h), fun _ h => ?_, fun _ h => ?_⟩
          · rw [if_neg (by cases hx : s6.exc with | none => exact absurd hx h | some _ => simp)] at hr
            exact fin_none hr
          · rw [if_pos (by simp [show s6.exc = none from h])] at hr
            exact fin_none hr
        · exact ⟨fun _ h => (by cases h; exact fin_some hr), fun h => (by cases h), fun h => (by cases h)⟩
/-- The call for the characters in front of the first '.' is a call of the function itself. -/
theorem level_deep (c : Cuts W) {n : O} {text : List Nat} (h : W.text n = some text) {front rest} (e : text = front ++ 46 :: rest) (d : 46 ∉ front) {o : O} {s u : St O S}
    (hc : W.call (.substring n 0 (front.length : Nat)) s = (some o, u)) (v : St O S) :
    level_ W (some o) none none none 0 v = final_ W (body_ W (fun _ s => (none, s)) (some o) none none none 0 v) := by
  have := c n text front.length o s u h hc
  rw [e, List.take_left' rfl] at this
  unfold level_
  rw [deep _ (fun _ s => (none, s)) o fun t ht => by rw [this] at ht; cases ht; exact d]
/-- What `Says` tells is one answer. -/
theorem says_one {load A B : O → St O S → Option O × St O S} {name globals fromlist : Option O} {level : Int} {s : St O S} {r r' : Option O × St O S}
    (ab : ∀ n text front rest, name = some n → W.text n = some text → text = front ++ 46 :: rest → 46 ∉ front → ∀ s o u, W.call (.substring n 0 (front.length : Nat)) s = (some o, u) → A o u = B o u)
    (tx : ∀ n s a u, name = some n → W.call (.absName n globals level) s = (some a, u) → ∃ t, W.text a = some t)
    (fd : ∀ a s, ∃ m, Found W load a s m) (fr : ∀ f s, ∃ b, From W f s b)
    (h : Says W load A name globals fromlist level s r) (k : Says W load B name globals fromlist level s r') : r = r' := by
  cases name with
  | none => exact (h.1 rfl).trans (k.1 rfl).symm
  | some n =>
  have h := h.2 n rfl
  have k := k.2 n rfl
  cases ht : W.text n with
  | none => exact (h.1 ht).trans (k.1 ht).symm
  | some text =>
  have h := h.2 text ht
  have k := k.2 text ht
  rcases Int.lt_or_le level 0 with l | l
  · exact (h.1 l).trans (k.1 l).symm
  have h := h.2 l
  have k := k.2 l
  rcases ha : W.call (.absName n globals level) s with ⟨_ | a, s1⟩
  · exact (then_none_of ha h).trans (then_none_of ha k).symm
  obtain ⟨m, hm⟩ := fd a s1
  have h := then_some_of ha h m hm
  have k := then_some_of ha k m hm
  rcases m with ⟨_ | mod, s2⟩
  · exact (then_none_of rfl h).trans (then_none_of rfl k).symm
  obtain ⟨b, hb⟩ := fr fromlist s2
  have h := then_some_of rfl h b hb
  have k := then_some_of rfl k b hb
  have ff : ∀ s3, b = (some true, s3) → ∃ f, fromlist = some f := fun s3 e => by
    cases fromlist with
    | some f => exact ⟨f, rfl⟩
    | none => have := hb.1 (.inl rfl); rw [this] at e; cases e
  rcases b with ⟨_ | _ | _, s3⟩
  · exact (then_none_of rfl h).trans (then_none_of rfl k).symm
  · have h := (then_some_of rfl h).2 rfl
    have k := (then_some_of rfl k).2 rfl
    by_cases z : level = 0 ∨ text ≠ []
    · have h := h.2 z
      have k := k.2 z
      cases hl : (W.looks n s3).1 with
      | false => exact (h.1 hl).trans (k.1 hl).symm
      | true =>
        have h := h.2 hl
        have k := k.2 hl
        rcases dot_split text with d | ⟨front, rest, e, d⟩
        · exact (h.1 d).trans (k.1 d).symm
        have h := h.2 front rest e d
        have k := k.2 front rest e d
        rcases Int.lt_or_eq_of_le l with p | p
        · obtain ⟨whole, hw⟩ := tx n s a s1 rfl ha
          have h := h.2 p whole hw
          have k := k.2 p whole hw
          rcases hc : W.call (.substring a 0 ((whole.length : Int) - (rest.length + 1))) (W.looks n s3).2 with ⟨_ | o, s5⟩
          · exact (then_none_of hc h).trans (then_none_of hc k).symm
          have h := then_some_of hc h
          have k := then_some_of hc k
          cases hg : (W.call (.lookup o) s5).1 with
          | some x => exact (h.1 x hg).trans (k.1 x hg).symm
          | none =>
            by_cases x : (W.call (.lookup o) s5).2.exc = none
            · exact (h.2.2 hg x).trans (k.2.2 hg x).symm
            · exact (h.2.1 hg x).trans (k.2.1 hg x).symm
        · have h := h.1 p.symm
          have k := k.1 p.symm
          rcases hc : W.call (.substring n 0 (front.length : Nat)) (W.looks n s3).2 with ⟨_ | o, s5⟩
          · exact (then_none_of hc h).trans (then_none_of hc k).symm
          have h := then_some_of hc h
          have k := then_some_of hc k
          rw [ab n text front rest rfl ht e d _ o s5 hc] at h
          rcases hg : B o s5 with ⟨_ | x, s6⟩
          · exact (then_none_of hg h).trans (then_none_of hg k).symm
          · exact (then_some_of hg h).trans (then_some_of hg k).symm
    · have z1 : 0 < level := by
        rcases Int.lt_or_eq_of_le l with p | p
        · exact p
        · exact absurd (.inl p.symm) z
      have z2 : text = [] := Classical.byContradiction fun q => z (.inr q)
      exact (h.1 z1 z2).trans (k.1 z1 z2).symm
  · have h := (then_some_of rfl h).1 rfl
    have k := (then_some_of rfl k).1 rfl
    obtain ⟨f, hf⟩ := ff s3 rfl
    rcases Int.lt_trichotomy (W.num (.hasAttr mod (W.id (cs "__path__"))) s3).1 0 with p | p | p
    · exact (h.1 p).trans (k.1 p).symm
    · exact (h.2.1 p).trans (k.2.1 p).symm
    · obtain ⟨args, a1, a2⟩ : ∃ args, ((W.num (.hasAttr mod (W.id (cs "__path__"))) s3).2.importFunc = none → args = [mod, f]) ∧ (∀ i, (W.num (.hasAttr mod (W.id (cs "__path__"))) s3).2.importFunc = some i → args = [mod, f, i]) := by
        cases (W.num (.hasAttr mod (W.id (cs "__path__"))) s3).2.importFunc with
        | none => exact ⟨_, fun _ => rfl, fun _ h => (by cases h)⟩
        | some i => exact ⟨_, fun h => (by cases h), fun _ h => (by cases h; rfl)⟩
      have h := h.2.2 p f args hf a1 a2
      have k := k.2.2 p f args hf a1 a2
      rcases hc : W.call (.method W.importlib (W.id (cs "_handle_fromlist")) args) (W.num (.hasAttr mod (W.id (cs "__path__"))) s3).2 with ⟨_ | o, s5⟩
      · exact (then_none_of hc h).trans (then_none_of hc k).symm
      · exact (then_some_of hc h).trans (then_some_of hc k).symm
end

theorem law : Law fns where
  loadWith {O S _} W absName find notFound s := by
    dsimp only [fns]
    have key : ∀ (s : St O S) m u, (∃ a b, (W.startEnabled s = true → a = W.eff (.loadStart absName) s) ∧ (W.startEnabled s = false → a = s) ∧
      (∀ args, (a.importFunc = none → args = [absName]) → (∀ f, a.importFunc = some f → args = [absName, f]) → (m, b) = W.call (.method W.importlib find args) a) ∧
      (W.doneEnabled b = true → (m = none ∨ m = notFound → u = W.eff (.loadDone absName false) b) ∧ (m ≠ none → m ≠ notFound → u = W.eff (.loadDone absName true) b)) ∧ (W.doneEnabled b = false → u = b)) →
      let a := if W.startEnabled s = true then W.eff (.loadStart absName) s else s
      let q := W.call (.method W.importlib find ([absName] ++ a.importFunc.toList)) a
      q.1 = m ∧ (if W.doneEnabled q.2 = true then W.eff (.loadDone absName (decide (q.1 ≠ none ∧ q.1 ≠ notFound))) q.2 else q.2) = u := by
      rintro s m u ⟨a, b, a1, a0, hc, d1, d0⟩
      have e : (if W.startEnabled s = true then W.eff (.loadStart absName) s else s) = a := by
        by_cases h : W.startEnabled s = true
        · rw [if_pos h, a1 h]
        · rw [if_neg h, a0 (Bool.eq_false_iff.2 h)]
      dsimp only
      rw [e, ← hc _ (fun h => by rw [h]; rfl) fun f h => by rw [h]; rfl]
      refine ⟨rfl, ?_⟩
      dsimp only
      by_cases h : W.doneEnabled b = true
      · rw [if_pos h]
        by_cases k : m ≠ none ∧ m ≠ notFound
        · rw [decide_eq_true k, (d1 h).2 k.1 k.2]
        · rw [decide_eq_false k, (d1 h).1 (by
            by_cases z : m = none
            · exact .inl z
            · exact .inr (Classical.byContradiction fun w => k ⟨z, w⟩))]
      · rw [if_neg h, d0 (Bool.eq_false_iff.2 h)]
    refine ⟨fun h m u c => ?_, fun h hd h0 h1 => ?_⟩
    · have k := key s m u c
      dsimp only at k
      dsimp only [loadWith_]
      rw [h]
      simp only [ne_eq, not_true_eq_false, if_false]
      exact Prod.ext k.1 k.2
    · have e : header_ W s = hd := by
        unfold header_
        by_cases z : s.header = 0
        · rw [if_neg fun q => q z, h0 z]
        · rw [if_pos z, h1 z]
      intro m u c self all text t1 t2 x0 x1
      have k := key _ m u c
      dsimp only at k
      dsimp only [loadWith_]
      simp only [if_pos h, e]
      rw [k.2, k.1, ceiling_one t1 (micros_is _), ceiling_one t2 (micros_is _)]
      cases hc : (W.call (.timeName absName) { (W.clock u).2 with level := (W.clock u).2.level - 1 }).1 with
      | none => rw [x0 hc]
      | some o => rw [x1 o hc]
  load _ _ _ := rfl
  level W c name globals locals fromlist level s := by
    have b := body_is (W := W) _ name globals locals fromlist level s _ (rfl : level_ W name globals locals fromlist level s = _)
    refine ⟨b.1, fun n hn => ⟨(b.2 n hn).1, fun text ht => ⟨((b.2 n hn).2 text ht).1, fun h => ?_⟩⟩⟩
    have b := ((b.2 n hn).2 text ht).2 h
    refine ⟨b.1, fun absName ha m hm => ?_⟩
    have b := b.2 absName ha m hm
    refine ⟨b.1, fun mod hmod q hq => ?_⟩
    have b := b.2 mod hmod q hq
    refine ⟨b.1, fun f hf => ⟨(b.2 f hf).1, fun e => ⟨((b.2 f hf).2 e).1, fun l => ?_⟩⟩⟩
    have b := ((b.2 f hf).2 e).2 l
    refine ⟨b.1, fun l => ⟨(b.2 l).1, fun front rest e d => ⟨fun z => ?_, ((b.2 l).2 front rest e d).2⟩⟩⟩
    have b := ((b.2 l).2 front rest e d).1 z
    refine ⟨b.1, fun o ho => ?_⟩
    have b := b.2 o ho
    show Then (fns.level W (some o) none none none 0 _) _ _
    rw [show fns.level W (some o) none none none 0 = fun v => final_ W (body_ W (fun _ s => (none, s)) (some o) none none none 0 v) from funext fun v => level_deep c ht e d (Prod.ext ho rfl) v]
    exact b

theorem loadWith_det {F : Fns} (q : Law F) {O S : Type} [DecidableEq O] (W : World O S) (absName find : O) (notFound : Option O) (s : St O S) : F.loadWith W absName find notFound s = loadWith_ W absName find notFound s := by
  have ex : ∀ s : St O S, ∃ m u a b, (W.startEnabled s = true → a = W.eff (.loadStart absName) s) ∧ (W.startEnabled s = false → a = s) ∧
      (∀ args, (a.importFunc = none → args = [absName]) → (∀ f, a.importFunc = some f → args = [absName, f]) → (m, b) = W.call (.method W.importlib find args) a) ∧
      (W.doneEnabled b = true → (m = none ∨ m = notFound → u = W.eff (.loadDone absName false) b) ∧ (m ≠ none → m ≠ notFound → u = W.eff (.loadDone absName true) b)) ∧ (W.doneEnabled b = false → u = b) := fun s => by
    obtain ⟨a, ha⟩ : ∃ a, a = if W.startEnabled s = true then W.eff (.loadStart absName) s else s := ⟨_, rfl⟩
    obtain ⟨p, hp⟩ : ∃ p, p = W.call (.method W.importlib find ([absName] ++ a.importFunc.toList)) a := ⟨_, rfl⟩
    refine ⟨p.1, if W.doneEnabled p.2 = true then W.eff (.loadDone absName (decide (p.1 ≠ none ∧ p.1 ≠ notFound))) p.2 else p.2, a, p.2, fun h => by rw [ha, if_pos h], fun h => by rw [ha, h]; rfl, fun args a0 a1 => ?_, fun h => ⟨fun k => ?_, fun k1 k2 => ?_⟩, fun h => by rw [h]; rfl⟩
    · have : args = [absName] ++ a.importFunc.toList := by
        cases hi : a.importFunc with
        | none => exact a0 hi
        | some f => exact a1 f hi
      rw [this, hp]
    · rw [if_pos h, decide_eq_false fun z => k.elim z.1 z.2]
    · rw [if_pos h, decide_eq_true ⟨k1, k2⟩]
  by_cases h : s.importTime = 0
  · obtain ⟨m, u, c⟩ := ex s
    exact ((q.loadWith W absName find notFound s).1 h m u c).trans ((law.loadWith W absName find notFound s).1 h m u c).symm
  · obtain ⟨hd, h0, h1⟩ : ∃ hd, (s.header = 0 → hd = s) ∧ (s.header ≠ 0 → hd = { W.eff (.fputs (cs "import time: self [us] | cumulative | imported package\n")) s with header := 0 }) := by
      by_cases z : s.header = 0
      · exact ⟨s, fun _ => rfl, fun n => absurd z n⟩
      · exact ⟨_, fun n => absurd n z, fun _ => rfl⟩
    obtain ⟨m, u, c⟩ := ex { (W.clock { hd with level := hd.level + 1 }).2 with accumulated := 0 }
    have a := (q.loadWith W absName find notFound s).2 h hd h0 h1 m u c
    have b := (law.loadWith W absName find notFound s).2 h hd h0 h1 m u c
    dsimp only at a b
    obtain ⟨text, x0, x1⟩ : ∃ text, ((W.call (.timeName absName) { (W.clock u).2 with level := (W.clock u).2.level - 1 }).1 = none → text = cs "?") ∧ (∀ o, (W.call (.timeName absName) { (W.clock u).2 with level := (W.clock u).2.level - 1 }).1 = some o → text = W.bytes o) := by
      cases (W.call (.timeName absName) { (W.clock u).2 with level := (W.clock u).2.level - 1 }).1 with
      | none => exact ⟨_, fun _ => rfl, fun _ h => (by cases h)⟩
      | some o => exact ⟨_, fun h => (by cases h), fun _ h => (by cases h; rfl)⟩
    exact (a _ _ text (micros_is _) (micros_is _) x0 x1).trans (b _ _ text (micros_is _) (micros_is _) x0 x1).symm
theorem load_det {F : Fns} (q : Law F) {O S : Type} [DecidableEq O] (W : World O S) (absName : O) (s : St O S) : F.load W absName s = load_ W absName s :=
  (q.load W absName s).trans (loadWith_det q W _ _ _ s)
/-- _PyImport_GetAbsName() gives a str. -/
def Strs {O S : Type} (W : World O S) : Prop := ∀ n g l s a u, W.call (.absName n g l) s = (some a, u) → ∃ t, W.text a = some t
theorem level_det {F : Fns} (q : Law F) {O S : Type} [DecidableEq O] (W : World O S) (c : Cuts W) (x : Strs W) (name globals locals fromlist : Option O) (level : Int) (s : St O S) :
    F.level W name globals locals fromlist level s = level_ W name globals locals fromlist level s := by
  have e : F.load W = load_ W := funext fun a => funext fun s => load_det q W a s
  have a := q.level W c
  rw [e] at a
  have b := law.level W c
  have short : ∀ (o : O) (t : List Nat), W.text o = some t → 46 ∉ t → ∀ v, F.level W (some o) none none none 0 v = level_ W (some o) none none none 0 v := fun o t ht d v => by
    refine says_one (fun n text front rest hn hx e' _ => ?_) (fun n s a u _ h => x n _ _ s a u h) (fun a s => ⟨_, found_is a s⟩) (fun f s => ⟨_, from_is f s⟩) (a (some o) none none none 0 v) (b (some o) none none none 0 v)
    cases hn
    rw [ht] at hx
    cases hx
    exact absurd (by rw [e']; simp) d
  refine says_one (fun n text front rest hn hx e' d s o u hc => ?_) (fun n s a u _ h => x n _ _ s a u h) (fun a s => ⟨_, found_is a s⟩) (fun f s => ⟨_, from_is f s⟩) (a name globals locals fromlist level s) (b name globals locals fromlist level s)
  have := c n text front.length o s u hx hc
  rw [e', List.take_left' rfl] at this
  exact short o front this d u
end PyLean.CoreLibs.Iml

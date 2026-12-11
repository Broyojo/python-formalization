import PyLean.Ipaddress.CollapseSort

/-!
Two facts about `listSort` (CPython's `list.sort` for fewer than 64 elements, ListSort.lean):

* `listSort_eq`: with a comparison that never raises and is a strict total order on distinct
  elements, it returns the sorted list (`isortB`).
* `listSort_err`: for a list `p ++ x :: s` whose prefix `p` is not empty, where comparisons
  between elements satisfying `Q` (all of `p` among them) never raise and `x < b` raises `E x b`
  for every such `b`, the sort raises `E x b` for some `b` satisfying `Q`: no element before `x`
  is compared with `x`, and `x` is first compared, as the left operand, with an element already
  handled.
-/

namespace PyLean.Ipaddress

open PyLean

section
variable {α : Type} (lt : α → α → Py Bool)

/-! ## Lists -/

theorem mem_revLastNeq (arr : List α) (neq : Nat) (z : α) : z ∈ revLastNeq arr neq ↔ z ∈ arr := by
  unfold revLastNeq
  split
  · exact Iff.rfl
  · rw [List.mem_append, List.mem_reverse]
    constructor
    · rintro (h | h)
      · exact List.mem_of_mem_take h
      · exact List.mem_of_mem_drop h
    · intro h
      rw [← List.take_append_drop (arr.length - (neq + 1)) arr, List.mem_append] at h
      exact h

theorem revLastNeq_zero (arr : List α) : revLastNeq arr 0 = arr := by simp [revLastNeq]

theorem exists_init_getLastD : ∀ (l : List α) (d : α), l ≠ [] → ∃ init, l = init ++ [l.getLastD d]
  | [], _, h => absurd rfl h
  | [a], _, _ => ⟨[], rfl⟩
  | a :: b :: t, d, _ => by
    obtain ⟨init, e⟩ := exists_init_getLastD (b :: t) a (by simp)
    refine ⟨a :: init, ?_⟩
    rw [List.getLastD_cons, List.cons_append, ← e]

theorem getLastD_mem_of_ne (l : List α) (d : α) (h : l ≠ []) : l.getLastD d ∈ l := by
  obtain ⟨init, e⟩ := exists_init_getLastD l d h
  have h' : l.getLastD d ∈ init ++ [l.getLastD d] := List.mem_append_right _ (List.mem_singleton_self _)
  rwa [← e] at h'

theorem getLastD_mem (l : List α) (d : α) : l.getLastD d = d ∨ l.getLastD d ∈ l := by
  cases l with
  | nil => exact Or.inl rfl
  | cons a t => exact Or.inr (getLastD_mem_of_ne _ _ (List.cons_ne_nil a t))

theorem len_pos_of_ne (l : List α) (h : l ≠ []) : 0 < l.length := by
  cases l with
  | nil => exact absurd rfl h
  | cons a t => simp

theorem getD_eq (a : List α) (M : Nat) (d : α) (h : M < a.length) : a.getD M d = a[M] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

theorem getD_mem (a : List α) (M : Nat) (d : α) (h : M < a.length) : a.getD M d ∈ a := by
  rw [getD_eq a M d h]; exact List.getElem_mem h

theorem getD_mem_or (a : List α) (M : Nat) (d : α) : a.getD M d = d ∨ a.getD M d ∈ a := by
  by_cases h : M < a.length
  · exact Or.inr (getD_mem a M d h)
  · left; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]

theorem mem_binIns_out (a : List α) (L : Nat) (p z : α) :
    z ∈ a.take L ++ p :: a.drop L ↔ z = p ∨ z ∈ a := by
  rw [List.perm_middle.mem_iff, List.mem_cons, List.take_append_drop]

/-! ## One pass of each loop -/

theorem scanAsc_t {last y : α} {ys : List α} (h : lt y last = .ok true) :
    scanAsc lt last (y :: ys) = .ok ([], y :: ys) := by
  simp only [scanAsc, h, bind, Except.bind] <;> rfl

theorem scanAsc_f {last y : α} {ys t r : List α} (h : lt y last = .ok false)
    (h2 : scanAsc lt y ys = .ok (t, r)) : scanAsc lt last (y :: ys) = .ok (y :: t, r) := by
  simp only [scanAsc, h, h2, bind, Except.bind] <;> rfl

theorem scanAsc_fe {last y : α} {ys : List α} {e : PyExc} (h : lt y last = .ok false)
    (h2 : scanAsc lt y ys = .error e) : scanAsc lt last (y :: ys) = .error e := by
  simp only [scanAsc, h, h2, bind, Except.bind] <;> rfl

theorem scanAsc_e {last y : α} {ys : List α} {e : PyExc} (h : lt y last = .error e) :
    scanAsc lt last (y :: ys) = .error e := by
  simp only [scanAsc, h, bind, Except.bind]

theorem scanDesc_t {arr : List α} {neq : Nat} {prev y : α} {ys : List α} (h : lt y prev = .ok true) :
    scanDesc lt arr neq prev (y :: ys) = scanDesc lt (revLastNeq arr neq ++ [y]) 0 y ys := by
  simp only [scanDesc, h, bind, Except.bind] <;> rfl

theorem scanDesc_ft {arr : List α} {neq : Nat} {prev y : α} {ys : List α} (h : lt y prev = .ok false)
    (h2 : lt prev y = .ok true) : scanDesc lt arr neq prev (y :: ys) = .ok (arr, neq, y :: ys) := by
  simp only [scanDesc, h, h2, bind, Except.bind] <;> rfl

theorem scanDesc_ff {arr : List α} {neq : Nat} {prev y : α} {ys : List α} (h : lt y prev = .ok false)
    (h2 : lt prev y = .ok false) :
    scanDesc lt arr neq prev (y :: ys) = scanDesc lt (arr ++ [y]) (neq + 1) y ys := by
  simp only [scanDesc, h, h2, bind, Except.bind] <;> rfl

theorem scanDesc_e {arr : List α} {neq : Nat} {prev y : α} {ys : List α} {e : PyExc}
    (h : lt y prev = .error e) : scanDesc lt arr neq prev (y :: ys) = .error e := by
  simp only [scanDesc, h, bind, Except.bind]

theorem descRun_ok_eq {run : List α} {y : α} {ys arr r t r2 : List α} {neq : Nat}
    (h1 : scanDesc lt (run ++ [y]) 0 y ys = .ok (arr, neq, r))
    (h2 : scanAsc lt ((revLastNeq arr neq).reverse.getLastD y) r = .ok (t, r2)) :
    descRun lt run y ys = .ok ((revLastNeq arr neq).reverse ++ t, r2) := by
  simp only [descRun, h1, h2, bind, Except.bind] <;> rfl

theorem descRun_e1 {run : List α} {y : α} {ys : List α} {e : PyExc}
    (h1 : scanDesc lt (run ++ [y]) 0 y ys = .error e) : descRun lt run y ys = .error e := by
  simp only [descRun, h1, bind, Except.bind]

theorem descRun_e2 {run : List α} {y : α} {ys arr r : List α} {neq : Nat} {e : PyExc}
    (h1 : scanDesc lt (run ++ [y]) 0 y ys = .ok (arr, neq, r))
    (h2 : scanAsc lt ((revLastNeq arr neq).reverse.getLastD y) r = .error e) :
    descRun lt run y ys = .error e := by
  simp only [descRun, h1, h2, bind, Except.bind]

theorem countRun_e {x : α} {xs : List α} {e : PyExc} (h : scanAsc lt x xs = .error e) :
    countRun lt (x :: xs) = .error e := by
  simp only [countRun, h, bind, Except.bind]

theorem countRun_all {x : α} {xs t : List α} (h : scanAsc lt x xs = .ok (t, [])) :
    countRun lt (x :: xs) = .ok (x :: t, []) := by
  simp only [countRun, h, bind, Except.bind] <;> rfl

theorem countRun_one {x y : α} {xs ys : List α} (h : scanAsc lt x xs = .ok ([], y :: ys)) :
    countRun lt (x :: xs) = descRun lt [x] y ys := by
  simp only [countRun, h, bind, Except.bind] <;> rfl

theorem countRun_up {x a y : α} {xs t ys : List α} (h : scanAsc lt x xs = .ok (a :: t, y :: ys))
    (hv : lt x ((x :: a :: t).getLastD x) = .ok true) :
    countRun lt (x :: xs) = .ok (x :: a :: t, y :: ys) := by
  simp only [countRun, h, hv, bind, Except.bind] <;> rfl

theorem countRun_down {x a y : α} {xs t ys : List α} (h : scanAsc lt x xs = .ok (a :: t, y :: ys))
    (hv : lt x ((x :: a :: t).getLastD x) = .ok false) :
    countRun lt (x :: xs) = descRun lt (x :: a :: t).reverse y ys := by
  simp only [countRun, h, hv, bind, Except.bind] <;> rfl

theorem bsearch_t {p : α} {a : List α} {fuel L R : Nat}
    (h : lt p (a.getD ((L + R) / 2) p) = .ok true) :
    bsearch lt p a (fuel + 1) L R =
      if L < (L + R) / 2 then bsearch lt p a fuel L ((L + R) / 2) else .ok L := by
  simp only [bsearch, h, bind, Except.bind] <;> rfl

theorem bsearch_f {p : α} {a : List α} {fuel L R : Nat}
    (h : lt p (a.getD ((L + R) / 2) p) = .ok false) :
    bsearch lt p a (fuel + 1) L R =
      if (L + R) / 2 + 1 < R then bsearch lt p a fuel ((L + R) / 2 + 1) R
      else .ok ((L + R) / 2 + 1) := by
  simp only [bsearch, h, bind, Except.bind] <;> rfl

theorem bsearch_e {p : α} {a : List α} {fuel L R : Nat} {e : PyExc}
    (h : lt p (a.getD ((L + R) / 2) p) = .error e) : bsearch lt p a (fuel + 1) L R = .error e := by
  simp only [bsearch, h, bind, Except.bind]

theorem binIns_eq {a : List α} {p : α} {L : Nat}
    (h : bsearch lt p a (a.length + 1) 0 a.length = .ok L) :
    binIns lt a p = .ok (a.take L ++ p :: a.drop L) := by
  simp only [binIns, h, bind, Except.bind] <;> rfl

theorem listSort_run {l run rest : List α} (hl : ¬ l.length < 2)
    (h : countRun lt l = .ok (run, rest)) : listSort lt l = rest.foldlM (binIns lt) run := by
  simp only [listSort, hl, ite_false, h, bind, Except.bind]

theorem listSort_e {l : List α} {e : PyExc} (hl : ¬ l.length < 2) (h : countRun lt l = .error e) :
    listSort lt l = .error e := by
  simp only [listSort, hl, ite_false, h, bind, Except.bind]

theorem foldlM_binIns_cons (y : α) (q acc out : List α) (h : binIns lt acc y = .ok out) :
    (y :: q).foldlM (binIns lt) acc = q.foldlM (binIns lt) out := by
  simp only [List.foldlM_cons, h, bind, Except.bind]

theorem foldlM_binIns_e (y : α) (q acc : List α) (e : PyExc) (h : binIns lt acc y = .error e) :
    (y :: q).foldlM (binIns lt) acc = .error e := by
  simp only [List.foldlM_cons, h, bind, Except.bind]

/-! ## The first comparison that raises -/

section err
variable (E : α → α → PyExc) (Q : α → Prop) (x : α) (s : List α)
  (hok : ∀ a b, Q a → Q b → ∃ v, lt a b = .ok v)
  (herr : ∀ b, Q b → lt x b = .error (E x b))
include hok herr

theorem scanAsc_err : ∀ (q : List α) (last : α), Q last → (∀ z ∈ q, Q z) →
    (∃ b, Q b ∧ scanAsc lt last (q ++ x :: s) = .error (E x b)) ∨
    (∃ t q2, scanAsc lt last (q ++ x :: s) = .ok (t, q2 ++ x :: s) ∧ q = t ++ q2 ∧ q2 ≠ []) := by
  intro q
  induction q with
  | nil =>
    intro last hl _
    exact Or.inl ⟨last, hl, scanAsc_e lt (herr last hl)⟩
  | cons y q ih =>
    intro last hl hq
    have hy : Q y := hq y (List.mem_cons_self ..)
    obtain ⟨v, hv⟩ := hok y last hy hl
    rw [List.cons_append]
    cases v with
    | true => exact Or.inr ⟨[], y :: q, scanAsc_t lt hv, rfl, List.cons_ne_nil _ _⟩
    | false =>
      rcases ih y hy (fun z hz => hq z (List.mem_cons_of_mem _ hz)) with
        ⟨b, hb, h⟩ | ⟨t, q2, h, e, hne⟩
      · exact Or.inl ⟨b, hb, scanAsc_fe lt hv h⟩
      · exact Or.inr ⟨y :: t, q2, scanAsc_f lt hv h, by rw [e]; rfl, hne⟩

theorem scanDesc_err : ∀ (q arr : List α) (neq : Nat) (prev : α), Q prev → (∀ z ∈ arr, Q z) →
    (∀ z ∈ q, Q z) →
    (∃ b, Q b ∧ scanDesc lt arr neq prev (q ++ x :: s) = .error (E x b)) ∨
    (∃ arr' neq' q2, scanDesc lt arr neq prev (q ++ x :: s) = .ok (arr', neq', q2 ++ x :: s) ∧
      (∀ z ∈ arr', Q z) ∧ (∀ z ∈ q2, Q z) ∧ (arr ≠ [] → arr' ≠ [])) := by
  intro q
  induction q with
  | nil =>
    intro arr neq prev hp _ _
    exact Or.inl ⟨prev, hp, scanDesc_e lt (herr prev hp)⟩
  | cons y q ih =>
    intro arr neq prev hp ha hq
    have hy : Q y := hq y (List.mem_cons_self ..)
    have hq' : ∀ z ∈ q, Q z := fun z hz => hq z (List.mem_cons_of_mem _ hz)
    obtain ⟨v, hv⟩ := hok y prev hy hp
    rw [List.cons_append]
    cases v with
    | true =>
      rw [scanDesc_t lt hv]
      have ha' : ∀ z ∈ revLastNeq arr neq ++ [y], Q z := by
        intro z hz
        rcases List.mem_append.mp hz with h | h
        · exact ha z ((mem_revLastNeq arr neq z).mp h)
        · rw [List.mem_singleton.mp h]; exact hy
      rcases ih _ 0 y hy ha' hq' with ⟨b, hb, h⟩ | ⟨arr', neq', q2, h, h1, h2, h3⟩
      · exact Or.inl ⟨b, hb, h⟩
      · exact Or.inr ⟨arr', neq', q2, h, h1, h2, fun _ => h3 (by simp)⟩
    | false =>
      obtain ⟨w, hw⟩ := hok prev y hp hy
      cases w with
      | true =>
        exact Or.inr ⟨arr, neq, y :: q, scanDesc_ft lt hv hw, ha, hq, id⟩
      | false =>
        rw [scanDesc_ff lt hv hw]
        have ha' : ∀ z ∈ arr ++ [y], Q z := by
          intro z hz
          rcases List.mem_append.mp hz with h | h
          · exact ha z h
          · rw [List.mem_singleton.mp h]; exact hy
        rcases ih _ (neq + 1) y hy ha' hq' with ⟨b, hb, h⟩ | ⟨arr', neq', q2, h, h1, h2, h3⟩
        · exact Or.inl ⟨b, hb, h⟩
        · exact Or.inr ⟨arr', neq', q2, h, h1, h2, fun _ => h3 (by simp)⟩

theorem descRun_err (run : List α) (y : α) (q : List α) (hr : ∀ z ∈ run, Q z) (hy : Q y)
    (hq : ∀ z ∈ q, Q z) :
    (∃ b, Q b ∧ descRun lt run y (q ++ x :: s) = .error (E x b)) ∨
    (∃ run' q2, descRun lt run y (q ++ x :: s) = .ok (run', q2 ++ x :: s) ∧ run' ≠ [] ∧
      (∀ z ∈ run', Q z) ∧ (∀ z ∈ q2, Q z)) := by
  have ha : ∀ z ∈ run ++ [y], Q z := by
    intro z hz
    rcases List.mem_append.mp hz with h | h
    · exact hr z h
    · rw [List.mem_singleton.mp h]; exact hy
  rcases scanDesc_err lt E Q x s hok herr q (run ++ [y]) 0 y hy ha hq with
    ⟨b, hb, h⟩ | ⟨arr, neq, q2, h, h1, h2, h3⟩
  · exact Or.inl ⟨b, hb, descRun_e1 lt h⟩
  · have harr : ∀ z ∈ (revLastNeq arr neq).reverse, Q z := by
      intro z hz
      rw [List.mem_reverse, mem_revLastNeq] at hz
      exact h1 z hz
    have hne : (revLastNeq arr neq).reverse ≠ [] := by
      obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil arr (h3 (by simp))
      intro e
      have : z ∈ (revLastNeq arr neq).reverse := by
        rw [List.mem_reverse, mem_revLastNeq]; exact hz
      rw [e] at this; exact List.not_mem_nil this
    have hlast : Q (((revLastNeq arr neq).reverse).getLastD y) := by
      rcases getLastD_mem ((revLastNeq arr neq).reverse) y with e | e
      · rw [e]; exact hy
      · exact harr _ e
    rcases scanAsc_err lt E Q x s hok herr q2 _ hlast h2 with
      ⟨b, hb, h'⟩ | ⟨t, q3, h', e, -⟩
    · exact Or.inl ⟨b, hb, descRun_e2 lt h h'⟩
    · refine Or.inr ⟨(revLastNeq arr neq).reverse ++ t, q3, descRun_ok_eq lt h h', ?_, ?_, ?_⟩
      · intro e'; exact hne (List.append_eq_nil_iff.mp e').1
      · intro z hz
        rcases List.mem_append.mp hz with hz | hz
        · exact harr z hz
        · exact h2 z (by rw [e]; exact List.mem_append_left _ hz)
      · intro z hz; exact h2 z (by rw [e]; exact List.mem_append_right _ hz)

theorem countRun_err (x0 : α) (p : List α) (hp : ∀ z ∈ x0 :: p, Q z) :
    (∃ b, Q b ∧ countRun lt (x0 :: p ++ x :: s) = .error (E x b)) ∨
    (∃ run q2, countRun lt (x0 :: p ++ x :: s) = .ok (run, q2 ++ x :: s) ∧ run ≠ [] ∧
      (∀ z ∈ run, Q z) ∧ (∀ z ∈ q2, Q z)) := by
  have hx0 : Q x0 := hp x0 (List.mem_cons_self ..)
  have hp' : ∀ z ∈ p, Q z := fun z hz => hp z (List.mem_cons_of_mem _ hz)
  rw [List.cons_append]
  rcases scanAsc_err lt E Q x s hok herr p x0 hx0 hp' with ⟨b, hb, h⟩ | ⟨t, q2, h, e, hne⟩
  · exact Or.inl ⟨b, hb, countRun_e lt h⟩
  · obtain ⟨y, q3, rfl⟩ := List.exists_cons_of_ne_nil hne
    have hy : Q y := hp' y (by rw [e]; simp)
    have hq3 : ∀ z ∈ q3, Q z := fun z hz => hp' z (by rw [e]; simp [hz])
    have ht : ∀ z ∈ t, Q z := fun z hz => hp' z (by rw [e]; simp [hz])
    rw [List.cons_append] at h
    cases t with
    | nil =>
      rw [countRun_one lt h]
      have h1 : ∀ z ∈ [x0], Q z := by
        intro z hz; rw [List.mem_singleton.mp hz]; exact hx0
      exact descRun_err lt E Q x s hok herr [x0] y q3 h1 hy hq3
    | cons a t =>
      have hl : Q ((x0 :: a :: t).getLastD x0) := by
        rcases getLastD_mem (x0 :: a :: t) x0 with e' | e'
        · rw [e']; exact hx0
        · rcases List.mem_cons.mp e' with e'' | e''
          · rw [e'']; exact hx0
          · exact ht _ e''
      obtain ⟨v, hv⟩ := hok x0 _ hx0 hl
      cases v with
      | true =>
        refine Or.inr ⟨x0 :: a :: t, y :: q3, countRun_up lt h hv, List.cons_ne_nil _ _, ?_, ?_⟩
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact hx0
          · exact ht z hz
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact hy
          · exact hq3 z hz
      | false =>
        rw [countRun_down lt h hv]
        have hr : ∀ z ∈ (x0 :: a :: t).reverse, Q z := by
          intro z hz
          rcases List.mem_cons.mp (List.mem_reverse.mp hz) with rfl | hz
          · exact hx0
          · exact ht z hz
        exact descRun_err lt E Q x s hok herr _ y q3 hr hy hq3

theorem binIns_err (a : List α) (hne : a ≠ []) (ha : ∀ z ∈ a, Q z) :
    ∃ b, Q b ∧ binIns lt a x = .error (E x b) := by
  have hlen : 0 < a.length := len_pos_of_ne _ hne
  have hM : (0 + a.length) / 2 < a.length := by omega
  have hb := ha _ (getD_mem a ((0 + a.length) / 2) x hM)
  refine ⟨_, hb, ?_⟩
  simp only [binIns, bsearch_e lt (herr _ hb), bind, Except.bind]

end err

theorem bsearch_term (p : α) (a : List α) (hok : ∀ i, ∃ v, lt p (a.getD i p) = .ok v) :
    ∀ (fuel L R : Nat), L < R → R - L < fuel → ∃ L', bsearch lt p a fuel L R = .ok L' := by
  intro fuel
  induction fuel with
  | zero => intro L R _ h; omega
  | succ fuel ih =>
    intro L R hLR hf
    obtain ⟨v, hv⟩ := hok ((L + R) / 2)
    cases v with
    | true =>
      rw [bsearch_t lt hv]
      by_cases hLM : L < (L + R) / 2
      · rw [if_pos hLM]; exact ih L ((L + R) / 2) hLM (by omega)
      · rw [if_neg hLM]; exact ⟨L, rfl⟩
    | false =>
      rw [bsearch_f lt hv]
      by_cases hMR : (L + R) / 2 + 1 < R
      · rw [if_pos hMR]; exact ih ((L + R) / 2 + 1) R hMR (by omega)
      · rw [if_neg hMR]; exact ⟨_, rfl⟩

section err2
variable (E : α → α → PyExc) (Q : α → Prop) (x : α) (s : List α)
  (hok : ∀ a b, Q a → Q b → ∃ v, lt a b = .ok v)
  (herr : ∀ b, Q b → lt x b = .error (E x b))
include hok herr

theorem fold_err : ∀ (q acc : List α), acc ≠ [] → (∀ z ∈ acc, Q z) → (∀ z ∈ q, Q z) →
    ∃ b, Q b ∧ (q ++ x :: s).foldlM (binIns lt) acc = .error (E x b) := by
  intro q
  induction q with
  | nil =>
    intro acc hne ha _
    obtain ⟨b, hb, h⟩ := binIns_err lt E Q x hok herr acc hne ha
    exact ⟨b, hb, foldlM_binIns_e lt x s acc _ h⟩
  | cons y q ih =>
    intro acc hne ha hq
    have hy : Q y := hq y (List.mem_cons_self ..)
    have hlen : 0 < acc.length := len_pos_of_ne _ hne
    obtain ⟨L, hL⟩ := bsearch_term lt y acc (fun i => by
      rcases getD_mem_or acc i y with e | e
      · rw [e]; exact hok y y hy hy
      · exact hok y _ hy (ha _ e)) (acc.length + 1) 0 acc.length hlen (by omega)
    obtain ⟨b, hb', h⟩ := ih (acc.take L ++ y :: acc.drop L) (by simp)
      (fun z hz => by
        rcases (mem_binIns_out acc L y z).mp hz with rfl | hz
        · exact hy
        · exact ha z hz)
      (fun z hz => hq z (List.mem_cons_of_mem _ hz))
    refine ⟨b, hb', ?_⟩
    rw [List.cons_append, foldlM_binIns_cons lt y _ acc _ (binIns_eq lt hL)]
    exact h

/-- The first comparison that raises: `x`, the first element outside `Q`, against an element of
`Q` already handled. -/
theorem listSort_err (p : List α) (hne : p ≠ []) (hp : ∀ z ∈ p, Q z) :
    ∃ b, Q b ∧ listSort lt (p ++ x :: s) = .error (E x b) := by
  obtain ⟨x0, p', rfl⟩ := List.exists_cons_of_ne_nil hne
  have hlen : ¬ (x0 :: p' ++ x :: s).length < 2 := by
    simp only [List.cons_append, List.length_cons, List.length_append]; omega
  rcases countRun_err lt E Q x s hok herr x0 p' hp with ⟨b, hb, h⟩ | ⟨run, q2, h, h1, h2, h3⟩
  · exact ⟨b, hb, listSort_e lt hlen h⟩
  · obtain ⟨b, hb, h'⟩ := fold_err lt E Q x s hok herr q2 run h1 h2 h3
    exact ⟨b, hb, by rw [listSort_run lt hlen h]; exact h'⟩

end err2

/-! ## A comparison that never raises: the sorted list -/

section ok
variable (f : α → α → Bool) (P : α → Prop)
  (hlt : ∀ a b, P a → P b → lt a b = .ok (f a b)) (ho : StrictTotal f P)
  (hirr : ∀ a, P a → f a a = false)

include ho hirr in
theorem asym_of (a b : α) (ha : P a) (hb : P b) (h1 : f a b = true) (h2 : f b a = true) : False := by
  have := ho.trans a b a ha hb ha h1 h2
  rw [hirr a ha] at this; cases this

include ho in
theorem gt_of_not_lt (a b : α) (ha : P a) (hb : P b) (hab : a ≠ b) (h : f a b = false) :
    f b a = true := by
  rcases ho.total a b ha hb hab with h' | h'
  · rw [h] at h'; cases h'
  · exact h'

theorem srt_take_get (a : List α) (h : a.Pairwise (fun a b => f a b = true)) (M : Nat)
    (hM : M < a.length) : ∀ z ∈ a.take M, f z a[M] = true := by
  intro z hz
  have h' := h
  rw [← List.take_append_drop M a, List.pairwise_append] at h'
  exact h'.2.2 z hz a[M] (by rw [List.drop_eq_getElem_cons hM]; exact List.mem_cons_self ..)

theorem srt_get_drop (a : List α) (h : a.Pairwise (fun a b => f a b = true)) (M : Nat)
    (hM : M < a.length) : ∀ z ∈ a.drop (M + 1), f a[M] z = true := by
  have h' : (a.drop M).Pairwise (fun a b => f a b = true) := h.sublist (List.drop_sublist M a)
  rw [List.drop_eq_getElem_cons hM, List.pairwise_cons] at h'
  exact h'.1

theorem mem_take_succ (a : List α) (M : Nat) (hM : M < a.length) (z : α) (h : z ∈ a.take (M + 1)) :
    z ∈ a.take M ∨ z = a[M] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hM, List.mem_append] at h
  rcases h with h | h
  · exact Or.inl h
  · right; simpa using h

include hlt ho in
theorem bsearch_ok (p : α) (a : List α) (hs : a.Pairwise (fun a b => f a b = true))
    (ha : ∀ z ∈ a, P z) (hp : P p) (hpa : p ∉ a) :
    ∀ (fuel L R : Nat), L < R → R ≤ a.length → R - L < fuel →
      (∀ z ∈ a.take L, f z p = true) → (∀ z ∈ a.drop R, f p z = true) →
      ∃ L', bsearch lt p a fuel L R = .ok L' ∧ (∀ z ∈ a.take L', f z p = true) ∧
        (∀ z ∈ a.drop L', f p z = true) := by
  intro fuel
  induction fuel with
  | zero => intro L R _ _ h; omega
  | succ fuel ih =>
    intro L R hLR hRa hf hL hR
    have hM : (L + R) / 2 < a.length := by omega
    have hgd : a.getD ((L + R) / 2) p = a[(L + R) / 2] := getD_eq _ _ _ hM
    have hmem : a[(L + R) / 2] ∈ a := List.getElem_mem hM
    have hPM := ha _ hmem
    have hcmp : lt p (a.getD ((L + R) / 2) p) = .ok (f p a[(L + R) / 2]) := by
      rw [hgd]; exact hlt p _ hp hPM
    cases hfv : f p a[(L + R) / 2] with
    | true =>
      rw [hfv] at hcmp
      rw [bsearch_t lt hcmp]
      have hdrop : ∀ z ∈ a.drop ((L + R) / 2), f p z = true := by
        intro z hz
        rw [List.drop_eq_getElem_cons hM] at hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hfv
        · exact ho.trans _ _ _ hp hPM (ha z (List.mem_of_mem_drop hz)) hfv
            (srt_get_drop f a hs _ hM z hz)
      by_cases hLM : L < (L + R) / 2
      · rw [if_pos hLM]
        exact ih L ((L + R) / 2) hLM (by omega) (by omega) hL hdrop
      · rw [if_neg hLM]
        have hLe : L = (L + R) / 2 := by omega
        refine ⟨L, rfl, hL, ?_⟩
        rw [hLe]; exact hdrop
    | false =>
      rw [hfv] at hcmp
      rw [bsearch_f lt hcmp]
      have hne : p ≠ a[(L + R) / 2] := fun e => hpa (e ▸ hmem)
      have hgt := gt_of_not_lt f P ho _ _ hp hPM hne hfv
      have htake : ∀ z ∈ a.take ((L + R) / 2 + 1), f z p = true := by
        intro z hz
        rcases mem_take_succ a _ hM z hz with hz | rfl
        · exact ho.trans _ _ _ (ha z (List.mem_of_mem_take hz)) hPM hp
            (srt_take_get f a hs _ hM z hz) hgt
        · exact hgt
      by_cases hMR : (L + R) / 2 + 1 < R
      · rw [if_pos hMR]
        exact ih ((L + R) / 2 + 1) R hMR hRa (by omega) htake hR
      · rw [if_neg hMR]
        have hRe : (L + R) / 2 + 1 = R := by omega
        refine ⟨_, rfl, htake, ?_⟩
        rw [hRe]; exact hR

include hlt ho in
theorem binIns_ok (a : List α) (hne : a ≠ []) (hs : a.Pairwise (fun a b => f a b = true))
    (ha : ∀ z ∈ a, P z) (p : α) (hp : P p) (hpa : p ∉ a) :
    ∃ out, binIns lt a p = .ok out ∧ out.Perm (p :: a) ∧ out.Pairwise (fun a b => f a b = true) := by
  have hlen : 0 < a.length := len_pos_of_ne _ hne
  obtain ⟨L, h, h1, h2⟩ := bsearch_ok lt f P hlt ho p a hs ha hp hpa (a.length + 1) 0 a.length
    hlen (Nat.le_refl _) (by omega) (by simp) (by simp)
  refine ⟨a.take L ++ p :: a.drop L, binIns_eq lt h, ?_, ?_⟩
  · have := (List.perm_middle (a := p) (l₁ := a.take L) (l₂ := a.drop L))
    rwa [List.take_append_drop] at this
  · have hs' := hs
    rw [← List.take_append_drop L a, List.pairwise_append] at hs'
    rw [List.pairwise_append]
    refine ⟨hs'.1, List.Pairwise.cons h2 hs'.2.1, ?_⟩
    intro z hz w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact h1 z hz
    · exact hs'.2.2 z hz w hw

include hlt ho in
theorem fold_ok : ∀ (q acc : List α), acc ≠ [] → acc.Pairwise (fun a b => f a b = true) →
    (∀ z ∈ acc ++ q, P z) → (acc ++ q).Nodup →
    ∃ out, q.foldlM (binIns lt) acc = .ok out ∧ out.Perm (acc ++ q) ∧
      out.Pairwise (fun a b => f a b = true) := by
  intro q
  induction q with
  | nil => intro acc _ hs _ _; exact ⟨acc, rfl, by simp, hs⟩
  | cons y q ih =>
    intro acc hne hs hP hn
    have hy : P y := hP y (by simp)
    have hya : y ∉ acc := by
      intro h
      rw [List.nodup_append] at hn
      exact hn.2.2 y h y (by simp) rfl
    obtain ⟨o1, h1, hp1, hs1⟩ := binIns_ok lt f P hlt ho acc hne hs
      (fun z hz => hP z (List.mem_append_left _ hz)) y hy hya
    have hperm : (o1 ++ q).Perm (acc ++ y :: q) :=
      (hp1.append_right q).trans (by simpa using (List.perm_middle (a := y) (l₁ := acc) (l₂ := q)).symm)
    have hne1 : o1 ≠ [] := by
      intro e; rw [e] at hp1; exact absurd hp1.length_eq (by simp)
    obtain ⟨out, h2, hp2, hs2⟩ := ih o1 hne1 hs1 (fun z hz => hP z (hperm.mem_iff.mp hz))
      (hperm.nodup_iff.mpr hn)
    exact ⟨out, by rw [foldlM_binIns_cons lt y q acc o1 h1]; exact h2, hp2.trans hperm, hs2⟩

include hlt ho in
theorem scanAsc_ok : ∀ (ys : List α) (last : α), P last → (∀ y ∈ ys, P y) → (last :: ys).Nodup →
    ∃ t r, scanAsc lt last ys = .ok (t, r) ∧ t ++ r = ys ∧
      (last :: t).Pairwise (fun a b => f a b = true) ∧
      (∀ y ys', r = y :: ys' → f y (t.getLastD last) = true) := by
  intro ys
  induction ys with
  | nil => intro last _ _ _; exact ⟨[], [], rfl, rfl, by simp, by simp⟩
  | cons y ys ih =>
    intro last hl hys hn
    have hy : P y := hys y (by simp)
    have hcmp := hlt y last hy hl
    cases hfv : f y last with
    | true =>
      rw [hfv] at hcmp
      refine ⟨[], y :: ys, scanAsc_t lt hcmp, rfl, by simp, ?_⟩
      intro y' ys' e; cases e; exact hfv
    | false =>
      rw [hfv] at hcmp
      have hne : y ≠ last := by
        intro e; subst e; simp at hn
      have hgt := gt_of_not_lt f P ho _ _ hy hl hne hfv
      obtain ⟨t, r, h, e, hs, hr⟩ := ih y hy (fun z hz => hys z (List.mem_cons_of_mem _ hz))
        (List.nodup_cons.mp hn).2
      refine ⟨y :: t, r, scanAsc_f lt hcmp h, by rw [← e]; rfl, ?_, ?_⟩
      · refine List.Pairwise.cons ?_ hs
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hgt
        · have hzt : z ∈ ys := by rw [← e]; exact List.mem_append_left _ hz
          exact ho.trans _ _ _ hl hy (hys z (List.mem_cons_of_mem _ hzt)) hgt
            (List.rel_of_pairwise_cons hs hz)
      · intro y' ys' e'
        rw [List.getLastD_cons]
        exact hr y' ys' e'

include hlt ho in
theorem scanDesc_ok : ∀ (ys arr : List α) (prev : α), (∀ z ∈ arr ++ ys, P z) → (arr ++ ys).Nodup →
    arr.Pairwise (fun a b => f b a = true) → (∃ init, arr = init ++ [prev]) →
    ∃ arr' r, scanDesc lt arr 0 prev ys = .ok (arr', 0, r) ∧ arr' ++ r = arr ++ ys ∧
      arr'.Pairwise (fun a b => f b a = true) ∧ (∃ ext, arr' = arr ++ ext) := by
  intro ys
  induction ys with
  | nil => intro arr prev _ _ hd _; exact ⟨arr, [], rfl, rfl, hd, [], by simp⟩
  | cons y ys ih =>
    intro arr prev hP hn hd ⟨init, hinit⟩
    have hy : P y := hP y (by simp)
    have hprev : prev ∈ arr := by rw [hinit]; simp
    have hpv : P prev := hP prev (List.mem_append_left _ hprev)
    have hcmp := hlt y prev hy hpv
    have hne : y ≠ prev := by
      intro e; subst e
      rw [List.nodup_append] at hn
      exact hn.2.2 y hprev y (by simp) rfl
    cases hfv : f y prev with
    | true =>
      rw [hfv] at hcmp
      have hd' : (arr ++ [y]).Pairwise (fun a b => f b a = true) := by
        rw [List.pairwise_append]
        refine ⟨hd, by simp, ?_⟩
        intro a ha b hb
        rw [List.mem_singleton.mp hb]
        by_cases hap : a = prev
        · rw [hap]; exact hfv
        · have ha' : a ∈ init := by
            rw [hinit] at ha
            rcases List.mem_append.mp ha with h | h
            · exact h
            · exact absurd (List.mem_singleton.mp h) hap
          have hd2 := hd
          rw [hinit, List.pairwise_append] at hd2
          exact ho.trans _ _ _ hy hpv (hP a (List.mem_append_left _ ha)) hfv
            (hd2.2.2 a ha' prev (by simp))
      obtain ⟨arr', r, h, e, hd'', ext, hext⟩ := ih (arr ++ [y]) y (by simpa using hP)
        (by simpa using hn) hd' ⟨arr, rfl⟩
      refine ⟨arr', r, ?_, by rw [e]; simp, hd'', [y] ++ ext, by rw [hext]; simp⟩
      rw [scanDesc_t lt hcmp, revLastNeq_zero]
      exact h
    | false =>
      rw [hfv] at hcmp
      have hgt := gt_of_not_lt f P ho _ _ hy hpv hne hfv
      have hcmp2 : lt prev y = .ok true := by rw [hlt prev y hpv hy, hgt]
      exact ⟨arr, y :: ys, scanDesc_ft lt hcmp hcmp2, rfl, hd, [], by simp⟩

include hlt ho in
theorem descRun_ok (x y : α) (ys : List α) (hP : ∀ z ∈ x :: y :: ys, P z)
    (hn : (x :: y :: ys).Nodup) (hyx : f y x = true) :
    ∃ run rest, descRun lt [x] y ys = .ok (run, rest) ∧ (run ++ rest).Perm (x :: y :: ys) ∧
      run.Pairwise (fun a b => f a b = true) ∧ run ≠ [] := by
  obtain ⟨arr, r, h, e, hd, ext, hext⟩ := scanDesc_ok lt f P hlt ho ys [x, y] y (by simpa using hP)
    (by simpa using hn) (by simp [hyx]) ⟨[x], rfl⟩
  have harr : arr ≠ [] := by rw [hext]; simp
  have harr' : arr.reverse ≠ [] := by simpa using harr
  have hsr : arr.reverse.Pairwise (fun a b => f a b = true) := List.pairwise_reverse.mpr hd
  obtain ⟨init, hinit⟩ := exists_init_getLastD arr.reverse y harr'
  obtain ⟨m, hm⟩ : ∃ m, arr.reverse.getLastD y = m := ⟨_, rfl⟩
  rw [hm] at hinit
  have hmem : m ∈ arr := List.mem_reverse.mp (hm ▸ getLastD_mem_of_ne _ _ harr')
  have hPall : ∀ z ∈ arr ++ r, P z := by rw [e]; simpa using hP
  have hnall : (arr ++ r).Nodup := by rw [e]; simpa using hn
  have hmr : (m :: r).Nodup := by
    have h' := hnall
    rw [List.nodup_append] at h'
    exact List.nodup_cons.mpr ⟨fun hmr => h'.2.2 m hmem m hmr rfl, h'.2.1⟩
  obtain ⟨t, r2, h2, e2, hs2, -⟩ := scanAsc_ok lt f P hlt ho r m
    (hPall m (List.mem_append_left _ hmem)) (fun z hz => hPall z (List.mem_append_right _ hz)) hmr
  have h2' : scanAsc lt ((revLastNeq arr 0).reverse.getLastD y) r = .ok (t, r2) := by
    rw [revLastNeq_zero, hm]; exact h2
  refine ⟨arr.reverse ++ t, r2, ?_, ?_, ?_, by simp [harr]⟩
  · have := descRun_ok_eq lt (show scanDesc lt ([x] ++ [y]) 0 y ys = _ from h) h2'
    rw [revLastNeq_zero] at this
    exact this
  · rw [List.append_assoc, e2, show x :: y :: ys = arr ++ r by rw [e]; rfl]
    exact (List.reverse_perm arr).append_right r
  · rw [List.pairwise_append]
    refine ⟨hsr, (List.pairwise_cons.mp hs2).2, ?_⟩
    intro a ha b hb
    have hmb : f m b = true := List.rel_of_pairwise_cons hs2 hb
    by_cases ham : a = m
    · rw [ham]; exact hmb
    · have ha' : a ∈ init := by
        rw [hinit] at ha
        rcases List.mem_append.mp ha with h' | h'
        · exact h'
        · exact absurd (List.mem_singleton.mp h') ham
      have hs3 := hsr
      rw [hinit, List.pairwise_append] at hs3
      have hbr : b ∈ r := by rw [← e2]; exact List.mem_append_left _ hb
      have haa : a ∈ arr := List.mem_reverse.mp (by rw [hinit]; exact List.mem_append_left _ ha')
      exact ho.trans _ _ _ (hPall a (List.mem_append_left _ haa))
        (hPall m (List.mem_append_left _ hmem))
        (hPall b (List.mem_append_right _ hbr)) (hs3.2.2 a ha' m (by simp)) hmb

include hlt ho in
theorem countRun_ok (l : List α) (hne : l ≠ []) (hP : ∀ z ∈ l, P z) (hn : l.Nodup) :
    ∃ run rest, countRun lt l = .ok (run, rest) ∧ (run ++ rest).Perm l ∧
      run.Pairwise (fun a b => f a b = true) ∧ run ≠ [] := by
  obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hx : P x := hP x (by simp)
  obtain ⟨t, r, h, e, hs, hr⟩ := scanAsc_ok lt f P hlt ho xs x hx
    (fun z hz => hP z (List.mem_cons_of_mem _ hz)) hn
  cases r with
  | nil =>
    refine ⟨x :: t, [], countRun_all lt h, ?_, hs, by simp⟩
    rw [List.append_nil] at e; rw [e, List.append_nil]
  | cons y ys =>
    cases t with
    | nil =>
      rw [List.nil_append] at e
      subst e
      obtain ⟨run, rest, h', hp', hs', hne'⟩ := descRun_ok lt f P hlt ho x y ys hP hn
        (by simpa using hr y ys rfl)
      exact ⟨run, rest, by rw [countRun_one lt h]; exact h', hp', hs', hne'⟩
    | cons a t =>
      have hlast : (x :: a :: t).getLastD x ∈ a :: t := by
        rw [List.getLastD_cons]; exact getLastD_mem_of_ne _ x (List.cons_ne_nil _ _)
      have hxl : f x ((x :: a :: t).getLastD x) = true := List.rel_of_pairwise_cons hs hlast
      have hPl : P ((x :: a :: t).getLastD x) :=
        hP _ (List.mem_cons_of_mem _ (by rw [← e]; exact List.mem_append_left _ hlast))
      have hcmp : lt x ((x :: a :: t).getLastD x) = .ok true := by rw [hlt x _ hx hPl, hxl]
      exact ⟨x :: a :: t, y :: ys, countRun_up lt h hcmp, by rw [← e]; rfl, hs, by simp⟩

include hlt ho in
theorem listSort_ok (l : List α) (hP : ∀ z ∈ l, P z) (hn : l.Nodup) :
    ∃ out, listSort lt l = .ok out ∧ out.Perm l ∧ out.Pairwise (fun a b => f a b = true) := by
  by_cases hlen : l.length < 2
  · refine ⟨l, by simp only [listSort, hlen, ite_true], List.Perm.refl l, ?_⟩
    match l, hlen with
    | [], _ => simp
    | [a], _ => simp
  · have hne : l ≠ [] := by intro e; rw [e] at hlen; simp at hlen
    obtain ⟨run, rest, h, hp, hs, hrne⟩ := countRun_ok lt f P hlt ho l hne hP hn
    obtain ⟨out, h2, hp2, hs2⟩ := fold_ok lt f P hlt ho rest run hrne hs
      (fun z hz => hP z (hp.mem_iff.mp hz)) (hp.nodup_iff.mpr hn)
    exact ⟨out, by rw [listSort_run lt hlen h]; exact h2, hp2.trans hp, hs2⟩

include ho hirr in
theorem eq_of_srt : ∀ (l1 l2 : List α), (∀ z ∈ l1, P z) → (∀ z ∈ l2, P z) →
    l1.Pairwise (fun a b => f a b = true) → l2.Pairwise (fun a b => f a b = true) →
    (∀ z, z ∈ l1 ↔ z ∈ l2) → l1 = l2 := by
  intro l1
  induction l1 with
  | nil => intro l2 _ _ _ _ h; cases l2 with
    | nil => rfl
    | cons y ys => exact absurd ((h y).mpr (by simp)) (by simp)
  | cons x xs ih =>
    intro l2 hP1 hP2 h1 h2 h
    cases l2 with
    | nil => exact absurd ((h x).mp (by simp)) (by simp)
    | cons y ys =>
      have hx : P x := hP1 x (by simp)
      have hy : P y := hP2 y (by simp)
      have hxy : x = y := by
        rcases List.mem_cons.mp ((h x).mp (by simp)) with e | hx'
        · exact e
        · rcases List.mem_cons.mp ((h y).mpr (by simp)) with e | hy'
          · exact e.symm
          · exact (asym_of f P ho hirr x y hx hy (List.rel_of_pairwise_cons h1 hy')
              (List.rel_of_pairwise_cons h2 hx')).elim
      subst hxy
      rw [ih ys (fun z hz => hP1 z (List.mem_cons_of_mem _ hz))
        (fun z hz => hP2 z (List.mem_cons_of_mem _ hz))
        (List.pairwise_cons.mp h1).2 (List.pairwise_cons.mp h2).2 (fun z => ?_)]
      have hz := h z
      simp only [List.mem_cons] at hz
      constructor
      · intro hzx
        rcases hz.mp (Or.inr hzx) with e | e
        · subst e
          have := List.rel_of_pairwise_cons h1 hzx
          rw [hirr z hx] at this; cases this
        · exact e
      · intro hzy
        rcases hz.mpr (Or.inr hzy) with e | e
        · subst e
          have := List.rel_of_pairwise_cons h2 hzy
          rw [hirr z hx] at this; cases this
        · exact e

include hlt ho hirr in
/-- With a comparison that never raises and is a strict total order on distinct elements,
`listSort` returns the sorted list. -/
theorem listSort_eq (l : List α) (hP : ∀ z ∈ l, P z) (hn : l.Nodup) :
    listSort lt l = .ok (isortB f l) := by
  obtain ⟨out, h, hp, hs⟩ := listSort_ok lt f P hlt ho l hP hn
  rw [h]
  congr 1
  apply eq_of_srt f P ho hirr out (isortB f l) (fun z hz => hP z (hp.mem_iff.mp hz))
    (fun z hz => hP z ((mem_isortB f l z).mp hz)) hs (isortB_pairwise f P ho l hP hn)
  intro z; rw [hp.mem_iff, mem_isortB]

end ok
end

end PyLean.Ipaddress

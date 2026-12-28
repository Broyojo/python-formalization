import PyLean.CoreLibs.CalStat.Dist
import PyLean.CoreLibs.ValMod.StVal

/-! The functions that statistics.kde returns, on actual ints and floats: the sum over the data near x, not over a slice of a sorted list. The body is that of CoreLibs/CalStat/Dist.lean. -/

namespace PyLean.CoreLibs.ValMod.Kd
open PyLean PyLean.ListSort PyLean.CoreLibs.CalStat PyLean.CoreLibs.ValMod.St

abbrev Fn := Libm → List PyN → List PyN → Val → String → Bool → Val → Py Val
/-- K((x - x_i) / h) for each item in turn -/
def terms (K : Flt → Py Flt) (h x : Val) (l : List PyN) : Py (List Flt) := l.mapM fun p => do K (← scaledT x p.v h)
/-- The items between two numbers, the ends included -/
def between (D : List PyN) (lo hi : Rat) : List PyN := D.filter fun p => decide (lo ≤ qOf p.v ∧ qOf p.v ≤ hi)
/-- An int, or a float that is neither infinite nor NaN -/
def IF (v : Val) : Prop := Real v ∧ ((∃ i, v = .int i) ∨ ∃ x, v = .flt x)
/-- The function that kde(data, h, kernel, cumulative=cum) gives, called at x when the list is data' -/
def KdeLaw (f : Fn) : Prop := ∀ L data data' h kernel cum x, (∀ y ∈ data, IF y.v) → (∀ y ∈ data', IF y.v) → IF h → IF x →
  (∀ e, kdeSpec L data h kernel = .error e → f L data data' h kernel cum x = .error e) ∧
  ∀ k, kdeSpec L data h kernel = .ok k →
    (k.support = none → f L data data' h kernel cum x = if cum then (do vdiv (sumF 0 (← terms k.cdf h x data')) (.int data'.length))
      else (do vdiv (sumF 0 (← terms k.pdf h x data')) (← vmul (.int data'.length) h))) ∧
    ∀ s bw lo hi, k.support = some s → vmul h (.flt s) = .ok bw → vsub x bw = .ok lo → vadd x bw = .ok hi → Real lo → Real hi →
      ∃ near, near.Perm (between (if data'.length = data.length then data else data') (qOf lo) (qOf hi)) ∧ near.Pairwise (fun a b => qOf a.v ≤ qOf b.v) ∧
        (qOf lo ≤ qOf hi → f L data data' h kernel cum x = if cum then (do vdiv (sumF (less (if data'.length = data.length then data else data') (qOf lo)) (← terms k.cdf h x near)) (.int data'.length))
          else (do vdiv (sumF 0 (← terms k.pdf h x near)) (← vmul (.int data'.length) h)))

theorem take_down {α : Type} (p : α → Bool) : ∀ (l : List α), l.Pairwise (fun a b => p b = true → p a = true) → l.take (l.countP p) = l.filter p ∧ l.drop (l.countP p) = l.filter fun a => !p a
  | [], _ => ⟨rfl, rfl⟩
  | a :: l, h => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    have ih := take_down p l h2
    cases hp : p a with
    | true => rw [List.countP_cons_of_pos hp]; simp [hp, ih.1, ih.2]
    | false =>
      have h0 : ∀ b ∈ l, p b = false := fun b hb => by cases hc : p b with | false => rfl | true => rw [h1 b hb hc] at hp; cases hp
      have h3 : l.countP p = 0 := by rw [List.countP_eq_zero]; intro b hb; simp [h0 b hb]
      rw [List.countP_cons_of_neg (by simp [hp]), h3]
      refine ⟨?_, ?_⟩
      · symm; simp only [List.take_zero, List.filter_eq_nil_iff]; intro b hb; rcases List.mem_cons.1 hb with rfl | hb <;> simp [*]
      · symm; simp only [List.drop_zero, List.filter_eq_self]; intro b hb; rcases List.mem_cons.1 hb with rfl | hb <;> simp [*]

/-- The slice between the two bisections is what lies between the two numbers. -/
theorem slice_is (D s : List PyN) (hp : s.Perm D) (hw : s.Pairwise fun a b => qOf a.v ≤ qOf b.v) (hR : ∀ y ∈ D, Real y.v) (lo hi : Val) (hl : Real lo) (hh : Real hi) (hle : qOf lo ≤ qOf hi) :
    bisectLeft (fun a b : PyN => vlt a.v b.v) s lo.toN = less D (qOf lo) ∧
    (s.take (bisectRight (fun a b : PyN => vlt a.v b.v) s hi.toN)).drop (less D (qOf lo)) = between s (qOf lo) (qOf hi) := by
  have hS : ∀ y ∈ s, Real y.v := fun y hy => hR y (hp.mem_iff.1 hy)
  have d1 : s.Pairwise (fun a b : PyN => decide (qOf b.v < qOf lo) = true → decide (qOf a.v < qOf lo) = true) := hw.imp fun {a b} hab h => by simp at h ⊢; grind
  have d2 : s.Pairwise (fun a b : PyN => decide (qOf b.v ≤ qOf hi) = true → decide (qOf a.v ≤ qOf hi) = true) := hw.imp fun {a b} hab h => by simp at h ⊢; grind
  have c1 := cnt_iff (fun y : PyN => decide (qOf y.v < qOf lo)) s d1
  have c2 := cnt_iff (fun y : PyN => decide (qOf y.v ≤ qOf hi)) s d2
  have e1 : less D (qOf lo) = s.countP (fun y : PyN => decide (qOf y.v < qOf lo)) := (hp.countP_eq _).symm
  have b1 : bisectLeft (fun a b : PyN => vlt a.v b.v) s lo.toN = less D (qOf lo) := by
    rw [e1]; unfold bisectLeft
    exact left_at _ s _ _ (fun k hk => by show vlt _ lo = true ↔ _; rw [vlt_real (hS _ (List.getElem_mem hk)) hl]; exact c1 k hk) _ _ _ (by omega) List.countP_le_length (Nat.le_refl _) (by omega)
  have b2 : bisectRight (fun a b : PyN => vlt a.v b.v) s hi.toN = s.countP (fun y : PyN => decide (qOf y.v ≤ qOf hi)) := by
    unfold bisectRight
    exact right_at _ s _ _ (fun k hk => by show vlt hi _ = false ↔ _; rw [vlt_real hh (hS _ (List.getElem_mem hk)), ← c2 k hk]; simp; grind) _ _ _ (by omega) List.countP_le_length (Nat.le_refl _) (by omega)
  refine ⟨b1, ?_⟩
  rw [b2, (take_down _ s d2).1, e1]
  have e2 : s.countP (fun y : PyN => decide (qOf y.v < qOf lo)) = (s.filter fun y : PyN => decide (qOf y.v ≤ qOf hi)).countP fun y : PyN => decide (qOf y.v < qOf lo) := by
    rw [List.countP_filter]; apply List.countP_congr; intro y _; simp; grind
  rw [e2, (take_down _ _ (d1.filter _)).2, List.filter_filter]
  unfold between
  apply List.filter_congr; intro y _
  by_cases h1 : qOf lo ≤ qOf y.v <;> by_cases h2 : qOf y.v ≤ qOf hi <;> simp [h1, h2] <;> grind

theorem ofNat_err {α : Type} (m : Py α) (e : PyExc) (h : m = .error e) (k : α → Py Val) : (m >>= k) = .error e := by rw [h]; rfl
theorem kdeLaw_proven : KdeLaw kdeAt := by
  intro L data data' h kernel cum x hD hD' _ _
  refine ⟨fun e he => by unfold kdeAt; exact ofNat_err _ _ he _, fun k hk => ⟨fun hs => ?_, ?_⟩⟩
  · unfold kdeAt
    dsimp only [bind, Except.bind]
    rw [hk]; dsimp only; rw [hs]; dsimp only [pure, Except.pure]
    cases cum
    · simp only [Bool.false_eq_true, if_false]; unfold kdePdf; rw [hs]; rfl
    · simp only [if_true]; unfold kdeCdf; rw [hs]; rfl
  · replace hD := fun y hy => (hD y hy).1
    replace hD' := fun y hy => (hD' y hy).1
    intro s bw lo hi hs hb hlo hhi rlo rhi
    obtain ⟨s1, a1, p1, w1⟩ := sorted_real data hD
    obtain ⟨s2, a2, p2, w2⟩ := sorted_real data' hD'
    obtain ⟨S, a3, p3, w3, hR⟩ : ∃ S, kdeRefresh ⟨data.length, s1⟩ data' = .ok ⟨data'.length, S⟩ ∧ S.Perm (if data'.length = data.length then data else data') ∧ S.Pairwise (fun a b => qOf a.v ≤ qOf b.v) ∧ ∀ y ∈ (if data'.length = data.length then data else data'), Real y.v := by
      unfold kdeRefresh
      by_cases hl : data'.length = data.length
      · rw [if_neg (by simp [hl]), if_pos hl]; exact ⟨s1, by rw [hl], p1, w1, hD⟩
      · rw [if_pos (by simpa using hl), if_neg hl]
        exact ⟨s2, by dsimp only [bind, Except.bind]; rw [a2]; rfl, p2, w2, hD'⟩
    refine ⟨between S (qOf lo) (qOf hi), p3.filter _, w3.filter _, fun hle => ?_⟩
    obtain ⟨b1, b2⟩ := slice_is _ S p3 w3 hR lo hi rlo rhi hle
    have sup : supported S x bw = .ok (less (if data'.length = data.length then data else data') (qOf lo), between S (qOf lo) (qOf hi)) := by
      unfold supported; dsimp only [bind, Except.bind]
      rw [hlo]; dsimp only; rw [hhi]; dsimp only; rw [b1, b2]; rfl
    unfold kdeAt
    dsimp only [bind, Except.bind]
    rw [hk]; dsimp only; rw [hs]; dsimp only; rw [a1]; dsimp only [pure, Except.pure]
    cases cum
    · simp only [Bool.false_eq_true, if_false]
      unfold kdePdf; rw [hs]; dsimp only [bind, Except.bind]
      rw [a3]; dsimp only; rw [hb]; dsimp only; rw [sup]; rfl
    · simp only [if_true]
      unfold kdeCdf; rw [hs]; dsimp only [bind, Except.bind]
      rw [a3]; dsimp only; rw [hb]; dsimp only; rw [sup]; rfl

/-! ### Wrong functions -/
/-- The sum with another window and another divisor -/
def kdeBy (win : Rat → Rat → Rat → Bool) (cnt : Nat → Nat) (stale : Bool) (div : Nat → Val → Py Val) : Fn := fun L data data' h kernel cum x => do
  let k ← kdeSpec L data h kernel
  match k.support with
  | none => kdeAt L data data' h kernel cum x
  | some s =>
    let D := if stale && data'.length = data.length then data else data'
    let bw ← vmul h (.flt s)
    let lo ← vsub x bw
    let hi ← vadd x bw
    let near := (← pySorted D).filter fun p => win (qOf lo) (qOf hi) (qOf p.v)
    if cum then vdiv (sumF (cnt (less D (qOf lo))) (← terms k.cdf h x near)) (.int data'.length)
    else vdiv (sumF 0 (← terms k.pdf h x near)) (← div data'.length h)
def inW (lo hi q : Rat) : Bool := decide (lo ≤ q ∧ q ≤ hi)
/-- divides by n instead of n * h -/
def kd_w1 := kdeBy inW id true fun n _ => .ok (.int n)
/-- takes only the items up to x + h, not from x - h -/
def kd_w2 := kdeBy (fun _ hi q => decide (q ≤ hi)) id true fun n h => vmul (.int n) h
/-- forgets the items below the window in the cumulative sum -/
def kd_w3 := kdeBy inW (fun _ => 0) true fun n h => vmul (.int n) h
/-- leaves the items at the ends out -/
def kd_w4 := kdeBy (fun lo hi q => decide (lo < q ∧ q < hi)) id true fun n h => vmul (.int n) h
def L0 : Libm := ⟨id, id, id, id, id, id, id, id, id, id, fun x _ => x⟩
def ints (l : List Int) : List PyN := l.map fun i => (Val.int i).toN
def isF (r : Py Val) (x : Rat) : Bool := match r with | .ok (.flt y) => decide (y = .fin x) | _ => false
/-- The rectangular kernel with h = 2 on 0, 3, 5, 9 at 5: the items 3 and 5 are near, as 1/2 + 1/2 over 8, and 0 is below. -/
theorem kd_no (f : Fn) (cum : Bool) (h : isF (f L0 (ints [0, 9, 5, 3]) (ints [0, 9, 5, 3]) (.int 2) "rectangular" cum (.int 5)) (if cum then 5 / 8 else 1 / 8) = false) : ¬KdeLaw f := by
  intro hf
  have hk : kdeSpec L0 (ints [0, 9, 5, 3]) (.int 2) "rectangular" = .ok rectangularKernel := by rfl
  have r1 : ∀ y ∈ ints [0, 9, 5, 3], Real y.v := by unfold Real; decide +kernel
  have r0 : ∀ y ∈ ints [0, 9, 5, 3], IF y.v := fun y hy => ⟨r1 y hy, .inl (by obtain ⟨i, _, rfl⟩ := List.mem_map.1 hy; exact ⟨i, rfl⟩)⟩
  obtain ⟨near, h1, h2, h3⟩ := ((hf L0 (ints [0, 9, 5, 3]) (ints [0, 9, 5, 3]) (.int 2) "rectangular" cum (.int 5) r0 r0 ⟨by unfold Real; decide +kernel, .inl ⟨_, rfl⟩⟩ ⟨by unfold Real; decide +kernel, .inl ⟨_, rfl⟩⟩).2 _ hk).2 Flt.one (.flt (.fin 2)) (.flt (.fin 3)) (.flt (.fin 7)) rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold Real; decide +kernel) (by unfold Real; decide +kernel)
  have h4 := h3 (by decide +kernel)
  rw [show between (if (ints [0, 9, 5, 3]).length = (ints [0, 9, 5, 3]).length then ints [0, 9, 5, 3] else ints [0, 9, 5, 3]) (qOf (.flt (.fin 3))) (qOf (.flt (.fin 7))) = ints [5, 3] by decide +kernel] at h1
  have h5 : near = ints [3, 5] := by
    have hl := h1.length_eq
    match near, hl with
    | [a, b], _ =>
      have m1 := h1.mem_iff.1 (show a ∈ [a, b] by simp)
      have m2 := h1.mem_iff.1 (show b ∈ [a, b] by simp)
      have m3 := h1.mem_iff.2 (show (Val.int 3).toN ∈ ints [5, 3] by decide +kernel)
      have m4 := h1.mem_iff.2 (show (Val.int 5).toN ∈ ints [5, 3] by decide +kernel)
      have m5 := (List.pairwise_cons.1 h2).1 b (by simp)
      have ne : (Val.int 5).toN ≠ (Val.int 3).toN := by decide +kernel
      have lt : ¬qOf (Val.int 5).toN.v ≤ qOf (Val.int 3).toN.v := by decide +kernel
      have q : ints [3, 5] = [(Val.int 3).toN, (Val.int 5).toN] := rfl
      have q' : ints [5, 3] = [(Val.int 5).toN, (Val.int 3).toN] := rfl
      rw [q'] at m1 m2
      rw [q]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m1 m2 m3 m4
      grind
  subst h5
  rw [h4] at h
  revert h; cases cum <;> decide +kernel
theorem kd_w1_no : ¬KdeLaw kd_w1 := kd_no _ false (by decide +kernel)
theorem kd_w2_no : ¬KdeLaw kd_w2 := kd_no _ false (by decide +kernel)
theorem kd_w3_no : ¬KdeLaw kd_w3 := kd_no _ true (by decide +kernel)
theorem kd_w4_no : ¬KdeLaw kd_w4 := kd_no _ false (by decide +kernel)
/-- The law of the body itself -/
def KdeReal : Prop := KdeLaw kdeAt
theorem kdeReal_proven : KdeReal := kdeLaw_proven
end PyLean.CoreLibs.ValMod.Kd

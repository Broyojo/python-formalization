import PyLean.CoreLibs.CalStat.StatFlt
import PyLean.Ipaddress.SortRefine

/-! median_grouped and _rank of Lib/statistics.py on actual numbers: what they give is said with counts over the data, not with a sorted list. The bodies are those of CoreLibs/CalStat/Stat.lean. -/

namespace PyLean.CoreLibs.ValMod.St
open PyLean PyLean.ListSort PyLean.CoreLibs.CalStat PyLean.Binary64

/-! ### Sorting by any order that a key into the integers gives on the items themselves -/
theorem sort_by {α : Type} (lt : α → α → Bool) (k : α → Int) (xs : List α) (h : ∀ a ∈ xs, ∀ b ∈ xs, lt a b = decide (k a < k b)) :
    (listSort lt xs false).Perm xs ∧ (listSort lt xs false).Pairwise fun a b => k a ≤ k b := by
  have R : Ipaddress.SortRefine.Refines (pureLt lt) (Subtype.val : {x // x ∈ xs} → α) (ltOf fun a => k a.1) (fun _ => False) :=
    ⟨fun a b v hv => by injection hv with hv; rw [← hv, h a.1 a.2 b.1 b.2]; rfl, fun a b e he => by cases he⟩
  have e : xs.attach.map Subtype.val = xs := by simp
  have r := sortIsStableSort_proven {x // x ∈ xs} (fun a => k a.1) xs.attach
  have m : listSort lt xs false = (listSort (ltOf fun a : {x // x ∈ xs} => k a.1) xs.attach false).map Subtype.val := by
    rcases Ipaddress.SortRefine.listSortImplF_ref R xs.attach with ⟨_, h2⟩ | ⟨_, _, h2⟩
    · rw [e] at h2
      unfold listSortImplF at h2
      rw [listSortCntF_pure] at h2
      unfold listSort
      refine h2.trans ?_
      unfold listSortCnt
      split
      · unfold sortCore; rename_i h3; simp only [h3, if_true]
      · rfl
    · exact h2.elim
  rw [m]
  refine ⟨?_, List.pairwise_map.2 r.1⟩
  have := r.2.1.map Subtype.val
  rwa [e] at this

/-- An integer key for finitely many rationals -/
theorem key_of (l : List Rat) : ∃ P : Nat, 0 < P ∧ ∀ q ∈ l, ∃ i : Int, q * (P : Rat) = (i : Rat) := by
  induction l with
  | nil => exact ⟨1, by decide, by simp⟩
  | cons q l ih =>
    obtain ⟨P, hP, h⟩ := ih
    refine ⟨P * q.den, Nat.mul_pos hP q.den_pos, ?_⟩
    intro r hr
    rcases List.mem_cons.1 hr with rfl | hr
    · refine ⟨r.num * P, ?_⟩
      have h2 : r * (r.den : Rat) = (r.num : Rat) := by
        have h3 := Rat.num_divInt_den r
        rw [Rat.divInt_eq_div] at h3
        have h4 : (r.den : Rat) ≠ 0 := by exact_mod_cast r.den_nz
        have h5 := Rat.div_mul_cancel (a := (r.num : Rat)) h4
        rw [show (r.num : Rat) / (r.den : Rat) = r from h3] at h5; exact h5
      push_cast; rw [← h2]; grind
    · obtain ⟨i, hi⟩ := h r hr
      refine ⟨i * q.den, ?_⟩
      push_cast; rw [← hi]; grind
theorem int_key (l : List Rat) : ∃ k : Rat → Int, ∀ a ∈ l, ∀ b ∈ l, (k a < k b ↔ a < b) := by
  obtain ⟨P, hP, h⟩ := key_of l
  have hp : (0 : Rat) < (P : Rat) := by exact_mod_cast hP
  refine ⟨fun q => (q * (P : Rat)).num, fun a ha b hb => ?_⟩
  obtain ⟨i, hi⟩ := h a ha
  obtain ⟨j, hj⟩ := h b hb
  simp only [hi, hj, Rat.num_intCast]
  rw [← Rat.intCast_lt_intCast, ← hi, ← hj]
  exact Rat.mul_lt_mul_right hp

/-! ### Numbers -/
/-- The number that a value is -/
def qOf (v : Val) : Rat := match v.ext with | some (.fin q) => q | _ => 0
/-- An int, a Fraction, or a float or Decimal that is neither infinite nor NaN -/
def Real (v : Val) : Prop := v.ordered = true ∧ v.ext = some (.fin (qOf v))
theorem vlt_real {a b : Val} (ha : Real a) (hb : Real b) : vlt a b = decide (qOf a < qOf b) := by
  obtain ⟨h1, h2⟩ := ha
  obtain ⟨h3, h4⟩ := hb
  cases a <;> cases b <;> first | (cases h1; done) | (cases h3; done) | (unfold vlt; dsimp only; rw [h2, h4]; rfl)
theorem veq_real {a b : Val} (ha : Real a) (hb : Real b) : veq a b = decide (qOf a = qOf b) := by
  obtain ⟨h1, h2⟩ := ha
  obtain ⟨h3, h4⟩ := hb
  cases a <;> cases b <;> first | (cases h1; done) | (cases h3; done) | (unfold veq; dsimp only; rw [h2, h4]; simp)

theorem cnt_iff {α : Type} (p : α → Bool) : ∀ (l : List α), l.Pairwise (fun a b => p b = true → p a = true) → ∀ k (hk : k < l.length), (p l[k] = true ↔ k < l.countP p)
  | [], _, _, hk => by cases hk
  | a :: l, h, k, hk => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    cases hp : p a with
    | true =>
      rw [List.countP_cons_of_pos hp]
      cases k with
      | zero => simp [hp]
      | succ k => simpa using cnt_iff p l h2 k (by simpa using hk)
    | false =>
      have h0 : l.countP p = 0 := by
        rw [List.countP_eq_zero]; intro b hb hc; rw [h1 b hb hc] at hp; cases hp
      rw [List.countP_cons_of_neg (by simp [hp]), h0]
      cases k with
      | zero => simp [hp]
      | succ k =>
        have hk' : k < l.length := by simpa using hk
        have : ¬p l[k] = true := fun hc => by rw [h1 _ (List.getElem_mem hk') hc] at hp; cases hp
        simp [this]

theorem left_at {α : Type} (lt : α → α → Bool) (a : List α) (x : α) (c : Nat) (h : ∀ k (hk : k < a.length), (lt a[k] x = true ↔ k < c)) :
    ∀ f lo hi, lo ≤ c → c ≤ hi → hi ≤ a.length → hi - lo < f → bisectLeftGo lt a x f lo hi = c
  | 0, _, _, _, _, _, h4 => by omega
  | f + 1, lo, hi, h1, h2, h3, h4 => by
    rw [bisectLeftGo]
    split
    · have hm : (lo + hi) / 2 < a.length := by omega
      dsimp only
      rw [List.getElem?_eq_getElem hm]; dsimp only
      split
      · rename_i hv; have := (h _ hm).1 hv; exact left_at lt a x c h f _ _ (by omega) h2 h3 (by omega)
      · rename_i hv; have := mt (h _ hm).2 hv; exact left_at lt a x c h f _ _ h1 (by omega) (by omega) (by omega)
    · omega
theorem right_at {α : Type} (lt : α → α → Bool) (a : List α) (x : α) (c : Nat) (h : ∀ k (hk : k < a.length), (lt x a[k] = false ↔ k < c)) :
    ∀ f lo hi, lo ≤ c → c ≤ hi → hi ≤ a.length → hi - lo < f → bisectRightGo lt a x f lo hi = c
  | 0, _, _, _, _, _, h4 => by omega
  | f + 1, lo, hi, h1, h2, h3, h4 => by
    rw [bisectRightGo]
    split
    · have hm : (lo + hi) / 2 < a.length := by omega
      dsimp only
      rw [List.getElem?_eq_getElem hm]; dsimp only
      split
      · rename_i hv; have := mt (h _ hm).2 (by simp [hv]); exact right_at lt a x c h f _ _ h1 (by omega) (by omega) (by omega)
      · rename_i hv; have := (h _ hm).1 (by simpa using hv); exact right_at lt a x c h f _ _ (by omega) h2 h3 (by omega)
    · omega

/-! ### Floats -/
/-- The number is a float itself -/
def Ex (q : Rat) : Prop := (Flt.ofRat q).isFinite = true ∧ (Flt.ofRat q).toRat = q
theorem add_ex {x y : Flt} (hx : x.isFinite = true) (hy : y.isFinite = true) (h : Ex (x.toRat + y.toRat)) : (Flt.add x y).isFinite = true ∧ (Flt.add x y).toRat = x.toRat + y.toRat := by
  cases x <;> cases y <;> first | (cases hx; done) | (cases hy; done) | exact h | (simp [Flt.add, Flt.isFinite, Flt.toRat]; try grind)
theorem neg_fin {x : Flt} (hx : x.isFinite = true) : (Flt.neg x).isFinite = true ∧ (Flt.neg x).toRat = -x.toRat := by
  cases x <;> first | (cases hx; done) | simp [Flt.neg, Flt.isFinite, Flt.toRat]
theorem sub_ex {x y : Flt} (hx : x.isFinite = true) (hy : y.isFinite = true) (h : Ex (x.toRat - y.toRat)) : (Flt.sub x y).isFinite = true ∧ (Flt.sub x y).toRat = x.toRat - y.toRat := by
  have n := neg_fin hy
  have := add_ex hx n.1 (by rw [n.2]; rwa [Rat.sub_eq_add_neg] at h)
  rw [n.2, ← Rat.sub_eq_add_neg] at this; exact this
theorem mul_ex {x y : Flt} (hx : x.isFinite = true) (hy : y.isFinite = true) (h : Ex (x.toRat * y.toRat)) : (Flt.mul x y).isFinite = true ∧ (Flt.mul x y).toRat = x.toRat * y.toRat := by
  cases x <;> cases y <;> first | (cases hx; done) | (cases hy; done) | (simp [Flt.mul, Flt.isFinite, Flt.toRat]; done) | skip
  rename_i a b
  unfold Ex at h
  simp only [Flt.toRat] at h ⊢
  unfold Flt.mul; dsimp only
  cases hr : Flt.ofRat (a * b) <;> rw [hr] at h <;> first | exact h | exact ⟨rfl, h.2⟩
theorem div_ex {x : Flt} {b : Rat} (hx : x.isFinite = true) (h : Ex (x.toRat / b)) : (Flt.div x (.fin b)).isFinite = true ∧ (Flt.div x (.fin b)).toRat = x.toRat / b := by
  cases x <;> first | (cases hx; done) | (simp [Flt.div, Flt.isFinite, Flt.toRat, Rat.div_def]; done) | skip
  rename_i a
  unfold Ex at h
  simp only [Flt.toRat] at h ⊢
  unfold Flt.div; dsimp only
  cases hr : Flt.ofRat (a / b) <;> rw [hr] at h <;> first | exact h | exact ⟨rfl, h.2⟩
/-- Halves of integers below 2 ^ 53 are floats. -/
theorem half_fin (i : Int) (h0 : i ≠ 0) (h : i.natAbs < 2 ^ 53) : Flt.ofRat ((i : Rat) / 2) = .fin ((i : Rat) / 2) := by
  have h1 : Rep binary64 ((i : Rat) / 2) := by
    refine ⟨i.natAbs, -1, h, by decide, ?_⟩
    have hp : PyLean.Binary64.pw (-1) = 1 / 2 := by decide +kernel
    rw [hp]
    rcases Int.natAbs_eq i with h1 | h1
    · left; conv => lhs; rw [h1]
      rw [Rat.intCast_natCast]; grind
    · right; conv => lhs; rw [h1]
      rw [Rat.intCast_neg, Rat.intCast_natCast]; grind
  refine ofRat_exact (by intro h2; apply h0; have : (i : Rat) = 0 := by grind
                         exact_mod_cast this) h1 ?_
  have h2 : Flt.pow2 1024 > (2 ^ 53 : Nat) := by decide +kernel
  have h3 : ((i.natAbs : Nat) : Rat) < ((2 ^ 53 : Nat) : Rat) := by exact_mod_cast h
  have h4 : (0 : Rat) ≤ ((i.natAbs : Nat) : Rat) := Rat.natCast_nonneg
  have h5 : (i : Rat) = ((i.natAbs : Nat) : Rat) ∨ (i : Rat) = -((i.natAbs : Nat) : Rat) := by
    rcases Int.natAbs_eq i with h1 | h1
    · left; conv => lhs; rw [h1]
      exact Rat.intCast_natCast _
    · right; conv => lhs; rw [h1]
      rw [Rat.intCast_neg, Rat.intCast_natCast]
  unfold Rat.abs
  split <;> rcases h5 with h5 | h5 <;> rw [h5] <;> grind

/-! ### median_grouped -/
/-- How many items are smaller than the number, and how many are equal to it -/
def less (D : List PyN) (q : Rat) : Nat := D.countP fun y => decide (qOf y.v < q)
def same (D : List PyN) (q : Rat) : Nat := D.countP fun y => decide (qOf y.v = q)
/-- A ValueError of float() is a TypeError. -/
def conv (v : Val) : Py Flt := match toFloat v with | .error (.valueError _) => .error (.typeError "Value cannot be converted to a float") | r => r
/-- The formula of the documentation, each operation correctly rounded -/
def grouped (W X : Flt) (n less same : Nat) : Flt :=
  Flt.add (Flt.sub X (Flt.div W Flt.two)) (Flt.div (Flt.mul W (Flt.ofRat ((n : Rat) / 2 - less))) (.fin same))
/-- The class of the median is that of an item with at most half of the items below it, and more than half of them below it or in it; the result is lower limit + width * (n / 2 - items below) / items in the class. -/
def GroupedLaw (f : List PyN → Val → Py Flt) : Prop :=
  (∀ w, f [] w = .error (statErr "no median for empty data")) ∧
  ∀ D w, D ≠ [] → D.length < 2 ^ 53 → (∀ y ∈ D, Real y.v) → ∃ x ∈ D, let l := less D (qOf x.v); let c := same D (qOf x.v)
    2 * l ≤ D.length ∧ D.length < 2 * (l + c) ∧
    (∀ e, conv w = .error e → f D w = .error e) ∧ (∀ W e, conv w = .ok W → conv x.v = .error e → f D w = .error e) ∧
    ∀ W X, conv w = .ok W → conv x.v = .ok X → f D w = .ok (grouped W X D.length l c) ∧
      (W.isFinite = true → X.isFinite = true → Ex (W.toRat / 2) → Ex (X.toRat - W.toRat / 2) → Ex (W.toRat * ((D.length : Rat) / 2 - l)) →
        Ex (W.toRat * ((D.length : Rat) / 2 - l) / c) → Ex (X.toRat - W.toRat / 2 + W.toRat * ((D.length : Rat) / 2 - l) / c) →
        (grouped W X D.length l c).isFinite = true ∧ (grouped W X D.length l c).toRat = X.toRat - W.toRat / 2 + W.toRat * ((D.length : Rat) / 2 - l) / c)

theorem sorted_real (D : List PyN) (h : ∀ y ∈ D, Real y.v) : ∃ s, pySorted D = .ok s ∧ s.Perm D ∧ s.Pairwise fun a b => qOf a.v ≤ qOf b.v := by
  obtain ⟨k, hk⟩ := int_key (D.map fun y => qOf y.v)
  have hk' : ∀ a ∈ D, ∀ b ∈ D, (k (qOf a.v) < k (qOf b.v) ↔ qOf a.v < qOf b.v) := fun a ha b hb => hk _ (List.mem_map_of_mem ha) _ (List.mem_map_of_mem hb)
  have r := sort_by (fun a b : PyN => vlt a.v b.v) (fun y => k (qOf y.v)) D (fun a ha b hb => by rw [vlt_real (h a ha) (h b hb)]; exact decide_eq_decide.2 (hk' a ha b hb).symm)
  by_cases hl : D.length ≥ 2
  · refine ⟨_, ?_, r.1, ?_⟩
    · unfold pySorted
      rw [if_pos hl, List.find?_eq_none.2 (by
        intro x hx hc
        have := (h x hx).1
        unfold isDecNan at hc
        split at hc
        · rename_i e; rw [e] at this; cases this
        · rename_i e; rw [e] at this; cases this
        · cases hc)]
      dsimp only
      rw [if_pos (by rw [Bool.or_eq_true, List.all_eq_true.2 fun x hx => (h x hx).1]; exact .inr rfl)]
    · refine r.2.imp_of_mem ?_
      intro a b ha hb hab
      have := mt (hk' b (r.1.mem_iff.1 hb) a (r.1.mem_iff.1 ha)).2 (by omega)
      grind
  · refine ⟨D, by unfold pySorted; rw [if_neg hl], .refl _, ?_⟩
    cases D with
    | nil => exact .nil
    | cons a D => cases D with
      | nil => exact List.pairwise_singleton _ _
      | cons b D => simp at hl

theorem intDiv2 (n : Nat) (h0 : n ≠ 0) (h : n < 2 ^ 53) : intTrueDiv n 2 = .ok (.fin ((n : Rat) / 2)) := by
  unfold intTrueDiv
  rw [if_neg (by decide)]; dsimp only
  rw [if_neg (by omega)]
  have := half_fin n (by omega) (by simpa using h)
  rw [show ((2 : Int) : Rat) = 2 from rfl, this]; rfl
theorem half_sub (n l : Nat) (hn : n ≠ 0) (h : n < 2 ^ 53) (hl : 2 * l ≤ n) : Flt.sub (.fin ((n : Rat) / 2)) (Flt.ofInt l) = Flt.ofRat ((n : Rat) / 2 - l) := by
  unfold Flt.sub Flt.ofInt
  by_cases h0 : l = 0
  · subst h0
    have := half_fin n (by omega) (by simpa using h)
    rw [show ((n : Rat) / 2 - ((0 : Nat) : Rat)) = ((n : Int) : Rat) / 2 by simp only [Rat.intCast_natCast]; grind, this]; rfl
  · rw [ofRat_int l (by omega) (by simp; omega)]
    show Flt.ofRat _ = _
    congr 1
    rw [Rat.sub_eq_add_neg]; rfl
theorem half_ex (n l : Nat) (h : n < 2 ^ 53) (hl : 2 * l ≤ n) : Ex ((n : Rat) / 2 - l) := by
  have e : (n : Rat) / 2 - l = (((n : Int) - 2 * (l : Int) : Int) : Rat) / 2 := by push_cast; grind
  rw [e]
  by_cases h0 : (n : Int) - 2 * (l : Int) = 0
  · rw [h0]; exact ⟨by decide +kernel, by decide +kernel⟩
  · unfold Ex; rw [half_fin _ h0 (by omega)]; exact ⟨rfl, rfl⟩

theorem groupedLaw_proven : GroupedLaw medianGrouped := by
  refine ⟨fun w => rfl, fun D w hne hlen hD => ?_⟩
  obtain ⟨s, hs, hp, hw⟩ := sorted_real D hD
  have hl := hp.length_eq
  have h0 : D.length ≠ 0 := by simpa using hne
  have hm : s.length / 2 < s.length := by omega
  have hR : ∀ y ∈ s, Real y.v := fun y hy => hD y (hp.mem_iff.1 hy)
  generalize hx : s[s.length / 2] = x
  have hxs : x ∈ s := hx ▸ List.getElem_mem hm
  have c1 := cnt_iff (fun y : PyN => decide (qOf y.v < qOf x.v)) s (hw.imp fun {a b} hab h => by simp at h ⊢; grind)
  have c2 := cnt_iff (fun y : PyN => decide (qOf y.v ≤ qOf x.v)) s (hw.imp fun {a b} hab h => by simp at h ⊢; grind)
  have e1 : s.countP (fun y : PyN => decide (qOf y.v < qOf x.v)) = less D (qOf x.v) := hp.countP_eq _
  have e2 : s.countP (fun y : PyN => decide (qOf y.v ≤ qOf x.v)) = less D (qOf x.v) + same D (qOf x.v) := by
    rw [hp.countP_eq]; unfold less same
    clear c1 c2 e1 hD hR hs hp hw hl h0 hm hx hxs hne hlen
    induction D with
    | nil => rfl
    | cons a D ih =>
      simp only [List.countP_cons, ih]
      have : (qOf a.v ≤ qOf x.v) ↔ (qOf a.v < qOf x.v ∨ qOf a.v = qOf x.v) := by grind
      by_cases h1 : qOf a.v < qOf x.v <;> by_cases h2 : qOf a.v = qOf x.v
      · grind
      · simp [h1, h2, this]; omega
      · simp [h1, h2, this]; omega
      · simp [h1, h2, this]
  rw [e1] at c1; rw [e2] at c2
  have m1 : ¬s.length / 2 < less D (qOf x.v) := fun hc => by have := (c1 _ hm).2 hc; rw [hx] at this; simp at this
  have m2 : s.length / 2 < less D (qOf x.v) + same D (qOf x.v) := (c2 _ hm).1 (by rw [hx]; simp)
  have m3 : less D (qOf x.v) + same D (qOf x.v) ≤ s.length := by rw [← e2]; exact List.countP_le_length
  have b1 : bisectLeft (fun a b : PyN => vlt a.v b.v) s x = less D (qOf x.v) := by
    unfold bisectLeft
    exact left_at _ s x _ (fun k hk => by rw [vlt_real (hR _ (List.getElem_mem hk)) (hR x hxs)]; exact c1 k hk) _ _ _ (by omega) (by omega) (Nat.le_refl _) (by omega)
  have b2 : bisectRight (fun a b : PyN => vlt a.v b.v) s x (less D (qOf x.v)) = less D (qOf x.v) + same D (qOf x.v) := by
    unfold bisectRight
    exact right_at _ s x _ (fun k hk => by rw [vlt_real (hR x hxs) (hR _ (List.getElem_mem hk)), ← c2 k hk]; simp; grind) _ _ _ (by omega) (by omega) (Nat.le_refl _) (by omega)
  refine ⟨x, hp.mem_iff.1 hxs, by omega, by omega, ?_⟩
  have run : medianGrouped D w = (do
      let W ← conv w
      let X ← conv x.v
      let n2 ← intTrueDiv s.length 2
      let t ← fltDiv (Flt.mul W (Flt.sub n2 (Flt.ofInt (less D (qOf x.v))))) (Flt.ofInt (same D (qOf x.v)))
      return Flt.add (Flt.sub X (Flt.div W Flt.two)) t) := by
    unfold medianGrouped
    rw [hs]
    have hg : groupedBounds (fun a b : PyN => vlt a.v b.v) s = (less D (qOf x.v), less D (qOf x.v) + same D (qOf x.v)) := by
      unfold groupedBounds; rw [pick_eq _ _ hm, hx]; dsimp only; rw [b1, b2]
    dsimp only [bind, Except.bind]
    rw [if_neg (by omega), hg, pick_eq _ _ hm, hx]
    dsimp only
    rw [show less D (qOf x.v) + same D (qOf x.v) - less D (qOf x.v) = same D (qOf x.v) by omega]
    rfl
  have hc : same D (qOf x.v) ≠ 0 := by omega
  have ec : Flt.ofInt (same D (qOf x.v)) = .fin (same D (qOf x.v)) := by
    unfold Flt.ofInt; rw [ofRat_int _ (by omega) (by simp; omega)]; rfl
  refine ⟨fun e he => by rw [run, he]; rfl, fun W e hW he => by rw [run, hW, he]; rfl, fun W X hW hX => ⟨?_, ?_⟩⟩
  · rw [run, hW, hX, hl, intDiv2 _ h0 hlen]
    show (do let t ← fltDiv (Flt.mul W (Flt.sub (.fin ((D.length : Rat) / 2)) (Flt.ofInt (less D (qOf x.v))))) (Flt.ofInt (same D (qOf x.v))); _) = _
    rw [ec, half_sub _ _ h0 hlen (by omega)]
    rfl
  · intro fW fX x1 x2 x3 x4 x5
    unfold grouped
    have hh := half_ex D.length (less D (qOf x.v)) hlen (by omega)
    have d1 := div_ex (b := 2) fW x1
    have d2 := sub_ex fX d1.1 (by rw [d1.2]; exact x2)
    have d3 := mul_ex fW hh.1 (by rw [hh.2]; exact x3)
    have d4 := div_ex (b := (same D (qOf x.v) : Rat)) d3.1 (by rw [d3.2, hh.2]; exact x4)
    have d5 := add_ex d2.1 d4.1 (by rw [d2.2, d1.2, d4.2, d3.2, hh.2]; exact x5)
    refine ⟨d5.1, ?_⟩
    exact d5.2.trans (by rw [d2.2, d1.2, d4.2, d3.2, hh.2])

/-! ### _rank -/
/-- Which of two numbers comes first -/
def first (rev : Bool) (a b : Rat) : Prop := if rev = true then b < a else a < b
instance (rev : Bool) (a b : Rat) : Decidable (first rev a b) := by unfold first; infer_instance
def bef (rev : Bool) (D : List Val) (q : Rat) : Nat := D.countP fun y => decide (first rev (qOf y) q)
def eqs (D : List Val) (q : Rat) : Nat := D.countP fun y => decide (qOf y = q)
/-- An item has the mean of the positions that it and its equals have in the order: with b items before it and m equal to it these are b + 1 to b + m, counted from start instead of 1. -/
def RankLaw (f : List Val → Bool → String → Val → Py (List Val)) : Prop :=
  (∀ D rev t start, t ≠ "average" → ∃ m, f D rev t start = .error (.valueError m)) ∧
  ∀ D rev start (j : Int), (∀ y ∈ D, Real y) → Real start → start.isDec = false → (∀ q, start ≠ .frac q) → qOf start = (j : Rat) / 2 → j.natAbs + 2 * D.length + 4 < 2 ^ 53 →
    ∃ r, f D rev "average" start = .ok r ∧ r.length = D.length ∧ ∀ (i : Nat) (h : i < D.length), ∃ x, r[i]? = some (.flt x) ∧ x.isFinite = true ∧
      x.toRat = qOf start - 1 + bef rev D (qOf D[i]) + ((eqs D (qOf D[i]) : Rat) + 1) / 2

def Ch (P : Rat → Nat → Nat → Prop) : Nat → List (List (Val × Nat)) → Prop
  | _, [] => True
  | c, g :: gs => g ≠ [] ∧ (∀ p ∈ g, P (qOf p.1) c g.length) ∧ Ch P (c + g.length) gs
theorem Ch.imp {P Q : Rat → Nat → Nat → Prop} : ∀ (gs : List (List (Val × Nat))) (c : Nat), (∀ p ∈ gs.flatten, ∀ c' m, c ≤ c' → P (qOf p.1) c' m → Q (qOf p.1) c' m) → Ch P c gs → Ch Q c gs
  | [], _, _, _ => trivial
  | g :: gs, c, h, ⟨h1, h2, h3⟩ => ⟨h1, fun p hp => h p (by simp [hp]) _ _ (Nat.le_refl _) (h2 p hp),
      Ch.imp gs _ (fun p hp c' m hc => h p (by rw [List.flatten_cons]; exact List.mem_append_right _ hp) c' m (by omega)) h3⟩

def bP (rev : Bool) (S : List (Val × Nat)) (q : Rat) : Nat := S.countP fun y => decide (first rev (qOf y.1) q)
def eP (S : List (Val × Nat)) (q : Rat) : Nat := S.countP fun y => decide (qOf y.1 = q)

theorem runs_flat : ∀ S : List (Val × Nat), (groupRuns S).flatten = S ∧ ∀ g ∈ groupRuns S, g ≠ []
  | [] => ⟨rfl, by intro g h; cases h⟩
  | a :: rest => by
    obtain ⟨h1, h2⟩ := runs_flat rest
    rw [groupRuns]
    cases hg : groupRuns rest with
    | nil => rw [hg] at h1; rw [← h1]; exact ⟨rfl, by simp⟩
    | cons g gs =>
      rw [hg] at h1 h2
      dsimp only
      cases g with
      | nil => exact absurd rfl (h2 [] (by simp))
      | cons h g =>
        dsimp only [List.head?]
        split
        · refine ⟨by rw [← h1]; rfl, ?_⟩
          intro x hx; rcases List.mem_cons.1 hx with rfl | hx
          · simp
          · exact h2 x (by simp [hx])
        · refine ⟨by rw [← h1]; rfl, ?_⟩
          intro x hx; rcases List.mem_cons.1 hx with rfl | hx
          · simp
          · exact h2 x hx

theorem runs_ch (rev : Bool) : ∀ (S : List (Val × Nat)) (c : Nat), (∀ p ∈ S, Real p.1) → S.Pairwise (fun a b => ¬first rev (qOf b.1) (qOf a.1)) →
    Ch (fun q c' m => c' = c + bP rev S q ∧ m = eP S q) c (groupRuns S)
  | [], _, _, _ => trivial
  | a :: rest, c, hR, hS => by
    obtain ⟨s1, s2⟩ := List.pairwise_cons.1 hS
    have ih := runs_ch rev rest (c + 1) (fun p hp => hR p (by simp [hp])) s2
    obtain ⟨h1, h2⟩ := runs_flat rest
    have b0 : ∀ q, bP rev (a :: rest) q = bP rev rest q + if first rev (qOf a.1) q then 1 else 0 := fun q => by unfold bP; rw [List.countP_cons]; simp
    have e0 : ∀ q, eP (a :: rest) q = eP rest q + if qOf a.1 = q then 1 else 0 := fun q => by unfold eP; rw [List.countP_cons]; simp
    have nob : bP rev rest (qOf a.1) = 0 := by
      unfold bP; rw [List.countP_eq_zero]; intro y hy; simpa using s1 y hy
    have irr : ∀ q, ¬first rev q q := by intro q; unfold first; split <;> grind
    rw [groupRuns]
    cases hg : groupRuns rest with
    | nil =>
      rw [hg] at h1
      have : rest = [] := h1.symm
      subst this
      refine ⟨by simp, ?_, trivial⟩
      intro p hp; rw [List.mem_singleton.1 hp, b0, e0, if_neg (irr _), if_pos rfl]; exact ⟨rfl, rfl⟩
    | cons g gs =>
      rw [hg] at h1 h2 ih
      dsimp only
      cases g with
      | nil => exact absurd rfl (h2 [] (by simp))
      | cons h g =>
        dsimp only [List.head?]
        have hm : h ∈ rest := by rw [← h1]; simp
        have hlast : ∀ p ∈ gs.flatten, p ∈ rest := fun p hp => by rw [← h1]; simp only [List.flatten_cons]; exact List.mem_append_right _ hp
        obtain ⟨i1, i2, i3⟩ := ih
        have strict : ∀ p ∈ rest, bP rev rest (qOf p.1) ≠ 0 → first rev (qOf a.1) (qOf p.1) := by
          intro p hp hb
          have h3 := s1 p hp
          by_cases he : qOf a.1 = qOf p.1
          · rw [← he] at hb; exact absurd nob hb
          · cases rev <;> simp [first] at h3 ⊢ <;> grind
        have tail : Ch (fun q c' m => c' = c + bP rev (a :: rest) q ∧ m = eP (a :: rest) q) (c + 1 + (h :: g).length) gs := by
          refine Ch.imp gs _ ?_ i3
          intro p hp c' m hc ⟨j1, j2⟩
          have hf := strict p (hlast p hp) (by rw [List.length_cons] at hc; omega)
          rw [b0, e0, if_pos hf, if_neg (by intro he; rw [he] at hf; exact irr _ hf)]
          omega
        rw [veq_real (hR a (by simp)) (hR h (by simp [hm]))]
        by_cases he : qOf a.1 = qOf h.1
        · rw [if_pos (by simpa using he)]
          refine ⟨by simp, ?_, by rw [show c + (a :: h :: g).length = c + 1 + (h :: g).length by simp; omega]; exact tail⟩
          have hh := i2 h (by simp)
          intro p hp
          have hq : qOf p.1 = qOf a.1 := by
            rcases List.mem_cons.1 hp with rfl | hp
            · rfl
            · by_cases hq : qOf p.1 = qOf a.1
              · exact hq
              · exfalso
                have hpr : p ∈ rest := by rw [← h1]; simp only [List.flatten_cons]; exact List.mem_append_left _ hp
                have h3 := s1 p hpr
                have hf : first rev (qOf h.1) (qOf p.1) := by rw [← he]; cases rev <;> simp [first] at h3 ⊢ <;> grind
                have h4 := i2 p hp
                have : 0 < bP rev rest (qOf p.1) := by unfold bP; exact List.countP_pos_iff.2 ⟨h, hm, by simpa using hf⟩
                omega
          rw [hq, b0, e0, nob, if_neg (irr _), if_pos rfl]
          rw [← he] at hh
          simp only [List.length_cons] at hh ⊢
          omega
        · rw [if_neg (by simpa using he)]
          refine ⟨by simp, ?_, i1, ?_, tail⟩
          · intro p hp; rw [List.mem_singleton.1 hp, b0, e0, nob, if_neg (irr _), if_pos rfl]
            have hf : first rev (qOf a.1) (qOf h.1) := by have h3 := s1 h hm; cases rev <;> simp [first] at h3 ⊢ <;> grind
            have : eP rest (qOf a.1) = 0 := by
              unfold eP; rw [List.countP_eq_zero]; intro y hy hc
              have hc : qOf y.1 = qOf a.1 := by simpa using hc
              have h4 := i2 h (by simp)
              have : 0 < bP rev rest (qOf h.1) := by unfold bP; exact List.countP_pos_iff.2 ⟨y, hy, by rw [hc]; simpa using hf⟩
              omega
            simp [this]
          · intro p hp
            have hpr : p ∈ rest := by rw [← h1]; simp only [List.flatten_cons]; exact List.mem_append_left _ hp
            obtain ⟨j1, j2⟩ := i2 p hp
            have hf : first rev (qOf a.1) (qOf p.1) := by
              have h3 := s1 p hpr
              by_cases hq : qOf p.1 = qOf a.1
              · exfalso
                have hf : first rev (qOf a.1) (qOf h.1) := by have h3 := s1 h hm; cases rev <;> simp [first] at h3 ⊢ <;> grind
                have h4 := i2 h (by simp)
                have : 0 < bP rev rest (qOf h.1) := by unfold bP; exact List.countP_pos_iff.2 ⟨p, hpr, by rw [hq]; simpa using hf⟩
                omega
              · cases rev <;> simp [first] at h3 ⊢ <;> grind
            rw [b0, e0, if_pos hf, if_neg (by intro he; rw [he] at hf; exact irr _ hf)]
            simp only [List.length_cons, List.length_nil] at j1 j2 ⊢
            omega

/-- The value is the number i / 2, as an int or a float. -/
def Half (v : Val) (i : Int) : Prop := (∃ k : Int, v = .int k ∧ i = 2 * k) ∨ ∃ x, v = .flt x ∧ x.isFinite = true ∧ x.toRat = (i : Rat) / 2
theorem ex_half (i : Int) (h : i.natAbs < 2 ^ 53) : Ex ((i : Rat) / 2) := by
  by_cases h0 : i = 0
  · subst h0; exact ⟨by decide +kernel, by decide +kernel⟩
  · unfold Ex; rw [half_fin i h0 h]; exact ⟨rfl, rfl⟩
theorem int_flt (k : Int) (h : (2 * k).natAbs < 2 ^ 53) : ∃ x, intToFlt k = .ok x ∧ x.isFinite = true ∧ x.toRat = (k : Rat) := by
  have e : ((2 * k : Int) : Rat) / 2 = (k : Rat) := by push_cast; grind
  have h1 := ex_half (2 * k) h
  rw [e] at h1
  unfold intToFlt Flt.ofInt
  obtain ⟨h1, h2⟩ := h1
  cases hr : Flt.ofRat (k : Rat) <;> rw [hr] at h1 h2 <;> first | cases h1; done | exact ⟨_, rfl, h1, h2⟩
theorem add_flt {v : Val} {i j : Int} {y : Flt} (hv : Half v i) (hy : y.isFinite = true) (hj : y.toRat = (j : Rat) / 2) (h1 : i.natAbs < 2 ^ 53) (h : (i + j).natAbs < 2 ^ 53) :
    ∃ x, vadd v (.flt y) = .ok (.flt x) ∧ x.isFinite = true ∧ x.toRat = ((i + j : Int) : Rat) / 2 := by
  have e : ((i + j : Int) : Rat) / 2 = (i : Rat) / 2 + (j : Rat) / 2 := by push_cast; grind
  have hx := ex_half (i + j) h
  rw [e] at hx ⊢
  rcases hv with ⟨k, rfl, rfl⟩ | ⟨x, rfl, h2, h3⟩
  · obtain ⟨x, h4, h2, h3⟩ := int_flt k h1
    have h3 : x.toRat = ((2 * k : Int) : Rat) / 2 := by rw [h3]; push_cast; grind
    have := add_ex h2 hy (by rw [h3, hj]; exact hx)
    rw [h3, hj] at this
    exact ⟨_, by show (do return Val.flt (← addOp.onFlt (← intToFlt k) y) : Py Val) = _; rw [h4]; rfl, this⟩
  · have := add_ex h2 hy (by rw [h3, hj]; exact hx)
    rw [h3, hj] at this
    exact ⟨_, rfl, this⟩
theorem add_int {v : Val} {i m : Int} (hv : Half v i) (h1 : (2 * m).natAbs < 2 ^ 53) (h : (i + 2 * m).natAbs < 2 ^ 53) : ∃ w, vadd v (.int m) = .ok w ∧ Half w (i + 2 * m) := by
  rcases hv with ⟨k, rfl, rfl⟩ | ⟨x, rfl, h2, h3⟩
  · exact ⟨.int (k + m), rfl, .inl ⟨_, rfl, by omega⟩⟩
  · obtain ⟨y, h4, h5, h6⟩ := int_flt m h1
    have h6 : y.toRat = ((2 * m : Int) : Rat) / 2 := by rw [h6]; push_cast; grind
    have e : ((i + 2 * m : Int) : Rat) / 2 = (i : Rat) / 2 + ((2 * m : Int) : Rat) / 2 := by push_cast; grind
    have hx := ex_half _ h
    rw [e] at hx
    have := add_ex h2 h5 (by rw [h3, h6]; exact hx)
    rw [h3, h6, ← e] at this
    exact ⟨_, by show (do return Val.flt (← addOp.onFlt x (← intToFlt m)) : Py Val) = _; rw [h4]; rfl, .inr ⟨_, rfl, this⟩⟩
theorem sub_one {v : Val} {i : Int} (hv : Half v i) (h : (i - 2).natAbs < 2 ^ 53) : ∃ w, vsub v (.int 1) = .ok w ∧ Half w (i - 2) := by
  rcases hv with ⟨k, rfl, rfl⟩ | ⟨x, rfl, h2, h3⟩
  · exact ⟨.int (k - 1), rfl, .inl ⟨_, rfl, by omega⟩⟩
  · have o : intToFlt 1 = .ok (.fin 1) := by decide +kernel
    have e : ((i - 2 : Int) : Rat) / 2 = (i : Rat) / 2 - 1 := by push_cast; grind
    have hx := ex_half _ h
    rw [e] at hx
    have := sub_ex h2 (y := .fin 1) rfl (by rw [h3]; exact hx)
    rw [h3] at this
    exact ⟨_, by show (do return Val.flt (← subOp.onFlt x (← intToFlt 1)) : Py Val) = _; rw [o]; rfl, .inr ⟨_, rfl, this.1, by rw [this.2, e]; rfl⟩⟩

theorem loop_run (P : Rat → Nat → Nat → Prop) (s : Int) : ∀ (gs : List (List (Val × Nat))) (c : Nat) (i : Val) (acc : List (Nat × Val)), Half i (s + 2 * c) → s.natAbs + 2 * c + 2 * gs.flatten.length + 2 < 2 ^ 53 → Ch P c gs →
    ∃ out, rankLoop i gs acc = .ok (acc ++ out) ∧ out.map Prod.fst = gs.flatten.map Prod.snd ∧
      ∀ e ∈ out, ∃ p ∈ gs.flatten, e.1 = p.2 ∧ ∃ (x : Flt) (c' m : Nat), e.2 = .flt x ∧ x.isFinite = true ∧ x.toRat = (s : Rat) / 2 + (c' : Rat) + ((m : Rat) + 1) / 2 ∧ P (qOf p.1) c' m
  | [], c, i, acc, _, _, _ => ⟨[], by simp [rankLoop], rfl, by simp⟩
  | g :: gs, c, i, acc, hi, hb, ⟨h1, h2, h3⟩ => by
    rw [List.flatten_cons, List.length_append] at hb
    have hl : g.length ≠ 0 := by simpa using h1
    have a1 : intTrueDiv ((g.length : Int) + 1) 2 = .ok (.fin (((g.length : Rat) + 1) / 2)) := by
      have := intDiv2 (g.length + 1) (by omega) (by omega)
      push_cast at this; exact this
    obtain ⟨x, a2, f2, q2⟩ := add_flt (y := .fin (((g.length : Rat) + 1) / 2)) (j := (g.length : Int) + 1) hi rfl (by show ((g.length : Rat) + 1) / 2 = _; push_cast; rfl) (by omega) (by omega)
    obtain ⟨w, a3, hw⟩ := add_int (m := g.length) hi (by omega) (by omega)
    obtain ⟨out, r1, r2, r3⟩ := loop_run P s gs (c + g.length) w (acc ++ g.map fun p => (p.2, .flt x)) (cast (congrArg (Half w) (show s + 2 * c + 2 * (g.length : Int) = s + 2 * ((c + g.length : Nat) : Int) by push_cast; omega)) hw) (by omega) h3
    refine ⟨g.map (fun p => (p.2, .flt x)) ++ out, ?_, ?_, ?_⟩
    · rw [rankLoop]
      dsimp only [bind, Except.bind]
      rw [a1]; dsimp only
      rw [a2]; dsimp only
      rw [a3]; dsimp only
      rw [r1, List.append_assoc]
    · rw [List.map_append, r2, List.flatten_cons, List.map_append, List.map_map]; rfl
    · intro e he
      rcases List.mem_append.1 he with he | he
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
        refine ⟨p, by simp [hp], rfl, x, c, g.length, rfl, f2, ?_, h2 p hp⟩
        rw [q2]; push_cast; grind
      · obtain ⟨p, hp, h4⟩ := r3 e he
        exact ⟨p, by rw [List.flatten_cons]; exact List.mem_append_right _ hp, h4⟩

theorem sort_pairs (D : List Val) (rev : Bool) (hD : ∀ y ∈ D, Real y) : (listSort pairLt D.zipIdx rev).Perm D.zipIdx ∧ (listSort pairLt D.zipIdx rev).Pairwise fun a b => ¬first rev (qOf b.1) (qOf a.1) := by
  obtain ⟨k, hk⟩ := int_key (D.map qOf)
  have mem : ∀ p ∈ D.zipIdx, p.1 ∈ D ∧ p.2 < D.length := fun p hp => by
    have := List.mem_zipIdx (x := p.1) (i := p.2) (k := 0) hp
    exact ⟨by rw [this.2.2]; exact List.getElem_mem _, by omega⟩
  have key : ∀ xs : List (Val × Nat), xs.Perm D.zipIdx → (listSort pairLt xs false).Perm xs ∧ (listSort pairLt xs false).Pairwise fun a b => qOf a.1 ≤ qOf b.1 := by
    intro xs hx
    have hm : ∀ p ∈ xs, p.1 ∈ D ∧ p.2 < D.length := fun p hp => mem p (hx.mem_iff.1 hp)
    have r := sort_by pairLt (fun p => k (qOf p.1) * D.length + p.2) xs (by
      intro a ha b hb
      obtain ⟨a1, a2⟩ := hm a ha
      obtain ⟨b1, b2⟩ := hm b hb
      have k1 := hk _ (List.mem_map_of_mem a1) _ (List.mem_map_of_mem b1)
      have k2 := hk _ (List.mem_map_of_mem b1) _ (List.mem_map_of_mem a1)
      unfold pairLt
      rw [veq_real (hD _ a1) (hD _ b1), vlt_real (hD _ a1) (hD _ b1)]
      by_cases he : qOf a.1 = qOf b.1
      · rw [if_pos (by simpa using he), he]; apply decide_eq_decide.2; omega
      · rw [if_neg (by simpa using he)]; apply decide_eq_decide.2
        rw [← k1]
        constructor
        · intro h
          have := Int.mul_le_mul_of_nonneg_right (show k (qOf a.1) + 1 ≤ k (qOf b.1) by omega) (show (0 : Int) ≤ D.length by omega)
          rw [Int.add_mul] at this; omega
        · intro h
          by_cases hc : k (qOf b.1) < k (qOf a.1)
          · have := Int.mul_le_mul_of_nonneg_right (show k (qOf b.1) + 1 ≤ k (qOf a.1) by omega) (show (0 : Int) ≤ D.length by omega)
            rw [Int.add_mul] at this; omega
          · rw [k2] at hc; rw [k1]; grind)
    refine ⟨r.1, r.2.imp_of_mem ?_⟩
    intro a b ha hb hab
    obtain ⟨a1, a2⟩ := hm a (r.1.mem_iff.1 ha)
    obtain ⟨b1, b2⟩ := hm b (r.1.mem_iff.1 hb)
    have k2 := hk _ (List.mem_map_of_mem b1) _ (List.mem_map_of_mem a1)
    refine Rat.not_lt.1 fun hc => ?_
    have := Int.mul_le_mul_of_nonneg_right (show k (qOf b.1) + 1 ≤ k (qOf a.1) from k2.2 hc) (show (0 : Int) ≤ D.length by omega)
    rw [Int.add_mul] at this; omega
  cases rev with
  | false =>
    have r := key _ (.refl _)
    exact ⟨r.1, r.2.imp fun {a b} h => by simp only [first]; exact Rat.not_lt.2 h⟩
  | true =>
    have r := key D.zipIdx.reverse (List.reverse_perm _)
    have e : listSort pairLt D.zipIdx true = (listSort pairLt D.zipIdx.reverse false).reverse := by
      unfold listSort listSortCnt
      rw [List.length_reverse]
      split
      · exact (List.reverse_reverse _).symm
      · rfl
    rw [e]
    refine ⟨(List.reverse_perm _).trans (r.1.trans (List.reverse_perm _)), List.pairwise_reverse.2 (r.2.imp fun {a b} h => ?_)⟩
    simp only [first, if_true]; exact Rat.not_lt.2 h

theorem rankLaw_proven : RankLaw rankOf := by
  refine ⟨?_, ?_⟩
  · intro D rev t start ht
    refine ⟨s!"~Unknown tie resolution method: '{t}'", ?_⟩
    have h' : (t != "average") = true := by simpa using ht
    simp only [rankOf, h', if_true, bind, Except.bind]
    rfl
  · intro D rev start j hD hs h1 h2 hj hb
    have hh : Half start j := by
      obtain ⟨h3, h4⟩ := hs
      cases start with
      | int k => exact .inl ⟨k, rfl, by have h5 : (k : Rat) = (j : Rat) / 2 := hj
                                        have : (j : Rat) = ((2 * k : Int) : Rat) := by push_cast; grind
                                        exact_mod_cast this⟩
      | flt x => cases x with
        | nan => cases h4
        | inf => cases h4
        | zero b => exact .inr ⟨_, rfl, rfl, hj⟩
        | fin q => exact .inr ⟨_, rfl, rfl, hj⟩
      | frac q => exact absurd rfl (h2 q)
      | dec d => cases h1
      | _ => cases h3
    obtain ⟨i, a1, hi⟩ := sub_one hh (by omega)
    obtain ⟨s, a0, _, _⟩ := sorted_real (D.map Val.toN) (by intro y hy; obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hy; exact hD v hv)
    obtain ⟨p1, p2⟩ := sort_pairs D rev hD
    generalize hS : listSort pairLt D.zipIdx rev = S at p1 p2
    have mem : ∀ p ∈ S, ∃ h : p.2 < D.length, D[p.2] = p.1 := fun p hp => by
      have := List.mem_zipIdx (x := p.1) (i := p.2) (k := 0) (p1.mem_iff.1 hp)
      exact ⟨by omega, by simpa using this.2.2.symm⟩
    have ch := runs_ch rev S 0 (fun p hp => by obtain ⟨h, e⟩ := mem p hp; rw [← e]; exact hD _ (List.getElem_mem h)) p2
    obtain ⟨f1, _⟩ := runs_flat S
    have hl : S.length = D.length := by rw [p1.length_eq, List.length_zipIdx]
    obtain ⟨out, r1, r2, r3⟩ := loop_run _ (j - 2) (groupRuns S) 0 i [] (by simpa using hi) (by rw [f1, hl]; omega) ch
    rw [f1] at r2 r3
    refine ⟨(List.range D.length).map (fun k => match out.find? (fun p => p.1 == k) with | some p => p.2 | none => .int 0), ?_, by simp, ?_⟩
    · unfold rankOf
      dsimp only [bind, Except.bind]
      rw [if_neg (by decide), a0]; dsimp only
      rw [hS, a1]; dsimp only
      rw [r1]; rfl
    · intro n hn
      rw [List.getElem?_map, List.getElem?_range hn]
      have hex : n ∈ out.map Prod.fst := by
        rw [r2]
        have : (D[n], n) ∈ D.zipIdx := by rw [List.mem_zipIdx_iff_getElem?]; exact List.getElem?_eq_getElem hn
        exact List.mem_map.2 ⟨_, p1.mem_iff.2 this, rfl⟩
      obtain ⟨e, he, hen⟩ := List.mem_map.1 hex
      cases hf : out.find? (fun p => p.1 == n) with
      | none => have := List.find?_eq_none.1 hf e he; simp [hen] at this
      | some e =>
        have he := List.mem_of_find?_eq_some hf
        have hen : e.1 = n := by simpa using List.find?_some hf
        obtain ⟨p, hp, h4, x, c, m, h5, h6, h7, h8, h9⟩ := r3 e he
        obtain ⟨hpl, hpe⟩ := mem p hp
        have hv : D[n] = p.1 := by rw [← hpe]; congr 1; omega
        refine ⟨x, by simp only [Option.map_some, hf, h5], h6, ?_⟩
        have c1 : bP rev S (qOf p.1) = bef rev D (qOf p.1) := by
          unfold bP bef; rw [p1.countP_eq]
          conv => rhs; rw [← List.zipIdx_map_fst 0 D, List.countP_map]
          rfl
        have c2 : eP S (qOf p.1) = eqs D (qOf p.1) := by
          unfold eP eqs; rw [p1.countP_eq]
          conv => rhs; rw [← List.zipIdx_map_fst 0 D, List.countP_map]
          rfl
        rw [h7, hv, h8, h9, c1, c2, hj]; push_cast; grind

/-! ### Wrong functions -/
/-- The formula with another lower limit or another count before the class -/
def groupedBy (low : Flt → Flt → Flt) (cf : Nat → Nat → Nat) (D : List PyN) (w : Val) : Py Flt := do
  let s ← pySorted D
  if s.length = 0 then throw (statErr "no median for empty data")
  let x := pick s (s.length / 2)
  let W ← conv w
  let X ← conv x.v
  let l := less D (qOf x.v)
  let c := same D (qOf x.v)
  return Flt.add (low X W) (Flt.div (Flt.mul W (Flt.ofRat ((s.length : Rat) / 2 - cf l c))) (.fin c))
def lowF (X W : Flt) : Flt := Flt.sub X (Flt.div W Flt.two)
/-- adds half of the width -/
def gr_w1 := groupedBy (fun X W => Flt.add X (Flt.div W Flt.two)) fun l _ => l
/-- counts the class itself as before it -/
def gr_w2 := groupedBy lowF fun l c => l + c
/-- gives the item in the middle -/
def gr_w3 (D : List PyN) (w : Val) : Py Flt := do
  let _ ← groupedBy lowF (fun l _ => l) D w
  conv (pick (← pySorted D) (D.length / 2)).v
/-- starts at the middle of the class -/
def gr_w4 := groupedBy (fun X _ => X) fun l _ => l
def D0 : List PyN := [2, 1, 2, 2].map fun i => (Val.int i).toN
def flF (v : Val) : Flt := match conv v with | .ok X => X | _ => .nan
def okIs (r : Py Flt) (x : Flt) : Bool := match r with | .ok y => decide (y = x) | _ => false
theorem gr_no (f : List PyN → Val → Py Flt) (h : ∀ x ∈ D0, 2 * less D0 (qOf x.v) ≤ 4 → 4 < 2 * (less D0 (qOf x.v) + same D0 (qOf x.v)) → okIs (f D0 (.int 1)) (grouped (.fin 1) (flF x.v) 4 (less D0 (qOf x.v)) (same D0 (qOf x.v))) = false) : ¬GroupedLaw f := by
  intro hf
  obtain ⟨x, hx, h1, h2, _, _, h3⟩ := hf.2 D0 (.int 1) (by decide) (by decide) (by unfold Real; decide +kernel)
  have hc : ∀ x ∈ D0, okIs (conv x.v) (flF x.v) = true := by decide +kernel
  have hX : conv x.v = .ok (flF x.v) := by
    have := hc x hx
    unfold okIs at this; split at this
    · rename_i e; rw [e]; exact congrArg _ (of_decide_eq_true this)
    · cases this
  have h4 := (h3 (.fin 1) _ (by have : okIs (conv (.int 1)) (.fin 1) = true := by decide +kernel
                                unfold okIs at this; split at this
                                · rename_i e; rw [e]; exact congrArg _ (of_decide_eq_true this)
                                · cases this) hX).1
  have h5 := h x hx h1 h2
  rw [h4] at h5
  unfold okIs at h5; dsimp only at h5
  exact absurd rfl (of_decide_eq_false h5)
theorem gr_w1_no : ¬GroupedLaw gr_w1 := gr_no _ (by decide +kernel)
theorem gr_w2_no : ¬GroupedLaw gr_w2 := gr_no _ (by decide +kernel)
theorem gr_w3_no : ¬GroupedLaw gr_w3 := gr_no _ (by decide +kernel)
theorem gr_w4_no : ¬GroupedLaw gr_w4 := gr_no _ (by decide +kernel)

/-- Ranks by another number for the ties, another order or another start -/
def rankBy (tie : Nat → Rat) (dir : Bool → Bool) (st : Val → Val) (D : List Val) (rev : Bool) (t : String) (s : Val) : Py (List Val) :=
  if t = "average" then .ok (D.map fun y => .flt (.fin (qOf (st s) - 1 + bef (dir rev) D (qOf y) + tie (eqs D (qOf y))))) else rankOf D rev t s
/-- the lowest position of the equals -/
def rk_w1 := rankBy (fun _ => 1) id id
/-- the lowest position and one half -/
def rk_w2 := rankBy (fun m => if m = 1 then 1 else 3 / 2) id id
/-- does not look at reverse -/
def rk_w3 := rankBy (fun m => ((m : Rat) + 1) / 2) (fun _ => false) id
/-- does not look at start -/
def rk_w4 := rankBy (fun m => ((m : Rat) + 1) / 2) id fun _ => .int 1
def D1 : List Val := [.int 3, .int 3, .int 1, .int 3]
def rankAt (r : Py (List Val)) (i : Nat) : Option Rat := match r with | .ok l => (match l[i]? with | some (.flt x) => some x.toRat | _ => none) | _ => none
theorem rk_no (f : List Val → Bool → String → Val → Py (List Val)) (h : rankAt (f D1 true "average" (.int 0)) 0 ≠ some 1 ∨ rankAt (f D1 true "average" (.int 0)) 2 ≠ some 3) : ¬RankLaw f := by
  intro hf
  obtain ⟨r, h1, h2, h3⟩ := hf.2 D1 true (.int 0) 0 (by unfold Real; decide +kernel) (by unfold Real; decide +kernel) rfl (by simp) (by decide +kernel) (by decide)
  rw [h1] at h
  rcases h with h | h
  · obtain ⟨x, h4, _, h5⟩ := h3 0 (by decide)
    apply h; unfold rankAt; dsimp only; rw [h4]; dsimp only; rw [h5]; decide +kernel
  · obtain ⟨x, h4, _, h5⟩ := h3 2 (by decide)
    apply h; unfold rankAt; dsimp only; rw [h4]; dsimp only; rw [h5]; decide +kernel
theorem rk_w1_no : ¬RankLaw rk_w1 := rk_no _ (.inl (by decide +kernel))
theorem rk_w2_no : ¬RankLaw rk_w2 := rk_no _ (.inl (by decide +kernel))
theorem rk_w3_no : ¬RankLaw rk_w3 := rk_no _ (.inr (by decide +kernel))
theorem rk_w4_no : ¬RankLaw rk_w4 := rk_no _ (.inl (by decide +kernel))
/-- The law of the body itself -/
def GroupedReal : Prop := GroupedLaw medianGrouped
theorem groupedReal_proven : GroupedReal := groupedLaw_proven
/-- The law of the body itself -/
def RankReal : Prop := RankLaw rankOf
theorem rankReal_proven : RankReal := rankLaw_proven
end PyLean.CoreLibs.ValMod.St

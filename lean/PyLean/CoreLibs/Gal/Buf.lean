import PyLean.CoreLibs.Gal.Laws

/-! The tuples that are being filled: each write is at a free place, and no place is left with NULL. -/

namespace PyLean.CoreLibs.Gal

variable {O : Type}
/-- The items l, and f free places behind them -/
def B (l : List O) (f : Nat) : Buf O := l.map some ++ List.replicate f none
theorem B_length {l : List O} {f} : (B l f).length = l.length + f := by simp [B]
theorem B_get {l : List O} {f k} (h : k < l.length) : (B l f)[k]? = some (some l[k]) := by
  unfold B; rw [List.getElem?_append_left (by simpa using h)]; simp [h]
theorem B_set {l : List O} {f x} : (B l (f + 1)).set l.length (some x) = B (l ++ [x]) f := by
  unfold B; rw [List.set_append_right _ _ (by simp)]; simp [List.replicate_succ]
theorem B_zero {l : List O} : B l 0 = l.map some := by simp [B]
theorem buf_B {n} : (buf n : Buf O) = B [] n := by simp [buf, B]
theorem resize_grow {l : List O} {f k} : resize (B l f) ((B l f).length + k) = B l (f + k) := by
  unfold resize; rw [List.take_of_length_le (by omega), Nat.add_sub_cancel_left]; unfold B
  rw [List.append_assoc, List.replicate_append_replicate]
theorem resize_cut {l : List O} {f} : resize (B l f) l.length = l.map some := by
  unfold resize; rw [B_length]; unfold B
  rw [List.take_left' (by simp), show l.length - (l.length + f) = 0 by omega]; simp
variable [DecidableEq O]
theorem from_none {b : Buf O} {len x} : ∀ n i, i + n = len → (∀ k, i ≤ k → k < len → b[k]? ≠ some (some x)) → indexFrom_ b len x n i = -1
  | 0, _, _, _ => rfl
  | n + 1, i, e, h => by unfold indexFrom_; rw [ite_eq_left (show i < len by omega), ite_eq_right (h i (Nat.le_refl _) (by omega))]; exact from_none n (i + 1) (by omega) fun k a => h k (by omega)
theorem from_some {b : Buf O} {len x k} (hk : k < len) (hx : b[k]? = some (some x)) : ∀ n i, i + n = len → i ≤ k → (∀ j, i ≤ j → j < k → b[j]? ≠ some (some x)) → indexFrom_ b len x n i = k
  | 0, _, _, _, _ => by omega
  | n + 1, i, e, l, h => by
    unfold indexFrom_; rw [ite_eq_left (show i < len by omega)]
    by_cases q : i = k
    · subst q; rw [ite_eq_left hx]
    · rw [ite_eq_right (h i (Nat.le_refl _) (by omega))]; exact from_some hk hx n (i + 1) (by omega) (by omega) fun j a => h j (by omega)
theorem index_none {b : Buf O} {len x} (h : ∀ k, k < len → b[k]? ≠ some (some x)) : tupleIndex_ b len x = -1 := from_none len 0 (by omega) fun k _ => h k
theorem index_some {b : Buf O} {len x} {k : Nat} (hk : k < len) (hx : b[k]? = some (some x)) (h : ∀ j, j < k → b[j]? ≠ some (some x)) : tupleIndex_ b len x = k := from_some hk hx len 0 (by omega) (Nat.zero_le _) fun j _ => h j
/-- One that is there has a first place. -/
theorem first {P : Nat → Prop} [DecidablePred P] : ∀ {k}, P k → ∃ m, m ≤ k ∧ P m ∧ ∀ j, j < m → ¬P j
  | 0, h => ⟨0, Nat.le_refl _, h, fun _ l => by omega⟩
  | k + 1, h => by
    by_cases q : ∃ m, m ≤ k ∧ P m ∧ ∀ j, j < m → ¬P j
    · obtain ⟨m, a, b⟩ := q; exact ⟨m, by omega, b⟩
    · exact ⟨k + 1, Nat.le_refl _, h, fun j l p => q (by obtain ⟨m, a, b⟩ := first p; exact ⟨m, by omega, b⟩)⟩
theorem index_has {b : Buf O} {len x} (h : ∃ k, k < len ∧ b[k]? = some (some x)) : 0 ≤ tupleIndex_ b len x := by
  obtain ⟨k, a, e⟩ := h; obtain ⟨m, l, e, f⟩ := first (P := fun k => b[k]? = some (some x)) e
  rw [index_some (by omega) e f]; omega
theorem add_new {b : Buf O} {len x} (h : ∀ k, k < len → b[k]? ≠ some (some x)) : tupleAdd_ b len x = (b.set len (some x), 1) := by unfold tupleAdd_; rw [index_none h, ite_eq_left (by decide)]
theorem add_old {b : Buf O} {len x} (h : ∃ k, k < len ∧ b[k]? = some (some x)) : tupleAdd_ b len x = (b, 0) := by unfold tupleAdd_; rw [ite_eq_right (by have := index_has h; omega)]
theorem add_B {l : List O} {f x} (h : x ∉ l) : tupleAdd_ (B l (f + 1)) l.length x = (B (l ++ [x]) f, 1) := by
  rw [add_new, B_set]; intro k a e; rw [B_get a] at e; exact h (Option.some.inj (Option.some.inj e) ▸ List.getElem_mem a)
theorem add_B' {l : List O} {f x} (h : x ∈ l) : tupleAdd_ (B l f) l.length x = (B l f, 0) := by
  obtain ⟨k, a, e⟩ := List.getElem_of_mem h; exact add_old ⟨k, a, by rw [B_get a, e]⟩
theorem fresh_len : ∀ {l acc : List O}, acc.length ≤ (fresh acc l).length ∧ (fresh acc l).length ≤ acc.length + l.length
  | [], _ => ⟨Nat.le_refl _, Nat.le_refl _⟩
  | x :: l, acc => by
    unfold fresh; by_cases h : x ∈ acc
    · rw [ite_eq_left h]; have := fresh_len (l := l) (acc := acc); simp only [List.length_cons]; omega
    · rw [ite_eq_right h]; have := fresh_len (l := l) (acc := acc ++ [x]); simp only [List.length_append, List.length_cons, List.length_nil] at *; omega
theorem addAll_B : ∀ {l acc : List O} {f}, l.length ≤ f → addAll_ (B acc f) acc.length l = (B (fresh acc l) (acc.length + f - (fresh acc l).length), (fresh acc l).length)
  | [], acc, f, _ => by show (B acc f, acc.length) = (B acc (acc.length + f - acc.length), acc.length); rw [Nat.add_sub_cancel_left]
  | x :: l, acc, f, h => by
    simp only [List.length_cons] at h
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    unfold addAll_ fresh; by_cases q : x ∈ acc
    · rw [ite_eq_left q, add_B' q]; exact addAll_B (by omega)
    · rw [ite_eq_right q, add_B q]
      have := addAll_B (l := l) (acc := acc ++ [x]) (f := g) (by omega)
      rw [show (acc ++ [x]).length = acc.length + 1 by simp] at this
      rw [show acc.length + (g + 1) = acc.length + 1 + g by omega]; exact this
omit [DecidableEq O] in
theorem writes_B : ∀ {src acc : List O} {f i at_}, at_ + i = acc.length → writes (B acc (f + src.length)) at_ src i = B (acc ++ src) f
  | [], acc, f, _, _, _ => by unfold writes; simp
  | x :: src, acc, f, i, a, e => by
    unfold writes; rw [e, show f + (x :: src).length = f + src.length + 1 by simp; omega, B_set, writes_B (by simp; omega)]; simp
omit [DecidableEq O] in
theorem extend_B {acc src : List O} {f} : tupleExtend_ (B acc (f + 1)) acc.length src = some (B (acc ++ src) f, acc.length + src.length) := by
  unfold tupleExtend_; rw [ite_eq_right (by rw [B_length]; omega)]
  rw [show resize (B acc (f + 1)) ((B acc (f + 1)).length + src.length - 1) = B acc (f + src.length) from ?_, writes_B rfl]
  cases src with
  | nil =>
    show resize _ ((B acc (f + 1)).length - 1) = B acc f
    unfold resize; rw [B_length, show acc.length + (f + 1) - 1 = (B acc f).length by rw [B_length]; omega, show B acc (f + 1) = B acc f ++ [none] by unfold B; rw [List.replicate_succ', List.append_assoc], List.take_left' rfl, B_length, show acc.length + f - (acc.length + (f + 1)) = 0 by omega]; simp
  | cons x src => rw [show (B acc (f + 1)).length + (x :: src).length - 1 = (B acc (f + 1)).length + src.length by simp, resize_grow]; congr 1; simp; omega
/-- The parameters as a tuple, asked for the place of one -/
theorem index_ps {ps : List O} {x} : (x ∉ ps → tupleIndex_ (ps.map some) ps.length x = -1) ∧ (x ∈ ps → 0 ≤ tupleIndex_ (ps.map some) ps.length x) := by
  constructor
  · intro h; refine index_none fun k a e => h ?_
    simp only [List.getElem?_map, List.getElem?_eq_getElem a, Option.map_some, Option.some.injEq] at e; exact e ▸ List.getElem_mem a
  · intro h; obtain ⟨k, a, e⟩ := List.getElem_of_mem h
    exact index_has ⟨k, a, by simp [a, e]⟩
theorem bound_none : ∀ {ps vs : List O} {x}, ps.length = vs.length → (bound ps vs x = none ↔ x ∉ ps)
  | [], [], _, _ => by simp [bound]
  | p :: ps, v :: vs, x, h => by
    unfold bound; by_cases q : p = x
    · rw [ite_eq_left q]; simp [q]
    · rw [ite_eq_right q, bound_none (by simpa using h)]; simp [Ne.symm q]
theorem bound_get : ∀ {ps vs : List O} {x} {k : Nat} {d}, ps.length = vs.length → ps[k]? = some x → (∀ j, j < k → ps[j]? ≠ some x) → bound ps vs x = some (vs.getD k d)
  | p :: ps, v :: vs, x, 0, d, _, e, _ => by unfold bound; rw [ite_eq_left (by simpa using e)]; rfl
  | p :: ps, v :: vs, x, k + 1, d, h, e, f => by
    unfold bound; rw [ite_eq_right (fun q => f 0 (Nat.succ_pos _) (by simp [q]))]
    exact (bound_get (by simpa using h) (by simpa using e) fun j l => by simpa using f (j + 1) (by omega)).trans rfl
theorem bound_index {ps vs : List O} {x d} (e : ps.length = vs.length) (h : x ∈ ps) : bound ps vs x = some (vs.getD (tupleIndex_ (ps.map some) ps.length x).toNat d) ∧ ps.getD (tupleIndex_ (ps.map some) ps.length x).toNat d = x := by
  obtain ⟨k, a, q⟩ := List.getElem_of_mem h
  obtain ⟨m, l, u, f⟩ := first (P := fun k => ps[k]? = some x) (k := k) (by simp [a, q])
  rw [index_some (k := m) (by omega) (by simp [u]) fun j l => by have := f j l; simpa using this]
  exact ⟨bound_get e u f, by simp [List.getD, u]⟩
end PyLean.CoreLibs.Gal

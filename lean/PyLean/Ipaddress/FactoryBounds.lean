import PyLean.Ipaddress.Factory
import PyLean.Ipaddress.Parse6Errors
import PyLean.Ipaddress.Parse6Spec
import PyLean.Ipaddress.Subnets

/-!
Bounds used by the construction properties (`FactoryProps`): every address the classes accept
fits in `max_prefixlen` bits, and every mask `_make_netmask` accepts is at most `max_prefixlen`.
-/

namespace PyLean.Ipaddress

open PyLean

theorem foldl_base_lt (B : Nat) (hB : 0 < B) :
    ∀ (L : List Nat) (x : Nat), (∀ v ∈ L, v < B) →
      L.foldl (fun v h => v * B + h) x < (x + 1) * B ^ L.length := by
  intro L
  induction L with
  | nil => intro x _; simp
  | cons a t ih =>
    intro x hv
    simp only [List.foldl_cons, List.length_cons]
    have ha := hv a (by simp)
    have := ih (x * B + a) (fun v hv' => hv v (by simp [hv']))
    calc _ < (x * B + a + 1) * B ^ t.length := this
      _ ≤ ((x + 1) * B) * B ^ t.length := Nat.mul_le_mul_right _ (by rw [Nat.add_mul]; omega)
      _ = (x + 1) * B ^ (t.length + 1) := by rw [Nat.pow_succ]; ac_rfl

/-- The type invariant of a bytes object: every item is below 256. -/
def AObj.BytesOk : AObj → Prop
  | .bytes b => ∀ x ∈ b, x < 256
  | _ => True

theorem fromBytesBig_lt (b : List Nat) (hb : ∀ x ∈ b, x < 256) : fromBytesBig b < 256 ^ b.length := by
  have := foldl_base_lt 256 (by decide) b 0 hb
  simpa [fromBytesBig] using this

theorem hexValC_lt (c : Char) (h : isHexC c = true) : hexValC c < 16 := by
  simp only [isHexC, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  unfold hexValC
  split
  · omega
  · split <;> omega

theorem hexVal_lt (s : List Char) (h : s.all isHexC = true) : hexVal s < 16 ^ s.length := by
  have := foldl_base_lt 16 (by decide) (s.map hexValC) 0 (by
    intro v hv
    simp only [List.mem_map] at hv
    obtain ⟨c, hc, rfl⟩ := hv
    exact hexValC_lt c (List.all_eq_true.mp h c hc))
  simpa [hexVal, List.foldl_map] using this

theorem parseHextet_lt (s : List Char) (v : Nat) (h : parseHextet s = .ok v) : v < 65536 := by
  unfold parseHextet at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · rename_i h1 h2 _
        cases h
        have := hexVal_lt s (by simpa using h1)
        have h4 : 16 ^ s.length ≤ 16 ^ 4 := Nat.pow_le_pow_right (by decide) (by omega)
        omega

theorem parseHextets_ok : ∀ (L : List (List Char)) (vs : List Nat), parseHextets L = .ok vs →
    vs.length = L.length ∧ ∀ v ∈ vs, v < 65536 := by
  intro L
  induction L with
  | nil => intro vs h; simp [parseHextets] at h; subst h; simp
  | cons p ps ih =>
    intro vs h
    simp only [parseHextets] at h
    split at h
    · cases h
    · rename_i v hv
      cases hr : parseHextets ps with
      | error e => rw [hr] at h; cases h
      | ok ws =>
        rw [hr] at h
        simp only [Except.map, Except.ok.injEq] at h
        subst h
        obtain ⟨h1, h2⟩ := ih ws hr
        refine ⟨by simp [h1], ?_⟩
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact parseHextet_lt p x hv
        · exact h2 x hx

theorem layout_sum (s : List Char) (parts : List (List Char)) (hi lo sk : Nat)
    (h : ipv6Layout s parts = .ok (hi, lo, sk)) : hi + lo + sk = 8 := by
  by_cases h9 : parts.length > 9
  · unfold ipv6Layout at h; simp only [h9, ↓reduceIte] at h; cases h
  by_cases h2 : 2 ≤ (innerEmpty parts).length
  · unfold ipv6Layout at h; rw [skipScan_eq] at h
    simp only [h9, ↓reduceIte, decide_eq_true h2] at h; cases h
  cases hk : innerEmpty parts with
  | nil =>
    rw [layout_noskip s parts h9 hk] at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨h1, h2, h3⟩ := h
          omega
  | cons k t =>
    have ht : t = [] := by
      rw [hk] at h2; cases t with
      | nil => rfl
      | cons _ _ => simp at h2
    subst ht
    rw [layout_skip s parts k h9 hk] at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨h1, h2, h3⟩ := h
          omega

theorem combine_lt (A B : List Nat) (sk : Nat) (hA : ∀ v ∈ A, v < 65536) (hB : ∀ v ∈ B, v < 65536) :
    combine A sk B < 65536 ^ (A.length + sk + B.length) := by
  unfold combine
  have h1 := foldl_base_lt 65536 (by decide) A 0 hA
  simp only [Nat.zero_add, Nat.one_mul] at h1
  have h2 := foldl_base_lt 65536 (by decide) B
    (A.foldl (fun v h => v * 65536 + h) 0 * 65536 ^ sk) hB
  have h3 : A.foldl (fun v h => v * 65536 + h) 0 * 65536 ^ sk + 1 ≤ 65536 ^ (A.length + sk) := by
    rw [Nat.pow_add]
    have := Nat.mul_le_mul_right (65536 ^ sk) (show A.foldl (fun v h => v * 65536 + h) 0 + 1 ≤ 65536 ^ A.length by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    have : 0 < 65536 ^ sk := Nat.pow_pos (by decide)
    omega
  calc _ < _ := h2
    _ ≤ 65536 ^ (A.length + sk) * 65536 ^ B.length := Nat.mul_le_mul_right _ h3
    _ = _ := by rw [← Nat.pow_add]

theorem ipv6Hextets_lt (s : List Char) (parts : List (List Char)) (hi lo sk n : Nat)
    (hs : hi + lo + sk = 8) (h : ipv6Hextets s parts hi lo sk = .ok n) : n < 2 ^ 128 := by
  unfold ipv6Hextets at h
  split at h
  · cases h
  · rename_i vs hvs
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    obtain ⟨hl, hb⟩ := parseHextets_ok _ vs hvs
    have hlen : vs.length ≤ hi + lo := by
      rw [hl]; simp only [List.length_append, List.length_take, List.length_drop]; omega
    have := combine_lt (vs.take hi) (vs.drop hi) sk (fun v hv => hb v (List.mem_of_mem_take hv))
      (fun v hv => hb v (List.mem_of_mem_drop hv))
    have e : (vs.take hi).length + sk + (vs.drop hi).length = vs.length + sk := by
      simp only [List.length_take, List.length_drop]; omega
    rw [e] at this
    have : 65536 ^ (vs.length + sk) ≤ 65536 ^ 8 := Nat.pow_le_pow_right (by decide) (by omega)
    have e2 : (2 : Nat) ^ 128 = 65536 ^ 8 := by decide
    omega

theorem ipIntFromString6_lt (s : List Char) (n : Nat) (h : ipIntFromString6 s = .ok n) : n < 2 ^ 128 := by
  unfold ipIntFromString6 at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · rename_i parts' _
          split at h
          · cases h
          · rename_i lay hlay
            obtain ⟨hi, lo, sk⟩ := lay
            exact ipv6Hextets_lt s parts' hi lo sk n (layout_sum s parts' hi lo sk hlay) h

end PyLean.Ipaddress

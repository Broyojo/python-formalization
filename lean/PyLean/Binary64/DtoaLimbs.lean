import PyLean.Binary64.BigintProps2
import PyLean.Binary64.BigintProps
import PyLean.Binary64.Dtoa

/-!
# The limb invariants behind the digit bound of `_Py_dg_dtoa`

Every limb the bigint kernel of `Python/dtoa.c` produces is below `2 ^ 32`. The digit loop
`fixedDigits` takes the quotient digit from the top limbs alone (`quorem`, dtoa.c:1141-1205:
`q = b->x[n] / (S->x[n] + 1)`), so with limbs below `2 ^ 32` and a divisor top limb of at least
`2 ^ 26` (dshift leaves four leading zero bits) the digit is at most 32, whatever the value of `b`.
-/

namespace PyLean.Binary64
open Bigint

theorem limbs32_multaddLoop (m : Nat) (hm : m < 2 ^ 32) : ∀ (x : List Nat) (c : Nat),
    Limbs32 x → c ≤ m → Limbs32 (multaddLoop m x c) := by
  intro x
  induction x with
  | nil =>
    intro c _ hc
    unfold multaddLoop
    split
    · intro d hd; simp at hd; omega
    · intro d hd; simp at hd
  | cons d ds ih =>
    intro c hl hc
    have hd : d < 2 ^ 32 := hl d (by simp)
    have hds : Limbs32 ds := fun a ha => hl a (by simp [ha])
    unfold multaddLoop
    intro e he
    simp only [List.mem_cons] at he
    rcases he with rfl | he
    · exact Nat.mod_lt _ (by decide)
    · refine ih ((d * m + c) / 2 ^ 32) hds ?_ e he
      have : d * m + c ≤ 2 ^ 32 * m := by
        have : d * m ≤ (2 ^ 32 - 1) * m := Nat.mul_le_mul_right m (by omega)
        have h2 : (2 ^ 32 - 1) * m + m = 2 ^ 32 * m := by
          rw [Nat.sub_mul, Nat.one_mul]; have : m ≤ 2 ^ 32 * m := Nat.le_mul_of_pos_left m (by decide)
          omega
        omega
      exact (Nat.div_le_of_le_mul (by omega))

theorem limbs32_multadd (b : Bigint) (m : Nat) (hm : m < 2 ^ 32) (hb : Limbs32 b.x) :
    Limbs32 (multadd b m 0).x := limbs32_multaddLoop m hm b.x 0 hb (Nat.zero_le _)

theorem limbs32_lshiftLoop {k : Nat} (h0 : 0 < k) (h1 : k < 32) : ∀ (x : List Nat) (z : Nat),
    Limbs32 x → z < 2 ^ k → Limbs32 (lshiftLoop k x z) := by
  intro x
  induction x with
  | nil =>
    intro z _ hz
    unfold lshiftLoop
    split
    · intro d hd; simp at hd; subst hd; exact Nat.lt_of_lt_of_le hz (Nat.pow_le_pow_right (by decide) (by omega))
    · intro d hd; simp at hd
  | cons d ds ih =>
    intro z hl hz
    have hd : d < 2 ^ 32 := hl d (by simp)
    have hds : Limbs32 ds := fun a ha => hl a (by simp [ha])
    have hp : 2 ^ k * 2 ^ (32 - k) = 2 ^ 32 := by
      rw [← Nat.pow_add]; congr 1; omega
    have hw : 0 < 2 ^ (32 - k) := Nat.two_pow_pos _
    have hq : d / 2 ^ (32 - k) < 2 ^ k := by
      apply Nat.div_lt_of_lt_mul
      rw [Nat.mul_comm, hp]; exact hd
    unfold lshiftLoop
    intro e he
    simp only [List.mem_cons] at he
    rcases he with rfl | he
    · exact Nat.or_lt_two_pow (Nat.mod_lt _ (by decide))
        (Nat.lt_of_lt_of_le hz (Nat.pow_le_pow_right (by decide) (by omega)))
    · exact ih _ hds hq e he

theorem limbs32_lshift (b : Bigint) (k : Nat) (hb : Limbs32 b.x) : Limbs32 (lshift b k).x := by
  unfold lshift
  split
  · exact hb
  · dsimp only
    split
    · rename_i hk
      intro d hd
      simp only [List.mem_append, List.mem_replicate] at hd
      rcases hd with ⟨_, rfl⟩ | hd
      · decide
      · exact limbs32_lshiftLoop (by simp at hk; omega) (Nat.mod_lt _ (by decide)) b.x 0 hb
          (Nat.two_pow_pos _) d hd
    · intro d hd
      simp only [List.mem_append, List.mem_replicate] at hd
      rcases hd with ⟨_, rfl⟩ | hd
      · decide
      · exact hb d hd

theorem mem_of_mem_dropWhile' {α : Type} (p : α → Bool) : ∀ (l : List α) (a : α),
    a ∈ l.dropWhile p → a ∈ l := by
  intro l
  induction l with
  | nil => intro a h; simpa using h
  | cons x xs ih =>
    intro a h
    unfold List.dropWhile at h
    split at h
    · exact List.mem_cons_of_mem _ (ih a h)
    · exact h

theorem limbs32_trimHigh (x : List Nat) (h : Limbs32 x) : Limbs32 (trimHigh x) := by
  intro d hd
  unfold trimHigh at hd
  simp only [List.mem_reverse] at hd
  exact h d (by simpa using mem_of_mem_dropWhile' _ _ _ hd)

theorem limbs32_multInner (y : Nat) (hy : y < 2 ^ 32) : ∀ (xa xc : List Nat) (carry : Nat),
    Limbs32 xa → Limbs32 xc → carry < 2 ^ 32 → Limbs32 (multInner y xa xc carry) := by
  intro xa
  induction xa with
  | nil =>
    intro xc carry _ hc hcar
    cases xc with
    | nil => unfold multInner; intro d hd; simp at hd
    | cons c cs =>
      unfold multInner
      intro d hd
      simp only [List.mem_cons] at hd
      rcases hd with rfl | hd
      · exact hcar
      · exact hc d (List.mem_cons_of_mem _ hd)
  | cons a as ih =>
    intro xc carry ha hc hcar
    cases xc with
    | nil => unfold multInner; intro d hd; simp at hd
    | cons c cs =>
      have had : a < 2 ^ 32 := ha a (by simp)
      have hcd : c < 2 ^ 32 := hc c (by simp)
      unfold multInner
      intro d hd
      simp only [List.mem_cons] at hd
      rcases hd with rfl | hd
      · exact Nat.mod_lt _ (by decide)
      · refine ih cs ((a * y + c + carry) / 2 ^ 32) (fun x hx => ha x (by simp [hx]))
          (fun x hx => hc x (by simp [hx])) ?_ d hd
        have h1 : a * y ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
          Nat.mul_le_mul (by omega) (by omega)
        apply Nat.div_lt_of_lt_mul
        have : (2 ^ 32 - 1) * (2 ^ 32 - 1) + (2 ^ 32 - 1) + (2 ^ 32 - 1) < 2 ^ 32 * 2 ^ 32 := by
          decide
        omega

theorem limbs32_multOuter (xa : List Nat) (hxa : Limbs32 xa) : ∀ (ys xc : List Nat),
    Limbs32 ys → Limbs32 xc → Limbs32 (multOuter xa ys xc) := by
  intro ys
  induction ys with
  | nil => intro xc _ hc; unfold multOuter; exact hc
  | cons y ys ih =>
    intro xc hys hc
    have hy : y < 2 ^ 32 := hys y (by simp)
    have hys' : Limbs32 ys := fun a ha => hys a (by simp [ha])
    unfold multOuter
    have hin : Limbs32 (if y != 0 then multInner y xa xc 0 else xc) := by
      split
      · exact limbs32_multInner y hy xa xc 0 hxa hc (by decide)
      · exact hc
    generalize (if y != 0 then multInner y xa xc 0 else xc) = r at hin
    cases r with
    | nil => intro d hd; simp at hd
    | cons c cs =>
      show Limbs32 (c :: multOuter xa ys cs)
      intro d hd
      simp only [List.mem_cons] at hd
      rcases hd with rfl | hd
      · exact hin d (by simp)
      · exact ih cs hys' (fun x hx => hin x (by simp [hx])) d hd

theorem limbs32_mult (a b : Bigint) (ha : Limbs32 a.x) (hb : Limbs32 b.x) :
    Limbs32 (mult a b).x := by
  unfold mult
  split
  · intro d hd; simp at hd; subst hd; decide
  · dsimp only
    have key : ∀ (p q : Bigint), Limbs32 p.x → Limbs32 q.x →
        Limbs32 (trimHigh (multOuter p.x q.x (List.replicate (p.wds + q.wds) 0))) := by
      intro p q hp hq
      apply limbs32_trimHigh
      exact limbs32_multOuter p.x hp _ _ hq (fun d hd => by
        simp only [List.mem_replicate] at hd; rw [hd.2]; decide)
    split
    · exact key b a hb ha
    · exact key a b ha hb

theorem p5s_size : p5s.size = 8 := by decide +kernel

theorem limbs32_p5s_small : ∀ i, i < 8 → (p5s[i]!).x.all (· < 2 ^ 32) = true := by decide +kernel

theorem limbs32_p5s (i : Nat) : Limbs32 (p5s[i]!).x := by
  by_cases hi : i < 8
  · intro d hd
    have := limbs32_p5s_small i hi
    simp only [List.all_eq_true, decide_eq_true_eq] at this
    exact this d hd
  · have hs : ¬ i < p5s.size := by rw [p5s_size]; exact hi
    have : p5s[i]! = default := by
      simp [getElem!_neg, hs]
    rw [this]
    intro d hd
    have e : (default : Bigint).x = [] := rfl
    rw [e] at hd
    simp at hd

theorem limbs32_pow5Loop : ∀ (fuel i k : Nat) (b : Bigint), Limbs32 b.x →
    Limbs32 (pow5Loop fuel i k b).x := by
  intro fuel
  induction fuel with
  | zero => intro i k b hb; unfold pow5Loop; exact hb
  | succ f ih =>
    intro i k b hb
    unfold pow5Loop
    have hb1 : Limbs32 (if k &&& 1 != 0 then mult b (p5s[i]!) else b).x := by
      split
      · exact limbs32_mult _ _ hb (limbs32_p5s i)
      · exact hb
    dsimp only
    by_cases h2 : (k / 2 == 0) = true
    · simp only [h2, ite_true]; exact hb1
    · simp only [h2, ite_false]; exact ih _ _ _ hb1

theorem getD_small (n : Nat) : [5, 25, 125].getD n 0 < 2 ^ 32 := by
  by_cases hn : n < 3
  · have : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
    decide

theorem limbs32_pow5mult (b0 : Bigint) (k : Nat) (hb : Limbs32 b0.x) :
    Limbs32 (pow5mult b0 k).x := by
  unfold pow5mult
  dsimp only
  have hm : Limbs32 (if k &&& 3 != 0 then multadd b0 ([5, 25, 125].getD ((k &&& 3) - 1) 0) 0 else b0).x := by
    split
    · refine limbs32_multadd _ _ ?_ hb
      exact getD_small _
    · exact hb
  split
  · exact hm
  · exact limbs32_pow5Loop _ _ _ _ hm

theorem limbs32_quoremSub (q : Nat) : ∀ (ss bs : List Nat) (c br : Nat), Limbs32 bs →
    Limbs32 (quoremSub q ss bs c br) := by
  intro ss
  induction ss with
  | nil => intro bs c br hb; unfold quoremSub; exact hb
  | cons s ss ih =>
    intro bs c br hb
    cases bs with
    | nil => unfold quoremSub; intro d hd; simp at hd
    | cons b bs =>
      unfold quoremSub
      intro d hd
      simp only [List.mem_cons] at hd
      rcases hd with rfl | hd
      · exact Nat.mod_lt _ (by decide)
      · exact ih bs _ _ (fun x hx => hb x (by simp [hx])) d hd

theorem limbs32_trimKeep1 (x : List Nat) (h : Limbs32 x) : Limbs32 (trimKeep1 x) := by
  unfold trimKeep1
  have h1 := limbs32_trimHigh x h
  cases hx : trimHigh x with
  | nil => simp only [hx]; intro d hd; exact h d (List.mem_of_mem_take hd)
  | cons a l => simp only [hx]; rw [hx] at h1; exact h1

theorem limbs32_quorem_snd (b S : Bigint) (hb : Limbs32 b.x) : Limbs32 (quorem b S).2.x := by
  unfold quorem
  split
  · exact hb
  · dsimp only
    have h1 : Limbs32 (if (b.top / (S.top + 1)) != 0 then
        { b with x := if (quoremSub (b.top / (S.top + 1)) S.x b.x 0 0).getLastD 0 == 0 then
            trimKeep1 (quoremSub (b.top / (S.top + 1)) S.x b.x 0 0)
          else quoremSub (b.top / (S.top + 1)) S.x b.x 0 0 } else b).x := by
      split
      · dsimp only
        split
        · exact limbs32_trimKeep1 _ (limbs32_quoremSub _ _ _ _ _ hb)
        · exact limbs32_quoremSub _ _ _ _ _ hb
      · exact hb
    generalize (if (b.top / (S.top + 1)) != 0 then
        { b with x := if (quoremSub (b.top / (S.top + 1)) S.x b.x 0 0).getLastD 0 == 0 then
            trimKeep1 (quoremSub (b.top / (S.top + 1)) S.x b.x 0 0)
          else quoremSub (b.top / (S.top + 1)) S.x b.x 0 0 } else b) = b1 at h1 ⊢
    split
    · dsimp only
      split
      · exact limbs32_trimKeep1 _ (limbs32_quoremSub _ _ _ _ _ h1)
      · exact limbs32_quoremSub _ _ _ _ _ h1
    · exact h1

theorem ite_le' {c : Prop} [Decidable c] {x y n : Nat} (hx : x ≤ n) (hy : y ≤ n) :
    (if c then x else y) ≤ n := by split <;> assumption

theorem quorem_fst_le (b S : Bigint) (hb : Limbs32 b.x) (hS : 2 ^ 26 ≤ S.top) :
    (quorem b S).1 ≤ 64 := by
  unfold quorem
  have htop : b.top < 2 ^ 32 := by
    unfold Bigint.top
    cases h : b.x.getLastD 0 with
    | zero => decide
    | succ n =>
      have : b.x.getLastD 0 ∈ b.x := by
        rw [List.getLastD_eq_getLast?]
        cases hx : b.x.getLast? with
        | none => simp [hx] at h
        | some v => simp only [Option.getD_some]; exact List.mem_of_getLast? hx
      rw [h] at this
      exact hb _ this
  have hq : b.top / (S.top + 1) ≤ 63 := by
    have : b.top / (S.top + 1) < 64 := by
      apply Nat.div_lt_of_lt_mul
      have : 2 ^ 32 ≤ 64 * (S.top + 1) := by
        have : 64 * 2 ^ 26 = 2 ^ 32 := by decide
        omega
      omega
    omega
  split
  · simp
  · dsimp only
    rw [apply_ite Prod.fst]
    exact ite_le' (by show b.top / (S.top + 1) + 1 ≤ 64; omega) (by show b.top / (S.top + 1) ≤ 64; omega)

theorem bumpUp_lt (n : Nat) (hn : 50 ≤ n) : ∀ (s : List Nat) (k : Int), (∀ d ∈ s, d < n) →
    ∀ d ∈ (bumpUp s k).1, d < n + 1 := by
  intro s
  induction s with
  | nil => intro k _ d hd; unfold bumpUp at hd; simp at hd; omega
  | cons a as ih =>
    intro k hs d hd
    unfold bumpUp at hd
    by_cases ha : (a == 57) = true
    · simp only [ha, ite_true] at hd
      cases as with
      | nil => simp at hd; omega
      | cons b bs =>
        exact ih k (fun x hx => hs x (by simp [hx])) d hd
    · simp only [ha, ite_false] at hd
      have hd' : d ∈ (a + 1) :: as := hd
      simp only [List.mem_cons] at hd'
      rcases hd' with h | hd
      · have := hs a (by simp); omega
      · have := hs d (by simp [hd]); omega

theorem fixedDigits_lt (S : Bigint) (ilim : Int) (hS : 2 ^ 26 ≤ S.top) :
    ∀ (fuel i : Nat) (b : Bigint) (s : List Nat) (k : Int), Limbs32 b.x → (∀ d ∈ s, d < 115) →
      ∀ r, fixedDigits S ilim fuel i b s k = some r → ∀ d ∈ r.1, d < 116 := by
  intro fuel
  induction fuel with
  | zero => intro i b s k _ _ r hr; unfold fixedDigits at hr; simp at hr
  | succ f ih =>
    intro i b s k hb hs r hr d hd
    unfold fixedDigits at hr
    dsimp only at hr
    have hq := quorem_fst_le b S hb hS
    have hs' : ∀ x ∈ (((quorem b S).1 + 48) :: s), x < 115 + 0 := by
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · omega
      · exact hs x hx
    generalize ((quorem b S).1 + 48) :: s = s' at hr hs'
    split at hr
    · simp at hr; subst hr
      have := hs' d hd; omega
    · split at hr
      · split at hr
        · simp at hr; subst hr
          exact bumpUp_lt 115 (by omega) _ _ hs' d hd
        · simp at hr; subst hr
          have := hs' d (mem_of_mem_dropWhile' _ _ _ hd); omega
      · exact ih _ _ _ _ (limbs32_multadd _ _ (by decide) (limbs32_quorem_snd b S hb)) hs' r hr d hd

/-! ## The top limb of the divisor -/

/-- The last limb is nonzero. -/
def TopNz (x : List Nat) : Prop := x ≠ [] ∧ x.getLastD 0 ≠ 0

theorem getLastD_cons_nonempty (d : Nat) (ds : List Nat) (hne : ds ≠ []) :
    (d :: ds).getLastD 0 = ds.getLastD 0 := by
  cases ds with
  | nil => exact absurd rfl hne
  | cons e es => simp [List.getLastD_cons]

theorem topNz_multaddLoop (m : Nat) (hm : 1 ≤ m) : ∀ (x : List Nat) (c : Nat),
    TopNz x → TopNz (multaddLoop m x c) := by
  intro x
  induction x with
  | nil => intro c h; exact absurd rfl h.1
  | cons d ds ih =>
    intro c h
    by_cases hds : ds = []
    · subst hds
      have hd : d ≠ 0 := by simpa using h.2
      unfold multaddLoop
      simp only [multaddLoop]
      by_cases hc : (d * m + c) / 2 ^ 32 = 0
      · have h0 : (d * m + c) % 2 ^ 32 ≠ 0 := by
          have : d * m + c < 2 ^ 32 := by omega
          rw [Nat.mod_eq_of_lt this]
          have := Nat.mul_le_mul (Nat.one_le_iff_ne_zero.mpr hd) hm
          omega
        simp [hc, TopNz, h0]
      · simp [hc, TopNz]
    · have h2 : (d :: ds).getLastD 0 ≠ 0 := h.2
      rw [getLastD_cons_nonempty d ds hds] at h2
      have ht : TopNz ds := ⟨hds, h2⟩
      have := ih ((d * m + c) / 2 ^ 32) ht
      unfold multaddLoop
      refine ⟨by simp, ?_⟩
      have hne : multaddLoop m ds ((d * m + c) / 2 ^ 32) ≠ [] := this.1
      rw [getLastD_cons_nonempty _ _ hne]
      exact this.2

theorem trimHigh_topNz (x : List Nat) (h : trimHigh x ≠ []) : TopNz (trimHigh x) := by
  refine ⟨h, ?_⟩
  unfold trimHigh at h ⊢
  cases hx : x.reverse.dropWhile (· == 0) with
  | nil => simp [hx] at h
  | cons a as =>
    have hh := List.head_dropWhile_not (p := (· == 0)) (l := x.reverse) (by simp [hx])
    simp only [hx] at hh
    simp only [List.head_cons] at hh
    rw [List.getLastD_eq_getLast?, List.getLast?_reverse]
    simp
    intro ha; subst ha; simp at hh

theorem topNz_mult (a b : Bigint) (ha : a.val ≠ 0) (hb : b.val ≠ 0) : TopNz (mult a b).x := by
  have hv := multValue_proven a b
  have hz : (a.isZero || b.isZero) = false := by
    cases h1 : a.isZero <;> cases h2 : b.isZero <;> simp
    · exact hb (isZero_val h2)
    · exact ha (isZero_val h1)
    · exact ha (isZero_val h1)
  have hne : a.val * b.val ≠ 0 := Nat.mul_ne_zero ha hb
  have hx : ∃ Y, (mult a b).x = trimHigh Y := by
    unfold mult
    simp only [hz, Bool.false_eq_true, ↓reduceIte]
    split <;> exact ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ := hx
  have hval : limbsVal (trimHigh Y) ≠ 0 := by
    have : (mult a b).val = limbsVal (mult a b).x := rfl
    rw [hY] at this
    rw [← this, hv]; exact hne
  rw [hY]
  exact trimHigh_topNz Y (fun h => hval (by rw [h]; rfl))

theorem val_ne_p5s (i : Nat) (hi : i < 8) : (p5s[i]!).val ≠ 0 := by
  rw [p5s_val i hi]; exact Nat.ne_of_gt (Nat.pow_pos (by decide))

theorem topNz_pow5Loop : ∀ (fuel i k : Nat) (b : Bigint), i + fuel ≤ 8 → TopNz b.x → b.val ≠ 0 →
    TopNz (pow5Loop fuel i k b).x ∧ (pow5Loop fuel i k b).val ≠ 0 := by
  intro fuel
  induction fuel with
  | zero => intro i k b _ h hv; unfold pow5Loop; exact ⟨h, hv⟩
  | succ f ih =>
    intro i k b hi h hv
    unfold pow5Loop
    dsimp only
    have hb1 : TopNz (if k &&& 1 != 0 then mult b (p5s[i]!) else b).x ∧
        (if k &&& 1 != 0 then mult b (p5s[i]!) else b).val ≠ 0 := by
      split
      · have hp := val_ne_p5s i (by omega)
        refine ⟨topNz_mult _ _ hv hp, ?_⟩
        rw [multValue_proven]; exact Nat.mul_ne_zero hv hp
      · exact ⟨h, hv⟩
    by_cases h2 : (k / 2 == 0) = true
    · simp only [h2, ite_true]; exact hb1
    · simp only [h2, ite_false]; exact ih _ _ _ (by omega) hb1.1 hb1.2

theorem topNz_pow5mult (b0 : Bigint) (k : Nat) (h : TopNz b0.x) (hv : b0.val ≠ 0) :
    TopNz (pow5mult b0 k).x ∧ (pow5mult b0 k).val ≠ 0 := by
  unfold pow5mult
  dsimp only
  have hm : TopNz (if k &&& 3 != 0 then multadd b0 ([5, 25, 125].getD ((k &&& 3) - 1) 0) 0 else b0).x ∧
      (if k &&& 3 != 0 then multadd b0 ([5, 25, 125].getD ((k &&& 3) - 1) 0) 0 else b0).val ≠ 0 := by
    split
    · rename_i hne
      have m3 : k &&& 3 = k % 4 := Nat.and_two_pow_sub_one_eq_mod k 2
      have hk0 : k % 4 ≠ 0 := by simp [m3] at hne; omega
      have hge : 1 ≤ [5, 25, 125].getD ((k &&& 3) - 1) 0 := by
        have : (k &&& 3) - 1 = 0 ∨ (k &&& 3) - 1 = 1 ∨ (k &&& 3) - 1 = 2 := by omega
        rcases this with e | e | e <;> rw [e] <;> decide
      refine ⟨?_, ?_⟩
      · exact topNz_multaddLoop _ hge b0.x 0 h
      · rw [multadd_val]
        have : b0.val * [5, 25, 125].getD ((k &&& 3) - 1) 0 ≠ 0 := Nat.mul_ne_zero hv (by omega)
        omega
    · exact ⟨h, hv⟩
  split
  · exact hm
  · exact topNz_pow5Loop 8 0 (k / 4) _ (by omega) hm.1 hm.2

theorem lshiftLoop_ne_nil (k : Nat) : ∀ (x : List Nat) (z : Nat), x ≠ [] → lshiftLoop k x z ≠ [] := by
  intro x z h
  cases x with
  | nil => exact absurd rfl h
  | cons d ds => unfold lshiftLoop; simp

theorem lshiftLoop_last {k : Nat} (h0 : 0 < k) (h1 : k < 32) : ∀ (x : List Nat) (z : Nat),
    x ≠ [] → Limbs32 x → z < 2 ^ k →
    ((x.getLastD 0) * 2 ^ k < 2 ^ 32 →
      ∃ z', z' < 2 ^ k ∧ (lshiftLoop k x z).getLastD 0 = (x.getLastD 0) * 2 ^ k + z') ∧
    (2 ^ 32 ≤ (x.getLastD 0) * 2 ^ k → (lshiftLoop k x z).getLastD 0 = x.getLastD 0 / 2 ^ (32 - k)) := by
  intro x
  induction x with
  | nil => intro z h; exact absurd rfl h
  | cons d ds ih =>
    intro z hne hl hz
    have hd : d < 2 ^ 32 := hl d (by simp)
    have hds : Limbs32 ds := fun a ha => hl a (by simp [ha])
    have hp : 2 ^ k * 2 ^ (32 - k) = 2 ^ 32 := by
      rw [← Nat.pow_add]; congr 1; omega
    have hw : 0 < 2 ^ (32 - k) := Nat.two_pow_pos _
    have hq : d / 2 ^ (32 - k) < 2 ^ k := by
      apply Nat.div_lt_of_lt_mul
      rw [Nat.mul_comm, hp]; exact hd
    by_cases hds0 : ds = []
    · subst hds0
      have e : ([d] : List Nat).getLastD 0 = d := rfl
      rw [e]
      have hiff : d / 2 ^ (32 - k) = 0 ↔ d * 2 ^ k < 2 ^ 32 := by
        rw [Nat.div_eq_zero_iff]
        have hw' : 2 ^ (32 - k) ≠ 0 := by omega
        simp only [hw', false_or]
        constructor
        · intro h; calc d * 2 ^ k < 2 ^ (32 - k) * 2 ^ k := Nat.mul_lt_mul_of_pos_right h (Nat.two_pow_pos k)
            _ = 2 ^ 32 := by rw [Nat.mul_comm, hp]
        · intro h
          refine Classical.byContradiction fun hc => ?_
          have : 2 ^ (32 - k) ≤ d := by omega
          have := Nat.mul_le_mul_right (2 ^ k) this
          rw [Nat.mul_comm (2 ^ (32 - k)), hp] at this
          omega
      refine ⟨fun hlt => ?_, fun hge => ?_⟩
      · have hz0 : d / 2 ^ (32 - k) = 0 := hiff.2 hlt
        have hshl : shl32 d k = d * 2 ^ k := by unfold shl32; exact Nat.mod_eq_of_lt hlt
        refine ⟨z, hz, ?_⟩
        have hor : shl32 d k ||| z = shl32 d k + z := by
          rw [hshl, Nat.mul_comm]
          exact (Nat.two_pow_add_eq_or_of_lt hz d).symm
        have hor' : d * 2 ^ k ||| z = d * 2 ^ k + z := by rw [← hshl]; exact hor
        simp [lshiftLoop, hz0, hshl, hor']
      · have hz1 : d / 2 ^ (32 - k) ≠ 0 := fun h => by have := hiff.1 h; omega
        simp [lshiftLoop, hz1]
    · have hlast : (d :: ds).getLastD 0 = ds.getLastD 0 := getLastD_cons_nonempty d ds hds0
      rw [hlast]
      have := ih (d / 2 ^ (32 - k)) hds0 hds hq
      have hne2 := lshiftLoop_ne_nil k ds (d / 2 ^ (32 - k)) hds0
      have hl2 : (lshiftLoop k (d :: ds) z).getLastD 0 =
          (lshiftLoop k ds (d / 2 ^ (32 - k))).getLastD 0 := by
        rw [lshiftLoop.eq_2]
        exact getLastD_cons_nonempty _ _ hne2
      rw [hl2]
      exact this

theorem top_shift_arith (t h k' : Nat) (ht : 0 < t) (ht32 : t < 2 ^ 32) (hh : h < 32) (hk0 : 0 < k') (hk1 : k' < 32)
    (hs1 : 2 ^ 31 ≤ t * 2 ^ h) (hs2 : t * 2 ^ h < 2 ^ 32) (hm : (k' + 4 + 32 - h) % 32 = 0) (hhk : h ≤ k' + 4 + 32) :
    (t * 2 ^ k' < 2 ^ 32 → 2 ^ 27 ≤ t * 2 ^ k') ∧ (2 ^ 32 ≤ t * 2 ^ k' → 2 ^ 27 ≤ t / 2 ^ (32 - k')) := by
  have hcases : k' + 4 = h ∨ k' = h + 28 := by omega
  rcases hcases with e | e
  · have e2 : 2 ^ h = 2 ^ k' * 16 := by
      rw [← e, Nat.pow_add]
    refine ⟨fun _ => ?_, fun hge => ?_⟩
    · rw [e2, ← Nat.mul_assoc] at hs1; omega
    · rw [e2, ← Nat.mul_assoc] at hs2; omega
  · have e2 : 2 ^ k' = 2 ^ h * 2 ^ 28 := by rw [e, Nat.pow_add]
    have hle : h ≤ 3 := by omega
    refine ⟨fun hlt => ?_, fun _ => ?_⟩
    · rw [e2, ← Nat.mul_assoc] at hlt
      have : 2 ^ 31 * 2 ^ 28 ≤ t * 2 ^ h * 2 ^ 28 := Nat.mul_le_mul_right _ hs1
      have h3 : 2 ^ 32 ≤ 2 ^ 31 * 2 ^ 28 := by decide
      omega
    · have e3 : 32 - k' = 4 - h := by omega
      rw [e3]
      rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _)]
      have e4 : 2 ^ h * 2 ^ (4 - h) = 2 ^ 4 := by rw [← Nat.pow_add]; congr 1; omega
      have : 2 ^ 27 * 2 ^ (4 - h) * 2 ^ h ≤ t * 2 ^ h := by
        have : 2 ^ 27 * 2 ^ (4 - h) * 2 ^ h = 2 ^ 27 * 2 ^ 4 := by
          rw [Nat.mul_assoc, Nat.mul_comm (2 ^ (4 - h)), e4]
        rw [this]; calc 2 ^ 27 * 2 ^ 4 = 2 ^ 31 := by decide
          _ ≤ _ := hs1
      exact Nat.le_of_mul_le_mul_right this (Nat.two_pow_pos h)

theorem limbs32_top_lt (b : Bigint) (hb : Limbs32 b.x) : b.top < 2 ^ 32 := by
  unfold Bigint.top
  rw [List.getLastD_eq_getLast?]
  cases hx : b.x.getLast? with
  | none => decide
  | some v => exact hb v (List.mem_of_getLast? hx)

theorem getLastD_append_ne (a L : List Nat) (h : L ≠ []) : (a ++ L).getLastD 0 = L.getLastD 0 := by
  rw [List.getLastD_eq_getLast?, List.getLastD_eq_getLast?, List.getLast?_append]
  cases hL : L.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.mp hL) h
  | some v => rfl

theorem lshift_top_ge (b : Bigint) (k : Nat) (hb : Limbs32 b.x) (hn : TopNz b.x)
    (hk : ((k : Int) + 4 - (hi0bits b.top : Int)) % 32 = 0) : 2 ^ 27 ≤ (lshift b k).top := by
  have ht0 : b.top ≠ 0 := hn.2
  have ht32 := limbs32_top_lt b hb
  obtain ⟨hh, hs1, hs2⟩ := hi0bitsSpec_proven.2 b.top (Nat.pos_of_ne_zero ht0) ht32
  have hnz : b.isZero = false := by
    cases hz : b.isZero
    · rfl
    · exfalso
      have := isZero_val hz
      unfold Bigint.isZero at hz
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hz
      obtain ⟨h0, h1⟩ := hz
      unfold Bigint.top at ht0
      unfold Bigint.wds at h1
      unfold Bigint.x0 at h0
      cases hx : b.x with
      | nil => exact hn.1 hx
      | cons a as =>
        cases as with
        | nil => simp [hx] at h0 ht0; exact ht0 h0
        | cons c cs => simp [hx] at h1
  have hbase : ∀ (e : hi0bits b.top = 4), 2 ^ 27 ≤ b.top := by
    intro e
    rw [e] at hs1
    omega
  unfold lshift
  by_cases hz : (k == 0 || b.isZero) = true
  · simp only [hz, ↓reduceIte]
    have : k = 0 := by simpa [hnz] using hz
    subst this
    exact hbase (by omega)
  · simp only [hz, ↓reduceIte]
    by_cases hk' : (k % 32 != 0) = true
    · simp only [hk', ↓reduceIte]
      have hk32 : 0 < k % 32 := by simp at hk'; omega
      have hne : lshiftLoop (k % 32) b.x 0 ≠ [] := lshiftLoop_ne_nil _ _ _ hn.1
      have htop : (List.replicate (k / 32) 0 ++ lshiftLoop (k % 32) b.x 0).getLastD 0 =
          (lshiftLoop (k % 32) b.x 0).getLastD 0 := getLastD_append_ne _ _ hne
      show 2 ^ 27 ≤ (List.replicate (k / 32) 0 ++ lshiftLoop (k % 32) b.x 0).getLastD 0
      rw [htop]
      have hm : ((k % 32) + 4 + 32 - hi0bits b.top) % 32 = 0 := by omega
      have arith := top_shift_arith b.top (hi0bits b.top) (k % 32) (Nat.pos_of_ne_zero ht0) ht32 hh hk32
        (Nat.mod_lt _ (by decide)) hs1 hs2 hm (by omega)
      have hl := lshiftLoop_last hk32 (Nat.mod_lt _ (by decide)) b.x 0 hn.1 hb (Nat.two_pow_pos _)
      have hbt : b.x.getLastD 0 = b.top := rfl
      rw [hbt] at hl
      by_cases hlt : b.top * 2 ^ (k % 32) < 2 ^ 32
      · obtain ⟨z', _, e⟩ := hl.1 hlt
        have := arith.1 hlt
        omega
      · have := hl.2 (by omega)
        have := arith.2 (by omega)
        omega
    · simp only [hk', ↓reduceIte]
      have h0 : k % 32 = 0 := by simpa using hk'
      show 2 ^ 27 ≤ (List.replicate (k / 32) 0 ++ b.x).getLastD 0
      rw [getLastD_append_ne _ _ hn.1]
      exact hbase (by omega)

theorem topNz_S0 (s5 : Nat) :
    let S0 := if 0 < s5 then pow5mult (i2b 1) s5 else i2b 1
    TopNz S0.x ∧ S0.val ≠ 0 ∧ Limbs32 S0.x := by
  intro S0
  have h1 : TopNz (i2b 1).x := by simp [TopNz, i2b]
  have h1v : (i2b 1).val ≠ 0 := by simp [Bigint.val, i2b, limbsVal]
  have h1l : Limbs32 (i2b 1).x := by intro d hd; simp [i2b] at hd; subst hd; decide
  by_cases hs : 0 < s5
  · simp only [S0, hs, ↓reduceIte]
    have := topNz_pow5mult (i2b 1) s5 h1 h1v
    exact ⟨this.1, this.2, limbs32_pow5mult _ _ h1l⟩
  · simp only [S0, hs, ↓reduceIte]
    exact ⟨h1, h1v, h1l⟩

theorem S1_top (s5 : Nat) (s23 : Int) (h : 0 ≤ s23) :
    let S0 := if 0 < s5 then pow5mult (i2b 1) s5 else i2b 1
    let i := dshift S0 s23
    let s24 := s23 + i
    2 ^ 26 ≤ (if 0 < s24 then lshift S0 s24.toNat else S0).top := by
  intro S0 i s24
  obtain ⟨hn, _, hl⟩ := topNz_S0 s5
  have hd := dshiftSpec_proven S0 s23
  have hmax : max s23 0 = s23 := by omega
  rw [hmax] at hd
  have hmod : (((s24.toNat : Nat) : Int) + 4 - (hi0bits S0.top : Int)) % 32 = 0 := by
    have : ((s24.toNat : Nat) : Int) = s24 := by
      have : 0 ≤ s24 := by simp only [s24, i]; have := Nat.zero_le (dshift S0 s23); omega
      omega
    rw [this]; simp only [s24, i]; omega
  by_cases hp : 0 < s24
  · simp only [hp, ↓reduceIte]
    have := lshift_top_ge S0 s24.toNat hl hn hmod
    omega
  · simp only [hp, ↓reduceIte]
    have := lshift_top_ge S0 0 hl hn (by
      have h0 : s24 = 0 := by simp only [s24, i]; have := Nat.zero_le (dshift S0 s23); omega
      rw [h0] at hmod; simpa using hmod)
    have e : lshift S0 0 = S0 := by unfold lshift; simp
    rw [e] at this; omega

theorem limbs32_ite_multadd10 (c : Bool) (b2 : Bigint) (h : Limbs32 b2.x) :
    Limbs32 (if c = true then multadd b2 10 0 else b2).x := by
  split
  · exact limbs32_multadd _ _ (by decide) h
  · exact h

theorem limbs32_ite_lshift (c : Prop) (inst : Decidable c) (b1 : Bigint) (k : Nat) (h : Limbs32 b1.x)
    (h' : Limbs32 b1.x) : Limbs32 (@ite _ c inst (lshift b1 k) b1).x := by
  split
  · exact limbs32_lshift _ _ h
  · exact h'

theorem limbs32_ite_pair {β : Type} (c : Prop) (inst : Decidable c) (x y : Bigint × β)
    (hx : Limbs32 x.1.x) (hy : Limbs32 y.1.x) : Limbs32 (@ite _ c inst x y).1.x := by
  split
  · exact hx
  · exact hy

theorem dtoaBig_digits_lt (u : F64) (mode : Nat) (b0 : Bigint) (be : Int) (bbits : Nat)
    (denorm kc : Bool) (b20 s20 : Int) (b5 s5 : Nat) (k0 ilim0 ilim1 ndigits : Int)
    (hmode : mode ≠ 0) (hmode3 : mode ≠ 3) (hb0 : Limbs32 b0.x) (hs20 : 0 ≤ s20) :
    ∀ r, dtoaBig u mode b0 be bbits denorm kc b20 s20 b5 s5 k0 ilim0 ilim1 ndigits = some r →
      ∀ d ∈ r.1, d < 116 := by
  intro r hr
  unfold dtoaBig at hr
  have hl : (mode == 0) = false := by simpa using hmode
  have h3 : (mode == 3) = false := by simpa using hmode3
  simp only [hl, h3, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hr
  refine fixedDigits_lt _ _ ?_ _ _ _ _ _ ?_ (by simp) r hr
  · exact S1_top s5 _ (by split <;> omega)
  · have hb1 : Limbs32 (if 0 < b5 then (pow5mult b0 b5, i2b 1) else (b0, i2b 1)).fst.x := by
      split
      · exact limbs32_pow5mult _ _ hb0
      · exact hb0
    have hb2 : ∀ (c : Prop) (inst : Decidable c) (k : Nat),
        Limbs32 (@ite _ c inst (lshift (if 0 < b5 then (pow5mult b0 b5, i2b 1) else (b0, i2b 1)).fst k)
          (if 0 < b5 then (pow5mult b0 b5, i2b 1) else (b0, i2b 1)).fst).x :=
      fun c inst k => limbs32_ite_lshift c inst _ k hb1 hb1
    refine limbs32_ite_pair _ _ _ _ ?_ ?_
    · exact limbs32_multadd _ _ (by decide) (hb2 _ _ _)
    · exact hb2 _ _ _

theorem loStep_snd_le (mask s : Nat) (st : Nat × Nat) : (loStep mask s st).2 ≤ st.2 := by
  unfold loStep
  split
  · exact Nat.div_le_self _ _
  · exact Nat.le_refl _

theorem lo0bits_snd_le (y : Nat) : (lo0bits y).2 ≤ y := by
  unfold lo0bits
  dsimp only
  split
  · split
    · exact Nat.le_refl _
    · split
      · exact Nat.div_le_self _ _
      · exact Nat.div_le_self _ _
  · generalize hst : loStep 0x3 2 (loStep 0xf 4 (loStep 0xff 8 (loStep 0xffff 16 (0, y)))) = st
    have hle : st.2 ≤ y := by
      rw [← hst]
      exact Nat.le_trans (loStep_snd_le _ _ _) (Nat.le_trans (loStep_snd_le _ _ _)
        (Nat.le_trans (loStep_snd_le _ _ _) (loStep_snd_le _ _ _)))
    split
    · split
      · exact Nat.le_refl _
      · exact Nat.le_trans (Nat.div_le_self _ _) hle
    · exact hle

theorem limbs32_d2b (d : F64) : Limbs32 (d2b d).1.x := by
  have hy : word1 d < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hz0 : word0 d &&& Frac_mask < 2 ^ 21 :=
    Nat.lt_of_le_of_lt (Nat.and_le_right) (by decide)
  have hlo := lo0bits_snd_le (word1 d)
  unfold d2b
  dsimp only
  generalize hZ : (if (word0 d &&& 2147483647) / 2 ^ Exp_shift != 0 then (word0 d &&& Frac_mask) ||| Exp_msk1
    else word0 d &&& Frac_mask) = z
  have hz21 : z < 2 ^ 21 := by
    rw [← hZ]
    split
    · exact Nat.or_lt_two_pow hz0 (by decide)
    · exact hz0
  have hz32 : z < 2 ^ 32 := Nat.lt_of_lt_of_le hz21 (Nat.pow_le_pow_right (by decide) (by decide))
  have hlz := lo0bits_snd_le z
  have main : Limbs32 (if word1 d != 0 then
      (if (lo0bits (word1 d)).fst != 0 then
        (if z / 2 ^ (lo0bits (word1 d)).fst != 0 then
          [(lo0bits (word1 d)).snd ||| shl32 z (32 - (lo0bits (word1 d)).fst), z / 2 ^ (lo0bits (word1 d)).fst]
         else [(lo0bits (word1 d)).snd ||| shl32 z (32 - (lo0bits (word1 d)).fst)])
       else (if z != 0 then [(lo0bits (word1 d)).snd, z] else [(lo0bits (word1 d)).snd]))
    else [(lo0bits z).snd]) := by
    have a1 : (lo0bits (word1 d)).snd < 2 ^ 32 := Nat.lt_of_le_of_lt hlo hy
    have a2 : (lo0bits z).snd < 2 ^ 32 := Nat.lt_of_le_of_lt hlz hz32
    have a3 : z / 2 ^ (lo0bits (word1 d)).fst < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hz32
    have a4 : (lo0bits (word1 d)).snd ||| shl32 z (32 - (lo0bits (word1 d)).fst) < 2 ^ 32 :=
      Nat.or_lt_two_pow a1 (Nat.mod_lt _ (by decide))
    split
    · split
      · split
        · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl <;> assumption
        · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl; exact a4
      · split
        · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl <;> assumption
        · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl; exact a1
    · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl; exact a2
  split <;> (dsimp only; simpa only [apply_ite Prod.fst] using main)

/-- **On the multiple-precision path of `_Py_dg_dtoa`, every digit is below 116.** For every
mode other than 0 and 3 (so for the 17-digit mode 2 that marshal's `w_float_str` uses), every input
`dtoaBig` can see, with limbs below `2 ^ 32` in the starting bigint (`b0 = d2b(u)`, an invariant
of the data) and a nonnegative power-of-two exponent of the divisor: every digit it returns is
at most `48 + 64 + 1`. The quotient digit comes from the top limbs of the dividend and divisor
alone (`quorem`), the divisor's top limb has four leading zero bits (`dshift`), and no fact about
the size of the dividend, the `log10` estimate or the floating-point quick path is used.
So ASCII holds on this path unconditionally; the small-integer path of the same function
(`smallIntDigits`) is not covered here. -/
def DtoaBigDigits : Prop :=
  ∀ (u : F64) (mode : Nat) (b0 : Bigint) (be : Int) (bbits : Nat) (denorm kc : Bool)
    (b20 s20 : Int) (b5 s5 : Nat) (k0 ilim0 ilim1 ndigits : Int),
    mode ≠ 0 → mode ≠ 3 → Limbs32 b0.x → 0 ≤ s20 →
    ∀ r, dtoaBig u mode b0 be bbits denorm kc b20 s20 b5 s5 k0 ilim0 ilim1 ndigits = some r →
      ∀ d ∈ r.1, d < 116

theorem dtoaBigDigits_proven : DtoaBigDigits :=
  fun u mode b0 be bbits denorm kc b20 s20 b5 s5 k0 ilim0 ilim1 ndigits h1 h2 h3 h4 =>
    dtoaBig_digits_lt u mode b0 be bbits denorm kc b20 s20 b5 s5 k0 ilim0 ilim1 ndigits h1 h2 h3 h4

end PyLean.Binary64

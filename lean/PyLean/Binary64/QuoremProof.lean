import PyLean.Binary64.QuoremGap
import PyLean.Binary64.BigintProps2
import PyLean.Binary64.DtoaLimbs

/-!
# `quorem` (dtoa.c:1141-1205): the corrected statement and its proof

`QuoremSpec` in `Binary64/OpenProps.lean` first left out two things the C code relies on: the limbs
are 32-bit (`ULong`), and `b->wds <= S->wds`, which dtoa.c checks under `#ifdef DEBUG` with
`Bug("oversize b in quorem")`. `QuoremGap.lean` shows the row false without the second.
This file proves the statement with both hypotheses. It touches no registry row.
-/

namespace PyLean.Binary64
open PyLean PyLean.Binary64 PyLean.Binary64.Bigint

/-- A nonempty limb list is `L ++ [t]`, with `val x = val L + 2^(32·|L|) · t`. -/
theorem split_top (x : List Nat) (hne : x ≠ []) (hx : Limbs32 x) :
    ∃ L t, x = L ++ [t] ∧ x.getLastD 0 = t ∧ Limbs32 L ∧ t < 2 ^ 32 ∧
      limbsVal x = limbsVal L + 2 ^ (32 * L.length) * t ∧ limbsVal L < 2 ^ (32 * L.length) := by
  obtain ⟨L, t, h⟩ := List.eq_nil_or_concat x |>.resolve_left hne
  subst h
  have hL : Limbs32 L := fun d hd => hx d (by simp [hd])
  have ht : t < 2 ^ 32 := hx t (by simp)
  refine ⟨L, t, by simp, ?_, hL, ht, ?_, limbsVal_lt L hL⟩
  · simp
  · rw [List.concat_eq_append, limbsVal_append]; simp [limbsVal]

/-- The three-term step of the borrow arithmetic in `quoremSub`. -/
theorem quorem_sub_step (b t br : Nat) (hb : b < 2 ^ 32) (ht : t < 2 ^ 32) (hbr : br ≤ 1) :
    ((b + 2 ^ 64 - t - br) % 2 ^ 64) % 2 ^ 32 + t + br =
        b + 2 ^ 32 * ((b + 2 ^ 64 - t - br) % 2 ^ 64 / 2 ^ 32 % 2) ∧
      (b + 2 ^ 64 - t - br) % 2 ^ 64 / 2 ^ 32 % 2 ≤ 1 := by
  refine ⟨?_, by omega⟩
  omega

/-- `quoremSub` computes `b - q·S` limb by limb, up to a carry out that it drops. -/
theorem quoremSub_val (q : Nat) : ∀ (S b : List Nat) (c br : Nat), Limbs32 S → Limbs32 b →
    S.length = b.length → br ≤ 1 →
    ∃ T, limbsVal b + 2 ^ (32 * S.length) * T =
        limbsVal (quoremSub q S b c br) + q * limbsVal S + c + br ∧
      Limbs32 (quoremSub q S b c br) ∧ (quoremSub q S b c br).length = b.length := by
  intro S
  induction S with
  | nil =>
    intro b c br hS hb hl hbr
    have : b = [] := List.length_eq_zero_iff.1 (by simpa using hl.symm)
    subst this
    exact ⟨c + br, by simp [quoremSub, limbsVal], fun d hd => by simp [quoremSub] at hd, by simp [quoremSub]⟩
  | cons s ss ih =>
    intro b c br hS hb hl hbr
    cases b with
    | nil => simp at hl
    | cons b0 bs =>
      have hs : s < 2 ^ 32 := hS s (by simp)
      have hb0 : b0 < 2 ^ 32 := hb b0 (by simp)
      have hss : Limbs32 ss := fun d hd => hS d (by simp [hd])
      have hbs : Limbs32 bs := fun d hd => hb d (by simp [hd])
      have hl' : ss.length = bs.length := by simpa using hl
      have hst := quorem_sub_step b0 ((s * q + c) % 2 ^ 32) br hb0 (Nat.mod_lt _ (by decide)) hbr
      obtain ⟨T, hT, hlim, hlen⟩ := ih bs ((s * q + c) / 2 ^ 32)
        ((b0 + 2 ^ 64 - (s * q + c) % 2 ^ 32 - br) % 2 ^ 64 / 2 ^ 32 % 2) hss hbs hl' hst.2
      refine ⟨T, ?_, ?_, ?_⟩
      · simp only [quoremSub, limbsVal_cons, List.length_cons]
        have e1 : 2 ^ (32 * (ss.length + 1)) = 2 ^ 32 * 2 ^ (32 * ss.length) := by
          rw [Nat.mul_add, Nat.pow_add, Nat.mul_comm]
        have e2 := Nat.div_add_mod (s * q + c) (2 ^ 32)
        rw [e1]
        generalize (b0 + 2 ^ 64 - (s * q + c) % 2 ^ 32 - br) % 2 ^ 64 / 2 ^ 32 % 2 = bo at *
        generalize (b0 + 2 ^ 64 - (s * q + c) % 2 ^ 32 - br) % 2 ^ 64 % 2 ^ 32 = lo at *
        generalize (s * q + c) / 2 ^ 32 = ca at *
        generalize (s * q + c) % 2 ^ 32 = tt at *
        grind
      · intro d hd
        simp only [quoremSub, List.mem_cons] at hd
        rcases hd with rfl | hd
        · exact Nat.mod_lt _ (by decide)
        · exact hlim d hd
      · simp [quoremSub, hlen]

/-- `trimKeep1` keeps the value, never lengthens, and keeps limbs small. -/
theorem trimKeep1_props (x : List Nat) (hx : Limbs32 x) :
    limbsVal (trimKeep1 x) = limbsVal x ∧ (trimKeep1 x).length ≤ x.length ∧
      Limbs32 (trimKeep1 x) := by
  have hsub : ∀ a ∈ trimHigh x, a ∈ x := by
    intro a ha
    unfold trimHigh at ha
    exact List.mem_reverse.1 (List.dropWhile_subset _ (List.mem_reverse.1 ha))
  have hlen : (trimHigh x).length ≤ x.length := by
    unfold trimHigh
    simp only [List.length_reverse]
    have := (List.dropWhile_sublist (l := x.reverse) (fun x => x == 0)).length_le
    simpa using this
  have hval := trimHigh_val x
  cases h : trimHigh x with
  | nil =>
    rw [h] at hval
    simp only [trimKeep1, h]
    cases x with
    | nil => exact ⟨rfl, by simp, hx⟩
    | cons d ds =>
      simp only [limbsVal_cons] at hval
      have hd : d = 0 := by simp only [limbsVal] at hval; omega
      subst hd
      refine ⟨by simp [limbsVal]; simp only [limbsVal] at hval; omega, by simp, ?_⟩
      intro a ha
      simp at ha
      subst ha
      simp
  | cons y ys =>
    rw [h] at hsub hlen hval
    simp only [trimKeep1, h]
    exact ⟨hval, hlen, fun a ha => hx a (hsub a ha)⟩

/-- `cmp b1 S ≥ 0` is `S ≤ b1`, for `b1` no longer than `S` and `S` of full length. -/
theorem cmp_nonneg_iff (a S : Bigint) (ha : Limbs32 a.x) (hS : Limbs32 S.x) (hw : a.wds ≤ S.wds)
    (h1 : 1 ≤ S.wds) (hlow : 2 ^ (32 * (S.wds - 1)) ≤ S.val) : 0 ≤ cmp a S ↔ S.val ≤ a.val := by
  unfold cmp
  by_cases he : a.wds = S.wds
  · have : ((a.wds : Int) - S.wds != 0) = false := by simp [he]
    simp only [this, Bool.false_eq_true, ↓reduceIte]
    have := cmpLoop_spec a.x.reverse S.x.reverse (by simp only [List.length_reverse]; exact he)
      (by simpa using ha) (by simpa using hS)
    simp only [List.reverse_reverse] at this
    obtain ⟨c1, c2, c3⟩ := this
    show 0 ≤ cmpLoop a.x.reverse S.x.reverse ↔ limbsVal S.x ≤ limbsVal a.x
    rcases Int.lt_trichotomy (cmpLoop a.x.reverse S.x.reverse) 0 with c | c | c
    · have := c1 c; constructor <;> intro h <;> omega
    · have := c2 c; constructor <;> intro h <;> omega
    · have := c3 c; constructor <;> intro h <;> omega
  · have hne : ((a.wds : Int) - S.wds != 0) = true := by simp; omega
    simp only [hne, ↓reduceIte]
    have hlt : a.wds < S.wds := by omega
    have h2 := limbsVal_lt a.x ha
    have h3 : 2 ^ (32 * a.x.length) ≤ 2 ^ (32 * (S.wds - 1)) :=
      Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (by
        have : a.x.length = a.wds := rfl
        omega))
    have h4 : limbsVal a.x < limbsVal S.x := by
      have : S.val = limbsVal S.x := rfl
      have : a.val = limbsVal a.x := rfl
      omega
    have : a.val = limbsVal a.x := rfl
    constructor <;> intro h <;> omega

/-- `quorem`'s first correction, as a function of `b` and `S` (the `b1` of dtoa.c:1163-1181). -/
def quoremB1 (b S : Bigint) : Bigint :=
  if b.top / (S.top + 1) != 0 then
    { b with x := if (quoremSub (b.top / (S.top + 1)) S.x b.x 0 0).getLastD 0 == 0 then
        trimKeep1 (quoremSub (b.top / (S.top + 1)) S.x b.x 0 0)
      else quoremSub (b.top / (S.top + 1)) S.x b.x 0 0 }
  else b

theorem quorem_eq (b S : Bigint) (hb1 : ¬ b.wds < S.wds) :
    quorem b S =
      if 0 ≤ cmp (quoremB1 b S) S then
        (b.top / (S.top + 1) + 1,
          { (quoremB1 b S) with
            x := if (quoremSub 1 S.x (quoremB1 b S).x 0 0).getLastD 0 == 0 then
                trimKeep1 (quoremSub 1 S.x (quoremB1 b S).x 0 0)
              else quoremSub 1 S.x (quoremB1 b S).x 0 0 })
      else (b.top / (S.top + 1), quoremB1 b S) := by
  simp only [quorem, quoremB1, hb1, ↓reduceIte]
  rfl

theorem quoremB1_props (b S : Bigint) (hb : Limbs32 b.x) (hS : Limbs32 S.x)
    (hlen : b.x.length = S.x.length) (hqS : b.top / (S.top + 1) * S.val ≤ b.val) :
    (quoremB1 b S).val + b.top / (S.top + 1) * S.val = b.val ∧ Limbs32 (quoremB1 b S).x ∧
      (quoremB1 b S).x.length ≤ S.x.length := by
  unfold quoremB1
  by_cases h0 : (b.top / (S.top + 1) != 0) = true
  · simp only [h0, ↓reduceIte]
    generalize b.top / (S.top + 1) = q at *
    obtain ⟨T, hT, hRl, hRlen⟩ := quoremSub_val q S.x b.x 0 0 hS hb hlen.symm (by omega)
    have hR := limbsVal_lt _ hRl
    have hbv := limbsVal_lt _ hb
    rw [hRlen] at hR
    rw [← hlen] at hT
    have hbV : b.val = limbsVal b.x := rfl
    have hSV : S.val = limbsVal S.x := rfl
    simp only [Bigint.val] at hqS
    have hT0 : T = 0 := by
      by_cases hT0 : T = 0
      · exact hT0
      · have : 2 ^ (32 * b.x.length) ≤ 2 ^ (32 * b.x.length) * T :=
          Nat.le_mul_of_pos_right _ (by omega)
        omega
    subst hT0
    have hk := trimKeep1_props (quoremSub q S.x b.x 0 0) hRl
    split
    · refine ⟨?_, hk.2.2, by omega⟩
      simp only [Bigint.val]
      omega
    · refine ⟨?_, hRl, by omega⟩
      simp only [Bigint.val]
      omega
  · have : b.top / (S.top + 1) = 0 := by simpa using h0
    simp only [h0, Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, hb, by omega⟩
    rw [this]; simp

theorem quorem_arith (Bp valL valLb t bt q0 : Nat) (hLlt : valL < Bp) (hLb : valLb < Bp)
    (ht : 2 ^ 27 ≤ t) (hq : q0 = bt / (t + 1)) (hlt : valLb + Bp * bt < 10 * (valL + Bp * t)) :
    q0 ≤ 9 ∧ q0 * (valL + Bp * t) ≤ valLb + Bp * bt ∧ valLb + Bp * bt < (q0 + 2) * (valL + Bp * t) := by
  have h1 := Nat.div_add_mod bt (t + 1)
  have h2 := Nat.mod_lt bt (show 0 < t + 1 by omega)
  rw [← hq] at h1
  generalize bt % (t + 1) = r at *
  have hq9 : q0 ≤ 9 := by
    have h3 : Bp * bt < Bp * (10 * (t + 1)) := by grind
    have h4 := Nat.lt_of_mul_lt_mul_left h3
    have h5 : (t + 1) * q0 < (t + 1) * 10 := by omega
    have := Nat.lt_of_mul_lt_mul_left h5
    omega
  refine ⟨hq9, ?_, ?_⟩
  · have e1 : q0 * valL ≤ q0 * Bp := Nat.mul_le_mul_left q0 (Nat.le_of_lt hLlt)
    have e2 : Bp * ((t + 1) * q0) ≤ Bp * bt := Nat.mul_le_mul_left Bp (by omega)
    grind
  · have e1 : bt + 1 ≤ (q0 + 2) * t := by grind
    have e2 : Bp * (bt + 1) ≤ Bp * ((q0 + 2) * t) := Nat.mul_le_mul_left Bp e1
    have e3 : (q0 + 2) * (Bp * t) ≤ (q0 + 2) * (valL + Bp * t) := Nat.mul_le_mul_left _ (by omega)
    grind

/-- The `if x[wds-1]==0 then trim` store of `quorem` leaves a `Normal` Bigint. -/
theorem normal_trimIte (b : Bigint) (x : List Nat) (hl : Limbs32 x) (hne : x ≠ []) :
    Normal { b with x := if x.getLastD 0 == 0 then trimKeep1 x else x } := by
  by_cases h0 : (x.getLastD 0 == 0) = true
  · simp only [h0, ↓reduceIte]
    have hk := trimKeep1_props x hl
    refine ⟨hk.2.2, ?_, ?_⟩
    · unfold trimKeep1
      cases hh : trimHigh x with
      | nil => simpa using hne
      | cons a as => simp
    · unfold trimKeep1
      cases hh : trimHigh x with
      | nil =>
        left
        cases x with
        | nil => exact absurd rfl hne
        | cons a as => simp [Bigint.wds]
      | cons a as =>
        right
        have := trimHigh_topNz x (by rw [hh]; simp)
        rw [hh] at this
        exact this.2
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    refine ⟨hl, hne, Or.inr ?_⟩
    simpa [Bigint.top] using h0

theorem quoremB1_normal (b S : Bigint) (hbN : Normal b) (hS : Limbs32 S.x)
    (hlen : b.x.length = S.x.length) : Normal (quoremB1 b S) := by
  unfold quoremB1
  by_cases h0 : (b.top / (S.top + 1) != 0) = true
  · simp only [h0, ↓reduceIte]
    generalize b.top / (S.top + 1) = q at *
    obtain ⟨T, hT, hRl, hRlen⟩ := quoremSub_val q S.x b.x 0 0 hS hbN.limbs hlen.symm (by omega)
    apply normal_trimIte b _ hRl
    intro h
    rw [h] at hRlen
    exact hbN.ne (List.length_eq_zero_iff.1 (by simpa using hRlen.symm))
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    exact hbN

/-- `QuoremSpec` with the two things `quorem` assumes: 32-bit limbs, and the guard
`b->wds <= S->wds` that dtoa.c checks under `#ifdef DEBUG` (`Bug("oversize b in quorem")`). -/
def QuoremSpecFixed : Prop :=
  ∀ b S : Bigint, Limbs32 b.x → Limbs32 S.x → b.wds ≤ S.wds → 2 ^ 27 ≤ S.top → S.top < 2 ^ 28 →
    b.val < 10 * S.val →
    let r := quorem b S
    b.val = r.1 * S.val + r.2.val ∧ r.2.val < S.val

/-- `QuoremSpecFixed` plus the facts a loop over `quorem` needs: a `Normal` dividend (32-bit limbs,
nonempty, top limb nonzero unless a single limb) leaves a `Normal` remainder, and
`r->wds <= S->wds`. -/
def QuoremSpecLimbs : Prop :=
  ∀ b S : Bigint, Limbs32 b.x → Limbs32 S.x → b.wds ≤ S.wds → 2 ^ 27 ≤ S.top → S.top < 2 ^ 28 →
    b.val < 10 * S.val →
    let r := quorem b S
    (b.val = r.1 * S.val + r.2.val ∧ r.2.val < S.val) ∧ (Normal b → Normal r.2) ∧ r.2.wds ≤ S.wds

theorem quoremSpecLimbs_proven : QuoremSpecLimbs := by
  intro b S hb hS hw ht1 ht2 hlt
  have hSne : S.x ≠ [] := by
    intro h; simp [Bigint.top, h] at ht1
  obtain ⟨L, t, hSx, htop, hL, ht32, hSval, hLlt⟩ := split_top S.x hSne hS
  have htS : S.top = t := htop
  have hn : S.wds = L.length + 1 := by
    have : S.x.length = L.length + 1 := by rw [hSx]; simp
    exact this
  by_cases hb1 : b.wds < S.wds
  · simp only [quorem, hb1, ↓reduceIte]
    have h2 := limbsVal_lt b.x hb
    have h3 : 2 ^ (32 * b.x.length) ≤ 2 ^ (32 * L.length) :=
      Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (by
        have : b.x.length = b.wds := rfl
        omega))
    have h5 : 1 ≤ t := by omega
    have h6 : 2 ^ (32 * L.length) ≤ 2 ^ (32 * L.length) * t := Nat.le_mul_of_pos_right _ h5
    have : b.val = limbsVal b.x := rfl
    have : S.val = limbsVal S.x := rfl
    refine ⟨?_, fun h => h, by omega⟩
    constructor <;> omega
  · have hbne : b.x ≠ [] := by
      intro h
      have : b.wds = 0 := by simp [Bigint.wds, h]
      omega
    obtain ⟨Lb, bt, hbx, hbtop, hLb, hbt32, hbval, hLblt⟩ := split_top b.x hbne hb
    have hlenb : Lb.length = L.length := by
      have h1 : b.x.length = Lb.length + 1 := by rw [hbx]; simp
      have h2 : b.x.length = b.wds := rfl
      omega
    rw [hlenb] at hbval hLblt
    have ht1' : 2 ^ 27 ≤ t := by omega
    have hbtop' : b.top = bt := hbtop
    have hbV : b.val = limbsVal b.x := rfl
    have hSV : S.val = limbsVal S.x := rfl
    have hlt' : limbsVal Lb + 2 ^ (32 * L.length) * bt < 10 * (limbsVal L + 2 ^ (32 * L.length) * t) := by
      rw [← hbval, ← hSval]; exact hlt
    obtain ⟨hq9, hA1, hA2⟩ := quorem_arith (2 ^ (32 * L.length)) (limbsVal L) (limbsVal Lb) t bt
      (b.top / (S.top + 1)) hLlt hLblt ht1' (by rw [hbtop', htS]) hlt'
    rw [← hbval, ← hSval] at hA1 hA2
    have hlen : b.x.length = S.x.length := by
      have h1 : b.x.length = b.wds := rfl
      have h2 : S.x.length = S.wds := rfl
      omega
    have hqS : b.top / (S.top + 1) * S.val ≤ b.val := hA1
    have hA2' : b.val < (b.top / (S.top + 1) + 2) * S.val := hA2
    obtain ⟨hb1v, hb1l, hb1len⟩ := quoremB1_props b S hb hS hlen hqS
    have hb1N : Normal b → Normal (quoremB1 b S) := fun hbN => quoremB1_normal b S hbN hS hlen
    rw [quorem_eq b S hb1]
    generalize quoremB1 b S = b1 at *
    generalize b.top / (S.top + 1) = q0 at *
    have hSlow : 2 ^ (32 * (S.wds - 1)) ≤ S.val := by
      have e1 : S.wds - 1 = L.length := by omega
      have e2 : 2 ^ (32 * L.length) ≤ 2 ^ (32 * L.length) * t := Nat.le_mul_of_pos_right _ (by omega)
      have : S.val = limbsVal S.x := rfl
      rw [e1]; omega
    have hw1 : b1.wds ≤ S.wds := hb1len
    have hcn := cmp_nonneg_iff b1 S hb1l hS hw1 (by omega) hSlow
    by_cases hc : 0 ≤ cmp b1 S
    · simp only [hc, ↓reduceIte]
      have hSle := hcn.mp hc
      have hb1v' : b1.val = limbsVal b1.x := rfl
      have hS' : S.val = limbsVal S.x := rfl
      have hb1lt := limbsVal_lt _ hb1l
      have hlenEq : b1.x.length = S.x.length := by
        apply Classical.byContradiction
        intro hne
        have h3 : 2 ^ (32 * b1.x.length) ≤ 2 ^ (32 * L.length) :=
          Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (by
            have : S.x.length = L.length + 1 := by rw [hSx]; simp
            omega))
        have e2 : 2 ^ (32 * L.length) ≤ 2 ^ (32 * L.length) * t := Nat.le_mul_of_pos_right _ (by omega)
        omega
      obtain ⟨T, hT, hRl, hRlen⟩ := quoremSub_val 1 S.x b1.x 0 0 hS hb1l hlenEq.symm (by omega)
      have hR := limbsVal_lt _ hRl
      rw [hRlen] at hR
      rw [← hlenEq] at hT
      have hT0 : T = 0 := by
        apply Classical.byContradiction
        intro hne
        have : 2 ^ (32 * b1.x.length) ≤ 2 ^ (32 * b1.x.length) * T :=
          Nat.le_mul_of_pos_right _ (by omega)
        omega
      subst hT0
      generalize quoremSub 1 S.x b1.x 0 0 = R at *
      have hk := trimKeep1_props R hRl
      have hm : (q0 + 1) * S.val = q0 * S.val + S.val := by grind
      have hm2 : (q0 + 2) * S.val = q0 * S.val + 2 * S.val := by grind
      simp only [Bigint.val] at hb1v hA2' hSle hm hm2 ⊢
      obtain ⟨hk1, hk2, hk3⟩ := hk
      have hRl' : (R.length = b1.x.length) := hRlen
      have hRne : R ≠ [] := by
        intro h; rw [h] at hRlen
        have h1 : b1.x.length = 0 := by simpa using hRlen.symm
        exact hSne (List.length_eq_zero_iff.1 (by omega))
      refine ⟨?_, fun _ => normal_trimIte b1 R hRl hRne, ?_⟩
      · split
        · omega
        · omega
      · split
        · simp only [Bigint.wds]; omega
        · simp only [Bigint.wds]; omega
    · simp only [hc, ↓reduceIte]
      have hlt1 : ¬ S.val ≤ b1.val := fun h => hc (hcn.mpr h)
      exact ⟨by omega, hb1N, hw1⟩

theorem quoremSpecFixed_proven : QuoremSpecFixed := by
  intro b S hb hS hw ht1 ht2 hlt
  exact (quoremSpecLimbs_proven b S hb hS hw ht1 ht2 hlt).1

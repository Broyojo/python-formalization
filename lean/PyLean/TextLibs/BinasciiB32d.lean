import PyLean.TextLibs.BinasciiB32c
import PyLean.TextLibs.BinasciiB64e

/-!
`binascii.a2b_base32` of 3.15.2, exactly, for every input and every option, as `BinasciiB64e.lean` does
for `a2b_base64`: the result, or the error with its message, is a function of the input written without
the loop.

The bytes of `ignorechars` outside the alphabet (and `'='` with `padded=False`) are taken out first
(`slow32_filter`). On what is left:

* with `'='` in `ignorechars`, the first byte that is neither a data character nor a pad raises "Only
  base32 data is allowed" (or "Padding not allowed"); otherwise the data characters are decoded with the
  count of pads since the last whole group of eight data characters. `pads` is reset only when the eighth
  character of a group sends the loop back to the fast path (`Modules/binascii.c:1814-1816`, where the
  declaration `int pads = 0` runs again), not after each data character as in `a2b_base64`; that is the
  defect `textlibs-binascii-base32-ignored-pad-counts`, and this statement pins it;
* otherwise the input is read as data characters, then pad characters, then the next byte, and each
  message is the one the shape determines.

The end checks are those of `Modules/binascii.c:1820-1849` on the data characters.
-/

namespace PyLean.TextLibs.Binascii

open PyLean

set_option linter.unusedSimpArgs false

/-- A data character of the base32 table. -/
def isD32 (t : Nat → Nat) (x : Nat) : Bool := decide (t x < 32)

/-- A pad character of a padded decode. -/
def isP32 (p : Bool) (x : Nat) : Bool := p && x == 61

/-- The message of a byte the decoder refuses, `Modules/binascii.c:1756-1758`. -/
def junkMsg32 (x : Nat) : String := if x = 61 then "Padding not allowed" else "Only base32 data is allowed"

/-- One data character into the state. -/
def stepD32 (t : Nat → Nat) (st : Dec32) (x : Nat) : Dec32 := decStep32 st (t x)

/-- The decoding of a run of data characters from the start. -/
def dataDec32 (t : Nat → Nat) (D : List Nat) : Dec32 := D.foldl (stepD32 t) {}

/-- The place in the group and the pads counted, with `'='` ignored: a data character moves the place
and, when it ends a group, sets the count to 0; a pad adds one. -/
def tp32 (p : Bool) (isD : Nat → Bool) (acc : Nat × Nat) (w : List Nat) : Nat × Nat :=
  w.foldl (fun a x => if isD x then ((a.1 + 1) % 8, if a.1 = 7 then 0 else a.2)
    else if p && x == 61 then (a.1, a.2 + 1) else a) acc

/-- The checks after the loop on the data characters `D` with `m` pads counted. -/
def finSpec32 (p k : Bool) (t : Nat → Nat) (D : List Nat) (m : Nat) : Py (List Nat) :=
  if D.length % 8 = 1 ∨ D.length % 8 = 3 ∨ D.length % 8 = 6 then .error (err (invMsg32 D.length))
  else if p = true ∧ D.length % 8 ≠ 0 ∧ D.length % 8 + m < 8 then .error (err "Incorrect padding")
  else if k = true ∧ (dataDec32 t D).left ≠ 0 then .error (err "Non-zero padding bits")
  else .ok (dataDec32 t D).out

/-- What `a2b_base32` returns on input `w` that holds no byte the loop passes over. -/
def specW32 (t : Nat → Nat) (p : Bool) (ig : Option (List Nat)) (k : Bool) (w : List Nat) : Py (List Nat) :=
  if ign ig 61 = true then
    match w.find? (fun x => !isD32 t x && !isP32 p x) with
    | some x => .error (err (junkMsg32 x))
    | none => finSpec32 p k t (w.filter (isD32 t)) (tp32 p (isD32 t) (0, 0) w).2
  else
    let D := w.takeWhile (isD32 t)
    match w.dropWhile (isD32 t) with
    | [] => finSpec32 p k t D 0
    | x :: r =>
      if isP32 p x = false then .error (err (junkMsg32 x))
      else if D.length % 8 = 1 ∨ D.length % 8 = 3 ∨ D.length % 8 = 6 then finSpec32 p k t D 1
      else if D.length % 8 = 0 then
        .error (err (if D = [] then "Leading padding not allowed" else "Excess padding not allowed"))
      else
        let j := ((x :: r).takeWhile (isP32 p)).length
        if D.length % 8 + j > 8 then .error (err "Excess padding not allowed")
        else
          match (x :: r).dropWhile (isP32 p) with
          | [] => finSpec32 p k t D j
          | y :: _ =>
            if isD32 t y = true then
              .error (err (if D.length % 8 + j = 8 then "Excess data after padding"
                           else "Discontinuous padding not allowed"))
            else .error (err (junkMsg32 y))

/-- `a2b_base32` as a function of its input: the skipped bytes out, then `specW32`. -/
def spec32 (t : Nat → Nat) (p : Bool) (ig : Option (List Nat)) (k : Bool) (s : List Nat) : Py (List Nat) :=
  specW32 t p ig k (s.filter (fun x => !skip32 t p ig x))

/-! ### The data characters -/

theorem decStep32_with (st : Dec32) (v a : Nat) : decStep32 { st with pads := a } v = { decStep32 st v with pads := a } := by
  obtain ⟨o, p, l, r⟩ := st
  simp only [decStep32]
  split <;> rfl

theorem fold32_with' (t : Nat → Nat) : ∀ (D : List Nat) (st : Dec32) (a : Nat),
    D.foldl (stepD32 t) { st with pads := a } = { D.foldl (stepD32 t) st with pads := a } := by
  intro D
  induction D with
  | nil => intro st a; rfl
  | cons x xs ih =>
    intro st a
    simp only [List.foldl_cons, stepD32]
    rw [decStep32_with]
    exact ih _ a

theorem fold32_with (t : Nat → Nat) (D : List Nat) (st : Dec32) (a P : Nat) :
    { D.foldl (stepD32 t) { st with pads := a } with pads := P } = { D.foldl (stepD32 t) st with pads := P } := by
  rw [fold32_with']

theorem fold32_props (t : Nat → Nat) : ∀ (D : List Nat) (st : Dec32), st.octa < 8 →
    (D.foldl (stepD32 t) st).octa = (st.octa + D.length) % 8 ∧ (D.foldl (stepD32 t) st).pads = st.pads ∧
      (D.foldl (stepD32 t) st).out.length + st.octa * 5 / 8 = st.out.length + (st.octa + D.length) * 5 / 8 := by
  intro D
  induction D with
  | nil => intro st hq; simp; omega
  | cons x xs ih =>
    intro st hq
    obtain ⟨h1, h2, h3⟩ := decStep32_props st (t x) hq
    obtain ⟨q', p', o'⟩ := ih (stepD32 t st x) (by simp only [stepD32]; rw [h1]; omega)
    simp only [stepD32] at q' p' o'
    simp only [List.foldl_cons, stepD32]
    refine ⟨?_, ?_, ?_⟩
    · rw [q', h1]; simp; omega
    · rw [p', h2]
    · rw [h1] at o'
      simp only [List.length_cons]
      omega

theorem dataDec32_props (t : Nat → Nat) (D : List Nat) :
    (dataDec32 t D).octa = D.length % 8 ∧ (dataDec32 t D).out.length = D.length * 5 / 8 ∧
      (dataDec32 t D).pads = 0 := by
  obtain ⟨h1, h2, h3⟩ := fold32_props t D {} (by decide)
  unfold dataDec32
  refine ⟨by simpa using h1, by simpa using h3, h2⟩

theorem fin_spec32 (p k : Bool) (t : Nat → Nat) (D : List Nat) (m : Nat) :
    fin32 p k { dataDec32 t D with pads := m } = finSpec32 p k t D m := by
  obtain ⟨hq, ho, _⟩ := dataDec32_props t D
  rw [fin32_eval]
  simp only [finSpec32, hq]
  by_cases h1 : D.length % 8 = 1 ∨ D.length % 8 = 3 ∨ D.length % 8 = 6
  · rw [if_pos (by rcases h1 with h | h | h <;> simp [h]), if_pos h1]
    have : (dataDec32 t D).out.length / 5 * 8 + D.length % 8 = D.length := by rw [ho]; omega
    rw [this]
  · rw [if_neg (by simp only [Bool.or_eq_true, beq_iff_eq]; omega), if_neg h1]

/-! ### The loop when `'='` is ignored -/

theorem slow32_padIgn (t : Nat → Nat) (p : Bool) (ig : Option (List Nat)) (h61 : 32 ≤ t 61) (hA : ign ig 61 = true) :
    ∀ (w rest : List Nat) (st : Dec32), st.octa < 8 → (∀ x ∈ w, isD32 t x = true ∨ isP32 p x = true) →
      slow32 t p ig (w ++ rest) st =
        slow32 t p ig rest { (w.filter (isD32 t)).foldl (stepD32 t) st with
          pads := (tp32 p (isD32 t) (st.octa, st.pads) w).2 } := by
  intro w
  induction w with
  | nil =>
    intro rest st _ _
    have : ({ st with pads := st.pads } : Dec32) = st := by cases st; rfl
    simp [tp32, this]
  | cons x xs ih =>
    intro rest st ho hw
    rcases hw x (by simp) with hd | hp
    · have hd' : t x < 32 := by simpa [isD32] using hd
      have hx : (x == 61) = false := by apply beq_false_of_ne; intro e; subst e; omega
      obtain ⟨h1, h2, _⟩ := decStep32_props st (t x) ho
      have htp : tp32 p (isD32 t) (st.octa, st.pads) (x :: xs) =
          tp32 p (isD32 t) ((st.octa + 1) % 8, if st.octa = 7 then 0 else st.pads) xs := by
        simp [tp32, hd]
      rw [List.filter_cons_of_pos hd, List.foldl_cons, htp, List.cons_append]
      simp only [slow32, hx, Bool.and_false, Bool.false_eq_true, if_false, if_neg (Nat.not_le.mpr hd'), hA,
        Bool.not_true, and_false]
      by_cases h7 : st.octa = 7
      · rw [if_pos h7, if_pos h7]
        have e := ih rest { decStep32 st (t x) with pads := 0 } (by simp only; rw [h1]; omega)
          (fun y hy => hw y (by simp [hy]))
        rw [fold32_with] at e
        simp only [stepD32, h1] at e ⊢
        exact e
      · rw [if_neg h7, if_neg h7]
        have e := ih rest (decStep32 st (t x)) (by rw [h1]; omega) (fun y hy => hw y (by simp [hy]))
        rw [h1, h2] at e
        exact e
    · have hp' : p = true ∧ x = 61 := by simpa [isP32] using hp
      obtain ⟨hpd, rfl⟩ := hp'
      subst hpd
      have hnd : isD32 t 61 = false := by simp [isD32]; omega
      have e := ih rest { st with pads := st.pads + 1 } ho (fun y hy => hw y (by simp [hy]))
      rw [fold32_with] at e
      rw [List.filter_cons_of_neg (by simp [hnd])]
      have ht : tp32 true (isD32 t) (st.octa, st.pads) (61 :: xs) = tp32 true (isD32 t) (st.octa, st.pads + 1) xs := by
        simp [tp32, hnd]
      rw [ht, List.cons_append]
      simp only [slow32, beq_self_eq_true, Bool.and_self, if_true]
      split
      · exact e
      · first | exact e | simpa [hA] using e

/-! ### The loop with `'='` not ignored -/

theorem slow32_dataPre (t : Nat → Nat) (p : Bool) (ig : Option (List Nat)) (h61 : 32 ≤ t 61) :
    ∀ (D rest : List Nat) (st : Dec32), (∀ x ∈ D, isD32 t x = true) → st.pads = 0 →
      slow32 t p ig (D ++ rest) st = slow32 t p ig rest (D.foldl (stepD32 t) st) := by
  intro D
  induction D with
  | nil => intro rest st _ _; rfl
  | cons x xs ih =>
    intro rest st hD hp
    have hx : t x < 32 := by simpa [isD32] using hD x (by simp)
    rw [List.cons_append, slow32_data t p ig x _ st hx h61 hp, List.foldl_cons]
    exact ih rest _ (fun y hy => hD y (by simp [hy])) (by rw [dec32_pads, hp])

theorem slow32_padsRun (t : Nat → Nat) (ig : Option (List Nat)) (st : Dec32)
    (hq : st.octa = 2 ∨ st.octa = 4 ∨ st.octa = 5 ∨ st.octa = 7) :
    ∀ (m j : Nat) (rest : List Nat), st.octa + j + m ≤ 8 →
      slow32 t true ig (List.replicate m 61 ++ rest) { st with pads := j } =
        slow32 t true ig rest { st with pads := j + m } := by
  have hc : (st.octa == 2 || st.octa == 4 || st.octa == 5 || st.octa == 7) = true := by
    rcases hq with h | h | h | h <;> simp [h]
  intro m
  induction m with
  | zero => intro j rest _; rfl
  | succ m ih =>
    intro j rest hj
    rw [List.replicate_succ, List.cons_append]
    simp only [slow32, beq_self_eq_true, Bool.and_self, if_true, Bool.true_and, hc]
    rw [if_pos (by simp; omega)]
    have := ih (j + 1) rest (by omega)
    rw [show j + 1 + m = j + (m + 1) by omega] at this
    exact this

theorem slow32_padOver (t : Nat → Nat) (ig : Option (List Nat)) (hi : ign ig 61 = false) (st : Dec32)
    (hq : st.octa = 2 ∨ st.octa = 4 ∨ st.octa = 5 ∨ st.octa = 7) (j : Nat) (rest : List Nat) (hj : st.octa + j = 8) :
    slow32 t true ig (61 :: rest) { st with pads := j } = .error (err "Excess padding not allowed") := by
  have hn : (st.octa == 1 || st.octa == 3 || st.octa == 6) = false := by
    rcases hq with h | h | h | h <;> simp [h]
  simp only [slow32, beq_self_eq_true, Bool.and_self, if_true, hi, Bool.false_eq_true, if_false, hn]
  rw [if_neg (by simp; omega), if_neg (by rcases hq with h | h | h | h <;> omega)]

theorem slow32_junk (t : Nat → Nat) (p : Bool) (ig : Option (List Nat)) (x : Nat) (xs : List Nat) (st : Dec32)
    (hk : skip32 t p ig x = false) (hd : isD32 t x = false) (hp : isP32 p x = false) :
    slow32 t p ig (x :: xs) st = .error (err (junkMsg32 x)) := by
  have hd' : 32 ≤ t x := by simpa [isD32] using hd
  have hp' : (p && x == 61) = false := by simpa [isP32] using hp
  have hi : ign ig x = false := by
    simpa [skip32, hp', decide_eq_true hd'] using hk
  simp only [slow32, hp', Bool.false_eq_true, if_false, if_pos hd', hi, Bool.not_false, if_true, junkMsg32]

/-! ### The whole decoder -/

theorem slow_spec32 (t : Nat → Nat) (p : Bool) (ig : Option (List Nat)) (h61 : 32 ≤ t 61) (k : Bool) (w : List Nat)
    (hw : ∀ x ∈ w, skip32 t p ig x = false) :
    (slow32 t p ig w {}).bind (fin32 p k) = specW32 t p ig k w := by
  unfold specW32
  by_cases hA : ign ig 61 = true
  · rw [if_pos hA]
    cases hf : w.find? (fun x => !isD32 t x && !isP32 p x) with
    | some x =>
      obtain ⟨hx, pre, post, hw', hpre⟩ := List.find?_eq_some_iff_append.mp hf
      have hx' : isD32 t x = false ∧ isP32 p x = false := by simpa using hx
      have hpre' : ∀ y ∈ pre, isD32 t y = true ∨ isP32 p y = true := by
        intro y hy
        have := hpre y hy
        cases h1 : isD32 t y <;> cases h2 : isP32 p y <;> simp_all
      rw [hw', slow32_padIgn t p ig h61 hA pre (x :: post) {} (by decide) hpre',
        slow32_junk t p ig x post _ (hw x (by rw [hw']; simp)) hx'.1 hx'.2]
      rfl
    | none =>
      have hall : ∀ y ∈ w, isD32 t y = true ∨ isP32 p y = true := by
        intro y hy
        have := List.find?_eq_none.mp hf y hy
        cases h1 : isD32 t y <;> cases h2 : isP32 p y <;> simp_all
      have := slow32_padIgn t p ig h61 hA w [] {} (by decide) hall
      rw [List.append_nil] at this
      rw [this]
      exact fin_spec32 p k t _ _
  · rw [if_neg hA]
    have hi : ign ig 61 = false := by cases h : ign ig 61 <;> simp_all
    have hD : ∀ x ∈ w.takeWhile (isD32 t), isD32 t x = true := tw_mem _ w
    have e0 := slow32_dataPre t p ig h61 (w.takeWhile (isD32 t)) (w.dropWhile (isD32 t)) {} hD rfl
    rw [List.takeWhile_append_dropWhile] at e0
    simp only
    generalize hDd : w.takeWhile (isD32 t) = D at e0 hD
    have hS := dataDec32_props t D
    have hSe : D.foldl (stepD32 t) {} = dataDec32 t D := rfl
    rw [hSe] at e0
    generalize hS' : dataDec32 t D = S at e0 hS
    obtain ⟨hq, ho, hp0⟩ := hS
    have hSw : ∀ m, ({ dataDec32 t D with pads := m } : Dec32) = { S with pads := m } := by rw [hS']; intro; rfl
    have hS0 : ({ S with pads := 0 } : Dec32) = S := by cases S; simp_all
    have hrest : ∀ y ∈ w.dropWhile (isD32 t), skip32 t p ig y = false := fun y hy => hw y (dw_mem _ _ _ hy)
    rw [e0]
    cases hr : w.dropWhile (isD32 t) with
    | nil =>
      simp only [slow32, Except.bind]
      rw [← fin_spec32, hSw, hS0]
    | cons x r =>
      dsimp only
      rw [hr] at hrest
      have hxd : isD32 t x = false := dw_head _ w x r hr
      by_cases hxp : isP32 p x = false
      · rw [if_pos hxp, slow32_junk t p ig x r S (hrest x (by simp)) hxd hxp]
        rfl
      · rw [if_neg hxp]
        have hxp' : p = true ∧ x = 61 := by simpa [isP32] using hxp
        obtain ⟨hpd, rfl⟩ := hxp'
        subst hpd
        by_cases h1 : D.length % 8 = 1 ∨ D.length % 8 = 3 ∨ D.length % 8 = 6
        · rw [if_pos h1, ← fin_spec32, hSw]
          have hc : (S.octa == 2 || S.octa == 4 || S.octa == 5 || S.octa == 7) = false := by
            rcases h1 with h | h | h <;> simp [hq, h]
          have hc' : (S.octa == 1 || S.octa == 3 || S.octa == 6) = true := by
            rcases h1 with h | h | h <;> simp [hq, h]
          simp only [slow32, beq_self_eq_true, Bool.and_self, if_true, hc, Bool.false_and, Bool.false_eq_true,
            if_false, hi, hc', hp0]
          rfl
        · rw [if_neg h1]
          by_cases h0 : D.length % 8 = 0
          · rw [if_pos h0]
            have hc : (S.octa == 2 || S.octa == 4 || S.octa == 5 || S.octa == 7) = false := by simp [hq, h0]
            have hc' : (S.octa == 1 || S.octa == 3 || S.octa == 6) = false := by simp [hq, h0]
            simp only [slow32, beq_self_eq_true, Bool.and_self, if_true, hc, Bool.false_and, Bool.false_eq_true,
              if_false, hi, hc']
            have he : (S.out.isEmpty = true) ↔ D = [] := by
              rw [List.isEmpty_iff, ← List.length_eq_zero_iff, ho, ← List.length_eq_zero_iff]
              omega
            by_cases hD0 : D = []
            · simp [he.mpr hD0, hD0, hq, h0]; rfl
            · have : S.out.isEmpty = false := by
                cases h : S.out.isEmpty
                · rfl
                · exact absurd (he.mp h) hD0
              simp [this, hD0]; rfl
          · rw [if_neg h0]
            have hq2 : S.octa = 2 ∨ S.octa = 4 ∨ S.octa = 5 ∨ S.octa = 7 := by omega
            have hall : ∀ y ∈ (61 :: r).takeWhile (isP32 true), y = 61 := by
              intro y hy
              have := tw_mem _ _ y hy
              simpa [isP32] using this
            have hTW : (61 :: r).takeWhile (isP32 true) = List.replicate ((61 :: r).takeWhile (isP32 true)).length 61 :=
              List.eq_replicate_iff.mpr ⟨rfl, hall⟩
            have hJ1 : 1 ≤ ((61 :: r).takeWhile (isP32 true)).length := by
              simp [List.takeWhile_cons, isP32]
            have hsplit := List.takeWhile_append_dropWhile (p := isP32 true) (l := 61 :: r)
            generalize hJ : ((61 :: r).takeWhile (isP32 true)).length = J at hTW hJ1
            rw [hTW] at hsplit
            rw [show slow32 t true ig (61 :: r) S = slow32 t true ig (List.replicate J 61 ++ (61 :: r).dropWhile (isP32 true))
              { S with pads := 0 } by rw [hsplit, hS0]]
            by_cases hov : D.length % 8 + J > 8
            · rw [if_pos hov]
              obtain ⟨u, hu⟩ : ∃ u, J = (8 - S.octa) + (u + 1) := ⟨J - (8 - S.octa) - 1, by omega⟩
              rw [hu, ← List.replicate_append_replicate, List.append_assoc,
                slow32_padsRun t ig S hq2 _ 0 _ (by omega),
                List.replicate_succ, List.cons_append, slow32_padOver t ig hi S hq2 _ _ (by omega)]
              rfl
            · rw [if_neg hov, slow32_padsRun t ig S hq2 J 0 _ (by omega)]
              have hrest2 : ∀ y ∈ (61 :: r).dropWhile (isP32 true), skip32 t true ig y = false :=
                fun y hy => hrest y (dw_mem _ _ _ hy)
              cases hr2 : (61 :: r).dropWhile (isP32 true) with
              | nil =>
                simp only [slow32, Except.bind]
                rw [← fin_spec32, hSw]
                simp
              | cons y ys =>
                dsimp only
                rw [hr2] at hrest2
                have hyp : isP32 true y = false := dw_head _ _ y ys hr2
                by_cases hyd : isD32 t y = true
                · rw [if_pos hyd]
                  have hy' : t y < 32 := by simpa [isD32] using hyd
                  have hyp' : (true && y == 61) = false := by simpa [isP32] using hyp
                  simp only [slow32, hyp', Bool.false_eq_true, if_false, if_neg (Nat.not_le.mpr hy'), hi,
                    Bool.not_false, hq]
                  rw [if_pos (by simp; omega)]
                  simp only [Nat.zero_add]
                  rfl
                · rw [if_neg hyd, slow32_junk t true ig y ys _ (hrest2 y (by simp)) (by simpa using hyd) hyp]
                  rfl

/-- `binascii_a2b_base32_impl` from the fast path on is `spec32`, for any table that puts `'='` at 32 or
above. -/
theorem core_spec32 (t : Nat → Nat) (p : Bool) (ig : Option (List Nat)) (h61 : 32 ≤ t 61) (k : Bool) (s : List Nat) :
    a2b32Core t p ig k s = spec32 t p ig k s := by
  rw [core32_slow t p ig h61, slow32_filter, spec32]
  apply slow_spec32 t p ig h61 k
  intro x hx
  simpa using (List.mem_filter.mp hx).2

/-- `binascii.a2b_base32` exactly, for every input and every option: `padded`, any 32-byte alphabet,
`ignorechars` and `canonical`. The result is `spec32`, which takes out the bytes `ignorechars` skips and
then reads the rest as data characters, pads and the next byte, with every message
(`Modules/binascii.c:1712-1849`). With `'='` in `ignorechars` the pad count is the number of pads since the
last whole group of eight data characters, so `a2b_base32(b'AAAA=AAA', ignorechars=b'=')` is 4 bytes. A
body that resets the pad count or refuses at an ignored byte inside a group or a pad run, swaps "Excess
data after padding" and "Discontinuous padding not allowed", or "Padding not allowed" and "Only base32
data is allowed", or resets the count after every data character, does not satisfy it. -/
def B32Exact : Prop :=
  ∀ (s : List Nat) (p : Bool) (alpha : AlphaArg) (g : List Nat) (k : Bool),
    (alphaChars32 alpha).length = 32 →
    a2bB32 (.bytes s) p alpha (.bytes g) k = spec32 (tbl32 alpha) p (if g.isEmpty then none else some g) k s

theorem b32Exact_proven : B32Exact := by
  intro s p alpha g k hA
  rw [a2bB32_eq alpha hA]
  exact core_spec32 _ _ _ (tbl32_61 alpha hA) k s

/-! ### Wrong bodies `B32Exact` rejects, each checked on 3.15.2 -/

/-- `a2b_base32(b'AA==n====', ignorechars=b'n') == b'\x00'` and
`a2b_base32(b'AnAAAAAA=', ignorechars=b'n') == b'\x00\x00\x00\x00'`: a body that resets the pad count
or refuses at an ignored byte inside a pad run or a group raises instead. -/
theorem b32_wit_ignored : a2bB32 (.bytes [65, 65, 61, 61, 110, 61, 61, 61, 61]) true .absent (.bytes [110]) false = .ok [0] ∧
    a2bB32 (.bytes [65, 110, 65, 65, 65, 65, 65, 65, 61]) true .absent (.bytes [110]) false = .ok [0, 0, 0, 0] := by
  decide +kernel

/-- `a2b_base32(b'AA======A')` raises "Excess data after padding" and `a2b_base32(b'AA=A')` raises
"Discontinuous padding not allowed". -/
theorem b32_wit_after : a2bB32 (.bytes [65, 65, 61, 61, 61, 61, 61, 61, 65]) true .absent (.bytes []) false =
      .error (err "Excess data after padding") ∧
    a2bB32 (.bytes [65, 65, 61, 65]) true .absent (.bytes []) false =
      .error (err "Discontinuous padding not allowed") := by
  decide +kernel

/-- `a2b_base32(b'AA=A', padded=False)` raises "Padding not allowed" and `a2b_base32(b'AA!A')` raises
"Only base32 data is allowed". -/
theorem b32_wit_junk : a2bB32 (.bytes [65, 65, 61, 65]) false .absent (.bytes []) false =
      .error (err "Padding not allowed") ∧
    a2bB32 (.bytes [65, 65, 33, 65]) true .absent (.bytes []) false =
      .error (err "Only base32 data is allowed") := by
  decide +kernel

/-- `a2b_base32(b'AAAA=AAA', ignorechars=b'=')` is four zero bytes and
`a2b_base32(b'AAAA====AAAAAAAA', ignorechars=b'=')` raises "Incorrect padding": the pad count runs from
the last whole group of eight, so a body that resets it after every data character (as `a2b_base64`
does) fails the first, and one that never resets it accepts the second. -/
theorem b32_wit_padCount : a2bB32 (.bytes [65, 65, 65, 65, 61, 65, 65, 65]) true .absent (.bytes [61]) false = .ok [0, 0, 0, 0] ∧
    a2bB32 (.bytes [65, 65, 65, 65, 61, 61, 61, 61, 65, 65, 65, 65, 65, 65, 65, 65]) true .absent (.bytes [61]) false =
      .error (err "Incorrect padding") := by
  decide +kernel

end PyLean.TextLibs.Binascii

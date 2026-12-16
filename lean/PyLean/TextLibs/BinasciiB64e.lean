import PyLean.TextLibs.BinasciiB64d

/-!
`binascii.a2b_base64` of 3.15.2, exactly, for every input and every option: the result, or the error
with its message, is a function of the input written without the loop.

First the bytes the loop passes over are taken out (`slow_filter`): bytes outside the alphabet that are
not the pad of a padded decode and that the mode ignores (all of them without `strict_mode`, the bytes of
`ignorechars` with it). On what is left:

* when `'='` is ignored too (no `strict_mode`, or `'='` in `ignorechars`), the first byte that is neither
  a data character nor a pad raises "Only base64 data is allowed" (or "Padding not allowed" for `'='` with
  `padded=False`); otherwise the data characters are decoded, with the count of pads after the last one;
* in strict mode with `'='` not ignored, the input is read as data characters, then pad characters, then
  the next byte, and each of the strict messages ("Leading padding not allowed", "Excess padding not
  allowed", "Excess data after padding", "Discontinuous padding not allowed", "Only base64 data is
  allowed", "Padding not allowed") is the one the shape determines.

The end checks are those of `Modules/binascii.c:900-933` on the data characters: "Invalid
base64-encoded string: number of data characters (n) ..." when `n % 4 = 1`, "Incorrect padding", and
"Non-zero padding bits".
-/

namespace PyLean.TextLibs.Binascii

open PyLean

set_option linter.unusedSimpArgs false

/-- A data character: one the table maps below 64 (for a 64-byte alphabet, an alphabet byte other than
`'='`, `tbl64_lt`). -/
def isD64 (c : B64) (x : Nat) : Bool := decide (c.tbl x < 64)

/-- A pad character of a padded decode. -/
def isP64 (c : B64) (x : Nat) : Bool := c.padded && x == 61

/-- The message of a byte the strict mode refuses, `Modules/binascii.c:851-853`. -/
def junkMsg64 (x : Nat) : String := if x = 61 then "Padding not allowed" else "Only base64 data is allowed"

/-- One data character into the state. -/
def stepD (t : Nat → Nat) (st : Dec) (x : Nat) : Dec := decStep { st with pads := 0 } (t x)

/-- The decoding of a run of data characters from the start. -/
def dataDec64 (t : Nat → Nat) (D : List Nat) : Dec := D.foldl (stepD t) {}

/-- The checks after the loop on the data characters `D` with `m` pads after the last of them. -/
def finSpec64 (c : B64) (k : Bool) (D : List Nat) (m : Nat) : Py (List Nat) :=
  if D.length % 4 = 1 then .error (err (invMsg64 D.length))
  else if c.padded = true ∧ D.length % 4 ≠ 0 ∧ D.length % 4 + m < 4 then .error (err "Incorrect padding")
  else if k = true ∧ (dataDec64 c.tbl D).left ≠ 0 then .error (err "Non-zero padding bits")
  else .ok (dataDec64 c.tbl D).out

/-- What `a2b_base64` returns on input `w` that holds no byte the loop passes over. -/
def specW64 (c : B64) (k : Bool) (w : List Nat) : Py (List Nat) :=
  if (!c.strict || ign c.ig 61) = true then
    match w.find? (fun x => !isD64 c x && !isP64 c x) with
    | some x => .error (err (junkMsg64 x))
    | none => finSpec64 c k (w.filter (isD64 c)) (tpads64 c.padded (isD64 c) 0 w)
  else
    let D := w.takeWhile (isD64 c)
    match w.dropWhile (isD64 c) with
    | [] => finSpec64 c k D 0
    | x :: r =>
      if isP64 c x = false then .error (err (junkMsg64 x))
      else if D.length % 4 = 1 then finSpec64 c k D 1
      else if D.length % 4 = 0 then
        .error (err (if D = [] then "Leading padding not allowed" else "Excess padding not allowed"))
      else
        let j := ((x :: r).takeWhile (isP64 c)).length
        if D.length % 4 + j > 4 then .error (err "Excess padding not allowed")
        else
          match (x :: r).dropWhile (isP64 c) with
          | [] => finSpec64 c k D j
          | y :: _ =>
            if isD64 c y = true then
              .error (err (if D.length % 4 + j = 4 then "Excess data after padding"
                           else "Discontinuous padding not allowed"))
            else .error (err (junkMsg64 y))

/-- `a2b_base64` as a function of its input: the skipped bytes out, then `specW64`. -/
def spec64 (c : B64) (k : Bool) (s : List Nat) : Py (List Nat) :=
  specW64 c k (s.filter (fun x => !skip64 c x))

/-! ### Lists -/

theorem tw_mem {α : Type} (p : α → Bool) : ∀ (l : List α) (x : α), x ∈ l.takeWhile p → p x = true := by
  intro l
  induction l with
  | nil => intro x h; simp at h
  | cons a l ih =>
    intro x h
    rw [List.takeWhile_cons] at h
    split at h
    · rcases List.mem_cons.mp h with h | h
      · subst h; assumption
      · exact ih x h
    · simp at h

theorem dw_head {α : Type} (p : α → Bool) : ∀ (l : List α) (x : α) (r : List α), l.dropWhile p = x :: r → p x = false := by
  intro l
  induction l with
  | nil => intro x r h; simp at h
  | cons a l ih =>
    intro x r h
    rw [List.dropWhile_cons] at h
    split at h
    · exact ih x r h
    · injection h with h1 _
      subst h1
      simpa using (by assumption : ¬ p a = true)

theorem dw_mem {α : Type} (p : α → Bool) (l : List α) (x : α) (h : x ∈ l.dropWhile p) : x ∈ l := by
  have e := List.takeWhile_append_dropWhile (p := p) (l := l)
  rw [← e]
  exact List.mem_append_right _ h

/-! ### The data characters -/

theorem decStep_pads (st : Dec) (v : Nat) : (decStep st v).pads = st.pads := by
  obtain ⟨q, p, l, o⟩ := st
  simp only [decStep]
  split <;> rfl

theorem stepD_pads (t : Nat → Nat) (st : Dec) (x : Nat) : (stepD t st x).pads = 0 := by
  simp only [stepD, decStep_pads]

theorem fold_pads (t : Nat → Nat) : ∀ (D : List Nat) (st : Dec), st.pads = 0 → (D.foldl (stepD t) st).pads = 0 := by
  intro D
  induction D with
  | nil => intro st h; exact h
  | cons x xs ih => intro st _; exact ih _ (stepD_pads t st x)

theorem fold_props (t : Nat → Nat) : ∀ (D : List Nat) (st : Dec), st.quad < 4 →
    (D.foldl (stepD t) st).quad = (st.quad + D.length) % 4 ∧
      (D.foldl (stepD t) st).out.length + bytes64 st.quad = st.out.length + bytes64 (st.quad + D.length) := by
  intro D
  induction D with
  | nil => intro st hq; simp; omega
  | cons x xs ih =>
    intro st hq
    obtain ⟨h1, _, h3⟩ := decStep_quad st (t x) hq
    obtain ⟨q', o'⟩ := ih (stepD t st x) (by simp only [stepD]; rw [h1]; omega)
    simp only [stepD] at q' o'
    refine ⟨?_, ?_⟩
    · rw [List.foldl_cons]; simp only [stepD]; rw [q', h1]; simp; omega
    · rw [List.foldl_cons]; simp only [stepD]
      rw [h1] at o'
      simp only [List.length_cons]
      simp only [bytes64] at o' h3 ⊢
      omega

theorem dataDec64_props (t : Nat → Nat) (D : List Nat) :
    (dataDec64 t D).quad = D.length % 4 ∧ (dataDec64 t D).out.length = bytes64 D.length ∧
      (dataDec64 t D).pads = 0 := by
  obtain ⟨h1, h2⟩ := fold_props t D {} (by decide)
  unfold dataDec64
  refine ⟨by simpa using h1, ?_, fold_pads t D {} rfl⟩
  have : bytes64 ({} : Dec).quad = 0 := rfl
  simpa [this] using h2

theorem fold_with (t : Nat → Nat) (D : List Nat) (st : Dec) (a P : Nat) :
    { D.foldl (stepD t) { st with pads := a } with pads := P } = { D.foldl (stepD t) st with pads := P } := by
  cases D with
  | nil => cases st; rfl
  | cons y ys =>
    simp only [List.foldl_cons]
    have : stepD t { st with pads := a } y = stepD t st y := by cases st; rfl
    rw [this]

/-- The checks after the loop, on the state the data characters leave and `m` pads. -/
theorem fin_spec64 (c : B64) (k : Bool) (D : List Nat) (m : Nat) :
    fin64 c k { dataDec64 c.tbl D with pads := m } = finSpec64 c k D m := by
  obtain ⟨hq, ho, _⟩ := dataDec64_props c.tbl D
  rw [fin64_eval]
  simp only [finSpec64, hq]
  by_cases h1 : D.length % 4 = 1
  · rw [if_pos h1, if_pos h1]
    have : (dataDec64 c.tbl D).out.length / 3 * 4 + 1 = D.length := by rw [ho]; simp only [bytes64]; omega
    rw [this]
  · rw [if_neg h1, if_neg h1]

/-! ### The loop when `'='` is ignored -/

theorem slow_padIgn (c : B64) (h61 : 64 ≤ c.tbl 61) (hA : (!c.strict || ign c.ig 61) = true) :
    ∀ (w rest : List Nat) (st : Dec), (∀ x ∈ w, isD64 c x = true ∨ isP64 c x = true) →
      slow64 c (w ++ rest) st =
        slow64 c rest { (w.filter (isD64 c)).foldl (stepD c.tbl) st with pads := tpads64 c.padded (isD64 c) st.pads w } := by
  have hns : ¬ (c.strict = true ∧ (!ign c.ig 61) = true) := by
    cases hs : c.strict <;> cases hi : ign c.ig 61 <;> simp_all
  intro w
  induction w with
  | nil =>
    intro rest st _
    have : ({ st with pads := st.pads } : Dec) = st := by cases st; rfl
    simp [tpads64, this]
  | cons x xs ih =>
    intro rest st hw
    rcases hw x (by simp) with hd | hp
    · have hd' : c.tbl x < 64 := by simpa [isD64] using hd
      have hx : (x == 61) = false := by apply beq_false_of_ne; intro e; subst e; omega
      have e := ih rest (stepD c.tbl st x) (fun y hy => hw y (by simp [hy]))
      rw [stepD_pads] at e
      rw [List.filter_cons_of_pos hd, List.foldl_cons]
      have ht : tpads64 c.padded (isD64 c) st.pads (x :: xs) = tpads64 c.padded (isD64 c) 0 xs := by
        simp [tpads64, hd]
      rw [ht, ← e, List.cons_append]
      simp only [slow64, hx, Bool.and_false, Bool.false_eq_true, if_false, if_neg (Nat.not_le.mpr hd')]
      rw [if_neg (fun h => hns ⟨h.2.1, h.2.2⟩)]
      rfl
    · have hp' : c.padded = true ∧ x = 61 := by simpa [isP64] using hp
      obtain ⟨hpd, rfl⟩ := hp'
      have hnd : isD64 c 61 = false := by simp [isD64]; omega
      have e := ih rest { st with pads := st.pads + 1 } (fun y hy => hw y (by simp [hy]))
      rw [fold_with] at e
      rw [List.filter_cons_of_neg (by simp [hnd])]
      have ht : tpads64 c.padded (isD64 c) st.pads (61 :: xs) = tpads64 c.padded (isD64 c) (st.pads + 1) xs := by
        simp [tpads64, hnd, hpd]
      rw [ht, List.cons_append]
      simp only [slow64, hpd, beq_self_eq_true, Bool.and_self, if_true]
      split
      · simpa [hpd] using e
      · simpa [hA, hpd] using e

/-! ### The loop in strict mode with `'='` not ignored -/

theorem slow_dataPre (c : B64) (h61 : 64 ≤ c.tbl 61) :
    ∀ (D rest : List Nat) (st : Dec), (∀ x ∈ D, isD64 c x = true) → st.pads = 0 →
      slow64 c (D ++ rest) st = slow64 c rest (D.foldl (stepD c.tbl) st) := by
  intro D
  induction D with
  | nil => intro rest st _ _; rfl
  | cons x xs ih =>
    intro rest st hD hp
    have hx : c.tbl x < 64 := by simpa [isD64] using hD x (by simp)
    rw [List.cons_append, slow_data c x _ st hx h61 hp, List.foldl_cons]
    have : decStep st (c.tbl x) = stepD c.tbl st x := by
      simp only [stepD]; cases st; simp_all
    rw [this]
    exact ih rest _ (fun y hy => hD y (by simp [hy])) (stepD_pads _ _ _)

theorem slow_padsRun (c : B64) (hp : c.padded = true)
    (st : Dec) (hq : 2 ≤ st.quad) :
    ∀ (m j : Nat) (rest : List Nat), st.quad + j + m ≤ 4 →
      slow64 c (List.replicate m 61 ++ rest) { st with pads := j } = slow64 c rest { st with pads := j + m } := by
  intro m
  induction m with
  | zero => intro j rest _; rfl
  | succ m ih =>
    intro j rest hj
    rw [List.replicate_succ, List.cons_append]
    simp only [slow64, hp, beq_self_eq_true, Bool.and_self, if_true]
    rw [if_pos ⟨hq, by omega⟩]
    have := ih (j + 1) rest (by omega)
    rw [show j + 1 + m = j + (m + 1) by omega] at this
    exact this

theorem slow_padOver (c : B64) (hs : c.strict = true) (hp : c.padded = true) (hi : ign c.ig 61 = false)
    (st : Dec) (hq : 2 ≤ st.quad) (j : Nat) (rest : List Nat) (hj : st.quad + j = 4) :
    slow64 c (61 :: rest) { st with pads := j } = .error (err "Excess padding not allowed") := by
  simp only [slow64, hp, beq_self_eq_true, Bool.and_self, if_true, hs, hi, Bool.not_true, Bool.or_false,
    Bool.false_eq_true, if_false]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-- A byte that is not skipped, not data and not a pad: the strict refusal. -/
theorem slow_junk (c : B64) (x : Nat) (xs : List Nat) (st : Dec) (hk : skip64 c x = false)
    (hd : isD64 c x = false) (hp : isP64 c x = false) :
    slow64 c (x :: xs) st = .error (err (junkMsg64 x)) := by
  have hd' : 64 ≤ c.tbl x := by simpa [isD64] using hd
  have hp' : (c.padded && x == 61) = false := by simpa [isP64] using hp
  have hsi : (c.strict && !ign c.ig x) = true := by
    simp only [skip64, hp', decide_eq_true hd', Bool.not_false, Bool.true_and] at hk
    cases hs : c.strict <;> cases hi : ign c.ig x <;> simp_all
  simp only [slow64, hp', Bool.false_eq_true, if_false, if_pos hd', hsi, if_true, junkMsg64]

/-! ### The whole decoder -/

theorem slow_spec64 (c : B64) (h61 : 64 ≤ c.tbl 61) (k : Bool) (w : List Nat) (hw : ∀ x ∈ w, skip64 c x = false) :
    (slow64 c w {}).bind (fin64 c k) = specW64 c k w := by
  unfold specW64
  by_cases hA : (!c.strict || ign c.ig 61) = true
  · rw [if_pos hA]
    cases hf : w.find? (fun x => !isD64 c x && !isP64 c x) with
    | some x =>
      obtain ⟨hx, pre, post, hw', hpre⟩ := List.find?_eq_some_iff_append.mp hf
      have hx' : isD64 c x = false ∧ isP64 c x = false := by simpa using hx
      have hpre' : ∀ y ∈ pre, isD64 c y = true ∨ isP64 c y = true := by
        intro y hy
        have := hpre y hy
        cases h1 : isD64 c y <;> cases h2 : isP64 c y <;> simp_all
      rw [hw', slow_padIgn c h61 hA pre (x :: post) {} hpre',
        slow_junk c x post _ (hw x (by rw [hw']; simp)) hx'.1 hx'.2]
      rfl
    | none =>
      have hall : ∀ y ∈ w, isD64 c y = true ∨ isP64 c y = true := by
        intro y hy
        have := List.find?_eq_none.mp hf y hy
        cases h1 : isD64 c y <;> cases h2 : isP64 c y <;> simp_all
      have := slow_padIgn c h61 hA w [] {} hall
      rw [List.append_nil] at this
      rw [this]
      exact fin_spec64 c k _ _
  · rw [if_neg hA]
    have hs : c.strict = true := by cases h : c.strict <;> simp_all
    have hi : ign c.ig 61 = false := by cases h : ign c.ig 61 <;> simp_all
    have hD : ∀ x ∈ w.takeWhile (isD64 c), isD64 c x = true := tw_mem _ w
    have e0 := slow_dataPre c h61 (w.takeWhile (isD64 c)) (w.dropWhile (isD64 c)) {} hD rfl
    rw [List.takeWhile_append_dropWhile] at e0
    simp only
    generalize hDd : w.takeWhile (isD64 c) = D at e0 hD
    have hS := dataDec64_props c.tbl D
    have hSe : D.foldl (stepD c.tbl) {} = dataDec64 c.tbl D := rfl
    rw [hSe] at e0
    generalize hS' : dataDec64 c.tbl D = S at e0 hS
    obtain ⟨hq, ho, hp0⟩ := hS
    have hSw : ∀ m, ({ dataDec64 c.tbl D with pads := m } : Dec) = { S with pads := m } := by rw [hS']; intro; rfl
    have hS0 : ({ S with pads := 0 } : Dec) = S := by cases S; simp_all
    have hrest : ∀ y ∈ w.dropWhile (isD64 c), skip64 c y = false := fun y hy => hw y (dw_mem _ _ _ hy)
    rw [e0]
    cases hr : w.dropWhile (isD64 c) with
    | nil =>
      simp only [slow64, Except.bind]
      rw [← fin_spec64, hSw, hS0]
    | cons x r =>
      dsimp only
      rw [hr] at hrest
      have hxd : isD64 c x = false := dw_head _ w x r hr
      by_cases hxp : isP64 c x = false
      · rw [if_pos hxp, slow_junk c x r S (hrest x (by simp)) hxd hxp]
        rfl
      · rw [if_neg hxp]
        have hxp' : c.padded = true ∧ x = 61 := by simpa [isP64] using hxp
        obtain ⟨hpd, rfl⟩ := hxp'
        by_cases h1 : D.length % 4 = 1
        · rw [if_pos h1, ← fin_spec64, hSw]
          simp only [slow64, hpd, beq_self_eq_true, Bool.and_self, if_true, hs, hi, Bool.not_true, Bool.or_false,
            Bool.false_eq_true, if_false, hq, h1, hp0]
          rw [if_neg (by omega)]
          rfl
        · rw [if_neg h1]
          by_cases h0 : D.length % 4 = 0
          · rw [if_pos h0]
            simp only [slow64, hpd, beq_self_eq_true, Bool.and_self, if_true, hs, hi, Bool.not_true, Bool.or_false,
              Bool.false_eq_true, if_false, hq, h0, hp0]
            rw [if_neg (by omega), if_neg (by omega)]
            have he : (S.out.isEmpty = true) ↔ D = [] := by
              rw [List.isEmpty_iff, ← List.length_eq_zero_iff, ho, ← List.length_eq_zero_iff]
              simp only [bytes64]; omega
            by_cases hD0 : D = []
            · simp [he.mpr hD0, hD0]; rfl
            · have : S.out.isEmpty = false := by
                cases h : S.out.isEmpty
                · rfl
                · exact absurd (he.mp h) hD0
              simp [this, hD0]; rfl
          · rw [if_neg h0]
            have hq2 : 2 ≤ S.quad := by omega
            have hall : ∀ y ∈ (61 :: r).takeWhile (isP64 c), y = 61 := by
              intro y hy
              have := tw_mem _ _ y hy
              exact (by simpa [isP64] using this : c.padded = true ∧ y = 61).2
            have hTW : (61 :: r).takeWhile (isP64 c) = List.replicate ((61 :: r).takeWhile (isP64 c)).length 61 :=
              List.eq_replicate_iff.mpr ⟨rfl, hall⟩
            have hJ1 : 1 ≤ ((61 :: r).takeWhile (isP64 c)).length := by
              simp [List.takeWhile_cons, isP64, hpd]
            have hsplit := List.takeWhile_append_dropWhile (p := isP64 c) (l := 61 :: r)
            generalize hJ : ((61 :: r).takeWhile (isP64 c)).length = J at hTW hJ1
            rw [hTW] at hsplit
            rw [show slow64 c (61 :: r) S = slow64 c (List.replicate J 61 ++ (61 :: r).dropWhile (isP64 c))
              { S with pads := 0 } by rw [hsplit, hS0]]
            by_cases hov : D.length % 4 + J > 4
            · rw [if_pos hov]
              obtain ⟨u, hu⟩ : ∃ u, J = (4 - S.quad) + (u + 1) := ⟨J - (4 - S.quad) - 1, by omega⟩
              rw [hu, ← List.replicate_append_replicate, List.append_assoc,
                slow_padsRun c hpd S hq2 _ 0 _ (by omega),
                List.replicate_succ, List.cons_append, slow_padOver c hs hpd hi S hq2 _ _ (by omega)]
              rfl
            · rw [if_neg hov, slow_padsRun c hpd S hq2 J 0 _ (by omega)]
              have hrest2 : ∀ y ∈ (61 :: r).dropWhile (isP64 c), skip64 c y = false :=
                fun y hy => hrest y (dw_mem _ _ _ hy)
              cases hr2 : (61 :: r).dropWhile (isP64 c) with
              | nil =>
                simp only [slow64, Except.bind]
                rw [← fin_spec64, hSw]
                simp
              | cons y ys =>
                dsimp only
                rw [hr2] at hrest2
                have hyp : isP64 c y = false := dw_head _ _ y ys hr2
                by_cases hyd : isD64 c y = true
                · rw [if_pos hyd]
                  have hy' : c.tbl y < 64 := by simpa [isD64] using hyd
                  have hyp' : (c.padded && y == 61) = false := by simpa [isP64] using hyp
                  simp only [slow64, hyp', Bool.false_eq_true, if_false, if_neg (Nat.not_le.mpr hy'), hs, hi,
                    Bool.not_false, hq]
                  rw [if_pos (by simp; omega)]
                  simp only [Nat.zero_add]
                  rfl
                · rw [if_neg hyd, slow_junk c y ys _ (hrest2 y (by simp)) (by simpa using hyd) hyp]
                  rfl

/-- `binascii_a2b_base64_impl` from the fast path on is `spec64`, for any table that puts `'='` at 64 or
above (every table `get_reverse_table` builds). -/
theorem core_spec64 (c : B64) (h61 : 64 ≤ c.tbl 61) (k : Bool) (s : List Nat) : a2b64Core c k s = spec64 c k s := by
  rw [core_slow c h61, slow_filter, spec64]
  apply slow_spec64 c h61 k
  intro x hx
  simpa using (List.mem_filter.mp hx).2

/-- `binascii.a2b_base64` exactly, for every input and every option: `strict_mode` (given, or its default
from `ignorechars`), `padded`, any 64-byte alphabet, `ignorechars` and `canonical`. The result is
`spec64`, which takes out the bytes the mode skips and then reads the rest as data characters, pads and
the next byte, with every message (`Modules/binascii.c:817-933`). A body that resets the pad count or
refuses at an ignored byte inside a group or a pad run, swaps "Excess data after padding" and
"Discontinuous padding not allowed", or "Padding not allowed" and "Only base64 data is allowed", does not
satisfy it. -/
def B64Exact : Prop :=
  ∀ (s : List Nat) (strict : Option Bool) (p : Bool) (alpha : AlphaArg) (g : Option (List Nat)) (k : Bool),
    (alphaChars alpha).length = 64 →
    a2bB64 (.bytes s) strict p alpha (g.map .bytes) k =
      spec64 ⟨strict.getD g.isSome, p, revT (alphaChars alpha) (some 61), igEff strict g⟩ k s

theorem b64Exact_proven : B64Exact := by
  intro s strict p alpha g k hA
  rw [a2bB64_eq' alpha hA]
  exact core_spec64 _ (tbl64_61 _ hA) k s

/-! ### Wrong bodies `B64Exact` rejects, each checked on 3.15.2 -/

/-- `a2b_base64(b'AA=\n=', ignorechars=b'\n') == b'\x00'`: a body that resets the pad count at an
ignored byte inside the pad run raises instead. -/
theorem b64_wit_padRun : a2bB64 (.bytes [65, 65, 61, 10, 61]) none true .absent (some (.bytes [10])) false = .ok [0] := by
  decide +kernel

/-- `a2b_base64(b'A\nA==', ignorechars=b'\n') == b'\x00'`: a body that refuses an ignored byte inside a
group raises instead. -/
theorem b64_wit_group : a2bB64 (.bytes [65, 10, 65, 61, 61]) none true .absent (some (.bytes [10])) false = .ok [0] := by
  decide +kernel

/-- `a2b_base64(b'AA==A', strict_mode=True)` raises "Excess data after padding" and `b'AA=A'` raises
"Discontinuous padding not allowed": a body that swaps the two fails one. -/
theorem b64_wit_after : a2bB64 (.bytes [65, 65, 61, 61, 65]) (some true) true .absent none false =
      .error (err "Excess data after padding") ∧
    a2bB64 (.bytes [65, 65, 61, 65]) (some true) true .absent none false =
      .error (err "Discontinuous padding not allowed") := by
  decide +kernel

/-- `a2b_base64(b'AA=A', strict_mode=True, padded=False)` raises "Padding not allowed" and
`a2b_base64(b'AA!A', strict_mode=True)` raises "Only base64 data is allowed". -/
theorem b64_wit_junk : a2bB64 (.bytes [65, 65, 61, 65]) (some true) false .absent none false =
      .error (err "Padding not allowed") ∧
    a2bB64 (.bytes [65, 65, 33, 65]) (some true) true .absent none false =
      .error (err "Only base64 data is allowed") := by
  decide +kernel

end PyLean.TextLibs.Binascii

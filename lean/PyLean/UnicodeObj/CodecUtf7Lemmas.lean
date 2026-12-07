import PyLean.UnicodeObj.CodecUtf7Spec

/-!
Lemmas linking the UTF-7 decoder's state machine (`utf7LoopX`, CodecCallback.lean, over `u7Step`,
CodecUtf7.lean) to the RFC 2152 reading of CodecUtf7Spec.lean.
-/

namespace PyLean.UnicodeObj

open PyLean

/-! ## The alphabet -/

theorem isB64_lt {c : Nat} (h : isB64 c = true) : c < 128 := by
  have hm : c ∈ b64Alphabet := by simpa [isB64] using h
  have : ∀ c ∈ b64Alphabet, c < 128 := by decide
  exact this c hm

set_option maxRecDepth 100000 in
theorem isBase64_eq (c : Nat) : isBase64 c = isB64 c := by
  by_cases h : c < 128
  · have : ∀ c < 128, isBase64 c = isB64 c := by decide
    exact this c h
  · have h1 : isBase64 c = false := by
      simp only [isBase64]; simp; omega
    cases h2 : isB64 c
    · exact h1
    · exact absurd (isB64_lt h2) h

set_option maxRecDepth 100000 in
theorem fromBase64_eq {c : Nat} (h : isB64 c = true) : fromBase64 c = b64Val c := by
  have : ∀ c < 128, isB64 c = true → fromBase64 c = b64Val c := by decide
  exact this c (isB64_lt h) h

set_option maxRecDepth 100000 in
theorem b64Val_lt {c : Nat} (h : isB64 c = true) : b64Val c < 64 := by
  have : ∀ c < 128, isB64 c = true → b64Val c < 64 := by decide
  exact this c (isB64_lt h) h

/-! ## UTF-16 pairing, one unit at a time -/

/-- `pairUp` extended by one unit. -/
def stepPair (p : Str × Option Nat) (u : Nat) : Str × Option Nat :=
  match p.2 with
  | some h =>
    if specLow u then (p.1 ++ [specJoin h u], none)
    else if specHigh u then (p.1 ++ [h], some u) else (p.1 ++ [h, u], none)
  | none => if specHigh u then (p.1, some u) else (p.1 ++ [u], none)

theorem stepPair_cons (x : Nat) (cs : Str) (p : Option Nat) (u : Nat) :
    stepPair (x :: cs, p) u = (x :: (stepPair (cs, p) u).1, (stepPair (cs, p) u).2) := by
  unfold stepPair
  by_cases h1 : specLow u = true <;> by_cases h2 : specHigh u = true <;> cases p <;> simp [h1, h2]

theorem pairUp_snoc : ∀ (n : Nat) (us : List Nat) (u : Nat), us.length ≤ n →
    pairUp (us ++ [u]) = stepPair (pairUp us) u := by
  intro n
  induction n with
  | zero =>
    intro us u h
    cases us with
    | nil => by_cases h1 : specHigh u = true <;> simp [h1, pairUp, stepPair]
    | cons => simp at h
  | succ n ih =>
    intro us u h
    match us with
    | [] => by_cases h1 : specHigh u = true <;> simp [h1, pairUp, stepPair]
    | [a] =>
      simp only [List.cons_append, List.nil_append, pairUp, stepPair]
      by_cases ha : specHigh a = true <;> by_cases hu : specLow u = true <;>
        by_cases hh : specHigh u = true <;> simp [ha, hu, hh]
    | a :: b :: t =>
      simp only [List.cons_append, pairUp]
      by_cases hab : (specHigh a && specLow b) = true
      · simp only [hab, if_true]
        rw [ih t u (by simp at h; omega)]
        exact (stepPair_cons _ _ _ _).symm
      · simp only [hab, Bool.false_eq_true, if_false]
        have := ih (b :: t) u (by simp at h ⊢; omega)
        simp only [List.cons_append] at this
        rw [this]
        exact (stepPair_cons _ _ _ _).symm

theorem pairUp_pend : ∀ (n : Nat) (us : List Nat) (h : Nat), us.length ≤ n →
    (pairUp us).2 = some h → specHigh h = true := by
  intro n
  induction n with
  | zero => intro us h hl; cases us with
    | nil => simp [pairUp]
    | cons => simp at hl
  | succ n ih =>
    intro us h hl hp
    match us with
    | [] => simp [pairUp] at hp
    | [a] =>
      simp only [pairUp] at hp
      by_cases ha : specHigh a = true
      · simp [ha] at hp; subst hp; exact ha
      · simp [ha] at hp
    | a :: b :: t =>
      simp only [pairUp] at hp
      by_cases hab : (specHigh a && specLow b) = true
      · simp only [hab, if_true] at hp; exact ih t h (by simp at hl; omega) hp
      · simp only [hab, Bool.false_eq_true, if_false] at hp; exact ih (b :: t) h (by simp at hl ⊢; omega) hp

theorem pend_ne_zero {us : List Nat} {h : Nat} (hp : (pairUp us).2 = some h) : h ≠ 0 := by
  have := pairUp_pend us.length us h (Nat.le_refl _) hp
  simp [specHigh] at this; omega

/-! ## The bits of a run, one character at a time -/

theorem runValue_snoc (pre : List Nat) (x : Nat) :
    runValue (pre ++ [x]) = runValue pre * 64 + b64Val x := by
  simp [runValue, List.foldl_append]

theorem pow_pos2 (k : Nat) : 0 < 2 ^ k := Nat.two_pow_pos k

/-- Six more bits on the right of the bits kept. -/
theorem keep_snoc (V d L : Nat) (hd : d < 64) : V % 2 ^ L * 64 + d = (V * 64 + d) % 2 ^ (L + 6) := by
  have h := Nat.div_add_mod V (2 ^ L)
  have hr := Nat.mod_lt V (pow_pos2 L)
  have e : V * 64 + d = (V % 2 ^ L * 64 + d) + 2 ^ (L + 6) * (V / 2 ^ L) := by
    rw [Nat.pow_add, show (2:Nat) ^ 6 = 64 from rfl]
    generalize V / 2 ^ L = q at h ⊢
    generalize V % 2 ^ L = r at h ⊢
    subst h
    rw [Nat.add_mul, Nat.mul_right_comm (2 ^ L) q 64]
    omega
  rw [e, Nat.add_mul_mod_self_left]
  symm
  apply Nat.mod_eq_of_lt
  rw [Nat.pow_add, show (2:Nat) ^ 6 = 64 from rfl]
  have : V % 2 ^ L + 1 ≤ 2 ^ L := hr
  have : (V % 2 ^ L + 1) * 64 ≤ 2 ^ L * 64 := Nat.mul_le_mul_right 64 this
  rw [Nat.add_mul, Nat.one_mul] at this
  omega

theorem div_shift6 (V d e : Nat) (hd : d < 64) : (V * 64 + d) / 2 ^ (e + 6) = V / 2 ^ e := by
  rw [Nat.pow_add, Nat.mul_comm (2 ^ e), ← Nat.div_div_eq_div_mul]
  congr 1
  omega

theorem runUnits_snoc (pre : List Nat) (x : Nat) (hx : isB64 x = true) :
    runUnits (pre ++ [x]) = runUnits pre ++
      (if 16 ≤ runLeft pre + 6 then
        [(runValue pre * 64 + b64Val x) / 2 ^ (runLeft pre + 6 - 16) % 65536] else []) := by
  have hd := b64Val_lt hx
  unfold runUnits runLeft
  rw [runValue_snoc]
  simp only [List.length_append, List.length_cons, List.length_nil]
  have hn : 6 * (pre.length + 0 + 1) / 16 =
      6 * pre.length / 16 + (if 16 ≤ 6 * pre.length % 16 + 6 then 1 else 0) := by
    split <;> omega
  rw [hn]
  have hmap : ∀ k ∈ List.range (6 * pre.length / 16),
      (runValue pre * 64 + b64Val x) / 2 ^ (6 * (pre.length + 0 + 1) - 16 * (k + 1)) % 65536 =
      runValue pre / 2 ^ (6 * pre.length - 16 * (k + 1)) % 65536 := by
    intro k hk
    rw [List.mem_range] at hk
    have : 6 * (pre.length + 0 + 1) - 16 * (k + 1) = (6 * pre.length - 16 * (k + 1)) + 6 := by omega
    rw [this, div_shift6 _ _ _ hd]
  split
  · rw [List.range_add, List.map_append, List.map_congr_left hmap]
    simp only [List.range_one, List.map_cons, List.map_nil, Nat.add_zero, List.cons.injEq, and_true]
    congr 1
    rename_i hh
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    rw [show 6 * (pre.length + 1) - 16 * (6 * pre.length / 16 + 1) = 6 * pre.length % 16 + 6 - 16 by omega]
  · simp only [Nat.add_zero, List.append_nil]
    exact List.map_congr_left hmap

/-! ## The decoder's state inside a shift -/

/-- The state after `+` at `p` (the output then `o` long) and the run `pre`: the bits not yet
in a unit, their number, and the pending high surrogate. -/
def stOf (p o : Nat) (pre : List Nat) : U7 :=
  { inShift := true, base64bits := runLeft pre, base64buffer := runValue pre % 2 ^ runLeft pre,
    surrogate := (pairUp (runUnits pre)).2.getD 0, startinpos := p, shiftOutStart := o }

theorem join_eq {h u : Nat} (hh : specHigh h = true) (hu : specLow u = true) :
    joinSurrogates h u = specJoin h u := by
  simp [specHigh, specLow] at hh hu
  unfold joinSurrogates specJoin
  omega

theorem base64_step (p o : Nat) (pre : List Nat) (x : Nat) (hx : isB64 x = true) :
    ∃ W, u7Base64 (stOf p o pre) x = .go W 1 (stOf p o (pre ++ [x])) ∧
      (pairUp (runUnits (pre ++ [x]))).1 = (pairUp (runUnits pre)).1 ++ W := by
  have hd := b64Val_lt hx
  have hL : runLeft (pre ++ [x]) = if runLeft pre + 6 < 16 then runLeft pre + 6 else runLeft pre - 10 := by
    unfold runLeft; simp; split <;> omega
  have hLlt : runLeft pre < 16 := by unfold runLeft; omega
  have hL2 : runLeft pre % 2 = 0 := by unfold runLeft; omega
  unfold u7Base64
  simp only [stOf, fromBase64_eq hx]
  rw [runUnits_snoc pre x hx]
  by_cases hs : runLeft pre + 6 < 16
  · have hs' : ¬ 16 ≤ runLeft pre + 6 := by omega
    simp only [hs, if_true, hs', if_false, List.append_nil]
    refine ⟨[], ?_, by simp⟩
    rw [hL, if_pos hs, runValue_snoc, keep_snoc _ _ _ hd]
  · have hs' : 16 ≤ runLeft pre + 6 := by omega
    simp only [hs, if_false, hs', if_true]
    have hrl : runLeft pre + 6 - 16 = runLeft (pre ++ [x]) := by rw [hL, if_neg hs]; omega
    have e1 : (runValue pre % 2 ^ runLeft pre * 64 + b64Val x) >>> (runLeft pre + 6 - 16) =
        (runValue pre * 64 + b64Val x) / 2 ^ (runLeft pre + 6 - 16) % 65536 := by
      rw [Nat.shiftRight_eq_div_pow, keep_snoc _ _ _ hd]
      generalize hK : runLeft pre + 6 - 16 = K
      rw [show runLeft pre + 6 = K + 16 by omega, Nat.pow_add, Nat.mod_mul_right_div_self]
    have e2 : (runValue pre % 2 ^ runLeft pre * 64 + b64Val x) % 2 ^ (runLeft pre + 6 - 16) =
        runValue (pre ++ [x]) % 2 ^ runLeft (pre ++ [x]) := by
      rw [← hrl, runValue_snoc, keep_snoc _ _ _ hd]
      exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))
    rw [e1, e2, hrl, pairUp_snoc _ _ _ (Nat.le_refl _)]
    have hu := Nat.mod_lt ((runValue pre * 64 + b64Val x) / 2 ^ runLeft (pre ++ [x])) (show 0 < 65536 by decide)
    revert hu
    generalize (runValue pre * 64 + b64Val x) / 2 ^ runLeft (pre ++ [x]) % 65536 = u
    intro hu
    obtain ⟨cs, pend, hP⟩ : ∃ cs pend, pairUp (runUnits pre) = (cs, pend) := ⟨_, _, rfl⟩
    have hp : (pairUp (runUnits pre)).2 = pend := by rw [hP]
    simp only [hP]
    cases pend with
    | none =>
      cases hh : specHigh u
      · refine ⟨[u], ?_, ?_⟩
        · have : isHighSurrogate u = false := hh
          simp [this, stepPair, hp, hh]
        · simp [stepPair, hp, hh]
      · refine ⟨[], ?_, ?_⟩
        · have : isHighSurrogate u = true := hh
          simp [this, stepPair, hp, hh]
        · simp [stepPair, hp, hh]
    | some h =>
      have hh0 : h ≠ 0 := pend_ne_zero hp
      have hhh : specHigh h = true := pairUp_pend _ (runUnits pre) h (Nat.le_refl _) hp
      have hne : (h != 0) = true := by simp [hh0]
      cases hl : specLow u
      · have hl' : isLowSurrogate u = false := hl
        cases hh : specHigh u
        · refine ⟨[h, u], ?_, ?_⟩
          · have : isHighSurrogate u = false := hh
            simp [hne, hl', this, stepPair, hp, hl, hh]
          · simp [stepPair, hp, hl, hh]
        · refine ⟨[h], ?_, ?_⟩
          · have : isHighSurrogate u = true := hh
            simp [hne, hl', this, stepPair, hp, hl, hh]
          · simp [stepPair, hp, hl, hh]
      · refine ⟨[specJoin h u], ?_, ?_⟩
        · have hl' : isLowSurrogate u = true := hl
          simp [hne, hl', stepPair, hp, hl, join_eq hhh hl]
        · simp [stepPair, hp, hl]

end PyLean.UnicodeObj

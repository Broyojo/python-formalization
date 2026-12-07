import PyLean.UnicodeObj.CodecUtf7Thm
import PyLean.UnicodeObj.CodecWideEnc

/-!
`_PyUnicode_EncodeUTF7` (Objects/unicodeobject.c:4823-4910, CPython 3.15.2) against RFC 2152
(`u7EncSpec`, CodecUtf7Spec.lean). The loop is `utf7Encode` (CodecUtf7.lean); `utf7EncodeC` adds
the empty-string return, the `PY_SSIZE_T_MAX / 8` check and the `PyBytesWriter` of `len * 8`
bytes. The `errors` argument is never read by the function (it encodes surrogates like any other
code point), so it is not a parameter of the model.
-/

namespace PyLean.UnicodeObj

open PyLean

/-- `_PyUnicode_EncodeUTF7`, unicodeobject.c:4823-4910: `b''` for the empty string (:4826-4829),
`MemoryError` when `len > PY_SSIZE_T_MAX / 8` (:4834-4836), otherwise the loop's bytes, which
`PyBytesWriter_FinishWithPointer` (:4904) refuses if they pass the `len * 8` it allocated. -/
def utf7EncodeC (s : Str) : Py Bytes :=
  if s.length = 0 then .ok []
  else if (s.length : Int) > ssizeMax / 8 then .error wideMemoryError
  else
    let out := utf7Encode s
    if out.length ≤ 8 * s.length then .ok out else .error (.valueError "size larger than allocated size")

/-! ## Alphabet and sets -/

theorem specDirect_lt {c : Nat} (h : specDirect c = true) : c < 128 := by
  have : ∀ c, 128 ≤ c → specDirect c = false := by
    intro c hc
    simp only [specDirect, setD, setO, rule3, List.contains_eq_mem, List.mem_cons,
      List.not_mem_nil, decide_eq_true_eq]
    simp; omega
  cases hc : decide (c < 128)
  · have := this c (by simpa using hc); rw [this] at h; cases h
  · simpa using hc

theorem encodeDirect_eq (c : Nat) : encodeDirect c = specDirect c := by
  by_cases h : c < 128
  · have : ∀ c < 128, encodeDirect c = specDirect c := by decide
    exact this c h
  · have h1 : encodeDirect c = false := by simp [encodeDirect]; omega
    cases h2 : specDirect c
    · exact h1
    · exact absurd (specDirect_lt h2) h

set_option maxRecDepth 100000 in
theorem toBase64_eq (v : Nat) : toBase64 v = b64Char (v % 64) := by
  have : ∀ v < 64, toBase64 v = b64Char v := by decide
  rw [← this (v % 64) (Nat.mod_lt _ (by decide))]
  simp [toBase64, Nat.mod_mod]

/-! ## The digits of a shift -/

/-- The first `j` base64 digits of the `16 m` bits of `U`. -/
def encDigits (U m j : Nat) : Bytes :=
  (List.range j).map fun i => b64Char (U / 2 ^ (16 * m - 6 * (i + 1)) % 64)

theorem encDigits_succ (U m j : Nat) :
    encDigits U m (j + 1) = encDigits U m j ++ [b64Char (U / 2 ^ (16 * m - 6 * (j + 1)) % 64)] := by
  simp [encDigits, List.range_succ]

/-- A unit added on the right leaves the digits already written as they are. -/
theorem encDigits_unit (U m j u : Nat) (hu : u < 65536) (hj : 6 * j ≤ 16 * m) :
    encDigits (U * 65536 + u) (m + 1) j = encDigits U m j := by
  unfold encDigits
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  have e : 16 * (m + 1) - 6 * (i + 1) = (16 * m - 6 * (i + 1)) + 16 := by omega
  have h16 : (U * 65536 + u) / 2 ^ 16 = U := by
    rw [show (2:Nat) ^ 16 = 65536 from rfl]; omega
  rw [e, Nat.pow_add, Nat.mul_comm (2 ^ (16 * m - 6 * (i + 1))), ← Nat.div_div_eq_div_mul, h16]

/-- `x / 2^a % 64` reads bits `a .. a+5`, so only `x % 2^(a+6)` matters. -/
theorem digit_mod (x a : Nat) : x / 2 ^ a % 64 = x % 2 ^ (a + 6) / 2 ^ a := by
  rw [Nat.pow_add, Nat.mod_mul_right_div_self]

theorem keep16 (V u L : Nat) (hu : u < 65536) : (V % 2 ^ L) * 65536 + u = (V * 65536 + u) % 2 ^ (L + 16) := by
  have h := Nat.div_add_mod V (2 ^ L)
  have hr := Nat.mod_lt V (Nat.two_pow_pos L)
  have e : V * 65536 + u = (V % 2 ^ L * 65536 + u) + 2 ^ (L + 16) * (V / 2 ^ L) := by
    rw [Nat.pow_add, show (2:Nat) ^ 16 = 65536 from rfl]
    generalize V / 2 ^ L = q at h ⊢
    generalize V % 2 ^ L = r at h ⊢
    subst h
    rw [Nat.add_mul, Nat.mul_right_comm (2 ^ L) q 65536]
    omega
  rw [e, Nat.add_mul_mod_self_left]
  symm
  apply Nat.mod_eq_of_lt
  rw [Nat.pow_add, show (2:Nat) ^ 16 = 65536 from rfl]
  have : V % 2 ^ L + 1 ≤ 2 ^ L := hr
  have : (V % 2 ^ L + 1) * 65536 ≤ 2 ^ L * 65536 := Nat.mul_le_mul_right 65536 this
  rw [Nat.add_mul, Nat.one_mul] at this
  omega

/-- The `while (base64bits >= 6)` loop writes the next `bits / 6` digits. -/
theorem drain_eq : ∀ (k : Nat) (e : U7Enc) (U M j : Nat) (out0 : Bytes),
    e.bits = 16 * M - 6 * j → 6 * j ≤ 16 * M → e.bits / 6 < k →
    e.buffer % 2 ^ e.bits = U % 2 ^ e.bits →
    u7Drain k e (out0 ++ encDigits U M j) =
      ({ e with bits := e.bits % 6 }, out0 ++ encDigits U M (j + e.bits / 6)) := by
  intro k
  induction k with
  | zero => intros; omega
  | succ k ih =>
    intro e U M j out0 hb hj hk hm
    unfold u7Drain
    by_cases h6 : e.bits ≥ 6
    · simp only [h6, if_true]
      have hd : toBase64 (e.buffer >>> (e.bits - 6)) = b64Char (U / 2 ^ (16 * M - 6 * (j + 1)) % 64) := by
        obtain ⟨a, ha⟩ : ∃ a, e.bits = a + 6 := ⟨e.bits - 6, by omega⟩
        have hm' : e.buffer % 2 ^ (a + 6) = U % 2 ^ (a + 6) := by rw [← ha]; exact hm
        rw [toBase64_eq, Nat.shiftRight_eq_div_pow, ha, Nat.add_sub_cancel, digit_mod, hm', ← digit_mod,
          show a = 16 * M - 6 * (j + 1) by omega]
      rw [hd, List.append_assoc, ← encDigits_succ]
      have := ih { e with bits := e.bits - 6 } U M (j + 1) out0 (by simp; omega) (by omega) (by simp; omega)
        (by
          simp only
          rw [← Nat.mod_mod_of_dvd e.buffer (Nat.pow_dvd_pow 2 (show e.bits - 6 ≤ e.bits by omega)), hm,
            Nat.mod_mod_of_dvd U (Nat.pow_dvd_pow 2 (show e.bits - 6 ≤ e.bits by omega))])
      rw [this]
      have h1 : (e.bits - 6) % 6 = e.bits % 6 := by omega
      have h2 : j + 1 + (e.bits - 6) / 6 = j + e.bits / 6 := by omega
      simp only [h1, h2]
    · simp only [h6, if_false]
      have : e.bits % 6 = e.bits := Nat.mod_eq_of_lt (by omega)
      have h0 : e.bits / 6 = 0 := by omega
      rw [this, h0, Nat.add_zero]

/-- The state inside a shift after the units `us`: no digit owed, the bits not yet written, and
those bits are the low bits of `unitsValue us`. -/
def ShiftInv (e : U7Enc) (us : List Nat) : Prop :=
  e.inShift = true ∧ e.bits = 16 * us.length - 6 * (16 * us.length / 6) ∧
    e.buffer % 2 ^ e.bits = unitsValue us % 2 ^ e.bits

theorem unitsValue_snoc (us : List Nat) (u : Nat) : unitsValue (us ++ [u]) = unitsValue us * 65536 + u := by
  simp [unitsValue, List.foldl_append]

/-- One code unit: `base64bits += 16; base64buffer = (base64buffer << 16) | ch;` and the drain,
unicodeobject.c:4894-4898. -/
theorem unit_step (e : U7Enc) (us : List Nat) (u : Nat) (out0 : Bytes) (hu : u < 65536)
    (hi : ShiftInv e us) :
    ∃ e', u7Drain 4 { e with bits := e.bits + 16, buffer := e.buffer * 65536 + u }
        (out0 ++ encDigits (unitsValue us) us.length (16 * us.length / 6)) =
      (e', out0 ++ encDigits (unitsValue (us ++ [u])) (us ++ [u]).length (16 * (us ++ [u]).length / 6)) ∧
      ShiftInv e' (us ++ [u]) := by
  obtain ⟨hs, hb, hm⟩ := hi
  have hj : 6 * (16 * us.length / 6) ≤ 16 * us.length := Nat.mul_div_le _ _
  rw [← encDigits_unit (unitsValue us) us.length (16 * us.length / 6) u hu hj, ← unitsValue_snoc]
  have := drain_eq 4 { e with bits := e.bits + 16, buffer := e.buffer * 65536 + u }
    (unitsValue (us ++ [u])) (us.length + 1) (16 * us.length / 6) out0 (by simp; omega) (by omega)
    (by simp; omega)
    (by
      simp only
      rw [← keep16 _ _ _ hu, hm, unitsValue_snoc, keep16 _ _ _ hu])
  rw [this]
  refine ⟨{ e with bits := (e.bits + 16) % 6, buffer := e.buffer * 65536 + u }, ?_, ?_⟩
  · simp only [List.length_append, List.length_cons, List.length_nil]
    congr 3
    omega
  · refine ⟨hs, ?_, ?_⟩
    · simp only [List.length_append, List.length_cons, List.length_nil]; omega
    · simp only
      have hd : (e.bits + 16) % 6 ≤ e.bits + 16 := Nat.mod_le _ _
      rw [← Nat.mod_mod_of_dvd (e.buffer * 65536 + u) (Nat.pow_dvd_pow 2 hd),
        ← keep16 _ _ _ hu, hm, keep16 _ _ _ hu, ← unitsValue_snoc,
        Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hd)]

/-- The digits so far, for units `us`. -/
abbrev u7DigitsOf (us : List Nat) : Bytes := encDigits (unitsValue us) us.length (16 * us.length / 6)

/-- `encode_char`, unicodeobject.c:4883-4898: one code point, as its D91 code units. -/
theorem char_step (e : U7Enc) (us : List Nat) (c : Nat) (out0 : Bytes) (hc : c ≤ maxUnicode)
    (hi : ShiftInv e us) :
    ∃ e', u7EncodeChar e c (out0 ++ u7DigitsOf us) = (e', out0 ++ u7DigitsOf (us ++ specUnits c)) ∧
      ShiftInv e' (us ++ specUnits c) := by
  unfold u7EncodeChar
  by_cases hbig : c ≥ 0x10000
  · have hsu : specUnits c = [highSurrogate c, lowSurrogate c] := by
      unfold specUnits highSurrogate lowSurrogate
      simp only [show ¬ c < 0x10000 by omega, if_false, List.cons.injEq, and_true]
      omega
    simp only [hbig, if_true]
    obtain ⟨e1, h1, i1⟩ := unit_step e us (highSurrogate c) out0
      (by unfold highSurrogate; unfold maxUnicode at hc; omega) hi
    rw [h1]
    obtain ⟨e2, h2, i2⟩ := unit_step e1 (us ++ [highSurrogate c]) (lowSurrogate c) out0
      (by unfold lowSurrogate; omega) i1
    simp only
    rw [h2]
    refine ⟨e2, ?_, ?_⟩
    · rw [hsu]; simp [u7DigitsOf, List.append_assoc]
    · rw [hsu]; simpa [List.append_assoc] using i2
  · have hsu : specUnits c = [c] := by unfold specUnits; simp; omega
    simp only [hbig, if_false]
    obtain ⟨e1, h1, i1⟩ := unit_step e us c out0 (by omega) hi
    rw [h1, hsu]
    exact ⟨e1, rfl, i1⟩

/-- A run of characters that are not direct, inside a shift. -/
theorem run_fold : ∀ (r : Str) (e : U7Enc) (us : List Nat) (out0 : Bytes),
    (∀ c ∈ r, specDirect c = false ∧ c ≤ maxUnicode) → ShiftInv e us →
    ∃ e', r.foldl (fun p ch => u7EncodeStep p.1 ch p.2) (e, out0 ++ u7DigitsOf us) =
      (e', out0 ++ u7DigitsOf (us ++ r.flatMap specUnits)) ∧ ShiftInv e' (us ++ r.flatMap specUnits) := by
  intro r
  induction r with
  | nil => intro e us out0 _ hi; exact ⟨e, by simp, by simpa using hi⟩
  | cons c r ih =>
    intro e us out0 hall hi
    obtain ⟨hd, hc⟩ := hall c (by simp)
    have hstep : u7EncodeStep e c (out0 ++ u7DigitsOf us) = u7EncodeChar e c (out0 ++ u7DigitsOf us) := by
      unfold u7EncodeStep
      rw [hi.1, encodeDirect_eq, hd]
      rfl
    obtain ⟨e1, h1, i1⟩ := char_step e us c out0 hc hi
    simp only [List.foldl_cons]
    rw [hstep, h1]
    obtain ⟨e2, h2, i2⟩ := ih e1 (us ++ specUnits c) out0 (fun x hx => hall x (by simp [hx])) i1
    rw [h2]
    refine ⟨e2, ?_, ?_⟩
    · simp [List.append_assoc]
    · simpa [List.append_assoc] using i2

/-- The base64 of a run, `encRun`, is the digits written so far and the last, padded one. -/
theorem encRun_eq (r : Str) :
    encRun r = u7DigitsOf (r.flatMap specUnits) ++
      (let us := r.flatMap specUnits
       let β := 16 * us.length - 6 * (16 * us.length / 6)
       if β ≠ 0 then [b64Char (unitsValue us * 2 ^ (6 - β) % 64)] else []) := by
  unfold encRun u7DigitsOf encDigits
  simp only
  generalize r.flatMap specUnits = us
  generalize hm : us.length = m
  generalize unitsValue us = U
  by_cases hb : 16 * m - 6 * (16 * m / 6) = 0
  · simp only [hb, ne_eq, not_true_eq_false, if_false, List.append_nil]
    have hn : (16 * m + 5) / 6 = 16 * m / 6 := by omega
    rw [hn, show 6 * (16 * m / 6) - 16 * m = 0 by omega, Nat.pow_zero, Nat.mul_one]
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    rw [show 6 * (16 * m / 6 - 1 - i) = 16 * m - 6 * (i + 1) by omega]
  · simp only [hb, ne_eq, not_false_eq_true, if_true]
    have hn : (16 * m + 5) / 6 = 16 * m / 6 + 1 := by omega
    rw [hn, List.range_succ, List.map_append]
    congr 1
    · apply List.map_congr_left
      intro i hi
      rw [List.mem_range] at hi
      have e1 : 6 * (16 * m / 6 + 1) - 16 * m = 6 - (16 * m - 6 * (16 * m / 6)) := by omega
      have e2 : 6 * (16 * m / 6 + 1 - 1 - i) = (16 * m - 6 * (i + 1)) + (6 - (16 * m - 6 * (16 * m / 6))) := by
        omega
      rw [e1, e2, Nat.pow_add, Nat.mul_div_mul_right _ _ (Nat.two_pow_pos _)]
    · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
      have e1 : 6 * (16 * m / 6 + 1) - 16 * m = 6 - (16 * m - 6 * (16 * m / 6)) := by omega
      rw [e1, show 6 * (16 * m / 6 + 1 - 1 - 16 * m / 6) = 0 by omega, Nat.pow_zero, Nat.div_one]

/-- The pad digit `TO_BASE64(base64buffer << (6-base64bits))`, unicodeobject.c:4900-4901. -/
theorem u7_pad_eq (e : U7Enc) (us : List Nat) (hi : ShiftInv e us) :
    (if e.bits != 0 then [toBase64 (e.buffer * 2 ^ (6 - e.bits))] else []) =
      (let β := 16 * us.length - 6 * (16 * us.length / 6)
       if β ≠ 0 then [b64Char (unitsValue us * 2 ^ (6 - β) % 64)] else []) := by
  obtain ⟨-, hb, hm⟩ := hi
  simp only
  rw [← hb]
  by_cases h0 : e.bits = 0
  · simp [h0]
  · have hle : e.bits ≤ 6 := by omega
    simp only [h0, bne_iff_ne, ne_eq, not_false_eq_true, if_true, List.cons.injEq, and_true]
    rw [toBase64_eq]
    congr 1
    have h64 : (64 : Nat) = 2 ^ e.bits * 2 ^ (6 - e.bits) := by
      rw [← Nat.pow_add, show e.bits + (6 - e.bits) = 6 by omega]
    rw [h64, Nat.mul_mod_mul_right, hm, ← Nat.mul_mod_mul_right]

/-- What the encoder does after its loop, unicodeobject.c:4900-4903. -/
def u7Fin (p : U7Enc × Bytes) : Bytes :=
  let out := if p.1.bits != 0 then p.2 ++ [toBase64 (p.1.buffer * 2 ^ (6 - p.1.bits))] else p.2
  if p.1.inShift then out ++ [45] else out

theorem utf7Encode_fin (s : Str) :
    utf7Encode s = u7Fin (s.foldl (fun p ch => u7EncodeStep p.1 ch p.2) (({} : U7Enc), ([] : Bytes))) := by
  unfold utf7Encode u7Fin
  generalize s.foldl (fun p ch => u7EncodeStep p.1 ch p.2) (({} : U7Enc), ([] : Bytes)) = p
  obtain ⟨e, out⟩ := p
  rfl

theorem mem_of_takeWhile {p : Nat → Bool} : ∀ {l : List Nat} {x : Nat}, x ∈ l.takeWhile p → x ∈ l := by
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    intro x hx
    simp only [List.takeWhile] at hx
    cases hp : p a <;> simp [hp] at hx
    rcases hx with h | h
    · simp [h]
    · simp [ih h]

theorem mem_of_dropWhile {p : Nat → Bool} : ∀ {l : List Nat} {x : Nat}, x ∈ l.dropWhile p → x ∈ l := by
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    intro x hx
    simp only [List.dropWhile] at hx
    cases hp : p a <;> simp [hp] at hx
    · rcases hx with h | h
      · simp [h]
      · simp [h]
    · simp [ih hx]

theorem u7Fin_shift (e : U7Enc) (o : Bytes) (h : e.inShift = true) :
    u7Fin (e, o) = o ++ (if e.bits != 0 then [toBase64 (e.buffer * 2 ^ (6 - e.bits))] else []) ++ [45] := by
  unfold u7Fin
  simp only [h, if_true]
  split <;> simp

theorem takeWhile_not (p : Nat → Bool) : ∀ (l : List Nat), ∀ x ∈ l.takeWhile p, p x = true :=
  u7_takeWhile_all p

theorem enc_outer : ∀ (N : Nat) (s : Str) (e : U7Enc) (out : Bytes), s.length ≤ N →
    e.inShift = false → e.bits = 0 → Str.Valid s →
    u7Fin (s.foldl (fun p ch => u7EncodeStep p.1 ch p.2) (e, out)) = out ++ u7EncSpec s := by
  intro N
  induction N with
  | zero =>
    intro s e out hl hs hb _
    cases s with
    | nil => simp [u7Fin, hs, hb, u7EncSpec]
    | cons => simp at hl
  | succ N ih =>
    intro s e out hl hs hb hv
    cases s with
    | nil => simp [u7Fin, hs, hb, u7EncSpec]
    | cons c t =>
      have hvt : Str.Valid t := fun x hx => hv x (by simp [hx])
      simp only [List.length_cons] at hl
      rw [u7EncSpec]
      by_cases h43 : c = 43
      · subst h43
        simp only [List.foldl_cons, if_true]
        have : u7EncodeStep e 43 out = (e, out ++ [43, 45]) := by
          unfold u7EncodeStep; rw [hs]; rfl
        rw [this, ih t e _ (by omega) hs hb hvt]
        simp
      · simp only [h43, if_false]
        by_cases hd : specDirect c = true
        · simp only [hd, if_true, List.foldl_cons]
          have : u7EncodeStep e c out = (e, out ++ [c]) := by
            unfold u7EncodeStep
            rw [hs, encodeDirect_eq, hd]
            simp [h43]
          rw [this, ih t e _ (by omega) hs hb hvt]
          simp
        · simp only [hd, Bool.false_eq_true, if_false]
          have hsplit := List.takeWhile_append_dropWhile (p := fun x => !specDirect x) (l := c :: t)
          have hlen : (c :: t).length = ((c :: t).takeWhile (fun x => !specDirect x)).length +
              ((c :: t).dropWhile (fun x => !specDirect x)).length := by
            rw [← List.length_append, hsplit]
          have hrun : (c :: t).takeWhile (fun x => !specDirect x) =
              c :: t.takeWhile (fun x => !specDirect x) := by
            simp [List.takeWhile, hd]
          have hdrop : (c :: t).dropWhile (fun x => !specDirect x) = t.dropWhile (fun x => !specDirect x) := by
            simp [List.dropWhile, hd]
          rw [hrun, hdrop] at hlen ⊢
          have hsplit' := List.takeWhile_append_dropWhile (p := fun x => !specDirect x) (l := t)
          conv => lhs; rw [← hsplit', ← List.cons_append, List.foldl_append, List.foldl_cons]
          -- the first character of the run enters the shift
          have hfirst : u7EncodeStep e c out =
              u7EncodeChar { e with inShift := true } c (out ++ [43] ++ u7DigitsOf []) := by
            unfold u7EncodeStep
            rw [hs, encodeDirect_eq]
            simp [hd, h43, u7DigitsOf, encDigits]
          have hi0 : ShiftInv { e with inShift := true } [] := by
            refine ⟨rfl, by simp [hb], by simp [hb, Nat.mod_one]⟩
          have hc : c ≤ maxUnicode := hv c (by simp)
          obtain ⟨e1, h1, i1⟩ := char_step _ [] c (out ++ [43]) hc hi0
          rw [hfirst, h1]
          obtain ⟨e2, h2, i2⟩ := run_fold (t.takeWhile fun x => !specDirect x) e1 (specUnits c) (out ++ [43])
            (fun x hx => ⟨by simpa using takeWhile_not _ t x hx,
              hv x (by simp [mem_of_takeWhile hx])⟩) i1
          simp only [List.nil_append] at h2 i2 ⊢
          rw [h2]
          have hunits : specUnits c ++ (t.takeWhile fun x => !specDirect x).flatMap specUnits =
              (c :: t.takeWhile fun x => !specDirect x).flatMap specUnits := by simp
          rw [hunits] at i2 ⊢
          rw [encRun_eq]
          cases hr : t.dropWhile (fun x => !specDirect x) with
          | nil =>
            simp only [List.foldl_nil, List.head?_nil]
            rw [u7Fin_shift _ _ i2.1, u7_pad_eq e2 _ i2]
            simp [u7EncSpec, dashAfter, List.append_assoc]
          | cons d rest' =>
            have hdd : specDirect d = true := by
              have := dropWhile_head hr; simpa using this
            have hd43 : d ≠ 43 := by intro h; subst h; simp [specDirect, setD, setO, rule3] at hdd
            simp only [List.foldl_cons, List.head?_cons]
            have hstep : u7EncodeStep e2 d (out ++ [43] ++ u7DigitsOf
                (List.flatMap specUnits (c :: List.takeWhile (fun x => !specDirect x) t))) =
                ({ inShift := false, bits := 0, buffer := if e2.bits != 0 then 0 else e2.buffer },
                  out ++ [43] ++ u7DigitsOf (List.flatMap specUnits (c :: List.takeWhile (fun x => !specDirect x) t)) ++
                  (if e2.bits != 0 then [toBase64 (e2.buffer * 2 ^ (6 - e2.bits))] else []) ++
                  (if isB64 d || d == 45 then [45] else []) ++ [d]) := by
              unfold u7EncodeStep
              simp only [i2.1, encodeDirect_eq, hdd, isBase64_eq, if_true]
              by_cases hb0 : (e2.bits != 0) = true <;> by_cases hb64 : (isB64 d || d == 45) = true <;>
                simp only [hb0, hb64, if_true, if_false, Bool.false_eq_true, List.append_nil, List.append_assoc]
            rw [hstep, u7_pad_eq e2 _ i2]
            have hvr : Str.Valid rest' := by
              intro x hx
              have : x ∈ t.dropWhile (fun x => !specDirect x) := by rw [hr]; simp [hx]
              exact hv x (by simp [mem_of_dropWhile this])
            rw [ih rest' _ _ (by rw [hr] at hlen; simp at hlen; omega) rfl rfl hvr]
            have hspec : u7EncSpec (d :: rest') = d :: u7EncSpec rest' := by
              rw [u7EncSpec]; simp [hd43, hdd]
            rw [hspec]
            simp [dashAfter, List.append_assoc]

theorem units_len : ∀ (R : List Nat), (R.flatMap specUnits).length ≤ 2 * R.length
  | [] => by simp
  | x :: xs => by
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have : (specUnits x).length ≤ 2 := by unfold specUnits; split <;> simp
    have := units_len xs
    omega

theorem encSpec_len : ∀ (N : Nat) (s : Str), s.length ≤ N → Str.Valid s → (u7EncSpec s).length ≤ 8 * s.length := by
  intro N
  induction N with
  | zero => intro s hl _; cases s with
    | nil => simp [u7EncSpec]
    | cons => simp at hl
  | succ N ih =>
    intro s hl hv
    cases s with
    | nil => simp [u7EncSpec]
    | cons c t =>
      have hvt : Str.Valid t := fun x hx => hv x (by simp [hx])
      rw [u7EncSpec]
      simp only [List.length_cons] at hl ⊢
      by_cases h43 : c = 43
      · simp only [h43, if_true, List.length_append]
        have := ih t (by omega) hvt; simp; omega
      · simp only [h43, if_false]
        by_cases hd : specDirect c = true
        · simp only [hd, if_true, List.length_cons]
          have := ih t (by omega) hvt; omega
        · simp only [hd, Bool.false_eq_true, if_false, List.length_append]
          have hsplit := List.takeWhile_append_dropWhile (p := fun x => !specDirect x) (l := c :: t)
          have hlen : (c :: t).length = ((c :: t).takeWhile (fun x => !specDirect x)).length +
              ((c :: t).dropWhile (fun x => !specDirect x)).length := by
            rw [← List.length_append, hsplit]
          generalize hR : (c :: t).takeWhile (fun x => !specDirect x) = R at hlen ⊢
          generalize hD : (c :: t).dropWhile (fun x => !specDirect x) = D at hlen ⊢
          have hR1 : 1 ≤ R.length := by rw [← hR]; simp [List.takeWhile, hd]
          have hvD : Str.Valid D := by
            intro x hx; rw [← hD] at hx; exact hv x (mem_of_dropWhile hx)
          have := ih D (by simp at hlen; omega) hvD
          have hunits := units_len R
          have hrun : (encRun R).length = (16 * (R.flatMap specUnits).length + 5) / 6 := by
            simp [encRun]
          have hdash : (dashAfter D).length ≤ 1 := by
            unfold dashAfter
            split
            · simp
            · split <;> simp
          simp only [List.length_cons, List.length_nil] at hlen ⊢
          omega

/-- `_PyUnicode_EncodeUTF7` writes at most `8 * len` bytes for every `str`, whatever is in it,
so the `PyBytesWriter` of `len * 8` bytes it allocates (unicodeobject.c:4837) is never written
past: the C loop writes through `out++` with no bound check of its own. -/
def Utf7EncodeFits : Prop :=
  ∀ s : Str, Str.Valid s → (utf7Encode s).length ≤ 8 * s.length

/-- For every `str` (code points up to U+10FFFF, surrogates included; the `errors` argument is
never read), `_PyUnicode_EncodeUTF7` is RFC 2152 as `u7EncSpec` writes it: Set D, Set O and the
four whitespace characters direct, "+" as "+-", every maximal run of other characters as "+",
the base64 of its UTF-16 code units zero-padded, and "-" when the next character is base64 or
"-" or the string ends; `MemoryError` above `PY_SSIZE_T_MAX / 8` characters. -/
def Utf7EncodeExact : Prop :=
  ∀ s : Str, Str.Valid s →
    utf7EncodeC s = if (s.length : Int) > ssizeMax / 8 then .error wideMemoryError else .ok (u7EncSpec s)

theorem utf7Encode_spec (s : Str) (hv : Str.Valid s) : utf7Encode s = u7EncSpec s := by
  rw [utf7Encode_fin]
  have := enc_outer s.length s {} [] (Nat.le_refl _) rfl rfl hv
  simpa using this

theorem utf7EncodeFits_proven : Utf7EncodeFits := by
  intro s hv
  rw [utf7Encode_spec s hv]
  exact encSpec_len s.length s (Nat.le_refl _) hv

theorem utf7EncodeExact_proven : Utf7EncodeExact := by
  intro s hv
  unfold utf7EncodeC
  by_cases h0 : s.length = 0
  · have : s = [] := List.eq_nil_of_length_eq_zero h0
    subst this
    simp [u7EncSpec, ssizeMax]
  · simp only [h0, if_false]
    split
    · rfl
    · rw [if_pos (utf7EncodeFits_proven s hv), utf7Encode_spec s hv]

end PyLean.UnicodeObj

import PyLean.TextLibs.BinasciiB85g

/-!
`binascii.a2b_base85` of 3.15.2, exactly, for every input and every option (`alphabet`, `ignorechars`,
`canonical`): the result, or the error with its message and the position the message names, is
`specB85`, written by groups of digits rather than a byte at a time.

`specB85` lists the digits of the input with their raw indices (`dIdx`, ignored and other bytes
counted), finds the first byte that is neither a digit nor ignored (`badAt`), and reads the digits five
at a time (`grpB85`). A group of five whose fifth digit comes after the bad byte means "bad Base85
character at position i" with that byte's raw index; otherwise a group of value `2 ** 32` or more is
"Base85 overflow in hunk starting at byte j", where `j` is the raw index of its fifth digit rounded down
to a multiple of five (`Modules/binascii.c:1463-1466`, `(data->len - ascii_len) / 5 * 5`). So with
ignored bytes before it, `j` need not be where the hunk starts. The last group of `m < 5` digits is
reached only when no byte is bad; it is padded with the digit 84 up to raw index `len + 4 - m`, whose
`/ 5 * 5` the overflow message names, refused when `m = 1` ("Incomplete Base85 group") and with
`canonical` when its digits are not the encoder's ("Non-zero padding bits"), and gives `m - 1` bytes.
-/

namespace PyLean.TextLibs.Binascii

open PyLean

set_option linter.unusedSimpArgs false

/-- The digits of `s`, each as (raw index, value), the first byte of `s` at raw index `i`. -/
def dIdx (t : Nat → Nat) : Nat → List Nat → List (Nat × Nat)
  | _, [] => []
  | i, c :: r => if t c < 85 then (i, t c) :: dIdx t (i + 1) r else dIdx t (i + 1) r

/-- The raw index of the first byte of `s` that is neither a digit nor in `ignorechars`. -/
def badAt (t : Nat → Nat) (ig : Option (List Nat)) : Nat → List Nat → Option Nat
  | _, [] => none
  | i, c :: r => if t c < 85 then badAt t ig (i + 1) r else if ign ig c then badAt t ig (i + 1) r else some i

/-- A bad byte before raw index `e` is reported instead of `x`. -/
def badFirst (b : Option Nat) (e : Nat) (x : Py (List Nat)) : Py (List Nat) :=
  match b with
  | some j => if j < e then .error (err (bad85 j)) else x
  | none => x

/-- The last group, digit values `vs` (one to four of them), the input `n` bytes long: padded with 84,
its fifth (padding) digit at raw index `n + 4 - m`. -/
def lastB85 (k : Bool) (n : Nat) (vs : List Nat) : Py (List Nat) :=
  let m := vs.length
  let v := val85 (vs ++ List.replicate (5 - m) 84)
  if v ≥ 2 ^ 32 then .error (err (ovf85 ((n + 4 - m) / 5 * 5)))
  else if m = 1 then .error (err "Incomplete Base85 group")
  else if k = true ∧ nonCanon v (m - 1) = true then .error (err "Non-zero padding bits")
  else .ok (word4 v (m - 1))

/-- After the last whole group: a bad byte, if any, else the last group (if any). -/
def tailB85 (k : Bool) (n : Nat) (b : Option Nat) (vs : List Nat) : Py (List Nat) :=
  match b with
  | some j => .error (err (bad85 j))
  | none => if vs = [] then .ok [] else lastB85 k n vs

/-- The decoder by groups of five digits. -/
def grpB85 (k : Bool) (n : Nat) (b : Option Nat) : List (Nat × Nat) → Py (List Nat)
  | [] => tailB85 k n b []
  | [a1] => tailB85 k n b [a1.2]
  | [a1, a2] => tailB85 k n b [a1.2, a2.2]
  | [a1, a2, a3] => tailB85 k n b [a1.2, a2.2, a3.2]
  | [a1, a2, a3, a4] => tailB85 k n b [a1.2, a2.2, a3.2, a4.2]
  | a1 :: a2 :: a3 :: a4 :: a5 :: rest =>
    badFirst b a5.1
      (let v := val85 [a1.2, a2.2, a3.2, a4.2, a5.2]
       if v ≥ 2 ^ 32 then .error (err (ovf85 (a5.1 / 5 * 5)))
       else (grpB85 k n b rest).map (word4 v 4 ++ ·))

/-- The body past the table, for a reverse table `t`. -/
def specB85Body (t : Nat → Nat) (g : List Nat) (k : Bool) (s : List Nat) : Py (List Nat) :=
  let ig := if g.isEmpty then none else some g
  grpB85 k s.length (badAt t ig 0 s) (dIdx t 0 s)

/-- `a2b_base85` as a function of its input and options. -/
def specB85 (alpha : AlphaArg) (g : List Nat) (k : Bool) (s : List Nat) : Py (List Nat) :=
  match alpha with
  | .absent => specB85Body (revT b85Alpha none) g k s
  | .bytes a =>
    if a.length ≠ 85 then .error (.valueError "alphabet must have length 85")
    else specB85Body (revT a none) g k s
  | .other ty => .error (.typeError s!"a2b_base85() argument 'alphabet' must be bytes, not {cut50 ty}")

/-! ### Facts about the spec -/

theorem dIdx_ge (t : Nat → Nat) : ∀ (s : List Nat) (i : Nat), ∀ x ∈ dIdx t i s, i ≤ x.1 := by
  intro s
  induction s with
  | nil => intro i x hx; simp [dIdx] at hx
  | cons c r ih =>
    intro i x hx
    simp only [dIdx] at hx
    split at hx
    · rcases List.mem_cons.mp hx with h | h
      · simp [h]
      · have := ih (i + 1) x h; omega
    · have := ih (i + 1) x hx; omega

theorem badAt_ge (t : Nat → Nat) (ig : Option (List Nat)) :
    ∀ (s : List Nat) (i j : Nat), badAt t ig i s = some j → i ≤ j := by
  intro s
  induction s with
  | nil => intro i j h; simp [badAt] at h
  | cons c r ih =>
    intro i j h
    simp only [badAt] at h
    split at h
    · have := ih _ _ h; omega
    · split at h
      · have := ih _ _ h; omega
      · cases h; omega

theorem grpB85_bad (k : Bool) (n j : Nat) (L : List (Nat × Nat))
    (h : ∀ a1 a2 a3 a4 a5 rest, L = a1 :: a2 :: a3 :: a4 :: a5 :: rest → j < a5.1) :
    grpB85 k n (some j) L = .error (err (bad85 j)) := by
  match L, h with
  | [], _ => rfl
  | [_], _ => rfl
  | [_, _], _ => rfl
  | [_, _, _], _ => rfl
  | [_, _, _, _], _ => rfl
  | a1 :: a2 :: a3 :: a4 :: a5 :: rest, h =>
    simp only [grpB85, badFirst, if_pos (h a1 a2 a3 a4 a5 rest rfl)]

theorem badFirst_pass (b : Option Nat) (e : Nat) (x : Py (List Nat)) (h : ∀ j, b = some j → e ≤ j) :
    badFirst b e x = x := by
  cases b with
  | none => rfl
  | some j => simp only [badFirst]; rw [if_neg (by have := h j rfl; omega)]

/-! ### Single steps of the loop -/

/-- An ignored byte: the state is kept. -/
theorem b85_skip (t : Nat → Nat) (ig : Option (List Nat)) (k : Bool) (N f c : Nat) (r : List Nat) (len : Int)
    (st : St85) (hd : ¬ t c < 85) (hi : ign ig c = true) (hlen : 0 < len) (hp : st.pos < 5) :
    a2bB85Loop t ig k N (f + 1) (c :: r) len st = a2bB85Loop t ig k N f r (len - 1) st := by
  have h1 : decide (len ≤ 0) = false := by simp; omega
  have h3 : (st.pos != 5) = true := by simp; omega
  simp only [a2bB85Loop, h1, Bool.false_and, Bool.false_eq_true, if_false, hd, Option.getD_some, hi,
    Bool.not_true, h3, if_true]

/-- A byte that is neither a digit nor ignored. -/
theorem b85_badc (t : Nat → Nat) (ig : Option (List Nat)) (k : Bool) (N f c : Nat) (r : List Nat) (len : Int)
    (st : St85) (hd : ¬ t c < 85) (hi : ign ig c = false) (hlen : 0 < len) :
    a2bB85Loop t ig k N (f + 1) (c :: r) len st = .error (err (bad85 ((N : Int) - len))) := by
  have h1 : decide (len ≤ 0) = false := by simp; omega
  simp only [a2bB85Loop, h1, Bool.false_and, Bool.false_eq_true, if_false, hd, Option.getD_some, hi,
    Bool.not_false, if_true]
  rfl

theorem b85_pads (t : Nat → Nat) (ig : Option (List Nat)) (k : Bool) (N : Nat) :
    ∀ (m l p : Nat) (o : List Nat) (len : Int) (f : Nat), p ≠ 0 → p + m ≤ 4 →
      a2bB85Loop t ig k N (f + m) [] len ⟨l, p, o⟩ =
        a2bB85Loop t ig k N f [] (len - m) ⟨(List.replicate m 84).foldl (fun a v => a * 85 + v) l, p + m, o⟩ := by
  intro m
  induction m with
  | zero => intro l p o len f _ _; simp
  | succ m ih =>
    intro l p o len f hp hm
    rw [show f + (m + 1) = (f + m) + 1 by omega, b85_nI t ig k N _ l p o len hp (by omega),
      ih _ _ o _ f (by omega) (by omega)]
    simp only [List.replicate_succ, List.foldl_cons]
    have e1 : len - 1 - (m : Int) = len - ((m + 1 : Nat) : Int) := by push_cast; omega
    have e2 : p + 1 + m = p + (m + 1) := by omega
    rw [e1, e2]

theorem val_partB (vs : List Nat) (hm : vs.length ≤ 4) :
    (List.replicate (4 - vs.length) 84).foldl (fun a v => a * 85 + v) (val85 vs) * 85 + 84 =
      val85 (vs ++ List.replicate (5 - vs.length) 84) := by
  rw [val85, val85, List.foldl_append, show 5 - vs.length = (4 - vs.length) + 1 by omega, List.replicate_succ',
    List.foldl_append]
  simp

/-- The end of the input with a last group of one to four digits. -/
theorem b85_endgrp (t : Nat → Nat) (ig : Option (List Nat)) (k : Bool) (n : Nat) (vs o : List Nat) (f : Nat)
    (h1 : 1 ≤ vs.length) (h4 : vs.length ≤ 4) (hf : 6 ≤ f) :
    (a2bB85Loop t ig k n f [] 0 ⟨val85 vs, vs.length, o⟩).map St85.out = (lastB85 k n vs).map (o ++ ·) := by
  obtain ⟨f', rfl⟩ : ∃ f', f = (f' + 2) + (4 - vs.length) := ⟨f - 2 - (4 - vs.length), by omega⟩
  rw [b85_pads t ig k n (4 - vs.length) _ vs.length o 0 (f' + 2) (by omega) (by omega),
    show vs.length + (4 - vs.length) = 4 by omega, b85_last t ig k n f' _ o _ (by omega), val_partB vs h4]
  have hm : (((n : Int) - (0 - ((4 - vs.length : Nat) : Int))).toNat) / 5 * 5 = (n + 4 - vs.length) / 5 * 5 := by
    congr 1; congr 1; omega
  have hc : (3 + (0 - ((4 - vs.length : Nat) : Int))).toNat = vs.length - 1 := by omega
  rw [hm, hc]
  have hz : (vs.length - 1 = 0) ↔ vs.length = 1 := by omega
  simp only [lastB85, hz]
  generalize val85 (vs ++ List.replicate (5 - vs.length) 84) = V
  generalize vs.length - 1 = C
  by_cases hov : V ≥ 2 ^ 32 <;>
    by_cases h1 : vs.length = 1 <;> cases k <;>
    by_cases hk : nonCanon V C = true <;>
    simp [hov, h1, hk, Except.map, ovf85]

/-! ### The loop is the decoder by groups -/

theorem b85_loop_spec (t : Nat → Nat) (ig : Option (List Nat)) (k : Bool) (n : Nat) :
    ∀ (s : List Nat) (i : Nat) (pend : List (Nat × Nat)) (o : List Nat) (f : Nat),
      i + s.length = n → pend.length < 5 → s.length + 6 ≤ f →
      (a2bB85Loop t ig k n f s s.length ⟨val85 (pend.map (·.2)), pend.length, o⟩).map St85.out =
        (grpB85 k n (badAt t ig i s) (pend ++ dIdx t i s)).map (o ++ ·) := by
  intro s
  induction s with
  | nil =>
    intro i pend o f hn hp hf
    rw [show ((([] : List Nat).length : Nat) : Int) = 0 from rfl]
    simp only [badAt, dIdx, List.append_nil, List.length_nil]
    match pend, hp with
    | [], _ =>
      obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
      have := b85_stop t ig k n f' 0 o (by omega)
      simp only [List.map_nil, List.length_nil]
      rw [show (⟨val85 [], 0, o⟩ : St85) = { out := o } from rfl, this]
      simp [grpB85, tailB85, Except.map]
    | [a1], _ =>
      have := b85_endgrp t ig k n [a1.2] o f (by simp) (by simp) (by simpa using hf)
      simpa [grpB85, tailB85] using this
    | [a1, a2], _ =>
      have := b85_endgrp t ig k n [a1.2, a2.2] o f (by simp) (by simp) (by simpa using hf)
      simpa [grpB85, tailB85] using this
    | [a1, a2, a3], _ =>
      have := b85_endgrp t ig k n [a1.2, a2.2, a3.2] o f (by simp) (by simp) (by simpa using hf)
      simpa [grpB85, tailB85] using this
    | [a1, a2, a3, a4], _ =>
      have := b85_endgrp t ig k n [a1.2, a2.2, a3.2, a4.2] o f (by simp) (by simp) (by simpa using hf)
      simpa [grpB85, tailB85] using this
  | cons c r ih =>
    intro i pend o f hn hp hf
    simp only [List.length_cons] at hn hf
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have hlen : (((c :: r).length : Nat) : Int) - 1 = (r.length : Int) := by simp
    have hpos : (0 : Int) < (((c :: r).length : Nat) : Int) := by simp
    by_cases hd : t c < 85
    · have eD : dIdx t i (c :: r) = (i, t c) :: dIdx t (i + 1) r := by simp [dIdx, hd]
      have eB : badAt t ig i (c :: r) = badAt t ig (i + 1) r := by simp [badAt, hd]
      rw [eD, eB]
      by_cases h4 : pend.length < 4
      · rw [b85_dI t ig k n f' c (t c) _ _ o r _ rfl hd hpos h4, hlen]
        have e1 : val85 (pend.map (·.2)) * 85 + t c = val85 ((pend ++ [(i, t c)]).map (·.2)) := by
          simp only [List.map_append, List.map_cons, List.map_nil, val85_snoc]
        have e2 : pend.length + 1 = (pend ++ [(i, t c)]).length := by simp
        rw [e1, e2, ih (i + 1) (pend ++ [(i, t c)]) o f' (by omega) (by simp; omega) (by omega)]
        simp
      · match pend, hp, h4 with
        | [_], _, h => exact absurd (by simp) h
        | [_, _], _, h => exact absurd (by simp) h
        | [_, _, _], _, h => exact absurd (by simp) h
        | [a1, a2, a3, a4], _, _ =>
          simp only [List.cons_append, List.nil_append, grpB85]
          rw [show [a1, a2, a3, a4].length = 4 from rfl]
          rw [badFirst_pass _ _ _ (fun j hj => by have := badAt_ge t ig r (i + 1) j hj; omega)]
          have ev : val85 ([a1, a2, a3, a4].map (·.2)) * 85 + t c = val85 [a1.2, a2.2, a3.2, a4.2, t c] := by
            simp [val85]
          by_cases hov : val85 [a1.2, a2.2, a3.2, a4.2, t c] ≥ 2 ^ 32
          · rw [b85_ov5 t ig k n f' c _ o r _ hd hpos (by rw [ev]; exact hov)]
            simp only [if_pos hov]
            have hm : (((n : Int) - (((c :: r).length : Nat) : Int)).toNat) / 5 * 5 = i / 5 * 5 := by
              congr 1; congr 1; simp; omega
            rw [hm]
            rfl
          · rw [b85_d5I t ig k n f' c (t c) _ o r _ rfl hd hpos (by rw [ev]; omega), hlen]
            simp only [if_neg hov]
            rw [ev]
            have := ih (i + 1) [] (o ++ word4 (val85 [a1.2, a2.2, a3.2, a4.2, t c]) 4) f' (by omega) (by simp)
              (by omega)
            simp only [List.map_nil, List.length_nil, List.nil_append] at this
            rw [show (⟨0, 0, o ++ word4 (val85 [a1.2, a2.2, a3.2, a4.2, t c]) 4⟩ : St85) =
              ⟨val85 [], 0, o ++ word4 (val85 [a1.2, a2.2, a3.2, a4.2, t c]) 4⟩ from rfl, this]
            cases grpB85 k n (badAt t ig (i + 1) r) (dIdx t (i + 1) r) <;> simp [Except.map, List.append_assoc]
    · have eD : dIdx t i (c :: r) = dIdx t (i + 1) r := by simp [dIdx, hd]
      by_cases hi : ign ig c = true
      · have eB : badAt t ig i (c :: r) = badAt t ig (i + 1) r := by simp [badAt, hd, hi]
        rw [eD, eB, b85_skip t ig k n f' c r _ _ hd hi hpos (by simpa using hp), hlen]
        exact ih (i + 1) pend o f' (by omega) hp (by omega)
      · have hi' : ign ig c = false := by simpa using hi
        have eB : badAt t ig i (c :: r) = some i := by simp [badAt, hd, hi']
        rw [eD, eB, b85_badc t ig k n f' c r _ _ hd hi' hpos]
        have hpos' : (n : Int) - (((c :: r).length : Nat) : Int) = (i : Int) := by simp; omega
        rw [hpos', grpB85_bad]
        · rfl
        · intro a1 a2 a3 a4 a5 rest hL
          have hmem : a5 ∈ (pend ++ dIdx t (i + 1) r).drop 4 := by rw [hL]; simp
          rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append] at hmem
          have := dIdx_ge t r (i + 1) a5 (List.mem_of_mem_drop hmem)
          omega

/-- **`binascii.a2b_base85`, whole body.** For every input, alphabet argument, `ignorechars` and
`canonical`, the result (bytes, or the error with its message and the position it names) is
`specB85`. -/
def B85Exact : Prop :=
  ∀ (s : List Nat) (alpha : AlphaArg) (g : List Nat) (k : Bool),
    a2bB85 (.bytes s) alpha (.bytes g) k = specB85 alpha g k s

theorem body_eq (t : Nat → Nat) (g : List Nat) (k : Bool) (s : List Nat) :
    (a2bB85Loop t (if g.isEmpty then none else some g) k s.length (s.length + 6) s s.length {}).map (·.out) =
      specB85Body t g k s := by
  have := b85_loop_spec t (if g.isEmpty then none else some g) k s.length s 0 [] [] (s.length + 6) (by omega)
    (by simp) (Nat.le_refl _)
  simp only [List.map_nil, List.length_nil, List.nil_append] at this
  rw [show ({} : St85) = ⟨val85 [], 0, []⟩ from rfl, this, specB85Body]
  cases grpB85 _ _ _ _ <;> rfl

theorem b85Exact_proven : B85Exact := by
  intro s alpha g k
  by_cases hA : (alphaChars85 alpha).length = 85
  · rw [a2bB85_eq alpha hA, body_eq]
    cases alpha with
    | absent => rfl
    | bytes a =>
      simp only [alphaChars85] at hA
      simp [specB85, hA, alphaChars85]
    | other ty => simp [alphaChars85] at hA
  · cases alpha with
    | absent => exact absurd (by decide) hA
    | bytes a =>
      simp only [alphaChars85] at hA
      simp [a2bB85, specB85, asciiBuffer, alphaDec, bufData, decTable, hA, bind, Except.bind] <;> decide +kernel
    | other ty => simp [a2bB85, specB85, asciiBuffer, alphaDec, bind, Except.bind] <;> decide +kernel

/-! ### Witnesses, each run on CPython 3.15.2 -/

/-- `a2b_base85(b'00"')` and `a2b_base85(b'0\n0\n"', ignorechars=b'\n')` refuse `"` at its raw index,
2 and 4 (a body off by one at positions 2 and up is rejected). -/
theorem b85x_wit_bad :
    a2bB85 (.bytes [48, 48, 34]) .absent (.bytes []) false = .error (err (bad85 2)) ∧
      a2bB85 (.bytes [48, 10, 48, 10, 34]) .absent (.bytes [10]) false = .error (err (bad85 4)) := by
  decide +kernel

/-- `a2b_base85(b'|N\n', ignorechars=b'\n')`: the last group `|N` padded overflows; its fifth (padding)
digit is at raw index 5, so the message says byte 5 (not 0). Without the newline, `b'|N'` says 0. -/
theorem b85x_wit_ovf :
    a2bB85 (.bytes [124, 78, 10]) .absent (.bytes [10]) false = .error (err (ovf85 5)) ∧
      a2bB85 (.bytes [124, 78]) .absent (.bytes []) false = .error (err (ovf85 0)) := by
  decide +kernel

/-- A bad byte inside a group that would overflow is reported first: `a2b_base85(b'~~~~"~')`; and one
after the overflowing group is not: `a2b_base85(b'~~~~~"')`. -/
theorem b85x_wit_order :
    a2bB85 (.bytes [126, 126, 126, 126, 34, 126]) .absent (.bytes []) false = .error (err (bad85 4)) ∧
      a2bB85 (.bytes [126, 126, 126, 126, 126, 34]) .absent (.bytes []) false = .error (err (ovf85 0)) := by
  decide +kernel

end PyLean.TextLibs.Binascii

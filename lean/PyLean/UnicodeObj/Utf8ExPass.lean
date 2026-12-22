import PyLean.UnicodeObj.Utf8Ex

/-!
`_Py_DecodeUTF8Ex` (Objects/unicodeobject.c:5469-5574, CPython 3.15.2) with
`errors = _Py_ERROR_SURROGATEPASS`: the whole branch.

After `utf8_decode` refuses (or stops at) the bytes at `s`, the body tests at :5534-5538

    (e - s) >= 3 && (s[0] & 0xf0) == 0xe0 && (s[1] & 0xc0) == 0x80 && (s[2] & 0xc0) == 0x80

and on success writes `((s[0] & 0x0f) << 12) + ((s[1] & 0x3f) << 6) + (s[2] & 0x3f)` (:5540) and
moves on by three bytes (:5541-5542). `loose3` below states the same test and value in plain
arithmetic over byte ranges (any lead byte E0..EF, any two continuation bytes 80..BF), with no
bit operations, and `Utf8ExSurrogatepassSpec` pins the whole surrogatepass decoder against it:
the result is the greedy split of the input into Table 3-6 sequences of scalar values and
`loose3` triples, then success when nothing is left and otherwise -2 at the first byte of the rest
with Table 3-7's reason. That includes the overlong `E0 80..9F xx` (refuted against the codec in
Utf8Ex.lean) and the encoded surrogates `ED A0..BF xx`.
-/

namespace PyLean.UnicodeObj.Utf8Ex

open PyLean PyLean.UnicodeObj

/-- Three bytes `1110xxxx 10xxxxxx 10xxxxxx` at the head of the input, by byte range, and the
16-bit value they carry. -/
def loose3 : List Nat → Option Nat
  | x0 :: x1 :: x2 :: _ =>
    if 0xE0 ≤ x0 ∧ x0 ≤ 0xEF ∧ 0x80 ≤ x1 ∧ x1 ≤ 0xBF ∧ 0x80 ≤ x2 ∧ x2 ≤ 0xBF then
      some ((x0 - 0xE0) * 4096 + (x1 - 0x80) * 64 + (x2 - 0x80))
    else none
  | _ => none

/-- One piece of the decoded input: a Table 3-6 sequence of a scalar value, or a `loose3`
triple. -/
def Piece (bs : List Nat) (v : Nat) : Prop :=
  (bs = specUtf8 v ∧ v ≤ maxUnicode ∧ isSurrogate v = false) ∨ (bs.length = 3 ∧ loose3 bs = some v)

set_option maxRecDepth 100000 in
theorem and_f0 : ∀ x, x < 256 → (x &&& 0xf0 == 0xe0) = (decide (0xE0 ≤ x) && decide (x ≤ 0xEF)) := by
  decide

set_option maxRecDepth 100000 in
theorem and_c0 : ∀ x, x < 256 → (x &&& 0xc0 == 0x80) = (decide (0x80 ≤ x) && decide (x ≤ 0xBF)) := by
  decide

set_option maxRecDepth 100000 in
theorem and_0f : ∀ x, x < 256 → x &&& 0x0f = x % 16 := by decide

set_option maxRecDepth 100000 in
theorem and_3f : ∀ x, x < 256 → x &&& 0x3f = x % 64 := by decide

/-- The C test at :5534-5538 (with `surrogatepass` set) is `loose3`. -/
theorem spCond_eq (rest : List Nat) (hv : Bytes.Valid rest) :
    (decide (3 ≤ rest.length) && (rest.getD 0 0 &&& 0xf0 == 0xe0) &&
      (rest.getD 1 0 &&& 0xc0 == 0x80) && (rest.getD 2 0 &&& 0xc0 == 0x80)) = (loose3 rest).isSome := by
  match rest, hv with
  | [], _ => simp [loose3]
  | [_], _ => simp [loose3]
  | [_, _], _ => simp [loose3]
  | a :: b :: c :: t, hv =>
    have ha := hv a (by simp)
    have hb := hv b (by simp)
    have hc := hv c (by simp)
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.length_cons]
    rw [and_f0 a ha, and_c0 b hb, and_c0 c hc]
    simp only [loose3]
    by_cases h : 0xE0 ≤ a ∧ a ≤ 0xEF ∧ 0x80 ≤ b ∧ b ≤ 0xBF ∧ 0x80 ≤ c ∧ c ≤ 0xBF
    · rw [if_pos h]; simp; omega
    · rw [if_neg h]; simp; omega

/-- The value written at :5540 is `loose3`'s. -/
theorem spVal_eq {a b c v : Nat} (t : List Nat) (hv : Bytes.Valid (a :: b :: c :: t))
    (h : loose3 (a :: b :: c :: t) = some v) :
    ((a &&& 0x0f) <<< 12) + ((b &&& 0x3f) <<< 6) + (c &&& 0x3f) = v := by
  have ha := hv a (by simp)
  have hb := hv b (by simp)
  have hc := hv c (by simp)
  simp only [loose3] at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    rw [and_0f a ha, and_3f b hb, and_3f c hc, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    simp only [Nat.reducePow]
    omega
  · cases h

theorem loose3_shape {l : List Nat} {v : Nat} (h : loose3 l = some v) :
    ∃ a b c t, l = a :: b :: c :: t := by
  match l, h with
  | a :: b :: c :: t, _ => exact ⟨a, b, c, t, rfl⟩

theorem loose3_take {a b c : Nat} (t : List Nat) : loose3 [a, b, c] = loose3 (a :: b :: c :: t) := by
  simp only [loose3]

/-- Where `loose3` holds, `utf8_decode` either reads the same character from the same three bytes
(a well-formed three-byte sequence) or refuses them; it never stops there. -/
theorem loose_step {a b c v : Nat} (t : List Nat) (h : loose3 (a :: b :: c :: t) = some v) :
    utf8Step (a :: b :: c :: t) = .char v 3 ∨ ∃ k, utf8Step (a :: b :: c :: t) = .err k := by
  simp only [loose3] at h
  split at h
  · rename_i hr
    simp only [Option.some.injEq] at h
    subst h
    have h1 : ¬ a < 0x80 := by omega
    have h2 : ¬ a < 0xE0 := by omega
    have h3 : a < 0xF0 := by omega
    have hb : isCont b = true := by simp [isCont]; omega
    have hc : isCont c = true := by simp [isCont]; omega
    simp only [utf8Step, if_neg h1, if_neg h2, if_pos h3, step3, hb, hc, Bool.not_true,
      Bool.false_eq_true, if_false]
    split
    · exact Or.inr ⟨_, rfl⟩
    · split
      · exact Or.inr ⟨_, rfl⟩
      · left; simp only [U8.char.injEq, and_true]; omega
  · cases h

/-- One round of the loop at a `loose3` triple: three bytes, `loose3`'s value. -/
theorem sp_round {a b c v : Nat} (f pos : Nat) (t out : List Nat)
    (hv : Bytes.Valid (a :: b :: c :: t)) (h : loose3 (a :: b :: c :: t) = some v) :
    exLoop false true (f + 1) pos (a :: b :: c :: t) out =
      exLoop false true f (pos + 3) t (out ++ [v]) := by
  rcases loose_step t h with hst | ⟨k, hst⟩
  · simp only [exLoop, hst, List.drop_succ_cons, List.drop_zero]
  · have hcnd := spCond_eq (a :: b :: c :: t) hv
    rw [h] at hcnd
    simp only [Option.isSome_some] at hcnd
    simp only [exLoop, hst, List.cons_ne_nil, and_false, if_false, Bool.false_eq_true,
      Bool.true_and, hcnd, if_true, List.drop_succ_cons, List.drop_zero]
    rw [show (a :: b :: c :: t).getD 0 0 = a from rfl, show (a :: b :: c :: t).getD 1 0 = b from rfl,
      show (a :: b :: c :: t).getD 2 0 = c from rfl, spVal_eq t hv h]

theorem sp_exact : ∀ (f pos : Nat) (rest out : List Nat), Bytes.Valid rest → rest.length < f →
    ∃ (ps : List (List Nat × Nat)) (r : List Nat), (∀ p ∈ ps, Piece p.1 p.2) ∧
      rest = (ps.map Prod.fst).flatten ++ r ∧ (∀ k, wfSeq (r.take k) = false) ∧ loose3 r = none ∧
      exLoop false true f pos rest out =
        some (match bad8 true r with
          | none => .ok (out ++ ps.map Prod.snd)
          | some (reason, _) => .decodeError (pos + rest.length - r.length) reason) := by
  intro f
  induction f with
  | zero => intros; omega
  | succ f ih =>
    intro pos rest out hv hf
    cases hl : loose3 rest with
    | some v =>
      obtain ⟨a, b, c, t, rfl⟩ := loose3_shape hl
      obtain ⟨ps, r, hps, hsr, hno, hlr, heq⟩ :=
        ih (pos + 3) t (out ++ [v]) (fun x hx => hv x (by simp [hx])) (by simp at hf; omega)
      refine ⟨([a, b, c], v) :: ps, r, ?_, ?_, hno, hlr, ?_⟩
      · intro p hp
        rcases List.mem_cons.1 hp with rfl | hp
        · exact Or.inr ⟨rfl, by rw [loose3_take t]; exact hl⟩
        · exact hps p hp
      · simp [hsr]
      · rw [sp_round f pos t out hv hl, heq]
        cases bad8 true r with
        | none => simp
        | some p =>
          obtain ⟨reason, _⟩ := p
          simp only [List.length_cons, Option.some.injEq, ExRes.decodeError.injEq, and_true]
          omega
    | none =>
      have hcnd := spCond_eq rest hv
      rw [hl] at hcnd
      simp only [Option.isSome_none] at hcnd
      cases rest with
      | nil =>
        refine ⟨[], [], by simp, by simp, fun k => by simp [wfSeq, table37], hl, ?_⟩
        simp [exLoop, utf8Step, bad8]
      | cons b0 tl =>
        cases hst : utf8Step (b0 :: tl) with
        | char c n =>
          obtain ⟨⟨hc1, hc2⟩, htk⟩ := step_char_spec hv hst
          obtain ⟨n1, n2⟩ := step_char_len hst
          obtain ⟨ps, r, hps, hsr, hno, hlr, heq⟩ := ih (pos + n) ((b0 :: tl).drop n) (out ++ [c])
            (fun x hx => hv x (List.mem_of_mem_drop hx)) (by simp at hf ⊢; omega)
          refine ⟨((b0 :: tl).take n, c) :: ps, r, ?_, ?_, hno, hlr, ?_⟩
          · intro p hp
            rcases List.mem_cons.1 hp with rfl | hp
            · exact Or.inl ⟨htk, hc1, hc2⟩
            · exact hps p hp
          · simp only [List.map_cons, List.flatten_cons, List.append_assoc, ← hsr,
              List.take_append_drop]
          · simp only [exLoop, hst]
            rw [heq]
            cases bad8 true r with
            | none => simp
            | some p =>
              obtain ⟨reason, _⟩ := p
              simp only [List.length_drop, Option.some.injEq, ExRes.decodeError.injEq, and_true]
              omega
        | stop =>
          have hms := step_stop_spec hv (by simp) hst
          refine ⟨[], b0 :: tl, by simp, by simp,
            step_noseq (fun c n h => by rw [hst] at h; cases h), hl, ?_⟩
          rw [bad8_stop hms (by simp)]
          simp only [exLoop, hst, Bool.true_and]; rw [hcnd]; simp [exReason]
        | err k =>
          have hns := step_noseq (r := b0 :: tl) (fun c n h => by rw [hst] at h; cases h)
          refine ⟨[], b0 :: tl, by simp, by simp, hns, hl, ?_⟩
          rcases step_err_spec hv hst with ⟨rfl, hms⟩ | ⟨hk2, hms, hkl⟩
          · rw [bad8_start hms (by simp)]
            simp only [exLoop, hst, Bool.true_and]; rw [hcnd]; simp [exReason]
          · rw [bad8_cont (by omega) (by omega)]
            obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
            simp only [exLoop, hst, Bool.true_and]; rw [hcnd]; simp [exReason]

/-- `_Py_DecodeUTF8Ex(s, size, ..., _Py_ERROR_SURROGATEPASS)`, :5469-5574, for every byte string
within the size limit (above it, -1: `PyDecodeUtf8ExSpec`):
* the input splits as `pieces ++ rest`, each piece either the Table 3-6 encoding of a scalar value
  or three bytes `E0..EF 80..BF 80..BF` (`loose3`), and `rest` starts with neither (no prefix of
  it is a Table 3-7 sequence and `loose3 rest = none`), which fixes the split (pieces are read
  left to right and at most one kind can start at a byte, with the same value when both do);
* the result is the pieces' values when `rest` is empty, and otherwise -2 with `*wlen` the byte
  offset of `rest` and `*reason` what Table 3-7 says there;
* in particular every three-byte input `x0 x1 x2` with `x0` in E0..EF and `x1`, `x2` in 80..BF
  decodes to the one code point `(x0 - 0xE0) * 4096 + (x1 - 0x80) * 64 + (x2 - 0x80)`: the
  well-formed sequences, the encoded surrogates `ED A0..BF xx` and the overlong `E0 80..9F xx`
  alike. -/
def Utf8ExSurrogatepassSpec : Prop :=
  (∀ b : Bytes, Bytes.Valid b → b.length ≤ pySsizeMax / 4 - 1 →
    ∃ (ps : List (List Nat × Nat)) (rest : List Nat), (∀ p ∈ ps, Piece p.1 p.2) ∧
      b = (ps.map Prod.fst).flatten ++ rest ∧ (∀ k, wfSeq (rest.take k) = false) ∧
      loose3 rest = none ∧
      pyDecodeUtf8Ex b .surrogatepass = some (match bad8 true rest with
        | none => .ok (ps.map Prod.snd)
        | some (reason, _) => .decodeError (b.length - rest.length) reason)) ∧
  (∀ x0 x1 x2 : Nat, 0xE0 ≤ x0 → x0 ≤ 0xEF → 0x80 ≤ x1 → x1 ≤ 0xBF → 0x80 ≤ x2 → x2 ≤ 0xBF →
    pyDecodeUtf8Ex [x0, x1, x2] .surrogatepass =
      some (.ok [(x0 - 0xE0) * 4096 + (x1 - 0x80) * 64 + (x2 - 0x80)]))

theorem utf8ExSurrogatepassSpec_proven : Utf8ExSurrogatepassSpec := by
  refine ⟨fun b hv hsmall => ?_, fun x0 x1 x2 h0 h0' h1 h1' h2 h2' => ?_⟩
  · obtain ⟨ps, r, hps, hsr, hno, hlr, heq⟩ := sp_exact (b.length + 1) 0 b [] hv (by omega)
    refine ⟨ps, r, hps, hsr, hno, hlr, ?_⟩
    simp only [pyDecodeUtf8Ex, Nat.not_lt.2 hsmall, if_false, heq, Nat.zero_add, List.nil_append]
  · have hl : loose3 [x0, x1, x2] = some ((x0 - 0xE0) * 4096 + (x1 - 0x80) * 64 + (x2 - 0x80)) := by
      simp only [loose3]; rw [if_pos (by omega)]
    have hv : Bytes.Valid [x0, x1, x2] := by intro x hx; simp at hx; omega
    have hsz : ¬ pySsizeMax / 4 - 1 < [x0, x1, x2].length := by simp [pySsizeMax]
    simp only [pyDecodeUtf8Ex]
    rw [if_neg hsz]
    show exLoop false true (3 + 1) 0 [x0, x1, x2] [] = _
    rw [sp_round 3 0 [] [] hv hl]
    simp [exLoop, utf8Step]

end PyLean.UnicodeObj.Utf8Ex

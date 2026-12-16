import PyLean.UnicodeObj.FormatPercentOut
import PyLean.BytesObj.Bytes.Format

/-!
`str %` and `bytes %` lay out a number's field the same way: the field writer of
`_PyBytes_FormatEx` (Objects/bytesobject.c:1041-1123, modelled in `BytesObj.Bytes.Format`) and
`unicode_format_arg_output` (Objects/unicode_format.c:820-969) are separate C code, and both write
`docOutput` for every converted number, flag set and width.
-/

namespace PyLean.UnicodeObj

open PyLean

/-- The flags of `bytes %`. -/
def FFlags.toBytes (fl : FFlags) : BytesObj.Bytes.Fl := ⟨fl.ljust, fl.sign, fl.blank, fl.alt, fl.zero⟩

/-- The field `bytes %` writes for a number's text `s` (`isNum`, `fill` `'0'` with `0`),
bytesobject.c:1041-1123, as `writeField` computes it. -/
def bytesNumField (fl : FFlags) (c : Nat) (width : Int) (s : Str) : List Nat :=
  let (sign, pbuf, len) := BytesObj.Bytes.signStep true fl.toBytes s s.length
  BytesObj.Bytes.fieldWrites fl.toBytes c (if fl.zero then 48 else 32) sign
    (if width < len then len else width) len pbuf

/-- For every converted number `s` (any conversion but `s r a`), flag set and width the parser
leaves, `bytes %` writes the same field as `str %`, which is `docOutput`. -/
def PercentFieldStrBytes : Prop :=
  ∀ (fl : FFlags) (c : Nat) (width : Int) (s : Str), -1 ≤ width →
    ¬(c = 115 ∨ c = 114 ∨ c = 97) → AltMarked { ch := c, flags := fl, width := width } true s →
    bytesNumField fl c width s = docOutput { ch := c, flags := fl, width := width } true s ∧
    bytesNumField fl c width s = formatArgOutput { ch := c, flags := fl, width := width } true s

set_option maxHeartbeats 1000000 in
theorem fieldWrites_closed (fl : BytesObj.Bytes.Fl) (c : Int) (fill sign : Nat) (width len : Int)
    (pbuf core : List Nat) (hfill : fill = 32 ∨ fill = 48) (hw : len ≤ width)
    (hp : pbuf = (if BytesObj.Bytes.hasPrefix fl c then [48, c.toNat] else []) ++ core)
    (hlen : len = ((if BytesObj.Bytes.hasPrefix fl c then 2 else 0) + core.length : Nat)) :
    BytesObj.Bytes.fieldWrites fl c fill sign width len pbuf =
      let sgl : List Nat := if sign ≠ 0 then [sign] else []
      let pre : List Nat := if BytesObj.Bytes.hasPrefix fl c then [48, c.toNat] else []
      let pad := (width - ((sgl.length + pre.length + core.length : Nat) : Int)).toNat
      if fl.ljust then sgl ++ pre ++ core ++ List.replicate pad 32
      else if fill ≠ 32 then sgl ++ pre ++ List.replicate pad fill ++ core
      else List.replicate pad 32 ++ sgl ++ pre ++ core := by
  unfold BytesObj.Bytes.fieldWrites
  subst hp
  cases hd : BytesObj.Bytes.hasPrefix fl c
  · simp only [hd, Bool.false_eq_true, ite_false, List.nil_append, false_and, and_false] at hlen ⊢
    subst hlen
    rcases hfill with rfl | rfl <;> by_cases hs : sign = 0 <;> cases hl : fl.ljust <;>
      simp only [hl, hs, List.length_nil, List.length_cons, List.nil_append, List.append_nil,
        Bool.false_eq_true, Bool.not_true, Bool.not_false, ne_eq, not_true_eq_false,
        not_false_eq_true, false_and, and_false, true_and, and_true, ite_false, ite_true,
        List.take_length, List.take_of_length_le, Int.toNat_natCast] <;>
      (repeat' split) <;> (try simp_all) <;> (try omega)
  · simp only [hd, ite_true, List.cons_append, List.nil_append] at hlen ⊢
    subst hlen
    rcases hfill with rfl | rfl <;> by_cases hs : sign = 0 <;> cases hl : fl.ljust <;>
      simp only [hl, hs, List.length_nil, List.length_cons, List.nil_append, List.append_nil,
        Bool.false_eq_true, Bool.not_true, Bool.not_false, ne_eq, not_true_eq_false,
        not_false_eq_true, false_and, and_false, true_and, and_true, ite_false, ite_true,
        List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
        List.cons_append, List.nil_append] <;>
      (repeat' split) <;> (try simp_all) <;> (try omega)
    all_goals
      have e1 : ((2 : Int) + core.length - 2).toNat = core.length := by omega
      have e2 : width - 2 - (2 + (core.length : Int) - 2) = width - (2 + core.length) := by omega
      simp only [e1, e2, List.take_length]
    all_goals (try (rw [show (width - (2 + (core.length : Int))).toNat = 0 by omega]; simp))
    all_goals (try (rw [show (width - (3 + (core.length : Int))).toNat = 0 by omega]; simp))
    all_goals
      have e3 : (width - 1 - 2 - (2 + (core.length : Int) - 2)).toNat =
        (width - (3 + (core.length : Int))).toNat := by omega
      rw [e3]

theorem hasPrefix_eq (fl : FFlags) (c : Nat) (w : Int) :
    BytesObj.Bytes.hasPrefix fl.toBytes (c : Int) = docHasAlt { ch := c, flags := fl, width := w } := by
  unfold BytesObj.Bytes.hasPrefix docHasAlt FFlags.toBytes
  simp only
  cases fl.alt
  · rfl
  · simp only [Bool.true_and]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, beq_iff_eq]
    constructor <;> intro h <;> omega

theorem pad_max (w len tot : Int) (h : len ≤ tot) :
    ((if w < len then len else w) - tot).toNat = (w - tot).toNat := by
  split <;> omega

/-- The bytes field once its sign is the documented one. -/
theorem bytes_doc (fl : FFlags) (c : Nat) (width : Int) (s : Str) (sign : Nat) (sg rest : Str)
    (hsplit : docSignSplit fl true (docBody { ch := c, flags := fl, width := width } s) = (sg, rest))
    (hsg : sg = if sign ≠ 0 then [sign] else [])
    (hstep : BytesObj.Bytes.signStep true fl.toBytes s s.length = (sign, rest, (rest.length : Int)))
    (ha : AltMarked { ch := c, flags := fl, width := width } true s) :
    bytesNumField fl c width s = docOutput { ch := c, flags := fl, width := width } true s := by
  have hfill : (if fl.zero then 48 else 32) = 32 ∨ (if fl.zero then 48 else 32) = 48 := by
    split <;> simp
  have hz : ((if fl.zero then 48 else 32) ≠ 32) ↔ (true = true ∧ fl.zero = true) := by
    cases fl.zero <;> simp
  unfold bytesNumField
  rw [hstep]
  dsimp only
  have hpre := hasPrefix_eq fl c width
  unfold docOutput
  rw [hsplit]
  cases hd : docHasAlt { ch := c, flags := fl, width := width }
  · rw [hd] at hpre
    rw [fieldWrites_closed fl.toBytes c _ sign _ rest.length rest rest hfill (by split <;> omega)
      (by simp [hpre]) (by simp [hpre])]
    simp only [hpre, Bool.false_eq_true, ite_false, List.length_nil, List.append_nil, Nat.add_zero,
      Nat.zero_add, List.nil_append]
    subst hsg
    rw [pad_max _ _ _ (by split <;> simp <;> omega)]
    have hlj : fl.toBytes.ljust = fl.ljust := rfl
    rw [hlj]
    cases fl.ljust <;> cases hz' : fl.zero <;> simp
  · rw [hd] at hpre
    obtain ⟨t, ht⟩ := ha hd
    rw [hsplit] at ht
    simp only at ht
    subst ht
    have hct : ((c : Int)).toNat = c := by simp
    rw [fieldWrites_closed fl.toBytes c _ sign _ (48 :: c :: t).length (48 :: c :: t) t hfill
      (by split <;> omega) (by simp [hpre, hct]) (by simp [hpre]; omega)]
    simp only [hpre, hct, ite_true, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
      List.drop_zero, List.length_cons, List.length_nil]
    subst hsg
    rw [pad_max _ _ _ (by split <;> simp <;> omega)]
    have hlj : fl.toBytes.ljust = fl.ljust := rfl
    rw [hlj]
    cases fl.ljust <;> cases hz' : fl.zero <;> simp

theorem percentFieldStrBytes_proven : PercentFieldStrBytes := by
  intro fl c width s hw hc ha
  have hdoc : bytesNumField fl c width s = docOutput { ch := c, flags := fl, width := width } true s := by
    have hb : docBody { ch := c, flags := fl, width := width } s = s := by
      unfold docBody; rw [if_neg (by simp only; omega)]
    cases s with
    | nil =>
      apply bytes_doc fl c width [] (if fl.sign then 43 else if fl.blank then 32 else 0)
        (if fl.sign then [43] else if fl.blank then [32] else []) [] _ _ _ ha
      · rw [hb]; simp [docSignSplit]
      · cases fl.sign <;> cases fl.blank <;> simp
      · simp only [BytesObj.Bytes.signStep, FFlags.toBytes, ite_true, List.length_nil]
        by_cases h1 : fl.sign = true <;> by_cases h2 : fl.blank = true <;> simp [h1, h2]
    | cons x t =>
      by_cases h45 : x = 45
      · subst h45
        apply bytes_doc fl c width _ 45 [45] t _ (by simp) _ ha
        · rw [hb]; simp [docSignSplit]
        · simp only [BytesObj.Bytes.signStep, ite_true, List.length_cons]
          congr 2; omega
      · by_cases h43 : x = 43
        · subst h43
          apply bytes_doc fl c width _ 43 [43] t _ (by simp) _ ha
          · rw [hb]; simp [docSignSplit]
          · simp only [BytesObj.Bytes.signStep, ite_true, List.length_cons]
            congr 2; omega
        · apply bytes_doc fl c width _ (if fl.sign then 43 else if fl.blank then 32 else 0)
            (if fl.sign then [43] else if fl.blank then [32] else []) (x :: t) _ _ _ ha
          · rw [hb]; simp [docSignSplit, h45, h43]
          · cases fl.sign <;> cases fl.blank <;> simp
          · unfold BytesObj.Bytes.signStep
            simp only [ite_true]
            split
            · rename_i h; simp at h; omega
            · rename_i h; simp at h; omega
            · simp only [FFlags.toBytes]
              by_cases h1 : fl.sign = true <;> by_cases h2 : fl.blank = true <;> simp [h1, h2]
  refine ⟨hdoc, ?_⟩
  rw [hdoc, (output_text _ true s hw (by simp) (fun _ => hc) ha).1]

end PyLean.UnicodeObj

import PyLean.UnicodeObj.WriterCoreSucceed

/-!
`PyUnicodeWriter_WriteUCS4`, Objects/unicodeobject.c:2270-2330, CPython 3.15.2, over the private
writer of `WriterCore.lean` (every field of `_PyUnicodeWriter`), so that the `MemoryError` of
`_PyUnicodeWriter_Prepare` (:2307-2309) is part of the model: the deterministic checks inside
`_PyUnicodeWriter_PrepareInternal` (`length > PY_SSIZE_T_MAX - writer->pos`,
Objects/unicode_writer.c:173-176, and the size limits of `PyUnicode_New` and
`_PyUnicode_ResizeCompact`, unicodeobject.c:1325-1326 and :1100-1103) are written out, and every
allocation goes through the oracle `Alloc`, which may refuse any of them.

`str` is the caller's `const Py_UCS4 *` array. Its documented precondition
(Doc/c-api/unicode.rst:1903-1907, "*size* is a number of UCS4 characters") is that it holds `size`
units; C reads `str[0..size)` (:2304, :2314-2325) and a shorter array is read past its end, which is
undefined, so the theorem quantifies over arrays holding at least `size` units. The documentation
also calls a unit above U+10FFFF undefined behaviour (unicode.rst:1909-1910); what the release build
does with one is still defined C (`ucs4lib_find_max_char` gives 0x10FFFF and `memcpy` copies the
unit, gh-158445, :2301-2304), and that is what the model and the theorem state, without needing that
precondition.
-/

namespace PyLean.UnicodeObj.WCore

open PyLean PyLean.UnicodeObj

/-- `ucs4lib_find_max_char(str, str + size)`, Objects/stringlib/find_max_char.h:59-123 with
`STRINGLIB_SIZEOF_CHAR == 4` (unicodeobject.c:2304): 127, 255 or 65535 when every unit is below
128, 256 or 65536, and
`MAX_CHAR_UCS4` (0x10FFFF) as soon as one unit has a bit of `MASK_UCS2` set, whatever its value. -/
def ucs4FindMax (t : Str) : Nat := limitOf (maxCharOf t)

/-- The copy of unicodeobject.c:2312-2327 at `writer->pos`: through `writer->kind` and
`writer->data`, `_PyUnicode_CONVERT_BYTES` to `Py_UCS1` or `Py_UCS2` (a narrowing cast of each unit)
or `memcpy` of the units as they are; then `writer->pos += size` (:2327). A write past the buffer,
into a str that is not the writer's own, or through a `kind` that is not the buffer's is `ub`. -/
def putUCS4 (w : CW) (t : Str) : CW × Py Unit :=
  match w.buffer with
  | none => (w, .error ub)
  | some b =>
    if w.kind = kindOf b.maxv ∧ b.modifiable = true ∧ w.pos.toNat + t.length ≤ b.chars.length then
      let conv := if w.kind = 1 then t.map (· % 256) else if w.kind = 2 then t.map (· % 65536) else t
      let cs := b.chars.take w.pos.toNat ++ conv ++ b.chars.drop (w.pos.toNat + t.length)
      let nb : SObj := { b with chars := cs }
      ({ w with buffer := some nb, pos := w.pos + t.length }, .ok ())
    else (w, .error ub)

/-- `PyUnicodeWriter_WriteUCS4(writer, str, size)`, unicodeobject.c:2270-2330, release build (the
`Py_DEBUG` scan of :2287-2299 is not compiled). The result is the C `int`: 0, or -1 with the
exception. -/
def writeUCS4CW (A : Alloc) (w : CW) (s : Str) (size : Int) : CW × Py Int :=
  -- :2277-2281
  if size < 0 then (w, .error (.valueError "size must be positive"))
  -- :2283-2285
  else if size = 0 then (w, .ok 0)
  else
    let t := s.take size.toNat
    -- :2304
    let maxchar := ucs4FindMax t
    -- :2307-2309
    match prepareM (prepareInternalB update) A w size maxchar with
    | (w, .error e) => (w, .error e)
    | (w, .ok ()) =>
      -- :2312-2329
      match putUCS4 w t with
      | (w, .error e) => (w, .error e)
      | (w, .ok ()) => (w, .ok 0)

/-- **`PyUnicodeWriter_WriteUCS4`.** For every allocator outcome `A`, every reachable writer
(`Inv`, kept by every writer call, `run_spec`), every array `s` holding at least `size` units (the
documented precondition) and every `Py_ssize_t` size:
* a negative size is `ValueError('size must be positive')` and the writer is unchanged;
* size 0 returns 0 and changes nothing;
* when `size > PY_SSIZE_T_MAX - writer->pos` it is `MemoryError` with the writer unchanged (the
  check of `_PyUnicodeWriter_PrepareInternal`, unicode_writer.c:173-176, which the macro reaches
  because such a write cannot fit);
* otherwise it is `MemoryError` with the writer unchanged (a refused allocation or a size limit of
  `PyUnicode_New`/`_PyUnicode_ResizeCompact`), or it returns 0 having appended exactly the first
  `size` units, units above U+10FFFF included, with `maxchar` widened to the kind of their largest
  (`writer->maxchar` is what `Finish` gives the result), `pos` advanced by `size`;
* with an allocator that never fails and counts at most 2**58 (below `PyUnicode_New`'s limit with
  room for overallocation), it returns 0.
The hypotheses are the writer's invariant and the array length; nothing assumes success. -/
def WriteUCS4Core : Prop :=
  ∀ (A : Alloc) (w : CW) (s : Str) (size : Int), Inv w → size ≤ s.length →
    let r := writeUCS4CW A w s size
    let t := s.take size.toNat
    (size < 0 → r = (w, .error (.valueError "size must be positive"))) ∧
    (size = 0 → r = (w, .ok 0)) ∧
    (0 < size → size > ssizeMax - w.pos → r = (w, .error noMem)) ∧
    (0 < size → r = (w, .error noMem) ∨
      (r.2 = .ok 0 ∧ text r.1 = text w ++ t ∧ r.1.pos = w.pos + size ∧
        r.1.maxchar = max w.maxchar (limitOf (maxCharOf t)) ∧
        r.1.overallocate = w.overallocate ∧ r.1.readonly = false)) ∧
    (A = noFail → 0 < size → w.pos ≤ 2 ^ 58 → w.size ≤ 2 ^ 58 → w.minLength ≤ 2 ^ 58 →
      size ≤ 2 ^ 58 → r.2 = .ok 0)

theorem limitOf_valid (m : Nat) : limitOf m ≤ maxUnicode := (limitOf_lim m).le

/-- Every unit of `t` fits a kind-1 or kind-2 buffer whose limit is at least `limitOf (maxCharOf t)`. -/
theorem conv_id {t : Str} {v : Nat} (hv : limitOf (maxCharOf t) ≤ v) (k : Nat) (hk : k = kindOf v) :
    (if k = 1 then t.map (· % 256) else if k = 2 then t.map (· % 65536) else t) = t := by
  have hlim := limitOf_eq (maxCharOf t)
  have mem : ∀ c ∈ t, c ≤ maxCharOf t := fun c hc => le_maxCharOf hc
  unfold kindOf at hk
  by_cases h1 : k = 1
  · rw [if_pos h1]
    have : v < 256 := by split at hk <;> (try split at hk) <;> omega
    have hm : maxCharOf t < 256 := by
      rw [hlim] at hv; split at hv <;> (try split at hv) <;> (try split at hv) <;> omega
    conv => rhs; rw [← List.map_id t]
    apply List.map_congr_left
    intro c hc; have := mem c hc; simp only [id]; omega
  · rw [if_neg h1]
    by_cases h2 : k = 2
    · rw [if_pos h2]
      have : v < 65536 := by split at hk <;> (try split at hk) <;> omega
      have hm : maxCharOf t < 65536 := by
        rw [hlim] at hv; split at hv <;> (try split at hv) <;> (try split at hv) <;> omega
      conv => rhs; rw [← List.map_id t]
      apply List.map_congr_left
      intro c hc; have := mem c hc; simp only [id]; omega
    · rw [if_neg h2]

/-- After a successful `Prepare` for `t`, the copy succeeds and appends `t`. -/
theorem put_after {w w1 : CW} {t : Str} {n : Int} (hw : Inv w) (hm : MOK w w1 n (ucs4FindMax t))
    (hln : (t.length : Int) = n) (hne : t ≠ []) :
    ∃ w', putUCS4 w1 t = (w', .ok ()) ∧ text w' = text w ++ t ∧ w'.pos = w.pos + t.length ∧
      w'.maxchar = w1.maxchar ∧ w'.overallocate = w1.overallocate ∧ w'.readonly = w1.readonly := by
  have hpos : (0 : Int) < n := by have := List.length_pos_iff.2 hne; omega
  obtain ⟨hr, hroom, hmx⟩ := hm.ready hpos
  have hp := hw.pos
  rcases hm.inv.buf with ⟨_, hp0, hs0, _⟩ | ⟨b, hb, hbok, hmxb, ⟨hr', _⟩ | ⟨_, hk, hsz, hpl, ho⟩⟩
  · rw [hm.pos] at hp0; omega
  · rw [hr] at hr'; cases hr'
  · have hpw : w1.pos = w.pos := hm.pos
    have hf : b.origin = .fresh := by
      rcases ho with ho | ho
      · exact ho
      · rw [ho] at hsz; simp at hsz; omega
    have hl : w1.pos.toNat + t.length ≤ b.chars.length := by omega
    have hv : limitOf (maxCharOf t) ≤ b.maxv := by
      rw [← hmxb, hmx]; unfold ucs4FindMax; rw [limitOf_limitOf]; omega
    have hmod : b.modifiable = true := by unfold SObj.modifiable; rw [hf]; rfl
    unfold putUCS4
    rw [hb]
    dsimp only
    rw [if_pos ⟨hk, hmod, hl⟩, conv_id hv w1.kind hk]
    refine ⟨_, rfl, ?_, by simp only; omega, rfl, rfl, rfl⟩
    rw [← hm.text, text_some hb]
    simp only [text]
    have : (w1.pos + (t.length : Int)).toNat = w1.pos.toNat + t.length := by omega
    rw [this, take_store _ _ _ hl]

theorem writeUCS4Core_proven : WriteUCS4Core := by
  intro A w s size hw hsz
  dsimp only
  have hp := hw.pos
  refine ⟨fun h => by simp [writeUCS4CW, h], fun h => by simp [writeUCS4CW, h], ?_, ?_, ?_⟩
  · intro h0 hov
    have hsz' : ¬ (ucs4FindMax (s.take size.toNat) ≤ w.maxchar ∧ size ≤ w.size - w.pos) := by
      have := hw.size_le; omega
    simp only [writeUCS4CW, if_neg (show ¬ size < 0 by omega), if_neg (show ¬ size = 0 by omega),
      prepareM, if_neg hsz', prep_overflow A w hov]
  · intro h0
    have hlen : ((s.take size.toNat).length : Int) = size := by simp; omega
    have hne : s.take size.toNat ≠ [] := by
      intro h; rw [h] at hlen; simp at hlen; omega
    have hpm := prepM_spec A hw (length := size) (maxchar := ucs4FindMax (s.take size.toNat))
      (by omega) (limitOf_valid _)
    simp only [writeUCS4CW, if_neg (show ¬ size < 0 by omega), if_neg (show ¬ size = 0 by omega)]
    rcases hpm with ⟨hok, hm⟩ | he
    · generalize hP : prepareM (prepareInternalB update) A w size (ucs4FindMax (s.take size.toNat)) = P
        at hok hm
      obtain ⟨w1, r1⟩ := P
      simp only at hok hm; subst hok
      obtain ⟨w', hput, ht, hpos', hmx', hov', hro'⟩ := put_after hw hm hlen hne
      dsimp only; rw [hput]
      right
      obtain ⟨hr1, _, hmx1⟩ := hm.ready h0
      refine ⟨rfl, ht, by rw [hpos', hlen], ?_, by rw [hov', hm.over], by rw [hro', hr1]⟩
      rw [hmx', hmx1]; unfold ucs4FindMax; rw [limitOf_limitOf]
    · rw [he]; left; rfl
  · intro hA h0 h1 h2 h3 h4
    subst hA
    have hpm := prepM_spec noFail hw (length := size) (maxchar := ucs4FindMax (s.take size.toNat))
      (by omega) (limitOf_valid _)
    have hnf := prepM_noFail hw (m := ucs4FindMax (s.take size.toNat)) (by omega) h4 ⟨h1, h2, h3⟩
    have hlen : ((s.take size.toNat).length : Int) = size := by simp; omega
    have hne : s.take size.toNat ≠ [] := by
      intro h; rw [h] at hlen; simp at hlen; omega
    simp only [writeUCS4CW, if_neg (show ¬ size < 0 by omega), if_neg (show ¬ size = 0 by omega)]
    rcases hpm with ⟨hok, hm⟩ | he
    · generalize hP : prepareM (prepareInternalB update) noFail w size
        (ucs4FindMax (s.take size.toNat)) = P at hok hm
      obtain ⟨w1, r1⟩ := P
      simp only at hok hm; subst hok
      obtain ⟨w', hput, _⟩ := put_after hw hm hlen hne
      dsimp only; rw [hput]
    · rw [he] at hnf; exact absurd rfl hnf

/-- The first reading of this row (entry `unicodeobj-capiw-writeucs4-exact` before review
e5268635): for every size >= 0 the call returns 0. It is false: `_PyUnicodeWriter_Prepare` can fail.
Not registered; kept so the reading is on record. -/
def WriteUCS4FirstReading : Prop :=
  ∀ (A : Alloc) (w : CW) (s : Str) (size : Int), Inv w → 0 ≤ size → size ≤ s.length →
    (writeUCS4CW A w s size).2 = .ok 0

/-- An allocator that refuses everything: `PyUnicodeWriter_WriteUCS4` of one unit into a fresh
writer is `MemoryError`. -/
theorem writeUCS4_firstReading_false : ¬ WriteUCS4FirstReading := by
  intro h
  have := h (fun _ => true) init [65] 1 inv_init (by decide) (by decide)
  revert this
  simp [writeUCS4CW, prepareM, prepareInternalB, init, pyNew, ucs4FindMax, limitOf, kindOfMax,
    capOf, maxCharOf, atLeastMin, overalloc, ssizeMax]
  decide

end PyLean.UnicodeObj.WCore

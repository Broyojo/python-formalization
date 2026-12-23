import PyLean.UnicodeObj.CapiWide
import PyLean.UnicodeObj.ObjectWriterProps

/-!
Whole-body properties of `CapiWide` (Objects/unicodeobject.c, CPython 3.15.2): for every input,
what each function returns, in the source's order of checks, and what it writes.
-/

namespace PyLean.UnicodeObj.CapiWide

open PyLean PyLean.UnicodeObj PyLean.UnicodeObj.CapiNew

/-! ## Lemmas -/

theorem latin1_obj (c : Nat) (hc : c < 256) :
    (getLatin1Char c).obj = (canonicalKind [c], [c]) := by
  unfold getLatin1Char latin1Chr canonicalKind kindOfMax
  have hm : maxCharOf [c] = c := by simp [maxCharOf]
  rw [hm]
  by_cases h : c < 128
  · simp [h, L1Slot.obj]
  · simp only [h, ↓reduceIte, L1Slot.obj, hc, Prod.mk.injEq, true_and]
    simp only [List.cons.injEq, and_true]
    omega

theorem fits_one (k : Kind) : fits k 1 = true := by
  cases k <;> decide

theorem len_pos_of_ne {t : Str} (h : t ≠ []) : 0 < t.length := by
  cases t with
  | nil => exact absurd rfl h
  | cons _ _ => simp

theorem prefix_getD {t buf : Str} (hp : t <+: buf) (h : t ≠ []) : t.getD 0 0 = buf.getD 0 0 := by
  obtain ⟨r, rfl⟩ := hp
  cases t with
  | nil => exact absurd rfl h
  | cons x xs => rfl

/-- `PyUnicode_FromWideChar` after the size is fixed, when `n` is the number of units read. -/
theorem afterSize_eq (buf t : Str) (n : Int) (ok : Bool) (hn : n = t.length) (hp : t <+: buf) :
    fromWideAfterSize buf n t ok =
      if t = [] then .ok ([], .ascii)
      else match t.find? (· > maxUnicode) with
        | some c => .error (wideError c)
        | none =>
          if ok = false ∧ (2 ≤ t.length ∨ 256 ≤ maxCharOf t) then .error memoryError
          else unitsSpec t := by
  unfold fromWideAfterSize
  by_cases ht : t = []
  · subst ht; simp at hn; simp [hn]
  have hlen := len_pos_of_ne ht
  have hn0 : ¬ n = 0 := by omega
  rw [if_neg hn0, if_neg ht]
  have hg := prefix_getD hp ht
  by_cases h1 : n = 1 ∧ buf.getD 0 0 < 256
  · rw [if_pos h1]
    obtain ⟨c, rfl⟩ : ∃ c, t = [c] := ⟨t.getD 0 0, single_eq t (by omega)⟩
    simp only [List.getD_cons_zero] at hg
    rw [← hg] at h1 ⊢
    rw [latin1_obj c h1.2]
    have hf : [c].find? (· > maxUnicode) = none := by
      simp only [List.find?_cons, List.find?_nil]
      have : ¬ c > maxUnicode := by unfold maxUnicode; omega
      simp [this]
    rw [hf]
    have hm : maxCharOf [c] = c := by simp [maxCharOf]
    simp only [hm, List.length_singleton]
    rw [if_neg (by omega)]
    unfold unitsSpec
    simp
  rw [if_neg h1]
  rw [findMax_spec t 0 (by simp [maxUnicode])]
  cases hf : t.find? (· > maxUnicode) with
  | some c => rfl
  | none =>
    simp only
    have hv : ∀ c ∈ t, c ≤ maxUnicode := by
      intro c hc
      have := List.find?_eq_none.1 hf c hc
      simp only [decide_eq_true_eq] at this
      omega
    have hmv : maxCharOf t ≤ maxUnicode := mco_le hv
    rw [foldl_is_maxChar, pyNew_pos n _ ok (by omega) hmv]
    have hbig : 2 ≤ t.length ∨ 256 ≤ maxCharOf t := by
      by_cases hl : t.length = 1
      · right
        obtain ⟨c, rfl⟩ : ∃ c, t = [c] := ⟨t.getD 0 0, single_eq t hl⟩
        simp only [List.getD_cons_zero] at hg
        have hm : maxCharOf [c] = c := by simp [maxCharOf]
        rw [hm]
        have : ¬ buf.getD 0 0 < 256 := fun h => h1 ⟨by simp at hn; omega, h⟩
        omega
      · left; omega
    have hwr : writeWidechar (kindOfMax (maxCharOf t)) t = t := by
      unfold writeWidechar
      have hk := (rfl : canonicalKind t = kindOfMax (maxCharOf t))
      split
      · next he =>
        have : maxCharOf t < 256 := by
          unfold kindOfMax at he; split at he <;> (try split at he) <;> (try split at he) <;> simp_all <;> omega
        exact map_mod_id t 256 (fun c hc => Nat.lt_of_le_of_lt (le_mco hc) this)
      · next he =>
        have : maxCharOf t < 256 := by
          unfold kindOfMax at he; split at he <;> (try split at he) <;> (try split at he) <;> simp_all <;> omega
        exact map_mod_id t 256 (fun c hc => Nat.lt_of_le_of_lt (le_mco hc) this)
      · next he =>
        have : maxCharOf t < 65536 := by
          unfold kindOfMax at he; split at he <;> (try split at he) <;> (try split at he) <;> simp_all <;> omega
        exact map_mod_id t 65536 (fun c hc => Nat.lt_of_le_of_lt (le_mco hc) this)
      · rfl
    cases ok with
    | false => simp [hbig]
    | true =>
      simp only [Bool.true_eq_false, false_and, ↓reduceIte, and_true]
      unfold unitsSpec canonicalKind
      by_cases hfit : fits (kindOfMax (maxCharOf t)) n = true
      · rw [if_pos hfit]
        have : ¬ (2 ≤ t.length ∧ fits (kindOfMax (maxCharOf t)) t.length = false) := by
          rw [← hn]; simp [hfit]
        rw [if_neg this]
        simp only [hwr]
      · rw [if_neg hfit]
        have hl2 : 2 ≤ t.length := by
          by_cases hl : t.length = 1
          · exfalso; apply hfit; rw [hn, hl]; exact fits_one _
          · omega
        have : 2 ≤ t.length ∧ fits (kindOfMax (maxCharOf t)) t.length = false := by
          rw [← hn]; simp only [Bool.not_eq_true] at hfit; exact ⟨hl2, hfit⟩
        rw [if_pos this]

/-! ## `PyUnicode_FromWideChar` -/

/-- `PyUnicode_FromWideChar(u, size)`, for every buffer or `NULL`, every `Py_ssize_t` size and both
outcomes of `PyObject_Malloc`: `NULL` with a size other than 0 is `PyErr_BadInternalCall`
(:1921), checked first; a size below -1 is `PyUnicode_New`'s `SystemError('Negative size passed to
PyUnicode_New')` (only -1 means `wcslen`); otherwise, of the units read (the first `size`, or those
before the first 0 for -1): none is the empty string; the first unit above U+10FFFF, which
includes every negative `wchar_t`, raises `ValueError('character U+%x is not in range [U+0000;
U+10ffff]')` (`find_maxchar_surrogates`, :1612-1635), before any allocation; else the units
themselves in their canonical kind (`unitsSpec`, the result `PyUnicode_FromKindAndData` gives for
valid UCS-4), with `MemoryError` when the allocation fails (never for one Latin-1 unit, which is
the static singleton). Hypothesis (documented precondition: a buffer of the given size): for
`size >= 0`, the buffer holds at least `size` units. A buffer for `size = -1` is read up to its
first 0, as `wcslen` does. -/
def FromWideCharExact : Prop :=
  ∀ (u : Option Str) (size : Int) (mallocOk : Bool),
    (0 ≤ size → size ≤ (u.getD []).length) →
    fromWideChar u size mallocOk =
      if u.isNone ∧ size ≠ 0 then .error (badCallAt 1921)
      else if size < -1 then .error negSizeErr
      else
        let t := wideUnits (u.getD []) size
        if t = [] then .ok ([], .ascii)
        else match t.find? (· > maxUnicode) with
          | some c => .error (wideError c)
          | none =>
            if mallocOk = false ∧ (2 ≤ t.length ∨ 256 ≤ maxCharOf t) then .error memoryError
            else unitsSpec t

theorem fromWideCharExact_proven : FromWideCharExact := by
  intro u size ok hbuf
  unfold fromWideChar
  by_cases hb : u.isNone ∧ size ≠ 0
  · rw [if_pos hb, if_pos hb]
  rw [if_neg hb, if_neg hb]
  simp only
  by_cases hneg : size < -1
  · rw [if_pos hneg]
    have h1 : size ≠ -1 := by omega
    unfold fromWideAfterSize wideUnits
    simp only [h1, ↓reduceIte]
    have h0 : ¬ size = 0 := by omega
    have h1' : ¬ (size = 1 ∧ (u.getD []).getD 0 0 < 256) := by omega
    rw [if_neg h0, if_neg h1']
    have : size.toNat = 0 := by omega
    rw [this, List.take_zero]
    simp only [findMaxcharSurrogates]
    rw [newExact_proven]
    simp only [h0, ↓reduceIte, if_neg (by unfold maxUnicode; omega : ¬ (0 : Nat) > maxUnicode),
      if_pos (by omega : size < 0)]
  rw [if_neg hneg]
  by_cases hm1 : size = -1
  · subst hm1
    simp only [wideUnits, ↓reduceIte]
    rw [afterSize_eq (u.getD []) ((u.getD []).takeWhile (· ≠ 0)) _ ok rfl (List.takeWhile_prefix _)]
  · simp only [hm1, ↓reduceIte]
    have hs0 : 0 ≤ size := by omega
    have hl : (List.take size.toNat (u.getD [])).length = size.toNat := by
      have := hbuf hs0
      simp only [List.length_take]
      omega
    simp only [wideUnits, hm1, ↓reduceIte]
    rw [afterSize_eq (u.getD []) (List.take size.toNat (u.getD [])) _ ok (by rw [hl]; omega)
      (List.take_prefix _ _)]

/-! ## `PyUnicode_AsWideChar` -/

theorem take_data_all (o : UObj) : (dataOf o).take (o.units.length + 1) = o.units ++ [0] := by
  unfold dataOf
  exact List.take_of_length_le (by simp)

theorem take_data_le (o : UObj) (n : Nat) (h : n ≤ o.units.length) :
    (dataOf o).take n = o.units.take n := by
  unfold dataOf
  rw [List.take_append_of_le_length h]

theorem copy_eq (o : UObj) (w : List Nat) (size : Int) :
    copyAsWidechar o w size =
      if size < 0 ∨ size > w.length then none
      else some ((dataOf o).take size.toNat ++ w.drop size.toNat) := by
  unfold copyAsWidechar
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

/-- `PyUnicode_AsWideChar(unicode, w, size)`, for every object or `NULL`, every buffer or `NULL`
and every `Py_ssize_t` size: `NULL` is `PyErr_BadInternalCall` (:3305), a non-`str` is
`TypeError('bad argument type for built-in operation')`, both returning -1 with the buffer
untouched; with no buffer, the length plus one (the NUL), whatever `size` is; with a buffer and
`size` greater than the length, the characters and their NUL are written and the length returned;
otherwise exactly `size` characters are written, with no NUL, and `size` is returned; a negative
`size` with a buffer, or a buffer smaller than what is written, is undefined behaviour (`none`):
the copy loops `for (; size--; )` and `memcpy(w, data, size * 4)` run off the buffer. No
hypothesis. -/
def AsWideCharExact : Prop :=
  ∀ (a : Option CArg) (w : Option (List Nat)) (size : Int),
    asWideChar a w size =
      match a, w with
      | none, _ => some ⟨.error (badCallAt 3305), w.getD []⟩
      | some (.other _), _ => some ⟨.error badArgument, w.getD []⟩
      | some (.str o), none => some ⟨.ok (o.units.length + 1), []⟩
      | some (.str o), some b =>
        if size > o.units.length then
          if o.units.length + 1 > b.length then none
          else some ⟨.ok o.units.length, o.units ++ [0] ++ b.drop (o.units.length + 1)⟩
        else if size < 0 ∨ size > b.length then none
        else some ⟨.ok size, o.units.take size.toNat ++ b.drop size.toNat⟩

theorem asWideCharExact_proven : AsWideCharExact := by
  intro a w size
  cases a with
  | none => rfl
  | some a =>
    cases a with
    | other _ => rfl
    | str o =>
      cases w with
      | none => rfl
      | some b =>
        simp only [asWideChar, getWidecharSize]
        by_cases hs : size > (o.units.length : Int)
        · simp only [hs, ↓reduceIte]
          rw [copy_eq]
          have hn : ¬ ((o.units.length : Int) + 1 < 0) := by omega
          by_cases hb : o.units.length + 1 > b.length
          · have : (o.units.length : Int) + 1 > b.length := by omega
            simp [this, hb]
          · have : ¬ ((o.units.length : Int) + 1 > b.length) := by omega
            simp only [hn, this, or_self, ↓reduceIte, hb]
            have e : ((o.units.length : Int) + 1).toNat = o.units.length + 1 := by omega
            rw [e, take_data_all]
        · simp only [hs, ↓reduceIte]
          rw [copy_eq]
          by_cases hu : size < 0 ∨ size > b.length
          · simp [hu]
          · simp only [hu, ↓reduceIte]
            rw [take_data_le o _ (by omega)]


/-- The documentation's promise read over every size: with a buffer of at least `size` units,
`PyUnicode_AsWideChar` returns -1 with an exception or the number of units it copied. Refuted: a
negative `size` with a buffer is undefined behaviour (`PyUnicode_AsWideChar('abc', buf, -1)`
crashes on 3.15.2 and main), where `PyUnicode_AsUCS4` refuses a negative `targetsize` with
`SystemError` (:2557-2560). -/
def AsWideCharDefined : Prop :=
  ∀ (o : UObj) (b : List Nat) (size : Int), size ≤ b.length →
    (asWideChar (some (.str o)) (some b) size).isSome

theorem asWideCharDefined_refuted : ¬ AsWideCharDefined := by
  intro h
  have := h { kind := .ascii, units := [97, 98, 99] } (List.replicate 8 0) (-1) (by decide)
  revert this
  decide

/-! ## `PyUnicode_AsWideCharString` -/

theorem tw_len (u : List Nat) : ((u ++ [0]).takeWhile (· ≠ 0)).length = u.length ↔ 0 ∉ u := by
  induction u with
  | nil => simp
  | cons x xs ih =>
    by_cases hx : x = 0
    · subst hx; simp
    · rw [List.cons_append, List.takeWhile_cons_of_pos (by simpa using hx), List.length_cons,
        List.length_cons, Nat.add_right_cancel_iff, ih]
      have hx' : (0 : Nat) ≠ x := fun h => hx h.symm
      simp [hx']

/-- `PyUnicode_AsWideCharString(unicode, size)`, for every object or `NULL`, both `size` pointer
states and both outcomes of `PyMem_Malloc`: `NULL` is `PyErr_BadInternalCall` (:3347), a non-`str`
`TypeError('bad argument type for built-in operation')`; `MemoryError` when `PyMem_New` refuses
`length + 1 > PY_SSIZE_T_MAX / 4` units or the allocation fails; otherwise a buffer of the
characters and a NUL, `*size` set to the length when `size` is given; with no `size`, a string
holding U+0000 is refused with `ValueError('embedded null character')` (`wcslen`, :3376-3381). No
hypothesis. -/
def AsWideCharStringExact : Prop :=
  ∀ (a : Option CArg) (psize mallocOk : Bool),
    asWideCharString a psize mallocOk =
      match a with
      | none => .error (badCallAt 3347)
      | some (.other _) => .error badArgument
      | some (.str o) =>
        if ((o.units.length + 1 : Nat) : Int) > ssizeMax / 4 ∨ mallocOk = false then
          .error memoryError
        else if psize then .ok (o.units ++ [0], some o.units.length)
        else if 0 ∈ o.units then .error (.valueError "embedded null character")
        else .ok (o.units ++ [0], none)

theorem asWideCharStringExact_proven : AsWideCharStringExact := by
  intro a psize ok
  cases a with
  | none => rfl
  | some a =>
    cases a with
    | other _ => rfl
    | str o =>
      simp only [asWideCharString, getWidecharSize]
      by_cases hm : ((o.units.length + 1 : Nat) : Int) > ssizeMax / 4 ∨ ok = false
      · simp only [hm, ↓reduceIte]
      simp only [hm, ↓reduceIte]
      rw [copy_eq, if_neg (by simp only [List.length_replicate]; omega)]
      have e2 : ∀ n : Nat, ((n : Int) + 1).toNat = n + 1 := fun n => by omega
      simp only [e2, take_data_all,
        List.length_replicate, List.drop_replicate, Nat.sub_self, List.replicate_zero,
        List.append_nil]
      cases psize with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases h0 : (0 : Nat) ∈ o.units
        · have : ((o.units ++ [0]).takeWhile (· ≠ 0)).length ≠ o.units.length :=
            fun h => (tw_len o.units).1 h h0
          simp only [ne_eq, decide_not] at this
          simp [this, h0]
        · have : ((o.units ++ [0]).takeWhile (· ≠ 0)).length = o.units.length := (tw_len o.units).2 h0
          simp only [ne_eq, decide_not] at this
          simp [this, h0]

/-! ## The converters -/

/-- `_PyUnicode_WideCharString_Converter(obj, ptr)`, for every argument and both outcomes of
`PyMem_Malloc`: the cleanup call (`obj` NULL) frees and clears `*p` and returns 1; a `str` gives
`*p` = its characters and a NUL and `Py_CLEANUP_SUPPORTED`, or returns 0 with `*p` = NULL and the
exception of `PyUnicode_AsWideCharString(obj, NULL)`: `MemoryError`, or `ValueError('embedded null
character')` for a string holding U+0000; anything else, `None` included, returns 0, leaves `*p`,
and raises `TypeError('argument must be str, not T')` with `T` the type's `tp_name` cut to whole
characters within 50 UTF-8 bytes (`%.50s`). No hypothesis. -/
def WcConverterExact : Prop :=
  ∀ (a : CvArg) (mallocOk : Bool),
    wcConverter a mallocOk =
      match a with
      | .null => ⟨1, none, .null⟩
      | .str o =>
        if ((o.units.length + 1 : Nat) : Int) > ssizeMax / 4 ∨ mallocOk = false then
          ⟨0, some memoryError, .null⟩
        else if 0 ∈ o.units then ⟨0, some (.valueError "embedded null character"), .null⟩
        else ⟨0x20000, none, .buf (o.units ++ [0])⟩
      | .none => ⟨0, some (.typeError "argument must be str, not NoneType"), .keep⟩
      | .other tp => ⟨0, some (.typeError s!"argument must be str, not {tpCutS 50 tp}"), .keep⟩

theorem cvStr_eq (o : UObj) (ok : Bool) :
    cvStr o ok =
      if ((o.units.length + 1 : Nat) : Int) > ssizeMax / 4 ∨ ok = false then
        ⟨0, some memoryError, .null⟩
      else if 0 ∈ o.units then ⟨0, some (.valueError "embedded null character"), .null⟩
      else ⟨0x20000, none, .buf (o.units ++ [0])⟩ := by
  unfold cvStr
  rw [asWideCharStringExact_proven]
  simp only
  by_cases hm : ((o.units.length + 1 : Nat) : Int) > ssizeMax / 4 ∨ ok = false
  · simp only [hm, ↓reduceIte]
  · simp only [hm, ↓reduceIte, Bool.false_eq_true]
    by_cases h0 : (0 : Nat) ∈ o.units
    · simp only [h0, ↓reduceIte]
    · simp only [h0, ↓reduceIte]; rfl

theorem wcConverterExact_proven : WcConverterExact := by
  intro a ok
  cases a with
  | null => rfl
  | none => rfl
  | str o => exact cvStr_eq o ok
  | other tp => rfl

/-- `_PyUnicode_WideCharString_Opt_Converter(obj, ptr)`, for every argument: as the converter
above, except that `None` sets `*p` to NULL and returns 1, and the `TypeError` reads `argument must
be str or None, not T`. No hypothesis. -/
def WcOptConverterExact : Prop :=
  ∀ (a : CvArg) (mallocOk : Bool),
    wcOptConverter a mallocOk =
      match a with
      | .null => ⟨1, none, .null⟩
      | .none => ⟨1, none, .null⟩
      | .str o =>
        if ((o.units.length + 1 : Nat) : Int) > ssizeMax / 4 ∨ mallocOk = false then
          ⟨0, some memoryError, .null⟩
        else if 0 ∈ o.units then ⟨0, some (.valueError "embedded null character"), .null⟩
        else ⟨0x20000, none, .buf (o.units ++ [0])⟩
      | .other tp =>
        ⟨0, some (.typeError s!"argument must be str or None, not {tpCutS 50 tp}"), .keep⟩

theorem wcOptConverterExact_proven : WcOptConverterExact := by
  intro a ok
  cases a with
  | null => rfl
  | none => rfl
  | str o => exact cvStr_eq o ok
  | other tp => rfl

end PyLean.UnicodeObj.CapiWide

import PyLean.UnicodeObj.CapiNewProps

/-!
Whole-body properties of `_PyUnicode_FromASCII`, `_PyUnicode_Copy`, `PyUnicode_FromObject`,
`_copy_characters`, `_PyUnicode_FastCopyCharacters`, `PyUnicode_CopyCharacters`, `as_ucs4`,
`PyUnicode_AsUCS4`, `PyUnicode_AsUCS4Copy`, `unicode_resize` and `PyUnicode_Resize` (`CapiNew`,
Objects/unicodeobject.c, CPython 3.15.2).
-/

namespace PyLean.UnicodeObj.CapiNew

open PyLean PyLean.UnicodeObj

/-! ## `_PyUnicode_FromASCII` -/

/-- `_PyUnicode_FromASCII(buffer, size)`, for every buffer and `Py_ssize_t` size and both outcomes
of `PyObject_Malloc`: one byte gives the `LATIN1` singleton of that byte (whatever it is); 0 the
empty singleton; a negative size `PyUnicode_New`'s `SystemError`; otherwise a new string of the
ASCII kind holding the first `size` bytes unchecked (the function's comment: "doesn't check maximum
character"), or `MemoryError` when they do not fit or the allocation fails. No hypothesis. -/
def FromASCIIExact : Prop :=
  ∀ (buf : Bytes) (size : Int) (ok : Bool),
    fromASCII buf size ok =
      if size = 1 then .ok (.latin1 (buf.getD 0 0))
      else if size = 0 then .ok .empty
      else if size < 0 then .error negSizeErr
      else if fits .ascii size ∧ ok = true then .ok (.fresh .ascii (buf.take size.toNat))
      else .error memoryError

theorem fromASCIIExact_proven : FromASCIIExact := by
  intro buf size ok
  unfold fromASCII
  by_cases h1 : size = 1
  · simp only [h1, ↓reduceIte]
  rw [newExact_proven]
  have hk : kindOfMax 127 = .ascii := by decide
  have hm : ¬ (127 > maxUnicode) := by decide
  simp only [h1, hm, hk, ↓reduceIte]
  by_cases h0 : size = 0
  · simp only [h0, ↓reduceIte]
  simp only [h0, ↓reduceIte]
  by_cases hn : size < 0
  · simp only [hn, ↓reduceIte]
  simp only [hn, ↓reduceIte]
  by_cases hf : fits .ascii size = true ∧ ok = true
  · rw [if_pos hf, if_pos hf]
  · rw [if_neg hf, if_neg hf]

/-! ## `_PyUnicode_Copy`, `PyUnicode_FromObject` -/

/-- What `_PyUnicode_Copy` gives for a `str`: the empty singleton for `''`, else a new exact `str`
of the same stored kind and units, or `MemoryError`. -/
def copySpecObj (o : UObj) (ok : Bool) : Py ORes :=
  if o.units = [] then .ok .empty
  else if fits o.kind o.units.length ∧ ok = true then .ok (.fresh o.kind o.units)
  else .error memoryError

/-- `_PyUnicode_Copy(unicode)`, for every object and both outcomes of `PyObject_Malloc`: a non-`str`
is refused with `PyErr_BadInternalCall` (line 2441); a `str` (exact or not, any stored kind, even
one its characters do not need) gives the empty singleton for `''`, else a new exact `str` of the
same kind and units (never the argument), or `MemoryError`. No hypothesis. -/
def CopyExact : Prop :=
  ∀ (a : CArg) (ok : Bool),
    unicodeCopy a ok = match a with
      | .other _ => .error (badCallAt 2441)
      | .str o => copySpecObj o ok

theorem copyExact_proven : CopyExact := by
  intro a ok
  cases a with
  | other tp => rfl
  | str o =>
    simp only [unicodeCopy, copySpecObj]
    rw [newExact_proven]
    have hm : ¬ (o.kind.maxChar > maxUnicode) := Nat.not_lt.mpr (kmax_le _)
    simp only [hm, kindOfMax_kmax, ↓reduceIte]
    by_cases hu : o.units = []
    · simp [hu]
    · have hl : (o.units.length : Int) ≠ 0 := by
        intro h; exact hu (List.length_eq_zero_iff.mp (by omega))
      have hn : ¬ ((o.units.length : Int) < 0) := by omega
      simp only [hl, hn, hu, ↓reduceIte]
      by_cases hf : fits o.kind o.units.length = true ∧ ok = true
      · rw [if_pos hf, if_pos hf]
      · rw [if_neg hf, if_neg hf]

/-- `PyUnicode_FromObject(obj)`, for every object and both outcomes of `PyObject_Malloc`: an exact
`str` is returned itself (documented: "a new strong reference to the object"); a subclass instance
is copied into a new exact `str` (`_PyUnicode_Copy`); anything else raises
`TypeError("Can't convert '<tp_name>' object to str implicitly")` with `tp_name` cut at 100 bytes of
whole UTF-8 characters (`%.100s`, `tpCutS`). No hypothesis. -/
def FromObjectExact : Prop :=
  ∀ (a : CArg) (ok : Bool),
    fromObject a ok = match a with
      | .other tp => .error (.typeError s!"Can't convert '{tpCutS 100 tp}' object to str implicitly")
      | .str o => if o.exact then .ok (.same o) else copySpecObj o ok

theorem fromObjectExact_proven : FromObjectExact := by
  intro a ok
  cases a with
  | other tp => rfl
  | str o =>
    simp only [fromObject]
    by_cases he : o.exact = true
    · simp [he]
    · simp only [he, Bool.false_eq_true, ↓reduceIte]
      exact copyExact_proven (.str o) ok

/-! ## `_copy_characters` -/

/-- The units of a string fit the C type of its kind (the type invariant of the storage; the
`ascii` flag can still lie, as `_PyUnicode_FromASCII` and the bug below show). -/
def UObj.Stored (o : UObj) : Prop := ∀ c ∈ o.units, c < 2 ^ (8 * o.kind.width)

/-- What `_copy_characters` does, case by case: with `check_maxchar`, a copy between two one-byte
kinds into an ASCII string is refused (nothing written) when one of the first `how_many` units of
`from` — counted from the start of `from`, not from `from_start` — is 128 or more; a narrowing copy
writes the units up to the first one above `PyUnicode_MAX_CHAR_VALUE(to)` and is refused there;
otherwise the `how_many` units from `from_start` are written at `to_start`, each cast to `to`'s unit
type. -/
def copySpec (to : UObj) (ts : Nat) (frm : UObj) (fs hm : Nat) (check : Bool) : Str × Bool :=
  let src := (frm.units.drop fs).take hm
  if (check && frm.kind == .ucs1 && to.kind == .ascii && (frm.units.take hm).any (· ≥ 128)) = true then
    (to.units, false)
  else if check = true ∧ to.kind.width < frm.kind.width ∧ src.any (· > to.kind.maxChar) = true then
    (writeAt to.units ts (src.takeWhile (· ≤ to.kind.maxChar)), false)
  else (writeAt to.units ts (src.map (· % 2 ^ (8 * to.kind.width))), true)

theorem checkedLoop_eq (m : Nat) (l : Str) :
    checkedLoop m l = (l.takeWhile (· ≤ m), !(l.any (· > m))) := by
  induction l with
  | nil => rfl
  | cons c cs ih =>
    unfold checkedLoop
    by_cases h : c > m
    · have h' : ¬ c ≤ m := by omega
      simp [h, h', List.takeWhile_cons]
    · have h' : c ≤ m := by omega
      simp [h, h', ih, List.takeWhile_cons]

theorem takeWhile_all (p : Nat → Bool) (l : Str) (h : ∀ c ∈ l, p c = true) : l.takeWhile p = l := by
  induction l with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.takeWhile_cons, h c (by simp), ↓reduceIte]
    rw [ih (fun x hx => h x (by simp [hx]))]

theorem writeAt_nil (dst : Str) (ts : Nat) : writeAt dst ts [] = dst := by
  simp [writeAt]

theorem kmax_lt (k : Kind) : k.maxChar < 2 ^ (8 * k.width) := by cases k <;> decide

theorem width_pos (k : Kind) : 1 ≤ k.width := by cases k <;> decide

theorem src_mem {l : Str} {fs hm c : Nat} (h : c ∈ (l.drop fs).take hm) : c ∈ l :=
  List.mem_of_mem_drop (List.mem_of_mem_take h)

/-- `_copy_characters(to, to_start, from, from_start, how_many, check_maxchar)`, for every pair of
strings, indices and both values of `check_maxchar`: exactly `copySpec` (same kind: `memcpy`;
widening and unchecked narrowing: each unit cast to `to`'s unit type; checked narrowing: written up
to the first unit above `to`'s maximum, then -1; the ASCII check reads the first `how_many` units of
`from`'s data, not those from `from_start`). Hypothesis: the type invariant `Stored` of `from`. The
asserts of :1393-1406 are not needed: the model's writes stay within `to`'s units. -/
def CopyCharsExact : Prop :=
  ∀ (to : UObj) (ts : Nat) (frm : UObj) (fs hm : Nat) (check : Bool), frm.Stored →
    copyChars to ts frm fs hm check = copySpec to ts frm fs hm check

theorem copyCharsExact_proven : CopyCharsExact := by
  intro to ts frm fs hm check hs
  have hsrc : ∀ c ∈ (frm.units.drop fs).take hm, c < 2 ^ (8 * frm.kind.width) :=
    fun c hc => hs c (src_mem hc)
  unfold copyChars copySpec
  by_cases h0 : hm = 0
  · subst h0
    simp [writeAt_nil]
  simp only [h0, ↓reduceIte]
  by_cases hw : frm.kind.width = to.kind.width
  · simp only [hw, ↓reduceIte]
    have hlt : ¬ to.kind.width < to.kind.width := Nat.lt_irrefl _
    have hmap : ((frm.units.drop fs).take hm).map (· % 2 ^ (8 * to.kind.width)) =
        (frm.units.drop fs).take hm := map_mod_id _ _ (fun c hc => hw ▸ hsrc c hc)
    by_cases hc : (check && frm.kind != .ascii && to.kind == .ascii &&
        (frm.units.take hm).any (· ≥ 128)) = true
    · have hu1 : frm.kind = .ucs1 := by
        revert hc hw; cases frm.kind <;> cases to.kind <;> simp [Kind.width]
      have hc' : (check && frm.kind == .ucs1 && to.kind == .ascii &&
          (frm.units.take hm).any (· ≥ 128)) = true := by
        revert hc; simp [hu1]
      rw [if_pos hc, if_pos hc']
    · have hc' : ¬ (check && frm.kind == .ucs1 && to.kind == .ascii &&
          (frm.units.take hm).any (· ≥ 128)) = true := by
        intro h; apply hc; revert h
        cases frm.kind <;> simp
      rw [if_neg hc, if_neg hc', if_neg (fun h => hlt h.2.1), hmap]
  · simp only [hw, ↓reduceIte]
    have hc' : ¬ (check && frm.kind == .ucs1 && to.kind == .ascii &&
        (frm.units.take hm).any (· ≥ 128)) = true := by
      intro h; apply hw; revert h
      cases frm.kind <;> cases to.kind <;> simp [Kind.width]
    rw [if_neg hc']
    by_cases hlt : frm.kind.width < to.kind.width
    · simp only [hlt, ↓reduceIte]
      have hmap : ((frm.units.drop fs).take hm).map (· % 2 ^ (8 * to.kind.width)) =
          (frm.units.drop fs).take hm := map_mod_id _ _ (fun c hc =>
            Nat.lt_of_lt_of_le (hsrc c hc) (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [if_neg (by omega), hmap]
    · simp only [hlt, ↓reduceIte]
      have hgt : to.kind.width < frm.kind.width := by omega
      cases check with
      | false => simp
      | true =>
        simp only [Bool.true_eq_false, ↓reduceIte, checkedLoop_eq, hgt, true_and]
        by_cases ha : ((frm.units.drop fs).take hm).any (· > to.kind.maxChar) = true
        · simp [ha]
        · have hall : ∀ c ∈ (frm.units.drop fs).take hm, c ≤ to.kind.maxChar := by
            intro c hc
            have := mt (List.any_eq_true.mpr ⟨c, hc, ·⟩) ha
            simp at this; omega
          rw [if_neg ha, takeWhile_all _ _ (fun c hc => by simp [hall c hc]),
            map_mod_id _ _ (fun c hc => Nat.lt_of_le_of_lt (hall c hc) (kmax_lt _))]
          simp only [Bool.not_eq_true] at ha
          simp [ha]

/-- `_PyUnicode_FastCopyCharacters(to, to_start, from, from_start, how_many)`, for every pair of
strings and indices: the `how_many` units of `from` from `from_start` are written at `to_start`,
each cast to `to`'s unit type, in every kind combination (no check, no refusal: narrowing truncates
the unit, which is why callers must have checked the maximum). Hypothesis: `Stored` of `from`. -/
def FastCopyExact : Prop :=
  ∀ (to : UObj) (ts : Nat) (frm : UObj) (fs hm : Nat), frm.Stored →
    fastCopy to ts frm fs hm =
      writeAt to.units ts (((frm.units.drop fs).take hm).map (· % 2 ^ (8 * to.kind.width)))

theorem fastCopyExact_proven : FastCopyExact := by
  intro to ts frm fs hm hs
  unfold fastCopy
  rw [copyCharsExact_proven _ _ _ _ _ _ hs]
  simp [copySpec]

/-! ## `PyUnicode_CopyCharacters` -/

theorem sizeT_gt (x : Int) (len : Nat) (h1 : -2 ^ 63 ≤ x) (h2 : x < 2 ^ 63) (hl : len < 2 ^ 63) :
    ((sizeT x : Nat) : Int) > len ↔ x < 0 ∨ x > len := by
  unfold sizeT
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
  omega

/-- `PyUnicode_CopyCharacters(to, to_start, from, from_start, how_many)`, for every pair of objects,
every `Py_ssize_t` index and count (lengths of strings at most `PY_SSIZE_T_MAX`): a non-`str` is
`PyErr_BadInternalCall` (line 1543); a negative or too large `from_start`, then `to_start`, is
`IndexError` (the `size_t` casts); a negative `how_many` is `SystemError`; `how_many` is clamped to
what `from` has after `from_start`; a copy that would run past `to` is `SystemError("Cannot write
<n> characters at <to_start> in a string of <len> characters")`; nothing to copy returns 0; a `to`
that is not modifiable is `SystemError`; then `_copy_characters` with the check (`copySpec`), whose
refusal is `SystemError("Cannot copy <kind> characters into a string of <kind> characters")` with
`unicode_kind_name` of both (`legacy ...` for a subclass instance), leaving what was written; else the
count. `to`'s units are returned in every case. Hypotheses: the `Py_ssize_t` ranges and `Stored` of
`from`. -/
def CopyCharactersExact : Prop :=
  ∀ (to frm : CArg) (ts fs hm : Int),
    -2 ^ 63 ≤ ts → ts < 2 ^ 63 → -2 ^ 63 ≤ fs → fs < 2 ^ 63 →
    (∀ f, frm = .str f → f.Stored ∧ f.units.length < 2 ^ 63) →
    (∀ t, to = .str t → t.units.length < 2 ^ 63) →
    pyCopyCharacters to ts frm fs hm =
      match frm, to with
      | .str f, .str t =>
        if fs < 0 ∨ fs > f.units.length then
          (.error (.indexError "string index out of range"), t.units)
        else if ts < 0 ∨ ts > t.units.length then
          (.error (.indexError "string index out of range"), t.units)
        else if hm < 0 then (.error (.named "SystemError" "how_many cannot be negative"), t.units)
        else
          let n := min (f.units.length - fs) hm
          if ts + n > t.units.length then
            (.error (.named "SystemError"
              s!"Cannot write {n} characters at {ts} in a string of {(t.units.length : Int)} characters"),
              t.units)
          else if n = 0 then (.ok 0, t.units)
          else if t.modifiable = false then
            (.error (.named "SystemError" "Cannot modify a string currently used"), t.units)
          else
            let r := copySpec t ts.toNat f fs.toNat n.toNat true
            if r.2 = true then (.ok n, r.1)
            else (.error (.named "SystemError"
              s!"Cannot copy {kindName f} characters into a string of {kindName t} characters"), r.1)
      | _, .str t => (.error (badCallAt 1543), t.units)
      | _, .other _ => (.error (badCallAt 1543), [])

theorem copyCharactersExact_proven : CopyCharactersExact := by
  intro to frm ts fs hm hts1 hts2 hfs1 hfs2 hf ht
  cases frm with
  | other tp => cases to <;> rfl
  | str f =>
    cases to with
    | other tp => rfl
    | str t =>
      obtain ⟨hsf, hlf⟩ := hf f rfl
      have hlt := ht t rfl
      simp only [pyCopyCharacters]
      simp only [sizeT_gt fs _ hfs1 hfs2 hlf, sizeT_gt ts _ hts1 hts2 hlt]
      by_cases e1 : fs < 0 ∨ fs > f.units.length
      · simp only [e1, ↓reduceIte]
      simp only [e1, ↓reduceIte]
      by_cases e2 : ts < 0 ∨ ts > t.units.length
      · simp only [e2, ↓reduceIte]
      simp only [e2, ↓reduceIte]
      by_cases e3 : hm < 0
      · simp only [e3, ↓reduceIte]
      simp only [e3, ↓reduceIte]
      by_cases e4 : ts + min (↑f.units.length - fs) hm > ↑t.units.length
      · simp only [e4, ↓reduceIte]
      simp only [e4, ↓reduceIte]
      by_cases e5 : min (↑f.units.length - fs) hm = 0
      · simp only [e5, ↓reduceIte]
      simp only [e5, ↓reduceIte]
      by_cases e6 : t.modifiable = false
      · simp only [e6, ↓reduceIte]
      simp only [e6, ↓reduceIte]
      rw [copyCharsExact_proven _ _ _ _ _ _ hsf]
      by_cases e7 : (copySpec t ts.toNat f fs.toNat (min (↑f.units.length - fs) hm).toNat true).2 = true
      · simp only [e7, ↓reduceIte, Bool.true_eq_false]
      · simp only [Bool.not_eq_true] at e7
        simp only [e7, ↓reduceIte, Bool.false_eq_true]

/-- The invariant `PyUnicode_CopyCharacters`'s checks exist for (:1428-1437, :1512-1521): a copy
that succeeds leaves every character of `to` within `PyUnicode_MAX_CHAR_VALUE(to)`, for every
modifiable exact `to` whose characters are within its kind, every `from` whose characters are within
its kind, and every count. -/
def CopyCharactersKeepsKind : Prop :=
  ∀ (t f : UObj) (ts fs hm n : Int) (after : Str),
    (∀ c ∈ t.units, c ≤ t.kind.maxChar) → (∀ c ∈ f.units, c ≤ f.kind.maxChar) →
    pyCopyCharacters (.str t) ts (.str f) fs hm = (.ok n, after) →
    ∀ c ∈ after, c ≤ t.kind.maxChar

/-- Copying the character U+00E9 at index 1 of the Latin-1 string `'a\xe9'` into a new ASCII
string of one character succeeds and stores U+00E9 in it: the ASCII check of :1434-1435 scans
`from_data[0:how_many]` (`'a'`) instead of `from_data[from_start:from_start + how_many]`.
bugs/unicodeobj-copycharacters-ascii-check-range.yaml. -/
theorem copyCharactersKeepsKind_refuted : ¬ CopyCharactersKeepsKind := by
  intro h
  have e : pyCopyCharacters (.str { kind := .ascii, units := [0x41], modifiable := true }) 0
      (.str { kind := .ucs1, units := [0x61, 0xE9] }) 1 1 = (.ok 1, [0xE9]) := by
    rfl
  have := h _ _ 0 1 1 1 [0xE9] (by decide) (by decide) e 0xE9 (by simp)
  exact absurd this (by decide)

/-! ## `as_ucs4`, `PyUnicode_AsUCS4`, `PyUnicode_AsUCS4Copy` -/

theorem ucs4Fill_eq (s : UObj) (cn : Bool) (b : List Nat)
    (hb : s.units.length + (if cn then 1 else 0) ≤ b.length) :
    ucs4Fill s cn b =
      s.units ++ (if cn then [0] else []) ++ b.drop (s.units.length + (if cn then 1 else 0)) := by
  unfold ucs4Fill
  cases cn with
  | false => simp
  | true =>
    simp only [↓reduceIte] at hb ⊢
    rcases hd : b.drop s.units.length with _ | ⟨y, ys⟩
    · have := congrArg List.length hd
      simp at this; omega
    · have hys : b.drop (s.units.length + 1) = ys := by
        rw [← List.drop_drop, hd]; rfl
      rw [hys, List.set_append_right _ _ (Nat.le_refl _)]
      simp

/-- What `as_ucs4` leaves, for valid arguments. -/
def asUcs4Spec (s : UObj) (target : Option (List Nat)) (targetsize : Int) (cn ok : Bool) : UcsOut :=
  let tl : Nat := s.units.length + (if cn then 1 else 0)
  match target with
  | none =>
    if (tl : Int) > ssizeMax / 4 ∨ ok = false then ⟨.error memoryError, []⟩
    else ⟨.ok (), s.units ++ (if cn then [0] else [])⟩
  | some b =>
    if targetsize < tl then
      ⟨.error (.named "SystemError" "string is longer than the buffer"),
        if cn = true ∧ 0 < targetsize then 0 :: b.tail else b⟩
    else ⟨.ok (), s.units ++ (if cn then [0] else []) ++ b.drop tl⟩

/-- `as_ucs4(string, target, targetsize, copy_null)`, for every `str`, buffer (or `NULL`), size,
`copy_null` and outcome of `PyMem_Malloc`: with `NULL`, a new buffer of `len + copy_null` code
points (`MemoryError` when `PyMem_New` would overflow, past `PY_SSIZE_T_MAX / 4`, or fails); with a
buffer smaller than `len + copy_null`, `SystemError('string is longer than the buffer')` with
`buffer[0]` set to NUL when `copy_null` and the size is positive (and nothing else written); else
the code points (widened, values kept), the NUL when `copy_null`, and the rest of the buffer
untouched. Hypothesis: the documented one, that the buffer holds `targetsize` code points. -/
def AsUcs4Exact : Prop :=
  ∀ (s : UObj) (target : Option (List Nat)) (targetsize : Int) (cn ok : Bool),
    (∀ b, target = some b → targetsize ≤ b.length) →
    asUcs4 s target targetsize cn ok = asUcs4Spec s target targetsize cn ok

theorem asUcs4Exact_proven : AsUcs4Exact := by
  intro s target targetsize cn ok hb
  have htl : ((if cn then (s.units.length : Int) + 1 else s.units.length) : Int) =
      ((s.units.length + (if cn then 1 else 0) : Nat) : Int) := by cases cn <;> simp
  unfold asUcs4 asUcs4Spec
  simp only [htl]
  cases target with
  | none =>
    simp only
    by_cases hc : ((s.units.length + (if cn then 1 else 0) : Nat) : Int) > ssizeMax / 4 ∨ ok = false
    · rw [if_pos hc, if_pos hc]
    · rw [if_neg hc, if_neg hc]
      rw [ucs4Fill_eq _ _ _ (by cases cn <;> simp <;> omega)]
      cases cn <;> simp [List.drop_replicate]
  | some b =>
    simp only
    have hbl := hb b rfl
    by_cases hc : targetsize < ((s.units.length + (if cn then 1 else 0) : Nat) : Int)
    · rw [if_pos hc, if_pos hc]
      by_cases hz : cn = true ∧ 0 < targetsize
      · rw [if_pos hz, if_pos hz]
        rcases b with _ | ⟨y, ys⟩
        · simp at hbl; omega
        · rfl
      · rw [if_neg hz, if_neg hz]
    · rw [if_neg hc, if_neg hc, ucs4Fill_eq _ _ _ (by omega)]

/-- `PyUnicode_AsUCS4(string, buffer, buflen, copy_null)`, for every `str`, buffer (or `NULL`),
`Py_ssize_t` size and `copy_null`: `NULL` or a negative size is `PyErr_BadInternalCall` (line 2558)
with nothing written; otherwise `as_ucs4` on the caller's buffer (`asUcs4Spec`: the code points and
the NUL, or `SystemError` with only `buffer[0]` cleared when `copy_null`). Hypothesis: the buffer
holds `buflen` code points. -/
def PyAsUcs4Exact : Prop :=
  ∀ (s : UObj) (target : Option (List Nat)) (targetsize : Int) (cn : Bool),
    (∀ b, target = some b → targetsize ≤ b.length) →
    pyAsUcs4 s target targetsize cn =
      if target.isNone = true ∨ targetsize < 0 then ⟨.error (badCallAt 2558), target.getD []⟩
      else asUcs4Spec s target targetsize cn true

theorem pyAsUcs4Exact_proven : PyAsUcs4Exact := by
  intro s target targetsize cn hb
  unfold pyAsUcs4
  by_cases hc : target.isNone = true ∨ targetsize < 0
  · rw [if_pos hc, if_pos hc]
  · rw [if_neg hc, if_neg hc, asUcs4Exact_proven _ _ _ _ _ hb]

/-- `PyUnicode_AsUCS4Copy(string)`, for every `str` and outcome of `PyMem_Malloc`: a new buffer
holding the code points and a NUL (documented: "always has an extra null code point appended"), or
`MemoryError` when `len + 1` code points overflow `PyMem_New` or the allocation fails. -/
def AsUcs4CopyExact : Prop :=
  ∀ (s : UObj) (ok : Bool),
    pyAsUcs4Copy s ok =
      if ((s.units.length + 1 : Nat) : Int) > ssizeMax / 4 ∨ ok = false then ⟨.error memoryError, []⟩
      else ⟨.ok (), s.units ++ [0]⟩

theorem asUcs4CopyExact_proven : AsUcs4CopyExact := by
  intro s ok
  unfold pyAsUcs4Copy
  rw [asUcs4Exact_proven _ _ _ _ _ (by simp)]
  simp [asUcs4Spec]

/-! ## `unicode_resize`, `PyUnicode_Resize` -/

/-- What a resize gives: nothing changes for the same length; the empty singleton for 0; else a
string of the same stored kind whose first characters are the old ones (the rest uninitialized),
resized in place when the string is modifiable and a new object otherwise (the old one untouched),
or `MemoryError` when the new size does not fit or the allocation fails. -/
def resizeSpec (u : UObj) (length : Int) (ok : Bool) : Py RzOut :=
  if (u.units.length : Int) = length then .ok .same
  else if length = 0 then .ok .empty
  else if fits u.kind length ∧ ok = true then
    .ok (if u.modifiable then .grown u.kind (u.units.take length.toNat) length.toNat
      else .copy u.kind (u.units.take length.toNat) length.toNat)
  else .error memoryError

theorem writeAt_zero (dst v : Str) : writeAt dst 0 v = v ++ dst.drop v.length := by
  simp [writeAt]

theorem resizeCopy_eq (u : UObj) (length : Int) (ok : Bool) (hl : 0 < length) (hs : u.Stored) :
    resizeCopy u length ok =
      if fits u.kind length ∧ ok = true then .ok (.copy u.kind (u.units.take length.toNat) length.toNat)
      else .error memoryError := by
  unfold resizeCopy
  rw [pyNew_pos _ _ _ hl (kmax_le _), kindOfMax_kmax]
  by_cases hf : fits u.kind length = true ∧ ok = true
  · rw [if_pos hf, if_pos hf]
    simp only
    rw [fastCopyExact_proven _ _ _ _ _ hs]
    have hmap : ((u.units.drop 0).take (min length.toNat u.units.length)).map
        (· % 2 ^ (8 * u.kind.width)) = (u.units.drop 0).take (min length.toNat u.units.length) :=
      map_mod_id _ _ (fun c hc => hs c (src_mem hc))
    rw [hmap, writeAt_zero]
    simp only [List.drop_zero]
    have hlen : (u.units.take (min length.toNat u.units.length)).length =
        min length.toNat u.units.length := by simp
    rw [List.take_left' hlen]
    congr 2
    rw [List.take_eq_take_iff]
    omega
  · rw [if_neg hf, if_neg hf]

/-- `unicode_resize(p_unicode, length)` with `resize_copy` and `_PyUnicode_ResizeCompact`, for
every `str` (any stored kind) and every length `>= 0` (asserted, :1779), and both outcomes of the
allocator: `resizeSpec`. The modifiable test of `_PyUnicode_ResizeCompact` (:1084-1091) repeats the
one already made, and its size check (:1100-1103) is `PyUnicode_New`'s for the string's own kind.
Hypothesis: `Stored` of the string. -/
def UnicodeResizeExact : Prop :=
  ∀ (u : UObj) (length : Int) (ok : Bool), 0 ≤ length → u.Stored →
    unicodeResize u length ok = resizeSpec u length ok

theorem unicodeResizeExact_proven : UnicodeResizeExact := by
  intro u length ok hl hs
  unfold unicodeResize resizeSpec
  by_cases e1 : (u.units.length : Int) = length
  · simp only [e1, ↓reduceIte]
  simp only [e1, ↓reduceIte]
  by_cases e2 : length = 0
  · simp only [e2, ↓reduceIte]
  simp only [e2, ↓reduceIte]
  have hpos : 0 < length := by omega
  by_cases hm : u.modifiable = true
  · simp only [hm, Bool.true_eq_false, ↓reduceIte]
    unfold resizeCompact
    simp only [hm, Bool.true_eq_false, ↓reduceIte]
    by_cases hf : fits u.kind length = true
    · have hc := (fits_iff _ _).mp hf
      simp only [hc, hf, ↓reduceIte, true_and]
      cases ok <;> rfl
    · have hc := not_fits _ _ hf
      simp only [Bool.not_eq_true] at hf
      simp only [hc, hf, ↓reduceIte, Bool.false_eq_true, false_and]
  · simp only [Bool.not_eq_true] at hm
    simp only [hm, ↓reduceIte, Bool.false_eq_true]
    rw [resizeCopy_eq _ _ _ hpos hs]

/-- `PyUnicode_Resize(p_unicode, length)`, for every pointer (`NULL`, pointing at `NULL`, at a
non-`str`, at a `str` of any stored kind), every `Py_ssize_t` length and both outcomes of the
allocator: `PyErr_BadInternalCall` for a `NULL` pointer (line 1814), then for `NULL`, a non-`str` or a
negative length (line 1820), `*p_unicode` untouched; else `resizeSpec`. Hypothesis: `Stored` of the
string. -/
def PyResizeExact : Prop :=
  ∀ (p : Option (Option CArg)) (length : Int) (ok : Bool),
    (∀ u, p = some (some (.str u)) → u.Stored) →
    pyResize p length ok =
      match p with
      | none => .error (badCallAt 1814)
      | some (some (.str u)) => if length < 0 then .error (badCallAt 1820) else resizeSpec u length ok
      | some _ => .error (badCallAt 1820)

theorem pyResizeExact_proven : PyResizeExact := by
  intro p length ok hs
  match p with
  | none => rfl
  | some none => rfl
  | some (some (.other _)) => rfl
  | some (some (.str u)) =>
    simp only [pyResize]
    by_cases hn : length < 0
    · simp only [hn, ↓reduceIte]
    · simp only [hn, ↓reduceIte]
      exact unicodeResizeExact_proven _ _ _ (by omega) (hs u rfl)

end PyLean.UnicodeObj.CapiNew

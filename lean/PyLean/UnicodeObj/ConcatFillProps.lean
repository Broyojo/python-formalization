import PyLean.UnicodeObj.ConcatFill
import PyLean.UnicodeObj.ObjectKinds

/-!
What `replace_1char_inplace`, `_PyUnicode_FastFill`, `PyUnicode_Fill`, `PyUnicode_Concat`,
`PyUnicode_Append` and `PyUnicode_AppendAndDel` compute, for every input (models in
`ConcatFill`).
-/

namespace PyLean.UnicodeObj.CatFill

open PyLean PyLean.UnicodeObj PyLean.UnicodeObj.CmpApi PyLean.UnicodeObj.SrchApi

/-! ## `replace_1char_inplace` -/

/-- Replace the first `k` occurrences of `u1` in a list by `u2`. -/
def replFirst (u1 u2 : Nat) : Nat → List Nat → List Nat
  | 0, xs => xs
  | _ + 1, [] => []
  | k + 1, x :: xs => if x = u1 then u2 :: replFirst u1 u2 k xs else x :: replFirst u1 u2 (k + 1) xs

theorem replFirst_nil (u1 u2 k : Nat) : replFirst u1 u2 k [] = [] := by
  cases k <;> rfl

theorem replFirst_none (u1 u2 : Nat) (l : List Nat) (h : l.findIdx? (· = u1) = none) (k : Nat) :
    replFirst u1 u2 k l = l := by
  induction l generalizing k with
  | nil => exact replFirst_nil _ _ _
  | cons x xs ih =>
    rw [List.findIdx?_cons] at h
    by_cases hx : x = u1
    · simp [hx] at h
    · have h' : xs.findIdx? (· = u1) = none := by simpa [hx] using h
      cases k with
      | zero => rfl
      | succ k => simp [replFirst, hx, ih h']

theorem replFirst_some (u1 u2 : Nat) (l : List Nat) (m : Nat)
    (h : l.findIdx? (· = u1) = some m) (k : Nat) :
    replFirst u1 u2 (k + 1) l = l.take m ++ u2 :: replFirst u1 u2 k (l.drop (m + 1)) := by
  induction l generalizing m with
  | nil => simp at h
  | cons x xs ih =>
    rw [List.findIdx?_cons] at h
    by_cases hx : x = u1
    · have : m = 0 := by simpa [hx] using h.symm
      subst this
      simp [replFirst, hx]
    · have h' : (xs.findIdx? (· = u1)).map (· + 1) = some m := by simpa [hx] using h
      obtain ⟨m', hm', rfl⟩ := Option.map_eq_some_iff.1 h'
      simp [replFirst, hx, ih m' hm']

theorem firstFrom_step (d : List Nat) (c s : Nat) (hs : s < d.length) (hne : d.getD s 0 ≠ c) :
    firstFrom d c s = firstFrom d c (s + 1) := by
  unfold firstFrom
  have hd : d.drop s = d.getD s 0 :: d.drop (s + 1) := by
    rw [List.drop_eq_getElem_cons hs]; simp [List.getD_eq_getElem?_getD, hs]
  rw [hd, List.findIdx?_cons]
  have hb : decide (d.getD s 0 = c) = false := by simpa using hne
  rw [hb]
  simp only [Bool.false_eq_true, ↓reduceIte, Option.map_map]
  congr 1
  funext x
  simp only [Function.comp]
  omega

theorem firstFrom_hit (d : List Nat) (c s : Nat) (hs : s < d.length) (he : d.getD s 0 = c) :
    firstFrom d c s = some s := by
  unfold firstFrom
  have hd : d.drop s = d.getD s 0 :: d.drop (s + 1) := by
    rw [List.drop_eq_getElem_cons hs]; simp [List.getD_eq_getElem?_getD, hs]
  rw [hd, List.findIdx?_cons]
  have hb : decide (d.getD s 0 = c) = true := by simpa using he
  rw [hb]
  simp

theorem firstFrom_end (d : List Nat) (c s : Nat) (hs : d.length ≤ s) : firstFrom d c s = none := by
  unfold firstFrom
  rw [List.drop_eq_nil_of_le hs]
  rfl

/-- The search loop of replace.h:21-48 finds the next `u1`, whatever the number of attempts
before the `memchr`/`FASTSEARCH` fallback. -/
theorem r1Scan_eq (w : Nat) (d : List Nat) (u1 : Nat) (hu : u1 < 2 ^ (8 * w)) :
    ∀ att s, s < d.length → r1Scan w d u1 att s = firstFrom d u1 (s + 1) := by
  have hmod : u1 % 2 ^ (8 * w) = u1 := Nat.mod_eq_of_lt hu
  intro att
  induction att using Nat.strongRecOn with
  | _ att ih =>
    intro s hs
    rw [r1Scan.eq_def]
    simp only
    by_cases h1 : s + 1 = d.length
    · rw [if_pos h1, firstFrom_end _ _ _ (by omega)]
    rw [if_neg h1]
    by_cases h2 : d.getD (s + 1) 0 = u1
    · rw [if_pos h2, firstFrom_hit _ _ _ (by omega) h2]
    rw [if_neg h2, firstFrom_step d u1 (s + 1) (by omega) h2]
    match att with
    | 0 => simp [hmod]
    | 1 => simp [hmod]
    | a + 2 =>
      simp only
      rw [ih (a + 1) (by omega) (s + 1) (by omega)]

theorem set_split (d : List Nat) (j v : Nat) (hj : j < d.length) :
    (d.set j v).take (j + 1) = d.take j ++ [v] ∧ (d.set j v).drop (j + 1) = d.drop (j + 1) := by
  constructor
  · apply List.ext_getElem
    · simp; omega
    · intro i h1 h2
      simp only [List.getElem_take, List.getElem_set]
      by_cases hi : i < j
      · rw [List.getElem_append_left (by simp; omega)]
        simp [List.getElem_take]; omega
      · have : i = j := by simp at h1; omega
        subst this
        rw [List.getElem_append_right (by simp; omega)]
        simp
  · apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_drop, List.getElem_set]
      split <;> first | omega | rfl

/-- The outer loop of replace.h:12-52 from a position `s` just written. -/
theorem r1Loop_eq (w u1 u2 : Nat) (hu1 : u1 < 2 ^ (8 * w)) (hu2 : u2 < 2 ^ (8 * w)) :
    ∀ fuel (d : List Nat) s (mc : Int), s < d.length → d.length ≤ s + 1 + fuel → 1 ≤ mc →
      r1Loop w u1 u2 fuel d s mc = d.take (s + 1) ++ replFirst u1 u2 (mc - 1).toNat (d.drop (s + 1)) := by
  have hmod2 : u2 % 2 ^ (8 * w) = u2 := Nat.mod_eq_of_lt hu2
  intro fuel
  induction fuel with
  | zero =>
    intro d s mc hs hf hmc
    rw [r1Loop, List.drop_eq_nil_of_le (by omega), replFirst_nil, List.take_of_length_le (by omega)]
    simp
  | succ fuel ih =>
    intro d s mc hs hf hmc
    rw [r1Loop]
    simp only
    by_cases h0 : mc - 1 = 0
    · rw [if_pos h0, h0]
      simp [replFirst, List.take_append_drop]
    rw [if_neg h0]
    obtain ⟨k, hk⟩ : ∃ k, (mc - 1).toNat = k + 1 := ⟨(mc - 1).toNat - 1, by omega⟩
    by_cases h1 : s + 1 = d.length
    · rw [if_pos h1, List.drop_eq_nil_of_le (by omega), replFirst_nil,
        List.take_of_length_le (by omega)]
      simp
    rw [if_neg h1]
    have hnext : (if d.getD (s + 1) 0 ≠ u1 then r1Scan w d u1 10 (s + 1) else some (s + 1)) =
        firstFrom d u1 (s + 1) := by
      by_cases h2 : d.getD (s + 1) 0 = u1
      · rw [if_neg (by simpa using h2), firstFrom_hit _ _ _ (by omega) h2]
      · rw [if_pos h2, r1Scan_eq w d u1 hu1 10 (s + 1) (by omega),
          ← firstFrom_step d u1 (s + 1) (by omega) h2]
    rw [hnext, hk]
    unfold firstFrom
    cases hf' : (d.drop (s + 1)).findIdx? (· = u1) with
    | none =>
      simp only [Option.map_none]
      rw [replFirst_none u1 u2 _ hf']
      simp
    | some m =>
      simp only [Option.map_some]
      have hm := List.findIdx?_eq_some_iff_getElem.1 hf'
      obtain ⟨hml, -, -⟩ := hm
      simp only [List.length_drop] at hml
      have hj : m + (s + 1) < d.length := by omega
      rw [hmod2, ih (d.set (m + (s + 1)) u2) (m + (s + 1)) (mc - 1) (by simpa using hj)
        (by simp; omega) (by omega)]
      obtain ⟨e1, e2⟩ := set_split d (m + (s + 1)) u2 hj
      rw [e1, e2, replFirst_some u1 u2 _ m hf' k]
      have hk' : (mc - 1 - 1).toNat = k := by omega
      rw [hk', List.drop_drop]
      have ht : d.take (m + (s + 1)) = d.take (s + 1) ++ (d.drop (s + 1)).take m := by
        rw [Nat.add_comm, List.take_add]
      rw [ht, show s + 1 + (m + 1) = m + (s + 1) + 1 by omega]
      simp

/-- `replace_1char_inplace(u, pos, u1, u2, maxcount)` (:10552-10574) with
`STRINGLIB(replace_1char_inplace)` (replace.h:7-53), for every kind, every string, every
position and every count: the character at `pos` becomes `u2`, and so do the first
`maxcount - 1` occurrences of `u1` after it; nothing else changes. The inline scan with its ten
attempts and the `memchr`/`wmemchr`/`FASTSEARCH` fallback find the same next occurrence.

Preconditions, established by its only caller `replace()`: `pos` is an index of the string
(`findchar` found `u1` there, :10626), `maxcount ≥ 1` (:10597-10600), and `u1` and `u2` fit the
kind of `u` (`u`'s kind is that of `max(maxchar(self), maxchar(str2))`, :10614 and :10630, and
`maxchar(str1) ≤ maxchar(self)`, :10605-10608).

Wrong functions this rejects on 3.15.2 (through `str.replace` with one-character arguments):
replacing every occurrence (`'aaa'.replace('a', 'b', 2)` is `'bba'`), giving up after the ten
inline attempts (`('a' + 'x' * 20 + 'a').replace('a', 'b')` replaces both), counting the
written position twice (`'aaa'.replace('a', 'b', 1)` is `'baa'`), not writing at `pos`
(`'xa'.replace('a', 'b')` is `'xb'`), `fun _ => d`. -/
def Replace1charExact : Prop :=
  ∀ (k : Kind) (d : List Nat) (pos u1 u2 : Nat) (maxcount : Int),
    pos < d.length → 1 ≤ maxcount → u1 < 2 ^ (8 * k.width) → u2 < 2 ^ (8 * k.width) →
    replace1charInplace k d pos u1 u2 maxcount =
      d.take pos ++ u2 :: replFirst u1 u2 (maxcount - 1).toNat (d.drop (pos + 1))

theorem r1Inplace_eq (w : Nat) (d : List Nat) (pos u1 u2 : Nat) (mc : Int) (hp : pos < d.length)
    (hmc : 1 ≤ mc) (hu1 : u1 < 2 ^ (8 * w)) (hu2 : u2 < 2 ^ (8 * w)) :
    r1Inplace w d pos u1 u2 mc = d.take pos ++ u2 :: replFirst u1 u2 (mc - 1).toNat (d.drop (pos + 1)) := by
  unfold r1Inplace
  rw [Nat.mod_eq_of_lt hu2]
  rw [r1Loop_eq w u1 u2 hu1 hu2 d.length (d.set pos u2) pos mc (by simpa using hp) (by simp)
    hmc]
  obtain ⟨e1, e2⟩ := set_split d pos u2 hp
  rw [e1, e2]
  simp

theorem replace1charExact_proven : Replace1charExact := by
  intro k d pos u1 u2 mc hp hmc hu1 hu2
  unfold replace1charInplace
  cases k
  · rw [if_pos (show Kind.ascii.width = 1 from rfl)]
    exact r1Inplace_eq _ d pos u1 u2 mc hp hmc (by simpa [Kind.width] using hu1)
      (by simpa [Kind.width] using hu2)
  · rw [if_pos (show Kind.ucs1.width = 1 from rfl)]
    exact r1Inplace_eq _ d pos u1 u2 mc hp hmc (by simpa [Kind.width] using hu1)
      (by simpa [Kind.width] using hu2)
  · rw [if_neg (show ¬ Kind.ucs2.width = 1 by decide), if_pos (show Kind.ucs2.width = 2 from rfl)]
    exact r1Inplace_eq _ d pos u1 u2 mc hp hmc (by simpa [Kind.width] using hu1)
      (by simpa [Kind.width] using hu2)
  · rw [if_neg (show ¬ Kind.ucs4.width = 1 by decide), if_neg (show ¬ Kind.ucs4.width = 2 by decide)]
    exact r1Inplace_eq _ d pos u1 u2 mc hp hmc (by simpa [Kind.width] using hu1)
      (by simpa [Kind.width] using hu2)

/-! ## `_PyUnicode_FastFill` and `PyUnicode_Fill` -/

theorem mapIdx_congr' {l : List Nat} {f g : Nat → Nat → Nat}
    (h : ∀ i, i < l.length → f i (l.getD i 0) = g i (l.getD i 0)) : l.mapIdx f = l.mapIdx g := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_mapIdx]
  have := h i (by simpa using h1)
  simpa [List.getD_eq_getElem?_getD, show i < l.length by simpa using h1] using this

theorem maxChar_lt (k : Kind) : k.maxChar < 2 ^ (8 * k.width) := by
  cases k <;> decide

/-- The units of a string, with `[start, start + length)` (as integers) set to `fill`. -/
def fillRange (units : List Nat) (start length : Int) (fill : Nat) : List Nat :=
  units.mapIdx fun i x => if start ≤ (i : Int) ∧ (i : Int) < start + length then fill else x

/-- `_PyUnicode_FastFill(unicode, start, length, fill_char)` (:10212-10222) with
`_PyUnicode_Fill` (Include/internal/pycore_unicodeobject.h:64-94), for every kind and every
argument its asserts allow (`fill_char <= PyUnicode_MAX_CHAR_VALUE(unicode)`, `start >= 0`,
`start + length <= PyUnicode_GET_LENGTH(unicode)`): it writes `fill_char` at exactly the indices
`start .. start + length - 1`, and for a negative `length`, which the asserts allow, the 2- and
4-byte loops write nothing while the 1-byte `memset` of `(size_t)length` bytes writes past the
buffer (`none`). Type invariants: `length` is a `Py_ssize_t`; a string is shorter than 2^63.

Wrong functions this rejects on 3.15.2 (through `PyUnicode_Fill`, which calls it with
`0 < length <= len - start`): filling one more unit (`_testcapi.unicode_fill('abcde', 1, 2,
0x78)` is `('axxde', 2)`), starting one later (the same call), filling to the end, writing the
value truncated to a byte (`unicode_fill('\u4f60\u597d', 0, 1, 0x20ac)` is `('\u20ac\u597d', 1)`).
-/
def FastFillExact : Prop :=
  ∀ (u : FStr) (start : Nat) (length : Int) (fill : Nat),
    fill ≤ u.kind.maxChar → (start : Int) + length ≤ u.units.length →
    -(2 ^ 63) ≤ length → u.units.length < 2 ^ 63 →
    fastFill u start length fill =
      if length < 0 ∧ u.kind.width = 1 then none else some (fillRange u.units start length fill)

theorem fillRange_noop (units : List Nat) (start length : Int) (fill : Nat)
    (h : ∀ i, i < units.length → ¬ (start ≤ (i : Int) ∧ (i : Int) < start + length)) :
    fillRange units start length fill = units := by
  unfold fillRange
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_mapIdx]
  rw [if_neg (h i (by simpa using h1))]

theorem fastFillExact_proven : FastFillExact := by
  intro u start length fill hf hle hlo hlen
  unfold fastFill cFill
  have hv : fill % 2 ^ (8 * u.kind.width) = fill :=
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hf (maxChar_lt u.kind))
  simp only [hv]
  by_cases hneg : length < 0
  · by_cases hw : u.kind.width = 1
    · have hbig : (length % 2 ^ 64).toNat ≥ 2 ^ 63 := by
        rw [show length = (length + 2 ^ 64) + (-1) * 2 ^ 64 by omega, Int.add_mul_emod_self_right,
          Int.emod_eq_of_lt (by omega) (by omega)]
        omega
      simp only [hw, ↓reduceIte, hneg, and_self]
      rw [if_neg (by omega), if_pos (by omega)]
    · have h0 : length.toNat = 0 := by omega
      simp only [hw, ↓reduceIte, h0, hneg, and_false]
      rw [fillRange_noop _ _ _ _ (fun i _ => by omega)]
  · have hn : (if u.kind.width = 1 then (length % 2 ^ 64).toNat else length.toNat) = length.toNat := by
      split
      · rw [Int.emod_eq_of_lt (by omega) (by omega)]
      · rfl
    simp only [hneg, false_and, ↓reduceIte]
    rw [hn]
    by_cases h0 : length.toNat = 0
    · rw [if_pos h0, fillRange_noop _ _ _ _ (fun i _ => by omega)]
    rw [if_neg h0, if_neg (by omega)]
    congr 1
    unfold fillRange
    apply mapIdx_congr'
    intro i _
    by_cases hc : (start : Int) ≤ i ∧ (i : Int) < start + length
    · rw [if_pos (by omega), if_pos hc]
    · rw [if_neg (by omega), if_neg hc]

theorem clamp_eq (L s l : Int) (hs : 0 ≤ s) (hp : 0 < min (L - s) l) :
    min (L - s) l = max 0 (min L (s + l) - s) := by
  rcases Int.le_total (L - s) l with h | h
  · rw [Int.min_eq_left h] at hp ⊢
    rw [Int.min_eq_left (by omega), Int.max_eq_right (by omega)]
  · rw [Int.min_eq_right h] at hp ⊢
    rw [Int.min_eq_right (by omega), Int.max_eq_right (by omega)]
    omega

/-- `PyUnicode_Fill(unicode, start, length, fill_char)` (:10225-10255) with
`unicode_check_modifiable` (:1374-1382), `_PyUnicode_IsModifiable` (:1748-1766) and
`_PyUnicode_FastFill`, for every object, every `start`, `length` and `fill_char`: a non-`str`
raises `SystemError` (`PyErr_BadInternalCall`); a `str` that is not an exact `str`, has another
reference, a cached hash or is interned raises `SystemError('Cannot modify a string currently
used')`; then a negative `start` raises `IndexError('string index out of range')`, a `fill_char`
above the maximum of the string's kind raises `ValueError`; otherwise it writes `fill_char` at
the indices of `unicode[start:start+length]` (none when `start` is past the end or `length` is
not positive), returns how many, and never writes outside the string. Type invariants:
`start`, `length` are `Py_ssize_t`; every unit fits the kind; a string is shorter than 2^62.

Wrong functions this rejects on 3.15.2 (through `_testcapi.unicode_fill`, whose fresh copy is
modifiable, and `ctypes`): no clamping (`unicode_fill('abc', 1, 5, 0x78)` is `('axx', 2)`),
`IndexError` for `start` past the end (`unicode_fill('abc', 5, 1, 0x78)` is `('abc', 0)`),
checking `fill_char` before `start` (`unicode_fill('abc', -1, 0, 0x110000)` raises
`IndexError`), checking modifiability last (`unicode_fill('', -1, 0, 0x78)` raises
`SystemError`: `''` is the immortal singleton), accepting a hashed string (`PyUnicode_Fill` on a
fresh string after `PyObject_Hash` raises `SystemError`), the canonical maximum instead of the
kind's (`unicode_fill('abc', 0, 1, 0x80)` raises `ValueError`). -/
def FillExact : Prop :=
  (∀ (tp : String) (start length : Int) (fill : Nat),
    pyUnicodeFill (.other tp) start length fill = .error (badCall 10231)) ∧
  ∀ (u : FStr) (start length : Int) (fill : Nat),
    (∀ x ∈ u.units, x ≤ u.kind.maxChar) → u.units.length < 2 ^ 62 →
    -(2 ^ 63) ≤ start → start < 2 ^ 63 → -(2 ^ 63) ≤ length → length < 2 ^ 63 →
    pyUnicodeFill (.str u) start length fill =
      if ¬ (u.tp = "str" ∧ u.flags.refcnt = 1 ∧ u.flags.hash = -1 ∧ u.flags.interned = false) then
        .error (.named "SystemError" "Cannot modify a string currently used")
      else if start < 0 then .error (.indexError "string index out of range")
      else if fill > u.kind.maxChar then
        .error (.valueError "fill character is bigger than the string maximum character")
      else .ok (some (max 0 (min (u.units.length : Int) (start + length) - start),
        fillRange u.units start length fill))

theorem isModifiable_iff (u : FStr) :
    isModifiable u.obj u.flags = true ↔
      (u.tp = "str" ∧ u.flags.refcnt = 1 ∧ u.flags.hash = -1 ∧ u.flags.interned = false) := by
  unfold isModifiable FStr.obj
  simp only
  split <;> rename_i h1
  · simp [h1]
  · split <;> rename_i h2
    · simp [h2]
    · split <;> rename_i h3
      · simp [h3]
      · split <;> rename_i h4 <;> simp_all

theorem fillExact_proven : FillExact := by
  refine ⟨fun _ _ _ _ => rfl, ?_⟩
  intro u start length fill hu hlen hs1 hs2 hl1 hl2
  unfold pyUnicodeFill checkModifiable
  by_cases hm : isModifiable u.obj u.flags = true
  · have hm' := (isModifiable_iff u).1 hm
    rw [if_neg (by simpa using hm')]
    simp only [hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hst : start < 0
    · simp [hst, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
    by_cases hfc : fill > u.kind.maxChar
    · simp [hst, hfc, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
    simp only [hst, hfc, ↓reduceIte, bind, Except.bind, pure, Except.pure]
    by_cases hp : min ((u.units.length : Int) - start) length ≤ 0
    · rw [if_pos hp]
      have hmx : max 0 (min (u.units.length : Int) (start + length) - start) = 0 := by
        rcases Int.le_total ((u.units.length : Int) - start) length with h | h
        · rw [Int.min_eq_left h] at hp
          rw [Int.min_eq_left (by omega)]; omega
        · rw [Int.min_eq_right h] at hp
          rw [Int.max_eq_left]; omega
      rw [hmx, fillRange_noop _ _ _ _ (fun i hi => by
        rcases Int.le_total ((u.units.length : Int) - start) length with h | h
        · rw [Int.min_eq_left h] at hp; omega
        · rw [Int.min_eq_right h] at hp; omega)]
    · rw [if_neg hp]
      have hpos : 0 < min ((u.units.length : Int) - start) length := by omega
      have hle1 : min ((u.units.length : Int) - start) length ≤ (u.units.length : Int) - start :=
        Int.min_le_left _ _
      have hle2 : min ((u.units.length : Int) - start) length ≤ length := Int.min_le_right _ _
      have hff := fastFillExact_proven u start.toNat (min ((u.units.length : Int) - start) length)
        fill (by omega) (by omega) (by omega) (by omega)
      rw [hff, if_neg (by omega)]
      simp only [Option.map_some]
      rw [clamp_eq _ _ _ (by omega) hpos]
      congr 3
      unfold fillRange
      apply mapIdx_congr'
      intro i hi
      by_cases hc : start ≤ (i : Int) ∧ (i : Int) < start + length
      · rw [if_pos (by omega), if_pos hc]
      · rw [if_neg (by omega), if_neg hc]
  · have hm' : ¬ (u.tp = "str" ∧ u.flags.refcnt = 1 ∧ u.flags.hash = -1 ∧ u.flags.interned = false) :=
      fun h => hm ((isModifiable_iff u).2 h)
    rw [if_pos hm']
    simp [hm, bind, Except.bind]

/-! ## `PyUnicode_Concat` -/

/-- The empty-string singleton is the exact `str` `''`. -/
def SingletonInv (E : Nat) (o : CObj) : Prop := o.id = E → o = .str E "str" []

/-- The smallest size limit of `PyUnicode_New` (4-byte kind). -/
def newLimit : Int := (ssizeMax - 56) / 4 - 1

theorem newSizes_cases (mc : Nat) : newSizes mc = (1, 40) ∨ newSizes mc = (1, 56) ∨
    newSizes mc = (2, 56) ∨ newSizes mc = (4, 56) := by
  unfold newSizes asciiStructSize compactStructSize
  split
  · simp
  · split
    · simp
    · split <;> simp

theorem pyUnicodeNew_err (n mc : Nat) (e : PyExc) (hm : mc ≤ 0x10FFFF)
    (h : pyUnicodeNew n mc = .error e) : e = memoryError := by
  unfold pyUnicodeNew at h
  generalize newSizes mc = p at h
  obtain ⟨cs, ss⟩ := p
  have hmu : ¬ (mc ≥ 65536 ∧ mc > maxUnicode) := by unfold maxUnicode; omega
  have hn : ¬ ((n : Int) < 0) := by omega
  simp only [hmu, hn, ↓reduceIte] at h
  split at h
  · cases h
  · split at h
    · cases h; rfl
    · cases h

theorem pyUnicodeNew_ok (n mc : Nat) (hm : mc ≤ 0x10FFFF) (hn : (n : Int) ≤ newLimit) :
    pyUnicodeNew n mc = .ok () := by
  have hc := newSizes_cases mc
  unfold pyUnicodeNew
  have hmu : ¬ (mc ≥ 65536 ∧ mc > maxUnicode) := by unfold maxUnicode; omega
  have hn0 : ¬ ((n : Int) < 0) := by omega
  unfold newLimit ssizeMax at hn
  rcases hc with h | h | h | h <;> rw [h] <;> simp only [hmu, hn0, ↓reduceIte] <;> split <;>
    first | rfl | (rw [if_neg (by unfold ssizeMax; omega)])

theorem newObj_ok (n maxchar : Nat) (hm : maxchar ≤ 0x10FFFF) (hn : (n : Int) ≤ newLimit) :
    newObj n maxchar true = .ok (newKind n maxchar) := by
  unfold newObj
  rw [pyUnicodeNew_ok n maxchar hm hn]
  simp [bind, Except.bind, pure, Except.pure]

theorem newObj_kind (n maxchar : Nat) (ok : Bool) (k : Kind)
    (h : newObj n maxchar ok = .ok k) : k = newKind n maxchar := by
  unfold newObj at h
  cases hp : pyUnicodeNew n maxchar with
  | error e' => rw [hp] at h; cases h
  | ok _ =>
    rw [hp] at h
    simp only [bind, Except.bind] at h
    split at h
    · cases h
    · simp only [pure, Except.pure] at h; cases h; rfl

theorem newObj_err (n maxchar : Nat) (ok : Bool) (e : PyExc) (hm : maxchar ≤ 0x10FFFF)
    (h : newObj n maxchar ok = .error e) : e = memoryError := by
  unfold newObj at h
  cases hp : pyUnicodeNew n maxchar with
  | error e' =>
    rw [hp] at h
    cases h
    exact pyUnicodeNew_err n maxchar _ hm hp
  | ok _ =>
    rw [hp] at h
    simp only [bind, Except.bind] at h
    split at h
    · cases h; rfl
    · simp only [pure, Except.pure] at h; cases h

theorem maxCharValue_le (s : Str) : maxCharValue s ≤ 0x10FFFF := by
  unfold maxCharValue; cases canonicalKind s <;> decide

/-! ### Kinds and copies -/

theorem maxCharOf_le_valid {s : Str} (h : Str.Valid s) : maxCharOf s ≤ 0x10FFFF :=
  foldl_max_le s 0 _ (Nat.zero_le _) h

/-- `_PyUnicode_FastCopyCharacters` changes nothing when every unit fits the target kind. -/
theorem copyUnits_id (k : Kind) (s : Str) (h : ∀ c ∈ s, c ≤ k.maxChar) : copyUnits k s = s := by
  induction s with
  | nil => rfl
  | cons x xs ih =>
    simp only [copyUnits, List.map_cons] at *
    rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (h x List.mem_cons_self) (maxChar_lt k)),
      ih (fun c hc => h c (List.mem_cons_of_mem _ hc))]

/-- Units of a valid `t` copied into a string of `t`'s canonical kind are kept. -/
theorem copyUnits_sub (t s : Str) (hv : Str.Valid t) (hs : ∀ c ∈ s, c ∈ t) :
    copyUnits (canonicalKind t) s = s :=
  copyUnits_id _ _ (fun c hc => Nat.le_trans (foldl_max_mem t 0 c (hs c hc)) (maxChar_kind t hv))

theorem canonicalKind_nil : canonicalKind [] = .ascii := by decide

/-- `PyUnicode_New(left_len + right_len, max(MAX_CHAR_VALUE(left), MAX_CHAR_VALUE(right)))`
makes exactly the canonical kind of the concatenation. -/
theorem newKind_cat (as bs : Str) (ha : Str.Valid as) (hb : Str.Valid bs) :
    newKind (as.length + bs.length) (max (maxCharValue as) (maxCharValue bs)) =
      canonicalKind (as ++ bs) := by
  unfold newKind
  split
  · rename_i h
    have h1 : as = [] := List.eq_nil_of_length_eq_zero (by omega)
    have h2 : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst h1 h2; decide
  · unfold maxCharValue canonicalKind
    rw [maxCharOf_append]
    exact kind_max _ _ (maxCharOf_le_valid ha) (maxCharOf_le_valid hb)

theorem copyUnits_cat (as bs : Str) (ha : Str.Valid as) (hb : Str.Valid bs) :
    copyUnits (canonicalKind (as ++ bs)) as ++ copyUnits (canonicalKind (as ++ bs)) bs = as ++ bs := by
  have hv : Str.Valid (as ++ bs) := fun c hc => by
    rcases List.mem_append.1 hc with h | h
    · exact ha c h
    · exact hb c h
  rw [copyUnits_sub _ as hv (fun c h => List.mem_append_left _ h),
    copyUnits_sub _ bs hv (fun c h => List.mem_append_right _ h)]

/-- `_PyUnicode_Copy` makes the canonical kind of its operand. -/
theorem newKind_copy (s : Str) : newKind s.length (maxCharValue s) = canonicalKind s := by
  unfold newKind
  split
  · rename_i h; rw [List.eq_nil_of_length_eq_zero h]; decide
  · unfold maxCharValue; exact kindOfMax_maxChar s

theorem kindOfMax_spec (x : Nat) :
    (kindOfMax x = .ascii ∧ x < 128) ∨ (kindOfMax x = .ucs1 ∧ 128 ≤ x ∧ x < 256) ∨
      (kindOfMax x = .ucs2 ∧ 256 ≤ x ∧ x < 65536) ∨ (kindOfMax x = .ucs4 ∧ 65536 ≤ x) := by
  unfold kindOfMax
  split
  · exact Or.inl ⟨rfl, by omega⟩
  · split
    · exact Or.inr (Or.inl ⟨rfl, by omega, by omega⟩)
    · split
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, by omega, by omega⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, by omega⟩))

/-- Under the kind conditions of the in-place branch (:11449-11454), the left's kind is the
canonical kind of the concatenation. -/
theorem kind_absorb (ls rs : Str) (hw : (canonicalKind rs).width ≤ (canonicalKind ls).width)
    (ha : ¬(canonicalKind ls = .ascii ∧ canonicalKind rs ≠ .ascii)) :
    canonicalKind (ls ++ rs) = canonicalKind ls := by
  unfold canonicalKind at *
  rw [maxCharOf_append]
  generalize maxCharOf ls = a at *
  generalize maxCharOf rs = b at *
  rcases Nat.le_total a b with hab | hab
  · rw [Nat.max_eq_right hab]
    rcases kindOfMax_spec a with ⟨ka, ra⟩ | ⟨ka, ra⟩ | ⟨ka, ra⟩ | ⟨ka, ra⟩ <;>
    rcases kindOfMax_spec b with ⟨kb, rb⟩ | ⟨kb, rb⟩ | ⟨kb, rb⟩ | ⟨kb, rb⟩ <;>
    simp only [ka, kb] at hw ha ⊢ <;>
    first
      | omega
      | (simp at ha; done)
      | (simp [Kind.width] at hw; done)
  · rw [Nat.max_eq_left hab]

/-! ## `PyUnicode_Concat` -/

theorem fromObject_str (i : Nat) (tp : String) (s : Str) (ok : Bool) :
    fromObject (.str i tp s) ok =
      if tp = "str" then .ok (.same (.str i tp s))
      else match newObj s.length (maxCharValue s) ok with
        | .ok k => .ok (.fresh k (copyUnits k s))
        | .error e => .error e := by
  simp only [fromObject, unicodeCopy]
  split
  · rfl
  · cases newObj s.length (maxCharValue s) ok <;> rfl

/-- A `str` subclass instance copied by `PyUnicode_FromObject` is an exact `str` of its
canonical kind holding the same characters. -/
theorem fromObject_copy (i : Nat) (tp : String) (s : Str) (ok : Bool) (hv : Str.Valid s)
    (r : CRes) (h : fromObject (.str i tp s) ok = .ok r) :
    r = .same (.str i tp s) ∨ r = .fresh (canonicalKind s) s := by
  rw [fromObject_str] at h
  split at h
  · cases h; exact Or.inl rfl
  · cases hn : newObj s.length (maxCharValue s) ok with
    | error e => rw [hn] at h; cases h
    | ok k =>
      rw [hn] at h; cases h
      have hk := newObj_kind _ _ _ _ hn
      rw [newKind_copy] at hk
      subst hk
      rw [copyUnits_sub s s hv (fun _ h => h)]
      exact Or.inr rfl

theorem concat_strs (ai bi : Nat) (atp btp : String) (as bs : Str) (E : Nat) (ok : Bool) :
    concat (.str ai atp as) (.str bi btp bs) E ok =
      if ai = E then fromObject (.str bi btp bs) ok
      else if bi = E then fromObject (.str ai atp as) ok
      else if (as.length : Int) > ssizeMax - bs.length then
        .error (.overflowError "strings are too large to concat")
      else match newObj (as.length + bs.length) (max (maxCharValue as) (maxCharValue bs)) ok with
        | .ok k => .ok (.fresh k (copyUnits k as ++ copyUnits k bs))
        | .error e => .error e := by
  unfold concat
  simp only [ensureUnicodeC, CObj.id, bind, Except.bind, pure, Except.pure]
  by_cases h1 : ai = E
  · simp only [h1, ↓reduceIte]
  by_cases h2 : bi = E
  · simp only [h1, h2, ↓reduceIte]
  simp only [h1, h2, ↓reduceIte]
  split
  · rfl
  · cases newObj (as.length + bs.length) (max (maxCharValue as) (maxCharValue bs)) ok <;> rfl

/-- The general branch of `PyUnicode_Concat` (:11384-11404) yields the canonical kind of
`left + right` holding `left + right`. -/
theorem concat_fresh (as bs : Str) (ok : Bool) (ha : Str.Valid as) (hb : Str.Valid bs) (k : Kind)
    (h : newObj (as.length + bs.length) (max (maxCharValue as) (maxCharValue bs)) ok = .ok k) :
    CRes.fresh k (copyUnits k as ++ copyUnits k bs) = .fresh (canonicalKind (as ++ bs)) (as ++ bs) := by
  have hk := newObj_kind _ _ _ _ h
  rw [newKind_cat as bs ha hb] at hk
  subst hk
  rw [copyUnits_cat as bs ha hb]

/-- `PyUnicode_Concat(left, right)` (:11359-11405) with `PyUnicode_FromObject` (:3448-3464) and
`_PyUnicode_Copy` (:2435-2455), for every pair of objects and both outcomes of
`PyObject_Malloc`: a non-`str` left raises `TypeError('must be str, not T')` (checked first),
then a non-`str` right raises `TypeError('can only concatenate str (not "T") to str')` (type
name cut to 200 UTF-8 bytes). For two strings every success is an exact `str` holding
`left + right` stored in the canonical kind of `left + right` (`PyUnicode_KIND` with the ASCII
flag): the empty-singleton shortcuts return the other operand itself when it is an exact `str`
(a `str` subclass instance is copied into its own kind), and otherwise the result is a new
object whose kind is the wider of the two operands' kinds (:11393-11398), never narrower (no
character truncated by the copy) and never wider; the only errors are `MemoryError` and, for
lengths summing past `PY_SSIZE_T_MAX`, `OverflowError('strings are too large to concat')`; and
when the allocation succeeds and the result fits `PyUnicode_New`'s limit it succeeds. Type
invariants: the object with identity `E` is the singleton `''`; every `str` holds code points
(`Str.Valid`).

Wrong functions this rejects on 3.15.2 (through `_testlimitedcapi.unicode_concat`):
`fun _ => .error`; `maxchar := MAX_CHAR_VALUE(left)` (`'a' + 'é'` is stored ASCII, `'a' + 'Ā'`
truncated to `'a\x00'`); `maxchar := 0x10FFFF` (`'a' + 'b'` stored UCS-4: the kind read from
the object's state is 0); copying an exact operand (`unicode_concat('', s) is s` for a fresh
`s`); returning a `str` subclass operand itself (`type(unicode_concat('', SccStr('x'))) is
str`); `right + left` (`unicode_concat('a', 'b') == 'ab'`); checking the right operand first
(`unicode_concat(1, 1)` says 'must be str, not int'); the type name uncut (a 250-character type
name is cut to 200). -/
def ConcatExact : Prop :=
  ∀ (a b : CObj) (E : Nat) (mallocOk : Bool), SingletonInv E a → SingletonInv E b →
    (∀ i tp fq, a = .other i tp fq →
      concat a b E mallocOk = .error (.typeError s!"must be str, not {fq}")) ∧
    (∀ ai atp as bi tp fq, a = .str ai atp as → b = .other bi tp fq →
      concat a b E mallocOk =
        .error (.typeError s!"can only concatenate str (not \"{tp200 tp}\") to str")) ∧
    (∀ ai atp as bi btp bs, a = .str ai atp as → b = .str bi btp bs →
      Str.Valid as → Str.Valid bs →
      (∀ r, concat a b E mallocOk = .ok r →
        r.value = some (as ++ bs) ∧ r.exact = true ∧ r.kind = some (canonicalKind (as ++ bs)) ∧
          (r = .same a ∨ r = .same b ∨ r = .fresh (canonicalKind (as ++ bs)) (as ++ bs))) ∧
      (ai ≠ E → bi ≠ E → ∀ r, concat a b E mallocOk = .ok r →
        r = .fresh (canonicalKind (as ++ bs)) (as ++ bs)) ∧
      (∀ e, concat a b E mallocOk = .error e →
        e = memoryError ∨ (e = .overflowError "strings are too large to concat" ∧ ai ≠ E ∧ bi ≠ E ∧
          (as.length + bs.length : Int) > ssizeMax)) ∧
      (ai = E → btp = "str" → concat a b E mallocOk = .ok (.same b)) ∧
      (ai ≠ E → bi = E → atp = "str" → concat a b E mallocOk = .ok (.same a)) ∧
      (mallocOk = true → (as.length + bs.length : Int) ≤ newLimit →
        ∃ r, concat a b E mallocOk = .ok r))

theorem concatExact_proven : ConcatExact := by
  intro a b E ok ha hb
  refine ⟨?_, ?_, ?_⟩
  · intro i tp fq rfl; rfl
  · intro ai atp as bi tp fq rfl rfl; rfl
  intro ai atp as bi btp bs hae hbe hva hvb
  subst hae hbe
  have hm1 := maxCharValue_le as
  have hm2 := maxCharValue_le bs
  have hlim : newLimit < ssizeMax := by unfold newLimit ssizeMax; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r h
    rw [concat_strs] at h
    by_cases h1 : ai = E
    · rw [if_pos h1] at h
      have := ha h1; cases this
      rcases fromObject_copy _ _ _ _ hvb r h with rfl | rfl
      · by_cases ht : btp = "str"
        · subst ht; simp [CRes.value, CRes.exact, CRes.kind]
        · rw [fromObject_str, if_neg ht] at h
          cases hn : newObj bs.length (maxCharValue bs) ok with
          | error e => rw [hn] at h; cases h
          | ok _ => rw [hn] at h; cases h
      · simp [CRes.value, CRes.exact, CRes.kind]
    rw [if_neg h1] at h
    by_cases h2 : bi = E
    · rw [if_pos h2] at h
      have := hb h2; cases this
      rcases fromObject_copy _ _ _ _ hva r h with rfl | rfl
      · by_cases ht : atp = "str"
        · subst ht; simp [CRes.value, CRes.exact, CRes.kind]
        · rw [fromObject_str, if_neg ht] at h
          cases hn : newObj as.length (maxCharValue as) ok with
          | error e => rw [hn] at h; cases h
          | ok _ => rw [hn] at h; cases h
      · simp [CRes.value, CRes.exact, CRes.kind]
    rw [if_neg h2] at h
    split at h
    · cases h
    · cases hn : newObj (as.length + bs.length) (max (maxCharValue as) (maxCharValue bs)) ok with
      | error e => rw [hn] at h; cases h
      | ok k =>
        rw [hn] at h; cases h
        rw [concat_fresh as bs ok hva hvb k hn]
        simp [CRes.value, CRes.exact, CRes.kind]
  · intro h1 h2 r h
    rw [concat_strs, if_neg h1, if_neg h2] at h
    split at h
    · cases h
    · cases hn : newObj (as.length + bs.length) (max (maxCharValue as) (maxCharValue bs)) ok with
      | error e => rw [hn] at h; cases h
      | ok k => rw [hn] at h; cases h; exact concat_fresh as bs ok hva hvb k hn
  · intro e h
    rw [concat_strs] at h
    by_cases h1 : ai = E
    · rw [if_pos h1, fromObject_str] at h
      by_cases ht : btp = "str"
      · rw [if_pos ht] at h; cases h
      · rw [if_neg ht] at h
        cases hn : newObj bs.length (maxCharValue bs) ok with
        | error e' => rw [hn] at h; cases h; exact Or.inl (newObj_err _ _ _ _ hm2 hn)
        | ok _ => rw [hn] at h; cases h
    rw [if_neg h1] at h
    by_cases h2 : bi = E
    · rw [if_pos h2, fromObject_str] at h
      by_cases ht : atp = "str"
      · rw [if_pos ht] at h; cases h
      · rw [if_neg ht] at h
        cases hn : newObj as.length (maxCharValue as) ok with
        | error e' => rw [hn] at h; cases h; exact Or.inl (newObj_err _ _ _ _ hm1 hn)
        | ok _ => rw [hn] at h; cases h
    rw [if_neg h2] at h
    split at h
    · cases h; exact Or.inr ⟨rfl, h1, h2, by omega⟩
    · cases hn : newObj (as.length + bs.length) (max (maxCharValue as) (maxCharValue bs)) ok with
      | error e' => rw [hn] at h; cases h; exact Or.inl (newObj_err _ _ _ _ (Nat.max_le.2 ⟨hm1, hm2⟩) hn)
      | ok _ => rw [hn] at h; cases h
  · intro h1 ht
    rw [concat_strs, if_pos h1, fromObject_str, if_pos ht]
  · intro h1 h2 ht
    rw [concat_strs, if_neg h1, if_pos h2, fromObject_str, if_pos ht]
  · intro hok hn
    subst hok
    rw [concat_strs]
    by_cases h1 : ai = E
    · have := ha h1; cases this
      rw [if_pos rfl, fromObject_str]
      split
      · exact ⟨_, rfl⟩
      · rw [newObj_ok _ _ hm2 (by simp at hn; omega)]; exact ⟨_, rfl⟩
    rw [if_neg h1]
    by_cases h2 : bi = E
    · have := hb h2; cases this
      rw [if_pos rfl, fromObject_str]
      split
      · exact ⟨_, rfl⟩
      · rw [newObj_ok _ _ hm1 (by simp at hn; omega)]; exact ⟨_, rfl⟩
    rw [if_neg h2, if_neg (by omega), newObj_ok _ _ (Nat.max_le.2 ⟨hm1, hm2⟩) (by push_cast; omega)]
    exact ⟨_, rfl⟩

/-! ## `PyUnicode_Append` and `PyUnicode_AppendAndDel` -/

/-- The condition of the in-place branch of `PyUnicode_Append`, :11447-11454, spelled out on the
modelled state: `_PyUnicode_IsModifiable(left)` (:1748-1766: an exact `str`, one reference, no
cached hash, not interned), `PyUnicode_CheckExact(right)`, `PyUnicode_KIND(right) <=
PyUnicode_KIND(left)`, and not ASCII `+=` non-ASCII. -/
def AppendGuard (ltp rtp : String) (ls rs : Str) (f : SFlags) : Prop :=
  ltp = "str" ∧ f.refcnt = 1 ∧ f.hash = -1 ∧ f.interned = false ∧ rtp = "str" ∧
    (canonicalKind rs).width ≤ (canonicalKind ls).width ∧
    ¬(canonicalKind ls = .ascii ∧ canonicalKind rs ≠ .ascii)

theorem inPlace_iff (li : Nat) (ltp rtp : String) (ls rs : Str) (f : SFlags) :
    inPlace (.str li ltp ls) f rtp ls rs = true ↔ AppendGuard ltp rtp ls rs f := by
  have hm := isModifiable_iff ⟨li, ltp, .ascii, ls, f⟩
  simp only [FStr.obj] at hm
  unfold inPlace AppendGuard kindWidth isAsciiS
  simp only [Bool.and_eq_true, hm, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true',
    Bool.and_eq_false_iff, Bool.not_eq_false]
  constructor
  · rintro ⟨⟨⟨⟨h1, h2, h3, h4⟩, h5⟩, h6⟩, h7⟩
    refine ⟨h1, h2, h3, h4, h5, h6, ?_⟩
    rintro ⟨ha, hb⟩
    rcases h7 with h7 | h7
    · exact absurd ha (by simpa using h7)
    · exact hb (by simpa using h7)
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨⟨⟨⟨h1, h2, h3, h4⟩, h5⟩, h6⟩, ?_⟩
    by_cases ha : canonicalKind ls = .ascii
    · exact Or.inr (by simpa using Classical.not_not.1 (fun hb => h7 ⟨ha, hb⟩))
    · exact Or.inl (by simpa using ha)

/-- The in-place branch (:11456-11461) under its guard: `*p_left` is the left grown to hold
`left + right` in its own kind, or unchanged for an empty right. -/
theorem resizeAppend_guard (li : Nat) (ltp rtp : String) (ls rs : Str) (f : SFlags) (E : Nat)
    (ok : Bool) (hva : Str.Valid ls) (hv : Str.Valid rs) (hg : AppendGuard ltp rtp ls rs f)
    (res : CRes) (h : resizeAppend (.str li ltp ls) f ls rs E ok = some res) :
    res = .grown (.str li ltp ls) (ls ++ rs) ∨ (rs = [] ∧ res = .same (.str li ltp ls)) := by
  obtain ⟨h1, h2, h3, h4, -, hw, hasc⟩ := hg
  have hm : isModifiable (.str li ltp ls) f = true :=
    (isModifiable_iff ⟨li, ltp, .ascii, ls, f⟩).2 ⟨h1, h2, h3, h4⟩
  unfold resizeAppend unicodeResize at h
  by_cases he : ls.length = ls.length + rs.length
  · have hr : rs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hr
    rw [if_pos he] at h
    simp only [Option.map_some] at h
    cases h
    exact Or.inr ⟨rfl, rfl⟩
  rw [if_neg he, if_neg (by omega), hm] at h
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · simp only [Option.map_some, Option.some.injEq] at h
      subst h
      have hr : rs ≠ [] := fun hr => he (by simp [hr])
      unfold copyTail
      rw [if_neg hr]
      simp only
      have hvc : Str.Valid (ls ++ rs) := fun c hc => by
        rcases List.mem_append.1 hc with h | h
        · exact hva c h
        · exact hv c h
      have hk := kind_absorb ls rs hw hasc
      rw [← hk, copyUnits_sub (ls ++ rs) rs hvc (fun c h => List.mem_append_right _ h)]
      exact Or.inl rfl

theorem resizeAppend_none_or (li : Nat) (ltp : String) (ls rs : Str) (f : SFlags) (E : Nat)
    (hm : isModifiable (.str li ltp ls) f = true)
    (hn : ((ls.length + rs.length : Nat) : Int) ≤ newLimit) :
    ∃ res, resizeAppend (.str li ltp ls) f ls rs E true = some res := by
  unfold resizeAppend unicodeResize
  by_cases h1 : ls.length = ls.length + rs.length
  · rw [if_pos h1]; exact ⟨_, rfl⟩
  rw [if_neg h1, if_neg (by omega), hm]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [pyUnicodeNew_ok _ _ (maxCharValue_le ls) hn]
  exact ⟨_, rfl⟩

theorem append_strs (li ri : Nat) (ltp rtp : String) (ls rs : Str) (pending : Option PyExc)
    (f : SFlags) (E : Nat) (ok : Bool) :
    append (some (some (.str li ltp ls))) (some (.str ri rtp rs)) pending f E ok =
      if li = E then ⟨some (.same (.str ri rtp rs)), pending⟩
      else if ri = E then ⟨some (.same (.str li ltp ls)), pending⟩
      else if (ls.length : Int) > ssizeMax - rs.length then
        aFail (.overflowError "strings are too large to concat")
      else if inPlace (.str li ltp ls) f rtp ls rs then
        match resizeAppend (.str li ltp ls) f ls rs E ok with
        | some res => ⟨some res, pending⟩
        | none => aFail memoryError
      else
        match newObj (ls.length + rs.length) (max (maxCharValue ls) (maxCharValue rs)) ok with
        | .ok k => ⟨some (.fresh k (copyUnits k ls ++ copyUnits k rs)), pending⟩
        | .error e => aFail e := rfl

/-- What `PyUnicode_Append` leaves in `*p_left` for two strings, neither the empty singleton:
the left grown in place exactly under the guard of :11447-11454 (or kept, for an empty right),
else a new object of the canonical kind of `left + right`. -/
theorem append_path (li ri : Nat) (ltp rtp : String) (ls rs : Str) (pending : Option PyExc)
    (f : SFlags) (E : Nat) (ok : Bool) (hva : Str.Valid ls) (hvb : Str.Valid rs)
    (h1 : li ≠ E) (h2 : ri ≠ E) (x : CRes)
    (hx : (append (some (some (.str li ltp ls))) (some (.str ri rtp rs)) pending f E ok).left =
      some x) :
    (AppendGuard ltp rtp ls rs f →
        x = .grown (.str li ltp ls) (ls ++ rs) ∨ (rs = [] ∧ x = .same (.str li ltp ls))) ∧
      (¬AppendGuard ltp rtp ls rs f → x = .fresh (canonicalKind (ls ++ rs)) (ls ++ rs)) := by
  rw [append_strs, if_neg h1, if_neg h2] at hx
  split at hx
  · simp [aFail] at hx
  by_cases hg : AppendGuard ltp rtp ls rs f
  · have hip := (inPlace_iff li ltp rtp ls rs f).2 hg
    rw [if_pos hip] at hx
    refine ⟨fun _ => ?_, fun hng => absurd hg hng⟩
    cases hres : resizeAppend (.str li ltp ls) f ls rs E ok with
    | none => rw [hres] at hx; simp [aFail] at hx
    | some res =>
      rw [hres] at hx
      simp only [Option.some.injEq] at hx
      subst hx
      exact resizeAppend_guard li ltp rtp ls rs f E ok hva hvb hg res hres
  · have hip : inPlace (.str li ltp ls) f rtp ls rs = false := by
      cases h : inPlace (.str li ltp ls) f rtp ls rs
      · rfl
      · exact absurd ((inPlace_iff li ltp rtp ls rs f).1 h) hg
    rw [if_neg (by simp [hip])] at hx
    refine ⟨fun hg' => absurd hg' hg, fun _ => ?_⟩
    cases hn : newObj (ls.length + rs.length) (max (maxCharValue ls) (maxCharValue rs)) ok with
    | error e => rw [hn] at hx; simp [aFail] at hx
    | ok k =>
      rw [hn] at hx
      simp only [Option.some.injEq] at hx
      subst hx
      exact concat_fresh ls rs ok hva hvb k hn

/-- The value and kind of what `append_path` says `*p_left` is. -/
theorem append_facts (li ri : Nat) (ltp rtp : String) (ls rs : Str) (f : SFlags)
    (hva : Str.Valid ls) (hvb : Str.Valid rs) (x : CRes)
    (hp : (AppendGuard ltp rtp ls rs f →
        x = .grown (.str li ltp ls) (ls ++ rs) ∨ (rs = [] ∧ x = .same (.str li ltp ls))) ∧
      (¬AppendGuard ltp rtp ls rs f → x = .fresh (canonicalKind (ls ++ rs)) (ls ++ rs))) :
    x.value = some (ls ++ rs) ∧ x.kind = some (canonicalKind (ls ++ rs)) ∧
      (x = .same (.str ri rtp rs) ∨ x = .same (.str li ltp ls) ∨
        x = .grown (.str li ltp ls) (ls ++ rs) ∨
        x = .fresh (canonicalKind (ls ++ rs)) (ls ++ rs)) := by
  by_cases hg : AppendGuard ltp rtp ls rs f
  · rcases hp.1 hg with rfl | ⟨rfl, rfl⟩
    · obtain ⟨-, -, -, -, -, hw, hasc⟩ := hg
      exact ⟨rfl, by simp only [CRes.kind]; rw [kind_absorb ls rs hw hasc],
        Or.inr (Or.inr (Or.inl rfl))⟩
    · exact ⟨by simp [CRes.value], by simp [CRes.kind], Or.inr (Or.inl rfl)⟩
  · rw [hp.2 hg]
    exact ⟨rfl, rfl, Or.inr (Or.inr (Or.inr rfl))⟩

/-- `PyUnicode_Append(p_left, right)` (:11408-11482) with `_PyUnicode_IsModifiable`
(:1748-1766), `unicode_resize` (:1769-1807), `resize_copy` (:1058-1071),
`_PyUnicode_ResizeCompact` (:1074-1133) and `_PyUnicode_FastCopyCharacters` (:1528-1533), and
`PyUnicode_AppendAndDel(pleft, right)` (:11485-11489), for every `p_left`, `*p_left`, `right`,
pending error, state of `*p_left` (exact type, reference count, cached hash, interned) and
outcome of the allocator: a NULL `p_left` sets `SystemError` (bad internal call, line 11416)
unless an error is already set, and nothing else; a NULL or non-`str` operand clears `*p_left`
and sets the line-11423 `SystemError` unless an error is set. For two strings: an
empty-singleton left is replaced by `right` itself (even a `str` subclass instance), an
empty-singleton right leaves `*p_left`; otherwise either `*p_left` holds `left + right` stored
in the canonical kind of `left + right` with the error indicator untouched, or `*p_left` is
cleared with `MemoryError` or, for lengths summing past `PY_SSIZE_T_MAX`, `OverflowError`.
Which branch runs is pinned: the left is grown in place (keeping its own kind) exactly when it
is an exact, singly referenced, unhashed, uninterned `str`, the right is an exact `str` whose
kind is no wider than the left's, and it is not ASCII `+=` non-ASCII (`AppendGuard`; an empty
right then leaves the left as it is); otherwise `*p_left` is a new object of the canonical kind
of `left + right`. With a working allocator and a result within `PyUnicode_New`'s limit it
succeeds with an exact `str`. `PyUnicode_AppendAndDel` does the same and releases the reference
to `right` exactly when it is not NULL. Type invariants: the object with identity `E` is the
singleton `''`; every `str` holds code points (`Str.Valid`).

Scope limit: the identity of a left grown in place (`PyObject_Realloc` may move it; its only
reference is `*p_left`), recorded as `.grown`.

Wrong functions this rejects on 3.15.2 (`_testlimitedcapi.unicode_append`,
`unicode_appendanddel`, and `ctypes` with raw pointers; kinds read from the object's state):
`inPlace := true` (a hashed or doubly referenced left would be grown, and ASCII `'ab' += 'é'`
or `'ab' += 'Ā'` copied into the 1-byte ASCII left: kind 0, or `'ab\x00'`); `inPlace := false`
(a fresh left would never be grown); the guard without the ASCII clause (`'ab' += 'é'` gives
kind 1, not an ASCII-flagged left); the guard without the kind clause (`'ab' += 'Ā'` truncated);
`maxchar := MAX_CHAR_VALUE(left)` in the new-object branch (a hashed `'ab'` `+= 'Ā'` keeps
`'Ā'`, kind 2); `maxchar := 0x10FFFF` (kind 4 for `'ab' + 'cd'` on a hashed left); copying a
`str`-subclass right onto an empty left (`type(unicode_append('', SccStr('x')))` is `SccStr`);
keeping `*p_left` on error (`unicode_append('a', 1)` returns NULL with the error); the line-11423
message for a NULL `p_left` (it is 11416); not releasing `right` in `AppendAndDel` (the
wrapper's `Py_XINCREF` is balanced: refcount unchanged); `right + left`. -/
def AppendExact : Prop :=
  ∀ (pLeft : Option (Option CObj)) (right : Option CObj) (pending : Option PyExc) (f : SFlags)
    (E : Nat) (mallocOk : Bool),
    (∀ l, pLeft = some (some l) → SingletonInv E l) → (∀ r, right = some r → SingletonInv E r) →
    (pLeft = none →
      append pLeft right pending f E mallocOk = ⟨none, some (pending.getD (badCall 11416))⟩) ∧
    (∀ l, pLeft = some l →
      (∀ li ltp ls ri rtp rs, l = some (.str li ltp ls) → right = some (.str ri rtp rs) → False) →
      append pLeft right pending f E mallocOk = ⟨none, some (pending.getD (badCall 11423))⟩) ∧
    (∀ li ltp ls ri rtp rs, pLeft = some (some (.str li ltp ls)) → right = some (.str ri rtp rs) →
      Str.Valid ls → Str.Valid rs →
      (((append pLeft right pending f E mallocOk).err = pending ∧
          ∃ x, (append pLeft right pending f E mallocOk).left = some x ∧
            x.value = some (ls ++ rs) ∧ x.kind = some (canonicalKind (ls ++ rs)) ∧
            (x = .same (.str ri rtp rs) ∨ x = .same (.str li ltp ls) ∨
              x = .grown (.str li ltp ls) (ls ++ rs) ∨
              x = .fresh (canonicalKind (ls ++ rs)) (ls ++ rs))) ∨
        ((append pLeft right pending f E mallocOk).left = none ∧
          ((append pLeft right pending f E mallocOk).err = some memoryError ∨
            ((append pLeft right pending f E mallocOk).err =
                some (.overflowError "strings are too large to concat") ∧
              (ls.length + rs.length : Int) > ssizeMax)))) ∧
      (li = E → append pLeft right pending f E mallocOk = ⟨some (.same (.str ri rtp rs)), pending⟩) ∧
      (li ≠ E → ri = E →
        append pLeft right pending f E mallocOk = ⟨some (.same (.str li ltp ls)), pending⟩) ∧
      (li ≠ E → ri ≠ E → ∀ x, (append pLeft right pending f E mallocOk).left = some x →
        (AppendGuard ltp rtp ls rs f →
            x = .grown (.str li ltp ls) (ls ++ rs) ∨ (rs = [] ∧ x = .same (.str li ltp ls))) ∧
          (¬AppendGuard ltp rtp ls rs f → x = .fresh (canonicalKind (ls ++ rs)) (ls ++ rs))) ∧
      (li ≠ E → ri ≠ E → mallocOk = true → (ls.length + rs.length : Int) ≤ newLimit →
        (append pLeft right pending f E mallocOk).err = pending ∧
          ∃ x, (append pLeft right pending f E mallocOk).left = some x ∧
            x.value = some (ls ++ rs) ∧ x.exact = true)) ∧
    appendAndDel pLeft right pending f E mallocOk =
      (append pLeft right pending f E mallocOk, right.isSome)

theorem appendExact_proven : AppendExact := by
  intro pLeft right pending f E ok hl hr
  refine ⟨fun h => by subst h; rfl, ?_, ?_, rfl⟩
  · intro l hpl hns
    subst hpl
    rcases l with _ | (⟨li, ltp, ls⟩ | ⟨_, _, _⟩) <;>
      rcases right with _ | (⟨ri, rtp, rs⟩ | ⟨_, _, _⟩) <;>
      first | rfl | exact (hns _ _ _ _ _ _ rfl rfl).elim
  intro li ltp ls ri rtp rs hpl hrt hva hvb
  subst hpl hrt
  have ha := hl _ rfl
  have hb := hr _ rfl
  have hm1 := maxCharValue_le ls
  have hm2 := maxCharValue_le rs
  have hlim : newLimit < ssizeMax := by unfold newLimit ssizeMax; omega
  refine ⟨?_, ?_, ?_, fun h1 h2 x hx => append_path li ri ltp rtp ls rs pending f E ok hva hvb h1 h2 x hx, ?_⟩
  · by_cases h1 : li = E
    · have := ha h1; cases this
      rw [append_strs, if_pos rfl]
      exact Or.inl ⟨rfl, _, rfl, by simp [CRes.value], by simp [CRes.kind], Or.inl rfl⟩
    by_cases h2 : ri = E
    · have := hb h2; cases this
      rw [append_strs, if_neg h1, if_pos rfl]
      exact Or.inl ⟨rfl, _, rfl, by simp [CRes.value], by simp [CRes.kind],
        Or.inr (Or.inl rfl)⟩
    by_cases h3 : (ls.length : Int) > ssizeMax - rs.length
    · rw [append_strs, if_neg h1, if_neg h2, if_pos h3]
      exact Or.inr ⟨rfl, Or.inr ⟨rfl, by omega⟩⟩
    have hp := fun x hx => append_path li ri ltp rtp ls rs pending f E ok hva hvb h1 h2 x hx
    rw [append_strs, if_neg h1, if_neg h2, if_neg h3] at hp ⊢
    cases hip : inPlace (.str li ltp ls) f rtp ls rs
    · simp only [hip, Bool.false_eq_true, ↓reduceIte] at hp ⊢
      cases hn : newObj (ls.length + rs.length) (max (maxCharValue ls) (maxCharValue rs)) ok with
      | error e =>
        refine Or.inr ⟨rfl, Or.inl ?_⟩
        show some e = some memoryError
        rw [newObj_err _ _ _ _ (Nat.max_le.2 ⟨hm1, hm2⟩) hn]
      | ok k =>
        simp only [hn] at hp
        exact Or.inl ⟨rfl, _, rfl, append_facts li ri ltp rtp ls rs f hva hvb _ (hp _ rfl)⟩
    · simp only [hip, ↓reduceIte] at hp ⊢
      cases hres : resizeAppend (.str li ltp ls) f ls rs E ok with
      | none => exact Or.inr ⟨rfl, Or.inl rfl⟩
      | some res =>
        simp only [hres] at hp
        exact Or.inl ⟨rfl, _, rfl, append_facts li ri ltp rtp ls rs f hva hvb _ (hp _ rfl)⟩
  · intro h1
    rw [append_strs, if_pos h1]
  · intro h1 h2
    rw [append_strs, if_neg h1, if_pos h2]
  · intro h1 h2 hok hn
    subst hok
    rw [append_strs, if_neg h1, if_neg h2, if_neg (by omega)]
    split
    · rename_i hip
      have hm : isModifiable (.str li ltp ls) f = true := by
        unfold inPlace at hip; simp only [Bool.and_eq_true] at hip; exact hip.1.1.1
      obtain ⟨res, hres⟩ := resizeAppend_none_or li ltp ls rs f E hm (by push_cast; omega)
      rw [hres]
      have hg := (inPlace_iff li ltp rtp ls rs f).1 hip
      refine ⟨rfl, res, rfl, ?_⟩
      rcases resizeAppend_guard li ltp rtp ls rs f E true hva hvb hg res hres with rfl | ⟨rfl, rfl⟩
      · exact ⟨rfl, by simp [CRes.exact, hg.1]⟩
      · exact ⟨by simp [CRes.value], by simp [CRes.exact, hg.1]⟩
    · rw [newObj_ok _ _ (Nat.max_le.2 ⟨hm1, hm2⟩) (by push_cast; omega)]
      refine ⟨rfl, _, rfl, ?_, rfl⟩
      rw [concat_fresh ls rs true hva hvb _
        (newObj_ok _ _ (Nat.max_le.2 ⟨hm1, hm2⟩) (by push_cast; omega))]
      rfl

end PyLean.UnicodeObj.CatFill

import PyLean.UnicodeObj.SrApi

/-!
Whole-body theorems for the rows of `SrApi.lean`, each against the documented reading, and after
each the wrong functions it rejects (each witness was run on CPython 3.15.2 by the difftest
slice `srs`, fixed cases).
-/

namespace PyLean.UnicodeObj.SubRepr

open PyLean PyLean.UnicodeObj PyLean.UnicodeObj.CatFill PyLean.UnicodeObj.RepTab

def cannotModify : PyExc := .named "SystemError" "Cannot modify a string currently used"

theorem kindOfMax_maxChar (c : Nat) (h : c ≤ 0x10FFFF) : c ≤ (kindOfMax c).maxChar := by
  unfold kindOfMax
  repeat' split
  all_goals simp only [Kind.maxChar]; omega

theorem one_le_newLimit : ((1 : Nat) : Int) ≤ newLimit := by decide

theorem maxChar_lt (k : Kind) : k.maxChar < 2 ^ (8 * k.width) := by cases k <;> decide

/-! ## `PyUnicode_FromOrdinal` -/

/-- `PyUnicode_FromOrdinal` as documented (C API: "Create a Unicode Object from the given Unicode
code point ordinal. The ordinal must be in range(0x110000). A ValueError is raised in the case it
is not."), with the object it returns: the cached one-character string below 256, else a new
string of the kind of the character. -/
def fromOrdinalSpec (i : Int) : Py TRes :=
  if 0 ≤ i ∧ i < 0x110000 then
    .ok (if i < 256 then .latin1 i.toNat else .fresh (kindOfMax i.toNat) [i.toNat])
  else .error (.valueError "chr() arg not in range(0x110000)")

/-- For every C `int` (every integer, in fact), `PyUnicode_FromOrdinal` is the documented
reading. -/
def FromOrdinalExact : Prop := ∀ i : Int, fromOrdinal i = fromOrdinalSpec i

theorem unicodeCharT_ok (c : Nat) (h : c ≤ 0x10FFFF) :
    unicodeCharT c = .ok (if c < 256 then .latin1 c else .fresh (kindOfMax c) [c]) := by
  unfold unicodeCharT
  by_cases hc : c < 256
  · rw [if_pos hc, if_pos hc]
  · rw [if_neg hc, if_neg hc, newObj_ok 1 c h one_le_newLimit]
    simp only [newKind, Nat.one_ne_zero, if_false]
    rw [copyUnits_id _ _ (fun x hx => by
      simp only [List.mem_singleton] at hx
      subst hx
      exact kindOfMax_maxChar x h)]

theorem fromOrdinalExact_proven : FromOrdinalExact := by
  intro i
  unfold fromOrdinal fromOrdinalSpec maxUnicode
  by_cases h : 0 ≤ i ∧ i < 0x110000
  · rw [if_neg (by omega), if_pos h, unicodeCharT_ok i.toNat (by omega)]
    by_cases h2 : i < 256
    · rw [if_pos (by omega), if_pos h2]
    · rw [if_neg (by omega), if_neg h2]
  · rw [if_pos (by omega), if_neg h]

def FromOrdinalBy (spec : Int → Py TRes) : Prop := ∀ i, fromOrdinal i = spec i

/-- Wrong: the range check one too wide (`<= 0x110000`). Witness `0x110000`: `ValueError` on
3.15.2. -/
def foWide (i : Int) : Py TRes :=
  if 0 ≤ i ∧ i ≤ 0x110000 then .ok (.fresh (kindOfMax i.toNat) [i.toNat]) else fromOrdinalSpec i
/-- Wrong: the cached singletons only for ASCII. Witness `0xE9`: the `LATIN1` singleton on 3.15.2. -/
def foAsciiOnly (i : Int) : Py TRes :=
  if 128 ≤ i ∧ i < 256 then .ok (.fresh .ucs1 [i.toNat]) else fromOrdinalSpec i
/-- Wrong: every character above 255 in the four-byte kind. Witness `0x20AC`: two-byte kind on
3.15.2. -/
def foUcs4 (i : Int) : Py TRes :=
  if 256 ≤ i ∧ i < 0x110000 then .ok (.fresh .ucs4 [i.toNat]) else fromOrdinalSpec i

theorem fromOrdinal_rejects : ¬FromOrdinalBy foWide ∧ ¬FromOrdinalBy foAsciiOnly ∧
    ¬FromOrdinalBy foUcs4 := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := h 0x110000; rw [fromOrdinalExact_proven] at this; revert this; decide
  · have := h 0xE9; rw [fromOrdinalExact_proven] at this; revert this; decide
  · have := h 0x20AC; rw [fromOrdinalExact_proven] at this; revert this; decide

/-! ## `PyUnicode_GetLength` and `PyUnicode_ReadChar` -/

/-- `PyUnicode_GetLength` as documented ("Return the length of the Unicode object, in code points.
On error, set an exception and return -1."): the number of code points of every `str` object,
whatever its kind and whether or not it is a subclass instance; `TypeError('bad argument type for
built-in operation')` for anything else. -/
def getLengthSpec : CArg → Py Int
  | .str o => .ok o.units.length
  | .other => .error badArgument

def GetLengthExact : Prop := ∀ u : CArg, getLength u = getLengthSpec u

theorem getLengthExact_proven : GetLengthExact := by
  intro u; cases u <;> rfl

def GetLengthBy (spec : CArg → Py Int) : Prop := ∀ u, getLength u = spec u

/-- Wrong: the length in bytes of the data (`PyUnicode_GET_DATA_SIZE`). Witness a two-byte `'€'`:
1 on 3.15.2. -/
def glBytes : CArg → Py Int
  | .str o => .ok (o.units.length * o.kind.width)
  | .other => .error badArgument
/-- Wrong: only an exact `str` accepted (`PyUnicode_CheckExact`). Witness an instance of a `str`
subclass: its length on 3.15.2. -/
def glExact : CArg → Py Int
  | .str o => if o.exact then .ok o.units.length else .error badArgument
  | .other => .error badArgument
/-- Wrong: 0 for a non-`str` (no error). Witness `b'ab'`: `TypeError` on 3.15.2. -/
def glZero : CArg → Py Int
  | .str o => .ok o.units.length
  | .other => .ok 0

def euro : UObj := ⟨true, true, .ucs2, [0x20AC], 2, -1, false⟩
def subAb : UObj := ⟨false, false, .ascii, [97, 98], 2, -1, false⟩

theorem getLength_rejects : ¬GetLengthBy glBytes ∧ ¬GetLengthBy glExact ∧ ¬GetLengthBy glZero := by
  refine ⟨fun h => absurd (h (.str euro)) (by decide), fun h => absurd (h (.str subAb)) (by decide),
    fun h => absurd (h .other) (by decide)⟩

/-- `PyUnicode_ReadChar` as documented ("Read a character from a string. This function checks
that unicode is a Unicode object and the index is not out of bounds ... Return character on
success, -1 on error with an exception set."): for every object and every `Py_ssize_t` index,
the code point at that index of a `str` object for `0 <= index < length`, no negative index
counted from the end, `IndexError('string index out of range')` otherwise, and `TypeError` for
a non-`str`. -/
def readCharSpec (u : CArg) (i : Int) : Py Nat :=
  match u with
  | .other => .error badArgument
  | .str o => if h : 0 ≤ i ∧ i < o.units.length then .ok (o.units[i.toNat]'(by omega))
    else .error strIndexError

def ReadCharExact : Prop := ∀ (u : CArg) (i : Int), readChar u i = readCharSpec u i

theorem readCharExact_proven : ReadCharExact := by
  intro u i
  cases u with
  | other => rfl
  | str o =>
    show (if i < 0 ∨ i ≥ o.units.length then _ else _) = (if h : 0 ≤ i ∧ i < o.units.length then _ else _)
    by_cases h : 0 ≤ i ∧ i < o.units.length
    · rw [if_neg (show ¬(i < 0 ∨ i ≥ (o.units.length : Int)) by omega), dif_pos h,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      rfl
    · rw [if_pos (show i < 0 ∨ i ≥ (o.units.length : Int) by omega), dif_neg h]

def ReadCharBy (spec : CArg → Int → Py Nat) : Prop := ∀ u i, readChar u i = spec u i

/-- Wrong: a negative index counted from the end (as `s[i]`). Witness `ReadChar('ab', -1)`:
`IndexError` on 3.15.2. -/
def rcNegative (u : CArg) (i : Int) : Py Nat :=
  match u with
  | .str o => if i < 0 ∧ -i ≤ o.units.length then .ok (o.units.getD (i + o.units.length).toNat 0)
    else readCharSpec u i
  | .other => readCharSpec u i
/-- Wrong: the index bound inclusive. Witness `ReadChar('ab', 2)`: `IndexError` on 3.15.2. -/
def rcInclusive (u : CArg) (i : Int) : Py Nat :=
  match u with
  | .str o => if i = o.units.length then .ok 0 else readCharSpec u i
  | .other => readCharSpec u i
/-- Wrong: the unit read as one byte of the data. Witness `ReadChar('€', 0)`: 8364 on 3.15.2. -/
def rcByte (u : CArg) (i : Int) : Py Nat := (readCharSpec u i).map (· % 256)

theorem readChar_rejects : ¬ReadCharBy rcNegative ∧ ¬ReadCharBy rcInclusive ∧ ¬ReadCharBy rcByte := by
  refine ⟨fun h => absurd (h (.str subAb) (-1)) (by decide), fun h => absurd (h (.str subAb) 2) (by decide),
    fun h => absurd (h (.str euro) 0) (by decide)⟩

/-! ## `PyUnicode_WriteChar` -/

/-- `PyUnicode_WriteChar` as documented ("Write a character to a string. The string must have
been created through PyUnicode_New(). Since Unicode strings are supposed to be immutable, the
string must not be shared, or have been hashed yet. This function checks that unicode is a
Unicode object, that the index is not out of bounds, and that the object can be modified safely
(i.e. that it its reference count is one)."), in that order, then the character against the kind:
`TypeError` for a non-`str` or a legacy (non-compact) one, `IndexError` outside `[0, length)`,
`SystemError('Cannot modify a string currently used')` for a subclass instance, a shared, hashed
or interned string, `ValueError('character out of range')` above the largest character of the
kind, else the string with that one character replaced. -/
def writeCharSpec (u : CArg) (i : Int) (ch : Nat) : Py UObj :=
  match u with
  | .other => .error badArgument
  | .str o =>
    if !o.compact then .error badArgument
    else if ¬(0 ≤ i ∧ i < o.units.length) then .error strIndexError
    else if ¬(o.exact ∧ o.refcnt = 1 ∧ o.hash = -1 ∧ o.interned = false) then .error cannotModify
    else if ch > o.kind.maxChar then .error (.valueError "character out of range")
    else .ok { o with units := o.units.set i.toNat ch }

/-- For every object, index and `Py_UCS4` and every `str` object meeting its type invariant,
`PyUnicode_WriteChar` is the documented reading, and the written unit is never cut by the kind. -/
def WriteCharExact : Prop :=
  ∀ (u : CArg) (i : Int) (ch : Nat), (∀ o, u = .str o → o.Inv) → writeChar u i ch = writeCharSpec u i ch

theorem writeCharExact_proven : WriteCharExact := by
  intro u i ch _
  cases u with
  | other => rfl
  | str o =>
    have hmod : ∀ c, ¬ c > o.kind.maxChar → c % 2 ^ (8 * o.kind.width) = c :=
      fun c h => Nat.mod_eq_of_lt (by have := maxChar_lt o.kind; omega)
    unfold writeChar writeCharSpec isModifiable cannotModify
    simp only
    repeat' split
    all_goals (try simp_all)
    all_goals (try omega)

def WriteCharBy (spec : CArg → Int → Nat → Py UObj) : Prop :=
  ∀ u i ch, (∀ o, u = .str o → o.Inv) → writeChar u i ch = spec u i ch

/-- Wrong: a hashed string written (the cached hash goes stale). Witness a `PyUnicode_New(1, 127)`
buffer after `PyObject_Hash`: `SystemError` on 3.15.2. -/
def wcHashed (u : CArg) (i : Int) (ch : Nat) : Py UObj :=
  match u with
  | .str o => writeCharSpec (.str { o with hash := -1 }) i ch |>.map fun r => { r with hash := o.hash }
  | .other => .error badArgument
/-- Wrong: the character checked against `MAX_UNICODE` rather than the kind (the unit would be
cut). Witness 0x100 into a `PyUnicode_New(1, 255)` buffer: `ValueError` on 3.15.2. -/
def wcMaxUnicode (u : CArg) (i : Int) (ch : Nat) : Py UObj :=
  match u with
  | .str o => writeCharSpec (.str { o with kind := .ucs4 }) i ch |>.map fun r => { r with kind := o.kind }
  | .other => .error badArgument
/-- Wrong: the modifiable check before the index check. Witness index 5 of the shared `'ab'`:
`IndexError` on 3.15.2. -/
def wcOrder (u : CArg) (i : Int) (ch : Nat) : Py UObj :=
  match u with
  | .str o =>
    if o.compact ∧ ¬(o.exact ∧ o.refcnt = 1 ∧ o.hash = -1 ∧ o.interned = false) then .error cannotModify
    else writeCharSpec u i ch
  | .other => .error badArgument

def freshBuf : UObj := ⟨true, true, .ascii, [97], 1, 12345, false⟩
def latinBuf : UObj := ⟨true, true, .ucs1, [97], 1, -1, false⟩
def sharedAb : UObj := ⟨true, true, .ascii, [97, 98], 3, -1, false⟩

theorem writeChar_rejects : ¬WriteCharBy wcHashed ∧ ¬WriteCharBy wcMaxUnicode ∧ ¬WriteCharBy wcOrder := by
  have inv : ∀ (o : UObj), o.units.all (· ≤ o.kind.maxChar) = true → ∀ p, CArg.str o = .str p → p.Inv := by
    intro o h p hp
    cases hp
    intro c hc
    exact of_decide_eq_true ((List.all_eq_true.1 h) c hc)
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (h (.str freshBuf) 0 66 (inv _ (by decide))) (by decide)
  · exact absurd (h (.str latinBuf) 0 0x100 (inv _ (by decide))) (by decide)
  · exact absurd (h (.str sharedAb) 5 66 (inv _ (by decide))) (by decide)

/-! ## `unicode_hash` -/

/-- Type invariant of the cache: `-1` or the hash of the current contents (what
`PyUnicode_WriteChar`'s refusal of a hashed string keeps true). -/
def HashInv (hb : List Nat → Int) (o : UObj) : Prop :=
  o.hash = -1 ∨ o.hash = hb (toLE o.kind.width o.units)

/-- `hash(s)` for every `str` object, every hash function `hb` for `Py_HashBuffer` that never
answers -1 (pyhash.c maps -1 to -2) and every valid cache: the hash is `Py_HashBuffer` of the
`len * kind` bytes of the data, which is what `bytes_hash` gives a `bytes` object holding those
bytes (for a one-byte kind, the code points themselves: `hash(s) == hash(s.encode('latin-1'))`,
the comment above `unicode_hash`); it is stored, and a second call answers the same. -/
def HashExact : Prop :=
  ∀ (hb : List Nat → Int), (∀ b, hb b ≠ -1) → ∀ o : UObj, o.Inv → HashInv hb o →
    unicodeHash hb o = (hb (toLE o.kind.width o.units), { o with hash := hb (toLE o.kind.width o.units) }) ∧
    (unicodeHash hb o).1 = bytesHash hb (toLE o.kind.width o.units) (-1) ∧
    (o.kind.width = 1 → (unicodeHash hb o).1 = bytesHash hb o.units (-1)) ∧
    unicodeHash hb (unicodeHash hb o).2 = unicodeHash hb o

theorem toLE_one (s : Str) (h : ∀ c ∈ s, c < 256) : toLE 1 s = s := by
  induction s with
  | nil => rfl
  | cons c cs ih =>
    simp only [toLE, List.flatMap_cons, leBytes] at *
    rw [ih (fun x hx => h x (List.mem_cons_of_mem _ hx)), Nat.mod_eq_of_lt (h c List.mem_cons_self)]
    rfl

theorem hashExact_proven : HashExact := by
  intro hb hne o hio hinv
  have h1 : unicodeHash hb o =
      (hb (toLE o.kind.width o.units), { o with hash := hb (toLE o.kind.width o.units) }) := by
    unfold unicodeHash
    rcases hinv with h | h
    · rw [if_neg (by omega)]
    · have : o.hash ≠ -1 := by rw [h]; exact hne _
      rw [if_pos this]
      obtain ⟨a, b, c, d, e, f, g⟩ := o
      simp only at h ⊢
      rw [← h]
  refine ⟨h1, ?_, ?_, ?_⟩
  · rw [h1]; rfl
  · intro hw
    rw [h1]
    show hb (toLE o.kind.width o.units) = bytesHash hb o.units (-1)
    unfold bytesHash
    rw [if_pos rfl, hw, toLE_one]
    intro c hc
    have := hio c hc
    cases hk : o.kind <;> simp only [hk, Kind.width, Kind.maxChar] at hw this <;> omega
  · rw [h1]
    unfold unicodeHash
    simp only [ne_eq, hne, not_false_eq_true, if_true]

/-- `HashExact`'s first conjunct with the mirror replaced by `spec`. -/
def HashBy (spec : (List Nat → Int) → UObj → Int × UObj) : Prop :=
  ∀ (hb : List Nat → Int), (∀ b, hb b ≠ -1) → ∀ o : UObj, o.Inv → HashInv hb o →
    spec hb o = (hb (toLE o.kind.width o.units), { o with hash := hb (toLE o.kind.width o.units) })

theorem hashBy_mirror : HashBy unicodeHash := fun hb hne o hio hinv =>
  (hashExact_proven hb hne o hio hinv).1

/-- Wrong: the four-byte buffer for every kind. Witness `hash('a') == hash(b'a')` on 3.15.2. -/
def hsUcs4 (hb : List Nat → Int) (o : UObj) : Int × UObj :=
  if o.hash ≠ -1 then (o.hash, o) else (hb (toLE 4 o.units), { o with hash := hb (toLE 4 o.units) })
/-- Wrong: one byte per code point. Witness `hash('\u20ac') == hash(b'\xac\x20')` on 3.15.2. -/
def hsBytePer (hb : List Nat → Int) (o : UObj) : Int × UObj :=
  if o.hash ≠ -1 then (o.hash, o) else (hb o.units, { o with hash := hb o.units })
/-- Wrong: the hash not stored (the C API sees `-1` in the cache afterwards; the docs of
`PyUnicode_WriteChar` and `unicode_modifiable` depend on it). -/
def hsNoCache (hb : List Nat → Int) (o : UObj) : Int × UObj :=
  if o.hash ≠ -1 then (o.hash, o) else (hb (toLE o.kind.width o.units), o)

/-- A `Py_HashBuffer` stand-in that never answers -1: the length of the buffer. -/
def hbLen (b : List Nat) : Int := b.length

theorem hbLen_ne (b : List Nat) : hbLen b ≠ -1 := by unfold hbLen; omega

def asciiA : UObj := ⟨true, true, .ascii, [97], 1, -1, false⟩

theorem hash_rejects : ¬HashBy hsUcs4 ∧ ¬HashBy hsBytePer ∧ ¬HashBy hsNoCache := by
  have ia : asciiA.Inv := by intro c hc; simp [asciiA] at hc; subst hc; decide
  have ie : euro.Inv := by intro c hc; simp [euro] at hc; subst hc; decide
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (h hbLen hbLen_ne asciiA ia (.inl rfl)) (by decide)
  · exact absurd (h hbLen hbLen_ne euro ie (.inl rfl)) (by decide)
  · exact absurd (h hbLen hbLen_ne asciiA ia (.inl rfl)) (by decide)

end PyLean.UnicodeObj.SubRepr

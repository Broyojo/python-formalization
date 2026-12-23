import PyLean.UnicodeObj.CapiNewProps2

/-!
Helpers of the `str` C API in Objects/unicodeobject.c (CPython 3.15.2), modelled over `CapiNew`'s
`UObj` and proven whole-body:

* `get_latin1_char` (:1826-1831) with `LATIN1` = `_Py_LATIN1_CHR`
  (Include/internal/pycore_global_strings.h:925-928) and the static tables `ascii[128]`, `latin1[128]`
  (pycore_global_strings.h:906-913, initialized in Include/internal/pycore_runtime_init_generated.h:2183-2441);
* `unicode_kind_name` (:1192-1226), the strings it returns;
* `_PyUnicode_ResizeCompact` (:1074-1133) on its own, as Objects/unicode_writer.c:216 and :606 call it;
* `_PyUnicode_FindMaxChar` (:2353-2386) with the `stringlib` scans (Objects/stringlib/find_max_char.h);
* `unicode_adjust_maxchar` (:2391-2432);
* `unicode_askind` (:2461-2503) with `PyMem_New` (Include/pymem.h:63-65).
-/

namespace PyLean.UnicodeObj.CapiNew

open PyLean PyLean.UnicodeObj

/-! ## `get_latin1_char` -/

/-- A slot of the static singleton tables of `_Py_SINGLETON(strings)`: `ascii[i]` (a compact ASCII
`PyASCIIObject` holding `chr(i)`) or `latin1[i]` (a compact `PyCompactUnicodeObject` of the one-byte
kind holding `chr(128 + i)`), pycore_global_strings.h:906-913. -/
inductive L1Slot where
  | ascii (i : Nat)
  | latin1 (i : Nat)
  deriving Repr, DecidableEq

/-- What a slot holds, per its initializer: `_PyASCIIObject_INIT("\x00")` ..
`_PyASCIIObject_INIT("\x7f")` (pycore_runtime_init_generated.h:2183-2310) and
`_PyUnicode_LATIN1_INIT("\x80", ...)` .. `("\xff", ...)` (:2314-2441). -/
def L1Slot.obj : L1Slot → Kind × Str
  | .ascii i => (.ascii, [i])
  | .latin1 i => (.ucs1, [i + 128])

/-- `_Py_LATIN1_CHR(CH)`, pycore_global_strings.h:925-928. -/
def latin1Chr (ch : Nat) : L1Slot :=
  if ch < 128 then .ascii ch else .latin1 (ch - 128)

/-- `get_latin1_char(ch)`, :1826-1831: `LATIN1(ch)`, no allocation, no reference taken (the
singletons are immortal). -/
def getLatin1Char (ch : Nat) : L1Slot := latin1Chr ch

/-- `get_latin1_char(ch)`, for every `Py_UCS1` (type invariant `ch < 256`): the slot `ascii[ch]` for
`ch < 128` and `latin1[ch - 128]` otherwise, always inside its 128-entry table; the object there
holds exactly `chr(ch)` in its canonical kind; and two characters share an object only when they are
equal (one singleton per character). -/
def GetLatin1CharExact : Prop :=
  ∀ ch : Nat, ch < 256 →
    getLatin1Char ch = (if ch < 128 then .ascii ch else .latin1 (ch - 128)) ∧
    (match getLatin1Char ch with | .ascii i => i < 128 | .latin1 i => i < 128) ∧
    (getLatin1Char ch).obj = (canonicalKind [ch], [ch]) ∧
    ∀ ch', ch' < 256 → getLatin1Char ch = getLatin1Char ch' → ch = ch'

theorem getLatin1CharExact_proven : GetLatin1CharExact := by
  intro ch hc
  have hk : ∀ c, canonicalKind [c] = kindOfMax c := by
    intro c; simp [canonicalKind, maxCharOf]
  refine ⟨rfl, ?_, ?_, ?_⟩
  · unfold getLatin1Char latin1Chr
    by_cases h : ch < 128
    · simp only [h, ↓reduceIte]
    · simp only [h, ↓reduceIte]; omega
  · unfold getLatin1Char latin1Chr
    rw [hk]
    unfold kindOfMax
    by_cases h : ch < 128
    · simp only [h, ↓reduceIte, L1Slot.obj]
    · have h2 : ch < 256 := hc
      simp only [h, h2, ↓reduceIte, L1Slot.obj]
      refine Prod.ext rfl ?_
      simp only [List.cons.injEq, and_true]
      omega
  · intro ch' _ he
    unfold getLatin1Char latin1Chr at he
    by_cases h : ch < 128 <;> by_cases h' : ch' < 128 <;>
      simp only [h, h', ↓reduceIte, L1Slot.ascii.injEq, L1Slot.latin1.injEq, reduceCtorEq] at he <;>
      omega

/-! ## `unicode_kind_name` -/

/-- `unicode_kind_name(unicode)`, for every `str`: the eight strings of :1196-1225, `legacy ...`
exactly for a non-compact string (a `str` subclass instance) — `legacy ascii`, `legacy latin1`,
`legacy UCS2`, `legacy UCS4`, `ascii`, `latin1`, `UCS2`, `UCS4` — and the name tells the
(compactness, kind) pair apart. The `<legacy invalid kind>` and `<invalid compact kind>` defaults
(:1210-1211, :1224-1225) are unreachable: `PyUnicode_KIND` is 1, 2 or 4. No hypothesis. -/
def KindNameTable : Prop :=
  (∀ o : UObj, kindName o =
    match o.exact, o.kind with
    | false, .ascii => "legacy ascii"
    | false, .ucs1 => "legacy latin1"
    | false, .ucs2 => "legacy UCS2"
    | false, .ucs4 => "legacy UCS4"
    | true, .ascii => "ascii"
    | true, .ucs1 => "latin1"
    | true, .ucs2 => "UCS2"
    | true, .ucs4 => "UCS4") ∧
  (∀ o o' : UObj, kindName o = kindName o' ↔ (o.exact = o'.exact ∧ o.kind = o'.kind))

theorem kindNameTable_proven : KindNameTable := by
  refine ⟨?_, ?_⟩
  · intro o
    rcases o with ⟨k, u, e, m⟩
    cases e <;> cases k <;> rfl
  · intro o o'
    rcases o with ⟨k, u, e, m⟩
    rcases o' with ⟨k', u', e', m'⟩
    cases e <;> cases k <;> cases e' <;> cases k' <;> simp [kindName]

/-! ## `_PyUnicode_ResizeCompact` -/

/-- `_PyUnicode_ResizeCompact(unicode, length)` on its own, for every `str` (any stored kind),
every length and both outcomes of the allocator. A string that is not modifiable goes to
`resize_copy` (:1084-1091): the empty singleton for length 0, `PyUnicode_New`'s
`SystemError('Negative size passed to PyUnicode_New')` for a negative length, else a new string of
the same stored kind holding the first `min(length, len)` characters, or `MemoryError` when it does
not fit or the allocation fails. A modifiable one is reallocated in place (:1094-1132):
`MemoryError` when `length > (PY_SSIZE_T_MAX - struct_size) / char_size - 1` (:1100-1103) or
`PyObject_Realloc` fails (:1116-1121), else the same object with `length` characters (the old ones
first) and its NUL — for length 0 an empty string that is not the empty singleton.

Hypotheses: `Stored` of the string; a modifiable string gets `length >= 0` (callers: unicode_writer.c:216
passes `newlen > writer->size`, :606 passes `writer->pos`, `unicode_resize` a length checked
positive; a negative one would set `_PyUnicode_LENGTH` negative and write the NUL before the data,
which the model does not express). -/
def ResizeCompactExact : Prop :=
  ∀ (u : UObj) (length : Int) (ok : Bool), u.Stored → (u.modifiable = true → 0 ≤ length) →
    resizeCompact u length ok =
      if u.modifiable = false then
        if length = 0 then .ok .empty
        else if length < 0 then .error negSizeErr
        else if fits u.kind length ∧ ok = true then
          .ok (.copy u.kind (u.units.take length.toNat) length.toNat)
        else .error memoryError
      else if fits u.kind length ∧ ok = true then
        .ok (.grown u.kind (u.units.take length.toNat) length.toNat)
      else .error memoryError

theorem resizeCompactExact_proven : ResizeCompactExact := by
  intro u length ok hs _
  unfold resizeCompact
  by_cases hm : u.modifiable = true
  · simp only [hm, Bool.true_eq_false, ↓reduceIte]
    by_cases hf : fits u.kind length = true
    · have hc := (fits_iff _ _).mp hf
      simp only [hc, hf, ↓reduceIte, true_and]
      cases ok <;> rfl
    · have hc := not_fits _ _ hf
      simp only [Bool.not_eq_true] at hf
      simp only [hc, hf, ↓reduceIte, Bool.false_eq_true, false_and]
  · simp only [Bool.not_eq_true] at hm
    simp only [hm, ↓reduceIte]
    by_cases e0 : length = 0
    · subst e0
      simp only [↓reduceIte, resizeCopy]
      rw [newExact_proven]
      simp
    · rw [if_neg e0]
      by_cases hn : length < 0
      · rw [if_pos hn]
        unfold resizeCopy
        rw [newExact_proven]
        have : ¬ u.kind.maxChar > maxUnicode := Nat.not_lt.mpr (kmax_le _)
        simp only [e0, this, hn, ↓reduceIte]
      · rw [if_neg hn]
        exact resizeCopy_eq _ _ _ (by omega) hs

/-! ## `_PyUnicode_FindMaxChar` -/

/-- `ucs1lib_find_max_char(begin, end)`, find_max_char.h:20-44: 255 as soon as a byte has its high
bit set (`*p & 0x80`, or the `UCS1_ASCII_CHAR_MASK` word test, which reads the same bits), else
127. -/
def ucs1LibMax (u : Str) : Nat := if u.any (fun c => c &&& 0x80 != 0) then 255 else 127

/-- `_PyUnicode_FindMaxChar(unicode, start, end)`, :2353-2386. The asserts of :2359-2361
(`0 <= start <= end <= len`) are its preconditions. `ucs2lib/ucs4lib_find_max_char` are
`findMaxLimit` (find_max_char.h:59-123). -/
def findMaxCharC (u : UObj) (start «end» : Nat) : Nat :=
  if start = 0 ∧ «end» = u.units.length then u.kind.maxChar             -- :2363-2364
  else if start = «end» then 127                                        -- :2366-2367
  else if u.kind = .ascii then 127                                      -- :2369-2370
  else
    let sl := (u.units.drop start).take («end» - start)                 -- :2372-2375
    match u.kind with                                                   -- :2376-2385
    | .ucs1 => ucs1LibMax sl
    | .ucs2 => findMaxLimit sl
    | .ucs4 => findMaxLimit sl
    | .ascii => 127

set_option maxRecDepth 100000 in
theorem band128 : ∀ c : Nat, c < 256 → (c &&& 0x80 != 0) = decide (128 ≤ c) := by decide

theorem any_congr' (l : List Nat) (p q : Nat → Bool) (h : ∀ c ∈ l, p c = q c) :
    l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.any_cons]
    rw [h x (by simp), ih (fun c hc => h c (by simp [hc]))]

theorem ucs1LibMax_eq (u : Str) (h : ∀ c ∈ u, c < 256) : ucs1LibMax u = findMaxLimit u := by
  unfold ucs1LibMax
  rw [any_congr' u _ (fun c => decide (128 ≤ c)) (fun c hc => band128 c (h c hc))]
  have hm : maxCharOf u ≤ 255 := mco_le (fun c hc => Nat.le_of_lt_succ (h c hc))
  have := findMaxLimit_cases u
  by_cases ha : u.any (fun c => decide (128 ≤ c)) = true
  · rw [if_pos ha]
    obtain ⟨c, hc, hc2⟩ := List.any_eq_true.mp ha
    have := le_mco hc
    simp only [decide_eq_true_eq] at hc2
    omega
  · rw [if_neg ha]
    have ha' : ∀ x ∈ u, x < 128 := by simpa using ha
    have hall : ∀ c ∈ u, c ≤ 127 := fun c hc => by have := ha' c hc; omega
    have := mco_le hall
    omega

theorem kmax_capOf (k : Kind) : k.maxChar = capOf k := by cases k <;> rfl

theorem canon_ascii (s : Str) (h : canonicalKind s = .ascii) : maxCharOf s < 128 := by
  rcases findMaxLimit_cases s with ⟨h1, _⟩ | ⟨_, _, h3⟩ | ⟨_, _, h3⟩ | ⟨_, h3⟩
  · exact h1
  all_goals (rw [← findMaxLimit_kind, h3] at h; exact absurd h (by decide))

theorem capOf_canon_ge (s : Str) (hv : maxCharOf s ≤ maxUnicode) :
    maxCharOf s ≤ capOf (canonicalKind s) := by
  have := findMaxLimit_cases s
  unfold findMaxLimit at this
  unfold canonicalKind
  unfold maxUnicode at hv
  omega

/-- `_PyUnicode_FindMaxChar(unicode, start, end)`, for every `str` and every range with
`0 <= start <= end <= len` (its asserts): the whole range gives `PyUnicode_MAX_CHAR_VALUE` of the
stored kind without a scan; an empty range, or a string with the ASCII flag, gives 127; any other
range gives the limit of the narrowest kind holding its characters (127, 255, 0xFFFF or 0x10FFFF),
whatever the kind's `stringlib` scan. For a string stored in its canonical kind (the invariant
`_PyUnicode_CheckConsistency` checks) all cases agree: the result is the limit of the canonical kind
of `s[start:end]`, and, for code points (`Str.Valid`), bounds every character there. Hypothesis:
`Stored` of the string. -/
def FindMaxCharExact : Prop :=
  ∀ (u : UObj) (start «end» : Nat), u.Stored → start ≤ «end» → «end» ≤ u.units.length →
    findMaxCharC u start «end» =
      (if start = 0 ∧ «end» = u.units.length then u.kind.maxChar
       else if start = «end» ∨ u.kind = .ascii then 127
       else capOf (canonicalKind ((u.units.drop start).take («end» - start)))) ∧
    (u.kind = canonicalKind u.units →
      findMaxCharC u start «end» = capOf (canonicalKind ((u.units.drop start).take («end» - start))) ∧
      (Str.Valid u.units →
        ∀ c ∈ (u.units.drop start).take («end» - start), c ≤ findMaxCharC u start «end»))

theorem findMaxCharExact_proven : FindMaxCharExact := by
  intro u st en hs _ _
  have gen : findMaxCharC u st en =
      (if st = 0 ∧ en = u.units.length then u.kind.maxChar
       else if st = en ∨ u.kind = .ascii then 127
       else capOf (canonicalKind ((u.units.drop st).take (en - st)))) := by
    unfold findMaxCharC
    by_cases a : st = 0 ∧ en = u.units.length
    · rw [if_pos a, if_pos a]
    rw [if_neg a, if_neg a]
    by_cases b : st = en
    · rw [if_pos b, if_pos (Or.inl b)]
    rw [if_neg b]
    by_cases c : u.kind = .ascii
    · rw [if_pos c, if_pos (Or.inr c)]
    rw [if_neg c, if_neg (by simp [b, c])]
    have hsl : ∀ x ∈ (u.units.drop st).take (en - st), x ∈ u.units := fun x hx => src_mem hx
    have hs' := hs
    unfold UObj.Stored at hs'
    revert hs' c
    rcases u with ⟨k, units, e, m⟩
    intro c hs'
    cases k
    · exact absurd rfl c
    · simp only
      rw [ucs1LibMax_eq]
      · rfl
      · intro x hx; have := hs' x (hsl x hx); simpa [Kind.width] using this
    · rfl
    · rfl
  refine ⟨gen, ?_⟩
  intro hcan
  have sub : ∀ x ∈ (u.units.drop st).take (en - st), x ≤ maxCharOf u.units :=
    fun x hx => le_mco (src_mem hx)
  have hmono : maxCharOf ((u.units.drop st).take (en - st)) ≤ maxCharOf u.units := mco_le sub
  have eq1 : findMaxCharC u st en = capOf (canonicalKind ((u.units.drop st).take (en - st))) := by
    rw [gen]
    by_cases a : st = 0 ∧ en = u.units.length
    · rw [if_pos a]
      obtain ⟨rfl, rfl⟩ := a
      simp only [Nat.sub_zero, List.drop_zero, List.take_length]
      rw [hcan, kmax_capOf]
    rw [if_neg a]
    by_cases b : st = en
    · rw [if_pos (Or.inl b)]
      subst b
      simp only [Nat.sub_self, List.take_zero]
      rfl
    by_cases c : u.kind = .ascii
    · rw [if_pos (Or.inr c)]
      rw [c] at hcan
      have hm := canon_ascii _ hcan.symm
      have : maxCharOf ((u.units.drop st).take (en - st)) < 128 := by omega
      unfold canonicalKind kindOfMax
      rw [if_pos this]; rfl
    · rw [if_neg (by simp [b, c])]
  refine ⟨eq1, ?_⟩
  intro hv x hx
  rw [eq1]
  have hx' := le_mco hx
  have hvs : maxCharOf ((u.units.drop st).take (en - st)) ≤ maxUnicode :=
    mco_le (fun c hc => hv c (src_mem hc))
  have := capOf_canon_ge _ hvs
  omega

/-! ## `unicode_adjust_maxchar` -/

/-- `unicode_adjust_maxchar(p_unicode)`, :2391-2432: `*p_unicode` afterwards — unchanged (`.same`),
or a new string (the empty singleton when `PyUnicode_New(0, ...)` returns it), or `NULL` with
`PyUnicode_New`'s exception (the error; the old reference is dropped either way, :2430-2431). -/
def adjustMaxchar (u : UObj) (mallocOk : Bool) : Py ORes :=
  if u.kind = .ascii then .ok (.same u)                                 -- :2401-2402
  else
    let len := u.units.length                                           -- :2404
    let r : Nat × Bool :=
      match u.kind with
      | .ucs1 => let m := ucs1LibMax u.units; (m, decide (m ≥ 128))      -- :2406-2411
      | .ucs2 => let m := findMaxLimit u.units; (m, decide (m ≥ 256))    -- :2412-2417
      | _ => let m := findMaxLimit u.units; (m, decide (m ≥ 0x10000))    -- :2418-2423
    if r.2 then .ok (.same u)
    else match pyNew len r.1 mallocOk with                              -- :2427
      | .error e => .error e
      | .ok .empty => .ok .empty
      | .ok (.alloc k n) =>                                             -- :2428-2429
        .ok (.fresh k (fastCopy { kind := k, units := List.replicate n 0 } 0 u 0 len))

theorem canon_width_le (u : UObj) (hs : u.Stored) (hna : u.kind ≠ .ascii) :
    (canonicalKind u.units).width ≤ u.kind.width ∧
    structSizeOf (canonicalKind u.units) ≤ structSizeOf u.kind := by
  have hcases := findMaxLimit_cases u.units
  have hk := findMaxLimit_kind u.units
  have hst : structSizeOf u.kind = compactStructSize := by
    cases h : u.kind <;> simp_all [structSizeOf]
  rw [hst]
  have hmx : u.kind = .ucs1 → maxCharOf u.units ≤ 255 := fun e =>
    mco_le (fun c hc => by have := hs c hc; rw [e] at this; simp [Kind.width] at this; omega)
  have hmx2 : u.kind = .ucs2 → maxCharOf u.units ≤ 65535 := fun e =>
    mco_le (fun c hc => by have := hs c hc; rw [e] at this; simp [Kind.width] at this; omega)
  rcases hcases with ⟨a, h3⟩ | ⟨a, b, h3⟩ | ⟨a, b, h3⟩ | ⟨a, h3⟩ <;> rw [← hk, h3] <;>
    cases e : u.kind <;>
    first
    | exact absurd e hna
    | (constructor <;> decide)
    | (exfalso; have := hmx e; omega)
    | (exfalso; have := hmx2 e; omega)

theorem fits_mono (k k' : Kind) (n : Int) (h0 : 0 ≤ n) (hw : k'.width ≤ k.width)
    (hs : structSizeOf k' ≤ structSizeOf k) (hf : fits k n = true) : fits k' n = true := by
  unfold fits at *
  simp only [decide_eq_true_eq] at *
  have : (n + 1) * (k'.width : Int) ≤ (n + 1) * (k.width : Int) :=
    Int.mul_le_mul_of_nonneg_left (by exact_mod_cast hw) (by omega)
  omega

/-- `unicode_adjust_maxchar(p_unicode)`, for every `str` (any stored kind) and both outcomes of
`PyObject_Malloc`: a string with the ASCII flag, or already in the canonical kind of its characters,
is left as it is; otherwise `*p_unicode` becomes a new string in the canonical kind holding the same
characters (the empty singleton for an empty one), or `NULL` with `MemoryError` when the allocation
fails. So whatever it returns is stored in its canonical kind ("the most efficient storage", the
comment at :2388-2390). Hypotheses: `Stored` of the string, and that it fits its own kind (it exists:
`fits u.kind len`). -/
def AdjustMaxcharExact : Prop :=
  ∀ (u : UObj) (ok : Bool), u.Stored → fits u.kind u.units.length = true →
    adjustMaxchar u ok =
      if u.kind = .ascii ∨ u.kind = canonicalKind u.units then .ok (.same u)
      else if u.units = [] then .ok .empty
      else if ok = true then .ok (.fresh (canonicalKind u.units) u.units)
      else .error memoryError

theorem adjustMaxcharExact_proven : AdjustMaxcharExact := by
  intro u ok hs hfit
  by_cases ha : u.kind = .ascii
  · unfold adjustMaxchar; simp [ha]
  have hcases := findMaxLimit_cases u.units
  have hk := findMaxLimit_kind u.units
  have hw := canon_width_le u hs ha
  -- the scan result and its test, kind by kind
  have hr : (match u.kind with
      | .ucs1 => let m := ucs1LibMax u.units; (m, decide (m ≥ 128))
      | .ucs2 => let m := findMaxLimit u.units; (m, decide (m ≥ 256))
      | _ => let m := findMaxLimit u.units; (m, decide (m ≥ 0x10000)) : Nat × Bool) =
      (findMaxLimit u.units, decide (u.kind = canonicalKind u.units)) := by
    have hs' := hs
    unfold UObj.Stored at hs'
    rcases u with ⟨k, units, e, m⟩
    simp only at ha hs' hcases hk ⊢
    cases k
    · exact absurd rfl ha
    · rw [ucs1LibMax_eq _ (fun c hc => by simpa [Kind.width] using hs' c hc)]
      have hm : maxCharOf units ≤ 255 := mco_le (fun c hc => by
        have := hs' c hc; simp [Kind.width] at this; omega)
      rcases hcases with ⟨_, h3⟩ | ⟨_, _, h3⟩ | ⟨_, _, h3⟩ | ⟨_, h3⟩ <;> rw [← hk, h3] <;>
        simp [kindOfMax] <;> omega
    · have hm : maxCharOf units ≤ 65535 := mco_le (fun c hc => by
        have := hs' c hc; simp [Kind.width] at this; omega)
      rcases hcases with ⟨_, h3⟩ | ⟨_, _, h3⟩ | ⟨_, _, h3⟩ | ⟨_, h3⟩ <;> rw [← hk, h3] <;>
        simp [kindOfMax] <;> omega
    · rcases hcases with ⟨_, h3⟩ | ⟨_, _, h3⟩ | ⟨_, _, h3⟩ | ⟨_, h3⟩ <;> rw [← hk, h3] <;>
        simp [kindOfMax] <;> omega
  unfold adjustMaxchar
  rw [if_neg ha]
  simp only
  rw [hr]
  by_cases hc : u.kind = canonicalKind u.units
  · simp [hc, ha]
  simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte, ha, or_self]
  have hfl : findMaxLimit u.units ≤ maxUnicode := findMaxLimit_le _
  by_cases he : u.units = []
  · rw [if_pos he, newExact_proven]
    simp [he]
  rw [if_neg he]
  have hpos : (0 : Int) < (u.units.length : Int) := by
    have := List.length_pos_iff.mpr he; omega
  rw [pyNew_pos _ _ _ hpos hfl, findMaxLimit_kind]
  have hf' : fits (canonicalKind u.units) u.units.length = true :=
    fits_mono _ _ _ (by omega) hw.1 hw.2 hfit
  cases ok
  · simp [hf']
  · simp only [hf', and_self, ↓reduceIte, Int.toNat_natCast]
    rw [fastCopyExact_proven _ _ _ _ _ hs]
    have hcap : maxCharOf u.units < 2 ^ (8 * (canonicalKind u.units).width) := by
      rcases hcases with ⟨a, b⟩ | ⟨a, _, b⟩ | ⟨a, _, b⟩ | ⟨a, b⟩
      · rw [← hk, b]; simp [kindOfMax, Kind.width]; omega
      · rw [← hk, b]; simp [kindOfMax, Kind.width]; omega
      · rw [← hk, b]; simp [kindOfMax, Kind.width]; omega
      · exfalso
        have hk4 : canonicalKind u.units = .ucs4 := by rw [← hk, b]; decide
        have : maxCharOf u.units ≤ 65535 := by
          cases e : u.kind
          · exact absurd e ha
          · exact mco_le (fun c hc => by have := hs c hc; rw [e] at this; simp [Kind.width] at this; omega)
          · exact mco_le (fun c hc => by have := hs c hc; rw [e] at this; simp [Kind.width] at this; omega)
          · exact absurd (e.trans hk4.symm) hc
        omega
    have hlt : ∀ c ∈ u.units, c < 2 ^ (8 * (canonicalKind u.units).width) :=
      fun c hc => Nat.lt_of_le_of_lt (le_mco hc) hcap
    rw [map_mod_id _ _ (fun c hc => hlt c (src_mem hc)), writeAt_zero]
    simp

/-! ## `unicode_askind` -/

/-- `Py_UNREACHABLE()` (:2499-2502): not a Python outcome; the asserts exclude it. -/
def unreachableErr : PyExc := .named "Py_UNREACHABLE" ""

/-- `unicode_askind(skind, data, len, kind)`, :2461-2503: a new `PyMem` buffer of `len` units of
`kind` holding the units of `data` read as `skind` units (`_PyUnicode_CONVERT_BYTES` widens each
one, pycore_unicodeobject.h:43-63), with no NUL; `PyErr_NoMemory()` when `PyMem_New` refuses
(`(size_t)len > PY_SSIZE_T_MAX / sizeof(type)`, Include/pymem.h:63-65) or the allocation fails. -/
def askindC (skind : Nat) (data : List Nat) (len : Int) (kind : Nat) (mallocOk : Bool) :
    Py (List Nat) :=
  if kind = 2 then                                                      -- :2468
    if (sizeT len : Int) > ssizeMax / 2 ∨ mallocOk = false then .error memoryError  -- :2469-2471
    else .ok ((data.take len.toNat).map (· % 2 ^ 8))                    -- :2472-2478 (Py_UCS1 -> Py_UCS2)
  else if kind = 4 then                                                 -- :2479
    if (sizeT len : Int) > ssizeMax / 4 ∨ mallocOk = false then .error memoryError  -- :2480-2482
    else if skind = 2 then .ok ((data.take len.toNat).map (· % 2 ^ 16)) -- :2483-2489
    else .ok ((data.take len.toNat).map (· % 2 ^ 8))                    -- :2490-2498
  else .error unreachableErr                                            -- :2499-2502

/-- `unicode_askind(skind, data, len, kind)`, for every pair of kinds its asserts allow
(`skind < kind`: 1 into 2, 1 into 4, 2 into 4), every `Py_ssize_t` len and both outcomes of
`PyMem_Malloc`: `MemoryError` for a negative len (the `size_t` cast) or one above
`PY_SSIZE_T_MAX / kind`, or when the allocation fails; otherwise exactly the first `len` units of
`data`, values unchanged (widening loses nothing). Hypotheses: the asserted kinds; the units of
`data` fit `skind`'s C type; the buffer holds `len` units when `len >= 0` (C reads them). -/
def AskindExact : Prop :=
  ∀ (skind kind : Nat) (data : List Nat) (len : Int) (ok : Bool),
    (skind = 1 ∧ kind = 2 ∨ skind = 1 ∧ kind = 4 ∨ skind = 2 ∧ kind = 4) →
    (∀ c ∈ data, c < 2 ^ (8 * skind)) →
    -2 ^ 63 ≤ len → len < 2 ^ 63 → (0 ≤ len → len ≤ data.length) →
    askindC skind data len kind ok =
      if 0 ≤ len ∧ len ≤ ssizeMax / kind ∧ ok = true then .ok (data.take len.toNat)
      else .error memoryError

theorem askindExact_proven : AskindExact := by
  intro skind kind data len ok hk hd hlo hhi _
  have hsz : ∀ d : Int, 0 < d → d ≤ 4 →
      ((sizeT len : Int) > ssizeMax / d ↔ ¬ (0 ≤ len ∧ len ≤ ssizeMax / d)) := by
    intro d hd0 hd4
    unfold sizeT
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
    have : ssizeMax / d ≤ ssizeMax := Int.ediv_le_self _ (by unfold ssizeMax; omega)
    have : 0 ≤ ssizeMax / d := Int.ediv_nonneg (by unfold ssizeMax; omega) (by omega)
    unfold ssizeMax at *
    constructor
    · intro h ⟨a, b⟩
      rw [Int.emod_eq_of_lt a (by omega)] at h; omega
    · intro h
      by_cases a : 0 ≤ len
      · rw [Int.emod_eq_of_lt a (by omega)]; omega
      · have : len % 2 ^ 64 = len + 2 ^ 64 := by omega
        rw [this]; omega
  have step : ∀ (d : Int) (m : Nat), 0 < d → d ≤ 4 → (∀ c ∈ data, c < m) →
      (if (sizeT len : Int) > ssizeMax / d ∨ ok = false then (.error memoryError : Py (List Nat))
        else .ok ((data.take len.toNat).map (· % m))) =
      if 0 ≤ len ∧ len ≤ ssizeMax / d ∧ ok = true then .ok (data.take len.toNat)
      else .error memoryError := by
    intro d m hd0 hd4 hm
    have hmap : (data.take len.toNat).map (· % m) = data.take len.toNat :=
      map_mod_id _ _ (fun c hc => hm c (List.mem_of_mem_take hc))
    rw [hmap]
    have := hsz d hd0 hd4
    by_cases c : 0 ≤ len ∧ len ≤ ssizeMax / d
    · have nc : ¬ (sizeT len : Int) > ssizeMax / d := fun h => (this.mp h) c
      cases ok
      · simp [nc, c]
      · simp [nc, c]
    · have nc : (sizeT len : Int) > ssizeMax / d := this.mpr c
      rw [if_pos (Or.inl nc), if_neg (fun h => c ⟨h.1, h.2.1⟩)]
  unfold askindC
  rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [if_pos rfl]
    exact step 2 (2 ^ 8) (by decide) (by decide) (fun c hc => by simpa using hd c hc)
  · simp only [show ¬ ((4 : Nat) = 2) from by decide, show ¬ ((1 : Nat) = 2) from by decide,
      ↓reduceIte]
    exact step 4 (2 ^ 8) (by decide) (by decide) (fun c hc => by simpa using hd c hc)
  · simp only [show ¬ ((4 : Nat) = 2) from by decide, ↓reduceIte]
    exact step 4 (2 ^ 16) (by decide) (by decide) (fun c hc => by simpa using hd c hc)

end PyLean.UnicodeObj.CapiNew

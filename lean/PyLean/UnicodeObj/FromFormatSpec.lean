import PyLean.UnicodeObj.ObjectFromFormatProps

/-!
Whole-body theorems for the writers of `PyUnicode_FromFormat`: `unicode_fromformat_write_str`,
`unicode_fromformat_write_utf8` and `unicode_fromformat_write_wcstr`
(Objects/unicodeobject.c:2576-2690, CPython 3.15.2).

Each theorem says what the function appends to the writer for every input, and with which
exception it fails, against a specification written from the documentation (Doc/c-api/unicode.rst,
the format table and its first note: "The width formatter unit is number of characters rather than
bytes. The precision formatter unit is number of bytes or wchar_t items (if the length modifier l is
used) for "%s" and "%V" (if the PyObject* argument is NULL), and a number of characters for "%A",
"%U", "%S", "%R" and "%V""). The only hypothesis is `WInv w`, the type invariant of a writer: its
capacity is what its characters need. After each theorem, three wrong functions are shown not to
satisfy it; the difftest slice `ffmt` runs each witness on 3.15.2.
-/

namespace PyLean.UnicodeObj

open PyLean PyLean.Binary64

instance instDecEqPy {α : Type} [DecidableEq α] : DecidableEq (Except PyExc α) := fun a b =>
  match a, b with
  | .ok x, .ok y => if h : x = y then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
  | .error x, .error y =>
    if h : x = y then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
  | .ok _, .error _ => isFalse (by intro e; cases e)
  | .error _, .ok _ => isFalse (by intro e; cases e)

/-- `n` spaces; none for `n ≤ 0`. -/
def spacesN (n : Int) : Str := List.replicate n.toNat 32

/-- `s` padded with spaces to `width` characters: on the right with `lj` (the `-` flag), else on the
left. A width up to `s.length`, or negative, adds nothing and cuts nothing. -/
def padTo (width : Int) (lj : Bool) (s : Str) : Str :=
  if lj then s ++ spacesN (width - s.length) else spacesN (width - s.length) ++ s

/-- A writer run against a specification: the same exception, or the text the specification gives
appended to the writer's, with the capacity those characters need (`WInv`, so the kind of the final
`str` follows). -/
def Writes (w : UWriter) : Py UWriter → Py Str → Prop
  | .ok w', .ok t => w'.text = w.text ++ t ∧ WInv w'
  | .error e, .error e' => e = e'
  | _, _ => False

theorem writes_unique {w : UWriter} {r : Py UWriter} {s s' : Py Str} (h : Writes w r s)
    (h' : Writes w r s') : s = s' := by
  cases r with
  | ok w' =>
    cases s with
    | error _ => exact absurd h id
    | ok t =>
      cases s' with
      | error _ => exact absurd h' id
      | ok t' =>
        have e := h.1.symm.trans h'.1
        rw [List.append_cancel_left e]
  | error e =>
    cases s with
    | ok _ => exact absurd h id
    | error x =>
      cases s' with
      | ok _ => exact absurd h' id
      | error y => simp only [Writes] at h h'; rw [← h, ← h']

theorem writes_of {w : UWriter} {r : Py UWriter} {s : Py Str}
    (ht : r.map (·.text) = s.map (w.text ++ ·)) (hI : ∀ w', r = .ok w' → WInv w') : Writes w r s := by
  cases r with
  | ok w' =>
    cases s with
    | ok t =>
      simp only [Except.map, Except.ok.injEq] at ht
      exact ⟨ht, hI w' rfl⟩
    | error e => simp [Except.map] at ht
  | error e =>
    cases s with
    | ok t => simp [Except.map] at ht
    | error e' =>
      simp only [Except.map, Except.error.injEq] at ht
      exact ht

theorem winv_empty : WInv {} := .inr ⟨rfl, rfl⟩

/-! ## `unicode_fromformat_write_str`, unicodeobject.c:2576-2620 -/

/-- What `%U`, `%V` with an object, `%S`, `%R`, `%A`, `%T` and `%N` append for a `str` (its code
points): the first `precision` characters (all for -1), padded to `width` characters. A precision
below -1, which only the sentinel -2 of a negative `*` reaches (unicodeobject.c:2759-2762), is
`Py_MIN(precision, length)` = a negative count given to `_PyUnicode_FastCopyCharacters` (:2588-2589,
:2609-2611): the `negCopy` marker, the refuted entry `unicodeobj-fromformat-no-negative-copy`. -/
def writeStrSpec (str : Str) (width precision : Int) (lj : Bool) : Py Str :=
  if precision < -1 then .error negCopy
  else .ok (padTo width lj (if precision = -1 then str else str.take precision.toNat))

theorem fmtWriteStr_text (w : UWriter) (str : Str) (width precision : Int) (lj : Bool) :
    (fmtWriteStr w str width precision lj).map (·.text) =
      (writeStrSpec str width precision lj).map (w.text ++ ·) := by
  unfold fmtWriteStr writeStrSpec padTo spacesN
  dsimp only
  split
  · next h =>
    have hp : ¬ precision < -1 := by omega
    rw [if_neg hp]
    have ht : (if precision = -1 then str else str.take precision.toNat) = str := by
      split
      · rfl
      · exact List.take_of_length_le (by omega)
    have h0 : (width - (str.length : Int)).toNat = 0 := by omega
    simp only [ht, h0, List.replicate_zero, List.append_nil, List.nil_append, ite_self,
      Except.map, writeText_text]
  · next h =>
    by_cases e : precision = -1
    · subst e
      have hl : ¬ ((str.length : Int) < 0) := by omega
      simp only [ne_eq, not_true_eq_false, if_false, if_true, if_neg hl,
        if_neg (by omega : ¬ (-1 : Int) < -1), Except.map, Except.ok.injEq, Int.toNat_natCast,
        List.take_length]
      have : (max (width - (str.length : Int)) 0).toNat = (width - (str.length : Int)).toNat := by omega
      rw [this]
    · simp only [ne_eq, e, not_false_eq_true, if_true, if_false]
      by_cases hn : min precision (str.length : Int) < 0
      · rw [if_pos hn, if_pos (show precision < -1 by omega)]
        rfl
      · rw [if_neg hn, if_neg (show ¬ precision < -1 by omega)]
        simp only [Except.map, Except.ok.injEq]
        have h1 : str.take (min precision (str.length : Int)).toNat = str.take precision.toNat :=
          List.take_eq_take_iff.2 (by omega)
        have h2 : (max (width - min precision (str.length : Int)) 0).toNat =
            (width - ((str.take precision.toNat).length : Int)).toNat := by
          rw [List.length_take]
          omega
        rw [h1, h2]

/-- `unicode_fromformat_write_str` appends `writeStrSpec`, for every writer, string, width,
precision and flag: the precision counts code points, the width pads with spaces on the side the
`-` flag says, and a precision below -1 is the negative copy. -/
def WriteStrExact : Prop :=
  ∀ (w : UWriter) (str : Str) (width precision : Int) (lj : Bool), WInv w →
    Writes w (fmtWriteStr w str width precision lj) (writeStrSpec str width precision lj)

theorem writeStrExact_proven : WriteStrExact := by
  intro w str width precision lj hI
  exact writes_of (fmtWriteStr_text w str width precision lj) (fun _ h => fmtWriteStr_inv hI h)

/-- `WriteStrExact` with another function in place of `writeStrSpec`. -/
def WriteStrBy (spec : Str → Int → Int → Bool → Py Str) : Prop :=
  ∀ (w : UWriter) (str : Str) (width precision : Int) (lj : Bool), WInv w →
    Writes w (fmtWriteStr w str width precision lj) (spec str width precision lj)

theorem writeStrBy_unique {spec : Str → Int → Int → Bool → Py Str} (h : WriteStrBy spec)
    (str : Str) (width precision : Int) (lj : Bool) :
    spec str width precision lj = writeStrSpec str width precision lj :=
  (writes_unique (writeStrExact_proven {} str width precision lj winv_empty)
    (h {} str width precision lj winv_empty)).symm

/-- Wrong: the precision ignored. Witness `%.1U` of `'abc'`, `'a'` on 3.15.2. -/
def wsNoPrecision (str : Str) (width _precision : Int) (lj : Bool) : Py Str := .ok (padTo width lj str)
/-- Wrong: always padded on the left. Witness `%-5U|` of `'ab'`, `'ab   |'` on 3.15.2. -/
def wsLeftPad (str : Str) (width precision : Int) (_lj : Bool) : Py Str :=
  writeStrSpec str width precision false
/-- Wrong: the width measured on the string before the precision cut it. Witness `%5.1U|` of
`'abc'`, `'    a|'` on 3.15.2. -/
def wsWidthBeforeCut (str : Str) (width precision : Int) (lj : Bool) : Py Str :=
  if precision < -1 then .error negCopy
  else
    let part := if precision = -1 then str else str.take precision.toNat
    .ok (if lj then part ++ spacesN (width - str.length) else spacesN (width - str.length) ++ part)
/-- Wrong: a width below the length cuts the string. Witness `%1U` of `'abc'`, `'abc'` on 3.15.2. -/
def wsWidthCuts (str : Str) (width precision : Int) (lj : Bool) : Py Str :=
  (writeStrSpec str width precision lj).map fun t => if width ≥ 0 then t.take width.toNat else t

theorem writeStr_rejects : ¬WriteStrBy wsNoPrecision ∧ ¬WriteStrBy wsLeftPad ∧
    ¬WriteStrBy wsWidthBeforeCut ∧ ¬WriteStrBy wsWidthCuts := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (writeStrBy_unique h [97, 98, 99] (-1) 1 false) (by decide)
  · exact absurd (writeStrBy_unique h [97, 98] 5 (-1) true) (by decide)
  · exact absurd (writeStrBy_unique h [97, 98, 99] 5 1 false) (by decide)
  · exact absurd (writeStrBy_unique h [97, 98, 99] 1 (-1) false) (by decide)

/-! ## `unicode_fromformat_write_utf8`, unicodeobject.c:2622-2661 -/

/-- The UTF-8 decoder with `errors="replace"`: `PyUnicode_DecodeUTF8Stateful` with `consumed`
(`stateful`, which leaves a trailing incomplete sequence undecoded) or without. -/
def decodeReplace (b : Bytes) (stateful : Bool) : Py Str :=
  if stateful then (·.1) <$> utf8DecodeStateful b .replace else utf8Decode b .replace

/-- What `%s` (and `%V` with NULL) append for a `const char*`: the bytes before the first NUL, at
most `precision` of them (all for -1; none for a negative `*`), decoded as UTF-8 with `replace`;
when the precision stopped the scan (`length == precision`, :2637), an incomplete sequence at the end
is dropped instead of replaced (:2638-2643); then padded to `width` characters, as code points. -/
def utf8Spec (str : Bytes) (width precision : Int) (lj : Bool) : Py Str := do
  let s := cstrOf str
  let n : Nat := if precision = -1 then s.length else min precision.toNat s.length
  let u ← decodeReplace (s.take n) (precision ≠ -1 ∧ (n : Int) = precision)
  .ok (padTo width lj u)

theorem decodeReplace_loop (b : Bytes) (c : Bool) :
    decodeReplace b c = (utf8DecodeLoop b .replace c (b.length + 1) 0 b []).map (·.1) := by
  cases c
  · simp only [decodeReplace, Bool.false_eq_true, if_false]
    exact utf8Decode_map b .replace
  · simp only [decodeReplace, if_true, utf8DecodeStateful]
    rfl

theorem padTo_neg {width : Int} (hw : width < 0) (lj : Bool) (s : Str) : padTo width lj s = s := by
  unfold padTo spacesN
  have : (width - (s.length : Int)).toNat = 0 := by omega
  rw [this]
  cases lj <;> simp

theorem fmtWriteUtf8_text (w : UWriter) (str : Bytes) (width precision : Int) (lj : Bool) :
    (fmtWriteUtf8 w str width precision lj).map (·.text) =
      (utf8Spec str width precision lj).map (w.text ++ ·) := by
  have hb : ∀ s : List Nat, boundedLen s precision = min precision.toNat s.length := by
    intro s
    unfold boundedLen
    split
    · have : precision.toNat = 0 := by omega
      simp [this]
    · rfl
  -- the pair of the model is the spec's length and flag
  have hpair : (if precision = -1 then ((cstrOf str).length, false)
      else (boundedLen (cstrOf str) precision,
        decide ((boundedLen (cstrOf str) precision : Int) = precision))) =
      ((if precision = -1 then (cstrOf str).length else min precision.toNat (cstrOf str).length),
        decide (precision ≠ -1 ∧ (((if precision = -1 then (cstrOf str).length
          else min precision.toNat (cstrOf str).length) : Nat) : Int) = precision)) := by
    by_cases e : precision = -1
    · simp [e]
    · simp [e, hb]
  unfold fmtWriteUtf8 utf8Spec
  dsimp only
  rw [hpair]
  generalize (if precision = -1 then (cstrOf str).length
    else min precision.toNat (cstrOf str).length) = n
  generalize hc : decide (precision ≠ -1 ∧ ((n : Nat) : Int) = precision) = c
  have hdc : (decodeReplace ((cstrOf str).take n) (precision ≠ -1 ∧ ((n : Nat) : Int) = precision)) =
      decodeReplace ((cstrOf str).take n) c := by
    rw [← hc]
  simp only [hdc]
  split
  · next hw =>
    have ha := decode_agrees w ((cstrOf str).take n) .replace c
    rw [← decodeReplace_loop] at ha
    cases hd : decodeReplace ((cstrOf str).take n) c with
    | error e =>
      rw [hd] at ha
      obtain ⟨_, he⟩ := ha
      simp [he, bind, Except.bind, Except.map]
    | ok u =>
      rw [hd] at ha
      obtain ⟨ht, m, hm⟩ := ha
      simp [hm, bind, Except.bind, Except.map, ht, padTo_neg hw]
  · cases c with
    | false =>
      have hX : decodeReplace ((cstrOf str).take n) false = utf8Decode ((cstrOf str).take n) .replace := rfl
      simp only [↓reduceIte, Bool.false_eq_true, hX]
      cases hd : utf8Decode ((cstrOf str).take n) .replace with
      | error e => rfl
      | ok u =>
        have := fmtWriteStr_text w u width (-1) lj
        simpa [writeStrSpec, bind, Except.bind] using this
    | true =>
      have hX : decodeReplace ((cstrOf str).take n) true =
        (·.1) <$> utf8DecodeStateful ((cstrOf str).take n) .replace := rfl
      simp only [↓reduceIte, hX]
      cases hd : (·.1) <$> utf8DecodeStateful ((cstrOf str).take n) .replace with
      | error e => rfl
      | ok u =>
        have := fmtWriteStr_text w u width (-1) lj
        simpa [writeStrSpec, bind, Except.bind] using this

/-- `unicode_fromformat_write_utf8` appends `utf8Spec`, for every writer, byte string, width,
precision and flag: precision in bytes, stopped by the NUL, a cut incomplete sequence dropped,
invalid bytes replaced by U+FFFD, the width in characters. The two branches (:2647-2650, straight
into the writer, and :2652-2660, through a `str` and `unicode_fromformat_write_str`) agree. -/
def WriteUtf8Exact : Prop :=
  ∀ (w : UWriter) (str : Bytes) (width precision : Int) (lj : Bool), WInv w →
    Writes w (fmtWriteUtf8 w str width precision lj) (utf8Spec str width precision lj)

theorem writeUtf8Exact_proven : WriteUtf8Exact := by
  intro w str width precision lj hI
  exact writes_of (fmtWriteUtf8_text w str width precision lj) (fun _ h => fmtWriteUtf8_inv hI h)

def WriteUtf8By (spec : Bytes → Int → Int → Bool → Py Str) : Prop :=
  ∀ (w : UWriter) (str : Bytes) (width precision : Int) (lj : Bool), WInv w →
    Writes w (fmtWriteUtf8 w str width precision lj) (spec str width precision lj)

theorem writeUtf8By_unique {spec : Bytes → Int → Int → Bool → Py Str} (h : WriteUtf8By spec)
    (str : Bytes) (width precision : Int) (lj : Bool) :
    spec str width precision lj = utf8Spec str width precision lj :=
  (writes_unique (writeUtf8Exact_proven {} str width precision lj winv_empty)
    (h {} str width precision lj winv_empty)).symm

/-- Wrong: the precision counts characters. Witness `%.2s` of `'é€'` in UTF-8, `'é'` on 3.15.2. -/
def w8PrecisionChars (str : Bytes) (width precision : Int) (lj : Bool) : Py Str := do
  let u ← utf8Decode (cstrOf str) .replace
  writeStrSpec u width precision lj
/-- Wrong: a sequence cut by the precision is replaced by U+FFFD. Witness `%.3s` of
`b'a\xe2\x82\xac'`, `'a'` on 3.15.2. -/
def w8CutReplaced (str : Bytes) (width precision : Int) (lj : Bool) : Py Str := do
  let s := cstrOf str
  let n : Nat := if precision = -1 then s.length else min precision.toNat s.length
  let u ← utf8Decode (s.take n) .replace
  .ok (padTo width lj u)
/-- Wrong: the bytes after a NUL are read too. Witness `%s` of `b'a\x00b'`, `'a'` on 3.15.2. -/
def w8PastNul (str : Bytes) (width precision : Int) (lj : Bool) : Py Str := do
  let n : Nat := if precision = -1 then str.length else min precision.toNat str.length
  let u ← decodeReplace (str.take n) (precision ≠ -1 ∧ (n : Int) = precision)
  .ok (padTo width lj u)
/-- Wrong: the width counts bytes. Witness `%3s|` of `'é'` in UTF-8, `'  é|'` on 3.15.2. -/
def w8WidthBytes (str : Bytes) (width precision : Int) (lj : Bool) : Py Str :=
  let n : Nat := if precision = -1 then (cstrOf str).length
    else min precision.toNat (cstrOf str).length
  (utf8Spec str (-1) precision lj).map fun u =>
    if lj then u ++ spacesN (width - n) else spacesN (width - n) ++ u

theorem writeUtf8_rejects : ¬WriteUtf8By w8PrecisionChars ∧ ¬WriteUtf8By w8CutReplaced ∧
    ¬WriteUtf8By w8PastNul ∧ ¬WriteUtf8By w8WidthBytes := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (writeUtf8By_unique h [0xc3, 0xa9, 0xe2, 0x82, 0xac] (-1) 2 false) (by decide +kernel)
  · exact absurd (writeUtf8By_unique h [97, 0xe2, 0x82, 0xac] (-1) 3 false) (by decide +kernel)
  · exact absurd (writeUtf8By_unique h [97, 0, 98] (-1) (-1) false) (by decide +kernel)
  · exact absurd (writeUtf8By_unique h [0xc3, 0xa9] 3 (-1) false) (by decide +kernel)

/-! ## `unicode_fromformat_write_wcstr`, unicodeobject.c:2663-2690 -/

/-- What `%ls` (and `%lV` with NULL) append for a `const wchar_t*` (four bytes on the pod, read as
`Py_UCS4`): the units before the first NUL, at most `precision` of them (all for -1, none for a
negative `*`); `ValueError` naming the first unit above U+10FFFF among them (`find_maxchar_surrogates`,
unicodeobject.c:1601-1637, on both branches); else those characters padded to `width`. -/
def wcSpec (str : Str) (width precision : Int) (lj : Bool) : Py Str :=
  let s := str.takeWhile (· != 0)
  let part := if precision = -1 then s else s.take precision.toNat
  match part.find? (fun c => decide (c > maxUnicode)) with
  | some ch => .error (wideError ch)
  | none => .ok (padTo width lj part)

theorem findMax_first : ∀ (t : Str) (m : Nat), m ≤ maxUnicode →
    (findMaxcharSurrogates t m).map (fun _ => ()) =
      match t.find? (fun c => decide (c > maxUnicode)) with
      | some ch => .error (wideError ch)
      | none => .ok () := by
  intro t
  induction t with
  | nil => intro m _; rfl
  | cons c t ih =>
    intro m hm
    by_cases hc : c > maxUnicode
    · have hcm : c > m := by omega
      simp [findMaxcharSurrogates, List.find?_cons, hc, hcm, Except.map]
    · have hf : List.find? (fun c => decide (c > maxUnicode)) (c :: t) =
          List.find? (fun c => decide (c > maxUnicode)) t := by
        simp [List.find?_cons, hc]
      rw [hf]
      simp only [findMaxcharSurrogates]
      split
      · (try rw [if_neg hc])
        exact ih c (by omega)
      · exact ih m hm

theorem sizedWide_take (s : Str) (n : Nat) : sizedWide (s.take n) (n : Int) = s.take n := by
  unfold sizedWide
  rw [if_neg (by omega), Int.toNat_natCast, List.take_take, Nat.min_self]

theorem fmtWriteWcstr_text (w : UWriter) (str : Str) (width precision : Int) (lj : Bool) :
    (fmtWriteWcstr w str width precision lj).map (·.text) =
      (wcSpec str width precision lj).map (w.text ++ ·) := by
  unfold fmtWriteWcstr wcSpec
  dsimp only
  generalize hL : (if precision = -1 then (str.takeWhile (· != 0)).length
    else boundedLen (str.takeWhile (· != 0)) precision) = L
  have hpart : (str.takeWhile (· != 0)).take L =
      (if precision = -1 then str.takeWhile (· != 0) else (str.takeWhile (· != 0)).take precision.toNat) := by
    rw [← hL]
    by_cases e : precision = -1
    · simp [e]
    · simp only [e, if_false]
      unfold boundedLen
      split
      · have : precision.toNat = 0 := by omega
        simp [this]
      · exact List.take_eq_take_iff.2 (by omega)
  split
  · next hw =>
    unfold writeWide
    rw [sizedWide_take, hpart]
    generalize (if precision = -1 then str.takeWhile (· != 0)
      else (str.takeWhile (· != 0)).take precision.toNat) = part
    have hF := findMax_first part 0 (by decide)
    by_cases he : part = []
    · subst he
      simp [bind, Except.bind, Except.map, padTo_neg hw]
    · have hne : part.isEmpty = false := by simpa [List.isEmpty_iff] using he
      cases hm : findMaxcharSurrogates part 0 with
      | error e =>
        rw [hm] at hF
        cases hfd : List.find? (fun c => decide (c > maxUnicode)) part with
        | none => rw [hfd] at hF; simp [Except.map] at hF
        | some ch =>
          rw [hfd] at hF
          simp only [Except.map, Except.error.injEq] at hF
          subst hF
          simp [hne, hm, bind, Except.bind, Except.map]
      | ok m =>
        rw [hm] at hF
        cases hfd : List.find? (fun c => decide (c > maxUnicode)) part with
        | some ch => rw [hfd] at hF; simp [Except.map] at hF
        | none => simp [hne, hm, bind, Except.bind, Except.map, padTo_neg hw]
  · rw [hpart]
    generalize (if precision = -1 then str.takeWhile (· != 0)
      else (str.takeWhile (· != 0)).take precision.toNat) = part
    have hF := findMax_first part 0 (by decide)
    by_cases he : part = []
    · subst he
      have := fmtWriteStr_text w [] width (-1) lj
      simpa [writeStrSpec] using this
    · have hne : part.isEmpty = false := by simpa [List.isEmpty_iff] using he
      cases hm : findMaxcharSurrogates part 0 with
      | error e =>
        rw [hm] at hF
        cases hfd : List.find? (fun c => decide (c > maxUnicode)) part with
        | none => rw [hfd] at hF; simp [Except.map] at hF
        | some ch =>
          rw [hfd] at hF
          simp only [Except.map, Except.error.injEq] at hF
          subst hF
          simp [hne, hm, bind, Except.bind, Except.map]
      | ok m =>
        rw [hm] at hF
        cases hfd : List.find? (fun c => decide (c > maxUnicode)) part with
        | some ch => rw [hfd] at hF; simp [Except.map] at hF
        | none =>
          have := fmtWriteStr_text w part width (-1) lj
          simpa [hne, hm, writeStrSpec, bind, Except.bind] using this

/-- `unicode_fromformat_write_wcstr` appends `wcSpec`, for every writer, wide string, width,
precision and flag; its two branches (:2678-2681 through `PyUnicodeWriter_WriteWideChar`, :2683-2689
through `PyUnicode_FromWideChar`) agree, the out of range unit included. -/
def WriteWcstrExact : Prop :=
  ∀ (w : UWriter) (str : Str) (width precision : Int) (lj : Bool), WInv w →
    Writes w (fmtWriteWcstr w str width precision lj) (wcSpec str width precision lj)

theorem writeWcstrExact_proven : WriteWcstrExact := by
  intro w str width precision lj hI
  exact writes_of (fmtWriteWcstr_text w str width precision lj) (fun _ h => fmtWriteWcstr_inv hI h)

def WriteWcstrBy (spec : Str → Int → Int → Bool → Py Str) : Prop :=
  ∀ (w : UWriter) (str : Str) (width precision : Int) (lj : Bool), WInv w →
    Writes w (fmtWriteWcstr w str width precision lj) (spec str width precision lj)

theorem writeWcstrBy_unique {spec : Str → Int → Int → Bool → Py Str} (h : WriteWcstrBy spec)
    (str : Str) (width precision : Int) (lj : Bool) :
    spec str width precision lj = wcSpec str width precision lj :=
  (writes_unique (writeWcstrExact_proven {} str width precision lj winv_empty)
    (h {} str width precision lj winv_empty)).symm

/-- Wrong: the units after a NUL are read too. Witness `%ls` of `[97, 0, 98]`, `'a'` on 3.15.2. -/
def wwPastNul (str : Str) (width precision : Int) (lj : Bool) : Py Str :=
  wcSpec (str.filter (· != 0)) width precision lj
/-- Wrong: a unit above U+10FFFF is dropped. Witness `%ls` of `[97, 0x110000]`, `ValueError` on
3.15.2. -/
def wwDropBad (str : Str) (width precision : Int) (lj : Bool) : Py Str :=
  wcSpec (str.filter (· ≤ maxUnicode)) width precision lj
/-- Wrong: the error names the largest unit. Witness `%ls` of `[0x110000, 0x110001]`, `U+110000`
on 3.15.2. -/
def wwNamesMax (str : Str) (width precision : Int) (lj : Bool) : Py Str :=
  match wcSpec str width precision lj with
  | .error _ =>
    let s := str.takeWhile (· != 0)
    let part := if precision = -1 then s else s.take precision.toNat
    .error (wideError (maxCharOf part))
  | r => r
/-- Wrong: the whole string checked, not only what the precision keeps. Witness `%.1ls` of
`[97, 0x110000]`, `'a'` on 3.15.2. -/
def wwCheckAll (str : Str) (width precision : Int) (lj : Bool) : Py Str :=
  match wcSpec str width (-1) lj with
  | .error e => .error e
  | .ok _ => wcSpec str width precision lj

theorem writeWcstr_rejects : ¬WriteWcstrBy wwPastNul ∧ ¬WriteWcstrBy wwDropBad ∧
    ¬WriteWcstrBy wwNamesMax ∧ ¬WriteWcstrBy wwCheckAll := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (writeWcstrBy_unique h [97, 0, 98] (-1) (-1) false) (by decide +kernel)
  · exact absurd (writeWcstrBy_unique h [97, 0x110000] (-1) (-1) false) (by decide +kernel)
  · exact absurd (writeWcstrBy_unique h [0x110000, 0x110001] (-1) (-1) false) (by decide +kernel)
  · exact absurd (writeWcstrBy_unique h [97, 0x110000] (-1) 1 false) (by decide +kernel)

end PyLean.UnicodeObj

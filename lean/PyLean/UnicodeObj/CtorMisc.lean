import PyLean.UnicodeObj.CtorNew
import PyLean.UnicodeObj.StrFormatDoc
import PyLean.UnicodeObj.TextCase
import PyLean.UnicodeObj.FormatPercent
import PyLean.UnicodeObj.FormatPercentLoop
import PyLean.UnicodeObj.CapiNew

/-!
Four small entry points of Objects/unicodeobject.c (CPython 3.15.2):

* `_PyUnicode_TransformDecimalAndSpaceToASCII` (:9514-9558), which `int()`, `float()` and
  `complex()` run on a `str` before parsing it (Objects/longobject.c:3193,
  Objects/floatobject.c:189, Objects/complexobject.c:1081);
* `unicode_iteritem` (:14051-14063), new in 3.15: the `_tp_iteritem` step the specialized
  `FOR_ITER` uses to iterate a `str` without an iterator object (Python/bytecodes.c:3875);
* `unicode_mod` (:13777-13783), the `nb_remainder` slot of `str`;
* `unicode___format___impl` (:13503-13519), `str.__format__`, over the format-spec model of
  `FormatSpec.lean` / `StrFormatDoc.lean`, with the identity of the result, which
  `_PyUnicodeWriter_WriteStr` and `_PyUnicodeWriter_Finish` decide.
-/

namespace PyLean.UnicodeObj.CtorMisc

open PyLean PyLean.UnicodeObj PyLean.UnicodeObj.CtorNew

/-! ## `_PyUnicode_TransformDecimalAndSpaceToASCII` -/

/-- Its argument: a `str` (`PyUnicode_Check`, any subclass) or anything else. -/
inductive TArg where
  | str (s : Str)
  | nonStr

/-- The result: its text, and whether it is the argument itself. -/
structure TRes where
  val : Str
  same : Bool
  deriving Repr, DecidableEq

/-- `_PyUnicode_TransformDecimalAndSpaceToASCII(unicode)`, :9514-9558: `PyErr_BadInternalCall()`
for a non-`str` (:9517-9520, which reports line 9518); the argument itself when it is ASCII
(:9521-9524); `PyUnicode_New(len, 127)` (:9527-9530: its size check, `len > (PY_SSIZE_T_MAX -
sizeof(PyASCIIObject)) / 1 - 1`, unicodeobject.c:1325-1326, then the allocator, `refuse`); then the
loop (:9535-9554, `transformLoop`, TextCase.lean), which writes `'?'` and cuts the length at the
first character that is not below 127, whitespace or a decimal digit. -/
def transformC (refuse : Bool) (a : TArg) : Py TRes :=
  match a with
  | .nonStr => .error (CapiNew.badCallAt 9518)
  | .str s =>
    if isAscii s then .ok ⟨s, true⟩
    else if (s.length : Int) > (ssizeMax - 40) / 1 - 1 then .error memoryErr
    else if refuse then .error memoryErr
    else .ok ⟨transformLoop s, false⟩

/-- What one character becomes: itself below 127, `' '` for whitespace, its digit. -/
def transformChar (c : Nat) : Nat :=
  if c < 127 then c else if isSpace c then 32 else 48 + (toDecimalDigit c).toNat

/-- Kept: below 127 (U+007F is not!), `str.isspace` whitespace, or a decimal digit (`Nd`). -/
def transformKeeps (c : Nat) : Bool := c < 127 || isSpace c || isDecimalDigit c

/-- The closed form: the longest prefix of kept characters, each mapped; then `'?'` if anything
was left. -/
def transformSpec (s : Str) : Str :=
  let pre := s.takeWhile transformKeeps
  pre.map transformChar ++ (if pre.length < s.length then [63] else [])

/-- `_PyUnicode_TransformDecimalAndSpaceToASCII`, for every argument and allocator: a non-`str` is
`SystemError`; an ASCII `str` (U+007F included) is returned itself; any other `str` is a new
string: each character below 127 kept, each whitespace character (`str.isspace`, so U+0085,
U+00A0, U+1680, U+2000..U+200A, U+2028, U+2029, U+202F, U+205F, U+3000 and U+001C..U+001F) made
`' '`, each decimal digit of any script made its ASCII digit, up to the first other character,
which is `'?'` and ends the result; or `MemoryError` when the allocator refuses (or past `PyUnicode_New`'s limit for the one-byte
kind, which no `str` of a wider kind reaches). For code points up
to U+10FFFF the result is ASCII. -/
def TransformExact : Prop :=
  ∀ (refuse : Bool) (a : TArg),
    transformC refuse a =
      (match a with
       | .nonStr => .error (CapiNew.badCallAt 9518)
       | .str s =>
         if isAscii s then .ok ⟨s, true⟩
         else if (s.length : Int) > ssizeMax - 41 then .error memoryErr
         else if refuse then .error memoryErr
         else .ok ⟨transformSpec s, false⟩) ∧
    ∀ s, a = .str s → Str.Valid s → ∀ c ∈ transformSpec s, c < 128

theorem transformLoop_spec (s : Str) : transformLoop s = transformSpec s := by
  induction s with
  | nil => rfl
  | cons x xs ih =>
    unfold transformLoop transformSpec
    simp only [List.takeWhile_cons, transformKeeps]
    by_cases h1 : x < 127
    · simp only [h1, decide_true, Bool.true_or, ite_true, List.map_cons, List.length_cons,
        List.cons_append]
      rw [ih]; unfold transformSpec transformChar; simp [h1]
    · by_cases h2 : isSpace x = true
      · simp only [h1, h2, decide_false, Bool.false_or, Bool.true_or, ite_true, ite_false,
          List.map_cons, List.length_cons, List.cons_append]
        rw [ih]; unfold transformSpec transformChar; simp [h1, h2]
      · by_cases h3 : toDecimalDigit x < 0
        · have : isDecimalDigit x = false := by simp [isDecimalDigit, h3]
          simp [h1, h2, h3, this]
        · have : isDecimalDigit x = true := by simp [isDecimalDigit, h3]
          simp only [h1, h2, h3, this, decide_false, Bool.false_or, Bool.or_true, ite_true, ite_false,
            List.map_cons, List.length_cons, List.cons_append]
          rw [ih]; unfold transformSpec transformChar; simp [h1, h2]

theorem transformExact_proven : TransformExact := by
  intro refuse a
  refine ⟨?_, ?_⟩
  · cases a with
    | nonStr => rfl
    | str s =>
      unfold transformC
      by_cases ha : isAscii s = true
      · simp [ha]
      · have e : ssizeMax - 40 - 1 = ssizeMax - 41 := by omega
        simp [ha, transformLoop_spec, e]
  · intro s hs hv c hc
    rw [← transformLoop_spec] at hc
    exact transformLoop_ascii s hv c hc

/-! ## `unicode_iteritem` -/

/-- What `unicode_iteritem` returns (`_PyObjectIndexPair`): no object with the index unchanged
(exhausted), the character with the next index, or no object with index -1 and an exception. -/
inductive IterOut where
  | done (index : Nat)
  /-- The one-character `str`, whether it is the static LATIN1 singleton, the next index. -/
  | item (s : Str) (latin1 : Bool) (index : Nat)
  | err (e : PyExc)
  deriving Repr, DecidableEq

/-- `unicode_char(ch)`, :1833-1855: `get_latin1_char` below 256 (:1836-1838); otherwise
`PyUnicode_New(1, ch)` (:1841-1844), which refuses a code point above U+10FFFF with `SystemError`
(unicodeobject.c:1310-1314) and can be refused by the allocator, then the unit written. -/
def unicodeChar (refuse : Bool) (ch : Nat) : Py (Str × Bool) :=
  if ch < 256 then .ok ([ch], true)
  else if ch > maxUnicode then .error CapiNew.invalidMaxErr
  else if refuse then .error memoryErr
  else .ok ([ch], false)

/-- `unicode_iteritem(obj, index)`, :14051-14063, for an index `>= 0` (the iteration index
`FOR_ITER` keeps, which starts at 0 and only grows, Python/bytecodes.c:3872-3886). -/
def iterItem (refuse : Bool) (s : Str) (index : Nat) : IterOut :=
  if index ≥ s.length then .done index                              -- :14055-14057
  else
    match unicodeChar refuse (s.getD index 0) with                  -- :14058-14061
    | .error e => .err e                                            -- :14061, index -1
    | .ok (c, l) => .item c l (index + 1)

/-- The loop `for c in s` runs: the step from `i` until it reports exhaustion or an error. -/
def iterRun (refuse : Bool) (s : Str) : Nat → Nat → List Str × Option PyExc
  | 0, _ => ([], none)
  | fuel + 1, i =>
    match iterItem refuse s i with
    | .done _ => ([], none)
    | .item c _ j => let (r, e) := iterRun refuse s fuel j; (c :: r, e)
    | .err e => ([], some e)

/-- `unicode_iteritem`, for every allocator, string of code points up to U+10FFFF and index:
past the end it reports exhaustion with the index unchanged; otherwise it returns `s[index]` and
`index + 1`, the static singleton for a code point below 256 (never refused), and for one above
U+00FF a new string or, if the allocator refuses, the error with index -1. With an allocator that
never refuses, iterating from any `i <= len(s)` yields exactly `s[i:]` character by character and
then stops. -/
def IterItemExact : Prop :=
  ∀ (refuse : Bool) (s : Str), Str.Valid s →
    (∀ index : Nat, iterItem refuse s index =
      if index ≥ s.length then .done index
      else
        let ch := s.getD index 0
        if ch < 256 then .item [ch] true (index + 1)
        else if refuse then .err memoryErr
        else .item [ch] false (index + 1)) ∧
    ∀ i, i ≤ s.length → iterRun false s (s.length - i + 1) i = ((s.drop i).map fun c => [c], none)

theorem getD_valid (s : Str) (hv : Str.Valid s) (i : Nat) (h : i < s.length) : s.getD i 0 ≤ maxUnicode := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact hv _ (List.getElem_mem h)

theorem iterItem_step (refuse : Bool) (s : Str) (hv : Str.Valid s) (index : Nat) :
    iterItem refuse s index =
      if index ≥ s.length then .done index
      else
        let ch := s.getD index 0
        if ch < 256 then .item [ch] true (index + 1)
        else if refuse then .err memoryErr
        else .item [ch] false (index + 1) := by
  unfold iterItem unicodeChar
  by_cases h : index ≥ s.length
  · simp [h]
  · have hb := getD_valid s hv index (by omega)
    simp only [h, ite_false]
    generalize s.getD index 0 = ch at hb ⊢
    have : ¬ ch > maxUnicode := by omega
    by_cases h2 : ch < 256
    · simp [h2]
    · cases refuse <;> simp [h2, this]

theorem iterItemExact_proven : IterItemExact := by
  intro refuse s hv
  refine ⟨iterItem_step refuse s hv, ?_⟩
  intro i hi
  obtain ⟨k, hk⟩ : ∃ k, k = s.length - i := ⟨_, rfl⟩
  induction k generalizing i with
  | zero =>
    have : i = s.length := by omega
    subst this
    rw [show s.length - s.length + 1 = 0 + 1 by omega]
    simp [iterRun, iterItem_step false s hv]
  | succ k ih =>
    rw [← hk]
    have hlt : i < s.length := by omega
    have hstep : iterItem false s i = .item [s.getD i 0] (decide (s.getD i 0 < 256)) (i + 1) := by
      rw [iterItem_step false s hv]
      simp only [show ¬ (i ≥ s.length) by omega, ite_false]
      generalize s.getD i 0 = ch
      by_cases h2 : ch < 256 <;> simp [h2]
    rw [show k + 1 + 1 = (s.length - (i + 1) + 1) + 1 by omega]
    rw [iterRun, hstep]
    have := ih (i + 1) (by omega) (by omega)
    simp only [this]
    rw [List.drop_eq_getElem_cons hlt]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
      List.map_cons]

/-! ## `unicode___format___impl` -/

/-- `_PyUnicodeWriter_WriteStr(writer, str)` on the fresh writer of :13510 (no buffer, no
overallocation), then `_PyUnicodeWriter_Finish`: nothing is written for an empty `str`
(unicode_writer.c:287-289) and `Finish` returns the empty singleton (:591-594); otherwise the
writer keeps the object itself, read-only (:291-299), and `Finish` returns it (:599-602). -/
def writeFirst (v : Str) (tp : Option Ty) (src : Src) : RObj :=
  if v = [] then emptyObj else ⟨v, tp, src⟩

/-- `PyUnicode_MAX_CHAR_VALUE` of a canonical string (Include/cpython/unicodeobject.h), which is
also what `find_max_char` returns for a range (Objects/stringlib/find_max_char.h:21-44 for one-byte
data, :60-128 for two- and four-byte data, which stop at the first character past their mask
limit): 127, 255, 65535 or 1114111 by the widest character. -/
def charBound (s : Str) : Nat :=
  if s.all (· < 128) then 127 else if s.all (· < 256) then 255
  else if s.all (· < 65536) then 65535 else 1114111

/-- `_PyUnicode_FindMaxChar(value, 0, len)`, unicodeobject.c:2354-2385: `PyUnicode_MAX_CHAR_VALUE`
for the whole string (:2363-2364), 127 for an empty range (:2366-2367) or an ASCII string
(:2369-2370), else `find_max_char` of the range (:2371-2384). -/
def findMaxChar (value : Str) (len : Nat) : Nat :=
  if len = value.length then charBound value
  else if len = 0 then 127
  else if value.all (· < 128) then 127
  else charBound (value.take len)

/-- The length `format_string_internal` copies: the precision when it cuts (:1154-1156). -/
def fmtLen (value : Str) (f : FormatSpec) : Nat :=
  if f.precision ≥ 0 ∧ value.length ≥ f.precision then f.precision.toNat else value.length

/-- The `maxchar` `format_string_internal` asks the writer for, unicode_formatter.c:1158-1166:
`writer->maxchar`, which is 0 for the fresh writer of :13510 (`_PyUnicodeWriter_Init` zeroes it,
unicode_writer.c:90-101), the fill character when there is padding, and `_PyUnicode_FindMaxChar`
of the copied range when `PyUnicode_MAX_CHAR_VALUE(value)` exceeds what it has. -/
def fmtMaxChar (value : Str) (f : FormatSpec) : Nat :=
  let len := fmtLen value f
  let pad := calcPadding len f.width f.align
  let m := if pad.1 ≠ 0 ∨ pad.2.1 ≠ 0 then max 0 f.fillChar else 0
  if charBound value > m then max m (findMaxChar value len) else m

/-- `_PyUnicode_Result(unicode)`, unicodeobject.c:717-746, on the writer's buffer: the empty
singleton for length 0 (:723-729), the static LATIN1 singleton of the character for length 1 in
the one-byte kind (:731-742), else the buffer itself, a new exact `str` (:744-745). -/
def unicodeResult (out : Str) (kind1 : Bool) : RObj :=
  if out.length = 0 then emptyObj
  else if out.length = 1 ∧ kind1 = true then ⟨out, none, .latin1⟩
  else ⟨out, none, .new⟩

/-- `_PyUnicodeWriter_Finish` (unicode_writer.c:586-616) after the slow path of
`format_string_internal` wrote `out`: the empty singleton when nothing was written (`pos == 0`,
:591-594; `_PyUnicodeWriter_Prepare` of 0 characters makes no buffer, Include/cpython/
unicodeobject.h:561-567); otherwise the buffer is not read-only and is exactly `pos` long
(`_PyUnicodeWriter_PrepareInternal`, unicode_writer.c:159-235, with no overallocation and no
`min_length` on this writer, so the resize of :604-612 is skipped), and `_PyUnicode_Result` (:615)
decides; the buffer's kind is one byte when `max(maxchar, min_char)` (min_char 127, :179) is below
256 (`PyUnicode_New`). -/
def finishFmt (value : Str) (f : FormatSpec) (out : Str) : RObj :=
  if out.length = 0 then emptyObj
  else unicodeResult out (decide (max (fmtMaxChar value f) 127 < 256))

/-- The fast path of `format_string_internal` (unicode_formatter.c:1146-1150). -/
def fastPath (f : FormatSpec) (value : Str) : Bool :=
  (f.width == -1 || decide (f.width ≤ value.length)) &&
    (f.precision == -1 || decide (f.precision ≥ value.length))

/-- `format_string_internal` writing into the fresh writer, unicode_formatter.c:1096-1187: the
refusals of :1109-1144 and the padded text are `formatStringInternal`'s (FormatSpec.lean), the fast
path writes `value` itself (:1146-1150), the slow path fills a fresh buffer (:1168-1183) that
`_PyUnicodeWriter_Finish` turns into the result (`finishFmt`). -/
def formatStringW (selfTy : Option Ty) (value : Str) (f : FormatSpec) : Py RObj :=
  match formatStringInternal value f with
  | .error e => .error e
  | .ok out => if fastPath f value then .ok (writeFirst value selfTy .arg) else .ok (finishFmt value f out)

/-- `unicode___format___impl(self, format_spec)`, unicodeobject.c:13503-13519, with
`_PyUnicode_FormatAdvancedWriter` (unicode_formatter.c:1791-1825) inlined: `selfTy` is the class
of `self` (`none`: exact `str`), `strObj` what `PyObject_Str(self)` gives (`format_obj`,
:1777-1789; a subclass's `__str__` can raise or return any `str`). The writer's allocator is not
modelled (as in FormatSpec.lean). -/
def unicodeFormatImpl (selfTy : Option Ty) (strObj : Py RObj) (value spec : Str) : Py RObj :=
  let tpName := (selfTy.map (·.tpName)).getD "str"
  if spec.isEmpty then                                          -- :1801-1806
    if selfTy.isNone then .ok (writeFirst value Option.none .arg)
    else
      match strObj with
      | .error e => .error e
      | .ok r => .ok (writeFirst r.val r.tp r.src)
  else do
    let f ← parseFormatSpec tpName spec 115 60                 -- :1809-1811
    if f.type == 115 then formatStringW selfTy value f          -- :1814-1817
    else .error (unknownPresentationType f.type tpName)         -- :1818-1822

/-- The identity of a formatted result, as `str` promises it: the empty singleton for no text, the
shared one-character string `chr(c)` for a single character below U+0100, otherwise a new exact
`str`. -/
def fmtResult (out : Str) : RObj :=
  match out with
  | [] => emptyObj
  | [c] => if c < 256 then ⟨[c], none, .latin1⟩ else ⟨[c], none, .new⟩
  | _ => ⟨out, none, .new⟩

/-- `str.__format__` as documented, with the identity of the result: an empty spec gives `self`
for an exact `str` and the object `str(self)` returned for a subclass instance (its `__str__` can
raise); any other spec the grammar describes (`SpecFields.WF`) is read as `docParse` says, a sign,
`z`, `#` or `=` refused, the `s` type laid out as `docStr` says and any other type refused with the
type's name; the result is the empty singleton when empty, `self` itself (of `self`'s class, so a
subclass instance) when neither width nor precision changes it, the shared LATIN1 singleton
`chr(c)` when the result is one character `c` below U+0100 (`'ab'.__format__('.1') is 'a'`,
`''.__format__('1') is ' '`), and a new exact `str` otherwise. -/
def formatImplSpec (selfTy : Option Ty) (strObj : Py RObj) (value : Str) (d : SpecFields) : Py RObj :=
  let tpName := (selfTy.map (·.tpName)).getD "str"
  if renderSpec d = [] then
    (if selfTy.isNone then .ok (writeFirst value Option.none .arg)
     else strObj.map fun r => writeFirst r.val r.tp r.src)
  else docParse tpName d 115 60 >>= fun f =>
    if f.type = 115 then
      (docStr value f).map fun out => if fastPath f value then writeFirst value selfTy .arg else fmtResult out
    else .error (unknownTypeMessage f.type tpName)

def FormatImplExact : Prop :=
  ∀ (selfTy : Option Ty) (strObj : Py RObj) (value : Str) (d : SpecFields), d.WF →
    unicodeFormatImpl selfTy strObj value (renderSpec d) = formatImplSpec selfTy strObj value d

theorem charBound_lt (s : Str) : charBound s < 256 ↔ ∀ c ∈ s, c < 256 := by
  unfold charBound
  by_cases h1 : (s.all fun x => decide (x < 128)) = true
  · simp only [h1, ite_true]
    simp only [List.all_eq_true, decide_eq_true_eq] at h1
    exact ⟨fun _ c hc => by have := h1 c hc; omega, fun _ => by decide⟩
  · by_cases h2 : (s.all fun x => decide (x < 256)) = true
    · simp only [h1, h2, ite_true, Bool.false_eq_true, ite_false]
      simp only [List.all_eq_true, decide_eq_true_eq] at h2
      exact ⟨fun _ => h2, fun _ => by decide⟩
    · have hn : ¬ ∀ c ∈ s, c < 256 := by simpa [List.all_eq_true] using h2
      simp only [h1, h2, Bool.false_eq_true, ite_false]
      constructor
      · intro h; split at h <;> omega
      · intro h; exact absurd h hn

theorem findMaxChar_lt (value : Str) (len : Nat) :
    findMaxChar value len < 256 ↔ ∀ c ∈ value.take len, c < 256 := by
  unfold findMaxChar
  by_cases h1 : len = value.length
  · subst h1; simp only [ite_true, List.take_length]; exact charBound_lt value
  · simp only [h1, ite_false]
    by_cases h2 : len = 0
    · subst h2; simp
    · simp only [h2, ite_false]
      by_cases h3 : (value.all fun x => decide (x < 128)) = true
      · simp only [h3, ite_true]
        simp only [List.all_eq_true, decide_eq_true_eq] at h3
        exact ⟨fun _ c hc => by have := h3 c (List.mem_of_mem_take hc); omega, fun _ => by decide⟩
      · simp only [h3, Bool.false_eq_true, ite_false]; exact charBound_lt _

theorem fmtKind1 (value : Str) (f : FormatSpec) :
    max (fmtMaxChar value f) 127 < 256 ↔
      (((calcPadding (fmtLen value f) f.width f.align).1 ≠ 0 ∨
        (calcPadding (fmtLen value f) f.width f.align).2.1 ≠ 0) → f.fillChar < 256) ∧
      ∀ c ∈ value.take (fmtLen value f), c < 256 := by
  unfold fmtMaxChar
  have hfm := findMaxChar_lt value (fmtLen value f)
  have hcb := charBound_lt value
  simp only []
  generalize (calcPadding (fmtLen value f) f.width f.align).1 = l
  generalize (calcPadding (fmtLen value f) f.width f.align).2.1 = r
  generalize findMaxChar value (fmtLen value f) = fm at hfm ⊢
  generalize charBound value = cb at hcb ⊢
  by_cases hp : l ≠ 0 ∨ r ≠ 0
  · rw [if_pos hp]
    by_cases hb : cb > max 0 f.fillChar
    · rw [if_pos hb]
      constructor
      · intro h; exact ⟨fun _ => by omega, hfm.mp (by omega)⟩
      · intro h; have := h.1 hp; have := hfm.mpr h.2; omega
    · rw [if_neg hb]
      constructor
      · intro h
        refine ⟨fun _ => by omega, fun c hc => ?_⟩
        exact hcb.mp (by omega) c (List.mem_of_mem_take hc)
      · intro h; have := h.1 hp; omega
  · rw [if_neg hp]
    by_cases hb : cb > 0
    · rw [if_pos hb]
      constructor
      · intro h; exact ⟨fun h' => absurd h' hp, hfm.mp (by omega)⟩
      · intro h; have := hfm.mpr h.2; omega
    · rw [if_neg hb]
      constructor
      · intro _
        exact ⟨fun h' => absurd h' hp, fun c hc => hcb.mp (by omega) c (List.mem_of_mem_take hc)⟩
      · intro _; omega

theorem finishFmt_eq (value : Str) (f : FormatSpec) (out : Str)
    (hk : max (fmtMaxChar value f) 127 < 256 ↔ ∀ c ∈ out, c < 256) :
    finishFmt value f out = fmtResult out := by
  unfold finishFmt unicodeResult fmtResult
  match out, hk with
  | [], _ => rfl
  | [c], hk =>
    by_cases h : c < 256
    · have hm : max (fmtMaxChar value f) 127 < 256 := hk.mpr (by simpa using h)
      simp [hm, h]
    · have hm : ¬ max (fmtMaxChar value f) 127 < 256 := fun hm => h (by simpa using hk.mp hm)
      simp [hm, h]
  | _ :: _ :: _, _ => simp

theorem fmtLen_take (value : Str) (f : FormatSpec) :
    (if f.precision ≥ 0 ∧ value.length ≥ f.precision then value.take f.precision.toNat else value) =
      value.take (fmtLen value f) ∧
    (value.take (fmtLen value f)).length = fmtLen value f := by
  unfold fmtLen
  by_cases h : f.precision ≥ 0 ∧ value.length ≥ f.precision
  · simp only [h, and_self, ite_true, List.length_take]
    exact ⟨trivial, Nat.min_eq_left (Int.toNat_le.mpr h.2)⟩
  · simp [h]

theorem slow_kind (value : Str) (f : FormatSpec) (out : Str)
    (hs : formatStringInternal value f = .ok out) (hf : fastPath f value = false) :
    (max (fmtMaxChar value f) 127 < 256 ↔ ∀ c ∈ out, c < 256) := by
  rw [fmtKind1]
  unfold formatStringInternal at hs
  unfold fastPath at hf
  obtain ⟨hc, hl⟩ := fmtLen_take value f
  split at hs
  · split at hs <;> cases hs
  split at hs
  · cases hs
  split at hs
  · cases hs
  split at hs
  · cases hs
  split at hs
  · rename_i hfast
    exfalso
    simp only [Bool.and_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq,
      decide_eq_false_iff_not] at hf
    rcases hfast with ⟨h1, h2⟩
    rcases hf with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rcases h1 with h1 | h1
      · exact ha (by simpa using h1)
      · exact hb h1
    · rcases h2 with h2 | h2
      · exact ha (by simpa using h2)
      · exact hb h2
  · rw [hc] at hs
    simp only [hl] at hs
    generalize calcPadding (fmtLen value f) f.width f.align = p at hs ⊢
    obtain ⟨l, r, t⟩ := p
    simp only [Except.ok.injEq] at hs
    subst hs
    simp only [fillPadding, List.mem_append, List.mem_replicate]
    constructor
    · rintro ⟨hfill, hcont⟩ c hc
      rcases hc with (⟨hl0, rfl⟩ | hc) | ⟨hr0, rfl⟩
      · exact hfill (Or.inl hl0)
      · exact hcont c hc
      · exact hfill (Or.inr hr0)
    · intro h
      refine ⟨fun hp => ?_, fun c hc => h c (Or.inl (Or.inr hc))⟩
      rcases hp with hp | hp
      · exact h _ (Or.inl (Or.inl ⟨hp, rfl⟩))
      · exact h _ (Or.inr ⟨hp, rfl⟩)

theorem formatImplExact_proven : FormatImplExact := by
  intro selfTy strObj value d hd
  unfold unicodeFormatImpl formatImplSpec
  by_cases he : renderSpec d = []
  · rw [he]
    cases selfTy with
    | none => rfl
    | some t => cases strObj <;> rfl
  · have hne : (renderSpec d).isEmpty = false := by
      cases h : renderSpec d with
      | nil => exact absurd h he
      | cons _ _ => rfl
    simp only [hne, Bool.false_eq_true, ite_false, he]
    have hp := parseDoc_proven ((selfTy.map (·.tpName)).getD "str") d 115 60 hd
    rw [hp]
    cases hq : docParse ((selfTy.map (·.tpName)).getD "str") d 115 60 with
    | error e => rfl
    | ok f =>
      have hi : SpecInv f := parse_inv (t := (selfTy.map (·.tpName)).getD "str") (spec := renderSpec d)
        (dt := 115) (da := 60) (by rfl) (by rw [hp, hq])
      simp only [bind, Except.bind]
      by_cases ht : f.type = 115
      · simp only [ht, beq_self_eq_true, ite_true, formatStringW]
        rw [← strInternalDoc_proven value f hi]
        cases hs : formatStringInternal value f with
        | error e => rfl
        | ok out =>
          by_cases hf : fastPath f value = true
          · simp [hf, Except.map]
          · have hf' : fastPath f value = false := by simpa using hf
            simp [hf', Except.map, finishFmt_eq value f out (slow_kind value f out hs hf')]
      · have ht' : (f.type == 115) = false := by simpa using ht
        simp [ht, ht', unknownTypeMessage_eq]

/-- Wrong functions the statement rejects, each checked on 3.15.2 (`ctor_fmt` difftest): the
result always an exact `str` (`S('ab').__format__('s')` is an `S` instance, `self` itself); a new
object for an exact `str` (`'ab'.__format__('') is 'ab'`, and so is `'ab'.__format__('2')`); `self`
for a subclass with the empty spec (`S('ab').__format__('')` is an exact `str`); a non-empty result
for precision 0 (`'ab'.__format__('.0')` is the empty singleton); a new object for a one-character
Latin-1 result (`'ab'.__format__('.1') is 'a'`, `''.__format__('1') is ' '`,
`''.__format__('\xe9>1') is '\xe9'`); the singleton for any one-character result
(`'\u20ac\u20ac'.__format__('.1')` is a new object, and so is `''.__format__('\u0100>1')`). -/
theorem formatImpl_wrong :
    writeFirst (lit "ab") (some ⟨"S", "S"⟩) .arg = ⟨lit "ab", some ⟨"S", "S"⟩, .arg⟩ ∧
    fmtResult [] = emptyObj ∧ writeFirst [] (some ⟨"S", "S"⟩) .arg = emptyObj ∧
    fmtResult [97] = ⟨[97], none, .latin1⟩ ∧ fmtResult [0xe9] = ⟨[0xe9], none, .latin1⟩ ∧
    fmtResult [0x20ac] = ⟨[0x20ac], none, .new⟩ ∧ fmtResult [0x100] = ⟨[0x100], none, .new⟩ ∧
    finishFmt (lit "ab") { align := 60, precision := 1, type := 115 } [97] = ⟨[97], none, .latin1⟩ ∧
    finishFmt [] { align := 60, width := 1, type := 115 } [32] = ⟨[32], none, .latin1⟩ ∧
    finishFmt [0x20ac, 0x20ac] { align := 60, precision := 1, type := 115 } [0x20ac] =
      ⟨[0x20ac], none, .new⟩ ∧
    finishFmt [] { fillChar := 0x100, align := 62, width := 1, type := 115 } [0x100] =
      ⟨[0x100], none, .new⟩ := by decide

/-! ## `unicode_mod` -/

/-- What `unicode_mod` returns: `NotImplemented` (so the interpreter tries the other operand and
then raises `TypeError: unsupported operand type(s) for %`), or the formatted `str`. -/
inductive ModOut where
  | notImplemented
  | str (s : Str)
  deriving Repr, DecidableEq

/-- `unicode_mod(v, w)`, unicodeobject.c:13777-13783, the `nb_remainder` slot of `str`, which the
interpreter calls with `str` on either side: `Py_RETURN_NOTIMPLEMENTED` when the left operand is not
a `str` (`PyUnicode_Check`, so a subclass instance counts, :13780-13781; `5 % 'a'` reaches it
through the right operand), else `PyUnicode_Format(v, w)` (:13782, unicode_format.c:1031-1114,
`pyUnicodeFormat`) on the characters of `v`: its `NULL` checks and `ensure_unicode` (:1035-1041)
pass for a `str`. The right operand is any object, encoded as `FArgs` with its invariant
`noLoneDict`. The identity of the formatted result is `PyUnicode_Format`'s (not modelled there);
`unicode_mod` hands it on unchanged. -/
def unicodeMod (v : FObj) (w : FArgs) (hw : w.noLoneDict = true) : Py ModOut :=
  match v.asUnicode with
  | none => .ok .notImplemented
  | some s => (pyUnicodeFormat s w hw).map .str

/-- `unicode_mod`, for every left operand (any object) and right operand: `NotImplemented` when the
left operand is not a `str` (the one place `str` declines `%`), and for a `str` or an instance of a
`str` subclass, `v % w` formatted from `v`'s characters exactly as the printf-style documentation
says (`docPercentFormat`, through `percentFormatSpec_proven`), exceptions included. -/
def ModExact : Prop :=
  ∀ (v : FObj) (w : FArgs) (hw : w.noLoneDict = true),
    unicodeMod v w hw =
      match v.asUnicode with
      | none => .ok .notImplemented
      | some s => (docPercentFormat s w).map .str

theorem modExact_proven : ModExact := by
  intro v w hw
  unfold unicodeMod
  cases v.asUnicode with
  | none => rfl
  | some s => simp only []; rw [percentFormatSpec_proven s w hw]

/-- Wrong functions the statement rejects, each checked on 3.15.2 (`ctor_mod` difftest): an exact
type check (`S('%d') % 5` is `'5'` for a `str` subclass `S`, through `str.__mod__`); formatting a
non-`str` left operand, or raising instead of declining (`'a'.__rmod__(5)` is `NotImplemented`, so
`5 % 'a'` raises `unsupported operand type(s) for %: 'int' and 'str'` from the interpreter);
`NotImplemented` for a `str` (`'%s'.__mod__('a')` is `'a'`). -/
theorem mod_wrong :
    unicodeMod (.int 5) (.single (.str [97])) rfl = .ok .notImplemented ∧
    unicodeMod (.obj { name := "list" }) (.single (.str [97])) rfl = .ok .notImplemented ∧
    unicodeMod (.obj { name := "S", base := .str [37, 37] }) (.tuple []) rfl = .ok (.str [37]) ∧
    unicodeMod (.str [37, 115]) (.single (.str [97])) rfl = .ok (.str [97]) := by
  refine ⟨rfl, rfl, ?_, ?_⟩ <;> decide

end PyLean.UnicodeObj.CtorMisc

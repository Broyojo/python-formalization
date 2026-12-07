import PyLean.TextLibs.EmailQuote
import PyLean.TextLibs.EmailRefute

/-!
The token getters of `Lib/email/_header_value_parser.py` (CPython 3.15.2) against their
grammar: `_validate_xtext`, the four run getters (`get_atext`, `get_ttext`, `get_attrtext`,
`get_extended_attrtext`), `get_dot_atom_text`, `get_cfws`, and the three getters built as
`[CFWS] run [CFWS]` (`get_token`, `get_attribute`, `get_extended_attribute`), and `get_atom`
(the same with an encoded word allowed in place of the atext).

Each statement covers every input: a value either starts with the construct (and the getter
returns its token and exactly the characters after it) or it does not (and the getter raises
`HeaderParseError` with the source's message). The module comment at :1000-1005 is the
contract: "Each get_XXX function accepts a string and returns ... a token representing the
construct plus the unparsed remainder of the input string."

`get_local_part` breaks that contract: it re-parses `str()` of what it parsed, and `str()` of an
encoded word is its decoded text, so the remainder it returns can come out of the decoded text
(`LocalPartRest`, `AddrSpecRest`, refuted).
-/

namespace PyLean.TextLibs.Email

open PyLean.UnicodeObj

/-! ## `_validate_xtext`, :1026-1034 -/

/-- `_non_printable_finder`'s class `[\x00-\x20\x7F]`, :1018. -/
def isNonPrintable (c : Nat) : Bool := c ≤ 32 || c == 127
/-- A lone surrogate: the only code points `str.encode('utf-8')` refuses
(`utils._has_surrogates`, Lib/email/utils.py:47-56). -/
def isSurrogate (c : Nat) : Bool := 0xD800 ≤ c && c ≤ 0xDFFF
/-- `UndecodableBytesDefect("Non-ASCII characters found in header token")`, :1032-1034. -/
def undecodableDefect : Defect := ⟨"UndecodableBytesDefect", S "Non-ASCII characters found in header token"⟩

/-- The defects `_validate_xtext` adds for the text `s` ("If input token contains ASCII
non-printables, register a defect", :1027): a `NonPrintableDefect` exactly when `s` holds a
character of `[\x00-\x20\x7F]`, listing those characters in order (Lib/email/errors.py:97-106),
and after it an `UndecodableBytesDefect` exactly when `s` holds a lone surrogate (the
surrogate-escaped bytes of a message parsed from binary); nothing else, no defect twice. -/
def XtextDefects (s : Str) (ds : List Defect) : Prop :=
  ((∃ d ∈ ds, d.cls = "NonPrintableDefect") ↔ ∃ c ∈ s, isNonPrintable c = true) ∧
  ((∃ d ∈ ds, d.cls = "UndecodableBytesDefect") ↔ ∃ c ∈ s, isSurrogate c = true) ∧
  (∀ d ∈ ds, d = nonPrintableDefect (s.filter isNonPrintable) ∨ d = undecodableDefect) ∧
  ds.Pairwise (fun a b => a.cls ≠ b.cls ∧ b.cls ≠ "NonPrintableDefect")

/-- `_validate_xtext(t)` on a terminal `t` keeps its class, text and token type and its
defects, and appends exactly the defects `XtextDefects` describes. -/
def XtextSpec : Prop :=
  ∀ (c : TC) (s : Str) (ty : String) (ds0 : List Defect),
    ∃ ds, validateXtext (.term c s ty ds0) = .term c s ty (ds0 ++ ds) ∧ XtextDefects s ds

theorem filter_isEmpty (p : Nat → Bool) : ∀ s : Str, (s.filter p).isEmpty = !(s.any p)
  | [] => rfl
  | c :: s => by
    rw [List.filter_cons, List.any_cons]
    cases hc : p c <;> simp [filter_isEmpty p s]

theorem npd_cls (x : Str) : (nonPrintableDefect x).cls = "NonPrintableDefect" := rfl

theorem xtextSpec_proven : XtextSpec := by
  intro c s ty ds0
  have e2 : hasSurrogates s = s.any isSurrogate := rfl
  have e3 : nonPrintables s = s.filter isNonPrintable := rfl
  have a1 := @List.any_eq_true _ isNonPrintable s
  have a2 := @List.any_eq_true _ isSurrogate s
  simp only [validateXtext, e2, e3, filter_isEmpty]
  cases h1 : s.any isNonPrintable <;> cases h2 : s.any isSurrogate <;>
    simp only [h1, h2, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at a1 a2 ⊢
  · refine ⟨[], by simp, ?_⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← a1]; simp
    · rw [← a2]; simp
    · simp
    · simp
  · refine ⟨[undecodableDefect], by simp [undecodableDefect], ?_⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← a1]; simp [undecodableDefect]
    · rw [← a2]; simp [undecodableDefect]
    · simp [undecodableDefect]
    · simp
  · refine ⟨[nonPrintableDefect (s.filter isNonPrintable)], by simp, ?_⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← a1]; simp [npd_cls]
    · rw [← a2]; simp [npd_cls]
    · simp
    · simp
  · refine ⟨[nonPrintableDefect (s.filter isNonPrintable), undecodableDefect], by simp [undecodableDefect], ?_⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← a1]; simp [npd_cls]
    · rw [← a2]; simp [npd_cls, undecodableDefect]
    · simp [undecodableDefect]
    · simp [npd_cls, undecodableDefect]

/-! ## The run getters -/

/-- A run getter for the class `ends` (the regex `[^ends]+` matched at the start), token type
`ty` and message `err`: for every text `m` of one or more characters outside `ends` and every
rest `r` that is empty or starts with a character of `ends` (the run is maximal), the getter
returns the `ValueTerminal` `m` of type `ty` with the `_validate_xtext` defects, and `r`; for a
value that is empty or starts with a character of `ends` it raises
`HeaderParseError(err value)`. Every value is one of the two. -/
def RunSpec (g : Str → EPy (Tok × Str)) (ends : Nat → Bool) (ty : String) (err : Str → Str) :
    Prop :=
  (∀ m r : Str, m ≠ [] → (∀ c ∈ m, ends c = false) → (r = [] ∨ headIs ends r = true) →
    ∃ ds, g (m ++ r) = .ok (.term .val m ty ds, r) ∧ XtextDefects m ds) ∧
  (∀ v : Str, (v = [] ∨ headIs ends v = true) → g v = .error (.hpe (err v)))

/-- The shape the four run getters share (not a statement; the bridge to `RunSpec`). -/
def RunShape (g : Str → EPy (Tok × Str)) (ends : Nat → Bool) (ty : String) (err : Str → Str) :
    Prop :=
  ∀ v, g v = (if (v.takeWhile (fun c => !ends c)).isEmpty then .error (.hpe (err v))
    else .ok (validateXtext (VT (v.takeWhile (fun c => !ends c)) ty),
      v.drop (v.takeWhile (fun c => !ends c)).length))

theorem run_take {ends : Nat → Bool} {m r : Str} (hm : ∀ c ∈ m, ends c = false)
    (hr : r = [] ∨ headIs ends r = true) : (m ++ r).takeWhile (fun c => !ends c) = m := by
  rw [takeWhile_append_all r (fun c hc => by simp [hm c hc])]
  rcases hr with rfl | hr
  · simp
  · cases r with
    | nil => simp
    | cons c r' =>
      simp only [headIs] at hr
      simp [List.takeWhile_cons, hr]

theorem run_take_nil {ends : Nat → Bool} {v : Str} (hv : v = [] ∨ headIs ends v = true) :
    v.takeWhile (fun c => !ends c) = [] := by
  rcases hv with rfl | hv
  · rfl
  · cases v with
    | nil => rfl
    | cons c v' =>
      simp only [headIs] at hv
      simp [List.takeWhile_cons, hv]

theorem validateXtext_VT_spec (m : Str) (ty : String) :
    ∃ ds, validateXtext (VT m ty) = .term .val m ty ds ∧ XtextDefects m ds := by
  obtain ⟨ds, h1, h2⟩ := xtextSpec_proven .val m ty []
  exact ⟨ds, by simpa [VT] using h1, h2⟩

theorem runSpec_of_shape {g : Str → EPy (Tok × Str)} {ends : Nat → Bool} {ty : String}
    {err : Str → Str} (h : RunShape g ends ty err) : RunSpec g ends ty err := by
  refine ⟨?_, ?_⟩
  · intro m r hne hm hr
    obtain ⟨ds, hv, hd⟩ := validateXtext_VT_spec m ty
    refine ⟨ds, ?_, hd⟩
    rw [h, run_take hm hr]
    have : m.isEmpty = false := by cases m <;> simp_all
    simp [this, hv]
  · intro v hv
    rw [h, run_take_nil hv]
    rfl

/-- `get_atext`, :1228-1242: runs of characters outside `ATOM_ENDS` (:87). -/
def AtextSpec : Prop :=
  RunSpec getAtext isAtomEnd "atext" (fun v => S "expected atext but found '" ++ v ++ S "'")
/-- `get_ttext`, :2318-2335: runs of characters outside `TOKEN_ENDS` (:92). -/
def TtextSpec : Prop :=
  RunSpec getTtext isTokenEnd "ttext" (fun v => S "expected ttext but found '" ++ v ++ S "'")
/-- `get_attrtext`, :2360-2377: runs of characters outside `ATTRIBUTE_ENDS` (:94); the message
uses `{!r}`. -/
def AttrtextSpec : Prop :=
  RunSpec getAttrtext isAttributeEnd "attrtext" (fun v => S "expected attrtext but found " ++ unicodeRepr v)
/-- `get_extended_attrtext`, :2402-2418: runs of characters outside `EXTENDED_ATTRIBUTE_ENDS`
(:95, `ATTRIBUTE_ENDS` without `%`). -/
def ExtAttrtextSpec : Prop :=
  RunSpec getExtendedAttrtext isExtAttributeEnd "extended-attrtext"
    (fun v => S "expected extended attrtext but found " ++ unicodeRepr v)

theorem atextSpec_proven : AtextSpec := runSpec_of_shape (fun _ => rfl)
theorem ttextSpec_proven : TtextSpec := runSpec_of_shape (fun _ => rfl)
theorem attrtextSpec_proven : AttrtextSpec := runSpec_of_shape (fun _ => rfl)
theorem extAttrtextSpec_proven : ExtAttrtextSpec := runSpec_of_shape (fun _ => rfl)

/-! ## `get_dot_atom_text`, :1369-1386 -/

/-- One `1*atext` run: not empty, no character of `ATOM_ENDS`. -/
def AtextRun (w : Str) : Prop := w ≠ [] ∧ ∀ c ∈ w, isAtomEnd c = false

/-- `w "." x1 "." ... "." xk`. -/
def joinDots (w : Str) : List Str → Str
  | [] => w
  | x :: xs => w ++ 46 :: joinDots x xs

/-- The elements of the `DotAtomText` for the runs `w, x1, ..., xk`: an `atext` terminal for
each run (with its `_validate_xtext` defects) and `DOT` between each two. -/
def DatKids (w : Str) : List Str → List Tok → Prop
  | [], ks => ∃ ds, ks = [.term .val w "atext" ds] ∧ XtextDefects w ds
  | x :: xs, ks => ∃ ds ks', ks = .term .val w "atext" ds :: DOT :: ks' ∧ XtextDefects w ds ∧
      DatKids x xs ks'

/-- `dot-text = 1*atext *("." 1*atext)` (docstring :1370). For all runs `w, x1, ..., xk` and
every rest `r`:
* when `r` is empty or starts with a character of `ATOM_ENDS` other than `.` (the dot-text is
  maximal), `get_dot_atom_text` returns the `DotAtomText` of the runs (`DatKids`) and `r`;
* when the runs are followed by `.` and then by nothing or a character of `ATOM_ENDS`, it
  raises `HeaderParseError("expected atom at end of dot-atom-text but found '.<r>'")`;
* a value that is empty or starts with a character of `ATOM_ENDS` raises
  `HeaderParseError("expected atom at a start of dot-atom-text but found '<value>'")`.
Every value is one of the three. Fuel above the number of runs suffices. -/
def DotAtomTextSpec : Prop :=
  (∀ (n : Nat) (w : Str) (xs : List Str) (r : Str), AtextRun w → (∀ x ∈ xs, AtextRun x) →
    (r = [] ∨ (headIs isAtomEnd r = true ∧ headIs (· == 46) r = false)) → xs.length + 1 < n →
    ∃ ks, getDotAtomText n (joinDots w xs ++ r) = .ok (.node .dotAtomText "dot-atom-text" ks [] [], r) ∧
      DatKids w xs ks) ∧
  (∀ (n : Nat) (w : Str) (xs : List Str) (r : Str), AtextRun w → (∀ x ∈ xs, AtextRun x) →
    (r = [] ∨ headIs isAtomEnd r = true) → xs.length + 1 < n →
    getDotAtomText n (joinDots w xs ++ 46 :: r) =
      .error (.hpe (S "expected atom at end of dot-atom-text but found '" ++ 46 :: r ++ S "'"))) ∧
  (∀ (n : Nat) (v : Str), (v = [] ∨ headIs isAtomEnd v = true) →
    getDotAtomText n v =
      .error (.hpe (S "expected atom at a start of dot-atom-text but found '" ++ v ++ S "'")))

theorem getAtext_run {w r : Str} (hw : AtextRun w) (hr : r = [] ∨ headIs isAtomEnd r = true) :
    getAtext (w ++ r) = .ok (validateXtext (VT w "atext"), r) := by
  have h : RunShape getAtext isAtomEnd "atext" (fun v => S "expected atext but found '" ++ v ++ S "'") :=
    fun _ => rfl
  rw [h, run_take hw.2 hr]
  have : w.isEmpty = false := by cases w <;> simp_all [AtextRun]
  simp [this]

theorem headIs_run {w r : Str} (hw : AtextRun w) :
    headIs (fun c => !isAtomEnd c) (w ++ r) = true := by
  obtain ⟨hne, hall⟩ := hw
  cases w with
  | nil => exact absurd rfl hne
  | cons c w' => simp [headIs, hall c (by simp)]

theorem headIs_not_run {r : Str} (hr : r = [] ∨ headIs isAtomEnd r = true) :
    headIs (fun c => !isAtomEnd c) r = false := by
  rcases hr with rfl | hr
  · rfl
  · cases r with
    | nil => rfl
    | cons c r' => simp only [headIs] at hr ⊢; simp [hr]

theorem datLoop_end (n : Nat) {r : Str} (hr : r = [] ∨ headIs isAtomEnd r = true) (d : Tok) :
    dotAtomTextLoop (n + 1) r d = .ok (d, r) := by
  simp only [dotAtomTextLoop, headIs_not_run hr]
  rfl

theorem dot_end (t : Str) : headIs isAtomEnd (46 :: t) = true := by
  simp only [headIs]; decide

/-- The tail of the loop body, :1380-1382, once `get_atext` returned. -/
def datNext (n : Nat) (tok : Tok) (value : Str) (d : Tok) : EPy (Tok × Str) :=
  match value with
  | 46 :: v => dotAtomTextLoop n v ((d.push tok).push DOT)
  | _ => dotAtomTextLoop n value (d.push tok)

theorem datLoop_step (n : Nat) {w r : Str} (hw : AtextRun w) (hr : r = [] ∨ headIs isAtomEnd r = true)
    (d : Tok) :
    dotAtomTextLoop (n + 1) (w ++ r) d = datNext n (validateXtext (VT w "atext")) r d := by
  simp only [dotAtomTextLoop, headIs_run hw, getAtext_run hw hr]
  rfl

theorem datLoop_dot_step (n : Nat) {w : Str} (hw : AtextRun w) (v : Str) (d : Tok) :
    dotAtomTextLoop (n + 1) (w ++ 46 :: v) d =
      dotAtomTextLoop n v ((d.push (validateXtext (VT w "atext"))).push DOT) := by
  rw [datLoop_step n hw (.inr (dot_end v))]
  rfl

theorem datLoop_last_step (n : Nat) {w r : Str} (hw : AtextRun w)
    (hr : r = [] ∨ (headIs isAtomEnd r = true ∧ headIs (· == 46) r = false)) (d : Tok) :
    dotAtomTextLoop (n + 1) (w ++ r) d = dotAtomTextLoop n r (d.push (validateXtext (VT w "atext"))) := by
  have hr' : r = [] ∨ headIs isAtomEnd r = true := hr.imp id And.left
  rw [datLoop_step n hw hr']
  rcases hr with rfl | ⟨_, h2⟩
  · rfl
  · cases r with
    | nil => rfl
    | cons e r' =>
      have he : e ≠ 46 := by simpa [headIs] using h2
      simp only [datNext]
      split
      · next v heq => simp at heq; exact absurd heq.1 he
      · rfl

theorem joinDots_head (w : Str) (xs : List Str) (r : Str) (hw : AtextRun w) :
    ∃ c t, joinDots w xs ++ r = c :: t ∧ isAtomEnd c = false := by
  obtain ⟨hne, hall⟩ := hw
  cases xs with
  | nil =>
    cases w with
    | nil => exact absurd rfl hne
    | cons c w' => exact ⟨c, w' ++ r, rfl, hall c (by simp)⟩
  | cons x xs =>
    cases w with
    | nil => exact absurd rfl hne
    | cons c w' => exact ⟨c, w' ++ 46 :: (joinDots x xs ++ r), by simp [joinDots], hall c (by simp)⟩

theorem datLoop_ok (r : Str) (hr : r = [] ∨ (headIs isAtomEnd r = true ∧ headIs (· == 46) r = false)) :
    ∀ (xs : List Str) (w : Str) (n : Nat) (c : LC) (t : String) (K : List Tok) (ds : List Defect)
      (a : List (String × AV)), AtextRun w → (∀ x ∈ xs, AtextRun x) → xs.length + 1 < n →
      ∃ ks, dotAtomTextLoop n (joinDots w xs ++ r) (.node c t K ds a) =
        .ok (.node c t (K ++ ks) ds a, r) ∧ DatKids w xs ks
  | [], w, n, c, t, K, ds, a, hw, _, hn => by
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    obtain ⟨n'', rfl⟩ : ∃ n'', n' = n'' + 1 := ⟨n' - 1, by simp at hn; omega⟩
    have hr' : r = [] ∨ headIs isAtomEnd r = true := hr.imp id And.left
    obtain ⟨dsw, hv, hd⟩ := validateXtext_VT_spec w "atext"
    refine ⟨[.term .val w "atext" dsw], ?_, ⟨dsw, rfl, hd⟩⟩
    simp only [joinDots]
    rw [datLoop_last_step (n'' + 1) hw hr, datLoop_end n'' hr', hv]
    rfl
  | x :: xs, w, n, c, t, K, ds, a, hw, hxs, hn => by
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    obtain ⟨dsw, hv, hd⟩ := validateXtext_VT_spec w "atext"
    have hx := hxs x (by simp)
    obtain ⟨ks', h1, h2⟩ := datLoop_ok r hr xs x n' c t
      (K ++ [.term .val w "atext" dsw, DOT]) ds a hx (fun y hy => hxs y (by simp [hy]))
      (by simp at hn; omega)
    refine ⟨.term .val w "atext" dsw :: DOT :: ks', ?_, ⟨dsw, ks', rfl, hd, h2⟩⟩
    simp only [joinDots, List.append_assoc, List.cons_append]
    rw [datLoop_dot_step n' hw, hv]
    simp only [Tok.push]
    rw [show K ++ [Tok.term .val w "atext" dsw] ++ [DOT] = K ++ [.term .val w "atext" dsw, DOT] by simp]
    rw [h1]
    simp

theorem datLoop_dot (r : Str) (hr : r = [] ∨ headIs isAtomEnd r = true) :
    ∀ (xs : List Str) (w : Str) (n : Nat) (c : LC) (t : String) (K : List Tok) (ds : List Defect)
      (a : List (String × AV)), AtextRun w → (∀ x ∈ xs, AtextRun x) → xs.length + 1 < n →
      ∃ ks, dotAtomTextLoop n (joinDots w xs ++ 46 :: r) (.node c t K ds a) =
        .ok (.node c t (K ++ ks ++ [DOT]) ds a, r)
  | [], w, n, c, t, K, ds, a, hw, _, hn => by
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    obtain ⟨n'', rfl⟩ : ∃ n'', n' = n'' + 1 := ⟨n' - 1, by simp at hn; omega⟩
    refine ⟨[validateXtext (VT w "atext")], ?_⟩
    simp only [joinDots]
    rw [datLoop_dot_step (n'' + 1) hw, datLoop_end n'' hr]
    simp [Tok.push]
  | x :: xs, w, n, c, t, K, ds, a, hw, hxs, hn => by
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hx := hxs x (by simp)
    obtain ⟨ks', h1⟩ := datLoop_dot r hr xs x n' c t
      (K ++ [validateXtext (VT w "atext"), DOT]) ds a hx (fun y hy => hxs y (by simp [hy]))
      (by simp at hn; omega)
    refine ⟨validateXtext (VT w "atext") :: DOT :: ks', ?_⟩
    simp only [joinDots, List.append_assoc, List.cons_append]
    rw [datLoop_dot_step n' hw]
    simp only [Tok.push]
    rw [show K ++ [validateXtext (VT w "atext")] ++ [DOT] = K ++ [validateXtext (VT w "atext"), DOT] by simp]
    rw [h1]
    simp

theorem datKids_last : ∀ (xs : List Str) (w : Str) (ks : List Tok), DatKids w xs ks →
    ∃ w' ds', ks.getLast? = some (.term .val w' "atext" ds')
  | [], w, ks, ⟨ds, h, _⟩ => ⟨w, ds, by simp [h]⟩
  | x :: xs, w, ks, ⟨ds, ks', h, _, h2⟩ => by
    obtain ⟨w', ds', h3⟩ := datKids_last xs x ks' h2
    refine ⟨w', ds', ?_⟩
    rw [h]
    have hne : ks' ≠ [] := by intro h0; rw [h0] at h3; simp at h3
    rw [List.getLast?_cons, List.getLast?_cons]
    simp [h3]

theorem dotAtomTextSpec_proven : DotAtomTextSpec := by
  refine ⟨?_, ?_, ?_⟩
  · intro n w xs r hw hxs hr hn
    obtain ⟨c, t, hct, hc⟩ := joinDots_head w xs r hw
    obtain ⟨ks, h1, h2⟩ := datLoop_ok r hr xs w n .dotAtomText "dot-atom-text" [] [] [] hw hxs hn
    obtain ⟨w', ds', h3⟩ := datKids_last xs w ks h2
    refine ⟨ks, ?_, h2⟩
    have hcond : ((joinDots w xs ++ r).isEmpty || headIs isAtomEnd (joinDots w xs ++ r)) = false := by
      rw [hct]; simp [headIs, hc]
    unfold getDotAtomText
    simp only [hcond, Bool.false_eq_true, ↓reduceIte, mkL, LC.defTy]
    simp only [List.nil_append] at h1
    rw [h1]
    simp [bind, Except.bind, Tok.kids, Tok.ty, h3]
    rfl
  · intro n w xs r hw hxs hr hn
    obtain ⟨c, t, hct, hc⟩ := joinDots_head w xs (46 :: r) hw
    obtain ⟨ks, h1⟩ := datLoop_dot r hr xs w n .dotAtomText "dot-atom-text" [] [] [] hw hxs hn
    have hcond : ((joinDots w xs ++ 46 :: r).isEmpty || headIs isAtomEnd (joinDots w xs ++ 46 :: r)) = false := by
      rw [hct]; simp [headIs, hc]
    unfold getDotAtomText
    simp only [hcond, Bool.false_eq_true, ↓reduceIte, mkL, LC.defTy]
    simp only [List.nil_append] at h1
    rw [h1]
    simp [bind, Except.bind, Tok.kids, Tok.ty, DOT, VT]
    rfl
  · intro n v hv
    have hcond : (v.isEmpty || headIs isAtomEnd v) = true := by
      rcases hv with rfl | h
      · rfl
      · simp [h]
    unfold getDotAtomText
    simp only [hcond, ↓reduceIte]
    rfl

/-! ## `get_cfws`, :1311-1322 -/

/-- A piece of CFWS text: a run of whitespace, or a comment `'(' + make_parenthesis_pairs(s) + ')'`
holding any text `s` (spaces, quoted pairs and lone surrogates included; nested comments are
`get_comment`'s business, see `CommentSpec`). -/
inductive Seg where
  | ws (w : Str)
  | cm (s : Str)

def Seg.text : Seg → Str
  | .ws w => w
  | .cm s => [40] ++ makeParenPairs s ++ [41]

def segsText : List Seg → Str
  | [] => []
  | g :: gs => g.text ++ segsText gs

/-- A whitespace piece: a space or tab (`CFWS_LEADER`) and then any `str.isspace` characters
(what `get_fws` takes, `lstrip()`). -/
def WsSeg (w : Str) : Prop := (∃ c t, w = c :: t ∧ isWsp c = true) ∧ ∀ x ∈ w, isSpace x = true

/-- No two whitespace pieces in a row (they would be one run). -/
def SegsOk : List Seg → Prop
  | [] => True
  | .ws w :: gs => WsSeg w ∧ (∀ w', gs.head? ≠ some (.ws w')) ∧ SegsOk gs
  | .cm _ :: gs => SegsOk gs

def lastWs : List Seg → Bool
  | [] => false
  | [.ws _] => true
  | [.cm _] => false
  | _ :: g :: gs => lastWs (g :: gs)

/-- What may follow CFWS: nothing, or a character that is no `CFWS_LEADER`, and after a
whitespace piece no `str.isspace` character either (the run would take it). -/
def Follows (gs : List Seg) (r : Str) : Prop :=
  r = [] ∨ (headIs isCfwsLeader r = false ∧ (lastWs gs = true → headIs isSpace r = false))

/-- The element `get_cfws` makes of a piece: `WhiteSpaceTerminal(w, 'fws')`, or a comment whose
`str()` is the piece and whose `content` is `s`. -/
def SegTok : Seg → Tok → Prop
  | .ws w, k => k = WT w "fws"
  | .cm s, k => k.ty = "comment" ∧ k.str = [40] ++ makeParenPairs s ++ [41] ∧ commentContent k = s

/-- `SegTok` piece by piece. -/
def SegToks : List Seg → List Tok → Prop
  | [], [] => True
  | g :: gs, k :: ks => SegTok g k ∧ SegToks gs ks
  | _, _ => False

/-- `CFWS = (1*([FWS] comment) [FWS]) / FWS` (docstring :1312-1314). For every non-empty list of
pieces (no two whitespace runs in a row) and every rest `r` that may follow them,
`get_cfws(text + r)` returns `r` and a `CFWSList` with one element per piece (`SegTok`), whose
`str()` is the text (nothing is lost); a value that does not start with a space, tab or `(`
gives an empty `CFWSList` and the whole value. Fuel above the length of the text suffices. -/
def CfwsSpec : Prop :=
  (∀ (n : Nat) (gs : List Seg) (r : Str), gs ≠ [] → SegsOk gs → Follows gs r →
    (segsText gs).length < n →
    ∃ ks, getCfws n (segsText gs ++ r) = .ok (.node .cfws "cfws" ks [] [], r) ∧
      SegToks gs ks ∧ (Tok.node .cfws "cfws" ks [] []).str = segsText gs) ∧
  (∀ (n : Nat) (v : Str), headIs isCfwsLeader v = false → 0 < n →
    getCfws n v = .ok (.node .cfws "cfws" [] [] [], v))

theorem space_ws {w rest : Str} (hw : ∀ x ∈ w, isSpace x = true) (hr : headIs isSpace rest = false) :
    getFws (w ++ rest) = (WT w "fws", rest) := by
  have h1 : (w ++ rest).takeWhile isSpace = w := by
    rw [takeWhile_append_all rest hw]
    cases rest with
    | nil => simp
    | cons c r' => simp only [headIs] at hr; simp [hr]
  have h2 : (w ++ rest).dropWhile isSpace = rest := by
    rw [dropWhile_append_all rest hw]
    cases rest with
    | nil => rfl
    | cons c r' => simp only [headIs] at hr; simp [hr]
  apply Prod.ext
  · rw [getFws_fst, h1]
  · rw [getFws_snd, h2]

theorem segs_head {gs : List Seg} (hne : gs ≠ []) (hok : SegsOk gs) (x : Str) :
    ∃ c t, segsText gs ++ x = c :: t ∧ isCfwsLeader c = true := by
  cases gs with
  | nil => exact absurd rfl hne
  | cons g gs =>
    cases g with
    | ws w =>
      obtain ⟨⟨c, t, rfl, hc⟩, _⟩ := hok.1
      exact ⟨c, t ++ segsText gs ++ x, by simp [segsText, Seg.text], by simp [isCfwsLeader, hc]⟩
    | cm s => exact ⟨40, makeParenPairs s ++ 41 :: (segsText gs ++ x), by simp [segsText, Seg.text], by decide⟩

theorem cfwsLoop_end {n : Nat} {r : Str} (hr : r = [] ∨ headIs isCfwsLeader r = false) (t : Tok) :
    cfwsLoop (n + 1) r t = .ok (t, r) := by
  rcases hr with rfl | hr
  · rfl
  · cases r with
    | nil => rfl
    | cons c r' =>
      simp only [headIs] at hr
      simp [cfwsLoop, hr]
      rfl

theorem strs_forall₂ : ∀ {gs : List Seg} {ks : List Tok}, SegToks gs ks →
    strs ks = segsText gs
  | [], [], _ => rfl
  | g :: gs, k :: ks, ⟨h, hs⟩ => by
    simp only [strs, segsText]
    rw [strs_forall₂ hs]
    cases g with
    | ws w => simp only [SegTok] at h; subst h; rfl
    | cm s => simp only [SegTok] at h; rw [h.2.1]; rfl

theorem cfwsLoop_segs (r : Str) :
    ∀ (gs : List Seg) (n : Nat) (t : String) (K : List Tok) (ds : List Defect)
      (a : List (String × AV)), SegsOk gs → Follows gs r → (segsText gs).length < n →
      ∃ ks, cfwsLoop n (segsText gs ++ r) (.node .cfws t K ds a) =
        .ok (.node .cfws t (K ++ ks) ds a, r) ∧ SegToks gs ks
  | [], n, t, K, ds, a, _, hf, hn => by
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by simp [segsText] at hn; omega⟩
    refine ⟨[], ?_, trivial⟩
    simp only [segsText, List.nil_append, List.append_nil]
    exact cfwsLoop_end (hf.imp id And.left) _
  | g :: gs, n, t, K, ds, a, hok, hf, hn => by
    have hok' : SegsOk gs := by
      cases g with
      | ws w => exact hok.2.2
      | cm s => exact hok
    have hf' : Follows gs r := by
      rcases hf with h | ⟨h1, h2⟩
      · exact .inl h
      · refine .inr ⟨h1, fun hl => h2 ?_⟩
        cases gs with
        | nil => simp [lastWs] at hl
        | cons g' gs' => simpa [lastWs] using hl
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    cases g with
    | ws w =>
      have hw : WsSeg w := hok.1
      obtain ⟨⟨c, w', rfl, hc⟩, hall⟩ := hw
      -- what follows the run is no space
      have hrest : headIs isSpace (segsText gs ++ r) = false := by
        cases gs with
        | nil =>
          rcases hf with h | ⟨_, h2⟩
          · subst h; rfl
          · exact h2 (by simp [lastWs])
        | cons g' gs' =>
          cases g' with
          | ws w2 => exact absurd rfl (hok.2.1 w2)
          | cm s => rfl
      have hfws := space_ws hall hrest
      obtain ⟨ks, h1, h2⟩ := cfwsLoop_segs r gs n' t (K ++ [WT (c :: w') "fws"]) ds a hok' hf'
        (by simp [segsText, Seg.text] at hn ⊢; omega)
      refine ⟨WT (c :: w') "fws" :: ks, ?_, ⟨rfl, h2⟩⟩
      have hv : segsText (.ws (c :: w') :: gs) ++ r = (c :: w') ++ (segsText gs ++ r) := by
        simp [segsText, Seg.text]
      rw [hv]
      have hlead : isCfwsLeader c = true := by simp [isCfwsLeader, hc]
      simp only [List.cons_append] at hfws ⊢
      rw [cfwsLoop]
      simp only [hlead, hc, ↓reduceIte, hfws]
      simp only [Tok.push]
      rw [h1]
      simp
    | cm s =>
      obtain ⟨m, rfl⟩ : ∃ m, n' = m + 1 := ⟨n' - 1, by simp [segsText, Seg.text] at hn; omega⟩
      have hlen : s.length < m := by
        have := escWith_length_ge Eparen s
        rw [← makeParenPairs_eq] at this
        simp [segsText, Seg.text] at hn
        omega
      obtain ⟨ks', hl, hstr', hnc⟩ := commentLoop_esc (segsText gs ++ r) m s "comment" [] [] [] hlen
      have hcm : getComment (m + 1) (40 :: (makeParenPairs s ++ 41 :: (segsText gs ++ r))) =
          .ok (.node .comment "comment" ks' [] [], segsText gs ++ r) := by
        rw [makeParenPairs_eq, getComment]
        simp only [headIs, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.drop_succ_cons,
          List.drop_zero]
        simp only [mkL, LC.defTy, List.nil_append] at hl ⊢
        rw [hl]; simp; rfl
      let cm : Tok := .node .comment "comment" ks' [] []
      have hstr : cm.str = [40] ++ makeParenPairs s ++ [41] := by
        simp only [cm, Tok.str]
        rw [commentStrs_noComment ks' (by simpa using hnc), hstr']
      have hcont : commentContent cm = s := by simp [cm, commentContent, Tok.kids, hstr']
      obtain ⟨ks, h1, h2⟩ := cfwsLoop_segs r gs (m + 1) t (K ++ [cm]) ds a hok' hf'
        (by simp [segsText, Seg.text] at hn ⊢; omega)
      refine ⟨cm :: ks, ?_, ⟨⟨rfl, hstr, hcont⟩, h2⟩⟩
      have hv : segsText (.cm s :: gs) ++ r = 40 :: (makeParenPairs s ++ 41 :: (segsText gs ++ r)) := by
        simp [segsText, Seg.text]
      rw [hv]
      rw [cfwsLoop]
      simp only [show isCfwsLeader 40 = true by decide, show isWsp 40 = false by decide,
        ↓reduceIte, Bool.false_eq_true]
      rw [hcm]
      simp only [bind, Except.bind, Tok.push]
      rw [h1]
      simp [cm]

theorem cfwsSpec_proven : CfwsSpec := by
  refine ⟨?_, ?_⟩
  · intro n gs r hne hok hf hn
    obtain ⟨ks, h1, h2⟩ := cfwsLoop_segs r gs n "cfws" [] [] [] hok hf hn
    refine ⟨ks, ?_, h2, ?_⟩
    · simpa [getCfws, mkL, LC.defTy] using h1
    · simp only [Tok.str]; exact strs_forall₂ h2
  · intro n v hv hn
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    simp only [getCfws]
    rw [cfwsLoop_end (.inr hv)]
    rfl

/-! ## `[CFWS] run [CFWS]`: `get_token`, `get_attribute`, `get_extended_attribute` -/

/-- The elements an optional CFWS adds: none for no pieces, else one `CFWSList` (`SegToks`). -/
def CfwsToks : List Seg → List Tok → Prop
  | [], ks => ks = []
  | g :: gs, ks => ∃ cs, ks = [.node .cfws "cfws" cs [] []] ∧ SegToks (g :: gs) cs

/-- An optional CFWS `gs` before the text `r`: no pieces and `r` starts with no `CFWS_LEADER`, or
pieces `get_cfws` takes whole (`CfwsSpec`). -/
def OptCfws (gs : List Seg) (r : Str) : Prop :=
  (gs = [] ∧ headIs isCfwsLeader r = false) ∨ (gs ≠ [] ∧ SegsOk gs ∧ Follows gs r)

theorem optCfws_part {n : Nat} {gs : List Seg} {r : Str} (h : OptCfws gs r)
    (hn : (segsText gs).length < n) (c : LC) (t : String) (K : List Tok) :
    ∃ ks, optCfws n (.node c t K [] []) (segsText gs ++ r) = .ok (.node c t (K ++ ks) [] [], r) ∧
      CfwsToks gs ks := by
  rcases h with ⟨rfl, hr⟩ | ⟨hne, hok, hf⟩
  · refine ⟨[], ?_, rfl⟩
    simp [optCfws, segsText, hr]
    rfl
  · obtain ⟨cs, h1, h2, _⟩ := cfwsSpec_proven.1 n gs r hne hok hf hn
    obtain ⟨c0, t0, hct, hc⟩ := segs_head hne hok r
    refine ⟨[.node .cfws "cfws" cs [] []], ?_, ?_⟩
    · unfold optCfws
      rw [hct]
      simp only [headIs, hc, ↓reduceIte]
      rw [← hct, getCfws] at *
      rw [h1]
      rfl
    · cases gs with
      | nil => exact absurd rfl hne
      | cons g gs => exact ⟨cs, rfl, h2⟩

theorem leader_ends {ends : Nat → Bool} (hl : ∀ c, isCfwsLeader c = true → ends c = true) {m x : Str}
    (hne : m ≠ []) (hm : ∀ c ∈ m, ends c = false) :
    headIs isCfwsLeader (m ++ x) = false ∧ headIs ends (m ++ x) = false := by
  cases m with
  | nil => exact absurd rfl hne
  | cons c m' =>
    have h1 := hm c (by simp)
    refine ⟨?_, by simp [headIs, h1]⟩
    simp only [List.cons_append, headIs]
    cases h : isCfwsLeader c
    · rfl
    · rw [hl c h] at h1; cases h1

theorem follows_append {gs : List Seg} {m : Str} (x : Str) (hne : m ≠ []) (h : Follows gs m) :
    Follows gs (m ++ x) := by
  cases m with
  | nil => exact absurd rfl hne
  | cons c m' =>
    rcases h with h | ⟨h1, h2⟩
    · cases h
    · exact .inr ⟨by simpa [headIs] using h1, fun hl => by simpa [headIs] using h2 hl⟩

/-- `get_token`, `get_attribute` and `get_extended_attribute` share this shape (not a statement;
the bridge to `WrapSpec`). -/
def WrapShape (F : Nat → Str → EPy (Tok × Str)) (c : LC) (ends : Nat → Bool)
    (g : Str → EPy (Tok × Str)) : Prop :=
  ∀ n v, F n v = (do
    let (t, value) ← optCfws n (mkL c) v
    if headIs ends value then throw (.hpe (S "expected token but found '" ++ value ++ S "'"))
    let (tok, value) ← g value
    optCfws n (t.push tok) value)

/-- `[CFWS] 1*run [CFWS]` for the class `c` (token type `c.defTy`), where `run` is a maximal run of
characters outside `ends` with token type `ty`. For every optional CFWS `pre` before the run
`m`, optional CFWS `post` after it and rest `r` (with nothing after the run but `ends` or the
end when there is no `post`), the getter returns `r` and the list of `pre`'s CFWSList, the
run's `ValueTerminal` (with the `_validate_xtext` defects) and `post`'s CFWSList, whose `str()` is
`pre + m + post`. After the optional CFWS, an empty value raises the run getter's
`HeaderParseError(empty)` and a value starting with a character of `ends` raises
`HeaderParseError("expected token but found '<value>'")`. Fuel above the length of the text
suffices. -/
def WrapSpec (F : Nat → Str → EPy (Tok × Str)) (c : LC) (ends : Nat → Bool) (ty : String)
    (empty : Str) : Prop :=
  (∀ (n : Nat) (pre : List Seg) (m : Str) (post : List Seg) (r : Str),
    OptCfws pre m → m ≠ [] → (∀ x ∈ m, ends x = false) →
    OptCfws post r → (post = [] → r = [] ∨ headIs ends r = true) →
    (segsText pre ++ m ++ segsText post).length < n →
    ∃ ds kpre kpost, F n (segsText pre ++ m ++ segsText post ++ r) =
        .ok (.node c c.defTy (kpre ++ .term .val m ty ds :: kpost) [] [], r) ∧
      XtextDefects m ds ∧ CfwsToks pre kpre ∧ CfwsToks post kpost ∧
      (Tok.node c c.defTy (kpre ++ .term .val m ty ds :: kpost) [] []).str =
        segsText pre ++ m ++ segsText post) ∧
  (∀ (n : Nat) (pre : List Seg) (u : Str), OptCfws pre u → (segsText pre).length < n →
    (u = [] → F n (segsText pre ++ u) = .error (.hpe empty)) ∧
    (headIs ends u = true →
      F n (segsText pre ++ u) = .error (.hpe (S "expected token but found '" ++ u ++ S "'"))))

theorem cfwsToks_str : ∀ {gs : List Seg} {ks : List Tok}, CfwsToks gs ks → strs ks = segsText gs
  | [], ks, h => by simp only [CfwsToks] at h; subst h; rfl
  | g :: gs, ks, ⟨cs, h1, h2⟩ => by
    subst h1
    simp [strs, Tok.str, strs_forall₂ h2]

theorem segsText_ends {ends : Nat → Bool} (hl : ∀ c, isCfwsLeader c = true → ends c = true)
    {post : List Seg} {r : Str} (hp : OptCfws post r) (hr : post = [] → r = [] ∨ headIs ends r = true) :
    segsText post ++ r = [] ∨ headIs ends (segsText post ++ r) = true := by
  rcases hp with ⟨rfl, _⟩ | ⟨hne, hok, _⟩
  · simpa [segsText] using hr rfl
  · obtain ⟨c0, t0, hct, hc⟩ := segs_head hne hok r
    exact .inr (by rw [hct]; simp [headIs, hl c0 hc])

theorem wrapSpec_of_shape {F : Nat → Str → EPy (Tok × Str)} {c : LC} {ends : Nat → Bool}
    {g : Str → EPy (Tok × Str)} {ty : String} {err : Str → Str}
    (hl : ∀ c, isCfwsLeader c = true → ends c = true)
    (hstr : ∀ ks, (Tok.node c c.defTy ks [] []).str = strs ks) (hF : WrapShape F c ends g) (hg : RunSpec g ends ty err) : WrapSpec F c ends ty (err []) := by
  refine ⟨?_, ?_⟩
  · intro n pre m post r hpre hne hm hpost hr hn
    have hlen1 : (segsText pre).length < n := by simp at hn; omega
    have hlen2 : (segsText post).length < n := by simp at hn; omega
    have hpre' : OptCfws pre (m ++ (segsText post ++ r)) := by
      rcases hpre with ⟨h1, _⟩ | ⟨h1, h2, h3⟩
      · exact .inl ⟨h1, (leader_ends hl hne hm).1⟩
      · exact .inr ⟨h1, h2, follows_append _ hne h3⟩
    obtain ⟨kpre, h1, h2⟩ := optCfws_part hpre' hlen1 c c.defTy []
    obtain ⟨ds, h3, h4⟩ := hg.1 m (segsText post ++ r) hne hm (segsText_ends hl hpost hr)
    obtain ⟨kpost, h5, h6⟩ := optCfws_part hpost hlen2 c c.defTy (kpre ++ [.term .val m ty ds])
    refine ⟨ds, kpre, kpost, ?_, h4, h2, h6, ?_⟩
    · rw [hF]
      simp only [List.append_assoc]
      simp only [mkL] at h1 ⊢
      rw [h1]
      simp only [bind, Except.bind, List.nil_append, (leader_ends hl hne hm (x := segsText post ++ r)).2,
        Bool.false_eq_true, ↓reduceIte]
      rw [h3]
      simp only [Tok.push]
      rw [h5]
      simp
    · rw [hstr]
      simp only [strs_append, cfwsToks_str h2, cfwsToks_str h6, strs, Tok.str, List.append_assoc]
  · intro n pre u hpre hn
    obtain ⟨kpre, h1, _⟩ := optCfws_part hpre hn c c.defTy []
    refine ⟨?_, ?_⟩
    · rintro rfl
      rw [hF]
      simp only [mkL] at h1 ⊢
      rw [h1]
      simp only [bind, Except.bind, headIs, Bool.false_eq_true, ↓reduceIte]
      rw [hg.2 [] (.inl rfl)]
    · intro hu
      rw [hF]
      simp only [mkL] at h1 ⊢
      rw [h1]
      simp only [bind, Except.bind, hu, ↓reduceIte]
      rfl

theorem leader_tokenEnd : ∀ c, isCfwsLeader c = true → isTokenEnd c = true := by
  intro c h
  simp only [isCfwsLeader, isWsp, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (rfl | rfl) | rfl <;> decide
theorem leader_attributeEnd : ∀ c, isCfwsLeader c = true → isAttributeEnd c = true := by
  intro c h
  simp only [isCfwsLeader, isWsp, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (rfl | rfl) | rfl <;> decide
theorem leader_extAttributeEnd : ∀ c, isCfwsLeader c = true → isExtAttributeEnd c = true := by
  intro c h
  simp only [isCfwsLeader, isWsp, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (rfl | rfl) | rfl <;> decide

/-- `get_token`, :2337-2358: `token = [CFWS] 1*ttext [CFWS]`. -/
def TokenSpec : Prop := WrapSpec getToken .token isTokenEnd "ttext" (S "expected ttext but found ''")
/-- `get_attribute`, :2379-2400: `[CFWS] 1*attrtext [CFWS]`. -/
def AttributeSpec : Prop :=
  WrapSpec getAttribute .attribute isAttributeEnd "attrtext" (S "expected attrtext but found ''")
/-- `get_extended_attribute`, :2420-2440: `[CFWS] 1*extended_attrtext [CFWS]` (an `Attribute`). -/
def ExtAttributeSpec : Prop :=
  WrapSpec getExtendedAttribute .attribute isExtAttributeEnd "extended-attrtext"
    (S "expected extended attrtext but found ''")

theorem tokenSpec_proven : TokenSpec :=
  wrapSpec_of_shape leader_tokenEnd (fun _ => rfl) (fun _ _ => rfl) ttextSpec_proven
theorem attributeSpec_proven : AttributeSpec :=
  wrapSpec_of_shape leader_attributeEnd (fun _ => rfl) (fun _ _ => rfl) attrtextSpec_proven
theorem extAttributeSpec_proven : ExtAttributeSpec :=
  wrapSpec_of_shape leader_extAttributeEnd (fun _ => rfl) (fun _ _ => rfl) extAttrtextSpec_proven

/-! ## `get_atom`, :1342-1367 -/

/-- The token step of `get_atom`, :1354-1362: an encoded word when the value starts with `=?` and
`get_encoded_word` parses one, else (and when it raises `HeaderParseError`) `get_atext`. -/
def atomTok (cfg : Cfg) (value : Str) : EPy (Tok × Str) :=
  if startsWith value (S "=?") then
    match getEncodedWord cfg value "vtext" with
    | .ok r => pure r
    | .error e => if e.isHpe then getAtext value else throw e
  else getAtext value

/-- The shape of `get_atom` (not a statement; the bridge to `AtomSpec`). -/
def WrapShape' (F : Nat → Str → EPy (Tok × Str)) (c : LC) (ends : Nat → Bool)
    (G : Str → EPy (Tok × Str)) (msg : Str → Str) : Prop :=
  ∀ n v, F n v = (do
    let (t, value) ← optCfws n (mkL c) v
    if headIs ends value then throw (.hpe (msg value))
    let (tok, value) ← G value
    optCfws n (t.push tok) value)

theorem wrap_run {F : Nat → Str → EPy (Tok × Str)} {c : LC} {ends : Nat → Bool}
    {G : Str → EPy (Tok × Str)} {msg : Str → Str} (hF : WrapShape' F c ends G msg)
    {n : Nat} {pre post : List Seg} {u r : Str} {tok : Tok}
    (hpre : OptCfws pre u) (hu : headIs ends u = false) (hG : G u = .ok (tok, segsText post ++ r))
    (hpost : OptCfws post r) (h1 : (segsText pre).length < n) (h2 : (segsText post).length < n) :
    ∃ kpre kpost, F n (segsText pre ++ u) = .ok (.node c c.defTy (kpre ++ tok :: kpost) [] [], r) ∧
      CfwsToks pre kpre ∧ CfwsToks post kpost := by
  obtain ⟨kpre, e1, e2⟩ := optCfws_part hpre h1 c c.defTy []
  obtain ⟨kpost, e3, e4⟩ := optCfws_part hpost h2 c c.defTy (kpre ++ [tok])
  refine ⟨kpre, kpost, ?_, e2, e4⟩
  rw [hF]
  simp only [mkL] at e1 ⊢
  rw [e1]
  simp only [bind, Except.bind, List.nil_append, hu, Bool.false_eq_true, ↓reduceIte]
  rw [hG]
  simp only [Tok.push]
  rw [e3]
  simp

theorem wrap_err_G {F : Nat → Str → EPy (Tok × Str)} {c : LC} {ends : Nat → Bool}
    {G : Str → EPy (Tok × Str)} {msg : Str → Str} (hF : WrapShape' F c ends G msg)
    {n : Nat} {pre : List Seg} {u : Str} {e : EExc}
    (hpre : OptCfws pre u) (hu : headIs ends u = false) (hG : G u = .error e)
    (h1 : (segsText pre).length < n) : F n (segsText pre ++ u) = .error e := by
  obtain ⟨kpre, e1, _⟩ := optCfws_part hpre h1 c c.defTy []
  rw [hF]
  simp only [mkL] at e1 ⊢
  rw [e1]
  simp only [bind, Except.bind, hu, Bool.false_eq_true, ↓reduceIte]
  rw [hG]

theorem wrap_err_ends {F : Nat → Str → EPy (Tok × Str)} {c : LC} {ends : Nat → Bool}
    {G : Str → EPy (Tok × Str)} {msg : Str → Str} (hF : WrapShape' F c ends G msg)
    {n : Nat} {pre : List Seg} {u : Str}
    (hpre : OptCfws pre u) (hu : headIs ends u = true)
    (h1 : (segsText pre).length < n) : F n (segsText pre ++ u) = .error (.hpe (msg u)) := by
  obtain ⟨kpre, e1, _⟩ := optCfws_part hpre h1 c c.defTy []
  rw [hF]
  simp only [mkL] at e1 ⊢
  rw [e1]
  simp only [bind, Except.bind, hu, ↓reduceIte]
  rfl

/-- `atom = [CFWS] 1*atext [CFWS]` (docstring :1343-1346), with an encoded word allowed in place
of the atext. For every `_ew.decode` (`cfg`), optional CFWS `pre` and `post` and rest `r`:
* an atext run `m` (no `ATOM_ENDS` character) that does not start with `=?`, or that does but
  `get_encoded_word` raises `HeaderParseError` on it (not an encoded word, or an
  `_InvalidEwError`), gives the `Atom` of `pre`'s CFWSList, `ValueTerminal(m, 'atext')` with its
  `_validate_xtext` defects and `post`'s CFWSList, and `r`;
* a value `u` starting with `=?` on which `get_encoded_word` returns the token `t` and the rest
  `post + r` gives the `Atom` of `pre`'s CFWSList, `t` and `post`'s CFWSList, and `r`;
* when `get_encoded_word` raises anything else, `get_atom` raises it;
* after the optional CFWS, an empty value raises `HeaderParseError("expected atext but found
  ''")` and a value starting with an `ATOM_ENDS` character raises
  `HeaderParseError("expected atom but found '<value>'")`.
Fuel above the length of the CFWS text suffices. -/
def AtomSpec : Prop :=
  (∀ (cfg : Cfg) (n : Nat) (pre : List Seg) (m : Str) (post : List Seg) (r : Str),
    OptCfws pre m → AtextRun m →
    (startsWith m (S "=?") = false ∨
      ∃ e, getEncodedWord cfg (m ++ segsText post ++ r) "vtext" = .error e ∧ e.isHpe = true) →
    OptCfws post r → (post = [] → r = [] ∨ headIs isAtomEnd r = true) →
    (segsText pre ++ segsText post).length < n →
    ∃ ds kpre kpost, getAtom cfg n (segsText pre ++ m ++ segsText post ++ r) =
        .ok (.node .atom "atom" (kpre ++ .term .val m "atext" ds :: kpost) [] [], r) ∧
      XtextDefects m ds ∧ CfwsToks pre kpre ∧ CfwsToks post kpost) ∧
  (∀ (cfg : Cfg) (n : Nat) (pre : List Seg) (u : Str) (t : Tok) (post : List Seg) (r : Str),
    OptCfws pre u → startsWith u (S "=?") = true →
    getEncodedWord cfg u "vtext" = .ok (t, segsText post ++ r) → OptCfws post r →
    (segsText pre ++ segsText post).length < n →
    ∃ kpre kpost, getAtom cfg n (segsText pre ++ u) =
        .ok (.node .atom "atom" (kpre ++ t :: kpost) [] [], r) ∧
      CfwsToks pre kpre ∧ CfwsToks post kpost) ∧
  (∀ (cfg : Cfg) (n : Nat) (pre : List Seg) (u : Str) (e : EExc),
    OptCfws pre u → startsWith u (S "=?") = true → getEncodedWord cfg u "vtext" = .error e →
    e.isHpe = false → (segsText pre).length < n → getAtom cfg n (segsText pre ++ u) = .error e) ∧
  (∀ (cfg : Cfg) (n : Nat) (pre : List Seg) (u : Str), OptCfws pre u → (segsText pre).length < n →
    (u = [] → getAtom cfg n (segsText pre ++ u) = .error (.hpe (S "expected atext but found ''"))) ∧
    (headIs isAtomEnd u = true →
      getAtom cfg n (segsText pre ++ u) = .error (.hpe (S "expected atom but found '" ++ u ++ S "'"))))

theorem atom_shape (cfg : Cfg) :
    WrapShape' (getAtom cfg) .atom isAtomEnd (atomTok cfg)
      (fun v => S "expected atom but found '" ++ v ++ S "'") := by
  intro n v
  unfold getAtom atomTok
  cases h0 : optCfws n (mkL .atom) v with
  | error e => rfl
  | ok p =>
    obtain ⟨a, value⟩ := p
    show (Except.ok (a, value) >>= _) = (Except.ok (a, value) >>= _)
    simp only [bind, Except.bind]
    cases hh : headIs isAtomEnd value
    · cases hs : startsWith value (S "=?")
      · rfl
      · cases he : getEncodedWord cfg value "vtext" with
        | ok r => rfl
        | error e =>
          simp only [↓reduceIte, Bool.false_eq_true]
          cases hp : e.isHpe <;> simp only [hp, ↓reduceIte, Bool.false_eq_true] <;> try rfl
    · rfl

theorem leader_atomEnd : ∀ c, isCfwsLeader c = true → isAtomEnd c = true := by
  intro c h
  simp only [isCfwsLeader, isWsp, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (rfl | rfl) | rfl <;> decide

theorem S_eqq : S "=?" = [61, 63] := rfl

theorem startsWith_eq_head {u : Str} (h : startsWith u (S "=?") = true) : ∃ t, u = 61 :: 63 :: t := by
  rw [S_eqq] at h
  simp only [startsWith] at h
  cases u with
  | nil => simp [List.isPrefixOf] at h
  | cons c u' =>
    cases u' with
    | nil => simp [List.isPrefixOf] at h
    | cons d t =>
      simp [List.isPrefixOf] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨t, rfl⟩

theorem startsWith_run {m X : Str} (hm : AtextRun m) (hX : X = [] ∨ headIs isAtomEnd X = true) :
    startsWith (m ++ X) (S "=?") = startsWith m (S "=?") := by
  obtain ⟨hne, _⟩ := hm
  rw [S_eqq]
  cases m with
  | nil => exact absurd rfl hne
  | cons c m' =>
    cases m' with
    | nil =>
      rcases hX with rfl | hX
      · rfl
      · cases X with
        | nil => rfl
        | cons d X' =>
          have hd : d ≠ 63 := by
            intro h; subst h; simp only [headIs] at hX; exact absurd hX (by decide)
          simp only [startsWith, List.isPrefixOf, List.cons_append, List.nil_append]
          simp
          intro _ h; exact hd h.symm
    | cons d m'' => simp [startsWith, List.isPrefixOf]

theorem atomSpec_proven : AtomSpec := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro cfg n pre m post r hpre hm hew hpost hr hn
    have hlen1 : (segsText pre).length < n := by simp at hn; omega
    have hlen2 : (segsText post).length < n := by simp at hn; omega
    have hpre' : OptCfws pre (m ++ (segsText post ++ r)) := by
      rcases hpre with ⟨h1, _⟩ | ⟨h1, h2, h3⟩
      · exact .inl ⟨h1, (leader_ends leader_atomEnd hm.1 hm.2).1⟩
      · exact .inr ⟨h1, h2, follows_append _ hm.1 h3⟩
    have hhead := (leader_ends leader_atomEnd hm.1 hm.2 (x := segsText post ++ r)).2
    have hat := getAtext_run hm (segsText_ends leader_atomEnd hpost hr)
    obtain ⟨ds, hv, hd⟩ := validateXtext_VT_spec m "atext"
    have hX := segsText_ends leader_atomEnd hpost hr
    have hG : atomTok cfg (m ++ (segsText post ++ r)) = .ok (.term .val m "atext" ds, segsText post ++ r) := by
      rw [← hv, ← hat]
      unfold atomTok
      cases hs : startsWith (m ++ (segsText post ++ r)) (S "=?")
      · rfl
      · rcases hew with h | ⟨e, he, hh⟩
        · rw [startsWith_run hm hX] at hs; rw [hs] at h; cases h
        · simp only [List.append_assoc] at he
          simp only [↓reduceIte, he, hh]
    obtain ⟨kpre, kpost, h1, h2, h3⟩ := wrap_run (atom_shape cfg) hpre' hhead hG hpost hlen1 hlen2
    exact ⟨ds, kpre, kpost, by simpa [List.append_assoc, LC.defTy] using h1, hd, h2, h3⟩
  · intro cfg n pre u t post r hpre hs hew hpost hn
    have hlen1 : (segsText pre).length < n := by simp at hn; omega
    have hlen2 : (segsText post).length < n := by simp at hn; omega
    obtain ⟨u', rfl⟩ := startsWith_eq_head hs
    have hu : headIs isAtomEnd (61 :: 63 :: u') = false := by simp only [headIs]; decide
    have hG : atomTok cfg (61 :: 63 :: u') = .ok (t, segsText post ++ r) := by
      unfold atomTok; simp only [hs, hew, ↓reduceIte]; rfl
    have := wrap_run (atom_shape cfg) hpre hu hG hpost hlen1 hlen2
    simpa [LC.defTy] using this
  · intro cfg n pre u e hpre hs hew he hn
    obtain ⟨u', rfl⟩ := startsWith_eq_head hs
    have hu : headIs isAtomEnd (61 :: 63 :: u') = false := by simp only [headIs]; decide
    have hG : atomTok cfg (61 :: 63 :: u') = .error e := by
      unfold atomTok; simp only [hs, hew, ↓reduceIte, he, Bool.false_eq_true]; rfl
    exact wrap_err_G (atom_shape cfg) hpre hu hG hn
  · intro cfg n pre u hpre hn
    refine ⟨?_, fun hu => wrap_err_ends (atom_shape cfg) hpre hu hn⟩
    rintro rfl
    exact wrap_err_G (atom_shape cfg) hpre rfl rfl hn

/-! ## The remainder `get_local_part` returns -/

/-- The contract of every getter (:1000-1005): it returns "the unparsed remainder of the input
string". For `get_local_part`: whenever it returns `(token, rest)`, `rest` is a suffix of the
value it was given (for every `_ew.decode` that raises only what `get_encoded_word` catches). -/
def LocalPartRest : Prop :=
  ∀ (cfg : Cfg) (n : Nat) (v : Str) (t : Tok) (rest : Str), DecSafe cfg →
    getLocalPart cfg n v = .ok (t, rest) → rest.isSuffixOf v = true

/-- The same contract for `get_addr_spec`. -/
def AddrSpecRest : Prop :=
  ∀ (cfg : Cfg) (n : Nat) (v : Str) (t : Tok) (rest : Str), DecSafe cfg →
    getAddrSpec cfg n v = .ok (t, rest) → rest.isSuffixOf v = true

/-- `_ew.decode` as CPython 3.15.2 runs it on the two words used below (Q encoding, `=40` is
`@`, `=3E` is `>`): `('a@evil.com', 'utf-8', '', [])` and `('a@evil.com>', 'utf-8', '', [])`;
`ValueError` elsewhere. -/
def cfgAt : Cfg :=
  { dec := fun s =>
      if s == S "=?utf-8?q?a=40evil.com?=" then .ok (S "a@evil.com") (S "utf-8") [] []
      else if s == S "=?utf-8?q?a=40evil.com=3E?=" then .ok (S "a@evil.com>") (S "utf-8") [] []
      else .caught }

theorem cfgAt_safe : DecSafe cfgAt := by
  intro s c m h
  simp only [cfgAt] at h
  split at h
  · cases h
  · split at h <;> cases h

/-- `=?utf-8?q?a=40evil.com?=x`: `get_dot_atom` takes the encoded word (str `a@evil.com`) and
leaves `x`, which is not in `PHRASE_ENDS`, so `get_local_part` re-parses
`str(local_part) + 'x'` = `a@evil.comx` with `get_obs_local_part` (:1518-1519), which stops at
the decoded `@` and returns the remainder `@evil.comx`, which is not in the input; `get_addr_spec`
then reads the domain `evil.comx` from it. -/
theorem localPart_decoded_rest :
    (match getLocalPart cfgAt 100 (S "=?utf-8?q?a=40evil.com?=x") with
     | .ok (t, rest) => some (t.str, rest)
     | .error _ => none) = some (S "a", S "@evil.comx") := by
  decide +kernel

theorem addrSpec_decoded_domain :
    (match getAddrSpec cfgAt 100 (S "=?utf-8?q?a=40evil.com?=x") with
     | .ok (t, rest) => some (t.str, rest)
     | .error _ => none) = some (S "a@evil.comx", []) := by
  decide +kernel

/-- With a decoded `>`, the remainder `get_addr_spec` returns is `>x`, not in the input. -/
theorem addrSpec_decoded_rest :
    (match getAddrSpec cfgAt 100 (S "=?utf-8?q?a=40evil.com=3E?=x") with
     | .ok (t, rest) => some (t.str, rest)
     | .error _ => none) = some (S "a@evil.com", S ">x") := by
  decide +kernel

theorem localPartRest_refuted : ¬ LocalPartRest := by
  intro h
  have hl := localPart_decoded_rest
  split at hl
  · next t rest heq =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hl
    obtain ⟨_, rfl⟩ := hl
    have := h cfgAt 100 _ t _ cfgAt_safe heq
    revert this
    decide +kernel
  · cases hl

theorem addrSpecRest_refuted : ¬ AddrSpecRest := by
  intro h
  have hl := addrSpec_decoded_rest
  split at hl
  · next t rest heq =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hl
    obtain ⟨_, rfl⟩ := hl
    have := h cfgAt 100 _ t _ cfgAt_safe heq
    revert this
    decide +kernel
  · cases hl

end PyLean.TextLibs.Email

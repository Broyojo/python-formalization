import PyLean.TextLibs.EmailFoldEw

/-!
`_refold_with_ew` (Lib/email/_header_value_parser.py:2906-3063, CPython 3.15.2): each branch of
its loop, stated as what it writes or what it hands on, over all parts, lines and states; and a
refutation on its comment branch (:3036-3042).

A part of token type `mime-parameters` is handed to `_fold_mime_parameters` (:2923-2927), which is
mirrored over the pairs `MimeParameters.params` yields (`Cfg.params`, not modelled).
-/

namespace PyLean.TextLibs.Email

open PyLean.UnicodeObj

/-- `want_encoding` as :2929-2935 computes it for a part when it was false: a `ptext` part or
one holding `vtext` is encoded when it holds a special or a newline, any other when it holds a
newline. -/
def wantOf (part : Tok) : Bool :=
  if part.ty == "ptext" || part.hasTy "vtext" then hasSpecialNl part.str else hasNl part.str

/-- The part is written as text, not encoded: no encoding wanted from before or for it, and its
text encodes in the policy's encoding (:2929-2947). -/
def Plain (pol : Pol) (st : WState) (part : Tok) : Prop :=
  st.want = false ∧ wantOf part = false ∧ encodable pol.encoding part.str = true

/-- The part does not fit on the current line and does not go on a line of its own (:3005-3021):
it is no major syntactic break, or does not fit on a line by itself, or there is no blank to
steal and it does not start with one. -/
def NoRoom (pol : Pol) (lines : List Str) (part : Tok) : Prop :=
  pol.maxlen < part.str.length + (lines.getLast?.getD []).length ∧
  (part.synBreak = false ∨ pol.maxlen < part.str.length + 1 ∨
    ((steal lines).1 = [] ∧ part.startsFws = .ok false))

/-- `last_ew` after the charset check of :2980-2984: an encoded word is not combined with one of
another charset after an `unknown-8bit` word, or after a `utf-8` word unless the new one is
`us-ascii`. -/
def lastEwFor (st : WState) (cs : Str) : Option Nat :=
  if st.lastEw.isSome && some cs != st.lastCharset &&
      (st.lastCharset == some (S "unknown-8bit") ||
        st.lastCharset == some (S "utf-8") && cs != S "us-ascii") then none
  else st.lastEw

/-- `email.policy.default.clone(max_line_length=8)`. -/
def polDefault8 : Pol := { mll := 8, utf8 := false, linesep := [10] }

/-- `[AddrSpec([ValueTerminal('a@b', 'ptext'), WhiteSpaceTerminal(' ', 'fws'),
ValueTerminal('c', 'atext')]), ListSeparator, ValueTerminal('b', 'atext')]`: the addr-spec does
not fit after `To: x` at 8 and is unpacked with wrapping blocked (:3043-3047); its `ptext` part
`a@b` holds a special, so it sets `want_encoding` (:2931-2932), but is written as text inside the
block; the block ends, and the `ListSeparator` arrives with `want_encoding` still set and wrapping
no longer blocked (:2998-3003). -/
def runSepParts : List Item :=
  [.t (mkL .addrSpec [VT (S "a@b") "ptext", WT (S " ") "fws", VT (S "c") "atext"]),
   .t ListSeparator, .t (VT (S "b") "atext")]

/-- The `while parts:` loop of `_refold_with_ew`, for every policy, part, list of parts and
state, with `lines` not empty (it starts as `['']`, :2851) and enough fuel for the steps named:

0. A `mime-parameters` part is folded by `_fold_mime_parameters(part, lines, maxlen, encoding)`
   with the policy's `maxlen` and encoding, before its `str()` or encoding is looked at; then
   `last_word_is_ew` is false and nothing else of the state changes (:2923-2927).

1. A plain part that fits is appended to the current line (:3005-3008).
2. While wrapping as encoded words is blocked (inside a part that may not be encoded), a part
   whose text does not encode is still written as text, and `want_encoding` stays set for the
   part after the block (:2949, :3005-3008).
3. A terminal whose text does not encode (or carries an `UndecodableBytesDefect`) is written by
   `_fold_as_ew` with charset `utf-8` (or `unknown-8bit`), combining with the previous encoded
   word only as `lastEwFor` allows (:2936-2947, :2977-2997).
3b. A terminal that may be encoded and whose text encodes in the policy's encoding, but which
   wants encoding (it holds CR or LF, :2934-2935; it is `ptext` or holds `vtext` and holds a
   special, :2931-2932; or `want_encoding` is carried over from a part written inside a block),
   is written by `_fold_as_ew` with charset = the policy's encoding (:2937-2938, :2977-2997), not
   appended as text. Two runs: `ValueTerminal('a\nb', 'vtext')` and
   `ValueTerminal('a\rb', 'atext')` after `To: x` give `To: x=?utf-8?q?a=0Ab?=` and
   `To: x=?utf-8?q?a=0Db?=`.
4. A token list that must be encoded but holds a part that may not be (an `AngleAddr`, an
   `AddrSpec`...) and is a major syntactic break is folded on its own with `part.fold`; when that
   is one line it goes on the current line or, if it does not fit, on a new line after the
   stolen blank (:2950-2971); otherwise its parts are folded one by one. When `part.fold` raises
   (e.g. `_fold_as_ew`'s `HeaderParseError` for a small `max_line_length`, or an `IndexError`),
   that exception propagates out of the loop (:2957 is outside any `try`), whatever the lines.
5. A token list that must be encoded and holds no such part is replaced by its parts (:2972-2976).
6. A major syntactic break that does not fit but fits on a line of its own goes on a new line
   after the blank stolen from the current one, or, with none to steal, on a new line by itself
   when it starts with folding white space (`or part.startswith_fws()`, :3016); with none to
   steal, `startswith_fws`'s `IndexError` on an empty token list propagates (:3013-3021).
7. A terminal that may be encoded, with no room anywhere, is written as encoded words in the
   policy's encoding even though it needs no encoding (:3048-3053).
8. A bare quoted string with no room is folded by `_refold_without_ew` as its quotes and its
   parts' `str()` with `\` and `"` escaped (make_quoted_pairs), greedily: `greedyW` (:3025-3035).
9. A comment with no room is replaced by `(`, its parts (`ptext` parts with `\`, `(` and `)`
   escaped, make_parenthesis_pairs) and `)` (:3036-3042).
10. A token list that may not be encoded, with no room, is replaced by its parts and wrapping as
   encoded words is blocked until they are done (:3043-3047, :2920-2922).
11. A terminal that may not be encoded (or is inside a block), with no room on the current line
   and not taken by 6, goes on a new line after the stolen blank, or on a new line by itself when
   it starts with folding white space, and is appended to the current line anyway only when
   neither holds (:3054-3061, `or part.startswith_fws()` at :3056).
12. A terminal that may not be encoded (a `ListSeparator`) reached with `want_encoding` set (from
   its own text, or carried from a part written inside a block that has since ended) and wrapping
   not blocked takes the `else` of :2998-3003: `last_ew = None`, `want_encoding = False`, and it
   falls through to be written as text, appended when it fits (:3005-3008), else on a new line
   after the stolen blank, by itself when it starts with folding white space, or appended anyway
   (:3054-3061; a list separator is no syntactic break, so :3012 never takes it). The run: the
   separator is written as text and the `b` after it as text too, `To: xa@b` / ` c,b` (checked on
   3.15.2 with a direct `_refold_with_ew` call under us-ascii at max_line_length 8); a version that
   kept `want_encoding` set would hand `b` to `_fold_as_ew`, one that encoded the separator would
   write `=?utf-8?q?=2C?=`. -/
def RefoldWithSpec : Prop :=
  -- 0
  (∀ (cfg : Cfg) (pol : Pol) (n : Nat) (part : Tok) (parts : List Item) (lines : List Str)
      (st : WState),
    part.ty = "mime-parameters" →
    refoldWith cfg pol (n + 1) (.t part :: parts) lines st =
      (do let ls ← foldMimeParams cfg n part lines pol.maxlen pol.encoding
          refoldWith cfg pol n parts ls { st with lastWordIsEw := false })) ∧
  -- 1
  (∀ (cfg : Cfg) (pol : Pol) (n : Nat) (part : Tok) (parts : List Item) (lines : List Str)
      (st : WState),
    lines ≠ [] → part.ty ≠ "mime-parameters" → Plain pol st part →
    part.str.length + (lines.getLast?.getD []).length ≤ pol.maxlen →
    refoldWith cfg pol (n + 2) (.t part :: parts) lines st =
      refoldWith cfg pol n parts (lines.dropLast ++ [(lines.getLast?.getD []) ++ part.str])
        { st with lastWordIsEw := st.lastWordIsEw && !hasNonWsp part.str }) ∧
  -- 2
  (∀ (cfg : Cfg) (pol : Pol) (n : Nat) (part : Tok) (parts : List Item) (lines : List Str)
      (st : WState),
    lines ≠ [] → part.ty ≠ "mime-parameters" → st.blocked ≠ 0 →
    encodable pol.encoding part.str = false →
    part.str.length + (lines.getLast?.getD []).length ≤ pol.maxlen →
    refoldWith cfg pol (n + 2) (.t part :: parts) lines st =
      refoldWith cfg pol n parts (lines.dropLast ++ [(lines.getLast?.getD []) ++ part.str])
        { st with want := true, lastWordIsEw := st.lastWordIsEw && !hasNonWsp part.str }) ∧
  -- 3
  (∀ (cfg : Cfg) (pol : Pol) (n : Nat) (c : TC) (s : Str) (ty : String) (ds : List Defect)
      (parts : List Item) (lines : List Str) (st : WState),
    let part := Tok.term c s ty ds
    ty ≠ "mime-parameters" → part.asEw = true → st.blocked = 0 → encodable pol.encoding part.str = false →
    let cs := if undecodable part then S "unknown-8bit" else S "utf-8"
    refoldWith cfg pol (n + 1) (.t part :: parts) lines st =
      (do let (ls, le) ← foldAsEw cfg n part.str lines pol.maxlen (lastEwFor st cs) part.ewCombine cs
            st.lastWordIsEw
          refoldWith cfg pol n parts ls
            { st with lastEw := le, lastWordIsEw := true, lastCharset := some cs, want := false })) ∧
  -- 3b
  (∀ (cfg : Cfg) (pol : Pol) (n : Nat) (c : TC) (s : Str) (ty : String) (ds : List Defect)
      (parts : List Item) (lines : List Str) (st : WState),
    let part := Tok.term c s ty ds
    ty ≠ "mime-parameters" → part.asEw = true → st.blocked = 0 →
    encodable pol.encoding part.str = true → (st.want = true ∨ wantOf part = true) →
    refoldWith cfg pol (n + 1) (.t part :: parts) lines st =
      (do let (ls, le) ← foldAsEw cfg n part.str lines pol.maxlen (lastEwFor st pol.encoding)
            part.ewCombine pol.encoding st.lastWordIsEw
          refoldWith cfg pol n parts ls
            { st with lastEw := le, lastWordIsEw := true, lastCharset := some pol.encoding,
                      want := false })) ∧
  -- 3b, two runs
  ((refoldWith cfgCaught polDefault 20 [.t (VT (S "a\nb") "vtext")] [S "To: x"] {}).toOption =
      some [S "To: x=?utf-8?q?a=0Ab?="] ∧
    (refoldWith cfgCaught polDefault 20 [.t (VT (S "a\rb") "atext")] [S "To: x"] {}).toOption =
      some [S "To: x=?utf-8?q?a=0Db?="]) ∧
  -- 4
  (∀ (cfg : Cfg) (pol : Pol) (n : Nat) (c : LC) (ty : String) (ks : List Tok) (ds : List Defect)
      (a : List (String × AV)) (parts : List Item) (lines : List Str) (st : WState) (enc : Str),
    let part := Tok.node c ty ks ds a
    lines ≠ [] → ty ≠ "mime-parameters" → st.blocked = 0 → (st.want = true ∨ wantOf part = true) →
    ks.any (fun x => !x.asEw) = true → part.synBreak = true → foldCut cfg pol n part = .ok enc →
    pol.linesep ≠ [] →
    refoldWith cfg pol (n + 1) (.t part :: parts) lines st =
      if occursIn pol.linesep enc then
        refoldWith cfg pol n (ks.map .t ++ parts) lines { st with want := false, lastEw := none }
      else
        refoldWith cfg pol n parts
          (if pol.maxlen < enc.length + (lines.getLast?.getD []).length then
            (steal lines).2 ++ [(steal lines).1 ++ enc]
          else lines.dropLast ++ [(lines.getLast?.getD []) ++ enc])
          { st with want := false, lastEw := none, lastWordIsEw := false }) ∧
  -- 4, part.fold raising
  (∀ (cfg : Cfg) (pol : Pol) (n : Nat) (c : LC) (ty : String) (ks : List Tok) (ds : List Defect)
      (a : List (String × AV)) (parts : List Item) (lines : List Str) (st : WState) (e : FExc),
    let part := Tok.node c ty ks ds a
    ty ≠ "mime-parameters" → st.blocked = 0 → (st.want = true ∨ wantOf part = true) →
    ks.any (fun x => !x.asEw) = true → part.synBreak = true → foldCut cfg pol n part = .error e →
    refoldWith cfg pol (n + 1) (.t part :: parts) lines st = .error e) ∧
  -- 5
  (∀ (cfg : Cfg) (pol : Pol) (n : Nat) (c : LC) (ty : String) (ks : List Tok) (ds : List Defect)
      (a : List (String × AV)) (parts : List Item) (lines : List Str) (st : WState),
    let part := Tok.node c ty ks ds a
    ty ≠ "mime-parameters" → st.blocked = 0 → (st.want = true ∨ wantOf part = true) →
    ks.all (fun x => x.asEw) = true →
    refoldWith cfg pol (n + 1) (.t part :: parts) lines st =
      refoldWith cfg pol n (ks.map .t ++ parts) lines { st with want := false }) ∧
  -- 6
  (∀ (cfg : Cfg) (pol : Pol) (n : Nat) (part : Tok) (parts : List Item) (lines : List Str)
      (st : WState),
    lines ≠ [] → part.ty ≠ "mime-parameters" → Plain pol st part →
    pol.maxlen < part.str.length + (lines.getLast?.getD []).length →
    part.synBreak = true → part.str.length + 1 ≤ pol.maxlen →
    ((steal lines).1 ≠ [] ∨ part.startsFws = .ok true) →
    refoldWith cfg pol (n + 2) (.t part :: parts) lines st =
      refoldWith cfg pol n parts ((steal lines).2 ++ [(steal lines).1 ++ part.str])
        { st with lastEw := none,
                  lastWordIsEw := st.lastWordIsEw && !hasNonWsp ((steal lines).1 ++ part.str) }) ∧
  (∀ (cfg : Cfg) (pol : Pol) (n : Nat) (part : Tok) (parts : List Item) (lines : List Str)
      (st : WState) (e : FExc),
    lines ≠ [] → part.ty ≠ "mime-parameters" → Plain pol st part →
    pol.maxlen < part.str.length + (lines.getLast?.getD []).length →
    part.synBreak = true → part.str.length + 1 ≤ pol.maxlen → (steal lines).1 = [] →
    part.startsFws = .error e →
    refoldWith cfg pol (n + 2) (.t part :: parts) lines st = .error e) ∧
  -- 7
  (∀ (cfg : Cfg) (pol : Pol) (n : Nat) (c : TC) (s : Str) (ty : String) (ds : List Defect)
      (parts : List Item) (lines : List Str) (st : WState),
    let part := Tok.term c s ty ds
    lines ≠ [] → ty ≠ "mime-parameters" → Plain pol st part → NoRoom pol lines part →
    part.asEw = true → st.blocked = 0 →
    refoldWith cfg pol (n + 3) (.t part :: parts) lines st =
      (do let (ls, le) ← foldAsEw cfg n part.str lines pol.maxlen (lastEwFor st pol.encoding)
            part.ewCombine pol.encoding st.lastWordIsEw
          refoldWith cfg pol n parts ls
            { st with lastEw := le, lastWordIsEw := true, lastCharset := some pol.encoding,
                      want := false })) ∧
  -- 8
  (∀ (cfg : Cfg) (pol : Pol) (n : Nat) (c : LC) (ks : List Tok) (ds : List Defect)
      (a : List (String × AV)) (parts : List Item) (lines : List Str) (st : WState),
    let part := Tok.node c "bare-quoted-string" ks ds a
    lines ≠ [] → Plain pol st part → NoRoom pol lines part → ks.length + 2 < n →
    (∀ p ∈ ks, encodable pol.encoding (makeQuotedPairs p.str) = true) →
    refoldWith cfg pol (n + 2) (.t part :: parts) lines st =
      refoldWith cfg pol n parts
        (greedyW pol.maxlen ([[34]] ++ ks.map (fun p => makeQuotedPairs p.str) ++ [[34]]) lines) st) ∧
  -- 9
  (∀ (cfg : Cfg) (pol : Pol) (n : Nat) (c : LC) (ks : List Tok) (ds : List Defect)
      (a : List (String × AV)) (parts : List Item) (lines : List Str) (st : WState),
    let part := Tok.node c "comment" ks ds a
    lines ≠ [] → Plain pol st part → NoRoom pol lines part → part.asEw = true →
    refoldWith cfg pol (n + 2) (.t part :: parts) lines st =
      refoldWith cfg pol n
        (([VT [40] "ptext"] ++
            ks.map (fun p => if p.ty == "ptext" then VT (makeParenPairs p.str) "ptext" else p) ++
            [VT [41] "ptext"]).map .t ++ parts) lines st) ∧
  -- 10
  (∀ (cfg : Cfg) (pol : Pol) (n : Nat) (c : LC) (ty : String) (ks : List Tok) (ds : List Defect)
      (a : List (String × AV)) (parts : List Item) (lines : List Str) (st : WState),
    let part := Tok.node c ty ks ds a
    lines ≠ [] → ty ≠ "mime-parameters" → ty ≠ "bare-quoted-string" → ty ≠ "comment" →
    Plain pol st part → NoRoom pol lines part → part.asEw = false →
    refoldWith cfg pol (n + 2) (.t part :: parts) lines st =
      refoldWith cfg pol n (ks.map .t ++ [.endBlock] ++ parts) lines
        { st with blocked := st.blocked + 1 }) ∧
  (∀ (cfg : Cfg) (pol : Pol) (n : Nat) (parts : List Item) (lines : List Str) (st : WState),
    refoldWith cfg pol (n + 1) (.endBlock :: parts) lines st =
      refoldWith cfg pol n parts lines { st with blocked := st.blocked - 1 }) ∧
  -- 11
  (∀ (cfg : Cfg) (pol : Pol) (n : Nat) (c : TC) (s : Str) (ty : String) (ds : List Defect)
      (b : Bool) (parts : List Item) (lines : List Str) (st : WState),
    let part := Tok.term c s ty ds
    lines ≠ [] → ty ≠ "mime-parameters" → Plain pol st part →
    pol.maxlen < part.str.length + (lines.getLast?.getD []).length →
    (part.asEw = false ∨ st.blocked ≠ 0) → part.startsFws = .ok b →
    (part.synBreak = false ∨ pol.maxlen < part.str.length + 1 ∨ ((steal lines).1 = [] ∧ b = false)) →
    refoldWith cfg pol (n + 2) (.t part :: parts) lines st =
      refoldWith cfg pol n parts
        (if (steal lines).1 ≠ [] ∨ b = true then (steal lines).2 ++ [(steal lines).1 ++ part.str]
         else lines.dropLast ++ [(lines.getLast?.getD []) ++ part.str])
        { st with lastWordIsEw := st.lastWordIsEw && !hasNonWsp part.str }) ∧
  -- 12, fits
  (∀ (cfg : Cfg) (pol : Pol) (n : Nat) (c : TC) (s : Str) (ty : String) (ds : List Defect)
      (parts : List Item) (lines : List Str) (st : WState),
    let part := Tok.term c s ty ds
    lines ≠ [] → ty ≠ "mime-parameters" → part.asEw = false → st.blocked = 0 →
    (st.want = true ∨ wantOf part = true ∨ encodable pol.encoding part.str = false) →
    part.str.length + (lines.getLast?.getD []).length ≤ pol.maxlen →
    refoldWith cfg pol (n + 2) (.t part :: parts) lines st =
      refoldWith cfg pol n parts (lines.dropLast ++ [(lines.getLast?.getD []) ++ part.str])
        { st with lastEw := none, want := false,
                  lastWordIsEw := st.lastWordIsEw && !hasNonWsp part.str }) ∧
  -- 12, no room
  (∀ (cfg : Cfg) (pol : Pol) (n : Nat) (c : TC) (s : Str) (ty : String) (ds : List Defect)
      (b : Bool) (parts : List Item) (lines : List Str) (st : WState),
    let part := Tok.term c s ty ds
    lines ≠ [] → ty ≠ "mime-parameters" → part.asEw = false → st.blocked = 0 →
    (st.want = true ∨ wantOf part = true ∨ encodable pol.encoding part.str = false) →
    pol.maxlen < part.str.length + (lines.getLast?.getD []).length → part.startsFws = .ok b →
    refoldWith cfg pol (n + 2) (.t part :: parts) lines st =
      refoldWith cfg pol n parts
        (if (steal lines).1 ≠ [] ∨ b = true then (steal lines).2 ++ [(steal lines).1 ++ part.str]
         else lines.dropLast ++ [(lines.getLast?.getD []) ++ part.str])
        { st with lastEw := none, want := false,
                  lastWordIsEw := st.lastWordIsEw && !hasNonWsp part.str }) ∧
  -- 12, one run
  ((refoldWith cfgCaught polDefault8 20 runSepParts [S "To: x"] {}).toOption =
      some [S "To: xa@b", S " c,b"])

/-! ## One step of the loop -/

theorem step_plain (cfg : Cfg) (pol : Pol) (n : Nat) (part : Tok) (parts : List Item)
    (lines : List Str) (st : WState) (hty : part.ty ≠ "mime-parameters") (hp : Plain pol st part) :
    refoldWith cfg pol (n + 1) (.t part :: parts) lines st =
      tailPart cfg pol n part part.str parts lines st := by
  obtain ⟨hw, hwo, he⟩ := hp
  unfold wantOf at hwo
  have hty' : (part.ty == "mime-parameters") = false := by simpa using hty
  rw [refoldWith]
  have hst : { st with want := false } = st := by cases st; simp_all
  simp only [hty', hw, hwo, he, Bool.false_eq_true, ↓reduceIte, Bool.false_and, hst]

theorem step_blocked (cfg : Cfg) (pol : Pol) (n : Nat) (part : Tok) (parts : List Item)
    (lines : List Str) (st : WState) (hty : part.ty ≠ "mime-parameters") (hb : st.blocked ≠ 0)
    (he : encodable pol.encoding part.str = false) :
    refoldWith cfg pol (n + 1) (.t part :: parts) lines st =
      tailPart cfg pol n part part.str parts lines { st with want := true } := by
  have hty' : (part.ty == "mime-parameters") = false := by simpa using hty
  have hb' : (st.blocked == 0) = false := by simpa using hb
  rw [refoldWith]
  by_cases hu : undecodable part = true <;>
    simp only [hty', he, hb', hu, Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.true_and]

theorem tail_fit (cfg : Cfg) (pol : Pol) (n : Nat) (part : Tok) (parts : List Item)
    (lines : List Str) (st : WState) (hne : lines ≠ [])
    (hfit : part.str.length + (lines.getLast?.getD []).length ≤ pol.maxlen) :
    tailPart cfg pol (n + 1) part part.str parts lines st =
      refoldWith cfg pol n parts (lines.dropLast ++ [(lines.getLast?.getD []) ++ part.str])
        { st with lastWordIsEw := st.lastWordIsEw && !hasNonWsp part.str } := by
  unfold tailPart
  simp [lastLine_ok hne, setLast_ok hne, hfit, bind, Except.bind, pure, Except.pure]

theorem tail_newline (cfg : Cfg) (pol : Pol) (n : Nat) (part : Tok) (parts : List Item)
    (lines : List Str) (st : WState) (hne : lines ≠ [])
    (hlong : pol.maxlen < part.str.length + (lines.getLast?.getD []).length)
    (hsb : part.synBreak = true) (hown : part.str.length + 1 ≤ pol.maxlen)
    (hnl : (steal lines).1 ≠ [] ∨ part.startsFws = .ok true) :
    tailPart cfg pol (n + 1) part part.str parts lines st =
      refoldWith cfg pol n parts ((steal lines).2 ++ [(steal lines).1 ++ part.str])
        { st with lastEw := none,
                  lastWordIsEw := st.lastWordIsEw && !hasNonWsp ((steal lines).1 ++ part.str) } := by
  have h1 : ¬ (part.str.length + (lines.getLast?.getD []).length ≤ pol.maxlen) := by omega
  rcases hst : steal lines with ⟨nl, ls⟩
  rw [hst] at hnl
  unfold tailPart
  cases nl with
  | cons x nl =>
    simp [lastLine_ok hne, h1, hsb, hown, hst, newlineOr, bind, Except.bind, pure, Except.pure]
  | nil =>
    have hf : part.startsFws = .ok true := by simpa using hnl
    have := steal_nil hst; subst this
    simp [lastLine_ok hne, h1, hsb, hown, hst, newlineOr, hf, bind, Except.bind, pure, Except.pure]

theorem tail_fwsErr (cfg : Cfg) (pol : Pol) (n : Nat) (part : Tok) (parts : List Item)
    (lines : List Str) (st : WState) (hne : lines ≠ []) (e : FExc)
    (hlong : pol.maxlen < part.str.length + (lines.getLast?.getD []).length)
    (hsb : part.synBreak = true) (hown : part.str.length + 1 ≤ pol.maxlen)
    (hs : (steal lines).1 = []) (hf : part.startsFws = .error e) :
    tailPart cfg pol (n + 1) part part.str parts lines st = .error e := by
  have h1 : ¬ (part.str.length + (lines.getLast?.getD []).length ≤ pol.maxlen) := by omega
  rcases hst : steal lines with ⟨nl, ls⟩
  rw [hst] at hs
  simp only at hs
  subst hs
  unfold tailPart
  simp [lastLine_ok hne, h1, hsb, hown, hst, newlineOr, hf, bind, Except.bind, pure, Except.pure]

/-- What `tailPart` does past its own-line arm (:3022-3061), as in the model. -/
def tailRest (cfg : Cfg) (pol : Pol) (n : Nat) (part : Tok) (tstr : Str) (parts : List Item)
    (lines : List Str) (st : WState) : FPy (List Str) := do
  let maxlen := pol.maxlen
  match part with
  | .node _ ty ks _ _ =>
    if ty == "bare-quoted-string" then
      let mid := ks.map (pairsOf makeQuotedPairs)
      let lines ← refoldWithout pol maxlen n ([dq] ++ mid ++ [dq]) lines
      refoldWith cfg pol n parts lines st
    else
      let newparts := if ty == "comment" then
          [VT [40] "ptext"] ++ ks.map (fun p => if p.ty == "ptext" then pairsOf makeParenPairs p else p) ++
            [VT [41] "ptext"]
        else ks
      if !part.asEw then
        refoldWith cfg pol n (newparts.map .t ++ [.endBlock] ++ parts) lines
          { st with blocked := st.blocked + 1 }
      else refoldWith cfg pol n (newparts.map .t ++ parts) lines st
  | .term .. =>
    if part.asEw && st.blocked == 0 then
      refoldWith cfg pol n (.t part :: parts) lines { st with want := true }
    else
      let (nl, ls) := steal lines
      let lines ← if ← newlineOr part nl then pure (ls ++ [nl ++ tstr]) else addLast ls tstr
      refoldWith cfg pol n parts lines
        { st with lastWordIsEw := st.lastWordIsEw && !hasNonWsp tstr }

/-- With no room (`NoRoom`), `tailPart` goes past the own-line arm. -/
theorem tail_noroom (cfg : Cfg) (pol : Pol) (n : Nat) (part : Tok) (parts : List Item)
    (lines : List Str) (st : WState) (hne : lines ≠ []) (hNR : NoRoom pol lines part) :
    tailPart cfg pol (n + 1) part part.str parts lines st =
      tailRest cfg pol n part part.str parts lines st := by
  obtain ⟨hlong, hor⟩ := hNR
  have h1 : ¬ (part.str.length + (lines.getLast?.getD []).length ≤ pol.maxlen) := by omega
  unfold tailPart
  simp only [lastLine_ok hne, h1, ↓reduceIte, bind, Except.bind]
  rcases hor with h | h | ⟨hs, hf⟩
  · simp only [h, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rfl
  · have : ¬ (part.str.length + 1 ≤ pol.maxlen) := by omega
    simp only [this, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    rfl
  · rcases hst : steal lines with ⟨nl, ls⟩
    rw [hst] at hs
    subst hs
    unfold tailRest
    simp only [hst, newlineOr, List.isEmpty_nil, ↓reduceIte, hf, Bool.false_eq_true]
    split <;> rfl

/-! ## The encoding decision, :2929-2948 -/

/-- The charset :2936-2947 picks. -/
def charsetOf (pol : Pol) (part : Tok) : Str :=
  if encodable pol.encoding part.str then pol.encoding
  else if undecodable part then S "unknown-8bit" else S "utf-8"

/-- `want_encoding` after :2929-2947. -/
def wantFull (pol : Pol) (st : WState) (part : Tok) : Bool :=
  st.want || wantOf part || !encodable pol.encoding part.str

/-- The `if want_encoding and not wrap_as_ew_blocked:` arm, :2949-3003, as in the model. -/
def wantArm (cfg : Cfg) (pol : Pol) (n : Nat) (part : Tok) (charset : Str) (parts : List Item)
    (lines : List Str) (st : WState) : FPy (List Str) := do
  let tstr := part.str
  match part with
  | .node _ _ ks _ _ =>
    let st' := { st with want := false }
    if ks.any (fun x => !x.asEw) then
      let st' := { st' with lastEw := none }
      if part.synBreak then
        let enc ← foldCut cfg pol n part
        if !pol.linesep.isEmpty && !occursIn pol.linesep enc then
          let last ← lastLine lines
          let lines ← if enc.length + last.length > pol.maxlen then
              let (nl, ls) := steal lines
              pure (ls ++ [nl])
            else pure lines
          let lines ← addLast lines enc
          return ← refoldWith cfg pol n parts lines { st' with lastWordIsEw := false }
      refoldWith cfg pol n (ks.map .t ++ parts) lines st'
    else refoldWith cfg pol n (ks.map .t ++ parts) lines st'
  | .term .. =>
    if part.asEw then
      let lastEw := if st.lastEw.isSome && some charset != st.lastCharset &&
          (st.lastCharset == some (S "unknown-8bit") ||
            st.lastCharset == some (S "utf-8") && charset != S "us-ascii") then none
        else st.lastEw
      let (lines, le) ← foldAsEw cfg n tstr lines pol.maxlen lastEw part.ewCombine charset
        st.lastWordIsEw
      refoldWith cfg pol n parts lines
        { st with lastEw := le, lastWordIsEw := true, lastCharset := some charset, want := false }
    else tailPart cfg pol n part tstr parts lines { st with lastEw := none, want := false }

theorem refoldWith_step (cfg : Cfg) (pol : Pol) (n : Nat) (part : Tok) (parts : List Item)
    (lines : List Str) (st : WState) (hty : part.ty ≠ "mime-parameters") :
    refoldWith cfg pol (n + 1) (.t part :: parts) lines st =
      if wantFull pol st part && st.blocked == 0 then
        wantArm cfg pol n part (charsetOf pol part) parts lines st
      else tailPart cfg pol n part part.str parts lines { st with want := wantFull pol st part } := by
  have hty' : (part.ty == "mime-parameters") = false := by simpa using hty
  rw [refoldWith]
  unfold wantFull charsetOf wantOf
  by_cases he : encodable pol.encoding part.str = true <;>
    by_cases hu : undecodable part = true <;>
    by_cases hw : st.want = true <;>
    simp only [hty', he, hu, hw, ↓reduceIte, Bool.false_eq_true, Bool.true_or, Bool.or_true,
      Bool.not_true, Bool.not_false, Bool.or_false, Bool.false_or] <;>
    rfl

theorem encodable_dq (pol : Pol) : encodable pol.encoding [34] = true := by
  cases h : pol.utf8 <;> simp [Pol.encoding, h, encodable, S, isSurr]

theorem refoldWithSpec_proven : RefoldWithSpec := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- 0
  · intro cfg pol n part parts lines st hty
    have hty' : (part.ty == "mime-parameters") = true := by simpa using hty
    rw [refoldWith]
    simp only [hty', ↓reduceIte]
  -- 1
  · intro cfg pol n part parts lines st hne hty hp hfit
    show refoldWith cfg pol (n + 1 + 1) _ _ _ = _
    rw [step_plain cfg pol (n + 1) part parts lines st hty hp, tail_fit _ _ _ _ _ _ _ hne hfit]
  -- 2
  · intro cfg pol n part parts lines st hne hty hb he hfit
    show refoldWith cfg pol (n + 1 + 1) _ _ _ = _
    rw [step_blocked cfg pol (n + 1) part parts lines st hty hb he, tail_fit _ _ _ _ _ _ _ hne hfit]
  -- 3
  · intro cfg pol n c s ty ds parts lines st
    dsimp only
    intro hty hew hb he
    rw [refoldWith_step _ _ _ _ _ _ _ (by simpa [Tok.ty] using hty)]
    have hwf : wantFull pol st (Tok.term c s ty ds) = true := by simp [wantFull, he]
    have hcs : charsetOf pol (Tok.term c s ty ds) =
        (if undecodable (Tok.term c s ty ds) = true then S "unknown-8bit" else S "utf-8") := by
      simp [charsetOf, he]
    simp only [hwf, hb, beq_self_eq_true, Bool.and_self, ↓reduceIte, hcs]
    unfold wantArm lastEwFor
    simp only [hew, ↓reduceIte, hb]
  -- 3b
  · intro cfg pol n c s ty ds parts lines st
    dsimp only
    intro hty hew hb he hw
    rw [refoldWith_step _ _ _ _ _ _ _ (by simpa [Tok.ty] using hty)]
    have hwf : wantFull pol st (Tok.term c s ty ds) = true := by
      rcases hw with h | h <;> simp [wantFull, h]
    have hcs : charsetOf pol (Tok.term c s ty ds) = pol.encoding := by
      simp [charsetOf, he]
    simp only [hwf, hb, beq_self_eq_true, Bool.and_self, ↓reduceIte, hcs]
    unfold wantArm lastEwFor
    simp only [hew, ↓reduceIte, hb]
  -- 3b, two runs
  · exact ⟨by decide +kernel, by decide +kernel⟩
  -- 4
  · intro cfg pol n c ty ks ds a parts lines st enc
    dsimp only
    intro hne hty hb hw hany hsb hfc hls
    rw [refoldWith_step _ _ _ _ _ _ _ (by simpa [Tok.ty] using hty)]
    have hwf : wantFull pol st (Tok.node c ty ks ds a) = true := by
      rcases hw with h | h <;> simp [wantFull, h]
    have hls' : pol.linesep.isEmpty = false := by simpa using hls
    simp only [hwf, hb, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    unfold wantArm
    simp only [hany, hsb, ↓reduceIte, hfc, bind, Except.bind, hls', Bool.not_false, Bool.true_and]
    by_cases ho : occursIn pol.linesep enc = true
    · simp only [ho, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hb]
    · simp only [ho, Bool.not_false, ↓reduceIte, Bool.false_eq_true, lastLine_ok hne]
      by_cases hfit : pol.maxlen < enc.length + (lines.getLast?.getD []).length
      · rcases hst : steal lines with ⟨nl, ls⟩
        have hfit' : enc.length + (lines.getLast?.getD []).length > pol.maxlen := hfit
        simp only [hfit', ↓reduceIte, hst, pure, Except.pure, addLast,
          lastLine_ok (show ls ++ [nl] ≠ [] by simp), setLast_ok (show ls ++ [nl] ≠ [] by simp)]
        simp [hfit, hb, bind, Except.bind]
      · have hfit' : ¬ (enc.length + (lines.getLast?.getD []).length > pol.maxlen) := hfit
        simp only [hfit', ↓reduceIte, pure, Except.pure, addLast, lastLine_ok hne, setLast_ok hne]
        simp [hfit, hb, bind, Except.bind]
  -- 4, part.fold raising
  · intro cfg pol n c ty ks ds a parts lines st e
    dsimp only
    intro hty hb hw hany hsb hfc
    rw [refoldWith_step _ _ _ _ _ _ _ (by simpa [Tok.ty] using hty)]
    have hwf : wantFull pol st (Tok.node c ty ks ds a) = true := by
      rcases hw with h | h <;> simp [wantFull, h]
    simp only [hwf, hb, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    unfold wantArm
    simp only [hany, hsb, ↓reduceIte, hfc, bind, Except.bind]
  -- 5
  · intro cfg pol n c ty ks ds a parts lines st
    dsimp only
    intro hty hb hw hall
    rw [refoldWith_step _ _ _ _ _ _ _ (by simpa [Tok.ty] using hty)]
    have hwf : wantFull pol st (Tok.node c ty ks ds a) = true := by
      rcases hw with h | h <;> simp [wantFull, h]
    have hany : ks.any (fun x => !x.asEw) = false := by
      simp only [List.all_eq_true] at hall
      simp only [List.any_eq_false, Bool.not_eq_true']
      intro x hx; simpa using hall x hx
    simp only [hwf, hb, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    unfold wantArm
    simp only [hany, Bool.false_eq_true, ↓reduceIte, hb]
  -- 6
  · intro cfg pol n part parts lines st hne hty hp hlong hsb hown hnl
    show refoldWith cfg pol (n + 1 + 1) _ _ _ = _
    rw [step_plain cfg pol (n + 1) part parts lines st hty hp,
      tail_newline _ _ _ _ _ _ _ hne hlong hsb hown hnl]
  -- 6, the IndexError
  · intro cfg pol n part parts lines st e hne hty hp hlong hsb hown hs hf
    show refoldWith cfg pol (n + 1 + 1) _ _ _ = _
    rw [step_plain cfg pol (n + 1) part parts lines st hty hp,
      tail_fwsErr _ _ _ _ _ _ _ hne e hlong hsb hown hs hf]
  -- 7
  · intro cfg pol n c s ty ds parts lines st
    dsimp only
    intro hne hty hp hNR hew hb
    show refoldWith cfg pol (n + 1 + 1 + 1) _ _ _ = _
    rw [step_plain cfg pol (n + 1 + 1) _ parts lines st (by simpa [Tok.ty] using hty) hp,
      tail_noroom _ _ _ _ _ _ _ hne hNR]
    obtain ⟨hw, hwo, he⟩ := hp
    unfold tailRest
    simp only [hew, hb, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    rw [refoldWith_step _ _ _ _ _ _ _ (by simpa [Tok.ty] using hty)]
    have hcs : charsetOf pol (Tok.term c s ty ds) = pol.encoding := by
      simp [charsetOf, he]
    simp only [wantFull, Bool.true_or, hb, beq_self_eq_true, Bool.and_self, ↓reduceIte, hcs]
    unfold wantArm lastEwFor
    simp only [hew, ↓reduceIte, hb]
  -- 8
  · intro cfg pol n c ks ds a parts lines st
    dsimp only
    intro hne hp hNR hn hks
    show refoldWith cfg pol (n + 1 + 1) _ _ _ = _
    rw [step_plain cfg pol (n + 1) _ parts lines st (by simp [Tok.ty]) hp,
      tail_noroom _ _ _ _ _ _ _ hne hNR]
    unfold tailRest
    have hrw := refoldWithoutSpec_proven.1 pol pol.maxlen n
      ([dq] ++ ks.map (pairsOf makeQuotedPairs) ++ [dq]) lines hne (by simp; omega)
      (by
        intro p hp
        simp only [List.mem_append, List.mem_map, List.mem_singleton] at hp
        rcases hp with (h | ⟨q, _, rfl⟩) | h
        · subst h; exact ⟨_, _, _, rfl, by decide⟩
        · exact ⟨_, _, _, rfl, by decide⟩
        · subst h; exact ⟨_, _, _, rfl, by decide⟩)
      (by
        intro p hp
        simp only [List.mem_append, List.mem_map, List.mem_singleton] at hp
        rcases hp with (h | ⟨q, hq, rfl⟩) | h
        · subst h; exact Or.inl (encodable_dq pol)
        · exact Or.inl (hks q hq)
        · subst h; exact Or.inl (encodable_dq pol))
    simp only [Tok.ty, beq_self_eq_true, ↓reduceIte, hrw, bind, Except.bind]
    congr 2
    simp [dq, pairsOf, VT, Tok.str, Function.comp_def]
  -- 9
  · intro cfg pol n c ks ds a parts lines st
    dsimp only
    intro hne hp hNR hew
    show refoldWith cfg pol (n + 1 + 1) _ _ _ = _
    rw [step_plain cfg pol (n + 1) _ parts lines st (by simp [Tok.ty]) hp,
      tail_noroom _ _ _ _ _ _ _ hne hNR]
    unfold tailRest
    simp [hew, pairsOf]
  -- 10
  · intro cfg pol n c ty ks ds a parts lines st
    dsimp only
    intro hne hty hbq hcm hp hNR hew
    show refoldWith cfg pol (n + 1 + 1) _ _ _ = _
    rw [step_plain cfg pol (n + 1) _ parts lines st (by simpa [Tok.ty] using hty) hp,
      tail_noroom _ _ _ _ _ _ _ hne hNR]
    unfold tailRest
    simp [hew, hbq, hcm]
  -- 10b
  · intro cfg pol n parts lines st
    rw [refoldWith]
  -- 11
  · intro cfg pol n c s ty ds b parts lines st
    dsimp only
    intro hne hty hp hlong hor hf hno
    have hNR : NoRoom pol lines (Tok.term c s ty ds) := by
      refine ⟨hlong, ?_⟩
      rcases hno with h | h | ⟨h1, h2⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · subst h2; exact Or.inr (Or.inr ⟨h1, hf⟩)
    show refoldWith cfg pol (n + 1 + 1) _ _ _ = _
    rw [step_plain cfg pol (n + 1) _ parts lines st (by simpa [Tok.ty] using hty) hp,
      tail_noroom _ _ _ _ _ _ _ hne hNR]
    unfold tailRest
    have hnb : ((Tok.term c s ty ds).asEw && st.blocked == 0) = false := by
      rcases hor with h | h <;> simp [h]
    simp only [hnb, Bool.false_eq_true, ↓reduceIte]
    rcases hst : steal lines with ⟨nl, ls⟩
    cases nl with
    | nil =>
      have := steal_nil hst; subst this
      cases b <;>
        simp [newlineOr, hf, bind, Except.bind, addLast, lastLine_ok hne, setLast_ok hne, pure,
          Except.pure]
    | cons x nl =>
      simp [newlineOr, bind, Except.bind, pure, Except.pure]
  -- 12, fits
  · intro cfg pol n c s ty ds parts lines st
    dsimp only
    intro hne hty hew hb hw hfit
    show refoldWith cfg pol (n + 1 + 1) _ _ _ = _
    rw [refoldWith_step _ _ _ _ _ _ _ (by simpa [Tok.ty] using hty)]
    have hwf : wantFull pol st (Tok.term c s ty ds) = true := by
      rcases hw with h | h | h <;> simp [wantFull, h]
    simp only [hwf, hb, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    unfold wantArm
    simp only [hew, Bool.false_eq_true, ↓reduceIte]
    rw [tail_fit _ _ _ _ _ _ _ hne hfit]
    cases st; simp only at hb; subst hb; rfl
  -- 12, no room
  · intro cfg pol n c s ty ds b parts lines st
    dsimp only
    intro hne hty hew hb hw hlong hf
    show refoldWith cfg pol (n + 1 + 1) _ _ _ = _
    rw [refoldWith_step _ _ _ _ _ _ _ (by simpa [Tok.ty] using hty)]
    have hwf : wantFull pol st (Tok.term c s ty ds) = true := by
      rcases hw with h | h | h <;> simp [wantFull, h]
    simp only [hwf, hb, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    unfold wantArm
    simp only [hew, Bool.false_eq_true, ↓reduceIte]
    have hsb : (Tok.term c s ty ds).synBreak = false := by
      simpa [Tok.asEw, Tok.synBreak] using hew
    have hNR : NoRoom pol lines (Tok.term c s ty ds) := ⟨hlong, Or.inl hsb⟩
    rw [tail_noroom _ _ _ _ _ _ _ hne hNR]
    unfold tailRest
    simp only [hew, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rcases hst : steal lines with ⟨nl, ls⟩
    cases nl with
    | nil =>
      have := steal_nil hst; subst this
      cases b <;>
        simp [newlineOr, hf, bind, Except.bind, addLast, lastLine_ok hne, setLast_ok hne, pure,
          Except.pure] <;> (cases st; simp only at hb; subst hb; rfl)
    | cons x nl =>
      simp [newlineOr, bind, Except.bind, pure, Except.pure] <;>
        (cases st; simp only at hb; subst hb; rfl)
  -- 12, one run
  · decide +kernel

/-! ## The comment branch: a comment's parentheses are written as encoded words -/

/-- What may follow an encoded word: the end, a blank, CR, LF or a special. -/
def ewTailOk : Str → Bool
  | [] => true
  | c :: _ => isWsp c || c == 10 || c == 13 || isSpecial c

/-- Scanning left to right, every encoded word `=?charset?e?text?=` is followed by `ewTailOk`
(fuel: one step per character). -/
def ewSepOkF : Nat → Str → Bool
  | 0, _ => true
  | _ + 1, [] => true
  | f + 1, 61 :: 63 :: rest =>
    match rest.dropWhile (· != 63) with
    | 63 :: _ :: 63 :: r2 =>
      match r2.dropWhile (· != 63) with
      | 63 :: 61 :: r4 => ewTailOk r4 && ewSepOkF f r4
      | _ => ewSepOkF f (63 :: rest)
    | _ => ewSepOkF f (63 :: rest)
  | f + 1, _ :: rest => ewSepOkF f rest

def ewSepOk (s : Str) : Bool := ewSepOkF (s.length + 1) s

/-- For every address-header value and header name with no CR, LF or `?` (so every encoded word
in the output is one the folder wrote), every `_ew.decode` raising nothing `get_encoded_word`
does not catch and every policy, every encoded word in the folded header is followed by a blank,
a line break, a special or the end, never by other text. RFC 2047 section 5 (3): an encoded word
in a phrase "MUST be separated from any adjacent 'word', 'text' or 'special' by
'linear-white-space'" (this asks less: specials may follow); CPython's own parser reports text
right after an encoded word as the defect "missing trailing whitespace after encoded-word". -/
def FoldEwSeparated : Prop :=
  ∀ (cfg : Cfg) (pol : Pol) (n fuel : Nat) (name v out : Str),
    DecSafe cfg → noCrLf v = true → noCrLf name = true → v.all (· != 63) = true →
    name.all (· != 63) = true → foldAddrStr cfg pol n fuel name v = some out → ewSepOk out = true

/-- `B (cc cc cc cc cc cc cc cc) <a@b>`: a comment in a display name. -/
def vCommentDn : Str := S "B (cc cc cc cc cc cc cc cc) <a@b>"

/-- `email.policy.default.clone(max_line_length=25)`. -/
def polDefault25 : Pol := { mll := 25, utf8 := false, linesep := [10] }

/-- The comment does not fit after `To: B `, so `_refold_with_ew` replaces it with `(`, its
parts and `)` as `ptext` terminals (:3036-3042); `(` and `)` are specials, so each wants encoding
(:2931-2932) and is written by `_fold_as_ew` as `=?utf-8?q?=28?=` and `=?utf-8?q?=29?=`, and the
plain `cc` after the first goes right after it. Checked on 3.15.2:
`HeaderRegistry()('To', v).fold(policy=policy.default.clone(max_line_length=25))`. -/
theorem fold_commentDn :
    foldAddrStr cfgCaught polDefault25 400 2000 (S "To") vCommentDn =
      some (S "To: B =?utf-8?q?=28?=cc\n cc cc cc cc cc cc cc\n =?utf-8?q?=29?= <a@b>\n") := by
  decide +kernel

theorem foldEwSeparated_refuted : ¬ FoldEwSeparated := by
  intro h
  have := h cfgCaught polDefault25 400 2000 (S "To") vCommentDn _ cfgCaught_safe (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) fold_commentDn
  exact absurd this (by decide +kernel)

end PyLean.TextLibs.Email

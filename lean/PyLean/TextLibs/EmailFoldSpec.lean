import PyLean.TextLibs.EmailFoldProps

/-!
Per-function properties of header folding (Lib/email/_header_value_parser.py:2836-3141,
CPython 3.15.2): `_steal_trailing_WSP_if_exists` on every list of lines, `_refold_without_ew` on
every branch of its loop, and RFC 2047's non-empty encoded text for what `_fold_as_ew` writes.
-/

namespace PyLean.TextLibs.Email

open PyLean.UnicodeObj

/-! ## `_steal_trailing_WSP_if_exists`, :2836-2844 -/

/-- For every list of lines: when the last line ends in a space or tab `c`, the function returns
`c` and removes it from that line, dropping the line if nothing is left of it (gh-142006);
otherwise (no lines, an empty last line, or another last character) it returns `''` and leaves
the lines alone. The name and the gh-142006 comment are the promise. -/
def StealSpec : Prop :=
  ∀ lines : List Str,
    ((∀ l c, lines.getLast? = some (l ++ [c]) → isWsp c = true →
        steal lines = ([c], if l = [] then lines.dropLast else lines.dropLast ++ [l])) ∧
     ((∀ l c, lines.getLast? = some (l ++ [c]) → isWsp c = false) → steal lines = ([], lines)))

theorem stealSpec_proven : StealSpec := by
  intro lines
  refine ⟨fun l c hl hc => ?_, fun h => ?_⟩
  · simp only [steal, hl, List.getLast?_append, List.getLast?_singleton, Option.some_or, hc,
      ↓reduceIte, List.dropLast_concat, List.isEmpty_iff]
  · unfold steal
    cases hL : lines.getLast? with
    | none => rfl
    | some l =>
      cases hl : l.getLast? with
      | none => simp [hl]
      | some c =>
        have hne : l ≠ [] := by rintro rfl; simp at hl
        have e : l = l.dropLast ++ [c] := by
          have h1 := List.dropLast_concat_getLast hne
          rw [List.getLast?_eq_getLast hne] at hl
          simp only [Option.some.injEq] at hl
          rw [hl] at h1
          exact h1.symm
        have hc := h l.dropLast c (by rw [← e]; exact hL)
        simp [hl, hc]

/-! ## `_refold_without_ew`, :2858-2903 -/

/-- Greedy filling of lines by whole words, the folding `_refold_without_ew` promises for a list
of `ValueTerminal`s (the list `_refold_with_ew` hands it for a quoted string, :3028-3033): a word
that fits goes on the current line; one that does not starts a new line with the whitespace
stolen from the end of the current line, or, when there is none to steal, is written on the
current line anyway (a fold must start with whitespace). -/
def greedyW (maxlen : Nat) : List Str → List Str → List Str
  | [], lines => lines
  | t :: ts, lines =>
    let last := lines.getLast?.getD []
    if t.length + last.length ≤ maxlen then greedyW maxlen ts (lines.dropLast ++ [last ++ t])
    else match steal lines with
      | ([], _) => greedyW maxlen ts (lines.dropLast ++ [last ++ t])
      | (w, ls) => greedyW maxlen ts (ls ++ [w ++ t])

/-- A `ValueTerminal` other than a list separator. -/
def IsValTerm (p : Tok) : Prop := ∃ s ty ds, p = .term .val s ty ds ∧ ty ≠ "list-separator"

/-- `_refold_without_ew(parts, lines, maxlen, encoding, policy=policy)` with `lines` not empty
(it starts as `['']`, :2851) and fuel beyond the number of parts:
* for `ValueTerminal`s whose text encodes in the policy's encoding, or which carry an
  `UndecodableBytesDefect` (passed through, :2865-2869), it fills lines greedily (`greedyW`): the
  fits-and-append arm (:2878-2880), the own-line arm (:2885-2890) and the give-up arm
  (:2896-2902) agree for a terminal, which cannot be unpacked;
* a part whose text does not encode in `us-ascii` under `utf8=False` and has no such defect
  raises `HeaderWriteError("Non-ASCII <token_type> '<part>' is invalid under current policy
  setting (utf8=False)")` (:2873-2877), before anything is written;
* under `utf8=True` the `UnicodeEncodeError` of `tstr.encode('utf-8')` is re-raised (:2870-2872);
* a token list that fits on no line of its own (or is no major syntactic break) is replaced by
  its elements (:2891-2895), and one that fits on a new line after stolen whitespace goes
  there (:2886-2890);
* a major syntactic break that does not fit but fits on a line by itself, with no blank to steal,
  goes on a new line when it starts with folding white space (`or part.startswith_fws()`, :2887),
  and `startswith_fws`'s `IndexError` (an empty token list, :157-158) propagates; a token list
  that does not start with folding white space falls through to the unpack (:2891-2895): it is
  replaced by its elements, not put on a new line;
* a terminal that does not fit goes on a new line after the stolen blank, or on a new line by
  itself when it starts with folding white space, and is appended to the current line only when
  neither holds (:2884-2890 and the give-up arm :2896-2902, `or part.startswith_fws()` at :2899).
  The two arms agree on a terminal, so one statement covers both.
* (8) every part that fits on the current line, whatever its kind (a token list, a
  `WhiteSpaceTerminal`, a `ValueTerminal`), and whose text encodes in the policy's encoding or
  which carries an `UndecodableBytesDefect`, is appended to the current line as `str(part)`
  (:2878-2880), and the loop goes on with the remaining parts: it is not unpacked, and not
  written on a new line. -/
def RefoldWithoutSpec : Prop :=
  (∀ (pol : Pol) (maxlen fuel : Nat) (ps : List Tok) (lines : List Str),
    lines ≠ [] → ps.length < fuel → (∀ p ∈ ps, IsValTerm p) →
    (∀ p ∈ ps, encodable pol.encoding p.str = true ∨ undecodable p = true) →
    refoldWithout pol maxlen fuel ps lines = .ok (greedyW maxlen (ps.map Tok.str) lines)) ∧
  (∀ (pol : Pol) (maxlen n : Nat) (part : Tok) (parts : List Tok) (lines : List Str),
    pol.utf8 = false → encodable pol.encoding part.str = false → undecodable part = false →
    refoldWithout pol maxlen (n + 1) (part :: parts) lines = .error (nonAsciiErr part)) ∧
  (∀ (pol : Pol) (maxlen n : Nat) (part : Tok) (parts : List Tok) (lines : List Str),
    pol.utf8 = true → encodable pol.encoding part.str = false → undecodable part = false →
    ∃ m, refoldWithout pol maxlen (n + 1) (part :: parts) lines = .error (.uee m)) ∧
  (∀ (pol : Pol) (maxlen n : Nat) (c : LC) (ty : String) (ks : List Tok) (ds : List Defect)
      (a : List (String × AV)) (parts : List Tok) (lines : List Str),
    let part := Tok.node c ty ks ds a
    lines ≠ [] → encodable pol.encoding part.str = true →
    maxlen < part.str.length + (lines.getLast?.getD []).length →
    (part.synBreak = false ∨ maxlen < part.str.length + 1) →
    refoldWithout pol maxlen (n + 1) (part :: parts) lines = refoldWithout pol maxlen n (ks ++ parts) lines) ∧
  (∀ (pol : Pol) (maxlen n : Nat) (part : Tok) (parts : List Tok) (lines : List Str) (w : Str)
      (ls : List Str),
    lines ≠ [] → encodable pol.encoding part.str = true →
    maxlen < part.str.length + (lines.getLast?.getD []).length →
    part.synBreak = true → part.str.length + 1 ≤ maxlen → steal lines = (w, ls) → w ≠ [] →
    refoldWithout pol maxlen (n + 1) (part :: parts) lines =
      refoldWithout pol maxlen n parts (ls ++ [w ++ part.str])) ∧
  (∀ (pol : Pol) (maxlen n : Nat) (part : Tok) (parts : List Tok) (lines : List Str),
    lines ≠ [] → encodable pol.encoding part.str = true →
    maxlen < part.str.length + (lines.getLast?.getD []).length →
    part.synBreak = true → part.str.length + 1 ≤ maxlen → (steal lines).1 = [] →
    (part.startsFws = .ok true →
      refoldWithout pol maxlen (n + 1) (part :: parts) lines =
        refoldWithout pol maxlen n parts (lines ++ [part.str])) ∧
    (∀ e, part.startsFws = .error e →
      refoldWithout pol maxlen (n + 1) (part :: parts) lines = .error e) ∧
    (∀ c ty ks ds a, part = Tok.node c ty ks ds a → part.startsFws = .ok false →
      refoldWithout pol maxlen (n + 1) (part :: parts) lines =
        refoldWithout pol maxlen n (ks ++ parts) lines)) ∧
  (∀ (pol : Pol) (maxlen n : Nat) (c : TC) (s : Str) (ty : String) (ds : List Defect) (b : Bool)
      (parts : List Tok) (lines : List Str),
    let part := Tok.term c s ty ds
    lines ≠ [] → encodable pol.encoding part.str = true →
    maxlen < part.str.length + (lines.getLast?.getD []).length → part.startsFws = .ok b →
    refoldWithout pol maxlen (n + 1) (part :: parts) lines =
      refoldWithout pol maxlen n parts
        (if (steal lines).1 ≠ [] ∨ b = true then (steal lines).2 ++ [(steal lines).1 ++ part.str]
         else lines.dropLast ++ [(lines.getLast?.getD []) ++ part.str])) ∧
  -- 8
  (∀ (pol : Pol) (maxlen n : Nat) (part : Tok) (parts : List Tok) (lines : List Str),
    lines ≠ [] → (encodable pol.encoding part.str = true ∨ undecodable part = true) →
    part.str.length + (lines.getLast?.getD []).length ≤ maxlen →
    refoldWithout pol maxlen (n + 1) (part :: parts) lines =
      refoldWithout pol maxlen n parts (lines.dropLast ++ [(lines.getLast?.getD []) ++ part.str]))

theorem lastLine_ok {lines : List Str} (h : lines ≠ []) :
    lastLine lines = .ok (lines.getLast?.getD []) := by
  cases hl : lines.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.mp hl) h
  | some l => simp [lastLine, hl]; rfl

theorem setLast_ok {lines : List Str} (h : lines ≠ []) (l : Str) :
    setLast lines l = .ok (lines.dropLast ++ [l]) := by
  simp [setLast, List.isEmpty_iff, h]; rfl

theorem steal_nil {lines : List Str} {ls : List Str} (h : steal lines = ([], ls)) : ls = lines := by
  unfold steal at h
  split at h
  · split at h
    · split at h
      · simp at h
      · simp at h; exact h.symm
    · simp at h; exact h.symm
  · simp at h; exact h.symm

theorem encodeUtf8_err (s : Str) : ∀ (cs : Str) (f i : Nat), cs.length < f → cs.any isSurr = true →
    ∃ m, encodeUtf8.go false s f i cs = .error (.uee m)
  | [], _, _, _, h => by simp at h
  | c :: cs, f + 1, i, hf, h => by
    unfold encodeUtf8.go
    by_cases hc : isSurr c = true
    · simp only [hc, ↓reduceIte, Bool.false_eq_true]
      exact ⟨_, rfl⟩
    · have hcs : cs.any isSurr = true := by simp_all
      obtain ⟨m, hm⟩ := encodeUtf8_err s cs f (i + 1) (by simp at hf; omega) hcs
      simp only [hc, Bool.false_eq_true, ↓reduceIte, hm]
      exact ⟨m, rfl⟩
  | _ :: _, 0, _, hf, _ => by simp at hf

theorem encodable_utf8_false {s : Str} (h : encodable (S "utf-8") s = false) :
    s.any isSurr = true := by
  simp only [encodable, show (S "utf-8" == S "utf-8") = true from rfl, ↓reduceIte,
    Bool.not_eq_false'] at h
  exact h

theorem refoldWithoutSpec_proven : RefoldWithoutSpec := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro pol maxlen fuel ps
    induction ps generalizing fuel with
    | nil =>
      intro lines _ hf _ _
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
      rfl
    | cons p ps ih =>
      intro lines hne hf hv he
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
      obtain ⟨s, ty, ds, rfl, hty⟩ := hv p (by simp)
      have hv' : ∀ q ∈ ps, IsValTerm q := fun q hq => hv q (by simp [hq])
      have he' : ∀ q ∈ ps, encodable pol.encoding q.str = true ∨ undecodable q = true :=
        fun q hq => he q (by simp [hq])
      have hf' : ps.length < f := by simp at hf; omega
      have hce : checkEncode pol (.term .val s ty ds) s = .ok () := by
        rcases he (.term .val s ty ds) (by simp) with h | h
        · simp only [Tok.str] at h
          simp only [checkEncode, h, ↓reduceIte]; rfl
        · simp only [checkEncode, h, Bool.true_or, ↓reduceIte]
          split <;> rfl
      have hsb : (Tok.term .val s ty ds).synBreak = true := by
        simp [Tok.synBreak, hty]
      have hsf : (Tok.term .val s ty ds).startsFws = .ok false := rfl
      simp only [List.map_cons, Tok.str] at hce ⊢
      unfold refoldWithout
      simp only [Tok.str, hce, lastLine_ok hne, bind, Except.bind, pure, Except.pure]
      by_cases hfit : s.length + (lines.getLast?.getD []).length ≤ maxlen
      · simp only [hfit, ↓reduceIte, setLast_ok hne, greedyW]
        exact ih f _ (by simp) hf' hv' he'
      · simp only [hfit, ↓reduceIte, greedyW, hsb, Bool.true_and]
        cases hst : steal lines with
        | mk w ls =>
        cases w with
        | nil =>
          have := steal_nil hst; subst this
          simp only [newlineOr, List.isEmpty_nil, ↓reduceIte, hsf, addLast, lastLine_ok hne,
            setLast_ok hne, Bool.false_eq_true]
          split <;> exact ih f _ (by simp) hf' hv' he'
        | cons c w =>
          simp only [newlineOr, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
          split <;> exact ih f _ (by simp) hf' hv' he'
  · intro pol maxlen n part parts lines hu he hd
    unfold refoldWithout
    simp [checkEncode, he, hd, hu, bind, Except.bind]; rfl
  · intro pol maxlen n part parts lines hu he hd
    have henc : pol.encoding = S "utf-8" := by simp [Pol.encoding, hu]
    rw [henc] at he
    obtain ⟨m, hm⟩ := encodeUtf8_err part.str part.str (part.str.length + 1) 0 (by omega)
      (encodable_utf8_false he)
    refine ⟨m, ?_⟩
    unfold refoldWithout
    simp only [checkEncode, henc, he, hd, hu, Bool.false_eq_true, ↓reduceIte, encodeUtf8, hm,
      bind, Except.bind]
  · intro pol maxlen n c ty ks ds a parts lines part hne he hlong hno
    conv => lhs; unfold refoldWithout
    have hce : checkEncode pol part part.str = .ok () := by simp [checkEncode, he]; rfl
    simp only [part] at hce hlong hno ⊢
    simp only [hce, lastLine_ok hne, bind, Except.bind, pure, Except.pure]
    have h1 : ¬ ((Tok.node c ty ks ds a).str.length + (lines.getLast?.getD []).length ≤ maxlen) := by
      omega
    rcases hno with h | h
    · simp [h1, h]
    · have h2 : ¬ ((Tok.node c ty ks ds a).str.length + 1 ≤ maxlen) := by omega
      simp [h1, h2]
  · intro pol maxlen n part parts lines w ls hne he hlong hsb hown hst hw
    conv => lhs; unfold refoldWithout
    have hce : checkEncode pol part part.str = .ok () := by simp [checkEncode, he]; rfl
    have h1 : ¬ (part.str.length + (lines.getLast?.getD []).length ≤ maxlen) := by omega
    cases w with
    | nil => exact absurd rfl hw
    | cons c w =>
      simp [hce, lastLine_ok hne, bind, Except.bind, pure, Except.pure, h1, hsb, hown, hst,
        newlineOr]
  · intro pol maxlen n part parts lines hne he hlong hsb hown hs
    have hce : checkEncode pol part part.str = .ok () := by simp [checkEncode, he]; rfl
    have h1 : ¬ (part.str.length + (lines.getLast?.getD []).length ≤ maxlen) := by omega
    have hst : steal lines = ([], lines) := by
      rcases h : steal lines with ⟨w, ls⟩
      rw [h] at hs; simp only at hs; subst hs; rw [steal_nil h]
    refine ⟨fun hf => ?_, fun e hf => ?_, fun c ty ks ds a hp hf => ?_⟩
    · conv => lhs; unfold refoldWithout
      simp [hce, lastLine_ok hne, bind, Except.bind, pure, Except.pure, h1, hsb, hown, hst,
        newlineOr, hf]
    · conv => lhs; unfold refoldWithout
      simp [hce, lastLine_ok hne, bind, Except.bind, pure, Except.pure, h1, hsb, hown, hst,
        newlineOr, hf]
    · subst hp
      conv => lhs; unfold refoldWithout
      simp [hce, lastLine_ok hne, bind, Except.bind, pure, Except.pure, h1, hsb, hown, hst,
        newlineOr, hf]
  · intro pol maxlen n c s ty ds b parts lines part hne he hlong hf
    have hce : checkEncode pol part part.str = .ok () := by simp [checkEncode, he]; rfl
    have h1 : ¬ (part.str.length + (lines.getLast?.getD []).length ≤ maxlen) := by omega
    simp only [part] at hce h1 hf ⊢
    conv => lhs; unfold refoldWithout
    rcases hst : steal lines with ⟨w, ls⟩
    cases w with
    | nil =>
      have := steal_nil hst; subst this
      cases b <;>
        simp [hce, lastLine_ok hne, bind, Except.bind, pure, Except.pure, h1, hst, newlineOr, hf,
          addLast, setLast_ok hne] <;> split <;> simp_all
    | cons x w =>
      simp [hce, lastLine_ok hne, bind, Except.bind, pure, Except.pure, h1, hst, newlineOr] <;>
        split <;> simp_all
  -- 8
  · intro pol maxlen n part parts lines hne he hfit
    have hce : checkEncode pol part part.str = .ok () := by
      rcases he with h | h
      · simp only [checkEncode, h, ↓reduceIte]; rfl
      · simp only [checkEncode, h, Bool.true_or, ↓reduceIte]
        split <;> rfl
    conv => lhs; unfold refoldWithout
    simp only [hce, lastLine_ok hne, bind, Except.bind, pure, Except.pure, hfit, ↓reduceIte,
      setLast_ok hne]

/-! ## `_fold_as_ew`: no empty encoded word -/

/-- `BaseHeader.fold` of an unstructured header (`get_unstructured`, the `value_parser` of
`UnstructuredHeader`, headerregistry.py:279-280) with value `v`. -/
def foldUnstr (cfg : Cfg) (pol : Pol) (n fuel : Nat) (name v : Str) : Option Str :=
  match getUnstructured cfg n v with
  | .ok t =>
    match headerFold cfg pol fuel name t with
    | .ok s => some s
    | .error _ => none
  | .error _ => none

/-- For every unstructured header value and header name with no CR, LF or `?` (so every encoded
word in the output is one the folder made), every `_ew.decode` that raises nothing
`get_encoded_word` does not catch and every policy, no encoded word in the folded header has empty
encoded text: RFC 2047 section 2, `encoded-text = 1*<Any printable ASCII character other than "?"
or SPACE>`; `BaseHeader.fold` promises non-ASCII text "CTE encoded using charset utf-8"
(headerregistry.py:233-234). -/
def FoldEwNonEmpty : Prop :=
  ∀ (cfg : Cfg) (pol : Pol) (n fuel : Nat) (name v out : Str),
    DecSafe cfg → noCrLf v = true → noCrLf name = true → v.all (· != 63) = true →
    name.all (· != 63) = true → foldUnstr cfg pol n fuel name v = some out →
    occursIn (S "?q??=") out = false ∧ occursIn (S "?b??=") out = false

/-- `'a' * 51 + ' é b'`. -/
def vEmptyEw : Str := List.replicate 51 97 ++ [32, 0xE9, 32, 98]

/-- `Subject: ` and the 51 `a`s and the space leave 17 columns; `_fold_as_ew` takes `text_space`
= 17 - 12 = 5 characters (`é`), whose encoded word `=?utf-8?q?=C3=A9?=` is 18 long, so the shrink
loop (:3128-3133) cuts `é` and writes `_ew.encode('')`, `=?utf-8?q??=`, then starts a new line for
`é` (:3137-3139). -/
theorem fold_emptyEw :
    foldUnstr cfgCaught polDefault 200 400 (S "Subject") vEmptyEw =
      some (S "Subject: " ++ List.replicate 51 97 ++ S " =?utf-8?q??=\n =?utf-8?q?=C3=A9?= b\n") := by
  decide +kernel

theorem foldEwNonEmpty_refuted : ¬ FoldEwNonEmpty := by
  intro h
  have := (h cfgCaught polDefault 200 400 (S "Subject") vEmptyEw _ cfgCaught_safe (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) fold_emptyEw).1
  exact absurd this (by decide +kernel)

/-! ## `_refold_parse_tree`: `max_line_length or sys.maxsize` and `utf8` -/

/-- `email.policy.SMTPUTF8.clone(max_line_length=None)`. -/
def polUtf8None : Pol := { mll := 0, utf8 := true, linesep := [13, 10] }

/-- The bare-LF fold again, with a non-ASCII local part under `utf8=True` and no line length
limit: `To: é@=?utf-8?q?b=0A?=` folds to `To: é@b\n\r\n`. The addr-spec is written by
`_refold_without_ew` with `encoding = 'utf-8'` (:2850; with `us-ascii` it would re-raise the
`UnicodeEncodeError`, :2870-2872) and `maxlen = sys.maxsize` (:2849; with `0` the encoded mailbox
would raise "max_line_length is too small to fit an encoded word"). -/
theorem fold_bareLf_utf8None :
    foldAddrStr cfgNl polUtf8None 200 400 (S "To") ([0xE9] ++ S "@=?utf-8?q?b=0A?=") =
      some (S "To: " ++ [0xE9] ++ S "@b\n\r\n") := by
  decide +kernel

theorem foldNoBareNewline_refuted' : ¬ FoldNoBareNewline := by
  intro h
  have := h cfgNl polUtf8None 200 400 (S "To") ([0xE9] ++ S "@=?utf-8?q?b=0A?=") _ cfgNl_safe
    (Or.inr rfl) (by decide +kernel) (by decide +kernel) fold_bareLf_utf8None
  exact absurd this (by decide +kernel)

end PyLean.TextLibs.Email

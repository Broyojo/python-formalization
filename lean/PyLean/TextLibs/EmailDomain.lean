import PyLean.TextLibs.EmailWords

/-!
`get_domain_literal` (:1609-1646) with `_check_for_early_dl_end` (:1601-1607), and `get_domain`
(:1648-1684) of `Lib/email/_header_value_parser.py` (CPython 3.15.2) against their grammar.
-/

namespace PyLean.TextLibs.Email

open PyLean.UnicodeObj

/-! ## `get_dtext` on a plain run -/

/-- The brackets, `get_dtext`'s end characters (:1593). -/
def isBracket (c : Nat) : Bool := c == 91 || c == 93

/-- A run `get_dtext` takes whole and unchanged: no space or tab (`_wsp_splitter`), no bracket,
no backslash (quoted pairs are `get_dtext`'s own business: `textlibs-email-dtext-qp-defect`). -/
def DtextRun (d : Str) : Prop := ∀ c ∈ d, isWsp c = false ∧ isBracket c = false ∧ c ≠ 92

theorem ptextLoop_plain (endc : Nat → Bool) :
    ∀ (d : Str) (Y acc : Str), (∀ c ∈ d, c ≠ 92 ∧ endc c = false) →
      ptextLoop endc (d ++ Y) false false acc = ptextLoop endc Y false false (acc ++ d)
  | [], Y, acc, _ => by simp
  | c :: d, Y, acc, h => by
    have hc := h c (by simp)
    have h92 : (c == 92) = false := by simpa using hc.1
    simp only [List.cons_append, ptextLoop, h92, hc.2, Bool.false_eq_true, ↓reduceIte]
    rw [ptextLoop_plain endc d Y (acc ++ [c]) (fun x hx => h x (by simp [hx]))]
    simp

theorem takeWhile_notWsp {d : Str} (hd : ∀ c ∈ d, isWsp c = false) (Y : Str) :
    (d ++ Y).takeWhile (fun c => !isWsp c) = d ++ Y.takeWhile (fun c => !isWsp c) :=
  takeWhile_append_all Y (fun a ha => by simp [hd a ha])

theorem dropWhile_notWsp {d : Str} (hd : ∀ c ∈ d, isWsp c = false) (Y : Str) :
    (d ++ Y).dropWhile (fun c => !isWsp c) = Y.dropWhile (fun c => !isWsp c) :=
  dropWhile_append_all Y (fun a ha => by simp [hd a ha])

theorem ptextLoop_run {d : Str} (hp : ∀ c ∈ d, c ≠ 92 ∧ isBracket c = false) :
    ptextLoop isBracket d false false [] = (d, none, false) := by
  have := ptextLoop_plain isBracket d [] [] hp
  simpa [ptextLoop] using this

/-- `_get_ptext_to_endchars(d + X, '[]')` returns `d`, `X` and no quoted pair, when `X` is empty or
starts with a space, tab or bracket (and, for an empty `d`, not with a space or tab: the `pos`
bug, `textlibs-email-msgid-no-fold-literal-space`). -/
theorem ptext_run {d X : Str} (hd : DtextRun d)
    (hX : X = [] ∨ headIs (fun c => isWsp c || isBracket c) X = true)
    (h0 : d = [] → X = [] ∨ headIs isBracket X = true) :
    getPtextToEndchars (d ++ X) isBracket = .ok (d, X, false) := by
  have hw : ∀ c ∈ d, isWsp c = false := fun c hc => (hd c hc).1
  have hp : ∀ c ∈ d, c ≠ 92 ∧ isBracket c = false := fun c hc => ⟨(hd c hc).2.2, (hd c hc).2.1⟩
  rcases hX with rfl | hX
  · cases d with
    | nil => rfl
    | cons c d' =>
      have hs : wspSplit (c :: d') = (c :: d', []) := by
        have e1 := takeWhile_notWsp hw []
        have e2 := dropWhile_notWsp hw []
        simp only [List.append_nil, List.takeWhile_nil, List.dropWhile_nil] at e1 e2
        simp only [wspSplit, e1, e2]
      unfold getPtextToEndchars
      simp only [List.append_nil]
      rw [hs]
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      rw [ptextLoop_run hp]
      rfl
  · cases X with
    | nil => simp [headIs] at hX
    | cons x X' =>
      simp only [headIs, Bool.or_eq_true] at hX
      rcases hX with hx | hx
      · have hdne : d ≠ [] := by
          intro h; rcases h0 h with h | h
          · cases h
          · simp only [headIs, isBracket] at h; simp at h; rcases h with rfl | rfl <;> cases hx
        obtain ⟨c, d', rfl⟩ : ∃ c d', d = c :: d' := by
          cases d with
          | nil => exact absurd rfl hdne
          | cons c d' => exact ⟨c, d', rfl⟩
        have hs : wspSplit (c :: d' ++ x :: X') = (c :: d', x :: X') := by
          have e1 := takeWhile_notWsp hw (x :: X')
          have e2 := dropWhile_notWsp hw (x :: X')
          simp only [List.takeWhile_cons, List.dropWhile_cons, hx, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte, List.append_nil] at e1 e2
          simp only [wspSplit, e1, e2]
        unfold getPtextToEndchars
        rw [hs]
        simp only [List.cons_append, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
        rw [ptextLoop_run hp]
        rfl
      · have hxw : isWsp x = false := by
          simp [isBracket] at hx; rcases hx with rfl | rfl <;> rfl
        have hx92 : (x == 92) = false := by
          simp [isBracket] at hx; rcases hx with rfl | rfl <;> rfl
        have hs : wspSplit (d ++ x :: X') = (d ++ x :: X'.takeWhile (fun c => !isWsp c),
            X'.dropWhile (fun c => !isWsp c)) := by
          have e1 := takeWhile_notWsp hw (x :: X')
          have e2 := dropWhile_notWsp hw (x :: X')
          simp only [List.takeWhile_cons, List.dropWhile_cons, hxw, Bool.not_false, ↓reduceIte] at e1 e2
          simp only [wspSplit, e1, e2]
        have hne : (d ++ x :: X').isEmpty = false := by cases d <;> rfl
        have hne2 : (d ++ x :: X'.takeWhile (fun c => !isWsp c)).isEmpty = false := by
          cases d <;> rfl
        have hl : ptextLoop isBracket (d ++ x :: X'.takeWhile (fun c => !isWsp c)) false false [] =
            (d, some (x :: X'.takeWhile (fun c => !isWsp c)), false) := by
          rw [ptextLoop_plain isBracket d _ [] hp]
          simp only [ptextLoop, hx92, hx, Bool.false_eq_true, ↓reduceIte, List.nil_append]
        unfold getPtextToEndchars
        rw [hs]
        simp only [hne, hne2, Bool.false_eq_true, ↓reduceIte]
        rw [hl]
        simp only [Option.getD_some, List.cons_append, List.takeWhile_append_dropWhile]
        rfl

theorem getDtext_run {d X : Str} (hd : DtextRun d)
    (hX : X = [] ∨ headIs (fun c => isWsp c || isBracket c) X = true)
    (h0 : d = [] → X = [] ∨ headIs isBracket X = true) :
    getDtext (d ++ X) = .ok (validateXtext (VT d "ptext"), X) := by
  unfold getDtext
  rw [show (fun c => c == 91 || c == 93) = isBracket from rfl, ptext_run hd hX h0]
  rfl

/-! ## `get_domain_literal`, :1609-1646 -/

/-- The end of `get_domain_literal`, :1639-1646, after the second whitespace run. -/
def dlLast (n : Nat) (dl : Tok) (value : Str) : EPy (Tok × Str) :=
    match checkEarlyDlEnd value dl with
    | some d => return (d, value)
    | none =>
    match value with
    | 93 :: v' => optCfws n (dl.push (VT [93] "domain-literal-end")) v'
    | _ => throw (.hpe (S "expected ']' at end of domain-literal but found '" ++ value ++ S "'"))

/-- `get_domain_literal` after the dtext, :1634-1646. -/
def dlRest (n : Nat) (dl : Tok) (value : Str) : EPy (Tok × Str) :=
    match checkEarlyDlEnd value dl with
    | some d => return (d, value)
    | none =>
    let (dl, value) := if headIs isWsp value then (let (t, v') := getFws value; (dl.push t, v'))
      else (dl, value)
    dlLast n dl value

/-- `get_domain_literal` after its optional leading CFWS, :1619-1646. -/
def dlBody (n : Nat) (dl : Tok) (value : Str) : EPy (Tok × Str) :=
  match value with
  | [] => throw (.hpe (S "expected domain-literal"))
  | c :: v => do
    if c != 91 then
      throw (.hpe (S "expected '[' at start of domain-literal but found '" ++ value ++ S "'"))
    let dl := dl.push (VT [91] "domain-literal-start")
    match checkEarlyDlEnd v dl with
    | some d => return (d, v)
    | none =>
    let (dl, value) := if headIs isWsp v then (let (t, v') := getFws v; (dl.push t, v')) else (dl, v)
    let (tok, value) ← getDtext value
    let dl := dl.push tok
    dlRest n dl value

theorem dl_pre (n : Nat) {pre : List Seg} {U : Str} (hpre : OptCfws pre U) (hn : (segsText pre).length < n)
    (hne : segsText pre ++ U ≠ []) :
    ∃ kpre, CfwsToks pre kpre ∧
      getDomainLiteral n (segsText pre ++ U) = dlBody n (.node .domainLiteral "domain-literal" kpre [] []) U := by
  rcases hpre with ⟨rfl, hl⟩ | ⟨hne', hok, hf⟩
  · refine ⟨[], rfl, ?_⟩
    cases U with
    | nil => exact absurd rfl hne
    | cons c t =>
      have hl' : isCfwsLeader c = false := by simpa [headIs] using hl
      unfold getDomainLiteral dlBody
      simp only [segsText, List.nil_append, pure_bind, hl', Bool.false_eq_true, ↓reduceIte]
      rfl
  · obtain ⟨cs, h1, h2, _⟩ := cfwsSpec_proven.1 n pre U hne' hok hf hn
    obtain ⟨c0, t0, hct, hc⟩ := segs_head hne' hok U
    refine ⟨[.node .cfws "cfws" cs [] []], ?_, ?_⟩
    · cases pre with
      | nil => exact absurd rfl hne'
      | cons g gs => exact ⟨cs, rfl, h2⟩
    · have hcf : optCfws n (mkL .domainLiteral) (c0 :: t0) =
          .ok (.node .domainLiteral "domain-literal" [.node .cfws "cfws" cs [] []] [] [], U) := by
        rw [← hct]
        unfold optCfws
        rw [hct]; simp only [headIs, hc, ↓reduceIte]; rw [← hct, getCfws] at *; rw [h1]; rfl
      unfold getDomainLiteral
      rw [hct]
      simp only [pure_bind, hc, ↓reduceIte]
      rw [hcf]
      rfl

/-- The token `get_domain_literal` makes of an optional run of whitespace: none, or a
`WhiteSpaceTerminal(w, 'fws')` (`get_fws`). -/
def wsToks (w : Str) : List Tok := if w.isEmpty then [] else [WT w "fws"]

def dlStart : Tok := VT [91] "domain-literal-start"
def dlEnd : Tok := VT [93] "domain-literal-end"
/-- `_check_for_early_dl_end` on an empty value: the defect and the closing terminal. -/
def dlEarly (dl : Tok) : Tok :=
  (dl.addDefect (invalidHeader (S "end of input inside domain-literal"))).push dlEnd

/-- The parts between `[` and `]` that `get_domain_literal` reads (:1629-1638): an optional run of
whitespace `w1`, a run `d` (`DtextRun`), an optional run of whitespace `w2`; whitespace runs start
with a space or tab and take every `str.isspace` character after it (`get_fws`), so `d` does not
start with one after `w1`, and an empty `d` has no `w2` (`w1` would have taken it). -/
def DlParts (w1 d w2 : Str) : Prop :=
  (w1 = [] ∨ WsSeg w1) ∧ DtextRun d ∧ (w2 = [] ∨ WsSeg w2) ∧
  (w1 ≠ [] → headIs isSpace d = false) ∧ (d = [] → w2 = [])

theorem wsSeg_head {w : Str} (h : WsSeg w) (Y : Str) : headIs isWsp (w ++ Y) = true := by
  obtain ⟨⟨c, t, rfl, hc⟩, _⟩ := h
  simp [headIs, hc]

theorem checkEarly_ne {v : Str} (h : v ≠ []) (dl : Tok) : checkEarlyDlEnd v dl = none := by
  cases v with
  | nil => exact absurd rfl h
  | cons _ _ => rfl

theorem checkEarly_nil (dl : Tok) : checkEarlyDlEnd [] dl = some (dlEarly dl) := rfl

theorem bracket_notSpace {Z : Str} (h : Z = [] ∨ headIs isBracket Z = true) : headIs isSpace Z = false := by
  rcases h with rfl | h
  · rfl
  · cases Z with
    | nil => rfl
    | cons z Z => simp only [headIs, isBracket] at h ⊢; simp at h; rcases h with rfl | rfl <;> decide

theorem bracket_notWsp {Z : Str} (h : Z = [] ∨ headIs isBracket Z = true) : headIs isWsp Z = false := by
  rcases h with rfl | h
  · rfl
  · cases Z with
    | nil => rfl
    | cons z Z => simp only [headIs, isBracket] at h ⊢; simp at h; rcases h with rfl | rfl <;> decide

def dlEarlyD : Defect := invalidHeader (S "end of input inside domain-literal")

theorem space_ws' {w rest : Str} (hw : WsSeg w) (hr : rest = [] ∨ headIs isSpace rest = false) :
    getFws (w ++ rest) = (WT w "fws", rest) := by
  rcases hr with rfl | hr
  · exact space_ws hw.2 rfl
  · exact space_ws hw.2 hr

/-- From `[` to the second whitespace run: `[`, the first run (if any) and the dtext. -/
theorem dl_prefix (n : Nat) (c : LC) (ty : String) (K : List Tok) (ds : List Defect)
    (a : List (String × AV)) {w1 d X : Str} (hw1 : w1 = [] ∨ WsSeg w1) (hd : DtextRun d)
    (hsp : w1 ≠ [] → headIs isSpace (d ++ X) = false)
    (hX : X = [] ∨ headIs (fun c => isWsp c || isBracket c) X = true)
    (h0 : d = [] → X = [] ∨ headIs isBracket X = true) (hV : w1 ++ (d ++ X) ≠ []) :
    dlBody n (.node c ty K ds a) (91 :: (w1 ++ (d ++ X))) =
      dlRest n (.node c ty (K ++ dlStart :: wsToks w1 ++ [validateXtext (VT d "ptext")]) ds a) X := by
  have hdt := getDtext_run hd hX h0
  unfold dlBody
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, pure_bind, Tok.push]
  rw [checkEarly_ne hV]
  rcases hw1 with rfl | hw1
  · have e1 : headIs isWsp (d ++ X) = false := by
      cases d with
      | nil => exact bracket_notWsp (h0 rfl)
      | cons x d' => simp [headIs, (hd x (by simp)).1]
    simp only [List.nil_append, e1, Bool.false_eq_true, ↓reduceIte]
    rw [hdt]
    simp [bind, Except.bind, Tok.push, wsToks, dlStart]
  · have hne : w1 ≠ [] := by obtain ⟨⟨_, _, rfl, _⟩, _⟩ := hw1; simp
    have e2 := space_ws' hw1 (.inr (hsp hne))
    simp only [wsSeg_head hw1, ↓reduceIte, e2]
    rw [hdt]
    simp [bind, Except.bind, Tok.push, wsToks, hne, dlStart]

theorem dlRest_nil (n : Nat) (c : LC) (ty : String) (K : List Tok) (ds : List Defect)
    (a : List (String × AV)) :
    dlRest n (.node c ty K ds a) [] = .ok (.node c ty (K ++ [dlEnd]) (ds ++ [dlEarlyD]) a, []) := rfl

/-- The second whitespace run. -/
theorem dlRest_ws (n : Nat) (c : LC) (ty : String) (K : List Tok) (ds : List Defect)
    (a : List (String × AV)) {w2 Z : Str} (hw2 : w2 = [] ∨ WsSeg w2)
    (hZ1 : Z = [] ∨ headIs isSpace Z = false) (hZ2 : w2 = [] → headIs isWsp Z = false)
    (hne : w2 ++ Z ≠ []) :
    dlRest n (.node c ty K ds a) (w2 ++ Z) = dlLast n (.node c ty (K ++ wsToks w2) ds a) Z := by
  unfold dlRest
  rw [checkEarly_ne hne]
  rcases hw2 with rfl | hw2
  · simp only [List.nil_append, hZ2 rfl, Bool.false_eq_true, ↓reduceIte]
    simp [wsToks]
  · have hne2 : w2 ≠ [] := by obtain ⟨⟨_, _, rfl, _⟩, _⟩ := hw2; simp
    simp only [wsSeg_head hw2, ↓reduceIte, space_ws' hw2 hZ1, Tok.push]
    simp [wsToks, hne2]

theorem dlLast_nil (n : Nat) (c : LC) (ty : String) (K : List Tok) (ds : List Defect)
    (a : List (String × AV)) :
    dlLast n (.node c ty K ds a) [] = .ok (.node c ty (K ++ [dlEnd]) (ds ++ [dlEarlyD]) a, []) := rfl

theorem dlLast_close (n : Nat) (dl : Tok) (X : Str) :
    dlLast n dl (93 :: X) = optCfws n (dl.push dlEnd) X := rfl

theorem dlLast_bad (n : Nat) (dl : Tok) {z : Nat} (Z' : Str) (hz : z ≠ 93) :
    dlLast n dl (z :: Z') =
      .error (.hpe (S "expected ']' at end of domain-literal but found '" ++ z :: Z' ++ S "'")) := by
  unfold dlLast
  simp only [checkEarly_ne (List.cons_ne_nil z Z')]
  split
  · next v' heq => simp at heq; exact absurd heq.1 hz
  · rfl

theorem optCfws_91 {pre : List Seg} (h : OptCfws pre [91]) (Y : Str) : OptCfws pre (91 :: Y) := by
  rcases h with ⟨h1, _⟩ | ⟨h1, h2, h3⟩
  · exact .inl ⟨h1, rfl⟩
  · exact .inr ⟨h1, h2, by simpa using follows_append Y (by simp) h3⟩

/-- `get_domain_literal` up to what follows the second whitespace run `Z` (not both empty). -/
theorem dl_to_last (n : Nat) {pre : List Seg} {w1 d w2 Z : Str} (hpre : OptCfws pre [91])
    (hp : DlParts w1 d w2) (hZ1 : Z = [] ∨ headIs isSpace Z = false)
    (hZ2 : w2 = [] → Z = [] ∨ headIs isBracket Z = true) (hne : w2 ++ Z ≠ [])
    (hn : (segsText pre).length < n) :
    ∃ kpre, CfwsToks pre kpre ∧ getDomainLiteral n (segsText pre ++ 91 :: (w1 ++ d ++ w2 ++ Z)) =
      dlLast n (.node .domainLiteral "domain-literal"
        (kpre ++ dlStart :: wsToks w1 ++ validateXtext (VT d "ptext") :: wsToks w2) [] []) Z := by
  obtain ⟨hw1, hd, hw2, hsp, hd0⟩ := hp
  obtain ⟨kpre, hk, h⟩ := dl_pre n (optCfws_91 hpre (w1 ++ d ++ w2 ++ Z)) hn (by simp)
  refine ⟨kpre, hk, ?_⟩
  rw [h]
  have hX : w2 ++ Z = [] ∨ headIs (fun c => isWsp c || isBracket c) (w2 ++ Z) = true := by
    rcases hw2 with rfl | hw2
    · rcases hZ2 rfl with h | h
      · exact .inl (by simp [h])
      · right; cases Z with
        | nil => simp [headIs] at h
        | cons z Z => simp only [List.nil_append, headIs] at h ⊢; simp [h]
    · right; have := wsSeg_head hw2 Z; cases w2 with
      | nil => exact absurd hw2.1 (by rintro ⟨_, _, h, _⟩; cases h)
      | cons c w2 => simp only [List.cons_append, headIs] at this ⊢; simp [this]
  have h0 : d = [] → w2 ++ Z = [] ∨ headIs isBracket (w2 ++ Z) = true := by
    intro h; rw [hd0 h]; simpa using hZ2 (hd0 h)
  have hsp' : w1 ≠ [] → headIs isSpace (d ++ (w2 ++ Z)) = false := by
    intro h1
    cases d with
    | nil => rw [hd0 rfl]; exact bracket_notSpace (hZ2 (hd0 rfl))
    | cons x d' => have := hsp h1; simpa [headIs] using this
  have e1 : 91 :: (w1 ++ d ++ w2 ++ Z) = 91 :: (w1 ++ (d ++ (w2 ++ Z))) := by simp
  rw [e1, dl_prefix n _ _ _ _ _ hw1 hd hsp' hX h0 (by intro hc; apply hne; simp_all)]
  rw [dlRest_ws n _ _ _ _ _ hw2 hZ1 (fun h => bracket_notWsp (hZ2 h)) hne]
  simp [List.append_assoc]

/-- The elements from `[` to the second whitespace run. -/
def dlKids (w1 d : Str) (ds : List Defect) (w2 : Str) : List Tok :=
  dlStart :: wsToks w1 ++ .term .val d "ptext" ds :: wsToks w2

/-- `domain-literal = [CFWS] "[" *([FWS] dtext) [FWS] "]" [CFWS]` (docstring :1610) as the code
reads it: one run of dtext (`get_dtext` is called once, :1631), so `[a b]` is refused. For every
optional CFWS `pre` before `[` and `post` after `]`, parts `DlParts w1 d w2` and rest `r`:
* `pre + '[' + w1 + d + w2 + ']' + post + r` gives `r` and the `DomainLiteral` of `pre`'s
  CFWSList, `[`, the whitespace terminals of `w1` and `w2` around `ValueTerminal(d, 'ptext')` (with
  its `_validate_xtext` defects), `]` and `post`'s CFWSList;
* when the value ends after `[` or after the parts, `_check_for_early_dl_end` adds the defect
  "end of input inside domain-literal" and the `]` terminal, and the rest is empty;
* the parts followed by a character other than `]` (one that ended the dtext run: `[` with no
  `w2`, any non-space character after `w2`) raise "expected ']' at end of domain-literal but found
  '<rest>'";
* the empty value raises `IndexError` (`value[0]`, :1614); CFWS and nothing raises "expected
  domain-literal"; a character other than `[` after the optional CFWS raises "expected '[' at
  start of domain-literal but found '<rest>'".
Fuel above the length of the CFWS text suffices. -/
def DomainLiteralSpec : Prop :=
  (∀ n : Nat, getDomainLiteral n [] = .error strIndexError) ∧
  (∀ (n : Nat) (pre : List Seg), pre ≠ [] → SegsOk pre → Follows pre [] → (segsText pre).length < n →
    getDomainLiteral n (segsText pre) = .error (.hpe (S "expected domain-literal"))) ∧
  (∀ (n : Nat) (pre : List Seg) (x : Nat) (y : Str), OptCfws pre (x :: y) → x ≠ 91 →
    (segsText pre).length < n →
    getDomainLiteral n (segsText pre ++ x :: y) =
      .error (.hpe (S "expected '[' at start of domain-literal but found '" ++ x :: y ++ S "'"))) ∧
  (∀ (n : Nat) (pre : List Seg) (w1 d w2 : Str) (post : List Seg) (r : Str),
    OptCfws pre [91] → DlParts w1 d w2 → OptCfws post r → (segsText pre ++ segsText post).length < n →
    ∃ ds kpre kpost,
      getDomainLiteral n (segsText pre ++ 91 :: (w1 ++ d ++ w2 ++ 93 :: (segsText post ++ r))) =
        .ok (.node .domainLiteral "domain-literal" (kpre ++ dlKids w1 d ds w2 ++ dlEnd :: kpost) [] [], r) ∧
      XtextDefects d ds ∧ CfwsToks pre kpre ∧ CfwsToks post kpost) ∧
  (∀ (n : Nat) (pre : List Seg), OptCfws pre [91] → (segsText pre).length < n →
    ∃ kpre, getDomainLiteral n (segsText pre ++ [91]) =
        .ok (.node .domainLiteral "domain-literal" (kpre ++ [dlStart, dlEnd]) [dlEarlyD] [], []) ∧
      CfwsToks pre kpre) ∧
  (∀ (n : Nat) (pre : List Seg) (w1 d w2 : Str), OptCfws pre [91] → DlParts w1 d w2 →
    w1 ++ d ++ w2 ≠ [] → (segsText pre).length < n →
    ∃ ds kpre, getDomainLiteral n (segsText pre ++ 91 :: (w1 ++ d ++ w2)) =
        .ok (.node .domainLiteral "domain-literal" (kpre ++ dlKids w1 d ds w2 ++ [dlEnd]) [dlEarlyD] [], []) ∧
      XtextDefects d ds ∧ CfwsToks pre kpre) ∧
  (∀ (n : Nat) (pre : List Seg) (w1 d w2 : Str) (z : Nat) (Z' : Str), OptCfws pre [91] →
    DlParts w1 d w2 → z ≠ 93 → (w2 = [] → z = 91) → (w2 ≠ [] → isSpace z = false) →
    (segsText pre).length < n →
    getDomainLiteral n (segsText pre ++ 91 :: (w1 ++ d ++ w2 ++ z :: Z')) =
      .error (.hpe (S "expected ']' at end of domain-literal but found '" ++ z :: Z' ++ S "'")))

theorem domainLiteralSpec_proven : DomainLiteralSpec := by
  refine ⟨fun _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n pre hne hok hf hn
    obtain ⟨kpre, _, h⟩ := dl_pre n (.inr ⟨hne, hok, hf⟩) hn (by
      obtain ⟨c0, t0, hct, _⟩ := segs_head hne hok []; rw [hct]; simp)
    simp only [List.append_nil] at h
    rw [h]; rfl
  · intro n pre x y hpre hx hn
    obtain ⟨kpre, _, h⟩ := dl_pre n hpre hn (by simp)
    rw [h]
    simp only [dlBody]
    have : (x != 91) = true := by simpa using hx
    simp only [this, ↓reduceIte]
    rfl
  · intro n pre w1 d w2 post r hpre hp hpost hn
    have hlen1 : (segsText pre).length < n := by simp at hn; omega
    have hlen2 : (segsText post).length < n := by simp at hn; omega
    obtain ⟨kpre, hk, h⟩ := dl_to_last n (Z := 93 :: (segsText post ++ r)) hpre hp
      (.inr rfl) (fun _ => .inr rfl) (by simp) hlen1
    obtain ⟨ds, hv, hd⟩ := validateXtext_VT_spec d "ptext"
    obtain ⟨kpost, e1, e2⟩ := optCfws_part hpost hlen2 .domainLiteral "domain-literal"
      (kpre ++ dlStart :: wsToks w1 ++ validateXtext (VT d "ptext") :: wsToks w2 ++ [dlEnd])
    refine ⟨ds, kpre, kpost, ?_, hd, hk, e2⟩
    rw [h, dlLast_close]
    simp only [Tok.push]
    rw [e1]
    simp [dlKids, hv]
  · intro n pre hpre hn
    obtain ⟨kpre, hk, h⟩ := dl_pre n (optCfws_91 hpre []) hn (by simp)
    refine ⟨kpre, ?_, hk⟩
    rw [h]
    simp [dlBody, checkEarlyDlEnd, Tok.push, Tok.addDefect, dlStart, dlEnd, dlEarlyD]
    rfl
  · intro n pre w1 d w2 hpre hp hne hn
    obtain ⟨ds, hv, hd⟩ := validateXtext_VT_spec d "ptext"
    by_cases hw2 : w2 = []
    · subst hw2
      obtain ⟨hw1, hdr, _, hsp, _⟩ := hp
      obtain ⟨kpre, hk, h⟩ := dl_pre n (optCfws_91 hpre (w1 ++ d ++ [])) hn (by simp)
      refine ⟨ds, kpre, ?_, hd, hk⟩
      rw [h]
      have e1 : 91 :: (w1 ++ d ++ []) = 91 :: (w1 ++ (d ++ [])) := by simp
      rw [e1, dl_prefix n _ _ _ _ _ hw1 hdr (fun h1 => by simpa using hsp h1) (.inl rfl)
        (fun _ => .inl rfl) (by simpa using hne), dlRest_nil]
      simp [dlKids, hv, wsToks]
    · obtain ⟨kpre, hk, h⟩ := dl_to_last n (Z := []) hpre hp (.inl rfl) (fun h => absurd h hw2)
        (by simpa using hw2) hn
      refine ⟨ds, kpre, ?_, hd, hk⟩
      simp only [List.append_nil] at h
      rw [h, dlLast_nil]
      simp [dlKids, hv]
  · intro n pre w1 d w2 z Z' hpre hp hz h1 h2 hn
    have hZ1 : z :: Z' = [] ∨ headIs isSpace (z :: Z') = false := by
      by_cases hw2 : w2 = []
      · right; rw [h1 hw2]; rfl
      · right; simpa [headIs] using h2 hw2
    obtain ⟨kpre, _, h⟩ := dl_to_last n (Z := z :: Z') hpre hp hZ1
      (fun hw2 => .inr (by rw [h1 hw2]; rfl)) (by simp) hn
    rw [h, dlLast_bad n _ Z' hz]

/-! ## `get_domain`, :1648-1684 -/

/-- `get_domain` after the dot-atom (or atom) of :1665-1671. -/
def domAfter (cfg : Cfg) (n : Nat) (pre : Tok → Tok) (tok : Tok) (value : Str) : EPy (Tok × Str) := do
    if headIs (· == 64) value then throw (.hpe (S "Invalid Domain"))
    let d := (mkL .domain).push (pre tok)
    if headIs (· == 46) value then
      let d := d.addDefect (obsoleteHeader (S "domain is not a dot-atom (contains CFWS)"))
      let d := if (d.kids.headD default).ty == "dot-atom" then d.setKids (d.kids.headD default).kids
        else d
      domainDotLoop cfg n value d
    else pure (d, value)

/-- `get_domain` after its optional leading CFWS, :1658-1684. -/
def domBody (cfg : Cfg) (n : Nat) (pre : Tok → Tok) (value : Str) : EPy (Tok × Str) :=
  match value with
  | [] => throw (.hpe (S "expected domain but found '" ++ value ++ S "'"))
  | c :: _ => do
    if c == 91 then
      let (tok, value) ← getDomainLiteral n value
      return ((mkL .domain).push (pre tok), value)
    let (tok, value) ←
      match getDotAtom cfg n value with
      | .ok r => pure r
      | .error e => if e.isHpe then getAtom cfg n value else throw e
    domAfter cfg n pre tok value

theorem getDomain_pre (cfg : Cfg) (n : Nat) {pre : List Seg} {u : Str} (hpre : OptCfws pre u)
    (hn : (segsText pre).length < n) :
    ∃ kpre, CfwsToks pre kpre ∧ getDomain cfg n (segsText pre ++ u) = domBody cfg n (prependAll kpre) u := by
  rcases hpre with ⟨rfl, hl⟩ | ⟨hne', hok, hf⟩
  · refine ⟨[], rfl, ?_⟩
    unfold getDomain domBody domAfter
    simp only [segsText, List.nil_append, hl, Bool.false_eq_true, ↓reduceIte, pure_bind]
    rfl
  · obtain ⟨cs, h1, h2, _⟩ := cfwsSpec_proven.1 n pre u hne' hok hf hn
    obtain ⟨c0, t0, hct, hc⟩ := segs_head hne' hok u
    refine ⟨[.node .cfws "cfws" cs [] []], ?_, ?_⟩
    · cases pre with
      | nil => exact absurd rfl hne'
      | cons g gs => exact ⟨cs, rfl, h2⟩
    · have hcf : getCfws n (c0 :: t0) = .ok (.node .cfws "cfws" cs [] [], u) := by rw [← hct]; exact h1
      unfold getDomain domBody domAfter
      rw [hct]
      simp only [headIs, hc, ↓reduceIte, hcf, pure_bind, bind, Except.bind]
      rfl

/-- An atom of an obs-domain: optional CFWS, an atext run (not an encoded word), optional CFWS. -/
structure APiece where
  pre : List Seg
  m : Str
  post : List Seg

def APiece.text (p : APiece) : Str := segsText p.pre ++ p.m ++ segsText p.post

/-- The piece is what `get_atom` takes from `p.text ++ next`. -/
def APiece.Ok (p : APiece) (next : Str) : Prop :=
  OptCfws p.pre p.m ∧ AtextRun p.m ∧ startsWith p.m (S "=?") = false ∧ OptCfws p.post next ∧
    (p.post = [] → next = [] ∨ headIs isAtomEnd next = true)

/-- `'.' + p1 + '.' + p2 ...`. -/
def dotsText : List APiece → Str
  | [] => []
  | p :: ps => 46 :: (p.text ++ dotsText ps)

def PiecesOk : List APiece → Str → Prop
  | [], _ => True
  | p :: ps, r => p.Ok (dotsText ps ++ r) ∧ PiecesOk ps r

/-- The `Atom` `get_atom` makes of a piece. -/
def AtomTok (p : APiece) (t : Tok) : Prop :=
  ∃ ds kpre kpost, t = .node .atom "atom" (kpre ++ .term .val p.m "atext" ds :: kpost) [] [] ∧
    XtextDefects p.m ds ∧ CfwsToks p.pre kpre ∧ CfwsToks p.post kpost

/-- `DOT, atom` for each piece. -/
def DotAtoms : List APiece → List Tok → Prop
  | [], ts => ts = []
  | p :: ps, ts => ∃ t ts', ts = DOT :: t :: ts' ∧ AtomTok p t ∧ DotAtoms ps ts'

def piecesFuel (ps : List APiece) (n : Nat) : Prop :=
  ∀ p ∈ ps, (segsText p.pre ++ segsText p.post).length + ps.length < n

theorem domainDotLoop_ok (cfg : Cfg) (r : Str) (hr : headIs (· == 46) r = false) :
    ∀ (ps : List APiece) (n : Nat) (c : LC) (ty : String) (K : List Tok) (ds : List Defect)
      (a : List (String × AV)), PiecesOk ps r → piecesFuel ps n → 0 < n →
      ∃ ts, domainDotLoop cfg n (dotsText ps ++ r) (.node c ty K ds a) = .ok (.node c ty (K ++ ts) ds a, r) ∧
        DotAtoms ps ts
  | [], n, c, ty, K, ds, a, _, _, hn => by
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    refine ⟨[], ?_, rfl⟩
    simp only [dotsText, List.nil_append, List.append_nil]
    unfold domainDotLoop
    split
    · simp_all [headIs]
    · rfl
  | p :: ps, n, c, ty, K, ds, a, ⟨hp, hps⟩, hf, hn => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hp
    have hl := hf p (by simp)
    simp only [List.length_cons] at hl
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    obtain ⟨ds', kpre, kpost, e1, e2, e3, e4⟩ := atomSpec_proven.1 cfg n' p.pre p.m p.post
      (dotsText ps ++ r) h1 h2 (.inl h3) h4 h5 (by omega)
    obtain ⟨ts, f1, f2⟩ := domainDotLoop_ok cfg r hr ps n' c ty
      (K ++ [DOT, .node .atom "atom" (kpre ++ .term .val p.m "atext" ds' :: kpost) [] []]) ds a hps
      (fun q hq => by have := hf q (by simp [hq]); simp only [List.length_append, List.length_cons] at this ⊢; omega) (by omega)
    refine ⟨DOT :: .node .atom "atom" (kpre ++ .term .val p.m "atext" ds' :: kpost) [] [] :: ts, ?_,
      ⟨_, ts, rfl, ⟨ds', kpre, kpost, rfl, e2, e3, e4⟩, f2⟩⟩
    simp only [dotsText, List.cons_append]
    unfold domainDotLoop
    simp only [APiece.text, List.append_assoc] at e1 ⊢
    rw [e1]
    simp only [bind, Except.bind, Tok.push]
    rw [show K ++ [DOT] ++ [Tok.node .atom "atom" (kpre ++ .term .val p.m "atext" ds' :: kpost) [] []] =
      K ++ [DOT, .node .atom "atom" (kpre ++ .term .val p.m "atext" ds' :: kpost) [] []] by simp, f1]
    simp

theorem domBody_cons (cfg : Cfg) (n : Nat) (f : Tok → Tok) {U : Str} {c : Nat} {t : Str} (hU : U = c :: t)
    (hc : c ≠ 91) :
    domBody cfg n f U = ((match getDotAtom cfg n U with
      | .ok r => pure r
      | .error e => if e.isHpe then getAtom cfg n U else throw e) >>= fun p => domAfter cfg n f p.1 p.2) := by
  subst hU
  have : (c == 91) = false := by simpa using hc
  unfold domBody
  simp only [this, Bool.false_eq_true, ↓reduceIte, pure_bind]
  split
  · rfl
  · next e heq =>
    cases hh : e.isHpe <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> rfl

theorem domAfter_plain (cfg : Cfg) (n : Nat) (f : Tok → Tok) (tok : Tok) {r : Str}
    (h1 : headIs (· == 64) r = false) (h2 : headIs (· == 46) r = false) :
    domAfter cfg n f tok r = .ok ((mkL .domain).push (f tok), r) := by
  simp only [domAfter, h1, h2, Bool.false_eq_true, ↓reduceIte, pure_bind]
  rfl

def obsDomain : Defect := obsoleteHeader (S "domain is not a dot-atom (contains CFWS)")

theorem domAfter_dot (cfg : Cfg) (n : Nat) (f : Tok → Tok) (tok : Tok) (r : Str) :
    domAfter cfg n f tok (46 :: r) = domainDotLoop cfg n (46 :: r)
      (.node .domain "domain" (if (f tok).ty == "dot-atom" then (f tok).kids else [f tok]) [obsDomain] []) := by
  simp only [domAfter, headIs, show (46 == 64) = false by decide, Bool.false_eq_true, ↓reduceIte,
    pure_bind, beq_self_eq_true]
  simp only [mkL, LC.defTy, Tok.push, Tok.addDefect, List.nil_append, Tok.kids, List.headD_cons,
    obsDomain]
  by_cases h : ((f tok).ty == "dot-atom") = true
  · simp only [h, ↓reduceIte, Tok.setKids]
  · simp only [h, ↓reduceIte, Bool.false_eq_true]

theorem dotsText_head {ps : List APiece} (h : ps ≠ []) (r : Str) : ∃ y, dotsText ps ++ r = 46 :: y := by
  cases ps with
  | nil => exact absurd rfl h
  | cons p ps => exact ⟨_, rfl⟩

/-- `domain = dot-atom / domain-literal / obs-domain`, `obs-domain = atom *("." atom)` (docstring
:1649-1651). For every `_ew.decode` (`cfg`), optional CFWS `pre` and rest `r`:
* CFWS and then nothing raises "expected domain but found ''";
* a domain literal (as `DomainLiteralSpec`) gives `r` and the `Domain` of the `DomainLiteral` with
  `pre`'s CFWSList spliced in;
* a dot-atom (atext runs `w.x1...xk`, not an encoded word, then CFWS `post`) followed by a rest
  starting with neither `.` nor `@` gives `r` and the `Domain` of the `DotAtom` with `pre`'s CFWSList
  spliced in; followed by `@` it raises "Invalid Domain";
* an obs-domain: such a dot-atom whose CFWS `post` is not empty followed by `'.' atom` pieces
  (`ps`, each `[CFWS] atext [CFWS]`), and `r` not starting with `.`, gives `r` and a `Domain` with
  the defect "domain is not a dot-atom (contains CFWS)" whose elements are the dot-atom's elements
  (`domain[:] = domain[0]`, :1677-1678) and then `DOT` and the `Atom` of each piece;
* an atext run `w` on which `get_dot_atom` raises `HeaderParseError` (the dot-atom-text ends in
  `.`) followed by pieces gives the `Domain` (same defect) of the `Atom` of `w` (with `pre`'s
  CFWSList) and then `DOT` and the `Atom` of each piece;
* `get_atom` raising propagates, in the fallback (:1670) and in the `.` loop (:1682): after the
  optional CFWS, a value starting with an `ATOM_ENDS` character other than `[` raises
  "expected atom but found '<value>'" (`get_dot_atom` and then `get_atom` refuse it, e.g. `.b`);
  an atext run `w` followed by `.` and then optional CFWS `q` and nothing raises
  "expected atext but found ''" (`a.`), and followed by `.`, `q` and an `ATOM_ENDS` character
  raises "expected atom but found '<rest>'" (`a..b`, `a.@`).
Fuel above the number of runs and pieces and the length of the CFWS text suffices. -/
def DomainSpec : Prop :=
  (∀ (cfg : Cfg) (n : Nat) (pre : List Seg), OptCfws pre [] → (segsText pre).length < n →
    getDomain cfg n (segsText pre) = .error (.hpe (S "expected domain but found ''"))) ∧
  (∀ (cfg : Cfg) (n : Nat) (pre : List Seg) (w1 d w2 : Str) (post : List Seg) (r : Str),
    OptCfws pre [91] → DlParts w1 d w2 → OptCfws post r → (segsText pre ++ segsText post).length < n →
    ∃ ds kpre kpost,
      getDomain cfg n (segsText pre ++ 91 :: (w1 ++ d ++ w2 ++ 93 :: (segsText post ++ r))) =
        .ok (.node .domain "domain" [.node .domainLiteral "domain-literal"
          (kpre ++ dlKids w1 d ds w2 ++ dlEnd :: kpost) [] []] [] [], r) ∧
      XtextDefects d ds ∧ CfwsToks pre kpre ∧ CfwsToks post kpost) ∧
  (∀ (cfg : Cfg) (n : Nat) (pre : List Seg) (w : Str) (xs : List Str) (post : List Seg) (r : Str),
    OptCfws pre (joinDots w xs) → AtextRun w → (∀ x ∈ xs, AtextRun x) →
    startsWith (joinDots w xs) (S "=?") = false → OptCfws post r → (post = [] → DatFollow r) →
    headIs (· == 46) r = false → headIs (· == 64) r = false →
    xs.length + 1 < n → (segsText pre ++ segsText post).length < n →
    ∃ ks kpre kpost, getDomain cfg n (segsText pre ++ joinDots w xs ++ segsText post ++ r) =
        .ok (.node .domain "domain" [.node .dotAtom "dot-atom"
          (kpre ++ .node .dotAtomText "dot-atom-text" ks [] [] :: kpost) [] []] [] [], r) ∧
      DatKids w xs ks ∧ CfwsToks pre kpre ∧ CfwsToks post kpost) ∧
  (∀ (cfg : Cfg) (n : Nat) (pre : List Seg) (w : Str) (xs : List Str) (post : List Seg) (r : Str),
    OptCfws pre (joinDots w xs) → AtextRun w → (∀ x ∈ xs, AtextRun x) →
    startsWith (joinDots w xs) (S "=?") = false → OptCfws post (64 :: r) →
    xs.length + 1 < n → (segsText pre ++ segsText post).length < n →
    getDomain cfg n (segsText pre ++ joinDots w xs ++ segsText post ++ 64 :: r) =
      .error (.hpe (S "Invalid Domain"))) ∧
  (∀ (cfg : Cfg) (n : Nat) (pre : List Seg) (w : Str) (xs : List Str) (post : List Seg)
      (ps : List APiece) (r : Str),
    OptCfws pre (joinDots w xs) → AtextRun w → (∀ x ∈ xs, AtextRun x) →
    startsWith (joinDots w xs) (S "=?") = false → post ≠ [] → SegsOk post →
    ps ≠ [] → PiecesOk ps r → headIs (· == 46) r = false →
    xs.length + 1 < n → (segsText pre ++ segsText post).length < n → piecesFuel ps n →
    ∃ ks kpre kpost ts,
      getDomain cfg n (segsText pre ++ joinDots w xs ++ segsText post ++ dotsText ps ++ r) =
        .ok (.node .domain "domain" (kpre ++ .node .dotAtomText "dot-atom-text" ks [] [] :: kpost ++ ts)
          [obsDomain] [], r) ∧
      DatKids w xs ks ∧ CfwsToks pre kpre ∧ CfwsToks post kpost ∧ DotAtoms ps ts) ∧
  (∀ (cfg : Cfg) (n : Nat) (pre : List Seg) (w : Str) (ps : List APiece) (r : Str) (e : EExc),
    OptCfws pre w → AtextRun w → startsWith w (S "=?") = false →
    getDotAtom cfg n (w ++ dotsText ps ++ r) = .error e → e.isHpe = true →
    ps ≠ [] → PiecesOk ps r → headIs (· == 46) r = false →
    (segsText pre).length < n → piecesFuel ps n →
    ∃ ds kpre ts, getDomain cfg n (segsText pre ++ w ++ dotsText ps ++ r) =
        .ok (.node .domain "domain" (.node .atom "atom" (kpre ++ [.term .val w "atext" ds]) [] [] :: ts)
          [obsDomain] [], r) ∧
      XtextDefects w ds ∧ CfwsToks pre kpre ∧ DotAtoms ps ts) ∧
  (∀ (cfg : Cfg) (n : Nat) (pre : List Seg) (u : Str), OptCfws pre u → (segsText pre).length < n →
    headIs (fun c => isAtomEnd c && c != 91) u = true →
    getDomain cfg n (segsText pre ++ u) = .error (.hpe (S "expected atom but found '" ++ u ++ S "'"))) ∧
  (∀ (cfg : Cfg) (n : Nat) (pre : List Seg) (w : Str) (q : List Seg) (u : Str),
    OptCfws pre w → AtextRun w → startsWith w (S "=?") = false → OptCfws q u →
    (segsText pre).length + 1 < n → (segsText q).length + 2 < n →
    (u = [] → getDomain cfg n (segsText pre ++ w ++ 46 :: (segsText q ++ u)) =
      .error (.hpe (S "expected atext but found ''"))) ∧
    (headIs isAtomEnd u = true → getDomain cfg n (segsText pre ++ w ++ 46 :: (segsText q ++ u)) =
      .error (.hpe (S "expected atom but found '" ++ u ++ S "'"))))

theorem optCfws_head {pre : List Seg} {u : Str} (h : OptCfws pre u) : headIs isCfwsLeader u = false := by
  rcases h with ⟨_, h⟩ | ⟨_, _, h | ⟨h, _⟩⟩
  · exact h
  · subst h; rfl
  · exact h

/-- `get_domain` on `w` `.` `q` `u`: `get_atom` of the loop gets `q ++ u`. -/
theorem domain_dot_tail (cfg : Cfg) (n : Nat) {pre : List Seg} {w : Str} {q : List Seg} {u : Str}
    (hpre : OptCfws pre w) (hw : AtextRun w) (hs : startsWith w (S "=?") = false) (hq : OptCfws q u)
    (hu : u = [] ∨ headIs isAtomEnd u = true)
    (hn : (segsText pre).length + 1 < n) :
    ∃ m, ∃ d : Tok, n = m + 1 ∧ getDomain cfg n (segsText pre ++ w ++ 46 :: (segsText q ++ u)) =
      (getAtom cfg m (segsText q ++ u) >>= fun p => domainDotLoop cfg m p.2 ((d.push DOT).push p.1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hpre' : OptCfws pre (w ++ 46 :: (segsText q ++ u)) := by
    rcases hpre with ⟨h1, _⟩ | ⟨h1, h2, h3⟩
    · refine .inl ⟨h1, ?_⟩
      obtain ⟨c, t, hct, _, _, hl⟩ := atext_head hw (46 :: (segsText q ++ u))
      rw [hct]; simpa [headIs] using hl
    · exact .inr ⟨h1, h2, follows_append _ hw.1 h3⟩
  obtain ⟨kpre, hk, h⟩ := getDomain_pre cfg (m + 1) hpre' (by omega)
  have hX : segsText q ++ u = [] ∨ headIs isAtomEnd (segsText q ++ u) = true :=
    segsText_ends leader_atomEnd hq (fun _ => hu)
  have hw0 : OptCfws [] w := by
    refine .inl ⟨rfl, ?_⟩
    obtain ⟨c, t, hct, _, _, hl⟩ := atext_head hw []
    simp only [List.append_nil] at hct; rw [hct]; simpa [headIs] using hl
  have hdot := dotAtomSpec_proven.2.1 cfg (m + 1) [] w [] (segsText q ++ u) hw0 hw (by simp)
    (.inl hs) hX (by simp; omega) (by simp [segsText])
  obtain ⟨ds, kpre', kpost, e1, _, e3, e4⟩ := atomSpec_proven.1 cfg (m + 1) [] w [] (46 :: (segsText q ++ u))
    hw0 hw (.inl hs) (.inl ⟨rfl, rfl⟩) (fun _ => .inr (by simp only [headIs]; decide)) (by simp [segsText])
  simp only [CfwsToks] at e3 e4
  subst e3; subst e4
  refine ⟨m, .node .domain "domain" [.node .atom "atom" (kpre ++ [.term .val w "atext" ds]) [] []]
    [obsDomain] [], rfl, ?_⟩
  simp only [List.append_assoc] at h ⊢
  rw [h]
  obtain ⟨c, t, hct, h34, hsp, _⟩ := atext_head hw (46 :: (segsText q ++ u))
  have hc : c ≠ 91 := by
    rintro rfl; exact absurd hsp (by decide)
  rw [domBody_cons cfg (m + 1) _ hct hc]
  simp only [segsText, List.nil_append, List.append_nil, joinDots] at hdot e1
  rw [hdot]
  simp only [EExc.isHpe, ↓reduceIte]
  rw [e1]
  simp only [bind, Except.bind, pure, Except.pure]
  rw [domAfter_dot, prependAll_node hk]
  simp only [Tok.ty, List.nil_append, show ("atom" == "dot-atom") = false from rfl,
    Bool.false_eq_true, ↓reduceIte]
  simp only [domainDotLoop]
  rfl

theorem joinDots_not91 {w : Str} {xs : List Str} (hw : AtextRun w) (X : Str) :
    ∃ c t, joinDots w xs ++ X = c :: t ∧ c ≠ 91 := by
  obtain ⟨c, t, h, hc⟩ := joinDots_head w xs X hw
  refine ⟨c, t, h, ?_⟩
  rintro rfl; exact absurd hc (by decide)

theorem optCfws_nil_joinDots {w : Str} (xs : List Str) (hw : AtextRun w) : OptCfws [] (joinDots w xs) := by
  refine .inl ⟨rfl, ?_⟩
  obtain ⟨c, t, hct, hc⟩ := joinDots_head w xs [] hw
  simp only [List.append_nil] at hct
  rw [hct]
  simp only [headIs]
  cases hl : isCfwsLeader c
  · rfl
  · rw [leader_atomEnd c hl] at hc; cases hc

theorem domainSpec_proven : DomainSpec := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro cfg n pre hpre hn
    obtain ⟨kpre, _, h⟩ := getDomain_pre cfg n hpre hn
    simp only [List.append_nil] at h
    rw [h]; rfl
  · intro cfg n pre w1 d w2 post r hpre hp hpost hn
    have hlen1 : (segsText pre).length < n := by simp at hn; omega
    obtain ⟨kpre, hk, h⟩ := getDomain_pre cfg n
      (optCfws_91 hpre (w1 ++ d ++ w2 ++ 93 :: (segsText post ++ r))) hlen1
    obtain ⟨ds, kpre', kpost, e1, e2, e3, e4⟩ := domainLiteralSpec_proven.2.2.2.1 n [] w1 d w2 post r
      (.inl ⟨rfl, rfl⟩) hp hpost (by simp [segsText] at hn ⊢; omega)
    simp only [CfwsToks] at e3
    subst e3
    refine ⟨ds, kpre, kpost, ?_, e2, hk, e4⟩
    rw [h]
    simp only [segsText, List.nil_append] at e1
    unfold domBody
    simp only [beq_self_eq_true, ↓reduceIte]
    rw [e1]
    simp [bind, Except.bind, pure, Except.pure, mkL, LC.defTy, Tok.push, prependAll_node hk]
  · intro cfg n pre w xs post r hpre hw hxs hs hpost hr h46 h64 hn1 hn
    have hlen1 : (segsText pre).length < n := by simp at hn; omega
    obtain ⟨kpre, hk, h⟩ := getDomain_pre cfg n (optCfws_joinDots hw hpre (segsText post ++ r)) hlen1
    obtain ⟨ks, kpre', kpost, e1, e2, e3, e4⟩ := dotAtomSpec_proven.1 cfg n [] w xs post r
      (optCfws_nil_joinDots xs hw) hw hxs (.inl hs) hpost hr hn1 (by simp [segsText] at hn ⊢; omega)
    simp only [CfwsToks] at e3
    subst e3
    refine ⟨ks, kpre, kpost, ?_, e2, hk, e4⟩
    simp only [List.append_assoc] at h ⊢
    rw [h]
    obtain ⟨c, t, hct, hc⟩ := joinDots_not91 hw (segsText post ++ r)
    rw [domBody_cons cfg n _ hct hc]
    simp only [segsText, List.nil_append, List.append_assoc] at e1
    rw [e1]
    simp only [bind, Except.bind, pure, Except.pure]
    rw [domAfter_plain cfg n _ _ h64 h46]
    simp [mkL, LC.defTy, Tok.push, prependAll_node hk]
  · intro cfg n pre w xs post r hpre hw hxs hs hpost hn1 hn
    have hlen1 : (segsText pre).length < n := by simp at hn; omega
    obtain ⟨kpre, hk, h⟩ := getDomain_pre cfg n
      (optCfws_joinDots hw hpre (segsText post ++ 64 :: r)) hlen1
    have hF : post = [] → DatFollow (64 :: r) := fun _ => .inr ⟨by simp only [headIs]; decide, rfl⟩
    obtain ⟨ks, kpre', kpost, e1, _, _, _⟩ := dotAtomSpec_proven.1 cfg n [] w xs post (64 :: r)
      (optCfws_nil_joinDots xs hw) hw hxs (.inl hs) hpost hF hn1 (by simp [segsText] at hn ⊢; omega)
    simp only [List.append_assoc] at h ⊢
    rw [h]
    obtain ⟨c, t, hct, hc⟩ := joinDots_not91 hw (segsText post ++ 64 :: r)
    rw [domBody_cons cfg n _ hct hc]
    simp only [segsText, List.nil_append, List.append_assoc] at e1
    rw [e1]
    rfl
  · intro cfg n pre w xs post ps r hpre hw hxs hs hne hok hpsne hps h46 hn1 hn hf
    have hlen1 : (segsText pre).length < n := by simp at hn; omega
    obtain ⟨y, hy⟩ := dotsText_head hpsne r
    have hpost : OptCfws post (dotsText ps ++ r) := by
      refine .inr ⟨hne, hok, .inr ⟨?_, fun _ => ?_⟩⟩ <;> rw [hy] <;> rfl
    obtain ⟨kpre, hk, h⟩ := getDomain_pre cfg n
      (optCfws_joinDots hw hpre (segsText post ++ (dotsText ps ++ r))) hlen1
    obtain ⟨ks, kpre', kpost, e1, e2, e3, e4⟩ := dotAtomSpec_proven.1 cfg n [] w xs post
      (dotsText ps ++ r) (optCfws_nil_joinDots xs hw) hw hxs (.inl hs) hpost (fun h => absurd h hne)
      hn1 (by simp [segsText] at hn ⊢; omega)
    simp only [CfwsToks] at e3
    subst e3
    obtain ⟨ts, l1, l2⟩ := domainDotLoop_ok cfg r h46 ps n .domain "domain"
      (kpre ++ .node .dotAtomText "dot-atom-text" ks [] [] :: kpost) [obsDomain] [] hps hf (by omega)
    refine ⟨ks, kpre, kpost, ts, ?_, e2, hk, e4, l2⟩
    simp only [List.append_assoc] at h ⊢
    rw [h]
    obtain ⟨c, t, hct, hc⟩ := joinDots_not91 hw (segsText post ++ (dotsText ps ++ r))
    rw [domBody_cons cfg n _ hct hc]
    simp only [segsText, List.nil_append, List.append_assoc] at e1
    rw [e1]
    simp only [bind, Except.bind, pure, Except.pure]
    rw [hy, domAfter_dot, prependAll_node hk]
    simp only [Tok.ty, Tok.kids, beq_self_eq_true, ↓reduceIte]
    rw [← hy, l1]
    simp
  · intro cfg n pre w ps r e hpre hw hs hdot he hpsne hps h46 hn hf
    obtain ⟨y, hy⟩ := dotsText_head hpsne r
    have hpre' : OptCfws pre (w ++ (dotsText ps ++ r)) := by
      rcases hpre with ⟨h1, _⟩ | ⟨h1, h2, h3⟩
      · refine .inl ⟨h1, ?_⟩
        obtain ⟨c, t, hct, _, _, hl⟩ := atext_head hw (dotsText ps ++ r)
        rw [hct]; simpa [headIs] using hl
      · exact .inr ⟨h1, h2, follows_append _ hw.1 h3⟩
    obtain ⟨kpre, hk, h⟩ := getDomain_pre cfg n hpre' hn
    have hX : dotsText ps ++ r = [] ∨ headIs isAtomEnd (dotsText ps ++ r) = true := by
      right; rw [hy]; simp only [headIs]; decide
    have hw0 : OptCfws [] w := by
      refine .inl ⟨rfl, ?_⟩
      obtain ⟨c, t, hct, _, _, hl⟩ := atext_head hw []
      simp only [List.append_nil] at hct; rw [hct]; simpa [headIs] using hl
    obtain ⟨ds, kpre', kpost, e1, e2, e3, e4⟩ := atomSpec_proven.1 cfg n [] w [] (dotsText ps ++ r)
      hw0 hw (.inl hs) (.inl ⟨rfl, by rw [hy]; rfl⟩) (fun _ => hX) (by simp [segsText]; omega)
    simp only [CfwsToks] at e3 e4
    subst e3; subst e4
    obtain ⟨ts, l1, l2⟩ := domainDotLoop_ok cfg r h46 ps n .domain "domain"
      [.node .atom "atom" (kpre ++ [.term .val w "atext" ds]) [] []] [obsDomain] [] hps hf (by omega)
    refine ⟨ds, kpre, ts, ?_, e2, hk, l2⟩
    simp only [List.append_assoc] at h ⊢
    rw [h]
    obtain ⟨c, t, hct, h34, hsp, _⟩ := atext_head hw (dotsText ps ++ r)
    have hc : c ≠ 91 := by
      rintro rfl; exact absurd hsp (by decide)
    rw [domBody_cons cfg n _ hct hc]
    simp only [List.append_assoc] at hdot
    rw [hdot]
    simp only [segsText, List.nil_append, List.append_nil] at e1
    simp only [he, ↓reduceIte]
    rw [e1]
    simp only [bind, Except.bind, pure, Except.pure]
    rw [hy, domAfter_dot, prependAll_node hk]
    simp only [Tok.ty, List.nil_append, show ("atom" == "dot-atom") = false from rfl,
      Bool.false_eq_true, ↓reduceIte]
    rw [← hy, l1]
    simp
  · intro cfg n pre u hpre hn hu
    obtain ⟨kpre, _, h⟩ := getDomain_pre cfg n hpre hn
    rw [h]
    cases u with
    | nil => simp [headIs] at hu
    | cons c t =>
      simp only [headIs, Bool.and_eq_true, bne_iff_ne, ne_eq] at hu
      rw [domBody_cons cfg n _ rfl hu.2]
      have hl := optCfws_head hpre
      have h0 : OptCfws [] (c :: t) := .inl ⟨rfl, hl⟩
      have hd := dotAtomSpec_proven.2.2.2.2.2 cfg n [] (c :: t) h0 (by simp [segsText]; omega)
        (by simp [segsText]) (.inr (by simpa [headIs] using hu.1))
      simp only [segsText, List.nil_append] at hd
      rw [hd]
      have ha := (atomSpec_proven.2.2.2 cfg n [] (c :: t) h0 (by simp [segsText]; omega)).2
        (by simpa [headIs] using hu.1)
      simp only [segsText, List.nil_append] at ha
      simp only [EExc.isHpe, ↓reduceIte]
      rw [ha]
      rfl
  · intro cfg n pre w q u hpre hw hs hq hn1 hn2
    refine ⟨fun hu => ?_, fun hu => ?_⟩
    · subst hu
      obtain ⟨m, d, rfl, h⟩ := domain_dot_tail cfg n hpre hw hs hq (.inl rfl) hn1
      rw [h, ((atomSpec_proven.2.2.2 cfg m q [] hq (by omega)).1 rfl)]
      rfl
    · obtain ⟨m, d, rfl, h⟩ := domain_dot_tail cfg n hpre hw hs hq (.inr hu) hn1
      rw [h, ((atomSpec_proven.2.2.2 cfg m q u hq (by omega)).2 hu)]
      rfl

end PyLean.TextLibs.Email

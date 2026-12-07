import PyLean.TextLibs.EmailTokens

/-!
`get_dot_atom` (:1388-1411) and `get_word` (:1413-1445) of `Lib/email/_header_value_parser.py`
(CPython 3.15.2) against their grammar, in the shape of `EmailTokens.lean`: for every input, the
getter either returns its token and exactly the characters after the construct, or raises the
source's exception with the source's message.
-/

namespace PyLean.TextLibs.Email

open PyLean.UnicodeObj

theorem headIs_false (v : Str) : headIs (fun _ => false) v = false := by cases v <;> rfl

/-! ## `get_dot_atom`, :1388-1411 -/

/-- The token step of `get_dot_atom`, :1398-1406. -/
def datTok (cfg : Cfg) (n : Nat) (value : Str) : EPy (Tok × Str) :=
  if startsWith value (S "=?") then
    match getEncodedWord cfg value "vtext" with
    | .ok r => pure r
    | .error e => if e.isHpe then getDotAtomText n value else throw e
  else getDotAtomText n value

/-- `get_dot_atom` on a non-empty value, in the shape `WrapShape'` describes (no end check). -/
def daWrap (cfg : Cfg) (k n : Nat) (v : Str) : EPy (Tok × Str) := do
  let (t, value) ← optCfws n (mkL .dotAtom) v
  if headIs (fun _ => false) value then throw (.hpe [])
  let (tok, value) ← datTok cfg k value
  optCfws n (t.push tok) value

theorem daWrap_shape (cfg : Cfg) (k : Nat) :
    WrapShape' (daWrap cfg k) .dotAtom (fun _ => false) (datTok cfg k) (fun _ => []) :=
  fun _ _ => rfl

theorem dotAtom_shape (cfg : Cfg) (n : Nat) (c : Nat) (t : Str) :
    getDotAtom cfg n (c :: t) = daWrap cfg n n (c :: t) := by
  unfold getDotAtom daWrap datTok
  simp only [headIs_false, Bool.false_eq_true, ↓reduceIte, pure_bind]
  cases h : isCfwsLeader c
  · simp only [optCfws, headIs, h, Bool.false_eq_true, ↓reduceIte, pure_bind]
    split
    · split
      · next r heq => rw [heq]; rfl
      · next e heq => rw [heq]; dsimp only; cases hh : e.isHpe <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> rfl
    · rfl
  · simp only [optCfws, headIs, h, ↓reduceIte]
    cases getCfws n (c :: t) with
    | error e => rfl
    | ok p =>
      simp only [bind, Except.bind, pure, Except.pure]
      split
      · split
        · next r heq => rw [heq]
        · next e heq => rw [heq]; dsimp only; cases hh : e.isHpe <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> rfl
      · rfl

/-- What may follow a dot-atom-text: nothing, or an `ATOM_ENDS` character other than `.`. -/
def DatFollow (r : Str) : Prop := r = [] ∨ (headIs isAtomEnd r = true ∧ headIs (· == 46) r = false)

theorem datFollow_post {post : List Seg} {r : Str} (hp : OptCfws post r) (hr : post = [] → DatFollow r) :
    DatFollow (segsText post ++ r) := by
  rcases hp with ⟨rfl, _⟩ | ⟨hne, hok, _⟩
  · simpa [segsText] using hr rfl
  · obtain ⟨c0, t0, hct, hc⟩ := segs_head hne hok r
    refine .inr ⟨?_, ?_⟩
    · rw [hct]; simp [headIs, leader_atomEnd c0 hc]
    · rw [hct]
      simp only [headIs, isCfwsLeader, isWsp, Bool.or_eq_true, beq_iff_eq] at hc ⊢
      rcases hc with (rfl | rfl) | rfl <;> decide

theorem datFollow_ends {r : Str} (h : DatFollow r) : r = [] ∨ headIs isAtomEnd r = true :=
  h.imp id And.left

theorem dot_atomEnd (t : Str) : headIs isAtomEnd (46 :: t) = true := by simp only [headIs]; decide

theorem startsWith_joinDots {w : Str} {xs : List Str} {X : Str} (hw : AtextRun w)
    (hX : X = [] ∨ headIs isAtomEnd X = true) :
    startsWith (joinDots w xs ++ X) (S "=?") = startsWith (joinDots w xs) (S "=?") := by
  cases xs with
  | nil => exact startsWith_run hw hX
  | cons x xs =>
    simp only [joinDots, List.append_assoc, List.cons_append]
    rw [startsWith_run hw (.inr (dot_atomEnd _)), startsWith_run hw (.inr (dot_atomEnd _))]

theorem joinDots_ne (w : Str) (xs : List Str) (hw : AtextRun w) (X : Str) : joinDots w xs ++ X ≠ [] := by
  obtain ⟨c, t, h, _⟩ := joinDots_head w xs X hw
  rw [h]; simp

theorem optCfws_joinDots {pre : List Seg} {w : Str} {xs : List Str} (hw : AtextRun w)
    (h : OptCfws pre (joinDots w xs)) (X : Str) : OptCfws pre (joinDots w xs ++ X) := by
  rcases h with ⟨h1, _⟩ | ⟨h1, h2, h3⟩
  · refine .inl ⟨h1, ?_⟩
    obtain ⟨c, t, hct, hc⟩ := joinDots_head w xs X hw
    rw [hct]
    simp only [headIs]
    cases hl : isCfwsLeader c
    · rfl
    · rw [leader_atomEnd c hl] at hc; cases hc
  · refine .inr ⟨h1, h2, follows_append _ ?_ h3⟩
    simpa using joinDots_ne w xs hw []

theorem getDotAtom_ne (cfg : Cfg) (n : Nat) {v : Str} (hv : v ≠ []) : getDotAtom cfg n v = daWrap cfg n n v := by
  cases v with
  | nil => exact absurd rfl hv
  | cons c t => exact dotAtom_shape cfg n c t

/-- `dot-atom = [CFWS] dot-atom-text [CFWS]` (docstring :1389), with an encoded word allowed in
place of the dot-atom-text ("Any place we can have a dot atom, we could instead have an rfc2047
encoded word", :1391-1392). For every `_ew.decode` (`cfg`), optional CFWS `pre` and `post` and rest
`r`:
* atext runs `w, x1, ..., xk` (`'w.x1...xk'`, not starting with `=?`, or `get_encoded_word` raises
  `HeaderParseError` on the value) followed by `post` and `r` (with no `post`, `r` empty or an
  `ATOM_ENDS` character other than `.`) give `r` and the `DotAtom` of `pre`'s CFWSList, the
  `DotAtomText` of the runs (`DatKids`) and `post`'s CFWSList;
* the same runs followed by `.` and then nothing or an `ATOM_ENDS` character raise
  `HeaderParseError("expected atom at end of dot-atom-text but found '.<rest>'")`;
* a value starting with `=?` on which `get_encoded_word` returns `(t, post + r)` gives `r` and the
  `DotAtom` of `pre`'s CFWSList, `t` and `post`'s CFWSList; another exception of
  `get_encoded_word` than `HeaderParseError` propagates;
* the empty value raises `IndexError` (`value[0]`, :1395);
* after the optional CFWS (when the value is not empty), nothing or an `ATOM_ENDS` character
  raises `HeaderParseError("expected atom at a start of dot-atom-text but found '<rest>'")`.
Fuel above the number of runs and the length of the CFWS text suffices. -/
def DotAtomSpec : Prop :=
  (∀ (cfg : Cfg) (n : Nat) (pre : List Seg) (w : Str) (xs : List Str) (post : List Seg) (r : Str),
    OptCfws pre (joinDots w xs) → AtextRun w → (∀ x ∈ xs, AtextRun x) →
    (startsWith (joinDots w xs) (S "=?") = false ∨
      ∃ e, getEncodedWord cfg (joinDots w xs ++ segsText post ++ r) "vtext" = .error e ∧
        e.isHpe = true) →
    OptCfws post r → (post = [] → DatFollow r) →
    xs.length + 1 < n → (segsText pre ++ segsText post).length < n →
    ∃ ks kpre kpost, getDotAtom cfg n (segsText pre ++ joinDots w xs ++ segsText post ++ r) =
        .ok (.node .dotAtom "dot-atom"
          (kpre ++ .node .dotAtomText "dot-atom-text" ks [] [] :: kpost) [] [], r) ∧
      DatKids w xs ks ∧ CfwsToks pre kpre ∧ CfwsToks post kpost) ∧
  (∀ (cfg : Cfg) (n : Nat) (pre : List Seg) (w : Str) (xs : List Str) (r : Str),
    OptCfws pre (joinDots w xs) → AtextRun w → (∀ x ∈ xs, AtextRun x) →
    (startsWith (joinDots w xs) (S "=?") = false ∨
      ∃ e, getEncodedWord cfg (joinDots w xs ++ 46 :: r) "vtext" = .error e ∧ e.isHpe = true) →
    (r = [] ∨ headIs isAtomEnd r = true) → xs.length + 1 < n → (segsText pre).length < n →
    getDotAtom cfg n (segsText pre ++ joinDots w xs ++ 46 :: r) =
      .error (.hpe (S "expected atom at end of dot-atom-text but found '" ++ 46 :: r ++ S "'"))) ∧
  (∀ (cfg : Cfg) (n : Nat) (pre : List Seg) (u : Str) (t : Tok) (post : List Seg) (r : Str),
    OptCfws pre u → startsWith u (S "=?") = true →
    getEncodedWord cfg u "vtext" = .ok (t, segsText post ++ r) → OptCfws post r →
    (segsText pre ++ segsText post).length < n →
    ∃ kpre kpost, getDotAtom cfg n (segsText pre ++ u) =
        .ok (.node .dotAtom "dot-atom" (kpre ++ t :: kpost) [] [], r) ∧
      CfwsToks pre kpre ∧ CfwsToks post kpost) ∧
  (∀ (cfg : Cfg) (n : Nat) (pre : List Seg) (u : Str) (e : EExc),
    OptCfws pre u → startsWith u (S "=?") = true → getEncodedWord cfg u "vtext" = .error e →
    e.isHpe = false → (segsText pre).length < n → getDotAtom cfg n (segsText pre ++ u) = .error e) ∧
  (∀ (cfg : Cfg) (n : Nat), getDotAtom cfg n [] = .error strIndexError) ∧
  (∀ (cfg : Cfg) (n : Nat) (pre : List Seg) (u : Str), OptCfws pre u → (segsText pre).length < n →
    segsText pre ++ u ≠ [] → (u = [] ∨ headIs isAtomEnd u = true) →
    getDotAtom cfg n (segsText pre ++ u) =
      .error (.hpe (S "expected atom at a start of dot-atom-text but found '" ++ u ++ S "'")))

theorem startsWith_ends {u : Str} (hu : u = [] ∨ headIs isAtomEnd u = true) :
    startsWith u (S "=?") = false := by
  rcases hu with rfl | hu
  · rfl
  · cases u with
    | nil => rfl
    | cons c u =>
      cases h : startsWith (c :: u) (S "=?")
      · rfl
      · obtain ⟨t, ht⟩ := startsWith_eq_head h
        simp only [List.cons.injEq] at ht
        rw [ht.1] at hu
        simp only [headIs] at hu
        exact absurd hu (by decide)

theorem dotAtomSpec_proven : DotAtomSpec := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro cfg n pre w xs post r hpre hw hxs hew hpost hr hn1 hn
    have hlen1 : (segsText pre).length < n := by simp at hn; omega
    have hlen2 : (segsText post).length < n := by simp at hn; omega
    have hF := datFollow_post hpost hr
    obtain ⟨ks, hd1, hd2⟩ := dotAtomTextSpec_proven.1 n w xs (segsText post ++ r) hw hxs hF hn1
    have hG : datTok cfg n (joinDots w xs ++ (segsText post ++ r)) =
        .ok (.node .dotAtomText "dot-atom-text" ks [] [], segsText post ++ r) := by
      rw [← hd1]
      unfold datTok
      cases hs : startsWith (joinDots w xs ++ (segsText post ++ r)) (S "=?")
      · rfl
      · rcases hew with h | ⟨e, he, hh⟩
        · rw [startsWith_joinDots hw (datFollow_ends hF)] at hs; rw [hs] at h; cases h
        · simp only [List.append_assoc] at he
          simp only [↓reduceIte, he, hh]
    obtain ⟨kpre, kpost, h1, h2, h3⟩ := wrap_run (daWrap_shape cfg n)
      (optCfws_joinDots hw hpre (segsText post ++ r)) (headIs_false _) hG hpost hlen1 hlen2
    refine ⟨ks, kpre, kpost, ?_, hd2, h2, h3⟩
    have hne : segsText pre ++ (joinDots w xs ++ (segsText post ++ r)) ≠ [] := by
      have := joinDots_ne w xs hw (segsText post ++ r); simp_all
    simp only [List.append_assoc]
    rw [getDotAtom_ne cfg n hne]
    simpa [LC.defTy] using h1
  · intro cfg n pre w xs r hpre hw hxs hew hr hn1 hlen1
    have hG : datTok cfg n (joinDots w xs ++ 46 :: r) =
        .error (.hpe (S "expected atom at end of dot-atom-text but found '" ++ 46 :: r ++ S "'")) := by
      rw [← dotAtomTextSpec_proven.2.1 n w xs r hw hxs hr hn1]
      unfold datTok
      cases hs : startsWith (joinDots w xs ++ 46 :: r) (S "=?")
      · rfl
      · rcases hew with h | ⟨e, he, hh⟩
        · rw [startsWith_joinDots hw (.inr (dot_atomEnd r))] at hs; rw [hs] at h; cases h
        · simp only [↓reduceIte, he, hh]
    have hne : segsText pre ++ (joinDots w xs ++ 46 :: r) ≠ [] := by
      have := joinDots_ne w xs hw (46 :: r); simp_all
    simp only [List.append_assoc]
    rw [getDotAtom_ne cfg n hne]
    exact wrap_err_G (daWrap_shape cfg n) (optCfws_joinDots hw hpre (46 :: r)) (headIs_false _) hG hlen1
  · intro cfg n pre u t post r hpre hs hew hpost hn
    have hlen1 : (segsText pre).length < n := by simp at hn; omega
    have hlen2 : (segsText post).length < n := by simp at hn; omega
    obtain ⟨u', rfl⟩ := startsWith_eq_head hs
    have hG : datTok cfg n (61 :: 63 :: u') = .ok (t, segsText post ++ r) := by
      unfold datTok; simp only [hs, hew, ↓reduceIte]; rfl
    have hne : segsText pre ++ 61 :: 63 :: u' ≠ [] := by simp
    rw [getDotAtom_ne cfg n hne]
    have := wrap_run (daWrap_shape cfg n) hpre (headIs_false _) hG hpost hlen1 hlen2
    simpa [LC.defTy] using this
  · intro cfg n pre u e hpre hs hew he hn
    obtain ⟨u', rfl⟩ := startsWith_eq_head hs
    have hG : datTok cfg n (61 :: 63 :: u') = .error e := by
      unfold datTok; simp only [hs, hew, ↓reduceIte, he, Bool.false_eq_true]; rfl
    have hne : segsText pre ++ 61 :: 63 :: u' ≠ [] := by simp
    rw [getDotAtom_ne cfg n hne]
    exact wrap_err_G (daWrap_shape cfg n) hpre (headIs_false _) hG hn
  · intro cfg n; rfl
  · intro cfg n pre u hpre hn hne hu
    have hG : datTok cfg n u =
        .error (.hpe (S "expected atom at a start of dot-atom-text but found '" ++ u ++ S "'")) := by
      unfold datTok
      rw [startsWith_ends hu]
      exact dotAtomTextSpec_proven.2.2 n u hu
    rw [getDotAtom_ne cfg n hne]
    exact wrap_err_G (daWrap_shape cfg n) hpre (headIs_false _) hG hn

/-! ## `get_word`, :1413-1445 -/

/-- `token[:0] = [leader]` for the elements of an optional CFWS (`CfwsToks`): none, or one. -/
def prependAll : List Tok → Tok → Tok
  | [], t => t
  | l :: _, t => t.prepend l

/-- The branch of `get_word` after the leading CFWS (:1435-1443), on a value starting with `c`. -/
def wordBranch (cfg : Cfg) (n : Nat) (c : Nat) (u : Str) : EPy (Tok × Str) :=
  if c == 34 then getQuotedString cfg n u
  else if isSpecial c then
    throw (.hpe (S "Expected 'atom' or 'quoted-string' but found '" ++ u ++ S "'"))
  else getAtom cfg n u

theorem getWord_eval (cfg : Cfg) (n : Nat) {pre : List Seg} {u : Str} (hpre : OptCfws pre u)
    (hn : (segsText pre).length < n) (c : Nat) (t : Str) (hu : u = c :: t) :
    ∃ kpre, CfwsToks pre kpre ∧ getWord cfg n (segsText pre ++ u) =
      (wordBranch cfg n c u >>= fun p => pure (prependAll kpre p.1, p.2)) := by
  subst hu
  rcases hpre with ⟨rfl, hl⟩ | ⟨hne, hok, hf⟩
  · refine ⟨[], rfl, ?_⟩
    have hl' : isCfwsLeader c = false := by simpa [headIs] using hl
    unfold getWord wordBranch
    simp only [segsText, List.nil_append, pure_bind, hl', Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : (c == 34) = true
    · simp only [h1, ↓reduceIte]; rfl
    · by_cases h2 : isSpecial c = true
      · simp only [h1, h2, ↓reduceIte, Bool.false_eq_true]; rfl
      · simp only [h1, h2, ↓reduceIte, Bool.false_eq_true]; rfl
  · obtain ⟨cs, h1, h2, _⟩ := cfwsSpec_proven.1 n pre (c :: t) hne hok hf hn
    obtain ⟨c0, t0, hct, hc⟩ := segs_head hne hok (c :: t)
    refine ⟨[.node .cfws "cfws" cs [] []], ?_, ?_⟩
    · cases pre with
      | nil => exact absurd rfl hne
      | cons g gs => exact ⟨cs, rfl, h2⟩
    · have hcf : getCfws n (c0 :: t0) = .ok (.node .cfws "cfws" cs [] [], c :: t) := by
        rw [← hct]; exact h1
      unfold getWord wordBranch
      rw [hct]
      simp only [pure_bind, hc, ↓reduceIte, hcf]
      dsimp only [bind, Except.bind]
      by_cases h1 : (c == 34) = true
      · simp only [h1, ↓reduceIte]; rfl
      · by_cases h2 : isSpecial c = true
        · simp only [h1, h2, ↓reduceIte, Bool.false_eq_true]; rfl
        · simp only [h1, h2, ↓reduceIte, Bool.false_eq_true]; rfl

theorem atext_head {m : Str} (hm : AtextRun m) (X : Str) :
    ∃ c t, m ++ X = c :: t ∧ (c == 34) = false ∧ isSpecial c = false ∧ isCfwsLeader c = false := by
  obtain ⟨hne, hall⟩ := hm
  cases m with
  | nil => exact absurd rfl hne
  | cons c m' =>
    have h := hall c (by simp)
    refine ⟨c, m' ++ X, rfl, ?_, ?_, ?_⟩
    · cases h34 : (c == 34)
      · rfl
      · simp at h34; subst h34; exact absurd h (by decide)
    · simp only [isAtomEnd, Bool.or_eq_false_iff] at h; exact h.1
    · cases hl : isCfwsLeader c
      · rfl
      · rw [leader_atomEnd c hl] at h; cases h

/-- `word = atom / quoted-string`, each of which may start with CFWS (docstring :1414-1428). For
every `_ew.decode` (`cfg`), optional CFWS `pre` and `post` and rest `r`:
* the empty value raises `IndexError` (`value[0]`, :1429);
* a value that is only CFWS raises `HeaderParseError("Expected 'atom' or 'quoted-string' but found
  nothing.")`;
* after the optional CFWS, a special other than `"` raises
  `HeaderParseError("Expected 'atom' or 'quoted-string' but found '<rest>'")`;
* an atom (as `AtomSpec`: an atext run, or an encoded word `get_encoded_word` parses) gives `r` and
  the `Atom` of `pre`'s CFWSList (spliced in, :1443-1444), the atext terminal or encoded word, and
  `post`'s CFWSList; another exception of `get_encoded_word` than `HeaderParseError` propagates;
* `quote_string(s)` for any text `s` (with no encoded word that decodes) gives `r` and the
  `QuotedString` of `pre`'s CFWSList, a bare quoted string whose `str()` is `quote_string(s)` and
  whose `value` is `s`, and `post`'s CFWSList.
Fuel above the length of `s` and of the CFWS text suffices. -/
def WordSpec : Prop :=
  (∀ (cfg : Cfg) (n : Nat), getWord cfg n [] = .error strIndexError) ∧
  (∀ (cfg : Cfg) (n : Nat) (pre : List Seg), pre ≠ [] → SegsOk pre → Follows pre [] →
    (segsText pre).length < n →
    getWord cfg n (segsText pre) =
      .error (.hpe (S "Expected 'atom' or 'quoted-string' but found nothing."))) ∧
  (∀ (cfg : Cfg) (n : Nat) (pre : List Seg) (u : Str), OptCfws pre u → (segsText pre).length < n →
    headIs (fun c => isSpecial c && c != 34) u = true →
    getWord cfg n (segsText pre ++ u) =
      .error (.hpe (S "Expected 'atom' or 'quoted-string' but found '" ++ u ++ S "'"))) ∧
  (∀ (cfg : Cfg) (n : Nat) (pre : List Seg) (m : Str) (post : List Seg) (r : Str),
    OptCfws pre m → AtextRun m →
    (startsWith m (S "=?") = false ∨
      ∃ e, getEncodedWord cfg (m ++ segsText post ++ r) "vtext" = .error e ∧ e.isHpe = true) →
    OptCfws post r → (post = [] → r = [] ∨ headIs isAtomEnd r = true) →
    (segsText pre ++ segsText post).length < n →
    ∃ ds kpre kpost, getWord cfg n (segsText pre ++ m ++ segsText post ++ r) =
        .ok (.node .atom "atom" (kpre ++ .term .val m "atext" ds :: kpost) [] [], r) ∧
      XtextDefects m ds ∧ CfwsToks pre kpre ∧ CfwsToks post kpost) ∧
  (∀ (cfg : Cfg) (n : Nat) (pre : List Seg) (u : Str) (t : Tok) (post : List Seg) (r : Str),
    OptCfws pre u → startsWith u (S "=?") = true →
    getEncodedWord cfg u "vtext" = .ok (t, segsText post ++ r) → OptCfws post r →
    (segsText pre ++ segsText post).length < n →
    ∃ kpre kpost, getWord cfg n (segsText pre ++ u) =
        .ok (.node .atom "atom" (kpre ++ t :: kpost) [] [], r) ∧
      CfwsToks pre kpre ∧ CfwsToks post kpost) ∧
  (∀ (cfg : Cfg) (n : Nat) (pre : List Seg) (u : Str) (e : EExc),
    OptCfws pre u → startsWith u (S "=?") = true → getEncodedWord cfg u "vtext" = .error e →
    e.isHpe = false → (segsText pre).length < n → getWord cfg n (segsText pre ++ u) = .error e) ∧
  (∀ (cfg : Cfg) (n : Nat) (pre : List Seg) (s : Str) (post : List Seg) (r : Str),
    (∀ x, cfg.dec x = .caught) → OptCfws pre (quoteString s) → OptCfws post r →
    s.length + 1 < n → (segsText pre ++ segsText post).length < n →
    ∃ b kpre kpost, getWord cfg n (segsText pre ++ quoteString s ++ segsText post ++ r) =
        .ok (.node .quotedString "quoted-string" (kpre ++ b :: kpost) [] [], r) ∧
      b.str = quoteString s ∧ b.value = .ok s ∧ CfwsToks pre kpre ∧ CfwsToks post kpost)

theorem prependAll_node {kpre : List Tok} {pre : List Seg} (h : CfwsToks pre kpre) (c : LC)
    (ty : String) (ks : List Tok) :
    prependAll kpre (.node c ty ks [] []) = .node c ty (kpre ++ ks) [] [] := by
  cases pre with
  | nil => simp only [CfwsToks] at h; subst h; rfl
  | cons g gs => obtain ⟨cs, rfl, _⟩ := h; rfl

theorem quoteString_head (s X : Str) : quoteString s ++ X = 34 :: (makeQuotedPairs s ++ 34 :: X) := by
  simp [quoteString]

theorem getQuotedString_q {cfg : Cfg} (hc : ∀ x, cfg.dec x = .caught) (n : Nat) (s : Str)
    {post : List Seg} {r : Str} (hpost : OptCfws post r) (hs : s.length + 1 < n)
    (hl : (segsText post).length < n) :
    ∃ b kpost, getQuotedString cfg n (quoteString s ++ (segsText post ++ r)) =
        .ok (.node .quotedString "quoted-string" (b :: kpost) [] [], r) ∧
      b.str = quoteString s ∧ b.value = .ok s ∧ CfwsToks post kpost := by
  obtain ⟨b, hb1, hb2, hb3⟩ := quotingRoundTrip_proven.1 cfg n s (segsText post ++ r) hc hs
  obtain ⟨kpost, e1, e2⟩ := optCfws_part hpost hl .quotedString "quoted-string" [b]
  refine ⟨b, kpost, ?_, hb2, hb3, e2⟩
  unfold getQuotedString
  have hq := quoteString_head s (segsText post ++ r)
  have h0 : optCfws n (mkL .quotedString) (quoteString s ++ (segsText post ++ r)) =
      .ok (mkL .quotedString, quoteString s ++ (segsText post ++ r)) := by
    rw [hq]; rfl
  rw [h0]
  simp only [pure_bind, bind, Except.bind]
  rw [hb1]
  simp only [mkL, LC.defTy, Tok.push, List.nil_append]
  rw [e1]
  rfl

theorem wordSpec_proven : WordSpec := by
  refine ⟨fun _ _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro cfg n pre hne hok hf hn
    obtain ⟨cs, h1, _, _⟩ := cfwsSpec_proven.1 n pre [] hne hok hf hn
    obtain ⟨c0, t0, hct, hc⟩ := segs_head hne hok []
    simp only [List.append_nil] at hct h1
    have hcf : getCfws n (c0 :: t0) = .ok (.node .cfws "cfws" cs [] [], []) := by
      rw [← hct]; exact h1
    unfold getWord
    rw [hct]
    simp only [pure_bind, hc, ↓reduceIte, hcf]
    rfl
  · intro cfg n pre u hpre hn hu
    cases u with
    | nil => simp [headIs] at hu
    | cons c t =>
      obtain ⟨kpre, _, h⟩ := getWord_eval cfg n hpre hn c t rfl
      rw [h]
      simp only [headIs, Bool.and_eq_true, bne_iff_ne, ne_eq] at hu
      have h34 : (c == 34) = false := by simpa using hu.2
      simp only [wordBranch, h34, hu.1, Bool.false_eq_true, ↓reduceIte]
      rfl
  · intro cfg n pre m post r hpre hm hew hpost hr hn
    obtain ⟨c, t, hct, h34, hsp, hl⟩ := atext_head hm (segsText post ++ r)
    have hlen1 : (segsText pre).length < n := by simp at hn; omega
    have hpre' : OptCfws pre (m ++ (segsText post ++ r)) := by
      rcases hpre with ⟨h1, _⟩ | ⟨h1, h2, h3⟩
      · exact .inl ⟨h1, by rw [hct]; simpa [headIs] using hl⟩
      · exact .inr ⟨h1, h2, follows_append _ hm.1 h3⟩
    obtain ⟨kpre, hk, h⟩ := getWord_eval cfg n hpre' hlen1 c t hct
    have hm0 : OptCfws [] m := by
      refine .inl ⟨rfl, ?_⟩
      obtain ⟨c', t', hct', _, _, hl'⟩ := atext_head hm []
      rw [List.append_nil] at hct'; rw [hct']; simpa [headIs] using hl'
    obtain ⟨ds, kpre', kpost, a1, a2, a3, a4⟩ :=
      atomSpec_proven.1 cfg n [] m post r hm0 hm hew hpost hr (by simp [segsText] at hn ⊢; omega)
    simp only [CfwsToks] at a3
    subst a3
    refine ⟨ds, kpre, kpost, ?_, a2, hk, a4⟩
    simp only [List.append_assoc]
    rw [h]
    simp only [wordBranch, h34, hsp, Bool.false_eq_true, ↓reduceIte]
    simp only [segsText, List.nil_append, List.append_assoc] at a1
    rw [a1]
    simp only [bind, Except.bind, pure, Except.pure, prependAll_node hk, List.nil_append]
  · intro cfg n pre u t post r hpre hs hew hpost hn
    have hlen1 : (segsText pre).length < n := by simp at hn; omega
    obtain ⟨u', rfl⟩ := startsWith_eq_head hs
    obtain ⟨kpre, hk, h⟩ := getWord_eval cfg n hpre hlen1 61 (63 :: u') rfl
    obtain ⟨kpre', kpost, a1, a2, a3⟩ := atomSpec_proven.2.1 cfg n [] (61 :: 63 :: u') t post r
      (.inl ⟨rfl, rfl⟩) hs hew hpost (by simp [segsText] at hn ⊢; omega)
    simp only [CfwsToks] at a2
    subst a2
    refine ⟨kpre, kpost, ?_, hk, a3⟩
    rw [h]
    simp only [wordBranch, show (61 == 34) = false by decide, show isSpecial 61 = false by decide,
      Bool.false_eq_true, ↓reduceIte]
    simp only [segsText, List.nil_append] at a1
    rw [a1]
    simp only [bind, Except.bind, pure, Except.pure, prependAll_node hk, List.nil_append]
  · intro cfg n pre u e hpre hs hew he hn
    obtain ⟨u', rfl⟩ := startsWith_eq_head hs
    obtain ⟨kpre, _, h⟩ := getWord_eval cfg n hpre hn 61 (63 :: u') rfl
    have a1 := atomSpec_proven.2.2.1 cfg n [] (61 :: 63 :: u') e (.inl ⟨rfl, rfl⟩) hs hew he
      (by simp [segsText]; omega)
    rw [h]
    simp only [wordBranch, show (61 == 34) = false by decide, show isSpecial 61 = false by decide,
      Bool.false_eq_true, ↓reduceIte]
    simp only [segsText, List.nil_append] at a1
    rw [a1]
    rfl
  · intro cfg n pre s post r hc hpre hpost hs hn
    have hlen1 : (segsText pre).length < n := by simp at hn; omega
    have hlen2 : (segsText post).length < n := by simp at hn; omega
    have hpre' : OptCfws pre (quoteString s ++ (segsText post ++ r)) := by
      rcases hpre with ⟨h1, _⟩ | ⟨h1, h2, h3⟩
      · exact .inl ⟨h1, by rw [quoteString_head]; rfl⟩
      · exact .inr ⟨h1, h2, follows_append _ (by simp [quoteString]) h3⟩
    obtain ⟨kpre, hk, h⟩ := getWord_eval cfg n hpre' hlen1 34 _ (quoteString_head s _)
    obtain ⟨b, kpost, q1, q2, q3, q4⟩ := getQuotedString_q hc n s hpost hs hlen2
    refine ⟨b, kpre, kpost, ?_, q2, q3, hk, q4⟩
    simp only [List.append_assoc]
    rw [h]
    simp only [wordBranch, show (34 == 34) = true by decide, ↓reduceIte]
    rw [q1]
    simp only [bind, Except.bind, pure, Except.pure, prependAll_node hk]

end PyLean.TextLibs.Email

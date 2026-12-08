import PyLean.TextLibs.EmailRoute

/-!
`get_phrase` (:1447-1493) of `Lib/email/_header_value_parser.py` (CPython 3.15.2), the arms
`EmailPhrase.lean` leaves out: CFWS that no word follows (:1484-1488), the re-raise of :1489-1490
(any exception `get_word` raises other than a `HeaderParseError` on CFWS), and the splice of
linear whitespace between two encoded words (:1474-1483).
-/

namespace PyLean.TextLibs.Email

open PyLean.UnicodeObj

/-- Every encoded word `get_encoded_word` returns is an `EncodedWord` (:1104, `ewBuild`). -/
theorem ew_node {cfg : Cfg} {v : Str} {ty : String} {t : Tok} {r : Str}
    (h : getEncodedWord cfg v ty = .ok (t, r)) : ∃ ks ds a, t = .node .encodedWord "encoded-word" ks ds a := by
  unfold getEncodedWord at h
  split at h
  · cases h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  · cases h
  · unfold ewBuild at h
    simp only [bind, Except.bind] at h
    split at h
    · cases h
    · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      exact ⟨_, _, _, h.1.symm⟩

/-! ## Pieces after the first word -/

/-- A piece of a phrase after its first word: an atom, a period, or CFWS that no word follows. -/
inductive PQ where
  | atom (pre : List Seg) (m : Str) (post : List Seg)
  | dot
  | cf (gs : List Seg)

def PQ.text : PQ → Str
  | .atom pre m post => segsText pre ++ m ++ segsText post
  | .dot => [46]
  | .cf gs => segsText gs

def pqText : List PQ → Str
  | [] => []
  | p :: ps => p.text ++ pqText ps

/-- The pieces are what the loop takes before `r`. A CFWS piece is followed by nothing or by a
special other than `"` (so `get_word` refuses what follows it, :1484). -/
def PQOk (cfg : Cfg) : List PQ → Str → Prop
  | [], _ => True
  | .atom pre m post :: ps, r => OptCfws pre m ∧ AtextRun m ∧
      (startsWith m (S "=?") = false ∨
        ∃ e, getEncodedWord cfg (m ++ segsText post ++ (pqText ps ++ r)) "vtext" = .error e ∧
          e.isHpe = true) ∧
      OptCfws post (pqText ps ++ r) ∧
      (post = [] → pqText ps ++ r = [] ∨ headIs isAtomEnd (pqText ps ++ r) = true) ∧ PQOk cfg ps r
  | .dot :: ps, r => PQOk cfg ps r
  | .cf gs :: ps, r => gs ≠ [] ∧ SegsOk gs ∧ Follows gs (pqText ps ++ r) ∧
      (pqText ps ++ r = [] ∨ headIs (fun c => isSpecial c && c != 34) (pqText ps ++ r) = true) ∧
      PQOk cfg ps r

/-- `DOT` for a period, the `Atom` of an atom, the `CFWSList` of CFWS. -/
def PQIs : List PQ → List Tok → Prop
  | [], ts => ts = []
  | .atom pre m post :: ps, ts => ∃ ds kpre kpost ts',
      ts = .node .atom "atom" (kpre ++ .term .val m "atext" ds :: kpost) [] [] :: ts' ∧
      XtextDefects m ds ∧ CfwsToks pre kpre ∧ CfwsToks post kpost ∧ PQIs ps ts'
  | .dot :: ps, ts => ∃ ts', ts = DOT :: ts' ∧ PQIs ps ts'
  | .cf gs :: ps, ts => ∃ cs ts', ts = .node .cfws "cfws" cs [] [] :: ts' ∧ SegToks gs cs ∧ PQIs ps ts'

def cwaD : Defect := obsoleteHeader (S "comment found without atom")

/-- "period in 'phrase'" per period, "comment found without atom" per CFWS piece, in order. -/
def pqDefects : List PQ → List Defect
  | [] => []
  | .atom .. :: ps => pqDefects ps
  | .dot :: ps => periodD :: pqDefects ps
  | .cf _ :: ps => cwaD :: pqDefects ps

def pqFuel (ps : List PQ) (n : Nat) : Prop :=
  ps.length < n ∧
  (∀ pre m post, PQ.atom pre m post ∈ ps → (segsText pre ++ segsText post).length + ps.length < n) ∧
  (∀ gs, PQ.cf gs ∈ ps → (segsText gs).length + ps.length < n)

theorem pqFuel_tail {p : PQ} {ps : List PQ} {n : Nat} (h : pqFuel (p :: ps) (n + 1)) : pqFuel ps n := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [List.length_cons] at h1 h2 h3
  exact ⟨by omega, fun a b c hm => by have := h2 a b c (by simp [hm]); omega,
    fun gs hm => by have := h3 gs (by simp [hm]); omega⟩

/-- `get_word` refuses CFWS that nothing or a special other than `"` follows. -/
theorem word_cf (cfg : Cfg) (n : Nat) {gs : List Seg} {X : Str} (hne : gs ≠ []) (hok : SegsOk gs)
    (hf : Follows gs X) (hX : X = [] ∨ headIs (fun c => isSpecial c && c != 34) X = true)
    (hn : (segsText gs).length < n) : ∃ m, getWord cfg n (segsText gs ++ X) = .error (.hpe m) := by
  rcases hX with rfl | hX
  · exact ⟨_, by simpa using wordSpec_proven.2.1 cfg n gs hne hok hf hn⟩
  · exact ⟨_, wordSpec_proven.2.2.1 cfg n gs X (.inr ⟨hne, hok, hf⟩) hn hX⟩

theorem phraseLoopQ (cfg : Cfg) (r : Str) :
    ∀ (ps : List PQ) (n : Nat) (K : List Tok) (ds : List Defect), PQOk cfg ps r → pqFuel ps n →
      ∃ ts, phraseLoop cfg n (pqText ps ++ r) (.node .phrase "phrase" K ds []) =
          phraseLoop cfg (n - ps.length) r (.node .phrase "phrase" (K ++ ts) (ds ++ pqDefects ps) []) ∧
        PQIs ps ts
  | [], n, K, ds, _, _ => ⟨[], by simp [pqText, pqDefects], rfl⟩
  | .dot :: ps, n, K, ds, hok, hf => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hf.1; simp at this; omega⟩
    obtain ⟨ts, h1, h2⟩ := phraseLoopQ cfg r ps m (K ++ [DOT]) (ds ++ [periodD]) hok (pqFuel_tail hf)
    refine ⟨DOT :: ts, ?_, ts, rfl, h2⟩
    simp only [pqText, PQ.text, List.cons_append, List.nil_append]
    simp only [phraseLoop, show isPhraseEnd 46 = false from rfl, show (46 == 46) = true from rfl,
      Bool.false_eq_true, ↓reduceIte, Tok.push, Tok.addDefect]
    simp only [periodD] at h1
    rw [h1]
    simp [pqDefects, periodD]
  | .atom pre mm post :: ps, n, K, ds, ⟨h1, h2, h3, h4, h5, hps⟩, hf => by
    have hl := hf.2.1 pre mm post (by simp)
    simp only [List.length_cons] at hl
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨dd, kpre, kpost, e1, e2, e3, e4⟩ := wordSpec_proven.2.2.2.1 cfg m pre mm post
      (pqText ps ++ r) h1 h2 h3 h4 h5 (by omega)
    obtain ⟨ts, f1, f2⟩ := phraseLoopQ cfg r ps m
      (K ++ [Tok.node .atom "atom" (kpre ++ .term .val mm "atext" dd :: kpost) [] []]) ds hps (pqFuel_tail hf)
    refine ⟨Tok.node .atom "atom" (kpre ++ .term .val mm "atext" dd :: kpost) [] [] :: ts, ?_,
      dd, kpre, kpost, ts, rfl, e2, e3, e4, f2⟩
    obtain ⟨c, t, hct, hc1, hc2⟩ := atom_head h1 h2 (segsText post ++ (pqText ps ++ r))
    have hv : pqText (.atom pre mm post :: ps) ++ r = c :: t := by
      rw [← hct]; simp [pqText, PQ.text]
    rw [hv]
    have hc2' : (c == 46) = false := by simpa using hc2
    simp only [phraseLoop, hc1, hc2', Bool.false_eq_true, ↓reduceIte]
    have e1' : getWord cfg m (c :: t) = .ok (Tok.node .atom "atom" (kpre ++ .term .val mm "atext" dd :: kpost) [] [], pqText ps ++ r) := by
      rw [← hct]; simpa [List.append_assoc] using e1
    rw [e1']
    simp only [bind, Except.bind, Tok.kids, ewAfterEw_atom e3, Bool.false_eq_true, ↓reduceIte, pure,
      Except.pure, Tok.push]
    rw [f1]
    simp [pqDefects]
  | .cf gs :: ps, n, K, ds, ⟨hne, hok, hfo, hX, hps⟩, hf => by
    have hl := hf.2.2 gs (by simp)
    simp only [List.length_cons] at hl
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨cs, c1, c2, _⟩ := cfwsSpec_proven.1 m gs (pqText ps ++ r) hne hok hfo (by omega)
    obtain ⟨c, t, hct, hc⟩ := segs_head hne hok (pqText ps ++ r)
    obtain ⟨msg, hw⟩ := word_cf cfg m hne hok hfo hX (by omega)
    obtain ⟨ts, f1, f2⟩ := phraseLoopQ cfg r ps m (K ++ [.node .cfws "cfws" cs [] []]) (ds ++ [cwaD])
      hps (pqFuel_tail hf)
    refine ⟨.node .cfws "cfws" cs [] [] :: ts, ?_, cs, ts, rfl, c2, f2⟩
    have hv : pqText (.cf gs :: ps) ++ r = c :: t := by rw [← hct]; simp [pqText, PQ.text]
    rw [hv]
    have hpe : isPhraseEnd c = false := by
      cases h : isPhraseEnd c
      · rfl
      · rw [(phraseEnd_facts h).2.2.1] at hc; cases hc
    have h46 : (c == 46) = false := by
      cases h : (c == 46)
      · rfl
      · simp at h; subst h; cases hc
    rw [hct] at hw c1
    simp only [phraseLoop, hpe, h46, Bool.false_eq_true, ↓reduceIte, hw, EExc.isHpe, hc,
      Bool.and_self, c1, bind, Except.bind, Tok.addDefect, Tok.push]
    simp only [cwaD] at f1
    rw [f1]
    simp [pqDefects, cwaD]

theorem phraseLoop_end (cfg : Cfg) {k : Nat} (hk : 0 < k) {r : Str}
    (hr : r = [] ∨ headIs isPhraseEnd r = true) (p : Tok) : phraseLoop cfg k r p = .ok (p, r) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rcases hr with rfl | hr
  · rfl
  · cases r with
    | nil => rfl
    | cons c t =>
      simp only [headIs] at hr
      simp only [phraseLoop, hr, ↓reduceIte]
      rfl

/-- The re-raise (:1489-1490), and the exceptions the `except HeaderParseError` does not catch:
`get_word` raising another exception there propagates, also after CFWS. -/
theorem phraseLoop_raise (cfg : Cfg) {k : Nat} {pre : List Seg} {u : Str} {e : EExc}
    (hpre : OptCfws pre u) (hs : startsWith u (S "=?") = true)
    (hew : getEncodedWord cfg u "vtext" = .error e) (he : e.isHpe = false)
    (hk : (segsText pre).length + 1 < k) (p : Tok) :
    phraseLoop cfg k (segsText pre ++ u) p = .error e := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hw := wordSpec_proven.2.2.2.2.2.1 cfg j pre u e hpre hs hew he (by omega)
  obtain ⟨u', rfl⟩ := startsWith_eq_head hs
  obtain ⟨c, t, hct, hc1, hc2⟩ : ∃ c t, segsText pre ++ 61 :: 63 :: u' = c :: t ∧
      isPhraseEnd c = false ∧ (c == 46) = false := by
    rcases hpre with ⟨rfl, _⟩ | ⟨hne, hok, _⟩
    · exact ⟨61, 63 :: u', rfl, rfl, rfl⟩
    · obtain ⟨c, t, hct, hc⟩ := segs_head hne hok (61 :: 63 :: u')
      refine ⟨c, t, hct, ?_, ?_⟩
      · cases h : isPhraseEnd c
        · rfl
        · rw [(phraseEnd_facts h).2.2.1] at hc; cases hc
      · cases h : (c == 46)
        · rfl
        · simp at h; subst h; cases hc
  rw [hct] at hw ⊢
  simp only [phraseLoop, hc1, hc2, Bool.false_eq_true, ↓reduceIte, hw, he, Bool.false_and]
  rfl

/-- The first refusal of `get_word` on pieces that start with a period or with CFWS. -/
def PQStart : List PQ → Prop
  | .dot :: _ => True
  | .cf _ :: _ => True
  | _ => False

/-- `phrase = 1*word / obs-phrase`, `obs-phrase = word *(word / "." / CFWS)` (docstring
:1448-1449), with CFWS that no word follows. For every `_ew.decode` (`cfg`), on pieces `ps`
(`PQ`: atoms `[CFWS] atext [CFWS]`, periods, and CFWS followed by nothing or a special other than
`"`, e.g. `a. (c).b`):
* after a first word (`PW`) and before a rest `r` that is empty or starts with a `PHRASE_ENDS`
  character, it gives `r` and the `Phrase` of the first word's `Atom`, then `DOT`, the `Atom` or the
  `CFWSList` of each piece, with "period in 'phrase'" per period and "comment found without atom"
  per CFWS piece, in order (:1467-1471, :1484-1488);
* pieces starting with a period or CFWS (`PQStart`, the docstring's "phrase that starts with CFWS
  followed by a dot") give the same without a first word, led by "phrase does not start with word";
* after a first word and pieces, CFWS `pre` (or none) and an encoded word on which `_ew.decode`
  raises another exception than `HeaderParseError`: it raises that exception, both where the
  `except HeaderParseError` is not reached and where the CFWS arm is not taken (:1489-1490).
Quoted strings are not among the pieces here. -/
def PhraseCfwsSpec : Prop :=
  (∀ (cfg : Cfg) (n : Nat) (w : PW) (ps : List PQ) (r : Str),
    w.Ok cfg (pqText ps ++ r) → PQOk cfg ps r → (r = [] ∨ headIs isPhraseEnd r = true) →
    w.fuel < n → pqFuel ps n →
    ∃ t0 ts, getPhrase cfg n (w.text ++ pqText ps ++ r) =
        .ok (.node .phrase "phrase" (t0 :: ts) (pqDefects ps) [], r) ∧
      w.Is cfg (pqText ps ++ r) t0 ∧ PQIs ps ts) ∧
  (∀ (cfg : Cfg) (n : Nat) (ps : List PQ) (r : Str), PQStart ps →
    PQOk cfg ps r → (r = [] ∨ headIs isPhraseEnd r = true) → pqFuel ps n →
    ∃ ts, getPhrase cfg n (pqText ps ++ r) =
        .ok (.node .phrase "phrase" ts (startD :: pqDefects ps) [], r) ∧ PQIs ps ts) ∧
  (∀ (cfg : Cfg) (n : Nat) (w : PW) (ps : List PQ) (pre : List Seg) (u : Str) (e : EExc),
    w.Ok cfg (pqText ps ++ (segsText pre ++ u)) → PQOk cfg ps (segsText pre ++ u) → OptCfws pre u →
    startsWith u (S "=?") = true → getEncodedWord cfg u "vtext" = .error e → e.isHpe = false →
    w.fuel < n → pqFuel ps n → (segsText pre).length + ps.length + 1 < n →
    getPhrase cfg n (w.text ++ pqText ps ++ segsText pre ++ u) = .error e)

theorem phraseCfwsSpec_proven : PhraseCfwsSpec := by
  refine ⟨?_, ?_, ?_⟩
  · intro cfg n w ps r hw hps hr hf1 hf2
    obtain ⟨t0, e1, e2⟩ := pw_word cfg n w _ hw hf1
    obtain ⟨ts, f1, f2⟩ := phraseLoopQ cfg r ps n [t0] [] hps hf2
    refine ⟨t0, ts, ?_, e2, f2⟩
    unfold getPhrase
    rw [List.append_assoc, e1]
    simp only [mkL, LC.defTy, Tok.push, List.nil_append]
    rw [f1, phraseLoop_end cfg (by have := hf2.1; omega) hr]
    simp
  · intro cfg n ps r hst hps hr hf
    obtain ⟨ts, f1, f2⟩ := phraseLoopQ cfg r ps n [] [startD] hps hf
    refine ⟨ts, ?_, f2⟩
    have hw : ∃ m, getWord cfg n (pqText ps ++ r) = .error (.hpe m) := by
      match ps, hst, hps, hf with
      | .dot :: ps', _, _, hf =>
        have := wordSpec_proven.2.2.1 cfg n [] (pqText (.dot :: ps') ++ r) (.inl ⟨rfl, rfl⟩)
          (by have := hf.1; simp [segsText]; omega) (by simp [pqText, PQ.text, headIs]; decide)
        exact ⟨_, by simpa [segsText] using this⟩
      | .cf gs :: ps', _, ⟨hne, hok, hfo, hX, _⟩, hf =>
        have := word_cf cfg n hne hok hfo hX (by have := hf.2.2 gs (by simp); omega)
        simpa [pqText, PQ.text] using this
    obtain ⟨m, hw⟩ := hw
    unfold getPhrase
    rw [hw]
    simp only [EExc.isHpe, ↓reduceIte, mkL, LC.defTy, Tok.addDefect, List.nil_append]
    simp only [startD, List.nil_append, List.singleton_append] at f1 ⊢
    rw [f1, phraseLoop_end cfg (by have := hf.1; omega) hr]
  · intro cfg n w ps pre u e hw hps hpre hs hew he hf1 hf2 hf3
    obtain ⟨t0, e1, -⟩ := pw_word cfg n w _ hw hf1
    obtain ⟨ts, f1, -⟩ := phraseLoopQ cfg (segsText pre ++ u) ps n [t0] [] hps hf2
    unfold getPhrase
    rw [List.append_assoc, List.append_assoc, e1]
    simp only [mkL, LC.defTy, Tok.push, List.nil_append]
    rw [f1, phraseLoop_raise cfg hpre hs hew he (by omega)]

/-! ## Linear whitespace between two encoded words -/

/-- The first word's `Atom` after the splice: its trailing `CFWSList` replaced by
`EWWhiteSpaceTerminal(phrase[-1], 'fws')`, built from the whole atom (:1483). -/
def ewSpliced (t1 : Tok) (w : Str) : Tok :=
  let a := Tok.node .atom "atom" [t1, .node .cfws "cfws" [WT w "fws"] [] []] [] []
  .node .atom "atom" [t1, ewws a] [] []

/-- "linear ws between ews needs special handling" (:1482). For every `_ew.decode` (`cfg`), two
encoded words `e1`, `e2` that `get_encoded_word` reads, separated by a whitespace run `w` and
followed by CFWS `post` and a rest `r` that is empty or starts with a `PHRASE_ENDS` character:
`get_phrase` gives `r` and a `Phrase` of two `Atom`s, the first holding the first `EncodedWord`
and `EWWhiteSpaceTerminal(<the first atom>, 'fws')` in place of the `CFWSList` of `w`
(:1474-1483), the second the second `EncodedWord` and `post`'s CFWSList. -/
def PhraseEwSpliceSpec : Prop :=
  ∀ (cfg : Cfg) (n : Nat) (e1 w e2 : Str) (post : List Seg) (r : Str) (t1 t2 : Tok),
    startsWith e1 (S "=?") = true → startsWith e2 (S "=?") = true → WsSeg w →
    getEncodedWord cfg (e1 ++ w ++ e2 ++ segsText post ++ r) "vtext" = .ok (t1, w ++ e2 ++ segsText post ++ r) →
    getEncodedWord cfg (e2 ++ segsText post ++ r) "vtext" = .ok (t2, segsText post ++ r) →
    OptCfws post r → (r = [] ∨ headIs isPhraseEnd r = true) → w.length + (segsText post).length + 2 < n →
    ∃ kpost, getPhrase cfg n (e1 ++ w ++ e2 ++ segsText post ++ r) =
        .ok (.node .phrase "phrase" [ewSpliced t1 w, .node .atom "atom" (t2 :: kpost) [] []] [] [], r) ∧
      CfwsToks post kpost

theorem phraseEwSpliceSpec_proven : PhraseEwSpliceSpec := by
  intro cfg n e1 w e2 post r t1 t2 hs1 hs2 hw h1 h2 hpost hr hn
  obtain ⟨e2', rfl⟩ := startsWith_eq_head hs2
  obtain ⟨e1', rfl⟩ := startsWith_eq_head hs1
  have hws : OptCfws [.ws w] (61 :: 63 :: e2' ++ segsText post ++ r) := by
    refine .inr ⟨by simp, ⟨hw, by simp, trivial⟩, .inr ⟨by simp [headIs]; decide, fun _ => by
      simp [headIs]; decide⟩⟩
  obtain ⟨kpre1, kpost1, w1, w2, w3⟩ := wordSpec_proven.2.2.2.2.1 cfg n [] (61 :: 63 :: e1' ++ w ++
    (61 :: 63 :: e2' ++ segsText post ++ r)) t1 [.ws w] (61 :: 63 :: e2' ++ segsText post ++ r)
    (.inl ⟨rfl, rfl⟩) rfl (by simpa [segsText, Seg.text, List.append_assoc] using h1) hws
    (by simp [segsText, Seg.text]; omega)
  simp only [CfwsToks] at w2; subst w2
  obtain ⟨cs, rfl, hcs⟩ := w3
  have hcs' : cs = [WT w "fws"] := by
    match cs, hcs with
    | [k], ⟨hk, _⟩ => simp only [SegTok] at hk; rw [hk]
  subst hcs'
  obtain ⟨n1, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨kpre2, kpost2, v1, v2, v3⟩ := wordSpec_proven.2.2.2.2.1 cfg n1 [] (61 :: 63 :: e2' ++
    segsText post ++ r) t2 post r (.inl ⟨rfl, rfl⟩) rfl (by simpa [List.append_assoc] using h2) hpost
    (by simp [segsText]; omega)
  simp only [CfwsToks] at v2; subst v2
  refine ⟨kpost2, ?_, v3⟩
  obtain ⟨ks1, ds1, a1, rfl⟩ := ew_node h1
  obtain ⟨ks2, ds2, a2, rfl⟩ := ew_node h2
  unfold getPhrase
  simp only [segsText, List.nil_append, List.append_assoc, List.cons_append] at w1 v1 ⊢
  rw [w1]
  simp only [mkL, LC.defTy, Tok.push, List.nil_append]
  simp only [phraseLoop, show isPhraseEnd 61 = false from rfl, show (61 == 46) = false from rfl,
    Bool.false_eq_true, ↓reduceIte]
  rw [v1]
  simp only [bind, Except.bind]
  have hx : ewAfterEw (Tok.node .atom "atom" (Tok.node .encodedWord "encoded-word" ks2 ds2 a2 :: kpost2) [] [])
      [Tok.node .atom "atom" [Tok.node .encodedWord "encoded-word" ks1 ds1 a1,
        Tok.node .cfws "cfws" [WT w "fws"] [] []] [] []] = .ok true := rfl
  simp only [Tok.kids]
  rw [hx]
  simp only [↓reduceIte, pure, Except.pure, Tok.kids, Tok.setKids, Tok.push]
  rw [phraseLoop_end cfg (by omega) hr]
  rfl

end PyLean.TextLibs.Email

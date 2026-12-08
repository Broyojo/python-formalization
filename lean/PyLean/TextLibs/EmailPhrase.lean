import PyLean.TextLibs.EmailAngle2

/-!
`get_phrase` (:1447-1493) and `get_display_name` (:1791-1803) of
`Lib/email/_header_value_parser.py` (CPython 3.15.2) on phrases made of atoms and periods, the
first word possibly an encoded word, in the shape of `EmailWords.lean`.
-/

namespace PyLean.TextLibs.Email

open PyLean.UnicodeObj

/-- The first word of a phrase: `[CFWS] atext [CFWS]`, or `[CFWS] encoded-word [CFWS]`. -/
inductive PW where
  | atom (pre : List Seg) (m : Str) (post : List Seg)
  | ew (pre : List Seg) (e : Str) (post : List Seg)

def PW.text : PW → Str
  | .atom pre m post => segsText pre ++ m ++ segsText post
  | .ew pre e post => segsText pre ++ e ++ segsText post

/-- The word is what `get_word` takes from `text ++ X` (as `WordSpec`). -/
def PW.Ok (cfg : Cfg) : PW → Str → Prop
  | .atom pre m post, X => OptCfws pre m ∧ AtextRun m ∧
      (startsWith m (S "=?") = false ∨
        ∃ e, getEncodedWord cfg (m ++ segsText post ++ X) "vtext" = .error e ∧ e.isHpe = true) ∧
      OptCfws post X ∧ (post = [] → X = [] ∨ headIs isAtomEnd X = true)
  | .ew pre e post, X => OptCfws pre e ∧ startsWith e (S "=?") = true ∧
      (∃ t, getEncodedWord cfg (e ++ segsText post ++ X) "vtext" = .ok (t, segsText post ++ X)) ∧
      OptCfws post X

def PW.fuel : PW → Nat
  | .atom pre _ post => (segsText pre ++ segsText post).length
  | .ew pre _ post => (segsText pre ++ segsText post).length

/-- The `Atom` `get_word` makes of the word. -/
def PW.Is (cfg : Cfg) : PW → Str → Tok → Prop
  | .atom pre m post, _, tok => ∃ ds kpre kpost,
      tok = .node .atom "atom" (kpre ++ .term .val m "atext" ds :: kpost) [] [] ∧
      XtextDefects m ds ∧ CfwsToks pre kpre ∧ CfwsToks post kpost
  | .ew pre e post, X, tok => ∃ t kpre kpost,
      getEncodedWord cfg (e ++ segsText post ++ X) "vtext" = .ok (t, segsText post ++ X) ∧
      tok = .node .atom "atom" (kpre ++ t :: kpost) [] [] ∧ CfwsToks pre kpre ∧ CfwsToks post kpost

theorem pw_word (cfg : Cfg) (n : Nat) (w : PW) (X : Str) (hw : w.Ok cfg X) (hn : w.fuel < n) :
    ∃ tok, getWord cfg n (w.text ++ X) = .ok (tok, X) ∧ w.Is cfg X tok := by
  cases w with
  | atom pre m post =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := hw
    obtain ⟨ds, kpre, kpost, e1, e2, e3, e4⟩ := wordSpec_proven.2.2.2.1 cfg n pre m post X h1 h2 h3 h4 h5 hn
    exact ⟨_, by simpa [PW.text, List.append_assoc] using e1, ds, kpre, kpost, rfl, e2, e3, e4⟩
  | ew pre e post =>
    obtain ⟨h1, h2, ⟨t, h3⟩, h4⟩ := hw
    obtain ⟨e', rfl⟩ := startsWith_eq_head h2
    obtain ⟨kpre, kpost, e1, e2, e3⟩ := wordSpec_proven.2.2.2.2.1 cfg n pre
      (61 :: 63 :: e' ++ segsText post ++ X) t post X (by simpa [List.append_assoc] using optCfws_append (by simp) h1 (segsText post ++ X))
      rfl (by simpa [List.append_assoc] using h3) h4 hn
    refine ⟨_, ?_, t, kpre, kpost, h3, rfl, e2, e3⟩
    simpa [PW.text, List.append_assoc] using e1

/-- A piece of a phrase after its first word: `[CFWS] atext [CFWS]`, or a period. -/
inductive PP where
  | atom (pre : List Seg) (m : Str) (post : List Seg)
  | dot

def PP.text : PP → Str
  | .atom pre m post => segsText pre ++ m ++ segsText post
  | .dot => [46]

def ppsText : List PP → Str
  | [] => []
  | p :: ps => p.text ++ ppsText ps

/-- The pieces are what the loop of `get_phrase` takes, and the phrase ends at `r`: nothing or a
`PHRASE_ENDS` character. -/
def PPOk (cfg : Cfg) : List PP → Str → Prop
  | [], r => r = [] ∨ headIs isPhraseEnd r = true
  | .atom pre m post :: ps, r => OptCfws pre m ∧ AtextRun m ∧
      (startsWith m (S "=?") = false ∨
        ∃ e, getEncodedWord cfg (m ++ segsText post ++ (ppsText ps ++ r)) "vtext" = .error e ∧
          e.isHpe = true) ∧
      OptCfws post (ppsText ps ++ r) ∧
      (post = [] → ppsText ps ++ r = [] ∨ headIs isAtomEnd (ppsText ps ++ r) = true) ∧ PPOk cfg ps r
  | .dot :: ps, r => PPOk cfg ps r

/-- `DOT` for a period, the `Atom` `get_word` makes for an atom. -/
def PPIs : List PP → List Tok → Prop
  | [], ts => ts = []
  | .atom pre m post :: ps, ts => ∃ ds kpre kpost ts', ts = .node .atom "atom" (kpre ++ .term .val m "atext" ds :: kpost) [] [] :: ts' ∧
      XtextDefects m ds ∧ CfwsToks pre kpre ∧ CfwsToks post kpost ∧ PPIs ps ts'
  | .dot :: ps, ts => ∃ ts', ts = DOT :: ts' ∧ PPIs ps ts'

def periodD : Defect := obsoleteHeader (S "period in 'phrase'")
def startD : Defect := invalidHeader (S "phrase does not start with word")

/-- One "period in 'phrase'" per period. -/
def periods : List PP → List Defect
  | [] => []
  | .atom .. :: ps => periods ps
  | .dot :: ps => periodD :: periods ps

def ppFuel (ps : List PP) (n : Nat) : Prop :=
  ps.length < n ∧ ∀ pre m post, PP.atom pre m post ∈ ps → (segsText pre ++ segsText post).length + ps.length < n

theorem ewAfterEw_atom {pre : List Seg} {kpre : List Tok} (hk : CfwsToks pre kpre) (m : Str)
    (ds : List Defect) (kpost ks : List Tok) :
    ewAfterEw (.node .atom "atom" (kpre ++ .term .val m "atext" ds :: kpost) [] []) ks = .ok false := by
  cases pre with
  | nil => simp only [CfwsToks] at hk; subst hk; rfl
  | cons g gs => obtain ⟨cs, rfl, _⟩ := hk; rfl

theorem atom_head {pre : List Seg} {m : Str} (hpre : OptCfws pre m) (hm : AtextRun m) (X : Str) :
    ∃ c t, segsText pre ++ m ++ X = c :: t ∧ isPhraseEnd c = false ∧ c ≠ 46 := by
  have hne : segsText pre ++ m ++ X ≠ [] := by have := hm.1; simp_all
  obtain ⟨c, t, hct⟩ := List.exists_cons_of_ne_nil hne
  refine ⟨c, t, hct, ?_, ?_⟩
  · have := headIs_pre hpre (p := isPhraseEnd) (fun c hc => by
      cases h : isPhraseEnd c
      · rfl
      · rw [(phraseEnd_facts h).2.2.1] at hc; cases hc)
      (by obtain ⟨c', t', h', h1, h2, _⟩ := atext_head hm []
          simp only [List.append_nil] at h'; rw [h']
          simp only [headIs, isPhraseEnd, h2, Bool.false_and]) hm.1 X
    rw [hct] at this; simpa [headIs] using this
  · have := headIs_pre hpre (p := (· == 46)) (fun c hc => by
      cases h : (c == 46)
      · rfl
      · simp at h; subst h; cases hc)
      (by obtain ⟨c', t', h', h1, h2, _⟩ := atext_head hm []
          simp only [List.append_nil] at h'; rw [h']
          simp only [headIs]
          cases h : (c' == 46)
          · rfl
          · simp at h; subst h; exact absurd h2 (by decide)) hm.1 X
    rw [hct] at this; simpa [headIs] using this

theorem phraseLoop_ok (cfg : Cfg) (r : Str) :
    ∀ (ps : List PP) (n : Nat) (K : List Tok) (ds : List Defect), PPOk cfg ps r → ppFuel ps n → 0 < n →
      ∃ ts, phraseLoop cfg n (ppsText ps ++ r) (.node .phrase "phrase" K ds []) =
        .ok (.node .phrase "phrase" (K ++ ts) (ds ++ periods ps) [], r) ∧ PPIs ps ts
  | [], n, K, ds, hr, _, hn => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    refine ⟨[], ?_, rfl⟩
    simp only [ppsText, List.nil_append, List.append_nil, periods]
    rcases hr with rfl | hr
    · rfl
    · cases r with
      | nil => rfl
      | cons c t =>
        simp only [headIs] at hr
        simp only [phraseLoop, hr, ↓reduceIte]
        rfl
  | .dot :: ps, n, K, ds, hok, hf, hn => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨ts, h1, h2⟩ := phraseLoop_ok cfg r ps m (K ++ [DOT]) (ds ++ [periodD]) hok
      ⟨by have := hf.1; simp at this; omega, fun pre mm post hm => by
        have := hf.2 pre mm post (by simp [hm]); simp only [List.length_cons] at this; omega⟩
      (by have := hf.1; simp at this; omega)
    refine ⟨DOT :: ts, ?_, ts, rfl, h2⟩
    simp only [ppsText, PP.text, List.cons_append, List.nil_append]
    simp only [phraseLoop, show isPhraseEnd 46 = false from rfl, show (46 == 46) = true from rfl,
      Bool.false_eq_true, ↓reduceIte, Tok.push, Tok.addDefect]
    simp only [periodD] at h1
    rw [h1]
    simp [periods, periodD]
  | .atom pre mm post :: ps, n, K, ds, ⟨h1, h2, h3, h4, h5, hps⟩, hf, hn => by
    have hl := hf.2 pre mm post (by simp)
    simp only [List.length_cons] at hl
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨dd, kpre, kpost, e1, e2, e3, e4⟩ := wordSpec_proven.2.2.2.1 cfg m pre mm post
      (ppsText ps ++ r) h1 h2 h3 h4 h5 (by omega)
    obtain ⟨ts, f1, f2⟩ := phraseLoop_ok cfg r ps m (K ++ [Tok.node .atom "atom" (kpre ++ .term .val mm "atext" dd :: kpost) [] []]) ds hps
      ⟨by have := hf.1; simp at this; omega, fun pre' mm' post' hm' => by
        have := hf.2 pre' mm' post' (by simp [hm']); simp only [List.length_cons] at this; omega⟩
      (by have := hf.1; simp at this; omega)
    refine ⟨Tok.node .atom "atom" (kpre ++ .term .val mm "atext" dd :: kpost) [] [] :: ts, ?_, dd, kpre, kpost, ts, rfl, e2, e3, e4, f2⟩
    obtain ⟨c, t, hct, hc1, hc2⟩ := atom_head h1 h2 (segsText post ++ (ppsText ps ++ r))
    have hv : ppsText (.atom pre mm post :: ps) ++ r = c :: t := by
      rw [← hct]; simp [ppsText, PP.text]
    rw [hv]
    have hc2' : (c == 46) = false := by simpa using hc2
    simp only [phraseLoop, hc1, hc2', Bool.false_eq_true, ↓reduceIte]
    have e1' : getWord cfg m (c :: t) = .ok (Tok.node .atom "atom" (kpre ++ .term .val mm "atext" dd :: kpost) [] [], ppsText ps ++ r) := by
      rw [← hct]; simpa [List.append_assoc] using e1
    rw [e1']
    simp only [bind, Except.bind, Tok.kids, ewAfterEw_atom e3, Bool.false_eq_true, ↓reduceIte, pure,
      Except.pure, Tok.push]
    rw [f1]
    simp [periods]

def phraseFuel (w : PW) (ps : List PP) (n : Nat) : Prop := w.fuel < n ∧ ppFuel ps n

/-- `phrase = 1*word / obs-phrase`, `obs-phrase = word *(word / "." / CFWS)` (docstring
:1448-1449). For every `_ew.decode` (`cfg`), on a phrase of atoms and periods (`PP`, each atom
`[CFWS] atext [CFWS]`) ending at a rest `r` that is empty or starts with a `PHRASE_ENDS`
character:
* after a first word (`PW`: an atom, or an encoded word `get_encoded_word` reads), it gives `r`
  and the `Phrase` of the first word's `Atom`, then `DOT` for each period and the `Atom` of each
  atom, with one "period in 'phrase'" per period (:1467-1471);
* starting with a period, it gives the same without a first word, the defects led by
  "phrase does not start with word" (:1463-1465: "We also accept a phrase that starts with ...
  a dot; this is registered as an InvalidHeaderDefect");
* when `get_encoded_word` raises another exception than `HeaderParseError` on the first word,
  it raises it.
Not covered here: quoted strings, encoded words after the first word (the `EWWhiteSpaceTerminal`
splice of :1474-1483), and CFWS that no word follows (:1484-1488). -/
def PhraseSpec : Prop :=
  (∀ (cfg : Cfg) (n : Nat) (w : PW) (ps : List PP) (r : Str),
    w.Ok cfg (ppsText ps ++ r) → PPOk cfg ps r → phraseFuel w ps n →
    ∃ t0 ts, getPhrase cfg n (w.text ++ ppsText ps ++ r) =
        .ok (.node .phrase "phrase" (t0 :: ts) (periods ps) [], r) ∧
      w.Is cfg (ppsText ps ++ r) t0 ∧ PPIs ps ts) ∧
  (∀ (cfg : Cfg) (n : Nat) (ps : List PP) (r : Str), PPOk cfg (.dot :: ps) r → ppFuel (.dot :: ps) n →
    ∃ ts, getPhrase cfg n (ppsText (.dot :: ps) ++ r) =
        .ok (.node .phrase "phrase" ts (startD :: periods (.dot :: ps)) [], r) ∧ PPIs (.dot :: ps) ts) ∧
  (∀ (cfg : Cfg) (n : Nat) (pre : List Seg) (u : Str) (e : EExc),
    OptCfws pre u → startsWith u (S "=?") = true → getEncodedWord cfg u "vtext" = .error e →
    e.isHpe = false → (segsText pre).length < n → getPhrase cfg n (segsText pre ++ u) = .error e)

theorem phraseSpec_proven : PhraseSpec := by
  refine ⟨?_, ?_, ?_⟩
  · intro cfg n w ps r hw hps hf
    obtain ⟨t0, e1, e2⟩ := pw_word cfg n w _ hw hf.1
    have hn : 0 < n := by have := hf.2.1; omega
    obtain ⟨ts, f1, f2⟩ := phraseLoop_ok cfg r ps n [t0] [] hps hf.2 hn
    refine ⟨t0, ts, ?_, e2, f2⟩
    unfold getPhrase
    rw [List.append_assoc, e1]
    simpa [mkL, LC.defTy, Tok.push] using f1
  · intro cfg n ps r hps hf
    have hn : 0 < n := by have := hf.1; omega
    obtain ⟨ts, f1, f2⟩ := phraseLoop_ok cfg r (.dot :: ps) n [] [startD] hps hf hn
    refine ⟨ts, ?_, f2⟩
    have hw := wordSpec_proven.2.2.1 cfg n [] (ppsText (.dot :: ps) ++ r) (.inl ⟨rfl, rfl⟩)
      (by simp [segsText]; omega) rfl
    simp only [segsText, List.nil_append] at hw
    unfold getPhrase
    rw [hw]
    simpa [EExc.isHpe, mkL, LC.defTy, Tok.addDefect, startD] using f1
  · intro cfg n pre u e hpre hs hew he hn
    unfold getPhrase
    rw [wordSpec_proven.2.2.2.2.2.1 cfg n pre u e hpre hs hew he hn]
    simp [he]
    rfl

end PyLean.TextLibs.Email

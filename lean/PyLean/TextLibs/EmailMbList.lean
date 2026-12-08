import PyLean.TextLibs.EmailPhrase2

/-!
`get_invalid_mailbox` (:1863-1879) and `get_mailbox_list` (:1881-1935) of
`Lib/email/_header_value_parser.py` (CPython 3.15.2), over the phrases of `EmailPhrase2.lean` and
the addr-specs of `EmailAngle.lean` (no obs-local-part branch: the scope of gh-152519).
-/

namespace PyLean.TextLibs.Email

open PyLean.UnicodeObj

/-! ## `get_invalid_mailbox` -/

/-- An item of an invalid mailbox: a `PHRASE_ENDS` character, or a phrase (`PW` and `PQ`
pieces). -/
inductive IM where
  | sp (c : Nat)
  | ph (w : PW) (ps : List PQ)

def IM.text : IM → Str
  | .sp c => [c]
  | .ph w ps => w.text ++ pqText ps

def imText : List IM → Str
  | [] => []
  | i :: is => i.text ++ imText is

/-- A special is a `PHRASE_ENDS` character not in `endchars`; a phrase is what `get_phrase` reads
(`PhraseCfwsSpec`) and ends where a `PHRASE_ENDS` character or the end follows. -/
def IMOk (cfg : Cfg) (endc : Nat → Bool) : List IM → Str → Prop
  | [], _ => True
  | .sp c :: is, r => isPhraseEnd c = true ∧ endc c = false ∧ IMOk cfg endc is r
  | .ph w ps :: is, r => w.Ok cfg (pqText ps ++ (imText is ++ r)) ∧ PQOk cfg ps (imText is ++ r) ∧
      (imText is ++ r = [] ∨ headIs isPhraseEnd (imText is ++ r) = true) ∧ IMOk cfg endc is r

/-- `ValueTerminal(c, 'misplaced-special')` for a special, the `Phrase` for a phrase. -/
def IMIs (cfg : Cfg) : List IM → Str → List Tok → Prop
  | [], _, ts => ts = []
  | .sp c :: is, r, ts => ∃ ts', ts = VT [c] "misplaced-special" :: ts' ∧ IMIs cfg is r ts'
  | .ph w ps :: is, r, ts => ∃ t0 pts ts', ts = .node .phrase "phrase" (t0 :: pts) (pqDefects ps) [] :: ts' ∧
      w.Is cfg (pqText ps ++ (imText is ++ r)) t0 ∧ PQIs ps pts ∧ IMIs cfg is r ts'

theorem pqFuel_mono {ps : List PQ} {a b : Nat} (h : pqFuel ps a) (hab : a ≤ b) : pqFuel ps b :=
  ⟨by have := h.1; omega, fun x y z hm => by have := h.2.1 x y z hm; omega,
    fun gs hm => by have := h.2.2 gs hm; omega⟩

def imFuel (is : List IM) (n : Nat) : Prop :=
  is.length < n ∧ ∀ w ps, IM.ph w ps ∈ is → w.fuel + is.length < n ∧ pqFuel ps (n - is.length)

theorem imFuel_tail {i : IM} {is : List IM} {n : Nat} (h : imFuel (i :: is) (n + 1)) : imFuel is n := by
  obtain ⟨h1, h2⟩ := h
  simp only [List.length_cons] at h1 h2
  refine ⟨by omega, fun w ps hm => ?_⟩
  obtain ⟨a, b⟩ := h2 w ps (by simp [hm])
  exact ⟨by omega, pqFuel_mono b (by omega)⟩

theorem pw_head' (cfg : Cfg) {w : PW} {X : Str} (hw : w.Ok cfg X) :
    ∃ c t, w.text ++ X = c :: t ∧ isPhraseEnd c = false := by
  cases w with
  | atom pre m post =>
    obtain ⟨h1, h2, -⟩ := hw
    obtain ⟨c, t, hct, hc, -⟩ := atom_head h1 h2 (segsText post ++ X)
    exact ⟨c, t, by rw [← hct]; simp [PW.text], hc⟩
  | ew pre e post =>
    obtain ⟨h1, h2, -⟩ := hw
    obtain ⟨e', rfl⟩ := startsWith_eq_head h2
    have hh := headIs_pre h1 (p := isPhraseEnd) (fun c hc => by
      cases h : isPhraseEnd c
      · rfl
      · rw [(phraseEnd_facts h).2.2.1] at hc; cases hc) rfl (by simp) (segsText post ++ X)
    have h' : (PW.ew pre (61 :: 63 :: e') post).text ++ X =
        segsText pre ++ 61 :: 63 :: e' ++ (segsText post ++ X) := by simp [PW.text]
    obtain ⟨c, t, hct⟩ := List.exists_cons_of_ne_nil (show segsText pre ++ 61 :: 63 :: e' ++
      (segsText post ++ X) ≠ [] by simp)
    refine ⟨c, t, by rw [h', hct], ?_⟩
    rw [hct] at hh
    simpa [headIs] using hh

theorem imEnd (cfg : Cfg) (endc : Nat → Bool) {k : Nat} (hk : 0 < k) {r : Str}
    (hr : r = [] ∨ headIs endc r = true) (im : Tok) : invalidMailboxLoop cfg endc k r im = .ok (im, r) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rcases hr with rfl | hr
  · rfl
  · cases r with
    | nil => rfl
    | cons c t =>
      simp only [headIs] at hr
      simp only [invalidMailboxLoop, hr, ↓reduceIte]
      rfl

theorem imLoop (cfg : Cfg) (endc : Nat → Bool) (hend : ∀ c, endc c = true → isPhraseEnd c = true)
    (r : Str) :
    ∀ (is : List IM) (n : Nat) (K : List Tok), IMOk cfg endc is r → imFuel is n →
      ∃ ts, invalidMailboxLoop cfg endc n (imText is ++ r) (.node .invalidMailbox "invalid-mailbox" K [] []) =
          invalidMailboxLoop cfg endc (n - is.length) r (.node .invalidMailbox "invalid-mailbox" (K ++ ts) [] []) ∧
        IMIs cfg is r ts
  | [], n, K, _, _ => ⟨[], by simp [imText], rfl⟩
  | .sp c :: is, n, K, ⟨h1, h2, hok⟩, hf => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hf.1; simp at this; omega⟩
    obtain ⟨ts, f1, f2⟩ := imLoop cfg endc hend r is m (K ++ [VT [c] "misplaced-special"]) hok
      (imFuel_tail hf)
    refine ⟨VT [c] "misplaced-special" :: ts, ?_, ts, rfl, f2⟩
    simp only [imText, IM.text, List.cons_append, List.nil_append]
    simp only [invalidMailboxLoop, h1, h2, Bool.false_eq_true, ↓reduceIte, Tok.push]
    rw [f1]
    simp
  | .ph w ps :: is, n, K, ⟨h1, h2, h3, hok⟩, hf => by
    obtain ⟨hl, hq⟩ := hf.2 w ps (by simp)
    simp only [List.length_cons] at hl hq
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨t0, pts, e1, e2, e3⟩ := phraseCfwsSpec_proven.1 cfg m w ps (imText is ++ r) h1 h2 h3
      (by omega) (pqFuel_mono hq (by omega))
    obtain ⟨ts, f1, f2⟩ := imLoop cfg endc hend r is m
      (K ++ [.node .phrase "phrase" (t0 :: pts) (pqDefects ps) []]) hok (imFuel_tail hf)
    refine ⟨.node .phrase "phrase" (t0 :: pts) (pqDefects ps) [] :: ts, ?_, t0, pts, ts, rfl, e2, e3, f2⟩
    obtain ⟨c, t, hct, hc⟩ := pw_head' cfg h1
    have hec : endc c = false := by
      cases h : endc c
      · rfl
      · rw [hend c h] at hc; cases hc
    have hv : imText (.ph w ps :: is) ++ r = c :: t := by
      have : w.text ++ (pqText ps ++ (imText is ++ r)) = c :: t := hct
      rw [← this]; simp [imText, IM.text]
    rw [hv]
    simp only [invalidMailboxLoop, hec, hc, Bool.false_eq_true, ↓reduceIte]
    have e1' : getPhrase cfg m (c :: t) = .ok (.node .phrase "phrase" (t0 :: pts) (pqDefects ps) [], imText is ++ r) := by
      rw [← hct]; simpa [List.append_assoc] using e1
    rw [e1']
    simp only [bind, Except.bind, Tok.push]
    rw [f1]
    simp

/-- "Read everything up to one of the chars in endchars" (docstring :1864). For every
`_ew.decode` (`cfg`) and `endchars` made of `PHRASE_ENDS` characters (both callers pass `',;'` or
`','`), on items (`IM`: `PHRASE_ENDS` characters outside `endchars`, and phrases as
`PhraseCfwsSpec` reads them) followed by a rest `r` that is empty or starts with one of
`endchars`:
* it gives `r` and an `InvalidMailbox` of `ValueTerminal(c, 'misplaced-special')` for each special
  and the `Phrase` of each phrase, with no defect of its own (:1870-1879);
* items followed by an encoded word (after optional CFWS) on which `_ew.decode` raises another
  exception than `HeaderParseError`: `get_phrase` raises it and so does `get_invalid_mailbox`. -/
def InvalidMailboxSpec : Prop :=
  (∀ (cfg : Cfg) (n : Nat) (endc : Nat → Bool) (is : List IM) (r : Str),
    (∀ c, endc c = true → isPhraseEnd c = true) → IMOk cfg endc is r →
    (r = [] ∨ headIs endc r = true) → imFuel is n →
    ∃ ts, getInvalidMailbox cfg n (imText is ++ r) endc =
        .ok (.node .invalidMailbox "invalid-mailbox" ts [] [], r) ∧ IMIs cfg is r ts) ∧
  (∀ (cfg : Cfg) (n : Nat) (endc : Nat → Bool) (is : List IM) (pre : List Seg) (u : Str) (e : EExc),
    (∀ c, endc c = true → isPhraseEnd c = true) →
    IMOk cfg endc is (segsText pre ++ u) → imFuel is n → OptCfws pre u →
    startsWith u (S "=?") = true → getEncodedWord cfg u "vtext" = .error e → e.isHpe = false →
    (segsText pre).length + is.length + 1 < n →
    getInvalidMailbox cfg n (imText is ++ segsText pre ++ u) endc = .error e)

theorem invalidMailboxSpec_proven : InvalidMailboxSpec := by
  refine ⟨?_, ?_⟩
  · intro cfg n endc is r hend hok hr hf
    obtain ⟨ts, f1, f2⟩ := imLoop cfg endc hend r is n [] hok hf
    refine ⟨ts, ?_, f2⟩
    unfold getInvalidMailbox
    simp only [mkL, LC.defTy]
    rw [f1, imEnd cfg endc (by have := hf.1; omega) hr]
    simp
  · intro cfg n endc is pre u e hend hok hf hpre hs hew he hn
    obtain ⟨ts, f1, -⟩ := imLoop cfg endc hend _ is n [] hok hf
    unfold getInvalidMailbox
    simp only [mkL, LC.defTy]
    rw [List.append_assoc, f1]
    obtain ⟨j, hj⟩ : ∃ j, n - is.length = j + 1 := ⟨n - is.length - 1, by omega⟩
    rw [hj]
    have hp := phraseSpec_proven.2.2 cfg j pre u e hpre hs hew he (by omega)
    obtain ⟨u', rfl⟩ := startsWith_eq_head hs
    obtain ⟨c, t, hct, hc1⟩ : ∃ c t, segsText pre ++ 61 :: 63 :: u' = c :: t ∧ isPhraseEnd c = false := by
      rcases hpre with ⟨rfl, _⟩ | ⟨hne, hok, _⟩
      · exact ⟨61, 63 :: u', rfl, rfl⟩
      · obtain ⟨c, t, hct, hc⟩ := segs_head hne hok (61 :: 63 :: u')
        refine ⟨c, t, hct, ?_⟩
        cases h : isPhraseEnd c
        · rfl
        · rw [(phraseEnd_facts h).2.2.1] at hc; cases hc
    have hec : endc c = false := by
      cases h : endc c
      · rfl
      · rw [hend c h] at hc1; cases hc1
    rw [hct] at hp ⊢
    simp only [invalidMailboxLoop, hec, hc1, Bool.false_eq_true, ↓reduceIte, hp]
    rfl

end PyLean.TextLibs.Email

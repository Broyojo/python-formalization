import PyLean.TextLibs.EmailAccessGen

/-!
`get_obs_local_part` (`Lib/email/_header_value_parser.py:1529-1579`, CPython 3.15.2): where the
`while` loop of :1534 stops, the remainder the function returns, and every exception it raises,
for every `_ew.decode` and every value. Earlier entries pinned the token type and the defects of a
successful call; this file pins the consumption itself.

One iteration (`OlpStep`) takes a `.` (:1535-1542), a misplaced `\` (:1543-1550), what
`get_word` consumes (:1554-1556), or, when `get_word` raises `HeaderParseError` at a
`CFWS_LEADER`, what `get_cfws` consumes (:1557-1560). The loop stops (`OlpStops`) at the end of
the value or at the first `PHRASE_ENDS` character (:90) other than `\` that no sub-getter consumed
(:1534), and that suffix is the returned remainder (:1579). `OlpFail` is a run that ends in an
exception a sub-getter raises and the loop does not catch (:1557-1560).
-/

namespace PyLean.TextLibs.Email

open PyLean.UnicodeObj

/-- The `while` condition of :1534 is false: the value is empty, or it starts with a `PHRASE_ENDS`
character other than `\`. -/
def OlpStops (v : Str) : Prop := v = [] ∨ ∃ c t, v = c :: t ∧ c ≠ 92 ∧ isPhraseEnd c = true

/-- A character on which the loop runs (:1534) and takes neither the `.` branch (:1535) nor the
`\` branch (:1543): the `get_word` branch (:1551-1561). -/
def OlpWordHead (c : Nat) : Prop := c ≠ 46 ∧ c ≠ 92 ∧ isPhraseEnd c = false

/-- One iteration of the loop, on a value it runs on, with fuel `n` for the sub-getters: the
element it appends and the value it leaves. -/
inductive OlpStep (cfg : Cfg) (n : Nat) : Str → Tok → Str → Prop
  /-- `.`: `DOT`, :1535-1542. -/
  | dot (t : Str) : OlpStep cfg n (46 :: t) DOT t
  /-- `\`: `ValueTerminal('\\', 'misplaced-special')`, :1543-1550. -/
  | backslash (t : Str) : OlpStep cfg n (92 :: t) (VT [92] "misplaced-special") t
  /-- `token, value = get_word(value)`, :1554-1556. -/
  | word (c : Nat) (t : Str) (tok : Tok) (u : Str) : OlpWordHead c →
      getWord cfg n (c :: t) = .ok (tok, u) → OlpStep cfg n (c :: t) tok u
  /-- `get_word` raised `HeaderParseError` at a `CFWS_LEADER`: `token, value = get_cfws(value)`,
  :1557-1560. -/
  | cfws (c : Nat) (t : Str) (e : EExc) (tok : Tok) (u : Str) : OlpWordHead c →
      getWord cfg n (c :: t) = .error e → e.isHpe = true → isCfwsLeader c = true →
      getCfws n (c :: t) = .ok (tok, u) → OlpStep cfg n (c :: t) tok u

/-- The loop runs from value `v` with fuel `n`, appends the elements `ks` in order, and stops at
the value `r`, on which its condition is false. -/
inductive OlpRun (cfg : Cfg) : Nat → Str → List Tok → Str → Prop
  | stop (n : Nat) (v : Str) : OlpStops v → OlpRun cfg (n + 1) v [] v
  | step (n : Nat) (v : Str) (tok : Tok) (u : Str) (ks : List Tok) (r : Str) :
      OlpStep cfg n v tok u → OlpRun cfg n u ks r → OlpRun cfg (n + 1) v (tok :: ks) r

/-- The loop runs from `v` with fuel `n` and ends in the exception `e` of a sub-getter: `get_word`
raised something other than `HeaderParseError`, or raised at a character outside `CFWS_LEADER`
(`raise`, :1558-1559), or `get_cfws` raised (:1560). -/
inductive OlpFail (cfg : Cfg) : Nat → Str → EExc → Prop
  | word (n : Nat) (c : Nat) (t : Str) (e : EExc) : OlpWordHead c →
      getWord cfg n (c :: t) = .error e → (e.isHpe = false ∨ isCfwsLeader c = false) →
      OlpFail cfg (n + 1) (c :: t) e
  | cfws (n : Nat) (c : Nat) (t : Str) (e0 e : EExc) : OlpWordHead c →
      getWord cfg n (c :: t) = .error e0 → e0.isHpe = true → isCfwsLeader c = true →
      getCfws n (c :: t) = .error e → OlpFail cfg (n + 1) (c :: t) e
  | step (n : Nat) (v : Str) (tok : Tok) (u : Str) (e : EExc) :
      OlpStep cfg n v tok u → OlpFail cfg n u e → OlpFail cfg (n + 1) v e

/-! ## The loop -/

theorem olp_push_kids {o : Tok} (h : IsOlp o) (t : Tok) : (o.push t).kids = o.kids ++ [t] := by
  obtain ⟨ks, ds, rfl⟩ := h; rfl

theorem olp_addDefect_kids {o : Tok} (h : IsOlp o) (d : Defect) : (o.addDefect d).kids = o.kids := by
  obtain ⟨ks, ds, rfl⟩ := h; rfl

theorem olp_ite_kids {o : Tok} (h : IsOlp o) (c : Prop) [Decidable c] (d : Defect) :
    (if c then o.addDefect d else o).kids = o.kids := by
  split
  · exact olp_addDefect_kids h d
  · rfl

theorem olp_missing_kids {o : Tok} (h : IsOlp o) :
    (match o.kids.getLast? with
      | some l => if l.ty != "dot" then o.addDefect (invalidHeader (S "missing '.' between words")) else o
      | none => o).kids = o.kids := by
  split
  · exact olp_ite_kids h _ _
  · rfl

theorem olp_stop_iff (c : Nat) : (!(c == 92 || !isPhraseEnd c)) = true ↔ (c ≠ 92 ∧ isPhraseEnd c = true) := by
  by_cases h : c = 92
  · subst h; simp
  · cases hp : isPhraseEnd c <;> simp [h]

theorem olp_wordHead {c : Nat} (h1 : (!(c == 92 || !isPhraseEnd c)) = false) (h2 : (c == 46) = false)
    (h3 : (c == 92) = false) : OlpWordHead c := by
  refine ⟨by simpa using h2, by simpa using h3, ?_⟩
  simp only [h3, Bool.false_or, Bool.not_not] at h1
  exact h1

theorem olp_dot_runs : (!((46 : Nat) == 92 || !isPhraseEnd 46)) = false := by decide
theorem olp_bs_runs : (!((92 : Nat) == 92 || !isPhraseEnd 92)) = false := by decide

theorem olp_head_runs {c : Nat} (h : OlpWordHead c) :
    (!(c == 92 || !isPhraseEnd c)) = false ∧ (c == 46) = false ∧ (c == 92) = false ∧
      (!(false || !isPhraseEnd c)) = false := by
  obtain ⟨h46, h92, hp⟩ := h
  refine ⟨by simp [hp], by simpa using h46, by simpa using h92, by simp [hp]⟩

/-- Every successful loop is a run: what it appended, and where it stopped. -/
theorem olpLoop_ok (cfg : Cfg) : ∀ (n : Nat) (v : Str) (o : Tok) (b : Bool) (o' : Tok) (r : Str),
    IsOlp o → obsLocalLoop cfg n v o b = .ok (o', r) → ∃ ks, o'.kids = o.kids ++ ks ∧ OlpRun cfg n v ks r
  | 0, _, _, _, _, _, _, h => by simp [obsLocalLoop, throw, throwThe, MonadExceptOf.throw] at h
  | n + 1, [], o, b, o', r, ho, h => by
    simp only [obsLocalLoop, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], by simp, .stop n [] (Or.inl rfl)⟩
  | n + 1, c :: rest, o, b, o', r, ho, h => by
    simp only [obsLocalLoop] at h
    by_cases h1 : (!(c == 92 || !isPhraseEnd c)) = true
    · simp only [h1, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], by simp, .stop n _ (Or.inr ⟨c, rest, rfl, (olp_stop_iff c).1 h1⟩)⟩
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
      have h1' : (!(c == 92 || !isPhraseEnd c)) = false := by simpa using h1
      by_cases h2 : (c == 46) = true
      · simp only [h2, ↓reduceIte] at h
        have hc : c = 46 := by simpa using h2
        subst hc
        obtain ⟨ks, hk, hr⟩ := olpLoop_ok cfg n _ _ _ o' r (isOlp_push (isOlp_ite ho _ _) _) h
        refine ⟨DOT :: ks, ?_, .step n _ DOT rest ks r (.dot rest) hr⟩
        rw [hk, olp_push_kids (isOlp_ite ho _ _), olp_ite_kids ho]; simp
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
        by_cases h3 : (c == 92) = true
        · simp only [h3, ↓reduceIte] at h
          have hc : c = 92 := by simpa using h3
          subst hc
          obtain ⟨ks, hk, hr⟩ := olpLoop_ok cfg n _ _ _ o' r (isOlp_addDefect (isOlp_push ho _) _) h
          refine ⟨VT [92] "misplaced-special" :: ks, ?_, .step n _ _ rest ks r (.backslash rest) hr⟩
          rw [hk, olp_addDefect_kids (isOlp_push ho _), olp_push_kids ho]; simp
        · simp only [h3, Bool.false_eq_true, ↓reduceIte] at h
          have hw0 := olp_wordHead h1' (by simpa using h2) (by simpa using h3)
          cases hw : getWord cfg n (c :: rest) with
          | ok p =>
            obtain ⟨tok, u⟩ := p
            simp only [hw] at h
            obtain ⟨ks, hk, hr⟩ := olpLoop_ok cfg n _ _ _ o' r (isOlp_push (isOlp_missing ho) _) h
            refine ⟨tok :: ks, ?_, .step n _ tok u ks r (.word c rest tok u hw0 hw) hr⟩
            rw [hk, olp_push_kids (isOlp_missing ho)]
            exact (congrArg (· ++ [tok] ++ ks) (olp_missing_kids ho)).trans (by simp)
          | error e =>
            simp only [hw] at h
            by_cases h4 : (e.isHpe && isCfwsLeader c) = true
            · simp only [h4, ↓reduceIte] at h
              have ⟨hh, hl⟩ : e.isHpe = true ∧ isCfwsLeader c = true := by simpa using h4
              cases hc : getCfws n (c :: rest) with
              | error e' => rw [hc] at h; exact absurd h (by simp [bind, Except.bind])
              | ok p =>
                obtain ⟨tok, u⟩ := p
                rw [hc] at h
                obtain ⟨ks, hk, hr⟩ := olpLoop_ok cfg n u _ b o' r (isOlp_push (isOlp_missing ho) tok) h
                refine ⟨tok :: ks, ?_, .step n _ tok u ks r (.cfws c rest e tok u hw0 hw hh hl hc) hr⟩
                rw [hk, olp_push_kids (isOlp_missing ho)]
                exact (congrArg (· ++ [tok] ++ ks) (olp_missing_kids ho)).trans (by simp)
            · simp only [h4, Bool.false_eq_true, ↓reduceIte] at h
              exact absurd h (by simp [throw, throwThe, MonadExceptOf.throw])

/-- Every run is what the loop does. -/
theorem olpLoop_run (cfg : Cfg) {n : Nat} {v : Str} {ks : List Tok} {r : Str} (hr : OlpRun cfg n v ks r) :
    ∀ (o : Tok) (b : Bool), IsOlp o →
      ∃ o', obsLocalLoop cfg n v o b = .ok (o', r) ∧ o'.kids = o.kids ++ ks := by
  induction hr with
  | stop n v hs =>
    intro o b _
    refine ⟨o, ?_, by simp⟩
    rcases hs with rfl | ⟨c, t, rfl, h92, hp⟩
    · rfl
    · have h1 := (olp_stop_iff c).2 ⟨h92, hp⟩
      simp only [obsLocalLoop, h1, ↓reduceIte]; rfl
  | step n v tok u ks r hs _ ih =>
    intro o b ho
    cases hs with
    | dot t =>
      obtain ⟨o', h, hk⟩ := ih _ true (isOlp_push (isOlp_ite ho (b = true) (invalidHeader (S "invalid repeated '.'"))) DOT)
      refine ⟨o', ?_, ?_⟩
      · simp only [obsLocalLoop, olp_dot_runs, Bool.false_eq_true, ↓reduceIte]; exact h
      · rw [hk, olp_push_kids (isOlp_ite ho _ _), olp_ite_kids ho]; simp
    | backslash t =>
      obtain ⟨o', h, hk⟩ := ih _ false (isOlp_addDefect (isOlp_push ho _) _)
      refine ⟨o', ?_, ?_⟩
      · simp only [obsLocalLoop, olp_bs_runs, Bool.false_eq_true, ↓reduceIte]; exact h
      · rw [hk, olp_addDefect_kids (isOlp_push ho _), olp_push_kids ho]; simp
    | word c t tok u hw0 hw =>
      obtain ⟨g1, g2, g3, g4⟩ := olp_head_runs hw0
      obtain ⟨o', h, hk⟩ := ih _ false (isOlp_push (isOlp_missing ho) tok)
      refine ⟨o', ?_, ?_⟩
      · simp only [obsLocalLoop, g1, g2, g3, g4, Bool.false_eq_true, ↓reduceIte, hw]; exact h
      · rw [hk, olp_push_kids (isOlp_missing ho)]
        exact (congrArg (· ++ [tok] ++ ks) (olp_missing_kids ho)).trans (by simp)
    | cfws c t e tok u hw0 hw hh hl hc =>
      obtain ⟨g1, g2, g3, g4⟩ := olp_head_runs hw0
      obtain ⟨o', h, hk⟩ := ih _ b (isOlp_push (isOlp_missing ho) tok)
      refine ⟨o', ?_, ?_⟩
      · simp only [obsLocalLoop, g1, g2, g3, g4, Bool.false_eq_true, ↓reduceIte, hw, hh, hl,
          Bool.and_self, hc]
        exact h
      · rw [hk, olp_push_kids (isOlp_missing ho)]
        exact (congrArg (· ++ [tok] ++ ks) (olp_missing_kids ho)).trans (by simp)

/-- Every failing run is what the loop does. -/
theorem olpLoop_fail (cfg : Cfg) {n : Nat} {v : Str} {e : EExc} (hf : OlpFail cfg n v e) :
    ∀ (o : Tok) (b : Bool), IsOlp o → obsLocalLoop cfg n v o b = .error e := by
  induction hf with
  | word n c t e hw0 hw hx =>
    intro o b _
    obtain ⟨g1, g2, g3, g4⟩ := olp_head_runs hw0
    have h4 : (e.isHpe && isCfwsLeader c) = false := by
      rcases hx with hx | hx <;> simp [hx]
    simp only [obsLocalLoop, g1, g2, g3, g4, Bool.false_eq_true, ↓reduceIte, hw, h4]
    rfl
  | cfws n c t e0 e hw0 hw hh hl hc =>
    intro o b _
    obtain ⟨g1, g2, g3, g4⟩ := olp_head_runs hw0
    simp only [obsLocalLoop, g1, g2, g3, g4, Bool.false_eq_true, ↓reduceIte, hw, hh, hl, Bool.and_self, hc]
    rfl
  | step n v tok u e hs _ ih =>
    intro o b ho
    cases hs with
    | dot t =>
      simp only [obsLocalLoop, olp_dot_runs, Bool.false_eq_true, ↓reduceIte]
      exact ih _ true (isOlp_push (isOlp_ite ho (b = true) (invalidHeader (S "invalid repeated '.'"))) DOT)
    | backslash t =>
      simp only [obsLocalLoop, olp_bs_runs, Bool.false_eq_true, ↓reduceIte]
      exact ih _ false (isOlp_addDefect (isOlp_push ho _) _)
    | word c t tok u hw0 hw =>
      obtain ⟨g1, g2, g3, g4⟩ := olp_head_runs hw0
      simp only [obsLocalLoop, g1, g2, g3, g4, Bool.false_eq_true, ↓reduceIte, hw]
      exact ih _ false (isOlp_push (isOlp_missing ho) tok)
    | cfws c t e' tok u hw0 hw hh hl hc =>
      obtain ⟨g1, g2, g3, g4⟩ := olp_head_runs hw0
      simp only [obsLocalLoop, g1, g2, g3, g4, Bool.false_eq_true, ↓reduceIte, hw, hh, hl, Bool.and_self, hc]
      exact ih _ b (isOlp_push (isOlp_missing ho) tok)

/-- Every exception of the loop is the model's fuel or a failing run. -/
theorem olpLoop_err (cfg : Cfg) : ∀ (n : Nat) (v : Str) (o : Tok) (b : Bool) (e : EExc),
    IsOlp o → obsLocalLoop cfg n v o b = .error e → e = .fuel ∨ OlpFail cfg n v e
  | 0, _, _, _, _, _, h => by
    left; simp [obsLocalLoop, throw, throwThe, MonadExceptOf.throw] at h; exact h.symm
  | n + 1, [], o, b, e, ho, h => by simp [obsLocalLoop, pure, Except.pure] at h
  | n + 1, c :: rest, o, b, e, ho, h => by
    simp only [obsLocalLoop] at h
    by_cases h1 : (!(c == 92 || !isPhraseEnd c)) = true
    · simp [h1, pure, Except.pure] at h
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
      have h1' : (!(c == 92 || !isPhraseEnd c)) = false := by simpa using h1
      by_cases h2 : (c == 46) = true
      · simp only [h2, ↓reduceIte] at h
        have hc : c = 46 := by simpa using h2
        subst hc
        rcases olpLoop_err cfg n _ _ _ e (isOlp_push (isOlp_ite ho _ _) _) h with h' | h'
        · exact .inl h'
        · exact .inr (.step n _ DOT rest e (.dot rest) h')
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
        by_cases h3 : (c == 92) = true
        · simp only [h3, ↓reduceIte] at h
          have hc : c = 92 := by simpa using h3
          subst hc
          rcases olpLoop_err cfg n _ _ _ e (isOlp_addDefect (isOlp_push ho _) _) h with h' | h'
          · exact .inl h'
          · exact .inr (.step n _ _ rest e (.backslash rest) h')
        · simp only [h3, Bool.false_eq_true, ↓reduceIte] at h
          have hw0 := olp_wordHead h1' (by simpa using h2) (by simpa using h3)
          cases hw : getWord cfg n (c :: rest) with
          | ok p =>
            obtain ⟨tok, u⟩ := p
            simp only [hw] at h
            rcases olpLoop_err cfg n _ _ _ e (isOlp_push (isOlp_missing ho) _) h with h' | h'
            · exact .inl h'
            · exact .inr (.step n _ tok u e (.word c rest tok u hw0 hw) h')
          | error e0 =>
            simp only [hw] at h
            by_cases h4 : (e0.isHpe && isCfwsLeader c) = true
            · simp only [h4, ↓reduceIte] at h
              have ⟨hh, hl⟩ : e0.isHpe = true ∧ isCfwsLeader c = true := by simpa using h4
              cases hc : getCfws n (c :: rest) with
              | error e' =>
                rw [hc] at h
                simp only [bind, Except.bind, Except.error.injEq] at h
                subst h
                exact .inr (.cfws n c rest e0 e' hw0 hw hh hl hc)
              | ok p =>
                obtain ⟨tok, u⟩ := p
                rw [hc] at h
                rcases olpLoop_err cfg n u _ b e (isOlp_push (isOlp_missing ho) tok) h with h' | h'
                · exact .inl h'
                · exact .inr (.step n _ tok u e (.cfws c rest e0 tok u hw0 hw hh hl hc) h')
            · simp only [h4, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw,
                Except.error.injEq] at h
              subst h
              have hx : e0.isHpe = false ∨ isCfwsLeader c = false := by
                cases hh : e0.isHpe <;> cases hl : isCfwsLeader c <;> simp_all
              exact .inr (.word n c rest e0 hw0 hw hx)

theorem olpRun_nil {cfg : Cfg} {n : Nat} {v r : Str} (h : OlpRun cfg n v [] r) :
    r = v ∧ OlpStops v := by
  cases h with
  | stop n v hs => exact ⟨rfl, hs⟩

theorem olpStart : IsOlp (mkL .obsLocalPart) := ⟨[], [], rfl⟩

theorem olpStart_kids : (mkL .obsLocalPart).kids = [] := rfl

/-! ## The statement -/

/-- The message of :1562-1564. -/
def olpEmptyMsg (v : Str) : EExc := .hpe (S "expected obs-local-part but found '" ++ v ++ S "'")

/-- Where `get_obs_local_part` (:1529-1579) stops and what it raises, for every `_ew.decode`
(`cfg`), fuel and value `v`:
* a result `(o, r)` is a run of the loop (:1534-1561) from `v` whose elements are exactly
  `o`'s, in order, and that stops at `r`: every element is a `.`, a misplaced `\`, or what
  `get_word` or (after its `HeaderParseError` at a `CFWS_LEADER`) `get_cfws` consumed from the
  value left by the previous one, and `r` is the value the last of them left, empty or starting
  with a `PHRASE_ENDS` character other than `\` (:1534, :1579); there is at least one element;
* conversely every non-empty run from `v` that stops at `r` is the result, with those elements;
* a value on which the loop does not run (empty, or a `PHRASE_ENDS` character other than `\`
  first) raises "expected obs-local-part but found '<value>'" (:1562-1564);
* a run that ends in an exception of a sub-getter that the loop does not catch (:1557-1560)
  raises that exception;
* every exception is one of the last two (or the model's fuel, never a Python outcome).
Runs on 3.15.2 pin the remainders at '@', '<', ',', ';', ':', ']', ')', after a misplaced `\`,
after CFWS and after a trailing dot, and show '@' and ',' consumed inside a quoted string and a
comment; with an `_ew.decode` that raises `RuntimeError`, the error propagates from the first and
from a later element, and an encoded word after '@' is never reached. -/
def ObsLocalStopSpec : Prop :=
  (∀ (cfg : Cfg) (n : Nat) (v : Str) (o : Tok) (r : Str), getObsLocalPart cfg n v = .ok (o, r) →
    OlpRun cfg n v o.kids r ∧ o.kids ≠ []) ∧
  (∀ (cfg : Cfg) (n : Nat) (v : Str) (ks : List Tok) (r : Str), OlpRun cfg n v ks r → ks ≠ [] →
    ∃ o, getObsLocalPart cfg n v = .ok (o, r) ∧ o.kids = ks) ∧
  (∀ (cfg : Cfg) (n : Nat) (v : Str), OlpStops v → getObsLocalPart cfg (n + 1) v = .error (olpEmptyMsg v)) ∧
  (∀ (cfg : Cfg) (n : Nat) (v : Str) (e : EExc), OlpFail cfg n v e → getObsLocalPart cfg n v = .error e) ∧
  (∀ (cfg : Cfg) (n : Nat) (v : Str) (e : EExc), getObsLocalPart cfg n v = .error e →
    e = .fuel ∨ (OlpStops v ∧ e = olpEmptyMsg v) ∨ OlpFail cfg n v e)

theorem obsLocalStopSpec_proven : ObsLocalStopSpec := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro cfg n v o r h
    rw [getObsLocalPart_eq] at h
    cases hl : obsLocalLoop cfg n v (mkL .obsLocalPart) false with
    | error e => rw [hl] at h; exact absurd h (by simp [bind, Except.bind])
    | ok p =>
      obtain ⟨o0, r0⟩ := p
      obtain ⟨ks0, ds0, ho0⟩ := obsLoop_shape cfg n v _ false o0 r0 olpStart hl
      obtain ⟨ks, hk, hrun⟩ := olpLoop_ok cfg n v _ false o0 r0 olpStart hl
      rw [hl] at h
      simp only [bind, Except.bind] at h
      by_cases he : o0.kids.isEmpty = true
      · simp only [he, ↓reduceIte] at h
        exact absurd h (by simp [throw, throwThe, MonadExceptOf.throw])
      · simp only [he, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq,
          Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        subst ho0
        rw [olpStart_kids, List.nil_append] at hk
        rw [hk] at he
        have hfk := (olpFinish_eq "obs-local-part" ks0 ds0 []).1
        simp only [Tok.kids] at hk
        rw [hfk, hk]
        exact ⟨hrun, by simpa using he⟩
  · intro cfg n v ks r hr hne
    obtain ⟨o', hl, hk⟩ := olpLoop_run cfg hr _ false olpStart
    obtain ⟨ks0, ds0, ho0⟩ := obsLoop_shape cfg n v _ false o' r olpStart hl
    rw [olpStart_kids, List.nil_append] at hk
    refine ⟨olpFinish o', ?_, ?_⟩
    · rw [getObsLocalPart_eq, hl]
      have : o'.kids.isEmpty = false := by rw [hk]; simpa using hne
      simp only [bind, Except.bind, this, Bool.false_eq_true, ↓reduceIte, pure, Except.pure]
    · subst ho0
      rw [(olpFinish_eq _ _ _ _).1]
      exact hk
  · intro cfg n v hs
    obtain ⟨o', hl, hk⟩ := olpLoop_run cfg (OlpRun.stop n v hs) _ false olpStart
    rw [olpStart_kids, List.append_nil] at hk
    rw [getObsLocalPart_eq, hl]
    have : o'.kids.isEmpty = true := by rw [hk]; rfl
    simp only [bind, Except.bind, this, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, olpEmptyMsg]
  · intro cfg n v e hf
    rw [getObsLocalPart_eq, olpLoop_fail cfg hf _ false olpStart]
    rfl
  · intro cfg n v e h
    rw [getObsLocalPart_eq] at h
    cases hl : obsLocalLoop cfg n v (mkL .obsLocalPart) false with
    | error e' =>
      rw [hl] at h
      simp only [bind, Except.bind, Except.error.injEq] at h
      subst h
      rcases olpLoop_err cfg n v _ false e' olpStart hl with h' | h'
      · exact .inl h'
      · exact .inr (.inr h')
    | ok p =>
      obtain ⟨o0, r0⟩ := p
      obtain ⟨ks, hk, hrun⟩ := olpLoop_ok cfg n v _ false o0 r0 olpStart hl
      rw [hl] at h
      simp only [bind, Except.bind] at h
      by_cases he : o0.kids.isEmpty = true
      · simp only [he, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, Except.error.injEq] at h
        rw [olpStart_kids, List.nil_append] at hk
        rw [hk] at he
        have hks : ks = [] := by simpa using he
        subst hks
        obtain ⟨rfl, hs⟩ := olpRun_nil hrun
        exact .inr (.inl ⟨hs, h.symm⟩)
      · simp [he, pure, Except.pure] at h

/-! ## Runs on CPython 3.15.2 -/

/-- `get_obs_local_part(v)` as the runs see it: the token type, each element's type and `str()`,
and the remainder; or the exception. -/
def olpOut (cfg : Cfg) (v : String) : Sum EExc (String × List (String × Str) × Str) :=
  match getObsLocalPart cfg 100 (S v) with
  | .ok (o, r) => .inr (o.ty, o.kids.map (fun k => (k.ty, k.str)), r)
  | .error e => .inl e

/-- An `_ew.decode` that raises `RuntimeError('x')`. -/
def cfgRaise : Cfg := { dec := fun _ => .raise "RuntimeError" (S "x") }

def ObsLocalStopRuns : Prop :=
  olpOut cfgCaught "a@b" = .inr ("obs-local-part", [("atom", S "a")], S "@b") ∧
  olpOut cfgCaught "a.b<c>" =
    .inr ("obs-local-part", [("atom", S "a"), ("dot", S "."), ("atom", S "b")], S "<c>") ∧
  olpOut cfgCaught "a, b" = .inr ("obs-local-part", [("atom", S "a")], S ", b") ∧
  olpOut cfgCaught "a ,b" = .inr ("obs-local-part", [("atom", S "a ")], S ",b") ∧
  olpOut cfgCaught "\"a@b\"@c" = .inr ("obs-local-part", [("quoted-string", S "\"a@b\"")], S "@c") ∧
  olpOut cfgCaught "(a,b)c@d" = .inr ("obs-local-part", [("atom", S "(a,b)c")], S "@d") ∧
  olpOut cfgCaught "\\@x" =
    .inr ("invalid-obs-local-part", [("misplaced-special", S "\\")], S "@x") ∧
  olpOut cfgCaught "a.b;c" =
    .inr ("obs-local-part", [("atom", S "a"), ("dot", S "."), ("atom", S "b")], S ";c") ∧
  olpOut cfgCaught "a:b" = .inr ("obs-local-part", [("atom", S "a")], S ":b") ∧
  olpOut cfgCaught "a]b" = .inr ("obs-local-part", [("atom", S "a")], S "]b") ∧
  olpOut cfgCaught "a)b" = .inr ("obs-local-part", [("atom", S "a")], S ")b") ∧
  olpOut cfgCaught "a b@c" =
    .inr ("invalid-obs-local-part", [("atom", S "a "), ("atom", S "b")], S "@c") ∧
  olpOut cfgCaught "a.(x)@y" =
    .inr ("invalid-obs-local-part", [("atom", S "a"), ("dot", S "."), ("cfws", S "(x)")], S "@y") ∧
  olpOut cfgCaught "a.@b" = .inr ("invalid-obs-local-part", [("atom", S "a"), ("dot", S ".")], S "@b") ∧
  olpOut cfgCaught "\\" = .inr ("invalid-obs-local-part", [("misplaced-special", S "\\")], []) ∧
  olpOut cfgCaught "@" = .inl (olpEmptyMsg (S "@")) ∧
  olpOut cfgCaught "" = .inl (olpEmptyMsg []) ∧
  olpOut cfgRaise "=?a?q?b?=" = .inl (.decRaise "RuntimeError" (S "x")) ∧
  olpOut cfgRaise "a.=?a?q?b?=" = .inl (.decRaise "RuntimeError" (S "x")) ∧
  olpOut cfgRaise "a@=?a?q?b?=" = .inr ("obs-local-part", [("atom", S "a")], S "@=?a?q?b?=")

theorem obsLocalStopRuns_proven : ObsLocalStopRuns := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    decide +kernel

/-- `get_obs_local_part` (:1529-1579): `ObsLocalPartSpec` (shape, type, the empty-loop message,
the loop's defects through runs), `ObsLocalEdgeSpec` (both edge checks for every value) and the
edge runs, `ObsLocalRepeatSpec` ("invalid repeated '.'" for every value), `ObsLocalMissingSpec`
("missing '.' between words" for every value, at every position), and `ObsLocalStopSpec` with its
runs (where the loop stops, the remainder, and every exception, for every value). -/
def ObsLocalPartFull : Prop :=
  ObsLocalPartSpec ∧ ObsLocalEdgeSpec ∧ ObsLocalEdgeRuns ∧ ObsLocalRepeatSpec ∧ ObsLocalMissingSpec ∧
    ObsLocalStopSpec ∧ ObsLocalStopRuns

theorem obsLocalPartFull_proven : ObsLocalPartFull :=
  ⟨obsLocalPartSpec_proven, obsLocalEdgeSpec_proven, obsLocalEdgeRuns_proven, obsLocalRepeatSpec_proven,
    obsLocalMissingSpec_proven, obsLocalStopSpec_proven, obsLocalStopRuns_proven⟩

end PyLean.TextLibs.Email

import PyLean.TextLibs.EmailPhrase

/-!
`get_name_addr` (:1806-1840) of `Lib/email/_header_value_parser.py` (CPython 3.15.2) against
its grammar, over the display names of `EmailPhrase.lean` and the angle addresses of
`EmailAngle2.lean` (addr-specs with no obs-local-part branch: the scope of gh-152519).
-/

namespace PyLean.TextLibs.Email

open PyLean.UnicodeObj

/-- `get_name_addr` after its leading CFWS (`leader`), :1820-1840, as the model writes it. -/
def naBody (cfg : Cfg) (n : Nat) (leader : Option Tok) (value : Str) : EPy (Tok × Str) := do
  let (na, leader, value) ← (match value with
    | c :: _ =>
      if c != 60 then do
        if isPhraseEnd c then throw (.hpe (S "expected name-addr but found '" ++ value ++ S "'"))
        let (tok, value) ← getDisplayName cfg n value
        if value.isEmpty then throw (.hpe (S "expected name-addr but found '" ++ tok.str ++ S "'"))
        let tok ← match leader with
          | some l =>
            match tok.kids with
            | k0 :: rest => pure (if k0.isList then tok.setKids (k0.prepend l :: rest) else tok.prepend l)
            | [] => throw listIndexError
          | none => pure tok
        pure ((mkL .nameAddr).push tok, none, value)
      else pure (mkL .nameAddr, leader, value)
    | [] => pure (mkL .nameAddr, leader, value) : EPy (Tok × Option Tok × Str))
  let (tok, value) ← getAngleAddr cfg n value
  let tok := match leader with
    | some l => tok.prepend l
    | none => tok
  pure (na.push tok, value)

theorem cfwsToks_cases {pre : List Seg} {kpre : List Tok} (h : CfwsToks pre kpre) :
    (pre = [] ∧ kpre = []) ∨ (∃ cs, kpre = [.node .cfws "cfws" cs [] []]) := by
  cases pre with
  | nil => exact .inl ⟨rfl, h⟩
  | cons g gs => obtain ⟨cs, rfl, _⟩ := h; exact .inr ⟨cs, rfl⟩

theorem getNameAddr_pre (cfg : Cfg) (n : Nat) {pre : List Seg} {u : Str} (hpre : OptCfws pre u)
    (hu : u ≠ []) (hn : (segsText pre).length < n) :
    ∃ kpre, CfwsToks pre kpre ∧ getNameAddr cfg n (segsText pre ++ u) = naBody cfg n kpre.head? u := by
  obtain ⟨c, t, rfl⟩ := List.exists_cons_of_ne_nil hu
  rcases hpre with ⟨rfl, hl⟩ | ⟨hne', hok, hf⟩
  · refine ⟨[], rfl, ?_⟩
    unfold getNameAddr naBody
    simp only [segsText, List.nil_append, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hl,
      pure_bind]
    rfl
  · obtain ⟨cs, h1, h2, _⟩ := cfwsSpec_proven.1 n pre (c :: t) hne' hok hf hn
    obtain ⟨c0, t0, hct, hc⟩ := segs_head hne' hok (c :: t)
    refine ⟨[.node .cfws "cfws" cs [] []], ?_, ?_⟩
    · cases pre with
      | nil => exact absurd rfl hne'
      | cons g gs => exact ⟨cs, rfl, h2⟩
    · have hcf : getCfws n (c0 :: t0) = .ok (.node .cfws "cfws" cs [] [], c :: t) := by rw [← hct]; exact h1
      unfold getNameAddr naBody
      rw [hct]
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, headIs, hc, hcf, bind, Except.bind]
      rfl

/-- A display name for `get_name_addr`: a first word with no CFWS before it (the CFWS before a
name-addr is `get_name_addr`'s leader) and phrase pieces, or phrase pieces starting with a
period. -/
def PW.pre : PW → List Seg
  | .atom pre _ _ => pre
  | .ew pre _ _ => pre

theorem pw_head (cfg : Cfg) {w : PW} {X : Str} (hw : w.Ok cfg X) (hp : w.pre = []) :
    ∃ c t, w.text ++ X = c :: t ∧ isPhraseEnd c = false ∧ c ≠ 60 ∧ isCfwsLeader c = false := by
  cases w with
  | atom pre m post =>
    simp only [PW.pre] at hp; subst hp
    obtain ⟨c, t, hct, _, hsp, hl⟩ := atext_head hw.2.1 (segsText post ++ X)
    refine ⟨c, t, by simpa [PW.text, segsText, List.append_assoc] using hct,
      by simp [isPhraseEnd, hsp], ?_, hl⟩
    rintro rfl; exact absurd hsp (by decide)
  | ew pre e post =>
    simp only [PW.pre] at hp; subst hp
    obtain ⟨e', rfl⟩ := startsWith_eq_head hw.2.1
    exact ⟨61, 63 :: (e' ++ (segsText post ++ X)), by simp [PW.text, segsText], by decide, by decide, by decide⟩

theorem pw_isAtom (cfg : Cfg) {w : PW} {X : Str} {t0 : Tok} (h : w.Is cfg X t0) :
    ∃ ks, t0 = .node .atom "atom" ks [] [] := by
  cases w with
  | atom => obtain ⟨_, kpre, kpost, rfl, _⟩ := h; exact ⟨_, rfl⟩
  | ew => obtain ⟨_, kpre, kpost, _, rfl, _⟩ := h; exact ⟨_, rfl⟩

def dnTok (ks : List Tok) (ds : List Defect) : Tok := .node .displayName "display-name" ks ds []

/-- `get_name_addr` through a display name with a first word, up to `get_angle_addr`. -/
theorem na_word (cfg : Cfg) (n : Nat) {pre : List Seg} {w : PW} {ps : List PP} {V : Str}
    (hpre : OptCfws pre (w.text ++ ppsText ps ++ V)) (hp : w.pre = [])
    (hw : w.Ok cfg (ppsText ps ++ V)) (hps : PPOk cfg ps V) (hf : phraseFuel w ps n)
    (hn : (segsText pre).length < n) (hV : V ≠ []) :
    ∃ kpre t0 ts, CfwsToks pre kpre ∧ w.Is cfg (ppsText ps ++ V) t0 ∧ PPIs ps ts ∧
      getNameAddr cfg n (segsText pre ++ (w.text ++ ppsText ps ++ V)) =
        (getAngleAddr cfg n V >>= fun p =>
          pure (mkL .nameAddr [dnTok (prependAll kpre t0 :: ts) (periods ps), p.1], p.2)) := by
  obtain ⟨c, t, hct, hc1, hc2, _⟩ := pw_head cfg hw hp
  obtain ⟨t0, ts, p1, p2, p3⟩ := phraseSpec_proven.1 cfg n w ps V hw hps hf
  obtain ⟨ks0, rfl⟩ := pw_isAtom cfg p2
  have hu : w.text ++ ppsText ps ++ V = c :: t := by rw [List.append_assoc, hct]
  obtain ⟨kpre, hk, h⟩ := getNameAddr_pre cfg n hpre (by rw [hu]; simp) hn
  refine ⟨kpre, _, ts, hk, p2, p3, ?_⟩
  rw [h, hu]
  have hdn : getDisplayName cfg n (c :: t) = .ok (dnTok (.node .atom "atom" ks0 [] [] :: ts) (periods ps), V) := by
    unfold getDisplayName; rw [← hu, p1]; rfl
  have h60 : (c != 60) = true := by simpa using hc2
  obtain ⟨v1, v2, hv⟩ := List.exists_cons_of_ne_nil hV
  unfold naBody
  simp only [h60, hc1, Bool.false_eq_true, ↓reduceIte, hdn, bind, Except.bind, pure, Except.pure]
  rw [hv]
  rcases cfwsToks_cases hk with ⟨_, rfl⟩ | ⟨cs, rfl⟩
  · simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.head?_nil]
    cases getAngleAddr cfg n (v1 :: v2) <;> rfl
  · simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.head?_cons, dnTok, Tok.kids,
      Tok.isList]
    cases getAngleAddr cfg n (v1 :: v2) <;> rfl

/-- The same for a display name starting with a period. -/
theorem na_dot (cfg : Cfg) (n : Nat) {pre : List Seg} {ps : List PP} {V : Str}
    (hpre : OptCfws pre (ppsText (.dot :: ps) ++ V)) (hps : PPOk cfg (.dot :: ps) V) (hf : ppFuel (.dot :: ps) n)
    (hn : (segsText pre).length < n) (hV : V ≠ []) :
    ∃ kpre ts, CfwsToks pre kpre ∧ PPIs (.dot :: ps) ts ∧
      getNameAddr cfg n (segsText pre ++ (ppsText (.dot :: ps) ++ V)) =
        (getAngleAddr cfg n V >>= fun p =>
          pure (mkL .nameAddr [dnTok (kpre ++ ts) (startD :: periods (.dot :: ps)), p.1], p.2)) := by
  obtain ⟨ts, p1, p2⟩ := phraseSpec_proven.2.1 cfg n ps V hps hf
  have hu : ppsText (.dot :: ps) ++ V = 46 :: (ppsText ps ++ V) := by simp [ppsText, PP.text]
  obtain ⟨kpre, hk, h⟩ := getNameAddr_pre cfg n hpre (by rw [hu]; simp) hn
  refine ⟨kpre, ts, hk, p2, ?_⟩
  obtain ⟨ts', rfl, _⟩ := p2
  rw [h, hu]
  have hdn : getDisplayName cfg n (46 :: (ppsText ps ++ V)) =
      .ok (dnTok (DOT :: ts') (startD :: periods (.dot :: ps)), V) := by
    unfold getDisplayName; rw [← hu, p1]; rfl
  obtain ⟨v1, v2, hv⟩ := List.exists_cons_of_ne_nil hV
  unfold naBody
  simp only [show (46 != 60) = true from rfl, show isPhraseEnd 46 = false from rfl,
    Bool.false_eq_true, ↓reduceIte, hdn, bind, Except.bind, pure, Except.pure]
  rw [hv]
  rcases cfwsToks_cases hk with ⟨_, rfl⟩ | ⟨cs, rfl⟩
  · simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.head?_nil, List.nil_append]
    cases getAngleAddr cfg n (v1 :: v2) <;> rfl
  · simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.head?_cons, dnTok, Tok.kids,
      Tok.isList, DOT, VT]
    cases getAngleAddr cfg n (v1 :: v2) <;> rfl

/-- What may follow a display name before an angle address: `<`. -/
def AngleAfter (cfg : Cfg) (a : Addr) (post : List Seg) (r : Str) : Str :=
  60 :: (a.text ++ 62 :: (segsText post ++ r))

/-- `name-addr = [display-name] angle-addr` (docstring :1807). For every `_ew.decode` (`cfg`),
optional CFWS `pre`:
* the empty value raises "expected name-addr but found ''" (:1813-1815), and CFWS alone raises
  "expected name-addr but found '<the CFWS>'" (:1816-1819);
* after the CFWS, a `PHRASE_ENDS` character other than `<` raises
  "expected name-addr but found '<rest>'" (:1820-1823);
* a display name (a first word `w` and atoms and periods, as `PhraseSpec`) followed by
  `<` addr-spec `>` `post` (as `AngleAddrSpec`) gives `r` and the `NameAddr` of the
  `DisplayName` (the phrase's elements and defects, `pre`'s CFWSList spliced into the first word's
  `Atom`, :1828-1830) and the `AngleAddr` of `<`, the `AddrSpec`, `>` and `post`'s CFWSList;
* a display name starting with a period: the same, `pre`'s CFWSList put before the `DOT`
  (`token[:0] = [leader]`, :1831-1832), and the defect "phrase does not start with word" first;
* with no display name, `<` addr-spec `>` `post` gives the `NameAddr` of the `AngleAddr` with
  `pre`'s CFWSList first (:1836-1838);
* a display name and then nothing raises "expected name-addr but found '<str(display name)>'"
  (:1825-1827);
* a display name followed by a `PHRASE_ENDS` character other than `<` raises `get_angle_addr`'s
  "expected angle-addr but found '<rest>'". -/
def NameAddrSpec : Prop :=
  (∀ (cfg : Cfg) (n : Nat), getNameAddr cfg n [] = .error (.hpe (S "expected name-addr but found ''"))) ∧
  (∀ (cfg : Cfg) (n : Nat) (pre : List Seg), pre ≠ [] → SegsOk pre → Follows pre [] →
    (segsText pre).length < n →
    getNameAddr cfg n (segsText pre) = .error (.hpe (S "expected name-addr but found '" ++ segsText pre ++ S "'"))) ∧
  (∀ (cfg : Cfg) (n : Nat) (pre : List Seg) (u : Str), OptCfws pre u → (segsText pre).length < n →
    headIs (fun c => isPhraseEnd c && c != 60) u = true →
    getNameAddr cfg n (segsText pre ++ u) = .error (.hpe (S "expected name-addr but found '" ++ u ++ S "'"))) ∧
  (∀ (cfg : Cfg) (n : Nat) (pre : List Seg) (w : PW) (ps : List PP) (a : Addr) (post : List Seg) (r : Str),
    OptCfws pre w.text → w.pre = [] → w.Ok cfg (ppsText ps ++ AngleAfter cfg a post r) →
    PPOk cfg ps (AngleAfter cfg a post r) → phraseFuel w ps n →
    a.Ok cfg (62 :: (segsText post ++ r)) → OptCfws post r → a.fuel < n →
    (segsText pre ++ segsText post).length < n →
    ∃ kpre t0 ts tok kpost, getNameAddr cfg n (segsText pre ++ w.text ++ ppsText ps ++ AngleAfter cfg a post r) =
        .ok (mkL .nameAddr [dnTok (prependAll kpre t0 :: ts) (periods ps),
          .node .angleAddr "angle-addr" (aaStart :: tok :: aaEnd :: kpost) [] []], r) ∧
      CfwsToks pre kpre ∧ w.Is cfg (ppsText ps ++ AngleAfter cfg a post r) t0 ∧ PPIs ps ts ∧
      a.Is cfg (62 :: (segsText post ++ r)) tok ∧ CfwsToks post kpost) ∧
  (∀ (cfg : Cfg) (n : Nat) (pre : List Seg) (ps : List PP) (a : Addr) (post : List Seg) (r : Str),
    OptCfws pre [46] → PPOk cfg (.dot :: ps) (AngleAfter cfg a post r) → ppFuel (.dot :: ps) n →
    a.Ok cfg (62 :: (segsText post ++ r)) → OptCfws post r → a.fuel < n →
    (segsText pre ++ segsText post).length < n →
    ∃ kpre ts tok kpost, getNameAddr cfg n (segsText pre ++ ppsText (.dot :: ps) ++ AngleAfter cfg a post r) =
        .ok (mkL .nameAddr [dnTok (kpre ++ ts) (startD :: periods (.dot :: ps)),
          .node .angleAddr "angle-addr" (aaStart :: tok :: aaEnd :: kpost) [] []], r) ∧
      CfwsToks pre kpre ∧ PPIs (.dot :: ps) ts ∧
      a.Is cfg (62 :: (segsText post ++ r)) tok ∧ CfwsToks post kpost) ∧
  (∀ (cfg : Cfg) (n : Nat) (pre : List Seg) (a : Addr) (post : List Seg) (r : Str),
    PreLt pre → a.Ok cfg (62 :: (segsText post ++ r)) → OptCfws post r → a.fuel < n →
    (segsText pre ++ segsText post).length < n →
    ∃ kpre tok kpost, getNameAddr cfg n (segsText pre ++ AngleAfter cfg a post r) =
        .ok (mkL .nameAddr [.node .angleAddr "angle-addr" (kpre ++ aaStart :: tok :: aaEnd :: kpost) [] []], r) ∧
      CfwsToks pre kpre ∧ a.Is cfg (62 :: (segsText post ++ r)) tok ∧ CfwsToks post kpost) ∧
  (∀ (cfg : Cfg) (n : Nat) (pre : List Seg) (w : PW) (ps : List PP),
    OptCfws pre w.text → w.pre = [] → w.Ok cfg (ppsText ps) → PPOk cfg ps [] → phraseFuel w ps n →
    (segsText pre).length < n →
    ∃ t0 ts, getNameAddr cfg n (segsText pre ++ w.text ++ ppsText ps) =
        .error (.hpe (S "expected name-addr but found '" ++ strs (t0 :: ts) ++ S "'")) ∧
      w.Is cfg (ppsText ps) t0 ∧ PPIs ps ts) ∧
  (∀ (cfg : Cfg) (n : Nat) (pre : List Seg) (w : PW) (ps : List PP) (V : Str),
    OptCfws pre w.text → w.pre = [] → w.Ok cfg (ppsText ps ++ V) → PPOk cfg ps V → phraseFuel w ps n →
    (segsText pre).length < n → headIs (fun c => isPhraseEnd c && c != 60) V = true →
    getNameAddr cfg n (segsText pre ++ w.text ++ ppsText ps ++ V) =
      .error (.hpe (S "expected angle-addr but found '" ++ V ++ S "'")))

theorem pw_text_ne (cfg : Cfg) {w : PW} {X : Str} (hw : w.Ok cfg X) : w.text ≠ [] := by
  cases w with
  | atom pre m post => have := hw.2.1.1; simp_all [PW.text]
  | ew pre e post =>
    obtain ⟨e', rfl⟩ := startsWith_eq_head hw.2.1
    simp [PW.text]

theorem phraseEnd_notLeader {V : Str} (h : headIs (fun c => isPhraseEnd c && c != 60) V = true) :
    OptCfws [] V := by
  refine .inl ⟨rfl, ?_⟩
  cases V with
  | nil => rfl
  | cons c t =>
    simp only [headIs, Bool.and_eq_true] at h ⊢
    exact (phraseEnd_facts h.1).2.2.1

theorem nameAddrSpec_proven : NameAddrSpec := by
  refine ⟨fun _ _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro cfg n pre hne hok hf hn
    obtain ⟨cs, h1, _, h3⟩ := cfwsSpec_proven.1 n pre [] hne hok hf hn
    obtain ⟨c0, t0, hct, hc⟩ := segs_head hne hok []
    simp only [List.append_nil] at h1 hct
    have hcf : getCfws n (c0 :: t0) = .ok (.node .cfws "cfws" cs [] [], []) := by rw [← hct]; exact h1
    unfold getNameAddr
    rw [hct]
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, headIs, hc, hcf, bind, Except.bind,
      List.isEmpty_nil]
    rw [h3, ← hct]
    rfl
  · intro cfg n pre u hpre hn hu
    cases u with
    | nil => simp [headIs] at hu
    | cons c t =>
      obtain ⟨kpre, _, h⟩ := getNameAddr_pre cfg n hpre (by simp) hn
      rw [h]
      simp only [headIs, Bool.and_eq_true, bne_iff_ne, ne_eq] at hu
      have h60 : (c != 60) = true := by simpa using hu.2
      unfold naBody
      simp only [h60, hu.1, ↓reduceIte]
      rfl
  · intro cfg n pre w ps a post r hpre hp hw hps hf ha hpost hfa hn
    have hlen2 : (segsText post).length < n := by simp at hn; omega
    have hlen1 : (segsText pre).length < n := by simp at hn; omega
    have hpre' : OptCfws pre (w.text ++ ppsText ps ++ AngleAfter cfg a post r) := by
      simpa [List.append_assoc] using optCfws_append (pw_text_ne cfg hw) hpre (ppsText ps ++ AngleAfter cfg a post r)
    obtain ⟨kpre, t0, ts, hk, h0, hts, h⟩ := na_word cfg n hpre' hp hw hps hf hlen1 (by simp [AngleAfter])
    obtain ⟨kpre0, tok, kpost, e1, e2, e3, e4⟩ := angleAddrSpec_proven.2.2.1 cfg n [] a post r (.inl ⟨rfl, rfl⟩)
      ha hpost hfa (by simp [segsText] at hn ⊢; omega)
    simp only [CfwsToks] at e3; subst e3
    refine ⟨kpre, t0, ts, tok, kpost, ?_, hk, h0, hts, e2, e4⟩
    simp only [List.append_assoc] at h ⊢
    rw [h]
    simp only [segsText, List.nil_append] at e1
    simp only [AngleAfter]
    rw [e1]
    rfl
  · intro cfg n pre ps a post r hpre hps hf ha hpost hfa hn
    have hlen1 : (segsText pre).length < n := by simp at hn; omega
    have hpre' : OptCfws pre (ppsText (.dot :: ps) ++ AngleAfter cfg a post r) := by
      simpa [ppsText, PP.text] using optCfws_append (by simp) hpre (ppsText ps ++ AngleAfter cfg a post r)
    obtain ⟨kpre, ts, hk, hts, h⟩ := na_dot cfg n hpre' hps hf hlen1 (by simp [AngleAfter])
    obtain ⟨kpre0, tok, kpost, e1, e2, e3, e4⟩ := angleAddrSpec_proven.2.2.1 cfg n [] a post r (.inl ⟨rfl, rfl⟩)
      ha hpost hfa (by simp [segsText] at hn ⊢; omega)
    simp only [CfwsToks] at e3; subst e3
    refine ⟨kpre, ts, tok, kpost, ?_, hk, hts, e2, e4⟩
    simp only [List.append_assoc] at h ⊢
    rw [h]
    simp only [segsText, List.nil_append] at e1
    simp only [AngleAfter]
    rw [e1]
    rfl
  · intro cfg n pre a post r hpre ha hpost hfa hn
    have hlen1 : (segsText pre).length < n := by simp at hn; omega
    obtain ⟨kpre, hk, h⟩ := getNameAddr_pre cfg n
      (by simpa [AngleAfter] using optCfws_append (by simp) hpre (a.text ++ 62 :: (segsText post ++ r))) (u := AngleAfter cfg a post r)
      (by simp [AngleAfter]) hlen1
    obtain ⟨kpre0, tok, kpost, e1, e2, e3, e4⟩ := angleAddrSpec_proven.2.2.1 cfg n [] a post r (.inl ⟨rfl, rfl⟩)
      ha hpost hfa (by simp [segsText] at hn ⊢; omega)
    simp only [CfwsToks] at e3; subst e3
    refine ⟨kpre, tok, kpost, ?_, hk, e2, e4⟩
    rw [h]
    simp only [segsText, List.nil_append, List.nil_append] at e1
    unfold naBody
    simp only [AngleAfter, show (60 != 60) = false from rfl, Bool.false_eq_true, ↓reduceIte, pure_bind]
    rw [e1]
    rcases cfwsToks_cases hk with ⟨_, rfl⟩ | ⟨cs, rfl⟩ <;> rfl
  · intro cfg n pre w ps hpre hp hw hps hf hn
    have hw' : w.Ok cfg (ppsText ps ++ []) := by simpa using hw
    obtain ⟨t0, ts, p1, p2, p3⟩ := phraseSpec_proven.1 cfg n w ps [] hw' hps hf
    refine ⟨t0, ts, ?_, by simpa using p2, p3⟩
    obtain ⟨c, t, hct, hc1, hc2, _⟩ := pw_head cfg hw' hp
    have hu : w.text ++ ppsText ps = c :: t := by simpa using hct
    obtain ⟨kpre, _, h⟩ := getNameAddr_pre cfg n
      (by simpa using optCfws_append (pw_text_ne cfg hw) hpre (ppsText ps)) (by rw [hu]; simp) hn
    rw [List.append_assoc, h, hu]
    have hdn : getDisplayName cfg n (c :: t) = .ok (dnTok (t0 :: ts) (periods ps), []) := by
      unfold getDisplayName; rw [← hu]; simp only [List.append_nil] at p1; rw [p1]; rfl
    have h60 : (c != 60) = true := by simpa using hc2
    unfold naBody
    simp only [h60, hc1, Bool.false_eq_true, ↓reduceIte, hdn, bind, Except.bind, List.isEmpty_nil]
    rfl
  · intro cfg n pre w ps V hpre hp hw hps hf hn hV
    have hpre' : OptCfws pre (w.text ++ ppsText ps ++ V) := by
      simpa [List.append_assoc] using optCfws_append (pw_text_ne cfg hw) hpre (ppsText ps ++ V)
    obtain ⟨kpre, t0, ts, _, _, _, h⟩ := na_word cfg n hpre' hp hw hps hf hn
      (by rintro rfl; simp [headIs] at hV)
    have e1 := angleAddrSpec_proven.1 cfg n [] V (phraseEnd_notLeader hV) (by simp [segsText]; omega)
      (by cases V with
          | nil => rfl
          | cons c t => simp only [headIs, Bool.and_eq_true, bne_iff_ne, ne_eq] at hV ⊢; simpa using hV.2)
    simp only [segsText, List.nil_append] at e1
    simp only [List.append_assoc] at h ⊢
    rw [h, e1]
    rfl

end PyLean.TextLibs.Email

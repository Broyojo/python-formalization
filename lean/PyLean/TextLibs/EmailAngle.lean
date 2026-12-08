import PyLean.TextLibs.EmailDomain
import PyLean.TextLibs.EmailAddr

/-!
`get_local_part` (:1495-1527) and `get_addr_spec` (:1686-1700) on local parts that are a
dot-atom or an encoded word followed directly (after optional CFWS) by `@` or another
`PHRASE_ENDS` character, and `get_angle_addr` (:1745-1789) on top of them, of
`Lib/email/_header_value_parser.py` (CPython 3.15.2), in the shape of `EmailWords.lean`.

Scope. When a local part is followed by a character that is not in `PHRASE_ENDS` (or by a
backslash), `get_local_part` re-reads `str(local_part) + value` as an obs-local-part (:1519-1526);
that `str()` is the decoded text of an encoded word, so the decoded text is parsed again and its
`;` or `>` comes back as the remainder (`textlibs-email-local-part-rest` and the `*-rest`
refutations of the getters above it, gh-152519). The statements here are about local parts that
do not take that branch (`LpEnd`), which is exactly where the remainder is right; they quantify
over every `_ew.decode` and every decoded text.
-/

namespace PyLean.TextLibs.Email

open PyLean.UnicodeObj

/-! ## Grammar pieces -/

/-- What may follow a local part that `get_local_part` does not re-read as an obs-local-part
(:1519): nothing, or a `PHRASE_ENDS` character other than a backslash. -/
def LpEnd (R : Str) : Prop := R = [] ∨ headIs (fun c => c != 92 && isPhraseEnd c) R = true

/-- A local part: `[CFWS] dot-atom-text [CFWS]` (atext runs `w.x1...xk`), or `[CFWS] encoded-word
[CFWS]` (`e` starts with `=?`). -/
inductive LP where
  | runs (pre : List Seg) (w : Str) (xs : List Str) (post : List Seg)
  | ew (pre : List Seg) (e : Str) (post : List Seg)

def LP.text : LP → Str
  | .runs pre w xs post => segsText pre ++ joinDots w xs ++ segsText post
  | .ew pre e post => segsText pre ++ e ++ segsText post

/-- The local part is well formed before the rest `R`: CFWS pieces `get_cfws` takes whole, atext
runs that are no encoded word (or on which `get_encoded_word` raises `HeaderParseError`), or an
encoded word that `get_encoded_word` (with this `_ew.decode`) reads exactly. -/
def LP.Ok (cfg : Cfg) : LP → Str → Prop
  | .runs pre w xs post, R => OptCfws pre (joinDots w xs) ∧ AtextRun w ∧ (∀ x ∈ xs, AtextRun x) ∧
      (startsWith (joinDots w xs) (S "=?") = false ∨
        ∃ e, getEncodedWord cfg (joinDots w xs ++ segsText post ++ R) "vtext" = .error e ∧
          e.isHpe = true) ∧
      OptCfws post R
  | .ew pre e post, R => OptCfws pre e ∧ startsWith e (S "=?") = true ∧
      (∃ t, getEncodedWord cfg (e ++ segsText post ++ R) "vtext" = .ok (t, segsText post ++ R)) ∧
      OptCfws post R

/-- Fuel the local part needs. -/
def LP.fuel : LP → Nat
  | .runs pre _ xs post => xs.length + 1 + (segsText pre ++ segsText post).length
  | .ew pre _ post => (segsText pre ++ segsText post).length

/-- The `LocalPart` token of a local part before `R`: the `DotAtom` of `pre`'s CFWSList, the
`DotAtomText` of the runs (or the `EncodedWord`) and `post`'s CFWSList. -/
def LP.Is (cfg : Cfg) : LP → Str → Tok → Prop
  | .runs pre w xs post, _, tok => ∃ ks kpre kpost,
      tok = .node .localPart "local-part" [.node .dotAtom "dot-atom"
        (kpre ++ .node .dotAtomText "dot-atom-text" ks [] [] :: kpost) [] []] [] [] ∧
      DatKids w xs ks ∧ CfwsToks pre kpre ∧ CfwsToks post kpost
  | .ew pre e post, R, tok => ∃ t kpre kpost,
      getEncodedWord cfg (e ++ segsText post ++ R) "vtext" = .ok (t, segsText post ++ R) ∧
      tok = .node .localPart "local-part" [.node .dotAtom "dot-atom" (kpre ++ t :: kpost) [] []] [] [] ∧
      CfwsToks pre kpre ∧ CfwsToks post kpost

/-- A domain: `[CFWS] dot-atom-text [CFWS]` (no encoded word), or a domain literal. -/
inductive Dom where
  | runs (pre : List Seg) (w : Str) (xs : List Str) (post : List Seg)
  | lit (pre : List Seg) (w1 d w2 : Str) (post : List Seg)

def Dom.text : Dom → Str
  | .runs pre w xs post => segsText pre ++ joinDots w xs ++ segsText post
  | .lit pre w1 d w2 post => segsText pre ++ 91 :: (w1 ++ d ++ w2 ++ 93 :: segsText post)

/-- As `DomainSpec` asks: a dot-atom is followed by neither `.` nor `@`. -/
def Dom.Ok : Dom → Str → Prop
  | .runs pre w xs post, R => OptCfws pre (joinDots w xs) ∧ AtextRun w ∧ (∀ x ∈ xs, AtextRun x) ∧
      startsWith (joinDots w xs) (S "=?") = false ∧ OptCfws post R ∧ (post = [] → DatFollow R) ∧
      headIs (· == 46) R = false ∧ headIs (· == 64) R = false
  | .lit pre w1 d w2 post, R => OptCfws pre [91] ∧ DlParts w1 d w2 ∧ OptCfws post R

def Dom.fuel : Dom → Nat
  | .runs pre _ xs post => xs.length + 1 + (segsText pre ++ segsText post).length
  | .lit pre _ _ _ post => (segsText pre ++ segsText post).length

def Dom.Is : Dom → Tok → Prop
  | .runs pre w xs post, tok => ∃ ks kpre kpost,
      tok = .node .domain "domain" [.node .dotAtom "dot-atom"
        (kpre ++ .node .dotAtomText "dot-atom-text" ks [] [] :: kpost) [] []] [] [] ∧
      DatKids w xs ks ∧ CfwsToks pre kpre ∧ CfwsToks post kpost
  | .lit pre w1 d w2 post, tok => ∃ ds kpre kpost,
      tok = .node .domain "domain" [.node .domainLiteral "domain-literal"
        (kpre ++ dlKids w1 d ds w2 ++ dlEnd :: kpost) [] []] [] [] ∧
      XtextDefects d ds ∧ CfwsToks pre kpre ∧ CfwsToks post kpost

/-- An addr-spec `local-part "@" domain`. -/
structure Addr where
  lp : LP
  dom : Dom

def Addr.text (a : Addr) : Str := a.lp.text ++ 64 :: a.dom.text
def Addr.Ok (cfg : Cfg) (a : Addr) (R : Str) : Prop := a.lp.Ok cfg (64 :: (a.dom.text ++ R)) ∧ a.dom.Ok R
def Addr.fuel (a : Addr) : Nat := a.lp.fuel + a.dom.fuel
/-- The `AddrSpec` token: the local part, `ValueTerminal('@', 'address-at-symbol')`, the domain. -/
def Addr.Is (cfg : Cfg) (a : Addr) (R : Str) (tok : Tok) : Prop :=
  ∃ lt dt, tok = .node .addrSpec "addr-spec" [lt, VT [64] "address-at-symbol", dt] [] [] ∧
    a.lp.Is cfg (64 :: (a.dom.text ++ R)) lt ∧ a.dom.Is dt

/-! ## Helpers -/

theorem phraseEnd_facts {c : Nat} (h : isPhraseEnd c = true) :
    isAtomEnd c = true ∧ c ≠ 46 ∧ isCfwsLeader c = false ∧ isSpecial c = true ∧ c ≠ 34 := by
  have hs : isSpecial c = true := by
    simp only [isPhraseEnd, Bool.and_eq_true] at h; exact h.1
  refine ⟨by simp [isAtomEnd, hs], ?_, ?_, hs, ?_⟩
  · rintro rfl; exact absurd h (by decide)
  · cases hl : isCfwsLeader c
    · rfl
    · simp only [isCfwsLeader, isWsp, Bool.or_eq_true, beq_iff_eq] at hl
      rcases hl with (rfl | rfl) | rfl <;> exact absurd h (by decide)
  · rintro rfl; exact absurd h (by decide)

theorem lpEnd_datFollow {R : Str} (h : LpEnd R) : DatFollow R := by
  rcases h with rfl | h
  · exact .inl rfl
  · cases R with
    | nil => exact .inl rfl
    | cons c t =>
      simp only [headIs, Bool.and_eq_true] at h
      obtain ⟨h1, h2, -⟩ := phraseEnd_facts h.2
      exact .inr ⟨by simpa [headIs] using h1, by simpa [headIs] using h2⟩

theorem lpEnd_noReparse {R : Str} (h : LpEnd R) :
    headIs (fun c => c == 92 || !isPhraseEnd c) R = false := by
  rcases h with rfl | h
  · rfl
  · cases R with
    | nil => rfl
    | cons c t =>
      simp only [headIs, Bool.and_eq_true, bne_iff_ne, ne_eq] at h ⊢
      have : (c == 92) = false := by simpa using h.1
      simp [this, h.2]

theorem optCfws_append {pre : List Seg} {m : Str} (hne : m ≠ []) (h : OptCfws pre m) (X : Str) :
    OptCfws pre (m ++ X) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · refine .inl ⟨h1, ?_⟩
    cases m with
    | nil => exact absurd rfl hne
    | cons c m => simpa [headIs] using h2
  · exact .inr ⟨h1, h2, follows_append _ hne h3⟩

theorem optCfws_notLeader {pre : List Seg} {u : Str} (h : OptCfws pre u) : headIs isCfwsLeader u = false :=
  optCfws_head h

theorem startsWith_ewApp {e : Str} (h : startsWith e (S "=?") = true) (X : Str) :
    startsWith (e ++ X) (S "=?") = true := by
  obtain ⟨t, rfl⟩ := startsWith_eq_head h
  rfl

/-! ## `get_local_part` -/

/-- `get_local_part` after the leading CFWS (`kpre` the leader's CFWSList, or nothing),
:1503-1527, as the model writes it. -/
def lpBody (cfg : Cfg) (n : Nat) (kpre : List Tok) (value : Str) : EPy (Tok × Str) := do
  if value.isEmpty then throw (.hpe (S "expected local-part but found '" ++ value ++ S "'"))
  let c := value.headD 0
  let (tok, value) ←
    match getDotAtom cfg n value with
    | .ok r => pure r
    | .error e =>
      if e.isHpe then
        match getWord cfg n value with
        | .ok r => pure r
        | .error e2 =>
          if e2.isHpe then
            if c != 92 && isPhraseEnd c then throw e2 else pure (plainL [], value)
          else throw e2
      else throw e
  let tok := prependAll kpre tok
  let lp := (mkL .localPart).push tok
  if headIs (fun c => c == 92 || !isPhraseEnd c) value then
    let (o, value) ← getObsLocalPart cfg n (lp.str ++ value)
    let lp := if o.ty == "invalid-obs-local-part" then
        lp.addDefect (invalidHeader (S "local-part is not dot-atom, quoted-string, or obs-local-part"))
      else lp.addDefect (obsoleteHeader (S "local-part is not a dot-atom (contains CFWS)"))
    pure (lp.setKids [o], value)
  else pure (lp, value)

theorem getLocalPart_pre (cfg : Cfg) (n : Nat) {pre : List Seg} {u : Str} (hpre : OptCfws pre u)
    (hn : (segsText pre).length < n) :
    ∃ kpre, CfwsToks pre kpre ∧ getLocalPart cfg n (segsText pre ++ u) = lpBody cfg n kpre u := by
  rcases hpre with ⟨rfl, hl⟩ | ⟨hne', hok, hf⟩
  · refine ⟨[], rfl, ?_⟩
    unfold getLocalPart lpBody
    simp only [segsText, List.nil_append, hl, Bool.false_eq_true, ↓reduceIte, pure_bind]
    rfl
  · obtain ⟨cs, h1, h2, _⟩ := cfwsSpec_proven.1 n pre u hne' hok hf hn
    obtain ⟨c0, t0, hct, hc⟩ := segs_head hne' hok u
    refine ⟨[.node .cfws "cfws" cs [] []], ?_, ?_⟩
    · cases pre with
      | nil => exact absurd rfl hne'
      | cons g gs => exact ⟨cs, rfl, h2⟩
    · have hcf : getCfws n (c0 :: t0) = .ok (.node .cfws "cfws" cs [] [], u) := by rw [← hct]; exact h1
      unfold getLocalPart lpBody
      rw [hct]
      simp only [headIs, hc, ↓reduceIte, hcf, bind, Except.bind]
      rfl

theorem lpBody_ok (cfg : Cfg) (n : Nat) (kpre : List Tok) {u R : Str} {tok : Tok} (hu : u ≠ [])
    (hd : getDotAtom cfg n u = .ok (tok, R)) (hR : LpEnd R) :
    lpBody cfg n kpre u = .ok (.node .localPart "local-part" [prependAll kpre tok] [] [], R) := by
  cases u with
  | nil => exact absurd rfl hu
  | cons c t =>
    unfold lpBody
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hd, pure_bind, bind, Except.bind,
      pure, Except.pure, lpEnd_noReparse hR]
    rfl

theorem lpBody_nil (cfg : Cfg) (n : Nat) (kpre : List Tok) :
    lpBody cfg n kpre [] = .error (.hpe (S "expected local-part but found ''")) := rfl

theorem lpBody_err (cfg : Cfg) (n : Nat) (kpre : List Tok) {u : Str} {e : EExc} (hu : u ≠ [])
    (hd : getDotAtom cfg n u = .error e) (he : e.isHpe = false) :
    lpBody cfg n kpre u = .error e := by
  cases u with
  | nil => exact absurd rfl hu
  | cons c t =>
    unfold lpBody
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hd, he, pure_bind, bind, Except.bind]
    rfl

theorem lpBody_word_err (cfg : Cfg) (n : Nat) (kpre : List Tok) {c : Nat} {t : Str} {e e2 : EExc}
    (hd : getDotAtom cfg n (c :: t) = .error e) (he : e.isHpe = true)
    (hw : getWord cfg n (c :: t) = .error e2) (he2 : e2.isHpe = true) (hc : (c != 92 && isPhraseEnd c) = true) :
    lpBody cfg n kpre (c :: t) = .error e2 := by
  unfold lpBody
  simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hd, he, hw, he2, List.headD_cons, hc,
    pure_bind, bind, Except.bind]
  rfl

/-- `get_local_part` on a local part before `R` that takes no obs-local-part branch. -/
theorem lp_parse (cfg : Cfg) (n : Nat) (p : LP) (R : Str) (hp : p.Ok cfg R) (hR : LpEnd R)
    (hn : p.fuel < n) :
    ∃ tok, getLocalPart cfg n (p.text ++ R) = .ok (tok, R) ∧ p.Is cfg R tok := by
  cases p with
  | runs pre w xs post =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := hp
    simp only [LP.fuel] at hn
    have hlen1 : (segsText pre).length < n := by simp at hn; omega
    obtain ⟨ks, kpre0, kpost, d1, d2, d3, d4⟩ := dotAtomSpec_proven.1 cfg n [] w xs post R
      (optCfws_nil_joinDots xs h2) h2 h3 h4 h5 (fun _ => lpEnd_datFollow hR) (by omega)
      (by simp [segsText] at hn ⊢; omega)
    simp only [CfwsToks] at d3; subst d3
    obtain ⟨kpre, hk, e⟩ := getLocalPart_pre cfg n (optCfws_joinDots h2 h1 (segsText post ++ R)) hlen1
    refine ⟨.node .localPart "local-part" [.node .dotAtom "dot-atom"
        (kpre ++ .node .dotAtomText "dot-atom-text" ks [] [] :: kpost) [] []] [] [], ?_,
      ks, kpre, kpost, rfl, d2, hk, d4⟩
    simp only [LP.text, List.append_assoc]
    rw [e]
    simp only [segsText, List.nil_append, List.append_assoc] at d1
    rw [lpBody_ok cfg n kpre (joinDots_ne w xs h2 _) d1 hR, prependAll_node hk]
  | ew pre e post =>
    obtain ⟨h1, h2, ⟨t, h3⟩, h4⟩ := hp
    simp only [LP.fuel] at hn
    have hlen1 : (segsText pre).length < n := by simp at hn; omega
    obtain ⟨e', rfl⟩ := startsWith_eq_head h2
    obtain ⟨kpre0, kpost, d1, d2, d3⟩ := dotAtomSpec_proven.2.2.1 cfg n []
      (61 :: 63 :: e' ++ segsText post ++ R) t post R (.inl ⟨rfl, rfl⟩)
      rfl (by simpa [List.append_assoc] using h3) h4
      (by simp [segsText] at hn ⊢; omega)
    simp only [CfwsToks] at d2; subst d2
    obtain ⟨kpre, hk, e⟩ := getLocalPart_pre cfg n
      (optCfws_append (by simp) h1 (segsText post ++ R)) hlen1
    refine ⟨.node .localPart "local-part" [.node .dotAtom "dot-atom" (kpre ++ t :: kpost) [] []] [] [],
      ?_, t, kpre, kpost, h3, rfl, hk, d3⟩
    simp only [LP.text, List.append_assoc, List.cons_append] at e ⊢
    rw [e]
    simp only [segsText, List.nil_append, List.append_assoc, List.cons_append] at d1
    rw [lpBody_ok cfg n kpre (by simp) d1 hR, prependAll_node hk]

/-! ## `get_domain` on the two domain forms -/

theorem dom_parse (cfg : Cfg) (n : Nat) (d : Dom) (R : Str) (hd : d.Ok R) (hn : d.fuel < n) :
    ∃ tok, getDomain cfg n (d.text ++ R) = .ok (tok, R) ∧ d.Is tok := by
  cases d with
  | runs pre w xs post =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hd
    simp only [Dom.fuel] at hn
    obtain ⟨ks, kpre, kpost, e1, e2, e3, e4⟩ := domainSpec_proven.2.2.1 cfg n pre w xs post R
      h1 h2 h3 h4 h5 h6 h7 h8 (by omega) (by omega)
    exact ⟨_, by simpa [Dom.text, List.append_assoc] using e1, ks, kpre, kpost, rfl, e2, e3, e4⟩
  | lit pre w1 dd w2 post =>
    obtain ⟨h1, h2, h3⟩ := hd
    simp only [Dom.fuel] at hn
    obtain ⟨ds, kpre, kpost, e1, e2, e3, e4⟩ := domainSpec_proven.2.1 cfg n pre w1 dd w2 post R
      h1 h2 h3 hn
    exact ⟨_, by simpa [Dom.text, List.append_assoc] using e1, ds, kpre, kpost, rfl, e2, e3, e4⟩

theorem lpEnd_at (X : Str) : LpEnd (64 :: X) := .inr (by simp only [headIs]; decide)

/-- `get_addr_spec` on an addr-spec before `R`. -/
theorem addr_parse (cfg : Cfg) (n : Nat) (a : Addr) (R : Str) (ha : a.Ok cfg R) (hn : a.fuel < n) :
    ∃ tok, getAddrSpec cfg n (a.text ++ R) = .ok (tok, R) ∧ a.Is cfg R tok := by
  obtain ⟨h1, h2⟩ := ha
  simp only [Addr.fuel] at hn
  obtain ⟨lt, l1, l2⟩ := lp_parse cfg n a.lp _ h1 (lpEnd_at _) (by omega)
  obtain ⟨dt, d1, d2⟩ := dom_parse cfg n a.dom R h2 (by omega)
  refine ⟨_, ?_, lt, dt, rfl, l2, d2⟩
  simp only [Addr.text, List.append_assoc, List.cons_append]
  unfold getAddrSpec
  rw [l1]
  simp only [bind, Except.bind, pure, Except.pure]
  rw [d1]
  rfl

/-! ## The addr-spec statement -/

/-- `addr-spec = local-part "@" domain` (docstring :1687), `local-part = dot-atom / quoted-string /
obs-local-part` (:1496). For every `_ew.decode` (`cfg`):
* a local part (`LP`: `[CFWS]` atext runs or an encoded word `[CFWS]`), `@` and a domain (`Dom`:
  `[CFWS]` atext runs `[CFWS]`, or a domain literal) before any rest `R` the domain allows give `R`
  and the `AddrSpec` of the `LocalPart`, `ValueTerminal('@', 'address-at-symbol')` and the
  `Domain` (`Addr.Is`);
* a local part followed by a rest that does not start with `@` but with another `PHRASE_ENDS`
  character than a backslash, or nothing, gives that rest and the `AddrSpec` of the `LocalPart`
  alone, with the defect "addr-spec local part with no domain" (:1694-1697);
* CFWS and then nothing raises "expected local-part but found ''" (:1503-1505);
* after the optional CFWS, a `PHRASE_ENDS` character other than a backslash raises
  `get_word`'s "Expected 'atom' or 'quoted-string' but found '<rest>'" (re-raised at :1513-1514);
* an exception of `get_encoded_word` other than `HeaderParseError` propagates.
Local parts followed by anything else take the obs-local-part branch (:1519-1526), which re-parses
the decoded text and is refuted (`textlibs-email-local-part-rest`, gh-152519). -/
def AddrSpecSpec : Prop :=
  (∀ (cfg : Cfg) (n : Nat) (a : Addr) (R : Str), a.Ok cfg R → a.fuel < n →
    ∃ tok, getAddrSpec cfg n (a.text ++ R) = .ok (tok, R) ∧ a.Is cfg R tok) ∧
  (∀ (cfg : Cfg) (n : Nat) (p : LP) (R : Str), p.Ok cfg R → LpEnd R → headIs (· == 64) R = false →
    p.fuel < n →
    ∃ lt, getAddrSpec cfg n (p.text ++ R) =
        .ok (.node .addrSpec "addr-spec" [lt] [invalidHeader (S "addr-spec local part with no domain")] [], R) ∧
      p.Is cfg R lt) ∧
  (∀ (cfg : Cfg) (n : Nat) (pre : List Seg), OptCfws pre [] → (segsText pre).length < n →
    getAddrSpec cfg n (segsText pre) = .error (.hpe (S "expected local-part but found ''"))) ∧
  (∀ (cfg : Cfg) (n : Nat) (pre : List Seg) (u : Str), OptCfws pre u → (segsText pre).length < n →
    headIs (fun c => c != 92 && isPhraseEnd c) u = true →
    getAddrSpec cfg n (segsText pre ++ u) =
      .error (.hpe (S "Expected 'atom' or 'quoted-string' but found '" ++ u ++ S "'"))) ∧
  (∀ (cfg : Cfg) (n : Nat) (pre : List Seg) (u : Str) (e : EExc), OptCfws pre u →
    startsWith u (S "=?") = true → getEncodedWord cfg u "vtext" = .error e → e.isHpe = false →
    (segsText pre).length < n → getAddrSpec cfg n (segsText pre ++ u) = .error e)

/-- `get_local_part` refuses a `PHRASE_ENDS` character other than a backslash after the CFWS. -/
theorem lp_special (cfg : Cfg) (n : Nat) {pre : List Seg} {u : Str} (hpre : OptCfws pre u)
    (hn : (segsText pre).length < n) (hu : headIs (fun c => c != 92 && isPhraseEnd c) u = true) :
    getLocalPart cfg n (segsText pre ++ u) =
      .error (.hpe (S "Expected 'atom' or 'quoted-string' but found '" ++ u ++ S "'")) := by
  obtain ⟨kpre, _, h⟩ := getLocalPart_pre cfg n hpre hn
  rw [h]
  cases u with
  | nil => simp [headIs] at hu
  | cons c t =>
    have hc : (c != 92 && isPhraseEnd c) = true := by simpa [headIs] using hu
    have hpe : isPhraseEnd c = true := by simp only [Bool.and_eq_true] at hc; exact hc.2
    obtain ⟨ha, _, hl, hs, h34⟩ := phraseEnd_facts hpe
    have h0 : OptCfws [] (c :: t) := .inl ⟨rfl, by simpa [headIs] using hl⟩
    have hd := dotAtomSpec_proven.2.2.2.2.2 cfg n [] (c :: t) h0 (by simp [segsText]; omega)
      (by simp [segsText]) (.inr (by simpa [headIs] using ha))
    have hw := wordSpec_proven.2.2.1 cfg n [] (c :: t) h0 (by simp [segsText]; omega)
      (by simp [headIs, hs, h34])
    simp only [segsText, List.nil_append] at hd hw
    exact lpBody_word_err cfg n kpre hd rfl hw rfl hc

/-- A non-`HeaderParseError` from `get_encoded_word` propagates out of `get_local_part`. -/
theorem lp_ewErr (cfg : Cfg) (n : Nat) {pre : List Seg} {u : Str} {e : EExc} (hpre : OptCfws pre u)
    (hs : startsWith u (S "=?") = true) (hew : getEncodedWord cfg u "vtext" = .error e)
    (he : e.isHpe = false) (hn : (segsText pre).length < n) :
    getLocalPart cfg n (segsText pre ++ u) = .error e := by
  obtain ⟨kpre, _, h⟩ := getLocalPart_pre cfg n hpre hn
  rw [h]
  have hd := dotAtomSpec_proven.2.2.2.1 cfg n [] u e (.inl ⟨rfl, by
    obtain ⟨t, rfl⟩ := startsWith_eq_head hs; rfl⟩) hs hew he (by simp [segsText]; omega)
  simp only [segsText, List.nil_append] at hd
  obtain ⟨t, rfl⟩ := startsWith_eq_head hs
  exact lpBody_err cfg n kpre (by simp) hd he

theorem addrSpecSpec_proven : AddrSpecSpec := by
  refine ⟨addr_parse, ?_, ?_, ?_, ?_⟩
  · intro cfg n p R hp hR h64 hn
    obtain ⟨lt, l1, l2⟩ := lp_parse cfg n p R hp hR hn
    refine ⟨lt, ?_, l2⟩
    unfold getAddrSpec
    rw [l1]
    simp only [bind, Except.bind, pure, Except.pure]
    cases R with
    | nil => rfl
    | cons c t =>
      have : c ≠ 64 := by simpa [headIs] using h64
      split
      · rename_i v hv; simp only [List.cons.injEq] at hv; exact absurd hv.1 this
      · rfl
  · intro cfg n pre hpre hn
    obtain ⟨kpre, _, h⟩ := getLocalPart_pre cfg n hpre hn
    simp only [List.append_nil] at h
    unfold getAddrSpec
    rw [h, lpBody_nil]
    rfl
  · intro cfg n pre u hpre hn hu
    unfold getAddrSpec
    rw [lp_special cfg n hpre hn hu]
    rfl
  · intro cfg n pre u e hpre hs hew he hn
    unfold getAddrSpec
    rw [lp_ewErr cfg n hpre hs hew he hn]
    rfl

end PyLean.TextLibs.Email

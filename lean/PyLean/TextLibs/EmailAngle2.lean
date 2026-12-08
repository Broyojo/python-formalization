import PyLean.TextLibs.EmailAngle

/-!
`get_obs_route` (:1702-1743) on routes `@d1,@d2,...:` and `get_angle_addr` (:1745-1789) of
`Lib/email/_header_value_parser.py` (CPython 3.15.2) against their grammar, over the addr-specs
of `EmailAngle.lean` (no obs-local-part branch: the scope of gh-152519).
-/

namespace PyLean.TextLibs.Email

open PyLean.UnicodeObj

theorem headIs_pre {pre : List Seg} {m : Str} (hpre : OptCfws pre m) {p : Nat → Bool}
    (hp : ∀ c, isCfwsLeader c = true → p c = false) (hm : headIs p m = false) (hne : m ≠ [])
    (X : Str) : headIs p (segsText pre ++ m ++ X) = false := by
  rcases hpre with ⟨rfl, _⟩ | ⟨hne', hok, _⟩
  · cases m with
    | nil => exact absurd rfl hne
    | cons c t => simpa [segsText, headIs] using hm
  · obtain ⟨c, t, hct, hc⟩ := segs_head hne' hok (m ++ X)
    rw [List.append_assoc, hct]
    exact hp c hc

theorem lp_head (cfg : Cfg) {p : LP} {R : Str} (hp : p.Ok cfg R) {q : Nat → Bool}
    (hq : ∀ c, isCfwsLeader c = true → q c = false) (h61 : q 61 = false)
    (hat : ∀ c, isAtomEnd c = false → q c = false) (X : Str) :
    headIs q (p.text ++ X) = false ∧ p.text ++ X ≠ [] := by
  cases p with
  | runs pre w xs post =>
    obtain ⟨h1, h2, -⟩ := hp
    obtain ⟨c, t, hct, hc⟩ := joinDots_head w xs [] h2
    simp only [List.append_nil] at hct
    have hm : headIs q (joinDots w xs) = false := by rw [hct]; exact hat c hc
    have hne : joinDots w xs ≠ [] := by rw [hct]; simp
    refine ⟨?_, ?_⟩
    · have := headIs_pre h1 hq hm hne (segsText post ++ X)
      simpa [LP.text, List.append_assoc] using this
    · simp [LP.text, hne]
  | ew pre e post =>
    obtain ⟨h1, h2, -⟩ := hp
    obtain ⟨e', rfl⟩ := startsWith_eq_head h2
    refine ⟨?_, by simp [LP.text]⟩
    have := headIs_pre h1 hq (by simpa [headIs] using h61) (by simp) (segsText post ++ X)
    simpa [LP.text, List.append_assoc] using this

theorem addr_head (cfg : Cfg) {a : Addr} {R : Str} (ha : a.Ok cfg R) {q : Nat → Bool}
    (hq : ∀ c, isCfwsLeader c = true → q c = false) (h61 : q 61 = false)
    (hat : ∀ c, isAtomEnd c = false → q c = false) (X : Str) :
    headIs q (a.text ++ X) = false ∧ a.text ++ X ≠ [] := by
  have := lp_head cfg ha.1 hq h61 hat (64 :: (a.dom.text ++ X))
  simpa [Addr.text, List.append_assoc] using this

theorem leader_ne (k : Nat) (hk : isCfwsLeader k = false) : ∀ c, isCfwsLeader c = true → (c == k) = false := by
  intro c hc
  cases h : (c == k)
  · rfl
  · simp at h; subst h; rw [hk] at hc; cases hc

theorem atomEnd_ne (k : Nat) (hk : isAtomEnd k = true) : ∀ c, isAtomEnd c = false → (c == k) = false := by
  intro c hc
  cases h : (c == k)
  · rfl
  · simp at h; subst h; rw [hk] at hc; cases hc

theorem dom_notLeader {d : Dom} {R : Str} (h : d.Ok R) : headIs isCfwsLeader R = false := by
  cases d with
  | runs => exact optCfws_head h.2.2.2.2.1
  | lit => exact optCfws_head h.2.2

/-! ## `get_obs_route` -/

/-- `,@d` for each domain. -/
def routeTail : List Dom → Str
  | [] => []
  | d :: ds => 44 :: 64 :: (d.text ++ routeTail ds)

/-- Each domain is well formed before what follows it. -/
def RouteOk : List Dom → Str → Prop
  | [], _ => True
  | d :: ds, X => d.Ok (routeTail ds ++ X) ∧ RouteOk ds X

/-- `ListSeparator`, `RouteComponentMarker` and the `Domain` for each domain. -/
def RouteIs : List Dom → List Tok → Prop
  | [], ks => ks = []
  | d :: ds, ks => ∃ t ks', ks = ListSeparator :: RouteComponentMarker :: t :: ks' ∧ d.Is t ∧ RouteIs ds ks'

def routeFuel (ds : List Dom) (n : Nat) : Prop := ∀ d ∈ ds, d.fuel + ds.length < n

theorem routeLoop2_ok (cfg : Cfg) (V : Str) (hV : headIs (· == 44) V = false) :
    ∀ (ds : List Dom) (n : Nat) (K : List Tok), RouteOk ds V → routeFuel ds n → 0 < n →
      ∃ ks, obsRouteLoop2 cfg n (routeTail ds ++ V) (.node .obsRoute "obs-route" K [] []) =
        .ok (.node .obsRoute "obs-route" (K ++ ks) [] [], V) ∧ RouteIs ds ks
  | [], n, K, _, _, hn => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    refine ⟨[], ?_, rfl⟩
    simp only [routeTail, List.nil_append, List.append_nil]
    unfold obsRouteLoop2
    split
    · simp_all [headIs]
    · rfl
  | d :: ds, n, K, ⟨hd, hds⟩, hf, hn => by
    have hl := hf d (by simp)
    simp only [List.length_cons] at hl
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨t, e1, e2⟩ := dom_parse cfg m d (routeTail ds ++ V) hd (by omega)
    obtain ⟨ks, f1, f2⟩ := routeLoop2_ok cfg V hV ds m (K ++ [ListSeparator, RouteComponentMarker, t]) hds
      (fun q hq => by have := hf q (by simp [hq]); simp only [List.length_cons] at this; omega) (by omega)
    refine ⟨ListSeparator :: RouteComponentMarker :: t :: ks, ?_, t, ks, rfl, e2, f2⟩
    simp only [routeTail, List.cons_append, List.append_assoc]
    simp only [obsRouteLoop2, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, optCfws, headIs,
      show isCfwsLeader 64 = false from rfl, pure, Except.pure, bind, Except.bind]
    try simp only [List.append_assoc] at e1
    rw [e1]
    simp only [Tok.push, List.append_assoc, List.cons_append, List.nil_append] at f1 ⊢
    rw [f1]

/-- `obs-route = obs-domain-list ":"`, `obs-domain-list = *(CFWS / ",") "@" domain *("," [CFWS]
["@" domain])` (docstring :1703-1704), on `@d1,@d2,...,@dk` followed by `V` (each domain a `Dom`,
well formed before what follows it):
* `V = ':' + Y` gives `Y` and the `ObsRoute` of `RouteComponentMarker`, the first `Domain`, then
  `ListSeparator`, `RouteComponentMarker` and the `Domain` of each further one, and
  `ValueTerminal(':', 'end-of-obs-route-marker')`;
* `V` empty raises "end of header while parsing obs-route";
* `V` starting with another character than `,` or `:` raises
  "expected ':' marking end of obs-route but found '<V>'";
* a value that starts with neither `@`, `,` nor CFWS (or is empty) raises
  "expected obs-route domain but found '<value>'". -/
def ObsRouteSpec : Prop :=
  (∀ (cfg : Cfg) (n : Nat) (d : Dom) (ds : List Dom) (Y : Str),
    RouteOk (d :: ds) (58 :: Y) → routeFuel (d :: ds) n →
    ∃ t ks, getObsRoute cfg n (64 :: (d.text ++ routeTail ds ++ 58 :: Y)) =
        .ok (.node .obsRoute "obs-route"
          (RouteComponentMarker :: t :: ks ++ [VT [58] "end-of-obs-route-marker"]) [] [], Y) ∧
      d.Is t ∧ RouteIs ds ks) ∧
  (∀ (cfg : Cfg) (n : Nat) (d : Dom) (ds : List Dom),
    RouteOk (d :: ds) [] → routeFuel (d :: ds) n →
    getObsRoute cfg n (64 :: (d.text ++ routeTail ds)) =
      .error (.hpe (S "end of header while parsing obs-route"))) ∧
  (∀ (cfg : Cfg) (n : Nat) (d : Dom) (ds : List Dom) (V : Str),
    RouteOk (d :: ds) V → routeFuel (d :: ds) n → headIs (fun c => c != 44 && c != 58) V = true →
    getObsRoute cfg n (64 :: (d.text ++ routeTail ds ++ V)) =
      .error (.hpe (S "expected ':' marking end of obs-route but found '" ++ V ++ S "'"))) ∧
  (∀ (cfg : Cfg) (n : Nat) (u : Str), 0 < n →
    headIs (fun c => isCfwsLeader c || c == 44 || c == 64) u = false →
    getObsRoute cfg n u = .error (.hpe (S "expected obs-route domain but found '" ++ u ++ S "'")))

/-- The route up to its end, the common part of the first three clauses. -/
theorem obsRoute_run (cfg : Cfg) (n : Nat) (d : Dom) (ds : List Dom) (V : Str)
    (hV : headIs (· == 44) V = false) (hok : RouteOk (d :: ds) V) (hf : routeFuel (d :: ds) n) :
    ∃ t ks, getObsRoute cfg n (64 :: (d.text ++ routeTail ds ++ V)) =
      (match V with
        | [] => throw (.hpe (S "end of header while parsing obs-route"))
        | 58 :: v' => pure ((Tok.node .obsRoute "obs-route" (RouteComponentMarker :: t :: ks) [] []).push
            (VT [58] "end-of-obs-route-marker"), v')
        | _ => throw (.hpe (S "expected ':' marking end of obs-route but found '" ++ V ++ S "'"))) ∧
      d.Is t ∧ RouteIs ds ks := by
  obtain ⟨hd, hds⟩ := hok
  have hl := hf d (by simp)
  simp only [List.length_cons] at hl
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨t, e1, e2⟩ := dom_parse cfg (m + 1) d (routeTail ds ++ V) hd (by omega)
  obtain ⟨ks, f1, f2⟩ := routeLoop2_ok cfg V hV ds (m + 1) [RouteComponentMarker, t] hds
    (fun q hq => by have := hf q (by simp [hq]); simp only [List.length_cons] at this; omega) (by omega)
  refine ⟨t, ks, ?_, e2, f2⟩
  unfold getObsRoute
  simp only [obsRouteLoop1, show isCfwsLeader 64 = false from rfl, show (64 == 44) = false from rfl,
    Bool.false_eq_true, ↓reduceIte, pure, Except.pure, bind, Except.bind]
  simp only [List.append_assoc] at e1 ⊢
  rw [e1]
  simp only [mkL, LC.defTy, Tok.push, List.nil_append] at f1 ⊢
  rw [show [RouteComponentMarker] ++ [t] = [RouteComponentMarker, t] from rfl, f1]
  rfl

theorem obsRouteSpec_proven : ObsRouteSpec := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro cfg n d ds Y hok hf
    obtain ⟨t, ks, h, h1, h2⟩ := obsRoute_run cfg n d ds (58 :: Y) rfl hok hf
    refine ⟨t, ks, ?_, h1, h2⟩
    rw [h]; rfl
  · intro cfg n d ds hok hf
    obtain ⟨t, ks, h, -, -⟩ := obsRoute_run cfg n d ds [] rfl hok hf
    simp only [List.append_nil] at h
    rw [h]; rfl
  · intro cfg n d ds V hok hf hV
    cases V with
    | nil => simp [headIs] at hV
    | cons c t' =>
      simp only [headIs, Bool.and_eq_true, bne_iff_ne, ne_eq] at hV
      have h44 : headIs (· == 44) (c :: t') = false := by simpa [headIs] using hV.1
      obtain ⟨t, ks, h, -, -⟩ := obsRoute_run cfg n d ds (c :: t') h44 hok hf
      rw [h]
      split <;> first | rfl | simp_all
  · intro cfg n u hn hu
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    unfold getObsRoute
    cases u with
    | nil => simp [obsRouteLoop1]; rfl
    | cons c t =>
      simp only [headIs, Bool.or_eq_false_iff] at hu
      obtain ⟨⟨h1, h2⟩, h3⟩ := hu
      simp only [obsRouteLoop1, h1, h2, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, bind,
        Except.bind]
      split <;> first | rfl | simp_all

/-! ## `get_angle_addr` -/

/-- `get_angle_addr` after the addr-spec check of :1758-1764, as the model writes it. -/
def aaMain (cfg : Cfg) (n : Nat) (a : Tok) (value : Str) : EPy (Tok × Str) := do
    let (a, tok, value) ←
      match getAddrSpec cfg n value with
      | .ok (tok, v) => pure (a, tok, v)
      | .error e =>
        if !e.isHpe then throw e
        else
          match getObsRoute cfg n value with
          | .ok (route, v) => do
            let a := (a.addDefect (obsoleteHeader (S "obsolete route specification in angle-addr"))).push route
            let (tok, v) ← getAddrSpec cfg n v
            pure (a, tok, v)
          | .error e2 =>
            if e2.isHpe then
              throw (.hpe (S "expected addr-spec or obs-route but found '" ++ value ++ S "'"))
            else throw e2
    let a := a.push tok
    let (a, value) := match value with
      | 62 :: v => (a, v)
      | _ => (a.addDefect (invalidHeader (S "missing trailing '>' on angle-addr")), value)
    optCfws n (a.push (VT [62] "angle-addr-end")) value

/-- `get_angle_addr` after the `<`. -/
def aaAfter (cfg : Cfg) (n : Nat) (a : Tok) (value : Str) : EPy (Tok × Str) :=
    match value with
    | 62 :: v =>
      pure ((a.push (VT [62] "angle-addr-end")).addDefect
        (invalidHeader (S "null addr-spec in angle-addr")), v)
    | _ => aaMain cfg n a value

def aaStart : Tok := VT [60] "angle-addr-start"
def aaEnd : Tok := VT [62] "angle-addr-end"

theorem getAngleAddr_lt (cfg : Cfg) (n : Nat) {pre : List Seg} {u : Str} (hpre : OptCfws pre [60])
    (hn : (segsText pre).length < n) :
    ∃ kpre, CfwsToks pre kpre ∧ getAngleAddr cfg n (segsText pre ++ 60 :: u) =
      aaAfter cfg n (.node .angleAddr "angle-addr" (kpre ++ [aaStart]) [] []) u := by
  have hpre' : OptCfws pre (60 :: u) := by simpa using optCfws_append (by simp) hpre u
  obtain ⟨kpre, e1, e2⟩ := optCfws_part hpre' hn .angleAddr (LC.defTy .angleAddr) []
  refine ⟨kpre, e2, ?_⟩
  unfold getAngleAddr
  simp only [mkL] at e1 ⊢
  rw [e1]
  simp only [bind, Except.bind, List.nil_append]
  unfold aaAfter aaMain
  rfl

theorem aaAfter_main (cfg : Cfg) (n : Nat) (a : Tok) {u : Str} (hu : headIs (· == 62) u = false) :
    aaAfter cfg n a u = aaMain cfg n a u := by
  unfold aaAfter
  split
  · simp [headIs] at hu
  · rfl

/-- The `>` check and the trailing CFWS, :1777-1789. -/
def aaTail (n : Nat) (a : Tok) (value : Str) : EPy (Tok × Str) :=
  let (a, value) := match value with
    | 62 :: v => (a, v)
    | _ => (a.addDefect (invalidHeader (S "missing trailing '>' on angle-addr")), value)
  optCfws n (a.push (VT [62] "angle-addr-end")) value

theorem aaMain_addr (cfg : Cfg) (n : Nat) (a : Tok) {u R : Str} {tok : Tok}
    (h : getAddrSpec cfg n u = .ok (tok, R)) : aaMain cfg n a u = aaTail n (a.push tok) R := by
  unfold aaMain aaTail
  rw [h]
  rfl

theorem optCfws_node (n : Nat) (c : LC) (t : String) (K : List Tok) (ds : List Defect)
    (a : List (String × AV)) (v : Str) :
    optCfws n (.node c t K ds a) v =
      (optCfws n (.node c t K [] []) v >>= fun p => pure (.node c t p.1.kids ds a, p.2)) := by
  unfold optCfws
  split
  · cases getCfws n v <;> rfl
  · rfl

theorem aaTail_gt (n : Nat) (K : List Tok) (ds : List Defect) {post : List Seg} {r : Str}
    (hpost : OptCfws post r) (hn : (segsText post).length < n) :
    ∃ kpost, aaTail n (.node .angleAddr "angle-addr" K ds []) (62 :: (segsText post ++ r)) =
      .ok (.node .angleAddr "angle-addr" (K ++ aaEnd :: kpost) ds [], r) ∧ CfwsToks post kpost := by
  obtain ⟨kpost, e1, e2⟩ := optCfws_part hpost hn .angleAddr "angle-addr" (K ++ [aaEnd])
  refine ⟨kpost, ?_, e2⟩
  unfold aaTail
  simp only [Tok.push, aaEnd] at e1 ⊢
  rw [optCfws_node, e1]
  simp [bind, Except.bind, pure, Except.pure, Tok.kids]

theorem aaMain_route (cfg : Cfg) (n : Nat) (a : Tok) {u v R : Str} {e : EExc} {route tok : Tok}
    (h1 : getAddrSpec cfg n u = .error e) (he : e.isHpe = true)
    (h2 : getObsRoute cfg n u = .ok (route, v)) (h3 : getAddrSpec cfg n v = .ok (tok, R)) :
    aaMain cfg n a u = aaTail n (((a.addDefect (obsoleteHeader
      (S "obsolete route specification in angle-addr"))).push route).push tok) R := by
  unfold aaMain aaTail
  rw [h1]
  simp only [he, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [h2]
  simp only [bind, Except.bind]
  rw [h3]
  rfl

theorem aaMain_fail (cfg : Cfg) (n : Nat) (a : Tok) {u : Str} {e e2 : EExc}
    (h1 : getAddrSpec cfg n u = .error e) (he : e.isHpe = true)
    (h2 : getObsRoute cfg n u = .error e2) (he2 : e2.isHpe = true) :
    aaMain cfg n a u = .error (.hpe (S "expected addr-spec or obs-route but found '" ++ u ++ S "'")) := by
  unfold aaMain
  rw [h1]
  simp only [he, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [h2]
  simp only [he2, ↓reduceIte]
  rfl

theorem aaMain_raise (cfg : Cfg) (n : Nat) (a : Tok) {u : Str} {e : EExc}
    (h1 : getAddrSpec cfg n u = .error e) (he : e.isHpe = false) : aaMain cfg n a u = .error e := by
  unfold aaMain
  rw [h1]
  simp only [he, Bool.not_false, ↓reduceIte]
  rfl

theorem aaTail_missing (n : Nat) (K : List Tok) (ds : List Defect) {R : Str}
    (h62 : headIs (· == 62) R = false) (hl : headIs isCfwsLeader R = false) :
    aaTail n (.node .angleAddr "angle-addr" K ds []) R =
      .ok (.node .angleAddr "angle-addr" (K ++ [aaEnd])
        (ds ++ [invalidHeader (S "missing trailing '>' on angle-addr")]) [], R) := by
  cases R with
  | nil => rfl
  | cons c t =>
    have hc : c ≠ 62 := by simpa [headIs] using h62
    have hl' : isCfwsLeader c = false := by simpa [headIs] using hl
    unfold aaTail
    split
    rename_i heq
    split at heq
    · simp_all
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    simp only [optCfws, headIs, hl', Bool.false_eq_true, ↓reduceIte, Tok.addDefect, Tok.push, aaEnd]
    rfl

/-- The CFWS before `<` is well formed. -/
abbrev PreLt (pre : List Seg) : Prop := OptCfws pre [60]

/-- `angle-addr = [CFWS] "<" addr-spec ">" [CFWS] / obs-angle-addr`,
`obs-angle-addr = [CFWS] "<" obs-route addr-spec ">" [CFWS]` (docstring :1746-1747). For every
`_ew.decode` (`cfg`), CFWS `pre` before the `<`, CFWS `post` and rest `r`:
* after the optional CFWS, a value that does not start with `<` raises
  "expected angle-addr but found '<value>'" (:1754-1756);
* `<>` gives the rest after it (no trailing CFWS is read) and an `AngleAddr` of `pre`'s CFWSList,
  `<` and `>` with the defect "null addr-spec in angle-addr" (:1759-1765);
* `<` addr-spec `>` (an `Addr`, as `AddrSpecSpec`) followed by `post` gives `r` and the
  `AngleAddr` of `pre`'s CFWSList, `<`, the `AddrSpec`, `>` and `post`'s CFWSList;
* `<` addr-spec followed by a rest `R` that does not start with `>` gives `R` and the same with no
  trailing CFWS and the defect "missing trailing '>' on angle-addr" (:1777-1781);
* `<` obs-route (`@d1,...:`, as `ObsRouteSpec`) addr-spec `>` `post` gives `r` and the `AngleAddr`
  of `pre`'s CFWSList, `<`, the `ObsRoute`, the `AddrSpec`, `>` and `post`'s CFWSList, with the
  defect "obsolete route specification in angle-addr" (:1768-1775);
* `<` followed by nothing, or by `)`, `<`, `:`, `;`, `[` or `]` (on which both `get_addr_spec` and
  `get_obs_route` raise), raises "expected addr-spec or obs-route but found '<rest>'" (:1771-1773);
* `<` followed by a value on which `get_encoded_word` raises another exception than
  `HeaderParseError` raises it.
Fuel above the CFWS lengths and the address's fuel suffices. -/
def AngleAddrSpec : Prop :=
  (∀ (cfg : Cfg) (n : Nat) (pre : List Seg) (u : Str), OptCfws pre u → (segsText pre).length < n →
    headIs (· == 60) u = false →
    getAngleAddr cfg n (segsText pre ++ u) = .error (.hpe (S "expected angle-addr but found '" ++ u ++ S "'"))) ∧
  (∀ (cfg : Cfg) (n : Nat) (pre : List Seg) (r : Str), PreLt pre → (segsText pre).length < n →
    ∃ kpre, getAngleAddr cfg n (segsText pre ++ 60 :: 62 :: r) =
        .ok (.node .angleAddr "angle-addr" (kpre ++ [aaStart, aaEnd])
          [invalidHeader (S "null addr-spec in angle-addr")] [], r) ∧ CfwsToks pre kpre) ∧
  (∀ (cfg : Cfg) (n : Nat) (pre : List Seg) (a : Addr) (post : List Seg) (r : Str),
    PreLt pre → a.Ok cfg (62 :: (segsText post ++ r)) → OptCfws post r → a.fuel < n →
    (segsText pre ++ segsText post).length < n →
    ∃ kpre tok kpost, getAngleAddr cfg n (segsText pre ++ 60 :: (a.text ++ 62 :: (segsText post ++ r))) =
        .ok (.node .angleAddr "angle-addr" (kpre ++ aaStart :: tok :: aaEnd :: kpost) [] [], r) ∧
      a.Is cfg (62 :: (segsText post ++ r)) tok ∧ CfwsToks pre kpre ∧ CfwsToks post kpost) ∧
  (∀ (cfg : Cfg) (n : Nat) (pre : List Seg) (a : Addr) (R : Str),
    PreLt pre → a.Ok cfg R → headIs (· == 62) R = false → a.fuel < n → (segsText pre).length < n →
    ∃ kpre tok, getAngleAddr cfg n (segsText pre ++ 60 :: (a.text ++ R)) =
        .ok (.node .angleAddr "angle-addr" (kpre ++ [aaStart, tok, aaEnd])
          [invalidHeader (S "missing trailing '>' on angle-addr")] [], R) ∧
      a.Is cfg R tok ∧ CfwsToks pre kpre) ∧
  (∀ (cfg : Cfg) (n : Nat) (pre : List Seg) (d : Dom) (ds : List Dom) (a : Addr) (post : List Seg)
      (r : Str),
    PreLt pre → RouteOk (d :: ds) (58 :: (a.text ++ 62 :: (segsText post ++ r))) →
    a.Ok cfg (62 :: (segsText post ++ r)) → OptCfws post r → routeFuel (d :: ds) n → a.fuel < n →
    (segsText pre ++ segsText post).length < n →
    ∃ kpre t ks tok kpost, getAngleAddr cfg n
        (segsText pre ++ 60 :: 64 :: (d.text ++ routeTail ds ++ 58 :: (a.text ++ 62 :: (segsText post ++ r)))) =
        .ok (.node .angleAddr "angle-addr"
          (kpre ++ aaStart :: .node .obsRoute "obs-route"
            (RouteComponentMarker :: t :: ks ++ [VT [58] "end-of-obs-route-marker"]) [] [] ::
            tok :: aaEnd :: kpost)
          [obsoleteHeader (S "obsolete route specification in angle-addr")] [], r) ∧
      d.Is t ∧ RouteIs ds ks ∧ a.Is cfg (62 :: (segsText post ++ r)) tok ∧
      CfwsToks pre kpre ∧ CfwsToks post kpost) ∧
  (∀ (cfg : Cfg) (n : Nat) (pre : List Seg) (u : Str), PreLt pre → (segsText pre).length < n →
    (u = [] ∨ headIs (fun c => c == 41 || c == 60 || c == 58 || c == 59 || c == 91 || c == 93) u = true) →
    getAngleAddr cfg n (segsText pre ++ 60 :: u) =
      .error (.hpe (S "expected addr-spec or obs-route but found '" ++ u ++ S "'"))) ∧
  (∀ (cfg : Cfg) (n : Nat) (pre : List Seg) (u : Str) (e : EExc), PreLt pre →
    startsWith u (S "=?") = true → getEncodedWord cfg u "vtext" = .error e → e.isHpe = false →
    (segsText pre).length < n → getAngleAddr cfg n (segsText pre ++ 60 :: u) = .error e)

theorem angleAddrSpec_proven : AngleAddrSpec := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro cfg n pre u hpre hn hu
    obtain ⟨kpre, e1, _⟩ := optCfws_part hpre hn .angleAddr (LC.defTy .angleAddr) []
    unfold getAngleAddr
    simp only [mkL] at e1 ⊢
    rw [e1]
    simp only [bind, Except.bind]
    split <;> first | rfl | simp_all [headIs]
  · intro cfg n pre r hpre hn
    obtain ⟨kpre, hk, h⟩ := getAngleAddr_lt cfg n (u := 62 :: r) hpre hn
    refine ⟨kpre, ?_, hk⟩
    rw [h]
    simp [aaAfter, Tok.push, Tok.addDefect, aaEnd, aaStart]
    rfl
  · intro cfg n pre a post r hpre ha hpost hfa hn
    have hlen1 : (segsText pre).length < n := by simp at hn; omega
    have hlen2 : (segsText post).length < n := by simp at hn; omega
    obtain ⟨kpre, hk, h⟩ := getAngleAddr_lt cfg n (u := a.text ++ 62 :: (segsText post ++ r)) hpre hlen1
    obtain ⟨tok, t1, t2⟩ := addr_parse cfg n a _ ha hfa
    obtain ⟨kpost, k1, k2⟩ := aaTail_gt n (kpre ++ [aaStart, tok]) [] hpost hlen2
    refine ⟨kpre, tok, kpost, ?_, t2, hk, k2⟩
    rw [h, aaAfter_main cfg n _ (addr_head cfg ha (leader_ne 62 rfl) rfl (atomEnd_ne 62 rfl) _).1,
      aaMain_addr cfg n _ t1]
    simp only [Tok.push, List.append_assoc, List.cons_append, List.nil_append] at k1 ⊢
    rw [k1]
  · intro cfg n pre a R hpre ha h62 hfa hn
    obtain ⟨kpre, hk, h⟩ := getAngleAddr_lt cfg n (u := a.text ++ R) hpre hn
    obtain ⟨tok, t1, t2⟩ := addr_parse cfg n a _ ha hfa
    refine ⟨kpre, tok, ?_, t2, hk⟩
    rw [h, aaAfter_main cfg n _ (addr_head cfg ha (leader_ne 62 rfl) rfl (atomEnd_ne 62 rfl) _).1,
      aaMain_addr cfg n _ t1]
    simp only [Tok.push]
    rw [aaTail_missing n _ [] h62 (dom_notLeader ha.2)]
    simp
  · intro cfg n pre d ds a post r hpre hrt ha hpost hrf hfa hn
    have hlen1 : (segsText pre).length < n := by simp at hn; omega
    have hlen2 : (segsText post).length < n := by simp at hn; omega
    obtain ⟨kpre, hk, h⟩ := getAngleAddr_lt cfg n
      (u := 64 :: (d.text ++ routeTail ds ++ 58 :: (a.text ++ 62 :: (segsText post ++ r)))) hpre hlen1
    obtain ⟨t, ks, o1, o2, o3⟩ := obsRouteSpec_proven.1 cfg n d ds _ hrt hrf
    obtain ⟨tok, t1, t2⟩ := addr_parse cfg n a _ ha hfa
    have hx := addrSpecSpec_proven.2.2.2.1 cfg n [] (64 :: (d.text ++ routeTail ds ++ 58 ::
      (a.text ++ 62 :: (segsText post ++ r)))) (.inl ⟨rfl, rfl⟩) (by simp [segsText]; omega) rfl
    simp only [segsText, List.nil_append] at hx
    obtain ⟨kpost, k1, k2⟩ := aaTail_gt n (kpre ++ [aaStart, .node .obsRoute "obs-route"
        (RouteComponentMarker :: t :: ks ++ [VT [58] "end-of-obs-route-marker"]) [] [], tok])
      [obsoleteHeader (S "obsolete route specification in angle-addr")] hpost hlen2
    refine ⟨kpre, t, ks, tok, kpost, ?_, o2, o3, t2, hk, k2⟩
    rw [h, aaAfter_main cfg n _ rfl, aaMain_route cfg n _ hx rfl o1 t1]
    simp only [Tok.push, Tok.addDefect, List.nil_append, List.append_assoc, List.cons_append] at k1 ⊢
    rw [k1]
  · intro cfg n pre u hpre hn hu
    obtain ⟨kpre, _, h⟩ := getAngleAddr_lt cfg n (u := u) hpre hn
    rw [h]
    rcases hu with rfl | hu
    · have hx := addrSpecSpec_proven.2.2.1 cfg n [] (.inl ⟨rfl, rfl⟩) (by simp [segsText]; omega)
      have ho := obsRouteSpec_proven.2.2.2 cfg n [] (by omega) rfl
      simp only [segsText] at hx
      rw [aaAfter_main cfg n _ rfl, aaMain_fail cfg n _ hx rfl ho rfl]
    · cases u with
      | nil => simp [headIs] at hu
      | cons c t =>
        simp only [headIs, Bool.or_eq_true, beq_iff_eq] at hu
        have hpe : (c != 92 && isPhraseEnd c) = true := by
          rcases hu with ((((h | h) | h) | h) | h) | h <;> subst h <;> decide
        have h62 : (c == 62) = false := by
          rcases hu with ((((h | h) | h) | h) | h) | h <;> subst h <;> decide
        have hro : (isCfwsLeader c || c == 44 || c == 64) = false := by
          rcases hu with ((((h | h) | h) | h) | h) | h <;> subst h <;> decide
        have hx := addrSpecSpec_proven.2.2.2.1 cfg n [] (c :: t)
          (.inl ⟨rfl, by simp only [headIs]; exact (phraseEnd_facts (by simp only [Bool.and_eq_true] at hpe; exact hpe.2)).2.2.1⟩)
          (by simp [segsText]; omega) (by simpa [headIs] using hpe)
        have ho := obsRouteSpec_proven.2.2.2 cfg n (c :: t) (by omega) (by simpa [headIs] using hro)
        simp only [segsText, List.nil_append] at hx
        rw [aaAfter_main cfg n _ (by simpa [headIs] using h62), aaMain_fail cfg n _ hx rfl ho rfl]
  · intro cfg n pre u e hpre hs hew he hn
    obtain ⟨kpre, _, h⟩ := getAngleAddr_lt cfg n (u := u) hpre hn
    rw [h]
    obtain ⟨t, rfl⟩ := startsWith_eq_head hs
    have hx := addrSpecSpec_proven.2.2.2.2 cfg n [] (61 :: 63 :: t) e (.inl ⟨rfl, rfl⟩) hs hew he
      (by simp [segsText]; omega)
    simp only [segsText, List.nil_append] at hx
    rw [aaAfter_main cfg n _ rfl, aaMain_raise cfg n _ hx he]

end PyLean.TextLibs.Email

import PyLean.TextLibs.EmailMailbox

/-!
`get_obs_route` (:1702-1743) of `Lib/email/_header_value_parser.py` (CPython 3.15.2) on its whole
grammar: the leading `*(CFWS / ",")` and the elements `"," [CFWS] ["@" domain]` after the first
domain, empty ones included (`EmailAngle2.lean` covers `@d1,@d2,...:` only).
-/

namespace PyLean.TextLibs.Email

open PyLean.UnicodeObj

/-! ## The first loop, :1710-1716 -/

/-- An item of the leading `*(CFWS / ",")`. -/
inductive RL where
  | sep
  | cf (gs : List Seg)

def RL.text : RL → Str
  | .sep => [44]
  | .cf gs => segsText gs

def rlText : List RL → Str
  | [] => []
  | l :: ls => l.text ++ rlText ls

/-- Each CFWS item is a non-empty run of pieces `get_cfws` takes whole before what follows. -/
def RLOk : List RL → Str → Prop
  | [], _ => True
  | .sep :: ls, X => RLOk ls X
  | .cf gs :: ls, X => gs ≠ [] ∧ SegsOk gs ∧ Follows gs (rlText ls ++ X) ∧ RLOk ls X

/-- `ListSeparator` for a comma, the `CFWSList` (`SegToks`) for CFWS. -/
def RLIs : List RL → List Tok → Prop
  | [], ks => ks = []
  | .sep :: ls, ks => ∃ ks', ks = ListSeparator :: ks' ∧ RLIs ls ks'
  | .cf gs :: ls, ks => ∃ cs ks', ks = .node .cfws "cfws" cs [] [] :: ks' ∧ SegToks gs cs ∧ RLIs ls ks'

def rlFuel (ls : List RL) (n : Nat) : Prop :=
  ls.length < n ∧ ∀ gs, RL.cf gs ∈ ls → (segsText gs).length + ls.length < n

theorem routeLoop1_ok (X : Str) (hX : headIs (fun c => isCfwsLeader c || c == 44) X = false) :
    ∀ (ls : List RL) (n : Nat) (K : List Tok), RLOk ls X → rlFuel ls n →
      ∃ ks, obsRouteLoop1 n (rlText ls ++ X) (.node .obsRoute "obs-route" K [] []) =
        .ok (.node .obsRoute "obs-route" (K ++ ks) [] [], X) ∧ RLIs ls ks
  | [], n, K, _, hf => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hf.1; simp at this; omega⟩
    refine ⟨[], ?_, rfl⟩
    simp only [rlText, List.nil_append, List.append_nil]
    cases X with
    | nil => rfl
    | cons c t =>
      simp only [headIs, Bool.or_eq_false_iff] at hX
      simp only [obsRouteLoop1, hX.1, hX.2, Bool.false_eq_true, ↓reduceIte]
      rfl
  | .sep :: ls, n, K, hok, hf => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hf.1; simp at this; omega⟩
    obtain ⟨ks, h1, h2⟩ := routeLoop1_ok X hX ls m (K ++ [ListSeparator]) hok
      ⟨by have := hf.1; simp at this; omega, fun gs hg => by
        have := hf.2 gs (by simp [hg]); simp only [List.length_cons] at this; omega⟩
    refine ⟨ListSeparator :: ks, ?_, ks, rfl, h2⟩
    simp only [rlText, RL.text, List.cons_append, List.nil_append]
    simp only [obsRouteLoop1, show isCfwsLeader 44 = false from rfl, show (44 == 44) = true from rfl,
      Bool.false_eq_true, ↓reduceIte, Tok.push]
    rw [h1]
    simp
  | .cf gs :: ls, n, K, ⟨hne, hok, hfo, hls⟩, hf => by
    have hl := hf.2 gs (by simp)
    simp only [List.length_cons] at hl
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨cs, c1, c2, _⟩ := cfwsSpec_proven.1 m gs (rlText ls ++ X) hne hok hfo (by omega)
    obtain ⟨c0, t0, hct, hc⟩ := segs_head hne hok (rlText ls ++ X)
    obtain ⟨ks, h1, h2⟩ := routeLoop1_ok X hX ls m (K ++ [.node .cfws "cfws" cs [] []]) hls
      ⟨by have := hf.1; simp at this; omega, fun gs' hg => by
        have := hf.2 gs' (by simp [hg]); simp only [List.length_cons] at this; omega⟩
    refine ⟨.node .cfws "cfws" cs [] [] :: ks, ?_, cs, ks, rfl, c2, h2⟩
    have hcf : getCfws m (c0 :: t0) = .ok (.node .cfws "cfws" cs [] [], rlText ls ++ X) := by
      rw [← hct]; exact c1
    have hv : rlText (.cf gs :: ls) ++ X = c0 :: t0 := by
      rw [← hct]; simp [rlText, RL.text]
    rw [hv]
    simp only [obsRouteLoop1, hc, ↓reduceIte, hcf, bind, Except.bind, Tok.push]
    rw [h1]
    simp

/-! ## The second loop, :1723-1736 -/

/-- An element after the first domain: `","`, optional CFWS, and optionally `"@" domain`. -/
structure RE where
  pre : List Seg
  dom : Option Dom

/-- What follows the CFWS of an element. -/
def RE.tail : RE → Str
  | ⟨_, some d⟩ => 64 :: d.text
  | ⟨_, none⟩ => []

def RE.text (e : RE) : Str := 44 :: (segsText e.pre ++ e.tail)

def reText : List RE → Str
  | [] => []
  | e :: es => e.text ++ reText es

/-- The CFWS is what `get_cfws` takes; a domain is well formed before what follows it; an element
without a domain is not followed by `@` (the loop would read a domain there). -/
def REOk : List RE → Str → Prop
  | [], _ => True
  | e :: es, X => OptCfws e.pre (e.tail ++ (reText es ++ X)) ∧
      (match e.dom with
       | some d => d.Ok (reText es ++ X)
       | none => headIs (· == 64) (reText es ++ X) = false) ∧ REOk es X

/-- `ListSeparator`, the CFWSList if any, and `RouteComponentMarker` and the `Domain` if any. -/
def REIs : List RE → List Tok → Prop
  | [], ks => ks = []
  | e :: es, ks => ∃ kpre kd ks', ks = ListSeparator :: (kpre ++ kd ++ ks') ∧ CfwsToks e.pre kpre ∧
      (match e.dom with
       | some d => ∃ t, kd = [RouteComponentMarker, t] ∧ d.Is t
       | none => kd = []) ∧ REIs es ks'

def RE.fuel (e : RE) : Nat :=
  (segsText e.pre).length + (match e.dom with | some d => d.fuel | none => 0)

def reFuel (es : List RE) (n : Nat) : Prop := ∀ e ∈ es, e.fuel + es.length < n

theorem obsRouteLoop2_nil (cfg : Cfg) (m : Nat) (hm : 0 < m) (o : Tok) :
    obsRouteLoop2 cfg m [] o = .ok (o, []) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rfl

/-- One step of the loop, the two `if not value: break` merged (`get_cfws` is not called on an
empty value). -/
theorem obsRouteLoop2_step (cfg : Cfg) (m : Nat) (v : Str) (o : Tok) :
    obsRouteLoop2 cfg (m + 1) (44 :: v) o =
      (optCfws m (o.push ListSeparator) v >>= fun (p : Tok × Str) =>
        if p.2.isEmpty then pure p else
        match p.2 with
        | 64 :: v' => do
          let (tok, v'') ← getDomain cfg m v'
          obsRouteLoop2 cfg m v'' ((p.1.push RouteComponentMarker).push tok)
        | _ => obsRouteLoop2 cfg m p.2 p.1) := by
  cases v with
  | nil => rfl
  | cons c t => rfl

theorem reText_nil {es : List RE} {V : Str} (h : reText es ++ V = []) : es = [] ∧ V = [] := by
  cases es with
  | nil => simpa [reText] using h
  | cons e es => simp [reText, RE.text] at h

theorem routeLoop2_full (cfg : Cfg) (V : Str) (hV : headIs (· == 44) V = false) :
    ∀ (es : List RE) (n : Nat) (K : List Tok), REOk es V → reFuel es n → 0 < n →
      ∃ ks, obsRouteLoop2 cfg n (reText es ++ V) (.node .obsRoute "obs-route" K [] []) =
        .ok (.node .obsRoute "obs-route" (K ++ ks) [] [], V) ∧ REIs es ks
  | [], n, K, _, _, hn => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    refine ⟨[], ?_, rfl⟩
    simp only [reText, List.nil_append, List.append_nil]
    unfold obsRouteLoop2
    split
    · simp_all [headIs]
    · rfl
  | e :: es, n, K, ⟨hpre, hd, hes⟩, hf, hn => by
    have hl := hf e (by simp)
    simp only [List.length_cons, RE.fuel] at hl
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hf' : reFuel es m := fun q hq => by
      have := hf q (by simp [hq]); simp only [List.length_cons] at this; omega
    obtain ⟨kpre, p1, p2⟩ := optCfws_part hpre (n := m) (by omega) .obsRoute "obs-route"
      (K ++ [ListSeparator])
    have hv : reText (e :: es) ++ V = 44 :: (segsText e.pre ++ (e.tail ++ (reText es ++ V))) := by
      simp [reText, RE.text]
    rw [hv, obsRouteLoop2_step]
    simp only [Tok.push] at p1 ⊢
    rw [p1]
    simp only [bind, Except.bind]
    obtain ⟨epre, edom⟩ := e
    cases edom with
    | some d =>
      simp only [RE.fuel] at hl
      obtain ⟨t, d1, d2⟩ := dom_parse cfg m d (reText es ++ V) hd (by omega)
      obtain ⟨ks, f1, f2⟩ := routeLoop2_full cfg V hV es m (K ++ [ListSeparator] ++ kpre ++
        [RouteComponentMarker, t]) hes hf' (by omega)
      refine ⟨ListSeparator :: (kpre ++ [RouteComponentMarker, t] ++ ks), ?_,
        kpre, [RouteComponentMarker, t], ks, rfl, p2, ⟨t, rfl, d2⟩, f2⟩
      simp only [RE.tail, List.cons_append, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      try simp only [List.append_assoc] at d1
      rw [d1]
      simp only [Tok.push, List.append_assoc, List.cons_append, List.nil_append] at f1 ⊢
      rw [f1]
      try simp
    | none =>
      simp only [RE.tail, List.nil_append]
      cases hr : reText es ++ V with
      | nil =>
        obtain ⟨rfl, rfl⟩ := reText_nil hr
        refine ⟨ListSeparator :: (kpre ++ [] ++ []), ?_, kpre, [], [], rfl, p2, rfl, rfl⟩
        simp
        rfl
      | cons c t =>
        have hc : c ≠ 64 := by
          intro h; subst h; simp only at hd; rw [hr] at hd; simp [headIs] at hd
        obtain ⟨ks, f1, f2⟩ := routeLoop2_full cfg V hV es m (K ++ [ListSeparator] ++ kpre) hes hf'
          (by omega)
        refine ⟨ListSeparator :: (kpre ++ [] ++ ks), ?_, kpre, [], ks, rfl, p2, rfl, f2⟩
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
        rw [hr] at f1
        split
        · rename_i heq; simp at heq; exact absurd heq.1 hc
        · rw [f1]; simp

/-! ## The statement -/

/-- `obs-route = obs-domain-list ":"`, `obs-domain-list = *(CFWS / ",") "@" domain *("," [CFWS]
["@" domain])` (docstring :1703-1704). For every `_ew.decode` (`cfg`), on a value made of leading
items `ls` (commas and CFWS, `RL`), `@`, a domain `d` (`Dom`), elements `es` (`RE`: a comma,
optional CFWS, optional `@` domain; empty elements and elements of CFWS alone included), then `V`:
* `V = ':' + Y` gives `Y` and the `ObsRoute` of `ListSeparator`/`CFWSList` for each leading item,
  `RouteComponentMarker`, the `Domain` of `d`, for each element `ListSeparator`, its `CFWSList` and
  (with a domain) `RouteComponentMarker` and the `Domain`, then
  `ValueTerminal(':', 'end-of-obs-route-marker')` (:1716-1743);
* `V` empty raises "end of header while parsing obs-route" (:1737-1738);
* `V` starting with another character than `,` or `:` raises
  "expected ':' marking end of obs-route but found '<V>'" (:1739-1741);
* leading items followed by a value `U` that starts with neither `@`, `,` nor CFWS (or is empty)
  raise "expected obs-route domain but found '<U>'" (:1717-1719).
Fuel above the number of items and elements and the length of their CFWS suffices. -/
def ObsRouteFullSpec : Prop :=
  (∀ (cfg : Cfg) (n : Nat) (ls : List RL) (d : Dom) (es : List RE) (Y : Str),
    RLOk ls (64 :: (d.text ++ reText es ++ 58 :: Y)) → d.Ok (reText es ++ 58 :: Y) → REOk es (58 :: Y) →
    rlFuel ls n → d.fuel < n → reFuel es n →
    ∃ lks t ks, getObsRoute cfg n (rlText ls ++ 64 :: (d.text ++ reText es ++ 58 :: Y)) =
        .ok (.node .obsRoute "obs-route"
          (lks ++ RouteComponentMarker :: t :: ks ++ [VT [58] "end-of-obs-route-marker"]) [] [], Y) ∧
      RLIs ls lks ∧ d.Is t ∧ REIs es ks) ∧
  (∀ (cfg : Cfg) (n : Nat) (ls : List RL) (d : Dom) (es : List RE),
    RLOk ls (64 :: (d.text ++ reText es)) → d.Ok (reText es) → REOk es [] →
    rlFuel ls n → d.fuel < n → reFuel es n →
    getObsRoute cfg n (rlText ls ++ 64 :: (d.text ++ reText es)) =
      .error (.hpe (S "end of header while parsing obs-route"))) ∧
  (∀ (cfg : Cfg) (n : Nat) (ls : List RL) (d : Dom) (es : List RE) (V : Str),
    RLOk ls (64 :: (d.text ++ reText es ++ V)) → d.Ok (reText es ++ V) → REOk es V →
    rlFuel ls n → d.fuel < n → reFuel es n → headIs (fun c => c != 44 && c != 58) V = true →
    getObsRoute cfg n (rlText ls ++ 64 :: (d.text ++ reText es ++ V)) =
      .error (.hpe (S "expected ':' marking end of obs-route but found '" ++ V ++ S "'"))) ∧
  (∀ (cfg : Cfg) (n : Nat) (ls : List RL) (U : Str), RLOk ls U → rlFuel ls n →
    headIs (fun c => isCfwsLeader c || c == 44 || c == 64) U = false →
    getObsRoute cfg n (rlText ls ++ U) =
      .error (.hpe (S "expected obs-route domain but found '" ++ U ++ S "'")))

theorem obsRoute_full_run (cfg : Cfg) (n : Nat) (ls : List RL) (d : Dom) (es : List RE) (V : Str)
    (hV : headIs (· == 44) V = false) (hls : RLOk ls (64 :: (d.text ++ reText es ++ V)))
    (hd : d.Ok (reText es ++ V)) (hes : REOk es V) (hf1 : rlFuel ls n) (hf2 : d.fuel < n)
    (hf3 : reFuel es n) :
    ∃ lks t ks, getObsRoute cfg n (rlText ls ++ 64 :: (d.text ++ reText es ++ V)) =
      (match V with
        | [] => throw (.hpe (S "end of header while parsing obs-route"))
        | 58 :: v' => pure (Tok.node .obsRoute "obs-route"
            (lks ++ RouteComponentMarker :: t :: (ks ++ [VT [58] "end-of-obs-route-marker"])) [] [], v')
        | _ => throw (.hpe (S "expected ':' marking end of obs-route but found '" ++ V ++ S "'"))) ∧
      RLIs ls lks ∧ d.Is t ∧ REIs es ks := by
  obtain ⟨lks, l1, l2⟩ := routeLoop1_ok (64 :: (d.text ++ reText es ++ V)) (by simp only [headIs]; decide)
    ls n [] hls hf1
  obtain ⟨t, e1, e2⟩ := dom_parse cfg n d (reText es ++ V) hd hf2
  obtain ⟨ks, f1, f2⟩ := routeLoop2_full cfg V hV es n (lks ++ [RouteComponentMarker, t]) hes hf3
    (by omega)
  refine ⟨lks, t, ks, ?_, l2, e2, f2⟩
  unfold getObsRoute
  simp only [mkL, LC.defTy] at l1 ⊢
  rw [l1]
  simp only [List.nil_append, bind, Except.bind]
  simp only [List.append_assoc] at e1 ⊢
  rw [e1]
  simp only [Tok.push, List.append_assoc, List.cons_append, List.nil_append] at f1 ⊢
  rw [f1]
  cases V with
  | nil => rfl
  | cons c v =>
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    split <;> simp_all

theorem obsRouteFullSpec_proven : ObsRouteFullSpec := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro cfg n ls d es Y hls hd hes hf1 hf2 hf3
    obtain ⟨lks, t, ks, h, h1, h2, h3⟩ := obsRoute_full_run cfg n ls d es (58 :: Y) rfl hls hd hes hf1 hf2 hf3
    refine ⟨lks, t, ks, ?_, h1, h2, h3⟩
    rw [h]; simp; rfl
  · intro cfg n ls d es hls hd hes hf1 hf2 hf3
    obtain ⟨lks, t, ks, h, -, -, -⟩ := obsRoute_full_run cfg n ls d es [] rfl
      (by simpa using hls) (by simpa using hd) hes hf1 hf2 hf3
    simp only [List.append_nil] at h
    rw [h]; rfl
  · intro cfg n ls d es V hls hd hes hf1 hf2 hf3 hV
    cases V with
    | nil => simp [headIs] at hV
    | cons c t' =>
      simp only [headIs, Bool.and_eq_true, bne_iff_ne, ne_eq] at hV
      have h44 : headIs (· == 44) (c :: t') = false := by simpa [headIs] using hV.1
      obtain ⟨lks, t, ks, h, -, -, -⟩ := obsRoute_full_run cfg n ls d es (c :: t') h44 hls hd hes hf1 hf2 hf3
      rw [h]
      split <;> first | rfl | simp_all
  · intro cfg n ls U hls hf hU
    have hU' : headIs (fun c => isCfwsLeader c || c == 44) U = false := by
      cases U with
      | nil => rfl
      | cons c t => simp only [headIs, Bool.or_eq_false_iff] at hU ⊢; exact hU.1
    obtain ⟨lks, l1, -⟩ := routeLoop1_ok U hU' ls n [] hls hf
    unfold getObsRoute
    simp only [mkL, LC.defTy] at l1 ⊢
    rw [l1]
    simp only [List.nil_append, bind, Except.bind]
    cases U with
    | nil => rfl
    | cons c t =>
      simp only [headIs, Bool.or_eq_false_iff] at hU
      split
      · rename_i heq; simp at heq; obtain ⟨rfl, -⟩ := heq; simp at hU
      · rfl

/-! ## Exceptions out of `get_domain`, and `get_angle_addr`/`get_mailbox` around the route -/

/-- `get_domain` on an encoded word whose decoder raises another exception than
`HeaderParseError`: `get_dot_atom` raises it and the `except HeaderParseError` of :1667-1670 lets
it through. -/
theorem dom_ewErr (cfg : Cfg) (n : Nat) {q : List Seg} {u : Str} {e : EExc} (hq : OptCfws q u)
    (hs : startsWith u (S "=?") = true) (hew : getEncodedWord cfg u "vtext" = .error e)
    (he : e.isHpe = false) (hn : (segsText q).length < n) :
    getDomain cfg n (segsText q ++ u) = .error e := by
  obtain ⟨kpre, -, h⟩ := getDomain_pre cfg n hq hn
  rw [h]
  obtain ⟨u', rfl⟩ := startsWith_eq_head hs
  have hd := dotAtomSpec_proven.2.2.2.1 cfg n [] (61 :: 63 :: u') e (.inl ⟨rfl, rfl⟩) hs hew he
    (by simp [segsText]; omega)
  simp only [segsText, List.nil_append] at hd
  unfold domBody
  simp only [show (61 == 91) = false from rfl, Bool.false_eq_true, ↓reduceIte, hd, he, bind,
    Except.bind]
  rfl

/-- The value after the leading items starts, after optional CFWS, with `,` or with what follows
the items. -/
theorem rl_head (n : Nat) : ∀ (ls : List RL) (X : Str), RLOk ls X → rlFuel ls n → X ≠ [] →
    headIs isCfwsLeader X = false →
    ∃ pre u, rlText ls ++ X = segsText pre ++ u ∧ OptCfws pre u ∧
      (u = X ∨ headIs (· == 44) u = true) ∧ (segsText pre).length < n
  | [], X, _, hf, _, hl => ⟨[], X, rfl, .inl ⟨rfl, hl⟩, .inl rfl, by
      have := hf.1; simpa [segsText] using this⟩
  | .sep :: ls, X, _, hf, _, _ => ⟨[], rlText (.sep :: ls) ++ X, rfl,
      .inl ⟨rfl, by simp [rlText, RL.text, headIs, isCfwsLeader, isWsp]⟩,
      .inr (by simp [rlText, RL.text, headIs]), by have := hf.1; simp [segsText]; omega⟩
  | .cf gs :: ls, X, ⟨hne, hok, hfo, hls⟩, hf, hX, _ => by
    refine ⟨gs, rlText ls ++ X, by simp [rlText, RL.text], .inr ⟨hne, hok, hfo⟩, ?_,
      by have := hf.2 gs (by simp); simp only [List.length_cons] at this; omega⟩
    cases ls with
    | nil => left; simp [rlText]
    | cons l ls' =>
      cases l with
      | sep => right; simp [rlText, RL.text, headIs]
      | cf gs' =>
        exfalso
        obtain ⟨hne', hok', -, -⟩ := hls
        obtain ⟨c, t, hct, hc⟩ := segs_head hne' hok' (rlText ls' ++ X)
        have ht : rlText (.cf gs' :: ls') ++ X = c :: t := by rw [← hct]; simp [rlText, RL.text]
        rw [ht] at hfo
        rcases hfo with h | ⟨h1, -⟩
        · cases h
        · simp [headIs, hc] at h1

theorem route_ewErr (cfg : Cfg) (n : Nat) {ls : List RL} {q : List Seg} {u : Str} {e : EExc}
    (hls : RLOk ls (64 :: (segsText q ++ u))) (hf : rlFuel ls n) (hq : OptCfws q u)
    (hs : startsWith u (S "=?") = true) (hew : getEncodedWord cfg u "vtext" = .error e)
    (he : e.isHpe = false) (hn : (segsText q).length < n) :
    getObsRoute cfg n (rlText ls ++ 64 :: (segsText q ++ u)) = .error e := by
  obtain ⟨lks, l1, -⟩ := routeLoop1_ok (64 :: (segsText q ++ u)) (by simp only [headIs]; decide)
    ls n [] hls hf
  unfold getObsRoute
  simp only [mkL, LC.defTy] at l1 ⊢
  rw [l1]
  simp only [bind, Except.bind]
  rw [dom_ewErr cfg n hq hs hew he hn]

/-- `get_addr_spec` refuses a route: after the optional CFWS it starts with `,` or `@`. -/
theorem addrSpec_route (cfg : Cfg) (n : Nat) {ls : List RL} {X : Str}
    (hls : RLOk ls (64 :: X)) (hf : rlFuel ls n) :
    (∃ e, getAddrSpec cfg n (rlText ls ++ 64 :: X) = .error e ∧ e.isHpe = true) ∧
      headIs (· == 62) (rlText ls ++ 64 :: X) = false := by
  obtain ⟨pre, u, h1, h2, h3, h4⟩ := rl_head n ls (64 :: X) hls hf (by simp) (by simp only [headIs]; decide)
  have hu : headIs (fun c => c != 92 && isPhraseEnd c) u = true ∧ headIs (· == 62) u = false ∧ u ≠ [] := by
    rcases h3 with rfl | h3
    · simp only [headIs]; exact ⟨by decide, by decide, by simp⟩
    · cases u with
      | nil => simp [headIs] at h3
      | cons c t => simp only [headIs] at h3 ⊢; simp at h3; subst h3; exact ⟨by decide, by decide, by simp⟩
  rw [h1]
  refine ⟨⟨_, addrSpecSpec_proven.2.2.2.1 cfg n pre u h2 h4 hu.1, rfl⟩, ?_⟩
  have := headIs_pre h2 (p := (· == 62)) (leader_ne 62 rfl) hu.2.1 hu.2.2 []
  simpa using this

theorem aaMain_route_err (cfg : Cfg) (n : Nat) (a : Tok) {u v : Str} {e e' : EExc} {route : Tok}
    (h1 : getAddrSpec cfg n u = .error e) (he : e.isHpe = true)
    (h2 : getObsRoute cfg n u = .ok (route, v)) (h3 : getAddrSpec cfg n v = .error e') :
    aaMain cfg n a u = .error e' := by
  unfold aaMain
  rw [h1]
  simp only [he, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [h2]
  simp only [bind, Except.bind]
  rw [h3]

theorem aaMain_route_raise (cfg : Cfg) (n : Nat) (a : Tok) {u : Str} {e e2 : EExc}
    (h1 : getAddrSpec cfg n u = .error e) (he : e.isHpe = true)
    (h2 : getObsRoute cfg n u = .error e2) (he2 : e2.isHpe = false) :
    aaMain cfg n a u = .error e2 := by
  unfold aaMain
  rw [h1]
  simp only [he, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [h2]
  simp only [he2, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- The route text and what follows the `:`. -/
def routeText (ls : List RL) (d : Dom) (es : List RE) (Y : Str) : Str :=
  rlText ls ++ 64 :: (d.text ++ reText es ++ 58 :: Y)

/-- `get_angle_addr` around `get_obs_route` (:1766-1776), for every `_ew.decode` (`cfg`), CFWS `pre`
before the `<`, and an obs-route of `ObsRouteFullSpec` (leading commas and CFWS, the first domain,
elements with or without CFWS and domain) followed by `Y`:
* `Y` an addr-spec `a` (`Addr`), `>` and CFWS `post`: it gives `r` and the `AngleAddr` of `pre`'s
  CFWSList, `<`, the `ObsRoute`, the `AddrSpec`, `>` and `post`'s CFWSList, with the defect
  "obsolete route specification in angle-addr" (:1768-1775);
* whatever exception `get_addr_spec(Y)` raises after the route (:1775, outside the `try`), it
  raises that one; in particular `Y` of CFWS and a `PHRASE_ENDS` character other than `\`
  (e.g. `<@a:>`) raises "Expected 'atom' or 'quoted-string' but found '<rest>'";
* a route whose first domain is an encoded word on which `_ew.decode` raises another exception than
  `HeaderParseError`: `get_addr_spec` refuses the route, `get_obs_route` raises that exception and
  it propagates (:1770, only `HeaderParseError` is caught at :1773). -/
def AngleRouteSpec : Prop :=
  (∀ (cfg : Cfg) (n : Nat) (pre : List Seg) (ls : List RL) (d : Dom) (es : List RE) (a : Addr)
      (post : List Seg) (r : Str),
    PreLt pre → RLOk ls (64 :: (d.text ++ reText es ++ 58 :: (a.text ++ 62 :: (segsText post ++ r)))) →
    d.Ok (reText es ++ 58 :: (a.text ++ 62 :: (segsText post ++ r))) →
    REOk es (58 :: (a.text ++ 62 :: (segsText post ++ r))) → rlFuel ls n → d.fuel < n → reFuel es n →
    a.Ok cfg (62 :: (segsText post ++ r)) → OptCfws post r → a.fuel < n →
    (segsText pre ++ segsText post).length < n →
    ∃ kpre lks t ks tok kpost, getAngleAddr cfg n
        (segsText pre ++ 60 :: routeText ls d es (a.text ++ 62 :: (segsText post ++ r))) =
        .ok (.node .angleAddr "angle-addr"
          (kpre ++ aaStart :: .node .obsRoute "obs-route"
            (lks ++ RouteComponentMarker :: t :: ks ++ [VT [58] "end-of-obs-route-marker"]) [] [] ::
            tok :: aaEnd :: kpost)
          [obsoleteHeader (S "obsolete route specification in angle-addr")] [], r) ∧
      CfwsToks pre kpre ∧ RLIs ls lks ∧ d.Is t ∧ REIs es ks ∧ a.Is cfg (62 :: (segsText post ++ r)) tok ∧
      CfwsToks post kpost) ∧
  (∀ (cfg : Cfg) (n : Nat) (pre : List Seg) (ls : List RL) (d : Dom) (es : List RE) (Y : Str) (e : EExc),
    PreLt pre → RLOk ls (64 :: (d.text ++ reText es ++ 58 :: Y)) → d.Ok (reText es ++ 58 :: Y) →
    REOk es (58 :: Y) → rlFuel ls n → d.fuel < n → reFuel es n → (segsText pre).length < n →
    getAddrSpec cfg n Y = .error e →
    getAngleAddr cfg n (segsText pre ++ 60 :: routeText ls d es Y) = .error e) ∧
  (∀ (cfg : Cfg) (n : Nat) (pre : List Seg) (ls : List RL) (d : Dom) (es : List RE) (q : List Seg) (u : Str),
    PreLt pre → RLOk ls (64 :: (d.text ++ reText es ++ 58 :: (segsText q ++ u))) →
    d.Ok (reText es ++ 58 :: (segsText q ++ u)) → REOk es (58 :: (segsText q ++ u)) → rlFuel ls n →
    d.fuel < n → reFuel es n → (segsText pre).length < n → OptCfws q u → (segsText q).length < n →
    headIs (fun c => c != 92 && isPhraseEnd c) u = true →
    getAngleAddr cfg n (segsText pre ++ 60 :: routeText ls d es (segsText q ++ u)) =
      .error (.hpe (S "Expected 'atom' or 'quoted-string' but found '" ++ u ++ S "'"))) ∧
  (∀ (cfg : Cfg) (n : Nat) (pre : List Seg) (ls : List RL) (q : List Seg) (u : Str) (e : EExc),
    PreLt pre → RLOk ls (64 :: (segsText q ++ u)) → rlFuel ls n → OptCfws q u →
    startsWith u (S "=?") = true → getEncodedWord cfg u "vtext" = .error e → e.isHpe = false →
    (segsText pre).length < n → (segsText q).length < n →
    getAngleAddr cfg n (segsText pre ++ 60 :: (rlText ls ++ 64 :: (segsText q ++ u))) = .error e)

theorem angle_route_main (cfg : Cfg) (n : Nat) (pre : List Seg) (ls : List RL) (X : Str)
    (hpre : PreLt pre) (hls : RLOk ls (64 :: X)) (hf : rlFuel ls n) (hn : (segsText pre).length < n) :
    ∃ kpre e, CfwsToks pre kpre ∧ e.isHpe = true ∧ getAddrSpec cfg n (rlText ls ++ 64 :: X) = .error e ∧
      getAngleAddr cfg n (segsText pre ++ 60 :: (rlText ls ++ 64 :: X)) =
        aaMain cfg n (.node .angleAddr "angle-addr" (kpre ++ [aaStart]) [] []) (rlText ls ++ 64 :: X) := by
  obtain ⟨⟨e, he1, he2⟩, h62⟩ := addrSpec_route cfg n (X := X) hls hf
  obtain ⟨kpre, hk, h⟩ := getAngleAddr_lt cfg n (u := rlText ls ++ 64 :: X) hpre hn
  exact ⟨kpre, e, hk, he2, he1, by rw [h, aaAfter_main cfg n _ h62]⟩

theorem angleRouteSpec_proven : AngleRouteSpec := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro cfg n pre ls d es a post r hpre hls hd hes hf1 hf2 hf3 ha hpost hfa hn
    obtain ⟨kpre, e, hk, he, ha1, h⟩ := angle_route_main cfg n pre ls _ hpre hls hf1 (by simp at hn; omega)
    obtain ⟨lks, t, ks, r1, r2, r3, r4⟩ := obsRouteFullSpec_proven.1 cfg n ls d es _ hls hd hes hf1 hf2 hf3
    obtain ⟨tok, a1, a2⟩ := addrSpecSpec_proven.1 cfg n a (62 :: (segsText post ++ r)) ha hfa
    obtain ⟨kpost, t1, t2⟩ := aaTail_gt n (kpre ++ [aaStart, .node .obsRoute "obs-route"
      (lks ++ RouteComponentMarker :: t :: ks ++ [VT [58] "end-of-obs-route-marker"]) [] [], tok])
      [obsoleteHeader (S "obsolete route specification in angle-addr")] hpost (by simp at hn; omega)
    refine ⟨kpre, lks, t, ks, tok, kpost, ?_, hk, r2, r3, r4, a2, t2⟩
    simp only [routeText]
    rw [h, aaMain_route cfg n _ ha1 he r1 a1]
    simp only [Tok.addDefect, Tok.push, List.nil_append, List.append_assoc, List.cons_append] at t1 ⊢
    rw [t1]
    try simp
  · intro cfg n pre ls d es Y e hpre hls hd hes hf1 hf2 hf3 hn hY
    obtain ⟨kpre, e0, -, he, ha1, h⟩ := angle_route_main cfg n pre ls _ hpre hls hf1 hn
    obtain ⟨lks, t, ks, r1, -, -, -⟩ := obsRouteFullSpec_proven.1 cfg n ls d es Y hls hd hes hf1 hf2 hf3
    simp only [routeText]
    rw [h, aaMain_route_err cfg n _ ha1 he r1 hY]
  · intro cfg n pre ls d es q u hpre hls hd hes hf1 hf2 hf3 hn hq hqn hu
    obtain ⟨kpre, e0, -, he, ha1, h⟩ := angle_route_main cfg n pre ls _ hpre hls hf1 hn
    obtain ⟨lks, t, ks, r1, -, -, -⟩ := obsRouteFullSpec_proven.1 cfg n ls d es _ hls hd hes hf1 hf2 hf3
    simp only [routeText]
    rw [h, aaMain_route_err cfg n _ ha1 he r1 (addrSpecSpec_proven.2.2.2.1 cfg n q u hq hqn hu)]
  · intro cfg n pre ls q u e hpre hls hf hq hs hew he hn hqn
    obtain ⟨kpre, e0, -, he0, ha1, h⟩ := angle_route_main cfg n pre ls _ hpre hls hf hn
    rw [h, aaMain_route_raise cfg n _ ha1 he0 (route_ewErr cfg n hls hf hq hs hew he hqn) he]

/-- `get_mailbox` (:1849-1856) when `get_name_addr` refuses and `get_addr_spec` raises another
exception than `HeaderParseError`: it propagates (only `HeaderParseError` is caught at :1854).
For every `_ew.decode` (`cfg`), a local part `p` (`LP`, its later runs not starting with `=?`),
`@`, optional CFWS `q` and an encoded word on which `_ew.decode` raises such an exception `e`:
`get_name_addr` reads the local part as a display name and refuses the `@`, `get_addr_spec` reads
the local part and `get_domain` raises `e`, and `get_mailbox` raises `e`. -/
def MailboxRaiseSpec : Prop :=
  ∀ (cfg : Cfg) (n : Nat) (p : LP) (q : List Seg) (u : Str) (e : EExc),
    p.Ok cfg (64 :: (segsText q ++ u)) → LpPlain p → OptCfws q u → startsWith u (S "=?") = true →
    getEncodedWord cfg u "vtext" = .error e → e.isHpe = false → p.fuel < n →
    (p.text ++ 64 :: (segsText q ++ u)).length < n →
    getMailbox cfg n (p.text ++ 64 :: (segsText q ++ u)) = .error e

theorem mailboxRaiseSpec_proven : MailboxRaiseSpec := by
  intro cfg n p q u e hp hpl hq hs hew he hf hn
  obtain ⟨x, hx, hhx⟩ := na_lp cfg n p (segsText q ++ u) hp hpl hn
  obtain ⟨lt, l1, -⟩ := lp_parse cfg n p (64 :: (segsText q ++ u)) hp (lpEnd_at _) hf
  have hqn : (segsText q).length < n := by simp at hn; omega
  have ha : getAddrSpec cfg n (p.text ++ 64 :: (segsText q ++ u)) = .error e := by
    unfold getAddrSpec
    rw [l1]
    simp only [bind, Except.bind]
    rw [dom_ewErr cfg n hq hs hew he hqn]
  unfold getMailbox
  rw [hx]
  simp only [hhx, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ha, he]
  rfl

end PyLean.TextLibs.Email

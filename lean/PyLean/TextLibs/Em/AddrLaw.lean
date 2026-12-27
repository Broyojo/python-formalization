import PyLean.TextLibs.Em.AddrRun

/-!
`AddressList(t)` for every text `t`: no exception, no loop without end, and a list of pairs of texts. `Calls b k`: every method `b` does what is
said of it here where `20 * rem + rank ≤ k`: a method calls only ones of a lower rank, or calls where less of the field is left.
-/

namespace PyLean.TextLibs.Em

open PyLean PyLean.JsonMod PyLean.JsonMod.Any PyLean.TextLibs.Gp PyLean.TextLibs.Ck
open PyLean.JsonMod.DecObj (JM Exn Out Then raise lift bind_run pure_run raise_run ite_run)

def lwsT : PStr := cs " \t"
def atomT : PStr := cs "()<>@,:;.\"[] \t\r\n"
def phraseT : PStr := cs "()<>@,:;\"[] \t\r\n"
/-- The characters at which no word of a phrase begins, white space and `(` apart. -/
def stopT : PStr := cs ")<>@,:;[]"

def IsStr (v : V) : Prop := ∃ t, v = .str t
def strs (l : List PStr) : List V := l.map .str
def IsPair (v : V) : Prop := ∃ a b, v = .tup (.chain [.str a, .str b])

structure Calls (F : Nat) (b : String → List V → JM Ps V V) (k : Nat) : Prop where
  delim : ∀ s c e (a : Bool), Ok F s → More s → 20 * rem s + 1 ≤ k →
    Runs (b "getdelimited" [.str [c], .str e, .bool a]) s fun v s' => IsStr v ∧ Fwd F s s' ∧ (ch s = c → rem s' < rem s)
  quote_ : ∀ s, Ok F s → More s → 20 * rem s + 2 ≤ k → Runs (b "getquote" []) s fun v s' => IsStr v ∧ Fwd F s s' ∧ (ch s = 34 → rem s' < rem s)
  comment : ∀ s, Ok F s → More s → 20 * rem s + 2 ≤ k → Runs (b "getcomment" []) s fun v s' => IsStr v ∧ Fwd F s s' ∧ (ch s = 40 → rem s' < rem s)
  literal : ∀ s, Ok F s → More s → 20 * rem s + 2 ≤ k → Runs (b "getdomainliteral" []) s fun v s' => IsStr v ∧ Fwd F s s' ∧ (ch s = 91 → rem s' < rem s)
  atom0 : ∀ s, Ok F s → 20 * rem s + 1 ≤ k → Runs (b "getatom" []) s fun v s' => IsStr v ∧ Fwd F s s' ∧ (More s → ch s ∉ atomT → rem s' < rem s)
  atom1 : ∀ s e, Ok F s → 20 * rem s + 1 ≤ k → Runs (b "getatom" [.str e]) s fun v s' => IsStr v ∧ Fwd F s s' ∧ (More s → ch s ∉ e → rem s' < rem s)
  next : ∀ s, Ok F s → 20 * rem s + 3 ≤ k → Runs (b "gotonext" []) s fun v s' => IsStr v ∧ Fwd F s s' ∧ (More s' → ch s' ∉ cs " \t\n\r(") ∧ (ch s ∉ cs " \t\n\r(" → s'.pos = s.pos)
  phrase : ∀ s, Ok F s → 20 * rem s + 3 ≤ k → Runs (b "getphraselist" []) s fun v s' =>
    ∃ l, v = .list (.chain (strs l)) ∧ Fwd F s s' ∧ (l ≠ [] → rem s' < rem s) ∧ (s'.pos = s.pos ∨ ch s ∉ stopT) ∧ (More s' → ch s' ∈ phraseT)
  domain : ∀ s, Ok F s → 20 * rem s + 3 ≤ k → Runs (b "getdomain" []) s fun v s' => IsStr v ∧ Fwd F s s'
  spec : ∀ s, Ok F s → 20 * rem s + 4 ≤ k → Runs (b "getaddrspec" []) s fun v s' =>
    IsStr v ∧ Fwd F s s' ∧ (More s → ch s ∉ atomT ∨ ch s ∈ cs ".\"@" → rem s' < rem s)
  route : ∀ s, Ok F s → More s → ch s = 60 → 20 * rem s + 5 ≤ k → Runs (b "getrouteaddr" []) s fun v s' => IsStr v ∧ Fwd F s s' ∧ rem s' < rem s
  address : ∀ s, Ok F s → 20 * rem s + 6 ≤ k → Runs (b "getaddress" []) s fun v s' =>
    ∃ l, v = .list (.chain l) ∧ (∀ x ∈ l, IsPair x) ∧ Fwd F s s' ∧ (More s → rem s' < rem s) ∧ l.length + rem s' ≤ rem s

section
variable {F : Nat} {b : String → List V → JM Ps V V} {k : Nat} (H : Calls F b k)
include H

theorem r_comment {s : Ps} (h : Ok F s) (m : More s) (hc : ch s = 40) (hk : 20 * rem s + 2 ≤ k) :
    Runs (comment (adAt b) me) s fun _ s' => Fwd F s s' ∧ rem s' < rem s := by
  unfold comment
  refine Runs.step (m := (adAt b).getattr me "commentlist") (a := .it s.cl) (s' := s) rfl ?_
  refine Runs.step (a := .bound (.it s.cl) "append") (s' := s) rfl ?_
  refine Runs.bind (H.comment s h m hk) fun c s1 ⟨_, f, p⟩ => ?_
  exact Runs.step (a := .none) (s' := { s1 with heap := s1.heap.set s.cl (s1.heap.getD s.cl [] ++ [c]) }) rfl
    (Runs.pure ⟨⟨f.field, f.pos, f.ok.small, f.ok.fuel, f.ok.low⟩, p hc⟩)

omit H in
theorem r_join {s : Ps} {l : List V} (h : ∃ L, l = strs L) : Runs (joinE (adAt b) l) s fun v s' => IsStr v ∧ s' = s := by
  obtain ⟨L, rfl⟩ := h
  exact ⟨_, _, p_join b s [] L, ⟨_, rfl⟩, rfl⟩
omit H in
theorem strs_snoc {l : List V} (h : ∃ L, l = strs L) {v : V} (hv : IsStr v) : ∃ L, l ++ [v] = strs L := by
  obtain ⟨L, rfl⟩ := h; obtain ⟨t, rfl⟩ := hv; exact ⟨L ++ [t], by simp [strs]⟩

/-! ### The methods, each from the ones it calls -/

theorem l_gotonext {s : Ps} (h : Ok F s) (hk : 20 * rem s + 3 ≤ k + 1) :
    Runs (gotonextP F (adAt b) me) s fun v s' => IsStr v ∧ Fwd F s s' ∧ (More s' → ch s' ∉ cs " \t\n\r(") ∧ (ch s ∉ cs " \t\n\r(" → s'.pos = s.pos) := by
  unfold gotonextP
  refine Runs.bind (Q := fun l s' => (∃ L, l = strs L) ∧ Fwd F s s' ∧ (More s' → ch s' ∉ cs " \t\n\r(") ∧ (ch s ∉ cs " \t\n\r(" → s'.pos = s.pos))
    (Runs.loop (fun l s' => (∃ L, l = strs L) ∧ Fwd F s s' ∧ (ch s ∉ cs " \t\n\r(" → s'.pos = s.pos)) (fun _ s => rem s) ?_ F [] s ⟨⟨[], rfl⟩, .refl h, fun _ => rfl⟩ ?_) fun l s1 ⟨hl, f, e⟩ =>
      (r_join hl).mono fun v s2 ⟨hv, e2⟩ => e2 ▸ ⟨hv, f, e⟩
  · intro l s1 ⟨hl, f, st⟩
    have stay {s2 : Ps} (c : ch s1 ∈ cs " \t\n\r(") : ch s ∉ cs " \t\n\r(" → s2.pos = s.pos := fun n => by
      have : ch s1 = ch s := by unfold ch; rw [f.field, st n]
      exact absurd (this ▸ c) n
    unfold goPass
    refine Runs.test (p_lt b s1) (fun m => ?_) fun m => Runs.pure ⟨hl, f, (fun m' => absurd m' m), st⟩
    have hr := f.left
    refine Runs.step (p_cur b s1 f.ok m) ?_
    refine Runs.step (m := (adAt b).getattr me "LWS") (a := .str (cs " \t")) (s' := s1) rfl ?_
    refine Runs.step (a := .str (cs " \t\n\r")) (s' := s1) rfl ?_
    refine Runs.test (P := ch s1 ∈ cs " \t\n\r") ((p_inB b s1 _ _).trans (by simp)) (fun w => ?_) fun w => ?_
    · have ww : ch s1 ∈ cs " \t\n\r(" := by
        have : ∀ x ∈ cs " \t\n\r", x ∈ cs " \t\n\r(" := by decide
        exact this _ w
      refine Runs.test (p_in b s1 f.ok m _) (fun _ => ?_) fun _ => ?_
      · exact (r_adv b f.ok).bind fun _ s2 ⟨g, p⟩ => Runs.pure ⟨⟨hl, f.trans g, stay ww⟩, p m⟩
      · refine Runs.step (p_cur b s1 f.ok m) ?_
        exact (r_adv b f.ok).bind fun _ s2 ⟨g, p⟩ => Runs.pure ⟨⟨strs_snoc hl ⟨_, rfl⟩, f.trans g, stay ww⟩, p m⟩
    · refine Runs.test (p_is b s1 f.ok m "(" 40 rfl) (fun c => ?_) fun c => ?_
      · exact (r_comment H f.ok m c (by omega)).bind fun _ s2 ⟨g, p⟩ => Runs.pure ⟨⟨hl, f.trans g, stay (c ▸ by decide)⟩, p⟩
      · refine Runs.pure ⟨hl, f, fun _ => ?_, st⟩
        have e : cs " \t\n\r(" = cs " \t\n\r" ++ [40] := by decide
        rw [e, List.mem_append, List.mem_singleton]; exact fun x => x.elim w c
  · have := h.fuel; have := h.low; show rem s < F; unfold rem; omega

omit H in
theorem l_atom {s : Ps} (h : Ok F s) (e : PStr) : Runs (whileX (atomPass (adAt b) me (.str e)) F [V.str []] >>= fun l => joinE (adAt b) l) s
    fun v s' => IsStr v ∧ Fwd F s s' ∧ (More s → ch s ∉ e → rem s' < rem s) := by
  refine Runs.bind (Q := fun l s' => (∃ L, l = strs L) ∧ Fwd F s s' ∧ (More s → ch s ∉ e → rem s' < rem s))
    (Runs.loop (fun l s' => (∃ L, l = strs L) ∧ Fwd F s s') (fun _ s => rem s) ?_ F _ s ⟨⟨[[]], rfl⟩, .refl h⟩ ?_) fun l s1 ⟨hl, f, e⟩ =>
      (r_join hl).mono fun v s2 ⟨hv, e2⟩ => e2 ▸ ⟨hv, f, e⟩
  · intro l s1 ⟨hl, f⟩
    unfold atomPass
    refine Runs.test (p_lt b s1) (fun m => ?_) fun m => Runs.pure ⟨hl, f, fun m' _ => by
      have := more_rem.1 m'; have : ¬ 0 < rem s1 := fun x => m (more_rem.2 x); omega⟩
    refine Runs.test (p_in b s1 f.ok m _) (fun c => Runs.pure ⟨hl, f, fun m' n => ?_⟩) fun c => ?_
    · rcases f.same m' with q | q
      · exact absurd (q.2.2.1 ▸ c) n
      · exact q
    · refine Runs.step (p_cur b s1 f.ok m) ?_
      exact (r_adv b f.ok).bind fun _ s2 ⟨g, p⟩ => Runs.pure ⟨⟨strs_snoc hl ⟨_, rfl⟩, f.trans g⟩, p m⟩
  · have := h.fuel; have := h.low; show rem s < F; unfold rem; omega

theorem l_delim {s : Ps} (c : Nat) (e : PStr) (a : Bool) (h : Ok F s) (m : More s) (hk : 20 * rem s + 1 ≤ k + 1) :
    Runs (getdelimitedP F (adAt b) (me, .str [c], .str e, .bool a)) s fun v s' => IsStr v ∧ Fwd F s s' ∧ (ch s = c → rem s' < rem s) := by
  unfold getdelimitedP
  refine Runs.step (p_cur b s h m) ?_
  refine Runs.test (P := [ch s] ≠ [c]) (p_ne b s _ _) (fun n => Runs.pure ⟨⟨_, rfl⟩, .refl h, fun q => absurd (by rw [q]) n⟩) fun _ => ?_
  refine (r_adv b h).bind fun _ s0 ⟨f0, p0⟩ => ?_
  have p0 := p0 m
  refine Runs.bind (Q := fun l s' => (∃ L, l = strs L) ∧ Fwd F s0 s')
    (Runs.loop (fun v s' => (∃ L, v.1 = strs L) ∧ Fwd F s0 s') (fun _ s => rem s) ?_ F _ s0 ⟨⟨[[]], rfl⟩, .refl f0.ok⟩ ?_) fun l s1 ⟨hl, f⟩ =>
      (r_join hl).mono fun v s2 ⟨hv, e2⟩ => e2 ▸ ⟨hv, f0.trans f, fun _ => by have := f.left; omega⟩
  · intro ⟨l, q⟩ s1 ⟨hl, f⟩
    have take (s1 : Ps) (f : Fwd F s0 s1) (m : More s1) : Runs (cur (adAt b) me >>= fun x => adv (adAt b) me >>= fun _ =>
        (pure (.inl (l ++ [x], false)) : JM Ps V ((List V × Bool) ⊕ List V))) s1
          (Goes (fun v s' => (∃ L, v.1 = strs L) ∧ Fwd F s0 s') (fun _ s => rem s) (fun a s' => (∃ L, a = strs L) ∧ Fwd F s0 s') (rem s1)) := by
      refine Runs.step (p_cur b s1 f.ok m) ?_
      exact (r_adv b f.ok).bind fun _ s2 ⟨g, p⟩ => Runs.pure ⟨⟨strs_snoc hl ⟨_, rfl⟩, f.trans g⟩, p m⟩
    have hr := f.left
    unfold delimPass
    refine Runs.test (p_lt b s1) (fun m => ?_) fun m => Runs.pure ⟨hl, f⟩
    cases q with
    | true => simp only [ite_true]; exact take s1 f m
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      refine Runs.test (p_in b s1 f.ok m _) (fun _ => (r_adv b f.ok).bind fun _ s2 ⟨g, p⟩ => Runs.pure ⟨hl, f.trans g⟩) fun _ => ?_
      have rest : Runs (isCh (adAt b) me "\\" >>= fun c => if c = true then adv (adAt b) me >>= fun _ =>
          (pure (.inl (l, true)) : JM Ps V ((List V × Bool) ⊕ List V)) else cur (adAt b) me >>= fun x => adv (adAt b) me >>= fun _ => pure (.inl (l ++ [x], false))) s1
          (Goes (fun v s' => (∃ L, v.1 = strs L) ∧ Fwd F s0 s') (fun _ s => rem s) (fun a s' => (∃ L, a = strs L) ∧ Fwd F s0 s') (rem s1)) :=
        Runs.test (p_is b s1 f.ok m "\\" 92 rfl) (fun _ => (r_adv b f.ok).bind fun _ s2 ⟨g, p⟩ => Runs.pure ⟨⟨hl, f.trans g⟩, p m⟩) fun _ => take s1 f m
      cases a with
      | false =>
        refine Runs.step (a := false) (s' := s1) rfl ?_
        simp only [Bool.false_eq_true, ite_false]
        refine Runs.step (a := false) (s' := s1) rfl ?_
        simp only [Bool.false_eq_true, ite_false]
        exact rest
      | true =>
        refine Runs.step (a := true) (s' := s1) rfl ?_
        simp only [ite_true]
        refine Runs.test (P := ch s1 = 40) (p_is b s1 f.ok m "(" 40 rfl) (fun c => ?_) fun _ => rest
        exact (H.comment s1 f.ok m (by omega)).bind fun t s2 ⟨ht, g, p⟩ => Runs.pure ⟨⟨strs_snoc hl ht, f.trans g⟩, p c⟩
  · have := f0.ok.fuel; have := f0.ok.low; show rem s0 < F; unfold rem; omega

theorem l_phrase {s : Ps} (h : Ok F s) (hk : 20 * rem s + 3 ≤ k + 1) : Runs (getphraselistP F (adAt b) me) s fun v s' =>
    ∃ l, v = .list (.chain (strs l)) ∧ Fwd F s s' ∧ (l ≠ [] → rem s' < rem s) ∧ (s'.pos = s.pos ∨ ch s ∉ stopT) ∧ (More s' → ch s' ∈ phraseT) := by
  unfold getphraselistP
  let I (l : List V) (s' : Ps) : Prop := ∃ L, l = strs L ∧ Fwd F s s' ∧ (L ≠ [] → rem s' < rem s) ∧ (s'.pos = s.pos ∨ ch s ∉ stopT)
  refine Runs.bind (Q := fun l s' => ∃ L, l = strs L ∧ Fwd F s s' ∧ (L ≠ [] → rem s' < rem s) ∧ (s'.pos = s.pos ∨ ch s ∉ stopT) ∧ (More s' → ch s' ∈ phraseT)) (Runs.loop I (fun _ s => rem s) ?_ F [] s ⟨[], rfl, .refl h, fun n => absurd rfl n, .inl rfl⟩ ?_)
    fun l s1 ⟨L, e, f⟩ => Runs.pure ⟨L, by rw [e]; rfl, f⟩
  · intro l s1 ⟨L, hl, f, hn, hs⟩
    unfold phrasePass
    refine Runs.test (p_lt b s1) (fun m => ?_) fun m => Runs.pure ⟨L, hl, f, hn, hs, fun m' => absurd m' m⟩
    have hr := f.left
    -- a character that is not in `stopT` is passed
    have go {s2 : Ps} (g : Fwd F s1 s2) (p : rem s2 < rem s1) (c : ch s1 ∉ stopT) (L' : List PStr) {l' : List V} (e : l' = strs L') :
        I l' s2 ∧ rem s2 < rem s1 := by
      refine ⟨⟨L', e, f.trans g, fun _ => by omega, ?_⟩, p⟩
      rcases hs with hs | hs
      · right; have : ch s1 = ch s := by unfold ch; rw [f.field, hs]
        exact this ▸ c
      · exact .inr hs
    have snoc {v : V} (hv : IsStr v) : ∃ L', l ++ [v] = strs L' := strs_snoc ⟨L, hl⟩ hv
    have nin {x : Nat} (hx : x ∉ stopT) (e : ch s1 = x) : ch s1 ∉ stopT := e ▸ hx
    refine Runs.test (p_attr b s1 f.ok m "FWS" (cs " \t\r\n") rfl) (fun c => ?_) fun _ => ?_
    · refine (r_adv b f.ok).bind fun _ s2 ⟨g, p⟩ => Runs.pure (go g (p m) ?_ L hl)
      have : ∀ x ∈ cs " \t\r\n", x ∉ stopT := by decide
      exact this _ c
    refine Runs.test (p_is b s1 f.ok m "\"" 34 rfl) (fun c => ?_) fun _ => ?_
    · exact (H.quote_ s1 f.ok m (by omega)).bind fun v s2 ⟨hv, g, p⟩ => let ⟨L', e⟩ := snoc hv; Runs.pure (go g (p c) (nin (by decide) c) L' e)
    refine Runs.test (p_is b s1 f.ok m "(" 40 rfl) (fun c => ?_) fun _ => ?_
    · exact (r_comment H f.ok m c (by omega)).bind fun _ s2 ⟨g, p⟩ => Runs.pure (go g p (nin (by decide) c) L hl)
    refine Runs.test (p_attr b s1 f.ok m "phraseends" phraseT rfl) (fun c => Runs.pure ⟨L, hl, f, hn, hs, fun _ => c⟩) fun c => ?_
    refine Runs.step (a := .bound me "getatom") (s' := s1) rfl ?_
    refine Runs.step (a := .str phraseT) (s' := s1) rfl ?_
    refine (H.atom1 s1 phraseT f.ok (by omega)).bind fun v s2 ⟨hv, g, p⟩ => let ⟨L', e⟩ := snoc hv; Runs.pure (go g (p m c) ?_ L' e)
    have : ∀ x ∈ stopT, x ∈ phraseT := by decide
    exact fun x => c (this _ x)
  · have := h.fuel; have := h.low; show rem s < F; unfold rem; omega

theorem l_domain {s : Ps} (h : Ok F s) (hk : 20 * rem s + 3 ≤ k + 1) : Runs (getdomainP F (adAt b) me) s fun v s' => IsStr v ∧ Fwd F s s' := by
  unfold getdomainP
  refine Runs.bind (Q := fun r s' => (∀ l, r = some l → ∃ L, l = strs L) ∧ Fwd F s s')
    (Runs.loop (fun l s' => (∃ L, l = strs L) ∧ Fwd F s s') (fun _ s => rem s) ?_ F _ s ⟨⟨[], rfl⟩, .refl h⟩ ?_) fun r s1 ⟨hl, f⟩ => ?_
  · intro l s1 ⟨hl, f⟩
    have hr := f.left
    have stop : (∀ l', some l = some l' → ∃ L, l' = strs L) ∧ Fwd F s s1 := ⟨fun l' e => by cases e; exact hl, f⟩
    unfold domainPass
    refine Runs.test (p_lt b s1) (fun m => ?_) fun m => Runs.pure stop
    refine Runs.test (p_attr b s1 f.ok m "LWS" lwsT rfl) (fun _ => (r_adv b f.ok).bind fun _ s2 ⟨g, p⟩ => Runs.pure ⟨⟨hl, f.trans g⟩, p m⟩) fun _ => ?_
    refine Runs.test (p_is b s1 f.ok m "(" 40 rfl) (fun c => ?_) fun _ => ?_
    · exact (r_comment H f.ok m c (by omega)).bind fun _ s2 ⟨g, p⟩ => Runs.pure ⟨⟨hl, f.trans g⟩, p⟩
    refine Runs.test (p_is b s1 f.ok m "[" 91 rfl) (fun c => ?_) fun _ => ?_
    · exact (H.literal s1 f.ok m (by omega)).bind fun v s2 ⟨hv, g, p⟩ => Runs.pure ⟨⟨strs_snoc hl hv, f.trans g⟩, p c⟩
    refine Runs.test (p_is b s1 f.ok m "." 46 rfl) (fun _ => ?_) fun _ => ?_
    · exact (r_adv b f.ok).bind fun _ s2 ⟨g, p⟩ => Runs.pure ⟨⟨strs_snoc hl ⟨_, rfl⟩, f.trans g⟩, p m⟩
    refine Runs.test (p_is b s1 f.ok m "@" 64 rfl) (fun _ => Runs.pure ⟨(fun _ e => nomatch e), f⟩) fun _ => ?_
    refine Runs.test (p_attr b s1 f.ok m "atomends" atomT rfl) (fun _ => Runs.pure stop) fun c => ?_
    exact (H.atom0 s1 f.ok (by omega)).bind fun v s2 ⟨hv, g, p⟩ => Runs.pure ⟨⟨strs_snoc hl hv, f.trans g⟩, p m c⟩
  · have := h.fuel; have := h.low; show rem s < F; unfold rem; omega
  · cases r with
    | none => exact Runs.pure ⟨⟨_, rfl⟩, f⟩
    | some l => exact (r_join (hl l rfl)).mono fun v s2 ⟨hv, e2⟩ => e2 ▸ ⟨hv, f⟩

omit H in
theorem r_dropBlank {s : Ps} {l : List V} (h : ∃ L, l = strs L) : Runs (dropBlank (adAt b) l) s fun l' s' => (∃ L, l' = strs L) ∧ s' = s := by
  obtain ⟨L, rfl⟩ := h
  unfold dropBlank strs
  rw [List.getLast?_map]
  cases L.getLast? with
  | none => exact Runs.pure ⟨⟨L, rfl⟩, rfl⟩
  | some x =>
    refine Runs.step (a := .str (Email.strip x)) (s' := s) rfl ?_
    refine Runs.test (P := Email.strip x ≠ []) rfl (fun _ => Runs.pure ⟨⟨L, rfl⟩, rfl⟩) fun _ => Runs.pure ⟨⟨L.dropLast, by simp [strs, List.map_dropLast]⟩, rfl⟩

theorem r_specWs {s : Ps} {l : List V} (hl : ∃ L, l = strs L) (h : Ok F s) (p : Bool) (hk : 20 * rem s + 3 ≤ k) :
    Runs (specWs (adAt b) me p l) s fun l' s' => (∃ L, l' = strs L) ∧ Fwd F s s' := by
  unfold specWs
  refine (H.next s h hk).bind fun ws s1 ⟨⟨t, ht⟩, f, _⟩ => ?_
  subst ht
  cases p with
  | false => exact Runs.pure ⟨hl, f⟩
  | true => exact Runs.test (P := t ≠ []) rfl (fun _ => Runs.pure ⟨strs_snoc hl ⟨_, rfl⟩, f⟩) fun _ => Runs.pure ⟨hl, f⟩

omit H in
theorem mod1 (t : PStr) (x y : Nat) (hx : x ≠ 37) (hy : y ≠ 37) (s : Ps) : ∃ u, (adAt b).prim "%" [.str [x, 37, 115, y], .str t] s = (.ok (.str u), s) := by
  refine ⟨[x] ++ t ++ [y], ?_⟩
  show ((pctOne [x, 37, 115, y] (.str t) { tape := [] }).1, s) = _
  have : pctOne [x, 37, 115, y] (.str t) { tape := [] } = (.ok (.str ([x] ++ t ++ [y])), { tape := [] }) := by
    simp only [pctOne, List.length_cons, List.length_nil]
    simp [pctGo, hx, hy, tapeText, bind_run, pure_run, Functor.map]
    rfl
  rw [this]

theorem l_spec {s : Ps} (h : Ok F s) (hk : 20 * rem s + 4 ≤ k + 1) : Runs (getaddrspecP F (adAt b) me) s fun v s' =>
    IsStr v ∧ Fwd F s s' ∧ (More s → ch s ∉ atomT ∨ ch s ∈ cs ".\"@" → rem s' < rem s) := by
  unfold getaddrspecP
  refine (H.next s h (by omega)).bind fun _ s0 ⟨_, f0, _⟩ => ?_
  have r0 := f0.left
  -- the loop ends at the `@` it began at, or behind it
  refine Runs.bind (Q := fun l s' => (∃ L, l = strs L) ∧ Fwd F s0 s' ∧ (More s0 → ch s0 ∉ atomT ∨ ch s0 ∈ cs ".\"@" → rem s' < rem s0 ∨ ch s' = 64 ∧ More s'))
    (Runs.loop (fun l s' => (∃ L, l = strs L) ∧ Fwd F s0 s') (fun _ s => rem s) ?_ F _ s0 ⟨⟨[], rfl⟩, .refl f0.ok⟩ ?_) fun l s1 ⟨hl, f, he⟩ => ?_
  · intro l s1 ⟨hl, f⟩
    have hr := f.left
    unfold specPass
    refine Runs.test (p_lt b s1) (fun m => ?_) fun m => Runs.pure ⟨hl, f, fun m' _ => by
      have := more_rem.1 m'; have : ¬ 0 < rem s1 := fun x => m (more_rem.2 x); omega⟩
    refine Runs.test (p_is b s1 f.ok m "." 46 rfl) (fun _ => ?_) fun c1 => ?_
    · refine (r_dropBlank hl).bind fun l s2 ⟨hl, e⟩ => ?_
      subst e
      refine (r_adv b f.ok).bind fun _ s3 ⟨g, p⟩ => ?_
      have p := p m
      exact (r_specWs H (strs_snoc hl ⟨_, rfl⟩) g.ok false (by omega)).bind fun l s4 ⟨hl, g'⟩ => Runs.pure ⟨⟨hl, (f.trans g).trans g'⟩, by have := g'.left; show rem s4 < _; omega⟩
    refine Runs.test (p_is b s1 f.ok m "\"" 34 rfl) (fun c => ?_) fun c2 => ?_
    · refine (H.quote_ s1 f.ok m (by omega)).bind fun q s2 ⟨⟨t, ht⟩, g, p⟩ => ?_
      subst ht
      have p := p c
      refine Runs.step (a := .str (replT [34] [92, 34] (replT [92] [92, 92] t.length t).length (replT [92] [92, 92] t.length t))) (s' := s2) rfl ?_
      obtain ⟨u, hu⟩ := mod1 (b := b) (replT [34] [92, 34] (replT [92] [92, 92] t.length t).length (replT [92] [92, 92] t.length t)) 34 34 (by decide) (by decide) s2
      refine Runs.step hu ?_
      exact (r_specWs H (strs_snoc hl ⟨_, rfl⟩) g.ok true (by omega)).bind fun l s4 ⟨hl, g'⟩ => Runs.pure ⟨⟨hl, (f.trans g).trans g'⟩, by have := g'.left; show rem s4 < _; omega⟩
    refine Runs.test (p_attr b s1 f.ok m "atomends" atomT rfl) (fun c => ?_) fun c => ?_
    · refine (r_dropBlank hl).bind fun l s2 ⟨hl, e⟩ => ?_
      subst e
      refine Runs.pure ⟨hl, f, fun m' n => ?_⟩
      rcases f.same m' with q | q
      · rw [← q.2.2.1] at n
        refine .inr ⟨?_, m⟩
        rcases n with n | n
        · exact absurd c n
        · have e : cs ".\"@" = [46, 34, 64] := by decide
          rw [e] at n; simp only [List.mem_cons, List.not_mem_nil, or_false] at n
          rcases n with n | n | n
          · exact absurd n c1
          · exact absurd n c2
          · exact n
      · exact .inl q
    · refine (H.atom0 s1 f.ok (by omega)).bind fun v s2 ⟨hv, g, p⟩ => ?_
      have p := p m c
      exact (r_specWs H (strs_snoc hl hv) g.ok true (by omega)).bind fun l s4 ⟨hl, g'⟩ => Runs.pure ⟨⟨hl, (f.trans g).trans g'⟩, by have := g'.left; show rem s4 < _; omega⟩
  · have := f0.ok.fuel; have := f0.ok.low; show rem s0 < F; unfold rem; omega
  · -- after the loop
    have back : ∀ s2, Fwd F s0 s2 → ((More s0 → ch s0 ∉ atomT ∨ ch s0 ∈ cs ".\"@" → rem s2 < rem s0)) →
        Fwd F s s2 ∧ (More s → ch s ∉ atomT ∨ ch s ∈ cs ".\"@" → rem s2 < rem s) := by
      intro s2 g p
      refine ⟨f0.trans g, fun m n => ?_⟩
      rcases f0.same m with q | q
      · have := p q.2.2.2 (q.2.2.1 ▸ n); omega
      · have := g.left; omega
    have hr := f.left
    have alone (o : ¬ (ch s1 = 64 ∧ More s1)) : Runs (joinE (adAt b) l) s1 fun v s' =>
        IsStr v ∧ Fwd F s s' ∧ (More s → ch s ∉ atomT ∨ ch s ∈ cs ".\"@" → rem s' < rem s) :=
      (r_join hl).mono fun v s3 ⟨hv, e⟩ => e ▸ ⟨hv, back _ f fun m n => (he m n).resolve_right o⟩
    refine Runs.test (p_ge b s1) (fun m => ?_) fun m => ?_
    · refine Runs.step (a := true) (s' := s1) rfl ?_
      simp only [ite_true]
      exact alone fun x => by have := x.2; unfold More at this; omega
    · have m : More s1 := by unfold More; omega
      refine Runs.step (p_cur b s1 f.ok m) ?_
      refine Runs.test (P := [ch s1] ≠ [64]) (p_ne b s1 _ _) (fun n => alone fun y => n (by rw [y.1])) fun _ => ?_
      refine (r_adv b f.ok).bind fun _ s3 ⟨g, p⟩ => ?_
      have p := p m
      refine (H.next s3 g.ok (by omega)).bind fun _ s4 ⟨_, g4, _⟩ => ?_
      have r4 := g4.left
      refine (H.domain s4 g4.ok (by omega)).bind fun d s5 ⟨⟨t, ht⟩, g5⟩ => ?_
      have r5 := g5.left
      subst ht
      have fin := back s5 (((f.trans g).trans g4).trans g5) fun _ _ => by omega
      refine Runs.test (P := t ≠ []) rfl (fun _ => ?_) fun _ => Runs.pure ⟨⟨_, rfl⟩, fin⟩
      refine (r_join (strs_snoc hl ⟨cs "@", rfl⟩)).bind fun v s6 ⟨⟨u, hu⟩, e⟩ => ?_
      subst hu; subst e
      exact ⟨.str (u ++ t), s6, rfl, ⟨_, rfl⟩, fin⟩

theorem l_route {s : Ps} (h : Ok F s) (m : More s) (hc : ch s = 60) (hk : 20 * rem s + 5 ≤ k + 1) :
    Runs (getrouteaddrP F (adAt b) me) s fun v s' => IsStr v ∧ Fwd F s s' ∧ rem s' < rem s := by
  unfold getrouteaddrP
  refine Runs.step (p_cur b s h m) ?_
  refine Runs.test (P := [ch s] ≠ [60]) (p_ne b s _ _) (fun n => absurd (by rw [hc]) n) fun _ => ?_
  refine (r_adv b h).bind fun _ s0 ⟨f0, p0⟩ => ?_
  have p0 := p0 m
  refine (H.next s0 f0.ok (by omega)).bind fun _ s1 ⟨_, f1, _⟩ => ?_
  have r1 := f1.left
  refine Runs.bind (Q := fun r s' => (∀ a, r = some a → IsStr a) ∧ Fwd F s1 s')
    (Runs.loop (fun _ s' => Fwd F s1 s') (fun (e : Bool) s => 2 * rem s + if e then 1 else 0) ?_ F _ s1 (.refl f1.ok) ?_) fun r s2 ⟨hr, f⟩ => ?_
  · intro e s2 f
    have r2 := f.left
    have white {s3 : Ps} (g : Fwd F s2 s3) (e' : Bool) (p : 2 * rem s3 + (if e' then 1 else 0) < 2 * rem s2 + if e then 1 else 0) :
        Runs (self1 (adAt b) me "gotonext" >>= fun _ => (pure (.inl e') : JM Ps V (Bool ⊕ Option V))) s3
          (Goes (fun _ s' => Fwd F s1 s') (fun (e : Bool) s => 2 * rem s + if e then 1 else 0) (fun r s' => (∀ a, r = some a → IsStr a) ∧ Fwd F s1 s')
            (2 * rem s2 + if e then 1 else 0)) := by
      have := g.left
      exact (H.next s3 g.ok (by omega)).bind fun _ s4 ⟨_, g4, _⟩ => Runs.pure ⟨(f.trans g).trans g4, by have := g4.left; show 2 * rem s4 + (if e' then 1 else 0) < _; omega⟩
    unfold routePass
    refine Runs.test (p_lt b s2) (fun m => ?_) fun _ => Runs.pure ⟨(fun _ e => nomatch e), f⟩
    cases e with
    | true => exact (H.domain s2 f.ok (by omega)).bind fun _ s3 ⟨_, g⟩ => white g false (by have := g.left; simp; omega)
    | false =>
      simp only [Bool.false_eq_true, ite_false] at white ⊢
      refine Runs.test (p_is b s2 f.ok m ">" 62 rfl) (fun _ => (r_adv b f.ok).bind fun _ s3 ⟨g, _⟩ => Runs.pure ⟨(fun _ e => nomatch e), f.trans g⟩) fun _ => ?_
      refine Runs.test (p_is b s2 f.ok m "@" 64 rfl) (fun _ => (r_adv b f.ok).bind fun _ s3 ⟨g, p⟩ => white g true (by have := p m; simp; omega)) fun _ => ?_
      refine Runs.test (p_is b s2 f.ok m ":" 58 rfl) (fun _ => (r_adv b f.ok).bind fun _ s3 ⟨g, p⟩ => white g false (by have := p m; simp; omega)) fun _ => ?_
      refine (H.spec s2 f.ok (by omega)).bind fun a s3 ⟨ha, g, _⟩ => ?_
      exact (r_adv b g.ok).bind fun _ s4 ⟨g4, _⟩ => Runs.pure ⟨fun _ e => by cases e; exact ha, (f.trans g).trans g4⟩
  · have := f1.ok.fuel; have := f1.ok.low; show 2 * rem s1 + 0 < F; unfold rem; omega
  · have r2 := f.left
    have g := (f0.trans f1).trans f
    cases r with
    | none => exact Runs.pure ⟨⟨_, rfl⟩, g, by omega⟩
    | some a => exact Runs.pure ⟨hr a rfl, g, by omega⟩

omit H in
theorem r_heapJoin {s : Ps} : ∃ t, (adAt b).op (.meth "join") [.str (cs " "), .it s.cl] s = (.ok (.str t), s) := ⟨_, rfl⟩

theorem r_oneAddr {s : Ps} {L : List PStr} (hn : L ≠ []) : Runs (oneAddr (adAt b) me (.list (.chain (strs L)))) s fun v s' =>
    (∃ x, v = .list (.chain [x]) ∧ IsPair x) ∧ s' = s := by
  unfold oneAddr
  refine Runs.step (m := (adAt b).getattr me "commentlist") (a := .it s.cl) (s' := s) rfl ?_
  obtain ⟨t, ht⟩ := r_heapJoin (b := b) (s := s)
  refine Runs.step ht ?_
  obtain ⟨a, L, rfl⟩ := List.exists_cons_of_ne_nil hn
  refine Runs.step (a := .str a) (s' := s) ?_ (Runs.pure ⟨⟨_, rfl, t, a, rfl⟩, rfl⟩)
  show ((itemAt (V.chain (strs (a :: L))).items 0 "list" { tape := [] }).1, s) = _
  rw [items_chain]
  rfl

theorem l_group {s : Ps} (h : Ok F s) (n : V) (hn : n = .int s.field.length) (hk : 20 * rem s + 20 ≤ k + 6) :
    Runs (whileX (groupPass (adAt b) me n) F (.list (.chain []))) s fun v s' =>
      ∃ l, v = .list (.chain l) ∧ (∀ x ∈ l, IsPair x) ∧ Fwd F s s' ∧ l.length + rem s' ≤ rem s := by
  let I (v : V) (s' : Ps) : Prop := ∃ l, v = .list (.chain l) ∧ (∀ x ∈ l, IsPair x) ∧ Fwd F s s' ∧ l.length + rem s' ≤ rem s
  refine Runs.loop I (fun _ s => rem s) ?_ F _ s ⟨[], rfl, (fun _ x => nomatch x), .refl h, by simp⟩ ?_
  · intro v s1 ⟨l, hv, hl, f, hc⟩
    subst hv
    unfold groupPass
    refine Runs.test (p_lt b s1) (fun m => ?_) fun _ => Runs.pure ⟨l, rfl, hl, f, hc⟩
    have m1 := more_rem.1 m
    refine (H.next s1 f.ok (by omega)).bind fun _ s2 ⟨_, g, _⟩ => ?_
    have hr := g.left
    have member : Runs (self1 (adAt b) me "getaddress" >>= fun a => (adAt b).op .add [.list (.chain l), a] >>= fun r => (pure (.inl r) : JM Ps V (V ⊕ V))) s2
        (Goes I (fun _ s => rem s) I (rem s1)) := by
      refine (H.address s2 g.ok (by omega)).bind fun a s3 ⟨l', ha, hl', g3, p, hc'⟩ => ?_
      subst ha
      refine Runs.step (a := .list (.chain (l ++ l'))) (s' := s3) ?_ (Runs.pure ⟨⟨l ++ l', rfl, ?_, (f.trans g).trans g3, by rw [List.length_append]; omega⟩, ?_⟩)
      · show ((.ok (.list (.chain ((V.chain l).items ++ (V.chain l').items))), s3) : Out Ps V V) = _
        rw [items_chain, items_chain]
      · intro x hx; exact (List.mem_append.1 hx).elim (hl x) (hl' x)
      · show rem s3 < rem s1
        rcases g.same m with q | q
        · have := p q.2.2.2; omega
        · have := g3.left; omega
    refine Runs.bind (Q := fun c s' => s' = s2 ∧ (c = true → More s2)) ?_ fun c s3 ⟨e, hm⟩ => ?_
    · unfold atSemi
      refine Runs.step (me_pos b s2) ?_
      refine Runs.test (P := s2.pos < s2.field.length) (by rw [hn, g.field, f.field]; rfl) (fun m => ?_) fun _ => Runs.pure ⟨rfl, (fun e => nomatch e)⟩
      exact Runs.of (p_is b s2 g.ok m ";" 59 rfl) ⟨rfl, fun _ => m⟩
    · subst e
      cases c with
      | true =>
        simp only [ite_true]
        exact (r_adv b g.ok).bind fun _ s4 ⟨g4, _⟩ => Runs.pure ⟨l, rfl, hl, (f.trans g).trans g4, by have := g4.left; omega⟩
      | false => simp only [Bool.false_eq_true, ite_false]; exact member
  · have := h.fuel; have := h.low; show rem s < F; unfold rem; omega

omit H in
theorem r_cat (x y : PStr) (s : Ps) : (adAt b).op .add [.str x, .str y] s = (.ok (.str (x ++ y)), s) := rfl

theorem r_routeAddr {s : Ps} {L : List PStr} (h : Ok F s) (m : More s) (hc : ch s = 60) (hk : 20 * rem s + 5 ≤ k) :
    Runs (routeAddr (adAt b) me (.list (.chain (strs L)))) s fun v s' => (∃ x, v = .list (.chain [x]) ∧ IsPair x) ∧ Fwd F s s' ∧ rem s' < rem s := by
  unfold routeAddr
  refine (H.route s h m hc hk).bind fun a s1 ⟨⟨u, hu⟩, f, p⟩ => ?_
  subst hu
  refine Runs.step (m := (adAt b).getattr me "commentlist") (a := .it s1.cl) (s' := s1) rfl ?_
  refine Runs.test (P := s1.heap.getD s1.cl [] ≠ []) rfl (fun _ => ?_) fun _ => ?_
  · refine Runs.step (p_join b s1 (cs " ") L) ?_
    refine Runs.step (r_cat _ _ s1) ?_
    refine Runs.step (m := (adAt b).getattr me "commentlist") (a := .it s1.cl) (s' := s1) rfl ?_
    obtain ⟨t, ht⟩ := r_heapJoin (b := b) (s := s1)
    refine Runs.step ht ?_
    refine Runs.step (r_cat _ _ s1) ?_
    refine Runs.step (r_cat _ _ s1) ?_
    exact Runs.pure ⟨⟨_, rfl, _, u, rfl⟩, f, p⟩
  · refine Runs.step (p_join b s1 (cs " ") L) ?_
    exact Runs.pure ⟨⟨_, rfl, _, u, rfl⟩, f, p⟩

theorem l_address {s : Ps} (h : Ok F s) (hk : 20 * rem s + 6 ≤ k + 1) : Runs (getaddressP F (adAt b) me) s fun v s' =>
    ∃ l, v = .list (.chain l) ∧ (∀ x ∈ l, IsPair x) ∧ Fwd F s s' ∧ (More s → rem s' < rem s) ∧ l.length + rem s' ≤ rem s := by
  unfold getaddressP
  refine Runs.step (m := (adAt b).setattr me "commentlist" ((adAt b).list [])) (a := ()) (s' := { s with heap := s.heap ++ [[]], cl := s.heap.length }) rfl ?_
  have h0 : Ok F { s with heap := s.heap ++ [[]], cl := s.heap.length } := ⟨h.small, h.fuel, h.low⟩
  refine (H.next _ h0 (show 20 * rem s + 3 ≤ k by omega)).bind fun _ s1 ⟨_, f1', c1, _⟩ => ?_
  have f1 : Fwd F s s1 := ⟨f1'.field, f1'.pos, f1'.ok⟩
  have r1 := f1.left
  refine Runs.step (me_pos b s1) ?_
  refine Runs.step (m := (adAt b).getattr me "commentlist") (a := .it s1.cl) (s' := s1) rfl ?_
  refine (H.phrase s1 f1.ok (by omega)).bind fun pl s2 ⟨L, hL, f2, pL, pS, pE⟩ => ?_
  subst hL
  have r2 := f2.left
  refine (H.next s2 f2.ok (by omega)).bind fun _ s3 ⟨_, f3, c3, st3⟩ => ?_
  have r3 := f3.left
  have g3 := f2.trans f3
  -- what is read between here and the last white space
  refine Runs.bind (Q := fun v s' => ∃ l, v = .list (.chain l) ∧ (∀ x ∈ l, IsPair x) ∧ Fwd F s1 s' ∧ (More s1 → rem s' < rem s1) ∧ l.length + rem s' ≤ rem s1) ?_
    fun v s4 ⟨l, hv, hl, f4, p, hc⟩ => ?_
  · have one {s' : Ps} {v : V} (hv : ∃ x, v = .list (.chain [x]) ∧ IsPair x) (g : Fwd F s1 s') (p : rem s' < rem s1) :
        ∃ l, v = .list (.chain l) ∧ (∀ x ∈ l, IsPair x) ∧ Fwd F s1 s' ∧ (More s1 → rem s' < rem s1) ∧ l.length + rem s' ≤ rem s1 := by
      obtain ⟨x, e, hx⟩ := hv
      exact ⟨[x], e, (fun y hy => by rw [List.mem_singleton.1 hy]; exact hx), g, fun _ => p, by show 1 + _ ≤ _; omega⟩
    have nil {s' : Ps} (g : Fwd F s1 s') (p : More s1 → rem s' < rem s1) :
        ∃ l, V.list (.chain []) = .list (.chain l) ∧ (∀ x ∈ l, IsPair x) ∧ Fwd F s1 s' ∧ (More s1 → rem s' < rem s1) ∧ l.length + rem s' ≤ rem s1 :=
      ⟨[], rfl, (fun _ x => nomatch x), g, p, by have := g.left; simp; omega⟩
    have plTrue : (adAt b).truth (.list (.chain (strs L))) s3 = (.ok (decide (L ≠ [])), s3) := by cases L <;> rfl
    have phrase1 : L ≠ [] → Runs (oneAddr (adAt b) me (.list (.chain (strs L)))) s3 fun v s' =>
        ∃ l, v = .list (.chain l) ∧ (∀ x ∈ l, IsPair x) ∧ Fwd F s1 s' ∧ (More s1 → rem s' < rem s1) ∧ l.length + rem s' ≤ rem s1 := fun n =>
      (r_oneAddr H n).mono fun v s' ⟨hv, e⟩ => e ▸ one hv g3 (by have := pL n; omega)
    unfold addrBody
    refine Runs.test (p_ge b s3) (fun m => ?_) fun m => ?_
    · refine Runs.test (P := L ≠ []) plTrue phrase1 fun _ => Runs.pure (nil g3 fun m1 => ?_)
      have : rem s3 = 0 := by unfold rem; omega
      have := more_rem.1 m1; omega
    have m : More s3 := by unfold More; omega
    have m3 := more_rem.1 m
    refine Runs.test (p_in b s3 g3.ok m (cs ".@")) (fun c => ?_) fun _ => ?_
    · -- back to where the phrase began
      refine Runs.step (a := ()) (s' := { s3 with pos := s1.pos }) rfl ?_
      refine Runs.step (a := ()) (s' := { s3 with pos := s1.pos, cl := s1.cl }) rfl ?_
      have hf : ({ s3 with pos := s1.pos, cl := s1.cl } : Ps).field = s1.field := g3.field
      have o : Ok F { s3 with pos := s1.pos, cl := s1.cl } := ⟨g3.ok.small, g3.ok.fuel, f1.ok.low⟩
      have re : rem { s3 with pos := s1.pos, cl := s1.cl } = rem s1 := by unfold rem; rw [hf]
      have ce : ch { s3 with pos := s1.pos, cl := s1.cl } = ch s1 := by unfold ch; rw [hf]
      have m1 : More s1 := more_rem.2 (by omega)
      refine (H.spec _ o (by omega)).bind fun a s4 ⟨⟨u, hu⟩, g, p⟩ => ?_
      subst hu
      have start : ch s1 ∉ atomT ∨ ch s1 ∈ cs ".\"@" := by
        rcases f2.same m1 with q | q
        · rcases f3.same q.2.2.2 with q' | q'
          · right; rw [← q.2.2.1, ← q'.2.2.1]
            have : ∀ x ∈ cs ".@", x ∈ cs ".\"@" := by decide
            exact this _ c
          · have := st3 (q.2.2.1 ▸ c1 m1)
            have : rem s3 = rem s2 := by unfold rem; rw [f3.field, this]
            omega
        · have n := pS.resolve_left fun e => by have : rem s2 = rem s1 := by { unfold rem; rw [f2.field, e] }
                                                omega
          have c1 := c1 m1
          have all : ∀ x ∈ atomT, x ∈ stopT ∨ x ∈ cs " \t\n\r(" ∨ x ∈ cs ".\"@" := by decide
          by_cases w : ch s1 ∈ atomT
          · rcases all _ w with w | w | w
            · exact absurd w n
            · exact absurd w c1
            · exact .inr w
          · exact .inl w
      have p := p (more_rem.2 (by omega)) (ce ▸ start)
      refine Runs.step (m := (adAt b).getattr me "commentlist") (a := .it s4.cl) (s' := s4) rfl ?_
      obtain ⟨t, ht⟩ := r_heapJoin (b := b) (s := s4)
      refine Runs.step ht ?_
      exact Runs.pure (one ⟨_, rfl, t, u, rfl⟩ ⟨g.field.trans hf, g.pos, g.ok⟩ (by omega))
    refine Runs.test (p_is b s3 g3.ok m ":" 58 rfl) (fun _ => ?_) fun _ => ?_
    · refine Runs.step (me_field b s3) ?_
      refine Runs.step (a := .int s3.field.length) (s' := s3) rfl ?_
      refine (r_adv b g3.ok).bind fun _ s4 ⟨g4, p⟩ => ?_
      have p := p m
      refine (l_group H g4.ok _ (by rw [g4.field]) (by omega)).mono fun v s5 ⟨l, e, hl, g5, hc⟩ => ?_
      exact ⟨l, e, hl, (g3.trans g4).trans g5, fun _ => by have := g5.left; omega, by omega⟩
    refine Runs.test (p_is b s3 g3.ok m "<" 60 rfl) (fun c => ?_) fun _ => ?_
    · exact (r_routeAddr H g3.ok m c (by omega)).mono fun v s4 ⟨hv, g, p⟩ => one hv (g3.trans g) (by omega)
    refine Runs.test (P := L ≠ []) plTrue phrase1 fun e => ?_
    refine Runs.test (p_attr b s3 g3.ok m "specials" (cs "()<>@,:;.\"[]") rfl) (fun _ => ?_) fun n => Runs.pure (nil g3 fun m1 => ?_)
    · exact (r_adv b g3.ok).bind fun _ s4 ⟨g, p⟩ => Runs.pure (nil (g3.trans g) fun _ => by have := p m; omega)
    · have m2 : More s2 := more_rem.2 (by omega)
      rcases f3.same m2 with q | q
      · have all : ∀ x ∈ phraseT, x ∈ cs "()<>@,:;.\"[]" ∨ x ∈ cs " \t\n\r(" := by decide
        have c2 := pE m2
        rw [← q.2.2.1] at c2
        exact (all _ c2).elim (fun w => absurd w n) fun w => absurd w (c3 m)
      · omega
  · subst hv
    have r4 := f4.left
    refine (H.next s4 f4.ok (by omega)).bind fun _ s5 ⟨_, f5, _⟩ => ?_
    have r5 := f5.left
    have g := (f1.trans f4).trans f5
    have fin {s6 : Ps} (g6 : Fwd F s5 s6) :
        ∃ l', V.list (.chain l) = .list (.chain l') ∧ (∀ x ∈ l', IsPair x) ∧ Fwd F s s6 ∧ (More s → rem s6 < rem s) ∧ l'.length + rem s6 ≤ rem s := by
      have r6 := g6.left
      refine ⟨l, rfl, hl, g.trans g6, fun m => ?_, by omega⟩
      rcases f1.same m with q | q
      · have := p q.2.2.2; omega
      · omega
    refine Runs.test (p_lt b s5) (fun m => ?_) fun _ => ?_
    · refine Runs.test (p_is b s5 g.ok m "," 44 rfl) (fun _ => ?_) fun _ => Runs.pure (fin (.refl g.ok))
      exact (r_adv b g.ok).bind fun _ s6 ⟨g6, _⟩ => Runs.pure (fin g6)
    · refine Runs.step (a := false) (s' := s5) rfl ?_
      simp only [Bool.false_eq_true, ite_false]
      exact Runs.pure (fin (.refl g.ok))

/-! ### All together -/

theorem calls_succ : Calls F (methods F (adAt b)) (k + 1) where
  delim s c e a h m hk := l_delim H c e a h m hk
  quote_ s h m hk := H.delim s 34 (cs "\"\r") false h m (by omega)
  comment s h m hk := H.delim s 40 (cs ")\r") true h m (by omega)
  literal s h m hk := by
    refine (H.delim s 91 (cs "]\r") false h m (by omega)).bind fun v s' ⟨⟨t, ht⟩, q⟩ => ?_
    subst ht
    obtain ⟨u, hu⟩ := mod1 (b := b) t 91 93 (by decide) (by decide) s'
    exact ⟨_, _, hu, ⟨_, rfl⟩, q⟩
  atom0 s h _ := Runs.step (m := (adAt b).getattr me "atomends") (a := .str atomT) (s' := s) rfl (l_atom h atomT)
  atom1 s e h _ := l_atom h e
  next s h hk := l_gotonext H h hk
  phrase s h hk := l_phrase H h hk
  domain s h hk := l_domain H h hk
  spec s h hk := l_spec H h hk
  route s h m hc hk := l_route H h m hc hk
  address s h hk := l_address H h hk
end

/-- The methods in `adW F n`. -/
def below (F : Nat) : Nat → String → List V → JM Ps V V
  | 0 => fun _ _ => raise .fuel
  | n + 1 => methods F (adW F n)
theorem adW_eq (F n : Nat) : adW F n = adAt (below F n) := by cases n <;> rfl

theorem calls (F : Nat) : ∀ n, Calls F (below F n) n
  | 0 => by constructor <;> intros <;> omega
  | n + 1 => by
    have := calls_succ (calls F n)
    rw [← adW_eq] at this
    exact this

theorem r_iter {b : String → List V → JM Ps V V} (add : List V → V → JM Ps V (List V)) (ha : add = fun l x => pure (l ++ [x])) (it : Nat) :
    ∀ (n : Nat) (l r : List V) (s : Ps), it < s.heap.length → s.heap.getD it [] = l → l.length < n →
    Runs (forX (adAt b) (.it it) add n r) s fun r' s' => r' = r ++ l ∧ s'.field = s.field ∧ s'.pos = s.pos := by
  subst ha
  intro n
  induction n with
  | zero => intro _ _ _ _ _ h; omega
  | succ n ih =>
    intro l r s hi hl hn
    rw [forX]
    have nx : (adAt b).next (.it it) s = match s.heap.getD it [] with
      | [] => (.ok none, s)
      | a :: l => (.ok (some a), { s with heap := s.heap.set it l }) := rfl
    cases l with
    | nil =>
      rw [hl] at nx
      exact Runs.step nx (Runs.pure ⟨by simp, rfl, rfl⟩)
    | cons a l =>
      rw [hl] at nx
      refine Runs.step nx ?_
      refine Runs.step (a := r ++ [a]) (s' := { s with heap := s.heap.set it l }) rfl ?_
      refine (ih l (r ++ [a]) _ (by simpa using hi) (by simp [List.getD_eq_getElem?_getD, hi]) (by simp at hn; omega)).mono fun r' s' ⟨e, f, p⟩ => ⟨by rw [e]; simp, f, p⟩

/-- `getaddrlist` from any position on: the rest of the field is read, and the result is a list of pairs of texts. -/
theorem r_list {F n : Nat} {s : Ps} (h : Ok F s) (hn : 20 * rem s + 6 ≤ n) : Runs (getaddrlistP F (adW F n) me) s fun v s' =>
    ∃ l, v = .list (.chain l) ∧ (∀ x ∈ l, IsPair x) ∧ s'.field = s.field ∧ s.pos ≤ s'.pos ∧ s.field.length ≤ s'.pos ∧ l.length ≤ rem s := by
  rw [adW_eq]
  have H := calls F n
  generalize below F n = b at H
  unfold getaddrlistP
  let I (l : List V) (s' : Ps) : Prop := (∀ x ∈ l, IsPair x) ∧ Fwd F s s' ∧ l.length + rem s' ≤ rem s
  refine Runs.bind (Q := fun l s' => I l s' ∧ ¬ More s') (Runs.loop I (fun _ s => rem s) ?_ F [] s ⟨(fun _ x => nomatch x), .refl h, by simp⟩ ?_)
    fun l s1 ⟨⟨hl, f, hc⟩, m⟩ => Runs.pure ⟨l, rfl, hl, f.field, f.pos, by unfold More at m; rw [f.field] at m; omega, by omega⟩
  · intro l s1 ⟨hl, f, hc⟩
    unfold listPass
    refine Runs.test (p_lt b s1) (fun m => ?_) fun m => Runs.pure ⟨⟨hl, f, hc⟩, m⟩
    refine (H.address s1 f.ok (by omega)).bind fun ad s2 ⟨a, ha, hp, g, p, hc2⟩ => ?_
    subst ha
    have p := p m
    have t : (adAt b).truth (.list (.chain a)) s2 = (.ok (decide (a ≠ [])), s2) := by cases a <;> rfl
    refine Runs.test t (fun _ => ?_) fun e => ?_
    · refine Runs.step (a := .it s2.heap.length) (s' := { s2 with heap := s2.heap ++ [(V.chain a).items] }) rfl ?_
      rw [items_chain]
      have hF := h.fuel
      have hlow := h.low
      have hs : rem s ≤ s.field.length := by unfold rem; omega
      refine (r_iter _ rfl s2.heap.length F a l _ (by simp) (by simp [List.getD_eq_getElem?_getD]) (by omega)).bind fun r s3 ⟨er, e1, e2⟩ => ?_
      subst er
      have e1 : s3.field = s2.field := e1
      have e2 : s3.pos = s2.pos := e2
      have r3 : rem s3 = rem s2 := by unfold rem; rw [e1, e2]
      refine Runs.pure ⟨⟨fun x hx => (List.mem_append.1 hx).elim (hl x) (hp x), (f.trans g).trans ⟨e1, by omega, ⟨?_, ?_, ?_⟩⟩, by rw [List.length_append]; omega⟩, by show rem s3 < rem s1; omega⟩
      · rw [e1]; exact g.ok.small
      · rw [e1]; exact g.ok.fuel
      · rw [e2]; exact g.ok.low
    · refine Runs.pure ⟨⟨fun x hx => ?_, f.trans g, by rw [List.length_append, List.length_singleton]; omega⟩, p⟩
      rcases List.mem_append.1 hx with hx | hx
      · exact hl x hx
      · rw [List.mem_singleton.1 hx]; exact ⟨[], [], rfl⟩
  · have := h.fuel; have := h.low; show rem s < F; unfold rem; omega

/-- For every text `t` that a `str` can hold, with fuel enough: `AddressList(t).addresslist` is there, without an exception, and is a list of at most `len(t)`
pairs of texts, and the position is then at the end of `t` or behind it. -/
def AddressesLaw : Prop := ∀ (t : PStr) (F n : Nat), (t.length : Int) ≤ ssizeMax → 2 * t.length + 2 ≤ F → 20 * t.length + 6 ≤ n →
  ∃ l s, addresses F n t = (.ok (.list (.chain l)), s) ∧ (∀ x ∈ l, ∃ a b, x = .tup (.chain [.str a, .str b])) ∧ l.length ≤ t.length ∧ s.field = t ∧ (t.length : Int) ≤ s.pos

theorem addressesLaw_proven : AddressesLaw := by
  intro t F n hs hF hn
  unfold addresses
  split
  · rename_i e; subst e
    exact ⟨[], _, rfl, (fun _ x => nomatch x), Nat.le_refl _, rfl, Int.le_refl _⟩
  · have r : rem { field := t } = t.length := by unfold rem; simp
    obtain ⟨v, s, e, l, hv, hl, f, _, p, c⟩ := r_list (F := F) (n := n) (s := { field := t }) ⟨hs, hF, Int.le_refl _⟩ (by rw [r]; exact hn)
    exact ⟨l, s, by rw [e, hv], hl, by rw [r] at c; exact c, f, p⟩

/-- From any place in any text, every method that reads ends without an exception (the ones that begin with a character only where there is
one), leaves the field as it is and never moves the position back. -/
def ForwardLaw : Prop := ∀ (F n : Nat) (s : Ps), (s.field.length : Int) ≤ ssizeMax → 0 ≤ s.pos → 2 * s.field.length + 2 ≤ F → 20 * s.field.length + 6 ≤ n →
  ∀ name ∈ ["gotonext", "getatom", "getphraselist", "getdomain", "getaddrspec", "getaddress"] ++
      if s.pos < s.field.length then ["getquote", "getcomment", "getdomainliteral"] ++ (if ch s = 60 then ["getrouteaddr"] else []) else [],
    ∃ v s', methods F (adW F n) name [] s = (.ok v, s') ∧ s'.field = s.field ∧ s.pos ≤ s'.pos ∧ (name ≠ "getphraselist" ∧ name ≠ "getaddress" → ∃ t, v = .str t)

theorem forwardLaw_proven : ForwardLaw := by
  intro F n s hs hp hF hn
  have H := calls F (n + 1)
  have o : Ok F s := ⟨hs, hF, hp⟩
  have r : rem s ≤ s.field.length := by unfold rem; omega
  have e : below F (n + 1) = methods F (adW F n) := rfl
  rw [e] at H
  have str {name : String} {q : V → Ps → Prop} (x : Runs (methods F (adW F n) name []) s fun v s' => IsStr v ∧ Fwd F s s' ∧ q v s') :
      ∃ v s', methods F (adW F n) name [] s = (.ok v, s') ∧ s'.field = s.field ∧ s.pos ≤ s'.pos ∧ (name ≠ "getphraselist" ∧ name ≠ "getaddress" → ∃ t, v = .str t) := by
    obtain ⟨v, s', e, hv, f, _⟩ := x
    exact ⟨v, s', e, f.field, f.pos, fun _ => hv⟩
  intro name hm
  rcases List.mem_append.1 hm with hm | hm
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    · exact str (H.next s o (by omega))
    · exact str (H.atom0 s o (by omega))
    · obtain ⟨v, s', e, l, _, f, _⟩ := H.phrase s o (by omega)
      exact ⟨v, s', e, f.field, f.pos, fun x => absurd rfl x.1⟩
    · obtain ⟨v, s', e, hv, f⟩ := H.domain s o (by omega)
      exact ⟨v, s', e, f.field, f.pos, fun _ => hv⟩
    · exact str (H.spec s o (by omega))
    · obtain ⟨v, s', e, l, _, _, f, _⟩ := H.address s o (by omega)
      exact ⟨v, s', e, f.field, f.pos, fun x => absurd rfl x.2⟩
  · split at hm
    · rename_i m
      have m : More s := m
      rcases List.mem_append.1 hm with hm | hm
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl
        · exact str (H.quote_ s o m (by omega))
        · exact str (H.comment s o m (by omega))
        · exact str (H.literal s o m (by omega))
      · split at hm
        · rename_i c
          rw [List.mem_singleton.1 hm]
          exact str (H.route s o m c (by omega))
        · exact nomatch hm
    · exact nomatch hm

end PyLean.TextLibs.Em

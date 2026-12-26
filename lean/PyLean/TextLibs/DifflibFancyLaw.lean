import PyLean.TextLibs.DifflibFancy

/-!
The proofs for `Differ._fancy_replace`, first part: the cruncher. After `set_seq2` of a line it keeps what `filled` gives, whatever
the search asks of it (`Fits`), and its caches do not show; the search takes the first highest `ratio()` (`best_pick`), since the
two other ratios are upper bounds of it (`RatioOrder`).
-/

namespace PyLean.TextLibs.Difflib

open PyLean PyLean.Binary64
open PyLean.CoreLibs.Functools.Eff (EM raise bind_run pure_run raise_run ite_run)

variable {σ γ : Type}

theorem charOps_lawful (xs : List Nat) : Lawful charOps xs where
  hash_ok x _ := ⟨x, rfl⟩
  eq_ok x _ y _ := ⟨x == y, rfl⟩
  refl x _ := by simp [charOps]
  symm x _ y _ := by simp only [charOps, Except.ok.injEq]; exact Bool.beq_comm
  trans x _ y _ z _ h h' := by simp only [charOps, Except.ok.injEq, beq_iff_eq] at *; omega
  hash_eq x _ y _ h := by simp only [charOps, Except.ok.injEq, beq_iff_eq] at *; exact h
  same_eq x _ y _ h := by simp only [charOps, Except.ok.injEq] at *; exact h

/-! ### The matcher object -/

/-- The cruncher with the attributes of `t`, holding the objects `ka` and `kb`. -/
def ofT (cj : Option (Nat → EM σ Bool)) (ka kb : Nat) (t : SMO Nat) : MObj σ Nat :=
  { isjunk := cj, autojunk := true, a := .seq ka t.a, b := .seq kb t.b, b2j := some t.b2j, bjunk := some t.bjunk,
    bpopular := some t.bpopular, matchingBlocks := some t.blocks, opcodes := some t.opcodes, fullbcount := some t.fullb }

/-- What `MObj.smo` leaves out. -/
def Norm (t : SMO Nat) : Prop :=
  t.isjunk = none ∧ t.autojunk = true ∧ t.enda = .indexError "list index out of range" ∧ t.endb = .indexError "list index out of range"

theorem ofT_smo {cj : Option (Nat → EM σ Bool)} {ka kb : Nat} {t : SMO Nat} (h : Norm t) : (ofT cj ka kb t).smo = some t := by
  obtain ⟨a, b, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10⟩ := t
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only at h1 h2 h3 h4
  subst h1 h2 h3 h4
  rfl

theorem onM_run {cj : Option (Nat → EM σ Bool)} {ka kb : Nat} {t u : SMO Nat} {r : Py γ} {f : SMO Nat → SMO Nat × Py γ} (h : Norm t)
    (hf : f t = (u, r)) (hu : u = { t with blocks := u.blocks, opcodes := u.opcodes, fullb := u.fullb }) (w : σ) :
    onM f (ofT cj ka kb t, w) = (r, (ofT cj ka kb u, w)) := by
  simp only [onM, ofT_smo h, hf]
  rw [hu]
  rfl

/-! ### What `filled` leaves -/

theorem distinct_nodup (l : Str) : (distinct charOps l).Nodup := by
  have := (distinct_ok (charOps_lawful l) l.length l rfl (fun _ h => h)).2
  exact this.imp fun h e => h (by rw [e])

theorem asked_sub (f : Nat → EM σ Bool) : ∀ (m : DictO Nat (List Nat)) (w : σ), ∀ e ∈ (asked f m w).1, e ∈ m := by
  intro m
  induction m with
  | nil => intro w e h; simp [asked] at h
  | cons x r ih =>
    intro w e h
    simp only [asked] at h
    split at h
    · simp at h
    · rcases List.mem_cons.mp h with h | h
      · subst h; simp
      · exact List.mem_cons_of_mem _ (ih _ _ h)
    · exact List.mem_cons_of_mem _ (ih _ _ h)

/-- The answers of any `isjunk` that raised nothing are those of a function, since each key is asked once. -/
theorem asked_pure (f : Nat → EM σ Bool) : ∀ (m : DictO Nat (List Nat)) (w w' : σ) (junk rest : DictO Nat (List Nat)),
    asked f m w = (junk, rest, .ok (), w') → (m.map (·.1)).Nodup →
    ∀ g : Nat → Bool, (∀ e ∈ m, g e.1 = decide (e.1 ∈ junk.map (·.1))) →
      junkO (fun x => .ok (g x)) m = (rest, keySet junk, .ok ()) := by
  intro m
  induction m with
  | nil =>
    intro w w' junk rest h _ g _
    simp only [asked, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, -, -⟩ := h
    rfl
  | cons e r ih =>
    intro w w' junk rest h hn g hg
    obtain ⟨k, hk, v⟩ := e
    simp only [List.map_cons, List.nodup_cons] at hn
    simp only [asked] at h
    split at h
    · simp at h
    · rename_i w1 _
      have hs := asked_sub f r w1
      rcases hq : asked f r w1 with ⟨j, rs, o, w2⟩
      rw [hq] at h hs
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      have h0 : g k = true := by rw [hg (k, hk, v) (by simp)]; simp
      have := ih w1 w2 j rs hq hn.2 g fun e he => by
        rw [hg e (by simp [he])]
        have : e.1 ≠ k := fun c => hn.1 (by rw [← c]; exact List.mem_map_of_mem he)
        simp [this]
      simp only [junkO, h0, this]
      rfl
    · rename_i w1 _
      have hs := asked_sub f r w1
      rcases hq : asked f r w1 with ⟨j, rs, o, w2⟩
      rw [hq] at h hs
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      have h0 : g k = false := by
        rw [hg (k, hk, v) (by simp), decide_eq_false_iff_not]
        intro c
        obtain ⟨e, he, hh⟩ := List.mem_map.mp c
        have hh : e.1 = k := hh
        exact hn.1 (by rw [← hh]; exact List.mem_map_of_mem (hs e he))
      have := ih w1 w2 j rs hq hn.2 g fun e he => hg e (by simp [he])
      simp only [junkO, h0, this]

theorem build_chars (l : Str) : buildO charOps l 0 [] = (table charOps l, .ok ()) :=
  build_table (charOps_lawful l) l.length l rfl fun _ h => h

theorem table_keys (l : Str) : ((table charOps l).map (·.1)).Nodup := by
  simp only [table, List.map_map, Function.comp_def, List.map_id']
  exact distinct_nodup l

/-- What `filled` leaves: the attributes of a new matcher whose `isjunk` is a plain function. -/
theorem filled_ok {cj : Option (Nat → EM σ Bool)} {l : Str} {s s' : σ} {T : SMO Nat} (h : filled cj l s = (.ok T, s')) :
    Norm T ∧ T.a = [] ∧ T.b = l ∧ T.blocks = none ∧ T.opcodes = none ∧ T.fullb = none ∧
    ∃ ju, ∀ x, ∃ u, makeO charOps ju x l true = .ok u ∧ { u with isjunk := none } = { T with a := x } := by
  simp only [filled, chained, build_chars] at h
  cases cj with
  | none =>
    simp only [MObj.smo, Prod.mk.injEq, Except.ok.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, none, fun x => ⟨_, by
      simp only [makeO, setSeq2O, chainBO, build_chars, junkStepO, Bool.false_eq_true, ite_false]; rfl, rfl⟩⟩
  | some f =>
    rcases hq : asked f (table charOps l) s with ⟨junk, rest, r, w⟩
    simp only [hq] at h
    cases r with
    | error e => simp at h
    | ok u =>
      simp only [MObj.smo, Prod.mk.injEq, Except.ok.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hj := asked_pure f _ _ _ _ _ hq (table_keys l) (fun k => decide (k ∈ junk.map (·.1))) fun _ _ => rfl
      refine ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, some fun k => .ok (decide (k ∈ junk.map (·.1))), fun x => ⟨_, by
        simp only [makeO, setSeq2O, chainBO, build_chars, junkStepO, hj, Bool.false_eq_true, ite_false]; rfl, rfl⟩⟩

/-- `chained` on a cruncher that holds anything as `a` does what `filled` says. -/
theorem chained_filled (cj : Option (Nat → EM σ Bool)) (l : Str) (ka kb : Nat) (a : List Nat) (b2j : Option (DictO Nat (List Nat)))
    (bj bp : Option (SetO Nat)) (s : σ) :
    let m : MObj σ Nat :=
      { isjunk := cj, autojunk := true, a := .seq ka a, b := .seq kb l, b2j := b2j, bjunk := bj, bpopular := bp,
        matchingBlocks := some none, opcodes := some none, fullbcount := some none }
    (∀ e s', filled cj l s = (.error e, s') → ∃ m', chained charOps l m s = (.error e, (m', s'))) ∧
    ∀ T s', filled cj l s = (.ok T, s') → chained charOps l m s = (.ok (), (ofT cj ka kb { T with a }, s')) := by
  simp only [filled, chained, build_chars]
  cases cj with
  | none =>
    simp only [MObj.smo, Prod.mk.injEq, Except.ok.injEq]
    refine ⟨fun e s' h => by simp at h, fun T s' h => ?_⟩
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨trivial, rfl, rfl⟩
  | some f =>
    rcases hq : asked f (table charOps l) s with ⟨junk, rest, r, w⟩
    simp only [hq]
    cases r with
    | error e =>
      simp only [Prod.mk.injEq, Except.error.injEq]
      refine ⟨fun e s' h => ?_, fun T s' h => by simp at h⟩
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨_, rfl, rfl, rfl⟩
    | ok u =>
      simp only [MObj.smo, Prod.mk.injEq, Except.ok.injEq]
      refine ⟨fun e s' h => by simp at h, fun T s' h => ?_⟩
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨trivial, rfl, rfl⟩

/-! ### The three ratios -/

theorem getBlocks_shape {o : Ops Nat} {s s' : SMO Nat} {l : List T} (h : getBlocksO o s = .ok (s', l)) :
    s' = { s with blocks := some l } := by
  have := blocks_val2 o s l (by simp only [blocksM, h])
  rw [h] at this
  simpa using this

theorem ratioM_pair (o : Ops Nat) (s : SMO Nat) : ratioM o s = match ratioPairO o s with
    | .error e => (s, .error e)
    | .ok (s', m, l) => (s', calcRatioPy (m : Nat) (l : Nat)) := by
  simp only [ratioM, ratioPairO]
  cases getBlocksO o s with
  | error e => rfl
  | ok p => rfl

theorem quickM_snd (o : Ops Nat) (s : SMO Nat) : (quickM o s).2 = match (quickPairO o s).2 with
    | .error e => .error e
    | .ok (m, l) => calcRatioPy (m : Nat) (l : Nat) := by
  simp only [quickM]
  rcases quickPairO o s with ⟨s1, r1⟩
  cases r1 <;> rfl

/-- The three ratios of a line against the line of `T`, in order. -/
def Rated (T : SMO Nat) (x : Str) (r : F64) : Prop :=
  ∃ q w, (ratioM charOps (fresh T x)).2 = .ok r ∧ (quickM charOps (fresh T x)).2 = .ok q ∧ (realQuickM (fresh T x)).2 = .ok w ∧
    r.isFinite = true ∧ q.isFinite = true ∧ w.isFinite = true ∧ r.toRat ≤ q.toRat ∧ q.toRat ≤ w.toRat

theorem ratio_congr {s t : SMO Nat} (h : Core s t) (h1 : s.blocks = none) (h2 : t.blocks = none) :
    (ratioM charOps s).2 = (ratioM charOps t).2 := by
  have := getBlocks_congr_none charOps h h1 h2
  cases ht : getBlocksO charOps t with
  | error e => simp only [ratioM, this, ht]
  | ok p =>
    obtain ⟨t', l⟩ := p
    obtain ⟨e1, e2⟩ := getBlocksO_fields charOps _ _ _ ht
    simp only [ratioM, this, ht, e1, e2, h.1, h.2.1]

theorem opcodes_congr {s t : SMO Nat} (h : Core s t) (h1 : s.blocks = none) (h2 : t.blocks = none) (h3 : s.opcodes = none)
    (h4 : t.opcodes = none) : (getOpcodesO charOps s).2 = (getOpcodesO charOps t).2 := by
  have := getBlocks_congr_none charOps (s := { s with opcodes := some [] }) (t := { t with opcodes := some [] }) h h1 h2
  simp only [getOpcodesO, h3, h4, this]
  cases getBlocksO charOps { t with opcodes := some [] } with
  | error e => rfl
  | ok p => rfl

theorem fresh_eq {T : SMO Nat} (h1 : T.blocks = none) (h2 : T.opcodes = none) (x : Str) : fresh T x = { T with a := x } := by
  simp only [fresh, setSeq1O, Bool.false_eq_true, ite_false, ← h1, ← h2]

theorem core_ju (u : SMO Nat) : Core u { u with isjunk := none } := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem rated_of {cj : Option (Nat → EM σ Bool)} {l : Str} {s s' : σ} {T : SMO Nat} (h : filled cj l s = (.ok T, s'))
    (hl : l.length < 2 ^ 52) (x : Str) (hx : x.length < 2 ^ 52) : ∃ r, Rated T x r := by
  obtain ⟨_, _, _, h1, h2, h3, ju, hu⟩ := filled_ok h
  obtain ⟨u, hu, he⟩ := hu x
  obtain ⟨r, q, w, e1, e2, e3, f1, f2, f3, _, o1, o2, _⟩ := ratioOrder_proven Nat charOps ju x l true u (charOps_lawful _) hu (by omega)
  have hb : u.blocks = none := (makeO_ab charOps ju x l true u hu).2.2
  refine ⟨r, q, w, ?_, ?_, ?_, f1, f2, f3, o1, o2⟩
  · rw [fresh_eq h1 h2, ← he, ← e1]
    exact (ratio_congr (core_ju u) hb hb).symm
  · rw [fresh_eq h1 h2, ← he, ← e2, quickM_snd, quickM_snd, quickPair_snd, quickPair_snd]; rfl
  · rw [fresh_eq h1 h2, ← he]; exact congrArg (·.2) e3

theorem opcodes_of {cj : Option (Nat → EM σ Bool)} {l : Str} {s s' : σ} {T : SMO Nat} (h : filled cj l s = (.ok T, s')) (x : Str) :
    ∃ ops, (getOpcodesO charOps (fresh T x)).2 = .ok ops := by
  obtain ⟨_, _, _, h1, h2, h3, ju, hu⟩ := filled_ok h
  obtain ⟨u, hu, he⟩ := hu x
  obtain ⟨u', ops, e, _⟩ := opcodesLawO_proven Nat charOps ju x l true u (charOps_lawful _) hu
  have hb : u.blocks = none := (makeO_ab charOps ju x l true u hu).2.2
  have ho : u.opcodes = none := by
    have := congrArg (·.opcodes) he
    exact this.trans h2
  refine ⟨ops, ?_⟩
  rw [fresh_eq h1 h2, ← he, ← opcodes_congr (core_ju u) hb hb ho ho, e]

/-! ### The invariant -/

/-- `t` is the cruncher that `filled` left as `T`, after any calls with other lines for `a`; it holds the object `ka` as `a`. -/
def Fits (text : Nat → Str) (T t : SMO Nat) (ka : Nat) : Prop :=
  Norm t ∧ LInv charOps T t ∧ (t.opcodes = none ∨ ∃ ops, t.opcodes = some ops ∧ (getOpcodesO charOps (fresh T t.a)).2 = .ok ops) ∧
    (ka = 0 ∧ t.a = [] ∨ ∃ x, ka = x + 1 ∧ t.a = text x)

variable {text : Nat → Str} {T : SMO Nat}

theorem fits_seq1 {t : SMO Nat} {ka kb : Nat} (h : Fits text T t ka) (cj : Option (Nat → EM σ Bool)) (x : Nat) :
    ∃ t', Fits text T t' (x + 1) ∧ t'.a = text x ∧ t'.b = t.b ∧
      ∀ w, setSeq1M (lineV text x) (ofT cj ka kb t, w) = (.ok (), (ofT cj (x + 1) kb t', w)) := by
  obtain ⟨hn, hl, ho, ha⟩ := h
  by_cases hk : x + 1 = ka
  · subst hk
    have hx : t.a = text x := by
      rcases ha with ⟨h, _⟩ | ⟨y, h, h'⟩
      · omega
      · have : x = y := by omega
        rw [this, h']
    refine ⟨t, ⟨hn, hl, ho, .inr ⟨x, rfl, hx⟩⟩, hx, rfl, fun w => ?_⟩
    rw [setSeq1M_run]
    simp only [lineV, ofT, SeqV.is, beq_self_eq_true, ite_true]
  · obtain ⟨l1, l2⟩ := linv_seq1 charOps hl (text x) false (by simp)
    refine ⟨setSeq1O t (text x) false, ⟨hn, l1, .inl rfl, .inr ⟨x, rfl, l2⟩⟩, l2, rfl, fun w => ?_⟩
    rw [setSeq1M_run]
    simp only [lineV, ofT, SeqV.is, beq_eq_false_iff_ne.mpr hk, Bool.false_eq_true, ite_false]
    rfl

theorem fits_real {t : SMO Nat} {ka : Nat} (h : Fits text T t ka) : realQuickM t = (t, (realQuickM (fresh T t.a)).2) := by
  have : t.b = (fresh T t.a).b := h.2.1.1.2.1
  simp only [realQuickM, this]
  rfl

theorem fits_quick {t : SMO Nat} {ka : Nat} (h : Fits text T t ka) {q : F64} (hq : (quickM charOps (fresh T t.a)).2 = .ok q) :
    ∃ t', Fits text T t' ka ∧ t'.a = t.a ∧ t'.b = t.b ∧ quickM charOps t = (t', .ok q) ∧
      t' = { t with blocks := t'.blocks, opcodes := t'.opcodes, fullb := t'.fullb } := by
  obtain ⟨hn, hl, ho, ha⟩ := h
  have e := linv_quick_eq charOps hl
  have hv : (quickM charOps t).2 = .ok q := by
    rw [← hq]
    simp only [quickM]
    revert e
    rcases quickPairO charOps t with ⟨s1, r1⟩
    rcases quickPairO charOps (fresh T t.a) with ⟨s2, r2⟩
    intro e
    simp only at e
    subst e
    cases r1 <;> rfl
  cases hp : (quickPairO charOps t).2 with
  | error e =>
    have : (quickM charOps t).2 = .error e := by
      simp only [quickM]
      revert hp
      rcases quickPairO charOps t with ⟨s1, r1⟩
      intro hp; simp only at hp; subst hp; rfl
    rw [hv] at this
    cases this
  | ok p =>
    obtain ⟨l1, l2⟩ := linv_quick_inv charOps hl p hp
    have hf := quickPair_fst charOps t
    have h1 : (quickM charOps t).1 = (quickPairO charOps t).1 := by
      simp only [quickM]
      rcases quickPairO charOps t with ⟨s1, r1⟩
      cases r1 <;> rfl
    refine ⟨(quickPairO charOps t).1, ⟨?_, l1, ?_, ?_⟩, l2, by rw [hf], Prod.ext h1 hv, by rw [hf]⟩
    · rw [hf]; exact hn
    · rw [hf]; exact ho
    · rw [hf]; exact ha

theorem fits_ratio {t : SMO Nat} {ka : Nat} (h : Fits text T t ka) {r : F64} (hr : (ratioM charOps (fresh T t.a)).2 = .ok r) :
    ∃ t', Fits text T t' ka ∧ t'.a = t.a ∧ t'.b = t.b ∧ ratioM charOps t = (t', .ok r) ∧
      t' = { t with blocks := t'.blocks, opcodes := t'.opcodes, fullb := t'.fullb } := by
  obtain ⟨hn, hl, ho, ha⟩ := h
  have H := linv_ratio charOps hl
  rw [ratioM_pair] at hr
  cases hp : ratioPairO charOps (fresh T t.a) with
  | error e => rw [hp] at hr; cases hr
  | ok p =>
    obtain ⟨f', m, l⟩ := p
    rw [hp] at hr
    obtain ⟨t', e, l1, l2⟩ := H.2 f' m l hp
    have hs : t' = { t with blocks := t'.blocks } := by
      simp only [ratioPairO] at e
      cases hb : getBlocksO charOps t with
      | error e' => rw [hb] at e; cases e
      | ok q =>
        obtain ⟨u, bl⟩ := q
        rw [hb] at e
        simp only [Except.ok.injEq, Prod.mk.injEq] at e
        rw [← e.1, getBlocks_shape hb]
    refine ⟨t', ⟨?_, l1, ?_, ?_⟩, l2, by rw [hs], by rw [ratioM_pair, e]; exact Prod.ext rfl hr, by rw [hs]⟩
    · rw [hs]; exact hn
    · rw [hs]; exact ho
    · rw [hs]; exact ha

theorem fits_opcodes {t : SMO Nat} {ka : Nat} (h : Fits text T t ka) {ops : List Op}
    (hr : (getOpcodesO charOps (fresh T t.a)).2 = .ok ops) :
    ∃ t', Fits text T t' ka ∧ t'.a = t.a ∧ t'.b = t.b ∧ getOpcodesO charOps t = (t', .ok ops) ∧
      t' = { t with blocks := t'.blocks, opcodes := t'.opcodes, fullb := t'.fullb } := by
  obtain ⟨hn, hl, ho, ha⟩ := h
  rcases ho with ho | ⟨ops', ho, hv⟩
  · -- The blocks: those of the new matcher, cached or not.
    have hg := getBlocks_opcodes charOps (fresh T t.a) (some [])
    have hr' := hr
    simp only [getOpcodesO, show (fresh T t.a).opcodes = none from rfl, hg] at hr'
    cases hf : getBlocksO charOps (fresh T t.a) with
    | error e => rw [hf] at hr'; cases hr'
    | ok p =>
      obtain ⟨st, bl⟩ := p
      rw [hf] at hr'
      simp only [Except.ok.injEq] at hr'
      obtain ⟨hcore, hc, hB⟩ := hl
      have ht : getBlocksO charOps t = .ok ({ t with blocks := some bl }, bl) := by
        rcases hB with hB | ⟨bl', st', hB, hB'⟩
        · rw [getBlocks_congr_none charOps hcore hB rfl, hf]
        · rw [hf] at hB'
          simp only [Except.ok.injEq, Prod.mk.injEq] at hB'
          obtain ⟨-, rfl⟩ := hB'
          have : { t with blocks := some bl } = t := by rw [← hB]
          rw [this]
          simp only [getBlocksO, hB]
      have hg' := getBlocks_opcodes charOps t (some [])
      rw [ht] at hg'
      refine ⟨{ t with blocks := some bl, opcodes := some ops }, ⟨hn, ⟨hcore, hc, .inr ⟨bl, st, rfl, hf⟩⟩, .inr ⟨ops, rfl, hr⟩, ha⟩,
        rfl, rfl, ?_, rfl⟩
      simp only [getOpcodesO, ho, hg', hr']
  · rw [hv] at hr
    simp only [Except.ok.injEq] at hr
    subst hr
    exact ⟨t, ⟨hn, hl, .inr ⟨ops', ho, hv⟩, ha⟩, rfl, rfl, by simp only [getOpcodesO, ho], rfl⟩

/-! ### The search of one line -/

/-- The first of the highest ratios above `best`, as the loop finds it. -/
def pickF (rt : Nat → F64) : List Nat → Option Nat → F64 → Option Nat
  | [], besti, _ => besti
  | i :: r, besti, best => if F64.lt best (rt i) then pickF rt r (some i) (rt i) else pickF rt r besti best

/-- The test of one line: the two upper bounds only save work. -/
theorem one_line {cj : Option (Nat → EM σ Bool)} {kb ka : Nat} {t : SMO Nat} (h : Fits text T t ka) {r best : F64}
    (hr : Rated T t.a r) (hb : best.isFinite = true) (K1 : EM (MSt σ Nat) γ) (K2 : F64 → EM (MSt σ Nat) γ) (s : σ) :
    ∃ t', Fits text T t' ka ∧ t'.b = t.b ∧
      (do
        let w ← onM realQuickM
        let skip ← if F64.le w best then pure true else do
          let q ← onM (quickM charOps)
          pure (F64.le q best)
        if skip then K1 else do
          let ratio ← onM (ratioM charOps)
          if F64.gt ratio best then K2 ratio else K1 : EM (MSt σ Nat) γ) (ofT cj ka kb t, s) =
        if F64.lt best r then K2 r (ofT cj ka kb t', s) else K1 (ofT cj ka kb t', s) := by
  obtain ⟨q, w, e1, e2, e3, f1, f2, f3, o1, o2⟩ := hr
  have hw := onM_run (cj := cj) (ka := ka) (kb := kb) h.1 ((fits_real h).trans (by rw [e3])) rfl s
  have g1 : F64.lt best r = decide (best.toRat < r.toRat) := lt_of_finite hb f1
  simp only [bind_run, hw, le_of_finite f3 hb]
  by_cases c1 : w.toRat ≤ best.toRat
  · refine ⟨t, h, rfl, ?_⟩
    have : ¬best.toRat < r.toRat := by grind
    simp only [c1, decide_true, ite_true, bind_run, pure_run, g1, this, decide_false, Bool.false_eq_true, ite_false]
  · obtain ⟨t1, h1, a1, b1, m1, u1⟩ := fits_quick h e2
    have hq := onM_run (cj := cj) (ka := ka) (kb := kb) h.1 m1 u1 s
    simp only [c1, decide_false, Bool.false_eq_true, ite_false, bind_run, hq, pure_run, le_of_finite f2 hb]
    by_cases c2 : q.toRat ≤ best.toRat
    · refine ⟨t1, h1, b1, ?_⟩
      have : ¬best.toRat < r.toRat := by grind
      simp only [c2, decide_true, ite_true, g1, this, decide_false, Bool.false_eq_true, ite_false]
    · obtain ⟨t2, h2, _, b2, m2, u2⟩ := fits_ratio h1 (a1.symm ▸ e1)
      have hr := onM_run (cj := cj) (ka := ka) (kb := kb) h1.1 m2 u2 s
      refine ⟨t2, h2, b2.trans b1, ?_⟩
      simp only [c2, decide_false, Bool.false_eq_true, ite_false, bind_run, hr]
      change (if F64.lt best r = true then K2 r else K1) _ = _
      split <;> rfl

/-- `rt` gives the ratios of the lines of `a`. -/
def Rates (text : Nat → Str) (T : SMO Nat) (a : List Nat) (rt : Nat → F64) : Prop :=
  ∀ i x, a[i]? = some x → Rated T (text x) (rt i)

theorem seek_scan {cj : Option (Nat → EM σ Bool)} {kb : Nat} {a : List Nat} {rt : Nat → F64} (hR : Rates text T a rt) (s : σ) :
    ∀ (is : List Nat) (besti : Option Nat) (best : F64) (t : SMO Nat) (ka : Nat), Fits text T t ka → best.isFinite = true →
    ((∀ i ∈ is, i < a.length) → ∃ t' ka', Fits text T t' ka' ∧ t'.b = t.b ∧
      scanM text a is besti best (ofT cj ka kb t, s) = (.ok (pickF rt is besti best), (ofT cj ka' kb t', s))) ∧
    ((∃ i ∈ is, a.length ≤ i) → ∃ m', scanM text a is besti best (ofT cj ka kb t, s) =
      (.error (.indexError "list index out of range"), (m', s))) := by
  intro is
  induction is with
  | nil => intro besti best t ka h _; exact ⟨fun _ => ⟨t, ka, h, rfl, rfl⟩, fun ⟨i, hi, _⟩ => by simp at hi⟩
  | cons i r ih =>
    intro besti best t ka h hb
    cases hx : a[i]? with
    | none =>
      have hi : a.length ≤ i := List.getElem?_eq_none_iff.mp hx
      refine ⟨fun h => absurd (h i (by simp)) (by omega), fun _ => ⟨ofT cj ka kb t, ?_⟩⟩
      simp only [scanM, hx]; rfl
    | some x =>
      have hi : i < a.length := (List.getElem?_eq_some_iff.mp hx).1
      obtain ⟨t1, h1, a1, b1, e1⟩ := fits_seq1 (kb := kb) h cj x
      have hr : Rated T t1.a (rt i) := a1.symm ▸ hR i x hx
      obtain ⟨t2, h2, b2, e2⟩ := one_line (cj := cj) (kb := kb) h1 hr hb (scanM text a r besti best) (fun ratio => scanM text a r (some i) ratio) s
      have e3 : scanM text a (i :: r) besti best (ofT cj ka kb t, s) = if F64.lt best (rt i) then
          scanM text a r (some i) (rt i) (ofT cj (x + 1) kb t2, s) else scanM text a r besti best (ofT cj (x + 1) kb t2, s) := by
        rw [← e2]
        simp only [scanM, hx]
        rw [bind_run, e1 s]
      have hf : (rt i).isFinite = true := by obtain ⟨_, _, _, _, _, f, _⟩ := hr; exact f
      have tail : ∀ {P : Prop}, (∃ j ∈ i :: r, a.length ≤ j) → ((∃ j ∈ r, a.length ≤ j) → P) → P := fun ⟨j, hj, hl⟩ k => by
        rcases List.mem_cons.mp hj with c | c
        · omega
        · exact k ⟨j, c, hl⟩
      rw [e3]
      cases hc : F64.lt best (rt i) with
      | true =>
        obtain ⟨g1, g2⟩ := ih (some i) (rt i) t2 (x + 1) h2 hf
        simp only [pickF, hc, ite_true]
        refine ⟨fun h => ?_, fun h => tail h g2⟩
        obtain ⟨t', ka', q1, q2, q3⟩ := g1 fun j hj => h j (by simp [hj])
        exact ⟨t', ka', q1, q2.trans (b2.trans b1), q3⟩
      | false =>
        obtain ⟨g1, g2⟩ := ih besti best t2 (x + 1) h2 hb
        simp only [pickF, hc, Bool.false_eq_true, ite_false]
        refine ⟨fun h => ?_, fun h => tail h g2⟩
        obtain ⟨t', ka', q1, q2, q3⟩ := g1 fun j hj => h j (by simp [hj])
        exact ⟨t', ka', q1, q2.trans (b2.trans b1), q3⟩

/-! ### The first highest ratio -/

theorem pick_none {rt : Nat → F64} : ∀ (is : List Nat) (besti : Option Nat) (best : F64), (∀ i ∈ is, F64.lt best (rt i) = false) →
    pickF rt is besti best = besti := by
  intro is
  induction is with
  | nil => intro besti best _; rfl
  | cons i r ih =>
    intro besti best h
    simp only [pickF, h i (by simp), Bool.false_eq_true, ite_false]
    exact ih besti best fun j hj => h j (by simp [hj])

theorem pick_mem {rt : Nat → F64} : ∀ (is : List Nat) (besti : Option Nat) (best : F64) (i : Nat), pickF rt is besti best = some i →
    besti = some i ∨ i ∈ is := by
  intro is
  induction is with
  | nil => intro besti best i h; exact .inl h
  | cons j r ih =>
    intro besti best i h
    simp only [pickF] at h
    split at h
    · rcases ih _ _ _ h with h | h
      · simp only [Option.some.injEq] at h; subst h; exact .inr (by simp)
      · exact .inr (by simp [h])
    · rcases ih _ _ _ h with h | h
      · exact .inl h
      · exact .inr (by simp [h])

/-- `i` is the first highest of `is`, and above `best`. -/
def BestAt (rt : Nat → F64) (is : List Nat) (best : F64) (i : Nat) : Prop :=
  ∃ pre post, is = pre ++ i :: post ∧ F64.lt best (rt i) = true ∧ (∀ j ∈ pre, F64.lt (rt j) (rt i) = true) ∧ ∀ j ∈ post, F64.le (rt j) (rt i) = true

theorem best_pick {rt : Nat → F64} (hf : ∀ i, (rt i).isFinite = true) {i : Nat} {is : List Nat} {best : F64} (hb : best.isFinite = true)
    (besti : Option Nat) (h : BestAt rt is best i) : pickF rt is besti best = some i := by
  obtain ⟨pre, post, rfl, h1, h2, h3⟩ := h
  induction pre generalizing best besti with
  | nil =>
    simp only [List.nil_append, pickF, h1, ite_true]
    refine pick_none _ _ _ fun j hj => ?_
    have := h3 j hj
    rw [le_of_finite (hf _) (hf _), decide_eq_true_iff] at this
    rw [lt_of_finite (hf _) (hf _), decide_eq_false_iff_not]
    exact Rat.not_lt.mpr this
  | cons p r ih =>
    simp only [List.cons_append, pickF]
    cases F64.lt best (rt p) with
    | true => exact ih (hf p) _ (h2 p (by simp)) (fun j hj => h2 j (by simp [hj]))
    | false => exact ih hb _ h1 (fun j hj => h2 j (by simp [hj]))

theorem best_exists {rt : Nat → F64} (hf : ∀ i, (rt i).isFinite = true) : ∀ (is : List Nat) (best : F64), best.isFinite = true →
    (∀ i ∈ is, F64.lt best (rt i) = false) ∨ ∃ i, BestAt rt is best i := by
  intro is
  induction is with
  | nil => intro best _; exact .inl (by simp)
  | cons p r ih =>
    intro best hb
    cases hc : F64.lt best (rt p) with
    | true =>
      rcases ih (rt p) (hf p) with h | ⟨i, pre, post, h, h1, h2, h3⟩
      · refine .inr ⟨p, [], r, rfl, hc, by simp, fun j hj => ?_⟩
        have := h j hj
        rw [lt_of_finite (hf _) (hf _), decide_eq_false_iff_not] at this
        rw [le_of_finite (hf _) (hf _), decide_eq_true_iff]
        exact Rat.not_lt.mp this
      · refine .inr ⟨i, p :: pre, post, by rw [h]; rfl, ?_, ?_, h3⟩
        · rw [lt_of_finite (hf _) (hf _), decide_eq_true_iff] at h1
          rw [lt_of_finite hb (hf _), decide_eq_true_iff] at hc ⊢
          grind
        · intro j hj
          rcases List.mem_cons.mp hj with c | c
          · subst c; exact h1
          · exact h2 j c
    | false =>
      rcases ih best hb with h | ⟨i, pre, post, h, h1, h2, h3⟩
      · refine .inl fun j hj => ?_
        rcases List.mem_cons.mp hj with c | c
        · subst c; exact hc
        · exact h j c
      · refine .inr ⟨i, p :: pre, post, by rw [h]; rfl, h1, ?_, h3⟩
        intro j hj
        rcases List.mem_cons.mp hj with c | c
        · subst c
          rw [lt_of_finite hb (hf _), decide_eq_true_iff] at h1
          rw [lt_of_finite hb (hf _), decide_eq_false_iff_not] at hc
          rw [lt_of_finite (hf _) (hf _), decide_eq_true_iff]
          grind
        · exact h2 j c

/-- The same by index, in a window. -/
theorem best_window {rt : Nat → F64} {lo hi : Nat} {best : F64} {i : Nat} : BestAt rt (List.range' lo (hi - lo)) best i ↔
    lo ≤ i ∧ i < hi ∧ F64.lt best (rt i) = true ∧
      ∀ j, lo ≤ j → j < hi → F64.le (rt j) (rt i) = true ∧ (j < i → F64.lt (rt j) (rt i) = true) := by
  constructor
  · rintro ⟨pre, post, h, h1, h2, h3⟩
    have hl := congrArg List.length h
    simp only [List.length_range', List.length_append, List.length_cons] at hl
    have hg : ∀ k, k < hi - lo → (pre ++ i :: post)[k]? = some (lo + k) := fun k hk => by
      rw [← h, List.getElem?_range' hk]; simp
    have hi' : i = lo + pre.length := by
      have := hg pre.length (by omega)
      simpa using this
    have hle : ∀ j, F64.lt (rt j) (rt i) = true → F64.le (rt j) (rt i) = true := fun j hj => by simp [F64.le, hj]
    refine ⟨by omega, by omega, h1, fun j hj hj' => ?_⟩
    have hj2 := hg (j - lo) (by omega)
    rw [show lo + (j - lo) = j by omega] at hj2
    by_cases c : j < i
    · have : j ∈ pre := by
        rw [List.getElem?_append_left (by omega)] at hj2
        exact List.mem_of_getElem? hj2
      exact ⟨hle j (h2 j this), fun _ => h2 j this⟩
    · refine ⟨?_, fun h => absurd h c⟩
      rw [List.getElem?_append_right (by omega)] at hj2
      rcases List.mem_cons.mp (List.mem_of_getElem? hj2) with c | c
      · subst c
        by_cases hp : j = lo + pre.length
        · simp only [show j - lo - pre.length = 0 by omega, List.getElem?_cons_zero] at hj2
          simp only [F64.lt, F64.le, F64.eq] at h1 ⊢
          revert h1
          cases hn : (rt j).isNaN <;> simp
        · exact absurd hi' hp
      · exact h3 j c
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨List.range' lo (i - lo), List.range' (i + 1) (hi - i - 1), ?_, h3, fun j hj => ?_, fun j hj => ?_⟩
    · have e1 : hi - lo = (i - lo) + ((hi - i - 1) + 1) := by omega
      rw [e1, ← List.range'_append, List.range'_succ]
      simp only [Nat.one_mul, show lo + (i - lo) = i by omega]
    · have := List.mem_range'_1.mp hj
      exact (h4 j (by omega) (by omega)).2 (by omega)
    · have := List.mem_range'_1.mp hj
      exact (h4 j (by omega) (by omega)).1

end PyLean.TextLibs.Difflib

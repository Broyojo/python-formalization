import PyLean.TextLibs.DifflibFancyLaw

/-!
The proofs for `Differ._fancy_replace`, second part: the generator. `fancyBody_proven` is its statement, `fancy_unique` says that
no other generator satisfies it, and `CompareText` and `NdiffText` are `compare` and `ndiff` on `str` lines with it.
-/

namespace PyLean.TextLibs.Difflib

open PyLean PyLean.Binary64
open PyLean.CoreLibs.Functools.Eff (EM raise bind_run pure_run raise_run ite_run)

variable {σ γ : Type} {text : Nat → Str} {T : SMO Nat}

/-! ### `g; h` by what `next()` gives -/

theorem next_append {β : Type} (g h : Prog σ β) : ∀ s : σ, (g ++ h).next s = match g.next s with
    | ((.ok none, s'), _) => h.next s'
    | ((.ok (some x), s'), k) => ((.ok (some x), s'), k ++ h)
    | ((.error e, s'), _) => ((.error e, s'), .done) := by
  induction g with
  | done => intro s; rfl
  | fail e => intro s; rfl
  | yield x k _ => intro s; rfl
  | run w k ih => intro s; exact ih s (w s)

theorem next_end {β : Type} (g : Prog σ β) : ∀ s : σ, (∀ x, (g.next s).1.1 ≠ .ok (some x)) → (g.next s).2 = .done := by
  induction g with
  | done => intro s _; rfl
  | fail e => intro s _; rfl
  | yield x k _ => intro s h; exact absurd rfl (h x)
  | run w k ih => intro s h; exact ih s (w s) h

theorem append_congr {β : Type} : ∀ (n : Nat) (g g' h h' : Prog σ β) (s : σ), (∀ m, g.runs m s = g'.runs m s) →
    (∀ m s, h.runs m s = h'.runs m s) → (g ++ h).runs n s = (g' ++ h').runs n s := by
  intro n
  induction n with
  | zero => intro g g' h h' s _ _; rfl
  | succ n ih =>
    intro g g' h h' s hg hh
    have h1 : (g.next s).1 = (g'.next s).1 := by
      have := hg 1
      simp only [Prog.runs, List.cons.injEq] at this
      exact this.1
    have h2 : ∀ m, (g.next s).2.runs m (g.next s).1.2 = (g'.next s).2.runs m (g.next s).1.2 := fun m => by
      have := hg (m + 1)
      simp only [Prog.runs, List.cons.injEq] at this
      rw [this.2, h1]
    simp only [Prog.runs, next_append]
    rcases e1 : g.next s with ⟨⟨r, s1⟩, k⟩
    rcases e2 : g'.next s with ⟨⟨r', s1'⟩, k'⟩
    rw [e1, e2] at h1 h2
    simp only [Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    cases r with
    | error e => rfl
    | ok x =>
      cases x with
      | none =>
        have := hh (n + 1) s1
        simpa only [Prog.runs] using this
      | some x =>
        simp only
        rw [ih k k' h h' s1 h2 hh]

theorem after_congr {β : Type} (g : Prog σ β) {h h' : Prog σ β} (H : ∀ m s, h.runs m s = h'.runs m s) (n : Nat) (s : σ) :
    (g ++ h).runs n s = (g ++ h').runs n s := append_congr n g g h h' s (fun _ => rfl) H

theorem each_runs {β δ : Type} {f f' : δ → Prog σ β} : ∀ (l : List δ), (∀ x ∈ l, ∀ n s, (f x).runs n s = (f' x).runs n s) → ∀ n s,
    (Prog.each l f).runs n s = (Prog.each l f').runs n s := by
  intro l
  induction l with
  | nil => intro _ n s; rfl
  | cons x r ih =>
    intro h n s
    rw [each_cons, each_cons]
    exact append_congr n _ _ _ _ s (fun m => h x (by simp) m s) (ih fun y hy => h y (by simp [hy]))

/-! ### The lines -/

theorem helper_lines (str : Nat → EM σ Str) (a b : List Nat) (i i' j j' : Nat) :
    helperM str a i i' b j j' = Prog.each (swapped a b i i' j j') (lineM str) := by
  have e : ∀ (t : Nat) (x : List Nat) (lo hi : Nat), hi ≤ lo → tagged t x lo hi = [] := fun t x lo hi h => by
    simp [tagged, show hi - lo = 0 by omega]
  by_cases h1 : i < i' <;> by_cases h2 : j < j'
  · by_cases h3 : j' - j < i' - i <;> simp only [helperM, plainM, swapped, h1, h2, h3, and_self, and_false, ite_true, ite_false, dumpM_eq, ← Prog.each_append]
  · simp only [helperM, swapped, h1, h2, false_and, and_false, ite_true, ite_false, dumpM_eq, e 43 b j j' (by omega), List.append_nil]
  · have h3 : ¬(j' - j < i' - i) := by omega
    simp only [helperM, swapped, h1, h2, h3, and_false, ite_true, ite_false, dumpM_eq, e 45 a i i' (by omega), List.nil_append]
  · simp only [helperM, swapped, h1, h2, false_and, ite_false, e 43 b j j' (by omega), e 45 a i i' (by omega), List.append_nil]
    rfl

theorem marks_eq : ∀ (ops : List Op) (t : Str × Str), ops.foldl tagStep t = (t.1 ++ marksA ops, t.2 ++ marksB ops) := by
  intro ops
  induction ops with
  | nil => intro t; simp [marksA, marksB, marks]
  | cons x r ih =>
    intro t
    obtain ⟨g, i1, i2, j1, j2⟩ := x
    rw [List.foldl_cons, ih]
    cases g <;> simp [tagStep, marksA, marksB, marks]

/-! ### The search -/

/-- The cruncher `m` holds `held` as `b`. -/
def Holds (cj : Option (Nat → EM σ Bool)) (text : Nat → Str) : Option (Nat × SMO Nat) → MObj σ Nat → Prop
  | none, m => ∃ t, m = ofT cj 0 0 t ∧ t.a = []
  | some (y, T), m => ∃ t ka, m = ofT cj ka (y + 1) t ∧ Fits text T t ka

/-- What is held came out of `filled`. -/
def Real (cj : Option (Nat → EM σ Bool)) (text : Nat → Str) (held : Option (Nat × SMO Nat)) : Prop :=
  ∀ y t, held = some (y, t) → ∃ s0 s1, filled cj (text y) s0 = (.ok t, s1)

/-- The cruncher with nothing else done to it. -/
def mk (cj : Option (Nat → EM σ Bool)) : Option (Nat × SMO Nat) → MObj σ Nat
  | none => ofT cj 0 0 { a := [], b := [] }
  | some (y, T) => ofT cj 0 (y + 1) T

theorem fits_new {cj : Option (Nat → EM σ Bool)} {l : Str} {s0 s1 : σ} (h : filled cj l s0 = (.ok T, s1)) (ka : Nat) (a : List Nat)
    (ha : ka = 0 ∧ a = [] ∨ ∃ x, ka = x + 1 ∧ a = text x) : Fits text T { T with a } ka := by
  obtain ⟨hn, _, _, h1, h2, h3, _⟩ := filled_ok h
  exact ⟨hn, ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, .inl h1⟩, .inl h2, ha⟩

theorem holds_mk {cj : Option (Nat → EM σ Bool)} {held : Option (Nat × SMO Nat)} (h : Real cj text held) : Holds cj text held (mk cj held) := by
  cases held with
  | none => exact ⟨_, rfl, rfl⟩
  | some p =>
    obtain ⟨y, T⟩ := p
    obtain ⟨s0, s1, hf⟩ := h y T rfl
    have := fits_new (text := text) hf 0 [] (.inl ⟨rfl, rfl⟩)
    have ha : { T with a := [] } = T := by rw [← (filled_ok hf).2.1]
    rw [ha] at this
    exact ⟨T, 0, rfl, this⟩

theorem real_loaded {cj : Option (Nat → EM σ Bool)} {held : Option (Nat × SMO Nat)} (h : Real cj text held) {y : Nat} {s s' : σ}
    (hl : loaded cj text held y s = (.ok T, s')) : Real cj text (some (y, T)) := by
  intro y' t e
  simp only [Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  cases held with
  | none => exact ⟨s, s', hl⟩
  | some p =>
    obtain ⟨y0, T0⟩ := p
    simp only [loaded] at hl
    split at hl
    · rename_i hy
      subst hy
      simp only [Prod.mk.injEq, Except.ok.injEq] at hl
      obtain ⟨rfl, rfl⟩ := hl
      exact h y0 T0 rfl
    · exact ⟨s, s', hl⟩

/-- `cruncher.set_seq2(b[j])`. -/
theorem seq2_run {cj : Option (Nat → EM σ Bool)} {held : Option (Nat × SMO Nat)} {m : MObj σ Nat} (h : Holds cj text held m) (y : Nat) (s : σ) :
    (∀ e s', loaded cj text held y s = (.error e, s') → ∃ m', setSeq2M charOps (lineV text y) (m, s) = (.error e, (m', s'))) ∧
    ∀ T s', loaded cj text held y s = (.ok T, s') → ∃ t ka, Fits text T t ka ∧
      setSeq2M charOps (lineV text y) (m, s) = (.ok (), (ofT cj ka (y + 1) t, s')) := by
  -- A new object: `chained`, which does what `filled` says.
  have new : ∀ (t : SMO Nat) (ka kb : Nat), kb ≠ y + 1 → (ka = 0 ∧ t.a = [] ∨ ∃ x, ka = x + 1 ∧ t.a = text x) →
      (∀ e s', filled cj (text y) s = (.error e, s') →
        ∃ m', setSeq2M charOps (lineV text y) (ofT cj ka kb t, s) = (.error e, (m', s'))) ∧
      ∀ T s', filled cj (text y) s = (.ok T, s') → ∃ t' ka', Fits text T t' ka' ∧
        setSeq2M charOps (lineV text y) (ofT cj ka kb t, s) = (.ok (), (ofT cj ka' (y + 1) t', s')) := by
    intro t ka kb hk ha
    have h1 := (setSeq2Body_proven σ Nat charOps (lineV text y) (ofT cj ka kb t) s).2 (by
      simp only [lineV, ofT, SeqV.is, beq_eq_false_iff_ne]; omega)
    obtain ⟨h2, h3⟩ := chained_filled cj (text y) ka (y + 1) t.a (some t.b2j) (some t.bjunk) (some t.bpopular) s
    refine ⟨fun e s' h => ?_, fun T s' h => ?_⟩
    · obtain ⟨m', h⟩ := h2 e s' h
      exact ⟨m', h1.trans h⟩
    · exact ⟨_, ka, fits_new h ka t.a ha, h1.trans (h3 T s' h)⟩
  cases held with
  | none =>
    obtain ⟨t, rfl, ha⟩ := h
    exact new t 0 0 (by omega) (.inl ⟨rfl, ha⟩)
  | some p =>
    obtain ⟨y0, T0⟩ := p
    obtain ⟨t, ka, rfl, hf⟩ := h
    simp only [loaded]
    by_cases hy : y0 = y
    · subst hy
      simp only [ite_true, Prod.mk.injEq]
      refine ⟨fun e s' h => (by simp at h), fun T s' h => ?_⟩
      obtain ⟨h, rfl⟩ := h
      simp only [Except.ok.injEq] at h
      subst h
      exact ⟨t, ka, hf, setSeq2M_same s (by simp [lineV, ofT, SeqV.is])⟩
    · simp only [hy, ite_false]
      exact new t ka (y0 + 1) (by omega) hf.2.2.2

/-- The ratio of `a[i]`. -/
def rate (text : Nat → Str) (T : SMO Nat) (a : List Nat) (i : Nat) : F64 :=
  match a[i]? with
  | none => F64.one
  | some x => match (ratioM charOps { T with a := text x }).2 with
    | .ok r => r
    | .error _ => F64.one

theorem rates {cj : Option (Nat → EM σ Bool)} {held : Option (Nat × SMO Nat)} {y : Nat} (h : Real cj text held) (he : held = some (y, T))
    (hx : ∀ x, (text x).length < 2 ^ 52) (a : List Nat) :
    Rates text T a (rate text T a) ∧ (∀ i, (rate text T a i).isFinite = true) ∧
    (∀ i x r, a[i]? = some x → (Ratio T (text x) r ↔ rate text T a i = r)) := by
  obtain ⟨s0, s1, hf⟩ := h y T he
  obtain ⟨_, _, _, h1, h2, _, _⟩ := filled_ok hf
  have key : ∀ i x, a[i]? = some x → Rated T (text x) (rate text T a i) ∧ Ratio T (text x) (rate text T a i) := by
    intro i x hi
    obtain ⟨r, hr⟩ := rated_of hf (hx y) (text x) (hx x)
    have h3 : (ratioM charOps { T with a := text x }).2 = .ok r := by
      obtain ⟨q, w, e, _⟩ := hr
      rwa [fresh_eq h1 h2] at e
    have : rate text T a i = r := by simp only [rate, hi, h3]
    rw [this]
    exact ⟨hr, h3⟩
  refine ⟨fun i x hi => (key i x hi).1, fun i => ?_, fun i x r hi => ⟨fun h => ?_, fun h => h ▸ (key i x hi).2⟩⟩
  · cases hi : a[i]? with
    | none => simp only [rate, hi]; exact one_facts.1
    | some x => obtain ⟨_, _, _, _, _, f, _⟩ := (key i x hi).1; exact f
  · have h' := (key i x hi).2
    rw [Ratio] at h h'
    rw [h] at h'
    simpa using h'.symm

theorem cutoff_finite : fancyCutoff.isFinite = true := by decide +kernel

/-- `:932-950` for one `j`. -/
theorem seek_run {cj : Option (Nat → EM σ Bool)} {held : Option (Nat × SMO Nat)} {m : MObj σ Nat} (hr : Real cj text held)
    (h : Holds cj text held m) (hx : ∀ x, (text x).length < 2 ^ 52) (a : List Nat) (alo ahi blo j di y : Nat) (s : σ) :
    let lo := max (alo + (j - blo) - 10) di
    let hi := min (alo + (j - blo) + 11) ahi
    let R := withM m (seekM text a alo ahi blo j di y) s
    (∀ e s', loaded cj text held y s = (.error e, s') → R = (.error e, s')) ∧
    ∀ T s', loaded cj text held y s = (.ok T, s') →
      (hi ≤ lo → ∃ m', R = (.ok (none, m'), s')) ∧
      (lo < hi → a.length < hi → R = (.error (.indexError "list index out of range"), s')) ∧
      (lo < hi → hi ≤ a.length → ∃ m', Holds cj text (some (y, T)) m' ∧
        R = (.ok (some (pickF (rate text T a) (List.range' lo (hi - lo)) none fancyCutoff), m'), s')) := by
  dsimp only
  obtain ⟨h1, h2⟩ := seq2_run h y s
  refine ⟨fun e s' hl => ?_, fun T s' hl => ?_⟩
  · obtain ⟨m', h⟩ := h1 e s' hl
    simp only [withM, seekM, bind_run, h]
  · obtain ⟨t, ka, hf, h⟩ := h2 T s' hl
    have hT := rates (real_loaded hr hl) rfl hx a
    have hs := seek_scan (cj := cj) (kb := y + 1) hT.1 s' (List.range' (max (alo + (j - blo) - 10) di)
      (min (alo + (j - blo) + 11) ahi - max (alo + (j - blo) - 10) di)) none fancyCutoff t ka hf cutoff_finite
    simp only [withM, seekM, bind_run, h, show alo + (j - blo) + 10 + 1 = alo + (j - blo) + 11 from rfl]
    refine ⟨fun c => ?_, fun c c' => ?_, fun c c' => ?_⟩
    · simp only [c, ite_true, pure_run]; exact ⟨_, rfl⟩
    · obtain ⟨m', e⟩ := hs.2 ⟨min (alo + (j - blo) + 11) ahi - 1, List.mem_range'_1.mpr (by omega), by omega⟩
      simp only [show ¬(min (alo + (j - blo) + 11) ahi ≤ max (alo + (j - blo) - 10) di) by omega, ite_false, bind_run, e]
    · obtain ⟨t', ka', hf', _, e⟩ := hs.1 fun i hi => by have := List.mem_range'_1.mp hi; omega
      refine ⟨_, ⟨t', ka', rfl, hf'⟩, ?_⟩
      simp only [show ¬(min (alo + (j - blo) + 11) ahi ≤ max (alo + (j - blo) - 10) di) by omega, ite_false, bind_run, e, pure_run]

/-- `:964-965`: the line of `b` is held already. -/
theorem mark_run {cj : Option (Nat → EM σ Bool)} {m : MObj σ Nat} {y : Nat} (hr : Real cj text (some (y, T)))
    (h : Holds cj text (some (y, T)) m) (x : Nat) :
    ∃ m' ops, Holds cj text (some (y, T)) m' ∧ (getOpcodesO charOps { T with a := text x }).2 = .ok ops ∧
      ∀ s, withM m (markM text x y) s = (.ok (ops, m'), s) := by
  obtain ⟨t, ka, rfl, hf⟩ := h
  obtain ⟨s0, s1, hl⟩ := hr y T rfl
  obtain ⟨_, _, _, h1, h2, _, _⟩ := filled_ok hl
  obtain ⟨ops, ho⟩ := opcodes_of hl (text x)
  obtain ⟨t1, f1, a1, _, e1⟩ := fits_seq1 (kb := y + 1) hf cj x
  obtain ⟨t2, f2, _, _, e2, u2⟩ := fits_opcodes f1 (ops := ops) (a1.symm ▸ ho)
  refine ⟨ofT cj (x + 1) (y + 1) t2, ops, ⟨t2, x + 1, rfl, f2⟩, by rwa [fresh_eq h1 h2] at ho, fun s => ?_⟩
  have e3 : setSeq2M charOps (lineV text y) (ofT cj (x + 1) (y + 1) t1, s) = (.ok (), (ofT cj (x + 1) (y + 1) t1, s)) :=
    setSeq2M_same s (by simp [lineV, ofT, SeqV.is])
  simp only [withM, markM, setSeqsM, bind_run, e1 s, e3, onM_run f1.1 e2 u2 s]

section
variable {cj : Option (Nat → EM σ Bool)} {held : Option (Nat × SMO Nat)} {m m' : MObj σ Nat} {a b : List Nat} {alo ahi blo bhi : Nat}

/-- One `j`, up to the next. -/
theorem loop_step (hr : Real cj text held) (h : Holds cj text held m) (hx : ∀ x, (text x).length < 2 ^ 52) (js : List Nat) (j di dj y : Nat)
    (hy : b[j]? = some y) (n : Nat) (s : σ) :
    let str : Nat → EM σ Str := fun x => pure (text x)
    let R := (loopF text a b alo ahi blo bhi (j :: js) m di dj).runs (n + 1) s
    let lo := max (alo + (j - blo) - 10) di
    let hi := min (alo + (j - blo) + 11) ahi
    (∀ e s', loaded cj text held y s = (.error e, s') → R = (.error e, s') :: over n s') ∧
    ∀ T s', loaded cj text held y s = (.ok T, s') →
      (hi ≤ lo → R = (Prog.each (swapped a b di ahi dj bhi) (lineM str)).runs (n + 1) s') ∧
      (lo < hi → a.length < hi → R = (.error (.indexError "list index out of range"), s') :: over n s') ∧
      (lo < hi → hi ≤ a.length →
        (pickF (rate text T a) (List.range' lo (hi - lo)) none fancyCutoff = none → ∃ m', Holds cj text (some (y, T)) m' ∧
          R = (loopF text a b alo ahi blo bhi js m' di dj).runs (n + 1) s') ∧
        ∀ i, pickF (rate text T a) (List.range' lo (hi - lo)) none fancyCutoff = some i → ∃ x ops m', a[i]? = some x ∧
          (getOpcodesO charOps { T with a := text x }).2 = .ok ops ∧ Holds cj text (some (y, T)) m' ∧
          R = (Prog.each (swapped a b di i dj j) (lineM str) ++ Prog.ofList (pairLines (text x) (text y) ops) ++
            loopF text a b alo ahi blo bhi js m' (i + 1) (j + 1)).runs (n + 1) s') := by
  dsimp only
  obtain ⟨h1, h2⟩ := seek_run hr h hx a alo ahi blo j di y s
  have hR : ∀ q, withM m (seekM text a alo ahi blo j di y) s = q → (loopF text a b alo ahi blo bhi (j :: js) m di dj).runs (n + 1) s = _ :=
    fun q hq => by simp only [loopF, hy]; rw [act_runs, hq]
  refine ⟨fun e s' hl => hR _ (h1 e s' hl), fun T s' hl => ?_⟩
  obtain ⟨g1, g2, g3⟩ := h2 T s' hl
  have hreal := real_loaded hr hl
  refine ⟨fun c => ?_, fun c c' => hR _ (g2 c c'), fun c c' => ?_⟩
  · obtain ⟨m', e⟩ := g1 c
    rw [hR _ e, ← helper_lines]
  · obtain ⟨m', hm, e⟩ := g3 c c'
    refine ⟨fun hp => ⟨m', hm, by rw [hR _ e, hp]⟩, fun i hp => ?_⟩
    have hi : i < a.length := by
      rcases pick_mem _ _ _ _ hp with q | q
      · cases q
      · have := List.mem_range'_1.mp q; omega
    obtain ⟨x, ha⟩ : ∃ x, a[i]? = some x := ⟨_, List.getElem?_eq_getElem hi⟩
    obtain ⟨m2, ops, hm2, ho, hk⟩ := mark_run hreal hm x
    by_cases ht : text x = text y
    · refine ⟨x, ops, m', ha, ho, hm, ?_⟩
      rw [hR _ e, hp]
      simp only [ha, ht, ne_eq, not_true_eq_false, ite_false, helper_lines, pairLines, ite_true, Prog.append_assoc]
      rfl
    · refine ⟨x, ops, m2, ha, ho, hm2, ?_⟩
      rw [hR _ e, hp]
      simp only [ha, ht, ne_eq, not_false_eq_true, ite_true, ite_false, helper_lines, pairLines, Prog.append_assoc]
      refine after_congr _ (fun k s => ?_) _ _
      cases k with
      | zero => rfl
      | succ k => rw [act_runs, hk s]; dsimp only; rw [marks_eq]; rfl

/-- What the caches hold does not show. -/
theorem loop_same (hx : ∀ x, (text x).length < 2 ^ 52) : ∀ (js : List Nat) (held : Option (Nat × SMO Nat)) (m m' : MObj σ Nat) (di dj : Nat),
    Real cj text held → Holds cj text held m → Holds cj text held m' → ∀ n s,
    (loopF text a b alo ahi blo bhi js m di dj).runs n s = (loopF text a b alo ahi blo bhi js m' di dj).runs n s := by
  intro js
  induction js with
  | nil => intro held m m' di dj _ _ _ n s; rfl
  | cons j js ih =>
    intro held m m' di dj hr h h' n s
    cases n with
    | zero => rfl
    | succ n =>
      cases hy : b[j]? with
      | none => simp only [loopF, hy]
      | some y =>
        have s1 := loop_step (alo := alo) (ahi := ahi) (blo := blo) (bhi := bhi) (a := a) hr h hx js j di dj y hy n s
        have s2 := loop_step (alo := alo) (ahi := ahi) (blo := blo) (bhi := bhi) (a := a) hr h' hx js j di dj y hy n s
        rcases hl : loaded cj text held y s with ⟨r, s'⟩
        cases r with
        | error e => rw [s1.1 e s' hl, s2.1 e s' hl]
        | ok T =>
          have hreal := real_loaded hr hl
          obtain ⟨p1, p2, p3⟩ := s1.2 T s' hl
          obtain ⟨q1, q2, q3⟩ := s2.2 T s' hl
          by_cases c : min (alo + (j - blo) + 11) ahi ≤ max (alo + (j - blo) - 10) di
          · rw [p1 c, q1 c]
          · by_cases c' : a.length < min (alo + (j - blo) + 11) ahi
            · rw [p2 (by omega) c', q2 (by omega) c']
            · obtain ⟨u1, u2⟩ := p3 (by omega) (by omega)
              obtain ⟨v1, v2⟩ := q3 (by omega) (by omega)
              cases hp : pickF (rate text T a) (List.range' (max (alo + (j - blo) - 10) di)
                  (min (alo + (j - blo) + 11) ahi - max (alo + (j - blo) - 10) di)) none fancyCutoff with
              | none =>
                obtain ⟨m1, k1, e1⟩ := u1 hp
                obtain ⟨m2, k2, e2⟩ := v1 hp
                rw [e1, e2]
                exact ih _ _ _ _ _ hreal k1 k2 _ _
              | some i =>
                obtain ⟨x1, o1, m1, a1, b1, k1, e1⟩ := u2 i hp
                obtain ⟨x2, o2, m2, a2, b2, k2, e2⟩ := v2 i hp
                rw [a1] at a2
                cases a2
                rw [b1] at b2
                cases b2
                rw [e1, e2]
                exact after_congr _ (ih _ _ _ _ _ hreal k1 k2) _ _

/-- The search from `b[j]`, with a cruncher that does nothing but hold a line. -/
def restF (cj : Option (Nat → EM σ Bool)) (text : Nat → Str) (a b : List Nat) (alo ahi blo bhi : Nat) (j di dj : Nat)
    (held : Option (Nat × SMO Nat)) : Prog σ Str := loopF text a b alo ahi blo bhi (List.range' j (bhi - j)) (mk cj held) di dj

theorem search_restF (cj : Option (Nat → EM σ Bool)) (hx : ∀ x, (text x).length < 2 ^ 52) (a b : List Nat) (alo ahi blo bhi : Nat) :
    SearchIs cj text a b alo ahi blo bhi (restF cj text a b alo ahi blo bhi) := by
  intro j di dj held n s hr
  have hr : Real cj text held := hr
  have hm := holds_mk hr
  have hj : j < bhi → List.range' j (bhi - j) = j :: List.range' (j + 1) (bhi - (j + 1)) := fun h => by
    rw [show bhi - j = (bhi - (j + 1)) + 1 by omega, List.range'_succ]
  dsimp only
  refine ⟨fun h => ?_, fun h hb => ?_, fun y h hb => ?_⟩
  · simp only [restF, show bhi - j = 0 by omega, List.range'_zero, loopF, helper_lines]
  · simp only [restF, hj h, loopF, hb]
    exact fail_runs _ s n
  · have st := loop_step (alo := alo) (ahi := ahi) (blo := blo) (bhi := bhi) (a := a) hr hm hx (List.range' (j + 1) (bhi - (j + 1))) j di dj y hb n s
    simp only [← hj h] at st
    rcases hl : loaded cj text held y s with ⟨r, s'⟩
    cases r with
    | error e => exact st.1 e s' hl
    | ok T =>
      have hreal := real_loaded hr hl
      obtain ⟨p1, p2, p3⟩ := st.2 T s' hl
      obtain ⟨_, hf, hq⟩ := rates hreal rfl hx a
      dsimp only
      refine ⟨p1, p2, fun c c' hn => ?_, fun i x r hi hi' c' ha hrt hc hbest => ?_⟩
      · obtain ⟨m1, k1, e1⟩ := (p3 c c').1 (pick_none _ _ _ fun i hi => by
          have hi := List.mem_range'_1.mp hi
          exact hn i _ _ (by omega) (by omega) (List.getElem?_eq_getElem (by omega)) ((hq i _ _ (List.getElem?_eq_getElem (by omega))).mpr rfl))
        refine e1.trans ?_
        exact loop_same hx _ _ _ _ _ _ hreal k1 (holds_mk hreal) _ _
      · have hv := (hq i x r ha).mp hrt
        have hp := best_pick hf cutoff_finite none (best_window (best := fancyCutoff) (i := i).mpr ⟨hi, hi', hv ▸ hc, fun j' hj1 hj2 => by
          have := hbest j' _ _ hj1 hj2 (List.getElem?_eq_getElem (by omega)) ((hq j' _ _ (List.getElem?_eq_getElem (by omega))).mpr rfl)
          rwa [← hv] at this⟩)
        obtain ⟨x1, ops, m1, a1, b1, k1, e1⟩ := (p3 (by omega) c').2 i hp
        rw [ha] at a1
        cases a1
        refine ⟨ops, b1, e1.trans ?_⟩
        exact after_congr _ (loop_same hx _ _ _ _ _ _ hreal k1 (holds_mk hreal)) _ _
end

theorem init_run (cj : Option (Nat → EM σ Bool)) (s : σ) :
    withM {} (initM charOps (some cj) none none none) s = (.ok ((), mk cj none), s) := by
  have := initBody_proven σ Nat charOps (some cj) none none none s
  simp only [withM, this]
  cases cj <;> rfl

def FancyBody : Prop := FancyIs fancyM
theorem fancyBody_proven : FancyBody := by
  intro σ cj text a b alo ahi blo bhi hx
  refine ⟨restF cj text a b alo ahi blo bhi, search_restF cj hx a b alo ahi blo bhi, fun n s => ?_⟩
  cases n with
  | zero => rfl
  | succ n =>
    have e : fancyM cj text a alo ahi b blo bhi = .act (withM {} (initM charOps (some cj) none none none)) fun p =>
      loopF text a b alo ahi blo bhi (List.range' blo (bhi - blo)) p.2 alo blo := rfl
    change (fancyM cj text a alo ahi b blo bhi).runs (n + 1) s = _
    rw [e, act_runs, init_run]
    rfl

/-! ### No other generator -/

theorem search_unique {cj : Option (Nat → EM σ Bool)} {a b : List Nat} {alo ahi blo bhi : Nat}
    {g g' : Nat → Nat → Nat → Option (Nat × SMO Nat) → Prog σ Str} (hx : ∀ x, (text x).length < 2 ^ 52)
    (h : SearchIs cj text a b alo ahi blo bhi g) (h' : SearchIs cj text a b alo ahi blo bhi g') :
    ∀ (d j di dj : Nat) (held : Option (Nat × SMO Nat)), bhi - j = d → Real cj text held → ∀ n s,
      (g j di dj held).runs n s = (g' j di dj held).runs n s := by
  intro d
  induction d with
  | zero =>
    intro j di dj held hd hr n s
    cases n with
    | zero => rfl
    | succ n => exact ((h j di dj held n s hr).1 (by omega)).trans ((h' j di dj held n s hr).1 (by omega)).symm
  | succ d ih =>
    intro j di dj held hd hr n s
    cases n with
    | zero => rfl
    | succ n =>
      obtain ⟨-, a1, a2⟩ := h j di dj held n s hr
      obtain ⟨-, b1, b2⟩ := h' j di dj held n s hr
      have hj : j < bhi := by omega
      cases hy : b[j]? with
      | none => exact (a1 hj hy).trans (b1 hj hy).symm
      | some y =>
        replace a2 := a2 y hj hy
        replace b2 := b2 y hj hy
        rcases hl : loaded cj text held y s with ⟨r, s'⟩
        rw [hl] at a2 b2
        cases r with
        | error e => exact a2.trans b2.symm
        | ok T =>
          have hreal := real_loaded hr hl
          obtain ⟨p1, p2, p3, p4⟩ := a2
          obtain ⟨q1, q2, q3, q4⟩ := b2
          obtain ⟨_, hf, hq⟩ := rates hreal rfl hx a
          by_cases c : min (alo + (j - blo) + 11) ahi ≤ max (alo + (j - blo) - 10) di
          · exact (p1 c).trans (q1 c).symm
          · by_cases c' : a.length < min (alo + (j - blo) + 11) ahi
            · exact (p2 (by omega) c').trans (q2 (by omega) c').symm
            · rcases best_exists hf (List.range' (max (alo + (j - blo) - 10) di)
                  (min (alo + (j - blo) + 11) ahi - max (alo + (j - blo) - 10) di)) fancyCutoff cutoff_finite with hn | ⟨i, hb⟩
              · have hn' : ∀ i x r, max (alo + (j - blo) - 10) di ≤ i → i < min (alo + (j - blo) + 11) ahi → a[i]? = some x →
                    Ratio T (text x) r → F64.lt fancyCutoff r = false := fun i x r h1 h2 ha hrt => by
                  rw [← (hq i x r ha).mp hrt]
                  exact hn i (List.mem_range'_1.mpr (by omega))
                rw [p3 (by omega) (by omega) hn', q3 (by omega) (by omega) hn']
                exact ih _ _ _ _ (by omega) hreal _ _
              · obtain ⟨h1, h2, h3, h4⟩ := best_window.mp hb
                have ha : a[i]? = some (a[i]'(by omega)) := List.getElem?_eq_getElem (by omega)
                have hrt := (hq i _ _ ha).mpr rfl
                have hbest : ∀ i' x' r', max (alo + (j - blo) - 10) di ≤ i' → i' < min (alo + (j - blo) + 11) ahi → a[i']? = some x' →
                    Ratio T (text x') r' → F64.le r' (rate text T a i) = true ∧ (i' < i → F64.lt r' (rate text T a i) = true) :=
                  fun i' x' r' h1 h2 ha hrt => by rw [← (hq i' x' r' ha).mp hrt]; exact h4 i' h1 h2
                obtain ⟨o1, e1, r1⟩ := p4 i _ _ h1 h2 (by omega) ha hrt h3 hbest
                obtain ⟨o2, e2, r2⟩ := q4 i _ _ h1 h2 (by omega) ha hrt h3 hbest
                rw [e1] at e2
                cases e2
                rw [r1, r2]
                exact after_congr _ (ih _ _ _ _ (by omega) hreal) _ _

theorem fancy_same {f f' : Fancy} (h : FancyIs f) (h' : FancyIs f') (cj : Option (Nat → EM σ Bool)) (hx : ∀ x, (text x).length < 2 ^ 52)
    (a b : List Nat) (alo ahi blo bhi n : Nat) (s : σ) : (f cj text a alo ahi b blo bhi).runs n s = (f' cj text a alo ahi b blo bhi).runs n s := by
  obtain ⟨g, h1, h2⟩ := h σ cj text a b alo ahi blo bhi hx
  obtain ⟨g', h1', h2'⟩ := h' σ cj text a b alo ahi blo bhi hx
  rw [h2, h2']
  exact search_unique hx h1 h1' _ _ _ _ _ rfl (fun _ _ e => by cases e) _ _

theorem fancy_unique {f : Fancy} (h : FancyIs f) (cj : Option (Nat → EM σ Bool)) (hx : ∀ x, (text x).length < 2 ^ 52)
    (a b : List Nat) (alo ahi blo bhi n : Nat) (s : σ) : (f cj text a alo ahi b blo bhi).runs n s = (fancyM cj text a alo ahi b blo bhi).runs n s :=
  fancy_same h fancyBody_proven cj hx a b alo ahi blo bhi n s

/-! ### `compare` and `ndiff` with it -/

/-- `p` is `compare(a, b)` of what `W` describes, as in `CompareIs`: `linejunk` and `get_opcodes` at the first `next()`, whose
exceptions come out there, and then the lines of each opcode (`piece`). -/
def CompareAt (W : CmpW σ Nat) (linejunk : Option (Nat → EM σ Bool)) (a b : List Nat) (p : Prog σ Str) : Prop :=
  ∀ (n : Nat) (s : σ), match chained W.ops b (cmpStart linejunk a b) s with
    | (.error e, (_, s')) => p.runs (n + 1) s = (.error e, s') :: over n s'
    | (.ok (), (m, s')) => ∃ m', m.smo = some m' ∧ m'.a = a ∧ m'.b = b ∧ m'.blocks = none ∧ m'.opcodes = none ∧
      match (getOpcodesO W.ops m').2 with
      | .error e => p.runs (n + 1) s = (.error e, s') :: over n s'
      | .ok ops => p.runs (n + 1) s = (Prog.each ops (piece W a b)).runs (n + 1) s'

/-- The type of `compare` on `str` lines: `charjunk`, `linejunk`, the texts, `a` and `b`. -/
abbrev Compare : Type 1 := ∀ {σ : Type}, Option (Nat → EM σ Bool) → Option (Nat → EM σ Bool) → (Nat → Str) → List Nat → List Nat → Prog σ Str

/-- `f` is `Differ(linejunk, charjunk).compare(a, b)` on `str` lines: what a replace yields is `_fancy_replace`, as `FancyIs`
states it, so that nothing is left open. -/
def CompareTextIs (f : Compare) : Prop :=
  ∃ g : Fancy, FancyIs g ∧ ∀ (σ : Type) (charjunk linejunk : Option (Nat → EM σ Bool)) (text : Nat → Str) (a b : List Nat),
    (∀ x, (text x).length < 2 ^ 52) → CompareAt (lineW g text charjunk) linejunk a b (f charjunk linejunk text a b)

def CompareText : Prop := CompareTextIs compareF
theorem compareF_at (cj lj : Option (Nat → EM σ Bool)) (text : Nat → Str) (a b : List Nat) :
    CompareAt (lineW fancyM text cj) lj a b (compareF cj lj text a b) := by
  intro n s
  have h := compareBody_proven σ Nat (lineW fancyM text cj) lj a b n s
  rcases hc : chained (lineW fancyM text cj).ops b (cmpStart lj a b) s with ⟨r, m, s'⟩
  rw [hc] at h
  cases r with
  | error e => exact h
  | ok u =>
    obtain ⟨m', a1, a2, a3, a4, a5, h⟩ := h
    refine ⟨m', a1, a2, a3, a4, a5, ?_⟩
    cases hq : (getOpcodesO (lineW fancyM text cj).ops m').2 with
    | error e => rw [hq] at h; exact h
    | ok ops => rw [hq] at h; exact h

theorem compareText_proven : CompareText := ⟨fancyM, fancyBody_proven, fun _ cj lj text a b _ => compareF_at cj lj text a b⟩

theorem compareText_unique {f : Compare} (h : CompareTextIs f) (cj lj : Option (Nat → EM σ Bool)) (hx : ∀ x, (text x).length < 2 ^ 52)
    (a b : List Nat) (n : Nat) (s : σ) : (f cj lj text a b).runs n s = (compareF cj lj text a b).runs n s := by
  obtain ⟨g, hg, h1⟩ := h
  cases n with
  | zero => rfl
  | succ n =>
    have h1 := h1 σ cj lj text a b hx n s
    have h2 := compareF_at cj lj text a b n s
    have hp : ∀ x n s, (piece (lineW g text cj) a b x).runs n s = (piece (lineW fancyM text cj) a b x).runs n s := by
      intro x n s
      simp only [piece]
      split
      · exact fancy_unique hg cj hx a b _ _ _ _ n s
      · rfl
    simp only [show ∀ g : Fancy, (lineW g text cj).ops = textOps text from fun _ => rfl] at h1 h2
    rcases hc : chained (textOps text) b (cmpStart lj a b) s with ⟨r, m, s'⟩
    rw [hc] at h1 h2
    cases r with
    | error e => exact h1.trans h2.symm
    | ok u =>
      obtain ⟨m1, a1, _, _, _, _, h1⟩ := h1
      obtain ⟨m2, a2, _, _, _, _, h2⟩ := h2
      have hm : m1 = m2 := Option.some.inj (a1.symm.trans a2)
      subst hm
      cases hq : (getOpcodesO (textOps text) m1).2 with
      | error e => rw [hq] at h1 h2; exact h1.trans h2.symm
      | ok ops =>
        rw [hq] at h1 h2
        exact h1.trans ((each_runs ops (fun x _ => hp x) _ _).trans h2.symm)

/-- The type of `ndiff` on `str` lines; `none` is an argument left out. -/
abbrev Ndiff : Type 1 := ∀ {σ : Type}, (Nat → Str) → List Nat → List Nat → Option (Option (Nat → EM σ Bool)) → Option (Option (Nat → EM σ Bool)) → Prog σ Str

/-- `f` is `ndiff` on `str` lines: `compare` as `CompareTextIs` states it, with `linejunk=None` and `charjunk=IS_CHARACTER_JUNK`,
true for a space and a tab alone, for the arguments left out. -/
def NdiffTextIs (f : Ndiff) : Prop :=
  ∃ c : Compare, CompareTextIs c ∧ ∀ (σ : Type) (text : Nat → Str) (a b : List Nat) (n : Nat) (s : σ), (∀ x, (text x).length < 2 ^ 52) →
    let blank : Nat → EM σ Bool := fun c s => (.ok (decide (c = 32 ∨ c = 9)), s)
    (∀ lj cj, (f text a b (some lj) (some cj)).runs n s = (c cj lj text a b).runs n s) ∧
    (∀ cj, (f text a b none (some cj)).runs n s = (c cj none text a b).runs n s) ∧
    (∀ lj, (f text a b (some lj) none).runs n s = (c (some blank) lj text a b).runs n s) ∧
    (f text a b none none).runs n s = (c (some blank) none text a b).runs n s

def NdiffText : Prop := NdiffTextIs ndiffF
theorem ndiffText_proven : NdiffText :=
  ⟨compareF, compareText_proven, fun σ text a b n s _ => ndiffBody_proven σ Nat (lineW fancyM text) a b n s⟩

theorem ndiffText_unique {f : Ndiff} (h : NdiffTextIs f) (hx : ∀ x, (text x).length < 2 ^ 52) (a b : List Nat)
    (lj cj : Option (Option (Nat → EM σ Bool))) (n : Nat) (s : σ) : (f text a b lj cj).runs n s = (ndiffF text a b lj cj).runs n s := by
  obtain ⟨c, hc, h⟩ := h
  have h1 := h σ text a b n s hx
  have h2 := ndiffBody_proven σ Nat (lineW fancyM text) a b n s
  have e : ∀ cj lj, (c cj lj text a b).runs n s = (compareF cj lj text a b).runs n s := fun cj lj => compareText_unique hc cj lj hx a b n s
  cases lj <;> cases cj
  · exact h1.2.2.2.trans ((e _ _).trans h2.2.2.2.symm)
  · exact (h1.2.1 _).trans ((e _ _).trans (h2.2.1 _).symm)
  · exact (h1.2.2.1 _).trans ((e _ _).trans (h2.2.2.1 _).symm)
  · exact (h1.1 _ _).trans ((e _ _).trans (h2.1 _ _).symm)

end PyLean.TextLibs.Difflib

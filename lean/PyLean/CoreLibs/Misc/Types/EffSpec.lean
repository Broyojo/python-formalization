import PyLean.CoreLibs.Misc.Types.Eff

/-!
What the bodies of `Eff.lean` do, on every path and in every world.

Each statement `XIs f` follows the outcome `r` of `f` from step to step: `Then (step) r fun a s => ...` says that an
exception of the step is `r`, with the state the step left, and that after a value `a` the rest holds. No step is
assumed to succeed, to be free of effects, or to give the same answer twice. For each there is a theorem `x_unique`:
the mirror is the only function that satisfies it.
-/

namespace PyLean.CoreLibs.Misc.Types.Eff

open PyLean PyLean.CoreLibs.Functools.Eff

section
variable {σ α β : Type}

/-- The next step reads `o.a` and lets an `AttributeError` pass: `hasattr`, or `getattr` with a default. The rest `k` gets
the value, or `none`; any other exception is the outcome `R`. -/
def AttrThen (W : TWorld σ) (o : Ref) (a : String) (s : σ) (R : Py β × σ) (k : Option Ref → σ → Prop) : Prop :=
  (∀ v s1, W.getattr o a s = (.ok v, s1) → k (some v) s1) ∧
  (∀ e s1, W.getattr o a s = (.error e, s1) →
    (W.isAttr e = true → k none s1) ∧ (W.isAttr e = false → R = (.error e, s1)))

/-- `for base in <cur>: acc = step(acc, base)` ran over the items `vs` and is at `cur1` with `b1`. -/
def Runs (W : TWorld σ) (step : β → Ref → EM σ β) : List Ref → Cur → β → σ → Cur → β → σ → Prop
  | [], cur, b, s, cur1, b1, s1 => cur1 = cur ∧ b1 = b ∧ s1 = s
  | v :: vs, cur, b, s, cur1, b1, s1 => ∃ c s2 b2 s3, nextE W cur s = (.ok (some (v, c)), s2) ∧
      step b v s2 = (.ok b2, s3) ∧ Runs W step vs c b2 s3 cur1 b1 s1

/-- The next step is the loop: after any number of items the next `next` or the next pass may raise, which is the outcome
`R`, or the loop may end, and then the rest `k` holds. A loop that still runs after `fuel` items is left open. -/
def LoopThen (W : TWorld σ) (step : β → Ref → EM σ β) (fuel : Nat) (cur : Cur) (b : β) (s : σ) (R : Py α × σ)
    (k : β → σ → Prop) : Prop :=
  ∀ vs cur1 b1 s1, Runs W step vs cur b s cur1 b1 s1 →
    (vs.length = fuel → R = (.error .modelFuel, s1)) ∧
    (vs.length < fuel → Then (nextE W cur1 s1) R fun x s =>
      (x = none → k b1 s) ∧ (∀ base c, x = some (base, c) → Stops (step b1 base s) R))

/-! ### Running and comparing steps -/

theorem attr_hasattr {W : TWorld σ} {o : Ref} {a : String} {f : Bool → EM σ β} {s : σ} {R : Py β × σ}
    {k : Option Ref → σ → Prop} (hR : R = (hasattr W.toEWorld o a >>= f) s)
    (h1 : ∀ v s', R = f true s' → k (some v) s') (h2 : ∀ s', R = f false s' → k none s') : AttrThen W o a s R k := by
  subst hR
  refine ⟨fun v s1 h => h1 v s1 ?_, fun e s1 h => ⟨fun he => h2 s1 ?_, fun he => ?_⟩⟩
  · rw [bind_run, hasattr_true _ _ _ _ _ _ h]
  · rw [bind_run, hasattr_err _ _ _ _ _ _ h, he]; rfl
  · rw [bind_run, hasattr_err _ _ _ _ _ _ h, he]; rfl

theorem attr_getattrD {W : TWorld σ} {o : Ref} {a : String} {d : Ref} {f : Ref → EM σ β} {s : σ} {R : Py β × σ}
    {k : Option Ref → σ → Prop} (hR : R = (getattrD W.toEWorld o a d >>= f) s)
    (h : ∀ v s', R = f (v.getD d) s' → k v s') : AttrThen W o a s R k := by
  subst hR
  refine ⟨fun v s1 h1 => h _ s1 ?_, fun e s1 h1 => ⟨fun he => h _ s1 ?_, fun he => ?_⟩⟩
  · rw [bind_run, tryD_ok _ _ _ _ _ _ _ (.inl h1)]; rfl
  · rw [bind_run, tryD_ok _ _ _ _ _ _ _ (.inr ⟨rfl, e, h1, he⟩)]; rfl
  · rw [bind_run, tryD_err _ _ _ _ _ _ _ h1 he]

theorem attr_det {W : TWorld σ} {o : Ref} {a : String} {s : σ} {R R' : Py β × σ} {k k' : Option Ref → σ → Prop}
    (h : AttrThen W o a s R k) (h' : AttrThen W o a s R' k') (hk : ∀ v s, k v s → k' v s → R = R') : R = R' := by
  rcases hm : W.getattr o a s with ⟨e | v, s1⟩
  · cases he : W.isAttr e
    · exact ((h.2 e s1 hm).2 he).trans ((h'.2 e s1 hm).2 he).symm
    · exact hk none s1 ((h.2 e s1 hm).1 he) ((h'.2 e s1 hm).1 he)
  · exact hk (some v) s1 (h.1 v s1 hm) (h'.1 v s1 hm)

theorem loop_runs {W : TWorld σ} {step : β → Ref → EM σ β} : ∀ (vs : List Ref) (cur : Cur) (b : β) (s : σ) (cur1 : Cur)
    (b1 : β) (s1 : σ) (fuel : Nat), Runs W step vs cur b s cur1 b1 s1 →
    loopE W step (fuel + vs.length) cur b s = loopE W step fuel cur1 b1 s1
  | [], _, _, _, _, _, _, _, h => by obtain ⟨rfl, rfl, rfl⟩ := h; rfl
  | v :: vs, cur, b, s, cur1, b1, s1, fuel, h => by
    obtain ⟨c, s2, b2, s3, h1, h2, h3⟩ := h
    have : loopE W step (fuel + (v :: vs).length) cur b s = loopE W step (fuel + vs.length) c b2 s3 := by
      show loopE W step ((fuel + vs.length) + 1) cur b s = _
      simp only [loopE, bind_run, h1, h2]
    rw [this]
    exact loop_runs vs c b2 s3 cur1 b1 s1 fuel h3

theorem loop_then {W : TWorld σ} {step : β → Ref → EM σ β} {fuel : Nat} {cur : Cur} {b : β} {f : β → EM σ α} {s : σ}
    {R : Py α × σ} {k : β → σ → Prop} (hR : R = (loopE W step fuel cur b >>= f) s)
    (h : ∀ b1 s1, R = f b1 s1 → k b1 s1) : LoopThen W step fuel cur b s R k := by
  subst hR
  intro vs cur1 b1 s1 hr
  refine ⟨fun hf => ?_, fun hf => ?_⟩
  · have := loop_runs vs cur b s cur1 b1 s1 0 hr
    rw [Nat.zero_add, hf] at this
    rw [bind_run, this]; rfl
  · obtain ⟨n, rfl⟩ : ∃ n, fuel = (n + 1) + vs.length := ⟨fuel - vs.length - 1, by omega⟩
    have e := loop_runs vs cur b s cur1 b1 s1 (n + 1) hr
    refine ⟨fun e' s' he => ?_, fun x s' hx => ⟨fun hn => h b1 s' ?_, fun base c hc e' s2 he => ?_⟩⟩
    · rw [bind_run, e]; simp only [loopE, bind_run, he]
    · subst hn; rw [bind_run, e]; simp only [loopE, bind_run, hx, pure_run]
    · subst hc; rw [bind_run, e]; simp only [loopE, bind_run, hx, he]

/-- A loop runs for `fuel` items, or it stops before. -/
theorem runs_or (W : TWorld σ) (step : β → Ref → EM σ β) : ∀ (fuel : Nat) (cur : Cur) (b : β) (s : σ),
    ∃ vs cur1 b1 s1, Runs W step vs cur b s cur1 b1 s1 ∧ (vs.length = fuel ∨ (vs.length < fuel ∧
      ∀ v c s2 b2 s3, nextE W cur1 s1 = (.ok (some (v, c)), s2) → step b1 v s2 ≠ (.ok b2, s3)))
  | 0, cur, b, s => ⟨[], cur, b, s, ⟨rfl, rfl, rfl⟩, .inl rfl⟩
  | fuel + 1, cur, b, s => by
    by_cases h : ∃ v c s2 b2 s3, nextE W cur s = (.ok (some (v, c)), s2) ∧ step b v s2 = (.ok b2, s3)
    · obtain ⟨v, c, s2, b2, s3, h1, h2⟩ := h
      obtain ⟨vs, cur1, b1, s1, h3, h4⟩ := runs_or W step fuel c b2 s3
      refine ⟨v :: vs, cur1, b1, s1, ⟨c, s2, b2, s3, h1, h2, h3⟩, ?_⟩
      rcases h4 with h4 | ⟨h4, h5⟩
      · exact .inl (by simp [h4])
      · exact .inr ⟨by simp only [List.length_cons]; omega, h5⟩
    · exact ⟨[], cur, b, s, ⟨rfl, rfl, rfl⟩, .inr ⟨by simp, fun v c s2 b2 s3 h1 h2 => h ⟨v, c, s2, b2, s3, h1, h2⟩⟩⟩

theorem loop_det {W : TWorld σ} {step : β → Ref → EM σ β} {fuel : Nat} {cur : Cur} {b : β} {s : σ}
    {R R' : Py α × σ} {k k' : β → σ → Prop} (h : LoopThen W step fuel cur b s R k) (h' : LoopThen W step fuel cur b s R' k')
    (hk : ∀ b s, k b s → k' b s → R = R') : R = R' := by
  obtain ⟨vs, cur1, b1, s1, hr, hc⟩ := runs_or W step fuel cur b s
  obtain ⟨h1, h2⟩ := h vs cur1 b1 s1 hr
  obtain ⟨h1', h2'⟩ := h' vs cur1 b1 s1 hr
  rcases hc with hc | ⟨hl, hc⟩
  · exact (h1 hc).trans (h1' hc).symm
  · refine then_det (h2 hl) (h2' hl) ?_
    intro x s2 hx hk1 hk2
    rcases x with _ | ⟨v, c⟩
    · exact hk b1 s2 (hk1.1 rfl) (hk2.1 rfl)
    · rcases hs : step b1 v s2 with ⟨e | b2, s3⟩
      · exact (hk1.2 v c rfl e s3 hs).trans (hk2.2 v c rfl e s3 hs).symm
      · exact absurd hs (hc v c s2 b2 s3 hx)

set_option hygiene false in
/-- One step of a proof that the mirror satisfies a statement. -/
macro "step" : tactic => `(tactic| (refine then_run hR ?_; clear hR; intro a s _ hR; try dsimp only at hR))

set_option hygiene false in
/-- One step of a proof that two functions with the same statement are equal. -/
macro "det" : tactic => `(tactic| (refine then_det h h' ?_; clear h h'; intro a s _ h h'; try dsimp only at h h'))

/-! ### `resolve_bases` -/

/-- One pass of the loop of `resolve_bases`. A base for which `isinstance(base, type)` is true stays, and
`__mro_entries__` is not looked at. One without `__mro_entries__` (an `AttributeError` of the first read) stays. Otherwise
the attribute is read a second time and that object is called with `bases`, the object the caller gave. A result that is
no tuple for `isinstance` is a `TypeError`. The items of the result replace the base, and `len` of it is what counts for
the places after it. -/
def EntryIs (f : {σ : Type} → TWorld σ → Ref → Ref → EM σ (Option (List Ref × Int))) : Prop :=
  ∀ (σ : Type) (W : TWorld σ) (bases base : Ref) (s : σ),
    let r := f W bases base s
    Then (W.isinst base .cls s) r fun c s =>
      (c = true → r = (.ok none, s)) ∧
      (c = false → AttrThen W base "__mro_entries__" s r fun v s =>
        (v = none → r = (.ok none, s)) ∧
        (v ≠ none → Then (W.getattr base "__mro_entries__" s) r fun m s =>
          Then (W.call m [bases] [] s) r fun newBase s =>
          Then (W.isinst newBase .tuple s) r fun t s =>
            (t = false → r = (.error (.typeError "__mro_entries__ must return a tuple"), s)) ∧
            (t = true → Then (W.sliceItems newBase s) r fun items s => Then (W.len newBase s) r fun n s =>
              r = (.ok (some (items, n)), s))))

/-- `resolve_bases(bases)`: `list(bases)` first, then a loop over `bases` itself, one pass (`EntryIs`) for each item it
gives at that moment. When no pass replaced anything the result is `bases`, the same object, whatever its type; otherwise
a new tuple of the list with the replacements stored by slice assignment (`RS.absorb`; `ResolveBasesFlat` says what that
gives for tuples). The first exception of any step is the outcome and no later step runs. -/
def ResolveBasesIs (f : {σ : Type} → TWorld σ → Nat → Ref → EM σ Ref) : Prop :=
  ∀ (σ : Type) (W : TWorld σ) (fuel : Nat) (bases : Ref) (s : σ),
    let r := f W fuel bases s
    Then (W.listOf bases s) r fun new s => Then (startE W bases s) r fun cur s =>
      LoopThen W (resolveStep W bases) fuel cur ⟨0, new, false, 0⟩ s r
        fun a s =>
          (a.updated = false → r = (.ok bases, s)) ∧
          (a.updated = true → r = (.ok (W.new (.tuple a.new) s).1, (W.new (.tuple a.new) s).2))

def ResolveBasesBody : Prop := EntryIs (fun {_} W bs b => entryE W bs b) ∧ ResolveBasesIs (fun {_} W n bs => resolveBases W n bs)

theorem resolveBasesBody_proven : ResolveBasesBody := by
  constructor
  · intro σ W bases base s
    dsimp only
    generalize hR : entryE W bases base s = R
    replace hR := hR.symm
    simp only [entryE] at hR
    step
    refine ⟨fun h => ?_, fun h => ?_⟩ <;> subst h
    · exact hR
    · refine attr_hasattr hR (fun v s hR => ?_) (fun s hR => ?_)
      · refine ⟨fun h => (nomatch h), fun _ => ?_⟩
        step; step; step
        refine ⟨fun h => ?_, fun h => ?_⟩ <;> subst h
        · exact hR
        · step; step
          exact hR
      · exact ⟨fun _ => hR, fun h => absurd rfl h⟩
  · intro σ W fuel bases s
    dsimp only
    generalize hR : resolveBases W fuel bases s = R
    replace hR := hR.symm
    simp only [resolveBases] at hR
    step; step
    refine loop_then hR (fun a s hR => ?_)
    refine ⟨fun h => ?_, fun h => ?_⟩ <;> (rw [h] at hR; exact hR)

theorem entry_unique {f : {σ : Type} → TWorld σ → Ref → Ref → EM σ (Option (List Ref × Int))} (hf : EntryIs f)
    (W : TWorld σ) (bs b : Ref) (s : σ) : f W bs b s = entryE W bs b s := by
  have h := hf σ W bs b s
  have h' := resolveBasesBody_proven.1 σ W bs b s
  det
  cases a
  · refine attr_det (h.2 rfl) (h'.2 rfl) ?_
    intro v s h h'
    rcases v with _ | v
    · exact (h.1 rfl).trans (h'.1 rfl).symm
    · replace h := h.2 (by simp)
      replace h' := h'.2 (by simp)
      det; det; det
      cases a
      · exact (h.1 rfl).trans (h'.1 rfl).symm
      · replace h := h.2 rfl
        replace h' := h'.2 rfl
        det; det
        exact h.trans h'.symm
  · exact (h.1 rfl).trans (h'.1 rfl).symm

theorem resolveBases_unique {f : {σ : Type} → TWorld σ → Nat → Ref → EM σ Ref} (hf : ResolveBasesIs f)
    (W : TWorld σ) (n : Nat) (bs : Ref) (s : σ) : f W n bs s = resolveBases W n bs s := by
  have h := hf σ W n bs s
  have h' := resolveBasesBody_proven.2 σ W n bs s
  det; det
  refine loop_det h h' ?_
  intro a s h h'
  cases ha : a.updated
  · exact (h.1 ha).trans (h'.1 ha).symm
  · exact (h.2 ha).trans (h'.2 ha).symm

/-! ### `_calculate_meta` -/

/-- One pass of the loop of `_calculate_meta`: with `base_meta = type(base)`, first `issubclass(winner, base_meta)`, and
only when that is false `issubclass(base_meta, winner)`. The winner stays, or is replaced by `base_meta`, or, when both are
false, there is the conflict. An exception of either question is the outcome. -/
def WinnerIs (f : {σ : Type} → TWorld σ → Ref → Ref → EM σ Ref) : Prop :=
  ∀ (σ : Type) (W : TWorld σ) (winner base : Ref) (s : σ),
    let r := f W winner base s
    let baseMeta := W.typeOf base s
    Then (W.subclass winner baseMeta s) r fun x s =>
      (x = true → r = (.ok winner, s)) ∧
      (x = false → Then (W.subclass baseMeta winner s) r fun y s =>
        (y = true → r = (.ok baseMeta, s)) ∧
        (y = false → r = (.error (.typeError ("metaclass conflict: the metaclass of a derived class " ++
          "must be a (non-strict) subclass of the metaclasses of all its bases")), s)))

/-- `_calculate_meta(meta, bases)`: the winner starts as `meta` and goes through one pass (`WinnerIs`) for each item of
`bases`; the last one is the result. The first exception stops it. -/
def CalculateMetaIs (f : {σ : Type} → TWorld σ → Nat → Ref → Ref → EM σ Ref) : Prop :=
  ∀ (σ : Type) (W : TWorld σ) (fuel : Nat) (mcs bases : Ref) (s : σ),
    let r := f W fuel mcs bases s
    Then (startE W bases s) r fun cur s =>
      LoopThen W (winnerE W) fuel cur mcs s r fun winner s => r = (.ok winner, s)

def CalculateMetaBody : Prop := WinnerIs (fun {_} W w b => winnerE W w b) ∧ CalculateMetaIs (fun {_} W n m bs => calculateMeta W n m bs)

theorem bind_pure_run (m : EM σ α) : (m >>= fun a => pure a) = m := by
  funext s
  rw [bind_run]
  rcases m s with ⟨_ | _, _⟩ <;> rfl

theorem calculateMetaBody_proven : CalculateMetaBody := by
  constructor
  · intro σ W winner base s
    dsimp only
    generalize hR : winnerE W winner base s = R
    replace hR := hR.symm
    simp only [winnerE] at hR
    rw [bind_run] at hR
    dsimp only [EWorld.type] at hR
    step
    refine ⟨fun h => ?_, fun h => ?_⟩ <;> subst h
    · exact hR
    · step
      refine ⟨fun h => ?_, fun h => ?_⟩ <;> (subst h; exact hR)
  · intro σ W fuel mcs bases s
    dsimp only
    generalize hR : calculateMeta W fuel mcs bases s = R
    replace hR := hR.symm
    simp only [calculateMeta] at hR
    step
    rw [← bind_pure_run (loopE W (winnerE W) fuel a mcs)] at hR
    exact loop_then hR fun b s h => h

theorem winner_unique {f : {σ : Type} → TWorld σ → Ref → Ref → EM σ Ref} (hf : WinnerIs f) (W : TWorld σ) (w b : Ref)
    (s : σ) : f W w b s = winnerE W w b s := by
  have h := hf σ W w b s
  have h' := calculateMetaBody_proven.1 σ W w b s
  det
  cases a
  · replace h := h.2 rfl
    replace h' := h'.2 rfl
    det
    cases a
    · exact (h.2 rfl).trans (h'.2 rfl).symm
    · exact (h.1 rfl).trans (h'.1 rfl).symm
  · exact (h.1 rfl).trans (h'.1 rfl).symm

theorem calculateMeta_unique {f : {σ : Type} → TWorld σ → Nat → Ref → Ref → EM σ Ref} (hf : CalculateMetaIs f)
    (W : TWorld σ) (n : Nat) (m bs : Ref) (s : σ) : f W n m bs s = calculateMeta W n m bs s := by
  have h := hf σ W n m bs s
  have h' := calculateMetaBody_proven.2 σ W n m bs s
  det
  exact loop_det h h' fun b s h h' => h.trans h'.symm

/-! ### `prepare_class` -/

/-- The end of `prepare_class`: without `__prepare__` the namespace is a new dict; otherwise the attribute is read again
and called with `name`, `bases` and the keywords left. -/
def NamespaceIs (W : TWorld σ) (name bases : Ref) (r : Py (Ref × Ref × List (String × Ref)) × σ)
    (kw : List (String × Ref)) (mcs : Ref) (s : σ) : Prop :=
  AttrThen W mcs "__prepare__" s r fun v s =>
    (v = none → r = (.ok (mcs, (W.new .dict s).1, kw), (W.new .dict s).2)) ∧
    (v ≠ none → Then (W.getattr mcs "__prepare__" s) r fun p s => Then (W.call p [name, bases] kw s) r fun ns s =>
      r = (.ok (mcs, ns, kw), s))

/-- `prepare_class` from the candidate `mcs` on: one that is a class for `isinstance` goes through
`_calculate_meta(mcs, bases)`, whose exception, the conflict included, is the outcome; any other candidate stays. -/
def CandidateIs (W : TWorld σ) (fuel : Nat) (name bases : Ref) (r : Py (Ref × Ref × List (String × Ref)) × σ)
    (kw : List (String × Ref)) (mcs : Ref) (s : σ) : Prop :=
  Then (W.isinst mcs .cls s) r fun c s =>
    (c = true → Then (calculateMeta W fuel mcs bases s) r (NamespaceIs W name bases r kw)) ∧
    (c = false → NamespaceIs W name bases r kw mcs s)

/-- `prepare_class` from the keywords on. The candidate is the `metaclass` item, and `bases` is then not looked at; without
one, `type(bases[0])` when `bases` is true and `type` when it is false. The keywords left are the others, in order. -/
def KeywordsIs (W : TWorld σ) (fuel : Nat) (name bases : Ref) (r : Py (Ref × Ref × List (String × Ref)) × σ)
    (kw : List (String × Ref)) (s : σ) : Prop :=
  let left := kw.filter fun p => p.1 ≠ "metaclass"
  (∀ m, kw.lookup "metaclass" = some m → CandidateIs W fuel name bases r left m s) ∧
  (kw.lookup "metaclass" = none → Then (W.truth bases s) r fun t s =>
    (t = true → Then (W.item bases (W.int 0) s) r fun b s => CandidateIs W fuel name bases r left (W.typeOf b s) s) ∧
    (t = false → CandidateIs W fuel name bases r left (W.glob "type") s))

/-- `prepare_class(name, bases, kwds)`: `kwds` `None` counts as no keywords; otherwise they are the items of the new dict
`dict(kwds)`, and nothing else is done with the caller's mapping (`KeywordsIs`, `CandidateIs`, `NamespaceIs` say what
follows). The result is the metaclass, the namespace and that new dict without its `metaclass` item. -/
def PrepareClassIs (f : {σ : Type} → TWorld σ → Nat → Ref → Ref → Ref → EM σ (Ref × Ref × List (String × Ref))) : Prop :=
  ∀ (σ : Type) (W : TWorld σ) (fuel : Nat) (name bases kwds : Ref) (s : σ),
    let r := f W fuel name bases kwds s
    (kwds = W.none → KeywordsIs W fuel name bases r [] s) ∧
    (kwds ≠ W.none → Then (W.dictOf kwds s) r (KeywordsIs W fuel name bases r))

def PrepareClassBody : Prop := PrepareClassIs fun {_} W n nm bs kw => prepareClass W n nm bs kw

/-- The parts of `prepareClass`, for the proof. -/
def prepareTail (W : TWorld σ) (name bases : Ref) (kw : List (String × Ref)) (mcs : Ref) :
    EM σ (Ref × Ref × List (String × Ref)) := do
  if ← hasattr W.toEWorld mcs "__prepare__" then
    let p ← W.getattr mcs "__prepare__"
    let ns ← W.call p [name, bases] kw
    return (mcs, ns, kw)
  else
    let ns ← W.make .dict
    return (mcs, ns, kw)

def prepareCand (W : TWorld σ) (fuel : Nat) (name bases : Ref) (kw : List (String × Ref)) (mcs : Ref) :
    EM σ (Ref × Ref × List (String × Ref)) := do
  if ← W.isinst mcs .cls then
    let mcs ← calculateMeta W fuel mcs bases
    prepareTail W name bases kw mcs
  else prepareTail W name bases kw mcs

def prepareKw (W : TWorld σ) (fuel : Nat) (name bases : Ref) (kw : List (String × Ref)) :
    EM σ (Ref × Ref × List (String × Ref)) :=
  let left := kw.filter fun p => p.1 ≠ "metaclass"
  match kw.lookup "metaclass" with
  | some m => prepareCand W fuel name bases left m
  | none => do
    if ← W.truth bases then
      let b ← W.item bases (W.int 0)
      let t ← W.type b
      prepareCand W fuel name bases left t
    else prepareCand W fuel name bases left (W.glob "type")

theorem prepareKw_eq (W : TWorld σ) (fuel : Nat) (name bases : Ref) (kw : List (String × Ref)) (s : σ) : (do
      let mcs ← candidateE W bases kw
      let kw := kw.filter fun p => p.1 ≠ "metaclass"
      let mcs ← if ← W.isinst mcs .cls then calculateMeta W fuel mcs bases else pure mcs
      if ← hasattr W.toEWorld mcs "__prepare__" then
        let p ← W.getattr mcs "__prepare__"
        let ns ← W.call p [name, bases] kw
        return (mcs, ns, kw)
      else
        let ns ← W.make .dict
        return (mcs, ns, kw) : EM σ (Ref × Ref × List (String × Ref))) s = prepareKw W fuel name bases kw s := by
  have tail : ∀ kw m s, (do
      let mcs ← if ← W.isinst m .cls then calculateMeta W fuel m bases else pure m
      if ← hasattr W.toEWorld mcs "__prepare__" then
        let p ← W.getattr mcs "__prepare__"
        let ns ← W.call p [name, bases] kw
        return (mcs, ns, kw)
      else
        let ns ← W.make .dict
        return (mcs, ns, kw) : EM σ (Ref × Ref × List (String × Ref))) s = prepareCand W fuel name bases kw m s := by
    intro kw m s
    simp only [prepareCand, prepareTail, bind_run]
    rcases W.isinst m .cls s with ⟨_ | _ | _, s⟩ <;> rfl
  simp only [bind_run] at tail
  simp only [prepareKw, candidateE]
  rcases kw.lookup "metaclass" with _ | m <;> dsimp only <;> simp only [bind_run]
  · rcases W.truth bases s with ⟨_ | _ | _, s⟩
    · rfl
    · exact tail _ _ s
    · dsimp only
      simp only [ite_true, bind_run]
      rcases W.item bases (W.int 0) s with ⟨_ | b, s⟩
      · rfl
      · exact tail _ _ s
  · exact tail _ _ s

theorem prepareClass_eq (W : TWorld σ) (fuel : Nat) (name bases kwds : Ref) (s : σ) :
    prepareClass W fuel name bases kwds s =
      if kwds = W.none then prepareKw W fuel name bases [] s
      else (W.dictOf kwds >>= prepareKw W fuel name bases) s := by
  unfold prepareClass
  split
  · exact prepareKw_eq W fuel name bases [] s
  · rw [bind_run, bind_run]
    rcases W.dictOf kwds s with ⟨_ | kw, s⟩
    · rfl
    · exact prepareKw_eq W fuel name bases kw s

theorem prepareClassBody_proven : PrepareClassBody := by
  intro σ W fuel name bases kwds s
  dsimp only
  generalize hR : prepareClass W fuel name bases kwds s = R
  replace hR := hR.symm
  rw [prepareClass_eq] at hR
  have h1 : ∀ kw m s, R = prepareTail W name bases kw m s → NamespaceIs W name bases R kw m s := by
    intro kw m s hR
    unfold NamespaceIs
    refine attr_hasattr hR (fun v s hR => ?_) (fun s hR => ?_)
    rotate_left
    · exact ⟨fun _ => hR, fun h => absurd rfl h⟩
    refine ⟨fun h => (nomatch h), fun _ => ?_⟩
    step; step
    exact hR
  have h2 : ∀ kw m s, R = prepareCand W fuel name bases kw m s → CandidateIs W fuel name bases R kw m s := by
    intro kw m s hR
    simp only [prepareCand] at hR
    refine then_run hR ?_
    intro c s _ hR
    refine ⟨fun h => ?_, fun h => ?_⟩ <;> subst h
    · exact then_run hR fun m s _ hR => h1 kw m s hR
    · exact h1 kw m s hR
  have h3 : ∀ kw s, R = prepareKw W fuel name bases kw s → KeywordsIs W fuel name bases R kw s := by
    intro kw s hR
    simp only [prepareKw] at hR
    refine ⟨fun m h => ?_, fun h => ?_⟩ <;> rw [h] at hR
    · exact h2 _ m s hR
    · refine then_run hR ?_
      intro t s _ hR
      refine ⟨fun h => ?_, fun h => ?_⟩ <;> subst h
      · exact then_run hR fun b s _ hR => h2 _ _ s (by rw [bind_run] at hR; exact hR)
      · exact h2 _ _ s hR
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [ite_eq_left h] at hR
    exact h3 [] s hR
  · rw [ite_eq_right h] at hR
    exact then_run hR fun kw s _ hR => h3 kw s hR

section
variable {W : TWorld σ} {fuel : Nat} {name bases : Ref} {R R' : Py (Ref × Ref × List (String × Ref)) × σ}

theorem namespace_det {kw : List (String × Ref)} {m : Ref} {s : σ} (h : NamespaceIs W name bases R kw m s)
    (h' : NamespaceIs W name bases R' kw m s) : R = R' := by
  refine attr_det h h' ?_
  intro v s h h'
  rcases v with _ | v
  · exact (h.1 rfl).trans (h'.1 rfl).symm
  · replace h := h.2 (by simp)
    replace h' := h'.2 (by simp)
    det; det
    exact h.trans h'.symm

theorem candidate_det {kw : List (String × Ref)} {m : Ref} {s : σ} (h : CandidateIs W fuel name bases R kw m s)
    (h' : CandidateIs W fuel name bases R' kw m s) : R = R' := by
  refine then_det h h' ?_
  intro c s _ h h'
  cases c
  · exact namespace_det (h.2 rfl) (h'.2 rfl)
  · exact then_det (h.1 rfl) (h'.1 rfl) fun m s _ h h' => namespace_det h h'

theorem keywords_det {kw : List (String × Ref)} {s : σ} (h : KeywordsIs W fuel name bases R kw s)
    (h' : KeywordsIs W fuel name bases R' kw s) : R = R' := by
  rcases hm : kw.lookup "metaclass" with _ | m
  · refine then_det (h.2 hm) (h'.2 hm) ?_
    intro t s _ h h'
    cases t
    · exact candidate_det (h.2 rfl) (h'.2 rfl)
    · exact then_det (h.1 rfl) (h'.1 rfl) fun b s _ h h' => candidate_det h h'
  · exact candidate_det (h.1 m hm) (h'.1 m hm)

end

theorem prepareClass_unique {f : {σ : Type} → TWorld σ → Nat → Ref → Ref → Ref → EM σ (Ref × Ref × List (String × Ref))}
    (hf : PrepareClassIs f) (W : TWorld σ) (n : Nat) (nm bs kwds : Ref) (s : σ) :
    f W n nm bs kwds s = prepareClass W n nm bs kwds s := by
  have h := hf σ W n nm bs kwds s
  have h' := prepareClassBody_proven σ W n nm bs kwds s
  by_cases hk : kwds = W.none
  · exact keywords_det (h.1 hk) (h'.1 hk)
  · exact then_det (h.2 hk) (h'.2 hk) fun kw s _ h h' => keywords_det h h'

/-! ### `new_class` -/

/-- `new_class(name, bases, kwds, exec_body)`, in this order: `resolve_bases(bases)`; `prepare_class` with the resolved
bases; `exec_body(ns)`, unless it is `None`, its result dropped; `ns['__orig_bases__'] = bases` with the caller's own
object, exactly when the resolved bases are another object; and the call of the metaclass with `name`, the resolved bases,
the namespace and the keywords left, whose result is the result. An exception of any step is the outcome, no later step
runs, and what `exec_body` did before it raised stays in the state. -/
def NewClassIs (f : {σ : Type} → TWorld σ → Nat → Ref → Ref → Ref → Ref → EM σ Ref) : Prop :=
  ∀ (σ : Type) (W : TWorld σ) (fuel : Nat) (name bases kwds execBody : Ref) (s : σ),
    let r := f W fuel name bases kwds execBody s
    Then (resolveBases W fuel bases s) r fun resolved s =>
      Then (prepareClass W fuel name resolved kwds s) r fun p s =>
        let create (s : σ) : Prop := r = W.call p.1 [name, resolved, p.2.1] p.2.2 s
        let store (s : σ) : Prop :=
          (resolved = bases → create s) ∧
          (resolved ≠ bases → Then (W.setitem p.2.1 (W.str "__orig_bases__") bases s) r fun _ s => create s)
        (execBody = W.none → store s) ∧
        (execBody ≠ W.none → Then (W.call execBody [p.2.1] [] s) r fun _ s => store s)

def NewClassBody : Prop := NewClassIs fun {_} W n nm bs kw b => newClass W n nm bs kw b

theorem newClassBody_proven : NewClassBody := by
  intro σ W fuel name bases kwds b s
  dsimp only
  generalize hR : newClass W fuel name bases kwds b s = R
  replace hR := hR.symm
  simp only [newClass] at hR
  refine then_run hR ?_
  intro rb s _ hR
  refine then_run hR ?_
  rintro ⟨m, ns, kw⟩ s _ hR
  dsimp only at hR ⊢
  have key : ∀ s, R = ((if rb ≠ bases then W.setitem ns (W.str "__orig_bases__") bases else pure ()) >>= fun _ =>
      W.call m [name, rb, ns] kw) s → (rb = bases → R = W.call m [name, rb, ns] kw s) ∧
      (rb ≠ bases → Then (W.setitem ns (W.str "__orig_bases__") bases s) R fun _ s => R = W.call m [name, rb, ns] kw s) := by
    intro s hR
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [ite_eq_right (by simpa using h)] at hR; exact hR
    · rw [ite_eq_left h] at hR; exact then_run hR fun _ s _ h => h
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine key s ?_
    rw [hR]
    subst h
    simp only [ne_eq, not_true_eq_false, ite_false, bind_run]
    split <;> rfl
  · refine then_run (m := W.call b [ns] []) (f := fun _ => (if rb ≠ bases then W.setitem ns (W.str "__orig_bases__") bases else pure ()) >>= fun _ =>
      W.call m [name, rb, ns] kw) ?_ (fun _ s _ h => key s h)
    rw [hR]
    simp only [ne_eq, h, not_false_eq_true, ite_true, bind_run]
    rcases W.call b [ns] [] s with ⟨_ | _, s⟩
    · rfl
    · dsimp only
      split <;> rfl

theorem newClass_unique {f : {σ : Type} → TWorld σ → Nat → Ref → Ref → Ref → Ref → EM σ Ref} (hf : NewClassIs f)
    (W : TWorld σ) (n : Nat) (nm bs kwds b : Ref) (s : σ) : f W n nm bs kwds b s = newClass W n nm bs kwds b s := by
  have h := hf σ W n nm bs kwds b s
  have h' := newClassBody_proven σ W n nm bs kwds b s
  refine then_det h h' ?_
  intro rb s _ h h'
  refine then_det h h' ?_
  intro p s _ h h'
  dsimp only at h h'
  have key : ∀ {R R' : Py Ref × σ} {s : σ}, ((rb = bs → R = W.call p.1 [nm, rb, p.2.1] p.2.2 s) ∧
        (rb ≠ bs → Then (W.setitem p.2.1 (W.str "__orig_bases__") bs s) R fun _ s => R = W.call p.1 [nm, rb, p.2.1] p.2.2 s)) →
      ((rb = bs → R' = W.call p.1 [nm, rb, p.2.1] p.2.2 s) ∧
        (rb ≠ bs → Then (W.setitem p.2.1 (W.str "__orig_bases__") bs s) R' fun _ s => R' = W.call p.1 [nm, rb, p.2.1] p.2.2 s)) →
      R = R' := by
    intro R R' s h h'
    by_cases he : rb = bs
    · exact (h.1 he).trans (h'.1 he).symm
    · exact then_det (h.2 he) (h'.2 he) fun _ s _ h h' => h.trans h'.symm
  by_cases hb : b = W.none
  · exact key (h.1 hb) (h'.1 hb)
  · exact then_det (h.2 hb) (h'.2 hb) fun _ s _ h h' => key h h'

/-! ### `get_original_bases` -/

/-- A step inside `try: ... except AttributeError`: an `AttributeError` leads to the handler `H`, any other exception is
the outcome. -/
def TryThen (W : TWorld σ) (m : Py α × σ) (r : Py β × σ) (H : σ → Prop) (k : α → σ → Prop) : Prop :=
  (∀ e s, m = (.error e, s) → (W.isAttr e = true → H s) ∧ (W.isAttr e = false → r = (.error e, s))) ∧
  ∀ a s, m = (.ok a, s) → k a s

/-- `get_original_bases(cls)`: `cls.__dict__`, its `get`, then `cls.__bases__`, before `get('__orig_bases__', bases)` is
called, whose result is the result. So a missing `__bases__` fails even when `__orig_bases__` is there. An `AttributeError`
of any of the four, the call included, becomes a `TypeError` with `repr(type(cls).__name__)`, whatever quotes and escapes
that has; any other exception comes out as it is, and so does one of that `__name__` or `repr`. -/
def GetOriginalBasesIs (f : {σ : Type} → TWorld σ → Ref → EM σ Ref) : Prop :=
  ∀ (σ : Type) (W : TWorld σ) (cls : Ref) (s : σ),
    let r := f W cls s
    let handler (s : σ) : Prop :=
      Then (W.getattr (W.typeOf cls s) "__name__" s) r fun n s => Then (W.repr n s) r fun q s =>
        r = (.error (.typeError ("Expected an instance of type, not " ++ q)), s)
    TryThen W (W.getattr cls "__dict__" s) r handler fun d s =>
    TryThen W (W.getattr d "get" s) r handler fun get s =>
    TryThen W (W.getattr cls "__bases__" s) r handler fun b s =>
    TryThen W (W.call get [W.str "__orig_bases__", b] [] s) r handler fun o s => r = (.ok o, s)

def GetOriginalBasesBody : Prop := GetOriginalBasesIs fun {_} W c => getOriginalBases W c

theorem try_bind {W : TWorld σ} {m : EM σ α} {f : α → EM σ β} {h : EM σ β} {s : σ} {R : Py β × σ} {H : σ → Prop}
    {k : α → σ → Prop} (hR : R = tryE (m >>= f) W.isAttr h s) (hH : ∀ s, R = h s → H s)
    (hk : ∀ a s, R = tryE (f a) W.isAttr h s → k a s) : TryThen W (m s) R H k := by
  subst hR
  refine ⟨fun e s1 hm => ⟨fun he => hH s1 ?_, fun he => ?_⟩, fun a s1 hm => hk a s1 ?_⟩
  · simp only [tryE_run, bind_run, hm, he, ite_true]
  · simp only [tryE_run, bind_run, hm, he, Bool.false_eq_true, ite_false]
  · simp only [tryE_run, bind_run, hm]

theorem try_det {W : TWorld σ} {m : Py α × σ} {R R' : Py β × σ} {H H' : σ → Prop} {k k' : α → σ → Prop}
    (h : TryThen W m R H k) (h' : TryThen W m R' H' k') (hH : ∀ s, H s → H' s → R = R')
    (hk : ∀ a s, k a s → k' a s → R = R') : R = R' := by
  rcases m with ⟨e | a, s⟩
  · cases he : W.isAttr e
    · exact ((h.1 e s rfl).2 he).trans ((h'.1 e s rfl).2 he).symm
    · exact hH s ((h.1 e s rfl).1 he) ((h'.1 e s rfl).1 he)
  · exact hk a s (h.2 a s rfl) (h'.2 a s rfl)

theorem getOriginalBasesBody_proven : GetOriginalBasesBody := by
  intro σ W cls s
  dsimp only
  generalize hR : getOriginalBases W cls s = R
  replace hR := hR.symm
  simp only [getOriginalBases] at hR
  have hH : ∀ s, R = (W.type cls >>= fun t => W.getattr t "__name__" >>= fun n => W.repr n >>= fun r =>
      raise (.typeError ("Expected an instance of type, not " ++ r))) s →
      Then (W.getattr (W.typeOf cls s) "__name__" s) R fun n s => Then (W.repr n s) R fun q s =>
        R = (.error (.typeError ("Expected an instance of type, not " ++ q)), s) := by
    intro s hR
    rw [bind_run] at hR
    exact then_run hR fun n s _ hR => then_run hR fun q s _ hR => hR
  refine try_bind hR hH fun d s hR => ?_
  refine try_bind hR hH fun g s hR => ?_
  refine try_bind hR hH fun b s hR => ?_
  rw [← bind_pure_run (W.call g _ _)] at hR
  exact try_bind hR hH fun o s hR => hR

theorem getOriginalBases_unique {f : {σ : Type} → TWorld σ → Ref → EM σ Ref} (hf : GetOriginalBasesIs f)
    (W : TWorld σ) (c : Ref) (s : σ) : f W c s = getOriginalBases W c s := by
  have h := hf σ W c s
  have h' := getOriginalBasesBody_proven σ W c s
  have hH := fun {R R' : Py Ref × σ} (s : σ)
      (h : Then (W.getattr (W.typeOf c s) "__name__" s) R fun n s => Then (W.repr n s) R fun q s =>
        R = (.error (.typeError ("Expected an instance of type, not " ++ q)), s))
      (h' : Then (W.getattr (W.typeOf c s) "__name__" s) R' fun n s => Then (W.repr n s) R' fun q s =>
        R' = (.error (.typeError ("Expected an instance of type, not " ++ q)), s)) =>
    then_det h h' fun n s _ h h' => then_det h h' fun q s _ h h' => h.trans h'.symm
  exact try_det h h' hH fun d s h h' => try_det h h' hH fun g s h h' => try_det h h' hH fun b s h h' =>
    try_det h h' hH fun o s h h' => h.trans h'.symm

end

end PyLean.CoreLibs.Misc.Types.Eff

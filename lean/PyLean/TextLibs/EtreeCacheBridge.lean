import PyLean.TextLibs.EtreeCacheSpec

/-!
The depth-first run `evL` yields what the step-by-step run `xrunSels` yields: the same elements
in the same order and the same exception, for every compiled selector list. `xrunSels` is the run
whose steps the `prepare_*` theorems of `EtreeXPathProps.lean` pin, so the elements a lazy,
cache-threading run hands its consumer are the ones those theorems describe.
-/

namespace PyLean.TextLibs.Etree

open PyLean

/-! ## A run over two input lists -/

theorem evLoop_sts_head (B : SSt → XE → BEv) (rec : List SSt → List XE → EOut) :
    ∀ (l : List XE) (st : SSt) (sts : List SSt), ∃ a b, (evLoop B rec st sts l).sts = a :: b := by
  intro l
  induction l with
  | nil => intro st sts; exact ⟨_, _, rfl⟩
  | cons e es ih =>
    intro st sts
    simp only [evLoop]
    split
    · exact ⟨_, _, rfl⟩
    · split
      · exact ⟨_, _, rfl⟩
      · exact ih _ _

theorem evLoop_append (B : SSt → XE → BEv) (rec : List SSt → List XE → EOut) :
    ∀ (l1 l2 : List XE) (st : SSt) (sts : List SSt),
      evLoop B rec st sts (l1 ++ l2) =
        match (evLoop B rec st sts l1).err with
        | some _ => evLoop B rec st sts l1
        | none =>
          let r2 := evLoop B rec ((evLoop B rec st sts l1).sts.headD .none) (evLoop B rec st sts l1).sts.tail l2
          ⟨(evLoop B rec st sts l1).evs ++ r2.evs, r2.err, r2.sts⟩ := by
  intro l1
  induction l1 with
  | nil => intro l2 st sts; simp [evLoop]
  | cons e es ih =>
    intro l2 st sts
    simp only [List.cons_append, evLoop]
    split
    · rfl
    · split
      · rfl
      · rw [ih]
        cases h : (evLoop B rec (B st e).st (rec sts (B st e).ys).sts es).err <;> simp [h, List.append_assoc]

theorem evL_append (N : XNestedE) (root : XE) (sels : List Sel) (sts : List SSt) (l1 l2 : List XE) :
    evL N root sels sts (l1 ++ l2) =
      match (evL N root sels sts l1).err with
      | some _ => evL N root sels sts l1
      | none =>
        let r2 := evL N root sels (evL N root sels sts l1).sts l2
        ⟨(evL N root sels sts l1).evs ++ r2.evs, r2.err, r2.sts⟩ := by
  cases sels with
  | nil => simp [evL]
  | cons s ss =>
    simp only [evL]
    rw [evLoop_append]

theorem evL_nil (N : XNestedE) (root : XE) (sels : List Sel) (sts : List SSt) :
    (evL N root sels sts []).evs = [] ∧ (evL N root sels sts []).err = none := by
  cases sels <;> exact ⟨rfl, rfl⟩

/-! ## Depth first against step by step -/

/-- One step over all its inputs, its state threaded: the yields up to the first exception. -/
def stage (B : SSt → XE → BEv) : SSt → List XE → XGen
  | _, [] => ([], none)
  | st, e :: es =>
    let b := B st e
    match b.err with
    | some x => (b.ys, some x)
    | none => let r := stage B b.st es; (b.ys ++ r.1, r.2)

/-- What a run hands on: its elements and its exception. -/
def oe (r : EOut) : XGen := (outsOf r.evs, r.err)

theorem thenErr_none (g : XGen) : thenErr g none = g := by
  obtain ⟨l, x⟩ := g; cases x <;> rfl

theorem thenErr_thenErr (g : XGen) (a b : Option PyExc) : thenErr (thenErr g a) b = thenErr g (match a with | some x => some x | none => b) := by
  obtain ⟨l, x⟩ := g; cases x <;> cases a <;> rfl

theorem evL_cons (N : XNestedE) (root : XE) (s : Sel) (ss : List Sel) :
    ∀ (es : List XE) (st : SSt) (sts : List SSt),
      oe (evLoop (bodyE N root s) (evL N root ss) st sts es) =
        thenErr (oe (evL N root ss sts (stage (bodyE N root s) st es).1)) (stage (bodyE N root s) st es).2 := by
  intro es
  induction es with
  | nil =>
    intro st sts
    have h := evL_nil N root ss sts
    simp only [evLoop, stage, oe, h.1, h.2]; rfl
  | cons e es ih =>
    intro st sts
    simp only [evLoop, stage]
    generalize hb : bodyE N root s st e = b
    cases hr : (evL N root ss sts b.ys).err with
    | some y =>
      cases hy : b.err with
      | some x =>
        simp only [oe, outsOf_append, outsOf_calls, List.nil_append, thenErr, hr]
      | none =>
        simp only
        rw [evL_append, hr]
        simp only [oe, outsOf_append, outsOf_calls, List.nil_append, thenErr, hr]
    | none =>
      cases hy : b.err with
      | some x =>
        simp only [oe, outsOf_append, outsOf_calls, List.nil_append, thenErr, hr]
      | none =>
        simp only
        rw [evL_append, hr]
        simp only [oe, outsOf_append, outsOf_calls, List.nil_append, List.append_assoc]
        have := ih b.st (evL N root ss sts b.ys).sts
        simp only [oe, thenErr, Prod.mk.injEq] at this
        simp only [thenErr, outsOf_append, Prod.mk.injEq]
        exact ⟨by rw [this.1], this.2⟩

/-! ## Each step, step by step -/

/-- A step `prepare_*` can return: a wildcard step holds a wildcard tag. -/
def selOk : Sel → Bool
  | .childW t | .descW t => isWildcard t
  | _ => true

/-- The nested methods without a cache give the results of the cache-free ones. -/
structure NERel (NE : XNestedE) (N : XNested) : Prop where
  find : ∀ e p, (NE.find e p).2 = N.find e p
  findall : ∀ e t, (NE.findall e t).2 = N.findall e t
  anyNe : ∀ e p v, (NE.anyNe e p v).2 = match N.iterfind e p with
    | .error x => .error x
    | .ok g => anyTextNe N v g
  itertext : NE.itertext = N.itertext

theorem eachGen_append (f : XE → Py (List XE)) (l1 l2 : List XE) :
    eachGen f (l1 ++ l2) = match (eachGen f l1).2 with
      | some _ => eachGen f l1
      | none => ((eachGen f l1).1 ++ (eachGen f l2).1, (eachGen f l2).2) := by
  induction l1 with
  | nil => rfl
  | cons e es ih =>
    simp only [List.cons_append, eachGen]
    cases f e with
    | error x => rfl
    | ok out => simp only [ih]; split <;> simp_all

theorem stage_flat (g : XE → List XE) (f : XE → Py (List XE)) (st : SSt) :
    ∀ es : List XE, stage (fun st e => ⟨[], (eachGen f (g e)).1, (eachGen f (g e)).2, st⟩) st es =
      eachGen f (es.flatMap g) := by
  intro es
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [stage, List.flatMap_cons, eachGen_append, ih]
    cases h : (eachGen f (g e)).2 with
    | none => rfl
    | some v => dsimp only; rw [← h]

theorem stage_pure (g : XE → List XE) (st : SSt) :
    ∀ es : List XE, stage (fun st e => ⟨[], g e, none, st⟩) st es = (es.flatMap g, none) := by
  intro es
  induction es with
  | nil => rfl
  | cons e es ih => simp only [stage, ih, List.flatMap_cons]

theorem testE_eq (NE : XNestedE) (N : XNested) (hN : NERel NE N) (s : Sel) (e : XE) :
    (testE NE s e).2 = predTest N s e := by
  cases s with
  | attrEq k v neg => cases neg <;> rfl
  | hasChild t => simp only [testE, predTest, hN.find]
  | textEq t v neg =>
    cases neg
    · simp only [testE, predTest, hN.itertext]
      split
      · rfl
      · simp only [hN.findall]
    · simp only [testE, predTest, hN.itertext]
      split
      · rfl
      · exact (hN.anyNe e t v).trans rfl
  | _ => rfl

theorem stage_pred (NE : XNestedE) (N : XNested) (hN : NERel NE N) (root : XE) (s : Sel)
    (h : ∀ i, s ≠ .index i) (hc : ∀ t, s ≠ .child t) (hcw : ∀ t, s ≠ .childW t) (hst : s ≠ .star)
    (hse : s ≠ .self) (hp : s ≠ .parent) (hd : ∀ t, s ≠ .desc t) (hdw : ∀ t, s ≠ .descW t) (st : SSt) :
    ∀ es : List XE, stage (bodyE NE root s) st es = eachGen (keepIf (predTest N s)) es := by
  intro es
  induction es with
  | nil => rfl
  | cons e es ih =>
    have hb : bodyE NE root s st e = match (testE NE s e).2 with
        | .error x => ⟨(testE NE s e).1, [], some x, st⟩
        | .ok b => ⟨(testE NE s e).1, if b then [e] else [], none, st⟩ := by
      cases s with
      | index i => exact absurd rfl (h i)
      | child t => exact absurd rfl (hc t)
      | childW t => exact absurd rfl (hcw t)
      | star => exact absurd rfl hst
      | self => exact absurd rfl hse
      | parent => exact absurd rfl hp
      | desc t => exact absurd rfl (hd t)
      | descW t => exact absurd rfl (hdw t)
      | _ => rfl
    simp only [stage, eachGen, keepIf, hb, ← testE_eq NE N hN s e]
    cases (testE NE s e).2 with
    | error x => rfl
    | ok b => cases b <;> simp [ih]

theorem stage_parent (NE : XNestedE) (root : XE) :
    ∀ (es : List XE) (seen : List Nat),
      stage (bodyE NE root .parent) (.seen seen) es = (parentLoop (buildParentMap root) seen es, none) := by
  intro es
  induction es with
  | nil => intro _; rfl
  | cons e es ih =>
    intro seen
    simp only [stage, bodyE, parentLoop]
    cases pmGet (buildParentMap root) e.id with
    | none => simp only [ih]; rfl
    | some p =>
      simp only
      by_cases hp : p.id ∈ seen
      · simp only [hp, ite_true, ih]; rfl
      · simp only [hp, ite_false, ih]; rfl

theorem stage_index (NE : XNestedE) (N : XNested) (hN : NERel NE N) (root : XE) (i : Int) :
    ∀ (es : List XE) (ic : ICache),
      stage (bodyE NE root (.index i)) (.idx ic) es = indexLoop N (buildParentMap root) i ic es := by
  intro es
  induction es with
  | nil => intro _; rfl
  | cons e es ih =>
    intro ic
    simp only [stage, bodyE, indexLoop]
    cases pmGet (buildParentMap root) e.id with
    | none => simp [ih]
    | some parent =>
      simp only
      cases hg : icGet ic (parent.id, e.tag) with
      | some v =>
        simp only [ih, hg]
        cases v with
        | none => rfl
        | some x => simp only [hitOf]; split <;> rfl
      | none =>
        simp only [hN.findall]
        cases N.findall parent e.tag with
        | error x => rfl
        | ok elems =>
          simp only [ih, icGet_append_self ic _ _ hg]
          cases pyIdx elems i with
          | none => rfl
          | some x => simp only [hitOf]; split <;> rfl

theorem prepareTag_ok' (t : S) (h : isWildcard t = true) : ∃ w, prepareTag t = .ok w := by
  have := prepareTag_ok t h
  cases hp : prepareTag t with
  | ok w => exact ⟨w, rfl⟩
  | error x => rw [hp] at this; simp [isErr] at this

/-- One step, step by step, from a context `_SelectorContext` could hold. -/
theorem xrunSel_stage (NE : XNestedE) (N : XNested) (hN : NERel NE N) (ctx : XCtx) (hc : CtxOk ctx)
    (s : Sel) (hs : selOk s = true) (es : List XE) (err : Option PyExc) :
    (xrunSel N ctx s (es, err)).1 = thenErr (stage (bodyE NE ctx.root s) (initSt s) es) err ∧
    CtxOk (xrunSel N ctx s (es, err)).2 ∧ (xrunSel N ctx s (es, err)).2.root = ctx.root := by
  cases s with
  | child t =>
    refine ⟨?_, hc, rfl⟩
    simp only [xrunSel, eachGen_ok]
    rw [show bodyE NE ctx.root (.child t) = fun st e => ⟨[], e.kids.filter (·.tag == .str t), none, st⟩ from rfl,
      stage_pure]
  | childW t =>
    obtain ⟨w, hw⟩ := prepareTag_ok' t hs
    refine ⟨?_, by simp only [xrunSel, hw]; exact hc, by simp only [xrunSel, hw]⟩
    simp only [xrunSel, hw, wildRun]
    rw [show bodyE NE ctx.root (.childW t) = fun st e => ⟨[], (eachGen (keepIf fun x => wildTest w x.tag) e.kids).1,
      (eachGen (keepIf fun x => wildTest w x.tag) e.kids).2, st⟩ by funext st e; simp only [bodyE, hw]]
    rw [stage_flat]
  | star =>
    refine ⟨?_, hc, rfl⟩
    simp only [xrunSel, eachGen_ok]
    rw [show bodyE NE ctx.root .star = fun st e => ⟨[], e.kids, none, st⟩ from rfl, stage_pure]
  | self =>
    refine ⟨?_, hc, rfl⟩
    simp only [xrunSel]
    rw [show bodyE NE ctx.root .self = fun st e => ⟨[], [e], none, st⟩ from rfl, stage_pure]
    simp [thenErr]
  | parent =>
    have hg := getParentMap_ok ctx hc
    refine ⟨?_, ?_, ?_⟩
    · simp only [xrunSel, hg, initSt, stage_parent]; rfl
    · simp only [xrunSel, hg]; exact Or.inr rfl
    · simp only [xrunSel, hg]
  | desc t =>
    refine ⟨?_, hc, rfl⟩
    simp only [xrunSel, eachGen_ok]
    rw [show bodyE NE ctx.root (.desc t) = fun st e => ⟨[], (iterTag e t).filter (·.id ≠ e.id), none, st⟩ from rfl,
      stage_pure]
  | descW t =>
    obtain ⟨w, hw⟩ := prepareTag_ok' t hs
    refine ⟨?_, by simp only [xrunSel, hw]; exact hc, by simp only [xrunSel, hw]⟩
    simp only [xrunSel, hw, wildRun]
    rw [show bodyE NE ctx.root (.descW t) = fun st e =>
      ⟨[], (eachGen (keepIf fun x => wildTest w x.tag) (e.iter.filter (·.id ≠ e.id))).1,
      (eachGen (keepIf fun x => wildTest w x.tag) (e.iter.filter (·.id ≠ e.id))).2, st⟩ by
        funext st e; simp only [bodyE, hw]]
    rw [stage_flat]
  | index i =>
    have hg := getParentMap_ok ctx hc
    refine ⟨?_, ?_, ?_⟩
    · simp only [xrunSel, hg, initSt, stage_index NE N hN]
    · simp only [xrunSel, hg]; exact Or.inr rfl
    · simp only [xrunSel, hg]
  | attrHas k =>
    refine ⟨?_, hc, rfl⟩
    simp only [xrunSel, initSt]
    rw [stage_pred NE N hN _ _ (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ h; cases h)
      (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro _ h; cases h) (by intro _ h; cases h)]
  | attrEq k v n =>
    refine ⟨?_, hc, rfl⟩
    simp only [xrunSel, initSt]
    rw [stage_pred NE N hN _ _ (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ h; cases h)
      (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro _ h; cases h) (by intro _ h; cases h)]
  | hasChild t =>
    refine ⟨?_, hc, rfl⟩
    simp only [xrunSel, initSt]
    rw [stage_pred NE N hN _ _ (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ h; cases h)
      (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro _ h; cases h) (by intro _ h; cases h)]
  | textEq t v n =>
    refine ⟨?_, hc, rfl⟩
    simp only [xrunSel, initSt]
    rw [stage_pred NE N hN _ _ (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ h; cases h)
      (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro _ h; cases h) (by intro _ h; cases h)]

theorem xrunSel_thenErr (N : XNested) (ctx : XCtx) (s : Sel) (es : List XE) (err : Option PyExc) :
    xrunSel N ctx s (es, err) = (thenErr (xrunSel N ctx s (es, none)).1 err, (xrunSel N ctx s (es, none)).2) := by
  cases s with
  | childW t =>
    simp only [xrunSel]
    cases prepareTag t with
    | ok w => simp [wildRun, thenErr_thenErr]
    | error x => rfl
  | descW t =>
    simp only [xrunSel]
    cases prepareTag t with
    | ok w => simp [wildRun, thenErr_thenErr]
    | error x => rfl
  | self => simp [xrunSel, thenErr]
  | parent => simp [xrunSel, thenErr]
  | index i => simp [xrunSel, thenErr_thenErr]
  | _ => simp [xrunSel, thenErr_thenErr]

theorem xrunSels_thenErr (N : XNested) (sels : List Sel) :
    ∀ (ctx : XCtx) (es : List XE) (err : Option PyExc),
      xrunSels N ctx sels (es, err) = thenErr (xrunSels N ctx sels (es, none)) err := by
  induction sels with
  | nil => intro ctx es err; cases err <;> rfl
  | cons s ss ih =>
    intro ctx es err
    simp only [xrunSels]
    rw [xrunSel_thenErr N ctx s es err]
    generalize (xrunSel N ctx s (es, none)) = r
    obtain ⟨⟨l, x⟩, ctx'⟩ := r
    have h : thenErr (l, x) err = (l, match x with | some y => some y | none => err) := rfl
    rw [h, ih ctx' l, ih ctx' l x, thenErr_thenErr]

theorem outsOf_map_out (es : List XE) : outsOf (es.map .out) = es := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [outsOf, ih]

/-- The depth-first run of a compiled chain hands on what the step-by-step run yields. -/
theorem evL_xrunSels (NE : XNestedE) (N : XNested) (hN : NERel NE N) :
    ∀ (sels : List Sel) (ctx : XCtx) (es : List XE), CtxOk ctx → (∀ s ∈ sels, selOk s = true) →
      oe (evL NE ctx.root sels (sels.map initSt) es) = xrunSels N ctx sels (es, none) := by
  intro sels
  induction sels with
  | nil => intro ctx es _ _; simp [oe, evL, xrunSels, outsOf_map_out]
  | cons s ss ih =>
    intro ctx es hc hs
    simp only [evL, List.map_cons, List.headD_cons, List.tail_cons]
    rw [evL_cons]
    obtain ⟨h1, h2, h3⟩ := xrunSel_stage NE N hN ctx hc s (hs s List.mem_cons_self) es none
    simp only [xrunSels]
    generalize hr : xrunSel N ctx s (es, none) = r at h1 h2 h3
    obtain ⟨g, ctx'⟩ := r
    simp only at h1 h2 h3 ⊢
    rw [thenErr_none] at h1
    rw [← h1, xrunSels_thenErr, ← ih ctx' g.1 h2 (fun s hm => hs s (List.mem_cons_of_mem _ hm)), h3]

/-! ## Compiled selectors are well formed -/

theorem applyOp_selOk (t : Tok) (s : Stream) (sel : Sel) (s' : Stream) (h : applyOp t s = .ok (some sel, s')) :
    selOk sel = true := by
  obtain ⟨ty, tag⟩ := t
  unfold applyOp at h
  simp only at h
  split at h
  · cases h; unfold prepareChild; split <;> simp_all [selOk]
  split at h
  · cases h; rfl
  split at h
  · cases h; rfl
  split at h
  · cases h; rfl
  split at h
  · unfold prepareDescendant at h
    split at h
    · cases h
    · cases h
    · split at h
      · cases h; rfl
      · split at h
        · cases h; split <;> simp_all [selOk]
        · cases h
  split at h
  · rw [preparePredicate_eq] at h
    unfold predCompileSpec at h
    split at h
    · dsimp only at h
      split at h
      · rename_i hp; cases h
        have := predSelect_isPred _ _ _ hp
        cases sel <;> simp_all [selOk, IsPred]
      · cases h
    · split at h <;> cases h
  · cases h

theorem step_ok {acc : List (Option Sel)} (hacc : ∀ x ∈ acc, ∀ y, x = some y → selOk y = true)
    {t : Tok} {s : Stream} {sel : Option Sel} {s' : Stream} (ha : applyOp t s = .ok (sel, s')) :
    ∀ x ∈ acc ++ [sel], ∀ y, x = some y → selOk y = true := by
  intro x hx y hy
  rcases List.mem_append.1 hx with hx | hx
  · exact hacc x hx y hy
  · simp only [List.mem_singleton] at hx
    subst hx hy
    exact applyOp_selOk _ _ _ _ ha

theorem compileSpec_selOk {t : Tok} {s : Stream} {acc : List (Option Sel)} {r : Py (List (Option Sel))}
    (h : CompileSpec t s acc r) (hacc : ∀ x ∈ acc, ∀ y, x = some y → selOk y = true) :
    ∀ sels, r = .ok sels → ∀ x ∈ sels, ∀ y, x = some y → selOk y = true := by
  induction h with
  | opErr _ => intro sels h; cases h
  | done ha _ => intro sels h; cases h; exact step_ok hacc ha
  | nextErr _ _ => intro sels h; cases h
  | step ha _ _ _ ih => exact ih (step_ok hacc ha)
  | slashDone ha _ _ _ => intro sels h; cases h; exact step_ok hacc ha
  | slashErr _ _ _ _ => intro sels h; cases h
  | slash ha _ _ _ _ ih => exact ih (step_ok hacc ha)

theorem allSome_mem (l : List (Option Sel)) (ss : List Sel) (h : allSome l = some ss) (y : Sel) (hy : y ∈ ss) :
    some y ∈ l := by
  induction l generalizing ss with
  | nil => simp [allSome] at h; subst h; cases hy
  | cons x xs ih =>
    cases x with
    | none => simp [allSome] at h
    | some z =>
      simp only [allSome] at h
      cases hr : allSome xs with
      | none => rw [hr] at h; cases h
      | some r =>
        rw [hr] at h; simp only [Option.map_some, Option.some.injEq] at h
        subst h
        rcases List.mem_cons.1 hy with h | h
        · subst h; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih r hr h)

theorem compileSels_selOk (path : S) (ns : List (S × S)) (l : List (Option Sel))
    (hc : compileSels path ns = .ok (some l)) : ∀ x ∈ l, ∀ y, x = some y → selOk y = true := by
  by_cases hh : path.head? = some (ch '/')
  · rw [(compile_proven path ns).1 hh] at hc; cases hc
  · have h2 := (compile_proven path ns).2 hh
    revert h2
    cases hn : (xpathTokenizer path ns).next with
    | error e => intro h2; rw [h2] at hc; cases hc
    | ok o =>
      cases o with
      | none => intro h2; rw [h2] at hc; cases hc
      | some p =>
        obtain ⟨t, st⟩ := p
        intro h2
        obtain ⟨⟨r, hr⟩, hall⟩ := h2
        rw [hall r hr] at hc
        cases r with
        | error e => cases hc
        | ok l' =>
          simp only [Except.map, Except.ok.injEq, Option.some.injEq] at hc
          subst hc
          exact compileSpec_selOk hr (fun _ h => by cases h) l' rfl

theorem iterfindPath_selOk (path : S) (ns : List (S × S)) (sels : List Sel)
    (h : iterfindPath path ns = .ok (.gen sels)) : ∀ s ∈ sels, selOk s = true := by
  rw [iterfindPath_eq] at h
  cases hc : compileSels (normPath path) ns with
  | error e => rw [hc] at h; cases h
  | ok o =>
    rw [hc] at h
    cases o with
    | none => cases h
    | some l =>
      simp only [selsOut] at h
      cases ha : allSome l with
      | none => rw [ha] at h; cases h
      | some ss =>
        rw [ha] at h; cases h
        intro s hs
        exact compileSels_selOk _ ns l hc (some s) (allSome_mem l _ ha s hs) s rfl

/-! ## The cache-free call against `epRun` -/

/-- A cache-free call and the step-by-step call give the same outcome. -/
def CallAgree : CallE → XRes → Prop
  | .err _ x, .err y => x = y
  | .none _, .none => True
  | .ran evs x, .gen g => (outsOf evs, x) = g
  | _, _ => False

theorem cutAt_stopped (stop : XE → Bool) (evs : List Ev) : (cutAt stop evs).2 = (outsOf evs).any stop := by
  induction evs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | call k => simp only [cutAt, outsOf, ih]
    | out e =>
      simp only [cutAt, outsOf, List.any_cons]
      by_cases hs : stop e = true <;> simp [hs, ih]

theorem cutAt_never (evs : List Ev) : cutAt (fun _ => false) evs = (evs, false) := by
  induction evs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [cutAt, ih]

theorem cutAt_first_head (evs : List Ev) :
    (outsOf (cutAt (fun _ => true) evs).1).head? = (outsOf evs).head? := by
  induction evs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [cutAt, outsOf, ih]

theorem findOf_ran (evs : List Ev) (x : Option PyExc) :
    findOf (consume (fun _ => true) (.ran evs x)).1 = epFind (.gen (outsOf evs, x)) := by
  simp only [consume, findOf, epFind]
  have hh := cutAt_first_head evs
  have hs := cutAt_stopped (fun _ => true) evs
  cases ho : outsOf evs with
  | cons e es =>
    rw [ho] at hh hs
    cases hc : outsOf (cutAt (fun _ => true) evs).1 with
    | nil => rw [hc] at hh; cases hh
    | cons e' es' => rw [hc] at hh; simp at hh; rw [hh]
  | nil =>
    rw [ho] at hh hs
    cases hc : outsOf (cutAt (fun _ => true) evs).1 with
    | cons e' es' => rw [hc] at hh; cases hh
    | nil => simp only [hs, List.any_nil, haltOf, Bool.false_eq_true, ite_false]; cases x <;> rfl

theorem nested_agree (K : EKind) (call : XE → S → CallE) (rec : XE → S → XRes)
    (h : ∀ e p, CallAgree (call e p) (rec e p)) : NERel (nestedE K call) (nestedOf K rec) := by
  refine ⟨?_, ?_, ?_, rfl⟩
  · intro e p
    simp only [nestedE, nestedOf]
    split
    · rfl
    · have := h e p
      revert this
      cases call e p <;> cases rec e p <;> simp only [CallAgree, false_imp_iff, imp_self] <;> intro h1
      · subst h1; rfl
      · rfl
      · subst h1; exact findOf_ran _ _
  · intro e t
    cases t with
    | fn k => rfl
    | str p =>
      simp only [nestedE, nestedOf]
      split
      · rfl
      · have := h e p
        revert this
        cases call e p <;> cases rec e p <;> simp only [CallAgree, false_imp_iff, imp_self] <;> intro h1
        · subst h1; rfl
        · rfl
        · subst h1
          simp only [consume, cutAt_never, findallOf, epFindall, haltOf, Bool.false_eq_true, ite_false]
          rename_i evs x
          cases x <;> rfl
  · intro e p v
    simp only [nestedE, nestedOf]
    have := h e p
    revert this
    cases call e p <;> cases rec e p <;> simp only [CallAgree, false_imp_iff, imp_self] <;> intro h1
    · subst h1; rfl
    · rfl
    · subst h1
      rename_i evs x
      simp only [consume, anyOf, anyTextNe_eq, haltOf, cutAt_stopped]
      by_cases ha : (outsOf evs).any (fun x => decide (itertextK K x ≠ v)) = true
      · simp only [ha, ite_true]
      · simp only [ha, Bool.false_eq_true, ite_false]
        cases x <;> rfl

/-- At every fuel, the cache-free call yields what `epRun` (the step-by-step run the `prepare_*`
theorems pin) yields. -/
theorem evCall_agree (f : Nat) : ∀ (K : EKind) (elem : XE) (path : S) (ns : List (S × S)),
    CallAgree (evCall f K elem path ns) (epRun f K elem path ns) := by
  induction f with
  | zero => intro _ _ _ _; exact rfl
  | succ f ih =>
    intro K elem path ns
    have hN := nested_agree K (fun e p => evCall f K e p []) (fun e p => epRun f K e p []) (fun e p => ih K e p [])
    simp only [evCall, epRun, runOut]
    cases hp : iterfindPath path ns with
    | error e => exact rfl
    | ok o =>
      cases o with
      | none => trivial
      | gen sels =>
        show (outsOf (Ev.call (path, ns) :: _), _) = _
        have := evL_xrunSels _ _ hN sels (selectorContext elem) [elem] (Or.inl rfl) (iterfindPath_selOk path ns sels hp)
        simp only [oe] at this
        simp only [outsOf]
        exact this

end PyLean.TextLibs.Etree

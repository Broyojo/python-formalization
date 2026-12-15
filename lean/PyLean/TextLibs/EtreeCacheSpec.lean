import PyLean.TextLibs.EtreeCache
import PyLean.TextLibs.EtreeCompileSpec

/-!
A cache-free description of an ElementPath run, and the theorem that the cache-threading model
(`EtreeCache.lean`) is exactly that description plus `_cache` updated, call by call, by the
cache rule `newCache`.

`evL` runs a chain to its end without a cache and without a consumer, and records an event
trace: `call k` for each ElementPath compile a nested call makes (its path and namespaces), and
`out e` for each element the chain yields, in the order they happen. A consumer that stops is
the prefix of that trace up to the element it stops at (`cutAt`): `next()` stops at the first
`out`, `list()` never stops. `_cache` after a call is `newCache` applied to the calls of that
prefix in order (`foldC`), starting from the cache the call began with.
-/

namespace PyLean.TextLibs.Etree

open PyLean

/-- A compile key: the path and the namespaces an ElementPath call passes. -/
abbrev Key := S × List (S × S)

/-- `_cache` after compiles of `ks`, in order, each by the cache rule of `iterfind`. -/
def foldC (c : XCache) (ks : List Key) : XCache := ks.foldl (fun c k => newCache c k.1 k.2) c

/-- An event of a run. -/
inductive Ev where
  | call (k : Key)
  | out (e : XE)

def callsOf : List Ev → List Key
  | [] => []
  | .call k :: r => k :: callsOf r
  | .out _ :: r => callsOf r

def outsOf : List Ev → List XE
  | [] => []
  | .call _ :: r => outsOf r
  | .out e :: r => e :: outsOf r

/-- The events a consumer sees before it stops: up to and including the first `out e` with
`stop e`, and whether it stopped. -/
def cutAt (stop : XE → Bool) : List Ev → List Ev × Bool
  | [] => ([], false)
  | .call k :: r => let x := cutAt stop r; (.call k :: x.1, x.2)
  | .out e :: r => if stop e then ([.out e], true) else let x := cutAt stop r; (.out e :: x.1, x.2)

/-- How the consumer's run ends. -/
def haltOf (stopped : Bool) (x : Option PyExc) : Halt :=
  if stopped then .stop else match x with
    | some x => .raise x
    | none => .more

/-- The nested element methods, without a cache: their compile keys and their result. -/
structure XNestedE where
  find : XE → S → List Key × Py (Option XE)
  findall : XE → XTag → List Key × Py (List XE)
  anyNe : XE → S → S → List Key × Py Bool
  itertext : XE → S

def testE (N : XNestedE) (s : Sel) (e : XE) : List Key × Py Bool :=
  match s with
  | .attrHas key => ([], .ok (e.get key ≠ none))
  | .attrEq key value false => ([], .ok (e.get key = some value))
  | .attrEq key value true => ([], .ok (match e.get key with | some a => a ≠ value | none => false))
  | .hasChild tag => let r := N.find e tag; (r.1, r.2.map Option.isSome)
  | .textEq tag value false =>
    if tag = [] then ([], .ok (N.itertext e = value))
    else let r := N.findall e (.str tag); (r.1, r.2.map fun es => es.any (N.itertext · == value))
  | .textEq tag value true =>
    if tag = [] then ([], .ok (N.itertext e ≠ value))
    else N.anyNe e tag value
  | _ => ([], .ok false)

/-- One input element through one step: the compile keys of its nested calls, its yields, the
exception after them, the step's state. -/
structure BEv where
  cs : List Key
  ys : List XE
  err : Option PyExc
  st : SSt

def bodyE (N : XNestedE) (root : XE) (s : Sel) (st : SSt) (e : XE) : BEv :=
  match s with
  | .child tag => ⟨[], e.kids.filter (·.tag == .str tag), none, st⟩
  | .childW tag => match prepareTag tag with
    | .ok w => let r := eachGen (keepIf fun x => wildTest w x.tag) e.kids; ⟨[], r.1, r.2, st⟩
    | .error x => ⟨[], [], some x, st⟩
  | .star => ⟨[], e.kids, none, st⟩
  | .self => ⟨[], [e], none, st⟩
  | .parent => match st with
    | .seen seen => match pmGet (buildParentMap root) e.id with
      | none => ⟨[], [], none, st⟩
      | some p => if p.id ∈ seen then ⟨[], [], none, st⟩ else ⟨[], [p], none, .seen (seen ++ [p.id])⟩
    | _ => ⟨[], [], none, st⟩
  | .desc tag => ⟨[], (iterTag e tag).filter (·.id ≠ e.id), none, st⟩
  | .descW tag => match prepareTag tag with
    | .ok w => let r := eachGen (keepIf fun x => wildTest w x.tag) (e.iter.filter (·.id ≠ e.id)); ⟨[], r.1, r.2, st⟩
    | .error x => ⟨[], [], some x, st⟩
  | .index i => match st with
    | .idx ic => match pmGet (buildParentMap root) e.id with
      | none => ⟨[], [], none, st⟩
      | some parent =>
        match icGet ic (parent.id, e.tag) with
        | some v => ⟨[], hitOf v e, none, st⟩
        | none =>
          let r := N.findall parent e.tag
          match r.2 with
          | .error x => ⟨r.1, [], some x, st⟩
          | .ok elems => ⟨r.1, hitOf (pyIdx elems i) e, none, .idx (ic ++ [((parent.id, e.tag), pyIdx elems i)])⟩
    | _ => ⟨[], [], none, st⟩
  | s => let r := testE N s e
    match r.2 with
    | .error x => ⟨r.1, [], some x, st⟩
    | .ok b => ⟨r.1, if b then [e] else [], none, st⟩

/-- A chain run to its end: its events, its exception, the steps' states. -/
structure EOut where
  evs : List Ev
  err : Option PyExc
  sts : List SSt

def evLoop (B : SSt → XE → BEv) (rec : List SSt → List XE → EOut) : SSt → List SSt → List XE → EOut
  | st, sts, [] => ⟨[], none, st :: sts⟩
  | st, sts, e :: es =>
    let b := B st e
    let r := rec sts b.ys
    match r.err with
    | some x => ⟨b.cs.map .call ++ r.evs, some x, b.st :: r.sts⟩
    | none => match b.err with
      | some x => ⟨b.cs.map .call ++ r.evs, some x, b.st :: r.sts⟩
      | none => let r2 := evLoop B rec b.st r.sts es; ⟨b.cs.map .call ++ r.evs ++ r2.evs, r2.err, r2.sts⟩

def evL (N : XNestedE) (root : XE) : List Sel → List SSt → List XE → EOut
  | [], sts, es => ⟨es.map .out, none, sts⟩
  | s :: ss, sts, es => evLoop (bodyE N root s) (evL N root ss) (sts.headD .none) sts.tail es

/-- An ElementPath call without a cache: `iterfind` raised or returned `None` (after its own
compile, if fuel allowed one), or its generator ran to the end. -/
inductive CallE where
  | err (ks : List Key) (x : PyExc)
  | none (ks : List Key)
  | ran (evs : List Ev) (x : Option PyExc)

/-- A consumer `stop` on a call: what it gets, and the compile keys of the events it consumed. -/
def consume (stop : XE → Bool) : CallE → CallR × List Key
  | .err ks x => (.err x, ks)
  | .none ks => (.none, ks)
  | .ran evs x => let cu := cutAt stop evs; (.ran (outsOf cu.1) (haltOf cu.2 x), callsOf cu.1)

def nestedE (K : EKind) (call : XE → S → CallE) : XNestedE where
  find e p :=
    if K = .c ∧ checkpath p = false then ([], .ok (e.kids.find? (·.tag == .str p)))
    else let r := consume (fun _ => true) (call e p); (r.2, findOf r.1)
  findall e t := match t with
    | .fn _ => ([], .error (.typeError "'function' object is not subscriptable"))
    | .str p => if K = .c ∧ checkpath p = false then ([], .ok (e.kids.filter (·.tag == .str p)))
      else let r := consume (fun _ => false) (call e p); (r.2, findallOf r.1)
  anyNe e p v := let r := consume (fun x => decide (itertextK K x ≠ v)) (call e p); (r.2, anyOf r.1)
  itertext e := itertextK K e

/-- `ElementPath.iterfind(elem, path, namespaces)` without a cache, run to its end. -/
def evCall : Nat → EKind → XE → S → List (S × S) → CallE
  | 0, _, _, _, _ => .err [] .modelFuel
  | f + 1, K, elem, path, ns =>
    match iterfindPath path ns with
    | .error e => .err [(path, ns)] e
    | .ok .none => .none [(path, ns)]
    | .ok (.gen sels) =>
      let r := evL (nestedE K (fun e p => evCall f K e p [])) elem sels (sels.map initSt) [elem]
      .ran (.call (path, ns) :: r.evs) r.err

/-! ## Lemmas on traces -/

theorem foldC_nil (c : XCache) : foldC c [] = c := rfl

theorem foldC_append (c : XCache) (a b : List Key) : foldC c (a ++ b) = foldC (foldC c a) b := by
  unfold foldC; rw [List.foldl_append]

theorem foldC_cons (c : XCache) (k : Key) (ks : List Key) : foldC c (k :: ks) = foldC (newCache c k.1 k.2) ks := rfl

theorem callsOf_append (a b : List Ev) : callsOf (a ++ b) = callsOf a ++ callsOf b := by
  induction a with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [callsOf, ih]

theorem outsOf_append (a b : List Ev) : outsOf (a ++ b) = outsOf a ++ outsOf b := by
  induction a with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [outsOf, ih]

theorem callsOf_calls (cs : List Key) : callsOf (cs.map .call) = cs := by
  induction cs with
  | nil => rfl
  | cons x xs ih => simp [callsOf, ih]

theorem outsOf_calls (cs : List Key) : outsOf (cs.map .call) = [] := by
  induction cs with
  | nil => rfl
  | cons x xs ih => simp [outsOf, ih]

theorem cutAt_false (stop : XE → Bool) (l : List Ev) (h : (cutAt stop l).2 = false) : (cutAt stop l).1 = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | call k => simp only [cutAt] at h ⊢; rw [ih h]
    | out e =>
      simp only [cutAt] at h ⊢
      by_cases hs : stop e = true
      · rw [if_pos hs] at h; cases h
      · rw [if_neg hs] at h ⊢; rw [ih h]

theorem cutAt_append (stop : XE → Bool) (a b : List Ev) :
    cutAt stop (a ++ b) = if (cutAt stop a).2 then cutAt stop a else (a ++ (cutAt stop b).1, (cutAt stop b).2) := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | call k =>
      simp only [List.cons_append, cutAt, ih]
      by_cases h : (cutAt stop xs).2 = true <;> simp [h]
    | out e =>
      simp only [List.cons_append, cutAt]
      by_cases hs : stop e = true
      · simp [hs]
      · simp only [hs, ih]
        by_cases h : (cutAt stop xs).2 = true <;> simp [h]

theorem cutAt_calls (stop : XE → Bool) (cs : List Key) : cutAt stop (cs.map .call) = (cs.map .call, false) := by
  induction cs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, cutAt, ih]

theorem cutAt_calls_append (stop : XE → Bool) (cs : List Key) (b : List Ev) :
    cutAt stop (cs.map .call ++ b) = (cs.map .call ++ (cutAt stop b).1, (cutAt stop b).2) := by
  rw [cutAt_append, cutAt_calls]; rfl

theorem deliver_eq (stop : XE → Bool) (es : List XE) :
    deliver stop es = (outsOf (cutAt stop (es.map .out)).1, haltOf (cutAt stop (es.map .out)).2 none) ∧
    callsOf (cutAt stop (es.map .out)).1 = [] := by
  induction es with
  | nil => exact ⟨rfl, rfl⟩
  | cons e es ih =>
    simp only [deliver, List.map_cons, cutAt]
    by_cases hs : stop e = true
    · rw [if_pos hs, if_pos hs]; exact ⟨rfl, rfl⟩
    · rw [if_neg hs, if_neg hs]
      refine ⟨?_, ih.2⟩
      rw [ih.1]; rfl

/-! ## Coherence is kept by every compile -/

theorem nodup_of_key (p : S) (ns ns' : List (S × S)) (h' : NodupKeys ns')
    (hk : cacheKey p ns' = cacheKey p ns) : NodupKeys ns := by
  unfold cacheKey at hk
  simp only [Prod.mk.injEq, true_and] at hk
  by_cases h1 : ns = []
  · subst h1; exact List.nodup_nil
  · by_cases h2 : ns' = []
    · rw [if_pos h2, if_neg h1] at hk
      have hl : ns.length = 0 := by
        have := congrArg List.length hk
        simp only [sortItems, List.length_mergeSort, List.length_nil] at this
        omega
      exact absurd (List.eq_nil_of_length_eq_zero hl) h1
    · rw [if_neg h1, if_neg h2] at hk
      have hp1 : (sortItems ns').Perm ns' := List.mergeSort_perm _ _
      have hp2 : (sortItems ns).Perm ns := List.mergeSort_perm _ _
      have hp : ns'.Perm ns := hp1.symm.trans (by rw [hk]; exact hp2)
      exact (List.Perm.nodup_iff (hp.map Prod.fst)).1 h'

theorem newCache_coherent (c : XCache) (path : S) (ns : List (S × S)) (hc : Coherent c) :
    Coherent (newCache c path ns) := by
  unfold newCache
  cases hg : cacheGet c (cacheKey (normPath path) ns) with
  | some _ => exact hc
  | none =>
    simp only
    have hc0 : Coherent (if c.length > 100 then [] else c) := by
      by_cases hl : c.length > 100
      · rw [if_pos hl]; intro k sels hm; cases hm
      · rw [if_neg hl]; exact hc
    cases hcs : compileSels (normPath path) ns with
    | error e => exact hc0
    | ok o =>
      cases o with
      | none => exact hc0
      | some sels =>
        intro k s hm ns' hn' hk
        rcases List.mem_append.1 hm with hm | hm
        · exact hc0 k s hm ns' hn' hk
        · simp only [List.mem_singleton, Prod.mk.injEq] at hm
          obtain ⟨rfl, rfl⟩ := hm
          have hk' : cacheKey (normPath path) ns' = cacheKey (normPath path) ns := hk
          have hn := nodup_of_key _ ns ns' hn' hk'
          show compileSels (normPath path) ns' = _
          rw [compileSels_congr _ ns ns' (cacheKey_lookup _ ns ns' hn hn' hk'), hcs]

theorem foldC_coherent (c : XCache) (ks : List Key) (hc : Coherent c) : Coherent (foldC c ks) := by
  induction ks generalizing c with
  | nil => exact hc
  | cons k ks ih => exact ih _ (newCache_coherent c k.1 k.2 hc)

/-! ## The cache-threading run is the trace with `newCache` folded over it -/

/-- The nested methods agree: the threaded one returns the cache-free result and folds its
compile keys into the cache. -/
structure NRel (NM : XNestedS) (NE : XNestedE) : Prop where
  find : ∀ e p c, Coherent c → NM.find e p c = ((NE.find e p).2, foldC c (NE.find e p).1)
  findall : ∀ e t c, Coherent c → NM.findall e t c = ((NE.findall e t).2, foldC c (NE.findall e t).1)
  anyNe : ∀ e p v c, Coherent c → NM.anyNe e p v c = ((NE.anyNe e p v).2, foldC c (NE.anyNe e p v).1)
  itertext : NM.itertext = NE.itertext

theorem testM_rel (NM : XNestedS) (NE : XNestedE) (hN : NRel NM NE) (s : Sel) (e : XE) (c : XCache)
    (hc : Coherent c) : testM NM s e c = ((testE NE s e).2, foldC c (testE NE s e).1) := by
  cases s with
  | attrEq k v neg => cases neg <;> rfl
  | hasChild tag => simp only [testM, testE, hN.find e tag c hc]
  | textEq tag value neg =>
    cases neg
    · simp only [testM, testE, hN.itertext]
      split
      · rfl
      · simp only [hN.findall e (.str tag) c hc]
    · simp only [testM, testE, hN.itertext]
      split
      · rfl
      · exact hN.anyNe e tag value c hc
  | _ => rfl

/-- One step on one element. -/
def BRel (B : SSt → XE → XCache → BOut) (BE : SSt → XE → BEv) : Prop :=
  ∀ st e c, Coherent c → B st e c = ⟨(BE st e).ys, (BE st e).err, (BE st e).st, foldC c (BE st e).cs⟩

theorem body_rel (NM : XNestedS) (NE : XNestedE) (hN : NRel NM NE) (root : XE) (s : Sel) :
    BRel (bodyM NM root s) (bodyE NE root s) := by
  intro st e c hc
  cases s with
  | child t => rfl
  | childW t => simp only [bodyM, bodyE]; cases prepareTag t <;> rfl
  | star => rfl
  | self => rfl
  | parent =>
    cases st with
    | seen seen =>
      simp only [bodyM, bodyE]
      cases pmGet (buildParentMap root) e.id with
      | none => rfl
      | some p => simp only; split <;> rfl
    | _ => rfl
  | desc t => rfl
  | descW t => simp only [bodyM, bodyE]; cases prepareTag t <;> rfl
  | index i =>
    cases st with
    | idx ic =>
      simp only [bodyM, bodyE]
      cases pmGet (buildParentMap root) e.id with
      | none => rfl
      | some parent =>
        simp only
        cases icGet ic (parent.id, e.tag) with
        | some v => rfl
        | none =>
          simp only [hN.findall parent e.tag c hc]
          cases (NE.findall parent e.tag).2 <;> rfl
    | _ => rfl
  | attrHas k =>
    simp only [bodyM, bodyE, testM_rel NM NE hN _ e c hc]
    cases (testE NE (.attrHas k) e).2 <;> rfl
  | attrEq k v n =>
    simp only [bodyM, bodyE, testM_rel NM NE hN _ e c hc]
    cases (testE NE (.attrEq k v n) e).2 <;> rfl
  | hasChild t =>
    simp only [bodyM, bodyE, testM_rel NM NE hN _ e c hc]
    cases (testE NE (.hasChild t) e).2 <;> rfl
  | textEq t v n =>
    simp only [bodyM, bodyE, testM_rel NM NE hN _ e c hc]
    cases (testE NE (.textEq t v n) e).2 <;> rfl

/-- A run under consumer `stop` from cache `c` against the run to the end. -/
def PRel (stop : XE → Bool) (c : XCache) (P : POut) (E : EOut) : Prop :=
  P.outs = outsOf (cutAt stop E.evs).1 ∧ P.halt = haltOf (cutAt stop E.evs).2 E.err ∧
  P.c = foldC c (callsOf (cutAt stop E.evs).1) ∧ ((cutAt stop E.evs).2 = false → P.sts = E.sts)

theorem loop_rel (stop : XE → Bool) (B : SSt → XE → XCache → BOut) (BE : SSt → XE → BEv)
    (hB : BRel B BE) (rec : List SSt → List XE → XCache → POut) (recE : List SSt → List XE → EOut)
    (hrec : ∀ sts ys c, Coherent c → PRel stop c (rec sts ys c) (recE sts ys)) :
    ∀ (es : List XE) (st : SSt) (sts : List SSt) (c : XCache), Coherent c →
      PRel stop c (pushLoop B rec st sts es c) (evLoop BE recE st sts es) := by
  intro es
  induction es with
  | nil => intro st sts c _; exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
  | cons e es ih =>
    intro st sts c hc
    have hb := hB st e c hc
    have hc1 := foldC_coherent c (BE st e).cs hc
    obtain ⟨ho, hh, hcc, hs⟩ := hrec sts (BE st e).ys _ hc1
    generalize hr : rec sts (BE st e).ys (foldC c (BE st e).cs) = r at ho hh hcc hs
    generalize hre : recE sts (BE st e).ys = re at ho hh hcc hs
    simp only [pushLoop, evLoop, hb, hr, hre]
    by_cases hcut : (cutAt stop re.evs).2 = true
    · -- the consumer stopped inside this element's yields
      have hh' : r.halt = .stop := by rw [hh, hcut]; rfl
      have hgoal : ∀ (E : EOut), (∃ tl, E.evs = (BE st e).cs.map Ev.call ++ re.evs ++ tl) →
          PRel stop c ⟨r.outs, .stop, (BE st e).st :: r.sts, r.c⟩ E := by
        rintro E ⟨tl, htl⟩
        have hcE : cutAt stop E.evs = ((BE st e).cs.map Ev.call ++ (cutAt stop re.evs).1, true) := by
          rw [htl, List.append_assoc, cutAt_calls_append, cutAt_append, if_pos hcut, hcut]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hcE]; simp only [outsOf_append, outsOf_calls, List.nil_append, ho]
        · rw [hcE]; rfl
        · rw [hcE]; simp only [callsOf_append, callsOf_calls, foldC_append, hcc]
        · rw [hcE]; intro h; cases h
      rw [hh']
      cases hx : re.err with
      | some x => dsimp only; refine hgoal _ ⟨[], ?_⟩; simp
      | none =>
        cases hy : (BE st e).err with
        | some x => dsimp only; refine hgoal _ ⟨[], ?_⟩; simp
        | none => dsimp only; exact hgoal _ ⟨(evLoop BE recE (BE st e).st re.sts es).evs, rfl⟩
    · have hf : (cutAt stop re.evs).2 = false := by simpa using hcut
      have hcu := cutAt_false stop re.evs hf
      rw [hcu] at ho hcc
      have hst := hs hf
      have hpre : cutAt stop ((BE st e).cs.map Ev.call ++ re.evs) = ((BE st e).cs.map Ev.call ++ re.evs, false) := by
        rw [cutAt_calls_append, hcu, hf]
      cases hx : re.err with
      | some x =>
        have hh' : r.halt = .raise x := by rw [hh, hf, hx]; rfl
        rw [hh']
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [hpre]
        · simp only [outsOf_append, outsOf_calls, List.nil_append, ho]
        · rfl
        · simp only [callsOf_append, callsOf_calls, foldC_append, hcc]
        · intro _; rw [hst]
      | none =>
        have hh' : r.halt = .more := by rw [hh, hf, hx]; rfl
        rw [hh']
        cases hy : (BE st e).err with
        | some x =>
          refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [hpre]
          · simp only [outsOf_append, outsOf_calls, List.nil_append, ho]
          · rfl
          · simp only [callsOf_append, callsOf_calls, foldC_append, hcc]
          · intro _; rw [hst]
        | none =>
          simp only
          have hc2 : Coherent r.c := by rw [hcc]; exact foldC_coherent _ _ hc1
          rw [hst]
          obtain ⟨ho2, hh2, hcc2, hs2⟩ := ih (BE st e).st re.sts r.c hc2
          have hcE : cutAt stop ((BE st e).cs.map Ev.call ++ re.evs ++
              (evLoop BE recE (BE st e).st re.sts es).evs) =
              ((BE st e).cs.map Ev.call ++ re.evs ++ (cutAt stop (evLoop BE recE (BE st e).st re.sts es).evs).1,
               (cutAt stop (evLoop BE recE (BE st e).st re.sts es).evs).2) := by
            rw [cutAt_append, hpre]; rfl
          refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [hcE]
          · simp only [outsOf_append, outsOf_calls, List.nil_append, ho, ho2]
          · exact hh2
          · rw [hcc2, hcc]
            simp only [callsOf_append, callsOf_calls, foldC_append]
          · exact hs2

theorem chain_rel (NM : XNestedS) (NE : XNestedE) (hN : NRel NM NE) (root : XE) (stop : XE → Bool) :
    ∀ (sels : List Sel) (sts : List SSt) (es : List XE) (c : XCache), Coherent c →
      PRel stop c (pushL NM root stop sels sts es c) (evL NE root sels sts es) := by
  intro sels
  induction sels with
  | nil =>
    intro sts es c _
    have hd := deliver_eq stop es
    show PRel stop c ⟨(deliver stop es).1, (deliver stop es).2, sts, c⟩ ⟨es.map .out, none, sts⟩
    rw [hd.1]
    refine ⟨rfl, rfl, ?_, fun _ => rfl⟩
    show c = foldC c _
    rw [hd.2]; rfl
  | cons s ss ih =>
    intro sts es c hc
    exact loop_rel stop _ _ (body_rel NM NE hN root s) _ _ (fun sts ys c hc => ih sts ys c hc) es _ _ c hc

/-- The model of a call, at any fuel, from any coherent cache, under any consumer, is the
cache-free run cut where the consumer stops, with `_cache` updated by `newCache` for each compile
the consumed part made, in order. -/
theorem call_rel (f : Nat) : ∀ (K : EKind) (elem : XE) (path : S) (ns : List (S × S)) (stop : XE → Bool)
    (c : XCache), Coherent c → NodupKeys ns →
    xsCall f K elem path ns stop c =
      ((consume stop (evCall f K elem path ns)).1, foldC c (consume stop (evCall f K elem path ns)).2) := by
  induction f with
  | zero => intro K elem path ns stop c _ _; rfl
  | succ f ih =>
    intro K elem path ns stop c hc hn
    have hN : NRel (nestedS K (fun e p st c => xsCall f K e p [] st c)) (nestedE K (fun e p => evCall f K e p [])) := by
      refine ⟨?_, ?_, ?_, rfl⟩
      · intro e p c hc
        simp only [nestedS, nestedE]
        split
        · rfl
        · rw [ih K e p [] _ c hc List.nodup_nil]
      · intro e t c hc
        cases t with
        | fn k => rfl
        | str p =>
          simp only [nestedS, nestedE]
          split
          · rfl
          · rw [ih K e p [] _ c hc List.nodup_nil]
      · intro e p v c hc
        simp only [nestedS, nestedE]
        rw [ih K e p [] _ c hc List.nodup_nil]
    have hcached := iterfindCached_eq c path ns hc hn
    simp only [xsCall, evCall, hcached]
    cases hp : iterfindPath path ns with
    | error e => rfl
    | ok o =>
      cases o with
      | none => rfl
      | gen sels =>
        simp only
        obtain ⟨ho, hh, hcc, _⟩ := chain_rel _ _ hN elem stop sels (sels.map initSt) [elem] _
          (newCache_coherent c path ns hc)
        simp only [consume, cutAt]
        rw [ho, hh, hcc]
        rfl

end PyLean.TextLibs.Etree

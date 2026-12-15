import PyLean.TextLibs.EtreeCacheBridge

/-!
Whole-body theorems for `iterfind`, `find`, `findall` and `findtext`
(Lib/xml/etree/ElementPath.py:367-430, CPython 3.15.2) over the cache-threading model
(`EtreeCache.lean`), for both element kinds, every path and namespaces map, every element graph,
and every coherent starting cache.

The elements are stated through `xrunSels`, the step-by-step run the `prepare_*` theorems pin;
`_cache` is stated through the cache-free event trace `evL` of the same run (`EtreeCacheSpec`):
the call's own compile, then, in the order they happen, the compiles of the nested ElementPath
calls that the consumed part of the run makes. `find` and `findtext` consume up to the first
element (`next()`), so only the nested compiles made before it count; `findall` consumes all.

Hypotheses: `Coherent c` (every `_cache` entry holds what compiling its key gives; only
ElementPath writes `_cache`) and `NodupKeys ns` (a dict's keys are distinct).
-/

namespace PyLean.TextLibs.Etree

open PyLean

/-- The run of a compiled path on `elem`, without a cache, to its end: its events. -/
def runEv (f : Nat) (K : EKind) (elem : XE) (sels : List Sel) : EOut :=
  evL (nestedE K (fun e p => evCall f K e p [])) elem sels (sels.map initSt) [elem]

/-- The run of a compiled path on `elem`, step by step: what it yields and raises. -/
def runPath (f : Nat) (K : EKind) (elem : XE) (sels : List Sel) : XGen :=
  xrunSels (nestedOf K (fun e p => epRun f K e p [])) (selectorContext elem) sels ([elem], none)

def isCall : Ev → Bool
  | .call _ => true
  | .out _ => false

theorem runEv_elems (f : Nat) (K : EKind) (elem : XE) (path : S) (ns : List (S × S)) (sels : List Sel)
    (h : iterfindPath path ns = .ok (.gen sels)) :
    (outsOf (runEv f K elem sels).evs, (runEv f K elem sels).err) = runPath f K elem sels := by
  have hN := nested_agree K (fun e p => evCall f K e p []) (fun e p => epRun f K e p [])
    (fun e p => evCall_agree f K e p [])
  exact evL_xrunSels _ _ hN sels (selectorContext elem) [elem] (Or.inl rfl) (iterfindPath_selOk path ns sels h)

theorem xsCall_succ (f : Nat) (K : EKind) (elem : XE) (path : S) (ns : List (S × S)) (stop : XE → Bool)
    (c : XCache) (hc : Coherent c) (hn : NodupKeys ns) :
    xsCall (f + 1) K elem path ns stop c =
      match iterfindPath path ns with
      | .error e => (.err e, newCache c path ns)
      | .ok .none => (.none, newCache c path ns)
      | .ok (.gen sels) => let r := xsGen f K elem sels stop (newCache c path ns); (.ran r.outs r.halt, r.c) := by
  simp only [xsCall, iterfindCached_eq c path ns hc hn]
  cases iterfindPath path ns with
  | error e => rfl
  | ok o => cases o <;> rfl

theorem xsGen_rel (f : Nat) (K : EKind) (elem : XE) (sels : List Sel) (stop : XE → Bool) (c : XCache)
    (hc : Coherent c) : PRel stop c (xsGen f K elem sels stop c) (runEv f K elem sels) := by
  have hN : NRel (nestedS K (fun e p st c => xsCall f K e p [] st c)) (nestedE K (fun e p => evCall f K e p [])) := by
    refine ⟨?_, ?_, ?_, rfl⟩
    · intro e p c hc
      simp only [nestedS, nestedE]
      split
      · rfl
      · rw [call_rel f K e p [] _ c hc List.nodup_nil]
    · intro e t c hc
      cases t with
      | fn k => rfl
      | str p =>
        simp only [nestedS, nestedE]
        split
        · rfl
        · rw [call_rel f K e p [] _ c hc List.nodup_nil]
    · intro e p v c hc
      simp only [nestedS, nestedE]
      rw [call_rel f K e p [] _ c hc List.nodup_nil]
  exact chain_rel _ _ hN elem stop sels (sels.map initSt) [elem] c hc

/-! ## `iterfind` (ElementPath.py:367-406) -/

/-- `iterfind(elem, path, namespaces)`: a trailing `/` is completed with `*`; the cache key is
`(path,)` plus the sorted items of a truthy map; a hit returns the stored selectors, a miss
clears `_cache` when it holds more than 100 entries, compiles (`CompileExact`: absolute paths
rejected, the token loop of `CompileSpec`, a path with no token returning `None`) and stores the
selectors only when the loop finishes; a `None` step raises `TypeError` when called. Whatever the
cache holds, the outcome is what compiling gives. The generator it returns, pulled by any
consumer from any later coherent cache, yields what the step-by-step run over `[elem]` with a
fresh `_SelectorContext(elem)` yields, up to where the consumer stops, and leaves `_cache` updated
by the compiles of the nested calls it made up to there, in order. -/
def IterfindExact2 : Prop :=
  CompileExact ∧
  ∀ (c : XCache) (path : S) (ns : List (S × S)), Coherent c → NodupKeys ns →
    iterfindCached c path ns = (iterfindPath path ns, newCache c path ns) ∧
    iterfindPath path ns = (match compileSels (normPath path) ns with
      | .error e => .error e
      | .ok none => .ok .none
      | .ok (some sels) => match allSome sels with
        | some ss => .ok (.gen ss)
        | none => .error (.typeError "'NoneType' object is not callable")) ∧
    Coherent (newCache c path ns) ∧
    (∀ (f : Nat) (K : EKind) (elem : XE) (stop : XE → Bool),
      xsCall (f + 1) K elem path ns stop c =
        match iterfindPath path ns with
        | .error e => (.err e, newCache c path ns)
        | .ok .none => (.none, newCache c path ns)
        | .ok (.gen sels) => let r := xsGen f K elem sels stop (newCache c path ns); (.ran r.outs r.halt, r.c)) ∧
    ∀ (f : Nat) (K : EKind) (elem : XE) (sels : List Sel), iterfindPath path ns = .ok (.gen sels) →
      (outsOf (runEv f K elem sels).evs, (runEv f K elem sels).err) = runPath f K elem sels ∧
      ∀ (stop : XE → Bool) (c' : XCache), Coherent c' →
        (xsGen f K elem sels stop c').outs = outsOf (cutAt stop (runEv f K elem sels).evs).1 ∧
        (xsGen f K elem sels stop c').halt = haltOf (cutAt stop (runEv f K elem sels).evs).2 (runEv f K elem sels).err ∧
        (xsGen f K elem sels stop c').c = foldC c' (callsOf (cutAt stop (runEv f K elem sels).evs).1)

theorem iterfind_proven2 : IterfindExact2 := by
  refine ⟨compile_proven, fun c path ns hc hn => ⟨iterfindCached_eq c path ns hc hn, ?_,
    newCache_coherent c path ns hc, fun f K elem stop => xsCall_succ f K elem path ns stop c hc hn, ?_⟩⟩
  · rw [iterfindPath_eq]
    cases compileSels (normPath path) ns with
    | error e => rfl
    | ok o => cases o <;> rfl
  · intro f K elem sels h
    refine ⟨runEv_elems f K elem path ns sels h, fun stop c' hc' => ?_⟩
    obtain ⟨h1, h2, h3, _⟩ := xsGen_rel f K elem sels stop c' hc'
    exact ⟨h1, h2, h3⟩

/-! ## `find`, `findall`, `findtext` (ElementPath.py:411-430) -/

theorem cutAt_first_calls (evs : List Ev) :
    callsOf (cutAt (fun _ => true) evs).1 = callsOf (evs.takeWhile isCall) := by
  induction evs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [cutAt, callsOf, isCall, ih, List.takeWhile]

theorem cutAt_first_stopped (evs : List Ev) : (cutAt (fun _ => true) evs).2 = !(outsOf evs).isEmpty := by
  rw [cutAt_stopped]
  cases outsOf evs <;> rfl

/-- `find` returns the first element the run yields, even when the run would raise later; `None`
when it yields nothing and ends; the run's exception when it raises before yielding; the compile
exception; `TypeError` for a path with no tokens (`next(None, None)`). `_cache` ends as the call's
own compile left it, then updated by exactly the nested compiles made before the first element
is yielded, in order: nested calls on elements after it never run. -/
def FindExact2 : Prop :=
  ∀ (f : Nat) (K : EKind) (c : XCache) (elem : XE) (path : S) (ns : List (S × S)),
    Coherent c → NodupKeys ns →
    xsFind (f + 1) K c elem path ns =
      match iterfindPath path ns with
      | .error e => (.error e, newCache c path ns)
      | .ok .none => (.error (.typeError "'NoneType' object is not an iterator"), newCache c path ns)
      | .ok (.gen sels) =>
        (match (runPath f K elem sels).1.head?, (runPath f K elem sels).2 with
         | some e, _ => .ok (some e)
         | none, some x => .error x
         | none, none => .ok none,
         foldC (newCache c path ns) (callsOf ((runEv f K elem sels).evs.takeWhile isCall)))

theorem find_proven2 : FindExact2 := by
  intro f K c elem path ns hc hn
  unfold xsFind
  rw [xsCall_succ f K elem path ns _ c hc hn]
  cases hp : iterfindPath path ns with
  | error e => rfl
  | ok o =>
    cases o with
    | none => rfl
    | gen sels =>
      simp only
      obtain ⟨h1, h2, h3, _⟩ := xsGen_rel f K elem sels (fun _ => true) _ (newCache_coherent c path ns hc)
      rw [h3, cutAt_first_calls, ← runEv_elems f K elem path ns sels hp]
      congr 1
      simp only [findOf, h1, h2]
      have hh := cutAt_first_head (runEv f K elem sels).evs
      have hs := cutAt_first_stopped (runEv f K elem sels).evs
      generalize (runEv f K elem sels).err = x
      cases ho : outsOf (runEv f K elem sels).evs with
      | cons e es =>
        rw [ho] at hh hs
        cases hc' : outsOf (cutAt (fun _ => true) (runEv f K elem sels).evs).1 with
        | nil => rw [hc'] at hh; cases hh
        | cons e' es' => rw [hc'] at hh; simp at hh; rw [hh]; rfl
      | nil =>
        rw [ho] at hh hs
        cases hc' : outsOf (cutAt (fun _ => true) (runEv f K elem sels).evs).1 with
        | cons e' es' => rw [hc'] at hh; cases hh
        | nil => simp only [hs, List.isEmpty_nil, Bool.not_true, haltOf, Bool.false_eq_true, ite_false]; cases x <;> rfl

/-- `findall` returns every element the run yields, in order with duplicates by identity, or
raises what the run raises after any number of yields, or what compiling raises, or `TypeError`
for a path with no tokens (`list(None)`). `_cache` ends updated by the call's own compile and
then by every nested compile of the whole run, in order. -/
def FindallExact2 : Prop :=
  ∀ (f : Nat) (K : EKind) (c : XCache) (elem : XE) (path : S) (ns : List (S × S)),
    Coherent c → NodupKeys ns →
    xsFindall (f + 1) K c elem path ns =
      match iterfindPath path ns with
      | .error e => (.error e, newCache c path ns)
      | .ok .none => (.error (.typeError "'NoneType' object is not iterable"), newCache c path ns)
      | .ok (.gen sels) =>
        (match (runPath f K elem sels).2 with
         | some x => .error x
         | none => .ok (runPath f K elem sels).1,
         foldC (newCache c path ns) (callsOf (runEv f K elem sels).evs))

theorem findall_proven2 : FindallExact2 := by
  intro f K c elem path ns hc hn
  unfold xsFindall
  rw [xsCall_succ f K elem path ns _ c hc hn]
  cases hp : iterfindPath path ns with
  | error e => rfl
  | ok o =>
    cases o with
    | none => rfl
    | gen sels =>
      simp only
      obtain ⟨h1, h2, h3, _⟩ := xsGen_rel f K elem sels (fun _ => false) _ (newCache_coherent c path ns hc)
      rw [h3, cutAt_never, ← runEv_elems f K elem path ns sels hp]
      congr 1
      simp only [findallOf, h1, h2, cutAt_never, haltOf, Bool.false_eq_true, ite_false]
      cases (runEv f K elem sels).err <;> rfl

/-- `findtext` returns the first yielded element's text, `""` when that text is `None` (not
`default`), and `default` when the run yields nothing and ends; exceptions as in `find`, and
`_cache` as in `find`: only the compiles made before the first element is yielded. -/
def FindtextExact2 : Prop :=
  ∀ (f : Nat) (K : EKind) (c : XCache) (elem : XE) (path : S) (dflt : Option S) (ns : List (S × S)),
    Coherent c → NodupKeys ns →
    xsFindtext (f + 1) K c elem path dflt ns =
      match iterfindPath path ns with
      | .error e => (.error e, newCache c path ns)
      | .ok .none => (.error (.typeError "'NoneType' object is not an iterator"), newCache c path ns)
      | .ok (.gen sels) =>
        (match (runPath f K elem sels).1.head?, (runPath f K elem sels).2 with
         | some e, _ => .ok (some (e.text.getD []))
         | none, some x => .error x
         | none, none => .ok dflt,
         foldC (newCache c path ns) (callsOf ((runEv f K elem sels).evs.takeWhile isCall)))

theorem findtext_proven2 : FindtextExact2 := by
  intro f K c elem path dflt ns hc hn
  unfold xsFindtext
  rw [xsCall_succ f K elem path ns _ c hc hn]
  cases hp : iterfindPath path ns with
  | error e => rfl
  | ok o =>
    cases o with
    | none => rfl
    | gen sels =>
      simp only
      obtain ⟨h1, h2, h3, _⟩ := xsGen_rel f K elem sels (fun _ => true) _ (newCache_coherent c path ns hc)
      rw [h3, cutAt_first_calls, ← runEv_elems f K elem path ns sels hp]
      congr 1
      simp only [textOf, h1, h2]
      have hh := cutAt_first_head (runEv f K elem sels).evs
      have hs := cutAt_first_stopped (runEv f K elem sels).evs
      generalize (runEv f K elem sels).err = x
      cases ho : outsOf (runEv f K elem sels).evs with
      | cons e es =>
        rw [ho] at hh hs
        cases hc' : outsOf (cutAt (fun _ => true) (runEv f K elem sels).evs).1 with
        | nil => rw [hc'] at hh; cases hh
        | cons e' es' =>
          rw [hc'] at hh; simp at hh; rw [hh]
          obtain ⟨i, t, tx, y, a, k⟩ := e
          cases tx <;> rfl
      | nil =>
        rw [ho] at hh hs
        cases hc' : outsOf (cutAt (fun _ => true) (runEv f K elem sels).evs).1 with
        | cons e' es' => rw [hc'] at hh; cases hh
        | nil => simp only [hs, List.isEmpty_nil, Bool.not_true, haltOf, Bool.false_eq_true, ite_false]; cases x <;> rfl

/-! ## Witnesses: nested compiles reach `_cache`, and `find` stops early -/

/-- `<r><a><b/></a><a.b/><x><a.b/></x></r>`, as in the 3.15.2 check. -/
def nestTree : XE :=
  .mk 0 (.str (lit "r")) none none []
    [.mk 1 (.str (lit "a")) none none [] [.mk 2 (.str (lit "b")) none none [] []],
     .mk 3 (.str (lit "a.b")) none none [] [],
     .mk 4 (.str (lit "x")) none none [] [.mk 5 (.str (lit "a.b")) none none [] []]]

/-- On 3.15.2: the twin's `findall('*[b]')` leaves `('*[b]',)` and `('b',)` in `_cache`; the C
element's leaves only `('*[b]',)` (`checkpath('b')` is false); both leave `('a.b',)` for
`*[a.b]`; the twin's `findall('*[1]')` caches the three child tags in order, while `find('*[1]')`
stops at the first child and caches only `('a',)`. -/
theorem nested_cache_witness :
    (xsFindall 5 .py [] nestTree (lit "*[b]") []).2.map (·.1) = ([(lit "*[b]", []), (lit "b", [])] : List CKey) ∧
    (xsFindall 5 .c [] nestTree (lit "*[b]") []).2.map (·.1) = ([(lit "*[b]", [])] : List CKey) ∧
    (xsFindall 5 .c [] nestTree (lit "*[a.b]") []).2.map (·.1) = ([(lit "*[a.b]", []), (lit "a.b", [])] : List CKey) ∧
    (xsFindall 5 .py [] nestTree (lit "*[1]") []).2.map (·.1) =
      ([(lit "*[1]", []), (lit "a", []), (lit "a.b", []), (lit "x", [])] : List CKey) ∧
    (xsFind 5 .py [] nestTree (lit "*[1]") []).2.map (·.1) = ([(lit "*[1]", []), (lit "a", [])] : List CKey) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-! ## Position predicates over trees holding comments (finding) -/

/-- A position predicate `*[1]` selects among siblings and never raises on a well-formed tree
(acyclic, ids naming one element), for C elements and for the Python twin's elements alike.
Refuted: `prepare_predicate` calls `parent.findall(elem.tag)` (ElementPath.py:336), and for a
Comment or ProcessingInstruction child that tag is the factory function, so `iterfind` raises
`TypeError` at `path[-1:]` (:369); C `checkpath` sends a non-str path to ElementPath too. -/
def PositionNoRaise : Prop :=
  ∀ (fuel : Nat) (K : EKind) (t : XE), (∀ e ∈ t.iter, NoSelf e) → Consistent t →
    isErr (xsFindall fuel K [] t (lit "*[1]") []).1 = false

/-- `<r><a/><!-- note --><b/></r>` as `TreeBuilder(insert_comments=True)` builds it. -/
def commentTree : XE :=
  .mk 0 (.str (lit "r")) none none []
    [.mk 1 (.str (lit "a")) none none [] [], .mk 2 (.fn 0) (some (lit " note ")) none [] [],
     .mk 3 (.str (lit "b")) none none [] []]

theorem commentTree_noSelf : ∀ e ∈ commentTree.iter, NoSelf e := by
  show ∀ e ∈ commentTree.iter, ∀ d ∈ e.iter.tail, d.id ≠ e.id
  decide +kernel

theorem commentTree_consistent : Consistent commentTree := by
  show ∀ x ∈ commentTree.iter, ∀ y ∈ commentTree.iter, x.id = y.id → x = y
  decide +kernel

theorem commentTree_findall :
    (xsFindall 5 .c [] commentTree (lit "*[1]") []).1 =
        .error (.typeError "'function' object is not subscriptable") ∧
      (xsFindall 5 .py [] commentTree (lit "*[1]") []).1 =
        .error (.typeError "'function' object is not subscriptable") := by
  decide +kernel

theorem positionNoRaise_refuted : ¬PositionNoRaise := by
  intro h
  have := h 5 .c commentTree commentTree_noSelf commentTree_consistent
  rw [commentTree_findall.1] at this
  cases this

end PyLean.TextLibs.Etree

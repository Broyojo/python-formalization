import PyLean.ImportSys.ResMplexFix

/-!
`MultiplexedPath.iterdir()` (`readers.py:79-83`, CPython 3.15.2) with the object it returns
reachable from user code: re-entrancy.

`iterdir()` returns `map(self._follow, (locs for name, locs in groups))`. That map, its generator
and the `groupby` under it are ordinary objects: a callback that runs while `next()` of the map is
in progress (a child's `name` read by `groupby_step`, the `__eq__` of two names, the `repr`,
`__bool__`, `__hash__`, `__eq__` and `is_dir` that `_follow` and `MultiplexedPath.__init__` call)
can call `next()` on the same map. So here the map's state lives inside the interpreter state
`S`, at the place a lens `L` names, and every callback runs on the whole of `S`: what a callback
does to the map is seen by the code after it. This is the re-entrant model of the map's `next`
(`mpIterNextL`); `ResMplex.mpIterNext` is the same code with the map's state held apart from `S`.

The map's state: the `groupby` (`GB`, as in `ResMplex`) and the generator's frame state
(`gen_send_ex`, `Objects/genobject.c:330-365`): ready (created or suspended at its `yield`),
running (a `next()` of it is in progress: a second `next()` raises `ValueError('generator already
executing')`, `:348-351`), finished (an exception left the frame, or the loop ended: `next()` is
the end, `:352-365` and `gen_iternext`, `:761-774`). `map_next` itself has no guard: a re-entrant
`next()` of the map while `_follow` runs is a plain `next()` (the generator is suspended then),
which advances the shared `groupby` and makes the `_grouper` that `_follow` is reading stale.
-/

namespace PyLean.ImportSys.Rsrc

open PyLean.ImportSys.CachePath

variable {S O β : Type}

/-- The generator's frame state. -/
inductive GenSt where
  | ready
  | running
  | done
  deriving DecidableEq

/-- The state of the map object `iterdir()` returned: its `groupby` and its generator. -/
structure MapSt (O : Type) where
  gb : GB O
  gen : GenSt

/-- Where the interpreter state holds the map's state. -/
structure Lens (S T : Type) where
  get : S → T
  set : S → T → S

/-- The lens laws (a property of the place `L` names, not of any input): reading back what was
written, and a write replacing the previous one. -/
def Lens.Lawful {T : Type} (L : Lens S T) : Prop :=
  (∀ s t, L.get (L.set s t) = t) ∧ (∀ s t t', L.set (L.set s t) t' = L.set s t')

def rdL {T : Type} (L : Lens S T) : R S O T := fun s => (s, .ok (L.get s))
def wrL {T : Type} (L : Lens S T) (t : T) : R S O Unit := fun s => (L.set s t, .ok ())

/-- `groupby_step` (`Modules/itertoolsmodule.c:506-530`) on the map's `groupby`: the next item of
the sorted list (none: the end), then its key `item.name` (any user code; it may re-enter the
map), then `currvalue`/`currkey` stored in the `groupby` as it is after the callback. -/
def gbStepL (d : D S O) (L : Lens S (MapSt O)) : R S O Bool := do
  let m ← rdL L
  match m.gb.rest with
  | [] => pure false
  | v :: r => do
    wrL L { m with gb := { m.gb with rest := r } }
    let k ← d.getattr v "name"
    let m1 ← rdL L
    wrL L { m1 with gb := { m1.gb with curr := some (v, k) } }
    pure true

/-- The loop of `groupby_next` (`:532-575`) on the map's `groupby`, as `ResMplex.gbNextLoop`. -/
def gbNextLoopL (d : D S O) (M : MX S O) (L : Lens S (MapSt O)) : Nat → R S O (Option (V O × Nat))
  | 0 => RE.raise fuelE
  | n + 1 => do
    let m ← rdL L
    let brk ← match m.gb.curr, m.gb.tgt with
      | none, _ => pure false
      | some _, none => pure true
      | some (_, ck), some tk => do
        let eq ← richEqB d M tk ck
        pure (!eq)
    if brk then do
      let m1 ← rdL L
      match m1.gb.curr with
      | some (_, ck) => do
        wrL L { m1 with gb := { m1.gb with tgt := some ck, grp := m1.gb.ngrp + 1, ngrp := m1.gb.ngrp + 1 } }
        pure (some (ck, m1.gb.ngrp + 1))
      | none => pure none
    else if ← gbStepL d L then gbNextLoopL d M L n
    else pure none

/-- `groupby.__next__`: `currgrouper = NULL`, then the loop. -/
def gbNextL (d : D S O) (M : MX S O) (L : Lens S (MapSt O)) (fuel : Nat) : R S O (Option (V O × Nat)) := do
  let m ← rdL L
  wrL L { m with gb := { m.gb with grp := 0 } }
  gbNextLoopL d M L fuel

/-- `_grouper.__next__` (`Modules/itertoolsmodule.c:662-693`) of grouper `gid` with target `tk` on
the map's `groupby`: stale (the end) when another grouper is current (`:670-671`); no current value:
`groupby_step` (`:672-675`); then `tgtkey == currkey` (`:682-685`, any user code, which may re-enter
the map and advance the `groupby`): an error or a false result is the end (`:687-689`); a true one
returns `gbo->currvalue` as it is AFTER the comparison, `NULL` (the end) when a re-entrant call
cleared it, and clears `currvalue`/`currkey` (`:691-695`). -/
def grouperNextL (d : D S O) (M : MX S O) (L : Lens S (MapSt O)) (gid : Nat) (tk : V O) : R S O (Option (V O)) := do
  let m ← rdL L
  if m.gb.grp ≠ gid then pure none
  else
    let ok ← match m.gb.curr with
      | none => gbStepL d L
      | some _ => pure true
    if !ok then pure none
    else do
      let m1 ← rdL L
      match m1.gb.curr with
      | none => pure none
      | some (_, ck) => do
        if ← richEqB d M tk ck then do
          let m2 ← rdL L
          match m2.gb.curr with
          | none => pure none
          | some (v2, _) => do
            wrL L { m2 with gb := { m2.gb with curr := none } }
            pure (some v2)
        else pure none

/-- Code on `S` run where `ResMplex.follow` expects code on `S × σ` (`σ = Unit`: the map's state
is in `S`). -/
def liftU (x : R S O β) : R (S × Unit) O β := fun p =>
  match x p.1 with
  | (s1, r) => ((s1, ()), r)

def lowerU (x : R (S × Unit) O β) : R S O β := fun s =>
  match x (s, ()) with
  | ((s1, _), r) => (s1, r)

/-- Run `x`, its exception returned as a value. -/
def tryRL (x : R S O β) : R S O (Except (PE O) β) :=
  RE.catchIf (fun _ => true) (do let v ← x; pure (.ok v)) (fun e => pure (.error e))

/-- `next()` of the map `iterdir()` returned (`map_next`, `Python/bltinmodule.c:1571-1620`), with
re-entrancy: `map_next` calls the generator's `tp_iternext` (`gen_iternext`): running is
`ValueError('generator already executing')`; finished is the end (`NULL` without an exception);
otherwise the frame runs (running), its `FOR_ITER` over the `groupby` (a `StopIteration` from it is
the loop's end, `pyNext`); an exception leaving the frame finishes the generator and propagates;
the loop's end finishes it (the end); a group is yielded (the generator suspended: ready), then
`map_next` calls `self._follow(locs)` (`ResMplex.follow`, over that group's `_grouper`), whose
exception propagates. -/
def mpIterNextL (d : D S O) (X : Ext S O) (M : MX S O) (L : Lens S (MapSt O)) (fuel : Nat) :
    R S O (Option (V O)) := do
  let m ← rdL L
  match m.gen with
  | .running => RE.raise (mkE "ValueError" "generator already executing")
  | .done => pure none
  | .ready => do
    wrL L { m with gen := .running }
    let r ← tryRL (pyNext (gbNextL d M L fuel))
    let m1 ← rdL L
    match r with
    | .error e => do
      wrL L { m1 with gen := .done }
      RE.raise e
    | .ok none => do
      wrL L { m1 with gen := .done }
      pure none
    | .ok (some (k, gid)) => do
      wrL L { m1 with gen := .ready }
      let v ← lowerU (follow d X M fuel (liftU (grouperNextL d M L gid k)))
      pure (some v)

/-- `MultiplexedPath.iterdir()` (`readers.py:79-83`) making the map at `L`: the children gathered and
sorted at once (`ResMplex.mpIterdir`), then the new map's state: the `groupby` over the sorted
list, the generator created (ready). -/
def mpIterdirL (d : D S O) (M : MX S O) (L : Lens S (MapSt O)) (fuel : Nat) (paths : List (V O)) :
    R S O Unit := do
  let g ← mpIterdir d M fuel paths
  wrL L { gb := g, gen := .ready }

/-- `MultiplexedPath.iterdir()` and `next()` of its result, re-entrancy (for a lawful lens `L`).
`iterdir()` is the eager gathering and sorting of `mpIterdir` (its exceptions as `IterdirRules`/
`IterdirFix` state), then a fresh map (1, 2). `next()`: while the generator runs it is
`ValueError('generator already executing')`, nothing changed (3); finished, it is the end (4). A
`name` callback of the first child that calls `next()` of the same map (and lets the exception
through) makes this `next()` raise `ValueError('generator already executing')`, and the
generator is finished afterwards, so the next `next()` is the end (5; on 3.15.2 the same). An
exception from the `groupby` that is not `StopIteration` finishes the generator and propagates
(6); a `StopIteration` from it is the end (7). A group found: `_follow` runs with the generator
suspended (ready), so a re-entrant `next()` from its callbacks is a plain `next()` (8). The
`groupby` advanced by such a `next()` makes a new grouper current (9), and the `_grouper` that
`_follow` was reading is then stale: its `next()` is the end, nothing called (10). The current
grouper's `next()` with a current value: the comparison `tgtkey == currkey` raising propagates
(11), false is the end (12), true returns the current value read AFTER the comparison and clears
it (13), or the end when a re-entrant `next()` of the map left none (14): so a name `__eq__` that
calls `next()` on the map makes it return the value the advanced `groupby` holds. On 3.15.2,
children `a1, a2, b, c` (names `1, 1, 2, 3`, all directories) with `N(1).__eq__` calling `next(M)`
once: the inner `next` yields `C(b)` and the first group is `MultiplexedPath(C(a1), C(c))`, not
`(C(a1), C(a2))`. -/
def IterdirReentRules : Prop :=
  ∀ (d : D S O) (X : Ext S O) (M : MX S O) (L : Lens S (MapSt O)) fuel, L.Lawful →
  (∀ paths (s s1 : S) g, mpIterdir d M fuel paths s = (s1, .ok g) →
    mpIterdirL d M L fuel paths s = (L.set s1 { gb := g, gen := .ready }, .ok ())) ∧
  (∀ paths (s s1 : S) e, mpIterdir d M fuel paths s = (s1, .error e) → mpIterdirL d M L fuel paths s = (s1, .error e)) ∧
  (∀ s : S, (L.get s).gen = .running →
    mpIterNextL d X M L fuel s = (s, .error (mkE "ValueError" "generator already executing"))) ∧
  (∀ s : S, (L.get s).gen = .done → mpIterNextL d X M L fuel s = (s, .ok none)) ∧
  (∀ (s : S) (g : GB O) v r, L.get s = { gb := g, gen := .ready } → g.curr = none → g.rest = v :: r →
    (∀ t, (L.get t).gen = .running →
      d.getattr v "name" t = (match mpIterNextL d X M L (fuel + 1) t with
        | (t1, .ok _) => (t1, .ok .none) | (t1, .error e) => (t1, .error e))) →
    (mpIterNextL d X M L (fuel + 1) s).2 = .error (mkE "ValueError" "generator already executing") ∧
    (L.get (mpIterNextL d X M L (fuel + 1) s).1).gen = .done ∧
    mpIterNextL d X M L (fuel + 1) (mpIterNextL d X M L (fuel + 1) s).1 = ((mpIterNextL d X M L (fuel + 1) s).1, .ok none)) ∧
  (∀ (s s1 : S) (m : MapSt O) e, L.get s = m → m.gen = .ready →
    gbNextL d M L fuel (L.set s { m with gen := .running }) = (s1, .error e) → e.isA "StopIteration" = false →
    mpIterNextL d X M L fuel s = (L.set s1 { L.get s1 with gen := .done }, .error e)) ∧
  (∀ (s s1 : S) (m : MapSt O) e, L.get s = m → m.gen = .ready →
    gbNextL d M L fuel (L.set s { m with gen := .running }) = (s1, .error e) → e.isA "StopIteration" = true →
    mpIterNextL d X M L fuel s = (L.set s1 { L.get s1 with gen := .done }, .ok none)) ∧
  (∀ (s s1 : S) (m : MapSt O) k gid, L.get s = m → m.gen = .ready →
    gbNextL d M L fuel (L.set s { m with gen := .running }) = (s1, .ok (some (k, gid))) →
    mpIterNextL d X M L fuel s = (do
      let v ← lowerU (follow d X M fuel (liftU (grouperNextL d M L gid k)))
      pure (some v)) (L.set s1 { L.get s1 with gen := .ready })) ∧
  (∀ (s : S) (m : MapSt O) v ck n, L.get s = m → m.gb.curr = some (v, ck) → m.gb.tgt = none →
    gbNextLoopL d M L (n + 1) s =
      (L.set s { m with gb := { m.gb with tgt := some ck, grp := m.gb.ngrp + 1, ngrp := m.gb.ngrp + 1 } },
        .ok (some (ck, m.gb.ngrp + 1)))) ∧
  (∀ (s : S) gid tk, (L.get s).gb.grp ≠ gid → grouperNextL d M L gid tk s = (s, .ok none)) ∧
  (∀ (s s1 : S) gid tk v ck e, (L.get s).gb.grp = gid → (L.get s).gb.curr = some (v, ck) →
    richEqB d M tk ck s = (s1, .error e) → grouperNextL d M L gid tk s = (s1, .error e)) ∧
  (∀ (s s1 : S) gid tk v ck, (L.get s).gb.grp = gid → (L.get s).gb.curr = some (v, ck) →
    richEqB d M tk ck s = (s1, .ok false) → grouperNextL d M L gid tk s = (s1, .ok none)) ∧
  (∀ (s s1 : S) gid tk v ck v2 ck2, (L.get s).gb.grp = gid → (L.get s).gb.curr = some (v, ck) →
    richEqB d M tk ck s = (s1, .ok true) → (L.get s1).gb.curr = some (v2, ck2) →
    grouperNextL d M L gid tk s = (L.set s1 { L.get s1 with gb := { (L.get s1).gb with curr := none } }, .ok (some v2))) ∧
  (∀ (s s1 : S) gid tk v ck, (L.get s).gb.grp = gid → (L.get s).gb.curr = some (v, ck) →
    richEqB d M tk ck s = (s1, .ok true) → (L.get s1).gb.curr = none → grouperNextL d M L gid tk s = (s1, .ok none))

theorem mf3_mpIterNextL_running (d : D S O) (X : Ext S O) (M : MX S O) (L : Lens S (MapSt O)) fuel (s : S)
    (h : (L.get s).gen = .running) :
    mpIterNextL d X M L fuel s = (s, .error (mkE "ValueError" "generator already executing")) := by
  simp [mpIterNextL, rdL, h]

theorem iterdirReentRules_proven : IterdirReentRules (S := S) (O := O) := by
  intro d X M L fuel hL
  obtain ⟨gs, ss⟩ := hL
  refine ⟨fun paths s s1 g h => by simp [mpIterdirL, wrL, h],
    fun paths s s1 e h => by simp [mpIterdirL, h],
    fun s h => mf3_mpIterNextL_running d X M L fuel s h,
    fun s h => by simp [mpIterNextL, rdL, h],
    fun s g v r hs hc hr hcb => ?_,
    fun s s1 m e hs hg h he => ?_,
    fun s s1 m e hs hg h he => ?_,
    fun s s1 m k gid hs hg h => ?_,
    fun s m v ck n hs hc ht => ?_,
    fun s gid tk h => by simp [grouperNextL, rdL, h],
    fun s s1 gid tk v ck e hg hc h => by simp [grouperNextL, rdL, hg, hc, h],
    fun s s1 gid tk v ck hg hc h => by simp [grouperNextL, rdL, hg, hc, h],
    fun s s1 gid tk v ck v2 ck2 hg hc h h2 => by simp [grouperNextL, rdL, wrL, hg, hc, h, h2],
    fun s s1 gid tk v ck hg hc h h2 => by simp [grouperNextL, rdL, hg, hc, h, h2]⟩
  · -- the `name` callback re-enters: it sees the generator running
    let s1 := L.set s { gb := g, gen := .running }
    let s2 := L.set s1 { gb := { g with grp := 0 }, gen := .running }
    let s3 := L.set s2 { gb := { g with grp := 0, rest := r }, gen := .running }
    have h3 : (L.get s3).gen = .running := by simp [s3, gs]
    have hcb3 := hcb s3 h3
    rw [mf3_mpIterNextL_running d X M L (fuel + 1) s3 h3] at hcb3
    have hstep : mpIterNextL d X M L (fuel + 1) s =
        (L.set s3 { gb := { g with grp := 0, rest := r }, gen := .done },
          .error (mkE "ValueError" "generator already executing")) := by
      simp [mpIterNextL, rdL, wrL, hs, tryRL, pyNext, catchC, gbNextL, gbNextLoopL, gbStepL, gs, hc, hr,
        s1, s2, s3, ss] at hcb3 ⊢
      simp [hcb3, PE.isA, mkE, mroOf, gs, ss, wrL, rdL]
    rw [hstep]
    refine ⟨rfl, by simp [gs], ?_⟩
    simp [mpIterNextL, rdL, gs]
  · simp [mpIterNextL, rdL, wrL, hs, hg, tryRL, pyNext, catchC, h, he, gs, ss]
  · simp [mpIterNextL, rdL, wrL, hs, hg, tryRL, pyNext, catchC, h, he, gs, ss]
  · simp [mpIterNextL, rdL, wrL, hs, hg, tryRL, pyNext, catchC, h, gs, ss]
  · simp [gbNextLoopL, rdL, wrL, hs, hc, ht]

end PyLean.ImportSys.Rsrc

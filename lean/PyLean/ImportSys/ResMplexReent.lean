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

/-- The `groupby` under the map (`Modules/itertoolsmodule.c:506-696`), every branch, on the map's
state at a lawful lens `L`: each callback runs on the whole interpreter state, so what it does to
the map (a re-entrant `next()` of it from a child's `name` getter or a name's `__eq__`) is what the
code after it sees.
`groupby_step` (`:506-529`): no item left: false, nothing changed (1); the item is taken off the
list iterator BEFORE its key callback `item.name` runs, and the callback raising propagates with
the item lost (2); the item and its key are stored in the `groupby` as the callback LEFT it (3), so
the list position a re-entrant `next()` moved stays moved (4).
`groupby_next` (`:532-575`): `currgrouper = NULL` first (5); the loop with no current value steps:
none left is the end (6), a step continues (7), its exception propagates (8); a current value with
no target breaks (9); with a target, `tgtkey == currkey` raising propagates (10), equal steps (11),
different breaks with the key read after the comparison as the new target and group (12).
`_grouper_next` (`:662-696`) of the current grouper with no current value calls `groupby_step`
(`:671-674`): exhausted is the end (13); raising propagates (14); a value stored is then compared:
equal returns the value present after the comparison and clears it (15), different is the end
(16), raising propagates (17). -/
def IterdirLensRules : Prop :=
  ∀ (d : D S O) (M : MX S O) (L : Lens S (MapSt O)), L.Lawful →
  (∀ s : S, (L.get s).gb.rest = [] → gbStepL d L s = (s, .ok false)) ∧
  (∀ (s s1 : S) v r e, (L.get s).gb.rest = v :: r →
    d.getattr v "name" (L.set s { L.get s with gb := { (L.get s).gb with rest := r } }) = (s1, .error e) →
    gbStepL d L s = (s1, .error e)) ∧
  (∀ (s s1 : S) v r k, (L.get s).gb.rest = v :: r →
    d.getattr v "name" (L.set s { L.get s with gb := { (L.get s).gb with rest := r } }) = (s1, .ok k) →
    gbStepL d L s = (L.set s1 { L.get s1 with gb := { (L.get s1).gb with curr := some (v, k) } }, .ok true)) ∧
  (∀ (s s1 : S) v r k r', (L.get s).gb.rest = v :: r →
    d.getattr v "name" (L.set s { L.get s with gb := { (L.get s).gb with rest := r } }) = (s1, .ok k) →
    (L.get s1).gb.rest = r' →
    (L.get (gbStepL d L s).1).gb.rest = r' ∧ (L.get (gbStepL d L s).1).gb.curr = some (v, k)) ∧
  (∀ (s : S) fuel, gbNextL d M L fuel s =
    gbNextLoopL d M L fuel (L.set s { L.get s with gb := { (L.get s).gb with grp := 0 } })) ∧
  (∀ (s s1 : S) n, (L.get s).gb.curr = none → gbStepL d L s = (s1, .ok false) →
    gbNextLoopL d M L (n + 1) s = (s1, .ok none)) ∧
  (∀ (s s1 : S) n, (L.get s).gb.curr = none → gbStepL d L s = (s1, .ok true) →
    gbNextLoopL d M L (n + 1) s = gbNextLoopL d M L n s1) ∧
  (∀ (s s1 : S) n e, (L.get s).gb.curr = none → gbStepL d L s = (s1, .error e) →
    gbNextLoopL d M L (n + 1) s = (s1, .error e)) ∧
  (∀ (s : S) v ck n, (L.get s).gb.curr = some (v, ck) → (L.get s).gb.tgt = none →
    gbNextLoopL d M L (n + 1) s =
      (L.set s { L.get s with gb := { (L.get s).gb with tgt := some ck, grp := (L.get s).gb.ngrp + 1, ngrp := (L.get s).gb.ngrp + 1 } }, .ok (some (ck, (L.get s).gb.ngrp + 1)))) ∧
  (∀ (s s1 : S) v ck tk n e, (L.get s).gb.curr = some (v, ck) → (L.get s).gb.tgt = some tk →
    richEqB d M tk ck s = (s1, .error e) → gbNextLoopL d M L (n + 1) s = (s1, .error e)) ∧
  (∀ (s s1 : S) v ck tk n, (L.get s).gb.curr = some (v, ck) → (L.get s).gb.tgt = some tk →
    richEqB d M tk ck s = (s1, .ok true) →
    gbNextLoopL d M L (n + 1) s = (do if ← gbStepL d L then gbNextLoopL d M L n else pure none) s1) ∧
  (∀ (s s1 : S) v ck tk n v1 ck1, (L.get s).gb.curr = some (v, ck) → (L.get s).gb.tgt = some tk →
    richEqB d M tk ck s = (s1, .ok false) → (L.get s1).gb.curr = some (v1, ck1) →
    gbNextLoopL d M L (n + 1) s =
      (L.set s1 { L.get s1 with gb := { (L.get s1).gb with tgt := some ck1, grp := (L.get s1).gb.ngrp + 1, ngrp := (L.get s1).gb.ngrp + 1 } }, .ok (some (ck1, (L.get s1).gb.ngrp + 1)))) ∧
  (∀ (s s1 : S) gid tk, (L.get s).gb.grp = gid → (L.get s).gb.curr = none →
    gbStepL d L s = (s1, .ok false) → grouperNextL d M L gid tk s = (s1, .ok none)) ∧
  (∀ (s s1 : S) gid tk e, (L.get s).gb.grp = gid → (L.get s).gb.curr = none →
    gbStepL d L s = (s1, .error e) → grouperNextL d M L gid tk s = (s1, .error e)) ∧
  (∀ (s s1 s2 : S) gid tk v ck v2 ck2, (L.get s).gb.grp = gid → (L.get s).gb.curr = none →
    gbStepL d L s = (s1, .ok true) → (L.get s1).gb.curr = some (v, ck) →
    richEqB d M tk ck s1 = (s2, .ok true) → (L.get s2).gb.curr = some (v2, ck2) →
    grouperNextL d M L gid tk s = (L.set s2 { L.get s2 with gb := { (L.get s2).gb with curr := none } }, .ok (some v2))) ∧
  (∀ (s s1 s2 : S) gid tk v ck, (L.get s).gb.grp = gid → (L.get s).gb.curr = none →
    gbStepL d L s = (s1, .ok true) → (L.get s1).gb.curr = some (v, ck) →
    richEqB d M tk ck s1 = (s2, .ok false) → grouperNextL d M L gid tk s = (s2, .ok none)) ∧
  (∀ (s s1 s2 : S) gid tk v ck e, (L.get s).gb.grp = gid → (L.get s).gb.curr = none →
    gbStepL d L s = (s1, .ok true) → (L.get s1).gb.curr = some (v, ck) →
    richEqB d M tk ck s1 = (s2, .error e) → grouperNextL d M L gid tk s = (s2, .error e))

theorem iterdirLensRules_proven : IterdirLensRules (S := S) (O := O) := by
  intro d M L hL
  obtain ⟨gs, ss⟩ := hL
  refine ⟨fun s hr => by simp [gbStepL, rdL, hr],
    fun s s1 v r e hr h => by simp [gbStepL, rdL, wrL, hr, h],
    fun s s1 v r k hr h => by simp [gbStepL, rdL, wrL, hr, h],
    fun s s1 v r k r' hr h h2 => by simp [gbStepL, rdL, wrL, hr, h, gs, h2],
    fun s fuel => by simp [gbNextL, rdL, wrL],
    fun s s1 n hc h => by simp [gbNextLoopL, rdL, hc, h],
    fun s s1 n hc h => by simp [gbNextLoopL, rdL, hc, h],
    fun s s1 n e hc h => by simp [gbNextLoopL, rdL, hc, h],
    fun s v ck n hc ht => by simp [gbNextLoopL, rdL, wrL, hc, ht],
    fun s s1 v ck tk n e hc ht h => by simp [gbNextLoopL, rdL, hc, ht, h],
    fun s s1 v ck tk n hc ht h => by simp [gbNextLoopL, rdL, hc, ht, h],
    fun s s1 v ck tk n v1 ck1 hc ht h h1 => by simp [gbNextLoopL, rdL, wrL, hc, ht, h, h1],
    fun s s1 gid tk hg hc h => by simp [grouperNextL, rdL, hg, hc, h],
    fun s s1 gid tk e hg hc h => by simp [grouperNextL, rdL, hg, hc, h],
    fun s s1 s2 gid tk v ck v2 ck2 hg hc h h1 h2 h3 => by simp [grouperNextL, rdL, wrL, hg, hc, h, h1, h2, h3],
    fun s s1 s2 gid tk v ck hg hc h h1 h2 => by simp [grouperNextL, rdL, hg, hc, h, h1, h2],
    fun s s1 s2 gid tk v ck e hg hc h h1 h2 => by simp [grouperNextL, rdL, hg, hc, h, h1, h2]⟩

end PyLean.ImportSys.Rsrc

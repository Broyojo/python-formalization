import PyLean.ImportSys.MetaDist2Props

/-!
Properties of `entry_points`, `_top_level_inferred`, `packages_distributions` and
`diagnose.inspect`/`run` (`MetaDist2.lean`).
-/

namespace PyLean.ImportSys.Meta

open PyLean.ImportSys.Rsrc PyLean.ImportSys.CachePath

variable {S O : Type}

theorem ddAppend'_none (nm : V O) (pkg : UStr) : ∀ acc : List (UStr × List (V O)), acc.any (·.1 == pkg) = false →
    pdAppend.ddAppend' acc pkg nm = acc
  | [], _ => rfl
  | p :: r, h => by
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    have ih := ddAppend'_none nm pkg r h.2
    simp only [pdAppend.ddAppend'] at ih ⊢
    simp only [List.map_cons, h.1, ih]; simp

theorem ddAppend'_fresh (nm : V O) (pkg : UStr) (acc : List (UStr × List (V O))) (h : acc.any (·.1 == pkg) = false) :
    pdAppend.ddAppend' (acc ++ [(pkg, [])]) pkg nm = acc ++ [(pkg, [nm])] := by
  have := ddAppend'_none nm pkg acc h
  simp only [pdAppend.ddAppend', beq_iff_eq] at this ⊢
  simp [List.map_append, this]

/-- `entry_points(**params)` (`__init__.py:1113-1125`), every branch. The globals `_unique` (1) and
`distributions` (2) are read in that order, then `distributions()` (3), `_unique(...)` (4) and
`iter()` of its result (5), each raising propagating; else everything drained, then
`.select(**params)` over the drained entry points (6). The drain: the source's end is the end
(7), its other exceptions propagate (8); `dist.entry_points` raising propagates, a
`StopIteration` as `RuntimeError` (9); `iter()` of it raising propagates (10); each item of a
distribution's entry points appended in order (11); its end moves to the next distribution
(12); its other exceptions propagate (13). An `entry_points` skipping `_unique` fails 4/6; one
returning the unselected entry points fails 6; one that stops at the first distribution fails
12. -/
def EntryPointsFnRules : Prop :=
  ∀ (d : D S O) (X : MX6 S O) (params : List (String × V O)) (fuel : Nat),
  (∀ (s s1 : S) e, X.glob "_unique" s = (s1, .error e) → entryPoints d X params fuel s = (s1, .error e)) ∧
  (∀ (s s1 s2 : S) uq e, X.glob "_unique" s = (s1, .ok uq) → X.glob "distributions" s1 = (s2, .error e) →
    entryPoints d X params fuel s = (s2, .error e)) ∧
  (∀ (s s1 s2 s3 : S) uq df e, X.glob "_unique" s = (s1, .ok uq) → X.glob "distributions" s1 = (s2, .ok df) →
    d.call df [] [] s2 = (s3, .error e) → entryPoints d X params fuel s = (s3, .error e)) ∧
  (∀ (s s1 s2 s3 s4 : S) uq df ds e, X.glob "_unique" s = (s1, .ok uq) → X.glob "distributions" s1 = (s2, .ok df) →
    d.call df [] [] s2 = (s3, .ok ds) → d.call uq [ds] [] s3 = (s4, .error e) → entryPoints d X params fuel s = (s4, .error e)) ∧
  (∀ (s s1 s2 s3 s4 s5 : S) uq df ds un e, X.glob "_unique" s = (s1, .ok uq) → X.glob "distributions" s1 = (s2, .ok df) →
    d.call df [] [] s2 = (s3, .ok ds) → d.call uq [ds] [] s3 = (s4, .ok un) → d.iter un s4 = (s5, .error e) →
    entryPoints d X params fuel s = (s5, .error e)) ∧
  (∀ (s s1 s2 s3 s4 s5 s6 : S) uq df ds un it eps, X.glob "_unique" s = (s1, .ok uq) → X.glob "distributions" s1 = (s2, .ok df) →
    d.call df [] [] s2 = (s3, .ok ds) → d.call uq [ds] [] s3 = (s4, .ok un) → d.iter un s4 = (s5, .ok it) →
    epDrain d it fuel none [] s5 = (s6, .ok eps) → entryPoints d X params fuel s = epsSelect d eps params s6) ∧
  (∀ (s s1 : S) it n acc, (d.next it s = (s1, .ok none) ∨ ∃ e : PE O, d.next it s = (s1, .error e) ∧ e.isA "StopIteration") →
    epDrain d it (n + 1) none acc s = (s1, .ok acc)) ∧
  (∀ (s s1 : S) it n acc e, d.next it s = (s1, .error e) → e.isA "StopIteration" = false →
    epDrain d it (n + 1) none acc s = (s1, .error e)) ∧
  (∀ (s s1 s2 : S) it n acc dist e, d.next it s = (s1, .ok (some dist)) → d.getattr dist "entry_points" s1 = (s2, .error e) →
    epDrain d it (n + 1) none acc s = (s2, .error (if e.isA "StopIteration" then mkE "RuntimeError" "generator raised StopIteration" else e))) ∧
  (∀ (s s1 s2 s3 : S) it n acc dist eps e, d.next it s = (s1, .ok (some dist)) → d.getattr dist "entry_points" s1 = (s2, .ok eps) →
    d.iter eps s2 = (s3, .error e) → epDrain d it (n + 1) none acc s = (s3, .error e)) ∧
  (∀ (s s1 : S) it a n acc x, d.next a s = (s1, .ok (some x)) →
    epDrain d it (n + 1) (some a) acc s = epDrain d it n (some a) (acc ++ [x]) s1) ∧
  (∀ (s s1 : S) it a n acc, (d.next a s = (s1, .ok none) ∨ ∃ e : PE O, d.next a s = (s1, .error e) ∧ e.isA "StopIteration") →
    epDrain d it (n + 1) (some a) acc s = epDrain d it n none acc s1) ∧
  (∀ (s s1 : S) it a n acc e, d.next a s = (s1, .error e) → e.isA "StopIteration" = false →
    epDrain d it (n + 1) (some a) acc s = (s1, .error e))

theorem entryPointsFnRules_proven : EntryPointsFnRules (S := S) (O := O) := by
  intro d X params fuel
  refine ⟨fun s s1 e h => by simp [entryPoints, h],
    fun s s1 s2 uq e h h2 => by simp [entryPoints, h, h2],
    fun s s1 s2 s3 uq df e h h2 h3 => by simp [entryPoints, h, h2, h3],
    fun s s1 s2 s3 s4 uq df ds e h h2 h3 h4 => by simp [entryPoints, h, h2, h3, h4],
    fun s s1 s2 s3 s4 s5 uq df ds un e h h2 h3 h4 h5 => by simp [entryPoints, h, h2, h3, h4, h5],
    fun s s1 s2 s3 s4 s5 s6 uq df ds un it eps h h2 h3 h4 h5 h6 => by simp [entryPoints, h, h2, h3, h4, h5, h6],
    fun s s1 it n acc h => ?_,
    fun s s1 it n acc e h he => by simp [epDrain, pyNext, catchC, h, he],
    fun s s1 s2 it n acc dist e h h2 => ?_,
    fun s s1 s2 s3 it n acc dist eps e h h2 h3 => by simp [epDrain, pyNext, catchC, genGuard, h, h2, h3],
    fun s s1 it a n acc x h => by simp [epDrain, pyNext, catchC, h],
    fun s s1 it a n acc h => ?_,
    fun s s1 it a n acc e h he => by simp [epDrain, pyNext, catchC, h, he]⟩
  · rcases h with h | ⟨e, h, he⟩
    · simp [epDrain, pyNext, catchC, h]
    · simp [epDrain, pyNext, catchC, h, he]
  · by_cases he : e.isA "StopIteration" = true
    · simp [epDrain, pyNext, catchC, genGuard, h, h2, he]
    · simp [epDrain, pyNext, catchC, genGuard, h, h2, he]
  · rcases h with h | ⟨e, h, he⟩
    · simp [epDrain, pyNext, catchC, h]
    · simp [epDrain, pyNext, catchC, h, he]

/-- `_top_level_inferred(dist)` (`__init__.py:1200-1206`) and `packages_distributions()`
(`:1147-1161`), every branch. `_top_level_inferred`: `dist.files` raising propagates (1); `None`
files give no name (2; the order of an empty set is empty); otherwise the set filled from the files' names (`_get_toplevel_name`)
and filtered: the names WITHOUT a `.`, in the set's order (3). The filling: the end, or a
`StopIteration` from the iterator, `PackagePath` reading or `_get_toplevel_name`, ends it (4);
another exception propagates (5); a name already in the set is not added again (6), a new one is
(7). `packages_distributions`: the global `distributions` called and iterated (8, its errors
propagating); per distribution, `_top_level_declared` non-empty is used (9), empty falls back to
`_top_level_inferred` (10); per package the key is inserted (at the end, with `[]`) before
`dist.metadata['Name']` is read and appended (11-12), whose exception propagates (13); the
loop's end returns the dictionary (14). A `_top_level_inferred` keeping dotted names fails 3; a
`packages_distributions` using both sources fails 9. -/
def PkgDistRules : Prop :=
  ∀ (d : D S O) (M : MM S O) (T : Ext S O) (X : MX6 S O) (imp : R S O Unit) (sfx : List UStr) (fuel : Nat),
  (∀ (s s1 : S) dist e, d.getattr dist "files" s = (s1, .error e) → topLevelInferred d X imp sfx dist fuel s = (s1, .error e)) ∧
  (∀ (s s1 : S) dist, X.setOrder [] = [] → d.getattr dist "files" s = (s1, .ok .none) →
    topLevelInferred d X imp sfx dist fuel s = (s1, .ok [])) ∧
  (∀ (s s1 s2 s3 : S) dist files it names, d.getattr dist "files" s = (s1, .ok files) →
    alwaysIterable d X.isinst files (.tup [.cls "str", .cls "bytes"]) s1 = (s2, .ok (.of it)) →
    tliFill d X imp sfx it fuel [] s2 = (s3, .ok names) →
    topLevelInferred d X imp sfx dist fuel s = (s3, .ok ((X.setOrder names).filter (fun n => !n.contains 46)))) ∧
  (∀ (s s1 : S) it n acc, (d.next it s = (s1, .ok none) ∨ ∃ e : PE O, d.next it s = (s1, .error e) ∧ e.isA "StopIteration") →
    tliFill d X imp sfx it (n + 1) acc s = (s1, .ok acc)) ∧
  (∀ (s s1 : S) it n acc e, d.next it s = (s1, .error e) → e.isA "StopIteration" = false →
    tliFill d X imp sfx it (n + 1) acc s = (s1, .error e)) ∧
  (∀ (s s1 s2 s3 : S) it n acc x p nm, d.next it s = (s1, .ok (some x)) → X.ppOf x s1 = (s2, .ok p) →
    getToplevelName imp sfx p s2 = (s3, .ok nm) → acc.contains nm = true →
    tliFill d X imp sfx it (n + 1) acc s = tliFill d X imp sfx it n acc s3) ∧
  (∀ (s s1 s2 s3 : S) it n acc x p nm, d.next it s = (s1, .ok (some x)) → X.ppOf x s1 = (s2, .ok p) →
    getToplevelName imp sfx p s2 = (s3, .ok nm) → acc.contains nm = false →
    tliFill d X imp sfx it (n + 1) acc s = tliFill d X imp sfx it n (acc ++ [nm]) s3) ∧
  (∀ (s s1 s2 s3 : S) df ds it, X.glob "distributions" s = (s1, .ok df) → d.call df [] [] s1 = (s2, .ok ds) →
    d.iter ds s2 = (s3, .ok it) → packagesDistributions d M T X imp sfx fuel s = pkgLoop d M T X imp sfx it fuel fuel [] s3) ∧
  (∀ (s s1 s2 : S) it n acc dist decl, d.next it s = (s1, .ok (some dist)) → topLevelDeclared d M dist s1 = (s2, .ok decl) →
    decl ≠ [] → pkgLoop d M T X imp sfx it fuel (n + 1) acc s =
      (do let acc' ← pdAppend d T dist decl acc; pkgLoop d M T X imp sfx it fuel n acc') s2) ∧
  (∀ (s s1 s2 s3 : S) it n acc dist inf, d.next it s = (s1, .ok (some dist)) → topLevelDeclared d M dist s1 = (s2, .ok []) →
    topLevelInferred d X imp sfx dist fuel s2 = (s3, .ok inf) → pkgLoop d M T X imp sfx it fuel (n + 1) acc s =
      (do let acc' ← pdAppend d T dist inf acc; pkgLoop d M T X imp sfx it fuel n acc') s3) ∧
  (∀ (s s1 s2 : S) dist pkg r acc md nm, acc.any (·.1 == pkg) = false → d.getattr dist "metadata" s = (s1, .ok md) →
    T.getitem md (.str (u "Name")) s1 = (s2, .ok nm) →
    pdAppend d T dist (pkg :: r) acc s = pdAppend d T dist r (acc ++ [(pkg, [nm])]) s2) ∧
  (∀ (s s1 s2 : S) dist pkg r acc md nm, acc.any (·.1 == pkg) = true → d.getattr dist "metadata" s = (s1, .ok md) →
    T.getitem md (.str (u "Name")) s1 = (s2, .ok nm) →
    pdAppend d T dist (pkg :: r) acc s =
      pdAppend d T dist r (acc.map fun p => if p.1 == pkg then (p.1, p.2 ++ [nm]) else p) s2) ∧
  (∀ (s s1 : S) dist pkg r acc e, d.getattr dist "metadata" s = (s1, .error e) →
    pdAppend d T dist (pkg :: r) acc s = (s1, .error e)) ∧
  (∀ (s s1 : S) it n acc, (d.next it s = (s1, .ok none) ∨ ∃ e : PE O, d.next it s = (s1, .error e) ∧ e.isA "StopIteration") →
    pkgLoop d M T X imp sfx it fuel (n + 1) acc s = (s1, .ok acc))

theorem pkgDistRules_proven : PkgDistRules (S := S) (O := O) := by
  intro d M T X imp sfx fuel
  refine ⟨fun s s1 dist e h => by simp [topLevelInferred, h],
    fun s s1 dist h0 h => by simp [topLevelInferred, alwaysIterable, h, h0],
    fun s s1 s2 s3 dist files it names h h2 h3 => by simp [topLevelInferred, h, h2, h3],
    fun s s1 it n acc h => ?_,
    fun s s1 it n acc e h he => by simp [tliFill, catchC, h, he],
    fun s s1 s2 s3 it n acc x p nm h h2 h3 h4 => by
      have h5 : nm ∈ acc := by simpa using h4
      simp [tliFill, catchC, h, h2, h3, h5],
    fun s s1 s2 s3 it n acc x p nm h h2 h3 h4 => by
      have h5 : nm ∉ acc := by simpa using h4
      simp [tliFill, catchC, h, h2, h3, h5],
    fun s s1 s2 s3 df ds it h h2 h3 => by simp [packagesDistributions, h, h2, h3],
    fun s s1 s2 it n acc dist decl h h2 h3 => by simp [pkgLoop, pyNext, catchC, h, h2, h3],
    fun s s1 s2 s3 it n acc dist inf h h2 h3 => by simp [pkgLoop, pyNext, catchC, h, h2, h3],
    fun s s1 s2 dist pkg r acc md nm h h2 h3 => ?_,
    fun s s1 s2 dist pkg r acc md nm h h2 h3 => by simp [pdAppend, pdAppend.ddAppend', h, h2, h3],
    fun s s1 dist pkg r acc e h => by simp [pdAppend, h],
    fun s s1 it n acc h => ?_⟩
  · rcases h with h | ⟨e, h, he⟩
    · simp [tliFill, catchC, h]
    · simp [tliFill, catchC, h, he]
  · simp [pdAppend, h, h2, h3, ddAppend'_fresh nm pkg acc h]
  · rcases h with h | ⟨e, h, he⟩
    · simp [pkgLoop, pyNext, catchC, h]
    · simp [pkgLoop, pyNext, catchC, h, he]

/-- `diagnose.inspect(path)` and `run()` (`diagnose.py:6-17`), every branch. `print("Inspecting",
path)` raising propagates (1); `Distribution.discover(path=[path])` (2) and its draining (3)
raising propagate; nothing found prints nothing more (4); otherwise `print("Found", n,
"packages:", end=' ')`, then every `dist.name` read, then `', '.join` and its `print` (5).
`run`: `sys.path` raising (6) and `iter()` of it raising (7) propagate; the loop's end returns
(8); each path is inspected in order (9), an exception stopping the loop (10). An `inspect` that
prints the count before listing (or without `end=' '`) fails 5. -/
def DiagnoseRules : Prop :=
  ∀ (d : D S O) (M : MM S O) (X : MX6 S O) (distCls path : V O) (fuel : Nat),
  (∀ (s s1 : S) e, X.print [.str (u "Inspecting"), path] [10] s = (s1, .error e) →
    mdInspect d M X distCls path fuel s = (s1, .error e)) ∧
  (∀ (s s1 s2 : S) e, X.print [.str (u "Inspecting"), path] [10] s = (s1, .ok ()) →
    discover d M distCls .none [("path", .tup [path])] s1 = (s2, .error e) → mdInspect d M X distCls path fuel s = (s2, .error e)) ∧
  (∀ (s s1 s2 s3 : S) ch e, X.print [.str (u "Inspecting"), path] [10] s = (s1, .ok ()) →
    discover d M distCls .none [("path", .tup [path])] s1 = (s2, .ok ch) → drainChain d fuel ch [] s2 = (s3, .error e) →
    mdInspect d M X distCls path fuel s = (s3, .error e)) ∧
  (∀ (s s1 s2 s3 : S) ch, X.print [.str (u "Inspecting"), path] [10] s = (s1, .ok ()) →
    discover d M distCls .none [("path", .tup [path])] s1 = (s2, .ok ch) → drainChain d fuel ch [] s2 = (s3, .ok []) →
    mdInspect d M X distCls path fuel s = (s3, .ok ())) ∧
  (∀ (s s1 s2 s3 s4 : S) ch dists, X.print [.str (u "Inspecting"), path] [10] s = (s1, .ok ()) →
    discover d M distCls .none [("path", .tup [path])] s1 = (s2, .ok ch) → drainChain d fuel ch [] s2 = (s3, .ok dists) →
    dists ≠ [] → X.print [.str (u "Found"), .int dists.length, .str (u "packages:")] [32] s3 = (s4, .ok ()) →
    mdInspect d M X distCls path fuel s = (do
      let names ← namesOf d dists
      let t ← joinStrs M (u ", ") names
      X.print [.str t] [10]) s4) ∧
  (∀ (s s1 : S) e, X.sysPath s = (s1, .error e) → mdRun d M X distCls fuel s = (s1, .error e)) ∧
  (∀ (s s1 s2 : S) sp e, X.sysPath s = (s1, .ok sp) → d.iter sp s1 = (s2, .error e) → mdRun d M X distCls fuel s = (s2, .error e)) ∧
  (∀ (s s1 : S) it n, (d.next it s = (s1, .ok none) ∨ ∃ e : PE O, d.next it s = (s1, .error e) ∧ e.isA "StopIteration") →
    runLoop d M X distCls it fuel (n + 1) s = (s1, .ok ())) ∧
  (∀ (s s1 s2 : S) it n p, d.next it s = (s1, .ok (some p)) → mdInspect d M X distCls p fuel s1 = (s2, .ok ()) →
    runLoop d M X distCls it fuel (n + 1) s = runLoop d M X distCls it fuel n s2) ∧
  (∀ (s s1 s2 : S) it n p e, d.next it s = (s1, .ok (some p)) → mdInspect d M X distCls p fuel s1 = (s2, .error e) →
    runLoop d M X distCls it fuel (n + 1) s = (s2, .error e))

theorem diagnoseRules_proven : DiagnoseRules (S := S) (O := O) := by
  intro d M X distCls path fuel
  refine ⟨fun s s1 e h => by simp [mdInspect, h],
    fun s s1 s2 e h h2 => by simp [mdInspect, h, h2],
    fun s s1 s2 s3 ch e h h2 h3 => by simp [mdInspect, h, h2, h3],
    fun s s1 s2 s3 ch h h2 h3 => by simp [mdInspect, h, h2, h3],
    fun s s1 s2 s3 s4 ch dists h h2 h3 h4 h5 => by simp [mdInspect, h, h2, h3, h4, h5],
    fun s s1 e h => by simp [mdRun, h],
    fun s s1 s2 sp e h h2 => by simp [mdRun, h, h2],
    fun s s1 it n h => ?_,
    fun s s1 s2 it n p h h2 => by simp [runLoop, pyNext, catchC, h, h2],
    fun s s1 s2 it n p e h h2 => by simp [runLoop, pyNext, catchC, h, h2]⟩
  rcases h with h | ⟨e, h, he⟩
  · simp [runLoop, pyNext, catchC, h]
  · simp [runLoop, pyNext, catchC, h, he]

end PyLean.ImportSys.Meta

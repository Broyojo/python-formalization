import PyLean.ImportSys.MetaFast

/-!
Properties of the caches, `method_cache`, `FastPath` and `MetadataPathFinder._search_paths`/
`invalidate_caches` (`MetaFast.lean`).
-/

namespace PyLean.ImportSys.Meta

open PyLean.ImportSys.Rsrc PyLean.ImportSys.CachePath

variable {S O : Type}

/-- The bounded `lru_cache` wrapper and `method_cache` (`_functools.py:8-87`). `lruKey`: one exact
`str` or `int` argument is the key itself (1), anything else the tuple (2). `lruCall`: a hit
returns the cached result, the link made most recent, the function not called (3); a miss calls
it: its exception propagates with nothing stored (4); the key added during the call returns the
result without storing (5); room left appends the new link (6); full evicts the OLDEST link (7).
`cache_clear` empties it (8). `method_cache`: a true `cache_wrapper` is used, a false one replaced
by `lru_cache()`, the truth test raising propagates (9-11); `wrapper.cache_clear()` before any call
is `None` (12); the wrapper: `MethodType` raising (13), the chosen cache wrapper's call raising
(14), `method.__name__` raising (15), `setattr` raising (16) each stop the rest; else
`cached(*args, **kwargs)` (17), with the default `lru_cache()` made by `lruWrap` (18). -/
def LruMcRules : Prop :=
  ∀ (d : D S O) (MC : MCX S O) (K : V O → V O → Bool) (maxsize : Nat) (N : Lens S (Lru O)),
  N.Lawful →
  (∀ a : UStr, lruKey [(.str a : V O)] = .str a) ∧
  (∀ args : List (V O), (∀ a, args ≠ [.str a]) → (∀ i, args ≠ [.int i]) → lruKey args = .tup args) ∧
  (∀ (s : S) key call k1 r, (N.get s).ents.find? (fun p => K p.1 key) = some (k1, r) →
    lruCall K maxsize N key call s = (N.set s (lruTouch K (N.get s) key r), .ok r)) ∧
  (∀ (s s1 : S) key call e, (N.get s).ents.find? (fun p => K p.1 key) = none → call s = (s1, .error e) →
    lruCall K maxsize N key call s = (s1, .error e)) ∧
  (∀ (s s1 : S) key call r, (N.get s).ents.find? (fun p => K p.1 key) = none → call s = (s1, .ok r) →
    (N.get s1).ents.any (fun p => K p.1 key) = true → lruCall K maxsize N key call s = (s1, .ok r)) ∧
  (∀ (s s1 : S) key call r, (N.get s).ents.find? (fun p => K p.1 key) = none → call s = (s1, .ok r) →
    (N.get s1).ents.any (fun p => K p.1 key) = false → ((N.get s1).ents.length < maxsize ∨ (N.get s1).ents = []) →
    lruCall K maxsize N key call s = (N.set s1 { ents := (N.get s1).ents ++ [(key, r)] }, .ok r)) ∧
  (∀ (s s1 : S) key call r, (N.get s).ents.find? (fun p => K p.1 key) = none → call s = (s1, .ok r) →
    (N.get s1).ents.any (fun p => K p.1 key) = false → maxsize ≤ (N.get s1).ents.length → (N.get s1).ents ≠ [] →
    lruCall K maxsize N key call s = (N.set s1 { ents := (N.get s1).ents.tail ++ [(key, r)] }, .ok r)) ∧
  (∀ s : S, lruClear N s = (N.set s {}, .ok ())) ∧
  (∀ (s s1 : S) cw, d.truth cw s = (s1, .ok true) → mcInit d cw s = (s1, .ok (some cw))) ∧
  (∀ (s s1 : S) cw, d.truth cw s = (s1, .ok false) → mcInit d cw s = (s1, .ok none)) ∧
  (∀ (s s1 : S) cw e, d.truth cw s = (s1, .error e) → mcInit d cw s = (s1, .error e)) ∧
  (∀ s : S, (mcClearBefore : R S O (V O)) s = (s, .ok .none)) ∧
  (∀ (s s1 : S) method cw self args kw e, MC.methodType method self s = (s1, .error e) →
    mcWrapper d MC method cw self args kw s = (s1, .error e)) ∧
  (∀ (s s1 s2 : S) method w self args kw bm e, MC.methodType method self s = (s1, .ok bm) →
    d.call w [bm] [] s1 = (s2, .error e) → mcWrapper d MC method (some w) self args kw s = (s2, .error e)) ∧
  (∀ (s s1 s2 s3 : S) method w self args kw bm c e, MC.methodType method self s = (s1, .ok bm) →
    d.call w [bm] [] s1 = (s2, .ok c) → d.getattr method "__name__" s2 = (s3, .error e) →
    mcWrapper d MC method (some w) self args kw s = (s3, .error e)) ∧
  (∀ (s s1 s2 s3 s4 : S) method w self args kw bm c nm e, MC.methodType method self s = (s1, .ok bm) →
    d.call w [bm] [] s1 = (s2, .ok c) → d.getattr method "__name__" s2 = (s3, .ok nm) →
    MC.setattr self nm c s3 = (s4, .error e) → mcWrapper d MC method (some w) self args kw s = (s4, .error e)) ∧
  (∀ (s s1 s2 s3 s4 : S) method w self args kw bm c nm, MC.methodType method self s = (s1, .ok bm) →
    d.call w [bm] [] s1 = (s2, .ok c) → d.getattr method "__name__" s2 = (s3, .ok nm) →
    MC.setattr self nm c s3 = (s4, .ok ()) → mcWrapper d MC method (some w) self args kw s = d.call c args kw s4) ∧
  (∀ (s s1 s2 s3 s4 : S) method self args kw bm c nm, MC.methodType method self s = (s1, .ok bm) →
    MC.lruWrap bm s1 = (s2, .ok c) → d.getattr method "__name__" s2 = (s3, .ok nm) →
    MC.setattr self nm c s3 = (s4, .ok ()) → mcWrapper d MC method none self args kw s = d.call c args kw s4)

theorem lruMcRules_proven : LruMcRules (S := S) (O := O) := by
  intro d MC K maxsize N hN
  obtain ⟨gs, ss⟩ := hN
  refine ⟨fun a => rfl, fun args h1 h2 => ?_,
    fun s key call k1 r h => by simp [lruCall, rdL, wrL, h],
    fun s s1 key call e h h2 => by simp [lruCall, rdL, h, h2],
    fun s s1 key call r h h2 h3 => by simp [lruCall, rdL, h, h2, h3],
    fun s s1 key call r h h2 h3 h4 => by simp [lruCall, rdL, wrL, h, h2, h3, h4],
    fun s s1 key call r h h2 h3 h4 h5 => ?_,
    fun s => rfl,
    fun s s1 cw h => by simp [mcInit, h],
    fun s s1 cw h => by simp [mcInit, h],
    fun s s1 cw e h => by simp [mcInit, h],
    fun s => rfl,
    fun s s1 method cw self args kw e h => by simp [mcWrapper, h],
    fun s s1 s2 method w self args kw bm e h h2 => by simp [mcWrapper, h, h2],
    fun s s1 s2 s3 method w self args kw bm c e h h2 h3 => by simp [mcWrapper, h, h2, h3],
    fun s s1 s2 s3 s4 method w self args kw bm c nm e h h2 h3 h4 => by simp [mcWrapper, h, h2, h3, h4],
    fun s s1 s2 s3 s4 method w self args kw bm c nm h h2 h3 h4 => by simp [mcWrapper, h, h2, h3, h4],
    fun s s1 s2 s3 s4 method self args kw bm c nm h h2 h3 h4 => by simp [mcWrapper, h, h2, h3, h4]⟩
  · unfold lruKey
    split
    · exact absurd rfl (h1 _)
    · exact absurd rfl (h2 _)
    · rfl
  · have h6 : ¬ ((N.get s1).ents.length < maxsize ∨ (N.get s1).ents = []) := by
      simp only [not_or]; exact ⟨by omega, h5⟩
    simp only [lruCall, RE.bind_apply, rdL, h, h2, h3]
    simp [h6, wrL]

theorem find_append_last (K : V O → V O → Bool) (c : List (V O × V O)) (key r : V O)
    (hk : K key key = true) (h : c.find? (fun p => K p.1 key) = none) :
    (c ++ [(key, r)]).find? (fun p => K p.1 key) = some (key, r) := by
  rw [List.find?_append, h]; simp [hk]

theorem find_tail_none (K : V O → V O → Bool) (c : List (V O × V O)) (key : V O)
    (h : c.find? (fun p => K p.1 key) = none) : c.tail.find? (fun p => K p.1 key) = none := by
  cases c with
  | nil => rfl
  | cons a t =>
    simp only [List.find?_cons] at h
    split at h
    · simp at h
    · simpa using h

theorem find_touch (K : V O → V O → Bool) (c : Lru O) (key r : V O) (hk : K key key = true) :
    (lruTouch K c key r).ents.find? (fun p => K p.1 key) = some (key, r) := by
  unfold lruTouch
  apply find_append_last K _ key r hk
  rw [List.find?_eq_none]
  intro x hx
  simp [List.mem_filter] at hx
  simp [hx.2]

/-- A call that does not touch the cache leaves its key cached: right after `lruCall` returned
`r`, the next `lruCall` with the same key returns `r` without calling (any function), the link
made most recent. This is the cache's observable effect (`f(x); f(x)` calls `f` once); the
hypothesis that the call leaves the cache alone excludes only clause 5's re-entrant store. -/
theorem lru_find_after (K : V O → V O → Bool) (maxsize : Nat) (N : Lens S (Lru O)) (key : V O)
    (call : R S O (V O)) (s s1 : S) (r : V O) (hN : N.Lawful) (hk : K key key = true)
    (hc : ∀ s', N.get (call s').1 = N.get s')
    (h : lruCall K maxsize N key call s = (s1, .ok r)) :
    (N.get s1).ents.find? (fun p => K p.1 key) = some (key, r) := by
  obtain ⟨gs, ss⟩ := hN
  · revert h
    simp only [lruCall, RE.bind_apply, rdL]
    cases hf : (N.get s).ents.find? (fun p => K p.1 key) with
    | some p =>
      obtain ⟨k1, r0⟩ := p
      simp only [wrL]
      intro h
      simp at h
      obtain ⟨rfl, rfl⟩ := h
      rw [gs]; exact find_touch K _ key _ hk
    | none =>
      simp only
      cases hcall : call s with
      | mk s2 res =>
        have hs2 : N.get s2 = N.get s := by have := hc s; rw [hcall] at this; exact this
        cases res with
        | error e => simp [hcall]
        | ok r1 =>
          simp only [RE.bind_apply, hcall, rdL]
          have hany : (N.get s2).ents.any (fun p => K p.1 key) = false := by
            rw [hs2]
            cases ha : (N.get s).ents.any (fun p => K p.1 key) with
            | false => rfl
            | true =>
              obtain ⟨x, hx, hxk⟩ := List.any_eq_true.mp ha
              rw [List.find?_eq_none] at hf
              exact absurd hxk (by simpa using hf x hx)
          simp only [hany]
          by_cases hroom : (N.get s2).ents.length < maxsize ∨ (N.get s2).ents = []
          · simp only [hroom, ↓reduceIte, wrL, RE.bind_apply, RE.pure_apply]
            intro h; simp at h; obtain ⟨rfl, rfl⟩ := h
            rw [gs]; apply find_append_last K _ key _ hk
            rw [hs2]; exact hf
          · simp only [hroom, ↓reduceIte, wrL, RE.bind_apply, RE.pure_apply]
            intro h; simp at h; obtain ⟨rfl, rfl⟩ := h
            rw [gs]; apply find_append_last K _ key _ hk
            apply find_tail_none; rw [hs2]; exact hf

theorem lru_then_hit (K : V O → V O → Bool) (maxsize : Nat) (N : Lens S (Lru O)) (key : V O)
    (call call' : R S O (V O)) (s s1 : S) (r : V O) (hN : N.Lawful) (hk : K key key = true)
    (hc : ∀ s', N.get (call s').1 = N.get s')
    (h : lruCall K maxsize N key call s = (s1, .ok r)) :
    lruCall K maxsize N key call' s1 = (N.set s1 (lruTouch K (N.get s1) key r), .ok r) := by
  have hfind := lru_find_after K maxsize N key call s s1 r hN hk hc h
  simp [lruCall, rdL, wrL, hfind]


/-- `FastPath`, `_clear_after_fork` and `MetadataPathFinder`, every branch. `FastPath(root)` is
the cached `__new__` with key `(cls, root)` then `self.root = root` on the instance returned (1).
`joinpath`: the instance's stored `zip_path.joinpath` called when present (2), else
`pathlib.Path(self.root, child)` (3). `children()`: `os.listdir(self.root or '.')` succeeding is the
result (4); an `Exception` from it (or from the root's truth) falls to `zip_children()`, whose
result is returned (5), and an `Exception` from that is `[]` (6). `zip_children()`: `zipfile.Path`
raising propagates (7); `names`, then `self.joinpath = zip_path.joinpath` stored BEFORE the names
are iterated (8); the keys deduplicated in order: an end stops (9), a repeated key is skipped
(10), a new one appended (11), a `StopIteration` from a `split` is `RuntimeError` (12).
`mtime`: `os.stat` succeeding is its `st_mtime` (13); an `OSError` clears the instance's `lookup`
cache and gives `None` (14); without a stored cache only `None` (15); another exception
propagates (16: a `ValueError` for a root with a NUL). `lookup(mtime)`: the instance's cache
(created empty on the first call) consulted with the key `(mtime,)` (17). `search(name)`:
`mtime`, then `lookup`, then `.search(name)` (18). `_clear_after_fork`: on POSIX the child's
action is exactly the cache's `cache_clear` (19), elsewhere nothing (20). `invalidate_caches()`
empties `FastPath.__new__`'s cache (21). `_search_paths`: `iter(paths)` raising propagates (22),
else the lazy chain, nothing else run (23). -/
def FastPathRules : Prop :=
  ∀ (d : D S O) (T : Ext S O) (K : V O → V O → Bool) (X : FX S O) (N : Lens S (Lru O))
    (F : V O → Lens S (FPObj O)) (fuel : Nat), N.Lawful → (∀ o, (F o).Lawful) →
  (∀ cls root : V O, fpCall K X N F cls root = (do
    let o ← lruCall K 128 N (lruKey [cls, root]) X.alloc
    let st ← rdL (F o)
    wrL (F o) { st with root := root }
    pure o)) ∧
  (∀ (s : S) self child f, ((F self).get s).joinpath = some f →
    fpJoinpath d X F self child s = d.call f [child] [] s) ∧
  (∀ (s : S) self child, ((F self).get s).joinpath = none →
    fpJoinpath d X F self child s = X.path2 ((F self).get s).root child s) ∧
  (∀ (s s1 s2 : S) self t names, d.truth ((F self).get s).root s = (s1, .ok t) →
    X.listdir (if t then ((F self).get s).root else .str [46]) s1 = (s2, .ok names) →
    fpChildren d T K X F self fuel s = (s2, .ok names)) ∧
  (∀ (s s1 s2 : S) self e ks, ((do
      let st ← rdL (F self)
      let t ← d.truth st.root
      X.listdir (if t then st.root else .str [46])) s) = (s1, .error e) → e.isA "Exception" = true →
    fpZipChildren d T K X F self fuel s1 = (s2, .ok ks) → fpChildren d T K X F self fuel s = (s2, .ok ks)) ∧
  (∀ (s s1 s2 : S) self e e2, ((do
      let st ← rdL (F self)
      let t ← d.truth st.root
      X.listdir (if t then st.root else .str [46])) s) = (s1, .error e) → e.isA "Exception" = true →
    fpZipChildren d T K X F self fuel s1 = (s2, .error e2) → e2.isA "Exception" = true →
    fpChildren d T K X F self fuel s = (s2, .ok [])) ∧
  (∀ (s s1 : S) self e, X.zipPath ((F self).get s).root s = (s1, .error e) →
    fpZipChildren d T K X F self fuel s = (s1, .error e)) ∧
  (∀ (s s1 s2 s3 s4 s5 : S) self zp zr names jp it, X.zipPath ((F self).get s).root s = (s1, .ok zp) →
    d.getattr zp "root" s1 = (s2, .ok zr) → callm d zr "namelist" [] [] s2 = (s3, .ok names) →
    d.getattr zp "joinpath" s3 = (s4, .ok jp) →
    d.iter names ((F self).set s4 { (F self).get s4 with joinpath := some jp }) = (s5, .ok it) →
    fpZipChildren d T K X F self fuel s = zipKeys d T K it fuel [] s5) ∧
  (∀ (s s1 : S) it n acc, (d.next it s = (s1, .ok none) ∨ ∃ e : PE O, d.next it s = (s1, .error e) ∧ e.isA "StopIteration") →
    zipKeys d T K it (n + 1) acc s = (s1, .ok acc)) ∧
  (∀ (s s1 : S) it n acc c, d.next it s = (s1, .ok (some (.str c))) →
    acc.any (K · (.str (c.takeWhile (· ≠ 47)))) = true →
    zipKeys d T K it (n + 1) acc s = zipKeys d T K it n acc s1) ∧
  (∀ (s s1 : S) it n acc c, d.next it s = (s1, .ok (some (.str c))) →
    acc.any (K · (.str (c.takeWhile (· ≠ 47)))) = false →
    zipKeys d T K it (n + 1) acc s = zipKeys d T K it n (acc ++ [.str (c.takeWhile (· ≠ 47))]) s1) ∧
  (∀ (s s1 s2 : S) it n acc child e, d.next it s = (s1, .ok (some child)) → firstSeg d T child s1 = (s2, .error e) →
    e.isA "StopIteration" = true →
    zipKeys d T K it (n + 1) acc s = (s2, .error (mkE "RuntimeError" "generator raised StopIteration"))) ∧
  (∀ (s s1 : S) self m, X.stMtime ((F self).get s).root s = (s1, .ok m) → fpMtime d X F self s = (s1, .ok m)) ∧
  (∀ (s s1 : S) self e c, X.stMtime ((F self).get s).root s = (s1, .error e) → e.isA "OSError" = true →
    ((F self).get s1).lookup = some c →
    fpMtime d X F self s = ((F self).set s1 { (F self).get s1 with lookup := some {} }, .ok .none)) ∧
  (∀ (s s1 : S) self e, X.stMtime ((F self).get s).root s = (s1, .error e) → e.isA "OSError" = true →
    ((F self).get s1).lookup = none → fpMtime d X F self s = (s1, .ok .none)) ∧
  (∀ (s s1 : S) self e, X.stMtime ((F self).get s).root s = (s1, .error e) → e.isA "OSError" = false →
    e.isA "BaseExceptionGroup" = false → fpMtime d X F self s = (s1, .error e)) ∧
  (∀ (s : S) self mtime, fpLookup d T K X F self mtime fuel s =
    lruCall K 128 ⟨fun s => ((F self).get s).lookup.getD {}, fun s c => (F self).set s { (F self).get s with lookup := some c }⟩
      (lruKey [mtime]) (do let cs ← fpChildren d T K X F self fuel; X.mkLookup self cs)
      (match ((F self).get s).lookup with
        | some _ => s
        | none => (F self).set s { (F self).get s with lookup := some {} })) ∧
  (∀ self name : V O, fpSearch d T K X F self name fuel = (do
    let m ← fpMtime d X F self
    let lk ← fpLookup d T K X F self m fuel
    callm d lk "search" [name])) ∧
  (X.hasFork = true → clearAfterFork X N = X.registerAtFork (lruClear N)) ∧
  (X.hasFork = false → ∀ s : S, clearAfterFork X N s = (s, .ok ())) ∧
  (∀ s : S, mpfInvalidate N s = (N.set s {}, .ok .none)) ∧
  (∀ (s s1 : S) paths e, d.iter paths s = (s1, .error e) → searchPaths d paths s = (s1, .error e)) ∧
  (∀ (s s1 : S) paths it, d.iter paths s = (s1, .ok it) → searchPaths d paths s = (s1, .ok { src := it }))

theorem fastPathRules_proven : FastPathRules (S := S) (O := O) := by
  intro d T K X N F fuel hN hF
  refine ⟨fun cls root => rfl,
    fun s self child f h => by simp [fpJoinpath, rdL, h],
    fun s self child h => by simp [fpJoinpath, rdL, h],
    fun s s1 s2 self t names h h2 => by simp [fpChildren, suppressT, rdL, h, h2],
    fun s s1 s2 self e ks h he h2 => ?_,
    fun s s1 s2 self e e2 h he h2 he2 => ?_,
    fun s s1 self e h => by simp [fpZipChildren, rdL, h],
    fun s s1 s2 s3 s4 s5 self zp zr names jp it h h2 h3 h4 h5 => by
      simp [fpZipChildren, rdL, wrL, h, h2, h3, h4, h5],
    fun s s1 it n acc h => ?_,
    fun s s1 it n acc c h h2 => by
      simp only [zipKeys, pyNext, catchC, firstSeg, genGuard, RE.bind_apply, RE.catchIf, h, RE.pure_apply, h2]
      rfl,
    fun s s1 it n acc c h h2 => by
      simp only [zipKeys, pyNext, catchC, firstSeg, genGuard, RE.bind_apply, RE.catchIf, h, RE.pure_apply, h2]
      rfl,
    fun s s1 s2 it n acc child e h h2 he => by simp [zipKeys, pyNext, catchC, genGuard, h, h2, he],
    fun s s1 self m h => by simp [fpMtime, suppressT, rdL, h],
    fun s s1 self e c h he hc => by simp [fpMtime, suppressT, suppressExit, rdL, wrL, h, he, hc],
    fun s s1 self e h he hc => by simp [fpMtime, suppressT, suppressExit, rdL, h, he, hc],
    fun s s1 self e h he he2 => by simp [fpMtime, suppressT, suppressExit, rdL, h, he, he2],
    fun s self mtime => ?_,
    fun self name => rfl,
    fun h => by simp [clearAfterFork, h],
    fun h s => by simp [clearAfterFork, h],
    fun s => rfl,
    fun s s1 paths e h => by simp [searchPaths, h],
    fun s s1 paths it h => by simp [searchPaths, h]⟩
  · unfold fpChildren suppressT
    simp only [RE.bind_apply, RE.catchIf] at h ⊢
    rw [h]
    simp [suppressExit, he, h2]
  · unfold fpChildren suppressT
    simp only [RE.bind_apply, RE.catchIf] at h ⊢
    rw [h]
    simp [suppressExit, he, he2, h2]
  · rcases h with h | ⟨e, h, he⟩
    · simp [zipKeys, pyNext, catchC, h]
    · simp [zipKeys, pyNext, catchC, h, he]
  · simp only [fpLookup, RE.bind_apply, rdL]
    cases hl : ((F self).get s).lookup <;> simp [wrL]

/-- `FastPath(root) is FastPath(root)` (the class docstring, `__init__.py:828-831`): two calls
with the same `root` (and class) return the same instance, the second without allocating, as long
as allocating and the instance's `__init__` leave the class cache alone (`object.__new__` and
the attribute store run no user code: a type invariant) and the key equals itself. After
`invalidate_caches()` the cache holds no link for the key, so the next call misses and allocates
again (`LruMcRules` 4-7). A `__new__` without
the cache (a fresh object each time) fails this. -/
def FastPathIdentityRules : Prop :=
  ∀ (K : V O → V O → Bool) (X : FX S O) (N : Lens S (Lru O)) (F : V O → Lens S (FPObj O))
    (cls root : V O) (s s1 : S) o, N.Lawful →
  K (lruKey [cls, root]) (lruKey [cls, root]) = true →
  (∀ s', N.get (X.alloc s').1 = N.get s') → (∀ o' s' x, N.get ((F o').set s' x) = N.get s') →
  fpCall K X N F cls root s = (s1, .ok o) →
  (fpCall K X N F cls root s1).2 = .ok o ∧
  (∀ s2, mpfInvalidate N s1 = (s2, .ok .none) →
    (N.get s2).ents.find? (fun p => K p.1 (lruKey [cls, root])) = none)

theorem fastPathIdentityRules_proven : FastPathIdentityRules (S := S) (O := O) := by
  intro K X N F cls root s s1 o hN hk ha hF h
  have hN' := hN
  obtain ⟨gs, ss⟩ := hN'
  refine ⟨?_, fun s2 h2 => ?_⟩
  · revert h
    simp only [fpCall, RE.bind_apply]
    cases hl : lruCall K 128 N (lruKey [cls, root]) X.alloc s with
    | mk sa ra =>
      cases ra with
      | error e => simp
      | ok r =>
        simp only [rdL, wrL, RE.pure_apply]
        intro h; simp at h; obtain ⟨rfl, rfl⟩ := h
        have hfa := lru_find_after K 128 N (lruKey [cls, root]) X.alloc s sa r hN hk ha hl
        have hf : ∀ x, (N.get ((F r).set sa x)).ents.find? (fun p => K p.1 (lruKey [cls, root])) =
            some (lruKey [cls, root], r) := by intro x; rw [hF]; exact hfa
        simp [lruCall, rdL, wrL, hf]
  · simp only [mpfInvalidate, lruClear, wrL, RE.bind_apply, RE.pure_apply] at h2
    simp at h2
    obtain ⟨rfl, -⟩ := h2
    simp [gs]

/-- `next()` of the chain `_search_paths` returns, every branch of `chain_next_lock_held`
(`Modules/itertoolsmodule.c:1967-2003`) over the generator `(path.search(prepared) for path in
map(FastPath, paths))`: a cleared source is the end (1); the active iterator's item is returned
(2), its end (or `StopIteration`) moves on to the next source item (3), its other exception
propagates with the chain kept (4); without an active iterator, the source's end clears it (5),
an exception of `next(paths)` (not `StopIteration`) clears it and propagates (6); else
`FastPath(path)` (the cached `__new__`, then `__init__`), `path.search(prepared)`, `iter()` of the
result made active and the loop goes on (7); `search` raising clears the source and propagates,
a `StopIteration` from it turned into `RuntimeError` by the generator (8). -/
def SearchPathsRules : Prop :=
  ∀ (d : D S O) (T : Ext S O) (K : V O → V O → Bool) (X : FX S O) (N : Lens S (Lru O))
    (F : V O → Lens S (FPObj O)) (cls prep : V O) (fuel n : Nat),
  (∀ (s : S) (c : SpChain O), c.done = true →
    spNext d T K X N F cls prep fuel (n + 1) c s = (s, .ok (.ok none, c))) ∧
  (∀ (s s1 : S) (c : SpChain O) it x, c.done = false → c.cur = some it → d.next it s = (s1, .ok (some x)) →
    spNext d T K X N F cls prep fuel (n + 1) c s = (s1, .ok (.ok (some x), c))) ∧
  (∀ (s s1 : S) (c : SpChain O) it, c.done = false → c.cur = some it →
    (d.next it s = (s1, .ok none) ∨ ∃ e : PE O, d.next it s = (s1, .error e) ∧ e.isA "StopIteration") →
    spNext d T K X N F cls prep fuel (n + 1) c s = spNext d T K X N F cls prep fuel n { c with cur := none } s1) ∧
  (∀ (s s1 : S) (c : SpChain O) it e, c.done = false → c.cur = some it → d.next it s = (s1, .error e) →
    e.isA "StopIteration" = false →
    spNext d T K X N F cls prep fuel (n + 1) c s = (s1, .ok (.error e, c))) ∧
  (∀ (s s1 : S) (c : SpChain O), c.done = false → c.cur = none → d.next c.src s = (s1, .ok none) →
    spNext d T K X N F cls prep fuel (n + 1) c s = (s1, .ok (.ok none, { c with done := true }))) ∧
  (∀ (s s1 : S) (c : SpChain O) e, c.done = false → c.cur = none → d.next c.src s = (s1, .error e) →
    e.isA "StopIteration" = false →
    spNext d T K X N F cls prep fuel (n + 1) c s = (s1, .ok (.error e, { c with done := true }))) ∧
  (∀ (s s1 s2 s3 s4 : S) (c : SpChain O) p fp res it, c.done = false → c.cur = none →
    d.next c.src s = (s1, .ok (some p)) → fpCall K X N F cls p s1 = (s2, .ok fp) →
    fpSearch d T K X F fp prep fuel s2 = (s3, .ok res) → d.iter res s3 = (s4, .ok it) →
    spNext d T K X N F cls prep fuel (n + 1) c s = spNext d T K X N F cls prep fuel n { c with cur := some it } s4) ∧
  (∀ (s s1 s2 s3 : S) (c : SpChain O) p fp e, c.done = false → c.cur = none →
    d.next c.src s = (s1, .ok (some p)) → fpCall K X N F cls p s1 = (s2, .ok fp) →
    fpSearch d T K X F fp prep fuel s2 = (s3, .error e) →
    spNext d T K X N F cls prep fuel (n + 1) c s =
      (s3, .ok (.error (if e.isA "StopIteration" then mkE "RuntimeError" "generator raised StopIteration" else e),
        { c with done := true })))

theorem searchPathsRules_proven : SearchPathsRules (S := S) (O := O) := by
  intro d T K X N F cls prep fuel n
  refine ⟨fun s c h => by simp [spNext, h],
    fun s s1 c it x h hc h2 => by simp [spNext, h, hc, tryRL, pyNext, catchC, h2],
    fun s s1 c it h hc h2 => ?_,
    fun s s1 c it e h hc h2 he => by simp [spNext, h, hc, tryRL, pyNext, catchC, h2, he],
    fun s s1 c h hc h2 => by simp [spNext, h, hc, tryRL, pyNext, catchC, h2],
    fun s s1 c e h hc h2 he => by simp [spNext, h, hc, tryRL, pyNext, catchC, h2, he],
    fun s s1 s2 s3 s4 c p fp res it h hc h2 h3 h4 h5 => by
      simp [spNext, h, hc, tryRL, pyNext, catchC, genGuard, h2, h3, h4, h5],
    fun s s1 s2 s3 c p fp e h hc h2 h3 h4 => ?_⟩
  · rcases h2 with h2 | ⟨e, h2, he⟩
    · simp [spNext, h, hc, tryRL, pyNext, catchC, h2]
    · simp [spNext, h, hc, tryRL, pyNext, catchC, h2, he]
  · by_cases he : e.isA "StopIteration" = true
    · have he' : "StopIteration" ∈ e.mro := by simpa [PE.isA] using he
      simp [spNext, h, hc, tryRL, pyNext, catchC, genGuard, h2, h3, h4, he, PE.isA, mkE, he']
    · simp [spNext, h, hc, tryRL, pyNext, catchC, genGuard, h2, h3, h4, he]

end PyLean.ImportSys.Meta

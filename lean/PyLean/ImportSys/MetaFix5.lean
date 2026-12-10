import PyLean.ImportSys.MetaFastProps
import PyLean.ImportSys.MetaBucketProps

/-!
Fifth review round of `importlib.metadata` (CPython 3.15.2): behaviour the earlier statements of
`FastPath.__init__/children/search/lookup`, `method_cache`'s default path and `bucket.__iter__`'s
fill loop left unpinned (`coverage/review/Lib__importlib__metadata__*.tsv`).
-/

namespace PyLean.ImportSys.Meta

open PyLean.ImportSys.Rsrc PyLean.ImportSys.CachePath

variable {S O : Type}

/-- The per-instance `lru_cache` that `method_cache` stores as the instance attribute `lookup`
(`_functools.py:80-81`), as `fpLookup` reads and writes it: absent reads as empty. -/
def fpLL (F : V O → Lens S (FPObj O)) (self : V O) : Lens S (Lru O) :=
  ⟨fun s => ((F self).get s).lookup.getD {}, fun s c => (F self).set s { (F self).get s with lookup := some c }⟩

/-- A miss of `self.lookup(mtime)`: `Lookup(self)` (`__init__.py:873`) over `self.children()`. -/
def fpLkMiss (d : D S O) (T : Ext S O) (K : V O → V O → Bool) (X : FX S O)
    (F : V O → Lens S (FPObj O)) (self : V O) (fuel : Nat) : R S O (V O) := do
  let cs ← fpChildren d T K X F self fuel
  X.mkLookup self cs

theorem fpLL_lawful (F : V O → Lens S (FPObj O)) (self : V O) (hF : (F self).Lawful) :
    (fpLL F self).Lawful := by
  obtain ⟨gs, ss⟩ := hF
  refine ⟨fun s t => ?_, fun s t t' => ?_⟩
  · simp [fpLL, gs]
  · simp [fpLL, gs, ss]

/-- `FastPath`, fifth round. `__init__` (`:839-840`): after the cached `__new__` returned the
instance, `self.root = root` is stored on it, its other attributes kept (1); so the instance
`FastPath(root)` returns has `root` as its `root` attribute afterwards, cached or new (2); a
`__new__` raising propagates, no `__init__` run (3). `children()` (`:845-850`) suppresses exactly
`Exception`: a `BaseException` that is not an `Exception` (`KeyboardInterrupt`, `SystemExit`)
from `os.listdir` (or the root's truth) propagates without running `zip_children` (4), one from
`zip_children` propagates (5); a `BaseExceptionGroup` that is not an `Exception` is split
(`suppress.__exit__`): no rest falls through to `zip_children` (6), a rest is raised (7).
`search(name)` (`:862-863`): the `lookup` cache is consulted at the key `(mtime,)` with the mtime
`os.stat` gave: a stored `Lookup` for it is searched without `children()` running, the link made
most recent (8); after an `OSError` from `os.stat` the instance's cache is emptied, so the search
recomputes `Lookup(self)` over `children()` at the key `(None,)`, the only link then (9).
`lookup(mtime)` (`:871-873`): the first call on an instance stores a new cache on it and misses
(10); a second call with the same mtime on the same instance returns the SAME `Lookup` object
without computing again, the link made most recent (11), as long as computing `Lookup(self)` does
not itself replace the instance's `lookup` attribute (re-entrancy is `LruMcRules` 5). -/
def FpFixRules : Prop :=
  ∀ (d : D S O) (T : Ext S O) (K : V O → V O → Bool) (X : FX S O) (N : Lens S (Lru O))
    (F : V O → Lens S (FPObj O)) (fuel : Nat), (∀ o, (F o).Lawful) →
  (∀ (s sa : S) cls root o, lruCall K 128 N (lruKey [cls, root]) X.alloc s = (sa, .ok o) →
    fpCall K X N F cls root s = ((F o).set sa { (F o).get sa with root := root }, .ok o)) ∧
  (∀ (s s1 : S) cls root o, fpCall K X N F cls root s = (s1, .ok o) → ((F o).get s1).root = root) ∧
  (∀ (s sa : S) cls root e, lruCall K 128 N (lruKey [cls, root]) X.alloc s = (sa, .error e) →
    fpCall K X N F cls root s = (sa, .error e)) ∧
  (∀ (s s1 : S) self e, ((do
      let st ← rdL (F self)
      let t ← d.truth st.root
      X.listdir (if t then st.root else .str [46])) s) = (s1, .error e) →
    e.isA "Exception" = false → e.isA "BaseExceptionGroup" = false →
    fpChildren d T K X F self fuel s = (s1, .error e)) ∧
  (∀ (s s1 s2 : S) self e e2, ((do
      let st ← rdL (F self)
      let t ← d.truth st.root
      X.listdir (if t then st.root else .str [46])) s) = (s1, .error e) → e.isA "Exception" = true →
    fpZipChildren d T K X F self fuel s1 = (s2, .error e2) → e2.isA "Exception" = false →
    e2.isA "BaseExceptionGroup" = false → fpChildren d T K X F self fuel s = (s2, .error e2)) ∧
  (∀ (s s1 s2 s3 : S) self e ks, ((do
      let st ← rdL (F self)
      let t ← d.truth st.root
      X.listdir (if t then st.root else .str [46])) s) = (s1, .error e) →
    e.isA "Exception" = false → e.isA "BaseExceptionGroup" = true → d.split e ["Exception"] s1 = (s2, .ok none) →
    fpZipChildren d T K X F self fuel s2 = (s3, .ok ks) → fpChildren d T K X F self fuel s = (s3, .ok ks)) ∧
  (∀ (s s1 s2 : S) self e r, ((do
      let st ← rdL (F self)
      let t ← d.truth st.root
      X.listdir (if t then st.root else .str [46])) s) = (s1, .error e) →
    e.isA "Exception" = false → e.isA "BaseExceptionGroup" = true → d.split e ["Exception"] s1 = (s2, .ok (some r)) →
    fpChildren d T K X F self fuel s = (s2, .error r)) ∧
  (∀ (s s1 : S) self name m c k1 lk, X.stMtime ((F self).get s).root s = (s1, .ok m) →
    ((F self).get s1).lookup = some c → c.ents.find? (fun p => K p.1 (lruKey [m])) = some (k1, lk) →
    fpSearch d T K X F self name fuel s =
      callm d lk "search" [name] [] ((fpLL F self).set s1 (lruTouch K c (lruKey [m]) lk))) ∧
  (∀ (s s1 s3 : S) self name e c lk, X.stMtime ((F self).get s).root s = (s1, .error e) → e.isA "OSError" = true →
    ((F self).get s1).lookup = some c →
    fpLkMiss d T K X F self fuel ((F self).set s1 { (F self).get s1 with lookup := some {} }) = (s3, .ok lk) →
    ((F self).get s3).lookup = some {} →
    fpSearch d T K X F self name fuel s =
      callm d lk "search" [name] [] ((fpLL F self).set s3 { ents := [(lruKey [.none], lk)] })) ∧
  (∀ (s s3 : S) self m lk, ((F self).get s).lookup = none →
    fpLkMiss d T K X F self fuel ((F self).set s { (F self).get s with lookup := some {} }) = (s3, .ok lk) →
    ((F self).get s3).lookup = some {} →
    fpLookup d T K X F self m fuel s = ((fpLL F self).set s3 { ents := [(lruKey [m], lk)] }, .ok lk)) ∧
  (∀ (s s1 : S) self m lk, K (lruKey [m]) (lruKey [m]) = true →
    (∀ s', ((F self).get (fpLkMiss d T K X F self fuel s').1).lookup = ((F self).get s').lookup) →
    fpLookup d T K X F self m fuel s = (s1, .ok lk) →
    fpLookup d T K X F self m fuel s1 =
      ((fpLL F self).set s1 (lruTouch K ((fpLL F self).get s1) (lruKey [m]) lk), .ok lk))

theorem fpLookup_eq (d : D S O) (T : Ext S O) (K : V O → V O → Bool) (X : FX S O)
    (F : V O → Lens S (FPObj O)) (self mtime : V O) (fuel : Nat) :
    fpLookup d T K X F self mtime fuel = (do
      let st ← rdL (F self)
      match st.lookup with
      | some _ => pure ()
      | none => wrL (F self) { st with lookup := some {} }
      lruCall K 128 (fpLL F self) (lruKey [mtime]) (fpLkMiss d T K X F self fuel)) := rfl

theorem fpFixRules_proven : FpFixRules (S := S) (O := O) := by
  intro d T K X N F fuel hF
  refine ⟨fun s sa cls root o h => by simp [fpCall, rdL, wrL, h],
    fun s s1 cls root o h => ?_,
    fun s sa cls root e h => by simp [fpCall, h],
    fun s s1 self e h he hg => ?_,
    fun s s1 s2 self e e2 h he h2 he2 hg2 => ?_,
    fun s s1 s2 s3 self e ks h he hg h2 h3 => ?_,
    fun s s1 s2 self e r h he hg h2 => ?_,
    fun s s1 self name m c k1 lk h hc hf => ?_,
    fun s s1 s3 self name e c lk h he hc h2 h3 => ?_,
    fun s s3 self m lk hl h2 h3 => ?_,
    fun s s1 self m lk hk hc h => ?_⟩
  · revert h
    simp only [fpCall, RE.bind_apply]
    cases hl : lruCall K 128 N (lruKey [cls, root]) X.alloc s with
    | mk sa ra =>
      cases ra with
      | error e => simp
      | ok r =>
        simp only [rdL, wrL, RE.pure_apply]
        intro h; simp at h; obtain ⟨rfl, rfl⟩ := h
        simp [(hF r).1]
  · unfold fpChildren suppressT
    simp only [RE.bind_apply, RE.catchIf] at h ⊢
    rw [h]
    simp [suppressExit, he, hg]
  · unfold fpChildren suppressT
    simp only [RE.bind_apply, RE.catchIf] at h ⊢
    rw [h]
    simp [suppressExit, he, h2, he2, hg2]
  · unfold fpChildren suppressT
    simp only [RE.bind_apply, RE.catchIf] at h ⊢
    rw [h]
    simp [suppressExit, he, hg, h2, h3]
  · unfold fpChildren suppressT
    simp only [RE.bind_apply, RE.catchIf] at h ⊢
    rw [h]
    simp [suppressExit, he, hg, h2]
  · obtain ⟨gs, ss⟩ := hF self
    have hf' : (((F self).get s1).lookup.getD {}).ents.find? (fun p => K p.1 (lruKey [m])) = some (k1, lk) := by
      simp [hc, hf]
    simp [fpSearch, fpMtime, suppressT, rdL, wrL, h, fpLookup_eq, lruCall, fpLL, hc, hf]
  · obtain ⟨gs, ss⟩ := hF self
    try simp only [] at h2
    simp [fpSearch, fpMtime, suppressT, suppressExit, rdL, wrL, h, he, hc, fpLookup_eq, lruCall, fpLL, gs,
      h2, h3]
  · obtain ⟨gs, ss⟩ := hF self
    try simp only [] at h2
    simp [fpLookup_eq, rdL, wrL, hl, lruCall, fpLL, gs, h2, h3]
  · have hL := fpLL_lawful F self (hF self)
    obtain ⟨gs, ss⟩ := hF self
    -- the ensure step leaves the cache a `some`
    have hens : ∀ s0 : S, ∃ s', fpLookup d T K X F self m fuel s0 =
        lruCall K 128 (fpLL F self) (lruKey [m]) (fpLkMiss d T K X F self fuel) s' ∧
        (fpLL F self).get s' = (fpLL F self).get s0 ∧ ((F self).get s').lookup.isSome := by
      intro s0
      cases hl0 : ((F self).get s0).lookup with
      | some c0 =>
        exact ⟨s0, by simp [fpLookup_eq, rdL, hl0], rfl, by simp [hl0]⟩
      | none =>
        refine ⟨(F self).set s0 { (F self).get s0 with lookup := some {} }, ?_, ?_, ?_⟩
        · simp [fpLookup_eq, rdL, wrL, hl0]
        · simp [fpLL, gs, hl0]
        · simp [gs]
    have hcL : ∀ s', (fpLL F self).get (fpLkMiss d T K X F self fuel s').1 = (fpLL F self).get s' := by
      intro s'; simp only [fpLL]; rw [hc s']
    obtain ⟨s', hs', -, -⟩ := hens s
    rw [hs'] at h
    have hfind := lru_find_after K 128 (fpLL F self) (lruKey [m]) _ s' s1 lk hL hk hcL h
    have hsome : ((F self).get s1).lookup.isSome := by
      cases hl1 : ((F self).get s1).lookup with
      | some _ => rfl
      | none => simp [fpLL, hl1] at hfind
    obtain ⟨c1, hc1⟩ := Option.isSome_iff_exists.mp hsome
    have h2 := lru_then_hit K 128 (fpLL F self) (lruKey [m]) _ (fpLkMiss d T K X F self fuel) s' s1 lk hL hk hcL h
    rw [← h2]
    simp [fpLookup_eq, rdL, hc1]

/-- `method_cache`'s default path (`cache_wrapper` false, so `functools.lru_cache()`,
`_functools.py:75-82`): `types.MethodType` raising (1), `lru_cache()(bound_method)` raising (2),
`method.__name__` raising (3) and `setattr(self, name, cached_method)` raising (4: a `__slots__`
instance, a read-only attribute) each propagate and stop the rest: the method is never called.
-/
def McDefaultRules : Prop :=
  ∀ (d : D S O) (MC : MCX S O) (method self : V O) (args : List (V O)) (kw : List (String × V O)),
  (∀ (s s1 : S) e, MC.methodType method self s = (s1, .error e) →
    mcWrapper d MC method none self args kw s = (s1, .error e)) ∧
  (∀ (s s1 s2 : S) bm e, MC.methodType method self s = (s1, .ok bm) → MC.lruWrap bm s1 = (s2, .error e) →
    mcWrapper d MC method none self args kw s = (s2, .error e)) ∧
  (∀ (s s1 s2 s3 : S) bm c e, MC.methodType method self s = (s1, .ok bm) → MC.lruWrap bm s1 = (s2, .ok c) →
    d.getattr method "__name__" s2 = (s3, .error e) → mcWrapper d MC method none self args kw s = (s3, .error e)) ∧
  (∀ (s s1 s2 s3 s4 : S) bm c nm e, MC.methodType method self s = (s1, .ok bm) → MC.lruWrap bm s1 = (s2, .ok c) →
    d.getattr method "__name__" s2 = (s3, .ok nm) → MC.setattr self nm c s3 = (s4, .error e) →
    mcWrapper d MC method none self args kw s = (s4, .error e))

theorem mcDefaultRules_proven : McDefaultRules (S := S) (O := O) := by
  intro d MC method self args kw
  exact ⟨fun s s1 e h => by simp [mcWrapper, h],
    fun s s1 s2 bm e h h2 => by simp [mcWrapper, h, h2],
    fun s s1 s2 s3 bm c e h h2 h3 => by simp [mcWrapper, h, h2, h3],
    fun s s1 s2 s3 s4 bm c nm e h h2 h3 h4 => by simp [mcWrapper, h, h2, h3, h4]⟩

/-- `bucket.__iter__`'s loop `for item in self._it:` (`_itertools.py:160-163`, `bkFill`), every
branch: the source's end (or a `StopIteration`) ends the fill (1); another exception from it
propagates (2); `self._key(item)` raising propagates (3); the validator raising propagates (4); a
false validator drops the item, the cache untouched, and the loop reads on (5); a true one appends
the item to the END of its key's deque (inserting the key if missing) and reads on (6). In
`__iter__`'s first `next()`: the fill raising finishes the generator and propagates (`pep479`)
(7); a fill leaving the cache empty finishes it with nothing yielded (8). -/
def BucketFillRules : Prop :=
  ∀ (d : D S O) (K : V O → V O → Bool) (L : Lens S (BCache O)) (H : Lens S BIt)
    (it : V O) (kf : V O → R S O (V O)) (vf : Option (V O)) (it2 : V O) (n : Nat),
  H.Lawful →
  (∀ (s s1 : S), (d.next it2 s = (s1, .ok none) ∨ ∃ e : PE O, d.next it2 s = (s1, .error e) ∧ e.isA "StopIteration") →
    bkFill d K L kf vf it2 (n + 1) s = (s1, .ok ())) ∧
  (∀ (s s1 : S) e, d.next it2 s = (s1, .error e) → e.isA "StopIteration" = false →
    bkFill d K L kf vf it2 (n + 1) s = (s1, .error e)) ∧
  (∀ (s s1 s2 : S) item e, d.next it2 s = (s1, .ok (some item)) → kf item s1 = (s2, .error e) →
    bkFill d K L kf vf it2 (n + 1) s = (s2, .error e)) ∧
  (∀ (s s1 s2 s3 : S) item iv e, d.next it2 s = (s1, .ok (some item)) → kf item s1 = (s2, .ok iv) →
    bkValid d vf iv s2 = (s3, .error e) → bkFill d K L kf vf it2 (n + 1) s = (s3, .error e)) ∧
  (∀ (s s1 s2 s3 : S) item iv, d.next it2 s = (s1, .ok (some item)) → kf item s1 = (s2, .ok iv) →
    bkValid d vf iv s2 = (s3, .ok false) → bkFill d K L kf vf it2 (n + 1) s = bkFill d K L kf vf it2 n s3) ∧
  (∀ (s s1 s2 s3 : S) item iv, d.next it2 s = (s1, .ok (some item)) → kf item s1 = (s2, .ok iv) →
    bkValid d vf iv s2 = (s3, .ok true) →
    bkFill d K L kf vf it2 (n + 1) s = bkFill d K L kf vf it2 n
      (L.set s3 (bcSet K (bcGet K (L.get s3) iv).1 iv ((bcGet K (L.get s3) iv).2 ++ [item])))) ∧
  (∀ (s s1 s2 : S) fuel e, H.get s = { gen := .ready, keys := none } →
    d.iter it (H.set s { gen := .running, keys := none }) = (s1, .ok it2) →
    bkFill d K L kf vf it2 fuel s1 = (s2, .error e) →
    bkIterNext d K L H it kf vf fuel s = (H.set s2 { gen := .done, keys := none }, .error (pep479 e))) ∧
  (∀ (s s1 s2 : S) fuel, H.get s = { gen := .ready, keys := none } →
    d.iter it (H.set s { gen := .running, keys := none }) = (s1, .ok it2) →
    bkFill d K L kf vf it2 fuel s1 = (s2, .ok ()) → L.get s2 = [] →
    bkIterNext d K L H it kf vf fuel s = (H.set s2 { gen := .done, keys := none }, .ok none))

theorem bucketFillRules_proven : BucketFillRules (S := S) (O := O) := by
  intro d K L H it kf vf it2 n hH
  obtain ⟨hgs, hss⟩ := hH
  refine ⟨fun s s1 h => ?_,
    fun s s1 e h he => by simp [bkFill, pyNext, catchC, h, he],
    fun s s1 s2 item e h h2 => by simp [bkFill, pyNext, catchC, h, h2],
    fun s s1 s2 s3 item iv e h h2 h3 => by simp [bkFill, pyNext, catchC, h, h2, h3],
    fun s s1 s2 s3 item iv h h2 h3 => by simp [bkFill, pyNext, catchC, h, h2, h3],
    fun s s1 s2 s3 item iv h h2 h3 => by simp [bkFill, pyNext, catchC, rdL, wrL, h, h2, h3],
    fun s s1 s2 fuel e h h2 h3 => by simp [bkIterNext, rdL, wrL, tryRL, h, h2, h3, hss],
    fun s s1 s2 fuel h h2 h3 h4 => by simp [bkIterNext, rdL, wrL, tryRL, h, h2, h3, h4, kitNext, hss]⟩
  rcases h with h | ⟨e, h, he⟩
  · simp [bkFill, pyNext, catchC, h]
  · simp [bkFill, pyNext, catchC, h, he]

end PyLean.ImportSys.Meta

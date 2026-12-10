import PyLean.Registry
import PyLean.ImportSys.MetaBucketProps
import PyLean.ImportSys.MetaFastProps
import PyLean.ImportSys.MetaFix5

/-!
Registry entries for the `importlib.metadata` rows modelled after the fourth review round:
`_itertools.bucket` and `Distribution._prefer_valid` (`MetaBucket.lean`). Difftest: `mds` in
`difftest/importsys_meta.py` (scripted objects, every callback logged; `MetaDiffS.lean`).
-/

namespace PyLean.ImportSys.Meta

open PyLean.Registry PyLean.ImportSys.Rsrc PyLean.ImportSys.CachePath

def BucketAll : Prop := ∀ (S O : Type), BucketRules (S := S) (O := O) ∧ BucketContainsRules (S := S) (O := O) ∧
  BucketFillRules (S := S) (O := O)
theorem bucketAll_proven : BucketAll :=
  fun _ _ => ⟨bucketRules_proven, bucketContainsRules_proven, bucketFillRules_proven⟩

def PreferValidAll : Prop := ∀ (S O : Type), PreferValidRules (S := S) (O := O) ∧ BucketRules (S := S) (O := O)
theorem preferValidAll_proven : PreferValidAll := fun _ _ => ⟨preferValidRules_proven, bucketRules_proven⟩

def FastPathAll : Prop := ∀ (S O : Type), FastPathRules (S := S) (O := O) ∧ FastPathIdentityRules (S := S) (O := O) ∧
  SearchPathsRules (S := S) (O := O) ∧ LruMcRules (S := S) (O := O) ∧ FpFixRules (S := S) (O := O)
theorem fastPathAll_proven : FastPathAll :=
  fun _ _ => ⟨fastPathRules_proven, fastPathIdentityRules_proven, searchPathsRules_proven, lruMcRules_proven,
    fpFixRules_proven⟩

/-- `method_cache`'s observable effect: after the first call the per-instance cache answers the
same arguments without calling the method again (`lru_then_hit`), plus every branch
(`LruMcRules`). -/
def MethodCacheAll : Prop := ∀ (S O : Type), LruMcRules (S := S) (O := O) ∧ McDefaultRules (S := S) (O := O) ∧
  ∀ (K : V O → V O → Bool) (maxsize : Nat) (N : Lens S (Lru O)) (key : V O) (call call' : R S O (V O)) (s s1 : S)
    (r : V O), N.Lawful → K key key = true → (∀ s', N.get (call s').1 = N.get s') →
    lruCall K maxsize N key call s = (s1, .ok r) →
    lruCall K maxsize N key call' s1 = (N.set s1 (lruTouch K (N.get s1) key r), .ok r)
theorem methodCacheAll_proven : MethodCacheAll :=
  fun _ _ => ⟨lruMcRules_proven, mcDefaultRules_proven,
    fun K m N key call call' s s1 r hN hk hc h => lru_then_hit K m N key call call' s s1 r hN hk hc h⟩

def metaEntries2 : List Entry := [
  { id := "importsys-meta-bucket", pyFile := "Lib/importlib/metadata/_itertools.py"
    pyFns := ["bucket.__init__", "bucket.__contains__", "bucket._get_values", "bucket.__iter__",
      "bucket.__getitem__"]
    statement := "bucket(iterable, key, validator=None): iter(iterable) first, then the validator's truth (a false one, even a callable, replaced by lambda x: True). The cache is a defaultdict(deque) whose every lookup inserts a missing key. __getitem__(v): validator(v) false is iter(()), true a fresh lazy generator. _get_values(v) per next(): a non-empty deque for v yields its first item; otherwise next(self._it) until key(item) == v (yielded), caching validated non-matching items at the end of their key's deque and dropping the others; StopIteration from the source ends it, any other exception (key, ==, validator, source) finishes the generator and propagates (StopIteration from a callback is RuntimeError); a re-entrant next() is ValueError('generator already executing'). __contains__(v): validator false is False; next(self[v]) (the validator called again) with StopIteration (also from that second validator call) giving False, else the item put back at the FRONT and True, so `v in b` consumes nothing. __iter__: at the first next(), iter(self._it), the whole source drained into the cache (each item's key, the validator, a true one appending the item at the END of its key's deque, a false one dropping it; the source's end or StopIteration ends the fill, any other exception finishing the generator and propagating), then yield from self._cache.keys() lazily over the live dict (a key inserted meanwhile is RuntimeError('dictionary changed size during iteration'); an empty cache finishes at once)."
    source := "Lib/importlib/metadata/_itertools.py:78-171; Objects/dictobject.c:5671-5735; Objects/genobject.c"
    status := .proven, prop := ``BucketAll, thm := some ``bucketAll_proven
    notes := "MetaBucket.lean (model), MetaBucketProps.BucketRules 1-39, BucketContainsRules and MetaFix5.BucketFillRules 1-8 (bkFill, __iter__'s loop). Difftest mds (op bucket): a bucket over a scripted iterator of objects keyed by attrgetter('name') (names a/b/c/None/True/False or raising), validator None, a function, or a scripted object (call and truth logged), then a random sequence of b[v], next() of the generators, v in b, iter(b) and its next(); every callback logged. Scope: keys hash and compare without user code (str/int/bool/None; K is dict key equality), _it/_key/_validator not reassigned, no subclass. Wrong-function test: a lookup that does not insert the missing key fails 7 (and __iter__ would not yield it); popping the last item instead of the first fails 9; appending a matched item in __contains__ (instead of appendleft) or not putting it back fails BucketContainsRules; caching invalid items fails 16; a validator called once in __contains__ fails 27-29; an eager __iter__ snapshot of the keys fails 37; draining the source in __getitem__ (eager) fails 24; a bkFill that never reads the source fails BucketFillRules 6 (and 1: the end is read from the source), one caching every item regardless of the validator fails 5, one prepending fails 6." },
  { id := "importsys-meta-prefer-valid", pyFile := "Lib/importlib/metadata/__init__.py"
    pyFns := ["Distribution._prefer_valid"]
    statement := "Distribution._prefer_valid(dists): bucket(dists, has_metadata) (iter(dists) at once; validator None) and itertools.chain(buckets[True], buckets[False]), nothing else run. has_metadata(dist) is dist.metadata under ExceptionTrap(MetadataNotFound).passes: True when it succeeds, False on MetadataNotFound (or a subclass), any other exception propagating. next() of the chain reads the True generator first: a distribution whose has_metadata is False is cached under False and served only after the True generator ends; an exception from a generator propagates and finishes it, the chain then moving on at the next call."
    source := "Lib/importlib/metadata/__init__.py:489-502; Lib/importlib/metadata/_context.py:91-118; Lib/importlib/metadata/_itertools.py:114-171; Modules/itertoolsmodule.c:1967-2003"
    status := .proven, prop := ``PreferValidAll, thm := some ``preferValidAll_proven
    notes := "MetaBucketProps.PreferValidRules 1-13 over the bucket model (BucketRules). Difftest mds (op prefer): a scripted iterator of distributions whose metadata succeeds or raises MetadataNotFound, FileNotFoundError (its superclass: not trapped), ValueError, StopIteration (RuntimeError out of the generator) or is missing (AttributeError), drained by next() past the end. Smoke on 3.15.2 (difftest case): dists o1..o5, o2's metadata raising StopIteration and the others succeeding, give o1, then RuntimeError('generator raised StopIteration'), then the end: o3-o5, cached under True by the False generator after the True one finished, are never served. Wrong-function test: chain(buckets[False], buckets[True]) fails 6-7 (the first generator is the True one); a has_metadata trapping every exception fails 3; one trapping FileNotFoundError fails 3 (MetadataNotFound is the subclass); returning the first distribution regardless of metadata fails 13 (a False-keyed one is cached, not yielded)." },
  { id := "importsys-meta-fastpath", pyFile := "Lib/importlib/metadata/__init__.py"
    pyFns := ["_clear_after_fork", "FastPath.__new__", "FastPath.__init__", "FastPath.joinpath",
      "FastPath.children", "FastPath.zip_children", "FastPath.search", "FastPath.mtime", "FastPath.lookup",
      "MetadataPathFinder._search_paths", "MetadataPathFinder.invalidate_caches"]
    statement := "FastPath(root) is the class's bounded lru_cache (maxsize 128) of __new__ keyed by (cls, root), then __init__ setting self.root on the instance returned (afterwards its root attribute is root, its other attributes kept; a raising __new__ runs no __init__), so FastPath(r) is FastPath(r) (the second call allocates nothing) until MetadataPathFinder.invalidate_caches() empties that cache; _clear_after_fork registers exactly that cache_clear for the child on POSIX. joinpath is the instance's stored zip_path.joinpath once zip_children ran, else pathlib.Path(root, child). children(): os.listdir(root or '.'), an Exception from it falling to zip_children(), an Exception from that giving []; exactly Exception is suppressed: a BaseException that is not one (KeyboardInterrupt) from either propagates (from listdir without running zip_children), a BaseExceptionGroup is split (no rest falls through, a rest is raised). zip_children(): zipfile.Path(root), root.namelist(), self.joinpath stored before the names are read, then dict.fromkeys of each name's first '/'-segment (StopIteration in the generator is RuntimeError). mtime: os.stat(root).st_mtime; an OSError clears the instance's lookup cache (if one was stored) and gives None; TypeError/ValueError (e.g. a NUL in the root) propagate. lookup(mtime): the per-instance lru cache method_cache stores (created on the first call, which misses), a miss building Lookup(self) over children(); a second lookup(m) on the same instance returns the same Lookup object without calling children() again. search(name): mtime read first and the cache consulted at (mtime,): a Lookup stored for that mtime is searched without children(); after os.stat's OSError the cache is emptied, so Lookup(self) is rebuilt at (None,). _search_paths: iter(paths) at once, then a lazy itertools.chain over path.search(prepared) for path in map(FastPath, paths), every chain_next branch."
    source := "Lib/importlib/metadata/__init__.py:804-873, 999-1009; Lib/importlib/metadata/_functools.py:75-87; Modules/_functoolsmodule.c:1237-1296, 1408-1616; Modules/itertoolsmodule.c:1967-2003"
    status := .proven, prop := ``FastPathAll, thm := some ``fastPathAll_proven
    notes := "MetaFast.lean (model), MetaFastProps.FastPathRules 1-23, FastPathIdentityRules, SearchPathsRules 1-8, LruMcRules, MetaFix5.FpFixRules 1-11 (__init__ 1-3, children 4-7, search 8-9, lookup 10-11). Difftest mds (op fast): os.listdir/os.stat/zipfile.Path/pathlib.Path replaced by scripted fakes (raising OSError, FileNotFoundError, ValueError, TypeError or returning names), the zip path a scripted object (root.namelist(), joinpath logged), roots '', '/s', '/p/x.egg', '/z.zip', 'a\\x00b'; random sequences of FastPath(root) (identity encoded), children(), mtime, lookup(m), search(name) (Lookup.search results), joinpath, invalidate_caches() and a drained _search_paths(name, roots); every external call logged. Scope: FastPath not subclassed; cache keys (str roots, int/None mtimes) hash without user code; the externals are the OS and zipfile. Wrong-function test: a __new__ without the cache fails FastPathIdentityRules; one keyed by root only passes for one class (stated limit: no subclass); a children() whose second suppress catches only OSError fails 6; storing self.joinpath after iterating names fails 8; a set (unordered) instead of dict.fromkeys fails 11; an mtime suppressing Exception fails 16; an mtime not clearing the cache fails 14; an eager _search_paths (list) fails SearchPathsRules 7 and 23; a chain that stops at an active iterator's exception fails 4 (kept) and 3. Fifth round: an fpCall skipping the root store fails FpFixRules 1-2; a children() with suppress(BaseException) fails 4-5 (a KeyboardInterrupt would give []); a search calling lookup(None) (or not reading mtime) fails 8 (a stored (m,) link would be missed and children() run); a lookup building a fresh cache per call fails 11 (the second call recomputes, mkLookup is arbitrary); one sharing a class-level cache fails 10 (first call on an instance must miss)." },
  { id := "importsys-meta-method-cache", pyFile := "Lib/importlib/metadata/_functools.py"
    pyFns := ["method_cache"]
    statement := "method_cache(method, cache_wrapper=None): cache_wrapper's truth decides (a false one replaced by functools.lru_cache()); wrapper.cache_clear() before any call is None; wrapper(self, *args, **kwargs) runs types.MethodType(method, self), cache_wrapper(bound) (or a new lru_cache wrapper), method.__name__, setattr(self, name, cached), cached(*args, **kwargs), each raising stopping the rest, on the user cache_wrapper path and on the default lru_cache() path alike (the method never called). The bounded lru_cache: a hit returns the cached result without calling and makes it most recent; a miss calls (its exception stores nothing), does not overwrite a key stored during the call, appends while below maxsize and evicts the oldest when full; so after a call that returns r, the same key returns r again without calling."
    source := "Lib/importlib/metadata/_functools.py:8-87; Modules/_functoolsmodule.c:1237-1296, 1408-1616, 1796-1815"
    status := .proven, prop := ``MethodCacheAll, thm := some ``methodCacheAll_proven
    notes := "MetaFast.mcInit/mcWrapper/lruCall, MetaFastProps.LruMcRules 1-18, lru_then_hit and MetaFix5.McDefaultRules 1-4 (the default path's failures). Difftest: mds op fast exercises the module's one use, FastPath.lookup (fpLookup specializes mcWrapper with lru_cache(): the per-instance cache stored on the first call, a hit returning the same Lookup object, cache_clear from mtime); mcWrapper with a user cache_wrapper is not difftested (no caller in the module passes one). Scope: keys hash and compare without user code (K); typed=False; positional arguments only in the key. Wrong-function test: a cache that calls on a hit fails 3 and lru_then_hit; storing on an exception fails 4; overwriting a key added during the call fails 5; evicting the newest fails 7; a wrapper that sets the attribute after calling fails 16-17; one that ignores a true cache_wrapper fails 9; a default path that swallows a setattr, __name__ or lru_cache() error and calls the method anyway fails McDefaultRules 2-4." }
]

end PyLean.ImportSys.Meta

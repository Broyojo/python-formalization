import PyLean.Registry
import PyLean.ImportSys.MetaBucketProps

/-!
Registry entries for the `importlib.metadata` rows modelled after the fourth review round:
`_itertools.bucket` and `Distribution._prefer_valid` (`MetaBucket.lean`). Difftest: `mds` in
`difftest/importsys_meta.py` (scripted objects, every callback logged; `MetaDiffS.lean`).
-/

namespace PyLean.ImportSys.Meta

open PyLean.Registry

def BucketAll : Prop := ∀ (S O : Type), BucketRules (S := S) (O := O) ∧ BucketContainsRules (S := S) (O := O)
theorem bucketAll_proven : BucketAll := fun _ _ => ⟨bucketRules_proven, bucketContainsRules_proven⟩

def PreferValidAll : Prop := ∀ (S O : Type), PreferValidRules (S := S) (O := O) ∧ BucketRules (S := S) (O := O)
theorem preferValidAll_proven : PreferValidAll := fun _ _ => ⟨preferValidRules_proven, bucketRules_proven⟩

def metaEntries2 : List Entry := [
  { id := "importsys-meta-bucket", pyFile := "Lib/importlib/metadata/_itertools.py"
    pyFns := ["bucket.__init__", "bucket.__contains__", "bucket._get_values", "bucket.__iter__",
      "bucket.__getitem__"]
    statement := "bucket(iterable, key, validator=None): iter(iterable) first, then the validator's truth (a false one, even a callable, replaced by lambda x: True). The cache is a defaultdict(deque) whose every lookup inserts a missing key. __getitem__(v): validator(v) false is iter(()), true a fresh lazy generator. _get_values(v) per next(): a non-empty deque for v yields its first item; otherwise next(self._it) until key(item) == v (yielded), caching validated non-matching items at the end of their key's deque and dropping the others; StopIteration from the source ends it, any other exception (key, ==, validator, source) finishes the generator and propagates (StopIteration from a callback is RuntimeError); a re-entrant next() is ValueError('generator already executing'). __contains__(v): validator false is False; next(self[v]) (the validator called again) with StopIteration (also from that second validator call) giving False, else the item put back at the FRONT and True, so `v in b` consumes nothing. __iter__: at the first next(), iter(self._it), the whole source drained into the cache, then yield from self._cache.keys() lazily over the live dict (a key inserted meanwhile is RuntimeError('dictionary changed size during iteration'))."
    source := "Lib/importlib/metadata/_itertools.py:78-171; Objects/dictobject.c:5671-5735; Objects/genobject.c"
    status := .proven, prop := ``BucketAll, thm := some ``bucketAll_proven
    notes := "MetaBucket.lean (model), MetaBucketProps.BucketRules 1-39 and BucketContainsRules. Difftest mds (op bucket): a bucket over a scripted iterator of objects keyed by attrgetter('name') (names a/b/c/None/True/False or raising), validator None, a function, or a scripted object (call and truth logged), then a random sequence of b[v], next() of the generators, v in b, iter(b) and its next(); every callback logged. Scope: keys hash and compare without user code (str/int/bool/None; K is dict key equality), _it/_key/_validator not reassigned, no subclass. Wrong-function test: a lookup that does not insert the missing key fails 7 (and __iter__ would not yield it); popping the last item instead of the first fails 9; appending a matched item in __contains__ (instead of appendleft) or not putting it back fails BucketContainsRules; caching invalid items fails 16; a validator called once in __contains__ fails 27-29; an eager __iter__ snapshot of the keys fails 37; draining the source in __getitem__ (eager) fails 24." },
  { id := "importsys-meta-prefer-valid", pyFile := "Lib/importlib/metadata/__init__.py"
    pyFns := ["Distribution._prefer_valid"]
    statement := "Distribution._prefer_valid(dists): bucket(dists, has_metadata) (iter(dists) at once; validator None) and itertools.chain(buckets[True], buckets[False]), nothing else run. has_metadata(dist) is dist.metadata under ExceptionTrap(MetadataNotFound).passes: True when it succeeds, False on MetadataNotFound (or a subclass), any other exception propagating. next() of the chain reads the True generator first: a distribution whose has_metadata is False is cached under False and served only after the True generator ends; an exception from a generator propagates and finishes it, the chain then moving on at the next call."
    source := "Lib/importlib/metadata/__init__.py:489-502; Lib/importlib/metadata/_context.py:91-118; Lib/importlib/metadata/_itertools.py:114-171; Modules/itertoolsmodule.c:1967-2003"
    status := .proven, prop := ``PreferValidAll, thm := some ``preferValidAll_proven
    notes := "MetaBucketProps.PreferValidRules 1-13 over the bucket model (BucketRules). Difftest mds (op prefer): a scripted iterator of distributions whose metadata succeeds or raises MetadataNotFound, FileNotFoundError (its superclass: not trapped), ValueError, StopIteration (RuntimeError out of the generator) or is missing (AttributeError), drained by next() past the end. Smoke on 3.15.2 (difftest case): dists o1..o5, o2's metadata raising StopIteration and the others succeeding, give o1, then RuntimeError('generator raised StopIteration'), then the end: o3-o5, cached under True by the False generator after the True one finished, are never served. Wrong-function test: chain(buckets[False], buckets[True]) fails 6-7 (the first generator is the True one); a has_metadata trapping every exception fails 3; one trapping FileNotFoundError fails 3 (MetadataNotFound is the subclass); returning the first distribution regardless of metadata fails 13 (a False-keyed one is cached, not yielded)." }
]

end PyLean.ImportSys.Meta

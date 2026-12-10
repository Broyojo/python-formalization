import PyLean.ImportSys.ResReaders

/-!
Properties of `Lib/importlib/resources/readers.py` and `simple.py` (CPython 3.15.2), for every
dispatcher `d` and every external `X`. Each docstring lists the branches, `try`s and raises of
the body and the clause that fixes each.
-/

namespace PyLean.ImportSys.Rsrc

open PyLean.ImportSys.CachePath

variable {S O : Type}

/-- `FileReader.__init__(loader)` (`readers.py:22-23`) and the `resource_path` of `FileReader`
(`:25-31`) and `NamespaceReader` (`:175-181`). `__init__`: `loader.path`, `pathlib.Path(...)`,
`.parent`, in that order, each may raise. `resource_path`: `self.path.joinpath(resource)` then
`str()` of it, each may raise. No branch. Clauses:
1-3. each `__init__` step raising propagates with nothing after it run;
4. all succeed: a `FileReader` whose `path` is the `.parent` read (not the `Path` itself);
5-6. `resource_path`: the `joinpath` call (one argument, the resource) raising propagates; the
   `str()` raising propagates; 7. otherwise that exact `str`. -/
def FileReaderRules : Prop :=
  ∀ (d : D S O) (X : Ext S O) (s : S),
  (∀ loader s1 e, d.getattr loader "path" s = (s1, .error e) →
    fileReaderInit d X loader s = (s1, .error e)) ∧
  (∀ loader s1 p s2 e, d.getattr loader "path" s = (s1, .ok p) → X.pathOf p s1 = (s2, .error e) →
    fileReaderInit d X loader s = (s2, .error e)) ∧
  (∀ loader s1 p s2 q s3 e, d.getattr loader "path" s = (s1, .ok p) → X.pathOf p s1 = (s2, .ok q) →
    d.getattr q "parent" s2 = (s3, .error e) → fileReaderInit d X loader s = (s3, .error e)) ∧
  (∀ loader s1 p s2 q s3 par, d.getattr loader "path" s = (s1, .ok p) → X.pathOf p s1 = (s2, .ok q) →
    d.getattr q "parent" s2 = (s3, .ok par) → fileReaderInit d X loader s = (s3, .ok (.fileReader par))) ∧
  (∀ path res s1 e, callm d path "joinpath" [res] [] s = (s1, .error e) →
    pathResourcePath d X path res s = (s1, .error e)) ∧
  (∀ path res s1 t s2 e, callm d path "joinpath" [res] [] s = (s1, .ok t) → X.strOf t s1 = (s2, .error e) →
    pathResourcePath d X path res s = (s2, .error e)) ∧
  (∀ path res s1 t s2 r, callm d path "joinpath" [res] [] s = (s1, .ok t) → X.strOf t s1 = (s2, .ok r) →
    pathResourcePath d X path res s = (s2, .ok (.str r)))

theorem fileReaderRules_proven : FileReaderRules (S := S) (O := O) := by
  intro d X s
  refine ⟨fun l s1 e h => ?_, fun l s1 p s2 e h h2 => ?_, fun l s1 p s2 q s3 e h h2 h3 => ?_,
    fun l s1 p s2 q s3 par h h2 h3 => ?_, fun p r s1 e h => ?_, fun p r s1 t s2 e h h2 => ?_,
    fun p r s1 t s2 x h h2 => ?_⟩
  · simp [fileReaderInit, h]
  · simp [fileReaderInit, h, h2]
  · simp [fileReaderInit, h, h2, h3]
  · simp [fileReaderInit, h, h2, h3]
  · simp [pathResourcePath, h]
  · simp [pathResourcePath, h, h2]
  · simp [pathResourcePath, h, h2]

/-- `_, _, name = r` (`UNPACK_SEQUENCE 3`: the exact tuple/list fast path, else
`_PyEval_UnpackIterableStackRef`, `Python/ceval.c:2357-2425`), as `ZipReader.__init__` uses it on
`module.rpartition('.')`. Branches of the body, each with its clause:
1. an exact tuple/list built here of length 3: its last item; shorter: `not enough values to
   unpack (expected 3, got n)`; longer: `too many values to unpack (expected 3, got n)`;
2. an exact `str` by its characters (`'abc'` gives `'c'`; longer: `(expected 3)` with no count,
   a `str` not being a list/tuple/dict);
3. a value that is neither an opaque object nor iterable (`None`, `bool`, `int`, a class, a bound
   method, an instance of the classes of these files): `cannot unpack non-iterable X object`,
   nothing called;
4. an opaque object: `iter()` raising a `TypeError` when its type has no `tp_iter` and is not a
   sequence becomes `cannot unpack non-iterable X object` (`X` its `tp_name`); any other
   exception of `iter()` (another class, or a type with `__iter__`) propagates as it is;
5. each of the three `next`s raising propagates; an end after `i` items is `not enough values to
   unpack (expected 3, got i)`;
6. the fourth `next`: the end gives the third item; raising propagates; an item is `too many
   values to unpack (expected 3, got n)` for an exact list/tuple/dict of size `n`, and
   `(expected 3)` for anything else. -/
def Unpack3Rules : Prop :=
  ∀ (d : D S O) (X : Ext S O) (s : S),
  (∀ a b c, unpack3Last d X (.tup [a, b, c]) s = (s, .ok c)) ∧
  (∀ xs : List (V O), xs.length < 3 → unpack3Last d X (.tup xs) s = (s, .error (notEnough3 xs.length))) ∧
  (∀ xs : List (V O), 3 < xs.length →
    unpack3Last d X (.tup xs) s = (s, .error (tooMany3 (some xs.length)))) ∧
  (∀ a b c e, unpack3Last d X (.tup [a, b, c, e]) s =
    (s, .error (mkE "ValueError" "too many values to unpack (expected 3, got 4)"))) ∧
  (∀ a b c : Nat, unpack3Last d X (.str [a, b, c]) s = (s, .ok (.str [c]))) ∧
  (∀ a b c e : Nat, unpack3Last d X (.str [a, b, c, e]) s =
    (s, .error (mkE "ValueError" "too many values to unpack (expected 3)"))) ∧
  (∀ v : V O, iterableV v = false → (∀ o, v ≠ .obj o) →
    unpack3Last d X v s = (s, .error (nonIterable3 v.tname))) ∧
  unpack3Last d X .none s =
    (s, .error (mkE "TypeError" "cannot unpack non-iterable NoneType object")) ∧
  (∀ r nm : V O, unpack3Last d X (.child r nm) s =
    (s, .error (mkE "TypeError" "cannot unpack non-iterable ChildPath object"))) ∧
  (∀ (o : O) s1 e, d.iter (.obj o) s = (s1, .error e) → e.isA "TypeError" = true →
    ∀ t, X.iterKind o = .noIter t →
    unpack3Last d X (.obj o) s = (s1, .error (mkE "TypeError" s!"cannot unpack non-iterable {t} object"))) ∧
  (∀ (o : O) s1 e, d.iter (.obj o) s = (s1, .error e) →
    (e.isA "TypeError" = false ∨ ∀ t, X.iterKind o ≠ .noIter t) →
    unpack3Last d X (.obj o) s = (s1, .error e)) ∧
  (∀ (o : O) s1 it s2 e, d.iter (.obj o) s = (s1, .ok it) → d.next it s1 = (s2, .error e) →
    unpack3Last d X (.obj o) s = (s2, .error e)) ∧
  (∀ (o : O) s1 it s2, d.iter (.obj o) s = (s1, .ok it) → d.next it s1 = (s2, .ok none) →
    unpack3Last d X (.obj o) s =
      (s2, .error (mkE "ValueError" "not enough values to unpack (expected 3, got 0)"))) ∧
  (∀ (o : O) s1 it s2 a s3,
    d.iter (.obj o) s = (s1, .ok it) → d.next it s1 = (s2, .ok (some a)) →
    (∀ e, d.next it s2 = (s3, .error e) → unpack3Last d X (.obj o) s = (s3, .error e)) ∧
    (d.next it s2 = (s3, .ok none) → unpack3Last d X (.obj o) s =
      (s3, .error (mkE "ValueError" "not enough values to unpack (expected 3, got 1)")))) ∧
  (∀ (o : O) s1 it s2 a s3 b s4,
    d.iter (.obj o) s = (s1, .ok it) → d.next it s1 = (s2, .ok (some a)) →
    d.next it s2 = (s3, .ok (some b)) →
    (∀ e, d.next it s3 = (s4, .error e) → unpack3Last d X (.obj o) s = (s4, .error e)) ∧
    (d.next it s3 = (s4, .ok none) → unpack3Last d X (.obj o) s =
      (s4, .error (mkE "ValueError" "not enough values to unpack (expected 3, got 2)")))) ∧
  (∀ (o : O) s1 it s2 a s3 b s4 c s5,
    d.iter (.obj o) s = (s1, .ok it) → d.next it s1 = (s2, .ok (some a)) →
    d.next it s2 = (s3, .ok (some b)) → d.next it s3 = (s4, .ok (some c)) →
    (d.next it s4 = (s5, .ok none) → unpack3Last d X (.obj o) s = (s5, .ok c)) ∧
    (∀ e, d.next it s4 = (s5, .error e) → unpack3Last d X (.obj o) s = (s5, .error e)) ∧
    (∀ x n, d.next it s4 = (s5, .ok (some x)) → X.iterKind o = .exact n → 3 < n →
      unpack3Last d X (.obj o) s = (s5, .error (tooMany3 (some n)))) ∧
    (∀ x, d.next it s4 = (s5, .ok (some x)) → X.iterKind o = .exact 4 →
      unpack3Last d X (.obj o) s =
        (s5, .error (mkE "ValueError" "too many values to unpack (expected 3, got 4)"))) ∧
    (∀ x, d.next it s4 = (s5, .ok (some x)) → (∀ n, X.iterKind o ≠ .exact n) →
      unpack3Last d X (.obj o) s =
        (s5, .error (mkE "ValueError" "too many values to unpack (expected 3)"))))

theorem unpack3Rules_proven : Unpack3Rules (S := S) (O := O) := by
  intro d X s
  refine ⟨fun a b c => ?_, fun xs hl => ?_, fun xs hl => ?_, fun a b c e => ?_,
    fun a b c => ?_, fun a b c e => ?_, fun v hi ho => ?_, ?_, fun r nm => ?_,
    fun o s1 e h hT t hk => ?_, fun o s1 e h hn => ?_,
    fun o s1 it s2 e h h2 => ?_, fun o s1 it s2 h h2 => ?_,
    fun o s1 it s2 a s3 h h2 => ⟨fun e h3 => ?_, fun h3 => ?_⟩,
    fun o s1 it s2 a s3 b s4 h h2 h3 => ⟨fun e h4 => ?_, fun h4 => ?_⟩,
    fun o s1 it s2 a s3 b s4 c s5 h h2 h3 h4 =>
      ⟨fun h5 => ?_, fun e h5 => ?_, fun x n h5 hk hn => ?_, fun x h5 hk => ?_,
       fun x h5 hk => ?_⟩⟩
  · simp [unpack3Last]
  · rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩ <;> (try simp only [List.length_cons, List.length_nil] at hl) <;>
      first | omega | simp [unpack3Last]
  · rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨e, t⟩⟩⟩⟩ <;> (try simp only [List.length_cons, List.length_nil] at hl) <;>
      first | omega | (simp [unpack3Last]; rw [if_neg (by omega)]; rfl)
  · simp [unpack3Last, tooMany3, mkE] <;> congr 1
  · simp [unpack3Last]
  · simp [unpack3Last, tooMany3]
  · cases v <;> simp_all [unpack3Last, iterableV]
  · simp [unpack3Last, iterableV, nonIterable3, V.tname, mkE] <;> congr 1
  · simp [unpack3Last, iterableV, nonIterable3, V.tname, mkE] <;> congr 1
  · simp [unpack3Last, RE.catchIf, h, hT, hk, nonIterable3]
  · rcases hn with hn | hn
    · simp [unpack3Last, RE.catchIf, h, hn]
    · cases hk : X.iterKind o <;> simp_all [unpack3Last, RE.catchIf]
  · simp [unpack3Last, RE.catchIf, h, h2]
  · simp [unpack3Last, RE.catchIf, h, h2, notEnough3, mkE] <;> congr 1
  · simp [unpack3Last, RE.catchIf, h, h2, h3]
  · simp [unpack3Last, RE.catchIf, h, h2, h3, notEnough3, mkE] <;> congr 1
  · simp [unpack3Last, RE.catchIf, h, h2, h3, h4]
  · simp [unpack3Last, RE.catchIf, h, h2, h3, h4, notEnough3, mkE] <;> congr 1
  · simp [unpack3Last, RE.catchIf, h, h2, h3, h4, h5]
  · simp [unpack3Last, RE.catchIf, h, h2, h3, h4, h5]
  · simp [unpack3Last, RE.catchIf, h, h2, h3, h4, h5, hk, hn]
  · simp [unpack3Last, RE.catchIf, h, h2, h3, h4, h5, hk, tooMany3, mkE] <;> congr 1
  · cases hk' : X.iterKind o <;> simp_all [unpack3Last, RE.catchIf, tooMany3]

/-- `ZipReader` (`readers.py:37-60`). `__init__`: `loader.prefix`, `.replace('\\', '/')`,
`loader.is_package(module)` and its truth test; true: `module.rpartition('.')`, the unpacking,
`name + '/'`, `prefix += ...`; then `loader.archive`. `files()`: `zipfile.Path(self.archive,
self.prefix)`. `open_resource`: `TraversableResources.open_resource` (`self.files().joinpath(r)
.open('rb')`) inside `try`; a `KeyError` becomes `FileNotFoundError(exc.args[0])`.
`is_resource(path)`: `t = self.files().joinpath(path)`, then `t.is_file() and t.exists()`.
Clauses:
1. __init__: the prefix read and `replace` raising propagate; the `is_package` call and its truth
   raising propagate; false: `ZipReader(replaced prefix, archive)` with nothing about `module`
   read, the archive read last (raising propagates); true: `rpartition` raising propagates, its
   unpacking raising propagates, `+` then `+=` raising propagate, else the prefix is
   `prefix += name + '/'`;
2. files: `zipfile.Path` with the archive first and the prefix second;
3. open_resource: success passes through; a `KeyError` with arguments `a :: _` becomes
   `FileNotFoundError(a)`, one with none `IndexError`; any other exception propagates as is;
4. is_resource: `files`, `joinpath`, `is_file` raising propagate; a false `is_file()` result is
   returned as it is without calling `exists`; a true one gives `exists()`'s outcome. -/
def ZipReaderRules : Prop :=
  ∀ (d : D S O) (X : Ext S O) (s : S),
  (∀ l m s1 e, d.getattr l "prefix" s = (s1, .error e) → zipReaderInit d X l m s = (s1, .error e)) ∧
  (∀ l m s1 p0 s2 e, d.getattr l "prefix" s = (s1, .ok p0) →
    callm d p0 "replace" [.str (u "\\"), .str (u "/")] [] s1 = (s2, .error e) →
    zipReaderInit d X l m s = (s2, .error e)) ∧
  (∀ l m s1 p0 s2 p,
    d.getattr l "prefix" s = (s1, .ok p0) →
    callm d p0 "replace" [.str (u "\\"), .str (u "/")] [] s1 = (s2, .ok p) →
    (∀ s3 e, callm d l "is_package" [m] [] s2 = (s3, .error e) →
      zipReaderInit d X l m s = (s3, .error e)) ∧
    (∀ s3 ip s4 e, callm d l "is_package" [m] [] s2 = (s3, .ok ip) → d.truth ip s3 = (s4, .error e) →
      zipReaderInit d X l m s = (s4, .error e)) ∧
    (∀ s3 ip s4, callm d l "is_package" [m] [] s2 = (s3, .ok ip) → d.truth ip s3 = (s4, .ok false) →
      (∀ s5 e, d.getattr l "archive" s4 = (s5, .error e) → zipReaderInit d X l m s = (s5, .error e)) ∧
      (∀ s5 a, d.getattr l "archive" s4 = (s5, .ok a) →
        zipReaderInit d X l m s = (s5, .ok (.zipReader p a)))) ∧
    (∀ s3 ip s4, callm d l "is_package" [m] [] s2 = (s3, .ok ip) → d.truth ip s3 = (s4, .ok true) →
      (∀ s5 e, callm d m "rpartition" [.str (u ".")] [] s4 = (s5, .error e) →
        zipReaderInit d X l m s = (s5, .error e)) ∧
      (∀ s5 r s6 e, callm d m "rpartition" [.str (u ".")] [] s4 = (s5, .ok r) →
        unpack3Last d X r s5 = (s6, .error e) → zipReaderInit d X l m s = (s6, .error e)) ∧
      (∀ s5 r s6 nm s7 e, callm d m "rpartition" [.str (u ".")] [] s4 = (s5, .ok r) →
        unpack3Last d X r s5 = (s6, .ok nm) → X.binop "+" nm (.str (u "/")) s6 = (s7, .error e) →
        zipReaderInit d X l m s = (s7, .error e)) ∧
      (∀ s5 r s6 nm s7 suf s8 e, callm d m "rpartition" [.str (u ".")] [] s4 = (s5, .ok r) →
        unpack3Last d X r s5 = (s6, .ok nm) → X.binop "+" nm (.str (u "/")) s6 = (s7, .ok suf) →
        X.binop "+=" p suf s7 = (s8, .error e) → zipReaderInit d X l m s = (s8, .error e)) ∧
      (∀ s5 r s6 nm s7 suf s8 p' s9 a, callm d m "rpartition" [.str (u ".")] [] s4 = (s5, .ok r) →
        unpack3Last d X r s5 = (s6, .ok nm) → X.binop "+" nm (.str (u "/")) s6 = (s7, .ok suf) →
        X.binop "+=" p suf s7 = (s8, .ok p') → d.getattr l "archive" s8 = (s9, .ok a) →
        zipReaderInit d X l m s = (s9, .ok (.zipReader p' a))))) ∧
  (∀ p a, zipFiles X p a s = X.zipPath a p s) ∧
  (∀ self res s1 v, trOpenResource d self res s = (s1, .ok v) → zipOpenResource d self res s = (s1, .ok v)) ∧
  (∀ self res s1 e, trOpenResource d self res s = (s1, .error e) → e.isA "KeyError" = true →
    zipOpenResource d self res s = (s1, .error (match e.args with
      | a :: _ => mkEA "FileNotFoundError" [a]
      | [] => mkE "IndexError" "tuple index out of range"))) ∧
  (∀ self res s1 e, trOpenResource d self res s = (s1, .error e) → e.isA "KeyError" = false →
    zipOpenResource d self res s = (s1, .error e)) ∧
  (∀ self path s1 e, callm d self "files" [] [] s = (s1, .error e) →
    zipIsResource d self path s = (s1, .error e)) ∧
  (∀ self path s1 f s2 e, callm d self "files" [] [] s = (s1, .ok f) →
    callm d f "joinpath" [path] [] s1 = (s2, .error e) → zipIsResource d self path s = (s2, .error e)) ∧
  (∀ self path s1 f s2 t,
    callm d self "files" [] [] s = (s1, .ok f) → callm d f "joinpath" [path] [] s1 = (s2, .ok t) →
    (∀ s3 e, callm d t "is_file" [] [] s2 = (s3, .error e) → zipIsResource d self path s = (s3, .error e)) ∧
    (∀ s3 r s4 e, callm d t "is_file" [] [] s2 = (s3, .ok r) → d.truth r s3 = (s4, .error e) →
      zipIsResource d self path s = (s4, .error e)) ∧
    (∀ s3 r s4, callm d t "is_file" [] [] s2 = (s3, .ok r) → d.truth r s3 = (s4, .ok false) →
      zipIsResource d self path s = (s4, .ok r)) ∧
    (∀ s3 r s4, callm d t "is_file" [] [] s2 = (s3, .ok r) → d.truth r s3 = (s4, .ok true) →
      zipIsResource d self path s = callm d t "exists" [] [] s4))

theorem zipReaderRules_proven : ZipReaderRules (S := S) (O := O) := by
  intro d X s
  refine ⟨fun l m s1 e h => ?_, fun l m s1 p0 s2 e h h2 => ?_,
    fun l m s1 p0 s2 p h h2 => ⟨fun s3 e h3 => ?_, fun s3 ip s4 e h3 h4 => ?_,
      fun s3 ip s4 h3 h4 => ⟨fun s5 e h5 => ?_, fun s5 a h5 => ?_⟩,
      fun s3 ip s4 h3 h4 => ⟨fun s5 e h5 => ?_, fun s5 r s6 e h5 h6 => ?_,
        fun s5 r s6 nm s7 e h5 h6 h7 => ?_, fun s5 r s6 nm s7 suf s8 e h5 h6 h7 h8 => ?_,
        fun s5 r s6 nm s7 suf s8 p' s9 a h5 h6 h7 h8 h9 => ?_⟩⟩,
    fun p a => rfl, fun self res s1 v h => ?_, fun self res s1 e h hk => ?_,
    fun self res s1 e h hk => ?_, fun self path s1 e h => ?_, fun self path s1 f s2 e h h2 => ?_,
    fun self path s1 f s2 t h h2 => ⟨fun s3 e h3 => ?_, fun s3 r s4 e h3 h4 => ?_,
      fun s3 r s4 h3 h4 => ?_, fun s3 r s4 h3 h4 => ?_⟩⟩
  · simp [zipReaderInit, h]
  · simp [zipReaderInit, h, h2]
  · simp [zipReaderInit, h, h2, h3]
  · simp [zipReaderInit, h, h2, h3, h4]
  · simp [zipReaderInit, h, h2, h3, h4, h5]
  · simp [zipReaderInit, h, h2, h3, h4, h5]
  · simp [zipReaderInit, h, h2, h3, h4, h5]
  · simp [zipReaderInit, h, h2, h3, h4, h5, h6]
  · simp [zipReaderInit, h, h2, h3, h4, h5, h6, h7]
  · simp [zipReaderInit, h, h2, h3, h4, h5, h6, h7, h8]
  · simp [zipReaderInit, h, h2, h3, h4, h5, h6, h7, h8, h9]
  · simp [zipOpenResource, catchC, h]
  · cases ha : e.args <;> simp [zipOpenResource, catchC, h, hk, ha]
  · simp [zipOpenResource, catchC, h, hk]
  · simp [zipIsResource, h]
  · simp [zipIsResource, h, h2]
  · simp [zipIsResource, h, h2, h3]
  · simp [zipIsResource, h, h2, h3, h4]
  · simp [zipIsResource, h, h2, h3, h4]
  · simp [zipIsResource, h, h2, h3, h4]

/-- The `MultiplexedPath` methods that do not iterate (`readers.py:85-89`, `:124-133`):
`__repr__` (`', '.join(f"'{path}'" for path in self._paths)`: every path formatted, in order,
before the join; a `format` raising propagates, a `StopIteration` from it becomes `RuntimeError`),
`read_bytes`/`read_text`/`open` (`FileNotFoundError(f'{self} is not a file')`, `str(self)`
being `__repr__`), `name` (`self._paths[0].name`). Clauses:
1. repr: formatting raising `e` gives `e`, `RuntimeError('generator raised StopIteration')` for
   a `StopIteration`; formatting giving `ss`: `MultiplexedPath('s1', 's2', ...)` exactly;
   (`List.mapM`: one `format` per path, in order);
2. read_bytes/read_text/open: the repr's exception propagates, else `FileNotFoundError(repr +
   ' is not a file')` (one argument);
3. name: the first path's `.name` (outcome as is); no path: `IndexError`. -/
def MplexRules : Prop :=
  ∀ (d : D S O) (paths : List (V O)) (s : S),
  (∀ s1 e, paths.mapM d.fmt s = (s1, .error e) →
    mplexRepr d paths s = (s1, .error (if e.isA "StopIteration" then
      mkE "RuntimeError" "generator raised StopIteration" else e))) ∧
  (∀ s1 ss, paths.mapM d.fmt s = (s1, .ok ss) →
    mplexRepr d paths s = (s1, .ok (u "MultiplexedPath(" ++
      joinSep (u ", ") (ss.map (fun t => u "'" ++ t ++ u "'")) ++ u ")"))) ∧
  (∀ s1 e, mplexRepr d paths s = (s1, .error e) → mplexNotFile d paths s = (s1, .error e)) ∧
  (∀ s1 r, mplexRepr d paths s = (s1, .ok r) →
    mplexNotFile d paths s = (s1, .error (mkEA "FileNotFoundError" [.str (r ++ u " is not a file")]))) ∧
  (∀ p ps, mplexName d (p :: ps) s = d.getattr p "name" s) ∧
  mplexName d [] s = (s, .error (mkE "IndexError" "list index out of range"))

theorem mplexRules_proven : MplexRules (S := S) (O := O) := by
  intro d paths s
  refine ⟨fun s1 e h => ?_, fun s1 ss h => ?_, fun s1 e h => ?_,
    fun s1 r h => ?_, fun p ps => rfl, rfl⟩
  · by_cases hA : e.isA "StopIteration" = true <;> simp [mplexRepr, genGuard, catchC, h, hA]
  · simp [mplexRepr, genGuard, catchC, h]
  · simp [mplexNotFile, h]
  · simp [mplexNotFile, h]

/-- The zip candidates of `NamespaceReader._resolve_zip_path` on the docstring's examples
(`readers.py:147-149`): `/foo/baz.zip/inner_dir` is tried at its last separator first, giving
`zipfile.Path('/foo/baz.zip', 'inner_dir/')`; `foo\baz.zip\inner_dir\sub` at its last
separator gives `('foo\baz.zip\inner_dir', 'sub/')`, and at the separator after `baz.zip`
`('foo\baz.zip', 'inner_dir/sub/')` (backslashes in the inner part become `/`). -/
def ZipCandExamples : Prop :=
  (sepSpans (u "/foo/baz.zip/inner_dir")).reverse = [12, 4, 0] ∧
  zipCand (u "/foo/baz.zip/inner_dir") 12 = (u "/foo/baz.zip", u "inner_dir/") ∧
  zipCand (u "/foo/baz.zip/inner_dir") 0 = ([], u "foo/baz.zip/inner_dir/") ∧
  (sepSpans (u "foo\\baz.zip\\inner_dir\\sub")).reverse = [21, 11, 3] ∧
  zipCand (u "foo\\baz.zip\\inner_dir\\sub") 21 = (u "foo\\baz.zip\\inner_dir", u "sub/") ∧
  zipCand (u "foo\\baz.zip\\inner_dir\\sub") 11 = (u "foo\\baz.zip", u "inner_dir/sub/") ∧
  zipCand (u "a/") 1 = (u "a", [])

theorem zipCandExamples_proven : ZipCandExamples := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- `NamespaceReader._resolve(path_str)` with `_candidate_paths` and `_resolve_zip_path`
(`readers.py:142-173`), `path_str` a `str`. Steps: `pathlib.Path(path_str)` (in the generator
`_candidate_paths`: raising propagates, `StopIteration` becomes `RuntimeError`), its
`is_dir()` and truth (in the generator `dirs`, the same); true: that path, nothing else made;
false: the separators found and, from the last, `zipfile.Path(root, inner)` inside
`suppress(FileNotFoundError, IsADirectoryError, NotADirectoryError, PermissionError)`: a
suppressed error goes on to the next separator, another propagates; a candidate whose `is_dir()`
is true is the result, false goes on; no separator left: `None`. Clauses: the first candidate's
four outcomes, then the loop's: end, suppressed, propagated, a directory, not a directory. -/
def NsResolveRules : Prop :=
  ∀ (d : D S O) (X : Ext S O) (p : UStr) (s : S),
  (∀ s1 e, X.pathOf (.str p) s = (s1, .error e) → nsResolve d X p s =
    (s1, .error (if e.isA "StopIteration" then mkE "RuntimeError" "generator raised StopIteration" else e))) ∧
  (∀ s1 c s2 e, X.pathOf (.str p) s = (s1, .ok c) → candIsDir d c s1 = (s2, .error e) →
    nsResolve d X p s = (s2, .error e)) ∧
  (∀ s1 c s2, X.pathOf (.str p) s = (s1, .ok c) → candIsDir d c s1 = (s2, .ok true) →
    nsResolve d X p s = (s2, .ok c)) ∧
  (∀ s1 c s2, X.pathOf (.str p) s = (s1, .ok c) → candIsDir d c s1 = (s2, .ok false) →
    nsResolve d X p s = nsZipLoop d X p (sepSpans p).reverse s2) ∧
  (∀ c s1 e, callm d c "is_dir" [] [] s = (s1, .error e) → candIsDir d c s =
    (s1, .error (if e.isA "StopIteration" then mkE "RuntimeError" "generator raised StopIteration" else e))) ∧
  (∀ c s1 r, callm d c "is_dir" [] [] s = (s1, .ok r) → candIsDir d c s =
    (match d.truth r s1 with
     | (s2, .ok b) => (s2, .ok b)
     | (s2, .error e) => (s2, .error (if e.isA "StopIteration" then
        mkE "RuntimeError" "generator raised StopIteration" else e)))) ∧
  nsZipLoop d X p [] s = (s, .ok .none) ∧
  (∀ i rest s1 e, X.zipPath (.str (zipCand p i).1) (.str (zipCand p i).2) s = (s1, .error e) →
    nsSuppressed.any e.isA = true → nsZipLoop d X p (i :: rest) s = nsZipLoop d X p rest s1) ∧
  (∀ i rest s1 e, X.zipPath (.str (zipCand p i).1) (.str (zipCand p i).2) s = (s1, .error e) →
    nsSuppressed.any e.isA = false → e.isA "BaseExceptionGroup" = false →
    nsZipLoop d X p (i :: rest) s = (s1, .error (if e.isA "StopIteration" then
      mkE "RuntimeError" "generator raised StopIteration" else e))) ∧
  (∀ i rest s1 e, X.zipPath (.str (zipCand p i).1) (.str (zipCand p i).2) s = (s1, .error e) →
    nsSuppressed.any e.isA = false → e.isA "BaseExceptionGroup" = true →
    (∀ s2 e', d.split e nsSuppressed s1 = (s2, .error e') → nsZipLoop d X p (i :: rest) s =
      (s2, .error (if e'.isA "StopIteration" then
        mkE "RuntimeError" "generator raised StopIteration" else e'))) ∧
    (∀ s2, d.split e nsSuppressed s1 = (s2, .ok none) →
      nsZipLoop d X p (i :: rest) s = nsZipLoop d X p rest s2) ∧
    (∀ s2 r, d.split e nsSuppressed s1 = (s2, .ok (some r)) → nsZipLoop d X p (i :: rest) s =
      (s2, .error (if r.isA "StopIteration" then
        mkE "RuntimeError" "generator raised StopIteration" else r)))) ∧
  (∀ i rest s1 c s2, X.zipPath (.str (zipCand p i).1) (.str (zipCand p i).2) s = (s1, .ok c) →
    candIsDir d c s1 = (s2, .ok true) → nsZipLoop d X p (i :: rest) s = (s2, .ok c)) ∧
  (∀ i rest s1 c s2, X.zipPath (.str (zipCand p i).1) (.str (zipCand p i).2) s = (s1, .ok c) →
    candIsDir d c s1 = (s2, .ok false) → nsZipLoop d X p (i :: rest) s = nsZipLoop d X p rest s2) ∧
  (∀ i rest s1 c s2 e, X.zipPath (.str (zipCand p i).1) (.str (zipCand p i).2) s = (s1, .ok c) →
    candIsDir d c s1 = (s2, .error e) → nsZipLoop d X p (i :: rest) s = (s2, .error e))

theorem nsResolveRules_proven : NsResolveRules (S := S) (O := O) := by
  intro d X p s
  refine ⟨fun s1 e h => ?_, fun s1 c s2 e h h2 => ?_, fun s1 c s2 h h2 => ?_,
    fun s1 c s2 h h2 => ?_, fun c s1 e h => ?_, fun c s1 r h => ?_, ?_,
    fun i rest s1 e h hs => ?_, fun i rest s1 e h hs hg => ?_,
    fun i rest s1 e h hs hg => ⟨fun s2 e' h2 => ?_, fun s2 h2 => ?_, fun s2 r h2 => ?_⟩,
    fun i rest s1 c s2 h h2 => ?_,
    fun i rest s1 c s2 h h2 => ?_, fun i rest s1 c s2 e h h2 => ?_⟩
  · by_cases hA : e.isA "StopIteration" = true <;> simp [nsResolve, genGuard, catchC, h, hA]
  · simp [nsResolve, genGuard, catchC, h, h2]
  · simp [nsResolve, genGuard, catchC, h, h2]
  · simp [nsResolve, genGuard, catchC, h, h2]
  · by_cases hA : e.isA "StopIteration" = true <;> simp [candIsDir, genGuard, catchC, h, hA]
  · rcases ht : d.truth r s1 with ⟨s2, _ | b⟩
    · simp [candIsDir, genGuard, catchC, h, ht]; split <;> simp_all
    · simp [candIsDir, genGuard, catchC, h, ht]
  · simp [nsZipLoop]
  · rw [List.any_eq_true] at hs
    simp [nsZipLoop, suppressOpt, suppressExit, genGuard, catchC, h, hs]
  · rw [List.any_eq_false] at hs
    have hn : ¬ ∃ x, x ∈ nsSuppressed ∧ e.isA x = true := fun ⟨x, hx, h'⟩ => hs x hx h'
    by_cases hA : e.isA "StopIteration" = true <;>
      simp [nsZipLoop, suppressOpt, suppressExit, genGuard, catchC, h, hn, hg, hA]
  all_goals try (rw [List.any_eq_false] at hs
                 have hn : ¬ ∃ x, x ∈ nsSuppressed ∧ e.isA x = true := fun ⟨x, hx, h'⟩ => hs x hx h')
  · by_cases hA : e'.isA "StopIteration" = true <;>
      simp [nsZipLoop, suppressOpt, suppressExit, genGuard, catchC, h, hn, hg, h2, hA]
  · simp [nsZipLoop, suppressOpt, suppressExit, genGuard, catchC, h, hn, hg, h2]
  · by_cases hA : r.isA "StopIteration" = true <;>
      simp [nsZipLoop, suppressOpt, suppressExit, genGuard, catchC, h, hn, hg, h2, hA]
  · simp [nsZipLoop, suppressOpt, genGuard, catchC, h, h2]
  · simp [nsZipLoop, suppressOpt, genGuard, catchC, h, h2]
  · simp [nsZipLoop, suppressOpt, genGuard, catchC, h, h2]

/-- `_ensure_traversable(path)`, `readers.py:187-202`. Branches: `isinstance(path, str)`: an
exact `str` or a `str`-subclass instance is true at once; otherwise `path.__class__` is read (an
`AttributeError` means false, any other exception propagates) and it is true when that is a
`str` subclass other than `type(path)`; false: `path` returned unchanged; true:
`warnings.warn("String arguments are deprecated. Pass a Traversable instead.",
DeprecationWarning, stacklevel=3)` (its exception propagating, `pathlib.Path` not called) and
then `pathlib.Path(path)`'s outcome. Clauses as listed. -/
def EnsureRules : Prop :=
  ∀ (d : D S O) (X : Ext S O) (s : S),
  (∀ t s1 e, X.warn "DeprecationWarning" ensureMsg 3 s = (s1, .error e) →
    ensureTraversable d X (.str t) s = (s1, .error e)) ∧
  (∀ t s1, X.warn "DeprecationWarning" ensureMsg 3 s = (s1, .ok ()) →
    ensureTraversable d X (.str t) s = X.pathOf (.str t) s1) ∧
  (∀ (o : O) s1, X.isStr o = true → X.warn "DeprecationWarning" ensureMsg 3 s = (s1, .ok ()) →
    ensureTraversable d X (.obj o) s = X.pathOf (.obj o) s1) ∧
  (∀ (o : O) s1 e, X.isStr o = false → d.getattr (.obj o) "__class__" s = (s1, .error e) →
    e.isA "AttributeError" = true → ensureTraversable d X (.obj o) s = (s1, .ok (.obj o))) ∧
  (∀ (o : O) s1 e, X.isStr o = false → d.getattr (.obj o) "__class__" s = (s1, .error e) →
    e.isA "AttributeError" = false → ensureTraversable d X (.obj o) s = (s1, .error e)) ∧
  (∀ (o : O) s1 c, X.isStr o = false → d.getattr (.obj o) "__class__" s = (s1, .ok c) →
    X.clsSubStr (.obj o) c = false → ensureTraversable d X (.obj o) s = (s1, .ok (.obj o))) ∧
  (∀ (o : O) s1 c s2, X.isStr o = false → d.getattr (.obj o) "__class__" s = (s1, .ok c) →
    X.clsSubStr (.obj o) c = true → X.warn "DeprecationWarning" ensureMsg 3 s1 = (s2, .ok ()) →
    ensureTraversable d X (.obj o) s = X.pathOf (.obj o) s2) ∧
  ensureMsg = "String arguments are deprecated. Pass a Traversable instead."

theorem ensureRules_proven : EnsureRules (S := S) (O := O) := by
  intro d X s
  refine ⟨fun t s1 e h => ?_, fun t s1 h => ?_, fun o s1 hs h => ?_, fun o s1 e hs h ha => ?_,
    fun o s1 e hs h ha => ?_, fun o s1 c hs h hc => ?_, fun o s1 c s2 hs h hc h2 => ?_, rfl⟩
  · simp [ensureTraversable, isStrInst, h]
  · simp [ensureTraversable, isStrInst, h]
  · simp [ensureTraversable, isStrInst, hs, h]
  · simp [ensureTraversable, isStrInst, catchC, hs, h, ha]
  · simp [ensureTraversable, isStrInst, catchC, hs, h, ha]
  · simp [ensureTraversable, isStrInst, catchC, hs, h, hc]
  · simp [ensureTraversable, isStrInst, catchC, hs, h, hc, h2]

/-- `simple.py`: `SimpleReader.name` (`:45-47`, `self.package.split('.')[-1]`: the read, the
call with exactly `'.'`, the subscript with `-1`, each may raise); `ResourceContainer.iterdir`
(`:64-67`: `self.reader.resources` read and `iter()`ed, then `self.reader.children()` called and
`iter()`ed, all at once, each may raise; the chain of the two); `list()` of that chain (the
resources first: the first name's `ResourceHandle(self, name)` is refused by the abstract-class
check, `TypeError`; when that iterator ends, the children: the first `ResourceContainer(child)`
likewise; an iterator's exception propagates; so the list is `[]` or an exception);
`TraversableReader.files()` (`:105-106`, `ResourceContainer(self)`: always that `TypeError`, with
the exact messages pinned); `ResourceHandle.open`
(`:88-92`: `self.parent.reader` read, `open_binary(self.name)` called (each may raise); `'b' in
mode`: the stream itself, else `TextIOWrapper(stream, *args, **kwargs)`; for a mode that is not an
exact `str`, `in` runs its `__contains__` (may raise)). Clauses as listed. -/
def SimpleRules : Prop :=
  ∀ (d : D S O) (X : Ext S O) (s : S),
  (∀ self s1 e, d.getattr self "package" s = (s1, .error e) → simpleName d X self s = (s1, .error e)) ∧
  (∀ self s1 p s2 e, d.getattr self "package" s = (s1, .ok p) →
    callm d p "split" [.str (u ".")] [] s1 = (s2, .error e) → simpleName d X self s = (s2, .error e)) ∧
  (∀ self s1 p s2 ps, d.getattr self "package" s = (s1, .ok p) →
    callm d p "split" [.str (u ".")] [] s1 = (s2, .ok ps) →
    simpleName d X self s = X.getitem ps (.int (-1)) s2) ∧
  (∀ self r s1 e, d.getattr r "resources" s = (s1, .error e) → rcIterdir d self r s = (s1, .error e)) ∧
  (∀ self r s1 rs s2 e, d.getattr r "resources" s = (s1, .ok rs) → d.iter rs s1 = (s2, .error e) →
    rcIterdir d self r s = (s2, .error e)) ∧
  (∀ self r s1 rs s2 it s3 e, d.getattr r "resources" s = (s1, .ok rs) → d.iter rs s1 = (s2, .ok it) →
    callm d r "children" [] [] s2 = (s3, .error e) → rcIterdir d self r s = (s3, .error e)) ∧
  (∀ self r s1 rs s2 it s3 ch s4 e, d.getattr r "resources" s = (s1, .ok rs) →
    d.iter rs s1 = (s2, .ok it) → callm d r "children" [] [] s2 = (s3, .ok ch) →
    d.iter ch s3 = (s4, .error e) → rcIterdir d self r s = (s4, .error e)) ∧
  (∀ self r s1 rs s2 it s3 ch s4 it2, d.getattr r "resources" s = (s1, .ok rs) →
    d.iter rs s1 = (s2, .ok it) → callm d r "children" [] [] s2 = (s3, .ok ch) →
    d.iter ch s3 = (s4, .ok it2) → rcIterdir d self r s = (s4, .ok (.rcChain self it it2))) ∧
  (∀ it it2,
    (∀ s1 e, d.next it s = (s1, .error e) → rcDrain d it it2 s = (s1, .error e)) ∧
    (∀ s1, d.next it s = (s1, .ok none) → rcDrain d it it2 s = rcDrainDirs d it2 s1) ∧
    (∀ s1 nm, d.next it s = (s1, .ok (some nm)) → rcDrain d it it2 s = (s1, .error rhAbstractE))) ∧
  (∀ it2,
    (∀ s1 e, d.next it2 s = (s1, .error e) → rcDrainDirs d it2 s = (s1, .error e)) ∧
    (∀ s1, d.next it2 s = (s1, .ok none) → rcDrainDirs d it2 s = (s1, .ok [])) ∧
    (∀ s1 c, d.next it2 s = (s1, .ok (some c)) → rcDrainDirs d it2 s = (s1, .error rcAbstractE))) ∧
  travReaderFiles s = (s, .error (rcAbstractE (O := O))) ∧
  rcAbstractE (O := O) = mkE "TypeError"
    "Can't instantiate abstract class ResourceContainer without an implementation for abstract method 'name'" ∧
  rhAbstractE (O := O) = mkE "TypeError"
    "Can't instantiate abstract class ResourceHandle without an implementation for abstract methods 'iterdir', 'name'" ∧
  (∀ self mode args kw s1 e, d.getattr self "parent" s = (s1, .error e) →
    rhOpen d X self mode args kw s = (s1, .error e)) ∧
  (∀ self mode args kw s1 p s2 e, d.getattr self "parent" s = (s1, .ok p) →
    d.getattr p "reader" s1 = (s2, .error e) → rhOpen d X self mode args kw s = (s2, .error e)) ∧
  (∀ self mode args kw s1 p s2 r s3 e, d.getattr self "parent" s = (s1, .ok p) →
    d.getattr p "reader" s1 = (s2, .ok r) → d.getattr r "open_binary" s2 = (s3, .error e) →
    rhOpen d X self mode args kw s = (s3, .error e)) ∧
  (∀ self mode args kw s1 p s2 r s3 f s4 e, d.getattr self "parent" s = (s1, .ok p) →
    d.getattr p "reader" s1 = (s2, .ok r) → d.getattr r "open_binary" s2 = (s3, .ok f) →
    d.getattr self "name" s3 = (s4, .error e) → rhOpen d X self mode args kw s = (s4, .error e)) ∧
  (∀ self mode args kw s1 p s2 r s3 f s4 nm s5 e, d.getattr self "parent" s = (s1, .ok p) →
    d.getattr p "reader" s1 = (s2, .ok r) → d.getattr r "open_binary" s2 = (s3, .ok f) →
    d.getattr self "name" s3 = (s4, .ok nm) → d.call f [nm] [] s4 = (s5, .error e) →
    rhOpen d X self mode args kw s = (s5, .error e)) ∧
  (∀ self m args kw s1 p s2 r s3 f s4 nm s5 st, d.getattr self "parent" s = (s1, .ok p) →
    d.getattr p "reader" s1 = (s2, .ok r) → d.getattr r "open_binary" s2 = (s3, .ok f) →
    d.getattr self "name" s3 = (s4, .ok nm) → d.call f [nm] [] s4 = (s5, .ok st) →
    rhOpen d X self (.str m) args kw s =
      if m.contains 98 then (s5, .ok st) else X.textIO st args kw s5) ∧
  (∀ self (o : O) args kw s1 p s2 r s3 f s4 nm s5 st, d.getattr self "parent" s = (s1, .ok p) →
    d.getattr p "reader" s1 = (s2, .ok r) → d.getattr r "open_binary" s2 = (s3, .ok f) →
    d.getattr self "name" s3 = (s4, .ok nm) → d.call f [nm] [] s4 = (s5, .ok st) →
    rhOpen d X self (.obj o) args kw s = (match X.contains (.str (u "b")) (.obj o) s5 with
      | (s6, .error e) => (s6, .error e)
      | (s6, .ok true) => (s6, .ok st)
      | (s6, .ok false) => X.textIO st args kw s6))

theorem simpleRules_proven : SimpleRules (S := S) (O := O) := by
  intro d X s
  refine ⟨fun self s1 e h => ?_, fun self s1 p s2 e h h2 => ?_, fun self s1 p s2 ps h h2 => ?_,
    fun self r s1 e h => ?_, fun self r s1 rs s2 e h h2 => ?_, fun self r s1 rs s2 it s3 e h h2 h3 => ?_,
    fun self r s1 rs s2 it s3 ch s4 e h h2 h3 h4 => ?_,
    fun self r s1 rs s2 it s3 ch s4 it2 h h2 h3 h4 => ?_,
    fun it it2 => ⟨fun s1 e h => ?_, fun s1 h => ?_, fun s1 nm h => ?_⟩,
    fun it2 => ⟨fun s1 e h => ?_, fun s1 h => ?_, fun s1 c h => ?_⟩, rfl, rfl, rfl,
    fun _ _ _ _ _ _ h => ?_, fun _ _ _ _ _ _ _ _ h h2 => ?_,
    fun _ _ _ _ _ _ _ _ _ _ h h2 h3 => ?_,
    fun _ _ _ _ _ _ _ _ _ _ _ _ h h2 h3 h4 => ?_,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h2 h3 h4 h5 => ?_,
    fun _ m _ _ _ _ _ _ _ _ _ _ _ _ h h2 h3 h4 h5 => ?_,
    fun _ o _ _ _ _ _ _ _ _ _ _ s5 _ h h2 h3 h4 h5 => ?_⟩
  · simp [simpleName, h]
  · simp [simpleName, h, h2]
  · simp [simpleName, h, h2]
  · simp [rcIterdir, h]
  · simp [rcIterdir, h, h2]
  · simp [rcIterdir, h, h2, h3]
  · simp [rcIterdir, h, h2, h3, h4]
  · simp [rcIterdir, h, h2, h3, h4]
  · simp [rcDrain, h]
  · simp [rcDrain, h]
  · simp [rcDrain, h]
  · simp [rcDrainDirs, h]
  · simp [rcDrainDirs, h]
  · simp [rcDrainDirs, h]
  · simp [rhOpen, h]
  · simp [rhOpen, h, h2]
  · simp [rhOpen, h, h2, h3]
  · simp [rhOpen, h, h2, h3, h4]
  · simp [rhOpen, h, h2, h3, h4, h5]
  · by_cases hb : 98 ∈ m <;> simp [rhOpen, h, h2, h3, h4, h5, hb]
  · rcases hc : X.contains (.str (u "b")) (.obj o) s5 with ⟨s7, _ | _ | _⟩ <;>
      simp [rhOpen, h, h2, h3, h4, h5, hc]

end PyLean.ImportSys.Rsrc

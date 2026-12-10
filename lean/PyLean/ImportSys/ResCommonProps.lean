import PyLean.ImportSys.Resources

/-!
Properties of `Lib/importlib/resources/_common.py` (`get_resource_reader`, `resolve` and its two
registrations, `_infer_caller`, `_assert_spec`, `from_package`, `files`) and
`Lib/importlib/resources/_functional.py`, CPython 3.15.2, for every dispatcher `d` and every
external `X`. Each docstring lists the branches, `try`s and raises of the body and the clause
that fixes each.
-/

namespace PyLean.ImportSys.Rsrc

open PyLean.ImportSys.CachePath

variable {S O : Type}

/-- `get_resource_reader(package)`, `_common.py:25-38`. Steps: `package.__spec__`,
`spec.loader` (each may raise), `getattr(loader, 'get_resource_reader', None)` (an
`AttributeError` gives `None`, other exceptions propagate), `if reader is None: return None`,
then `spec.name` (may raise) and `reader(name)`. Clauses: 1-2. the two reads raising propagate;
3. the lookup raising: `None` for an `AttributeError` (no `name` read), else propagates;
4. the lookup giving `None` itself: `None`, nothing more read; 5. any other value: `spec.name`
raising propagates; 6. otherwise the call `reader(spec.name)` with its outcome. -/
def GetResourceReaderRules : Prop :=
  ∀ (d : D S O) (package : V O) (s : S),
  (∀ s1 e, d.getattr package "__spec__" s = (s1, .error e) →
    getResourceReader d package s = (s1, .error e)) ∧
  (∀ s1 sp s2 e, d.getattr package "__spec__" s = (s1, .ok sp) →
    d.getattr sp "loader" s1 = (s2, .error e) → getResourceReader d package s = (s2, .error e)) ∧
  (∀ s1 sp s2 l s3 e, d.getattr package "__spec__" s = (s1, .ok sp) →
    d.getattr sp "loader" s1 = (s2, .ok l) → d.getattr l "get_resource_reader" s2 = (s3, .error e) →
    getResourceReader d package s = (s3, if e.isA "AttributeError" then .ok .none else .error e)) ∧
  (∀ s1 sp s2 l s3, d.getattr package "__spec__" s = (s1, .ok sp) →
    d.getattr sp "loader" s1 = (s2, .ok l) → d.getattr l "get_resource_reader" s2 = (s3, .ok .none) →
    getResourceReader d package s = (s3, .ok .none)) ∧
  (∀ s1 sp s2 l s3 r s4 e, d.getattr package "__spec__" s = (s1, .ok sp) →
    d.getattr sp "loader" s1 = (s2, .ok l) → d.getattr l "get_resource_reader" s2 = (s3, .ok r) →
    r ≠ .none → d.getattr sp "name" s3 = (s4, .error e) →
    getResourceReader d package s = (s4, .error e)) ∧
  (∀ s1 sp s2 l s3 r s4 n, d.getattr package "__spec__" s = (s1, .ok sp) →
    d.getattr sp "loader" s1 = (s2, .ok l) → d.getattr l "get_resource_reader" s2 = (s3, .ok r) →
    r ≠ .none → d.getattr sp "name" s3 = (s4, .ok n) →
    getResourceReader d package s = d.call r [n] [] s4)

theorem getResourceReaderRules_proven : GetResourceReaderRules (S := S) (O := O) := by
  intro d package s
  refine ⟨fun s1 e h => ?_, fun s1 sp s2 e h h2 => ?_, fun s1 sp s2 l s3 e h h2 h3 => ?_,
    fun s1 sp s2 l s3 h h2 h3 => ?_, fun s1 sp s2 l s3 r s4 e h h2 h3 hr h4 => ?_,
    fun s1 sp s2 l s3 r s4 n h h2 h3 hr h4 => ?_⟩
  · simp [getResourceReader, h]
  · simp [getResourceReader, h, h2]
  · by_cases hA : e.isA "AttributeError" = true <;>
      simp [getResourceReader, getattrDflt, catchC, h, h2, h3, hA]
  · simp [getResourceReader, getattrDflt, catchC, h, h2, h3]
  · cases r <;> simp_all [getResourceReader, getattrDflt, catchC]
  · cases r <;> simp_all [getResourceReader, getattrDflt, catchC]

/-- `_assert_spec(package)` (`_common.py:74-84`) and `from_package(package)` (`:87-98`).
`_assert_spec`: `package.__spec__` (may raise); `is None`: `package.__name__` (may raise),
`format()` of it in the f-string (may raise), then `TypeError`; otherwise nothing. `from_package`:
`_assert_spec`, `wrap_spec(package)` (reads `__spec__` again), `spec.loader`, the method
`get_resource_reader` looked up, `spec.name` read, the call, then `reader.files()`; every step
may raise and its exception propagates. Clauses:
1. `__spec__` raising propagates; 2. a spec other than `None`: nothing else, the state the read
left; 3. `None`: the `__name__` read and its format raising propagate; giving `m`,
`TypeError("Cannot access resources for '" + m + "' as it does not appear to correspond to an
importable module (its __spec__ is None).")`;
4. from_package: `_assert_spec` raising propagates with nothing else run;
5-9. after it, each later step raising propagates, in the order `wrap_spec`, `loader`,
`get_resource_reader` lookup, `name`, the call;
10. all succeed: `reader.files()` with its outcome (`files` looked up on the reader the call
returned, called with no argument). -/
def FromPackageRules : Prop :=
  ∀ (d : D S O) (package : V O) (s : S),
  (∀ s1 e, d.getattr package "__spec__" s = (s1, .error e) → assertSpec d package s = (s1, .error e)) ∧
  (∀ s1 sp, d.getattr package "__spec__" s = (s1, .ok sp) → sp ≠ .none →
    assertSpec d package s = (s1, .ok ())) ∧
  (∀ s1 s2 e, d.getattr package "__spec__" s = (s1, .ok .none) →
    d.getattr package "__name__" s1 = (s2, .error e) → assertSpec d package s = (s2, .error e)) ∧
  (∀ s1 s2 n s3 e, d.getattr package "__spec__" s = (s1, .ok .none) →
    d.getattr package "__name__" s1 = (s2, .ok n) → d.fmt n s2 = (s3, .error e) →
    assertSpec d package s = (s3, .error e)) ∧
  (∀ s1 s2 n s3 m, d.getattr package "__spec__" s = (s1, .ok .none) →
    d.getattr package "__name__" s1 = (s2, .ok n) → d.fmt n s2 = (s3, .ok m) →
    assertSpec d package s = (s3, .error (mkEA "TypeError" [.str (assertSpecMsg m)]))) ∧
  (∀ s1 e, assertSpec d package s = (s1, .error e) → fromPackage d package s = (s1, .error e)) ∧
  (∀ s1 s2 e, assertSpec d package s = (s1, .ok ()) → wrapSpec d package s1 = (s2, .error e) →
    fromPackage d package s = (s2, .error e)) ∧
  (∀ s1 s2 sp s3 e, assertSpec d package s = (s1, .ok ()) → wrapSpec d package s1 = (s2, .ok sp) →
    d.getattr sp "loader" s2 = (s3, .error e) → fromPackage d package s = (s3, .error e)) ∧
  (∀ s1 s2 sp s3 l s4 e, assertSpec d package s = (s1, .ok ()) →
    wrapSpec d package s1 = (s2, .ok sp) → d.getattr sp "loader" s2 = (s3, .ok l) →
    d.getattr l "get_resource_reader" s3 = (s4, .error e) → fromPackage d package s = (s4, .error e)) ∧
  (∀ s1 s2 sp s3 l s4 f s5 e, assertSpec d package s = (s1, .ok ()) →
    wrapSpec d package s1 = (s2, .ok sp) → d.getattr sp "loader" s2 = (s3, .ok l) →
    d.getattr l "get_resource_reader" s3 = (s4, .ok f) → d.getattr sp "name" s4 = (s5, .error e) →
    fromPackage d package s = (s5, .error e)) ∧
  (∀ s1 s2 sp s3 l s4 f s5 n s6 e, assertSpec d package s = (s1, .ok ()) →
    wrapSpec d package s1 = (s2, .ok sp) → d.getattr sp "loader" s2 = (s3, .ok l) →
    d.getattr l "get_resource_reader" s3 = (s4, .ok f) → d.getattr sp "name" s4 = (s5, .ok n) →
    d.call f [n] [] s5 = (s6, .error e) → fromPackage d package s = (s6, .error e)) ∧
  (∀ s1 s2 sp s3 l s4 f s5 n s6 r, assertSpec d package s = (s1, .ok ()) →
    wrapSpec d package s1 = (s2, .ok sp) → d.getattr sp "loader" s2 = (s3, .ok l) →
    d.getattr l "get_resource_reader" s3 = (s4, .ok f) → d.getattr sp "name" s4 = (s5, .ok n) →
    d.call f [n] [] s5 = (s6, .ok r) → fromPackage d package s = callm d r "files" [] [] s6)

theorem fromPackageRules_proven : FromPackageRules (S := S) (O := O) := by
  intro d package s
  refine ⟨fun s1 e h => ?_, fun s1 sp h hn => ?_, fun s1 s2 e h h2 => ?_,
    fun s1 s2 n s3 e h h2 h3 => ?_, fun s1 s2 n s3 m h h2 h3 => ?_, fun s1 e h => ?_,
    fun s1 s2 e h h2 => ?_, fun s1 s2 sp s3 e h h2 h3 => ?_,
    fun s1 s2 sp s3 l s4 e h h2 h3 h4 => ?_, fun s1 s2 sp s3 l s4 f s5 e h h2 h3 h4 h5 => ?_,
    fun s1 s2 sp s3 l s4 f s5 n s6 e h h2 h3 h4 h5 h6 => ?_,
    fun s1 s2 sp s3 l s4 f s5 n s6 r h h2 h3 h4 h5 h6 => ?_⟩
  · simp [assertSpec, h]
  · cases sp <;> simp_all [assertSpec]
  · simp [assertSpec, h, h2]
  · simp [assertSpec, h, h2, h3]
  · simp [assertSpec, h, h2, h3]
  · simp [fromPackage, h]
  · simp [fromPackage, h, h2]
  · simp [fromPackage, h, h2, h3]
  · simp [fromPackage, h, h2, h3, h4]
  · simp [fromPackage, h, h2, h3, h4, h5]
  · simp [fromPackage, h, h2, h3, h4, h5, h6]
  · simp [fromPackage, h, h2, h3, h4, h5, h6]

/-- `_infer_caller()`, `_common.py:56-71`, and `resolve` with its registrations (`:41-53`) and
`files` (`:18-22`). `_infer_caller`: `inspect.stack()` (may raise), then the first entry `fi`
with `not (fi.filename == stack[0].filename)` and then `not (fi.function == 'wrapper')`
(`filterfalse` twice, lazily: `is_wrapper` runs only on entries `is_this_file` lets through; each
`==` and truth test may raise), `.frame` of it; no such entry: `StopIteration`. `resolve(cand)`:
`singledispatch`'s wrapper reads `cand.__class__` (may raise) and dispatches on it over the
registry `object` → default, `str` → `importlib.import_module(cand)`, `NoneType` →
`resolve(_infer_caller().f_globals['__name__'])` (`dispatch` may raise); the default returns
`cand` unchanged. Clauses:
1. the stack raising propagates; an empty stack is `StopIteration`;
2. walking the entries: the filename test raising propagates; equal: skipped (`is_wrapper` not
   run); else the function test raising propagates; equal to `'wrapper'`: skipped; else its
   frame; the end of the list is `StopIteration`;
3. dispatch: the `__class__` read raising propagates (nothing dispatched); `dispatch` over exactly
   that registry raising propagates; the default gives `cand` in that state, `str` gives
   `import_module(cand)`, `NoneType` the caller's frame;
4. `NoneType`: `_infer_caller` raising propagates, `f_globals` raising propagates, the item lookup
   raising propagates; otherwise `resolve` of the name found;
5. `files(anchor)`: `resolve` raising propagates; otherwise `from_package` of its result. -/
def ResolveRules : Prop :=
  ∀ (d : D S O) (X : Ext S O) (s : S),
  (∀ s1 e, X.stack s = (s1, .error e) → inferCaller d X s = (s1, .error e)) ∧
  (∀ s1, X.stack s = (s1, .ok []) → inferCaller d X s = (s1, .error (mkE0 "StopIteration"))) ∧
  (∀ s1 fn0 fu0 fr0 rest, X.stack s = (s1, .ok ((fn0, fu0, fr0) :: rest)) →
    inferCaller d X s = inferCallerFrom d fn0 ((fn0, fu0, fr0) :: rest) s1) ∧
  (∀ first, inferCallerFrom d first [] s = (s, .error (mkE0 "StopIteration"))) ∧
  (∀ first fn fu fr rest,
    (∀ s1 e, eqTest d fn first s = (s1, .error e) →
      inferCallerFrom d first ((fn, fu, fr) :: rest) s = (s1, .error e)) ∧
    (∀ s1, eqTest d fn first s = (s1, .ok true) →
      inferCallerFrom d first ((fn, fu, fr) :: rest) s = inferCallerFrom d first rest s1) ∧
    (∀ s1 s2 e, eqTest d fn first s = (s1, .ok false) →
      eqTest d fu (.str (u "wrapper")) s1 = (s2, .error e) →
      inferCallerFrom d first ((fn, fu, fr) :: rest) s = (s2, .error e)) ∧
    (∀ s1 s2, eqTest d fn first s = (s1, .ok false) →
      eqTest d fu (.str (u "wrapper")) s1 = (s2, .ok true) →
      inferCallerFrom d first ((fn, fu, fr) :: rest) s = inferCallerFrom d first rest s2) ∧
    (∀ s1 s2, eqTest d fn first s = (s1, .ok false) →
      eqTest d fu (.str (u "wrapper")) s1 = (s2, .ok false) →
      inferCallerFrom d first ((fn, fu, fr) :: rest) s = (s2, .ok fr))) ∧
  (∀ n cand s1 e, d.getattr cand "__class__" s = (s1, .error e) →
    resolve d X (n + 1) cand s = (s1, .error e)) ∧
  (∀ n cand s1 c s2 e, d.getattr cand "__class__" s = (s1, .ok c) → X.dispatch c resolveRegistry s1 = (s2, .error e) →
    resolve d X (n + 1) cand s = (s2, .error e)) ∧
  (∀ n cand s1 c s2, d.getattr cand "__class__" s = (s1, .ok c) → X.dispatch c resolveRegistry s1 = (s2, .ok .dflt) →
    resolve d X (n + 1) cand s = (s2, .ok cand)) ∧
  (∀ n cand s1 c s2, d.getattr cand "__class__" s = (s1, .ok c) → X.dispatch c resolveRegistry s1 = (s2, .ok .str) →
    resolve d X (n + 1) cand s = X.importModule cand s2) ∧
  (∀ n cand s1 c s2, d.getattr cand "__class__" s = (s1, .ok c) → X.dispatch c resolveRegistry s1 = (s2, .ok .none) →
    (∀ s3 e, inferCaller d X s2 = (s3, .error e) → resolve d X (n + 1) cand s = (s3, .error e)) ∧
    (∀ s3 fr s4 e, inferCaller d X s2 = (s3, .ok fr) → d.getattr fr "f_globals" s3 = (s4, .error e) →
      resolve d X (n + 1) cand s = (s4, .error e)) ∧
    (∀ s3 fr s4 g s5 e, inferCaller d X s2 = (s3, .ok fr) → d.getattr fr "f_globals" s3 = (s4, .ok g) →
      X.getitem g (.str (u "__name__")) s4 = (s5, .error e) →
      resolve d X (n + 1) cand s = (s5, .error e)) ∧
    (∀ s3 fr s4 g s5 nm, inferCaller d X s2 = (s3, .ok fr) → d.getattr fr "f_globals" s3 = (s4, .ok g) →
      X.getitem g (.str (u "__name__")) s4 = (s5, .ok nm) →
      resolve d X (n + 1) cand s = resolve d X n nm s5)) ∧
  (∀ n anchor s1 e, resolve d X n anchor s = (s1, .error e) → files d X n anchor s = (s1, .error e)) ∧
  (∀ n anchor s1 m, resolve d X n anchor s = (s1, .ok m) → files d X n anchor s = fromPackage d m s1)

theorem resolveRules_proven : ResolveRules (S := S) (O := O) := by
  intro d X s
  refine ⟨fun s1 e h => ?_, fun s1 h => ?_, fun s1 fn0 fu0 fr0 rest h => ?_, fun _ => rfl,
    fun first fn fu fr rest => ⟨fun s1 e h => ?_, fun s1 h => ?_, fun s1 s2 e h h2 => ?_,
      fun s1 s2 h h2 => ?_, fun s1 s2 h h2 => ?_⟩,
    fun n cand s1 e h => ?_, fun n cand s1 c s2 e h h2 => ?_, fun n cand s1 c s2 h h2 => ?_,
    fun n cand s1 c s2 h h2 => ?_,
    fun n cand s1 c s2 h h2 => ⟨fun s3 e h3 => ?_, fun s3 fr s4 e h3 h4 => ?_,
      fun s3 fr s4 g s5 e h3 h4 h5 => ?_, fun s3 fr s4 g s5 nm h3 h4 h5 => ?_⟩,
    fun n a s1 e h => ?_, fun n a s1 m h => ?_⟩
  · simp [inferCaller, h]
  · simp [inferCaller, h]
  · simp [inferCaller, h]
  · simp [inferCallerFrom, h]
  · simp [inferCallerFrom, h]
  · simp [inferCallerFrom, h, h2]
  · simp [inferCallerFrom, h, h2]
  · simp [inferCallerFrom, h, h2]
  · simp [resolve, h]
  · simp [resolve, h, h2]
  · simp [resolve, h, h2]
  · simp [resolve, h, h2]
  · simp [resolve, h, h2, h3]
  · simp [resolve, h, h2, h3, h4]
  · simp [resolve, h, h2, h3, h4, h5]
  · simp [resolve, h, h2, h3, h4, h5]
  · simp [files, h]
  · simp [files, h]

/-! ### `_functional.py` -/

/-- `_get_encoding_arg` (`_functional.py:66-78`) and `_get_resource` (`:81-84`).
`_get_encoding_arg`: `encoding is _MISSING` and more than one path name: `TypeError`; missing
otherwise: `'utf-8'`; given: returned as it is (any object, any number of names).
`_get_resource`: `anchor is None`: `TypeError` with nothing called; else `files(anchor)`
(may raise) then `.joinpath(*path_names)` with every name passed. Clauses: one per branch. -/
def GetResourceRules : Prop :=
  ∀ (d : D S O) (X : Ext S O) (fuel : Nat) (s : S),
  (∀ (names : List (V O)), names.length > 1 → getEncodingArg (S := S) names none s =
    (s, .error (mkE "TypeError" "'encoding' argument required with multiple path names"))) ∧
  (∀ (names : List (V O)), names.length ≤ 1 →
    getEncodingArg (S := S) names none s = (s, .ok (.str (u "utf-8")))) ∧
  (∀ (names : List (V O)) e, getEncodingArg (S := S) names (some e) s = (s, .ok e)) ∧
  (∀ names, getResource d X fuel .none names s =
    (s, .error (mkE "TypeError" "anchor must be module or string, got None"))) ∧
  (∀ anchor names s1 e, anchor ≠ .none → files d X fuel anchor s = (s1, .error e) →
    getResource d X fuel anchor names s = (s1, .error e)) ∧
  (∀ anchor names s1 t, anchor ≠ .none → files d X fuel anchor s = (s1, .ok t) →
    getResource d X fuel anchor names s = callm d t "joinpath" names [] s1)

theorem getResourceRules_proven : GetResourceRules (S := S) (O := O) := by
  intro d X fuel s
  refine ⟨fun names h => ?_, fun names h => ?_, fun _ _ => rfl, fun _ => rfl,
    fun a names s1 e ha h => ?_, fun a names s1 t ha h => ?_⟩
  · simp [getEncodingArg, h]
  · simp [getEncodingArg, show ¬ names.length > 1 by omega]
  · cases a <;> simp_all [getResource]
  · cases a <;> simp_all [getResource]

/-- `open_binary`, `open_text`, `read_binary`, `read_text` (`_functional.py:11-32`). Each:
`_get_encoding_arg` first for the text ones (its `TypeError` before the anchor is looked at),
`_get_resource` (may raise), then one method of the resource: `open('rb')`, `open('r',
encoding=encoding, errors=errors)`, `read_bytes()`, `read_text(encoding=encoding,
errors=errors)`, with its outcome. Clauses:
1. text functions: the encoding error is the result, in the unchanged state, whatever the anchor;
2. `_get_resource` raising propagates;
3. otherwise exactly that method call, with those arguments (the encoding `_get_encoding_arg`
   gave, `errors` passed through as given). -/
def OpenReadRules : Prop :=
  ∀ (d : D S O) (X : Ext S O) (fuel : Nat) (anchor : V O) (names : List (V O)) (s : S),
  (∀ enc errors e, getEncodingArg (S := S) names enc s = (s, .error e) →
    openText d X fuel anchor names enc errors s = (s, .error e) ∧
    readText d X fuel anchor names enc errors s = (s, .error e)) ∧
  (∀ s1 e, getResource d X fuel anchor names s = (s1, .error e) →
    openBinary d X fuel anchor names s = (s1, .error e) ∧
    readBinary d X fuel anchor names s = (s1, .error e)) ∧
  (∀ s1 r, getResource d X fuel anchor names s = (s1, .ok r) →
    openBinary d X fuel anchor names s = callm d r "open" [.str (u "rb")] [] s1 ∧
    readBinary d X fuel anchor names s = callm d r "read_bytes" [] [] s1) ∧
  (∀ enc errors ev, getEncodingArg (S := S) names enc s = (s, .ok ev) →
    (∀ s1 e, getResource d X fuel anchor names s = (s1, .error e) →
      openText d X fuel anchor names enc errors s = (s1, .error e) ∧
      readText d X fuel anchor names enc errors s = (s1, .error e)) ∧
    (∀ s1 r, getResource d X fuel anchor names s = (s1, .ok r) →
      openText d X fuel anchor names enc errors s =
        callm d r "open" [.str (u "r")] [("encoding", ev), ("errors", errors)] s1 ∧
      readText d X fuel anchor names enc errors s =
        callm d r "read_text" [] [("encoding", ev), ("errors", errors)] s1))

theorem openReadRules_proven : OpenReadRules (S := S) (O := O) := by
  intro d X fuel anchor names s
  refine ⟨fun enc errors e h => ?_, fun s1 e h => ?_, fun s1 r h => ?_,
    fun enc errors ev h => ⟨fun s1 e h2 => ?_, fun s1 r h2 => ?_⟩⟩
  · simp [openText, readText, h]
  · simp [openBinary, readBinary, h]
  · simp [openBinary, readBinary, h]
  · simp [openText, readText, h, h2]
  · simp [openText, readText, h, h2]

/-- `is_resource(anchor, *path_names)` (`_functional.py:40-48`) and `contents` (`:51-63`).
`is_resource`: `try: return _get_resource(...).is_file() except TraversalError: return False`
(the `try` covers `_get_resource`). `contents`: `warnings.warn(..., DeprecationWarning)` (may
raise under an error filter), then the generator over `_get_resource(...).iterdir()` (its source
evaluated and `iter()`ed at once). Clauses:
1. is_resource: `_get_resource` raising a `TraversalError` (or subclass): `False`; another
   exception propagates; `is_file()` raising likewise; its value is returned as it is (not
   forced to `bool`);
2. contents: the warning, category `DeprecationWarning` with the exact message and the default
   `stacklevel` 1 (no `stacklevel` argument, `_functional.py:57-61`), comes first and
   its exception propagates with nothing else run; then `_get_resource`, `iterdir()` and
   `iter()` raising propagate; otherwise the generator of `.name` over that iterator;
3. the generator: `next` of the iterator (exception propagates, end ends), then `.name` of the
   item (a `StopIteration` from it becomes `RuntimeError('generator raised StopIteration')`). -/
def IsResourceContentsRules : Prop :=
  ∀ (d : D S O) (X : Ext S O) (fuel : Nat) (anchor : V O) (names : List (V O)) (s : S),
  (∀ s1 e, getResource d X fuel anchor names s = (s1, .error e) →
    isResource d X fuel anchor names s =
      (s1, if e.isA "TraversalError" then .ok (.bool false) else .error e)) ∧
  (∀ s1 r s2 e, getResource d X fuel anchor names s = (s1, .ok r) →
    callm d r "is_file" [] [] s1 = (s2, .error e) → isResource d X fuel anchor names s =
      (s2, if e.isA "TraversalError" then .ok (.bool false) else .error e)) ∧
  (∀ s1 r s2 v, getResource d X fuel anchor names s = (s1, .ok r) →
    callm d r "is_file" [] [] s1 = (s2, .ok v) → isResource d X fuel anchor names s = (s2, .ok v)) ∧
  (∀ s1 e, X.warn "DeprecationWarning"
      "importlib.resources.contents is deprecated. Use files(anchor).iterdir() instead." 1 s =
      (s1, .error e) → contents d X fuel anchor names s = (s1, .error e)) ∧
  (∀ s1, X.warn "DeprecationWarning" contentsMsg 1 s = (s1, .ok ()) →
    (∀ s2 e, getResource d X fuel anchor names s1 = (s2, .error e) →
      contents d X fuel anchor names s = (s2, .error e)) ∧
    (∀ s2 r s3 e, getResource d X fuel anchor names s1 = (s2, .ok r) →
      callm d r "iterdir" [] [] s2 = (s3, .error e) → contents d X fuel anchor names s = (s3, .error e)) ∧
    (∀ s2 r s3 c s4 e, getResource d X fuel anchor names s1 = (s2, .ok r) →
      callm d r "iterdir" [] [] s2 = (s3, .ok c) → d.iter c s3 = (s4, .error e) →
      contents d X fuel anchor names s = (s4, .error e)) ∧
    (∀ s2 r s3 c s4 it, getResource d X fuel anchor names s1 = (s2, .ok r) →
      callm d r "iterdir" [] [] s2 = (s3, .ok c) → d.iter c s3 = (s4, .ok it) →
      contents d X fuel anchor names s = (s4, .ok (.nameGen it)))) ∧
  (∀ it : V O,
    (∀ s1 e, d.next it s = (s1, .error e) → genNext d (.nameGen it) s = (s1, .error e)) ∧
    (∀ s1, d.next it s = (s1, .ok none) → genNext d (.nameGen it) s = (s1, .ok none)) ∧
    (∀ s1 x s2 e, d.next it s = (s1, .ok (some x)) → d.getattr x "name" s1 = (s2, .error e) →
      genNext d (.nameGen it) s = (s2, .error (if e.isA "StopIteration" then
        mkE "RuntimeError" "generator raised StopIteration" else e))) ∧
    (∀ s1 x s2 n, d.next it s = (s1, .ok (some x)) → d.getattr x "name" s1 = (s2, .ok n) →
      genNext d (.nameGen it) s = (s2, .ok (some n))))

theorem isResourceContentsRules_proven : IsResourceContentsRules (S := S) (O := O) := by
  intro d X fuel anchor names s
  refine ⟨fun s1 e h => ?_, fun s1 r s2 e h h2 => ?_, fun s1 r s2 v h h2 => ?_,
    fun s1 e h => ?_, fun s1 h => ⟨fun s2 e h2 => ?_, fun s2 r s3 e h2 h3 => ?_,
      fun s2 r s3 c s4 e h2 h3 h4 => ?_, fun s2 r s3 c s4 it h2 h3 h4 => ?_⟩,
    fun it => ⟨fun s1 e h => ?_, fun s1 h => ?_, fun s1 x s2 e h h2 => ?_,
      fun s1 x s2 n h h2 => ?_⟩⟩
  · by_cases hA : e.isA "TraversalError" = true <;> simp [isResource, catchC, h, hA]
  · by_cases hA : e.isA "TraversalError" = true <;> simp [isResource, catchC, h, h2, hA]
  · simp [isResource, catchC, h, h2]
  · simp [contents, contentsMsg, h]
  · simp [contents, h, h2]
  · simp [contents, h, h2, h3]
  · simp [contents, h, h2, h3, h4]
  · simp [contents, h, h2, h3, h4]
  · simp [genNext, h]
  · simp [genNext, h]
  · by_cases hA : e.isA "StopIteration" = true <;> simp [genNext, genGuard, catchC, h, h2, hA]
  · simp [genNext, genGuard, catchC, h, h2]

end PyLean.ImportSys.Rsrc

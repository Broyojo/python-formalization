import PyLean.ImportSys.Resources

/-!
Properties of `Lib/importlib/resources/_adapters.py` (CPython 3.15.2), for every dispatcher `d`
(whatever the specs, loaders, readers, files and modes do) and every external `X`. Each
docstring lists the branches, `try`s and raises of the body and the clause that fixes each.
-/

namespace PyLean.ImportSys.Rsrc

open PyLean.ImportSys.CachePath

variable {S O : Type}

/-- `SpecLoaderAdapter.__init__` (`:12-14`), `SpecLoaderAdapter.__getattr__` (`:16-17`),
`TraversableResourcesLoader.__init__` (`:25-26`) and `wrap_spec` (`:163-168`).
Steps: `wrap_spec` reads `package.__spec__` (may raise), then `SpecLoaderAdapter(spec,
TraversableResourcesLoader)`, whose `__init__` stores `spec` and calls `adapter(spec)` (may raise)
for `loader`. `__getattr__` has no branch: `getattr(self.spec, name)`. Clauses:
1. `adapter(spec)` raising propagates (no adapter object is made); returning `l` gives the
   adapter with `spec` and `loader = l`, in the state the call left;
2. `__getattr__(name)` is `getattr(self.spec, name)`, the loader not consulted;
3. `wrap_spec`: `package.__spec__` raising propagates and nothing is called; otherwise the adapter
   is made with that spec and the class `TraversableResourcesLoader` as the adapter;
4. composed with `TraversableResourcesLoader.__init__` (calling the class makes
   `TraversableResourcesLoader(spec)`, which stores `spec`): `wrap_spec(package)` is
   `SpecLoaderAdapter(spec, TraversableResourcesLoader(spec))`. -/
def SlaRules : Prop :=
  ∀ (d : D S O) (s : S),
  (∀ spec adapter s1 e, d.call adapter [spec] [] s = (s1, .error e) →
    slaInit d spec adapter s = (s1, .error e)) ∧
  (∀ spec adapter s1 l, d.call adapter [spec] [] s = (s1, .ok l) →
    slaInit d spec adapter s = (s1, .ok (.sla spec l))) ∧
  (∀ spec (n : String), slaGetattr d spec n s = d.getattr spec n s) ∧
  (∀ package s1 e, d.getattr package "__spec__" s = (s1, .error e) →
    wrapSpec d package s = (s1, .error e)) ∧
  (∀ package s1 sp, d.getattr package "__spec__" s = (s1, .ok sp) →
    wrapSpec d package s = slaInit d sp .trlClass s1) ∧
  (∀ package s1 sp, d.getattr package "__spec__" s = (s1, .ok sp) →
    (∀ t, d.call .trlClass [sp] [] t = (t, .ok (.trl sp))) →
    wrapSpec d package s = (s1, .ok (.sla sp (.trl sp))))

theorem slaRules_proven : SlaRules (S := S) (O := O) := by
  intro d s
  refine ⟨fun spec a s1 e h => ?_, fun spec a s1 l h => ?_, fun _ _ => rfl,
    fun p s1 e h => ?_, fun p s1 sp h => ?_, fun p s1 sp h hc => ?_⟩
  · simp [slaInit, h]
  · simp [slaInit, h]
  · simp [wrapSpec, h]
  · simp [wrapSpec, h]
  · simp [wrapSpec, slaInit, h, hc]

/-- `_io_wrapper(file, mode='r', *args, **kwargs)`, `_adapters.py:32-37`. Branches:
`if mode == 'r'` (the `==` and the truth test may raise), `elif mode == 'rb'`, else the
`ValueError` whose f-string formats `mode` (may raise). Clauses, every outcome:
1. `mode == 'r'` raising, or its truth test raising, propagates;
2. true: `TextIOWrapper(file, *args, **kwargs)` with the arguments passed through, its outcome;
3. false and `mode == 'rb'` (or its truth test) raising propagates;
4. false then true: `file` itself;
5. both false: `format(mode)` raising propagates; giving `m`, `ValueError("Invalid mode value '"
   + m + "', only 'r' and 'rb' are supported")`. -/
def IoWrapperRules : Prop :=
  ∀ (d : D S O) (X : Ext S O) (file mode : V O) (args : List (V O))
    (kw : List (String × V O)) (s : S),
  (∀ s1 e, eqTest d mode (.str (u "r")) s = (s1, .error e) →
    ioWrapper d X file mode args kw s = (s1, .error e)) ∧
  (∀ s1, eqTest d mode (.str (u "r")) s = (s1, .ok true) →
    ioWrapper d X file mode args kw s = X.textIO file args kw s1) ∧
  (∀ s1 s2 e, eqTest d mode (.str (u "r")) s = (s1, .ok false) →
    eqTest d mode (.str (u "rb")) s1 = (s2, .error e) →
    ioWrapper d X file mode args kw s = (s2, .error e)) ∧
  (∀ s1 s2, eqTest d mode (.str (u "r")) s = (s1, .ok false) →
    eqTest d mode (.str (u "rb")) s1 = (s2, .ok true) →
    ioWrapper d X file mode args kw s = (s2, .ok file)) ∧
  (∀ s1 s2 s3 e, eqTest d mode (.str (u "r")) s = (s1, .ok false) →
    eqTest d mode (.str (u "rb")) s1 = (s2, .ok false) → d.fmt mode s2 = (s3, .error e) →
    ioWrapper d X file mode args kw s = (s3, .error e)) ∧
  (∀ s1 s2 s3 m, eqTest d mode (.str (u "r")) s = (s1, .ok false) →
    eqTest d mode (.str (u "rb")) s1 = (s2, .ok false) → d.fmt mode s2 = (s3, .ok m) →
    ioWrapper d X file mode args kw s = (s3, .error (mkEA "ValueError" [.str (u "Invalid mode value '" ++ m ++ u "', only 'r' and 'rb' are supported")])))

theorem ioWrapperRules_proven : IoWrapperRules (S := S) (O := O) := by
  intro d X file mode args kw s
  refine ⟨fun s1 e h => ?_, fun s1 h => ?_, fun s1 s2 e h h2 => ?_, fun s1 s2 h h2 => ?_,
    fun s1 s2 s3 e h h2 h3 => ?_, fun s1 s2 s3 m h h2 h3 => ?_⟩ <;>
  simp [ioWrapper, h] <;> simp [h2] <;> simp [h3]

/-- `SpecPath` (`_adapters.py:46-79`): `__init__` stores `spec` and `reader`; `iterdir`
(`if not self._reader` (truth test may raise): `iter(())`; else the generator over
`self._reader.contents()`, evaluated and `iter()`ed at once, each may raise), `joinpath`
(`if not self._reader`: `OrphanPath(other)`, else `ChildPath(reader, other)`), `name`
(`self._spec.name`, may raise) and `open` (`self._reader.open_resource(None)`, may raise, then
`_io_wrapper`). Clauses:
1. iterdir: the truth test raising propagates; a false reader gives `iter(())` (nothing called);
   a true one calls `contents()` (exception propagates), `iter()` of it (exception propagates),
   and gives the generator of `ChildPath(reader, p)` over that iterator;
2. joinpath: the truth test raising propagates; false: `OrphanPath(other)`; true:
   `ChildPath(reader, other)`;
3. name: `getattr(spec, 'name')` with its outcome;
4. open: `open_resource` looked up and called with `None`; raising propagates; its result goes
   to the call `_io_wrapper(f, mode, *args, **kwargs)` (`ioWrapperCall`, which binds as CPython does);
5. the generator: each `next` takes the next `p` of the iterator (exception propagates) and gives
   `ChildPath(reader, p)`, ends when the iterator does; `iter(())` ends at once. -/
def SpecPathRules : Prop :=
  ∀ (d : D S O) (X : Ext S O) (spec reader : V O) (s : S),
  ((∀ s1 e, d.truth reader s = (s1, .error e) → specIterdir d reader s = (s1, .error e)) ∧
   (∀ s1, d.truth reader s = (s1, .ok false) → specIterdir d reader s = (s1, .ok .emptyIt)) ∧
   (∀ s1 s2 e, d.truth reader s = (s1, .ok true) → callm d reader "contents" [] [] s1 = (s2, .error e) →
      specIterdir d reader s = (s2, .error e)) ∧
   (∀ s1 s2 c s3 e, d.truth reader s = (s1, .ok true) →
      callm d reader "contents" [] [] s1 = (s2, .ok c) → d.iter c s2 = (s3, .error e) →
      specIterdir d reader s = (s3, .error e)) ∧
   (∀ s1 s2 c s3 it, d.truth reader s = (s1, .ok true) →
      callm d reader "contents" [] [] s1 = (s2, .ok c) → d.iter c s2 = (s3, .ok it) →
      specIterdir d reader s = (s3, .ok (.childGen reader it)))) ∧
  (∀ other : V O,
   (∀ s1 e, d.truth reader s = (s1, .error e) → specJoinpath d reader other s = (s1, .error e)) ∧
   (∀ s1, d.truth reader s = (s1, .ok false) →
      specJoinpath d reader other s = (s1, .ok (.orphan [other]))) ∧
   (∀ s1, d.truth reader s = (s1, .ok true) →
      specJoinpath d reader other s = (s1, .ok (.child reader other)))) ∧
  specName d spec s = d.getattr spec "name" s ∧
  (∀ mode args kw,
   (∀ s1 e, callm d reader "open_resource" [.none] [] s = (s1, .error e) →
      specOpen d X reader mode args kw s = (s1, .error e)) ∧
   (∀ s1 f, callm d reader "open_resource" [.none] [] s = (s1, .ok f) →
      specOpen d X reader mode args kw s = ioWrapperCall d X (f :: mode :: args) kw s1)) ∧
  (∀ it : V O,
   (∀ s1 e, d.next it s = (s1, .error e) → genNext d (.childGen reader it) s = (s1, .error e)) ∧
   (∀ s1, d.next it s = (s1, .ok none) → genNext d (.childGen reader it) s = (s1, .ok none)) ∧
   (∀ s1 p, d.next it s = (s1, .ok (some p)) →
      genNext d (.childGen reader it) s = (s1, .ok (some (.child reader p))))) ∧
  genNext d .emptyIt s = (s, .ok none)

theorem specPathRules_proven : SpecPathRules (S := S) (O := O) := by
  intro d X spec reader s
  refine ⟨⟨fun s1 e h => ?_, fun s1 h => ?_, fun s1 s2 e h h2 => ?_,
      fun s1 s2 c s3 e h h2 h3 => ?_, fun s1 s2 c s3 it h h2 h3 => ?_⟩,
    fun other => ⟨fun s1 e h => ?_, fun s1 h => ?_, fun s1 h => ?_⟩, rfl,
    fun mode args kw => ⟨fun s1 e h => ?_, fun s1 f h => ?_⟩,
    fun it => ⟨fun s1 e h => ?_, fun s1 h => ?_, fun s1 p h => ?_⟩, rfl⟩
  all_goals first
    | simp [specIterdir, h]; done
    | simp [specIterdir, h, h2]; done
    | simp [specIterdir, h, h2, h3]; done
    | simp [specJoinpath, h]; done
    | simp [specOpen, h]; done
    | simp [genNext, h]; done
    | skip

/-- `ChildPath` (`_adapters.py:81-110`): `__init__` stores `reader` and `name`; `name` is the
stored name; `is_file` is `self._reader.is_resource(self.name)` (may raise, its value returned
as it is); `is_dir` is `not self.is_file()` (its truth test may raise); `joinpath(other)` is
`OrphanPath(self.name, other)`; `open` is `_io_wrapper(self._reader.open_resource(self.name),
mode, ...)`. Clauses:
1. is_file: the outcome of `reader.is_resource(name)` (any object, not forced to `bool`);
2. is_dir: `is_file` raising propagates; its truth test raising propagates; otherwise the
   negation of that truth value, a `bool`;
3. joinpath: `OrphanPath(name, other)`, nothing called, the name first;
4. open: `open_resource(name)` raising propagates; its result goes to `_io_wrapper` with the
   given mode and arguments, as the call `_io_wrapper(f, mode, *args, **kwargs)` (`ioWrapperCall`). -/
def ChildPathRules : Prop :=
  ∀ (d : D S O) (X : Ext S O) (reader name : V O) (s : S),
  childIsFile d reader name s = callm d reader "is_resource" [name] [] s ∧
  (∀ s1 e, callm d reader "is_resource" [name] [] s = (s1, .error e) →
    childIsDir d reader name s = (s1, .error e)) ∧
  (∀ s1 r s2 e, callm d reader "is_resource" [name] [] s = (s1, .ok r) →
    d.truth r s1 = (s2, .error e) → childIsDir d reader name s = (s2, .error e)) ∧
  (∀ s1 r s2 b, callm d reader "is_resource" [name] [] s = (s1, .ok r) →
    d.truth r s1 = (s2, .ok b) → childIsDir d reader name s = (s2, .ok (.bool !b))) ∧
  (∀ other, childJoinpath name other = .orphan [name, other]) ∧
  (∀ mode args kw,
   (∀ s1 e, callm d reader "open_resource" [name] [] s = (s1, .error e) →
      childOpen d X reader name mode args kw s = (s1, .error e)) ∧
   (∀ s1 f, callm d reader "open_resource" [name] [] s = (s1, .ok f) →
      childOpen d X reader name mode args kw s = ioWrapperCall d X (f :: mode :: args) kw s1))

theorem childPathRules_proven : ChildPathRules (S := S) (O := O) := by
  intro d X reader name s
  refine ⟨rfl, fun s1 e h => ?_, fun s1 r s2 e h h2 => ?_, fun s1 r s2 b h h2 => ?_,
    fun _ => rfl, fun mode args kw => ⟨fun s1 e h => ?_, fun s1 f h => ?_⟩⟩
  · simp [childIsDir, childIsFile, h]
  · simp [childIsDir, childIsFile, h, h2]
  · simp [childIsDir, childIsFile, h, h2]
  · simp [childOpen, h]
  · simp [childOpen, h]

/-- `OrphanPath` (`_adapters.py:112-139`): `__init__(*path_parts)` (`len(path_parts) < 1`:
`ValueError`), `joinpath(other)` (`OrphanPath(*self._path, other)`), `name` (`self._path[-1]`).
Clauses:
1. no parts: `ValueError('Need at least one path part to construct a path')`; one or more: the
   path of exactly those parts, in order;
2. joinpath never raises and appends `other` after the parts;
3. the name of any constructed path is its last part, so the name of `p.joinpath(o)` is `o`;
   (`iterdir`, `is_file`/`is_dir` and `open` are constant bodies, excluded as trivial). -/
def OrphanRules : Prop :=
  ∀ (s : S),
  orphanInit (S := S) (O := O) [] s = (s, .error (mkE "ValueError"
    "Need at least one path part to construct a path")) ∧
  (∀ (p : V O) ps, orphanInit (S := S) (p :: ps) s = (s, .ok (.orphan (p :: ps)))) ∧
  (∀ (ps : List (V O)) o, orphanJoinpath (S := S) ps o s = (s, .ok (.orphan (ps ++ [o])))) ∧
  (∀ (ps : List (V O)) o, orphanName (S := S) (ps ++ [o]) s = (s, .ok o))

theorem orphanRules_proven : OrphanRules (S := S) (O := O) := by
  intro s
  refine ⟨rfl, fun p ps => ?_, fun ps o => ?_, fun ps o => ?_⟩
  · simp [orphanInit]
  · simp [orphanJoinpath, orphanInit]
  · simp [orphanName]

/-- `CompatibilityFiles` (`_adapters.py:40-160`): `__init__` stores `spec`; `_reader`
(`suppress(AttributeError)` around `self.spec.loader.get_resource_reader(self.spec.name)`: the
`loader` read, the method lookup, the `name` read, the call, in that order); `_native`
(`reader if hasattr(reader, 'files') else self`); `__getattr__(attr)` (`getattr(self._reader,
attr)`); `files()` (`SpecPath(self.spec, self._reader)`); and
`TraversableResourcesLoader.get_resource_reader(name)` (`CompatibilityFiles(self.spec)._native()`,
`name` unused). Clauses:
1. _reader: each of the four steps raising `e` goes to `suppress.__exit__` (`suppressExit`) in
   the state it left; all succeed: the call's value;
2. _native: `_reader`'s exception propagates; `hasattr(reader, 'files')`: the lookup raising
   `AttributeError` gives the `CompatibilityFiles` itself, other exceptions propagate, success
   gives the reader;
3. __getattr__: `_reader` then `getattr(reader, attr)`;
4. files: `_reader` evaluated (its exception propagating), then `SpecPath(spec, reader)`;
5. `TraversableResourcesLoader.get_resource_reader(name)` is `_native` for every `name`.
Clauses 2-4 read `self._reader` as Python does, through attribute lookup on the instance
(`d.getattr (.compat spec) "_reader"`: the property, with `__getattr__('_reader')` as the fallback
when the property raises `AttributeError`; `AdapterLookupRules`). -/
def CompatRules : Prop :=
  ∀ (d : D S O) (spec : V O) (s : S),
  (∀ s1 e, d.getattr spec "loader" s = (s1, .error e) →
    compatReader d spec s = suppressExit d ["AttributeError"] e s1) ∧
  (∀ s1 l s2 e, d.getattr spec "loader" s = (s1, .ok l) →
    d.getattr l "get_resource_reader" s1 = (s2, .error e) →
    compatReader d spec s = suppressExit d ["AttributeError"] e s2) ∧
  (∀ s1 l s2 f s3 e, d.getattr spec "loader" s = (s1, .ok l) →
    d.getattr l "get_resource_reader" s1 = (s2, .ok f) → d.getattr spec "name" s2 = (s3, .error e) →
    compatReader d spec s = suppressExit d ["AttributeError"] e s3) ∧
  (∀ s1 l s2 f s3 n s4 e, d.getattr spec "loader" s = (s1, .ok l) →
    d.getattr l "get_resource_reader" s1 = (s2, .ok f) → d.getattr spec "name" s2 = (s3, .ok n) →
    d.call f [n] [] s3 = (s4, .error e) →
    compatReader d spec s = suppressExit d ["AttributeError"] e s4) ∧
  (∀ s1 l s2 f s3 n s4 r, d.getattr spec "loader" s = (s1, .ok l) →
    d.getattr l "get_resource_reader" s1 = (s2, .ok f) → d.getattr spec "name" s2 = (s3, .ok n) →
    d.call f [n] [] s3 = (s4, .ok r) → compatReader d spec s = (s4, .ok r)) ∧
  (∀ s1 e, d.getattr (.compat spec) "_reader" s = (s1, .error e) → compatNative d spec s = (s1, .error e)) ∧
  (∀ s1 r s2 e, d.getattr (.compat spec) "_reader" s = (s1, .ok r) → d.getattr r "files" s1 = (s2, .error e) →
    compatNative d spec s = (s2, if e.isA "AttributeError" then .ok (.compat spec) else .error e)) ∧
  (∀ s1 r s2 x, d.getattr (.compat spec) "_reader" s = (s1, .ok r) → d.getattr r "files" s1 = (s2, .ok x) →
    compatNative d spec s = (s2, .ok r)) ∧
  (∀ (attr : String) s1 e, d.getattr (.compat spec) "_reader" s = (s1, .error e) →
    compatGetattr d spec attr s = (s1, .error e)) ∧
  (∀ (attr : String) s1 r, d.getattr (.compat spec) "_reader" s = (s1, .ok r) →
    compatGetattr d spec attr s = d.getattr r attr s1) ∧
  (∀ s1 e, d.getattr (.compat spec) "_reader" s = (s1, .error e) → compatFiles d spec s = (s1, .error e)) ∧
  (∀ s1 r, d.getattr (.compat spec) "_reader" s = (s1, .ok r) → compatFiles d spec s = (s1, .ok (.specPath spec r))) ∧
  (∀ name, trlGetResourceReader d spec name s = compatNative d spec s)

/-- `contextlib.suppress(C).__exit__` (`Lib/contextlib.py:521-534`) on an exception `e`, as
`CompatibilityFiles._reader` uses it with `C = AttributeError`. Branches: `issubclass(exctype,
C)`: suppressed; else `issubclass(exctype, BaseExceptionGroup)`: `match, rest = e.split(C)` (may
raise, its exception propagating), `rest is None`: suppressed, else `raise rest`; else not
suppressed (`e` propagates). Clauses: 1. a `C`: `None`, nothing called; 2. a group: the split's
exception propagates; no rest: `None`; a rest `r`: `r` raised (not `e`); 3. neither: `e`;
4. the body succeeding gives its value with `__exit__` not consulted. -/
def SuppressRules : Prop :=
  ∀ (d : D S O) (cs : List String) (e : PE O) (s : S),
  (cs.any e.isA = true → suppressExit d cs e s = (s, .ok .none)) ∧
  (cs.any e.isA = false → e.isA "BaseExceptionGroup" = true →
    (∀ s1 e', d.split e cs s = (s1, .error e') → suppressExit d cs e s = (s1, .error e')) ∧
    (∀ s1, d.split e cs s = (s1, .ok none) → suppressExit d cs e s = (s1, .ok .none)) ∧
    (∀ s1 r, d.split e cs s = (s1, .ok (some r)) → suppressExit d cs e s = (s1, .error r))) ∧
  (cs.any e.isA = false → e.isA "BaseExceptionGroup" = false → suppressExit d cs e s = (s, .error e)) ∧
  (∀ (x : R S O (V O)) s1 v, x s = (s1, .ok v) → suppressC d cs x s = (s1, .ok v)) ∧
  (∀ (x : R S O (V O)) s1, x s = (s1, .error e) → suppressC d cs x s = suppressExit d cs e s1)

theorem suppressRules_proven : SuppressRules (S := S) (O := O) := by
  intro d cs e s
  refine ⟨fun h => ?_, fun h1 h2 => ⟨fun s1 e' h => ?_, fun s1 h => ?_, fun s1 r h => ?_⟩,
    fun h1 h2 => ?_, fun x s1 v h => ?_, fun x s1 h => ?_⟩
  · simp [suppressExit, h]
  · simp [suppressExit, h1, h2, h]
  · simp [suppressExit, h1, h2, h]
  · simp [suppressExit, h1, h2, h]
  · simp [suppressExit, h1, h2]
  · simp [suppressC, h]
  · simp [suppressC, h]

theorem compatRules_proven : CompatRules (S := S) (O := O) := by
  intro d spec s
  refine ⟨fun s1 e h => ?_, fun s1 l s2 e h h2 => ?_, fun s1 l s2 f s3 e h h2 h3 => ?_,
    fun s1 l s2 f s3 n s4 e h h2 h3 h4 => ?_, fun s1 l s2 f s3 n s4 r h h2 h3 h4 => ?_,
    fun s1 e h => ?_, fun s1 r s2 e h h2 => ?_, fun s1 r s2 x h h2 => ?_,
    fun attr s1 e h => ?_, fun attr s1 r h => ?_, fun s1 e h => ?_, fun s1 r h => ?_,
    fun _ => rfl⟩
  · simp [compatReader, suppressC, h]
  · simp [compatReader, suppressC, h, h2]
  · simp [compatReader, suppressC, h, h2, h3]
  · simp [compatReader, suppressC, h, h2, h3, h4]
  · simp [compatReader, suppressC, h, h2, h3, h4]
  · simp [compatNative, h]
  · simp only [compatNative, hasattrD, catchC, RE.catchIf_apply, RE.bind_apply, h, h2]
    by_cases hA : e.isA "AttributeError" = true <;> simp_all
  · simp [compatNative, hasattrD, catchC, h, h2]
  · simp [compatGetattr, h]
  · simp [compatGetattr, h]
  · simp [compatFiles, h]
  · simp [compatFiles, h]

end PyLean.ImportSys.Rsrc

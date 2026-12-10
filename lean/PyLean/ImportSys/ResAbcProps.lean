import PyLean.ImportSys.Resources

/-!
Properties of the default methods of `Traversable` and `TraversableResources`
(`Lib/importlib/resources/abc.py`, CPython 3.15.2), for every dispatcher, every context-manager
protocol and every `PurePosixPath(...).parts`.
-/

namespace PyLean.ImportSys.Rsrc

open PyLean.ImportSys.CachePath

variable {S O : Type}

/-- `Traversable.read_bytes()` (`abc.py:86-91`) and `read_text(encoding=None, errors=None)`
(`:93-100`): `with self.open('rb') as strm: return strm.read()` and `with self.open(encoding=
encoding, errors=errors) as strm: return strm.read()`. Steps and outcomes:
1. `self.open(...)` (lookup and call, with exactly those arguments: `'rb'` positional, or the two
   keywords and no mode) raising propagates; then the `with` on its result:
2. `__enter__` raising propagates, `read` not called;
3. `strm.read()` returning `r`: `__exit__(None, None, None)`; its exception replaces `r`, else `r`;
4. `strm.read()` raising `e`: `__exit__` with `e`; its exception replaces `e`; a result whose truth
   test raises propagates that; a true result suppresses `e` and the method returns `None`; a
   false one re-raises `e`. -/
def ReadRules : Prop :=
  ∀ (d : D S O) (C : CM S O) (self : V O) (s : S),
  (∀ s1 e, callm d self "open" [.str (u "rb")] [] s = (s1, .error e) →
    travReadBytes d C self s = (s1, .error e)) ∧
  (∀ enc err s1 e, callm d self "open" [] [("encoding", enc), ("errors", err)] s = (s1, .error e) →
    travReadText d C self enc err s = (s1, .error e)) ∧
  (∀ s1 cm, callm d self "open" [.str (u "rb")] [] s = (s1, .ok cm) →
    travReadBytes d C self s = withReturn d C cm (fun strm => callm d strm "read" [] []) s1) ∧
  (∀ enc err s1 cm, callm d self "open" [] [("encoding", enc), ("errors", err)] s = (s1, .ok cm) →
    travReadText d C self enc err s = withReturn d C cm (fun strm => callm d strm "read" [] []) s1) ∧
  (∀ cm (body : V O → R S O (V O)),
    (∀ s1 e, C.enter cm s = (s1, .error e) → withReturn d C cm body s = (s1, .error e)) ∧
    (∀ s1 x s2 r s3 e, C.enter cm s = (s1, .ok x) → body x s1 = (s2, .ok r) →
      C.exit cm none s2 = (s3, .error e) → withReturn d C cm body s = (s3, .error e)) ∧
    (∀ s1 x s2 r s3 v, C.enter cm s = (s1, .ok x) → body x s1 = (s2, .ok r) →
      C.exit cm none s2 = (s3, .ok v) → withReturn d C cm body s = (s3, .ok r)) ∧
    (∀ s1 x s2 e s3 e', C.enter cm s = (s1, .ok x) → body x s1 = (s2, .error e) →
      C.exit cm (some e) s2 = (s3, .error e') → withReturn d C cm body s = (s3, .error e')) ∧
    (∀ s1 x s2 e s3 v s4 e', C.enter cm s = (s1, .ok x) → body x s1 = (s2, .error e) →
      C.exit cm (some e) s2 = (s3, .ok v) → d.truth v s3 = (s4, .error e') →
      withReturn d C cm body s = (s4, .error e')) ∧
    (∀ s1 x s2 e s3 v s4, C.enter cm s = (s1, .ok x) → body x s1 = (s2, .error e) →
      C.exit cm (some e) s2 = (s3, .ok v) → d.truth v s3 = (s4, .ok true) →
      withReturn d C cm body s = (s4, .ok .none)) ∧
    (∀ s1 x s2 e s3 v s4, C.enter cm s = (s1, .ok x) → body x s1 = (s2, .error e) →
      C.exit cm (some e) s2 = (s3, .ok v) → d.truth v s3 = (s4, .ok false) →
      withReturn d C cm body s = (s4, .error e)))

theorem readRules_proven : ReadRules (S := S) (O := O) := by
  intro d C self s
  refine ⟨fun s1 e h => ?_, fun enc err s1 e h => ?_, fun s1 cm h => ?_,
    fun enc err s1 cm h => ?_, fun cm body => ⟨fun s1 e h => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simp [travReadBytes, h]
  · simp [travReadText, h]
  · simp [travReadBytes, h]
  · simp [travReadText, h]
  · simp [withReturn, h]
  · intro s1 x s2 r s3 e h h2 h3; simp [withReturn, h, h2, h3]
  · intro s1 x s2 r s3 v h h2 h3; simp [withReturn, h, h2, h3]
  · intro s1 x s2 e s3 e' h h2 h3; simp [withReturn, h, h2, h3]
  · intro s1 x s2 e s3 v s4 e' h h2 h3 h4; simp [withReturn, h, h2, h3, h4]
  · intro s1 x s2 e s3 v s4 h h2 h3 h4; simp [withReturn, h, h2, h3, h4]
  · intro s1 x s2 e s3 v s4 h h2 h3 h4; simp [withReturn, h, h2, h3, h4]

/-- `Traversable.joinpath(*descendants)` (`abc.py:114-137`) and `__truediv__` (`:139-143`).
Steps: no descendants: `self`. `names` chains `PurePosixPath(p).parts` over the descendants,
converting one descendant at a time as names are taken; a conversion raising `StopIteration`
ends `map(PurePosixPath, ...)` for the generator's `for`, so `names` ends there (later
descendants never converted); `target = next(names)` (a conversion may
raise; no name at all lets `StopIteration` escape); the generator `matches` evaluates
`self.iterdir()` and `iter()` of it at once (each may raise); `next(matches)` walks the iterator
(its exception propagates) testing `t.name == target` (a `StopIteration` raised by the name read
or test becomes `RuntimeError`); none: `TraversalError('Target not found during traversal.',
target, list(names))` after converting the rest; a match: `match.joinpath` looked up, the rest
converted, then called with the rest. Clauses:
1. no descendants: `self`, nothing called;
2. the first conversion raising `StopIteration` gives a fresh `StopIteration()` (`next(names)`
   on the finished chain), any other exception propagates; the first descendants with no parts:
   the next one is converted; all without parts: `StopIteration()` escapes;
3. with a target, `iterdir` raising, then `iter` raising, propagate;
4. the search's outcome: its exception propagates; no match gives `TraversalError` with exactly
   the three arguments (message, the target, the list of the remaining names, in order) once the
   rest converts (its exception propagating); a match `m` gives `m.joinpath(*rest)`;
5. the search: an exhausted iterator gives no match; a name equal to the target is the match
   (later items not read); a different one moves on; the name read or test raising
   `StopIteration` becomes `RuntimeError('generator raised StopIteration')`, other exceptions
   propagate;
6. `__truediv__(child)` is `self.joinpath(child)` (looked up on `self`);
7. the chain: parts left are taken first; else the next descendant is converted; `list` of the
   rest: a conversion raising `StopIteration` ends it with what was taken (the descendants after
   it not converted), another exception propagates, otherwise the parts are appended in order. -/
def JoinpathRules : Prop :=
  ∀ (d : D S O) (parts : PartsFn S O) (fuel : Nat) (self : V O) (s : S),
  travJoinpath d parts fuel self [] s = (s, .ok self) ∧
  (∀ x rest s1 e, parts x s = (s1, .error e) →
    travJoinpath d parts fuel self (x :: rest) s =
      (s1, .error (if e.isA "StopIteration" then mkE0 "StopIteration" else e))) ∧
  (∀ (xs : List (V O)), (∀ x ∈ xs, ∀ t, parts x t = (t, .ok [])) → xs ≠ [] →
    travJoinpath d parts fuel self xs s = (s, .error (mkE0 "StopIteration"))) ∧
  (∀ x rest s1 target cur s2 e, chainNext parts [] (x :: rest) s = (s1, .ok (some (target, cur, rest))) →
    callm d self "iterdir" [] [] s1 = (s2, .error e) →
    travJoinpath d parts fuel self (x :: rest) s = (s2, .error e)) ∧
  (∀ x rest s1 target cur rest' s2 c s3 e,
    chainNext parts [] (x :: rest) s = (s1, .ok (some (target, cur, rest'))) →
    callm d self "iterdir" [] [] s1 = (s2, .ok c) → d.iter c s2 = (s3, .error e) →
    travJoinpath d parts fuel self (x :: rest) s = (s3, .error e)) ∧
  (∀ x rest s1 target cur rest' s2 c s3 it,
    chainNext parts [] (x :: rest) s = (s1, .ok (some (target, cur, rest'))) →
    callm d self "iterdir" [] [] s1 = (s2, .ok c) → d.iter c s2 = (s3, .ok it) →
    (∀ s4 e, findMatch d target it fuel s3 = (s4, .error e) →
      travJoinpath d parts fuel self (x :: rest) s = (s4, .error e)) ∧
    (∀ s4 s5 e, findMatch d target it fuel s3 = (s4, .ok none) →
      chainRest parts cur rest' s4 = (s5, .error e) →
      travJoinpath d parts fuel self (x :: rest) s = (s5, .error e)) ∧
    (∀ s4 s5 l, findMatch d target it fuel s3 = (s4, .ok none) →
      chainRest parts cur rest' s4 = (s5, .ok l) →
      travJoinpath d parts fuel self (x :: rest) s = (s5, .error (mkEA "TraversalError"
        [.str (u "Target not found during traversal."), target, .tup l]))) ∧
    (∀ s4 m s5 e, findMatch d target it fuel s3 = (s4, .ok (some m)) →
      d.getattr m "joinpath" s4 = (s5, .error e) →
      travJoinpath d parts fuel self (x :: rest) s = (s5, .error e)) ∧
    (∀ s4 m s5 f s6 e, findMatch d target it fuel s3 = (s4, .ok (some m)) →
      d.getattr m "joinpath" s4 = (s5, .ok f) → chainRest parts cur rest' s5 = (s6, .error e) →
      travJoinpath d parts fuel self (x :: rest) s = (s6, .error e)) ∧
    (∀ s4 m s5 f s6 l, findMatch d target it fuel s3 = (s4, .ok (some m)) →
      d.getattr m "joinpath" s4 = (s5, .ok f) → chainRest parts cur rest' s5 = (s6, .ok l) →
      travJoinpath d parts fuel self (x :: rest) s = d.call f l [] s6)) ∧
  (∀ target it n,
    (∀ s1 e, d.next it s = (s1, .error e) → findMatch d target it (n + 1) s = (s1, .error e)) ∧
    (∀ s1, d.next it s = (s1, .ok none) → findMatch d target it (n + 1) s = (s1, .ok none)) ∧
    (∀ s1 t s2 e, d.next it s = (s1, .ok (some t)) → d.getattr t "name" s1 = (s2, .error e) →
      findMatch d target it (n + 1) s = (s2, .error (if e.isA "StopIteration" then
        mkE "RuntimeError" "generator raised StopIteration" else e))) ∧
    (∀ s1 t s2 nm s3, d.next it s = (s1, .ok (some t)) → d.getattr t "name" s1 = (s2, .ok nm) →
      eqTest d nm target s2 = (s3, .ok true) → findMatch d target it (n + 1) s = (s3, .ok (some t))) ∧
    (∀ s1 t s2 nm s3, d.next it s = (s1, .ok (some t)) → d.getattr t "name" s1 = (s2, .ok nm) →
      eqTest d nm target s2 = (s3, .ok false) →
      findMatch d target it (n + 1) s = findMatch d target it n s3)) ∧
  (∀ child, travTruediv d self child s = callm d self "joinpath" [child] [] s) ∧
  ((∀ p cur rest, chainNext parts (p :: cur) rest s = (s, .ok (some (p, cur, rest)))) ∧
   (∀ x rest s1 ps, parts x s = (s1, .ok ps) →
      chainNext parts [] (x :: rest) s = chainNext parts ps rest s1) ∧
   (∀ cur, chainRest parts cur [] s = (s, .ok cur)) ∧
   (∀ cur x rest s1 e, parts x s = (s1, .error e) →
      chainRest parts cur (x :: rest) s = (s1, if e.isA "StopIteration" then .ok cur else .error e)) ∧
   (∀ cur x rest s1 ps s2 e, parts x s = (s1, .ok ps) → chainRest parts ps rest s1 = (s2, .error e) →
      chainRest parts cur (x :: rest) s = (s2, .error e)) ∧
   (∀ cur x rest s1 ps s2 r, parts x s = (s1, .ok ps) → chainRest parts ps rest s1 = (s2, .ok r) →
      chainRest parts cur (x :: rest) s = (s2, .ok (cur ++ r))))

theorem chainNext_nil_cons (parts : PartsFn S O) (x : V O) (rest : List (V O)) (s : S) :
    chainNext parts [] (x :: rest) s = (match parts x s with
      | (s1, .error e) => if e.isA "StopIteration" then (s1, .ok none) else (s1, .error e)
      | (s1, .ok ps) => chainNext parts ps rest s1) := by
  rw [chainNext]; rfl

theorem chainNext_nil_nil (parts : PartsFn S O) (s : S) :
    chainNext parts [] [] s = (s, .ok none) := by
  rw [chainNext]; rfl

theorem chainNext_empty (parts : PartsFn S O) :
    ∀ (xs : List (V O)) (s : S), (∀ x ∈ xs, ∀ t, parts x t = (t, .ok [])) →
      chainNext parts [] xs s = (s, .ok none)
  | [], s, _ => by simp [chainNext]
  | x :: xs, s, h => by
    have hx := h x (by simp) s
    have ih := chainNext_empty parts xs s (fun y hy => h y (by simp [hy]))
    rw [chainNext]; simp [hx, ih]

theorem joinpathRules_proven : JoinpathRules (S := S) (O := O) := by
  intro d parts fuel self s
  refine ⟨rfl, fun x rest s1 e h => ?_, fun xs hall hne => ?_,
    fun x rest s1 target cur s2 e h h2 => ?_, fun x rest s1 target cur rest' s2 c s3 e h h2 h3 => ?_,
    fun x rest s1 target cur rest' s2 c s3 it h h2 h3 => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
    fun target it n => ⟨?_, ?_, ?_, ?_, ?_⟩, fun _ => rfl,
    ⟨fun p cur rest => ?_, fun x rest s1 ps h => ?_, fun cur => ?_, fun cur x rest s1 e h => ?_,
     fun cur x rest s1 ps s2 e h h2 => ?_, fun cur x rest s1 ps s2 r h h2 => ?_⟩⟩
  · by_cases hA : e.isA "StopIteration" = true <;> simp [travJoinpath, chainNext_nil_cons, h, hA]
  · cases xs with
    | nil => exact absurd rfl hne
    | cons x rest => simp [travJoinpath, chainNext_empty parts (x :: rest) s hall]
  · simp [travJoinpath, h, h2]
  · simp [travJoinpath, h, h2, h3]
  · intro s4 e h4; simp [travJoinpath, h, h2, h3, h4]
  · intro s4 s5 e h4 h5; simp [travJoinpath, h, h2, h3, h4, h5]
  · intro s4 s5 l h4 h5; simp [travJoinpath, h, h2, h3, h4, h5]
  · intro s4 m s5 e h4 h5; simp [travJoinpath, h, h2, h3, h4, h5]
  · intro s4 m s5 f s6 e h4 h5 h6; simp [travJoinpath, h, h2, h3, h4, h5, h6]
  · intro s4 m s5 f s6 l h4 h5 h6; simp [travJoinpath, h, h2, h3, h4, h5, h6]
  · intro s1 e h; simp [findMatch, h]
  · intro s1 h; simp [findMatch, h]
  · intro s1 t s2 e h h2
    by_cases hA : e.isA "StopIteration" = true <;> simp [findMatch, genGuard, catchC, h, h2, hA]
  · intro s1 t s2 nm s3 h h2 h3; simp [findMatch, genGuard, catchC, h, h2, h3]
  · intro s1 t s2 nm s3 h h2 h3; simp [findMatch, genGuard, catchC, h, h2, h3]
  · simp [chainNext]
  · rw [chainNext]; simp [h]
  · simp [chainRest]
  · by_cases hA : e.isA "StopIteration" = true <;> simp [chainRest, h, hA]
  · simp [chainRest, h, h2]
  · simp [chainRest, h, h2]

/-- The default `TraversableResources` methods (`abc.py:179-189`): `open_resource(resource)`
is `self.files().joinpath(resource).open('rb')`; `is_resource(path)` is
`self.files().joinpath(path).is_file()`; `contents()` is the generator of `.name` over
`self.files().iterdir()` (source evaluated and `iter()`ed at once). Each call may raise and its
exception propagates with nothing after it run. Clauses: `files()` raising propagates from all
three; `joinpath` raising propagates from the first two; then the last call's outcome (`open`
with exactly `'rb'`, `is_file` with no argument, its value not forced to `bool`); `contents`:
`iterdir` then `iter` raising propagate, else the `.name` generator. -/
def TrResRules : Prop :=
  ∀ (d : D S O) (self arg : V O) (s : S),
  (∀ s1 e, callm d self "files" [] [] s = (s1, .error e) →
    trOpenResource d self arg s = (s1, .error e) ∧ trIsResource d self arg s = (s1, .error e) ∧
    trContents d self s = (s1, .error e)) ∧
  (∀ s1 f s2 e, callm d self "files" [] [] s = (s1, .ok f) →
    callm d f "joinpath" [arg] [] s1 = (s2, .error e) →
    trOpenResource d self arg s = (s2, .error e) ∧ trIsResource d self arg s = (s2, .error e)) ∧
  (∀ s1 f s2 t, callm d self "files" [] [] s = (s1, .ok f) →
    callm d f "joinpath" [arg] [] s1 = (s2, .ok t) →
    trOpenResource d self arg s = callm d t "open" [.str (u "rb")] [] s2 ∧
    trIsResource d self arg s = callm d t "is_file" [] [] s2) ∧
  (∀ s1 f s2 e, callm d self "files" [] [] s = (s1, .ok f) →
    callm d f "iterdir" [] [] s1 = (s2, .error e) → trContents d self s = (s2, .error e)) ∧
  (∀ s1 f s2 c s3 e, callm d self "files" [] [] s = (s1, .ok f) →
    callm d f "iterdir" [] [] s1 = (s2, .ok c) → d.iter c s2 = (s3, .error e) →
    trContents d self s = (s3, .error e)) ∧
  (∀ s1 f s2 c s3 it, callm d self "files" [] [] s = (s1, .ok f) →
    callm d f "iterdir" [] [] s1 = (s2, .ok c) → d.iter c s2 = (s3, .ok it) →
    trContents d self s = (s3, .ok (.nameGen it)))

theorem trResRules_proven : TrResRules (S := S) (O := O) := by
  intro d self arg s
  refine ⟨fun s1 e h => ?_, fun s1 f s2 e h h2 => ?_, fun s1 f s2 t h h2 => ?_,
    fun s1 f s2 e h h2 => ?_, fun s1 f s2 c s3 e h h2 h3 => ?_,
    fun s1 f s2 c s3 it h h2 h3 => ?_⟩
  · simp [trOpenResource, trIsResource, trContents, h]
  · simp [trOpenResource, trIsResource, h, h2]
  · simp [trOpenResource, trIsResource, h, h2]
  · simp [trContents, h, h2]
  · simp [trContents, h, h2, h3]
  · simp [trContents, h, h2, h3]

/-! ### Refuted: `joinpath` with no path parts lets `StopIteration` escape -/

/-- `Traversable.joinpath` documents "Return Traversable resolved with any descendants applied";
`pathlib.Path.joinpath('')` and `joinpath('.')` return the path itself, and a maintainer wrote
(python/importlib_resources#263) "you shouldn't get a `StopIteration` by attempting to join a
path". Statement: for every dispatcher and `parts` callback, the default `joinpath` never
raises `StopIteration` (a bare `StopIteration` escaping a function silently ends an enclosing
`map`/`for` over a generator). -/
def JoinpathNoStopIteration : Prop :=
  ∀ (d : D S O) (parts : PartsFn S O) (fuel : Nat) (self : V O) (ds : List (V O)) (s : S) s1 e,
    travJoinpath d parts fuel self ds s = (s1, .error e) → e.cls ≠ "StopIteration"

/-- Counterexample: `joinpath('')` (`PurePosixPath('').parts == ()`), the case
`MultiplexedPath.joinpath` (namespace packages) reaches through `super().joinpath`. -/
theorem joinpathNoStopIteration_refuted :
    ¬ JoinpathNoStopIteration (S := Unit) (O := Unit) := by
  intro h
  let d : D Unit Unit := ⟨fun _ _ => pure .none, fun _ _ _ => pure .none,
    fun _ => pure true, fun v => pure v, fun _ => pure none,
    fun _ => pure [], fun _ _ => pure .none, fun _ => pure [], fun _ _ => pure none⟩
  have := h d (fun _ => pure []) 1 .none [.str []] () ()
    (mkE0 "StopIteration") (by simp [travJoinpath, chainNext_nil_cons, chainNext_nil_nil])
  exact this rfl

end PyLean.ImportSys.Rsrc

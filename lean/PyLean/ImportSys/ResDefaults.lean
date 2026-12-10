import PyLean.ImportSys.ResBind

/-!
Parameter defaults of `Lib/importlib/resources/{_adapters,abc,_functional}.py` (CPython
3.15.2): what a call that omits an argument does. `SpecLoaderAdapter`'s default `adapter`,
`SpecPath.open`/`ChildPath.open`'s and `_io_wrapper`'s default `mode='r'`, `Traversable.read_text`'s
`encoding=None, errors=None`, and `open_text`/`read_text`'s `errors='strict'`. The method calls
go through the dispatcher `knot`, which binds arguments as the `def` lines do.
-/

namespace PyLean.ImportSys.Rsrc

open PyLean.ImportSys.CachePath

variable {S O : Type}

theorem filter_of_lookup_none (p : String) :
    ∀ (kw : List (String × V O)), kw.lookup p = none → kw.filter (fun x => x.1 != p) = kw
  | [], _ => rfl
  | (a, b) :: t, h => by
    by_cases hp : p = a
    · subst hp; simp [List.lookup] at h
    · have hb : (p == a) = false := by simp [hp]
      have ht : t.lookup p = none := by
        have h' := h; simp only [List.lookup, hb] at h'; exact h'
      have hne : (a != p) = true := by simpa [bne_iff_ne] using Ne.symm hp
      simp [List.filter, hne, filter_of_lookup_none p t ht]

/-- Defaults. Clauses:
1. `SpecLoaderAdapter(spec)` with `adapter` omitted (`_adapters.py:12`, `lambda spec:
   spec.loader`): `spec.loader` is read (its exception propagating) and becomes `loader`;
2. `_io_wrapper(file, **kwargs)` with `mode` omitted (`:32`): the body runs with `mode = 'r'` and
   the keywords unchanged; a second positional argument is the mode (keywords naming neither
   `file` nor `mode`; the other bindings: `IoWrapperCallRules`);
3. `SpecPath.open(**kwargs)` and `ChildPath.open(**kwargs)` with `mode` omitted (`:78`, `:107`):
   the body runs with `'r'` and the keywords (as `Traversable.read_text` calls it, with
   `encoding=` and `errors=`); a positional mode is used as given (`KnotOpenRules` for the rest);
4. `Traversable.read_text()` (`abc.py:93`) on the three path classes with no argument:
   `encoding=None, errors=None`; with only `encoding=e`: `errors=None`;
5. `open_text`/`read_text` (`_functional.py:16`, `:28`) with `errors` omitted: `'strict'`; with
   `encoding` omitted too and at most one path name: the resource's `open('r',
   encoding='utf-8', errors='strict')` / `read_text(encoding='utf-8', errors='strict')`. -/
def DefaultsRules : Prop :=
  ∀ (X : OExt S O) (T : Ext S O) (n : Nat) (s : S),
  (∀ spec s1 e, (knot X T n).getattr spec "loader" s = (s1, .error e) →
    slaInit (knot X T (n + 1)) spec .dfltAdapter s = (s1, .error e)) ∧
  (∀ spec s1 l, (knot X T n).getattr spec "loader" s = (s1, .ok l) →
    slaInit (knot X T (n + 1)) spec .dfltAdapter s = (s1, .ok (.sla spec l))) ∧
  (∀ (d : D S O) file kw, KwFree "file" kw →
    ioWrapperCall d T [file] kw s = ioWrapper d T file (.str (u "r")) [] kw s) ∧
  (∀ (d : D S O) file m rest kw, KwFree "file" kw →
    ioWrapperCall d T (file :: m :: rest) kw s = ioWrapper d T file m rest kw s) ∧
  (∀ sp r kw, KwFree "self" kw →
    (knot X T (n + 1)).call (.bound (.specPath sp r) "open") [] kw s =
      specOpen (knot X T n) T r (.str (u "r")) [] kw s) ∧
  (∀ sp r m kw, KwFree "self" kw → (knot X T (n + 1)).call (.bound (.specPath sp r) "open") [m] kw s =
      specOpen (knot X T n) T r m [] kw s) ∧
  (∀ r nm kw, KwFree "self" kw →
    (knot X T (n + 1)).call (.bound (.child r nm) "open") [] kw s =
      childOpen (knot X T n) T r nm (.str (u "r")) [] kw s) ∧
  (∀ r nm m kw, KwFree "self" kw → (knot X T (n + 1)).call (.bound (.child r nm) "open") [m] kw s =
      childOpen (knot X T n) T r nm m [] kw s) ∧
  (∀ sp r, (knot X T (n + 1)).call (.bound (.specPath sp r) "read_text") [] [] s =
      travReadText (knot X T n) X.cm (.specPath sp r) .none .none s) ∧
  (∀ r nm, (knot X T (n + 1)).call (.bound (.child r nm) "read_text") [] [] s =
      travReadText (knot X T n) X.cm (.child r nm) .none .none s) ∧
  (∀ ps, (knot X T (n + 1)).call (.bound (.orphan ps) "read_text") [] [] s =
      travReadText (knot X T n) X.cm (.orphan ps) .none .none s) ∧
  (∀ r nm e, (knot X T (n + 1)).call (.bound (.child r nm) "read_text") [] [("encoding", e)] s =
      travReadText (knot X T n) X.cm (.child r nm) e .none s) ∧
  (∀ (d : D S O) fuel anchor names enc,
    openTextCall d T fuel anchor names enc none s =
      openText d T fuel anchor names enc (.str (u "strict")) s ∧
    readTextCall d T fuel anchor names enc none s =
      readText d T fuel anchor names enc (.str (u "strict")) s) ∧
  (∀ (d : D S O) fuel anchor names s1 r, names.length ≤ 1 →
    getResource d T fuel anchor names s = (s1, .ok r) →
    openTextCall d T fuel anchor names none none s =
      callm d r "open" [.str (u "r")] [("encoding", .str (u "utf-8")), ("errors", .str (u "strict"))] s1 ∧
    readTextCall d T fuel anchor names none none s =
      callm d r "read_text" [] [("encoding", .str (u "utf-8")), ("errors", .str (u "strict"))] s1)

theorem defaultsRules_proven : DefaultsRules (S := S) (O := O) := by
  intro X T n s
  have hf : "file" ≠ "mode" := by decide
  have hs : "self" ≠ "mode" := by decide
  have K := knotOpenRules_proven (S := S) (O := O)
  refine ⟨fun spec s1 e h => ?_, fun spec s1 l h => ?_, fun d file kw hk => ?_,
    fun d file m rest kw hk => ?_, fun sp r kw hk => ?_, fun sp r m kw hk => ?_, fun r nm kw hk => ?_,
    fun r nm m kw hk => ?_, fun sp r => ?_, fun r nm => ?_, fun ps => ?_, fun r nm e => ?_,
    fun d fuel anchor names enc => ⟨rfl, rfl⟩, fun d fuel anchor names s1 r hl h => ?_⟩
  · simp [slaInit, knot, knotCall, h]
  · simp [slaInit, knot, knotCall, h]
  · simp [ioWrapperCall, callBound, bindXMode_one hf file hk]
  · simp [ioWrapperCall, callBound, bindXMode_two hf file m rest hk]
  · exact (K X T n sp r r r r [] kw kw kw s hk hk hk).1.1
  · exact (K X T n sp r r m m [] kw kw kw s hk hk hk).1.2.1
  · exact (K X T n r r nm r r [] kw kw kw s hk hk hk).2.1
  · exact (K X T n r r nm m m [] kw kw kw s hk hk hk).2.2.1
  · simp [knot, knotCall, knotCall1, knotTravDefault, bindParam]
  · simp [knot, knotCall, knotCall1, knotTravDefault, bindParam]
  · simp [knot, knotCall, knotCall1, knotTravDefault, bindParam]
  · simp [knot, knotCall, knotCall1, knotTravDefault, bindParam, List.lookup]
  · have hg : getEncodingArg (S := S) names none s = (s, .ok (.str (u "utf-8"))) := by
      simp [getEncodingArg, Nat.not_lt.mpr hl]
    simp [openTextCall, readTextCall, openText, readText, hg, h]

end PyLean.ImportSys.Rsrc

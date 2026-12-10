import PyLean.ImportSys.ResKnot

/-!
Properties of the `_adapters.py` / `abc.py` methods that only exist through attribute lookup and
method calls on the adapter classes, stated on the knot dispatcher (`ImportSys/ResKnot.lean`)
for every opaque-object behaviour `X`, external `T` and depth.
-/

namespace PyLean.ImportSys.Rsrc

open PyLean.ImportSys.CachePath

variable {S O : Type}

/-- `SpecLoaderAdapter.__getattr__(name)` (`_adapters.py:16-17`, `getattr(self.spec, name)`) as
attribute lookup reaches it: `spec` and `loader` are instance attributes set by `__init__`
(`:13-14`) and are found first, without calling `__getattr__`; every other name is delegated to
the spec, whose outcome (value or exception) is the result. Clauses: 1-2. the two instance
attributes; 3. any other name: the spec's lookup of that same name, in the same state. -/
def SlaGetattrRules : Prop :=
  ∀ (k : D S O) (X : OExt S O) (sp l : V O) (s : S),
  knotGetattr k X (.sla sp l) "spec" s = (s, .ok sp) ∧
  knotGetattr k X (.sla sp l) "loader" s = (s, .ok l) ∧
  (∀ a, a ≠ "spec" → a ≠ "loader" → knotGetattr k X (.sla sp l) a s = k.getattr sp a s)

theorem slaGetattrRules_proven : SlaGetattrRules (S := S) (O := O) := by
  intro k X sp l s
  refine ⟨rfl, rfl, fun a h1 h2 => ?_⟩
  simp [knotGetattr, h1, h2, slaGetattr]

/-- `TraversableResourcesLoader.get_resource_reader(name)` (`_adapters.py:28-29`,
`CompatibilityFiles(self.spec)._native()`), called as a bound method. Body: build the wrapper
(stores the spec, no user code), then `_native` (`:149-154`): the reader via `_reader` (its
exception propagates), `hasattr(reader, 'files')` (a non-`AttributeError` exception
propagates); true: the reader itself, false: the wrapper. Clauses: 1. the bound call with one
argument runs this body; 2. `name` is never used (any two names give the same run); 3-6. the
four outcomes above. -/
def TrlRules : Prop :=
  ∀ (k : D S O) (X : OExt S O) (T : Ext S O) (sp n : V O) (kw : List (String × V O)) (s : S),
  knotCall k X T (.bound (.trl sp) "get_resource_reader") [n] kw s = trlGetResourceReader k sp n s ∧
  (∀ n', trlGetResourceReader k sp n s = trlGetResourceReader k sp n' s) ∧
  (∀ s1 e, compatReader k sp s = (s1, .error e) → trlGetResourceReader k sp n s = (s1, .error e)) ∧
  (∀ s1 r s2 e, compatReader k sp s = (s1, .ok r) → hasattrD k r "files" s1 = (s2, .error e) →
    trlGetResourceReader k sp n s = (s2, .error e)) ∧
  (∀ s1 r s2, compatReader k sp s = (s1, .ok r) → hasattrD k r "files" s1 = (s2, .ok true) →
    trlGetResourceReader k sp n s = (s2, .ok r)) ∧
  (∀ s1 r s2, compatReader k sp s = (s1, .ok r) → hasattrD k r "files" s1 = (s2, .ok false) →
    trlGetResourceReader k sp n s = (s2, .ok (.compat sp)))

theorem trlRules_proven : TrlRules (S := S) (O := O) := by
  intro k X T sp n kw s
  refine ⟨rfl, fun _ => rfl, fun s1 e h => ?_, fun s1 r s2 e h h2 => ?_, fun s1 r s2 h h2 => ?_,
    fun s1 r s2 h h2 => ?_⟩
  · simp [trlGetResourceReader, compatNative, h]
  · simp [trlGetResourceReader, compatNative, h, h2]
  · simp [trlGetResourceReader, compatNative, h, h2]
  · simp [trlGetResourceReader, compatNative, h, h2]

/-- `Traversable.__truediv__(child)` (`abc.py:139-143`, `self.joinpath(child)`): `joinpath` is
looked up on `self` (its exception propagates) and called with exactly `child`. On the knot's
`ChildPath` (which inherits `__truediv__`), `p / c` is `OrphanPath(p.name, c)` through
`ChildPath.joinpath` (`_adapters.py:100-101`), and on an `OrphanPath` it appends `c`
(`:131-132`). Clauses: 1-2. the lookup raising / succeeding; 3-4. the two knot instances. -/
def TruedivRules : Prop :=
  ∀ (d : D S O) (self c : V O) (s : S),
  (∀ s1 e, d.getattr self "joinpath" s = (s1, .error e) → travTruediv d self c s = (s1, .error e)) ∧
  (∀ s1 f, d.getattr self "joinpath" s = (s1, .ok f) → travTruediv d self c s = d.call f [c] [] s1) ∧
  (∀ (X : OExt S O) (T : Ext S O) (n : Nat) (r nm : V O),
    travTruediv (knot X T (n + 1)) (.child r nm) c s = (s, .ok (.orphan [nm, c]))) ∧
  (∀ (X : OExt S O) (T : Ext S O) (n : Nat) (ps : List (V O)),
    travTruediv (knot X T (n + 1)) (.orphan ps) c s = orphanInit (ps ++ [c]) s)

theorem truedivRules_proven : TruedivRules (S := S) (O := O) := by
  intro d self c s
  refine ⟨fun s1 e h => ?_, fun s1 f h => ?_, fun X T n r nm => ?_, fun X T n ps => ?_⟩
  · simp [travTruediv, callm, h]
  · simp [travTruediv, callm, h]
  · simp [travTruediv, callm, knot, knotGetattr, travMethods, knotCall, knotCall1, childJoinpath]
  · simp [travTruediv, callm, knot, knotGetattr, travMethods, knotCall, knotCall1, orphanJoinpath]

end PyLean.ImportSys.Rsrc

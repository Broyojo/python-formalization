import PyLean.ImportSys.ResKnot

/-!
Properties of the `_adapters.py` / `abc.py` methods that only exist through attribute lookup and
method calls on the adapter classes, stated on the knot dispatcher (`ImportSys/ResKnot.lean`)
for every opaque-object behaviour `X`, external `T` and depth.
-/

namespace PyLean.ImportSys.Rsrc

open PyLean.ImportSys.CachePath

variable {S O : Type}

/-- Attribute lookup on `SpecLoaderAdapter` (`_adapters.py:7-17`) and `CompatibilityFiles`
(`:40-160`) instances: `PyObject_GenericGetAttr` first, `__getattr__` only when it raises
`AttributeError` (`slot_tp_getattr_hook`). Branches of the lookup, each with its clause:
`SpecLoaderAdapter`:
1. `__class__` (a data descriptor of `object`): the class itself, the spec not consulted;
2. `spec`, `loader`: the instance `__dict__` entries `__init__` stored;
3. any other name found on the class (`__init__`, `__getattr__`, `__dict__`, `__doc__`,
   `__repr__`, ... : `objectAttrs`): that class attribute, the spec not consulted, nothing run;
4. any other name: `__getattr__(name)` (`:16-17`), `getattr(self.spec, name)`, whose outcome
   (value or exception) is the result.
`CompatibilityFiles`:
5. `__class__`: the class; `spec`: the instance attribute; a class attribute: itself;
6. `_reader` (a property, `:144-147`): its getter's outcome; when the getter raises
   `AttributeError`, `__getattr__('_reader')`, which reads `self._reader` again;
7. any other name: `__getattr__(attr)` (`:156-157`), `getattr(self._reader, attr)`. -/
def AdapterLookupRules : Prop :=
  ∀ (k : D S O) (X : OExt S O) (sp l : V O) (s : S),
  knotGetattr k X (.sla sp l) "__class__" s = (s, .ok (.cls "SpecLoaderAdapter")) ∧
  knotGetattr k X (.sla sp l) "spec" s = (s, .ok sp) ∧
  knotGetattr k X (.sla sp l) "loader" s = (s, .ok l) ∧
  (∀ a, a ∈ objectAttrs → knotGetattr k X (.sla sp l) a s = (s, .ok (.clsAttr (.sla sp l) a))) ∧
  knotGetattr k X (.sla sp l) "__init__" s = (s, .ok (.clsAttr (.sla sp l) "__init__")) ∧
  knotGetattr k X (.sla sp l) "__dict__" s = (s, .ok (.clsAttr (.sla sp l) "__dict__")) ∧
  (∀ a, a ≠ "__class__" → a ≠ "spec" → a ≠ "loader" → a ∉ objectAttrs →
    knotGetattr k X (.sla sp l) a s = k.getattr sp a s) ∧
  knotGetattr k X (.sla sp l) "__name__" s = k.getattr sp "__name__" s ∧
  knotGetattr k X (.compat sp) "__class__" s = (s, .ok (.cls "CompatibilityFiles")) ∧
  knotGetattr k X (.compat sp) "spec" s = (s, .ok sp) ∧
  (∀ a, a ∈ compatClassAttrs → knotGetattr k X (.compat sp) a s = (s, .ok (.clsAttr (.compat sp) a))) ∧
  (∀ s1 v, compatReader k sp s = (s1, .ok v) → knotGetattr k X (.compat sp) "_reader" s = (s1, .ok v)) ∧
  (∀ s1 e, compatReader k sp s = (s1, .error e) → e.isA "AttributeError" = false →
    knotGetattr k X (.compat sp) "_reader" s = (s1, .error e)) ∧
  (∀ s1 e, compatReader k sp s = (s1, .error e) → e.isA "AttributeError" = true →
    knotGetattr k X (.compat sp) "_reader" s = compatGetattr k sp "_reader" s1) ∧
  (∀ a, a ≠ "__class__" → a ≠ "_reader" → a ≠ "spec" → a ≠ "files" → a ≠ "_native" →
    a ∉ compatClassAttrs → knotGetattr k X (.compat sp) a s = compatGetattr k sp a s)

theorem adapterLookupRules_proven : AdapterLookupRules (S := S) (O := O) := by
  intro k X sp l s
  have hc : "__class__" ∉ objectAttrs := by decide
  have hs : "spec" ∉ objectAttrs := by decide
  have hl : "loader" ∉ objectAttrs := by decide
  refine ⟨rfl, rfl, rfl, fun a ha => ?_, rfl, rfl, fun a h1 h2 h3 h4 => ?_, ?_, rfl, rfl,
    fun a ha => ?_, fun s1 v h => ?_, fun s1 e h he => ?_, fun s1 e h he => ?_,
    fun a h1 h2 h3 h4 h5 h6 => ?_⟩
  · have h1 : a ≠ "__class__" := fun h => hc (h ▸ ha)
    have h2 : a ≠ "spec" := fun h => hs (h ▸ ha)
    have h3 : a ≠ "loader" := fun h => hl (h ▸ ha)
    simp [knotGetattr, h1, h2, h3, ha]
  · simp [knotGetattr, h1, h2, h3, h4, slaGetattr]
  · have : "__name__" ∉ objectAttrs := by decide
    simp [knotGetattr, this, slaGetattr]
  · have h1 : a ≠ "__class__" := fun h => by subst h; revert ha; decide
    have h2 : a ≠ "_reader" := fun h => by subst h; revert ha; decide
    have h3 : a ≠ "spec" := fun h => by subst h; revert ha; decide
    have h4 : a ≠ "files" := fun h => by subst h; revert ha; decide
    have h5 : a ≠ "_native" := fun h => by subst h; revert ha; decide
    simp [knotGetattr, h1, h2, h3, h4, h5, ha]
  · simp [knotGetattr, catchC, h]
  · simp [knotGetattr, catchC, h, he]
  · simp [knotGetattr, catchC, h, he]
  · simp [knotGetattr, h1, h2, h3, h4, h5, h6]

/-- `TraversableResourcesLoader.get_resource_reader(name)` (`_adapters.py:28-29`,
`CompatibilityFiles(self.spec)._native()`), called as a bound method. Body: build the wrapper
(stores the spec, no user code), then `_native` (`:149-154`): `self._reader` (its exception
propagates), `hasattr(reader, 'files')` (a non-`AttributeError` exception propagates); true: the
reader itself, false: the wrapper. Clauses: 1. the bound call with one positional argument and
no keyword runs this body (the binding of other calls: `GrrBindRules`); 2. `name` is never used;
3-6. the four outcomes above. -/
def TrlRules : Prop :=
  ∀ (k : D S O) (X : OExt S O) (T : Ext S O) (sp n : V O) (s : S),
  knotCall k X T (.bound (.trl sp) "get_resource_reader") [n] [] s = trlGetResourceReader k sp n s ∧
  (∀ n', trlGetResourceReader k sp n s = trlGetResourceReader k sp n' s) ∧
  (∀ s1 e, k.getattr (.compat sp) "_reader" s = (s1, .error e) →
    trlGetResourceReader k sp n s = (s1, .error e)) ∧
  (∀ s1 r s2 e, k.getattr (.compat sp) "_reader" s = (s1, .ok r) →
    hasattrD k r "files" s1 = (s2, .error e) → trlGetResourceReader k sp n s = (s2, .error e)) ∧
  (∀ s1 r s2, k.getattr (.compat sp) "_reader" s = (s1, .ok r) →
    hasattrD k r "files" s1 = (s2, .ok true) → trlGetResourceReader k sp n s = (s2, .ok r)) ∧
  (∀ s1 r s2, k.getattr (.compat sp) "_reader" s = (s1, .ok r) →
    hasattrD k r "files" s1 = (s2, .ok false) → trlGetResourceReader k sp n s = (s2, .ok (.compat sp)))

theorem trlRules_proven : TrlRules (S := S) (O := O) := by
  intro k X T sp n s
  refine ⟨?_, fun _ => rfl, fun s1 e h => ?_, fun s1 r s2 e h h2 => ?_, fun s1 r s2 h h2 => ?_,
    fun s1 r s2 h h2 => ?_⟩
  · simp [knotCall, knotCall1, callBound, bindArgs, sigGRR, kwLoop]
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

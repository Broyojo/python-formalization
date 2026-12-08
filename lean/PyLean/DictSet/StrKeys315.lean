import PyLean.DictSet.Readers315

/-!
`_PyDict_HasOnlyStringKeys` (CPython 3.15.2, `Objects/dictobject.c:1797-1810`), behind
`PyArg_ValidateKeywordArguments` ("keywords must be strings"), so behind `types.SimpleNamespace(mapping)`
and `dict_update_common`'s keyword dict.
-/

namespace PyLean.DictSet

open PyLean

variable {K V : Type}

/-- On a table whose keys are not of the general kind (a unicode or split table), every key a walk
of a well-formed dict reports is an exact `str`. -/
theorem dictItems_str [DecidableEq K] {hf : K → Int} {eqv : K → K → Bool} {isStr : K → Bool}
    (d : PyDict K V) (hd : DictInv hf eqv isStr d ∨ SplitInv hf eqv isStr d)
    (hk : d.body.kind ≠ .general) : ∀ x ∈ dictItems d, isStr x.1 = true := by
  intro x hx
  rcases hd with hd | ⟨k, v, hb, w⟩
  · obtain ⟨k, hb, wk, _⟩ := hd.wf
    have hk' : k.kind ≠ .general := by simpa [Body.kind, hb] using hk
    rw [dictItems_spec d k hb] at hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    obtain ⟨ix, hix⟩ := (mem_live k e).mp he
    exact wk.strs ix e hk' hix
  · have hk' : k.kind ≠ .general := by simpa [Body.kind, hb] using hk
    rw [dictItems_split d k v hb w] at hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    obtain ⟨ix, e0, x, _, h1, _, rfl⟩ := mem_live_slot he
    exact w.core.strs ix e0 hk' h1

/-- `_PyDict_HasOnlyStringKeys`, for every key type in which an exact `str` passes `PyUnicode_Check`
(a type invariant) and every well-formed dict, combined or split: the answer is whether every key of
the dict is a `str` or an instance of a subclass of it. The shortcut for a table that is not of the
general kind (:1803-1805) gives the same answer as the walk, and a general table that once held a
non-`str` key but no longer does answers 1. Source: `PyArg_ValidateKeywordArguments`
(`Doc/c-api/arg.rst`: "Ensure that the keys in the keywords argument dictionary are strings");
checked on 3.15.2: `types.SimpleNamespace({1: 2})` raises `TypeError: keywords must be strings`,
`SimpleNamespace({S('a'): 1})` for `class S(str)` does not, nor does a dict that held `1` and then
lost it (`d = {1: 0, 'a': 1}; del d[1]`), nor an instance `__dict__`. -/
def HasOnlyStringKeysSpec : Prop :=
  ∀ (K V : Type) [DecidableEq K] (KO : KeyOps K) (hf : K → Int) (eqv : K → K → Bool)
    (d : PyDict K V), (∀ k, KO.isStr k = true → KO.isStrLike k = true) →
    (DictInv hf eqv KO.isStr d ∨ SplitInv hf eqv KO.isStr d) →
    dictHasOnlyStringKeys KO d = (dictAssoc d).all (fun p => KO.isStrLike p.1)

theorem hasOnlyStringKeysSpec_proven : HasOnlyStringKeysSpec := by
  intro K V _ KO hf eqv d hsl hd
  have hall : (dictItems d).all (fun e => KO.isStrLike e.1) =
      (dictAssoc d).all (fun p => KO.isStrLike p.1) := by
    rw [← items_assoc d hd, List.all_map]
    rfl
  simp only [dictHasOnlyStringKeys]
  by_cases hk : d.body.kind = .general
  · simp [hk, hall]
  · have hs := dictItems_str d hd hk
    have ht : (dictItems d).all (fun e => KO.isStrLike e.1) = true :=
      List.all_eq_true.mpr fun x hx => hsl _ (hs x hx)
    rw [← hall, ht]
    simp [hk]

end PyLean.DictSet

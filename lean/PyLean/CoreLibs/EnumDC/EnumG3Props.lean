import PyLean.CoreLibs.EnumDC.EnumG3
import PyLean.CoreLibs.EnumDC.EnumTypeG2Props

/-!
Whole-body theorems for `EnumG3.lean`.
-/

namespace PyLean.CoreLibs.EnumDC

open PyLean

variable {σ C O : Type} [DecidableEq C]

/-! ### `EnumType.__prepare__` -/

/-- No two `_` in a row in `'_generate_next_value_'`. -/
theorem gnvKey_no_uu : ∀ i : Nat, ¬ (gnvKey[i + 1]? = some '_' ∧ gnvKey[i + 2]? = some '_') := by
  intro i
  by_cases h : i < 21
  · revert i; decide
  · intro ⟨h1, _⟩
    have : gnvKey.length ≤ i + 1 := by simp [gnvKey]; omega
    rw [List.getElem?_eq_none this] at h1
    cases h1

/-- `_is_private(cls_name, '_generate_next_value_')` is false for every class name: the pattern `'_' + cls_name + '__'`
ends in two `_`, which the key never has in a row. -/
theorem isPrivate_gnvKey (c : Name) : isPrivate c gnvKey = false := by
  have hp : (['_'] ++ c ++ ['_', '_']).isPrefixOf gnvKey = false := by
    cases hq : (['_'] ++ c ++ ['_', '_']).isPrefixOf gnvKey
    · rfl
    · exfalso
      obtain ⟨t, ht⟩ := List.isPrefixOf_iff_prefix.1 hq
      apply gnvKey_no_uu c.length
      rw [← ht]
      constructor
      · rw [List.getElem?_append_left (by simp), List.append_assoc, List.getElem?_append_right (by simp)]
        simp
      · rw [List.getElem?_append_left (by simp), List.append_assoc, List.getElem?_append_right (by simp)]
        simp
  unfold isPrivate
  simp only [hp, Bool.and_false, Bool.false_and]

theorem prepareSetGnv_route (asSM : O → Option O) (cls : Name) (v : O) :
    (EnumDictO.init cls : EnumDictO O).setGnv asSM v =
      .ok { items := [(gnvKey, v)], memberNames := [], lastValues := [], ignore := [], autoCalled := false,
            clsName := some cls, gen := some ((asSM v).getD v) } := by
  have h1 : isSunder gnvKey = true := by decide
  have h2 : sunderReserved gnvKey = false := by decide
  simp only [EnumDictO.setGnv, EnumDictO.init, isPrivate_gnvKey, h1, h2, Bool.false_eq_true, ↓reduceIte,
    beq_self_eq_true, nsStore, List.any_nil, List.nil_append]

/-- `EnumType.__prepare__(cls, bases)`, every outcome, for every class graph, every `repr`, every attribute lookup and
every state, the class name a `str`: `_check_for_existing_members_(cls, bases)` runs first and its exception goes out;
then `_get_mixins_(cls, bases)`, whose exception goes out; when `first_enum` is `None` (the global `Enum` while enum.py
defines `Enum`) the result is a fresh `EnumDict` (no items, `_member_names` `{}`, `_last_values` and `_ignore` `[]`,
`_auto_called` false, `_cls_name` the class name, no `_generate_next_value`); otherwise `getattr(first_enum,
'_generate_next_value_')` runs: its value `v`, or `None` when it raised an `AttributeError` (or subclass), is the one
item `'_generate_next_value_': v` of that `EnumDict`, whose `_generate_next_value` is `v.__func__` when `v` is a
`staticmethod` and `v` otherwise; any other exception of the lookup goes out. The state is the one the last step left.
-/
def PrepareExact : Prop :=
  ∀ (g : CG C O) (clsRepr : C → PyS σ (List Char)) (setRepr : List C → PyS σ (List Char)) (objectC enumC : C)
    (P : PrepEnv σ C O) (cls : Name) (bases : List C) (s : σ),
    (∀ e s1, checkExisting g clsRepr cls bases s = .error e s1 →
      enumPrepareG g clsRepr setRepr objectC enumC P cls bases s = .error e s1) ∧
    ∀ s1, checkExisting g clsRepr cls bases s = .ok () s1 →
    (∀ e s2, getMixins g setRepr objectC enumC cls bases s1 = .error e s2 →
      enumPrepareG g clsRepr setRepr objectC enumC P cls bases s = .error e s2) ∧
    ∀ mt first s2, getMixins g setRepr objectC enumC cls bases s1 = .ok (mt, first) s2 →
    (P.isNoneC first = true → enumPrepareG g clsRepr setRepr objectC enumC P cls bases s =
      .ok { items := [], memberNames := [], lastValues := [], ignore := [], autoCalled := false,
            clsName := some cls, gen := none } s2) ∧
    (P.isNoneC first = false →
      (∀ v s3, P.getattrC first gnvKey s2 = .ok v s3 →
        enumPrepareG g clsRepr setRepr objectC enumC P cls bases s =
          .ok { items := [(gnvKey, v)], memberNames := [], lastValues := [], ignore := [], autoCalled := false,
                clsName := some cls, gen := some ((P.asSM v).getD v) } s3) ∧
      (∀ e s3, P.getattrC first gnvKey s2 = .error e s3 → excIs P.excParent e "AttributeError" = true →
        enumPrepareG g clsRepr setRepr objectC enumC P cls bases s =
          .ok { items := [(gnvKey, P.noneO)], memberNames := [], lastValues := [], ignore := [],
                autoCalled := false, clsName := some cls, gen := some ((P.asSM P.noneO).getD P.noneO) } s3) ∧
      (∀ e s3, P.getattrC first gnvKey s2 = .error e s3 → excIs P.excParent e "AttributeError" = false →
        enumPrepareG g clsRepr setRepr objectC enumC P cls bases s = .error e s3))

theorem prepareExact_proven : @PrepareExact σ C O _ := by
  intro g clsRepr setRepr objectC enumC P cls bases s
  refine ⟨fun e s1 h => ?_, fun s1 h1 => ⟨fun e s2 h => ?_, fun mt first s2 h2 => ⟨fun hn => ?_, fun hn =>
    ⟨fun v s3 h3 => ?_, fun e s3 h3 he => ?_, fun e s3 h3 he => ?_⟩⟩⟩⟩
  · simp only [enumPrepareG, bind_apply, h]
  · simp only [enumPrepareG, bind_apply, h1, h]
  · simp only [enumPrepareG, bind_apply, h1, h2, hn, ↓reduceIte, pure_apply]; rfl
  · simp only [enumPrepareG, bind_apply, h1, h2, hn, Bool.false_eq_true, ↓reduceIte, getattrDefault, h3,
      prepareSetGnv_route, liftPy, pure_apply]
  · simp only [enumPrepareG, bind_apply, h1, h2, hn, Bool.false_eq_true, ↓reduceIte, getattrDefault, h3, he,
      prepareSetGnv_route, liftPy, pure_apply]
  · simp only [enumPrepareG, bind_apply, h1, h2, hn, Bool.false_eq_true, ↓reduceIte, getattrDefault, h3, he]

def PrepareExactAll : Prop := ∀ (σ C O : Type) [DecidableEq C], @PrepareExact σ C O _
theorem prepareExactAll_proven : PrepareExactAll := fun σ C O _ => @prepareExact_proven σ C O _

end PyLean.CoreLibs.EnumDC

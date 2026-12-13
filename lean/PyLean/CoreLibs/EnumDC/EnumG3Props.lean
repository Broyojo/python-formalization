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

/-! ### `dict.update`, `sys.modules[...]` and the export line -/

variable {M D : Type}

/-- The export line `sys.modules[cls.__module__].__dict__.update(cls.__members__)` (Lib/enum.py:1753, :943), every
outcome, for every attribute lookup, `sys.modules`, `__dict__`, mapping protocol and state: `cls.__module__` runs first;
an exact `str` names an entry of `sys.modules` (a missing one is `KeyError` with the name's `repr`), any other key is
looked up by its own `__hash__`/`__eq__`; then `.__dict__` of the entry, then `cls.__members__`, each exception going out
with the state it left. `dict.update` of an exact dict stores its items in order into the module's dict, each key
keeping its place when already there and going last otherwise; of another object it looks up `keys` (exception out),
then without it merges pairs (`dict_merge_from_seq2`), and with it collects `keys()` (exception out) and then, key by
key, reads `arg[key]` (exception out, the items stored so far kept) and stores it. -/
def ExportExact : Prop :=
  ∀ (X : ConvEnv σ C O M D) (s : σ),
    (∀ d arg src, X.asDict arg = some src → dictUpdate X d arg s =
      .ok () (X.nsSet d ((X.nsGet s src).foldl (fun acc p => nsStore acc p.1 p.2) (X.nsGet s d)) s)) ∧
    (∀ d arg, X.asDict arg = none →
      (∀ e s1, X.hasKeys arg s = .error e s1 → dictUpdate X d arg s = .error e s1) ∧
      (∀ s1, X.hasKeys arg s = .ok false s1 → dictUpdate X d arg s = X.mergeSeq2 d arg s1) ∧
      (∀ s1, X.hasKeys arg s = .ok true s1 →
        (∀ e s2, X.keysList arg s1 = .error e s2 → dictUpdate X d arg s = .error e s2) ∧
        (∀ ks s2, X.keysList arg s1 = .ok ks s2 → dictUpdate X d arg s = updLoop X d arg ks s2))) ∧
    (∀ d arg, updLoop X d arg [] s = .ok () s) ∧
    (∀ d arg k ks, updLoop X d arg (k :: ks) s = andThen (X.getitem arg k s)
      (fun v s1 => updLoop X d arg ks (X.nsSet d (nsStore (X.nsGet s1 d) k v) s1))) ∧
    (∀ key n m, X.asStr key = some n → (X.modules s).lookup n = some m → sysModulesGet X key s = .ok m s) ∧
    (∀ key n, X.asStr key = some n → (X.modules s).lookup n = none →
      sysModulesGet X key s = .error (.keyError (String.ofList (strRepr n))) s) ∧
    (∀ key, X.asStr key = none → sysModulesGet X key s = X.lookupOther key s) ∧
    (∀ cls,
      (∀ e s1, X.getattrC cls "__module__".toList s = .error e s1 → exportMembers X cls s = .error e s1) ∧
      ∀ mo s1, X.getattrC cls "__module__".toList s = .ok mo s1 →
      (∀ e s2, sysModulesGet X mo s1 = .error e s2 → exportMembers X cls s = .error e s2) ∧
      ∀ m s2, sysModulesGet X mo s1 = .ok m s2 →
      (∀ e s3, X.dictOf m s2 = .error e s3 → exportMembers X cls s = .error e s3) ∧
      ∀ d s3, X.dictOf m s2 = .ok d s3 →
      (∀ e s4, X.getattrC cls "__members__".toList s3 = .error e s4 → exportMembers X cls s = .error e s4) ∧
      ∀ mem s4, X.getattrC cls "__members__".toList s3 = .ok mem s4 → exportMembers X cls s = dictUpdate X d mem s4)

theorem exportExact_proven : @ExportExact σ C O M D := by
  intro X s
  refine ⟨fun d arg src h => ?_, fun d arg h => ⟨fun e s1 h1 => ?_, fun s1 h1 => ?_, fun s1 h1 =>
    ⟨fun e s2 h2 => ?_, fun ks s2 h2 => ?_⟩⟩, fun _ _ => rfl, fun d arg k ks => ?_, fun key n m h1 h2 => ?_,
    fun key n h1 h2 => ?_, fun key h1 => ?_, fun cls => ⟨fun e s1 h1 => ?_, fun mo s1 h1 => ⟨fun e s2 h2 => ?_,
    fun m s2 h2 => ⟨fun e s3 h3 => ?_, fun d s3 h3 => ⟨fun e s4 h4 => ?_, fun mem s4 h4 => ?_⟩⟩⟩⟩⟩
  · simp only [dictUpdate, h, modify_apply]
  · simp only [dictUpdate, h, bind_apply, h1]
  · simp only [dictUpdate, h, bind_apply, h1, Bool.false_eq_true, ↓reduceIte]
  · simp only [dictUpdate, h, bind_apply, h1, ↓reduceIte, h2]
  · simp only [dictUpdate, h, bind_apply, h1, ↓reduceIte, h2]
  · simp only [updLoop, bind_apply, andThen, storeIn, modify_apply]
  · simp only [sysModulesGet, h1, bind_apply, get_apply, h2, pure_apply]
  · simp only [sysModulesGet, h1, bind_apply, get_apply, h2, throw_apply]
  · simp only [sysModulesGet, h1]
  · simp only [exportMembers, bind_apply, h1]
  · simp only [exportMembers, bind_apply, h1, h2]
  · simp only [exportMembers, bind_apply, h1, h2, h3]
  · simp only [exportMembers, bind_apply, h1, h2, h3, h4]
  · simp only [exportMembers, bind_apply, h1, h2, h3, h4]

/-! ### `global_enum` -/

/-- `global_enum(cls, update_str)`, every outcome, for every class `cls`, every `__mro__` in every state, every
`__setattr__`/attribute lookup, `sys.modules`, `update_str` and state: `cls.__repr__` is assigned `global_flag_repr`
when `Flag` is in `cls.__mro__` and `global_enum_repr` otherwise (the assignment's exception goes out); then, with the
`__mro__` as that left it, a class that is not a `ReprEnum` gets `cls.__str__ = global_str`; a `ReprEnum` gets it only
when `update_str` is true (the default `False` runs no code; a given `update_str` has its truth tested, exception out);
then the export line (`ExportExact`); the result is `cls` itself, with the state the export left. -/
def GlobalEnumExact : Prop :=
  @ExportExact σ C O M D ∧
  ∀ (X : ConvEnv σ C O M D) (cls : C) (updateStr : Option O) (s : σ),
    (∀ e s1, X.setattrC cls "__repr__".toList (if X.flagC ∈ X.mro s cls then X.gFlagRepr else X.gEnumRepr) s =
      .error e s1 → globalEnum X cls updateStr s = .error e s1) ∧
    ∀ s1, X.setattrC cls "__repr__".toList (if X.flagC ∈ X.mro s cls then X.gFlagRepr else X.gEnumRepr) s =
      .ok () s1 →
    (X.reprEnumC ∉ X.mro s1 cls → globalEnum X cls updateStr s =
      andThen (X.setattrC cls "__str__".toList X.gStr s1) (fun _ s2 =>
        andThen (exportMembers X cls s2) (fun _ s3 => .ok cls s3))) ∧
    (X.reprEnumC ∈ X.mro s1 cls → updateStr = none → globalEnum X cls updateStr s =
      andThen (exportMembers X cls s1) (fun _ s3 => .ok cls s3)) ∧
    (∀ o, X.reprEnumC ∈ X.mro s1 cls → updateStr = some o →
      (∀ e s2, X.truth o s1 = .error e s2 → globalEnum X cls updateStr s = .error e s2) ∧
      (∀ s2, X.truth o s1 = .ok false s2 → globalEnum X cls updateStr s =
        andThen (exportMembers X cls s2) (fun _ s3 => .ok cls s3)) ∧
      (∀ s2, X.truth o s1 = .ok true s2 → globalEnum X cls updateStr s =
        andThen (X.setattrC cls "__str__".toList X.gStr s2) (fun _ s3 =>
          andThen (exportMembers X cls s3) (fun _ s4 => .ok cls s4))))

theorem globalEnumExact_proven : @GlobalEnumExact σ C O _ M D := by
  refine ⟨exportExact_proven, fun X cls updateStr s => ?_⟩
  refine ⟨fun e s1 h => ?_, fun s1 h1 => ⟨fun hn => ?_, fun hn hu => ?_, fun o hn hu =>
    ⟨fun e s2 h2 => ?_, fun s2 h2 => ?_, fun s2 h2 => ?_⟩⟩⟩
  · simp only [globalEnum, strTest, strAssign, bind_apply, get_apply, h]
  · simp only [globalEnum, strTest, strAssign, bind_apply, get_apply, h1, hn, not_false_eq_true, ↓reduceIte, pure_apply,
      andThen]
  · simp only [globalEnum, strTest, strAssign, bind_apply, get_apply, h1, hn, not_true_eq_false, ↓reduceIte, hu, pure_apply,
      Bool.false_eq_true, andThen]
  · simp only [globalEnum, strTest, strAssign, bind_apply, get_apply, h1, hn, not_true_eq_false, ↓reduceIte, hu, h2]
  · simp only [globalEnum, strTest, strAssign, bind_apply, get_apply, h1, hn, not_true_eq_false, ↓reduceIte, hu, h2,
      Bool.false_eq_true, pure_apply, andThen]
  · simp only [globalEnum, strTest, strAssign, bind_apply, get_apply, h1, hn, not_true_eq_false, ↓reduceIte, hu, h2, andThen]
    cases X.setattrC cls "__str__".toList X.gStr s2 with
    | error e s3 => rfl
    | ok u s3 => cases exportMembers X cls s3 <;> rfl

def GlobalEnumExactAll : Prop := ∀ (σ C O M D : Type) [DecidableEq C], @GlobalEnumExact σ C O _ M D
theorem globalEnumExactAll_proven : GlobalEnumExactAll := fun σ C O M D _ => @globalEnumExact_proven σ C O _ M D

end PyLean.CoreLibs.EnumDC

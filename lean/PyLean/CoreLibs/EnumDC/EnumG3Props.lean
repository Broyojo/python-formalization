import PyLean.CoreLibs.EnumDC.EnumG3
import PyLean.CoreLibs.EnumDC.EnumTypeG2Props
import PyLean.ListSort.FallibleSort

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

/-! ### `_convert_` and `_old_convert_` -/

theorem filterLoop_fuel (X : ConvEnv σ C O M D) (d : D) (filt : O) (n0 : Nat) :
    ∀ (fuel fuel' i : Nat) (acc : List (Name × O)) (s : σ), n0 - i < fuel → n0 - i < fuel' →
      filterLoop X d filt n0 fuel i acc s = filterLoop X d filt n0 fuel' i acc s := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ h; omega
  | succ f ih =>
    intro fuel' i acc s h1 h2
    cases fuel' with
    | zero => omega
    | succ f' =>
      simp only [filterLoop]
      by_cases hlen : (X.nsGet s d).length = n0
      · simp only [hlen, ne_eq, not_true_eq_false, ↓reduceIte]
        cases hget : (X.nsGet s d)[i]? with
        | none => rfl
        | some kv =>
          obtain ⟨k, v⟩ := kv
          obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.1 hget
          simp only [bind_apply]
          cases X.call filt [X.ofStr k] s with
          | error e s1 => rfl
          | ok r s1 =>
            simp only
            cases X.truth r s1 with
            | error e s2 => rfl
            | ok b s2 => exact ih f' (i + 1) _ s2 (by omega) (by omega)
      · simp only [hlen, ne_eq, not_false_eq_true, ↓reduceIte]

/-- The members of `_convert_` and `_old_convert_` (Lib/enum.py:918-935, :2179-2196), every outcome, for every
`sys.modules`, `__dict__`, `source`, filter, comparison and state:

* `sys.modules[module]` (an exact `str` by its text, `KeyError` when missing; `ExportExact`) then its `__dict__` run
  first, each exception going out; `source` (when given) has its truth tested, and a true one gives `source.__dict__`
  (exception out) as the dict to scan, otherwise the module's dict is scanned;
* the scan, from position 0 with the size `n0` the dict had then: at each step a size other than `n0` is the
  `RuntimeError` "dictionary changed size during iteration" (also at the step that would end); otherwise no item at the
  position ends the scan with the items kept so far, and an item `(k, v)` (as the dict holds it now) has `filter(k)`
  called and its truth tested, exceptions out, and is kept when true; the fuel `n0 + 1` never runs out (the result is
  the same for any fuel above `n0 - i`);
* the sort: when `members.sort(key=lambda t: (t[1], t[0]))` (`list.sort` with the tuple comparison: values compared for
  equality first, then names for equal values, otherwise values with `<`) ends without exception its result is
  the members; a `TypeError` (or subclass) gives `members.sort(key=lambda t: t[0])` of the list as the failed sort left
  it, by name; any other exception goes out. When no comparison raises, the result is `list.sort`'s (`listSortKey`) for
  that order; when every equality test raises a `TypeError` and there are two members or more, the result is the
  members sorted by name. -/
def ConvertMembersExact : Prop :=
  ∀ (X : ConvEnv σ C O M D),
    (∀ d filt n0 fuel i acc s, (X.nsGet s d).length ≠ n0 →
      filterLoop X d filt n0 (fuel + 1) i acc s = .error sizeChanged s) ∧
    (∀ d filt n0 fuel i acc s, (X.nsGet s d).length = n0 → (X.nsGet s d)[i]? = none →
      filterLoop X d filt n0 (fuel + 1) i acc s = .ok acc s) ∧
    (∀ d filt n0 fuel i acc s k v, (X.nsGet s d).length = n0 → (X.nsGet s d)[i]? = some (k, v) →
      filterLoop X d filt n0 (fuel + 1) i acc s = andThen (X.call filt [X.ofStr k] s) (fun r s1 =>
        andThen (X.truth r s1) (fun b s2 =>
          filterLoop X d filt n0 fuel (i + 1) (if b then acc ++ [(k, v)] else acc) s2))) ∧
    (∀ d filt n0 fuel fuel' i acc s, n0 - i < fuel → n0 - i < fuel' →
      filterLoop X d filt n0 fuel i acc s = filterLoop X d filt n0 fuel' i acc s) ∧
    (∀ d filt s, filterMembers X d filt s =
      filterLoop X d filt (X.nsGet s d).length ((X.nsGet s d).length + 1) 0 [] s) ∧
    (∀ members r, ListSort.listSortKeyImplF (convTupLt X) (fun t u => (.ok (t.2, t.1), u)) members false = (r, none) →
      sortMembers X members = .ok r) ∧
    (∀ members r e, ListSort.listSortKeyImplF (convTupLt X) (fun t u => (.ok (t.2, t.1), u)) members false =
      (r, some e) → excIs X.excParent e "TypeError" = true →
      sortMembers X members = .ok (ListSort.listSortKey (fun t => t.1) strLt r false)) ∧
    (∀ members r e, ListSort.listSortKeyImplF (convTupLt X) (fun t u => (.ok (t.2, t.1), u)) members false =
      (r, some e) → excIs X.excParent e "TypeError" = false → sortMembers X members = .error e) ∧
    (∀ (fe fl : O → O → Bool) members, (∀ a b, X.eqB a b = .ok (fe a b)) → (∀ a b, X.ltB a b = .ok (fl a b)) →
      sortMembers X members = .ok (ListSort.listSortKey (fun t => (t.2, t.1))
        (fun p q => if fe p.1 q.1 then strLt p.2 q.2 else fl p.1 q.1) members false)) ∧
    (∀ e members, (∀ a b, X.eqB a b = .error e) → excIs X.excParent e "TypeError" = true → 2 ≤ members.length →
      sortMembers X members = .ok (ListSort.listSortKey (fun t => t.1) strLt members false)) ∧
    (∀ module filt source s,
      let fin := fun (mg src : D) (s' : σ) => andThen (filterMembers X src filt s') (fun ms s'' =>
        match sortMembers X ms with
        | .ok r => .ok (mg, r) s''
        | .error e => .error e s'')
      (∀ e s1, sysModulesGet X module s = .error e s1 → convertMembers X module filt source s = .error e s1) ∧
      ∀ m s1, sysModulesGet X module s = .ok m s1 →
      (∀ e s2, X.dictOf m s1 = .error e s2 → convertMembers X module filt source s = .error e s2) ∧
      ∀ mg s2, X.dictOf m s1 = .ok mg s2 →
      (source = none → convertMembers X module filt source s = fin mg mg s2) ∧
      ∀ o, source = some o →
      (∀ e s3, X.truth o s2 = .error e s3 → convertMembers X module filt source s = .error e s3) ∧
      (∀ s3, X.truth o s2 = .ok false s3 → convertMembers X module filt source s = fin mg mg s3) ∧
      ∀ s3, X.truth o s2 = .ok true s3 →
      (∀ e s4, X.dictAttr o s3 = .error e s4 → convertMembers X module filt source s = .error e s4) ∧
      ∀ d s4, X.dictAttr o s3 = .ok d s4 → convertMembers X module filt source s = fin mg d s4)

theorem keyImpl_pure {α κ : Type} (kf : α → κ) (g : κ → κ → Bool) (xs : List α) :
    ListSort.listSortKeyImplF (ListSort.pureLt g) (fun x u => (.ok (kf x), u)) xs false =
      (ListSort.listSortKey kf g xs false, none) := by
  simp only [ListSort.listSortKeyImplF, ListSort.keysLoop_pure, List.reverse_nil, List.nil_append,
    ListSort.zip_map_self]
  have hp : (fun p q : κ × α => ListSort.pureLt g p.1 q.1) = ListSort.pureLt (fun p q : κ × α => g p.1 q.1) := rfl
  rw [hp, ListSort.listSortCntF_pure]
  simp only [ListSort.LView.during, ne_eq, Int.reduceNeg, not_true_eq_false, ↓reduceIte]
  rfl

theorem keyImpl_pure' {α κ : Type} (kf : α → κ) (g : κ → κ → Bool) (xs : List α) :
    ListSort.listSortKeyImplF (fun a b => (.ok (g a b) : Py Bool)) (fun x u => (.ok (kf x), u)) xs false =
      (ListSort.listSortKey kf g xs false, none) := keyImpl_pure kf g xs

theorem sortMembers_pure (X : ConvEnv σ C O M D) (fe fl : O → O → Bool) (members : List (Name × O))
    (hE : ∀ a b, X.eqB a b = .ok (fe a b)) (hL : ∀ a b, X.ltB a b = .ok (fl a b)) :
    sortMembers X members = .ok (ListSort.listSortKey (fun t => (t.2, t.1))
      (fun p q => if fe p.1 q.1 then strLt p.2 q.2 else fl p.1 q.1) members false) := by
  have hlt : convTupLt X = ListSort.pureLt (fun p q : O × Name => if fe p.1 q.1 then strLt p.2 q.2 else fl p.1 q.1) := by
    funext p q
    simp only [convTupLt, hE, hL, ListSort.pureLt]
    cases fe p.1 q.1 <;> rfl
  simp only [sortMembers, hlt, keyImpl_pure]

theorem sortMembers_allRaise (X : ConvEnv σ C O M D) (e : PyExc) (members : List (Name × O))
    (hE : ∀ a b, X.eqB a b = .error e) (hT : excIs X.excParent e "TypeError" = true) (h2 : 2 ≤ members.length) :
    sortMembers X members = .ok (ListSort.listSortKey (fun t => t.1) strLt members false) := by
  have hlt : (fun p q : (O × Name) × (Name × O) => convTupLt X p.1 q.1) = fun _ _ => (.error e : Py Bool) := by
    funext p q
    simp only [convTupLt, hE]
  have hraise := (ListSort.sortFails_proven ((O × Name) × (Name × O)) Unit e
    (members.map (fun t => ((t.2, t.1), t))) false (fun _ _ => true) (fun _ => ())
    (fun _ u => (.ok (), u)) (by simpa using h2)).1
  have h1 : ListSort.listSortKeyImplF (convTupLt X) (fun t u => (.ok (t.2, t.1), u)) members false =
      (members, some e) := by
    unfold ListSort.listSortKeyImplF
    rw [ListSort.keysLoop_pure (fun t : Name × O => (t.2, t.1))]
    simp only [List.reverse_nil, List.nil_append]
    rw [ListSort.zip_map_self, hlt, hraise]
    simp [Function.comp_def]
  simp only [sortMembers, h1, hT, ↓reduceIte, keyImpl_pure']

theorem convertMembersExact_proven : @ConvertMembersExact σ C O M D := by
  intro X
  refine ⟨fun d filt n0 fuel i acc s h => ?_, fun d filt n0 fuel i acc s h hg => ?_,
    fun d filt n0 fuel i acc s k v h hg => ?_, fun d filt n0 fuel fuel' i acc s h1 h2 =>
    filterLoop_fuel X d filt n0 fuel fuel' i acc s h1 h2, fun _ _ _ => rfl, fun members r h => ?_,
    fun members r e h hT => ?_, fun members r e h hT => ?_, fun fe fl members hE hL => sortMembers_pure X fe fl members hE hL,
    fun e members hE hT h2 => sortMembers_allRaise X e members hE hT h2, fun module filt source s => ?_⟩
  · simp only [filterLoop, h, ne_eq, not_false_eq_true, ↓reduceIte]
  · simp only [filterLoop, h, ne_eq, not_true_eq_false, ↓reduceIte, hg]
  · simp only [filterLoop, h, ne_eq, not_true_eq_false, ↓reduceIte, hg, bind_apply, andThen]
  · simp only [sortMembers, h]
  · simp only [sortMembers, h, hT, ↓reduceIte, keyImpl_pure']
  · simp only [sortMembers, h, hT, Bool.false_eq_true, ↓reduceIte]
  · intro fin
    refine ⟨fun e s1 h => ?_, fun m s1 h1 => ⟨fun e s2 h => ?_, fun mg s2 h2 => ⟨fun hs => ?_, fun o hs =>
      ⟨fun e s3 h3 => ?_, fun s3 h3 => ?_, fun s3 h3 => ⟨fun e s4 h4 => ?_, fun d s4 h4 => ?_⟩⟩⟩⟩⟩
    · simp only [convertMembers, bind_apply, h]
    · simp only [convertMembers, bind_apply, h1, h]
    · subst hs
      simp only [convertMembers, bind_apply, h1, h2, pure_apply, fin, andThen, liftPy]
      cases filterMembers X mg filt s2 with
      | error e _ => rfl
      | ok ms s5 =>
        simp only
        cases sortMembers X ms <;> rfl
    · subst hs
      simp only [convertMembers, bind_apply, h1, h2, h3]
    · subst hs
      simp only [convertMembers, bind_apply, h1, h2, h3, Bool.false_eq_true, ↓reduceIte, pure_apply, fin, andThen,
        liftPy]
      cases filterMembers X mg filt s3 with
      | error e _ => rfl
      | ok ms s5 =>
        simp only
        cases sortMembers X ms <;> rfl
    · subst hs
      simp only [convertMembers, bind_apply, h1, h2, h3, ↓reduceIte, h4]
    · subst hs
      simp only [convertMembers, bind_apply, h1, h2, h3, ↓reduceIte, h4, pure_apply, fin, andThen, liftPy]
      cases filterMembers X d filt s4 with
      | error e _ => rfl
      | ok ms s5 =>
        simp only
        cases sortMembers X ms <;> rfl

/-- `boundary or KEEP`: `None` gives `KEEP` with no code run; another object has its truth tested (exception out) and
gives itself when true, `KEEP` otherwise. `if as_global:` runs no code for the default `False` and tests the truth
of a given object. `if as_global: global_enum(cls) else: <export>`: `global_enum(cls)` (its
result dropped) or the export line. -/
def OrKeepExact : Prop :=
  ∀ (X : ConvEnv σ C O M D) (s : σ),
    orKeep X none s = .ok X.keepO s ∧
    globalTest X none s = .ok false s ∧ (∀ o, globalTest X (some o) s = X.truth o s) ∧
    (∀ b e s1, X.truth b s = .error e s1 → orKeep X (some b) s = .error e s1) ∧
    (∀ b t s1, X.truth b s = .ok t s1 → orKeep X (some b) s = .ok (if t then b else X.keepO) s1) ∧
    (∀ c, globalOrExport X c true s = andThen (globalEnum X c none s) (fun _ s1 => .ok () s1)) ∧
    (∀ c, globalOrExport X c false s = exportMembers X c s)

theorem orKeepExact_proven : @OrKeepExact σ C O _ M D := by
  intro X s
  refine ⟨rfl, rfl, fun _ => rfl, fun b e s1 h => ?_, fun b t s1 h => ?_, fun c => ?_, fun c => rfl⟩
  · simp only [orKeep, bind_apply, h]
  · simp only [orKeep, bind_apply, h, pure_apply]
  · simp only [globalOrExport, ↓reduceIte, bind_apply, andThen, pure_apply]

/-- `EnumType._convert_(cls, name, module, filter, source, boundary=..., as_global=...)`, every outcome, for every
class graph, `sys.modules`, namespace, filter, comparison, class constructor and state, `name` a `str`: the members
(`ConvertMembersExact`; their exception goes out); then `body = {t[0]: t[1] for t in members}` with
`body['__module__'] = module` (each key keeping its first place) is passed to `type(name, (object, ), body)`; then
`boundary or KEEP` (`OrKeepExact`); then `_simple_enum(etype=cls, boundary=that)(tmp_cls)`; then the truth of
`as_global` (the default `False` runs no code) chooses `global_enum(cls)` (`GlobalEnumExact`) or the export line
(`ExportExact`); each exception going out with the state it left; finally `module_globals[name] = cls` (the module's dict
found at the start, whatever `sys.modules` holds now; the key keeps its place when present) and the new class is the
result. -/
def ConvertExact : Prop :=
  @ConvertMembersExact σ C O M D ∧ @OrKeepExact σ C O _ M D ∧ @GlobalEnumExact σ C O _ M D ∧
  ∀ (X : ConvEnv σ C O M D) (cls : C) (name : Name) (module filt : O) (source boundary asGlobal : Option O) (s : σ),
    (∀ e s1, convertMembers X module filt source s = .error e s1 →
      convertG X cls name module filt source boundary asGlobal s = .error e s1) ∧
    ∀ mg ms s1, convertMembers X module filt source s = .ok (mg, ms) s1 →
    (∀ e s2, X.mkType name (nsStore (ms.foldl (fun acc t => nsStore acc t.1 t.2) []) "__module__".toList module) s1 =
      .error e s2 → convertG X cls name module filt source boundary asGlobal s = .error e s2) ∧
    ∀ tmp s2, X.mkType name (nsStore (ms.foldl (fun acc t => nsStore acc t.1 t.2) []) "__module__".toList module) s1 =
      .ok tmp s2 →
    (∀ e s3, orKeep X boundary s2 = .error e s3 → convertG X cls name module filt source boundary asGlobal s =
      .error e s3) ∧
    ∀ b s3, orKeep X boundary s2 = .ok b s3 →
    (∀ e s4, X.simpleEnum cls b tmp s3 = .error e s4 → convertG X cls name module filt source boundary asGlobal s =
      .error e s4) ∧
    ∀ c s4, X.simpleEnum cls b tmp s3 = .ok c s4 →
    (∀ e s5, globalTest X asGlobal s4 = .error e s5 →
      convertG X cls name module filt source boundary asGlobal s = .error e s5) ∧
    ∀ g s5, globalTest X asGlobal s4 = .ok g s5 →
    (∀ e s6, globalOrExport X c g s5 = .error e s6 → convertG X cls name module filt source boundary asGlobal s =
      .error e s6) ∧
    ∀ s6, globalOrExport X c g s5 = .ok () s6 →
    convertG X cls name module filt source boundary asGlobal s =
      .ok c (X.nsSet mg (nsStore (X.nsGet s6 mg) name (X.ofC c)) s6)

theorem convertExact_proven : @ConvertExact σ C O _ M D := by
  refine ⟨convertMembersExact_proven, orKeepExact_proven, globalEnumExact_proven,
    fun X cls name module filt source boundary asGlobal s => ?_⟩
  refine ⟨fun e s1 h => ?_, fun mg ms s1 h1 => ⟨fun e s2 h => ?_, fun tmp s2 h2 => ⟨fun e s3 h => ?_,
    fun b s3 h3 => ⟨fun e s4 h => ?_, fun c s4 h4 => ⟨fun e s5 h => ?_, fun g s5 h5 => ⟨fun e s6 h => ?_,
    fun s6 h6 => ?_⟩⟩⟩⟩⟩⟩
  · simp only [convertG, bind_apply, h]
  · simp only [convertG, bind_apply, h1, h]
  · simp only [convertG, bind_apply, h1, h2, h]
  · simp only [convertG, bind_apply, h1, h2, h3, h]
  · simp only [convertG, bind_apply, h1, h2, h3, h4, h]
  · simp only [convertG, bind_apply, h1, h2, h3, h4, h5, h]
  · simp only [convertG, bind_apply, h1, h2, h3, h4, h5, h6, storeIn, modify_apply, pure_apply]

/-- `_old_convert_(etype, name, module, filter, source, boundary=...)`, every outcome, for every `sys.modules`,
namespace, filter, comparison, callable `etype` and state: the members (`ConvertMembersExact`; their exception goes out),
then `boundary or KEEP` (`OrKeepExact`), then `etype(name, members, module=module, boundary=that)` with the sorted
members list, whose result or exception is the function's. -/
def OldConvertExact : Prop :=
  @ConvertMembersExact σ C O M D ∧ @OrKeepExact σ C O _ M D ∧
  ∀ (X : ConvEnv σ C O M D) (etype : O) (name : Name) (module filt : O) (source boundary : Option O) (s : σ),
    (∀ e s1, convertMembers X module filt source s = .error e s1 →
      oldConvertG X etype name module filt source boundary s = .error e s1) ∧
    ∀ mg ms s1, convertMembers X module filt source s = .ok (mg, ms) s1 →
    (∀ e s2, orKeep X boundary s1 = .error e s2 → oldConvertG X etype name module filt source boundary s =
      .error e s2) ∧
    ∀ b s2, orKeep X boundary s1 = .ok b s2 →
    oldConvertG X etype name module filt source boundary s = X.callFunctional etype name ms module b s2

theorem oldConvertExact_proven : @OldConvertExact σ C O _ M D := by
  refine ⟨convertMembersExact_proven, orKeepExact_proven, fun X etype name module filt source boundary s => ?_⟩
  refine ⟨fun e s1 h => ?_, fun mg ms s1 h1 => ⟨fun e s2 h => ?_, fun b s2 h2 => ?_⟩⟩
  · simp only [oldConvertG, bind_apply, h]
  · simp only [oldConvertG, bind_apply, h1, h]
  · simp only [oldConvertG, bind_apply, h1, h2]

def ConvertExactAll : Prop := ∀ (σ C O M D : Type) [DecidableEq C], @ConvertExact σ C O _ M D
theorem convertExactAll_proven : ConvertExactAll := fun σ C O M D _ => @convertExact_proven σ C O _ M D

def OldConvertExactAll : Prop := ∀ (σ C O M D : Type) [DecidableEq C], @OldConvertExact σ C O _ M D
theorem oldConvertExactAll_proven : OldConvertExactAll := fun σ C O M D _ => @oldConvertExact_proven σ C O _ M D

end PyLean.CoreLibs.EnumDC

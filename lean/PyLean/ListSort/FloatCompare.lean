import PyLean.ListSort.Fallible
import PyLean.ListSort.PreSort
import PyLean.Binary64.FloatSmall

/-!
`unsafe_float_compare` (Objects/listobject.c:2883-2896, CPython 3.15.2), the compare `list.sort`
uses when every key is an exact `float`, over exact binary64 values (`F64`), and its agreement with
the generic comparison `safe_object_compare` it replaces.
-/

namespace PyLean.ListSort

open PyLean PyLean.Binary64

/-- `unsafe_float_compare(v, w, ms)`, listobject.c:2884-2896, for two exact floats (the asserts at
:2890-2891): `res = PyFloat_AS_DOUBLE(v) < PyFloat_AS_DOUBLE(w)` (:2893), the C `<` on doubles, which
is `F64.lt`. It never fails. -/
def unsafeFloatCompare (v w : F64) : Bool := F64.lt v w

/-- `safe_object_compare(v, w, ms)`, listobject.c:2787-2792, i.e. `PyObject_RichCompareBool(v, w,
Py_LT)` (Objects/object.c:1121-1148), on two exact floats: the identity shortcut is only for `==`
and `!=` (:1129-1134); `PyObject_RichCompare` (:1099-1117) and `do_richcompare` (:1048-1094) skip the reflected call (same exact type,
:1055-1063) and call `float_richcompare(v, w, Py_LT)` (:1064-1069), which for a float `w` returns
a bool (`PyFloat_Check(w)`, floatobject.c:383-384, then the `Compare:` block); a bool result is taken
as it is (`PyBool_Check(res)`, object.c:1139-1142). `NotImplemented` would give the `TypeError` of
:1085-1091; it does not happen for floats. Scope: `PyObject_RichCompare`'s recursion check (:1111-1113)
is not modelled (no stack depth). -/
def safeCompareExactFloats (v w : F64) : Py Bool :=
  match float_richcompare v (.float w) .lt with
  | some b => .ok b
  | none => .error (.typeError "'<' not supported between instances of 'float' and 'float'")

/-- `float('nan')`, `0.0`, `-0.0`, `1.0`, `2.0`. -/
def fNaN : F64 := F64.qnan
def fZero : F64 := F64.zero false
def fNegZero : F64 := F64.zero true
def fOne : F64 := F64.one
def fTwo : F64 := F64.ofBits 0x4000000000000000

/-- `unsafe_float_compare` over exact binary64 values, and its agreement with the generic compare
under the pre-sort check (Objects/listobject.c:2883-2896, :3029-3123):

* it is the IEEE 754 `<` in the extended reals: false whenever either operand is a NaN (any NaN,
  either sign or payload), `-inf` below and `+inf` above everything else, finite values by their
  exact rational value; so `-0.0 < 0.0` and `0.0 < -0.0` are both false, and `NaN < x`, `x < NaN`
  are false;
* on every pair of exact floats it answers as `safe_object_compare` (`PyObject_RichCompareBool(v,
  w, Py_LT)` through `float_richcompare`), and never raises: so the sort with it is the sort with
  the generic compare, for every list and `reverse`;
* when the pre-sort check selects it (`preSortCheck` gives `float`), every key is an exact float
  (the check leaves no other key through), so this agreement covers every pair the sort compares;
* witnesses: `1.0 < 2.0`, not `2.0 < 1.0`, and the NaN and signed-zero cases above.

Hypotheses (type invariants of a key, `KeyInfo` with its double if it has one): a key whose exact
type is `float` has a double, and only an exact non-empty tuple has a first item. -/
def FloatCompareSpec : Prop :=
  (∀ x y : F64, unsafeFloatCompare x y = ieeeRel .lt x y) ∧
  (∀ x y : F64, x.isNaN = true ∨ y.isNaN = true → unsafeFloatCompare x y = false) ∧
  (unsafeFloatCompare fNegZero fZero = false ∧ unsafeFloatCompare fZero fNegZero = false) ∧
  (∀ x : F64, unsafeFloatCompare fNaN x = false ∧ unsafeFloatCompare x fNaN = false) ∧
  (unsafeFloatCompare fOne fTwo = true ∧ unsafeFloatCompare fTwo fOne = false) ∧
  (∀ x y : F64, safeCompareExactFloats x y = .ok (unsafeFloatCompare x y)) ∧
  (∀ (xs : List F64) (reverse : Bool),
    listSortCntF (fun x y => .ok (unsafeFloatCompare x y)) xs reverse =
      listSortCntF safeCompareExactFloats xs reverse) ∧
  (∀ (keys : List (KeyInfo × Option F64)),
    (∀ k ∈ keys, k.1.self.ty = .float → k.2.isSome) →
    (∀ k ∈ keys, k.1.first.isSome → k.1.self.ty = .tuple) →
    preSortCheck (keys.map (·.1)) = some .float →
    (∀ k ∈ keys, k.1.self.ty = .float ∧ ∃ x, k.2 = some x) ∧
    (∀ k ∈ keys, ∀ k' ∈ keys, ∀ x y, k.2 = some x → k'.2 = some y →
      safeCompareExactFloats x y = .ok (unsafeFloatCompare x y)))

theorem unsafeFloat_ieee (x y : F64) : unsafeFloatCompare x y = ieeeRel .lt x y := by
  simp only [unsafeFloatCompare, ieeeRel, lt_ext]

theorem safeCompareExactFloats_eq (x y : F64) : safeCompareExactFloats x y = .ok (unsafeFloatCompare x y) := by
  simp [safeCompareExactFloats, float_richcompare, compareDoubles, unsafeFloatCompare]

set_option maxRecDepth 100000 in
theorem floatCompare_witnesses :
    (unsafeFloatCompare fNegZero fZero = false ∧ unsafeFloatCompare fZero fNegZero = false) ∧
    (unsafeFloatCompare fOne fTwo = true ∧ unsafeFloatCompare fTwo fOne = false) :=
  ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩

theorem floatCompareSpec_proven : FloatCompareSpec := by
  refine ⟨unsafeFloat_ieee, fun x y h => ?_, floatCompare_witnesses.1, fun x => ?_, floatCompare_witnesses.2,
    safeCompareExactFloats_eq, fun xs r => ?_, fun keys hf ht hsel => ?_⟩
  · simp only [unsafeFloatCompare, F64.lt]
    rcases h with h | h <;> simp [h]
  · have hn : fNaN.isNaN = true := by decide
    simp [unsafeFloatCompare, F64.lt, hn]
  · have : (fun x y => (Except.ok (unsafeFloatCompare x y) : Py Bool)) = safeCompareExactFloats := by
      funext x y; exact (safeCompareExactFloats_eq x y).symm
    rw [this]
  · -- the selection: at least two keys, the first not a tuple, every key an exact float
    match keys, hsel with
    | k0 :: k1 :: ks, hsel =>
      have hs := preSortSelect_proven k0.1 k1.1 (ks.map (·.1))
      simp only [List.map_cons] at hsel
      rw [hsel] at hs
      simp only [Option.some.injEq] at hs
      unfold selectSpec at hs
      have hall : ∀ k ∈ k0 :: k1 :: ks, k.1.self.ty = .float := by
        cases hfirst : k0.1.first with
        | some f0 =>
          rw [hfirst] at hs
          simp only at hs
          split at hs <;> simp at hs
        | none =>
          rw [hfirst] at hs
          simp only at hs
          unfold baseCompare at hs
          split at hs
          · rename_i hty
            have h0 : k0.1.self.ty = .float := by
              by_cases h1 : k0.1.self.ty = .str ∧ ((k0.1 :: k1.1 :: List.map (·.1) ks).map (·.self)).all (·.latin)
              · rw [if_pos h1] at hs; simp at hs
              · rw [if_neg h1] at hs
                by_cases h2 : k0.1.self.ty = .int ∧ ((k0.1 :: k1.1 :: List.map (·.1) ks).map (·.self)).all (·.compact)
                · rw [if_pos h2] at hs; simp at hs
                · rw [if_neg h2] at hs
                  by_cases h3 : k0.1.self.ty = .float
                  · exact h3
                  · rw [if_neg h3] at hs; split at hs <;> simp at hs
            intro k hk
            have hm : k.1.self ∈ ((k0 :: k1 :: ks).map (·.1)).map (·.self) :=
              List.mem_map_of_mem (List.mem_map_of_mem hk)
            simp only [List.map_cons] at hm
            have := List.all_eq_true.mp hty k.1.self hm
            simp only [decide_eq_true_eq] at this
            rw [this, h0]
          · simp at hs
      refine ⟨fun k hk => ⟨hall k hk, ?_⟩, fun k _ k' _ x y _ _ => safeCompareExactFloats_eq x y⟩
      have := hf k hk (hall k hk)
      exact Option.isSome_iff_exists.mp this

end PyLean.ListSort

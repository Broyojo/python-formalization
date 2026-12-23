import PyLean.Bytecode.SpecNames
import PyLean.Bytecode.SpecBasic
import PyLean.Bytecode.Builtins

/-!
`BINARY_SLICE`, `STORE_SLICE`, `BUILD_INTERPOLATION`, `BUILD_TEMPLATE`, `COPY_FREE_VARS` and
`BINARY_OP_INPLACE_ADD_UNICODE` of `Python/bytecodes.c` (CPython 3.15.2), for every object model.

`_PyEval_SliceIndex` calls `__index__` through the model's `hasIndex`/`asSsize` slots, so an index
object may raise, run code or mutate the container before the container is read; the statements
say in which runtime the list is read and which values are popped on each exit.
-/

namespace PyLean.Bytecode

open Uop

/-! ## `_PyEval_SliceIndex` -/

/-- `_PyEval_SliceIndex` (`Python/ceval.c:2948-2979`): `None` keeps the default and calls nothing;
an exact compact int is its value and calls nothing; any other value whose type has `nb_index`
(`_PyIndex_Check`, a non-compact int and a `bool` included) is `PyNumber_AsSsize_t(v, NULL)`;
anything else raises `TypeError('slice indices must be integers or have an __index__ method')`. -/
def SliceIndexRules : Prop := ∀ (e : Env) (v : Val) (dflt : Int) (rt : Rt),
  (v = .none → evalSliceIndex e v dflt rt = .ok dflt rt) ∧
  (∀ i, v = .int i → isCompact i = true → evalSliceIndex e v dflt rt = .ok i rt) ∧
  (v ≠ .none → (∀ i, v = .int i → isCompact i = false) →
    (∀ rt1, e.om.hasIndex v rt = .ok true rt1 → evalSliceIndex e v dflt rt = e.om.asSsize e.ctx v rt1) ∧
    (∀ rt1, e.om.hasIndex v rt = .ok false rt1 →
      evalSliceIndex e v dflt rt =
        (typeError "slice indices must be integers or have an __index__ method" : RM Int) rt1) ∧
    (∀ x rt1, e.om.hasIndex v rt = .error x rt1 → evalSliceIndex e v dflt rt = .error x rt1))

theorem sliceIndexRules_proven : SliceIndexRules := by
  intro e v dflt rt
  refine ⟨fun h => ?_, fun i h hc => ?_, fun hn hi => ⟨fun rt1 h => ?_, fun rt1 h => ?_, fun x rt1 h => ?_⟩⟩
  · subst h; simp [evalSliceIndex, pure, EStateM.pure]
  · subst h; simp [evalSliceIndex, sliceIndexNotNone, hc, pure, EStateM.pure]
  all_goals
    have hb := (by simpa using hn : (v == .none) = false)
    cases v <;> simp_all [evalSliceIndex, sliceIndexNotNone, bind, EStateM.bind]

/-! ## `BINARY_SLICE` -/

/-- `BINARY_SLICE` (`Python/bytecodes.c:1072-1108`) on `container[start:stop]`, every input popped on
every exit:
* an exact list (`_PyList_BinarySlice`, `Objects/listobject.c:740-762`): `start`, then `stop`, are
  converted by `_PyEval_SliceIndex`, then the list is read in the runtime the conversions left (an
  `__index__` that mutates it is seen) and a new list of the adjusted `[istart, istop)` is pushed;
* an exact tuple (`_PyTuple_BinarySlice`, `Objects/tupleobject.c:534-551`): the same conversions; the
  whole range is the tuple itself, anything else a new tuple of those items;
* an exact str (`_PyUnicode_BinarySlice`, `Objects/unicodeobject.c:12375-12385`): the same
  conversions; the code points `[istart, istop)`;
* anything else: `PyObject_GetItem(container, slice(start, stop, None))` with a new slice.
A conversion that raises propagates. -/
def BinarySliceRules : Prop := ∀ (e : Env) (regs : Regs) (c s t : Val) (rest : List Val),
  let st : St := ⟨regs, t :: s :: c :: rest⟩
  -- the conversions, for the three exact kinds
  ((∃ a o, c = .ref a ∧ regs.rt.heap[a]? = some o ∧ ((∃ it, o = .list it) ∨ (∃ it, o = .tuple it))) ∨
      (∃ x, c = .str x) →
    (∀ x rt1, evalSliceIndex e s 0 regs.rt = .error x rt1 →
      execOp e .BINARY_SLICE st = .error x ⟨{ regs with rt := rt1 }, rest⟩) ∧
    (∀ i rt1 x rt2, evalSliceIndex e s 0 regs.rt = .ok i rt1 →
      evalSliceIndex e t PyLean.ssizeMax rt1 = .error x rt2 →
      execOp e .BINARY_SLICE st = .error x ⟨{ regs with rt := rt2 }, rest⟩)) ∧
  -- an exact list, read after both conversions
  (∀ a it0 i rt1 j rt2 items, c = .ref a → regs.rt.heap[a]? = some (.list it0) →
    evalSliceIndex e s 0 regs.rt = .ok i rt1 → evalSliceIndex e t PyLean.ssizeMax rt1 = .ok j rt2 →
    rt2.heap[a]? = some (.list items) →
    execOp e .BINARY_SLICE st = .ok ()
      ⟨{ regs with rt := { rt2 with heap := (rt2.heap.push
          (.list (sliceItems items (adjust1 items.size i j).1 (adjust1 items.size i j).2).toArray)) } },
        .ref rt2.heap.size :: rest⟩) ∧
  -- an exact tuple
  (∀ a items i rt1 j rt2, c = .ref a → regs.rt.heap[a]? = some (.tuple items) →
    evalSliceIndex e s 0 regs.rt = .ok i rt1 → evalSliceIndex e t PyLean.ssizeMax rt1 = .ok j rt2 →
    let lo := (adjust1 items.size i j).1
    let hi := (adjust1 items.size i j).2
    (lo = 0 ∧ hi = items.size → execOp e .BINARY_SLICE st = .ok () ⟨{ regs with rt := rt2 }, c :: rest⟩) ∧
    (¬ (lo = 0 ∧ hi = items.size) →
      execOp e .BINARY_SLICE st = pushRes regs rest (mkTuple (sliceItems items lo (max lo hi)) rt2))) ∧
  -- an exact str
  (∀ str i rt1 j rt2, c = .str str →
    evalSliceIndex e s 0 regs.rt = .ok i rt1 → evalSliceIndex e t PyLean.ssizeMax rt1 = .ok j rt2 →
    let lo := (adjust1 str.toList.length i j).1
    let hi := (adjust1 str.toList.length i j).2
    execOp e .BINARY_SLICE st =
      .ok () ⟨{ regs with rt := rt2 }, .str (String.ofList ((str.toList.drop lo.toNat).take (hi - lo).toNat)) :: rest⟩) ∧
  -- anything else
  ((∀ a, c = .ref a → ∃ o, regs.rt.heap[a]? = some o ∧ (∀ it, o ≠ .list it) ∧ (∀ it, o ≠ .tuple it)) →
    (∀ x, c ≠ .str x) →
    execOp e .BINARY_SLICE st = pushRes regs rest
      (e.om.getItem e.ctx c (.ref regs.rt.heap.size) { regs.rt with heap := regs.rt.heap.push (.slice s t .none) }))

theorem adjust1_bounds (len i j : Int) (hl : 0 ≤ len) :
    0 ≤ (adjust1 len i j).1 ∧ (adjust1 len i j).1 ≤ len ∧ 0 ≤ (adjust1 len i j).2 ∧ (adjust1 len i j).2 ≤ len := by
  unfold adjust1
  simp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (repeat' split) <;> omega

/-- `PyUnicode_Substring`'s three outcomes are the code points `[lo, hi)`. -/
theorem substring_eq (str : String) (lo hi : Int) (h0 : 0 ≤ lo) (h1 : lo ≤ str.toList.length) (h2 : 0 ≤ hi)
    (h3 : hi ≤ str.toList.length) :
    (if lo = 0 ∧ min hi (str.toList.length : Int) = str.toList.length then str
     else if lo ≥ str.toList.length ∨ min hi (str.toList.length : Int) < lo then ""
     else String.ofList ((str.toList.drop lo.toNat).take (min hi (str.toList.length : Int) - lo).toNat)) =
      String.ofList ((str.toList.drop lo.toNat).take (hi - lo).toNat) := by
  have hm : min hi (str.toList.length : Int) = hi := by omega
  rw [hm]
  by_cases ha : lo = 0 ∧ hi = str.toList.length
  · obtain ⟨rfl, h⟩ := ha
    rw [h]
    simp [String.ofList_toList]
  · rw [if_neg ha]
    by_cases hb : lo ≥ str.toList.length ∨ hi < lo
    · rw [if_pos hb]
      rcases hb with hb | hb
      · have : str.toList.length ≤ lo.toNat := by omega
        simp [List.drop_eq_nil_of_le this]
      · have : (hi - lo).toNat = 0 := by omega
        simp [this]
    · rw [if_neg hb]

theorem binarySliceRules_proven : BinarySliceRules := by
  intro e regs c s t rest
  simp only
  refine ⟨fun hk => ⟨fun x rt1 h => ?_, fun i rt1 x rt2 h1 h2 => ?_⟩, fun a it0 i rt1 j rt2 items hc ha h1 h2 h3 => ?_,
    fun a items i rt1 j rt2 hc ha h1 h2 => ⟨fun hw => ?_, fun hw => ?_⟩, fun str i rt1 j rt2 hc h1 h2 => ?_,
    fun hn hs => ?_⟩
  · rcases hk with ⟨a, o, rfl, ho, ⟨it, rfl⟩ | ⟨it, rfl⟩⟩ | ⟨x, rfl⟩
    · bc_simp [execOp, BINARY_SLICE, _SPECIALIZE_BINARY_SLICE, _BINARY_SLICE, isExactList, ho,
        listBinarySlice, h]
    · bc_simp [execOp, BINARY_SLICE, _SPECIALIZE_BINARY_SLICE, _BINARY_SLICE, isExactList, ho, exactTupleItems?,
        tupleBinarySlice, unpackIndices, h]
    · bc_simp [execOp, BINARY_SLICE, _SPECIALIZE_BINARY_SLICE, _BINARY_SLICE, isExactList, exactTupleItems?,
        unicodeBinarySlice, unpackIndices, h]
  · rcases hk with ⟨a, o, rfl, ho, ⟨it, rfl⟩ | ⟨it, rfl⟩⟩ | ⟨x, rfl⟩
    · bc_simp [execOp, BINARY_SLICE, _SPECIALIZE_BINARY_SLICE, _BINARY_SLICE, isExactList, ho,
        listBinarySlice, h1, h2]
    · bc_simp [execOp, BINARY_SLICE, _SPECIALIZE_BINARY_SLICE, _BINARY_SLICE, isExactList, ho, exactTupleItems?,
        tupleBinarySlice, unpackIndices, h1, h2]
    · bc_simp [execOp, BINARY_SLICE, _SPECIALIZE_BINARY_SLICE, _BINARY_SLICE, isExactList, exactTupleItems?,
        unicodeBinarySlice, unpackIndices, h1, h2]
  · subst hc
    bc_simp [execOp, BINARY_SLICE, _SPECIALIZE_BINARY_SLICE, _BINARY_SLICE, isExactList, ha, listBinarySlice,
      h1, h2, h3, mkList, alloc]
  · subst hc
    have hw' : (adjust1 items.size i j).1 = 0 ∧ (adjust1 items.size i j).2 = items.size := hw
    bc_simp [execOp, BINARY_SLICE, _SPECIALIZE_BINARY_SLICE, _BINARY_SLICE, isExactList, ha, exactTupleItems?,
      tupleBinarySlice, unpackIndices, h1, h2, hw'.1, hw'.2]
  · subst hc
    have hb : ((adjust1 items.size i j).1 == 0 && (adjust1 items.size i j).2 == (items.size : Int)) = false := by
      simpa using hw
    have hmax : (if (adjust1 items.size i j).2 < (adjust1 items.size i j).1 then (adjust1 items.size i j).1
        else (adjust1 items.size i j).2) = max (adjust1 items.size i j).1 (adjust1 items.size i j).2 := by
      split <;> omega
    cases hr : mkTuple (sliceItems items (adjust1 items.size i j).1
        (max (adjust1 items.size i j).1 (adjust1 items.size i j).2)) rt2 <;>
    bc_simp [execOp, BINARY_SLICE, _SPECIALIZE_BINARY_SLICE, _BINARY_SLICE, isExactList, ha, exactTupleItems?,
      tupleBinarySlice, unpackIndices, h1, h2, hb, hmax, hr, pushRes]
  · subst hc
    obtain ⟨b0, b1, b2, b3⟩ := adjust1_bounds str.toList.length i j (by omega)
    have hsub := substring_eq str (adjust1 str.toList.length i j).1 (adjust1 str.toList.length i j).2 b0 b1 b2 b3
    have hn1 : ¬ ((adjust1 str.toList.length i j).1 < 0) := by omega
    rw [← hsub]
    by_cases ha : (adjust1 str.toList.length i j).1 = 0 ∧ min (adjust1 str.toList.length i j).2 (str.toList.length : Int) = str.toList.length
    · bc_simp [execOp, BINARY_SLICE, _SPECIALIZE_BINARY_SLICE, _BINARY_SLICE, isExactList, exactTupleItems?,
        unicodeBinarySlice, unpackIndices, h1, h2, ha]
    · by_cases hb : (adjust1 str.toList.length i j).1 ≥ str.toList.length ∨ min (adjust1 str.toList.length i j).2 (str.toList.length : Int) < (adjust1 str.toList.length i j).1
      · have hc0 : ¬ (min (adjust1 str.toList.length i j).2 (str.toList.length : Int) < 0) := by omega
        bc_simp [execOp, BINARY_SLICE, _SPECIALIZE_BINARY_SLICE, _BINARY_SLICE, isExactList, exactTupleItems?,
          unicodeBinarySlice, unpackIndices, h1, h2, ha, hb, hc0, hn1]
      · have hc0 : ¬ (min (adjust1 str.toList.length i j).2 (str.toList.length : Int) < 0) := by omega
        have hb' : ¬ ((adjust1 str.toList.length i j).1 ≥ str.toList.length) := by omega
        have hb'' : ¬ (min (adjust1 str.toList.length i j).2 (str.toList.length : Int) < (adjust1 str.toList.length i j).1) := by omega
        bc_simp [execOp, BINARY_SLICE, _SPECIALIZE_BINARY_SLICE, _BINARY_SLICE, isExactList, exactTupleItems?,
          unicodeBinarySlice, unpackIndices, h1, h2, ha, hb', hb'', hc0, hn1]
  · have hl : isExactList c regs.rt = .ok false regs.rt := by
      cases c with
      | ref a =>
        obtain ⟨o, ho, hnl, _⟩ := hn a rfl
        cases o <;> simp_all [isExactList, getObj, bind, EStateM.bind, pure, EStateM.pure]
      | _ => simp [isExactList, pure, EStateM.pure]
    have ht : exactTupleItems? c regs.rt = .ok none regs.rt := by
      cases c with
      | ref a =>
        obtain ⟨o, ho, _, hnt⟩ := hn a rfl
        cases o <;> simp_all [exactTupleItems?, getObj, bind, EStateM.bind, pure, EStateM.pure]
      | _ => simp [exactTupleItems?, pure, EStateM.pure]
    cases hr : e.om.getItem e.ctx c (.ref regs.rt.heap.size) { regs.rt with heap := regs.rt.heap.push (.slice s t .none) } <;>
    cases c <;> first
      | (exfalso; exact hs _ rfl)
      | bc_simp [execOp, BINARY_SLICE, _SPECIALIZE_BINARY_SLICE, _BINARY_SLICE, hl, ht, buildSlice2, alloc, hr, pushRes]

/-! ## `STORE_SLICE` -/

/-- `STORE_SLICE` (`Python/bytecodes.c:1110-1132`) on `container[start:stop] = v`:
`PyObject_SetItem(container, slice(start, stop, None), v)` with a new slice; all four inputs are
popped whether it succeeds or raises. -/
def StoreSliceRules : Prop := ∀ (e : Env) (regs : Regs) (v c s t : Val) (rest : List Val),
  execOp e .STORE_SLICE ⟨regs, t :: s :: c :: v :: rest⟩ = unitRes regs rest
    (e.om.setItem e.ctx c (.ref regs.rt.heap.size) v { regs.rt with heap := regs.rt.heap.push (.slice s t .none) })

theorem storeSliceRules_proven : StoreSliceRules := by
  intro e regs v c s t rest
  cases hr : e.om.setItem e.ctx c (.ref regs.rt.heap.size) v { regs.rt with heap := regs.rt.heap.push (.slice s t .none) } <;>
  bc_simp [execOp, STORE_SLICE, _SPECIALIZE_STORE_SLICE, _STORE_SLICE, buildSlice2, alloc, hr, unitRes]

/-! ## `BUILD_INTERPOLATION`, `BUILD_TEMPLATE` -/

/-- `BUILD_INTERPOLATION` (`Python/bytecodes.c:2459-2481`, `_PyInterpolation_Build`,
`Objects/interpolationobject.c:188-225`) on `value, expression[, format_spec]` (the spec present when
`oparg & 1`, else `''`): conversion `oparg >> 2` of 0, 1, 2, 3 pushes a new `Interpolation` of
`(value, expression, conversion, format_spec)` with conversion `None`, `'s'`, `'r'`, `'a'`; any other
conversion raises `SystemError("Interpolation() argument 'conversion' must be one of 's', 'a' or
'r'")`. Every input is popped on both exits. -/
def BuildInterpolationRules : Prop := ∀ (e : Env) (regs : Regs) (v x : Val) (ins rest : List Val) (fmt : Val),
  ((e.oparg &&& 1 = 1 ∧ ∃ f, ins = [f, x, v] ∧ fmt = f) ∨ (e.oparg &&& 1 = 0 ∧ ins = [x, v] ∧ fmt = .str "")) →
  let st : St := ⟨regs, ins ++ rest⟩
  let made (conv : Val) : EStateM.Result Err St Unit := .ok () ⟨{ regs with rt := { regs.rt with heap :=
      (regs.rt.heap.push (.inst { cls := .cls "Interpolation", slots := #[v, x, conv, fmt] })) } },
    .ref regs.rt.heap.size :: rest⟩
  (e.oparg >>> 2 = 0 → execOp e .BUILD_INTERPOLATION st = made .none) ∧
  (e.oparg >>> 2 = 1 → execOp e .BUILD_INTERPOLATION st = made (.str "s")) ∧
  (e.oparg >>> 2 = 2 → execOp e .BUILD_INTERPOLATION st = made (.str "r")) ∧
  (e.oparg >>> 2 = 3 → execOp e .BUILD_INTERPOLATION st = made (.str "a")) ∧
  (3 < e.oparg >>> 2 → ∀ y rt,
    (raiseS "SystemError" "Interpolation() argument 'conversion' must be one of 's', 'a' or 'r'" : RM Val) regs.rt =
      .error y rt →
    execOp e .BUILD_INTERPOLATION st = .error y ⟨{ regs with rt := rt }, rest⟩)

theorem buildInterpolationRules_proven : BuildInterpolationRules := by
  intro e regs v x ins rest fmt hin
  simp only
  rcases hin with ⟨h1, f, rfl, rfl⟩ | ⟨h0, rfl, rfl⟩
  · have hpop : 2 + (e.oparg &&& 1) = 3 := by omega
    have hm : e.oparg % 2 = 1 := by rw [← Nat.and_one_is_mod]; exact h1
    have hne : (e.oparg &&& 1 != 0) = true := by simp [h1]
    refine ⟨fun hc => ?_, fun hc => ?_, fun hc => ?_, fun hc => ?_, fun hc y rt hr => ?_⟩
    rotate_left 4
    · obtain ⟨k, hk⟩ : ∃ k, e.oparg >>> 2 = k + 4 := ⟨e.oparg >>> 2 - 4, by omega⟩
      bc_simp [execOp, BUILD_INTERPOLATION, hpop, hne, hm, interpolationBuild, hk, hr]
    all_goals bc_simp [execOp, BUILD_INTERPOLATION, hpop, hne, hm, interpolationBuild, hc, alloc]
  · have hpop : 2 + (e.oparg &&& 1) = 2 := by omega
    have hm : e.oparg % 2 = 0 := by rw [← Nat.and_one_is_mod]; exact h0
    have hne : (e.oparg &&& 1 != 0) = false := by simp [h0]
    refine ⟨fun hc => ?_, fun hc => ?_, fun hc => ?_, fun hc => ?_, fun hc y rt hr => ?_⟩
    rotate_left 4
    · obtain ⟨k, hk⟩ : ∃ k, e.oparg >>> 2 = k + 4 := ⟨e.oparg >>> 2 - 4, by omega⟩
      bc_simp [execOp, BUILD_INTERPOLATION, hpop, hne, hm, interpolationBuild, hk, hr]
    all_goals bc_simp [execOp, BUILD_INTERPOLATION, hpop, hne, hm, interpolationBuild, hc, alloc]

/-- `BUILD_TEMPLATE` (`Python/bytecodes.c:2483-2491`, `_PyTemplate_Build`,
`Objects/templateobject.c:406-418`) pushes a new `Template` holding the strings tuple and the
interpolations tuple, in that order, unchecked; both inputs are popped. -/
def BuildTemplateRules : Prop := ∀ (e : Env) (regs : Regs) (strs ints : Val) (rest : List Val),
  execOp e .BUILD_TEMPLATE ⟨regs, ints :: strs :: rest⟩ =
    .ok () ⟨{ regs with rt := { regs.rt with heap :=
      (regs.rt.heap.push (.inst { cls := .cls "Template", slots := #[strs, ints] })) } },
      .ref regs.rt.heap.size :: rest⟩

theorem buildTemplateRules_proven : BuildTemplateRules := by
  intro e regs strs ints rest
  bc_simp [execOp, BUILD_TEMPLATE, templateBuild, alloc]

/-! ## `COPY_FREE_VARS` -/

theorem foldl_setIfInBounds (fast : Array Val) (off : Nat) (cl : Array Val) :
    ∀ n, ((List.range n).foldl (fun a i => a.setIfInBounds (off + i) (cl.getD i .null)) fast).size = fast.size ∧
    ∀ j, ((List.range n).foldl (fun a i => a.setIfInBounds (off + i) (cl.getD i .null)) fast)[j]? =
      if off ≤ j ∧ j < off + n ∧ j < fast.size then some (cl.getD (j - off) .null) else fast[j]? := by
  intro n
  induction n with
  | zero =>
    refine ⟨rfl, fun j => ?_⟩
    have : ¬ (off ≤ j ∧ j < off + 0 ∧ j < fast.size) := by omega
    simp only [List.range_zero, List.foldl_nil, this, ↓reduceIte]
  | succ n ih =>
    obtain ⟨hs, hj⟩ := ih
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Array.size_setIfInBounds, hs,
      true_and]
    intro j
    rw [Array.getElem?_setIfInBounds, hj, hs]
    by_cases h1 : off + n = j
    · subst h1
      by_cases h2 : off + n < fast.size
      · have : off ≤ off + n ∧ off + n < off + (n + 1) ∧ off + n < fast.size := by omega
        simp only [h2, ↓reduceIte, this, Nat.add_sub_cancel_left, and_self]
      · have : ¬ (off ≤ off + n ∧ off + n < off + (n + 1) ∧ off + n < fast.size) := by omega
        simp only [h2, ↓reduceIte, and_false]
        exact (Array.getElem?_eq_none (by omega : fast.size ≤ off + n)).symm
    · simp only [h1, ↓reduceIte]
      by_cases h3 : off ≤ j ∧ j < off + n ∧ j < fast.size
      · have : off ≤ j ∧ j < off + (n + 1) ∧ j < fast.size := by omega
        simp only [h3, this, ↓reduceIte]
      · have : ¬ (off ≤ j ∧ j < off + (n + 1) ∧ j < fast.size) := by omega
        simp only [h3, this, ↓reduceIte]

theorem forIn_setLocal (off : Nat) (cl : Array Val) :
    ∀ (l : List Nat) (regs : Regs),
      (forIn (m := BM) l PUnit.unit fun i _ =>
        EStateM.bind (setLocal (off + i) (cl.getD i .null)) fun _ => EStateM.pure (ForInStep.yield PUnit.unit)) regs =
      .ok PUnit.unit { regs with frame := { regs.frame with
        fast := l.foldl (fun a i => a.setIfInBounds (off + i) (cl.getD i .null)) regs.frame.fast } } := by
  intro l
  induction l with
  | nil => intro regs; simp only [List.forIn_nil, List.foldl_nil, pure, EStateM.pure]
  | cons i l ih =>
    intro regs
    simp only [List.forIn_cons, bind, EStateM.bind, setLocal, pure, EStateM.pure, List.foldl_cons]
    rw [ih]

/-- `COPY_FREE_VARS n` (`Python/bytecodes.c:2438-2450`) copies the `n` cells of the function's
closure into the last `n` slots of `localsplus` (`co_nlocalsplus - n + i` gets cell `i`), leaves every
other slot, the size and the stack alone, and calls nothing. For a function whose `func_closure` is
a tuple. -/
def CopyFreeVarsRules : Prop := ∀ (e : Env) (regs : Regs) (stack : List Val) (c : Code) (fa ca : Addr)
    (fn : FuncObj) (cells : Array Val),
  e.P[regs.frame.code]? = some c → regs.frame.funcobj = .ref fa → regs.rt.heap[fa]? = some (.func fn) →
  fn.closure = .ref ca → regs.rt.heap[ca]? = some (.tuple cells) →
  ∃ fast', execOp e .COPY_FREE_VARS ⟨regs, stack⟩ =
      .ok () ⟨{ regs with frame := { regs.frame with fast := fast' } }, stack⟩ ∧
    fast'.size = regs.frame.fast.size ∧
    ∀ j, fast'[j]? =
      if c.nlocalsplus - e.oparg ≤ j ∧ j < c.nlocalsplus - e.oparg + e.oparg ∧ j < regs.frame.fast.size then
        some (cells.getD (j - (c.nlocalsplus - e.oparg)) .null)
      else regs.frame.fast[j]?

theorem copyFreeVarsRules_proven : CopyFreeVarsRules := by
  intro e regs stack c fa ca fn cells hc hf hfa hcl hca
  have hco := getCode_ok (P := e.P) (r := regs) hc
  obtain ⟨hsz, hj⟩ := foldl_setIfInBounds regs.frame.fast (c.nlocalsplus - e.oparg) cells e.oparg
  refine ⟨_, ?_, hsz, hj⟩
  have hl := forIn_setLocal (c.nlocalsplus - e.oparg) cells (List.range e.oparg) regs
  simp only [execOp, COPY_FREE_VARS, stk, popN, bind, EStateM.bind, BM.lift, RM.lift, liftM, monadLift,
    MonadLift.monadLift, getFrame, hco, getFunc, getObj, hf, hfa, tupleItems, hcl, hca, pure, EStateM.pure, hl,
    pushAll, List.take_zero, List.drop_zero, List.reverse_nil, Nat.zero_le, ↓reduceIte, List.length_nil,
    List.nil_append]

/-! ## `BINARY_OP_INPLACE_ADD_UNICODE` -/

/-- `BINARY_OP_INPLACE_ADD_UNICODE` (`Python/bytecodes.c:1069-1070`: `_GUARD_TOS_UNICODE`,
`_GUARD_NOS_UNICODE`, `_BINARY_OP_INPLACE_ADD_UNICODE` `:968-1009`) for `+`/`+=` and every lawful
object model: unless both operands are exact strs it is `BINARY_OP` on the same state; with strs
`left`, `right` and the following `STORE_FAST`'s target holding something other than `left`
(`EXIT_IF(*target_local != left_o)`, `:982`) it is `BINARY_OP` too; otherwise it pushes the same
`left + right` that `BINARY_OP` pushes and writes `NULL` into the target, which that `STORE_FAST` then
overwrites. Scope: strs are values in the model, so "holding `left`" is equality of the str, not
identity; an equal but distinct str in the target, where C exits, takes the fast path here, and the
two give the same value. -/
def InplaceAddUnicodeRules : Prop := ∀ (e : Env), Lawful e.om → (e.oparg = 0 ∨ e.oparg = 13) →
  ∀ (regs : Regs) (l r : Val) (rest : List Val),
  ((¬ ∃ a b, l = .str a ∧ r = .str b) →
    execOp e .BINARY_OP_INPLACE_ADD_UNICODE ⟨regs, r :: l :: rest⟩ = execOp e .BINARY_OP ⟨regs, r :: l :: rest⟩) ∧
  (∀ a b co ins cur, l = .str a → r = .str b → e.P[regs.frame.code]? = some co →
    co.instrs[regs.next]? = some ins → regs.frame.fast[ins.arg]? = some cur →
    (cur ≠ .str a →
      execOp e .BINARY_OP_INPLACE_ADD_UNICODE ⟨regs, r :: l :: rest⟩ = execOp e .BINARY_OP ⟨regs, r :: l :: rest⟩) ∧
    (cur = .str a →
      execOp e .BINARY_OP ⟨regs, r :: l :: rest⟩ = .ok () ⟨regs, .str (a ++ b) :: rest⟩ ∧
      execOp e .BINARY_OP_INPLACE_ADD_UNICODE ⟨regs, r :: l :: rest⟩ =
        .ok () ⟨{ regs with frame := { regs.frame with fast := regs.frame.fast.setIfInBounds ins.arg .null } },
          .str (a ++ b) :: rest⟩))

theorem inplaceAddUnicodeRules_proven : InplaceAddUnicodeRules := by
  intro e hom hop regs l r rest
  refine ⟨fun hn => ?_, fun a b co ins cur hl hr hc hi hcur => ⟨fun hne => ?_, fun heq => ⟨?_, ?_⟩⟩⟩
  · simp only [execOp]
    apply withDeopt_of_deopt (s' := ⟨regs, r :: l :: rest⟩)
    by_cases h1 : notStr r = true
    · simp [BINARY_OP_INPLACE_ADD_UNICODE, bind, EStateM.bind, _GUARD_TOS_UNICODE, guardTop, peekN, BM.lift,
        deoptIf, h1, throw, throwThe, MonadExcept.throw, EStateM.throw, MonadExceptOf.throw, pure, EStateM.pure]
    · have h2 : notStr l = true := by
        cases l <;> cases r <;> simp_all [notStr]
      simp only [Bool.not_eq_true] at h1
      simp [BINARY_OP_INPLACE_ADD_UNICODE, bind, EStateM.bind, _GUARD_TOS_UNICODE, _GUARD_NOS_UNICODE, guardTop,
        peekN, BM.lift, deoptIf, h1, h2, pure, EStateM.pure, throw, throwThe, MonadExcept.throw, EStateM.throw,
        MonadExceptOf.throw]
  · subst hl hr
    simp only [execOp]
    apply withDeopt_of_deopt (s' := ⟨regs, .str b :: .str a :: rest⟩)
    have hco := getCode_ok (P := e.P) (r := regs) hc
    have hb : (cur != .str a) = true := by simpa using hne
    bc_simp [BINARY_OP_INPLACE_ADD_UNICODE, _GUARD_TOS_UNICODE, _GUARD_NOS_UNICODE, notStr,
      _BINARY_OP_INPLACE_ADD_UNICODE, getNext, hco, hi, getLocal, hcur, hb]
  · subst hl hr
    exact generic_binop e regs rest _ _ _ (hom.add_str _ _ _ _ _ hop)
  · subst hl hr heq
    simp only [execOp]
    apply withDeopt_ok
    have hco := getCode_ok (P := e.P) (r := regs) hc
    bc_simp [BINARY_OP_INPLACE_ADD_UNICODE, _GUARD_TOS_UNICODE, _GUARD_NOS_UNICODE, notStr,
      _BINARY_OP_INPLACE_ADD_UNICODE, getNext, hco, hi, getLocal, hcur, setLocal]

/-! ## `DELETE_NAME` masks every exception -/

/-- An exception other than `KeyError` that the locals mapping's `__delitem__` raises reaches the
caller, as it does from `LOAD_NAME` (`_PyEval_LoadName` treats only `KeyError` as absent, through
`PyMapping_GetOptionalItem`) and from `del m[k]` (`DELETE_SUBSCR`): here, a `ValueError`. False:
`DELETE_NAME` (`Python/bytecodes.c:2027-2033`) replaces whatever `PyObject_DelItem` raised with
`NameError`, so a `ValueError` (and a `KeyboardInterrupt` or `MemoryError` alike) from the mapping
is lost, and with frozendict globals at module level `del x` reports a defined `x` as not defined. -/
def DeleteNamePropagates : Prop := ∀ (e : Env) (regs : Regs) (stack : List Val) (c : Code) (name : String)
    (a : Addr) (rt : Rt) (i : InstObj),
  e.P[regs.frame.code]? = some c → c.names[e.oparg]? = some name → regs.frame.locals ≠ .null →
  e.om.delItem e.ctx regs.frame.locals (.str name) regs.rt = .error (.exc (.ref a)) rt →
  rt.heap[a]? = some (.inst i) → i.cls = .cls "ValueError" →
  execOp e .DELETE_NAME ⟨regs, stack⟩ = .error (.exc (.ref a)) ⟨{ regs with rt := rt }, stack⟩

/-- Locals that are a mapping whose `__delitem__` raises `ValueError('boom')`. -/
def delNameEnv : Env :=
  { P := #[{ names := #["x"] }],
    om := { Proto.mkOM #[] 0 with delItem := fun _ _ _ => raiseS "ValueError" "boom" },
    ctx := ⟨fun _ _ => throw .fuel⟩, opcode := .DELETE_NAME, oparg := 0, this := 0 }
def delNameRegs : Regs := { rt := { heap := #[.dict {}] }, frame := { code := 0, locals := .ref 0 } }

def errAddr {σ α : Type} : EStateM.Result Err σ α → Nat
  | .error (.exc (.ref k)) _ => k
  | _ => 0
def resRt : EStateM.Result Err Rt Unit → Rt
  | .error _ r => r
  | .ok _ r => r

theorem deleteNamePropagates_refuted : ¬DeleteNamePropagates := by
  intro h
  let r := delNameEnv.om.delItem delNameEnv.ctx (.ref 0) (.str "x") delNameRegs.rt
  have h1 := h delNameEnv delNameRegs [] _ "x" (errAddr r) (resRt r)
    { cls := .cls "ValueError", exc := some { args := .ref 1, value := .none } } rfl rfl (by decide) rfl rfl rfl
  have h2 := congrArg errAddr h1
  revert h2
  decide

end PyLean.Bytecode

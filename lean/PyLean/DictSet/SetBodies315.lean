import PyLean.DictSet.SetInterIter
import PyLean.DictSet.SetSlots315

/-!
Whole-body theorems for the entry points of `Objects/setobject.c` (CPython 3.15.2) that `SetSlots315`
and `SetOps` model: every path of each function, for every key protocol (`__hash__` and `__eq__` are
world-threaded `Proto` calls that may raise and may change any set in the state), every argument and
every iterator script, with the callee's result as the hypothesis and the function's result as the
conclusion. Where the callee's honest behaviour is already pinned (`SetMergeRefines`,
`SetInterRefines`, `SetSubsetRefines`, ...), the docstring says so; where it is cheap, the honest
answer is proven here too. Line numbers refer to `Objects/setobject.c` of 3.15.2.
-/

namespace PyLean.DictSet

open PyLean

section Helpers
variable {K : Type} [DecidableEq K] (P : Proto K (SetObj K))

theorem setUpdate_anySet {other : SetArg K} {o : SetObj K} (h : other.anySet = some o) :
    setUpdate P other = setMerge P o := by
  cases other with
  | set s => simp only [SetArg.anySet, Option.some.injEq] at h; subst h; rfl
  | sub s it => simp only [SetArg.anySet, Option.some.injEq] at h; subst h; rfl
  | dict d => simp [SetArg.anySet] at h
  | iter it => simp [SetArg.anySet] at h
  | live it => simp [SetArg.anySet] at h

end Helpers

/-! ## `set_or`, `set_ior`, `set_union_impl` -/

/-- `set_or` (:1673-1693), for every key protocol and argument: when `self` or `other` is not a set
(`PyAnySet_Check`), `NotImplemented`, before anything runs (:1678-1679); otherwise `set_copy(self)`
(:1681), whose failure is the result; `self | self` is that copy (:1685-1687); otherwise
`set_update_local(result, other)` (:1688), which for a set argument is `set_merge_lock_held` over
its table (never its type's `__iter__`), on the new result with `self` among the reachable sets, and
the result or the exception in the state it left (:1688-1692). The copy is `SetCopyRefines` and the
merge `SetMergeRefines`. -/
def SetOrSlotBody : Prop :=
  ∀ (K : Type) [DecidableEq K] (P : Proto K (SetObj K)) (other : SetArg K) (id : Nat) (so : SetObj K),
    setOrSlot P false other id so = (.ok none, so) ∧
    (other.anySet = none → setOrSlot P true other id so = (.ok none, so)) ∧
    (∀ o, other.anySet = some o →
      (∀ e s, setCopy P id so = (.error e, s) → setOrSlot P true other id so = (.error e, s)) ∧
      (∀ r s, setCopy P id so = (.ok r, s) →
        (o.ident = so.ident → setOrSlot P true other id so = (.ok (some r), s)) ∧
        (o.ident ≠ so.ident → setOrSlot P true other id so =
          match onResult r (setMerge P o) s with
          | (.ok x, s') => (.ok (some x.2), s')
          | (.error e, s') => (.error e, s'))))
theorem setOrSlotBody_proven : SetOrSlotBody := by
  intro K _ P other id so
  refine ⟨by simp [setOrSlot, M.bind_run], fun h => by simp [setOrSlot, M.bind_run, h], fun o ho => ?_⟩
  refine ⟨fun e s hc => ?_, fun r s hc => ⟨fun hi => ?_, fun hi => ?_⟩⟩
  · simp [setOrSlot, M.bind_run, ho, hc]
  · simp [setOrSlot, M.bind_run, ho, hc, hi]
  · have hi' : ¬ so.ident = o.ident := fun h => hi h.symm
    simp only [setOrSlot, Bool.not_true, Bool.false_eq_true, ite_false, M.bind_run, ho, M.get_run, hc,
      beq_iff_eq, hi', setUpdate_anySet P ho]
    cases onResult r (setMerge P o) s with
    | mk x s' => cases x <;> rfl

/-- `set_ior` (:1695-1706), for every key protocol and argument: `NotImplemented` (`false`) unless
`other` is a set (:1698-1699); then `set_update_internal(so, other)` (:1702), which for a set is
`set_merge_lock_held` over its table (`SetUpdateInternalBody`), and `so` itself (`true`) or the
exception, in the state the merge left. -/
def SetIorSlotBody : Prop :=
  ∀ (K : Type) [DecidableEq K] (P : Proto K (SetObj K)) (other : SetArg K) (so : SetObj K),
    (other.anySet = none → setIorSlot P other so = (.ok false, so)) ∧
    (∀ o, other.anySet = some o →
      setIorSlot P other so =
        match setMerge P o so with
        | (.ok _, s) => (.ok true, s)
        | (.error e, s) => (.error e, s))
theorem setIorSlotBody_proven : SetIorSlotBody := by
  intro K _ P other so
  refine ⟨fun h => by simp [setIorSlot, h], fun o ho => ?_⟩
  simp only [setIorSlot, ho, M.bind_run, setUpdate_anySet P ho]
  cases setMerge P o so with
  | mk x s => cases x <;> rfl

/-- `set_union_impl` (:1646-1671), for every key protocol and every list of arguments: the copy of
`so` (`make_new_set_basetype_untracked(Py_TYPE(so), so)`, which is `set_merge_lock_held` from `so`,
:1655-1656), whose failure is the result; then each argument in order (:1661-1668): `so` itself is
skipped (:1662-1663), anything else is `set_update_local(result, other)` on the result with `so`
reachable (:1664), and a failure ends the loop with that exception, in the state it left. -/
def SetUnionBody : Prop :=
  ∀ (K : Type) [DecidableEq K] (P : Proto K (SetObj K)) (others : List (SetArg K)) (id : Nat)
    (so : SetObj K),
    (∀ e s, setCopy P id so = (.error e, s) → setUnion P others id so = (.error e, s)) ∧
    (∀ r s, setCopy P id so = (.ok r, s) →
      setUnion P others id so = others.foldlM (unionStep P so.ident) r s) ∧
    (∀ (r s : SetObj K) (other : SetArg K) (rest : List (SetArg K)),
      ((∃ o, other.anySet = some o ∧ o.ident = so.ident) →
        (other :: rest).foldlM (unionStep P so.ident) r s = rest.foldlM (unionStep P so.ident) r s) ∧
      ((∀ o, other.anySet = some o → o.ident ≠ so.ident) →
        (other :: rest).foldlM (unionStep P so.ident) r s =
          match onResult r (setUpdate P other) s with
          | (.ok x, s') => rest.foldlM (unionStep P so.ident) x.2 s'
          | (.error e, s') => (.error e, s')))
theorem setUnionBody_proven : SetUnionBody := by
  intro K _ P others id so
  refine ⟨fun e s hc => ?_, fun r s hc => ?_, fun r s other rest => ⟨fun ⟨o, ho, hi⟩ => ?_, fun hn => ?_⟩⟩
  · simp [setUnion, M.bind_run, hc]
  · simp only [setUnion, M.bind_run, M.get_run, hc]
  · cases other with
    | set o' =>
      simp only [SetArg.anySet, Option.some.injEq] at ho; subst ho
      simp [List.foldlM_cons, unionStep, M.bind_run, hi]
    | sub o' it =>
      simp only [SetArg.anySet, Option.some.injEq] at ho; subst ho
      simp [List.foldlM_cons, unionStep, M.bind_run, hi]
    | dict d => simp [SetArg.anySet] at ho
    | iter it => simp [SetArg.anySet] at ho
    | live it => simp [SetArg.anySet] at ho
  · cases other with
    | set o' =>
      have hb : (o'.ident == so.ident) = false := by simpa [SetArg.anySet] using hn o' rfl
      simp only [List.foldlM_cons, unionStep, M.bind_run, hb, Bool.false_eq_true, ite_false]
      generalize onResult r (setUpdate P (.set o')) s = q
      rcases q with ⟨x, s'⟩
      cases x <;> rfl
    | sub o' it =>
      have hb : (o'.ident == so.ident) = false := by simpa [SetArg.anySet] using hn o' rfl
      simp only [List.foldlM_cons, unionStep, M.bind_run, hb, Bool.false_eq_true, ite_false]
      generalize onResult r (setUpdate P (.sub o' it)) s = q
      rcases q with ⟨x, s'⟩
      cases x <;> rfl
    | dict d =>
      simp only [List.foldlM_cons, unionStep, M.bind_run, Bool.false_eq_true, ite_false]
      generalize onResult r (setUpdate P (.dict d)) s = q
      rcases q with ⟨x, s'⟩
      cases x <;> rfl
    | iter it =>
      simp only [List.foldlM_cons, unionStep, M.bind_run, Bool.false_eq_true, ite_false]
      generalize onResult r (setUpdate P (.iter it)) s = q
      rcases q with ⟨x, s'⟩
      cases x <;> rfl
    | live it =>
      simp only [List.foldlM_cons, unionStep, M.bind_run, Bool.false_eq_true, ite_false]
      generalize onResult r (setUpdate P (.live it)) s = q
      rcases q with ⟨x, s'⟩
      cases x <;> rfl

/-! ## `set_and`, `set_iand`, `set_intersection_multi_impl`, `set_intersection_update(_multi)`,
`set_swap_bodies` -/

/-- `set_swap_bodies` (:1511-1568), seen from `a`, the set that stays: it takes `b`'s `fill`,
`used`, `mask` and table (:1525-1538; `b`'s small table is copied into `a`'s own, :1540-1549), keeps
its identity, type and the sets it can reach, and the hash is `b`'s when both are frozensets
(`PyType_IsSubtype(..., &PyFrozenSet_Type)`, :1551-1555), otherwise `-1` (:1556-1558). Scope: `b`
is the temporary of every caller, dropped at once, so what it receives is not kept. -/
def SetSwapBodiesSpec : Prop :=
  ∀ (K : Type) (a b : SetObj K),
    let r := setSwapBodies a b
    r.table = b.table ∧ r.used = b.used ∧ r.fill = b.fill ∧ r.mask = b.mask ∧
    r.tableId = b.tableId ∧ r.ident = a.ident ∧ r.frozen = a.frozen ∧ r.exact = a.exact ∧
    r.tname = a.tname ∧ r.peers = a.peers ∧
    r.hash = (if a.frozen && b.frozen then b.hash else -1)
theorem setSwapBodiesSpec_proven : SetSwapBodiesSpec := by
  intro K a b
  simp [setSwapBodies]

/-- `set_and` (:1866-1879), for every key protocol and argument: `NotImplemented` unless both
operands are sets (:1869-1870), then `set_intersection(so, other)` (:1875), whose paths are
`SetIntersectionBranches` (two sets: `SetInterRefines`). -/
def SetAndSlotBody : Prop :=
  ∀ (K : Type) [DecidableEq K] (P : Proto K (SetObj K)) (other : SetArg K) (id : Nat) (so : SetObj K),
    setAndSlot P false other id so = (.ok none, so) ∧
    (other.anySet = none → setAndSlot P true other id so = (.ok none, so)) ∧
    (∀ o, other.anySet = some o →
      setAndSlot P true other id so =
        match setIntersection P other id so with
        | (.ok r, s) => (.ok (some r), s)
        | (.error e, s) => (.error e, s))
theorem setAndSlotBody_proven : SetAndSlotBody := by
  intro K _ P other id so
  refine ⟨by simp [setAndSlot, M.bind_run], fun h => by simp [setAndSlot, M.bind_run, h], fun o ho => ?_⟩
  simp only [setAndSlot, Bool.not_true, Bool.false_eq_true, ite_false, M.bind_run, ho]
  cases setIntersection P other id so with
  | mk x s => cases x <;> rfl

/-- `set_intersection_update` (:1828-1839) and `set_iand` (:1881-1898), for every key protocol and
argument: `set_intersection(so, other)`, whose failure is the result with nothing swapped; otherwise
its result's body is swapped into `so` (`set_swap_bodies`, `SetSwapBodiesSpec`) in the state the
intersection left. `set_iand` answers `NotImplemented` (`false`) for an argument that is not a set
(:1886-1887) and otherwise does that and returns `so` (`true`). -/
def SetIntersectionUpdateBody : Prop :=
  ∀ (K : Type) [DecidableEq K] (P : Proto K (SetObj K)) (other : SetArg K) (id : Nat) (so : SetObj K),
    (∀ e s, setIntersection P other id so = (.error e, s) →
      setIntersectionUpdate P other id so = (.error e, s)) ∧
    (∀ tmp s, setIntersection P other id so = (.ok tmp, s) →
      setIntersectionUpdate P other id so = (.ok (), setSwapBodies s tmp)) ∧
    (other.anySet = none → setIandSlot P other id so = (.ok false, so)) ∧
    (∀ o, other.anySet = some o →
      setIandSlot P other id so =
        match setIntersectionUpdate P other id so with
        | (.ok _, s) => (.ok true, s)
        | (.error e, s) => (.error e, s))
theorem setIntersectionUpdateBody_proven : SetIntersectionUpdateBody := by
  intro K _ P other id so
  refine ⟨fun e s h => ?_, fun tmp s h => ?_, fun h => ?_, fun o ho => ?_⟩
  · simp [setIntersectionUpdate, M.bind_run, h]
  · simp [setIntersectionUpdate, M.bind_run, h]
  · simp [setIandSlot, h]
  · simp only [setIandSlot, ho, M.bind_run]
    cases setIntersectionUpdate P other id so with
    | mk x s => cases x <;> rfl

/-- `set_intersection_multi_impl` (:1801-1826), for every key protocol and list of arguments: with
none, `set_copy(so)` (:1808-1810), a new set also for a frozenset; otherwise
`set_intersection(so, others[0])`, then for each further argument `set_intersection(result,
other)` on the last result (the result in focus, `so` reachable), each failure the result
(:1812-1825). `set_intersection_update_multi_impl` (:1849-1864) swaps that result's body into `so`,
or fails with nothing swapped. -/
def SetIntersectionMultiBody : Prop :=
  ∀ (K : Type) [DecidableEq K] (P : Proto K (SetObj K)) (id : Nat) (so : SetObj K),
    setIntersectionMulti P [] id so = setCopy P id so ∧
    (∀ first rest,
      (∀ e s, setIntersection P first id so = (.error e, s) →
        setIntersectionMulti P (first :: rest) id so = (.error e, s)) ∧
      (∀ r s, setIntersection P first id so = (.ok r, s) →
        setIntersectionMulti P (first :: rest) id so = setIntersectionMulti.go P rest id r s)) ∧
    (∀ (id' : Nat) (r s : SetObj K), setIntersectionMulti.go P [] id' r s = (.ok r, s)) ∧
    (∀ (other : SetArg K) (t : List (SetArg K)) (id' : Nat) (r s : SetObj K),
      setIntersectionMulti.go P (other :: t) id' r s =
        match onResult r (setIntersection P other (tempId id')) s with
        | (.ok x, s') => setIntersectionMulti.go P t (tempId id') x.1 s'
        | (.error e, s') => (.error e, s')) ∧
    (∀ (others : List (SetArg K)),
      (∀ e s, setIntersectionMulti P others id so = (.error e, s) →
        setIntersectionUpdateMulti P others id so = (.error e, s)) ∧
      (∀ tmp s, setIntersectionMulti P others id so = (.ok tmp, s) →
        setIntersectionUpdateMulti P others id so = (.ok (), setSwapBodies s tmp)))
theorem setIntersectionMultiBody_proven : SetIntersectionMultiBody := by
  intro K _ P id so
  refine ⟨rfl, fun first rest => ⟨fun e s h => ?_, fun r s h => ?_⟩, fun id' r s => rfl,
    fun other t id' r s => ?_, fun others => ⟨fun e s h => ?_, fun tmp s h => ?_⟩⟩
  · simp [setIntersectionMulti, M.bind_run, h]
  · simp [setIntersectionMulti, M.bind_run, h]
  · simp only [setIntersectionMulti.go, M.bind_run]
    cases onResult r (setIntersection P other (tempId id')) s with
    | mk x s' => cases x <;> rfl
  · simp [setIntersectionUpdateMulti, M.bind_run, h]
  · simp [setIntersectionUpdateMulti, M.bind_run, h]

/-! ## `set_sub`, `set_isub`, difference -/

/-- `set_difference_update_internal` (:1970-2029), for every key protocol, argument and iterator
script: `so == other` clears `so` and returns at once (:1975-1976). A set (`PyAnySet_Check`, an
instance of a subclass with its own `__iter__` too) is walked by its table: when it has more than
eight times as many entries as `so` (:1986), `set_intersection(so, other)` replaces it and its
entries are discarded from `so`, otherwise `set_discard_entry` runs on each entry of the live other
(:1994-2004). Anything else goes through `PyObject_GetIter` and `set_discard_key` on each item, an
iterator that raises being the result (:2007-2022). After either, a table with more than a quarter
dummies is resized (:2025-2028, `setPurgeDummies`). Each failure is the result, in the state it left.
The honest set branch is `SetDiffUpdateRefines`. -/
def SetDiffUpdateBody : Prop :=
  ∀ (K : Type) [DecidableEq K] (P : Proto K (SetObj K)) (other : SetArg K) (id : Nat) (so : SetObj K),
    (∀ o, other.anySet = some o → o.ident = so.ident →
      setDifferenceUpdateInternal P other id so = (.ok (), setClearInternal so)) ∧
    (∀ o, other.anySet = some o → o.ident ≠ so.ident →
      setDifferenceUpdateInternal P other id so =
        (do withPeer o (setDiffUpdateSets P o id); setPurgeDummies) so) ∧
    (∀ o, (setDiffUpdateSets P o id so =
      if (so.live o.ident).used >>> 3 > so.used then
        (do let tmp ← setIntersection P (.set o) id; discardList P (setEntries tmp)) so
      else (do let _ ← setDiscardLoop P o.ident; pure ()) so)) ∧
    (other.anySet = none →
      setDifferenceUpdateInternal P other id so =
        (do
          other.toReIter.getIter
          let _ ← forIter (fun key => do let _ ← setDiscardKey P key; return false) other.toReIter.steps
          setPurgeDummies) so)
theorem setDiffUpdateBody_proven : SetDiffUpdateBody := by
  intro K _ P other id so
  refine ⟨fun o ho hi => ?_, fun o ho hi => ?_, fun o => ?_, fun hn => ?_⟩
  · cases other with
    | set o' =>
      simp only [SetArg.anySet, Option.some.injEq] at ho; subst ho
      simp [setDifferenceUpdateInternal, M.bind_run, hi]
    | sub o' it =>
      simp only [SetArg.anySet, Option.some.injEq] at ho; subst ho
      simp [setDifferenceUpdateInternal, M.bind_run, hi]
    | _ => simp [SetArg.anySet] at ho
  · cases other with
    | set o' =>
      simp only [SetArg.anySet, Option.some.injEq] at ho; subst ho
      simp [setDifferenceUpdateInternal, M.bind_run, hi]
    | sub o' it =>
      simp only [SetArg.anySet, Option.some.injEq] at ho; subst ho
      simp [setDifferenceUpdateInternal, M.bind_run, hi]
    | _ => simp [SetArg.anySet] at ho
  · simp only [setDiffUpdateSets, M.bind_run, M.get_run]
    split <;> rfl
  · cases other with
    | set o' => simp [SetArg.anySet] at hn
    | sub o' it => simp [SetArg.anySet] at hn
    | _ => simp [setDifferenceUpdateInternal, M.bind_run]

/-- `set_difference_update_impl` (:2039-2057), for every key protocol and list: each argument in
order through `set_difference_update_internal`, the first failure the result. -/
def SetDiffUpdateMultiBody : Prop :=
  ∀ (K : Type) [DecidableEq K] (P : Proto K (SetObj K)) (id : Nat) (so : SetObj K),
    setDifferenceUpdateMulti P [] id so = (.ok (), so) ∧
    ∀ (other : SetArg K) (rest : List (SetArg K)),
      (∀ e s, setDifferenceUpdateInternal P other id so = (.error e, s) →
        setDifferenceUpdateMulti P (other :: rest) id so = (.error e, s)) ∧
      (∀ s, setDifferenceUpdateInternal P other id so = (.ok (), s) →
        setDifferenceUpdateMulti P (other :: rest) id so = setDifferenceUpdateMulti P rest id s)
theorem setDiffUpdateMultiBody_proven : SetDiffUpdateMultiBody := by
  intro K _ P id so
  refine ⟨rfl, fun other rest => ⟨fun e s h => ?_, fun s h => ?_⟩⟩
  · simp [setDifferenceUpdateMulti, M.bind_run, h]
  · simp [setDifferenceUpdateMulti, M.bind_run, h]

/-- `set_copy_and_difference_untracked` (:2059-2071), `set_difference_untracked` (:2073-2147) and
`set_difference_multi_impl` (:2158-2190), for every key protocol, argument and iterator script.

* Copy and difference: `set_copy_untracked_lock_held(so)`, whose failure is the result, then
  `set_difference_update_internal(result, other)` on the copy, with `so` reachable; the copy or the
  exception.
* `set_difference_untracked`: an argument that is neither a set nor an exact dict or frozendict
  (:2083-2091) is copy and difference; so is one whose size is under a quarter of `so`'s
  (`PySet_GET_SIZE(so) >> 2 > other_size`, :2095-2097). Otherwise a new set of `so`'s base type is
  filled with the keys of `so`, walked by `set_next` on `so` as it stands, that the dict does not
  hold by `_PyDict_Contains_KnownHash` (:2103-2124), or that the other set does not hold by
  `set_contains_entry` (:2127-2145), with the stored hash.
* `set_difference_multi_impl`: with no argument a copy (:2165-2167); otherwise
  `set_difference_untracked(so, others[0])` and then `set_difference_update_internal(result, other)`
  for each further argument on the result, the first failure the result (:2169-2189). -/
def SetDifferenceBody : Prop :=
  ∀ (K : Type) [DecidableEq K] (P : Proto K (SetObj K)) (other : SetArg K) (id : Nat) (so : SetObj K),
    ((∀ e s, setCopy P id so = (.error e, s) → setCopyAndDifference P other id so = (.error e, s)) ∧
      (∀ r s, setCopy P id so = (.ok r, s) →
        setCopyAndDifference P other id so =
          match onResult r (setDifferenceUpdateInternal P other (tempId id)) s with
          | (.ok x, s') => (.ok x.2, s')
          | (.error e, s') => (.error e, s'))) ∧
    ((∀ it, other = .iter it → setDifference P other id so = setCopyAndDifference P other id so) ∧
      (∀ it, other = .live it → setDifference P other id so = setCopyAndDifference P other id so) ∧
      (∀ d : DictArg K, other = .dict d → so.used >>> 2 > d.size →
        setDifference P other id so = setCopyAndDifference P other id so) ∧
      (∀ o, other.anySet = some o → so.used >>> 2 > o.used →
        setDifference P other id so = setCopyAndDifference P other id so) ∧
      (∀ d : DictArg K, other = .dict d → ¬ so.used >>> 2 > d.size →
        setDifference P other id so =
          (do
            let r ← onResult (newBasetype so.toSetBody id) (do
              let s ← M.get
              forNext so.ident (fun key hash => do
                let rv ← d.contains key hash
                if !rv then setAddEntry P key hash
                return false) (setLoopFuel s so.ident) 0)
            return r.2) so) ∧
      (∀ o, other.anySet = some o → ¬ so.used >>> 2 > o.used →
        setDifference P other id so = withPeer o (setDifferenceSets P o id) so)) ∧
    (setDifferenceMulti P [] id so = setCopy P id so ∧
      ∀ rest : List (SetArg K),
        (∀ e s, setDifference P other id so = (.error e, s) →
          setDifferenceMulti P (other :: rest) id so = (.error e, s)) ∧
        (∀ r s, setDifference P other id so = (.ok r, s) →
          setDifferenceMulti P (other :: rest) id so =
            match onResult r (setDifferenceUpdateMulti P rest (tempId id)) s with
            | (.ok x, s') => (.ok x.2, s')
            | (.error e, s') => (.error e, s')))
theorem setDifferenceBody_proven : SetDifferenceBody := by
  intro K _ P other id so
  refine ⟨⟨fun e s h => ?_, fun r s h => ?_⟩,
    ⟨fun it h => ?_, fun it h => ?_, fun d h hb => ?_, fun o ho hb => ?_, fun d h hb => ?_,
      fun o ho hb => ?_⟩, ⟨rfl, fun rest => ⟨fun e s h => ?_, fun r s h => ?_⟩⟩⟩
  · simp [setCopyAndDifference, M.bind_run, h]
  · simp only [setCopyAndDifference, M.bind_run, h]
    cases onResult r (setDifferenceUpdateInternal P other (tempId id)) s with
    | mk x s' => cases x <;> rfl
  · subst h; simp [setDifference, M.bind_run]
  · subst h; simp [setDifference, M.bind_run]
  · subst h; simp [setDifference, M.bind_run, hb]
  · cases other with
    | set o' =>
      simp only [SetArg.anySet, Option.some.injEq] at ho; subst ho
      simp [setDifference, M.bind_run, hb]
    | sub o' it =>
      simp only [SetArg.anySet, Option.some.injEq] at ho; subst ho
      simp [setDifference, M.bind_run, hb]
    | _ => simp [SetArg.anySet] at ho
  · subst h; simp [setDifference, M.bind_run, hb]
  · cases other with
    | set o' =>
      simp only [SetArg.anySet, Option.some.injEq] at ho; subst ho
      simp [setDifference, M.bind_run, hb]
    | sub o' it =>
      simp only [SetArg.anySet, Option.some.injEq] at ho; subst ho
      simp [setDifference, M.bind_run, hb]
    | _ => simp [SetArg.anySet] at ho
  · simp [setDifferenceMulti, M.bind_run, h]
  · simp only [setDifferenceMulti, M.bind_run, h]
    generalize onResult r (setDifferenceUpdateMulti P rest (tempId id)) s = q
    rcases q with ⟨x, s'⟩
    cases x <;> rfl

/-- `set_sub` (:2192-2207) and `set_isub` (:2209-2224), for every key protocol and argument:
`NotImplemented` unless the operands are sets (:2195-2196; `set_isub` tests only `other`,
:2212-2213); then `set_difference_untracked(so, other)` (`SetDifferenceBody`), or
`set_difference_update_internal(so, other)` and `so` itself (`SetDiffUpdateBody`); a failure is the
result. -/
def SetSubSlotBody : Prop :=
  ∀ (K : Type) [DecidableEq K] (P : Proto K (SetObj K)) (other : SetArg K) (id : Nat) (so : SetObj K),
    setSubSlot P false other id so = (.ok none, so) ∧
    (other.anySet = none →
      setSubSlot P true other id so = (.ok none, so) ∧ setIsubSlot P other id so = (.ok false, so)) ∧
    (∀ o, other.anySet = some o →
      setSubSlot P true other id so =
        (match setDifference P other id so with
         | (.ok r, s) => (.ok (some r), s)
         | (.error e, s) => (.error e, s)) ∧
      setIsubSlot P other id so =
        (match setDifferenceUpdateInternal P other id so with
         | (.ok _, s) => (.ok true, s)
         | (.error e, s) => (.error e, s)))
theorem setSubSlotBody_proven : SetSubSlotBody := by
  intro K _ P other id so
  refine ⟨by simp [setSubSlot, M.bind_run], fun h => ⟨by simp [setSubSlot, M.bind_run, h],
    by simp [setIsubSlot, h]⟩, fun o ho => ⟨?_, ?_⟩⟩
  · simp only [setSubSlot, Bool.not_true, Bool.false_eq_true, ite_false, M.bind_run, ho]
    cases setDifference P other id so with
    | mk x s => cases x <;> rfl
  · simp only [setIsubSlot, ho, M.bind_run]
    cases setDifferenceUpdateInternal P other id so with
    | mk x s => cases x <;> rfl

/-! ## Symmetric difference -/

/-- `set_symmetric_difference_update_dict` (:2226-2255), `set_symmetric_difference_update_impl`
(:2294-2334) and `set_ixor` (:2377-2391), for every key protocol, argument and script.

* `so ^= so` and `so.symmetric_difference_update(so)` clear `so` (`Py_Is`, :2298-2300), for a set
  subclass as well.
* An exact dict or frozendict (:2303-2312): its `_PyDict_Next` walk, each `(key, hash)` discarded
  from `so` by `set_discard_entry` and, when not found, added by `set_add_entry`, with the dict's
  stored hash and no call of `__hash__` (:2239-2253); a failure ends the walk.
* Another set (:2313-2317): `set_symmetric_difference_update_set` over its live table
  (`SetSymUpdateRefines`).
* Anything else: a new set of `so`'s base type is built from it (`make_new_set_basetype`,
  :2319-2322, which runs its `__iter__` and hashes each item), and then that set's entries are
  stepped through as for a set (:2324-2328); a failure while building changes nothing in `so`.
* `set_ixor`: `NotImplemented` unless `other` is a set (:2382-2383), then the above and `so`. -/
def SetSymUpdateBody : Prop :=
  ∀ (K : Type) [DecidableEq K] (P : Proto K (SetObj K)) (other : SetArg K) (id : Nat) (so : SetObj K),
    (∀ o, other.anySet = some o → o.ident = so.ident →
      setSymmetricDifferenceUpdate P other id so = (.ok (), setClearInternal so)) ∧
    (∀ o, other.anySet = some o → o.ident ≠ so.ident →
      setSymmetricDifferenceUpdate P other id so = withPeer o (symDiffSet P o.ident) so) ∧
    (∀ d : DictArg K, other = .dict d →
      setSymmetricDifferenceUpdate P other id so = forWalk (symDiffStep P) d.walk so) ∧
    (∀ (key : K) (hash : Int) (s : SetObj K),
      (∀ e s', setDiscardEntry P key hash s = (.error e, s') → symDiffStep P key hash s = (.error e, s')) ∧
      (∀ s', setDiscardEntry P key hash s = (.ok true, s') → symDiffStep P key hash s = (.ok (), s')) ∧
      (∀ s', setDiscardEntry P key hash s = (.ok false, s') →
        symDiffStep P key hash s = setAddEntry P key hash s')) ∧
    (other.anySet = none → (∀ d, other ≠ .dict d) →
      (∀ e s, onResult (newBasetype so.toSetBody id) (setUpdate P other) so = (.error e, s) →
        setSymmetricDifferenceUpdate P other id so = (.error e, s)) ∧
      (∀ x s, onResult (newBasetype so.toSetBody id) (setUpdate P other) so = (.ok x, s) →
        setSymmetricDifferenceUpdate P other id so = symList P (setEntries x.2) s)) ∧
    (other.anySet = none → setIxorSlot P other id so = (.ok false, so)) ∧
    (∀ o, other.anySet = some o →
      setIxorSlot P other id so =
        match setSymmetricDifferenceUpdate P other id so with
        | (.ok _, s) => (.ok true, s)
        | (.error e, s) => (.error e, s))
theorem setSymUpdateBody_proven : SetSymUpdateBody := by
  intro K _ P other id so
  refine ⟨fun o ho hi => ?_, fun o ho hi => ?_, fun d h => ?_, fun key hash s => ⟨fun e s' h => ?_,
    fun s' h => ?_, fun s' h => ?_⟩, fun hn hd => ⟨fun e s h => ?_, fun x s h => ?_⟩, fun h => ?_,
    fun o ho => ?_⟩
  · cases other with
    | set o' =>
      simp only [SetArg.anySet, Option.some.injEq] at ho; subst ho
      simp [setSymmetricDifferenceUpdate, M.bind_run, hi]
    | sub o' it =>
      simp only [SetArg.anySet, Option.some.injEq] at ho; subst ho
      simp [setSymmetricDifferenceUpdate, M.bind_run, hi]
    | _ => simp [SetArg.anySet] at ho
  · cases other with
    | set o' =>
      simp only [SetArg.anySet, Option.some.injEq] at ho; subst ho
      simp [setSymmetricDifferenceUpdate, M.bind_run, hi]
    | sub o' it =>
      simp only [SetArg.anySet, Option.some.injEq] at ho; subst ho
      simp [setSymmetricDifferenceUpdate, M.bind_run, hi]
    | _ => simp [SetArg.anySet] at ho
  · subst h; simp [setSymmetricDifferenceUpdate, M.bind_run]
  · simp [symDiffStep, M.bind_run, h]
  · simp [symDiffStep, M.bind_run, h]
  · simp [symDiffStep, M.bind_run, h]
  · cases other with
    | set o' => simp [SetArg.anySet] at hn
    | sub o' it => simp [SetArg.anySet] at hn
    | dict d => exact absurd rfl (hd d)
    | iter it => simp [setSymmetricDifferenceUpdate, M.bind_run, h]
    | live it => simp [setSymmetricDifferenceUpdate, M.bind_run, h]
  · cases other with
    | set o' => simp [SetArg.anySet] at hn
    | sub o' it => simp [SetArg.anySet] at hn
    | dict d => exact absurd rfl (hd d)
    | iter it => simp [setSymmetricDifferenceUpdate, M.bind_run, h]
    | live it => simp [setSymmetricDifferenceUpdate, M.bind_run, h]
  · simp [setIxorSlot, h]
  · simp only [setIxorSlot, ho, M.bind_run]
    cases setSymmetricDifferenceUpdate P other id so with
    | mk x s => cases x <;> rfl

/-- `set_symmetric_difference_impl` (:2347-2366) and `set_xor` (:2368-2375), for every key protocol
and argument: a new set of `so`'s base type, filled from `other` by `set_update_lock_held` (a set by
its table, a dict by its walk, anything else by its `__iter__`, :2356-2359), then
`set_symmetric_difference_update_set(result, so)`, which steps through `so`'s live table
(:2360-2363); the result, or the first failure, with `so` reachable throughout. `set_xor` answers
`NotImplemented` unless both operands are sets (:2371-2372). -/
def SetSymDiffBody : Prop :=
  ∀ (K : Type) [DecidableEq K] (P : Proto K (SetObj K)) (other : SetArg K) (id : Nat) (so : SetObj K),
    (setSymmetricDifference P other id so =
      match onResult (newBasetype so.toSetBody id) (do setUpdate P other; symDiffSet P so.ident) so with
      | (.ok x, s) => (.ok x.2, s)
      | (.error e, s) => (.error e, s)) ∧
    setXorSlot P false other id so = (.ok none, so) ∧
    (other.anySet = none → setXorSlot P true other id so = (.ok none, so)) ∧
    (∀ o, other.anySet = some o →
      setXorSlot P true other id so =
        match setSymmetricDifference P other id so with
        | (.ok r, s) => (.ok (some r), s)
        | (.error e, s) => (.error e, s))
theorem setSymDiffBody_proven : SetSymDiffBody := by
  intro K _ P other id so
  refine ⟨?_, by simp [setXorSlot, M.bind_run], fun h => by simp [setXorSlot, M.bind_run, h],
    fun o ho => ?_⟩
  · simp only [setSymmetricDifference, M.bind_run, M.get_run]
    cases onResult (newBasetype so.toSetBody id) (do setUpdate P other; symDiffSet P so.ident) so with
    | mk x s => cases x <;> rfl
  · simp only [setXorSlot, Bool.not_true, Bool.false_eq_true, ite_false, M.bind_run, ho]
    cases setSymmetricDifference P other id so with
    | mk x s => cases x <;> rfl

/-! ## `issubset`, `issuperset`, `set_richcompare` -/

/-- `set_issubset_impl` (:2403-2436) and `set_issuperset_impl` (:2448-2477), for every key protocol,
argument and iterator script.

* `issubset` with a set (`PyAnySet_Check`, :2410): `False` at once when `so` is larger
  (:2420-2421, sizes as they stand); otherwise `set_next` over `so` as it stands, each key looked up
  by `set_contains_entry` in the other with its stored hash, `False` at the first miss, an error the
  result (:2423-2435). The honest answer is `SetSubsetRefines`.
* `issubset` with anything else: `set_intersection(so, other)`, then whether its size is the size
  of `so` as it stands after (:2410-2418).
* `issuperset` with a set: `set_issubset(other, so)` (:2452-2454), the set in focus.
* `issuperset` with anything else: `PyObject_GetIter`, then `set_contains_key` on each item,
  `False` at the first item not held, an iterator error the result, else `True` (:2456-2476). -/
def SetIssubsetSupersetBody : Prop :=
  ∀ (K : Type) [DecidableEq K] (P : Proto K (SetObj K)) (other : SetArg K) (id : Nat) (so : SetObj K),
    (∀ o, other.anySet = some o → setIssubset P other id so = withPeer o (setSubsetSets P o) so) ∧
    (∀ o : SetObj K, setSubsetSets P o so =
      if so.used > (so.live o.ident).used then (.ok false, so)
      else match forNext so.ident (fun key hash => do
          let rv ← onSet o.ident (setContainsEntry P key hash)
          return !rv) (setLoopFuel so so.ident) 0 so with
        | (.ok miss, s) => (.ok (!miss), s)
        | (.error e, s) => (.error e, s)) ∧
    (other.anySet = none →
      (∀ e s, setIntersection P other id so = (.error e, s) → setIssubset P other id so = (.error e, s)) ∧
      (∀ tmp s, setIntersection P other id so = (.ok tmp, s) →
        setIssubset P other id so = (.ok (tmp.used == s.used), s))) ∧
    (∀ o, other.anySet = some o →
      setIssuperset P other id so = withPeer o (onSet o.ident (setIssubset P (.set so) id)) so) ∧
    (other.anySet = none →
      setIssuperset P other id so =
        (do
          other.toReIter.getIter
          let miss ← forIter (fun key => do
            let rv ← setContainsKey P key
            return !rv) other.toReIter.steps
          return !miss) so)
theorem setIssubsetSupersetBody_proven : SetIssubsetSupersetBody := by
  intro K _ P other id so
  refine ⟨fun o ho => ?_, fun o => ?_, fun hn => ⟨fun e s h => ?_, fun tmp s h => ?_⟩, fun o ho => ?_,
    fun hn => ?_⟩
  · cases other with
    | set o' =>
      simp only [SetArg.anySet, Option.some.injEq] at ho; subst ho
      simp [setIssubset, M.bind_run]
    | sub o' it =>
      simp only [SetArg.anySet, Option.some.injEq] at ho; subst ho
      simp [setIssubset, M.bind_run]
    | _ => simp [SetArg.anySet] at ho
  · simp only [setSubsetSets, M.bind_run, M.get_run]
    split
    · rfl
    · rw [M.bind_run]
      generalize forNext so.ident _ _ 0 so = q
      rcases q with ⟨x, s⟩
      cases x <;> rfl
  · cases other with
    | set o' => simp [SetArg.anySet] at hn
    | sub o' it => simp [SetArg.anySet] at hn
    | _ => simp [setIssubset, M.bind_run, h]
  · cases other with
    | set o' => simp [SetArg.anySet] at hn
    | sub o' it => simp [SetArg.anySet] at hn
    | _ => simp [setIssubset, M.bind_run, h]
  · cases other with
    | set o' =>
      simp only [SetArg.anySet, Option.some.injEq] at ho; subst ho
      simp [setIssuperset, M.bind_run]
    | sub o' it =>
      simp only [SetArg.anySet, Option.some.injEq] at ho; subst ho
      simp [setIssuperset, M.bind_run]
    | _ => simp [SetArg.anySet] at ho
  · cases other with
    | set o' => simp [SetArg.anySet] at hn
    | sub o' it => simp [SetArg.anySet] at hn
    | _ => simp [setIssuperset, M.bind_run]

section Superset
variable {K : Type} [DecidableEq K] {P : Proto K (SetObj K)} {hf : K → Int} {eqv : K → K → Bool}
  {so : SetObj K}

theorem forIter_missing (H : HonestSet P hf eqv) (w : SetWF hf eqv so) (tail : List (SM K (Option K))) :
    ∀ items : List K,
      forIter (fun key => do let rv ← setContainsKey P key; return !rv)
          (items.map (fun x => pure (some x)) ++ tail) so =
        if items.all (fun x => (setKeys so).any (eqv · x)) then
          forIter (fun key => do let rv ← setContainsKey P key; return !rv) tail so
        else (.ok true, so) := by
  intro items
  induction items with
  | nil => simp
  | cons x rest ih =>
    simp only [List.map_cons, List.cons_append, forIter, M.bind_run, M.pure_run, setContains_spec H w x,
      List.all_cons]
    by_cases hx : (setKeys so).any (eqv · x) = true
    · simp only [hx, Bool.not_true, Bool.false_eq_true, ite_false, Bool.true_and]
      exact ih
    · have hx' : (setKeys so).any (eqv · x) = false := by simpa using hx
      simp [hx']

end Superset

/-- `set_issuperset_impl` with an iterable that is not a set (:2456-2476), for an honest key
protocol, from a well-formed set, with an iterable whose `__iter__` may fail and whose iteration may
end with an exception: a failed `__iter__` is the result; an item the set does not hold answers
`False` at once, before any later failure; otherwise the iterator's exception, if any, else `True`.
The set does not change. -/
def SetIssupersetIterRefines : Prop :=
  ∀ (K : Type) [DecidableEq K] (P : Proto K (SetObj K)) (hf : K → Int) (eqv : K → K → Bool),
    HonestSet P hf eqv → ∀ (so : SetObj K) (it : Iterable K) (id : Nat), SetWF hf eqv so →
      setIssuperset P (.iter it) id so =
        (match it.getIter with
         | some e => .error e
         | none =>
           if it.items.all (fun x => (setKeys so).any (eqv · x)) then
             match it.stop with
             | some e => .error e
             | none => .ok true
           else .ok false, so)
theorem setIssupersetIterRefines_proven : SetIssupersetIterRefines := by
  intro K _ P hf eqv H so it id w
  cases hg : it.getIter with
  | some e => simp [setIssuperset, SetArg.toReIter, ReIter.ofIterable, hg, M.bind_run]
  | none =>
    simp only [setIssuperset, SetArg.toReIter, ReIter.ofIterable, hg, M.bind_run, M.pure_run, M.get_run]
    rw [forIter_missing H w]
    cases ha : it.items.all (fun x => (setKeys so).any (eqv · x)) with
    | false => simp
    | true =>
      cases hs : it.stop with
      | none => simp [forIter]
      | some e => simp [forIter, M.bind_run]

/-- `set_richcompare` (:2479-2521), for every key protocol and operand: `NotImplemented` unless `w`
is a set (:2486-2487); then `==` is `False` for different sizes (:2491-2492) and for two cached
hashes that differ (:2493-2496), otherwise `set_issubset(v, w)` (:2497); `!=` negates `==` and
passes its error on (:2498-2506); `<=` is `issubset`, `>=` is `issuperset`; `<` is `False` when `v`
is not smaller, else `issubset`; `>` is `False` when `v` is not larger, else `issuperset`
(:2507-2519). For two distinct well-formed sets and an honest protocol, `v <= w` is whether every
element of `v` equals one of `w` (`SetSubsetRefines`). -/
def SetRichcompareBody : Prop :=
  ∀ (K : Type) [DecidableEq K] (P : Proto K (SetObj K)) (w : SetArg K) (id : Nat) (so : SetObj K),
    (w.anySet = none → ∀ op, setRichcompareSlot P w op id so = (.ok none, so)) ∧
    (∀ o, w.anySet = some o →
      (∀ op, setRichcompareSlot P w op id so =
        match setRichcompare P o op id so with
        | (.ok b, s) => (.ok (some b), s)
        | (.error e, s) => (.error e, s)) ∧
      setRichcompare P o .eq id so =
        (if so.used ≠ o.used then (.ok false, so)
         else if so.hash ≠ -1 ∧ o.hash ≠ -1 ∧ so.hash ≠ o.hash then (.ok false, so)
         else setIssubset P (.set o) id so) ∧
      setRichcompare P o .ne id so =
        (match setRichcompare P o .eq id so with
         | (.ok b, s) => (.ok (!b), s)
         | (.error e, s) => (.error e, s)) ∧
      setRichcompare P o .le id so = setIssubset P (.set o) id so ∧
      setRichcompare P o .ge id so = setIssuperset P (.set o) id so ∧
      setRichcompare P o .lt id so =
        (if so.used ≥ o.used then (.ok false, so) else setIssubset P (.set o) id so) ∧
      setRichcompare P o .gt id so =
        (if so.used ≤ o.used then (.ok false, so) else setIssuperset P (.set o) id so))
theorem setRichcompareBody_proven : SetRichcompareBody := by
  intro K _ P w id so
  refine ⟨fun h op => by simp [setRichcompareSlot, h], fun o ho => ⟨fun op => ?_, ?_, ?_, rfl, rfl, ?_, ?_⟩⟩
  · simp only [setRichcompareSlot, ho, M.bind_run]
    generalize setRichcompare P o op id so = q
    rcases q with ⟨x, s⟩
    cases x <;> rfl
  · have e1 : ((so.used != o.used) = true) ↔ so.used ≠ o.used := by simp [bne_iff_ne]
    have e2 : ((so.hash != -1 && o.hash != -1 && so.hash != o.hash) = true) ↔
        (so.hash ≠ -1 ∧ o.hash ≠ -1 ∧ so.hash ≠ o.hash) := by
      simp [bne_iff_ne, Bool.and_eq_true, and_assoc]
    simp only [setRichcompare, M.bind_run, M.get_run]
    by_cases h1 : so.used ≠ o.used
    · rw [if_pos (e1.mpr h1), if_pos h1]; rfl
    · rw [if_neg (fun h => h1 (e1.mp h)), if_neg h1]
      by_cases h2 : so.hash ≠ -1 ∧ o.hash ≠ -1 ∧ so.hash ≠ o.hash
      · rw [if_pos (e2.mpr h2), if_pos h2]; rfl
      · rw [if_neg (fun h => h2 (e2.mp h)), if_neg h2]
  · simp only [setRichcompare, M.bind_run, M.get_run]
    cases hq : (if (so.used != o.used) = true then pure false
        else if (so.hash != -1 && o.hash != -1 && so.hash != o.hash) = true then pure false
        else setIssubset P (SetArg.set o) id : SM K Bool) so with
    | mk x s => cases x <;> rfl
  · simp only [setRichcompare, M.bind_run, M.get_run]
    by_cases h : so.used ≥ o.used
    · rw [if_pos h, if_pos h]; rfl
    · rw [if_neg h, if_neg h]
  · simp only [setRichcompare, M.bind_run, M.get_run]
    by_cases h : so.used ≤ o.used
    · rw [if_pos h, if_pos h]; rfl
    · rw [if_neg h, if_neg h]

/-! ## `set.add`, `set.remove`, `set.discard` -/

section AddRef
variable {K : Type} [DecidableEq K] (P : Proto K (SetObj K))

/-- The set half of `setAddEntryTakerefRC` is the walk of `setAddEntryAux` (row 253's model): the
count beside it changes nothing in the set. -/
theorem takerefRC_set (key : K) (hash : Int) : ∀ (n : Nat) (so : SetObj K) (r : Int),
    (setAddEntryTakerefRC P key hash n (so, r)).1 = (setAddEntryAux P key hash n so).1 ∧
    (setAddEntryTakerefRC P key hash n (so, r)).2.1 = (setAddEntryAux P key hash n so).2 := by
  intro n
  induction n with
  | zero => intro so r; exact ⟨rfl, rfl⟩
  | succ n ih =>
    intro so r
    cases hq : addOuter P key hash (setProbeFuel so.mask) (toU64 hash &&& so.mask) (toU64 hash) so.mask
        none so with
    | mk x s1 =>
      cases x with
      | error e =>
        simp [setAddEntryTakerefRC, setAddEntryAux, M.bind_run, RM.liftS, M.tryCatch, RM.ref, hq]
      | ok a =>
        cases a with
        | active =>
          simp [setAddEntryTakerefRC, setAddEntryAux, M.bind_run, RM.liftS, M.tryCatch, RM.ref, hq]
        | restart =>
          simp only [setAddEntryTakerefRC, setAddEntryAux, M.bind_run, RM.liftS, M.tryCatch, M.get_run, hq]
          exact ih s1 r
        | next fs m =>
          simp [setAddEntryTakerefRC, setAddEntryAux, M.bind_run, RM.liftS, M.tryCatch, M.unreachable, hq]
        | unused slot fs m =>
          cases fs with
          | none =>
            by_cases hc : (s1.fill + 1) * 5 < m * 3
            · simp [setAddEntryTakerefRC, setAddEntryAux, M.bind_run, RM.liftS, M.tryCatch, hq, hc]
            · simp [setAddEntryTakerefRC, setAddEntryAux, M.bind_run, RM.liftS, M.tryCatch, hq, hc]
          | some f =>
            cases hm : s1.mem f with
            | dummy =>
              simp [setAddEntryTakerefRC, setAddEntryAux, M.bind_run, RM.liftS, M.tryCatch, hq, hm]
            | null =>
              simp only [setAddEntryTakerefRC, setAddEntryAux, M.bind_run, RM.liftS, M.tryCatch,
                M.get_run, hq, hm]
              exact ih s1 r
            | active k h =>
              simp only [setAddEntryTakerefRC, setAddEntryAux, M.bind_run, RM.liftS, M.tryCatch,
                M.get_run, hq, hm]
              exact ih s1 r

/-- `comparison_error` (:332-334): the walk's exception, the handed reference dropped. -/
theorem takerefRC_error (key : K) (hash : Int) (n : Nat) (so s' : SetObj K) (r : Int) (e : PyExc)
    (he : addOuter P key hash (setProbeFuel so.mask) (toU64 hash &&& so.mask) (toU64 hash) so.mask
      none so = (.error e, s')) :
    setAddEntryTakerefRC P key hash (n + 1) (so, r) = (.error e, (s', r - 1)) := by
  simp [setAddEntryTakerefRC, M.bind_run, RM.liftS, M.tryCatch, RM.ref, he]
  omega

/-- `found_active` (:328-330): nothing stored, the handed reference dropped. -/
theorem takerefRC_active (key : K) (hash : Int) (n : Nat) (so s' : SetObj K) (r : Int)
    (he : addOuter P key hash (setProbeFuel so.mask) (toU64 hash &&& so.mask) (toU64 hash) so.mask
      none so = (.ok .active, s')) :
    setAddEntryTakerefRC P key hash (n + 1) (so, r) = (.ok (), (s', r - 1)) := by
  simp [setAddEntryTakerefRC, M.bind_run, RM.liftS, M.tryCatch, RM.ref, he]
  omega

/-- The first walk of `set_add_entry_takeref` on a well-formed set, for an honest protocol: it ends
at an equal key, or, when there is none, at a NULL with no dummy before it or at one, the state
untouched. -/
theorem addOuter_first {hf : K → Int} {eqv : K → K → Bool} (H : HonestSet P hf eqv) {so : SetObj K}
    (w : SetWF hf eqv so) (key : K) :
    ((setKeys so).any (eqv · key) = true ∧
      addOuter P key (hf key) (setProbeFuel so.mask) (toU64 (hf key) &&& so.mask) (toU64 (hf key))
        so.mask none so = (.ok .active, so)) ∨
    ((setKeys so).any (eqv · key) = false ∧ ∃ slot,
      addOuter P key (hf key) (setProbeFuel so.mask) (toU64 (hf key) &&& so.mask) (toU64 (hf key))
        so.mask none so = (.ok (.unused slot none so.mask), so) ∨
      ∃ f, addOuter P key (hf key) (setProbeFuel so.mask) (toU64 (hf key) &&& so.mask)
        (toU64 (hf key)) so.mask none so = (.ok (.unused slot (some f) so.mask), so) ∧
        so.mem f = .dummy) := by
  let u := toU64 (hf key)
  obtain ⟨t0, ht0, hn0⟩ := w.null_on_walk u (toU64_lt _)
  obtain ⟨t, j, _, a, b, c, d0, e, f⟩ := addOuter_walk (P := P) H w key u
    (setProbeFuel so.mask) 0 none ⟨t0, by omega, by omega, 0, by omega, Or.inl (by simpa using hn0)⟩
  have d : ∀ t'', t'' < t → ∀ j', j' ≤ linearProbes (spos so.mask u t'') so.mask →
      ¬ SStop so eqv key (spos so.mask u t'' + j') := fun t'' h1 => d0 t'' (by omega) h1
  rcases f with ⟨f1, k, h, f2, f3⟩ | ⟨f1, fs, f2, f3⟩
  · exact Or.inl ⟨any_keys_true so _ k h key f2 f3, f1⟩
  · have hne := absent_of_null H w.toSetCore b f1 d e
    refine Or.inr ⟨any_keys_false so key hne, spos so.mask u t + j, ?_⟩
    rcases f2 with rfl | ⟨t1, j1, _, g2, g3, g4⟩
    · exact Or.inl f3
    · obtain ⟨rfl⟩ : fs = some (spos so.mask u t1 + j1) := g3
      exact Or.inr ⟨_, f3, (SetObj.mem_of_ne_null so (by rw [g4]; exact nofun)).trans g4⟩

/-- The count of `set_add_entry_takeref` on a well-formed set, for an honest protocol: a key the set
holds (an equal one) has the handed reference dropped at `found_active`, the set unchanged; any other
key keeps it in the table, whatever the resize after it does. -/
theorem takerefRC_honest {hf : K → Int} {eqv : K → K → Bool} (H : HonestSet P hf eqv) {so : SetObj K}
    (w : SetWF hf eqv so) (key : K) (n : Nat) (r : Int) :
    ((setKeys so).any (eqv · key) = true ∧
      setAddEntryTakerefRC P key (hf key) (n + 1) (so, r) = (.ok (), (so, r - 1))) ∨
    ((setKeys so).any (eqv · key) = false ∧
      (setAddEntryTakerefRC P key (hf key) (n + 1) (so, r)).2.2 = r) := by
  rcases addOuter_first P H w key with ⟨h1, h2⟩ | ⟨h1, slot, h2 | ⟨f, h2, hm⟩⟩
  · left
    refine ⟨h1, ?_⟩
    simp [setAddEntryTakerefRC, M.bind_run, RM.liftS, M.tryCatch, RM.ref, h2]
    omega
  · right
    refine ⟨h1, ?_⟩
    by_cases hc : (so.fill + 1) * 5 < so.mask * 3
    · simp [setAddEntryTakerefRC, M.bind_run, RM.liftS, M.tryCatch, h2, hc]
    · simp [setAddEntryTakerefRC, M.bind_run, RM.liftS, M.tryCatch, h2, hc]
  · right
    refine ⟨h1, ?_⟩
    simp [setAddEntryTakerefRC, M.bind_run, RM.liftS, M.tryCatch, h2, hm]

end AddRef

/-- `set_add_entry` (:337-343), for every key protocol, hash and count: it takes a new reference
(`Py_NewRef`) and hands it to `set_add_entry_takeref`. The set half of the result is the takeref
walk's (`setAddEntry`); a comparison that raises (the walk's exception) drops the new reference at
`comparison_error`, and a walk that ends at an equal key (`found_active`) drops it, so in both the
caller's count is where it was. For an honest protocol on a well-formed set: a key the set holds
changes nothing, the count included; any other key raises the count by one (the set keeps a
reference) and is added, resizing as needed, or the resize fails with `MemoryError` for a table too
big. -/
def SetAddEntryBody : Prop :=
  ∀ (K : Type) [DecidableEq K] (P : Proto K (SetObj K)) (key : K) (hash : Int) (so : SetObj K) (r : Int),
    ((setAddEntryNewRef P key hash (so, r)).1 = (setAddEntry P key hash so).1 ∧
      (setAddEntryNewRef P key hash (so, r)).2.1 = (setAddEntry P key hash so).2) ∧
    (∀ e s', addOuter P key hash (setProbeFuel so.mask) (toU64 hash &&& so.mask) (toU64 hash) so.mask
        none so = (.error e, s') → setAddEntryNewRef P key hash (so, r) = (.error e, (s', r))) ∧
    (∀ s', addOuter P key hash (setProbeFuel so.mask) (toU64 hash &&& so.mask) (toU64 hash) so.mask
        none so = (.ok .active, s') → setAddEntryNewRef P key hash (so, r) = (.ok (), (s', r))) ∧
    (∀ (hf : K → Int) (eqv : K → K → Bool), HonestSet P hf eqv → SetWF hf eqv so →
      ((setKeys so).any (eqv · key) = true ∧
        setAddEntryNewRef P key (hf key) (so, r) = (.ok (), (so, r))) ∨
      ((setKeys so).any (eqv · key) = false ∧
        (setAddEntryNewRef P key (hf key) (so, r)).2.2 = r + 1 ∧
        ((SetTooBig (so.used + 1) ∧ (setAddEntryNewRef P key (hf key) (so, r)).1 = .error memoryError) ∨
         ∃ so', setAddEntryNewRef P key (hf key) (so, r) = (.ok (), (so', r + 1)) ∧ SetWF hf eqv so' ∧
           (setEntries so').Perm ((key, hf key) :: setEntries so) ∧
           so'.peers = so.peers ∧ so'.ident = so.ident)))

theorem setAddEntryNewRef_run {K : Type} [DecidableEq K] (P : Proto K (SetObj K)) (key : K) (hash : Int)
    (so : SetObj K) (r : Int) :
    setAddEntryNewRef P key hash (so, r) = setAddEntryTakerefRC P key hash 256 (so, r + 1) := rfl

theorem setAddEntryBody_proven : SetAddEntryBody := by
  intro K _ P key hash so r
  rw [setAddEntryNewRef_run]
  refine ⟨takerefRC_set P key hash 256 so (r + 1), fun e s' he => ?_, fun s' he => ?_,
    fun hf eqv H w => ?_⟩
  · exact (takerefRC_error P key hash 255 so s' (r + 1) e he).trans (by simp)
  · exact (takerefRC_active P key hash 255 so s' (r + 1) he).trans (by simp)
  · rw [setAddEntryNewRef_run]
    have hp := takerefRC_set P key (hf key) 256 so (r + 1)
    have hh := takerefRC_honest P H w key 255 (r + 1)
    try simp only [Nat.reduceAdd] at hh
    rcases hh with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      exact ⟨h1, by rw [h2]; simp⟩
    · right
      refine ⟨h1, h2, ?_⟩
      rcases setAddEntry_spec H w key with ⟨h1', _⟩ | ⟨_, h3 | ⟨so', h4, h5, h6, h7, h8⟩⟩
      · rw [h1] at h1'; exact absurd h1' (by simp)
      · obtain ⟨tb, s, hs⟩ := h3
        left
        refine ⟨tb, ?_⟩
        rw [hp.1]
        show (setAddEntry P key (hf key) so).1 = _
        rw [hs]
      · right
        refine ⟨so', ?_, h5, h6, h7, h8⟩
        have e1 := hp.1
        have e2 := hp.2
        simp only [setAddEntry] at h4
        rw [h4] at e1 e2
        revert e1 e2 h2
        generalize setAddEntryTakerefRC P key (hf key) 256 (so, r + 1) = q
        obtain ⟨x, s2, c⟩ := q
        intro h2 e1 e2
        simp at h2 e1 e2
        subst h2 e1 e2
        rfl

/-- `_PySet_AddTakeRef` (:361-373), for every key protocol and count: it steals the caller's
reference. `__hash__` runs first and its effect stands; its failure is `set_unhashable_type`'s
exception with the stolen reference dropped (count one lower); otherwise `set_add_entry_takeref` with
that reference, no new one taken, so a comparison that raises drops it too. For an honest protocol
on a well-formed set: a key the set holds leaves the set as it was and drops the reference (count one
lower); any other key is added (or the resize fails with `MemoryError`) and the table keeps the
reference (count unchanged). -/
def SetAddTakeRefBody : Prop :=
  ∀ (K : Type) [DecidableEq K] (P : Proto K (SetObj K)) (key : K) (so s' : SetObj K) (r : Int),
    (∀ e, P.hashM key so = (.error e, s') →
      pySetAddTakeRef P key (so, r) = (.error (setUnhashableType P key e), (s', r - 1))) ∧
    (∀ h, P.hashM key so = (.ok h, s') →
      pySetAddTakeRef P key (so, r) = setAddEntryTakerefRC P key h 256 (s', r) ∧
      (pySetAddTakeRef P key (so, r)).1 = (setAddEntry P key h s').1 ∧
      (pySetAddTakeRef P key (so, r)).2.1 = (setAddEntry P key h s').2 ∧
      ∀ e s'', addOuter P key h (setProbeFuel s'.mask) (toU64 h &&& s'.mask) (toU64 h) s'.mask none s' =
        (.error e, s'') → pySetAddTakeRef P key (so, r) = (.error e, (s'', r - 1))) ∧
    (∀ (hf : K → Int) (eqv : K → K → Bool), HonestSet P hf eqv → SetWF hf eqv so →
      ((setKeys so).any (eqv · key) = true ∧ pySetAddTakeRef P key (so, r) = (.ok (), (so, r - 1))) ∨
      ((setKeys so).any (eqv · key) = false ∧ (pySetAddTakeRef P key (so, r)).2.2 = r ∧
        ((SetTooBig (so.used + 1) ∧ (pySetAddTakeRef P key (so, r)).1 = .error memoryError) ∨
         ∃ so', pySetAddTakeRef P key (so, r) = (.ok (), (so', r)) ∧ SetWF hf eqv so' ∧
           (setEntries so').Perm ((key, hf key) :: setEntries so) ∧
           so'.peers = so.peers ∧ so'.ident = so.ident)))

theorem pySetAddTakeRef_ok {K : Type} [DecidableEq K] (P : Proto K (SetObj K)) (key : K) (so s' : SetObj K)
    (r : Int) (h : Int) (he : P.hashM key so = (.ok h, s')) :
    pySetAddTakeRef P key (so, r) = setAddEntryTakerefRC P key h 256 (s', r) := by
  simp only [pySetAddTakeRef, M.bind_run, RM.liftS, M.tryCatch, he]

theorem setAddTakeRefBody_proven : SetAddTakeRefBody := by
  intro K _ P key so s' r
  refine ⟨fun e he => ?_, fun h he => ?_, fun hf eqv H w => ?_⟩
  · simp [pySetAddTakeRef, M.bind_run, RM.liftS, M.tryCatch, RM.ref, he]
    omega
  · rw [pySetAddTakeRef_ok P key so s' r h he]
    refine ⟨rfl, (takerefRC_set P key h 256 s' r).1, (takerefRC_set P key h 256 s' r).2,
      fun e s'' hq => ?_⟩
    exact takerefRC_error P key h 255 s' s'' r e hq
  · rw [pySetAddTakeRef_ok P key so so r (hf key) (H.hash_ok key so)]
    have hp := takerefRC_set P key (hf key) 256 so r
    have hh := takerefRC_honest P H w key 255 r
    try simp only [Nat.reduceAdd] at hh
    rcases hh with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · right
      refine ⟨h1, h2, ?_⟩
      rcases setAddEntry_spec H w key with ⟨h1', _⟩ | ⟨_, h3 | ⟨so', h4, h5, h6, h7, h8⟩⟩
      · rw [h1] at h1'; exact absurd h1' (by simp)
      · obtain ⟨tb, s, hs⟩ := h3
        left
        refine ⟨tb, ?_⟩
        rw [hp.1]
        show (setAddEntry P key (hf key) so).1 = _
        rw [hs]
      · right
        refine ⟨so', ?_, h5, h6, h7, h8⟩
        have e1 := hp.1
        have e2 := hp.2
        simp only [setAddEntry] at h4
        rw [h4] at e1 e2
        revert e1 e2 h2
        generalize setAddEntryTakerefRC P key (hf key) 256 (so, r) = q
        obtain ⟨x, s2, c⟩ := q
        intro h2 e1 e2
        simp at h2 e1 e2
        subst h2 e1 e2
        rfl

/-- `set_add_impl` (:2535-2542), `set.add(key)`, for every key protocol and count: `set_add_key`
(:600-609): `__hash__` first; its failure is `set_unhashable_type`'s exception in the state it left,
no reference touched (count unchanged); otherwise `set_add_entry` with that hash, which takes its own
reference. The set half is `set_add_key`'s model (`setAddKey`). For an honest protocol on a
well-formed set: a key the set holds changes nothing (set and count); any other key is added and the
count goes up by one (`sys.getrefcount(key)` after `s.add(key)`), or the resize fails with
`MemoryError` for a table too big; on success the result is `None`. -/
def SetAddImplBody : Prop :=
  ∀ (K : Type) [DecidableEq K] (P : Proto K (SetObj K)) (key : K) (so s' : SetObj K) (r : Int),
    ((setAddImplRC P key (so, r)).1 = (setAddKey P key so).1 ∧
      (setAddImplRC P key (so, r)).2.1 = (setAddKey P key so).2) ∧
    (∀ e, P.hashM key so = (.error e, s') →
      setAddImplRC P key (so, r) = (.error (setUnhashableType P key e), (s', r))) ∧
    (∀ h, P.hashM key so = (.ok h, s') →
      setAddImplRC P key (so, r) = setAddEntryNewRef P key h (s', r)) ∧
    (∀ (hf : K → Int) (eqv : K → K → Bool), HonestSet P hf eqv → SetWF hf eqv so →
      ((setKeys so).any (eqv · key) = true ∧ setAddImplRC P key (so, r) = (.ok (), (so, r))) ∨
      ((setKeys so).any (eqv · key) = false ∧ (setAddImplRC P key (so, r)).2.2 = r + 1 ∧
        ((SetTooBig (so.used + 1) ∧ (setAddImplRC P key (so, r)).1 = .error memoryError) ∨
         ∃ so', setAddImplRC P key (so, r) = (.ok (), (so', r + 1)) ∧ SetWF hf eqv so' ∧
           (setEntries so').Perm ((key, hf key) :: setEntries so) ∧
           so'.peers = so.peers ∧ so'.ident = so.ident)))

theorem setAddImplRC_ok {K : Type} [DecidableEq K] (P : Proto K (SetObj K)) (key : K) (so s' : SetObj K)
    (r : Int) (h : Int) (he : P.hashM key so = (.ok h, s')) :
    setAddImplRC P key (so, r) = setAddEntryNewRef P key h (s', r) := by
  simp only [setAddImplRC, setAddKeyRC, M.bind_run, RM.liftS, setHashKey, M.tryCatch, he]
  cases setAddEntryNewRef P key h (s', r) with
  | mk x p => cases x <;> rfl

theorem setAddImplBody_proven : SetAddImplBody := by
  intro K _ P key so s' r
  have body := setAddEntryBody_proven K P key
  refine ⟨?_, fun e he => ?_, fun h he => setAddImplRC_ok P key so s' r h he, fun hf eqv H w => ?_⟩
  · cases hh : P.hashM key so with
    | mk x s1 =>
      cases x with
      | error e =>
        simp [setAddImplRC, setAddKeyRC, setAddKey, setHashKey, M.bind_run, RM.liftS, M.tryCatch, hh]
      | ok h =>
        rw [setAddImplRC_ok P key so s1 r h hh]
        have hk : setAddKey P key so = setAddEntry P key h s1 :=
          ((setHashFailure_proven K P key so s1).2 h hh).1
        rw [hk]
        exact (body h s1 r).1
  · simp [setAddImplRC, setAddKeyRC, setHashKey, M.bind_run, RM.liftS, M.tryCatch, he]
  · rw [setAddImplRC_ok P key so so r (hf key) (H.hash_ok key so)]
    exact (body (hf key) so r).2.2.2 hf eqv H w

/-- `set_remove_impl` (:2640-2665) and `set_discard_impl` (:2680-2700), for every key protocol and
every relation saying which keys are sets: `set_discard_key` first. When it fails with `e` in state
`s`, a `set` key (`PySet_Check`) with a `TypeError` or subclass (`PyErr_ExceptionMatches`) is looked
up again by `set_discard_entry` with `frozenset_hash_impl` of its body as it stands in `s`
(:2647-2655, :2687-2695), whose failure is the result; any other failure is the result as it was.
Not found, `remove` raises `KeyError(key)` (:2659-2662) and `discard` does nothing. For an honest
protocol on a well-formed set: a key the set holds goes, and one it does not hold is a `KeyError`
for `remove` and nothing for `discard`, the set unchanged. -/
def SetRemoveDiscardBody : Prop :=
  ∀ (K : Type) [DecidableEq K] (P : Proto K (SetObj K)) (keySet : K → SetObj K → Option (SetBody K))
    (key : K) (so : SetObj K),
    (∀ r s, setDiscardKey P key so = (.ok r, s) →
      setRemove P keySet key so = (if r then (.ok (), s) else (.error (keyErr P key), s)) ∧
      setDiscard P keySet key so = (.ok (), s)) ∧
    (∀ e s, setDiscardKey P key so = (.error e, s) →
      (∀ b, P.isTypeError e = true → keySet key s = some b →
        setRemove P keySet key so =
          (match setDiscardEntry P key (frozensetHashImpl ({ toSetBody := b } : SetObj K)) s with
           | (.ok true, s') => (.ok (), s')
           | (.ok false, s') => (.error (keyErr P key), s')
           | (.error e', s') => (.error e', s')) ∧
        setDiscard P keySet key so =
          (match setDiscardEntry P key (frozensetHashImpl ({ toSetBody := b } : SetObj K)) s with
           | (.ok _, s') => (.ok (), s')
           | (.error e', s') => (.error e', s'))) ∧
      ((P.isTypeError e = false ∨ keySet key s = none) →
        setRemove P keySet key so = (.error e, s) ∧ setDiscard P keySet key so = (.error e, s))) ∧
    (∀ (hf : K → Int) (eqv : K → K → Bool), HonestSet P hf eqv → SetWF hf eqv so →
      ((setKeys so).any (eqv · key) = false ∧ setRemove P keySet key so = (.error (keyErr P key), so) ∧
        setDiscard P keySet key so = (.ok (), so)) ∨
      ((setKeys so).any (eqv · key) = true ∧ ∃ so', setRemove P keySet key so = (.ok (), so') ∧
        setDiscard P keySet key so = (.ok (), so') ∧ SetWF hf eqv so' ∧
        (setKeys so').Perm ((setKeys so).filter fun x => !eqv x key)))
theorem setRemoveDiscardBody_proven : SetRemoveDiscardBody := by
  intro K _ P keySet key so
  refine ⟨fun r s h => ?_, fun e s h => ⟨fun b ht hk => ?_, fun hno => ?_⟩, fun hf eqv H w => ?_⟩
  · have h1 : retryAsFrozen P keySet key (setDiscardKey P key) (setDiscardEntry P key) so = (.ok r, s) := by
      simp [retryAsFrozen, M.tryCatch, h]
    constructor
    · cases r <;> simp [setRemove, M.bind_run, h1]
    · simp [setDiscard, M.bind_run, h1]
  · have hr : retryHash P keySet key e s = some (frozensetHashImpl ({ toSetBody := b } : SetObj K)) := by
      simp [retryHash, keySetHash, ht, hk]
    have h1 : retryAsFrozen P keySet key (setDiscardKey P key) (setDiscardEntry P key) so =
        setDiscardEntry P key (frozensetHashImpl ({ toSetBody := b } : SetObj K)) s := by
      simp [retryAsFrozen, M.tryCatch, h, hr]
    constructor
    · simp only [setRemove, M.bind_run, h1]
      cases setDiscardEntry P key (frozensetHashImpl ({ toSetBody := b } : SetObj K)) s with
      | mk x s' =>
        cases x with
        | error e' => rfl
        | ok c => cases c <;> simp
    · simp only [setDiscard, M.bind_run, h1]
      cases setDiscardEntry P key (frozensetHashImpl ({ toSetBody := b } : SetObj K)) s with
      | mk x s' => cases x <;> rfl
  · have hr : retryHash P keySet key e s = none := by
      rcases hno with h1 | h1 <;> simp [retryHash, keySetHash, h1]
    have h1 : retryAsFrozen P keySet key (setDiscardKey P key) (setDiscardEntry P key) so = (.error e, s) := by
      simp [retryAsFrozen, M.tryCatch, h, hr]
    exact ⟨by simp [setRemove, M.bind_run, h1], by simp [setDiscard, M.bind_run, h1]⟩
  · rcases setDiscard_spec H w key with ⟨h1, h2⟩ | ⟨h1, so', h2, w', hp, _, _⟩
    · have hq : retryAsFrozen P keySet key (setDiscardKey P key) (setDiscardEntry P key) so =
          (.ok false, so) := by simp [retryAsFrozen, M.tryCatch, h2]
      exact Or.inl ⟨h1, by simp [setRemove, M.bind_run, hq], by simp [setDiscard, M.bind_run, hq]⟩
    · have hq : retryAsFrozen P keySet key (setDiscardKey P key) (setDiscardEntry P key) so =
          (.ok true, so') := by simp [retryAsFrozen, M.tryCatch, h2]
      exact Or.inr ⟨h1, so', by simp [setRemove, M.bind_run, hq], by simp [setDiscard, M.bind_run, hq],
        w', hp⟩

/-! ## `repr`, `__sizeof__`, `__reduce__`, the iterator's `__reduce__` -/

theorem substring_brackets (x : String) :
    String.ofList (('[' :: x.toList ++ [']']).drop 1).dropLast = x := by
  simp [List.dropLast_concat, String.ofList_toList]

/-- `set_repr_lock_held` (:757-808) and `set_repr` (:810-819), for every element repr and set: a
failed `Py_ReprEnter` is the result (:763-764); a repr of the set already running gives
`"<type>(...)"` (:765); an empty set `"<type>()"` (:768-772), a frozenset and subclasses included;
otherwise the reprs of the keys in table order (`set_next` into a list, :776-785, then
`PyObject_Repr` of the list), the first failure being the result, joined by `", "` between braces,
bare for an exact `set` (`PySet_CheckExact`, :798-803) and inside `"<type>(...)"` for anything else. -/
def SetReprBody : Prop :=
  ∀ (K : Type) (krepr : K → Py String) (so : SetObj K),
    (∀ e, setReprLockHeld (.error e) krepr so = .error e) ∧
    setReprLockHeld (.ok true) krepr so = .ok s!"{so.tname}(...)" ∧
    (so.used = 0 → setReprLockHeld (.ok false) krepr so = .ok s!"{so.tname}()") ∧
    (so.used ≠ 0 →
      (∀ e, (setKeys so).mapM krepr = .error e → setReprLockHeld (.ok false) krepr so = .error e) ∧
      (∀ rs, (setKeys so).mapM krepr = .ok rs →
        setReprLockHeld (.ok false) krepr so =
          .ok (if so.frozen = false ∧ so.exact = true then "{" ++ ", ".intercalate rs ++ "}"
               else s!"{so.tname}(\{{", ".intercalate rs}})")))
theorem setReprBody_proven : SetReprBody := by
  intro K krepr so
  refine ⟨fun e => rfl, rfl, fun h => by simp [setReprLockHeld, h], fun h => ⟨fun e he => ?_, fun rs hr => ?_⟩⟩
  · have hne : (so.used == 0) = false := by simpa using h
    simp [setReprLockHeld, hne, listReprChars, setKeys] at he ⊢
    simp [he]
  · have hne : (so.used == 0) = false := by simpa using h
    simp only [setKeys] at hr
    simp only [setReprLockHeld, hne, Bool.false_eq_true, ite_false, listReprChars, hr, substring_brackets]
    by_cases hf : so.frozen = false ∧ so.exact = true
    · simp [hf.1, hf.2]
    · have : (!(!so.frozen && so.exact)) = true := by
        cases a : so.frozen <;> cases b : so.exact <;> simp_all
      simp [this, hf]

/-- `set___sizeof___impl` (:2741-2750), for every set and basic size: the basic size alone while the
table is the small table inside the object, and with `(mask + 1) * sizeof(setentry)` bytes once it
is a separate block; the digest's `SetObj.sizeOf` is this for `set`'s 200 bytes; after `clear` the
table is the small one again, so the size is the basic size. -/
def SetSizeofBody : Prop :=
  ∀ (K : Type) (basic : Nat) (so : SetObj K),
    (so.tableId = 0 → setSizeof basic so = basic) ∧
    (so.tableId ≠ 0 → setSizeof basic so = basic + (so.mask + 1) * 16) ∧
    so.sizeOf = setSizeof 200 so ∧
    setSizeof basic (setClearInternal so) = basic
theorem setSizeofBody_proven : SetSizeofBody := by
  intro K basic so
  refine ⟨fun h => by simp [setSizeof, h], fun h => by simp [setSizeof, h, setentrySize], ?_, ?_⟩
  · simp [SetObj.sizeOf, setSizeof, setentrySize]
  · simp only [setClearInternal]
    split
    · simp [setSizeof, setEmptyToMinsize]
    · split
      · simp [setSizeof, setEmptyToMinsize]
      · rename_i h1 _
        simp_all [setSizeof]

/-- `set___reduce___impl` (:2710-2731), for every set, every `__iter__` and every way
`_PyObject_GetState` goes. The keys come first: for a type with its own `__iter__` that listing,
whose failure is the result with `__getstate__` never run (:2716-2718); for one that keeps `set`'s,
`PySequence_List(so)` of the set as it is, which on a well-formed set is its keys in table order and
runs nothing. Then the state (:2722), whose failure is the result (:2723-2724); otherwise
`(type(so), (keys,), state)` (:2725), the type read after the state call. The state
(`_PyObject_GetState`, `Objects/typeobject.c:8103-8130`): a custom `__getstate__`'s value; by default
`None` for an empty instance dict and the dict otherwise, paired as `(state, slots)` with the slot
values when there are any (:7991-8099), the slot walk's failure the result. So a plain set (or a
subclass instance with no attributes) reduces to `(type(so), (keys,), None)`, changing nothing. -/
def SetReduceBody : Prop :=
  ∀ (K : Type) [DecidableEq K] (S : Type) (gs : GetStateHow K S) (so : SetObj K),
    (∀ (it : SM K (List K)) e s, it so = (.error e, s) → setReduce (some it) gs so = (.error e, s)) ∧
    (∀ (it : SM K (List K)) ks s, it so = (.ok ks, s) →
      setReduce (some it) gs so =
        match objectGetState gs s with
        | (.ok st, s') => (.ok { type := s'.tname, args := [ks], state := st }, s')
        | (.error e, s') => (.error e, s')) ∧
    (∀ (hf : K → Int) (eqv : K → K → Bool), SetWF hf eqv so →
      setReduce none gs so =
        match objectGetState gs so with
        | (.ok st, s') => (.ok { type := s'.tname, args := [setKeys so], state := st }, s')
        | (.error e, s') => (.error e, s')) ∧
    (∀ (call : SM K S), objectGetState (.custom call) so =
      match call so with
      | (.ok v, s') => (.ok (.value v), s')
      | (.error e, s') => (.error e, s')) ∧
    (∀ (dict : Option S) (slots : SM K (Option S)), objectGetState (.dflt dict slots) so =
      match slots so with
      | (.ok (some x), s') => (.ok (.withSlots dict x), s')
      | (.ok none, s') => (.ok (match dict with
          | some d => .dict d
          | none => .none), s')
      | (.error e, s') => (.error e, s')) ∧
    (∀ (hf : K → Int) (eqv : K → K → Bool), SetWF hf eqv so →
      setReduce none (.dflt (none : Option S) (pure none)) so =
        (.ok { type := so.tname, args := [setKeys so], state := .none }, so))
theorem setReduceBody_proven : SetReduceBody := by
  intro K _ S gs so
  have hgs : ∀ (s : SetObj K) (ks : List K),
      ((do
        let state ← objectGetState gs
        let so ← M.get
        return ({ type := so.tname, args := [ks], state := state } : SetReduceResult K S)) : SM K _) s =
        match objectGetState gs s with
        | (.ok st, s') => (.ok { type := s'.tname, args := [ks], state := st }, s')
        | (.error e, s') => (.error e, s') := by
    intro s ks
    simp only [M.bind_run, M.get_run]
    cases objectGetState gs s with
    | mk x s' => cases x <;> rfl
  have hlist : ∀ (hf : K → Int) (eqv : K → K → Bool), SetWF hf eqv so → setAsList so = .ok (setKeys so) := by
    intro hf eqv w
    have hhint : setiterLengthHint so (setIterNew so) = .ok so.used := by
      simp [setiterLengthHint, setiterLen, setIterNew]
    have h := setIterOrder_proven K hf eqv so w
    simp only [setAsList, setiterToList, hhint]
    exact h
  refine ⟨fun it e s h => by simp [setReduce, M.bind_run, h], fun it ks s h => ?_,
    fun hf eqv w => ?_, fun call => ?_, fun dict slots => ?_, fun hf eqv w => ?_⟩
  · simp only [setReduce, M.bind_run, h]
    exact hgs s ks
  · simp only [setReduce, M.bind_run, M.get_run, M.lift_run, hlist hf eqv w]
    exact hgs so (setKeys so)
  · simp only [objectGetState, M.bind_run]
    cases call so with
    | mk x s' => cases x <;> rfl
  · simp only [objectGetState, M.bind_run]
    cases slots so with
    | mk x s' =>
      cases x with
      | error e => rfl
      | ok o =>
        cases o with
        | some x => rfl
        | none => cases dict <;> rfl
  · simp only [setReduce, M.bind_run, M.get_run, M.lift_run, hlist hf eqv w]
    rfl

/-- `setiter_reduce` (:1067-1085), for every set and iterator state: the copy is listed by
`PySequence_List`, which asks `__length_hint__` (`setiter_len`) first, so an iterator whose `len` has
gone negative (`setiter_len` passes it on while the size is unchanged; see `set-iter-len`) is a
`ValueError`; an exhausted iterator lists nothing; one whose set changed size raises
`RuntimeError("Set changed size during iteration")`; otherwise the rest of the table from the
iterator's position, in table order. The iterator itself does not move. -/
def SetiterReduceBody : Prop :=
  ∀ (K : Type) (so : SetObj K) (si : SetIter),
    (si.alive = false → setiterReduce so si = .ok []) ∧
    (si.alive = true → si.used ≠ so.used →
      setiterReduce so si = .error (runtimeError "Set changed size during iteration")) ∧
    (si.alive = true → si.used = so.used → si.len < 0 →
      setiterReduce so si =
        .error (.valueError "set_iterator.__length_hint__() must return a non-negative int")) ∧
    (si.alive = true → si.used = so.used → 0 ≤ si.len → so.table.length = so.mask + 1 →
      si.pos ≤ so.mask + 1 →
      setiterReduce so si = .ok (((so.table.drop si.pos).filterMap slotEntry).map (·.1)))
theorem setiterReduceBody_proven : SetiterReduceBody := by
  intro K so si
  refine ⟨fun ha => ?_, fun ha hu => ?_, fun ha hu hl => ?_, fun ha hu hl hlen hp => ?_⟩
  · simp [setiterReduce, setiterToList, setiterLengthHint, setiterLen, ha, setiterDrain, setiterNext]
  · have hu' : (si.used != so.used) = true := by simpa using hu
    have hd : decide (si.used = so.used) = false := by simpa using hu
    simp [setiterReduce, setiterToList, setiterLengthHint, setiterLen, ha, hd, setiterDrain,
      setiterNext, hu']
  · have : ¬ (0 ≤ si.len) := by omega
    simp [setiterReduce, setiterToList, setiterLengthHint, setiterLen, ha, hu, hl]
  · have hh : setiterLengthHint so si = .ok si.len.toNat := by
      have : ¬ si.len < 0 := by omega
      simp [setiterLengthHint, setiterLen, ha, hu, this]
    simp only [setiterReduce, setiterToList, hh]
    have := setiterDrain_spec so hlen (so.mask + 3) si [] ha hu hp (by omega)
    simpa using this

/-! ## Construction -/

theorem untrackScan_all (mayTrack : K → Bool) :
    ∀ l : List (K × Int), untrackScan mayTrack l = l.all (fun e => !mayTrack e.1) := by
  intro l
  induction l with
  | nil => rfl
  | cons x rest ih =>
    obtain ⟨k, h⟩ := x
    by_cases hm : mayTrack k = true
    · simp [untrackScan, hm]
    · simp [untrackScan, hm, ih]

/-- `_PyFrozenSet_MaybeUntrack` (:1410-1428), for every set and every `_PyObject_GC_MAY_BE_TRACKED`:
it untracks exactly an exact frozenset none of whose elements may be tracked; a subclass instance
and a set are left alone (:1415-1417), and one element that may be tracked is enough to keep it
(:1421-1425). -/
def FrozensetMaybeUntrackBody : Prop :=
  ∀ (K : Type) (mayTrack : K → Bool) (op : SetObj K),
    frozensetMaybeUntrack mayTrack op = (op.frozenExact && (setKeys op).all (fun k => !mayTrack k))
theorem frozensetMaybeUntrackBody_proven : FrozensetMaybeUntrackBody := by
  intro K mayTrack op
  unfold frozensetMaybeUntrack
  rw [untrackScan_all]
  cases h : op.frozenExact <;> simp [setKeys, List.all_map]
  rfl

/-- `make_new_set_untracked` (:1350-1376), `make_new_set` (:1378-1386),
`make_new_set_basetype(_untracked)` (:1388-1408), `make_new_frozenset` (:1430-1446),
`frozenset_new` (:1448-1464), `frozenset_vectorcall` (:1466-1481), `set_new` (:1483-1487),
`set_init` (:2752-2779), `set_vectorcall` (:2781-2801), `PySet_New` (:3022-3026),
`PyFrozenSet_New` (:3028-3036) and `frozenset_copy_impl` (:1612-1620), for every key protocol,
shell and argument.

* `make_new_set`: no iterable is the empty shell; otherwise `set_update_local` on the shell, whose
  failure drops the object and is the result.
* The base type of any set is an empty, exact, well-formed `set`, or `frozenset` for a frozenset
  type, whatever the subclass (:1391-1396).
* `make_new_frozenset`: a subclass is `make_new_set` and is never untracked; for `frozenset` itself
  an exact frozenset argument is returned as it is; otherwise a new frozenset, untracked by
  `_PyFrozenSet_MaybeUntrack`.
* `frozenset(...)`: keywords are refused (:1470), then more than one argument (:1475); with none it
  is a new empty exact frozenset, untracked (it has nothing that may be tracked; no singleton); with
  an exact frozenset it is that object; with anything else `make_new_set(frozenset, arg)`, then
  `_PyFrozenSet_MaybeUntrack` (:1479-1480). `type(...)` of a frozenset
  subclass refuses keywords only when it keeps `frozenset`'s `__init__`, and names the subclass in
  the count error.
* `set_new` ignores the arguments; `set_init` refuses keywords, then more than one argument (with
  the type's name), then, whichever branch it takes, updates from the argument the set as cleared
  (if it ever held anything) with `hash = -1`.
* `set(...)`: keywords, then more than one argument, then `make_new_set`.
* `PySet_New` is `make_new_set(set)` (:3025); `PyFrozenSet_New` (:3031-3034) always makes a new frozenset, even from an
  exact frozenset, and then may untrack it.
* `frozenset.copy` of an exact frozenset is the object itself; of anything else, `set_copy_impl`. -/
def SetConstructBody : Prop :=
  ∀ (K : Type) [DecidableEq K] (P : Proto K (SetObj K)) (mayTrack : K → Bool) (shell : SetObj K)
    (args : List (SetArg K)) (hasKw unique : Bool) (id : Nat) (so : SetObj K),
    makeNewSet P shell none = .ok shell ∧
    (∀ it, makeNewSet P shell (some it) =
      match setUpdate P it shell with
      | (.ok _, s) => .ok s
      | (.error e, _) => .error e) ∧
    (∀ (b : SetBody K) (hf : K → Int) (eqv : K → K → Bool),
      SetWF hf eqv (newBasetype b id) ∧ setEntries (newBasetype b id) = [] ∧
      (newBasetype b id).exact = true ∧ (newBasetype b id).frozen = b.frozen ∧
      (newBasetype b id).ident = id ∧
      (newBasetype b id).tname = (if b.frozen then "frozenset" else "set")) ∧
    (∀ it, makeNewFrozenset P mayTrack false shell it =
      match makeNewSet P shell it with
      | .ok r => .ok (r, false)
      | .error e => .error e) ∧
    (∀ f : SetObj K, f.frozenExact = true →
      makeNewFrozenset P mayTrack true shell (some (.set f)) = .ok (f, false)) ∧
    (∀ it, (∀ f : SetObj K, it = some (.set f) → f.frozenExact = false) →
      makeNewFrozenset P mayTrack true shell it =
        match makeNewSet P shell it with
        | .ok r => .ok (r, frozensetMaybeUntrack mayTrack r)
        | .error e => .error e) ∧
    (frozensetVectorcall315 P mayTrack id args true =
      .error (.typeError "frozenset() takes no keyword arguments")) ∧
    (2 ≤ args.length → frozensetVectorcall315 P mayTrack id args false =
      .error (.typeError s!"frozenset expected at most 1 argument, got {args.length}")) ∧
    (frozensetVectorcall315 P mayTrack id [] false =
        .ok ({ ident := id, frozen := true, tname := "frozenset" }, true) ∧
      setEntries ({ ident := id, frozen := true, tname := "frozenset" } : SetObj K) = [] ∧
      ({ ident := id, frozen := true, tname := "frozenset" } : SetObj K).frozenExact = true) ∧
    (∀ f : SetObj K, f.frozenExact = true →
      frozensetVectorcall315 P mayTrack id [.set f] false = .ok (f, false)) ∧
    (∀ a, (∀ f : SetObj K, a = .set f → f.frozenExact = false) →
      frozensetVectorcall315 P mayTrack id [a] false =
        match makeNewSet P { ident := id, frozen := true, tname := "frozenset" } (some a) with
        | .ok r => .ok (r, frozensetMaybeUntrack mayTrack r)
        | .error e => .error e) ∧
    (∀ exactType kwCheck, kwCheck = true →
      frozensetNew P mayTrack exactType kwCheck shell args true =
        .error (.typeError "frozenset() takes no keyword arguments")) ∧
    (∀ exactType kwCheck, (kwCheck = false ∨ hasKw = false) → 2 ≤ args.length →
      frozensetNew P mayTrack exactType kwCheck shell args hasKw =
        .error (.typeError s!"{shell.tname} expected at most 1 argument, got {args.length}")) ∧
    (∀ exactType kwCheck, (kwCheck = false ∨ hasKw = false) →
      frozensetNew P mayTrack exactType kwCheck shell [] hasKw =
        makeNewFrozenset P mayTrack exactType shell none ∧
      ∀ a, frozensetNew P mayTrack exactType kwCheck shell [a] hasKw =
        makeNewFrozenset P mayTrack exactType shell (some a)) ∧
    setNew P shell args hasKw = .ok shell ∧
    setTypeCall P shell args hasKw = runNew (setInit315 P true args hasKw) shell ∧
    setInit315 P unique args true so = (.error (.typeError "set() takes no keyword arguments"), so) ∧
    (2 ≤ args.length → setInit315 P unique args false so =
      (.error (.typeError s!"{so.tname} expected at most 1 argument, got {args.length}"), so)) ∧
    setInit315 P unique [] false so =
      (.ok (), { (if so.fill != 0 then setClearInternal so else so) with hash := -1 }) ∧
    (∀ it, setInit315 P unique [it] false so =
      setUpdate P it { (if so.fill != 0 then setClearInternal so else so) with hash := -1 }) ∧
    setVectorcall P id args true = .error (.typeError "set() takes no keyword arguments") ∧
    (2 ≤ args.length → setVectorcall P id args false =
      .error (.typeError s!"set expected at most 1 argument, got {args.length}")) ∧
    setVectorcall P id [] false = makeNewSet P { ident := id } none ∧
    (∀ a, setVectorcall P id [a] false = makeNewSet P { ident := id } (some a)) ∧
    (∀ it, pySetNew P id it = makeNewSet P { ident := id } it) ∧
    (∀ it, pyFrozenSetNew P mayTrack id it =
      match makeNewSet P { ident := id, frozen := true, tname := "frozenset" } it with
      | .ok r => .ok (r, frozensetMaybeUntrack mayTrack r)
      | .error e => .error e) ∧
    (so.frozenExact = true → frozensetCopy P id so = (.ok { so with peers := [] }, so)) ∧
    (so.frozenExact = false → frozensetCopy P id so = setCopy P id so)
theorem setConstructBody_proven : SetConstructBody := by
  intro K _ P mayTrack shell args hasKw unique id so
  have hlen : ∀ {α : Type} (l : List α), 2 ≤ l.length → ∃ a b t, l = a :: b :: t := by
    intro α l h
    match l, h with
    | a :: b :: t, _ => exact ⟨a, b, t, rfl⟩
  refine ⟨rfl, fun it => ?_, fun b hf eqv => ?_, fun it => ?_, fun f hf => ?_, fun it hit => ?_,
    ?_, fun h2 => ?_, ⟨?_, rfl, rfl⟩, fun f hf => ?_, fun a ha => ?_, fun e k hk => ?_, fun e k hk h2 => ?_, fun e k hk => ⟨?_, fun a => ?_⟩, rfl, rfl,
    ?_, fun h2 => ?_, ?_, fun it => ?_, ?_, fun h2 => ?_, rfl, fun a => rfl, fun it => rfl,
    fun it => rfl, fun h => ?_, fun h => ?_⟩
  · simp only [makeNewSet, runNew]
    cases setUpdate P it shell with
    | mk x s => cases x <;> rfl
  · obtain ⟨w, he⟩ := newBasetype_wf (K := K) hf eqv b id []
    exact ⟨w, he, rfl, rfl, rfl, rfl⟩
  · rfl
  · simp [makeNewFrozenset, hf]
  · cases it with
    | none => rfl
    | some a =>
      cases a with
      | set f =>
        have h0 := hit f rfl
        simp only [makeNewFrozenset, h0, Bool.not_true, Bool.false_eq_true, ite_false]
        cases makeNewSet P shell (some (SetArg.set f)) <;> rfl
      | _ => rfl
  · simp [frozensetVectorcall315]
  · obtain ⟨a, b, t, rfl⟩ := hlen args h2
    simp [frozensetVectorcall315]
  · rfl
  · simp [frozensetVectorcall315, makeNewFrozenset, hf]
  · cases a with
    | set f =>
      have h0 := ha f rfl
      simp only [frozensetVectorcall315, makeNewFrozenset, h0, Bool.not_true, Bool.false_eq_true,
        ite_false]
      cases makeNewSet P { ident := id, frozen := true, tname := "frozenset" } (some (SetArg.set f)) <;> rfl
    | _ => rfl
  · subst hk; simp [frozensetNew]
  · obtain ⟨a, b, t, rfl⟩ := hlen args h2
    have : (k && hasKw) = false := by rcases hk with h | h <;> simp [h]
    simp [frozensetNew, this]
  · have : (k && hasKw) = false := by rcases hk with h | h <;> simp [h]
    simp [frozensetNew, this]
  · have : (k && hasKw) = false := by rcases hk with h | h <;> simp [h]
    simp [frozensetNew, this]
  · simp [setInit315, M.bind_run]
  · obtain ⟨a, b, t, rfl⟩ := hlen args h2
    simp [setInit315, M.bind_run]
  · by_cases hu : unique = true ∧ so.fill = 0
    · simp [setInit315, M.bind_run, hu.1, hu.2]
    · simp [setInit315, M.bind_run, hu]
  · by_cases hu : unique = true ∧ so.fill = 0
    · simp [setInit315, M.bind_run, hu.1, hu.2]
    · simp [setInit315, M.bind_run, hu]
  · simp [setVectorcall]
  · obtain ⟨a, b, t, rfl⟩ := hlen args h2
    simp [setVectorcall]
  · simp [frozensetCopy, M.bind_run, h]
  · simp [frozensetCopy, M.bind_run, h]

/-! ## The C API -/

/-- `set_clear_impl` (:1630-1636), `set.clear()`, and `_PySet_ClearInternal` (:3059-3063), for every
set: each runs `set_clear_internal` on it and gives no value of its own (`None` for `set.clear`,
`void` for the other). On a well-formed set the result is well formed and empty (`used` and `fill`
0, no entries), back on the small table (`tableId = 0`, so `__sizeof__` is the basic 200 bytes), and
keeps its identity, its kind (`frozen`, `exact`, type name) and the sets reachable from it. -/
def SetClearBody : Prop :=
  ∀ (K : Type) [DecidableEq K] (so : SetObj K),
    setClearImpl so = (.ok (), setClearInternal so) ∧
    pySetClearInternal so = (.ok (), setClearInternal so) ∧
    ∀ (hf : K → Int) (eqv : K → K → Bool), SetWF hf eqv so →
      ∀ m ∈ [setClearImpl (K := K), pySetClearInternal], ∃ c, m so = (.ok (), c) ∧
        SetWF hf eqv c ∧ setEntries c = [] ∧ c.used = 0 ∧ c.fill = 0 ∧ c.tableId = 0 ∧ c.sizeOf = 200 ∧
        c.ident = so.ident ∧ c.peers = so.peers ∧ c.frozen = so.frozen ∧ c.exact = so.exact ∧
        c.tname = so.tname
theorem setClearBody_proven : SetClearBody := by
  intro K _ so
  have h1 : setClearImpl so = (.ok (), setClearInternal so) := by
    simp [setClearImpl, M.bind_run]
  have h2 : pySetClearInternal so = (.ok (), setClearInternal so) := by
    simp [pySetClearInternal]
  refine ⟨h1, h2, fun hf eqv w m hm => ?_⟩
  have hc : ∃ c, m so = (.ok (), c) ∧ c = setClearInternal so := by
    simp only [List.mem_cons] at hm
    rcases hm with rfl | rfl | h
    · exact ⟨_, h1, rfl⟩
    · exact ⟨_, h2, rfl⟩
    · simp at h
  obtain ⟨c, hmc, rfl⟩ := hc
  obtain ⟨wc, he⟩ := setClearSpec_proven K hf eqv so w
  have hused : (setClearInternal so).used = 0 := by rw [wc.used, he]; rfl
  refine ⟨_, hmc, wc, he, hused, ?_, ?_, ?_⟩
  · simp only [setClearInternal]
    split
    · rfl
    · split
      · rfl
      · omega
  · simp only [setClearInternal]
    split
    · rfl
    · split
      · rfl
      · simp_all
  · have ht : (setClearInternal so).tableId = 0 := by
      simp only [setClearInternal]
      split
      · rfl
      · split
        · rfl
        · simp_all
    refine ⟨by simp [SetObj.sizeOf, ht], ?_⟩
    simp only [setClearInternal]
    split
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · split
      · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `PySet_Size` (:3038-3046), `PySet_Clear` (:3048-3057), `PySet_Contains` (:3065-3080), `PySet_Discard` (:3082-3095),
`PySet_Add` (:3097-3123), `_PySet_NextEntry` (:3125-3139), `_PySet_NextEntryRef` (:3141-3156),
`PySet_Pop` (:3158-3166) and `_PySet_Update` (:3168-3176), for every key protocol and argument: each
refuses an object of the wrong kind with `SystemError` (`PyErr_BadInternalCall`), changing nothing:
`PyAnySet_Check` for size, contains and next-entry; `PySet_Check` for clear, discard, pop and update,
so a frozenset is refused; `PySet_Add` takes a set, or a frozenset only while it is uniquely
referenced. Otherwise: the size is `used`; clear leaves a well-formed empty set; `PySet_Contains`
hashes with no retry for a set key (a failed hash is `set_unhashable_type`'s exception, unlike
`set.__contains__`); discard, add, pop and update are `set_discard_key`, `set_add_key`, `set_pop` and
`set_update_internal`; and the entries come out in table order, each once (`set_next`). -/
def SetCapiBody : Prop :=
  ∀ (K : Type) [DecidableEq K] (P : Proto K (SetObj K)) (key : K) (other : SetArg K) (so s' : SetObj K),
    pySetSize false so = .error setBadInternalCall ∧ pySetSize true so = .ok so.used ∧
    pySetClear false so = (.error setBadInternalCall, so) ∧
    pySetClear true so = (.ok (), setClearInternal so) ∧
    (∀ (hf : K → Int) (eqv : K → K → Bool), SetWF hf eqv so →
      SetWF hf eqv (setClearInternal so) ∧ setEntries (setClearInternal so) = [] ∧
      (setClearInternal so).ident = so.ident ∧ (setClearInternal so).peers = so.peers) ∧
    pySetContains P false key so = (.error setBadInternalCall, so) ∧
    (∀ e, P.hashM key so = (.error e, s') →
      pySetContains P true key so = (.error (setUnhashableType P key e), s')) ∧
    (∀ h, P.hashM key so = (.ok h, s') → pySetContains P true key so = setContainsEntry P key h s') ∧
    pySetDiscard P false key so = (.error setBadInternalCall, so) ∧
    pySetDiscard P true key so = setDiscardKey P key so ∧
    (∀ fu, pySetAdd P true fu key so = setAddKey P key so) ∧
    pySetAdd P false true key so = setAddKey P key so ∧
    pySetAdd P false false key so = (.error setBadInternalCall, so) ∧
    (∀ pos, pySetNextEntry false so pos = .error setBadInternalCall) ∧
    (so.table.length = so.mask + 1 → ∀ pos, pos ≤ so.mask + 1 →
      match (so.table.drop pos).filterMap slotEntry with
      | [] => pySetNextEntry true so pos = .ok none
      | (k, h) :: rest => ∃ pos', pos < pos' ∧ pos' ≤ so.mask + 1 ∧
          pySetNextEntry true so pos = .ok (some (pos', k, h)) ∧
          (so.table.drop pos').filterMap slotEntry = rest) ∧
    pySetPop false so = (.error setBadInternalCall, so) ∧ pySetPop true so = setPop so ∧
    pySetUpdate P false other so = (.error setBadInternalCall, so) ∧
    pySetUpdate P true other so = setUpdate P other so
theorem setCapiBody_proven : SetCapiBody := by
  intro K _ P key other so s'
  refine ⟨rfl, rfl, by simp [pySetClear, M.bind_run], by simp [pySetClear, M.bind_run],
    fun hf eqv w => ?_, rfl, fun e he => ?_, fun h he => ?_, rfl, rfl, fun fu => rfl, rfl, rfl,
    fun pos => rfl, fun hlen pos hp => ?_, rfl, rfl, rfl, rfl⟩
  · obtain ⟨a, b⟩ := setClearSpec_proven K hf eqv so w
    refine ⟨a, b, ?_, ?_⟩ <;>
    · simp only [setClearInternal]
      split
      · rfl
      · split <;> rfl
  · exact ((setHashFailure_proven K P key so s').1 e he).2.1
  · exact ((setHashFailure_proven K P key so s').2 h he).2.1
  · have := setNext_spec so.table so.mask hlen (so.mask + 2) pos (by omega) hp
    revert this
    generalize (so.table.drop pos).filterMap slotEntry = L
    intro this
    cases L with
    | nil => simpa [pySetNextEntry] using this
    | cons x r =>
      obtain ⟨k, h⟩ := x
      obtain ⟨i', a, b, c, d⟩ := this
      exact ⟨i', a, b, by simp [pySetNextEntry, c], d⟩

/-- `PySet_Add` (:3097-3123) of 3.15.2, the whole body with the GC flag of `anyset`
(`PyObject_GC_IsTracked`), for every key protocol, key, `gcTracked` and flag on entry:

* a set (`PySet_Check`, whatever else holds): `set_add_key`, the flag kept;
* otherwise a uniquely referenced frozenset: the flag becomes `tracked || (frozenExact && gcTracked
  key)` (tracked by :3115-3117 exactly when it is an exact frozenset, was not tracked and the key
  is), and the flag is set before `set_add_key` runs: a failing hash is `set_unhashable_type`'s
  exception with that flag, a hash `h` is `set_add_entry(key, h)` on the state the hash left, again
  with that flag;
* otherwise `SystemError` (`PyErr_BadInternalCall`), nothing changed, the flag kept.

The flag is `PyObject_GC_IsTracked(key)`, not `_PyObject_GC_MAY_BE_TRACKED`: an untracked exact
frozenset key (a GC type) does not track it. -/
def SetAddCapi315Body : Prop :=
  ∀ (K : Type) [DecidableEq K] (P : Proto K (SetObj K)) (gcTracked : K → Bool) (key : K)
    (tracked : Bool) (so s' : SetObj K),
    (∀ fu, pySetAdd315 P gcTracked true fu key tracked so = (setAddKey P key so, tracked)) ∧
    (∀ e, P.hashM key so = (.error e, s') →
      pySetAdd315 P gcTracked false true key tracked so =
        ((.error (setUnhashableType P key e), s'), tracked || (so.frozenExact && gcTracked key))) ∧
    (∀ h, P.hashM key so = (.ok h, s') →
      pySetAdd315 P gcTracked false true key tracked so =
        (setAddEntry P key h s', tracked || (so.frozenExact && gcTracked key))) ∧
    pySetAdd315 P gcTracked false false key tracked so = ((.error setBadInternalCall, so), tracked)
theorem setAddCapi315Body_proven : SetAddCapi315Body := by
  intro K _ P gcTracked key tracked so s'
  have hflag : (if so.frozenExact && !tracked && gcTracked key then true else tracked) =
      (tracked || (so.frozenExact && gcTracked key)) := by
    cases so.frozenExact <;> cases tracked <;> cases gcTracked key <;> rfl
  refine ⟨fun fu => rfl, fun e he => ?_, fun h he => ?_, rfl⟩
  · simp only [pySetAdd315, Bool.false_eq_true, ite_false, ite_true, hflag]
    rw [((setHashFailure_proven K P key so s').1 e he).1]
  · simp only [pySetAdd315, Bool.false_eq_true, ite_false, ite_true, hflag]
    rw [((setHashFailure_proven K P key so s').2 h he).1]

/-! ## `set_update` and its routes -/

/-- `set_update_lock_held` (:1246-1256), `set_update_local` (:1259-1281), `set_update_internal`
(:1283-1317), `set_update_dict_lock_held` (:1186-1219) and `set_update_impl` (:1327-1340), for every
key protocol, argument and script.

* A set (`PyAnySet_Check`, a subclass with its own `__iter__` too) is `set_merge_lock_held` over its
  table (`SetMergeRefines`); `set_update_internal`'s own `Py_Is(so, other)` test (:1287-1289) gives
  what the merge's own test does.
* An exact dict or frozendict (`PyAnyDict_CheckExact`; in `set_update_local` and
  `set_update_internal` as `PyDict_CheckExact` or `PyFrozenDict_CheckExact`): one resize to
  `(used + len) * 2` first when `(fill + len) * 5 >= mask * 3` (:1202-1207), whose failure is the
  result, then `set_add_entry` of each `(key, hash)` of the dict's walk, with the stored hash and no
  `__hash__` call, the first failure the result (:1209-1217).
* Anything else: `set_update_iterable_lock_held` (`SetUpdateIterableBody`).
* `set.update(*others)`: each in order, the first failure the result. -/
def SetUpdateBody : Prop :=
  ∀ (K : Type) [DecidableEq K] (P : Proto K (SetObj K)) (other : SetArg K) (so : SetObj K),
    (∀ o, other.anySet = some o → setUpdate P other so = setMerge P o so) ∧
    setUpdateInternal P other so = setUpdate P other so ∧
    (∀ d : DictArg K, other = .dict d →
      setUpdate P other so =
        if (so.fill + d.size) * 5 ≥ so.mask * 3 then
          match setTableResize ((so.used + d.size) * 2) so with
          | (.ok _, s) => forWalk (setAddEntry P) d.walk s
          | (.error e, s) => (.error e, s)
        else forWalk (setAddEntry P) d.walk so) ∧
    (∀ it, other = .iter it → setUpdate P other so = setUpdateIterable P (ReIter.ofIterable it) so) ∧
    (∀ it, other = .live it → setUpdate P other so = setUpdateIterable P it so) ∧
    setUpdateMulti P [] so = (.ok (), so) ∧
    (∀ rest : List (SetArg K),
      (∀ e s, setUpdate P other so = (.error e, s) → setUpdateMulti P (other :: rest) so = (.error e, s)) ∧
      (∀ s, setUpdate P other so = (.ok (), s) → setUpdateMulti P (other :: rest) so = setUpdateMulti P rest s))
theorem setUpdateBody_proven : SetUpdateBody := by
  intro K _ P other so
  refine ⟨fun o ho => by rw [setUpdate_anySet P ho], ?_, fun d h => ?_, fun it h => by subst h; rfl,
    fun it h => by subst h; rfl, rfl, fun rest => ⟨fun e s h => ?_, fun s h => ?_⟩⟩
  · cases other with
    | set o =>
      by_cases hi : o.ident = so.ident
      · simp [setUpdateInternal, SetArg.anySet, M.bind_run, hi, setUpdate, setMerge, withPeer, setMergeIn,
          SetObj.live]
      · simp [setUpdateInternal, SetArg.anySet, M.bind_run, hi, setUpdate]
    | sub o it =>
      by_cases hi : o.ident = so.ident
      · simp [setUpdateInternal, SetArg.anySet, M.bind_run, hi, setUpdate, setMerge, withPeer, setMergeIn,
          SetObj.live]
      · simp [setUpdateInternal, SetArg.anySet, M.bind_run, hi, setUpdate]
    | dict d => simp [setUpdateInternal, SetArg.anySet, M.bind_run, setUpdate]
    | iter it => simp [setUpdateInternal, SetArg.anySet, M.bind_run, setUpdate, SetArg.toReIter]
    | live it => simp [setUpdateInternal, SetArg.anySet, M.bind_run, setUpdate, SetArg.toReIter]
  · subst h
    simp only [setUpdate, setUpdateDict, M.bind_run, M.get_run]
    split
    · rw [M.bind_run]
      generalize setTableResize ((so.used + d.size) * 2) so = q
      rcases q with ⟨x, s⟩
      cases x <;> rfl
    · rfl
  · simp [setUpdateMulti, M.bind_run, h]
  · simp [setUpdateMulti, M.bind_run, h]

end PyLean.DictSet

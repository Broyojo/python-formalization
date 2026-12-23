import PyLean.Bytecode.SpecFastSubscr
import PyLean.Bytecode.LawfulBuiltin

/-!
The dict, frozendict and set specializations of `Python/bytecodes.c` (CPython 3.15.2), lines
1164-1183 and 1280-1339 (`BINARY_OP_SUBSCR_LIST_SLICE`, the dict guards, `BINARY_OP_SUBSCR_DICT`),
1454-1488 (`STORE_SUBSCR_DICT`) and 3363-3413 (the set guards, `CONTAINS_OP_SET`,
`CONTAINS_OP_DICT`), for every object model: which operands each guard admits, what each uop leaves
on the stack on success and on failure, the body of the C function it calls (`_PyDict_Subscript`,
`_PyDict_SetItem_Take2`, `PyDict_Contains`, `_PySet_Contains`, `_PyList_SliceSubscript`), the
known-hash twins, and that the generic slots of the builtin object model call the same bodies.
-/

namespace PyLean.Bytecode

open Uop Proto

/-! ## Stack shapes -/

section Shapes
variable (regs : Regs) (rest : List Val)

theorem stkK23_ok (f : List Val → BM (List Val)) (l r x l' r' : Val) (regs' : Regs)
    (h : f [l, r] regs = .ok [x, l', r'] regs') :
    stkK 2 3 f ⟨regs, r :: l :: rest⟩ = .ok () ⟨regs', r' :: l' :: x :: rest⟩ := by
  bc_simp [h]

theorem stkK2_err (q : Nat) (f : List Val → BM (List Val)) (l r : Val) (err : Err) (regs' : Regs)
    (h : f [l, r] regs = .error err regs') :
    stkK 2 q f ⟨regs, r :: l :: rest⟩ = .error err ⟨regs', r :: l :: rest⟩ := by
  bc_simp [h]

theorem stk31_ok (f : List Val → BM (List Val)) (v c k x : Val) (regs' : Regs)
    (h : f [v, c, k] regs = .ok [x] regs') :
    stk 3 1 f ⟨regs, k :: c :: v :: rest⟩ = .ok () ⟨regs', x :: rest⟩ := by
  bc_simp [h]

theorem stk3_err (q : Nat) (f : List Val → BM (List Val)) (v c k : Val) (err : Err) (regs' : Regs)
    (h : f [v, c, k] regs = .error err regs') :
    stk 3 q f ⟨regs, k :: c :: v :: rest⟩ = .error err ⟨regs', rest⟩ := by
  bc_simp [h]

theorem popTop_eval (x : Val) : POP_TOP ⟨regs, x :: rest⟩ = .ok () ⟨regs, rest⟩ := by
  bc_simp [POP_TOP]

/-- A `(a, b -- res, a, b)` uop followed by two `POP_TOP`s. -/
theorem keep_pop2 (u : M Unit) (s : St) (s' : St) (x y : Val) (h : u s = .ok () { s' with stack := y :: x :: s'.stack }) :
    (do u; POP_TOP; POP_TOP) s = .ok () s' := by
  obtain ⟨r', st'⟩ := s'
  simp [bind, EStateM.bind, h, popTop_eval]

/-- An RM computation run inside a BM body. -/
theorem rmLift_ok {α : Type} (m : RM α) (x : α) (rt' : Rt) (h : m regs.rt = .ok x rt') :
    (m : BM α) regs = .ok x { regs with rt := rt' } := by
  simp [liftM, monadLift, MonadLift.monadLift, RM.lift, h]

theorem rmLift_err {α : Type} (m : RM α) (err : Err) (rt' : Rt) (h : m regs.rt = .error err rt') :
    (m : BM α) regs = .error err { regs with rt := rt' } := by
  simp [liftM, monadLift, MonadLift.monadLift, RM.lift, h]

end Shapes

/-! ## The guards -/

/-- Lines 1280-1305 and 3363-3376 on the kinds of object the model has: `_GUARD_NOS_DICT_SUBSCRIPT`
admits an exact dict and an exact frozendict (both have `mp_subscript == _PyDict_Subscript`) and
`_GUARD_NOS_DICT_STORE_SUBSCRIPT` an exact dict only (a frozendict has no `mp_ass_subscript`); the
`_GUARD_TOS_*` guards are exact type checks, so `_GUARD_TOS_ANY_DICT` admits dict and frozendict,
`_GUARD_TOS_DICT` dict, `_GUARD_TOS_FROZENDICT` frozendict, `_GUARD_TOS_ANY_SET` set and frozenset,
`_GUARD_TOS_SET` set and `_GUARD_TOS_FROZENSET` frozenset, and each exits on an instance of a
subclass, on any other object and on an immediate. The two `NOS` guards inspect a subclass
instance's slots (`mpSubscriptIsDict`, `mpAssSubscriptIsDict`): they admit it exactly when that test
is true, and an instance with no dict storage never passes. A guard reads only. -/
def DictSetGuards : Prop := ∀ (regs : Regs) (rest : List Val) (a : Addr) (x : Val),
  let nos (g : M Unit) := g ⟨regs, x :: .ref a :: rest⟩
  let tos (g : M Unit) := g ⟨regs, .ref a :: rest⟩
  let ok2 : EStateM.Result Err St Unit := .ok () ⟨regs, x :: .ref a :: rest⟩
  let dp2 : EStateM.Result Err St Unit := .error .deopt ⟨regs, x :: .ref a :: rest⟩
  let ok1 : EStateM.Result Err St Unit := .ok () ⟨regs, .ref a :: rest⟩
  let dp1 : EStateM.Result Err St Unit := .error .deopt ⟨regs, .ref a :: rest⟩
  (∀ d, regs.rt.heap[a]? = some (.dict d) →
    nos _GUARD_NOS_DICT_SUBSCRIPT = ok2 ∧ nos _GUARD_NOS_DICT_STORE_SUBSCRIPT = ok2 ∧
    tos _GUARD_TOS_ANY_DICT = ok1 ∧ tos _GUARD_TOS_DICT = ok1 ∧ tos _GUARD_TOS_FROZENDICT = dp1 ∧
    tos _GUARD_TOS_ANY_SET = dp1) ∧
  (∀ d, regs.rt.heap[a]? = some (.frozenDict d) →
    nos _GUARD_NOS_DICT_SUBSCRIPT = ok2 ∧ nos _GUARD_NOS_DICT_STORE_SUBSCRIPT = dp2 ∧
    tos _GUARD_TOS_ANY_DICT = ok1 ∧ tos _GUARD_TOS_DICT = dp1 ∧ tos _GUARD_TOS_FROZENDICT = ok1 ∧
    tos _GUARD_TOS_ANY_SET = dp1) ∧
  (∀ items, regs.rt.heap[a]? = some (.set false items) →
    tos _GUARD_TOS_ANY_SET = ok1 ∧ tos _GUARD_TOS_SET = ok1 ∧ tos _GUARD_TOS_FROZENSET = dp1 ∧
    tos _GUARD_TOS_ANY_DICT = dp1 ∧ nos _GUARD_NOS_DICT_SUBSCRIPT = dp2) ∧
  (∀ items, regs.rt.heap[a]? = some (.set true items) →
    tos _GUARD_TOS_ANY_SET = ok1 ∧ tos _GUARD_TOS_SET = dp1 ∧ tos _GUARD_TOS_FROZENSET = ok1) ∧
  (∀ i, regs.rt.heap[a]? = some (.inst i) →
    tos _GUARD_TOS_ANY_DICT = dp1 ∧ tos _GUARD_TOS_DICT = dp1 ∧ tos _GUARD_TOS_FROZENDICT = dp1 ∧
    tos _GUARD_TOS_ANY_SET = dp1 ∧ tos _GUARD_TOS_SET = dp1 ∧ tos _GUARD_TOS_FROZENSET = dp1 ∧
    (∀ b, mpSubscriptIsDict (.ref a) regs.rt = .ok b regs.rt →
      nos _GUARD_NOS_DICT_SUBSCRIPT = if b then ok2 else dp2) ∧
    (∀ b, mpAssSubscriptIsDict (.ref a) regs.rt = .ok b regs.rt →
      nos _GUARD_NOS_DICT_STORE_SUBSCRIPT = if b then ok2 else dp2) ∧
    ((∀ b o, i.base = .ref b → regs.rt.heap[b]? = some o → (∀ d, o ≠ .dict d) ∧ (∀ d, o ≠ .frozenDict d)) →
      (∀ b, i.base ≠ .ref b ∨ ∃ o, regs.rt.heap[b]? = some o) →
      nos _GUARD_NOS_DICT_SUBSCRIPT = dp2 ∧ nos _GUARD_NOS_DICT_STORE_SUBSCRIPT = dp2)) ∧
  (∀ o, regs.rt.heap[a]? = some o → (∀ d, o ≠ .dict d) → (∀ d, o ≠ .frozenDict d) →
    (∀ f items, o ≠ .set f items) → (∀ i, o ≠ .inst i) →
    nos _GUARD_NOS_DICT_SUBSCRIPT = dp2 ∧ nos _GUARD_NOS_DICT_STORE_SUBSCRIPT = dp2 ∧
    tos _GUARD_TOS_ANY_DICT = dp1 ∧ tos _GUARD_TOS_DICT = dp1 ∧ tos _GUARD_TOS_FROZENDICT = dp1 ∧
    tos _GUARD_TOS_ANY_SET = dp1 ∧ tos _GUARD_TOS_SET = dp1 ∧ tos _GUARD_TOS_FROZENSET = dp1)

/-- The guards on an immediate (an int, str, `None`, ...): all exit. -/
def DictSetGuardsImm : Prop := ∀ (regs : Regs) (rest : List Val) (v x : Val), (∀ a, v ≠ .ref a) →
  _GUARD_NOS_DICT_SUBSCRIPT ⟨regs, x :: v :: rest⟩ = .error .deopt ⟨regs, x :: v :: rest⟩ ∧
  _GUARD_NOS_DICT_STORE_SUBSCRIPT ⟨regs, x :: v :: rest⟩ = .error .deopt ⟨regs, x :: v :: rest⟩ ∧
  _GUARD_TOS_ANY_DICT ⟨regs, v :: rest⟩ = .error .deopt ⟨regs, v :: rest⟩ ∧
  _GUARD_TOS_DICT ⟨regs, v :: rest⟩ = .error .deopt ⟨regs, v :: rest⟩ ∧
  _GUARD_TOS_FROZENDICT ⟨regs, v :: rest⟩ = .error .deopt ⟨regs, v :: rest⟩ ∧
  _GUARD_TOS_ANY_SET ⟨regs, v :: rest⟩ = .error .deopt ⟨regs, v :: rest⟩ ∧
  _GUARD_TOS_SET ⟨regs, v :: rest⟩ = .error .deopt ⟨regs, v :: rest⟩ ∧
  _GUARD_TOS_FROZENSET ⟨regs, v :: rest⟩ = .error .deopt ⟨regs, v :: rest⟩

theorem dictSetGuardsImm_proven : DictSetGuardsImm := by
  intro regs rest v x hv
  cases v
  case ref a => exact absurd rfl (hv a)
  all_goals
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    bc_simp [_GUARD_NOS_DICT_SUBSCRIPT, _GUARD_NOS_DICT_STORE_SUBSCRIPT, _GUARD_TOS_ANY_DICT,
      _GUARD_TOS_DICT, _GUARD_TOS_FROZENDICT, _GUARD_TOS_ANY_SET, _GUARD_TOS_SET, _GUARD_TOS_FROZENSET,
      mpSubscriptIsDict, mpAssSubscriptIsDict, isExactAnyDict, notDict, isExactDict, isExactFrozenDict,
      notSetKind]

theorem dictSetGuards_proven : DictSetGuards := by
  intro regs rest a x
  simp only
  refine ⟨fun d h => ?_, fun d h => ?_, fun items h => ?_, fun items h => ?_, fun i h => ?_,
    fun o h h1 h2 h3 h4 => ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    bc_simp [_GUARD_NOS_DICT_SUBSCRIPT, _GUARD_NOS_DICT_STORE_SUBSCRIPT, _GUARD_TOS_ANY_DICT,
      _GUARD_TOS_DICT, _GUARD_TOS_FROZENDICT, _GUARD_TOS_ANY_SET, mpSubscriptIsDict,
      mpAssSubscriptIsDict, isExactAnyDict, notDict, isExactDict, isExactFrozenDict, notSetKind, h]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    bc_simp [_GUARD_NOS_DICT_SUBSCRIPT, _GUARD_NOS_DICT_STORE_SUBSCRIPT, _GUARD_TOS_ANY_DICT,
      _GUARD_TOS_DICT, _GUARD_TOS_FROZENDICT, _GUARD_TOS_ANY_SET, mpSubscriptIsDict,
      mpAssSubscriptIsDict, isExactAnyDict, notDict, isExactDict, isExactFrozenDict, notSetKind, h]
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    bc_simp [_GUARD_NOS_DICT_SUBSCRIPT, _GUARD_TOS_ANY_DICT, _GUARD_TOS_ANY_SET, _GUARD_TOS_SET,
      _GUARD_TOS_FROZENSET, mpSubscriptIsDict, isExactAnyDict, notSetKind, h]
  · refine ⟨?_, ?_, ?_⟩ <;>
    bc_simp [_GUARD_TOS_ANY_SET, _GUARD_TOS_SET, _GUARD_TOS_FROZENSET, notSetKind, h]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun b hb => ?_, fun b hb => ?_, fun hno hlive => ?_⟩
    any_goals
      bc_simp [_GUARD_TOS_ANY_DICT, _GUARD_TOS_DICT, _GUARD_TOS_FROZENDICT, _GUARD_TOS_ANY_SET,
        _GUARD_TOS_SET, _GUARD_TOS_FROZENSET, isExactAnyDict, notDict, isExactDict, isExactFrozenDict,
        notSetKind, h]
    · cases b <;> bc_simp [_GUARD_NOS_DICT_SUBSCRIPT, hb]
    · cases b <;> bc_simp [_GUARD_NOS_DICT_STORE_SUBSCRIPT, hb]
    · have hbase : anyDictBase i regs.rt = .ok none regs.rt := by
        cases hib : i.base with
        | ref b =>
          obtain ⟨o, ho⟩ := (hlive b).resolve_left (by simp [hib])
          obtain ⟨n1, n2⟩ := hno b o hib ho
          cases o
          case dict d => exact absurd rfl (n1 d)
          case frozenDict d => exact absurd rfl (n2 d)
          all_goals simp [anyDictBase, hib, bind, EStateM.bind, getObj, ho, pure, EStateM.pure]
        | _ => simp [anyDictBase, hib, pure, EStateM.pure]
      constructor <;>
      bc_simp [_GUARD_NOS_DICT_SUBSCRIPT, _GUARD_NOS_DICT_STORE_SUBSCRIPT, mpSubscriptIsDict,
        mpAssSubscriptIsDict, h, hbase]
  · cases o <;> simp_all <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    bc_simp [_GUARD_NOS_DICT_SUBSCRIPT, _GUARD_NOS_DICT_STORE_SUBSCRIPT, _GUARD_TOS_ANY_DICT,
      _GUARD_TOS_DICT, _GUARD_TOS_FROZENDICT, _GUARD_TOS_ANY_SET, _GUARD_TOS_SET, _GUARD_TOS_FROZENSET,
      mpSubscriptIsDict, mpAssSubscriptIsDict, isExactAnyDict, notDict, isExactDict, isExactFrozenDict,
      notSetKind, h]

/-! ## The lookup

`dictProbe` is one `do_lookup` pass over the index table, `dictFindLive` the restart loop of
`_Py_dict_lookup`. The lemmas below are its steps, for any reader of the table (a dict, a frozendict)
and any comparison (which may run any code, so they hold for every object model). -/

theorem getDict_ref {a : Addr} {d : DictObj} {rt : Rt} (ha : rt.heap[a]? = some (.dict d)) :
    getDict (.ref a) rt = .ok d rt := by
  simp [getDict, bind, EStateM.bind, getObj, ha, pure, EStateM.pure]

theorem getFrozen_ref {a : Addr} {d : DictObj} {rt : Rt} (ha : rt.heap[a]? = some (.frozenDict d)) :
    getFrozen (.ref a) rt = .ok d rt := by
  simp [getFrozen, bind, EStateM.bind, getObj, ha, pure, EStateM.pure]

theorem eqBool_self (om : ObjModel) (ctx : Ctx) (k : Val) (rt : Rt) : eqBool om ctx k k rt = .ok true rt := by
  simp [eqBool, pure, EStateM.pure]

theorem eqBool_ne (om : ObjModel) (ctx : Ctx) (a b : Val) (rt : Rt) (hne : a ≠ b) :
    eqBool om ctx a b rt = (do om.isTrue ctx (← om.richCompare ctx a b 2)) rt := by
  simp [eqBool, hne]

/-- The first entry with a stamp also is the first entry with that stamp and its key. -/
theorem slotOf_of_findIdx {d : DictObj} {s j : Nat} {e : DictEntry}
    (hj : d.entries.findIdx? (·.stamp == s) = some j) (he : d.entries[j]? = some e) :
    dictSlotOf d e = some j := by
  unfold dictSlotOf
  rw [Array.findIdx?_eq_some_iff_getElem] at hj ⊢
  obtain ⟨hlt, hs, hpre⟩ := hj
  have hej : d.entries[j] = e := by simpa [Array.getElem?_eq_getElem hlt] using he
  refine ⟨hlt, ?_, fun i hi => ?_⟩
  · have : e.stamp = s := by simpa [hej] using hs
    simp [hej, this]
  · have := hpre i hi
    simp_all

/-! ### `compare_generic`'s re-check -/

/-- The keys object is still `dk`: the entry is found again by its slot, or the key changed. -/
theorem recheck_same {rt : Rt} {d d' : DictObj} {dk : Nat} {e : DictEntry} (hk : d'.keys = dk) :
    dictRecheck rt d dk e d' = match dictSlotOf d' e with
      | some j' => .holds j'
      | none => .changed := by
  unfold dictRecheck
  rw [if_pos (by simp [hk])]
  cases dictSlotOf d' e <;> rfl

/-- `compare_generic`'s re-check `dk == mp->ma_keys && ep->me_key == startkey`
(`Objects/dictobject.c:1198`) as `dictRecheck`, for every runtime `rt`, so for every allocator choice
`rt.keysReuse`, every table `d` the entry `e` was read from (keys identity `dk`) and every dict `d'`
the comparison left:
* `ma_keys` is still `dk`: `e`'s own slot decides, found again at its position (`dictSlotOf`) or,
  deleted (also when deleted and inserted again, a new slot), `changed`;
* another keys object that cannot be at `dk`'s address, whatever the allocator did: `dk` or the new
  one is `Py_EMPTY_KEYS` (static), or the new one is the table a resize of `dk` allocated while `dk`
  was still live (`d'.prevKeys = dk`): `changed`, a restart; also when the allocator did not place
  the new table at `dk`'s freed address (`keysReuse dk d'.keys = false`);
* the allocator did place it there (`keysAddrReused`) and the new table has the size and kind of
  `dk`, so `ep` is the slot with `e`'s C index `ix` in the new table: a live entry `e'` there passes
  exactly when its key is `e`'s key object (`keyIs`), at `e'`'s position; a slot past
  `dk_nentries` or deleted (`me_key == NULL`) fails;
* placed there with another size or kind: the model stops (`fault`). -/
def DictRecheckRules : Prop := ∀ (rt : Rt) (d : DictObj) (dk : Nat) (e : DictEntry) (d' : DictObj),
  (d'.keys = dk → dictRecheck rt d dk e d' = match dictSlotOf d' e with
      | some j' => .holds j'
      | none => .changed) ∧
  (d'.keys ≠ dk → (dk = 0 ∨ d'.keys = 0 ∨ d'.prevKeys = dk ∨ rt.keysReuse dk d'.keys = false) →
    dictRecheck rt d dk e d' = .changed) ∧
  (d'.keys ≠ dk → keysAddrReused rt dk d' = true → d'.log2Size = d.log2Size → d'.unicode = d.unicode →
    ∀ ix, d.slots.findIdx? (· == e.stamp) = some ix →
    (∀ s' j' e', d'.slots[ix]? = some s' → d'.entries.findIdx? (·.stamp == s') = some j' →
      d'.entries[j']? = some e' → dictRecheck rt d dk e d' = if keyIs rt e'.key e.key then .holds j' else .changed) ∧
    (d'.slots[ix]? = none → dictRecheck rt d dk e d' = .changed) ∧
    (∀ s', d'.slots[ix]? = some s' → d'.entries.findIdx? (·.stamp == s') = none →
      dictRecheck rt d dk e d' = .changed)) ∧
  (d'.keys ≠ dk → keysAddrReused rt dk d' = true → ¬(d'.log2Size = d.log2Size ∧ d'.unicode = d.unicode) →
    ∃ m, dictRecheck rt d dk e d' = .fault m)

theorem dictRecheckRules_proven : DictRecheckRules := by
  intro rt d dk e d'
  refine ⟨recheck_same, fun hk hno => ?_, fun hk hr hl hu ix hix => ⟨fun s' j' e' hs hj he => ?_, fun hs => ?_,
    fun s' hs hj => ?_⟩, fun hk hr hne => ?_⟩
  · have hr : keysAddrReused rt dk d' = false := by
      unfold keysAddrReused
      rcases hno with h | h | h | h <;> simp [h]
    simp [dictRecheck, hk, hr]
  · simp [dictRecheck, hk, hr, hl, hu, hix, hs, hj, he]
  · simp [dictRecheck, hk, hr, hl, hu, hix, hs]
  · simp [dictRecheck, hk, hr, hl, hu, hix, hs, hj]
  · have hb : (d'.log2Size == d.log2Size && d'.unicode == d.unicode) = false := by
      cases h1 : (d'.log2Size == d.log2Size) <;> cases h2 : (d'.unicode == d.unicode) <;> simp_all
    exact ⟨"a keys object of another size or kind at the freed table's address", by simp [dictRecheck, hk, hr, hb]⟩

section Steps
variable (rd : RM DictObj) (eq : Val → RM Bool) (key : Val) (h : Int) (dk mask : Nat)

/-- The rest of a pass from the slot after `i`. -/
abbrev probeRest (n i p : Nat) : RM (Option (Option Nat)) :=
  dictProbe rd eq key h dk mask n (probeNext mask i p).1 (probeNext mask i p).2

theorem probe_empty {n i p : Nat} {rt : Rt} {d : DictObj} (hrd : rd rt = .ok d rt) (hix : d.ixAt i = .empty) :
    dictProbe rd eq key h dk mask (n + 1) i p rt = .ok (some none) rt := by
  simp [dictProbe, bind, EStateM.bind, hrd, hix, pure, EStateM.pure]

theorem probe_dummy {n i p : Nat} {rt : Rt} {d : DictObj} (hrd : rd rt = .ok d rt) (hix : d.ixAt i = .dummy) :
    dictProbe rd eq key h dk mask (n + 1) i p rt = probeRest rd eq key h dk mask n i p rt := by
  simp [dictProbe, bind, EStateM.bind, hrd, hix]

section Entry
variable {n i p s j : Nat} {rt : Rt} {d : DictObj} {e : DictEntry}
  (hrd : rd rt = .ok d rt) (hix : d.ixAt i = .entry s)
  (hj : d.entries.findIdx? (·.stamp == s) = some j) (he : d.entries[j]? = some e)
include hrd hix hj he

/-- `compare_unicode_unicode`: no code runs. -/
theorem probe_uni (hu : d.unicode = true) (hs : isExactStr key = true) :
    dictProbe rd eq key h dk mask (n + 1) i p rt =
      if e.key = key then .ok (some (some j)) rt else probeRest rd eq key h dk mask n i p rt := by
  by_cases hk : e.key = key <;> simp [dictProbe, bind, EStateM.bind, hrd, hix, hj, he, hu, hs, hk, pure, EStateM.pure]

/-- `compare_generic`'s identity test. -/
theorem probe_ident (hu : d.unicode = false) (hk : e.key = key) :
    dictProbe rd eq key h dk mask (n + 1) i p rt = .ok (some (some j)) rt := by
  simp [dictProbe, bind, EStateM.bind, hrd, hix, hj, he, hu, hk, pure, EStateM.pure]

/-- Not the unicode-unicode case and not the identity case. -/
def NotShortcut (d : DictObj) (e : DictEntry) (key : Val) : Prop :=
  ¬(d.unicode = true ∧ isExactStr key = true) ∧ ¬(d.unicode = false ∧ e.key = key)

/-- An entry with another hash is passed over, nothing called. -/
theorem probe_otherHash (hns : NotShortcut d e key) (hh : e.hash ≠ h) :
    dictProbe rd eq key h dk mask (n + 1) i p rt = probeRest rd eq key h dk mask n i p rt := by
  obtain ⟨h1, h2⟩ := hns
  have hb1 : (d.unicode && isExactStr key) = false := by
    cases hu : d.unicode <;> cases hs : isExactStr key <;> simp_all
  have hb2 : (!d.unicode && e.key == key) = false := by
    cases hu : d.unicode <;> by_cases hk : e.key = key <;> simp_all
  simp [dictProbe, bind, EStateM.bind, hrd, hix, hj, he, hb1, hb2, hh]

/-- The comparison's error is the pass's result. -/
theorem probe_cmpErr (hns : NotShortcut d e key) (hh : e.hash = h) {err : Err} {rt' : Rt}
    (hc : eq e.key rt = .error err rt') :
    dictProbe rd eq key h dk mask (n + 1) i p rt = .error err rt' := by
  obtain ⟨h1, h2⟩ := hns
  have hb1 : (d.unicode && isExactStr key) = false := by
    cases hu : d.unicode <;> cases hs : isExactStr key <;> simp_all
  have hb2 : (!d.unicode && e.key == key) = false := by
    cases hu : d.unicode <;> by_cases hk : e.key = key <;> simp_all
  simp [dictProbe, bind, EStateM.bind, hrd, hix, hj, he, hb1, hb2, hh, hc]

/-- After the comparison, `compare_generic`'s re-check (`dictRecheck`, in the runtime the comparison
left, whose `keysReuse` is the allocator's choice): when it holds at `j'`, true is found at `j'` and
false goes on to the next probe slot in the table as the comparison left it, with `dk` now naming the
keys object at that address; when it fails the pass ends in a restart (`none`) whatever the answer. -/
theorem probe_cmp (hns : NotShortcut d e key) (hh : e.hash = h) {c : Bool} {rt' : Rt} {d' : DictObj}
    (hc : eq e.key rt = .ok c rt') (hrd' : rd rt' = .ok d' rt') :
    dictProbe rd eq key h dk mask (n + 1) i p rt =
      match dictRecheck rt' d dk e d' with
      | .holds j' => if c then .ok (some (some j')) rt' else probeRest rd eq key h d'.keys mask n i p rt'
      | .changed => .ok none rt'
      | .fault m => .error (.fault m) rt' := by
  obtain ⟨h1, h2⟩ := hns
  have hb1 : (d.unicode && isExactStr key) = false := by
    cases hu : d.unicode <;> cases hs : isExactStr key <;> simp_all
  have hb2 : (!d.unicode && e.key == key) = false := by
    cases hu : d.unicode <;> by_cases hk : e.key = key <;> simp_all
  cases hr : dictRecheck rt' d dk e d' with
  | holds j' =>
    cases c <;> simp [dictProbe, bind, EStateM.bind, hrd, hix, hj, he, hb1, hb2, hh, hc, hrd', hr, get, getThe,
      MonadStateOf.get, EStateM.get, pure, EStateM.pure]
  | changed => simp [dictProbe, bind, EStateM.bind, hrd, hix, hj, he, hb1, hb2, hh, hc, hrd', hr, get, getThe,
      MonadStateOf.get, EStateM.get, pure, EStateM.pure]
  | fault m => simp [dictProbe, bind, EStateM.bind, hrd, hix, hj, he, hb1, hb2, hh, hc, hrd', hr, get, getThe,
      MonadStateOf.get, EStateM.get, fault, throw, throwThe, MonadExceptOf.throw, EStateM.throw]

end Entry

/-- `_Py_dict_lookup`'s loop: one pass from `hash & mask` of the table as it is; an answer ends it, a
restart (`none`) begins the lookup again with one unit less of restart fuel, an error is the result. -/
theorem findLive_succ {f : Nat} {rt : Rt} {d : DictObj} (hrd : rd rt = .ok d rt) :
    dictFindLive rd eq key h (f + 1) rt =
      (do match ← dictProbe rd eq key h d.keys d.mask d.probeFuel (sizeT h &&& d.mask) (sizeT h) with
          | some r => pure r
          | none => dictFindLive rd eq key h f) rt := by
  rw [dictFindLive.eq_2]
  simp only [bind, EStateM.bind, hrd]
  rfl

end Steps

/-- The steps of a pass of `do_lookup` (`Objects/dictobject.c:1081-1123`) and of `_Py_dict_lookup`'s
restart loop (`:1328-1391`), for every table reader `rd` that reads without effects, every comparison
`eq` (any code: every object model), key, hash, keys identity `dk`, slot `i` and `perturb` `p`; `nx`
is the next probe slot `probeNext mask i p = (mask & (i*5 + (p >> 5) + 1), p >> 5)`, which follows
the index walk and so can be `i` again. The slot `d.ixAt i` decides: `DKIX_EMPTY` ends the pass
not found, `DKIX_DUMMY` goes on at `nx`; an entry `e` (the first with the slot's stamp): in a unicode
table an exact str key is found exactly when `e.key = key`, else goes on, no code run
(`compare_unicode_unicode`); in a general table `e.key = key` is found at once (`compare_generic`'s
identity test); otherwise (`NotShortcut`) an entry with another hash goes on, nothing called, and one
with the hash is compared, `eq e.key` (the stored key on the left): its error is the result; after
it, `compare_generic`'s re-check (`DictRecheckRules`, in the runtime the comparison left, for every
allocator choice): when it holds at `j'`, true is found at `j'` and false goes on at `nx` in the
table as the comparison left it, with `dk` now the identity of the keys object at that address;
when it fails the pass ends in `DKIX_KEY_CHANGED` (`none`) whatever it answered; a keys object of
another shape at the old address stops the model. The lookup runs one pass from
`sizeT hash & mask` with `perturb = sizeT hash` over the table as it is (its keys identity and
mask); a restart begins again. -/
def DictLookupSteps : Prop := DictRecheckRules ∧ ∀ (rd : RM DictObj) (eq : Val → RM Bool) (key : Val) (h : Int) (dk mask n i p : Nat)
    (rt : Rt) (d : DictObj), rd rt = .ok d rt →
  let pass := dictProbe rd eq key h dk mask (n + 1) i p
  let nx := probeNext mask i p
  let rest := dictProbe rd eq key h dk mask n nx.1 nx.2
  (d.ixAt i = .empty → pass rt = .ok (some none) rt) ∧
  (d.ixAt i = .dummy → pass rt = rest rt) ∧
  (∀ s j e, d.ixAt i = .entry s → d.entries.findIdx? (·.stamp == s) = some j → d.entries[j]? = some e →
    (d.unicode = true → isExactStr key = true →
      pass rt = if e.key = key then .ok (some (some j)) rt else rest rt) ∧
    (d.unicode = false → e.key = key → pass rt = .ok (some (some j)) rt) ∧
    (NotShortcut d e key → e.hash ≠ h → pass rt = rest rt) ∧
    (NotShortcut d e key → e.hash = h →
      (∀ err rt', eq e.key rt = .error err rt' → pass rt = .error err rt') ∧
      (∀ c rt' d', eq e.key rt = .ok c rt' → rd rt' = .ok d' rt' →
        pass rt = match dictRecheck rt' d dk e d' with
          | .holds j' => if c then .ok (some (some j')) rt'
            else dictProbe rd eq key h d'.keys mask n nx.1 nx.2 rt'
          | .changed => .ok none rt'
          | .fault m => .error (.fault m) rt'))) ∧
  (∀ f, dictFindLive rd eq key h (f + 1) rt =
      (do match ← dictProbe rd eq key h d.keys d.mask d.probeFuel (sizeT h &&& d.mask) (sizeT h) with
          | some r => pure r
          | none => dictFindLive rd eq key h f) rt)

theorem dictLookupSteps_proven : DictLookupSteps := by
  refine ⟨dictRecheckRules_proven, ?_⟩
  intro rd eq key h dk mask n i p rt d hrd
  refine ⟨fun hix => probe_empty rd eq key h dk mask hrd hix, fun hix => probe_dummy rd eq key h dk mask hrd hix,
    fun s j e hix hj he => ⟨fun hu hs => probe_uni rd eq key h dk mask hrd hix hj he hu hs,
      fun hu hk => probe_ident rd eq key h dk mask hrd hix hj he hu hk,
      fun hns hh => probe_otherHash rd eq key h dk mask hrd hix hj he hns hh,
      fun hns hh => ⟨fun err rt' hc => probe_cmpErr rd eq key h dk mask hrd hix hj he hns hh hc,
        fun c rt' d' hc hrd' => probe_cmp rd eq key h dk mask hrd hix hj he hns hh hc hrd'⟩⟩,
    fun f => findLive_succ rd eq key h hrd⟩

/-! ### Consequences: the probe sequence brings an entry back -/

section Revisit
variable (rd : RM DictObj) (eq : Val → RM Bool) (key : Val)

/-- A false comparison that leaves the table as it was goes on at the next probe slot. -/
theorem step_false {h : Int} {dk mask n i p s j : Nat} {rt rt' : Rt} {d : DictObj} {e : DictEntry}
    (hrd : rd rt = .ok d rt) (hix : d.ixAt i = .entry s)
    (hj : d.entries.findIdx? (·.stamp == s) = some j) (he : d.entries[j]? = some e)
    (hns : NotShortcut d e key) (hh : e.hash = h) (hdk : d.keys = dk)
    (hc : eq e.key rt = .ok false rt') (hrd' : rd rt' = .ok d rt') :
    dictProbe rd eq key h dk mask (n + 1) i p rt = probeRest rd eq key h dk mask n i p rt' := by
  subst hdk
  rw [probe_cmp rd eq key h d.keys mask hrd hix hj he hns hh hc hrd', recheck_same rfl, slotOf_of_findIdx hj he]
  rfl

/-- A true comparison that leaves the table as it was is found at the entry. -/
theorem step_true {h : Int} {dk mask n i p s j : Nat} {rt rt' : Rt} {d : DictObj} {e : DictEntry}
    (hrd : rd rt = .ok d rt) (hix : d.ixAt i = .entry s)
    (hj : d.entries.findIdx? (·.stamp == s) = some j) (he : d.entries[j]? = some e)
    (hns : NotShortcut d e key) (hh : e.hash = h) (hdk : d.keys = dk)
    (hc : eq e.key rt = .ok true rt') (hrd' : rd rt' = .ok d rt') :
    dictProbe rd eq key h dk mask (n + 1) i p rt = .ok (some (some j)) rt' := by
  subst hdk
  rw [probe_cmp rd eq key h d.keys mask hrd hix hj he hns hh hc hrd', recheck_same rfl, slotOf_of_findIdx hj he]
  rfl

theorem notShortcut_general {d : DictObj} {e : DictEntry} (hu : d.unicode = false) (hk : e.key ≠ key) :
    NotShortcut d e key := ⟨by simp [hu], fun h => hk h.2⟩

theorem notShortcut_of {d : DictObj} {e : DictEntry} (hu : ¬(d.unicode = true ∧ isExactStr key = true))
    (hk : e.key ≠ key) : NotShortcut d e key := ⟨hu, fun h => hk h.2⟩

theorem mask8 {d : DictObj} (hl : d.log2Size = 3) : d.mask = 7 := by simp [DictObj.mask, hl]

theorem fuel3 (d : DictObj) : ∃ n, d.probeFuel = n + 3 := ⟨d.indices.size + 61, by unfold DictObj.probeFuel; omega⟩

/-- Hash 224 in an 8-slot general table whose slot 0 holds `e` and slot 1 is empty (`{x: v}` with
`hash(x) == 224`): the walk is slot 0, then `7 & (0*5 + (224 >> 5) + 1) = 0` again, then slot 1.
So with comparisons that leave the table as it was, a true first answer is found at once and a false
one compares the same stored key a second time, whose answer decides. -/
theorem find224 {f s j : Nat} {rt rt1 rt2 : Rt} {d : DictObj} {e : DictEntry} {c1 c2 : Bool}
    (hrd : rd rt = .ok d rt) (hl : d.log2Size = 3) (hu : d.unicode = false)
    (h0 : d.ixAt 0 = .entry s) (h1 : d.ixAt 1 = .empty)
    (hj : d.entries.findIdx? (·.stamp == s) = some j) (he : d.entries[j]? = some e)
    (hh : e.hash = 224) (hk : e.key ≠ key)
    (hc1 : eq e.key rt = .ok c1 rt1) (hrd1 : rd rt1 = .ok d rt1)
    (hc2 : eq e.key rt1 = .ok c2 rt2) (hrd2 : rd rt2 = .ok d rt2) :
    dictFindLive rd eq key 224 (f + 1) rt =
      if c1 then .ok (some j) rt1 else if c2 then .ok (some j) rt2 else .ok none rt2 := by
  have hns := notShortcut_general key hu hk
  obtain ⟨n, hn⟩ := fuel3 d
  rw [findLive_succ rd eq key 224 hrd]
  simp only [bind, EStateM.bind]
  rw [mask8 hl, hn]
  have hs0 : sizeT 224 &&& 7 = 0 := by decide
  have hs1 : sizeT 224 = 224 := by decide
  rw [hs0, hs1]
  have hp1 : probeNext 7 0 224 = (0, 7) := by decide
  have hp2 : probeNext 7 0 7 = (1, 0) := by decide
  cases c1
  · rw [show n + 3 = (n + 2) + 1 from rfl, step_false rd eq key hrd h0 hj he hns hh rfl hc1 hrd1]
    simp only [probeRest, hp1]
    cases c2
    · rw [show n + 2 = (n + 1) + 1 from rfl, step_false rd eq key hrd1 h0 hj he hns hh rfl hc2 hrd2]
      simp only [probeRest, hp2]
      rw [probe_empty rd eq key 224 d.keys 7 hrd2 h1]
      simp [pure, EStateM.pure]
    · rw [show n + 2 = (n + 1) + 1 from rfl, step_true rd eq key hrd1 h0 hj he hns hh rfl hc2 hrd2]
      simp [pure, EStateM.pure]
  · rw [show n + 3 = (n + 2) + 1 from rfl, step_true rd eq key hrd h0 hj he hns hh rfl hc1 hrd1]
    simp [pure, EStateM.pure]

/-- `(size_t)-2`. -/
def sizeTNeg2 : Nat := 18446744073709551614

theorem probeNext_stay : ∀ m, m < 12 → probeNext 7 6 (sizeTNeg2 >>> (5 * m)) = (6, sizeTNeg2 >>> (5 * (m + 1))) := by
  decide

theorem probeNext_leave : probeNext 7 6 (sizeTNeg2 >>> (5 * 12)) = (7, 0) := by decide

/-- Hash -2 in an 8-slot general table whose slot 6 holds `e` and slot 7 is empty: `perturb` keeps
`i = 6` for twelve steps (`(2^64 - 2) >> 5k` is `2^(64-5k) - 1`, odd times 7 mod 8, so
`6*5 + 7 + 1 = 38 = 6 mod 8`), and only when it reaches 0 does the walk move on to slot 7. So
comparisons that answer false and leave the table as it was are made 13 times, the 13th from the
state the 12th left, before the key is reported missing. -/
theorem findNeg2 {f s j : Nat} {d : DictObj} {e : DictEntry} (rts : Nat → Rt)
    (hrd : ∀ m, m ≤ 13 → rd (rts m) = .ok d (rts m)) (hl : d.log2Size = 3) (hu : d.unicode = false)
    (h6 : d.ixAt 6 = .entry s) (h7 : d.ixAt 7 = .empty)
    (hj : d.entries.findIdx? (·.stamp == s) = some j) (he : d.entries[j]? = some e)
    (hh : e.hash = -2) (hk : e.key ≠ key)
    (hc : ∀ m, m < 13 → eq e.key (rts m) = .ok false (rts (m + 1))) :
    dictFindLive rd eq key (-2) (f + 1) (rts 0) = .ok none (rts 13) := by
  have hns := notShortcut_general key hu hk
  have chain : ∀ k, k ≤ 12 → ∀ n, dictProbe rd eq key (-2) d.keys 7 (n + k + 2) 6
      (sizeTNeg2 >>> (5 * (12 - k))) (rts (12 - k)) = .ok (some none) (rts 13) := by
    intro k
    induction k with
    | zero =>
      intro _ n
      rw [show n + 0 + 2 = (n + 1) + 1 from rfl,
        step_false rd eq key (hrd 12 (by omega)) h6 hj he hns hh rfl (hc 12 (by omega)) (hrd 13 (by omega))]
      simp only [probeRest, probeNext_leave]
      exact probe_empty rd eq key (-2) d.keys 7 (hrd 13 (by omega)) h7
    | succ k ih =>
      intro hk12 n
      have hm : 12 - (k + 1) + 1 = 12 - k := by omega
      rw [show n + (k + 1) + 2 = (n + k + 2) + 1 by omega,
        step_false rd eq key (hrd _ (by omega)) h6 hj he hns hh rfl (hc _ (by omega)) (hrd _ (by omega))]
      simp only [probeRest, probeNext_stay (12 - (k + 1)) (by omega), hm]
      exact ih (by omega) n
  obtain ⟨n, hn⟩ := fuel3 d
  rw [findLive_succ rd eq key (-2) (hrd 0 (by omega))]
  simp only [bind, EStateM.bind]
  rw [mask8 hl]
  have hs : sizeT (-2) = sizeTNeg2 := by decide
  have hs6 : sizeTNeg2 &&& 7 = 6 := by decide
  have hpf : d.probeFuel = (n - 11) + 12 + 2 := by
    have : 64 ≤ d.probeFuel := by simp [DictObj.probeFuel]
    omega
  rw [hs, hs6, hpf]
  have := chain 12 (Nat.le_refl _) (n - 11)
  simp only [Nat.sub_self, Nat.mul_zero, Nat.shiftRight_zero] at this
  rw [this]
  simp [pure, EStateM.pure]

/-- A restart: a comparison after which `compare_generic`'s re-check fails (`DictRecheckRules`: the
keys object was replaced by one not at its address, such as the table a resize made, or the entry it
compared is no longer there, deleted or deleted and inserted again, which is a new entry) ends the
pass, whatever it answered, and the lookup begins again on the
table as it now is: when that table's first probe slot holds an entry `e1` of the hash whose
comparison leaves it as it is, and the next probe slot is empty, that second comparison alone
decides. -/
theorem findRestart {h : Int} {f s j s1 j1 : Nat} {rt rt1 rt2 : Rt} {d d1 : DictObj} {e e1 : DictEntry}
    {c1 c2 : Bool}
    (hrd : rd rt = .ok d rt)
    (h0 : d.ixAt (sizeT h &&& d.mask) = .entry s)
    (hj : d.entries.findIdx? (·.stamp == s) = some j) (he : d.entries[j]? = some e)
    (hns : NotShortcut d e key) (hh : e.hash = h)
    (hc1 : eq e.key rt = .ok c1 rt1) (hrd1 : rd rt1 = .ok d1 rt1)
    (hgone : dictRecheck rt1 d d.keys e d1 = .changed)
    (h10 : d1.ixAt (sizeT h &&& d1.mask) = .entry s1)
    (h11 : d1.ixAt (probeNext d1.mask (sizeT h &&& d1.mask) (sizeT h)).1 = .empty)
    (hj1 : d1.entries.findIdx? (·.stamp == s1) = some j1) (he1 : d1.entries[j1]? = some e1)
    (hns1 : NotShortcut d1 e1 key) (hh1 : e1.hash = h)
    (hc2 : eq e1.key rt1 = .ok c2 rt2) (hrd2 : rd rt2 = .ok d1 rt2) :
    dictFindLive rd eq key h (f + 2) rt = if c2 then .ok (some j1) rt2 else .ok none rt2 := by
  obtain ⟨n, hn⟩ := fuel3 d
  obtain ⟨n1, hn1⟩ := fuel3 d1
  have tail : dictFindLive rd eq key h (f + 1) rt1 = if c2 then .ok (some j1) rt2 else .ok none rt2 := by
    rw [findLive_succ rd eq key h hrd1]
    simp only [bind, EStateM.bind]
    rw [hn1, show n1 + 3 = (n1 + 2) + 1 from rfl]
    cases c2
    · rw [step_false rd eq key hrd1 h10 hj1 he1 hns1 hh1 rfl hc2 hrd2]
      simp only [probeRest]
      rw [show n1 + 2 = (n1 + 1) + 1 from rfl, probe_empty rd eq key h d1.keys d1.mask hrd2 h11]
      simp [pure, EStateM.pure]
    · rw [step_true rd eq key hrd1 h10 hj1 he1 hns1 hh1 rfl hc2 hrd2]
      simp [pure, EStateM.pure]
  rw [findLive_succ rd eq key h hrd]
  simp only [bind, EStateM.bind]
  rw [hn, show n + 3 = (n + 2) + 1 from rfl, probe_cmp rd eq key h d.keys d.mask hrd h0 hj he hns hh hc1 hrd1,
    hgone]
  simp [tail]

/-- A comparison answering true after which `compare_generic`'s re-check holds at `j'` is found at
`j'`, in the dict as the comparison left it: the entry itself when the keys object is still the same,
or, when the allocator put a new table at the freed one's address (`DictRecheckRules`), the entry of
that table in the slot with the same C index, when its key is the key object compared. -/
theorem findHolds {h : Int} {f s j j' : Nat} {rt rt1 : Rt} {d d1 : DictObj} {e : DictEntry}
    (hrd : rd rt = .ok d rt)
    (h0 : d.ixAt (sizeT h &&& d.mask) = .entry s)
    (hj : d.entries.findIdx? (·.stamp == s) = some j) (he : d.entries[j]? = some e)
    (hns : NotShortcut d e key) (hh : e.hash = h)
    (hc1 : eq e.key rt = .ok true rt1) (hrd1 : rd rt1 = .ok d1 rt1)
    (hholds : dictRecheck rt1 d d.keys e d1 = .holds j') :
    dictFindLive rd eq key h (f + 1) rt = .ok (some j') rt1 := by
  obtain ⟨n, hn⟩ := fuel3 d
  rw [findLive_succ rd eq key h hrd]
  simp only [bind, EStateM.bind]
  rw [hn, show n + 3 = (n + 2) + 1 from rfl, probe_cmp rd eq key h d.keys d.mask hrd h0 hj he hns hh hc1 hrd1,
    hholds]
  simp [pure, EStateM.pure]

end Revisit

/-! ## Failure of `hash()` -/

theorem bind_ok' {α β : Type} {m : RM α} {f : α → RM β} {s s' : Rt} {x : α} (h : m s = .ok x s') :
    (m >>= f) s = f x s' := by simp [bind, EStateM.bind, h]

theorem bind_err' {α β : Type} {m : RM α} {f : α → RM β} {s s' : Rt} {e : Err} (h : m s = .error e s') :
    (m >>= f) s = .error e s' := by simp [bind, EStateM.bind, h]

theorem raiseVal_bind {α β : Type} (v : Val) (f : α → RM β) : (raiseVal v >>= f) = (raiseVal v : RM β) := by
  funext rt
  simp only [raiseVal, bind, EStateM.bind]
  cases h : setObject v rt <;>
  simp [throw, throwThe, MonadExcept.throw, EStateM.throw, MonadExceptOf.throw]

theorem typeError_bind {α β : Type} (msg : String) (f : α → RM β) :
    (typeError msg >>= f) = (typeError msg : RM β) := by
  funext rt
  simp only [typeError, raiseS, bind, EStateM.bind]
  cases h : newExc (.cls "TypeError") [.str msg] rt with
  | ok v s =>
    have := congrFun (raiseVal_bind v f) s
    simpa only [bind, EStateM.bind] using this
  | error e s => rfl

/-- `_PyObject_HashFast` then `dict_unhashable_type`/`set_unhashable_type` on a key whose `hash()`
raises an exact `TypeError`: `TypeError("cannot use '%T' as a WHAT (%S)")`. -/
theorem hashFor_typeError {β : Type} (om : ObjModel) (ctx : Ctx) (w : String) (k : Val) (f : Int → RM β)
    (rt rt' rt'' : Rt) (ev : Val) (m q : String)
    (hh : om.hash ctx k rt = .error (.exc ev) rt') (ht : typeOf ev rt' = .ok (.cls "TypeError") rt')
    (hs : om.str ctx ev rt' = .ok (.str m) rt'') (hq : typeQualName k rt'' = .ok q rt'') :
    (hashFor om ctx w k >>= f) rt = (typeError s!"cannot use '{q}' as a {w} ({m})" : RM β) rt'' := by
  have h1 : hashFor om ctx w k rt = (typeError s!"cannot use '{q}' as a {w} ({m})" : RM Int) rt'' := by
    simp [hashFor, tryExc, hh, unhashableType, bind, EStateM.bind, ht, hs, hq]
  have h2 := congrFun (typeError_bind (s!"cannot use '{q}' as a {w} ({m})") f) rt''
  simp only [bind, EStateM.bind] at h2 ⊢
  rw [h1]
  exact h2

/-- Any other exception from `hash()` is re-raised as it is. -/
theorem hashFor_other {β : Type} (om : ObjModel) (ctx : Ctx) (w : String) (k : Val) (f : Int → RM β)
    (rt rt' : Rt) (ev t : Val) (hh : om.hash ctx k rt = .error (.exc ev) rt') (ht : typeOf ev rt' = .ok t rt')
    (hne : t ≠ .cls "TypeError") :
    (hashFor om ctx w k >>= f) rt = .error (.exc ev) rt' := by
  have hb : (t == .cls "TypeError") = false := by simpa using hne
  simp [hashFor, tryExc, hh, unhashableType, bind, EStateM.bind, ht, hb, throw, throwThe,
    MonadExcept.throw, EStateM.throw, MonadExceptOf.throw]

theorem hashFor_ok {β : Type} (om : ObjModel) (ctx : Ctx) (w : String) (k : Val) (f : Int → RM β)
    (rt rt' : Rt) (hv : Int) (hh : om.hash ctx k rt = .ok hv rt') :
    (hashFor om ctx w k >>= f) rt = f hv rt' := by
  simp [hashFor, tryExc, hh, bind, EStateM.bind]

/-! ## `_PyDict_Subscript` -/

/-- An exact dict (`fr = false`) or frozendict (`fr = true`). -/
def anyDictObj (fr : Bool) (d : DictObj) : Obj := if fr then .frozenDict d else .dict d

/-- What `dict_unhashable_type` names the container (`Objects/dictobject.c:2452-2457`). -/
def keyWord (fr : Bool) : String := if fr then "frozendict key" else "dict key"

/-- `PyObject_RichCompare(stored, key, Py_EQ)` then its truth: `compare_generic`'s comparison of a
stored key that is not the key itself (`eqBool_ne`). -/
abbrev cmpEq (om : ObjModel) (ctx : Ctx) (a b : Val) : RM Bool := do om.isTrue ctx (← om.richCompare ctx a b 2)

theorem storage_any (fr : Bool) (d : DictObj) (a : Addr) (rt : Rt) (h : rt.heap[a]? = some (anyDictObj fr d)) :
    anyDictStorage (.ref a) rt = .ok (.ref a, fr) rt := by
  cases fr <;> simp_all [anyDictObj, anyDictStorage, bind, EStateM.bind, getObj, pure, EStateM.pure]

theorem storage_inst (fr : Bool) (d : DictObj) (a b : Addr) (i : InstObj) (rt : Rt)
    (h : rt.heap[a]? = some (.inst i)) (hb : i.base = .ref b) (hd : rt.heap[b]? = some (anyDictObj fr d)) :
    anyDictStorage (.ref a) rt = .ok (.ref b, fr) rt := by
  cases fr <;> simp_all [anyDictObj, anyDictStorage, anyDictBase, bind, EStateM.bind, getObj, pure, EStateM.pure]

theorem anyReader_ref {b : Addr} {fr : Bool} {d : DictObj} {rt : Rt} (h : rt.heap[b]? = some (anyDictObj fr d)) :
    anyReader (.ref b) fr rt = .ok d rt := by
  cases fr
  · exact getDict_ref (by simpa [anyDictObj] using h)
  · exact getFrozen_ref (by simpa [anyDictObj] using h)

theorem exact_any (fr : Bool) (d : DictObj) (a : Addr) (rt : Rt) (h : rt.heap[a]? = some (anyDictObj fr d)) :
    isExactAnyDict (.ref a) rt = .ok true rt := by
  cases fr <;> simp_all [anyDictObj, isExactAnyDict, bind, EStateM.bind, getObj, pure, EStateM.pure]

theorem exact_inst (a : Addr) (i : InstObj) (rt : Rt) (h : rt.heap[a]? = some (.inst i)) :
    isExactAnyDict (.ref a) rt = .ok false rt := by
  simp_all [isExactAnyDict, bind, EStateM.bind, getObj, pure, EStateM.pure]

section AnyLookup
variable (om : ObjModel) (ctx : Ctx) (b : Addr) (fr : Bool) (k : Val)

/-- The lookup function `anyDictLookup` passes on: `eqBool`, i.e. `PyObject_RichCompareBool(stored, key, Py_EQ)`. -/
abbrev keyEq : Val → RM Bool := fun k' => eqBool om ctx k' k

/-- `anyDictLookup` reads the value of what the live lookup found from the table it left. -/
theorem lookup_of_find {hv : Int} {rt rt' : Rt} {r : Option Nat} {d' : DictObj}
    (hf : dictFindLive (anyReader (.ref b) fr) (keyEq om ctx k) k hv dictRestartFuel rt = .ok r rt')
    (hd' : rt'.heap[b]? = some (anyDictObj fr d')) :
    anyDictLookup om ctx (.ref b) fr k hv rt = .ok (r.bind fun i => d'.entries[i]?.map (·.value)) rt' := by
  unfold anyDictLookup
  simp only [bind, EStateM.bind, hf]
  cases r with
  | none => simp [pure, EStateM.pure]
  | some i => simp only [EStateM.bind, anyReader_ref hd', pure, EStateM.pure]; rfl

theorem lookup_of_findErr {hv : Int} {rt rt' : Rt} {err : Err}
    (hf : dictFindLive (anyReader (.ref b) fr) (keyEq om ctx k) k hv dictRestartFuel rt = .error err rt') :
    anyDictLookup om ctx (.ref b) fr k hv rt = .error err rt' := by
  unfold anyDictLookup
  simp only [bind, EStateM.bind, hf]

theorem keyEq_cmp {a : Val} (hne : a ≠ k) : keyEq om ctx k a = cmpEq om ctx a k := by
  funext rt; exact eqBool_ne om ctx a k rt hne

theorem restartFuel_eq : dictRestartFuel = (dictRestartFuel - 2) + 2 := rfl

/-- `find224` through `anyDictLookup`. -/
theorem lookup224 {rt rt1 rt2 : Rt} {d : DictObj} {s j : Nat} {e : DictEntry} {c1 c2 : Bool}
    (hd : rt.heap[b]? = some (anyDictObj fr d)) (hl : d.log2Size = 3) (hu : d.unicode = false)
    (h0 : d.ixAt 0 = .entry s) (h1 : d.ixAt 1 = .empty)
    (hj : d.entries.findIdx? (·.stamp == s) = some j) (he : d.entries[j]? = some e)
    (hh : e.hash = 224) (hk : e.key ≠ k)
    (hc1 : cmpEq om ctx e.key k rt = .ok c1 rt1) (hd1 : rt1.heap[b]? = some (anyDictObj fr d))
    (hc2 : cmpEq om ctx e.key k rt1 = .ok c2 rt2) (hd2 : rt2.heap[b]? = some (anyDictObj fr d)) :
    anyDictLookup om ctx (.ref b) fr k 224 rt =
      if c1 then .ok (some e.value) rt1 else if c2 then .ok (some e.value) rt2 else .ok none rt2 := by
  have hkc := keyEq_cmp om ctx k hk
  have F := find224 (anyReader (.ref b) fr) (keyEq om ctx k) k (f := dictRestartFuel - 1) (anyReader_ref hd) hl hu
    h0 h1 hj he hh hk (by rw [hkc]; exact hc1) (anyReader_ref hd1) (by rw [hkc]; exact hc2) (anyReader_ref hd2)
  rw [show dictRestartFuel - 1 + 1 = dictRestartFuel from rfl] at F
  cases c1
  · cases c2
    · simp only [Bool.false_eq_true, ↓reduceIte] at F ⊢
      simpa using lookup_of_find om ctx b fr k F hd2
    · simp only [Bool.false_eq_true, ↓reduceIte] at F ⊢
      simpa [he] using lookup_of_find om ctx b fr k F hd2
  · simp only [↓reduceIte] at F ⊢
    simpa [he] using lookup_of_find om ctx b fr k F hd1

/-- `findNeg2` through `anyDictLookup`. -/
theorem lookupNeg2 {d : DictObj} {s j : Nat} {e : DictEntry} (rts : Nat → Rt)
    (hd : ∀ m, m ≤ 13 → (rts m).heap[b]? = some (anyDictObj fr d)) (hl : d.log2Size = 3) (hu : d.unicode = false)
    (h6 : d.ixAt 6 = .entry s) (h7 : d.ixAt 7 = .empty)
    (hj : d.entries.findIdx? (·.stamp == s) = some j) (he : d.entries[j]? = some e)
    (hh : e.hash = -2) (hk : e.key ≠ k)
    (hc : ∀ m, m < 13 → cmpEq om ctx e.key k (rts m) = .ok false (rts (m + 1))) :
    anyDictLookup om ctx (.ref b) fr k (-2) (rts 0) = .ok none (rts 13) := by
  have hkc := keyEq_cmp om ctx k hk
  have F := findNeg2 (anyReader (.ref b) fr) (keyEq om ctx k) k (f := dictRestartFuel - 1) rts
    (fun m hm => anyReader_ref (hd m hm)) hl hu h6 h7 hj he hh hk (fun m hm => by rw [hkc]; exact hc m hm)
  rw [show dictRestartFuel - 1 + 1 = dictRestartFuel from rfl] at F
  simpa using lookup_of_find om ctx b fr k F (hd 13 (Nat.le_refl _))

/-- `findRestart` through `anyDictLookup`. -/
theorem lookupRestart {hv : Int} {rt rt1 rt2 : Rt} {d d1 : DictObj} {s j s1 j1 : Nat} {e e1 : DictEntry}
    {c1 c2 : Bool} (hd : rt.heap[b]? = some (anyDictObj fr d))
    (h0 : d.ixAt (sizeT hv &&& d.mask) = .entry s)
    (hj : d.entries.findIdx? (·.stamp == s) = some j) (he : d.entries[j]? = some e)
    (hu : ¬(d.unicode = true ∧ isExactStr k = true)) (hk : e.key ≠ k) (hh : e.hash = hv)
    (hc1 : cmpEq om ctx e.key k rt = .ok c1 rt1) (hd1 : rt1.heap[b]? = some (anyDictObj fr d1))
    (hgone : dictRecheck rt1 d d.keys e d1 = .changed)
    (h10 : d1.ixAt (sizeT hv &&& d1.mask) = .entry s1)
    (h11 : d1.ixAt (probeNext d1.mask (sizeT hv &&& d1.mask) (sizeT hv)).1 = .empty)
    (hj1 : d1.entries.findIdx? (·.stamp == s1) = some j1) (he1 : d1.entries[j1]? = some e1)
    (hu1 : ¬(d1.unicode = true ∧ isExactStr k = true)) (hk1 : e1.key ≠ k) (hh1 : e1.hash = hv)
    (hc2 : cmpEq om ctx e1.key k rt1 = .ok c2 rt2) (hd2 : rt2.heap[b]? = some (anyDictObj fr d1)) :
    anyDictLookup om ctx (.ref b) fr k hv rt = if c2 then .ok (some e1.value) rt2 else .ok none rt2 := by
  have F := findRestart (anyReader (.ref b) fr) (keyEq om ctx k) k (f := dictRestartFuel - 2) (anyReader_ref hd)
    h0 hj he (notShortcut_of k hu hk) hh (by rw [keyEq_cmp om ctx k hk]; exact hc1) (anyReader_ref hd1) hgone
    h10 h11 hj1 he1 (notShortcut_of k hu1 hk1) hh1 (by rw [keyEq_cmp om ctx k hk1]; exact hc2) (anyReader_ref hd2)
  rw [← restartFuel_eq] at F
  cases c2
  · simp only [Bool.false_eq_true, ↓reduceIte] at F ⊢
    simpa using lookup_of_find om ctx b fr k F hd2
  · simp only [↓reduceIte] at F ⊢
    simpa [he1] using lookup_of_find om ctx b fr k F hd2

/-- `findHolds` through `anyDictLookup`: the value of the entry the re-check found, read from the dict
as the comparison left it. -/
theorem lookupHolds {hv : Int} {rt rt1 : Rt} {d d1 : DictObj} {s j j' : Nat} {e : DictEntry}
    (hd : rt.heap[b]? = some (anyDictObj fr d))
    (h0 : d.ixAt (sizeT hv &&& d.mask) = .entry s)
    (hj : d.entries.findIdx? (·.stamp == s) = some j) (he : d.entries[j]? = some e)
    (hu : ¬(d.unicode = true ∧ isExactStr k = true)) (hk : e.key ≠ k) (hh : e.hash = hv)
    (hc1 : cmpEq om ctx e.key k rt = .ok true rt1) (hd1 : rt1.heap[b]? = some (anyDictObj fr d1))
    (hholds : dictRecheck rt1 d d.keys e d1 = .holds j') :
    anyDictLookup om ctx (.ref b) fr k hv rt = .ok (d1.entries[j']?.map (·.value)) rt1 := by
  have F := findHolds (anyReader (.ref b) fr) (keyEq om ctx k) k (f := dictRestartFuel - 1) (anyReader_ref hd)
    h0 hj he (notShortcut_of k hu hk) hh (by rw [keyEq_cmp om ctx k hk]; exact hc1) (anyReader_ref hd1) hholds
  rw [show dictRestartFuel - 1 + 1 = dictRestartFuel from rfl] at F
  simpa using lookup_of_find om ctx b fr k F hd1

end AnyLookup

/-- `KeyError(key)`, as `_PyErr_SetKeyError` raises it. -/
abbrev keyErr (k : Val) : RM Val := do raiseVal (← newExc (.cls "KeyError") [k])

/-- `_PyDict_Subscript` (`Objects/dictobject.c:3785-3794`) with `_PyDict_SubscriptKnownHash`
(`:3755-3783`) on an exact dict (`fr = false`) or frozendict (`fr = true`) at `a`, for every object
model and key, with the lookup steps (`DictLookupSteps`) it runs: `hash(key)` first (it may run code:
the dict is read again afterwards); an exact `TypeError` from it becomes
`TypeError("cannot use '<qualname>' as a dict key (<str(e)>)")`, with `frozendict key` for a
frozendict, and any other exception is re-raised. Then `_Py_dict_lookup` in the table as `hash()`
left it (`anyDictLookup`, the walk of `DictLookupSteps`): a value found is the result, its error is
the result, and nothing found raises `KeyError(key)` with the key as the only argument (an exact dict
or frozendict has no `__missing__` lookup). Consequences of the walk, each for every object model:
* hash 224 over an 8-slot general table whose slot 0 holds `e` (another key) and slot 1 is empty
  (`{x: v}` with `hash(x) == 224`): `stored == key` is asked, and when it answers false (leaving the
  table as it was) it is asked again of the same stored key, whose answer decides; so `__eq__` runs
  twice for a miss, and a stateful `__eq__` answering false then true gives `e`'s value;
* hash -2 over an 8-slot general table whose slot 6 holds `e` and slot 7 is empty (`{x: v}` with
  `hash(x) == -2`, which is also `hash(-1)`): thirteen comparisons that answer false, each from the
  state the last left, before `KeyError(key)`;
* a comparison after which `compare_generic`'s re-check fails (`dictRecheck ... = .changed`, for
  every allocator choice: by `DictRecheckRules`, a resize, which allocates the new table while the
  old is live, a `dict.clear()` leaving `Py_EMPTY_KEYS`, a new table the allocator put elsewhere, or
  the entry it compared removed, deleted or deleted and inserted again) restarts the lookup on the
  table as it now is, whatever it answered: when that table's first probe slot holds `e1` and the
  next is empty, the second comparison alone decides between `e1`'s value and `KeyError(key)`;
* a comparison answering true after which the re-check holds at `j'` gives the value of entry `j'`
  of the dict as it now is: the entry compared when the table is the same, and, when the allocator
  put a new table of the same size and kind at the freed table's address and its slot with the same
  C index holds the key object compared (`DictRecheckRules`), that entry of the new table (an
  `__eq__` that clears the dict and inserts its key again with a new value can make `d[k]` return
  the new value).
`NotShortcut`-style hypotheses (`¬(unicode table ∧ exact str key)`, the stored key not the key
itself) say a comparison is made at all; the table shapes are the ones the named dicts have. -/
def DictSubscriptBody : Prop := DictLookupSteps ∧ ∀ (om : ObjModel) (ctx : Ctx) (a : Addr) (k : Val) (fr : Bool)
    (d : DictObj) (rt : Rt), rt.heap[a]? = some (anyDictObj fr d) →
  (∀ ev rt' m q rt'', om.hash ctx k rt = .error (.exc ev) rt' → typeOf ev rt' = .ok (.cls "TypeError") rt' →
    om.str ctx ev rt' = .ok (.str m) rt'' → typeQualName k rt'' = .ok q rt'' →
    dictSubscript om ctx (.ref a) k rt = (typeError s!"cannot use '{q}' as a {keyWord fr} ({m})" : RM Val) rt'') ∧
  (∀ ev rt' t, om.hash ctx k rt = .error (.exc ev) rt' → typeOf ev rt' = .ok t rt' → t ≠ .cls "TypeError" →
    dictSubscript om ctx (.ref a) k rt = .error (.exc ev) rt') ∧
  (∀ hv rt' d', om.hash ctx k rt = .ok hv rt' → rt'.heap[a]? = some (anyDictObj fr d') →
    (∀ v rt'', anyDictLookup om ctx (.ref a) fr k hv rt' = .ok (some v) rt'' →
      dictSubscript om ctx (.ref a) k rt = .ok v rt'') ∧
    (∀ rt'' d'', anyDictLookup om ctx (.ref a) fr k hv rt' = .ok none rt'' →
      rt''.heap[a]? = some (anyDictObj fr d'') → dictSubscript om ctx (.ref a) k rt = keyErr k rt'') ∧
    (∀ err rt'', anyDictLookup om ctx (.ref a) fr k hv rt' = .error err rt'' →
      dictSubscript om ctx (.ref a) k rt = .error err rt'')) ∧
  (∀ rt' d' s j e c1 rt1 c2 rt2, om.hash ctx k rt = .ok 224 rt' → rt'.heap[a]? = some (anyDictObj fr d') →
    d'.log2Size = 3 → d'.unicode = false → d'.ixAt 0 = .entry s → d'.ixAt 1 = .empty →
    d'.entries.findIdx? (·.stamp == s) = some j → d'.entries[j]? = some e → e.hash = 224 → e.key ≠ k →
    cmpEq om ctx e.key k rt' = .ok c1 rt1 → rt1.heap[a]? = some (anyDictObj fr d') →
    cmpEq om ctx e.key k rt1 = .ok c2 rt2 → rt2.heap[a]? = some (anyDictObj fr d') →
    dictSubscript om ctx (.ref a) k rt =
      if c1 then .ok e.value rt1 else if c2 then .ok e.value rt2 else keyErr k rt2) ∧
  (∀ d' s j e (rts : Nat → Rt), om.hash ctx k rt = .ok (-2) (rts 0) →
    (∀ m, m ≤ 13 → (rts m).heap[a]? = some (anyDictObj fr d')) →
    d'.log2Size = 3 → d'.unicode = false → d'.ixAt 6 = .entry s → d'.ixAt 7 = .empty →
    d'.entries.findIdx? (·.stamp == s) = some j → d'.entries[j]? = some e → e.hash = -2 → e.key ≠ k →
    (∀ m, m < 13 → cmpEq om ctx e.key k (rts m) = .ok false (rts (m + 1))) →
    dictSubscript om ctx (.ref a) k rt = keyErr k (rts 13)) ∧
  (∀ hv rt' d' s j e c1 rt1 d1 s1 j1 e1 c2 rt2, om.hash ctx k rt = .ok hv rt' →
    rt'.heap[a]? = some (anyDictObj fr d') →
    d'.ixAt (sizeT hv &&& d'.mask) = .entry s → d'.entries.findIdx? (·.stamp == s) = some j →
    d'.entries[j]? = some e → ¬(d'.unicode = true ∧ isExactStr k = true) → e.key ≠ k → e.hash = hv →
    cmpEq om ctx e.key k rt' = .ok c1 rt1 → rt1.heap[a]? = some (anyDictObj fr d1) →
    dictRecheck rt1 d' d'.keys e d1 = .changed →
    d1.ixAt (sizeT hv &&& d1.mask) = .entry s1 →
    d1.ixAt (probeNext d1.mask (sizeT hv &&& d1.mask) (sizeT hv)).1 = .empty →
    d1.entries.findIdx? (·.stamp == s1) = some j1 → d1.entries[j1]? = some e1 →
    ¬(d1.unicode = true ∧ isExactStr k = true) → e1.key ≠ k → e1.hash = hv →
    cmpEq om ctx e1.key k rt1 = .ok c2 rt2 → rt2.heap[a]? = some (anyDictObj fr d1) →
    dictSubscript om ctx (.ref a) k rt = if c2 then .ok e1.value rt2 else keyErr k rt2) ∧
  (∀ hv rt' d' s j e rt1 d1 j' e', om.hash ctx k rt = .ok hv rt' → rt'.heap[a]? = some (anyDictObj fr d') →
    d'.ixAt (sizeT hv &&& d'.mask) = .entry s → d'.entries.findIdx? (·.stamp == s) = some j →
    d'.entries[j]? = some e → ¬(d'.unicode = true ∧ isExactStr k = true) → e.key ≠ k → e.hash = hv →
    cmpEq om ctx e.key k rt' = .ok true rt1 → rt1.heap[a]? = some (anyDictObj fr d1) →
    dictRecheck rt1 d' d'.keys e d1 = .holds j' → d1.entries[j']? = some e' →
    dictSubscript om ctx (.ref a) k rt = .ok e'.value rt1)

theorem subscript_known (om : ObjModel) (ctx : Ctx) (a : Addr) (k : Val) (fr : Bool) (d : DictObj) (rt : Rt)
    (hv : Int) (rt' : Rt) (d' : DictObj) (ha : rt.heap[a]? = some (anyDictObj fr d))
    (hh : om.hash ctx k rt = .ok hv rt') (ha' : rt'.heap[a]? = some (anyDictObj fr d')) :
    dictSubscript om ctx (.ref a) k rt = dictSubscriptKnownHash om ctx (.ref a) k hv rt' := by
  unfold dictSubscript; rw [bind_ok' (storage_any fr d a rt ha)]; simp only []
  rw [hashFor_ok om ctx _ k _ rt rt' hv hh]

theorem known_some (om : ObjModel) (ctx : Ctx) (a : Addr) (k : Val) (fr : Bool) (hv : Int) (rt' rt'' : Rt)
    (d' : DictObj) (v : Val) (ha' : rt'.heap[a]? = some (anyDictObj fr d'))
    (hl : anyDictLookup om ctx (.ref a) fr k hv rt' = .ok (some v) rt'') :
    dictSubscriptKnownHash om ctx (.ref a) k hv rt' = .ok v rt'' := by
  unfold dictSubscriptKnownHash; rw [bind_ok' (storage_any fr d' a rt' ha')]; simp only []
  rw [bind_ok' hl]; simp [pure, EStateM.pure]

theorem known_none (om : ObjModel) (ctx : Ctx) (a : Addr) (k : Val) (fr : Bool) (hv : Int) (rt' rt'' : Rt)
    (d' d'' : DictObj) (ha' : rt'.heap[a]? = some (anyDictObj fr d'))
    (hl : anyDictLookup om ctx (.ref a) fr k hv rt' = .ok none rt'') (ha'' : rt''.heap[a]? = some (anyDictObj fr d'')) :
    dictSubscriptKnownHash om ctx (.ref a) k hv rt' = keyErr k rt'' := by
  unfold dictSubscriptKnownHash; rw [bind_ok' (storage_any fr d' a rt' ha')]; simp only []
  rw [bind_ok' hl]; dsimp only
  rw [bind_ok' (exact_any fr d'' a rt'' ha'')]
  simp

theorem known_err (om : ObjModel) (ctx : Ctx) (a : Addr) (k : Val) (fr : Bool) (hv : Int) (rt' rt'' : Rt)
    (d' : DictObj) (err : Err) (ha' : rt'.heap[a]? = some (anyDictObj fr d'))
    (hl : anyDictLookup om ctx (.ref a) fr k hv rt' = .error err rt'') :
    dictSubscriptKnownHash om ctx (.ref a) k hv rt' = .error err rt'' := by
  unfold dictSubscriptKnownHash; rw [bind_ok' (storage_any fr d' a rt' ha')]; simp only []
  rw [bind_err' hl]

theorem dictSubscriptBody_proven : DictSubscriptBody := by
  refine ⟨dictLookupSteps_proven, ?_⟩
  intro om ctx a k fr d rt ha
  have hs := storage_any fr d a rt ha
  refine ⟨fun ev rt' m q rt'' hh ht hstr hq => ?_, fun ev rt' t hh ht hne => ?_,
    fun hv rt' d' hh ha' => ⟨fun v rt'' hl => ?_, fun rt'' d'' hl ha'' => ?_, fun err rt'' hl => ?_⟩,
    fun rt' d' s j e c1 rt1 c2 rt2 hh ha' hl hu h0 h1 hj he hhe hk hc1 ha1 hc2 ha2 => ?_,
    fun d' s j e rts hh hrts hl hu h6 h7 hj he hhe hk hc => ?_,
    fun hv rt' d' s j e c1 rt1 d1 s1 j1 e1 c2 rt2 hh ha' h0 hj he hu hk hhe hc1 ha1 hgone h10 h11 hj1 he1 hu1
      hk1 hhe1 hc2 ha2 => ?_,
    fun hv rt' d' s j e rt1 d1 j' e' hh ha' h0 hj he hu hk hhe hc1 ha1 hholds he' => ?_⟩
  · unfold dictSubscript; rw [bind_ok' hs]
    exact hashFor_typeError om ctx _ k _ rt rt' rt'' ev m q hh ht hstr hq
  · unfold dictSubscript; rw [bind_ok' hs]
    exact hashFor_other om ctx _ k _ rt rt' ev t hh ht hne
  · rw [subscript_known om ctx a k fr d rt hv rt' d' ha hh ha']
    exact known_some om ctx a k fr hv rt' rt'' d' v ha' hl
  · rw [subscript_known om ctx a k fr d rt hv rt' d' ha hh ha']
    exact known_none om ctx a k fr hv rt' rt'' d' d'' ha' hl ha''
  · rw [subscript_known om ctx a k fr d rt hv rt' d' ha hh ha']
    exact known_err om ctx a k fr hv rt' rt'' d' err ha' hl
  · rw [subscript_known om ctx a k fr d rt 224 rt' d' ha hh ha']
    have L := lookup224 om ctx a fr k ha' hl hu h0 h1 hj he hhe hk hc1 ha1 hc2 ha2
    cases c1
    · cases c2
      · simp only [Bool.false_eq_true, ↓reduceIte] at L ⊢
        exact known_none om ctx a k fr 224 rt' rt2 d' d' ha' L ha2
      · simp only [Bool.false_eq_true, ↓reduceIte] at L ⊢
        exact known_some om ctx a k fr 224 rt' rt2 d' e.value ha' L
    · simp only [↓reduceIte] at L ⊢
      exact known_some om ctx a k fr 224 rt' rt1 d' e.value ha' L
  · rw [subscript_known om ctx a k fr d rt (-2) (rts 0) d' ha hh (hrts 0 (by omega))]
    have L := lookupNeg2 om ctx a fr k rts hrts hl hu h6 h7 hj he hhe hk hc
    exact known_none om ctx a k fr (-2) (rts 0) (rts 13) d' d' (hrts 0 (by omega)) L (hrts 13 (Nat.le_refl _))
  · rw [subscript_known om ctx a k fr d rt hv rt' d' ha hh ha']
    have L := lookupRestart om ctx a fr k ha' h0 hj he hu hk hhe hc1 ha1 hgone h10 h11 hj1 he1 hu1 hk1 hhe1 hc2 ha2
    cases c2
    · simp only [Bool.false_eq_true, ↓reduceIte] at L ⊢
      exact known_none om ctx a k fr hv rt' rt2 d' d1 ha' L ha2
    · simp only [↓reduceIte] at L ⊢
      exact known_some om ctx a k fr hv rt' rt2 d' e1.value ha' L
  · rw [subscript_known om ctx a k fr d rt hv rt' d' ha hh ha']
    have L := lookupHolds om ctx a fr k ha' h0 hj he hu hk hhe hc1 ha1 hholds
    rw [he'] at L
    exact known_some om ctx a k fr hv rt' rt1 d' e'.value ha' L

/-- `_PyDict_SubscriptKnownHash` on an instance of a subclass of dict (`fr = false`) or frozendict
(`fr = true`) whose storage is at `b`: the message of a failed `hash()` names a frozendict for a
frozendict subclass (`PyFrozenDict_Check`); a value the lookup of the storage finds (the walk of
`DictSubscriptBody`) is the result; a missing key looks up `__missing__` on the type
(`_PyObject_LookupSpecial`, `:3769-3770`) and returns its call with the key (a method found unbound
gets `self` first), propagates the lookup's error, and without one raises `KeyError(key)`; an error
of the storage lookup is the result. -/
def DictSubscriptSubclass : Prop := ∀ (om : ObjModel) (ctx : Ctx) (a b : Addr) (k : Val) (i : InstObj)
    (fr : Bool) (d : DictObj) (rt : Rt),
  rt.heap[a]? = some (.inst i) → i.base = .ref b → rt.heap[b]? = some (anyDictObj fr d) →
  (∀ ev rt' m q rt'', om.hash ctx k rt = .error (.exc ev) rt' → typeOf ev rt' = .ok (.cls "TypeError") rt' →
    om.str ctx ev rt' = .ok (.str m) rt'' → typeQualName k rt'' = .ok q rt'' →
    dictSubscript om ctx (.ref a) k rt = (typeError s!"cannot use '{q}' as a {keyWord fr} ({m})" : RM Val) rt'') ∧
  (∀ hv rt' d', om.hash ctx k rt = .ok hv rt' → rt'.heap[a]? = some (.inst i) →
    rt'.heap[b]? = some (anyDictObj fr d') →
    (∀ v rt'', anyDictLookup om ctx (.ref b) fr k hv rt' = .ok (some v) rt'' →
      dictSubscript om ctx (.ref a) k rt = .ok v rt'') ∧
    (∀ err rt'', anyDictLookup om ctx (.ref b) fr k hv rt' = .error err rt'' →
      dictSubscript om ctx (.ref a) k rt = .error err rt'') ∧
    (∀ rt1, anyDictLookup om ctx (.ref b) fr k hv rt' = .ok none rt1 → rt1.heap[a]? = some (.inst i) →
      (∀ m s rt'', om.lookupSpecial ctx (.ref a) "__missing__" rt1 = .ok (some (m, s)) rt'' →
        dictSubscript om ctx (.ref a) k rt = om.call ctx m (if s == .null then [k] else [s, k]) [] rt'') ∧
      (∀ rt'', om.lookupSpecial ctx (.ref a) "__missing__" rt1 = .ok none rt'' →
        dictSubscript om ctx (.ref a) k rt = keyErr k rt'') ∧
      (∀ err rt'', om.lookupSpecial ctx (.ref a) "__missing__" rt1 = .error err rt'' →
        dictSubscript om ctx (.ref a) k rt = .error err rt'')))

theorem dictSubscriptSubclass_proven : DictSubscriptSubclass := by
  intro om ctx a b k i fr d rt ha hb hd
  have hs := storage_inst fr d a b i rt ha hb hd
  refine ⟨fun ev rt' m q rt'' hh ht hstr hq => ?_, fun hv rt' d' hh ha' hd' => ?_⟩
  · unfold dictSubscript; rw [bind_ok' hs]
    exact hashFor_typeError om ctx _ k _ rt rt' rt'' ev m q hh ht hstr hq
  have hs' := storage_inst fr d' a b i rt' ha' hb hd'
  have pre : dictSubscript om ctx (.ref a) k rt = dictSubscriptKnownHash om ctx (.ref a) k hv rt' := by
    unfold dictSubscript; rw [bind_ok' hs]; simp only []
    rw [hashFor_ok om ctx _ k _ rt rt' hv hh]
  rw [pre]
  refine ⟨fun v rt'' hl => ?_, fun err rt'' hl => ?_, fun rt1 hl ha1 => ⟨fun m s rt'' hm => ?_, fun rt'' hm => ?_,
    fun err rt'' hm => ?_⟩⟩
  · unfold dictSubscriptKnownHash; rw [bind_ok' hs']; simp only []
    rw [bind_ok' hl]; simp [pure, EStateM.pure]
  · unfold dictSubscriptKnownHash; rw [bind_ok' hs']; simp only []
    rw [bind_err' hl]
  all_goals
    unfold dictSubscriptKnownHash; rw [bind_ok' hs']; simp only []
    rw [bind_ok' hl]; dsimp only
    rw [bind_ok' (exact_inst a i rt1 ha1)]
    simp [bind, EStateM.bind, hm, pure, EStateM.pure]
    try rfl

/-- The generic slots of the builtin object model (`PyObject_GetItem`, `PyObject_SetItem`,
`PySequence_Contains`) call the bodies the fast paths call, for every inner object model: an exact
dict or frozendict's `mp_subscript` is `_PyDict_Subscript` and its `sq_contains` `dict_contains`; an
exact dict's `mp_ass_subscript` is `dict_ass_sub`, i.e. `_PyDict_SetItem_Take2` for a value; a set's
or frozenset's `sq_contains` is `set_contains` (`_PySet_Contains`); an exact list's `mp_subscript` at
a slice is `_PyList_SliceSubscript`. So each fast path computes what the generic instruction does. -/
def GenericSlotsShareBodies : Prop := ∀ (om : ObjModel) (ctx : Ctx) (a : Addr) (k v : Val) (rt : Rt),
  (∀ fr d, rt.heap[a]? = some (anyDictObj fr d) →
    getItemImpl om ctx (.ref a) k rt = dictSubscript om ctx (.ref a) k rt ∧
    containsImpl om ctx (.ref a) k rt = anyDictContains om ctx (.ref a) k rt) ∧
  (∀ d, rt.heap[a]? = some (.dict d) → setItemImpl om ctx (.ref a) k v rt = dictSetItemTake2 om ctx (.ref a) k v rt) ∧
  (∀ f items, rt.heap[a]? = some (.set f items) → containsImpl om ctx (.ref a) k rt = setContains om ctx (.ref a) k rt) ∧
  (∀ items b x y z, rt.heap[a]? = some (.list items) → rt.heap[b]? = some (.slice x y z) →
    getItemImpl om ctx (.ref a) (.ref b) rt = listSliceSubscript (sliceEnv om ctx) (.ref a) (.ref b) rt)

theorem genericSlotsShareBodies_proven : GenericSlotsShareBodies := by
  intro om ctx a k v rt
  refine ⟨fun fr d h => ?_, fun d h => ?_, fun f items h => ?_, fun items b x y z h hb => ?_⟩
  · cases fr <;> simp only [anyDictObj, Bool.false_eq_true, ite_true, ite_false] at h <;>
    constructor <;>
    simp [getItemImpl, containsImpl, typeOf, getObj, h, userLookup_cls, payload, bind, EStateM.bind,
      pure, EStateM.pure]
  · have hs := storage_any false d a rt (by simpa [anyDictObj] using h)
    have e1 : setItemImpl om ctx (.ref a) k v rt = dictSet om ctx (.ref a) k v rt := by
      simp [setItemImpl, getObj, h, bind, EStateM.bind]
    rw [e1]
    unfold dictSetItemTake2; rw [bind_ok' hs]
    simp only [dictSet, dictInsertKnown]
  · simp [containsImpl, getObj, h, bind, EStateM.bind]
  · simp [getItemImpl, typeOf, getObj, h, hb, userLookup_cls, payload, bind, EStateM.bind, pure, EStateM.pure]

/-! ## The uops and macros on the stack -/

/-- `_BINARY_OP_SUBSCR_DICT` (`:1326-1339`) leaves `_PyDict_Subscript(dict, sub)` below both operands,
and on failure (`ERROR_NO_POP`) both operands where they were; `_BINARY_OP_SUBSCR_DICT_KNOWN_HASH`
(`:1311-1324`) the same with `_PyDict_SubscriptKnownHash` and no call of `hash()`; the macro
`BINARY_OP_SUBSCR_DICT` (`:1307-1309`) runs the uop after `_GUARD_NOS_DICT_SUBSCRIPT` admits the
container and pops both operands on success, and when the guard refuses it is `BINARY_OP`. When the
object model's `[]` on the container is `_PyDict_Subscript` (as `GenericSlotsShareBodies` shows of the
builtin model's slot), the macro is `BINARY_OP`, success and failure alike. Given the key's hash, the
two uops agree. -/
def SubscrDictOps : Prop := ∀ (e : Env) (regs : Regs) (rest : List Val) (l r : Val),
  (∀ v rt', dictSubscript e.om e.ctx l r regs.rt = .ok v rt' →
    _BINARY_OP_SUBSCR_DICT e ⟨regs, r :: l :: rest⟩ = .ok () ⟨{ regs with rt := rt' }, r :: l :: v :: rest⟩ ∧
    (mpSubscriptIsDict l regs.rt = .ok true regs.rt →
      BINARY_OP_SUBSCR_DICT e ⟨regs, r :: l :: rest⟩ = .ok () ⟨{ regs with rt := rt' }, v :: rest⟩)) ∧
  (∀ err rt', dictSubscript e.om e.ctx l r regs.rt = .error err rt' →
    _BINARY_OP_SUBSCR_DICT e ⟨regs, r :: l :: rest⟩ = .error err ⟨{ regs with rt := rt' }, r :: l :: rest⟩ ∧
    (mpSubscriptIsDict l regs.rt = .ok true regs.rt →
      BINARY_OP_SUBSCR_DICT e ⟨regs, r :: l :: rest⟩ = .error err ⟨{ regs with rt := rt' }, r :: l :: rest⟩)) ∧
  (∀ hv v rt', dictSubscriptKnownHash e.om e.ctx l r hv regs.rt = .ok v rt' →
    _BINARY_OP_SUBSCR_DICT_KNOWN_HASH e hv ⟨regs, r :: l :: rest⟩ =
      .ok () ⟨{ regs with rt := rt' }, r :: l :: v :: rest⟩) ∧
  (∀ hv err rt', dictSubscriptKnownHash e.om e.ctx l r hv regs.rt = .error err rt' →
    _BINARY_OP_SUBSCR_DICT_KNOWN_HASH e hv ⟨regs, r :: l :: rest⟩ =
      .error err ⟨{ regs with rt := rt' }, r :: l :: rest⟩) ∧
  (mpSubscriptIsDict l regs.rt = .ok false regs.rt →
    execOp e .BINARY_OP_SUBSCR_DICT ⟨regs, r :: l :: rest⟩ = execOp e .BINARY_OP ⟨regs, r :: l :: rest⟩) ∧
  (mpSubscriptIsDict l regs.rt = .ok true regs.rt →
    e.om.binaryOp e.ctx e.oparg l r regs.rt = dictSubscript e.om e.ctx l r regs.rt →
    execOp e .BINARY_OP_SUBSCR_DICT ⟨regs, r :: l :: rest⟩ = execOp e .BINARY_OP ⟨regs, r :: l :: rest⟩) ∧
  (∀ p hv, anyDictStorage l regs.rt = .ok p regs.rt → e.om.hash e.ctx r regs.rt = .ok hv regs.rt →
    _BINARY_OP_SUBSCR_DICT e ⟨regs, r :: l :: rest⟩ = _BINARY_OP_SUBSCR_DICT_KNOWN_HASH e hv ⟨regs, r :: l :: rest⟩)

theorem subscrDictOps_proven : SubscrDictOps := by
  intro e regs rest l r
  refine ⟨fun v rt' h => ⟨?_, fun hg => ?_⟩, fun err rt' h => ⟨?_, fun hg => ?_⟩, fun hv v rt' h => ?_,
    fun hv err rt' h => ?_, fun hg => ?_, fun hg hslot => ?_, fun p hv hp hh => ?_⟩
  · bc_simp [_BINARY_OP_SUBSCR_DICT, h]
  · bc_simp [BINARY_OP_SUBSCR_DICT, _GUARD_NOS_DICT_SUBSCRIPT, _BINARY_OP_SUBSCR_DICT, POP_TOP, hg, h]
  · bc_simp [_BINARY_OP_SUBSCR_DICT, h]
  · bc_simp [BINARY_OP_SUBSCR_DICT, _GUARD_NOS_DICT_SUBSCRIPT, _BINARY_OP_SUBSCR_DICT, hg, h]
  · bc_simp [_BINARY_OP_SUBSCR_DICT_KNOWN_HASH, h]
  · bc_simp [_BINARY_OP_SUBSCR_DICT_KNOWN_HASH, h]
  · apply withDeopt_of_deopt (s' := ⟨regs, r :: l :: rest⟩)
    bc_simp [BINARY_OP_SUBSCR_DICT, _GUARD_NOS_DICT_SUBSCRIPT, hg]
  · apply withDeopt_eq; right
    cases h : dictSubscript e.om e.ctx l r regs.rt with
    | ok v rt' =>
      bc_simp [BINARY_OP_SUBSCR_DICT, _GUARD_NOS_DICT_SUBSCRIPT, _BINARY_OP_SUBSCR_DICT, POP_TOP, hg, h,
        BINARY_OP, _SPECIALIZE_BINARY_OP, _BINARY_OP, hslot]
    | error err rt' =>
      bc_simp [BINARY_OP_SUBSCR_DICT, _GUARD_NOS_DICT_SUBSCRIPT, _BINARY_OP_SUBSCR_DICT, hg, h,
        BINARY_OP, _SPECIALIZE_BINARY_OP, _BINARY_OP, hslot]
  · obtain ⟨st, fr⟩ := p
    have : dictSubscript e.om e.ctx l r regs.rt = dictSubscriptKnownHash e.om e.ctx l r hv regs.rt := by
      unfold dictSubscript; rw [bind_ok' hp]; simp only []
      rw [hashFor_ok e.om e.ctx _ r _ regs.rt regs.rt hv hh]
    bc_simp [_BINARY_OP_SUBSCR_DICT, _BINARY_OP_SUBSCR_DICT_KNOWN_HASH, this]

/-- `_STORE_SUBSCR_DICT` (`:1458-1471`) pushes the dict back after `_PyDict_SetItem_Take2(dict, sub,
value)` and pops all three inputs when it fails (`ERROR_IF`); `_STORE_SUBSCR_DICT_KNOWN_HASH`
(`:1473-1488`) the same with the known-hash insertion; the macro `STORE_SUBSCR_DICT` (`:1454-1456`)
runs it after `_GUARD_NOS_DICT_STORE_SUBSCRIPT` admits the container and pops the dict, and is
`STORE_SUBSCR` when the guard refuses, or when the object model's `container[sub] = value` is
`_PyDict_SetItem_Take2`. Given the key's hash, the two uops agree. -/
def StoreDictOps : Prop := ∀ (e : Env) (regs : Regs) (rest : List Val) (v c k : Val),
  (∀ rt', dictSetItemTake2 e.om e.ctx c k v regs.rt = .ok () rt' →
    _STORE_SUBSCR_DICT e ⟨regs, k :: c :: v :: rest⟩ = .ok () ⟨{ regs with rt := rt' }, c :: rest⟩ ∧
    (mpAssSubscriptIsDict c regs.rt = .ok true regs.rt →
      STORE_SUBSCR_DICT e ⟨regs, k :: c :: v :: rest⟩ = .ok () ⟨{ regs with rt := rt' }, rest⟩)) ∧
  (∀ err rt', dictSetItemTake2 e.om e.ctx c k v regs.rt = .error err rt' →
    _STORE_SUBSCR_DICT e ⟨regs, k :: c :: v :: rest⟩ = .error err ⟨{ regs with rt := rt' }, rest⟩ ∧
    (mpAssSubscriptIsDict c regs.rt = .ok true regs.rt →
      STORE_SUBSCR_DICT e ⟨regs, k :: c :: v :: rest⟩ = .error err ⟨{ regs with rt := rt' }, rest⟩)) ∧
  (∀ hv rt', dictSetItemKnownHash e.om e.ctx c k v hv regs.rt = .ok () rt' →
    _STORE_SUBSCR_DICT_KNOWN_HASH e hv ⟨regs, k :: c :: v :: rest⟩ = .ok () ⟨{ regs with rt := rt' }, c :: rest⟩) ∧
  (∀ hv err rt', dictSetItemKnownHash e.om e.ctx c k v hv regs.rt = .error err rt' →
    _STORE_SUBSCR_DICT_KNOWN_HASH e hv ⟨regs, k :: c :: v :: rest⟩ = .error err ⟨{ regs with rt := rt' }, rest⟩) ∧
  (mpAssSubscriptIsDict c regs.rt = .ok false regs.rt →
    execOp e .STORE_SUBSCR_DICT ⟨regs, k :: c :: v :: rest⟩ = execOp e .STORE_SUBSCR ⟨regs, k :: c :: v :: rest⟩) ∧
  (mpAssSubscriptIsDict c regs.rt = .ok true regs.rt →
    e.om.setItem e.ctx c k v regs.rt = dictSetItemTake2 e.om e.ctx c k v regs.rt →
    execOp e .STORE_SUBSCR_DICT ⟨regs, k :: c :: v :: rest⟩ = execOp e .STORE_SUBSCR ⟨regs, k :: c :: v :: rest⟩) ∧
  (∀ p hv, anyDictStorage c regs.rt = .ok p regs.rt → e.om.hash e.ctx k regs.rt = .ok hv regs.rt →
    _STORE_SUBSCR_DICT e ⟨regs, k :: c :: v :: rest⟩ = _STORE_SUBSCR_DICT_KNOWN_HASH e hv ⟨regs, k :: c :: v :: rest⟩)

theorem storeDictOps_proven : StoreDictOps := by
  intro e regs rest v c k
  refine ⟨fun rt' h => ⟨?_, fun hg => ?_⟩, fun err rt' h => ⟨?_, fun hg => ?_⟩, fun hv rt' h => ?_,
    fun hv err rt' h => ?_, fun hg => ?_, fun hg hslot => ?_, fun p hv hp hh => ?_⟩
  · bc_simp [_STORE_SUBSCR_DICT, h]
  · bc_simp [STORE_SUBSCR_DICT, _GUARD_NOS_DICT_STORE_SUBSCRIPT, _STORE_SUBSCR_DICT, POP_TOP, hg, h]
  · bc_simp [_STORE_SUBSCR_DICT, h]
  · bc_simp [STORE_SUBSCR_DICT, _GUARD_NOS_DICT_STORE_SUBSCRIPT, _STORE_SUBSCR_DICT, hg, h]
  · bc_simp [_STORE_SUBSCR_DICT_KNOWN_HASH, h]
  · bc_simp [_STORE_SUBSCR_DICT_KNOWN_HASH, h]
  · apply withDeopt_of_deopt (s' := ⟨regs, k :: c :: v :: rest⟩)
    bc_simp [STORE_SUBSCR_DICT, _GUARD_NOS_DICT_STORE_SUBSCRIPT, hg]
  · apply withDeopt_eq; right
    cases h : dictSetItemTake2 e.om e.ctx c k v regs.rt with
    | ok u rt' =>
      bc_simp [STORE_SUBSCR_DICT, _GUARD_NOS_DICT_STORE_SUBSCRIPT, _STORE_SUBSCR_DICT, POP_TOP, hg, h,
        STORE_SUBSCR, _SPECIALIZE_STORE_SUBSCR, _STORE_SUBSCR, hslot]
    | error err rt' =>
      bc_simp [STORE_SUBSCR_DICT, _GUARD_NOS_DICT_STORE_SUBSCRIPT, _STORE_SUBSCR_DICT, hg, h,
        STORE_SUBSCR, _SPECIALIZE_STORE_SUBSCR, _STORE_SUBSCR, hslot]
  · obtain ⟨st, fr⟩ := p
    have : dictSetItemTake2 e.om e.ctx c k v regs.rt = dictSetItemKnownHash e.om e.ctx c k v hv regs.rt := by
      unfold dictSetItemTake2 dictSetItemKnownHash; rw [bind_ok' hp, bind_ok' hp]; simp only []
      rw [hashFor_ok e.om e.ctx _ k _ regs.rt regs.rt hv hh]
    bc_simp [_STORE_SUBSCR_DICT, _STORE_SUBSCR_DICT_KNOWN_HASH, this]

/-- `_CONTAINS_OP_DICT` (`:3399-3413`) and `_CONTAINS_OP_SET` (`:3380-3395`) leave `b`, true exactly
when `res ^ oparg` is nonzero, below both operands, and both operands where they were on failure
(`ERROR_NO_POP`); the macros (`:3397`, `:3378`) run them after `_GUARD_TOS_ANY_DICT` /
`_GUARD_TOS_ANY_SET` admit the container and pop both operands, and are `CONTAINS_OP` when the guard
refuses, or when the object model's `in` on the container is `dict_contains` / `_PySet_Contains`. -/
def ContainsOps : Prop := ∀ (e : Env) (regs : Regs) (rest : List Val) (l r : Val),
  let bit (b : Bool) : Val := .bool (((if b then 1 else 0) ^^^ e.oparg) != 0)
  let s : St := ⟨regs, r :: l :: rest⟩
  (∀ b rt', anyDictContains e.om e.ctx r l regs.rt = .ok b rt' →
    _CONTAINS_OP_DICT e s = .ok () ⟨{ regs with rt := rt' }, r :: l :: bit b :: rest⟩ ∧
    (isExactAnyDict r regs.rt = .ok true regs.rt →
      CONTAINS_OP_DICT e s = .ok () ⟨{ regs with rt := rt' }, bit b :: rest⟩)) ∧
  (∀ err rt', anyDictContains e.om e.ctx r l regs.rt = .error err rt' →
    _CONTAINS_OP_DICT e s = .error err ⟨{ regs with rt := rt' }, r :: l :: rest⟩ ∧
    (isExactAnyDict r regs.rt = .ok true regs.rt →
      CONTAINS_OP_DICT e s = .error err ⟨{ regs with rt := rt' }, r :: l :: rest⟩)) ∧
  (isExactAnyDict r regs.rt = .ok false regs.rt → execOp e .CONTAINS_OP_DICT s = execOp e .CONTAINS_OP s) ∧
  (isExactAnyDict r regs.rt = .ok true regs.rt →
    e.om.contains e.ctx r l regs.rt = anyDictContains e.om e.ctx r l regs.rt →
    execOp e .CONTAINS_OP_DICT s = execOp e .CONTAINS_OP s) ∧
  (∀ b rt', setContains e.om e.ctx r l regs.rt = .ok b rt' →
    _CONTAINS_OP_SET e s = .ok () ⟨{ regs with rt := rt' }, r :: l :: bit b :: rest⟩ ∧
    (notSetKind none r regs = .ok false regs →
      CONTAINS_OP_SET e s = .ok () ⟨{ regs with rt := rt' }, bit b :: rest⟩)) ∧
  (∀ err rt', setContains e.om e.ctx r l regs.rt = .error err rt' →
    _CONTAINS_OP_SET e s = .error err ⟨{ regs with rt := rt' }, r :: l :: rest⟩ ∧
    (notSetKind none r regs = .ok false regs →
      CONTAINS_OP_SET e s = .error err ⟨{ regs with rt := rt' }, r :: l :: rest⟩)) ∧
  (notSetKind none r regs = .ok true regs → execOp e .CONTAINS_OP_SET s = execOp e .CONTAINS_OP s) ∧
  (notSetKind none r regs = .ok false regs →
    e.om.contains e.ctx r l regs.rt = setContains e.om e.ctx r l regs.rt →
    execOp e .CONTAINS_OP_SET s = execOp e .CONTAINS_OP s)

theorem containsOps_proven : ContainsOps := by
  intro e regs rest l r
  simp only
  refine ⟨fun b rt' h => ⟨?_, fun hg => ?_⟩, fun err rt' h => ⟨?_, fun hg => ?_⟩, fun hg => ?_,
    fun hg hslot => ?_, fun b rt' h => ⟨?_, fun hg => ?_⟩, fun err rt' h => ⟨?_, fun hg => ?_⟩,
    fun hg => ?_, fun hg hslot => ?_⟩
  · bc_simp [_CONTAINS_OP_DICT, h]
  · bc_simp [CONTAINS_OP_DICT, _GUARD_TOS_ANY_DICT, _CONTAINS_OP_DICT, POP_TOP, hg, h]
  · bc_simp [_CONTAINS_OP_DICT, h]
  · bc_simp [CONTAINS_OP_DICT, _GUARD_TOS_ANY_DICT, _CONTAINS_OP_DICT, hg, h]
  · apply withDeopt_of_deopt (s' := ⟨regs, r :: l :: rest⟩)
    bc_simp [CONTAINS_OP_DICT, _GUARD_TOS_ANY_DICT, hg]
  · apply withDeopt_eq; right
    cases h : anyDictContains e.om e.ctx r l regs.rt with
    | ok b rt' =>
      bc_simp [CONTAINS_OP_DICT, _GUARD_TOS_ANY_DICT, _CONTAINS_OP_DICT, POP_TOP, hg, h,
        CONTAINS_OP, _SPECIALIZE_CONTAINS_OP, _CONTAINS_OP, hslot]
    | error err rt' =>
      bc_simp [CONTAINS_OP_DICT, _GUARD_TOS_ANY_DICT, _CONTAINS_OP_DICT, hg, h,
        CONTAINS_OP, _SPECIALIZE_CONTAINS_OP, _CONTAINS_OP, hslot]
  · bc_simp [_CONTAINS_OP_SET, h]
  · bc_simp [CONTAINS_OP_SET, _GUARD_TOS_ANY_SET, _CONTAINS_OP_SET, POP_TOP, hg, h]
  · bc_simp [_CONTAINS_OP_SET, h]
  · bc_simp [CONTAINS_OP_SET, _GUARD_TOS_ANY_SET, _CONTAINS_OP_SET, hg, h]
  · apply withDeopt_of_deopt (s' := ⟨regs, r :: l :: rest⟩)
    bc_simp [CONTAINS_OP_SET, _GUARD_TOS_ANY_SET, hg]
  · apply withDeopt_eq; right
    cases h : setContains e.om e.ctx r l regs.rt with
    | ok b rt' =>
      bc_simp [CONTAINS_OP_SET, _GUARD_TOS_ANY_SET, _CONTAINS_OP_SET, POP_TOP, hg, h,
        CONTAINS_OP, _SPECIALIZE_CONTAINS_OP, _CONTAINS_OP, hslot]
    | error err rt' =>
      bc_simp [CONTAINS_OP_SET, _GUARD_TOS_ANY_SET, _CONTAINS_OP_SET, hg, h,
        CONTAINS_OP, _SPECIALIZE_CONTAINS_OP, _CONTAINS_OP, hslot]

/-! ## `_PyDict_SetItem_Take2` and `PyDict_Contains` -/

/-- `self` at `a` is an exact dict or frozendict (`fr`) stored at `b = a`, or an instance of a
subclass of one whose storage is at `b`. -/
def DictAt (rt : Rt) (a b : Addr) (fr : Bool) (d : DictObj) : Prop :=
  (rt.heap[a]? = some (anyDictObj fr d) ∧ b = a) ∨
  (∃ i, rt.heap[a]? = some (.inst i) ∧ i.base = .ref b ∧ rt.heap[b]? = some (anyDictObj fr d))

theorem storage_at {rt : Rt} {a b : Addr} {fr : Bool} {d : DictObj} (h : DictAt rt a b fr d) :
    anyDictStorage (.ref a) rt = .ok (.ref b, fr) rt := by
  rcases h with ⟨h, hba⟩ | ⟨i, h, hb, hd⟩
  · rw [hba]; exact storage_any fr d a rt h
  · exact storage_inst fr d a b i rt h hb hd

/-- The runtime after `insert_combined_dict` appended `key: value` with hash `hv` to the dict `d` at
`b` (`DictObj.append`, resizing as it must), with a new keys version. -/
def dictAppended (rt : Rt) (b : Addr) (d : DictObj) (hv : Int) (k v : Val) : Rt :=
  { rt with nextVersion := rt.nextVersion + 1, heap := rt.heap.setIfInBounds b (.dict (d.append hv k v rt.nextVersion)) }

/-- The runtime after `insert_to_emptydict` put `key: value` into the `Py_EMPTY_KEYS` dict `d` at `b`. -/
def dictEmptyInserted (rt : Rt) (b : Addr) (d : DictObj) (hv : Int) (k v : Val) : Rt :=
  { rt with nextVersion := rt.nextVersion + 1,
            heap := rt.heap.setIfInBounds b (.dict (d.insertToEmpty hv k v rt.nextVersion)) }

/-- The runtime after `insertdict` replaced the value of entry `i0` of the dict `d` at `b` by `v`. -/
def dictReplaced (rt : Rt) (b : Addr) (d : DictObj) (i0 : Nat) (v : Val) : Rt :=
  { rt with heap := rt.heap.setIfInBounds b (.dict { d with entries := d.entries.modify i0 (fun e => { e with value := v }) }) }

theorem usable_after_resize (n : Nat) : usableFraction (2 ^ calculateLog2Keysize (n * 3)) - n ≠ 0 := by
  unfold usableFraction calculateLog2Keysize
  have h := @Nat.lt_log2_self (max (n * 3) 8 - 1)
  have hm : max (n * 3) 8 ≤ 2 ^ (Nat.log2 (max (n * 3) 8 - 1) + 1) := by omega
  rw [Nat.shiftLeft_eq, Nat.pow_one]
  have h1 : n * 3 ≤ max (n * 3) 8 := Nat.le_max_left _ _
  have h2 : 8 ≤ max (n * 3) 8 := Nat.le_max_right _ _
  omega

/-- `insert_combined_dict` (`Objects/dictobject.c:1868-1909`) as `DictObj.append`, for every table:
the entry goes after the live ones and `dk_version` changes; with no resize due (not a non-str key
into a unicode table, `dk_usable > 0`) the keys object, its size and kind stay, `dk_usable` drops by
one and the entry takes the first `DKIX_EMPTY` or `DKIX_DUMMY` slot of its probe sequence (a deleted
key's slot is reused, `find_empty_slot` with the GIL build's `is_unusable_slot`, `:1833-1859`); a
non-str key into a unicode table rebuilds it as a general table of
`2 ^ calculate_log2_keysize(3 * ma_used)` slots (`:1873-1877`), which leaves room, so no second
resize; a full table (`dk_usable = 0`) is rebuilt at that size, keeping its kind (`:1879-1884`). The
constants: `USABLE_FRACTION(8) = 5`, so the sixth key into a fresh table resizes, to
`2 ^ calculate_log2_keysize(15) = 16` slots, while a table holding one key after deletions shrinks
back to `2 ^ calculate_log2_keysize(3) = 8`. -/
def DictAppendRules : Prop := ∀ (d : DictObj) (h : Int) (k v : Val) (ver : Nat),
  let d' := d.append h k v ver
  let L := calculateLog2Keysize (d.entries.size * 3)
  d'.entries = d.entries.push { hash := h, key := k, value := v, stamp := ver } ∧ d'.version = ver ∧
  (¬(d.unicode = true ∧ isExactStr k = false) → d.usable ≠ 0 →
    d'.keys = d.keys ∧ d'.log2Size = d.log2Size ∧ d'.unicode = d.unicode ∧ d'.usable = d.usable - 1 ∧
    d'.indices = d.indices.setIfInBounds
      (probeFind (fun x => x == .empty || x == .dummy) d.indices d.mask (d.indices.size + 64)
        (sizeT h &&& d.mask) (sizeT h)) (.entry ver)) ∧
  (d.unicode = true → isExactStr k = false →
    d'.keys = ver ∧ d'.log2Size = L ∧ d'.unicode = false ∧
    d'.usable = usableFraction (2 ^ L) - d.entries.size - 1) ∧
  (¬(d.unicode = true ∧ isExactStr k = false) → d.usable = 0 →
    d'.keys = ver ∧ d'.log2Size = L ∧ d'.unicode = d.unicode ∧
    d'.usable = usableFraction (2 ^ L) - d.entries.size - 1) ∧
  usableFraction 8 = 5 ∧ calculateLog2Keysize 15 = 4 ∧ calculateLog2Keysize 3 = 3

theorem dictAppendRules_proven : DictAppendRules := by
  intro d h k v ver
  have hU := usable_after_resize d.entries.size
  refine ⟨DictObj.append_entries d h k v ver, ?_, fun hn hu => ?_, fun hu hs => ?_, fun hn hu => ?_,
    by decide, by decide, by decide⟩
  · rfl
  · have hb : (d.unicode && !isExactStr k) = false := by
      cases h1 : d.unicode <;> cases h2 : isExactStr k <;> simp_all
    have hb2 : (d.usable == 0) = false := by simpa using hu
    simp [DictObj.append, hb, hb2]
  · have hb : (d.unicode && !isExactStr k) = true := by simp [hu, hs]
    have hb2 : ((d.insertionResize false ver).usable == 0) = false := by
      simpa [DictObj.insertionResize, DictObj.resize] using hU
    simp [DictObj.append, hb, hb2, DictObj.insertionResize, DictObj.resize, hU] <;> omega
  · have hb : (d.unicode && !isExactStr k) = false := by
      cases h1 : d.unicode <;> cases h2 : isExactStr k <;> simp_all
    have hb2 : (d.usable == 0) = true := by simpa using hu
    simp [DictObj.append, hb, hb2, DictObj.insertionResize, DictObj.resize] <;> omega

/-- `delitem_common` (`Objects/dictobject.c:2883-2923`) as `DictObj.removeAt`: the entry leaves the
live entries, the index slot that named it (found by `lookdict_index` along its hash's probe
sequence) becomes `DKIX_DUMMY`, and the keys object, its size, kind and `dk_usable` stay. -/
def DictRemoveRules : Prop := ∀ (d : DictObj) (i ver : Nat) (e : DictEntry), d.entries[i]? = some e →
  let p := probeFind (fun x => x == .entry e.stamp || x == .empty) d.indices d.mask (d.indices.size + 64)
    (sizeT e.hash &&& d.mask) (sizeT e.hash)
  let d' := d.removeAt i ver
  d'.entries = d.entries.eraseIdxIfInBounds i ∧ d'.version = ver ∧ d'.keys = d.keys ∧
  d'.log2Size = d.log2Size ∧ d'.usable = d.usable ∧
  (d.ixAt p = .entry e.stamp → d'.ixAt p = .dummy)

theorem dictRemoveRules_proven : DictRemoveRules := by
  intro d i ver e he
  simp only [DictObj.removeAt, he]
  refine ⟨trivial, trivial, trivial, trivial, trivial, fun hp => ?_⟩
  have hlt : probeFind (fun x => x == .entry e.stamp || x == .empty) d.indices d.mask (d.indices.size + 64)
      (sizeT e.hash &&& d.mask) (sizeT e.hash) < d.indices.size := by
    apply Decidable.byContradiction; intro hc
    simp [DictObj.ixAt, Array.getD, hc] at hp
  simp only [hp, beq_self_eq_true, ↓reduceIte]
  unfold DictObj.ixAt
  rw [Array.getD_eq_getD_getElem?]
  simp [Array.getElem?_setIfInBounds, hlt]

theorem anyReader_false (b : Addr) : anyReader (.ref b) false = getDict (.ref b) := by simp [anyReader]

section Store
variable (om : ObjModel) (ctx : Ctx) (b : Addr) (k v : Val)

theorem insertKnown_empty {hv : Int} {rt : Rt} {d : DictObj} (hd : rt.heap[b]? = some (.dict d)) (h0 : d.keys = 0) :
    dictInsertKnown om ctx (.ref b) k v hv rt = .ok () (dictEmptyInserted rt b d hv k v) := by
  simp [dictInsertKnown, dictInsertKnownHash, bind, EStateM.bind, getDict_ref hd, h0, freshVersion, putDict,
    setObj, dictEmptyInserted, pure, EStateM.pure]

theorem insertKnown_find {hv : Int} {rt : Rt} {d : DictObj} (hd : rt.heap[b]? = some (.dict d)) (h0 : d.keys ≠ 0) :
    dictInsertKnown om ctx (.ref b) k v hv rt =
      (do let idx ← dictFindLive (getDict (.ref b)) (keyEq om ctx k) k hv dictRestartFuel
          dictInsertAt (.ref b) (← getDict (.ref b)) idx hv k v) rt := by
  have : (d.keys == 0) = false := by simpa using h0
  simp [dictInsertKnown, dictInsertKnownHash, bind, EStateM.bind, getDict_ref hd, this]

theorem insertAt_found {rt : Rt} {d : DictObj} {i : Nat} {hv : Int} (hd : rt.heap[b]? = some (.dict d)) :
    (do dictInsertAt (.ref b) (← getDict (.ref b)) (some i) hv k v : RM Unit) rt = .ok () (dictReplaced rt b d i v) := by
  simp [bind, EStateM.bind, getDict_ref hd, dictInsertAt, putDict, setObj, dictReplaced]

theorem insertAt_none {rt : Rt} {d : DictObj} {hv : Int} (hd : rt.heap[b]? = some (.dict d)) :
    (do dictInsertAt (.ref b) (← getDict (.ref b)) none hv k v : RM Unit) rt = .ok () (dictAppended rt b d hv k v) := by
  simp [bind, EStateM.bind, getDict_ref hd, dictInsertAt, freshVersion, putDict, setObj, dictAppended, pure,
    EStateM.pure]

end Store

/-- `_PyDict_SetItem_Take2(self, key, value)` (`Objects/dictobject.c:2748-2770`) on a dict or an
instance of a dict subclass, for every object model, with the lookup steps (`DictLookupSteps`) and
the insertion (`DictAppendRules`) it runs: `hash(key)` first; an exact `TypeError` from it becomes
`TypeError("cannot use '<qualname>' as a dict key (<str(e)>)")` and any other exception is
re-raised; then, on the storage as `hash()` left it, `setitem_take2_lock_held_known_hash`
(`:2733-2746`): into `Py_EMPTY_KEYS` (`keys = 0`) `insert_to_emptydict` with no lookup; otherwise
`insertdict` (`:2001-2049`): the live lookup, whose error is the result with nothing stored; a found
entry gets the value in place (`replace_value`, keeping the stored key: `d[True] = v` over `{1: x}`
keeps `1`, no new keys version), and nothing found appends `key: value` (`insert_combined_dict`),
both in the dict as the lookup left it. Consequences of the walk, as in `DictSubscriptBody`: hash 224
over the one-entry 8-slot table compares the stored key twice when the first answer is false, and
the second answer decides between replacing and appending; hash -2 over the one-entry table compares
it thirteen times before appending; a comparison after which the re-check fails (a resize, a removed
entry, a new table not at the old address: `DictRecheckRules`) restarts the lookup, and the next
comparison alone decides; a true answer after which the re-check holds at `j'` (the same entry, or
the entry of a new table at the old address, as in `DictSubscriptBody`) replaces the value of `j'`
in the dict as it now is. Hypothesis `d'.keys ≠ 0`: a table holding an entry
is never `Py_EMPTY_KEYS`. -/
def DictStoreBody : Prop := DictLookupSteps ∧ DictAppendRules ∧
  ∀ (om : ObjModel) (ctx : Ctx) (a b : Addr) (k v : Val) (d : DictObj) (rt : Rt),
  DictAt rt a b false d →
  (∀ ev rt' m q rt'', om.hash ctx k rt = .error (.exc ev) rt' → typeOf ev rt' = .ok (.cls "TypeError") rt' →
    om.str ctx ev rt' = .ok (.str m) rt'' → typeQualName k rt'' = .ok q rt'' →
    dictSetItemTake2 om ctx (.ref a) k v rt = (typeError s!"cannot use '{q}' as a {keyWord false} ({m})" : RM Unit) rt'') ∧
  (∀ ev rt' t, om.hash ctx k rt = .error (.exc ev) rt' → typeOf ev rt' = .ok t rt' → t ≠ .cls "TypeError" →
    dictSetItemTake2 om ctx (.ref a) k v rt = .error (.exc ev) rt') ∧
  (∀ hv rt' d', om.hash ctx k rt = .ok hv rt' → rt'.heap[b]? = some (.dict d') → d'.keys = 0 →
    dictSetItemTake2 om ctx (.ref a) k v rt = .ok () (dictEmptyInserted rt' b d' hv k v)) ∧
  (∀ hv rt' d', om.hash ctx k rt = .ok hv rt' → rt'.heap[b]? = some (.dict d') → d'.keys ≠ 0 →
    (∀ i rt'' d'', dictFindLive (getDict (.ref b)) (keyEq om ctx k) k hv dictRestartFuel rt' = .ok (some i) rt'' →
      rt''.heap[b]? = some (.dict d'') → dictSetItemTake2 om ctx (.ref a) k v rt = .ok () (dictReplaced rt'' b d'' i v)) ∧
    (∀ rt'' d'', dictFindLive (getDict (.ref b)) (keyEq om ctx k) k hv dictRestartFuel rt' = .ok none rt'' →
      rt''.heap[b]? = some (.dict d'') → dictSetItemTake2 om ctx (.ref a) k v rt = .ok () (dictAppended rt'' b d'' hv k v)) ∧
    (∀ err rt'', dictFindLive (getDict (.ref b)) (keyEq om ctx k) k hv dictRestartFuel rt' = .error err rt'' →
      dictSetItemTake2 om ctx (.ref a) k v rt = .error err rt'')) ∧
  (∀ rt' d' s j e c1 rt1 c2 rt2, om.hash ctx k rt = .ok 224 rt' → rt'.heap[b]? = some (.dict d') → d'.keys ≠ 0 →
    d'.log2Size = 3 → d'.unicode = false → d'.ixAt 0 = .entry s → d'.ixAt 1 = .empty →
    d'.entries.findIdx? (·.stamp == s) = some j → d'.entries[j]? = some e → e.hash = 224 → e.key ≠ k →
    cmpEq om ctx e.key k rt' = .ok c1 rt1 → rt1.heap[b]? = some (.dict d') →
    cmpEq om ctx e.key k rt1 = .ok c2 rt2 → rt2.heap[b]? = some (.dict d') →
    dictSetItemTake2 om ctx (.ref a) k v rt =
      if c1 then .ok () (dictReplaced rt1 b d' j v) else if c2 then .ok () (dictReplaced rt2 b d' j v)
      else .ok () (dictAppended rt2 b d' 224 k v)) ∧
  (∀ d' s j e (rts : Nat → Rt), om.hash ctx k rt = .ok (-2) (rts 0) →
    (∀ m, m ≤ 13 → (rts m).heap[b]? = some (.dict d')) → d'.keys ≠ 0 →
    d'.log2Size = 3 → d'.unicode = false → d'.ixAt 6 = .entry s → d'.ixAt 7 = .empty →
    d'.entries.findIdx? (·.stamp == s) = some j → d'.entries[j]? = some e → e.hash = -2 → e.key ≠ k →
    (∀ m, m < 13 → cmpEq om ctx e.key k (rts m) = .ok false (rts (m + 1))) →
    dictSetItemTake2 om ctx (.ref a) k v rt = .ok () (dictAppended (rts 13) b d' (-2) k v)) ∧
  (∀ hv rt' d' s j e c1 rt1 d1 s1 j1 e1 c2 rt2, om.hash ctx k rt = .ok hv rt' →
    rt'.heap[b]? = some (.dict d') → d'.keys ≠ 0 →
    d'.ixAt (sizeT hv &&& d'.mask) = .entry s → d'.entries.findIdx? (·.stamp == s) = some j →
    d'.entries[j]? = some e → ¬(d'.unicode = true ∧ isExactStr k = true) → e.key ≠ k → e.hash = hv →
    cmpEq om ctx e.key k rt' = .ok c1 rt1 → rt1.heap[b]? = some (.dict d1) →
    dictRecheck rt1 d' d'.keys e d1 = .changed →
    d1.ixAt (sizeT hv &&& d1.mask) = .entry s1 →
    d1.ixAt (probeNext d1.mask (sizeT hv &&& d1.mask) (sizeT hv)).1 = .empty →
    d1.entries.findIdx? (·.stamp == s1) = some j1 → d1.entries[j1]? = some e1 →
    ¬(d1.unicode = true ∧ isExactStr k = true) → e1.key ≠ k → e1.hash = hv →
    cmpEq om ctx e1.key k rt1 = .ok c2 rt2 → rt2.heap[b]? = some (.dict d1) →
    dictSetItemTake2 om ctx (.ref a) k v rt =
      if c2 then .ok () (dictReplaced rt2 b d1 j1 v) else .ok () (dictAppended rt2 b d1 hv k v)) ∧
  (∀ hv rt' d' s j e rt1 d1 j', om.hash ctx k rt = .ok hv rt' → rt'.heap[b]? = some (.dict d') → d'.keys ≠ 0 →
    d'.ixAt (sizeT hv &&& d'.mask) = .entry s → d'.entries.findIdx? (·.stamp == s) = some j →
    d'.entries[j]? = some e → ¬(d'.unicode = true ∧ isExactStr k = true) → e.key ≠ k → e.hash = hv →
    cmpEq om ctx e.key k rt' = .ok true rt1 → rt1.heap[b]? = some (.dict d1) →
    dictRecheck rt1 d' d'.keys e d1 = .holds j' →
    dictSetItemTake2 om ctx (.ref a) k v rt = .ok () (dictReplaced rt1 b d1 j' v))

theorem store_known (om : ObjModel) (ctx : Ctx) (a b : Addr) (k v : Val) (d : DictObj) (rt : Rt) (hv : Int)
    (rt' : Rt) (hat : DictAt rt a b false d) (hh : om.hash ctx k rt = .ok hv rt') :
    dictSetItemTake2 om ctx (.ref a) k v rt = dictInsertKnown om ctx (.ref b) k v hv rt' := by
  unfold dictSetItemTake2; rw [bind_ok' (storage_at hat)]; simp only []
  rw [hashFor_ok om ctx _ k _ rt rt' hv hh]

theorem dictStoreBody_proven : DictStoreBody := by
  refine ⟨dictLookupSteps_proven, dictAppendRules_proven, ?_⟩
  intro om ctx a b k v d rt hat
  have hs := storage_at hat
  have hrd (rt : Rt) (d : DictObj) (h : rt.heap[b]? = some (.dict d)) : getDict (.ref b) rt = .ok d rt :=
    getDict_ref h
  refine ⟨fun ev rt' m q rt'' hh ht hstr hq => ?_, fun ev rt' t hh ht hne => ?_,
    fun hv rt' d' hh hd' h0 => ?_,
    fun hv rt' d' hh hd' h0 => ⟨fun i rt'' d'' hf hd'' => ?_, fun rt'' d'' hf hd'' => ?_, fun err rt'' hf => ?_⟩,
    fun rt' d' s j e c1 rt1 c2 rt2 hh hd' hk0 hl hu h0 h1 hj he hhe hk hc1 hd1 hc2 hd2 => ?_,
    fun d' s j e rts hh hrts hk0 hl hu h6 h7 hj he hhe hk hc => ?_,
    fun hv rt' d' s j e c1 rt1 d1 s1 j1 e1 c2 rt2 hh hd' hk0 h0 hj he hu hk hhe hc1 hd1 hgone h10 h11 hj1 he1 hu1
      hk1 hhe1 hc2 hd2 => ?_,
    fun hv rt' d' s j e rt1 d1 j' hh hd' hk0 h0 hj he hu hk hhe hc1 hd1 hholds => ?_⟩
  · unfold dictSetItemTake2; rw [bind_ok' hs]; dsimp only
    exact hashFor_typeError om ctx _ k _ rt rt' rt'' ev m q hh ht hstr hq
  · unfold dictSetItemTake2; rw [bind_ok' hs]; dsimp only
    exact hashFor_other om ctx _ k _ rt rt' ev t hh ht hne
  · rw [store_known om ctx a b k v d rt hv rt' hat hh]
    exact insertKnown_empty om ctx b k v hd' h0
  · rw [store_known om ctx a b k v d rt hv rt' hat hh, insertKnown_find om ctx b k v hd' h0, bind_ok' hf]
    exact insertAt_found b k v hd''
  · rw [store_known om ctx a b k v d rt hv rt' hat hh, insertKnown_find om ctx b k v hd' h0, bind_ok' hf]
    exact insertAt_none b k v hd''
  · rw [store_known om ctx a b k v d rt hv rt' hat hh, insertKnown_find om ctx b k v hd' h0, bind_err' hf]
  · rw [store_known om ctx a b k v d rt 224 rt' hat hh, insertKnown_find om ctx b k v hd' hk0]
    have hkc := keyEq_cmp om ctx k hk
    have F := find224 (getDict (.ref b)) (keyEq om ctx k) k (f := dictRestartFuel - 1) (hrd _ _ hd') hl hu
      h0 h1 hj he hhe hk (by rw [hkc]; exact hc1) (hrd _ _ hd1) (by rw [hkc]; exact hc2) (hrd _ _ hd2)
    rw [show dictRestartFuel - 1 + 1 = dictRestartFuel from rfl] at F
    cases c1
    · cases c2
      · simp only [Bool.false_eq_true, ↓reduceIte] at F ⊢
        rw [bind_ok' F]; exact insertAt_none b k v hd2
      · simp only [Bool.false_eq_true, ↓reduceIte] at F ⊢
        rw [bind_ok' F]; exact insertAt_found b k v hd2
    · simp only [↓reduceIte] at F ⊢
      rw [bind_ok' F]; exact insertAt_found b k v hd1
  · rw [store_known om ctx a b k v d rt (-2) (rts 0) hat hh, insertKnown_find om ctx b k v (hrts 0 (by omega)) hk0]
    have hkc := keyEq_cmp om ctx k hk
    have F := findNeg2 (getDict (.ref b)) (keyEq om ctx k) k (f := dictRestartFuel - 1) rts
      (fun m hm => hrd _ _ (hrts m hm)) hl hu h6 h7 hj he hhe hk (fun m hm => by rw [hkc]; exact hc m hm)
    rw [show dictRestartFuel - 1 + 1 = dictRestartFuel from rfl] at F
    rw [bind_ok' F]; exact insertAt_none b k v (hrts 13 (Nat.le_refl _))
  · rw [store_known om ctx a b k v d rt hv rt' hat hh, insertKnown_find om ctx b k v hd' hk0]
    have F := findRestart (getDict (.ref b)) (keyEq om ctx k) k (f := dictRestartFuel - 2) (hrd _ _ hd')
      h0 hj he (notShortcut_of k hu hk) hhe (by rw [keyEq_cmp om ctx k hk]; exact hc1) (hrd _ _ hd1) hgone
      h10 h11 hj1 he1 (notShortcut_of k hu1 hk1) hhe1 (by rw [keyEq_cmp om ctx k hk1]; exact hc2) (hrd _ _ hd2)
    rw [← restartFuel_eq] at F
    cases c2
    · simp only [Bool.false_eq_true, ↓reduceIte] at F ⊢
      rw [bind_ok' F]; exact insertAt_none b k v hd2
    · simp only [↓reduceIte] at F ⊢
      rw [bind_ok' F]; exact insertAt_found b k v hd2
  · rw [store_known om ctx a b k v d rt hv rt' hat hh, insertKnown_find om ctx b k v hd' hk0]
    have F := findHolds (getDict (.ref b)) (keyEq om ctx k) k (f := dictRestartFuel - 1) (hrd _ _ hd')
      h0 hj he (notShortcut_of k hu hk) hhe (by rw [keyEq_cmp om ctx k hk]; exact hc1) (hrd _ _ hd1) hholds
    rw [show dictRestartFuel - 1 + 1 = dictRestartFuel from rfl] at F
    rw [bind_ok' F]; exact insertAt_found b k v hd1

/-- `PyDict_Contains` (`dict_contains`, `Objects/dictobject.c:5235-5256`, with
`_PyDict_Contains_KnownHash`, `:5271-5292`) on a dict, frozendict or instance of a subclass of either,
for every object model, with the lookup steps (`DictLookupSteps`) it runs: `hash(key)` first, its
exact `TypeError` reformatted naming a dict or frozendict key and any other exception re-raised;
then the lookup in the storage as `hash()` left it: true when it finds a value, false when not, its
error the result. Consequences of the walk, as in `DictSubscriptBody`: hash 224 over the one-entry
8-slot table compares the stored key twice when the first answer is false (`c1 || c2`); hash -2
compares it thirteen times before answering false; a comparison after which the re-check fails (a
resize, a removed entry, a new table not at the old address: `DictRecheckRules`) restarts the
lookup, and the next comparison alone decides; a true answer after which the re-check holds at an
entry (the same one, or one of a new table at the old address, as in `DictSubscriptBody`) answers
true. -/
def DictContainsBody : Prop := DictLookupSteps ∧ ∀ (om : ObjModel) (ctx : Ctx) (a b : Addr) (k : Val) (fr : Bool)
    (d : DictObj) (rt : Rt), DictAt rt a b fr d →
  (∀ ev rt' m q rt'', om.hash ctx k rt = .error (.exc ev) rt' → typeOf ev rt' = .ok (.cls "TypeError") rt' →
    om.str ctx ev rt' = .ok (.str m) rt'' → typeQualName k rt'' = .ok q rt'' →
    anyDictContains om ctx (.ref a) k rt = (typeError s!"cannot use '{q}' as a {keyWord fr} ({m})" : RM Bool) rt'') ∧
  (∀ ev rt' t, om.hash ctx k rt = .error (.exc ev) rt' → typeOf ev rt' = .ok t rt' → t ≠ .cls "TypeError" →
    anyDictContains om ctx (.ref a) k rt = .error (.exc ev) rt') ∧
  (∀ hv rt', om.hash ctx k rt = .ok hv rt' →
    (∀ r rt'', anyDictLookup om ctx (.ref b) fr k hv rt' = .ok r rt'' →
      anyDictContains om ctx (.ref a) k rt = .ok r.isSome rt'') ∧
    (∀ err rt'', anyDictLookup om ctx (.ref b) fr k hv rt' = .error err rt'' →
      anyDictContains om ctx (.ref a) k rt = .error err rt'')) ∧
  (∀ rt' d' s j e c1 rt1 c2 rt2, om.hash ctx k rt = .ok 224 rt' → rt'.heap[b]? = some (anyDictObj fr d') →
    d'.log2Size = 3 → d'.unicode = false → d'.ixAt 0 = .entry s → d'.ixAt 1 = .empty →
    d'.entries.findIdx? (·.stamp == s) = some j → d'.entries[j]? = some e → e.hash = 224 → e.key ≠ k →
    cmpEq om ctx e.key k rt' = .ok c1 rt1 → rt1.heap[b]? = some (anyDictObj fr d') →
    cmpEq om ctx e.key k rt1 = .ok c2 rt2 → rt2.heap[b]? = some (anyDictObj fr d') →
    anyDictContains om ctx (.ref a) k rt = if c1 then .ok true rt1 else .ok c2 rt2) ∧
  (∀ d' s j e (rts : Nat → Rt), om.hash ctx k rt = .ok (-2) (rts 0) →
    (∀ m, m ≤ 13 → (rts m).heap[b]? = some (anyDictObj fr d')) →
    d'.log2Size = 3 → d'.unicode = false → d'.ixAt 6 = .entry s → d'.ixAt 7 = .empty →
    d'.entries.findIdx? (·.stamp == s) = some j → d'.entries[j]? = some e → e.hash = -2 → e.key ≠ k →
    (∀ m, m < 13 → cmpEq om ctx e.key k (rts m) = .ok false (rts (m + 1))) →
    anyDictContains om ctx (.ref a) k rt = .ok false (rts 13)) ∧
  (∀ hv rt' d' s j e c1 rt1 d1 s1 j1 e1 c2 rt2, om.hash ctx k rt = .ok hv rt' →
    rt'.heap[b]? = some (anyDictObj fr d') →
    d'.ixAt (sizeT hv &&& d'.mask) = .entry s → d'.entries.findIdx? (·.stamp == s) = some j →
    d'.entries[j]? = some e → ¬(d'.unicode = true ∧ isExactStr k = true) → e.key ≠ k → e.hash = hv →
    cmpEq om ctx e.key k rt' = .ok c1 rt1 → rt1.heap[b]? = some (anyDictObj fr d1) →
    dictRecheck rt1 d' d'.keys e d1 = .changed →
    d1.ixAt (sizeT hv &&& d1.mask) = .entry s1 →
    d1.ixAt (probeNext d1.mask (sizeT hv &&& d1.mask) (sizeT hv)).1 = .empty →
    d1.entries.findIdx? (·.stamp == s1) = some j1 → d1.entries[j1]? = some e1 →
    ¬(d1.unicode = true ∧ isExactStr k = true) → e1.key ≠ k → e1.hash = hv →
    cmpEq om ctx e1.key k rt1 = .ok c2 rt2 → rt2.heap[b]? = some (anyDictObj fr d1) →
    anyDictContains om ctx (.ref a) k rt = .ok c2 rt2) ∧
  (∀ hv rt' d' s j e rt1 d1 j' e', om.hash ctx k rt = .ok hv rt' → rt'.heap[b]? = some (anyDictObj fr d') →
    d'.ixAt (sizeT hv &&& d'.mask) = .entry s → d'.entries.findIdx? (·.stamp == s) = some j →
    d'.entries[j]? = some e → ¬(d'.unicode = true ∧ isExactStr k = true) → e.key ≠ k → e.hash = hv →
    cmpEq om ctx e.key k rt' = .ok true rt1 → rt1.heap[b]? = some (anyDictObj fr d1) →
    dictRecheck rt1 d' d'.keys e d1 = .holds j' → d1.entries[j']? = some e' →
    anyDictContains om ctx (.ref a) k rt = .ok true rt1)

theorem contains_known (om : ObjModel) (ctx : Ctx) (a b : Addr) (k : Val) (fr : Bool) (d : DictObj) (rt : Rt)
    (hv : Int) (rt' : Rt) (hat : DictAt rt a b fr d) (hh : om.hash ctx k rt = .ok hv rt') :
    anyDictContains om ctx (.ref a) k rt =
      (do return (← anyDictLookup om ctx (.ref b) fr k hv).isSome) rt' := by
  unfold anyDictContains; rw [bind_ok' (storage_at hat)]; simp only []
  rw [hashFor_ok om ctx _ k _ rt rt' hv hh]

theorem dictContainsBody_proven : DictContainsBody := by
  refine ⟨dictLookupSteps_proven, ?_⟩
  intro om ctx a b k fr d rt hat
  have hs := storage_at hat
  refine ⟨fun ev rt' m q rt'' hh ht hstr hq => ?_, fun ev rt' t hh ht hne => ?_,
    fun hv rt' hh => ⟨fun r rt'' hl => ?_, fun err rt'' hl => ?_⟩,
    fun rt' d' s j e c1 rt1 c2 rt2 hh hd' hl hu h0 h1 hj he hhe hk hc1 hd1 hc2 hd2 => ?_,
    fun d' s j e rts hh hrts hl hu h6 h7 hj he hhe hk hc => ?_,
    fun hv rt' d' s j e c1 rt1 d1 s1 j1 e1 c2 rt2 hh hd' h0 hj he hu hk hhe hc1 hd1 hgone h10 h11 hj1 he1 hu1
      hk1 hhe1 hc2 hd2 => ?_,
    fun hv rt' d' s j e rt1 d1 j' e' hh hd' h0 hj he hu hk hhe hc1 hd1 hholds he' => ?_⟩
  · unfold anyDictContains; rw [bind_ok' hs]; dsimp only
    exact hashFor_typeError om ctx _ k _ rt rt' rt'' ev m q hh ht hstr hq
  · unfold anyDictContains; rw [bind_ok' hs]; dsimp only
    exact hashFor_other om ctx _ k _ rt rt' ev t hh ht hne
  · rw [contains_known om ctx a b k fr d rt hv rt' hat hh, bind_ok' hl]; simp [pure, EStateM.pure]
  · rw [contains_known om ctx a b k fr d rt hv rt' hat hh, bind_err' hl]
  · rw [contains_known om ctx a b k fr d rt 224 rt' hat hh]
    have L := lookup224 om ctx b fr k hd' hl hu h0 h1 hj he hhe hk hc1 hd1 hc2 hd2
    cases c1 <;> cases c2 <;> simp only [Bool.false_eq_true, ↓reduceIte] at L ⊢ <;>
      rw [bind_ok' L] <;> simp [pure, EStateM.pure]
  · rw [contains_known om ctx a b k fr d rt (-2) (rts 0) hat hh]
    rw [bind_ok' (lookupNeg2 om ctx b fr k rts hrts hl hu h6 h7 hj he hhe hk hc)]
    simp [pure, EStateM.pure]
  · rw [contains_known om ctx a b k fr d rt hv rt' hat hh]
    have L := lookupRestart om ctx b fr k hd' h0 hj he hu hk hhe hc1 hd1 hgone h10 h11 hj1 he1 hu1 hk1 hhe1 hc2 hd2
    cases c2 <;> simp only [Bool.false_eq_true, ↓reduceIte] at L ⊢ <;>
      rw [bind_ok' L] <;> simp [pure, EStateM.pure]
  · rw [contains_known om ctx a b k fr d rt hv rt' hat hh]
    have L := lookupHolds om ctx b fr k hd' h0 hj he hu hk hhe hc1 hd1 hholds
    rw [he'] at L
    rw [bind_ok' L]; simp [pure, EStateM.pure]

/-! ## `_PySet_Contains` -/

section SetProbe
variable (om : ObjModel) (ctx : Ctx) (sv key : Val) (h : Int) (items : Array (Int × Val)) (rt : Rt)

theorem setEntries_ref {a : Addr} {f : Bool} (ha : rt.heap[a]? = some (.set f items)) :
    setEntries (.ref a) rt = .ok items rt := by
  simp [setEntries, bind, EStateM.bind, getObj, ha, pure, EStateM.pure]

theorem pair_some {xs : Array (Int × Val)} {i i0 : Nat} {x : Int × Val} (h0 : xs[i0]? = some x) (hi : i ≤ i0) :
    ∃ p, xs[i]? = some p := by
  have := (Array.getElem?_eq_some_iff.1 h0).1
  exact ⟨xs[i]'(by omega), Array.getElem?_eq_getElem (by omega)⟩

theorem setProbe_miss (hs : setEntries sv rt = .ok items rt) :
    ∀ n i, (∀ (j : Nat) (p : Int × Val), i ≤ j → items[j]? = some p → p.1 ≠ h) → items.size - i < n →
      setProbeLive om ctx sv key h n i rt = .ok (some false) rt := by
  intro n
  induction n with
  | zero => intro i _ hn; omega
  | succ n ih =>
    intro i hno hn
    cases he : items[i]? with
    | none => simp [setProbeLive, bind, EStateM.bind, hs, he, pure, EStateM.pure]
    | some p =>
      obtain ⟨eh, ek⟩ := p
      have hne : (eh == h) = false := by simpa using hno i (eh, ek) (Nat.le_refl _) he
      have hi : i < items.size := (Array.getElem?_eq_some_iff.1 he).1
      have := ih (i + 1) (fun j p' hj hp => hno j p' (by omega) hp) (by omega)
      simp [setProbeLive, bind, EStateM.bind, hs, he, hne, this]

theorem setProbe_skip (hs : setEntries sv rt = .ok items rt) (i0 : Nat) (x : Int × Val) (h0 : items[i0]? = some x) :
    ∀ n i, i ≤ i0 → (∀ (j : Nat) (p : Int × Val), i ≤ j → j < i0 → items[j]? = some p → p.1 ≠ h) → i0 - i < n →
      setProbeLive om ctx sv key h n i rt = setProbeLive om ctx sv key h (n - (i0 - i)) i0 rt := by
  intro n
  induction n with
  | zero => intro i _ _ hn; omega
  | succ n ih =>
    intro i hi hno hn
    by_cases hii : i = i0
    · subst hii; simp
    · obtain ⟨⟨eh, ek⟩, he⟩ := pair_some h0 hi
      have hne : (eh == h) = false := by simpa using hno i (eh, ek) (Nat.le_refl _) (by omega) he
      have := ih (i + 1) (by omega) (fun j p hj hj' hp => hno j p (by omega) hj' hp) (by omega)
      have hn' : n - (i0 - (i + 1)) = n + 1 - (i0 - i) := by omega
      rw [hn'] at this
      simp [setProbeLive, bind, EStateM.bind, hs, he, hne, this]

theorem frozen_miss : ∀ (l : List (Int × Val)), (∀ p ∈ l, p.1 ≠ h) → frozenProbe om ctx l key h rt = .ok false rt := by
  intro l
  induction l with
  | nil => intro _; simp [frozenProbe, pure, EStateM.pure]
  | cons p l ih =>
    intro hno
    obtain ⟨eh, ek⟩ := p
    have hne : (eh == h) = false := by simpa using hno (eh, ek) (by simp)
    have := ih (fun q hq => hno q (by simp [hq]))
    simp [frozenProbe, bind, EStateM.bind, hne, this]

theorem frozen_split : ∀ (pre post : List (Int × Val)) (ek : Val), (∀ p ∈ pre, p.1 ≠ h) →
    frozenProbe om ctx (pre ++ (h, ek) :: post) key h rt = frozenProbe om ctx ((h, ek) :: post) key h rt := by
  intro pre
  induction pre with
  | nil => intros; rfl
  | cons p pre ih =>
    intro post ek hno
    obtain ⟨eh, ek'⟩ := p
    have hne : (eh == h) = false := by simpa using hno (eh, ek') (by simp)
    have := ih post ek (fun q hq => hno q (by simp [hq]))
    simp [frozenProbe, bind, EStateM.bind, hne, this]

end SetProbe

theorem split_idx {xs : Array (Int × Val)} {pre post : List (Int × Val)} {x : Int × Val}
    (hs : xs.toList = pre ++ x :: post) :
    xs[pre.length]? = some x ∧ ∀ (j : Nat) (p : Int × Val), j < pre.length → xs[j]? = some p → p ∈ pre := by
  constructor
  · rw [← Array.getElem?_toList, hs, List.getElem?_append_right (Nat.le_refl _)]; simp
  · intro j p hj hp
    rw [← Array.getElem?_toList, hs, List.getElem?_append_left hj] at hp
    exact List.mem_of_getElem? hp

/-- What `set_unhashable_type` names the container. -/
def setElem : String := "set element"

/-- `_PySet_Contains(so, key)` (`Objects/setobject.c:2544-2564`) with `set_contains_entry` and
`set_lookkey` (`:413-434`) on a set (`f = false`) or frozenset (`f = true`), for every object model:
`hash(key)` first. When it raises, a key that passes `PySet_Check` (a set, not a frozenset) with a
`TypeError` pending (a subclass included, `PyErr_ExceptionMatches`) is looked up with
`frozenset_hash_impl(key)`, the error cleared; a `TypeError` for any other key becomes
`TypeError("cannot use '<qualname>' as a set element (<str(e)>)")`; any other exception is re-raised.
Then the lookup in the set as `hash()` left it: false with no entry of that hash, true when the
first entry with the hash holds the key itself, and the error of `stored == key` (stored key on the
left) when it holds another. -/
def SetContainsBody : Prop := ∀ (om : ObjModel) (ctx : Ctx) (a : Addr) (k : Val) (f : Bool)
    (items : Array (Int × Val)) (rt : Rt), rt.heap[a]? = some (.set f items) →
  (∀ b fk ks, rt.heap[b]? = some (.set fk ks) → isSetOrSub (.ref b) rt = .ok (!fk) rt) ∧
  (∀ ev rt' ks, om.hash ctx k rt = .error (.exc ev) rt' → isSetOrSub k rt' = .ok true rt' →
    givenMatches ev 8 (.cls "TypeError") rt' = .ok true rt' → setEntries k rt' = .ok ks rt' →
    setContains om ctx (.ref a) k rt = setLookkey om ctx (.ref a) k (frozensetHash ks) rt') ∧
  (∀ ev rt' m q rt'', om.hash ctx k rt = .error (.exc ev) rt' → isSetOrSub k rt' = .ok false rt' →
    typeOf ev rt' = .ok (.cls "TypeError") rt' → om.str ctx ev rt' = .ok (.str m) rt'' →
    typeQualName k rt'' = .ok q rt'' →
    setContains om ctx (.ref a) k rt = (typeError s!"cannot use '{q}' as a {setElem} ({m})" : RM Bool) rt'') ∧
  (∀ ev rt' t, om.hash ctx k rt = .error (.exc ev) rt' → isSetOrSub k rt' = .ok true rt' →
    givenMatches ev 8 (.cls "TypeError") rt' = .ok false rt' → typeOf ev rt' = .ok t rt' →
    t ≠ .cls "TypeError" → setContains om ctx (.ref a) k rt = .error (.exc ev) rt') ∧
  (∀ hv rt' its, om.hash ctx k rt = .ok hv rt' → rt'.heap[a]? = some (.set f its) →
    (∀ p ∈ its.toList, p.1 ≠ hv) → setContains om ctx (.ref a) k rt = .ok false rt') ∧
  (∀ hv rt' its pre post, om.hash ctx k rt = .ok hv rt' → rt'.heap[a]? = some (.set f its) →
    its.toList = pre ++ (hv, k) :: post → (∀ p ∈ pre, p.1 ≠ hv) →
    setContains om ctx (.ref a) k rt = .ok true rt') ∧
  (∀ hv rt' its pre post ek err rt'', om.hash ctx k rt = .ok hv rt' → rt'.heap[a]? = some (.set f its) →
    its.toList = pre ++ (hv, ek) :: post → (∀ p ∈ pre, p.1 ≠ hv) → ek ≠ k →
    om.richCompare ctx ek k 2 rt' = .error err rt'' →
    setContains om ctx (.ref a) k rt = .error err rt'')

theorem setContains_hash_ok (om : ObjModel) (ctx : Ctx) (sv k : Val) (rt rt' : Rt) (hv : Int)
    (hh : om.hash ctx k rt = .ok hv rt') : setContains om ctx sv k rt = setLookkey om ctx sv k hv rt' := by
  simp [setContains, tryExc, hh, bind, EStateM.bind]

theorem lookkey_frozen (om : ObjModel) (ctx : Ctx) (a : Addr) (k : Val) (hv : Int) (its : Array (Int × Val))
    (rt : Rt) (ha : rt.heap[a]? = some (.set true its)) :
    setLookkey om ctx (.ref a) k hv rt = frozenProbe om ctx its.toList k hv rt := by
  unfold setLookkey
  simp [bind, EStateM.bind, getObj, ha, pure, EStateM.pure, setEntries_ref its rt ha]

theorem lookkey_live (om : ObjModel) (ctx : Ctx) (a : Addr) (k : Val) (hv : Int) (its : Array (Int × Val))
    (rt : Rt) (ha : rt.heap[a]? = some (.set false its)) :
    (∀ r rt', setProbeLive om ctx (.ref a) k hv (its.size + dictProbeFuel) 0 rt = .ok (some r) rt' →
      setLookkey om ctx (.ref a) k hv rt = .ok r rt') ∧
    (∀ err rt', setProbeLive om ctx (.ref a) k hv (its.size + dictProbeFuel) 0 rt = .error err rt' →
      setLookkey om ctx (.ref a) k hv rt = .error err rt') := by
  constructor <;> intro r rt' hp <;>
  · unfold setLookkey
    simp only [bind, EStateM.bind, getObj, ha, pure, EStateM.pure, Bool.false_eq_true, ite_false]
    rw [show dictRestartFuel = 63 + 1 from rfl, setLookkey.go.eq_2]
    simp [bind, EStateM.bind, setEntries_ref its rt ha, hp, pure, EStateM.pure]

theorem setContains_proven : SetContainsBody := by
  intro om ctx a k f items rt ha
  refine ⟨fun b fk ks hb => ?_, fun ev rt' ks hh hi hg hk => ?_, fun ev rt' m q rt'' hh hi ht hstr hq => ?_,
    fun ev rt' t hh hi hg ht hne => ?_, fun hv rt' its hh ha' hno => ?_,
    fun hv rt' its pre post hh ha' hsp hpre => ?_, fun hv rt' its pre post ek err rt'' hh ha' hsp hpre hk hc => ?_⟩
  · cases fk <;> simp [isSetOrSub, bind, EStateM.bind, getObj, hb, pure, EStateM.pure]
  · simp [setContains, tryExc, hh, hi, hg, hk, bind, EStateM.bind, pure, EStateM.pure]
  · have h1 : tryExc (om.hash ctx k) (fun e => do
          if ← isSetOrSub k then
            if ← givenMatches e 8 (.cls "TypeError") then
              return frozensetHash (← setEntries k)
          unhashableType om ctx "set element" k e) rt =
        (typeError s!"cannot use '{q}' as a {setElem} ({m})" : RM Int) rt'' := by
      simp [tryExc, hh, hi, unhashableType, ht, hstr, hq, bind, EStateM.bind, setElem]
    have h2 := congrFun (typeError_bind (s!"cannot use '{q}' as a {setElem} ({m})")
      (fun h => setLookkey om ctx (.ref a) k h)) rt''
    unfold setContains
    simp only [bind, EStateM.bind] at h1 h2 ⊢
    rw [h1]; exact h2
  · simp [setContains, tryExc, hh, hi, hg, unhashableType, ht, hne, bind, EStateM.bind, throw, throwThe,
      MonadExcept.throw, EStateM.throw, MonadExceptOf.throw]
  all_goals
    rw [setContains_hash_ok om ctx _ k rt rt' hv hh]
    have hse := setEntries_ref its rt' ha'
  · cases f
    · have := setProbe_miss om ctx (.ref a) k hv its rt' hse (its.size + dictProbeFuel) 0
        (fun j p _ hp => hno p (by simpa using Array.mem_of_getElem? hp)) (by unfold dictProbeFuel; omega)
      exact (lookkey_live om ctx a k hv its rt' ha').1 _ _ this
    · rw [lookkey_frozen om ctx a k hv its rt' ha', frozen_miss om ctx k hv rt' its.toList hno]
  · obtain ⟨h0, hp⟩ := split_idx hsp
    cases f
    · have hsz := (Array.getElem?_eq_some_iff.1 h0).1
      have hsk := setProbe_skip om ctx (.ref a) k hv its rt' hse pre.length _ h0 (its.size + dictProbeFuel) 0
        (Nat.zero_le _) (fun j p _ hj hq => hpre p (hp j p hj hq)) (by unfold dictProbeFuel; omega)
      obtain ⟨m, hm⟩ : ∃ m, its.size + dictProbeFuel - (pre.length - 0) = m + 1 :=
        ⟨its.size + dictProbeFuel - pre.length - 1, by unfold dictProbeFuel; omega⟩
      rw [hm] at hsk
      refine (lookkey_live om ctx a k hv its rt' ha').1 _ _ ?_
      rw [hsk]; simp [bind, EStateM.bind, hse, setProbeLive, h0, pure, EStateM.pure]
    · rw [lookkey_frozen om ctx a k hv its rt' ha', hsp, frozen_split om ctx k hv rt' pre post k hpre]
      simp [frozenProbe, pure, EStateM.pure]
  · obtain ⟨h0, hp⟩ := split_idx hsp
    have hq : eqBool om ctx ek k rt' = .error err rt'' := by
      rw [eqBool_ne om ctx _ _ rt' hk]; simp [bind, EStateM.bind, hc]
    cases f
    · have hsz := (Array.getElem?_eq_some_iff.1 h0).1
      have hsk := setProbe_skip om ctx (.ref a) k hv its rt' hse pre.length _ h0 (its.size + dictProbeFuel) 0
        (Nat.zero_le _) (fun j p _ hj hq => hpre p (hp j p hj hq)) (by unfold dictProbeFuel; omega)
      obtain ⟨m, hm⟩ : ∃ m, its.size + dictProbeFuel - (pre.length - 0) = m + 1 :=
        ⟨its.size + dictProbeFuel - pre.length - 1, by unfold dictProbeFuel; omega⟩
      rw [hm] at hsk
      refine (lookkey_live om ctx a k hv its rt' ha').2 _ _ ?_
      rw [hsk]; simp [bind, EStateM.bind, hse, setProbeLive, h0, hk, hq]
    · rw [lookkey_frozen om ctx a k hv its rt' ha', hsp, frozen_split om ctx k hv rt' pre post ek hpre]
      simp [frozenProbe, bind, EStateM.bind, hk, hq]

/-! ## `_PyList_SliceSubscript` -/

theorem raiseS_bind {α β : Type} (cls msg : String) (f : α → RM β) :
    (raiseS cls msg >>= f) = (raiseS cls msg : RM β) := by
  funext rt
  simp only [raiseS, bind, EStateM.bind]
  cases h : newExc (.cls cls) [.str msg] rt with
  | ok v s =>
    have := congrFun (raiseVal_bind v f) s
    simpa only [bind, EStateM.bind] using this
  | error e s => rfl

/-- A slice part the fast conversion handles without the object model: `None` or a compact int. -/
def SliceArg (v : Val) : Prop := v = .none ∨ ∃ i, v = .int i ∧ isCompact i = true

/-- The part as `RangeSlice.Slice` has it. -/
def optOf : Val → Option Int
  | .int i => some i
  | _ => none

theorem clamp_compact (i : Int) (h : isCompact i = true) : PyLean.RangeSlice.clampSsize i = i := by
  simp [isCompact] at h
  unfold PyLean.RangeSlice.clampSsize PyLean.ssizeMin PyLean.ssizeMax
  split <;> (try split) <;> omega

theorem adjustOne_nonneg (x len step : Int) (hl : 0 ≤ len) (hs : 0 < step) :
    0 ≤ PyLean.RangeSlice.adjustOne x len step := by
  unfold PyLean.RangeSlice.adjustOne
  dsimp only
  split <;> (try split) <;> (try split) <;> omega

/-- `_PyList_SliceSubscript` (`Objects/listobject.c:3694-3709`) on an exact list and a slice, for every
object model: `PySlice_Unpack` converts the step first, so a zero step raises
`ValueError('slice step cannot be zero')` and a failing conversion of the step is the result, before
the start is converted (its `__index__` is never called); and with `None` or compact-int parts the
result is a new list of the items at the positions `RangeSlice.listSlicePositions` (the reviewed
model of `list_slice_subscript`, `list_slice_wrap`, `PySlice_AdjustIndices` and the `size_t` cursor
of `list_slice_step_lock_held`) gives for the list's length. -/
def ListSliceBody : Prop := ∀ (e : Env) (la sa : Addr) (items : Array Val) (x y z : Val) (rt : Rt),
  rt.heap[la]? = some (.list items) → rt.heap[sa]? = some (.slice x y z) →
  (z = .int 0 → listSliceSubscript e (.ref la) (.ref sa) rt = (valueError "slice step cannot be zero" : RM Val) rt) ∧
  (∀ err rt', z ≠ .none → sliceIndexNotNone e z rt = .error err rt' →
    listSliceSubscript e (.ref la) (.ref sa) rt = .error err rt') ∧
  (SliceArg x → SliceArg y → SliceArg z → ∀ ps,
    PyLean.RangeSlice.listSlicePositions items.size ⟨optOf x, optOf y, optOf z⟩ = .ok ps →
    listSliceSubscript e (.ref la) (.ref sa) rt = mkList (ps.map fun p => items.getD p.toNat .null) rt)

theorem evalSliceIndex_arg (e : Env) (v : Val) (dflt : Int) (rt : Rt) (hv : SliceArg v) :
    evalSliceIndex e v dflt rt = .ok ((optOf v).getD dflt) rt := by
  rcases hv with rfl | ⟨i, rfl, hc⟩
  · simp [evalSliceIndex, optOf, pure, EStateM.pure]
  · simp [evalSliceIndex, sliceIndexNotNone, optOf, hc, pure, EStateM.pure]

theorem sliceUnpack_arg (e : Env) (sa : Addr) (x y z : Val) (rt : Rt) (hsa : rt.heap[sa]? = some (.slice x y z))
    (hx : SliceArg x) (hy : SliceArg y) (hz : SliceArg z) (t : Int × Int × Int)
    (hu : PyLean.RangeSlice.sliceUnpack ⟨optOf x, optOf y, optOf z⟩ = .ok t) :
    sliceUnpack e (.ref sa) rt = .ok t rt := by
  have ex := evalSliceIndex_arg e x 0 rt hx
  have ey := evalSliceIndex_arg e y 0 rt hy
  rcases hz with rfl | ⟨iz, rfl, hcz⟩
  · rcases hx with rfl | ⟨ix, rfl, hcx⟩ <;> rcases hy with rfl | ⟨iy, rfl, hcy⟩ <;>
    simp_all [PyLean.RangeSlice.sliceUnpack, optOf, clamp_compact, sliceUnpack, getObj, bind, EStateM.bind,
      pure, EStateM.pure, Except.bind, Except.pure]
  · have ez : evalSliceIndex e (.int iz) 1 rt = .ok iz rt := by
      simp [evalSliceIndex, sliceIndexNotNone, hcz, pure, EStateM.pure]
    have hcz' := hcz
    simp [isCompact] at hcz'
    have hneg : ¬ iz < -PyLean.ssizeMax := by unfold PyLean.ssizeMax; omega
    by_cases h0 : iz = 0
    · subst h0
      simp only [PyLean.RangeSlice.sliceUnpack, optOf, clamp_compact 0 hcz] at hu
      simp [Except.bind, throw, throwThe, MonadExcept.throw, MonadExceptOf.throw, Except.pure, bind] at hu
    · rcases hx with rfl | ⟨ix, rfl, hcx⟩ <;> rcases hy with rfl | ⟨iy, rfl, hcy⟩ <;>
      simp_all [PyLean.RangeSlice.sliceUnpack, optOf, clamp_compact, sliceUnpack, getObj, bind, EStateM.bind,
        pure, EStateM.pure, Except.bind, Except.pure]

theorem listSliceBody_proven : ListSliceBody := by
  intro e la sa items x y z rt hla hsa
  refine ⟨fun hz => ?_, fun err rt' hz hc => ?_, fun hx hy hz ps hps => ?_⟩
  · subst hz
    have ez : evalSliceIndex e (.int 0) 1 rt = .ok 0 rt := by
      simp [evalSliceIndex, sliceIndexNotNone, isCompact, pure, EStateM.pure]
    have h1 : sliceUnpack e (.ref sa) rt = (valueError "slice step cannot be zero" : RM (Int × Int × Int)) rt := by
      unfold sliceUnpack
      dsimp only
      rw [bind_ok' (getObj_ok hsa)]
      dsimp only
      simp only [show ((Val.int 0) == Val.none) = false from rfl, Bool.false_eq_true, ite_false]
      rw [bind_ok' ez]
      simp only [show ((0 : Int) == 0) = true from rfl, ite_true, valueError]
      rw [raiseS_bind]
    have h2 := congrFun (raiseS_bind "ValueError" "slice step cannot be zero"
      (fun (t : Int × Int × Int) => listSliceWrap (.ref la) t.1 t.2.1 t.2.2)) rt
    unfold listSliceSubscript
    simp only [valueError, bind, EStateM.bind] at h1 h2 ⊢
    rw [h1]; exact h2
  · have hzb : (z == .none) = false := by simpa using hz
    simp [listSliceSubscript, sliceUnpack, getObj, hsa, hzb, evalSliceIndex, hc, bind, EStateM.bind]
  · cases hu : PyLean.RangeSlice.sliceUnpack ⟨optOf x, optOf y, optOf z⟩ with
    | error ex => simp [PyLean.RangeSlice.listSlicePositions, hu, bind, Except.bind] at hps
    | ok t =>
      obtain ⟨st, sp, stp⟩ := t
      unfold listSliceSubscript
      rw [bind_ok' (sliceUnpack_arg e sa x y z rt hsa hx hy hz _ hu)]
      simp only [PyLean.RangeSlice.listSlicePositions, hu, bind, Except.bind] at hps
      unfold listSliceWrap
      simp only [bind, EStateM.bind, getObj, hla, pure, EStateM.pure]
      generalize hadj : PyLean.RangeSlice.adjustIndices items.size st sp stp = adj at hps ⊢
      obtain ⟨s1, s2, len⟩ := adj
      simp only at hps ⊢
      by_cases hl : len ≤ 0
      · simp [hl, pure, Except.pure] at hps; subst hps; simp [hl]
      · by_cases h1 : stp = 1
        · subst h1
          have hs1 : 0 ≤ s1 := by
            have := congrArg (·.1) hadj
            simp [PyLean.RangeSlice.adjustIndices] at this
            rw [← this]; exact adjustOne_nonneg _ _ _ (by omega) (by omega)
          simp [hl, pure, Except.pure] at hps; subst hps
          simp [hl, sliceItems, List.map_map]
          congr 1
          apply List.map_congr_left
          intro i _
          simp only [Function.comp]
          congr 2; omega
        · simp [hl, h1, pure, Except.pure] at hps; subst hps
          simp [hl, h1, sliceStepItems, List.map_map]
          rfl

/-- `_BINARY_OP_SUBSCR_LIST_SLICE` (`:1167-1183`) leaves `_PyList_SliceSubscript(list, sub)` below both
operands and both operands where they were on failure (`ERROR_NO_POP`); on an exact list and a slice
(both guards pass) the macro `BINARY_OP_SUBSCR_LIST_SLICE` (`:1164-1165`) pops both operands after a
success, and it is `BINARY_OP` whenever the object model's `[]` on these operands is
`_PyList_SliceSubscript` (as `GenericSlotsShareBodies` shows of the builtin model's slot). -/
def ListSliceOps : Prop := ∀ (e : Env) (regs : Regs) (rest : List Val) (la sa : Addr) (items : Array Val)
    (x y z : Val), regs.rt.heap[la]? = some (.list items) → regs.rt.heap[sa]? = some (.slice x y z) →
  (∀ v rt', listSliceSubscript e (.ref la) (.ref sa) regs.rt = .ok v rt' →
    _BINARY_OP_SUBSCR_LIST_SLICE e ⟨regs, .ref sa :: .ref la :: rest⟩ =
      .ok () ⟨{ regs with rt := rt' }, .ref sa :: .ref la :: v :: rest⟩ ∧
    BINARY_OP_SUBSCR_LIST_SLICE e ⟨regs, .ref sa :: .ref la :: rest⟩ = .ok () ⟨{ regs with rt := rt' }, v :: rest⟩) ∧
  (∀ err rt', listSliceSubscript e (.ref la) (.ref sa) regs.rt = .error err rt' →
    _BINARY_OP_SUBSCR_LIST_SLICE e ⟨regs, .ref sa :: .ref la :: rest⟩ =
      .error err ⟨{ regs with rt := rt' }, .ref sa :: .ref la :: rest⟩ ∧
    BINARY_OP_SUBSCR_LIST_SLICE e ⟨regs, .ref sa :: .ref la :: rest⟩ =
      .error err ⟨{ regs with rt := rt' }, .ref sa :: .ref la :: rest⟩) ∧
  (e.om.binaryOp e.ctx e.oparg (.ref la) (.ref sa) regs.rt = listSliceSubscript e (.ref la) (.ref sa) regs.rt →
    execOp e .BINARY_OP_SUBSCR_LIST_SLICE ⟨regs, .ref sa :: .ref la :: rest⟩ =
      execOp e .BINARY_OP ⟨regs, .ref sa :: .ref la :: rest⟩)

theorem listSliceOps_proven : ListSliceOps := by
  intro e regs rest la sa items x y z hla hsa
  refine ⟨fun v rt' h => ⟨?_, ?_⟩, fun err rt' h => ⟨?_, ?_⟩, fun hslot => ?_⟩
  · bc_simp [_BINARY_OP_SUBSCR_LIST_SLICE, h]
  · bc_simp [BINARY_OP_SUBSCR_LIST_SLICE, _GUARD_TOS_SLICE, _GUARD_NOS_LIST, notSlice, notList, isExactList,
      hla, hsa, _BINARY_OP_SUBSCR_LIST_SLICE, POP_TOP, h]
  · bc_simp [_BINARY_OP_SUBSCR_LIST_SLICE, h]
  · bc_simp [BINARY_OP_SUBSCR_LIST_SLICE, _GUARD_TOS_SLICE, _GUARD_NOS_LIST, notSlice, notList, isExactList,
      hla, hsa, _BINARY_OP_SUBSCR_LIST_SLICE, h]
  · apply withDeopt_eq; right
    cases h : listSliceSubscript e (.ref la) (.ref sa) regs.rt with
    | ok v rt' =>
      bc_simp [BINARY_OP_SUBSCR_LIST_SLICE, _GUARD_TOS_SLICE, _GUARD_NOS_LIST, notSlice, notList, isExactList,
        hla, hsa, _BINARY_OP_SUBSCR_LIST_SLICE, POP_TOP, h, BINARY_OP, _SPECIALIZE_BINARY_OP, _BINARY_OP, hslot]
    | error err rt' =>
      bc_simp [BINARY_OP_SUBSCR_LIST_SLICE, _GUARD_TOS_SLICE, _GUARD_NOS_LIST, notSlice, notList, isExactList,
        hla, hsa, _BINARY_OP_SUBSCR_LIST_SLICE, h, BINARY_OP, _SPECIALIZE_BINARY_OP, _BINARY_OP, hslot]

end PyLean.Bytecode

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

/-! ## The lookups

A pass over the entries compares only those with the hash (`do_lookup`, `set_do_lookup` meet the
others only as slots of the probe sequence, which the model has no layout for). -/

section Probe
variable (eq : Val → RM Bool) (dv : Val) (h : Int) (d : DictObj) (rt : Rt)

theorem getDict_ref {a : Addr} (ha : rt.heap[a]? = some (.dict d)) : getDict (.ref a) rt = .ok d rt := by
  simp [getDict, bind, EStateM.bind, getObj, ha, pure, EStateM.pure]

theorem entry_some {xs : Array DictEntry} {i i0 : Nat} {e0 : DictEntry} (h0 : xs[i0]? = some e0) (hi : i ≤ i0) :
    ∃ e, xs[i]? = some e := by
  have := (Array.getElem?_eq_some_iff.1 h0).1
  exact ⟨xs[i]'(by omega), Array.getElem?_eq_getElem (by omega)⟩

/-- A live pass over entries none of which has the hash compares nothing and finds nothing. -/
theorem probe_miss (hd : getDict dv rt = .ok d rt) :
    ∀ n i, (∀ (j : Nat) (e : DictEntry), i ≤ j → d.entries[j]? = some e → e.hash ≠ h) → d.entries.size - i < n →
      dictProbeLive eq dv h n i rt = .ok (some none) rt := by
  intro n
  induction n with
  | zero => intro i _ hn; omega
  | succ n ih =>
    intro i hno hn
    cases he : d.entries[i]? with
    | none => simp [dictProbeLive, bind, EStateM.bind, hd, he, pure, EStateM.pure]
    | some e =>
      have hne : (e.hash == h) = false := by simpa using hno i e (Nat.le_refl _) he
      have hi : i < d.entries.size := (Array.getElem?_eq_some_iff.1 he).1
      have := ih (i + 1) (fun j e' hj he' => hno j e' (by omega) he') (by omega)
      simp [dictProbeLive, bind, EStateM.bind, hd, he, hne, this]

/-- A live pass skips the entries before the first one with the hash, comparing nothing. -/
theorem probe_skip (hd : getDict dv rt = .ok d rt) (i0 : Nat) (e0 : DictEntry)
    (h0 : d.entries[i0]? = some e0) :
    ∀ n i, i ≤ i0 → (∀ (j : Nat) (e : DictEntry), i ≤ j → j < i0 → d.entries[j]? = some e → e.hash ≠ h) → i0 - i < n →
      dictProbeLive eq dv h n i rt = dictProbeLive eq dv h (n - (i0 - i)) i0 rt := by
  intro n
  induction n with
  | zero => intro i _ _ hn; omega
  | succ n ih =>
    intro i hi hno hn
    by_cases hii : i = i0
    · subst hii; simp
    · obtain ⟨e, he⟩ := entry_some h0 hi
      have hne : (e.hash == h) = false := by simpa using hno i e (Nat.le_refl _) (by omega) he
      have := ih (i + 1) (by omega) (fun j e' hj hj' he' => hno j e' (by omega) hj' he') (by omega)
      have hn' : n - (i0 - (i + 1)) = n + 1 - (i0 - i) := by omega
      rw [hn'] at this
      simp [dictProbeLive, bind, EStateM.bind, hd, he, hne, this]

theorem findLive_miss (hd : getDict dv rt = .ok d rt) (hno : ∀ (j : Nat) (e : DictEntry), d.entries[j]? = some e → e.hash ≠ h)
    (fuel : Nat) (hf : 0 < fuel) : dictFindLive eq dv h fuel rt = .ok none rt := by
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  have := probe_miss eq dv h d rt hd (d.entries.size + dictProbeFuel) 0 (fun j e _ he => hno j e he)
    (by unfold dictProbeFuel; omega)
  simp [dictFindLive, bind, EStateM.bind, hd, this, pure, EStateM.pure]

/-- The live lookup on a dict that no comparison changes: the first entry with the hash whose key
compares equal, the comparison made with the stored key, in order. -/
theorem findLive_at (hd : getDict dv rt = .ok d rt) (i0 : Nat) (e0 : DictEntry)
    (h0 : d.entries[i0]? = some e0) (hh : e0.hash = h)
    (hpre : ∀ (j : Nat) (e : DictEntry), j < i0 → d.entries[j]? = some e → e.hash ≠ h) (fuel : Nat) (hf : 0 < fuel) :
    (∀ rt', eq e0.key rt = .ok true rt' → getDict dv rt' = .ok d rt' →
      d.entries.findIdx? (fun (e' : DictEntry) => e'.key == e0.key) = some i0 →
      dictFindLive eq dv h fuel rt = .ok (some i0) rt') ∧
    (∀ err rt', eq e0.key rt = .error err rt' → dictFindLive eq dv h fuel rt = .error err rt') := by
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  have hsz := (Array.getElem?_eq_some_iff.1 h0).1
  have hp := probe_skip eq dv h d rt hd i0 e0 h0 (d.entries.size + dictProbeFuel) 0 (Nat.zero_le _)
    (fun j e _ hj he => hpre j e hj he) (by unfold dictProbeFuel; omega)
  obtain ⟨m, hm⟩ : ∃ m, d.entries.size + dictProbeFuel - (i0 - 0) = m + 1 :=
    ⟨d.entries.size + dictProbeFuel - i0 - 1, by unfold dictProbeFuel; omega⟩
  rw [hm] at hp
  have hb : (e0.hash == h) = true := by simp [hh]
  constructor
  · intro rt' he hd' hidx
    simp [dictFindLive, bind, EStateM.bind, hd, hp, dictProbeLive, h0, hb, he, hd', hidx, pure, EStateM.pure]
  · intro err rt' he
    simp [dictFindLive, bind, EStateM.bind, hd, hp, dictProbeLive, h0, hb, he]

theorem find_go_miss : ∀ n i, (∀ (j : Nat) (e : DictEntry), i ≤ j → d.entries[j]? = some e → e.hash ≠ h) →
    dictFind.go eq d h n i rt = .ok none rt := by
  intro n
  induction n with
  | zero => intro i _; simp [dictFind.go, pure, EStateM.pure]
  | succ n ih =>
    intro i hno
    cases he : d.entries[i]? with
    | none => simp [dictFind.go, he, pure, EStateM.pure]
    | some e =>
      have hne : (e.hash == h) = false := by simpa using hno i e (Nat.le_refl _) he
      have := ih (i + 1) (fun j e' hj he' => hno j e' (by omega) he')
      simp [dictFind.go, he, hne, this]

theorem find_go_skip (i0 : Nat) (e0 : DictEntry) (h0 : d.entries[i0]? = some e0) :
    ∀ n i, i ≤ i0 → (∀ (j : Nat) (e : DictEntry), i ≤ j → j < i0 → d.entries[j]? = some e → e.hash ≠ h) → i0 - i < n →
      dictFind.go eq d h n i rt = dictFind.go eq d h (n - (i0 - i)) i0 rt := by
  intro n
  induction n with
  | zero => intro i _ _ hn; omega
  | succ n ih =>
    intro i hi hno hn
    by_cases hii : i = i0
    · subst hii; simp
    · obtain ⟨e, he⟩ := entry_some h0 hi
      have hne : (e.hash == h) = false := by simpa using hno i e (Nat.le_refl _) (by omega) he
      have := ih (i + 1) (by omega) (fun j e' hj hj' he' => hno j e' (by omega) hj' he') (by omega)
      have hn' : n - (i0 - (i + 1)) = n + 1 - (i0 - i) := by omega
      rw [hn'] at this
      simp [dictFind.go, he, hne, this]

theorem find_miss (hno : ∀ (j : Nat) (e : DictEntry), d.entries[j]? = some e → e.hash ≠ h) : dictFind eq d h rt = .ok none rt :=
  find_go_miss eq h d rt _ 0 (fun j e _ he => hno j e he)

theorem find_at (i0 : Nat) (e0 : DictEntry) (h0 : d.entries[i0]? = some e0) (hh : e0.hash = h)
    (hpre : ∀ (j : Nat) (e : DictEntry), j < i0 → d.entries[j]? = some e → e.hash ≠ h) :
    (∀ rt', eq e0.key rt = .ok true rt' → dictFind eq d h rt = .ok (some i0) rt') ∧
    (∀ err rt', eq e0.key rt = .error err rt' → dictFind eq d h rt = .error err rt') := by
  have hsz := (Array.getElem?_eq_some_iff.1 h0).1
  have hp := find_go_skip eq h d rt i0 e0 h0 d.entries.size 0 (Nat.zero_le _)
    (fun j e _ hj he => hpre j e hj he) (by omega)
  obtain ⟨m, hm⟩ : ∃ m, d.entries.size - (i0 - 0) = m + 1 := ⟨d.entries.size - i0 - 1, by omega⟩
  rw [hm] at hp
  have hb : (e0.hash == h) = true := by simp [hh]
  constructor
  · intro rt' he
    simp [dictFind, hp, dictFind.go, h0, hb, bind, EStateM.bind, he, pure, EStateM.pure]
  · intro err rt' he
    simp [dictFind, hp, dictFind.go, h0, hb, bind, EStateM.bind, he]

end Probe

/-- `PyObject_RichCompareBool(startkey, key, Py_EQ)` on the key itself is true and calls nothing. -/
theorem eqBool_self (om : ObjModel) (ctx : Ctx) (k : Val) (rt : Rt) : eqBool om ctx k k rt = .ok true rt := by
  simp [eqBool, pure, EStateM.pure]

/-- On two different objects it is `__eq__` with the stored key on the left, then its truth. -/
theorem eqBool_ne (om : ObjModel) (ctx : Ctx) (a b : Val) (rt : Rt) (hne : a ≠ b) :
    eqBool om ctx a b rt = (do om.isTrue ctx (← om.richCompare ctx a b 2)) rt := by
  simp [eqBool, hne]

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

/-- What `dict_unhashable_type` names the container (`Objects/dictobject.c:2451-2456`). -/
def keyWord (fr : Bool) : String := if fr then "frozendict key" else "dict key"

theorem storage_any (fr : Bool) (d : DictObj) (a : Addr) (rt : Rt) (h : rt.heap[a]? = some (anyDictObj fr d)) :
    anyDictStorage (.ref a) rt = .ok (.ref a, fr) rt := by
  cases fr <;> simp_all [anyDictObj, anyDictStorage, bind, EStateM.bind, getObj, pure, EStateM.pure]

theorem storage_inst (fr : Bool) (d : DictObj) (a b : Addr) (i : InstObj) (rt : Rt)
    (h : rt.heap[a]? = some (.inst i)) (hb : i.base = .ref b) (hd : rt.heap[b]? = some (anyDictObj fr d)) :
    anyDictStorage (.ref a) rt = .ok (.ref b, fr) rt := by
  cases fr <;> simp_all [anyDictObj, anyDictStorage, anyDictBase, bind, EStateM.bind, getObj, pure, EStateM.pure]

/-- The lookup `_PyDict_SubscriptKnownHash` makes, on the storage `.ref b` of kind `fr` holding `d`
in `rt`: nothing found when no entry has the hash; the value of the first entry with the hash when
it holds the key itself; the error of `stored == key` when it holds another key. -/
theorem lookup_cases (om : ObjModel) (ctx : Ctx) (b : Addr) (fr : Bool) (d : DictObj) (k : Val) (hv : Int)
    (rt : Rt) (hd : rt.heap[b]? = some (anyDictObj fr d)) :
    ((∀ (j : Nat) (e : DictEntry), d.entries[j]? = some e → e.hash ≠ hv) →
      anyDictLookup om ctx (.ref b) fr k hv rt = .ok none rt) ∧
    (∀ i0 e0, d.entries[i0]? = some e0 → e0.hash = hv → e0.key = k →
      d.entries.findIdx? (fun (e' : DictEntry) => e'.key == k) = some i0 →
      (∀ (j : Nat) (e : DictEntry), j < i0 → d.entries[j]? = some e → e.hash ≠ hv) →
      anyDictLookup om ctx (.ref b) fr k hv rt = .ok (some e0.value) rt) ∧
    (∀ i0 e0 err rt', d.entries[i0]? = some e0 → e0.hash = hv → e0.key ≠ k →
      (∀ (j : Nat) (e : DictEntry), j < i0 → d.entries[j]? = some e → e.hash ≠ hv) →
      om.richCompare ctx e0.key k 2 rt = .error err rt' →
      anyDictLookup om ctx (.ref b) fr k hv rt = .error err rt') := by
  have hrf : 0 < dictRestartFuel := by unfold dictRestartFuel; omega
  refine ⟨fun hno => ?_, fun i0 e0 h0 hh hk hidx hpre => ?_, fun i0 e0 err rt' h0 hh hk hpre hc => ?_⟩
  · cases fr
    · have hg := getDict_ref d rt (by simpa [anyDictObj] using hd)
      have := findLive_miss (fun k' => eqBool om ctx k' k) (.ref b) hv d rt hg hno _ hrf
      simp [anyDictLookup, dictLookupKnown, bind, EStateM.bind, this, pure, EStateM.pure]
    · have := find_miss (fun k' => eqBool om ctx k' k) hv d rt hno
      simp_all [anyDictObj, anyDictLookup, bind, EStateM.bind, getObj, pure, EStateM.pure]
  · subst hk
    have he := eqBool_self om ctx e0.key rt
    cases fr
    · have hg := getDict_ref d rt (by simpa [anyDictObj] using hd)
      have := (findLive_at (fun k' => eqBool om ctx k' e0.key) (.ref b) hv d rt hg i0 e0 h0 hh hpre _ hrf).1
        rt he hg hidx
      simp [anyDictLookup, dictLookupKnown, bind, EStateM.bind, this, hg, h0, pure, EStateM.pure]
    · have := (find_at (fun k' => eqBool om ctx k' e0.key) hv d rt i0 e0 h0 hh hpre).1 rt he
      simp_all [anyDictObj, anyDictLookup, bind, EStateM.bind, getObj, pure, EStateM.pure]
  · have he : eqBool om ctx e0.key k rt = .error err rt' := by
      rw [eqBool_ne om ctx _ _ rt hk]; simp [bind, EStateM.bind, hc]
    cases fr
    · have hg := getDict_ref d rt (by simpa [anyDictObj] using hd)
      have := (findLive_at (fun k' => eqBool om ctx k' k) (.ref b) hv d rt hg i0 e0 h0 hh hpre _ hrf).2
        err rt' he
      simp [anyDictLookup, dictLookupKnown, bind, EStateM.bind, this]
    · have := (find_at (fun k' => eqBool om ctx k' k) hv d rt i0 e0 h0 hh hpre).2 err rt' he
      simp_all [anyDictObj, anyDictLookup, bind, EStateM.bind, getObj]

theorem exact_any (fr : Bool) (d : DictObj) (a : Addr) (rt : Rt) (h : rt.heap[a]? = some (anyDictObj fr d)) :
    isExactAnyDict (.ref a) rt = .ok true rt := by
  cases fr <;> simp_all [anyDictObj, isExactAnyDict, bind, EStateM.bind, getObj, pure, EStateM.pure]

theorem exact_inst (a : Addr) (i : InstObj) (rt : Rt) (h : rt.heap[a]? = some (.inst i)) :
    isExactAnyDict (.ref a) rt = .ok false rt := by
  simp_all [isExactAnyDict, bind, EStateM.bind, getObj, pure, EStateM.pure]

/-- `_PyDict_Subscript` (`Objects/dictobject.c:3785-3794`) with `_PyDict_SubscriptKnownHash`
(`:3755-3783`) on an exact dict (`fr = false`) or frozendict (`fr = true`) at `a`, for every object
model and key: `hash(key)` first (it may run code: the dict is read again afterwards); an exact
`TypeError` from it becomes `TypeError("cannot use '<qualname>' as a dict key (<str(e)>)")`, with
`frozendict key` for a frozendict, and any other exception is re-raised; with no entry of that hash,
`KeyError(key)` with the key as the only argument (an exact dict or frozendict has no `__missing__`
lookup); the first entry with the hash answers its value when it holds the key itself; when it holds
another key, `stored == key` is asked with the stored key on the left and its error is the result. -/
def DictSubscriptBody : Prop := ∀ (om : ObjModel) (ctx : Ctx) (a : Addr) (k : Val) (fr : Bool)
    (d : DictObj) (rt : Rt), rt.heap[a]? = some (anyDictObj fr d) →
  (∀ ev rt' m q rt'', om.hash ctx k rt = .error (.exc ev) rt' → typeOf ev rt' = .ok (.cls "TypeError") rt' →
    om.str ctx ev rt' = .ok (.str m) rt'' → typeQualName k rt'' = .ok q rt'' →
    dictSubscript om ctx (.ref a) k rt = (typeError s!"cannot use '{q}' as a {keyWord fr} ({m})" : RM Val) rt'') ∧
  (∀ ev rt' t, om.hash ctx k rt = .error (.exc ev) rt' → typeOf ev rt' = .ok t rt' → t ≠ .cls "TypeError" →
    dictSubscript om ctx (.ref a) k rt = .error (.exc ev) rt') ∧
  (∀ hv rt' d', om.hash ctx k rt = .ok hv rt' → rt'.heap[a]? = some (anyDictObj fr d') →
    (∀ (j : Nat) (e : DictEntry), d'.entries[j]? = some e → e.hash ≠ hv) →
    dictSubscript om ctx (.ref a) k rt = (do raiseVal (← newExc (.cls "KeyError") [k]) : RM Val) rt') ∧
  (∀ hv rt' d' i0 e0, om.hash ctx k rt = .ok hv rt' → rt'.heap[a]? = some (anyDictObj fr d') →
    d'.entries[i0]? = some e0 → e0.hash = hv → e0.key = k →
    d'.entries.findIdx? (fun (e' : DictEntry) => e'.key == k) = some i0 →
    (∀ (j : Nat) (e : DictEntry), j < i0 → d'.entries[j]? = some e → e.hash ≠ hv) →
    dictSubscript om ctx (.ref a) k rt = .ok e0.value rt') ∧
  (∀ hv rt' d' i0 e0 err rt'', om.hash ctx k rt = .ok hv rt' → rt'.heap[a]? = some (anyDictObj fr d') →
    d'.entries[i0]? = some e0 → e0.hash = hv → e0.key ≠ k →
    (∀ (j : Nat) (e : DictEntry), j < i0 → d'.entries[j]? = some e → e.hash ≠ hv) →
    om.richCompare ctx e0.key k 2 rt' = .error err rt'' →
    dictSubscript om ctx (.ref a) k rt = .error err rt'')

theorem dictSubscriptBody_proven : DictSubscriptBody := by
  intro om ctx a k fr d rt ha
  have hs := storage_any fr d a rt ha
  refine ⟨fun ev rt' m q rt'' hh ht hstr hq => ?_, fun ev rt' t hh ht hne => ?_,
    fun hv rt' d' hh ha' hno => ?_, fun hv rt' d' i0 e0 hh ha' h0 he hk hidx hpre => ?_,
    fun hv rt' d' i0 e0 err rt'' hh ha' h0 he hk hpre hc => ?_⟩
  · unfold dictSubscript; rw [bind_ok' hs]
    exact hashFor_typeError om ctx _ k _ rt rt' rt'' ev m q hh ht hstr hq
  · unfold dictSubscript; rw [bind_ok' hs]
    exact hashFor_other om ctx _ k _ rt rt' ev t hh ht hne
  all_goals
    unfold dictSubscript; rw [bind_ok' hs]; simp only []
    rw [hashFor_ok om ctx _ k _ rt rt' hv hh]
    unfold dictSubscriptKnownHash
    rw [bind_ok' (storage_any fr d' a rt' ha')]
    simp only []
    have L := lookup_cases om ctx a fr d' k hv rt' ha'
  · rw [bind_ok' (L.1 hno)]; dsimp only
    rw [bind_ok' (exact_any fr d' a rt' ha')]
    simp
  · rw [bind_ok' (L.2.1 i0 e0 h0 he hk hidx hpre)]
    simp [pure, EStateM.pure]
  · rw [bind_err' (L.2.2 i0 e0 err rt'' h0 he hk hpre hc)]

/-- `_PyDict_SubscriptKnownHash` on an instance of a subclass of dict (`fr = false`) or frozendict
(`fr = true`) whose storage is at `b`: the message of a failed `hash()` names a frozendict for a
frozendict subclass (`PyFrozenDict_Check`); a found key answers its value; a missing key looks up
`__missing__` on the type (`_PyObject_LookupSpecial`, `:3768-3769`) and returns its call with the key
(a method found unbound gets `self` first), propagates the lookup's error, and without one raises
`KeyError(key)`. -/
def DictSubscriptSubclass : Prop := ∀ (om : ObjModel) (ctx : Ctx) (a b : Addr) (k : Val) (i : InstObj)
    (fr : Bool) (d : DictObj) (rt : Rt),
  rt.heap[a]? = some (.inst i) → i.base = .ref b → rt.heap[b]? = some (anyDictObj fr d) →
  (∀ ev rt' m q rt'', om.hash ctx k rt = .error (.exc ev) rt' → typeOf ev rt' = .ok (.cls "TypeError") rt' →
    om.str ctx ev rt' = .ok (.str m) rt'' → typeQualName k rt'' = .ok q rt'' →
    dictSubscript om ctx (.ref a) k rt = (typeError s!"cannot use '{q}' as a {keyWord fr} ({m})" : RM Val) rt'') ∧
  (∀ hv rt' d', om.hash ctx k rt = .ok hv rt' → rt'.heap[a]? = some (.inst i) →
    rt'.heap[b]? = some (anyDictObj fr d') →
    ((∀ i0 e0, d'.entries[i0]? = some e0 → e0.hash = hv → e0.key = k →
      d'.entries.findIdx? (fun (e' : DictEntry) => e'.key == k) = some i0 →
      (∀ (j : Nat) (e : DictEntry), j < i0 → d'.entries[j]? = some e → e.hash ≠ hv) →
      dictSubscript om ctx (.ref a) k rt = .ok e0.value rt') ∧
    ((∀ (j : Nat) (e : DictEntry), d'.entries[j]? = some e → e.hash ≠ hv) →
      (∀ m s rt'', om.lookupSpecial ctx (.ref a) "__missing__" rt' = .ok (some (m, s)) rt'' →
        dictSubscript om ctx (.ref a) k rt = om.call ctx m (if s == .null then [k] else [s, k]) [] rt'') ∧
      (∀ rt'', om.lookupSpecial ctx (.ref a) "__missing__" rt' = .ok none rt'' →
        dictSubscript om ctx (.ref a) k rt = (do raiseVal (← newExc (.cls "KeyError") [k]) : RM Val) rt'') ∧
      (∀ err rt'', om.lookupSpecial ctx (.ref a) "__missing__" rt' = .error err rt'' →
        dictSubscript om ctx (.ref a) k rt = .error err rt''))))

theorem dictSubscriptSubclass_proven : DictSubscriptSubclass := by
  intro om ctx a b k i fr d rt ha hb hd
  have hs := storage_inst fr d a b i rt ha hb hd
  refine ⟨fun ev rt' m q rt'' hh ht hstr hq => ?_, fun hv rt' d' hh ha' hd' => ?_⟩
  · unfold dictSubscript; rw [bind_ok' hs]
    exact hashFor_typeError om ctx _ k _ rt rt' rt'' ev m q hh ht hstr hq
  have L := lookup_cases om ctx b fr d' k hv rt' hd'
  have hs' := storage_inst fr d' a b i rt' ha' hb hd'
  have pre : dictSubscript om ctx (.ref a) k rt = dictSubscriptKnownHash om ctx (.ref a) k hv rt' := by
    unfold dictSubscript; rw [bind_ok' hs]; simp only []
    rw [hashFor_ok om ctx _ k _ rt rt' hv hh]
  rw [pre]
  refine ⟨fun i0 e0 h0 he hk hidx hpre => ?_, fun hno => ⟨fun m s rt'' hl => ?_, fun rt'' hl => ?_,
    fun err rt'' hl => ?_⟩⟩
  · unfold dictSubscriptKnownHash; rw [bind_ok' hs']; simp only []
    rw [bind_ok' (L.2.1 i0 e0 h0 he hk hidx hpre)]
    simp [pure, EStateM.pure]
  all_goals
    unfold dictSubscriptKnownHash; rw [bind_ok' hs']; simp only []
    rw [bind_ok' (L.1 hno)]; dsimp only
    rw [bind_ok' (exact_inst a i rt' ha')]
    simp [bind, EStateM.bind, hl, pure, EStateM.pure]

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

/-- The runtime after `insertdict` appended `key: value` with hash `hv` to the dict `d` at `b`: a new
keys version. -/
def dictAppended (rt : Rt) (b : Addr) (d : DictObj) (hv : Int) (k v : Val) : Rt :=
  { rt with nextVersion := rt.nextVersion + 1, heap := rt.heap.setIfInBounds b (.dict { entries := d.entries.push { hash := hv, key := k, value := v }, version := rt.nextVersion }) }

/-- The runtime after `insertdict` replaced the value of entry `i0` of the dict `d` at `b` by `v`. -/
def dictReplaced (rt : Rt) (b : Addr) (d : DictObj) (i0 : Nat) (v : Val) : Rt :=
  { rt with heap := rt.heap.setIfInBounds b (.dict { d with entries := d.entries.modify i0 (fun e => { e with value := v }) }) }

/-- `_PyDict_SetItem_Take2(self, key, value)` (`Objects/dictobject.c:2748-2770`) on a dict or an
instance of a dict subclass, for every object model: `hash(key)` first; an exact `TypeError` from it
becomes `TypeError("cannot use '<qualname>' as a dict key (<str(e)>)")` and any other exception is
re-raised; then `insertdict` on the storage as `hash()` left it: with no entry of that hash a new entry
is appended and the keys version changes; when the first entry with the hash holds the key itself its
value is replaced in place and nothing else changes; when it holds another key, `stored == key` is
asked, stored key on the left, and its error is the result with nothing stored. -/
def DictStoreBody : Prop := ∀ (om : ObjModel) (ctx : Ctx) (a b : Addr) (k v : Val) (d : DictObj) (rt : Rt),
  DictAt rt a b false d →
  (∀ ev rt' m q rt'', om.hash ctx k rt = .error (.exc ev) rt' → typeOf ev rt' = .ok (.cls "TypeError") rt' →
    om.str ctx ev rt' = .ok (.str m) rt'' → typeQualName k rt'' = .ok q rt'' →
    dictSetItemTake2 om ctx (.ref a) k v rt = (typeError s!"cannot use '{q}' as a {keyWord false} ({m})" : RM Unit) rt'') ∧
  (∀ ev rt' t, om.hash ctx k rt = .error (.exc ev) rt' → typeOf ev rt' = .ok t rt' → t ≠ .cls "TypeError" →
    dictSetItemTake2 om ctx (.ref a) k v rt = .error (.exc ev) rt') ∧
  (∀ hv rt' d', om.hash ctx k rt = .ok hv rt' → rt'.heap[b]? = some (.dict d') →
    (∀ (j : Nat) (e : DictEntry), d'.entries[j]? = some e → e.hash ≠ hv) →
    dictSetItemTake2 om ctx (.ref a) k v rt = .ok () (dictAppended rt' b d' hv k v)) ∧
  (∀ hv rt' d' i0 e0, om.hash ctx k rt = .ok hv rt' → rt'.heap[b]? = some (.dict d') →
    d'.entries[i0]? = some e0 → e0.hash = hv → e0.key = k →
    d'.entries.findIdx? (fun (e' : DictEntry) => e'.key == k) = some i0 →
    (∀ (j : Nat) (e : DictEntry), j < i0 → d'.entries[j]? = some e → e.hash ≠ hv) →
    dictSetItemTake2 om ctx (.ref a) k v rt = .ok () (dictReplaced rt' b d' i0 v)) ∧
  (∀ hv rt' d' i0 e0 err rt'', om.hash ctx k rt = .ok hv rt' → rt'.heap[b]? = some (.dict d') →
    d'.entries[i0]? = some e0 → e0.hash = hv → e0.key ≠ k →
    (∀ (j : Nat) (e : DictEntry), j < i0 → d'.entries[j]? = some e → e.hash ≠ hv) →
    om.richCompare ctx e0.key k 2 rt' = .error err rt'' →
    dictSetItemTake2 om ctx (.ref a) k v rt = .error err rt'')

theorem dictStoreBody_proven : DictStoreBody := by
  intro om ctx a b k v d rt hat
  have hs := storage_at hat
  have hrf : 0 < dictRestartFuel := by unfold dictRestartFuel; omega
  refine ⟨fun ev rt' m q rt'' hh ht hstr hq => ?_, fun ev rt' t hh ht hne => ?_,
    fun hv rt' d' hh hd' hno => ?_, fun hv rt' d' i0 e0 hh hd' h0 he hk hidx hpre => ?_,
    fun hv rt' d' i0 e0 err rt'' hh hd' h0 he hk hpre hc => ?_⟩
  · unfold dictSetItemTake2; rw [bind_ok' hs]; dsimp only
    exact hashFor_typeError om ctx _ k _ rt rt' rt'' ev m q hh ht hstr hq
  · unfold dictSetItemTake2; rw [bind_ok' hs]; dsimp only
    exact hashFor_other om ctx _ k _ rt rt' ev t hh ht hne
  all_goals
    unfold dictSetItemTake2; rw [bind_ok' hs]; simp only []
    rw [hashFor_ok om ctx _ k _ rt rt' hv hh]
    unfold dictInsertKnown
    have hg := getDict_ref d' rt' hd'
  · rw [bind_ok' (findLive_miss (fun k' => eqBool om ctx k' k) (.ref b) hv d' rt' hg hno _ hrf), bind_ok' hg]
    simp [dictInsertAt, freshVersion, putDict, setObj, bind, EStateM.bind, pure, EStateM.pure, dictAppended]
  · subst hk
    rw [bind_ok' ((findLive_at (fun k' => eqBool om ctx k' e0.key) (.ref b) hv d' rt' hg i0 e0 h0 he hpre _ hrf).1
      rt' (eqBool_self om ctx e0.key rt') hg hidx), bind_ok' hg]
    simp [dictInsertAt, putDict, setObj, dictReplaced]
  · have hq : eqBool om ctx e0.key k rt' = .error err rt'' := by
      rw [eqBool_ne om ctx _ _ rt' hk]; simp [bind, EStateM.bind, hc]
    rw [bind_err' ((findLive_at (fun k' => eqBool om ctx k' k) (.ref b) hv d' rt' hg i0 e0 h0 he hpre _ hrf).2
      err rt'' hq)]

/-- `PyDict_Contains` (`dict_contains`, `Objects/dictobject.c:5235-5256`, with
`_PyDict_Contains_KnownHash`, `:5271-5291`) on a dict, frozendict or instance of a subclass of either,
for every object model: `hash(key)` first, its exact `TypeError` reformatted naming a dict or
frozendict key and any other exception re-raised; then the lookup in the storage as `hash()` left
it: false with no entry of that hash, true when the first entry with the hash holds the key itself,
and the error of `stored == key` (stored key on the left) when it holds another. -/
def DictContainsBody : Prop := ∀ (om : ObjModel) (ctx : Ctx) (a b : Addr) (k : Val) (fr : Bool) (d : DictObj)
    (rt : Rt), DictAt rt a b fr d →
  (∀ ev rt' m q rt'', om.hash ctx k rt = .error (.exc ev) rt' → typeOf ev rt' = .ok (.cls "TypeError") rt' →
    om.str ctx ev rt' = .ok (.str m) rt'' → typeQualName k rt'' = .ok q rt'' →
    anyDictContains om ctx (.ref a) k rt = (typeError s!"cannot use '{q}' as a {keyWord fr} ({m})" : RM Bool) rt'') ∧
  (∀ ev rt' t, om.hash ctx k rt = .error (.exc ev) rt' → typeOf ev rt' = .ok t rt' → t ≠ .cls "TypeError" →
    anyDictContains om ctx (.ref a) k rt = .error (.exc ev) rt') ∧
  (∀ hv rt' d', om.hash ctx k rt = .ok hv rt' → rt'.heap[b]? = some (anyDictObj fr d') →
    (∀ (j : Nat) (e : DictEntry), d'.entries[j]? = some e → e.hash ≠ hv) →
    anyDictContains om ctx (.ref a) k rt = .ok false rt') ∧
  (∀ hv rt' d' i0 e0, om.hash ctx k rt = .ok hv rt' → rt'.heap[b]? = some (anyDictObj fr d') →
    d'.entries[i0]? = some e0 → e0.hash = hv → e0.key = k →
    d'.entries.findIdx? (fun (e' : DictEntry) => e'.key == k) = some i0 →
    (∀ (j : Nat) (e : DictEntry), j < i0 → d'.entries[j]? = some e → e.hash ≠ hv) →
    anyDictContains om ctx (.ref a) k rt = .ok true rt') ∧
  (∀ hv rt' d' i0 e0 err rt'', om.hash ctx k rt = .ok hv rt' → rt'.heap[b]? = some (anyDictObj fr d') →
    d'.entries[i0]? = some e0 → e0.hash = hv → e0.key ≠ k →
    (∀ (j : Nat) (e : DictEntry), j < i0 → d'.entries[j]? = some e → e.hash ≠ hv) →
    om.richCompare ctx e0.key k 2 rt' = .error err rt'' →
    anyDictContains om ctx (.ref a) k rt = .error err rt'')

theorem dictContainsBody_proven : DictContainsBody := by
  intro om ctx a b k fr d rt hat
  have hs := storage_at hat
  refine ⟨fun ev rt' m q rt'' hh ht hstr hq => ?_, fun ev rt' t hh ht hne => ?_,
    fun hv rt' d' hh hd' hno => ?_, fun hv rt' d' i0 e0 hh hd' h0 he hk hidx hpre => ?_,
    fun hv rt' d' i0 e0 err rt'' hh hd' h0 he hk hpre hc => ?_⟩
  · unfold anyDictContains; rw [bind_ok' hs]; dsimp only
    exact hashFor_typeError om ctx _ k _ rt rt' rt'' ev m q hh ht hstr hq
  · unfold anyDictContains; rw [bind_ok' hs]; dsimp only
    exact hashFor_other om ctx _ k _ rt rt' ev t hh ht hne
  all_goals
    unfold anyDictContains; rw [bind_ok' hs]; simp only []
    rw [hashFor_ok om ctx _ k _ rt rt' hv hh]
    have L := lookup_cases om ctx b fr d' k hv rt' hd'
  · rw [bind_ok' (L.1 hno)]; simp [pure, EStateM.pure]
  · rw [bind_ok' (L.2.1 i0 e0 h0 he hk hidx hpre)]; simp [pure, EStateM.pure]
  · rw [bind_err' (L.2.2 i0 e0 err rt'' h0 he hk hpre hc)]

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

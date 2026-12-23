import PyLean.Bytecode.SpecClassFunc
import PyLean.Bytecode.SpecCallGeneric

/-!
`super` attribute loads and the calls of non-Python callables in `Python/bytecodes.c`
(CPython 3.15.2): `_LOAD_SUPER_ATTR`/`LOAD_SUPER_ATTR` (with the zero-argument `super()` that reads
the current frame, `super_init_without_args`), `LOAD_SUPER_ATTR_ATTR`, `LOAD_SUPER_ATTR_METHOD`
(`_GUARD_LOAD_SUPER_ATTR_METHOD` + `_LOAD_SUPER_ATTR_METHOD`), the tier-2 `_GUARD_NOS_TYPE_VERSION`,
and `CALL_NON_PY_GENERAL`, `CALL_KW_NON_PY`, `CALL_EX_NON_PY_GENERAL` with their guards.

For every object model: calling `global_super`, `PyObject_GetAttr`, `_PySuper_Lookup`,
`PyObject_Vectorcall` and `PyObject_Call` are the model's slots, which may run Python code, change
the heap and raise. A specialized form that exits (`EXIT_IF`) is stated as the generic instruction on
the same state, which is what the restart at the family's generic form does.
-/

namespace PyLean.Bytecode

open Uop

/-- `PyType_Check(v)`: a builtin type or a class object. -/
def TypeObj (rt : Rt) (v : Val) : Prop := (∃ n, v = .cls n) ∨ ∃ a cl, v = .ref a ∧ rt.heap[a]? = some (.cls cl)

theorem isType_of {rt : Rt} {v : Val} (h : TypeObj rt v) : isType v rt = .ok true rt := by
  rcases h with ⟨n, rfl⟩ | ⟨a, cl, rfl, ha⟩
  · simp [isType, pure, EStateM.pure]
  · simp [isType, getObj, ha, bind, EStateM.bind, pure, EStateM.pure]

theorem isType_not {rt : Rt} {v : Val} (hl : Live rt v) (h : ¬ TypeObj rt v) : isType v rt = .ok false rt := by
  cases v with
  | cls n => exact absurd (Or.inl ⟨n, rfl⟩) h
  | ref a =>
    obtain ⟨o, ho⟩ := live_obj hl
    cases o with
    | cls cl => exact absurd (Or.inr ⟨a, cl, rfl, ho⟩) h
    | _ => simp [isType, getObj, ho, bind, EStateM.bind, pure, EStateM.pure]
  | _ => simp [isType, pure, EStateM.pure]

/-- Object work run from an instruction body, as the register file sees it. -/
def liftRes (regs : Regs) : EStateM.Result Err Rt Val → EStateM.Result Err Regs Val
  | .ok v rt => .ok v { regs with rt := rt }
  | .error x rt => .error x { regs with rt := rt }

/-! ## `super_init_without_args` -/

/-- `i` is the first free variable slot (from `PyUnstable_Code_GetFirstFree(co)`) named
`__class__`, the one the loop of `Objects/typeobject.c:12957-12987` stops at. -/
def ClassSlot (co : Code) (i : Nat) : Prop :=
  firstFree co ≤ i ∧ i < co.nlocalsplus ∧ co.localsplusnames.getD i "" = "__class__" ∧
  ∀ j, firstFree co ≤ j → j < i → co.localsplusnames.getD j "" ≠ "__class__"

theorem find_range'_some (p : Nat → Bool) : ∀ (len ff i : Nat), ff ≤ i → i < ff + len → p i = true →
    (∀ j, ff ≤ j → j < i → p j = false) → (List.range' ff len).find? p = some i
  | 0, ff, i, h1, h2, _, _ => by omega
  | len + 1, ff, i, h1, h2, hp, hb => by
    rw [List.range'_succ, List.find?_cons]
    by_cases hi : i = ff
    · subst hi; simp [hp]
    · have hf : p ff = false := hb ff (Nat.le_refl _) (by omega)
      simp only [hf]
      exact find_range'_some p len (ff + 1) i (by omega) (by omega) hp (fun j hj1 hj2 => hb j (by omega) hj2)

theorem find_range'_none (p : Nat → Bool) (len ff : Nat) (h : ∀ j, ff ≤ j → j < ff + len → p j = false) :
    (List.range' ff len).find? p = none := by
  rw [List.find?_eq_none]
  intro j hj
  rw [List.mem_range'_1] at hj
  simpa using h j hj.1 hj.2

theorem classSlot_find {co : Code} {i : Nat} (h : ClassSlot co i) :
    (List.range' (firstFree co) (co.nlocalsplus - firstFree co)).find?
      (fun j => co.localsplusnames.getD j "" == "__class__") = some i := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact find_range'_some _ _ _ _ h1 (by omega) (by simp [h3]) (fun j hj1 hj2 => by simpa using h4 j hj1 hj2)

/-- The first argument of `super_init_without_args` (`Objects/typeobject.c:12935-12953`): the first
local itself, or, when local 0 is a cell variable (`CO_FAST_CELL`), the contents of its cell, an
empty cell raising `RuntimeError('super(): arg[0] deleted')`. -/
def SuperFirstArgRules : Prop := ∀ (co : Code) (first : Val) (rt : Rt),
  (co.localspluskinds.getD 0 0 &&& coFastCell = 0 → superFirstArg co first rt = .ok first rt) ∧
  (co.localspluskinds.getD 0 0 &&& coFastCell ≠ 0 → ∀ fa w, first = .ref fa → rt.heap[fa]? = some (.cell w) →
    (w ≠ .null → superFirstArg co first rt = .ok w rt) ∧
    (w = .null → ∀ x rt', (raiseS "RuntimeError" "super(): arg[0] deleted" : RM Unit) rt = .error x rt' →
      superFirstArg co first rt = .error x rt'))

theorem superFirstArgRules_proven : SuperFirstArgRules := by
  intro co first rt
  refine ⟨fun hk => ?_, fun hk fa w hfa hw => ⟨fun hn => ?_, fun hn x rt' hr => ?_⟩⟩
  · simp only [Array.getD_eq_getD_getElem?] at hk
    bc_simp [superFirstArg, hk]
  · simp only [Array.getD_eq_getD_getElem?] at hk
    subst hfa
    bc_simp [superFirstArg, hk, cellGet, hw, hn]
  · simp only [Array.getD_eq_getD_getElem?] at hk
    subst hfa hn
    bc_simp [superFirstArg, hk, cellGet, hw, hr]

/-- The `__class__` search of `super_init_without_args` (`Objects/typeobject.c:12955-12993`) over the
current frame's locals `fast`: with `i` the first free variable slot named `__class__`
(`ClassSlot`), a `NULL` slot raises `RuntimeError('super(): bad __class__ cell')`; a cell holding a
type gives that type; an empty cell raises `'super(): empty __class__ cell'`; contents that are not
a type raise `'super(): __class__ is not a type (%s)'` with their type's `tp_name`, unshortened.
With no free variable named `__class__` it raises `'super(): __class__ cell not found'`. -/
def SuperClassCellRules : Prop := ∀ (co : Code) (fast : Array Val) (rt : Rt),
  ((∀ j, firstFree co ≤ j → j < co.nlocalsplus → co.localsplusnames.getD j "" ≠ "__class__") →
    ∀ x rt', (raiseS "RuntimeError" "super(): __class__ cell not found" : RM Val) rt = .error x rt' →
    superClassCell co fast rt = .error x rt') ∧
  (∀ i, ClassSlot co i →
    (fast.getD i .null = .null → ∀ x rt', (raiseS "RuntimeError" "super(): bad __class__ cell" : RM Unit) rt = .error x rt' →
      superClassCell co fast rt = .error x rt') ∧
    (∀ ca t, fast.getD i .null = .ref ca → rt.heap[ca]? = some (.cell t) →
      (TypeObj rt t → superClassCell co fast rt = .ok t rt) ∧
      (t = .null → ∀ x rt', (raiseS "RuntimeError" "super(): empty __class__ cell" : RM Unit) rt = .error x rt' →
        superClassCell co fast rt = .error x rt') ∧
      (t ≠ .null → Live rt t → ¬ TypeObj rt t → ∀ n rt1 x rt2, tpName t rt = .ok n rt1 →
        (raiseS "RuntimeError" s!"super(): __class__ is not a type ({n})" : RM Unit) rt1 = .error x rt2 →
        superClassCell co fast rt = .error x rt2)))

theorem superClassCellRules_proven : SuperClassCellRules := by
  intro co fast rt
  refine ⟨fun hnone x rt' hr => ?_, fun i hi => ⟨fun hn x rt' hr => ?_, fun ca t hca ht => ⟨fun htt => ?_,
    fun hn x rt' hr => ?_, fun hn hl hnt n rt1 x rt2 htn hr => ?_⟩⟩⟩
  · have hf : (List.range' (firstFree co) (co.nlocalsplus - firstFree co)).find?
        (fun j => co.localsplusnames.getD j "" == "__class__") = none :=
      find_range'_none _ _ _ (fun j h1 h2 => by simpa using hnone j h1 (by omega))
    simp only [superClassCell, bind, EStateM.bind, hf]
    exact hr
  all_goals have hf := classSlot_find hi
  all_goals simp only [Array.getD_eq_getD_getElem?] at hf
  · simp only [Array.getD_eq_getD_getElem?] at hn
    bc_simp [superClassCell, hf, hn, hr]
  all_goals simp only [Array.getD_eq_getD_getElem?] at hca
  · have htb : t ≠ .null := by rcases htt with ⟨n, rfl⟩ | ⟨a, cl, rfl, _⟩ <;> simp
    have hit := isType_of htt
    bc_simp [superClassCell, hf, hca, isCell, cellGet, ht, htb, hit]
  · subst hn
    bc_simp [superClassCell, hf, hca, isCell, cellGet, ht, hr]
  · have hit := isType_not hl hnt
    bc_simp [superClassCell, hf, hca, isCell, cellGet, ht, hn, hit, htn, hr]

/-- `super_init_without_args` (`Objects/typeobject.c:12919-12998`) on the code `co` and locals
`fast` of the current frame: `co_argcount == 0` raises `RuntimeError('super(): no arguments')`
(`:12923-12927`); a `NULL` first local raises `'super(): arg[0] deleted'` (`:12930-12934`);
otherwise the first argument (`SuperFirstArgRules`), then `__class__` (`SuperClassCellRules`), each
failure propagating, and the pair `(type, first argument)`. -/
def SuperInitRules : Prop := ∀ (co : Code) (fast : Array Val) (rt : Rt),
  (co.argcount = 0 → ∀ x rt', (raiseS "RuntimeError" "super(): no arguments" : RM Unit) rt = .error x rt' →
    superInitWithoutArgs co fast rt = .error x rt') ∧
  (co.argcount ≠ 0 → fast.getD 0 .null = .null →
    ∀ x rt', (raiseS "RuntimeError" "super(): arg[0] deleted" : RM Unit) rt = .error x rt' →
    superInitWithoutArgs co fast rt = .error x rt') ∧
  (co.argcount ≠ 0 → fast.getD 0 .null ≠ .null →
    (∀ x rt', superFirstArg co (fast.getD 0 .null) rt = .error x rt' →
      superInitWithoutArgs co fast rt = .error x rt') ∧
    (∀ obj rt1, superFirstArg co (fast.getD 0 .null) rt = .ok obj rt1 →
      (∀ x rt2, superClassCell co fast rt1 = .error x rt2 → superInitWithoutArgs co fast rt = .error x rt2) ∧
      (∀ t rt2, superClassCell co fast rt1 = .ok t rt2 → superInitWithoutArgs co fast rt = .ok (t, obj) rt2)))

theorem superInitRules_proven : SuperInitRules := by
  intro co fast rt
  refine ⟨fun h0 x rt' hr => ?_, fun h0 hf x rt' hr => ?_, fun h0 hf => ⟨fun x rt' h1 => ?_,
    fun obj rt1 h1 => ⟨fun x rt2 h2 => ?_, fun t rt2 h2 => ?_⟩⟩⟩
  · have hb : (co.argcount == 0) = true := by simpa using h0
    bc_simp [superInitWithoutArgs, hb, hr]
  all_goals have hb : (co.argcount == 0) = false := by simpa using h0
  all_goals simp only [Array.getD_eq_getD_getElem?] at *
  · bc_simp [superInitWithoutArgs, hb, hf, hr]
  · bc_simp [superInitWithoutArgs, hb, hf, h1]
  · bc_simp [superInitWithoutArgs, hb, hf, h1, h2]
  · bc_simp [superInitWithoutArgs, hb, hf, h1, h2]

/-! ## `LOAD_SUPER_ATTR` -/

/-- The call `_LOAD_SUPER_ATTR` makes (`Python/bytecodes.c:2709-2714`, `callGlobalSuper`), on the
code `co` and locals `fast` of the current frame: with `oparg & 2` the object model's call of
`global_super` on `(class, self)`; without it and `global_super` not the `super` type (a shadowing
global, a subclass), the call with no arguments; without it and the `super` type itself,
`super_init_without_args` (`SuperInitRules`), its error propagating, then the call on
`(type, first argument)`. -/
def CallGlobalSuperRules : Prop := ∀ (e : Env) (co : Code) (fast : Array Val) (gs c slf : Val) (rt : Rt),
  (e.oparg &&& 2 ≠ 0 → callGlobalSuper e co fast gs c slf rt = e.om.call e.ctx gs [c, slf] [] rt) ∧
  (e.oparg &&& 2 = 0 → gs ≠ .cls "super" → callGlobalSuper e co fast gs c slf rt = e.om.call e.ctx gs [] [] rt) ∧
  (e.oparg &&& 2 = 0 → gs = .cls "super" →
    (∀ x rt', superInitWithoutArgs co fast rt = .error x rt' → callGlobalSuper e co fast gs c slf rt = .error x rt') ∧
    (∀ t o rt', superInitWithoutArgs co fast rt = .ok (t, o) rt' →
      callGlobalSuper e co fast gs c slf rt = e.om.call e.ctx gs [t, o] [] rt'))

theorem callGlobalSuperRules_proven : CallGlobalSuperRules := by
  intro e co fast gs c slf rt
  refine ⟨fun h2 => ?_, fun h2 hg => ?_, fun h2 hg => ⟨fun x rt' h => ?_, fun t o rt' h => ?_⟩⟩
  · have hb : (e.oparg &&& 2 != 0) = true := by simpa using h2
    simp [callGlobalSuper, hb]
  · have hb : (e.oparg &&& 2 != 0) = false := by simpa using h2
    simp [callGlobalSuper, hb, hg]
  · have hb : (e.oparg &&& 2 != 0) = false := by simpa using h2
    subst hg
    simp [callGlobalSuper, hb, h, bind, EStateM.bind]
  · have hb : (e.oparg &&& 2 != 0) = false := by simpa using h2
    subst hg
    simp [callGlobalSuper, hb, h, bind, EStateM.bind]

/-- `LOAD_SUPER_ATTR oparg` (`Python/bytecodes.c:2740-2743`: `_SPECIALIZE_LOAD_SUPER_ATTR +
_LOAD_SUPER_ATTR + _PUSH_NULL_CONDITIONAL`) on `(global_super, class, self)`, for the plain opcode
(the instrumented one adds monitoring events, not modelled), in a frame whose code is `co`: the call
(`CallGlobalSuperRules`, on this frame's locals), whose error pops the three operands
(`:2731-2732`); then `PyObject_GetAttr(super, co_names[oparg >> 2])` (`:2733-2736`), whose error pops
them too, and whose result replaces them, with a `NULL` above it when `oparg & 1` (the method form). -/
def LoadSuperAttrRules : Prop := ∀ (e : Env) (regs : Regs) (gs c slf : Val) (rest : List Val) (co : Code)
    (name : String),
  e.opcode ≠ .INSTRUMENTED_LOAD_SUPER_ATTR →
  e.P[regs.frame.code]? = some co → co.names[e.oparg >>> 2]? = some name →
  (∀ x rt, callGlobalSuper e co regs.frame.fast gs c slf regs.rt = .error x rt →
    execOp e .LOAD_SUPER_ATTR ⟨regs, slf :: c :: gs :: rest⟩ = .error x ⟨{ regs with rt := rt }, rest⟩) ∧
  (∀ sup rt1, callGlobalSuper e co regs.frame.fast gs c slf regs.rt = .ok sup rt1 →
    (∀ x rt, e.om.getAttr e.ctx sup name rt1 = .error x rt →
      execOp e .LOAD_SUPER_ATTR ⟨regs, slf :: c :: gs :: rest⟩ = .error x ⟨{ regs with rt := rt }, rest⟩) ∧
    (∀ v rt, e.om.getAttr e.ctx sup name rt1 = .ok v rt →
      execOp e .LOAD_SUPER_ATTR ⟨regs, slf :: c :: gs :: rest⟩ =
        .ok () ⟨{ regs with rt := rt }, List.replicate (e.oparg &&& 1) .null ++ v :: rest⟩))

theorem loadSuperAttrRules_proven : LoadSuperAttrRules := by
  intro e regs gs c slf rest co name hop hc hn
  have hob : (e.opcode == .INSTRUMENTED_LOAD_SUPER_ATTR) = false := by simpa using hop
  have hco := getCode_ok (P := e.P) (r := regs) hc
  refine ⟨fun x rt h => ?_, fun sup rt1 h => ⟨fun x rt hx => ?_, fun v rt hv => ?_⟩⟩
  · bc_simp [execOp, LOAD_SUPER_ATTR, _SPECIALIZE_LOAD_SUPER_ATTR, _LOAD_SUPER_ATTR, hob, hco, getFrame, h]
  · bc_simp [execOp, LOAD_SUPER_ATTR, _SPECIALIZE_LOAD_SUPER_ATTR, _LOAD_SUPER_ATTR, hob, hco, getFrame, h,
      getName, getCode, hc, hn, hx]
  · bc_simp [execOp, LOAD_SUPER_ATTR, _SPECIALIZE_LOAD_SUPER_ATTR, _LOAD_SUPER_ATTR, hob, hco, getFrame, h,
      getName, getCode, hc, hn, hv, _PUSH_NULL_CONDITIONAL]

/-- `LOAD_SUPER_ATTR` with the call it makes and `super_init_without_args`, in one statement. -/
def LoadSuperAttrFull : Prop :=
  LoadSuperAttrRules ∧ CallGlobalSuperRules ∧ SuperInitRules ∧ SuperFirstArgRules ∧ SuperClassCellRules
theorem loadSuperAttrFull_proven : LoadSuperAttrFull :=
  ⟨loadSuperAttrRules_proven, callGlobalSuperRules_proven, superInitRules_proven, superFirstArgRules_proven,
    superClassCellRules_proven⟩

theorem superGuardBad_of (rt : Rt) (gs c : Val) (h : gs ≠ .cls "super" ∨ (Live rt c ∧ ¬ TypeObj rt c)) (regs : Regs)
    (hr : regs.rt = rt) : superGuardBad gs c regs = .ok true regs := by
  subst hr
  rcases h with h | ⟨hl, hn⟩
  · have hb : (gs != .cls "super") = true := by simpa using h
    simp [superGuardBad, hb, pure, EStateM.pure]
  · have hi := isType_not hl hn
    by_cases hg : gs = .cls "super"
    · subst hg
      simp [superGuardBad, hi, bind, EStateM.bind, RM.lift, liftM, monadLift, MonadLift.monadLift, pure, EStateM.pure]
    · have hb : (gs != .cls "super") = true := by simpa using hg
      simp [superGuardBad, hb, pure, EStateM.pure]

theorem superGuardBad_ok (regs : Regs) (c : Val) (h : TypeObj regs.rt c) :
    superGuardBad (.cls "super") c regs = .ok false regs := by
  have hi := isType_of h
  simp [superGuardBad, hi, bind, EStateM.bind, RM.lift, liftM, monadLift, MonadLift.monadLift, pure, EStateM.pure]

/-- `LOAD_SUPER_ATTR_ATTR` (`Python/bytecodes.c:2745-2759`) on `(global_super, class, self)`, for
every object model: it exits to `LOAD_SUPER_ATTR` when `global_super` is not the `super` type or
`class` is not a type (`:2751-2752`), and dispatch then runs `LOAD_SUPER_ATTR` on the same state;
otherwise `_PySuper_Lookup(class, self, co_names[oparg >> 2], NULL)` (`:2754-2755`), whose result
replaces the three operands and whose error pops them (`DECREF_INPUTS`, `ERROR_IF`, `:2756-2757`). -/
def LoadSuperAttrAttrRules : Prop := ∀ (e : Env) (regs : Regs) (gs c slf : Val) (rest : List Val),
  ((gs ≠ .cls "super" ∨ (Live regs.rt c ∧ ¬ TypeObj regs.rt c)) →
    Deopts (LOAD_SUPER_ATTR_ATTR e ⟨regs, slf :: c :: gs :: rest⟩) ∧
    execOp e .LOAD_SUPER_ATTR_ATTR ⟨regs, slf :: c :: gs :: rest⟩ =
      execOp e .LOAD_SUPER_ATTR ⟨regs, slf :: c :: gs :: rest⟩) ∧
  (gs = .cls "super" → TypeObj regs.rt c → ∀ co name, e.P[regs.frame.code]? = some co →
    co.names[e.oparg >>> 2]? = some name →
    (∀ a w rt, e.om.superLookup e.ctx c slf name false regs.rt = .ok (a, w) rt →
      LOAD_SUPER_ATTR_ATTR e ⟨regs, slf :: c :: gs :: rest⟩ = .ok () ⟨{ regs with rt := rt }, a :: rest⟩) ∧
    (∀ x rt, e.om.superLookup e.ctx c slf name false regs.rt = .error x rt →
      LOAD_SUPER_ATTR_ATTR e ⟨regs, slf :: c :: gs :: rest⟩ = .error x ⟨{ regs with rt := rt }, rest⟩))

theorem loadSuperAttrAttrRules_proven : LoadSuperAttrAttrRules := by
  intro e regs gs c slf rest
  refine ⟨fun hbad => ?_, fun hg ht co name hc hn => ⟨fun a w rt h => ?_, fun x rt h => ?_⟩⟩
  · have hb := superGuardBad_of regs.rt gs c hbad regs rfl
    have hd : Deopts (LOAD_SUPER_ATTR_ATTR e ⟨regs, slf :: c :: gs :: rest⟩) := by
      simp [Deopts, LOAD_SUPER_ATTR_ATTR, guardTop, peekN, bind, EStateM.bind, BM.lift, hb, deoptIf, throw,
        throwThe, MonadExcept.throw, EStateM.throw, MonadExceptOf.throw]
    obtain ⟨s', hs'⟩ := hd
    exact ⟨⟨s', hs'⟩, by simp only [execOp]; exact withDeopt_of_deopt hs'⟩
  all_goals subst hg
  all_goals have hb := superGuardBad_ok regs c ht
  · bc_simp [LOAD_SUPER_ATTR_ATTR, hb, getName, getCode, hc, hn, h]
  · bc_simp [LOAD_SUPER_ATTR_ATTR, hb, getName, getCode, hc, hn, h]

/-- `LOAD_SUPER_ATTR_METHOD` (`Python/bytecodes.c:2761-2765`: `_GUARD_LOAD_SUPER_ATTR_METHOD +
_LOAD_SUPER_ATTR_METHOD`) on `(global_super, class, self)`, for every object model: the guard exits
to `LOAD_SUPER_ATTR` as `LOAD_SUPER_ATTR_ATTR`'s does (`:2774-2780`); otherwise
`_PySuper_Lookup(class, self, co_names[oparg >> 2], p)` with `p` the method-found flag exactly when
`Py_TYPE(self)->tp_getattro == PyObject_GenericGetAttr` (the model's `genericGetattr`,
`:2794-2795`); its error keeps every operand (`ERROR_NO_POP`, `:2797-2799`); its result `attr`
replaces them, with `self` above it when a method was found and `NULL` otherwise (`:2800-2806`). -/
def LoadSuperAttrMethodRules : Prop := ∀ (e : Env) (regs : Regs) (gs c slf : Val) (rest : List Val),
  ((gs ≠ .cls "super" ∨ (Live regs.rt c ∧ ¬ TypeObj regs.rt c)) →
    Deopts (LOAD_SUPER_ATTR_METHOD e ⟨regs, slf :: c :: gs :: rest⟩) ∧
    execOp e .LOAD_SUPER_ATTR_METHOD ⟨regs, slf :: c :: gs :: rest⟩ =
      execOp e .LOAD_SUPER_ATTR ⟨regs, slf :: c :: gs :: rest⟩) ∧
  (gs = .cls "super" → TypeObj regs.rt c → ∀ co name, e.P[regs.frame.code]? = some co →
    co.names[e.oparg >>> 2]? = some name →
    (∀ x rt, e.om.genericGetattr slf regs.rt = .error x rt →
      LOAD_SUPER_ATTR_METHOD e ⟨regs, slf :: c :: gs :: rest⟩ =
        .error x ⟨{ regs with rt := rt }, slf :: c :: gs :: rest⟩) ∧
    (∀ g rt0, e.om.genericGetattr slf regs.rt = .ok g rt0 →
      (∀ a found rt, e.om.superLookup e.ctx c slf name g rt0 = .ok (a, found) rt →
        LOAD_SUPER_ATTR_METHOD e ⟨regs, slf :: c :: gs :: rest⟩ =
          .ok () ⟨{ regs with rt := rt }, (if found then slf else .null) :: a :: rest⟩) ∧
      (∀ x rt, e.om.superLookup e.ctx c slf name g rt0 = .error x rt →
        LOAD_SUPER_ATTR_METHOD e ⟨regs, slf :: c :: gs :: rest⟩ =
          .error x ⟨{ regs with rt := rt }, slf :: c :: gs :: rest⟩)))

theorem loadSuperAttrMethodRules_proven : LoadSuperAttrMethodRules := by
  intro e regs gs c slf rest
  refine ⟨fun hbad => ?_, fun hg ht co name hc hn => ⟨fun x rt h => ?_, fun g rt0 h0 =>
    ⟨fun a found rt h => ?_, fun x rt h => ?_⟩⟩⟩
  · have hb := superGuardBad_of regs.rt gs c hbad regs rfl
    have hd : Deopts (LOAD_SUPER_ATTR_METHOD e ⟨regs, slf :: c :: gs :: rest⟩) := by
      simp [Deopts, LOAD_SUPER_ATTR_METHOD, _GUARD_LOAD_SUPER_ATTR_METHOD, guardTop, peekN, bind, EStateM.bind,
        BM.lift, hb, deoptIf, throw, throwThe, MonadExcept.throw, EStateM.throw, MonadExceptOf.throw]
    obtain ⟨s', hs'⟩ := hd
    exact ⟨⟨s', hs'⟩, by simp only [execOp]; exact withDeopt_of_deopt hs'⟩
  all_goals subst hg
  all_goals have hb := superGuardBad_ok regs c ht
  · bc_simp [LOAD_SUPER_ATTR_METHOD, _GUARD_LOAD_SUPER_ATTR_METHOD, _LOAD_SUPER_ATTR_METHOD, hb, getName,
      getCode, hc, hn, h]
  · cases found <;>
    bc_simp [LOAD_SUPER_ATTR_METHOD, _GUARD_LOAD_SUPER_ATTR_METHOD, _LOAD_SUPER_ATTR_METHOD, hb, getName,
      getCode, hc, hn, h0, h]
  · bc_simp [LOAD_SUPER_ATTR_METHOD, _GUARD_LOAD_SUPER_ATTR_METHOD, _LOAD_SUPER_ATTR_METHOD, hb, getName,
      getCode, hc, hn, h0, h]

/-! ## Calls of non-Python callables -/

/-- `PyFunction_Check(c)` (exact `function` type). -/
def IsFunc (rt : Rt) (c : Val) : Prop := ∃ a fo, c = .ref a ∧ rt.heap[a]? = some (.func fo)
/-- `Py_TYPE(c) == &PyMethod_Type`. -/
def IsMethod (rt : Rt) (c : Val) : Prop := ∃ a f s, c = .ref a ∧ rt.heap[a]? = some (.method f s)

theorem notPyGuard (regs : Regs) (stack : List Val) (n : Nat) (c : Val) (tl : List Val)
    (hpk : peekN n ⟨regs, stack⟩ = .ok (c :: tl) ⟨regs, stack⟩) (hc : Live regs.rt c) :
    let g : M Unit := guardTop n fun
      | c :: _ => do
        if ← (isFunction c : RM Bool) then pure true
        else return (← (methodParts c : RM _)).isSome
      | _ => fault "arity"
    (IsFunc regs.rt c ∨ IsMethod regs.rt c → g ⟨regs, stack⟩ = .error .deopt ⟨regs, stack⟩) ∧
    (¬ IsFunc regs.rt c → ¬ IsMethod regs.rt c → g ⟨regs, stack⟩ = .ok () ⟨regs, stack⟩) := by
  intro g
  simp only [g, guardTop, bind, EStateM.bind, hpk]
  constructor
  · rintro (⟨a, fo, rfl, ho⟩ | ⟨a, f, s, rfl, ho⟩)
    · bc_simp [isFunction, ho]
    · bc_simp [isFunction, methodParts, ho]
  · intro hf hm
    cases c with
    | ref a =>
      obtain ⟨o, ho⟩ := live_obj hc
      cases o with
      | func fo => exact absurd ⟨a, fo, rfl, ho⟩ hf
      | method f s => exact absurd ⟨a, f, s, rfl, ho⟩ hm
      | _ => bc_simp [isFunction, methodParts, ho]
    | _ => bc_simp [isFunction, methodParts]

theorem checkNotPy (e : Env) (regs : Regs) (stack : List Val) (c : Val) (tl : List Val)
    (hpk : peekN (e.oparg + 2) ⟨regs, stack⟩ = .ok (c :: tl) ⟨regs, stack⟩) (hc : Live regs.rt c) :
    (IsFunc regs.rt c ∨ IsMethod regs.rt c → _CHECK_IS_NOT_PY_CALLABLE e ⟨regs, stack⟩ = .error .deopt ⟨regs, stack⟩) ∧
    (¬ IsFunc regs.rt c → ¬ IsMethod regs.rt c → _CHECK_IS_NOT_PY_CALLABLE e ⟨regs, stack⟩ = .ok () ⟨regs, stack⟩) :=
  notPyGuard regs stack _ c tl hpk hc

theorem checkNotPyKw (e : Env) (regs : Regs) (stack : List Val) (c : Val) (tl : List Val)
    (hpk : peekN (e.oparg + 3) ⟨regs, stack⟩ = .ok (c :: tl) ⟨regs, stack⟩) (hc : Live regs.rt c) :
    (IsFunc regs.rt c ∨ IsMethod regs.rt c → _CHECK_IS_NOT_PY_CALLABLE_KW e ⟨regs, stack⟩ = .error .deopt ⟨regs, stack⟩) ∧
    (¬ IsFunc regs.rt c → ¬ IsMethod regs.rt c → _CHECK_IS_NOT_PY_CALLABLE_KW e ⟨regs, stack⟩ = .ok () ⟨regs, stack⟩) :=
  notPyGuard regs stack _ c tl hpk hc

/-- The generic result taken through `withDeopt`: when the specialized form's result is the generic
form's on every outcome, dispatch gives that outcome. -/
theorem withDeopt_same {m g : M Unit} {s : St} (h : m s = g s) : withDeopt m g s = g s := by
  unfold withDeopt; rw [h]; split <;> simp_all

/-- `CALL_NON_PY_GENERAL` (`Python/bytecodes.c:4569-4575`: `_CHECK_IS_NOT_PY_CALLABLE +
_CALL_NON_PY_GENERAL + _CHECK_PERIODIC_AT_END`; `_RECORD_CALLABLE` is tier 2 only) on
`(callable, self_or_null, args)`, `args` in call order with `len(args) = oparg`, for every object
model: it exits when the callable is exactly a function or a bound method (`:4541-4545`), and
dispatch runs `CALL`; otherwise `_Py_VectorCall_StackRefSteal(callable, [self] + args, NULL)`
(`:4547-4567`), whose result replaces the operands before `_CHECK_PERIODIC_AT_END` and whose error
pops them. Either way dispatch gives what `CALL` gives on the same state. -/
def CallNonPyRules : Prop := ∀ (e : Env) (regs : Regs) (c self : Val) (args rest : List Val),
  args.length = e.oparg → Live regs.rt c →
  (IsFunc regs.rt c ∨ IsMethod regs.rt c →
    Deopts (CALL_NON_PY_GENERAL e ⟨regs, args.reverse ++ self :: c :: rest⟩)) ∧
  (¬ IsFunc regs.rt c → ¬ IsMethod regs.rt c →
    (∀ v rt, e.om.call e.ctx c (withSelf self args) [] regs.rt = .ok v rt →
      CALL_NON_PY_GENERAL e ⟨regs, args.reverse ++ self :: c :: rest⟩ =
        _CHECK_PERIODIC_AT_END e ⟨{ regs with rt := rt }, v :: rest⟩) ∧
    (∀ x rt, e.om.call e.ctx c (withSelf self args) [] regs.rt = .error x rt →
      CALL_NON_PY_GENERAL e ⟨regs, args.reverse ++ self :: c :: rest⟩ = .error x ⟨{ regs with rt := rt }, rest⟩)) ∧
  ((IsMethod regs.rt c → self ≠ .null) →
    execOp e .CALL_NON_PY_GENERAL ⟨regs, args.reverse ++ self :: c :: rest⟩ =
      execOp e .CALL ⟨regs, args.reverse ++ self :: c :: rest⟩)

theorem callNonPyRules_proven : CallNonPyRules := by
  intro e regs c self args rest hlen hc
  have hpk := callStack_peek regs c self args rest e.oparg hlen
  have hpp := callStack_pop regs c self args rest e.oparg hlen
  have hbad := checkNotPy e regs _ c _ hpk hc
  have hD : IsFunc regs.rt c ∨ IsMethod regs.rt c →
      Deopts (CALL_NON_PY_GENERAL e ⟨regs, args.reverse ++ self :: c :: rest⟩) := by
    intro h
    have hb := hbad.1 h
    exact ⟨_, by simp only [CALL_NON_PY_GENERAL, bind, EStateM.bind]; rw [hb]⟩
  have hOk : ¬ IsFunc regs.rt c → ¬ IsMethod regs.rt c →
      (∀ v rt, e.om.call e.ctx c (withSelf self args) [] regs.rt = .ok v rt →
        CALL_NON_PY_GENERAL e ⟨regs, args.reverse ++ self :: c :: rest⟩ =
          _CHECK_PERIODIC_AT_END e ⟨{ regs with rt := rt }, v :: rest⟩) ∧
      (∀ x rt, e.om.call e.ctx c (withSelf self args) [] regs.rt = .error x rt →
        CALL_NON_PY_GENERAL e ⟨regs, args.reverse ++ self :: c :: rest⟩ = .error x ⟨{ regs with rt := rt }, rest⟩) := by
    intro hf hm
    have hb := hbad.2 hf hm
    refine ⟨fun v rt hv => ?_, fun x rt hx => ?_⟩
    · simp only [CALL_NON_PY_GENERAL, bind, EStateM.bind]
      rw [hb]
      simp [pure, EStateM.pure, _CALL_NON_PY_GENERAL, callNonPy, stk, hpp, bind, EStateM.bind, BM.lift, RM.lift,
        liftM, monadLift, MonadLift.monadLift, hv, pushAll]
    · simp only [CALL_NON_PY_GENERAL, bind, EStateM.bind]
      rw [hb]
      simp [pure, EStateM.pure, _CALL_NON_PY_GENERAL, callNonPy, stk, hpp, bind, EStateM.bind, BM.lift, RM.lift,
        liftM, monadLift, MonadLift.monadLift, hx]
  refine ⟨hD, hOk, fun hk => ?_⟩
  simp only [execOp]
  by_cases h : IsFunc regs.rt c ∨ IsMethod regs.rt c
  · obtain ⟨s', hs'⟩ := hD h
    exact withDeopt_of_deopt hs'
  · have hf : ¬ IsFunc regs.rt c := fun h' => h (Or.inl h')
    have hm : ¬ IsMethod regs.rt c := fun h' => h (Or.inr h')
    have hG := callGenericRules_proven e regs c self args rest hlen hc
    have hk' : ∀ a f s, c = .ref a → regs.rt.heap[a]? = some (.method f s) → self ≠ .null :=
      fun a f s hca ho => absurd ⟨a, f, s, hca, ho⟩ hm
    apply withDeopt_same
    cases hr : e.om.call e.ctx c (withSelf self args) [] regs.rt with
    | ok v rt =>
      rw [(hOk hf hm).1 v rt hr]
      exact ((hG.2.2 hf hk').1 v rt hr).symm
    | error x rt =>
      rw [(hOk hf hm).2 x rt hr]
      exact ((hG.2.2 hf hk').2 x rt hr).symm

/-- `CALL_KW_NON_PY` (`Python/bytecodes.c:5608-5613`: `_CHECK_IS_NOT_PY_CALLABLE_KW + _CALL_KW_NON_PY
+ _CHECK_PERIODIC_AT_END`) on `(callable, self_or_null, args, kwnames)`, `args` in call order with
`len(args) = oparg` (the keyword values last), for every object model: it exits when the callable is
exactly a function or a bound method (`:5578-5582`), and dispatch runs `CALL_KW`; otherwise
`_Py_VectorCall_StackRefSteal(callable, [self] + args, kwnames)` (`:5585-5606`), whose result
replaces the operands before `_CHECK_PERIODIC_AT_END` and whose error pops them. On success that is
`CALL_KW`'s result followed by the periodic check, which `CALL_KW` itself (`:5565-5569`) lacks; on
error it is `CALL_KW`'s error. -/
def CallKwNonPyRules : Prop := ∀ (e : Env) (regs : Regs) (c self kwv : Val) (args rest : List Val)
    (kw : List String),
  args.length = e.oparg → Live regs.rt c → kwNames kwv regs.rt = .ok kw regs.rt →
  (IsFunc regs.rt c ∨ IsMethod regs.rt c →
    Deopts (CALL_KW_NON_PY e ⟨regs, kwv :: (args.reverse ++ self :: c :: rest)⟩) ∧
    execOp e .CALL_KW_NON_PY ⟨regs, kwv :: (args.reverse ++ self :: c :: rest)⟩ =
      execOp e .CALL_KW ⟨regs, kwv :: (args.reverse ++ self :: c :: rest)⟩) ∧
  (¬ IsFunc regs.rt c → ¬ IsMethod regs.rt c →
    (∀ v rt, e.om.call e.ctx c (withSelf self args) kw regs.rt = .ok v rt →
      CALL_KW_NON_PY e ⟨regs, kwv :: (args.reverse ++ self :: c :: rest)⟩ =
        _CHECK_PERIODIC_AT_END e ⟨{ regs with rt := rt }, v :: rest⟩ ∧
      execOp e .CALL_KW ⟨regs, kwv :: (args.reverse ++ self :: c :: rest)⟩ = .ok () ⟨{ regs with rt := rt }, v :: rest⟩) ∧
    (∀ x rt, e.om.call e.ctx c (withSelf self args) kw regs.rt = .error x rt →
      CALL_KW_NON_PY e ⟨regs, kwv :: (args.reverse ++ self :: c :: rest)⟩ =
        .error x ⟨{ regs with rt := rt }, rest⟩ ∧
      execOp e .CALL_KW ⟨regs, kwv :: (args.reverse ++ self :: c :: rest)⟩ = .error x ⟨{ regs with rt := rt }, rest⟩))

theorem callKwNonPyRules_proven : CallKwNonPyRules := by
  intro e regs c self kwv args rest kw hlen hc hkw
  have hpk := kwStack_peek e regs c self kwv args rest hlen
  have hpp := kwStack_pop e regs c self kwv args rest hlen
  have hbad := checkNotPyKw e regs _ c _ hpk hc
  refine ⟨fun h => ?_, fun hf hm => ?_⟩
  · have hb := hbad.1 h
    have hd : Deopts (CALL_KW_NON_PY e ⟨regs, kwv :: (args.reverse ++ self :: c :: rest)⟩) :=
      ⟨_, by simp only [CALL_KW_NON_PY, bind, EStateM.bind]; rw [hb]⟩
    obtain ⟨s', hs'⟩ := hd
    exact ⟨⟨s', hs'⟩, by simp only [execOp]; exact withDeopt_of_deopt hs'⟩
  · have hb := hbad.2 hf hm
    have hG := callKwGenericRules_proven e regs c self kwv args rest kw hlen hc hkw
    have hk' : ∀ a f s, c = .ref a → regs.rt.heap[a]? = some (.method f s) → self ≠ .null :=
      fun a f s hca ho => absurd ⟨a, f, s, hca, ho⟩ hm
    have hnf : ¬ ∃ a fo, c = .ref a ∧ regs.rt.heap[a]? = some (.func fo) := hf
    refine ⟨fun v rt hv => ⟨?_, (hG.2.2 hnf hk').1 v rt hv⟩, fun x rt hx => ⟨?_, (hG.2.2 hnf hk').2 x rt hx⟩⟩
    · simp only [CALL_KW_NON_PY, bind, EStateM.bind]
      rw [hb]
      simp [pure, EStateM.pure, _CALL_KW_NON_PY, stk, hpp, bind, EStateM.bind, BM.lift, RM.lift, liftM, monadLift,
        MonadLift.monadLift, dropLast_snoc, getLastD_snoc, hkw, hv, pushAll]
    · simp only [CALL_KW_NON_PY, bind, EStateM.bind]
      rw [hb]
      simp [pure, EStateM.pure, _CALL_KW_NON_PY, stk, hpp, bind, EStateM.bind, BM.lift, RM.lift, liftM, monadLift,
        MonadLift.monadLift, dropLast_snoc, getLastD_snoc, hkw, hx]

/-- `CALL_EX_NON_PY_GENERAL` (`Python/bytecodes.c:5794-5799`: `_CHECK_IS_NOT_PY_CALLABLE_EX +
_MAKE_CALLARGS_A_TUPLE + _CALL_FUNCTION_EX_NON_PY_GENERAL + _CHECK_PERIODIC_AT_END`) on
`(func, NULL, callargs, kwargs)`, for every object model. It exits when `func` is exactly a function
(`:5773-5776`; the model's functions all have `vectorcall == _PyFunction_Vectorcall`), before
`callargs` is converted, and dispatch runs `CALL_FUNCTION_EX`. Otherwise `_MAKE_CALLARGS_A_TUPLE`
(`:5620-5635`): a non-iterable raises `TypeError("Value after * must be an iterable, not T")` and a
failing `tuple()` propagates, both keeping every operand; a converted tuple continues as the
instruction on the stack holding it. With an exact tuple, `PyObject_Call(func, callargs, kwargs)`
(`:5778-5792`), whose result replaces the operands before `_CHECK_PERIODIC_AT_END` and whose error
pops them, which is what `CALL_FUNCTION_EX` does with a callable that is not a function. -/
def CallExNonPyRules : Prop := ∀ (e : Env) (regs : Regs) (f n ca kw : Val) (rest : List Val),
  Live regs.rt f → Live regs.rt ca →
  (IsFunc regs.rt f →
    Deopts (CALL_EX_NON_PY_GENERAL e ⟨regs, kw :: ca :: n :: f :: rest⟩) ∧
    execOp e .CALL_EX_NON_PY_GENERAL ⟨regs, kw :: ca :: n :: f :: rest⟩ =
      execOp e .CALL_FUNCTION_EX ⟨regs, kw :: ca :: n :: f :: rest⟩) ∧
  (¬ IsFunc regs.rt f →
    (¬ IsTuple regs.rt ca → ∀ rt0 tn rt1 y rt2, e.om.isIterable ca regs.rt = .ok false rt0 →
      tpName ca rt0 = .ok tn rt1 →
      typeError (α := Unit) s!"Value after * must be an iterable, not {trunc200 tn}" rt1 = .error y rt2 →
      CALL_EX_NON_PY_GENERAL e ⟨regs, kw :: ca :: n :: f :: rest⟩ =
        .error y ⟨{ regs with rt := rt2 }, kw :: ca :: n :: f :: rest⟩) ∧
    (¬ IsTuple regs.rt ca → ∀ rt0, e.om.isIterable ca regs.rt = .ok true rt0 →
      (∀ x rt1, e.om.call e.ctx (.cls "tuple") [ca] [] rt0 = .error x rt1 →
        CALL_EX_NON_PY_GENERAL e ⟨regs, kw :: ca :: n :: f :: rest⟩ =
          .error x ⟨{ regs with rt := rt1 }, kw :: ca :: n :: f :: rest⟩) ∧
      (∀ t rt1, e.om.call e.ctx (.cls "tuple") [ca] [] rt0 = .ok t rt1 → IsTuple rt1 t →
        CALL_EX_NON_PY_GENERAL e ⟨regs, kw :: ca :: n :: f :: rest⟩ =
          (do _CALL_FUNCTION_EX_NON_PY_GENERAL e; _CHECK_PERIODIC_AT_END e)
            ⟨{ regs with rt := rt1 }, kw :: t :: n :: f :: rest⟩)) ∧
    (IsTuple regs.rt ca →
      (∀ v rt, e.om.callDict e.ctx f ca kw regs.rt = .ok v rt →
        CALL_EX_NON_PY_GENERAL e ⟨regs, kw :: ca :: n :: f :: rest⟩ =
          _CHECK_PERIODIC_AT_END e ⟨{ regs with rt := rt }, v :: rest⟩ ∧
        execOp e .CALL_FUNCTION_EX ⟨regs, kw :: ca :: n :: f :: rest⟩ =
          _CHECK_PERIODIC_AT_END e ⟨{ regs with rt := rt }, v :: rest⟩) ∧
      (∀ x rt, e.om.callDict e.ctx f ca kw regs.rt = .error x rt →
        CALL_EX_NON_PY_GENERAL e ⟨regs, kw :: ca :: n :: f :: rest⟩ = .error x ⟨{ regs with rt := rt }, rest⟩ ∧
        execOp e .CALL_FUNCTION_EX ⟨regs, kw :: ca :: n :: f :: rest⟩ = .error x ⟨{ regs with rt := rt }, rest⟩)))

theorem callExNonPy_unguard (e : Env) (regs : Regs) (f n ca kw : Val) (rest : List Val)
    (hff : isFunction f regs.rt = .ok false regs.rt) :
    CALL_EX_NON_PY_GENERAL e ⟨regs, kw :: ca :: n :: f :: rest⟩ =
      (do _MAKE_CALLARGS_A_TUPLE e; _CALL_FUNCTION_EX_NON_PY_GENERAL e; _CHECK_PERIODIC_AT_END e)
        ⟨regs, kw :: ca :: n :: f :: rest⟩ := by
  simp [CALL_EX_NON_PY_GENERAL, _CHECK_IS_NOT_PY_CALLABLE_EX, guardTop, peekN, bind, EStateM.bind, BM.lift,
    RM.lift, liftM, monadLift, MonadLift.monadLift, hff, deoptIf, pure, EStateM.pure]

theorem callExNonPyRules_proven : CallExNonPyRules := by
  intro e regs f n ca kw rest hf hca
  refine ⟨fun h => ?_, fun hnf => ⟨fun hnt rt0 tn rt1 y rt2 hi htn hy => ?_,
    fun hnt rt0 hi => ⟨fun x rt1 hx => ?_, fun t rt1 ht htt => ?_⟩, fun htup => ⟨fun v rt hv => ?_, fun x rt hx => ?_⟩⟩⟩
  · obtain ⟨a, fo, rfl, ho⟩ := h
    have hd : Deopts (CALL_EX_NON_PY_GENERAL e ⟨regs, kw :: ca :: n :: Val.ref a :: rest⟩) := by
      simp [Deopts, CALL_EX_NON_PY_GENERAL, _CHECK_IS_NOT_PY_CALLABLE_EX, guardTop, peekN, bind, EStateM.bind,
        BM.lift, RM.lift, liftM, monadLift, MonadLift.monadLift, isFunction, getObj, ho, pure, EStateM.pure,
        deoptIf, throw, throwThe, MonadExcept.throw, EStateM.throw, MonadExceptOf.throw]
    obtain ⟨s', hs'⟩ := hd
    exact ⟨⟨s', hs'⟩, by simp only [execOp]; exact withDeopt_of_deopt hs'⟩
  all_goals have hff := isFunction_false regs f hf hnf
  all_goals have hg := callExNonPy_unguard e regs f n ca kw rest hff
  · have hn := isExactTuple_not hca hnt
    rw [hg]
    simp [_MAKE_CALLARGS_A_TUPLE, stkK, peekN, bind, EStateM.bind, BM.lift, RM.lift,
      liftM, monadLift, MonadLift.monadLift, hn, checkArgsIterable, hi, htn, hy, pure, EStateM.pure]
  · have hn := isExactTuple_not hca hnt
    rw [hg]
    simp [_MAKE_CALLARGS_A_TUPLE, stkK, peekN, bind, EStateM.bind, BM.lift, RM.lift,
      liftM, monadLift, MonadLift.monadLift, hn, checkArgsIterable, hi, hx, pure, EStateM.pure]
  · have hn := isExactTuple_not hca hnt
    rw [hg]
    simp [_MAKE_CALLARGS_A_TUPLE, stkK, peekN, popN, bind, EStateM.bind, BM.lift, RM.lift,
      liftM, monadLift, MonadLift.monadLift, hn, checkArgsIterable, hi, ht, pure, EStateM.pure, pushAll]
  · have hk := makeCallargs_keep e regs f n ca kw rest htup
    have hG := callFunctionExRules_proven e regs f n ca kw rest hca
    obtain ⟨t, items, hct, ho⟩ := htup
    refine ⟨?_, (hG.2.2 t items hct ho).2 hf hnf |>.1 v rt hv⟩
    rw [hg]
    simp only [bind, EStateM.bind]
    rw [hk]
    simp [_CALL_FUNCTION_EX_NON_PY_GENERAL, stk, exStack_pop, bind, EStateM.bind, BM.lift, RM.lift, liftM,
      monadLift, MonadLift.monadLift, hv, pure, EStateM.pure, pushAll]
  · have hk := makeCallargs_keep e regs f n ca kw rest htup
    have hG := callFunctionExRules_proven e regs f n ca kw rest hca
    obtain ⟨t, items, hct, ho⟩ := htup
    refine ⟨?_, (hG.2.2 t items hct ho).2 hf hnf |>.2 x rt hx⟩
    rw [hg]
    simp only [bind, EStateM.bind]
    rw [hk]
    simp [_CALL_FUNCTION_EX_NON_PY_GENERAL, stk, exStack_pop, bind, EStateM.bind, BM.lift, RM.lift, liftM,
      monadLift, MonadLift.monadLift, hx, pure, EStateM.pure]

end PyLean.Bytecode

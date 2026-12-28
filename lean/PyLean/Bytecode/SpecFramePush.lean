import PyLean.Bytecode.SpecCallPyFast
import PyLean.Bytecode.SpecGen
import PyLean.Bytecode.Props

/-!
The specialized instructions of `Python/bytecodes.c` that push a frame without going through a call:
`SEND_GEN` (`:1724-1745`), `FOR_ITER_GEN` (`:4103-4123`), `LOAD_ATTR_PROPERTY` (`:3056-3077`),
`LOAD_ATTR_GETATTRIBUTE_OVERRIDDEN` (`:3079-3105`) and `CALL_ALLOC_AND_ENTER_INIT` (`:4758-4823`), with their
micro-operations. Each statement is over the function, so that a wrong one can be refused
(`SpecFramePushWrong.lean`).
-/

namespace PyLean.Bytecode

open Uop

/-! ## Generators -/

/-- `EXIT_IF(Py_TYPE(gen) != &PyGen_Type && ...)`, `EXIT_IF(!gen_try_set_executing(gen))`: the exits are not taken. -/
def Resumes (coro : Bool) (rt : Rt) (r : Val) (a : Addr) (g : GenObj) : Prop :=
  r = .ref a ∧ rt.heap[a]? = some (.gen g) ∧ (g.kind = .gen ∨ (coro = true ∧ g.kind = .coro)) ∧ g.frameState < 4

/-- The generator's frame with `v` on its stack. -/
def sentFrame (g : GenObj) (v : Val) : Frame := { g.frame with stack := v :: g.frame.stack }

/-- The registers after the generator was marked `FRAME_EXECUTING` with `v` on its stack, its `gi_exc_state`
put on top of `tstate->exc_info`, and `return_offset` set to `INSTRUCTION_SIZE + oparg`. -/
def genRegs (e : Env) (regs : Regs) (a : Addr) (g : GenObj) (v : Val) : Regs :=
  { regs with
    rt := { regs.rt with
      heap := regs.rt.heap.setIfInBounds a (.gen { g with frameState := 4, frame := sentFrame g v })
      excInfo := g.excValue :: regs.rt.excInfo }
    frame := { regs.frame with returnOffset := instrSize e.opcode + e.oparg } }

/-- The state after `_PUSH_FRAME` of `nf` from registers `r` with the caller's stack `rest`: the caller saved with
that stack, `nf` current, the recursion counter one less, the next instruction the frame's own. -/
def pushedSt (nf : Frame) (r : Regs) (rest : List Val) : St :=
  { regs := { rt := { r.rt with pyRecursionRemaining := r.rt.pyRecursionRemaining - 1 }, frame := nf,
              prev := { r.frame with stack := rest } :: r.prev, next := nf.instrPtr },
    stack := nf.stack }

/-- `_SEND_GEN_FRAME` (`coro := true`, the operands `(receiver, null, v)`, `v` consumed). -/
def SendGenFrameOf (f : Env → M Frame) : Prop := ∀ (e : Env) (regs : Regs) (r n v : Val) (rest : List Val),
  (∀ a g, Resumes true regs.rt r a g →
    f e ⟨regs, v :: n :: r :: rest⟩ = .ok (sentFrame g v) ⟨genRegs e regs a g v, n :: r :: rest⟩) ∧
  (Live regs.rt r → (∀ a g, ¬ Resumes true regs.rt r a g) →
    f e ⟨regs, v :: n :: r :: rest⟩ = .error .deopt ⟨regs, v :: n :: r :: rest⟩)

/-- `_FOR_ITER_GEN_FRAME`: a generator only, `None` is sent, and nothing is consumed. -/
def ForIterGenFrameOf (f : Env → M Frame) : Prop := ∀ (e : Env) (regs : Regs) (it n : Val) (rest : List Val),
  (∀ a g, Resumes false regs.rt it a g →
    f e ⟨regs, n :: it :: rest⟩ = .ok (sentFrame g .none) ⟨genRegs e regs a g .none, n :: it :: rest⟩) ∧
  (Live regs.rt it → (∀ a g, ¬ Resumes false regs.rt it a g) →
    f e ⟨regs, n :: it :: rest⟩ = .error .deopt ⟨regs, n :: it :: rest⟩)

/-- `SEND_GEN`: the exits, else the generator's frame entered; and with recursion budget left it leaves the
state that the generic `SEND` leaves. -/
def SendGenOf (f : Env → M Unit) : Prop := ∀ (e : Env) (regs : Regs) (r n v : Val) (rest : List Val),
  (∀ a g, Resumes true regs.rt r a g →
    f e ⟨regs, v :: n :: r :: rest⟩ = .ok () (pushedSt (sentFrame g v) (genRegs e regs a g v) (n :: r :: rest))) ∧
  (Live regs.rt r → (∀ a g, ¬ Resumes true regs.rt r a g) →
    f e ⟨regs, v :: n :: r :: rest⟩ = .error .deopt ⟨regs, v :: n :: r :: rest⟩) ∧
  (Live regs.rt r → 0 < regs.rt.pyRecursionRemaining →
    afterInstr e.P (withDeopt (f e) (SEND e) ⟨regs, v :: n :: r :: rest⟩) =
      afterInstr e.P (SEND e ⟨regs, v :: n :: r :: rest⟩))

/-- `FOR_ITER_GEN`: the exits, else the generator's frame entered, in the state that the generic `SEND` of `None`
to that generator leaves. -/
def ForIterGenOf (f : Env → M Unit) : Prop := ∀ (e : Env) (regs : Regs) (it n : Val) (rest : List Val),
  (∀ a g, Resumes false regs.rt it a g →
    f e ⟨regs, n :: it :: rest⟩ = .ok () (pushedSt (sentFrame g .none) (genRegs e regs a g .none) (n :: it :: rest)) ∧
    (0 < regs.rt.pyRecursionRemaining →
      afterInstr e.P (f e ⟨regs, n :: it :: rest⟩) = afterInstr e.P (SEND e ⟨regs, .none :: n :: it :: rest⟩))) ∧
  (Live regs.rt it → (∀ a g, ¬ Resumes false regs.rt it a g) →
    f e ⟨regs, n :: it :: rest⟩ = .error .deopt ⟨regs, n :: it :: rest⟩)

theorem resumable_yes {coro : Bool} {rt : Rt} {r : Val} {a : Addr} {g : GenObj} (h : Resumes coro rt r a g) :
    resumableGen coro r rt = .ok (some (a, g)) rt := by
  obtain ⟨rfl, hg, hk, hs⟩ := h
  have hs' : decide (g.frameState < 4) = true := by simpa using hs
  rcases hk with hk | ⟨hc, hk⟩ <;>
    simp [resumableGen, getObj, hg, hk, hs', bind, EStateM.bind, pure, EStateM.pure, *]

theorem resumable_no {coro : Bool} {rt : Rt} {r : Val} (hl : Live rt r) (h : ∀ a g, ¬ Resumes coro rt r a g) :
    resumableGen coro r rt = .ok none rt := by
  cases r with
  | ref a =>
    obtain ⟨o, ho⟩ := live_obj hl
    cases o with
    | gen g =>
      have hn := h a g
      have : ((g.kind == .gen || (coro && g.kind == .coro)) && decide (g.frameState < 4)) = false := by
        refine Bool.eq_false_iff.2 fun hc => hn ⟨rfl, ho, ?_, ?_⟩
        · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc; exact hc.1
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.2
      simp [resumableGen, getObj, ho, bind, EStateM.bind, pure, EStateM.pure, this]
    | _ => simp [resumableGen, getObj, ho, bind, EStateM.bind, pure, EStateM.pure]
  | _ => simp [resumableGen, pure, EStateM.pure]

theorem sendGenFrame_spec : SendGenFrameOf _SEND_GEN_FRAME := by
  intro e regs r n v rest
  refine ⟨fun a g h => ?_, fun hl h => ?_⟩
  · have hr := resumable_yes h
    simp [_SEND_GEN_FRAME, peekN, bind, EStateM.bind, BM.lift, RM.lift, hr, popN, genEnter, setObj, pushExcState,
      setReturnOffset, modifyFrame, pure, EStateM.pure, liftM, monadLift, MonadLift.monadLift, genRegs, sentFrame]
  · have hr := resumable_no hl h
    simp [_SEND_GEN_FRAME, peekN, bind, EStateM.bind, BM.lift, RM.lift, hr, pure, EStateM.pure, liftM, monadLift,
      MonadLift.monadLift, throw, throwThe, MonadExcept.throw, EStateM.throw, MonadExceptOf.throw]

theorem forIterGenFrame_spec : ForIterGenFrameOf _FOR_ITER_GEN_FRAME := by
  intro e regs it n rest
  refine ⟨fun a g h => ?_, fun hl h => ?_⟩
  · have hr := resumable_yes h
    simp [_FOR_ITER_GEN_FRAME, peekN, bind, EStateM.bind, BM.lift, RM.lift, hr, genEnter, setObj, pushExcState,
      setReturnOffset, modifyFrame, pure, EStateM.pure, liftM, monadLift, MonadLift.monadLift, genRegs, sentFrame]
  · have hr := resumable_no hl h
    simp [_FOR_ITER_GEN_FRAME, peekN, bind, EStateM.bind, BM.lift, RM.lift, hr, pure, EStateM.pure, liftM, monadLift,
      MonadLift.monadLift, throw, throwThe, MonadExcept.throw, EStateM.throw, MonadExceptOf.throw]

theorem pushFrame_pushed (nf : Frame) (r : Regs) (rest : List Val) :
    _PUSH_FRAME nf ⟨r, rest⟩ = .ok () (pushedSt nf r rest) := by
  simp [_PUSH_FRAME, enterFrame, loadIp, bind, EStateM.bind, BM.lift, RM.lift, pushedSt, pure, EStateM.pure, liftM,
    monadLift, MonadLift.monadLift]

theorem dispatch_pushed (nf : Frame) (r : Regs) (rest : List Val) (h : 0 < r.rt.pyRecursionRemaining) :
    (dispatchInlined nf : M Unit) ⟨r, rest⟩ = .error .dispatch (pushedSt nf r rest) := by
  have h' : ¬ r.rt.pyRecursionRemaining ≤ 0 := by omega
  simp [dispatchInlined, enterFrame, startFrame, bind, EStateM.bind, BM.lift, RM.lift, tryExc, enterRecursivePy, h',
    getFrame, setNext, pushedSt, throw, throwThe, MonadExcept.throw, EStateM.throw, MonadExceptOf.throw, pure,
    EStateM.pure, liftM, monadLift, MonadLift.monadLift]

/-- The generic `SEND` to a generator that can go on. -/
theorem send_pushed (e : Env) (regs : Regs) (r n v : Val) (rest : List Val) (a : Addr) (g : GenObj)
    (h : Resumes true regs.rt r a g) (hb : 0 < regs.rt.pyRecursionRemaining) :
    SEND e ⟨regs, v :: n :: r :: rest⟩ =
      .error .dispatch (pushedSt (sentFrame g v) (genRegs e regs a g v) (n :: r :: rest)) := by
  have h1 := (sendRules_proven e regs r n v rest).1 a g h.1 h.2.1
    (h.2.2.1.imp id fun x => x.2) h.2.2.2
  exact h1.trans (dispatch_pushed _ (genRegs e regs a g v) _ hb)

theorem sendGen_spec : SendGenOf SEND_GEN := by
  intro e regs r n v rest
  have h1 : ∀ a g, Resumes true regs.rt r a g →
      SEND_GEN e ⟨regs, v :: n :: r :: rest⟩ = .ok () (pushedSt (sentFrame g v) (genRegs e regs a g v) (n :: r :: rest)) := by
    intro a g h
    simp only [SEND_GEN, _CHECK_PEP_523, bind, EStateM.bind, pure, EStateM.pure]
    rw [(sendGenFrame_spec e regs r n v rest).1 a g h]
    exact pushFrame_pushed _ _ _
  have h2 : Live regs.rt r → (∀ a g, ¬ Resumes true regs.rt r a g) →
      SEND_GEN e ⟨regs, v :: n :: r :: rest⟩ = .error .deopt ⟨regs, v :: n :: r :: rest⟩ := by
    intro hl h
    simp only [SEND_GEN, _CHECK_PEP_523, bind, EStateM.bind, pure, EStateM.pure]
    rw [(sendGenFrame_spec e regs r n v rest).2 hl h]
  refine ⟨h1, h2, fun hl hb => ?_⟩
  by_cases h : ∃ a g, Resumes true regs.rt r a g
  · obtain ⟨a, g, h⟩ := h
    rw [wd_ok (h1 a g h), send_pushed e regs r n v rest a g h hb]; rfl
  · rw [wd_deopt (h2 hl fun a g hh => h ⟨a, g, hh⟩)]

theorem forIterGen_spec : ForIterGenOf FOR_ITER_GEN := by
  intro e regs it n rest
  refine ⟨fun a g h => ?_, fun hl h => ?_⟩
  · have h1 : FOR_ITER_GEN e ⟨regs, n :: it :: rest⟩ =
        .ok () (pushedSt (sentFrame g .none) (genRegs e regs a g .none) (n :: it :: rest)) := by
      simp only [FOR_ITER_GEN, _CHECK_PEP_523, bind, EStateM.bind, pure, EStateM.pure]
      rw [(forIterGenFrame_spec e regs it n rest).1 a g h]
      exact pushFrame_pushed _ _ _
    refine ⟨h1, fun hb => ?_⟩
    have h' : Resumes true regs.rt it a g := ⟨h.1, h.2.1, h.2.2.1.imp id fun x => ⟨rfl, x.2⟩, h.2.2.2⟩
    rw [h1, send_pushed e regs it n .none rest a g h' hb]; rfl
  · simp only [FOR_ITER_GEN, _CHECK_PEP_523, bind, EStateM.bind, pure, EStateM.pure]
    rw [(forIterGenFrame_spec e regs it n rest).2 hl h]

/-! ## `LOAD_ATTR_PROPERTY`, `LOAD_ATTR_GETATTRIBUTE_OVERRIDDEN` -/

/-- `_PyFrame_PushUnchecked` of the function `f` with the values `L` in its first locals and `NULL` in the others. -/
def localsFrame (co : Code) (fo : FuncObj) (f : Val) (L : List Val) : Frame := exactFrame co fo f L

/-- What a frame operation of `LOAD_ATTR` that enters the cached function does: `f` is the function, `ver` its cached
version, `L owner` the values of its first locals. In the order of the source: another `func_version` exits, no stack
space exits, both with the owner left; else the owner goes into the new frame. When the code is a simple function
of as many parameters, as the specializer demands, the frame is the one `_PyEvalFramePushAndInit` builds for
the call `f(*L)`. -/
def AttrFrameOf (op : Env → M Frame) (f : Env → Val) (ver : Env → Nat) (L : Env → Val → List Val)
    (names : Env → Regs → Prop) : Prop :=
  ∀ (e : Env) (regs : Regs) (owner : Val) (rest : List Val) (a : Addr) (fo : FuncObj) (co : Code),
    f e = .ref a → regs.rt.heap[a]? = some (.func fo) → e.P[fo.code]? = some co → names e regs →
    (fo.version ≠ ver e → op e ⟨regs, owner :: rest⟩ = .error .deopt ⟨regs, owner :: rest⟩) ∧
    (fo.version = ver e → regs.rt.stackSpace = false → op e ⟨regs, owner :: rest⟩ = .error .deopt ⟨regs, owner :: rest⟩) ∧
    (fo.version = ver e → regs.rt.stackSpace = true →
      op e ⟨regs, owner :: rest⟩ = .ok (localsFrame co fo (f e) (L e owner)) ⟨regs, rest⟩ ∧
      (SimpleCode co → co.argcount = (L e owner).length →
        pushInit e (f e) (L e owner) [] regs = .ok (localsFrame co fo (f e) (L e owner)) regs))

/-- The macro: `_GUARD_TYPE_VERSION` first (another `tp_version_tag` exits), then the exits of the frame operation, and
then the frame entered with `return_offset` the size of the instruction. -/
def AttrMacroOf (op : Env → M Unit) (f : Env → Val) (ver : Env → Nat) (L : Env → Val → List Val)
    (names : Env → Regs → Prop) : Prop :=
  ∀ (e : Env) (regs : Regs) (owner : Val) (rest : List Val) (tv : Nat),
    typeVersionOf owner regs = .ok tv regs → regs.next = e.this + instrSize e.opcode →
    (tv ≠ cacheNat e 0 → op e ⟨regs, owner :: rest⟩ = .error .deopt ⟨regs, owner :: rest⟩) ∧
    (tv = cacheNat e 0 → ∀ (a : Addr) (fo : FuncObj) (co : Code),
      f e = .ref a → regs.rt.heap[a]? = some (.func fo) → e.P[fo.code]? = some co → names e regs →
      ((fo.version ≠ ver e ∨ regs.rt.stackSpace = false) →
        op e ⟨regs, owner :: rest⟩ = .error .deopt ⟨regs, owner :: rest⟩) ∧
      (fo.version = ver e → regs.rt.stackSpace = true →
        op e ⟨regs, owner :: rest⟩ = .ok () (enteredSt e (localsFrame co fo (f e) (L e owner)) regs rest)))

/-- `fget` and `func_version` of the property's cache; the owner is the only argument. -/
def fgetOf (e : Env) : Val := (e.cache[1]?).getD .null
/-- `getattribute` and `func_version` of the other cache; `co_names[oparg >> 1]` is the second argument. -/
def getattributeOf (e : Env) : Val := (e.cache[2]?).getD .null

/-- The name `co_names[oparg >> 1]` of the running code. -/
def nameOf (e : Env) (regs : Regs) : Option String := (e.P[regs.frame.code]?).bind fun co => co.names[e.oparg >>> 1]?

def PropertyFrameOf (op : Env → M Frame) : Prop := AttrFrameOf op fgetOf (cacheNat · 2) (fun _ o => [o]) fun _ _ => True
def PropertyOf (op : Env → M Unit) : Prop := AttrMacroOf op fgetOf (cacheNat · 2) (fun _ o => [o]) fun _ _ => True
def GetattributeFrameOf (op : Env → M Frame) : Prop :=
  ∀ name : String, AttrFrameOf op getattributeOf (cacheNat · 1) (fun _ o => [o, .str name]) fun e regs => nameOf e regs = some name
def GetattributeOf (op : Env → M Unit) : Prop :=
  ∀ name : String, AttrMacroOf op getattributeOf (cacheNat · 1) (fun _ o => [o, .str name]) fun e regs => nameOf e regs = some name

theorem cachedFunc_eval (f : Val) (ver : Nat) (regs : Regs) (a : Addr) (fo : FuncObj) (hf : f = .ref a)
    (ho : regs.rt.heap[a]? = some (.func fo)) :
    cachedFunc f ver regs = if fo.version = ver then .ok fo regs else .error .deopt regs := by
  subst hf
  obtain ⟨hl, hv⟩ := Array.getElem?_eq_some_iff.1 ho
  by_cases h : fo.version = ver <;>
    simp [cachedFunc, onHeap, hl, hv, isFunction, getFunc, getObj, ho, h, deoptIf, RM.lift, bind, EStateM.bind, pure, EStateM.pure, liftM, monadLift,
      MonadLift.monadLift, throw, throwThe, MonadExcept.throw, EStateM.throw, MonadExceptOf.throw]

theorem getCodeR_eval (P : Program) (i : Nat) (rt : Rt) (co : Code) (h : P[i]? = some co) : getCodeR P i rt = .ok co rt := by
  simp [getCodeR, h]

theorem getName_eval (e : Env) (regs : Regs) (name : String) (h : nameOf e regs = some name) :
    getName e (e.oparg >>> 1) regs = .ok name regs := by
  unfold nameOf at h
  cases hc : e.P[regs.frame.code]? with
  | none => simp [hc] at h
  | some co =>
    simp [hc] at h
    simp [getName, getCode, getFrame, hc, h, bind, EStateM.bind, pure, EStateM.pure]

theorem propertyFrame_spec : PropertyFrameOf _LOAD_ATTR_PROPERTY_FRAME := by
  intro e regs owner rest a fo co hf ho hco _
  have hc := cachedFunc_eval (fgetOf e) (cacheNat e 2) regs a fo hf ho
  have hg := getCodeR_eval e.P fo.code regs.rt co hco
  have hf' : (e.cache[1]?).getD .null = .ref a := hf
  rw [fgetOf, hf'] at hc
  refine ⟨fun hv => ?_, fun hv hs => ?_, fun hv hs => ⟨?_, fun hsc hl => ?_⟩⟩
  · rw [if_neg hv] at hc
    simp [_LOAD_ATTR_PROPERTY_FRAME, hf', bind, EStateM.bind, BM.lift, hc]
  · rw [if_pos hv] at hc
    simp [_LOAD_ATTR_PROPERTY_FRAME, hf', bind, EStateM.bind, BM.lift, RM.lift, hc, hg, hasStackSpace, hs, deoptIf, liftM, monadLift,
      MonadLift.monadLift, throw, throwThe, MonadExcept.throw, EStateM.throw, MonadExceptOf.throw]
  · rw [if_pos hv] at hc
    simp [_LOAD_ATTR_PROPERTY_FRAME, fgetOf, hf', bind, EStateM.bind, BM.lift, RM.lift, hc, hg, hasStackSpace, hs, deoptIf, liftM, monadLift,
      MonadLift.monadLift, pure, EStateM.pure, popN, localsFrame, exactFrame]
  · have hff : fgetOf e = .ref a := hf
    rw [hff]
    exact pushInit_simple e regs a fo co [owner] ho hco hsc hl.symm

theorem getattributeFrame_spec : GetattributeFrameOf _LOAD_ATTR_GETATTRIBUTE_OVERRIDDEN_FRAME := by
  intro name e regs owner rest a fo co hf ho hco hname
  have hc := cachedFunc_eval (getattributeOf e) (cacheNat e 1) regs a fo hf ho
  have hg := getCodeR_eval e.P fo.code regs.rt co hco
  have hn := getName_eval e regs name hname
  have hf' : (e.cache[2]?).getD .null = .ref a := hf
  rw [getattributeOf, hf'] at hc
  refine ⟨fun hv => ?_, fun hv hs => ?_, fun hv hs => ⟨?_, fun hsc hl => ?_⟩⟩
  · rw [if_neg hv] at hc
    simp [_LOAD_ATTR_GETATTRIBUTE_OVERRIDDEN_FRAME, hf', bind, EStateM.bind, BM.lift, hc]
  · rw [if_pos hv] at hc
    simp [_LOAD_ATTR_GETATTRIBUTE_OVERRIDDEN_FRAME, hf', bind, EStateM.bind, BM.lift, RM.lift, hc, hg, hasStackSpace, hs, deoptIf, liftM,
      monadLift, MonadLift.monadLift, throw, throwThe, MonadExcept.throw, EStateM.throw, MonadExceptOf.throw]
  · rw [if_pos hv] at hc
    simp [_LOAD_ATTR_GETATTRIBUTE_OVERRIDDEN_FRAME, getattributeOf, hf', bind, EStateM.bind, BM.lift, RM.lift, hc, hg, hn, hasStackSpace, hs,
      deoptIf, liftM, monadLift, MonadLift.monadLift, pure, EStateM.pure, popN, localsFrame, exactFrame]
  · have hff : getattributeOf e = .ref a := hf
    rw [hff]
    exact pushInit_simple e regs a fo co [owner, .str name] ho hco hsc hl.symm

theorem guardVersion_eval (e : Env) (regs : Regs) (owner : Val) (rest : List Val) (tv : Nat)
    (h : typeVersionOf owner regs = .ok tv regs) :
    _GUARD_TYPE_VERSION e ⟨regs, owner :: rest⟩ =
      if tv = cacheNat e 0 then .ok () ⟨regs, owner :: rest⟩ else .error .deopt ⟨regs, owner :: rest⟩ := by
  by_cases hv : tv = cacheNat e 0 <;>
    simp [_GUARD_TYPE_VERSION, guardTop, peekN, bind, EStateM.bind, BM.lift, h, hv, deoptIf, pure, EStateM.pure, throw, throwThe,
      MonadExcept.throw, EStateM.throw, MonadExceptOf.throw]

theorem macro_of_frame {op : Env → M Frame} {f : Env → Val} {ver : Env → Nat} {L : Env → Val → List Val}
    {names : Env → Regs → Prop} (h : AttrFrameOf op f ver L names) :
    AttrMacroOf (fun e => do _GUARD_TYPE_VERSION e; _CHECK_PEP_523; let nf ← op e; BM.lift (_SAVE_RETURN_OFFSET e); _PUSH_FRAME nf)
      f ver L names := by
  intro e regs owner rest tv ht hn
  have hg := guardVersion_eval e regs owner rest tv ht
  refine ⟨fun hv => ?_, fun hv a fo co hf ho hco hname => ?_⟩
  · rw [if_neg hv] at hg
    simp only [bind, EStateM.bind, hg]
  · rw [if_pos hv] at hg
    obtain ⟨a1, a2, a3⟩ := h e regs owner rest a fo co hf ho hco hname
    refine ⟨fun hx => ?_, fun hv2 hs => ?_⟩
    · have : op e ⟨regs, owner :: rest⟩ = .error .deopt ⟨regs, owner :: rest⟩ := by
        by_cases hv2 : fo.version = ver e
        · exact a2 hv2 (hx.resolve_left fun h => h hv2)
        · exact a1 hv2
      simp only [_CHECK_PEP_523, bind, EStateM.bind, hg, pure, EStateM.pure, this]
    · have h3 := pushFrame_entered e (localsFrame co fo (f e) (L e owner)) regs rest hn
      simp only [bind, EStateM.bind] at h3
      simp only [_CHECK_PEP_523, bind, EStateM.bind, hg, pure, EStateM.pure, (a3 hv2 hs).1]
      exact h3

theorem property_spec : PropertyOf LOAD_ATTR_PROPERTY := macro_of_frame propertyFrame_spec
theorem getattribute_spec : GetattributeOf LOAD_ATTR_GETATTRIBUTE_OVERRIDDEN := fun name => macro_of_frame (getattributeFrame_spec name)

/-! ## `CALL_ALLOC_AND_ENTER_INIT` -/

/-- The three exits of `_CHECK_OBJECT` are not taken: `self_or_null` is `NULL`, the callable is a class, its
`tp_version_tag` the cached one. -/
def ObjectOk (e : Env) (rt : Rt) (c n : Val) (ca : Addr) (k : ClassObj) : Prop :=
  n = .null ∧ c = .ref ca ∧ rt.heap[ca]? = some (.cls k) ∧ k.version = cacheNat e 0

/-- `_CHECK_OBJECT` looks and changes nothing. -/
def CheckObjectOf (f : Env → M Unit) : Prop := ∀ (e : Env) (regs : Regs) (c n : Val) (args rest : List Val),
  args.length = e.oparg →
  (∀ ca k, ObjectOk e regs.rt c n ca k →
    f e ⟨regs, args.reverse ++ n :: c :: rest⟩ = .ok () ⟨regs, args.reverse ++ n :: c :: rest⟩) ∧
  (Live regs.rt c → (∀ ca k, ¬ ObjectOk e regs.rt c n ca k) →
    f e ⟨regs, args.reverse ++ n :: c :: rest⟩ = .error .deopt ⟨regs, args.reverse ++ n :: c :: rest⟩)

/-- `PyType_GenericAlloc(tp, 0)` of the class `k` at `ca`: a new object after all others, of that class, its slots
`NULL`, its inline values, if the class has them, valid and empty; the class's shared keys lose one usable entry. -/
def withInstance (rt : Rt) (ca : Addr) (k : ClassObj) : Rt :=
  let heap := if k.inlineValues ∧ k.keysUsable > 1 then rt.heap.setIfInBounds ca (.cls { k with keysUsable := k.keysUsable - 1 }) else rt.heap
  { rt with heap := heap.push (.inst { cls := .ref ca, slots := Array.replicate k.slots.length .null, valid := k.inlineValues }) }

/-- The address of the object made last. -/
def Rt.lastNew (rt : Rt) : Addr := rt.heap.size - 1

/-- `_ALLOCATE_OBJECT`, with `init` the function in `cls->_spec_cache.init`: no stack space exits with nothing changed;
else the class is replaced by `init` and `NULL` by the new instance. -/
def AllocateOf (f : Env → M Unit) : Prop :=
  ∀ (e : Env) (regs : Regs) (n init : Val) (args rest : List Val) (ca : Addr) (k : ClassObj),
    args.length = e.oparg → regs.rt.heap[ca]? = some (.cls k) → e.om.typeLookup (.ref ca) "__init__" regs.rt = .ok (some init) regs.rt →
    (regs.rt.stackSpace = false →
      f e ⟨regs, args.reverse ++ n :: .ref ca :: rest⟩ = .error .deopt ⟨regs, args.reverse ++ n :: .ref ca :: rest⟩) ∧
    (regs.rt.stackSpace = true →
      f e ⟨regs, args.reverse ++ n :: .ref ca :: rest⟩ =
        .ok () ⟨{ regs with rt := withInstance regs.rt ca k }, args.reverse ++ .ref (withInstance regs.rt ca k).lastNew :: init :: rest⟩)

theorem checkObject_spec : CheckObjectOf _CHECK_OBJECT := by
  intro e regs c n args rest hlen
  have hpk := callStack_peek regs c n args rest e.oparg hlen
  refine ⟨fun ca k h => ?_, fun hl h => ?_⟩
  · obtain ⟨rfl, rfl, hk, hv⟩ := h
    simp only [_CHECK_OBJECT, guardTop, bind, EStateM.bind, hpk]
    simp [BM.lift, RM.lift, classVersion, getObj, hk, hv, deoptIf, bind, EStateM.bind, pure, EStateM.pure, liftM, monadLift,
      MonadLift.monadLift]
  · simp only [_CHECK_OBJECT, guardTop, bind, EStateM.bind, hpk]
    by_cases hn : n = .null
    · subst hn
      cases c with
      | ref ca =>
        obtain ⟨o, ho⟩ := live_obj hl
        cases o with
        | cls k =>
          have hv : ¬ k.version = cacheNat e 0 := fun hv => h ca k ⟨rfl, rfl, ho, hv⟩
          simp [BM.lift, RM.lift, classVersion, getObj, ho, hv, deoptIf, bind, EStateM.bind, pure, EStateM.pure, liftM, monadLift,
            MonadLift.monadLift, throw, throwThe, MonadExcept.throw, EStateM.throw, MonadExceptOf.throw]
        | _ =>
          simp [BM.lift, RM.lift, classVersion, getObj, ho, deoptIf, bind, EStateM.bind, pure, EStateM.pure, liftM, monadLift,
            MonadLift.monadLift, throw, throwThe, MonadExcept.throw, EStateM.throw, MonadExceptOf.throw]
      | _ =>
        simp [BM.lift, RM.lift, classVersion, deoptIf, bind, EStateM.bind, pure, EStateM.pure, liftM, monadLift,
          MonadLift.monadLift, throw, throwThe, MonadExcept.throw, EStateM.throw, MonadExceptOf.throw]
    · simp [BM.lift, hn, deoptIf, bind, EStateM.bind, pure, EStateM.pure, throw, throwThe, MonadExcept.throw, EStateM.throw,
        MonadExceptOf.throw]

theorem allocInstance_eval (rt : Rt) (ca : Addr) (k : ClassObj) (h : rt.heap[ca]? = some (.cls k)) :
    allocInstance (.ref ca) .null rt = .ok (.ref (withInstance rt ca k).lastNew) (withInstance rt ca k) := by
  by_cases h1 : k.inlineValues = true
  · by_cases h2 : k.keysUsable > 1 <;>
      simp [allocInstance, classRec, getObj, h, h1, h2, alloc, setObj, withInstance, Rt.lastNew, bind, EStateM.bind, pure, EStateM.pure]
  · have h1' : k.inlineValues = false := by simpa using h1
    simp [allocInstance, classRec, getObj, h, h1', alloc, withInstance, Rt.lastNew, bind, EStateM.bind, pure, EStateM.pure]

theorem allocate_spec : AllocateOf _ALLOCATE_OBJECT := by
  intro e regs n init args rest ca k hlen hk hi
  have hpk := callStack_peek regs (.ref ca) n args rest e.oparg hlen
  have hpp := callStack_pop { regs with rt := withInstance regs.rt ca k } (.ref ca) n args rest e.oparg hlen
  have ha := allocInstance_eval regs.rt ca k hk
  refine ⟨fun hs => ?_, fun hs => ?_⟩
  · simp only [_ALLOCATE_OBJECT, stkK, bind, EStateM.bind, hpk]
    simp [BM.lift, RM.lift, hi, hasStackSpace, hs, deoptIf, bind, EStateM.bind, pure, EStateM.pure, liftM, monadLift,
      MonadLift.monadLift, throw, throwThe, MonadExcept.throw, EStateM.throw, MonadExceptOf.throw]
  · simp only [_ALLOCATE_OBJECT, stkK, bind, EStateM.bind, hpk]
    simp [BM.lift, RM.lift, hi, hasStackSpace, hs, ha, hpp, hlen, pushAll, deoptIf, bind, EStateM.bind, pure, EStateM.pure, liftM,
      monadLift, MonadLift.monadLift]

/-- The frame of `_Py_InitCleanup` (`EXIT_INIT_CHECK`, `RETURN_VALUE`) with the new object on its stack. -/
def shimFrame (self : Val) : Frame := { code := initCleanupIdx, stack := [self], owner := .thread }

/-- After `_CREATE_INIT_FRAME + _PUSH_FRAME`: the caller resumes after `CALL` and its cache (`return_offset` 4) with its
operands gone, the shim is between it and the frame of `__init__`, and two frames are counted. -/
def initSt (regs : Regs) (rt : Rt) (nf : Frame) (self : Val) (rest : List Val) : St :=
  { regs := { rt := { rt with pyRecursionRemaining := rt.pyRecursionRemaining - 1 - 1 }, frame := nf,
              prev := shimFrame self :: { regs.frame with returnOffset := 4, stack := rest } :: regs.prev, next := nf.instrPtr },
    stack := nf.stack }

/-- `CALL_ALLOC_AND_ENTER_INIT`: `_CHECK_OBJECT`, then the recursion budget, then the stack space exit with nothing
changed and nothing allocated; else the instance is made and `_PyEvalFramePushAndInit` binds `(self, *args)`: its
exception goes out with the operands consumed, no frame left and no recursion counted; else its frame is entered above the
shim. For a simple `__init__` of `oparg + 1` parameters the frame is the one with `self` and the arguments in the
first locals. -/
def AllocInitOf (f : Env → M Unit) : Prop := ∀ (e : Env) (regs : Regs) (c n : Val) (args rest : List Val),
  args.length = e.oparg → Live regs.rt c →
  let S : St := ⟨regs, args.reverse ++ n :: c :: rest⟩
  ((∀ ca k, ¬ ObjectOk e regs.rt c n ca k) → f e S = .error .deopt S) ∧
  (regs.rt.pyRecursionRemaining ≤ 1 → f e S = .error .deopt S) ∧
  (∀ ca k init, ObjectOk e regs.rt c n ca k → 1 < regs.rt.pyRecursionRemaining →
    e.om.typeLookup c "__init__" regs.rt = .ok (some init) regs.rt →
    let rt1 := withInstance regs.rt ca k
    let self := Val.ref rt1.lastNew
    (regs.rt.stackSpace = false → f e S = .error .deopt S) ∧
    (regs.rt.stackSpace = true →
      (∀ x rt2, framePushAndInit e.P (kwHooksOf e.om e.ctx) init .null (self :: args) [] rt1 = .error x rt2 →
        f e S = .error x ⟨{ regs with rt := rt2 }, rest⟩) ∧
      (∀ nf rt2, framePushAndInit e.P (kwHooksOf e.om e.ctx) init .null (self :: args) [] rt1 = .ok nf rt2 →
        f e S = .ok () (initSt regs rt2 nf self rest)) ∧
      (∀ a fo co, init = .ref a → regs.rt.heap[a]? = some (.func fo) → e.P[fo.code]? = some co → SimpleCode co →
        co.argcount = args.length + 1 → f e S = .ok () (initSt regs rt1 (exactFrame co fo init (self :: args)) self rest))))

theorem framePush_simple (e : Env) (rt : Rt) (a : Addr) (fo : FuncObj) (co : Code) (L : List Val)
    (ho : rt.heap[a]? = some (.func fo)) (hco : e.P[fo.code]? = some co) (hs : SimpleCode co)
    (hl : L.length = co.argcount) :
    framePushAndInit e.P (kwHooksOf e.om e.ctx) (.ref a) .null L [] rt = .ok (exactFrame co fo (.ref a) L) rt := by
  have hg : getFunc (.ref a) rt = .ok fo rt := by
    simp [getFunc, getObj, ho, bind, EStateM.bind, pure, EStateM.pure]
  have hli := initializeLocals_simple (kwHooksOf e.om e.ctx) co (.ref a) fo
    (frameInitialize co fo.code fo (.ref a) .null).fast L rt hg hs hl
  simp only [framePushAndInit, getFunc, getObj, ho, getCodeR, hco, bind, EStateM.bind, pure, EStateM.pure, List.length_nil,
    Nat.sub_zero, List.take_length, List.zip_nil_left]
  rw [hli]
  simp only [exactFrame, zipIdx_fold L 0, List.range_eq_range', Nat.sub_zero]

theorem withInstance_func (rt : Rt) (ca : Addr) (k : ClassObj) (a : Addr) (fo : FuncObj)
    (hk : rt.heap[ca]? = some (.cls k)) (ho : rt.heap[a]? = some (.func fo)) :
    (withInstance rt ca k).heap[a]? = some (.func fo) := by
  have hne : ca ≠ a := by rintro rfl; rw [hk] at ho; cases ho
  have hlt : a < rt.heap.size := by
    rcases Nat.lt_or_ge a rt.heap.size with h | h
    · exact h
    · rw [Array.getElem?_eq_none h] at ho; cases ho
  unfold withInstance
  simp only
  split
  · have : a ≠ (rt.heap.setIfInBounds ca (.cls { k with keysUsable := k.keysUsable - 1 })).size := by
      rw [Array.size_setIfInBounds]; exact Nat.ne_of_lt hlt
    rw [Array.getElem?_push, if_neg this, Array.getElem?_setIfInBounds_ne hne, ho]
  · have : a ≠ rt.heap.size := Nat.ne_of_lt hlt
    rw [Array.getElem?_push, if_neg this, ho]

theorem allocInit_spec : AllocInitOf CALL_ALLOC_AND_ENTER_INIT := by
  intro e regs c n args rest hlen hl S
  have hco := checkObject_spec e regs c n args rest hlen
  have hexit : (∀ ca k, ¬ ObjectOk e regs.rt c n ca k) → CALL_ALLOC_AND_ENTER_INIT e S = .error .deopt S := by
    intro h
    simp only [CALL_ALLOC_AND_ENTER_INIT, _CHECK_PEP_523, bind, EStateM.bind, pure, EStateM.pure, S, hco.2 hl h]
  refine ⟨hexit, fun hr => ?_, fun ca k init hok hr hi => ?_⟩
  · by_cases h : ∃ ca k, ObjectOk e regs.rt c n ca k
    · obtain ⟨ca, k, h⟩ := h
      simp only [CALL_ALLOC_AND_ENTER_INIT, _CHECK_PEP_523, bind, EStateM.bind, pure, EStateM.pure, S, hco.1 ca k h,
        recRemaining_fail ⟨regs, args.reverse ++ n :: c :: rest⟩ hr]
    · exact hexit fun ca k hh => h ⟨ca, k, hh⟩
  · have h1 := hco.1 ca k hok
    have h2 := recRemaining_pass ⟨regs, args.reverse ++ n :: c :: rest⟩ hr
    obtain ⟨rfl, rfl, hk, hv⟩ := hok
    have h3 := allocate_spec e regs .null init args rest ca k hlen hk hi
    intro rt1 self
    have hpop := callStack_pop { regs with rt := rt1 } init self args rest e.oparg hlen
    have herr : regs.rt.stackSpace = true → ∀ x rt2,
        framePushAndInit e.P (kwHooksOf e.om e.ctx) init .null (self :: args) [] rt1 = .error x rt2 →
        CALL_ALLOC_AND_ENTER_INIT e S = .error x ⟨{ regs with rt := rt2 }, rest⟩ := by
      intro hs x rt2 hf
      simp only [CALL_ALLOC_AND_ENTER_INIT, _CHECK_PEP_523, bind, EStateM.bind, pure, EStateM.pure, S, h1, h2, h3.2 hs,
        _CREATE_INIT_FRAME]
      rw [hpop]
      simp [BM.lift, RM.lift, hf, liftM, monadLift, MonadLift.monadLift, EStateM.bind]
    have hok2 : regs.rt.stackSpace = true → ∀ nf rt2,
        framePushAndInit e.P (kwHooksOf e.om e.ctx) init .null (self :: args) [] rt1 = .ok nf rt2 →
        CALL_ALLOC_AND_ENTER_INIT e S = .ok () (initSt regs rt2 nf self rest) := by
      intro hs nf rt2 hf
      simp only [CALL_ALLOC_AND_ENTER_INIT, _CHECK_PEP_523, bind, EStateM.bind, pure, EStateM.pure, S, h1, h2, h3.2 hs,
        _CREATE_INIT_FRAME]
      rw [hpop]
      simp [BM.lift, RM.lift, hf, liftM, monadLift, MonadLift.monadLift, setReturnOffset, modifyFrame, enterFrame,
        decRecursionRemaining, _PUSH_FRAME, loadIp, initSt, shimFrame, bind, EStateM.bind, pure, EStateM.pure]
    refine ⟨fun hs => ?_, fun hs => ⟨herr hs, hok2 hs, fun a fo co hia ho hcode hsc hac => ?_⟩⟩
    · simp only [CALL_ALLOC_AND_ENTER_INIT, _CHECK_PEP_523, bind, EStateM.bind, pure, EStateM.pure, S, h1, h2, h3.1 hs]
    · subst hia
      exact hok2 hs _ _ (framePush_simple e rt1 a fo co (self :: args) (withInstance_func regs.rt ca k a fo hk ho) hcode hsc
        (by simp [hac]))

/-! ## The entries -/

def SendGenSpec : Prop := SendGenFrameOf _SEND_GEN_FRAME ∧ SendGenOf SEND_GEN
theorem sendGenSpec_proven : SendGenSpec := ⟨sendGenFrame_spec, sendGen_spec⟩

def ForIterGenSpec : Prop := ForIterGenFrameOf _FOR_ITER_GEN_FRAME ∧ ForIterGenOf FOR_ITER_GEN
theorem forIterGenSpec_proven : ForIterGenSpec := ⟨forIterGenFrame_spec, forIterGen_spec⟩

def LoadAttrPropertySpec : Prop := PropertyFrameOf _LOAD_ATTR_PROPERTY_FRAME ∧ PropertyOf LOAD_ATTR_PROPERTY
theorem loadAttrPropertySpec_proven : LoadAttrPropertySpec := ⟨propertyFrame_spec, property_spec⟩

def LoadAttrGetattributeSpec : Prop :=
  GetattributeFrameOf _LOAD_ATTR_GETATTRIBUTE_OVERRIDDEN_FRAME ∧ GetattributeOf LOAD_ATTR_GETATTRIBUTE_OVERRIDDEN
theorem loadAttrGetattributeSpec_proven : LoadAttrGetattributeSpec := ⟨getattributeFrame_spec, getattribute_spec⟩

def AllocInitSpec : Prop :=
  CheckObjectOf _CHECK_OBJECT ∧ AllocateOf _ALLOCATE_OBJECT ∧ AllocInitOf CALL_ALLOC_AND_ENTER_INIT
theorem allocInitSpec_proven : AllocInitSpec := ⟨checkObject_spec, allocate_spec, allocInit_spec⟩

end PyLean.Bytecode

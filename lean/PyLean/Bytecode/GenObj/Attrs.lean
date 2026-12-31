import PyLean.Bytecode.GenObj.ExactAsync

/-!
# Attributes, `repr`, `__sizeof__`, constructors, `frame.clear()` and the coroutine wrapper

`Objects/genobject.c`, CPython 3.15.2. Each statement covers one getter (or one family of getters
sharing a body) for every frame state, every audit hook and every `str()`, and ties it to the
transitions of `gen_send_ex` where the getter is about the state machine. The spec-side values
(the strings, the prefixes, the record the constructors build) are written out from the C.
-/

namespace PyLean.Bytecode.GenObj

variable {V X : Type}

/-! ## `gi_running`, `gi_suspended`, `gi_state`, `cr_state`, `ag_state` -/

/-- The five attributes of one object, by frame state: `(running, suspended, gi_state,
cr_state, ag_state)`, from `pycore_frame.h:47-57` and the tables at :934-951, :1319-1336,
:1768-1785. -/
def stateRow : FrameState → Bool × Bool × String × String × String
  | .created => (false, false, "GEN_CREATED", "CORO_CREATED", "AGEN_CREATED")
  | .suspended => (false, true, "GEN_SUSPENDED", "CORO_SUSPENDED", "AGEN_SUSPENDED")
  | .suspendedYieldFrom => (false, true, "GEN_SUSPENDED", "CORO_SUSPENDED", "AGEN_SUSPENDED")
  | .executing => (true, false, "GEN_RUNNING", "CORO_RUNNING", "AGEN_RUNNING")
  | .cleared => (false, false, "GEN_CLOSED", "CORO_CLOSED", "AGEN_CLOSED")

def attrsOf (g : GenObj V) : Bool × Bool × String × String × String :=
  (genGetRunning g, genGetSuspended g, genGetstate g, crGetstate g, agGetstate g)

/-- `gen_getrunning` (:918-923), `gen_getsuspended` (:926-931), `gen_getstate` (:934-951),
`cr_getstate` (:1319-1336) and `ag_getstate` (:1768-1785), for every object: in each of the five
frame states the five attributes are the row of `stateRow` (so `inspect.getgeneratorstate` is
`GEN_RUNNING` exactly when `gi_running`, `GEN_SUSPENDED` exactly when `gi_suspended`). Through
`gen_send_ex` on a live object: the frame runs (`h.resume` is called, `GenSendExOutcomes`) in a
world where the object reads `RUNNING`, and afterwards it reads `SUSPENDED` after a yield (either
oparg) and `CLOSED` after a return or an exception. -/
def GenStateAttrs : Prop :=
  ∀ (V X : Type) (h : Hooks V X) (w : World V X) (r : Ref) (arg : Option (Obj V)),
    (∀ g : GenObj V, attrsOf g = stateRow g.state) ∧
    ((w.get r).state ≠ .executing → (w.get r).state ≠ .cleared →
      ¬ ((w.get r).state = .created ∧ isNonNull arg = true) →
      attrsOf ((w.setState r .executing).get r) = stateRow .executing ∧
      ∀ w' o, h.resume (w.setState r .executing) r (arg.getD .none) none = (w', o) →
        attrsOf ((genSendEx h w r arg).1.get r) =
          match o with
          | .yielded .. => stateRow .suspended
          | _ => stateRow .cleared)

theorem attrsOf_eq (g : GenObj V) : attrsOf g = stateRow g.state := by
  cases hs : g.state <;>
    simp [attrsOf, stateRow, genGetRunning, genGetSuspended, genGetstate, crGetstate, agGetstate,
      hs, FrameState.toInt]

theorem genStateAttrs_proven : GenStateAttrs := by
  intro V X h w r arg
  refine ⟨attrsOf_eq, fun he hc hn => ⟨?_, fun w' o hres => ?_⟩⟩
  · rw [attrsOf_eq]; simp [World.setState]
  · rw [(genSendExOutcomes_proven V X h w r arg).2.2 he hc hn w' o hres, attrsOf_eq]
    cases o with
    | yielded oparg v nxt top => cases oparg <;> simp [afterYield, stateRow]
    | returned v =>
      have hfst : ∀ (b c : SendResult V),
          ((if v.isNone = true ∧ (w.get r).kind ≠ .asyncGen ∧ arg.isNone = true then
            (w'.setState r .cleared, b) else (w'.setState r .cleared, c)) : World V X × SendResult V).1 =
            w'.setState r .cleared := by
        intro b c; split <;> rfl
      dsimp only
      rw [hfst]
      simp [World.setState]
    | raised e => simp [World.setState]

/-! ## `gi_yieldfrom` -/

/-- `gen_getyieldfrom` (:891-914), which is also `cr_await` and `ag_await`: for every object, the
receiver `_PyFrame_StackPeek(frame, 2)` when the state is `FRAME_SUSPENDED_YIELD_FROM` and `None`
in every other state. Through `gen_send_ex` on a live object: while the frame runs (the world
`h.resume` gets) it is `None` even if the object was delegating, and afterwards it is the stack
top the frame left after a `yield` with oparg 1 (a `yield from`/`await` step), `None` after a
plain `yield`, a return or an exception. -/
def GenYieldFromAttr : Prop :=
  ∀ (V X : Type) (h : Hooks V X) (w : World V X) (r : Ref) (arg : Option (Obj V)),
    (∀ g : GenObj V, genGetYieldFrom g = if g.state = .suspendedYieldFrom then g.stackTop else .none) ∧
    ((w.get r).state ≠ .executing → (w.get r).state ≠ .cleared →
      ¬ ((w.get r).state = .created ∧ isNonNull arg = true) →
      genGetYieldFrom ((w.setState r .executing).get r) = .none ∧
      ∀ w' o, h.resume (w.setState r .executing) r (arg.getD .none) none = (w', o) →
        genGetYieldFrom ((genSendEx h w r arg).1.get r) =
          match o with
          | .yielded oparg _ _ top => if oparg then top else .none
          | _ => .none)

theorem genGetYieldFrom_eq (g : GenObj V) :
    genGetYieldFrom g = if g.state = .suspendedYieldFrom then g.stackTop else .none := by
  cases hs : g.state <;> simp [genGetYieldFrom, hs, FrameState.toInt]

theorem genYieldFromAttr_proven : GenYieldFromAttr := by
  intro V X h w r arg
  refine ⟨genGetYieldFrom_eq, fun he hc hn => ⟨?_, fun w' o hres => ?_⟩⟩
  · rw [genGetYieldFrom_eq]; simp [World.setState]
  · rw [(genSendExOutcomes_proven V X h w r arg).2.2 he hc hn w' o hres, genGetYieldFrom_eq]
    cases o with
    | yielded oparg v nxt top => cases oparg <;> simp [afterYield]
    | returned v =>
      have hfst : ∀ (b c : SendResult V),
          ((if v.isNone = true ∧ (w.get r).kind ≠ .asyncGen ∧ arg.isNone = true then
            (w'.setState r .cleared, b) else (w'.setState r .cleared, c)) : World V X × SendResult V).1 =
            w'.setState r .cleared := by
        intro b c; split <;> rfl
      dsimp only
      rw [hfst]
      simp [World.setState]
    | raised e => simp [World.setState]

/-! ## `gi_frame`, `cr_frame`, `ag_frame` -/

/-- What `_gen_getframe` (:954-965) does under the name `name`: the audit hooks run first with the
object and `name`; their exception is the result, in the world they left; otherwise the state is
read in that world: `None` when `FRAME_CLEARED`, else the frame object. -/
def FrameGetterSpec (get : Hooks V X → World V X → Ref → World V X × Ret V) (name : String) : Prop :=
  ∀ (h : Hooks V X) (w : World V X) (r : Ref),
    (∀ w1 e, h.audit w (.gen r) name = (w1, some e) → get h w r = (w1, .err (some e))) ∧
    (∀ w1, h.audit w (.gen r) name = (w1, none) →
      get h w r = (w1, if (w1.get r).state = .cleared then .ok .none else .ok (h.frameObject w1 r)))

/-- `gen_getframe` (:968-972), `cr_getframe` (:1307-1310) and `ag_getframe` (:1756-1759), through
`_gen_getframe` (:954-965), each with its own attribute name in the audit event, for every audit
hook (raising, or re-entering and closing or resuming the object first) and every state. -/
def GenFrameAttr : Prop :=
  ∀ (V X : Type),
    FrameGetterSpec (V := V) (X := X) genGetframe "gi_frame" ∧
    FrameGetterSpec (V := V) (X := X) crGetframe "cr_frame" ∧
    FrameGetterSpec (V := V) (X := X) agGetframe "ag_frame"

theorem frameGetterSpec_named (name : String) :
    FrameGetterSpec (V := V) (X := X) (fun h w r => genGetFrameNamed h w r name) name := by
  intro h w r
  refine ⟨fun w1 e ha => by simp [genGetFrameNamed, ha], fun w1 ha => ?_⟩
  simp only [genGetFrameNamed, ha]
  by_cases hc : (w1.get r).state = .cleared
  · simp [hc, FrameState.finished, FrameState.toInt]
  · have : (w1.get r).state.finished = false := by
      cases hs : (w1.get r).state <;> simp_all [FrameState.finished, FrameState.toInt]
    simp [hc, this]

theorem genFrameAttr_proven : GenFrameAttr :=
  fun _ _ => ⟨frameGetterSpec_named "gi_frame", frameGetterSpec_named "cr_frame",
    frameGetterSpec_named "ag_frame"⟩

/-! ## `gi_code`, `cr_code`, `ag_code` -/

/-- What `_gen_getcode` (:975-981) does under the name `name`: the audit hooks first, their
exception the result; otherwise the frame's code (`_PyGen_GetCode`, `f_executable`), read in the
world the hooks left, in every frame state, `FRAME_CLEARED` included. -/
def CodeGetterSpec (get : Hooks V X → World V X → Ref → World V X × Except (Exc V) Code)
    (name : String) : Prop :=
  ∀ (h : Hooks V X) (w : World V X) (r : Ref),
    (∀ w1 e, h.audit w (.gen r) name = (w1, some e) → get h w r = (w1, .error e)) ∧
    (∀ w1, h.audit w (.gen r) name = (w1, none) → get h w r = (w1, .ok (w1.get r).code))

/-- `gen_getcode` (:984-988), `cr_getcode` (:1313-1316) and `ag_getcode` (:1762-1765), through
`_gen_getcode` (:975-981), each with its own attribute name, for every audit hook and every
state. Unlike the frame getters, a cleared object still has its code: in a world where the hooks
leave the object `FRAME_CLEARED`, `gi_frame` is `None` and `gi_code` is the code. -/
def GenCodeAttr : Prop :=
  ∀ (V X : Type),
    CodeGetterSpec (V := V) (X := X) genGetcode "gi_code" ∧
    CodeGetterSpec (V := V) (X := X) crGetcode "cr_code" ∧
    CodeGetterSpec (V := V) (X := X) agGetcode "ag_code" ∧
    ∀ (h : Hooks V X) (w w1 : World V X) (r : Ref),
      h.audit w (.gen r) "gi_frame" = (w1, none) → h.audit w (.gen r) "gi_code" = (w1, none) →
      (w1.get r).state = .cleared →
      genGetframe h w r = (w1, .ok .none) ∧ genGetcode h w r = (w1, .ok (w1.get r).code)

theorem codeGetterSpec_named (name : String) :
    CodeGetterSpec (V := V) (X := X) (fun h w r => genGetCodeNamed h w r name) name := by
  intro h w r
  exact ⟨fun w1 e ha => by simp [genGetCodeNamed, ha],
    fun w1 ha => by simp [genGetCodeNamed, ha, pyGenGetCode]⟩

theorem genCodeAttr_proven : GenCodeAttr := by
  intro V X
  refine ⟨codeGetterSpec_named "gi_code", codeGetterSpec_named "cr_code",
    codeGetterSpec_named "ag_code", fun h w w1 r hf hc hs => ⟨?_, ?_⟩⟩
  · simp [genGetframe, genGetFrameNamed, hf, hs, FrameState.finished, FrameState.toInt]
  · simp [genGetcode, genGetCodeNamed, hc, pyGenGetCode]

/-! ## `repr()` -/

/-- What `PyUnicode_FromFormat(pfx "%S at %p>", qualname, obj)` does: `str()` of the object's
qualname runs first (Python code for a `str` subclass); its exception is the result, in the world
it left; otherwise the prefix, that string, `" at "`, the address and `">"`. -/
def ReprSpec (rep : StrHook V X → World V X → Ref → String → World V X × Except (Exc V) String)
    (pfx : String) : Prop :=
  ∀ (str : StrHook V X) (w : World V X) (r : Ref) (addr : String),
    (∀ w1 e, str w (w.get r).qualname = (w1, .error e) → rep str w r addr = (w1, .error e)) ∧
    (∀ w1 s, str w (w.get r).qualname = (w1, .ok s) →
      rep str w r addr = (w1, .ok (pfx ++ s ++ " at " ++ addr ++ ">")))

/-- `gen_repr` (:829-834), `coro_repr` (:1287-1292) and `async_gen_repr` (:1660-1665), each with
its own type name, on the qualname (not the name), for every `str()` behaviour; and the qualname
`str()` gets after `__qualname__ = s` is `s`. -/
def GenReprOutcomes : Prop :=
  ∀ (V X : Type),
    ReprSpec (V := V) (X := X) genRepr "<generator object " ∧
    ReprSpec (V := V) (X := X) coroRepr "<coroutine object " ∧
    ReprSpec (V := V) (X := X) asyncGenRepr "<async_generator object " ∧
    ∀ (w : World V X) (r : Ref) (s : String),
      ((genSetQualname w r (some (.str s))).1.get r).qualname = .str s

theorem reprSpec_format (pfx : String) :
    ReprSpec (V := V) (X := X) (reprFormat pfx) pfx := by
  intro str w r addr
  exact ⟨fun w1 e hs => by simp [reprFormat, hs], fun w1 s hs => by simp [reprFormat, hs]⟩

theorem genReprOutcomes_proven : GenReprOutcomes := by
  intro V X
  exact ⟨reprSpec_format _, reprSpec_format _, reprSpec_format _,
    fun w r s => by simp [genSetQualname]⟩

/-! ## `__sizeof__` -/

/-- `gen_sizeof` (:1011-1019): the header plus eight bytes per frame slot of the object's code,
`co_nlocalsplus + co_stacksize`. That is exactly the variable part of the allocation the two
allocators made (`ob_size`, :1099-1100 in `make_gen` and :1169-1170 in `gen_new_with_qualname`), the
same header for the three types, and the same in every frame state. -/
def GenSizeofSlots : Prop :=
  ∀ (V : Type) (base : Nat) (g : GenObj V) (s : FrameState) (kind : GenKind) (f : FrameIn V)
    (name qualname : Option (Obj V)) (code : Code) (fn fq : Obj V),
    genSizeof base g = base + 8 * (g.code.nlocalsplus + g.code.stacksize) ∧
    genSizeof base { genNewWithQualname kind f name qualname with state := s } =
      base + 8 * (genNewWithQualname kind f name qualname).slots ∧
    genSizeof base { makeGen kind code fn fq with state := s } =
      base + 8 * (makeGen kind code fn fq).slots

theorem genSizeofSlots_proven : GenSizeofSlots := by
  intro V base g s kind f name qualname code fn fq
  refine ⟨?_, ?_, ?_⟩ <;> simp [genSizeof, pyGenGetCode, genNewWithQualname, makeGen] <;> omega

/-! ## The frame-copying constructors -/

/-- `gen_new_with_qualname` (:1165-1199) and its four callers, `PyGen_NewWithQualName`
(:1202-1205), `PyGen_New` (:1208-1211), `PyCoro_New` (:1573-1595) and `PyAsyncGen_New`
(:1895-1909), for every frame and every name and qualname argument: the object of the caller's type
with `ob_size` the frame's slots, the frame's code, instruction pointer and stack copied, state
`FRAME_CREATED`, a given name or qualname stored as it is (of any type) and a NULL one taken from
the code; a coroutine's `cr_origin` is NULL at tracking depth 0 and otherwise the innermost `depth`
frames of the current stack; an async generator's four fields are zero. Read through the getters,
such an object is `*_CREATED`, not running, not suspended, has a frame and has the frame's code. -/
def GenNewFromFrame : Prop :=
  ∀ (V X : Type) (h : Hooks V X) (w : World V X) (f : FrameIn V) (name qualname : Option (Obj V)),
    let made : GenKind → GenObj V := fun kind =>
      { kind := kind, slots := f.code.nlocalsplus + f.code.stacksize, code := f.code,
        instr := f.instr, stackTop := f.stackTop, state := .created,
        name := match name with | some n => n | none => .str f.code.name,
        qualname := match qualname with | some q => q | none => .str f.code.qualname }
    genNewWithQualname .gen f name qualname = made .gen ∧
    pyGenNewWithQualName f name qualname = made .gen ∧
    pyGenNew f = { made .gen with name := .str f.code.name, qualname := .str f.code.qualname } ∧
    pyCoroNew w f name qualname =
      { made .coro with
        origin := if w.originDepth = 0 then none else some (w.callStack.take w.originDepth) } ∧
    pyAsyncGenNew f name qualname =
      { made .asyncGen with
        finalizer := none, agClosed := false, agHooksInited := false, agRunningAsync := false } ∧
    ∀ kind, attrsOf (made kind) = stateRow .created ∧
      (∀ w1, h.audit (w.set 0 (made kind)) (.gen 0) "gi_frame" = (w1, none) → w1.get 0 = made kind →
        genGetframe h (w.set 0 (made kind)) 0 = (w1, .ok (h.frameObject w1 0))) ∧
      (∀ w1, h.audit (w.set 0 (made kind)) (.gen 0) "gi_code" = (w1, none) → w1.get 0 = made kind →
        genGetcode h (w.set 0 (made kind)) 0 = (w1, .ok f.code))

theorem genNewFromFrame_proven : GenNewFromFrame := by
  intro V X h w f name qualname
  refine ⟨?_, ?_, ?_, ?_, ?_, fun kind => ⟨?_, fun w1 ha hg => ?_, fun w1 ha hg => ?_⟩⟩
  · cases name <;> cases qualname <;> rfl
  · cases name <;> cases qualname <;> rfl
  · rfl
  · by_cases hd : w.originDepth = 0
    · simp only [pyCoroNew, hd, ite_true]; cases name <;> cases qualname <;> rfl
    · have ht : computeCrOrigin w.originDepth w.callStack = w.callStack.take w.originDepth :=
        crOriginTake_proven _ _
      simp only [pyCoroNew, hd, ite_false, ht]; cases name <;> cases qualname <;> rfl
  · cases name <;> cases qualname <;> rfl
  · rw [attrsOf_eq]
  · simp [genGetframe, genGetFrameNamed, ha, hg, FrameState.finished, FrameState.toInt]
  · simp [genGetcode, genGetCodeNamed, ha, hg, pyGenGetCode]

/-! ## `frame.clear()` on a generator's frame -/

/-- `_PyGen_ClearFrame` (:178-203) for every state: a finished object is left alone (0); a running
one is refused with "cannot clear an executing frame" and a suspended one (either suspended state)
with "cannot clear an suspended frame", both `RuntimeError` with nothing changed; a just-created
one becomes `FRAME_CLEARED` first, then, only when its code has `CO_COROUTINE`, the never-awaited
warning runs (Python code) in that cleared world, and then the generator gives its frame up (where it goes is in CoreLibs/Gcl). -/
def GenClearFrameOutcomes : Prop :=
  ∀ (V X : Type) (h : Hooks V X) (w : World V X) (r : Ref),
    ((w.get r).state = .cleared → pyGenClearFrame h w r = (w, .ok)) ∧
    ((w.get r).state = .executing →
      pyGenClearFrame h w r = (w, .fail (some (Exc.runtimeError "cannot clear an executing frame")))) ∧
    ((w.get r).state = .suspended ∨ (w.get r).state = .suspendedYieldFrom →
      pyGenClearFrame h w r = (w, .fail (some (Exc.runtimeError "cannot clear an suspended frame")))) ∧
    ((w.get r).state = .created →
      ((w.get r).code.flags &&& 0x80 ≠ 0 →
        pyGenClearFrame h w r =
          (let w2 := h.warnUnawaitedCoro (w.setState r .cleared) r
           (w2.set r { w2.get r with stackTop := .none }, .ok))) ∧
      ((w.get r).code.flags &&& 0x80 = 0 → pyGenClearFrame h w r = (clearedWorld w r, .ok)))

theorem genClearFrameOutcomes_proven : GenClearFrameOutcomes := by
  intro V X h w r
  refine ⟨fun hs => ?_, fun hs => ?_, fun hs => ?_, fun hs => ⟨fun hf => ?_, fun hf => ?_⟩⟩
  · simp [pyGenClearFrame, hs, FrameState.finished, FrameState.toInt]
  · simp [pyGenClearFrame, hs, FrameState.finished, FrameState.toInt]
  · rcases hs with hs | hs <;>
      simp [pyGenClearFrame, hs, FrameState.finished, FrameState.toInt, FrameState.isSuspended]
  · have hc : (pyGenGetCode ((w.setState r .cleared).get r)).hasFlag CO_COROUTINE = true := by
      simpa [pyGenGetCode, World.setState, Code.hasFlag, CO_COROUTINE] using hf
    simp only [pyGenClearFrame, hs, hc, ite_true]
    simp [FrameState.finished, FrameState.toInt, FrameState.isSuspended, genClearFrame]
  · have hc : (pyGenGetCode ((w.setState r .cleared).get r)).hasFlag CO_COROUTINE = false := by
      simpa [pyGenGetCode, World.setState, Code.hasFlag, CO_COROUTINE] using hf
    simp only [pyGenClearFrame, hs, hc]
    simp [FrameState.finished, FrameState.toInt, FrameState.isSuspended, genClearFrame_setState,
      clearedWorld]

/-! ## `StopIteration` values -/

/-- `_PyGen_SetStopIterationValue` (:783-799) for every constructor behaviour and value: the class
is called with no argument for NULL and with the value otherwise; a failed call is -1 with its
exception, a successful one is 0 with the instance. With CPython's `StopIteration`
(`StopIteration_init`, `Objects/exceptions.c:750-765`) the instance's `value` is the value itself,
a tuple or an exception instance included (no `PyErr_SetObject` unpacking), and `None` for NULL.
`_PyGen_FetchStopIterationValue` (:811-826): nothing pending is 0 with `None`; another exception is
-1 and stays pending; a `StopIteration` whose `value` slot is set is 0 with that value; so the
value set is the value fetched. Values are compared as model values (object identity is not
modelled). The instance with a value is the `setStopIterationValue` the rest of the model raises
(`gen_set_stop_iteration`, `async_gen_unwrap_value`). -/
def GenStopIterationValue : Prop :=
  ∀ (V : Type) (call : StopIterationCall V) (value : Option (Obj V)),
    (∀ e, call value = .error e → pyGenSetStopIterationValue call value = (-1, e)) ∧
    (∀ x, call value = .ok x → pyGenSetStopIterationValue call value = (0, x)) ∧
    pyGenSetStopIterationValue stopIterationCall value =
      (0, ⟨.stopIteration, "StopIteration", "", value.getD .none⟩) ∧
    pyGenFetchStopIterationValue
        (some ((pyGenSetStopIterationValue stopIterationCall value).2, some (value.getD .none))) =
      .ok (value.getD .none) ∧
    pyGenFetchStopIterationValue (none : Option (Exc V × Option (Obj V))) = .ok .none ∧
    (∀ (e : Exc V) slot, e.kind ≠ .stopIteration →
      pyGenFetchStopIterationValue (some (e, slot)) = .err e) ∧
    (∀ (e : Exc V) v, e.kind = .stopIteration →
      pyGenFetchStopIterationValue (some (e, some v)) = .ok v) ∧
    (∀ v : Obj V, pyGenSetStopIterationValue stopIterationCall (some v) = (0, setStopIterationValue v))

theorem genStopIterationValue_proven : GenStopIterationValue := by
  intro V call value
  refine ⟨fun e he => ?_, fun x hx => ?_, ?_, ?_, rfl, fun e slot hk => ?_, fun e v hk => ?_,
    fun v => rfl⟩
  · cases value <;> simp [pyGenSetStopIterationValue, he] <;> simp_all
  · cases value <;> simp [pyGenSetStopIterationValue, hx] <;> simp_all
  · cases value <;> rfl
  · cases value <;> simp [pyGenSetStopIterationValue, stopIterationCall,
      pyGenFetchStopIterationValue, Exc.isStopIteration]
  · simp [pyGenFetchStopIterationValue, Exc.isStopIteration, hk]
  · simp [pyGenFetchStopIterationValue, Exc.isStopIteration, hk]

/-- `_PyGen_FetchStopIterationValue` never crashes, whatever exception is pending. -/
def GenFetchStopIterationNoCrash : Prop :=
  ∀ (V : Type) (pending : Option (Exc V × Option (Obj V))),
    pyGenFetchStopIterationValue pending ≠ .nullDeref

/-- Refuted: a pending `StopIteration` (subclass) instance whose `value` slot is NULL, which is
what `raise S()` raises when `S.__init__` does not call `StopIteration.__init__`
(`BaseException_new` zeroes the slot, only `StopIteration_init` sets it), is read with
`Py_NewRef(NULL)` at :816. `PyIter_Send` (`Objects/abstract.c:2949`) gets there for
`yield from` of an iterator whose `__next__` raises it: the process segfaults
(`bugs/bytecode-gen-fetch-stopiteration-null-value.yaml`). -/
theorem genFetchStopIterationNoCrash_refuted : ¬ GenFetchStopIterationNoCrash := fun hp =>
  hp Unit (some (⟨.stopIteration, "SI", "", .none⟩, none)) rfl

/-! ## `coro.__await__()` -/

/-- `coro_await` (:1295-1304) and the four methods of the wrapper it returns,
`coro_wrapper_iternext` (:1455-1459), `coro_wrapper_send` (:1462-1466), `coro_wrapper_throw`
(:1469-1473) and `coro_wrapper_close` (:1476-1480), on a coroutine, for every state, argument and
frame outcome, with the coroutine's own messages:
* `send(arg)`: a non-None value to a just-started coroutine is the coroutine `TypeError`, a running
  one the coroutine `ValueError`, a finished one "cannot reuse already awaited coroutine", all with
  nothing changed; otherwise the coroutine's frame runs marked running with `arg` pushed, and a
  yield is the value with the frame suspended, a return of `v` is `StopIteration(v)` and an
  exception propagates, both with the frame cleared;
* `__next__()` (`tp_iternext`): the same with `None` pushed, except that a return of `None` is
  NULL with nothing set (the caller's `StopIteration`);
* `throw()`: no arguments or more than three are refused with "throw expected ..." with nothing
  run; one argument on a running or finished coroutine is the running `ValueError` or the reuse
  `RuntimeError`, with nothing changed;
* `close()`: a just-created coroutine is cleared and gives `None`, a finished one gives `None`, a
  running one is the running `ValueError`; a suspended one off the fast path has `GeneratorExit`
  thrown in, and a yield is "coroutine ignored GeneratorExit". -/
def CoroWrapperOutcomes : Prop :=
  ∀ (V X : Type) (h : Hooks V X) (n : Nat) (w : World V X) (r : Ref), (w.get r).kind = .coro →
    let cw := coroAwait r
    (∀ arg : Obj V,
      ((w.get r).state = .created → arg.isNone = false → coroWrapperSend h w cw arg =
        (w, .err (some (Exc.typeError "can't send non-None value to a just-started coroutine")))) ∧
      ((w.get r).state = .executing → coroWrapperSend h w cw arg =
        (w, .err (some (Exc.valueError "coroutine already executing")))) ∧
      ((w.get r).state = .cleared → coroWrapperSend h w cw arg =
        (w, .err (some (Exc.runtimeError "cannot reuse already awaited coroutine")))) ∧
      ((w.get r).state ≠ .executing → (w.get r).state ≠ .cleared →
        ((w.get r).state = .created → arg.isNone = true) →
        ∀ w' o, h.resume (w.setState r .executing) r arg none = (w', o) →
        coroWrapperSend h w cw arg =
          match o with
          | .yielded oparg v nxt top => (afterYield w' r oparg nxt top, .ok v)
          | .returned v => (w'.setState r .cleared, .err (some ⟨.stopIteration, "StopIteration", "", v⟩))
          | .raised e => (w'.setState r .cleared, .err (some e)))) ∧
    ((w.get r).state = .executing → coroWrapperIternext h w cw =
      (w, .err (some (Exc.valueError "coroutine already executing")))) ∧
    ((w.get r).state = .cleared → coroWrapperIternext h w cw =
      (w, .err (some (Exc.runtimeError "cannot reuse already awaited coroutine")))) ∧
    ((w.get r).state ≠ .executing → (w.get r).state ≠ .cleared →
      ∀ w' o, h.resume (w.setState r .executing) r .none none = (w', o) →
      coroWrapperIternext h w cw =
        match o with
        | .yielded oparg v nxt top => (afterYield w' r oparg nxt top, .ok v)
        | .returned v =>
          if v.isNone = true then (w'.setState r .cleared, .err none)
          else (w'.setState r .cleared, .err (some ⟨.stopIteration, "StopIteration", "", v⟩))
        | .raised e => (w'.setState r .cleared, .err (some e))) ∧
    coroWrapperThrow h n w cw [] =
      (w, .err (some (Exc.typeError "throw expected at least 1 argument, got 0"))) ∧
    (∀ args : List (Obj V), args.length > 3 → coroWrapperThrow h n w cw args =
      (w, .err (some (Exc.typeError s!"throw expected at most 3 arguments, got {args.length}")))) ∧
    (∀ typ, (w.get r).state = .executing → coroWrapperThrow h (n + 1) w cw [typ] =
      (w, .err (some (Exc.valueError "coroutine already executing")))) ∧
    (∀ typ, (w.get r).state = .cleared → coroWrapperThrow h (n + 1) w cw [typ] =
      (w, .err (some (Exc.runtimeError "cannot reuse already awaited coroutine")))) ∧
    ((w.get r).state = .created → coroWrapperClose h (n + 1) w cw = (clearedWorld w r, .ok .none)) ∧
    ((w.get r).state = .cleared → coroWrapperClose h (n + 1) w cw = (w, .ok .none)) ∧
    ((w.get r).state = .executing → coroWrapperClose h (n + 1) w cw =
      (w, .err (some (Exc.valueError "coroutine already executing")))) ∧
    ((w.get r).state = .suspended → ¬ FastClose (w.get r).instr w → ∀ w' oparg v nxt top,
      h.resume (w.setState r .executing) r .none (some Exc.generatorExit) =
        (w', .yielded oparg v nxt top) →
      coroWrapperClose h (n + 1) w cw =
        (afterYield w' r oparg nxt top, .err (some (Exc.runtimeError "coroutine ignored GeneratorExit"))))

theorem isNonNull_some (arg : Obj V) : isNonNull (some arg) = !arg.isNone := by
  cases arg <;> rfl

theorem coroWrapperOutcomes_proven : CoroWrapperOutcomes := by
  intro V X h n w r hk
  have so := genSendExOutcomes_proven V X h w r
  have co := genCloseOutcomes_proven V X h n w r
  have to := genThrowFOutcomes_proven V X h n w r
  have ta := genThrowArgs_proven V X h (n + 1) w r
  have ta0 := genThrowArgs_proven V X h n w r
  refine ⟨fun arg => ⟨fun hs hn => ?_, fun hs => ?_, fun hs => ?_, fun he hc hcr w' o hres => ?_⟩,
    fun hs => ?_, fun hs => ?_, fun he hc w' o hres => ?_, ta0.1, ta0.2.1,
    fun typ hs => ?_, fun typ hs => ?_, fun hs => ?_, fun hs => ?_, fun hs => ?_,
    fun hs hf w' oparg v nxt top hres => ?_⟩
  · have hnn : isNonNull (some arg) = true := by rw [isNonNull_some, hn]; rfl
    simp only [coroWrapperSend, coroAwait, genSend, (so (some arg)).1 hs hnn, sendResultToRet,
      cantSendMsg, hk]
  · simp only [coroWrapperSend, coroAwait, genSend, genAlreadyExecuting_proven V X h w r _ hs,
      sendResultToRet, alreadyExecutingMsg, hk]
  · simp only [coroWrapperSend, coroAwait, genSend, (so (some arg)).2.1 hs, hk, ite_true,
      sendResultToRet]
  · have hn : ¬ ((w.get r).state = .created ∧ isNonNull (some arg) = true) := by
      rintro ⟨h1, h2⟩; rw [isNonNull_some, hcr h1] at h2; exact absurd h2 (by decide)
    simp only [coroWrapperSend, coroAwait, genSend, (so (some arg)).2.2 he hc hn w' o hres]
    cases o with
    | yielded oparg v nxt top => rfl
    | raised e => rfl
    | returned v =>
      simp only [Option.isNone_some, Bool.false_eq_true, and_false, ite_false, sendResultToRet, hk,
        reduceCtorEq]
      cases v <;> simp [Obj.isNone, Exc.stopIterationNone, setStopIterationValue]
  · simp only [coroWrapperIternext, coroAwait, genIternext, genAlreadyExecuting_proven V X h w r _ hs,
      iterResultToRet, alreadyExecutingMsg, hk]
  · simp only [coroWrapperIternext, coroAwait, genIternext, (so none).2.1 hs, hk, ite_true,
      iterResultToRet]
  · have hn : ¬ ((w.get r).state = .created ∧ isNonNull (none : Option (Obj V)) = true) := by
      simp [isNonNull]
    simp only [coroWrapperIternext, coroAwait, genIternext, (so none).2.2 he hc hn w' o hres]
    cases o with
    | yielded oparg v nxt top => rfl
    | raised e => rfl
    | returned v =>
      cases v <;> simp [Obj.isNone, iterResultToRet, hk, setStopIterationValue]
  · have := ta.2.2.1 typ
    simp only [coroWrapperThrow, coroAwait, this, (to true typ none none).1 hs, alreadyExecutingMsg, hk]
  · have := ta.2.2.1 typ
    simp only [coroWrapperThrow, coroAwait, this, (to true typ none none).2.1 hs hk]
  · simp only [coroWrapperClose, coroAwait, co.1 hs]
  · simp only [coroWrapperClose, coroAwait, co.2.1 hs]
  · simp only [coroWrapperClose, coroAwait, co.2.2.1 hs, alreadyExecutingMsg, hk]
  · simp only [coroWrapperClose, coroAwait, (co.2.2.2.1 hs).2 hf w' _ hres, closeOutcome, hk]

end PyLean.Bytecode.GenObj

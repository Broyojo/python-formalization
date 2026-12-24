import PyLean.Bytecode.SpecIterTier2

/-!
Tier-2 guard and stack uops of `Python/bytecodes.c` (`:325-330`, `:6074-6134`, `:6184-6201`,
`:6233-6261`), and `JUMP_BACKWARD_NO_JIT` (`:3550-3553`).

The branch guards replace `POP_JUMP_IF_*` in a trace: the translator records which way the branch
went (`jump_happened`, the low bit of the branch's cache), emits `BRANCH_TO_GUARD[op][jump_happened]`
(`Python/optimizer.c:516-526`) and gives it as exit target the successor that was not recorded
(`:912-932`: `computed_jump_instr` when the jump did not happen, `computed_next_instr`, which skips
a `NOT_TAKEN`, when it did). The guard pops the flag and then, `AT_END_EXIT_IF`, exits after the
pop (`storage.clear_inputs`, `Tools/cases_generator/tier2_generator.py:184-186`). So on the
recorded outcome the trace goes on with the flag popped, which is where tier 1 goes, and on the
other outcome tier 1 resumes at the other successor with the flag popped, which is where tier 1
goes too. `traceExit` is that exit (`SpecIterTier2.lean`).

As in `SpecIterTier2.lean`, these uops cannot run on the pod's interpreter (no tier 2 built);
each theorem ties the uop to the tier-1 instruction the trace stands for.
-/

namespace PyLean.Bytecode.Uop

open PyLean.Bytecode

/-- `:6074-6078`: `PyStackRef_IsTrue(flag)` (the flag is `Py_True`), the flag popped, then
`AT_END_EXIT_IF(!is_true)`. -/
def _GUARD_IS_TRUE_POP (target : Nat) : M Unit := do
  match ← popN 1 with
  | [flag] => if flag != .bool true then traceExit target
  | _ => fault "arity"

/-- `:6080-6084`: as `_GUARD_IS_TRUE_POP`, exiting unless the flag is `Py_False`. -/
def _GUARD_IS_FALSE_POP (target : Nat) : M Unit := do
  match ← popN 1 with
  | [flag] => if flag != .bool false then traceExit target
  | _ => fault "arity"

/-- `:6108-6115`: a value that is not `None` is closed and the uop exits (`AT_END_EXIT_IF(1)`, after
the pop); `None` is popped. -/
def _GUARD_IS_NONE_POP (target : Nat) : M Unit := do
  match ← popN 1 with
  | [v] => if v != .none then traceExit target
  | _ => fault "arity"

/-- `:6117-6121`: the value is closed, then `AT_END_EXIT_IF(is_none)`. -/
def _GUARD_IS_NOT_NONE_POP (target : Nat) : M Unit := do
  match ← popN 1 with
  | [v] => if v == .none then traceExit target
  | _ => fault "arity"

/-- `:6086-6095`: `set = (1 << oparg) & flag.bits`, the flag popped, `AT_END_EXIT_IF(set == 0)`.
`bits v` is the word of the stack reference to `v` (`flag.bits`, the object's address with the tag
bits, which lie below bit 4), a fact of the build; `replicate(4:8)` gives `oparg` 4 to 7. -/
def _GUARD_BIT_IS_SET_POP (bits : Val → Nat) (oparg target : Nat) : M Unit := do
  match ← popN 1 with
  | [flag] => if (1 <<< oparg) &&& bits flag == 0 then traceExit target
  | _ => fault "arity"

/-- `:6097-6106`: as `_GUARD_BIT_IS_SET_POP`, with `AT_END_EXIT_IF(set != 0)`. -/
def _GUARD_BIT_IS_UNSET_POP (bits : Val → Nat) (oparg target : Nat) : M Unit := do
  match ← popN 1 with
  | [flag] => if (1 <<< oparg) &&& bits flag != 0 then traceExit target
  | _ => fault "arity"

/-- `BRANCH_TO_GUARD[opcode - POP_JUMP_IF_FALSE][jump_happened]`, `Python/optimizer.c:516-526`. -/
def branchToGuard : Op → Bool → Nat → M Unit
  | .POP_JUMP_IF_FALSE, false => _GUARD_IS_TRUE_POP
  | .POP_JUMP_IF_FALSE, true => _GUARD_IS_FALSE_POP
  | .POP_JUMP_IF_TRUE, false => _GUARD_IS_FALSE_POP
  | .POP_JUMP_IF_TRUE, true => _GUARD_IS_TRUE_POP
  | .POP_JUMP_IF_NONE, false => _GUARD_IS_NOT_NONE_POP
  | .POP_JUMP_IF_NONE, true => _GUARD_IS_NONE_POP
  | .POP_JUMP_IF_NOT_NONE, false => _GUARD_IS_NONE_POP
  | .POP_JUMP_IF_NOT_NONE, true => _GUARD_IS_NOT_NONE_POP
  | _, _ => fun _ => fault "not a conditional branch"

/-- `:325-330`: `(value -- trash)`: the local's old value (which may be `NULL`) comes out as `trash`
and `value` goes into the local. -/
def _SWAP_FAST (e : Env) : M Unit := stk 1 1 fun
  | [v] => do
    let tmp ← getLocal e.oparg
    setLocal e.oparg v
    pure [tmp]
  | _ => fault "arity"

/-- `:6196-6201`: `temp = top; top = middle; middle = bottom; bottom = temp`. -/
def _RROT_3 : M Unit := stk 3 3 fun
  | [b, m, t] => pure [t, b, m]
  | _ => fault "arity"

/-- `:6127-6129`: `frame->instr_ptr = (_Py_CODEUNIT *)instr_ptr`. -/
def _SET_IP (ip : Nat) : M Unit := BM.lift (modifyFrame fun f => { f with instrPtr := ip })

/-- `:6131-6134`: `DEOPT_IF(!_PyThreadState_HasStackSpace(tstate, framesize))`. The answer for the
callee's `co_framesize` is the `stackSpace` oracle, as for `_CHECK_STACK_SPACE`. -/
def _CHECK_STACK_SPACE_OPERAND : M Unit := guardTop 0 fun _ => do return !(← hasStackSpace)

/-- `:6184-6186`: `DEOPT_IF(!current_executor->vm_data.valid)`; `valid` is the executor's flag,
which watchers clear when a dependency of the trace changes. -/
def _CHECK_VALIDITY (valid : Bool) : M Unit := BM.lift (deoptIf !valid)

/-- `:6233-6238`: `_Py_HandlePending(tstate)`; when it fails, `GOTO_TIER_ONE(NULL)` takes tier 1's
error path with the exception it set; otherwise tier 1 resumes at the uop's target, the
instruction (`.deopt`). The model's `checkPeriodics` is the handler's outcome. -/
def _HANDLE_PENDING_AND_DEOPT : M Unit := BM.lift fun r =>
  match (checkPeriodics : RM Unit) r.rt with
  | .ok () rt => .error .deopt { r with rt := rt }
  | .error x rt => .error x { r with rt := rt }

/-- `:6253-6261` (the Emscripten signal clock is not on this build):
`HANDLE_PENDING_AND_DEOPT_IF(eval_breaker != iversion)`. With no monitoring tool the code's
instrumentation version is the version bits of `eval_breaker`, so the two differ exactly when an
event bit is set (as in `_RESUME_CHECK`). An event whose handlers succeed is `pendingExc = .null`:
C then deopts to the uop's target, which the translator sets to the next instruction when the uop
replaces `_CHECK_PERIODIC_AT_END` and to the `RESUME_CHECK` itself when it replaces that
(`Python/optimizer.c:994-1006`, `:942-948`), and tier 1 there runs on as the trace would have, so the
model passes. -/
def _TIER2_RESUME_CHECK : M Unit := fun s =>
  if s.regs.rt.pendingExc == .null then .ok () s else _HANDLE_PENDING_AND_DEOPT s

end PyLean.Bytecode.Uop

namespace PyLean.Bytecode

open Uop

/-! ## The branch guards -/

/-- Whether tier-1 `POP_JUMP_IF_*` jumps on `v` (`Python/bytecodes.c:3621-3654`). -/
def tookBranch : Op → Val → Bool
  | .POP_JUMP_IF_FALSE, .bool b => !b
  | .POP_JUMP_IF_TRUE, .bool b => b
  | .POP_JUMP_IF_NONE, v => v == .none
  | .POP_JUMP_IF_NOT_NONE, v => !(v == .none)
  | _, _ => false

/-- `_GUARD_IS_TRUE_POP`, `_GUARD_IS_FALSE_POP`, `_GUARD_IS_NONE_POP` and `_GUARD_IS_NOT_NONE_POP`
(`Python/bytecodes.c:6074-6084`, `:6108-6121`, tier 2), as the translator places them: for each of
the four branch opcodes and each recorded outcome `jh`, the guard `BRANCH_TO_GUARD[op][jh]` with
the other successor as its exit target, on every stack the branch can see (a bool under
`POP_JUMP_IF_TRUE`/`FALSE`, whose `assert(PyStackRef_BoolCheck(cond))` the compiler's `TO_BOOL`
guarantees; any value under the `None` forms): when tier 1 would go the recorded way, the guard pops
the value and the trace goes on; when it would go the other way, the guard pops the value and
exits, and tier 1 resumes at exactly the state tier-1 `POP_JUMP_IF_*` leaves (the value popped,
`next_instr` at the branch target, or after the `NOT_TAKEN` that marks the fall-through). -/
def BranchGuardRules : Prop := ∀ (e : Env) (regs : Regs) (rest : List Val) (c : Code) (op : Op) (jh : Bool)
    (v : Val),
  e.P[regs.frame.code]? = some c →
  op ∈ [.POP_JUMP_IF_FALSE, .POP_JUMP_IF_TRUE, .POP_JUMP_IF_NONE, .POP_JUMP_IF_NOT_NONE] →
  ((op = .POP_JUMP_IF_FALSE ∨ op = .POP_JUMP_IF_TRUE) → ∃ b, v = .bool b) →
  execOp e op ⟨regs, v :: rest⟩ = .ok () (afterBranch regs rest c e.oparg (tookBranch op v)) ∧
  branchToGuard op jh (branched ⟨regs, rest⟩ c e.oparg !jh) ⟨regs, v :: rest⟩ =
    if tookBranch op v = jh then .ok () ⟨regs, rest⟩
    else .error .dispatch (afterBranch regs rest c e.oparg (tookBranch op v))

theorem branchGuardRules_proven : BranchGuardRules := by
  intro e regs rest c op jh v hc hop hb
  have hbr := branchRules_proven e regs rest c
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl | rfl
  · obtain ⟨b, rfl⟩ := hb (Or.inl rfl)
    refine ⟨?_, ?_⟩
    · have := (hbr b .none hc).2.1; cases b <;> simpa [tookBranch] using this
    · cases b <;> cases jh <;>
        bc_simp [branchToGuard, _GUARD_IS_TRUE_POP, _GUARD_IS_FALSE_POP, tookBranch, traceExit, setNext,
          afterBranch]
  · obtain ⟨b, rfl⟩ := hb (Or.inr rfl)
    refine ⟨?_, ?_⟩
    · have := (hbr b .none hc).1; cases b <;> simpa [tookBranch] using this
    · cases b <;> cases jh <;>
        bc_simp [branchToGuard, _GUARD_IS_TRUE_POP, _GUARD_IS_FALSE_POP, tookBranch, traceExit, setNext,
          afterBranch]
  · refine ⟨by simpa [tookBranch] using (hbr true v hc).2.2.1, ?_⟩
    by_cases hv : v = .none
    · subst hv
      cases jh <;>
        bc_simp [branchToGuard, _GUARD_IS_NONE_POP, _GUARD_IS_NOT_NONE_POP, tookBranch, traceExit, setNext,
          afterBranch]
    · have hvb : (v == .none) = false := by simpa using hv
      cases jh <;>
        bc_simp [branchToGuard, _GUARD_IS_NONE_POP, _GUARD_IS_NOT_NONE_POP, tookBranch, traceExit, setNext,
          afterBranch, hv, hvb]
  · refine ⟨by simpa [tookBranch] using (hbr true v hc).2.2.2, ?_⟩
    by_cases hv : v = .none
    · subst hv
      cases jh <;>
        bc_simp [branchToGuard, _GUARD_IS_NONE_POP, _GUARD_IS_NOT_NONE_POP, tookBranch, traceExit, setNext,
          afterBranch]
    · have hvb : (v == .none) = false := by simpa using hv
      cases jh <;>
        bc_simp [branchToGuard, _GUARD_IS_NONE_POP, _GUARD_IS_NOT_NONE_POP, tookBranch, traceExit, setNext,
          afterBranch, hv, hvb]

/-! ## The bit-test guards -/

/-- `_GUARD_BIT_IS_SET_POP` and `_GUARD_BIT_IS_UNSET_POP` (`Python/bytecodes.c:6086-6106`, tier 2):
the optimizer puts one of them in place of `_GUARD_IS_TRUE_POP`/`_GUARD_IS_FALSE_POP` on a flag it
does not know (`Python/optimizer_bytecodes.c:1961-1999`), testing a bit `b` in 4..7 in which the
stack references of `True` and `False` differ (`get_test_bit_for_bools`,
`Python/optimizer_analysis.c:516-530`), `_SET_` when the bit is set in `True`
(`test_bit_set_in_true`, `:533-541`) for `_GUARD_IS_TRUE_POP` and the other one for
`_GUARD_IS_FALSE_POP`. For every word layout `bits` of the build and every such bit, the chosen
guard behaves as the guard it replaces on every bool flag (the only values a branch sees), with
the same exit target. -/
def BitGuardRules : Prop := ∀ (bits : Val → Nat) (b target : Nat) (regs : Regs) (rest : List Val) (flag : Bool),
  4 ≤ b → b < 8 →
  ((1 <<< b) &&& bits (.bool true) == 0) ≠ ((1 <<< b) &&& bits (.bool false) == 0) →
  (if (1 <<< b) &&& bits (.bool true) != 0 then _GUARD_BIT_IS_SET_POP bits b target
    else _GUARD_BIT_IS_UNSET_POP bits b target) ⟨regs, .bool flag :: rest⟩ =
      _GUARD_IS_TRUE_POP target ⟨regs, .bool flag :: rest⟩ ∧
  (if (1 <<< b) &&& bits (.bool true) != 0 then _GUARD_BIT_IS_UNSET_POP bits b target
    else _GUARD_BIT_IS_SET_POP bits b target) ⟨regs, .bool flag :: rest⟩ =
      _GUARD_IS_FALSE_POP target ⟨regs, .bool flag :: rest⟩

theorem bitGuardRules_proven : BitGuardRules := by
  intro bits b target regs rest flag _ _ hd
  have ht' : ((1 <<< b) &&& bits (.bool true) == 0) = decide ((1 <<< b) &&& bits (.bool true) = 0) := by
    by_cases h : (1 <<< b) &&& bits (.bool true) = 0 <;> simp [h]
  have hf' : ((1 <<< b) &&& bits (.bool false) == 0) = decide ((1 <<< b) &&& bits (.bool false) = 0) := by
    by_cases h : (1 <<< b) &&& bits (.bool false) = 0 <;> simp [h]
  by_cases ht : (1 <<< b) &&& bits (.bool true) = 0 <;> by_cases hf : (1 <<< b) &&& bits (.bool false) = 0 <;>
    simp [ht', hf', ht, hf] at hd <;> cases flag <;>
    bc_simp [_GUARD_BIT_IS_SET_POP, _GUARD_BIT_IS_UNSET_POP, _GUARD_IS_TRUE_POP, _GUARD_IS_FALSE_POP, ht, hf]

/-! ## `_SWAP_FAST`, `_RROT_3` -/

/-- `_SWAP_FAST` (`Python/bytecodes.c:325-330`): on a frame whose `localsplus` has slot `oparg` (a
compiler invariant), it stores the top into the local and leaves the local's old value (`NULL`
when unbound) in its place; and `STORE_FAST` is `_SWAP_FAST + POP_TOP` (`:323`) on every such
stack, so the tier-1 `STORE_FAST` the difftest runs is this body. -/
def SwapFastRules : Prop := ∀ (e : Env) (regs : Regs) (v : Val) (rest : List Val) (h : e.oparg < regs.frame.fast.size),
  _SWAP_FAST e ⟨regs, v :: rest⟩ =
    .ok () ⟨{ regs with frame := { regs.frame with fast := regs.frame.fast.setIfInBounds e.oparg v } },
      regs.frame.fast[e.oparg] :: rest⟩ ∧
  execOp e .STORE_FAST ⟨regs, v :: rest⟩ = (do _SWAP_FAST e; POP_TOP) ⟨regs, v :: rest⟩

theorem swapFastRules_proven : SwapFastRules := by
  intro e regs v rest h
  have hg : getLocal e.oparg regs = .ok regs.frame.fast[e.oparg] regs := by
    simp [getLocal, h]
  refine ⟨?_, ?_⟩
  · bc_simp [_SWAP_FAST, hg, setLocal]
  · bc_simp [execOp, STORE_FAST, _SWAP_FAST, POP_TOP, hg, setLocal]

/-- `_RROT_3` (`Python/bytecodes.c:6196-6201`, tier 2; no optimizer pass of 3.15.2 emits it): the
top three values rotate so that the old top is at the bottom and the other two move up one; three
rotations are the identity; nothing else changes. -/
def Rrot3Rules : Prop := ∀ (regs : Regs) (b m t : Val) (rest : List Val),
  _RROT_3 ⟨regs, t :: m :: b :: rest⟩ = .ok () ⟨regs, m :: b :: t :: rest⟩ ∧
  (do _RROT_3; _RROT_3; _RROT_3) ⟨regs, t :: m :: b :: rest⟩ = .ok () ⟨regs, t :: m :: b :: rest⟩

theorem rrot3Rules_proven : Rrot3Rules := by
  intro regs b m t rest
  exact ⟨by bc_simp [_RROT_3], by bc_simp [_RROT_3]⟩

/-! ## `_SET_IP`, `_CHECK_STACK_SPACE_OPERAND`, `_CHECK_VALIDITY` -/

/-- `_SET_IP` (`Python/bytecodes.c:6127-6129`, tier 2): it sets `frame->instr_ptr` and changes
nothing else. The translator emits it at the start of every instruction that saves its position,
with the instruction's own address (`Python/optimizer.c:907-909`), which is where tier-1 dispatch
puts `frame->instr_ptr` (`frame->instr_ptr = next_instr` before the body, `beginInstr`), so
tracebacks and `f_lineno` see the same instruction. -/
def SetIpRules : Prop := ∀ (s : St) (ip : Nat) (o : Op),
  _SET_IP ip s = .ok () ⟨{ s.regs with frame := { s.regs.frame with instrPtr := ip } }, s.stack⟩ ∧
  (o ≠ .END_FOR → (beginInstr o s).regs.frame.instrPtr = s.regs.next ∧
    _SET_IP s.regs.next s = .ok () ⟨{ s.regs with frame := (beginInstr o s).regs.frame }, s.stack⟩)

theorem setIpRules_proven : SetIpRules := by
  intro s ip o
  refine ⟨by simp [_SET_IP, BM.lift, modifyFrame], fun ho => ?_⟩
  have hb : (o == .END_FOR) = false := by simpa using ho
  refine ⟨by simp [beginInstr, hb], ?_⟩
  simp [_SET_IP, BM.lift, modifyFrame, beginInstr, hb]

/-- `_CHECK_STACK_SPACE_OPERAND` (`Python/bytecodes.c:6131-6134`, tier 2), which the optimizer puts
in place of `_CHECK_STACK_SPACE` with the callee's `co_framesize` as operand
(`Python/optimizer_bytecodes.c:1537-1544`): it never raises (in particular no `RecursionError` or
`MemoryError`); it passes changing nothing when the data stack has room and exits with the state
unchanged when it has not; and it is `_CHECK_STACK_SPACE` (`:4604-4609`) on every state. -/
def CheckStackSpaceOperandRules : Prop := ∀ (s : St),
  _CHECK_STACK_SPACE_OPERAND s = (if s.regs.rt.stackSpace then .ok () s else .error .deopt s) ∧
  _CHECK_STACK_SPACE_OPERAND s = _CHECK_STACK_SPACE s

theorem checkStackSpaceOperandRules_proven : CheckStackSpaceOperandRules := by
  intro s
  obtain ⟨regs, stack⟩ := s
  refine ⟨?_, ?_⟩
  · cases h : regs.rt.stackSpace <;> bc_simp [_CHECK_STACK_SPACE_OPERAND, hasStackSpace, h]
  · cases h : regs.rt.stackSpace <;>
      bc_simp [_CHECK_STACK_SPACE_OPERAND, _CHECK_STACK_SPACE, hasStackSpace, h]

/-- `_CHECK_VALIDITY` (`Python/bytecodes.c:6184-6186`, tier 2, before every instruction of a trace,
`Python/optimizer.c:905`): it passes changing nothing while the executor is valid and otherwise
exits with the state unchanged to the instruction, so that tier 1 runs it: an invalidated trace
(a watched dict, type or code object changed) is never run on. -/
def CheckValidityRules : Prop := ∀ (s : St) (valid : Bool) (rest g : M Unit),
  (valid = true → (do _CHECK_VALIDITY valid; rest) s = rest s) ∧
  (valid = false → _CHECK_VALIDITY valid s = .error .deopt s ∧ withDeopt (do _CHECK_VALIDITY valid; rest) g s = g s)

theorem checkValidityRules_proven : CheckValidityRules := by
  intro s valid rest g
  refine ⟨fun h => ?_, fun h => ?_⟩
  · subst h; bc_simp [_CHECK_VALIDITY]
  · subst h
    have h1 : _CHECK_VALIDITY false s = .error .deopt s := by bc_simp [_CHECK_VALIDITY]
    exact ⟨h1, withDeopt_of (s' := s) (by simp [bind, EStateM.bind, h1])⟩

/-! ## `_TIER2_RESUME_CHECK`, `_HANDLE_PENDING_AND_DEOPT` -/

/-- `_TIER2_RESUME_CHECK` (`Python/bytecodes.c:6253-6261`) and `_HANDLE_PENDING_AND_DEOPT`
(`:6233-6238`), tier 2. The translator emits `_TIER2_RESUME_CHECK` for `RESUME`/`RESUME_CHECK`
(`Python/optimizer.c:942-948`) and in place of `_CHECK_PERIODIC_AT_END`, except after
`LOAD_SPECIAL`, where it emits `_NOP` (`:994-1006`). For every state: with nothing pending (or
handlers that succeed) it passes changing nothing; with a pending event whose handler raises it
raises that exception with the event consumed and the stack unchanged; so it is `_CHECK_PERIODIC`
on every state and `_CHECK_PERIODIC_AT_END` wherever the instruction before is not `LOAD_SPECIAL`.
`_HANDLE_PENDING_AND_DEOPT` raises what the handler raises, and with nothing to raise exits to the
instruction with the state unchanged. -/
def Tier2ResumeCheckRules : Prop := ∀ (e : Env) (s : St),
  _TIER2_RESUME_CHECK s = _CHECK_PERIODIC s ∧
  ((s.regs.frame.instrPtr = 0 ∨
      ((e.P[s.regs.frame.code]?).bind fun c => c.instrs[s.regs.frame.instrPtr - 1]?).map (·.op) ≠ some .LOAD_SPECIAL) →
    _TIER2_RESUME_CHECK s = _CHECK_PERIODIC_AT_END e s) ∧
  (s.regs.rt.pendingExc = .null → _HANDLE_PENDING_AND_DEOPT s = .error .deopt s) ∧
  (s.regs.rt.pendingExc ≠ .null → _HANDLE_PENDING_AND_DEOPT s = _CHECK_PERIODIC s)

theorem checkPeriodics_not_ok {rt rt' : Rt} {u : Unit} (h : rt.pendingExc ≠ .null) :
    (checkPeriodics : RM Unit) rt ≠ .ok u rt' := by
  have hb : (rt.pendingExc == .null) = false := by simpa using h
  intro hc
  simp only [checkPeriodics, hb, Bool.false_eq_true, ite_false, raiseVal, bind, EStateM.bind] at hc
  split at hc <;> simp [throw, throwThe, MonadExcept.throw, EStateM.throw, MonadExceptOf.throw] at hc

theorem tier2ResumeCheckRules_proven : Tier2ResumeCheckRules := by
  intro e s
  obtain ⟨regs, stack⟩ := s
  have hraise : ∀ x rt, regs.rt.pendingExc ≠ .null →
      (checkPeriodics : RM Unit) regs.rt = .error x rt →
      _HANDLE_PENDING_AND_DEOPT ⟨regs, stack⟩ = .error x ⟨{ regs with rt := rt }, stack⟩ := by
    intro x rt _ h
    bc_simp [_HANDLE_PENDING_AND_DEOPT, h]
  have hper : ∀ x rt, (checkPeriodics : RM Unit) regs.rt = .error x rt →
      _CHECK_PERIODIC ⟨regs, stack⟩ = .error x ⟨{ regs with rt := rt }, stack⟩ := by
    intro x rt h
    bc_simp [_CHECK_PERIODIC, h]
  have hnull : regs.rt.pendingExc = .null → _CHECK_PERIODIC ⟨regs, stack⟩ = .ok () ⟨regs, stack⟩ := by
    intro h
    bc_simp [_CHECK_PERIODIC, checkPeriodics, h]
  have heq : _TIER2_RESUME_CHECK ⟨regs, stack⟩ = _CHECK_PERIODIC ⟨regs, stack⟩ := by
    by_cases h : regs.rt.pendingExc = .null
    · rw [hnull h]; simp [_TIER2_RESUME_CHECK, h]
    · have hb : (regs.rt.pendingExc == .null) = false := by simpa using h
      cases hc : (checkPeriodics : RM Unit) regs.rt with
      | ok u rt => exact absurd hc (checkPeriodics_not_ok h)
      | error x rt =>
        rw [hper x rt hc]; simp [_TIER2_RESUME_CHECK, hb, hraise x rt h hc]
  refine ⟨heq, fun hp => ?_, fun h => ?_, fun h => ?_⟩
  · rw [heq]
    by_cases h : regs.rt.pendingExc = .null
    · rw [hnull h]; simp [_CHECK_PERIODIC_AT_END, BM.lift, checkPeriodicsAtEnd, h]
    · have hb : (regs.rt.pendingExc == .null) = false := by simpa using h
      have hne : ¬ ((regs.frame.instrPtr != 0 &&
          ((e.P[regs.frame.code]?).bind fun c => c.instrs[regs.frame.instrPtr - 1]?).map (·.op) ==
            some .LOAD_SPECIAL) = true) := by
        rcases hp with hp | hp <;> simp_all
      have hat : checkPeriodicsAtEnd e regs = RM.lift checkPeriodics regs := by
        unfold checkPeriodicsAtEnd
        simp only [hb, Bool.false_eq_true, ite_false]
        split
        · rename_i hc; exact absurd hc hne
        · rfl
      simp only [_CHECK_PERIODIC, _CHECK_PERIODIC_AT_END, BM.lift, hat, liftM, monadLift, MonadLift.monadLift]
  · simp only at h
    simp [_HANDLE_PENDING_AND_DEOPT, BM.lift, checkPeriodics, h]
  · cases hc : (checkPeriodics : RM Unit) regs.rt with
    | ok u rt => exact absurd hc (checkPeriodics_not_ok h)
    | error x rt => rw [hraise x rt h hc, hper x rt hc]

/-! ## `JUMP_BACKWARD_NO_JIT` -/

/-- `JUMP_BACKWARD_NO_JIT` (`Python/bytecodes.c:3550-3553`: `_CHECK_PERIODIC +
JUMP_BACKWARD_NO_INTERRUPT`), the form `_SPECIALIZE_JUMP_BACKWARD` (`:3503-3513`) installs when the
interpreter's JIT is off, which it is on a build without tier 2: on every state and oparg it gives
what `JUMP_BACKWARD` gives (the pending-event check first, raising with the stack unchanged and
without jumping, then the jump back by `oparg`). -/
def JumpBackwardNoJit : Prop := ∀ (e : Env) (s : St),
  execOp e .JUMP_BACKWARD_NO_JIT s = execOp e .JUMP_BACKWARD s

theorem jumpBackwardNoJit_proven : JumpBackwardNoJit := by
  intro e s
  simp [execOp, JUMP_BACKWARD_NO_JIT, JUMP_BACKWARD, _SPECIALIZE_JUMP_BACKWARD, bind, EStateM.bind, pure,
    EStateM.pure]

end PyLean.Bytecode

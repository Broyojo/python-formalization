import PyLean.Bytecode.SpecLocals
import PyLean.Bytecode.Builtins

/-! The opcodes that push one value: the machine of `PyLean/Bytecode` runs them, and each statement gives the whole state after it. -/

namespace PyLean.CoreLibs.Easy.Ops

open PyLean.Bytecode

/-- `_LOAD_CONST_INLINE` and `_LOAD_CONST_INLINE_BORROW`, `Python/bytecodes.c:6188-6194`: `value` is the operand `ptr` of the micro-operation. A borrow is a copy, as
reference counts are not modelled. -/
def loadConstInline (ptr : Val) : M Unit := stk 0 1 fun _ => pure [ptr]
def loadConstInlineBorrow (ptr : Val) : M Unit := stk 0 1 fun _ => pure [ptr]

def push (s : St) (v : Val) : St := { s with stack := v :: s.stack }
/-- Each opcode, from every state; the local and the constant exist, which the compiler makes sure of. -/
def OpsRow : Prop := ∀ (e : Env) (s : St),
  (∀ v, s.regs.frame.fast[e.oparg]? = some v → execOp e .LOAD_FAST s = .ok () (push s v) ∧ execOp e .LOAD_FAST_BORROW s = .ok () (push s v)) ∧
  (∀ c v, e.P[s.regs.frame.code]? = some c → c.consts[e.oparg]? = some v → execOp e .LOAD_CONST s = .ok () (push s v)) ∧
  execOp e .LOAD_SMALL_INT s = .ok () (push s (.int e.oparg)) ∧
  execOp e .PUSH_NULL s = .ok () (push s .null) ∧
  (∀ receiver index value rest, s.stack = value :: index :: receiver :: rest → execOp e .END_SEND s = .ok () { s with stack := value :: rest }) ∧
  (∀ ptr, loadConstInline ptr s = .ok () (push s ptr) ∧ loadConstInlineBorrow ptr s = .ok () (push s ptr))
theorem opsRow_proven : OpsRow := by
  intro e s
  refine ⟨fun v h => loadFastPushes_proven e s v h, fun c v h g => ?_, rfl, rfl, fun r i v rest h => ?_, fun ptr => ⟨rfl, rfl⟩⟩
  · show stk 0 1 _ s = _
    exact stk_ok (outs := [v]) (r := s.regs) (by simp) (by simp [Uop.getConst, bind, EStateM.bind, getCode_ok h, g, pure, EStateM.pure]) rfl
  · show stk 3 1 _ s = _
    have := stk_ok (p := 3) (q := 1) (s := s) (outs := [v]) (r := s.regs) (f := fun | [_, _, v] => pure [v] | _ => fault "arity") (by simp [h]) (by simp [h, pure, EStateM.pure]) rfl
    exact this.trans (by simp [h])

/-- Wrong ones: a load of the next local, a load that pushes nothing, and an END_SEND that gives the receiver. -/
def OpsWrong : Prop :=
  ¬ (∀ (e : Env) (s : St) v, s.regs.frame.fast[e.oparg]? = some v → execOp { e with oparg := e.oparg + 1 } .LOAD_FAST s = .ok () (push s v)) ∧
  ¬ (∀ (s : St) v, (pure () : M Unit) s = .ok () (push s v)) ∧
  ¬ (∀ (s : St) receiver index value rest, s.stack = value :: index :: receiver :: rest →
    stk 3 1 (fun l => pure [l.headD .null]) s = .ok () { s with stack := value :: rest })
def top : EStateM.Result Err St Unit → Option Val | .ok _ s => s.stack.head? | .error _ _ => none
def e0 : Env := { P := #[], om := Proto.builtinOM #[], ctx := ⟨fun _ _ => throw .fuel⟩, opcode := .LOAD_FAST, oparg := 0, this := 0 }
theorem opsWrong_proven : OpsWrong := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · let s : St := { regs := { frame := { fast := #[.int 0, .int 1] } } }
    have a := h { e0 with oparg := 0 } s (.int 0) rfl
    have b := (loadFastPushes_proven { e0 with oparg := 1 } s (.int 1) rfl).1
    have := congrArg top (b.symm.trans a); simp [top] at this; exact absurd this (by simp [push])
  · have := congrArg top (h {} .none); simp [top, push, pure, EStateM.pure] at this
  · have := congrArg top (h { stack := [.int 2, .int 1, .int 0] } (.int 0) (.int 1) (.int 2) [] rfl)
    simp [top, stk, popN, BM.lift, pushAll, bind, EStateM.bind, pure, EStateM.pure] at this
def ops_row : Prop := OpsRow ∧ OpsWrong
theorem ops_row_proven : ops_row := ⟨opsRow_proven, opsWrong_proven⟩
end PyLean.CoreLibs.Easy.Ops

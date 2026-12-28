import PyLean.Bytecode.SpecFramePush
import PyLean.Bytecode.AttrRecursion

/-! Wrong functions that the statements of `SpecFramePush.lean` refuse, each by one state. -/

namespace PyLean.Bytecode

open Uop

namespace PushWrong

/-- What the tests look at. -/
structure Look where
  exit : Bool
  depth : Nat
  stack : List Val
  below : List (List Val)
  offsets : List Nat
  exc : Nat
  heap : Nat
  budget : Int
  code : Nat
  fast : Array Val
  next : Nat
  deriving DecidableEq

def lookSt (b : Bool) (s : St) : Look :=
  { exit := b, depth := s.regs.prev.length, stack := s.stack, below := s.regs.prev.map (·.stack),
    offsets := s.regs.prev.map (·.returnOffset) ++ [s.regs.frame.returnOffset], exc := s.regs.rt.excInfo.length,
    heap := s.regs.rt.heap.size, budget := s.regs.rt.pyRecursionRemaining, code := s.regs.frame.code, fast := s.regs.frame.fast,
    next := s.regs.next }

def look {α : Type} : EStateM.Result Err St α → Look
  | .ok _ s => lookSt true s
  | .error _ s => lookSt false s

/-- The frame that a micro-operation gives. -/
def frameOf : EStateM.Result Err St Frame → Option (List Val × Array Val)
  | .ok f _ => some (f.stack, f.fast)
  | .error _ _ => none

/-! ### Generators -/

def genSt (g : GenObj) (stack : List Val) : St :=
  { regs := { rt := { heap := #[.gen g] }, frame := { code := 1 } }, stack := stack }

def genEnv : Env := { recEnv with oparg := 5 }
def coroG : GenObj := { susp with kind := .coro }

theorem susp_resumes (c : Bool) (s : List Val) : Resumes c (genSt susp s).regs.rt (.ref 0) 0 susp := ⟨rfl, rfl, .inl rfl, by decide⟩
theorem coro_not (s : List Val) : ∀ a g, ¬ Resumes false (genSt coroG s).regs.rt (.ref 0) a g := by
  rintro a g ⟨h, hg, hk, -⟩
  cases h
  cases hg
  rcases hk with hk | ⟨hk, -⟩ <;> cases hk
theorem live0 (g : GenObj) (s : List Val) : Live (genSt g s).regs.rt (.ref 0) := by
  intro a h; cases h; exact (by decide : 0 < 1)

/-- `None` goes to the generator whatever was sent. -/
def frameNone (e : Env) : M Frame := do let _ ← popN 1; pushAll [.none]; _SEND_GEN_FRAME e
/-- `return_offset` 0. -/
def frameNoOff (e : Env) : M Frame := do let f ← _SEND_GEN_FRAME e; BM.lift (setReturnOffset 0); pure f
/-- No link in `exc_info`. -/
def frameNoExc (e : Env) : M Frame := do
  let f ← _SEND_GEN_FRAME e
  BM.lift (fun r => .ok () { r with rt := { r.rt with excInfo := r.rt.excInfo.drop 1 } })
  pure f
/-- Leaves the sent value on the caller's stack. -/
def frameKeeps (e : Env) : M Frame := do let i ← peekN 1; let f ← _SEND_GEN_FRAME e; pushAll i; pure f

theorem not_frameNone : ¬ SendGenFrameOf frameNone := fun h =>
  absurd (congrArg frameOf ((h genEnv (genSt susp []).regs (.ref 0) .null (.int 7) []).1 0 susp (susp_resumes _ []))) (by decide)
theorem not_frameNoOff : ¬ SendGenFrameOf frameNoOff := fun h =>
  absurd (congrArg look ((h genEnv (genSt susp []).regs (.ref 0) .null (.int 7) []).1 0 susp (susp_resumes _ []))) (by decide)
theorem not_frameNoExc : ¬ SendGenFrameOf frameNoExc := fun h =>
  absurd (congrArg look ((h genEnv (genSt susp []).regs (.ref 0) .null (.int 7) []).1 0 susp (susp_resumes _ []))) (by decide)
theorem not_frameKeeps : ¬ SendGenFrameOf frameKeeps := fun h =>
  absurd (congrArg look ((h genEnv (genSt susp []).regs (.ref 0) .null (.int 7) []).1 0 susp (susp_resumes _ []))) (by decide)

/-- Does nothing. -/
def nothing (_ : Env) : M Unit := pure ()
/-- With the recursion check that the macro does not have. -/
def sendChecked (e : Env) : M Unit := do _CHECK_RECURSION_REMAINING; SEND_GEN e
/-- Never specialized. -/
def exits (_ : Env) : M Unit := throw .deopt

def spentSt : St := { genSt susp [] with regs := { (genSt susp []).regs with rt := { (genSt susp []).regs.rt with pyRecursionRemaining := 1 } } }

theorem not_sendNothing : ¬ SendGenOf nothing := fun h =>
  absurd (congrArg look ((h genEnv (genSt susp []).regs (.ref 0) .null (.int 7) []).1 0 susp (susp_resumes _ []))) (by decide)
theorem not_sendExits : ¬ SendGenOf exits := fun h =>
  absurd (congrArg look ((h genEnv (genSt susp []).regs (.ref 0) .null (.int 7) []).1 0 susp (susp_resumes _ []))) (by decide)
theorem not_sendChecked : ¬ SendGenOf sendChecked := fun h =>
  absurd (congrArg look ((h genEnv spentSt.regs (.ref 0) .null (.int 7) []).1 0 susp ⟨rfl, rfl, .inl rfl, by decide⟩)) (by decide)

/-- Accepts a coroutine. -/
def iterCoro (e : Env) : M Frame := do
  let ins ← peekN 2
  match ← BM.lift ((resumableGen true (ins.headD .null) : RM _) : BM _) with
  | some (a, g) => BM.lift do
      let gf ← (genEnter a g .none : RM Frame)
      setReturnOffset (instrSize e.opcode + e.oparg)
      pure gf
  | none => throw .deopt
/-- Starts the frame without the `None`. -/
def iterNoNone (e : Env) : M Frame := do let f ← _FOR_ITER_GEN_FRAME e; pure { f with stack := f.stack.drop 1 }
/-- `return_offset` without the size of the instruction. -/
def iterOff (e : Env) : M Frame := do let f ← _FOR_ITER_GEN_FRAME e; BM.lift (setReturnOffset e.oparg); pure f

theorem not_iterCoro : ¬ ForIterGenFrameOf iterCoro := fun h =>
  absurd (congrArg look ((h genEnv (genSt coroG []).regs (.ref 0) .null []).2 (live0 _ []) (coro_not []))) (by decide)
theorem not_iterNoNone : ¬ ForIterGenFrameOf iterNoNone := fun h =>
  absurd (congrArg frameOf ((h genEnv (genSt susp []).regs (.ref 0) .null []).1 0 susp (susp_resumes _ []))) (by decide)
theorem not_iterOff : ¬ ForIterGenFrameOf iterOff := fun h =>
  absurd (congrArg look ((h genEnv (genSt susp []).regs (.ref 0) .null []).1 0 susp (susp_resumes _ []))) (by decide)

/-- Pops the iterator. -/
def iterPops (e : Env) : M Unit := do let f ← _FOR_ITER_GEN_FRAME e; let _ ← popN 2; _PUSH_FRAME f
/-- Does not count the frame. -/
def iterUncounted (e : Env) : M Unit := do FOR_ITER_GEN e; BM.lift (leaveRecursivePy : RM Unit)

theorem not_iterNothing : ¬ ForIterGenOf nothing := fun h =>
  absurd (congrArg look ((h genEnv (genSt susp []).regs (.ref 0) .null []).1 0 susp (susp_resumes _ [])).1) (by decide)
theorem not_iterPops : ¬ ForIterGenOf iterPops := fun h =>
  absurd (congrArg look ((h genEnv (genSt susp []).regs (.ref 0) .null []).1 0 susp (susp_resumes _ [])).1) (by decide)
theorem not_iterUncounted : ¬ ForIterGenOf iterUncounted := fun h =>
  absurd (congrArg look ((h genEnv (genSt susp []).regs (.ref 0) .null []).1 0 susp (susp_resumes _ [])).1) (by decide)

/-! ### Attributes -/

/-- `attrRecSt` with `next_instr` after the instruction. -/
def attrRegs (e : Env) : Regs := { attrRecSt.regs with next := e.this + instrSize e.opcode }
def getter : FuncObj := { code := 2, version := 9 }
def staleEnv : Env := { propRecEnv with cache := [.tagged 7, .ref 2, .tagged 8] }
def staleType : Env := { propRecEnv with cache := [.tagged 6, .ref 2, .tagged 9] }
def staleGa : Env := { gaRecEnv with cache := [.tagged 7, .tagged 8, .ref 2] }
def staleGaType : Env := { gaRecEnv with cache := [.tagged 6, .tagged 9, .ref 2] }

/-- Without the owner. -/
def propNoOwner (e : Env) : M Frame := do let f ← _LOAD_ATTR_PROPERTY_FRAME e; pure { f with fast := f.fast.setIfInBounds 0 .null }
/-- Leaves the owner on the stack. -/
def propKeeps (e : Env) : M Frame := do let i ← peekN 1; let f ← _LOAD_ATTR_PROPERTY_FRAME e; pushAll i; pure f
/-- Does not look at the function's version. -/
def propAnyVersion (e : Env) : M Frame := _LOAD_ATTR_PROPERTY_FRAME { e with cache := [.tagged 7, .ref 2, .tagged 9] }

theorem not_propNoOwner : ¬ PropertyFrameOf propNoOwner := fun h =>
  absurd (congrArg frameOf ((h propRecEnv (attrRegs propRecEnv) (.ref 3) [] 2 getter { argcount := 1, nlocalsplus := 1 } rfl rfl rfl trivial).2.2 rfl rfl).1) (by decide)
theorem not_propKeeps : ¬ PropertyFrameOf propKeeps := fun h =>
  absurd (congrArg look ((h propRecEnv (attrRegs propRecEnv) (.ref 3) [] 2 getter { argcount := 1, nlocalsplus := 1 } rfl rfl rfl trivial).2.2 rfl rfl).1) (by decide)
theorem not_propAnyVersion : ¬ PropertyFrameOf propAnyVersion := fun h =>
  absurd (congrArg look ((h staleEnv (attrRegs propRecEnv) (.ref 3) [] 2 getter { argcount := 1, nlocalsplus := 1 } rfl rfl rfl trivial).1 (by decide))) (by decide)

/-- Without the guard of the type. -/
def propNoGuard (e : Env) : M Unit := do let f ← _LOAD_ATTR_PROPERTY_FRAME e; BM.lift (_SAVE_RETURN_OFFSET e); _PUSH_FRAME f
/-- Without `_SAVE_RETURN_OFFSET`. -/
def propNoSave (e : Env) : M Unit := do _GUARD_TYPE_VERSION e; let f ← _LOAD_ATTR_PROPERTY_FRAME e; _PUSH_FRAME f

theorem not_propNothing : ¬ PropertyOf nothing := fun h =>
  absurd (congrArg look (((h propRecEnv (attrRegs propRecEnv) (.ref 3) [] 7 rfl rfl).2 rfl 2 getter { argcount := 1, nlocalsplus := 1 } rfl rfl rfl trivial).2 rfl rfl)) (by decide)
theorem not_propNoSave : ¬ PropertyOf propNoSave := fun h =>
  absurd (congrArg look (((h propRecEnv (attrRegs propRecEnv) (.ref 3) [] 7 rfl rfl).2 rfl 2 getter { argcount := 1, nlocalsplus := 1 } rfl rfl rfl trivial).2 rfl rfl)) (by decide)
theorem not_propNoGuard : ¬ PropertyOf propNoGuard := fun h =>
  absurd (congrArg look ((h staleType (attrRegs propRecEnv) (.ref 3) [] 7 rfl rfl).1 (by decide))) (by decide)

/-- The name before the owner. -/
def gaSwapped (e : Env) : M Frame := do
  let f ← _LOAD_ATTR_GETATTRIBUTE_OVERRIDDEN_FRAME e
  pure { f with fast := (f.fast.setIfInBounds 0 (f.fast.getD 1 .null)).setIfInBounds 1 (f.fast.getD 0 .null) }
/-- Without the name. -/
def gaNoName (e : Env) : M Frame := do
  let f ← _LOAD_ATTR_GETATTRIBUTE_OVERRIDDEN_FRAME e
  pure { f with fast := f.fast.setIfInBounds 1 .null }
/-- Does not look at the function's version. -/
def gaAnyVersion (e : Env) : M Frame := _LOAD_ATTR_GETATTRIBUTE_OVERRIDDEN_FRAME { e with cache := [.tagged 7, .tagged 9, .ref 2] }

theorem not_gaSwapped : ¬ GetattributeFrameOf gaSwapped := fun h =>
  absurd (congrArg frameOf ((h "p" gaRecEnv (attrRegs gaRecEnv) (.ref 3) [] 2 getter { argcount := 2, nlocalsplus := 2 } rfl rfl rfl rfl).2.2 rfl rfl).1) (by decide)
theorem not_gaNoName : ¬ GetattributeFrameOf gaNoName := fun h =>
  absurd (congrArg frameOf ((h "p" gaRecEnv (attrRegs gaRecEnv) (.ref 3) [] 2 getter { argcount := 2, nlocalsplus := 2 } rfl rfl rfl rfl).2.2 rfl rfl).1) (by decide)
theorem not_gaAnyVersion : ¬ GetattributeFrameOf gaAnyVersion := fun h =>
  absurd (congrArg look ((h "p" staleGa (attrRegs gaRecEnv) (.ref 3) [] 2 getter { argcount := 2, nlocalsplus := 2 } rfl rfl rfl rfl).1 (by decide))) (by decide)

def gaNoGuard (e : Env) : M Unit := do let f ← _LOAD_ATTR_GETATTRIBUTE_OVERRIDDEN_FRAME e; BM.lift (_SAVE_RETURN_OFFSET e); _PUSH_FRAME f
def gaNoSave (e : Env) : M Unit := do _GUARD_TYPE_VERSION e; let f ← _LOAD_ATTR_GETATTRIBUTE_OVERRIDDEN_FRAME e; _PUSH_FRAME f

theorem not_gaNothing : ¬ GetattributeOf nothing := fun h =>
  absurd (congrArg look (((h "p" gaRecEnv (attrRegs gaRecEnv) (.ref 3) [] 7 rfl rfl).2 rfl 2 getter { argcount := 2, nlocalsplus := 2 } rfl rfl rfl rfl).2 rfl rfl)) (by decide)
theorem not_gaNoSave : ¬ GetattributeOf gaNoSave := fun h =>
  absurd (congrArg look (((h "p" gaRecEnv (attrRegs gaRecEnv) (.ref 3) [] 7 rfl rfl).2 rfl 2 getter { argcount := 2, nlocalsplus := 2 } rfl rfl rfl rfl).2 rfl rfl)) (by decide)
theorem not_gaNoGuard : ¬ GetattributeOf gaNoGuard := fun h =>
  absurd (congrArg look ((h "p" staleGaType (attrRegs gaRecEnv) (.ref 3) [] 7 rfl rfl).1 (by decide))) (by decide)

/-! ### Instances -/

def cls7 : ClassObj := { name := "C", dict := 0, version := 7 }
def allocRegs (b : Int) (space : Bool) : Regs :=
  { rt := { heap := #[.dict {}, .cls cls7, .func { code := 2 }], pyRecursionRemaining := b, stackSpace := space }, frame := { code := 2 } }
def initCode : Code := { argcount := 1, nlocalsplus := 1, flags := coOptimized }
def allocEnv : Env := { absEnv with P := #[{}, {}, initCode] }
def otherVersion : Env := { allocEnv with cache := [.tagged 6, .ref 2] }

theorem ok7 (b : Int) (sp : Bool) : ObjectOk allocEnv (allocRegs b sp).rt (.ref 1) .null 1 cls7 := ⟨rfl, rfl, rfl, rfl⟩
theorem live1 (b : Int) (sp : Bool) : Live (allocRegs b sp).rt (.ref 1) := by intro a h; cases h; exact (by decide : 1 < 3)
theorem not_ok (b : Int) (sp : Bool) : ∀ ca k, ¬ ObjectOk otherVersion (allocRegs b sp).rt (.ref 1) .null ca k := by
  rintro ca k ⟨-, h, hk, hv⟩; cases h; cases hk; exact absurd hv (by decide)
theorem not_okSelf (b : Int) (sp : Bool) : ∀ ca k, ¬ ObjectOk allocEnv (allocRegs b sp).rt (.ref 1) (.int 1) ca k := by
  rintro ca k ⟨h, -⟩; cases h

/-- Any class passes. -/
def checkAny (e : Env) : M Unit := guardTop (e.oparg + 2) fun
  | _ :: n :: _ => do return n != .null
  | _ => fault "arity"
/-- `self_or_null` is not looked at. -/
def checkNoSelf (e : Env) : M Unit := guardTop (e.oparg + 2) fun
  | c :: _ => do return (← (classVersion c : RM _)) != some (cacheNat e 0)
  | _ => fault "arity"

theorem not_checkNever : ¬ CheckObjectOf nothing := fun h =>
  absurd (congrArg look ((h otherVersion (allocRegs 9 true) (.ref 1) .null [] [] rfl).2 (live1 _ _) (not_ok _ _))) (by decide)
theorem not_checkAny : ¬ CheckObjectOf checkAny := fun h =>
  absurd (congrArg look ((h otherVersion (allocRegs 9 true) (.ref 1) .null [] [] rfl).2 (live1 _ _) (not_ok _ _))) (by decide)
theorem not_checkNoSelf : ¬ CheckObjectOf checkNoSelf := fun h =>
  absurd (congrArg look ((h allocEnv (allocRegs 9 true) (.ref 1) (.int 1) [] [] rfl).2 (live1 _ _) (not_okSelf _ _))) (by decide)
theorem not_checkExits : ¬ CheckObjectOf exits := fun h =>
  absurd (congrArg look ((h allocEnv (allocRegs 9 true) (.ref 1) .null [] [] rfl).1 1 cls7 (ok7 _ _))) (by decide)

/-- Leaves the class where `__init__` belongs. -/
def allocKeeps (e : Env) : M Unit := do
  let i ← peekN (e.oparg + 2)
  _ALLOCATE_OBJECT e
  let o ← popN (e.oparg + 2)
  pushAll (i.take 1 ++ o.drop 1)
/-- Makes an instance of another class. -/
def allocOther (e : Env) : M Unit := do
  _ALLOCATE_OBJECT e
  BM.lift (fun r => .ok () { r with rt := { r.rt with heap := r.rt.heap.pop.push (.inst { cls := .cls "int" }) } })
/-- Does not look at the stack space. -/
def allocNoSpace (e : Env) : M Unit := do
  BM.lift (fun r => .ok () { r with rt := { r.rt with stackSpace := true } })
  _ALLOCATE_OBJECT e

/-- The class of the last object. -/
def lastCls : EStateM.Result Err St Unit → Option Val
  | .ok _ s => match s.regs.rt.heap.back? with
    | some (.inst i) => some i.cls
    | _ => none
  | .error _ _ => none

theorem not_allocKeeps : ¬ AllocateOf allocKeeps := fun h =>
  absurd (congrArg look ((h allocEnv (allocRegs 9 true) .null (.ref 2) [] [] 1 cls7 rfl rfl rfl).2 rfl)) (by decide)
theorem not_allocOther : ¬ AllocateOf allocOther := fun h =>
  absurd (congrArg lastCls ((h allocEnv (allocRegs 9 true) .null (.ref 2) [] [] 1 cls7 rfl rfl rfl).2 rfl)) (by decide)
theorem not_allocNoSpace : ¬ AllocateOf allocNoSpace := fun h =>
  absurd (congrArg look ((h allocEnv (allocRegs 9 false) .null (.ref 2) [] [] 1 cls7 rfl rfl rfl).1 rfl)) (by decide)

/-- Allocates before the recursion check. -/
def initEarly (e : Env) : M Unit := do
  _CHECK_OBJECT e; _ALLOCATE_OBJECT e; _CHECK_RECURSION_REMAINING; let nf ← _CREATE_INIT_FRAME e; _PUSH_FRAME nf
/-- Without the shim, so that `__init__`'s `None` would be the value of the call. -/
def initNoShim (e : Env) : M Unit := do
  CALL_ALLOC_AND_ENTER_INIT e
  fun s => .ok () { s with regs := { s.regs with prev := s.regs.prev.drop 1 } }
/-- Counts one frame. -/
def initOne (e : Env) : M Unit := do CALL_ALLOC_AND_ENTER_INIT e; BM.lift (leaveRecursivePy : RM Unit)

theorem init_at {f : Env → M Unit} (h : AllocInitOf f) :
    f allocEnv ⟨allocRegs 9 true, [.null, .ref 1]⟩ = .ok () (initSt (allocRegs 9 true) (withInstance (allocRegs 9 true).rt 1 cls7)
      (exactFrame initCode { code := 2 } (.ref 2) [.ref 3]) (.ref 3) []) :=
  (((h allocEnv (allocRegs 9 true) (.ref 1) .null [] [] rfl (live1 _ _)).2.2 1 cls7 (.ref 2) (ok7 _ _) (by decide) rfl).2 rfl).2.2
    2 { code := 2 } initCode rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl

theorem not_initNothing : ¬ AllocInitOf nothing := fun h => absurd (congrArg look (init_at h)) (by decide)
theorem not_initNoShim : ¬ AllocInitOf initNoShim := fun h => absurd (congrArg look (init_at h)) (by decide)
theorem not_initOne : ¬ AllocInitOf initOne := fun h => absurd (congrArg look (init_at h)) (by decide)
theorem not_initEarly : ¬ AllocInitOf initEarly := fun h =>
  absurd (congrArg look ((h allocEnv (allocRegs 1 true) (.ref 1) .null [] [] rfl (live1 _ _)).2.1 (by decide))) (by decide)

end PushWrong

end PyLean.Bytecode

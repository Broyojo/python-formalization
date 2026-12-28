import PyLean.AsyncioFut.CTaskRun
import PyLean.AsyncioFut.CTaskWrong

/-! The statements of the C `Task` as the registry names them: for all types of objects and of the rest of the state. -/

namespace PyLean.AsyncioFut.CTask

def Cancel : Prop := ∀ (U R : Type) [DecidableEq U], CancelOf (U := U) (R := R) cancel ∧ UncancelOf (U := U) (R := R) uncancel cancelling
theorem cancel_proven : Cancel := fun _ _ _ => ⟨cancel_spec, uncancel_spec⟩
def ErrorSoon : Prop := ∀ (U R : Type) [DecidableEq U], ErrorSoonOf (U := U) (R := R) setErrorSoon callStepSoon genStatus
theorem errorSoon_proven : ErrorSoon := fun _ _ _ => errorSoon_spec
def Handle : Prop := ∀ (U R : Type) [DecidableEq U], HandleOf (U := U) (R := R) handleResult
theorem handle_proven : Handle := fun _ _ _ => handle_spec
def Step : Prop := ∀ (U R : Type) [DecidableEq U],
  StepImplOf (U := U) (R := R) stepImpl ∧ StepOf (U := U) (R := R) step ∧ CurrentOf (U := U) (R := R) enter leave swapCurrent ∧ EndsOf (U := U) (R := R) futureCancel futureSetException
theorem step_proven : Step := fun _ _ _ => ⟨stepImpl_spec, step_spec, current_spec, ends_spec⟩
def Wakeup : Prop := ∀ (U R : Type) [DecidableEq U], WakeupOf (U := U) (R := R) wakeup
theorem wakeup_proven : Wakeup := fun _ _ _ => wakeup_spec
def Start : Prop := ∀ (U R : Type) [DecidableEq U], EagerOf (U := U) (R := R) eagerStart ∧ InitOf (U := U) (R := R) init
theorem start_proven : Start := fun _ _ _ => ⟨eager_spec, init_spec⟩
def Asks : Prop := ∀ (U R : Type) [DecidableEq U], AsksOf (U := U) (R := R) isCoroutine futureLoop
theorem asks_proven : Asks := fun _ _ _ => asks_spec
def Finalize : Prop := ∀ (U R : Type) [DecidableEq U], FinalizeOf (U := U) (R := R) finalizeFut finalizeTask
theorem finalize_proven : Finalize := fun _ _ _ => finalize_spec
def Wrapper : Prop := ∀ (U R : Type) [DecidableEq U], WrapperOf (U := U) (R := R) wrapperNew wrapperSelf wrapperCall callSoon
theorem wrapper_proven : Wrapper := fun _ _ _ => wrapper_spec
def Fields : Prop := ∀ (U R : Type) [DecidableEq U],
  FieldsOf (U := U) (R := R) logDestroyGet mustCancelGet coroGet coroGet futWaiterGet contextGet nameGet logDestroySet nameSet CVal.makeCancelled
theorem fields_proven : Fields := fun _ _ _ => fields_spec
def Const : Prop := ∀ (U R : Type) [DecidableEq U], ConstOf (U := U) (R := R) setResultC setExceptionC futureReprC taskReprC
  (fun H me l => getStackC H me l) (fun H me l f => printStackC H me l f)
theorem const_proven : Const := fun _ _ _ => const_spec
def Run : Prop := LoopLaw turns cancel uncancel
theorem run_proven : Run := loop_law

end PyLean.AsyncioFut.CTask

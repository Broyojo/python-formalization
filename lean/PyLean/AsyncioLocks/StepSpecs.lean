import PyLean.AsyncioLocks.StepWrong

/-!
# The closed statements of the entries `asynciolocks-step-*`, over the mirrored bodies
-/

namespace PyLean.AsyncioLocks

def StepPut : Prop := PutNowaitSpec qPutNowait ∧
  PutSpec (fun q x => opStart 0 (.qPut q x)) (fun q f x exc => resumeFrame (.qPut q f x) exc)
theorem stepPut : StepPut := ⟨putNowait_spec, put_spec⟩

def StepGet : Prop := GetNowaitSpec qGetNowait ∧
  GetSpec (fun q => opStart 0 (.qGet q)) (fun q f exc => resumeFrame (.qGet q f) exc)
theorem stepGet : StepGet := ⟨getNowait_spec, get_spec⟩

def StepJoin : Prop := JoinSpec (fun q => opStart 0 (.qJoin q))
  (fun q f exc => resumeFrame (.evWait (.qfin q) f) exc)
theorem stepJoin : StepJoin := join_spec

def QueueLaw : Prop := QueueConserves runSteps
theorem queueLaw : QueueLaw := queueConserves

def StepLock : Prop := LockAcquireSpec (fun l => opStart 0 (.lAcq l))
  (fun l f exc => resumeFrame (.lockAcq l f .op) exc)
theorem stepLock : StepLock := lockAcquire_spec

def StepEvent : Prop := EventWaitSpec (fun e => opStart 0 (.eWait e))
  (fun e f exc => resumeFrame (.evWait (.ev e) f) exc)
theorem stepEvent : StepEvent := eventWait_spec

def StepSem : Prop := WakeUpNextSpec semWakeUpNext ∧
  SemAcquireSpec (fun s => opStart 0 (.sAcq s)) (fun s f exc => resumeFrame (.semAcq s f) exc)
theorem stepSem : StepSem := ⟨wakeUpNext_spec, semAcquire_spec⟩

def StepBounded : Prop := BoundedInitSpec bsemInit ∧ BoundedReleaseSpec semRelease
theorem stepBounded : StepBounded := ⟨boundedInit_spec, boundedRelease_spec⟩

end PyLean.AsyncioLocks

import PyLean.Bytecode.GenObj.Exact

/-! The two raising helpers of Objects/genobject.c (CPython 3.15.2), through the functions that end in
them, with the exceptions written out. -/

namespace PyLean.Bytecode.GenObj.Mend

open PyLean PyLean.Bytecode.GenObj

/-- `gen_raise_already_executing_error` (:242-252), through `gen_send_ex`: a running object of each kind. -/
def ExecutingOf (send : {V X : Type} → Hooks V X → World V X → Ref → Option (Obj V) → World V X × SendResult V) : Prop :=
  ∀ (V X : Type) (h : Hooks V X) (w : World V X) (r : Ref) (arg : Option (Obj V)), (w.get r).state = .executing →
    send h w r arg = (w, .err (some ⟨.plain, "ValueError",
      match (w.get r).kind with
      | .gen => "generator already executing"
      | .coro => "coroutine already executing"
      | .asyncGen => "async generator already executing", .none⟩))

def Executing : Prop := ExecutingOf genSendEx

theorem executing_proven : Executing := by
  intro V X h w r arg hs
  change genSendEx h w r arg = _
  rw [genAlreadyExecuting_proven V X h w r arg hs]
  cases (w.get r).kind <;> rfl

/-- `gen_set_stop_iteration` (:385-399), through `gen_send`: what a `return v` in the body raises. -/
def StopOf (send : {V X : Type} → Hooks V X → World V X → Ref → Option (Obj V) → World V X × Ret V) : Prop :=
  ∀ (V X : Type) (h : Hooks V X) (w w' : World V X) (r : Ref) (arg : Option (Obj V)) (v : Obj V),
    genSendEx h w r arg = (w', .ret v) →
    ((w.get r).kind = .asyncGen →
      send h w r arg = (w', .err (some ⟨.stopAsyncIteration, "StopAsyncIteration", "", .none⟩))) ∧
    ((w.get r).kind ≠ .asyncGen →
      send h w r arg = (w', .err (some ⟨.stopIteration, "StopIteration", "", v⟩)))

def Stop : Prop := StopOf genSend

theorem stop_proven : Stop := by
  intro V X h w w' r arg v hv
  have := genSendSetsStopIteration_proven V X h w r arg
  rw [hv] at this
  constructor <;> intro hk <;> change genSend h w r arg = _ <;> rw [this] <;> simp [stopIterationOf, hk]

/-- One text for every kind (the review's). -/
theorem oneText_wrong (m : String) (hw : ∃ (w : World Unit Unit) (r1 r2 : Ref), (w.get r1).state = .executing ∧
    (w.get r1).kind = .gen ∧ (w.get r2).state = .executing ∧ (w.get r2).kind = .coro) (hh : Hooks Unit Unit) :
    ¬ ExecutingOf (fun h w r a => match genSendEx h w r a with
      | (w', .err (some e)) => (w', .err (some { e with msg := m })) | r => r) := by
  intro h
  obtain ⟨w, r1, r2, a1, a2, a3, a4⟩ := hw
  have b1 := h Unit Unit hh w r1 none a1
  have b2 := h Unit Unit hh w r2 none a3
  simp only [executing_proven Unit Unit hh w r1 none a1, a2] at b1
  simp only [executing_proven Unit Unit hh w r2 none a3, a4] at b2
  simp only [Prod.mk.injEq, SendResult.err.injEq, Option.some.injEq, Exc.mk.injEq, true_and, and_true] at b1 b2
  rw [b1] at b2
  exact absurd b2 (by decide)

end PyLean.Bytecode.GenObj.Mend

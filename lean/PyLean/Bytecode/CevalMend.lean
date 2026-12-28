import PyLean.Bytecode.SpecCevalMsgs

/-!
`_PyEval_CheckExceptTypeValid`, `Python/ceval.c:3341-3363` (CPython 3.15.2): wrong functions,
written by hand, that `CheckExceptTypeValidRules` excludes.
-/

namespace PyLean.Bytecode.CevalMsgs

namespace Wrong

def failed {α : Type} : EStateM.Result Err Rt α → Bool
  | .ok .. => false
  | .error .. => true

/-- Everything is accepted. -/
def ceAll : Val → RM Unit := fun _ => pure ()
/-- Only the first item of a tuple is looked at. -/
def ceFirst : Val → RM Unit := fun r => do
  match ← tupleCheckItems? r with
  | some items => match items.toList with
    | [] => pure ()
    | x :: _ => checkExceptTypeValid x
  | none => checkExceptTypeValid r
/-- One exception class in the tuple is enough. -/
def ceAny : Val → RM Unit := fun r => do
  match ← tupleCheckItems? r with
  | some items => if ← items.toList.anyM isExcClass then pure () else typeError catchMsgSpec
  | none => checkExceptTypeValid r
/-- A tuple is refused (as one inside a tuple is). -/
def ceNoTuple : Val → RM Unit := fun r => do
  if ← isExcClass r then pure () else typeError catchMsgSpec

/-- A heap whose object 0 is the tuple `(ValueError, 1)`, or `(ValueError,)`. -/
def rtT (l : Array Val) : Rt := { heap := #[.tuple l] }

/-- `p` of the statement for these values. -/
def pp : Val → Bool | .cls _ => true | _ => false

theorem ceAll_wrong : ¬ CheckExceptTypeValidRulesOf ceAll := fun h =>
  absurd (congrArg failed ((h (.int 1) {} pp).2 rfl rfl)) (by decide)
theorem ceFirst_wrong : ¬ CheckExceptTypeValidRulesOf ceFirst := fun h =>
  absurd (congrArg failed ((h (.ref 0) (rtT #[.cls "ValueError", .int 1]) pp).1 _ rfl
    (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> rfl))) (by decide)
theorem ceAny_wrong : ¬ CheckExceptTypeValidRulesOf ceAny := fun h =>
  absurd (congrArg failed ((h (.ref 0) (rtT #[.cls "ValueError", .int 1]) pp).1 _ rfl
    (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> rfl))) (by decide)
theorem ceNoTuple_wrong : ¬ CheckExceptTypeValidRulesOf ceNoTuple := fun h =>
  absurd (congrArg failed ((h (.ref 0) (rtT #[.cls "ValueError"]) pp).1 _ rfl
    (by intro x hx; simp at hx; subst hx; rfl))) (by decide)

end Wrong
end PyLean.Bytecode.CevalMsgs

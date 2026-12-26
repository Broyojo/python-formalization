import PyLean.Bytecode.Builtins
import PyLean.Bytecode.SpecHeap
import PyLean.JsonMod.AnyTape

/-!
`stopiteration_error` of Python/intrinsics.c:140-182 (CPython 3.15.2), the PEP 479 handler of every generator, coroutine and
asynchronous generator.

* `stopErrG` is the body over any state and any objects. The operations that can fail, `_PyUnicode_FromASCII` and the call of
  `RuntimeError`, are any functions of the state.
* `stopIterationError` (Builtins.lean) is the body on the heap of the machine; `StopErrHeap` says what it gives there.

`PyErr_GivenExceptionMatches` is a walk of the MRO for an exception instance and a class, and runs no Python code.
-/

namespace PyLean.Bytecode

open PyLean PyLean.JsonMod PyLean.JsonMod.Any
open PyLean.JsonMod.DecObj (JM Exn Out Then raise lift bind_run pure_run raise_run ite_run)

/-- What the function uses. -/
structure StopWorld (σ O : Type) where
  /-- `_PyFrame_GetCode(frame)->co_flags`. -/
  flags : Nat
  /-- `PyErr_GivenExceptionMatches(exc, C)`. -/
  isA : O → String → Bool
  /-- `_PyUnicode_FromASCII`. -/
  ascii : String → JM σ O O
  /-- `PyObject_CallOneArg(PyExc_RuntimeError, message)`. -/
  runtimeError : O → JM σ O O
  /-- `PyException_SetCause` and `PyException_SetContext`, which do not fail. -/
  setCause : O → O → σ → σ
  setContext : O → O → σ → σ

/-- The text for an exception: `none` if it goes through. `CO_ASYNC_GENERATOR` is looked at before `CO_COROUTINE`. -/
def stopText (flags : Nat) (isA : String → Bool) : Option String :=
  if isA "StopIteration" then
    some (if flagSet flags coAsyncGenerator then "async generator raised StopIteration"
      else if flagSet flags coCoroutine then "coroutine raised StopIteration"
      else "generator raised StopIteration")
  else if flagSet flags coAsyncGenerator && isA "StopAsyncIteration" then some "async generator raised StopAsyncIteration"
  else none

section
variable {σ O : Type}

/-- A change of the state that does not fail. -/
def effect (f : σ → σ) : JM σ O Unit := fun s => (.ok (), f s)

/-- `stopiteration_error(tstate, exc)`. -/
def stopErrG (W : StopWorld σ O) (exc : O) : JM σ O O := do
  match stopText W.flags (W.isA exc) with
  | some msg =>
    let message ← W.ascii msg
    let error ← W.runtimeError message
    effect fun s => W.setContext error exc (W.setCause error exc s)
    return error
  | none => pure exc

/-- The outcome `R` of `stopiteration_error(exc)`.

- A `StopIteration`, also of a subclass: a new `RuntimeError` with the text of the flags of the frame's code: an asynchronous
  generator first, then a coroutine, and a generator for anything else.
- A `StopAsyncIteration`, also of a subclass, that is no `StopIteration`, if the code has `CO_ASYNC_GENERATOR`: the same with
  its own text.
- Both `__cause__` and `__context__` of the new exception are `exc` itself.
- An exception of making the text or the `RuntimeError` goes out.
- Anything else is `exc` itself, and nothing changes. -/
def StopErrSteps (W : StopWorld σ O) (exc : O) (s : σ) (R : Out σ O O) : Prop :=
  let new (text : String) : Prop :=
    Then (W.ascii text s) R fun message s => Then (W.runtimeError message s) R fun error s =>
      R = (.ok error, W.setContext error exc (W.setCause error exc s))
  let async := flagSet W.flags coAsyncGenerator = true
  let coro := flagSet W.flags coCoroutine = true
  let stop := W.isA exc "StopIteration" = true
  let astop := W.isA exc "StopAsyncIteration" = true
  (stop → async → new "async generator raised StopIteration") ∧
  (stop → ¬async → coro → new "coroutine raised StopIteration") ∧
  (stop → ¬async → ¬coro → new "generator raised StopIteration") ∧
  (¬stop → async → astop → new "async generator raised StopAsyncIteration") ∧
  (¬stop → ¬(async ∧ astop) → R = (.ok exc, s))

/-- `f` is `stopiteration_error`. -/
def StopErrIs (f : {σ O : Type} → StopWorld σ O → O → JM σ O O) : Prop :=
  ∀ (σ O : Type) (W : StopWorld σ O) (exc : O) (s : σ), StopErrSteps W exc s (f W exc s)

theorem stopErr_iff (W : StopWorld σ O) (exc : O) (s : σ) (R : Out σ O O) :
    StopErrSteps W exc s R ↔ R = stopErrG W exc s := by
  have key (t : String) : (Then (W.ascii t s) R fun message s => Then (W.runtimeError message s) R fun error s =>
      R = (.ok error, W.setContext error exc (W.setCause error exc s))) ↔
      R = (W.ascii t >>= fun m => W.runtimeError m >>= fun error =>
        effect (fun s => W.setContext error exc (W.setCause error exc s)) >>= fun _ => pure error : JM σ O O) s := by
    rw [← then_last _ R]
    rw [then_bind]
    refine then_congr fun m s => ?_
    rw [then_bind]
    refine then_congr fun e s => ?_
    rw [then_bind, effect, then_ok, then_pure]
  unfold StopErrSteps stopErrG stopText
  simp only [key]
  cases h1 : W.isA exc "StopIteration" <;> cases h2 : flagSet W.flags coAsyncGenerator <;>
    cases h3 : flagSet W.flags coCoroutine <;> cases h4 : W.isA exc "StopAsyncIteration" <;> simp <;> rfl

theorem stopErr_is : StopErrIs stopErrG := fun _ _ W e s => (stopErr_iff W e s _).2 rfl

theorem stopErr_unique {f : {σ O : Type} → StopWorld σ O → O → JM σ O O} (h : StopErrIs f) (W : StopWorld σ O) (e : O) (s : σ) :
    f W e s = stopErrG W e s := (stopErr_iff W e s _).1 (h σ O W e s)

end

/-! ### On the heap -/

/-- `exc` is an exception instance: its class is a type with `BaseException` in its MRO. -/
structure IsExc (rt : Rt) (a : Addr) (mro : List Val) : Prop where
  inst : ∃ i, rt.heap[a]? = some (.inst i) ∧ i.exc.isSome ∧ isType i.cls rt = .ok true rt ∧ mroOf i.cls rt = .ok mro rt
  base : Val.cls "BaseException" ∈ mro

/-- The heap with a new tuple of the text `m` and the new exception. -/
def withStopErr (rt : Rt) (a : Addr) (m : String) : Rt :=
  let error : ExcData := { args := .ref rt.heap.size, cause := .ref a, context := .ref a, suppressContext := true }
  { rt with heap := (rt.heap.push (.tuple #[.str m])).push (.inst { cls := .cls "RuntimeError", exc := some error }) }

/-- What `stopiteration_error` gives on the heap, for every program, frame and exception instance: with a text, a new
`RuntimeError`, whose `args` are that text, whose `__cause__` and `__context__` are the exception that came in, and whose
`__suppress_context__` is true; every object that was there is as it was, that exception too. Without one, the exception itself,
and the state as it was. -/
def StopErrHeap : Prop :=
  ∀ (P : Program) (f : Frame) (co : Code) (rt : Rt) (a : Addr) (mro : List Val), P[f.code]? = some co → IsExc rt a mro →
    Proto.stopIterationError P f (.ref a) rt = match stopText co.flags (fun c => mro.any (· == .cls c)) with
      | some m => .ok (.ref (rt.heap.size + 1)) (withStopErr rt a m)
      | none => .ok (.ref a) rt

theorem rbind {α β : Type} (m : RM α) (f : α → RM β) (rt : Rt) :
    (m >>= f) rt = match m rt with | .ok a rt => f a rt | .error e rt => .error e rt := by
  show EStateM.bind m f rt = _
  unfold EStateM.bind
  cases m rt <;> rfl

theorem rpure {α : Type} (a : α) (rt : Rt) : (pure a : RM α) rt = .ok a rt := rfl

theorem matches_heap {rt : Rt} {a : Addr} {mro : List Val} (h : IsExc rt a mro) (c : String)
    (hc : c = "StopIteration" ∨ c = "StopAsyncIteration") :
    givenMatches (.ref a) 8 (.cls c) rt = .ok (mro.any (· == .cls c)) rt := by
  obtain ⟨⟨i, h1, h2, h3, h4⟩, hb⟩ := h
  have g : getObj a rt = .ok (.inst i) rt := by simp only [getObj, h1]
  have hi : isExcInstance (.ref a) rt = .ok true rt := by simp only [isExcInstance, rbind, g, rpure, h2]
  have ht : typeOf (.ref a) rt = .ok i.cls rt := by simp only [typeOf, rbind, g, rpure]
  have sub (x : Val) : isSubtype i.cls x rt = .ok (mro.any (· == x)) rt := by simp only [isSubtype, rbind, h4, rpure]
  have hany : mro.any (· == Val.cls "BaseException") = true := List.any_eq_true.2 ⟨_, hb, by decide⟩
  have hcls : isExcClass i.cls rt = .ok true rt := by simp only [isExcClass, rbind, h3, ite_true, sub, hany]
  have hc' : isExcClass (.cls c) rt = .ok true rt := by
    rcases hc with rfl | rfl <;> rfl
  show givenMatches (.ref a) (7 + 1) (.cls c) rt = _
  simp only [givenMatches, tupleCheckItems?, rbind, rpure, excMatchesOne, hi, ite_true, ht, hcls, hc', Bool.and_true, sub]

theorem set_last (h : Array Obj) (x y : Obj) : (h.push x).setIfInBounds h.size y = h.push y := by
  apply Array.ext_getElem?
  intro i
  by_cases hi : i = h.size
  · subst hi; simp
  · simp [Array.getElem?_setIfInBounds, Array.getElem?_push, hi, Ne.symm hi]

/-- Changing the exception data of the newest object. -/
theorem setLast (rt : Rt) (i : InstObj) (d d' : ExcData) :
    let s := { rt with heap := rt.heap.push (.inst { i with exc := some d }) }
    excData (.ref rt.heap.size) s = .ok d s ∧
    setExcData (.ref rt.heap.size) d' s = .ok () { rt with heap := rt.heap.push (.inst { i with exc := some d' }) } := by
  constructor <;> simp [excData, setExcData, getObj, setObj, rbind, rpure, set_last]

theorem raise_heap (rt : Rt) (a : Addr) (m : String) :
    (do let err ← newExc (.cls "RuntimeError") [.str m]
        setCause err (.ref a)
        setContext err (.ref a)
        pure err : RM Val) rt = .ok (.ref (rt.heap.size + 1)) (withStopErr rt a m) := by
  let rt1 : Rt := { rt with heap := rt.heap.push (.tuple #[.str m]) }
  let i : InstObj := { cls := .cls "RuntimeError" }
  let d : ExcData := { args := .ref rt.heap.size }
  have hs : rt1.heap.size = rt.heap.size + 1 := Array.size_push _
  have e : newExc (.cls "RuntimeError") [.str m] rt =
      .ok (.ref rt1.heap.size) { rt1 with heap := rt1.heap.push (.inst { i with exc := some d }) } := rfl
  have c1 := setLast rt1 i d { d with cause := .ref a, suppressContext := true }
  have c2 := setLast rt1 i { d with cause := .ref a, suppressContext := true }
    { d with cause := .ref a, suppressContext := true, context := .ref a }
  simp only at c1 c2
  simp only [rbind, e, setCause, setContext, c1.1, c1.2, c2.1, c2.2, rpure]
  rw [hs]; rfl

theorem stopErrHeap_proven : StopErrHeap := by
  intro P f co rt a mro hP h
  have m1 := matches_heap h "StopIteration" (.inl rfl)
  have m2 := matches_heap h "StopAsyncIteration" (.inr rfl)
  have hc : getCodeR P f.code rt = .ok co rt := by simp only [getCodeR, hP]
  unfold Proto.stopIterationError stopText
  dsimp only
  have new := fun m => raise_heap rt a m
  simp only [rbind, rpure] at new
  by_cases h1 : mro.any (· == .cls "StopIteration") = true <;> by_cases h2 : mro.any (· == .cls "StopAsyncIteration") = true <;>
    by_cases h3 : flagSet co.flags coAsyncGenerator = true <;> by_cases h4 : flagSet co.flags coCoroutine = true <;>
    (try simp only [Bool.not_eq_true] at h1 h2 h3 h4) <;>
    simp only [rbind, hc, m1, m2, h1, h2, h3, h4, rpure, ite_true, Bool.false_eq_true, ite_false, Bool.and_false, Bool.and_true,
      Bool.and_self] <;>
    first | done | exact new _

/-! ### Wrong functions -/

section
variable {σ O : Type}

/-- Without `__cause__`; without `__context__`. -/
def stopW1 (W : StopWorld σ O) (e : O) : JM σ O O := stopErrG { W with setCause := fun _ _ s => s } e
def stopW2 (W : StopWorld σ O) (e : O) : JM σ O O := stopErrG { W with setContext := fun _ _ s => s } e
/-- Every exception goes through. -/
def stopW3 (_ : StopWorld σ O) (e : O) : JM σ O O := pure e
/-- Every exception is converted. -/
def stopW4 (W : StopWorld σ O) (e : O) : JM σ O O :=
  stopErrG { W with isA := fun x c => c = "StopIteration" || W.isA x c } e
/-- `StopAsyncIteration` in every kind of code. -/
def stopW5 (W : StopWorld σ O) (e : O) : JM σ O O :=
  if W.isA e "StopAsyncIteration" && !W.isA e "StopIteration" then stopErrG { W with flags := coAsyncGenerator } e else stopErrG W e
/-- `CO_COROUTINE` is looked at first. -/
def stopW6 (W : StopWorld σ O) (e : O) : JM σ O O :=
  if flagSet W.flags coCoroutine then stopErrG { W with flags := coCoroutine } e else stopErrG W e
/-- The text of `StopIteration` for a `StopAsyncIteration`. -/
def stopW7 (W : StopWorld σ O) (e : O) : JM σ O O :=
  stopErrG { W with ascii := fun t => W.ascii (if t = "async generator raised StopAsyncIteration" then
    "async generator raised StopIteration" else t) } e
/-- The exception that came in goes out if the new one cannot be made. -/
def stopW8 (W : StopWorld σ O) (e : O) : JM σ O O := fun s =>
  match stopErrG W e s with
  | (.error _, s) => (.ok e, s)
  | r => r

end

/-- Objects are texts, `"both"` is of both classes, and the state says which links were set and whether the call fails. -/
def stopTape (flags : Nat) : StopWorld (Bool × List (String × String × String)) String where
  flags := flags
  isA e c := e = c || e = "both"
  ascii t := pure t
  runtimeError t s := if s.1 then (.error (.py (.named "MemoryError" "")), s) else (.ok ("RuntimeError: " ++ t), s)
  setCause e c s := (s.1, ("cause", e, c) :: s.2)
  setContext e c s := (s.1, ("context", e, c) :: s.2)

theorem stopW1_refuted : ¬StopErrIs stopW1 := fun h =>
  absurd (stopErr_unique h (stopTape 32) "StopIteration" (false, [])) (by decide +kernel)
theorem stopW2_refuted : ¬StopErrIs stopW2 := fun h =>
  absurd (stopErr_unique h (stopTape 32) "StopIteration" (false, [])) (by decide +kernel)
theorem stopW3_refuted : ¬StopErrIs stopW3 := fun h =>
  absurd (stopErr_unique h (stopTape 32) "StopIteration" (false, [])) (by decide +kernel)
theorem stopW4_refuted : ¬StopErrIs stopW4 := fun h =>
  absurd (stopErr_unique h (stopTape 32) "ValueError" (false, [])) (by decide +kernel)
theorem stopW5_refuted : ¬StopErrIs stopW5 := fun h =>
  absurd (stopErr_unique h (stopTape 128) "StopAsyncIteration" (false, [])) (by decide +kernel)
theorem stopW6_refuted : ¬StopErrIs stopW6 := fun h =>
  absurd (stopErr_unique h (stopTape 640) "StopIteration" (false, [])) (by decide +kernel)
theorem stopW7_refuted : ¬StopErrIs stopW7 := fun h =>
  absurd (stopErr_unique h (stopTape 512) "StopAsyncIteration" (false, [])) (by decide +kernel)
theorem stopW8_refuted : ¬StopErrIs stopW8 := fun h =>
  absurd (stopErr_unique h (stopTape 32) "StopIteration" (true, [])) (by decide +kernel)

def StopErrBody : Prop := StopErrIs stopErrG
theorem stopErrBody_proven : StopErrBody := stopErr_is

end PyLean.Bytecode

import PyLean.AsyncioFut.TaskG7ACModel

/-!
# The coroutine-frame protocol (CPython 3.15.2)

`gen.send(v)`/`gen.throw(e)` of the frames whose bodies `TaskG3Model.lean` and `TaskG4Model.lean`
define (`frameResume`, `Objects/genobject.c`), dispatching to the bodies of each coroutine
function (`bodyStart`, `bodyResume`).
-/

namespace PyLean.AsyncioFut.H

section
variable (P : Ops)

/-! ## The frame protocol -/

def bodyStart (E : Env) : CoFn → M Step
  | .sleep0 => sleep0Start
  | .futAwait f => faStart P f
  | .sleep d r => sleepStart P d r
  | .cancelAndWait f => cawStart P E f
  | .wait fs t rw => waitStart P fs t rw
  | .waitI fs t rw loop => wtStart P E fs t rw loop
  | .waitFor f t => wfStart P E f t
  | .qGet n => qgLoop P n listFuel
  | .acWait n r => acwStart P n r
  | .acAnext n => anStart P n

def bodyResume (E : Env) (f : CoFn) (st : FrSt) (r : Res) : M Step :=
  match f with
  | .sleep0 => sleep0Resume r
  | .futAwait fut => faResume P fut r
  | .sleep .. => sleepResume P st r
  | .cancelAndWait _ => cawResume P E st r
  | .wait .. => waitResume P st r
  | .waitI .. => wtResume P E st r
  | .waitFor .. => wfResume P E st r
  | .qGet _ => qgResume P st r
  | .acWait .. => acwResume P st r
  | .acAnext _ => anResume P st r

/-- Run a piece of the body of frame `n` (marked running meanwhile) and turn its `Step` into what
`send`/`throw` give their caller. -/
def runBody (n : Nat) (kind : String) (b : M Step) : M V := do
  setFrSt n .running
  match ← capture b with
  | .ok (.yld y s) => do
    setFrSt n s
    pure y
  | .ok (.ret v) => do
    setFrSt n .done
    raise (← newExc (stopExc v))
  | .error e => do
    setFrSt n .done
    if excCls (← getW) e = some .stopIteration then
      raise (← newExc { cls := .runtime, args := [.str s!"{kind} raised StopIteration"], cause := e })
    else raise e

/-- `throw(e)`'s check of its argument (`gen_set_exception`, `Objects/genobject.c:560-602`). -/
def throwChk {α} (e : V) (k : M α) : M α := do
  match e with
  | .exc _ => k
  | e => do
    let w ← getW
    raiseNew .typeE s!"exceptions must be classes or instances deriving from BaseException, not {typeName w e}"

/-- Whether a value is a coroutine or generator frame of this model. -/
def V.isFrameV : V → Bool
  | .frame .. => true
  | _ => false

/-- `throw(e)` into frame `fr` (number `n`) suspended in an `await` whose iterator `it` is not a
frame of this model (`_gen_throw`, `Objects/genobject.c:689-725`): the frame is marked executing and
`it.throw` is looked up (`PyObject_GetOptionalAttr`, `:692`). Found: the body resumes with its call's
outcome. Lookup error other than `AttributeError`: the frame state is restored and the error
propagates (`:692-696`). No `throw`: `throw_here` (`:719-725`) raises `e` at the await point, after
the argument check for a non-exception. -/
def throwDeleg (E : Env) (n : Nat) (fr : Frame) (e it : V) : M V := do
  let kind := if fr.fn.isGen then "generator" else "coroutine"
  setFrSt n .running
  match ← capture (P.getA it .throw) with
  | .ok m => runBody n kind (bodyResume P E fr.fn fr.st (.throwM m e))
  | .error x => do
    if ← isAttrErr x then
      match e with
      | .exc _ => runBody n kind (bodyResume P E fr.fn fr.st (.raiseAt e))
      | _ => do
        setFrSt n fr.st
        throwChk e (raise e)
    else do
      setFrSt n fr.st
      raise x

/-- **`gen.send(v)` / `gen.throw(e)`** of a modelled frame (`gen_send_ex`,
`Objects/genobject.c:330-376`; `_gen_throw`, `:625-725`). A `throw` into a frame suspended in an
`await` (`FRAME_SUSPENDED_YIELD_FROM`, `:651-717`) is passed on: to a generator or coroutine object
directly; to any other iterator through its `throw` attribute, looked up with the frame marked
running (`PyObject_GetOptionalAttr`, `:692-700`): when the lookup raises anything but an
`AttributeError`, the frame is put back in the `await`, suspended, and that exception propagates
(no code of the frame runs, its `finally` included); when there is no `throw`, `e` is raised in the
frame at the `await` (`throw_here`), or, for an `e` that is not an exception, the frame is put back
and `gen_set_exception`'s `TypeError` propagates (`:719-724`). -/
def frameResume (E : Env) (n : Nat) (r : Res) : M V := do
  let fr ← getFrame n
  let g := fr.fn.isGen
  let kind := if g then "generator" else "coroutine"
  match r, fr.st with
  | .send v, .fresh =>
    if v ≠ .none then raiseNew .typeE s!"can't send non-None value to a just-started {kind}"
    else runBody n kind (bodyStart P E fr.fn)
  | _, .running => raiseNew .valueE s!"{kind} already executing"
  | .send _, .done =>
    if g then raise (← newExc (stopExc .none)) else raiseNew .runtime "cannot reuse already awaited coroutine"
  | .throw e, .done =>
    if g then throwChk e (raise e) else raiseNew .runtime "cannot reuse already awaited coroutine"
  | .throw e, .fresh => throwChk e (do
      setFrSt n .done
      raise e)
  | .throw e, st =>
    if st.delegating then
      if st.awIt.isFrameV then runBody n kind (bodyResume P E fr.fn st (.throw e))
      else throwDeleg P E n fr e st.awIt
    else throwChk e (runBody n kind (bodyResume P E fr.fn st (.throw e)))
  | .send v, st => runBody n kind (bodyResume P E fr.fn st (.send v))
  -- not a resumption from outside a frame (`subResume` makes these for the iterator an `await`
  -- delegates to)
  | .throwM .., _ | .raiseAt _, _ => fuel

end

end PyLean.AsyncioFut.H

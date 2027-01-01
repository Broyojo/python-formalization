import PyLean.CoreLibs.Cwx.Model

/-! Frames and threads: _getframe(), _getframemodulename(), _current_frames(), _current_exceptions(), call_tracing(). Python/sysmodule.c:2087-2185 and 2594-2629, CPython 3.15.2, as it is written. Objects are of a type O, frames (_PyInterpreterFrame) of a type Fr. `none` is NULL. -/

namespace PyLean.CoreLibs.Sfr
open PyLean.CoreLibs.Flp (T cs)

/-- The exception that is set, and all the rest -/
structure St (O S : Type) where
  exc : Option O
  out : S

/-- What is outside. Each call can run Python code and gives a state. -/
structure World (O Fr S : Type) where
  nothing : O
  /-- tstate->current_frame, its previous one, and so on -/
  stack : S → List Fr
  /-- _PyFrame_IsIncomplete() -/
  incomplete : Fr → Bool
  /-- _PyFrame_GetFrameObject(): the frame object of this frame, made when it is asked for first -/
  frameObject : Fr → St O S → Option O × St O S
  /-- f_funcobj, `none` for a null reference; PyFunction_GetModule(), entry fnc-function-c-api -/
  funcobj : Fr → Option O
  getModule : O → St O S → Option O × St O S
  /-- PyErr_SetString(PyExc_ValueError, text): the new exception -/
  valueError : T → S → O
  /-- PySys_Audit() with an object and the format "(O)", and with a number and the format "i", entry sysaudit-event -/
  auditObject : T → T → O → St O S → Int × St O S
  auditInt : T → T → Int → St O S → Int × St O S
  /-- _PyThread_CurrentFrames(), _PyThread_CurrentExceptions() (Python/pystate.c:2792-2905), _PyEval_CallTracing(func, args) (Python/ceval.c:2495-2509) -/
  currentFrames : St O S → Option O × St O S
  currentExceptions : St O S → Option O × St O S
  callTracing : O → O → St O S → Option O × St O S

section
variable {O Fr S : Type} (W : World O Fr S)
/-- _PyFrame_GetFirstComplete(): this frame or the first one behind it that is complete, with what is behind it -/
def firstComplete_ : List Fr → List Fr
  | [] => []
  | f :: l => if W.incomplete f = true then firstComplete_ l else f :: l
/-- The loop of sys__getframe_impl() (:2111-2117); the frame is the first of the list. -/
def walk_ : Nat → List Fr → List Fr
  | 0, l => l
  | _ + 1, [] => []
  | depth + 1, _ :: previous => match firstComplete_ W previous with
    | [] => []
    | f :: l => walk_ depth (f :: l)
/-- sys__getframe_impl() (:2087-2132) -/
def getframe_ (depth : Int) (s : St O S) : Option O × St O S := match walk_ W depth.toNat (W.stack s.out) with
  | [] => (none, { s with exc := some (W.valueError (cs "call stack is not deep enough") s.out) })
  | frame :: _ => match W.frameObject frame s with
    | (none, s) => (none, s)
    | (some pyFrame, s) => let r := W.auditObject (cs "sys._getframe") (cs "(O)") pyFrame s; if r.1 < 0 then (none, r.2) else (some pyFrame, r.2)
/-- sys__current_frames_impl() (:2134-2148), sys__current_exceptions_impl() (:2150-2164), sys_call_tracing_impl() (:2166-2185) -/
def currentFrames_ (s : St O S) : Option O × St O S := W.currentFrames s
def currentExceptions_ (s : St O S) : Option O × St O S := W.currentExceptions s
def callTracing_ (func args : O) (s : St O S) : Option O × St O S := W.callTracing func args s
/-- The loop of sys__getframemodulename_impl() (:2616-2618): depth is made smaller for each complete frame that is looked at. -/
def skip_ : List Fr → Int → List Fr
  | [], _ => []
  | f :: previous, depth => if W.incomplete f = true then skip_ previous depth else if depth > 0 then skip_ previous (depth - 1) else f :: previous
/-- sys__getframemodulename_impl() (:2594-2629) -/
def moduleName_ (depth : Int) (s : St O S) : Option O × St O S :=
  let r := W.auditInt (cs "sys._getframemodulename") (cs "i") depth s
  if r.1 < 0 then (none, r.2) else
  match skip_ W (W.stack r.2.out) depth with
  | [] => (some W.nothing, r.2)
  | f :: _ => match W.funcobj f with
    | none => (some W.nothing, r.2)
    | some func => match W.getModule func r.2 with
      | (none, s) => (some W.nothing, { s with exc := none })
      | (some m, s) => (some m, s)
end
end PyLean.CoreLibs.Sfr

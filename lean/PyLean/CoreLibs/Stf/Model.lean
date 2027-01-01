import PyLean.CoreLibs.Cwx.Model

/-! Trace and profile functions, and the hooks of asynchronous generators: settrace(), setprofile() and their trampolines, set_asyncgen_hooks(). Python/sysmodule.c:1058-1295 and 1417-1535, CPython 3.15.2, as it is written. Objects are of a type O; the state S has all the rest, the exception that is set too. `none` is NULL. -/

namespace PyLean.CoreLibs.Stf
open PyLean.CoreLibs.Flp (T cs)

/-- A Py_tracefunc: NULL, trace_trampoline(), profile_trampoline() -/
inductive Func
  | null
  | trace
  | profile
  deriving DecidableEq

/-- What is outside. Each call can run Python code and gives a state; a negative number and NULL mean that an exception is set in it. -/
structure World (O S : Type) where
  nothing : O
  /-- the interned str with this text -/
  text : T → O
  callable : O → Bool
  /-- _PyObject_VectorcallTstate() with positional arguments -/
  call : O → List O → S → Option O × S
  /-- _PyEval_SetTrace(tstate, func, arg), _PyEval_SetProfile(), and the two for all threads (Python/legacy_tracing.c:525-774) -/
  setTrace : Func → Option O → S → Int × S
  setProfile : Func → Option O → S → Int × S
  setTraceAll : Func → Option O → S → Int × S
  setProfileAll : Func → Option O → S → Int × S
  /-- tstate->c_traceobj, tstate->c_profileobj -/
  traceObj : S → Option O
  profileObj : S → Option O
  /-- frame->f_trace -/
  fTrace : O → S → Option O
  setFTrace : O → Option O → S → S
  /-- PyArg_ParseTupleAndKeywords(args, kw, format, names, two targets that are NULL before) -/
  parse : O → Option O → T → List T → S → Option (Option O × Option O) × S
  /-- PyErr_Format(PyExc_TypeError, text with %.50s for the tp_name of the type of this object) -/
  typeError : T → O → S → S
  /-- _PyEval_GetAsyncGenFirstiter(), _PyEval_GetAsyncGenFinalizer(), and what sets them (Python/ceval.c:2571-2609) -/
  firstiter : S → Option O
  finalizer : S → Option O
  setFirstiter : Option O → S → Int × S
  setFinalizer : Option O → S → Int × S
  /-- PyStructSequence_New(&AsyncGenHooksType), PyStructSequence_SET_ITEM() -/
  newHooks : S → Option O × S
  setItem : O → Nat → O → S → S

/-- whatstrings (:1060-1069) -/
def whatstrings : List T := [cs "call", cs "exception", cs "line", cs "return", cs "c_call", cs "c_exception", cs "c_return", cs "opcode"]
/-- keywords of sys_set_asyncgen_hooks() -/
def hookNames : List T := [cs "firstiter", cs "finalizer"]

section
variable {O S : Type} [DecidableEq O] (W : World O S)
/-- call_trampoline() (:1072-1084) -/
def call_ (callback frame : O) (what : Fin 8) (arg : Option O) (s : S) : Option O × S := W.call callback [frame, W.text (whatstrings.getD what.val []), match arg with | none => W.nothing | some a => a] s
/-- profile_trampoline() (:1086-1099) -/
def profile_ (self frame : O) (what : Fin 8) (arg : Option O) (s : S) : Int × S := match call_ W self frame what arg s with
  | (none, s) => (-1, (W.setProfile .null none s).2)
  | (some _, s) => (0, s)
/-- trace_trampoline() (:1101-1131); PyTrace_CALL is 0. -/
def trace_ (self frame : O) (what : Fin 8) (arg : Option O) (s : S) : Int × S := match (if what = 0 then some self else W.fTrace frame s) with
  | none => (0, s)
  | some callback => match call_ W callback frame what arg s with
    | (none, s) =>
      let s := (W.setTrace .null none s).2
      (-1, W.setFTrace frame none s)
    | (some result, s) => if result ≠ W.nothing then (0, W.setFTrace frame (some result) s) else (0, s)
/-- sys_settrace() (:1133-1161) -/
def settrace_ (function : O) (s : S) : Option O × S :=
  if function = W.nothing then
    let r := W.setTrace .null none s
    if r.1 < 0 then (none, r.2) else (some W.nothing, r.2)
  else
    let r := W.setTrace .trace (some function) s
    if r.1 < 0 then (none, r.2) else (some W.nothing, r.2)
/-- sys__settraceallthreads() (:1163-1193) -/
def settraceAll_ (arg : O) (s : S) : Option O × S :=
  let (func, argument) := if arg ≠ W.nothing then (Func.trace, some arg) else (Func.null, none)
  let r := W.setTraceAll func argument s
  if r.1 < 0 then (none, r.2) else (some W.nothing, r.2)
/-- sys_gettrace_impl() (:1195-1213) -/
def gettrace_ (s : S) : Option O × S := match W.traceObj s with
  | none => (some W.nothing, s)
  | some temp => (some temp, s)
/-- sys_setprofile() (:1215-1243) -/
def setprofile_ (function : O) (s : S) : Option O × S :=
  if function = W.nothing then
    let r := W.setProfile .null none s
    if r.1 < 0 then (none, r.2) else (some W.nothing, r.2)
  else
    let r := W.setProfile .profile (some function) s
    if r.1 < 0 then (none, r.2) else (some W.nothing, r.2)
/-- sys__setprofileallthreads() (:1245-1275) -/
def setprofileAll_ (arg : O) (s : S) : Option O × S :=
  let (func, argument) := if arg ≠ W.nothing then (Func.profile, some arg) else (Func.null, none)
  let r := W.setProfileAll func argument s
  if r.1 < 0 then (none, r.2) else (some W.nothing, r.2)
/-- sys_getprofile_impl() (:1277-1295) -/
def getprofile_ (s : S) : Option O × S := match W.profileObj s with
  | none => (some W.nothing, s)
  | some temp => (some temp, s)
/-- sys_set_asyncgen_hooks() (:1438-1494) -/
def setHooks_ (args : O) (kw : Option O) (s : S) : Option O × S := match W.parse args kw (cs "|OO") hookNames s with
  | (none, s) => (none, s)
  | (some (firstiter, finalizer), s) =>
    let bad (o : Option O) : Option O := match o with
      | none => none
      | some f => if f ≠ W.nothing then (if W.callable f = false then some f else none) else none
    match bad finalizer with
    | some f => (none, W.typeError (cs "callable finalizer expected, got ") f s)
    | none => match bad firstiter with
      | some f => (none, W.typeError (cs "callable firstiter expected, got ") f s)
      | none =>
        let cur_finalizer := W.finalizer s
        let set (f : Option O → S → Int × S) (o : Option O) (s : S) : Int × S := match o with
          | none => (0, s)
          | some h => if h ≠ W.nothing then f (some h) s else f none s
        let r := set W.setFinalizer finalizer s
        if r.1 < 0 then (none, r.2) else
        let r := set W.setFirstiter firstiter r.2
        if r.1 < 0 then (none, (W.setFinalizer cur_finalizer r.2).2) else (some W.nothing, r.2)
/-- sys_get_asyncgen_hooks_impl() (:1502-1535) -/
def getHooks_ (s : S) : Option O × S :=
  let firstiter := W.firstiter s
  let finalizer := W.finalizer s
  match W.newHooks s with
  | (none, s) => (none, s)
  | (some res, s) =>
    let firstiter := match firstiter with | none => W.nothing | some f => f
    let finalizer := match finalizer with | none => W.nothing | some f => f
    (some res, W.setItem res 1 finalizer (W.setItem res 0 firstiter s))
end
end PyLean.CoreLibs.Stf

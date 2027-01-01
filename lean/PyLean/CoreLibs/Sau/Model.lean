import PyLean.CoreLibs.Cwx.Model

/-! Audit hooks: PySys_Audit(), PySys_AuditTuple(), PySys_AddAuditHook(), sys.addaudithook(), sys.audit(). Python/sysmodule.c:230-582, CPython 3.15.2, as it is written. Objects, exceptions too, are of a type O; H is a hook of C, a function with its userData. -/

namespace PyLean.CoreLibs.Sau
open PyLean.CoreLibs.Flp (T cs)

/-- What is there when a function is called. -/
structure St (O H S : Type) where
  /-- the exception that is set -/
  exc : Option O
  /-- there is a current thread state; runtime->initialized; this thread is the one that ends the interpreter -/
  thread : Bool
  initialized : Bool
  finalizing : Bool
  /-- config->verbose -/
  verbose : Int
  /-- tstate->tracing -/
  tracing : Int
  /-- runtime->audit_hooks.head and what follows it -/
  chooks : List H
  /-- interp->audit_hooks, `none` for NULL -/
  hooks : Option (List O)
  /-- all the rest -/
  out : S

/-- What is outside. Each call gets the whole state, with the exception that is set, and leaves one. `none` is NULL. V is a va_list. -/
structure World (O H V S : Type) where
  nothing : O
  isTuple : O → Bool
  /-- subclasses too -/
  isRuntimeError : O → Bool
  isException : O → Bool
  isStopIteration : O → Bool
  /-- a va_list with nothing in it, and one with this one object -/
  noargs : V
  one : O → V
  /-- Py_VaBuildValue(format, vargs) -/
  build : List Nat → V → St O H S → Option O × St O H S
  /-- PyTuple_New(0); PyTuple_Pack(1, o) -/
  empty : St O H S → Option O × St O H S
  pack : O → St O H S → Option O × St O H S
  /-- hookCFunction(event, args, userData) -/
  chook : H → List Nat → O → St O H S → Int × St O H S
  /-- PyUnicode_FromString(event) -/
  str : List Nat → St O H S → Option O × St O H S
  /-- PyObject_GetOptionalAttr(hook, '__cantrace__'): the number and the object; PyObject_IsTrue() -/
  cantrace : O → St O H S → Int × Option O × St O H S
  isTrue : O → St O H S → Int × St O H S
  /-- hook(name, args) -/
  call : O → O → O → St O H S → Option O × St O H S
  /-- PyErr_Format(PyExc_TypeError, text with %s for the tp_name of the type of this object) -/
  typeError : T → O → St O H S → St O H S
  /-- PySys_WriteStderr(text), entry syswrite-printf -/
  stderr : T → St O H S → St O H S
  /-- PyMem_RawMalloc() of an item; _PyErr_NoMemory() -/
  malloc : St O H S → Bool × St O H S
  noMemory : St O H S → St O H S
  /-- there is memory for PyList_New(0); for one item more in PyList_Append(). When there is none a MemoryError is set. -/
  newList : St O H S → Bool × St O H S
  append : O → St O H S → Bool × St O H S

section
variable {O H V S : Type} (W : World O H V S)
/-- should_audit() (:230-241), where PyDTrace_AUDIT_ENABLED() is 0; `none` is NULL for the interpreter. -/
def should_ (interp : Option (St O H S)) : Bool := match interp with
  | none => false
  | some s => !s.chooks.isEmpty || s.hooks.isSome
/-- PyThreadState_EnterTracing(), PyThreadState_LeaveTracing() (Python/ceval.c:2480-2492) -/
def enter (s : St O H S) : St O H S := { s with tracing := s.tracing + 1 }
def leave (s : St O H S) : St O H S := { s with tracing := s.tracing - 1 }
/-- The loop over the hooks of C (:292-301) from the item at i on; e->next is read after the call. `none`: n steps are not enough. -/
def cloop (event : List Nat) (args : O) : Nat → Nat → St O H S → Option (Bool × St O H S)
  | 0, _, _ => none
  | n + 1, i, s => match s.chooks[i]? with
    | none => some (true, s)
    | some e => let r := W.chook e event args s; if r.1 < 0 then some (false, r.2) else cloop event args n (i + 1) r.2
/-- The end of PyIter_Next() (Objects/abstract.c:2872-2928) when there is no other item: a StopIteration that is set is dropped. -/
def atEnd_ (s : St O H S) : St O H S := if s.exc.any W.isStopIteration = true then { s with exc := none } else s
/-- The loop over the hooks of Python (:322-345) from the item at i on, with the iterator of a list: the state behind it. -/
def pyloop (name args : O) : Nat → Nat → St O H S → Option (St O H S)
  | 0, _, _ => none
  | n + 1, i, s => match (s.hooks.getD [])[i]? with
    | none => some (atEnd_ W s)
    | some hook =>
      let (can, o, s) := W.cantrace hook s
      let (can, s) := match o with
        | some o => W.isTrue o s
        | none => (can, s)
      if can < 0 then some s else
      let s := if can ≠ 0 then leave s else s
      let (o, s) := W.call hook name args s
      let s := if can ≠ 0 then enter s else s
      match o with
      | none => some s
      | some _ => pyloop name args n (i + 1) s
/-- The event args (:276-289): an empty format is none. -/
def args_ (fmt : List Nat) (vargs : V) (s : St O H S) : Option O × St O H S := if fmt ≠ [] then
      let (eventArgs, s) := W.build fmt vargs s
      match eventArgs with
      | some a => if W.isTuple a = false then W.pack a s else (some a, s)
      | none => (none, s)
    else W.empty s
/-- sys_audit_tstate() (:244-369); ts is whether the thread state is not NULL. -/
def tstate_ (n : Nat) (ts : Bool) (event : List Nat) (argFormat : Option (List Nat)) (vargs : V) (s : St O H S) : Option (Int × St O H S) :=
  if ts = false then some (0, s) else
  if should_ (some s) = false then some (0, s) else
  let exc := s.exc
  let s := { s with exc := none }
  let (eventArgs, s) := args_ W (argFormat.getD []) vargs s
  match eventArgs with
  | none => some (-1, s)
  | some args => match cloop W event args n 0 s with
    | none => none
    | some (false, s) => some (-1, s)
    | some (true, s) => match s.hooks with
      | none => some (0, { s with exc := exc })
      | some _ => match W.str event s with
        | (none, s) => some (-1, s)
        | (some name, s) => match pyloop W name args n 0 (enter s) with
          | none => none
          | some s => let s := leave s; if s.exc.isSome then some (-1, s) else some (0, { s with exc := exc })
/-- _PySys_Audit() (:371-380), PySys_Audit() (:382-391) -/
def audit_ (n : Nat) (ts : Bool) (event : List Nat) (argFormat : Option (List Nat)) (vargs : V) (s : St O H S) : Option (Int × St O H S) := tstate_ W n ts event argFormat vargs s
def publicAudit_ (n : Nat) (event : List Nat) (argFormat : Option (List Nat)) (vargs : V) (s : St O H S) : Option (Int × St O H S) := tstate_ W n s.thread event argFormat vargs s
/-- the format "O" -/
def fmtO : List Nat := [79]
/-- PySys_AuditTuple() (:393-406) -/
def auditTuple_ (n : Nat) (event : List Nat) (args : Option O) (s : St O H S) : Option (Int × St O H S) := match args with
  | none => publicAudit_ W n event none W.noargs s
  | some a => if W.isTuple a = false then some (-1, W.typeError (cs "args must be tuple, got ") a s) else publicAudit_ W n event (some fmtO) (W.one a) s
def bytes (s : String) : List Nat := s.toList.map Char.toNat
/-- _PySys_ClearAuditHooks() (:413-450) -/
def clear_ (n : Nat) (ts : Bool) (s : St O H S) : Option (St O H S) :=
  if ts = false then some s else
  if s.finalizing = false then some s else
  let s := if s.verbose ≠ 0 then W.stderr (cs "# clear sys.audit hooks\n") s else s
  match audit_ W n ts (bytes "cpython._PySys_ClearAuditHooks") none W.noargs s with
  | none => none
  | some (_, s) => some { s with exc := none, chooks := [] }
/-- add_audit_hook_entry_unlocked() (:452-466): the walk to the last item -/
def insert_ : List H → H → List H
  | [], e => [e]
  | [last], e => [last, e]
  | a :: b :: l, e => a :: insert_ (b :: l) e
/-- PySys_AddAuditHook() (:468-512) -/
def addC_ (n : Nat) (hook : H) (s : St O H S) : Option (Int × St O H S) :=
  let ts := if s.initialized = true then s.thread else false
  let rest (s : St O H S) : Option (Int × St O H S) := match W.malloc s with
    | (false, s) => some (-1, if ts = true then W.noMemory s else s)
    | (true, s) => some (0, { s with chooks := insert_ s.chooks hook })
  if ts = true then match audit_ W n ts (bytes "sys.addaudithook") none W.noargs s with
    | none => none
    | some (r, s) => if r < 0 then (if s.exc.any W.isRuntimeError = true then some (0, { s with exc := none }) else some (-1, s)) else rest s
  else rest s
/-- sys_addaudithook_impl() (:514-553): the object, or NULL -/
def addPy_ (n : Nat) (hook : O) (s : St O H S) : Option (Option O × St O H S) := match audit_ W n true (bytes "sys.addaudithook") none W.noargs s with
  | none => none
  | some (r, s) => if r < 0 then (if s.exc.any W.isException = true then some (some W.nothing, { s with exc := none }) else some (none, s)) else
    let add (s : St O H S) : Option (Option O × St O H S) := match W.append hook s with
      | (false, s) => some (none, s)
      | (true, s) => some (some W.nothing, { s with hooks := s.hooks.map (· ++ [hook]) })
    match s.hooks with
    | none => match W.newList s with
      | (false, s) => some (none, s)
      | (true, s) => add { s with hooks := some [] }
    | some _ => add s
/-- sys_audit_impl() (:555-582) -/
def sysAudit_ (n : Nat) (event : List Nat) (args : O) (s : St O H S) : Option (Option O × St O H S) :=
  if should_ (some s) = false then some (some W.nothing, s) else
  match audit_ W n true event (some fmtO) (W.one args) s with
  | none => none
  | some (r, s) => if r < 0 then some (none, s) else some (some W.nothing, s)
end
end PyLean.CoreLibs.Sau

import PyLean.CoreLibs.Fnc.Wrap

/-! Functions, Objects/funcobject.c:18-249, 376-1058, 1105-1181, 1237-1242 and 1320-1374, CPython 3.15.2: the C functions as they are written, and their laws. Programs, steps and laws are written as in Blt/Base.lean. -/

namespace PyLean.CoreLibs.Fnc.Fn

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Mobj

variable {O E S α β : Type}

def cut100 (s : String) : String := String.ofList (cutUtf8 100 s.toList)
/-- PyFunction_WatchEvent (Include/cpython/funcobject.h:132-144) -/
inductive Event | create | destroy | modifyCode | modifyDefaults | modifyKwdefaults | modifyQualname
  deriving DecidableEq
def Event.number : Event → Nat | .create => 0 | .destroy => 1 | .modifyCode => 2 | .modifyDefaults => 3 | .modifyKwdefaults => 4 | .modifyQualname => 5
/-- The fields of PyFunctionObject, where none is NULL. func_version has no visible effect but in the caches of the interpreter, and is left out. -/
structure FFields (O : Type) where
  globals : O
  builtins : O
  code : O
  name : O
  qualname : O
  vectorcall : O
  defaults : Option O
  kwdefaults : Option O
  closure : Option O
  doc : Option O
  module : Option O
  annotations : Option O
  annotate : Option O
  typeparams : Option O
  deriving DecidableEq
/-- PyFrameConstructor -/
structure Constr (O : Type) where
  globals : O
  builtins : O
  name : O
  qualname : O
  code : O
  defaults : Option O
  kwdefaults : Option O
  closure : Option O
/-- What the functions ask the rest of the interpreter for -/
structure FnEnv (O E S : Type) where
  none : O
  one : O
  emptyTuple : O
  /-- _PyFunction_Vectorcall -/
  standard : O
  /-- __FILE__ -/
  file : String
  isFunction : O → Bool
  isStr : O → Bool
  isTuple : O → Bool
  isTupleExact : O → Bool
  isDict : O → Bool
  isCode : O → Bool
  isCell : O → Bool
  callable : O → Bool
  /-- the items of a tuple, the size of a dict, the text of a str, tp_name, the name for `%T`, and the address for `%p` -/
  items : O → List O
  dictLen : O → S → Nat
  strText : O → String
  typeName : O → S → String
  fullName : O → S → String
  address : O → String
  /-- co_nfreevars, co_flags, co_name, co_qualname and co_consts[0] of a code object -/
  nfree : O → Nat
  flags : O → Nat
  codeName : O → O
  codeQualname : O → O
  firstConst : O → Option O
  fields : O → S → FFields O
  put : O → FFields O → S → S
  /-- a new function with these fields, and a new empty dict -/
  alloc : FFields O → S → O × S
  newDict : S → O × S
  /-- interp->func_watchers[i], and interp->active_func_watchers, whose bit i is set when there is a watcher i -/
  watcher : Nat → S → Option O
  setWatcher : Nat → Option O → S → S
  active : S → Nat
  setActive : Nat → S → S
  /-- a call of a watcher, which raises or returns 0, and PyErr_FormatUnraisable() with the exception and the text -/
  watch : O → Event → O → Option O → Op E S Unit
  unraisable : E → String → S → S
  /-- PySys_Audit() with an object, and a name and a value where there are some; PyErr_Warn() -/
  audit : String → O → Option String → Option O → Op E S Unit
  warn : String → String → Op E S Unit
  call : O → List O → Op E S O
  repr : O → Op E S String
  dictSet : O → O → O → Op E S Unit
  /-- PyDict_GetItemRef() with `__name__`, _PyDict_LoadBuiltinsFromGlobals(), _PyCode_VerifyStateless() -/
  moduleName : O → Op E S (Option O)
  loadBuiltins : O → Op E S O
  codeStateless : O → O → O → Op E S Unit

/-- PyErr_BadInternalCall() in this line of the file -/
def badCall_ (N : FnEnv O E S) (line : Nat) : L E S α := fail "SystemError" s!"{N.file}:{line}: bad argument to internal function"
/-- The new value of fields, which the C code writes without a step between -/
def store_ (N : FnEnv O E S) (f : O) (upd : FFields O → FFields O) : L E S Unit := make fun s => ((), N.put f (upd (N.fields f s)) s)
/-- d != NULL && check(d) -/
def given (check : O → Bool) (d : Option O) : Bool := match d with | none => false | some d => check d
/-- None is NULL. -/
def noNone (N : FnEnv O E S) [DecidableEq O] (d : Option O) : Option O := if d = some N.none then none else d
/-- CO_GENERATOR | CO_COROUTINE | CO_ASYNC_GENERATOR -/
def kindMask : Nat := 0x20 ||| 0x80 ||| 0x200
def nameOf : Event → String
  | .create => "PyFunction_EVENT_CREATE" | .destroy => "PyFunction_EVENT_DESTROY" | .modifyCode => "PyFunction_EVENT_MODIFY_CODE" | .modifyDefaults => "PyFunction_EVENT_MODIFY_DEFAULTS"
  | .modifyKwdefaults => "PyFunction_EVENT_MODIFY_KWDEFAULTS" | .modifyQualname => "PyFunction_EVENT_MODIFY_QUALNAME"
/-- One watcher (:40-47); its place is empty only when a watcher before it took it away during this event. -/
def watchOne_ (N : FnEnv O E S) (ev : Event) (f : O) (new : Option O) (i : Nat) : L E S Unit := withS fun s => match N.watcher i s with
  | none => fail "SystemError" "NOT REACHED"
  | some cb => do
    match ← try_ (N.watch cb ev f new) with
    | .ok _ => return ()
    | .error e => make fun s => ((), N.unraisable e s!"Exception ignored in {nameOf ev} watcher callback for function {N.strText (N.fields f s).qualname} at {N.address f}" s)
/-- The loop of notify_func_watchers() (:36-49), at most one turn for each of the 8 bits -/
def notifyGo (N : FnEnv O E S) (ev : Event) (f : O) (new : Option O) : Nat → Nat → Nat → L E S Unit
  | 0, _, _ => return ()
  | k + 1, bits, i => if bits = 0 then return () else do
    let _ ← (if bits % 2 = 1 then watchOne_ N ev f new i else return () : L E S Unit)
    notifyGo N ev f new k (bits / 2) (i + 1)
def notify_ (N : FnEnv O E S) (ev : Event) (f : O) (new : Option O) : L E S Unit := withS fun s => notifyGo N ev f new 8 (N.active s) 0
/-- handle_func_event() (:53-79); what it does for the JIT and the statistics cannot be seen. -/
def handle_ (N : FnEnv O E S) (ev : Event) (f : O) (new : Option O) : L E S Unit := withS fun s => if N.active s ≠ 0 then notify_ N ev f new else return ()
/-- The loop over the names and annotations in a tuple (:567-576) -/
def fill_ (N : FnEnv O E S) (d : O) : List O → L E S Unit
  | k :: v :: r => do let _ ← op (N.dictSet d k v); fill_ N d r
  | _ => return ()
/-- The loop over the closure (:1148-1156) -/
def cells_ (N : FnEnv O E S) : List O → L E S Unit
  | [] => return ()
  | o :: r => if N.isCell o = false then withS fun s => fail "TypeError" s!"arg 5 (closure) expected cell, found {N.typeName o s}" else cells_ N r
/-- func_event_name() -/
def eventName_ (_ : FnEnv O E S) (ev : Event) : L E S String := return match ev with
  | .create => "PyFunction_EVENT_CREATE" | .destroy => "PyFunction_EVENT_DESTROY" | .modifyCode => "PyFunction_EVENT_MODIFY_CODE" | .modifyDefaults => "PyFunction_EVENT_MODIFY_DEFAULTS"
  | .modifyKwdefaults => "PyFunction_EVENT_MODIFY_KWDEFAULTS" | .modifyQualname => "PyFunction_EVENT_MODIFY_QUALNAME"
/-- PyFunction_AddWatcher() -/
def addWatcher_ (N : FnEnv O E S) (cb : O) : L E S Nat := withS fun s => match (List.range 8).find? (fun i => (N.watcher i s).isNone) with
  | some i => make fun s => (i, N.setActive (N.active s ||| 1 <<< i) (N.setWatcher i (some cb) s))
  | none => fail "RuntimeError" "no more func watcher IDs available"
/-- PyFunction_ClearWatcher(); the number is a C int. -/
def clearWatcher_ (N : FnEnv O E S) (i : Int) : L E S Unit :=
  if i < 0 ∨ i ≥ 8 then fail "ValueError" s!"invalid func watcher ID {i}" else withS fun s =>
  if N.watcher i.toNat s = none then fail "ValueError" s!"no func watcher set for ID {i}" else
  make fun s => ((), N.setActive (N.active s &&& (255 - 1 <<< i.toNat)) (N.setWatcher i.toNat none s))
/-- _PyFunction_FromConstructor() -/
def fromConstructor_ (N : FnEnv O E S) (c : Constr O) : L E S O := do
  let module ← op (N.moduleName c.globals)
  let f ← make (N.alloc ⟨c.globals, c.builtins, c.code, c.name, c.qualname, N.standard, c.defaults, c.kwdefaults, c.closure, some N.none, module, none, none, none⟩)
  let _ ← handle_ N .create f none
  return f
/-- PyFunction_NewWithQualName() -/
def newWithQualName_ (N : FnEnv O E S) (code globals : O) (qualname : Option O) : L E S O := do
  let doc := if N.flags code &&& 0x4000000 ≠ 0 then (match N.firstConst code with | some d => if N.isStr d = true then d else N.none | none => N.none) else N.none
  let module ← op (N.moduleName globals)
  let builtins ← op (N.loadBuiltins globals)
  let f ← make (N.alloc ⟨globals, builtins, code, N.codeName code, qualname.getD (N.codeQualname code), N.standard, none, none, none, some doc, module, none, none, none⟩)
  let _ ← handle_ N .create f none
  return f
/-- PyFunction_New() -/
def new_ (N : FnEnv O E S) (code globals : O) : L E S O := newWithQualName_ N code globals none
/-- PyFunction_GetCode() -/
def getCode_ (N : FnEnv O E S) (f : O) : L E S (Option O) := if N.isFunction f = false then badCall_ N 385 else withS fun s => return some (N.fields f s).code
/-- PyFunction_GetGlobals() -/
def getGlobals_ (N : FnEnv O E S) (f : O) : L E S (Option O) := if N.isFunction f = false then badCall_ N 395 else withS fun s => return some (N.fields f s).globals
/-- PyFunction_GetModule() -/
def getModule_ (N : FnEnv O E S) (f : O) : L E S (Option O) := if N.isFunction f = false then badCall_ N 405 else withS fun s => return (N.fields f s).module
/-- PyFunction_GetDefaults() -/
def getDefaults_ (N : FnEnv O E S) (f : O) : L E S (Option O) := if N.isFunction f = false then badCall_ N 415 else withS fun s => return (N.fields f s).defaults
/-- PyFunction_GetKwDefaults() -/
def getKwDefaults_ (N : FnEnv O E S) (f : O) : L E S (Option O) := if N.isFunction f = false then badCall_ N 464 else withS fun s => return (N.fields f s).kwdefaults
/-- PyFunction_GetClosure() -/
def getClosure_ (N : FnEnv O E S) (f : O) : L E S (Option O) := if N.isFunction f = false then badCall_ N 503 else withS fun s => return (N.fields f s).closure
/-- PyFunction_SetDefaults(); d is NULL when it is left out. -/
def setDefaults_ (N : FnEnv O E S) [DecidableEq O] (f : O) (d : Option O) : L E S Unit :=
  if N.isFunction f = false then badCall_ N 425 else
  if ¬(d = some N.none ∨ given N.isTuple d = true) then fail "SystemError" "non-tuple default args" else do
  let _ ← handle_ N .modifyDefaults f (if d = some N.none then none else d)
  store_ N f fun F => { F with defaults := if d = some N.none then none else d }
/-- PyFunction_SetKwDefaults(); d is NULL when it is left out. -/
def setKwDefaults_ (N : FnEnv O E S) [DecidableEq O] (f : O) (d : Option O) : L E S Unit :=
  if N.isFunction f = false then badCall_ N 474 else
  if ¬(d = some N.none ∨ given N.isDict d = true) then fail "SystemError" "non-dict keyword only default args" else do
  let _ ← handle_ N .modifyKwdefaults f (if d = some N.none then none else d)
  store_ N f fun F => { F with kwdefaults := if d = some N.none then none else d }
/-- PyFunction_SetClosure(); a closure is always given. -/
def setClosure_ (N : FnEnv O E S) [DecidableEq O] (f c : O) : L E S Unit :=
  if N.isFunction f = false then badCall_ N 513 else
  if c = N.none then store_ N f fun F => { F with closure := none } else
  if N.isTuple c = true then store_ N f fun F => { F with closure := some c } else withS fun s => fail "SystemError" s!"expected tuple for closure, got '{cut100 (N.typeName c s)}'"
/-- PyFunction_SetVectorcall() -/
def setVectorcall_ (N : FnEnv O E S) (f v : O) : L E S Unit := store_ N f fun F => { F with vectorcall := v }
/-- func_get_annotation_dict() -/
def annotationDict_ (N : FnEnv O E S) (f : O) : L E S O := withS fun s => match (N.fields f s).annotations with
  | none => match (N.fields f s).annotate with
    | none => return N.none
    | some a => if N.callable a = false then return N.none else do
      let d ← op (N.call a [N.one])
      if N.isDict d = false then withS fun s => fail "TypeError" s!"__annotate__() must return a dict, not {N.fullName d s}" else do
        let _ ← store_ N f fun F => { F with annotations := some d }
        return d
  | some t => if N.isTupleExact t = true then do
      let d ← make N.newDict
      let _ ← fill_ N d (N.items t)
      let _ ← store_ N f fun F => { F with annotations := some d }
      return d
    else return t
/-- PyFunction_GetAnnotations() -/
def getAnnotations_ (N : FnEnv O E S) (f : O) : L E S O := if N.isFunction f = false then badCall_ N 589 else annotationDict_ N f
/-- PyFunction_SetAnnotations() -/
def setAnnotations_ (N : FnEnv O E S) [DecidableEq O] (f : O) (d : Option O) : L E S Unit :=
  if N.isFunction f = false then badCall_ N 599 else
  if ¬(d = some N.none ∨ given N.isDict d = true) then fail "SystemError" "non-dict annotations" else
  store_ N f fun F => { F with annotations := if d = some N.none then none else d, annotate := none }
/-- func_get_code() -/
def fgetCode_ (N : FnEnv O E S) (f : O) : L E S O := do
  let _ ← op (N.audit "object.__getattr__" f (some "__code__") none)
  withS fun s => return (N.fields f s).code
/-- func_set_code(); NULL is a deletion. -/
def fsetCode_ (N : FnEnv O E S) (f : O) (value : Option O) : L E S Unit := match value with
  | none => fail "TypeError" "__code__ must be set to a code object"
  | some c => if N.isCode c = false then fail "TypeError" "__code__ must be set to a code object" else do
    let _ ← op (N.audit "object.__setattr__" f (some "__code__") (some c))
    withS fun s =>
      let nclosure := match (N.fields f s).closure with | none => 0 | some t => (N.items t).length
      if nclosure ≠ N.nfree c then fail "ValueError" s!"{N.strText (N.fields f s).name}() requires a code object with {nclosure} free vars, not {N.nfree c}" else do
        let _ ← (if (N.flags (N.fields f s).code) &&& kindMask ≠ (N.flags c) &&& kindMask then op (N.warn "DeprecationWarning" "Assigning a code object of non-matching type is deprecated (e.g., from a generator to a plain function)") else return () : L E S Unit)
        let _ ← handle_ N .modifyCode f (some c)
        store_ N f fun F => { F with code := c }
/-- func_get_name() -/
def fgetName_ (N : FnEnv O E S) (f : O) : L E S O := withS fun s => return (N.fields f s).name
/-- func_set_name() -/
def fsetName_ (N : FnEnv O E S) (f : O) (value : Option O) : L E S Unit := match value with
  | none => fail "TypeError" "__name__ must be set to a string object"
  | some v => if N.isStr v = false then fail "TypeError" "__name__ must be set to a string object" else store_ N f fun F => { F with name := v }
/-- func_get_qualname() -/
def fgetQualname_ (N : FnEnv O E S) (f : O) : L E S O := withS fun s => return (N.fields f s).qualname
/-- func_set_qualname() -/
def fsetQualname_ (N : FnEnv O E S) (f : O) (value : Option O) : L E S Unit := match value with
  | none => fail "TypeError" "__qualname__ must be set to a string object"
  | some v => if N.isStr v = false then fail "TypeError" "__qualname__ must be set to a string object" else do
    let _ ← handle_ N .modifyQualname f (some v)
    store_ N f fun F => { F with qualname := v }
/-- func_get_doc() -/
def fgetDoc_ (N : FnEnv O E S) (f : O) : L E S O := withS fun s => return (N.fields f s).doc.getD N.none
/-- func_set_doc(): any object, or a deletion -/
def fsetDoc_ (N : FnEnv O E S) (f : O) (value : Option O) : L E S Unit := store_ N f fun F => { F with doc := value }
/-- func_get_module() -/
def fgetModule_ (N : FnEnv O E S) (f : O) : L E S O := withS fun s => return (N.fields f s).module.getD N.none
/-- func_set_module(): any object, or a deletion -/
def fsetModule_ (N : FnEnv O E S) (f : O) (value : Option O) : L E S Unit := store_ N f fun F => { F with module := value }
/-- func_get_defaults() -/
def fgetDefaults_ (N : FnEnv O E S) (f : O) : L E S O := do
  let _ ← op (N.audit "object.__getattr__" f (some "__defaults__") none)
  withS fun s => return (N.fields f s).defaults.getD N.none
/-- func_set_defaults(); None and a deletion are one. -/
def fsetDefaults_ (N : FnEnv O E S) [DecidableEq O] (f : O) (value : Option O) : L E S Unit :=
  if ¬(noNone N value = none ∨ given N.isTuple value = true) then fail "TypeError" "__defaults__ must be set to a tuple object" else do
    let _ ← op (if (noNone N value).isSome = true then N.audit "object.__setattr__" f (some "__defaults__") (noNone N value) else N.audit "object.__delattr__" f (some "__defaults__") none)
    let _ ← handle_ N .modifyDefaults f (noNone N value)
    store_ N f fun F => { F with defaults := noNone N value }
/-- func_get_kwdefaults() -/
def fgetKwdefaults_ (N : FnEnv O E S) (f : O) : L E S O := do
  let _ ← op (N.audit "object.__getattr__" f (some "__kwdefaults__") none)
  withS fun s => return (N.fields f s).kwdefaults.getD N.none
/-- func_set_kwdefaults(); None and a deletion are one. -/
def fsetKwdefaults_ (N : FnEnv O E S) [DecidableEq O] (f : O) (value : Option O) : L E S Unit :=
  if ¬(noNone N value = none ∨ given N.isDict value = true) then fail "TypeError" "__kwdefaults__ must be set to a dict object" else do
    let _ ← op (if (noNone N value).isSome = true then N.audit "object.__setattr__" f (some "__kwdefaults__") (noNone N value) else N.audit "object.__delattr__" f (some "__kwdefaults__") none)
    let _ ← handle_ N .modifyKwdefaults f (noNone N value)
    store_ N f fun F => { F with kwdefaults := noNone N value }
/-- function___annotate___get_impl() -/
def getAnnotate_ (N : FnEnv O E S) (f : O) : L E S O := withS fun s => return (N.fields f s).annotate.getD N.none
/-- function___annotate___set_impl() -/
def setAnnotate_ (N : FnEnv O E S) [DecidableEq O] (f : O) (value : Option O) : L E S Unit := match value with
  | none => fail "TypeError" "__annotate__ cannot be deleted"
  | some v => if v = N.none then store_ N f fun F => { F with annotate := some v } else
    if N.callable v = true then store_ N f fun F => { F with annotate := some v, annotations := none } else fail "TypeError" "__annotate__ must be callable or None"
/-- function___annotations___get_impl() -/
def fgetAnnotations_ (N : FnEnv O E S) (f : O) : L E S O := do
  let _ ← (withS fun s => if (N.fields f s).annotations = none ∧ ((N.fields f s).annotate.elim false N.callable) = false then do
      let d ← make N.newDict
      store_ N f fun F => { F with annotations := some d }
    else return () : L E S Unit)
  annotationDict_ N f
/-- function___annotations___set_impl() -/
def fsetAnnotations_ (N : FnEnv O E S) [DecidableEq O] (f : O) (value : Option O) : L E S Unit :=
  if ¬(noNone N value = none ∨ given N.isDict value = true) then fail "TypeError" "__annotations__ must be set to a dict object" else
  store_ N f fun F => { F with annotations := noNone N value, annotate := none }
/-- function___type_params___get_impl() -/
def getTypeParams_ (N : FnEnv O E S) (f : O) : L E S O := withS fun s => return (N.fields f s).typeparams.getD N.emptyTuple
/-- function___type_params___set_impl() -/
def setTypeParams_ (N : FnEnv O E S) (f : O) (value : Option O) : L E S Unit := match value with
  | none => fail "TypeError" "__type_params__ must be set to a tuple"
  | some v => if N.isTuple v = false then fail "TypeError" "__type_params__ must be set to a tuple" else store_ N f fun F => { F with typeparams := some v }
/-- _Py_set_function_type_params() -/
def setFunctionTypeParams_ (N : FnEnv O E S) (f t : O) : L E S O := do
  let _ ← store_ N f fun F => { F with typeparams := some t }
  return f
/-- func_repr() -/
def repr_ (N : FnEnv O E S) (f : O) : L E S String := withS fun s => return s!"<function {N.strText (N.fields f s).qualname} at {N.address f}>"
/-- func_new_impl(): the code is a code object and globals a dict, which the code of Argument Clinic checks, and an argument that is left out is None. -/
def newImpl_ (N : FnEnv O E S) [DecidableEq O] (code globals : O) (name defaults closure kwdefaults : Option O) : L E S O := do
  let name := name.getD N.none
  let defaults := defaults.getD N.none
  let closure := closure.getD N.none
  let kwdefaults := kwdefaults.getD N.none
  if name ≠ N.none ∧ N.isStr name = false then fail "TypeError" "arg 3 (name) must be None or string" else
  if defaults ≠ N.none ∧ N.isTuple defaults = false then fail "TypeError" "arg 4 (defaults) must be None or tuple" else
  if N.isTuple closure = false ∧ N.nfree code ≠ 0 ∧ closure = N.none then fail "TypeError" "arg 5 (closure) must be tuple" else
  if N.isTuple closure = false ∧ closure ≠ N.none then fail "TypeError" "arg 5 (closure) must be None or tuple" else
  if kwdefaults ≠ N.none ∧ N.isDict kwdefaults = false then fail "TypeError" "arg 6 (kwdefaults) must be None or dict" else
  let cells := if closure = N.none then [] else N.items closure
  if N.nfree code ≠ cells.length then fail "ValueError" s!"{N.strText (N.codeName code)} requires closure of length {N.nfree code}, not {cells.length}" else do
  let _ ← cells_ N cells
  let _ ← op (N.audit "function.__new__" code none none)
  let f ← new_ N code globals
  let _ ← store_ N f fun F => { F with
    name := if name = N.none then F.name else name
    defaults := if defaults = N.none then F.defaults else some defaults
    closure := if closure = N.none then F.closure else some closure
    kwdefaults := if kwdefaults = N.none then F.kwdefaults else some kwdefaults }
  return f
/-- _PyFunction_VerifyStateless() -/
def verifyStateless_ (N : FnEnv O E S) (f : O) : L E S Unit := withS fun s =>
  let F := N.fields f s
  if N.isDict F.globals = false then do let r ← op (N.repr F.globals); fail "TypeError" s!"unsupported globals {r}" else
  if N.isDict F.builtins = false then do let r ← op (N.repr F.builtins); fail "TypeError" s!"unsupported builtins {r}" else
  if (F.defaults.elim 0 fun t => (N.items t).length) > 0 then fail "ValueError" "defaults not supported" else
  if (F.kwdefaults.elim 0 fun d => N.dictLen d s) > 0 then fail "ValueError" "keyword defaults not supported" else
  if (F.closure.elim 0 fun t => (N.items t).length) > 0 then fail "ValueError" "closures not supported" else
  op (N.codeStateless F.code F.globals F.builtins)

/-! ### The laws -/
/-- Each watcher of the list is called with the event, the function and the new value, before anything of the function changes; an exception of one goes to sys.unraisablehook() with a text, and the next one is called. Then K. -/
def EachAt (N : FnEnv O E S) (ev : Event) (f : O) (new : Option O) : List Nat → S → Res E S β → (S → Prop) → Prop
  | [], s, _, K => K s
  | i :: r, s, y, K => Opt (N.watcher i s) (y = (.error (.new "SystemError" "NOT REACHED"), s)) fun cb =>
    Try (N.watch cb ev f new s) (fun e s => EachAt N ev f new r (N.unraisable e s!"Exception ignored in {nameOf ev} watcher callback for function {N.strText (N.fields f s).qualname} at {N.address f}" s) y K) fun _ s => EachAt N ev f new r s y K
/-- The watchers that are there when the event comes, from 0 to 7 -/
def SeenAt (N : FnEnv O E S) (ev : Event) (f : O) (new : Option O) (s : S) (y : Res E S β) (K : S → Prop) : Prop := EachAt N ev f new ((List.range 8).filter fun i => (N.active s).testBit i) s y K
/-- d[k0] = v0, d[k1] = v1 and so on; then K. -/
def FillAt (N : FnEnv O E S) (d : O) : List O → S → Res E S β → (S → Prop) → Prop
  | k :: v :: r, s, y, K => Ask (N.dictSet d k v s) y fun _ s => FillAt N d r s y K
  | _, s, _, K => K s
/-- The dict of annotations: the stored one; one made of a tuple of names and annotations; or the answer of `__annotate__(1)`; the last two are stored. None without any. -/
def DictAt (N : FnEnv O E S) (f : O) (s : S) (y : Res E S O) : Prop :=
  Opt (N.fields f s).annotations
    (Opt (N.fields f s).annotate (y = (.ok N.none, s)) fun a => (N.callable a = false → y = (.ok N.none, s)) ∧ (¬N.callable a = false → Ask (N.call a [N.one] s) y fun d s =>
      (N.isDict d = false → y = (.error (.new "TypeError" s!"__annotate__() must return a dict, not {N.fullName d s}"), s)) ∧ (¬N.isDict d = false → y = (.ok d, N.put f { N.fields f s with annotations := some d } s))))
    fun t => (N.isTupleExact t = true → FillAt N (N.newDict s).1 (N.items t) (N.newDict s).2 y fun s' => y = (.ok (N.newDict s).1, N.put f { N.fields f s' with annotations := some (N.newDict s).1 } s')) ∧ (¬N.isTupleExact t = true → y = (.ok t, s))
/-- What is stored can be read, and a new dict is no tuple. -/
structure Sound (N : FnEnv O E S) : Prop where
  read : ∀ f F s, N.fields f (N.put f F s) = F
  fresh : ∀ s, N.isTupleExact (N.newDict s).1 = false
/-- Without annotations and without an `__annotate__` that can be called, a new empty dict, which is stored; else as DictAt. -/
def AnnotationsAt (N : FnEnv O E S) (f : O) (s : S) (y : Res E S O) : Prop :=
  ((N.fields f s).annotations = none ∧ ((N.fields f s).annotate.elim false N.callable) = false → y = (.ok (N.newDict s).1, N.put f { N.fields f (N.newDict s).2 with annotations := some (N.newDict s).1 } (N.newDict s).2)) ∧
  (¬((N.fields f s).annotations = none ∧ ((N.fields f s).annotate.elim false N.callable) = false) → DictAt N f s y)
def CodeAt (N : FnEnv O E S) (f : O) (value : Option O) (s : S) (y : Res E S Unit) : Prop :=
  Opt value (y = (.error (.new "TypeError" "__code__ must be set to a code object"), s)) fun c => (N.isCode c = false → y = (.error (.new "TypeError" "__code__ must be set to a code object"), s)) ∧ (¬N.isCode c = false →
    Ask (N.audit "object.__setattr__" f (some "__code__") (some c) s) y fun _ s => ∀ n, n = ((N.fields f s).closure.elim 0 fun t => (N.items t).length) →
      (n ≠ N.nfree c → y = (.error (.new "ValueError" s!"{N.strText (N.fields f s).name}() requires a code object with {n} free vars, not {N.nfree c}"), s)) ∧ (¬n ≠ N.nfree c →
        (N.flags (N.fields f s).code &&& kindMask ≠ N.flags c &&& kindMask → Ask (N.warn "DeprecationWarning" "Assigning a code object of non-matching type is deprecated (e.g., from a generator to a plain function)" s) y fun _ s =>
          SeenAt N .modifyCode f (some c) s y fun s => y = (.ok (), N.put f { N.fields f s with code := c } s)) ∧
        (¬N.flags (N.fields f s).code &&& kindMask ≠ N.flags c &&& kindMask → SeenAt N .modifyCode f (some c) s y fun s => y = (.ok (), N.put f { N.fields f s with code := c } s))))
/-- A new function with these fields, which the watchers see; then K. -/
def MadeFn (N : FnEnv O E S) (F : FFields O) (s : S) (y : Res E S β) (K : O → S → Prop) : Prop := SeenAt N .create (N.alloc F s).1 none (N.alloc F s).2 y (K (N.alloc F s).1)
/-- The doc of a code object: its first constant, when the flag CO_HAS_DOCSTRING is set and it is a str -/
def DocIs (N : FnEnv O E S) (code doc : O) : Prop := (N.flags code &&& 0x4000000 ≠ 0 ∧ ∃ d, N.firstConst code = some d ∧ N.isStr d = true ∧ doc = d) ∨ (¬(N.flags code &&& 0x4000000 ≠ 0 ∧ ∃ d, N.firstConst code = some d ∧ N.isStr d = true) ∧ doc = N.none)
def FreshAt (N : FnEnv O E S) (code globals : O) (qualname : Option O) (s : S) (y : Res E S β) (K : O → S → Prop) : Prop :=
  ∀ doc, DocIs N code doc → Ask (N.moduleName globals s) y fun module s => Ask (N.loadBuiltins globals s) y fun builtins s =>
    MadeFn N ⟨globals, builtins, code, N.codeName code, qualname.getD (N.codeQualname code), N.standard, none, none, none, some doc, module, none, none, none⟩ s y K
def NewAt (N : FnEnv O E S) (code globals name defaults closure kwdefaults : O) (s : S) (y : Res E S O) : Prop :=
  (name ≠ N.none ∧ N.isStr name = false → y = (.error (.new "TypeError" "arg 3 (name) must be None or string"), s)) ∧ (¬(name ≠ N.none ∧ N.isStr name = false) →
  (defaults ≠ N.none ∧ N.isTuple defaults = false → y = (.error (.new "TypeError" "arg 4 (defaults) must be None or tuple"), s)) ∧ (¬(defaults ≠ N.none ∧ N.isTuple defaults = false) →
  (N.isTuple closure = false ∧ N.nfree code ≠ 0 ∧ closure = N.none → y = (.error (.new "TypeError" "arg 5 (closure) must be tuple"), s)) ∧ (¬(N.isTuple closure = false ∧ N.nfree code ≠ 0 ∧ closure = N.none) →
  (N.isTuple closure = false ∧ closure ≠ N.none → y = (.error (.new "TypeError" "arg 5 (closure) must be None or tuple"), s)) ∧ (¬(N.isTuple closure = false ∧ closure ≠ N.none) →
  (kwdefaults ≠ N.none ∧ N.isDict kwdefaults = false → y = (.error (.new "TypeError" "arg 6 (kwdefaults) must be None or dict"), s)) ∧ (¬(kwdefaults ≠ N.none ∧ N.isDict kwdefaults = false) →
  ∀ cells, (closure = N.none → cells = []) → (closure ≠ N.none → cells = N.items closure) →
    (N.nfree code ≠ cells.length → y = (.error (.new "ValueError" s!"{N.strText (N.codeName code)} requires closure of length {N.nfree code}, not {cells.length}"), s)) ∧ (¬N.nfree code ≠ cells.length →
      Opt (cells.find? fun o => N.isCell o == false)
        (Ask (N.audit "function.__new__" code none none s) y fun _ s => FreshAt N code globals none s y fun f s => ∀ F, F = N.fields f s → ∀ G : FFields O,
          (name = N.none → G.name = F.name) → (name ≠ N.none → G.name = name) → (defaults = N.none → G.defaults = F.defaults) → (defaults ≠ N.none → G.defaults = some defaults) →
          (closure = N.none → G.closure = F.closure) → (closure ≠ N.none → G.closure = some closure) → (kwdefaults = N.none → G.kwdefaults = F.kwdefaults) → (kwdefaults ≠ N.none → G.kwdefaults = some kwdefaults) →
          { G with name := F.name, defaults := F.defaults, closure := F.closure, kwdefaults := F.kwdefaults } = F → y = (.ok f, N.put f G s))
        fun o => y = (.error (.new "TypeError" s!"arg 5 (closure) expected cell, found {N.typeName o s}"), s)))))))
def StatelessAt (N : FnEnv O E S) (f : O) (s : S) (y : Res E S Unit) : Prop :=
  (N.isDict (N.fields f s).globals = false → Ask (N.repr (N.fields f s).globals s) y fun r s => y = (.error (.new "TypeError" s!"unsupported globals {r}"), s)) ∧ (¬N.isDict (N.fields f s).globals = false →
  (N.isDict (N.fields f s).builtins = false → Ask (N.repr (N.fields f s).builtins s) y fun r s => y = (.error (.new "TypeError" s!"unsupported builtins {r}"), s)) ∧ (¬N.isDict (N.fields f s).builtins = false →
  (((N.fields f s).defaults.elim 0 fun t => (N.items t).length) > 0 → y = (.error (.new "ValueError" "defaults not supported"), s)) ∧ (¬((N.fields f s).defaults.elim 0 fun t => (N.items t).length) > 0 →
  (((N.fields f s).kwdefaults.elim 0 fun d => N.dictLen d s) > 0 → y = (.error (.new "ValueError" "keyword defaults not supported"), s)) ∧ (¬((N.fields f s).kwdefaults.elim 0 fun d => N.dictLen d s) > 0 →
  (((N.fields f s).closure.elim 0 fun t => (N.items t).length) > 0 → y = (.error (.new "ValueError" "closures not supported"), s)) ∧ (¬((N.fields f s).closure.elim 0 fun t => (N.items t).length) > 0 →
    Out (N.codeStateless (N.fields f s).code (N.fields f s).globals (N.fields f s).builtins s) y id)))))

/-! ### Proofs of the parts -/
theorem gives_store {N : FnEnv O E S} {f : O} {upd : FFields O → FFields O} {F : FFields O} {s y} (e : F = upd (N.fields f s)) : y = (.ok (), N.put f F s) ↔ Gives (store_ N f upd) s y := by rw [e]; exact make_last (f := fun s => ((), N.put f (upd (N.fields f s)) s))
theorem store_then {N : FnEnv O E S} {f : O} {upd : FFields O → FFields O} {k : Unit → L E S β} {A : Prop} {F : FFields O} {s y} (h : A ↔ Gives (k ()) (N.put f F s) y) (e : F = upd (N.fields f s)) : A ↔ Gives (store_ N f upd >>= k) s y := by
  rw [e] at h; exact h.trans (gives_of_run (r := (.ok (), N.put f (upd (N.fields f s)) s)) fun _ => rfl).symm
theorem read_iff {g : S → α} {v : α} {s : S} {y : Res E S α} (e : v = g s) : y = (.ok v, s) ↔ Gives (withS fun s => pure (g s)) s y := by rw [e]; exact gives_pure
theorem failS_iff {c t} {g : S → String} {s : S} {y : Res E S α} (e : t = g s) : y = (.error (.new c t), s) ↔ Gives (withS fun s => fail c (g s)) s y := by rw [e]; exact gives_fail
theorem bad_iff {N : FnEnv O E S} {n : Nat} {s : S} {y : Res E S α} : y = (.error (.new "SystemError" s!"{N.file}:{n}: bad argument to internal function"), s) ↔ Gives (badCall_ N n) s y := gives_fail
macro "stored" : tactic => `(tactic| (refine store_then ?_ rfl; exact gives_pure))
theorem one_iff {N : FnEnv O E S} {ev f new i} {r : List Nat} {k : Unit → L E S β} {K : S → Prop} {s y} (h : ∀ s, EachAt N ev f new r s y K ↔ Gives (k ()) s y) : EachAt N ev f new (i :: r) s y K ↔ Gives (watchOne_ N ev f new i >>= k) s y := by
  unfold EachAt watchOne_
  refine Iff.trans ?_ (show Gives ((match N.watcher i s with
    | none => fail "SystemError" "NOT REACHED"
    | some cb => do
      match ← try_ (N.watch cb ev f new) with
      | .ok _ => return ()
      | .error e => make fun s => ((), N.unraisable e s!"Exception ignored in {nameOf ev} watcher callback for function {N.strText (N.fields f s).qualname} at {N.address f}" s) : L E S Unit) >>= k) s y ↔ _ from Iff.rfl)
  cases N.watcher i s with
  | none => exact Iff.trans ⟨fun l => l.1 rfl, fun l => ⟨fun _ => l, nofun⟩⟩ fail_bind
  | some cb =>
    refine Iff.trans ⟨fun l => l.2 cb rfl, fun l => ⟨nofun, fun _ e => by cases e; exact l⟩⟩ ?_
    rw [bind_bind]
    exact try_iff (fun e s => (h _).trans (gives_of_run (m := make fun s => ((), N.unraisable e s!"Exception ignored in {nameOf ev} watcher callback for function {N.strText (N.fields f s).qualname} at {N.address f}" s)) (s := s) (k := k) (r := (.ok (), _)) fun _ => rfl).symm) fun _ s => (h s).trans pure_bind_iff.symm
theorem go_iff {N : FnEnv O E S} {ev f new} {k : Unit → L E S β} {K : S → Prop} {y} (h : ∀ s, K s ↔ Gives (k ()) s y) : ∀ (n bits i : Nat) (s : S),
    EachAt N ev f new (((List.range n).filter fun j => bits.testBit j).map (· + i)) s y K ↔ Gives (notifyGo N ev f new n bits i >>= k) s y
  | 0, _, _, s => (h s).trans pure_bind_iff.symm
  | n + 1, bits, i, s => by
    unfold notifyGo
    by_cases hb : bits = 0
    · subst hb
      have e : ((List.range (n + 1)).filter fun j => (0 : Nat).testBit j) = [] := by simp
      rw [e, ite_eq_left rfl]; exact (h s).trans pure_bind_iff.symm
    · rw [ite_eq_right hb, bind_bind]
      have e : (((List.range (n + 1)).filter fun j => bits.testBit j).map (· + i)) = (if bits % 2 = 1 then [i] else []) ++ (((List.range n).filter fun j => (bits / 2).testBit j).map (· + (i + 1))) := by
        rw [List.range_succ_eq_map, List.filter_cons, List.filter_map, Nat.testBit_zero]
        have q : ((fun j => bits.testBit j) ∘ Nat.succ) = fun j => (bits / 2).testBit j := by funext j; simp [Nat.testBit_succ]
        rw [q]
        by_cases h1 : bits % 2 = 1 <;> simp [h1, Function.comp_def, Nat.add_assoc, Nat.add_comm 1 i]
      rw [e]
      by_cases h1 : bits % 2 = 1
      · rw [ite_eq_left h1, ite_eq_left h1]; exact one_iff fun s => go_iff h n (bits / 2) (i + 1) s
      · rw [ite_eq_right h1, ite_eq_right h1]; exact (go_iff h n (bits / 2) (i + 1) s).trans pure_bind_iff.symm
theorem notify_iff {N : FnEnv O E S} {ev f new} {k : Unit → L E S β} {K : S → Prop} {s y} (h : ∀ s, K s ↔ Gives (k ()) s y) : SeenAt N ev f new s y K ↔ Gives (notify_ N ev f new >>= k) s y := by
  have g := go_iff (N := N) (ev := ev) (f := f) (new := new) h 8 (N.active s) 0 s
  simp only [Nat.add_zero, List.map_id'] at g
  exact g
theorem seen_iff {N : FnEnv O E S} {ev f new} {k : Unit → L E S β} {K : S → Prop} {s y} (h : ∀ s, K s ↔ Gives (k ()) s y) : SeenAt N ev f new s y K ↔ Gives (handle_ N ev f new >>= k) s y := by
  refine Iff.trans ?_ (show Gives ((if N.active s ≠ 0 then notify_ N ev f new else return () : L E S Unit) >>= k) s y ↔ _ from Iff.rfl)
  by_cases ha : N.active s = 0
  · rw [ite_eq_right (by simp [ha])]; unfold SeenAt; rw [ha]
    have e : ((List.range 8).filter fun i => (0 : Nat).testBit i) = [] := by simp
    rw [e]; exact ((h s).trans pure_bind_iff.symm)
  · rw [ite_eq_left ha]; exact notify_iff h
theorem fill_iff {N : FnEnv O E S} {d : O} {k : Unit → L E S β} {K : S → Prop} {y} (h : ∀ s, K s ↔ Gives (k ()) s y) : ∀ l s, FillAt N d l s y K ↔ Gives (fill_ N d l >>= k) s y
  | [], s => (h s).trans pure_bind_iff.symm
  | [_], s => (h s).trans pure_bind_iff.symm
  | a :: b :: r, s => by unfold FillAt fill_; rw [bind_bind]; exact ask_iff fun _ s => fill_iff h r s
theorem cells_iff {N : FnEnv O E S} {k : Unit → L E S β} {A : Prop} {s y} (h : A ↔ Gives (k ()) s y) : ∀ l : List O,
    Opt (l.find? fun o => N.isCell o == false) A (fun o => y = (.error (.new "TypeError" s!"arg 5 (closure) expected cell, found {N.typeName o s}"), s)) ↔ Gives (cells_ N l >>= k) s y
  | [] => Iff.trans ⟨fun l => l.1 rfl, fun l => ⟨fun _ => l, nofun⟩⟩ (h.trans pure_bind_iff.symm)
  | o :: r => by
    unfold cells_
    by_cases c : N.isCell o = false
    · rw [ite_eq_left c, List.find?_cons_of_pos (by simp [c])]
      exact Iff.trans ⟨fun l => l.2 o rfl, fun l => ⟨nofun, fun _ e => by cases e; exact l⟩⟩ (fail_bind (k := k))
    · rw [ite_eq_right c, List.find?_cons_of_neg (by simp [c])]; exact cells_iff h r
theorem dict_iff {N : FnEnv O E S} {f : O} {s y} : DictAt N f s y ↔ Gives (annotationDict_ N f) s y := by
  unfold DictAt annotationDict_; rw [withS_iff]
  refine opt_iff (opt_iff gives_pure fun a => if_iff gives_pure (ask_iff fun d s => if_iff gives_fail (by stored))) fun t => if_iff ?_ gives_pure
  refine Iff.trans ?_ (gives_of_run (m := make N.newDict) (s := s) (r := (.ok (N.newDict s).1, (N.newDict s).2)) fun _ => rfl).symm
  exact fill_iff (fun s' => by stored) _ _
theorem annotations_iff {N : FnEnv O E S} {f : O} {s y} (h : Sound N) : AnnotationsAt N f s y ↔ Gives (fgetAnnotations_ N f) s y := by
  unfold AnnotationsAt fgetAnnotations_
  refine Iff.trans ?_ (show Gives ((if (N.fields f s).annotations = none ∧ ((N.fields f s).annotate.elim false N.callable) = false then do
      let d ← make N.newDict
      store_ N f fun F => { F with annotations := some d }
    else return () : L E S Unit) >>= fun _ => annotationDict_ N f) s y ↔ _ from Iff.rfl)
  rw [ite_bind]
  refine if_iff ?_ (dict_iff.trans pure_bind_iff.symm)
  rw [bind_bind]
  refine Iff.trans ?_ (gives_of_run (m := make N.newDict) (s := s) (r := (.ok (N.newDict s).1, (N.newDict s).2)) fun _ => rfl).symm
  refine store_then (Iff.trans ?_ dict_iff) (by rfl)
  unfold DictAt; rw [h.read]
  exact ⟨fun l => ⟨nofun, fun t e => by cases e; exact ⟨fun q => (by rw [h.fresh] at q; cases q), fun _ => l⟩⟩, fun l => (l.2 _ rfl).2 (by simp [h.fresh])⟩
theorem code_iff {N : FnEnv O E S} {f : O} {value : Option O} {s y} : CodeAt N f value s y ↔ Gives (fsetCode_ N f value) s y := by
  unfold CodeAt fsetCode_
  refine opt_iff gives_fail fun c => if_iff gives_fail (ask_iff fun _ s => ?_)
  rw [withS_iff]
  have e : ((N.fields f s).closure.elim 0 fun t => (N.items t).length) = (match (N.fields f s).closure with | none => 0 | some t => (N.items t).length) := by cases (N.fields f s).closure <;> rfl
  refine Iff.trans ⟨fun l => l _ e.symm, fun l n q => by rw [q, e]; exact l⟩ (if_iff gives_fail ?_)
  rw [ite_bind]
  exact if_iff (ask_iff fun _ _ => seen_iff fun _ => gives_store (by rfl)) ((seen_iff fun _ => gives_store (by rfl)).trans pure_bind_iff.symm)
theorem find_first {p : Nat → Bool} : ∀ {n : Nat}, (∀ i, (List.range n).find? p = some i ↔ i < n ∧ p i = true ∧ ∀ j, j < i → p j = false) ∧ ((List.range n).find? p = none ↔ ∀ i, i < n → p i = false) := by
  intro n
  refine ⟨fun i => ?_, by simp [List.find?_eq_none]⟩
  rw [List.find?_range_eq_some]; simp [and_comm, and_assoc, and_left_comm]
theorem add_iff {N : FnEnv O E S} {f : O} {s y} : ((∀ i, i < 8 → N.watcher i s = none → (∀ j, j < i → N.watcher j s ≠ none) → y = (.ok i, N.setActive (N.active s ||| 1 <<< i) (N.setWatcher i (some f) s))) ∧
    ((∀ i, i < 8 → N.watcher i s ≠ none) → y = (.error (.new "RuntimeError" "no more func watcher IDs available"), s))) ↔ Gives (addWatcher_ N f) s y := by
  unfold addWatcher_; rw [withS_iff]
  have hf := find_first (p := fun i => (N.watcher i s).isNone) (n := 8)
  have hn : ∀ o : Option O, o.isNone = false ↔ o ≠ none := fun o => by cases o <;> simp
  cases h : (List.range 8).find? (fun i => (N.watcher i s).isNone) with
  | none =>
    have q := hf.2.1 h
    exact Iff.trans ⟨fun l => l.2 fun i hi => (hn _).1 (q i hi), fun l => ⟨fun i hi e => (by have := q i hi; rw [e] at this; cases this), fun _ => l⟩⟩ gives_fail
  | some i =>
    obtain ⟨h1, h2, h3⟩ := (hf.1 i).1 h
    have h2 : N.watcher i s = none := by simpa using h2
    refine Iff.trans ⟨fun l => l.1 i h1 h2 fun j hj => (hn _).1 (h3 j hj), fun l => ⟨fun i' h1' h2' h3' => ?_, fun q => absurd h2 (q i h1)⟩⟩ (make_last (f := fun s => (i, N.setActive (N.active s ||| 1 <<< i) (N.setWatcher i (some f) s))))
    have : i' = i := by
      rcases Nat.lt_trichotomy i i' with q | q | q
      · exact absurd h2 (h3' i q)
      · exact q.symm
      · exact absurd h2' ((hn _).1 (h3 i' q))
    subst this; exact l
theorem madeFn_iff {N : FnEnv O E S} {F : FFields O} {k : O → L E S β} {K : O → S → Prop} {s y} (h : ∀ f s, K f s ↔ Gives (k f) s y) :
    MadeFn N F s y K ↔ Gives (do let f ← make (N.alloc F); let _ ← handle_ N .create f none; k f) s y := by
  refine Iff.trans ?_ (gives_of_run (m := make (N.alloc F)) (s := s) (r := (.ok (N.alloc F s).1, (N.alloc F s).2)) fun _ => rfl).symm
  exact seen_iff fun s => h _ s
theorem doc_iff {N : FnEnv O E S} {code doc : O} : DocIs N code doc ↔ doc = (if N.flags code &&& 0x4000000 ≠ 0 then (match N.firstConst code with | some d => if N.isStr d = true then d else N.none | none => N.none) else N.none) := by
  unfold DocIs
  by_cases h : N.flags code &&& 0x4000000 = 0
  · simp [h]
  · cases N.firstConst code with
    | none => simp [h]
    | some d => by_cases h1 : N.isStr d = true <;> simp [h, h1]
theorem fresh_iff {N : FnEnv O E S} {code globals : O} {qualname : Option O} {k : O → L E S β} {K : O → S → Prop} {s y} (h : ∀ f s, K f s ↔ Gives (k f) s y) : FreshAt N code globals qualname s y K ↔ Gives (newWithQualName_ N code globals qualname >>= k) s y := by
  unfold FreshAt newWithQualName_
  refine Iff.trans ⟨fun l => l _ (doc_iff.2 rfl), fun l doc e => by rw [doc_iff.1 e]; exact l⟩ ?_
  dsimp only
  rw [bind_bind]; refine ask_iff fun _ _ => ?_
  rw [bind_bind]; refine ask_iff fun _ _ => ?_
  rw [bind_bind]
  refine (madeFn_iff h).trans (tail_iff fun f s => ?_)
  rw [bind_bind]; exact tail_iff fun _ _ => pure_bind_iff.symm
theorem newImpl_iff [DecidableEq O] {N : FnEnv O E S} {code globals : O} {n1 n2 n3 n4 : Option O} {s y} : NewAt N code globals (n1.getD N.none) (n2.getD N.none) (n3.getD N.none) (n4.getD N.none) s y ↔ Gives (newImpl_ N code globals n1 n2 n3 n4) s y := by
  unfold NewAt newImpl_; dsimp only
  generalize n1.getD N.none = name
  generalize n2.getD N.none = defaults
  generalize n3.getD N.none = closure
  generalize n4.getD N.none = kwdefaults
  refine if_iff gives_fail (if_iff gives_fail (if_iff gives_fail (if_iff gives_fail (if_iff gives_fail ?_))))
  refine Iff.trans ⟨fun l => l (if closure = N.none then [] else N.items closure) (fun e => ite_eq_left e) fun e => ite_eq_right e, fun l cells h1 h2 => ?_⟩ (if_iff gives_fail (cells_iff (ask_iff fun _ s => ?_) _))
  · have e : cells = if closure = N.none then [] else N.items closure := by by_cases h : closure = N.none <;> simp [h, h1, h2]
    rw [e]; exact l
  · refine fresh_iff fun f s => ?_
    refine Iff.trans ?_ (store_then (F := { N.fields f s with name := _, defaults := _, closure := _, kwdefaults := _ }) gives_pure (by rfl))
    constructor
    · intro l
      exact l _ rfl _ (fun h => by simp [h]) (fun h => by simp [h]) (fun h => by simp [h]) (fun h => by simp [h]) (fun h => by simp [h]) (fun h => by simp [h]) (fun h => by simp [h]) (fun h => by simp [h]) rfl
    · intro l F e G a1 a2 b1 b2 c1 c2 d1 d2 q
      rw [l]; subst e; congr 2
      cases G; rw [← q]
      by_cases hn : name = N.none <;> by_cases hd : defaults = N.none <;> by_cases hc : closure = N.none <;> by_cases hk : kwdefaults = N.none <;> simp_all
theorem stateless_iff {N : FnEnv O E S} {f : O} {s y} : StatelessAt N f s y ↔ Gives (verifyStateless_ N f) s y := by
  unfold StatelessAt verifyStateless_; rw [withS_iff]
  exact if_iff (ask_iff fun _ _ => gives_fail) (if_iff (ask_iff fun _ _ => gives_fail) (if_iff gives_fail (if_iff gives_fail (if_iff gives_fail out_one))))

/-! ### The law of the module: one conjunct for each function -/
structure FnFns where
  eventName : ∀ {O E S}, FnEnv O E S → Event → L E S String
  notify : ∀ {O E S}, FnEnv O E S → Event → O → Option O → L E S Unit
  handle : ∀ {O E S}, FnEnv O E S → Event → O → Option O → L E S Unit
  addWatcher : ∀ {O E S}, FnEnv O E S → O → L E S Nat
  clearWatcher : ∀ {O E S}, FnEnv O E S → Int → L E S Unit
  fromConstructor : ∀ {O E S}, FnEnv O E S → Constr O → L E S O
  newWithQualName : ∀ {O E S}, FnEnv O E S → O → O → Option O → L E S O
  new : ∀ {O E S}, FnEnv O E S → O → O → L E S O
  getCode : ∀ {O E S}, FnEnv O E S → O → L E S (Option O)
  getGlobals : ∀ {O E S}, FnEnv O E S → O → L E S (Option O)
  getModule : ∀ {O E S}, FnEnv O E S → O → L E S (Option O)
  getDefaults : ∀ {O E S}, FnEnv O E S → O → L E S (Option O)
  getKwDefaults : ∀ {O E S}, FnEnv O E S → O → L E S (Option O)
  getClosure : ∀ {O E S}, FnEnv O E S → O → L E S (Option O)
  setDefaults : ∀ {O E S}, FnEnv O E S → [DecidableEq O] → O → Option O → L E S Unit
  setKwDefaults : ∀ {O E S}, FnEnv O E S → [DecidableEq O] → O → Option O → L E S Unit
  setClosure : ∀ {O E S}, FnEnv O E S → [DecidableEq O] → O → O → L E S Unit
  setVectorcall : ∀ {O E S}, FnEnv O E S → O → O → L E S Unit
  annotationDict : ∀ {O E S}, FnEnv O E S → O → L E S O
  getAnnotations : ∀ {O E S}, FnEnv O E S → O → L E S O
  setAnnotations : ∀ {O E S}, FnEnv O E S → [DecidableEq O] → O → Option O → L E S Unit
  fgetCode : ∀ {O E S}, FnEnv O E S → O → L E S O
  fsetCode : ∀ {O E S}, FnEnv O E S → O → Option O → L E S Unit
  fgetName : ∀ {O E S}, FnEnv O E S → O → L E S O
  fsetName : ∀ {O E S}, FnEnv O E S → O → Option O → L E S Unit
  fgetQualname : ∀ {O E S}, FnEnv O E S → O → L E S O
  fsetQualname : ∀ {O E S}, FnEnv O E S → O → Option O → L E S Unit
  fgetDoc : ∀ {O E S}, FnEnv O E S → O → L E S O
  fsetDoc : ∀ {O E S}, FnEnv O E S → O → Option O → L E S Unit
  fgetModule : ∀ {O E S}, FnEnv O E S → O → L E S O
  fsetModule : ∀ {O E S}, FnEnv O E S → O → Option O → L E S Unit
  fgetDefaults : ∀ {O E S}, FnEnv O E S → O → L E S O
  fsetDefaults : ∀ {O E S}, FnEnv O E S → [DecidableEq O] → O → Option O → L E S Unit
  fgetKwdefaults : ∀ {O E S}, FnEnv O E S → O → L E S O
  fsetKwdefaults : ∀ {O E S}, FnEnv O E S → [DecidableEq O] → O → Option O → L E S Unit
  getAnnotate : ∀ {O E S}, FnEnv O E S → O → L E S O
  setAnnotate : ∀ {O E S}, FnEnv O E S → [DecidableEq O] → O → Option O → L E S Unit
  fgetAnnotations : ∀ {O E S}, FnEnv O E S → O → L E S O
  fsetAnnotations : ∀ {O E S}, FnEnv O E S → [DecidableEq O] → O → Option O → L E S Unit
  getTypeParams : ∀ {O E S}, FnEnv O E S → O → L E S O
  setTypeParams : ∀ {O E S}, FnEnv O E S → O → Option O → L E S Unit
  setFunctionTypeParams : ∀ {O E S}, FnEnv O E S → O → O → L E S O
  repr : ∀ {O E S}, FnEnv O E S → O → L E S String
  newImpl : ∀ {O E S}, FnEnv O E S → [DecidableEq O] → O → O → Option O → Option O → Option O → Option O → L E S O
  verifyStateless : ∀ {O E S}, FnEnv O E S → O → L E S Unit
def fnFns : FnFns := ⟨eventName_, notify_, handle_, addWatcher_, clearWatcher_, fromConstructor_, newWithQualName_, new_, getCode_, getGlobals_, getModule_, getDefaults_, getKwDefaults_, getClosure_, setDefaults_, setKwDefaults_, setClosure_, setVectorcall_, annotationDict_, getAnnotations_, setAnnotations_, fgetCode_, fsetCode_, fgetName_, fsetName_, fgetQualname_, fsetQualname_, fgetDoc_, fsetDoc_, fgetModule_, fsetModule_, fgetDefaults_, fsetDefaults_, fgetKwdefaults_, fsetKwdefaults_, getAnnotate_, setAnnotate_, fgetAnnotations_, fsetAnnotations_, getTypeParams_, setTypeParams_, setFunctionTypeParams_, repr_, newImpl_, verifyStateless_⟩
structure FnAt (F : FnFns) {O E S : Type} [DecidableEq O] (N : FnEnv O E S) (s : S) (f a : O) (d n1 n2 n3 n4 : Option O) (ev : Event) (i : Int) (c : Constr O) : Prop where
  eventName : ∀ y, (y = (.ok ("PyFunction_EVENT_" ++ (["CREATE", "DESTROY", "MODIFY_CODE", "MODIFY_DEFAULTS", "MODIFY_KWDEFAULTS", "MODIFY_QUALNAME"][ev.number]?).getD ""), s)) ↔ Gives (F.eventName N ev) s y
  notify : ∀ y, (SeenAt N ev f d s y (fun s => y = (.ok (), s))) ↔ Gives (F.notify N ev f d) s y
  handle : ∀ y, (SeenAt N ev f d s y (fun s => y = (.ok (), s))) ↔ Gives (F.handle N ev f d) s y
  addWatcher : ∀ y, (((∀ i, i < 8 → N.watcher i s = none → (∀ j, j < i → N.watcher j s ≠ none) → y = (.ok i, N.setActive (N.active s ||| 1 <<< i) (N.setWatcher i (some f) s))) ∧
    ((∀ i, i < 8 → N.watcher i s ≠ none) → y = (.error (.new "RuntimeError" "no more func watcher IDs available"), s)))) ↔ Gives (F.addWatcher N f) s y
  clearWatcher : ∀ y, (((i < 0 ∨ i ≥ 8 → y = (.error (.new "ValueError" s!"invalid func watcher ID {i}"), s)) ∧ (¬(i < 0 ∨ i ≥ 8) → (N.watcher i.toNat s = none → y = (.error (.new "ValueError" s!"no func watcher set for ID {i}"), s)) ∧
    (¬N.watcher i.toNat s = none → y = (.ok (), N.setActive (N.active s &&& (255 - 1 <<< i.toNat)) (N.setWatcher i.toNat none s)))))) ↔ Gives (F.clearWatcher N i) s y
  fromConstructor : ∀ y, (Ask (N.moduleName c.globals s) y fun module s =>
    MadeFn N ⟨c.globals, c.builtins, c.code, c.name, c.qualname, N.standard, c.defaults, c.kwdefaults, c.closure, some N.none, module, none, none, none⟩ s y fun f s => y = (.ok f, s)) ↔ Gives (F.fromConstructor N c) s y
  newWithQualName : ∀ y, (FreshAt N f a d s y fun f s => y = (.ok f, s)) ↔ Gives (F.newWithQualName N f a d) s y
  new : ∀ y, (FreshAt N f a none s y fun f s => y = (.ok f, s)) ↔ Gives (F.new N f a) s y
  getCode : ∀ y, (((N.isFunction f = false → y = (.error (.new "SystemError" s!"{N.file}:{(385 : Nat)}: bad argument to internal function"), s)) ∧ (¬N.isFunction f = false → y = (.ok (some (N.fields f s).code), s)))) ↔ Gives (F.getCode N f) s y
  getGlobals : ∀ y, (((N.isFunction f = false → y = (.error (.new "SystemError" s!"{N.file}:{(395 : Nat)}: bad argument to internal function"), s)) ∧ (¬N.isFunction f = false → y = (.ok (some (N.fields f s).globals), s)))) ↔ Gives (F.getGlobals N f) s y
  getModule : ∀ y, (((N.isFunction f = false → y = (.error (.new "SystemError" s!"{N.file}:{(405 : Nat)}: bad argument to internal function"), s)) ∧ (¬N.isFunction f = false → y = (.ok ((N.fields f s).module), s)))) ↔ Gives (F.getModule N f) s y
  getDefaults : ∀ y, (((N.isFunction f = false → y = (.error (.new "SystemError" s!"{N.file}:{(415 : Nat)}: bad argument to internal function"), s)) ∧ (¬N.isFunction f = false → y = (.ok ((N.fields f s).defaults), s)))) ↔ Gives (F.getDefaults N f) s y
  getKwDefaults : ∀ y, (((N.isFunction f = false → y = (.error (.new "SystemError" s!"{N.file}:{(464 : Nat)}: bad argument to internal function"), s)) ∧ (¬N.isFunction f = false → y = (.ok ((N.fields f s).kwdefaults), s)))) ↔ Gives (F.getKwDefaults N f) s y
  getClosure : ∀ y, (((N.isFunction f = false → y = (.error (.new "SystemError" s!"{N.file}:{(503 : Nat)}: bad argument to internal function"), s)) ∧ (¬N.isFunction f = false → y = (.ok ((N.fields f s).closure), s)))) ↔ Gives (F.getClosure N f) s y
  setDefaults : ∀ y, (((N.isFunction f = false → y = (.error (.new "SystemError" s!"{N.file}:{(425 : Nat)}: bad argument to internal function"), s)) ∧ (¬N.isFunction f = false →
    (¬(d = some N.none ∨ given N.isTuple d = true) → y = (.error (.new "SystemError" "non-tuple default args"), s)) ∧ (¬¬(d = some N.none ∨ given N.isTuple d = true) →
      SeenAt N .modifyDefaults f (noNone N d) s y fun s => y = (.ok (), N.put f { N.fields f s with defaults := noNone N d } s))))) ↔ Gives (F.setDefaults N f d) s y
  setKwDefaults : ∀ y, (((N.isFunction f = false → y = (.error (.new "SystemError" s!"{N.file}:{(474 : Nat)}: bad argument to internal function"), s)) ∧ (¬N.isFunction f = false →
    (¬(d = some N.none ∨ given N.isDict d = true) → y = (.error (.new "SystemError" "non-dict keyword only default args"), s)) ∧ (¬¬(d = some N.none ∨ given N.isDict d = true) →
      SeenAt N .modifyKwdefaults f (noNone N d) s y fun s => y = (.ok (), N.put f { N.fields f s with kwdefaults := noNone N d } s))))) ↔ Gives (F.setKwDefaults N f d) s y
  setClosure : ∀ y, (((N.isFunction f = false → y = (.error (.new "SystemError" s!"{N.file}:{(513 : Nat)}: bad argument to internal function"), s)) ∧ (¬N.isFunction f = false → (a = N.none → y = (.ok (), N.put f { N.fields f s with closure := none } s)) ∧ (¬a = N.none →
    (N.isTuple a = true → y = (.ok (), N.put f { N.fields f s with closure := some a } s)) ∧ (¬N.isTuple a = true → y = (.error (.new "SystemError" s!"expected tuple for closure, got '{cut100 (N.typeName a s)}'"), s)))))) ↔ Gives (F.setClosure N f a) s y
  setVectorcall : ∀ y, (y = (.ok (), N.put f { N.fields f s with vectorcall := a } s)) ↔ Gives (F.setVectorcall N f a) s y
  annotationDict : ∀ y, (DictAt N f s y) ↔ Gives (F.annotationDict N f) s y
  getAnnotations : ∀ y, (((N.isFunction f = false → y = (.error (.new "SystemError" s!"{N.file}:{(589 : Nat)}: bad argument to internal function"), s)) ∧ (¬N.isFunction f = false → DictAt N f s y))) ↔ Gives (F.getAnnotations N f) s y
  setAnnotations : ∀ y, (((N.isFunction f = false → y = (.error (.new "SystemError" s!"{N.file}:{(599 : Nat)}: bad argument to internal function"), s)) ∧ (¬N.isFunction f = false →
    (¬(d = some N.none ∨ given N.isDict d = true) → y = (.error (.new "SystemError" "non-dict annotations"), s)) ∧ (¬¬(d = some N.none ∨ given N.isDict d = true) →
      y = (.ok (), N.put f { N.fields f s with annotations := noNone N d, annotate := none } s))))) ↔ Gives (F.setAnnotations N f d) s y
  fgetCode : ∀ y, (Ask (N.audit "object.__getattr__" f (some "__code__") none s) y fun _ s => y = (.ok (N.fields f s).code, s)) ↔ Gives (F.fgetCode N f) s y
  fsetCode : ∀ y, (CodeAt N f d s y) ↔ Gives (F.fsetCode N f d) s y
  fgetName : ∀ y, (y = (.ok ((N.fields f s).name), s)) ↔ Gives (F.fgetName N f) s y
  fsetName : ∀ y, (Opt d (y = (.error (.new "TypeError" "__name__ must be set to a string object"), s)) fun v => (N.isStr v = false → y = (.error (.new "TypeError" "__name__ must be set to a string object"), s)) ∧ (¬N.isStr v = false → y = (.ok (), N.put f { N.fields f s with name := v } s))) ↔ Gives (F.fsetName N f d) s y
  fgetQualname : ∀ y, (y = (.ok ((N.fields f s).qualname), s)) ↔ Gives (F.fgetQualname N f) s y
  fsetQualname : ∀ y, (Opt d (y = (.error (.new "TypeError" "__qualname__ must be set to a string object"), s)) fun v => (N.isStr v = false → y = (.error (.new "TypeError" "__qualname__ must be set to a string object"), s)) ∧ (¬N.isStr v = false → SeenAt N .modifyQualname f (some v) s y fun s => y = (.ok (), N.put f { N.fields f s with qualname := v } s))) ↔ Gives (F.fsetQualname N f d) s y
  fgetDoc : ∀ y, (y = (.ok ((N.fields f s).doc.getD N.none), s)) ↔ Gives (F.fgetDoc N f) s y
  fsetDoc : ∀ y, (y = (.ok (), N.put f { N.fields f s with doc := d } s)) ↔ Gives (F.fsetDoc N f d) s y
  fgetModule : ∀ y, (y = (.ok ((N.fields f s).module.getD N.none), s)) ↔ Gives (F.fgetModule N f) s y
  fsetModule : ∀ y, (y = (.ok (), N.put f { N.fields f s with module := d } s)) ↔ Gives (F.fsetModule N f d) s y
  fgetDefaults : ∀ y, (Ask (N.audit "object.__getattr__" f (some "__defaults__") none s) y fun _ s => y = (.ok ((N.fields f s).defaults.getD N.none), s)) ↔ Gives (F.fgetDefaults N f) s y
  fsetDefaults : ∀ y, (((¬(noNone N d = none ∨ given N.isTuple d = true) → y = (.error (.new "TypeError" "__defaults__ must be set to a tuple object"), s)) ∧ (¬¬(noNone N d = none ∨ given N.isTuple d = true) →
    Ask ((if (noNone N d).isSome = true then N.audit "object.__setattr__" f (some "__defaults__") (noNone N d) else N.audit "object.__delattr__" f (some "__defaults__") none) s) y fun _ s =>
      SeenAt N .modifyDefaults f (noNone N d) s y fun s => y = (.ok (), N.put f { N.fields f s with defaults := noNone N d } s)))) ↔ Gives (F.fsetDefaults N f d) s y
  fgetKwdefaults : ∀ y, (Ask (N.audit "object.__getattr__" f (some "__kwdefaults__") none s) y fun _ s => y = (.ok ((N.fields f s).kwdefaults.getD N.none), s)) ↔ Gives (F.fgetKwdefaults N f) s y
  fsetKwdefaults : ∀ y, (((¬(noNone N d = none ∨ given N.isDict d = true) → y = (.error (.new "TypeError" "__kwdefaults__ must be set to a dict object"), s)) ∧ (¬¬(noNone N d = none ∨ given N.isDict d = true) →
    Ask ((if (noNone N d).isSome = true then N.audit "object.__setattr__" f (some "__kwdefaults__") (noNone N d) else N.audit "object.__delattr__" f (some "__kwdefaults__") none) s) y fun _ s =>
      SeenAt N .modifyKwdefaults f (noNone N d) s y fun s => y = (.ok (), N.put f { N.fields f s with kwdefaults := noNone N d } s)))) ↔ Gives (F.fsetKwdefaults N f d) s y
  getAnnotate : ∀ y, (y = (.ok ((N.fields f s).annotate.getD N.none), s)) ↔ Gives (F.getAnnotate N f) s y
  setAnnotate : ∀ y, (Opt d (y = (.error (.new "TypeError" "__annotate__ cannot be deleted"), s)) fun v => (v = N.none → y = (.ok (), N.put f { N.fields f s with annotate := some v } s)) ∧ (¬v = N.none →
    (N.callable v = true → y = (.ok (), N.put f { N.fields f s with annotate := some v, annotations := none } s)) ∧ (¬N.callable v = true → y = (.error (.new "TypeError" "__annotate__ must be callable or None"), s)))) ↔ Gives (F.setAnnotate N f d) s y
  fgetAnnotations : Sound N → ∀ y, (AnnotationsAt N f s y) ↔ Gives (F.fgetAnnotations N f) s y
  fsetAnnotations : ∀ y, (((¬(noNone N d = none ∨ given N.isDict d = true) → y = (.error (.new "TypeError" "__annotations__ must be set to a dict object"), s)) ∧ (¬¬(noNone N d = none ∨ given N.isDict d = true) →
    y = (.ok (), N.put f { N.fields f s with annotations := noNone N d, annotate := none } s)))) ↔ Gives (F.fsetAnnotations N f d) s y
  getTypeParams : ∀ y, (y = (.ok ((N.fields f s).typeparams.getD N.emptyTuple), s)) ↔ Gives (F.getTypeParams N f) s y
  setTypeParams : ∀ y, (Opt d (y = (.error (.new "TypeError" "__type_params__ must be set to a tuple"), s)) fun v => (N.isTuple v = false → y = (.error (.new "TypeError" "__type_params__ must be set to a tuple"), s)) ∧ (¬N.isTuple v = false →
    y = (.ok (), N.put f { N.fields f s with typeparams := some v } s))) ↔ Gives (F.setTypeParams N f d) s y
  setFunctionTypeParams : ∀ y, (y = (.ok f, N.put f { N.fields f s with typeparams := some a } s)) ↔ Gives (F.setFunctionTypeParams N f a) s y
  repr : ∀ y, (y = (.ok s!"<function {N.strText (N.fields f s).qualname} at {N.address f}>", s)) ↔ Gives (F.repr N f) s y
  newImpl : ∀ y, (NewAt N f a (n1.getD N.none) (n2.getD N.none) (n3.getD N.none) (n4.getD N.none) s y) ↔ Gives (F.newImpl N f a n1 n2 n3 n4) s y
  verifyStateless : ∀ y, (StatelessAt N f s y) ↔ Gives (F.verifyStateless N f) s y
def FnLaw (F : FnFns) : Prop := ∀ (O E S : Type) [DecidableEq O] (N : FnEnv O E S) s f a d n1 n2 n3 n4 ev i c, FnAt F N s f a d n1 n2 n3 n4 ev i c
def FnLaws : Prop := FnLaw fnFns
theorem fnLaws : FnLaws := fun O E S _ N s f a d n1 n2 n3 n4 ev i c =>
  {
    eventName := fun _ => by show _ ↔ Gives (eventName_ N ev) s _; unfold eventName_; cases ev <;> exact gives_pure
    notify := fun _ => by show _ ↔ Gives (notify_ N ev f d) s _; exact (notify_iff fun _ => gives_pure).trans bind_unit.symm
    handle := fun _ => by show _ ↔ Gives (handle_ N ev f d) s _; exact (seen_iff fun _ => gives_pure).trans bind_unit.symm
    addWatcher := fun _ => by show _ ↔ Gives (addWatcher_ N f) s _; exact add_iff
    clearWatcher := fun _ => by show _ ↔ Gives (clearWatcher_ N i) s _; unfold clearWatcher_; exact if_iff gives_fail (if_iff gives_fail (make_last (f := fun s => ((), N.setActive (N.active s &&& (255 - 1 <<< i.toNat)) (N.setWatcher i.toNat none s)))))
    fromConstructor := fun _ => by show _ ↔ Gives (fromConstructor_ N c) s _; unfold fromConstructor_; exact ask_iff fun _ _ => madeFn_iff fun _ _ => gives_pure
    newWithQualName := fun _ => by show _ ↔ Gives (newWithQualName_ N f a d) s _; exact (fresh_iff (k := pure) fun _ _ => gives_pure).trans bind_unit.symm
    new := fun _ => by show _ ↔ Gives (new_ N f a) s _; unfold new_; exact (fresh_iff (k := pure) fun _ _ => gives_pure).trans bind_unit.symm
    getCode := fun _ => by show _ ↔ Gives (getCode_ N f) s _; unfold getCode_; exact if_iff bad_iff (read_iff (by rfl))
    getGlobals := fun _ => by show _ ↔ Gives (getGlobals_ N f) s _; unfold getGlobals_; exact if_iff bad_iff (read_iff (by rfl))
    getModule := fun _ => by show _ ↔ Gives (getModule_ N f) s _; unfold getModule_; exact if_iff bad_iff (read_iff (by rfl))
    getDefaults := fun _ => by show _ ↔ Gives (getDefaults_ N f) s _; unfold getDefaults_; exact if_iff bad_iff (read_iff (by rfl))
    getKwDefaults := fun _ => by show _ ↔ Gives (getKwDefaults_ N f) s _; unfold getKwDefaults_; exact if_iff bad_iff (read_iff (by rfl))
    getClosure := fun _ => by show _ ↔ Gives (getClosure_ N f) s _; unfold getClosure_; exact if_iff bad_iff (read_iff (by rfl))
    setDefaults := fun _ => by show _ ↔ Gives (setDefaults_ N f d) s _; unfold setDefaults_; exact if_iff bad_iff (if_iff gives_fail (seen_iff fun _ => (gives_store (by rfl))))
    setKwDefaults := fun _ => by show _ ↔ Gives (setKwDefaults_ N f d) s _; unfold setKwDefaults_; exact if_iff bad_iff (if_iff gives_fail (seen_iff fun _ => (gives_store (by rfl))))
    setClosure := fun _ => by show _ ↔ Gives (setClosure_ N f a) s _; unfold setClosure_; exact if_iff bad_iff (if_iff (gives_store (by rfl)) (if_iff (gives_store (by rfl)) (failS_iff (by rfl))))
    setVectorcall := fun _ => by show _ ↔ Gives (setVectorcall_ N f a) s _; unfold setVectorcall_; exact (gives_store (by rfl))
    annotationDict := fun _ => by show _ ↔ Gives (annotationDict_ N f) s _; exact dict_iff
    getAnnotations := fun _ => by show _ ↔ Gives (getAnnotations_ N f) s _; unfold getAnnotations_; exact if_iff bad_iff dict_iff
    setAnnotations := fun _ => by show _ ↔ Gives (setAnnotations_ N f d) s _; unfold setAnnotations_; exact if_iff bad_iff (if_iff gives_fail (gives_store (by rfl)))
    fgetCode := fun _ => by show _ ↔ Gives (fgetCode_ N f) s _; unfold fgetCode_; exact ask_iff fun _ _ => read_iff (by rfl)
    fsetCode := fun _ => by show _ ↔ Gives (fsetCode_ N f d) s _; exact code_iff
    fgetName := fun _ => by show _ ↔ Gives (fgetName_ N f) s _; unfold fgetName_; exact read_iff (by rfl)
    fsetName := fun _ => by show _ ↔ Gives (fsetName_ N f d) s _; unfold fsetName_; exact opt_iff gives_fail fun _ => if_iff gives_fail ((gives_store (by rfl)))
    fgetQualname := fun _ => by show _ ↔ Gives (fgetQualname_ N f) s _; unfold fgetQualname_; exact read_iff (by rfl)
    fsetQualname := fun _ => by show _ ↔ Gives (fsetQualname_ N f d) s _; unfold fsetQualname_; exact opt_iff gives_fail fun _ => if_iff gives_fail (seen_iff fun _ => (gives_store (by rfl)))
    fgetDoc := fun _ => by show _ ↔ Gives (fgetDoc_ N f) s _; unfold fgetDoc_; exact read_iff (by rfl)
    fsetDoc := fun _ => by show _ ↔ Gives (fsetDoc_ N f d) s _; unfold fsetDoc_; exact (gives_store (by rfl))
    fgetModule := fun _ => by show _ ↔ Gives (fgetModule_ N f) s _; unfold fgetModule_; exact read_iff (by rfl)
    fsetModule := fun _ => by show _ ↔ Gives (fsetModule_ N f d) s _; unfold fsetModule_; exact (gives_store (by rfl))
    fgetDefaults := fun _ => by show _ ↔ Gives (fgetDefaults_ N f) s _; unfold fgetDefaults_; exact ask_iff fun _ _ => read_iff (by rfl)
    fsetDefaults := fun _ => by show _ ↔ Gives (fsetDefaults_ N f d) s _; unfold fsetDefaults_; exact if_iff gives_fail (ask_iff fun _ _ => seen_iff fun _ => (gives_store (by rfl)))
    fgetKwdefaults := fun _ => by show _ ↔ Gives (fgetKwdefaults_ N f) s _; unfold fgetKwdefaults_; exact ask_iff fun _ _ => read_iff (by rfl)
    fsetKwdefaults := fun _ => by show _ ↔ Gives (fsetKwdefaults_ N f d) s _; unfold fsetKwdefaults_; exact if_iff gives_fail (ask_iff fun _ _ => seen_iff fun _ => (gives_store (by rfl)))
    getAnnotate := fun _ => by show _ ↔ Gives (getAnnotate_ N f) s _; unfold getAnnotate_; exact read_iff (by rfl)
    setAnnotate := fun _ => by show _ ↔ Gives (setAnnotate_ N f d) s _; unfold setAnnotate_; exact opt_iff gives_fail fun _ => if_iff (gives_store (by rfl)) (if_iff (gives_store (by rfl)) gives_fail)
    fgetAnnotations := fun h _ => by show _ ↔ Gives (fgetAnnotations_ N f) s _; exact annotations_iff h
    fsetAnnotations := fun _ => by show _ ↔ Gives (fsetAnnotations_ N f d) s _; unfold fsetAnnotations_; exact if_iff gives_fail (gives_store (by rfl))
    getTypeParams := fun _ => by show _ ↔ Gives (getTypeParams_ N f) s _; unfold getTypeParams_; exact read_iff (by rfl)
    setTypeParams := fun _ => by show _ ↔ Gives (setTypeParams_ N f d) s _; unfold setTypeParams_; exact opt_iff gives_fail fun _ => if_iff gives_fail (gives_store (by rfl))
    setFunctionTypeParams := fun _ => by show _ ↔ Gives (setFunctionTypeParams_ N f a) s _; unfold setFunctionTypeParams_; stored
    repr := fun _ => by show _ ↔ Gives (repr_ N f) s _; unfold repr_; exact read_iff (by rfl)
    newImpl := fun _ => by show _ ↔ Gives (newImpl_ N f a n1 n2 n3 n4) s _; exact newImpl_iff
    verifyStateless := fun _ => by show _ ↔ Gives (verifyStateless_ N f) s _; exact stateless_iff
  }
end PyLean.CoreLibs.Fnc.Fn

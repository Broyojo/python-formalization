import PyLean.CoreLibs.Uni.Proofs

/-! Objects/call.c, CPython 3.15.2, as it is written: the C functions that call an object -/

namespace PyLean.CoreLibs.Cll

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt
open PyLean.CoreLibs.Cvar (step)

variable {O E S α β : Type}

/-- `PyObject *const *`: a place in an array of objects -/
structure Ptr where
  arr : Nat
  off : Int
  deriving DecidableEq
def Ptr.add (p : Ptr) (i : Int) : Ptr := ⟨p.arr, p.off + i⟩
/-- What a C function gives without an exception, or with an object and an exception at once. NULL with an exception is `.error`. -/
inductive Ret (O E : Type) | val (x : O) | null | both (x : O) (e : E)
  deriving DecidableEq

structure World (O E S : Type) where
  /-- tp_name, PyTuple_Check(), PyDict_Check(), PyUnicode_Check(), Py_IS_TYPE(x, &PyModule_Type), tp_call != NULL -/
  tpName : O → S → String
  isTuple : O → S → Bool
  isDict : O → S → Bool
  isStr : O → S → Bool
  isModule : O → S → Bool
  callable : O → S → Bool
  /-- the items of a tuple, the entries of a dict, a new tuple, _PyDict_FromItems() of names and values -/
  items : O → S → List O
  itemsPtr : O → S → Ptr
  pairs : O → S → List (O × O)
  newTuple : List O → S → O × S
  fromItems : List O → List O → Op E S O
  /-- Py_TPFLAGS_HAVE_VECTORCALL, tp_vectorcall_offset > 0, and whether the pointer there is not NULL -/
  hasFlag : O → S → Bool
  hasOffset : O → S → Bool
  hasPtr : O → S → Bool
  /-- the call of that pointer with args, nargsf and kwnames; the call of tp_call with a tuple and a dict -/
  vec : O → Option Ptr → Nat → Option O → Op E S (Ret O E)
  tp : O → O → Option O → Op E S (Ret O E)
  /-- reading and writing a place, and a new array -/
  load : Ptr → S → O
  store : Ptr → O → S → S
  newArr : List O → S → Nat × S
  /-- %R, %U -/
  repr : O → Op E S String
  text : O → S → String
  /-- the exception of the first argument with the second as its cause and context (_PyErr_FormatFromCauseTstate()) -/
  withCause : Exc E → E → S → E × S
  /-- _Py_EnterRecursiveCallTstate(), true for the exception; _Py_LeaveRecursiveCallTstate() -/
  enter : String → Op E S Unit
  leave : S → S
  /-- PyModule_GetNameObject(), PyObject_GetOptionalAttr(), PyObject_GetAttrString(), PyObject_GetAttr(), _PyObject_GetAttrId() -/
  moduleName : O → Op E S O
  optAttr : O → O → Op E S (Option O)
  attrString : O → String → Op E S O
  attr : O → O → Op E S O
  attrId : O → String → Op E S O
  /-- _PyObject_GetMethodStackRef(): what self becomes (NULL, itself, or another object), and the method -/
  method : O → O → Op E S (Option O × O)
  /-- _Py_VaBuildStack() of a format that is not empty and the arguments behind it -/
  build : String → List O → Op E S (List O)
  /-- CO_OPTIMIZED of the code of a function, its globals, _PyEval_Vector() with locals -/
  optimized : O → S → Bool
  globals : O → S → O
  evalVector : O → Option O → Option Ptr → Nat → Option O → Op E S (Ret O E)

def cut (n : Nat) (s : String) : String := String.ofList (cutUtf8 n s.toList)
def OFFSET : Nat := 2 ^ 63
/-- PyVectorcall_NARGS() -/
def nargs (n : Nat) : Nat := n % OFFSET
/-- The n objects from p on -/
def read (W : World O E S) (p : Option Ptr) (n : Nat) (s : S) : List O := match p with
  | none => []
  | some p => (List.range n).map fun (i : Nat) => W.load (p.add i) s

/-- null_error() (:14-21); set is the exception that is set already, and it stays. -/
def nullError_ (set : Option E) : L E S α := match set with | none => fail "SystemError" "null argument to internal routine" | some e => throwX (.out e)
/-- The text of _Py_CheckFunctionResult(): %R of the object, or the name -/
def who_ (W : World O E S) (c : Option O) (where_ : String) : L E S String := match c with | some c => op (W.repr c) | none => return where_
/-- p, whose exception does not end what is around it -/
def attempt_ (p : L E S α) : L E S (Except (Exc E) α) := ⟨fun n s => (p.run n s).map fun r => (.ok r.1, r.2), fun {n m s y} l h => by
  cases e : p.run n s with
  | none => rw [e] at h; cases h
  | some r => rw [e] at h; rw [p.mono l e]; exact h⟩
/-- _Py_CheckFunctionResult() (:24-71) for a result; an exception goes through. -/
def check_ (W : World O E S) (c : Option O) (where_ : String) : Ret O E → L E S O
  | .val x => return x
  | .null => do let t ← who_ W c where_; fail "SystemError" s!"{t} returned NULL without setting an exception"
  | .both _ e => do
    let r ← attempt_ (who_ W c where_)
    let e' ← make (W.withCause (match r with | .ok t => .new "SystemError" s!"{t} returned a result with an exception set" | .error x => x) e)
    throwX (.out e')
/-- _Py_CheckSlotResult() (:74-95): the text with which the process ends, or `none` for the answer 1 -/
def slotResult_ (type slot : String) (success raised : Bool) : Option String :=
  if success = false then if raised = false then some s!"Slot {slot} of type {type} failed without setting an exception" else none
  else if raised = true then some s!"Slot {slot} of type {type} succeeded with an exception set" else none
/-- object_is_not_callable() (:162-196) -/
def notCallable_ (W : World O E S) (c : O) : L E S α := do
  let basic : L E S α := withS fun s => fail "TypeError" s!"'{cut 200 (W.tpName c s)}' object is not callable"
  withS fun s =>
    if W.isModule c s = true then do
      match ← try_ (W.moduleName c) with
      | .error _ => basic
      | .ok name => match ← try_ (W.optAttr c name) with
        | .ok (some a) => withS fun s => if W.callable a s = true then fail "TypeError" s!"'{cut 200 (W.tpName c s)}' object is not callable. Did you mean: '{W.text name s}.{W.text name s}(...)'?" else basic
        | _ => basic
    else basic
/-- _PyStack_AsDict() (:986-995) -/
def asDict_ (W : World O E S) (values : List O) (kwnames : O) : L E S O := withS fun s => op (W.fromItems (W.items kwnames s) values)
/-- the call of tp_call behind the test of the recursion (:233-240 and 355-363) -/
def slotCall_ (W : World O E S) (c t : O) (kw : Option O) : L E S (Ret O E) := do
  op (W.enter " while calling a Python object")
  let r ← try_ (W.tp c t kw)
  step W.leave
  match r with | .ok r => return r | .error e => throwX (.out e)
/-- _PyObject_MakeTpCall() (:199-253); keywords is NULL, a dict, or a tuple of names whose values are behind the arguments. -/
def makeTp_ (W : World O E S) (c : O) (args : Option Ptr) (n : Nat) (keywords : Option O) : L E S O := withS fun s =>
  if W.callable c s = false then notCallable_ W c
  else do
    let t ← make (W.newTuple (read W args n s))
    let kw ← (match keywords with
      | none => return none
      | some k => withS fun s =>
        if W.isDict k s = true then return some k
        else if (W.items k s).length ≠ 0 then some <$> asDict_ W (read W (args.map (·.add n)) (W.items k s).length s) k
        else return none : L E S (Option O))
    let r ← slotCall_ W c t kw
    check_ W (some c) "" r
/-- PyVectorcall_Function() (:256-260), pycore_call.h:87-105: whether the pointer is not NULL -/
def function_ (W : World O E S) (c : O) (s : S) : Bool := if W.hasFlag c s = false then false else W.hasPtr c s
/-- _PyObject_VectorcallTstate(), pycore_call.h:125-144 -/
def vectorT_ (W : World O E S) (c : O) (args : Option Ptr) (nargsf : Nat) (kwnames : Option O) : L E S O := withS fun s =>
  if function_ W c s = false then makeTp_ W c args (nargs nargsf) kwnames
  else do let r ← op (W.vec c args nargsf kwnames); check_ W (some c) "" r
/-- PyObject_CallNoArgs() (:100-107) -/
def callNoArgs_ (W : World O E S) (c : O) : L E S O := vectorT_ W c none 0 none
/-- _PyStack_UnpackDict() (:1014-1081): the new array and the tuple of the names. The place before the first argument belongs to it. -/
def unpackDict_ [Inhabited O] (W : World O E S) (args : Option Ptr) (n : Nat) (kwargs : O) : L E S (Ptr × O) := withS fun s =>
  let k := (W.pairs kwargs s).length
  if (2 ^ 63 - 1) / 8 - 1 - (k : Int) < n then fail "MemoryError" ""
  else do
    let names ← make (W.newTuple ((W.pairs kwargs s).map (·.1)))
    let a ← make (W.newArr (default :: read W args n s ++ (W.pairs kwargs s).map (·.2)))
    withS fun s' =>
      if (W.pairs kwargs s).all (fun p => W.isStr p.1 s) = false then fail "TypeError" "keywords must be strings"
      else return (⟨a, 1⟩, names)
/-- _PyObject_VectorcallDictTstate() (:110-151) -/
def vectorDictT_ [Inhabited O] (W : World O E S) (c : O) (args : Option Ptr) (nargsf : Nat) (kwargs : Option O) : L E S O := withS fun s =>
  if function_ W c s = false then makeTp_ W c args (nargs nargsf) kwargs
  else do
    let r ← (match kwargs with
      | none => op (W.vec c args nargsf none)
      | some k => withS fun s =>
        if (W.pairs k s).length = 0 then op (W.vec c args nargsf none)
        else do
          let (a, names) ← unpackDict_ W args (nargs nargsf) k
          op (W.vec c (some a) (nargs nargsf + OFFSET) (some names)) : L E S (Ret O E))
    check_ W (some c) "" r
/-- PyObject_VectorcallDict() (:154-160) -/
def vectorDict_ [Inhabited O] (W : World O E S) (c : O) (args : Option Ptr) (nargsf : Nat) (kwargs : Option O) : L E S O := vectorDictT_ W c args nargsf kwargs
/-- _PyVectorcall_Call() (:263-290): without keywords the result is not checked. -/
def vectorCallT_ [Inhabited O] (W : World O E S) (c t : O) (kwargs : Option O) : L E S (Ret O E) := do
  let plain : L E S (Ret O E) := withS fun s => op (W.vec c (some (W.itemsPtr t s)) (W.items t s).length none)
  match kwargs with
  | none => plain
  | some k => withS fun s =>
    if (W.pairs k s).length = 0 then plain
    else do
      let (a, names) ← unpackDict_ W (some (W.itemsPtr t s)) (W.items t s).length k
      let r ← op (W.vec c (some a) ((W.items t s).length + OFFSET) (some names))
      .val <$> check_ W (some c) "" r
/-- PyVectorcall_Call() (:293-319): the flag is not looked at. -/
def vectorCall_ [Inhabited O] (W : World O E S) (c t : O) (kwargs : Option O) : L E S (Ret O E) := withS fun s =>
  if W.hasOffset c s = false then fail "TypeError" s!"'{cut 200 (W.tpName c s)}' object does not support vectorcall"
  else if W.hasPtr c s = false then fail "TypeError" s!"'{cut 200 (W.tpName c s)}' object does not support vectorcall"
  else vectorCallT_ W c t kwargs
/-- PyObject_Vectorcall() (:322-329) -/
def vectorcall_ (W : World O E S) (c : O) (args : Option Ptr) (nargsf : Nat) (kwnames : Option O) : L E S O := vectorT_ W c args nargsf kwnames
/-- _PyObject_Call() (:332-367) -/
def callT_ [Inhabited O] (W : World O E S) (c t : O) (kwargs : Option O) : L E S (Ret O E) := withS fun s =>
  if function_ W c s = true then vectorCallT_ W c t kwargs
  else if W.callable c s = false then notCallable_ W c
  else do let r ← slotCall_ W c t kwargs; .val <$> check_ W (some c) "" r
/-- PyObject_Call() (:369-374) and PyCFunction_Call() (:376-382) -/
def call_ [Inhabited O] (W : World O E S) (c t : O) (kwargs : Option O) : L E S (Ret O E) := callT_ W c t kwargs
def cfunctionCall_ [Inhabited O] (W : World O E S) (c t : O) (kwargs : Option O) : L E S (Ret O E) := call_ W c t kwargs
/-- PyObject_CallOneArg() (:385-396) -/
def callOneArg_ [Inhabited O] (W : World O E S) (c x : O) : L E S O := do
  let a ← make (W.newArr [default, x])
  vectorT_ W c (some ⟨a, 1⟩) (1 + OFFSET) none
/-- _PyFunction_Vectorcall() (:401-418) -/
def functionVector_ (W : World O E S) (f : O) (stack : Option Ptr) (nargsf : Nat) (kwnames : Option O) : L E S (Ret O E) := withS fun s =>
  if W.optimized f s = true then op (W.evalVector f none stack (nargs nargsf) kwnames) else op (W.evalVector f (some (W.globals f s)) stack (nargs nargsf) kwnames)
/-- PyEval_CallObjectWithKeywords() (:422-456) -/
def callWithKw_ [Inhabited O] (W : World O E S) (c : O) (args kwargs : Option O) : L E S (Ret O E) := withS fun s =>
  if args.any (fun a => !W.isTuple a s) = true then fail "TypeError" "argument list must be a tuple"
  else if kwargs.any (fun k => !W.isDict k s) = true then fail "TypeError" "keyword list must be a dictionary"
  else match args with
    | none => .val <$> vectorDictT_ W c none 0 kwargs
    | some t => callT_ W c t kwargs
/-- PyObject_CallObject() (:459-473) -/
def callObject_ [Inhabited O] (W : World O E S) (c : O) (args : Option O) : L E S (Ret O E) := match args with
  | none => .val <$> vectorT_ W c none 0 none
  | some t => withS fun s => if W.isTuple t s = false then fail "TypeError" "argument list must be a tuple" else callT_ W c t none
/-- _PyObject_Call_Prepend() (:476-511) -/
def callPrepend_ [Inhabited O] (W : World O E S) (c obj args : O) (kwargs : Option O) : L E S O := withS fun s => do
  let a ← make (W.newArr (obj :: W.items args s))
  vectorDictT_ W c (some ⟨a, 0⟩) ((W.items args s).length + 1) kwargs
/-- _PyObject_CallFunctionVa() (:516-563). For this function and the ones below, set is the exception that is set when the call begins: a C program gets here with one when it hands on a NULL. -/
def callVa_ (W : World O E S) (set : Option E) (c : Option O) (format : Option String) (va : List O) : L E S O := match c with
  | none => nullError_ set
  | some c =>
    if format.getD "" = "" then vectorT_ W c none 0 none
    else do
      let l ← op (W.build (format.getD "") va)
      withS fun s => match l with
        | [x] => if W.isTuple x s = true then vectorT_ W c (some (W.itemsPtr x s)) (W.items x s).length none
          else do
            let a ← make (W.newArr l)
            vectorT_ W c (some ⟨a, 0⟩) l.length none
        | l => do
          let a ← make (W.newArr l)
          vectorT_ W c (some ⟨a, 0⟩) l.length none
/-- PyObject_CallFunction() (:566-578), PyEval_CallFunction() (:581-595), _PyObject_CallFunction_SizeT() (:598-612): three copies -/
def callFunction_ (W : World O E S) (set : Option E) (c : Option O) (format : Option String) (va : List O) : L E S O := callVa_ W set c format va
def evalFunction_ (W : World O E S) (set : Option E) (c : Option O) (format : Option String) (va : List O) : L E S O := callVa_ W set c format va
def functionSizeT_ (W : World O E S) (set : Option E) (c : Option O) (format : Option String) (va : List O) : L E S O := callVa_ W set c format va
/-- callmethod() (:615-627) -/
def callmethod_ (W : World O E S) (c : O) (format : Option String) (va : List O) : L E S O := withS fun s =>
  if W.callable c s = false then fail "TypeError" s!"attribute of type '{cut 200 (W.tpName c s)}' is not callable" else callVa_ W none (some c) format va
/-- PyObject_CallMethod() (:629-650), PyEval_CallMethod() (:653-675), _PyObject_CallMethod_SizeT() (:741-764): three copies -/
def callMethod_ (W : World O E S) (set : Option E) (o : Option O) (name : Option String) (format : Option String) (va : List O) : L E S O := match o, name with
  | some o, some n => do let c ← op (W.attrString o n); callmethod_ W c format va
  | _, _ => nullError_ set
def evalMethod_ (W : World O E S) (set : Option E) (o : Option O) (name : Option String) (format : Option String) (va : List O) : L E S O := match o, name with
  | some o, some n => do let c ← op (W.attrString o n); callmethod_ W c format va
  | _, _ => nullError_ set
def methodSizeT_ (W : World O E S) (set : Option E) (o : Option O) (name : Option String) (format : Option String) (va : List O) : L E S O := match o, name with
  | some o, some n => do let c ← op (W.attrString o n); callmethod_ W c format va
  | _, _ => nullError_ set
/-- _PyObject_CallMethod() (:678-699) -/
def callMethodO_ (W : World O E S) (set : Option E) (o name : Option O) (format : Option String) (va : List O) : L E S O := match o, name with
  | some o, some n => do let c ← op (W.attr o n); callmethod_ W c format va
  | _, _ => nullError_ set
/-- _PyObject_CallMethodId() (:702-726) -/
def callMethodId_ (W : World O E S) (set : Option E) (o : Option O) (name : Option String) (format : Option String) (va : List O) : L E S O := match o, name with
  | some o, some n => do let c ← op (W.attrId o n); callmethod_ W c format va
  | _, _ => nullError_ set
/-- _PyObject_CallMethodFormat() (:729-738) -/
def callMethodFormat_ (W : World O E S) (c : O) (format : Option String) (va : List O) : L E S O := callmethod_ W c format va
/-- object_vacall() (:769-829); vargs are the arguments up to the first NULL. -/
def vacall_ (W : World O E S) (set : Option E) (base c : Option O) (vargs : List O) : L E S O := match c with
  | none => nullError_ set
  | some c => do
    let a ← make (W.newArr (base.toList ++ vargs))
    vectorT_ W c (some ⟨a, 0⟩) (base.toList ++ vargs).length none
/-- _PyObject_VectorcallPrepend() (:831-884); args is not NULL when nargsf has the flag. With the flag the place before the arguments is used, and gets back what it had. -/
def vectorPrepend_ (W : World O E S) (c x : O) (args : Option Ptr) (nargsf : Nat) (kwnames : Option O) : L E S O := withS fun s =>
  if OFFSET ≤ nargsf then match args with
    | none => vectorT_ W c none (nargs nargsf + 1) kwnames
    | some p => do
      step (W.store (p.add (-1)) x)
      let r ← attempt_ (vectorT_ W c (some (p.add (-1))) (nargs nargsf + 1) kwnames)
      step (W.store (p.add (-1)) (W.load (p.add (-1)) s))
      match r with | .ok x => return x | .error e => throwX e
  else
    let total := nargs nargsf + (kwnames.elim 0 fun k => (W.items k s).length)
    if total = 0 then do
      let a ← make (W.newArr [x])
      vectorT_ W c (some ⟨a, 0⟩) 1 none
    else do
      let a ← make (W.newArr (x :: read W args total s))
      vectorT_ W c (some ⟨a, 0⟩) (nargs nargsf + 1) kwnames
/-- PyObject_VectorcallMethod() (:886-934); nargsf counts args[0]. -/
def vectorMethod_ [DecidableEq O] (W : World O E S) (name : O) (args : Ptr) (nargsf : Nat) (kwnames : Option O) : L E S O := withS fun s => do
  let (self, m) ← op (W.method (W.load args s) name)
  match self with
  | none => vectorT_ W m (some (args.add 1)) (nargsf - 1) kwnames
  | some o =>
    if o = W.load args s then vectorT_ W m (some args) (nargs nargsf) kwnames
    else vectorPrepend_ W m o (some (args.add 1)) (nargsf - 1) kwnames
/-- PyObject_CallMethodObjArgs() (:937-966) -/
def methodObjArgs_ (W : World O E S) (set : Option E) (o name : Option O) (vargs : List O) : L E S O := match o, name with
  | some o, some n => do let (self, m) ← op (W.method o n); vacall_ W none self (some m) vargs
  | _, _ => nullError_ set
/-- PyObject_CallFunctionObjArgs() (:969-981) -/
def functionObjArgs_ (W : World O E S) (set : Option E) (c : Option O) (vargs : List O) : L E S O := vacall_ W set none c vargs
end PyLean.CoreLibs.Cll

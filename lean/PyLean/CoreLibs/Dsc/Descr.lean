import PyLean.CoreLibs.Mobj.ObjLaws

/-! The descriptors of C types and the method-wrapper objects, Objects/descrobject.c:33-1032 and 1320-1529, CPython 3.15.2: the functions as they are written. Programs, steps and laws are written as in Blt/Base.lean. -/

namespace PyLean.CoreLibs.Dsc

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Mobj

variable {O E S α β : Type}

def cut100 (s : String) : String := String.ofList (cutUtf8 100 s.toList)
/-! ### The C structures. A pointer to a C function or to other data is its address. -/
structure MethodDef where
  name : String
  meth : Nat
  flags : Nat
  doc : Option String
  deriving DecidableEq
structure MemberDef where
  name : String
  type : Nat
  offset : Nat
  flags : Nat
  doc : Option String
  deriving DecidableEq
structure GetSetDef where
  name : String
  get : Option Nat
  set : Option Nat
  doc : Option String
  closure : Nat
  deriving DecidableEq
/-- struct wrapperbase, as far as this file reads it -/
structure WrapperBase where
  name : String
  wrapper : Nat
  flags : Nat
  doc : Option String
  deriving DecidableEq
/-- The seven functions for a call of a method descriptor (:308-479) -/
inductive Conv | varargs | varargsKw | fast | fastKw | noargs | one | method
  deriving DecidableEq
/-- What a new descriptor holds besides its class and its name -/
inductive Body | method (m : MethodDef) (call : Conv) | classMethod (m : MethodDef) | member (m : MemberDef) | getset (g : GetSetDef) | wrapper (b : WrapperBase) (wrapped : Nat)
  deriving DecidableEq

/-- What the functions ask the rest of the interpreter for -/
structure DsEnv (O E S : Type) where
  none : O
  /-- &PyBaseObject_Type -/
  objectT : O
  /-- the fields of a descriptor that nothing changes; d_name can be NULL -/
  dType : O → O
  dName : O → Option O
  dMethod : O → MethodDef
  dMember : O → MemberDef
  dGetset : O → GetSetDef
  dBase : O → WrapperBase
  dWrapped : O → Nat
  /-- d_qualname now, and its store -/
  qual : O → S → Option O
  setQual : O → Option O → S → S
  /-- the fields of a method-wrapper -/
  wDescr : O → O
  wSelf : O → O
  /-- the text of a str (a subclass too); nothing for another object -/
  chars : O → Option String
  /-- Py_TYPE(), tp_name of a type, PyType_Check(), PyType_IsSubtype(), tp_descr_set != NULL of a type -/
  typeOf : O → S → O
  tpName : O → S → String
  isType : O → Bool
  isSubtype : O → O → S → Bool
  hasSet : O → S → Bool
  /-- PyDict_Check(), PyDict_GET_SIZE(), the address of an object -/
  isDict : O → Bool
  dictLen : O → S → Nat
  address : O → Nat
  /-- PyCMethod_New(ml, self, NULL, cls); PySys_Audit(event, "Os", obj, name) -/
  newCMethod : MethodDef → O → Option O → Op E S O
  audit : String → O → String → Op E S Unit
  /-- PyMember_GetOne(), PyMember_SetOne() with NULL for a deletion -/
  memberGet : O → MemberDef → Op E S O
  memberSet : O → MemberDef → Option O → Op E S Unit
  /-- the C functions of a getset, with the closure -/
  callGet : Nat → O → Nat → Op E S O
  callSet : Nat → O → Option O → Nat → Op E S Unit
  /-- _PyObject_FunctionStr() -/
  functionStr : O → Op E S String
  /-- _Py_EnterRecursiveCallTstate(tstate, " while calling a Python object") -/
  enter : Op E S Unit
  /-- the C function of a method, in the ways in which it can be called: with a new tuple; with this and a new dict or NULL; with an array; with this and the names of the keywords with their values, or NULL; with the class before these; with one object or NULL -/
  callVar : Nat → O → List O → Op E S O
  callVarKw : Nat → O → List O → Option (List (O × O)) → Op E S O
  callFast : Nat → O → List O → Op E S O
  callFastKw : Nat → O → List O → Option (List (O × O)) → Op E S O
  callMethod : Nat → O → O → List O → Option (List (O × O)) → Op E S O
  callOne : Nat → O → Option O → Op E S O
  /-- PyObject_VectorcallDict() with a dict or NULL -/
  callObj : O → List O → Option O → Op E S O
  /-- the C function of a slot wrapper, without and with keywords -/
  callWrap : Nat → O → List O → Nat → Op E S O
  callWrapKw : Nat → O → List O → Nat → Option O → Op E S O
  /-- _PyType_GetDocFromInternalDoc(), _PyType_GetTextSignatureFromInternalDoc(), PyUnicode_FromString(), PyUnicode_InternFromString() -/
  internalDoc : String → Option String → Op E S O
  textSignature : String → Option String → Nat → Op E S O
  fromC : String → Op E S O
  intern : String → Op E S O
  /-- PyObject_GetAttr(); the text of `%S`; a new str -/
  getAttr : O → String → Op E S O
  str : O → Op E S String
  newStr : String → S → O × S
  /-- a new descriptor of the class for this body, with d_type, d_name, and d_qualname NULL; a new method-wrapper with descr and self -/
  newDescr : Body → O → O → S → O × S
  newWrapper : O → O → S → O × S

/-- descr_name() (:34-39) -/
def descrName_ (N : DsEnv O E S) (d : O) : Option O := match N.dName d with
  | some n => if (N.chars n).isSome = true then some n else none
  | none => none
/-- `%V` with "?" -/
def shown (N : DsEnv O E S) (n : Option O) : String := match n with | some n => (N.chars n).getD "" | none => "?"
/-- descr_repr() (:42-53) and its four callers (:56-77) -/
def descrRepr_ (N : DsEnv O E S) [DecidableEq O] (d : O) (kind : String) : L E S String :=
  let name := match N.dName d with | some n => if (N.chars n).isSome = true then some n else none | none => none
  if N.dType d = N.objectT then return s!"<{kind} '{shown N name}'>" else withS fun s => return s!"<{kind} '{shown N name}' of '{N.tpName (N.dType d) s}' objects>"
def methodRepr_ (N : DsEnv O E S) [DecidableEq O] (d : O) : L E S String := descrRepr_ N d "method"
def memberRepr_ (N : DsEnv O E S) [DecidableEq O] (d : O) : L E S String := descrRepr_ N d "member"
def getsetRepr_ (N : DsEnv O E S) [DecidableEq O] (d : O) : L E S String := descrRepr_ N d "attribute"
def wrapperdescrRepr_ (N : DsEnv O E S) [DecidableEq O] (d : O) : L E S String := descrRepr_ N d "slot wrapper"

/-! ### Get and set -/
/-- descr_check() (:80-92) -/
def descrCheck_ (N : DsEnv O E S) (d obj : O) : L E S Unit := withS fun s =>
  if ¬N.isSubtype (N.typeOf obj s) (N.dType d) s = true then
    fail "TypeError" s!"descriptor '{shown N (descrName_ N d)}' for '{cut100 (N.tpName (N.dType d) s)}' objects doesn't apply to a '{cut100 (N.tpName (N.typeOf obj s) s)}' object"
  else return ()
/-- classmethod_get() (:95-135) -/
def classmethodGet_ (N : DsEnv O E S) (d : O) (obj type : Option O) : L E S O := withS fun s =>
  let type := match type with | some t => some t | none => match obj with | some o => some (N.typeOf o s) | none => none
  match type with
  | none => fail "TypeError" s!"descriptor '{shown N (descrName_ N d)}' for type '{cut100 (N.tpName (N.dType d) s)}' needs either an object or a type"
  | some t =>
    if ¬N.isType t = true then fail "TypeError" s!"descriptor '{shown N (descrName_ N d)}' for type '{cut100 (N.tpName (N.dType d) s)}' needs a type, not a '{cut100 (N.tpName (N.typeOf t s) s)}' as arg 2" else
    if ¬N.isSubtype t (N.dType d) s = true then fail "TypeError" s!"descriptor '{shown N (descrName_ N d)}' requires a subtype of '{cut100 (N.tpName (N.dType d) s)}' but received '{cut100 (N.tpName t s)}'" else
    let cls := if (N.dMethod d).flags &&& 0x200 ≠ 0 then some (N.dType d) else none
    op (N.newCMethod (N.dMethod d) t cls)
/-- member_get() (:163-181) -/
def memberGet_ (N : DsEnv O E S) (d : O) (obj : Option O) : L E S O := match obj with
  | none => return d
  | some obj => do
    let _ ← descrCheck_ N d obj
    let _ ← (if (N.dMember d).flags &&& 2 ≠ 0 then op (N.audit "object.__getattr__" obj (N.dMember d).name) else return () : L E S Unit)
    op (N.memberGet obj (N.dMember d))
/-- getset_get() (:184-201) -/
def getsetGet_ (N : DsEnv O E S) (d : O) (obj : Option O) : L E S O := match obj with
  | none => return d
  | some obj => do
    let _ ← descrCheck_ N d obj
    match (N.dGetset d).get with
    | some g => op (N.callGet g obj (N.dGetset d).closure)
    | none => withS fun s => fail "AttributeError" s!"attribute '{shown N (descrName_ N d)}' of '{cut100 (N.tpName (N.dType d) s)}' objects is not readable"
/-- descr_setcheck() (:217-230) -/
def setCheck_ (N : DsEnv O E S) (d obj : O) (_value : Option O) : L E S Unit := withS fun s =>
  if ¬N.isSubtype (N.typeOf obj s) (N.dType d) s = true then
    fail "TypeError" s!"descriptor '{shown N (descrName_ N d)}' for '{cut100 (N.tpName (N.dType d) s)}' objects doesn't apply to a '{cut100 (N.tpName (N.typeOf obj s) s)}' object"
  else return ()
/-- member_set() (:233-240) -/
def memberSet_ (N : DsEnv O E S) (d obj : O) (value : Option O) : L E S Unit := do
  let _ ← setCheck_ N d obj value
  op (N.memberSet obj (N.dMember d) value)
/-- getset_set() (:243-259) -/
def getsetSet_ (N : DsEnv O E S) (d obj : O) (value : Option O) : L E S Unit := do
  let _ ← setCheck_ N d obj value
  match (N.dGetset d).set with
  | some f => op (N.callSet f obj value (N.dGetset d).closure)
  | none => withS fun s => fail "AttributeError" s!"attribute '{shown N (descrName_ N d)}' of '{cut100 (N.tpName (N.dType d) s)}' objects is not writable"

/-! ### Calls -/
/-- method_check_args() (:267-293): kw is kwnames with the values, or NULL. -/
def checkArgs_ (N : DsEnv O E S) (f : O) (args : List O) (kw : Option (List (O × O))) : L E S Unit := match args with
  | [] => do
    let t ← op (N.functionStr f)
    fail "TypeError" s!"unbound method {t} needs an argument"
  | self :: _ => do
    let _ ← descrCheck_ N f self
    if (kw.getD []).length ≠ 0 then do
      let t ← op (N.functionStr f)
      fail "TypeError" s!"{t} takes no keyword arguments"
    else return ()
/-- method_enter_call() (:298-304) -/
def enterCall_ (N : DsEnv O E S) (f : O) : L E S Nat := do
  let _ ← op N.enter
  return (N.dMethod f).meth
/-- args[0] and the others, behind the check that there is one -/
def split (args : List O) (k : O → List O → L E S α) : L E S α := match args with | self :: rest => k self rest | [] => fail "SystemError" "NOT REACHED"
/-- :308-330 -/
def callVarargs_ (N : DsEnv O E S) (f : O) (args : List O) (kw : Option (List (O × O))) : L E S O := do
  let _ ← checkArgs_ N f args kw
  split args fun self rest => do
    let meth ← enterCall_ N f
    op (N.callVar meth self rest)
/-- :333-366 -/
def callVarargsKw_ (N : DsEnv O E S) (f : O) (args : List O) (kw : Option (List (O × O))) : L E S O := do
  let _ ← checkArgs_ N f args none
  split args fun self rest => do
    let kwdict := if (kw.getD []).length > 0 then some (kw.getD []) else none
    let meth ← enterCall_ N f
    op (N.callVarKw meth self rest kwdict)
/-- :369-386 -/
def callMethodKw_ (N : DsEnv O E S) (f : O) (args : List O) (kw : Option (List (O × O))) : L E S O := do
  let _ ← checkArgs_ N f args none
  split args fun self rest => do
    let meth ← enterCall_ N f
    op (N.callMethod meth self (N.dType f) rest kw)
/-- :389-405 -/
def callFast_ (N : DsEnv O E S) (f : O) (args : List O) (kw : Option (List (O × O))) : L E S O := do
  let _ ← checkArgs_ N f args kw
  split args fun self rest => do
    let meth ← enterCall_ N f
    op (N.callFast meth self rest)
/-- :408-424 -/
def callFastKw_ (N : DsEnv O E S) (f : O) (args : List O) (kw : Option (List (O × O))) : L E S O := do
  let _ ← checkArgs_ N f args none
  split args fun self rest => do
    let meth ← enterCall_ N f
    op (N.callFastKw meth self rest kw)
/-- :427-451 -/
def callNoargs_ (N : DsEnv O E S) (f : O) (args : List O) (kw : Option (List (O × O))) : L E S O := do
  let _ ← checkArgs_ N f args kw
  split args fun self rest =>
    if args.length ≠ 1 then do
      let t ← op (N.functionStr f)
      fail "TypeError" s!"{t} takes no arguments ({args.length - 1} given)"
    else do
      let _ := rest
      let meth ← enterCall_ N f
      op (N.callOne meth self none)
/-- :454-479 -/
def callO_ (N : DsEnv O E S) (f : O) (args : List O) (kw : Option (List (O × O))) : L E S O := do
  let _ ← checkArgs_ N f args kw
  split args fun self rest => match rest with
    | [x] => do
      let meth ← enterCall_ N f
      op (N.callOne meth self (some x))
    | _ => do
      let t ← op (N.functionStr f)
      fail "TypeError" s!"{t} takes exactly one argument ({args.length - 1} given)"
/-- classmethoddescr_call() (:491-513) -/
def classmethodCall_ (N : DsEnv O E S) (d : O) (args : List O) (kwds : Option O) : L E S O := match args with
  | [] => withS fun s => fail "TypeError" s!"descriptor '{shown N (descrName_ N d)}' of '{cut100 (N.tpName (N.dType d) s)}' object needs an argument"
  | self :: rest => do
    let bound ← classmethodGet_ N d none (some self)
    op (N.callObj bound rest kwds)
/-- wrapperdescr_raw_call() (:515-533) -/
def rawCall_ (N : DsEnv O E S) (d self : O) (args : List O) (kwds : Option O) : L E S O :=
  if (N.dBase d).flags &&& 1 ≠ 0 then op (N.callWrapKw (N.dBase d).wrapper self args (N.dWrapped d) kwds) else withS fun s =>
  match kwds with
  | some k => if ¬N.isDict k = true ∨ N.dictLen k s ≠ 0 then fail "TypeError" s!"wrapper {(N.dBase d).name}() takes no keyword arguments" else op (N.callWrap (N.dBase d).wrapper self args (N.dWrapped d))
  | none => op (N.callWrap (N.dBase d).wrapper self args (N.dWrapped d))
/-- wrapperdescr_call() (:536-573); _PyObject_RealIsSubclass() of two types is PyType_IsSubtype(). -/
def wrapperdescrCall_ (N : DsEnv O E S) (d : O) (args : List O) (kwds : Option O) : L E S O := withS fun s => match args with
  | [] => fail "TypeError" s!"descriptor '{shown N (descrName_ N d)}' of '{cut100 (N.tpName (N.dType d) s)}' object needs an argument"
  | self :: rest =>
    if ¬N.isSubtype (N.typeOf self s) (N.dType d) s = true then
      fail "TypeError" s!"descriptor '{shown N (descrName_ N d)}' requires a '{cut100 (N.tpName (N.dType d) s)}' object but received a '{cut100 (N.tpName (N.typeOf self s) s)}'"
    else rawCall_ N d self rest kwds

/-! ### Attributes -/
/-- :577-590, :656-700 -/
def methodDoc_ (N : DsEnv O E S) (d : O) : L E S O := op (N.internalDoc (N.dMethod d).name (N.dMethod d).doc)
def methodSignature_ (N : DsEnv O E S) (d : O) : L E S O := op (N.textSignature (N.dMethod d).name (N.dMethod d).doc (N.dMethod d).flags)
def memberDoc_ (N : DsEnv O E S) (d : O) : L E S O := match (N.dMember d).doc with | none => return N.none | some t => op (N.fromC t)
def getsetDoc_ (N : DsEnv O E S) (d : O) : L E S O := match (N.dGetset d).doc with | none => return N.none | some t => op (N.fromC t)
def wrapperdescrDoc_ (N : DsEnv O E S) (d : O) : L E S O := op (N.internalDoc (N.dBase d).name (N.dBase d).doc)
def wrapperdescrSignature_ (N : DsEnv O E S) (d : O) : L E S O := op (N.textSignature (N.dBase d).name (N.dBase d).doc 0)
/-- calculate_qualname() (:593-618) -/
def calcQualname_ (N : DsEnv O E S) (d : O) : L E S O := match N.dName d with
  | none => fail "TypeError" "<descriptor>.__name__ is not a unicode object"
  | some n => if ¬(N.chars n).isSome = true then fail "TypeError" "<descriptor>.__name__ is not a unicode object" else do
    let q ← op (N.getAttr (N.dType d) "__qualname__")
    if ¬(N.chars q).isSome = true then fail "TypeError" "<descriptor>.__objclass__.__qualname__ is not a unicode object" else do
    let a ← op (N.str q)
    let b ← op (N.str n)
    make (N.newStr s!"{a}.{b}")
/-- m, and f behind each of its results -/
def always (m : L E S α) (f : Except (Exc E) α → S → S) : L E S α := ⟨fun n s => (m.run n s).map fun r => (r.1, f r.1 r.2), by
  intro n n' s y l h
  rcases hm : m.run n s with _ | r <;> rw [hm] at h
  · cases h
  · rw [m.mono l hm]; exact h⟩
/-- descr_get_qualname() (:621-627): d_qualname gets the answer, and NULL for an exception. -/
def qualname_ (N : DsEnv O E S) (d : O) : L E S O := withS fun s => match N.qual d s with
  | some q => return q
  | none => always (calcQualname_ N d) fun r => N.setQual d (match r with | .ok q => some q | .error _ => none)

/-! ### New descriptors -/
/-- descr_new() (:907-924), with the store of the other fields by its callers -/
def descrNew_ (N : DsEnv O E S) (body : Body) (type : O) (name : String) : L E S O := do
  let n ← op (N.intern name)
  make (N.newDescr body type n)
/-- the switch of PyDescr_NewMethod() (:931-959) -/
def convOf (flags : Nat) : Option Conv := match flags with
  | 1 => some .varargs
  | 3 => some .varargsKw
  | 0x80 => some .fast
  | 0x82 => some .fastKw
  | 4 => some .noargs
  | 8 => some .one
  | 0x282 => some .method
  | _ => none
/-- PyDescr_NewMethod() (:927-970) -/
def newMethod_ (N : DsEnv O E S) (type : O) (m : MethodDef) : L E S O :=
  match convOf (m.flags &&& (1 ||| 0x80 ||| 4 ||| 8 ||| 2 ||| 0x200)) with
  | none => fail "SystemError" s!"{m.name}() method: bad call flags"
  | some c => descrNew_ N (.method m c) type m.name
/-- PyDescr_NewClassMethod(), PyDescr_NewMember(), PyDescr_NewGetSet(), PyDescr_NewWrapper() (:973-1026) -/
def newClassMethod_ (N : DsEnv O E S) (type : O) (m : MethodDef) : L E S O := descrNew_ N (.classMethod m) type m.name
def newMember_ (N : DsEnv O E S) (type : O) (m : MemberDef) : L E S O :=
  if m.flags &&& 8 ≠ 0 then fail "SystemError" "PyDescr_NewMember used with Py_RELATIVE_OFFSET" else descrNew_ N (.member m) type m.name
def newGetSet_ (N : DsEnv O E S) (type : O) (g : GetSetDef) : L E S O := descrNew_ N (.getset g) type g.name
def newWrapperDescr_ (N : DsEnv O E S) (type : O) (b : WrapperBase) (wrapped : Nat) : L E S O := descrNew_ N (.wrapper b wrapped) type b.name
/-- PyDescr_IsData() (:1029-1032) -/
def isData_ (N : DsEnv O E S) (x : O) : L E S Bool := withS fun s => return N.hasSet (N.typeOf x s) s

/-! ### The method-wrapper (:1383-1390, :1411-1462, :1512-1529) -/
/-- `%p` -/
def hexOf (n : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)
def wrapperRepr_ (N : DsEnv O E S) (w : O) : L E S String := withS fun s => return s!"<method-wrapper '{(N.dBase (N.wDescr w)).name}' of {N.tpName (N.typeOf (N.wSelf w) s) s} object at {hexOf (N.address (N.wSelf w))}>"
def wrapperObjclass_ (N : DsEnv O E S) (w : O) : L E S O := return N.dType (N.wDescr w)
def wrapperName_ (N : DsEnv O E S) (w : O) : L E S O := op (N.fromC (N.dBase (N.wDescr w)).name)
def wrapperDoc_ (N : DsEnv O E S) (w : O) : L E S O := op (N.internalDoc (N.dBase (N.wDescr w)).name (N.dBase (N.wDescr w)).doc)
def wrapperSignature_ (N : DsEnv O E S) (w : O) : L E S O := op (N.textSignature (N.dBase (N.wDescr w)).name (N.dBase (N.wDescr w)).doc 0)
def wrapperQualname_ (N : DsEnv O E S) (w : O) : L E S O := qualname_ N (N.wDescr w)
def wrapperCall_ (N : DsEnv O E S) (w : O) (args : List O) (kwds : Option O) : L E S O := rawCall_ N (N.wDescr w) (N.wSelf w) args kwds
def wrapperNew_ (N : DsEnv O E S) (d self : O) : L E S O := make (N.newWrapper d self)
end PyLean.CoreLibs.Dsc

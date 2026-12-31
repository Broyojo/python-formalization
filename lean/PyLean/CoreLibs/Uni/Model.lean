import PyLean.CoreLibs.Wkr.Proofs

/-! Objects/unionobject.c, CPython 3.15.2: typing.Union, as it is written -/

namespace PyLean.CoreLibs.Uni

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt
open PyLean.CoreLibs.Cvar (step)

variable {O E S α β : Type}

/-- unionobject: args and unhashable_args are tuples, hashable_args is a frozenset; `none` is NULL. -/
structure Uobj (O : Type) where
  args : O
  hashable : O
  unhashable : Option O
  params : Option O
  deriving DecidableEq
/-- unionbuilder: two lists and a set that nobody else has -/
structure Ub (O : Type) where
  args : List O
  hashable : List O
  unhashable : Option (List O)
  checked : Bool
  deriving DecidableEq

structure World (O E S : Type) where
  /-- PyType_Check(), PySentinel_Check(), _PyGenericAlias_Check(), _PyUnion_Check(), and the exact type typing.TypeAliasType -/
  isType : O → S → Bool
  isSentinel : O → S → Bool
  isAlias : O → S → Bool
  isUnion : O → S → Bool
  isTypeAlias : O → S → Bool
  none : O
  noneType : O
  unionType : O
  notImpl : O
  ofBool : Bool → O
  /-- PyTuple_CheckExact(), the items of a tuple, PyList_AsTuple(), and PyFrozenSet_New() of a set with these elements -/
  isTuple : O → S → Bool
  items : O → S → List O
  newTuple : List O → S → O × S
  newFrozen : List O → S → O × S
  union : O → S → Uobj O
  putParams : O → O → S → S
  newUnion : Uobj O → S → O × S
  /-- PyObject_Hash(); PyObject_RichCompare(a, b, Py_EQ) and the truth of its answer, for two that are not one object -/
  hash : O → Op E S Int
  eq : O → O → Op E S Bool
  /-- PySet_Contains() and PySet_Add() for a set that has got these elements in this order; the second gives the elements behind it. -/
  setHas : List O → O → Op E S Bool
  setAdd : List O → O → Op E S (List O)
  /-- PyUnicode_FromString(), PyImport_ImportModule(), PyObject_GetAttrString(), PyObject_Vectorcall() -/
  str : String → S → O × S
  imp : String → Op E S O
  getAttrString : O → String → Op E S O
  call : O → List O → Op E S O
  /-- PyUnicode_Check() and the text of a str; PyObject_GetAttr(), PyObject_GenericGetAttr() -/
  isStr : O → S → Bool
  text : O → S → String
  getAttr : O → O → Op E S O
  generic : O → O → Op E S O
  repr : O → Op E S String
  /-- _Py_typing_type_repr() (Objects/typevarobject.c), _Py_make_parameters(args) and _Py_subs_parameters(self, args, parameters, item) (Objects/genericaliasobject.c) -/
  typeRepr : O → Op E S String
  makeParams : O → Op E S O
  subs : O → O → O → O → Op E S O
  /-- FT_CLEAR_WEAKREFS(), a reference that is given back, tp_free() -/
  clearWeak : O → S → S
  drop : O → S → S
  free : O → S → S

variable [DecidableEq O]
/-- PyObject_RichCompareBool(a, b, Py_EQ): one object is equal to itself. -/
def same_ (W : World O E S) (a b : O) : L E S Bool := if a = b then return true else op (W.eq a b)
/-- PySequence_Contains() of a list or a tuple with these items -/
def has_ (W : World O E S) (x : O) : List O → L E S Bool
  | [] => return false
  | a :: l => do
    let r ← same_ W a x
    if r = true then return true else has_ W x l
/-- One of the two loops of unions_equal(): each of these is in the other tuple. -/
def allIn_ (W : World O E S) (m : List O) : List O → L E S Bool
  | [] => return true
  | x :: l => do
    let r ← has_ W x m
    if r = true then allIn_ W m l else return false
omit [DecidableEq O]
/-- union_hash() (:46-68) -/
def hashes_ (W : World O E S) : List O → L E S Unit
  | [] => return ()
  | a :: l => do let _ ← op (W.hash a); hashes_ W l
def hash_ (W : World O E S) (u : O) : L E S Int := withS fun s => match (W.union u s).unhashable with
  | some t => do
    hashes_ W (W.items t s)
    fail "TypeError" s!"union contains {(W.items t s).length} unhashable elements"
  | none => op (W.hash (W.union u s).hashable)
variable [DecidableEq O]
/-- unions_equal() (:71-110) -/
def equal_ (W : World O E S) (a b : O) : L E S Bool := do
  let r ← withS fun s => same_ W (W.union a s).hashable (W.union b s).hashable
  if r = false then return false
  else withS fun s => match (W.union a s).unhashable, (W.union b s).unhashable with
    | some x, some y =>
      if (W.items x s).length ≠ (W.items y s).length then return false
      else do
        let r ← allIn_ W (W.items y s) (W.items x s)
        if r = false then return false else allIn_ W (W.items x s) (W.items y s)
    | none, none => return true
    | _, _ => return false
/-- union_richcompare() (:113-129) -/
def compare_ (W : World O E S) (a b : O) (c : Cmp) : L E S O := withS fun s =>
  if W.isUnion b s = false ∨ (c ≠ .eq ∧ c ≠ .ne) then return W.notImpl
  else do
    let r ← equal_ W a b
    if c = .eq then return W.ofBool r else return W.ofBool (!r)

/-! ### Building -/
omit [DecidableEq O]
/-- unionbuilder_init() (:143-157) -/
def init_ (checked : Bool) : Ub O := ⟨[], [], none, checked⟩
variable [DecidableEq O]
/-- unionbuilder_add_single_unchecked() (:168-205); any exception of the hash means that it has none. -/
def addUnchecked_ (W : World O E S) (ub : Ub O) (x : O) : L E S (Ub O) := do
  match ← try_ (W.hash x) with
  | .error _ => match ub.unhashable with
    | none => return { ub with unhashable := some [x], args := ub.args ++ [x] }
    | some l => do
      let r ← has_ W x l
      if r = true then return ub else return { ub with unhashable := some (l ++ [x]), args := ub.args ++ [x] }
  | .ok _ => do
    let r ← op (W.setHas ub.hashable x)
    if r = true then return ub
    else do
      let l ← op (W.setAdd ub.hashable x)
      return { ub with hashable := l, args := ub.args ++ [x] }
/-- is_unionable() (:244-255) -/
def unionable_ (W : World O E S) (x : O) (s : S) : Bool :=
  if x = W.none ∨ W.isType x s = true ∨ W.isSentinel x s = true ∨ W.isAlias x s = true ∨ W.isUnion x s = true ∨ W.isTypeAlias x s = true then true else false
omit [DecidableEq O]
/-- call_typing_func_object() (:446-461) -/
def callTyping_ (W : World O E S) (name : String) (args : List O) : L E S O := do
  let m ← op (W.imp "typing")
  let f ← op (W.getAttrString m name)
  op (W.call f args)
variable [DecidableEq O]
/-- type_check() (:464-482) -/
def typeCheck_ (W : World O E S) (x : O) (msg : String) : L E S O :=
  if x = W.none then return W.noneType
  else withS fun s => if unionable_ W x s = true then return x
  else do
    let m ← make (W.str msg)
    callTyping_ W "_type_check" [x, m]
def argMsg : String := "Union[arg, ...]: each arg must be a type."
/-- unionbuilder_add_single() (:208-229) and unionbuilder_add_tuple() (:232-241) call each other. Here what is still to come is a list, and the arguments of a union come in its place. -/
def addAll_ (W : World O E S) (ub : Ub O) (work : List O) : L E S (Ub O) := loop (fun (st : Ub O × List O) => match st.2 with
  | [] => return .inr st.1
  | x :: l => withS fun s =>
    if x ≠ W.none ∧ W.isUnion x s = true then return .inl (st.1, W.items (W.union x s).args s ++ l)
    else do
      let x := if x = W.none then W.noneType else x
      if st.1.checked = true then do
        let t ← typeCheck_ W x argMsg
        let ub ← addUnchecked_ W st.1 t
        return .inl (ub, l)
      else do
        let ub ← addUnchecked_ W st.1 x
        return .inl (ub, l)) (ub, work)
def addSingle_ (W : World O E S) (ub : Ub O) (x : O) : L E S (Ub O) := addAll_ W ub [x]
def addTuple_ (W : World O E S) (ub : Ub O) (t : O) : L E S (Ub O) := withS fun s => addAll_ W ub (W.items t s)
omit [DecidableEq O]
/-- make_union() (:551-601) -/
def make_ (W : World O E S) (ub : Ub O) : L E S O := match ub.args with
  | [] => fail "TypeError" "Cannot take a Union of no types."
  | [x] => return x
  | _ => do
    let args ← make (W.newTuple ub.args)
    let h ← make (W.newFrozen ub.hashable)
    match ub.unhashable with
    | none => make (W.newUnion ⟨args, h, none, none⟩)
    | some l => do
      let u ← make (W.newTuple l)
      make (W.newUnion ⟨args, h, some u, none⟩)
variable [DecidableEq O]
/-- _Py_union_type_or() (:258-277), behind `|` of types, None, aliases and sentinels -/
def typeOr_ (W : World O E S) (a b : O) : L E S O := withS fun s =>
  if unionable_ W a s = false ∨ unionable_ W b s = false then return W.notImpl
  else do
    let ub ← addSingle_ W (init_ false) a
    let ub ← addSingle_ W ub b
    make_ W ub
/-- union_nb_or() (:398-410) -/
def nbOr_ (W : World O E S) (a b : O) : L E S O := do
  let ub ← addSingle_ W (init_ true) a
  let ub ← addSingle_ W ub b
  make_ W ub
/-- _Py_union_from_tuple() (:485-504) -/
def fromTuple_ (W : World O E S) (args : O) : L E S O := withS fun s => do
  let ub ← if W.isTuple args s = true then addTuple_ W (init_ true) args else addSingle_ W (init_ true) args
  make_ W ub
/-- union_class_getitem() (:507-510) -/
def classGetitem_ (W : World O E S) (_cls args : O) : L E S O := fromTuple_ W args
omit [DecidableEq O]

/-! ### What a union tells -/
/-- The loop of union_repr() (:297-305): i is the number of the item. -/
def reprs_ (W : World O E S) : List O → Nat → String → L E S String
  | [], _, acc => return acc
  | a :: l, i, acc => do
    let acc := if 0 < i then acc ++ " | " else acc
    let t ← op (W.typeRepr a)
    reprs_ W l (i + 1) (acc ++ t)
/-- union_repr() (:280-318) -/
def repr_ (W : World O E S) (u : O) : L E S String := withS fun s => reprs_ W (W.items (W.union u s).args s) 0 ""
/-- union_init_parameters() (:327-339) -/
def initParams_ (W : World O E S) (u : O) : L E S Unit := withS fun s => match (W.union u s).params with
  | some _ => return ()
  | none => do
    let p ← op (W.makeParams (W.union u s).args)
    step (W.putParams u p)
/-- union_parameters() (:364-371) -/
def parameters_ (W : World O E S) (u : O) : L E S O := do
  initParams_ W u
  withS fun s => return (W.union u s).params.getD W.none
variable [DecidableEq O] in
/-- union_getitem() (:342-357) -/
def getitem_ (W : World O E S) (u item : O) : L E S O := do
  initParams_ W u
  let new ← withS fun s => op (W.subs u (W.union u s).args ((W.union u s).params.getD W.none) item)
  fromTuple_ W new
/-- union_name() (:374-377), union_origin() (:380-383), _Py_union_args() (:439-443) -/
def name_ (W : World O E S) (_u : O) : L E S O := make (W.str "Union")
def origin_ (W : World O E S) (_u : O) : L E S O := return W.unionType
def args_ (W : World O E S) (u : O) : L E S O := withS fun s => return (W.union u s).args
/-- union_getattro() (:422-436) -/
def getattro_ (W : World O E S) (u name : O) : L E S O := withS fun s =>
  if W.isStr name s = true ∧ W.text name s = "__module__" then op (W.getAttr W.unionType name) else op (W.generic u name)
/-- union_mro_entries() (:513-517) -/
def mroEntries_ (W : World O E S) (u _args : O) : L E S O := do
  let r ← op (W.repr u)
  fail "TypeError" s!"Cannot subclass {r}"
/-- unionobject_dealloc() (:20-32) -/
def dealloc_ (W : World O E S) (u : O) : L E S Unit := do
  step (W.clearWeak u)
  withS fun s => do
    step (W.drop (W.union u s).args)
    step (W.drop (W.union u s).hashable)
    (match (W.union u s).unhashable with | none => return () | some x => step (W.drop x) : L E S Unit)
    (match (W.union u s).params with | none => return () | some x => step (W.drop x) : L E S Unit)
  step (W.free u)
end PyLean.CoreLibs.Uni

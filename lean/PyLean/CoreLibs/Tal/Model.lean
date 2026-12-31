import PyLean.CoreLibs.Tva.Proofs

/-! Objects/typevarobject.c, CPython 3.15.2, as it is written: typing.TypeAliasType, typing.Generic, and what the compiler calls for `class C[T]` -/

namespace PyLean.CoreLibs.Tal

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt
open PyLean.CoreLibs.Cvar (step)
open PyLean.CoreLibs.Tva (Al unpack_ paramDefault_ constAlloc_ caller_ callTyping_ name_)

variable {O E S α β : Type}

/-- The outside of the type variables, and what the aliases need besides -/
structure World (O E S : Type) extends Tva.World O E S where
  /-- the fields of an alias, the writing of them, a new alias -/
  al : O → S → Al O
  putAl : O → Al O → S → S
  newAl : Al O → S → O × S
  /-- co_qualname of the code of a function -/
  codeName : O → S → O
  /-- Py_GenericAlias(), PyObject_Call() with a tuple and a dict or NULL -/
  genericAlias : O → O → Op E S O
  callKw : O → O → Option O → Op E S O
  /-- the class Generic in the interpreter, or NULL -/
  generic : S → Option O

variable [DecidableEq O]
/-- contains_typevartuple() (:426-438) -/
def contains_ (W : World O E S) (params : O) (s : S) : Bool := (W.items params s).any fun p => W.typeOf p s = W.tvtType
/-- The loop of unpack_typevartuples() (:452-463) -/
def unpackLoop_ (W : World O E S) : List O → L E S (List O)
  | [] => return []
  | p :: l => do
    let q ← withS fun s => (if W.typeOf p s = W.tvtType then unpack_ W.toWorld p else return p : L E S O)
    let r ← unpackLoop_ W l
    return q :: r
/-- unpack_typevartuples() (:440-471); nobody sees the new tuple before it is full. -/
def unpackAll_ (W : World O E S) (params : O) : L E S O := withS fun s =>
  if contains_ W params s = true then do
    let l ← unpackLoop_ W (W.items params s)
    make (W.newTuple l)
  else return params

/-! ### TypeAliasType -/
omit [DecidableEq O]
/-- typealias_get_value() (:1899-1920) -/
def getValue_ (W : World O E S) (x : O) : L E S O := withS fun s => match (W.al x s).value with
  | some v => return v
  | none => match (W.al x s).compute with
    | none => fail "NOT REACHED" "an alias without a value and a function"
    | some f => do
      let v ← op (W.callNoArgs f)
      step fun s => W.putAl x { W.al x s with value := some v } s
      return v
/-- typealias_repr() (:1922-1927) -/
def repr_ (W : World O E S) (x : O) : L E S O := withS fun s => return (W.al x s).qualname
/-- typealias_value() (:1935-1940) -/
def value_ (W : World O E S) (x : O) : L E S O := getValue_ W x
/-- typealias_evaluate_value() (:1942-1951) -/
def evValue_ (W : World O E S) (x : O) : L E S O := withS fun s => match (W.al x s).compute with
  | some f => return f
  | none => match (W.al x s).value with
    | none => fail "NOT REACHED" "an alias without a value and a function"
    | some v => constAlloc_ W.toWorld v
/-- typealias_parameters() (:1953-1961) -/
def parameters_ [DecidableEq O] (W : World O E S) (x : O) : L E S O := withS fun s => match (W.al x s).params with
  | none => make (W.newTuple [])
  | some p => unpackAll_ W p
/-- typealias_type_params() (:1963-1971) -/
def typeParams_ (W : World O E S) (x : O) : L E S O := withS fun s => match (W.al x s).params with
  | none => make (W.newTuple [])
  | some p => return p
/-- typealias_module() (:1973-1994) -/
def module_ (W : World O E S) (x : O) : L E S O := withS fun s => match (W.al x s).module with
  | some m => return m
  | none => match (W.al x s).compute with
    | none => return W.none
    | some f => match W.fnModule f s with
      | some m => return m
      | none => return W.none
/-- typealias_set_module() (:1996-2007); NULL is `del`. -/
def setModule_ (W : World O E S) (x : O) (v : Option O) : L E S Unit := step fun s => W.putAl x { W.al x s with module := v } s
variable [DecidableEq O]
/-- The loop of typealias_check_type_params() (:2033-2057) -/
def checkLoop_ (W : World O E S) : List O → Bool → L E S Unit
  | [], _ => return ()
  | p :: l, seen => do
    let d ← paramDefault_ W.toWorld p
    if d = W.noDefault then
      if seen = true then do
        let r ← op (W.repr p)
        fail "TypeError" s!"non-default type parameter '{r}' follows default type parameter"
      else checkLoop_ W l seen
    else checkLoop_ W l true
/-- typealias_check_type_params() (:2018-2060) -/
def checkParams_ (W : World O E S) (params : Option O) : L E S (Option O) := match params with
  | none => return none
  | some p => withS fun s =>
    if (W.items p s).length = 0 then return none
    else do checkLoop_ W (W.items p s) false; return some p
/-- typealias_convert_type_params() (:2062-2075) -/
def convert_ (W : World O E S) (params : Option O) (s : S) : Option O := match params with
  | none => none
  | some p => if p = W.none ∨ (W.isTuple p s = true ∧ (W.items p s).length = 0) then none else some p
omit [DecidableEq O]
/-- typealias_alloc() (:2077-2093) -/
def alloc_ (W : World O E S) (name qualname : O) (params compute value module : Option O) : L E S O := make (W.newAl ⟨name, qualname, params, compute, value, module⟩)
/-- typealias_reduce_impl() (:2126-2131) -/
def reduce_ (W : World O E S) (x : O) : L E S O := withS fun s => return (W.al x s).name
/-- typealias_subscript() (:2133-2143) -/
def subscript_ (W : World O E S) (x args : O) : L E S O := withS fun s =>
  if (W.al x s).params = none then fail "TypeError" "Only generic type aliases are subscriptable" else op (W.genericAlias x args)
variable [DecidableEq O]
/-- typealias_new_impl() (:2163-2199) -/
def newImpl_ (W : World O E S) (name value : O) (params qualname : Option O) : L E S O := do
  let ok ← withS fun s => return match params with | none => true | some p => W.isTuple p s
  if ok = false then fail "TypeError" "type_params must be a tuple"
  else do
    let checked ← checkParams_ W params
    withS fun s =>
      let q := qualname.getD W.none
      if q = W.none then alloc_ W name name checked none (some value) (some (caller_ W.toWorld s))
      else if W.isStr q s = false then fail "TypeError" "qualname must be a string"
      else alloc_ W name q checked none (some value) (some (caller_ W.toWorld s))
/-- typealias_new() (Objects/clinic/typevarobject.c.h): TypeAliasType(name, value, *, type_params=(), qualname=None) -/
def new_ (W : World O E S) (name value : O) (params qualname : Option O) : L E S O := do
  name_ W.toWorld "typealias" name
  newImpl_ W name value params qualname
/-- _Py_make_typealias() (:2257-2275), with the three items of its tuple -/
def make_ (W : World O E S) (name params compute : O) : L E S O := withS fun s => alloc_ W name (W.codeName compute s) (convert_ W (some params) s) (some compute) none none

/-! ### Generic -/
omit [DecidableEq O]
/-- call_typing_args_kwargs() (:2313-2346) -/
def callArgs_ (W : World O E S) (name : String) (cls args : O) (kw : Option O) : L E S O := do
  let m ← op (W.imp "typing")
  let f ← op (W.getAttrString m name)
  let t ← withS fun s => make (W.newTuple (cls :: W.items args s))
  op (W.callKw f t kw)
/-- generic_init_subclass() (:2348-2353) -/
def initSubclass_ (W : World O E S) (cls args : O) (kw : Option O) : L E S O := callArgs_ W "_generic_init_subclass" cls args kw
/-- generic_class_getitem() (:2355-2360) -/
def classGetitem_ (W : World O E S) (cls args : O) (kw : Option O) : L E S O := callArgs_ W "_generic_class_getitem" cls args kw
variable [DecidableEq O]
/-- _Py_subscript_generic() (:2362-2378) -/
def subscriptGeneric_ (W : World O E S) (params : O) : L E S O := withS fun s => match W.generic s with
  | none => fail "SystemError" "Cannot find Generic type"
  | some g => do
    let p ← unpackAll_ W params
    callTyping_ W.toWorld "_GenericAlias" [g, p]

end PyLean.CoreLibs.Tal

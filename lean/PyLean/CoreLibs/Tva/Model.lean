import PyLean.CoreLibs.Uni.Proofs

/-! Objects/typevarobject.c, CPython 3.15.2, as it is written: NoDefault, the constant evaluators, TypeVar, ParamSpec with its args and kwargs, and TypeVarTuple -/

namespace PyLean.CoreLibs.Tva

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt
open PyLean.CoreLibs.Cvar (step)

variable {O E S α β : Type}

/-- typevarobject; `none` is NULL. -/
structure Tv (O : Type) where
  name : O
  bound : Option O
  evBound : Option O
  cons : Option O
  evCons : Option O
  dflt : Option O
  evDflt : Option O
  co : Bool
  contra : Bool
  infer : Bool
  deriving DecidableEq
/-- paramspecobject and typevartupleobject, two structs with the same fields -/
structure Ps (O : Type) where
  name : O
  bound : Option O
  dflt : Option O
  evDflt : Option O
  co : Bool
  contra : Bool
  infer : Bool
  deriving DecidableEq

/-- typealiasobject: it has a value, or a function that computes it. -/
structure Al (O : Type) where
  name : O
  qualname : O
  params : Option O
  compute : Option O
  value : Option O
  module : Option O
  deriving DecidableEq

structure World (O E S : Type) where
  none : O
  noneType : O
  notImpl : O
  noDefault : O
  ofBool : Bool → O
  /-- the classes TypeVar, ParamSpec, TypeVarTuple, ParamSpecArgs and ParamSpecKwargs -/
  typevarType : O
  paramspecType : O
  tvtType : O
  argsType : O
  kwargsType : O
  /-- Py_TYPE(), its tp_name, PyUnicode_Check() and the text of a str, PyTuple_Check() and the items of a tuple -/
  typeOf : O → S → O
  tpName : O → S → String
  isStr : O → S → Bool
  text : O → S → String
  isTuple : O → S → Bool
  items : O → S → List O
  /-- a new str, a new tuple (the empty one is always the same) -/
  str : String → S → O × S
  newTuple : List O → S → O × S
  /-- the fields of a TypeVar, and of a ParamSpec or a TypeVarTuple; the writing of them; a new object of this class with them -/
  tv : O → S → Tv O
  putTv : O → Tv O → S → S
  newTv : Tv O → S → O × S
  ps : O → S → Ps O
  putPs : O → Ps O → S → S
  newPs : O → Ps O → S → O × S
  /-- `__origin__` of a ParamSpecArgs or ParamSpecKwargs, a new one of this class; the value of a constant evaluator, a new one -/
  origin : O → S → O
  newAttr : O → O → S → O × S
  value : O → S → O
  newConst : O → S → O × S
  /-- PyImport_ImportModule(), PyObject_GetAttrString(), PyObject_Vectorcall() without keywords, PyObject_GetItem(), PyObject_CallNoArgs(), PyObject_SetAttrString() -/
  imp : String → Op E S O
  getAttrString : O → String → Op E S O
  call : O → List O → Op E S O
  getItem : O → O → Op E S O
  callNoArgs : O → Op E S O
  setAttr : O → String → O → Op E S Unit
  /-- PyObject_IsTrue(), PyNumber_Index(), the text of %R, of %S, and of _Py_typing_type_repr() -/
  isTrue : O → Op E S Bool
  index : O → Op E S Int
  repr : O → Op E S String
  strOf : O → Op E S String
  typeRepr : O → Op E S String
  /-- PyObject_RichCompare(), PySequence_Index(), PySequence_Length(), PySequence_Concat(), PyObject_GetIter(), _Py_union_from_tuple() -/
  richCompare : O → O → Cmp → Op E S O
  seqIndex : O → O → Op E S Int
  seqLen : O → Op E S Int
  concat : O → O → Op E S O
  iter : O → Op E S O
  union : O → Op E S O
  /-- the frame that runs, if there is one, with its function, if it has one; the answer of PyFunction_GetModule(), with NULL for an exception too -/
  frame : S → Option (Option O)
  fnModule : O → S → Option O
  /-- PyObject_ClearManagedDict(), PyObject_ClearWeakRefs(), a reference that is given back, tp_free() -/
  clearDict : O → S → S
  clearWeak : O → S → S
  drop : O → S → S
  free : O → S → S

def cut (n : Nat) (s : String) : String := String.ofList (cutUtf8 n s.toList)

/-! ### NoDefault -/
/-- NoDefault_repr() (:77-81) -/
def noDefaultRepr_ (W : World O E S) (_ : O) : L E S O := make (W.str "typing.NoDefault")
/-- NoDefault_reduce() (:83-87) -/
def noDefaultReduce_ (W : World O E S) (_ : O) : L E S O := make (W.str "NoDefault")
/-- nodefault_new() (:94-102); no keywords are NULL or an empty dict. -/
def noDefaultNew_ (W : World O E S) (args : List O) (kw : List (O × O)) : L E S O :=
  if args.length ≠ 0 ∨ kw.length ≠ 0 then fail "TypeError" "NoDefaultType takes no arguments" else return W.noDefault

/-! ### The constant evaluators -/
/-- constevaluator_repr() (:169-174) -/
def constRepr_ (W : World O E S) (c : O) : L E S O := withS fun s => do
  let r ← op (W.repr (W.value c s))
  make (W.str ("<constevaluator " ++ r ++ ">"))
/-- PyArg_ParseTuple(args, "i:constevaluator.__call__", &format) (Python/getargs.c) -/
def format_ (W : World O E S) (args : List O) : L E S Int := match args with
  | [x] => do
    let n ← op (W.index x)
    if n < -2 ^ 63 ∨ 2 ^ 63 - 1 < n then fail "OverflowError" "Python int too large to convert to C long"
    else if 2 ^ 31 - 1 < n then fail "OverflowError" "signed integer is greater than maximum"
    else if n < -2 ^ 31 then fail "OverflowError" "signed integer is less than minimum"
    else return n
  | l => fail "TypeError" s!"constevaluator.__call__() takes exactly 1 argument ({l.length} given)"
/-- The loop of constevaluator_call() (:198-210) from item i on -/
def constTexts_ (W : World O E S) : List O → Nat → String → L E S String
  | [], _, acc => return acc
  | x :: l, i, acc => do
    let t ← op (W.typeRepr x)
    constTexts_ W l (i + 1) ((if 0 < i then acc ++ ", " else acc) ++ t)
/-- constevaluator_call() (:176-225) -/
def constCall_ (W : World O E S) (c : O) (args : List O) (kw : List (O × O)) : L E S O :=
  if kw.length ≠ 0 then fail "TypeError" "constevaluator.__call__() takes no keyword arguments"
  else do
    let format ← format_ W args
    withS fun s =>
      if format = 4 then
        if W.isTuple (W.value c s) s = true then do
          let t ← constTexts_ W (W.items (W.value c s) s) 0 "("
          make (W.str (t ++ ")"))
        else do
          let t ← op (W.typeRepr (W.value c s))
          make (W.str t)
      else return W.value c s
/-- constevaluator_alloc() (:227-240) -/
def constAlloc_ (W : World O E S) (v : O) : L E S O := make (W.newConst v)

/-! ### Calls of typing, and other helpers -/
/-- call_typing_func_object() (:335-351) -/
def callTyping_ (W : World O E S) (name : String) (args : List O) : L E S O := do
  let m ← op (W.imp "typing")
  let f ← op (W.getAttrString m name)
  op (W.call f args)
/-- type_check() (:353-368) -/
def typeCheck_ [DecidableEq O] (W : World O E S) (x : O) (msg : String) : L E S O :=
  if x = W.none then return W.noneType else do
    let m ← make (W.str msg)
    callTyping_ W "_type_check" [x, m]
/-- make_union() (:370-388) -/
def makeUnion_ (W : World O E S) (a b : O) : L E S O := do
  let t ← make (W.newTuple [a, b])
  op (W.union t)
/-- caller() (:390-406) -/
def caller_ (W : World O E S) (s : S) : O := match W.frame s with
  | none => W.none
  | some none => W.none
  | some (some f) => match W.fnModule f s with | none => W.none | some m => m
/-- unpack() (:408-424) -/
def unpack_ (W : World O E S) (x : O) : L E S O := do
  let m ← op (W.imp "typing")
  let u ← op (W.getAttrString m "Unpack")
  op (W.getItem u x)
/-- unpack_iter() (:1534-1550) -/
def unpackIter_ (W : World O E S) (x : O) : L E S O := do
  let u ← unpack_ W x
  let t ← make (W.newTuple [u])
  op (W.iter t)

/-! ### Arguments, as the wrappers of Objects/clinic/typevarobject.c.h look at them; an argument that is left out is `none`. -/
/-- Is a flag that was given true? One that is left out is False, and nobody is asked. -/
def flag_ (W : World O E S) (x : Option O) : L E S Bool := match x with | none => return false | some x => op (W.isTrue x)
/-- The name has to be a str, or _PyArg_BadArgument() makes the exception. -/
def name_ [DecidableEq O] (W : World O E S) (fname : String) (x : O) : L E S Unit := withS fun s =>
  if W.isStr x s = true then return () else fail "TypeError" s!"{fname}() argument 'name' must be str, not {if x = W.none then "None" else cut 50 (W.tpName x s)}"

/-! ### TypeVar -/
/-- Py_XDECREF() of a field -/
def dropOpt_ (W : World O E S) (o : Option O) : L E S Unit := match o with | none => return () | some x => step (W.drop x)
/-- typevar_dealloc() (:473-493) -/
def typevarDealloc_ (W : World O E S) (x : O) : L E S Unit := withS fun s => do
  let v := W.tv x s
  step (W.drop v.name)
  dropOpt_ W v.bound
  dropOpt_ W v.evBound
  dropOpt_ W v.cons
  dropOpt_ W v.evCons
  dropOpt_ W v.dflt
  dropOpt_ W v.evDflt
  step (W.clearDict x)
  step (W.clearWeak x)
  step (W.free x)
/-- typevar_repr() (:525-536) -/
def typevarRepr_ (W : World O E S) (x : O) : L E S O := withS fun s =>
  if (W.tv x s).infer = true then return (W.tv x s).name
  else make (W.str ((if (W.tv x s).co = true then "+" else if (W.tv x s).contra = true then "-" else "~") ++ W.text (W.tv x s).name s))
/-- typevar_bound() (:546-559) -/
def typevarBound_ (W : World O E S) (x : O) : L E S O := withS fun s => match (W.tv x s).bound with
  | none => (match (W.tv x s).evBound with
    | none => return W.none
    | some e => do
      match ← try_ (W.callNoArgs e) with
      | .error er => do step fun s => W.putTv x { W.tv x s with bound := none } s; throwX (.out er)
      | .ok v => do step fun s => W.putTv x { W.tv x s with bound := some v } s; return v : L E S O)
  | some v => return v
/-- typevar_default() (:561-574) -/
def typevarDefault_ (W : World O E S) (x : O) : L E S O := withS fun s => match (W.tv x s).dflt with
  | none => (match (W.tv x s).evDflt with
    | none => return W.noDefault
    | some e => do
      match ← try_ (W.callNoArgs e) with
      | .error er => do step fun s => W.putTv x { W.tv x s with dflt := none } s; throwX (.out er)
      | .ok v => do step fun s => W.putTv x { W.tv x s with dflt := some v } s; return v : L E S O)
  | some v => return v
/-- typevar_constraints() (:576-589) -/
def typevarConstraints_ (W : World O E S) (x : O) : L E S O := withS fun s => match (W.tv x s).cons with
  | none => (match (W.tv x s).evCons with
    | none => make (W.newTuple [])
    | some e => do
      match ← try_ (W.callNoArgs e) with
      | .error er => do step fun s => W.putTv x { W.tv x s with cons := none } s; throwX (.out er)
      | .ok v => do step fun s => W.putTv x { W.tv x s with cons := some v } s; return v : L E S O)
  | some v => return v
/-- typevar_evaluate_bound() (:591-602) -/
def typevarEvBound_ (W : World O E S) (x : O) : L E S O := withS fun s => match (W.tv x s).evBound with
  | none => (match (W.tv x s).bound with | none => return W.none | some v => constAlloc_ W v : L E S O)
  | some e => return e
/-- typevar_evaluate_constraints() (:604-615) -/
def typevarEvConstraints_ (W : World O E S) (x : O) : L E S O := withS fun s => match (W.tv x s).evCons with
  | none => (match (W.tv x s).cons with | none => return W.none | some v => constAlloc_ W v : L E S O)
  | some e => return e
/-- typevar_evaluate_default() (:617-628) -/
def typevarEvDefault_ (W : World O E S) (x : O) : L E S O := withS fun s => match (W.tv x s).evDflt with
  | none => (match (W.tv x s).dflt with | none => return W.none | some v => constAlloc_ W v : L E S O)
  | some e => return e
/-- typevar_alloc() (:640-676) -/
def typevarAlloc_ (W : World O E S) (name : O) (bound evBound cons evCons dflt : Option O) (co contra infer : Bool) (module : Option O) : L E S O := do
  let x ← make (W.newTv ⟨name, bound, evBound, cons, evCons, dflt, none, co, contra, infer⟩)
  match module with
  | none => return x
  | some m => do op (W.setAttr x "__module__" m); return x
/-- typevar_new_impl() (:691-750) -/
def typevarNewImpl_ [DecidableEq O] (W : World O E S) (name : O) (constraints : List O) (bound dflt : O) (co contra infer : Bool) : L E S O :=
  if co = true ∧ contra = true then fail "ValueError" "Bivariant types are not supported."
  else if infer = true ∧ (co = true ∨ contra = true) then fail "ValueError" "Variance cannot be specified with infer_variance."
  else do
    let b ← (if bound = W.none then return none else some <$> typeCheck_ W bound "Bound must be a type." : L E S (Option O))
    if constraints.length = 1 then fail "TypeError" "A single constraint is not allowed"
    else if constraints.length = 0 then withS fun s => typevarAlloc_ W name b none none none (some dflt) co contra infer (some (caller_ W s))
    else if b ≠ none then fail "TypeError" "Constraints cannot be combined with bound=..."
    else do
      let c ← make (W.newTuple constraints)
      withS fun s => typevarAlloc_ W name b none (some c) none (some dflt) co contra infer (some (caller_ W s))
/-- typevar_new(): TypeVar(name, *constraints, bound=None, default=NoDefault, covariant=False, contravariant=False, infer_variance=False) -/
def typevarNew_ [DecidableEq O] (W : World O E S) (name : O) (constraints : List O) (bound dflt co contra infer : Option O) : L E S O := do
  name_ W "typevar" name
  let a ← flag_ W co
  let b ← flag_ W contra
  let c ← flag_ W infer
  typevarNewImpl_ W name constraints (bound.getD W.none) (dflt.getD W.noDefault) a b c
/-- typevar_typing_subst_impl() (:760-767) -/
def typevarSubst_ (W : World O E S) (x arg : O) : L E S O := callTyping_ W "_typevar_subst" [x, arg]
/-- typevar_typing_prepare_subst_impl() (:778-827) -/
def typevarPrepare_ [DecidableEq O] (W : World O E S) (x alias args : O) : L E S O := do
  let params ← op (W.getAttrString alias "__parameters__")
  let i ← op (W.seqIndex params x)
  let n ← op (W.seqLen args)
  let few : L E S O := do
    let t ← op (W.strOf alias)
    fail "TypeError" s!"Too few arguments for {t}; actual {n}, expected at least {i + 1}"
  if i < n then return args
  else if i = n then do
    let d ← typevarDefault_ W x
    if d ≠ W.noDefault then do
      let t ← make (W.newTuple [d])
      op (W.concat args t)
    else few
  else few
/-- typevar_reduce_impl() (:834-839) -/
def typevarReduce_ (W : World O E S) (x : O) : L E S O := withS fun s => return (W.tv x s).name
/-- typevar_has_default_impl() (:847-856) -/
def typevarHasDefault_ [DecidableEq O] (W : World O E S) (x : O) : L E S O := withS fun s =>
  if (W.tv x s).evDflt ≠ none ∨ ((W.tv x s).dflt ≠ some W.noDefault ∧ (W.tv x s).dflt ≠ none) then return W.ofBool true else return W.ofBool false
/-- typevar_mro_entries() (:858-864) -/
def typevarMro_ (_ : World O E S) (_ _ : O) : L E S O := fail "TypeError" "Cannot subclass an instance of TypeVar"

/-! ### ParamSpecArgs and ParamSpecKwargs -/
/-- paramspecattr_dealloc() (:952-965) -/
def attrDealloc_ (W : World O E S) (x : O) : L E S Unit := withS fun s => do
  step (W.drop (W.origin x s))
  step (W.clearWeak x)
  step (W.free x)
/-- paramspecattr_richcompare() (:983-995) -/
def attrCompare_ [DecidableEq O] (W : World O E S) (a b : O) (c : Cmp) : L E S O := withS fun s =>
  if W.typeOf a s ≠ W.typeOf b s then return W.notImpl
  else if c ≠ .eq ∧ c ≠ .ne then return W.notImpl
  else op (W.richCompare (W.origin a s) (W.origin b s) c)
/-- paramspecattr_new() (:1002-1012) -/
def attrNew_ (W : World O E S) (tp origin : O) : L E S O := make (W.newAttr tp origin)
/-- paramspecargs_repr() (:1014-1024) -/
def argsRepr_ [DecidableEq O] (W : World O E S) (x : O) : L E S O := withS fun s =>
  if W.typeOf (W.origin x s) s = W.paramspecType then make (W.str (W.text (W.ps (W.origin x s) s).name s ++ ".args"))
  else do
    let r ← op (W.repr (W.origin x s))
    make (W.str (r ++ ".args"))
/-- paramspecargs_new_impl() (:1036-1041) -/
def argsNew_ (W : World O E S) (type origin : O) : L E S O := attrNew_ W type origin
/-- paramspecargs_mro_entries() (:1043-1049) -/
def argsMro_ (_ : World O E S) (_ _ : O) : L E S O := fail "TypeError" "Cannot subclass an instance of ParamSpecArgs"
/-- paramspeckwargs_repr() (:1094-1105) -/
def kwargsRepr_ [DecidableEq O] (W : World O E S) (x : O) : L E S O := withS fun s =>
  if W.typeOf (W.origin x s) s = W.paramspecType then make (W.str (W.text (W.ps (W.origin x s) s).name s ++ ".kwargs"))
  else do
    let r ← op (W.repr (W.origin x s))
    make (W.str (r ++ ".kwargs"))
/-- paramspeckwargs_new_impl() (:1116-1121) -/
def kwargsNew_ (W : World O E S) (type origin : O) : L E S O := attrNew_ W type origin
/-- paramspeckwargs_mro_entries() (:1123-1129) -/
def kwargsMro_ (_ : World O E S) (_ _ : O) : L E S O := fail "TypeError" "Cannot subclass an instance of ParamSpecKwargs"

/-! ### ParamSpec -/
/-- paramspec_dealloc() (:1174-1191) -/
def paramspecDealloc_ (W : World O E S) (x : O) : L E S Unit := withS fun s => do
  let v := W.ps x s
  step (W.drop v.name)
  dropOpt_ W v.bound
  dropOpt_ W v.dflt
  dropOpt_ W v.evDflt
  step (W.clearDict x)
  step (W.clearWeak x)
  step (W.free x)
/-- paramspec_repr() (:1217-1228) -/
def paramspecRepr_ (W : World O E S) (x : O) : L E S O := withS fun s =>
  if (W.ps x s).infer = true then return (W.ps x s).name
  else make (W.str ((if (W.ps x s).co = true then "+" else if (W.ps x s).contra = true then "-" else "~") ++ W.text (W.ps x s).name s))
/-- paramspec_args() (:1239-1244) -/
def paramspecArgs_ (W : World O E S) (x : O) : L E S O := attrNew_ W W.argsType x
/-- paramspec_kwargs() (:1246-1251) -/
def paramspecKwargs_ (W : World O E S) (x : O) : L E S O := attrNew_ W W.kwargsType x
/-- paramspec_default() (:1253-1266) -/
def paramspecDefault_ (W : World O E S) (x : O) : L E S O := withS fun s => match (W.ps x s).dflt with
  | none => (match (W.ps x s).evDflt with
    | none => return W.noDefault
    | some e => do
      match ← try_ (W.callNoArgs e) with
      | .error er => do step fun s => W.putPs x { W.ps x s with dflt := none } s; throwX (.out er)
      | .ok v => do step fun s => W.putPs x { W.ps x s with dflt := some v } s; return v : L E S O)
  | some v => return v
/-- paramspec_evaluate_default() (:1268-1279) -/
def paramspecEvDefault_ (W : World O E S) (x : O) : L E S O := withS fun s => match (W.ps x s).evDflt with
  | none => (match (W.ps x s).dflt with | none => return W.none | some v => constAlloc_ W v : L E S O)
  | some e => return e
/-- paramspec_alloc() (:1289-1313) -/
def paramspecAlloc_ (W : World O E S) (name : O) (bound dflt : Option O) (co contra infer : Bool) (module : Option O) : L E S O := do
  let x ← make (W.newPs W.paramspecType ⟨name, bound, dflt, none, co, contra, infer⟩)
  match module with
  | none => return x
  | some m => do op (W.setAttr x "__module__" m); return x
/-- paramspec_new_impl() (:1329-1352) -/
def paramspecNewImpl_ (W : World O E S) (name bound dflt : O) (co contra infer : Bool) : L E S O :=
  if co = true ∧ contra = true then fail "ValueError" "Bivariant types are not supported."
  else if infer = true ∧ (co = true ∨ contra = true) then fail "ValueError" "Variance cannot be specified with infer_variance."
  else withS fun s => paramspecAlloc_ W name (some bound) (some dflt) co contra infer (some (caller_ W s))
/-- paramspec_new(): ParamSpec(name, *, bound=None, default=NoDefault, covariant=False, contravariant=False, infer_variance=False) -/
def paramspecNew_ [DecidableEq O] (W : World O E S) (name : O) (bound dflt co contra infer : Option O) : L E S O := do
  name_ W "paramspec" name
  let a ← flag_ W co
  let b ← flag_ W contra
  let c ← flag_ W infer
  paramspecNewImpl_ W name (bound.getD W.none) (dflt.getD W.noDefault) a b c
/-- paramspec_typing_subst_impl() (:1363-1370) -/
def paramspecSubst_ (W : World O E S) (x arg : O) : L E S O := callTyping_ W "_paramspec_subst" [x, arg]
/-- paramspec_typing_prepare_subst_impl() (:1380-1390) -/
def paramspecPrepare_ (W : World O E S) (x alias args : O) : L E S O := callTyping_ W "_paramspec_prepare_subst" [x, alias, args]
/-- paramspec_reduce_impl() (:1397-1402) -/
def paramspecReduce_ (W : World O E S) (x : O) : L E S O := withS fun s => return (W.ps x s).name
/-- paramspec_has_default_impl() (:1409-1418) -/
def paramspecHasDefault_ [DecidableEq O] (W : World O E S) (x : O) : L E S O := withS fun s =>
  if (W.ps x s).evDflt ≠ none ∨ ((W.ps x s).dflt ≠ some W.noDefault ∧ (W.ps x s).dflt ≠ none) then return W.ofBool true else return W.ofBool false
/-- paramspec_mro_entries() (:1420-1426) -/
def paramspecMro_ (_ : World O E S) (_ _ : O) : L E S O := fail "TypeError" "Cannot subclass an instance of ParamSpec"

/-! ### TypeVarTuple -/
/-- typevartuple_dealloc() (:1516-1532) -/
def tvtDealloc_ (W : World O E S) (x : O) : L E S Unit := withS fun s => do
  let v := W.ps x s
  step (W.drop v.name)
  dropOpt_ W v.bound
  dropOpt_ W v.dflt
  dropOpt_ W v.evDflt
  step (W.clearDict x)
  step (W.clearWeak x)
  step (W.free x)
/-- typevartuple_repr() (:1552-1563) -/
def tvtRepr_ (W : World O E S) (x : O) : L E S O := withS fun s =>
  if (W.ps x s).infer = true then return (W.ps x s).name
  else make (W.str ((if (W.ps x s).co = true then "+" else if (W.ps x s).contra = true then "-" else "~") ++ W.text (W.ps x s).name s))
/-- typevartuple_alloc() (:1574-1599) -/
def tvtAlloc_ (W : World O E S) (name : O) (bound dflt : Option O) (co contra infer : Bool) (module : Option O) : L E S O := do
  let x ← make (W.newPs W.tvtType ⟨name, bound, dflt, none, co, contra, infer⟩)
  match module with
  | none => return x
  | some m => do op (W.setAttr x "__module__" m); return x
/-- typevartuple_impl() (:1615-1638) -/
def tvtImpl_ (W : World O E S) (name bound : O) (co contra infer : Bool) (dflt : O) : L E S O :=
  if co = true ∧ contra = true then fail "ValueError" "Bivariant types are not supported."
  else if infer = true ∧ (co = true ∨ contra = true) then fail "ValueError" "Variance cannot be specified with infer_variance."
  else withS fun s => tvtAlloc_ W name (some bound) (some dflt) co contra infer (some (caller_ W s))
/-- typevartuple(): TypeVarTuple(name, *, bound=None, covariant=False, contravariant=False, infer_variance=False, default=NoDefault) -/
def tvtNew_ [DecidableEq O] (W : World O E S) (name : O) (bound co contra infer dflt : Option O) : L E S O := do
  name_ W "typevartuple" name
  let a ← flag_ W co
  let b ← flag_ W contra
  let c ← flag_ W infer
  tvtImpl_ W name (bound.getD W.none) a b c (dflt.getD W.noDefault)
/-- typevartuple_typing_subst_impl() (:1648-1654) -/
def tvtSubst_ (_ : World O E S) (_ _ : O) : L E S O := fail "TypeError" "Substitution of bare TypeVarTuple is not supported"
/-- typevartuple_typing_prepare_subst_impl() (:1664-1674) -/
def tvtPrepare_ (W : World O E S) (x alias args : O) : L E S O := callTyping_ W "_typevartuple_prepare_subst" [x, alias, args]
/-- typevartuple_reduce_impl() (:1681-1686) -/
def tvtReduce_ (W : World O E S) (x : O) : L E S O := withS fun s => return (W.ps x s).name
/-- typevartuple_has_default_impl() (:1694-1703) -/
def tvtHasDefault_ [DecidableEq O] (W : World O E S) (x : O) : L E S O := withS fun s =>
  if (W.ps x s).evDflt ≠ none ∨ ((W.ps x s).dflt ≠ some W.noDefault ∧ (W.ps x s).dflt ≠ none) then return W.ofBool true else return W.ofBool false
/-- typevartuple_mro_entries() (:1705-1711) -/
def tvtMro_ (_ : World O E S) (_ _ : O) : L E S O := fail "TypeError" "Cannot subclass an instance of TypeVarTuple"
/-- typevartuple_default() (:1737-1750) -/
def tvtDefault_ (W : World O E S) (x : O) : L E S O := withS fun s => match (W.ps x s).dflt with
  | none => (match (W.ps x s).evDflt with
    | none => return W.noDefault
    | some e => do
      match ← try_ (W.callNoArgs e) with
      | .error er => do step fun s => W.putPs x { W.ps x s with dflt := none } s; throwX (.out er)
      | .ok v => do step fun s => W.putPs x { W.ps x s with dflt := some v } s; return v : L E S O)
  | some v => return v
/-- typevartuple_evaluate_default() (:1752-1763) -/
def tvtEvDefault_ (W : World O E S) (x : O) : L E S O := withS fun s => match (W.ps x s).evDflt with
  | none => (match (W.ps x s).dflt with | none => return W.none | some v => constAlloc_ W v : L E S O)
  | some e => return e

/-! ### What the compiler calls for `def f[T: int, *Ts = X, **P]()` -/
/-- _Py_make_typevar() (:1844-1849) -/
def makeTypevar_ (W : World O E S) (name : O) (evBound evCons : Option O) : L E S O := typevarAlloc_ W name none evBound none evCons none false false true none
/-- _Py_make_paramspec() (:1851-1856) -/
def makeParamspec_ (W : World O E S) (v : O) : L E S O := paramspecAlloc_ W v none none false false true none
/-- _Py_make_typevartuple() (:1858-1863) -/
def makeTvt_ (W : World O E S) (v : O) : L E S O := tvtAlloc_ W v none none false false true none
/-- get_type_param_default() (:1865-1881) -/
def paramDefault_ [DecidableEq O] (W : World O E S) (x : O) : L E S O := withS fun s =>
  if W.typeOf x s = W.typevarType then typevarDefault_ W x
  else if W.typeOf x s = W.paramspecType then paramspecDefault_ W x
  else if W.typeOf x s = W.tvtType then tvtDefault_ W x
  else do
    let r ← op (W.repr x)
    fail "TypeError" s!"Expected a type param, got {r}"
/-- _Py_set_typeparam_default() (:2449-2468) -/
def setDefault_ [DecidableEq O] (W : World O E S) (x e : O) : L E S O := withS fun s =>
  if W.typeOf x s = W.typevarType then do step (W.putTv x { W.tv x s with evDflt := some e }); return x
  else if W.typeOf x s = W.paramspecType then do step (W.putPs x { W.ps x s with evDflt := some e }); return x
  else if W.typeOf x s = W.tvtType then do step (W.putPs x { W.ps x s with evDflt := some e }); return x
  else do
    let r ← op (W.repr x)
    fail "TypeError" s!"Expected a type param, got {r}"

end PyLean.CoreLibs.Tva

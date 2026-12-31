import PyLean.CoreLibs.Gal.Fix

/-! Objects/genericaliasobject.c, CPython 3.15.2: types.GenericAlias, as it is written, and _Py_typing_type_repr() of Objects/typevarobject.c -/

namespace PyLean.CoreLibs.Gal

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt
open PyLean.CoreLibs.Cvar (step)

variable {A O E S α β : Type}

/-- gaobject: params is NULL (`none`) until somebody asks; vector says that the field vectorcall is ga_vectorcall. -/
structure Ga (O : Type) where
  origin : O
  args : O
  params : Option O
  starred : Bool
  vector : Bool
  deriving DecidableEq

structure World (O E S : Type) where
  /-- PyType_Check(), PyTuple_Check(), PyList_Check(), PyList_CheckExact(), PyUnicode_Check(), _PyGenericAlias_Check(), and whether the type of the object has tp_iter -/
  isType : O → S → Bool
  isTuple : O → S → Bool
  isList : O → S → Bool
  exactList : O → S → Bool
  isStr : O → S → Bool
  isAlias : O → S → Bool
  hasIter : O → S → Bool
  /-- PyVectorcall_Function() is not NULL -/
  hasVector : O → S → Bool
  none : O
  noneType : O
  ellipsis : O
  notImpl : O
  tupleType : O
  aliasType : O
  ofBool : Bool → O
  /-- the text of a str; the items that a tuple or a list has got; Py_TYPE() -/
  text : O → S → String
  items : O → S → List O
  typeOf : O → S → O
  newTuple : List O → S → O × S
  newList : List O → S → O × S
  str : String → S → O × S
  /-- the fields of an alias, a new alias of this type (tp_alloc), and the writing of parameters -/
  alias : O → S → Ga O
  newAlias : O → Ga O → S → O × S
  putParams : O → O → S → S
  /-- the field obj of an iterator, a new iterator, and the writing of this field -/
  iter : O → S → Option O
  newIter : O → S → O × S
  putIter : O → Option O → S → S
  /-- Py_EnterRecursiveCall() below so many calls of _Py_make_parameters() -/
  enter : Nat → Op E S Unit
  /-- PyObject_HasAttrWithError(), PyObject_GetOptionalAttr() -/
  hasAttr : O → String → Op E S Bool
  getOpt : O → String → Op E S (Option O)
  /-- PyObject_GetAttr(), PyObject_GenericGetAttr(), PyObject_SetAttr() -/
  getAttr : O → O → Op E S O
  generic : O → O → Op E S O
  setAttr : O → String → O → Op E S Unit
  /-- PyErr_ExceptionMatches() with this class of builtins -/
  matches_ : E → String → Bool
  repr : O → Op E S String
  strOf : O → Op E S String
  /-- the name for %T -/
  tname : O → S → String
  isTrue : O → Op E S Bool
  /-- The items that PySequence_Tuple() and PySequence_Fast() get: those of a list or a tuple, without a call; a subclass is iterated. -/
  seq : O → Op E S (List O)
  /-- PyObject_CallFunction() and PyObject_CallOneArg() with these arguments; PyObject_Call(); PyObject_Vectorcall() with the arguments, nargsf and kwnames; PyObject_GetItem() -/
  call : O → List O → Op E S O
  callKw : O → O → Option O → Op E S O
  callVec : O → List O → Nat → Option O → Op E S O
  getItem : O → O → Op E S O
  hash : O → Op E S Int
  /-- the truth of `==` for two that are not one object, and PyObject_RichCompare(a, b, Py_EQ) -/
  eq : O → O → Op E S Bool
  richEq : O → O → Op E S O
  /-- PyObject_Dir(), which gives a list, PySequence_Contains() and PyList_Append() for it; _PyEval_GetBuiltin() -/
  dir : O → Op E S O
  contains : O → O → Op E S Bool
  append : O → O → S → S
  builtin : String → Op E S O
  /-- FT_CLEAR_WEAKREFS(), a reference that is vals back, tp_free() -/
  clearWeak : O → S → S
  drop : O → S → S
  free : O → S → S

/-! ### Texts -/
/-- _Py_typing_type_repr() (Objects/typevarobject.c:268-332) -/
def typeRepr_ [DecidableEq O] (W : World O E S) (p : O) : L E S String :=
  if p = W.ellipsis then return "..."
  else if p = W.noneType then return "None"
  else do
    let o ← op (W.hasAttr p "__origin__")
    let both ← (if o = true then op (W.hasAttr p "__args__") else pure false : L E S Bool)
    if both = true then op (W.repr p)
    else do
      match ← op (W.getOpt p "__qualname__") with
      | none => op (W.repr p)
      | some q => do
        match ← op (W.getOpt p "__module__") with
        | none => op (W.repr p)
        | some m =>
          if m = W.none then op (W.repr p)
          else withS fun s => if W.isStr m s = true ∧ W.text m s = "builtins" then op (W.strOf q)
          else do
            let a ← op (W.strOf m)
            let b ← op (W.strOf q)
            return a ++ "." ++ b
/-- The loop of ga_repr_items_list() (:66-81) from item i on, with this many items to come by the length of before; the list can be another one behind each text. -/
def listTexts_ [DecidableEq O] (W : World O E S) (p : O) : Nat → Nat → String → L E S String
  | 0, _, acc => return acc
  | n + 1, i, acc => withS fun s =>
    match (W.items p s)[i]? with
    | none => fail "IndexError" "list index out of range"
    | some x => do
      let t ← typeRepr_ W x
      listTexts_ W p n (i + 1) ((if 0 < i then acc ++ ", " else acc) ++ t)
/-- ga_repr_items_list() (:56-88): what is behind acc in the writer -/
def reprList_ [DecidableEq O] (W : World O E S) (p : O) (acc : String) : L E S String := withS fun s => do
  let t ← listTexts_ W p (W.items p s).length 0 (acc ++ "[")
  return t ++ "]"
/-- The loop of ga_repr() (:115-132) -/
def argTexts_ [DecidableEq O] (W : World O E S) : List O → Nat → String → L E S String
  | [], _, acc => return acc
  | p :: l, i, acc => do
    let acc := if 0 < i then acc ++ ", " else acc
    let acc ← withS fun s => (if W.exactList p s = true then reprList_ W p acc else (typeRepr_ W p >>= fun t => pure (acc ++ t)) : L E S String)
    argTexts_ W l (i + 1) acc
/-- ga_repr() (:91-146) -/
def repr_ [DecidableEq O] (W : World O E S) (a : O) : L E S String := withS fun s => do
  let acc := if (W.alias a s).starred = true then "*" else ""
  let t ← typeRepr_ W (W.alias a s).origin
  let r ← argTexts_ W (W.items (W.alias a s).args s) 0 (acc ++ t ++ "[")
  let r := if (W.items (W.alias a s).args s).length = 0 then r ++ "()" else r
  return r ++ "]"

/-! ### Tuples that are being filled: `none` is a place with NULL. A write behind the end is lost. -/
abbrev Buf (O : Type) := List (Option O)
def buf (n : Nat) : Buf O := List.replicate n none
def resize (b : Buf O) (n : Nat) : Buf O := b.take n ++ List.replicate (n - b.length) none
/-- The tuple is vals to somebody; one with a NULL in it is a mark that no call reaches. -/
def seal_ (W : World O E S) (b : Buf O) : L E S O := match b.mapM id with | some l => make (W.newTuple l) | none => fail "NOT REACHED" "NULL in a tuple"
/-- tuple_index() (:150-158), the loop from i on -/
def indexFrom_ [DecidableEq O] (b : Buf O) (len : Nat) (x : O) : Nat → Nat → Int
  | 0, _ => -1
  | n + 1, i => if i < len then (if b[i]? = some (some x) then i else indexFrom_ b len x n (i + 1)) else -1
def tupleIndex_ [DecidableEq O] (b : Buf O) (len : Nat) (x : O) : Int := indexFrom_ b len x len 0
/-- tuple_add() (:161-168) -/
def tupleAdd_ [DecidableEq O] (b : Buf O) (len : Nat) (x : O) : Buf O × Nat := if tupleIndex_ b len x < 0 then (b.set len (some x), 1) else (b, 0)
/-- The loop of tuple_extend() (:179-182) -/
def writes (b : Buf O) (at_ : Nat) : List O → Nat → Buf O
  | [], _ => b
  | x :: l, i => writes (b.set (at_ + i) (some x)) at_ l (i + 1)
/-- tuple_extend() (:171-184); `none`: the new size is below 0, which _PyTuple_Resize() refuses. -/
def tupleExtend_ (b : Buf O) (at_ : Nat) (src : List O) : Option (Buf O × Nat) :=
  if b.length + src.length = 0 then none else some (writes (resize b (b.length + src.length - 1)) at_ src 0, at_ + src.length)
def extend_ (b : Buf O) (at_ : Nat) (src : List O) : L E S (Buf O × Nat) := match tupleExtend_ b at_ src with
  | some r => return r
  | none => fail "SystemError" "bad argument to internal function"

/-! ### _Py_make_parameters() (:187-270) -/
/-- :246-249 -/
def addAll_ [DecidableEq O] (b : Buf O) (i : Nat) : List O → Buf O × Nat
  | [] => (b, i)
  | x :: l => addAll_ (tupleAdd_ b i x).1 (i + (tupleAdd_ b i x).2) l
/-- The loop (:211-253): iarg is the number of the argument, b the tuple of size len = b.length, ip = iparam. again is the call of the function itself. -/
def findParams_ [DecidableEq O] (W : World O E S) (again : O → L E S O) : List O → Nat → Buf O → Nat → L E S (Buf O × Nat)
  | [], _, b, ip => return (b, ip)
  | t :: l, iarg, b, ip => withS fun s =>
    if W.isType t s = true then findParams_ W again l (iarg + 1) b ip
    else do
      let r ← op (W.hasAttr t "__typing_subst__")
      if r = true then findParams_ W again l (iarg + 1) (tupleAdd_ b ip t).1 (ip + (tupleAdd_ b ip t).2)
      else do
        let sub ← op (W.getOpt t "__parameters__")
        let sub ← withS fun s => if sub = none ∧ (W.isTuple t s = true ∨ W.isList t s = true) then (again t >>= fun p => pure (some p)) else pure sub
        match sub with
        | none => findParams_ W again l (iarg + 1) b ip
        | some p => withS fun s => if W.isTuple p s = true then
            let len2 := (W.items p s).length
            let needed : Int := (len2 : Int) - 1 - ((iarg : Int) - ip)
            let b := if 0 < needed then resize b (b.length + needed.toNat) else b
            findParams_ W again l (iarg + 1) (addAll_ b ip (W.items p s)).1 (addAll_ b ip (W.items p s)).2
          else findParams_ W again l (iarg + 1) b ip
def makeBody [DecidableEq O] (W : World O E S) (again : Nat × O → L E S O) (a : Nat × O) : L E S O := do
  op (W.enter a.1)
  let l ← withS fun s => (if W.isList a.2 s = true then op (W.seq a.2) else pure (W.items a.2 s) : L E S (List O))
  let r ← findParams_ W (fun t => again (a.1 + 1, t)) l 0 (buf l.length) 0
  seal_ W (if r.2 < r.1.length then resize r.1 r.2 else r.1)

/-! ### Substitution -/
/-- subs_tvars() (:278-326), the loop (:295-319): params and args are what the tuples have. -/
def pick_ [DecidableEq O] (W : World O E S) (params args : List O) : List O → Buf O → Nat → L E S (Buf O)
  | [], b, _ => return b
  | x :: l, b, j => withS fun s =>
    let i := tupleIndex_ (params.map some) params.length x
    let arg := if 0 ≤ i then args.getD i.toNat W.none else x
    if 0 ≤ i ∧ W.hasIter (params.getD i.toNat W.none) s = true ∧ W.isTuple arg s = true then do
      let r ← extend_ b j (W.items arg s)
      pick_ W params args l r.1 r.2
    else pick_ W params args l (b.set j (some arg)) (j + 1)
def subsTvars_ [DecidableEq O] (W : World O E S) (obj : O) (params args : List O) : L E S O := do
  match ← op (W.getOpt obj "__parameters__") with
  | none => return obj
  | some p => withS fun s =>
    if W.isTuple p s = true ∧ (W.items p s).length ≠ 0 then do
      let b ← pick_ W params args (W.items p s) (buf (W.items p s).length) 0
      let t ← seal_ W b
      op (W.getItem obj t)
    else return obj
/-- _is_unpacked_typevartuple() (:329-341) -/
def isUnpacked_ (W : World O E S) (x : O) : L E S Bool := withS fun s =>
  if W.isType x s = true then return false
  else do
    match ← op (W.getOpt x "__typing_is_unpacked_typevartuple__") with
    | none => return false
    | some t => op (W.isTrue t)
/-- _unpacked_tuple_args() (:344-365); `none` is NULL without an exception. -/
def unpackedArgs_ [DecidableEq O] (W : World O E S) (x : O) : L E S (Option O) := withS fun s =>
  if W.isAlias x s = true ∧ (W.alias x s).starred = true ∧ (W.alias x s).origin = W.tupleType then return some (W.alias x s).args
  else do
    match ← op (W.getOpt x "__typing_unpacked_tuple_args__") with
    | none => return none
    | some r => if r = W.none then return none else return some r
/-- _unpack_args() (:368-407), the loop (:378-402); acc is the list newargs. -/
def flat_ [DecidableEq O] (W : World O E S) : List O → List O → L E S (List O)
  | [], acc => return acc
  | x :: l, acc => withS fun s =>
    if W.isType x s = true then flat_ W l (acc ++ [x])
    else do
      match ← unpackedArgs_ W x with
      | none => flat_ W l (acc ++ [x])
      | some r => withS fun s =>
        if W.isTuple r s = true ∧ ¬(W.items r s).getLast? = some W.ellipsis then do
          let m ← op (W.seq r)
          flat_ W l (acc ++ m)
        else flat_ W l (acc ++ [x])
def unpackArgs_ [DecidableEq O] (W : World O E S) (item : O) : L E S O := withS fun s => do
  let l ← flat_ W (if W.isTuple item s = true then W.items item s else [item]) []
  make (W.newTuple l)
/-- The first loop of _Py_subs_parameters() (:423-446) -/
def prepare_ [DecidableEq O] (W : World O E S) (self : O) : List O → O → L E S O
  | [], item => return item
  | p :: l, item => do
    match ← op (W.getOpt p "__typing_prepare_subst__") with
    | none => prepare_ W self l item
    | some f =>
      if f = W.none then prepare_ W self l item
      else do
        let a ← withS fun s => (if W.isTuple item s = true then pure item else make (W.newTuple [item]) : L E S O)
        let item ← op (W.call f [self, a])
        prepare_ W self l item
/-- What comes in the place of an argument that is no class, tuple or list (:523-549) -/
def value_ [DecidableEq O] (W : World O E S) (params vals : List O) (x : O) : L E S O := do
  match ← op (W.getOpt x "__typing_subst__") with
  | some f =>
    if tupleIndex_ (params.map some) params.length x < 0 then do
      let r ← op (W.repr x)
      fail "TypeError" s!"argument {r} with __typing_subst__ was not found in __parameters__"
    else op (W.call f [vals.getD (tupleIndex_ (params.map some) params.length x).toNat W.none])
  | none => subsTvars_ W x params vals
/-- The second loop (:483-574): vals are the values of the parameters, args0 the arguments again, j = jarg. -/
def replace_ [DecidableEq O] (W : World O E S) (again : O → L E S O) (params vals : List O) : List O → Buf O → Nat → L E S (Buf O)
  | [], b, _ => return b
  | x :: l, b, j => withS fun s =>
    if W.isType x s = true then replace_ W again params vals l (b.set j (some x)) (j + 1)
    else if W.isTuple x s = true ∨ W.isList x s = true then do
      let t ← again x
      let t ← withS fun s => (if W.isTuple x s = true then pure t else make (W.newList (W.items t s)) : L E S O)
      replace_ W again params vals l (b.set j (some t)) (j + 1)
    else do
      let unpack ← isUnpacked_ W x
      let y ← value_ W params vals x
      if unpack = true then
        withS fun s => if W.isTuple y s = false then fail "TypeError" s!"expected __typing_subst__ of {W.tname x s} objects to return a tuple, not {W.tname y s}"
        else do
          let r ← extend_ b j (W.items y s)
          replace_ W again params vals l r.1 r.2
      else replace_ W again params vals l (b.set j (some y)) (j + 1)
def much (n m : Nat) : String := if n > m then "many" else "few"
/-- _Py_subs_parameters() (:410-582): the arguments are args and item, self and parameters stay. -/
def subsBody [DecidableEq O] (W : World O E S) (self parameters : O) (again : O × O → L E S O) (a : O × O) : L E S O := withS fun s =>
  if (W.items parameters s).length = 0 then do
    let r ← op (W.repr self)
    fail "TypeError" s!"{r} is not a generic class"
  else do
    let params := W.items parameters s
    let item ← unpackArgs_ W a.2
    let item ← prepare_ W self params item
    withS fun s => do
      let vals := if W.isTuple item s = true then W.items item s else [item]
      if vals.length ≠ params.length then do
        let r ← op (W.repr self)
        fail "TypeError" s!"Too {much vals.length params.length} arguments for {r}; actual {vals.length}, expected {params.length}"
      else do
        let l ← withS fun s => (if W.isList a.1 s = true then op (W.seq a.1) else pure (W.items a.1 s) : L E S (List O))
        let b ← replace_ W (fun x => again (x, item)) params vals l (buf l.length) 0
        seal_ W b

/-! The calls inside only go on: what the body of a function gives with a call that ends, it gives. -/
section
variable [DecidableEq O] {W : World O E S}
theorem find_le {p q : O → L E S O} (h : ∀ a, Le (p a) (q a)) : ∀ l i b ip, Le (findParams_ W p l i b ip) (findParams_ W q l i b ip)
  | [], _, _, _ => .refl
  | t :: l, i, b, ip => .withS fun s => .ite (find_le h l _ _ _) (.bind .refl fun r => .ite (find_le h l _ _ _) (.bind .refl fun sub => .bind (.withS fun s => .ite (.bind (h t) fun _ => .refl) .refl) fun sub => by
      cases sub with
      | none => exact find_le h l _ _ _
      | some p => exact .withS fun s => .ite (find_le h l _ _ _) (find_le h l _ _ _)))
theorem make_grow : Grow (makeBody W) := fun _ _ h _ => .bind .refl fun _ => .bind .refl fun _ => .bind (find_le (fun _ => h _) _ _ _ _) fun _ => .refl
theorem replace_le {p q : O → L E S O} {ps g : List O} (h : ∀ a, Le (p a) (q a)) : ∀ l b j, Le (replace_ W p ps g l b j) (replace_ W q ps g l b j)
  | [], _, _ => .refl
  | x :: l, b, j => .withS fun s => .ite (replace_le h l _ _) (.ite (.bind (h x) fun _ => .bind .refl fun _ => replace_le h l _ _)
      (.bind .refl fun u => .bind .refl fun y => .ite (.withS fun s => .ite .refl (.bind .refl fun _ => replace_le h l _ _)) (replace_le h l _ _)))
theorem subs_grow {self ps : O} : Grow (subsBody W self ps) := fun _ _ h _ => .withS fun s => .ite .refl (.bind .refl fun _ => .bind .refl fun _ => .withS fun s => .ite .refl (.bind .refl fun _ => .bind (replace_le (fun _ => h _) _ _ _) fun _ => .refl))
end
/-- depth is the number of calls of the function around this one -/
def makeParams_ [DecidableEq O] (W : World O E S) (depth : Nat) (args : O) : L E S O := fix (makeBody W) make_grow (depth, args)
def subs_ [DecidableEq O] (W : World O E S) (self args parameters item : O) : L E S O := fix (subsBody W self parameters) subs_grow (args, item)

/-! ### The type -/
/-- setup_ga() (:906-930): the fields of the new alias -/
def setup_ (W : World O E S) (origin args : O) : L E S (Ga O) := withS fun s => do
  let args ← (if W.isTuple args s = false then make (W.newTuple [args]) else pure args : L E S O)
  withS fun s => return ⟨origin, args, none, false, W.hasVector origin s⟩
/-- Py_GenericAlias() (:1092-1104) -/
def generic_ (W : World O E S) (origin args : O) : L E S O := do
  let g ← setup_ W origin args
  make (W.newAlias W.aliasType g)
/-- The same, and starred is written into the new alias, which nobody else has. -/
def genericStar_ (W : World O E S) (origin args : O) (starred : Bool) : L E S O := do
  let g ← setup_ W origin args
  make (W.newAlias W.aliasType { g with starred := starred })
/-- ga_new() (:933-952) -/
def new_ (W : World O E S) (type : O) (args : List O) (kwds : List (String × O)) : L E S O :=
  if kwds.length ≠ 0 then fail "TypeError" "GenericAlias() takes no keyword arguments"
  else match args with
    | [origin, arguments] => do
      let g ← setup_ W origin arguments
      make (W.newAlias type g)
    | _ => fail "TypeError" s!"GenericAlias expected 2 arguments, got {args.length}"
/-- ga_parameters_lock_held() (:863-874) -/
def paramsHeld_ [DecidableEq O] (W : World O E S) (a : O) : L E S O := withS fun s => match (W.alias a s).params with
  | some p => return p
  | none => do
    let p ← makeParams_ W 0 (W.alias a s).args
    step (W.putParams a p)
    return p
/-- ga_parameters() (:877-884) -/
def parameters_ [DecidableEq O] (W : World O E S) (a : O) : L E S O := paramsHeld_ W a
/-- ga_unpacked_tuple_args() (:887-894) -/
def tupleArgs_ [DecidableEq O] (W : World O E S) (a : O) : L E S O := withS fun s =>
  if (W.alias a s).starred = true ∧ (W.alias a s).origin = W.tupleType then return (W.alias a s).args else return W.none
/-- ga_getitem() (:596-623) -/
def getitem_ [DecidableEq O] (W : World O E S) (a item : O) : L E S O := do
  let p ← paramsHeld_ W a
  let new ← withS fun s => subs_ W a (W.alias a s).args p item
  withS fun s => genericStar_ W (W.alias a s).origin new (W.alias a s).starred
/-- `^` of two Py_hash_t -/
def xor64 (a b : Int) : Int := (BitVec.ofInt 64 a ^^^ BitVec.ofInt 64 b).toInt
/-- ga_hash() (:630-643); -1 as an answer is an exception that nobody has set. -/
def hash_ (W : World O E S) (a : O) : L E S Int := do
  let h0 ← withS fun s => op (W.hash (W.alias a s).origin)
  let h1 ← withS fun s => op (W.hash (W.alias a s).args)
  return xor64 h0 h1
/-- set_orig_class() (:646-660) with an object -/
def origClass_ (W : World O E S) (obj self : O) : L E S O := do
  match ← try_ (W.setAttr obj "__orig_class__" self) with
  | .ok _ => return obj
  | .error e => if W.matches_ e "AttributeError" = false ∧ W.matches_ e "TypeError" = false then throwX (.out e) else return obj
/-- ga_call() (:663-668), ga_vectorcall() (:671-677) -/
def call_ (W : World O E S) (a args : O) (kwds : Option O) : L E S O := do
  let obj ← withS fun s => op (W.callKw (W.alias a s).origin args kwds)
  origClass_ W obj a
def vectorcall_ (W : World O E S) (a : O) (args : List O) (nargsf : Nat) (kwnames : Option O) : L E S O := do
  let obj ← withS fun s => op (W.callVec (W.alias a s).origin args nargsf kwnames)
  origClass_ W obj a
def attrExceptions : List String := ["__class__", "__origin__", "__args__", "__unpacked__", "__parameters__", "__typing_unpacked_tuple_args__", "__mro_entries__", "__reduce_ex__", "__reduce__"]
def attrBlocked : List String := ["__bases__", "__copy__", "__deepcopy__"]
/-- ga_getattro() (:700-728) -/
def getattro_ (W : World O E S) (a name : O) : L E S O := withS fun s =>
  if W.isStr name s = true ∧ ¬W.text name s ∈ attrBlocked ∧ ¬W.text name s ∈ attrExceptions then op (W.getAttr (W.alias a s).origin name)
  else op (W.generic a name)
/-- ga_richcompare() with Py_EQ (:731-765) -/
def equal_ [DecidableEq O] (W : World O E S) (a b : O) : L E S O := withS fun s =>
  if (W.alias a s).starred ≠ (W.alias b s).starred then return W.ofBool false
  else do
    let r ← (if (W.alias a s).origin = (W.alias b s).origin then pure true else op (W.eq (W.alias a s).origin (W.alias b s).origin) : L E S Bool)
    if r = false then return W.ofBool false else withS fun s => op (W.richEq (W.alias a s).args (W.alias b s).args)
def compare_ [DecidableEq O] (W : World O E S) (a b : O) (c : Cmp) : L E S O := withS fun s =>
  if W.isAlias b s = false ∨ (c ≠ .eq ∧ c ≠ .ne) then return W.notImpl
  else if c = .ne then do
    let r ← equal_ W a b
    if r = W.ofBool true then return W.ofBool false else return W.ofBool true
  else equal_ W a b
/-- ga_mro_entries() (:768-772), ga_instancecheck() (:775-780), ga_subclasscheck() (:783-788) -/
def mroEntries_ (W : World O E S) (a _args : O) : L E S O := withS fun s => make (W.newTuple [(W.alias a s).origin])
def instancecheck_ (_W : World O E S) (_a _x : O) : L E S O := fail "TypeError" "isinstance() argument 2 cannot be a parameterized generic"
def subclasscheck_ (_W : World O E S) (_a _x : O) : L E S O := fail "TypeError" "issubclass() argument 2 cannot be a parameterized generic"
/-- ga_iter() (:1052-1060) -/
def iter_ (W : World O E S) (a : O) : L E S O := make (W.newIter a)
/-- ga_reduce() (:791-806) -/
def reduce_ (W : World O E S) (a : O) : L E S O := withS fun s =>
  if (W.alias a s).starred = true then do
    let t ← generic_ W (W.alias a s).origin (W.alias a s).args
    let i ← iter_ W t
    let n ← op (W.builtin "next")
    let u ← make (W.newTuple [i])
    make (W.newTuple [n, u])
  else do
    let u ← make (W.newTuple [(W.alias a s).origin, (W.alias a s).args])
    make (W.newTuple [W.typeOf a s, u])
/-- The loop of ga_dir() (:819-836) -/
def dirAdd_ (W : World O E S) (d : O) : List String → L E S O
  | [] => return d
  | n :: l => do
    let e ← make (W.str n)
    let r ← op (W.contains d e)
    if r = true then dirAdd_ W d l
    else do
      step (W.append d e)
      dirAdd_ W d l
/-- ga_dir() (:809-844) -/
def dir_ (W : World O E S) (a : O) : L E S O := do
  let d ← withS fun s => op (W.dir (W.alias a s).origin)
  dirAdd_ W d attrExceptions
/-- ga_dealloc() (:33-43) -/
def dealloc_ (W : World O E S) (a : O) : L E S Unit := do
  step (W.clearWeak a)
  withS fun s => do
    step (W.drop (W.alias a s).origin)
    step (W.drop (W.alias a s).args)
    (match (W.alias a s).params with | none => return () | some x => step (W.drop x) : L E S Unit)
  step (W.free a)
/-- ga_iternext() (:959-979) -/
def iternext_ (W : World O E S) (i : O) : L E S O := withS fun s => do
  step (W.putIter i none)
  match W.iter i s with
  | none => fail "StopIteration" ""
  | some a => withS fun s => genericStar_ W (W.alias a s).origin (W.alias a s).args true
/-- ga_iter_reduce() (:1007-1029) -/
def iterReduce_ (W : World O E S) (i : O) : L E S O := do
  let f ← op (W.builtin "iter")
  withS fun s => do
    let x ← (match W.iter i s with | some a => pure a | none => make (W.newTuple []) : L E S O)
    let u ← make (W.newTuple [x])
    make (W.newTuple [f, u])
end PyLean.CoreLibs.Gal

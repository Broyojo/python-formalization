import PyLean.CoreLibs.Uni.Proofs

/-! Three small files, CPython 3.15.2, as they are written: cells (Objects/cellobject.c), reversed (Objects/enumobject.c) and types.SimpleNamespace (Objects/namespaceobject.c) -/

namespace PyLean.CoreLibs.Sml

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt
open PyLean.CoreLibs.Cvar (step)

variable {O E S α β : Type}

/-- reversedobject: seq is NULL (`none`) for an iterator that is used up. -/
structure Rev (O : Type) where
  index : Int
  seq : Option O
  deriving DecidableEq

structure World (O E S : Type) where
  notImpl : O
  none : O
  ofBool : Bool → O
  /-- Py_TYPE(), its tp_name, _PyType_Name() of it, the name for %T, and the address for %p -/
  typeOf : O → S → O
  tpName : O → S → String
  shortName : O → S → String
  fullName : O → S → String
  addr : O → S → String
  newTuple : List O → S → O × S
  int : Int → S → O × S
  /-- PyObject_RichCompare() and PyObject_Repr() -/
  richCmp : O → O → Cmp → Op E S O
  repr : O → Op E S String
  /-- PyCell_Check(), the field ob_ref, and the writing of it -/
  isCell : O → S → Bool
  cell : O → S → Option O
  putCell : O → Option O → S → S
  /-- _PyObject_LookupSpecial() for `__reversed__`, and _PyObject_CallNoArgs() -/
  special : O → Op E S (Option O)
  callNo : O → Op E S O
  /-- PySequence_Check(), PySequence_Size() and PySequence_GetItem() of an object, PyLong_AsSsize_t() -/
  isSeq : O → S → Bool
  size : O → Op E S Int
  getItem : O → Int → Op E S O
  asSsize : O → Op E S Int
  /-- PyErr_ExceptionMatches() with this class of builtins -/
  matches_ : E → String → Bool
  /-- the fields of a reversed object, a new one of this type, and the writing of the fields -/
  rev : O → S → Rev O
  newRev : O → Rev O → S → O × S
  putRev : O → Rev O → S → S
  /-- types.SimpleNamespace, _PyNamespace_Check(), the field ns_dict, tp_alloc() of this type, and the writing of the field -/
  nsType : O
  isNs : O → S → Bool
  dict : O → S → O
  alloc : O → S → O × S
  putDict : O → O → S → S
  /-- PyDict_New(), PyDict_CheckExact(), dict(x), whether all keys are strings, PyDict_Update(), PyDict_Keys(), PyDict_GetItemRef() -/
  newDict : S → O × S
  exactDict : O → S → Bool
  toDict : O → Op E S O
  strKeys : O → S → Bool
  update : O → O → Op E S Unit
  keys : O → S → List O
  get : O → O → Op E S (Option O)
  isStr : O → S → Bool
  text : O → S → String
  /-- Py_ReprEnter(): true when the repr() of this object is being made; Py_ReprLeave() -/
  enter : O → Op E S Bool
  leave : O → S → S

def cut (n : Nat) (s : String) : String := String.ofList (cutUtf8 n s.toList)

/-! ### Objects/cellobject.c -/
/-- PyCell_Get() (:55-63) -/
def cellGet_ (W : World O E S) (c : O) : L E S (Option O) := withS fun s =>
  if W.isCell c s = false then fail "SystemError" "Objects/cellobject.c:59: bad argument to internal function" else return W.cell c s
/-- PyCell_Set() (:65-74) -/
def cellSet_ (W : World O E S) (c : O) (v : Option O) : L E S Unit := withS fun s =>
  if W.isCell c s = false then fail "SystemError" "Objects/cellobject.c:69: bad argument to internal function" else step (W.putCell c v)
/-- Py_RETURN_RICHCOMPARE() of two C ints -/
def cmpInt (a b : Int) : Cmp → Bool | .lt => decide (a < b) | .le => decide (a ≤ b) | .eq => decide (a = b) | .ne => decide (a ≠ b) | .gt => decide (b < a) | .ge => decide (b ≤ a)
/-- cell_compare_impl() (:85-94) -/
def cellCompare_ (W : World O E S) (a b : Option O) (c : Cmp) : L E S O := match a, b with
  | some a, some b => op (W.richCmp a b c)
  | a, b => return W.ofBool (cmpInt (if b.isNone then 1 else 0) (if a.isNone then 1 else 0) c)
/-- cell_richcompare() (:96-115) -/
def cellRich_ (W : World O E S) (a b : O) (c : Cmp) : L E S O := withS fun s =>
  if W.isCell a s = false ∨ W.isCell b s = false then return W.notImpl else cellCompare_ W (W.cell a s) (W.cell b s) c
/-- cell_repr() (:117-128) -/
def cellRepr_ (W : World O E S) (c : O) : L E S String := withS fun s => match W.cell c s with
  | none => return s!"<cell at {W.addr c s}: empty>"
  | some x => return s!"<cell at {W.addr c s}: {cut 80 (W.tpName x s)} object at {W.addr x s}>"
/-- cell_get_contents() (:146-156) -/
def cellContents_ (W : World O E S) (c : O) : L E S O := withS fun s => match W.cell c s with
  | none => fail "ValueError" "Cell is empty"
  | some x => return x
/-- cell_set_contents() (:158-165); `none` is `del c.cell_contents`. -/
def cellPut_ (W : World O E S) (c : O) (v : Option O) : L E S Unit := step (W.putCell c v)

/-! ### Objects/enumobject.c, reversed -/
/-- PySequence_Size() and PySequence_GetItem() of what can be NULL (Objects/abstract.c, null_error()) -/
def sizeN (W : World O E S) : Option O → L E S Int | some x => op (W.size x) | none => fail "SystemError" "null argument to internal routine"
/-- reversed_new_impl() (:365-407) -/
def revNew_ [DecidableEq O] (W : World O E S) (type seq : O) : L E S O := do
  match ← op (W.special seq) with
  | some m => if m = W.none then withS fun s => fail "TypeError" s!"'{cut 200 (W.tpName seq s)}' object is not reversible" else op (W.callNo m)
  | none => withS fun s =>
    if W.isSeq seq s = false then fail "TypeError" s!"'{cut 200 (W.tpName seq s)}' object is not reversible"
    else do
      let n ← op (W.size seq)
      make (W.newRev type ⟨n - 1, some seq⟩)
/-- PyVectorcall_NARGS() -/
def nargs (nargsf : Nat) : Nat := nargsf % 2 ^ 63
/-- reversed_vectorcall() (:409-423): args are the arguments by position and by keyword, kwnames the names of the latter. -/
def revVector_ [DecidableEq O] (W : World O E S) (type : O) (args : List O) (nargsf : Nat) (kwnames : Option (List String)) : L E S O :=
  if kwnames.getD [] ≠ [] then fail "TypeError" "reversed() takes no keyword arguments"
  else if nargs nargsf ≠ 1 then fail "TypeError" s!"reversed expected 1 argument, got {nargs nargsf}"
  else revNew_ W type (args.getD 0 W.none)
/-- reversed_next() (:442-464); `none` is NULL without an exception. The index is read before the item is asked for and written after that. -/
def revNext_ (W : World O E S) (r : O) : L E S (Option O) := withS fun s => do
  let index := (W.rev r s).index
  if 0 ≤ index then
    let res ← (match (W.rev r s).seq with | some q => try_ (W.getItem q index) >>= fun x => pure (x.mapError Exc.out) | none => pure (.error (.new "SystemError" "null argument to internal routine")) : L E S (Except (Exc E) O))
    match res with
    | .ok item => do
      withS fun s => step (W.putRev r { W.rev r s with index := index - 1 })
      return some item
    | .error e => do
      step (W.putRev r ⟨-1, none⟩)
      match e with
      | .out e' => if W.matches_ e' "IndexError" = true ∨ W.matches_ e' "StopIteration" = true then return none else throwX (.out e')
      | e => throwX e
  else do
    step (W.putRev r ⟨-1, none⟩)
    return none
/-- reversed_len() (:466-481) -/
def revLen_ (W : World O E S) (r : O) : L E S O := withS fun s =>
  if (W.rev r s).index = -1 then make (W.int 0)
  else do
    let n ← sizeN W (W.rev r s).seq
    make (W.int (if n < (W.rev r s).index + 1 then 0 else (W.rev r s).index + 1))
/-- reversed_reduce() (:485-496) -/
def revReduce_ (W : World O E S) (r : O) : L E S O := withS fun s =>
  if (W.rev r s).index ≠ -1 then match (W.rev r s).seq with
    | some q => do
      let u ← make (W.newTuple [q])
      let i ← make (W.int (W.rev r s).index)
      make (W.newTuple [W.typeOf r s, u, i])
    | none => fail "SystemError" "NULL object passed to Py_BuildValue"
  else do
    let e ← make (W.newTuple [])
    let u ← make (W.newTuple [e])
    make (W.newTuple [W.typeOf r s, u])
/-- reversed_setstate() (:498-520) -/
def revSet_ (W : World O E S) (r state : O) : L E S O := do
  let index ← op (W.asSsize state)
  withS fun s =>
    if (W.rev r s).index ≠ -1 then do
      let n ← sizeN W (W.rev r s).seq
      withS fun s => step (W.putRev r { W.rev r s with index := if index < -1 then -1 else if index > n - 1 then n - 1 else index })
      return W.none
    else return W.none

/-! ### Objects/namespaceobject.c -/
/-- namespace_new() (:27-43): the arguments are not looked at. -/
def nsNew_ (W : World O E S) (type : O) : L E S O := do
  let x ← make (W.alloc type)
  let d ← make W.newDict
  step (W.putDict x d)
  return x
/-- PyArg_ValidateKeywordArguments() of a dict -/
def valid_ (W : World O E S) (d : O) : L E S Unit := withS fun s => if W.strKeys d s = false then fail "TypeError" "keywords must be strings" else return ()
/-- namespace_init() (:46-79) -/
def nsInit_ (W : World O E S) (x : O) (args : List O) (kwds : Option O) : L E S Unit := withS fun s => do
  let rest : L E S Unit := match kwds with
    | none => return ()
    | some k => do
      valid_ W k
      withS fun s => op (W.update (W.dict x s) k)
  match args with
  | [] => rest
  | [a] => do
    let d ← (if W.exactDict a s = true then pure a else op (W.toDict a) : L E S O)
    valid_ W d
    withS fun s => op (W.update (W.dict x s) d)
    rest
  | _ => fail "TypeError" s!"{cut 200 (W.shortName x s)} expected at most 1 argument, got {args.length}"
/-- p, and f in any case behind it -/
def finally_ (p : L E S α) (f : S → S) : L E S α := ⟨fun n s => (p.run n s).map fun r => (r.1, f r.2), fun {n m s y} l h => by
  cases e : p.run n s with
  | none => rw [e] at h; cases h
  | some r => rw [e] at h; rw [p.mono l e]; exact h⟩
/-- The loop of namespace_repr() (:126-152) -/
def pairs_ (W : World O E S) (d : O) : List O → List String → L E S (List String)
  | [], acc => return acc
  | k :: l, acc => withS fun s =>
    if W.isStr k s = true ∧ 0 < (W.text k s).length then do
      match ← op (W.get d k) with
      | none => pairs_ W d l acc
      | some v => do
        let t ← op (W.repr v)
        pairs_ W d l (acc ++ [s!"{W.text k s}={t}"])
    else pairs_ W d l acc
/-- namespace_repr() (:92-174) -/
def nsRepr_ [DecidableEq O] (W : World O E S) (x : O) : L E S String := withS fun s => do
  let name := if W.typeOf x s = W.nsType then "namespace" else W.tpName x s
  let i ← op (W.enter x)
  if i = true then return s!"{name}(...)"
  else finally_ (withS fun s => do
    let l ← pairs_ W (W.dict x s) (W.keys (W.dict x s) s) []
    return s!"{name}({", ".intercalate l})") (W.leave x)
/-- namespace_richcompare() (:195-207) -/
def nsCompare_ (W : World O E S) (a b : O) (c : Cmp) : L E S O := withS fun s =>
  if (c = .eq ∨ c = .ne) ∧ W.isNs a s = true ∧ W.isNs b s = true then op (W.richCmp (W.dict a s) (W.dict b s) c) else return W.notImpl
/-- namespace_reduce() (:212-224) -/
def nsReduce_ (W : World O E S) (x : O) : L E S O := withS fun s => do
  let e ← make (W.newTuple [])
  make (W.newTuple [W.typeOf x s, e, W.dict x s])
/-- namespace_replace() (:227-259) -/
def nsReplace_ (W : World O E S) (x : O) (args : List O) (kwds : Option O) : L E S O := withS fun s =>
  if args ≠ [] then fail "TypeError" "__replace__() takes no positional arguments"
  else do
    let r ← op (W.callNo (W.typeOf x s))
    withS fun s =>
      if W.isNs r s = false then fail "TypeError" s!"expect types.SimpleNamespace type, but {W.fullName x s}() returned '{W.fullName r s}' object"
      else do
        op (W.update (W.dict r s) (W.dict x s))
        match kwds with
        | none => return r
        | some k => do
          withS fun s => op (W.update (W.dict r s) k)
          return r
/-- _PyNamespace_New() (:321-336) -/
def nsMake_ (W : World O E S) (kwds : Option O) : L E S O := do
  let x ← nsNew_ W W.nsType
  match kwds with
  | none => return x
  | some k => do
    withS fun s => op (W.update (W.dict x s) k)
    return x
end PyLean.CoreLibs.Sml

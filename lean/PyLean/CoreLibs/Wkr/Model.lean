import PyLean.CoreLibs.Cvar.Proofs

/-!
Objects/weakrefobject.c, CPython 3.15.2: weakref.ref, the two types of proxies, and what happens to the weak references of an object that goes, as it is written.

The build has a GIL, so the locks are empty. The weak references of an object are a list: the pointers wr_prev and wr_next are not modelled, but the place at which one is put in is.
-/

namespace PyLean.CoreLibs.Wkr

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt
open PyLean.CoreLibs.Cvar (step ptrText)

variable {O E S α β : Type}

/-- _PyWeakref_RefType, _PyWeakref_ProxyType, _PyWeakref_CallableProxyType, and the subclasses of the first; the other two have none. -/
inductive Ty | ref | proxy | callable | sub (n : Nat)
  deriving DecidableEq
/-- PyWeakReference: wr_object (`none` is Py_None), wr_callback, and hash, -1 when it is not known -/
structure Ref (O : Type) where
  obj : Option O
  cb : Option O
  hash : Int
  deriving DecidableEq

structure World (O E S : Type) where
  /-- PyWeakref_Check(): a ref, one of a subclass, or a proxy; its type and its fields; tp_alloc() with init_weakref() -/
  isWr : O → S → Bool
  ty : O → S → Ty
  ref : O → S → Ref O
  putRef : O → Ref O → S → S
  newRef : Ty → Ref O → S → O × S
  /-- _PyType_SUPPORTS_WEAKREFS() of the type of an object, and the list at its weakref offset -/
  supports : O → S → Bool
  list : O → S → List O
  putList : O → List O → S → S
  /-- `Py_REFCNT(o) == 0`: the object is on its way out, and _Py_TryIncref() fails. -/
  zero : O → S → Bool
  /-- a reference that is given back, and tp_free() -/
  drop : O → S → S
  free : O → S → S
  none : O
  notImpl : O
  ofBool : Bool → O
  /-- tp_name of the type; %T, its full name; the address; PyUnicode_Check(), PyIter_Check(), PyCallable_Check(), and the text of a str -/
  tpName : O → S → String
  fullName : O → S → String
  addr : O → Nat
  isStr : O → S → Bool
  isIter : O → S → Bool
  callable : O → S → Bool
  text : O → S → String
  hash : O → Op E S Int
  /-- _PyObject_LookupSpecial(o, `__name__`): NULL without an exception when the type has none -/
  name : O → Op E S (Option O)
  /-- PyObject_RichCompare() -/
  compare : O → O → Cmp → Op E S O
  /-- the functions of the C API that a slot of a proxy goes on to, by name, and PyObject_CallMethodNoArgs() -/
  api : String → List O → Op E S O
  method : O → String → Op E S O
  setAttr : O → O → Option O → Op E S Unit
  truth : O → Op E S Bool
  contains : O → O → Op E S Bool
  length : O → Op E S Int
  setItem : O → O → O → Op E S Unit
  delItem : O → O → Op E S Unit
  iter : O → Op E S O
  /-- PyIter_Next(): NULL without an exception at the end -/
  next : O → Op E S (Option O)
  /-- PyObject_CallOneArg(); PyErr_FormatUnraisable() for the exception, with its text and the object for %R -/
  call : O → O → Op E S O
  unraisable : E → String → Option O → S → S
  /-- PyErr_GetRaisedException(), PyErr_SetRaisedException(): the exception that is pending; PyTuple_New() -/
  takeExc : S → Option E × S
  putExc : Option E → S → S
  newTuple : Nat → Op E S Unit
  /-- `__FILE__` of the build -/
  file : String

/-- PyErr_BadInternalCall() at a line -/
def badCall (W : World O E S) (line : Nat) : L E S α := fail "SystemError" s!"{W.file}:{line}: bad argument to internal function"
/-- A step of the outside with the references that are given back behind it, with an exception and without one -/
def opDrop (W : World O E S) (f : Op E S α) (l : List O) : L E S α := op fun s => ((f s).1, l.foldl (fun s o => W.drop o s) (f s).2)
/-- _PyWeakref_GET_REF() (Include/internal/pycore_weakref.h) -/
def getRef (W : World O E S) (r : O) (s : S) : Option O := match (W.ref r s).obj with
  | none => none
  | some o => if W.zero o s = true then none else some o
/-- _PyWeakref_IS_DEAD() (the same file) and _PyWeakref_IsDead() (:1161-1164) -/
def isDead0_ (W : World O E S) (r : O) : L E S Bool := withS fun s => match (W.ref r s).obj with
  | none => return true
  | some o => return W.zero o s

/-- _PyWeakref_GetWeakrefCount() (:42-57) -/
def count_ (W : World O E S) (o : O) : L E S Nat := withS fun s => if W.supports o s = false then return 0 else return (W.list o s).length
/-- init_weakref() (:62-75): the fields that a new object gets -/
def init_ (o : O) (cb : Option O) : Ref O := ⟨some o, cb, -1⟩
variable [DecidableEq O]
/-- clear_weakref_lock_held() (:79-103); `want`: the callback is asked for. -/
def clearHeld_ (W : World O E S) (r : O) (want : Bool) : L E S (Option O) := do
  withS fun s => match (W.ref r s).obj with
    | none => return ()
    | some o => do
      step (W.putList o ((W.list o s).filter fun x => x ≠ r))
      step fun s => W.putRef r { W.ref r s with obj := none } s
  if want = true then withS fun s => do
      step (W.putRef r { W.ref r s with cb := none })
      return (W.ref r s).cb
  else return none
/-- clear_weakref() (:107-118) and gc_clear() (:159-168) -/
def clear_ (W : World O E S) (r : O) : L E S Unit := do
  match ← clearHeld_ W r true with
  | none => return ()
  | some cb => step (W.drop cb)
/-- _PyWeakref_ClearRef() (:133-138) -/
def clearRef_ (W : World O E S) (r : O) : L E S Unit := do
  let _ ← clearHeld_ W r false
  return ()
/-- weakref_dealloc() (:141-146) and proxy_dealloc() (:724-729) -/
def dealloc_ (W : World O E S) (r : O) : L E S Unit := do
  clear_ W r
  step (W.free r)
omit [DecidableEq O]
/-- weakref_vectorcall() (:172-187) -/
def vectorcall_ (W : World O E S) (r : O) (args : List O) (kw : List (String × O)) : L E S O :=
  if kw.length ≠ 0 then fail "TypeError" "weakref() takes no keyword arguments"
  else if args.length ≠ 0 then fail "TypeError" s!"weakref expected 0 arguments, got {args.length}"
  else withS fun s => match getRef W r s with | none => return W.none | some o => return o
/-- weakref_hash_lock_held() (:190-202) and weakref_hash() (:205-213) -/
def hash_ (W : World O E S) (r : O) : L E S Int := withS fun s =>
  if (W.ref r s).hash ≠ -1 then return (W.ref r s).hash
  else match getRef W r s with
  | none => fail "TypeError" "weak object has gone away"
  | some o => do
    match ← try_ (W.hash o) with
    | .error e => do
      step fun s => W.putRef r { W.ref r s with hash := -1 } s
      step (W.drop o)
      throwX (.out e)
    | .ok h => do
      step fun s => W.putRef r { W.ref r s with hash := h } s
      step (W.drop o)
      return h
/-- weakref_repr() (:216-242) -/
def repr_ (W : World O E S) (r : O) : L E S String := withS fun s => match getRef W r s with
  | none => return s!"<weakref at {ptrText (W.addr r)}; dead>"
  | some o => do
    match ← try_ (W.name o) with
    | .error e => do step (W.drop o); throwX (.out e)
    | .ok none => withS fun s => do
      let t := s!"<weakref at {ptrText (W.addr r)}; to '{W.fullName o s}' at {ptrText (W.addr o)}>"
      step (W.drop o)
      return t
    | .ok (some n) => withS fun s => do
      let t := if W.isStr n s = false then s!"<weakref at {ptrText (W.addr r)}; to '{W.fullName o s}' at {ptrText (W.addr o)}>"
        else s!"<weakref at {ptrText (W.addr r)}; to '{W.fullName o s}' at {ptrText (W.addr o)} ({W.text n s})>"
      step (W.drop o)
      step (W.drop n)
      return t
/-- weakref_richcompare() (:249-273) -/
def compare_ [DecidableEq O] (W : World O E S) (v w : O) (c : Cmp) : L E S O := withS fun s =>
  if (c ≠ .eq ∧ c ≠ .ne) ∨ W.isWr v s = false ∨ W.isWr w s = false then return W.notImpl
  else match getRef W v s, getRef W w s with
  | some a, some b => opDrop W (W.compare a b c) [a, b]
  | a, b => do
    step fun s => (a.toList ++ b.toList).foldl (fun s o => W.drop o s) s
    return W.ofBool (if c = .ne then !decide (v = w) else decide (v = w))

def isRefTy (t : Ty) : Bool := decide (t = .ref)
def isProxyTy (t : Ty) : Bool := decide (t = .proxy ∨ t = .callable)
/-- get_basic_refs() (:281-302) -/
def basics_ (W : World O E S) (l : List O) (s : S) : Option O × Option O := match l with
  | [] => (none, none)
  | h :: t => if (W.ref h s).cb.isSome = true then (none, none)
    else if isRefTy (W.ty h s) = true then (some h, match t with
      | [] => none
      | n :: _ => if (W.ref n s).cb.isNone = true ∧ isProxyTy (W.ty n s) = true then some n else none)
    else (none, if isProxyTy (W.ty h s) = true then some h else none)
/-- insert_head() (:319-328) -/
def insertHead_ (new : O) (l : List O) : List O := new :: l
/-- insert_after() (:306-313) -/
def insertAfter_ [DecidableEq O] (new prev : O) : List O → List O
  | [] => []
  | x :: l => if x = prev then x :: new :: l else x :: insertAfter_ new prev l
/-- is_basic_ref() (:360-363), is_basic_proxy() (:366-369), is_basic_ref_or_proxy() (:372-375) -/
def isBasicRef_ (W : World O E S) (r : O) (s : S) : Bool := (W.ref r s).cb.isNone && isRefTy (W.ty r s)
def isBasicProxy_ (W : World O E S) (r : O) (s : S) : Bool := (W.ref r s).cb.isNone && isProxyTy (W.ty r s)
def isBasic_ (W : World O E S) (r : O) (s : S) : Bool := isBasicRef_ W r s || isBasicProxy_ W r s
/-- try_reuse_basic_ref() (:334-357) -/
def reuse_ (W : World O E S) (l : List O) (t : Ty) (cb : Option O) (s : S) : Option O :=
  if cb.isSome = true then none
  else
    let cand := if t = .ref then (basics_ W l s).1 else none
    let cand := if t = .proxy ∨ t = .callable then (basics_ W l s).2 else cand
    match cand with
    | some c => if W.zero c s = false then some c else none
    | none => none
variable [DecidableEq O]
/-- insert_weakref() (:379-401) -/
def insert_ (W : World O E S) (new : O) (l : List O) (s : S) : List O :=
  let b := basics_ W l s
  let prev := if isBasicRef_ W new s = true then none else if isBasicProxy_ W new s = true then b.1 else if b.2 = none then b.1 else b.2
  match prev with | none => insertHead_ new l | some p => insertAfter_ new p l
/-- allocate_weakref() (:404-412) and insert_weakref() in the list of the object -/
def alloc_ (W : World O E S) (t : Ty) (o : O) (cb : Option O) : L E S O := make (W.newRef t (init_ o cb))
def allocIn (W : World O E S) (t : Ty) (o : O) (cb : Option O) : L E S O := do
  let r ← alloc_ W t o cb
  step fun s => W.putList o (insert_ W r (W.list o s) s) s
  return r
/-- get_or_create_weakref() (:415-457) -/
def create_ (W : World O E S) (t : Ty) (o : O) (cb : Option O) : L E S O := withS fun s =>
  if W.supports o s = false then fail "TypeError" s!"cannot create weak reference to '{W.tpName o s}' object"
  else
    let cb := if cb = some W.none then none else cb
    if t = .ref ∨ t = .proxy ∨ t = .callable then match reuse_ W (W.list o s) t cb s with
      | some r => return r
      | none => allocIn W t o cb
    else allocIn W t o cb
omit [DecidableEq O]
/-- parse_weakref_init_args() (:460-464) is PyArg_UnpackTuple(args, name, 1, 2, ...) and does not look at the keywords. -/
def parse_ (name : String) (args : List O) : L E S (O × Option O) := match args with
  | [] => fail "TypeError" s!"{name} expected at least 1 argument, got 0"
  | [o] => return (o, none)
  | [o, cb] => return (o, some cb)
  | a => fail "TypeError" s!"{name} expected at most 2 arguments, got {a.length}"
/-- weakref___new__() (:467-474) -/
def new_ [DecidableEq O] (W : World O E S) (t : Ty) (args : List O) (_kw : List (String × O)) : L E S O := do
  let p ← parse_ "__new__" args
  create_ W t p.1 p.2
/-- weakref___init__() (:477-488) -/
def refInit_ (_W : World O E S) (_r : O) (args : List O) (kw : List (String × O)) : L E S Unit :=
  if kw.length ≠ 0 then fail "TypeError" "ref() takes no keyword arguments"
  else do let _ ← parse_ "__init__" args; return ()

/-! ### Proxies -/
/-- proxy_check_ref() (:528-536) -/
def check_ (o : Option O) : L E S O := match o with
  | none => fail "ReferenceError" "weakly-referenced object no longer exists"
  | some o => return o
/-- proxy_unwrap() (:543-553) -/
def unwrap_ (W : World O E S) (x : O) : L E S O := withS fun s =>
  if W.isWr x s = true ∧ isProxyTy (W.ty x s) = true then check_ (getRef W x s) else return x
/-- The object of a proxy in the slots that do not use proxy_unwrap() -/
def referent_ (W : World O E S) (x : O) : L E S O := withS fun s => check_ (getRef W x s)
/-- The second object of a slot: when it is a dead proxy, the first one is given back. -/
def unwrapNext (W : World O E S) (held : List O) (x : O) : L E S O := withS fun s =>
  if W.isWr x s = true ∧ isProxyTy (W.ty x s) = true then match getRef W x s with
    | none => do step fun s => held.foldl (fun s o => W.drop o s) s; fail "ReferenceError" "weakly-referenced object no longer exists"
    | some o => return o
  else return x
/-- WRAP_UNARY (:560-567) -/
def unary_ (W : World O E S) (f : String) (x : O) : L E S O := do
  let x ← unwrap_ W x
  opDrop W (W.api f [x]) [x]
/-- WRAP_BINARY (:569-582) -/
def binary_ (W : World O E S) (f : String) (x y : O) : L E S O := do
  let x ← unwrap_ W x
  let y ← unwrapNext W [x] y
  opDrop W (W.api f [x, y]) [x, y]
/-- WRAP_TERNARY (:587-608); the third is NULL for a call without keywords. -/
def ternary_ (W : World O E S) (f : String) (x v : O) (w : Option O) : L E S O := do
  let x ← unwrap_ W x
  let v ← unwrapNext W [x] v
  match w with
  | none => opDrop W (W.api f [x, v]) [x, v]
  | some w => do
    let w ← unwrapNext W [x, v] w
    opDrop W (W.api f [x, v, w]) [x, v, w]
/-- WRAP_METHOD (:610-618) -/
def method_ (W : World O E S) (name : String) (x : O) : L E S O := do
  let x ← unwrap_ W x
  opDrop W (W.method x name) [x]

inductive Un | str | neg | pos | abs | invert | int | float | index
  deriving DecidableEq
inductive Bin | getattr | add | sub | mul | floorDiv | trueDiv | mod | divmod | lshift | rshift | and | xor | or | iadd | isub | imul | ifloorDiv | itrueDiv | imod | ilshift | irshift | iand | ixor | ior | matmul | imatmul | getitem
  deriving DecidableEq
inductive Ter | call | pow | ipow
  deriving DecidableEq
inductive Met | bytes | reversed
  deriving DecidableEq
def unName : Un → String
  | .str => "PyObject_Str" | .neg => "PyNumber_Negative" | .pos => "PyNumber_Positive" | .abs => "PyNumber_Absolute" | .invert => "PyNumber_Invert" | .int => "PyNumber_Long" | .float => "PyNumber_Float" | .index => "PyNumber_Index"
def binName : Bin → String
  | .getattr => "PyObject_GetAttr" | .add => "PyNumber_Add" | .sub => "PyNumber_Subtract" | .mul => "PyNumber_Multiply" | .floorDiv => "PyNumber_FloorDivide" | .trueDiv => "PyNumber_TrueDivide"
  | .mod => "PyNumber_Remainder" | .divmod => "PyNumber_Divmod" | .lshift => "PyNumber_Lshift" | .rshift => "PyNumber_Rshift" | .and => "PyNumber_And" | .xor => "PyNumber_Xor" | .or => "PyNumber_Or"
  | .iadd => "PyNumber_InPlaceAdd" | .isub => "PyNumber_InPlaceSubtract" | .imul => "PyNumber_InPlaceMultiply" | .ifloorDiv => "PyNumber_InPlaceFloorDivide" | .itrueDiv => "PyNumber_InPlaceTrueDivide"
  | .imod => "PyNumber_InPlaceRemainder" | .ilshift => "PyNumber_InPlaceLshift" | .irshift => "PyNumber_InPlaceRshift" | .iand => "PyNumber_InPlaceAnd" | .ixor => "PyNumber_InPlaceXor" | .ior => "PyNumber_InPlaceOr"
  | .matmul => "PyNumber_MatrixMultiply" | .imatmul => "PyNumber_InPlaceMatrixMultiply" | .getitem => "PyObject_GetItem"
def terName : Ter → String | .call => "PyObject_Call" | .pow => "PyNumber_Power" | .ipow => "PyNumber_InPlacePower"
def metName : Met → String | .bytes => "__bytes__" | .reversed => "__reversed__"

/-- proxy_repr() (:629-645) -/
def proxyRepr_ (W : World O E S) (x : O) : L E S String := withS fun s => match getRef W x s with
  | some o => do
    let t := s!"<weakproxy at {ptrText (W.addr x)}; to '{W.fullName o s}' at {ptrText (W.addr o)}>"
    step (W.drop o)
    return t
  | none => return s!"<weakproxy at {ptrText (W.addr x)}; dead>"
/-- proxy_setattr() (:649-658); NULL for the value is `del`. -/
def setattr_ (W : World O E S) (x name : O) (v : Option O) : L E S Unit := do
  let o ← referent_ W x
  opDrop W (W.setAttr o name v) [o]
/-- proxy_richcompare() (:661-673) -/
def proxyCompare_ (W : World O E S) (x v : O) (c : Cmp) : L E S O := do
  let x ← unwrap_ W x
  let v ← unwrapNext W [x] v
  opDrop W (W.compare x v c) [x, v]
/-- proxy_bool() (:712-721) -/
def bool_ (W : World O E S) (x : O) : L E S Bool := do
  let o ← referent_ W x
  opDrop W (W.truth o) [o]
/-- proxy_contains() (:734-743) -/
def contains_ (W : World O E S) (x v : O) : L E S Bool := do
  let o ← referent_ W x
  opDrop W (W.contains o v) [o]
/-- proxy_length() (:748-757) -/
def length_ (W : World O E S) (x : O) : L E S Int := do
  let o ← referent_ W x
  opDrop W (W.length o) [o]
/-- proxy_setitem() (:762-776) -/
def setitem_ (W : World O E S) (x k : O) (v : Option O) : L E S Unit := do
  let o ← referent_ W x
  match v with
  | none => opDrop W (W.delItem o k) [o]
  | some v => opDrop W (W.setItem o k v) [o]
/-- proxy_iter() (:781-790) -/
def iter_ (W : World O E S) (x : O) : L E S O := do
  let o ← referent_ W x
  opDrop W (W.iter o) [o]
/-- proxy_iternext() (:793-809) -/
def iternext_ (W : World O E S) (x : O) : L E S (Option O) := do
  let o ← referent_ W x
  withS fun s =>
    if W.isIter o s = false then do
      step (W.drop o)
      fail "TypeError" s!"Weakref proxy referenced a non-iterator '{cut200 (W.tpName o s)}' object"
    else opDrop W (W.next o) [o]

/-! ### The C API, and the end of an object -/
section
variable [DecidableEq O]
/-- PyWeakref_NewRef() (:948-952) -/
def newRef_ (W : World O E S) (o : O) (cb : Option O) : L E S O := create_ W .ref o cb
/-- PyWeakref_NewProxy() (:955-962) -/
def newProxy_ (W : World O E S) (o : O) (cb : Option O) : L E S O := withS fun s => create_ W (if W.callable o s = true then .callable else .proxy) o cb
end
/-- PyWeakref_IsDead() (:965-976) -/
def isDead_ (W : World O E S) (r : Option O) : L E S Bool := match r with
  | none => badCall W 968
  | some r => withS fun s => if W.isWr r s = false then fail "TypeError" s!"expected a weakref, got {W.fullName r s}" else isDead0_ W r
/-- PyWeakref_GetRef() (:979-993): `none` for 0 with NULL in *pobj, an object for 1 -/
def getRef_ (W : World O E S) (r : Option O) : L E S (Option O) := match r with
  | none => badCall W 983
  | some r => withS fun s => if W.isWr r s = false then fail "TypeError" "expected a weakref" else return getRef W r s
/-- PyWeakref_GetObject() (:997-1010) -/
def getObject_ (W : World O E S) (r : Option O) : L E S O := match r with
  | none => badCall W 1001
  | some r => withS fun s => if W.isWr r s = false then badCall W 1001 else match getRef W r s with
    | none => return W.none
    | some o => do step (W.drop o); return o
/-- handle_callback() (:1016-1027) -/
def callback_ (W : World O E S) (r cb : O) : L E S Unit := do
  match ← try_ (W.call cb r) with
  | .error e => step (W.unraisable e "Exception ignored while calling weakref callback %R" (some cb))
  | .ok x => step (W.drop x)
section
variable [DecidableEq O]
/-- _PyWeakref_ClearWeakRefsNoCallbacks() (:1146-1158) and _PyStaticType_ClearWeakRefs() (:1134-1143): `while (*list)` -/
def clearAll_ (W : World O E S) (o : O) : L E S Unit := loop (fun _ : Unit => withS fun s => match W.list o s with
  | [] => return .inr ()
  | r :: _ => do clearRef_ W r; return .inl ()) ()
/-- PyUnstable_Object_ClearWeakRefsNoCallbacks() (:1120-1125) -/
def clearNoCallbacks_ (W : World O E S) (o : O) : L E S Unit := withS fun s => if W.supports o s = true then clearAll_ W o else return ()
/-- The first loop of PyObject_ClearWeakRefs() (:1059-1068) -/
def clearBasics (W : World O E S) (o : O) : L E S Unit := loop (fun _ : Unit => do
  withS fun s => match W.list o s with
    | [] => return ()
    | r :: _ => if isBasic_ W r s = true then do let _ ← clearHeld_ W r true; return () else return ()
  withS fun s => match W.list o s with
    | [] => return .inr ()
    | r :: _ => if isBasic_ W r s = true then return .inl () else return .inr ()) ()
/-- The second one (:1086-1105): the references that are still there go into the tuple with their callbacks. -/
def collect (W : World O E S) (o : O) : L E S (List (O × Option O)) := loop (fun items : List (O × Option O) => do
  let (items, cb) ← withS fun s => match W.list o s with
    | [] => return (items, none)
    | r :: _ => do
      let cb ← clearHeld_ W r true
      withS fun s => if W.zero r s = false then return (items ++ [(r, cb)], none) else return (items, cb)
  withS fun s => do
    let done := decide (W.list o s = [])
    (match cb with | none => return () | some c => step (W.drop c) : L E S Unit)
    if done = true then return .inr items else return .inl items) []
omit [DecidableEq O] in
/-- The third one (:1107-1113) -/
def callAll (W : World O E S) : List (O × Option O) → L E S Unit
  | [] => return ()
  | (r, some cb) :: l => do callback_ W r cb; callAll W l
  | (_, none) :: l => callAll W l
/-- A tuple gives its items back from the last to the first. -/
def dropItems (W : World O E S) (l : List (O × Option O)) (s : S) : S := (l.flatMap fun p => p.1 :: p.2.toList).reverse.foldl (fun s o => W.drop o s) s
/-- PyObject_ClearWeakRefs() (:1036-1117) -/
def clearWeakRefs_ (W : World O E S) (o : Option O) : L E S Unit := match o with
  | none => badCall W 1044
  | some o => withS fun s =>
    if W.supports o s = false ∨ W.zero o s = false then badCall W 1044
    else if W.list o s = [] then return ()
    else do
      clearBasics W o
      let n ← count_ W o
      if n = 0 then return ()
      else do
        let exc ← make W.takeExc
        match ← try_ (W.newTuple (n * 2)) with
        | .error e => do
          clearAll_ W o
          step (W.unraisable e "Exception ignored while clearing object weakrefs" none)
          step (W.putExc exc)
        | .ok _ => do
          let items ← collect W o
          callAll W items
          step (dropItems W items)
          step (W.putExc exc)
end
end PyLean.CoreLibs.Wkr

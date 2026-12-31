import PyLean.CoreLibs.Cll.Proofs

/-! Objects/object.c, CPython 3.15.2, as it is written: the texts of an object, its hash and truth, dir(), None and NotImplemented, the guard of a recursive repr(), finalizers, and the constants -/

namespace PyLean.CoreLibs.Osv

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt
open PyLean.CoreLibs.Cvar (step)
open PyLean.CoreLibs.Cll (attempt_ cut)

variable {O E S α β : Type}

/-- The code points of a text, and its UTF-8 -/
def codes (t : String) : List Nat := t.toList.map Char.toNat
def u8 (t : String) : List Nat := t.toUTF8.toList.map UInt8.toNat

structure World (O E S : Type) where
  none : O
  true_ : O
  false_ : O
  ellipsis : O
  notImpl : O
  zero : O
  one : O
  emptyStr : O
  emptyBytes : O
  emptyTuple : O
  /-- the str 'builtins'; `__FILE__` -/
  builtins : O
  file : String
  /-- tp_name of the class of an object, the text of %T; PyBytes_Check(), PyBytes_CheckExact(), PyList_Check(), tp_call != NULL -/
  tpName : O → S → String
  fullName : O → S → String
  isBytes : O → S → Bool
  bytesExact : O → S → Bool
  isList : O → S → Bool
  hasCall : O → S → Bool
  /-- the code points of a str, a new str, a new bytes -/
  chars : O → S → List Nat
  str : List Nat → S → O × S
  bytes : List Nat → S → O × S
  /-- PyObject_Repr() and PyObject_Str(), of NULL too; _PyObject_LookupSpecial(), a call without arguments, PyBytes_FromObject(), PyObject_GetOptionalAttr() -/
  reprOf : Option O → Op E S O
  strOf : Option O → Op E S O
  special : O → String → Op E S (Option O)
  callNoArgs : O → Op E S O
  fromObject : O → Op E S O
  optAttr : O → String → Op E S (Option O)
  /-- PyObject_RichCompareBool() with Py_NE, PyObject_IsTrue() -/
  neBool : O → O → Op E S Bool
  truth : O → Op E S Bool
  /-- tp_hash, or NULL; _PyType_IsReady() and PyType_Ready() of the class -/
  hashSlot : O → S → Option (Op E S Int)
  isReady : O → S → Bool
  ready : O → Op E S Unit
  /-- _PyEval_GetFrame() != NULL, _PyEval_GetFrameLocals(), _PyEval_GetGlobalsFromRunningMain(), PyMapping_Keys(), PySequence_List(), PyList_Sort() -/
  hasFrame : S → Bool
  frameLocals : Op E S O
  mainGlobals : Op E S (Option O)
  keys : O → Op E S O
  seqList : O → Op E S O
  sort : O → Op E S Unit
  /-- PyErr_CheckSignals(), _Py_EnterRecursiveCall(), _Py_LeaveRecursiveCall() -/
  signals : Op E S Unit
  enter : String → Op E S Unit
  leave : S → S
  /-- stderr; clearerr(), fwrite() or fprintf(), true when it wrote everything, ferror(), fflush(); the exception of PyErr_SetFromErrno(PyExc_OSError) -/
  stderr : Nat
  clearErr : Nat → S → S
  write : Nat → List Nat → S → Bool × S
  ferror : Nat → S → Bool
  flush : Nat → S → S
  osErr : S → E × S
  /-- PyUnicode_AsUTF8AndSize(); the text of %p for an object and for its class; the count of references; tp_name of the class, or NULL without a class; _PyObject_IsFreed() -/
  utf8 : O → Op E S (List Nat)
  addr : Option O → S → String
  typeAddr : Option O → S → String
  refcnt : O → S → Int
  className : Option O → S → Option String
  isFreed : Option O → S → Bool
  /-- the exception that is set, and the setting of it -/
  exc : S → Option E
  setExc : Option E → S → S
  /-- PyThreadState_GetDict(), PyDict_GetItemWithError(), a new list, PyDict_SetItem(), the items of a list, PyList_Append(), the deletion of one item -/
  threadDict : S → Option O
  dictGet : O → String → Op E S (Option O)
  newList : S → O × S
  dictSet : O → String → O → Op E S Unit
  items : O → S → List O
  append : O → O → Op E S Unit
  delAt : O → Nat → Op E S Unit
  /-- tp_finalize, or NULL; _PyType_IS_GC() of the class; _PyGC_FINALIZED() and _PyGC_SET_FINALIZED(); _PyObject_ResurrectStart(), _PyObject_ResurrectEnd() -/
  finalize : O → S → Option (S → S)
  isGc : O → S → Bool
  finalized : O → S → Bool
  setFinalized : O → S → S
  resurrectStart : O → S → S
  resurrectEnd : O → S → Bool × S
  /-- PyUnicode_Check(); PyObject_IS_GC() and _PyObject_GC_IS_TRACKED(), _PyObject_GC_UNTRACK(); the writing of the count of references -/
  isStr : O → S → Bool
  tracked : O → S → Bool
  untrack : O → S → S
  setRefcnt : O → Int → S → S

/-! ### Texts -/
def hexDigit (n : Nat) : Nat := if n < 10 then 48 + n else 87 + n
/-- The n lowest hexadecimal digits of c, as _PyUnicode_AsASCIIString() writes them for 'backslashreplace' -/
def hexs (n c : Nat) : List Nat := (List.range n).reverse.map fun i => hexDigit ((c >>> (4 * i)) % 16)
def escape_ (c : Nat) : List Nat := if c < 128 then [c] else if c < 256 then 92 :: 120 :: hexs 2 c else if c < 65536 then 92 :: 117 :: hexs 4 c else 92 :: 85 :: hexs 8 c
/-- PyObject_ASCII() (:843-868) -/
def ascii_ (W : World O E S) (v : Option O) : L E S O := do
  let r ← op (W.reprOf v)
  withS fun s => if ((W.chars r s).all fun c => decide (c < 128)) = true then return r else make (W.str ((W.chars r s).flatMap escape_))
/-- PyObject_Bytes() (:870-900) -/
def bytes_ (W : World O E S) (v : Option O) : L E S O := match v with
  | none => make (W.bytes (codes "<NULL>"))
  | some v => withS fun s => if W.bytesExact v s = true then return v else do
    match ← op (W.special v "__bytes__") with
    | some f => do
      let r ← op (W.callNoArgs f)
      withS fun s => if W.isBytes r s = false then fail "TypeError" s!"{W.fullName v s}.__bytes__() must return a bytes, not {W.fullName r s}" else return r
    | none => op (W.fromObject v)
/-- _PyObject_FunctionStr() (:961-1009) -/
def functionStr_ [DecidableEq O] (W : World O E S) (x : O) : L E S O := do
  match ← op (W.optAttr x "__qualname__") with
  | none => op (W.strOf (some x))
  | some q => do
    let plain : L E S O := do
      let b ← op (W.strOf (some q))
      withS fun s => make (W.str (W.chars b s ++ codes "()"))
    match ← op (W.optAttr x "__module__") with
    | none => plain
    | some m => if m = W.none then plain else do
      let ne ← op (W.neBool m W.builtins)
      if ne = true then do
        let a ← op (W.strOf (some m))
        let ta ← withS fun s => return W.chars a s
        let b ← op (W.strOf (some q))
        withS fun s => make (W.str (ta ++ codes "." ++ W.chars b s ++ codes "()"))
      else plain
/-- The end of PyObject_Print() (:684-694), with write_error or behind an exception -/
def bad_ (W : World O E S) (e : E) : L E S Unit := do step W.leave; throwX (.out e)
def done_ (W : World O E S) (fp : Nat) (we : Bool) : L E S Unit := withS fun s =>
  if we = true ∨ W.ferror fp s = true then do
    let e ← make W.osErr
    step (W.clearErr fp)
    bad_ W e
  else step W.leave
/-- PyObject_Print() (:633-695) -/
def print_ (W : World O E S) (v : Option O) (fp : Nat) (flags : Int) : L E S Unit := do
  op W.signals
  op (W.enter " printing an object")
  step (W.clearErr fp)
  match v with
  | none => do let _ ← make (W.write fp (u8 "<nil>")); done_ W fp false
  | some o => withS fun s =>
    if W.refcnt o s ≤ 0 then do let _ ← make (W.write fp (u8 s!"<refcnt {W.refcnt o s} at {W.addr (some o) s}>")); done_ W fp false
    else do
      match ← (if flags % 2 = 1 then try_ (W.strOf (some o)) else try_ (W.reprOf (some o)) : L E S (Except E O)) with
      | .error e => bad_ W e
      | .ok r => do
        match ← try_ (W.utf8 r) with
        | .error e => bad_ W e
        | .ok t => do let all ← make (W.write fp t); done_ W fp (!all)
/-- PyObject_Dump() (:720-757) -/
def dump_ (W : World O E S) (v : Option O) : L E S Unit := withS fun s =>
  let put (t : String) : L E S Bool := make (W.write W.stderr (u8 t))
  if W.isFreed v s = true then do
    let _ ← put s!"<object at {W.addr v s} is freed>\n"
    step (W.flush W.stderr)
  else do
    let _ ← put s!"object address  : {W.addr v s}\n"
    let _ ← put s!"object refcount : {match v with | some o => W.refcnt o s | none => 0}\n"
    step (W.flush W.stderr)
    let _ ← put s!"object type     : {W.typeAddr v s}\n"
    let _ ← put s!"object type name: {(W.className v s).getD "NULL"}\n"
    let _ ← put "object repr     : "
    step (W.flush W.stderr)
    let e ← withS fun s => return W.exc s
    step (W.setExc none)
    let _ ← attempt_ (print_ W v W.stderr 0)
    step (W.flush W.stderr)
    step (W.setExc e)
    let _ ← put "\n"
    step (W.flush W.stderr)

/-! ### Hash, truth, calls and iteration -/
/-- PyObject_HashNotImplemented() (:1150-1156) -/
def hashNot_ (W : World O E S) (v : O) : L E S Int := withS fun s => fail "TypeError" s!"unhashable type: '{cut 200 (W.tpName v s)}'"
/-- PyObject_Hash() (:1158-1177) -/
def hash_ (W : World O E S) (v : O) : L E S Int := withS fun s => match W.hashSlot v s with
  | some f => op f
  | none => if W.isReady v s = false then do
      op (W.ready v)
      withS fun s => match W.hashSlot v s with
        | some f => op f
        | none => hashNot_ W v
    else hashNot_ W v
/-- PyObject_Not() (:2166-2174) -/
def not_ (W : World O E S) (v : O) : L E S Bool := do let b ← op (W.truth v); return !b
/-- PyCallable_Check() (:2178-2184) -/
def callable_ (W : World O E S) (v : Option O) (s : S) : Bool := match v with | none => false | some v => W.hasCall v s
/-- _PyObject_IsAbstract() (:1251-1266) -/
def isAbstract_ (W : World O E S) (v : Option O) : L E S Bool := match v with
  | none => return false
  | some v => do
    match ← op (W.optAttr v "__isabstractmethod__") with
    | none => return false
    | some a => op (W.truth a)
/-- PyObject_SelfIter() (:1625-1629) -/
def selfIter_ (_ : World O E S) (v : O) : L E S O := return v
/-- _PyObject_NextNotImplemented() (:1636-1643) -/
def nextNot_ (W : World O E S) (v : O) : L E S O := withS fun s => fail "TypeError" s!"'{cut 200 (W.tpName v s)}' object is not iterable"

/-! ### dir() -/
/-- _dir_locals() (:2187-2231) -/
def dirLocals_ (W : World O E S) : L E S O := withS fun s => do
  let l ← (if W.hasFrame s = true then op W.frameLocals else do
    match ← op W.mainGlobals with
    | some g => return g
    | none => op W.frameLocals : L E S O)
  let n ← op (W.keys l)
  withS fun s => if W.isList n s = false then fail "TypeError" s!"dir(): expected keys() of locals to be a list, not '{cut 200 (W.tpName n s)}'" else do
    op (W.sort n)
    return n
/-- _dir_object() (:2233-2261) -/
def dirObject_ (W : World O E S) (v : O) : L E S O := do
  match ← op (W.special v "__dir__") with
  | none => fail "TypeError" "object does not provide __dir__"
  | some f => do
    let r ← op (W.callNoArgs f)
    let l ← op (W.seqList r)
    op (W.sort l)
    return l
/-- PyObject_Dir() (:2263-2271) -/
def dir_ (W : World O E S) (v : Option O) : L E S O := match v with | none => dirLocals_ W | some v => dirObject_ W v

/-! ### None and NotImplemented -/
/-- none_repr() (:2279-2284), none_new() (:2296-2304), none_bool() (:2306-2310), none_hash() (:2312-2315) -/
def noneRepr_ (W : World O E S) (_ : O) : L E S O := make (W.str (codes "None"))
def noneNew_ (W : World O E S) (args : List O) (kw : List (O × O)) : L E S O := if args.length ≠ 0 ∨ kw.length ≠ 0 then fail "TypeError" "NoneType takes no arguments" else return W.none
def noneBool_ (_ : World O E S) (_ : O) : L E S Bool := return false
def noneHash_ (_ : World O E S) (_ : O) : L E S Int := return 0xFCA86420
/-- NotImplemented_repr() (:2405-2409), NotImplemented_reduce() (:2411-2415), notimplemented_new() (:2422-2430), notimplemented_bool() (:2442-2448) -/
def niRepr_ (W : World O E S) (_ : O) : L E S O := make (W.str (codes "NotImplemented"))
def niReduce_ (W : World O E S) (_ : O) : L E S O := make (W.str (codes "NotImplemented"))
def niNew_ (W : World O E S) (args : List O) (kw : List (O × O)) : L E S O := if args.length ≠ 0 ∨ kw.length ≠ 0 then fail "TypeError" "NotImplementedType takes no arguments" else return W.notImpl
def niBool_ (_ : World O E S) (_ : O) : L E S Bool := fail "TypeError" "NotImplemented should not be used in a boolean context"

/-! ### The guard of a recursive repr() -/
section
variable [DecidableEq O]
/-- `while (--i >= 0)`: the last place below i where the list has the object itself -/
def findDown (l : List O) (x : O) : Nat → Option Nat
  | 0 => none
  | i + 1 => if l[i]? = some x then some i else findDown l x i
/-- Py_ReprEnter() (:3107-3139); true is 1. -/
def enter_ (W : World O E S) (x : O) : L E S Bool := withS fun s => match W.threadDict s with
  | none => return false
  | some d => do
    let l ← (do
      match ← op (W.dictGet d "Py_Repr") with
      | some l => return l
      | none => do
        let l ← make W.newList
        op (W.dictSet d "Py_Repr" l)
        return l : L E S O)
    withS fun s => if (findDown (W.items l s) x (W.items l s).length).isSome = true then return true else do
      op (W.append l x)
      return false
/-- Py_ReprLeave() (:3141-3170) -/
def leave_ (W : World O E S) (x : O) : L E S Unit := withS fun s => do
  step (W.setExc none)
  withS fun s' => match W.threadDict s' with
    | none => step (W.setExc (W.exc s))
    | some d => do
      match ← try_ (W.dictGet d "Py_Repr") with
      | .error _ => step (W.setExc (W.exc s))
      | .ok none => step (W.setExc (W.exc s))
      | .ok (some l) => withS fun s' => if W.isList l s' = false then step (W.setExc (W.exc s)) else match findDown (W.items l s') x (W.items l s').length with
        | none => step (W.setExc (W.exc s))
        | some i => do
          let _ ← try_ (W.delAt l i)
          step (W.setExc (W.exc s))

/-! ### Identity and constants -/
/-- Py_Is() (:3384-3387), Py_IsNone() (:3389-3392), Py_IsTrue() (:3394-3397), Py_IsFalse() (:3399-3402) -/
def is_ (_ : World O E S) (x y : O) : Bool := decide (x = y)
def isNone_ (W : World O E S) (x : O) : Bool := is_ W x W.none
def isTrue_ (W : World O E S) (x : O) : Bool := is_ W x W.true_
def isFalse_ (W : World O E S) (x : O) : Bool := is_ W x W.false_
end
/-- The array constants[] (:3439-3451), as _Py_GetConstant_Init() fills it -/
def constants (W : World O E S) : List O := [W.none, W.false_, W.true_, W.ellipsis, W.notImpl, W.zero, W.one, W.emptyStr, W.emptyBytes, W.emptyTuple]
/-- Py_GetConstant() (:3468-3478), Py_GetConstantBorrowed() (:3481-3486) -/
def getConstant_ (W : World O E S) (id : Nat) : L E S O := match (constants W)[id]? with
  | some x => return x
  | none => fail "SystemError" s!"{W.file}:3475: bad argument to internal function"
def getBorrowed_ (W : World O E S) (id : Nat) : L E S O := getConstant_ W id

/-! ### Finalizers -/
/-- PyObject_CallFinalizer() (:578-593) -/
def callFinalizer_ (W : World O E S) (x : O) : L E S Unit := withS fun s => match W.finalize x s with
  | none => return ()
  | some f => if W.isGc x s = true ∧ W.finalized x s = true then return () else do
    step f
    if W.isGc x s = true then step (W.setFinalized x) else return ()
/-- PyObject_CallFinalizerFromDealloc() (:595-631); true is -1. ABORT stands for the end of the process with this message. -/
def fromDealloc_ (W : World O E S) (x : O) : L E S Bool := withS fun s =>
  if W.refcnt x s ≠ 0 then fail "ABORT" "PyObject_CallFinalizerFromDealloc called on object with a non-zero refcount" else do
    step (W.resurrectStart x)
    callFinalizer_ W x
    make (W.resurrectEnd x)

/-! ### Immortal objects -/
/-- _Py_IsImmortal() (Include/refcount.h:126-136): the count as an int32_t is negative. -/
def immortal (n : Int) : Bool := decide (2147483648 ≤ n % 4294967296)
/-- PyUnstable_SetImmortal() (:2892-2901), with _Py_SetImmortal() (:2794-2801) and _Py_SetImmortalUntracked() (:2774-2792); 3 << 30 is _Py_IMMORTAL_INITIAL_REFCNT (Include/refcount.h:47). -/
def setImmortal_ (W : World O E S) (x : O) : L E S Bool := withS fun s =>
  if W.refcnt x s ≠ 1 ∨ W.isStr x s = true then return false else do
    step (fun s => if W.tracked x s = true then W.untrack x s else s)
    step (fun s => if immortal (W.refcnt x s) = true then s else W.setRefcnt x (3 <<< 30) s)
    return true

end PyLean.CoreLibs.Osv

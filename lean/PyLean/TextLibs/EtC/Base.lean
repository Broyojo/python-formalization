import PyLean.TextLibs.EtreeModel

/-!
Modules/_elementtree.c, CPython 3.15.2: the world of the C element. An object is its number. The elements, the element iterators and the tree builders are records in a heap; every other object belongs to the outside, `IO`. What the C code asks of the outside (a dict, `==`, `repr`, a factory, `str.join`) may run code of the user:
each call can raise and can change the whole heap, also the element that is being worked on. So the C code reads a field at the moment at which the source reads it.

Not modelled: memory that runs out, except for sizes beyond `PY_SSIZE_T_MAX`; what the end of an object runs (`__del__`, callbacks of weak references), except where a function calls it; other threads.
-/

namespace PyLean.TextLibs.EtC
open PyLean

abbrev Obj := Nat
/-- An exception of the interpreter, with its text, or one of the user. -/
inductive Exc
  | py (e : PyExc)
  | user (n : Nat)
  deriving DecidableEq, Repr
instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α)
  | .ok a, .ok b => if h : a = b then .isTrue (h ▸ rfl) else .isFalse fun e => h (Except.ok.inj e)
  | .error a, .error b => if h : a = b then .isTrue (h ▸ rfl) else .isFalse fun e => h (Except.error.inj e)
  | .ok _, .error _ => .isFalse fun e => nomatch e
  | .error _, .ok _ => .isFalse fun e => nomatch e

/-- A tagged pointer, :55-61: the object (`JOIN_OBJ`) and the flag (`JOIN_GET`), which says that a list there is to be joined when the attribute is read. -/
structure Slot where
  obj : Obj
  joined : Bool
  deriving DecidableEq, Repr
/-- `ElementObjectExtra`, :222-236. `children` is the first `length` places of the array, `inline` says that the array is `_children`, and `allocated` is the number of its places. -/
structure Extra where
  attrib : Option Obj
  children : List Obj
  allocated : Nat
  inline : Bool
  deriving DecidableEq, Repr
/-- `ElementObject`, :238-262, with its type -/
structure Elem where
  ty : Obj
  tag : Obj
  text : Slot
  tail : Slot
  extra : Option Extra
  deriving DecidableEq, Repr
/-- `ElementIterObject`, :2160-2168. The top of the stack is the head of the list; `size` is `parent_stack_size`. -/
structure Iter where
  stack : List (Obj × Nat)
  size : Nat
  root : Option Obj
  sought : Obj
  gettext : Bool
  deriving DecidableEq, Repr
/-- `TreeBuilderObject`, :2392-2424. A place of `stack` that was never used is `none`. -/
structure Builder where
  root : Option Obj
  this : Obj
  last : Obj
  lastForTail : Option Obj
  data : Option Obj
  stack : List (Option Obj)
  index : Nat
  elementFactory : Option Obj
  commentFactory : Option Obj
  piFactory : Option Obj
  eventsAppend : Option Obj
  startEvent : Option Obj
  endEvent : Option Obj
  startNsEvent : Option Obj
  endNsEvent : Option Obj
  commentEvent : Option Obj
  piEvent : Option Obj
  insertComments : Bool
  insertPis : Bool
  deriving DecidableEq, Repr
/-- The heap. `next` is the address of the next new object; `reprs` are the objects whose `repr` is running in this thread. -/
structure S (ω : Type) where
  el : Obj → Option Elem
  it : Obj → Option Iter
  tb : Obj → Option Builder
  next : Obj
  reprs : List Obj
  w : ω
/-- A C function: an answer or an exception, and the heap after it -/
def M (ω α : Type) := S ω → Except Exc α × S ω
variable {ω α β : Type}
instance : Monad (M ω) where
  pure a := fun s => (.ok a, s)
  bind m f := fun s => match m s with
    | (.ok a, s) => f a s
    | (.error e, s) => (.error e, s)
def err (e : Exc) : M ω α := fun s => (.error e, s)
def typeError (t : String) : Exc := .py (.typeError t)
/-- What the state shows now -/
def now (f : S ω → α) : M ω α := fun s => (.ok (f s), s)
def modify (f : S ω → S ω) : M ω Unit := fun s => (.ok (), f s)

def noElem : Elem := ⟨0, 0, ⟨0, false⟩, ⟨0, false⟩, none⟩
def noIter : Iter := ⟨[], 0, none, 0, false⟩
def noBuilder : Builder := ⟨none, 0, 0, none, none, [], 0, none, none, none, none, none, none, none, none, none, none, false, false⟩
/-- The element at an address. The laws use it for elements only. -/
def S.get (s : S ω) (a : Obj) : Elem := (s.el a).getD noElem
def S.put (s : S ω) (a : Obj) (e : Elem) : S ω := { s with el := fun x => if x = a then some e else s.el x }
/-- A new element: it has an address of its own. -/
def S.add (s : S ω) (e : Elem) : S ω := { s with el := fun x => if x = s.next then some e else s.el x, next := s.next + 1 }
def S.iter (s : S ω) (a : Obj) : Iter := (s.it a).getD noIter
def S.putIter (s : S ω) (a : Obj) (e : Iter) : S ω := { s with it := fun x => if x = a then some e else s.it x }
def S.addIter (s : S ω) (e : Iter) : S ω := { s with it := fun x => if x = s.next then some e else s.it x, next := s.next + 1 }
def S.bld (s : S ω) (a : Obj) : Builder := (s.tb a).getD noBuilder
def S.putB (s : S ω) (a : Obj) (e : Builder) : S ω := { s with tb := fun x => if x = a then some e else s.tb x }
def S.addB (s : S ω) (e : Builder) : S ω := { s with tb := fun x => if x = s.next then some e else s.tb x, next := s.next + 1 }
def alloc (e : Elem) : M ω Obj := fun s => (.ok s.next, s.add e)
def upd (a : Obj) (f : Elem → Elem) : M ω Unit := modify fun s => s.put a (f (s.get a))
def updB (a : Obj) (f : Builder → Builder) : M ω Unit := modify fun s => s.putB a (f (s.bld a))
def updIter (a : Obj) (f : Iter → Iter) : M ω Unit := modify fun s => s.putIter a (f (s.iter a))

@[simp] theorem pure_run (a : α) (s : S ω) : (pure a : M ω α) s = (.ok a, s) := rfl
@[simp] theorem bind_run (m : M ω α) (f : α → M ω β) (s : S ω) : (m >>= f) s = match m s with
    | (.ok a, s) => f a s
    | (.error e, s) => (.error e, s) := rfl
@[simp] theorem err_run (e : Exc) (s : S ω) : (err e : M ω α) s = (.error e, s) := rfl
@[simp] theorem now_run (f : S ω → α) (s : S ω) : now f s = (.ok (f s), s) := rfl
@[simp] theorem modify_run (f : S ω → S ω) (s : S ω) : modify f s = (.ok (), f s) := rfl
@[simp] theorem alloc_run (e : Elem) (s : S ω) : alloc e s = (.ok s.next, s.add e) := rfl
@[simp] theorem upd_run (a : Obj) (f : Elem → Elem) (s : S ω) : upd a f s = (.ok (), s.put a (f (s.get a))) := rfl
@[simp] theorem updB_run (a : Obj) (f : Builder → Builder) (s : S ω) : updB a f s = (.ok (), s.putB a (f (s.bld a))) := rfl
@[simp] theorem updIter_run (a : Obj) (f : Iter → Iter) (s : S ω) : updIter a f s = (.ok (), s.putIter a (f (s.iter a))) := rfl
@[simp] theorem ite_run (p : Prop) [Decidable p] (m n : M ω α) (s : S ω) : (if p then m else n) s = if p then m s else n s := by split <;> rfl
@[simp] theorem get_put (s : S ω) (a e) : (s.put a e).get a = e := by simp [S.put, S.get]
theorem get_put_ne (s : S ω) {a b : Obj} (e) (h : b ≠ a) : (s.put a e).get b = s.get b := by simp [S.put, S.get, h]
@[simp] theorem put_put (s : S ω) (a e e') : (s.put a e).put a e' = s.put a e' := by simp only [S.put]; congr 1; funext x; split <;> rfl
@[simp] theorem get_add (s : S ω) (e) : (s.add e).get s.next = e := by simp [S.add, S.get]
theorem get_add_ne (s : S ω) {b : Obj} (e) (h : b ≠ s.next) : (s.add e).get b = s.get b := by simp [S.add, S.get, h]
@[simp] theorem put_add (s : S ω) (e e') : (s.add e).put s.next e' = s.add e' := by simp only [S.put, S.add]; congr 1; funext x; split <;> rfl
@[simp] theorem w_put (s : S ω) (a e) : (s.put a e).w = s.w := rfl
@[simp] theorem w_add (s : S ω) (e) : (s.add e).w = s.w := rfl
@[simp] theorem iter_put (s : S ω) (a e) : (s.putIter a e).iter a = e := by simp [S.putIter, S.iter]
@[simp] theorem putIter_putIter (s : S ω) (a e e') : (s.putIter a e).putIter a e' = s.putIter a e' := by simp only [S.putIter]; congr 1; funext x; split <;> rfl
@[simp] theorem get_putIter (s : S ω) (a e b) : (s.putIter a e).get b = s.get b := rfl
@[simp] theorem iter_putE (s : S ω) (a e b) : (s.put a e).iter b = s.iter b := rfl
@[simp] theorem bld_put (s : S ω) (a e) : (s.putB a e).bld a = e := by simp [S.putB, S.bld]
@[simp] theorem putB_putB (s : S ω) (a e e') : (s.putB a e).putB a e' = s.putB a e' := by simp only [S.putB]; congr 1; funext x; split <;> rfl
@[simp] theorem get_putB (s : S ω) (a e b) : (s.putB a e).get b = s.get b := rfl
@[simp] theorem bld_putE (s : S ω) (a e b) : (s.put a e).bld b = s.bld b := rfl
@[simp] theorem w_putB (s : S ω) (a e) : (s.putB a e).w = s.w := rfl

/-- The outside. Classes of objects do not change. -/
structure IO (ω : Type) where
  /-- `None` -/
  none : Obj
  /-- `''` -/
  emptyStr : Obj
  /-- `st->Element_Type` -/
  elementType : Obj
  /-- `Py_TYPE(x)->tp_name` for an object that is no element -/
  tpName : Obj → String
  /-- `tp_name` of a type -/
  nameOfType : Obj → String
  /-- `%T`: the module and the qualified name of the type of an object -/
  fullName : Obj → String
  /-- `PyAnyDict_Check`: a dict, a frozendict or of a subclass; `PyDict_Check`; `PyDict_CheckExact` -/
  isAnyDict : Obj → Bool
  isDict : Obj → Bool
  isDictExact : Obj → Bool
  isList : Obj → Bool
  isListExact : Obj → Bool
  /-- `PyUnicode_Check`, `PyUnicode_CheckExact`, `PyBytes_Check` -/
  isStr : Obj → Bool
  isStrExact : Obj → Bool
  isBytes : Obj → Bool
  /-- The code points of a str, or the bytes of a bytes object -/
  chars : Obj → List Nat
  /-- The pairs of a dict and the items of a list, as they are at this moment -/
  dictAt : Obj → ω → List (Obj × Obj)
  listAt : Obj → ω → List Obj
  /-- `PyDict_New`, a new list of these items, a new tuple of these, a new str -/
  newDict : M ω Obj
  newList : List Obj → M ω Obj
  newTuple : List Obj → M ω Obj
  newStr : String → M ω Obj
  /-- `Py_BuildValue("{s...}")`: a new dict with these keys and values, in this order -/
  buildDict : List (String × Obj) → M ω Obj
  /-- `PyDict_Copy`, `_PyDict_CopyAsDict`: a new exact dict -/
  copyDict : Obj → M ω Obj
  copyAsDict : Obj → M ω Obj
  /-- `PyDict_Update(d, x)` -/
  update : Obj → Obj → M ω Unit
  /-- `PyDict_PopString(d, "attrib", &x)`: the value, if the key is there, which is gone then -/
  popAttrib : Obj → M ω (Option Obj)
  /-- `PyDict_GetItemWithError`, `PyDict_SetItem`, `PyDict_Keys`, `PyDict_Items` -/
  dictGet : Obj → Obj → M ω (Option Obj)
  dictSet : Obj → Obj → Obj → M ω Unit
  dictKeys : Obj → M ω Obj
  dictItems : Obj → M ω Obj
  /-- `PyUnicode_Join(sep, list)` -/
  join : Obj → Obj → M ω Obj
  /-- `PyObject_RichCompareBool(a, b, Py_EQ)`, which says yes without a call if they are one object -/
  eq : Obj → Obj → M ω Bool
  /-- `PyObject_IsTrue` -/
  truth : Obj → M ω Bool
  /-- `PyObject_Repr`; its text has no surrogates. -/
  repr : Obj → M ω String
  /-- `%p` of an object -/
  address : Obj → String
  /-- `PyErr_WarnEx(category, text, stack_level)` -/
  warn : String → String → Nat → M ω Unit
  /-- `ElementPath.<name>(arguments)` -/
  path : String → List Obj → M ω Obj
  /-- `PyIndex_Check`, `PySlice_Check` -/
  isIndex : Obj → Bool
  isSlice : Obj → Bool
  /-- `PyNumber_AsSsize_t(x, PyExc_IndexError)`, which runs `__index__` -/
  asSsize : Obj → M ω Int
  /-- `PySlice_Unpack`, which runs `__index__` of the parts: start, stop and a step that is not 0 -/
  unpack : Obj → M ω (Int × Int × Int)
  /-- `PySequence_Fast(x, text)`: the items; the text is for an object that is not iterable -/
  fast : Obj → String → M ω (List Obj)
  /-- `PyList_Append` -/
  append : Obj → Obj → M ω Unit
  /-- `_Py_EnterRecursiveCall(where)`, which may raise, and `_Py_LeaveRecursiveCall()` -/
  enter : String → M ω Unit
  leave : S ω → S ω
  /-- `_PyObject_IsUniquelyReferenced` -/
  unique : Obj → S ω → Bool
  /-- `st->deepcopy_obj`, `copy.deepcopy`, or NULL -/
  deepcopy : Option Obj
  /-- `PyObject_Vectorcall(f, args)` without keywords -/
  call : Obj → List Obj → M ω Obj
  /-- A new int, the address of an object as `id()` gives it -/
  idOf : Obj → M ω Obj
  /-- The size of an object of this type, `_PyObject_SIZE` -/
  basicSize : Obj → Nat

/-- `Element_Check`, :267: an element, also one of a subclass; `Element_CheckExact`, :266 -/
def isElem (x : Obj) (s : S ω) : Bool := (s.el x).isSome
def isElemExact (E : IO ω) (x : Obj) (s : S ω) : Bool := (s.el x).any (·.ty == E.elementType)
/-- `%.200s` and the like: at most `n` bytes of UTF-8, only whole characters -/
def cut (n : Nat) (t : String) : String := String.ofList (Etree.truncUtf8 n t.toList)

/-- `z` is what comes out if `m` runs at `s` first: its exception goes on at once; after an answer `a` with the heap `s'`, `k a s'` holds. -/
def Then (m : M ω α) (s : S ω) (z : Except Exc β × S ω) (k : α → S ω → Prop) : Prop := match m s with
  | (.ok a, s') => k a s'
  | (.error e, s') => z = (.error e, s')
/-- Proves a law of `Then` by going through the outcomes of each call. -/
macro "by_calls " "[" l:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (simp only [bind_run, pure_run, err_run, now_run, modify_run, alloc_run, upd_run, updB_run, updIter_run, ite_run, get_put, put_put, get_add, put_add, Then, $l,*]
             repeat (first | rfl | assumption | contradiction | split | (intro _) | (constructor))
             all_goals (try simp_all)))
end PyLean.TextLibs.EtC

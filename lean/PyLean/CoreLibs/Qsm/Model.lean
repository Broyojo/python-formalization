/-!
Modules/_queuemodule.c of CPython 3.15.2, in a build with the GIL and with NDEBUG set: queue.SimpleQueue.

Objects and addresses are of a type O. A pointer that is NULL is `none`. The functions work on one queue, self, whose fields are in the state with the exception of the thread. What the file calls is in `World`. A call that can run Python code, or that lets other threads run, can change the whole state, also the fields of the queue; one that cannot changes `rest` only.
-/

namespace PyLean.CoreLibs.Qsm

/-- An exception that a call left; MemoryError of PyErr_NoMemory(); a ValueError of this file; PyErr_SetNone(c) -/
inductive Exc (O : Type) | obj (o : O) | memory | value (text : String) | none_ (c : Option O)
  deriving DecidableEq, Repr

/-- RingBuf (:33-47). `mem` is the pointer `items`, and `items` is what it points to, [] for NULL. -/
structure Buf (O : Type) where
  put : Nat
  get : Nat
  cap : Nat
  num : Nat
  mem : Option O
  items : List (Option O)
  deriving DecidableEq, Repr

/-- The exception that is set, and the fields of a simplequeueobject (:188-199): has_threads_waiting, buf, weakreflist -/
structure St (O S : Type) where
  exc : Option (Exc O)
  waiting : Bool
  buf : Buf O
  weak : Option O
  rest : S
  deriving DecidableEq, Repr

/-- The answers of _PyParkingLot_Park() -/
inductive Status | ok | again | timeout | intr
  deriving DecidableEq, Repr
/-- Calls without an answer that can run Python code: PyObject_GC_UnTrack(o), Py_DECREF(o), PyObject_ClearWeakRefs(o), type->tp_free(o) -/
inductive Eff (O : Type) | untrack (o : O) | decref (o : O) | clearWeak (o : O) | tpFree (type o : O)
  deriving DecidableEq, Repr

structure World (O S : Type) where
  /-- PyMem_Calloc(n, size), PyMem_Free(p) -/
  calloc : (n size : Nat) → S → Option O × S
  free : Option O → S → S
  eff : Eff O → St O S → St O S
  /-- type->tp_alloc(type, n) -/
  alloc : (type : O) → (n : Nat) → St O S → Option O × St O S
  /-- Py_TYPE(o) -/
  typeOf : O → O
  /-- _PyModule_GetState(module), PyType_GetModule(cls) -/
  stateOf : O → O
  moduleOf : O → O
  /-- state->EmptyError, and the two fields of a state that are written -/
  emptyOf : O → S → Option O
  setEmpty : O → Option O → S → S
  setType : O → Option O → S → S
  isNone : O → Bool
  /-- _PyTime_FromSecondsObject(&t, o, round): `none` for a number below 0, else t -/
  fromSeconds : (o : O) → (round : Int) → St O S → Option Int × St O S
  /-- _PyDeadline_Init(t), _PyDeadline_Get(d) -/
  deadlineInit : Int → S → Int × S
  deadlineGet : Int → S → Int × S
  /-- _PyParkingLot_Park(&self->has_threads_waiting, &expected, sizeof(bool), ns, &item, detach): the answer, and item after it, which was NULL before -/
  park : (expected : Bool) → (ns : Int) → (detach : Bool) → St O S → (Status × Option O) × St O S
  /-- _PyParkingLot_Unpark(&self->has_threads_waiting, fn, arg) calls fn(arg, p, more) once, before the thread is woken: p is the address where the first waiting thread takes its item, or NULL when there is none -/
  unpark : S → (Option O × Bool) × S
  /-- *p = item, in the other thread -/
  store : (p item : O) → S → S
  /-- Py_MakePendingCalls() -/
  pending : St O S → Int × St O S
  /-- PyErr_NewExceptionWithDoc(name, doc, base, dict), PyModule_AddObjectRef(module, name, o), PyType_FromModuleAndSpec(module, &simplequeue_spec, bases), PyModule_AddType(module, type), PyModuleDef_Init(&queuemodule) -/
  newExc : (name doc : String) → (base dict : Option O) → St O S → Option O × St O S
  addObject : (module : O) → (name : String) → O → St O S → Int × St O S
  fromSpec : (module : O) → (bases : Option O) → St O S → Option O × St O S
  addType : (module type : O) → St O S → Int × St O S
  defInit : St O S → Option O × St O S

section
variable {O S : Type}
def St.raise (s : St O S) (e : Exc O) : St O S := { s with exc := some e }
def Buf.zero : Buf O := ⟨0, 0, 0, 0, none, []⟩
/-- memcpy() into an array of pointers: `src` from the place `at_` on -/
def memcpy (dst : List (Option O)) (at_ : Nat) (src : List (Option O)) : List (Option O) := dst.take at_ ++ src ++ dst.drop (at_ + src.length)
/-- items[i], where NULL is `none` -/
def slot (l : List (Option O)) (i : Nat) : Option O := (l[i]?).join

variable (W : World O S)
/-- _queuemodule.c:21-26 -/
def state_ (module : O) : O := W.stateOf module

/-- _queuemodule.c:50-63, where INITIAL_RING_BUF_CAPACITY is 8 and sizeof(PyObject *) is 8 -/
def init_ (s : St O S) : Int × St O S :=
  match W.calloc 8 8 s.rest with
  | (none, r) => (-1, { s with buf := Buf.zero, rest := r, exc := some .memory })
  | (some p, r) => (0, { s with buf := ⟨0, 0, 8, 0, some p, List.replicate 8 none⟩, rest := r })
/-- _queuemodule.c:66-70 -/
def at_ (idx : Nat) (s : St O S) : Option O := slot s.buf.items ((s.buf.get + idx) % s.buf.cap)

/-- _queuemodule.c:84-86: n items from idx on -/
def drop_ (items : List (Option O)) (cap : Nat) : Nat → Nat → St O S → St O S
  | 0, _, s => s
  | n + 1, idx, s => drop_ items cap n ((idx + 1) % cap) (match slot items idx with | some x => W.eff (.decref x) s | none => s)
/-- _queuemodule.c:73-88 -/
def fini_ (s : St O S) : St O S :=
  let b := s.buf
  let s := drop_ W b.items b.cap b.num b.get { s with buf := Buf.zero }
  { s with rest := W.free b.mem s.rest }

/-- _queuemodule.c:95-132 -/
def resize_ (capacity : Nat) (s : St O S) : Int × St O S :=
  let b := s.buf
  let new := max 8 capacity
  if new = b.cap then (0, s)
  else match W.calloc new 8 s.rest with
  | (none, r) => (-1, { s with rest := r })
  | (some p, r) =>
    let items := List.replicate new none
    let tail := min b.num (b.cap - b.get)
    let items := if tail > 0 then memcpy items 0 ((b.items.drop b.get).take tail) else items
    let head := b.num - tail
    let items := if head > 0 then memcpy items tail (b.items.take head) else items
    (0, { s with buf := ⟨b.num, 0, new, b.num, some p, items⟩, rest := W.free b.mem r })

/-- _queuemodule.c:136-155 -/
def bufGet_ (s : St O S) : Option O × St O S :=
  let s := if s.buf.num < s.buf.cap / 4 then (resize_ W (s.buf.cap / 2) s).2 else s
  let b := s.buf
  (slot b.items b.get, { s with buf := { b with items := b.items.set b.get none, get := (b.get + 1) % b.cap, num := b.num - 1 } })

/-- _queuemodule.c:168-173 -/
def append_ (item : O) (s : St O S) : Int × St O S :=
  let b := s.buf
  (0, { s with buf := { b with items := b.items.set b.put (some item), put := (b.put + 1) % b.cap, num := b.num + 1 } })
/-- _queuemodule.c:159-174 -/
def bufPut_ (item : O) (s : St O S) : Int × St O S :=
  if s.buf.num = s.buf.cap then
    match resize_ W (s.buf.cap * 2) s with
    | (r, s) => if r < 0 then (-1, s.raise .memory) else append_ item s
  else append_ item s

/-- _queuemodule.c:177-180 -/
def len_ (s : St O S) : Nat := s.buf.num
/-- _queuemodule.c:183-186 -/
def isEmpty_ (s : St O S) : Bool := s.buf.num == 0

/-- _queuemodule.c:209-214 -/
def clear_ (s : St O S) : Int × St O S := (0, fini_ W s)
/-- _queuemodule.c:217-227 -/
def dealloc_ (self : O) (s : St O S) : St O S :=
  let tp := W.typeOf self
  let s := W.eff (.untrack self) s
  let s := (clear_ W s).2
  let s := if s.weak.isSome then W.eff (.clearWeak self) s else s
  let s := W.eff (.tpFree tp self) s
  W.eff (.decref tp) s

/-- _queuemodule.c:249-264 -/
def new_ (type : O) (s : St O S) : Option O × St O S :=
  match W.alloc type 0 s with
  | (none, s) => (none, s)
  | (some self, s) =>
    match init_ W { s with weak := none } with
    | (r, s) => if r < 0 then (none, W.eff (.decref self) s) else (some self, s)

/-- _queuemodule.c:273-284: data->handed_off, and the queue and *park_arg after it -/
def handoff_ (item : O) (parkArg : Option O) (more : Bool) (s : St O S) : Bool × St O S :=
  let s := { s with waiting := more }
  match parkArg with
  | some p => (true, { s with rest := W.store p item s.rest })
  | none => (false, s)

/-- _queuemodule.c:302-323: true for None, false for NULL. block and timeout are not looked at. -/
def put_ (item : O) (_block : Int) (_timeout : O) (s : St O S) : Bool × St O S :=
  let keep (s : St O S) : Bool × St O S := match bufPut_ W item s with | (r, s) => (if r < 0 then false else true, s)
  if s.waiting then
    match W.unpark s.rest with
    | ((p, more), r) => match handoff_ W item p more { s with rest := r } with
      | (true, s) => (true, s)
      | (false, s) => keep s
  else keep s
/-- _queuemodule.c:338-342 -/
def putNowait_ (pyNone item : O) (s : St O S) : Bool × St O S := put_ W item 0 pyNone s

/-- _queuemodule.c:345-352 -/
def emptyError_ (cls : O) (s : St O S) : Option O × St O S := (none, s.raise (.none_ (W.emptyOf (state_ W (W.moduleOf cls)) s.rest)))

/-- What one pass of the loop comes to: the end of the function, or the call of _PyParkingLot_Park() with this timeout -/
inductive Pass (O : Type) | ends (r : Option O) | parks (ns : Int)
  deriving DecidableEq, Repr
/-- _queuemodule.c:401-418: the loop up to _PyParkingLot_Park() -/
def pass_ (cls : O) (block : Int) (endtime : Int) (s : St O S) : Pass O × St O S :=
  if !isEmpty_ s then match bufGet_ W s with | (x, s) => (.ends x, s)
  else if block = 0 then match emptyError_ W cls s with | (x, s) => (.ends x, s)
  else
    let (ns, s) := if endtime ≠ 0 then match W.deadlineGet endtime s.rest with | (t, r) => (t, { s with rest := r }) else (-1, s)
    if endtime ≠ 0 ∧ ns < 0 then match emptyError_ W cls s with | (x, s) => (.ends x, s)
    else (.parks ns, { s with waiting := true })
/-- _queuemodule.c:401-450: at most `fuel` passes, and `none` when that is not enough -/
def loop_ (cls : O) (block : Int) (endtime : Int) : Nat → St O S → Option (Option O × St O S)
  | 0, _ => none
  | fuel + 1, s => match pass_ W cls block endtime s with
    | (.ends x, s) => some (x, s)
    | (.parks ns, s) => match W.park true ns true s with
      | ((.ok, item), s) => some (item, s)
      | ((.timeout, _), s) => some (emptyError_ W cls s)
      | ((.intr, _), s) => match W.pending s with | (r, s) => if r < 0 then some (none, s) else loop_ cls block endtime fuel s
      | ((.again, _), s) => loop_ cls block endtime fuel s
/-- _queuemodule.c:377-451; _PyTime_ROUND_CEILING is 1 -/
def get_ (fuel : Nat) (cls : O) (block : Int) (timeout : O) (s : St O S) : Option (Option O × St O S) :=
  if block ≠ 0 ∧ !W.isNone timeout then
    match W.fromSeconds timeout 1 s with
    | (none, s) => some (none, s)
    | (some t, s) =>
      if t < 0 then some (none, s.raise (.value "'timeout' must be a non-negative number"))
      else match W.deadlineInit t s.rest with | (endtime, r) => loop_ W cls block endtime fuel { s with rest := r }
  else loop_ W cls block 0 fuel s
/-- _queuemodule.c:467-472 -/
def getNowait_ (fuel : Nat) (pyNone cls : O) (s : St O S) : Option (Option O × St O S) := get_ W fuel cls 0 pyNone s

/-- _queuemodule.c:482-486 -/
def empty_ (s : St O S) : Int := if isEmpty_ s then 1 else 0
/-- _queuemodule.c:496-500 -/
def qsize_ (s : St O S) : Int := len_ s
/-- _queuemodule.c:510-516: sizeof(simplequeueobject) is 72 -/
def sizeof_ (s : St O S) : Int := 72 + s.buf.cap * 8

/-- _queuemodule.c:590-615 -/
def exec_ (module : O) (s : St O S) : Int × St O S :=
  let state := state_ W module
  match W.newExc "_queue.Empty" "Exception raised by Queue.get(block=0)/get_nowait()." none none s with
  | (e, s) =>
    let s := { s with rest := W.setEmpty state e s.rest }
    match e with
    | none => (-1, s)
    | some e => match W.addObject module "Empty" e s with
      | (r, s) => if r < 0 then (-1, s) else match W.fromSpec module none s with
        | (t, s) =>
          let s := { s with rest := W.setType state t s.rest }
          match t with
          | none => (-1, s)
          | some t => match W.addType module t s with | (r, s) => (if r < 0 then -1 else 0, s)
/-- _queuemodule.c:639-642 -/
def pyInit_ (s : St O S) : Option O × St O S := W.defInit s
end

/-! ## Several threads

The parking lot as it is for one queue: the threads that wait, the oldest first. A thread is named by the place where it takes its item. -/

/-- `got` is what each thread was given, in the order of the deliveries; `kept` is what put() took -/
structure Lot (O R : Type) where
  line : List O
  got : List (O × O)
  kept : List O
  /-- other threads wait at another address of the same bucket: _PyParkingLot_Unpark() counts them too -/
  others : Bool
  rest : R

/-- A world whose _PyParkingLot_Unpark() is that of Python/parking_lot.c:372-392 -/
def lotWorld {O R : Type} (V : World O R) (B : World O (Lot O R)) : World O (Lot O R) := { B with
  calloc := fun n k r => match V.calloc n k r.rest with | (p, x) => (p, { r with rest := x })
  free := fun p r => { r with rest := V.free p r.rest }
  deadlineGet := fun d r => match V.deadlineGet d r.rest with | (t, x) => (t, { r with rest := x })
  unpark := fun r => match r.line with
    | [] => ((none, false), r)
    | t :: l => ((some t, !l.isEmpty || r.others), { r with line := l })
  store := fun p x r => { r with got := r.got ++ [(p, x)] } }

/-- What happens, one at a time under the GIL: a put; a thread that begins a pass of get(), with this endtime, and waits or ends; a waiting thread whose time is over or that is interrupted; others come or go -/
inductive Event (O : Type) | put (x : O) | pass (t : O) (block endtime : Int) | leaves (t : O) | others (b : Bool)

/-- put() and a pass of the loop of get(), as functions for any world -/
structure Steps where
  put : ∀ {O S : Type}, World O S → O → Int → O → St O S → Bool × St O S
  pass : ∀ {O S : Type}, World O S → O → Int → Int → St O S → Pass O × St O S
def steps : Steps := ⟨put_, pass_⟩

def happen (F : Steps) {O R : Type} [DecidableEq O] (W : World O (Lot O R)) (cls none_ : O) (s : St O (Lot O R)) : Event O → St O (Lot O R)
  | .put x => match F.put W x 1 none_ s with | (ok, s) => if ok then { s with rest := { s.rest with kept := s.rest.kept ++ [x] } } else s
  | .pass t block e => if t ∈ s.rest.line then s else match F.pass W cls block e s with
    | (.ends (some x), s) => { s with rest := { s.rest with got := s.rest.got ++ [(t, x)] } }
    | (.ends none, s) => s
    | (.parks _, s) => { s with rest := { s.rest with line := s.rest.line ++ [t] } }
  | .leaves t => { s with rest := { s.rest with line := s.rest.line.erase t } }
  | .others b => { s with rest := { s.rest with others := b } }

end PyLean.CoreLibs.Qsm

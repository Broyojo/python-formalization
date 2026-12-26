import PyLean.Bytecode.IterObjMethods

/-!
The iterators of `Objects/iterobject.c` (CPython 3.15.2) over arbitrary objects: the constructors
`PySeqIter_New`, `PyCallIter_New` and `PyAnextAwaitable_New`, and the bodies `iter_iternext`,
`calliter_iternext`, `calliter_reduce`, `anextawaitable_getiter` and `anextawaitable_iternext`.

The iterator is part of the state every callback gets and gives back, so a `__getitem__`, a
callable or an `__eq__` that advances, moves or exhausts the iterator it is called from is
covered: the C code reads some fields again after the call and keeps others in locals, and so does
the model. Exceptions are of any type `ε`; `PyErr_ExceptionMatches` is a test on them, true for
subclasses too.

Each specification is a predicate on candidate functions and fixes its function completely
(`..._unique`); `IterObjAnyWrong.lean` refutes them for wrong functions.

Not modelled: reference counts. `iter_iternext` keeps `it_seq` in a local it does not own
(:61, :80) and `calliter_iternext` passes `it_sentinel` on as it is (:237), so a callback that
exhausts the iterator can leave them with a pointer it has released. What is stated is the value
the source computes.
-/

namespace PyLean.Bytecode.IterObj.Any

open PyLean PyLean.Bytecode.IterObj

/-- What `tp_iternext` returns: an object, `NULL` with no exception (the end), or `NULL` with one. -/
inductive Nx (α ε : Type) where
  | item (v : α)
  | stop
  | raise (e : ε)
  deriving Repr, DecidableEq

/-- The exceptions the C code tells apart and makes. -/
structure Errs (ε : Type) where
  /-- `PyErr_ExceptionMatches(PyExc_IndexError)` and `(PyExc_StopIteration)` -/
  isIndexError : ε → Bool
  isStopIteration : ε → Bool
  /-- `PyErr_SetString`: a new exception of the class with the message -/
  new : String → String → ε

/-! ## `iter(seq)`: lines 11-83 -/

/-- `seqiterobject`: `it_seq` (`none` is `NULL`) and `it_index`. -/
structure SeqIt (α : Type) where
  seq : Option α
  index : Int
  deriving Repr, DecidableEq

structure SeqWorld (σ α ε : Type) extends Errs ε where
  /-- `PySequence_Check`: a slot test, no code runs -/
  seqCheck : α → Bool
  /-- `PySequence_GetItem(seq, i)` with the iterator and the rest of the state -/
  getItem : α → Int → SeqIt α × σ → (SeqIt α × σ) × Except ε α
  /-- the `MemoryError` when the next object cannot be allocated -/
  oom : σ → Option ε
  /-- `__FILE__` of `Objects/iterobject.c` in this build -/
  file : String

variable {σ α ε : Type}

/-- `PySeqIter_New`, Objects/iterobject.c:17-33. -/
def seqIterNew (W : SeqWorld σ α ε) (s : σ) (seq : α) : σ × Except ε (SeqIt α) :=
  if !W.seqCheck seq then
    (s, .error (W.new "SystemError" s!"{W.file}:23: bad argument to internal function"))
  else
    match W.oom s with
    | some e => (s, .error e)
    | none => (s, .ok ⟨some seq, 0⟩)

/-- `it->it_index++` in `Py_ssize_t`. CPython is compiled with `-fno-strict-overflow` (or
`-fwrapv`), so the largest value is followed by the smallest. -/
def incr (i : Int) : Int := if i = ssizeMax then ssizeMin else i + 1

/-- `iter_iternext`, Objects/iterobject.c:52-83. -/
def seqNext (W : SeqWorld σ α ε) (st : SeqIt α × σ) : (SeqIt α × σ) × Nx α ε :=
  match st.1.seq with
  | none => (st, .stop)
  | some seq =>
    if st.1.index = ssizeMax then (st, .raise (W.new "OverflowError" "iter index too large"))
    else
      match W.getItem seq st.1.index st with
      | ((it, w), .ok v) => (({ it with index := incr it.index }, w), .item v)
      | ((it, w), .error e) =>
        if W.isIndexError e || W.isStopIteration e then (({ it with seq := none }, w), .stop)
        else ((it, w), .raise e)

/-! ## `iter(callable, sentinel)`: lines 186-270 -/

/-- `calliterobject`; `none` is `NULL`. -/
structure CallIt (α : Type) where
  callable : Option α
  sentinel : Option α
  deriving Repr, DecidableEq

structure CallWorld (σ α ε : Type) extends Errs ε where
  /-- `_PyObject_CallNoArgs` -/
  call : α → CallIt α × σ → (CallIt α × σ) × Except ε α
  /-- `PyObject_RichCompareBool(a, b, Py_EQ)` -/
  eq : α → α → CallIt α × σ → (CallIt α × σ) × Except ε Bool
  /-- `PyMapping_GetOptionalItem(PyEval_GetBuiltins(), "iter")`: `none` when it is not there -/
  lookupIter : CallIt α × σ → (CallIt α × σ) × Except ε (Option α)
  oom : σ → Option ε

/-- `PyCallIter_New`, Objects/iterobject.c:192-203. -/
def callIterNew (W : CallWorld σ α ε) (s : σ) (callable sentinel : α) : σ × Except ε (CallIt α) :=
  match W.oom s with
  | some e => (s, .error e)
  | none => (s, .ok ⟨some callable, some sentinel⟩)

/-- `calliter_iternext`, Objects/iterobject.c:223-254. A result while `it_sentinel` is `NULL`
(:234) goes on to `PyErr_ExceptionMatches` (:247), which is false with no exception set. -/
def callNext (W : CallWorld σ α ε) (st : CallIt α × σ) : (CallIt α × σ) × Nx α ε :=
  match st.1.callable with
  | none => (st, .stop)
  | some c =>
    match W.call c st with
    | (st, .ok result) =>
      match st.1.sentinel with
      | some sentinel =>
        match W.eq sentinel result st with
        | (st, .ok false) => (st, .item result)
        | (st, .ok true) => ((⟨none, none⟩, st.2), .stop)
        | (st, .error e) => (st, .raise e)
      | none => (st, .stop)
    | (st, .error e) =>
      if W.isStopIteration e then ((⟨none, none⟩, st.2), .stop) else (st, .raise e)

/-- What `callable_iterator.__reduce__` returns: `(f, (callable, sentinel))` or `(f, ((),))`. -/
inductive CReduced (α : Type) where
  | live (f callable sentinel : α)
  | done (f : α)
  deriving Repr, DecidableEq

/-- `calliter_reduce`, Objects/iterobject.c:256-270. `_PyEval_GetBuiltin`, Python/ceval.c:2650-2658;
its `NULL` makes `Py_BuildValue("N...")` keep the exception. -/
def callReduce (W : CallWorld σ α ε) (st : CallIt α × σ) : (CallIt α × σ) × Except ε (CReduced α) :=
  match W.lookupIter st with
  | (st, .error e) => (st, .error e)
  | (st, .ok none) => (st, .error (W.new "AttributeError" "iter"))
  | (st, .ok (some f)) =>
    match st.1.callable, st.1.sentinel with
    | some c, some s => (st, .ok (.live f c s))
    | _, _ => (st, .ok (.done f))

/-! ## `anext(aiter, default)`: lines 312-408, 530-542 -/

structure AwWorld (σ α ε : Type) extends AwEnv σ α ε where
  /-- `Py_TYPE(o)->tp_iternext(o)` -/
  iternext : α → σ → σ × Nx α ε
  oom : σ → Option ε

/-- `PyAnextAwaitable_New`, Objects/iterobject.c:530-542. -/
def anextNew (W : AwWorld σ α ε) (s : σ) (awaitable dflt : α) : σ × Except ε (AnextObj α) :=
  match W.oom s with
  | some e => (s, .error e)
  | none => (s, .ok ⟨awaitable, dflt⟩)

/-- `anextawaitable_iternext`, Objects/iterobject.c:370-408. -/
def anextNext (W : AwWorld σ α ε) (obj : AnextObj α) (s : σ) : σ × Nx α ε :=
  match anextGetiter W.toAwEnv obj s with
  | (s, .error e) => (s, .raise e)
  | (s, .ok aw) =>
    match W.iternext aw s with
    | (s, .item v) => (s, .item v)
    | (s, .stop) => (s, .stop)
    | (s, .raise e) =>
      if W.isStopAsync e then (s, .raise (W.stopIteration obj.dflt)) else (s, .raise e)

/-- The slots and type tests of `_PyCoro_GetAwaitableIter`. -/
structure CoroSlots (σ α ε : Type) extends AwEnv σ α ε where
  /-- `PyCoro_CheckExact` -/
  isCoro : α → Bool
  /-- `gen_is_coroutine`: a generator made by `types.coroutine` -/
  isCoroGen : α → Bool
  /-- `Py_TYPE(o)->tp_as_async->am_await` -/
  awaitSlot : α → Option (σ → σ × Except ε α)

/-- `_PyCoro_GetAwaitableIter`, Objects/genobject.c:1245-1284. -/
def getAwaitableIter (C : CoroSlots σ α ε) (o : α) (s : σ) : σ × Except ε α :=
  if C.isCoro o || C.isCoroGen o then (s, .ok o)
  else
    match C.awaitSlot o with
    | some getter =>
      match getter s with
      | (s, .error e) => (s, .error e)
      | (s, .ok res) =>
        if C.isCoro res || C.isCoroGen res then
          (s, .error (C.typeError s!"{C.fqName o}.__await__() must return an iterator, not coroutine"))
        else if !C.iterCheck res then
          (s, .error (C.typeError s!"{C.fqName o}.__await__() must return an iterator, not {C.fqName res}"))
        else (s, .ok res)
    | none => (s, .error (C.typeError
        s!"'{String.ofList (truncUtf8 100 (C.tpName o).toList)}' object can't be awaited"))

/-- The world in which `_PyCoro_GetAwaitableIter` is its body. -/
def CoroSlots.env (C : CoroSlots σ α ε) : AwEnv σ α ε :=
  { C.toAwEnv with awaitableIter := getAwaitableIter C }

/-! ## Specifications -/

abbrev SeqNewFn := ∀ (σ α ε : Type), SeqWorld σ α ε → σ → α → σ × Except ε (SeqIt α)

/-- `PySeqIter_New(seq)`: an object that is not a sequence is the `SystemError` of
`PyErr_BadInternalCall`; any other gives a new iterator (or the `MemoryError`) that holds exactly
`seq` and stands at index 0. No Python code runs. -/
def SeqNewSpec (F : SeqNewFn) : Prop :=
  ∀ (σ α ε : Type) (W : SeqWorld σ α ε) (s : σ) (seq : α),
    (W.seqCheck seq = false → F σ α ε W s seq =
      (s, .error (W.new "SystemError" s!"{W.file}:23: bad argument to internal function"))) ∧
    (W.seqCheck seq = true →
      (∀ e, W.oom s = some e → F σ α ε W s seq = (s, .error e)) ∧
      (W.oom s = none → F σ α ε W s seq = (s, .ok { seq := some seq, index := 0 })))

abbrev SeqNextFn := ∀ (σ α ε : Type), SeqWorld σ α ε → SeqIt α × σ → (SeqIt α × σ) × Nx α ε

/-- `next(iter(seq))`. An exhausted iterator ends with nothing called and nothing changed. A live
one at `PY_SSIZE_T_MAX` is the `OverflowError`, also with nothing called. Else
`PySequence_GetItem` is called once, with the sequence and the index the iterator has. An object it
gives is the result, and one is added to the index the iterator has after that call, not to the one
it had before; whether it is still live is also as the call left it. An `IndexError` or a
`StopIteration`, or an instance of a subclass, is cleared: the iterator is exhausted. Any other
exception is passed on, with the iterator as the call left it. -/
def SeqNextSpec (F : SeqNextFn) : Prop :=
  ∀ (σ α ε : Type) (W : SeqWorld σ α ε) (it : SeqIt α) (w : σ),
    (it.seq = none → F σ α ε W (it, w) = ((it, w), .stop)) ∧
    ∀ seq, it.seq = some seq →
      (it.index = ssizeMax →
        F σ α ε W (it, w) = ((it, w), .raise (W.new "OverflowError" "iter index too large"))) ∧
      (it.index ≠ ssizeMax → ∀ it' w',
        (∀ v, W.getItem seq it.index (it, w) = ((it', w'), .ok v) →
          (it'.index ≠ ssizeMax → F σ α ε W (it, w) = ((⟨it'.seq, it'.index + 1⟩, w'), .item v)) ∧
          (it'.index = ssizeMax → F σ α ε W (it, w) = ((⟨it'.seq, ssizeMin⟩, w'), .item v))) ∧
        (∀ e, W.getItem seq it.index (it, w) = ((it', w'), .error e) →
          (W.isIndexError e = true ∨ W.isStopIteration e = true →
            F σ α ε W (it, w) = ((⟨none, it'.index⟩, w'), .stop)) ∧
          (W.isIndexError e = false → W.isStopIteration e = false →
            F σ α ε W (it, w) = ((it', w'), .raise e))))

/-- `n` calls of `next`, between which other code may change the rest of the state. -/
def later {ι : Type} (next : ι × σ → (ι × σ) × Nx α ε) (between : σ → σ) : Nat → ι × σ → ι × σ
  | 0, st => st
  | n + 1, st => let st := later next between n st; (next (st.1, between st.2)).1

abbrev CallNewFn := ∀ (σ α ε : Type), CallWorld σ α ε → σ → α → α → σ × Except ε (CallIt α)

/-- `PyCallIter_New(callable, sentinel)`: a new iterator (or the `MemoryError`) that holds exactly
these two objects. Neither is called, compared or checked. -/
def CallNewSpec (F : CallNewFn) : Prop :=
  ∀ (σ α ε : Type) (W : CallWorld σ α ε) (s : σ) (callable sentinel : α),
    (∀ e, W.oom s = some e → F σ α ε W s callable sentinel = (s, .error e)) ∧
    (W.oom s = none → F σ α ε W s callable sentinel =
      (s, .ok { callable := some callable, sentinel := some sentinel }))

abbrev CallNextFn := ∀ (σ α ε : Type), CallWorld σ α ε → CallIt α × σ → (CallIt α × σ) × Nx α ε

/-- `next(iter(callable, sentinel))`. An exhausted iterator ends with nothing called. Else the
callable is called once, with no arguments. `StopIteration` from it, a subclass too, is cleared and
the iterator is exhausted; any other exception is passed on, with the iterator as the call left it.
If the call exhausted the iterator, its result is dropped and the iterator ends. Else the sentinel
is compared with the result, in this order and after the call: unequal, and the result itself is
returned; equal, and the iterator is exhausted; an exception of the comparison is passed on, a
`StopIteration` too, and exhausts nothing. -/
def CallNextSpec (F : CallNextFn) : Prop :=
  ∀ (σ α ε : Type) (W : CallWorld σ α ε) (it : CallIt α) (w : σ),
    (it.callable = none → F σ α ε W (it, w) = ((it, w), .stop)) ∧
    ∀ c, it.callable = some c → ∀ it1 w1,
      (∀ e, W.call c (it, w) = ((it1, w1), .error e) →
        (W.isStopIteration e = true → F σ α ε W (it, w) = ((⟨none, none⟩, w1), .stop)) ∧
        (W.isStopIteration e = false → F σ α ε W (it, w) = ((it1, w1), .raise e))) ∧
      (∀ r, W.call c (it, w) = ((it1, w1), .ok r) →
        (it1.sentinel = none → F σ α ε W (it, w) = ((it1, w1), .stop)) ∧
        ∀ s, it1.sentinel = some s → ∀ it2 w2,
          (W.eq s r (it1, w1) = ((it2, w2), .ok false) → F σ α ε W (it, w) = ((it2, w2), .item r)) ∧
          (W.eq s r (it1, w1) = ((it2, w2), .ok true) → F σ α ε W (it, w) = ((⟨none, none⟩, w2), .stop)) ∧
          (∀ e, W.eq s r (it1, w1) = ((it2, w2), .error e) → F σ α ε W (it, w) = ((it2, w2), .raise e)))

abbrev CallReduceFn := ∀ (σ α ε : Type), CallWorld σ α ε → CallIt α × σ →
  (CallIt α × σ) × Except ε (CReduced α)

/-- `iter(callable, sentinel).__reduce__()`: `iter` is looked up first in the builtins of the frame,
its exception passed on and a missing one `AttributeError('iter')`; then the iterator, as the lookup
left it, gives `(f, (callable, sentinel))` when it is live and `(f, ((),))` when it is not. -/
def CallReduceSpec (F : CallReduceFn) : Prop :=
  ∀ (σ α ε : Type) (W : CallWorld σ α ε) (st st1 : CallIt α × σ),
    (∀ e, W.lookupIter st = (st1, .error e) → F σ α ε W st = (st1, .error e)) ∧
    (W.lookupIter st = (st1, .ok none) → F σ α ε W st = (st1, .error (W.new "AttributeError" "iter"))) ∧
    (∀ f, W.lookupIter st = (st1, .ok (some f)) →
      (∀ c s, st1.1 = ⟨some c, some s⟩ → F σ α ε W st = (st1, .ok (.live f c s))) ∧
      (st1.1.callable = none ∨ st1.1.sentinel = none → F σ α ε W st = (st1, .ok (.done f))))

abbrev AnextNewFn := ∀ (σ α ε : Type), AwWorld σ α ε → σ → α → α → σ × Except ε (AnextObj α)

/-- `PyAnextAwaitable_New(awaitable, default)`: a new object (or the `MemoryError`) that holds
exactly these two. `__await__` is not called and nothing is checked. -/
def AnextNewSpec (F : AnextNewFn) : Prop :=
  ∀ (σ α ε : Type) (W : AwWorld σ α ε) (s : σ) (awaitable dflt : α),
    (∀ e, W.oom s = some e → F σ α ε W s awaitable dflt = (s, .error e)) ∧
    (W.oom s = none → F σ α ε W s awaitable dflt = (s, .ok { wrapped := awaitable, dflt := dflt }))

abbrev GetiterFn := ∀ (σ α ε : Type), AwEnv σ α ε → AnextObj α → σ → σ × Except ε α

/-- `anextawaitable_getiter`: the exception of `_PyCoro_GetAwaitableIter` is passed on; an object
with `tp_iternext` is returned as it is; else its `am_await` is called, its exception passed on, its
result returned when it is an iterator, and the `TypeError` otherwise. -/
def GetiterSpec (F : GetiterFn) : Prop :=
  ∀ (σ α ε : Type) (E : AwEnv σ α ε) (obj : AnextObj α) (s s1 : σ),
    (∀ e, E.awaitableIter obj.wrapped s = (s1, .error e) → F σ α ε E obj s = (s1, .error e)) ∧
    (∀ aw, E.awaitableIter obj.wrapped s = (s1, .ok aw) →
      (E.hasIternext aw = true → F σ α ε E obj s = (s1, .ok aw)) ∧
      (E.hasIternext aw = false → ∀ s2,
        (∀ e, E.amAwait aw s1 = (s2, .error e) → F σ α ε E obj s = (s2, .error e)) ∧
        (∀ na, E.amAwait aw s1 = (s2, .ok na) →
          (E.iterCheck na = true → F σ α ε E obj s = (s2, .ok na)) ∧
          (E.iterCheck na = false → F σ α ε E obj s = (s2, .error (E.typeError
            s!"anext_awaitable.__await__() must return an iterable, not {E.fqName na}"))))))

/-- What the types of CPython guarantee of the slots: `PyIter_Check` asks for a `tp_iternext`
(Objects/abstract.c, `PyIter_Check`), a generator has one, a coroutine has none, and `am_await` of
a coroutine is `coro_await`, whose `coroutine_wrapper` is an iterator. -/
structure CoroSlots.Lawful (C : CoroSlots σ α ε) : Prop where
  iter : ∀ o, C.iterCheck o = true → C.hasIternext o = true
  gen : ∀ o, C.isCoroGen o = true → C.hasIternext o = true
  coro : ∀ o, C.isCoro o = true → C.hasIternext o = false
  wrapper : ∀ o s s1 r, C.isCoro o = true → C.amAwait o s = (s1, .ok r) → C.iterCheck r = true

/-- `anextawaitable_getiter` for each kind of object that `__anext__` can return, with
`_PyCoro_GetAwaitableIter` its own body: the iterator of a coroutine is its `coroutine_wrapper`,
that of a `types.coroutine` generator is itself, that of another object is what its `__await__`
returns, once, if that is an iterator and no coroutine; everything else is one of three
`TypeError`s. -/
def GetiterKinds (F : GetiterFn) : Prop :=
  ∀ (σ α ε : Type) (C : CoroSlots σ α ε), C.Lawful → ∀ (o d : α) (s : σ),
    (C.isCoro o = true → F σ α ε C.env ⟨o, d⟩ s = C.amAwait o s) ∧
    (C.isCoro o = false → C.isCoroGen o = true → F σ α ε C.env ⟨o, d⟩ s = (s, .ok o)) ∧
    (C.isCoro o = false → C.isCoroGen o = false →
      (C.awaitSlot o = none → F σ α ε C.env ⟨o, d⟩ s = (s, .error (C.typeError
        s!"'{String.ofList (truncUtf8 100 (C.tpName o).toList)}' object can't be awaited"))) ∧
      ∀ g, C.awaitSlot o = some g → ∀ s1,
        (∀ e, g s = (s1, .error e) → F σ α ε C.env ⟨o, d⟩ s = (s1, .error e)) ∧
        (∀ r, g s = (s1, .ok r) →
          (C.isCoro r = true ∨ C.isCoroGen r = true → F σ α ε C.env ⟨o, d⟩ s = (s1, .error (C.typeError
            s!"{C.fqName o}.__await__() must return an iterator, not coroutine"))) ∧
          (C.isCoro r = false → C.isCoroGen r = false →
            (C.iterCheck r = false → F σ α ε C.env ⟨o, d⟩ s = (s1, .error (C.typeError
              s!"{C.fqName o}.__await__() must return an iterator, not {C.fqName r}"))) ∧
            (C.iterCheck r = true → F σ α ε C.env ⟨o, d⟩ s = (s1, .ok r)))))

abbrev AnextNextFn := ∀ (σ α ε : Type), AwWorld σ α ε → AnextObj α → σ → σ × Nx α ε

/-- One step of `await anext(aiter, default)`. The iterator of the wrapped awaitable is fetched
afresh; an exception of that, `StopAsyncIteration` too, is passed on as it is. Then the iterator
takes one step: an object it yields is the result, an end without an exception stays one,
`StopAsyncIteration` (a subclass too) becomes `StopIteration(default)` with the default whole, a
tuple too, and any other exception is passed on. -/
def AnextNextSpec (F : AnextNextFn) : Prop :=
  ∀ (σ α ε : Type) (W : AwWorld σ α ε) (obj : AnextObj α) (s s1 : σ),
    (∀ e, anextGetiter W.toAwEnv obj s = (s1, .error e) → F σ α ε W obj s = (s1, .raise e)) ∧
    (∀ aw, anextGetiter W.toAwEnv obj s = (s1, .ok aw) → ∀ s2,
      (∀ v, W.iternext aw s1 = (s2, .item v) → F σ α ε W obj s = (s2, .item v)) ∧
      (W.iternext aw s1 = (s2, .stop) → F σ α ε W obj s = (s2, .stop)) ∧
      (∀ e, W.iternext aw s1 = (s2, .raise e) →
        (W.isStopAsync e = true → F σ α ε W obj s = (s2, .raise (W.stopIteration obj.dflt))) ∧
        (W.isStopAsync e = false → F σ α ε W obj s = (s2, .raise e))))

/-! ## Registered statements -/

def SeqNewAny : Prop := SeqNewSpec @seqIterNew

/-- `iter_iternext`, and exhaustion is for good: once `next` ends, the sequence is gone and every
later call ends too, whatever happens to the rest of the state in between. -/
def SeqNextAny : Prop := SeqNextSpec @seqNext ∧
  ∀ (σ α ε : Type) (W : SeqWorld σ α ε) (st : SeqIt α × σ), (seqNext W st).2 = .stop →
    ∀ (between : σ → σ) (n : Nat), (seqNext W (later (seqNext W) between n (seqNext W st).1)).2 = .stop

def CallNewAny : Prop := CallNewSpec @callIterNew

/-- `calliter_iternext`, and exhaustion is for good, when the iterator has both of its objects or
neither, which `PyCallIter_New` and `calliter_iternext` keep so and the callbacks have to. -/
def CallNextAny : Prop := CallNextSpec @callNext ∧
  ∀ (σ α ε : Type) (W : CallWorld σ α ε),
    (∀ c st, st.1.callable.isSome = st.1.sentinel.isSome →
      (W.call c st).1.1.callable.isSome = (W.call c st).1.1.sentinel.isSome) →
    ∀ st : CallIt α × σ, st.1.callable.isSome = st.1.sentinel.isSome → (callNext W st).2 = .stop →
      ∀ (between : σ → σ) (n : Nat), (callNext W (later (callNext W) between n (callNext W st).1)).2 = .stop

def CallReduceAny : Prop := CallReduceSpec @callReduce
def AnextNewAny : Prop := AnextNewSpec @anextNew
def GetiterAny : Prop := GetiterSpec @anextGetiter ∧ GetiterKinds @anextGetiter
def AnextNextAny : Prop := AnextNextSpec @anextNext

/-- The index of `iter(seq)` never becomes negative, as long as `__getitem__` leaves it in the range
`iter_setstate` keeps it in: what the check at :64-68 is for. False: see `seqIndexInRange_refuted`. -/
def SeqIndexInRange : Prop :=
  ∀ (σ α ε : Type) (W : SeqWorld σ α ε),
    (∀ a i st, 0 ≤ st.1.index → st.1.index ≤ ssizeMax →
      0 ≤ (W.getItem a i st).1.1.index ∧ (W.getItem a i st).1.1.index ≤ ssizeMax) →
    ∀ st : SeqIt α × σ, 0 ≤ st.1.index → st.1.index ≤ ssizeMax → 0 ≤ (seqNext W st).1.1.index

/-! ## Proofs -/

theorem seqNewAny_proven : SeqNewAny := by
  intro σ α ε W s seq
  refine ⟨fun h => by simp [seqIterNew, h], fun h => ⟨fun e he => by simp [seqIterNew, h, he], fun he => by simp [seqIterNew, h, he]⟩⟩

theorem seqNew_unique {F : SeqNewFn} (hF : SeqNewSpec F) (W : SeqWorld σ α ε) (s : σ) (seq : α) :
    F σ α ε W s seq = seqIterNew W s seq := by
  have a := hF σ α ε W s seq
  have b := seqNewAny_proven σ α ε W s seq
  cases h : W.seqCheck seq
  · exact (a.1 h).trans (b.1 h).symm
  · cases ho : W.oom s with
    | none => exact ((a.2 h).2 ho).trans ((b.2 h).2 ho).symm
    | some e => exact ((a.2 h).1 e ho).trans ((b.2 h).1 e ho).symm

theorem seqNext_spec : SeqNextSpec @seqNext := by
  intro σ α ε W it w
  refine ⟨fun h => by simp [seqNext, h], fun seq h => ⟨fun hm => by simp [seqNext, h, hm], fun hm it' w' => ⟨fun v hv => ⟨fun hn => ?_, fun hn => ?_⟩, fun e he => ⟨fun hs => ?_, fun h1 h2 => ?_⟩⟩⟩⟩
  · simp [seqNext, h, hm, hv, incr, hn]
  · simp [seqNext, h, hm, hv, incr, hn]
  · simp [seqNext, h, hm, he, hs]
  · simp [seqNext, h, hm, he, h1, h2]

theorem seqNext_unique {F : SeqNextFn} (hF : SeqNextSpec F) (W : SeqWorld σ α ε) (st : SeqIt α × σ) :
    F σ α ε W st = seqNext W st := by
  obtain ⟨it, w⟩ := st
  have a := hF σ α ε W it w
  have b := seqNext_spec σ α ε W it w
  cases h : it.seq with
  | none => exact (a.1 h).trans (b.1 h).symm
  | some seq =>
    have a := a.2 seq h
    have b := b.2 seq h
    by_cases hm : it.index = ssizeMax
    · exact (a.1 hm).trans (b.1 hm).symm
    · rcases hg : W.getItem seq it.index (it, w) with ⟨⟨it', w'⟩, e | v⟩
      · have a := (a.2 hm it' w').2 e hg
        have b := (b.2 hm it' w').2 e hg
        cases h1 : W.isIndexError e
        · cases h2 : W.isStopIteration e
          · exact (a.2 h1 h2).trans (b.2 h1 h2).symm
          · exact (a.1 (.inr h2)).trans (b.1 (.inr h2)).symm
        · exact (a.1 (.inl h1)).trans (b.1 (.inl h1)).symm
      · have a := (a.2 hm it' w').1 v hg
        have b := (b.2 hm it' w').1 v hg
        by_cases hi : it'.index = ssizeMax
        · exact (a.2 hi).trans (b.2 hi).symm
        · exact (a.1 hi).trans (b.1 hi).symm

theorem seqNext_stop (W : SeqWorld σ α ε) (st : SeqIt α × σ) (h : (seqNext W st).2 = .stop) :
    (seqNext W st).1.1.seq = none := by
  unfold seqNext at h ⊢
  split at h
  · assumption
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · simp_all
        · cases h

theorem seqNext_dead (W : SeqWorld σ α ε) (st : SeqIt α × σ) (h : st.1.seq = none) :
    seqNext W st = (st, .stop) := by simp [seqNext, h]

theorem seqNextAny_proven : SeqNextAny := by
  refine ⟨seqNext_spec, fun σ α ε W st h between n => ?_⟩
  have key : ∀ n, (later (seqNext W) between n (seqNext W st).1).1.seq = none := by
    intro n
    induction n with
    | zero => exact seqNext_stop W st h
    | succ n ih =>
      rw [later, seqNext_dead W (_, between _) ih]; exact ih
  rw [seqNext_dead W _ (key n)]

theorem callNewAny_proven : CallNewAny := by
  intro σ α ε W s c d
  exact ⟨fun e h => by simp [callIterNew, h], fun h => by simp [callIterNew, h]⟩

theorem callNew_unique {F : CallNewFn} (hF : CallNewSpec F) (W : CallWorld σ α ε) (s : σ) (c d : α) :
    F σ α ε W s c d = callIterNew W s c d := by
  have a := hF σ α ε W s c d
  have b := callNewAny_proven σ α ε W s c d
  cases ho : W.oom s with
  | none => exact (a.2 ho).trans (b.2 ho).symm
  | some e => exact (a.1 e ho).trans (b.1 e ho).symm

theorem callNext_spec : CallNextSpec @callNext := by
  intro σ α ε W it w
  refine ⟨fun h => by simp [callNext, h], fun c h it1 w1 => ⟨fun e he => ⟨fun hs => ?_, fun hs => ?_⟩, fun r hr => ⟨fun hs => ?_, fun s hs it2 w2 => ⟨fun hq => ?_, fun hq => ?_, fun e hq => ?_⟩⟩⟩⟩
  · simp [callNext, h, he, hs]
  · simp [callNext, h, he, hs]
  · simp [callNext, h, hr, hs]
  · simp [callNext, h, hr, hs, hq]
  · simp [callNext, h, hr, hs, hq]
  · simp [callNext, h, hr, hs, hq]

theorem callNext_unique {F : CallNextFn} (hF : CallNextSpec F) (W : CallWorld σ α ε)
    (st : CallIt α × σ) : F σ α ε W st = callNext W st := by
  obtain ⟨it, w⟩ := st
  have a := hF σ α ε W it w
  have b := callNext_spec σ α ε W it w
  cases h : it.callable with
  | none => exact (a.1 h).trans (b.1 h).symm
  | some c =>
    rcases hc : W.call c (it, w) with ⟨⟨it1, w1⟩, e | r⟩
    · have a := (a.2 c h it1 w1).1 e hc
      have b := (b.2 c h it1 w1).1 e hc
      cases hs : W.isStopIteration e
      · exact (a.2 hs).trans (b.2 hs).symm
      · exact (a.1 hs).trans (b.1 hs).symm
    · have a := (a.2 c h it1 w1).2 r hc
      have b := (b.2 c h it1 w1).2 r hc
      cases hs : it1.sentinel with
      | none => exact (a.1 hs).trans (b.1 hs).symm
      | some s =>
        rcases hq : W.eq s r (it1, w1) with ⟨⟨it2, w2⟩, e | _ | _⟩
        · exact ((a.2 s hs it2 w2).2.2 e hq).trans ((b.2 s hs it2 w2).2.2 e hq).symm
        · exact ((a.2 s hs it2 w2).1 hq).trans ((b.2 s hs it2 w2).1 hq).symm
        · exact ((a.2 s hs it2 w2).2.1 hq).trans ((b.2 s hs it2 w2).2.1 hq).symm

theorem callNext_stop (W : CallWorld σ α ε)
    (hW : ∀ c st, st.1.callable.isSome = st.1.sentinel.isSome →
      (W.call c st).1.1.callable.isSome = (W.call c st).1.1.sentinel.isSome)
    (st : CallIt α × σ) (hi : st.1.callable.isSome = st.1.sentinel.isSome)
    (h : (callNext W st).2 = .stop) : (callNext W st).1.1.callable = none := by
  cases hc : st.1.callable with
  | none => simp [callNext, hc]
  | some c =>
    have hW := hW c st hi
    rcases hr : W.call c st with ⟨st1, e | r⟩
    · cases hs : W.isStopIteration e
      · simp [callNext, hc, hr, hs] at h
      · simp [callNext, hc, hr, hs]
    · rw [hr] at hW
      cases hs : st1.1.sentinel with
      | none =>
        have : st1.1.callable = none := by simpa [hs] using hW
        simp [callNext, hc, hr, hs, this]
      | some s =>
        rcases hq : W.eq s r st1 with ⟨st2, e | _ | _⟩
        · simp [callNext, hc, hr, hs, hq] at h
        · simp [callNext, hc, hr, hs, hq] at h
        · simp [callNext, hc, hr, hs, hq]

theorem callNext_dead (W : CallWorld σ α ε) (st : CallIt α × σ) (h : st.1.callable = none) :
    callNext W st = (st, .stop) := by simp [callNext, h]

theorem callNextAny_proven : CallNextAny := by
  refine ⟨callNext_spec, fun σ α ε W hW st hi h between n => ?_⟩
  have key : ∀ n, (later (callNext W) between n (callNext W st).1).1.callable = none := by
    intro n
    induction n with
    | zero => exact callNext_stop W hW st hi h
    | succ n ih =>
      rw [later, callNext_dead W (_, between _) ih]; exact ih
  rw [callNext_dead W _ (key n)]

theorem callReduceAny_proven : CallReduceAny := by
  intro σ α ε W st st1
  refine ⟨fun e h => by simp [callReduce, h], fun h => by simp [callReduce, h], fun f h => ⟨fun c s hs => by simp [callReduce, h, hs], fun hs => ?_⟩⟩
  obtain ⟨⟨c, s⟩, w⟩ := st1
  cases c <;> cases s <;> simp_all [callReduce]

theorem callReduce_unique {F : CallReduceFn} (hF : CallReduceSpec F) (W : CallWorld σ α ε)
    (st : CallIt α × σ) : F σ α ε W st = callReduce W st := by
  rcases h : W.lookupIter st with ⟨st1, e | _ | f⟩
  · exact ((hF σ α ε W st st1).1 e h).trans ((callReduceAny_proven σ α ε W st st1).1 e h).symm
  · exact ((hF σ α ε W st st1).2.1 h).trans ((callReduceAny_proven σ α ε W st st1).2.1 h).symm
  · have a := (hF σ α ε W st st1).2.2 f h
    have b := (callReduceAny_proven σ α ε W st st1).2.2 f h
    obtain ⟨⟨c, s⟩, w⟩ := st1
    cases c with
    | none => exact (a.2 (.inl rfl)).trans (b.2 (.inl rfl)).symm
    | some c =>
      cases s with
      | none => exact (a.2 (.inr rfl)).trans (b.2 (.inr rfl)).symm
      | some s => exact (a.1 c s rfl).trans (b.1 c s rfl).symm

theorem anextNewAny_proven : AnextNewAny := by
  intro σ α ε W s a d
  exact ⟨fun e h => by simp [anextNew, h], fun h => by simp [anextNew, h]⟩

theorem anextNew_unique {F : AnextNewFn} (hF : AnextNewSpec F) (W : AwWorld σ α ε) (s : σ) (o d : α) :
    F σ α ε W s o d = anextNew W s o d := by
  have a := hF σ α ε W s o d
  have b := anextNewAny_proven σ α ε W s o d
  cases ho : W.oom s with
  | none => exact (a.2 ho).trans (b.2 ho).symm
  | some e => exact (a.1 e ho).trans (b.1 e ho).symm

theorem getiter_spec : GetiterSpec @anextGetiter := by
  intro σ α ε E obj s s1
  refine ⟨fun e h => by simp [anextGetiter, h], fun aw h => ⟨fun hi => by simp [anextGetiter, h, hi], fun hi s2 => ⟨fun e he => by simp [anextGetiter, h, hi, he], fun na hn => ⟨fun hc => ?_, fun hc => ?_⟩⟩⟩⟩
  · simp [anextGetiter, h, hi, hn, hc]
  · simp [anextGetiter, h, hi, hn, hc]

theorem getiter_unique {F : GetiterFn} (hF : GetiterSpec F) (E : AwEnv σ α ε) (obj : AnextObj α)
    (s : σ) : F σ α ε E obj s = anextGetiter E obj s := by
  rcases h : E.awaitableIter obj.wrapped s with ⟨s1, e | aw⟩
  · exact ((hF σ α ε E obj s s1).1 e h).trans ((getiter_spec σ α ε E obj s s1).1 e h).symm
  · have a := (hF σ α ε E obj s s1).2 aw h
    have b := (getiter_spec σ α ε E obj s s1).2 aw h
    cases hi : E.hasIternext aw
    · rcases hn : E.amAwait aw s1 with ⟨s2, e | na⟩
      · exact ((a.2 hi s2).1 e hn).trans ((b.2 hi s2).1 e hn).symm
      · have a := (a.2 hi s2).2 na hn
        have b := (b.2 hi s2).2 na hn
        cases hc : E.iterCheck na
        · exact (a.2 hc).trans (b.2 hc).symm
        · exact (a.1 hc).trans (b.1 hc).symm
    · exact (a.1 hi).trans (b.1 hi).symm

theorem getiter_kinds : GetiterKinds @anextGetiter := by
  intro σ α ε C hC o d s
  refine ⟨fun h => ?_, fun h1 h2 => ?_, fun h1 h2 => ⟨fun hn => ?_, fun g hg s1 => ⟨fun e he => ?_, fun r hr => ⟨fun hc => ?_, fun h3 h4 => ⟨fun hi => ?_, fun hi => ?_⟩⟩⟩⟩⟩
  · rcases hr : C.amAwait o s with ⟨s1, e | r⟩
    · simp [anextGetiter, CoroSlots.env, getAwaitableIter, h, hC.coro o h, hr]
    · simp [anextGetiter, CoroSlots.env, getAwaitableIter, h, hC.coro o h, hr, hC.wrapper o s s1 r h hr]
  · simp [anextGetiter, CoroSlots.env, getAwaitableIter, h1, h2, hC.gen o h2]
  · simp [anextGetiter, CoroSlots.env, getAwaitableIter, h1, h2, hn]
  · simp [anextGetiter, CoroSlots.env, getAwaitableIter, h1, h2, hg, he]
  · simp [anextGetiter, CoroSlots.env, getAwaitableIter, h1, h2, hg, hr, hc]
  · simp [anextGetiter, CoroSlots.env, getAwaitableIter, h1, h2, hg, hr, h3, h4, hi]
  · simp [anextGetiter, CoroSlots.env, getAwaitableIter, h1, h2, hg, hr, h3, h4, hi, hC.iter r hi]

theorem getiterAny_proven : GetiterAny := ⟨getiter_spec, getiter_kinds⟩

theorem anextNextAny_proven : AnextNextAny := by
  intro σ α ε W obj s s1
  refine ⟨fun e h => by simp [anextNext, h], fun aw h s2 => ⟨fun v hv => by simp [anextNext, h, hv], fun hv => by simp [anextNext, h, hv], fun e he => ⟨fun hs => by simp [anextNext, h, he, hs], fun hs => by simp [anextNext, h, he, hs]⟩⟩⟩

theorem anextNext_unique {F : AnextNextFn} (hF : AnextNextSpec F) (W : AwWorld σ α ε)
    (obj : AnextObj α) (s : σ) : F σ α ε W obj s = anextNext W obj s := by
  rcases h : anextGetiter W.toAwEnv obj s with ⟨s1, e | aw⟩
  · exact ((hF σ α ε W obj s s1).1 e h).trans ((anextNextAny_proven σ α ε W obj s s1).1 e h).symm
  · rcases hn : W.iternext aw s1 with ⟨s2, v | _ | e⟩
    all_goals
      have a := (hF σ α ε W obj s s1).2 aw h s2
      have b := (anextNextAny_proven σ α ε W obj s s1).2 aw h s2
    · exact (a.1 v hn).trans (b.1 v hn).symm
    · exact (a.2.1 hn).trans (b.2.1 hn).symm
    · cases hs : W.isStopAsync e
      · exact ((a.2.2 e hn).2 hs).trans ((b.2.2 e hn).2 hs).symm
      · exact ((a.2.2 e hn).1 hs).trans ((b.2.2 e hn).1 hs).symm

/-- A `__getitem__` that calls `it.__setstate__(sys.maxsize)` on the iterator it is called from
and returns an object. -/
def maxWorld : SeqWorld Unit Nat String where
  isIndexError _ := false
  isStopIteration _ := false
  new c m := c ++ m
  seqCheck _ := true
  getItem _ _ st := (({ st.1 with index := ssizeMax }, st.2), .ok 0)
  oom _ := none
  file := ""

theorem seqIndexInRange_refuted : ¬ SeqIndexInRange := fun h => by
  have := h Unit Nat String maxWorld (fun a i st _ _ => by simp only [maxWorld]; decide)
    (⟨some 0, 0⟩, ()) (by decide) (by decide)
  revert this
  decide +kernel

end PyLean.Bytecode.IterObj.Any

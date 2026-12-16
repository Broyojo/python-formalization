import PyLean.Bytecode.IterObj

/-!
The methods of `iter(seq)` (`__length_hint__`, `__reduce__`, `__setstate__`) and of the
`anext(aiter, default)` awaitable (`send`, `throw`, `close`), `Objects/iterobject.c`,
CPython 3.15.2.

Everything these call out to is a parameter that may raise and may run Python code. For the
sequence iterator the iterator itself is part of the state threaded through every callback,
so a `__len__` or a builtins mapping that advances, exhausts or `__setstate__`s the iterator
being asked is covered. The C code re-reads the iterator after each such call, and so does
the model.
-/

namespace PyLean.Bytecode.IterObj

open PyLean

/-! ## `iter(seq)` methods: lines 85-140 -/

/-- The iterator together with the rest of the interpreter state: what a Python callback
may change. -/
abbrev SeqSt (σ : Type) := SeqIter × σ

/-- What the `seqiterobject` methods call out to. `seq` objects are of type `α`. -/
structure SeqEnv (σ α : Type) where
  /-- `_PyObject_HasLen(seq)`, `Objects/abstract.c:83-86`: a slot test, no code runs. -/
  hasLen : α → Bool
  /-- `PySequence_Size(seq)`, `Objects/abstract.c:1690-1710`: `ok n` is a return of `n ≥ 0`,
  `error e` the `-1` return with `e` set (`slot_sq_length` raises instead of returning a
  negative length, `Objects/typeobject.c`). May run `__len__`, which may touch the iterator. -/
  size : α → SeqSt σ → SeqSt σ × Py Nat
  /-- `PyMapping_GetOptionalItem(PyEval_GetBuiltins(), "iter", &attr)`,
  `Objects/abstract.c:209-225`: `ok (some f)` found (return 1), `ok none` missing (return 0),
  `error e` failed (return -1). A non-dict builtins mapping runs `__getitem__`. -/
  lookupIter : SeqSt σ → SeqSt σ × Py (Option α)

/-- `_PyEval_GetBuiltin(&_Py_ID(iter))`, `Python/ceval.c:2651-2658`. -/
def getBuiltinIter {σ α : Type} (E : SeqEnv σ α) (st : SeqSt σ) : SeqSt σ × Py α :=
  match E.lookupIter st with
  | (st', .error e) => (st', .error e)
  | (st', .ok none) => (st', .error (.named "AttributeError" "iter"))
  | (st', .ok (some f)) => (st', .ok f)

/-- What `__length_hint__` returns: an `int`, or `NotImplemented`. -/
inductive Hint where
  | num (n : Int)
  | notImplemented
  deriving DecidableEq, Repr

/-- `iter_len`, `Objects/iterobject.c:86-105`. `seq` is the object `PySeqIter_New` stored;
`it_seq` is `seq` while `held`, `NULL` after. `it_index` is read after `PySequence_Size`
(line 100), so a `__len__` that moves the iterator is seen. -/
def iterLen {σ α : Type} (E : SeqEnv σ α) (seq : α) (st : SeqSt σ) : SeqSt σ × Py Hint :=
  if st.1.held then
    if E.hasLen seq then
      match E.size seq st with
      | (st', .error e) => (st', .error e)
      | (st', .ok n) =>
        let len := (n : Int) - st'.1.index
        if len ≥ 0 then (st', .ok (.num len)) else (st', .ok (.num 0))
    else (st, .ok .notImplemented)
  else (st, .ok (.num 0))

/-- What `__reduce__` returns: `(f, (seq,), index)` or `(f, ((),))`. -/
inductive Reduced (α : Type) where
  | live (f seq : α) (index : Int)
  | done (f : α)
  deriving DecidableEq, Repr

/-- `iter_reduce`, `Objects/iterobject.c:110-123`. The builtin is fetched first and the
iterator read after (the comment at lines 115-117, gh-101765). A `NULL` from
`_PyEval_GetBuiltin` makes `Py_BuildValue("N...")` return `NULL` with that error kept
(`Python/modsupport.c:465-476`, `do_mktuple` :269-275). -/
def iterReduce {σ α : Type} (E : SeqEnv σ α) (seq : α) (st : SeqSt σ) :
    SeqSt σ × Py (Reduced α) :=
  match getBuiltinIter E st with
  | (st', .error e) => (st', .error e)
  | (st', .ok f) =>
    if st'.1.held then (st', .ok (.live f seq st'.1.index)) else (st', .ok (.done f))

/-- The argument of `__setstate__` as `PyLong_AsSsize_t` sees it: `PyLong_Check` admits
`int` and every subclass (`bool` included) with its value; anything else is `other`
(no `__index__` is called). -/
inductive LongArg where
  | long (v : Int)
  | other
  deriving DecidableEq, Repr

/-- `PyLong_AsSsize_t`, `Objects/longobject.c:708-751`: the error is the `-1` return with an
exception set. -/
def pyLongAsSsizeT : LongArg → Py Int
  | .other => .error (.typeError "an integer is required")
  | .long v =>
    if ssizeMin ≤ v ∧ v ≤ ssizeMax then .ok v
    else .error (.overflowError "Python int too large to convert to C ssize_t")

/-- `iter_setstate`, `Objects/iterobject.c:128-140`. No Python code runs. -/
def iterSetstate (it : SeqIter) (state : LongArg) : SeqIter × Py Unit :=
  match pyLongAsSsizeT state with
  | .error e => (it, .error e)
  | .ok index =>
    if it.held then
      let index := if index < 0 then 0 else index
      ({ it with index := index }, .ok ())
    else (it, .ok ())

/-! ## `anext(aiter, default)` methods: lines 312-461 -/

/-- `anextawaitableobject`, lines 314-317. Neither field changes after
`PyAnextAwaitable_New`. -/
structure AnextObj (α : Type) where
  wrapped : α
  dflt : α

/-- What the `anext` awaitable calls out to: objects `α`, exceptions `ε`, interpreter state
`σ`. Every call may run Python code and raise. -/
structure AwEnv (σ α ε : Type) where
  /-- `_PyCoro_GetAwaitableIter`, `Objects/genobject.c:1246-1284`. -/
  awaitableIter : α → σ → σ × Except ε α
  /-- `Py_TYPE(o)->tp_iternext != NULL`. -/
  hasIternext : α → Bool
  /-- `Py_TYPE(o)->tp_as_async->am_await(o)`. -/
  amAwait : α → σ → σ × Except ε α
  /-- `PyIter_Check`. -/
  iterCheck : α → Bool
  /-- `%T`: the fully qualified type name. -/
  fqName : α → String
  /-- `Py_TYPE(o)->tp_name`. -/
  tpName : α → String
  /-- A `TypeError` with this message. -/
  typeError : String → ε
  /-- `PyObject_GetAttrString`. -/
  getattr : α → String → σ → σ × Except ε α
  /-- `PyCallable_Check`. -/
  callable : α → Bool
  /-- `_PyObject_VectorcallTstate` with these positional arguments. -/
  call : α → List α → σ → σ × Except ε α
  /-- `PyTuple_Check` (subclasses included) and the items. -/
  tupleItems : α → Option (List α)
  /-- `PyErr_ExceptionMatches(PyExc_StopAsyncIteration)`. -/
  isStopAsync : ε → Bool
  /-- `StopIteration(v)`, as `_PyGen_SetStopIterationValue` builds it,
  `Objects/genobject.c:783-798` (`PyObject_CallOneArg`, so a tuple stays whole). -/
  stopIteration : α → ε

/-- `anextawaitable_getiter`, `Objects/iterobject.c:340-368`. -/
def anextGetiter {σ α ε : Type} (E : AwEnv σ α ε) (obj : AnextObj α) (s : σ) :
    σ × Except ε α :=
  match E.awaitableIter obj.wrapped s with
  | (s, .error e) => (s, .error e)
  | (s, .ok aw) =>
    if E.hasIternext aw then (s, .ok aw)
    else
      match E.amAwait aw s with
      | (s, .error e) => (s, .error e)
      | (s, .ok na) =>
        if E.iterCheck na then (s, .ok na)
        else (s, .error (E.typeError
          s!"anext_awaitable.__await__() must return an iterable, not {E.fqName na}"))

/-- `PyObject_CallMethod(o, name, NULL)` (`arg = none`) or `PyObject_CallMethod(o, name, "O",
arg)`, `Objects/call.c:630-650`, `callmethod` :616-627, `_PyObject_CallFunctionVa`
:517-562: a single tuple argument is spread into the arguments (:540-550). -/
def callMethodFmt {σ α ε : Type} (E : AwEnv σ α ε) (o : α) (name : String) (arg : Option α)
    (s : σ) : σ × Except ε α :=
  match E.getattr o name s with
  | (s, .error e) => (s, .error e)
  | (s, .ok f) =>
    if !E.callable f then
      (s, .error (E.typeError
        s!"attribute of type '{String.ofList (truncUtf8 200 (E.tpName f).toList)}' is not callable"))
    else
      match arg with
      | none => E.call f [] s
      | some a =>
        match E.tupleItems a with
        | some xs => E.call f xs s
        | none => E.call f [a] s

/-- `anextawaitable_proxy`, `Objects/iterobject.c:412-437`. -/
def anextProxy {σ α ε : Type} (E : AwEnv σ α ε) (obj : AnextObj α) (meth : String)
    (arg : Option α) (s : σ) : σ × Except ε α :=
  match anextGetiter E obj s with
  | (s, .error e) => (s, .error e)
  | (s, .ok aw) =>
    match callMethodFmt E aw meth arg s with
    | (s, .ok r) => (s, .ok r)
    | (s, .error e) =>
      if E.isStopAsync e then (s, .error (E.stopIteration obj.dflt)) else (s, .error e)

/-- `anextawaitable_send`, lines 441-445 (`METH_O`). -/
def anextSend {σ α ε : Type} (E : AwEnv σ α ε) (obj : AnextObj α) (arg : α) (s : σ) :
    σ × Except ε α :=
  anextProxy E obj "send" (some arg) s

/-- `anextawaitable_throw`, lines 449-453 (`METH_VARARGS`: `args` is the argument tuple). -/
def anextThrow {σ α ε : Type} (E : AwEnv σ α ε) (obj : AnextObj α) (args : α) (s : σ) :
    σ × Except ε α :=
  anextProxy E obj "throw" (some args) s

/-- `anextawaitable_close`, lines 457-461 (`METH_NOARGS`). -/
def anextClose {σ α ε : Type} (E : AwEnv σ α ε) (obj : AnextObj α) (s : σ) :
    σ × Except ε α :=
  anextProxy E obj "close" none s

/-! ## Properties -/

/-- A sequence of `β` that is a Python list: `len` is its length and touches nothing. -/
def listEnv (β : Type) : SeqEnv Unit (List β) where
  hasLen := fun _ => true
  size := fun l st => (st, .ok l.length)
  lookupIter := fun st => (st, .ok none)

/-- `__length_hint__`, whole body, for every sequence, every `__len__` (which may raise or
re-enter the iterator) and every iterator state: an exhausted iterator answers `0` and calls
nothing; a sequence without a length slot gives `NotImplemented` and calls nothing; an error
from `len(seq)` propagates as it is; otherwise the answer is `max(0, len(seq) - index)` with
`index` read after `__len__` returned. And for a list (an honest sequence, of at most
`PY_SSIZE_T_MAX` items as every list is), the hint is exactly the number of items the
iterator still yields: the "estimate of len(list(it))" of `length_hint_doc` (line 107) is
exact. `0 ≤ index` is the `seqiterobject` invariant (`PySeqIter_New` starts at 0,
`iter_iternext` adds 1, `iter_setstate` clamps at 0). -/
def IterLenHint : Prop :=
  (∀ (σ α : Type) (E : SeqEnv σ α) (seq : α) (it : SeqIter) (w : σ),
    iterLen E seq (it, w) =
      if it.held = false then ((it, w), .ok (.num 0))
      else if E.hasLen seq = false then ((it, w), .ok .notImplemented)
      else
        match E.size seq (it, w) with
        | (st, .error e) => (st, .error e)
        | (st, .ok n) => (st, .ok (.num (max 0 ((n : Int) - st.1.index))))) ∧
  (∀ (β : Type) (l : List β) (it : SeqIter), 0 ≤ it.index → (l.length : Int) ≤ ssizeMax →
    (iterLen (listEnv β) l (it, ())).2 =
      .ok (.num (drain (listGet l) (l.length + 1) it).length))

theorem drain_list_length {β : Type} (l : List β) (hl : (l.length : Int) ≤ ssizeMax) :
    ∀ (m : Nat) (k : Int), 0 ≤ k →
      ((drain (listGet l) m ⟨true, k⟩).length : Int) = min (m : Int) (max 0 (l.length - k)) := by
  intro m
  induction m with
  | zero => intro k hk; simp [drain]; omega
  | succ m ih =>
    intro k hk
    by_cases hmax : k = ssizeMax
    · simp [drain, iterIternext, hmax]
      omega
    · by_cases hlt : k < l.length
      · have hget : listGet l k = .ok (l[k.toNat]'(by omega)) := by
          simp [listGet, hk, List.getElem?_eq_getElem (show k.toNat < l.length by omega)]
        simp only [drain, iterIternext, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hmax, hget,
          List.length_cons]
        have := ih (k + 1) (by omega)
        push_cast
        omega
      · have hget : listGet l k = .error (.indexError "list index out of range") := by
          simp [listGet, hk, List.getElem?_eq_none (show l.length ≤ k.toNat by omega)]
        simp [drain, iterIternext, hmax, hget, stopsSeq, isIndexError]
        omega

theorem iterLenHint_proven : IterLenHint := by
  refine ⟨?_, ?_⟩
  · intro σ α E seq it w
    cases hh : it.held
    · simp [iterLen, hh]
    · cases hl : E.hasLen seq
      · simp [iterLen, hh, hl]
      · simp only [iterLen, hh, hl, ↓reduceIte, Bool.true_eq_false]
        rcases E.size seq (it, w) with ⟨st, r⟩
        cases r with
        | error e => rfl
        | ok n =>
          simp only
          split <;> (congr; omega)
  · intro β l it hk hl
    rcases it with ⟨held, k⟩
    cases held
    · simp [iterLen, drain, iterIternext]
    · dsimp only at hk
      have h := drain_list_length l hl (l.length + 1) k hk
      generalize (drain (listGet l) (l.length + 1) ⟨true, k⟩).length = n at h ⊢
      simp only [iterLen, listEnv, ↓reduceIte]
      split <;> simp only [Except.ok.injEq, Hint.num.injEq] <;> omega

/-- `__reduce__`, whole body, for every builtins mapping (which may raise, lack `iter`, bind
`iter` to anything, or run code that moves the iterator): the lookup's error propagates, a
missing `iter` is `AttributeError('iter')`, and otherwise the result is
`(builtins['iter'], (seq,), index)` for a live iterator or `(builtins['iter'], ((),))` for an
exhausted one, judged on the iterator as it is after the lookup (gh-101765). -/
def IterReduceProp : Prop :=
  ∀ (σ α : Type) (E : SeqEnv σ α) (seq : α) (it : SeqIter) (w : σ),
    iterReduce E seq (it, w) =
      match E.lookupIter (it, w) with
      | (st, .error e) => (st, .error e)
      | (st, .ok none) => (st, .error (.named "AttributeError" "iter"))
      | (st, .ok (some f)) =>
        (st, .ok (if st.1.held then .live f seq st.1.index else .done f))

theorem iterReduceProp_proven : IterReduceProp := by
  intro σ α E seq it w
  simp only [iterReduce, getBuiltinIter]
  rcases E.lookupIter (it, w) with ⟨st, r⟩
  rcases r with e | _ | f
  · rfl
  · rfl
  · simp only
    split <;> rfl

/-- `__setstate__`, whole body, for every argument: anything that is not an `int` (a `float`,
a `str`, an object with only `__index__`) is `TypeError('an integer is required')`, an `int`
outside `Py_ssize_t` is the `OverflowError`, both before the iterator is looked at and with
nothing changed; an exhausted iterator ignores a valid index; a live one takes it clamped
at 0. So it never revives an exhausted iterator and, from a non-negative index, never leaves
a negative one. -/
def IterSetstate : Prop :=
  ∀ (it : SeqIter) (state : LongArg),
    iterSetstate it state =
      (match state with
       | .other => (it, .error (.typeError "an integer is required"))
       | .long v =>
         if v < ssizeMin ∨ ssizeMax < v then
           (it, .error (.overflowError "Python int too large to convert to C ssize_t"))
         else if it.held then ({ it with index := max 0 v }, .ok ())
         else (it, .ok ())) ∧
    (iterSetstate it state).1.held = it.held ∧
    (0 ≤ it.index → 0 ≤ (iterSetstate it state).1.index)

theorem iterSetstate_proven : IterSetstate := by
  intro it state
  cases state with
  | other => simp [iterSetstate, pyLongAsSsizeT]
  | long v =>
    by_cases hr : ssizeMin ≤ v ∧ v ≤ ssizeMax
    · have hn : ¬(v < ssizeMin ∨ ssizeMax < v) := by omega
      cases hh : it.held
      · simp [iterSetstate, pyLongAsSsizeT, hr, hh]
      · simp only [iterSetstate, pyLongAsSsizeT, hr, and_self, ↓reduceIte, hh, hn]
        refine ⟨?_, by simp, ?_⟩
        · congr 2; split <;> omega
        · intro _; split <;> omega
    · have hn : v < ssizeMin ∨ ssizeMax < v := by omega
      simp [iterSetstate, pyLongAsSsizeT, hr, hn]

/-- `__length_hint__` is never negative, whatever `__len__` does to the iterator, and
pickling round-trips: rebuilding `iter(seq)` (`PySeqIter_New`, index 0) and calling
`__setstate__` with the pickled index gives back the live iterator `__reduce__` saw, for
every index `seqiterobject` can hold (`0 ≤ index ≤ PY_SSIZE_T_MAX`: it starts at 0,
`iter_iternext` stops at `PY_SSIZE_T_MAX`, `iter_setstate` clamps at 0). -/
def IterLenReduce : Prop :=
  (∀ (σ α : Type) (E : SeqEnv σ α) (seq : α) (st st' : SeqSt σ) (h : Int),
    iterLen E seq st = (st', .ok (.num h)) → 0 ≤ h) ∧
  (∀ (σ α : Type) (E : SeqEnv σ α) (seq f : α) (st st' : SeqSt σ) (k : Int),
    iterReduce E seq st = (st', .ok (.live f seq k)) → 0 ≤ k → k ≤ ssizeMax →
      (iterSetstate seqIterNew (.long k)).1 = st'.1 ∧
      (iterSetstate seqIterNew (.long k)).2 = .ok ())

theorem iterLenReduce_proven : IterLenReduce := by
  refine ⟨?_, ?_⟩
  · intro σ α E seq st st' h hr
    simp only [iterLen] at hr
    split at hr
    · split at hr
      · split at hr
        · simp at hr
        · split at hr
          · simp at hr; omega
          · simp at hr; omega
      · simp at hr
    · simp at hr; omega
  · intro σ α E seq f st st' k hr h0 hm
    have hk : ssizeMin ≤ k := by unfold ssizeMin; omega
    rcases st with ⟨it, w⟩
    rw [iterReduceProp_proven] at hr
    rcases hl : E.lookupIter (it, w) with ⟨st'', r⟩
    rw [hl] at hr
    rcases r with e | _ | g
    · simp at hr
    · simp at hr
    · simp only at hr
      split at hr
      · rename_i hheld
        simp only [Prod.mk.injEq, Except.ok.injEq, Reduced.live.injEq, true_and] at hr
        obtain ⟨h1, -, h3⟩ := hr
        subst h1
        rcases st'' with ⟨⟨held, idx⟩, w'⟩
        simp only at hheld h3
        subst hheld
        subst h3
        simp [iterSetstate, pyLongAsSsizeT, seqIterNew, hk, hm] <;> omega
      · simp at hr

/-- Python's `o.name(*xs)` through `PyObject_GetAttrString`: the call the methods of the
`anext` awaitable stand for. -/
def pyMethodCall {σ α ε : Type} (E : AwEnv σ α ε) (o : α) (name : String) (xs : List α)
    (s : σ) : σ × Except ε α :=
  match E.getattr o name s with
  | (s, .error e) => (s, .error e)
  | (s, .ok f) =>
    if !E.callable f then
      (s, .error (E.typeError
        s!"attribute of type '{String.ofList (truncUtf8 200 (E.tpName f).toList)}' is not callable"))
    else E.call f xs s

/-- What `send`/`throw`/`close` of `anext(aiter, default)` promise (`send_doc`, `throw_doc`,
lines 464-479, and the comment at lines 428-432): get the iterator of the wrapped awaitable
afresh, call its method with the arguments given, and turn a `StopAsyncIteration` from that
call into `StopIteration(default)`. An error while getting the iterator is not translated. -/
def anextRef {σ α ε : Type} (E : AwEnv σ α ε) (obj : AnextObj α) (name : String) (xs : List α)
    (s : σ) : σ × Except ε α :=
  match anextGetiter E obj s with
  | (s, .error e) => (s, .error e)
  | (s, .ok aw) =>
    match pyMethodCall E aw name xs s with
    | (s, .ok r) => (s, .ok r)
    | (s, .error e) => (s, .error (if E.isStopAsync e then E.stopIteration obj.dflt else e))

/-- `anext(aiter, default).send(v)` sends `v` into the wrapped iterator, as `send_doc` says,
for every `v`. False: `send` hands `v` to `PyObject_CallMethod(.., "O", v)`, which spreads a
tuple into separate arguments (`Objects/call.c:540-550`), so `send((1, 2))` calls
`it.send(1, 2)`. -/
def AnextSendForwards : Prop :=
  ∀ (σ α ε : Type) (E : AwEnv σ α ε) (obj : AnextObj α) (v : α) (s : σ),
    anextSend E obj v s = anextRef E obj "send" [v] s

/-- An awaitable iterator whose `send` returns how many arguments it got; object 7 is the
tuple `(1, 2)`. -/
def countEnv : AwEnv Unit Nat PyExc where
  awaitableIter := fun o s => (s, .ok o)
  hasIternext := fun _ => true
  amAwait := fun o s => (s, .ok o)
  iterCheck := fun _ => true
  fqName := fun _ => "t"
  tpName := fun _ => "t"
  typeError := fun m => .typeError m
  getattr := fun _ _ s => (s, .ok 0)
  callable := fun _ => true
  call := fun _ xs s => (s, .ok xs.length)
  tupleItems := fun o => if o = 7 then some [1, 2] else none
  isStopAsync := fun _ => false
  stopIteration := fun _ => .stopIteration

theorem countEnv_send_tuple :
    anextSend countEnv ⟨0, 0⟩ 7 () ≠ anextRef countEnv ⟨0, 0⟩ "send" [7] () := by
  decide +kernel

theorem anextSendForwards_refuted : ¬AnextSendForwards := fun h =>
  countEnv_send_tuple (h Unit Nat PyExc countEnv ⟨0, 0⟩ 7 ())

/-- `send`, whole body, for every wrapped awaitable, value and interpreter state: a value
that is not a tuple is sent as the one argument; a tuple (or subclass) is spread into the
arguments. Everything else is `anextRef`: the iterator is fetched afresh, its error passes
untranslated, an `AttributeError` or the not-callable `TypeError` for `send` and every error
of the call pass through, except `StopAsyncIteration`, which becomes
`StopIteration(default)`. -/
def AnextSend : Prop :=
  ∀ (σ α ε : Type) (E : AwEnv σ α ε) (obj : AnextObj α) (v : α) (s : σ),
    anextSend E obj v s =
      anextRef E obj "send" (match E.tupleItems v with | some xs => xs | none => [v]) s

theorem callMethodFmt_some {σ α ε : Type} (E : AwEnv σ α ε) (o : α) (name : String) (a : α)
    (s : σ) : callMethodFmt E o name (some a) s =
      pyMethodCall E o name (match E.tupleItems a with | some xs => xs | none => [a]) s := by
  simp only [callMethodFmt, pyMethodCall]
  rcases E.getattr o name s with ⟨s', r⟩
  rcases r with e | f
  · rfl
  · simp only
    split
    · rfl
    · split <;> rfl

theorem callMethodFmt_none {σ α ε : Type} (E : AwEnv σ α ε) (o : α) (name : String)
    (s : σ) : callMethodFmt E o name none s = pyMethodCall E o name [] s := by
  simp only [callMethodFmt, pyMethodCall]

theorem anextProxy_ref {σ α ε : Type} (E : AwEnv σ α ε) (obj : AnextObj α) (name : String)
    (arg : Option α) (xs : List α) (s : σ)
    (h : ∀ aw s', callMethodFmt E aw name arg s' = pyMethodCall E aw name xs s') :
    anextProxy E obj name arg s = anextRef E obj name xs s := by
  simp only [anextProxy, anextRef]
  rcases anextGetiter E obj s with ⟨s', r⟩
  rcases r with e | aw
  · rfl
  · simp only [h]
    rcases pyMethodCall E aw name xs s' with ⟨s'', r'⟩
    rcases r' with e | v
    · simp only; split <;> rfl
    · rfl

theorem anextSend_proven : AnextSend := by
  intro σ α ε E obj v s
  exact anextProxy_ref E obj "send" (some v) _ s (fun aw s' => callMethodFmt_some E aw "send" v s')

/-- `throw`, whole body, for every argument tuple (`METH_VARARGS` passes one): the
arguments are passed on spread, `it.throw(*args)`, so the one- and three-argument forms
reach the iterator as given; the rest is `anextRef`. -/
def AnextThrow : Prop :=
  ∀ (σ α ε : Type) (E : AwEnv σ α ε) (obj : AnextObj α) (args : α) (xs : List α) (s : σ),
    E.tupleItems args = some xs →
    anextThrow E obj args s = anextRef E obj "throw" xs s

theorem anextThrow_proven : AnextThrow := by
  intro σ α ε E obj args xs s h
  refine anextProxy_ref E obj "throw" (some args) xs s (fun aw s' => ?_)
  rw [callMethodFmt_some, h]

/-- `close`, whole body: `it.close()` with no arguments, an iterator without `close` gives
its `AttributeError`, and the rest is `anextRef`. -/
def AnextClose : Prop :=
  ∀ (σ α ε : Type) (E : AwEnv σ α ε) (obj : AnextObj α) (s : σ),
    anextClose E obj s = anextRef E obj "close" [] s

theorem anextClose_proven : AnextClose := by
  intro σ α ε E obj s
  exact anextProxy_ref E obj "close" none [] s (fun aw s' => callMethodFmt_none E aw "close" s')

end PyLean.Bytecode.IterObj

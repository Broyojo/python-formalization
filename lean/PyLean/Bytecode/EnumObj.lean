import PyLean.LongObj.EffObj
import PyLean.Bytecode.IterObjAny

/-!
`enumerate` (`Objects/enumobject.c`, CPython 3.15.2, lines 20-289) over arbitrary objects: `enum_new_impl`, `check_keyword`,
`enumerate_vectorcall`, `increment_longindex_lock_held`, `enum_next_long`, `enum_next` and `enum_reduce`.

* `iterable`, `start` and the wrapped iterator are any objects. `__index__`, `__iter__`, `__next__`, a warning filter and
  the `__str__` of a keyword are any function of the state: they can raise any exception, change anything, and use the same
  `enumerate` again, whose counter they get and give back.
* The pairs are a heap: a pair is an address, and `heap[a]?` what it holds, so that the reuse of `en_result` can be told
  from a new tuple. `_PyObject_IsUniquelyReferenced(result)` asks whether anybody else holds a reference to `en_result`:
  `held`, any function of the rest of the state.
* Every allocation can fail (`oom`), with any exception.

Not modelled: what a finalizer of the old item does when a pair is reused (`Py_DECREF(old_item)`, :226 and :267), by the
finalization limit of the project, and the locks of the free-threaded build.
-/

namespace PyLean.Bytecode.IterObj.EnumAny

open PyLean PyLean.EffObj PyLean.Bytecode.IterObj.Any

/-- The state: the tuples `(index, item)` made so far, by address (`none` is `(None, None)`), and everything else. -/
structure Mem (σ α : Type) where
  heap : List (Option (Int × α))
  rest : σ
  deriving DecidableEq

/-- The two fields of `enumobject` that change: `en_index`, and `en_longindex` (`none` is `NULL`). -/
structure Cnt where
  index : Int
  longindex : Option Int
  deriving DecidableEq, Repr

/-- The type of an `enumobject` and the fields that only `enum_new_impl` writes: `en_sit`, and the address `en_result`. -/
structure En (τ α : Type) where
  type : τ
  sit : α
  result : Nat
  deriving DecidableEq

/-- The allocations. -/
inductive Site where
  /-- `tp_alloc`, and the first `en_result` (:53, :81) -/
  | obj | first
  /-- `PyLong_FromSsize_t` (:251, :182) and `PyNumber_Add` (:191) -/
  | index | max | sum
  /-- a new pair (:229, :271) and `Py_BuildValue` (:281, :285) -/
  | pair | reduce
  deriving DecidableEq

structure World (σ τ κ α ε : Type) extends ObjWorld (Mem σ α) α ε where
  oom : Site → Mem σ α → Option ε
  /-- `Py_TYPE(o)->tp_iter`, if there is one -/
  iterSlot : α → Option (SM (Mem σ α) ε α)
  /-- `PySequence_Check` and `PyIter_Check`: slot tests -/
  seqCheck : α → Bool
  iterCheck : α → Bool
  /-- `PySeqIter_New` -/
  seqIter : α → SM (Mem σ α) ε α
  /-- `Py_TYPE(it)->tp_iternext(it)`, with the counter of the `enumerate` that calls it -/
  iternext : α → Cnt × Mem σ α → (Cnt × Mem σ α) × Nx α ε
  /-- somebody besides the `enumerate` holds a reference to the tuple at this address -/
  held : σ → Nat → Bool
  /-- the text of a keyword, and `str()` of it: `none` for an exact `str`, which is its own `str()` -/
  kwText : κ → String
  kwStr : κ → Option (SM (Mem σ α) ε String)

section
variable {σ τ κ α ε β : Type}

/-! ## The bodies -/

/-- `PyObject_GetIter(o)`, Objects/abstract.c:2812-2834. -/
def getIter (W : World σ τ κ α ε) (o : α) : SM (Mem σ α) ε α :=
  match W.iterSlot o with
  | none =>
    if W.seqCheck o then W.seqIter o
    else raise (W.new "TypeError" s!"'{cut200 (W.tpName o)}' object is not iterable")
  | some f => do
    let res ← f
    if !W.iterCheck res then raise (W.new "TypeError" s!"{W.fqName o}.__iter__() must return an iterator, not {W.fqName res}")
    else pure res

/-- `start` as a counter, Objects/enumobject.c:63-71. -/
def cntOf (start : Int) : Cnt :=
  if ssizeMin ≤ start ∧ start ≤ ssizeMax then ⟨start, none⟩ else ⟨ssizeMax, some start⟩

/-- A new tuple. -/
def newTuple (W : World σ τ κ α ε) (site : Site) (p : Option (Int × α)) : SM (Mem σ α) ε Nat := fun m =>
  match W.oom site m with
  | some e => (.error e, m)
  | none => (.ok m.heap.length, { m with heap := m.heap ++ [p] })

/-- `enum_new_impl(type, iterable, start)`, Objects/enumobject.c:48-88; `start` is `none` for `NULL`. -/
def enumNew (W : World σ τ κ α ε) (type : τ) (iterable : α) (start : Option α) : SM (Mem σ α) ε (En τ α × Cnt) := do
  alloc (W.oom .obj)
  let cnt ← match start with
    | some start => do
      let start ← numberIndex W.toObjWorld start
      pure (cntOf start)
    | none => pure ⟨0, none⟩
  let sit ← getIter W iterable
  let result ← newTuple W .first none
  pure (⟨type, sit, result⟩, cnt)

/-- `check_keyword(kwnames, index, name)`, Objects/enumobject.c:90-100, for the keyword `kw` at `index`. -/
def checkKeyword (W : World σ τ κ α ε) (kw : κ) (name : String) : SM (Mem σ α) ε Unit :=
  if W.kwText kw ≠ name then do
    let t ← match W.kwStr kw with
      | none => pure (W.kwText kw)
      | some f => f
    raise (W.new "TypeError" s!"'{t}' is an invalid keyword argument for enumerate()")
  else pure ()

/-- `enumerate_vectorcall(type, args, nargsf, kwnames)`, Objects/enumobject.c:104-153: `args` has the positional arguments
`pos` and after them the values of the keywords `kw`. -/
def enumVectorcall (W : World σ τ κ α ε) (tp : τ) (pos : List α) (kw : List (κ × α)) : SM (Mem σ α) ε (En τ α × Cnt) :=
  let nargs := pos.length
  let nkwargs := kw.length
  match pos ++ kw.map (·.2) with
  -- nargs + nkwargs == 2
  | [a0, a1] =>
    match kw with
    | [(k, _)] => do
      checkKeyword W k "start"
      enumNew W tp a0 (some a1)
    | [(kw0, _), (kw1, _)] =>
      if W.kwText kw0 = "start" then do
        checkKeyword W kw1 "iterable"
        enumNew W tp a1 (some a0)
      else do
        checkKeyword W kw0 "iterable"
        checkKeyword W kw1 "start"
        enumNew W tp a0 (some a1)
    | _ => enumNew W tp a0 (some a1)
  -- nargs + nkwargs == 1
  | [a0] =>
    match kw with
    | [(k, _)] => do
      checkKeyword W k "iterable"
      enumNew W tp a0 none
    | _ => enumNew W tp a0 none
  | _ =>
    if nargs = 0 then raise (W.new "TypeError" "enumerate() missing required argument 'iterable'")
    else raise (W.new "TypeError" s!"enumerate() takes at most 2 arguments ({nargs + nkwargs} given)")

/-- `increment_longindex_lock_held(en)`, Objects/enumobject.c:179-197. -/
def incrLong (W : World σ τ κ α ε) (st : Cnt × Mem σ α) : (Cnt × Mem σ α) × Except ε Int :=
  let step (c : Cnt) (next : Int) : (Cnt × Mem σ α) × Except ε Int :=
    match W.oom .sum st.2 with
    | some e => ((c, st.2), .error e)
    | none => (({ c with longindex := some (next + 1) }, st.2), .ok next)
  match st.1.longindex with
  | none =>
    match W.oom .max st.2 with
    | some e => (st, .error e)
    | none => step { st.1 with longindex := some ssizeMax } ssizeMax
  | some l => step st.1 l

/-- The pair, Objects/enumobject.c:216-229 and :258-271: `result` with new items when nobody else holds it, else a new
tuple. -/
def givePair (W : World σ τ κ α ε) (result : Nat) (index : Int) (item : α) (st : Cnt × Mem σ α) :
    (Cnt × Mem σ α) × Nx Nat ε :=
  if !W.held st.2.rest result then
    ((st.1, { st.2 with heap := st.2.heap.set result (some (index, item)) }), .item result)
  else
    match newTuple W .pair (some (index, item)) st.2 with
    | (.error e, m) => ((st.1, m), .raise e)
    | (.ok a, m) => ((st.1, m), .item a)

/-- `enum_next_long(en, next_item)`, Objects/enumobject.c:200-230. -/
def enumNextLong (W : World σ τ κ α ε) (en : En τ α) (item : α) (st : Cnt × Mem σ α) : (Cnt × Mem σ α) × Nx Nat ε :=
  match incrLong W st with
  | (st, .error e) => (st, .raise e)
  | (st, .ok index) => givePair W en.result index item st

/-- `enum_next(en)`, Objects/enumobject.c:233-272. -/
def enumNext (W : World σ τ κ α ε) (en : En τ α) (st : Cnt × Mem σ α) : (Cnt × Mem σ α) × Nx Nat ε :=
  match W.iternext en.sit st with
  | (st, .stop) => (st, .stop)
  | (st, .raise e) => (st, .raise e)
  | (st, .item item) =>
    let index := st.1.index
    if index = ssizeMax then enumNextLong W en item st
    else
      match W.oom .index st.2 with
      | some e => (st, .raise e)
      | none => givePair W en.result index item ({ st.1 with index := index + 1 }, st.2)

/-- `enum_reduce(en)`, Objects/enumobject.c:275-289: `(type, (iterator, index))`. -/
def enumReduce (W : World σ τ κ α ε) (en : En τ α) (c : Cnt) : SM (Mem σ α) ε (τ × α × Int) := do
  alloc (W.oom .reduce)
  match c.longindex with
  | some l => pure (en.type, en.sit, l)
  | none => pure (en.type, en.sit, c.index)

/-! ## Specifications -/

/-- An allocation is due: its failure is the outcome, and otherwise `k` holds. -/
def OomThen (o : Option ε) (P : ε → Prop) (k : Prop) : Prop := (∀ e, o = some e → P e) ∧ (o = none → k)

/-- `iter(o)`: `tp_iter` is called once and its result must be an iterator; without it a sequence gives the iterator of
`PySeqIter_New`, and any other object the `TypeError`. -/
def IterThen (W : World σ τ κ α ε) (o : α) (m : Mem σ α) (R : Except ε β × Mem σ α) (k : α → Mem σ α → Prop) : Prop :=
  (W.iterSlot o = none →
    (W.seqCheck o = true → Then (W.seqIter o m) R k) ∧
    (W.seqCheck o = false → R = (.error (W.new "TypeError" ("'" ++ cut200 (W.tpName o) ++ "' object is not iterable")), m))) ∧
  ∀ f, W.iterSlot o = some f → Then (f m) R fun it m =>
    (W.iterCheck it = true → k it m) ∧
    (W.iterCheck it = false →
      R = (.error (W.new "TypeError" (W.fqName o ++ ".__iter__() must return an iterator, not " ++ W.fqName it)), m))

abbrev NewFn := ∀ (σ τ κ α ε : Type), World σ τ κ α ε → τ → α → Option α → SM (Mem σ α) ε (En τ α × Cnt)

/-- What `enum_new_impl(type, iterable, start)` gives, once `start` has the value `i`: `iter(iterable)` is taken, and the
new object has the type it was asked for, that iterator, a tuple `(None, None)` of its own, and `i` as its counter: in
`en_index` when it fits a `Py_ssize_t`, else in `en_longindex` with `en_index` at the maximum. -/
def NewFrom (W : World σ τ κ α ε) (type : τ) (iterable : α) (i : Int) (m : Mem σ α)
    (R : Except ε (En τ α × Cnt) × Mem σ α) : Prop :=
  IterThen W iterable m R fun it m => OomThen (W.oom .first m) (fun e => R = (.error e, m)) <|
    (ssizeMin ≤ i → i ≤ ssizeMax →
      R = (.ok (⟨type, it, m.heap.length⟩, ⟨i, none⟩), ⟨m.heap ++ [none], m.rest⟩)) ∧
    (i < ssizeMin ∨ ssizeMax < i →
      R = (.ok (⟨type, it, m.heap.length⟩, ⟨ssizeMax, some i⟩), ⟨m.heap ++ [none], m.rest⟩))

/-- `enum_new_impl(type, iterable, start)`: first the object is allocated, then `start` is converted with
`PyNumber_Index`, and only then `iter(iterable)` is taken, each of which can raise and ends it there; a `start` left out
is 0 and runs nothing. -/
def EnumNewIs (F : NewFn) : Prop :=
  ∀ (σ τ κ α ε : Type) (W : World σ τ κ α ε) (type : τ) (iterable : α) (start : Option α) (m : Mem σ α),
    let R := F σ τ κ α ε W type iterable start m
    OomThen (W.oom .obj m) (fun e => R = (.error e, m)) <|
      (start = none → NewFrom W type iterable 0 m R) ∧
      ∀ o, start = some o → IndexThen W.toObjWorld o m R fun i m => NewFrom W type iterable i m R

/-- The `TypeError` for the keyword `kw`: its text is `str(kw)`, which runs code for an instance of a subclass of `str` and
can raise something else. -/
def BadKeyword (W : World σ τ κ α ε) (kw : κ) (m : Mem σ α) (R : Except ε β × Mem σ α) : Prop :=
  (W.kwStr kw = none →
    R = (.error (W.new "TypeError" ("'" ++ W.kwText kw ++ "' is an invalid keyword argument for enumerate()")), m)) ∧
  ∀ f, W.kwStr kw = some f → Then (f m) R fun t m =>
    R = (.error (W.new "TypeError" ("'" ++ t ++ "' is an invalid keyword argument for enumerate()")), m)

abbrev CheckFn := ∀ (σ τ κ α ε : Type), World σ τ κ α ε → κ → String → SM (Mem σ α) ε Unit

/-- `check_keyword(kwnames, index, name)`: nothing happens when the keyword is `name`, and else it is the `TypeError`. -/
def CheckKeywordIs (F : CheckFn) : Prop :=
  ∀ (σ τ κ α ε : Type) (W : World σ τ κ α ε) (kw : κ) (name : String) (m : Mem σ α),
    (W.kwText kw = name → F σ τ κ α ε W kw name m = (.ok (), m)) ∧ (W.kwText kw ≠ name → BadKeyword W kw m (F σ τ κ α ε W kw name m))

abbrev VectorcallFn := ∀ (σ τ κ α ε : Type), World σ τ κ α ε → τ → List α → List (κ × α) → SM (Mem σ α) ε (En τ α × Cnt)

/-- `enumerate(*pos, **kw)` for every list of positional arguments and of keywords, in the order of the call. The iterable
and the start are found by position or by name, the two names in either order, and `enum_new_impl` gets them. With one or
two arguments in all, the first keyword that is not the name that may stand there is the `TypeError` for it; with none in
all, or three and more that are all keywords, `iterable` is missing; and any other call has too many arguments, whatever
the keywords are. -/
def VectorcallIs (F : VectorcallFn) : Prop :=
  ∀ (σ τ κ α ε : Type) (W : World σ τ κ α ε) (tp : τ) (m : Mem σ α),
    (∀ a, F σ τ κ α ε W tp [a] [] m = enumNew W tp a none m) ∧
    (∀ a b, F σ τ κ α ε W tp [a, b] [] m = enumNew W tp a (some b) m) ∧
    (∀ a k b,
      (W.kwText k = "start" → F σ τ κ α ε W tp [a] [(k, b)] m = enumNew W tp a (some b) m) ∧
      (W.kwText k ≠ "start" → BadKeyword W k m (F σ τ κ α ε W tp [a] [(k, b)] m))) ∧
    (∀ k a,
      (W.kwText k = "iterable" → F σ τ κ α ε W tp [] [(k, a)] m = enumNew W tp a none m) ∧
      (W.kwText k ≠ "iterable" → BadKeyword W k m (F σ τ κ α ε W tp [] [(k, a)] m))) ∧
    (∀ k a l b,
      (W.kwText k = "iterable" → W.kwText l = "start" → F σ τ κ α ε W tp [] [(k, a), (l, b)] m = enumNew W tp a (some b) m) ∧
      (W.kwText k = "start" → W.kwText l = "iterable" → F σ τ κ α ε W tp [] [(k, a), (l, b)] m = enumNew W tp b (some a) m) ∧
      (W.kwText k = "iterable" → W.kwText l ≠ "start" → BadKeyword W l m (F σ τ κ α ε W tp [] [(k, a), (l, b)] m)) ∧
      (W.kwText k = "start" → W.kwText l ≠ "iterable" → BadKeyword W l m (F σ τ κ α ε W tp [] [(k, a), (l, b)] m)) ∧
      (W.kwText k ≠ "iterable" → W.kwText k ≠ "start" → BadKeyword W k m (F σ τ κ α ε W tp [] [(k, a), (l, b)] m))) ∧
    (∀ kw, kw = [] ∨ 3 ≤ kw.length →
      F σ τ κ α ε W tp [] kw m = (.error (W.new "TypeError" "enumerate() missing required argument 'iterable'"), m)) ∧
    (∀ pos kw, pos ≠ [] → 3 ≤ pos.length + kw.length →
      F σ τ κ α ε W tp pos kw m = (.error (W.new "TypeError"
        ("enumerate() takes at most 2 arguments (" ++ toString (pos.length + kw.length) ++ " given)")), m))

abbrev IncrFn := ∀ (σ τ κ α ε : Type), World σ τ κ α ε → Cnt × Mem σ α → (Cnt × Mem σ α) × Except ε Int

/-- `increment_longindex_lock_held(en)`, where `NULL` for `en_longindex` stands for `PY_SSIZE_T_MAX`: the value `l` it had is
the result and `l + 1` is stored. When `l + 1` cannot be made, `en_longindex` is `l` still and the exception is the
outcome. -/
def IncrIs (F : IncrFn) : Prop :=
  ∀ (σ τ κ α ε : Type) (W : World σ τ κ α ε) (i : Int) (li : Option Int) (m : Mem σ α),
    let l := li.getD ssizeMax
    (∀ e, li = none → W.oom .max m = some e → F σ τ κ α ε W (⟨i, li⟩, m) = ((⟨i, none⟩, m), .error e)) ∧
    (li ≠ none ∨ W.oom .max m = none →
      (∀ e, W.oom .sum m = some e → F σ τ κ α ε W (⟨i, li⟩, m) = ((⟨i, some l⟩, m), .error e)) ∧
      (W.oom .sum m = none → F σ τ κ α ε W (⟨i, li⟩, m) = ((⟨i, some (l + 1)⟩, m), .ok l)))

/-- The outcome `R` is the pair `(index, item)` with the counter `c`: the tuple of the `enumerate` with these two in it when
nobody else holds that one, and else a new tuple, with no other one changed. -/
def PairIs (W : World σ τ κ α ε) (en : En τ α) (index : Int) (item : α) (c : Cnt) (m : Mem σ α)
    (R : (Cnt × Mem σ α) × Nx Nat ε) : Prop :=
  (W.held m.rest en.result = false →
    R = ((c, ⟨m.heap.set en.result (some (index, item)), m.rest⟩), .item en.result)) ∧
  (W.held m.rest en.result = true → OomThen (W.oom .pair m) (fun e => R = ((c, m), .raise e))
    (R = ((c, ⟨m.heap ++ [some (index, item)], m.rest⟩), .item m.heap.length)))

abbrev NextLongFn := ∀ (σ τ κ α ε : Type), World σ τ κ α ε → En τ α → α → Cnt × Mem σ α → (Cnt × Mem σ α) × Nx Nat ε

/-- `enum_next_long(en, next_item)`: the pair of the index that `increment_longindex_lock_held` gives and the item; when it
fails, its exception, and the item is dropped. -/
def NextLongIs (F : NextLongFn) : Prop :=
  ∀ (σ τ κ α ε : Type) (W : World σ τ κ α ε) (en : En τ α) (item : α) (st : Cnt × Mem σ α) (c : Cnt) (m : Mem σ α),
    (∀ e, incrLong W st = ((c, m), .error e) → F σ τ κ α ε W en item st = ((c, m), .raise e)) ∧
    ∀ i, incrLong W st = ((c, m), .ok i) → PairIs W en i item c m (F σ τ κ α ε W en item st)

abbrev NextFn := ∀ (σ τ κ α ε : Type), World σ τ κ α ε → En τ α → Cnt × Mem σ α → (Cnt × Mem σ α) × Nx Nat ε

/-- `next(en)`: the wrapped iterator is stepped once, first. Its end and its exception are the outcome, with everything as
that call left it, so the counter has not moved. After an item the counter is read, as that call left it: below
`PY_SSIZE_T_MAX` it is the index of the pair, and one is added; at `PY_SSIZE_T_MAX` it is `enum_next_long` with the
item. -/
def NextIs (F : NextFn) : Prop :=
  ∀ (σ τ κ α ε : Type) (W : World σ τ κ α ε) (en : En τ α) (st : Cnt × Mem σ α) (c : Cnt) (m : Mem σ α),
    (W.iternext en.sit st = ((c, m), .stop) → F σ τ κ α ε W en st = ((c, m), .stop)) ∧
    (∀ e, W.iternext en.sit st = ((c, m), .raise e) → F σ τ κ α ε W en st = ((c, m), .raise e)) ∧
    ∀ item, W.iternext en.sit st = ((c, m), .item item) →
      (c.index = ssizeMax → F σ τ κ α ε W en st = enumNextLong W en item (c, m)) ∧
      (c.index ≠ ssizeMax → OomThen (W.oom .index m) (fun e => F σ τ κ α ε W en st = ((c, m), .raise e))
        (PairIs W en c.index item ⟨c.index + 1, c.longindex⟩ m (F σ τ κ α ε W en st)))

abbrev ReduceFn := ∀ (σ τ κ α ε : Type), World σ τ κ α ε → En τ α → Cnt → SM (Mem σ α) ε (τ × α × Int)

/-- `en.__reduce__()` is `(type(en), (iterator, index))`: the index is `en_longindex` when there is one, else `en_index`. -/
def ReduceIs (F : ReduceFn) : Prop :=
  ∀ (σ τ κ α ε : Type) (W : World σ τ κ α ε) (en : En τ α) (i : Int) (m : Mem σ α),
    OomThen (W.oom .reduce m) (fun e => ∀ li, F σ τ κ α ε W en ⟨i, li⟩ m = (.error e, m)) <|
      F σ τ κ α ε W en ⟨i, none⟩ m = (.ok (en.type, en.sit, i), m) ∧
      ∀ l, F σ τ κ α ε W en ⟨i, some l⟩ m = (.ok (en.type, en.sit, l), m)

/-! ### What follows for a whole loop -/

/-- The index of the next pair. -/
def Cnt.val (c : Cnt) : Int := c.longindex.getD c.index

/-- The counters there are: `en_longindex` is only set with `en_index` at the maximum, and `en_index` is a `Py_ssize_t`. -/
def Cnt.Ok (c : Cnt) : Prop := c.index ≤ ssizeMax ∧ (c.longindex ≠ none → c.index = ssizeMax)

/-- A pair that somebody holds never changes, whatever the wrapped iterator does: after `next(en)` it is what the call of
the wrapped iterator left, and the pair that `next(en)` returns is one that nobody held. -/
def KeptPairs : Prop :=
  ∀ (σ τ κ α ε : Type) (W : World σ τ κ α ε) (en : En τ α) (st : Cnt × Mem σ α) (a : Nat),
    let m := (W.iternext en.sit st).1.2
    a < m.heap.length → W.held m.rest a = true →
    (enumNext W en st).1.2.heap[a]? = m.heap[a]? ∧ (enumNext W en st).2 ≠ .item a

/-- The outcomes of `n` calls of `next(en)`, each pair as it is when it is returned; `between k` is what other code does to
the rest of the state after the `k`th call, keeping or dropping the pair included. -/
def outcomes (W : World σ τ κ α ε) (en : En τ α) (between : Nat → σ → σ) : Nat → Cnt × Mem σ α → List (Nx (Option (Int × α)) ε)
  | 0, _ => []
  | n + 1, st =>
    let (st, r) := enumNext W en st
    let r := match r with
      | .item a => .item (st.2.heap[a]?.getD none)
      | .stop => .stop
      | .raise e => .raise e
    r :: outcomes W en between n (st.1, ⟨st.2.heap, between n st.2.rest⟩)

/-- The outcomes of `n` calls of `next(it)` with the same code between them. -/
def itOutcomes (step : σ → σ × Nx α ε) (between : Nat → σ → σ) : Nat → σ → List (Nx α ε)
  | 0, _ => []
  | n + 1, r => (step r).2 :: itOutcomes step between n (between n (step r).1)

/-- The items numbered from `i` on; an end and an exception stay and take no number. -/
def numbered : Int → List (Nx α ε) → List (Nx (Option (Int × α)) ε)
  | _, [] => []
  | i, .item v :: t => .item (some (i, v)) :: numbered (i + 1) t
  | i, .stop :: t => .stop :: numbered i t
  | i, .raise e :: t => .raise e :: numbered i t

/-- The number of items. -/
def items : List (Nx α ε) → Nat
  | [] => 0
  | .item _ :: t => items t + 1
  | _ :: t => items t

/-- The counter and the memory after these `n` calls. -/
def after (W : World σ τ κ α ε) (en : En τ α) (between : Nat → σ → σ) : Nat → Cnt × Mem σ α → Cnt × Mem σ α
  | 0, st => st
  | n + 1, st =>
    let st := (enumNext W en st).1
    after W en between n (st.1, ⟨st.2.heap, between n st.2.rest⟩)

/-- `enumerate(it, start)` is `it` with its items numbered `start`, `start + 1`, ..., for every int `start`, past
`PY_SSIZE_T_MAX` too, whatever ends or interrupts `it`: after an exception the next item has the number that was due. And
`__reduce__` gives the number that is due, so that `enumerate(it, that)` goes on with it. For an iterator that does not use
this `enumerate` itself, and with memory enough; `step` is what it does to the rest of the state. -/
def Numbers : Prop :=
  ∀ (σ τ κ α ε : Type) (W : World σ τ κ α ε) (en : En τ α) (step : σ → σ × Nx α ε) (between : Nat → σ → σ),
    (∀ site m, W.oom site m = none) →
    (∀ c h r, W.iternext en.sit (c, ⟨h, r⟩) = ((c, ⟨h, (step r).1⟩), (step r).2)) →
    ∀ (start : Int) (n : Nat) (m : Mem σ α), en.result < m.heap.length →
      let its := itOutcomes step between n m.rest
      outcomes W en between n (cntOf start, m) = numbered start its ∧
      let st := after W en between n (cntOf start, m)
      enumReduce W en st.1 st.2 = (.ok (en.type, en.sit, start + items its), st.2)

/-! ## Proofs -/

theorem iter_step {W : World σ τ κ α ε} {o : α} {f : α → SM (Mem σ α) ε β} {m : Mem σ α} {R : Except ε β × Mem σ α}
    {k : α → Mem σ α → Prop} (hR : R = (getIter W o >>= f) m) (h : ∀ a s', R = f a s' → k a s') : IterThen W o m R k := by
  refine ⟨fun hs => ⟨fun hc => ?_, fun hc => ?_⟩, fun g hg => ?_⟩
  · simp only [getIter, hs, hc, ite_true] at hR
    exact then_step hR h
  · rw [hR]; simp only [getIter, hs, hc, Bool.false_eq_true, ite_false, raise_bind, raise_run]
    simp [toString, String.append_assoc]
  · simp only [getIter, hg, bind_assoc'] at hR
    refine then_step hR fun it m hR => ⟨fun hc => h _ _ ?_, fun hc => ?_⟩
    · rw [hR]; simp only [hc, Bool.not_true, Bool.false_eq_true, ite_false]; rfl
    · rw [hR]; simp only [hc, Bool.not_false, ite_true, raise_bind, raise_run]
      simp [toString, String.append_assoc]

theorem iter_det {W : World σ τ κ α ε} {o : α} {m : Mem σ α} {R R' : Except ε β × Mem σ α} {k k' : α → Mem σ α → Prop}
    (h : IterThen W o m R k) (h' : IterThen W o m R' k') (hk : ∀ a s, k a s → k' a s → R = R') : R = R' := by
  cases hs : W.iterSlot o with
  | none =>
    cases hc : W.seqCheck o with
    | true => exact then_det ((h.1 hs).1 hc) ((h'.1 hs).1 hc) hk
    | false => rw [(h.1 hs).2 hc, (h'.1 hs).2 hc]
  | some g =>
    refine then_det (h.2 g hs) (h'.2 g hs) fun it m a b => ?_
    cases hc : W.iterCheck it with
    | true => exact hk _ _ (a.1 hc) (b.1 hc)
    | false => rw [a.2 hc, b.2 hc]

theorem oom_step {o : Mem σ α → Option ε} {f : Unit → SM (Mem σ α) ε β} {m : Mem σ α} {R : Except ε β × Mem σ α} {k : Prop}
    (hR : R = (alloc o >>= f) m) (h : R = f () m → k) : OomThen (o m) (fun e => R = (.error e, m)) k := by
  refine ⟨fun e he => ?_, fun he => h ?_⟩ <;> rw [hR] <;> simp only [bind_run, alloc, he]

theorem oom_det {o : Option ε} {R R' : β} {g : ε → β} {k k' : Prop} (h : OomThen o (fun e => R = g e) k)
    (h' : OomThen o (fun e => R' = g e) k') (hk : k → k' → R = R') : R = R' := by
  cases o with
  | none => exact hk (h.2 rfl) (h'.2 rfl)
  | some e => rw [h.1 e rfl, h'.1 e rfl]

theorem newFrom_step {W : World σ τ κ α ε} {type : τ} {iterable : α} {i : Int} {c : Cnt} (hc : c = cntOf i) {m : Mem σ α}
    {R : Except ε (En τ α × Cnt) × Mem σ α}
    (hR : R = (do
      let sit ← getIter W iterable
      let result ← newTuple W .first none
      pure (⟨type, sit, result⟩, c) : SM (Mem σ α) ε (En τ α × Cnt)) m) : NewFrom W type iterable i m R := by
  subst hc
  refine iter_step hR fun it m hR => ⟨fun e he => ?_, fun he => ⟨fun h1 h2 => ?_, fun h => ?_⟩⟩
  · rw [hR]; simp only [bind_run, newTuple, he]
  · rw [hR]; simp only [bind_run, newTuple, he, pure_run, cntOf, h1, h2, and_self, ite_true]
  · rw [hR]; simp only [bind_run, newTuple, he, pure_run, cntOf]
    rw [ite_eq_right (by omega)]

theorem newFrom_det {W : World σ τ κ α ε} {type : τ} {iterable : α} {i : Int} {m : Mem σ α}
    {R R' : Except ε (En τ α × Cnt) × Mem σ α} (h : NewFrom W type iterable i m R) (h' : NewFrom W type iterable i m R') :
    R = R' := by
  refine iter_det h h' fun it m a b => oom_det a b fun a b => ?_
  by_cases hi : ssizeMin ≤ i ∧ i ≤ ssizeMax
  · rw [a.1 hi.1 hi.2, b.1 hi.1 hi.2]
  · have : i < ssizeMin ∨ ssizeMax < i := by omega
    rw [a.2 this, b.2 this]

theorem enumNew_is : EnumNewIs @enumNew := by
  intro σ τ κ α ε W type iterable start m
  refine oom_step rfl fun hR => ⟨fun h => ?_, fun o h => ?_⟩
  · subst h
    exact newFrom_step (i := 0) (by decide) hR
  · subst h
    exact index_step hR fun i m hR => newFrom_step rfl hR

theorem enumNew_unique {F : NewFn} (h : EnumNewIs F) (W : World σ τ κ α ε) (type : τ) (iterable : α) (start : Option α)
    (m : Mem σ α) : F σ τ κ α ε W type iterable start m = enumNew W type iterable start m := by
  refine oom_det (h σ τ κ α ε W type iterable start m) (enumNew_is σ τ κ α ε W type iterable start m) fun a b => ?_
  cases start with
  | none => exact newFrom_det (a.1 rfl) (b.1 rfl)
  | some o => exact index_det (a.2 o rfl) (b.2 o rfl) fun _ _ a b => newFrom_det a b

theorem bad_step {W : World σ τ κ α ε} {kw : κ} {name : String} (h : W.kwText kw ≠ name) (f : Unit → SM (Mem σ α) ε β)
    (m : Mem σ α) : BadKeyword W kw m ((checkKeyword W kw name >>= f) m) := by
  have e : ∀ t : String, s!"'{t}' is an invalid keyword argument for enumerate()" =
      "'" ++ t ++ "' is an invalid keyword argument for enumerate()" := by
    intro t; simp [toString, String.append_assoc]
  refine ⟨fun hs => ?_, fun g hg => ?_⟩
  · simp only [checkKeyword, h, ne_eq, not_false_eq_true, ite_true, hs, pure_bind', raise_bind, raise_run, e]
  · simp only [checkKeyword, h, ne_eq, not_false_eq_true, ite_true, hg, bind_assoc', raise_bind]
    refine then_step rfl fun t m hR => ?_
    rw [hR, raise_run, e]

theorem check_ok {W : World σ τ κ α ε} {kw : κ} {name : String} (h : W.kwText kw = name) :
    checkKeyword W kw name = pure () := by
  simp [checkKeyword, h]

theorem bad_det {W : World σ τ κ α ε} {kw : κ} {m : Mem σ α} {R R' : Except ε β × Mem σ α} (h : BadKeyword W kw m R)
    (h' : BadKeyword W kw m R') : R = R' := by
  cases hs : W.kwStr kw with
  | none => rw [h.1 hs, h'.1 hs]
  | some f => exact then_det (h.2 f hs) (h'.2 f hs) fun _ _ a b => a.trans b.symm

theorem bind_pure_unit (x : SM σ ε Unit) : (x >>= fun _ => pure ()) = x := by
  funext s; simp only [bind_run]; rcases x s with ⟨_ | _, _⟩ <;> rfl

theorem checkKeyword_is : CheckKeywordIs @checkKeyword := by
  intro σ τ κ α ε W kw name m
  refine ⟨fun h => by rw [check_ok h]; rfl, fun h => ?_⟩
  have := bad_step h (fun _ => (pure () : SM (Mem σ α) ε Unit)) m
  rwa [bind_pure_unit] at this

theorem checkKeyword_unique {F : CheckFn} (h : CheckKeywordIs F) (W : World σ τ κ α ε) (kw : κ) (name : String)
    (m : Mem σ α) : F σ τ κ α ε W kw name m = checkKeyword W kw name m := by
  have a := h σ τ κ α ε W kw name m
  have b := checkKeyword_is σ τ κ α ε W kw name m
  by_cases hk : W.kwText kw = name
  · rw [a.1 hk, b.1 hk]
  · exact bad_det (a.2 hk) (b.2 hk)

theorem vectorcall_is : VectorcallIs @enumVectorcall := by
  intro σ τ κ α ε W tp m
  refine ⟨fun a => rfl, fun a b => rfl, fun a k b => ⟨fun h => ?_, fun h => ?_⟩, fun k a => ⟨fun h => ?_, fun h => ?_⟩,
    fun k a l b => ⟨fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_⟩, fun kw h => ?_,
    fun pos kw h1 h2 => ?_⟩
  · simp only [enumVectorcall, List.map, List.cons_append, List.nil_append, check_ok h, pure_bind']
  · simp only [enumVectorcall, List.map, List.cons_append, List.nil_append]; exact bad_step h _ m
  · simp only [enumVectorcall, List.map, List.nil_append, check_ok h, pure_bind']
  · simp only [enumVectorcall, List.map, List.nil_append]; exact bad_step h _ m
  · have : W.kwText k ≠ "start" := by rw [h1]; decide
    simp only [enumVectorcall, List.map, List.nil_append, this, ite_false, check_ok h1, check_ok h2, pure_bind']
  · simp only [enumVectorcall, List.map, List.nil_append, h1, ite_true, check_ok h2, pure_bind']
  · have : W.kwText k ≠ "start" := by rw [h1]; decide
    simp only [enumVectorcall, List.map, List.nil_append, this, ite_false, check_ok h1, pure_bind']
    exact bad_step h2 _ m
  · simp only [enumVectorcall, List.map, List.nil_append, h1, ite_true]
    exact bad_step h2 _ m
  · simp only [enumVectorcall, List.map, List.nil_append, h2, ite_false]
    exact bad_step h1 _ m
  · match kw, h with
    | [], _ => rfl
    | [_], h => simp at h
    | [_, _], h => simp at h
    | _ :: _ :: _ :: _, _ => rfl
  · have e : ∀ n : Nat, s!"enumerate() takes at most 2 arguments ({n} given)" =
        "enumerate() takes at most 2 arguments (" ++ toString n ++ " given)" := by
      intro n; simp [toString, String.append_assoc]
    have h0 : pos.length ≠ 0 := by simpa using h1
    have hl : (pos ++ kw.map (·.2)).length = pos.length + kw.length := by simp
    obtain ⟨a, b, c, t, hs⟩ : ∃ a b c t, pos ++ kw.map (·.2) = a :: b :: c :: t := by
      match pos ++ kw.map (·.2), hl with
      | a :: b :: c :: t, _ => exact ⟨a, b, c, t, rfl⟩
      | [], hl | [_], hl | [_, _], hl => simp at hl; omega
    simp only [enumVectorcall, hs, h0, ite_false, raise_run, e]

theorem vectorcall_unique {F : VectorcallFn} (h : VectorcallIs F) (W : World σ τ κ α ε) (tp : τ) (pos : List α)
    (kw : List (κ × α)) (m : Mem σ α) : F σ τ κ α ε W tp pos kw m = enumVectorcall W tp pos kw m := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h σ τ κ α ε W tp m
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := vectorcall_is σ τ κ α ε W tp m
  match pos, kw with
  | [], [] => rw [a6 _ (.inl rfl), b6 _ (.inl rfl)]
  | [], [(k, a)] =>
    by_cases hk : W.kwText k = "iterable"
    · rw [(a4 k a).1 hk, (b4 k a).1 hk]
    · exact bad_det ((a4 k a).2 hk) ((b4 k a).2 hk)
  | [], [(k, a), (l, b)] =>
    have x := a5 k a l b
    have y := b5 k a l b
    by_cases h1 : W.kwText k = "iterable"
    · by_cases h2 : W.kwText l = "start"
      · rw [x.1 h1 h2, y.1 h1 h2]
      · exact bad_det (x.2.2.1 h1 h2) (y.2.2.1 h1 h2)
    · by_cases h3 : W.kwText k = "start"
      · by_cases h2 : W.kwText l = "iterable"
        · rw [x.2.1 h3 h2, y.2.1 h3 h2]
        · exact bad_det (x.2.2.2.1 h3 h2) (y.2.2.2.1 h3 h2)
      · exact bad_det (x.2.2.2.2 h1 h3) (y.2.2.2.2 h1 h3)
  | [], k :: l :: o :: t => rw [a6 _ (.inr (by simp)), b6 _ (.inr (by simp))]
  | [a], [] => rw [a1, b1]
  | [a], [(k, b)] =>
    by_cases hk : W.kwText k = "start"
    · rw [(a3 a k b).1 hk, (b3 a k b).1 hk]
    · exact bad_det ((a3 a k b).2 hk) ((b3 a k b).2 hk)
  | [a], k :: l :: t => rw [a7 _ _ (by simp) (by simp; omega), b7 _ _ (by simp) (by simp; omega)]
  | [a, b], [] => rw [a2, b2]
  | [a, b], k :: t => rw [a7 _ _ (by simp) (by simp; omega), b7 _ _ (by simp) (by simp; omega)]
  | a :: b :: c :: t, kw => rw [a7 _ _ (by simp) (by simp; omega), b7 _ _ (by simp) (by simp; omega)]

theorem incr_is : IncrIs @incrLong := by
  intro σ τ κ α ε W i li m
  refine ⟨fun e h he => by subst h; simp [incrLong, he], fun h => ⟨fun e he => ?_, fun he => ?_⟩⟩ <;>
    cases li <;> simp_all [incrLong]

theorem incr_unique {F : IncrFn} (h : IncrIs F) (W : World σ τ κ α ε) (st : Cnt × Mem σ α) : F σ τ κ α ε W st = incrLong W st := by
  obtain ⟨⟨i, li⟩, m⟩ := st
  have a := h σ τ κ α ε W i li m
  have b := incr_is σ τ κ α ε W i li m
  have key : (li ≠ none ∨ W.oom .max m = none) ∨ ∃ e, li = none ∧ W.oom .max m = some e := by
    cases li <;> cases h : W.oom .max m <;> simp
  rcases key with hk | ⟨e, h1, h2⟩
  · cases hs : W.oom .sum m with
    | none => rw [(a.2 hk).2 hs, (b.2 hk).2 hs]
    | some e => rw [(a.2 hk).1 e hs, (b.2 hk).1 e hs]
  · rw [a.1 e h1 h2, b.1 e h1 h2]

theorem pair_is (W : World σ τ κ α ε) (en : En τ α) (index : Int) (item : α) (c : Cnt) (m : Mem σ α) :
    PairIs W en index item c m (givePair W en.result index item (c, m)) := by
  refine ⟨fun h => by simp [givePair, h], fun h => ⟨fun e he => by simp [givePair, h, newTuple, he], fun he => ?_⟩⟩
  simp [givePair, h, newTuple, he]

theorem pair_det {W : World σ τ κ α ε} {en : En τ α} {index : Int} {item : α} {c : Cnt} {m : Mem σ α}
    {R R' : (Cnt × Mem σ α) × Nx Nat ε} (h : PairIs W en index item c m R) (h' : PairIs W en index item c m R') : R = R' := by
  cases hh : W.held m.rest en.result with
  | false => rw [h.1 hh, h'.1 hh]
  | true => exact oom_det (h.2 hh) (h'.2 hh) fun a b => a.trans b.symm

theorem nextLong_is : NextLongIs @enumNextLong := by
  intro σ τ κ α ε W en item st c m
  refine ⟨fun e h => by simp [enumNextLong, h], fun i h => ?_⟩
  simp only [enumNextLong, h]
  exact pair_is W en i item c m

theorem nextLong_unique {F : NextLongFn} (h : NextLongIs F) (W : World σ τ κ α ε) (en : En τ α) (item : α)
    (st : Cnt × Mem σ α) : F σ τ κ α ε W en item st = enumNextLong W en item st := by
  rcases hi : incrLong W st with ⟨⟨c, m⟩, e | i⟩
  · rw [(h σ τ κ α ε W en item st c m).1 e hi, (nextLong_is σ τ κ α ε W en item st c m).1 e hi]
  · exact pair_det ((h σ τ κ α ε W en item st c m).2 i hi) ((nextLong_is σ τ κ α ε W en item st c m).2 i hi)

theorem next_is : NextIs @enumNext := by
  intro σ τ κ α ε W en st c m
  refine ⟨fun h => by simp [enumNext, h], fun e h => by simp [enumNext, h], fun item h => ⟨fun hc => by simp [enumNext, h, hc],
    fun hc => ⟨fun e he => by simp [enumNext, h, hc, he], fun he => ?_⟩⟩⟩
  simp only [enumNext, h, hc, ite_false, he]
  exact pair_is W en _ item _ m

theorem next_unique {F : NextFn} (h : NextIs F) (W : World σ τ κ α ε) (en : En τ α) (st : Cnt × Mem σ α) :
    F σ τ κ α ε W en st = enumNext W en st := by
  rcases hi : W.iternext en.sit st with ⟨⟨c, m⟩, item | _ | e⟩
  all_goals
    have a := h σ τ κ α ε W en st c m
    have b := next_is σ τ κ α ε W en st c m
  · by_cases hc : c.index = ssizeMax
    · rw [(a.2.2 item hi).1 hc, (b.2.2 item hi).1 hc]
    · exact oom_det ((a.2.2 item hi).2 hc) ((b.2.2 item hi).2 hc) fun a b => pair_det a b
  · rw [a.1 hi, b.1 hi]
  · rw [a.2.1 e hi, b.2.1 e hi]

theorem reduce_is : ReduceIs @enumReduce := by
  intro σ τ κ α ε W en i m
  refine ⟨fun e he li => ?_, fun he => ⟨?_, fun l => ?_⟩⟩ <;> simp only [enumReduce, bind_run, alloc, he] <;> rfl

theorem reduce_unique {F : ReduceFn} (h : ReduceIs F) (W : World σ τ κ α ε) (en : En τ α) (c : Cnt) (m : Mem σ α) :
    F σ τ κ α ε W en c m = enumReduce W en c m := by
  obtain ⟨i, li⟩ := c
  have a := h σ τ κ α ε W en i m
  have b := reduce_is σ τ κ α ε W en i m
  cases ho : W.oom .reduce m with
  | some e => rw [a.1 e ho, b.1 e ho]
  | none =>
    cases li with
    | none => rw [(a.2 ho).1, (b.2 ho).1]
    | some l => rw [(a.2 ho).2, (b.2 ho).2]

/-! ### The loop -/

theorem givePair_kept (W : World σ τ κ α ε) (result : Nat) (index : Int) (item : α) (c : Cnt) (m : Mem σ α) (a : Nat)
    (ha : a < m.heap.length) (hh : W.held m.rest a = true) :
    (givePair W result index item (c, m)).1.2.heap[a]? = m.heap[a]? ∧ (givePair W result index item (c, m)).2 ≠ .item a := by
  unfold givePair
  cases hr : W.held m.rest result with
  | false =>
    have hne : result ≠ a := by rintro rfl; rw [hr] at hh; cases hh
    simp [hne]
  | true =>
    cases ho : W.oom .pair m with
    | none => simp [newTuple, ho, List.getElem?_append_left ha]; omega
    | some e => simp [newTuple, ho]

theorem incr_mem (W : World σ τ κ α ε) (st : Cnt × Mem σ α) : (incrLong W st).1.2 = st.2 := by
  unfold incrLong
  dsimp only
  repeat' split
  all_goals rfl

theorem keptPairs_proven : KeptPairs := by
  intro σ τ κ α ε W en st a
  dsimp only
  intro ha hh
  unfold enumNext
  rcases hi : W.iternext en.sit st with ⟨⟨c, m⟩, item | _ | e⟩ <;> rw [hi] at ha hh
  · dsimp only
    split
    · unfold enumNextLong
      have hm := incr_mem W (c, m)
      rcases hl : incrLong W (c, m) with ⟨⟨c', m'⟩, e | i⟩ <;> rw [hl] at hm <;> cases hm
      · simp
      · exact givePair_kept W _ _ _ _ _ a ha hh
    · cases ho : W.oom .index m with
      | some e => simp
      | none => exact givePair_kept W _ _ _ _ _ a ha hh
  · simp
  · simp

theorem givePair_noOom (W : World σ τ κ α ε) (ho : ∀ site m, W.oom site m = none) (result : Nat) (index : Int) (item : α)
    (c : Cnt) (m : Mem σ α) (hr : result < m.heap.length) :
    ∃ a h, givePair W result index item (c, m) = ((c, ⟨h, m.rest⟩), .item a) ∧ h[a]? = some (some (index, item)) ∧
      result < h.length := by
  unfold givePair
  cases hh : W.held m.rest result with
  | false => exact ⟨result, m.heap.set result (some (index, item)), by simp, by simp [hr], by simpa using hr⟩
  | true =>
    exact ⟨m.heap.length, m.heap ++ [some (index, item)], by simp [newTuple, ho], by simp, by simp; omega⟩

/-- One step for an iterator of its own and with memory enough. -/
theorem next_own (W : World σ τ κ α ε) (en : En τ α) (step : σ → σ × Nx α ε) (ho : ∀ site m, W.oom site m = none)
    (hs : ∀ c h r, W.iternext en.sit (c, ⟨h, r⟩) = ((c, ⟨h, (step r).1⟩), (step r).2)) (c : Cnt) (hc : c.Ok) (m : Mem σ α)
    (hr : en.result < m.heap.length) :
    (∀ v, (step m.rest).2 = .item v → ∃ a h c', enumNext W en (c, m) = ((c', ⟨h, (step m.rest).1⟩), .item a) ∧
      h[a]? = some (some (c.val, v)) ∧ en.result < h.length ∧ c'.Ok ∧ c'.val = c.val + 1) ∧
    ((step m.rest).2 = .stop → enumNext W en (c, m) = ((c, ⟨m.heap, (step m.rest).1⟩), .stop)) ∧
    (∀ e, (step m.rest).2 = .raise e → enumNext W en (c, m) = ((c, ⟨m.heap, (step m.rest).1⟩), .raise e)) := by
  obtain ⟨heap, r⟩ := m
  have hs := hs c heap r
  refine ⟨fun v hv => ?_, fun hv => ?_, fun e hv => ?_⟩ <;> dsimp only at hv hr ⊢ <;> rw [hv] at hs
  · obtain ⟨i, li⟩ := c
    by_cases hi : i = ssizeMax
    · subst hi
      obtain ⟨a, h, h1, h2, h3⟩ := givePair_noOom W ho en.result (li.getD ssizeMax) v
        ⟨ssizeMax, some (li.getD ssizeMax + 1)⟩ ⟨heap, (step r).1⟩ hr
      refine ⟨a, h, ⟨ssizeMax, some (li.getD ssizeMax + 1)⟩, ?_, h2, h3, ⟨hc.1, fun _ => rfl⟩, rfl⟩
      rw [← h1]
      simp only [enumNext, hs, ite_true, enumNextLong]
      cases li <;> simp [incrLong, ho]
    · have hl : li = none := by
        cases li with
        | none => rfl
        | some l => exact absurd (hc.2 (by simp)) hi
      subst hl
      obtain ⟨a, h, h1, h2, h3⟩ := givePair_noOom W ho en.result i v ⟨i + 1, none⟩ ⟨heap, (step r).1⟩ hr
      refine ⟨a, h, ⟨i + 1, none⟩, ?_, h2, h3, ⟨?_, fun h => absurd rfl h⟩, rfl⟩
      · rw [← h1]; simp only [enumNext, hs, hi, ite_false, ho]
      · have := hc.1; simp only at this ⊢; omega
  · simp only [enumNext, hs]
  · simp only [enumNext, hs]

theorem cntOf_ok (i : Int) : (cntOf i).Ok ∧ (cntOf i).val = i := by
  unfold cntOf Cnt.Ok Cnt.val
  split
  · exact ⟨⟨by simp only; omega, fun h => absurd rfl h⟩, rfl⟩
  · exact ⟨⟨by simp, fun _ => rfl⟩, rfl⟩

theorem numbers_from (W : World σ τ κ α ε) (en : En τ α) (step : σ → σ × Nx α ε) (between : Nat → σ → σ)
    (ho : ∀ site m, W.oom site m = none)
    (hs : ∀ c h r, W.iternext en.sit (c, ⟨h, r⟩) = ((c, ⟨h, (step r).1⟩), (step r).2)) (n : Nat) :
    ∀ (c : Cnt) (m : Mem σ α), c.Ok → en.result < m.heap.length →
      outcomes W en between n (c, m) = numbered c.val (itOutcomes step between n m.rest) ∧
      (after W en between n (c, m)).1.val = c.val + items (itOutcomes step between n m.rest) := by
  induction n with
  | zero => intro c m _ _; exact ⟨rfl, by simp [after, itOutcomes, items]⟩
  | succ n ih =>
    intro c m hc hr
    obtain ⟨h1, h2, h3⟩ := next_own W en step ho hs c hc m hr
    cases hv : (step m.rest).2 with
    | item v =>
      obtain ⟨a, h, c', e, g1, g2, g3, g4⟩ := h1 v hv
      obtain ⟨i1, i2⟩ := ih c' ⟨h, between n (step m.rest).1⟩ g3 g2
      simp only [outcomes, after, itOutcomes, e, hv, numbered, items, g1, i1, i2, g4, Option.getD_some, true_and]
      push_cast; omega
    | stop =>
      obtain ⟨i1, i2⟩ := ih c ⟨m.heap, between n (step m.rest).1⟩ hc hr
      simp only [outcomes, after, itOutcomes, h2 hv, hv, numbered, items, i1, i2, true_and]
    | raise x =>
      obtain ⟨i1, i2⟩ := ih c ⟨m.heap, between n (step m.rest).1⟩ hc hr
      simp only [outcomes, after, itOutcomes, h3 x hv, hv, numbered, items, i1, i2, true_and]

theorem numbers_proven : Numbers := by
  intro σ τ κ α ε W en step between ho hs start n m hr
  obtain ⟨h1, h2⟩ := cntOf_ok start
  obtain ⟨a, b⟩ := numbers_from W en step between ho hs n (cntOf start) m h1 hr
  rw [h2] at a b
  refine ⟨a, ?_⟩
  dsimp only
  rw [← b]
  generalize after W en between n (cntOf start, m) = st
  obtain ⟨⟨i, li⟩, m'⟩ := st
  cases li <;> simp only [enumReduce, bind_run, alloc, ho] <;> rfl

/-! ### The statements of the registry -/

def EnumNewAny : Prop := EnumNewIs @enumNew
theorem enumNewAny_proven : EnumNewAny := enumNew_is
def CheckKeywordAny : Prop := CheckKeywordIs @checkKeyword
theorem checkKeywordAny_proven : CheckKeywordAny := checkKeyword_is
def VectorcallAny : Prop := VectorcallIs @enumVectorcall
theorem vectorcallAny_proven : VectorcallAny := vectorcall_is
def IncrAny : Prop := IncrIs @incrLong
theorem incrAny_proven : IncrAny := incr_is
def NextLongAny : Prop := NextLongIs @enumNextLong
theorem nextLongAny_proven : NextLongAny := nextLong_is
def NextAny : Prop := NextIs @enumNext
theorem nextAny_proven : NextAny := next_is
def ReduceAny : Prop := ReduceIs @enumReduce
theorem reduceAny_proven : ReduceAny := reduce_is

end

/-- The statement `EnumReduce` of `IterObj.lean`, about its counter alone. -/
theorem enumReduceCounter_proven : IterObj.EnumReduce := by
  intro start k n
  have key : ∀ k : Nat, let e := (List.range k).foldl (fun e _ => (IterObj.enumNext e).1) (IterObj.enumNew start)
      e.index ≤ ssizeMax ∧ (e.longindex ≠ none → e.index = ssizeMax) ∧ IterObj.enumReduce e = start + k := by
    intro k
    induction k with
    | zero =>
      simp only [List.range_zero, List.foldl_nil, IterObj.enumNew]
      split
      · refine ⟨by simp only; omega, fun h => absurd rfl h, by simp [IterObj.enumReduce]⟩
      · exact ⟨Int.le_refl _, fun _ => rfl, by simp [IterObj.enumReduce]⟩
    | succ k ih =>
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only at ih
      generalize (List.range k).foldl (fun e _ => (IterObj.enumNext e).1) (IterObj.enumNew start) = e at ih ⊢
      obtain ⟨i, li⟩ := e
      obtain ⟨h1, h2, h3⟩ := ih
      by_cases hi : i = ssizeMax
      · subst hi
        simp only [IterObj.enumNext, IterObj.enumNextLong, ite_true]
        refine ⟨h1, by simp, ?_⟩
        cases li <;> simp only [IterObj.enumReduce, Option.getD_none, Option.getD_some] at h3 ⊢ <;> omega
      · have hl : li = none := by
          cases li with
          | none => rfl
          | some l => exact absurd (h2 (by simp)) hi
        subst hl
        simp only [IterObj.enumNext, hi, ite_false]
        simp only [IterObj.enumReduce] at h1 h3 ⊢
        exact ⟨by omega, fun h => absurd rfl h, by omega⟩
  rw [(key k).2.2]
  exact IterObj.enumCounts_proven _ n

end PyLean.Bytecode.IterObj.EnumAny

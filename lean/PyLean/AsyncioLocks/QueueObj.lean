import PyLean.AsyncioLocks.QueueWake
import PyLean.AsyncioLocks.Objects

/-!
# The queue object: `__init__`, `_init`, `_put`/`_get` of `Queue` and `LifoQueue`, `qsize`,
`empty`, `_format`, `__repr__`, `__str__` (`Lib/asyncio/queues.py`)

The event-loop world (`Model.lean`) fixes the item and `maxsize` types to `int`. These methods
do not need the loop, so here they are modelled on the object's attributes for any `maxsize`
type `μ` and any item type `α`:

* `maxsize` is stored by `__init__` unchecked (`Queue('abc')` is accepted; `full()` then raises,
  see `Queue.full`); `_format` takes its `repr`, which is Python code (`reprM`: it may raise and
  may change the queue, so `_format` runs in a state monad, see the `_format` section);
* the items are reached only through `repr` (`reprA`, Python code that may raise and change the
  state) and by moving them, never compared with `=`;
* `_queue` is a `collections.deque` for `Queue` and a `list` for `LifoQueue` and
  `PriorityQueue` (`Cont`, with its contents); it is absent (`none`) only on an object whose
  `_init` did not run or did not set it (e.g. a subclass), which `_format`'s
  `getattr(self, '_queue', None)` (`:89`) allows for;
* `_getters`/`_putters` are deques of futures (indices into `World.futs`), counted by `len`;
* strings are lists of code points, as in `Objects.lean`.

Exceptions raised by builtins here are `Exc.raised cls msg` with CPython's class and message:
`IndexError` from `deque.popleft` (`Modules/_collectionsmodule.c:296-299`) and `list.pop`
(`Objects/listobject.c:1612-1616`), `AttributeError` for a missing `_queue`, `ValueError` from
`str()` of an int above the 4300-digit limit (`Objects/longobject.c:33`, `:2207-2216`).
-/

namespace PyLean.AsyncioLocks

/-! ## The object -/

/-- The container `_init` stores in `_queue`. -/
inductive Cont where
  | deque
  | list
  deriving Repr, DecidableEq, Inhabited

/-- A `Queue`/`LifoQueue`/`PriorityQueue` object's attributes (`queues.py:45-56`). -/
structure QObj (μ α : Type) where
  maxsize : μ
  getters : List Nat
  putters : List Nat
  unfinished : Int
  finished : EvSt
  queue : Option (Cont × List α)
  isShutdown : Bool

/-- The items of `_queue` (none when the attribute is absent). -/
def QObj.items {μ α : Type} (o : QObj μ α) : List α := (o.queue.map Prod.snd).getD []

/-- `_init(maxsize)`: `Queue._init` (`queues.py:60-61`) stores `collections.deque()`,
`PriorityQueue._init` (`:289-290`) and `LifoQueue._init` (`:302-303`) store `[]`. The argument is
ignored. -/
def qInitCont : QKind → Cont
  | .fifo => .deque
  | .prio => .list
  | .lifo => .list

/-- `Queue.__init__(maxsize)` (`queues.py:45-56`) on a new object of class `k`, in source order:
`_maxsize` (`:46`), `_getters` and `_putters` new deques (`:49`, `:51`), `_unfinished_tasks = 0`
(`:52`), `_finished = locks.Event()` (`locks.py:167-169`: clear, no waiter) then
`_finished.set()` (`locks.py:182-192`: sets `_value`; there is no waiter to complete) (`:53-54`),
`self._init(maxsize)` dispatched on the class (`:55`), `_is_shutdown = False` (`:56`). No step
can raise. -/
def queueInit {μ α : Type} (k : QKind) (maxsize : μ) : QObj μ α :=
  let finished : EvSt := { evInit with value := true }
  { maxsize, getters := [], putters := [], unfinished := 0, finished,
    queue := some (qInitCont k, []), isShutdown := false }

/-- `AttributeError` for a missing `_queue` (`'Queue' object has no attribute '_queue'`). -/
def noQueueAttr (tp : List Char) : Exc :=
  .raised "AttributeError" ("~'" ++ String.ofList tp ++ "' object has no attribute '_queue'")

/-- `Queue.qsize` (`queues.py:101-103`): `len(self._queue)`. `tp` is `type(self).__name__`. -/
def qQsize {μ α : Type} (tp : List Char) (o : QObj μ α) : Except Exc Nat :=
  match o.queue with
  | none => .error (noQueueAttr tp)
  | some (_, xs) => .ok xs.length

/-- `Queue.empty` (`queues.py:110-112`): `not self._queue` (a deque or list is true when
non-empty). -/
def qEmpty {μ α : Type} (tp : List Char) (o : QObj μ α) : Except Exc Bool :=
  match o.queue with
  | none => .error (noQueueAttr tp)
  | some (_, xs) => .ok (!(xs.length != 0))

/-! ## `_put` and `_get` of `Queue` and `LifoQueue` -/

def indexErr (msg : String) : Exc := .raised "IndexError" msg

/-- `Queue._put` (`queues.py:66-67`): `self._queue.append(item)` on a deque
(`deque_append_impl`, `Modules/_collectionsmodule.c:379-386`). Returns `None`. -/
def fifoPut {α : Type} (xs : List α) (item : α) : List α := xs ++ [item]

/-- `Queue._get` (`queues.py:63-64`): `self._queue.popleft()` (`deque_popleft_impl`,
`Modules/_collectionsmodule.c:289-299`: `IndexError('pop from an empty deque')` when empty). -/
def fifoGet {α : Type} : List α → Except Exc (α × List α)
  | [] => .error (indexErr "pop from an empty deque")
  | x :: xs => .ok (x, xs)

/-- `LifoQueue._put` (`queues.py:305-306`): `self._queue.append(item)` on a list
(`list_append_impl`, `Objects/listobject.c:1252-1259`). Returns `None`. -/
def lifoPut {α : Type} (xs : List α) (item : α) : List α := xs ++ [item]

/-- `LifoQueue._get` (`queues.py:308-309`): `self._queue.pop()` (`list_pop_impl` with index
`-1`, `Objects/listobject.c:1606-1637`: `IndexError('pop from empty list')` when empty, else the
last item, removed). -/
def lifoGet {α : Type} (xs : List α) : Except Exc (α × List α) :=
  match h : xs.length with
  | 0 => .error (indexErr "pop from empty list")
  | n + 1 => .ok (xs[n]'(by omega), xs.take n)

/-! ## `_format`, `__repr__`, `__str__`

These methods call Python code: `repr(self._maxsize)` and the `repr` of each item. That code may
raise, and it may change anything it can reach: the queue's `_getters`, `_putters`,
`_unfinished_tasks`, `_is_shutdown` and `_queue`, and the object's class (`q.__class__ = Sub`).
So the methods run in a state monad `SM S` over an arbitrary state `S` (an exception keeps the
effects made before it), the queue's attributes are read from the state through `L : S → QObj μ α`
at the point the source reads them, and every `repr` is a callback `μ → SM S (List Char)` or
`α → SM S (List Char)` that may change the state and raise.

Scope (stated, not modelled): the attributes keep their types (`_getters`/`_putters` deques,
`_unfinished_tasks` an int, `_is_shutdown` a bool, `_queue` a deque or list or absent; a callback
that deletes `_getters`, or stores an object with its own `__bool__`/`__len__`/`__format__`, is
out of scope); `self` has no instance attribute `_format` and its class no `__getattribute__`;
classes are modelled by identity (`C`) with a fixed `__name__` (`nameOf`), so a metaclass with a
`__name__` property is out of scope; Python code reaching the `list` built by `list(self._queue)`
(only possible through `gc.get_referrers`) is out of scope.
-/

/-- The 4300-digit limit of `str(int)`: `_MAX_STR_DIGITS_ERROR_FMT_TO_STR`,
`Objects/longobject.c:33`, at the default `sys.get_int_max_str_digits()`. -/
def intStrLimitMsg : String :=
  "Exceeds the limit (4300 digits) for integer string conversion; use sys.set_int_max_str_digits() to increase the limit"

/-- More than 4300 decimal digits without the sign (`long_to_decimal_string_internal`,
`Objects/longobject.c:2207-2216`; the pre-check at `:2120-2134` only fires for values that also
fail this one). -/
def intTooLong (i : Int) : Bool := decide (4300 < (Nat.toDigits 10 i.natAbs).length)

/-- `f'{n}'` for an int `n`: its decimal text, or `ValueError` above the digit limit. -/
def fmtIntP (i : Int) : Except Exc (List Char) :=
  if intTooLong i then .error (.valueError intStrLimitMsg) else .ok (toString i).toList

/-- Python code run on a state `S`: its value or exception, and the state it leaves (on an
exception, the effects made before it stay). -/
abbrev SM (S β : Type) : Type := S → Except Exc β × S

namespace SM

def ret {S β : Type} (b : β) : SM S β := fun s => (.ok b, s)

def bind {S β γ : Type} (x : SM S β) (f : β → SM S γ) : SM S γ := fun s =>
  match x s with
  | (.ok b, s') => f b s'
  | (.error e, s') => (.error e, s')

instance (S : Type) : Monad (SM S) where
  pure := SM.ret
  bind := SM.bind

/-- Read part of the state (an attribute lookup that runs no Python code). -/
def read {S β : Type} (f : S → β) : SM S β := fun s => (.ok (f s), s)

/-- A step that runs no Python code and leaves the state as it is. -/
def lift {S β : Type} (r : Except Exc β) : SM S β := fun s => (r, s)

theorem bind_apply {S β γ : Type} (x : SM S β) (f : β → SM S γ) (s : S) :
    (x >>= f) s = match x s with
      | (.ok b, s') => f b s'
      | (.error e, s') => (.error e, s') := rfl

theorem pure_apply {S β : Type} (b : β) (s : S) : (pure b : SM S β) s = (.ok b, s) := rfl

theorem map_apply {S β γ : Type} (f : β → γ) (x : SM S β) (s : S) :
    (f <$> x) s = match x s with
      | (.ok b, s') => (.ok (f b), s')
      | (.error e, s') => (.error e, s') := by
  show SM.bind x (fun b => SM.ret (f b)) s = _
  unfold SM.bind SM.ret
  rcases x s with ⟨_ | _, _⟩ <;> rfl

theorem read_apply {S β : Type} (f : S → β) (s : S) : SM.read f s = (.ok (f s), s) := rfl

theorem lift_apply {S β : Type} (r : Except Exc β) (s : S) : (SM.lift r : SM S β) s = (r, s) := rfl

instance (S : Type) : LawfulMonad (SM S) := LawfulMonad.mk'
  (id_map := fun x => by
    funext s
    show SM.bind x (fun a => SM.ret (id a)) s = x s
    unfold SM.bind SM.ret
    rcases x s with ⟨_ | _, _⟩ <;> rfl)
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := fun x f g => by
    funext s
    show SM.bind (SM.bind x f) g s = SM.bind x (fun a => SM.bind (f a) g) s
    unfold SM.bind
    rcases x s with ⟨_ | _, _⟩ <;> rfl)

end SM

/-- The loop of `list_repr_impl` (`Objects/listobject.c:623-640`): for item `i`, `", "` first
when `i > 0` (`:627-634`), then `repr(item)` (`:636`), which runs on the state and may change it;
the first exception ends the call (`:637`, `:649-653`). The loop re-reads `Py_SIZE(v)` each
iteration (`:623`) because `repr` may change the list; here `v` is the new list made by
`list(self._queue)`, which no Python code can reach (see the scope note), so its size and items
stay those of the snapshot `xs`, while the queue's own `_queue` may change. -/
def listReprLoop {S α : Type} (reprA : α → SM S (List Char)) :
    Nat → List α → List Char → SM S (List Char)
  | _, [], acc => pure acc
  | i, x :: xs, acc => do
    let acc := if i > 0 then acc ++ ", ".toList else acc
    let r ← reprA x
    listReprLoop reprA (i + 1) xs (acc ++ r)

/-- `repr(list)`: `list_repr` (`Objects/listobject.c:656-668`) returns `'[]'` for an empty list,
else `list_repr_impl` (`:601-654`) writes `[` (`:617`), the items, `]` (`:642`). `Py_ReprEnter`
(`:604-607`) returns `0`: the new list cannot already be on the repr stack (a nested
`repr(self)` from an item builds another list). -/
def listReprP {S α : Type} (reprA : α → SM S (List Char)) (xs : List α) : SM S (List Char) :=
  if xs.length = 0 then pure "[]".toList
  else do
    let s ← listReprLoop reprA 0 xs "[".toList
    return s ++ "]".toList

/-- `queues.py:89-90` of `_format`: `if getattr(self, '_queue', None): result += f' _queue={list(self._queue)!r}'`.
`_queue` is read now, after `repr(self._maxsize)`; an absent `_queue` reads as `None`, which is
false; a deque or list is true when non-empty; `list(...)` copies it (C code), then its `repr`
calls the items' `repr`s. -/
def qFormatQueue {S μ α : Type} (L : S → QObj μ α) (reprA : α → SM S (List Char))
    (result : List Char) : SM S (List Char) := do
  let q ← SM.read fun s => (L s).queue
  match q with
  | some (_, xs) =>
    if xs.length != 0 then do
      let s ← listReprP reprA xs
      pure (result ++ " _queue=".toList ++ s)
    else pure result
  | none => pure result

/-- `queues.py:91-99` of `_format`: each attribute is read from the state when the source reads
it, after every `repr` has run. (`len(...)` re-reads the same deque; no Python code runs in
these lines, so one read per `if` is the same.) -/
def qFormatRest {S μ α : Type} (L : S → QObj μ α) (result : List Char) : SM S (List Char) := do
  let g ← SM.read fun s => (L s).getters                                   -- :91
  let result := if g.length != 0 then                                      -- :91-92
      result ++ " _getters[".toList ++ (toString g.length).toList ++ "]".toList
    else result
  let p ← SM.read fun s => (L s).putters                                   -- :93
  let result := if p.length != 0 then                                      -- :93-94
      result ++ " _putters[".toList ++ (toString p.length).toList ++ "]".toList
    else result
  let u ← SM.read fun s => (L s).unfinished                                -- :95
  let result ← if u != 0 then do                                           -- :95-96
      let t ← SM.lift (fmtIntP u)
      pure (result ++ " tasks=".toList ++ t)
    else pure result
  let sd ← SM.read fun s => (L s).isShutdown                               -- :97
  let result := if sd then result ++ " shutdown".toList else result        -- :97-98
  return result                                                            -- :99

/-- `Queue._format` (`queues.py:87-99`): `self._maxsize` is read and its `repr` called (`:88`),
then `:89-90`, then `:91-99`. -/
def qFormat {S μ α : Type} (L : S → QObj μ α) (reprM : μ → SM S (List Char))
    (reprA : α → SM S (List Char)) : SM S (List Char) := do
  let m ← SM.read fun s => (L s).maxsize                                   -- :88
  let r ← reprM m                                                          -- :88
  let result ← qFormatQueue L reprA ("maxsize=".toList ++ r)               -- :89-90
  qFormatRest L result                                                     -- :91-99

/-- `format(n, '#x')` for `n = id(self) >= 0`. -/
def hexAddr (addr : Nat) : List Char := "0x".toList ++ Nat.toDigits 16 addr

/-- `Queue.__repr__` (`queues.py:79-80`): `f'<{type(self).__name__} at {id(self):#x} {self._format()}>'`.
The f-string evaluates left to right: `type(self)` is read from the state (`cls`) and its
`__name__` taken, then `id(self)` (`addr`, fixed for the object) formatted with `#x`, then
`self._format` is looked up on that class (`fmtOf c`: `qFormat` for `Queue`, `LifoQueue`,
`PriorityQueue` and subclasses that do not override it) and called. No Python code runs between
reading the class and the lookup, so both use `c`. -/
def qRepr {S C : Type} (cls : S → C) (nameOf : C → List Char) (addr : Nat)
    (fmtOf : C → SM S (List Char)) : SM S (List Char) := do
  let c ← SM.read cls
  let tp := nameOf c
  let a := hexAddr addr
  let f ← fmtOf c
  return "<".toList ++ tp ++ " at ".toList ++ a ++ " ".toList ++ f ++ ">".toList

/-- `Queue.__str__` (`queues.py:82-83`): `f'<{type(self).__name__} {self._format()}>'`, the type
name read before `_format` is called. -/
def qStr {S C : Type} (cls : S → C) (nameOf : C → List Char)
    (fmtOf : C → SM S (List Char)) : SM S (List Char) := do
  let c ← SM.read cls
  let tp := nameOf c
  let f ← fmtOf c
  return "<".toList ++ tp ++ " ".toList ++ f ++ ">".toList

/-! ## `_format`, `__repr__`, `__str__`: proofs -/

theorem intTooLong_iff (i : Int) : intTooLong i = true ↔ 10 ^ 4300 ≤ i.natAbs := by
  have h := Nat.length_toDigits_le_iff (b := 10) (k := 4300) (n := i.natAbs) (by decide) (by decide)
  unfold intTooLong
  rw [decide_eq_true_iff, ← Nat.not_le, h, Nat.not_lt]

theorem flatten_intersperse_cons (sep r : List Char) :
    ∀ rs : List (List Char),
      (List.intersperse sep (r :: rs)).flatten = r ++ (rs.map (sep ++ ·)).flatten
  | [] => by simp
  | s :: rs => by
    rw [List.intersperse_cons_cons, List.flatten_cons, List.flatten_cons,
      flatten_intersperse_cons sep s rs]
    simp

theorem mapM_nil_apply {S α β : Type} (f : α → SM S β) (s : S) :
    ([] : List α).mapM f s = (.ok [], s) := by
  rw [List.mapM_nil]; rfl

theorem mapM_cons_apply {S α β : Type} (f : α → SM S β) (x : α) (xs : List α) (s : S) :
    (x :: xs).mapM f s = match f x s with
      | (.error e, s1) => (.error e, s1)
      | (.ok b, s1) => match xs.mapM f s1 with
        | (.error e, s2) => (.error e, s2)
        | (.ok bs, s2) => (.ok (b :: bs), s2) := by
  rw [List.mapM_cons, SM.bind_apply]
  rcases f x s with ⟨_ | b, s1⟩
  · rfl
  · dsimp only
    rw [SM.bind_apply]
    rcases xs.mapM f s1 with ⟨_ | _, _⟩ <;> rfl

theorem listReprLoop_pos {S α : Type} (reprA : α → SM S (List Char)) :
    ∀ (xs : List α) (i : Nat) (acc : List Char) (s : S), 0 < i →
      listReprLoop reprA i xs acc s =
        match xs.mapM reprA s with
        | (.error e, s') => (.error e, s')
        | (.ok rs, s') => (.ok (acc ++ (rs.map (", ".toList ++ ·)).flatten), s')
  | [], _, acc, s, _ => by
    rw [mapM_nil_apply]
    show (Except.ok acc, s) = _
    simp
  | x :: xs, i, acc, s, hi => by
    rw [mapM_cons_apply]
    show (reprA x >>= fun r => listReprLoop reprA (i + 1) xs
      ((if i > 0 then acc ++ ", ".toList else acc) ++ r)) s = _
    rw [SM.bind_apply]
    rcases reprA x s with ⟨e | r, s1⟩
    · rfl
    · dsimp only
      rw [listReprLoop_pos reprA xs (i + 1) _ s1 (by omega), if_pos hi]
      rcases xs.mapM reprA s1 with ⟨_ | rs, s2⟩
      · rfl
      · simp [List.append_assoc]

theorem listReprP_ne {S α : Type} (reprA : α → SM S (List Char)) (xs : List α) (h : xs ≠ [])
    (s : S) :
    listReprP reprA xs s =
      match xs.mapM reprA s with
      | (.error e, s') => (Except.error e, s')
      | (.ok rs, s') =>
        (Except.ok ("[".toList ++ (List.intersperse ", ".toList rs).flatten ++ "]".toList), s') := by
  cases xs with
  | nil => exact absurd rfl h
  | cons x xs =>
    rw [mapM_cons_apply]
    show (listReprLoop reprA 0 (x :: xs) "[".toList >>= fun s => pure (s ++ "]".toList)) s = _
    rw [SM.bind_apply, listReprLoop]
    simp only [gt_iff_lt, Nat.lt_irrefl, ite_false]
    rw [SM.bind_apply]
    rcases reprA x s with ⟨e | r, s1⟩
    · rfl
    · dsimp only
      rw [listReprLoop_pos reprA xs 1 _ s1 (by omega)]
      rcases xs.mapM reprA s1 with ⟨_ | rs, s2⟩
      · rfl
      · show (Except.ok _, s2) = (Except.ok _, s2)
        rw [flatten_intersperse_cons]
        simp [List.append_assoc]

/-- `queues.py:91-99` read from one state (they run no Python code). -/
theorem qFormatRest_apply {S μ α : Type} (L : S → QObj μ α) (r : List Char) (s : S) :
    qFormatRest L r s =
      (let o := L s
       let gp := (if o.getters = [] then [] else
              " _getters[".toList ++ (toString o.getters.length).toList ++ "]".toList) ++
            (if o.putters = [] then [] else
              " _putters[".toList ++ (toString o.putters.length).toList ++ "]".toList)
       let sd : List Char := if o.isShutdown then " shutdown".toList else []
       if o.unfinished = 0 then .ok (r ++ gp ++ sd)
       else if 10 ^ 4300 ≤ o.unfinished.natAbs then .error (.valueError intStrLimitMsg)
       else .ok (r ++ gp ++ " tasks=".toList ++ (toString o.unfinished).toList ++ sd), s) := by
  have hg : ((L s).getters.length != 0) = !decide ((L s).getters = []) := by
    cases (L s).getters <;> simp
  have hp : ((L s).putters.length != 0) = !decide ((L s).putters = []) := by
    cases (L s).putters <;> simp
  simp only [qFormatRest, SM.bind_apply, SM.read_apply, SM.pure_apply, SM.map_apply]
  rw [hg, hp]
  by_cases hu : (L s).unfinished = 0
  · simp only [hu, bne_self_eq_false, Bool.false_eq_true, ite_false, ite_true, SM.pure_apply,
      SM.bind_apply, SM.read_apply, SM.map_apply]
    by_cases h1 : (L s).getters = [] <;> by_cases h2 : (L s).putters = [] <;>
      cases hsd : (L s).isShutdown <;> simp [h1, h2, hsd, List.append_assoc, SM.pure_apply]
  · have hu' : ((L s).unfinished != 0) = true := by simp [hu]
    simp only [hu', ite_true, hu, ite_false, SM.bind_apply, SM.lift_apply, fmtIntP,
      SM.read_apply, SM.map_apply, SM.pure_apply]
    by_cases hb : intTooLong (L s).unfinished = true
    · rw [if_pos ((intTooLong_iff _).1 hb)]
      simp [hb]
    · rw [if_neg (fun h => hb ((intTooLong_iff _).2 h))]
      have hb' : intTooLong (L s).unfinished = false := by simpa using hb
      by_cases h1 : (L s).getters = [] <;> by_cases h2 : (L s).putters = [] <;>
        cases hsd : (L s).isShutdown <;> simp [hb', h1, h2, hsd, SM.pure_apply, List.append_assoc]

/-- `queues.py:89-90` at state `s`: the items read from `s` (none when `_queue` is absent), then
their `repr`s run in order on the state. -/
theorem qFormatQueue_apply {S μ α : Type} (L : S → QObj μ α) (reprA : α → SM S (List Char))
    (r : List Char) (s : S) :
    qFormatQueue L reprA r s =
      match (L s).items.mapM reprA s with
      | (.error e, s') => (.error e, s')
      | (.ok rs, s') => (.ok (r ++ (if (L s).items = [] then [] else
          " _queue=[".toList ++ (List.intersperse ", ".toList rs).flatten ++ "]".toList)), s') := by
  unfold qFormatQueue QObj.items
  rw [SM.bind_apply, SM.read_apply]
  dsimp only
  cases hq : (L s).queue with
  | none => simp [mapM_nil_apply, SM.pure_apply]
  | some p =>
    obtain ⟨c, xs⟩ := p
    cases xs with
    | nil => simp [mapM_nil_apply, SM.pure_apply]
    | cons x xs =>
      simp only [Option.map_some, Option.getD_some, List.length_cons, ne_eq, Nat.add_one_ne_zero,
        not_false_eq_true, bne_iff_ne, ite_true, reduceCtorEq, ite_false, SM.bind_apply,
        SM.map_apply, SM.pure_apply]
      rw [listReprP_ne reprA _ (by simp)]
      rcases (x :: xs).mapM reprA s with ⟨_ | _, _⟩
      · rfl
      · simp [List.append_assoc]

/-- **`Queue._format`, `Queue.__repr__`, `Queue.__str__`** (`queues.py:79-99`), with the `repr`s
they call as Python code that runs on the state: it may raise and may change the queue and its
class. For every state type `S`, every view `L` of the queue in it, every `repr` of the maxsize
and of the items (any callbacks), and every state `s`, `_format()` from `s`:

* reads `_maxsize` from `s` and runs its `repr`, reaching `s1`; an exception propagates (with
  the effects made so far);
* then reads `_queue` from `s1` (after the maxsize `repr`: an item it put in shows), and runs the
  `repr` of each of those items left to right (`List.mapM`), reaching `s2`; the first exception
  propagates; items the reprs add to `_queue` do not show (the snapshot is printed);
* then reads `_getters`, `_putters`, `_unfinished_tasks`, `_is_shutdown` from `s2` (after every
  `repr`: what they changed shows), and a non-zero count of more than 4300 digits raises
  `ValueError`;
* otherwise the text is `maxsize=` + the maxsize repr, ` _queue=[r1, r2, ...]` when `_queue` had
  items in `s1`, ` _getters[n]` / ` _putters[n]` with the deque lengths in `s2` when non-empty,
  ` tasks=n` when the count in `s2` is non-zero (negative included), ` shutdown` when
  `_is_shutdown` is true in `s2`; the state left is `s2`.

For every class type `C`, every `__name__` (`nameOf`), every per-class `_format` (`fmtOf`), and
every state `s`, `__repr__()` reads `type(self)` from `s`, then calls that class's `_format`
(an override is called); its text is `<` + the name of the class read *before* `_format` ran
(a `_format` that reassigns `__class__` does not change it) + ` at 0x` + `id(self)` in lowercase
hex + ` ` + `_format`'s text + `>`; `__str__` is `<` + that name + ` ` + the text + `>`; both
propagate `_format`'s exception with its effects. -/
def QueueFormatGeneral : Prop :=
  (∀ (S μ α : Type) (L : S → QObj μ α) (reprM : μ → SM S (List Char))
    (reprA : α → SM S (List Char)) (s : S),
    qFormat L reprM reprA s =
      match reprM (L s).maxsize s with
      | (.error e, s1) => (.error e, s1)
      | (.ok m, s1) =>
        match (L s1).items.mapM reprA s1 with
        | (.error e, s2) => (.error e, s2)
        | (.ok rs, s2) =>
          let o := L s2
          let head := "maxsize=".toList ++ m ++
            (if (L s1).items = [] then [] else
              " _queue=[".toList ++ (List.intersperse ", ".toList rs).flatten ++ "]".toList) ++
            (if o.getters = [] then [] else
              " _getters[".toList ++ (toString o.getters.length).toList ++ "]".toList) ++
            (if o.putters = [] then [] else
              " _putters[".toList ++ (toString o.putters.length).toList ++ "]".toList)
          let sd : List Char := if o.isShutdown then " shutdown".toList else []
          (if o.unfinished = 0 then .ok (head ++ sd)
           else if 10 ^ 4300 ≤ o.unfinished.natAbs then .error (.valueError intStrLimitMsg)
           else .ok (head ++ " tasks=".toList ++ (toString o.unfinished).toList ++ sd), s2)) ∧
  (∀ (S C : Type) (cls : S → C) (nameOf : C → List Char) (fmtOf : C → SM S (List Char))
    (addr : Nat) (s : S),
    qRepr cls nameOf addr fmtOf s =
      (match fmtOf (cls s) s with
       | (.error e, s1) => (.error e, s1)
       | (.ok F, s1) => (.ok ("<".toList ++ nameOf (cls s) ++ " at 0x".toList ++
           Nat.toDigits 16 addr ++ " ".toList ++ F ++ ">".toList), s1)) ∧
    qStr cls nameOf fmtOf s =
      (match fmtOf (cls s) s with
       | (.error e, s1) => (.error e, s1)
       | (.ok F, s1) => (.ok ("<".toList ++ nameOf (cls s) ++ " ".toList ++ F ++ ">".toList), s1)))

theorem queueFormatGeneral_proven : QueueFormatGeneral := by
  refine ⟨fun S μ α L reprM reprA s => ?_, fun S C cls nameOf fmtOf addr s => ⟨?_, ?_⟩⟩
  · unfold qFormat
    rw [SM.bind_apply, SM.read_apply]
    dsimp only
    rw [SM.bind_apply]
    rcases reprM (L s).maxsize s with ⟨e | m, s1⟩
    · rfl
    · dsimp only
      rw [SM.bind_apply, qFormatQueue_apply]
      rcases (L s1).items.mapM reprA s1 with ⟨e | rs, s2⟩
      · rfl
      · dsimp only
        rw [qFormatRest_apply]
        simp only [List.append_assoc]
  · unfold qRepr hexAddr
    rw [SM.bind_apply, SM.read_apply]
    dsimp only
    rw [SM.bind_apply]
    rcases fmtOf (cls s) s with ⟨_ | _, _⟩
    · rfl
    · simp [SM.pure_apply, List.append_assoc]
  · unfold qStr
    rw [SM.bind_apply, SM.read_apply]
    dsimp only
    rw [SM.bind_apply]
    rcases fmtOf (cls s) s with ⟨_ | _, _⟩
    · rfl
    · simp [SM.pure_apply, List.append_assoc]

/-! ### Concrete instances, checked on CPython 3.15.2

The state is the queue and its class (`0` = `Queue`, `1` = a subclass `Sub`, `2` = a subclass `F`
whose `_format` returns `'X' + super()._format()`). Items are tags whose `repr`:
`0` returns `a`; `1` appends a getter, returns `g`; `2` sets `_is_shutdown = True` and
`_unfinished_tasks = 3`, returns `s`; `3` appends a getter then raises `KeyError('r')`; `4`
appends item `0` to `_queue`, returns `a`; `5` sets `q.__class__ = Sub`, returns `c`; `6` deletes
`_queue`, returns `d`. The maxsize `repr` is its decimal text, after appending item `0` to
`_queue` when `putM`, and it sets `_is_shutdown` then raises `KeyError('r')` when `raiseM`. -/

structure ICell where
  obj : QObj Int Nat
  cls : Nat

def iMod (f : QObj Int Nat → QObj Int Nat) : SM ICell Unit :=
  fun s => (.ok (), { s with obj := f s.obj })

def iAppend (x : Nat) (o : QObj Int Nat) : QObj Int Nat :=
  { o with queue := o.queue.map fun (c, xs) => (c, xs ++ [x]) }

def iKeyErr : Exc := .raised "KeyError" "'r'"

def iReprA : Nat → SM ICell (List Char)
  | 0 => pure "a".toList
  | 1 => do iMod (fun o => { o with getters := o.getters ++ [0] }); pure "g".toList
  | 2 => do iMod (fun o => { o with isShutdown := true, unfinished := 3 }); pure "s".toList
  | 3 => do iMod (fun o => { o with getters := o.getters ++ [0] }); SM.lift (.error iKeyErr)
  | 4 => do iMod (iAppend 0); pure "a".toList
  | 5 => fun s => (.ok "c".toList, { s with cls := 1 })
  | _ => do iMod (fun o => { o with queue := none }); pure "d".toList

def iReprM (putM raiseM : Bool) (m : Int) : SM ICell (List Char) :=
  if raiseM then do iMod (fun o => { o with isShutdown := true }); SM.lift (.error iKeyErr)
  else do
    if putM then iMod (iAppend 0)
    SM.lift (fmtIntP m)

def iName : Nat → List Char
  | 0 => "Queue".toList
  | 1 => "Sub".toList
  | _ => "F".toList

def iFmt (putM raiseM : Bool) : SM ICell (List Char) :=
  qFormat (·.obj) (iReprM putM raiseM) iReprA

def iFmtOf (c : Nat) : SM ICell (List Char) :=
  if c = 2 then do let f ← iFmt false false; pure ("X".toList ++ f) else iFmt false false

/-- A `Queue(m)` holding the items `xs`, of class `c`. -/
def iCell (m : Int) (xs : List Nat) (c : Nat := 0) : ICell :=
  { obj := { (queueInit .fifo m : QObj Int Nat) with queue := some (.deque, xs) }, cls := c }

/-- Checked on 3.15.2: `str(q)` is `<Queue maxsize=5 _queue=[a]>` for an empty `Queue(M)` whose
`repr(M)` puts an item; `<Queue maxsize=0 _queue=[g] _getters[1]>` when the item's `repr` adds a
getter; `<Queue maxsize=0 _queue=[s] tasks=3 shutdown>` when it shuts the queue down;
`KeyError('r')` with the getter left added when it raises after adding it; `_queue=[a]` with 2
items left when it appends to `_queue`; `<Queue at 0x... maxsize=0 _queue=[c]>` and
`<Queue maxsize=0 _queue=[c]>` with the class `Sub` afterwards when it reassigns `__class__`;
`<F Xmaxsize=3>` / `<F at 0x... Xmaxsize=3>` for a subclass overriding `_format`; a raising
maxsize `repr` leaves `_is_shutdown` set; `_queue=[d]` with `_queue` gone when the item deletes
it. A `_format` that read every attribute before `repr(maxsize)`, or a `__repr__`/`__str__` that
read `type(self).__name__` after `_format()`, or called `Queue._format` directly, fails these. -/
def QueueFormatInstances : Prop :=
  (iFmt true false (iCell 5 [])).1 = .ok "maxsize=5 _queue=[a]".toList ∧
  (iFmt false false (iCell 0 [1])).1 = .ok "maxsize=0 _queue=[g] _getters[1]".toList ∧
  (iFmt false false (iCell 0 [2])).1 = .ok "maxsize=0 _queue=[s] tasks=3 shutdown".toList ∧
  ((iFmt false false (iCell 0 [3])).1 = .error iKeyErr ∧
    (iFmt false false (iCell 0 [3])).2.obj.getters.length = 1) ∧
  ((iFmt false false (iCell 0 [4])).1 = .ok "maxsize=0 _queue=[a]".toList ∧
    (iFmt false false (iCell 0 [4])).2.obj.items.length = 2) ∧
  ((qRepr (·.cls) iName 0xadd iFmtOf (iCell 0 [5])).1 =
      .ok "<Queue at 0xadd maxsize=0 _queue=[c]>".toList ∧
    (qRepr (·.cls) iName 0xadd iFmtOf (iCell 0 [5])).2.cls = 1 ∧
    (qStr (·.cls) iName iFmtOf (iCell 0 [5])).1 = .ok "<Queue maxsize=0 _queue=[c]>".toList) ∧
  ((qStr (·.cls) iName iFmtOf (iCell 3 [] 2)).1 = .ok "<F Xmaxsize=3>".toList ∧
    (qRepr (·.cls) iName 0xadd iFmtOf (iCell 3 [] 2)).1 = .ok "<F at 0xadd Xmaxsize=3>".toList) ∧
  ((iFmt false true (iCell 0 [])).1 = .error iKeyErr ∧
    (iFmt false true (iCell 0 [])).2.obj.isShutdown = true) ∧
  ((iFmt false false (iCell 0 [6])).1 = .ok "maxsize=0 _queue=[d]".toList ∧
    (iFmt false false (iCell 0 [6])).2.obj.queue = none)

theorem queueFormatInstances_proven : QueueFormatInstances := by
  refine ⟨rfl, rfl, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

/-- **`Queue._format`, `Queue.__repr__`, `Queue.__str__`**: the general statement
(`QueueFormatGeneral`, for every state, view, callbacks, class map) and the concrete instances
checked on 3.15.2 (`QueueFormatInstances`). -/
def QueueFormatSpec : Prop := QueueFormatGeneral ∧ QueueFormatInstances

theorem queueFormat_proven : QueueFormatSpec :=
  ⟨queueFormatGeneral_proven, queueFormatInstances_proven⟩


/-! ## The object in the event-loop world -/

/-- The world's record of a queue object of class `k` with `int` maxsize and items. -/
def QObj.toQSt (k : QKind) (o : QObj Int Int) : QSt :=
  { kind := k, maxsize := o.maxsize, items := o.items, getters := o.getters, putters := o.putters,
    unfinished := o.unfinished, finished := o.finished, isShutdown := o.isShutdown }

/-- `Queue(maxsize)` / `LifoQueue(maxsize)` / `PriorityQueue(maxsize)` in the world: a new queue
object, appended. -/
def qNew (k : QKind) (m : Int) : M Nat := fun w =>
  ({ w with queues := w.queues ++ [(queueInit k m : QObj Int Int).toQSt k] }, .ok w.queues.length)

/-- The difftest's starting world builds its queues with `queueInit`. -/
theorem initWorld_queues (progs : List (List Op)) (nL nE : Nat) (cl : List Nat) (ss : List SemSt)
    (qs : List (QKind × Int)) :
    (initWorld progs nL nE cl ss qs).queues = qs.map fun (k, m) => (queueInit k m : QObj Int Int).toQSt k :=
  rfl

/-! ## Statements -/

/-- **`Queue.__init__`** with each class's **`_init`** (`queues.py:45-56`, `:60-61`, `:289-290`,
`:302-303`). For every `maxsize` of any type and each of the three classes, the new object has
`_maxsize` the argument itself (unchecked), empty `_getters` and `_putters`,
`_unfinished_tasks == 0`, `_finished` an `Event` that is set and has no waiter, an empty `_queue`
that is a `deque` for `Queue` and a `list` for `LifoQueue` and `PriorityQueue`, and
`_is_shutdown == False`; on it `qsize()` is `0`, `empty()` is `True` and `_format()` is
`'maxsize=' + repr(maxsize)` (the `repr`'s exception, if any, propagating), for a `repr` that
leaves the queue as it is (`QueueFormatGeneral` covers the others).

In the event-loop world, a new queue with an int `maxsize` (any sign) is appended and nothing
else changes; on it `full()` is `False`, `get_nowait()` raises `QueueEmpty` and changes
nothing, `task_done()` raises `ValueError('task_done() called too many times')` and changes
nothing, `join()` returns at once without creating a future, and `put_nowait(x)` stores `[x]`,
counts one unfinished task and clears `_finished`, changing nothing else. The difftest's
starting world is built this way (`initWorld_queues`). -/
def QueueInitSpec : Prop :=
  (∀ (μ α : Type) (k : QKind) (m : μ) (tp : List Char),
    (queueInit k m : QObj μ α) =
      { maxsize := m, getters := [], putters := [], unfinished := 0,
        finished := { value := true, waiters := [] },
        queue := some (if k = .fifo then .deque else .list, []), isShutdown := false } ∧
    qQsize tp (queueInit k m : QObj μ α) = .ok 0 ∧
    qEmpty tp (queueInit k m : QObj μ α) = .ok true ∧
    ∀ (S : Type) (L : S → QObj μ α) (s : S) (reprM : μ → Except Exc (List Char))
      (reprA : α → Except Exc (List Char)), L s = queueInit k m →
      qFormat L (fun x => SM.lift (reprM x)) (fun x => SM.lift (reprA x)) s =
        ((reprM m).map ("maxsize=".toList ++ ·), s)) ∧
  ∀ (k : QKind) (m : Int) (W : World),
    qNew k m W = ({ W with queues := W.queues ++ [{
        kind := k, maxsize := m, items := [], getters := [], putters := [], unfinished := 0,
        finished := { value := true, waiters := [] }, isShutdown := false }] },
      .ok W.queues.length) ∧
    let W1 := (qNew k m W).1
    let q := W.queues.length
    (W1.queue q).full = false ∧
    qGetNowait q W1 = (W1, .error .queueEmpty) ∧
    qTaskDone q W1 = (W1, .error (.valueError "task_done() called too many times")) ∧
    qJoinStart q W1 = (W1, .ok (.ret .none)) ∧
    ∀ x, qPutNowait q x W1 = (setQW W1 q { W1.queue q with
      items := [x], unfinished := 1, finished := { value := false, waiters := [] } }, .ok ())

theorem qNew_queue (k : QKind) (m : Int) (W : World) :
    ((qNew k m W).1).queue W.queues.length = (queueInit k m : QObj Int Int).toQSt k := by
  simp [qNew, World.queue, List.getD_eq_getElem?_getD]

theorem evClearQ_run (q : Nat) (w : World) :
    evClear (.qfin q) w =
      (setQW w q { w.queue q with finished := { (w.queue q).finished with value := false } }, .ok ()) :=
  rfl

theorem queueInit_proven : QueueInitSpec := by
  refine ⟨fun μ α k m tp => ?_, fun k m W => ?_⟩
  · refine ⟨?_, rfl, rfl, fun S L s reprM reprA hs => ?_⟩
    · cases k <;> rfl
    · rw [queueFormatGeneral_proven.1, SM.lift_apply, hs]
      rw [show (queueInit k m : QObj μ α).maxsize = m from rfl]
      cases reprM m with
      | error e => rfl
      | ok r =>
        dsimp only
        have hi : (L s).items = [] := by rw [hs]; rfl
        rw [hi, mapM_nil_apply]
        simp [hs, queueInit, Except.map]
  · refine ⟨rfl, ?_⟩
    have hq := qNew_queue k m W
    have hl : W.queues.length < ((qNew k m W).1).queues.length := by simp [qNew]
    generalize (qNew k m W).1 = W1 at hq hl
    have hq' : W1.queue W.queues.length = {
        kind := k, maxsize := m, items := [], getters := [], putters := [], unfinished := 0,
        finished := { value := true, waiters := [] }, isShutdown := false } := by
      rw [hq]; rfl
    have hfull : (W1.queue W.queues.length).full = false := by
      rw [hq']; unfold QSt.full; dsimp only
      by_cases h : m ≤ 0
      · simp [h]
      · simp [h]
    refine ⟨hfull, ?_, ?_, ?_, fun x => ?_⟩
    · simp only [qGetNowait, M.bind_run, getQ_run, hq']; rfl
    · simp only [qTaskDone, M.bind_run, getQ_run, hq']; rfl
    · simp only [qJoinStart, M.bind_run, getQ_run, hq']; rfl
    · simp only [qPutNowait, M.bind_run, getQ_run, hfull]
      rw [hq']
      simp only [Bool.false_eq_true, ite_false]
      rw [M.bind_run, setQ_run']; dsimp only
      rw [M.bind_run]
      rw [evClearQ_run, setQW_queue _ _ (by first | exact hl | (rw [setQW_len]; exact hl)), setQW_setQW]
      dsimp only
      rw [(queueWakeupNext_proven _ _ (by first | exact hl | (rw [setQW_len]; exact hl))).1 (by
          rw [setQW_queue _ _ hl]; intro f hf; cases k <;> simp [qPutRaw] at hf),
        setQW_queue _ _ hl, setQW_setQW]
      cases k <;> rfl

/-! ## `qsize` and `empty` -/

/-- The world's queue record as the object it stands for (`int` maxsize and items). -/
def QSt.toObj (x : QSt) : QObj Int Int :=
  { maxsize := x.maxsize, getters := x.getters, putters := x.putters, unfinished := x.unfinished,
    finished := x.finished, queue := some (qInitCont x.kind, x.items), isShutdown := x.isShutdown }

/-- **`Queue.qsize`** and **`Queue.empty`** (`queues.py:101-103`, `:110-112`). For every object:
`qsize()` is `len(self._queue)`, the number of items of the deque or list, and `empty()` is
`True` exactly when that deque or list has no item; when `_queue` is absent both raise
`AttributeError` (`'<type>' object has no attribute '_queue'`). In the event-loop world the
`qsize()` and `empty()` operations of a task return these methods' results on the queue's
object, and change nothing. -/
def QueueSizeSpec : Prop :=
  (∀ (μ α : Type) (tp : List Char) (o : QObj μ α),
    (o.queue = none → qQsize tp o = .error (noQueueAttr tp) ∧ qEmpty tp o = .error (noQueueAttr tp)) ∧
    (∀ c xs, o.queue = some (c, xs) →
      qQsize tp o = .ok xs.length ∧ qEmpty tp o = .ok (decide (xs = [])))) ∧
  ∀ (t q : Nat) (tp : List Char) (w : World),
    (qQsize tp (w.queue q).toObj = .ok (w.queue q).items.length ∧
      opStart t (.qSize q) w = (w, .ok (.ret (.int (w.queue q).items.length)))) ∧
    (qEmpty tp (w.queue q).toObj = .ok (decide ((w.queue q).items = [])) ∧
      opStart t (.qEmpty q) w = (w, .ok (.ret (.bool (decide ((w.queue q).items = []))))))

theorem queueSize_proven : QueueSizeSpec := by
  constructor
  · intro μ α tp o
    constructor
    · intro h; simp [qQsize, qEmpty, h]
    · intro c xs h
      simp only [qQsize, qEmpty, h]
      cases xs <;> simp
  · intro t q tp w
    constructor
    · constructor
      · rfl
      · rfl
    · constructor
      · simp only [qEmpty, QSt.toObj]; cases (w.queue q).items <;> simp
      · simp only [opStart, M.bind_run, getQ_run]
        cases (w.queue q).items <;> rfl

end PyLean.AsyncioLocks

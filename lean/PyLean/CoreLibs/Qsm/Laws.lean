import PyLean.CoreLibs.Qsm.Model

/-! What the functions of Modules/_queuemodule.c do, told by the items of the queue as a list, the oldest first. -/

namespace PyLean.CoreLibs.Qsm
variable {O S : Type}

/-- The items, the oldest first -/
def view (b : Buf O) : List O := (List.range b.num).filterMap fun i => slot b.items ((b.get + i) % b.cap)

/-- The buffer holds l: from `get` on, around the end, the items of l and then NULL. A buffer without an array holds nothing. -/
def Holds (b : Buf O) (l : List O) : Prop :=
  (b = Buf.zero ∧ l = []) ∨ (8 ≤ b.cap ∧ b.get < b.cap ∧ b.mem.isSome = true ∧ b.num = l.length ∧ b.num ≤ b.cap ∧ b.items.length = b.cap ∧ ∀ i, i < b.cap → b.items[(b.get + i) % b.cap]? = some l[i]?)
/-- The state of a buffer between two calls: the next item comes behind the last one -/
def Good (b : Buf O) : Prop := Holds b (view b) ∧ (b.cap ≠ 0 → b.put = (b.get + b.num) % b.cap)

/-- An array for n pointers in the place of the old one, which is freed after the new one is there; or no memory -/
def newArray (W : World O S) (n : Nat) (old : Option O) (r : S) : Option O × S :=
  match W.calloc n 8 r with | (none, r) => (none, r) | (some p, r) => (some p, W.free old r)

/-- RingBuf_Init(): an empty buffer for 8 items -/
def InitSays (W : World O S) (s : St O S) (r : Int × St O S) : Prop :=
  match W.calloc 8 8 s.rest with
  | (none, x) => r = (-1, { s with buf := Buf.zero, rest := x, exc := some .memory })
  | (some p, x) => r.1 = 0 ∧ r.2 = { s with buf := r.2.buf, rest := x } ∧ Good r.2.buf ∧ view r.2.buf = [] ∧ r.2.buf.cap = 8 ∧ r.2.buf.mem = some p

/-- resize_ringbuf(): the same items in a larger or smaller array, from its first place on -/
def ResizeSays (W : World O S) (n : Nat) (s : St O S) (r : Int × St O S) : Prop :=
  if max 8 n = s.buf.cap then r = (0, s)
  else match newArray W (max 8 n) s.buf.mem s.rest with
    | (none, x) => r = (-1, { s with rest := x })
    | (some p, x) => r.1 = 0 ∧ r.2 = { s with buf := r.2.buf, rest := x } ∧ Holds r.2.buf (view s.buf) ∧ r.2.buf.cap = max 8 n ∧ r.2.buf.mem = some p ∧ r.2.buf.get = 0 ∧ r.2.buf.put = s.buf.num

/-- The buffer after one item more or less, when its array may be changed for one with place for n: the items l, the array and the exception -/
def Moved (W : World O S) (change : Bool) (n : Nat) (s : St O S) (l : List O) (r : St O S) : Prop :=
  let (p, x) := if change then newArray W n s.buf.mem s.rest else (none, s.rest)
  r = { s with buf := r.buf, rest := x } ∧ Good r.buf ∧ view r.buf = l ∧
    match p with | some p => r.buf.cap = n ∧ r.buf.mem = some p | none => r.buf.cap = s.buf.cap ∧ r.buf.mem = s.buf.mem

/-- RingBuf_Get(): the oldest item. An array of more than 8 places, of which less than a quarter is used, is changed for half of it, and at least 8 places, if there is memory. -/
def TakeSays (W : World O S) (s : St O S) (r : Option O × St O S) : Prop :=
  r.1 = (view s.buf).head? ∧ Moved W (decide (8 < s.buf.cap ∧ s.buf.num < s.buf.cap / 4)) (max 8 (s.buf.cap / 2)) s (view s.buf).tail r.2

/-- RingBuf_Put(): the item comes behind the others. A full array is changed for twice of it, and one that is not there for 8 places; without memory nothing is changed. -/
def AppendSays (W : World O S) (item : O) (s : St O S) (r : Int × St O S) : Prop :=
  let n := if s.buf.cap = 0 then 8 else s.buf.cap * 2
  if s.buf.num = s.buf.cap ∧ (newArray W n s.buf.mem s.rest).1 = none then r = (-1, { s with exc := some .memory, rest := (newArray W n s.buf.mem s.rest).2 })
  else r.1 = 0 ∧ Moved W (decide (s.buf.num = s.buf.cap)) n s (view s.buf ++ [item]) r.2

/-- RingBuf_Fini(): first the buffer is empty, then each item is dropped, the oldest first, and then the array is freed -/
def dropped (W : World O S) (s : St O S) : St O S :=
  let t := (view s.buf).foldl (fun s x => W.eff (.decref x) s) { s with buf := Buf.zero }
  { t with rest := W.free s.buf.mem t.rest }

/-- put(): a thread that waits is given the item, and else it comes into the buffer -/
def PutSays (W : World O S) (item : O) (s : St O S) (r : Bool × St O S) : Prop :=
  let keeps (s : St O S) : Prop := AppendSays W item s (if r.1 then 0 else -1, r.2)
  if s.waiting then
    match W.unpark s.rest with
    | ((some p, more), x) => r = (true, { s with waiting := more, rest := W.store p item x })
    | ((none, more), x) => keeps { s with waiting := more, rest := x }
  else keeps s

/-- The exception Empty of the module in which the class was made -/
def noItem (W : World O S) (cls : O) (s : St O S) : Option O × St O S := (none, { s with exc := some (.none_ (W.emptyOf (W.stateOf (W.moduleOf cls)) s.rest)) })

/-- get() from the loop on, for at most `fuel` passes; `none` when more are needed. `till` is the deadline, 0 for none. -/
def GetSays (W : World O S) (cls : O) (wait : Bool) (till : Int) : Nat → St O S → Option (Option O × St O S) → Prop
  | 0, _, r => r = none
  | fuel + 1, s, r =>
    if view s.buf ≠ [] then match r with | none => False | some r => TakeSays W s r
    else if wait = false then r = some (noItem W cls s)
    else
      let (ns, x) := if till = 0 then (-1, s.rest) else W.deadlineGet till s.rest
      let s := { s with rest := x }
      if till ≠ 0 ∧ ns < 0 then r = some (noItem W cls s)
      else match W.park true ns true { s with waiting := true } with
        | ((.ok, item), s) => r = some (item, s)
        | ((.timeout, _), s) => r = some (noItem W cls s)
        | ((.again, _), s) => GetSays W cls wait till fuel s r
        | ((.intr, _), s) => if (W.pending s).1 < 0 then r = some (none, (W.pending s).2) else GetSays W cls wait till fuel (W.pending s).2 r

/-- get(): with a timeout that counts, its time first -/
def CallSays (W : World O S) (n : Nat) (c : O) (b : Int) (t : O) (s : St O S) (r : Option (Option O × St O S)) : Prop :=
  if b = 0 ∨ W.isNone t = true then GetSays W c (b != 0) 0 n s r
  else match W.fromSeconds t 1 s with
    | (none, s1) => r = some (none, s1)
    | (some d, s1) =>
      if d < 0 then r = some (none, { s1 with exc := some (.value "'timeout' must be a non-negative number") })
      else GetSays W c true (W.deadlineInit d s1.rest).1 n { s1 with rest := (W.deadlineInit d s1.rest).2 } r

/-- SimpleQueue.__new__(): a new object with an empty buffer -/
def NewSays (W : World O S) (c : O) (s : St O S) (r : Option O × St O S) : Prop :=
  match W.alloc c 0 s with
  | (none, s1) => r = (none, s1)
  | (some o, s1) => match W.calloc 8 8 s1.rest with
    | (none, x) => r = (none, W.eff (.decref o) { s1 with weak := none, buf := Buf.zero, rest := x, exc := some .memory })
    | (some _, _) => r.1 = some o ∧ InitSays W { s1 with weak := none } (0, r.2)

/-- The module: the class Empty and then SimpleQueue, each put into the state and then into the module -/
def ExecSays (W : World O S) (m : O) (s : St O S) (r : Int × St O S) : Prop :=
  match W.newExc "_queue.Empty" "Exception raised by Queue.get(block=0)/get_nowait()." none none s with
  | (none, s1) => r = (-1, { s1 with rest := W.setEmpty (W.stateOf m) none s1.rest })
  | (some e, s1) => match W.addObject m "Empty" e { s1 with rest := W.setEmpty (W.stateOf m) (some e) s1.rest } with
    | (k, s2) => if k < 0 then r = (-1, s2) else match W.fromSpec m none s2 with
      | (none, s3) => r = (-1, { s3 with rest := W.setType (W.stateOf m) none s3.rest })
      | (some t, s3) => match W.addType m t { s3 with rest := W.setType (W.stateOf m) (some t) s3.rest } with
        | (k, s4) => r = (if k < 0 then -1 else 0, s4)

/-- Calls that run other code leave a buffer that is in order, as each of the functions here does -/
def Kept (W : World O S) : Prop :=
  (∀ o n s, Good s.buf → Good (W.fromSeconds o n s).2.buf) ∧ (∀ b n d s, Good s.buf → Good (W.park b n d s).2.buf) ∧ (∀ s, Good s.buf → Good (W.pending s).2.buf)

/-- A call of put() or get_nowait(), or tp_clear() -/
inductive Op (O : Type) | put (x : O) (block : Int) (timeout : O) | putNowait (x : O) | getNowait | clear
  deriving DecidableEq

/-- The functions -/
structure Fns (O S : Type) where
  state : World O S → O → O
  init : World O S → St O S → Int × St O S
  at_ : Nat → St O S → Option O
  fini : World O S → St O S → St O S
  resize : World O S → Nat → St O S → Int × St O S
  bufGet : World O S → St O S → Option O × St O S
  bufPut : World O S → O → St O S → Int × St O S
  len : St O S → Nat
  isEmpty : St O S → Bool
  clear : World O S → St O S → Int × St O S
  dealloc : World O S → O → St O S → St O S
  new : World O S → O → St O S → Option O × St O S
  handoff : World O S → O → Option O → Bool → St O S → Bool × St O S
  put : World O S → O → Int → O → St O S → Bool × St O S
  putNowait : World O S → O → O → St O S → Bool × St O S
  emptyError : World O S → O → St O S → Option O × St O S
  get : World O S → Nat → O → Int → O → St O S → Option (Option O × St O S)
  getNowait : World O S → Nat → O → O → St O S → Option (Option O × St O S)
  empty : St O S → Int
  qsize : St O S → Int
  sizeof : St O S → Int
  exec : World O S → O → St O S → Int × St O S
  pyInit : World O S → St O S → Option O × St O S

/-- The functions as they are written -/
def fns : Fns O S := ⟨state_, init_, at_, fini_, resize_, bufGet_, bufPut_, len_, isEmpty_, clear_, dealloc_, new_, handoff_, put_, putNowait_, emptyError_, get_, getNowait_, empty_, qsize_, sizeof_, exec_, pyInit_⟩

/-- One call: the items that it took into the queue, and those that it gave or dropped -/
def Fns.one (F : Fns O S) (W : World O S) (cls none_ : O) (op : Op O) (s : St O S) : (List O × List O) × St O S :=
  match op with
  | .put x b t => match F.put W x b t s with | (ok, s) => ((if ok then [x] else [], []), s)
  | .putNowait x => match F.putNowait W none_ x s with | (ok, s) => ((if ok then [x] else [], []), s)
  | .getNowait => match F.getNowait W 1 none_ cls s with | some (x, s) => (([], x.toList), s) | none => (([], []), s)
  | .clear => (([], view s.buf), (F.clear W s).2)
/-- Calls in a row: the items that put() took, those that get_nowait() gave and those that tp_clear() dropped, and the state at the end -/
def Fns.run (F : Fns O S) (W : World O S) (cls none_ : O) : List (Op O) → St O S → (List O × List O) × St O S
  | [], s => (([], []), s)
  | op :: ops, s =>
    let r := F.one W cls none_ op s
    let q := F.run W cls none_ ops r.2
    ((r.1.1 ++ q.1.1, r.1.2 ++ q.1.2), q.2)

/-- The laws -/
structure Law (F : Fns O S) : Prop where
  state : ∀ (W : World O S) m, F.state W m = W.stateOf m
  init : ∀ (W : World O S) s, InitSays W s (F.init W s)
  at_ : ∀ i s, Good s.buf → i < s.buf.num → F.at_ i s = (view s.buf)[i]? ∧ (F.at_ i s).isSome = true
  fini : ∀ (W : World O S) s, Good s.buf → F.fini W s = dropped W s
  resize : ∀ (W : World O S) n s, Good s.buf → s.buf.num ≤ max 8 n → ResizeSays W n s (F.resize W n s)
  bufGet : ∀ (W : World O S) s, Good s.buf → 0 < s.buf.num → TakeSays W s (F.bufGet W s) ∧ (F.bufGet W s).1.isSome = true
  bufPut : ∀ (W : World O S) x s, Good s.buf → AppendSays W x s (F.bufPut W x s)
  len : ∀ s, Good s.buf → F.len s = (view s.buf).length
  isEmpty : ∀ s, Good s.buf → F.isEmpty s = (view s.buf).isEmpty
  clear : ∀ (W : World O S) s, Good s.buf → F.clear W s = (0, dropped W s)
  dealloc : ∀ (W : World O S) o s, Good (W.eff (.untrack o) s).buf → F.dealloc W o s =
    let t := dropped W (W.eff (.untrack o) s)
    W.eff (.decref (W.typeOf o)) (W.eff (.tpFree (W.typeOf o) o) (if t.weak = none then t else W.eff (.clearWeak o) t))
  new : ∀ (W : World O S) c s, NewSays W c s (F.new W c s)
  handoff : ∀ (W : World O S) x p m s, F.handoff W x p m s = (p.isSome, { s with waiting := m, rest := match p with | some p => W.store p x s.rest | none => s.rest })
  put : ∀ (W : World O S) x b t s, Good s.buf → PutSays W x s (F.put W x b t s)
  putNowait : ∀ (W : World O S) n x s, Good s.buf → PutSays W x s (F.putNowait W n x s)
  emptyError : ∀ (W : World O S) c s, F.emptyError W c s = noItem W c s
  get : ∀ (W : World O S) n c b t s, Kept W → Good s.buf → CallSays W n c b t s (F.get W n c b t s)
  getNowait : ∀ (W : World O S) n o c s, Kept W → Good s.buf → GetSays W c false 0 n s (F.getNowait W n o c s)
  empty : ∀ s, Good s.buf → F.empty s = if view s.buf = [] then 1 else 0
  qsize : ∀ s, Good s.buf → F.qsize s = (view s.buf).length
  sizeof : ∀ s, F.sizeof s = 72 + 8 * s.buf.cap
  exec : ∀ (W : World O S) m s, ExecSays W m s (F.exec W m s)
  pyInit : ∀ (W : World O S) s, F.pyInit W s = W.defInit s
  /-- Any calls in a row, in a queue on which no thread waits: what comes out, and then what is left, is what went in, in this order. W is one whose Py_DECREF() does not change the queue. -/
  order : ∀ (W : World O S) c n ops s, (∀ x (s : St O S), (W.eff (.decref x) s).buf = s.buf ∧ (W.eff (.decref x) s).waiting = s.waiting) → Kept W → Good s.buf → s.waiting = false →
    match F.run W c n ops s with
    | ((ins, outs), s1) => outs ++ view s1.buf = view s.buf ++ ins ∧ Good s1.buf ∧ s1.waiting = false

/-- Several threads: in a new queue, after any events, what the threads were given, in the order of the deliveries, and then the items in the buffer, are what put() took, in its order; while a thread waits there is no item in the buffer; and the next item is for the thread that waits longest -/
def ThreadsFor (F : Steps) : Prop := ∀ (O R : Type) [DecidableEq O] (V : World O R) (B : World O (Lot O R)) (cls none_ : O) (events : List (Event O)) (s : St O (Lot O R)),
  Good s.buf → view s.buf = [] → s.rest.line = [] → s.rest.got = [] → s.rest.kept = [] →
  let e := events.foldl (happen F (lotWorld V B) cls none_) s
  Good e.buf ∧ e.rest.got.map (·.2) ++ view e.buf = e.rest.kept ∧ (e.rest.line ≠ [] → view e.buf = [] ∧ e.waiting = true) ∧
    ∀ x t l, e.rest.line = t :: l → (happen F (lotWorld V B) cls none_ e (.put x)).rest.got = e.rest.got ++ [(t, x)] ∧ (happen F (lotWorld V B) cls none_ e (.put x)).rest.line = l
def Threads : Prop := ThreadsFor steps

end PyLean.CoreLibs.Qsm

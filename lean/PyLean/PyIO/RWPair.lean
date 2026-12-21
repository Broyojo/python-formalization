import PyLean.PyIO.Basic

/-!
`Lib/_pyio.py`: `BufferedRWPair` (:1343-1413), and the C twin's forwarding
(`Modules/_io/bufferedio.c:2337-2465`).

The pair holds no state of its own besides the attributes `self.reader` and
`self.writer`, so it is modelled over the objects they name, as scripted, fallible
callees: every call is logged (target object, method, arguments) and answers the next
item of that object's own script, a value or an exception. Whatever a call does inside
(re-entering the pair included) is summed up by its answer, since the pair keeps no
state a re-entrant call could change. Objects are kept by identity (`Ref`): the raw
reader and writer given to `__init__`, and the objects its constructor calls
`BufferedReader(reader, buffer_size)` and `BufferedWriter(writer, buffer_size)` make,
numbered in creation order (their bodies are `BP2.init`, `PyIO/BufPy.lean`). A buffer
passed to `readinto`/`readinto1` is kept by identity too (`Arg.buf`).
-/

namespace PyLean.PyIO

/-- What a call answers. -/
inductive PAns where
  | val (v : Val)
  | raise (c m : String)
  deriving Repr, DecidableEq, Inhabited

def PAns.py : PAns → Py Val
  | .val v => .ok v
  | .raise c m => .error (.named c m)

/-- `bool(v)`. -/
def Val.truthy : Val → Bool
  | .atom .none => false
  | .atom (.int i) => i != 0
  | .atom (.bool b) => b
  | .atom (.bytes b) => !b.isEmpty
  | .atom (.str s) => !s.isEmpty
  | .list l => !l.isEmpty

/-- An object, by identity: the raw reader or writer given to `__init__`, or the `k`-th
object made by a constructor call. -/
inductive Ref where
  | rawR | rawW | obj (k : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- An argument: a value, or the caller's buffer number `k` (the object itself). -/
inductive Arg where
  | v (x : Val) | buf (k : Nat)
  deriving Repr, DecidableEq, Inhabited

structure Pair where
  /-- Each object's script of answers, in its call order (the first entry for an object
  counts); an object without one, or with an exhausted one, answers `None`. -/
  ans : List (Ref × List PAns)
  log : List (Ref × String × List Arg)
  /-- `self.reader` and `self.writer`; `none` while the attribute is unset (an instance
  whose `__init__` did not run or stopped early). -/
  reader : Option Ref
  writer : Option Ref
  /-- How many objects constructor calls have made (the next one is `obj made`). -/
  made : Nat
  deriving Repr, DecidableEq, Inhabited

def Pair.script (p : Pair) (t : Ref) : List PAns := (p.ans.lookup t).getD []

/-- One call `t.m(*args)`: logged, answered by the head of `t`'s script (`None` when
it is empty), which then loses that head. -/
def Pair.call (p : Pair) (t : Ref) (m : String) (args : List Arg) : Pair × PAns :=
  ({ p with log := p.log ++ [(t, m, args)], ans := (t, (p.script t).tail) :: p.ans },
   (p.script t).headD (.val .none))

/-- `AttributeError` of reading an unset instance attribute. -/
def noAttr (a : String) : PyExc :=
  .named "AttributeError" s!"'BufferedRWPair' object has no attribute '{a}'"

/-- `self.reader` (`rd = true`) or `self.writer`. -/
def Pair.side (p : Pair) (rd : Bool) : Option Ref := if rd then p.reader else p.writer

/-- `self.reader.m(*args)` (`rd = true`) or `self.writer.m(*args)`: the attribute read
(`AttributeError` when unset, with no call), then one call whose answer is returned or
whose exception propagates. -/
def Pair.fwd (p : Pair) (rd : Bool) (m : String) (args : List Arg) : Pair × Py Val :=
  match p.side rd with
  | none => (p, .error (noAttr (if rd then "reader" else "writer")))
  | some t => let (p, a) := p.call t m args; (p, a.py)

/-- The pair's operations; a buffer argument is the caller's buffer `k`, and the
defaults of `read()`, `peek()`, `read1()` are explicit. -/
inductive POp where
  | read (n : Option Int) | readinto (b : Nat) | write (b : List Nat) | peek (n : Int)
  | read1 (n : Int) | readinto1 (b : Nat) | readable | writable | flush | close | isatty | closed
  deriving Repr, DecidableEq, Inhabited

/-- `_pyio.BufferedRWPair`'s methods, _pyio.py:1373-1413. -/
def pyPair (p : Pair) : POp → Pair × Py Val
  -- :1373-1376: `None` becomes `-1`
  | .read n => p.fwd true "read" [.v (.int (n.getD (-1)))]
  -- :1378-1379: `b` itself is passed on
  | .readinto b => p.fwd true "readinto" [.buf b]
  -- :1381-1382
  | .write b => p.fwd false "write" [.v (.bytes b)]
  -- :1384-1385
  | .peek n => p.fwd true "peek" [.v (.int n)]
  -- :1387-1388
  | .read1 n => p.fwd true "read1" [.v (.int n)]
  -- :1390-1391
  | .readinto1 b => p.fwd true "readinto1" [.buf b]
  -- :1393-1397
  | .readable => p.fwd true "readable" []
  | .writable => p.fwd false "writable" []
  -- :1399-1400
  | .flush => p.fwd false "flush" []
  -- :1402-1406: `try: self.writer.close() finally: self.reader.close()`; an exception of
  -- the `finally` replaces the writer's
  | .close =>
    let (p, a) := p.fwd false "close" []
    let (p, b) := p.fwd true "close" []
    (p, match b, a with
      | .error e, _ => .error e
      | .ok _, .error e => .error e
      | .ok _, .ok _ => .ok .none)
  -- :1408-1409: `self.reader.isatty() or self.writer.isatty()`
  | .isatty =>
    let (p, a) := p.fwd true "isatty" []
    match a with
    | .error e => (p, .error e)
    | .ok v => if v.truthy then (p, .ok v) else p.fwd false "isatty" []
  -- :1411-1413: `self.writer.closed`
  | .closed => p.fwd false "closed" []

/-- A constructor call `cls(raw, size)`, logged on the raw object it wraps: its
exception propagates; otherwise it makes a new object, `obj made`. -/
def Pair.construct (p : Pair) (raw : Ref) (cls : String) (size : Int) : Pair × Py Ref :=
  let (p, a) := p.call raw cls [.v (.int size)]
  match a with
  | .raise c m => (p, .error (.named c m))
  | .val _ => ({ p with made := p.made + 1 }, .ok (.obj p.made))

/-- `BufferedRWPair.__init__(reader, writer, buffer_size)`, _pyio.py:1359-1371. -/
def pyPairInit (p : Pair) (size : Int) : Pair × Py Val :=
  -- :1364-1365
  let (p, a) := p.call .rawR "readable" []
  match a with
  | .raise c m => (p, .error (.named c m))
  | .val v =>
  if !v.truthy then (p, .error (osError "\"reader\" argument must be readable.")) else
  -- :1367-1368
  let (p, a) := p.call .rawW "writable" []
  match a with
  | .raise c m => (p, .error (.named c m))
  | .val v =>
  if !v.truthy then (p, .error (osError "\"writer\" argument must be writable.")) else
  -- :1370 `self.reader = BufferedReader(reader, buffer_size)`
  let (p, r) := p.construct .rawR "BufferedReader" size
  match r with
  | .error e => (p, .error e)
  | .ok o =>
  let p := { p with reader := some o }
  -- :1371 `self.writer = BufferedWriter(writer, buffer_size)`
  let (p, w) := p.construct .rawW "BufferedWriter" size
  match w with
  | .error e => (p, .error e)
  | .ok o => ({ p with writer := some o }, .ok .none)

/-- `_forward_call` (bufferedio.c:2337-2355): a NULL side is refused with
`ValueError('I/O operation on uninitialized object')` (:2340-2344); otherwise
`PyObject_GetAttr(side, name)` (:2346-2350) and `PyObject_CallObject` with the arguments as
given (:2352): `read(None)` forwards `None`. The side is an exact `io.BufferedReader` or
`io.BufferedWriter` made by `__init__`, which has every forwarded method, so the
`AttributeError(name)` of :2347-2349 (only a failing attribute lookup reaches it) is out of
scope. -/
def Pair.cfwd (p : Pair) (rd : Bool) (m : String) (args : List Arg) : Pair × Py Val :=
  match p.side rd with
  | none => (p, .error (.valueError "I/O operation on uninitialized object"))
  | some t => let (p, a) := p.call t m args; (p, a.py)

/-- The C twin's methods, bufferedio.c:2358-2465. -/
def cPair (p : Pair) : POp → Pair × Py Val
  | .read n => p.cfwd true "read" [.v (match n with | some n => .int n | none => .none)]
  | .readinto b => p.cfwd true "readinto" [.buf b]
  | .write b => p.cfwd false "write" [.v (.bytes b)]
  | .peek n => p.cfwd true "peek" [.v (.int n)]
  | .read1 n => p.cfwd true "read1" [.v (.int n)]
  | .readinto1 b => p.cfwd true "readinto1" [.buf b]
  | .readable => p.cfwd true "readable" []
  | .writable => p.cfwd false "writable" []
  | .flush => p.cfwd false "flush" []
  -- :2421-2438: the reader's exception (chained to the writer's), else the writer's,
  -- else what `reader.close()` returned
  | .close =>
    let (p, a) := p.cfwd false "close" []
    let (p, b) := p.cfwd true "close" []
    (p, match b, a with
      | .error e, _ => .error e
      | .ok _, .error e => .error e
      | .ok v, .ok _ => .ok v)
  -- :2441-2453: the writer first; anything but the object `False` is returned
  | .isatty =>
    let (p, a) := p.cfwd false "isatty" []
    match a with
    | .ok (.bool false) => p.cfwd true "isatty" []
    | a => (p, a)
  -- :2456-2465: a NULL writer is refused with its own message (not `_forward_call`'s);
  -- otherwise `PyObject_GetAttr(writer, "closed")`, answered as is
  | .closed =>
    match p.writer with
    | none => (p, .error (.named "RuntimeError" "the BufferedRWPair object is being garbage-collected"))
    | some t => let (p, a) := p.call t "closed" []; (p, a.py)

/-! ## Properties -/

/-- Every forwarding method of `_pyio.BufferedRWPair` reads `self.reader` (for `read`,
`readinto`, `peek`, `read1`, `readinto1`, `readable`) or `self.writer` (for `write`,
`writable`, `flush`, `closed`): when unset, `AttributeError("'BufferedRWPair' object has
no attribute 'reader'")` (or `'writer'`) with no call; otherwise exactly one call on that
object, logged with the same arguments (`read(None)` asks for `-1`; `readinto(b)` and
`readinto1(b)` pass the caller's buffer object itself), and its answer is returned or
its exception raised unchanged. -/
def RWPairForward : Prop := ∀ (p : Pair) (o : POp) (rd : Bool) (m : String) (args : List Arg),
  (o, rd, m, args) ∈
    [(.readable, true, "readable", []), (.writable, false, "writable", []),
     (.flush, false, "flush", []), (.closed, false, "closed", [])] ∨
  (∃ n, o = .read n ∧ rd = true ∧ m = "read" ∧ args = [.v (.int (n.getD (-1)))]) ∨
  (∃ b : Nat, o = .readinto b ∧ rd = true ∧ m = "readinto" ∧ args = [.buf b]) ∨
  (∃ b : Nat, o = .readinto1 b ∧ rd = true ∧ m = "readinto1" ∧ args = [.buf b]) ∨
  (∃ n : Int, o = .peek n ∧ rd = true ∧ m = "peek" ∧ args = [.v (.int n)]) ∨
  (∃ n : Int, o = .read1 n ∧ rd = true ∧ m = "read1" ∧ args = [.v (.int n)]) ∨
  (∃ b, o = .write b ∧ rd = false ∧ m = "write" ∧ args = [.v (.bytes b)]) →
  pyPair p o =
    match (if rd then p.reader else p.writer) with
    | none => (p, .error (noAttr (if rd then "reader" else "writer")))
    | some t =>
      ({ p with log := p.log ++ [(t, m, args)], ans := (t, (p.script t).tail) :: p.ans },
       ((p.script t).headD (.val .none)).py)

theorem rwPairForward_proven : RWPairForward := by
  have key : ∀ (p : Pair) (rd : Bool) (m : String) (args : List Arg),
      p.fwd rd m args =
      match (if rd then p.reader else p.writer) with
      | none => (p, .error (noAttr (if rd then "reader" else "writer")))
      | some t =>
        ({ p with log := p.log ++ [(t, m, args)], ans := (t, (p.script t).tail) :: p.ans },
         ((p.script t).headD (.val .none)).py) := by
    intro p rd m args
    simp only [Pair.fwd, Pair.side]
    split <;> rfl
  intro p o rd m args h
  rcases h with h | ⟨n, rfl, rfl, rfl, rfl⟩ | ⟨n, rfl, rfl, rfl, rfl⟩ | ⟨n, rfl, rfl, rfl, rfl⟩ |
    ⟨n, rfl, rfl, rfl, rfl⟩ | ⟨n, rfl, rfl, rfl, rfl⟩ | ⟨b, rfl, rfl, rfl, rfl⟩
  · simp only [List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ <;> exact key _ _ _ _
  all_goals exact key _ _ _ _

/-- `close()` on a pair with both attributes set closes both whatever happens: exactly
`writer.close()` then `reader.close()` (`Pair.fwd`); the reader's exception if it
raised (the writer's is then only its context), else the writer's, else `None`. An
unset `self.writer` raises its `AttributeError` in the writer's place and
`reader.close()` still runs; an unset `self.reader` raises its `AttributeError`. -/
def RWPairClose : Prop := ∀ p : Pair,
  let (p1, a) := p.fwd false "close" []
  let (p2, b) := p1.fwd true "close" []
  pyPair p .close = (p2, match b, a with
    | .error e, _ => .error e
    | .ok _, .error e => .error e
    | .ok _, .ok _ => .ok .none) ∧
  (∀ r w, p.reader = some r → p.writer = some w →
    p2.log = p.log ++ [(w, "close", []), (r, "close", [])]) ∧
  (∀ r, p.reader = some r → p.writer = none →
    p2.log = p.log ++ [(r, "close", [])] ∧ (b.toBool → a = .error (noAttr "writer")))

theorem Pair.call_log (p : Pair) (t : Ref) (m : String) (args : List Arg) :
    (p.call t m args).1.log = p.log ++ [(t, m, args)] := rfl

theorem Pair.call_reader (p : Pair) (t : Ref) (m : String) (args : List Arg) :
    (p.call t m args).1.reader = p.reader := rfl

theorem Pair.fwd_some (p : Pair) (rd : Bool) (t : Ref) (m : String) (args : List Arg)
    (h : p.side rd = some t) :
    p.fwd rd m args = ((p.call t m args).1, (p.call t m args).2.py) := by
  simp only [Pair.fwd, h]

theorem rwPairClose_proven : RWPairClose := by
  intro p
  refine ⟨rfl, ?_, ?_⟩
  · intro r w hr hw
    simp [Pair.fwd, Pair.side, hw, hr, Pair.call]
  · intro r hr hw
    simp [Pair.fwd, Pair.side, hw, hr, Pair.call]

/-- `isatty()` asks the reader first (`Pair.fwd`) and returns its answer if truthy
without asking the writer; otherwise it returns (or raises) what the writer's
`isatty()` gives. An exception of the reader's, or an unset `self.reader`, propagates
with no call on the writer. -/
def RWPairIsatty : Prop := ∀ p : Pair,
  let (p1, a) := p.fwd true "isatty" []
  pyPair p .isatty =
    match a with
    | .error e => (p1, .error e)
    | .ok v => if v.truthy then (p1, .ok v) else p1.fwd false "isatty" []

theorem rwPairIsatty_proven : RWPairIsatty := by
  intro p
  rfl

/-- The outcome of the constructor from the answers `a1` of `reader.readable()`, `b1`
of `writer.writable()`, `a2` of `BufferedReader(reader, size)` and `b2` of
`BufferedWriter(writer, size)`: how many of those calls are made, and the result. -/
def initOutcome (a1 b1 a2 b2 : PAns) : Nat × Py Val :=
  match a1 with
  | .raise c m => (1, .error (.named c m))
  | .val v =>
  if !v.truthy then (1, .error (osError "\"reader\" argument must be readable.")) else
  match b1 with
  | .raise c m => (2, .error (.named c m))
  | .val v =>
  if !v.truthy then (2, .error (osError "\"writer\" argument must be writable.")) else
  match a2 with
  | .raise c m => (3, .error (.named c m))
  | .val _ =>
  match b2 with
  | .raise c m => (4, .error (.named c m))
  | .val _ => (4, .ok .none)

/-- `BufferedRWPair.__init__`: the calls `reader.readable()`, `writer.writable()`,
`BufferedReader(reader, size)`, `BufferedWriter(writer, size)` are made in that order
and stop at the first that raises (its exception propagates) or the first inquiry whose
answer is falsy (`OSError('"reader" argument must be readable.')`, then
`'"writer" argument must be writable.'`); if none does, the result is `None`. The
object made by `BufferedReader(...)` (the next new object, `obj made`) is stored in
`self.reader` as soon as it exists, even when `BufferedWriter(...)` then raises; the
one made by `BufferedWriter(...)` (`obj (made + 1)`) in `self.writer`; an attribute not
reached keeps its old value. -/
def RWPairInit : Prop := ∀ (p : Pair) (size : Int),
  let dflt : PAns := .val .none
  let sR := p.script .rawR
  let sW := p.script .rawW
  let o := initOutcome (sR.headD dflt) (sW.headD dflt) ((sR.drop 1).headD dflt)
    ((sW.drop 1).headD dflt)
  let calls : List (Ref × String × List Arg) := [(.rawR, "readable", []), (.rawW, "writable", []),
    (.rawR, "BufferedReader", [.v (.int size)]), (.rawW, "BufferedWriter", [.v (.int size)])]
  let q := (pyPairInit p size).1
  (pyPairInit p size).2 = o.2 ∧ q.log = p.log ++ calls.take o.1 ∧
  q.reader = (if o.1 = 4 then some (.obj p.made) else p.reader) ∧
  q.writer = (if o.2.toBool then some (.obj (p.made + 1)) else p.writer) ∧
  q.made = p.made + (if o.1 = 4 then 1 else 0) + (if o.2.toBool then 1 else 0)

theorem Pair.script_push (p : Pair) (t u : Ref) (l : List PAns) :
    ({ p with ans := (t, l) :: p.ans } : Pair).script u = if u = t then l else p.script u := by
  simp only [Pair.script, List.lookup]
  by_cases h : u = t
  · subst h; simp
  · have : (u == t) = false := by simp [h]
    simp [this, h]

theorem rwPairInit_proven : RWPairInit := by
  intro p size
  rcases p with ⟨ans, log, rd, wr, made⟩
  have e2 : (Ref.rawW == Ref.rawR) = false := by decide
  have e3 : (Ref.rawR == Ref.rawW) = false := by decide
  have e4 : (Ref.rawR == Ref.rawR) = true := by decide
  have e5 : (Ref.rawW == Ref.rawW) = true := by decide
  simp only [pyPairInit, Pair.construct, Pair.call, Pair.script, List.lookup, e2, e3, e4, e5,
    Option.getD_some, List.drop_one]
  generalize (List.lookup Ref.rawR ans).getD [] = sR
  generalize (List.lookup Ref.rawW ans).getD [] = sW
  cases hA1 : sR.headD (.val .none) with
  | raise c m => simp [initOutcome, Except.toBool, hA1]
  | val v1 =>
    cases h1 : v1.truthy
    · simp [initOutcome, Except.toBool, hA1, h1]
    · cases hB1 : sW.headD (.val .none) with
      | raise c m => simp [initOutcome, Except.toBool, hA1, h1, hB1]
      | val w1 =>
        cases h2 : w1.truthy
        · simp [initOutcome, Except.toBool, hA1, h1, hB1, h2]
        · cases hA2 : sR.tail.headD (.val .none) <;> cases hB2 : sW.tail.headD (.val .none) <;>
            simp only [List.lookup, e2, e3, e4, e5, Option.getD_some, hA2, hB2] <;>
            simp [initOutcome, Except.toBool, hA1, h1, hB1, h2]

/-- The twins' `isatty()` agree. False: C asks the writer first and returns anything but
the object `False` (bufferedio.c:2441-2453), `_pyio` asks the reader first and tests
truth (:1408-1409). -/
def RWPairIsattyTwins : Prop := ∀ p : Pair, (cPair p .isatty).2 = (pyPair p .isatty).2

theorem rwPairIsattyTwins_refuted : ¬RWPairIsattyTwins := by
  intro h
  have := h ⟨[(.obj 0, [PAns.raise "ValueError" "I/O operation on closed file."]),
    (.obj 1, [PAns.val (Val.bool true)])], [], some (.obj 0), some (.obj 1), 2⟩
  have e1 : (Ref.obj 1 == Ref.obj 0) = false := by decide
  have e2 : (Ref.obj 0 == Ref.obj 0) = true := by decide
  simp [cPair, pyPair, Pair.cfwd, Pair.fwd, Pair.side, Pair.call, Pair.script, List.lookup,
    PAns.py, e1, e2] at this

end PyLean.PyIO

import PyLean.PyIO.Basic

/-!
`Lib/_pyio.py`: `BufferedRWPair` (:1342-1414), and the C twin's forwarding
(`Modules/_io/bufferedio.c:2274-2465`).

The pair holds no state of its own besides `self.reader` and `self.writer`, so it is
modelled over those two objects as scripted, fallible callees: every call on a side is
logged (side, method, arguments) and answers the next item of that side's script, a
value or an exception. Whatever a call does inside (re-entering the pair included) is
summed up by its answer, since the pair keeps no state a re-entrant call could change.
The constructors `BufferedReader(reader, buffer_size)` and `BufferedWriter(writer,
buffer_size)` are such calls too (their bodies are `BP2.init`, `PyIO/BufPy.lean`).
-/

namespace PyLean.PyIO

inductive Side where
  | r | w
  deriving Repr, DecidableEq, Inhabited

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

structure Pair where
  /-- Answers of the reader's and the writer's calls, in call order. An exhausted script
  answers `None`. -/
  ansR : List PAns
  ansW : List PAns
  log : List (Side × String × List Val)
  deriving Repr, DecidableEq, Inhabited

def Pair.call (p : Pair) (s : Side) (m : String) (args : List Val) : Pair × PAns :=
  let p := { p with log := p.log ++ [(s, m, args)] }
  match s with
  | .r => match p.ansR with
    | [] => (p, .val .none)
    | a :: t => ({ p with ansR := t }, a)
  | .w => match p.ansW with
    | [] => (p, .val .none)
    | a :: t => ({ p with ansW := t }, a)

def Pair.fwd (p : Pair) (s : Side) (m : String) (args : List Val) : Pair × Py Val :=
  let (p, a) := p.call s m args
  (p, a.py)

/-- The pair's operations; a buffer argument `b` is given by its length (`readinto`),
and the defaults of `read()`, `peek()`, `read1()` are explicit. -/
inductive POp where
  | read (n : Option Int) | readinto (n : Nat) | write (b : List Nat) | peek (n : Int)
  | read1 (n : Int) | readinto1 (n : Nat) | readable | writable | flush | close | isatty | closed
  deriving Repr, DecidableEq, Inhabited

/-- `_pyio.BufferedRWPair`'s methods, _pyio.py:1372-1414. -/
def pyPair (p : Pair) : POp → Pair × Py Val
  -- :1372-1375
  | .read n => p.fwd .r "read" [.int (n.getD (-1))]
  -- :1377-1378
  | .readinto n => p.fwd .r "readinto" [.int n]
  -- :1380-1381
  | .write b => p.fwd .w "write" [.bytes b]
  -- :1383-1384
  | .peek n => p.fwd .r "peek" [.int n]
  -- :1386-1387
  | .read1 n => p.fwd .r "read1" [.int n]
  -- :1389-1390
  | .readinto1 n => p.fwd .r "readinto1" [.int n]
  -- :1392-1396
  | .readable => p.fwd .r "readable" []
  | .writable => p.fwd .w "writable" []
  -- :1398-1399
  | .flush => p.fwd .w "flush" []
  -- :1401-1405: `try: self.writer.close() finally: self.reader.close()`; an exception of
  -- the `finally` replaces the writer's
  | .close =>
    let (p, a) := p.call .w "close" []
    let (p, b) := p.call .r "close" []
    (p, match b, a with
      | .raise c m, _ => .error (.named c m)
      | .val _, .raise c m => .error (.named c m)
      | .val _, .val _ => .ok .none)
  -- :1407-1408: `self.reader.isatty() or self.writer.isatty()`
  | .isatty =>
    let (p, a) := p.call .r "isatty" []
    match a with
    | .raise c m => (p, .error (.named c m))
    | .val v => if v.truthy then (p, .ok v) else p.fwd .w "isatty" []
  -- :1410-1412: `self.writer.closed`
  | .closed => p.fwd .w "closed" []

/-- `BufferedRWPair.__init__(reader, writer, buffer_size)`, _pyio.py:1358-1370. -/
def pyPairInit (p : Pair) (size : Int) : Pair × Py Val :=
  let (p, a) := p.call .r "readable" []
  match a with
  | .raise c m => (p, .error (.named c m))
  | .val v =>
  if !v.truthy then (p, .error (osError "\"reader\" argument must be readable.")) else
  let (p, a) := p.call .w "writable" []
  match a with
  | .raise c m => (p, .error (.named c m))
  | .val v =>
  if !v.truthy then (p, .error (osError "\"writer\" argument must be writable.")) else
  let (p, a) := p.call .r "BufferedReader" [.int size]
  match a with
  | .raise c m => (p, .error (.named c m))
  | .val _ =>
  let (p, a) := p.call .w "BufferedWriter" [.int size]
  match a with
  | .raise c m => (p, .error (.named c m))
  | .val _ => (p, .ok .none)

/-- The C twin's methods, bufferedio.c:2357-2465: `_forward_call` passes the arguments
as given (`read(None)` forwards `None`). -/
def cPair (p : Pair) : POp → Pair × Py Val
  | .read n => p.fwd .r "read" [match n with | some n => .int n | none => .none]
  | .readinto n => p.fwd .r "readinto" [.int n]
  | .write b => p.fwd .w "write" [.bytes b]
  | .peek n => p.fwd .r "peek" [.int n]
  | .read1 n => p.fwd .r "read1" [.int n]
  | .readinto1 n => p.fwd .r "readinto1" [.int n]
  | .readable => p.fwd .r "readable" []
  | .writable => p.fwd .w "writable" []
  | .flush => p.fwd .w "flush" []
  -- :2421-2438: the reader's exception (chained to the writer's), else the writer's,
  -- else what `reader.close()` returned
  | .close =>
    let (p, a) := p.call .w "close" []
    let (p, b) := p.call .r "close" []
    (p, match b, a with
      | .raise c m, _ => .error (.named c m)
      | .val _, .raise c m => .error (.named c m)
      | .val v, .val _ => .ok v)
  -- :2441-2453: the writer first; anything but the object `False` is returned
  | .isatty =>
    let (p, a) := p.call .w "isatty" []
    match a with
    | .val (.bool false) => p.fwd .r "isatty" []
    | a => (p, a.py)
  | .closed => p.fwd .w "closed" []

/-! ## Properties -/

/-- Every forwarding method of `_pyio.BufferedRWPair` makes exactly one call, on the
reader for `read`, `readinto`, `peek`, `read1`, `readinto1`, `readable` and on the writer
for `write`, `writable`, `flush` and `closed`, with the same arguments (`read(None)`
asks for `-1`), and returns its answer or raises its exception unchanged. -/
def RWPairForward : Prop := ∀ (p : Pair) (o : POp) (s : Side) (m : String) (args : List Val),
  (o, s, m, args) ∈
    [(.readable, .r, "readable", []), (.writable, .w, "writable", []), (.flush, .w, "flush", []),
     (.closed, .w, "closed", [])] ∨
  (∃ n, o = .read n ∧ s = .r ∧ m = "read" ∧ args = [.int (n.getD (-1))]) ∨
  (∃ n : Nat, o = .readinto n ∧ s = .r ∧ m = "readinto" ∧ args = [.int n]) ∨
  (∃ n : Nat, o = .readinto1 n ∧ s = .r ∧ m = "readinto1" ∧ args = [.int n]) ∨
  (∃ n : Int, o = .peek n ∧ s = .r ∧ m = "peek" ∧ args = [.int n]) ∨
  (∃ n : Int, o = .read1 n ∧ s = .r ∧ m = "read1" ∧ args = [.int n]) ∨
  (∃ b, o = .write b ∧ s = .w ∧ m = "write" ∧ args = [.bytes b]) →
  pyPair p o = ((p.call s m args).1, (p.call s m args).2.py)

theorem rwPairForward_proven : RWPairForward := by
  intro p o s m args h
  rcases h with h | ⟨n, rfl, rfl, rfl, rfl⟩ | ⟨n, rfl, rfl, rfl, rfl⟩ | ⟨n, rfl, rfl, rfl, rfl⟩ |
    ⟨n, rfl, rfl, rfl, rfl⟩ | ⟨n, rfl, rfl, rfl, rfl⟩ | ⟨b, rfl, rfl, rfl, rfl⟩
  · simp only [List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ <;> rfl
  all_goals rfl

/-- `close()` closes both sides whatever happens: exactly `writer.close()` then
`reader.close()`; the reader's exception if it raised (the writer's is then only its
context), else the writer's, else `None`. -/
def RWPairClose : Prop := ∀ p : Pair,
  let (p1, a) := p.call .w "close" []
  let (p2, b) := p1.call .r "close" []
  pyPair p .close = (p2, match b, a with
    | .raise c m, _ => .error (.named c m)
    | .val _, .raise c m => .error (.named c m)
    | .val _, .val _ => .ok .none) ∧
  p2.log = p.log ++ [(.w, "close", []), (.r, "close", [])]

theorem rwPairClose_proven : RWPairClose := by
  intro p
  refine ⟨rfl, ?_⟩
  simp only [Pair.call]
  split <;> split <;> simp_all

/-- `isatty()` asks the reader first and returns its answer if truthy without asking
the writer; otherwise it returns (or raises) what the writer's `isatty()` gives. An
exception of the reader's propagates with no call on the writer. -/
def RWPairIsatty : Prop := ∀ p : Pair,
  let (p1, a) := p.call .r "isatty" []
  pyPair p .isatty =
    match a with
    | .raise c m => (p1, .error (.named c m))
    | .val v => if v.truthy then (p1, .ok v) else
      ((p1.call .w "isatty" []).1, (p1.call .w "isatty" []).2.py)

theorem rwPairIsatty_proven : RWPairIsatty := by
  intro p
  simp only [pyPair]
  split <;> rfl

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
`'"writer" argument must be writable.'`); if none does, the result is `None`. -/
def RWPairInit : Prop := ∀ (p : Pair) (size : Int),
  let dflt : PAns := .val .none
  let o := initOutcome (p.ansR.headD dflt) (p.ansW.headD dflt) ((p.ansR.drop 1).headD dflt)
    ((p.ansW.drop 1).headD dflt)
  let calls := [(Side.r, "readable", ([] : List Val)), (.w, "writable", []),
    (.r, "BufferedReader", [Val.int size]), (.w, "BufferedWriter", [.int size])]
  (pyPairInit p size).2 = o.2 ∧ (pyPairInit p size).1.log = p.log ++ calls.take o.1

theorem rwPairInit_proven : RWPairInit := by
  intro p size
  rcases p with ⟨ansR, ansW, log⟩
  rcases ansR with _ | ⟨a1, _ | ⟨a2, ar⟩⟩ <;> rcases ansW with _ | ⟨b1, _ | ⟨b2, bw⟩⟩ <;>
    (try cases a1) <;> (try cases a2) <;> (try cases b1) <;> (try cases b2) <;>
    simp only [pyPairInit, Pair.call, initOutcome, List.headD, List.drop] <;>
    (repeat' split) <;> simp_all

/-- The twins' `isatty()` agree. False: C asks the writer first and returns anything but
the object `False` (bufferedio.c:2441-2453), `_pyio` asks the reader first and tests
truth (:1407-1408). -/
def RWPairIsattyTwins : Prop := ∀ p : Pair, (cPair p .isatty).2 = (pyPair p .isatty).2

theorem rwPairIsattyTwins_refuted : ¬RWPairIsattyTwins := by
  intro h
  have := h ⟨[PAns.raise "ValueError" "I/O operation on closed file."], [PAns.val (Val.bool true)], []⟩
  revert this
  decide

end PyLean.PyIO

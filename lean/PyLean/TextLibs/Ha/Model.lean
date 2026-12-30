import PyLean.TextLibs.Cs.Base
import PyLean.TextLibs.ReParts

/-! Lib/multiprocessing/heap.py, CPython 3.15.2: the class Heap (:115-316) on real tables. A function gives its outcome and the heap as it is then, also when it raises. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Ha

open PyLean PyLean.CoreLibs.Cli Cn
open PyLean.TextLibs.Bd (T)
open PyLean.Binary64 (F64)

/-- An Arena: which object it is, and its attribute size -/
structure Arena where
  id : Nat
  size : Int
deriving DecidableEq
/-- The tuple `(arena, start, stop)` -/
structure Blk where
  arena : Arena
  start : Int
  stop : Int
deriving DecidableEq
def Blk.len (b : Blk) : Int := b.stop - b.start
/-- What free() gets: a block, or another value -/
inductive Item | blk (b : Blk) | other (v : V)
deriving DecidableEq
/-- The exceptions. A KeyError has the key as its argument. -/
inductive Exc
  /-- `KeyError((arena, x))` -/
  | block (a : Arena) (x : Int)
  /-- `KeyError(length)` -/
  | len (l : Int)
  /-- `KeyError((start, stop))` -/
  | pair (s e : Int)
  /-- `KeyError(arena)` -/
  | arena (a : Arena)
  /-- `ValueError('list.remove(x): x not in list')` -/
  | notInList
  /-- `AssertionError()` -/
  | assertion
  | x (e : X)
deriving DecidableEq
/-- The calls of util.info() and Arena() with the length -/
inductive Asked | info (length : Int) | arena (length : Int)
deriving DecidableEq

abbrev Tab (α β : Type) := α → Option β
def Tab.set {α β : Type} [DecidableEq α] (t : Tab α β) (k : α) (v : β) : Tab α β := fun x => if x = k then some v else t x
def Tab.del {α β : Type} [DecidableEq α] (t : Tab α β) (k : α) : Tab α β := fun x => if x = k then none else t x

/-- The attributes of a Heap. The dict and the default dict are functions, a set is a list without doubles; asked are the calls that were made. -/
structure Heap where
  lastpid : Int
  locked : Bool := false
  size : Int
  lengths : List Int := []
  lenToSeq : Tab Int (List Blk) := fun _ => none
  startTo : Tab (Arena × Int) Blk := fun _ => none
  stopTo : Tab (Arena × Int) Blk := fun _ => none
  allocated : Tab Arena (List (Int × Int)) := fun _ => none
  arenas : List Arena := []
  pending : List Item := []
  mallocs : Int := 0
  frees : Int := 0
  asked : List Asked := []
/-- What the outside gives: os.getpid(), mmap.PAGESIZE, the exception of util.info(), the new Arena or its exception, and format(x, 'n') of a float -/
structure Env where
  pid : Int
  page : Int := 4096
  info : Option X := none
  make : Except X Nat := .ok 0
  fmt : F64 → T := fun _ => []

abbrev Rz (α : Type) := Except Exc α × Heap
def Rz.bind {α β : Type} (r : Rz α) (k : α → Heap → Rz β) : Rz β := match r with | (.ok a, h) => k a h | (.error e, h) => (.error e, h)
@[simp] theorem bind_ok {α β : Type} (a : α) (h : Heap) (k : α → Heap → Rz β) : Rz.bind (.ok a, h) k = k a h := rfl
@[simp] theorem bind_error {α β : Type} (e : Exc) (h : Heap) (k : α → Heap → Rz β) : Rz.bind (.error e, h) k = (.error e, h) := rfl

/-- sys.maxsize -/
abbrev maxsize : Int := 9223372036854775807

/-- __init__ (:123-150); size is mmap.PAGESIZE when it is left out. The lock is a new one, which nobody holds. -/
def init (env : Env) (size : Option Int) : Heap := { lastpid := env.pid, size := dflt size env.page }

/-- _roundup (:153-156) -/
def roundup (n alignment : Int) : Int := let mask := alignment - 1; Re.pyAnd (n + mask) (~~~ mask)

/-- _new_arena (:158-168); 4194304 is 4 * 1024 ** 2, _DOUBLE_ARENA_SIZE_UNTIL (:121). -/
def newArena (env : Env) (size : Int) (h : Heap) : Rz Blk :=
  let length := roundup (max h.size size) env.page
  let h := if h.size < 4194304 then { h with size := h.size * 2 } else h
  let h := { h with asked := h.asked ++ [.info length] }
  match env.info with
  | some e => (.error (.x e), h)
  | none =>
    let h := { h with asked := h.asked ++ [.arena length] }
    match env.make with
    | .error e => (.error (.x e), h)
    | .ok i => (.ok ⟨⟨i, length⟩, 0, length⟩, { h with arenas := h.arenas ++ [⟨i, length⟩] })

/-- `seq.remove(b)` for `seq = self._len_to_seq[n]`, and when seq is empty then, `del self._len_to_seq[n]; self._lengths.remove(n)` (:182-186 and :242-246) -/
def dropLen (n : Int) (b : Blk) (h : Heap) : Rz Unit :=
  match h.lenToSeq n with
  | none => (.error (.len n), h)
  | some seq =>
    if b ∈ seq then
      let seq := seq.erase b
      if seq = [] then
        let h := { h with lenToSeq := h.lenToSeq.del n }
        if n ∈ h.lengths then (.ok (), { h with lengths := h.lengths.erase n }) else (.error .notInList, h)
      else (.ok (), { h with lenToSeq := h.lenToSeq.set n seq })
    else (.error .notInList, h)

/-- `del self._start_to_block[(a, s)]; del self._stop_to_block[(a, e)]` (:179-180, :201-202 and :238-239) -/
def dropEnds (a : Arena) (s e : Int) (h : Heap) : Rz Unit :=
  match h.startTo (a, s) with
  | none => (.error (.block a s), h)
  | some _ =>
    let h := { h with startTo := h.startTo.del (a, s) }
    match h.stopTo (a, e) with
    | none => (.error (.block a e), h)
    | some _ => (.ok (), { h with stopTo := h.stopTo.del (a, e) })

/-- _discard_arena (:170-186); 4194304 is _DISCARD_FREE_SPACE_LARGER_THAN (:120). -/
def discardArena (a : Arena) (h : Heap) : Rz Unit :=
  if a.size < 4194304 then (.ok (), h) else
  match h.allocated a with
  | none => (.error (.arena a), h)
  | some blocks =>
    let h := { h with allocated := h.allocated.del a }
    if blocks = [] then
      (dropEnds a 0 a.size h).bind fun _ h =>
      if a ∈ h.arenas then dropLen a.size ⟨a, 0, a.size⟩ { h with arenas := h.arenas.erase a } else (.error .notInList, h)
    else (.error .assertion, h)

/-- `bisect.bisect_left(l, x)`: between lo and hi, with at most n halvings -/
def bisectL (l : List Int) (x : Int) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | n + 1, lo, hi => if lo < hi then let mid := (lo + hi) / 2; if l.getD mid 0 < x then bisectL l x n (mid + 1) hi else bisectL l x n lo mid else lo
/-- `bisect.bisect_right(l, x)` -/
def bisectR (l : List Int) (x : Int) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | n + 1, lo, hi => if lo < hi then let mid := (lo + hi) / 2; if x < l.getD mid 0 then bisectR l x n lo mid else bisectR l x n (mid + 1) hi else lo
def bisectLeft (l : List Int) (x : Int) : Nat := bisectL l x l.length 0 l.length
/-- `bisect.insort(l, x)` -/
def insort (l : List Int) (x : Int) : List Int := let i := bisectR l x l.length 0 l.length; l.take i ++ x :: l.drop i

/-- _malloc (:188-203). A list of blocks that is empty, on which pop() is an IndexError, has no entry in _len_to_seq. -/
def mallocIn (env : Env) (size : Int) (h : Heap) : Rz Blk :=
  let i := bisectLeft h.lengths size
  if i = h.lengths.length then newArena env size h else
  let length := h.lengths.getD i 0
  match h.lenToSeq length with
  | none => (.error (.len length), h)
  | some seq =>
    match seq.getLast? with
    | none => (.error (.x (builtinX "IndexError" ["LookupError"] (cs "pop from empty list"))), h)
    | some b =>
      let h := if seq.dropLast = [] then { h with lenToSeq := h.lenToSeq.del length, lengths := h.lengths.eraseIdx i } else { h with lenToSeq := h.lenToSeq.set length seq.dropLast }
      (dropEnds b.arena b.start b.stop h).bind fun _ h => (.ok b, h)

/-- _absorb (:235-248) -/
def absorb (b : Blk) (h : Heap) : Rz (Int × Int) :=
  (dropEnds b.arena b.start b.stop h).bind fun _ h => (dropLen (b.stop - b.start) b h).bind fun _ h => (.ok (b.start, b.stop), h)

/-- An outside that is not asked, and a state without attributes -/
def deaf : World := ⟨fun _ s => (.ok .none, s.attrs), fun _ _ => ([], none)⟩
def blank : S := ⟨fun _ => none, []⟩
/-- The exception of `(arena, start, stop) = v` for a value v that is no object; none when v has three members -/
def unpackErr (v : V) : Option X := match (unpackZ 3 v deaf blank).1 with | .error e => some e | .ok _ => none

/-- What follows the merging in _add_free_block (:223-233) -/
def insertFree (b : Blk) (h : Heap) : Heap :=
  match h.lenToSeq (b.stop - b.start) with
  | some seq => { h with lenToSeq := h.lenToSeq.set (b.stop - b.start) (seq ++ [b]), startTo := h.startTo.set (b.arena, b.start) b, stopTo := h.stopTo.set (b.arena, b.stop) b }
  | none => { h with lenToSeq := h.lenToSeq.set (b.stop - b.start) [b], lengths := insort h.lengths (b.stop - b.start), startTo := h.startTo.set (b.arena, b.start) b, stopTo := h.stopTo.set (b.arena, b.stop) b }

/-- `start`, or that of the block before, which is absorbed (:209-214) -/
def leftEdge (b : Blk) (h : Heap) : Rz Int := match h.stopTo (b.arena, b.start) with
  | none => (.ok b.start, h)
  | some prev => (absorb prev h).bind fun p h => (.ok p.1, h)
/-- `stop`, or that of the block behind, which is absorbed (:216-221) -/
def rightEdge (b : Blk) (h : Heap) : Rz Int := match h.startTo (b.arena, b.stop) with
  | none => (.ok b.stop, h)
  | some next => (absorb next h).bind fun p h => (.ok p.2, h)
/-- _add_free_block (:205-233) for a block -/
def addFree (b : Blk) (h : Heap) : Rz Unit :=
  (leftEdge b h).bind fun start h => (rightEdge b h).bind fun stop h => (.ok (), insertFree ⟨b.arena, start, stop⟩ h)

/-- _remove_allocated_block (:250-256) for a block. The default dict makes an empty set for an arena that it does not have. -/
def removeAllocated (b : Blk) (h : Heap) : Rz Unit :=
  let blocks := (h.allocated b.arena).getD []
  if (b.start, b.stop) ∈ blocks then
    let h := { h with allocated := h.allocated.set b.arena (blocks.erase (b.start, b.stop)) }
    if blocks.erase (b.start, b.stop) = [] then discardArena b.arena h else (.ok (), h)
  else (.error (.pair b.start b.stop), { h with allocated := h.allocated.set b.arena blocks })

/-- Another value cannot be taken apart; one with three members, and an object, is outside. -/
def badItem (v : V) : Exc := if isObj v = true then .x badShape else .x ((unpackErr v).getD badShape)
/-- `self._add_free_block(block); self._remove_allocated_block(block)` (:265-266 and :291-292) -/
def freeOne (i : Item) (h : Heap) : Rz Unit := match i with
  | .blk b => (addFree b h).bind fun _ h => removeAllocated b h
  | .other v => (.error (badItem v), h)

/-- _free_pending_blocks (:258-266): n is the number of pending blocks. -/
def freePendingN : Nat → Heap → Rz Unit
  | 0, h => (.ok (), h)
  | n + 1, h => match h.pending.getLast? with
    | none => (.ok (), h)
    | some i => (freeOne i { h with pending := h.pending.dropLast }).bind fun _ h => freePendingN n h
def freePending (h : Heap) : Rz Unit := freePendingN h.pending.length h

/-- `'{0:n}'.format(i)` for an int: its digits, or the ValueError of more than 4300 of them -/
def digitsN (i : Int) : Except X T := if Long i then .error limitX else .ok (Bd.num i)
def unlock {α : Type} (r : Rz α) : Rz α := (r.1, { r.2 with locked := false })
/-- free (:268-294) -/
def free (env : Env) (i : Item) (h : Heap) : Rz Unit :=
  if env.pid ≠ h.lastpid then (match digitsN env.pid, digitsN h.lastpid with
    | .ok a, .ok b => (.error (.x (builtinX "ValueError" [] (cs "My pid (" ++ (a ++ (cs ") is not last pid " ++ b))))), h)
    | .error e, _ | _, .error e => (.error (.x e), h))
  else if h.locked = true then (.ok (), { h with pending := h.pending ++ [i] })
  else unlock ((freePending { h with locked := true, frees := h.frees + 1 }).bind fun _ h => freeOne i h)

/-- `{0:n}` of the argument size: a float is formatted by the outside. -/
def fmtSize (env : Env) (v : V) : Except X T := match fltOf v with | some x => .ok (env.fmt x) | none => digitsN ((numOf v).getD 0)
/-- `size < 0` and `sys.maxsize <= size` (:298-301), and max(size, 1) as an int (:308): a float above 1 has no `&`. -/
def checkSize (env : Env) (v : V) : Except X Unit :=
  let low : Option Bool := match fltOf v with | some x => some (F64.lt x (F64.ofInt 0)) | none => (numOf v).map fun i => decide (i < 0)
  let high : Bool := match fltOf v with | some x => (PyLean.Binary64.float_richcompare x (.int maxsize) .ge).getD false | none => decide (maxsize ≤ (numOf v).getD 0)
  match low with
  | none => .error (typeX (cs "'<' not supported between instances of '" ++ (kindName v ++ cs "' and 'int'")))
  | some true => (match fmtSize env v with | .error e => .error e | .ok t => .error (builtinX "ValueError" [] (cs "Size " ++ (t ++ cs " out of range"))))
  | some false => if high = true then (match fmtSize env v with | .error e => .error e | .ok t => .error (builtinX "OverflowError" ["ArithmeticError"] (cs "Size " ++ (t ++ cs " too large")))) else .ok ()
def wanted (v : V) : Except X Int := match fltOf v with
  | some x => if F64.lt x (F64.ofInt 1) = true then .ok 1 else .error (typeX (cs "unsupported operand type(s) for &: 'float' and 'int'"))
  | none => .ok (max ((numOf v).getD 0) 1)

/-- `self._allocated_blocks[a].add((s, e))` -/
def addAllocated (a : Arena) (p : Int × Int) (h : Heap) : Heap := let l := (h.allocated a).getD []; { h with allocated := h.allocated.set a (if p ∈ l then l else l ++ [p]) }
/-- Behind the pending blocks (:308-316) -/
def carve (env : Env) (size : Int) (h : Heap) : Rz Blk :=
  let size := roundup size 8
  (mallocIn env size h).bind fun b h =>
  let stop := b.start + size
  (if stop < b.stop then addFree ⟨b.arena, stop, b.stop⟩ h else (.ok (), h)).bind fun _ h =>
  (.ok ⟨b.arena, b.start, stop⟩, addAllocated b.arena (b.start, stop) h)
/-- malloc (:296-316). none: the lock is held, and the call waits until another thread gives it back. -/
def malloc (env : Env) (size : V) (h : Heap) : Option (Rz Blk) :=
  match checkSize env size with
  | .error e => some (.error (.x e), h)
  | .ok _ =>
    let h := if env.pid ≠ h.lastpid then { init env none with asked := h.asked } else h
    if h.locked = true then none else
    some (unlock ((freePending { h with locked := true, mallocs := h.mallocs + 1 }).bind fun _ h =>
      match wanted size with | .error e => (.error (.x e), h) | .ok n => carve env n h))

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Ha

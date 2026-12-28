import PyLean.PyIO.BufRaw

/-!
`Lib/_pyio.py`: `_BufferedIOMixin` (:765-873), `BufferedReader` (:1038-1236),
`BufferedWriter` (:1238-1340), `BufferedRandom` (:1416-1487) over the scripted,
re-entrant `Raw` (`kind` 0, 1, 2), with `RawIOBase.read`/`readall` of the raw
(:610-638).

The locks are `_thread.allocate_lock()` (:1060, :1256), which is not re-entrant:
a call that takes a lock this thread already holds blocks forever. That is
`hangErr`, and `hung` records it (the harness swaps `_pyio.Lock` for one that
raises instead of blocking). After `detach`, `self.raw` is `None`, so every
`self.raw.attr` raises `AttributeError`.
-/

namespace PyLean.PyIO

open PyLean

structure BufP where
  raw : Raw
  detached : Bool
  kind : Nat
  size : Nat
  readBuf : List Nat
  readPos : Nat
  writeBuf : List Nat
  /-- `_read_lock` is held. -/
  rl : Bool
  /-- `_write_lock` is held. -/
  wl : Bool
  /-- A lock was taken twice: the thread hangs. -/
  hung : Bool
  /-- `self.writable()` of a reader (`kind` 0) whose class overrides it: `none` is
  IOBase's (:451-456, `False`); `some .ok` answers `True`, `some (.int v)` the int `v`,
  `some (.raise c m)` raises `c(m)`. Only the mixin's `truncate` asks it. -/
  wsub : Option QStep := none
  deriving Repr, DecidableEq, Inhabited

abbrev PH := BfOp → SM BufP Val

/-- A Python method body: state and exceptions, plus the handler for re-entry. -/
def PM (α : Type) := PH → BufP → BufP × Py α

instance : Monad PM where
  pure a := fun _ s => (s, .ok a)
  bind m f := fun R s =>
    match m R s with
    | (s', .ok a) => f a R s'
    | (s', .error e) => (s', .error e)

namespace BP2

def get : PM BufP := fun _ s => (s, .ok s)
def put (s : BufP) : PM Unit := fun _ _ => (s, .ok ())
def mod (f : BufP → BufP) : PM Unit := fun _ s => (f s, .ok ())
def thr {α : Type} (e : PyExc) : PM α := fun _ s => (s, .error e)
def attempt {α : Type} (m : PM α) : PM (Py α) := fun R s => let (s', r) := m R s; (s', .ok r)
def ofPy {α : Type} (r : Py α) : PM α := fun _ s => (s, r)

def noneAttr (a : String) : PyExc := .named "AttributeError" s!"'NoneType' object has no attribute '{a}'"

/-- The start of a callback into the raw stream (see `BC2.callback`). -/
def callback (c : RCall) : PM Unit := fun R s =>
  let (r, h) := s.raw.enter c
  let s := { s with raw := r }
  match h with
  | none => (s, .ok ())
  | some op =>
    let (s, v) := R op s
    let s := { s with raw := s.raw.note v }
    if s.hung then (s, .error hangErr) else (s, .ok ())

/-- `self.raw.attr(...)`: `self.raw` is `None` after `detach`. -/
def onRaw {α : Type} (attr : String) (c : RCall) (f : Raw → Raw × α) : PM α := do
  let s ← get
  if s.detached then thr (noneAttr attr)
  callback c
  let s ← get
  let (r, a) := f s.raw
  put { s with raw := r }
  pure a

/-- A call on the raw object a caller already holds (not through `self.raw`). -/
def onRawObj {α : Type} (c : RCall) (f : Raw → Raw × α) : PM α := do
  callback c
  let s ← get
  let (r, a) := f s.raw
  put { s with raw := r }
  pure a

/-- `self.raw.readable()`, `writable()`, `seekable()`: a callback answering any object. -/
def inquiry (attr : String) (c : RCall) (flag : Raw → Bool) : PM QAns := do
  let r ← onRaw attr c (fun r => r.inquire (flag r))
  ofPy r

/-- The same call on the `raw` argument of a constructor. -/
def inquiryObj (c : RCall) (flag : Raw → Bool) : PM QAns := do
  let r ← onRawObj c (fun r => r.inquire (flag r))
  ofPy r

/-- `with self._read_lock:` / `with self._write_lock:` around `m`. -/
def withLock {α : Type} (w : Bool) (m : PM α) : PM α := fun R s =>
  if (if w then s.wl else s.rl) then ({ s with hung := true }, .error hangErr) else
  let (s2, r) := m R (if w then { s with wl := true } else { s with rl := true })
  ((if w then { s2 with wl := false } else { s2 with rl := false }), r)

/-- `_BufferedIOMixin.closed`, _pyio.py:838-840: `self.raw.closed`, the object as it is. -/
def closedObj : PM CObj := do
  let r ← onRaw "closed" .closed Raw.closedAttr
  ofPy r

/-- `if self.closed:` (or `not self.closed`): the property `self.raw.closed`, then the truth
of its object, whose `__bool__` may raise (`Raw.closedTruth`). -/
def closed : PM Bool := do
  let r ← onRaw "closed" .closed Raw.closedTruth
  ofPy r

/-- `IOBase._checkClosed`, _pyio.py:473-478. -/
def checkClosed (msg : String) : PM Unit := do
  let c ← closed
  if c then thr (.valueError msg)

/-- `BufferedReader._reset_read_buf`, _pyio.py:1065-1067. -/
def resetRead : PM Unit := mod fun s => { s with readBuf := [], readPos := 0 }

/-- `RawIOBase.read(n)` for `n >= 0`, _pyio.py:610-627: the bytearray starts zeroed. -/
def rawRead (n : Nat) (viaSelf : Bool := true) : PM (Option (List Nat)) := do
  -- `self.raw.read` is looked up first; then `bytearray(size.__index__())` (:620),
  -- and `buffer_size` can be huge after `__init__(raw, 2**48)`, which _pyio accepts
  if viaSelf then
    let s ← get
    if s.detached then thr (noneAttr "read")
  -- `bytearray(n)`: `PyNumber_AsSsize_t(n, OverflowError)` (Objects/bytearrayobject.c:1059),
  -- then the allocation, with the difftest's allocator
  if (n : Int) > ssizeMax then thr (.overflowError "cannot fit 'int' into an index-sized integer")
  if n ≥ testAllocLimit then thr memoryError
  let res ← if viaSelf then onRaw "read" (.readinto n) (fun r => r.readinto n)
    else onRawObj (.readinto n) (fun r => r.readinto n)
  match res with
  | .exc e _ _ => thr e
  | .none => pure none
  | .data d => pure (some d)
  | .count _ => pure (some [])
  | .wrong => thr (strLtErr "<")
  | .bad v =>
    if v < 0 ∨ v > n then thr (.valueError s!"readinto returned {v} outside buffer size {n}")
    else pure (some (List.replicate v.toNat 0))

/-- `RawIOBase.readall`, _pyio.py:629-638: its `self.read` is the raw's own. -/
def rawReadall : Nat → List Nat → PM (Option (List Nat))
  | 0, _ => thr .modelFuel
  | fuel + 1, res => do
    let r ← rawRead 131072 false
    match r with
    | none => if res ≠ [] then pure (some res) else pure none
    | some d => if d = [] then pure (some res) else rawReadall fuel (res ++ d)

def tail (s : BufP) : List Nat := s.readBuf.drop s.readPos

/-- Fuel for a loop: every step reads or writes a byte, or runs a script step or hook;
`growth` bounds what a re-entered call can add to the raw while the loop runs. -/
def fuelOf (s : BufP) : Nat :=
  s.raw.rs.length + s.raw.ws.length + s.raw.hooks.length + s.raw.data.length + s.raw.growth +
    s.writeBuf.length + 4

/-- The `while avail < n` loop of `_read_unlocked`, _pyio.py:1119-1125:
`(chunks, avail, nodata)`, with `nodata = none` for `None`. -/
def readMore (n : Int) (wanted : Nat) : Nat → List Nat → Int → PM (List Nat × Int × Option (List Nat))
  | 0, _, _ => thr .modelFuel
  | fuel + 1, chunks, avail => do
    if avail < n then
      let c ← rawRead wanted
      match c with
      | none => pure (chunks, avail, none)
      | some d =>
        if d = [] then pure (chunks, avail, some [])
        else readMore n wanted fuel (chunks ++ d) (avail + d.length)
    else pure (chunks, avail, some [])

/-- `type(a).__name__` of a harness object. -/
def atomName : Atom → String
  | .none => "NoneType"
  | .int _ => "int"
  | .bool _ => "bool"
  | .bytes _ => "bytes"
  | .str _ => "str"

/-- `b"".join(chunks) or nodata_val` (_pyio.py:1107) over chunks that are bytes or str: the
first str (at index `i`) raises `TypeError('sequence item i: expected a bytes-like object, str
found')`; an empty join gives `nodata` (`none` for `None`). -/
def joinChunks (chunks : List Atom) (nodata : Option (List Nat)) : PM (Option (List Nat)) :=
  match chunks.findIdx? (fun a => match a with | .str _ => true | _ => false) with
  | some i => thr (.typeError s!"sequence item {i}: expected a bytes-like object, str found")
  | none =>
    let b := chunks.flatMap (fun a => match a with | .bytes b => b | _ => [])
    pure (if b = [] then nodata else some b)

/-- The loop of `_read_unlocked` for a raw with no `readall`, _pyio.py:1097-1107:
`chunk = self.raw.read()` until `chunk in (b"", None)`, which is `nodata_val`; every other
answer is measured with `len(chunk)` (an int, a bool or another object without `len` raises
`TypeError("object of type '<type>' has no len()")`) and appended, a str too, which the
join then refuses. -/
def readAllLoop : Nat → List Atom → PM (Option (List Nat))
  | 0, _ => thr .modelFuel
  | fuel + 1, chunks => do
    let r ← onRaw "read" .read Raw.raStep
    let a ← ofPy r
    match a with
    | .obj .none => joinChunks chunks none
    | .obj (.bytes []) => joinChunks chunks (some [])
    | .obj (.bytes b) => readAllLoop fuel (chunks ++ [.bytes b])
    | .obj (.str c) => readAllLoop fuel (chunks ++ [.str c])
    | .obj x => thr (.typeError s!"object of type '{atomName x}' has no len()")
    | _ => thr (.typeError "object of type 'SelfRepr' has no len()")

/-- `_read_unlocked`, _pyio.py:1082-1132 (`n = -1` for "all"): `none` is `None`. -/
def readUnlocked (n : Int) : PM (Option (List Nat)) := do
  let s ← get
  let t := tail s
  if n = -1 then
    resetRead
    let s' ← get
    -- `hasattr(self.raw, 'readall')` is False for `None`; the loop then reads `self.raw.read`
    if s'.detached then thr (noneAttr "read")
    match s'.raw.ra with
    | .inherit =>
      let chunk ← rawReadall (fuelOf s') []
      match chunk with
      | none => pure (if t ≠ [] then some t else none)
      | some c => pure (some (t ++ c))
    | .custom _ =>
      -- `chunk = self.raw.readall()` (:1092-1096): `None` gives `buf[pos:] or None`, anything
      -- else `buf[pos:] + chunk`, which only bytes can follow
      let r ← onRaw "readall" .readall Raw.raStep
      let a ← ofPy r
      match a with
      | .obj .none => pure (if t ≠ [] then some t else none)
      | .obj (.bytes b) => pure (some (t ++ b))
      | .obj x => thr (.typeError s!"can't concat {atomName x} to bytes")
      | _ => thr (.typeError "can't concat SelfRepr to bytes")
    | .absent _ => readAllLoop (fuelOf s' + s'.raw.ra.len) [.bytes t]
    | .raises c m mro =>
      -- `hasattr` runs the getter, which raises: `AttributeError` is `False`, anything else
      -- propagates
      let e ← onRawObj .readallGet (fun r => ({ r with excMro := mro }, PyExc.named c m))
      if mro.contains "AttributeError" then readAllLoop (fuelOf s') [.bytes t]
      else thr e
  else
    let avail : Int := t.length
    if n ≤ avail then
      mod fun s => { s with readPos := s.readPos + n.toNat }
      pure (some (t.take n.toNat))
    else
      let wanted := max s.size n.toNat
      let (out, avail, nodata) ← readMore n wanted (fuelOf s) t avail
      let k := min n avail
      mod fun s => { s with readBuf := out.drop k.toNat, readPos := 0 }
      if out ≠ [] then pure (some (out.take k.toNat)) else pure nodata

/-- `_peek_unlocked`, _pyio.py:1145-1154. -/
def peekUnlocked (n : Nat) : PM (List Nat) := do
  let s ← get
  let want := min n s.size
  let have' := (tail s).length
  if have' < want ∨ have' = 0 then
    let cur ← rawRead (s.size - have')
    match cur with
    | some d =>
      if d ≠ [] then mod fun s => { s with readBuf := tail s ++ d, readPos := 0 }
    | none => pure ()
  let s ← get
  pure (tail s)

/-- `BlockingIOError(errno, strerror, characters_written)` built with three arguments,
as `errno|strerror|characters_written` (the difftest prints `errno` by its
`errno.errorcode` name, `None` as `None`). -/
def blockingIO (errno strerror : String) (written : Int) : PyExc :=
  .named "BlockingIOError" s!"{errno}|{strerror}|{written}"

/-- `isinstance(e, cls)` for an exception `e` the body just caught, under the class
hierarchy the raw recorded: `e`'s own class is `cls`, or `e` is of the class whose MRO the
raw recorded last (`Raw.excMro`, set by every raise of `closed`, `seek` and `tell`; within
a run a class name names one class, so its MRO is that one) and that MRO holds `cls`. A
user subclass of `BlockingIOError` raised by the raw's `closed` is therefore an instance. -/
def excIsInst (mro : List String) (e : PyExc) (cls : String) : Bool :=
  e.className == cls || (mro.head? == some e.className && mro.contains cls)

/-- `BlockingIOError(errno.EAGAIN, "write could not complete without blocking", 0)`,
_pyio.py:1308-1310. -/
def blockingNone : PyExc := blockingIO "EAGAIN" "write could not complete without blocking" 0

/-- The text of `e.errno` in the rendering `errno|strerror|characters_written` that this
model gives every `BlockingIOError` (`blockingIO`, and a scripted `raise` of that class,
which the difftest builds the same way): the characters before the first `|`. An errno
prints as its `errno.errorcode` name, a decimal or `None`, none of which holds a `|`. -/
def fieldErrno (m : String) : String :=
  String.ofList (m.toList.takeWhile (· ≠ '|'))

/-- The text of `e.strerror` in that rendering: what lies between the first and the last
`|` (`characters_written` prints as a decimal or `unset`, without a `|`; the strerror
text may hold any character, `|` included). -/
def fieldStrerror (m : String) : String :=
  let rest := (m.toList.dropWhile (· ≠ '|')).drop 1
  String.ofList ((rest.reverse.dropWhile (· ≠ '|')).drop 1).reverse

/-- `e.errno` of the exception `except BlockingIOError as e:` caught (:1279, :1286): the
attribute the exception carries, whoever raised it (`_flush_unlocked`'s own
`BlockingIOError(EAGAIN, ...)`, or one that user code inside that flush raised, such as
the raw's `closed`). -/
def excErrno (e : PyExc) : String := fieldErrno e.message

/-- `e.strerror` of that exception. -/
def excStrerror (e : PyExc) : String := fieldStrerror e.message

/-- The loop of `BufferedWriter._flush_unlocked`, _pyio.py:1303-1315. -/
def flushLoop : Nat → PM Unit
  | 0 => thr .modelFuel
  | fuel + 1 => do
    let s ← get
    if s.writeBuf = [] then pure () else
    let res ← onRaw "write" (.write s.writeBuf) (fun r => r.write s.writeBuf)
    match res with
    | .exc e _ mro =>
      -- `except BlockingIOError:` matches subclasses too
      if mro.contains "BlockingIOError" then
        thr (.named "RuntimeError" "self.raw should implement RawIOBase: it should not raise BlockingIOError")
      else thr e
    | .none => thr blockingNone
    | .data _ => flushLoop fuel
    | .wrong => thr (strLtErr ">")
    | .bad v =>
      let s ← get
      if v > s.writeBuf.length ∨ v < 0 then thr (osError "write() returned incorrect number of bytes")
      mod fun s => { s with writeBuf := s.writeBuf.drop v.toNat }
      flushLoop fuel
    | .count n =>
      let s ← get
      if n > s.writeBuf.length then thr (osError "write() returned incorrect number of bytes")
      mod fun s => { s with writeBuf := s.writeBuf.drop n }
      flushLoop fuel

/-- `BufferedWriter._flush_unlocked`, _pyio.py:1300-1315: `closed` is read once. -/
def flushUnlocked (fuel : Nat) : PM Unit := do
  let c ← closed
  if c then thr (.valueError "flush on closed file")
  flushLoop fuel

/-- `flush()`: `BufferedWriter.flush` (:1296-1298) or the mixin's (:808-811). -/
def flush : PM Val := do
  let s ← get
  if s.kind = 0 then
    let c ← closed
    if c then thr (.valueError "flush on closed file")
    let r ← onRaw "flush" .flush Raw.flush
    -- the mixin drops what `raw.flush()` returns
    let _ ← ofPy r
    pure .none
  else
    withLock true (do let s ← get; flushUnlocked (fuelOf s))
    pure .none

def flushIfRandom : PM Unit := do
  let s ← get
  if s.kind = 2 then let _ ← flush

def optBytes (r : Option (List Nat)) : Val := match r with
  | some d => .bytes d
  | none => .none

/-- `BufferedReader.read`, _pyio.py:1069-1080; `BufferedRandom.read`, :1459-1463. -/
def read (size : Option Int) : PM Val := do
  flushIfRandom
  let n := size.getD (-1)
  if n < -1 then thr (.valueError "invalid number of bytes to read")
  let r ← withLock false (readUnlocked n)
  pure (optBytes r)

/-- `BufferedReader.read1`, _pyio.py:1156-1168; `BufferedRandom.read1`, :1473-1475. -/
def read1 (size : Int) : PM Val := do
  flushIfRandom
  checkClosed "read of closed file"
  let s ← get
  let n : Int := if size < 0 then s.size else size
  if n = 0 then pure (.bytes []) else
  withLock false do
    let _ ← peekUnlocked 1
    let s ← get
    let r ← readUnlocked (min n (tail s).length)
    pure (optBytes r)

/-- `BufferedReader.peek`, _pyio.py:1134-1143; `BufferedRandom.peek`, :1469-1471. -/
def peek (n : Int) : PM Val := do
  flushIfRandom
  checkClosed "peek of closed file"
  let r ← withLock false (peekUnlocked n.toNat)
  pure (.bytes r)

/-- Where the slice bound `i` falls in a buffer of `len` bytes (`PySlice_AdjustIndices`): a negative one counts from the end. -/
def sliceAt (len : Nat) (i : Int) : Nat := if i < 0 then (len + i).toNat else min i.toNat len

/-- `buf[lo:lo+len(d)] = d`. -/
def storeAt (buf : List Nat) (lo : Nat) (d : List Nat) : List Nat := buf.take lo ++ d ++ buf.drop (lo + d.length)

/-- The `while written < len(buf)` loop of `_readinto`, _pyio.py:1191-1219: `written`, which a raw stream that
answers a negative number makes negative, and the contents of the buffer of `len` bytes. -/
def readintoLoop (len : Nat) (one : Bool) : Nat → Int → List Nat → PM (Int × List Nat)
  | 0, _, _ => thr .modelFuel
  | fuel + 1, written, buf => do
    if written < len then
      let s ← get
      -- `avail` is bounded by `len(buf)`, not by the space left, so the slice
      -- `buf[written:written+avail]` can be shorter than the bytes assigned to it
      let avail := min (tail s).length len
      if avail > 0 ∧ sliceAt len (written + avail) - sliceAt len written ≠ avail then
        thr (.valueError "memoryview assignment: lvalue and rvalue have different structures")
      let (written, buf) := if avail > 0 then
          (written + avail, storeAt buf (sliceAt len written) ((tail s).take avail)) else (written, buf)
      if avail > 0 then mod fun s => { s with readPos := s.readPos + avail }
      if avail > 0 ∧ written = len then pure (written, buf) else
      let s ← get
      if (len : Int) - written > s.size then
        let k := len - sliceAt len written
        let res ← onRaw "readinto" (.readinto k) (fun r => r.readinto k)
        match res with
        | .exc e _ _ => thr e
        | .none | .count 0 | .data [] => pure (written, buf)
        | .count _ => pure (written, buf)
        | .wrong => thr (.typeError "unsupported operand type(s) for +=: 'int' and 'str'")
        | .bad v =>
          -- an int answer, of either sign, that stored nothing
          if v = 0 then pure (written, buf) else
          let written := written + v
          if one ∧ written ≠ 0 then pure (written, buf) else readintoLoop len one fuel written buf
        | .data d =>
          let buf := storeAt buf (sliceAt len written) d
          let written := written + d.length
          if one ∧ written ≠ 0 then pure (written, buf) else readintoLoop len one fuel written buf
      else
        if !(one && decide (written ≠ 0)) then
          let p ← peekUnlocked 1
          if p = [] then pure (written, buf)
          else if one ∧ written ≠ 0 then pure (written, buf)
          else readintoLoop len one fuel written buf
        else if one ∧ written ≠ 0 then pure (written, buf)
        else readintoLoop len one fuel written buf
    else pure (written, buf)

/-- `_readinto`, _pyio.py:1175-1221, with a buffer of `len` bytes `0xff`;
`BufferedRandom.readinto(1)` flushes first (:1465-1467, :1477-1479). -/
def readinto (len : Nat) (one : Bool) : PM Val := do
  flushIfRandom
  checkClosed "readinto of closed file"
  if len = 0 then pure (.list [.int 0, .bytes []]) else
  let s ← get
  let (w, buf) ← withLock false (readintoLoop len one (fuelOf s + len) 0 (List.replicate len 255))
  pure (.list [.int w, .bytes buf])

/-- `memoryview(a)`'s refusal (Objects/memoryobject.c, `PyMemoryView_FromObject`). -/
def memoryviewErr (a : Atom) : PyExc :=
  .typeError s!"memoryview: a bytes-like object is required, not '{atomName a}'"

/-- `readinto(a)`/`readinto1(a)` with an object other than a `bytearray`. A writer runs
`BufferedIOBase._readinto` (_pyio.py:727-740): `memoryview(a)` (`TypeError` for non-bytes), then
`self.read(len)`/`self.read1(len)`, `BufferedIOBase`'s `_unsupported`. A reader or random runs
`BufferedRandom`'s `self.flush()` first (:1465-1467, :1477-1479), then `_readinto`
(:1175-1221): the closed check, `memoryview(a)` (`TypeError` for non-bytes), `0` for an empty
`bytes`; for a non-empty (read-only) `bytes`, under the lock, unread bytes make the first
`buf[written:written+avail] = ...` raise `TypeError('cannot modify read-only memory')` with
nothing consumed; with none and `len(buf) <= buffer_size`, `_peek_unlocked(1)` fills the read
buffer and the next pass raises the same, or answers 0 at EOF. With `len(buf) > buffer_size`
the raw's `readinto` gets the read-only view: only the harness raw's unscripted answer, whose
`b[:k] = d` raises the same `TypeError` after its call is logged, is modelled (the difftest
compares this case only for `io`). -/
def readintoObj (a : Atom) (one : Bool) : PM Val := do
  let s ← get
  if s.kind = 1 then
    match a with
    | .bytes _ => thr (unsupportedOp (if one then "BufferedWriter.read1() not supported"
        else "BufferedWriter.read() not supported"))
    | _ => thr (memoryviewErr a)
  flushIfRandom
  checkClosed "readinto of closed file"
  match a with
  | .bytes [] => pure (.int 0)
  | .bytes b =>
    withLock false do
      let s ← get
      if tail s ≠ [] then thr (.typeError "cannot modify read-only memory")
      if b.length > s.size then
        let _ ← onRaw "readinto" (.readinto b.length) (fun r => (r, ()))
        thr (.typeError "cannot modify read-only memory")
      let r ← peekUnlocked 1
      if r = [] then pure (.int 0) else thr (.typeError "cannot modify read-only memory")
  | _ => thr (memoryviewErr a)

/-- `nreadahead()` with `peek`, _pyio.py:525-532, with `len` bytes already in `res`. -/
def nreadahead (size : Int) (len : Nat) (ra : List Nat) : Nat :=
  if ra = [] then 1
  else
    let m := match findIdx? ra 10 with
      | some i => i + 1
      | none => ra.length
    if size ≥ 0 then min m (size - len).toNat else m

/-- `self.peek(1)` then `self.read(n)` in the loop of `IOBase.readline`,
_pyio.py:525-532, :546-553. -/
def readlineLoop (size : Int) : Nat → List Nat → PM (List Nat)
  | 0, _ => thr .modelFuel
  | fuel + 1, res => do
    if size < 0 ∨ (res.length : Int) < size then
      let r ← peek 1
      let ra := r.bytesOf
      let n : Nat := nreadahead size res.length ra
      let b ← read (some n)
      let b := b.bytesOf
      if b = [] then pure res else
      let res := res ++ b
      if res.getLast? = some 10 then pure res else readlineLoop size fuel res
    else pure res

def readlineRaw (size : Option Int) : PM (List Nat) := do
  let s ← get
  readlineLoop (size.getD (-1)) (fuelOf s + (tail s).length) []

/-- `self.raw.tell()`, with `pos < 0` checked by the caller. -/
def rawTellPlain : PM IRes := do
  let r ← onRaw "tell" .tell Raw.tell
  ofPy r

/-- `_BufferedIOMixin.tell`, _pyio.py:785-789. -/
def mixTell : PM Int := do
  let r ← rawTellPlain
  match r with
  | .wrong => thr (strLtErr "<")
  | .int n => if n < 0 then thr (osError "tell() returned an invalid position") else pure n

def rawSeekRaw (p w : Int) : PM IRes := do
  let r ← onRaw "seek" (.seek p w) (fun r => r.seek p w)
  ofPy r

/-- `_BufferedIOMixin.seek`, _pyio.py:779-783. -/
def mixSeek (p w : Int) : PM Int := do
  let r ← rawSeekRaw p w
  match r with
  | .wrong => thr (strLtErr "<")
  | .int n => if n < 0 then thr (osError "seek() returned an invalid position") else pure n

/-- `valid_seek_flags`, _pyio.py:21-24 on Linux: `{0, 1, 2, SEEK_HOLE, SEEK_DATA}`. -/
def validWhence (w : Int) : Bool := w == 0 || w == 1 || w == 2 || w == 3 || w == 4

/-- `BufferedReader.tell`, _pyio.py:1223-1225. -/
def tellR : PM Val := do
  let t ← mixTell
  let s ← get
  pure (.int (max (t - s.readBuf.length + s.readPos) 0))

/-- `BufferedWriter.tell`, _pyio.py:1317-1318. -/
def tellW : PM Val := do
  let t ← mixTell
  let s ← get
  pure (.int (t + s.writeBuf.length))

/-- `tell`: :1223-1225, :1317-1318, `BufferedRandom.tell` :1447-1451. -/
def tell : PM Val := do
  let s ← get
  if s.kind = 0 then tellR else if s.kind = 1 then tellW
  else if s.writeBuf ≠ [] then tellW else tellR

/-- `seek`: `BufferedReader.seek` (:1227-1236), `BufferedWriter.seek`
(:1320-1325), `BufferedRandom.seek` (:1430-1445). -/
def seek (p w : Int) : PM Val := do
  if !validWhence w then thr (.valueError "invalid whence value")
  let s ← get
  if s.kind = 0 then
    checkClosed "seek of closed file"
    withLock false do
      let s ← get
      let p := if w = 1 then p - (tail s).length else p
      let r ← mixSeek p w
      resetRead
      pure (.int r)
  else if s.kind = 1 then
    withLock true do
      let s ← get
      flushUnlocked (fuelOf s)
      let r ← mixSeek p w
      pure (.int r)
  else
    let _ ← flush
    let s ← get
    if s.readBuf ≠ [] then
      withLock false do
        let s ← get
        let _ ← rawSeekRaw ((s.readPos : Int) - s.readBuf.length) 1
    let r ← rawSeekRaw p w
    withLock false resetRead
    match r with
    | .wrong => thr (strLtErr "<")
    | .int r =>
      if r < 0 then thr (osError "seek() returned invalid position")
      pure (.int r)

def rawTruncate (p : Option Int) : PM Val := do
  let r ← onRaw "truncate" (.truncate p) (fun r => r.truncate p)
  let v ← ofPy r
  pure (.int v)

/-- `BufferedWriter.truncate`, _pyio.py:1289-1294. -/
def truncateW (p : Option Int) : PM Val :=
  withLock true do
    let s ← get
    flushUnlocked (fuelOf s)
    match p with
    | some v => rawTruncate (some v)
    | none =>
      let t ← rawTellPlain
      match t with
      | .int t => rawTruncate (some t)
      -- `self.raw.truncate('x')`: the harness raw logs a `str` as `None`, then its
      -- `n < 0` raises
      | .wrong => do
        let r ← onRaw "truncate" (.truncate none) (fun r =>
          (r, (.error (if r.closed then rawClosedErr else strLtErr "<") : Py Unit)))
        ofPy r
        pure .none

/-- `self.writable()` of a reader: IOBase's `False` (:451-456) or its class's override
(`BufP.wsub`). -/
def selfWritable : PM QAns := do
  let s ← get
  match s.wsub with
  | none => pure (.bool false)
  | some .ok => pure (.bool true)
  | some (.int v) => pure (.int v)
  | some (.raise c m) => thr (.named c m)

/-- `_BufferedIOMixin.truncate`, _pyio.py:791-804: what a reader (or a subclass of it)
runs. -/
def mixTruncate (p : Option Int) : PM Val := do
  -- `self._checkClosed()` (:792, :473-478)
  checkClosed "I/O operation on closed file."
  -- `self._checkWritable()` (:793, :458-463): `if not self.writable()`
  let w ← selfWritable
  if !w.truthy then thr (unsupportedOp "File or stream is not writable.")
  -- `self.flush()` (:798): the mixin's, :808-811
  let _ ← flush
  -- `if pos is None: pos = self.tell()` (:800-801)
  match p with
  | some v => rawTruncate (some v)
  | none =>
    let t ← tell
    match t with
    | .int v => rawTruncate (some v)
    | _ => rawTruncate none

/-- `truncate`: mixin (:791-804, a reader here), `BufferedWriter.truncate`
(:1289-1294), `BufferedRandom.truncate` (:1453-1457). -/
def truncate (p : Option Int) : PM Val := do
  let s ← get
  if s.kind = 0 then mixTruncate p
  else if s.kind = 2 ∧ p.isNone then
    let t ← tell
    match t with
    | .int v => truncateW (some v)
    | _ => truncateW p
  else truncateW p

def rawClose : PM Unit := do
  let r ← onRaw "close" .close Raw.close
  ofPy r

/-- `close`: mixin (:813-819), `BufferedWriter.close` (:1327-1340). -/
def close : PM Val := do
  let s ← get
  if s.kind = 0 then
    if s.detached then pure .none else
    let c ← closed
    if c then pure .none else
    let fl ← attempt flush
    let c ← attempt rawClose
    match c, fl with
    | .error e, _ => thr e
    | .ok (), .error e => thr e
    | .ok (), .ok _ => pure .none
  else
    let stop ← withLock true do
      let s ← get
      if s.detached then pure true else closed
    if stop then pure .none else
    let fl ← attempt flush
    let c ← attempt (withLock true rawClose)
    match c, fl with
    | .error e, _ => thr e
    | .ok (), .error e => thr e
    | .ok (), .ok _ => pure .none

/-- `BufferedWriter.write`, _pyio.py:1261-1287 (under the write lock). -/
def writeW (b : List Nat) : PM Val :=
  withLock true do
    let c ← closed
    if c then thr (.valueError "write to closed file")
    let s ← get
    if s.writeBuf.length > s.size then flushUnlocked (fuelOf s)
    mod fun s => { s with writeBuf := s.writeBuf ++ b }
    let s ← get
    let written : Int := b.length
    if s.writeBuf.length > s.size then
      let r ← attempt (flushUnlocked (fuelOf s))
      match r with
      | .ok () => pure (.int written)
      | .error e =>
        -- `except BlockingIOError as e:` (:1279) is `isinstance`: what reaches it is
        -- `blockingNone`, or what the raw's `closed` raised inside the flush (:1301),
        -- of any class, a user subclass of `BlockingIOError` included (`raw.write`'s
        -- own are `RuntimeError` by now, :1306-1308)
        let s ← get
        if excIsInst s.raw.excMro e "BlockingIOError" then
          let s ← get
          -- the `except` only cuts back while still over size; otherwise it falls through
          if s.writeBuf.length > s.size then
            let overage : Int := (s.writeBuf.length : Int) - s.size
            mod fun s => { s with writeBuf := s.writeBuf.take s.size }
            thr (blockingIO (excErrno e) (excStrerror e) (written - overage))
          else pure (.int written)
        else thr e
    else pure (.int written)

/-- `write(b)` of a writer or `BufferedRandom`, with `b` bytes-like (`some`) or a `str`
(`none`): `BufferedRandom.write` (:1481-1487) first undoes read-ahead under the read
lock, then `BufferedWriter.write` (:1261-1287) refuses a `str` (:1262-1263) before its
lock. -/
def writeArg (b : Option (List Nat)) : PM Val := do
  let s ← get
  if s.kind = 2 ∧ s.readBuf ≠ [] then
    withLock false do
      let s ← get
      let _ ← rawSeekRaw ((s.readPos : Int) - s.readBuf.length) 1
      resetRead
  match b with
  | none => thr (.typeError "can't write str to binary stream")
  | some b => writeW b

/-- `write(b)` with `b` bytes-like. -/
def write (b : List Nat) : PM Val := writeArg (some b)

/-- `_BufferedIOMixin.detach`, _pyio.py:821-827. It returns `self._raw` as it is after
the flush: the raw object (`.bool true`, the harness's `is raw` test), or `None` when
the flush re-entered `detach`. -/
def detach : PM Val := do
  let s ← get
  -- `if self.raw is None` (:822)
  if s.detached then thr (.valueError "raw stream already detached")
  -- `self.flush()` (:824)
  let _ ← flush
  -- `raw = self._raw; self._raw = None; return raw` (:825-827)
  let s ← get
  let r : Val := if s.detached then .none else .bool true
  mod fun s => { s with detached := true }
  pure r

/-- The constructors, _pyio.py:1049-1060, :1247-1256, :1425-1428, on the object as it
is: `__init__` may run again on one in use. -/
def init (kind : Nat) (size : Int) : PM Unit := do
  -- `raw._checkSeekable()`, _pyio.py:1426 and :430-435: `if not self.seekable()`
  if kind = 2 then
    let a ← inquiryObj .seekable Raw.canSeek
    if !a.truthy then thr (unsupportedOp "File or stream is not seekable.")
  if kind = 0 ∨ kind = 2 then
    let a ← inquiryObj .readable Raw.canRead
    if !a.truthy then thr (osError "\"raw\" argument must be readable.")
    mod fun s => { s with detached := false }
    if size ≤ 0 then thr (.valueError "invalid buffer size")
    -- :1058-1060: a new read buffer and a new `_read_lock`
    mod fun s => { s with size := size.toNat, readBuf := [], readPos := 0, rl := false }
  if kind = 1 ∨ kind = 2 then
    let a ← inquiryObj .writable Raw.canWrite
    if !a.truthy then thr (osError "\"raw\" argument must be writable.")
    mod fun s => { s with detached := false }
    if size ≤ 0 then thr (.valueError "invalid buffer size")
    -- :1254-1256: a new write buffer and a new `_write_lock`
    mod fun s => { s with size := size.toNat, writeBuf := [], wl := false }

end BP2

end PyLean.PyIO

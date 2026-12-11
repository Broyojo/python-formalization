import PyLean.Pickle.DecPy

/-!
`_Unframer` and opcode handlers of `_Unpickler` (`Lib/pickle.py`, 3.15.2) over a
user file and user callbacks.

`DecPy.lean` runs the unpickler on an `io.BytesIO`, which never raises and never
returns a short read before the end. Here the file is any object whose `read(n)` and
`readline()` answer from the calls made so far (`File`): each call is logged with its
argument, and may raise any exception or return any bytes, shorter or longer than asked.
Callbacks (`persistent_load`, `func(*args)`, `cls.__new__`, `list.append`) are arbitrary
actions on the whole unpickler state: they may raise, and they may re-enter the unpickler
(call `self.load_mark()`, pop its stack, write its memo, read its file).

The state keeps every list the unpickler uses as a stack as an object with an identity
(`US.lists`): `self.stack` names one (`sid`), `self.metastack` lists the others by id, and
`self.append` is a separate attribute, the bound `append` of the list with id `aid`. They
are read exactly where the source reads them: `load()` binds `self.append =
self.stack.append` (:1334), `load_mark` and `pop_mark` rebind both (:1351-1355,
:1878-1882), and a callback may assign either one alone (`self.stack = []`,
`self.append = other.append`). Handlers that look up `self.append` or bind
`stack = self.stack` before a callback write to that list even when the callback has moved
the attribute elsewhere (`pushTo`, `setTopOf`).

Scope (stated, not proven): the file returns `bytes` (the documented interface,
`Lib/pickle.py:1283-1286`) and does not itself re-enter the unpickler; exceptions are
compared by class and message (no `__context__`, `__cause__` or traceback); values that
callbacks make are opaque objects by identity (`UV.obj`); `self.stack`, `self.metastack`'s
items and the object `self.append` is bound to are lists (a callback assigning a non-list,
or `self.append` to a non-`list.append` callable, is out of scope).
-/

namespace PyLean.Pickle.U

open PyLean PyLean.Pickle

/-- A call the unpickler makes on its file. -/
inductive FCall where
  | read (n : Nat)
  | readline
  deriving Repr, DecidableEq

/-- Values on the stacks and in the memo. -/
inductive UV where
  /-- An object a callback made or the test put there, by identity. -/
  | obj (n : Nat)
  /-- A `bytes` object. -/
  | bytes (b : Bytes)
  /-- A new `bytearray` with identity `n`. -/
  | bytearray (n : Nat) (b : Bytes)
  /-- A `float`, by its binary64 bits. -/
  | float (bits : Nat)
  /-- A `str`, by code points. -/
  | str (s : List Nat)
  /-- A stack list (`pop_mark`'s result) by identity. -/
  | list (n : Nat)
  /-- A tuple of values (the test also logs a list argument as the items it held then). -/
  | tup (vs : List UV)
  deriving Repr, Inhabited

/-- The unpickler while `load()` runs (`Lib/pickle.py:1320-1348`). -/
structure US where
  /-- Every call made on the file, oldest first. -/
  log : List FCall := []
  /-- `self._unframer.current_frame`: the frame's bytes and the `BytesIO` position. -/
  frame : Option (Bytes × Nat) := none
  /-- The `bytearray` handed to `_Unframer.readinto`. -/
  buf : Bytes := []
  /-- The list objects used as stacks, by id; contents top first (the reverse of
  Python's order). -/
  lists : List (Nat × List UV) := [(0, [])]
  /-- The id of the list `self.stack` names. -/
  sid : Nat := 0
  /-- `self.metastack`, top first, by id. -/
  metastack : List Nat := []
  /-- `self.memo`, in insertion order. -/
  memo : List (Int × UV) := []
  /-- Next fresh object id. -/
  fresh : Nat := 1
  /-- What the test's callbacks record (name and arguments); no handler touches it. -/
  cblog : List (String × List UV) := []
  /-- The id of the list whose bound `append` is `self.append`. -/
  aid : Nat := 0
  /-- `self.proto`. -/
  proto : Nat := 0
  /-- `sys.modules`, by name (code points). -/
  mods : List (List Nat × UV) := []
  /-- `pickle._extension_cache` (a module global). -/
  extCache : List (Int × UV) := []
  /-- `copyreg._inverted_registry`: code to `(module, name)`. -/
  invReg : List (Int × (List Nat × List Nat)) := []
  /-- `self.fix_imports` (scope: a `bool`, as `__init__` stores it from the documented
  argument). -/
  fix : Bool := true

abbrev UM := EStateM PyExc US

/-- The file: what `read(n)` and `readline()` answer, given the calls made before. -/
structure File where
  read : List FCall → Nat → Py Bytes
  readline : List FCall → Py Bytes

def liftPy {α : Type} : Py α → UM α
  | .ok a => pure a
  | .error e => throw e

/-- `self._file_read(n)`: logged, then answered. -/
def fileRead (F : File) (n : Nat) : UM Bytes := fun s =>
  let s' := { s with log := s.log ++ [.read n] }
  match F.read s.log n with
  | .ok b => .ok b s'
  | .error e => .error e s'

/-- `self._file_readline()`. -/
def fileReadline (F : File) : UM Bytes := fun s =>
  let s' := { s with log := s.log ++ [.readline] }
  match F.readline s.log with
  | .ok b => .ok b s'
  | .error e => .error e s'

/-! ## `_Unframer` (`Lib/pickle.py:260-326`) -/

/-- `_Unframer.__init__` (:262-265): the file's bound methods are the `File` itself; no
frame. -/
def unframerInit (s : US) : US := { s with frame := none }

/-- `BytesIO.readline()` on the rest of a frame: up to and including the first newline. -/
def lineOf : Bytes → Bytes
  | [] => []
  | c :: r => if c = nl then [c] else c :: lineOf r

/-- The `while` of `_chunked_file_read` (:313-316, reading with `self.file_read`) and of
`load_bytearray8` (:1527-1530, reading with `self.read`; `b += ...` grows the bytearray in
place): the two loops are the same text but for the read. Fuel `size`: each round adds at
least one byte to `cursize`. -/
def growLoop (rd : Nat → UM Bytes) : Nat → Nat → Nat → Bytes → UM Bytes
  | 0, _, _, b => pure b
  | fuel + 1, size, cursize, b =>
    if cursize < size ∧ b.length = cursize then do
      let delta := min cursize (size - cursize)
      let d ← rd delta
      growLoop rd fuel size (cursize + delta) (b ++ d)
    else pure b

abbrev chunkLoop (F : File) := growLoop (fileRead F)

/-- `_Unframer._chunked_file_read(size)` (:310-317). -/
def chunkedFileRead (F : File) (size : Nat) : UM Bytes := do
  let cursize := min size minReadBufSize
  let b ← fileRead F cursize
  chunkLoop F size size cursize b

/-- `_Unframer.read(n)` (:284-295). The frame's `read` returns up to `n` bytes. -/
def uRead (F : File) (n : Nat) : UM Bytes := do
  let s ← get
  match s.frame with
  | some (f, fp) =>
    let data := (f.drop fp).take n
    set { s with frame := some (f, fp + data.length) }
    if data = [] ∧ n ≠ 0 then
      modify fun s => { s with frame := none }
      fileRead F n
    else if data.length < n then throw (unpicklingError "pickle exhausted before end of frame")
    else pure data
  | none => chunkedFileRead F n

/-- `_Unframer.readline()` (:297-308). -/
def uReadline (F : File) : UM Bytes := do
  let s ← get
  match s.frame with
  | some (f, fp) =>
    let data := lineOf (f.drop fp)
    set { s with frame := some (f, fp + data.length) }
    if data = [] then
      modify fun s => { s with frame := none }
      fileReadline F
    else if data.getLast? ≠ some nl then throw (unpicklingError "pickle exhausted before end of frame")
    else pure data
  | none => fileReadline F

/-- `_Unframer.readinto(buf)` (:267-282) on `US.buf`: `BytesIO.readinto` copies what is
left of the frame over the start of `buf`; `buf[:] = file_read(n)` replaces it. Returns
the int `readinto` returns. -/
def uReadinto (F : File) : UM Nat := do
  let s ← get
  let n := s.buf.length
  match s.frame with
  | some (f, fp) =>
    let data := (f.drop fp).take n
    set { s with frame := some (f, fp + data.length), buf := data ++ s.buf.drop data.length }
    if data.length = 0 ∧ n ≠ 0 then
      modify fun s => { s with frame := none }
      let d ← fileRead F n
      modify fun s => { s with buf := d }
      pure n
    else if data.length < n then throw (unpicklingError "pickle exhausted before end of frame")
    else pure data.length
  | none =>
    let d ← fileRead F n
    modify fun s => { s with buf := d }
    pure n

/-- `_Unframer.load_frame(frame_size)` (:319-326). The frame's `read()` consumes the rest of
it (the position moves to the end, or stays where it is past the end); a `BytesIO` is always true. -/
def uStartFrame (F : File) (size : Nat) : UM Unit := do
  let s ← get
  match s.frame with
  | some (f, fp) =>
    set { s with frame := some (f, fp + (f.drop fp).length) }
    if (f.drop fp) ≠ [] then throw (unpicklingError "beginning of a new frame before end of current frame")
    else pure ()
  | none => pure ()
  let data ← chunkedFileRead F size
  if data.length < size then throw (eofError "")
  else modify fun s => { s with frame := some (data, 0) }

/-! ## Stacks -/

/-- The contents (top first) of the list with id `i`. -/
def US.list (s : US) (i : Nat) : List UV := (s.lists.lookup i).getD []

def setList (i : Nat) (l : List UV) (ls : List (Nat × List UV)) : List (Nat × List UV) :=
  ls.map fun p => if p.1 = i then (i, l) else p

/-- `self.stack`'s contents. -/
def US.stack (s : US) : List UV := s.list s.sid

/-- `self.append(v)` with `self.append` bound to list `t`. -/
def pushTo (t : Nat) (v : UV) : UM Unit :=
  modify fun s => { s with lists := setList t (v :: s.list t) s.lists }

/-- `self.append(v)`: the attribute is looked up when the statement runs. -/
def push (v : UV) : UM Unit := do pushTo (← get).aid v

/-- `L.pop()` on list `t`. -/
def popFrom (t : Nat) : UM UV := do
  let s ← get
  match s.list t with
  | v :: r => set { s with lists := setList t r s.lists }; pure v
  | [] => throw (.indexError "pop from empty list")

/-- `L[-1]` on list `t`. -/
def topOf (t : Nat) : UM UV := do
  match (← get).list t with
  | v :: _ => pure v
  | [] => throw (.indexError "list index out of range")

/-- `L[-1] = v` on list `t`. -/
def setTopOf (t : Nat) (v : UV) : UM Unit := do
  let s ← get
  match s.list t with
  | _ :: r => set { s with lists := setList t (v :: r) s.lists }
  | [] => throw (.indexError "list assignment index out of range")

/-- `self.memo[i] = v`. -/
def memoSet (i : Int) (v : UV) (m : List (Int × UV)) : List (Int × UV) :=
  if m.any (·.1 == i) then m.map (fun p => if p.1 == i then (i, v) else p) else m ++ [(i, v)]

/-- `load_mark` (:1878-1882): `self.stack` goes on the metastack, a new empty list becomes
`self.stack`, and `self.append` is bound to it. -/
def uLoadMark : UM Unit := modify fun s =>
  { s with metastack := s.sid :: s.metastack, lists := (s.fresh, []) :: s.lists, sid := s.fresh,
           aid := s.fresh, fresh := s.fresh + 1 }

/-- `pop_mark` (:1351-1355): `items = self.stack`, `self.stack = self.metastack.pop()`
(`IndexError` with nothing changed on an empty metastack), `self.append` bound to the new
`self.stack`; returns the old `self.stack` list (by id). -/
def uPopMark : UM Nat := do
  let s ← get
  match s.metastack with
  | m :: r => set { s with sid := m, aid := m, metastack := r }; pure s.sid
  | [] => throw (.indexError "pop from empty list")

/-! ## Read helpers -/

/-- `self.read(1)[0]`. -/
def uRead1 (F : File) : UM Nat := do
  match ← uRead F 1 with
  | b :: _ => pure b.toNat
  | [] => throw (.indexError "index out of range")

/-- `struct.unpack(fmt, self.read(k))` for a `k`-byte format: the bytes, checked for length. -/
def uUnpack (F : File) (k : Nat) : UM Bytes := do
  let d ← uRead F k
  if d.length = k then pure d
  else throw (structError s!"unpack requires a buffer of {k} bytes")

/-- Big-endian value of bytes (`'>d'` reads the bits big-endian). -/
def beNat (b : Bytes) : Nat := leNat b.reverse

/-! ## Opcode handlers -/

/-- `_Unpickler.load_frame` (:1369-1373). -/
def uLoadFrame (F : File) : UM Unit := do
  let size := leNat (← uUnpack F 8)
  if size > ssizeMaxN then throw (.valueError s!"frame size > sys.maxsize: {size}")
  else uStartFrame F size

/-- `load_binbytes` (:1483-1488). -/
def uLoadBinbytes (F : File) : UM Unit := do
  let n := leNat (← uUnpack F 4)
  if n > ssizeMaxN then throw (unpicklingError s!"BINBYTES exceeds system's maximum size of {ssizeMaxN} bytes")
  else push (.bytes (← uRead F n))

/-- `load_short_binbytes` (:1558-1560). -/
def uLoadShortBinbytes (F : File) : UM Unit := do
  let n ← uRead1 F
  push (.bytes (← uRead F n))

/-- `load_binbytes8` (:1511-1516). -/
def uLoadBinbytes8 (F : File) : UM Unit := do
  let n := leNat (← uUnpack F 8)
  if n > ssizeMaxN then throw (unpicklingError s!"BINBYTES8 exceeds system's maximum size of {ssizeMaxN} bytes")
  else push (.bytes (← uRead F n))

/-- `load_bytearray8` (:1519-1531). `bytearray(cursize)` is a new object (`fresh`). -/
def uLoadBytearray8 (F : File) : UM Unit := do
  let size := leNat (← uUnpack F 8)
  if size > ssizeMaxN then
    throw (unpicklingError s!"BYTEARRAY8 exceeds system's maximum size of {ssizeMaxN} bytes")
  else
    let cursize := min size minReadBufSize
    let s ← get
    let id := s.fresh
    set { s with fresh := s.fresh + 1, buf := List.replicate cursize 0 }
    let r ← uReadinto F
    let b := (← get).buf
    let b ← if r = cursize then growLoop (uRead F) size size cursize b else pure b
    push (.bytearray id b)

/-- `load_binfloat` (:1451-1452): `unpack('>d', self.read(8))[0]`. -/
def uLoadBinfloat (F : File) : UM Unit := do
  let d ← uUnpack F 8
  push (.float (beNat d))

/-- `load_get` (:1750-1756). -/
def uLoadGet (F : File) : UM Unit := do
  let i ← liftPy (pyIntOfBytes (← uReadline F).dropLast)
  match (← get).memo.lookup i with
  | some v => push v
  | none => throw (unpicklingError s!"Memo value not found at index {i}")

/-- `load_put` (:1777-1781): `self.stack[-1]` is read before the store. -/
def uLoadPut (F : File) : UM Unit := do
  let i ← liftPy (pyIntOfBytes (← uReadline F).dropLast)
  if i < 0 then throw (.valueError "negative PUT argument")
  else
    let v ← topOf (← get).sid
    modify fun s => { s with memo := memoSet i v s.memo }

/-- `load_binput` (:1784-1788); `i < 0` cannot hold for a byte. -/
def uLoadBinput (F : File) : UM Unit := do
  let i ← uRead1 F
  if (i : Int) < 0 then throw (.valueError "negative BINPUT argument")
  else
    let v ← topOf (← get).sid
    modify fun s => { s with memo := memoSet i v s.memo }

/-- `load_long_binput` (:1791-1795); `i > maxsize` cannot hold for 4 bytes. -/
def uLoadLongBinput (F : File) : UM Unit := do
  let i := leNat (← uUnpack F 4)
  if i > ssizeMaxN then throw (.valueError "negative LONG_BINPUT argument")
  else
    let v ← topOf (← get).sid
    modify fun s => { s with memo := memoSet i v s.memo }

/-- `self.persistent_load`: a user override (any action), or the default method
(:1357-1358). -/
def uPersistentLoad (pl : Option (UV → UM UV)) (pid : UV) : UM UV :=
  match pl with
  | some f => f pid
  | none => throw (unpicklingError "unsupported persistent id encountered")

/-- `load_persid` (:1376-1382). `isUDE e` is `isinstance(e, UnicodeDecodeError)` for an
exception the file's `readline` raised. -/
def uLoadPersid (F : File) (isUDE : PyExc → Bool) (pl : Option (UV → UM UV)) : UM Unit := do
  let line ← tryCatch (uReadline F)
    (fun e => if isUDE e then throw (unpicklingError "persistent IDs in protocol 0 must be ASCII strings")
              else throw e)
  let pid ← match decodeAscii line.dropLast with
    | .ok p => pure p
    | .error _ => throw (unpicklingError "persistent IDs in protocol 0 must be ASCII strings")
  let t := (← get).aid
  let v ← uPersistentLoad pl (.str pid)
  pushTo t v

/-- `load_binpersid` (:1385-1387). -/
def uLoadBinpersid (pl : Option (UV → UM UV)) : UM Unit := do
  let pid ← popFrom (← get).sid
  let t := (← get).aid
  let v ← uPersistentLoad pl pid
  pushTo t v

/-- `load_stop` (:1884-1886) with `_Stop.__init__` (:96-97): the value `_Stop` carries. -/
def uLoadStop : UM UV := do popFrom (← get).sid

/-- `load_reduce` (:1728-1732): `stack = self.stack` is bound first; `call func args` is
`func(*args)`. -/
def uLoadReduce (call : UV → UV → UM UV) : UM Unit := do
  let t := (← get).sid
  let args ← popFrom t
  let func ← topOf t
  let v ← call func args
  setTopOf t v

/-- `load_newobj` (:1649-1653); `nw cls args none` is `cls.__new__(cls, *args)`. `self.append`
is looked up after the call, in a separate statement. -/
def uLoadNewobj (nw : UV → UV → Option UV → UM UV) : UM Unit := do
  let args ← popFrom (← get).sid
  let cls ← popFrom (← get).sid
  let v ← nw cls args none
  push v

/-- `load_newobj_ex` (:1656-1661); `nw cls args (some kwargs)` is
`cls.__new__(cls, *args, **kwargs)`. -/
def uLoadNewobjEx (nw : UV → UV → Option UV → UM UV) : UM Unit := do
  let kwargs ← popFrom (← get).sid
  let args ← popFrom (← get).sid
  let cls ← popFrom (← get).sid
  let v ← nw cls args (some kwargs)
  push v

/-- `load_append` (:1803-1807); `app lst value` is `lst.append(value)` (attribute lookup and
call). -/
def uLoadAppend (app : UV → UV → UM UV) : UM Unit := do
  let t := (← get).sid
  let value ← popFrom t
  let lst ← topOf t
  discard (app lst value)

end PyLean.Pickle.U

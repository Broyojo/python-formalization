import PyLean.Pickle.CW.UMemo

/-!
Modules/_pickle.c, CPython 3.15.2: how the C unpickler reads. The input is a buffer that it holds, from `loads()` or from the last answer of the file, with places in it (`next_read_idx`, `prefetched_idx`, `input_len`, `frame_end`). The methods of the file are user code: each may raise, change what a program can change in the unpickler (`UPub`) and the state of the world, and its answer is an object. Objects are numbers.

A place is a number of bytes from the start of the buffer; `frame_end == -1` is `none`. The asserts of the source are not checked, as in a release build.
-/

namespace PyLean.Pickle.CU
open PyLean PyLean.Pickle.CW

/-- What user code can change while the unpickler runs: the memo, by its setter and its proxy, and an assigned `persistent_load` -/
structure UPub where
  memo : UM.Memo
  persAttr : Option Nat
/-- `UnpicklerObject`, :654-703. The top of the stack and of the marks is the head of the list. `held` is the object whose buffer `self->buffer` is; `line` is `input_line`, with its last NUL. -/
structure U where
  pub : UPub
  held : Option Nat
  inLen : Nat
  next : Nat
  pre : Nat
  frame : Option Nat
  saved : Nat
  line : Bytes
  read : Option Nat
  readinto : Option Nat
  readline : Option Nat
  peek : Option Nat
  buffers : Option Nat
  encoding : Option String
  errors : Option String
  stack : List Nat
  markSet : Bool
  fence : Nat
  marks : List Nat
  proto : Nat
  fix : Bool
  running : Bool
  persLoad : Option Nat
/-- User code: an answer or an exception, and the state after it -/
abbrev QU (ω α : Type) := UPub → ω → Except Exc α × UPub × ω
abbrev RU (ω α : Type) := Except Exc α × U × ω
/-- A C function of the unpickler -/
abbrev M (ω α : Type) := U → ω → RU ω α
/-- The outside: buffers and the methods of the file -/
structure IO (ω : Type) where
  /-- The bytes in the buffer of an object, as they are at that moment -/
  bytesOf : Nat → ω → Bytes
  /-- `PyBytes_Check` -/
  isBytes : Nat → Bool
  /-- `PyObject_GetBuffer(o, PyBUF_CONTIG_RO)`: the length -/
  getBuf : Nat → QU ω Nat
  /-- `PyBuffer_Release`; it cannot raise. -/
  release : Nat → UPub → ω → UPub × ω
  read : Nat → Nat → QU ω Nat
  readline : Nat → QU ω Nat
  peek : Nat → Nat → QU ω Nat
  /-- `readinto` with a memoryview of so many bytes: what is in them after the call, and the answer -/
  readinto : Nat → Nat → QU ω (Bytes × Nat)
  /-- `PyLong_AsSsize_t` -/
  asSsize : Nat → Except Exc Int
  /-- `%R` of the type of an object -/
  typeRepr : Nat → QU ω String
  newBytes : Bytes → ω → Nat × ω
  newByteArray : Bytes → ω → Nat × ω
  /-- `PyErr_ExceptionMatches(PyExc_NotImplementedError)` -/
  notImplemented : Exc → Bool

def unp (m : String) : Exc := .py (.named "UnpicklingError" m)
def maxS : Nat := 2 ^ 63 - 1
variable {ω : Type}
def failU {α : Type} (e : Exc) : M ω α := fun u s => (.error e, u, s)
/-- `bad_readline`, :1260-1265 -/
def badReadline {α : Type} : M ω α := failU (unp "pickle data was truncated")
/-- `_Unpickler_SetStringInput`, :1245-1258 -/
def setStringInput (E : IO ω) (o : Nat) : M ω Nat := fun u s =>
  let r := match u.held with | some h => E.release h u.pub s | none => (u.pub, s)
  match E.getBuf o r.1 r.2 with
  | (.error e, p, s) => (.error e, { u with pub := p, held := none }, s)
  | (.ok n, p, s) => (.ok n, { u with pub := p, held := some o, inLen := n, next := 0, pre := n, frame := none }, s)
/-- `_Unpickler_EndFrame`, :1268-1275 -/
def endFrame (u : U) : U := { u with inLen := u.saved, frame := none }
/-- `_Unpickler_LeaveFrame`, :1279-1289 -/
def leaveFrame (straddle : Bool) : M ω Unit := fun u s =>
  if straddle then (.error (unp "pickle exhausted before end of frame"), u, s) else (.ok (), endFrame u, s)
/-- `_Unpickler_SkipConsumed`, :1292-1311 -/
def skipConsumed (E : IO ω) : M ω Unit := fun u s =>
  if u.next ≤ u.pre then (.ok (), u, s)
  else match u.read with
    | none => (.error stuck, u, s)
    | some r => match E.read r (u.next - u.pre) u.pub s with
      | (.error e, p, s) => (.error e, { u with pub := p }, s)
      | (.ok _, p, s) => (.ok (), { u with pub := p, pre := u.next }, s)
/-- `_Unpickler_ReadIntoFromFile`, :1316-1371: the bytes that `buf` has after it -/
def readIntoFromFile (E : IO ω) (n : Nat) : M ω Bytes := fun u s => match u.readinto with
  | none => match u.read with
    | none => (.error stuck, u, s)
    | some r => match E.read r n u.pub s with
      | (.error e, p, s) => (.error e, { u with pub := p }, s)
      | (.ok o, p, s) =>
        let u := { u with pub := p }
        if E.isBytes o = false then match E.typeRepr o p s with
          | (.error e, p, s) => (.error e, { u with pub := p }, s)
          | (.ok t, p, s) => (.error (.py (.valueError ("read() returned non-bytes object (" ++ t ++ ")"))), { u with pub := p }, s)
        else if (E.bytesOf o s).length < n then badReadline u s
        else (.ok ((E.bytesOf o s).take n), u, s)
  | some f => match E.readinto f n u.pub s with
    | (.error e, p, s) => (.error e, { u with pub := p }, s)
    | (.ok (b, a), p, s) =>
      let u := { u with pub := p }
      match E.asSsize a with
      | .error e => (.error e, u, s)
      | .ok i =>
        if i < 0 then (.error (.py (.valueError "readinto() returned negative size")), u, s)
        else if i < n then badReadline u s
        else (.ok b, u, s)
def prefetch : Nat := 8192 * 16
def minRead : Nat := 2 ^ 20
/-- The loop that doubles the bytes, :1439-1452, and that of `load_counted_binbytes`: `cur` bytes are there. -/
def grow (into : Nat → M ω Bytes) (n : Nat) : Nat → Nat → Bytes → M ω Bytes
  | 0, _, _, u, s => (.error stuck, u, s)
  | f + 1, cur, d, u, s =>
    if cur < n then match into (min cur (n - cur)) u s with
      | (.error e, u, s) => (.error e, u, s)
      | (.ok b, u, s) => grow into n f (cur + min cur (n - cur)) (d ++ b) u s
    else (.ok d, u, s)
/-- `_PyBytes_Resize` of something else than bytes -/
def badCall : Exc := .py (.named "SystemError" "Objects/bytesobject.c:3424: bad argument to internal function")
/-- `_Unpickler_ReadFromFile` from :1433 on. The one outcome that is not modelled: more than 2**20 bytes are wanted, the first answer is shorter than 2**20, and each later piece is complete. -/
def readChunks (E : IO ω) (into : Nat → M ω Bytes) (setIn : Nat → M ω Nat) (n : Nat) : M ω Nat := fun u s => match u.read with
  | none => (.error stuck, u, s)
  | some r => match E.read r (min n minRead) u.pub s with
    | (.error e, p, s) => (.error e, { u with pub := p }, s)
    | (.ok o, p, s) =>
      let u := { u with pub := p }
      if n ≤ minRead then setIn o u s
      else if E.isBytes o = false then (.error badCall, u, s)
      else
        let short := decide ((E.bytesOf o s).length < minRead)
        match grow into n (n + 1) minRead ((E.bytesOf o s).take minRead) u s with
        | (.error e, u, s) => (.error e, u, s)
        | (.ok d, u, s) => if short then (.error stuck, u, s) else let x := E.newBytes d s; setIn x.1 u x.2
/-- `_Unpickler_ReadFromFile`, :1389-1460; `none` is `READ_WHOLE_LINE`. The functions that it calls are arguments. -/
def readFromFile (E : IO ω) (skip : M ω Unit) (into : Nat → M ω Bytes) (setIn : Nat → M ω Nat) (n : Option Nat) : M ω Nat := fun u s => match skip u s with
  | (.error e, u, s) => (.error e, u, s)
  | (.ok _, u, s) => match n with
    | none => match u.readline with
      | none => (.error stuck, u, s)
      | some l => match E.readline l u.pub s with
        | (.error e, p, s) => (.error e, { u with pub := p }, s)
        | (.ok o, p, s) => setIn o { u with pub := p } s
    | some n => match u.peek with
      | none => readChunks E into setIn n u s
      | some k =>
        if n < prefetch then match E.peek k prefetch u.pub s with
          | (.error e, p, s) => if E.notImplemented e then readChunks E into setIn n { u with pub := p, peek := none } s else (.error e, { u with pub := p }, s)
          | (.ok o, p, s) => match setIn o { u with pub := p } s with
            | (.error e, u, s) => (.error e, u, s)
            | (.ok m, u, s) =>
              let u := { u with pre := 0 }
              if n ≤ m then (.ok n, u, s) else readChunks E into setIn n u s
        else readChunks E into setIn n u s
/-- `n` bytes from the place `a` on. Without a buffer there is nothing to look at. -/
def look (E : IO ω) (a n : Nat) : M ω Bytes := fun u s => match u.held with
  | none => if n = 0 then (.ok [], u, s) else (.error stuck, u, s)
  | some h => (.ok (((E.bytesOf h s).drop a).take n), u, s)
/-- `n` bytes from the place where the reading is, and on by `n` -/
def advance (E : IO ω) (n : Nat) : M ω Bytes := fun u s => match look E u.next n u s with
  | (.error e, u, s) => (.error e, u, s)
  | (.ok b, u, s) => (.ok b, { u with next := u.next + n }, s)
/-- `_Unpickler_ReadImpl` from :1492 on -/
def readMore (E : IO ω) (fromFile : Option Nat → M ω Nat) (n : Nat) : M ω Bytes := fun u s =>
  if u.read = none then badReadline u s
  else match fromFile (some n) u s with
    | (.error e, u, s) => (.error e, u, s)
    | (.ok m, u, s) => if m < n then badReadline u s else match look E 0 n u s with
      | (.error e, u, s) => (.error e, u, s)
      | (.ok b, u, s) => (.ok b, { u with next := n }, s)
/-- `_Unpickler_ReadImpl`, :1463-1504 -/
def readImpl (E : IO ω) (fromFile : Option Nat → M ω Nat) (n : Nat) : M ω Bytes := fun u s =>
  if maxS < u.next + n then (.error (unp "read would overflow (invalid bytecode)"), u, s)
  else match u.frame with
    | some e => match leaveFrame (decide (u.next < e)) u s with
      | (.error e, u, s) => (.error e, u, s)
      | (.ok _, u, s) => if u.next + n ≤ u.inLen then advance E n u s else readMore E fromFile n u s
    | none => readMore E fromFile n u s
/-- The macro `_Unpickler_Read`, :1577-1582 -/
def readN (E : IO ω) (impl : Nat → M ω Bytes) (n : Nat) : M ω Bytes := fun u s => if u.next + n ≤ u.inLen then advance E n u s else impl n u s
/-- `_Unpickler_ReadInto` from :1551 on, when `d` is there and `n` bytes are missing -/
def intoFile (skip : M ω Unit) (into : Nat → M ω Bytes) (d : Bytes) (n : Nat) : M ω Bytes := fun u s =>
  if u.read = none then badReadline u s
  else match skip u s with
    | (.error e, u, s) => (.error e, u, s)
    | (.ok _, u, s) => match into n u s with
      | (.error e, u, s) => (.error e, u, s)
      | (.ok b, u, s) => (.ok (d ++ b), u, s)
/-- What is in the buffer goes first, :1521-1533 and :1541-1550; then `k` with what was taken. -/
def fromBuffer (E : IO ω) (d : Bytes) (n : Nat) (k : Bytes → Nat → M ω Bytes) : M ω Bytes := fun u s =>
  let have_ := u.inLen - u.next
  if 0 < have_ then match advance E (min have_ n) u s with
    | (.error e, u, s) => (.error e, u, s)
    | (.ok b, u, s) => if n - min have_ n = 0 then (.ok (d ++ b), u, s) else k (d ++ b) (n - min have_ n) u s
  else k d n u s
/-- `_Unpickler_ReadInto`, :1513-1562 -/
def readInto (E : IO ω) (skip : M ω Unit) (into : Nat → M ω Bytes) (n : Nat) : M ω Bytes := fun u s =>
  let taken := decide (0 < u.inLen - u.next)
  fromBuffer E [] n (fun d n u s => match u.frame with
    | some _ => match leaveFrame taken u s with
      | (.error e, u, s) => (.error e, u, s)
      | (.ok _, u, s) => fromBuffer E d n (intoFile skip into) u s
    | none => intoFile skip into d n u s) u s
/-- `_Unpickler_CopyLine`, :1584-1599: the length is the answer. -/
def copyLine (l : Bytes) : M ω Nat := fun u s => (.ok l.length, { u with line := l ++ [0] }, s)
/-- The search of :1611-1618: the line that begins at `next`, with its newline -/
def lineIn : Bytes → Option Bytes
  | [] => none
  | c :: l => if c = 0x0a then some [c] else (lineIn l).map (c :: ·)
/-- `_Unpickler_Readline` from :1628 on -/
def lineFromFile (E : IO ω) (fromFile : Option Nat → M ω Nat) : M ω Nat := fun u s =>
  if u.read = none then badReadline u s
  else match fromFile none u s with
    | (.error e, u, s) => (.error e, u, s)
    | (.ok m, u, s) => match look E 0 m u s with
      | (.error e, u, s) => (.error e, u, s)
      | (.ok b, u, s) => if b.getLast? = some 0x0a then copyLine b { u with next := m } s else badReadline u s
/-- One pass from `rescan:` on; `k` is what follows if there is no newline. -/
def scan (E : IO ω) (k : M ω Nat) : M ω Nat := fun u s => match look E u.next (u.inLen - u.next) u s with
  | (.error e, u, s) => (.error e, u, s)
  | (.ok b, u, s) => match lineIn b with
    | some l => copyLine l { u with next := u.next + l.length } s
    | none => k u s
/-- `_Unpickler_Readline`, :1605-1637. After the jump back there is no frame, so there is only one. -/
def readline (E : IO ω) (fromFile : Option Nat → M ω Nat) : M ω Nat := scan E fun u s => match u.frame with
  | some e => match leaveFrame (decide (u.next < e)) u s with
    | (.error e, u, s) => (.error e, u, s)
    | (.ok _, u, s) => scan E (lineFromFile E fromFile) u s
  | none => lineFromFile E fromFile u s

/-! ### The opcodes that read with a length -/
def le : Bytes → Nat
  | [] => 0
  | b :: l => b.toNat + 256 * le l
def push (o : Nat) : M ω Unit := fun u s => (.ok (), { u with stack := o :: u.stack }, s)
def overflow (what : String) : Exc := .py (.overflowError (what ++ " of 9223372036854775807 bytes"))
/-- The body of `load_counted_binbytes` and of `load_counted_bytearray` after the size -/
def loadSized (into : Nat → M ω Bytes) (new : Bytes → ω → Nat × ω) (size : Nat) : M ω Unit := fun u s => match into (min size minRead) u s with
  | (.error e, u, s) => (.error e, u, s)
  | (.ok b, u, s) => match grow into size (size + 1) (min size minRead) b u s with
    | (.error e, u, s) => (.error e, u, s)
    | (.ok d, u, s) => let x := new d s; push x.1 u x.2
/-- `load_counted_binbytes`, :5869-5912; `k` is 1, 4 or 8. -/
def loadBinBytes (E : IO ω) (read : Nat → M ω Bytes) (into : Nat → M ω Bytes) (k : Nat) : M ω Unit := fun u s => match read k u s with
  | (.error e, u, s) => (.error e, u, s)
  | (.ok b, u, s) => if maxS < le b then (.error (overflow "BINBYTES exceeds system's maximum size"), u, s) else loadSized into E.newBytes (le b) u s
/-- `load_counted_bytearray`, :5914-5958 -/
def loadByteArray (E : IO ω) (read : Nat → M ω Bytes) (into : Nat → M ω Bytes) : M ω Unit := fun u s => match read 8 u s with
  | (.error e, u, s) => (.error e, u, s)
  | (.ok b, u, s) => if maxS < le b then (.error (overflow "BYTEARRAY8 exceeds system's maximum size"), u, s) else loadSized into E.newByteArray (le b) u s
/-- `load_frame` from :7185 on -/
def openFrame (read : Nat → M ω Bytes) (size : Nat) : M ω Unit := fun u s =>
  if maxS < size then (.error (overflow "FRAME length exceeds system's maximum"), u, s)
  else match read size u s with
    | (.error e, u, s) => (.error e, u, s)
    | (.ok _, u, s) =>
      let u := { u with next := u.next - size }
      (.ok (), { u with frame := some (u.next + size), saved := u.inLen, inLen := u.next + size }, s)
/-- `load_frame`, :7164-7203 -/
def loadFrame (read : Nat → M ω Bytes) : M ω Unit := fun u s => match read 8 u s with
  | (.error e, u, s) => (.error e, u, s)
  | (.ok b, u, s) => match u.frame with
    | some e => if u.next < e then (.error (unp "beginning of a new frame before end of current frame"), u, s) else openFrame read (le b) (endFrame u) s
    | none => openFrame read (le b) u s

/-! ### A new unpickler -/
/-- `_Unpickler_New`, :1767-1824, with `Pdata_New` and `_Unpickler_NewMemo(32)` -/
def newU : U := {
  pub := ⟨⟨some (List.replicate 32 none), 32, 0, none⟩, none⟩, held := none, inLen := 0, next := 0, pre := 0, frame := none, saved := 0, line := []
  read := none, readinto := none, readline := none, peek := none, buffers := none, encoding := none, errors := none, stack := [], markSet := false, fence := 0, marks := []
  proto := 0, fix := false, running := false, persLoad := none }
def dropFile (u : U) : U := { u with read := none, readinto := none, readline := none, peek := none }
/-- `_Unpickler_SetInputStream`, :1828-1857; `opt` is `PyObject_GetOptionalAttr(file, ...)`. -/
def setInputStream (opt : String → QU ω (Option Nat)) : M ω Unit := fun u s => match opt "peek" u.pub s with
  | (.error e, p, s) => (.error e, dropFile { u with pub := p }, s)
  | (.ok k, p, s) => match opt "readinto" p s with
    | (.error e, p, s) => (.error e, dropFile { u with pub := p }, s)
    | (.ok i, p, s) => match opt "read" p s with
      | (.error e, p, s) => (.error e, dropFile { u with pub := p }, s)
      | (.ok r, p, s) => match opt "readline" p s with
        | (.error e, p, s) => (.error e, dropFile { u with pub := p }, s)
        | (.ok l, p, s) =>
          if l = none ∨ r = none then (.error (.py (.typeError "file must have 'read' and 'readline' attributes")), dropFile { u with pub := p }, s)
          else (.ok (), { u with pub := p, read := r, readinto := i, readline := l, peek := k }, s)
/-- `_Unpickler_SetInputEncoding`, :1861-1878; `none` is NULL. -/
def setInputEncoding (enc err : Option String) : M ω Unit := fun u s => (.ok (), { u with encoding := some (enc.getD "ASCII"), errors := some (err.getD "strict") }, s)
/-- `_Unpickler_SetBuffers`, :1882-1895; `iter` is `PyObject_GetIter`, `none` is NULL. -/
def setBuffers (noneObj : Nat) (iter : Nat → QU ω Nat) (b : Option Nat) : M ω Unit := fun u s => match b with
  | none => (.ok (), { u with buffers := none }, s)
  | some b => if b = noneObj then (.ok (), { u with buffers := none }, s) else match iter b u.pub s with
    | (.error e, p, s) => (.error e, { u with pub := p, buffers := none }, s)
    | (.ok i, p, s) => (.ok (), { u with pub := p, buffers := some i }, s)
end PyLean.Pickle.CU

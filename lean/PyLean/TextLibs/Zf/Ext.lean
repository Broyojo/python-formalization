import PyLean.TextLibs.Zf.Comp
import PyLean.TextLibs.Zf.Info

/-!
Lib/zipfile/__init__.py:901-1322, CPython 3.15.2: `_SharedFile`, `_Tellable` and `ZipExtFile`. A method is a program over the object with all its attributes and the outside. The file object, the lock and the
decompressors are outside; `crc` is `binascii.crc32`, a function of bytes and a number.
-/

set_option linter.deprecated false
namespace PyLean.TextLibs.Zf

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb
open PyLean.TextLibs.Wv (B le unle low self_ set_)

/-! ### `_SharedFile` (:901-941) -/

/-- The six attributes. An object of the outside is a number that stands for its identity: `_file` (none after `close`), `_close`, `_lock`, `_writing`, and `seekable`, the bound method of the file (none as long as it is not set). -/
structure Shared where
  file : Option Nat
  pos : Int
  close : Nat := 0
  lock : Nat := 0
  writing : Nat := 0
  seekable : Option Nat := none
  deriving DecidableEq
/-- `self._file is not None` -/
def Shared.open_ (s : Shared) : Bool := s.file.isSome
/-- What the methods of `_file`, `_lock`, `_writing` and `_close` do when they are called -/
structure ShW (U : Type) extends Fp U where
  enter : M U Unit
  exit : M U Unit
  writing : M U Bool
  onClose : M U Unit
def noFile (a : String) : PyExc := noAttr a
section
variable {U C : Type}
/-- `_SharedFile(file, pos, close, lock, writing)` (:902-908); `look f` is `f.seekable`, a step that gives an object or raises -/
def shInit (look : Nat → M U Nat) (file : Nat) (pos : Int) (close lock writing : Nat) : M (Shared × U) Unit := do
  set_ fun s => { s with file := some file }
  set_ fun s => { s with pos := pos }
  set_ fun s => { s with close := close }
  set_ fun s => { s with lock := lock }
  set_ fun s => { s with writing := writing }
  let m ← low (look file)
  set_ fun s => { s with seekable := some m }
def shTell : M (Shared × U) Int := do return (← self_).pos
def busySeek : PyExc := .valueError "Can't reposition in the ZIP file while there is an open writing handle on it. Close the writing handle before trying to read."
def busyRead : PyExc := .valueError "Can't read from the ZIP file while there is an open writing handle on it. Close the writing handle before trying to read."
/-- `self._file.<name>(...)`: AttributeError if `_file` is None -/
def onFile (name : String) (m : M U α) : M (Shared × U) α := do
  let s ← self_
  if s.open_ = true then low m else raise (noFile name)
/-- `with self._lock: body` -/
def locked (W : ShW U) (body : M (C × U) α) : M (C × U) α := do
  low W.enter
  finallyX body (low W.exit)
def shKeep (W : ShW U) : M (Shared × U) Unit := do
  let p ← onFile "tell" W.tell
  set_ fun s => { s with pos := p }
def shSeek (W : ShW U) (offset : Int) (whence : Int) : M (Shared × U) Int := locked W do
  if (← low W.writing) = true then raise busySeek
  let s ← self_
  if whence = 1 then onFile "seek" (W.seek (s.pos + offset) none) else onFile "seek" (W.seek offset (some whence))
  shKeep W
  return (← self_).pos
def shRead (W : ShW U) (n : Int) : M (Shared × U) B := locked W do
  if (← low W.writing) = true then raise busyRead
  let s ← self_
  onFile "seek" (W.seek s.pos none)
  let d ← onFile "read" (W.read n)
  shKeep W
  return d
def shClose (W : ShW U) : M (Shared × U) Unit := do
  if (← self_).open_ = true then do
    set_ fun s => { s with file := none }
    low W.onClose

/-! ### `_Tellable` (:944-961) -/

/-- `fp`, by its identity, and `offset` -/
structure Tl where
  fp : Nat
  offset : Int
  deriving DecidableEq
/-- `_Tellable(fp)` (:945-947) -/
def tlInit (fp : Nat) : M (Tl × U) Unit := do
  set_ fun s => { s with fp := fp }
  set_ fun s => { s with offset := 0 }
/-- The methods of `fp` are steps that get the object that `self.fp` is. -/
def tlWrite (write : Nat → B → M U Int) (d : B) : M (Tl × U) Int := do
  let n ← low (write (← self_).fp d)
  set_ fun s => { s with offset := s.offset + n }
  return n
def tlTell : M (Tl × U) Int := do return (← self_).offset
def tlFlush (flush : Nat → M U Unit) : M (Tl × U) Unit := do low (flush (← self_).fp)
def tlClose (close : Nat → M U Unit) : M (Tl × U) Unit := do low (close (← self_).fp)
end

/-! ### `ZipExtFile` (:964-1322) -/

/-- The attributes. `file` is `_fileobj`, by its identity, none as long as it is not set. `place` is `_orig_compress_start`, `_orig_compress_size`, `_orig_file_size`, `crc0` is `_orig_start_crc`, `_orig_crc`; they and `rcrc` are none as long as they are not set. `decr` is what the decrypter keeps. -/
structure Ext (O : Type) where
  file : Option Nat := none
  closed : Bool := false
  pwd : Option B := none
  closeFile : Bool := false
  ctype : Int := 0
  cleft : Int := 0
  left : Int := 0
  dec : Option O := none
  eof : Bool := false
  buf : B := []
  off : Nat := 0
  newlines : Option T := none
  mode : T := []
  name : T := []
  ecrc : Option Int := none
  rcrc : Option Int := none
  seekable : Bool := false
  place : Option (Int × Int × Int) := none
  crc0 : Option (Int × Option Int) := none
  decr : Option (List Nat × Keys) := none
/-- What the methods of `_fileobj` do, `binascii.crc32`, the four modules, and the methods of the decompressors. `decompress` has no limit if none is given; `needs` is `getattr(d, 'needs_input', True)`; `line` is `io.BufferedIOBase.readline`, which calls methods of the object. -/
structure ExtW (U O : Type) where
  read : Int → M U B
  seek : Int → Option Int → M U Unit
  tell : M U Int
  seekable : M U Bool
  close : M U Unit
  isAttr : PyExc → Bool
  isType : PyExc → Bool
  crc : B → Int → Int
  mods : Mods
  make : Make → M U O
  tail : O → M U B
  decompress : O → B → Option Int → M U B
  deof : O → M U Bool
  dflush : O → M U B
  needs : O → M U Bool
def MAX_N : Int := 2147483647
def extAttr (n : String) : PyExc := .named "AttributeError" s!"'ZipExtFile' object has no attribute '{n}'"
/-- `d[:n]` -/
def cut (d : B) (n : Int) : B := if n < 0 then d.take (d.length - n.natAbs) else d.take n.toNat
section
variable {U O : Type}
abbrev X (U O α : Type) := M (Ext O × U) α
/-- `_init_decrypter()` (:1030-1039); `_ZipDecrypter` with the table of the module -/
def initDecrypter (W : ExtW U O) : X U O Nat := do
  let z ← self_
  set_ fun y => { y with decr := some (newDecrypter (some crcTable) (z.pwd.getD [])).1 }
  let h ← low (W.read 12)
  set_ fun y => { y with cleft := y.cleft - 12 }
  let k := (newDecrypter (some crcTable) (z.pwd.getD [])).1
  set_ fun y => { y with decr := some (k.1, (decrypt k.1 k.2 h).2) }
  match (decrypt k.1 k.2 h).1[11]? with
  | some c => return c
  | none => raise (.indexError "index out of range")
/-- `try: if fileobj.seekable(): ...`, `except AttributeError: pass` (:1005-1015). Without a CRC the AttributeError of `self._running_crc` is caught after `place` is set. -/
def initSeek (W : ExtW U O) (i : Info) : X U O Unit := do
  set_ fun y => { y with seekable := false }
  tryX (do
    if (← low W.seekable) = true then do
      let p ← low W.tell
      set_ fun y => { y with place := some (p, i.csize, i.fsize) }
      match (← self_).rcrc with
      | none => pure ()
      | some c => do
        set_ fun y => { y with crc0 := some (c, y.ecrc) }
        set_ fun y => { y with seekable := true }) fun e => if W.isAttr e = true then some (pure ()) else none
def badPwd (o : T) : PyExc := .named "RuntimeError" ("Bad password for file " ++ str (UnicodeObj.unicodeRepr o))
/-- The byte that the header of an encrypted member must end with (:1019-1024) -/
def checkByte (i : Info) : Py Int :=
  if bit i.flags 3 = true then match i.rawTime with | none => .error (noSlot "_raw_time") | some t => .ok (t / 256 % 256)
  else match i.crc with | none => .error (noSlot "CRC") | some c => .ok (c / 2 ^ 24 % 256)
/-- `self._decrypter = None` and `if pwd: ...` (:1017-1027) -/
def initPwd (W : ExtW U O) (i : Info) (pwd : Option B) : X U O Unit := do
  set_ fun y => { y with decr := none }
  if (pwd.getD []) ≠ [] then do
    let c ← Wv.lift (checkByte i)
    let h ← initDecrypter W
    if (h : Int) ≠ c then raise (badPwd i.orig)
/-- `ZipExtFile(fileobj, mode, zipinfo, pwd, close_fileobj)` (:978-1027), on a new object -/
def extInit (W : ExtW U O) (file : Nat) (mode : T) (i : Info) (pwd : Option B) (closeFile : Bool) : X U O Unit := do
  set_ fun y => { y with file := some file }
  set_ fun y => { y with pwd := pwd, closeFile := closeFile, ctype := i.ctype, cleft := i.csize, left := i.fsize }
  let d ← low (getDecompressor compressorNames W.mods W.make i.ctype)
  set_ fun y => { y with dec := d, eof := false, buf := [], off := 0, newlines := none, mode := mode, name := i.name }
  set_ fun y => { y with ecrc := i.crc, rcrc := if i.crc.isSome = true then some (W.crc [] 0) else y.rcrc }
  initSeek W i
  initPwd W i pwd
/-- `__repr__` (:1041-1053); `cls` is the name of the class with its module -/
def extRepr (cls : T) (z : Ext O) : T :=
  if z.closed = true then cs "<" ++ cls ++ cs " [closed]" ++ cs ">"
  else cs "<" ++ cls ++ cs " name=" ++ UnicodeObj.unicodeRepr z.name ++ (if z.ctype ≠ 0 then cs " compress_type=" ++ methodName z.ctype else []) ++ cs ">"
def closedFile : PyExc := .valueError "I/O operation on closed file."
def notSeekable : PyExc := .named "UnsupportedOperation" "underlying stream is not seekable"
def readable : X U O Bool := do if (← self_).closed = true then raise closedFile else return true
def isSeekable : X U O Bool := do let z ← self_; if z.closed = true then raise closedFile else return z.seekable
/-- `_update_crc(newdata)` (:1124-1132) -/
def updateCrc (W : ExtW U O) (d : B) : X U O Unit := do
  let z ← self_
  match z.ecrc with
  | none => pure ()
  | some e => match z.rcrc with
    | none => raise (extAttr "_running_crc")
    | some r => do
      set_ fun y => { y with rcrc := some (W.crc d r) }
      if z.eof = true ∧ W.crc d r ≠ e then raise (badZip ("Bad CRC-32 for file " ++ str (UnicodeObj.unicodeRepr z.name)))
/-- `if self._decrypter is not None: data = self._decrypter(data)` -/
def decryptIn (d : B) : X U O B := do
  match (← self_).decr with
  | none => return d
  | some (t, k) => do
    set_ fun y => { y with decr := some (t, (decrypt t k d).2) }
    return (decrypt t k d).1
/-- `_read2(n)` (:1223-1237) -/
def read2 (W : ExtW U O) (n : Int) : X U O B := do
  let z ← self_
  if z.cleft ≤ 0 then return []
  else do
    let d ← low (W.read (min (max n 4096) z.cleft))
    set_ fun y => { y with cleft := y.cleft - d.length }
    if d = [] then raise (.named "EOFError" "") else decryptIn d
/-- A method of `self._decompressor`, which can be None -/
def onDec (name : String) (f : O → M U α) : X U O α := do
  match (← self_).dec with
  | none => raise (noAttr name)
  | some o => low (f o)
/-- The bytes that go into the decompressor (:1177-1191) -/
def feed (W : ExtW U O) (n : Int) : X U O B := do
  let z ← self_
  if z.ctype = 8 then do
    let t ← onDec "unconsumed_tail" W.tail
    if n > t.length then return t ++ (← read2 W (n - t.length)) else return t
  else if z.ctype = 0 then read2 W n
  else match z.dec with
    | none => read2 W n
    | some o => do if (← low (W.needs o)) = true then read2 W n else return []
/-- `not self._decompressor.unconsumed_tail` -/
def noTail (W : ExtW U O) : X U O Bool := do
  let t ← onDec "unconsumed_tail" W.tail
  return decide (t = [])
/-- What comes out of it, and `_eof` (:1193-1214) -/
def inflate (W : ExtW U O) (n : Int) (d : B) : X U O B := do
  let z ← self_
  if z.ctype = 0 then do
    set_ fun y => { y with eof := decide (y.cleft ≤ 0) }
    return d
  else if z.ctype = 8 then do
    let d ← onDec "decompress" fun o => W.decompress o d (some (max n 4096))
    let e ← onDec "eof" W.deof
    let e ← if e = true then pure true else if z.cleft ≤ 0 then noTail W else pure false
    set_ fun y => { y with eof := e }
    if e = true then return d ++ (← onDec "flush" W.dflush) else return d
  else do
    let d ← tryX (onDec "decompress" fun o => W.decompress o d (some (max n 4096))) fun e => if W.isType e = true then some (onDec "decompress" fun o => W.decompress o d none) else none
    let e ← onDec "eof" W.deof
    let e ← if e = true then pure true else if z.cleft ≤ 0 then onDec "needs_input" W.needs else pure false
    set_ fun y => { y with eof := e }
    return d
/-- `_read1(n)` (:1171-1221) -/
def readStep (W : ExtW U O) (n : Int) : X U O B := do
  let z ← self_
  if z.eof = true ∨ n ≤ 0 then return []
  else do
    let d ← inflate W n (← feed W n)
    let y ← self_
    let d := cut d y.left
    set_ fun y => { y with left := y.left - d.length }
    set_ fun y => { y with eof := y.eof || decide (y.left ≤ 0) }
    updateCrc W d
    return d
/-- `while not self._eof: buf += self._read1(self.MAX_N)` (:1099-1100); with `one`, until something came (:1141-1145) -/
def drain (W : ExtW U O) (one : Bool) : Nat → B → X U O B
  | 0, _ => raise .modelFuel
  | k + 1, b => do
    if (← self_).eof = true then return b
    else do
      let d ← readStep W MAX_N
      if one = true ∧ d ≠ [] then return b ++ d else drain W one k (b ++ d)
/-- `while n > 0 and not self._eof` (:1113-1121); with `one` the loop of `read1` (:1159-1168) -/
def fill (W : ExtW U O) (one : Bool) : Nat → Int → B → X U O B
  | 0, _, _ => raise .modelFuel
  | k + 1, n, b => do
    if n ≤ 0 ∨ (← self_).eof = true then return b
    else do
      let d ← readStep W n
      if n < d.length then do
        set_ fun y => { y with buf := d, off := n.toNat }
        return b ++ d.take n.toNat
      else if one = true ∧ d ≠ [] then return b ++ d else fill W one k (n - d.length) (b ++ d)
/-- The bodies of `read` and `read1` without the check of `closed` -/
def readBody (W : ExtW U O) (one : Bool) (fuel : Nat) (n : Option Int) : X U O B := do
  let z ← self_
  let rest := z.buf.drop z.off
  match n with
  | none => do
    set_ fun y => { y with buf := [], off := 0 }
    drain W one fuel rest
  | some n =>
    if n < 0 then do
      set_ fun y => { y with buf := [], off := 0 }
      drain W one fuel rest
    else if n + z.off < z.buf.length then do
      set_ fun y => { y with off := z.off + n.toNat }
      return (z.buf.drop z.off).take n.toNat
    else do
      set_ fun y => { y with buf := [], off := 0 }
      fill W one fuel (n + z.off - z.buf.length) rest
/-- `read(n)` (:1089-1122) and `read1(n)` (:1134-1169) -/
def extRead (W : ExtW U O) (fuel : Nat) (n : Option Int) : X U O B := do
  if (← self_).closed = true then raise (.valueError "read from closed file.") else readBody W false fuel n
def extRead1 (W : ExtW U O) (fuel : Nat) (n : Option Int) : X U O B := readBody W true fuel n
/-- `peek(n)` (:1071-1082) -/
def extPeek (W : ExtW U O) (fuel : Nat) (n : Int) : X U O B := do
  let z ← self_
  if n > (z.buf.length : Int) - z.off then do
    let c ← extRead W fuel (some n)
    let y ← self_
    if c.length > y.off then set_ fun y => { y with buf := c ++ y.buf.drop y.off, off := 0 }
    else set_ fun y => { y with off := y.off - c.length }
  let z ← self_
  return (z.buf.drop z.off).take 512
/-- `readline(limit)` (:1055-1069); `line` is `io.BufferedIOBase.readline` -/
def extReadline (line : Int → X U O B) (limit : Int) : X U O B := do
  let z ← self_
  if limit < 0 then match (z.buf.drop z.off).findIdx? (· == 10) with
    | some i => do
      set_ fun y => { y with off := z.off + i + 1 }
      return (z.buf.drop z.off).take (i + 1)
    | none => line limit
  else line limit
/-- `close()` (:1239-1244); `super().close()` flushes nothing and sets `closed` -/
def extClose (W : ExtW U O) : X U O Unit := do
  let z ← self_
  finallyX (if z.closeFile = true then low W.close else pure ()) (set_ fun y => { y with closed := true })
/-- `tell()` (:1316-1322) -/
def extTell : X U O Int := do
  let z ← self_
  if z.closed = true then raise (.valueError "tell on closed file.")
  else if z.seekable = false then raise notSeekable
  else match z.place with
    | none => raise (extAttr "_orig_file_size")
    | some (_, _, n) => return n - z.left - z.buf.length + z.off
/-- `while read_offset > 0` (:1309-1312) -/
def skip (W : ExtW U O) (fuel : Nat) : Nat → Int → X U O Unit
  | 0, _ => raise .modelFuel
  | k + 1, n => if n > 0 then do
      let _ ← extRead W fuel (some (min 16777216 n))
      skip W fuel k (n - min 16777216 n)
    else pure ()
/-- Back to the start (:1294-1307) -/
def rewind (W : ExtW U O) (start csize fsize : Int) : X U O Unit := do
  low (W.seek start none)
  match (← self_).crc0 with
  | none => raise (extAttr "_orig_start_crc")
  | some (c, e) => set_ fun y => { y with rcrc := some c, ecrc := e }
  set_ fun y => { y with cleft := csize, left := fsize, buf := [], off := 0 }
  let z ← self_
  let d ← low (getDecompressor compressorNames W.mods W.make z.ctype)
  set_ fun y => { y with dec := d, eof := false }
  if z.decr.isSome = true then do let _ ← initDecrypter W
/-- `seek(offset, whence)` (:1251-1314) -/
def extSeek (W : ExtW U O) (fuel : Nat) (offset whence : Int) : X U O Int := do
  let z ← self_
  if z.closed = true then raise (.valueError "seek on closed file.")
  else if z.seekable = false then raise notSeekable
  else do
    let cur ← extTell
    match z.place with
    | none => raise (extAttr "_orig_file_size")
    | some (start, csize, fsize) => do
      if whence ≠ 0 ∧ whence ≠ 1 ∧ whence ≠ 2 then raise (.valueError "whence must be os.SEEK_SET (0), os.SEEK_CUR (1), or os.SEEK_END (2)")
      let new := if whence = 0 then offset else if whence = 1 then cur + offset else fsize + offset
      let new := max (min new fsize) 0
      let ro := new - cur
      if 0 ≤ ro + z.off ∧ ro + z.off < z.buf.length then set_ fun y => { y with off := (ro + z.off).toNat }
      else if z.ctype = 0 ∧ z.decr.isSome = false ∧ ro ≠ 0 then do
        set_ fun y => { y with ecrc := none }
        let ro := ro - (z.buf.length - z.off)
        low (W.seek ro (some 1))
        set_ fun y => { y with left := y.left - ro, cleft := y.cleft - ro }
        set_ fun y => { y with eof := decide (y.left ≤ 0), buf := [], off := 0 }
      else if ro < 0 then do
        rewind W start csize fsize
        skip W fuel fuel new
      else skip W fuel fuel ro
      extTell
end
end PyLean.TextLibs.Zf

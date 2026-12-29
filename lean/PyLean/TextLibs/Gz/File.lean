import PyLean.TextLibs.Gz.Read
import PyLean.UnicodeObj.CodecsPyModel

/-!
Lib/gzip.py:33-76, 128-474, 704-751, CPython 3.15.2: `open`, `_WriteBufferStream`, `GzipFile` and `main`. The buffers of `io` are outside: a step of one may call `_write_raw` or the reader, so it may change the object.
-/

set_option linter.deprecated false
namespace PyLean.TextLibs.Gz

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb PyLean.TextLibs.Zf
open PyLean.TextLibs.Wv (B low self_ set_ lift within unle)

/-- A file name, or another value of the attribute `name`: a str, bytes, or any other object -/
inductive Name | str (t : T) | bytes (b : B) | obj (n : Nat)
  deriving DecidableEq
/-- The attributes. `buffer` is the `BufferedReader` or `BufferedWriter` by its identity, `my` is `myfileobj`; what is none at the start is an attribute that is not set, but for `mode`, `fileobj`, `buffer`, `my`, which are None. -/
structure Gz (O : Type) where
  mode : Option T := none
  fileobj : Option Nat := none
  buffer : Option Nat := none
  my : Option Nat := none
  name : Option Name := none
  crc : Option Int := none
  size : Option Int := none
  offset : Option Int := none
  compress : Option O := none
  wmtime : Option (Option Tm) := none
  bufsize : Option Int := none
  /-- The name of the class of the object, which may be a subclass -/
  cls : String := "GzipFile"
/-- The outside. `write` to `fileno` are methods of a file with the number, `nameOf` and `modeOf` are `getattr(f, 'name', '')` and `getattr(f, 'mode', 'rb')`. `newReader f` makes the `_GzipReader` of a file and the `BufferedReader` of it, `newWriter n` the `BufferedWriter` of that size over a `_WriteBufferStream` of this object; the methods of a buffer begin with `b`. `cobj` is `zlib.compressobj(level, 8, -15, 8, 0)`. -/
structure GW (U O : Type) where
  write : Nat → B → M U Unit
  fflush : Nat → M U Unit
  close : Nat → M U Unit
  fileno : Nat → M U Int
  nameOf : Nat → M U Name
  modeOf : Nat → M U (Py T)
  reprOf : Option Nat → M U T
  openF : Name → T → M U Nat
  fspath : Name → M U Name
  basename : List Nat → List Nat
  newReader : Nat → M (Gz O × U) Nat
  newWriter : Int → M (Gz O × U) Nat
  bflush : Nat → M (Gz O × U) Unit
  bclose : Nat → M (Gz O × U) Unit
  bclosed : Nat → M (Gz O × U) Bool
  bwrite : Nat → Py B → M (Gz O × U) Int
  bread : Nat → Int → M (Gz O × U) B
  bread1 : Nat → Int → M (Gz O × U) B
  bpeek : Nat → Int → M (Gz O × U) B
  /-- `readinto` and `readinto1` of a buffer with the number: how many bytes -/
  binto : Nat → Nat → M (Gz O × U) Int
  binto1 : Nat → Nat → M (Gz O × U) Int
  bseek : Nat → Int → Int → M (Gz O × U) Int
  bline : Nat → Int → M (Gz O × U) B
  /-- `buffer.raw._last_mtime` -/
  bmtime : Nat → M (Gz O × U) (Option Int)
  /-- `id(self)` -/
  ident : Nat
  cobj : Int → M U O
  comp : O → B → M U B
  cflush : O → Option Int → M U B
  crc32 : B → Int → Int
  now : M U Tm
  warnMode : M U Unit
  warnOpen : M U Unit
  /-- what the interpreter prints for an exception in a finalizer -/
  unraisable : PyExc → M U Unit
section
variable {U O α : Type} (W : GW U O)
abbrev H (U O α : Type) := M (Gz O × U) α
/-- The name of the class is cut at 100 bytes of UTF-8 (Objects/object.c:1875). -/
def noAt (cls n : String) : PyExc := .named "AttributeError" s!"'{UnicodeObj.CodecsPy.cut100 cls}' object has no attribute '{n}'"
/-- An attribute that may not be set -/
def attr (n : String) (f : Gz O → Option α) : H U O α := do let g ← self_; match f g with | some a => return a | none => raise (noAt g.cls n)
/-- `self.fileobj.<n>(...)`, `self._buffer.<n>(...)` -/
def onFile (n : String) (f : Nat → M U α) : H U O α := do match (← self_).fileobj with | some p => low (f p) | none => raise (noneAttr n)
def onBuf (n : String) (f : Nat → H U O α) : H U O α := do match (← self_).buffer with | some p => f p | none => raise (noneAttr n)
def rb : T := cs "rb"
def wb : T := cs "wb"
def closedErr : PyExc := .valueError "I/O operation on closed file"
/-- `_check_not_closed()` of the base class -/
def notClosed : H U O Unit := do if (← self_).fileobj = none then raise closedErr
/-- `_close()` (:402-407) -/
def shut : H U O Unit := do
  set_ fun g => { g with fileobj := none }
  match (← self_).my with
  | none => return ()
  | some f => do
    set_ fun g => { g with my := none }
    low (W.close f)
/-- `_init_write(filename)` (:270-274) -/
def initWrite (n : Name) : H U O Unit := do
  set_ fun g => { g with name := some n }
  set_ fun g => { g with crc := some (W.crc32 [] 0) }
  set_ fun g => { g with size := some 0 }
  set_ fun g => { g with offset := some 0 }
/-- The bytes of the name in the header (:284-294): the last part without a `.gz` at its end, nothing for a name that is not Latin-1 -/
def headName (n : Name) : B :=
  let cutGz (b : B) : B := if b.drop (b.length - 3) = [46, 103, 122] then b.take (b.length - 3) else b
  match n with
  | .bytes b => cutGz (W.basename b)
  | .str t => if (W.basename t).all (· < 256) = true then cutGz (W.basename t) else []
  | .obj _ => []
/-- `_write_gzip_header(compresslevel)` (:281-313) -/
def writeHeader (level : Int) : H U O Unit := do
  let put (d : B) : H U O Unit := onFile "write" fun p => W.write p d
  put [31, 139]
  put [8]
  let fname := headName W (← attr "name" (·.name))
  put [if fname ≠ [] then 8 else 0]
  let t ← match ← attr "_write_mtime" (·.wmtime) with | some t => pure t | none => low W.now
  write32u put t.secs
  put [if level = 9 then 2 else if level = 1 then 4 else 0]
  put [255]
  if fname ≠ [] then put (fname ++ [0])
def badMode (m : T) : PyExc := .valueError (Zf.str (cs "Invalid mode: " ++ UnicodeObj.unicodeRepr m))
/-- The arguments of `GzipFile(...)`; `file` is `fileobj` -/
structure Args where
  filename : Option Name := none
  mode : Option T := none
  level : Int := 6
  file : Option Nat := none
  mtime : Option Tm := none
/-- `mode or 'rb'` -/
def orRb : Option T → T | none => rb | some [] => rb | some m => m
/-- The file, the name and the mode (:212-223) -/
def pickFile (a : Args) (mode : Option T) : H U O Nat := match a.file with
  | some f => pure f
  | none => do
    let f ← low (W.openF (a.filename.getD (.obj 0)) (orRb mode))
    set_ fun g => { g with my := some f }
    pure f
def pickName (a : Args) (f : Nat) : H U O Name := match a.filename with
  | none => do match ← low (W.nameOf f) with | .obj _ => pure (.str []) | n => pure n
  | some n => low (W.fspath n)
def pickMode (mode : Option T) (f : Nat) : H U O T := match mode with
  | some m => pure m
  | none => do lift (← low (W.modeOf f))
/-- What is in the `try` of `__init__` (:211-254); `mode` has its `b` -/
def initTry (a : Args) (mode : Option T) : H U O Unit := do
  let f ← pickFile W a mode
  let n ← pickName W a f
  let m ← pickMode W mode f
  if m.head? = some 114 then do
    set_ fun g => { g with mode := some rb }
    let b ← W.newReader f
    set_ fun g => { g with buffer := some b }
    set_ fun g => { g with name := some n }
  else if m.head? = some 119 ∨ m.head? = some 97 ∨ m.head? = some 120 then do
    if mode = none then low W.warnMode
    set_ fun g => { g with mode := some wb }
    initWrite W n
    let c ← low (W.cobj a.level)
    set_ fun g => { g with compress := some c }
    set_ fun g => { g with wmtime := some a.mtime }
    set_ fun g => { g with bufsize := some 524288 }
    let b ← W.newWriter 524288
    set_ fun g => { g with buffer := some b }
  else raise (badMode m)
  set_ fun g => { g with fileobj := some f }
  if (← self_).mode = some wb then writeHeader W a.level
/-- `__init__` (:160-259); any exception in the `try` closes a file that was opened here. A new object has `my` none. -/
def gzInit (a : Args) : H U O Unit := do
  set_ fun g => { g with mode := none }
  set_ fun g => { g with fileobj := none }
  set_ fun g => { g with buffer := none }
  let m := a.mode.getD []
  if m ≠ [] ∧ (m.contains 116 = true ∨ m.contains 85 = true) then raise (badMode m)
  let mode := if m ≠ [] ∧ m.contains 98 = false then some (m ++ [98]) else a.mode
  tryX (initTry W a mode) fun e => some do
    shut W
    raise e
/-- `mtime` (:262-264), `__repr__` (:266-268) -/
def gzMtime : H U O (Option Int) := onBuf "raw" W.bmtime
def gzRepr : H U O T := do
  let s ← low (W.reprOf (← self_).fileobj)
  return cs "<gzip " ++ (s.drop 1).dropLast ++ [32] ++ (cs "0x" ++ hexN W.ident) ++ [62]
def ebadf (m : String) : PyExc := .named "OSError" ("[Errno 9] " ++ m)
/-- `write(data)` (:315-324); `data` is the bytes of the argument, or what the buffer says of one that has none -/
def gzWrite (d : Py B) : H U O Int := do
  notClosed
  let g ← self_
  if g.mode ≠ some wb then raise (ebadf "write() on read-only GzipFile object")
  if g.fileobj = none then raise (.valueError "write() on closed GzipFile object")
  onBuf "write" fun b => W.bwrite b d
/-- `_write_raw(data)` (:326-341) -/
def writeRaw (d : Py B) : H U O Int := do
  let d ← lift d
  if d = [] then return 0 else do
    let p ← onFile "write" pure
    let o ← attr "compress" (·.compress)
    let z ← low (W.comp o d)
    low (W.write p z)
    let n ← attr "size" (·.size)
    set_ fun g => { g with size := some (n + d.length) }
    let c ← attr "crc" (·.crc)
    set_ fun g => { g with crc := some (W.crc32 d c) }
    let o ← attr "offset" (·.offset)
    set_ fun g => { g with offset := some (o + d.length) }
    return d.length
/-- `_check_read(caller)` (:343-347) -/
def checkRead (caller : String) : H U O Unit := do if (← self_).mode ≠ some rb then raise (ebadf (caller ++ "() on write-only GzipFile object"))
/-- The methods that read (:349-378) -/
def reads (caller : String) (f : Nat → H U O α) : H U O α := do
  notClosed
  checkRead caller
  onBuf caller f
def gzRead (n : Int) : H U O B := reads "read" fun b => W.bread b n
def gzRead1 (n : Int) : H U O B := do
  notClosed
  checkRead "read1"
  let n := if n < 0 then 131072 else n
  onBuf "read1" fun b => W.bread1 b n
def gzInto (d : Nat) : H U O Int := reads "readinto" fun b => W.binto b d
def gzInto1 (d : Nat) : H U O Int := reads "readinto1" fun b => W.binto1 b d
def gzPeek (n : Int) : H U O B := reads "peek" fun b => W.bpeek b n
/-- `closed` (:381-382) -/
def gzClosed : H U O Bool := do return (← self_).fileobj.isNone
/-- What `close` writes (:391-396), to the file that the object had -/
def tail (f : Nat) : H U O Unit := do
  onBuf "flush" W.bflush
  let o ← attr "compress" (·.compress)
  let z ← low (W.cflush o none)
  low (W.write f z)
  write32u (fun d => low (W.write f d)) (← attr "crc" (·.crc))
  write32u (fun d => low (W.write f d)) (andI (← attr "size" (·.size)) 0xffffffff)
/-- `close()` (:384-400) -/
def gzClose : H U O Unit := do
  match (← self_).fileobj with
  | none => return ()
  | some f => do
    match (← self_).buffer with
    | none => return ()
    | some b => do
      if (← W.bclosed b) = true then return () else do
        finallyX (do
          let g ← self_
          if g.mode = some wb then tail W f
          else if g.mode = some rb then onBuf "close" W.bclose) (shut W)
/-- `flush(zlib_mode)` (:409-415) -/
def gzFlush (m : Int) : H U O Unit := do
  notClosed
  if (← self_).mode = some wb then do
    onBuf "flush" W.bflush
    let p ← onFile "write" pure
    let o ← attr "compress" (·.compress)
    let z ← low (W.cflush o (some m))
    low (W.write p z)
    onFile "flush" W.fflush
/-- `fileno()` (:417-423), `rewind()` (:425-430) -/
def gzFileno : H U O Int := onFile "fileno" W.fileno
def gzRewind : H U O Unit := do
  if (← self_).mode ≠ some rb then raise (.named "OSError" "Can't rewind in write mode")
  let _ ← onBuf "seek" fun b => W.bseek b 0 0
/-- `readable()`, `writable()`, `seekable()` (:432-439) -/
def gzReadable : H U O Bool := do return (← self_).mode = some rb
def gzWritable : H U O Bool := do return (← self_).mode = some wb
def gzSeekable : H U O Bool := return true
/-- `for i in range(n): self.write(chunk)` -/
def writeZeros (size : Nat) : Nat → H U O Unit
  | 0 => return ()
  | k + 1 => do
    let _ ← gzWrite W (.ok (List.replicate size 0))
    writeZeros size k
/-- `seek` in write mode (:442-457) -/
def seekWrite (offset whence : Int) : H U O Unit := do
  notClosed
  onBuf "flush" W.bflush
  let offset ← if whence = 0 then pure offset else if whence = 1 then (do let o ← attr "offset" (·.offset); pure (o + offset)) else raise (.valueError "Seek from end not supported")
  let own ← attr "offset" (·.offset)
  if offset < own then raise (.named "OSError" "Negative seek in write mode")
  let count := offset - own
  let size ← attr "_buffer_size" (·.bufsize)
  writeZeros W size.toNat (count / size).toNat
  let _ ← gzWrite W (.ok (List.replicate (count % size).toNat 0))
/-- `seek(offset, whence)` (:441-462) -/
def gzSeek (offset whence : Int) : H U O Int := do
  let g ← self_
  if g.mode = some wb then do
    seekWrite W offset whence
    attr "offset" (·.offset)
  else if g.mode = some rb then do
    notClosed
    onBuf "seek" fun b => W.bseek b offset whence
  else attr "offset" (·.offset)
/-- `tell()` (:276-279); that of `BufferedIOBase` is `self.seek(0, 1)` (Modules/_io/iobase.c:134-138) -/
def gzTell : H U O Int := do
  notClosed
  onBuf "flush" W.bflush
  gzSeek W 0 1
/-- `readline(size)` (:464-466) -/
def gzLine (n : Int) : H U O B := do
  notClosed
  onBuf "readline" fun b => W.bline b n
/-- `__del__()` (:468-474), with that of `io.IOBase`: `close()` unless closed, whose exception is only printed -/
def gzDel : H U O Unit := do
  let g ← self_
  if g.mode = some wb ∧ g.fileobj ≠ none then low W.warnOpen
  if (← self_).fileobj ≠ none then tryX (gzClose W) fun e => some (low (W.unraisable e))

/-! ### `_WriteBufferStream` (:128-144) -/

/-- `gzip_file` is a weak reference: the object by its identity. `alive` says whether it is still there. -/
structure Wbs where
  ref : Nat := 0
def wbsInit (g : Nat) : M (Wbs × U) Unit := set_ fun s => { s with ref := g }
/-- `write(data)`; `raw` is `_write_raw` of the object with the number -/
def wbsWrite (alive : Nat → M U Bool) (raw : Nat → Py B → M U Int) (d : Py B) : M (Wbs × U) Int := do
  let s ← self_
  if (← low (alive s.ref)) = false then raise (.named "RuntimeError" "lost gzip_file")
  low (raw s.ref d)
def wbsSeekable : M (Wbs × U) Bool := return false
def wbsWritable : M (Wbs × U) Bool := return true

/-! ### `open` (:33-76) -/

/-- The argument `filename`: a name (a str, bytes or path), a file with `read` or `write`, or anything else -/
inductive Src | name (n : Name) | file (f : Nat) | other
/-- What `open` gives: the GzipFile, or a TextIOWrapper by its identity, over it -/
inductive Opened (O : Type) | bin (g : Gz O) | text (n : Nat) (g : Gz O)
/-- `io.text_encoding(e)`, and `io.TextIOWrapper(f, encoding, errors, newline)` for a GzipFile -/
structure TextW (U O : Type) where
  encoding : Option T → M U T
  wrap : Gz O → T → Option T → Option T → M U Nat
def notText (a : String) : PyExc := .valueError s!"Argument '{a}' not supported in binary mode"
def gzOpen (V : TextW U O) (file : Src) (mode : T) (level : Int) (encoding errors newline : Option T) : M U (Opened O) := do
  if mode.contains 116 = true then do
    if mode.contains 98 = true then raise (badMode mode)
  else do
    if encoding ≠ none then raise (notText "encoding")
    if errors ≠ none then raise (notText "errors")
    if newline ≠ none then raise (notText "newline")
  let m := mode.filter (· ≠ 116)
  let g ← match file with
    | .name n => do let ((), g) ← within ({} : Gz O) (gzInit W { filename := some n, mode := some m, level }); pure g
    | .file f => do let ((), g) ← within ({} : Gz O) (gzInit W { mode := some m, level, file := some f }); pure g
    | .other => raise (.typeError "filename must be a str or bytes object, or a file")
  if mode.contains 116 = true then do
    let e ← V.encoding encoding
    return .text (← V.wrap g e errors newline) g
  else return .bin g

/-! ### `main` (:704-751) -/

/-- An `add_argument` of `main`: the names, `action`, `nargs`, `default`, `metavar`, `help`, and if it is in the group of which at most one may be given -/
structure Opt where
  names : List T
  action : T := []
  nargs : T := []
  default : List T := []
  metavar : T := []
  help : T := []
  group : Bool := false
  deriving DecidableEq
def opts : List Opt := [
  { names := [cs "--fast"], action := cs "store_true", help := cs "compress faster", group := true },
  { names := [cs "--best"], action := cs "store_true", help := cs "compress better", group := true },
  { names := [cs "-d", cs "--decompress"], action := cs "store_true", help := cs "act like `gunzip` instead of `gzip`", group := true },
  { names := [cs "args"], nargs := cs "*", default := [cs "-"], metavar := cs "file" }]
def about : T := cs "A simple command line interface for the `gzip` module: act like `gzip`, but do not delete the input file."
/-- What the parser gives -/
structure Given where
  fast : Bool := false
  best : Bool := false
  decompress : Bool := false
  args : List T := []
/-- The parser, and `read` of a file. The files 0 and 1 are `sys.stdin.buffer` and `sys.stdout.buffer`. -/
structure MW (U : Type) where
  parse : T → List Opt → M U Given
  read : Nat → Int → M U B
/-- A file of `main`: of the system, or a GzipFile -/
inductive Handle (O : Type) | raw (n : Nat) | gz (g : Gz O)
variable (X : TextW U O) (V : MW U)
/-- `open(name, mode, level)` of this module, whose mode has no `t` -/
def opened (n mode : T) (level : Int) : M U (Handle O) := do
  match ← gzOpen W X (.name (.str n)) mode level none none none with
  | .bin g => return .gz g
  | .text _ g => return .gz g
def hRead (h : Handle O) (n : Int) : M U (B × Handle O) := match h with
  | .raw f => do return (← V.read f n, .raw f)
  | .gz g => do let (d, g) ← within g (gzRead W n); return (d, .gz g)
def hWrite (h : Handle O) (d : B) : M U (Handle O) := match h with
  | .raw f => do W.write f d; return .raw f
  | .gz g => do let (_, g) ← within g (gzWrite W (.ok d)); return .gz g
def hClose (h : Handle O) : M U Unit := match h with
  | .raw f => W.close f
  | .gz g => do let _ ← within g (gzClose W)
/-- `while True: chunk = f.read(...)` -/
def copy : Nat → Handle O → Handle O → M U (Handle O × Handle O)
  | 0, _, _ => raise .modelFuel
  | k + 1, f, g => do
    let (d, f) ← hRead W V f 131072
    if d = [] then return (f, g) else do
      let g ← hWrite W g d
      copy k f g
def isRaw (n : Nat) : Handle O → Bool | .raw m => m = n | .gz _ => false
/-- The two files for an argument (:727-742) -/
def ends (level : Int) (dec : Bool) (arg : T) : M U (Handle O × Handle O) := do
  if dec = true then
    if arg = [45] then do
      let ((), f) ← within ({} : Gz O) (gzInit W { filename := some (.str []), mode := some rb, file := some 0 })
      return (.gz f, .raw 1)
    else do
      if arg.drop (arg.length - 3) ≠ cs ".gz" then raise (.named "SystemExit" (Zf.str (cs "filename doesn't end in .gz: " ++ UnicodeObj.unicodeRepr arg)))
      let f ← opened W X arg rb 6
      return (f, .raw (← W.openF (.str (arg.take (arg.length - 3))) wb))
  else if arg = [45] then do
      let ((), g) ← within ({} : Gz O) (gzInit W { filename := some (.str []), mode := some wb, file := some 1, level })
      return (.raw 0, .gz g)
    else do
      let f ← W.openF (.str arg) rb
      return (.raw f, ← opened W X (arg ++ cs ".gz") wb 6)
def oneArg (fuel : Nat) (level : Int) (dec : Bool) (arg : T) : M U Unit := do
  let (f, g) ← ends W X level dec arg
  let (f, g) ← copy W V fuel f g
  if isRaw 1 g = false then hClose W g
  if isRaw 0 f = false then hClose W f
def each (fuel : Nat) (level : Int) (dec : Bool) : List T → M U Unit
  | [] => return ()
  | a :: r => do oneArg W X V fuel level dec a; each fuel level dec r
def main (fuel : Nat) : M U Unit := do
  let a ← V.parse about opts
  each W X V fuel (if a.fast = true then 1 else if a.best = true then 9 else 6) a.decompress a.args
end
end PyLean.TextLibs.Gz

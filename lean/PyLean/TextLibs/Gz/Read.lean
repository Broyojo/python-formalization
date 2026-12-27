import PyLean.TextLibs.Zf.Base
import PyLean.Binary64.Model

/-!
Lib/gzip.py:78-122, 476-701, CPython 3.15.2: the helpers, the reader of the members of a file, `compress` and `decompress`. A file that is read is given by its `read`, a step of any state; so the helpers run on a `_PaddedFile` and on a `BytesIO`.
-/

set_option linter.deprecated false
namespace PyLean.TextLibs.Gz

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb PyLean.TextLibs.Zf
open PyLean.TextLibs.Wv (B low self_ set_ lift within unle num)

/-- `d[i:j]` with any ints, and `d[i:]` -/
def clip (n : Nat) (i : Int) : Nat := if i < 0 then (i + n).toNat else min i.toNat n
def slice (d : B) (i j : Int) : B := (d.take (clip d.length j)).drop (clip d.length i)
def sliceFrom (d : B) (i : Int) : B := d.drop (clip d.length i)
def notBytes : PyExc := .typeError "'NoneType' object is not subscriptable"
def ended : PyExc := .named "EOFError" "Compressed file ended before the end-of-stream marker was reached"
def badGz (m : String) : PyExc := .named "BadGzipFile" m
def fmtL : List F := [.l]
section
variable {S U α : Type}

/-! ### Helpers (:78-81, :476-559) -/

/-- `write32u(output, value)` (:78-81) -/
def write32u (write : B → M S Unit) (v : Int) : M S Unit := do write (← lift (pack [(.l, v)]))
/-- `while len(data) < n` (:484-488) -/
def readMore (read : Int → M S B) (n : Int) : Nat → B → M S B
  | 0, _ => raise .modelFuel
  | k + 1, data => if (data.length : Int) < n then do
      let b ← read (n - data.length)
      if b = [] then raise ended else readMore read n k (data ++ b)
    else return data
/-- `_read_exact(fp, n)` (:476-489); each pass gives a byte or raises, so that `n` passes and one are enough -/
def readExact (read : Int → M S B) (n : Int) : M S B := do readMore read n (n.toNat + 2) (← read n)
/-- `_read_until_null(fp, crc)` (:492-507) -/
def untilNull (crc32 : B → Int → Int) (read : Int → M S B) : Nat → Option Int → M S (Option Int)
  | 0, _ => raise .modelFuel
  | k + 1, crc => do
    let s ← read 1
    let crc := crc.map (crc32 s)
    if s = [] ∨ s = [0] then return crc else untilNull crc32 read k crc
/-- `if flag & FEXTRA:` (:539-545) -/
def extraField (crc32 : B → Int → Int) (read : Int → M S B) (crc : Option Int) : M S (Option Int) := do
  let l ← readExact read 2
  let e ← readExact read (unle l : Nat)
  return crc.map fun c => crc32 e (crc32 l c)
/-- `if crc is not None:` (:550-558) -/
def headCrc (read : Int → M S B) (crc : Option Int) : M S Unit := do
  match crc with
  | none => return ()
  | some c => do
    let h ← readExact read 2
    let c := andI c 0xFFFF
    if ((unle h : Nat) : Int) ≠ c then raise (badGz (str (cs "Corrupted gzip header. Checksums do not match: " ++ hex4 c.toNat ++ cs " != " ++ hex4 (unle h))))
/-- `_read_gzip_header(fp)` (:510-559); `repr` is that of the two bytes, `fuel` bounds the length of a name. Here and below a `read` gives no more bytes than it is asked for. -/
def readHeader (crc32 : B → Int → Int) (repr : B → T) (fuel : Nat) (read : Int → M S B) : M S (Option Int) := do
  let magic ← read 2
  if magic = [] then return none
  if magic ≠ [31, 139] then raise (badGz (str (cs "Not a gzipped file (" ++ repr magic ++ cs ")")))
  let base ← readExact read 8
  let method := num base 0 1; let flag := num base 1 1; let time : Int := (num base 2 4 : Nat)
  if method ≠ 8 then raise (badGz "Unknown compression method")
  if flag = 0 then return some time
  if flag = 8 then do
    let _ ← untilNull crc32 read fuel none
    return some time
  let crc : Option Int := if bit flag 1 = true then some (crc32 (magic ++ base) 0) else none
  let crc ← if bit flag 2 = true then extraField crc32 read crc else pure crc
  let crc ← if bit flag 3 = true then untilNull crc32 read fuel crc else pure crc
  let crc ← if bit flag 4 = true then untilNull crc32 read fuel crc else pure crc
  headCrc read crc
  return some time

/-! ### `_PaddedFile` (:83-122) -/

/-- `file` is the file by its identity; `at_` is `_read` -/
structure Pad where
  buffer : Option B := some []
  length : Int := 0
  file : Nat := 0
  at_ : Option Int := some 0
  deriving DecidableEq
def padInit (f : Nat) (prepend : B) : M (Pad × U) Unit := do
  set_ fun p => { p with buffer := some prepend }
  set_ fun p => { p with length := prepend.length }
  set_ fun p => { p with file := f }
  set_ fun p => { p with at_ := some 0 }
def cut (b : Option B) (f : B → B) : Py B := match b with | some b => .ok (f b) | none => .error notBytes
/-- `read(size)` (:94-105); `fread` is `read` of a file -/
def padRead (fread : Nat → Int → M U B) (size : Int) : M (Pad × U) B := do
  let p ← self_
  match p.at_ with
  | none => low (fread p.file size)
  | some r =>
    if r + size ≤ p.length then do
      set_ fun p => { p with at_ := some (r + size) }
      lift (cut p.buffer fun b => slice b r (r + size))
    else do
      set_ fun p => { p with at_ := none }
      let a ← lift (cut p.buffer fun b => sliceFrom b r)
      let b ← low (fread p.file (size - p.length + r))
      return a ++ b
/-- `prepend(prepend)` (:107-114) -/
def padPrepend (d : B) : M (Pad × U) Unit := do
  match (← self_).at_ with
  | none => do
    set_ fun p => { p with buffer := some d }
    set_ fun p => { p with length := d.length }
    set_ fun p => { p with at_ := some 0 }
  | some r => set_ fun p => { p with at_ := some (r - d.length) }
/-- `seek(off)` (:116-119) and `seekable()` (:121-122) -/
def padSeek (fseek : Nat → Int → M U Int) (off : Int) : M (Pad × U) Int := do
  set_ fun p => { p with at_ := none }
  set_ fun p => { p with buffer := none }
  low (fseek (← self_).file off)
def padSeekable : M (Pad × U) Bool := return true

/-! ### `_GzipReader` (:562-657) -/

/-- The outside of the reader: the file, `zlib._ZlibDecompressor(wbits=-15)` as an object with its steps, `zlib.crc32` and `repr` of bytes. `fuel` bounds every loop. -/
structure RW (U O : Type) where
  fread : Nat → Int → M U B
  fseek : Nat → Int → M U Int
  newDec : M U O
  deof : O → M U Bool
  needs : O → M U Bool
  unused : O → M U B
  decompress : O → B → Int → M U B
  crc32 : B → Int → Int
  repr : B → T
  fuel : Nat
/-- The attributes, those of `DecompressReader` with them. `dec` is none after `close`, `crc` and `ssize` as long as they are not set. The class of the decompressor, its arguments and `_trailing_error` are the same for every object. -/
structure Rd (O : Type) where
  fp : Pad := {}
  eof : Bool := false
  pos : Int := 0
  size : Int := -1
  dec : Option O := none
  fresh : Bool := true
  mtime : Option Int := none
  crc : Option Int := none
  ssize : Option Int := none
def noneAttr (n : String) : PyExc := .named "AttributeError" s!"'NoneType' object has no attribute '{n}'"
def lacks (n : String) : PyExc := .named "AttributeError" s!"'_GzipReader' object has no attribute '{n}'"
end
section
variable {U O α : Type} (W : RW U O)
abbrev G (U O α : Type) := M (Rd O × U) α
/-- A method of `self._fp` -/
def onPad (m : M (Pad × U) α) : G U O α := fun s => let r := m (s.1.fp, s.2); (r.1, { s.1 with fp := r.2.1 }, r.2.2)
def onDec (n : String) (f : O → M U α) : G U O α := do
  match (← self_).dec with
  | none => raise (noneAttr n)
  | some d => low (f d)
def newDec : G U O Unit := do
  let d ← low W.newDec
  set_ fun r => { r with dec := some d }
/-- `__init__(fp)` (:563-568) -/
def rdInit (f : Nat) : G U O Unit := do
  onPad (padInit f [])
  set_ fun r => { r with eof := false }
  set_ fun r => { r with pos := 0 }
  set_ fun r => { r with size := -1 }
  newDec W
  set_ fun r => { r with fresh := true }
  set_ fun r => { r with mtime := none }
/-- `_init_read()` (:570-572) -/
def initRead : G U O Unit := do
  set_ fun r => { r with crc := some (W.crc32 [] 0) }
  set_ fun r => { r with ssize := some 0 }
/-- `_read_gzip_header()` (:574-579) -/
def rdHeader : G U O Bool := do
  match ← onPad (readHeader W.crc32 W.repr W.fuel (padRead W.fread)) with
  | none => return false
  | some t => do
    set_ fun r => { r with mtime := some t }
    return true
/-- `while c == b"\x00"` (:649-651) -/
def zeros : Nat → G U O B
  | 0 => raise .modelFuel
  | k + 1 => do
    let c ← onPad (padRead W.fread 1)
    if c = [0] then zeros k else return c
def get (n : String) (x : Option α) : Py α := match x with | some a => .ok a | none => .error (lacks n)
/-- `_read_eof()` (:634-653) -/
def readEof : G U O Unit := do
  let t ← onPad (readExact (padRead W.fread) 8)
  let c : Int := (unle (t.take 4) : Nat); let n : Int := (unle (t.drop 4) : Nat)
  let own ← lift (get "_crc" (← self_).crc)
  if c ≠ own then raise (badGz (str (cs "CRC check failed " ++ hexI c ++ cs " != " ++ hexI own)))
  let size ← lift (get "_stream_size" (← self_).ssize)
  if n ≠ andI size 0xffffffff then raise (badGz "Incorrect length of data produced")
  let c ← zeros W W.fuel
  if c ≠ [] then onPad (padPrepend c)
where hexI (n : Int) : T := if n < 0 then cs "-0x" ++ hexN n.natAbs else cs "0x" ++ hexN n.natAbs
/-- `if self._decompressor.eof:` (:593-602) -/
def nextMember : G U O Unit := do
  if (← onDec "eof" W.deof) = true then do
    readEof W
    set_ fun r => { r with fresh := true }
    newDec W
/-- One pass of the loop from `if self._new_member` on (:604-627): none for the end of the file -/
def readPass (size : Int) : G U O (Option (B × B)) := do
  nextMember W
  let go : G U O (Option (B × B)) := do
    let buf ← if (← onDec "needs_input" W.needs) = true then onPad (padRead W.fread 131072) else pure []
    let d ← onDec "decompress" fun o => W.decompress o buf size
    let u ← onDec "unused_data" W.unused
    if u ≠ [] then do
      let u ← onDec "unused_data" W.unused
      onPad (padPrepend u)
    return some (buf, d)
  if (← self_).fresh = true then do
    initRead W
    if (← rdHeader W) = false then do
      set_ fun r => { r with size := r.pos }
      return none
    set_ fun r => { r with fresh := false }
    go
  else go
/-- `while True` (:592-627) -/
def readLoop (size : Int) : Nat → G U O (Option B)
  | 0 => raise .modelFuel
  | k + 1 => do
    match ← readPass W size with
    | none => return none
    | some (buf, d) => if d ≠ [] then return some d else if buf = [] then raise ended else readLoop size k
/-- `read(size)` for a size that is not negative (:585-632) -/
def readSome (size : Int) : G U O B := do
  if size = 0 then return []
  match ← readLoop W size W.fuel with
  | none => return []
  | some d => do
    let c ← lift (get "_crc" (← self_).crc)
    set_ fun r => { r with crc := some (W.crc32 d c) }
    let n ← lift (get "_stream_size" (← self_).ssize)
    set_ fun r => { r with ssize := some (n + d.length) }
    set_ fun r => { r with pos := r.pos + d.length }
    return d
/-- `readall()` of the base class (Lib/compression/_common/_streams.py:113-121) -/
def readAll : Nat → G U O B
  | 0 => raise .modelFuel
  | k + 1 => do
    let d ← readSome W 9223372036854775807
    if d = [] then return [] else return d ++ (← readAll k)
/-- `read(size)` (:581-632) -/
def rdRead (size : Int) : G U O B := if size < 0 then readAll W W.fuel else readSome W size
/-- `_rewind()` (:655-657), after that of the base class (Lib/compression/_common/_streams.py:124-128) -/
def rdRewind : G U O Unit := do
  let _ ← onPad (padSeek W.fseek 0)
  set_ fun r => { r with eof := false }
  set_ fun r => { r with pos := 0 }
  newDec W
  set_ fun r => { r with fresh := true }

/-! ### `compress` and `decompress` (:660-701) -/

/-- A time as it is given: an int or a float -/
inductive Tm | int (n : Int) | float (x : Binary64.F64)
/-- `if not 0 <= mtime < 2**32: mtime = 0`, and `int(mtime)` -/
def Tm.secs : Tm → Int
  | .int n => if 0 ≤ n ∧ n < 4294967296 then n else 0
  | .float x => if Binary64.F64.le (Binary64.F64.ofInt 0) x = true ∧ Binary64.F64.lt x (Binary64.F64.ofInt 4294967296) = true then x.truncInt else 0
def indexErr : PyExc := .indexError "index out of range"
/-- `struct.pack("<4sLBB", gzip_data, int(mtime), gzip_data[8], 255) + gzip_data[10:]` (:675-676) -/
def stamp (z : B) (time : Int) : Py B := do
  let x ← match z.drop 8 with | x :: _ => pure x | [] => .error indexErr
  let l ← pack [(.l, time), (.b, x), (.b, 255)]
  return (z.take 4 ++ List.replicate (4 - z.length) 0) ++ l ++ z.drop 10
/-- `compress(data, compresslevel, mtime=mtime)` (:660-676); `zcompress` is `zlib.compress(data, level=..., wbits=...)`, `now` is `time.time()` -/
def compress (zcompress : B → Int → Int → M U B) (now : M U Tm) (data : B) (level : Int) (mtime : Option Tm) : M U B := do
  let z ← zcompress data level 31
  let t ← match mtime with | some t => pure t | none => now
  lift (stamp z t.secs)
/-- `io.BytesIO(data).read(n)`; the state is the bytes and the place -/
def ioRead (n : Int) : M (B × Nat) B := fun s => let d := if n < 0 then s.1.drop s.2 else (s.1.drop s.2).take n.toNat; (.ok d, s.1, s.2 + d.length)
/-- `data.lstrip(b"\x00")` -/
def lstrip0 (d : B) : B := d.dropWhile (· = 0)
/-- What `decompress` asks of `zlib.decompressobj(wbits=-15)`: `decompress(d)` of a new object, and then its `eof` and `unused_data` -/
abbrev Inflate (U : Type) := B → M U (B × Bool × B)
/-- `while True` (:684-701) -/
def members (crc32 : B → Int → Int) (repr : B → T) (inflate : Inflate U) : Nat → List B → B → M U B
  | 0, _, _ => raise .modelFuel
  | k + 1, done, data => do
    let (t, (_, at_)) ← lift (match readHeader crc32 repr (data.length + 2) ioRead (data, 0) with | (.ok t, s) => .ok (t, s) | (.error e, _) => .error e)
    match t with
    | none => return done.flatten
    | some _ => do
      let (d, eof, rest) ← inflate (data.drop at_)
      if eof = false ∨ rest.length < 8 then raise ended
      if ((unle (rest.take 4) : Nat) : Int) ≠ crc32 d 0 then raise (badGz "CRC check failed")
      if ((unle ((rest.drop 4).take 4) : Nat) : Int) ≠ andI d.length 0xffffffff then raise (badGz "Incorrect length of data produced")
      members crc32 repr inflate k (done ++ [d]) (lstrip0 (rest.drop 8))
/-- `decompress(data)` (:679-701) -/
def decompress (crc32 : B → Int → Int) (repr : B → T) (inflate : Inflate U) (fuel : Nat) (data : B) : M U B := members crc32 repr inflate fuel [] data
end
end PyLean.TextLibs.Gz

import PyLean.TextLibs.Ta.Files
import PyLean.TextLibs.Gz.Read

/-!
Lib/tarfile.py:353-627, CPython 3.15.2: `_Stream`. The file, the objects of the compression modules, the clock and `os.fspath` are steps. A `while` loop takes at most `fuel` passes; one that takes more has no outcome.
-/

set_option linter.deprecated false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Ta

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)
open PyLean.TextLibs.Gz (slice sliceFrom)

/-- What `self.fileobj` is: a file, that of the caller or a `_LowLevelFile`, or a `_StreamProxy` around it -/
inductive Src (F : Type) | file (f : F) | proxy (p : Prox F)
  deriving DecidableEq
/-- The attributes; one that is not yet set is `none`. `exc` is the class in `self.exception`. -/
structure Stm (F D N : Type) where
  ext : Option Bool := none
  name : Option T := none
  mode : Option T := none
  comptype : Option T := none
  fileobj : Option (Src F) := none
  bufsize : Option Int := none
  buf : Option B := none
  pos : Option Int := none
  closed : Option Bool := none
  zlib : Bool := false
  crc : Option Int := none
  exc : Option T := none
  cmp : Option D := none
  deriving DecidableEq
/-- The outsides. `F` are files, `D` the objects that compress or decompress, `N` what `name` may be. `make` is a class or function with its arguments; `isA c e` says whether the exception `e` is of the class `c`; `imp` is an import. `write` of a file gives what is not looked at. -/
structure StW (U F D N : Type) extends FW U F where
  openF : Option N → T → M U F
  write : F → B → M U Unit
  fspath : N → M U T
  imp : T → M U Unit
  make : T → List (Option Int) → M U D
  decompress : D → B → Int → M U B
  tail : D → M U B
  needs : D → M U Bool
  compress : D → B → M U B
  flush : D → M U B
  crc32 : B → Int → Int
  isA : T → PyExc → Bool
  time : M U Num
  fuel : Nat

def noAttr (n : String) : PyExc := .named "AttributeError" s!"'_Stream' object has no attribute '{n}'"
def cmpErr (m : String) : PyExc := .named "CompressionError" m
def ordErr : PyExc := .typeError "ord() expected a character, but string of length 0 found"
section
variable {U F D N : Type}
abbrev SM (U F D N α : Type) := M (Stm F D N × U) α
/-- An attribute, or the AttributeError -/
def attr {α : Type} (n : String) (f : Stm F D N → Option α) : SM U F D N α := do match f (← self_) with | some a => return a | none => raise (noAttr n)
def aName : SM U F D N T := attr "name" (·.name)
def aMode : SM U F D N T := attr "mode" (·.mode)
def aType : SM U F D N T := attr "comptype" (·.comptype)
def aFile : SM U F D N (Src F) := attr "fileobj" (·.fileobj)
def aSize : SM U F D N Int := attr "bufsize" (·.bufsize)
def aBuf : SM U F D N B := attr "buf" (·.buf)
def aPos : SM U F D N Int := attr "pos" (·.pos)
def aCrc : SM U F D N Int := attr "crc" (·.crc)
def aCmp : SM U F D N D := attr "cmp" (·.cmp)
def aExc : SM U F D N T := attr "exception" (·.exc)
def aExt : SM U F D N Bool := attr "_extfileobj" (·.ext)
def aZlib : SM U F D N Unit := attr "zlib" fun x => if x.zlib = true then some () else none
variable (W : StW U F D N)
/-- `self.fileobj.read(n)`: with a proxy its own `read`, which changes the proxy -/
def fread (n : Int) : SM U F D N B := do
  match ← aFile with
  | .file f => low (W.read f n)
  | .proxy p => do
    match p.over with
    | some f => low (W.read f n)
    | none => do
      set_ fun s => { s with fileobj := some (.proxy { p with over := some p.fileobj }) }
      return p.buf
/-- `self.fileobj.write(b)`: a proxy has no such method. `self.fileobj.close()` -/
def fwrite (b : B) : SM U F D N Unit := do
  match ← aFile with
  | .file f => low (W.write f b)
  | .proxy _ => raise (.named "AttributeError" "'_StreamProxy' object has no attribute 'write'")
def fclose : SM U F D N Unit := do
  match ← aFile with
  | .file f => low (W.close f)
  | .proxy p => low (W.close p.fileobj)

/-- `__write(s)` (:480-487) -/
def writeRaw (s : B) : SM U F D N Unit := do
  let b ← aBuf
  set_ fun x => { x with buf := some (b ++ s) }
  loopM (fun (_ : Unit) => do
    let b ← aBuf
    let n ← aSize
    if (b.length : Int) > n then do
      fwrite W (slice b 0 n)
      set_ fun x => { x with buf := some (sliceFrom b n) }
      return .inl ()
    else return .inr ()) W.fuel ()
/-- `write(s)` (:470-478) -/
def stWrite (s : B) : SM U F D N Unit := do
  if (← aType) = cs "gz" then do
    aZlib
    let c ← aCrc
    set_ fun x => { x with crc := some (W.crc32 s c) }
  let p ← aPos
  set_ fun x => { x with pos := some (p + s.length) }
  let s ← (if (← aType) ≠ cs "tar" then (do low (W.compress (← aCmp) s)) else pure s)
  writeRaw W s
/-- `__read(size)` (:613-627): the pieces so far are joined in `t` -/
def readRaw (size : Int) : SM U F D N B := do
  let t ← loopM (fun (t : B) => do
    if (t.length : Int) < size then do
      let b ← fread W (← aSize)
      if b = [] then return .inr t else return .inl (t ++ b)
    else return .inr t) W.fuel (← aBuf)
  set_ fun x => { x with buf := some (sliceFrom t size) }
  return slice t 0 size
/-- `try: ... except self.exception as e: raise ReadError("invalid compressed data") from e` (:586-590, :601-604) -/
def guarded (m : SM U F D N B) : SM U F D N B := tryX m fun e => some (do if W.isA (← aExc) e = true then raise (readErr "invalid compressed data") else raise e)
/-- One pass of `while c < size` (:576-609); `t` is the join of the list, and `c` its length -/
def stPass (size : Int) (t : B) : SM U F D N (B ⊕ B) := do
  if ¬(t.length : Int) < size then return .inr t
  else if (← aType) = cs "gz" then do
    let b ← aBuf
    let cbuf ← (if b ≠ [] then (do set_ fun x => { x with buf := some [] }; pure b) else do fread W (← aSize))
    if cbuf = [] then return .inr t
    else do
      let d ← guarded W (do
        let d ← low (W.decompress (← aCmp) cbuf (size - t.length))
        let r ← low (W.tail (← aCmp))
        set_ fun x => { x with buf := some r }
        return d)
      return .inl (t ++ d)
  else do
    let need ← low (W.needs (← aCmp))
    let cbuf ← (if need = true then (do fread W (← aSize)) else pure [])
    if need = true ∧ cbuf = [] then return .inr t
    else do return .inl (t ++ (← guarded W (do low (W.decompress (← aCmp) cbuf (size - t.length)))))
/-- `_read(size)` (:568-611) -/
def readIn (size : Int) : SM U F D N B := do
  if (← aType) = cs "tar" then readRaw W size else loopM (stPass W size) W.fuel []
/-- `read(size)` (:561-566); the AssertionError has no arguments -/
def stRead (size : Option Int) : SM U F D N B := do
  match size with
  | none => raise (.assertionError "")
  | some n => do
    let b ← readIn W n
    let p ← aPos
    set_ fun x => { x with pos := some (p + b.length) }
    return b
/-- `tell()` (:541-544) -/
def stTell : SM U F D N Int := aPos
/-- `for i in range(blocks)` (:552-555) -/
def seekGo : Nat → SM U F D N Unit
  | 0 => return ()
  | n + 1 => do if (← stRead W (some (← aSize))) = [] then return () else seekGo n
/-- `seek(pos)` (:546-559) -/
def stSeek (pos : Int) : SM U F D N Int := do
  let p ← aPos
  if pos - p ≥ 0 then do
    let p ← aPos
    let n ← aSize
    if n = 0 then raise (.zeroDivisionError "division by zero")
    else do
      seekGo W ((pos - p).fdiv n).toNat
      let _ ← stRead W (some ((pos - p).fmod n))
  else raise (.named "StreamError" "seeking backwards is not allowed")
  aPos

/-! ### gzip headers -/

def ordB (b : B) : Py Int := match b with | [x] => .ok x | b => .error (.typeError s!"ord() expected a character, but string of length {b.length} found")
/-- `while True: s = self.__read(1); if not s or s == NUL: break` -/
def skipNull : SM U F D N Unit := loopM (fun (_ : Unit) => do
  let s ← readRaw W 1
  if s = [] ∨ s = [0] then return .inr () else return .inl ()) W.fuel ()
/-- `if c: m` -/
def when_ (c : Prop) [Decidable c] (m : SM U F D N Unit) : SM U F D N Unit := if c then m else pure ()
/-- `_init_read_gz()` (:511-539) -/
def initReadGz : SM U F D N Unit := do
  aZlib
  let d ← low (W.make (cs "zlib.decompressobj") [some (-15)])
  set_ fun x => { x with cmp := some d }
  let b ← readRaw W 2
  when_ (b ≠ [31, 139]) (raise (readErr "not a gzip file"))
  let b ← readRaw W 1
  when_ (b ≠ [8]) (raise (cmpErr "unsupported compression method"))
  let flag ← lift (ordB (← readRaw W 1))
  let _ ← readRaw W 6
  when_ (Zf.bit flag 2 = true) (do
    let a ← lift (ordB (← readRaw W 1))
    let b ← lift (ordB (← readRaw W 1))
    let _ ← readRaw W (a + 256 * b))
  when_ (Zf.bit flag 3 = true) (skipNull W)
  when_ (Zf.bit flag 4 = true) (skipNull W)
  when_ (Zf.bit flag 1 = true) (do let _ ← readRaw W 2)
/-- `0 <= mtime < 2**32` -/
def in32 : Num → Py Bool
  | .int n => .ok (decide (0 ≤ n ∧ n < 2 ^ 32))
  | .float x => .ok (Binary64.F64.le (Binary64.F64.ofInt 0) x && Binary64.F64.lt x (Binary64.F64.ofInt (2 ^ 32)))
  | .none => .error (.typeError "'<=' not supported between instances of 'int' and 'NoneType'")
/-- What stands behind the last `/` -/
def baseName (t : T) : T := (t.reverse.takeWhile (· ≠ 47)).reverse
/-- `_init_write_gz(compresslevel, mtime)` (:447-468) -/
def initWriteGz (level : Option Int) (mtime : Num) : SM U F D N Unit := do
  aZlib
  let d ← low (W.make (cs "zlib.compressobj") [level, some 8, some (-15), some 8, some 0])
  set_ fun x => { x with cmp := some d }
  let mtime ← (if mtime = .none then low W.time else pure mtime)
  let ok ← lift (in32 mtime)
  let mtime := if ok = true then mtime else .int 0
  let stamp ← lift (do Zf.pack [(.l, ← mtime.toInt)])
  writeRaw W ([31, 139, 8, 8] ++ stamp ++ [2, 255])
  let n ← aName
  when_ (n.drop (n.length - 3) = cs ".gz") (do
    let n ← aName
    set_ fun x => { x with name := some (n.take (n.length - 3)) })
  let n ← aName
  set_ fun x => { x with name := some (baseName n) }
  let n ← aName
  writeRaw W (n.map (fun c => if c < 256 then c else 63) ++ [0])

/-! ### Life of the object -/

structure StArgs (F N : Type) where
  name : Option N
  mode : T
  comptype : T
  fileobj : Option F
  bufsize : Int
  level : Option Int
  preset : Option Int
  mtime : Num
/-- `try: import ... except ImportError: raise CompressionError(...) from None` -/
def import_ (m : T) (msg : String) : SM U F D N Unit := tryX (low (W.imp m)) fun e => if W.isA (cs "ImportError") e = true then some (raise (cmpErr msg)) else none
/-- `self.cmp = ...` and, to read, `self.exception = ...` -/
def codec (mode : T) (dec exc enc : T) (args : List (Option Int)) : SM U F D N Unit := do
  if mode = cs "r" then do
    let d ← low (W.make dec [])
    set_ fun x => { x with cmp := some d }
    set_ fun x => { x with exc := some exc }
  else do
    let d ← low (W.make enc args)
    set_ fun x => { x with cmp := some d }
/-- The body of the `try` (:393-435) -/
def initTry (a : StArgs F N) (ct : T) : SM U F D N Unit := do
  if ct = cs "gz" then do
    import_ W (cs "zlib") "zlib module is not available"
    set_ fun x => { x with zlib := true }
    set_ fun x => { x with crc := some (W.crc32 [] 0) }
    if a.mode = cs "r" then do
      set_ fun x => { x with exc := some (cs "zlib.error") }
      initReadGz W
    else initWriteGz W a.level a.mtime
  else if ct = cs "bz2" then do
    import_ W (cs "bz2") "bz2 module is not available"
    codec W a.mode (cs "bz2.BZ2Decompressor") (cs "OSError") (cs "bz2.BZ2Compressor") [a.level]
  else if ct = cs "xz" then do
    import_ W (cs "lzma") "lzma module is not available"
    codec W a.mode (cs "lzma.LZMADecompressor") (cs "lzma.LZMAError") (cs "lzma.LZMACompressor") [a.preset]
  else if ct = cs "zst" then do
    import_ W (cs "compression.zstd") "compression.zstd module is not available"
    codec W a.mode (cs "zstd.ZstdDecompressor") (cs "zstd.ZstdError") (cs "zstd.ZstdCompressor") []
  else if ct ≠ cs "tar" then raise (cmpErr (Zf.str (cs "unknown compression type " ++ UnicodeObj.unicodeRepr ct)))
/-- `except: ...; raise` (:437-441) -/
def orClose (m : SM U F D N Unit) : SM U F D N Unit := tryX m fun e => some (do
  if (← aExt) = false then fclose W
  set_ fun x => { x with closed := some true }
  raise e)
/-- `__init__` (:365-441) -/
def stInit (a : StArgs F N) : SM U F D N Unit := do
  set_ fun x => { x with ext := some true }
  let f ← (match a.fileobj with
    | some f => pure f
    | none => do
      let f ← low (W.openF a.name a.mode)
      set_ fun x => { x with ext := some false }
      pure f)
  let (src, ct) ← (if a.comptype = cs "*" then (do
      let p ← low (pxInit W.toFW f)
      pure (Src.proxy p, compType p.buf)) else pure (Src.file f, a.comptype))
  let name ← (match a.name with | some n => low (W.fspath n) | none => pure [])
  set_ fun x => { x with name := some name }
  set_ fun x => { x with mode := some a.mode }
  set_ fun x => { x with comptype := some ct }
  set_ fun x => { x with fileobj := some src }
  set_ fun x => { x with bufsize := some a.bufsize }
  set_ fun x => { x with buf := some [] }
  set_ fun x => { x with pos := some 0 }
  set_ fun x => { x with closed := some false }
  orClose W (initTry W a ct)
/-- `if self.mode == "w" and self.comptype != "tar"` (:497-498) and `if self.mode == "w" and self.buf` (:500-505) -/
def takeRest : SM U F D N Unit := do
  if (← aMode) = cs "w" then
    if (← aType) ≠ cs "tar" then do
      let b ← aBuf
      let t ← low (W.flush (← aCmp))
      set_ fun x => { x with buf := some (b ++ t) }
def writeRest : SM U F D N Unit := do
  if (← aMode) = cs "w" then
    if (← aBuf) ≠ [] then do
      fwrite W (← aBuf)
      set_ fun x => { x with buf := some [] }
      if (← aType) = cs "gz" then do
        fwrite W (← lift (Zf.pack [(.l, ← aCrc)]))
        fwrite W (← lift (Zf.pack [(.l, Zf.andI (← aPos) 0xffffffff)]))
/-- `close()` (:489-509) -/
def stClose : SM U F D N Unit := do
  if (← attr "closed" (·.closed)) = true then return ()
  else do
    set_ fun x => { x with closed := some true }
    finallyX (do takeRest W; writeRest W) (do if (← aExt) = false then fclose W)
/-- `__del__()` (:443-445) -/
def stDel : SM U F D N Unit := do
  match (← self_).closed with
  | some false => stClose W
  | _ => return ()
end
end PyLean.TextLibs.Ta

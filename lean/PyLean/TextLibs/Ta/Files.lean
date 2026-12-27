import PyLean.TextLibs.Ta.Obj

/-!
Lib/tarfile.py:327-351, 629-775, CPython 3.15.2: `_LowLevelFile`, `_StreamProxy`, `_FileInFile` and `ExFileObject`.
-/

set_option linter.deprecated false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Ta

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)

/-! ### `_LowLevelFile` (:327-351) -/

/-- `os.open(name, flags, mode)`, `os.close`, `os.read`, `os.write` (how many bytes it has written) and the numbers of `os`; `binary` is `os.O_BINARY` where that is there. -/
structure OsW (U N : Type) where
  openF : N → Int → Int → M U Int
  close : Int → M U Unit
  read : Int → Int → M U B
  write : Int → B → M U Int
  rdonly : Int
  wronly : Int
  creat : Int
  trunc : Int
  binary : Option Int
section
variable {U N : Type} (W : OsW U N)
/-- The only attribute; none until it is set -/
abbrev Llf := Option Int
def noFd : PyExc := .named "AttributeError" "'_LowLevelFile' object has no attribute 'fd'"
def fd : M (Llf × U) Int := do match ← self_ with | some n => return n | none => raise noFd
/-- `__init__(name, mode)` (:335-342) -/
def llInit (name : N) (mode : T) : M (Llf × U) Unit := do
  let flags ← lift (if mode = cs "r" then .ok W.rdonly else if mode = cs "w" then .ok (Zf.orI (Zf.orI W.wronly W.creat) W.trunc) else .error (.keyError (Zf.str (UnicodeObj.unicodeRepr mode))))
  let flags := match W.binary with | some b => Zf.orI flags b | none => flags
  let n ← low (W.openF name flags 438)
  set_ fun _ => some n
/-- `close()` (:344-345), `read(size)` (:347-348), `write(s)` (:350-351), which gives None -/
def llClose : M (Llf × U) Unit := do low (W.close (← fd))
def llRead (size : Int) : M (Llf × U) B := do low (W.read (← fd) size)
def llWrite (s : B) : M (Llf × U) Unit := do let _ ← low (W.write (← fd) s)
end

/-! ### `_StreamProxy` (:630-656) -/

/-- `over` is the attribute `read` of the object itself, which hides the method: `fileobj.read` of this file. -/
structure Prox (F : Type) where
  fileobj : F
  buf : B
  over : Option F := none
  deriving DecidableEq
/-- `read(size)` and `close()` of a file -/
structure FW (U F : Type) where
  read : F → Int → M U B
  close : F → M U Unit
section
variable {U F : Type} (W : FW U F)
/-- `__init__(fileobj)` (:635-637) -/
def pxInit (f : F) : M U (Prox F) := do return { fileobj := f, buf := ← W.read f 512 }
/-- `read(size)` (:639-641): the method -/
def pxRead (_size : Int) : M (Prox F × U) B := do
  set_ fun p => { p with over := some p.fileobj }
  return (← self_).buf
/-- `proxy.read(size)`: the attribute of the object if there is one, else the method -/
def pxCall (size : Int) : M (Prox F × U) B := do match (← self_).over with | some f => low (W.read f size) | none => pxRead size
/-- `getcomptype()` (:643-653) -/
def compType (buf : B) : T :=
  if [31, 139, 8].isPrefixOf buf = true then cs "gz"
  else if buf.take 3 = [66, 90, 104] ∧ (buf.drop 4).take 6 = [49, 65, 89, 38, 83, 89] then cs "bz2"
  else if [93, 0, 0, 128].isPrefixOf buf = true ∨ [253, 55, 122, 88, 90].isPrefixOf buf = true then cs "xz"
  else if [40, 181, 47, 253].isPrefixOf buf = true then cs "zst"
  else cs "tar"
def pxType : M (Prox F × U) T := do return compType (← self_).buf
/-- `close()` (:655-656) -/
def pxClose : M (Prox F × U) Unit := do low (W.close (← self_).fileobj)
end

/-! ### `_FileInFile` (:662-767) -/

/-- A block of the map: whether it is data, its first place and the one behind it, and where it stands in the archive -/
structure Blk where
  data : Bool
  start : Int
  stop : Int
  at_ : Option Int
  deriving DecidableEq, Inhabited
structure Fif (F N : Type) where
  fileobj : F
  offset : Int
  size : Int
  position : Int
  name : N
  closed : Bool
  index : Nat
  map : List Blk
  deriving DecidableEq
/-- `for offset, size in blockinfo` (:684-689), with `lastpos`, `realpos` and the map so far; and what is behind the last block (:690-691) -/
def mapGo (size : Int) : List (Int × Int) → Int → Int → List Blk → List Blk
  | [], lastpos, _, m => if lastpos < size then m ++ [⟨false, lastpos, size, none⟩] else m
  | (offset, n) :: r, lastpos, realpos, m =>
    let m := if offset > lastpos then m ++ [⟨false, lastpos, offset, none⟩] else m
    mapGo size r (offset + n) (realpos + n) (m ++ [⟨true, offset, offset + n, some realpos⟩])
/-- `__init__(fileobj, offset, size, name, blockinfo)` (:668-691) -/
def fifInit {F N : Type} (f : F) (offset size : Int) (name : N) (blockinfo : Option (List (Int × Int))) : Fif F N :=
  { fileobj := f, offset, size, position := 0, name, closed := false, index := 0, map := mapGo size (blockinfo.getD [(0, size)]) 0 offset [] }
/-- `seekable()`, `seek(place)` and `read(n)` of a file -/
structure SW (U F : Type) where
  seekable : F → M U Bool
  seek : F → Int → M U Unit
  read : F → Int → M U B
section
variable {U F N : Type} (W : SW U F)
abbrev FM (U F N α : Type) := M (Fif F N × U) α
/-- `flush()` (:693-694), `mode` (:697-698), `readable()` (:700-701), `writable()` (:703-704): constant bodies -/
def fifFlush : FM U F N Unit := pure ()
def fifMode : FM U F N T := return cs "rb"
def fifReadable : FM U F N Bool := return true
def fifWritable : FM U F N Bool := return false
/-- `seekable()` (:706-707), `tell()` (:709-712) -/
def fifSeekable : FM U F N Bool := do low (W.seekable (← self_).fileobj)
def fifTell : FM U F N Int := do return (← self_).position
/-- `seek(position, whence)` (:714-728) -/
def fifSeek (position whence : Int) : FM U F N Int := do
  let s ← self_
  if whence = 0 then set_ fun s => { s with position := min (max position 0) s.size }
  else if whence = 1 then
    if position < 0 then set_ fun s => { s with position := max (s.position + position) 0 }
    else set_ fun s => { s with position := min (s.position + position) s.size }
  else if whence = 2 then set_ fun s => { s with position := max (min (s.size + position) s.size) 0 }
  else raise (.valueError "Invalid argument")
  return (← self_).position
def readErr (m : String) : PyExc := .named "ReadError" m
def listErr : PyExc := .indexError "list index out of range"
/-- `while True` (:740-748): the block with the position in it, from `map_index` on and then from the start. Two times the map is more than enough; a position in no block has no outcome. -/
def fifFind : Nat → FM U F N Blk
  | 0 => raise .modelFuel
  | n + 1 => do
    let s ← self_
    match s.map[s.index]? with
    | none => raise listErr
    | some b =>
      if b.start ≤ s.position ∧ s.position < b.stop then return b
      else do
        set_ fun s => { s with index := s.index + 1 }
        if (← self_).index = s.map.length then set_ fun s => { s with index := 0 }
        fifFind n
/-- One pass of `while size > 0` (:739-758) with what is still to be read -/
def fifPass (size : Int) (buf : B) : FM U F N (Int × B) := do
  let b ← fifFind (2 * (← self_).map.length + 1)
  let s ← self_
  let length := min size (b.stop - s.position)
  let buf ← (if b.data = true then (do
      low (W.seek s.fileobj (b.at_.getD 0 + (s.position - b.start)))
      let d ← low (W.read s.fileobj length)
      if (d.length : Int) ≠ length then raise (readErr "unexpected end of data") else pure (buf ++ d))
    else pure (buf ++ List.replicate length.toNat 0))
  set_ fun s => { s with position := s.position + length }
  return (size - length, buf)
def fifLoop : Nat → Int → B → FM U F N B
  | 0, _, _ => raise .modelFuel
  | n + 1, size, buf => if 0 < size then do
      let r ← fifPass W size buf
      fifLoop n r.1 r.2
    else return buf
/-- `read(size)` (:730-759); each pass takes at least 1 from the size. -/
def fifRead (size : Option Int) : FM U F N B := do
  let s ← self_
  let n := match size with | none => s.size - s.position | some n => min n (s.size - s.position)
  fifLoop W (n.toNat + 1) n []
/-- `readinto(b)` (:761-764) for a buffer with the bytes `b`: how many, and the buffer after it -/
def fifInto (b : B) : FM U F N (Int × B) := do
  let buf ← fifRead W (some b.length)
  return (buf.length, buf ++ b.drop buf.length)
/-- `close()` (:766-767) -/
def fifClose : FM U F N Unit := set_ fun s => { s with closed := true }
end

/-! ### `ExFileObject` (:770-775) -/

/-- `__init__(tarfile, tarinfo)`: the `_FileInFile` is made of the file of the archive and `offset_data`, `size`, `name` and `sparse` of the member, and `super().__init__` gets it. `buffered` is `io.BufferedReader.__init__`, any step. -/
def exInit {U F N : Type} (buffered : Fif F N → M U Unit) (fileobj : F) (offsetData size : Int) (name : N) (sparse : Option (List (Int × Int))) : M U Unit := buffered (fifInit fileobj offsetData size name sparse)

/-! ### The errors of the filters (:782-820) -/

/-- An exception of tarfile with its attributes `tarinfo` and `_path`; `args` is the one text. -/
structure FErr (I : Type) where
  cls : String
  tarinfo : I
  path : Option T
  msg : T
  deriving DecidableEq
/-- `__init__` of AbsolutePathError (:787-789), SpecialFileError (:799-801), AbsoluteLinkError (:804-806); the name is `tarinfo.name`. -/
def absPathErr {I : Type} (i : I) (name : T) : FErr I := ⟨"AbsolutePathError", i, none, cs "member " ++ UnicodeObj.unicodeRepr name ++ cs " has an absolute path"⟩
def specialErr {I : Type} (i : I) (name : T) : FErr I := ⟨"SpecialFileError", i, none, UnicodeObj.unicodeRepr name ++ cs " is a special file"⟩
def absLinkErr {I : Type} (i : I) (name : T) : FErr I := ⟨"AbsoluteLinkError", i, none, UnicodeObj.unicodeRepr name ++ cs " is a link to an absolute path"⟩
/-- `__init__` of OutsideDestinationError (:792-796), LinkOutsideDestinationError (:809-813), LinkFallbackError (:816-820) -/
def outsideErr {I : Type} (i : I) (name path : T) : FErr I := ⟨"OutsideDestinationError", i, some path, UnicodeObj.unicodeRepr name ++ cs " would be extracted to " ++ UnicodeObj.unicodeRepr path ++ cs ", " ++ cs "which is outside the destination"⟩
def linkOutErr {I : Type} (i : I) (name path : T) : FErr I := ⟨"LinkOutsideDestinationError", i, some path, UnicodeObj.unicodeRepr name ++ cs " would link to " ++ UnicodeObj.unicodeRepr path ++ cs ", " ++ cs "which is outside the destination"⟩
def fallbackErr {I : Type} (i : I) (name path : T) : FErr I := ⟨"LinkFallbackError", i, some path, cs "link " ++ UnicodeObj.unicodeRepr name ++ cs " would be extracted as a " ++ cs "copy of " ++ UnicodeObj.unicodeRepr path ++ cs ", which was rejected"⟩
end PyLean.TextLibs.Ta

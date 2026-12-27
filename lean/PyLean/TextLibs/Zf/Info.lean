import PyLean.TextLibs.Zf.Base

/-!
Lib/zipfile/__init__.py:202-232, 404-697, CPython 3.15.2: the extra fields, names, and `ZipInfo`. A method of a ZipInfo is a program over the object with all its slots; where something outside is called, over the object and the outside.
-/

set_option linter.deprecated false
namespace PyLean.TextLibs.Zf

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb
open PyLean.TextLibs.Wv (B le unle low self_ set_)

/-! ### `_Extra` (:202-232) -/

/-- An `_Extra`: its bytes and `id` -/
structure Extra where
  val : B
  id : Option Int
  deriving DecidableEq
/-- `_Extra(val, id)`: `__new__` takes the bytes, `__init__` sets `id` -/
def extraNew (val : B) (_id : Option Int) : B := val
def extraInit (self : Extra) (_val : B) (id : Option Int) : Extra := { self with id := id }
def mkExtra (val : B) (id : Option Int) : Extra := extraInit ⟨extraNew val id, none⟩ val id
/-- `_Extra.read_one(raw)` -/
def readOne (raw : B) : Extra × B :=
  let d := raw.take 4
  let (xid, xlen) := if d.length = 4 then (some ((unle (d.take 2) : Nat) : Int), unle (d.drop 2)) else (none, 0)
  (mkExtra (raw.take (4 + xlen)) xid, raw.drop (4 + xlen))
/-- `_Extra.split(data)`: the generator at its end, at most `n` items -/
def splitN : Nat → B → List Extra
  | 0, _ => []
  | n + 1, rest => if rest = [] then [] else (readOne rest).1 :: splitN n (readOne rest).2
def split (data : B) : List Extra := splitN data.length data
/-- `_Extra.strip(data, xids)` -/
def keep (xids : List Int) (ex : Extra) : Bool := match ex.id with | none => true | some i => !xids.contains i
def strip (data : B) (xids : List Int) : B := (((split data).filter (keep xids)).map (·.val)).flatten

/-! ### `_sanitize_filename` (:404-420) -/

def replaceC (a b : Nat) (s : T) : T := s.map fun c => if c = a then b else c
/-- `null_byte = filename.find(chr(0)); if null_byte >= 0: filename = filename[0:null_byte]` -/
def beforeNul (s : T) : T := match s.findIdx? (· == 0) with | some i => s.take i | none => s
def sanitize (o : Os) (s : T) : T :=
  let s := beforeNul s
  let s := if o.sep ≠ 47 ∧ s.contains o.sep = true then replaceC o.sep 47 s else s
  match o.alt with
  | some a => if a ≠ 47 ∧ s.contains a = true then replaceC a 47 s else s
  | none => s

/-! ### `ZipInfo` (:422-697) -/

/-- A ZipInfo with the slots of :427-447. `headerOffset`, `crc` and `rawTime` are none as long as nobody has set them; `compress_level` and `_end_offset` can be None. -/
structure Info where
  orig : T := []
  name : T := []
  date : List Int := []
  ctype : Int := 0
  level : Option Int := none
  comment : B := []
  extra : B := []
  csys : Int := 0
  cver : Int := 0
  ever : Int := 0
  reserved : Int := 0
  flags : Int := 0
  volume : Int := 0
  iattr : Int := 0
  eattr : Int := 0
  headerOffset : Option Int := none
  crc : Option Int := none
  csize : Int := 0
  fsize : Int := 0
  rawTime : Option Int := none
  endOffset : Option Int := none
  deriving DecidableEq

def before1980 : PyExc := .valueError "ZIP does not support timestamps before 1980"
def shortTuple : PyExc := .indexError "tuple index out of range"
def noSlot (n : String) : PyExc := .named "AttributeError" s!"'zipfile.ZipInfo' object has no attribute '{n}'"

/-- `ZipInfo.__init__` (:450-482), on an object with any slots -/
def initInfo {U : Type} (o : Os) (filename : T) (date : List Int) : M (Info × U) Unit := do
  set_ fun z => { z with orig := filename }
  let filename := sanitize o filename
  set_ fun z => { z with name := filename }
  set_ fun z => { z with date := date }
  match date with
  | [] => raise shortTuple
  | y :: _ =>
    if y < 1980 then raise before1980
    set_ fun z => { z with ctype := 0, level := none, comment := [], extra := [] }
    if o.win = true then set_ fun z => { z with csys := 0 } else set_ fun z => { z with csys := 3 }
    set_ fun z => { z with cver := 20, ever := 20, reserved := 0, flags := 0, volume := 0, iattr := 0, eattr := 0, csize := 0, fsize := 0, endOffset := none }

/-- `_compresslevel`, the property and its setter (:489-494) -/
def getLevel {U : Type} : M (Info × U) (Option Int) := do return (← self_).level
def setLevel {U : Type} (v : Option Int) : M (Info × U) Unit := set_ fun z => { z with level := v }

/-- `ZipInfo.is_dir` (:687-697) -/
def endsWith (s : T) (c : Nat) : Bool := s.getLast? == some c
def isDir (o : Os) (z : Info) : Bool :=
  if endsWith z.name 47 = true then true else match o.alt with
    | some a => endsWith z.name o.sep || endsWith z.name a
    | none => false

def compressorNames : List (Int × String) :=
  [(0, "store"), (1, "shrink"), (2, "reduce"), (3, "reduce"), (4, "reduce"), (5, "reduce"), (6, "implode"), (7, "tokenize"), (8, "deflate"), (9, "deflate64"), (10, "implode"), (12, "bzip2"), (14, "lzma"), (18, "terse"), (19, "lz77"), (93, "zstd"), (97, "wavpack"), (98, "ppmd")]
def methodName (t : Int) : T := match compressorNames.lookup t with | some n => cs n | none => dec t
/-- `'%#x' % n` for `n` from 0 to 0xFFFF -/
def hexX (n : Int) : T := cs "0x" ++ hexN n.toNat
/-- `ZipInfo.__repr__` (:496-516); `cls` is `self.__class__.__name__`, `mode` is `stat.filemode` -/
def reprInfo (o : Os) (cls : T) (mode : Int → T) (z : Info) : T :=
  let r := [cs "<" ++ cls ++ cs " filename=" ++ UnicodeObj.unicodeRepr z.name]
  let r := if z.ctype ≠ 0 then r ++ [cs " compress_type=" ++ methodName z.ctype] else r
  let hi := z.eattr / 65536
  let lo := andI z.eattr 0xFFFF
  let r := if hi ≠ 0 then r ++ [cs " filemode=" ++ UnicodeObj.unicodeRepr (mode hi)] else r
  let r := if lo ≠ 0 then r ++ [cs " external_attr=" ++ hexX lo] else r
  let isdir := isDir o z
  let r := if isdir = false ∨ z.fsize ≠ 0 then r ++ [cs " file_size=" ++ dec z.fsize] else r
  let r := if (isdir = false ∨ z.csize ≠ 0) ∧ (z.ctype ≠ 0 ∨ z.fsize ≠ z.csize) then r ++ [cs " compress_size=" ++ dec z.csize] else r
  (r ++ [cs ">"]).flatten

/-- `ZipInfo._encodeFilenameFlags` (:568-576) -/
def encodeName (z : Info) : Py (B × Int) :=
  match (if bit z.flags 11 = true then encAscii z.name else encCp437 z.name) with
  | some b => .ok (b, andI z.flags (notI (2 ^ 11)))
  | none => do let b ← encUtf8 z.name; return (b, orI z.flags (2 ^ 11))

def ZIP64_LIMIT : Int := 2 ^ 31 - 1
def sigLocal : B := [80, 75, 3, 4]
/-- The least version for a method: `minv` if the method asks for no more -/
def minVersion (ctype minv : Int) : Int := if ctype = 12 then max 46 minv else if ctype = 14 then max 63 minv else if ctype = 93 then max 63 minv else minv
/-- `dosdate` and `dostime` (:525-527) -/
def dosStamp : List Int → Py (Int × Int)
  | y :: mo :: d :: h :: mi :: s :: _ => .ok (orI (orI ((y - 1980) * 2 ^ 9) (mo * 2 ^ 5)) d, orI (orI (h * 2 ^ 11) (mi * 2 ^ 5)) (s / 2))
  | _ => .error shortTuple
/-- `CRC`, `compress_size` and `file_size` (:528-534) -/
def headerSizes (z : Info) : Py (Int × Int × Int) :=
  if bit z.flags 3 = true then .ok (0, 0, 0) else match z.crc with
    | none => .error (noSlot "CRC")
    | some c => .ok (c, z.csize, z.fsize)
/-- `extra`, `compress_size`, `file_size` and `min_version` after `if zip64:` (:543-549) -/
def zip64Extra (big : Bool) (extra : B) (csize fsize : Int) : Py (B × Int × Int × Int) :=
  if big = true then (pack [(.h, 1), (.h, 16), (.q, fsize), (.q, csize)]).map fun x => (extra ++ x, 0xffffffff, 0xffffffff, 45) else .ok (extra, csize, fsize, 0)
/-- `ZipInfo.FileHeader(zip64)` (:518-566) -/
def fileHeader {U : Type} (zip64 : Option Bool) : M (Info × U) B := do
  let z ← self_
  let (date, time) ← Wv.lift (dosStamp z.date)
  let (crc, csize, fsize) ← Wv.lift (headerSizes z)
  let zip64 := zip64.getD (decide (fsize > ZIP64_LIMIT ∨ csize > ZIP64_LIMIT))
  let (extra, csize, fsize, minv) ← Wv.lift (zip64Extra zip64 z.extra csize fsize)
  let minv := minVersion z.ctype minv
  set_ fun z => { z with ever := max minv z.ever }
  set_ fun z => { z with cver := max minv z.cver }
  let z ← self_
  let (name, flags) ← Wv.lift (encodeName z)
  let head ← Wv.lift (pack [(.b, z.ever), (.b, z.reserved), (.h, flags), (.h, z.ctype), (.h, time), (.h, date), (.l, crc), (.l, csize), (.l, fsize), (.h, name.length), (.h, extra.length)])
  return sigLocal ++ head ++ name ++ extra

/-! ### `ZipInfo._decodeExtra` (:578-621) -/

def noField (f : String) : PyExc := badZip s!"Corrupt zip64 extra field. {f} not found."
section
variable {U : Type}
/-- `field = unpack('<Q', data[:8])` -/
def take64 (data : B) (field : String) : M (Info × U) (Int × B) := if (data.take 8).length = 8 then pure ((unle (data.take 8) : Nat), data.drop 8) else raise (noField field)
/-- `if <need>: self.<slot>, = unpack('<Q', data[:8]); data = data[8:]` -/
def place (need : Info → Bool) (set : Info → Int → Info) (field : String) (data : B) : M (Info × U) B := do
  if need (← self_) = true then
    let (n, data) ← take64 data field
    set_ fun z => set z n
    return data
  return data
def lastPlace (data : B) : M (Info × U) Unit := do
  let z ← self_
  match z.headerOffset with
  | none => raise (noSlot "header_offset")
  | some h => if h = 0xFFFFFFFF then (do
      let (n, _) ← take64 data "Header offset"
      set_ fun z => { z with headerOffset := some (n : Int) }) else pure ()
/-- The field 0x0001 (:586-602) -/
def zip64Field (data : B) : M (Info × U) Unit := do
  let data ← place (fun z => decide (z.fsize = 0xFFFFFFFFFFFFFFFF ∨ z.fsize = 0xFFFFFFFF)) (fun z n => { z with fsize := n }) "File size" data
  let data ← place (fun z => decide (z.csize = 0xFFFFFFFF)) (fun z n => { z with csize := n }) "Compress size" data
  lastPlace data
def emptyPath : T := cs "Empty unicode path extra field (0x7075)"
/-- The field 0x7075 (:603-619); `warn` is `warnings.warn` with `stacklevel=2` -/
def pathField (o : Os) (warn : T → M U Unit) (nameCrc : Int) (data : B) : M (Info × U) Unit :=
  if (data.take 5).length = 5 then
    if unle (data.take 1) = 1 ∧ ((unle ((data.drop 1).take 4) : Nat) : Int) = nameCrc then
      match decUtf8 (data.drop 5) with
      | .ok n => if n ≠ [] then set_ fun z => { z with name := sanitize o n } else low (warn emptyPath)
      | .error _ => raise (badZip "Corrupt unicode path extra field (0x7075): invalid utf-8 bytes")
    else pure ()
  else raise (badZip "Corrupt unicode path extra field (0x7075)")
def corruptExtra (tp ln : Nat) : PyExc := badZip (str (cs "Corrupt extra field " ++ hex4 tp ++ cs " (size=" ++ dec ln ++ cs ")"))
def decodeLoop (o : Os) (warn : T → M U Unit) (nameCrc : Int) : Nat → B → M (Info × U) Unit
  | 0, _ => raise .modelFuel
  | n + 1, extra =>
    if 4 ≤ extra.length then do
      let tp := unle (extra.take 2)
      let ln := unle ((extra.drop 2).take 2)
      if ln + 4 > extra.length then raise (corruptExtra tp ln)
      if tp = 1 then zip64Field ((extra.take (ln + 4)).drop 4)
      else if tp = 0x7075 then pathField o warn nameCrc ((extra.take (ln + 4)).drop 4)
      decodeLoop o warn nameCrc n (extra.drop (ln + 4))
    else pure ()
def decodeExtra (o : Os) (warn : T → M U Unit) (nameCrc : Int) : M (Info × U) Unit := do
  let z ← self_
  decodeLoop o warn nameCrc (z.extra.length + 1) z.extra
end

/-! ### `ZipInfo.from_file` and `_for_archive` (:624-685) -/

/-- What `from_file` asks: `P` is the type of names of files, `Mt` that of `st_mtime` -/
structure FromW (U P Mt : Type) where
  isPathLike : P → Bool
  fspath : P → M U P
  /-- `os.stat(p)`: st_mode, st_mtime, st_size -/
  stat : P → M U (Nat × Mt × Int)
  /-- `time.localtime(t)`, all its items -/
  localtime : Mt → M U (List Int)
  /-- a name as text, for `arcname = filename` -/
  text : P → T
  /-- `os.path.splitdrive(s)[1]`, `os.path.normpath(s)` -/
  dropDrive : T → M U T
  normpath : T → M U T
/-- `while arcname[0] in (os.sep, os.altsep): arcname = arcname[1:]` -/
def dropSeps (o : Os) : T → Py T
  | [] => .error (.indexError "string index out of range")
  | c :: r => if c = o.sep ∨ some c = o.alt then dropSeps o r else .ok (c :: r)
def isDirMode (m : Nat) : Bool := (m &&& 0o170000) = 0o040000
def clampDate (strict : Bool) (d : List Int) : Py (List Int) :=
  if strict = true then .ok d else match d with
    | [] => .error shortTuple
    | y :: _ => if y < 1980 then .ok [1980, 1, 1, 0, 0, 0] else if y > 2107 then .ok [2107, 12, 31, 23, 59, 59] else .ok d
section
variable {U P Mt : Type}
/-- `ZipInfo.from_file(filename, arcname, strict_timestamps=strict)`, with `cls` the class ZipInfo -/
def fromFile (o : Os) (W : FromW U P Mt) (filename : P) (arcname : Option T) (strict : Bool) : M U Info := do
  let filename ← if W.isPathLike filename = true then W.fspath filename else pure filename
  let (mode, mtime, size) ← W.stat filename
  let isdir := isDirMode mode
  let date ← W.localtime mtime
  let date ← Wv.lift (clampDate strict (date.take 6))
  let arcname := arcname.getD (W.text filename)
  let arcname ← W.normpath (← W.dropDrive arcname)
  let arcname ← Wv.lift (dropSeps o arcname)
  let arcname := if isdir = true then arcname ++ [47] else arcname
  let ((), z) ← Wv.within ({} : Info) (initInfo o arcname date)
  let z := { z with eattr := (mode &&& 0xFFFF : Nat) * 65536 }
  if isdir = true then return { z with fsize := 0, eattr := orI z.eattr 16 } else return { z with fsize := size }

/-- What `_for_archive` asks: `os.environ.get('SOURCE_DATE_EPOCH')`, `int(s)`, `time.gmtime(n)`, `time.time()`, `time.localtime(t)`, the tuples with all their items -/
structure DateW (U Mt : Type) where
  epoch : M U (Option T)
  int : T → M U Int
  gmtime : Int → M U (List Int)
  now : M U Mt
  localtime : Mt → M U (List Int)
/-- `zinfo._for_archive(archive)`, with the two attributes of the archive; the object itself is given back -/
def forArchive (W : DateW U Mt) (compression : Int) (compresslevel : Option Int) : M (Info × U) Unit := do
  let e ← low W.epoch
  if (e.getD []) ≠ [] then do
    let d ← low (do W.gmtime (← W.int (e.getD [])))
    set_ fun z => { z with date := d.take 6 }
  else do
    let d ← low (do W.localtime (← W.now))
    set_ fun z => { z with date := d.take 6 }
  set_ fun z => { z with ctype := compression }
  set_ fun z => { z with level := compresslevel }
  let z ← self_
  if endsWith z.name 47 = true then do
    set_ fun z => { z with eattr := 0o40775 * 65536 }
    set_ fun z => { z with eattr := orI z.eattr 16 }
  else set_ fun z => { z with eattr := 0o600 * 65536 }
end
end PyLean.TextLibs.Zf

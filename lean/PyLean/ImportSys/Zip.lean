import PyLean.ImportSys.Pyc
import PyLean.ImportSys.ExtFs

/-!
The archive reader of `Lib/zipimport.py` (CPython 3.15.2): `_read_directory` (`:296-523`, the
end-of-central-directory search, the zip64 end record, the central-directory loop with its zip64
extra field, the file-name decoding and the implicit directories), `_get_data` (`:650-697`),
`_get_zlib_decompress_func` (`:566-588`), `_get_zstd_decompressor_class` (`:597-622`) and
`_zstd_decompress` (`:625-646`).

Scope, for every file of the zipimport model (`Zip*.lean`):
* POSIX: `path_sep` is `'/'` and `alt_path_sep` is `''` (`:24-25`), so `str.replace(alt_path_sep,
  path_sep)` is never run and `name.replace('/', path_sep)` (`:444`) is the identity.
* Paths and names are `str`, as code points (`UStr`); file contents are `bytes` (`Bytes`, each
  element below 256).
* The archive file `_io.open_code` returns is an abstract fallible file (`ZFile`): `tell`, `seek`
  and `read` may raise any exception; `read(n)` returns at most `n` bytes from the position the
  last `seek`/`read` left. `ZFile.ofBytes` is a regular file with fixed contents. Closing the file
  (`with fp:`) does not raise. The file system does not change during one call.
* `_bootstrap._verbose_message` has no effect (no `-v`).
* Exceptions are told apart by class name (`Ext.isOSError` for `except OSError`); a user-defined
  subclass of a built-in exception is out of scope.
* Loops over data the file supplies use fuel (`Exc.fuel` is not a Python outcome); for a regular
  file every loop ends before the fuel the callers pass runs out.
-/

namespace PyLean.ImportSys.Zip

open PyLean.ImportSys PyLean.ImportSys.CachePath

abbrev PyE := Except Exc
abbrev Bytes := List Nat

/-- A `str` built from code points, for exception fields. -/
def toS (s : UStr) : String := String.ofList (s.map Char.ofNat)

/-- `repr(s)` as text. -/
def reprS (s : UStr) : String := toS (reprU s)

/-- `ZipImportError(msg, path=...)` / `ZipImportError(msg, name=...)`. -/
def zie (msg : String) (path : Option UStr := none) (name : Option UStr := none) : Exc :=
  { cls := "ZipImportError", msg, name := name.map toS, path := path.map toS }

def eofErr : Exc := { cls := "EOFError", msg := "EOF read where not expected" }
def assertErr : Exc := { cls := "AssertionError", msg := "" }

/-- `except Exception:` catches everything but the `BaseException`-only classes. The model's own
markers (`Exc.fuel`, `Exc.unreachable`, class names starting with `<`) are never caught. -/
def isException (e : Exc) : Bool :=
  !(["BaseException", "KeyboardInterrupt", "SystemExit", "GeneratorExit", "BaseExceptionGroup"].contains e.cls)
  && e.cls.toList.head? != some '<'

/-- `except ImportError:`: `ImportError` and its built-in subclasses, `ZipImportError` included. -/
def isImportErr (e : Exc) : Bool :=
  e.cls == "ImportError" || e.cls == "ModuleNotFoundError" || e.cls == "ImportCycleError" ||
    e.cls == "ZipImportError"

/-! ### The archive file -/

/-- The file object `_io.open_code(archive)` returns, as far as `_read_directory` and `_get_data`
use it. -/
structure ZFile where
  /-- `fp.tell()` right after opening (`:306`). -/
  tell0 : PyE Nat
  /-- `fp.seek(0, 2); fp.tell()` (`:310-311`). -/
  seekEnd : PyE Nat
  /-- `fp.seek(n)`. -/
  seek : Nat → PyE Unit
  /-- `fp.read(n)` with the file position at `pos`: `read pos n`. -/
  read : Nat → Nat → PyE Bytes

/-- A regular file holding `d`. -/
def ZFile.ofBytes (d : Bytes) : ZFile where
  tell0 := .ok 0
  seekEnd := .ok d.length
  seek := fun _ => .ok ()
  read := fun p n => .ok ((d.drop p).take n)

/-- `try: ... except OSError: raise ZipImportError(f"can't read Zip file: {archive!r}",
path=archive)`. -/
def canRead (archive : UStr) : Exc := zie s!"can't read Zip file: {reprS archive}" (some archive)

def wrapOS (archive : UStr) (r : PyE α) : PyE α :=
  match r with
  | .ok a => .ok a
  | .error e => if Ext.isOSError e then .error (canRead archive) else .error e

/-! ### Byte helpers -/

/-- `data.rfind(pat)` for a non-empty `pat`: the largest index where `pat` occurs. -/
def rfindSub (pat : Bytes) : Bytes → Option Nat
  | [] => none
  | x :: xs =>
    match rfindSub pat xs with
    | some i => some (i + 1)
    | none => if pat.isPrefixOf (x :: xs) then some 0 else none

/-- `data[i:j]`. -/
def slice (data : Bytes) (i j : Nat) : Bytes := (data.drop i).take (j - i)

def u16 (b : Bytes) (i : Nat) : PyE Nat := Pyc.unpackUint16 (slice b i (i + 2))
def u32 (b : Bytes) (i : Nat) : PyE Nat := Pyc.unpackUint32 (slice b i (i + 4))
def u64 (b : Bytes) (i : Nat) : PyE Nat := Pyc.unpackUint64 (slice b i (i + 8))

def END_CENTRAL_DIR_SIZE : Nat := 22
def END_CENTRAL_DIR_SIZE_64 : Nat := 56
def END_CENTRAL_DIR_LOCATOR_SIZE_64 : Nat := 20
/-- `b'PK\x05\x06'`. -/
def STRING_END_ARCHIVE : Bytes := [80, 75, 5, 6]
/-- `b'PK\x06\x06'`. -/
def STRING_END_ZIP_64 : Bytes := [80, 75, 6, 6]
/-- `b'PK\x01\x02'`, a central-directory file header (`:389`). -/
def CENTRAL_SIG : Bytes := [80, 75, 1, 2]
/-- `b'PK\x03\x04'`, a local file header (`:665`). -/
def LOCAL_SIG : Bytes := [80, 75, 3, 4]
def MAX_COMMENT_LEN : Nat := 65535
def MAX_UINT32 : Nat := 0xffffffff
def ZIP64_EXTRA_TAG : Nat := 1

/-! ### File names -/

def cont (b : Nat) : Bool := 0x80 ≤ b && b ≤ 0xBF

/-- `bytes.decode()` (strict UTF-8, Unicode Table 3-7): the code points, or `none` where
CPython raises `UnicodeDecodeError` (a byte above `0xF4`, a stray continuation byte, an overlong
form, a surrogate, a truncated sequence). -/
def utf8Decode : Bytes → Option UStr
  | [] => some []
  | b :: rest =>
    if b < 0x80 then (b :: ·) <$> utf8Decode rest
    else if 0xC2 ≤ b ∧ b ≤ 0xDF then
      match rest with
      | c :: r => if cont c then (((b - 0xC0) * 64 + (c - 0x80)) :: ·) <$> utf8Decode r else none
      | [] => none
    else if 0xE0 ≤ b ∧ b ≤ 0xEF then
      match rest with
      | c1 :: c2 :: r =>
        let lo := if b = 0xE0 then 0xA0 else 0x80
        let hi := if b = 0xED then 0x9F else 0xBF
        if lo ≤ c1 ∧ c1 ≤ hi ∧ cont c2 then
          (((b - 0xE0) * 4096 + (c1 - 0x80) * 64 + (c2 - 0x80)) :: ·) <$> utf8Decode r
        else none
      | _ => none
    else if 0xF0 ≤ b ∧ b ≤ 0xF4 then
      match rest with
      | c1 :: c2 :: c3 :: r =>
        let lo := if b = 0xF0 then 0x90 else 0x80
        let hi := if b = 0xF4 then 0x8F else 0xBF
        if lo ≤ c1 ∧ c1 ≤ hi ∧ cont c2 ∧ cont c3 then
          (((b - 0xF0) * 262144 + (c1 - 0x80) * 4096 + (c2 - 0x80) * 64 + (c3 - 0x80)) :: ·) <$>
            utf8Decode r
        else none
      | _ => none
    else none

/-- `cp437_table[128:]` (`:531-558`); the first 128 entries are the identity. -/
def cp437High : List Nat :=
  [0xc7, 0xfc, 0xe9, 0xe2, 0xe4, 0xe0, 0xe5, 0xe7, 0xea, 0xeb, 0xe8, 0xef, 0xee, 0xec, 0xc4, 0xc5,
   0xc9, 0xe6, 0xc6, 0xf4, 0xf6, 0xf2, 0xfb, 0xf9, 0xff, 0xd6, 0xdc, 0xa2, 0xa3, 0xa5, 0x20a7, 0x192,
   0xe1, 0xed, 0xf3, 0xfa, 0xf1, 0xd1, 0xaa, 0xba, 0xbf, 0x2310, 0xac, 0xbd, 0xbc, 0xa1, 0xab, 0xbb,
   0x2591, 0x2592, 0x2593, 0x2502, 0x2524, 0x2561, 0x2562, 0x2556, 0x2555, 0x2563, 0x2551, 0x2557,
   0x255d, 0x255c, 0x255b, 0x2510, 0x2514, 0x2534, 0x252c, 0x251c, 0x2500, 0x253c, 0x255e, 0x255f,
   0x255a, 0x2554, 0x2569, 0x2566, 0x2560, 0x2550, 0x256c, 0x2567, 0x2568, 0x2564, 0x2565, 0x2559,
   0x2558, 0x2552, 0x2553, 0x256b, 0x256a, 0x2518, 0x250c, 0x2588, 0x2584, 0x258c, 0x2590, 0x2580,
   0x3b1, 0xdf, 0x393, 0x3c0, 0x3a3, 0x3c3, 0xb5, 0x3c4, 0x3a6, 0x398, 0x3a9, 0x3b4, 0x221e, 0x3c6,
   0x3b5, 0x2229, 0x2261, 0xb1, 0x2265, 0x2264, 0x2320, 0x2321, 0xf7, 0x2248, 0xb0, 0x2219, 0xb7,
   0x221a, 0x207f, 0xb2, 0x25a0, 0xa0]

/-- `cp437_table[c]` for `c < 256` (`str.translate` of a latin-1 decoded byte). -/
def cp437 (c : Nat) : Nat := if c < 128 then c else cp437High.getD (c - 128) c

/-- The name decoding of `:429-442`: with flag bit 11 (`0x800`) `name.decode()` (its
`UnicodeDecodeError` becomes `ZipImportError`); otherwise `name.decode('ascii')`, and when that
fails `name.decode('latin1').translate(cp437_table)`. -/
def decodeName (archive : UStr) (flags : Nat) (name : Bytes) : PyE UStr :=
  if (flags / 0x800) % 2 = 1 then
    match utf8Decode name with
    | some s => .ok s
    | none => .error (zie s!"can't decode file name in Zip file: {reprS archive}" (some archive))
  else if name.all (· < 128) then .ok name
  else .ok (name.map cp437)

/-! ### The table of contents -/

/-- A toc entry `(path, compress, data_size, file_size, file_offset, time, date, crc)` (`:501`).
`fileOffset` already has `arc_offset` added. -/
structure Toc where
  path : UStr
  compress : Nat
  dataSize : Nat
  fileSize : Nat
  fileOffset : Nat
  time : Nat
  date : Nat
  crc : Nat
  deriving Repr, DecidableEq, Inhabited

/-- The `files` dict in insertion order; a value `none` is an implicit directory (`None`). -/
abbrev Files := List (UStr × Option Toc)

/-- `files[k] = v`: an existing key keeps its place. -/
def dset (k : UStr) (v : Option Toc) : Files → Files
  | [] => [(k, v)]
  | (k', w) :: r => if k' = k then (k', v) :: r else (k', w) :: dset k v r

/-- `files[k]` (`none`: `KeyError`). -/
def dget (k : UStr) (f : Files) : Option (Option Toc) := f.lookup k

def IndexErr : Exc := { cls := "IndexError", msg := "pop from empty list" }

/-- `values.pop(0)`. -/
def pop0 : List Nat → PyE (Nat × List Nat)
  | [] => .error IndexErr
  | v :: r => .ok (v, r)

/-- `struct.unpack_from(f"<{n}Q", extra_data, offset=4)` for `4 + 8n <= len(extra_data)`. -/
def unpackQ : Nat → Bytes → List Nat
  | 0, _ => []
  | n + 1, b => Pyc.fromLE (b.take 8) :: unpackQ n (b.drop 8)

/-- `hdrErr`: `ZipImportError(f"can't read header extra: {archive!r}", path=archive)`. -/
def hdrErr (archive : UStr) : Exc := zie s!"can't read header extra: {reprS archive}" (some archive)

/-- The zip64 lookup of `:475-480` on `values`: each field equal to `MAX_UINT32` takes the next
value, in the order file size, data size, file offset. -/
def take64 (fs ds fo : Nat) (values : List Nat) : PyE (Nat × Nat × Nat) := do
  let (fs, values) ← if fs = MAX_UINT32 then pop0 values else pure (fs, values)
  let (ds, values) ← if ds = MAX_UINT32 then pop0 values else pure (ds, values)
  let (fo, _) ← if fo = MAX_UINT32 then pop0 values else pure (fo, values)
  pure (fs, ds, fo)

/-- The `while extra_data:` loop of `:455-491` (with the original `file_size`, `data_size`,
`file_offset`): the result is the three fields after it. `extra_data` is the extra field and the
file comment read together (`:421-422`). Fuel: one step per field; each step drops at least 4
bytes. -/
def zip64Extra (archive : UStr) (fs ds fo : Nat) : Nat → Bytes → PyE (Nat × Nat × Nat)
  | 0, ex => if ex = [] then .ok (fs, ds, fo) else .error Exc.fuel
  | fuel + 1, ex =>
    if ex = [] then .ok (fs, ds, fo) else do
    if ex.length < 4 then throw (hdrErr archive)
    let tag ← Pyc.unpackUint16 (ex.take 2)
    let size ← Pyc.unpackUint16 (slice ex 2 4)
    if ex.length < 4 + size then throw (hdrErr archive)
    if tag = ZIP64_EXTRA_TAG then
      if (ex.length - 4) % 8 ≠ 0 then throw (hdrErr archive)
      let n := (ex.length - 4) / 8
      if n > 3 then throw (hdrErr archive)
      take64 fs ds fo (unpackQ (min n 3) (ex.drop 4))
    else zip64Extra archive fs ds fo fuel (ex.drop (4 + size))

/-- What the central-directory loop knows: the archive path, `num_entries`,
`central_directory_position` and `arc_offset`. -/
structure CD where
  archive : UStr
  num : Nat
  cdp : Nat
  arc : Nat

/-- One central-directory record after its 46 header bytes (`:398-503`): the fields, the name and
the extra data read at `pos`, the zip64 fix-up, the offset check, the toc entry. The result is
the new file position and the entry. -/
def cdEntry (fp : ZFile) (c : CD) (buffer : Bytes) (pos : Nat) : PyE (Nat × UStr × Toc) := do
  let flags ← u16 buffer 8
  let compress ← u16 buffer 10
  let time ← u16 buffer 12
  let date ← u16 buffer 14
  let crc ← u32 buffer 16
  let dataSize ← u32 buffer 20
  let fileSize ← u32 buffer 24
  let nameSize ← u16 buffer 28
  let extraSize ← u16 buffer 30
  let commentSize ← u16 buffer 32
  let fileOffset ← u32 buffer 42
  let headerSize := nameSize + extraSize + commentSize
  let name ← wrapOS c.archive (fp.read pos nameSize)
  let pos := pos + name.length
  if name.length ≠ nameSize then throw (canRead c.archive)
  let extraLen := headerSize - nameSize
  let extra ← wrapOS c.archive (fp.read pos extraLen)
  let pos := pos + extra.length
  if extra.length ≠ extraLen then throw (canRead c.archive)
  let nameS ← decodeName c.archive flags name
  let path := pathJoin [c.archive, nameS]
  let (fileSize, dataSize, fileOffset) ←
    if fileSize = MAX_UINT32 ∨ dataSize = MAX_UINT32 ∨ fileOffset = MAX_UINT32 then
      zip64Extra c.archive fileSize dataSize fileOffset (extra.length + 1) extra
    else pure (fileSize, dataSize, fileOffset)
  if fileOffset > c.cdp then
    throw (zie s!"bad local header offset: {reprS c.archive}" (some c.archive))
  pure (pos, nameS, ⟨path, compress, dataSize, fileSize, fileOffset + c.arc, time, date, crc⟩)

/-- The `while True:` loop of `:384-503`, from file position `pos` with `count` entries read. -/
def cdLoop (fp : ZFile) (c : CD) : Nat → Nat → Nat → Files → PyE (Nat × Files)
  | 0, _, _, _ => .error Exc.fuel
  | fuel + 1, pos, count, files => do
    let buffer ← fp.read pos 46
    let pos := pos + buffer.length
    if buffer.length < 4 then throw eofErr
    if buffer.take 4 ≠ CENTRAL_SIG then
      if count ≠ c.num then
        throw (zie s!"mismatched num_entries: {count} should be {c.num} in {reprS c.archive}"
          (some c.archive))
      return (count, files)
    if buffer.length ≠ 46 then throw eofErr
    let (pos, nameS, t) ← cdEntry fp c buffer pos
    cdLoop fp c fuel pos (count + 1) (dset nameS (some t) files)

/-- The end records (`:325-359`): `(header_position, central_directory_size,
central_directory_position, num_entries)`. `fileSize` is `file_size`, `data` what was read from
`max_comment_start`. -/
def endRecord (archive : UStr) (fileSize : Nat) (data : Bytes) : PyE (Int × Nat × Nat × Nat) :=
  let pos := rfindSub STRING_END_ARCHIVE data
  let pos64 := rfindSub STRING_END_ZIP_64 data
  match pos64, pos with
  | some p64, some p =>
    if p64 + END_CENTRAL_DIR_SIZE_64 + END_CENTRAL_DIR_LOCATOR_SIZE_64 = p then
      zip64Record archive fileSize data p64
    else eocdRecord archive fileSize data p
  | none, some p => eocdRecord archive fileSize data p
  | _, none => .error (zie s!"not a Zip file: {reprS archive}" (some archive))
where
  zip64Record (archive : UStr) (fileSize : Nat) (data : Bytes) (p64 : Nat) :
      PyE (Int × Nat × Nat × Nat) := do
    let buffer := slice data p64 (p64 + END_CENTRAL_DIR_SIZE_64)
    if buffer.length ≠ END_CENTRAL_DIR_SIZE_64 then
      throw (zie s!"corrupt Zip64 file: Expected {END_CENTRAL_DIR_SIZE_64} byte zip64 central directory, but read {buffer.length} bytes." (some archive))
    let hp : Int := (fileSize : Int) - data.length + p64
    let cds ← u64 buffer 40
    let cdp ← u64 buffer 48
    let num ← u64 buffer 24
    pure (hp, cds, cdp, num)
  eocdRecord (archive : UStr) (fileSize : Nat) (data : Bytes) (p : Nat) :
      PyE (Int × Nat × Nat × Nat) := do
    let buffer := slice data p (p + END_CENTRAL_DIR_SIZE)
    if buffer.length ≠ END_CENTRAL_DIR_SIZE then
      throw (zie s!"corrupt Zip file: {reprS archive}" (some archive))
    let hp : Int := (fileSize : Int) - data.length + p
    let cds ← u32 buffer 12
    let cdp ← u32 buffer 16
    let num ← u16 buffer 8
    pure (hp, cds, cdp, num)

/-- The `try` body of `:307-503` on the open file: the end records, the three position checks
(`:365-375`), the seek to the central directory and its loop. -/
def readBody (fp : ZFile) (archive : UStr) (fuel : Nat) : PyE Files := do
  let fileSize ← wrapOS archive fp.seekEnd
  let maxSize := MAX_COMMENT_LEN + END_CENTRAL_DIR_SIZE + END_CENTRAL_DIR_SIZE_64 +
    END_CENTRAL_DIR_LOCATOR_SIZE_64
  let start := fileSize - maxSize
  let data ← wrapOS archive (do fp.seek start; fp.read start maxSize)
  let (hp, cds, cdp, num) ← endRecord archive fileSize data
  if hp < cds then throw (zie s!"bad central directory size: {reprS archive}" (some archive))
  if hp < cdp then throw (zie s!"bad central directory offset: {reprS archive}" (some archive))
  let hp := hp - cds
  let arc := hp - cdp
  if arc < 0 then
    throw (zie s!"bad central directory size or offset: {reprS archive}" (some archive))
  wrapOS archive (fp.seek hp.toNat)
  let (_, files) ← cdLoop fp ⟨archive, num, cdp, arc.toNat⟩ fuel hp.toNat 0 []
  pure files

/-- `name.rstrip(path_sep).rfind(path_sep)`. -/
def parentCut (name : UStr) : Option Nat := rfind SEP (rstripSep name)

/-- The inner `while True:` of `:511-519` for one name: add each missing parent directory
(`name[:i + 1]`) as `None`, stopping at the first one already present. Fuel: the name gets
shorter at each step. -/
def addParents : Nat → UStr → Files → Files
  | 0, _, files => files
  | fuel + 1, name, files =>
    match parentCut name with
    | none => files
    | some i =>
      let name := name.take (i + 1)
      if (dget name files).isSome then files
      else addParents fuel name (dset name none files)

/-- `for name in list(files):` (`:510-519`), over the keys as they were before the loop. -/
def implicitDirs (files : Files) : Files :=
  (files.map (·.1)).foldl (fun f name => addParents (name.length + 1) name f) files

/-- The I/O and code `zipimport` reaches outside itself. -/
structure ZEnv where
  /-- `_io.open_code(path)`. -/
  openCode : UStr → PyE ZFile
  /-- `_bootstrap_external._path_stat(path)`, i.e. `_os.stat(path)`. -/
  stat : UStr → PyE Ext.Stat
  /-- Fuel for the central-directory loop. -/
  fuel : Nat

/-- `_read_directory(archive)`, `:296-523`: open (an `OSError` becomes `ZipImportError`), take
`fp.tell()`, run the body, and in the `finally` seek back to the start offset (its exception
replaces the body's outcome); then add the implicit directories. -/
def readDirectory (E : ZEnv) (archive : UStr) : PyE Files :=
  match E.openCode archive with
  | .error e =>
    if Ext.isOSError e then .error (zie s!"can't open Zip file: {reprS archive}" (some archive))
    else .error e
  | .ok fp => do
    let start ← fp.tell0
    let r := readBody fp archive E.fuel
    match fp.seek start with
    | .error e => .error e
    | .ok () => do
      let files ← r
      pure (implicitDirs files)

end PyLean.ImportSys.Zip

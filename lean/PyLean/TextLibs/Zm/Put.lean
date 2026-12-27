import PyLean.TextLibs.Zm.Get

/-!
Lib/zipfile/__init__.py:1718-1734, 1829-2236, CPython 3.15.2: writing members and the directory, `close`, and extracting.
-/

set_option linter.deprecated false
namespace PyLean.TextLibs.Zm

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb PyLean.TextLibs.Zf
open PyLean.TextLibs.Wv (B low self_ set_ lift within)
open PyLean.UnicodeObj (unicodeRepr)

section
variable {U O P Mt α : Type} (W : ZW U O P Mt)

/-! ### `_writecheck` (:1977-1998) and `_open_to_write` (:1829-1869) -/

def large (w : String) : PyExc := .named "LargeZipFile" (w ++ " would require ZIP64 extensions")
/-- What would need the 64-bit records (:1988-1998), the first that is found -/
def needs64 (files : Nat) (i : Info) : Py (Option String) :=
  if files ≥ 65535 then .ok (some "Files count") else if i.fsize > ZIP64_LIMIT then .ok (some "Filesize")
  else match i.headerOffset with
    | none => .error (noSlot "header_offset")
    | some h => .ok (if h > ZIP64_LIMIT then some "Zipfile size" else none)
def room (i : Info) : Z U Unit := do
  let z ← self_
  if z.allow64 = false then match ← lift (needs64 z.files.length i) with
    | some w => raise (large w)
    | none => return ()
def writecheck (r : Nat) : Z U Unit := do
  let z ← self_
  if z.names.any (·.1 == (z.obj r).name) = true then low (W.warn (cs "Duplicate name: " ++ unicodeRepr (z.obj r).name))
  if z.mode ∉ [cs "w", cs "x", cs "a"] then raise (.valueError "write() requires mode 'w', 'x', or 'a'")
  if z.fp = none then raise (.valueError "Attempt to write ZIP archive that was already closed")
  lift (checkCompression W.mods (z.obj r).ctype)
  room (z.obj r)
/-- `n * 1.05 > ZIP64_LIMIT`, with the product of floats -/
def nearLimit (n : Int) : Py Bool :=
  let f := Binary64.F64.ofInt n
  if f.isFinite = false then .error (.overflowError "int too large to convert to float")
  else .ok (Binary64.F64.gt (Binary64.F64.mul f (Binary64.F64.ofBits 0x3ff0cccccccccccd)) (Binary64.F64.ofInt 2147483647))
/-- The entry before its header is written (:1841-1852) -/
def ready (r : Nat) : Z U Unit := do
  let z ← self_
  setObj r fun i => { i with csize := 0 }
  setObj r fun i => { i with crc := some 0 }
  setObj r fun i => { i with flags := 2048 }
  if (z.obj r).ctype = 14 then setObj r fun i => { i with flags := orI i.flags 2 }
  if z.seekable = false then setObj r fun i => { i with flags := orI i.flags 8 }
  if (z.obj r).eattr = 0 then setObj r fun i => { i with eattr := 0o600 * 65536 }
/-- The header at the present place, and the writer (:1861-1869) -/
def startEntry (r : Nat) (zip64 : Bool) : Z U (Wr O) := do
  let p ← fpTell W
  setObj r fun i => { i with headerOffset := some p }
  writecheck W r
  set_ fun z => { z with didModify := true }
  let h ← onObj r (fileHeader (some zip64))
  fpWrite W h
  set_ fun z => { z with writing := true }
  let z ← self_
  let ((), w) ← within ({ info := {} } : Wr O) (wrInit (wrOf W) (0, z.arch) (r, z.obj r) zip64)
  return w
def openWrite (r : Nat) (force : Bool) : Z U (Wr O) := do
  let z ← self_
  if force = true ∧ z.allow64 = false then raise (.valueError "force_zip64 is True, but allowZip64 was False when opening the ZIP file.")
  if z.writing = true then raise (.valueError "Can't write to the ZIP file while there is another write handle open on it. Close the first handle before opening another.")
  ready r
  let zip64 ← if force = true then pure true else lift (nearLimit (z.obj r).fsize)
  if z.allow64 = false ∧ zip64 = true then raise (.named "LargeZipFile" "Filesize would require ZIP64 extensions")
  if z.seekable = true then fpSeek W z.startDir none
  startEntry W r zip64
/-- What `open` gives -/
inductive Handle (O : Type) | rd (f : Reader O) | wr (w : Wr O)
/-- `open(name, mode, pwd, force_zip64=force)` (:1718-1827), with every mode -/
def zOpen (name : Nm) (mode : T) (p : Pwd) (force : Bool) : Z U (Handle O) := do
  if mode ≠ cs "r" ∧ mode ≠ cs "w" then raise (.valueError "open() requires mode \"r\" or \"w\"")
  if p.truth = true ∧ mode = cs "w" then raise (.valueError "pwd is only supported for reading files")
  if mode = cs "r" then return .rd (← openR W name p)
  if (← self_).fp = none then raise closedArchive
  let r ← match name with
    | .info r => pure r
    | .name t => do
      let i ← low (newInfo W.os t)
      let z ← self_
      newObj { i with ctype := z.compression, level := z.level }
  return .wr (← openWrite W r force)
/-- `with self.open(zinfo, 'w') as dest: body` -/
def withWriter (r : Nat) (body : M (Wr O × (Zip × U)) α) : Z U α := do
  let w ← openWrite W r false
  let (a, _) ← within w (finallyX body (onArch (wrClose (wrOf W))))
  return a

/-! ### `writestr`, `mkdir`, `write` (:2000-2108) -/

/-- The argument `zinfo_or_arcname`, the last for an object that is neither -/
inductive Target | name (t : T) | info (r : Nat) | other
  deriving DecidableEq
def closedWrite : PyExc := .valueError "Attempt to write to ZIP archive that was already closed"
def busyWrite (dot : String) : PyExc := .valueError ("Can't write to ZIP archive while an open writing handle exists" ++ dot)
/-- `if not self.fp: raise`, `if self._writing: raise` -/
def canWrite (dot : String) : Z U Unit := do
  let z ← self_
  if z.fp = none then raise closedWrite
  if z.writing = true then raise (busyWrite dot)
/-- `ZipInfo(name)._for_archive(self)` -/
def freshInfo (t : T) : Z U Nat := do
  let i ← low (newInfo W.os t)
  let z ← self_
  let ((), i) ← low (within i (forArchive W.date z.compression z.level))
  newObj i
/-- What follows in `writestr` when the entry and the bytes are there (:2047-2064) -/
def writestrAt (r : Nat) (d : B) (ctype level : Option Int) : Z U Unit := do
  canWrite "."
  match ctype with | some c => setObj r fun i => { i with ctype := c } | none => pure ()
  match level with | some l => setObj r fun i => { i with level := some l } | none => pure ()
  setObj r fun i => { i with fsize := d.length }
  withLock W (withWriter W r do let _ ← onArch (wrWrite (wrOf W) (.ok d)))
/-- `writestr(zinfo_or_arcname, data, compress_type, compresslevel)` (:2033-2064), with a name or an entry -/
def writestr (t : T ⊕ Nat) (data : T ⊕ B) (ctype level : Option Int) : Z U Unit := do
  let d ← match data with | .inl s => lift (encUtf8 s) | .inr b => pure b
  let r ← match t with | .inr r => pure r | .inl n => freshInfo W n
  writestrAt W r d ctype level
/-- The entry that `mkdir` makes of a name (:2076-2081) -/
def dirInfo (i : Info) (mode : Int) : Info := { i with csize := 0, crc := some 0, eattr := orI (andI (orI 0o40000 mode) 0xFFFF * 65536) 16, fsize := 0 }
/-- What follows in `mkdir` when the entry is there (:2085-2108) -/
def mkdirAt (r : Nat) : Z U Unit := do
  canWrite "."
  withLock W do
    let z ← self_
    if z.seekable = true then fpSeek W z.startDir none
    let p ← fpTell W
    setObj r fun i => { i with headerOffset := some p }
    if ((← self_).obj r).ctype = 14 then setObj r fun i => { i with flags := orI i.flags 2 }
    writecheck W r
    set_ fun z => { z with didModify := true }
    set_ fun z => { z with files := z.files ++ [r] }
    set_ fun z => { z with names := putName z.names (z.obj r).name r }
    let h ← onObj r (fileHeader (some false))
    fpWrite W h
    let p ← fpTell W
    set_ fun z => { z with startDir := p }
/-- `mkdir(zinfo_or_directory_name, mode)` (:2066-2108) -/
def zMkdir (t : Target) (mode : Int) : Z U Unit := do
  let r ← match t with
    | .info r => do
      if isDir W.os ((← self_).obj r) = false then raise (.valueError "The given ZipInfo does not describe a directory")
      pure r
    | .name n => do
      let i ← low (newInfo W.os (if endsWith n 47 = true then n else n ++ [47]))
      newObj (dirInfo i mode)
    | .other => raise (.typeError "Expected type str or ZipInfo")
  mkdirAt W r
/-- `shutil.copyfileobj(fsrc, fdst, length)` (Lib/shutil.py:249-257) -/
def copyX {S : Type} (read : M S B) (write : B → M S Unit) : Nat → M S Unit
  | 0 => raise .modelFuel
  | k + 1 => do
    let b ← read
    if b = [] then return () else do
      write b
      copyX read write k
/-- `write(filename, arcname, compress_type, compresslevel)` (:2000-2031) -/
def zWrite (fuel : Nat) (file : P) (arcname : Option T) (ctype level : Option Int) : Z U Unit := do
  canWrite ""
  let z ← self_
  let i ← low (fromFile W.os W.from_ file arcname z.strict)
  if isDir W.os i = true then do
    let r ← newObj { i with csize := 0, crc := some 0 }
    zMkdir W (.info r) 511
  else do
    let z ← self_
    let r ← newObj { i with ctype := ctype.getD z.compression, level := match level with | some l => some l | none => z.level }
    let src ← low (W.openP file)
    finallyX (withWriter W r (copyX (low (low (W.read src 8192))) (fun d => do let _ ← onArch (wrWrite (wrOf W) (.ok d))) fuel)) (low (W.close src))

/-! ### The directory (:2114-2230) -/

/-- What the record of an entry says of the sizes and the place, and the 64-bit field: `file_size`, `compress_size`, `header_offset`, `extra` (:2141-2165) -/
def dirSizes (i : Info) (h : Int) : Int × Int × Int × List Int :=
  let big := i.fsize > ZIP64_LIMIT ∨ i.csize > ZIP64_LIMIT
  let far := h > ZIP64_LIMIT
  (if big then 0xffffffff else i.fsize, if big then 0xffffffff else i.csize, if far then 0xffffffff else h, (if big then [i.fsize, i.csize] else []) ++ if far then [h] else [])
/-- The record of an entry, the name, the extra field and the comment (:2138-2190) -/
def dirEntry (i : Info) : Py (B × B × B × B) := do
  let (date, time) ← dosStamp i.date
  let h ← match i.headerOffset with | some h => pure h | none => .error (noSlot "header_offset")
  let (fsize, csize, h, big) := dirSizes i h
  let extra ← if big ≠ [] then (do
      let f ← pack ([(F.h, 1), (F.h, 8 * (big.length : Int))] ++ big.map fun n => (F.q, n))
      pure (f ++ strip i.extra [1])) else pure i.extra
  let minv := minVersion i.ctype (if big ≠ [] then 45 else 0)
  let (name, flags) ← encodeName i
  let crc ← match i.crc with | some c => pure c | none => .error (noSlot "CRC")
  let head ← pack [(.b, max minv i.cver), (.b, i.csys), (.b, max minv i.ever), (.b, i.reserved), (.h, flags), (.h, i.ctype), (.h, time), (.h, date), (.l, crc), (.l, csize), (.l, fsize), (.h, name.length), (.h, extra.length), (.h, i.comment.length), (.h, 0), (.h, i.iattr), (.l, i.eattr), (.l, h)]
  return (sigCentral ++ head, name, extra, i.comment)
def writeEntry (r : Nat) : Z U Unit := do
  let (a, b, c, d) ← lift (dirEntry ((← self_).obj r))
  fpWrite W a
  fpWrite W b
  fpWrite W c
  fpWrite W d
def writeEntries : List Nat → Z U Unit
  | [] => return ()
  | r :: l => do
    writeEntry W r
    writeEntries l
/-- `requires_zip64` (:2197-2203) -/
def end64 (count size off : Int) : Option String := if count > 65535 then some "Files count" else if off > ZIP64_LIMIT then some "Central directory offset" else if size > ZIP64_LIMIT then some "Central directory size" else none
/-- The end record (:2219-2230), with numbers that are cut if there are 64-bit records -/
def endRecord (wide : Bool) (count size off : Int) (comment : B) (mode : T) : Z U Unit := do
  let m (n k : Int) : Int := if wide = true then min n k else n
  let e ← lift (pack [(.h, 0), (.h, 0), (.h, m count 0xFFFF), (.h, m count 0xFFFF), (.l, m size 0xFFFFFFFF), (.l, m off 0xFFFFFFFF), (.h, comment.length)])
  fpWrite W (sigEnd ++ e)
  fpWrite W comment
  if mode = cs "a" then fpTruncate W
  fpFlush W
/-- The 64-bit records, if `w` says what needs them (:2204-2218), and the end record -/
def tailAt (z : Zip) (pos count size : Int) (w : Option String) : Z U Unit := do
  match w with
  | some w => do
    if z.allow64 = false then raise (large w)
    let e ← lift (pack [(.q, 44), (.h, 45), (.h, 45), (.l, 0), (.l, 0), (.q, count), (.q, count), (.q, size), (.q, z.startDir)])
    fpWrite W (sigEnd64 ++ e)
    let l ← lift (pack [(.l, 0), (.q, pos), (.l, 1)])
    fpWrite W (sigLoc64 ++ l)
  | none => pure ()
  endRecord W w.isSome count size z.startDir z.comment z.mode
def writeTail (pos : Int) : Z U Unit := do
  let z ← self_
  tailAt W z pos z.files.length (pos - z.startDir) (end64 z.files.length (pos - z.startDir) z.startDir)
def writeEnd : Z U Unit := do
  writeEntries W (← self_).files
  let p ← fpTell W
  writeTail W p
/-- `close()` (:2114-2134), with `__exit__` (:1547-1548) and `__del__` (:2110-2112), which only call it -/
def zClose : Z U Unit := do
  let z ← self_
  if z.fp = none then return () else do
    if z.writing = true then raise (.valueError "Can't close the ZIP file while there is an open writing handle on it. Close the writing handle before closing the zip.")
    finallyX (if z.mode ∈ [cs "w", cs "x", cs "a"] ∧ z.didModify = true then withLock W (do
        let z ← self_
        if z.seekable = true then fpSeek W z.startDir none
        writeEnd W) else return ()) (do
      let z ← self_
      set_ fun z => { z with fp := none }
      match z.fp with
      | some f => fpclose W f
      | none => return ())
def zEnter : Z U Unit := return ()
def zExit : Z U Unit := zClose W
def zDel : Z U Unit := zClose W

/-! ### Extracting (:1871-1975) -/

/-- `s.split(c)` for a separator of one character -/
def splitAt (c : Nat) : T → List T
  | [] => [[]]
  | x :: r => if x = c then [] :: splitAt c r else match splitAt c r with
    | p :: l => (x :: p) :: l
    | [] => [[x]]
def joinWith (c : Nat) : List T → T
  | [] => []
  | [p] => p
  | p :: q :: l => p ++ c :: joinWith c (q :: l)
/-- `str.maketrans(':<>|"?*', '_______')` -/
def illegal : List (Nat × Nat) := (cs ":<>|\"?*").map fun c => (c, 95)
def rstrip (t : T) : T := (t.reverse.dropWhile fun c => c = 32 ∨ c = 46).reverse
/-- `_sanitize_windows_name(arcname, pathsep)` (:1903-1916) -/
def winName (name : T) (sep : Nat) : Z U T := do
  let z ← self_
  if z.winTable = [] then set_ fun z => { z with winTable := illegal }
  let t := (← self_).winTable
  let name := name.map fun c => (t.lookup c).getD c
  return joinWith sep (((splitAt sep name).map rstrip).filter (· ≠ []))
/-- The separators `/` and `altsep` become that of the system (:1928-1931). -/
def native (o : Os) (name : T) : T :=
  let a := if o.sep ≠ 47 then replaceC 47 o.sep name else name
  match o.alt with | some c => if c ≠ 47 then replaceC c o.sep a else a | none => a
/-- The name inside the target directory, or none for a name that is left out (:1927-1952) -/
def innerName (i : Info) : Z U (Option T) := do
  let ign := (← self_).skipBad
  let sep := W.os.sep
  let (drive, root, a) := W.paths.splitroot (native W.os i.name)
  if ign = true ∧ (drive ≠ [] ∨ root ≠ []) then return none
  if ign = true ∧ cs ".." ∈ splitAt sep a then return none
  let a := joinWith sep ((splitAt sep a).filter (· ∉ [[], cs ".", cs ".."]))
  let a' ← if sep = 92 then winName a sep else pure a
  if ign = true ∧ a' ≠ a then return none
  if a' = [] ∧ isDir W.os i = false then do
    if ign = true then return none
    raise (.valueError "Empty filename.")
  return some a'
/-- `os.mkdir`, where a directory that has come meanwhile is no error (:1963-1968) -/
def makeDir (t : T) : M U Unit := do
  if (← W.paths.isdir t) = false then tryX (W.paths.mkdir t) fun e => if W.paths.isExists e = true then some (do if (← W.paths.isdir t) = false then raise e) else none
/-- What follows in `_extract_member` for the name inside the target directory (:1954-1975) -/
def extractTo (fuel r : Nat) (i : Info) (target : T) (p : Pwd) : Option T → Z U (Option T)
  | none => return none
  | some a => do
    let t := W.paths.normpath (W.paths.join target a)
    let up := W.paths.dirname t
    if up ≠ [] then do
      if (← low (W.paths.exists_ up)) = false then low (W.paths.makedirs up)
    if isDir W.os i = true then do
      low (makeDir W t)
      return some t
    else do
      let f ← openR W (.info r) p
      withReader W f do
        let o ← low (low (low (W.openF t (cs "wb"))))
        finallyX (copyX (extRead (extOf W f.n) fuel (some W.bufsize)) (fun d => low (low (low (do let _ ← W.write o d)))) fuel) (low (low (low (W.close o))))
      return some t
/-- `_extract_member(member, targetpath, pwd)` (:1918-1975) -/
def extractMember (fuel : Nat) (m : Nm) (target : T) (p : Pwd) : Z U (Option T) := do
  let r ← match m with | .info r => pure r | .name t => getinfo t
  let i := (← self_).obj r
  let n ← innerName W i
  extractTo W fuel r i target p n
/-- `if path is None: os.getcwd() else: os.fspath(path)` -/
def targetDir : Option P → M U T | none => W.paths.getcwd | some p => W.fspath p
/-- `extract(member, path, pwd)` (:1871-1883) -/
def extract (fuel : Nat) (m : Nm) (path : Option P) (p : Pwd) : Z U (Option T) := do
  let t ← low (targetDir W path)
  extractMember W fuel m t p
/-- `extractall(path, members, pwd)` (:1885-1901) -/
def extractall (fuel : Nat) (path : Option P) (members : Option (List Nm)) (p : Pwd) : Z U Unit := do
  let l ← match members with | some l => pure l | none => do pure ((← namelist).map Nm.name)
  let t ← low (targetDir W path)
  let rec go : List Nm → Z U Unit
    | [] => return ()
    | m :: l => do
      let _ ← extractMember W fuel m t p
      go l
  go l
end
end PyLean.TextLibs.Zm

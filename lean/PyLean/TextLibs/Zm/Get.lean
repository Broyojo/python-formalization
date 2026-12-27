import PyLean.TextLibs.Zm.Base
import PyLean.TextLibs.ReApi

/-!
Lib/zipfile/__init__.py:1448-1827, CPython 3.15.2: opening an archive, its directory, and reading members.
-/

set_option linter.deprecated false
namespace PyLean.TextLibs.Zm

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb PyLean.TextLibs.Zf
open PyLean.TextLibs.Wv (B low self_ set_ lift within)
open PyLean.UnicodeObj (unicodeRepr)

section
variable {U O P Mt : Type} (W : ZW U O P Mt)

/-! ### The directory (:1564-1640) -/

/-- `<4s4B4HL2L5H2L` without the signature -/
def fmtCD : List F := [.b, .b, .b, .b, .h, .h, .h, .h, .l, .l, .l, .h, .h, .h, .h, .h, .l, .l]
/-- The entry of one record; `u` are its numbers, from `create_version` on -/
def ofRecord (i : Info) (u : List Nat) (extra comment : B) : Info :=
  let n (k : Nat) : Int := (u.getD k 0 : Nat)
  { i with extra := extra, comment := comment, headerOffset := some (n 17), cver := n 0, csys := n 1, ever := n 2, reserved := n 3, flags := n 4, ctype := n 5, crc := some (n 8), csize := n 9, fsize := n 10 }
/-- `"zip file version %.1f" % (v / 10)` for a `v` of one byte -/
def tooNew (v : Nat) : PyExc := notImpl (str (cs "zip file version " ++ Zf.dec (v / 10 : Nat) ++ [46] ++ Zf.dec (v % 10 : Nat)))
/-- `date_time` from the two numbers (:1621-1622) -/
def fromDos (d t : Nat) : List Int := [((d / 512 + 1980 : Nat) : Int), ((d / 32 % 16 : Nat) : Int), ((d % 32 : Nat) : Int), ((t / 2048 : Nat) : Int), ((t / 32 % 64 : Nat) : Int), ((t % 32 * 2 : Nat) : Int)]
/-- `ZipInfo(filename)` -/
def newInfo (o : Os) (name : T) : M U Info := do let ((), i) ← within ({} : Info) (initInfo o name [1980, 1, 1, 0, 0, 0]); return i
/-- The bytes of a name as text (:1601-1606, :1787-1791): UTF-8, or `metadata_encoding`, or cp437 -/
def decodeName (utf : Bool) (d : B) : Z U T := do
  let z ← self_
  if utf = true then lift (decUtf8 d) else if (z.menc.getD []) ≠ [] then low (W.decode (z.menc.getD []) d) else return decCp437 d
/-- One pass of the loop (:1590-1634): the new `total` and what is left of the data -/
def oneRecord (concat : Int) (total : Int) (rest : B) : Z U (Int × B) := do
  let c := rest.take 46
  if c.length ≠ 46 then raise (badZip "Truncated central directory")
  let u := unpack fmtCD (c.drop 4)
  if c.take 4 ≠ sigCentral then raise (badZip "Bad magic number for central directory")
  let z ← self_
  if z.debug > 2 then low (W.print (cs "centdir") (u.map fun (n : Nat) => (n : Int)))
  let nl := u.getD 11 0; let el := u.getD 12 0; let cl := u.getD 13 0
  let raw := (rest.drop 46).take nl
  let rest := (rest.drop 46).drop nl
  let name ← decodeName W (bit (u.getD 4 0 : Nat) 11) raw
  let i ← low (newInfo W.os name)
  let i := ofRecord i u (rest.take el) ((rest.drop el).take cl)
  let rest := (rest.drop el).drop cl
  if u.getD 2 0 > 63 then raise (tooNew (u.getD 2 0))
  let i := { i with volume := (u.getD 14 0 : Nat), iattr := (u.getD 15 0 : Nat), eattr := (u.getD 16 0 : Nat), rawTime := some (u.getD 6 0 : Nat), date := fromDos (u.getD 7 0) (u.getD 6 0) }
  let ((), i) ← low (within i (decodeExtra W.os W.warn (W.crc raw 0)))
  let i := { i with headerOffset := i.headerOffset.map (· + concat) }
  let r ← newObj i
  set_ fun z => { z with files := z.files ++ [r] }
  set_ fun z => { z with names := putName z.names i.name r }
  let total := total + 46 + nl + el + cl
  if z.debug > 2 then low (W.print (cs "total") [total])
  return (total, rest)
/-- `while total < size_cd` -/
def records (concat size : Int) : Nat → Int → B → Z U Unit
  | 0, _, _ => raise .modelFuel
  | k + 1, total, rest => if total < size then do
      let (total, rest) ← oneRecord W concat total rest
      records concat size k total rest
    else return ()
def offsetOf (z : Zip) (r : Nat) : Int := (z.obj r).headerOffset.getD 0
/-- `x` into a list that is sorted by `key`, before the first that is not smaller -/
def insertBy (key : Nat → Int) (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: r => if key x ≤ key y then x :: y :: r else y :: insertBy key x r
/-- `sorted(l, key=key)`, which keeps the order of equal keys -/
def sortBy (key : Nat → Int) (l : List Nat) : List Nat := l.foldr (insertBy key) []
/-- `for zinfo in ...: zinfo._end_offset = end_offset; end_offset = zinfo.header_offset` (:1636-1640) -/
def setEnds : List Nat → Int → Z U Unit
  | [], _ => return ()
  | r :: l, e => do
    setObj r fun i => { i with endOffset := some e }
    let z ← self_
    setEnds l (offsetOf z r)
def notZip : PyExc := badZip "File is not a zip file"
/-- `_RealGetContents()`; the fuel of the loop is more than the records that the data can have -/
def realGet : Z U Unit := do
  match (← self_).fp with
  | none => raise (noAttr "seek")
  | some (.tl _) => raise (noTl "seek")
  | some (.raw n) => do
    let e ← tryX (low (endRecData (asFp W n))) fun e => if W.isOS e = true then some (raise notZip) else none
    match e with
    | none => raise notZip
    | some e => do
      let z ← self_
      if z.debug > 1 then low (W.print (cs "endrec") [e.disk, e.start, e.here, e.total, e.size, e.offset, e.clen, e.loc])
      set_ fun z => { z with comment := e.comment }
      let (off, concat) ← low (handlePrepended W.print e z.debug)
      set_ fun z => { z with startDir := off + concat }
      if off + concat < 0 then raise (badZip "Bad offset for central directory")
      low (W.seek n (off + concat) (some 0))
      let data ← low (W.read n e.size)
      records W concat e.size (data.length + 2) 0 data
      let z ← self_
      setEnds (sortBy (offsetOf z) z.files).reverse z.startDir

/-! ### `__init__` (:1448-1542) -/

/-- The argument `file`: path-like, a str, or any other object -/
inductive FileArg (P : Type) | like (p : P) | name (t : T) | obj (n : Nat)
/-- `modeDict` (:1482-1483) -/
def modeDict : List (T × T) := [(cs "r", cs "rb"), (cs "w", cs "w+b"), (cs "x", cs "x+b"), (cs "a", cs "r+b"), (cs "r+b", cs "w+b"), (cs "w+b", cs "wb"), (cs "x+b", cs "xb")]
/-- `while True: try: io.open(...)` (:1485-1493) -/
def openLoop (file : T) : Nat → T → M U Nat
  | 0, _ => raise .modelFuel
  | k + 1, m => tryX (W.openF file m) fun e => if W.isOS e = true then match modeDict.lookup m with
      | some m => some (openLoop file k m)
      | none => none
    else none
def attrOs (e : PyExc) : Bool := W.isAttr e || W.isOS e
/-- `mode in ('w', 'x')` (:1506-1521) -/
def initNew : Z U Unit := do
  set_ fun z => { z with didModify := true }
  let ok ← tryX (do let p ← fpTell W; set_ fun z => { z with startDir := p }; return true) fun e => if attrOs W e = true then some (do
    set_ fun z => { z with fp := z.fp.map fun f => .tl ⟨f.id, 0⟩ }
    set_ fun z => { z with startDir := 0 }
    set_ fun z => { z with seekable := false }
    return false) else none
  if ok = true then tryX (do fpSeek W (← self_).startDir none) fun e => if attrOs W e = true then some (set_ fun z => { z with seekable := false }) else none
/-- `mode == 'a'` (:1522-1535) -/
def initAppend : Z U Unit := tryX (do
    realGet W
    fpSeek W (← self_).startDir none) fun e => if W.isBad e = true then some (do
      fpSeek W 0 (some 2)
      set_ fun z => { z with didModify := true }
      let p ← fpTell W
      set_ fun z => { z with startDir := p }) else none
/-- `except: fp = self.fp; self.fp = None; self._fpclose(fp); raise` (:1538-1542) -/
def giveUp (e : PyExc) : Z U Unit := do
  let z ← self_
  set_ fun z => { z with fp := none }
  match z.fp with
  | some f => fpclose W f
  | none => pure ()
  raise e
structure InitArgs (P : Type) where
  file : FileArg P
  mode : T
  compression : Int := 0
  allow64 : Bool := true
  level : Option Int := none
  strict : Bool := true
  menc : Option T := none
def zInit (a : InitArgs P) : Z U Unit := do
  if a.mode ∉ [cs "r", cs "w", cs "x", cs "a"] then raise (.valueError "ZipFile requires mode 'r', 'w', 'x', or 'a'")
  lift (checkCompression W.mods a.compression)
  set_ fun z => { z with allow64 := a.allow64, didModify := false, debug := 0, names := [], files := [], compression := a.compression, level := a.level, mode := a.mode, pwd := none, comment := [], strict := a.strict, menc := a.menc }
  if (a.menc.getD []) ≠ [] ∧ a.mode ≠ cs "r" then raise (.valueError "metadata_encoding is only supported for reading files")
  let f ← match a.file with
    | .like p => do let t ← low (W.fspath p); pure (FileArg.name t : FileArg P)
    | f => pure f
  match f with
  | .name t => do
    set_ fun z => { z with passed := false }
    set_ fun z => { z with filename := some t }
    let n ← low (openLoop W t 4 ((modeDict.lookup a.mode).getD []))
    set_ fun z => { z with fp := some (.raw n) }
  | .obj n => do
    set_ fun z => { z with passed := true }
    set_ fun z => { z with fp := some (.raw n) }
    let t ← low (W.nameOf n)
    set_ fun z => { z with filename := t }
  | .like _ => raise .modelFuel
  set_ fun z => { z with refCnt := 1, seekable := true, writing := false }
  tryX (if a.mode = cs "r" then realGet W else if a.mode = cs "w" ∨ a.mode = cs "x" then initNew W else initAppend W) fun e => some (giveUp W e)

/-! ### Small methods -/

/-- `__repr__` (:1550-1562); `cls` is the class with its module -/
def zRepr (cls : T) : Z U T := do
  let z ← self_
  match z.fp with
  | none => return cs "<" ++ cls ++ cs " [closed]" ++ cs ">"
  | some f => do
    let m := cs " mode=" ++ unicodeRepr z.mode ++ cs ">"
    if z.passed = true then do
      let r ← low (W.reprF f)
      return cs "<" ++ cls ++ cs " file=" ++ r ++ m
    else match z.filename with
      | some t => return cs "<" ++ cls ++ cs " filename=" ++ unicodeRepr t ++ m
      | none => return cs "<" ++ cls ++ m
/-- `namelist()` (:1642-1644), `infolist()` (:1646-1649) -/
def namelist : Z U (List T) := do let z ← self_; return z.files.map fun r => (z.obj r).name
def infolist : Z U (List Nat) := do return (← self_).files
def padL (n : Nat) (t : T) : T := List.replicate (n - t.length) 32 ++ t
def padR (n : Nat) (t : T) : T := t ++ List.replicate (n - t.length) 32
/-- `%02d` -/
def two (n : Int) : T := let t := dec n; if n < 0 then 45 :: List.replicate (2 - t.length) 48 ++ t.drop 1 else List.replicate (2 - t.length) 48 ++ t
/-- `"%d-%02d-%02d %02d:%02d:%02d" % date_time[:6]` -/
def dateText : List Int → Py T
  | y :: mo :: d :: h :: mi :: s :: _ => .ok (dec y ++ [45] ++ two mo ++ [45] ++ two d ++ [32] ++ two h ++ [58] ++ two mi ++ [58] ++ two s)
  | _ => .error (.typeError "not enough arguments for format string")
/-- `printdir(file)` (:1651-1658); `out` prints a line to `file` -/
def printdir (out : T → M U Unit) : Z U Unit := do
  low (out (padR 46 (cs "File Name") ++ [32] ++ padL 19 (cs "Modified    ") ++ [32] ++ padL 12 (cs "Size")))
  let rec go : List Nat → Z U Unit
    | [] => return ()
    | r :: l => do
      let i := (← self_).obj r
      let d ← lift (dateText i.date)
      low (out (padR 46 i.name ++ [32] ++ d ++ [32] ++ padL 12 (dec i.fsize)))
      go l
  go (← self_).files
/-- `getinfo(name)` (:1676-1683) -/
def getinfo (name : T) : Z U Nat := do
  match (← self_).names.lookup name with
  | some r => return r
  | none => raise (.keyError (str (cs "There is no item named " ++ unicodeRepr name ++ cs " in the archive")))
/-- A password as it is given: bytes, None or `b''`, and any other object with its truth and the name of its type -/
inductive Pwd | bytes (b : B) | none_ | other (truth : Bool) (cls : T)
  deriving DecidableEq
def Pwd.truth : Pwd → Bool | .bytes b => !b.isEmpty | .none_ => false | .other t _ => t
def expected (what : String) (cls : T) : PyExc := .typeError (what ++ ": expected bytes, got " ++ str cls)
/-- `setpassword(pwd)` (:1685-1692) -/
def setpassword (p : Pwd) : Z U Unit := match p with
  | .other true c => raise (expected "pwd" c)
  | .bytes (b :: r) => set_ fun z => { z with pwd := some (b :: r) }
  | _ => set_ fun z => { z with pwd := none }
/-- `comment` (:1694-1697) and its setter (:1699-1710); an argument that is no bytes is the name of its type -/
def getComment : Z U B := do return (← self_).comment
def setComment (c : T ⊕ B) : Z U Unit := match c with
  | .inl t => raise (expected "comment" t)
  | .inr b => do
    let b ← if b.length > 65535 then (do low (W.warn (cs "Archive comment is too long; truncating to 65535 bytes")); pure (b.take 65535)) else pure b
    set_ fun z => { z with comment := b }
    set_ fun z => { z with didModify := true }

/-! ### Reading a member (:1718-1827) -/

/-- `<4s2B4HL2L2H` without the signature -/
def fmtLocal : List F := [.b, .b, .h, .h, .h, .h, .l, .l, .l, .h, .h]
def sigFile : B := [80, 75, 3, 4]
def differ (o : T) (f : B) : PyExc := badZip (str (cs "File name in directory " ++ unicodeRepr o ++ cs " and header " ++ PyLean.TextLibs.Re.bytesRepr f ++ cs " differ."))
def bomb (o : T) : T := cs "Overlapped entries: " ++ unicodeRepr o ++ cs " (possible zip bomb)"
/-- The local header up to the contents (:1767-1785); the `_SharedFile` is the object -/
def pastHeader (n : Nat) (i : Info) : M (Shared × (Zip × U)) (List Nat × B) := do
  let h ← shRead (shOf W n) 30
  if h.length ≠ 30 then raise (badZip "Truncated file header")
  let u := unpack fmtLocal (h.drop 4)
  if h.take 4 ≠ sigFile then raise (badZip "Bad magic number for file header")
  let f ← shRead (shOf W n) (u.getD 9 0 : Nat)
  if u.getD 10 0 ≠ 0 then let _ ← shSeek (shOf W n) (u.getD 10 0 : Nat) 1
  if bit i.flags 5 = true then raise (notImpl "compressed patched data (flag bit 5)")
  if bit i.flags 6 = true then raise (notImpl "strong encryption (flag bit 6)")
  return (u, f)
/-- The name in the header and the end of the member (:1787-1809) -/
def checkMember (i : Info) (u : List Nat) (f : B) : M (Shared × (Zip × U)) Unit := do
  let name ← low (decodeName W (bit (u.getD 2 0 : Nat) 11) f)
  if name ≠ i.orig then raise (differ i.orig f)
  match i.endOffset with
  | none => return ()
  | some e => do
    let p ← shTell
    if p + i.csize > e then
      if some e = i.headerOffset then low (low (W.warn (bomb i.orig))) else raise (badZip (str (bomb i.orig)))
/-- The password that is used (:1811-1822); `nm` is `repr(name)` -/
def pickPwd (i : Info) (nm : T) (own : Option B) (p : Pwd) : Py (Option B) :=
  if bit i.flags 0 = true then
    let p := if p.truth = true then p else match own with | some b => .bytes b | none => .none_
    match p with
    | .bytes (b :: r) => .ok (some (b :: r))
    | .other true c => .error (expected "pwd" c)
    | _ => .error (.named "RuntimeError" (str (cs "File " ++ nm ++ cs " is encrypted, password required for extraction")))
  else .ok none
def openTry (n : Nat) (i : Info) (nm : T) (p : Pwd) : M (Shared × (Zip × U)) (Ext O) := do
  let (u, f) ← pastHeader W n i
  checkMember W i u f
  let p ← lift (pickPwd i nm (← low self_).pwd p)
  let ((), e) ← within ({} : Ext O) (extInit (extOf W n) n (cs "rb") i p true)
  return e
/-- `open(zinfo, 'r', pwd)` from :1762 on, for the entry `r` -/
def openRead (r : Nat) (nm : T) (p : Pwd) : Z U (Reader O) := do
  set_ fun z => { z with refCnt := z.refCnt + 1 }
  let z ← self_
  let i := z.obj r
  match z.fp, i.headerOffset with
  | none, _ => raise (noAttr "seekable")
  | some _, none => raise (noSlot "header_offset")
  | some (.tl _), some _ => raise (noTl "seekable")
  | some (.raw n), some off => do
    let ((), sh) ← within (⟨none, 0, 0, 0, 0, none⟩ : Shared) (shInit (fun n => low (W.look n)) n off 1 2 3)
    let (e, sh) ← within sh (tryX (openTry W n i nm p) fun e => some (do shClose (shOf W n); raise e))
    return ⟨n, e, sh⟩
/-- The argument `name`: a str, or a ZipInfo -/
inductive Nm | name (t : T) | info (r : Nat)
  deriving DecidableEq
def Nm.repr (z : Zip) : Nm → T
  | .name t => unicodeRepr t
  | .info r => reprInfo W.os (cs "ZipInfo") W.filemode (z.obj r)
def closedArchive : PyExc := .valueError "Attempt to use ZIP archive that was already closed"
/-- `open(name, 'r', pwd)` (:1738-1827) -/
def openR (name : Nm) (p : Pwd) : Z U (Reader O) := do
  if (← self_).fp = none then raise closedArchive
  let r ← match name with | .info r => pure r | .name t => getinfo t
  if (← self_).writing = true then raise busyRead
  openRead W r (name.repr W (← self_)) p
/-- `with <reader> as f: body` -/
def withReader {α : Type} (f : Reader O) (body : X (Shared × (Zip × U)) O α) : Z U α := do
  let (a, _) ← onReader f (finallyX body (extClose (extOf W f.n)))
  return a
/-- `read(name, pwd)` (:1712-1716) -/
def zRead (fuel : Nat) (name : Nm) (p : Pwd) : Z U B := do
  let f ← openR W name p
  withReader W f (extRead (extOf W f.n) fuel none)
/-- `while f.read(chunk_size): pass` -/
def readAway (n : Nat) (fuel : Nat) : Nat → X (Shared × (Zip × U)) O Unit
  | 0 => raise .modelFuel
  | k + 1 => do if (← extRead (extOf W n) fuel (some 1048576)) = [] then return () else readAway n fuel k
/-- `testzip()` (:1660-1674) -/
def testzip (fuel : Nat) : Z U (Option T) := do
  let rec go : List Nat → Z U (Option T)
    | [] => return none
    | r :: l => do
      let ok ← tryX (do
        let f ← openR W (.name ((← self_).obj r).name) .none_
        withReader W f (readAway W f.n fuel fuel)
        return true) fun e => if W.isBad e = true then some (return false) else none
      if ok = true then go l else return some ((← self_).obj r).name
  go (← self_).files
end
end PyLean.TextLibs.Zm

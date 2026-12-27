import PyLean.TextLibs.Ta.Obj
import PyLean.TextLibs.Ta.Head

/-!
How `TarInfo` reads the next member: `fromtarfile`, `_fromtarfile` and the `_proc_*` methods (Lib/tarfile.py:1419-1703).
-/

namespace PyLean.TextLibs.Ta

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)

/-- The attributes of the TarFile that these methods use, but for `fileobj` -/
structure Tar where
  offset : Int
  pax : List (T × T)
  encoding : T
  errors : T
  deriving DecidableEq
/-- `fileobj.read(n)` and `fileobj.tell()`, the codecs and numbers, and `int` of bytes -/
structure RW (U : Type) where
  read : Int → M U B
  tell : M U Int
  txt : Txt
  intB : B → Py Int
section
variable {U F : Type} (W : RW U)
abbrev TM (U α : Type) := M (Tar × U) α
def supported : List B := [[48], [0], [49], [50], [53], [54], [55], [51], [52], [76], [75], [83]]
/-- `self.isreg() or self.type not in SUPPORTED_TYPES` -/
def hasData (t : TI F) : Bool := isreg t || decide (t.type ∉ supported)
/-- `t._apply_pax_info(pax, encoding, errors)` as a value; after an exception the member is not looked at. -/
def applied (pax : List (T × T)) (t : TI F) : Py (TI F) := match applyPax W.txt pax t with | (.ok _, t) => .ok t | (.error e, _) => .error e
/-- `except HeaderError as e: raise SubsequentHeaderError(str(e)) from None` -/
def headerErrs : List String := ["HeaderError", "EmptyHeaderError", "TruncatedHeaderError", "EOFHeaderError", "InvalidHeaderError", "SubsequentHeaderError"]
def subsequent (e : PyExc) : Option PyExc := match e with | .named c m => if c ∈ headerErrs then some (.named "SubsequentHeaderError" m) else none | _ => none
def nextOr (next : TM U (TI F)) : TM U (TI F) := tryX next fun e => (subsequent e).map raise
/-- `_proc_builtin` (:1460-1480) -/
def procBuiltin (t : TI F) : TM U (TI F) := do
  let p ← low W.tell
  let t := { t with offsetData := p }
  let o ← if hasData t = true then do let b ← lift (block t.size); pure (p + b) else pure p
  set_ fun s => { s with offset := o }
  let t ← lift (applied W (← self_).pax t)
  return if isdir t = true then { t with name := rstrip [47] t.name } else t
/-- `s.removesuffix("/")` -/
def dropSlash (s : T) : T := if s.getLast? = some 47 then s.dropLast else s
/-- `_proc_gnulong` (:1482-1507); `next` is `self._fromtarfile(tarfile, dircheck=False)`. -/
def procLong (next : TM U (TI F)) (t : TI F) : TM U (TI F) := do
  let buf ← low (safeRead W.read (← lift (block t.size)))
  let n ← nextOr next
  let n := { n with offset := t.offset }
  let s ← self_
  let n ← if t.type = [76] then do let x ← lift (nts (W.txt.codec s.encoding s.errors) buf); pure { n with name := x }
    else if t.type = [75] then do let x ← lift (nts (W.txt.codec s.encoding s.errors) buf); pure { n with linkname := x } else pure n
  return if isdir n = true then { n with name := dropSlash n.name } else n
/-- The loop over the 21 structures of a block (:1520-1528) -/
def extGo (b : B) : Nat → Nat → List (Int × Int) → Py (List (Int × Int))
  | 0, _, l => .ok l
  | k + 1, pos, l =>
    match (do let o ← nti (field b pos (pos + 12)); let n ← nti (field b (pos + 12) (pos + 24)); return (o, n) : Py (Int × Int)) with
    | .ok x => extGo b k (pos + 24) (if x.1 ≠ 0 ∧ x.2 ≠ 0 then l ++ [x] else l)
    | .error e => if e.className = "ValueError" then .ok l else .error e
/-- `while isextended` (:1517-1529) -/
def extPass (v : List (Int × Int) × Bool) : TM U ((List (Int × Int) × Bool) ⊕ List (Int × Int)) :=
  if v.2 = true then do
    let buf ← low (W.read 512)
    let l ← lift (extGo buf 21 0 v.1)
    match buf[504]? with
    | none => raise (.indexError "index out of range")
    | some c => return .inl (l, decide (c ≠ 0))
  else return .inr v.1
/-- `_proc_sparse` (:1509-1535); at most `fuel` blocks -/
def procSparse (fuel : Nat) (t : TI F) : TM U (TI F) := do
  match t.structs with
  | none => raise (.named "AttributeError" "'tarfile.TarInfo' object has no attribute '_sparse_structs'")
  | some (l, ext, orig) => do
    let l ← loopM (extPass W) (fuel + 1) (l, ext)
    let p ← low W.tell
    let b ← lift (block t.size)
    set_ fun s => { s with offset := p + b }
    return { t with structs := none, sparse := some l, offsetData := p, size := orig }

/-! ### pax -/

abbrev Raw := Nat × B × B
def isDig (c : Nat) : Bool := 48 ≤ c && c ≤ 57
def decVal (d : B) : Nat := d.foldl (fun n c => n * 10 + (c - 48)) 0
def badHdr {α : Type} : Py α := .error (hdrErr "invalid header")
def charsetT : B := cs "hdrcharset"
/-- The loop over the records (:1559-1597); `rest` is `buf[pos:]`; `cs` is None, or whether the first hdrcharset is BINARY. -/
def recordsOf : Nat → B → List Raw → Option Bool → Py (List Raw × Option Bool)
  | 0, _, _, _ => .error .modelFuel
  | f + 1, rest, raws, ch =>
    match rest with
    | [] => .ok (raws, ch)
    | c :: _ =>
      if c = 0 then .ok (raws, ch) else
      let d := rest.takeWhile isDig
      if d = [] ∨ 20 < d.length ∨ rest[d.length]? ≠ some 32 then badHdr else
      let len := decVal d
      if len < 5 then badHdr else
      if len > rest.length then badHdr else
      let kv := (rest.take (len - 1)).drop (d.length + 1)
      let key := kv.takeWhile (· ≠ 61)
      if key = [] ∨ 61 ∉ kv ∨ rest[len - 1]? ≠ some 10 then badHdr else
      let val := kv.drop (key.length + 1)
      let ch := if key = charsetT ∧ ch = none then some (decide (val = cs "BINARY")) else ch
      recordsOf f (rest.drop len) (raws ++ [(len, key, val)]) ch
def nameFields : List T := [cs "path", cs "linkpath", cs "uname", cs "gname"]
/-- The loop that decodes (:1604-1621): what went into the dictionary before an exception stays there. -/
def fillGo (enc tenc terr : T) : List Raw → List (T × T) → Py Unit × List (T × T)
  | [], pax => (.ok (), pax)
  | (_, k, v) :: r, pax => match decodePax W.txt k utf8T utf8T terr with
    | .error e => (.error e, pax)
    | .ok key => match (if key ∈ nameFields then decodePax W.txt v enc tenc terr else decodePax W.txt v utf8T utf8T terr) with
      | .error e => (.error e, pax)
      | .ok val => fillGo enc tenc terr r (dset pax key val)
/-- `zip(l[::2], l[1::2])` -/
def evens {α : Type} : List α → List (α × α) | a :: b :: r => (a, b) :: evens r | _ => []
def isVal (e : PyExc) : Bool := e.className ∈ ["ValueError", "UnicodeDecodeError", "UnicodeEncodeError"]
/-- `int(value.decode())` in 0.0: a ValueError is an InvalidHeaderError. -/
def int00 (v : B) : Py Int := match (do W.txt.int (← W.txt.dec utf8T strictT v) : Py Int) with | .ok n => .ok n | .error e => if isVal e = true then badHdr else .error e
/-- `_proc_gnusparse_00` (:1663-1681) -/
def sparse00Go : List Raw → List Int → List Int → Py (List (Int × Int))
  | [], os, ns => .ok (os.zip ns)
  | (_, k, v) :: r, os, ns =>
    if k = cs "GNU.sparse.offset" then do sparse00Go r (os ++ [← int00 W v]) ns
    else if k = cs "GNU.sparse.numbytes" then do sparse00Go r os (ns ++ [← int00 W v])
    else sparse00Go r os ns
def sparse00 (raws : List Raw) (n : TI F) : Py (TI F) := do return { n with sparse := some (← sparse00Go W raws [] []) }
/-- `s.split(",")` -/
def splitAt (c : Nat) : T → List T
  | [] => [[]]
  | a :: r => if a = c then [] :: splitAt c r else match splitAt c r with | [] => [[a]] | h :: t => (a :: h) :: t
def intsGo (int : T → Py Int) : List T → Py (List Int)
  | [] => .ok []
  | a :: r => do let n ← int a; return n :: (← intsGo int r)
/-- `_proc_gnusparse_01` (:1683-1687) -/
def sparse01 (pax : List (T × T)) (n : TI F) : Py (TI F) := match dget pax (cs "GNU.sparse.map") with
  | none => .error (keyErr "GNU.sparse.map")
  | some v => do return { n with sparse := some (evens (← intsGo W.txt.int (splitAt 44 v))) }
/-- `a, b = buf.split(b"\n", 1)` -/
def line (buf : B) : Py (B × B) := if 10 ∈ buf then .ok (buf.takeWhile (· ≠ 10), (buf.dropWhile (· ≠ 10)).drop 1) else .error (valueErr "not enough values to unpack (expected 2, got 1)")
/-- `while len(sparse) < fields * 2`: each pass adds one number -/
def tenGo : Nat → B → List Int → TM U (List Int)
  | 0, _, l => pure l
  | k + 1, buf, l => do
    let buf ← if 10 ∈ buf then pure buf else do let b ← low (W.read 512); pure (buf ++ b)
    let (a, buf) ← lift (line buf)
    tenGo k buf (l ++ [← lift (W.intB a)])
/-- `_proc_gnusparse_10` (:1689-1703) -/
def sparse10 (n : TI F) : TM U (TI F) := do
  let (a, buf) ← lift (line (← low (W.read 512)))
  let fields ← lift (W.intB a)
  let l ← tenGo W (fields * 2).toNat buf []
  let p ← low W.tell
  return { n with offsetData := p, sparse := some (evens l) }
/-- Which of the three makes the map (:1629-1640) -/
def mapFor (raws : List Raw) (pax : List (T × T)) (n : TI F) : TM U (TI F) :=
  if (dget pax (cs "GNU.sparse.map")).isSome = true then lift (sparse01 W pax n)
  else if (dget pax (cs "GNU.sparse.size")).isSome = true then lift (sparse00 W raws n)
  else if dget pax (cs "GNU.sparse.major") = some (cs "1") ∧ dget pax (cs "GNU.sparse.minor") = some (cs "0") then sparse10 W n
  else pure n
/-- The end of `_proc_pax` for the types x and X (:1642-1661) -/
def paxTail (t : TI F) (pax : List (T × T)) (n : TI F) : TM U (TI F) := do
  let n ← lift (applied W pax n)
  match dget pax (cs "size") with
  | none => pure { n with offset := t.offset }
  | some v =>
    if hasData n = true then do
      let size ← lift (match W.txt.int v with | .ok k => .ok k | .error e => if isVal e = true then .ok 0 else .error e : Py Int)
      let b ← lift (block size)
      set_ fun s => { s with offset := n.offset + 512 + b }
      pure { n with offset := t.offset }
    else do
      set_ fun s => { s with offset := n.offset + 512 }
      pure { n with offset := t.offset }
/-- `_proc_pax` (:1537-1661) -/
def procPax (next : TM U (TI F)) (t : TI F) : TM U (TI F) := do
  let buf ← low (safeRead W.read (← lift (block t.size)))
  let x ← lift (recordsOf (buf.length + 1) buf [] none)
  let s ← self_
  let r := fillGo W (if x.2 = some true then s.encoding else utf8T) s.encoding s.errors x.1 s.pax
  set_ fun s => if t.type = [103] then { s with pax := r.2 } else s
  lift r.1
  let n ← nextOr next
  let s ← self_
  let pax := if t.type = [103] then s.pax else r.2
  let n ← mapFor W x.1 pax n
  if t.type = [120] ∨ t.type = [88] then paxTail W t pax n else pure n
/-- `_proc_member` (:1447-1458) -/
def procMember (fuel : Nat) (next : TM U (TI F)) (t : TI F) : TM U (TI F) :=
  if t.type = [76] ∨ t.type = [75] then procLong W next t
  else if t.type = [83] then procSparse W fuel t
  else if t.type = [120] ∨ t.type = [103] ∨ t.type = [88] then procPax W next t
  else procBuiltin W t
/-- `_fromtarfile` (:1426-1434); at most `fuel` headers one behind the other for one member, and as many blocks of a sparse map. The recursion limit is not in the model. -/
def fromTar (blocks : Nat) : Nat → Bool → TM U (TI F)
  | 0, _ => raise .modelFuel
  | f + 1, dc => do
    let buf ← low (W.read 512)
    let s ← self_
    let t ← lift (frombuf' W.txt buf s.encoding s.errors dc)
    let p ← low W.tell
    procMember W blocks (fromTar blocks f false) { t with offset := p - 512 }
/-- `fromtarfile` (:1419-1424) -/
def fromtarfile (blocks fuel : Nat) : TM U (TI F) := fromTar W blocks fuel true
end
end PyLean.TextLibs.Ta

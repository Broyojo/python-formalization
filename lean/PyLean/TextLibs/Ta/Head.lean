import PyLean.TextLibs.Ta.Info

/-!
The headers of tarfile: how `TarInfo` writes them (Lib/tarfile.py:1070-1340), and `_frombuf` (:1351-1417), `_apply_pax_info` and `_decode_pax_field` (:1705-1734).
-/

namespace PyLean.TextLibs.Ta

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)

/-- `str.encode(encoding, errors)`, `bytes.decode(encoding, errors)`, `str` of a number, `round` of a float, `int` and `float` of a text -/
structure Txt where
  enc : T → T → T → Py B
  dec : T → T → B → Py T
  str : Num → Py T
  round : Binary64.F64 → Py Int
  int : T → Py Int
  float : T → Py Binary64.F64
def Txt.codec (W : Txt) (encoding errors : T) : Codec := ⟨W.enc encoding errors, W.dec encoding errors⟩
def strictT : T := cs "strict"
def utf8T : T := cs "utf-8"
def asciiT : T := cs "ascii"
def replaceT : T := cs "replace"
def surT : T := cs "surrogateescape"

/-- The dictionary `info`: `none` is a key that is missing; what may be None in it is an option again, or `Num.none`. -/
structure Info where
  name : Option T := none
  mode : Option (Option Int) := none
  uid : Option Num := none
  gid : Option Num := none
  size : Option Num := none
  mtime : Option Num := none
  chksum : Option Int := none
  type : Option (Option B) := none
  linkname : Option T := none
  uname : Option (Option T) := none
  gname : Option (Option T) := none
  devmajor : Option Int := none
  devminor : Option Int := none
  magic : Option B := none
  prefix_ : Option T := none
  deriving DecidableEq
def numOf : Option Int → Num | some n => .int n | none => .none
def posixMagic : B := [117, 115, 116, 97, 114, 0, 48, 48]
def gnuMagic : B := [117, 115, 116, 97, 114, 32, 32, 0]
def valueErr (s : String) : PyExc := .valueError s
def keyErr (s : String) : PyExc := .keyError ("'" ++ s ++ "'")

section
variable {F : Type}
/-- `get_info` (:1070-1096) -/
def getInfo (t : TI F) : Info :=
  let mode := match t.mode with | none => none | some m => some (andI m 0o7777)
  let info : Info := { name := some t.name, mode := some mode, uid := some (numOf t.uid), gid := some (numOf t.gid), size := some (.int t.size), mtime := some t.mtime, chksum := some t.chksum, type := some (some t.type), linkname := some t.linkname, uname := some t.uname, gname := some t.gname, devmajor := some t.devmajor, devminor := some t.devminor }
  if t.type = [53] ∧ ¬t.name.getLast? = some 47 then { info with name := some (t.name ++ [47]) } else info
end

/-- `s.split("/")` -/
def splitSl : T → List T
  | [] => [[]]
  | c :: r => if c = 47 then [] :: splitSl r else match splitSl r with | [] => [[c]] | h :: t => (c :: h) :: t
/-- `"/".join(l)` -/
def joinSl : List T → T
  | [] => []
  | [a] => a
  | a :: r => a ++ 47 :: joinSl r
/-- The loop of `_posix_split_name` (:1206-1220) over the numbers from `i` on -/
def splitGo (enc : T → Py B) (comps : List T) : Nat → Nat → Py (T × T)
  | 0, _ => .error (valueErr "name is too long")
  | k + 1, i => do
    let pre := joinSl (comps.take i)
    let name := joinSl (comps.drop i)
    if (← enc pre).length ≤ 155 then (if (← enc name).length ≤ 100 then return (pre, name) else splitGo enc comps k (i + 1))
    else splitGo enc comps k (i + 1)
def posixSplit (W : Txt) (name encoding errors : T) : Py (T × T) :=
  let comps := splitSl name
  splitGo (W.enc encoding errors) comps (comps.length - 1) 1

/-- `struct.pack("512s", b)` -/
def pack512 (b : B) : B := b.take 512 ++ List.replicate (512 - b.length) 0
def andNone : PyExc := .typeError "unsupported operand type(s) for &: 'NoneType' and 'int'"
/-- `info.get("type") in (CHRTYPE, BLKTYPE)` -/
def isDevInfo (i : Info) : Bool := match i.type with | some (some t) => decide (t = [51] ∨ t = [52]) | _ => false
/-- `itn(info.get("mode", 0) & 0o7777, 8, format)` -/
def modeField (m : Option (Option Int)) (format : Int) : Py B := match m.getD (some 0) with | none => .error andNone | some m => itn (.int (andI m 0o7777)) 8 format
/-- `_create_header` (:1222-1262) -/
def createHeader (W : Txt) (info : Info) (format : Int) (encoding errors : T) : Py B := do
  let C := W.codec encoding errors
  let devmajor ← (if isDevInfo info = true then itn (.int (info.devmajor.getD 0)) 8 format else stn C (some []) 8)
  let devminor ← (if isDevInfo info = true then itn (.int (info.devminor.getD 0)) 8 format else stn C (some []) 8)
  match info.type.getD (some [48]) with
  | none => .error (valueErr "TarInfo.type must not be None")
  | some filetype => do
    let name ← stn C (some (info.name.getD [])) 100
    let mode ← modeField info.mode format
    let uid ← itn (info.uid.getD (.int 0)) 8 format
    let gid ← itn (info.gid.getD (.int 0)) 8 format
    let size ← itn (info.size.getD (.int 0)) 12 format
    let mtime ← itn (info.mtime.getD (.int 0)) 12 format
    let linkname ← stn C (some (info.linkname.getD [])) 100
    let uname ← stn C (info.uname.getD (some [])) 32
    let gname ← stn C (info.gname.getD (some [])) 32
    let pre ← stn C (some (info.prefix_.getD [])) 155
    let parts := name ++ mode ++ uid ++ gid ++ size ++ mtime ++ List.replicate 8 32 ++ filetype ++ linkname ++ info.magic.getD posixMagic ++ uname ++ gname ++ devmajor ++ devminor ++ pre
    let buf := pack512 parts
    let chksum := (← calcChksums (buf.drop (buf.length - 512))).1
    return buf.take (buf.length - 364) ++ (oct 6 chksum.toNat ++ [0]) ++ buf.drop (buf.length - 357)
/-- `_create_payload` (:1264-1272) -/
def createPayload (p : B) : B := if p.length % 512 > 0 then p ++ List.replicate (512 - p.length % 512) 0 else p
/-- `_create_gnu_long_header` (:1274-1289) -/
def createGnuLong (W : Txt) (name : T) (type : B) (encoding errors : T) : Py B := do
  let name := (← W.enc encoding errors name) ++ [0]
  let h ← createHeader W { name := some (cs "././@LongLink"), type := some (some type), size := some (.int name.length), magic := some gnuMagic } 0 encoding errors
  return h ++ createPayload name

def isUEE (e : PyExc) : Bool := e.className == "UnicodeEncodeError"
def isUDE (e : PyExc) : Bool := e.className == "UnicodeDecodeError"
/-- The first loop of `_create_pax_generic_header` (:1299-1305): is there a value that UTF-8 cannot encode? -/
def needBinary (W : Txt) : List (T × T) → Py Bool
  | [] => .ok false
  | (_, v) :: r => match W.enc utf8T strictT v with
    | .ok _ => needBinary W r
    | .error e => if isUEE e = true then .ok true else .error e
def dec10 (n : Nat) : B := (Nat.toDigits 10 n).map Char.toNat
/-- `while True: n = l + len(str(p))` (:1322-1327) -/
def lenGo (l : Nat) : Nat → Nat → Py Nat
  | 0, _ => .error .modelFuel
  | f + 1, p => let n := l + (dec10 p).length; if n = p then .ok p else lenGo l f n
/-- One record (:1313-1328) -/
def record (W : Txt) (binary : Bool) (encoding : T) (kv : T × T) : Py B := do
  let k ← W.enc utf8T strictT kv.1
  let v ← if binary = true then W.enc encoding surT kv.2 else W.enc utf8T strictT kv.2
  let p ← lenGo (k.length + v.length + 3) (k.length + v.length + 9) 0
  return dec10 p ++ [32] ++ k ++ [61] ++ v ++ [10]
def recordsGo (W : Txt) (binary : Bool) (encoding : T) : List (T × T) → B → Py B
  | [], acc => .ok acc
  | kv :: r, acc => do recordsGo W binary encoding r (acc ++ (← record W binary encoding kv))
/-- `_create_pax_generic_header` (:1291-1340) -/
def createPaxGeneric (W : Txt) (pax : List (T × T)) (type : B) (encoding : T) : Py B := do
  let binary ← needBinary W pax
  let records ← recordsGo W binary encoding pax (if binary = true then cs "21 hdrcharset=BINARY\n" else [])
  let h ← createHeader W { name := some (cs "././@PaxHeader"), type := some (some type), size := some (.int records.length), magic := some posixMagic } 0 asciiT replaceT
  return h ++ createPayload records
/-- `create_pax_global_header` (:1200-1204) -/
def createPaxGlobal (W : Txt) (pax : List (T × T)) : Py B := createPaxGeneric W pax [103] utf8T

/-! ### The three formats: `info` is the dictionary of the caller, and is changed -/

abbrev IM := M Info
def setI (f : Info → Info) : IM Unit := fun s => (.ok (), f s)
def getI : IM Info := fun s => (.ok s, s)
def key (n : String) (x : Option T) : IM T := match x with | some x => pure x | none => raise (keyErr n)
def createUstar (W : Txt) (encoding errors : T) : IM B := do
  setI fun i => { i with magic := some posixMagic }
  let l ← key "linkname" (← getI).linkname
  if (← lift (W.enc encoding errors l)).length > 100 then raise (valueErr "linkname is too long") else do
  let n ← key "name" (← getI).name
  if (← lift (W.enc encoding errors n)).length > 100 then do
    let (p, n) ← lift (posixSplit W n encoding errors)
    setI fun i => { i with prefix_ := some p, name := some n }
    lift (createHeader W (← getI) 0 encoding errors)
  else lift (createHeader W (← getI) 0 encoding errors)
def createGnu (W : Txt) (encoding errors : T) : IM B := do
  setI fun i => { i with magic := some gnuMagic }
  let l ← key "linkname" (← getI).linkname
  let b1 ← if (← lift (W.enc encoding errors l)).length > 100 then lift (createGnuLong W l [75] encoding errors) else pure []
  let n ← key "name" (← getI).name
  let b2 ← if (← lift (W.enc encoding errors n)).length > 100 then lift (createGnuLong W n [76] encoding errors) else pure []
  return b1 ++ b2 ++ (← lift (createHeader W (← getI) 1 encoding errors))
def dget (d : List (T × T)) (k : T) : Option T := (d.find? (·.1 = k)).map (·.2)
/-- `d[k] = v` for a key that is new, or stands somewhere -/
def dset (d : List (T × T)) (k v : T) : List (T × T) := if d.any (·.1 = k) = true then d.map fun p => if p.1 = k then (k, v) else p else d ++ [(k, v)]
def noEncode : PyExc := .named "AttributeError" "'NoneType' object has no attribute 'encode'"
def leNone : PyExc := .typeError "'<=' not supported between instances of 'int' and 'NoneType'"
/-- One pass over the text fields (:1152-1168): the key and the value of `info`, the key of pax, the length -/
def paxText (W : Txt) (name : String) (v : Option (Option T)) (hname : T) (length : Nat) (pax : List (T × T)) : Py (List (T × T)) :=
  if (dget pax hname).isSome = true then .ok pax else match v with
    | none => .error (keyErr name)
    | some none => .error noEncode
    | some (some v) => match W.enc asciiT strictT v with
      | .error e => if isUEE e = true then .ok (dset pax hname v) else .error e
      | .ok _ => .ok (if v.length > length then dset pax hname v else pax)
/-- One pass over the number fields (:1172-1190); `put` is `info[name] = _`. -/
def paxNum (W : Txt) (name : String) (get : Info → Option Num) (put : Info → Num → Info) (digits : Nat) (pax : List (T × T)) : IM (List (T × T)) := do
  match get (← getI) with
  | none => raise (keyErr name)
  | some v => do
    let i ← match v with | .float x => lift (W.round x) | .int n => pure n | .none => raise leNone
    let big : Bool := decide (¬(0 ≤ i ∧ i < 8 ^ (digits - 1)))
    let isF : Bool := match v with | .float _ => true | _ => false
    if big = true then setI (put · (.int 0)) else if isF = true then setI (put · (.int i)) else pure ()
    if (big || isF) = true ∧ (dget pax (cs name)).isSome = false then return dset pax (cs name) (← lift (W.str v)) else return pax
/-- `create_pax_header` (:1142-1198); `pax` is `self.pax_headers`, of which a copy is used. -/
def createPax (W : Txt) (pax : List (T × T)) (encoding : T) : IM B := do
  setI fun i => { i with magic := some posixMagic }
  let i ← getI
  let pax ← lift (paxText W "name" (i.name.map some) (cs "path") 100 pax)
  let pax ← lift (paxText W "linkname" (i.linkname.map some) (cs "linkpath") 100 pax)
  let pax ← lift (paxText W "uname" i.uname (cs "uname") 32 pax)
  let pax ← lift (paxText W "gname" i.gname (cs "gname") 32 pax)
  let pax ← paxNum W "uid" (·.uid) (fun i v => { i with uid := some v }) 8 pax
  let pax ← paxNum W "gid" (·.gid) (fun i v => { i with gid := some v }) 8 pax
  let pax ← paxNum W "size" (·.size) (fun i v => { i with size := some v }) 12 pax
  let pax ← paxNum W "mtime" (·.mtime) (fun i v => { i with mtime := some v }) 12 pax
  let buf ← if pax ≠ [] then lift (createPaxGeneric W pax [120] encoding) else pure []
  return buf ++ (← lift (createHeader W (← getI) 0 asciiT replaceT))

section
variable {F : Type}
/-- The first name of `info` whose value is None (:1101-1104) -/
def firstNone (i : Info) : Option String :=
  if i.mode = some none then some "mode" else if i.uid = some .none then some "uid" else if i.gid = some .none then some "gid" else if i.mtime = some .none then some "mtime"
  else if i.uname = some none then some "uname" else if i.gname = some none then some "gname" else none
/-- `tobuf` (:1098-1113) -/
def tobuf (W : Txt) (t : TI F) (format : Int) (encoding errors : T) : Py B :=
  let info := getInfo t
  match firstNone info with
  | some n => .error (valueErr (n ++ " may not be None"))
  | none => if format = 0 then (createUstar W encoding errors info).1 else if format = 1 then (createGnu W encoding errors info).1 else if format = 2 then (createPax W t.pax encoding info).1 else .error (valueErr "invalid format")

/-! ### Reading -/

/-- `buf[a:b]` -/
def field (b : B) (a e : Nat) : B := (b.take e).drop a
/-- The loop over the four structures (:1398-1405); `except ValueError` ends it. -/
def structsGo (b : B) : Nat → Nat → List (Int × Int) → Py (List (Int × Int))
  | 0, _, l => .ok l
  | k + 1, pos, l =>
    match (do let o ← nti (field b pos (pos + 12)); let n ← nti (field b (pos + 12) (pos + 24)); return (o, n) : Py (Int × Int)) with
    | .ok x => structsGo b k (pos + 24) (l ++ [x])
    | .error e => if e.className = "ValueError" then .ok l else .error e
/-- `_frombuf` from :1387 on, with the fields in `obj` -/
def finish (buf : B) (dircheck : Bool) (obj : TI F) (pre : T) : Py (TI F) := do
  let obj := if dircheck = true ∧ obj.type = [0] ∧ obj.name.getLast? = some 47 then { obj with type := [53] } else obj
  let obj ← if obj.type = [83] then do
      let structs ← structsGo buf 4 386 []
      let isextended : Bool := decide (buf.getD 482 0 ≠ 0)
      let origsize ← nti (field buf 483 495)
      pure { obj with structs := some (structs, isextended, origsize) }
    else pure obj
  let obj := if isdir obj = true then { obj with name := rstrip [47] obj.name } else obj
  return if pre ≠ [] ∧ obj.type ∉ ([[76], [75], [83]] : List B) then { obj with name := pre ++ 47 :: obj.name } else obj
/-- `_frombuf` (:1351-1417) -/
def frombuf' (W : Txt) (buf : B) (encoding errors : T) (dircheck : Bool) : Py (TI F) := do
  let C := W.codec encoding errors
  if buf.length = 0 then .error (.named "EmptyHeaderError" "empty header") else
  if buf.length ≠ 512 then .error (.named "TruncatedHeaderError" "truncated header") else
  if buf.count 0 = 512 then .error (.named "EOFHeaderError" "end of file header") else do
  let chksum ← nti (field buf 148 156)
  let sums ← calcChksums buf
  if ¬(chksum = sums.1 ∨ chksum = sums.2) then .error (hdrErr "bad checksum") else do
  let name ← nts C (field buf 0 100)
  let mode ← nti (field buf 100 108)
  let uid ← nti (field buf 108 116)
  let gid ← nti (field buf 116 124)
  let size ← nti (field buf 124 136)
  let mtime ← nti (field buf 136 148)
  let linkname ← nts C (field buf 157 257)
  let uname ← nts C (field buf 265 297)
  let gname ← nts C (field buf 297 329)
  let devmajor ← nti (field buf 329 337)
  let devminor ← nti (field buf 337 345)
  let pre ← nts C (field buf 345 500)
  finish buf dircheck { tiInit name with mode := some mode, uid := some uid, gid := some gid, size, mtime := .int mtime, chksum, type := field buf 156 157, linkname, uname := some uname, gname := some gname, devmajor, devminor } pre
/-- `frombuf` (:1342-1349) -/
def frombuf (W : Txt) (buf : B) (encoding errors : T) : Py (TI F) := frombuf' W buf encoding errors true
/-- `_decode_pax_field` (:1728-1734) -/
def decodePax (W : Txt) (v : B) (encoding fallback errors : T) : Py T := match W.dec encoding strictT v with
  | .ok t => .ok t
  | .error e => if isUDE e = true then W.dec fallback errors v else .error e
/-- `PAX_NUMBER_FIELDS[keyword](value)` with 0 for a ValueError -/
def orZero (x : Py Num) : Py Num := match x with | .ok v => .ok v | .error e => if e.className = "ValueError" then .ok (.int 0) else .error e
/-- One pass of `_apply_pax_info` (:1709-1724); a number that `int` or `float` refuses is 0, but not that of the two keys of GNU. -/
def applyOne (W : Txt) (t : TI F) (k v : T) : Py (TI F) :=
  if k = cs "GNU.sparse.name" then .ok { t with name := v }
  else if k = cs "GNU.sparse.size" ∨ k = cs "GNU.sparse.realsize" then (W.int v).map fun n => { t with size := n }
  else if k = cs "path" then .ok { t with name := rstrip [47] v }
  else if k = cs "linkpath" then .ok { t with linkname := v }
  else if k = cs "uname" then .ok { t with uname := some v }
  else if k = cs "gname" then .ok { t with gname := some v }
  else if k = cs "size" then (orInt (W.int v)).map fun n => { t with size := n }
  else if k = cs "uid" then (orInt (W.int v)).map fun n => { t with uid := some n }
  else if k = cs "gid" then (orInt (W.int v)).map fun n => { t with gid := some n }
  else if k = cs "mtime" then (orZero ((W.float v).map .float)).map fun n => { t with mtime := n }
  else .ok t
where orInt (x : Py Int) : Py Int := match x with | .ok v => .ok v | .error e => if e.className = "ValueError" then .ok 0 else .error e
/-- `_apply_pax_info` (:1705-1726): what was set before an exception stays set. -/
def applyPax (W : Txt) (pax : List (T × T)) : M (TI F) Unit := do
  go pax
  fun t => (.ok (), { t with pax := pax })
where go : List (T × T) → M (TI F) Unit
  | [] => pure ()
  | (k, v) :: r => do
    fun t => match applyOne W t k v with | .ok t => (.ok (), t) | .error e => (.error e, t)
    go r
end
end PyLean.TextLibs.Ta

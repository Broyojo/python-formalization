import PyLean.TextLibs.Ta.Files

/-!
`TarInfo` (Lib/tarfile.py:943-1785): the object, `replace`, the small methods, and the filters (:827-922).
-/

namespace PyLean.TextLibs.Ta

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)

/-- The attributes in the order of `__slots__`. `none` is None for those that may be None in Python: mode, uid, gid, uname, gname (`mtime` has `Num.none`), sparse. `F` is a TarFile, known by its identity; the last three are not set by `__init__`: `none` is not set there. -/
structure TI (F : Type) where
  name : T
  mode : Option Int
  uid : Option Int
  gid : Option Int
  size : Int
  mtime : Num
  chksum : Int
  type : B
  linkname : T
  uname : Option T
  gname : Option T
  devmajor : Int
  devminor : Int
  offset : Int
  offsetData : Int
  pax : List (T × T)
  sparse : Option (List (Int × Int))
  tarfile : Option (Option F)
  structs : Option (List (Int × Int) × Bool × Int)
  linkTarget : Option T
  deriving DecidableEq

section
variable {F : Type}
/-- `__init__` (:979-1001) -/
def tiInit (name : T) : TI F where
  name := name
  mode := some 0o644
  uid := some 0
  gid := some 0
  size := 0
  mtime := .int 0
  chksum := 0
  type := [48]
  linkname := []
  uname := some []
  gname := some []
  devmajor := 0
  devminor := 0
  offset := 0
  offsetData := 0
  sparse := none
  pax := []
  tarfile := none
  structs := none
  linkTarget := none

/-! ### The tests of the type (:1748-1785) -/
def isreg (t : TI F) : Bool := decide (t.type ∈ ([[48], [0], [55], [83]] : List B))
def isfile (t : TI F) : Bool := isreg t
def isdir (t : TI F) : Bool := decide (t.type = [53])
def issym (t : TI F) : Bool := decide (t.type = [50])
def islnk (t : TI F) : Bool := decide (t.type = [49])
def ischr (t : TI F) : Bool := decide (t.type = [51])
def isblk (t : TI F) : Bool := decide (t.type = [52])
def isfifo (t : TI F) : Bool := decide (t.type = [54])
def issparse (t : TI F) : Bool := t.sparse.isSome
def isdev (t : TI F) : Bool := decide (t.type ∈ ([[51], [52], [54]] : List B))
/-- `_block` (:1736-1746) -/
def block (count : Int) : Py Int :=
  if count < 0 then .error (hdrErr "invalid offset") else
  let blocks := count.fdiv 512
  let blocks := if count.fmod 512 ≠ 0 then blocks + 1 else blocks
  .ok (blocks * 512)
/-- `path` and `linkpath` (:1021-1037) -/
def getPath (t : TI F) : T := t.name
def setPath (t : TI F) (n : T) : TI F := { t with name := n }
def getLinkpath (t : TI F) : T := t.linkname
def setLinkpath (t : TI F) (n : T) : TI F := { t with linkname := n }
/-- `%#x` of a number that is not negative -/
def hexT (n : Nat) : T := cs "0x" ++ (Nat.toDigits 16 n).map Char.toNat
/-- `__repr__` (:1039-1040), with the name of the class and `id(self)` -/
def tiRepr (cls : T) (id : Nat) (t : TI F) : T := cs "<" ++ cls ++ cs " " ++ UnicodeObj.unicodeRepr t.name ++ cs " at " ++ hexT id ++ cs ">"

section
variable {U : Type} (warn : String → String → Int → M U Unit)
def tfText : String := "The undocumented \"tarfile\" attribute of TarInfo objects is deprecated and will be removed in Python 3.16"
/-- `tarfile` (:1003-1019); `warn` is `warnings.warn(text, class, stacklevel=)`. -/
def getTarfile : M (TI F × U) (Option F) := do
  low (warn tfText "DeprecationWarning" 2)
  match (← self_).tarfile with
  | some f => return f
  | none => raise (.named "AttributeError" "'tarfile.TarInfo' object has no attribute '_tarfile'")
def setTarfile (f : Option F) : M (TI F × U) Unit := do
  low (warn tfText "DeprecationWarning" 2)
  set_ fun t => { t with tarfile := some f }
end

/-- The arguments of `replace`; `none` is not given (`_KEEP`). -/
structure Repl where
  name : Option T := none
  mtime : Option Num := none
  mode : Option (Option Int) := none
  linkname : Option T := none
  uid : Option (Option Int) := none
  gid : Option (Option Int) := none
  uname : Option (Option T) := none
  gname : Option (Option T) := none
  deriving DecidableEq
/-- `replace` (:1042-1068); `copy` is `copy.deepcopy` (true) or `copy.copy`. -/
def tiReplace {U : Type} (copy : Bool → TI F → M U (TI F)) (t : TI F) (a : Repl) (deep : Bool := true) : M U (TI F) := do
  let r ← copy deep t
  let r := match a.name with | some x => { r with name := x } | none => r
  let r := match a.mtime with | some x => { r with mtime := x } | none => r
  let r := match a.mode with | some x => { r with mode := x } | none => r
  let r := match a.linkname with | some x => { r with linkname := x } | none => r
  let r := match a.uid with | some x => { r with uid := x } | none => r
  let r := match a.gid with | some x => { r with gid := x } | none => r
  let r := match a.uname with | some x => { r with uname := x } | none => r
  let r := match a.gname with | some x => { r with gname := x } | none => r
  return r
end

/-! ### The filters (:827-922) -/

/-- `os.sep`, and the functions of `os.path`; `realpath` is with `strict=ALLOW_MISSING`, `commonpath` with a list of two. -/
structure PathW (U F : Type) where
  sep : Nat
  realpath : T → M U T
  isabs : T → M U Bool
  normpath : T → M U T
  join : T → List T → M U T
  dirname : T → M U T
  commonpath : T → T → M U T
  copy : Bool → TI F → M U (TI F)
/-- An exception with the member, and the path that it names -/
def fexc {F : Type} (e : FErr (TI F)) : PyExc := .named e.cls (Zf.str e.msg)
/-- `x & k` for `k` below 4096: only the low twelve bits count. -/
def andI (x : Int) (k : Nat) : Int := (((x.emod 4096).toNat &&& k : Nat) : Int)
/-- `s.startswith(('/', sep))` -/
def leads (sep : Nat) : T → Bool | c :: _ => decide (c = 47 ∨ c = sep) | [] => false
def lstrip (cs s : T) : T := s.dropWhile fun c => cs.contains c
def rstrip (cs s : T) : T := (s.reverse.dropWhile fun c => cs.contains c).reverse
section
variable {U F : Type} (W : PathW U F)
/-- :859-882 -/
def permPart (t : TI F) (data : Bool) (a : Repl) : M U Repl := match t.mode with
  | none => pure a
  | some m => do
    let mode := andI m 0o755
    let mode ← if data = true then (
        if isreg t = true ∨ islnk t = true then pure (some (
          let mode := if andI mode 0o100 = 0 then andI mode 0o7666 else mode
          Zf.orI mode 0o600))
        else if isdir t = true ∨ issym t = true then pure none
        else raise (fexc (specialErr t t.name)))
      else pure (some mode)
    pure (if mode ≠ some m then { a with mode := some mode } else a)
/-- :883-892 -/
def ownerPart (t : TI F) (a : Repl) : Repl :=
  let a := if t.uid ≠ none then { a with uid := some none } else a
  let a := if t.gid ≠ none then { a with gid := some none } else a
  let a := if t.uname ≠ none then { a with uname := some none } else a
  if t.gname ≠ none then { a with gname := some none } else a
/-- :895-906 -/
def linkPart (t : TI F) (dest name : T) (a : Repl) : M U Repl := do
  if ← W.isabs t.linkname then raise (fexc (absLinkErr t t.name)) else do
  let normal ← W.normpath t.linkname
  let a := if normal ≠ t.linkname then { a with linkname := some normal } else a
  let target ← if issym t = true then (do
      let d ← W.dirname (rstrip [47, W.sep] name)
      W.join dest [d, normal]) else W.join dest [normal]
  let target ← W.realpath target
  if (← W.commonpath target dest) ≠ dest then raise (fexc (linkOutErr t t.name target)) else return a
/-- :847-907 -/
def fromTarget (t : TI F) (data : Bool) (dest name : T) (a : Repl) : M U Repl := do
  let target ← W.realpath (← W.join dest [name])
  if (← W.commonpath target dest) ≠ dest then raise (fexc (outsideErr t t.name target)) else do
  let here ← if islnk t = true ∨ issym t = true then (do let x ← W.normpath name; pure (decide (x = [46]))) else pure false
  if here = true then raise (fexc (outsideErr t t.name target)) else do
  let a ← permPart t data a
  if data = true then (if islnk t = true ∨ issym t = true then linkPart W t dest name (ownerPart t a) else pure (ownerPart t a)) else pure a
def filteredAttrs (t : TI F) (dest : T) (data : Bool) : M U Repl := do
  let name := t.name
  let dest ← W.realpath dest
  let strip := leads W.sep name
  let name := if strip = true then lstrip [47, W.sep] (getPath t) else name
  let a : Repl := if strip = true then { name := some name } else {}
  if ← W.isabs name then raise (fexc (absPathErr t t.name)) else do
  if ([46, 46] : T) ∈ List.splitOn 47 (name.map fun c => if c = W.sep then 47 else c) then do
    let normal ← W.normpath name
    fromTarget W t data dest normal (if normal ≠ name then { a with name := some normal } else a)
  else fromTarget W t data dest name a
def fullyTrusted (t : TI F) (_dest : T) : M U (Bool × TI F) := pure (true, t)
/-- The member itself (true) if nothing is to be changed, else a new object from `replace` -/
def filterWith (data : Bool) (t : TI F) (dest : T) : M U (Bool × TI F) := do
  let a ← filteredAttrs W t dest data
  if a ≠ {} then return (false, ← tiReplace W.copy t a false) else return (true, t)
def tarFilter : TI F → T → M U (Bool × TI F) := filterWith W false
def dataFilter : TI F → T → M U (Bool × TI F) := filterWith W true
end
end PyLean.TextLibs.Ta

import PyLean.TextLibs.Zf.Base

/-!
Lib/zipfile/_path/__init__.py, CPython 3.15.2: the names that an archive implies, `CompleteDirs`, `FastLookup` and `Path`. Texts are `str`. The state is the archive that `self.root` is, with all attributes that these bodies use, and everything outside.
`ZipFile.__init__`, `open` and `writestr`, `pathlib`, `re`, the `Translator`, `io` and streams are steps outside.
-/

set_option linter.deprecated false
namespace PyLean.TextLibs.Zp

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb PyLean.TextLibs.Zf
open PyLean.UnicodeObj (unicodeRepr)
open PyLean.TextLibs.Wv (low self_ set_ lift)

/-! ### Texts of `posixpath` -/

/-- `p.rstrip('/')` -/
def rsl (p : T) : T := (p.reverse.dropWhile (· == 47)).reverse
/-- `p[:p.rfind('/') + 1]` -/
def headT (p : T) : T := (p.reverse.dropWhile (· != 47)).reverse
/-- `posixpath.dirname(p)`, which is also the first part of `posixpath.split(p)` (Lib/posixpath.py:101-110, 177-185): a head of slashes only is kept -/
def dirnameT (p : T) : T := if rsl (headT p) = [] then headT p else rsl (headT p)
/-- `posixpath.join(a, *p)` for texts (Lib/posixpath.py:73-93) -/
def joinT (a : T) : List T → T
  | [] => a
  | b :: r => joinT (if b.head? = some 47 ∨ a = [] then b else if a.getLast? = some 47 then a ++ b else a ++ 47 :: b) r

/-! ### Implied names (:26-81, :113-116) -/

/-- The `while` of `_ancestry` -/
def ancGo : Nat → T → List T
  | 0, _ => []
  | k + 1, p => if rsl p = [] then [] else p :: ancGo k (dirnameT p)
/-- `_ancestry(path)` (:45-69): what the generator yields -/
def ancestry (p : T) : List T := ancGo (p.length + 1) (rsl p)
/-- `_parents(path)` (:26-42) -/
def parents (p : T) : List T := (ancestry p).drop 1
/-- `_difference(minuend, subtrahend)` (:76-81) -/
def difference (m s : List T) : List T := m.filter fun x => x ∉ s
/-- `dict.fromkeys`: each once, where it is first -/
def dedupe : List T → List T
  | [] => []
  | x :: r => x :: (dedupe r).filter (· ≠ x)
/-- `CompleteDirs._implied_dirs(names)` (:113-116) -/
def implied (names : List T) : List T := dedupe (difference ((names.flatMap parents).map (· ++ [47])) names)

/-! ### Objects -/

/-- A `ZipInfo`: its number, none for one made by `getinfo` here, with its name and `external_attr` -/
structure Inf where
  id : Option Nat
  name : T
  attr : Nat := 0
deriving DecidableEq, Repr
inductive Cls | zip | complete | fast
deriving DecidableEq, Repr
def Cls.name : Cls → String | .zip => "ZipFile" | .complete => "CompleteDirs" | .fast => "FastLookup"
/-- An archive: `__class__`, `filename`, `mode`, `filelist`, `NameToInfo`, `_saved___init__` and what the two cached properties `_namelist` and `_name_set_prop` hold -/
structure Zip (O : Type) where
  cls : Cls
  filename : Option T := none
  mode : T := []
  files : List Inf := []
  names : List (T × Inf) := []
  saved : Option (List O × List (T × O)) := none
  cnames : Option (List T) := none
  cset : Option (List T) := none
deriving DecidableEq, Repr
abbrev H (U O α : Type) := M (Zip O × U) α
abbrev Kw (O : Type) := List (T × O)
/-- A `Path` whose root is the archive of the state: its class and `at` -/
structure Pth where
  cls : Nat
  at_ : T
deriving DecidableEq, Repr
/-- What is given as a source: an archive, or another object -/
inductive Src (O : Type) | zip (z : Zip O) | other (x : O)
deriving DecidableEq, Repr

structure PW (U O : Type) where
  none : O
  /-- `ZipFile.__init__(self, *args, **kwargs)` -/
  zinit : List O → Kw O → H U O Unit
  /-- `self.writestr(name, b'')` -/
  writestr : T → H U O Unit
  /-- `self.open(name, mode, pwd=pwd)` -/
  zopen : T → T → O → H U O Nat
  /-- `sys.implementation.name` and the first three numbers of `sys.pypy_version_info` -/
  impl : T
  pypy : Int × Int × Int
  /-- `io.text_encoding(encoding, stack_level)` -/
  textEnc : O → Int → M U O
  /-- `io.TextIOWrapper(stream, encoding, *args, **kwargs)` -/
  wrap : Nat → O → List O → Kw O → M U Nat
  enter : Nat → M U Nat
  read : Nat → M U O
  exit : Nat → M U Unit
  /-- `pathlib.PurePosixPath(at)`, `pathlib.Path(filename)`, `.joinpath(at)`, an attribute, and `.match` -/
  pure_ : T → M U O
  plib : Option T → M U O
  pjoin : O → T → M U O
  pattr : O → String → M U O
  pmatch : O → T → M U Bool
  /-- `re.escape`, `Translator(seps=seps).translate(pattern)`, `re.compile`, and `fullmatch` of the pattern -/
  escape : T → M U T
  trans : T → T → M U T
  compile : T → M U Nat
  full : Nat → T → M U Bool
  /-- `posixpath.relpath(a, b)`, which asks for the current directory -/
  relpath : T → T → M U T
  /-- `hash((root, at))` -/
  hash : Nat → T → M U Int
  clsName : Nat → T

section
variable {U O α : Type} (W : PW U O)

/-! ### `InitializedState` (:85-98) -/

/-- `__init__(*args, **kwargs)` (:90-91) with its decorator (Lib/zipfile/_path/_functools.py:6-20), which keeps the arguments first -/
def stateInit (a : List O) (k : Kw O) : H U O Unit := do set_ (fun z => { z with saved := some (a, k) }); W.zinit a k
/-- `__getstate__()` (:93-94) -/
def getState : H U O (List O × Kw O) := do
  match (← self_).saved with
  | some s => return s
  | none => raise (.named "AttributeError" s!"'{(← self_).cls.name}' object has no attribute '_saved___init__'")
/-- `__setstate__(state)` (:96-98): `super()` is `ZipFile` here, so the arguments are not kept -/
def setState (s : List O × Kw O) : H U O Unit := W.zinit s.1 s.2

/-! ### `CompleteDirs` and `FastLookup` (:101-194) -/

/-- `ZipFile.namelist()` -/
def zfNames : H U O (List T) := do return (← self_).files.map (·.name)
/-- `CompleteDirs.namelist()` (:118-120) -/
def cNames : H U O (List T) := do let n ← zfNames; return n ++ implied n
/-- `FastLookup._namelist` (:185-187) -/
def fNamesProp : H U O (List T) := do
  match (← self_).cnames with
  | some l => return l
  | none => do let l ← cNames; set_ (fun z => { z with cnames := some l }); return l
/-- `FastLookup.namelist()` (:182-183) -/
def fNames : H U O (List T) := fNamesProp
/-- `self.namelist()`, by the class of the object -/
def names : H U O (List T) := do
  match (← self_).cls with
  | .zip => zfNames
  | .complete => cNames
  | .fast => fNames
/-- `CompleteDirs._name_set()` (:122-123): `self.namelist` is that of the class of the object -/
def cSet : H U O (List T) := do return dedupe (← names)
/-- `FastLookup._name_set_prop` (:192-194) -/
def fSetProp : H U O (List T) := do
  match (← self_).cset with
  | some l => return l
  | none => do let l ← cSet; set_ (fun z => { z with cset := some l }); return l
/-- `FastLookup._name_set()` (:189-190) -/
def fSet : H U O (List T) := fSetProp
/-- `self._name_set()`, by the class of the object -/
def nameSet : H U O (List T) := do
  match (← self_).cls with
  | .zip => raise (.named "AttributeError" "'ZipFile' object has no attribute '_name_set'")
  | .complete => cSet
  | .fast => fSet
/-- `resolve_dir(name)` (:125-133) -/
def resolveDir (n : T) : H U O T := do
  let l ← nameSet
  return if n ∉ l ∧ n ++ [47] ∈ l then n ++ [47] else n
/-- `except KeyError:` of `getinfo` (:141-144) -/
def impliedInfo (n : T) : H U O Inf := do
  let e := PyExc.keyError (str (cs "There is no item named " ++ unicodeRepr n ++ cs " in the archive"))
  if n.getLast? ≠ some 47 then raise e else do
    let l ← nameSet
    if n ∉ l then raise e else return { id := none, name := n }
/-- `CompleteDirs.getinfo(name)` (:135-144) -/
def getInfo (n : T) : H U O Inf := do
  match (← self_).names.lookup n with
  | some i => return i
  | none => impliedInfo n
/-- `CompleteDirs.make(source)` (:146-163) of the class `c`: whether the answer is the source itself, and the archive as it is then -/
def make (c : Cls) : Src O → M U (Bool × Zip O)
  | .zip z => if z.cls ≠ .zip then return (true, z) else return (true, { z with cls := if 114 ∉ z.mode then .complete else c })
  | .other x => do let (_, z) ← Wv.within { cls := c } (stateInit W [x] []); return (false, z)
def writeAll : List T → H U O Unit
  | [] => return ()
  | n :: r => do W.writestr n; writeAll r
/-- `CompleteDirs.inject(zf)` (:165-173); the answer is `zf` itself -/
def inject : H U O Unit := do writeAll W (implied (← names))

/-! ### `_extract_text_encoding` (:197-204) -/

def tooMany (f a : String) : PyExc := .typeError s!"{f}() got multiple values for argument '{a}'"
/-- `sys.pypy_version_info < (7, 3, 19)` -/
def older (v : Int × Int × Int) : Bool := v.1 < 7 || v.1 == 7 && (v.2.1 < 3 || v.2.1 == 3 && v.2.2 < 19)
/-- `_extract_text_encoding(*args, **kwargs)` -/
def extract (a : List O) (k : Kw O) : M U (O × List O × Kw O) := do
  if a ≠ [] ∧ (k.lookup (cs "encoding")).isSome = true then raise (tooMany "_extract_text_encoding" "encoding") else do
    let e := (a.head?.orElse fun _ => k.lookup (cs "encoding")).getD W.none
    let level : Int := 3 + if W.impl = cs "pypy" ∧ older W.pypy = true then 1 else 0
    let e ← W.textEnc e level
    return (e, a.drop 1, k.filter (·.1 ≠ cs "encoding"))

/-! ### `Path` (:207-456) -/

/-- `Path.__init__(root, at)` (:312-323): the attributes `root` and `at`; `root` is what `FastLookup.make` gives -/
def initP (src : Src O) (a : T) : M U ((Bool × Zip O) × T) := do return (← make W .fast src, a)
/-- `_next(at)` (:392-393) for a path of the class `c` -/
def next (c : Nat) (a : T) : H U O Pth := do
  let ((_, z), a) ← low (initP W (.zip (← self_)) a)
  set_ fun _ => z
  return ⟨c, a⟩
/-- `__str__()` (:436-438) -/
def strOf (z : Zip O) (a : T) : T := let root := z.filename.getD (cs ":zipfile:"); if a ≠ [] then joinT root [a] else root
def strP (a : T) : H U O T := do return strOf (← self_) a
/-- `__repr__()` (:440-441) -/
def reprP (p : Pth) : H U O T := do return W.clsName p.cls ++ cs "(" ++ (match (← self_).filename with | some f => unicodeRepr f | none => cs "None") ++ cs ", " ++ unicodeRepr p.at_ ++ cs ")"
/-- A path for `__eq__` and `__hash__`: `root` is the number of the object -/
structure Key where
  cls : Nat
  root : Nat
  at_ : T
deriving DecidableEq, Repr
/-- `__eq__(other)` (:325-332); none is `NotImplemented`. A `ZipFile` is equal to itself only. -/
def eqP (s o : Key) : Option Bool := if s.cls ≠ o.cls then none else some (decide (s.root = o.root ∧ s.at_ = o.at_))
/-- `__hash__()` (:334-335) -/
def hashP (s : Key) : M U Int := W.hash s.root s.at_
/-- `is_dir()` (:395-396) -/
def isDir (a : T) : Bool := a = [] || a.getLast? = some 47
/-- `exists()` (:401-402) -/
def exists_ (a : T) : H U O Bool := do return decide (a ∈ (← nameSet))
/-- `is_file()` (:398-399) -/
def isFile (a : T) : H U O Bool := do return (← exists_ a) && !isDir a
/-- `zip_mode == 'r' and not self.exists()` (:346) -/
def missing (a : T) (m : Nat) : H U O Bool := do if m = 114 then return !(← exists_ a) else return false
/-- `open(mode, *args, pwd=pwd, **kwargs)` (:337-355) -/
def openP (a mode : T) (args : List O) (pwd : O) (kw : Kw O) : H U O Nat := do
  if isDir a = true then raise (.named "IsADirectoryError" (str (← strP a))) else
    match mode with
    | [] => raise (.indexError "string index out of range")
    | m :: _ => do
      if (← missing a m) = true then raise (.named "FileNotFoundError" (str (← strP a))) else do
        let s ← W.zopen a [m] pwd
        if 98 ∈ mode then
          if args ≠ [] ∨ kw ≠ [] then raise (.valueError "encoding args invalid for binary operation") else return s
        else do
          let (e, r, k) ← low (extract W args kw)
          low (W.wrap s e r k)
/-- `filename` (:376-378) -/
def filenameP (a : T) : H U O O := do let q ← low (W.plib (← self_).filename); low (W.pjoin q a)
/-- `_base()` (:357-358) -/
def base (a : T) : H U O O := do if a ≠ [] then low (W.pure_ a) else filenameP W a
/-- `name` (:360-362), `suffix` (:364-366), `suffixes` (:368-370), `stem` (:372-374) -/
def nameP (a : T) : H U O O := do low (W.pattr (← base W a) "name")
def suffixP (a : T) : H U O O := do low (W.pattr (← base W a) "suffix")
def suffixesP (a : T) : H U O O := do low (W.pattr (← base W a) "suffixes")
def stemP (a : T) : H U O O := do low (W.pattr (← base W a) "stem")
/-- `with s as strm: return strm.read()`, for an `__exit__` that gives a false value -/
def withRead (s : Nat) : M U O := do let v ← W.enter s; finallyX (W.read v) (W.exit s)
/-- `read_text(*args, **kwargs)` (:380-383): `mode` and `pwd` in `kwargs` meet the arguments of `open` -/
def readText (a : T) (args : List O) (kw : Kw O) : H U O O := do
  let (e, r, k) ← low (extract W args kw)
  if (k.lookup (cs "mode")).isSome = true then raise (tooMany "Path.open" "mode") else do
    let s ← openP W a (cs "r") (e :: r) ((k.lookup (cs "pwd")).getD W.none) (k.filter (·.1 ≠ cs "pwd"))
    low (withRead W s)
/-- `read_bytes()` (:385-387) -/
def readBytes (a : T) : H U O O := do let s ← openP W a (cs "rb") [] W.none []; low (withRead W s)
/-- `_is_child(path)` (:389-390) -/
def isChild (a p : T) : Bool := dirnameT (rsl p) = rsl a
/-- `filter(self._is_child, map(self._next, names))`, taken to its end -/
def children (c : Nat) (a : T) : List T → H U O (List Pth)
  | [] => return []
  | n :: r => do let q ← next W c n; let l ← children c a r; return if isChild a q.at_ = true then q :: l else l
/-- `iterdir()` (:404-408) -/
def iterdir (p : Pth) : H U O (List Pth) := do
  if isDir p.at_ = false then raise (.valueError "Can't listdir a file") else children W p.cls p.at_ (← names)
/-- `match(path_pattern)` (:410-411) -/
def matchP (a pat : T) : H U O Bool := do low (W.pmatch (← low (W.pure_ a)) pat)
/-- `stat.S_ISLNK(info.external_attr >> 16)` -/
def isLink (attr : Nat) : Bool := (attr >>> 16) &&& 0xF000 = 0xA000
/-- `is_symlink()` (:413-419) -/
def isSymlink (a : T) : H U O Bool := do return isLink (← getInfo a).attr
/-- `map(self._next, filter(matches, names))`, taken to its end -/
def matching (c f : Nat) : List T → H U O (List Pth)
  | [] => return []
  | n :: r => do
    if (← low (W.full f n)) = true then do let q ← next W c n; let l ← matching c f r; return q :: l
    else matching c f r
/-- `glob(pattern)` (:421-428) -/
def glob (p : Pth) (pat : T) : H U O (List Pth) := do
  if pat = [] then raise (.valueError "Unacceptable pattern: ''") else do
    let pre ← low (W.escape p.at_)
    let t ← low (W.trans [47] pat)
    let f ← low (W.compile (pre ++ t))
    matching W p.cls f (← names)
/-- `rglob(pattern)` (:430-431) -/
def rglob (p : Pth) (pat : T) : H U O (List Pth) := glob W p (cs "**/" ++ pat)
/-- `joinpath(*other)` (:443-445) -/
def joinpath (p : Pth) (o : List T) : H U O Pth := do next W p.cls (← resolveDir (joinT p.at_ o))
/-- `str(other.joinpath(*extra))` -/
def joinStr (o : Pth) (extra : List T) : H U O T := do strP (← joinpath W o extra).at_
/-- `relative_to(other, *extra)` (:433-434): `other` is a path in the same archive (none), or in another one, which is given back as it is then -/
def relativeTo (a : T) (oz : Option (Zip O)) (o : Pth) (extra : List T) : H U O (T × Option (Zip O)) := do
  let s ← strP a
  match oz with
  | none => do let t ← joinStr W o extra; return (← low (W.relpath s t), none)
  | some z => do let (t, z) ← low (Wv.within z (joinStr W o extra)); return (← low (W.relpath s t), some z)
/-- The `at` of the parent (:453-455) -/
def parentAt (a : T) : T := let q := dirnameT (rsl a); if q ≠ [] then q ++ [47] else q
/-- `parent` (:449-456): an object of `pathlib` for the root, else a path -/
def parent (p : Pth) : H U O (O ⊕ Pth) := do
  if p.at_ = [] then return .inl (← low (W.pattr (← filenameP W p.at_) "parent")) else return .inr (← next W p.cls (parentAt p.at_))
end
end PyLean.TextLibs.Zp

import PyLean.TextLibs.Zm.Put

/-!
Lib/zipfile/__init__.py:2239-2436, CPython 3.15.2: `PyZipFile`, and `main`. `C` is the type of code objects.
-/

set_option linter.deprecated false
namespace PyLean.TextLibs.Zm

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb PyLean.TextLibs.Zf
open PyLean.TextLibs.Wv (B low self_ set_ lift within)
open PyLean.UnicodeObj (unicodeRepr)

/-- A call of `add_argument`: the names, `nargs`, `metavar`, `help`, and if it is in the group of which exactly one must be given -/
structure Decl where
  names : List T
  nargs : Option T
  metavar : List T
  help : T
  group : Bool
  deriving DecidableEq
structure Args where
  list : Option T := none
  extract : Option (T × T) := none
  create : Option (List T) := none
  test : Option T := none
  encoding : Option T := none
/-- What the class and `main` ask besides: the pure functions `os.path.split`, `splitext` and `basename`; `SourceFileLoader(...).get_data`, `source_to_code`, `path_stats` and `_code_to_timestamp_pyc`; `errText e f` is `PyCompileError(type(e), e, f).msg`; `say` is `print` of the given strs, `sayErr` with `file=sys.stderr`; `parse` makes the parser with this description and these arguments and parses. -/
structure TW (U P C Mt : Type) where
  split : T → T × T
  splitext : T → T × T
  basename : T → T
  isfile : T → M U Bool
  listdir : T → M U (List T)
  getData : T → M U B
  toCode : B → T → M U C
  stats : T → M U (Mt × Int)
  pyc : C → Mt → Int → M U B
  isException : PyExc → Bool
  errText : PyExc → T → M U T
  say : List T → M U Unit
  sayErr : List T → M U Unit
  ofT : T → P
  parse : T → List Decl → M U Args

section
variable {U O P Mt C : Type} (W : ZW U O P Mt) (V : TW U P C Mt)
/-- `PyZipFile.__init__` (:2242-2246) -/
def pyInit (file : FileArg P) (mode : T) (compression : Int) (allow64 : Bool) (optimize : Int) : Z U Unit := do
  zInit W { file, mode, compression, allow64 }
  set_ fun z => { z with optimize := some optimize }
def dotPy : T := cs ".py"
/-- `if self.debug: print(...)` -/
def debugSay (l : List T) : Z U Unit := do if (← self_).debug ≠ 0 then low (V.say l)
/-- `"%s/%s" % (basename, name)` if there is a `basename` -/
def under (base name : T) : T := if base ≠ [] then base ++ [47] ++ name else name
/-- `_get_code(pathname, basename)` (:2328-2366) -/
def getCode (path base : T) : Z U (T × B) := do
  let py := path ++ dotPy
  let name := (V.split (path ++ cs ".pyc")).2
  let src ← low (V.getData py)
  let c ← tryX (do
    debugSay V [cs "Compiling", py]
    let c ← low (V.toCode src name)
    return some c) fun e => if V.isException e = true then some (do
      low (do V.say [← V.errText e py])
      return none) else none
  match c with
  | none => return (under base (V.split py).2, src)
  | some c => do
    let (mtime, size) ← low (V.stats py)
    let b ← low (V.pyc c mtime size)
    return (under base name, b)
/-- `a <= b` for strs -/
def leT : T → T → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: r, b :: s => if a < b then true else if b < a then false else leT r s
def insertT (x : T) : List T → List T
  | [] => [x]
  | y :: r => if leT x y = true then x :: y :: r else y :: insertT x r
def sortT (l : List T) : List T := l.foldr insertT []
/-- The code of a file goes into the archive; `text` is what a line says before the name. -/
def addCode (text path base : T) : Z U Unit := do
  let (name, b) ← getCode V path base
  debugSay V [text, name]
  writestr W (.inl name) (.inr b) none none
def skipped (label path : T) : T := label ++ [32] ++ unicodeRepr path ++ cs " skipped by filterfunc"
/-- `if filterfunc and not filterfunc(path)` -/
def leftOut (filter : Option (T → M U Bool)) (path : T) : Z U Bool := match filter with
  | none => return false
  | some f => do return !(← low (f path))
def adding : T := cs "Adding"
/-- `path[0:-3]` -/
def cut3 (p : T) : T := p.take (p.length - 3)
/-- What the loops over a directory do with a file that ends with `.py` (:2294-2302, :2310-2318) -/
def addPy (filter : Option (T → M U Bool)) (path base : T) : Z U Unit := do
  if (← leftOut filter path) = true then debugSay V [skipped (cs "file") path] else addCode W V adding (cut3 path) base
/-- The loop over a package (:2283-2302); `again` is the recursive call -/
def packLoop (filter : Option (T → M U Bool)) (again : P → T → Z U Unit) (path base : T) : List T → Z U Unit
  | [] => return ()
  | f :: l => do
    let p := W.paths.join path f
    if (← low (W.paths.isdir p)) = true then do
      if (← low (V.isfile (W.paths.join p (cs "__init__.py")))) = true then again (V.ofT p) base
    else if (V.splitext f).2 = dotPy then addPy W V filter p base
    packLoop filter again path base l
/-- The loop over any other directory (:2307-2318) -/
def flatLoop (filter : Option (T → M U Bool)) (path base : T) : List T → Z U Unit
  | [] => return ()
  | f :: l => do
    if (V.splitext f).2 = dotPy then addPy W V filter (W.paths.join path f) base
    flatLoop filter path base l
/-- One call of `writepy(pathname, basename, filterfunc)` (:2248-2326) -/
def writepyOnce (filter : Option (T → M U Bool)) (again : P → T → Z U Unit) (path : P) (base : T) : Z U Unit := do
    let path ← low (W.fspath path)
    if (← leftOut filter path) = true then do
      if (← self_).debug ≠ 0 then do
        let d ← low (W.paths.isdir path)
        low (V.say [skipped (if d = true then cs "path" else cs "file") path])
      return ()
    if (← low (W.paths.isdir path)) = true then do
      let init := W.paths.join path (cs "__init__.py")
      if (← low (V.isfile init)) = true then do
        let base := under base (V.split path).2
        debugSay V [cs "Adding package in", path, cs "as", base]
        addCode W V adding (cut3 init) base
        let l := sortT (← low (V.listdir path))
        if cs "__init__.py" ∉ l then raise (.valueError "list.remove(x): x not in list")
        packLoop W V filter again path base (l.erase (cs "__init__.py"))
      else do
        debugSay V [cs "Adding files from directory", path]
        flatLoop W V filter path base (sortT (← low (V.listdir path)))
    else do
      if path.drop (path.length - 3) ≠ dotPy then raise (.named "RuntimeError" "Files added with writepy() must end with \".py\"")
      addCode W V (cs "Adding file") (cut3 path) base
/-- `writepy`, at most so many directories deep -/
def writepy (filter : Option (T → M U Bool)) : Nat → P → T → Z U Unit
  | 0 => fun _ _ => raise .modelFuel
  | k + 1 => writepyOnce W V filter (writepy filter k)
/-! ### `main` (:2369-2436) -/

def decls : List Decl := [
  ⟨[cs "-l", cs "--list"], none, [cs "<zipfile>"], cs "Show listing of a zipfile", true⟩,
  ⟨[cs "-e", cs "--extract"], some (cs "2"), [cs "<zipfile>", cs "<output_dir>"], cs "Extract zipfile into target dir", true⟩,
  ⟨[cs "-c", cs "--create"], some (cs "+"), [cs "<name>", cs "<file>"], cs "Create zipfile from sources", true⟩,
  ⟨[cs "-t", cs "--test"], none, [cs "<zipfile>"], cs "Test if a zipfile is valid", true⟩,
  ⟨[cs "--metadata-encoding"], none, [cs "<encoding>"], cs "Specify encoding of member names for `-l`, `-e` and `-t`", false⟩]
def description : T := cs "A simple command-line interface for zipfile module."
/-- `with ZipFile(file, mode, metadata_encoding=enc) as zf: body` -/
def withZip {α : Type} (file mode : T) (enc : Option T) (body : Z U α) : M U α := do
  let (a, _) ← within ({} : Zip) (do
    zInit W { file := .name file, mode, menc := enc }
    finallyX body (zClose W))
  return a
def addLoop (again : T → T → Z U Unit) (path zp : T) : List T → Z U Unit
  | [] => return ()
  | n :: l => do
    again (W.paths.join path n) (W.paths.join zp n)
    addLoop again path zp l
/-- One call of `addToZip(zf, path, zippath)` (:2418-2426) -/
def addOnce (fuel : Nat) (again : T → T → Z U Unit) (path zp : T) : Z U Unit := do
    if (← low (V.isfile path)) = true then zWrite W fuel (V.ofT path) (some zp) (some 8) none
    else if (← low (W.paths.isdir path)) = true then do
      if zp ≠ [] then zWrite W fuel (V.ofT path) (some zp) none none
      addLoop W again path zp (sortT (← low (V.listdir path)))
    else return ()
/-- `addToZip`, at most so many directories deep -/
def addToZip (fuel : Nat) : Nat → T → T → Z U Unit
  | 0 => fun _ _ => raise .modelFuel
  | k + 1 => addOnce W V fuel (addToZip fuel k)
/-- The name in the archive for an argument (:2431-2435) -/
def topName (path : T) : T :=
  let z := V.basename path
  let z := if z = [] then V.basename (W.paths.dirname path) else z
  if z ∈ [[], cs ".", cs ".."] then [] else z
def addAll (fuel depth : Nat) : List T → Z U Unit
  | [] => return ()
  | p :: l => do
    addToZip W V fuel depth p (topName W V p)
    addAll fuel depth l
def main (fuel depth : Nat) : M U Unit := do
  let a ← V.parse description decls
  match a.test, a.list, a.extract, a.create with
  | some src, _, _, _ => do
    let bad ← withZip W src (cs "r") a.encoding (testzip W fuel)
    if (bad.getD []) ≠ [] then V.say [cs "The following enclosed file is corrupted: " ++ unicodeRepr (bad.getD [])]
    V.say [cs "Done testing"]
  | none, some src, _, _ => withZip W src (cs "r") a.encoding (printdir fun l => V.say [l])
  | none, none, some (src, dir), _ => withZip W src (cs "r") a.encoding (extractall W fuel (some (V.ofT dir)) none .none_)
  | none, none, none, some l => do
    if (a.encoding.getD []) ≠ [] then do
      V.sayErr [cs "Non-conforming encodings not supported with -c."]
      raise (.named "SystemExit" "1")
    match l with
    | [] => raise (.indexError "pop from empty list")
    | name :: files => withZip W name (cs "w") none (addAll W V fuel depth files)
  | none, none, none, none => return ()
end
end PyLean.TextLibs.Zm

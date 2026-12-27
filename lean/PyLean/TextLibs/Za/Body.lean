import PyLean.TextLibs.Lc.Body

/-!
Lib/zipapp.py, CPython 3.15.2: the bodies. `U` is everything that can change, `A` the type of the archives and paths that are given, `F` that of open files. What the file asks of paths, files,
`zipfile`, `shutil`, `argparse` and codecs is a step.
-/

namespace PyLean.TextLibs.Za

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb
open PyLean.TextLibs.Lc (cut split)

/-- An `add_argument` call: the names, `action='store_true'`, `default` given as None, `default` given as False, and `help` -/
structure Decl where
  names : List T
  flag : Bool
  dNone : Bool
  dFalse : Bool
  help : T
/-- What `parse_args` gives -/
structure Args where
  source : T
  output : Option T
  python : Option T
  main : Option T
  compress : Bool
  info : Bool

structure World (U A F : Type) where
  /-- `isinstance(a, (str, os.PathLike))`, and `a` as the file that it is if it is not one of these -/
  isPath : A → Bool
  file : A → F
  /-- None, given as an archive -/
  noneA : A
  open_ : A → T → M U F
  close : F → M U Unit
  read : F → Int → M U T
  readline : F → M U T
  write : F → T → M U Unit
  /-- `shutil.copyfileobj(src, dst)` -/
  copy : F → F → M U Unit
  /-- `.encode(shebang_encoding)`, `.decode(shebang_encoding)` -/
  encode : T → M U T
  decode : T → M U T
  /-- `os.stat(a).st_mode`, `os.chmod(a, mode)` -/
  mode : A → M U Nat
  chmod : A → Nat → M U Unit
  hasattr : A → T → M U Bool
  /-- `pathlib.Path(a)` and its methods -/
  path : A → M U A
  isFile : A → M U Bool
  exists_ : A → M U Bool
  child : A → T → M U A
  suffix : A → T → M U A
  /-- `sorted(a.rglob('*'))` -/
  tree : A → M U (List A)
  rel : A → A → M U A
  posix : A → M U T
  text : A → M U T
  /-- `a == b` and equal hashes -/
  same : A → A → Bool
  isIdent : T → Bool
  /-- `zipfile.ZipFile(fd, 'w', compression=ZIP_DEFLATED if b else ZIP_STORED)`, its `write` and `writestr` -/
  zip : F → Bool → M U F
  zwrite : F → A → T → M U Unit
  zstr : F → T → T → M U Unit
  zclose : F → M U Unit
  /-- `ArgumentParser()`, the calls of `add_argument`, and `parse_args(args)` -/
  parse : List Decl → M U Args
  ofT : T → A
  /-- `os.path.isfile`, `exists`, `samefile` -/
  isfileT : T → M U Bool
  existsT : T → M U Bool
  samefile : T → T → M U Bool
  print : T → M U Unit

section
variable {U A F : Type} (W : World U A F)

/-- `with _maybe_open(archive, mode) as f:` with the body `k`, :38-43 -/
def maybeOpen {α : Type} (a : A) (mode : T) (k : F → M U α) : M U α :=
  if W.isPath a = true then do
    let f ← W.open_ a mode
    finallyX (k f) (W.close f)
  else k (W.file a)
/-- An interpreter that is true -/
def given : Option T → Bool
  | none => false
  | some [] => false
  | some _ => true
/-- `_write_file_prefix(f, interpreter)`, :46-50 -/
def writePrefix (f : F) : Option T → M U Unit
  | none => return ()
  | some [] => return ()
  | some i => do W.write f (cs "#!" ++ (← W.encode i) ++ cs "\n")
/-- The start of the source without its shebang line, :58-62 -/
def skipLine (src : F) : M U T := do
  let two ← W.read src 2
  if two = cs "#!" then
    let _ ← W.readline src
    return []
  else return two
/-- `os.chmod(a, os.stat(a).st_mode | stat.S_IEXEC)` -/
def makeExec (a : A) : M U Unit := do W.chmod a ((← W.mode a) ||| 64)
/-- `_copy_archive(archive, new_archive, interpreter)`, :53-73 -/
def copyArchive (a new : A) (i : Option T) : M U Unit := do
  maybeOpen W a (cs "rb") fun src => do
    let two ← skipLine W src
    maybeOpen W new (cs "wb") fun dst => do
      writePrefix W dst i
      W.write dst two
      W.copy src dst
  if given i = true ∧ W.isPath new = true then makeExec W new else return ()

def zipErr (s : String) : PyExc := .named "ZipAppError" s
/-- `all(part.isidentifier() for part in s.split('.'))` -/
def dottedOk (s : T) : Bool := (split 46 s).all W.isIdent
def mainText (mod fn : T) : T := cs "# -*- coding: utf-8 -*-\nimport " ++ mod ++ cs "\n" ++ mod ++ cs "." ++ fn ++ cs "()\n"
/-- The text of `__main__.py`, :120-128 -/
def mainPy (main : T) : Py T :=
  match cut 58 main with
  | some (mod, fn) => if dottedOk W mod = true ∧ dottedOk W fn = true then .ok (mainText mod fn) else .error (zipErr ("Invalid entry point: " ++ String.ofList (main.map Char.ofNat)))
  | none => .error (zipErr ("Invalid entry point: " ++ String.ofList (main.map Char.ofNat)))
/-- `d[k] = v` -/
def put (d : List (A × A)) (k v : A) : List (A × A) := match d with
  | [] => [(k, v)]
  | (k', v') :: r => if W.same k' k = true then (k', v) :: r else (k', v') :: put r k v
/-- The loop over the files, :137-141 -/
def filesToAdd (src : A) (filter : Option (A → M U Bool)) : List A → List (A × A) → M U (List (A × A))
  | [], d => return d
  | p :: r, d => do
    let q ← W.rel p src
    let b ← match filter with | none => pure true | some f => f q
    filesToAdd src filter r (if b = true then put W d p q else d)
def addAll (z : F) : List (A × A) → M U Unit
  | [] => return ()
  | (p, q) :: r => do W.zwrite z p (← W.posix q); addAll z r
/-- `hasattr(source, 'read') and hasattr(source, 'readline')` -/
def hasBoth (a : A) : M U Bool := do if (← W.hasattr a (cs "read")) = true then W.hasattr a (cs "readline") else return false
/-- :97-103: the source, as a path if it is no file object, and whether it is a file -/
def sourceOf (a : A) : M U (A × Bool) := do
  if (← hasBoth W a) = true then return (a, true) else
    let p ← W.path a
    return (p, ← W.isFile p)
/-- `target`, :129-132 -/
def targetOf (src : A) : Option A → M U A
  | none => W.suffix src (cs ".pyz")
  | some t => do if (← W.hasattr t (cs "write")) = true then return t else W.path t
/-- The files are written, :161-169 -/
def writeZip (t : A) (i : Option T) (deflate : Bool) (files : List (A × A)) (py : Option T) : M U Unit :=
  maybeOpen W t (cs "wb") fun fd => do
    writePrefix W fd i
    let z ← W.zip fd deflate
    finallyX (do
      addAll W z files
      match py with | none => return () | some t => W.zstr z (cs "__main__.py") t) (W.zclose z)
/-- `if interpreter and not hasattr(target, 'write'):`, :171-172 -/
def execTarget (t : A) (i : Option T) : M U Unit :=
  if given i = true then do if (← W.hasattr t (cs "write")) = true then return () else makeExec W t
  else return ()
/-- From a directory, :110-172 -/
def fromDir (src : A) (target : Option A) (i main : Option T) (filter : Option (A → M U Bool)) (deflate : Bool) : M U Unit := do
  if (← W.exists_ src) = false then raise (zipErr "Source does not exist") else
  let has ← W.isFile (← W.child src (cs "__main__.py"))
  if given main = true ∧ has = true then raise (zipErr "Cannot specify entry point if the source has __main__.py") else
  if given main = false ∧ has = false then raise (zipErr "Archive has no entry point") else
  let py ← Wv.lift (if given main = true then (mainPy W (main.getD [])).map some else .ok none)
  let t ← targetOf W src target
  let files ← filesToAdd W src filter (← W.tree src) []
  if files.any (fun p => W.same p.1 t) = true then raise (zipErr ("The target archive " ++ String.ofList ((← W.text t).map Char.ofNat) ++ " overwrites one of the source files.")) else
  writeZip W t i deflate files py
  execTarget W t i
/-- `create_archive(source, target, interpreter, main, filter, compressed)`, :76-172 -/
def createArchive (source : A) (target : Option A) (i main : Option T) (filter : Option (A → M U Bool)) (compressed : Bool) : M U Unit := do
  let x ← sourceOf W source
  if x.2 = true then copyArchive W x.1 (target.getD W.noneA) i else fromDir W x.1 target i main filter compressed
/-- `bytes.strip()` -/
def isWs (c : Nat) : Bool := decide (9 ≤ c ∧ c ≤ 13 ∨ c = 32)
def bstrip (s : T) : T := ((s.dropWhile isWs).reverse.dropWhile isWs).reverse
/-- `get_interpreter(archive)`, :175-178 -/
def getInterpreter (a : A) : M U (Option T) :=
  maybeOpen W a (cs "rb") fun f => do
    if (← W.read f 2) = cs "#!" then return some (← W.decode (bstrip (← W.readline f))) else return none

/-- The arguments of the command, :191-206 -/
def decls : List Decl := [
  { names := [cs "--output", cs "-o"], flag := false, dNone := true, dFalse := false, help := cs "The name of the output archive. Required if `SOURCE` is an archive." },
  { names := [cs "--python", cs "-p"], flag := false, dNone := true, dFalse := false, help := cs "The name of the Python interpreter to use (default: no shebang line)." },
  { names := [cs "--main", cs "-m"], flag := false, dNone := true, dFalse := false, help := cs "The main function of the application (default: use an existing `__main__.py`)." },
  { names := [cs "--compress", cs "-c"], flag := true, dNone := false, dFalse := false, help := cs "Compress files with the deflate method. Files are stored uncompressed by default." },
  { names := [cs "--info"], flag := true, dNone := false, dFalse := true, help := cs "Display the interpreter from the archive." },
  { names := [cs "source"], flag := false, dNone := false, dFalse := false, help := cs "Source directory (or existing archive)." }]
def quit (s : String) : PyExc := .named "SystemExit" s
/-- `--info`, :211-216 -/
def showInfo (a : Args) : M U Unit := do
  if (← W.isfileT a.source) = false then raise (quit "Can only get info for an archive file") else
  let i ← getInterpreter W (W.ofT a.source)
  W.print (cs "Interpreter: " ++ if given i = true then i.getD [] else cs "<none>")
  raise (quit "0")
/-- `args.output is None or (os.path.exists(args.output) and os.path.samefile(args.source, args.output))` -/
def inPlace (a : Args) : M U Bool := match a.output with
  | none => return true
  | some o => do if (← W.existsT o) = true then W.samefile a.source o else return false
/-- `main(args)`, :181-227 -/
def main : M U Unit := do
  let a ← W.parse decls
  if a.info = true then showInfo W a else
  let go := createArchive W (W.ofT a.source) (a.output.map W.ofT) a.python a.main none a.compress
  if (← W.isfileT a.source) = true then
    if (← inPlace W a) = true then raise (quit "In-place editing of archives is not supported") else
    if given a.main = true then raise (quit "Cannot change the main function when copying") else go
  else go
end
end PyLean.TextLibs.Za

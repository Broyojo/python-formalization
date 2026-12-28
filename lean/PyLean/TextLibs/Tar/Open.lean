import PyLean.TextLibs.Tar.Walk

/-!
How an archive is opened: `__init__`, `open`, `taropen`, `gzopen`, `bz2open`, `xzopen`, `zstopen` (Lib/tarfile.py:1816-2181), `is_tarfile` (:3129-3145) and `__getattr__` (:3249-3255).
-/

set_option linter.unusedVariables false
namespace PyLean.TextLibs.Taf

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Ta
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)

/-- The arguments of `__init__` but for name, mode and fileobj; for those that begin with None, `none` is None. -/
structure Args where
  fmt : Option Int := none
  dereference : Option Bool := none
  ignoreZeros : Option Bool := none
  encoding : Option T := none
  errors : T := cs "surrogateescape"
  pax : Option (List (T × T)) := none
  debug : Option Int := none
  errorlevel : Option Int := none
  copybufsize : Option Int := none
  stream : Bool := false
  deriving DecidableEq
/-- The attributes of the class, which an object has as long as it has no own -/
structure Cls where
  cls : T
  fmt : Int
  dereference : Bool
  ignoreZeros : Bool
  encoding : T
  debug : Int
  errorlevel : Int
  deriving DecidableEq
/-- What a new object needs of the outside: `os.path.exists`, `os.path.abspath`, `builtins.open`; whether the file object is true; its `name`, if it has one that is str, and its `mode`, if it has one -/
structure OpenW (U F : Type) extends WalkW U F where
  exists_ : Option T → M U Bool
  abspath : T → M U T
  openF : Option T → T → M U F
  truth : F → M U Bool
  nameOf : F → M U (Option T)
  modeOf : F → M U (Option T)

/-- A method `m` of an archive `t` that only this code has; `g` makes the result of what it gives and the archive then. After an exception nobody has the archive. -/
def onNew {U F α β : Type} (t : TF F) (m : AM U F α) (g : α → TF F → β) : M U β := fun u => match m (t, u) with
  | (.ok a, s, u) => (.ok (g a s), u)
  | (.error e, _, u) => (.error e, u)
section
variable {U F : Type} (W : OpenW U F)
def badMode : PyExc := .valueError "mode must be 'r', 'a', 'w' or 'x'"
def modes (m : T) : Option T := if m = cs "r" then some (cs "rb") else if m = cs "a" then some (cs "r+b") else if m = cs "w" then some (cs "wb") else if m = cs "x" then some (cs "xb") else none
/-- The object when its attributes have been set (:1852-1885), but for the offset -/
def fresh (C : Cls) (a : Args) (f : F) (name : Option T) (mode raw : T) (ext : Bool) : TF F :=
  let fmt := a.fmt.getD C.fmt
  { cls := C.cls, name, mode, rawMode := raw, fileobj := f, ext, stream := a.stream, fmt, dereference := a.dereference.getD C.dereference, ignoreZeros := a.ignoreZeros.getD C.ignoreZeros, encoding := a.encoding.getD C.encoding, errors := a.errors,
    pax := if fmt = 2 then a.pax.getD [] else [], debug := a.debug.getD C.debug, errorlevel := a.errorlevel.getD C.errorlevel, copybufsize := a.copybufsize, closed := false, members := [], loaded := false, offset := 0, inodes := [], unames := [], gnames := [], first := none, made := 0 }
/-- One pass of `while True` for mode 'a' (:1896-1905) -/
def appendPass (n : Nat) (_ : Unit) : AM U F (Unit ⊕ Unit) := do
  let s ← self_
  low (W.seek s.fileobj s.offset)
  catch_ (fun e => e.className ∈ headerErrs) (do
    let t ← readOne W.toFileW n
    set_ fun s => { s with members := s.members ++ [⟨s.made, t⟩], made := s.made + 1 }
    return .inl ()) fun e => do
      if e.className = "EOFHeaderError" then do
        let s ← self_
        low (W.seek s.fileobj s.offset)
        return .inr ()
      else raise (readErr e.message)
/-- :1889-1891 -/
def initFirst (n : Nat) : AM U F Unit := do
  if (← self_).mode = cs "r" then do
    set_ fun s => { s with first := some none }
    let m ← next W.toWalkW n
    set_ fun s => { s with first := some m }
  else pure ()
/-- :1893-1905 -/
def initAppend (n : Nat) : AM U F Unit := do
  if (← self_).mode = cs "a" then loopM (appendPass W n) n () else pure ()
/-- :1907-1913 -/
def initWrite : AM U F Unit := do
  if (← self_).mode ∈ ([cs "a", cs "w", cs "x"] : List T) then do
    set_ fun s => { s with loaded := true }
    if (← self_).pax = [] then pure ()
    else do
      let buf ← lift (createPaxGlobal W.txt (← self_).pax)
      low (W.write (← self_).fileobj buf)
      set_ fun s => { s with offset := s.offset + buf.length }
  else pure ()
/-- The `try` of `__init__` (:1888-1913) -/
def initRead (n : Nat) : AM U F Unit := do
  initFirst W n
  initAppend W n
  initWrite W
/-- `except: ...; raise` (:1914-1918) -/
def initGuard (n : Nat) : AM U F Unit := catch_ (fun _ => true) (initRead W n) fun e => do
  closeOwn W.toFileW
  set_ fun s => { s with closed := true }
  raise e
/-- `os.path.abspath(name) if name else None` -/
def absName (name : Option T) : M U (Option T) := match name with
  | some t => if t = [] then return none else do return some (← W.abspath t)
  | none => return none
/-- From :1848 on, with the file and the values of name, mode, _mode and _extfileobj -/
def build (C : Cls) (n : Nat) (a : Args) (f : F) (name : Option T) (mode raw : T) (ext : Bool) : M U (TF F) := do
  let name ← absName W name
  let offset ← W.tell f
  onNew { fresh C a f name mode raw ext with offset := offset } (initGuard W n) fun _ s => s
/-- :1834-1840 -/
def openOwn (C : Cls) (n : Nat) (a : Args) (name : Option T) (mode raw : T) : M U (TF F) :=
  if mode = cs "a" then do
    if ← W.exists_ name then build W C n a (← W.openF name raw) name mode raw false
    else build W C n a (← W.openF name (cs "wb")) name (cs "w") (cs "wb") false
  else do build W C n a (← W.openF name raw) name mode raw false
/-- :1834-1847, with the `_mode` of the mode -/
def initWith (C : Cls) (n : Nat) (a : Args) (name : Option T) (mode raw : T) : Option F → M U (TF F)
  | none => openOwn W C n a name mode raw
  | some f => do
    if ← W.truth f then do
      let name ← if name = none then W.nameOf f else pure name
      build W C n a f name mode ((← W.modeOf f).getD raw) true
    else openOwn W C n a name mode raw
/-- `__init__` (:1816-1918) as the call of the class: the new object; if it raises, there is none. -/
def init (C : Cls) (n : Nat) (name : Option T) (mode : T) (fileobj : Option F) (a : Args) : M U (TF F) :=
  match modes mode with
  | none => raise badMode
  | some raw => initWith W C n a name mode raw fileobj

/-! ### `open` and the constructors for a compression -/

/-- `**kwargs`: the arguments of `__init__`, and those that only some constructors know; `none` is not given. -/
structure Kw extends Args where
  compresslevel : Option Int := none
  preset : Option (Option Int) := none
  mtime : Option Num := none
  level : Option (Option Int) := none
  options : Option (Option Nat) := none
  dict : Option (Option Nat) := none
  deriving DecidableEq
/-- The files of the compression modules: `import`, and the constructors with their arguments; the source is a file or a name. `stream` is `_Stream(name, mode, comptype, fileobj, bufsize, compresslevel, preset, mtime)`. `deprecated` is `warnings._deprecated("version", remove=(3, 20))`. `hasRead` is `hasattr(name, "read")`. -/
structure CompW (U F : Type) extends OpenW U F where
  imp : String → M U Unit
  gzip : Option T → T → Int → Option F → Num → M U F
  bz2 : F ⊕ Option T → T → Int → M U F
  xz : F ⊕ Option T → T → Option Int → M U F
  zst : F ⊕ Option T → T → Option Int → Option Nat → Option Nat → M U F
  stream : Option T → T → T → Option F → Int → Int → Option Int → Num → M U F
  deprecated : M U Unit
end
section
variable {U F : Type} (W : CompW U F) (C : Cls) (n : Nat)
/-- The first keyword that `__init__` does not know -/
def unknown (k : Kw) : Option String := if k.compresslevel.isSome then some "compresslevel" else if k.preset.isSome then some "preset" else if k.level.isSome then some "level" else if k.options.isSome then some "options" else if k.dict.isSome then some "zstd_dict" else none
/-- `cls(name, mode, fileobj, **kwargs)` -/
def construct (name : Option T) (mode : T) (fileobj : Option F) (k : Kw) : M U (TF F) := match unknown k with
  | some w => raise (.typeError ("TarFile.__init__() got an unexpected keyword argument '" ++ w ++ "'"))
  | none => init W.toOpenW C n name mode fileobj k.toArgs
/-- `taropen` (:2042-2047) -/
def taropen (name : Option T) (mode : T) (fileobj : Option F) (k : Kw) : M U (TF F) :=
  if mode ∈ ([cs "r", cs "a", cs "w", cs "x"] : List T) then construct W C n name mode fileobj k else raise badMode
def badMode3 : PyExc := .valueError "mode must be 'r', 'w' or 'x'"
def isRWX (mode : T) : Bool := decide (mode ∈ ([cs "r", cs "w", cs "x"] : List T))
/-- `try: import ... except ImportError: raise CompressionError(...)` -/
def impOr (m : String) : M U Unit := catch_ (W.isA "ImportError") (W.imp m) fun _ => raise (.named "CompressionError" (m ++ " module is not available"))
/-- The last part of the four: `taropen` on the new file `f`. An exception with `bad` closes it and is in mode 'r' a ReadError; another with `other` closes it and goes on; the file is the archive's own. -/
def inner (bad other : PyExc → Bool) (text : String) (name : Option T) (mode : T) (f : F) (k : Kw) : M U (TF F) := do
  let t ← catch_ (fun e => bad e || other e) (taropen W C n name mode (some f) k) fun e => do
    W.close f
    if bad e = true ∧ mode = cs "r" then raise (readErr text) else raise e
  return { t with ext := false }
/-- `fileobj or name` -/
def orName (fileobj : Option F) (name : Option T) : M U (F ⊕ Option T) := match fileobj with
  | none => return .inr name
  | some f => do if ← W.truth f then return .inl f else return .inr name
/-- `gzopen` (:2050-2081) -/
def gzopen (name : Option T) (mode : T) (fileobj : Option F) (k : Kw) : M U (TF F) :=
  if isRWX mode = false then raise badMode3 else do
  impOr W "gzip"
  let f ← catch_ (W.isA "OSError") (W.gzip name (mode ++ cs "b") (k.compresslevel.getD 6) fileobj (k.mtime.getD .none)) fun e =>
    if fileobj.isSome = true ∧ mode = cs "r" then raise (readErr "not a gzip file") else raise e
  inner W C n (W.isA "OSError") (fun _ => true) "not a gzip file" name mode f { k with compresslevel := none, mtime := none }
/-- `bz2open` (:2084-2109) -/
def bz2open (name : Option T) (mode : T) (fileobj : Option F) (k : Kw) : M U (TF F) :=
  if isRWX mode = false then raise badMode3 else do
  impOr W "bz2"
  let f ← W.bz2 (← orName W fileobj name) mode (k.compresslevel.getD 9)
  inner W C n (fun e => W.isA "OSError" e || W.isA "EOFError" e) (fun _ => true) "not a bzip2 file" name mode f { k with compresslevel := none }
/-- `xzopen` (:2112-2137) -/
def xzopen (name : Option T) (mode : T) (fileobj : Option F) (k : Kw) : M U (TF F) :=
  if isRWX mode = false then raise badMode3 else do
  impOr W "lzma"
  let f ← W.xz (← orName W fileobj name) mode (k.preset.getD none)
  inner W C n (fun e => W.isA "lzma.LZMAError" e || W.isA "EOFError" e) (fun _ => true) "not an lzma file" name mode f { k with preset := none }
/-- `zstopen` (:2140-2172); its last clause is `except Exception`. -/
def zstopen (name : Option T) (mode : T) (fileobj : Option F) (k : Kw) : M U (TF F) :=
  if isRWX mode = false then raise badMode3 else do
  impOr W "compression.zstd"
  let f ← W.zst (← orName W fileobj name) mode (k.level.getD none) (k.options.getD none) (k.dict.getD none)
  inner W C n (fun e => W.isA "zstd.ZstdError" e || W.isA "EOFError" e) (W.isA "Exception") "not a zstd file" name mode f { k with level := none, options := none, dict := none }
/-- The keys of OPEN_METH -/
def known : List T := [cs "tar", cs "gz", cs "bz2", cs "xz", cs "zst"]
/-- `getattr(cls, cls.OPEN_METH[comptype])` for a key `comptype` -/
def methodOf (comptype : T) : Option T → T → Option F → Kw → M U (TF F) :=
  if comptype = cs "gz" then gzopen W C n else if comptype = cs "bz2" then bz2open W C n else if comptype = cs "xz" then xzopen W C n else if comptype = cs "zst" then zstopen W C n else taropen W C n
/-- `e!r` of an exception with one text -/
def excRepr (e : PyExc) : T := cs e.className ++ cs "(" ++ UnicodeObj.unicodeRepr (cs e.message) ++ cs ")"
/-- `for comptype in sorted(cls.OPEN_METH, key=not_compressed)` (:1977-1994) with `error_msgs` -/
def tryAll (name : Option T) (fileobj : Option F) (k : Kw) : List T → List T → M U (TF F)
  | [], msgs => raise (readErr (Zf.str (cs "file could not be opened successfully:\n" ++ List.intercalate [10] msgs)))
  | c :: r, msgs => do
    let saved ← match fileobj with | some f => (do return some (← W.tell f)) | none => pure none
    let res : TF F ⊕ PyExc ← catch_ (fun e => e.className = "ReadError" ∨ e.className = "CompressionError") (do return .inl (← methodOf W C n c name (cs "r") fileobj k)) fun e => do
      match fileobj, saved with | some f, some p => W.seek f p | _, _ => pure ()
      return .inr e
    match res with
    | .inl t => return t
    | .inr e => tryAll name fileobj k r (msgs ++ [cs "- method " ++ c ++ cs ": " ++ excRepr e])
def orT (a b : T) : T := if a = [] then b else a
/-- The two parts of `mode.split(c, 1)`, for a `mode` with `c`, `or "r"` and `or "tar"` -/
def front (c : Nat) (m : T) : T := orT (m.takeWhile (· ≠ c)) (cs "r")
def back (c : Nat) (m : T) : T := orT ((m.dropWhile (· ≠ c)).drop 1) (cs "tar")
/-- The branch for a stream (:2009-2034) -/
def openStream (name : Option T) (filemode comptype : T) (fileobj : Option F) (bufsize : Int) (k : Kw) : M U (TF F) :=
  if filemode ∉ ([cs "r", cs "w"] : List T) then raise (.valueError "mode must be 'r' or 'w'")
  else if k.compresslevel.isSome = true ∧ comptype ∉ ([cs "gz", cs "bz2"] : List T) then raise (.valueError "compresslevel is only valid for w|gz and w|bz2 modes")
  else if k.preset.isSome = true ∧ comptype ≠ cs "xz" then raise (.valueError "preset is only valid for w|xz mode")
  else do
    let f ← W.stream name filemode comptype fileobj bufsize (k.compresslevel.getD 6) (k.preset.getD none) (k.mtime.getD .none)
    let t ← catch_ (fun _ => true) (construct W C n name filemode (some f) { k with compresslevel := none, preset := none, mtime := none }) fun e => do
      W.close f
      raise e
    return { t with ext := false }
/-- `if not name and not fileobj` -/
def nothing (name : Option T) (fileobj : Option F) : M U Bool := if name = none ∨ name = some [] then (match fileobj with | none => pure true | some f => do return !(← W.truth f)) else pure false
/-- :1976-2039 -/
def byMode (name : Option T) (mode : T) (fileobj : Option F) (bufsize : Int) (k : Kw) : M U (TF F) :=
  if mode = cs "r" ∨ mode = cs "r:*" then tryAll W C n name fileobj k [cs "gz", cs "bz2", cs "xz", cs "zst", cs "tar"] []
  else if 58 ∈ mode then
    if back 58 mode ∈ known then methodOf W C n (back 58 mode) name (front 58 mode) fileobj k
    else raise (.named "CompressionError" (Zf.str (cs "unknown compression type " ++ UnicodeObj.unicodeRepr (back 58 mode))))
  else if 124 ∈ mode then openStream W C n name (front 124 mode) (back 124 mode) fileobj bufsize k
  else if mode ∈ ([cs "a", cs "w", cs "x"] : List T) then taropen W C n name mode fileobj k else raise (.valueError "undiscernible mode")
/-- `open` (:1932-2039) -/
def openTar (name : Option T) (mode : T) (fileobj : Option F) (bufsize : Int) (k : Kw) : M U (TF F) := do
  if ← nothing W name fileobj then raise (.valueError "nothing to open") else byMode W C n name mode fileobj bufsize k
/-- The subclasses of TarError, and itself -/
def tarErrs : List String := ["TarError", "ExtractError", "ReadError", "CompressionError", "StreamError", "FilterError", "AbsolutePathError", "OutsideDestinationError", "SpecialFileError", "AbsoluteLinkError", "LinkOutsideDestinationError", "LinkFallbackError"] ++ headerErrs
/-- :3136-3141 -/
def firstOpen (src : F ⊕ T) : M U (TF F) := match src with
  | .inl f => do
    let pos ← W.tell f
    let t ← openTar W C n none (cs "r") (some f) 10240 {}
    W.seek f pos
    return t
  | .inr name => openTar W C n (some name) (cs "r") none 10240 {}
/-- `is_tarfile(name)` (:3129-3145) for a file (`.inl`) or a name -/
def isTarfile (src : F ⊕ T) : M U Bool := catch_ (fun e => e.className ∈ tarErrs) (do
  let t ← firstOpen W C n src
  onNew t (close W.toFileW) fun _ _ => true) fun _ => return false
/-- `__getattr__(name)` of the module (:3249-3255) -/
def moduleAttr (name : T) : M U T :=
  if name = cs "version" then do
    W.deprecated
    return cs "0.9.0"
  else raise (.named "AttributeError" (Zf.str (cs "module 'tarfile' has no attribute " ++ UnicodeObj.unicodeRepr name)))
end
end PyLean.TextLibs.Taf

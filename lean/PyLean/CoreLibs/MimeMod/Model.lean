import PyLean.CoreLibs.GettextMod.Locale

/-!
Lib/mimetypes.py, CPython 3.15.2, without the Windows registry. An object is a number that stands for its six dicts in the state. The calls into
os, urllib.parse, warnings and the files are any functions of the state: they may change every object and every global, and raise.
-/

namespace PyLean.CoreLibs.MimeMod

open PyLean
open PyLean.CoreLibs.GettextMod (Str cs)
open PyLean.CoreLibs.GettextMod.Mo (put)
open PyLean.CoreLibs.GettextMod.Locale (addNew)
open PyLean.CoreLibs.Functools.Eff (EM raise)

abbrev Dict (A : Type) := List (Str × A)
/-- `types_map` and `types_map_inv` are pairs: `types false` is for the types that are not standard, `types true` for the standard ones. -/
structure DB where
  encodings : Dict Str := []
  suffixes : Dict Str := []
  types : Bool → Dict Str := fun _ => []
  inv : Bool → Dict (List Str) := fun _ => []
/-- The tables of `_default_mime_types`. -/
structure Defaults where
  suffixes : Dict Str
  encodings : Dict Str
  types : Dict Str
  common : Dict Str
/-- The module: the objects, `next` being the number of a new one; `inited`; `_db`; the object whose dicts the names suffix_map, encodings_map,
types_map and common_types are bound to, none for the tables; `knownfiles`; and all else, `ext`. -/
structure Mod (ω V : Type) where
  heap : Nat → DB
  next : Nat
  inited : Bool
  db : Option Nat
  maps : Option Nat
  defaults : Defaults
  known : List V
  ext : ω

/-- A guess: the type and the encoding. -/
abbrev Guess := Option Str × Option Str

structure Ops (ω F V : Type) where
  str : Str → V
  lower : Str → Str
  /-- `line.split()`: words are not empty. -/
  split : Str → List Str
  split_ne : ∀ s w, w ∈ split s → w ≠ []
  fspath : V → EM (Mod ω V) Str
  /-- `urllib.parse.urlparse(url)`: scheme and path. -/
  urlparse : Str → EM (Mod ω V) (Str × Str)
  fsdecode : V → EM (Mod ω V) Str
  /-- `os.path.splitdrive(path)[1]`. -/
  nodrive : Str → EM (Mod ω V) Str
  /-- `os.path.splitext` and `posixpath.splitext`. -/
  splitext : Str → EM (Mod ω V) (Str × Str)
  psplitext : Str → EM (Mod ω V) (Str × Str)
  warn : String → EM (Mod ω V) Unit
  open_ : V → EM (Mod ω V) F
  readline : F → EM (Mod ω V) Str
  close : F → EM (Mod ω V) Unit
  isfile : V → EM (Mod ω V) Bool
  /-- `isinstance(e, OSError)`. -/
  isOS : PyExc → Bool
  /-- `_parse_args(args)`: extension, lenient, type. -/
  parseArgs : EM (Mod ω V) (Bool × Bool × List Str)

section
variable {ω F V : Type} (O : Ops ω F V)

/-- `for a in l: f(a)`, and with the results in a list. -/
def each {σ α : Type} (f : α → EM σ Unit) : List α → EM σ Unit
  | [] => pure ()
  | a :: l => do f a; each f l
def eachMap {σ α β : Type} (f : α → EM σ β) : List α → EM σ (List β)
  | [] => pure []
  | a :: l => do let b ← f a; let bs ← eachMap f l; pure (b :: bs)

def get {α : Type} (f : Mod ω V → α) : EM (Mod ω V) α := fun s => (.ok (f s), s)
def set (r : Nat) (d : DB) (s : Mod ω V) : Mod ω V := { s with heap := fun i => if i = r then d else s.heap i }
/-- `d[k] = v` for one of the two dicts. -/
def at_ {A : Type} (b : Bool) (v : A) (f : Bool → A) : Bool → A := fun c => if c = b then v else f c

def undotted : String := "Using undotted extensions is deprecated and will raise a ValueError in Python 3.16"
/-- What :115-118 do to an object. -/
def DB.add (d : DB) (type ext : Str) (strict : Bool) : DB :=
  let types := put ext type (d.types strict)
  -- `setdefault(type, [])`
  let inv := match (d.inv strict).lookup type with | some _ => d.inv strict | none => put type [] (d.inv strict)
  let exts := (inv.lookup type).getD []
  let inv := if ext ∈ exts then inv else put type (exts ++ [ext]) inv
  { d with types := at_ strict types d.types, inv := at_ strict inv d.inv }
/-- `MimeTypes.add_type`, :89-118. -/
def addType (r : Nat) (type ext : Str) (strict : Bool) : EM (Mod ω V) Unit := do
  if ext ≠ [] ∧ ext.head? ≠ some 46 then O.warn undotted else pure ()
  if type = [] then pure () else fun s => (.ok (), set r ((s.heap r).add type ext strict) s)

/-- The loop of :190-191, with `n` passes allowed. -/
def suffixLoop (splitext : Str → EM (Mod ω V) (Str × Str)) (r : Nat) : Nat → Str → Str → EM (Mod ω V) (Str × Str)
  | 0, _, _ => raise .modelFuel
  | n + 1, base, ext => fun s => match (s.heap r).suffixes.lookup (O.lower ext) with
    | none => (.ok (base, ext), s)
    | some t => (do let (base, ext) ← splitext (base ++ t); suffixLoop splitext r n base ext) s
/-- :198-208. -/
def look (r : Nat) (ext : Str) (strict : Bool) (encoding : Option Str) : EM (Mod ω V) Guess := fun s =>
  let ext := O.lower ext
  match ((s.heap r).types true).lookup ext with
  | some t => (.ok (some t, encoding), s)
  | none => if strict then (.ok (none, encoding), s) else match ((s.heap r).types false).lookup ext with
    | some t => (.ok (some t, encoding), s)
    | none => (.ok (none, encoding), s)
/-- `MimeTypes._guess_file_type`, :188-208. -/
def guessPath (n r : Nat) (path : Str) (strict : Bool) (splitext : Str → EM (Mod ω V) (Str × Str)) : EM (Mod ω V) Guess := do
  let (base, ext) ← splitext path
  let (base, ext) ← suffixLoop O splitext r n base ext
  let e ← get fun s => (s.heap r).encodings.lookup ext
  match e with
  | some e => do
    let (_, ext) ← splitext base
    look O r ext strict (some e)
  | none => look O r ext strict none
/-- `MimeTypes.guess_file_type`, :176-186. -/
def guessFile (n r : Nat) (path : V) (strict : Bool) : EM (Mod ω V) Guess := do
  let p ← O.fsdecode path
  let p ← O.nodrive p
  guessPath O n r p strict O.splitext
/-- :158-169, for the path of a data: URL. -/
def dataGuess (url : Str) : Guess :=
  if 44 ∉ url then (none, none)
  else
    -- `url.find(';', 0, comma)`
    let head := url.takeWhile (· ≠ 44)
    let type := if 59 ∈ head then head.takeWhile (· ≠ 59) else head
    (some (if 61 ∈ type ∨ 47 ∉ type then cs "text/plain" else type), none)
/-- `MimeTypes.guess_type`, :120-174. -/
def guessType (n r : Nat) (url : V) (strict : Bool) : EM (Mod ω V) Guess := do
  let url ← O.fspath url
  let (scheme, path) ← O.urlparse url
  if 1 < scheme.length then
    if scheme = cs "data" then pure (dataGuess path) else guessPath O n r path strict O.psplitext
  else guessFile O n r (O.str url) strict

def DB.extensions (d : DB) (type : Str) (strict : Bool) : List Str :=
  let l := ((d.inv true).lookup type).getD []
  if strict then l else addNew l (((d.inv false).lookup type).getD [])
/-- `MimeTypes.guess_all_extensions`, :210-227. -/
def guessAll (r : Nat) (type : Str) (strict : Bool) : EM (Mod ω V) (List Str) := get fun s => (s.heap r).extensions (O.lower type) strict
/-- `MimeTypes.guess_extension`, :229-245. -/
def guessExt (r : Nat) (type : Str) (strict : Bool) : EM (Mod ω V) (Option Str) := do pure (← guessAll O r type strict).head?

/-- One line, :267-276: the words up to the first that begins with `#`. -/
def readLine (r : Nat) (line : Str) (strict : Bool) : EM (Mod ω V) Unit :=
  match (O.split line).takeWhile (fun w => w.head? ≠ some 35) with
  | [] => pure ()
  | type :: suffixes => each (fun suff => addType O r type (46 :: suff) strict) suffixes
/-- `MimeTypes.readfp`, :258-276, with fewer than `n` lines allowed. -/
def readfp : Nat → Nat → F → Bool → EM (Mod ω V) Unit
  | 0, _, _, _ => raise .modelFuel
  | n + 1, r, fp, strict => do
    let line ← O.readline fp
    if line = [] then pure () else do readLine O r line strict; readfp n r fp strict
/-- `with fp: body`: the file is closed after an exception too, and an exception of that takes its place. -/
def withFile {α : Type} (fp : F) (body : EM (Mod ω V) α) : EM (Mod ω V) α := fun s =>
  let (a, s) := body s
  match O.close fp s with
  | (.error e, s) => (.error e, s)
  | (.ok _, s) => (a, s)
/-- `MimeTypes.read`, :247-256. -/
def read (n r : Nat) (name : V) (strict : Bool) : EM (Mod ω V) Unit := do
  let fp ← O.open_ name
  withFile O fp (readfp O n r fp strict)

/-- `MimeTypes.__init__`, :75-87, for the object `r`; `init` is the call of `init()`. -/
def construct (init : EM (Mod ω V) Unit) (n r : Nat) (files : List V) (strict : Bool) : EM (Mod ω V) Unit := do
  if ← get (!·.inited) then init else pure ()
  (fun s => (.ok (), set r { encodings := s.defaults.encodings, suffixes := s.defaults.suffixes } s) : EM (Mod ω V) Unit)
  let types ← get (·.defaults.types)
  each (fun (ext, type) => addType O r type ext true) types
  let common ← get (·.defaults.common)
  each (fun (ext, type) => addType O r type ext false) common
  each (fun f => read O n r f strict) files
/-- `MimeTypes(files, strict)`: a new object. -/
def new (init : EM (Mod ω V) Unit) (n : Nat) (files : List V) (strict : Bool) : EM (Mod ω V) Nat := do
  let r ← (fun s => (.ok s.next, { s with next := s.next + 1 }) : EM (Mod ω V) Nat)
  construct O init n r files strict
  pure r

/-- `init`, :413-441. -/
def init (n : Nat) (files : Option (List V)) : EM (Mod ω V) Unit := do
  (fun s => (.ok (), { s with inited := true }) : EM (Mod ω V) Unit)
  let old ← get (·.db)
  let (r, files) ← (match files, old with
    | some l, some r => pure (r, l)
    | files, _ => do
      -- `inited` is true here, so that `MimeTypes()` does not call `init` again
      let r ← new O (raise .modelFuel) n [] true
      let known ← get (·.known)
      pure (r, match files with | none => known | some l => known ++ l) : EM (Mod ω V) (Nat × List V))
  each (fun f => do if ← O.isfile f then read O n r f true else pure ()) files
  fun s => (.ok (), { s with maps := some r, db := some r })
/-- `if _db is None: init()`, then `_db.<method>`. -/
def onDb {α : Type} (n : Nat) (m : Nat → EM (Mod ω V) α) : EM (Mod ω V) α := do
  if ← get (·.db.isNone) then init O n none else pure ()
  match ← get (·.db) with
  | some r => m r
  | none => raise (.named "AttributeError" "~")
/-- :330-410. -/
def mGuessType (n : Nat) (url : V) (strict : Bool) : EM (Mod ω V) Guess := onDb O n fun r => guessType O n r url strict
def mGuessFile (n : Nat) (path : V) (strict : Bool) : EM (Mod ω V) Guess := onDb O n fun r => guessFile O n r path strict
def mGuessAll (n : Nat) (type : Str) (strict : Bool) : EM (Mod ω V) (List Str) := onDb O n fun r => guessAll O r type strict
def mGuessExt (n : Nat) (type : Str) (strict : Bool) : EM (Mod ω V) (Option Str) := onDb O n fun r => guessExt O r type strict
def mAddType (n : Nat) (type ext : Str) (strict : Bool) : EM (Mod ω V) Unit := onDb O n fun r => addType O r type ext strict
/-- `read_mime_types`, :444-452: the object whose `types_map[True]` is the result, or None. -/
def readMimeTypes (n : Nat) (file : V) : EM (Mod ω V) (Option Nat) := fun s =>
  match O.open_ file s with
  | (.error e, s) => if O.isOS e then (.ok none, s) else (.error e, s)
  | (.ok fp, s) => withFile O fp (do
      let r ← new O (init O n none) n [] true
      readfp O n r fp true
      pure (some r)) s

/-- The line for one type of `_main`, :746-751 and :754-759. -/
def lineExt (n : Nat) (strict : Bool) (t : Str) : EM (Mod ω V) Str := do
  let g ← mGuessExt O n t strict
  pure (match g with | some e => if e ≠ [] then e else cs "error: unknown type " ++ t | none => cs "error: unknown type " ++ t)
def orNone (e : Option Str) : Str := e.getD (cs "None")
def lineType (n : Nat) (strict : Bool) (t : Str) : EM (Mod ω V) Str := do
  let (g, e) ← mGuessType O n (O.str t) strict
  let bad := cs "error: media type unknown for " ++ t
  pure (match g with | some g => if g ≠ [] then cs "type: " ++ g ++ cs " encoding: " ++ orNone e else bad | none => bad)
/-- `_main`, :740-760. -/
def main (n : Nat) : EM (Mod ω V) (List Str) := do
  let (extension, lenient, types) ← O.parseArgs
  eachMap (if extension then lineExt O n (!lenient) else lineType O n (!lenient)) types
end
end PyLean.CoreLibs.MimeMod

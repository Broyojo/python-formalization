import PyLean.CoreLibs.GettextMod.Mo

/-!
Lib/linecache.py, CPython 3.15.2. os, sys, tokenize, loaders and warnings are any functions of the state: they may change both caches and raise.
`tryElse m C h k` is `try: a = m; except C: h; else: k(a)`.
-/

namespace PyLean.CoreLibs.LineMod

open PyLean
open PyLean.CoreLibs.GettextMod (Str cs tryElse)
open PyLean.CoreLibs.GettextMod.Mo (put)
open PyLean.CoreLibs.Functools.Eff (EM raise)

/-- An entry of a cache: `(get_lines,)`, which calls `get_source(name)`, or `(size, mtime, lines, fullname)`. -/
inductive Entry (V T : Type) where
  | lazy (source name : V)
  | full (size : Int) (mtime : Option T) (lines : List Str) (name : V)
  deriving DecidableEq
/-- `module_globals`: None, an object that is not a dict, with the `__qualname__` of its type, or a dict. -/
inductive Globals (V : Type) where
  | none | other (type : String) | dict (d : List (String × V))
abbrev Key := Str × Str × Int
structure Mod (ω V T : Type) where
  cache : List (Str × Entry V T)
  inter : List (Key × Entry V T)
  ext : ω

/-- `V` are objects, `T` times, `F` open files, `C` code objects. -/
structure Ops (ω V T F C : Type) where
  none : V
  isNone : V → Bool
  none_is : isNone none = true
  str : Str → V
  isA : PyExc → String → Bool
  splitlines : Str → List Str
  /-- `os.stat(name)`: st_size and st_mtime. -/
  stat : V → EM (Mod ω V T) (Int × T)
  /-- `==` of two times. -/
  same : T → T → Bool
  /-- `get_source(name)`. -/
  source : V → V → EM (Mod ω V T) (Option Str)
  /-- `sys.path_importer_cache is not None`; `getattr(importers.get(path), 'get_data', None)`; `get_data(name)`; `decode_source(data)`. -/
  importers : EM (Mod ω V T) Bool
  getData : V → EM (Mod ω V T) V
  data : V → V → EM (Mod ω V T) V
  decode : V → EM (Mod ω V T) Str
  dirname : V → EM (Mod ω V T) V
  /-- `parent == path`. -/
  isRoot : V → V → EM (Mod ω V T) Bool
  isabs : Str → EM (Mod ω V T) Bool
  sysPath : EM (Mod ω V T) (List V)
  join : V → Str → EM (Mod ω V T) V
  /-- `tokenize.open(name)`. -/
  open_ : V → EM (Mod ω V T) F
  readlines : F → EM (Mod ω V T) (List Str)
  close : F → EM (Mod ω V T) Unit
  /-- `getattr(o, name, None)`. -/
  attr : V → String → EM (Mod ω V T) V
  truth : V → EM (Mod ω V T) Bool
  /-- `o == '__main__'`. -/
  isMain : V → EM (Mod ω V T) Bool
  /-- `a != b`. -/
  differ : V → V → EM (Mod ω V T) Bool
  /-- `warnings.warn(text, DeprecationWarning)`. -/
  warn : String → EM (Mod ω V T) Unit
  filename : C → Str
  qualname : C → Str
  firstline : C → Int
  consts : C → List V
  /-- The object as a code object, if it is one. -/
  code : V → Option C

section
variable {ω V T F C : Type} (O : Ops ω V T F C)

/-- One of several classes in an `except`. -/
def any (cl : List String) (e : PyExc) : Bool := cl.any (O.isA e)
def erase {A : Type} (k : Str) (l : List (Str × A)) : List (Str × A) := l.filter (·.1 ≠ k)
def get (f : Str) : EM (Mod ω V T) (Option (Entry V T)) := fun s => (.ok (s.cache.lookup f), s)
/-- `cache.pop(filename, None)`. -/
def pop (f : Str) : EM (Mod ω V T) (Option (Entry V T)) := fun s => (.ok (s.cache.lookup f), { s with cache := erase f s.cache })
def store (f : Str) (e : Entry V T) : EM (Mod ω V T) Unit := fun s => (.ok (), { s with cache := put f e s.cache })
/-- `clearcache`, :17-19. -/
def clearcache : EM (Mod ω V T) Unit := fun s => (.ok (), { s with cache := [] })

/-- `_source_unavailable`, :64-71. -/
def unavailable (f : Str) : Bool := f = [] || (f.head? = some 60 && f.getLast? = some 62 && !(cs "<frozen ").isPrefixOf f)

/-- `_bless_my_loader`, :296-324, for a dict. -/
def bless (d : List (String × V)) : EM (Mod ω V T) V := do
  let item := fun n => (d.lookup n).getD O.none
  let loader := item "__loader__"
  if O.isNone loader && (d.lookup "__spec__").isNone then pure O.none else
  let spec := item "__spec__"
  if ← (if O.isNone spec then O.isMain (item "__name__") else pure false) then pure loader else
  let own ← O.attr spec "loader"
  if O.isNone own then do
    O.warn "Module globals is missing a __spec__.loader"
    pure loader
  else if ← (if O.isNone loader then pure false else O.differ loader own) then do
    O.warn "Module globals; __loader__ != __spec__.loader"
    pure loader
  else pure own
/-- `_make_lazycache_entry`, :270-294: `get_source` and the name. -/
def makeLazy (f : Str) (g : Globals V) : EM (Mod ω V T) (Option (V × V)) :=
  if f = [] ∨ (f.head? = some 60 ∧ f.getLast? = some 62) then pure none else
  match g with
  | .none => pure none
  | .other t => raise (.typeError ("module_globals must be a dict, not " ++ t))
  | .dict d => match d.lookup "__name__" with
    | none => pure none
    | some own => do
      let name ← O.attr ((d.lookup "__spec__").getD O.none) "name"
      let name := if ← O.truth name then name else own
      if O.isNone name then pure none else
      let loader ← bless O d
      if O.isNone loader then pure none else
      let source ← O.attr loader "get_source"
      if O.isNone source then pure none else pure (some (source, name))
/-- `lazycache`, :246-267. -/
def lazycache (f : Str) (g : Globals V) : EM (Mod ω V T) Bool := do
  match ← get f with
  | some (.lazy _ _) => pure true
  | some (.full _ _ _ _) => pure false
  | none => match ← makeLazy O f g with
    | some (a, b) => do store f (.lazy a b); pure true
    | none => pure false

/-- `_read_from_archive`, :210-243, for fewer than `n` parents. -/
def climb (name : V) : Nat → V → EM (Mod ω V T) (Option Str)
  | 0, _ => raise .modelFuel
  | n + 1, path => do
    let parent ← O.dirname path
    if ← O.isRoot parent path then pure none else
    let g ← O.getData parent
    if O.isNone g then climb name n parent else
    tryElse (O.data g name) (any O ["ImportError", "OSError"]) (climb name n parent) fun data =>
      tryElse (O.decode data) (any O ["UnicodeDecodeError", "SyntaxError"]) (pure none) fun t => pure (some t)
def archive (n : Nat) (name : V) : EM (Mod ω V T) (Option Str) := do
  if ← O.importers then climb O name n name else pure none

/-- `with fp: body`. -/
def withFile {α : Type} (fp : F) (body : EM (Mod ω V T) α) : EM (Mod ω V T) α := fun s =>
  let (a, s) := body s
  match O.close fp s with
  | (.error e, s) => (.error e, s)
  | (.ok _, s) => (a, s)
/-- :201-204. -/
def ended (l : List Str) : List Str := match l.getLast? with
  | none => [[10]]
  | some x => if x.getLast? = some 10 then l else l.dropLast ++ [x ++ [10]]
/-- :196-207. -/
def readFile (f : Str) (name : V) (st : Int × T) : EM (Mod ω V T) (List Str) :=
  tryElse (do let fp ← O.open_ name; withFile O fp (O.readlines fp)) (any O ["OSError", "UnicodeDecodeError", "SyntaxError"]) (pure []) fun lines => do
    store f (.full st.1 (some st.2) (ended lines) name)
    pure (ended lines)
/-- :181-193: the first name that os.stat finds. -/
def search (f : Str) : List V → EM (Mod ω V T) (Option (V × Int × T))
  | [] => pure none
  | dir :: l => tryElse (O.join dir f) (any O ["TypeError", "AttributeError"]) (search f l) fun name =>
      tryElse (O.stat name) (any O ["OSError", "ValueError"]) (search f l) fun st => pure (some (name, st))
/-- :166-174. -/
def keep (f : Str) (name : V) (data : Str) : EM (Mod ω V T) (List Str) := do
  let lines := (O.splitlines data).map (· ++ [10])
  store f (.full data.length none lines name)
  pure lines
/-- :158-193, the lines from an archive or from sys.path. -/
def elsewhere (n : Nat) (f : Str) (name : V) : EM (Mod ω V T) (List Str) :=
  tryElse (archive O n name) (any O ["ImportError"]) (pure []) fun
    | some data => keep O f name data
    | none => do
      if ← O.isabs f then pure [] else
      match ← search O f (← O.sysPath) with
      | none => pure []
      | some (name, st) => readFile O f name st
/-- :139-193, after an OSError of os.stat; `entry` is what was in the cache. -/
def fallback (n : Nat) (f : Str) (g : Globals V) (entry : Option (Entry V T)) (name : V) : EM (Mod ω V T) (List Str) := do
  let thunk ← (match entry with
    | some (.lazy a b) => pure (some (a, b))
    | _ => makeLazy O f g : EM (Mod ω V T) (Option (V × V)))
  match thunk with
  | none => elsewhere O n f name
  | some (a, b) => tryElse (O.source a b) (any O ["ImportError", "OSError"]) (elsewhere O n f name) fun
    | none => pure []
    | some data => keep O f name data
/-- :126-136. -/
def realName (f : Str) (g : Globals V) : EM (Mod ω V T) (Option V) :=
  if (cs "<frozen ").isPrefixOf f then match g with
    | .none => pure none
    | .other t => raise (.named "AttributeError" s!"'{t}' object has no attribute 'get'")
    | .dict d => pure (match d.lookup "__file__" with | some v => if O.isNone v then none else some v | none => none)
  else pure (some (O.str f))
/-- `updatecache`, :106-207. -/
def updatecache (n : Nat) (f : Str) (g : Globals V) : EM (Mod ω V T) (List Str) := do
  let entry ← pop f
  if unavailable f then pure [] else
  match ← realName O f g with
  | none => pure []
  | some name => fun s => match O.stat name s with
    | (.ok st, s) => readFile O f name st s
    | (.error e, s) => if O.isA e "OSError" then fallback O n f g entry name s
      else if O.isA e "ValueError" then (.ok [], s) else (.error e, s)
/-- `getlines`, :32-44. -/
def getlines (n : Nat) (f : Str) (g : Globals V) : EM (Mod ω V T) (List Str) := do
  match ← get f with
  | some (.full _ _ lines _) => pure lines
  | _ => tryElse (updatecache O n f g) (any O ["MemoryError"]) (do clearcache; pure []) pure
/-- :27-29 and :49-51. -/
def pick (lines : List Str) (lineno : Int) : Str := if 1 ≤ lineno ∧ lineno ≤ lines.length then lines.getD (lineno - 1).toNat [] else []
/-- `getline`, :22-29. -/
def getline (n : Nat) (f : Str) (lineno : Int) (g : Globals V) : EM (Mod ω V T) Str := do pure (pick (← getlines O n f g) lineno)

/-- The body of the loop of `checkcache`, :85-103. -/
def check (f : Str) : EM (Mod ω V T) Unit := do
  match ← get f with
  | some (.full size (some mtime) _ name) =>
    tryElse (O.stat name) (any O ["OSError", "ValueError"]) (do let _ ← pop f; pure ()) fun st =>
      if size ≠ st.1 ∨ O.same mtime st.2 = false then do let _ ← pop f; pure () else pure ()
  | _ => pure ()
def checkAll : List Str → EM (Mod ω V T) Unit
  | [] => pure ()
  | f :: l => do check O f; checkAll l
/-- `checkcache`, :74-103. -/
def checkcache (f : Option Str) : EM (Mod ω V T) Unit := do
  let names ← (fun s => (.ok (match f with | none => s.cache.map (·.1) | some f => [f]), s) : EM (Mod ω V T) (List Str))
  checkAll O names

/-- `_make_key`, :53-54. -/
def key (c : C) : Key := (O.filename c, O.qualname c, O.firstline c)
/-- `_getlines_from_code`, :56-61. -/
def codeLines (c : C) : EM (Mod ω V T) (List Str) := fun s => match s.inter.lookup (key O c) with
  | some (.full _ _ lines _) => (.ok lines, s)
  | _ => (.ok [], s)
/-- `_getline_from_code`, :47-51. -/
def codeLine (c : C) (lineno : Int) : EM (Mod ω V T) Str := do pure (pick (← codeLines O c) lineno)
def putKey {A : Type} (k : Key) (v : A) : List (Key × A) → List (Key × A)
  | [] => [(k, v)]
  | (i, w) :: l => if i = k then (k, v) :: l else (i, w) :: putKey k v l
/-- The loop of :333-339; the head of `stack` is its end. -/
def register (e : Entry V T) : Nat → List C → EM (Mod ω V T) Unit
  | _, [] => pure ()
  | 0, _ :: _ => raise .modelFuel
  | n + 1, c :: stack => fun s =>
    register e n (((O.consts c).filterMap O.code).reverse ++ stack) { s with inter := putKey (key O c) e s.inter }
/-- `_register_code`, :327-339, for fewer than `n` code objects. -/
def registerCode (n : Nat) (c : C) (text : Str) (name : V) : EM (Mod ω V T) Unit :=
  register O (.full text.length none ((O.splitlines text).map (· ++ [10])) name) n [c]
end
end PyLean.CoreLibs.LineMod

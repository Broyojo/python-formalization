import PyLean.CoreLibs.GettextMod.Mo

/-!
`_expand_lang`, `find` and `translation`, Lib/gettext.py:235-274 and 492-563, CPython 3.15.2. The locale module, the environment, the file system,
the classes and the cache of the module are any functions of the state, which may raise.
-/

namespace PyLean.CoreLibs.GettextMod.Locale

open PyLean PyLean.CoreLibs.CBisect
open PyLean.CoreLibs.GettextMod.Mo (splitC)
open PyLean.CoreLibs.Functools.Eff (EM Then raise bind_run pure_run raise_run)

/-- `pos = loc.find(c)`: what is before `c`, and `c` with what is after it, if there is one. -/
def cut (c : Nat) (s : Str) : Str × Str := if c ∈ s then (s.takeWhile (· ≠ c), s.dropWhile (· ≠ c)) else (s, [])
/-- `_expand_lang` after `normalize`, :241-274. -/
def expand (loc : Str) : List Str :=
  let (loc, modifier) := cut 64 loc
  let (loc, codeset) := cut 46 loc
  let (language, territory) := cut 95 loc
  let has (n i : Nat) : Bool := i / n % 2 = 1
  let mask := (if modifier ≠ [] then 4 else 0) + (if codeset ≠ [] then 1 else 0) + (if territory ≠ [] then 2 else 0)
  -- `not (i & ~mask)`
  let sub (i : Nat) : Bool := (!has 1 i || has 1 mask) && (!has 2 i || has 2 mask) && (!has 4 i || has 4 mask)
  let val (i : Nat) : Str := language ++ (if has 2 i then territory else []) ++ (if has 1 i then codeset else []) ++ (if has 4 i then modifier else [])
  (((List.range (mask + 1)).filter sub).map val).reverse

structure World (σ V : Type) where
  none : V
  truth : V → EM σ Bool
  /-- `locale.normalize(lang)`. -/
  normalize : V → EM σ Str
  str : Str → V
  /-- `os.environ.get(name)`. -/
  environ : Str → EM σ (Option Str)
  defaultDir : V
  /-- `os.path.join(localedir, lang, 'LC_MESSAGES', '%s.mo' % domain)`. -/
  join : V → Str → V → EM σ Str
  exist : Str → EM σ Bool
  /-- `os.path.abspath(p)`. -/
  abspath : Str → EM σ Str
  gnu : V
  /-- `NullTranslations()`. -/
  null : EM σ V
  /-- `_translations`: what is there for a class and a path, and a new entry. -/
  cached : σ → V → Str → Option V
  store : V → Str → V → σ → σ
  /-- `open(p, 'rb')`, `class_(fp)`, `fp.close()`, `copy.copy(t)`, `t.add_fallback(u)`. -/
  open_ : Str → EM σ V
  make : V → V → EM σ V
  close : V → EM σ Unit
  copy : V → EM σ V
  addFallback : V → V → EM σ Unit

section
variable {σ V : Type} [DecidableEq V] (W : World σ V)

def expandLang (loc : V) : EM σ (List Str) := do pure (expand (← W.normalize loc))

def envars : List Str := [cs "LANGUAGE", cs "LC_ALL", cs "LC_MESSAGES", cs "LANG"]
/-- :498-502. -/
def fromEnv : List Str → EM σ (List Str)
  | [] => pure []
  | v :: l => do match ← W.environ v with
    | some x => if x ≠ [] then pure (splitC 58 x) else fromEnv l
    | none => fromEnv l
/-- The argument `languages`: None, a list (or another iterable that only gives its items), or a str, whose items are its characters. -/
inductive Given (V : Type) where
  | none | list (l : List V) | str (s : Str)
  deriving DecidableEq, Repr
/-- :496-504. -/
def langs (languages : Given V) : EM σ (List V) := match languages with
  | .list l => pure l
  | .str s => pure (s.map fun c => W.str [c])
  | .none => do
    let l ← fromEnv W envars
    pure ((if cs "C" ∈ l then l else l ++ [cs "C"]).map W.str)
def addNew : List Str → List Str → List Str
  | acc, [] => acc
  | acc, x :: l => addNew (if x ∈ acc then acc else acc ++ [x]) l
/-- :506-510. -/
def nelangs : List Str → List V → EM σ (List Str)
  | acc, [] => pure acc
  | acc, l :: ls => do nelangs (addNew acc (← expandLang W l)) ls

/-- What `find` returns. -/
inductive Found where | none | file (p : Str) | files (l : List Str)
  deriving DecidableEq, Repr
def appendErr : PyExc := .named "AttributeError" "'NoneType' object has no attribute 'append'"
/-- :516-525; `result` is a list or None. -/
def search (localedir domain all : V) : Option (List Str) → List Str → EM σ Found
  | r, [] => pure (match r with | some l => .files l | none => .none)
  | r, lang :: l =>
    if lang = cs "C" then pure (match r with | some l => .files l | none => .none)
    else do
      let p ← W.join localedir lang domain
      if ← W.exist p then
        if ← W.truth all then match r with
          | some r => search localedir domain all (some (r ++ [p])) l
          | none => raise appendErr
        else pure (.file p)
      else search localedir domain all r l
/-- `find`, :492-525. -/
def find (domain localedir : V) (languages : Given V) (all : V) : EM σ Found := do
  let localedir := if localedir = W.none then W.defaultDir else localedir
  let l ← langs W languages
  let ne ← nelangs W [] l
  let a ← W.truth all
  search W localedir domain all (if a then some [] else none) ne

/-- `with open(mofile, 'rb') as fp: t = _translations.setdefault(key, class_(fp))`. The file is closed after an exception too, and an exception of
`close` takes its place. -/
def load (cls : V) (p key : Str) : EM σ V := do
  let fp ← W.open_ p
  fun s => match W.make cls fp s with
    | (.error e, s) => match W.close fp s with
      | (.error e', s) => (.error e', s)
      | (.ok _, s) => (.error e, s)
    | (.ok t, s) =>
      let (t, s) := match W.cached s cls key with
        | some t' => (t', s)
        | none => (t, W.store cls key t s)
      match W.close fp s with
      | (.error e', s) => (.error e', s)
      | (.ok _, s) => (.ok t, s)
/-- One file, :547-558. -/
def one (cls : V) (p : Str) : EM σ V := do
  let key ← W.abspath p
  let t ← (fun s => match W.cached s cls key with
    | some t => if t ≠ W.none then (.ok t, s) else load W cls p key s
    | none => load W cls p key s : EM σ V)
  W.copy t
/-- :546-562; `result` is None at first, and stays it while the copies are None. -/
def chain (cls : V) : V → List Str → EM σ V
  | result, [] => pure result
  | result, p :: l => do
    let t ← one W cls p
    if result = W.none then chain cls t l else do W.addFallback result t; chain cls result l
def notFound : PyExc := .named "FileNotFoundError" "~[Errno 2] No translation file found for domain"
/-- The global `find`: of the domain, the directory, the languages and `all`; with a true `all` it gives a list. -/
abbrev FindOp (σ V : Type) := V → V → V → Bool → EM σ (List Str)
/-- `translation`, :532-563. -/
def translationOf (find : FindOp σ V) (domain localedir languages cls fallback : V) : EM σ V := do
  let cls := if cls = W.none then W.gnu else cls
  let l ← find domain localedir languages true
  if l = [] then do
    if ← W.truth fallback then W.null else raise notFound
  else chain W cls W.none l
end
end PyLean.CoreLibs.GettextMod.Locale

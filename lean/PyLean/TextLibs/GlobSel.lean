import PyLean.TextLibs.GlobModel

/-!
Model of `_GlobberBase` and `_StringGlobber`, `Lib/glob.py:343-553`, CPython 3.15.2 on Linux: the
pattern-part selectors behind `pathlib.Path.glob`, `Path.rglob`, `Path.full_match`, `Path.match`
(`Lib/pathlib/__init__.py`) and `pathlib.types._PathGlobber`.

A globber is its four instance attributes (`GFields`, set by `__init__`) and the operations the
methods call through `self` (`GOps`): the four static methods a subclass supplies (`lexists`,
`scandir`, `concat_path`, `stringify_path`), `DirEntry.is_dir` of the entries `scandir` gives,
`re.compile` and the compiled pattern's bound `match` (the callbacks of `_compile_pattern`, as in
`GlobModel`). Paths are of any type `P`, entries of any type `E`.

A selector (`Sel P`) is the closure `selector()` returns: called with a path and `exists`, it
raises (`select_special` and `select_literal` are plain functions that call `concat_path` first)
or gives a generator, described by its run (`GRun`: what it yields in order and how it ends).

Scope limits, stated:
* The file system and every callback are functions of their arguments during one walk (as in
  `GlobModel`), so a generator is fully described by its run; a consumer that stops early sees a
  prefix.
* `scandir(path)` is the call (which can raise) and the iteration of what it returns: the
  `(entry, name, path)` triples in order, then how the iteration ends. Items are triples.
* `self.recursive` is `False` (or another false object), `True` (or another true object), or
  `_no_recurse_symlinks` (`Recur`); `case_sensitive`, `case_pedantic`, `exists`, the results of
  `lexists` and `is_dir` count by their truth values (a `__bool__` that raises is out of scope).
  `sep` is a `str`, `altsep` is `None` or a `str`, the pattern parts are `str`s: what pathlib
  passes.
* The methods are those of `_GlobberBase` (no subclass overrides `selector` or the `*_selector`
  methods; `_StringGlobber` and `_PathGlobber` do not).
* `parts` is mutated in place (`parts.pop()`); the model takes it reversed (its head is
  `parts[-1]`), and every selector consumes the whole list, so it is empty afterwards.
* The stack loop of `select_recursive` is bounded by `GOps.fuel` steps (Python's loop has no
  bound: a symlink cycle with `recurse_symlinks=True` never ends).
-/

namespace PyLean.TextLibs.Glob

open PyLean
open PyLean.TextLibs.Path (PV PathArg pathConv isOSErr fsdec)
open PyLean.TextLibs.Fnmatch (S)

/-! ### Generator runs over any type -/

/-- A run of a generator: what it yields, in order, and how it ends. -/
structure GRun (α : Type) where
  ys : List α
  exc : Option PyExc

def GRun.nil {α : Type} : GRun α := ⟨[], none⟩
def GRun.yield1 {α : Type} (y : α) : GRun α := ⟨[y], none⟩
def GRun.raise {α : Type} (e : PyExc) : GRun α := ⟨[], some e⟩

/-- `a`, then `b` if `a` returned. -/
def GRun.seq {α : Type} (a b : GRun α) : GRun α :=
  match a.exc with
  | some _ => a
  | none => ⟨a.ys ++ b.ys, b.exc⟩

/-- `for x in xs: <k x>` over a list. -/
def GRun.forL {α β : Type} : List β → (β → GRun α) → GRun α
  | [], _ => .nil
  | x :: r, k => (k x).seq (GRun.forL r k)

/-- `yield from g()` where calling `g` can raise. -/
def GRun.ofPy {α : Type} : Py (GRun α) → GRun α
  | .ok r => r
  | .error e => .raise e

/-! ### The globber -/

/-- `self.recursive`: a false object, a true object, or `_no_recurse_symlinks` (`Lib/glob.py:276`,
a true object). -/
inductive Recur where
  | no
  | yes
  | noSym
  deriving DecidableEq, Repr

/-- The truth value of `self.recursive`. -/
def Recur.truth : Recur → Bool
  | .no => false
  | _ => true

/-- The instance attributes `__init__` sets. -/
structure GFields where
  sep : S
  cs : Bool
  pedantic : Bool
  recur : Recur
  deriving DecidableEq, Repr

/-- `_GlobberBase.__init__(self, sep, case_sensitive, case_pedantic=False, recursive=False)`,
`Lib/glob.py:347-351`: the four attributes, in order. -/
def GFields.init (sep : S) (cs : Bool) (pedantic : Bool := false) (rec : Recur := .no) : GFields :=
  { sep := sep, cs := cs, pedantic := pedantic, recur := rec }

/-- The operations reached through `self`, over paths `P`, entries `E` and compiled matchers `M`.
`isDir e none` is `e.is_dir()`, `isDir e (some b)` is `e.is_dir(follow_symlinks=b)`; `mt m s none`
is `m(s)`, `mt m s (some k)` is `m(s, k)`, true when it gives a match (not `None`). -/
structure GOps (P E M : Type) where
  lexists : P → Py Bool
  scandir : P → Py (List (E × PV × P) × Option PyExc)
  concat : P → S → Py P
  stringify : P → Py PV
  isDir : E → Option Bool → Py Bool
  cp : S → Bool → Py M
  mt : M → PV → Option Nat → Py Bool
  fuel : Nat

/-- A selector closure. -/
abbrev Sel (P : Type) := P → Bool → Py (GRun P)

/-- `_special_parts`, `Lib/glob.py:274`: `''`, `'.'`, `'..'`. -/
def isSpecial (p : S) : Bool := p == [] || p == [46] || p == [46, 46]

/-- `_GlobberBase.compile(self, pat, altsep=None)`, `Lib/glob.py:381-383`: `seps` is the tuple
`(sep, altsep)` for a true `altsep`, else `sep` (a `str`, the sequence of its characters), and
`_compile_pattern(pat, seps, self.case_sensitive, self.recursive)`. -/
def gCompile {P E M : Type} (F : GFields) (O : GOps P E M) (pat : S) (altsep : Option S) : Py M :=
  let seps : List S := match altsep with
    | some a => if a ≠ [] then [F.sep, a] else F.sep.map (fun c => [c])
    | none => F.sep.map (fun c => [c])
  compilePattern O.cp (.pv ⟨false, pat⟩) seps F.cs F.recur.truth

/-- `select_exists(self, path, exists=False)`, `Lib/glob.py:526-534`, a generator. -/
def selectExists {P E M : Type} (O : GOps P E M) (path : P) (ex : Bool) : GRun P :=
  if ex then .yield1 path
  else match O.lexists path with
    | .error e => .raise e
    | .ok true => .yield1 path
    | .ok false => .nil

/-- `special_selector(self, part, parts)`, `Lib/glob.py:402-412`; `sr` is `self.selector`. -/
def specialSel {P E M : Type} (F : GFields) (O : GOps P E M) (sr : List S → Py (Sel P)) (part : S)
    (rest : List S) : Py (Sel P) := do
  let part := if rest ≠ [] then part ++ F.sep else part
  let next ← sr rest
  return fun path ex => do
    let path ← O.concat path part
    next path ex

/-- The `while parts and magic_check.search(parts[-1]) is None` loop, `Lib/glob.py:421-422`. -/
def litLoop (sep : S) : S → List S → S × List S
  | part, [] => (part, [])
  | part, h :: t => if magicSearch h = none then litLoop sep (part ++ (sep ++ h)) t else (part, h :: t)

/-- `literal_selector(self, part, parts)`, `Lib/glob.py:414-431`. -/
def literalSel {P E M : Type} (F : GFields) (O : GOps P E M) (sr : List S → Py (Sel P)) (part : S)
    (rest : List S) : Py (Sel P) := do
  let (part, rest) := litLoop F.sep part rest
  let part := if rest ≠ [] then part ++ F.sep else part
  let next ← sr rest
  return fun path _ => do
    let path ← O.concat path part
    next path false

/-- The body of `for entry, entry_name, entry_path in entries:` in `select_wildcard`,
`Lib/glob.py:449-460`; `next` is `select_next` (`some` exactly when `dir_only`). -/
def wildEnt {P E M : Type} (F : GFields) (O : GOps P E M) (m : Option M) (next : Option (Sel P)) :
    E × PV × P → GRun P
  | (entry, name, epath) =>
    let matched : Py Bool := match m with
      | none => .ok true
      | some mm => O.mt mm name none
    match matched with
    | .error e => .raise e
    | .ok false => .nil
    | .ok true =>
      match next with
      | none => .yield1 epath
      | some sn =>
        match O.isDir entry none with
        | .error e => if isOSErr e then .nil else .raise e
        | .ok false => .nil
        | .ok true =>
          match O.concat epath F.sep with
          | .error e => .raise e
          | .ok ep => GRun.ofPy (sn ep true)

/-- `select_wildcard(path, exists=False)`, `Lib/glob.py:443-460`, a generator: `scandir` with its
`OSError` caught (`:444-447`), then the entries. -/
def wildRun {P E M : Type} (F : GFields) (O : GOps P E M) (m : Option M) (next : Option (Sel P))
    (path : P) : GRun P :=
  match O.scandir path with
  | .error e => if isOSErr e then .nil else .raise e
  | .ok (ents, stop) => (GRun.forL ents (wildEnt F O m next)).seq ⟨[], stop⟩

/-- `wildcard_selector(self, part, parts)`, `Lib/glob.py:433-461`. -/
def wildcardSel {P E M : Type} (F : GFields) (O : GOps P E M) (sr : List S → Py (Sel P)) (part : S)
    (rest : List S) : Py (Sel P) := do
  let m : Option M ← if part = [42] then pure none else some <$> gCompile F O part none
  let next : Option (Sel P) ← if rest ≠ [] then some <$> sr rest else pure none
  return fun path _ => .ok (wildRun F O m next path)

/-- `while parts and parts[-1] == '**': parts.pop()`, `Lib/glob.py:468-469`. -/
def dropStars : List S → List S
  | [] => []
  | h :: t => if h = [42, 42] then dropStars t else h :: t

/-- `while parts and parts[-1] not in _special_parts`, `Lib/glob.py:479-480`. -/
def recLoop (sep : S) : S → List S → S × List S
  | part, [] => (part, [])
  | part, h :: t => if isSpecial h then (part, h :: t) else recLoop sep (part ++ (sep ++ h)) t

/-- `r`'s exception goes to `err`, its value to `ok`: how a statement of a generator that calls a
fallible function continues. -/
def pyCase {β γ : Type} (r : Py β) (err : PyExc → γ) (ok : β → γ) : γ :=
  match r with
  | .ok b => ok b
  | .error e => err e

/-- The entries loop of `select_recursive_step`, `Lib/glob.py:502-522`: the run, and the paths
`stack.append` gets, in order (after an exception the stack is never read again). `cont d` is the
body after `is_dir` is known (`:510-522`). -/
def recEnts {P E M : Type} (F : GFields) (O : GOps P E M) (follow : Bool) (m : Option M)
    (dirOnly : Bool) (next : Sel P) (pos : Nat) : List (E × PV × P) → Option PyExc → GRun P × List P
  | [], stop => (⟨[], stop⟩, [])
  | (entry, _, epath) :: es, stop =>
    let cont : Bool → GRun P × List P := fun d =>
      if d || !dirOnly then
        pyCase (O.stringify epath) (fun e => (.raise e, [])) fun s =>
        pyCase (if dirOnly then O.concat epath F.sep else .ok epath) (fun e => (.raise e, [])) fun ep =>
        pyCase (m.elim (.ok true) (fun mm => O.mt mm s (some pos))) (fun e => (.raise e, [])) fun mb =>
          let r : GRun P :=
            if mb then (if dirOnly then pyCase (next ep true) GRun.raise id else .yield1 ep) else .nil
          if r.exc = none then
            let rr := recEnts F O follow m dirOnly next pos es stop
            (⟨r.ys ++ rr.1.ys, rr.1.exc⟩, (if d then [ep] else []) ++ rr.2)
          else (r, [])
      else recEnts F O follow m dirOnly next pos es stop
    pyCase (O.isDir entry (some follow)) (fun e => if isOSErr e then cont false else (.raise e, [])) cont

/-- `while stack: yield from select_recursive_step(stack, match_pos)`, `Lib/glob.py:491-493`, with
the step (`:495-500`: `stack.pop()`, `scandir` with its `OSError` caught) inlined; the stack's top is
the head of the list. -/
def recStack {P E M : Type} (F : GFields) (O : GOps P E M) (follow : Bool) (m : Option M)
    (dirOnly : Bool) (next : Sel P) (pos : Nat) : Nat → List P → GRun P
  | _, [] => .nil
  | 0, _ :: _ => .raise .modelFuel
  | n + 1, p :: st =>
    pyCase (O.scandir p)
      (fun e => if isOSErr e then recStack F O follow m dirOnly next pos n st else .raise e)
      fun l =>
        let r := recEnts F O follow m dirOnly next pos l.1 l.2
        if r.1.exc = none then r.1.seq (recStack F O follow m dirOnly next pos n (r.2.reverse ++ st))
        else r.1

/-- `select_recursive(path, exists=False)`, `Lib/glob.py:486-493`, a generator. -/
def recRun {P E M : Type} (F : GFields) (O : GOps P E M) (follow : Bool) (m : Option M)
    (dirOnly : Bool) (next : Sel P) (path : P) (ex : Bool) : GRun P :=
  pyCase (O.stringify path) GRun.raise fun ps =>
  pyCase (m.elim (.ok true) (fun mm => O.mt mm ps (some ps.s.length))) GRun.raise fun mb =>
    (if mb then pyCase (next path ex) GRun.raise id else .nil).seq
      (recStack F O follow m dirOnly next ps.s.length O.fuel [path])

/-- `recursive_selector(self, part, parts)`, `Lib/glob.py:463-524`. -/
def recursiveSel {P E M : Type} (F : GFields) (O : GOps P E M) (sr : List S → Py (Sel P)) (part : S)
    (rest : List S) : Py (Sel P) := do
  let rest := dropStars rest
  let follow := F.recur ≠ .noSym
  let (part, rest) := if follow then recLoop F.sep part rest else (part, rest)
  let m : Option M ← if part = [42, 42] then pure none else some <$> gCompile F O part none
  let dirOnly := rest ≠ []
  let next ← sr rest
  return fun path ex => .ok (recRun F O follow m dirOnly next path ex)

theorem litLoop_len (sep : S) : ∀ (part : S) (rest : List S), (litLoop sep part rest).2.length ≤ rest.length
  | _, [] => by simp [litLoop]
  | part, h :: t => by
    unfold litLoop
    split
    · have := litLoop_len sep (part ++ (sep ++ h)) t
      simp only [List.length_cons]; omega
    · simp

theorem dropStars_len : ∀ rest : List S, (dropStars rest).length ≤ rest.length
  | [] => by simp [dropStars]
  | h :: t => by
    unfold dropStars
    split
    · have := dropStars_len t
      simp only [List.length_cons]; omega
    · simp

theorem recLoop_len (sep : S) : ∀ (part : S) (rest : List S), (recLoop sep part rest).2.length ≤ rest.length
  | _, [] => by simp [recLoop]
  | part, h :: t => by
    unfold recLoop
    split
    · simp
    · have := recLoop_len sep (part ++ (sep ++ h)) t
      simp only [List.length_cons]; omega

/-- `selector(self, parts)`, `Lib/glob.py:385-400`, for `parts` reversed (its head is `parts[-1]`).
The selector methods get `self.selector`; the guard on the length is never false (each method passes
a suffix of what it got), `selector_eq`. -/
def selector {P E M : Type} (F : GFields) (O : GOps P E M) : List S → Py (Sel P)
  | [] => .ok (fun path ex => .ok (selectExists O path ex))
  | part :: rest =>
    let sr : List S → Py (Sel P) := fun l =>
      if _h : l.length ≤ rest.length then selector F O l else .error .modelFuel
    if F.recur.truth ∧ part = [42, 42] then recursiveSel F O sr part rest
    else if isSpecial part then specialSel F O sr part rest
    else if ¬ F.pedantic ∧ magicSearch part = none then literalSel F O sr part rest
    else wildcardSel F O sr part rest
termination_by l => l.length

/-! ### `_StringGlobber` -/

/-- A directory entry for `_StringGlobber`: its `d_name` bytes, and what `DirEntry.is_dir()` (which
follows symlinks) and `DirEntry.is_dir(follow_symlinks=False)` return, or the `errno` of the
`OSError` they raise. -/
structure SEnt where
  name : List Nat
  isDir : Except Nat Bool
  isDirNF : Except Nat Bool
  deriving Repr, Inhabited

/-- The system calls `_StringGlobber` makes: `lstat(2)` of a path's bytes (for `os.path.lexists`)
and `opendir(3)`/`readdir(3)` of a path's bytes: the entries in order, then how the stream ended. -/
structure SOs where
  lstat : List Nat → Except Nat UInt32
  scandir : List Nat → Except Nat (List SEnt × Option Nat)
  fuel : Nat

/-- The `GOs` whose `lstat` is `so`'s (the only call `os.path.lexists` makes). -/
def SOs.g (so : SOs) : GOs :=
  { lstat := fun _ b => so.lstat b, stat := fun _ _ => .error 2, openDir := fun _ _ => .error 2,
    close := fun _ => .ok (), scandir := fun _ => .error 2, fdscandir := fun _ => .error 9, fuel := 0 }

/-- `join_path_filename`, `Modules/posixmodule.c:16811-16841`: the path's bytes, `/` unless they are
empty or end with `/`, the name. -/
def joinPF (b name : List Nat) : List Nat :=
  b ++ (if b ≠ [] ∧ b.getLast? ≠ some 47 then [47] else []) ++ name

/-- A `DirEntry` made by `DirEntry_from_posix_info`, `Modules/posixmodule.c:16843-16904`, for a
`str` or `bytes` path whose bytes are `b`: `(entry, entry.name, entry.path)`; for a `str` path both
are `os.fsdecode`d (`PyUnicode_DecodeFSDefault`). -/
def mkEntry (isb : Bool) (b : List Nat) (e : SEnt) : Py (SEnt × PV × PV) :=
  if isb then .ok (e, ⟨true, e.name⟩, ⟨true, joinPF b e.name⟩)
  else do
    let nm ← fsdec e.name
    let p ← fsdec (joinPF b e.name)
    return (e, ⟨false, nm⟩, ⟨false, p⟩)

/-- `_StringGlobber.scandir(path)`, `Lib/glob.py:544-549`: `os.scandir(path)` (`os_scandir_impl`:
the path converted, `opendir`), `list(scandir_it)` (each entry made in turn; a failed `readdir`
raises `OSError` out of `list()`, and the `with` closes the iterator), then the generator of
`(entry, entry.name, entry.path)` over the list, which cannot raise. -/
def strScandir (so : SOs) (path : PV) : Py (List (SEnt × PV × PV) × Option PyExc) := do
  let (_, b) ← pathConv "scandir" (.val path)
  let (ents, stop) ← match so.scandir b with
    | .ok l => .ok l
    | .error n => .error (oserr n)
  let entries ← ents.mapM (mkEntry path.isb b)
  match stop with
  | some n => .error (oserr n)
  | none => .ok (entries, none)

/-- `operator.add(path, text)` (`_StringGlobber.concat_path`, `Lib/glob.py:541`) for a `str` text. -/
def addPV (p : PV) (t : S) : Py PV :=
  if p.isb then .error (.typeError "can't concat str to bytes") else .ok ⟨false, p.s ++ t⟩

/-- `entry.is_dir()` and `entry.is_dir(follow_symlinks=b)` of a `DirEntry`. -/
def sIsDirE (e : SEnt) : Option Bool → Py Bool
  | some false => match e.isDirNF with
    | .ok b => .ok b
    | .error n => .error (oserr n)
  | _ => match e.isDir with
    | .ok b => .ok b
    | .error n => .error (oserr n)

/-- `_StringGlobber`'s operations, `Lib/glob.py:537-553`: `lexists` is `os.path.lexists` (`:540`, no
`dir_fd`), `concat_path` is `operator.add`, `stringify_path` returns the path. -/
def strOps {M : Type} (so : SOs) (cp : S → Bool → Py M) (mt : M → PV → Option Nat → Py Bool) :
    GOps PV SEnt M :=
  { lexists := fun p => lexistsG so.g p none
    scandir := strScandir so
    concat := addPV
    stringify := fun p => .ok p
    isDir := sIsDirE
    cp := cp
    mt := mt
    fuel := so.fuel }

end PyLean.TextLibs.Glob

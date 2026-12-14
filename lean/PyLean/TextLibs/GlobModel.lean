import PyLean.TextLibs.FnmatchApi
import PyLean.TextLibs.PathProps
import PyLean.TextLibs.PathPxSplit

/-!
Model of `Lib/glob.py`, CPython 3.15.2, as it runs on Linux (`os.path is posixpath`, `os.sep` is
`/`, `os.altsep` is `None`).

A `str` or `bytes` is a `PV` (its code points or byte values). `fnmatch.filter` and
`fnmatch._translate` are the reviewed models of `FnmatchModel`; `os.path.split`, `os.path.join` and
`os.path.splitdrive` are the reviewed `splitP`, `joinP` and `splitdriveP`; `re.compile` and the bound
`Pattern.match` are callbacks, as in `FnmatchModel`.

`re.split(any_sep, pat)` (`Lib/glob.py:312`) is modelled on the three shapes `any_sep` can have:
a character class of the separators' characters (more than one separator), a literal string (one
non-empty separator), and the empty pattern (one empty separator), which matches at every position;
`re.split` returns the text between the leftmost non-overlapping matches (`pattern_split`,
`Modules/_sre/sre.c`). An empty class (`[]`, every separator empty) fails to compile.

The operating system is `GOs`: each system call glob makes is an arbitrary function of its
arguments, answering a result or an `errno`, so every file system, as it is during the call, is one
of them:
* `lstat(2)` and `stat(2)` of a path's bytes, or `fstatat(2)` relative to a directory fd: the
  `st_mode`;
* `open(2)`/`openat(2)` of a directory (`O_RDONLY|O_DIRECTORY`): the new fd (a non-negative C
  `int`);
* `close(2)`;
* `opendir(3)` of a path's bytes and `fdopendir(3)` of a duplicated fd, with the `readdir(3)` that
  follows: the entries in order (each its `d_name` bytes and what `DirEntry.is_dir()` returns, or
  the `errno` of the `OSError` it raises), and how the stream ended (`none`, or the `errno` of a
  failed `readdir`).

Scope limits, stated:
* The file system does not change during one call of `glob`, and the iteration of an `iglob`
  iterator; with that, a generator is fully described by what it yields and how it ends (`Run`).
  A consumer that stops early sees a prefix of `ys`. The audit events of `os.scandir`, `open` and
  `os.listdir` (`PySys_Audit`) are not modelled; the two `sys.audit` calls of `iglob` are
  modelled with their arguments, as the calls the hooks see in order (`AudCall`), and a hook is a
  callback of the event and its arguments that can raise.
* The recursion of `_rlistdir` is bounded by `GOs.fuel` (Python's own bound is the recursion limit,
  `RecursionError`, not modelled).
* `pathname` is a `str` or a `bytes`; `dir_fd` is `None` or an `int`; `recursive` and
  `include_hidden` are their truth values (a `__bool__` that raises is out of scope; `recursive` reaches
  `sys.audit` as passed, so it is a `bool` there); `root_dir` is
  any object (`os.fspath` of it is the reviewed `fspath`).
* `functools.lru_cache` on `_compile_pattern` only returns an earlier result for equal arguments, and
  `re.compile` is a function of its arguments, so it is not observable; the arguments are hashable
  (the callers pass a `str`, a `str` or tuple of `str`, and truth values).
* `translate`'s `seps` is a false value (`None`, empty) or a sequence of `str` (a `str` is the
  sequence of its characters), given as the list of its items.
-/

namespace PyLean.TextLibs.Glob

open PyLean
open PyLean.TextLibs.Path (PV PathArg fspath joinP splitP splitdriveP pathConv isOSErr isValErr
  sIsDir errnoCls fsdec fsencodeV)
open PyLean.TextLibs.Fnmatch (S reEscape1 reOpen reClose translateParts Names)

/-! ### `has_magic`, `_ishidden`, `_isrecursive`, `escape` -/

/-- One of `*`, `?`, `[`: the class `([*?[])` of `magic_check` and `magic_check_bytes`,
`Lib/glob.py:242-243`. -/
def isMagic (c : Nat) : Bool := c == 42 || c == 63 || c == 91

/-- `magic_check.search(s)` (or `magic_check_bytes.search`): the offset of the first match. -/
def magicSearch : S → Option Nat
  | [] => none
  | c :: r => if isMagic c then some 0 else (magicSearch r).map (· + 1)

/-- An argument of `has_magic` or `_isrecursive`: a `str` or `bytes`, another bytes-like object
(`bytearray`, `memoryview`: its class and content), or any other object (its class). -/
inductive GObj where
  | pv (v : PV)
  | byteslike (cls : String) (s : S)
  | other (cls : String)
  deriving Repr, DecidableEq, Inhabited

/-- `has_magic(s)`, `Lib/glob.py:245-250`. A bytes-like object that is not a `bytes` reaches the
`str` pattern, whose `search` raises; so does any other object. -/
def hasMagic : GObj → Py Bool
  | .pv v =>
    if v.isb then .ok (magicSearch v.s).isSome
    else .ok (magicSearch v.s).isSome
  | .byteslike _ _ => .error (.typeError "cannot use a string pattern on a bytes-like object")
  | .other c => .error (.typeError s!"expected string or bytes-like object, got '{c}'")

/-- `has_magic` of a `str` or `bytes`. -/
def hasMagicV (v : PV) : Bool := (magicSearch v.s).isSome

/-- An item of a sequence as `==` sees it: a one-character `str` or an `int`. -/
inductive Item where
  | ch (c : Nat)
  | int (n : Nat)
  deriving DecidableEq

/-- `x == y` of two items: a `str` never equals an `int`. -/
def itemEq : Item → Item → Bool
  | .ch a, .ch b => a == b
  | .int a, .int b => a == b
  | _, _ => false

/-- `_ishidden(path)`, `Lib/glob.py:252-253`: `path[0] in ('.', b'.'[0])`. An item of a `str` is a
one-character `str`, of a `bytes` an `int`; the tuple holds `'.'` and `46`. -/
def ishidden (v : PV) : Py Bool :=
  match v.s with
  | [] => .error (.indexError (if v.isb then "index out of range" else "string index out of range"))
  | c :: _ => .ok ([Item.ch 46, Item.int 46].any (itemEq (if v.isb then .int c else .ch c)))

/-- `_isrecursive(pattern)`, `Lib/glob.py:255-259`. A bytes-like object that is not a `bytes`, and
any other object (scope: no `__eq__` of its own), is compared with `'**'` and is unequal. -/
def isrecursive : GObj → Bool
  | .pv v => if v.isb then v.s == [42, 42] else v.s == [42, 42]
  | .byteslike _ _ => false
  | .other _ => false

theorem magicSearch_lt : ∀ (s : S) (i : Nat), magicSearch s = some i → i < s.length
  | [], i, h => by simp [magicSearch] at h
  | c :: r, i, h => by
    unfold magicSearch at h
    by_cases hc : isMagic c
    · simp only [hc, if_true, Option.some.injEq] at h; subst h; simp
    · simp only [hc, Bool.false_eq_true, if_false] at h
      cases h' : magicSearch r with
      | none => simp [h'] at h
      | some j =>
        simp only [h', Option.map_some, Option.some.injEq] at h
        subst h
        have := magicSearch_lt r j h'
        simp; omega

/-- `magic_check.sub(r'[\1]', s)` (`Lib/glob.py:268`, `:270`): the text before the leftmost match
kept, the match (one character, group 1) replaced by `[`, the group, `]`, and the search resumed
after it. -/
def magicSub (s : S) : S :=
  match h : magicSearch s with
  | none => s
  | some i =>
    have : i < s.length := magicSearch_lt s i h
    s.take i ++ [91, s.getD i 0, 93] ++ magicSub (s.drop (i + 1))
termination_by s.length
decreasing_by simp only [List.length_drop]; omega

/-- `escape(pathname)`, `Lib/glob.py:261-271`: `os.path.splitdrive` (posix: `p[:0], p` after
`os.fspath`), the substitution on the rest (`bytes` or `str` pattern by its kind), `drive + rest`. -/
def escape (a : PathArg) : Py PV := do
  let (drive, p) ← splitdriveP a
  let p : PV := if p.isb then ⟨true, magicSub p.s⟩ else ⟨false, magicSub p.s⟩
  return ⟨drive.isb, drive.s ++ p.s⟩

/-! ### `translate` -/

/-- `re.escape(s)` of a `str`: each character by `_special_chars_map`. -/
def reEscapeS (s : S) : S := s.flatMap reEscape1

/-- `re.split` on a class of characters: the text between the characters `p` holds. -/
def splitWhen (p : Nat → Bool) : S → List S
  | [] => [[]]
  | c :: r =>
    if p c then [] :: splitWhen p r
    else match splitWhen p r with
      | t :: ts => (c :: t) :: ts
      | [] => [[c]]

/-- `re.split` on a non-empty literal `sep`: the text between the leftmost non-overlapping
occurrences. -/
def splitSub (sep : S) : S → List S
  | [] => [[]]
  | c :: r =>
    if h : sep ≠ [] ∧ sep.isPrefixOf (c :: r) then
      have : 0 < sep.length := List.length_pos_iff.mpr h.1
      [] :: splitSub sep ((c :: r).drop sep.length)
    else match splitSub sep r with
      | t :: ts => (c :: t) :: ts
      | [] => [[c]]
termination_by s => s.length
decreasing_by
  all_goals simp_wf
  all_goals omega

/-- The parts `re.split(any_sep, pat)` gives for a `str` `pat` and the (non-empty) `seps`. -/
def splitParts (seps : List S) (pat : S) : List S :=
  if seps.length > 1 then splitWhen (fun c => seps.flatten.contains c) pat
  else match seps with
    | [sep] => if sep = [] then [] :: pat.map (fun c => [c]) ++ [[]] else splitSub sep pat
    | _ => [pat]

/-- `re.split(any_sep, pat)`, `Lib/glob.py:312`: the pattern is compiled first (an empty class
`[]` fails), then `pat`'s type is checked (a `str` pattern takes only a `str`). -/
def reSplit (seps : List S) (pat : GObj) : Py (List S) :=
  if seps.length > 1 ∧ (seps.map reEscapeS).flatten = [] then
    .error (.named "PatternError" "unterminated character set at position 0")
  else match pat with
    | .pv v =>
      if v.isb then .error (.typeError "cannot use a string pattern on a bytes-like object")
      else .ok (splitParts seps v.s)
    | .byteslike _ _ => .error (.typeError "cannot use a string pattern on a bytes-like object")
    | .other c => .error (.typeError s!"expected string or bytes-like object, got '{c}'")

/-- The regex pieces of `Lib/glob.py:297-309`. -/
structure Pieces where
  anySep : S
  notSep : S
  oneLast : S
  oneSeg : S
  anySegs : S
  anyLast : S
  deriving Repr, DecidableEq

/-- `Lib/glob.py:297-309`: `escaped_seps`, `any_sep`, `not_sep`, and the segment pieces for
`include_hidden` true and false. -/
def pieces (seps : List S) (incl : Bool) : Pieces :=
  let esc := (seps.map reEscapeS).flatten
  let anySep := if seps.length > 1 then [91] ++ esc ++ [93] else esc
  let notSep := [91, 94] ++ esc ++ [93]
  if incl then
    let oneLast := notSep ++ [43]
    let oneSeg := oneLast ++ anySep
    let anySegs := [40, 63, 58, 46, 43] ++ anySep ++ [41, 63]
    let anyLast := [46, 42]
    ⟨anySep, notSep, oneLast, oneSeg, anySegs, anyLast⟩
  else
    let oneLast := [91, 94] ++ esc ++ [46, 93] ++ notSep ++ [42]
    let oneSeg := oneLast ++ anySep
    let anySegs := [40, 63, 58] ++ oneSeg ++ [41, 42]
    let anyLast := anySegs ++ [40, 63, 58] ++ oneLast ++ [41, 63]
    ⟨anySep, notSep, oneLast, oneSeg, anySegs, anyLast⟩

/-- `(?!\.)` -/
def noDot : S := [40, 63, 33, 92, 46, 41]

/-- The loop `for idx, part in enumerate(parts):`, `Lib/glob.py:314-329`; `idx` and the parts left,
`results` the list being built. -/
def tLoop (P : Pieces) (rec incl : Bool) (parts : List S) : Nat → List S → List S → Py (List S)
  | _, [], results => .ok results
  | idx, part :: rest, results =>
    let lastIdx := parts.length - 1
    if part = [42] then
      tLoop P rec incl parts (idx + 1) rest (results ++ [if idx < lastIdx then P.oneSeg else P.oneLast])
    else if rec ∧ part = [42, 42] then
      if idx < lastIdx then
        tLoop P rec incl parts (idx + 1) rest
          (if parts.getD (idx + 1) [] ≠ [42, 42] then results ++ [P.anySegs] else results)
      else tLoop P rec incl parts (idx + 1) rest (results ++ [P.anyLast])
    else do
      let results ← if part ≠ [] then do
          let results := if ¬incl ∧ (part.head? = some 42 ∨ part.head? = some 63) then
            results ++ [noDot] else results
          let (ps, _) ← translateParts part (P.notSep ++ [42]) P.notSep
          pure (results ++ ps)
        else pure results
      let results := if idx < lastIdx then results ++ [P.anySep] else results
      tLoop P rec incl parts (idx + 1) rest results

/-- `translate(pat, *, recursive, include_hidden, seps)`, `Lib/glob.py:279-331`; `seps = []` is a
false value (on Linux `os.path.altsep` is `None`, so the default is `os.path.sep`, `'/'`). -/
def translate (pat : GObj) (rec incl : Bool) (seps : List S) : Py S := do
  let seps := if seps = [] then [[47]] else seps
  let P := pieces seps incl
  let parts ← reSplit seps pat
  let results ← tLoop P rec incl parts 0 parts []
  return reOpen ++ results.flatten ++ reClose

/-- `_compile_pattern(pat, seps, case_sensitive, recursive)`, `Lib/glob.py:334-340`: `re.compile`
(`cp`) gets the translation (with `include_hidden=True`) and whether `re.IGNORECASE` is set; its
result (the `.match` taken of it) is the value. -/
def compilePattern {M : Type} (cp : S → Bool → Py M) (pat : GObj) (seps : List S) (cs rec : Bool) :
    Py M := do
  let ign := !cs
  let regex ← translate pat rec true seps
  cp regex ign

/-! ### `_join` -/

/-- `_join(dirname, basename)`, `Lib/glob.py:236-240`. -/
def joinG (d b : PV) : Py PV :=
  if d.s = [] ∨ b.s = [] then .ok (if d.s ≠ [] then d else b)
  else joinP (.val d) [.val b]

/-! ### The operating system -/

/-- A directory entry: its `d_name` bytes, and what `DirEntry.is_dir()` returns or the `errno` of
the `OSError` it raises. -/
structure DEnt where
  name : List Nat
  isDir : Except Nat Bool
  deriving Repr, Inhabited

/-- A directory stream: its entries in order, then `none` at the end or the `errno` of a failed
`readdir`. -/
structure Listing where
  ents : List DEnt
  stop : Option Nat
  deriving Repr, Inhabited

/-- The system calls `glob` makes. `none` for a directory fd is the working directory (the call
without `*at`). -/
structure GOs where
  lstat : Option Int → List Nat → Except Nat UInt32
  stat : Option Int → List Nat → Except Nat UInt32
  openDir : Option Int → List Nat → Except Nat (Fin 2147483648)
  close : Int → Except Nat Unit
  scandir : List Nat → Except Nat Listing
  fdscandir : Int → Except Nat Listing
  fuel : Nat

/-- The `OSError` subclass of an `errno` (its message is never observed: glob catches every
`OSError` it meets). -/
def oserr (n : Nat) : PyExc := .named (errnoCls n) s!"~[Errno {n}]"

/-- `_fd_converter`, `Modules/posixmodule.c:1161-1196`, for an `int`. -/
def fdConv (n : Int) : Py Int :=
  if n > 2147483647 then .error (.overflowError "fd is greater than maximum")
  else if n < -2147483648 then .error (.overflowError "fd is less than minimum")
  else .ok n

/-- `dir_fd_converter`, `Modules/posixmodule.c:1198-1214`, for an `int`; `DEFAULT_DIR_FD` is
`AT_FDCWD` (`-100` on Linux), for which the call without `*at` is made. -/
def dirFdConv (n : Int) : Py (Option Int) := do
  let n ← fdConv n
  return if n = -100 then none else some n

/-- `os.lstat(path, dir_fd=dir_fd)` (`posix_do_stat`): `path` converted first, then `dir_fd`. -/
def osLstatG (o : GOs) (v : PV) (dirFd : Option Int) : Py UInt32 := do
  let (_, b) ← pathConv "lstat" (.val v)
  let d ← match dirFd with
    | none => pure none
    | some n => dirFdConv n
  match o.lstat d b with
  | .ok m => .ok m
  | .error n => .error (oserr n)

/-- `os.stat(path, dir_fd=dir_fd)`. -/
def osStatG (o : GOs) (v : PV) (dirFd : Option Int) : Py UInt32 := do
  let (_, b) ← pathConv "stat" (.val v)
  let d ← match dirFd with
    | none => pure none
    | some n => dirFdConv n
  match o.stat d b with
  | .ok m => .ok m
  | .error n => .error (oserr n)

/-- `os.open(path, _dir_open_flags, dir_fd=dir_fd)` (`os_open_impl`). -/
def osOpenDir (o : GOs) (v : PV) (n : Int) : Py Int := do
  let (_, b) ← pathConv "open" (.val v)
  let d ← dirFdConv n
  match o.openDir d b with
  | .ok fd => .ok (fd.val : Int)
  | .error e => .error (oserr e)

/-- The argument of `os.scandir`: a path or an fd. -/
inductive ScanArg where
  | path (v : PV)
  | fd (n : Int)

/-- `os.scandir(arg)` (`os_scandir_impl`, `Modules/posixmodule.c:17258-17358`): the stream, and
whether the names are `bytes` (a `bytes` path; a `str` path and an fd give `str` names). -/
def osScandir (o : GOs) : ScanArg → Py (Listing × Bool)
  | .path v => do
    let (_, b) ← pathConv "scandir" (.val v)
    match o.scandir b with
    | .ok l => .ok (l, v.isb)
    | .error n => .error (oserr n)
  | .fd n => do
    let n ← fdConv n
    match o.fdscandir n with
    | .ok l => .ok (l, false)
    | .error e => .error (oserr e)

/-- `DirEntry.name`, made when the iterator yields the entry: the bytes, or their
`os.fsdecode`. -/
def entName (isbN : Bool) (e : DEnt) : Py PV :=
  if isbN then .ok ⟨true, e.name⟩ else do
    let s ← fsdec e.name
    return ⟨false, s⟩

/-! ### Generators -/

/-- A run of a generator: what it yields, in order, and how it ends (`none`: it returns; `some e`:
it raises `e`). -/
structure Run where
  ys : List PV
  exc : Option PyExc
  deriving Inhabited

def Run.nil : Run := ⟨[], none⟩
def Run.yield1 (y : PV) : Run := ⟨[y], none⟩
def Run.raise (e : PyExc) : Run := ⟨[], some e⟩

/-- `a`, then `b` if `a` returned. -/
def Run.seq (a b : Run) : Run :=
  match a.exc with
  | some _ => a
  | none => ⟨a.ys ++ b.ys, b.exc⟩

/-- `for x in xs: <k x>` over a list. -/
def Run.forL {α : Type} : List α → (α → Run) → Run
  | [], _ => .nil
  | x :: r, k => (k x).seq (Run.forL r k)

/-- `for y in g: <k y>` over a generator's run: the bodies for its yields in order, then how it
ended. -/
def Run.forR (g : Run) (k : PV → Run) : Run := (Run.forL g.ys k).seq ⟨[], g.exc⟩

/-- A list (or the exception that a function returning it raised), iterated. -/
def Run.ofPy (r : Py (List PV)) : Run :=
  match r with
  | .ok l => ⟨l, none⟩
  | .error e => .raise e

/-- `list(g)`. -/
def Run.toList (r : Run) : Py (List PV) :=
  match r.exc with
  | some e => .error e
  | none => .ok r.ys

/-! ### `_iterdir`, `_listdir`, `_rlistdir` -/

/-- The body of `for entry in it:` for one entry named `nm`, `Lib/glob.py:184-191`: what it yields,
nothing, or the exception the inner `try` lets through (an `OSError`, from `entry.is_dir()`, is
caught). -/
def entStep (dironly enc : Bool) (e : DEnt) (nm : PV) : Py (Option PV) :=
  let inner : Py (Option PV) := do
    let keep ← if !dironly then pure true else
      match e.isDir with
      | .ok b => pure b
      | .error n => .error (oserr n)
    if keep then
      if enc then do
        let b ← fsencodeV nm
        return some ⟨true, b⟩
      else return some nm
    else return none
  match inner with
  | .error x => if isOSErr x then .ok none else .error x
  | r => r

/-- `for entry in it:` over the stream's entries, then its end (a failed `readdir` raises
`OSError`). -/
def entLoop (dironly enc isbN : Bool) (stop : Option Nat) : List DEnt → Run
  | [] => ⟨[], stop.map oserr⟩
  | e :: es =>
    match entName isbN e with
    | .error x => .raise x
    | .ok nm =>
      match entStep dironly enc e nm with
      | .error x => .raise x
      | .ok none => entLoop dironly enc isbN stop es
      | .ok (some y) =>
        let r := entLoop dironly enc isbN stop es
        ⟨y :: r.ys, r.exc⟩

/-- `Lib/glob.py:166-180`: the argument of `os.scandir`, the fd to close, and whether names are
encoded (`fsencode`). -/
def iterSetup (o : GOs) (dirname : PV) (dirFd : Option Int) : Py (ScanArg × Option Int × Bool) :=
  match dirFd with
  | some n =>
    if dirname.s ≠ [] then do
      let fd ← osOpenDir o dirname n
      return (.fd fd, some fd, dirname.isb)
    else .ok (.fd n, none, dirname.isb)
  | none =>
    if dirname.s ≠ [] then .ok (.path dirname, none, false)
    else if dirname.isb then .ok (.path ⟨true, [46]⟩, none, false)
    else .ok (.path ⟨false, [46]⟩, none, false)

/-- `except OSError: return`, `Lib/glob.py:195-196`. -/
def catchOS (r : Run) : Run :=
  match r.exc with
  | some x => if isOSErr x then ⟨r.ys, none⟩ else r
  | none => r

/-- `_iterdir(dirname, dir_fd, dironly)`, `Lib/glob.py:164-196`. `finally: os.close(fd)` runs after
the loop, however it ended; an `OSError` it raises replaces the exception in flight. -/
def iterdir (o : GOs) (dirname : PV) (dirFd : Option Int) (dironly : Bool) : Run :=
  catchOS <|
    match iterSetup o dirname dirFd with
    | .error x => .raise x
    | .ok (arg, fd, enc) =>
      let body : Run :=
        match osScandir o arg with
        | .error x => .raise x
        | .ok (l, isbN) => entLoop dironly enc isbN l.stop l.ents
      match fd with
      | none => body
      | some f =>
        match o.close f with
        | .ok () => body
        | .error n => ⟨body.ys, some (oserr n)⟩

/-- `_listdir(dirname, dir_fd, dironly)`, `Lib/glob.py:198-200`: `list` of the generator (closed
after, which does nothing to a finished generator). -/
def listdir (o : GOs) (dirname : PV) (dirFd : Option Int) (dironly : Bool) : Py (List PV) :=
  (iterdir o dirname dirFd dironly).toList

/-- `_rlistdir(dirname, dir_fd, dironly, include_hidden)`, `Lib/glob.py:203-211`, with fuel for its
depth. -/
def rlistdir (o : GOs) : Nat → PV → Option Int → Bool → Bool → Run
  | 0, _, _, _, _ => .raise .modelFuel
  | f + 1, dirname, dirFd, dironly, incl =>
    match listdir o dirname dirFd dironly with
    | .error x => .raise x
    | .ok names => Run.forL names fun x =>
      let shown : Py Bool := if incl then .ok true else (ishidden x).map (!·)
      match shown with
      | .error e => .raise e
      | .ok false => .nil
      | .ok true =>
        (Run.yield1 x).seq <|
          match (if dirname.s ≠ [] then joinG dirname x else .ok x) with
          | .error e => .raise e
          | .ok path => Run.forR (rlistdir o f path dirFd dironly incl) fun y =>
              match joinG x y with
              | .ok z => .yield1 z
              | .error e => .raise e

/-! ### `_lexists`, `_isdir` -/

/-- `_lexists(pathname, dir_fd)`, `Lib/glob.py:214-223`; without `dir_fd` it is
`os.path.lexists(pathname)` (`genericpath.lexists`, `Lib/genericpath.py`: `os.lstat` with
`(OSError, ValueError)` caught). -/
def lexistsG (o : GOs) (v : PV) (dirFd : Option Int) : Py Bool :=
  match dirFd with
  | none =>
    match osLstatG o v none with
    | .ok _ => .ok true
    | .error e => if isOSErr e || isValErr e then .ok false else .error e
  | some n =>
    match osLstatG o v (some n) with
    | .ok _ => .ok true
    | .error e => if isOSErr e || isValErr e then .ok false else .error e

/-- `_isdir(pathname, dir_fd)`, `Lib/glob.py:225-234`; without `dir_fd` it is
`os.path.isdir(pathname)` (`genericpath.isdir`: `os.stat` with `(OSError, ValueError)` caught, then
`stat.S_ISDIR`). -/
def isdirG (o : GOs) (v : PV) (dirFd : Option Int) : Py Bool :=
  match dirFd with
  | none =>
    match osStatG o v none with
    | .ok m => .ok (sIsDir m)
    | .error e => if isOSErr e || isValErr e then .ok false else .error e
  | some n =>
    match osStatG o v (some n) with
    | .ok m => .ok (sIsDir m)
    | .error e => if isOSErr e || isValErr e then .ok false else .error e

/-! ### `_glob0`, `_glob1`, `_glob2` -/

/-- `_glob0(dirname, basename, dir_fd, dironly, include_hidden)`, `Lib/glob.py:141-150` (`dironly`
and `include_hidden` are not read). -/
def glob0 (o : GOs) (dirname basename : PV) (dirFd : Option Int) (_dironly _incl : Bool) :
    Py (List PV) :=
  if basename.s ≠ [] then do
    let p ← joinG dirname basename
    let ex ← lexistsG o p dirFd
    return if ex then [basename] else []
  else do
    let d ← isdirG o dirname dirFd
    return if d then [basename] else []

/-- `(x for x in names if not _ishidden(x))`, `Lib/glob.py:138`, as `fnmatch.filter` iterates it:
the names kept, then the exception of the first `_ishidden` that raises. -/
def hiddenFilter : List PV → List PathArg → Names
  | [], acc => .iter acc none
  | x :: r, acc =>
    match ishidden x with
    | .error e => .iter acc (some e)
    | .ok true => hiddenFilter r acc
    | .ok false => hiddenFilter r (acc ++ [.val x])

/-- The `str` or `bytes` of a name `fnmatch.filter` returned (always one of the names given). -/
def argPV : PathArg → PV
  | .val v => v
  | _ => default

/-- `_glob1(dirname, pattern, dir_fd, dironly, include_hidden)`, `Lib/glob.py:135-139`. -/
def glob1 {M : Type} (cp : PV → Py M) (mt : M → PathArg → Py Bool) (o : GOs) (dirname pattern : PV)
    (dirFd : Option Int) (dironly incl : Bool) : Py (List PV) := do
  let names ← listdir o dirname dirFd dironly
  let keepAll ← if incl then pure true else ishidden pattern
  let ns : Names := if keepAll then .iter (names.map .val) none else hiddenFilter names []
  let r ← Fnmatch.filter cp mt ns (.val pattern)
  return r.map argPV

/-- `_glob2(dirname, pattern, dir_fd, dironly, include_hidden)`, `Lib/glob.py:155-160`. -/
def glob2 (o : GOs) (dirname pattern : PV) (dirFd : Option Int) (dironly incl : Bool) : Run :=
  if ¬ isrecursive (.pv pattern) then .raise (.assertionError "")
  else
    let first : Run :=
      if dirname.s = [] then .yield1 ⟨pattern.isb, []⟩
      else match isdirG o dirname dirFd with
        | .error e => .raise e
        | .ok true => .yield1 ⟨pattern.isb, []⟩
        | .ok false => .nil
    first.seq (rlistdir o o.fuel dirname dirFd dironly incl)

/-! ### `_iglob`, `iglob`, `glob` -/

theorem rstrip_prefix (p : Nat → Bool) (l : List Nat) : Path.rstrip p l <+: l := by
  unfold Path.rstrip
  have h := List.dropWhile_suffix (p := p) (l := l.reverse)
  have := List.reverse_prefix.mpr h
  simpa using this

theorem splitP_dir_lt (v d b : PV) (h : splitP (.val v) = .ok (d, b)) (hne : d ≠ v) :
    d.s.length < v.s.length := by
  simp only [splitP, fspath, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
    Prod.mk.injEq] at h
  obtain ⟨hd, -⟩ := h
  have hpre : d.s <+: v.s := by
    rw [← hd]
    simp only
    split
    · exact (rstrip_prefix _ _).trans (List.take_prefix _ _)
    · exact List.take_prefix _ _
  have hle := hpre.length_le
  rcases Nat.lt_or_eq_of_le hle with hlt | heq
  · exact hlt
  · exfalso
    apply hne
    have hs : d.s = v.s := hpre.eq_of_length heq
    have hb : d.isb = v.isb := by rw [← hd]
    cases d; cases v; simp_all

/-- `_iglob(pathname, root_dir, dir_fd, recursive, dironly, include_hidden)`,
`Lib/glob.py:90-129`. -/
def iglobR {M : Type} (cp : PV → Py M) (mt : M → PathArg → Py Bool) (o : GOs) (pathname root : PV)
    (dirFd : Option Int) (rec dironly incl : Bool) : Run :=
  match hs : splitP (.val pathname) with
  | .error e => .raise e
  | .ok (dirname, basename) =>
    if ¬ hasMagicV pathname then
      if dironly then .raise (.assertionError "")
      else if basename.s ≠ [] then
        match joinG root pathname >>= fun p => lexistsG o p dirFd with
        | .error e => .raise e
        | .ok true => .yield1 pathname
        | .ok false => .nil
      else
        match joinG root dirname >>= fun p => isdirG o p dirFd with
        | .error e => .raise e
        | .ok true => .yield1 pathname
        | .ok false => .nil
    else if dirname.s = [] then
      if rec ∧ isrecursive (.pv basename) then glob2 o root basename dirFd dironly incl
      else .ofPy (glob1 cp mt o root basename dirFd dironly incl)
    else
      let dirs : Run :=
        if h : dirname ≠ pathname ∧ hasMagicV dirname then
          have : dirname.s.length < pathname.s.length := splitP_dir_lt pathname dirname basename hs h.1
          iglobR cp mt o dirname root dirFd rec true incl
        else .yield1 dirname
      let gid : PV → Run :=
        if hasMagicV basename then
          if rec ∧ isrecursive (.pv basename) then fun p => glob2 o p basename dirFd dironly incl
          else fun p => .ofPy (glob1 cp mt o p basename dirFd dironly incl)
        else fun p => .ofPy (glob0 o p basename dirFd dironly incl)
      Run.forR dirs fun d =>
        match joinG root d with
        | .error e => .raise e
        | .ok p => Run.forR (gid p) fun name =>
          match joinP (.val d) [.val name] with
          | .ok z => .yield1 z
          | .error e => .raise e
termination_by pathname.s.length

/-- An argument of `sys.audit` as a hook receives it: `None`, a `bool`, an `int`, or a path argument
(`pathname`, a `str` or `bytes`; `root_dir`, any object, before `os.fspath`). -/
inductive AObj where
  | none
  | bool (b : Bool)
  | int (n : Int)
  | path (a : PathArg)
  deriving Inhabited

/-- One `sys.audit(event, *args)` call, as every audit hook sees it. -/
structure AudCall where
  ev : String
  args : List AObj
  deriving Inhabited

/-- `None` or the object. -/
def AObj.ofRoot : Option PathArg → AObj
  | Option.none => AObj.none
  | some a => .path a

/-- `None` or the `int`. -/
def AObj.ofFd : Option Int → AObj
  | Option.none => AObj.none
  | some n => .int n

/-- `iglob(pathname, *, root_dir, dir_fd, recursive, include_hidden)`, `Lib/glob.py:46-88`: the
`sys.audit` calls the call makes, in order, and the exception raised by the call itself or the
iterator returned (its run). `aud ev args` is what the audit hooks do with the event: return, or
raise (`sys.audit` raises the hook's exception, `Python/sysmodule.c` `sys_audit_impl`). Both audit
calls run when `iglob` is called, before `os.fspath(root_dir)` and before the generator `_iglob`
is created (`iglob` is not itself a generator function). -/
def iglob {M : Type} (cp : PV → Py M) (mt : M → PathArg → Py Bool) (aud : String → List AObj → Py Unit)
    (o : GOs) (pathname : PV) (rootDir : Option PathArg) (dirFd : Option Int) (rec incl : Bool) :
    List AudCall × Py Run :=
  let a1 : List AObj := [.path (.val pathname), .bool rec]
  match aud "glob.glob" a1 with
  | .error e => ([⟨"glob.glob", a1⟩], .error e)
  | .ok () =>
    let a2 : List AObj := [.path (.val pathname), .bool rec, AObj.ofRoot rootDir, AObj.ofFd dirFd]
    let tr : List AudCall := [⟨"glob.glob", a1⟩, ⟨"glob.glob/2", a2⟩]
    match aud "glob.glob/2" a2 with
    | .error e => (tr, .error e)
    | .ok () => (tr, do
      let root ← match rootDir with
        | some a => fspath a
        | none => pure ⟨pathname.isb, []⟩
      let it := iglobR cp mt o pathname root dirFd rec false incl
      if pathname.s = [] ∨ (rec ∧ isrecursive (.pv ⟨pathname.isb, pathname.s.take 2⟩)) then
        match it.ys with
        | [] =>
          match it.exc with
          | none => .ok it
          | some e => .error e
        | s :: rest => .ok (if s.s ≠ [] then it else ⟨rest, it.exc⟩)
      else .ok it)

/-- `glob(pathname, *, root_dir, dir_fd, recursive, include_hidden)`, `Lib/glob.py:16-44`:
`list(iglob(...))`, with `iglob`'s audit calls. -/
def glob {M : Type} (cp : PV → Py M) (mt : M → PathArg → Py Bool) (aud : String → List AObj → Py Unit)
    (o : GOs) (pathname : PV) (rootDir : Option PathArg) (dirFd : Option Int) (rec incl : Bool) :
    List AudCall × Py (List PV) :=
  let r := iglob cp mt aud o pathname rootDir dirFd rec incl
  (r.1, do
    let it ← r.2
    it.toList)

end PyLean.TextLibs.Glob

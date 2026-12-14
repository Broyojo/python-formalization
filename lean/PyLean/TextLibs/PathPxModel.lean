import PyLean.TextLibs.PathNtModel

/-!
`Lib/posixpath.py`, CPython 3.15.2, as `import posixpath` runs it on Linux: the rows past `join`,
`split` and `splitext` (which are in `PathModel`).

On Linux `from posix import _path_normpath as normpath` (`Lib/posixpath.py:341-342`) and
`from posix import _path_splitroot_ex as splitroot` (`:139-140`) succeed, so `normpath` is the C
`os__path_normpath_impl` (`Modules/posixmodule.c:6161-6182`) over `_Py_normpath_and_size`
(`normpathC` in `PathModel`), and `splitroot` is `splitrootP`.

The operating system is `PxOs`: the environment and `os.getcwdb()` of `NtOs` (the same posix
`os.environ`, `Lib/os.py:795-862`), and the system calls the module makes, each an arbitrary
function of its argument, so every file system and password database, as it is at the time of the
call, is one of them:

* `lstat(2)` of a path (as bytes): the `st_mode`, `st_dev` and `st_ino` read here, or the `errno`;
* `readlink(2)`: the link's bytes, or the `errno`;
* `getuid(2)`, and the password database by uid and by name: the entry's `pw_dir` as bytes, or
  none (the `KeyError` of `pwd`).

Scope limits: the file system does not change between the calls of one function; an object's
`__fspath__` and `__bool__` answer the same way each time they are called (`ismount` calls
`__fspath__` twice, `realpath` calls `bool(strict)` more than once); `pw_dir` is a C string (glibc's
NSS fills it; a NULL `pw_dir` would give `None`); `import pwd` succeeds (Linux builds have it).
-/

namespace PyLean.TextLibs.Path

open PyLean

/-! ### The operating system -/

/-- The fields of an `os.stat_result` that `posixpath` reads. `st_mode` is a C `mode_t`. -/
structure PxStat where
  mode : UInt32
  dev : Nat
  ino : Nat
  deriving Repr, DecidableEq, Inhabited

/-- The process's operating system: `NtOs` (environment and `os.getcwdb()`) and the calls of
`os.lstat`, `os.readlink`, `os.getuid`, `pwd.getpwuid` and `pwd.getpwnam`. `fuel` bounds the steps
of `realpath`'s loop the model runs; Python has no bound. -/
structure PxOs extends NtOs where
  lstat : List Nat → Except Nat PxStat
  readlink : List Nat → Except Nat (List Nat)
  uid : Nat
  pwuid : Nat → Option (List Nat)
  pwnam : List Nat → Option (List Nat)
  fuel : Nat

/-- The `OSError` subclass `OSError(errno, ...)` and `PyErr_SetFromErrno` make for an `errno`,
`Objects/exceptions.c:4554-4581`, with Linux's numbers. -/
def errnoCls (n : Nat) : String :=
  if n == 11 || n == 114 || n == 115 then "BlockingIOError"
  else if n == 10 then "ChildProcessError"
  else if n == 32 || n == 108 then "BrokenPipeError"
  else if n == 103 then "ConnectionAbortedError"
  else if n == 111 then "ConnectionRefusedError"
  else if n == 104 then "ConnectionResetError"
  else if n == 17 then "FileExistsError"
  else if n == 2 then "FileNotFoundError"
  else if n == 21 then "IsADirectoryError"
  else if n == 20 then "NotADirectoryError"
  else if n == 4 then "InterruptedError"
  else if n == 13 || n == 1 then "PermissionError"
  else if n == 3 then "ProcessLookupError"
  else if n == 110 then "TimeoutError"
  else "OSError"

/-- `os.strerror` on Linux (glibc) for the numbers the file calls here give. -/
def strerr (n : Nat) : Option String :=
  match n with
  | 1 => some "Operation not permitted"
  | 2 => some "No such file or directory"
  | 5 => some "Input/output error"
  | 13 => some "Permission denied"
  | 20 => some "Not a directory"
  | 21 => some "Is a directory"
  | 22 => some "Invalid argument"
  | 36 => some "File name too long"
  | 40 => some "Too many levels of symbolic links"
  | _ => none

/-- `OSError(errno, os.strerror(errno), filename)`, and what `path_error` raises
(`PyErr_SetFromErrnoWithFilenameObject`, `Modules/posixmodule.c:1952-1956`): the subclass of the
`errno`, and `[Errno n] <strerror>: <repr(filename)>`. -/
def osErr (n : Nat) (fname : PV) : PyExc :=
  .named (errnoCls n) (match strerr n with
    | some m => s!"[Errno {n}] {m}: {natsStr (reprPV fname)}"
    | none => s!"~[Errno {n}]")

/-- The `OSError` classes. -/
def osClasses : List String :=
  ["OSError", "BlockingIOError", "ChildProcessError", "BrokenPipeError", "ConnectionError",
   "ConnectionAbortedError", "ConnectionRefusedError", "ConnectionResetError", "FileExistsError",
   "FileNotFoundError", "IsADirectoryError", "NotADirectoryError", "InterruptedError",
   "PermissionError", "ProcessLookupError", "TimeoutError", "UnsupportedOperation"]

/-- `except OSError` catches it. -/
def isOSErr : PyExc → Bool
  | .named c _ => osClasses.contains c
  | _ => false

/-- `except ValueError` catches it: `ValueError` and the `UnicodeError`s. -/
def isValErr : PyExc → Bool
  | .valueError _ => true
  | .named c _ => ["UnicodeError", "UnicodeEncodeError", "UnicodeDecodeError",
      "UnicodeTranslateError"].contains c
  | _ => false

/-- `except FileNotFoundError` catches it. -/
def isFNF : PyExc → Bool
  | .named c _ => c == "FileNotFoundError"
  | _ => false

/-- `path_converter`, `Modules/posixmodule.c:1398-1597`, for the `path` argument of `fn` with
neither `allow_fd` nor `nullable`, `make_wide` false and `nonstrict` false (`os.lstat`,
`os.readlink`): an object that is neither `str`, `bytes` nor `os.PathLike` is a `TypeError`
(:1512-1524); `__fspath__` is called and its result checked (:1438-1468); a `str` is encoded with
`PyUnicode_EncodeFSDefault` (UTF-8, `surrogateescape`, :1494-1497); a NUL byte is a `ValueError`
(:1526-1531). The `str` or `bytes` (kept as `path->object`, :1577) and the bytes passed on. -/
def pathConv (fn : String) (a : PathArg) : Py (PV × List Nat) := do
  let v ← match a with
    | .other c => .error (.typeError s!"{fn}: path should be string, bytes or os.PathLike, not {c}")
    | a => fspath a
  let b ← if v.isb then pure v.s else fsenc v.s
  if b.contains 0 then .error (.valueError s!"{fn}: embedded null character in path")
  else return (v, b)

/-- `os.lstat(path)`, `os_lstat_impl` (`Modules/posixmodule.c:3361-3366`) and `posix_do_stat`
(`:2909-2972`): the conversion, then lstat(2), whose failure is `path_error` with the converted
`str` or `bytes` as filename. -/
def osLstat (o : PxOs) (a : PathArg) : Py PxStat := do
  let (v, b) ← pathConv "lstat" a
  match o.lstat b with
  | .ok s => .ok s
  | .error n => .error (osErr n v)

/-- `os.readlink(path)`, `os_readlink_impl`, `Modules/posixmodule.c:10936-10974`: the conversion,
then readlink(2); the link's bytes, decoded with `PyUnicode_DecodeFSDefaultAndSize` for a `str`
argument. -/
def osReadlink (o : PxOs) (a : PathArg) : Py PV := do
  let (v, b) ← pathConv "readlink" a
  match o.readlink b with
  | .error n => .error (osErr n v)
  | .ok t =>
    if v.isb then return ⟨true, t⟩
    else return ⟨false, ← fsdec t⟩

/-- `stat.S_IFMT(mode) >> 12`: the file type bits (`Modules/_stat.c`, which `Lib/stat.py:225`
imports over `Lib/stat.py:27-31`). -/
def fmtBits (m : UInt32) : Nat := m.toNat / 4096 % 16

/-- `stat.S_ISLNK`, `S_IFMT(mode) == S_IFLNK` (`0o120000`), `Lib/stat.py:70-72`. -/
def sIsLnk (m : UInt32) : Bool := fmtBits m == 10

/-- `stat.S_ISDIR`, `S_IFMT(mode) == S_IFDIR` (`0o040000`), `Lib/stat.py:50-52`. -/
def sIsDir (m : UInt32) : Bool := fmtBits m == 4

/-- `os.getcwdb()` for `bytes`, `os.getcwd()` for `str`. -/
def cwdOf (o : PxOs) (isb : Bool) : Py (List Nat) := if isb then o.cwdb else getcwd o.toNtOs

/-! ### `normcase`, `splitdrive` -/

/-- `posixpath.normcase`, `Lib/posixpath.py:54-56`. -/
def normcaseP (a : PathArg) : Py PV := fspath a

/-- `posixpath.splitdrive`, `Lib/posixpath.py:132-136`: `p[:0], p`. -/
def splitdriveP (a : PathArg) : Py (PV × PV) := do
  let p ← fspath a
  return (⟨p.isb, p.s.take 0⟩, p)

/-! ### `normpath`, `abspath` -/

/-- `posix._path_normpath` of a `str` or `bytes`, `os__path_normpath_impl`
(`Modules/posixmodule.c:6161-6182`) with its `path_t(make_wide=True, nonstrict=True)` (no NUL
check): a `str` is normalized as it is (`PyUnicode_AsWideCharString`, :1472); a `bytes` is decoded
with `PyUnicode_DecodeFSDefaultAndSize` (:1534), normalized, and encoded back with
`PyUnicode_EncodeFSDefault` (:6178-6180). -/
def normpathPx (v : PV) : Py PV :=
  if v.isb then do
    let w ← fsdec v.s
    let b ← fsenc (normpathC w)
    return ⟨true, b⟩
  else .ok ⟨false, normpathC v.s⟩

/-- `posixpath.abspath`, `Lib/posixpath.py:374-383`. -/
def abspathPx (o : PxOs) (a : PathArg) : Py PV := do
  let path ← fspath a
  let path ← if path.isb then
      if !startsWithL path.s [47] then do
        let c ← o.cwdb
        joinP (.val ⟨true, c⟩) [.val path]
      else pure path
    else
      if !startsWithL path.s [47] then do
        let c ← getcwd o.toNtOs
        joinP (.val ⟨false, c⟩) [.val path]
      else pure path
  normpathPx path

/-! ### `realpath` -/

/-- The `strict` argument of `realpath`: the singletons `ALLOW_MISSING` and `ALL_BUT_LAST`
(`Lib/genericpath.py:207-222`, compared with `is`), or any other object with its truth value
(`bool(strict)`, which can raise; the default `False` is `other (.ok false)`). The singletons are
true (no `__bool__` nor `__len__`). -/
inductive Strict where
  | allowMissing
  | allButLast
  | other (truth : Py Bool)
  deriving Inhabited

/-- What the `if`/`elif` chain of `Lib/posixpath.py:403-410` settles: which exceptions the `except`
of :489 catches (`ignored_error`), the truth of `strict` (tested at :462, :471 and :483), and
`strict is ALL_BUT_LAST` (:490). -/
structure RpMode where
  ign : PyExc → Bool
  strict : Bool
  abl : Bool

/-- `Lib/posixpath.py:403-410`. `elif strict:` asks `bool(strict)` only for an object that is
neither singleton. -/
def rpMode : Strict → Py RpMode
  | .allowMissing => .ok ⟨isFNF, true, false⟩
  | .allButLast => .ok ⟨isFNF, true, true⟩
  | .other t => do
    if ← t then return ⟨fun _ => false, true, false⟩
    else return ⟨isOSErr, false, false⟩

/-- A key or value of `seen`, or an item of `rest`: a path (as code points of the argument's kind)
or `None`. -/
abbrev OPath := Option (List Nat)

/-- `d[k]` of a dict kept as its items in insertion order. -/
def dictGet (d : List (OPath × OPath)) (k : OPath) : Option OPath :=
  (d.find? (·.1 == k)).map (·.2)

/-- `d[k] = v`: the value replaced in place, or a new item at the end. -/
def dictSet (d : List (OPath × OPath)) (k v : OPath) : List (OPath × OPath) :=
  if d.any (·.1 == k) then d.map fun p => if p.1 == k then (k, v) else p else d ++ [(k, v)]

/-- The state of `realpath`'s loop: `rest` with its top (the end of the Python list) first,
`part_count`, the resolved `path`, and `seen`. -/
structure RpSt where
  rest : List OPath
  pc : Nat
  path : List Nat
  seen : List (OPath × OPath)
  deriving Inhabited

/-- How the `try` of `Lib/posixpath.py:459-488` ends without an exception: `continue` with a new
`path` (:466-467, :478-481, :486-487), or the link's target read at :488. -/
inductive RpTry where
  | cont (path : List Nat)
  | link (target : List Nat)

/-- The `try` body, `Lib/posixpath.py:460-488`, for `newpath`, with `pc` the `part_count` after the
decrement of :447. `maxlinks` is `None` (:414), so :468-475 never run. -/
def rpTry (o : PxOs) (m : RpMode) (isb trailing : Bool) (pc : Nat) (seen : List (OPath × OPath))
    (newpath : List Nat) : Py RpTry := do
  let st ← osLstat o (.val ⟨isb, newpath⟩)
  if !sIsLnk st.mode then
    if m.strict && (pc != 0 || trailing) && !sIsDir st.mode then
      .error (osErr 20 ⟨isb, newpath⟩)
    else return .cont newpath
  else
    match dictGet seen (some newpath) with
    | some (some p) => return .cont p
    | some none =>
      if m.strict then .error (osErr 40 ⟨isb, newpath⟩)
      else return .cont newpath
    | none =>
      let t ← osReadlink o (.val ⟨isb, newpath⟩)
      return .link t.s

/-- How one pass of `realpath`'s loop ends: `next` with the state the next pass starts from
(`continue`, or the end of the body), or `done` with what `realpath` returns or raises. -/
inductive RpNext where
  | next (st : RpSt)
  | done (r : Py (List Nat))

/-- One pass of the `while part_count:` of `Lib/posixpath.py:441-511`, its test included.
`rest.pop()` takes the top. -/
def rpBody (o : PxOs) (m : RpMode) (isb trailing : Bool) (st : RpSt) : RpNext :=
  if st.pc == 0 then .done (.ok st.path)
  else
  match st.rest with
  | [] => .done (.error (.indexError "pop from empty list"))
  | none :: r =>
    -- :443-446, a resolved symlink: `seen[rest.pop()] = path`
    match r with
    | [] => .done (.error (.indexError "pop from empty list"))
    | k :: r' => .next { st with rest := r', seen := dictSet st.seen k (some st.path) }
  | some name :: r =>
    let pc := st.pc - 1
    if name.isEmpty || name == [46] then
      .next { st with rest := r, pc }
    else if name == [46, 46] then
      -- :453, `path[:path.rindex(sep)] or sep`; `bytes.rindex` says "subsection"
      if rfind 47 st.path < 0 then
        .done (.error (.valueError (if isb then "subsection not found" else "substring not found")))
      else
        let p := st.path.take (rfind 47 st.path).toNat
        .next { st with rest := r, pc, path := if p.isEmpty then [47] else p }
    else
    let newpath := if st.path == [47] then st.path ++ name else st.path ++ [47] ++ name
    match rpTry o m isb trailing pc st.seen newpath with
    | .error e =>
      -- :489-491, then :511
      if m.ign e then
        if m.abl && pc != 0 then .done (.error e)
        else .next { st with rest := r, pc, path := newpath }
      else .done (.error e)
    | .ok (.cont p) => .next { st with rest := r, pc, path := p }
    | .ok (.link target) =>
      -- :494-509
      let path := if startsWithL target [47] then [47] else st.path
      let parts := target.splitOn 47
      .next { rest := parts.map some ++ none :: some newpath :: r, pc := pc + parts.length, path,
              seen := dictSet st.seen (some newpath) none }

/-- The loop, pass after pass, for at most `fuel` passes. -/
def rpLoop (o : PxOs) (m : RpMode) (isb trailing : Bool) : Nat → RpSt → Py (List Nat)
  | 0, _ => .error .modelFuel
  | fuel + 1, st =>
    match rpBody o m isb trailing st with
    | .done r => r
    | .next st' => rpLoop o m isb trailing fuel st'

/-- The state `realpath` enters its loop with, `Lib/posixpath.py:420-435`, given the starting
`path`. -/
def rpInit (f : List Nat) (path : List Nat) : RpSt :=
  let rest := (rstrip isSepP f).splitOn 47
  { rest := rest.map some, pc := rest.length, path, seen := [] }

/-- `posixpath.realpath(filename, *, strict)`, `Lib/posixpath.py:389-513`. -/
def realpathPx (o : PxOs) (a : PathArg) (strict : Strict) : Py PV := do
  let f ← fspath a
  let m ← rpMode strict
  let path ← if startsWithL f.s [47] then pure [47] else cwdOf o f.isb
  let trailing := f.s.getLast? == some 47
  let r ← rpLoop o m f.isb trailing o.fuel (rpInit f.s path)
  return ⟨f.isb, r⟩

/-! ### `ismount` -/

/-- `posixpath.ismount`, `Lib/posixpath.py:191-218`. -/
def ismountPx (o : PxOs) (a : PathArg) : Py Bool :=
  match osLstat o a with
  | .error e => if isOSErr e || isValErr e then .ok false else .error e
  | .ok s1 =>
    if sIsLnk s1.mode then .ok false
    else do
      let path ← fspath a
      let parent ← if path.isb then joinP (.val path) [.val ⟨true, [46, 46]⟩]
        else joinP (.val path) [.val ⟨false, [46, 46]⟩]
      let s2 ← match osLstat o (.val parent) with
        | .ok s2 => pure (some s2)
        | .error e =>
          if isOSErr e then do
            let parent ← realpathPx o (.val parent) (.other (.ok false))
            match osLstat o (.val parent) with
            | .ok s2 => pure (some s2)
            | .error e => if isOSErr e then pure none else .error e
          else .error e
      match s2 with
      | none => return false
      | some s2 => return s1.dev != s2.dev || s1.ino == s2.ino

/-! ### `expanduser` -/

/-- `pwd.getpwnam(name)`, `pwd_getpwnam_impl` (`Modules/pwdmodule.c:226-301`): the name encoded
with `PyUnicode_EncodeFSDefault` (:234), a NUL byte refused by `PyBytes_AsStringAndSize` (:237),
then the database; `none` is the `KeyError`. -/
def getpwnam (o : PxOs) (name : List Nat) : Py (Option (List Nat)) := do
  let b ← fsenc name
  if b.contains 0 then .error (.valueError "embedded null byte")
  else return o.pwnam b

/-- `posixpath.expanduser`, `Lib/posixpath.py:230-281`. `pw_dir` is decoded with
`PyUnicode_DecodeFSDefault` (`Modules/pwdmodule.c:83-84`, :108); `userhome is None` (:276) is false
for a `str`, so the VxWorks test never runs. -/
def expanduserPx (o : PxOs) (a : PathArg) : Py PV := do
  let path ← fspath a
  if !startsWithL path.s [126] then return path
  let i := (findFrom 47 path.s 1).getD path.s.length
  let home : Option (List Nat) ←
    if i == 1 then do
      if (← environGet o.toNtOs (asc "HOME")).isNone then
        match o.pwuid o.uid with
        | none => pure none
        | some d => pure (some (← fsdec d))
      else pure (some (← environItem o.toNtOs (asc "HOME")))
    else do
      let name ← fsdecodeV ⟨path.isb, (path.s.take i).drop 1⟩
      match ← getpwnam o name with
      | none => pure none
      | some d => pure (some (← fsdec d))
  match home with
  | none => return path
  | some h =>
    let uh ← if path.isb then fsenc h else pure h
    let uh := rstrip isSepP uh
    let r := uh ++ path.s.drop i
    return ⟨path.isb, if r.isEmpty then [47] else r⟩

/-! ### `expandvars` -/

/-- `\w` under `re.ASCII`: `[0-9A-Za-z_]`. -/
def isWordA (c : Nat) : Bool :=
  (48 ≤ c && c ≤ 57) || (65 ≤ c && c ≤ 90) || (97 ≤ c && c ≤ 122) || c == 95

/-- One step of `sub(repl, path)` at the head `c :: r`, with `_varpattern`
(`Lib/posixpath.py:288`), `\$(\w+|\{[^}]*\}?)`: what goes to the output and what is left. A match
starts at `$` followed by `\w` or `{`; at any other character, or a `$` followed by neither, there
is no match and the character is copied. `repl` (:318-332): a name that starts with `{` and does not
end with `}` gives `m[0]`; otherwise the braces are dropped and the name looked up, `m[0]` on
`KeyError`. -/
def varTokP (look : List Nat → Py (Option (List Nat))) (c : Nat) (r : List Nat) :
    Py (List Nat × List Nat) :=
  if c == 36 then
    if r.head?.map isWordA == some true then
      let g := r.takeWhile isWordA
      (varLook look g (36 :: g)).map fun rep => (rep, r.drop g.length)
    else if r.head? == some 123 then
      let g := (braceParts r).1
      let rest := (braceParts r).2
      if g.getLast? != some 125 then .ok (36 :: g, rest)
      else (varLook look ((g.drop 1).dropLast) (36 :: g)).map fun rep => (rep, rest)
    else .ok ([36], r)
  else .ok ([c], r)

/-- `sub(repl, path)`: the steps of `varTokP` from the left. -/
def varScanP (look : List Nat → Py (Option (List Nat))) : (fuel : Nat) → List Nat → Py (List Nat)
  | 0, _ => .error .modelFuel
  | _ + 1, [] => .ok []
  | fuel + 1, c :: r =>
    match varTokP look c r with
    | .error e => .error e
    | .ok (rep, rest) =>
      match varScanP look fuel rest with
      | .error e => .error e
      | .ok t => .ok (rep ++ t)

/-- `posixpath.expandvars`, `Lib/posixpath.py:292-334`: the lookup is `os.environb[name]` for
`bytes` (`getattr(os, 'environb', None)` is not `None` on Linux) and `os.environ[name]` for `str`
(`varLookup`). Compiling the pattern cannot fail, and the module-level cache of the compiled `sub`
does not change a result. -/
def expandvarsPx (o : PxOs) (a : PathArg) : Py PV := do
  let path ← fspath a
  if !path.s.contains 36 then return path
  let r ← varScanP (varLookup o.toNtOs path.isb) (path.s.length + 1) path.s
  return ⟨path.isb, r⟩

/-! ### `relpath` -/

/-- The exceptions `relpath` catches, `Lib/posixpath.py:551`. -/
def relCaughtP : PyExc → Bool
  | .typeError _ => true
  | .named c _ => ["AttributeError", "BytesWarning", "DeprecationWarning"].contains c
  | _ => false

/-- `x.lstrip(sep)` with `sep` of kind `isb`: a `TypeError` for the other kind. -/
def lstripSep (isb : Bool) (v : PV) : Py (List Nat) :=
  if v.isb != isb then .error (.typeError "~lstrip() argument of the other kind")
  else .ok (v.s.dropWhile (· == 47))

/-- `_commonprefix([a, b])` of two lists, `Lib/genericpath.py:115-131`: `m[0]` is a list, so no
`os.fspath`; `min`, `max`, then the first index where they differ. -/
def commonprefix2 (a b : List (List Nat)) : Py (List (List Nat)) := do
  let s1 := minL [a, b]
  let s2 := maxL [a, b]
  match ← cutLoop s2 s1 0 with
  | some i => return s1.take i
  | none => return s1

/-- The `try` body of `relpath`, `Lib/posixpath.py:540-550`. -/
def relBodyP (o : PxOs) (isb : Bool) (path start : PV) : Py PV := do
  let sa ← abspathPx o (.val start)
  let st ← lstripSep isb sa
  let pa ← abspathPx o (.val path)
  let pt ← lstripSep isb pa
  let sl := if st.isEmpty then [] else st.splitOn 47
  let pl := if pt.isEmpty then [] else pt.splitOn 47
  let i := (← commonprefix2 sl pl).length
  let rel := List.replicate (sl.length - i) [46, 46] ++ pl.drop i
  if rel.isEmpty then return ⟨isb, [46]⟩
  return ⟨isb, List.intercalate [47] rel⟩

/-- `posixpath.relpath`, `Lib/posixpath.py:518-553`. `start` is `none` when not given (or `None`). -/
def relpathPx (o : PxOs) (a : PathArg) (start : Option PathArg) : Py PV := do
  let path ← fspath a
  if path.s.isEmpty then .error (.valueError "no path specified")
  else
  let isb := path.isb
  let start ← match start with
    | none => pure ⟨isb, [46]⟩
    | some s => fspath s
  match relBodyP o isb path start with
  | .ok v => .ok v
  | .error e =>
    if relCaughtP e then do
      argCheck "relpath" [.val path, .val start]
      .error e
    else .error e

/-! ### `commonpath` -/

/-- `path.split(sep)` with `sep` of kind `isb`. -/
def splitSepP (isb : Bool) (v : PV) : Py (List (List Nat)) :=
  if v.isb != isb then .error (.typeError "~split() argument of the other kind")
  else .ok (v.s.splitOn 47)

/-- `p.startswith(sep)` with `sep` of kind `isb`. -/
def startsSepP (isb : Bool) (v : PV) : Py Bool :=
  if v.isb != isb then .error (.typeError "~startswith() argument of the other kind")
  else .ok (startsWithL v.s [47])

/-- The `try` body of `commonpath`, `Lib/posixpath.py:577-594`. `isabs, = {...}` unpacks a set of
one or two booleans; two raise the `ValueError` that :581-582 replaces. -/
def commonBodyP (paths : List PV) (isb : Bool) : Py PV := do
  let sp ← paths.mapM (splitSepP isb)
  let abs ← paths.mapM (startsSepP isb)
  if abs.contains true && abs.contains false then
    .error (.valueError "Can't mix absolute and relative paths")
  else
  let isabs := abs.headD false
  let sp := sp.map dropDots
  let s1 := minL sp
  let s2 := maxL sp
  let common ← match ← cutLoop s2 s1 0 with
    | some i => pure (s1.take i)
    | none => pure s1
  let pre : List Nat := if isabs then [47] else []
  return ⟨isb, pre ++ List.intercalate [47] common⟩

/-- `posixpath.commonpath`, `Lib/posixpath.py:561-597`. -/
def commonpathPx (it : PIter) : Py PV := do
  let paths ← fspathAll it.items it.stop
  match paths with
  | [] => .error (.valueError "commonpath() arg is an empty sequence")
  | p0 :: _ =>
    match commonBodyP paths p0.isb with
    | .ok v => .ok v
    | .error e =>
      match e with
      | .typeError _ | .named "AttributeError" _ => do
        argCheck "commonpath" (paths.map .val)
        .error e
      | _ => .error e

end PyLean.TextLibs.Path

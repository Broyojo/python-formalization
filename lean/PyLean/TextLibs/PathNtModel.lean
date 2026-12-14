import PyLean.TextLibs.PathModel
import PyLean.UnicodeObj.CodecProps
import PyLean.UnicodeObj.Repr

/-!
`Lib/ntpath.py`, CPython 3.15.2, as `import ntpath` runs it on Linux.

Every `try: from nt import ... except ImportError:` and `from _winapi import ...` of the module fails
there, so these run:

* `splitroot` and `normpath` are the Python fallbacks, `Lib/ntpath.py:174-216` and `:477-511`
  (`splitrootN` and `normpathN` in `PathModel`);
* `normcase` is the fallback at `:69-77`, not the `_winapi.LCMapStringEx` body at `:50-67`;
* `abspath` is the fallback at `:519-528`, not the `nt._getfullpathname` body at `:531-556`;
* `realpath` is `abspath` (`:562-563`), and `_readlink_deep`, `_getfinalpathname_nonstrict` and the
  `realpath` of `:565-757` are never defined;
* `ismount` runs with `_getvolumepathname = None` (`:278-281`);
* `isdevdrive` is `genericpath.isdevdrive`; the body at `:888-893` is never defined.

The operating system is `NtOs`: the process environment as `posix.environ` holds it (bytes to
bytes, the `_data` of both `os.environ` and `os.environb`, `Lib/os.py:795-862`), and
`os.getcwdb()`, which can raise. `os.getcwd()` is its bytes decoded as `posix_getcwd` does, with
the file system encoding (UTF-8) and `surrogateescape`; `os.fsdecode` and `os.fsencode`
(`Lib/os.py:877-899`) use the same codec.
-/

namespace PyLean.TextLibs.Path

open PyLean

/-- The ASCII code points of a Lean string. -/
def asc (s : String) : List Nat := s.toList.map Char.toNat

/-- A model string as a Lean string, for messages. -/
def natsStr (l : List Nat) : String := String.ofList (l.map Char.ofNat)

/-! ### Linux `os` -/

/-- The process environment and the working directory. -/
structure NtOs where
  /-- `posix.environ`: encoded keys and values, the `_data` dict of `os.environ` and `os.environb`.
  A dict has one value per key; the first pair with a key is the one read. -/
  env : List (List Nat × List Nat)
  /-- `os.getcwdb()`: the working directory, or the exception it raises. -/
  cwdb : Py (List Nat)

/-- `os.environ._data[key]` (and `os.environb[key]`, whose `encodekey` and `decodevalue` are
`_check_bytes` and `bytes`, `Lib/os.py:854-862`): `none` is the `KeyError`. -/
def envData (o : NtOs) (k : List Nat) : Option (List Nat) :=
  (o.env.find? (·.1 == k)).map (·.2)

/-- `bytes.decode('utf-8', 'surrogateescape')`: `os.fsdecode` of a `bytes`. -/
def fsdec (b : List Nat) : Py (List Nat) := UnicodeObj.utf8Decode b .surrogateescape

/-- `str.encode('utf-8', 'surrogateescape')`: `os.fsencode` of a `str`. -/
def fsenc (s : List Nat) : Py (List Nat) := UnicodeObj.utf8Encode s .surrogateescape

/-- `os.environ[key]` for a `str` key, `_Environ.__getitem__`, `Lib/os.py:724-730`, with the posix
`encode` and `decode` of `Lib/os.py:811-819`: the key is encoded (which can raise
`UnicodeEncodeError`), looked up, and the value decoded. `none` is the `KeyError`. `key in
os.environ` and `os.environ.get(key)` (`Mapping.__contains__` and `Mapping.get`) are this lookup with
the `KeyError` caught. -/
def environGet (o : NtOs) (k : List Nat) : Py (Option (List Nat)) := do
  let kb ← fsenc k
  match envData o kb with
  | none => return none
  | some v => return some (← fsdec v)

/-- `os.getcwd()`: `os.getcwdb()` decoded. -/
def getcwd (o : NtOs) : Py (List Nat) := do
  let b ← o.cwdb
  fsdec b

/-- `os.fsdecode` of a `str` or `bytes`, `Lib/os.py:889-899`: its `os.fspath` returns it. -/
def fsdecodeV (v : PV) : Py (List Nat) := if v.isb then fsdec v.s else .ok v.s

/-- `os.fsencode` of a `str` or `bytes`, `Lib/os.py:877-887`. -/
def fsencodeV (v : PV) : Py (List Nat) := if v.isb then .ok v.s else fsenc v.s

/-! ### `_get_bothseps`, `split`, `basename`, `dirname` -/

/-- `_get_bothseps`, `Lib/ntpath.py:34-38`. The argument is any object; only
`isinstance(path, bytes)` is asked of it. -/
def bothseps : PathArg → PV
  | .val v => if v.isb then ⟨true, [92, 47]⟩ else ⟨false, [92, 47]⟩
  | _ => ⟨false, [92, 47]⟩

/-- The `while` of `ntpath.split`, `Lib/ntpath.py:234-235`: `i` moves left while `p[i-1]` is not in
`seps`. -/
def splitScan (seps p : List Nat) : (fuel i : Nat) → Nat
  | 0, i => i
  | fuel + 1, i =>
    if i != 0 && !seps.contains (p.getD (i - 1) 0) then splitScan seps p fuel (i - 1) else i

/-- `ntpath.split`, `Lib/ntpath.py:224-237`. `splitroot(p)` (:231) gets the `str` or `bytes` that
`os.fspath` returned, so its own `os.fspath` (:178) returns it unchanged. -/
def splitNt (a : PathArg) : Py (PV × PV) := do
  let v ← fspath a
  let seps := bothseps (.val v)
  let (d, r, p) := splitrootN v.s
  let i := splitScan seps.s p p.length p.length
  let head := p.take i
  let tail := p.drop i
  return (⟨v.isb, d ++ r ++ rstrip seps.s.contains head⟩, ⟨v.isb, tail⟩)

/-- `ntpath.basename`, `Lib/ntpath.py:256-258`. -/
def basenameNt (a : PathArg) : Py PV := do
  let r ← splitNt a
  return r.2

/-- `ntpath.dirname`, `Lib/ntpath.py:263-265`. -/
def dirnameNt (a : PathArg) : Py PV := do
  let r ← splitNt a
  return r.1

/-! ### `normcase`, `abspath` and `ismount` -/

/-- The fallback `normcase`, `Lib/ntpath.py:69-77`. -/
def normcaseNt (a : PathArg) : Py PV := do
  let s ← fspath a
  if s.isb then
    let t ← fsdecodeV s
    let l ← UnicodeObj.unicodeLower (toBack t)
    let b ← fsencodeV ⟨false, l⟩
    return ⟨true, b⟩
  else
    let l ← UnicodeObj.unicodeLower (toBack s.s)
    return ⟨false, l⟩

/-- `normpath` of a `str` or `bytes`: the fallback at `Lib/ntpath.py:477-511`, whose `os.fspath`
returns it. -/
def normpathV (v : PV) : PV := ⟨v.isb, normpathN v.s⟩

/-- The fallback `abspath`, `Lib/ntpath.py:519-528`. -/
def abspathNt (o : NtOs) (a : PathArg) : Py PV := do
  let p ← fspath a
  let p ← if !(← isabsN (.val p)) then do
      let cwd : PV ← if p.isb then (do let b ← o.cwdb; pure ⟨true, b⟩)
        else (do let c ← getcwd o; pure ⟨false, c⟩)
      joinN (.val cwd) [.val p]
    else pure p
  return normpathV p

/-- `ntpath.ismount`, `Lib/ntpath.py:282-299`, with `_getvolumepathname = None` (`:278-281`). -/
def ismountNt (o : NtOs) (a : PathArg) : Py Bool := do
  let p ← fspath a
  let seps := bothseps (.val p)
  let p ← abspathNt o (.val p)
  let (drive, root, rest) := splitrootN p.s
  if !drive.isEmpty && seps.s.contains (drive.headD 0) then return rest.isEmpty
  if !root.isEmpty && rest.isEmpty then return true
  return false

/-! ### `isreserved` and `_isreservedname` -/

/-- `_reserved_chars`, `Lib/ntpath.py:302-305`. -/
def reservedChars : List Nat := List.range 32 ++ [34, 42, 58, 60, 62, 63, 124, 47, 92]

/-- `_reserved_names`, `Lib/ntpath.py:307-311`. -/
def reservedNames : List (List Nat) :=
  [asc "CON", asc "PRN", asc "AUX", asc "NUL", asc "CONIN$", asc "CONOUT$"] ++
  ([49, 50, 51, 52, 53, 54, 55, 56, 57, 0xb9, 0xb2, 0xb3].map fun c => asc "COM" ++ [c]) ++
  ([49, 50, 51, 52, 53, 54, 55, 56, 57, 0xb9, 0xb2, 0xb3].map fun c => asc "LPT" ++ [c])

/-- `_isreservedname`, `Lib/ntpath.py:320-333`. `name.partition('.')[0]` is the text before the
first dot, and `.upper()` is `str.upper`. -/
def isreservednameNt (name : List Nat) : Py Bool :=
  if name.getLast? == some 46 || name.getLast? == some 32 then
    .ok (!(name == [46] || name == [46, 46]))
  else if name.any reservedChars.contains then .ok true
  else do
    let u ← UnicodeObj.unicodeUpper (rstrip (· == 32) (name.takeWhile (· != 46)))
    return reservedNames.contains u

/-- `any(_isreservedname(name) for name in names)`: it stops at the first true. -/
def anyReserved : List (List Nat) → Py Bool
  | [] => .ok false
  | n :: r => do
    if ← isreservednameNt n then return true
    anyReserved r

/-- `ntpath.isreserved`, `Lib/ntpath.py:313-318`. `splitroot(path)` calls `os.fspath` (:178) on the
argument, and `os.fsdecode` of its `str` or `bytes` tail calls it again, which returns it; `altsep`
and `sep` are the module's `'/'` and `'\\'`. -/
def isreservedNt (a : PathArg) : Py Bool := do
  let p ← fspath a
  let (_, _, t) := splitrootN p.s
  let s ← fsdecodeV ⟨p.isb, t⟩
  anyReserved ((toBack s).splitOn 92).reverse

/-! ### `expanduser` -/

/-- The `while` of `expanduser`, `Lib/ntpath.py:359-360`. -/
def userScan (p : List Nat) (n : Nat) : (fuel i : Nat) → Nat
  | 0, i => i
  | fuel + 1, i =>
    if i < n && ![92, 47].contains (p.getD i 0) then userScan p n fuel (i + 1) else i

/-- `os.environ[key]` where the key was just found `in os.environ`: the `KeyError` if it is gone. -/
def environItem (o : NtOs) (k : List Nat) : Py (List Nat) := do
  match ← environGet o k with
  | some v => return v
  | none => .error (.keyError s!"'{natsStr k}'")

/-- `userhome`, `Lib/ntpath.py:362-368`: `none` is the `return path` of :365. -/
def userhomeNt (o : NtOs) : Py (Option PV) := do
  if (← environGet o (asc "USERPROFILE")).isSome then
    let h ← environItem o (asc "USERPROFILE")
    return some ⟨false, h⟩
  else if (← environGet o (asc "HOMEPATH")).isNone then return none
  else
    let drive := (← environGet o (asc "HOMEDRIVE")).getD []
    let hp ← environItem o (asc "HOMEPATH")
    let j ← joinN (.val ⟨false, drive⟩) [.val ⟨false, hp⟩]
    return some j

/-- The `~user` part, `Lib/ntpath.py:370-384`: `none` is the `return path` of :383. -/
def userGuessNt (o : NtOs) (path : PV) (i : Nat) (userhome : PV) : Py (Option PV) := do
  if i != 1 then
    let target ← fsdecodeV ⟨path.isb, (path.s.take i).drop 1⟩
    let current ← environGet o (asc "USERNAME")
    if some target != current then
      let b ← basenameNt (.val userhome)
      if current != some b.s then return none
      let d ← dirnameNt (.val userhome)
      let j ← joinN (.val d) [.val ⟨false, target⟩]
      return some j
    else return some userhome
  else return some userhome

/-- `ntpath.expanduser`, `Lib/ntpath.py:345-389`. -/
def expanduserNt (o : NtOs) (a : PathArg) : Py PV := do
  let path ← fspath a
  if path.s.head? != some 126 then return path
  let n := path.s.length
  let i := userScan path.s n n 1
  match ← userhomeNt o with
  | none => return path
  | some userhome =>
    match ← userGuessNt o path i userhome with
    | none => return path
    | some userhome =>
      let uh ← if path.isb then fsencodeV userhome else pure userhome.s
      return ⟨path.isb, uh ++ path.s.drop i⟩

/-! ### `expandvars` -/

/-- `\w` under `re.ASCII`, and `-`: the class `[-\w]` of `_varpattern`. -/
def isVarChar (c : Nat) : Bool :=
  (48 ≤ c && c ≤ 57) || (65 ≤ c && c ≤ 90) || (97 ≤ c && c ≤ 122) || c == 95 || c == 45

/-- The replacement for a match: `environ[name]`, or `m[0]` on the `KeyError`
(`Lib/ntpath.py:459-465`). -/
def varLook (look : List Nat → Py (Option (List Nat))) (name m0 : List Nat) : Py (List Nat) := do
  match ← look name with
  | some v => return v
  | none => return m0

/-- Group 1 of a match at `%` and what follows it: `%` if the next character is one, else
`[^%]*%?`, the text up to the next `%` and that `%` if there is one. -/
def pctParts (r : List Nat) : List Nat × List Nat :=
  if r.head? == some 37 then ([37], r.drop 1)
  else
    let q := r.takeWhile (· != 37)
    let after := r.drop q.length
    if after.head? == some 37 then (q ++ [37], after.drop 1) else (q, after)

/-- Group 2 of a match at `${` and what follows it: `\{[^}]*\}?`, given what follows the `$`. -/
def braceParts (r : List Nat) : List Nat × List Nat :=
  let r' := r.drop 1
  let q := r'.takeWhile (· != 125)
  let after := r'.drop q.length
  if after.head? == some 125 then (123 :: q ++ [125], after.drop 1) else (123 :: q, after)

/-- One step of `sub(repl, path)`, `Lib/ntpath.py:440-467`, at the head `c :: r` of what is left, with
`_varpattern` (`:405`), `'[^']*'?|%(%|[^%]*%?)|\$(\$|[-\w]+|\{[^}]*\}?)`: what goes to the output and
what is left after it. A match starts at `'`, `%` or `$` and is never empty, so any other character
is copied. The first alternative has no group, so `repl` returns `m[0]` (`:442-443`); a match at
`%` sets group 1 (`:445-450`) and one at `$` group 2 (`:451-457`). A `$` followed by none of `$`,
`[-\w]` and `{` does not match, and is copied. -/
def varTok (look : List Nat → Py (Option (List Nat))) (c : Nat) (r : List Nat) :
    Py (List Nat × List Nat) :=
  if c == 39 then
    let q := r.takeWhile (· != 39)
    let after := r.drop q.length
    if after.head? == some 39 then .ok (39 :: q ++ [39], after.drop 1)
    else .ok (39 :: q, after)
  else if c == 37 then
    let g := (pctParts r).1
    let rest := (pctParts r).2
    if g == [37] then .ok ([37], rest)
    else if g.getLast? != some 37 then .ok (37 :: g, rest)
    else (varLook look g.dropLast (37 :: g)).map fun rep => (rep, rest)
  else if c == 36 then
    if r.head? == some 36 then .ok ([36], r.drop 1)
    else if r.head?.map isVarChar == some true then
      let g := r.takeWhile isVarChar
      (varLook look g (36 :: g)).map fun rep => (rep, r.drop g.length)
    else if r.head? == some 123 then
      let g := (braceParts r).1
      let rest := (braceParts r).2
      if g.getLast? != some 125 then .ok (36 :: g, rest)
      else (varLook look ((g.drop 1).dropLast) (36 :: g)).map fun rep => (rep, rest)
    else .ok ([36], r)
  else .ok ([c], r)

/-- `sub(repl, path)`: the steps of `varTok` from the left, each replacement computed (and each
lookup made) before the rest is scanned. -/
def varScan (look : List Nat → Py (Option (List Nat))) : (fuel : Nat) → List Nat → Py (List Nat)
  | 0, _ => .error .modelFuel
  | _ + 1, [] => .ok []
  | fuel + 1, c :: r =>
    match varTok look c r with
    | .error e => .error e
    | .ok (rep, rest) =>
      match varScan look fuel rest with
      | .error e => .error e
      | .ok t => .ok (rep ++ t)

/-- The lookup of `repl`: `os.environ[name]` for a `str` (`:438`), and `os.environb[name]` for a
`bytes`, since `getattr(os, 'environb', None)` (`:426`) is not `None` on Linux. -/
def varLookup (o : NtOs) (isb : Bool) : List Nat → Py (Option (List Nat)) :=
  if isb then fun n => .ok (envData o n) else environGet o

/-- `ntpath.expandvars`, `Lib/ntpath.py:409-467`. Compiling the pattern cannot fail, and the
module-level cache of the compiled `sub` does not change a result. -/
def expandvarsNt (o : NtOs) (a : PathArg) : Py PV := do
  let path ← fspath a
  if !path.s.contains 36 && !path.s.contains 37 then return path
  let r ← varScan (varLookup o path.isb) (path.s.length + 1) path.s
  return ⟨path.isb, r⟩

/-! ### `relpath` -/

/-- `PyBytes_Repr` with smart quotes, `Objects/bytesobject.c`. -/
def bytesReprNt (b : List Nat) : List Nat :=
  let q : Nat := if b.contains 39 && !b.contains 34 then 34 else 39
  let hex (n : Nat) : Nat := if n < 10 then 48 + n else 87 + n
  let one (c : Nat) : List Nat :=
    if c == q || c == 92 then [92, c]
    else if c == 9 then [92, 116]
    else if c == 10 then [92, 110]
    else if c == 13 then [92, 114]
    else if c < 32 || c ≥ 127 then [92, 120, hex (c / 16), hex (c % 16)]
    else [c]
  98 :: q :: b.flatMap one ++ [q]

/-- `%r` of a `str` or `bytes`. -/
def reprPV (v : PV) : List Nat := if v.isb then bytesReprNt v.s else UnicodeObj.unicodeRepr v.s

/-- `x.split(sep)` with `sep` of kind `isb`: a `TypeError` for the other kind. -/
def splitSep (isb : Bool) (v : PV) : Py (List (List Nat)) :=
  if v.isb != isb then .error (.typeError "~split() argument of the other kind")
  else .ok (v.s.splitOn 92)

/-- `start_rest.split(sep)` (or `path_rest`) of `Lib/ntpath.py:789-794`, `[]` for an empty rest, with
`sep` of the kind `isb` of `path`. -/
def relParts (isb kb : Bool) (r : List Nat) : Py (List (List Nat)) :=
  if r.isEmpty then pure [] else splitSep isb ⟨kb, r⟩

/-- The `for` of `relpath`, `Lib/ntpath.py:795-799`: how many leading components agree under
`normcase`. -/
def relCount (ka kb : Bool) : List (List Nat) → List (List Nat) → Nat → Py Nat
  | e1 :: r1, e2 :: r2, i => do
    let n1 ← normcaseNt (.val ⟨ka, e1⟩)
    let n2 ← normcaseNt (.val ⟨kb, e2⟩)
    if n1 != n2 then return i
    relCount ka kb r1 r2 (i + 1)
  | _, _, i => .ok i

/-- The exceptions `relpath` catches, `Lib/ntpath.py:805`: `TypeError`, `ValueError` (with its
subclasses `UnicodeError`, `UnicodeEncodeError`, `UnicodeDecodeError`), `AttributeError`,
`BytesWarning` and `DeprecationWarning`. -/
def relCaught : PyExc → Bool
  | .typeError _ | .valueError _ => true
  | .named c _ => [ "AttributeError", "BytesWarning", "DeprecationWarning", "UnicodeError",
      "UnicodeEncodeError", "UnicodeDecodeError", "UnicodeTranslateError"].contains c
  | _ => false

/-- The `try` body of `relpath`, `Lib/ntpath.py:784-804`. -/
def relBody (o : NtOs) (isb : Bool) (path start : PV) : Py PV := do
  let sa ← abspathNt o (.val start)
  let pa ← abspathNt o (.val path)
  let (sd, _, sr) := splitrootN sa.s
  let (pd, _, pr) := splitrootN pa.s
  let n1 ← normcaseNt (.val ⟨sa.isb, sd⟩)
  let n2 ← normcaseNt (.val ⟨pa.isb, pd⟩)
  if n1 != n2 then
    .error (.valueError s!"path is on mount {natsStr (reprPV ⟨pa.isb, pd⟩)}, start on mount {natsStr (reprPV ⟨sa.isb, sd⟩)}")
  else
  let sl ← relParts isb sa.isb sr
  let pl ← relParts isb pa.isb pr
  let i ← relCount sa.isb pa.isb sl pl 0
  let rel := List.replicate (sl.length - i) [46, 46] ++ pl.drop i
  if rel.isEmpty then return ⟨isb, [46]⟩
  return ⟨isb, List.intercalate [92] rel⟩

/-- `ntpath.relpath`, `Lib/ntpath.py:763-807`. `start` is `none` when not given (or `None`). -/
def relpathNt (o : NtOs) (a : PathArg) (start : Option PathArg) : Py PV := do
  let path ← fspath a
  if path.s.isEmpty then .error (.valueError "no path specified")
  else
  let isb := path.isb
  let start ← match start with
    | none => pure ⟨isb, [46]⟩
    | some s => fspath s
  match relBody o isb path start with
  | .ok v => .ok v
  | .error e =>
    if relCaught e then do
      argCheck "relpath" [.val path, .val start]
      .error e
    else .error e

/-! ### `commonpath` -/

/-- An iterable: what it yields, then how it ends (`none` for `StopIteration`, or the exception
`iter()` or `next()` raised). Something that is not iterable yields nothing and ends with its
`TypeError`. -/
structure PIter where
  items : List PathArg
  stop : Option PyExc
  deriving Inhabited

/-- `tuple(map(os.fspath, paths))`, `Lib/ntpath.py:822`: each item is converted as it is read. -/
def fspathAll : List PathArg → Option PyExc → Py (List PV)
  | [], none => .ok []
  | [], some e => .error e
  | a :: r, s => do
    let v ← fspath a
    let t ← fspathAll r s
    return v :: t

/-- `x.lower()`: ASCII for `bytes` (`_Py_bytes_lower`), `str.lower` for `str`. -/
def lowerPV (v : PV) : Py (List Nat) :=
  if v.isb then .ok (v.s.map UnicodeObj.pyToLower) else UnicodeObj.unicodeLower v.s

/-- `<` of two `str` or two `bytes`: code points in order, a prefix first. -/
def seqLt : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: x, b :: y => if a == b then seqLt x y else decide (a < b)

/-- `<` of two lists of strings, `list_richcompare`: the first unequal items decide, else the
lengths. -/
def listLt : List (List Nat) → List (List Nat) → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: x, b :: y => if a == b then listLt x y else seqLt a b

/-- `min(xs)`: the first item, replaced by each later one that is `<` it. -/
def minL : List (List (List Nat)) → List (List Nat)
  | [] => []
  | x :: r => r.foldl (fun m y => if listLt y m then y else m) x

/-- `max(xs)`: the first item, replaced by each later one that is `>` it. -/
def maxL : List (List (List Nat)) → List (List Nat)
  | [] => []
  | x :: r => r.foldl (fun m y => if listLt m y then y else m) x

/-- The `for` of `commonpath`, `Lib/ntpath.py:858-861`: the first `i` with `s1[i] != s2[i]`. -/
def cutLoop (s2 : List (List Nat)) : List (List Nat) → Nat → Py (Option Nat)
  | [], _ => .ok none
  | c :: r, i =>
    match s2[i]? with
    | none => .error (.indexError "list index out of range")
    | some d => if c != d then .ok (some i) else cutLoop s2 r (i + 1)

/-- `[c for c in s if c and c != curdir]`. -/
def dropDots (s : List (List Nat)) : List (List Nat) := s.filter fun c => !c.isEmpty && c != [46]

/-- One item of `drivesplits`, `Lib/ntpath.py:836`: `splitroot(p.replace(altsep, sep).lower())`, with
`altsep` and `sep` of the kind `isb` of the first path, so a path of the other kind raises
`TypeError` in `replace`. -/
def lowerSplit (isb : Bool) (p : PV) : Py (List Nat × List Nat × List Nat) :=
  if p.isb != isb then .error (.typeError "~replace() argument of the other kind")
  else (lowerPV ⟨isb, toBack p.s⟩).map splitrootN

/-- The `try` body of `commonpath`, `Lib/ntpath.py:836-865`. -/
def commonBody (paths : List PV) (p0 : PV) : Py PV := do
  let isb := p0.isb
  let ds ← paths.mapM (lowerSplit isb)
  let splitPaths := ds.map fun x => x.2.2.splitOn 92
  -- `len({d for d, r, p in drivesplits}) != 1` of a non-empty list: some drive is not the first
  if !ds.all (fun x => x.1 == (ds.headD default).1) then
    .error (.valueError "Paths don't have the same drive")
  else
  let (drive, root, path) := splitrootN (toBack p0.s)
  if !ds.all (fun x => x.2.1 == (ds.headD default).2.1) then
    if !drive.isEmpty then .error (.valueError "Can't mix absolute and relative paths")
    else .error (.valueError "Can't mix rooted and not-rooted paths")
  else
  let common := dropDots (path.splitOn 92)
  let splitPaths := splitPaths.map dropDots
  let s1 := minL splitPaths
  let s2 := maxL splitPaths
  let common ← match ← cutLoop s2 s1 0 with
    | some i => pure (common.take i)
    | none => pure (common.take s1.length)
  return ⟨isb, drive ++ root ++ List.intercalate [92] common⟩

/-- The `except (TypeError, AttributeError)` of `commonpath`, `Lib/ntpath.py:866-868`. -/
def commonCatch (paths : List PV) (e : PyExc) : Py PV :=
  match e with
  | .typeError _ | .named "AttributeError" _ => do
    argCheck "commonpath" (paths.map .val)
    .error e
  | _ => .error e

/-- `ntpath.commonpath`, `Lib/ntpath.py:820-868`. -/
def commonpathNt (it : PIter) : Py PV := do
  let paths ← fspathAll it.items it.stop
  match paths with
  | [] => .error (.valueError "commonpath() arg is an empty iterable")
  | p0 :: _ =>
    match commonBody paths p0 with
    | .ok v => .ok v
    | .error e => commonCatch paths e

end PyLean.TextLibs.Path

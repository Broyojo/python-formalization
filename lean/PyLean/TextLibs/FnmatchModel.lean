import PyLean.TextLibs.PathPxModel

/-!
Model of `Lib/fnmatch.py`, CPython 3.15.2, as it runs on Linux (`os.path is posixpath`, so
`os.path.normcase` is `posixpath.normcase`, `normcaseP`).

A `str` is the list of its code points. `translate` and its helpers `_translate` and
`_join_translated_parts` are mirrored line by line (indices, `str.find`, slices, the chunk list
mutated in place). `re.compile` is a callback `cp` of its exact argument (a `str` or `bytes`, `PV`),
and the bound method `.match` of what it returns is a callback `mt`, which can raise and whose
result counts only as matched (a `Match`, always true) or not (`None`).

Scope limits, stated:
* `functools.lru_cache` (`_compile_pattern`, `Lib/fnmatch.py:42`, and `_re_escape`, `:106`) only
  returns the result of an earlier call with an equal argument of the same type; `re.compile` and
  `re.escape` are functions of their argument, so the cache is not observable. The cache hashes the
  argument first: `hashable = false` is an object whose `__hash__` raises the `TypeError` of an
  unhashable type.
* The pattern of `translate` is a `str`, a `bytes`, or an object without `__len__`. Other sequences
  (a tuple of strings, say) are duck-typed by `_translate` and are out of scope.
* `re.compile`, the `.match` of what it returns, and `os.path.normcase` on another platform are
  callbacks; `posixpath.normcase` is `normcaseP` (reviewed).
-/

namespace PyLean.TextLibs.Fnmatch

open PyLean
open PyLean.TextLibs.Path (PV PathArg normcaseP fspath)

/-- A `str`: its code points. -/
abbrev S := List Nat

/-! ### Helpers for `str` operations -/

/-- `s[a:b]` for `0 ≤ a`, `0 ≤ b` (a list slice, also for the list of parts). -/
def lslice {α : Type} (s : List α) (a b : Nat) : List α := (s.drop a).take (b - a)

/-- The offset of the first `x` in `s`. -/
def firstIdx (x : Nat) : S → Option Nat
  | [] => none
  | c :: r => if c = x then some 0 else (firstIdx x r).map (· + 1)

/-- `s.find(x, k, j)` for a one-character `x` and `0 ≤ k`, `0 ≤ j`: the lowest index in `[k, j)`
holding `x`, or `-1`. -/
def strFind (s : S) (x k j : Nat) : Int :=
  match firstIdx x (lslice s k j) with
  | some d => (k + d : Nat)
  | none => -1

/-- `s.replace(a, b)` for a one-character `a`. -/
def replace1 (s : S) (a : Nat) (b : S) : S := s.flatMap fun c => if c = a then b else [c]

/-- `_special_chars_map`, `Lib/re/__init__.py:305`: `()[]{}?*+-|^$\.&~#`, space, `\t\n\r\v\f`. -/
def specialChars : S :=
  [40, 41, 91, 93, 123, 125, 63, 42, 43, 45, 124, 94, 36, 92, 46, 38, 126, 35, 32, 9, 10, 13, 11, 12]

/-- `_re_escape(c)` (`Lib/fnmatch.py:106`) for a one-character `str` `c`: `re.escape(c)`,
`Lib/re/__init__.py:307-315`, `str` branch, `pattern.translate(_special_chars_map)`. -/
def reEscape1 (c : Nat) : S := if specialChars.contains c then [92, c] else [c]

/-- `_re_setops_sub(r'\\\1', stuff)`, `Lib/fnmatch.py:105`, `:174`: `re.compile(r'([&~|])').sub`,
a backslash before each `&`, `~` and `|`. -/
def setopsSub (s : S) : S :=
  s.flatMap fun c => if c = 38 ∨ c = 126 ∨ c = 124 then [92, c] else [c]

/-- `s.replace('\\', r'\\').replace('-', r'\-')`, `Lib/fnmatch.py:163`. -/
def escChunk (s : S) : S := replace1 (replace1 s 92 [92, 92]) 45 [92, 45]

/-- `s[-1]` of a `str`. -/
def lastChar (s : S) : Py Nat :=
  match s.getLast? with
  | some c => .ok c
  | none => .error (.indexError "string index out of range")

/-- `s[0]` of a `str`. -/
def firstChar (s : S) : Py Nat :=
  match s.head? with
  | some c => .ok c
  | none => .error (.indexError "string index out of range")

/-! ### `_translate`, `Lib/fnmatch.py:109-183` -/

/-- `while j < n and pat[j] != ']': j = j+1`, `Lib/fnmatch.py:133-134`, with fuel. -/
def scanClose (pat : S) : Nat → Nat → Py Nat
  | 0, _ => .error .modelFuel
  | f + 1, j => if j < pat.length ∧ pat.getD j 0 ≠ 93 then scanClose pat f (j + 1) else .ok j

/-- `while True: k = pat.find('-', k, j) ...`, `Lib/fnmatch.py:144-150`, with fuel: the state is
`(i, k, chunks)`; returns the final `(i, chunks)`. -/
def chunkLoop (pat : S) (j : Nat) : Nat → Nat → Nat → List S → Py (Nat × List S)
  | 0, _, _, _ => .error .modelFuel
  | f + 1, i, k, chunks =>
    let k' := strFind pat 45 k j
    if k' < 0 then .ok (i, chunks)
    else chunkLoop pat j f (k'.toNat + 1) (k'.toNat + 3) (chunks ++ [lslice pat i k'.toNat])

/-- `for k in range(len(chunks)-1, 0, -1): ...`, `Lib/fnmatch.py:157-160`. `mergeLoop k cs` runs the
iterations `k, k-1, ..., 1` (Python's `k` is the argument); `chunks[k-1]` and `chunks[k]` are in
range (`getD`), but either may be an empty `str`, whose `[-1]` or `[0]` raises. -/
def mergeLoop : Nat → List S → Py (List S)
  | 0, cs => .ok cs
  | k + 1, cs => do
    let a := cs.getD k []
    let b := cs.getD (k + 1) []
    let al ← lastChar a
    let bh ← firstChar b
    let cs := if al > bh then (cs.set k (a.dropLast ++ b.drop 1)).eraseIdx (k + 1) else cs
    mergeLoop k cs

/-- `chunk = pat[i:j]; if chunk: chunks.append(chunk) else: chunks[-1] += '-'`,
`Lib/fnmatch.py:151-155`. -/
def lastChunk (chunks : List S) (chunk : S) : Py (List S) :=
  if chunk ≠ [] then .ok (chunks ++ [chunk])
  else match chunks.getLast? with
    | some l => .ok (chunks.dropLast ++ [l ++ [45]])
    | none => .error (.indexError "list index out of range")

/-- The `stuff` of a bracket with `'-'` in it, `Lib/fnmatch.py:142-164`: `i` is the index after
`[`, `j` that of the closing `]`. -/
def hyphenStuff (pat : S) (i j : Nat) : Py S := do
  let n := pat.length
  let chunks : List S := []
  let k := if pat.getD i 0 = 33 then i + 2 else i + 1
  let (i, chunks) ← chunkLoop pat j (n + 1) i k chunks
  let chunks ← lastChunk chunks (lslice pat i j)
  let chunks ← mergeLoop (chunks.length - 1) chunks
  return ([45] : S).intercalate (chunks.map escChunk)

/-- `(?!)` -/
def neverRe : S := [40, 63, 33, 41]

/-- The part a closed bracket adds, from its `stuff`, `Lib/fnmatch.py:166-179`. -/
def stuffPart (stuff : S) : S :=
  if stuff = [] then neverRe
  else if stuff = [33] then [46]
  else
    let stuff := setopsSub stuff
    let stuff := if stuff.head? = some 33 then 94 :: stuff.tail
      else if stuff.head? = some 94 ∨ stuff.head? = some 91 then 92 :: stuff
      else stuff
    91 :: stuff ++ [93]

/-- The `elif c == '[':` branch, `Lib/fnmatch.py:127-179`, `i` the index after `[`: the new `i` and
the part it adds. -/
def bracket (pat : S) (i : Nat) : Py (Nat × S) := do
  let n := pat.length
  let j := i
  let j := if j < n ∧ pat.getD j 0 = 33 then j + 1 else j
  let j := if j < n ∧ pat.getD j 0 = 93 then j + 1 else j
  let j ← scanClose pat (n + 1) j
  if j ≥ n then return (i, [92, 91])
  let stuff := lslice pat i j
  let stuff ← if ¬ stuff.contains 45 then pure (replace1 stuff 92 [92, 92]) else hyphenStuff pat i j
  return (j + 1, stuffPart stuff)

/-- `while i < n and pat[i] == '*': i += 1`, `Lib/fnmatch.py:123-124`, with fuel. -/
def skipStars (pat : S) : Nat → Nat → Py Nat
  | 0, _ => .error .modelFuel
  | f + 1, i => if i < pat.length ∧ pat.getD i 0 = 42 then skipStars pat f (i + 1) else .ok i

/-- The `while i < n:` loop of `_translate`, `Lib/fnmatch.py:115-182`, with fuel, and the
`assert i == n` after it. State `(i, res, star_indices)`. -/
def tLoop (pat star qm : S) : Nat → Nat → List S → List Nat → Py (List S × List Nat)
  | 0, _, _, _ => .error .modelFuel
  | f + 1, i, res, si =>
    if i < pat.length then
      let c := pat.getD i 0
      let i := i + 1
      if c = 42 then do
        let si := si ++ [res.length]
        let res := res ++ [star]
        let i ← skipStars pat (pat.length + 1) i
        tLoop pat star qm f i res si
      else if c = 63 then tLoop pat star qm f i (res ++ [qm]) si
      else if c = 91 then do
        let (i, part) ← bracket pat i
        tLoop pat star qm f i (res ++ [part]) si
      else tLoop pat star qm f i (res ++ [reEscape1 c]) si
    else if i = pat.length then .ok (res, si)
    else .error (.assertionError "")

/-- `_translate(pat, star, question_mark)` for a `str` `pat`, `Lib/fnmatch.py:109-183`. -/
def translateParts (pat star qm : S) : Py (List S × List Nat) :=
  tLoop pat star qm (pat.length + 1) 0 [] []

/-! ### `_join_translated_parts`, `Lib/fnmatch.py:186-209` -/

/-- `(?s:` -/
def reOpen : S := [40, 63, 115, 58]
/-- `)\z` -/
def reClose : S := [41, 92, 122]
/-- `(?>.*?` -/
def atomOpen : S := [40, 63, 62, 46, 42, 63]
/-- `.*` -/
def dotStar : S := [46, 42]

/-- `_join_translated_parts(parts, star_indices)` for natural-number indices. -/
def joinParts (parts : List S) (si : List Nat) : S :=
  match si with
  | [] => reOpen ++ parts.flatten ++ reClose
  | j :: rest =>
    let buffer := parts.take j
    let i := j + 1
    let (buffer, i) := rest.foldl
      (fun (st : List S × Nat) j => (st.1 ++ [atomOpen] ++ lslice parts st.2 j ++ [[41]], j + 1))
      (buffer, i)
    let buffer := buffer ++ [dotStar] ++ parts.drop i
    reOpen ++ buffer.flatten ++ reClose

/-! ### `translate`, `Lib/fnmatch.py:95-102` -/

/-- `translate(pat)` for a `str`: `_translate(pat, '*', '.')` then `_join_translated_parts`. -/
def translateStr (pat : S) : Py S := do
  let (parts, si) ← translateParts pat [42] [46]
  return joinParts parts si

/-- A pattern argument: a `str`, a `bytes` (its byte values), or another object (its class name,
and whether `hash()` succeeds on it); no `__len__` (scope). -/
inductive PatObj where
  | str (s : S)
  | bytes (b : S)
  | other (cls : String) (hashable : Bool)
  deriving Repr, DecidableEq, Inhabited

/-- `translate(pat)`. A `bytes` runs the same loop: an item of a `bytes` is an `int`, equal to none
of `'*'`, `'?'`, `'['`, so the first one reaches `_re_escape(c)` (`:181`), and `re.escape(int)` runs
`str(pattern, 'latin1')` (`Lib/re/__init__.py:314`), a `TypeError`; an empty `bytes` skips the loop
and joins no parts. An object without `__len__` fails at `len(pat)` (`:114`). -/
def translate : PatObj → Py S
  | .str s => translateStr s
  | .bytes b =>
    if b = [] then .ok (joinParts [] [])
    else .error (.typeError "decoding to str: need a bytes-like object, int found")
  | .other cls _ => .error (.typeError s!"object of type '{cls}' has no len()")

/-! ### `_compile_pattern`, `fnmatchcase`, `fnmatch`, `filter`, `filterfalse` -/

/-- `bytes(res_str, 'ISO-8859-1')`: the code points, or `UnicodeEncodeError` past U+00FF. -/
def latin1Encode (s : S) : Py S :=
  match s.find? (· > 255) with
  | none => .ok s
  | some _ => .error (.named "UnicodeEncodeError" "~'latin-1' codec can't encode character")

/-- `_compile_pattern(pat)`, `Lib/fnmatch.py:42-50`: the `lru_cache` wrapper hashes `pat` first;
then a `bytes` is decoded with ISO-8859-1 (each byte its code point), translated and encoded back,
and `re.compile` (`cp`) gets the result; its `.match` is the value. -/
def compilePattern {M : Type} (cp : PV → Py M) : PatObj → Py M
  | .other cls false => .error (.typeError s!"unhashable type: '{cls}'")
  | .bytes b => do
    let resStr ← translateStr b
    let res ← latin1Encode resStr
    cp ⟨true, res⟩
  | p => do
    let res ← translate p
    cp ⟨false, res⟩

/-- `fnmatchcase(name, pat)`, `Lib/fnmatch.py:85-92`: `match(name) is not None`. -/
def fnmatchcase {M N : Type} (cp : PV → Py M) (mt : M → N → Py Bool) (name : N) (pat : PatObj) :
    Py Bool := do
  let m ← compilePattern cp pat
  mt m name

/-- A `str` or `bytes` as a pattern. -/
def patOf (v : PV) : PatObj := if v.isb then .bytes v.s else .str v.s

/-- `fnmatch(name, pat)`, `Lib/fnmatch.py:22-39`, with `os.path.normcase` as `nc`. -/
def fnmatchG {M : Type} (nc : PathArg → Py PV) (cp : PV → Py M) (mt : M → PathArg → Py Bool)
    (name pat : PathArg) : Py Bool := do
  let name ← nc name
  let pat ← nc pat
  fnmatchcase cp mt (.val name) (patOf pat)

/-- `fnmatch` on Linux: `os.path.normcase` is `posixpath.normcase`. -/
def fnmatch {M : Type} (cp : PV → Py M) (mt : M → PathArg → Py Bool) (name pat : PathArg) :
    Py Bool :=
  fnmatchG normcaseP cp mt name pat

/-- The `names` argument: an iterable whose iterator yields `xs` and then stops (`stop = none`) or
raises, or a non-iterable object (its class). -/
inductive Names where
  | iter (xs : List PathArg) (stop : Option PyExc)
  | notIter (cls : String)
  deriving Inhabited

/-- `for name in names: if test(name) == keep: result.append(name)`, then the end of iteration. -/
def keepLoop (test : PathArg → Py Bool) (keep : Bool) (stop : Option PyExc) :
    List PathArg → List PathArg → Py (List PathArg)
  | [], acc => match stop with
    | none => .ok acc
    | some e => .error e
  | x :: xs, acc => do
    let t ← test x
    keepLoop test keep stop xs (if t = keep then acc ++ [x] else acc)

/-- `iter(names)`. -/
def iterNames (names : Names) : Py (List PathArg × Option PyExc) :=
  match names with
  | .iter xs stop => .ok (xs, stop)
  | .notIter cls => .error (.typeError s!"'{cls}' object is not iterable")

/-- `filter(names, pat)`, `Lib/fnmatch.py:53-67`; `posix` is `os.path is posixpath`, `nc` is
`os.path.normcase`. -/
def filterG {M : Type} (posix : Bool) (nc : PathArg → Py PV) (cp : PV → Py M)
    (mt : M → PathArg → Py Bool) (names : Names) (pat : PathArg) : Py (List PathArg) := do
  let result : List PathArg := []
  let pat ← nc pat
  let m ← compilePattern cp (patOf pat)
  let (xs, stop) ← iterNames names
  if posix then
    keepLoop (fun name => mt m name) true stop xs result
  else
    keepLoop (fun name => do let v ← nc name; mt m (.val v)) true stop xs result

/-- `filterfalse(names, pat)`, `Lib/fnmatch.py:70-82`: on posix,
`list(itertools.filterfalse(match, names))` (`iter(names)` when `filterfalse` is built, then
`match(name)`'s truth, a `Match` true and `None` false); else the loop with `is None`. -/
def filterfalseG {M : Type} (posix : Bool) (nc : PathArg → Py PV) (cp : PV → Py M)
    (mt : M → PathArg → Py Bool) (names : Names) (pat : PathArg) : Py (List PathArg) := do
  let pat ← nc pat
  let m ← compilePattern cp (patOf pat)
  if posix then
    let (xs, stop) ← iterNames names
    keepLoop (fun name => mt m name) false stop xs []
  else
    let (xs, stop) ← iterNames names
    keepLoop (fun name => do let v ← nc name; mt m (.val v)) false stop xs []

/-- `filter` on Linux. -/
def filter {M : Type} (cp : PV → Py M) (mt : M → PathArg → Py Bool) (names : Names)
    (pat : PathArg) : Py (List PathArg) :=
  filterG true normcaseP cp mt names pat

/-- `filterfalse` on Linux. -/
def filterfalse {M : Type} (cp : PV → Py M) (mt : M → PathArg → Py Bool) (names : Names)
    (pat : PathArg) : Py (List PathArg) :=
  filterfalseG true normcaseP cp mt names pat

end PyLean.TextLibs.Fnmatch

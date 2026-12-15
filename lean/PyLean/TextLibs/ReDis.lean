import PyLean.TextLibs.ReCompilerTop
import PyLean.UnicodeObj.Repr

/-!
`dis(code)`, `Lib/re/_compiler.py:608-754`, CPython 3.15.2: the disassembler `compile` runs under
`re.DEBUG`. Its result is what it writes to `sys.stdout`, so the model returns the exact text written
(code points), together with the exception that ended it, if any; text written before an exception
is kept, a partly written line included.

The mutable state is the closure's: the `labels` set (a list here; only `in` is used), the `nonlocal
level`, and the output. `print_` and `print_2` read `start`, `level`, `labels` and `offset_width`
when they are called. `print(*args)` (`builtin_print_impl`, `Python/bltinmodule.c:2360-2385`)
writes the separator before converting the next argument, so an `int` of more than 4300 digits
leaves the line written up to that point.

Scope (type invariants and platform):
* `code` is a list of `int`s (`_code` returns one). Words are used by value: `_code` also puts the
  `_NamedIntConstant` opcodes into the list, but only at opcode positions, `AT`/`CATEGORY` arguments
  and `MAXREPEAT` maxima, which `dis` looks up or prints as the same text.
* `sys.byteorder` is `'little'` (BIGCHARSET's `to_bytes`), `_sre.CODESIZE` is 4 (`CODESIZE`),
  `sys.stdout` is a text stream whose `write` succeeds, and `sys.get_int_max_str_digits()` is the
  default 4300; asserts are on (no `-O`).
* Loops run on fuel; `PyExc.modelFuel` is never a Python outcome (`dis` can loop for ever on a
  negative skip, or print `range(arg)` lines for a huge `BIGCHARSET` count).
-/

namespace PyLean.TextLibs.Re.Compiler

open PyLean PyLean.TextLibs.Re

/-- Text as code points. -/
abbrev Txt := List Nat

/-- A Lean string literal as code points. -/
def txt (s : String) : Txt := s.toList.map Char.toNat

/-! ### What `dis` calls -/

/-- `_MAX_STR_DIGITS_ERROR_FMT_TO_STR`, `Objects/longobject.c:33`, with the default limit 4300. -/
def disStrLimitMsg : String :=
  "Exceeds the limit (4300 digits) for integer string conversion; use sys.set_int_max_str_digits() to increase the limit"

/-- The decimal digits of an int, with its sign. -/
def decDigits (n : Int) : Txt := (if n < 0 then [45] else []) ++ (Nat.toDigits 10 n.natAbs).map Char.toNat

/-- `str(n)`, `repr(n)` and `'%d' % n` on an int: `long_to_decimal_string_internal` refuses more
than 4300 digits, the sign not counted (`Objects/longobject.c:2120-2135`, `:2207-2216`; the quick
pre-check at `:2125-2135` only fires on values that also fail the exact check). -/
def intStr (n : Int) : Py Txt :=
  if (Nat.toDigits 10 n.natAbs).length > 4300 then .error (.valueError disStrLimitMsg) else .ok (decDigits n)

/-- `'%*d' % (w, n)`: the digits right-aligned in `w` columns with spaces. -/
def padL (w : Nat) (t : Txt) : Txt := List.replicate (w - t.length) 32 ++ t

/-- `n` spaces (`' ' * n`, and `'  ' * k` is `2*k` spaces; a negative count gives `''`). -/
def spaces (n : Int) : Txt := List.replicate n.toNat 32

/-- `l[i]` on a list (`list_subscript`, `Objects/listobject.c:3712-3723`, and `list_item`, `:696-701`):
an index that does not fit a `Py_ssize_t` is `IndexError` (`PyNumber_AsSsize_t(item,
PyExc_IndexError)`, `Objects/abstract.c:1508`), a negative one counts from the end, and one outside
the list is `IndexError('list index out of range')`. -/
def pyIndex {α : Type} (l : List α) (i : Int) : Py α :=
  if i < -(2 ^ 63) ∨ 2 ^ 63 ≤ i then .error (.indexError "cannot fit 'int' into an index-sized integer")
  else
    let j := if i < 0 then i + l.length else i
    if j < 0 then .error (.indexError "list index out of range")
    else match l[j.toNat]? with
      | some x => .ok x
      | none => .error (.indexError "list index out of range")

/-- `_PyEval_SliceIndex`, `Python/ceval.c:2949-2979`: a slice bound is clamped to the `Py_ssize_t`
range. -/
def clampSsize (x : Int) : Int := if x < -(2 ^ 63) then -(2 ^ 63) else if 2 ^ 63 - 1 < x then 2 ^ 63 - 1 else x

/-- `PySlice_AdjustIndices` with step 1, `Objects/sliceobject.c:265-300`. -/
def adjustIdx (n : Nat) (x : Int) : Nat :=
  if x < 0 then (if x + n < 0 then 0 else (x + n).toNat)
  else if n ≤ x then n else x.toNat

/-- `l[a:b]` on a list: `_PyList_BinarySlice`, `Objects/listobject.c:741-762` (`BINARY_SLICE`,
`Python/bytecodes.c:1079-1106`); an empty list unless `a < b` once adjusted. -/
def pySlice {α : Type} (l : List α) (a b : Int) : List α :=
  let a := adjustIdx l.length (clampSsize a)
  let b := adjustIdx l.length (clampSsize b)
  if a < b then (l.drop a).take (b - a) else []

/-- The `UNPACK_SEQUENCE` errors, `Python/ceval.c:2385-2425`. -/
def unpackErr (n k : Nat) : PyExc :=
  if k < n then .valueError s!"not enough values to unpack (expected {n}, got {k})"
  else .valueError s!"too many values to unpack (expected {n}, got {k})"

def unpack2 : List Int → Py (Int × Int)
  | [a, b] => .ok (a, b)
  | l => .error (unpackErr 2 l.length)

def unpack3 : List Int → Py (Int × Int × Int)
  | [a, b, c] => .ok (a, b, c)
  | l => .error (unpackErr 3 l.length)

def unpack4 : List Int → Py (Int × Int × Int × Int)
  | [a, b, c, d] => .ok (a, b, c, d)
  | l => .error (unpackErr 4 l.length)

/-- `chr(a)`: `builtin_chr`, `Python/bltinmodule.c:790-811` (an overflowing value becomes `INT_MIN` or
`INT_MAX`), then `PyUnicode_FromOrdinal`, `Objects/unicodeobject.c:3436-3445`. -/
def pyChr (a : Int) : Py Nat :=
  if 0 ≤ a ∧ a ≤ 0x10FFFF then .ok a.toNat else .error (.valueError "chr() arg not in range(0x110000)")

/-- `x.to_bytes(4, 'little')`: `int_to_bytes_impl`, `Objects/longobject.c:6395-6425`, and
`_PyLong_AsByteArray`, `:1125-1131` (a negative value, unsigned) and `:1248-1250` (too wide). -/
def toBytes4 (x : Int) : Py (List Nat) :=
  if x < 0 then .error (.overflowError "can't convert negative int to unsigned")
  else if 2 ^ 32 ≤ x then .error (.overflowError "int too big to convert")
  else let n := x.toNat; .ok [n % 256, n / 256 % 256, n / 65536 % 256, n / 16777216 % 256]

/-- `bin(x)`: `builtin_bin`, `Python/bltinmodule.c:507`: the sign, `0b`, the binary digits of `|x|`. -/
def binStr (x : Int) : Txt :=
  (if x < 0 then [45] else []) ++ txt "0b" ++ (Nat.toDigits 2 x.natAbs).map Char.toNat

/-- `'%#02x' % x`: `fmtX` at width 2, which never pads (`-`, `0x` and a digit are already 3). -/
def hex2 (x : Int) : Txt := txt (fmtX 2 x)

/-- `repr` of a `str`. -/
def strRepr (s : Txt) : Txt := PyLean.UnicodeObj.unicodeRepr s

/-- `OPCODES`, `Lib/re/_constants.py:78-127` (the two parser-only names deleted). `str()` of a
`_NamedIntConstant` is its `__repr__`, the name (`:59-68`). -/
def opNames : List String :=
  ["FAILURE", "SUCCESS", "ANY", "ANY_ALL", "ASSERT", "ASSERT_NOT", "AT", "BRANCH", "CATEGORY",
   "CHARSET", "BIGCHARSET", "GROUPREF", "GROUPREF_EXISTS", "IN", "INFO", "JUMP", "LITERAL", "MARK",
   "MAX_UNTIL", "MIN_UNTIL", "NOT_LITERAL", "NEGATE", "RANGE", "REPEAT", "REPEAT_ONE", "SUBPATTERN",
   "MIN_REPEAT_ONE", "ATOMIC_GROUP", "POSSESSIVE_REPEAT", "POSSESSIVE_REPEAT_ONE", "GROUPREF_IGNORE",
   "IN_IGNORE", "LITERAL_IGNORE", "NOT_LITERAL_IGNORE", "GROUPREF_LOC_IGNORE", "IN_LOC_IGNORE",
   "LITERAL_LOC_IGNORE", "NOT_LITERAL_LOC_IGNORE", "GROUPREF_UNI_IGNORE", "IN_UNI_IGNORE",
   "LITERAL_UNI_IGNORE", "NOT_LITERAL_UNI_IGNORE", "RANGE_UNI_IGNORE"]

/-- `ATCODES`, `Lib/re/_constants.py:130-138`. -/
def atNames : List String :=
  ["AT_BEGINNING", "AT_BEGINNING_LINE", "AT_BEGINNING_STRING", "AT_BOUNDARY", "AT_NON_BOUNDARY",
   "AT_END", "AT_END_LINE", "AT_END_STRING", "AT_LOC_BOUNDARY", "AT_LOC_NON_BOUNDARY",
   "AT_UNI_BOUNDARY", "AT_UNI_NON_BOUNDARY"]

/-- `CHCODES`, `Lib/re/_constants.py:141-153`. -/
def chNames : List String :=
  ["CATEGORY_DIGIT", "CATEGORY_NOT_DIGIT", "CATEGORY_SPACE", "CATEGORY_NOT_SPACE",
   "CATEGORY_WORD", "CATEGORY_NOT_WORD", "CATEGORY_LINEBREAK", "CATEGORY_NOT_LINEBREAK",
   "CATEGORY_LOC_WORD", "CATEGORY_LOC_NOT_WORD", "CATEGORY_UNI_DIGIT", "CATEGORY_UNI_NOT_DIGIT",
   "CATEGORY_UNI_SPACE", "CATEGORY_UNI_NOT_SPACE", "CATEGORY_UNI_WORD", "CATEGORY_UNI_NOT_WORD",
   "CATEGORY_UNI_LINEBREAK", "CATEGORY_UNI_NOT_LINEBREAK"]

/-- The opcode values: `OPCODES[op]` is the constant whose value is its index. -/
def opIdx : List Nat := List.range 43

/-- The name `print` writes for opcode `n`. -/
def opName (n : Nat) : Txt := txt (opNames.getD n "")

/-! ### Printing -/

/-- An argument of `print`: text already built, an `int` (`str()` may hit the digit limit), or a
list of `int`s (`list_repr`, `Objects/listobject.c`, calls `repr` on each item in order). -/
inductive PArg where
  | s (t : Txt)
  | i (n : Int)
  | l (xs : List Int)

/-- `str(arg)`. -/
def PArg.str : PArg → Py Txt
  | .s t => .ok t
  | .i n => intStr n
  | .l xs => do
    let parts ← xs.mapM intStr
    return [91] ++ List.intercalate [44, 32] parts ++ [93]

/-- The closure's state: `labels`, `level` and what has been written. -/
structure DisSt where
  labels : List Int
  level : Int
  out : Txt
  deriving DecidableEq, Repr

/-- A computation that writes and may raise; the state survives an exception. -/
abbrev DM := ExceptT PyExc (StateM DisSt)

def write (t : Txt) : DM Unit := modify fun s => { s with out := s.out ++ t }

def liftD {α : Type} : Py α → DM α
  | .ok a => pure a
  | .error e => throw e

/-- The argument loop of `builtin_print_impl`, `Python/bltinmodule.c:2360-2378`: the separator `' '`
before every argument but the first, then `str(arg)` written. -/
def printArgs : Bool → List PArg → DM Unit
  | _, [] => pure ()
  | first, a :: as => do
    if !first then write [32]
    write (← liftD a.str)
    printArgs false as

/-- `print(*args, end=e)`: the arguments, then `end`, `:2380-2385`. -/
def pyPrint (args : List PArg) (e : Txt) : DM Unit := do
  printArgs true args
  write e

/-- `print_(*args, to=to)`, `Lib/re/_compiler.py:616-622`, called while the enclosing `dis_` has
`start`: `labels.add(to)` and the `'(to %d)'` argument, then `'%*d%s '` with `':'` exactly when
`start` is in `labels`, `end='  '*(level-1)`, then `print(*args)`. -/
def print_ (w : Nat) (start : Int) (args : List PArg) (to : Option Int) : DM Unit := do
  let args ← match to with
    | some t => do
      modify fun s => { s with labels := t :: s.labels }
      let d ← liftD (intStr t)
      pure (args ++ [PArg.s (txt "(to " ++ d ++ txt ")")])
    | none => pure args
  let s ← get
  let d ← liftD (intStr start)
  pyPrint [.s (padL w d ++ [if start ∈ s.labels then 58 else 46, 32])] (spaces (2 * (s.level - 1)))
  pyPrint args [10]

/-- `print_2(*args)`, `:624-626`: `print(end=' '*(offset_width + 2*level))`, then `print(*args)`. -/
def print_2 (w : Nat) (args : List PArg) : DM Unit := do
  let s ← get
  pyPrint [] (spaces (w + 2 * s.level))
  pyPrint args [10]

def lvlUp : DM Unit := modify fun s => { s with level := s.level + 1 }
def lvlDown : DM Unit := modify fun s => { s with level := s.level - 1 }

/-- `for j in range(arg): print_2(_hex_code(code[i: i + 256//_CODEBITS])); i += 256//_CODEBITS`,
`:678-680` (`_CODEBITS` is 32, `:397`); `range` of a count `≤ 0` is empty. -/
def bigR (C : List Int) (w : Nat) : Nat → Nat → Int → DM Int
  | 0, _, _ => throw .modelFuel
  | _ + 1, 0, i => pure i
  | f + 1, k + 1, i => do
    print_2 w [.s (txt (hexCode (pySlice C i (i + 8))))]
    bigR C w f k (i + 8)

/-! ### `dis_`, `Lib/re/_compiler.py:615-752` -/

mutual
/-- `dis_(start, end)`: `level += 1`, the `while` loop, `level -= 1` (not reached on an exception). -/
def disR (C : List Int) (w : Nat) : Nat → Int → Int → DM Unit
  | 0, _, _ => throw .modelFuel
  | f + 1, start, stop => do
    lvlUp
    loopR C w f start stop
    lvlDown

/-- `while i < end: ...`, `:631`. -/
def loopR (C : List Int) (w : Nat) : Nat → Int → Int → DM Unit
  | 0, _, _ => throw .modelFuel
  | f + 1, i, stop =>
    if i < stop then do
      let i ← stepR C w f i
      loopR C w f i stop
    else pure ()

/-- `while skip: ...` of `BRANCH`, `:694-702`; returns `i` for the `i += 1` after it. `start` is
rebound to each alternative's offset, which the following `print_` reads. -/
def branchR (C : List Int) (w : Nat) : Nat → Int → Int → DM Int
  | 0, _, _ => throw .modelFuel
  | f + 1, skip, i =>
    if skip ≠ 0 then do
      disR C w f (i + 1) (i + skip)
      let i := i + skip
      let start := i
      let skip ← liftD (pyIndex C i)
      if skip ≠ 0 then print_ w start [.s (txt "branch"), .i skip] (some (i + skip))
      else print_ w start [.s (opName OP_FAILURE)] none
      branchR C w f skip i
    else pure i

/-- One pass of the loop body from `i` (`start = i`), `:632-750`; returns the next `i`. -/
def stepR (C : List Int) (w : Nat) : Nat → Int → DM Int
  | 0, _ => throw .modelFuel
  | f + 1, i => do
    let start := i                                                              -- :632
    let op ← liftD (pyIndex C i)                                               -- :633
    let i := i + 1
    let n ← liftD (pyIndex opIdx op)                                           -- :635 OPCODES[op]
    let nm := PArg.s (opName n)
    if n = OP_SUCCESS ∨ n = OP_FAILURE ∨ n = OP_ANY ∨ n = OP_ANY_ALL ∨           -- :636-638
        n = OP_MAX_UNTIL ∨ n = OP_MIN_UNTIL ∨ n = OP_NEGATE then
      print_ w start [nm] none
      pure i
    else if n = OP_LITERAL ∨ n = OP_NOT_LITERAL ∨ n = OP_LITERAL_IGNORE ∨        -- :639-645
        n = OP_NOT_LITERAL_IGNORE ∨ n = OP_LITERAL_UNI_IGNORE ∨ n = OP_NOT_LITERAL_UNI_IGNORE ∨
        n = OP_LITERAL_LOC_IGNORE ∨ n = OP_NOT_LITERAL_LOC_IGNORE then
      let arg ← liftD (pyIndex C i)
      let i := i + 1
      let c ← liftD (pyChr arg)
      print_ w start [nm, .s (hex2 arg ++ txt " (" ++ strRepr [c] ++ txt ")")] none
      pure i
    else if n = OP_AT then                                                      -- :646-651
      let arg ← liftD (pyIndex C i)
      let i := i + 1
      let a := txt (← liftD (pyIndex atNames arg))
      if a.take 3 ≠ txt "AT_" then throw (.assertionError "")
      print_ w start [nm, .s (a.drop 3)] none
      pure i
    else if n = OP_CATEGORY then                                                -- :652-657
      let arg ← liftD (pyIndex C i)
      let i := i + 1
      let a := txt (← liftD (pyIndex chNames arg))
      if a.take 9 ≠ txt "CATEGORY_" then throw (.assertionError "")
      print_ w start [nm, .s (a.drop 9)] none
      pure i
    else if n = OP_IN ∨ n = OP_IN_IGNORE ∨ n = OP_IN_UNI_IGNORE ∨ n = OP_IN_LOC_IGNORE then  -- :658-662
      let skip ← liftD (pyIndex C i)
      print_ w start [nm, .i skip] (some (i + skip))
      disR C w f (i + 1) (i + skip)
      pure (i + skip)
    else if n = OP_RANGE ∨ n = OP_RANGE_UNI_IGNORE then                         -- :663-666
      let (lo, hi) ← liftD (unpack2 (pySlice C i (i + 2)))
      let i := i + 2
      let clo ← liftD (pyChr lo)
      let chi ← liftD (pyChr hi)
      print_ w start [nm, .s (hex2 lo ++ [32] ++ hex2 hi ++ txt " (" ++ strRepr [clo] ++ [45] ++
        strRepr [chi] ++ txt ")")] none
      pure i
    else if n = OP_CHARSET then                                                 -- :667-669
      print_ w start [nm, .s (txt (hexCode (pySlice C i (i + 8))))] none
      pure (i + 8)
    else if n = OP_BIGCHARSET then                                              -- :670-681
      let arg ← liftD (pyIndex C i)
      let i := i + 1
      let bs ← liftD ((pySlice C i (i + 64)).mapM toBytes4)
      print_ w start [nm, .i arg, .l (bs.flatten.map Int.ofNat)] none
      let i := i + 64
      lvlUp
      let i ← bigR C w f arg.toNat i
      lvlDown
      pure i
    else if n = OP_MARK ∨ n = OP_GROUPREF ∨ n = OP_GROUPREF_IGNORE ∨             -- :682-686
        n = OP_GROUPREF_UNI_IGNORE ∨ n = OP_GROUPREF_LOC_IGNORE then
      let arg ← liftD (pyIndex C i)
      print_ w start [nm, .i arg] none
      pure (i + 1)
    else if n = OP_JUMP then                                                    -- :687-690
      let skip ← liftD (pyIndex C i)
      print_ w start [nm, .i skip] (some (i + skip))
      pure (i + 1)
    else if n = OP_BRANCH then                                                  -- :691-703
      let skip ← liftD (pyIndex C i)
      print_ w start [nm, .i skip] (some (i + skip))
      let i ← branchR C w f skip i
      pure (i + 1)
    else if n = OP_REPEAT ∨ n = OP_REPEAT_ONE ∨ n = OP_MIN_REPEAT_ONE ∨          -- :704-711
        n = OP_POSSESSIVE_REPEAT ∨ n = OP_POSSESSIVE_REPEAT_ONE then
      let (skip, mn, mx) ← liftD (unpack3 (pySlice C i (i + 3)))
      let mxA := if mx = (MAXREPEAT : Int) then PArg.s (txt "MAXREPEAT") else PArg.i mx
      print_ w start [nm, .i skip, .i mn, mxA] (some (i + skip))
      disR C w f (i + 3) (i + skip)
      pure (i + skip)
    else if n = OP_GROUPREF_EXISTS then                                         -- :712-715
      let (arg, skip) ← liftD (unpack2 (pySlice C i (i + 2)))
      print_ w start [nm, .i arg, .i skip] (some (i + skip))
      pure (i + 2)
    else if n = OP_ASSERT ∨ n = OP_ASSERT_NOT then                              -- :716-720
      let (skip, arg) ← liftD (unpack2 (pySlice C i (i + 2)))
      print_ w start [nm, .i skip, .i arg] (some (i + skip))
      disR C w f (i + 2) (i + skip)
      pure (i + skip)
    else if n = OP_ATOMIC_GROUP then                                            -- :721-725
      let skip ← liftD (pyIndex C i)
      print_ w start [nm, .i skip] (some (i + skip))
      disR C w f (i + 1) (i + skip)
      pure (i + skip)
    else if n = OP_INFO then                                                    -- :726-748
      let (skip, flags, mn, mx) ← liftD (unpack4 (pySlice C i (i + 4)))
      let mxA := if mx = (MAXREPEAT : Int) then PArg.s (txt "MAXREPEAT") else PArg.i mx
      print_ w start [nm, .i skip, .s (binStr flags), .i mn, mxA] (some (i + skip))
      let st ← if flags % 2 = 1 then do                                         -- SRE_INFO_PREFIX = 1
          let (plen, pskip) ← liftD (unpack2 (pySlice C (i + 4) (i + 6)))
          print_2 w [.s (txt "  prefix_skip"), .i pskip]
          let st := i + 6
          let pre := pySlice C st (st + plen)
          let hs := [91] ++ List.intercalate [44, 32] (pre.map hex2) ++ [93]
          let cs ← liftD (pre.mapM pyChr)
          print_2 w [.s (txt "  prefix"), .s hs, .s ([40] ++ strRepr cs ++ [41])]
          let st := st + plen
          print_2 w [.s (txt "  overlap"), .l (pySlice C st (st + plen))]
          pure (st + plen)
        else pure (i + 4)
      if flags / 4 % 2 = 1 then                                                 -- SRE_INFO_CHARSET = 4
        lvlUp
        print_2 w [.s (txt "in")]
        disR C w f st (i + skip)
        lvlDown
      pure (i + skip)
    else throw (.valueError (opNames.getD n ""))       -- :749-750
end

/-- `offset_width = len(str(len(code) - 1))`, `:613`. -/
def offsetWidth (C : List Int) : Nat := (decDigits ((C.length : Int) - 1)).length

/-- `dis(code)`, `:608-754`: `labels = set()`, `level = 0`, `offset_width`, then `dis_(0,
len(code))`. The result: the exception that ended it (or `None`), and everything written. -/
def disRun (fuel : Nat) (C : List Int) : Py Unit × Txt :=
  let r := ((disR C (offsetWidth C) fuel 0 C.length).run).run ⟨[], 0, []⟩
  (r.1, r.2.out)

end PyLean.TextLibs.Re.Compiler

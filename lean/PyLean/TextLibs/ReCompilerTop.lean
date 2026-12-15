import PyLean.TextLibs.ReCompile

/-!
The top of `Lib/re/_compiler.py`, CPython 3.15.2: `_code` (`:590-603`), `_hex_code` (`:605-606`) and
`compile` (`:757-782`).

`flags` is a Python `int` here (`Int`): `re._compile` hands the caller's `int` on unchanged, negative
values included (`re.compile('a', -256).flags == -256` on 3.15.2). What these bodies call is a
parameter: `_parser.parse`, `_compile_info`, `_compile`, `print`, `dis` and `_sre.compile` (each the
subject of its own row, or C code outside these rows), so the theorems hold for any of them, fallible
and, for the calls that can reach the outside world, state-changing. `codeG_codeOf` ties `_code` to the
model `codeOf` that `compilePat` uses.
-/

namespace PyLean.TextLibs.Re.Compiler

open PyLean PyLean.TextLibs.Re

/-! ### `int` bit operations -/

/-- Python's `a | b` on `int`s: two's complement, infinitely sign-extended (`~x` is `-x - 1`). -/
def intOr (a b : Int) : Int :=
  if 0 ≤ a then
    if 0 ≤ b then ((a.toNat ||| b.toNat : Nat) : Int)
    else let m := (-b - 1).toNat; -(((m - (m &&& a.toNat) : Nat) : Int)) - 1
  else
    let m := (-a - 1).toNat
    if 0 ≤ b then -(((m - (m &&& b.toNat) : Nat) : Int)) - 1
    else -(((m &&& (-b - 1).toNat : Nat) : Int)) - 1

/-- `flags & SRE_FLAG_DEBUG` is true (`SRE_FLAG_DEBUG = 128`, `Lib/re/_constants.py:218`): bit 7 of the
two's complement. -/
def debugBit (flags : Int) : Bool := flags / 128 % 2 = 1

/-! ### `_hex_code`, `Lib/re/_compiler.py:605-606` -/

/-- `_sre.CODESIZE`, `Modules/_sre/sre.c:3442`: `sizeof(SRE_CODE)`, `SRE_CODE` being `Py_UCS4`
(`Modules/_sre/sre.h:18`). -/
def CODESIZE : Nat := 4

/-- `'%#0*x' % (width, x)`: `_PyUnicode_FormatLong`, `Objects/unicode_format.c:193-315` (the sign,
`0x` for the `#` flag, the lowercase hexadecimal digits of `|x|`), and `unicode_format_arg_output`,
`:820-969` (the `0` flag pads with zeros after the sign and the `0x`, up to `width` characters). -/
def fmtX (width : Nat) (x : Int) : String :=
  let sign := if x < 0 then "-" else ""
  let d := Nat.toDigits 16 x.natAbs
  sign ++ "0x" ++ String.ofList (List.replicate (width - (sign.length + 2 + d.length)) '0') ++ String.ofList d

/-- `_hex_code(code)`: `'[%s]' % ', '.join('%#0*x' % (_sre.CODESIZE*2+2, x) for x in code)`. The code
words are `int`s (a type invariant: `dis` passes it the list `_code` returned). -/
def hexCode (code : List Int) : String :=
  "[" ++ ", ".intercalate (code.map (fmtX (CODESIZE * 2 + 2))) ++ "]"

/-! ### `_code`, `Lib/re/_compiler.py:590-603` -/

/-- What `_code` calls: `p.state.flags` (an attribute read), `_compile_info(code, p, flags)` and
`_compile(code, p.data, flags)`, each given as the words it appends to `code` (or its exception). -/
structure CodeEnv (π : Type) where
  stateFlags : π → Int
  info : π → Int → Py (List Nat)
  comp : π → Int → Py (List Nat)

/-- `_code(p, flags)`: `flags = p.state.flags | flags`; `code = []`; `_compile_info(code, p, flags)`;
`_compile(code, p.data, flags)`; `code.append(SUCCESS)`; `return code`. -/
def codeG {π : Type} (E : CodeEnv π) (p : π) (flags : Int) : Py (List Nat) := do
  let flags := intOr (E.stateFlags p) flags
  let code : List Nat := []
  let code := code ++ (← E.info p flags)
  let code := code ++ (← E.comp p flags)
  return code ++ [OP_SUCCESS]

/-! ### `compile`, `Lib/re/_compiler.py:757-782` -/

/-- The argument `p` of `compile`: a `str` or `bytes` instance (its class and its characters), or an
already parsed pattern (what `re.Scanner` passes). -/
inductive CArg (π : Type) where
  | str (cls : String) (s : List Nat)
  | bytes (cls : String) (s : List Nat)
  | parsed (p : π)

/-- The arguments of `_sre.compile(pattern, flags, code, groups, groupindex, indexgroup)`: `pattern` is
the source object (class, is it `bytes`, characters) or `None`; `groupindex` the dict
`p.state.groupdict` (names to group numbers, in its order); `indexgroup` the tuple. -/
structure SreArgs where
  pattern : Option (String × Bool × List Nat)
  flags : Int
  code : List Nat
  groups : Int
  groupindex : List (List Nat × Int)
  indexgroup : List (Option (List Nat))
  deriving Repr, DecidableEq

/-- What `compile` calls, over a state `σ` of the world: `_parser.parse(p, flags)` (the source's kind
and characters), `_code(p, flags)`, the attribute reads `p.state.flags`, `p.state.groups` (the number
of groups, group 0 included: `len(groupwidths)`, `Lib/re/_parser.py:84-85`) and `p.state.groupdict`,
`print()` (it writes `"\n"`), `dis(code)` and `_sre.compile(...)`. -/
structure CompEnv (σ π β : Type) where
  parse : Bool → List Nat → Int → σ → Py π × σ
  code : π → Int → σ → Py (List Nat) × σ
  stateFlags : π → Int
  groups : π → Nat
  groupdict : π → List (List Nat × Int)
  write : String → σ → Py Unit × σ
  dis : List Nat → σ → Py Unit × σ
  sre : SreArgs → σ → Py β × σ

/-- `indexgroup[i] = k` (`list_ass_subscript_lock_held`, `Objects/listobject.c:3753-3765`, and
`list_ass_item_lock_held`, `:1159-1179`): an index that does not fit a `Py_ssize_t` is `IndexError`
(`PyNumber_AsSsize_t(item, PyExc_IndexError)`); a negative index counts from the end; outside the list
it is `IndexError`. -/
def setIdx (l : List (Option (List Nat))) (i : Int) (k : List Nat) : Py (List (Option (List Nat))) :=
  if i < -(2 ^ 63) ∨ i ≥ 2 ^ 63 then .error (.indexError "cannot fit 'int' into an index-sized integer")
  else
  let j := if i < 0 then i + l.length else i
  if j < 0 ∨ j ≥ l.length then .error (.indexError "list assignment index out of range")
  else .ok (l.set j.toNat (some k))

/-- `for k, i in groupindex.items(): indexgroup[i] = k`. -/
def fillIndex : List (Option (List Nat)) → List (List Nat × Int) → Py (List (Option (List Nat)))
  | l, [] => .ok l
  | l, (k, i) :: rest =>
    match setIdx l i k with
    | .error e => .error e
    | .ok l => fillIndex l rest

/-- `compile`, `Lib/re/_compiler.py:766-782`, once `pattern` and the parsed `p` are known: `code =
_code(p, flags)`; under `flags & SRE_FLAG_DEBUG`, `print()` then `dis(code)`; `groupindex =
p.state.groupdict`, `indexgroup = [None] * p.state.groups`, `indexgroup[i] = k` for each item; then
`_sre.compile(pattern, flags | p.state.flags, code, p.state.groups-1, groupindex, tuple(indexgroup))`. -/
def afterParse {σ π β : Type} (C : CompEnv σ π β) (pattern : Option (String × Bool × List Nat)) (q : π)
    (flags : Int) (s : σ) : Py β × σ :=
  match C.code q flags s with
  | (.error e, s) => (.error e, s)
  | (.ok code, s) =>
    let dbg : Py Unit × σ :=
      if debugBit flags then
        match C.write "\n" s with
        | (.error e, s) => (.error e, s)
        | (.ok (), s) => C.dis code s
      else (.ok (), s)
    match dbg with
    | (.error e, s) => (.error e, s)
    | (.ok (), s) =>
      let groupindex := C.groupdict q
      match fillIndex (List.replicate (C.groups q) none) groupindex with
      | .error e => (.error e, s)
      | .ok indexgroup =>
        C.sre ⟨pattern, intOr flags (C.stateFlags q), code, (C.groups q : Int) - 1, groupindex,
          indexgroup⟩ s

/-- `compile(p, flags=0)`, `Lib/re/_compiler.py:757-782`: `if isstring(p): pattern = p; p =
_parser.parse(p, flags)`, `else: pattern = None`, then `afterParse`. -/
def compileG {σ π β : Type} (C : CompEnv σ π β) (p : CArg π) (flags : Int) (s : σ) : Py β × σ :=
  match p with
  | .str c t =>
    match C.parse false t flags s with
    | (.error e, s) => (.error e, s)
    | (.ok q, s) => afterParse C (some (c, false, t)) q flags s
  | .bytes c t =>
    match C.parse true t flags s with
    | (.error e, s) => (.error e, s)
    | (.ok q, s) => afterParse C (some (c, true, t)) q flags s
  | .parsed q => afterParse C none q flags s

end PyLean.TextLibs.Re.Compiler

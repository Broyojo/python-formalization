import PyLean.ImportSys.Base

/-!
The pyc header code of `Lib/importlib/_bootstrap_external.py` (CPython 3.15.2): the
little-endian integer helpers `_pack_uint32`, `_unpack_uint16/32/64` (`:79-97`), the header
checks `_classify_pyc`, `_validate_timestamp_pyc`, `_validate_hash_pyc` (`:413-495`), the header
writers `_code_to_timestamp_pyc`, `_code_to_hash_pyc` (`:511-529`) and `_compile_bytecode`
(`:498-508`).

Bytes are `List Nat` (each below 256). `marshal.dumps`/`marshal.loads` are not modelled: they
are given as their (fallible) results. Scope: `exc_details` is a dict whose keys are among
`ImportError`'s keywords (`name`, `path`, as every caller builds it); `ImportError.name` is
recorded, `path` is not. `name` is a `str`. `_bootstrap._verbose_message` has no effect (no
`-v`). The `assert` statements are active: the frozen module is compiled without `-O`.
-/

namespace PyLean.ImportSys.Pyc

open PyLean.ImportSys

abbrev PyE := Except Exc
abbrev Bytes := List Nat

def Exc.assertion : Exc := { cls := "AssertionError", msg := "" }

/-- `MAGIC_NUMBER = _imp.pyc_magic_number_token.to_bytes(4, 'little')`, `:224`: 3666 and
`\r\n`, `Include/internal/pycore_magic_number.h:313-317`. -/
def MAGIC : Bytes := [0x52, 0x0e, 0x0d, 0x0a]

/-- `n.to_bytes(k, 'little')` for `0 <= n < 256**k`. -/
def toLE : Nat → Nat → Bytes
  | 0, _ => []
  | k + 1, n => n % 256 :: toLE k (n / 256)

/-- `int.from_bytes(data, 'little')`. -/
def fromLE : Bytes → Nat
  | [] => 0
  | b :: bs => b + 256 * fromLE bs

/-- `n & 0xFFFFFFFF` for a Python `int` `n` (two's complement, so `n mod 2**32`). -/
def mask32 (n : Int) : Nat := (n % 2 ^ 32).toNat

/-- `_pack_uint32(x)`, `:79-81`: `(int(x) & 0xFFFFFFFF).to_bytes(4, 'little')`; `conv` is the
outcome of `int(x)`. -/
def packUint32 (conv : PyE Int) : PyE Bytes := do
  let n ← conv
  pure (toLE 4 (mask32 n))

/-- `_unpack_uint64/32/16(data)`, `:84-97`: `assert len(data) == k`, then
`int.from_bytes(data, 'little')`. -/
def unpackUint (k : Nat) (data : Bytes) : PyE Nat :=
  if data.length = k then pure (fromLE data) else throw Exc.assertion

def unpackUint64 := unpackUint 8
def unpackUint32 := unpackUint 4
def unpackUint16 := unpackUint 2

/-- `data[i:j]` for `0 <= i <= j`. -/
def slice (data : Bytes) (i j : Nat) : Bytes := (data.drop i).take (j - i)

/-- One byte of `bytes.__repr__` (`Objects/bytesobject.c`, `PyBytes_Repr`). -/
def byteRepr (quote : Nat) (c : Nat) : String :=
  if c == quote || c == 92 then "\\" ++ (Char.ofNat c).toString
  else if c == 9 then "\\t" else if c == 10 then "\\n" else if c == 13 then "\\r"
  else if c < 32 || c ≥ 127 then
    let h := Nat.toDigits 16 c
    "\\x" ++ String.ofList (if h.length < 2 then '0' :: h else h)
  else (Char.ofNat c).toString

/-- `repr(b)` of a `bytes`: single quotes unless it holds `'` and no `"`. -/
def bytesRepr (b : Bytes) : String :=
  let quote := if b.contains 39 && !b.contains 34 then 34 else 39
  "b" ++ (Char.ofNat quote).toString ++ String.join (b.map (byteRepr quote)) ++
    (Char.ofNat quote).toString

/-- `ImportError(msg, **exc_details)`: `det` is `exc_details.get('name')`. -/
def importErr (msg : String) (det : Option String) : Exc := Exc.importError msg det

/-- `_classify_pyc(data, name, exc_details)`, `:413-443`. -/
def classifyPyc (data : Bytes) (name : String) (det : Option String) : PyE Nat := do
  let magic := data.take 4
  if magic != MAGIC then
    throw (importErr s!"bad magic number in {reprStr name}: {bytesRepr magic}" det)
  if data.length < 16 then
    throw { cls := "EOFError", msg := s!"reached EOF while reading pyc header of {reprStr name}" }
  let flags ← unpackUint32 (slice data 4 8)
  -- `flags & ~0b11`: nonzero iff `flags >= 4` (`flags` is not negative)
  if flags / 4 != 0 then
    throw (importErr s!"invalid flags {flags} in {reprStr name}" det)
  pure flags

/-- An operand of `x & 0xFFFFFFFF` or `x << 1`: an `int` (`bool` included) or an object of
type `tp` with no numeric protocol for it. -/
inductive Arg where
  | int (n : Int)
  | other (tp : String)
  deriving Repr, DecidableEq

/-- `x & 0xFFFFFFFF`. -/
def Arg.and32 : Arg → PyE Nat
  | .int n => pure (mask32 n)
  | .other tp => throw (.typeError s!"unsupported operand type(s) for &: '{tp}' and 'int'")

/-- `_validate_timestamp_pyc(data, source_mtime, source_size, name, exc_details)`, `:446-471`;
`size` `none` is `source_size=None`. The left side of `!=` is evaluated first. -/
def validateTimestampPyc (data : Bytes) (mtime : Arg) (size : Option Arg) (name : String)
    (det : Option String) : PyE Unit := do
  let a ← unpackUint32 (slice data 8 12)
  let b ← mtime.and32
  if a != b then throw (importErr s!"bytecode is stale for {reprStr name}" det)
  match size with
  | none => pure ()
  | some sz =>
    let c ← unpackUint32 (slice data 12 16)
    let d ← sz.and32
    if c != d then throw (importErr s!"bytecode is stale for {reprStr name}" det)

/-- `_validate_hash_pyc(data, source_hash, name, exc_details)`, `:474-495`, for a bytes-like
`source_hash`. -/
def validateHashPyc (data : Bytes) (sourceHash : Bytes) (name : String) (det : Option String) :
    PyE Unit :=
  if slice data 8 16 != sourceHash then
    throw (importErr s!"hash in bytecode doesn't match hash of source {reprStr name}" det)
  else pure ()

/-- `_code_to_timestamp_pyc(code, mtime, source_size)`, `:511-518`: `mtime` and `size` are the
outcomes of `int(mtime)` and `int(source_size)`, `dumps` that of `marshal.dumps(code)`. -/
def codeToTimestampPyc (mtime size : PyE Int) (dumps : PyE Bytes) : PyE Bytes := do
  let data := MAGIC
  let p0 ← packUint32 (pure 0)
  let data := data ++ p0
  let p1 ← packUint32 mtime
  let data := data ++ p1
  let p2 ← packUint32 size
  let data := data ++ p2
  let body ← dumps
  pure (data ++ body)

/-- `0b1 | checked << 1`: `checked << 1` is `2 * checked`, which is even, so `| 0b1` adds 1. -/
def hashFlags : Arg → PyE Int
  | .int c => pure (c * 2 + 1)
  | .other tp => throw (.typeError s!"unsupported operand type(s) for <<: '{tp}' and 'int'")

/-- `_code_to_hash_pyc(code, source_hash, checked)`, `:521-529`. -/
def codeToHashPyc (checked : Arg) (sourceHash : Bytes) (dumps : PyE Bytes) : PyE Bytes := do
  let data := MAGIC
  let flags ← hashFlags checked
  let p ← packUint32 (pure flags)
  let data := data ++ p
  if sourceHash.length != 8 then throw Exc.assertion
  let data := data ++ sourceHash
  let body ← dumps
  pure (data ++ body)

/-- What `marshal.loads(data)` gives: a code object with its `co_filename`, or another object
of type `tp`. -/
inductive Loaded where
  | code (filename : String)
  | other (tp : String)
  deriving Repr, DecidableEq

/-- `_compile_bytecode(data, name, bytecode_path, source_path)`, `:498-508`: `loads` is the
outcome of `marshal.loads(data)`; `_imp._fix_co_filename(code, source_path)` sets
`co_filename` (`Python/import.c`, `update_compiled_module`); `bytecodePath` is a `str` or
`None`. -/
def compileBytecode (loads : PyE Loaded) (name : Option String) (bytecodePath : Option String)
    (sourcePath : Option String) : PyE Loaded := do
  let code ← loads
  match code with
  | .code fn =>
    match sourcePath with
    | some sp => pure (.code sp)
    | none => pure (.code fn)
  | .other _ =>
    let bp := match bytecodePath with | some p => reprStr p | none => "None"
    throw (Exc.importError s!"Non-code object in {bp}" name)

end PyLean.ImportSys.Pyc

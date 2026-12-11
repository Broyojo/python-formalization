import PyLean.PyIO.Deleg
import PyLean.PyIO.Cookie
import PyLean.PyIO.Double

/-!
The core of `_pyio.TextIOWrapper` (`Lib/_pyio.py:2057-2738`, CPython 3.15.2): `_read_chunk`,
`read`, `readline`, `tell`, `seek`, `truncate`, `__init__`, `_configure` and `reconfigure`,
over an abstract buffer, decoder and encoder.

Values (`PV`) are `None`, `bool`, `int`, `bytes`, `str`, `tuple` and objects of any other
class (`obj cls id`). The buffer, the decoder, the encoder and every value they answer are
values; every request the bodies make of an object goes through `Env`: attribute lookup
(`buffer.read1`, `decoder.decode`, `encoder.setstate`, ...), calling what was found (positional
and keyword arguments), `bool()` and `len()` of an object, `repr()` of an object,
`codecs.getincrementaldecoder` / `getincrementalencoder` / `lookup` / `lookup_error`,
`IncrementalNewlineDecoder(decoder, translate)`, `text_encoding` and `import locale`. Each may
run any Python code: it answers a new state, in which the wrapper's fields may have been
changed (re-entry), and a value or any exception. Each field is read again from the state
wherever the source reads `self._x`, so a field changed by a callback is seen where Python
sees it. On built-in values the operations the bodies use (`bool`, `len`, `+`, slicing,
`str.find`, `<`, `==`, `<<`, `|`, `divmod`, unpacking into two names, `repr`) are computed with
CPython's results and error messages.

Scope (stated): the exact class `TextIOWrapper`, so `self.buffer`, `self.closed`,
`self.flush`, `self.tell`, `self.readable`, `self.writable`, `self._get_encoder`,
`self._get_decoder`, `self.line_buffering` and `self.write_through` are the ones in
`_pyio.py`. An object (`obj`) has the protocols `Env` gives it (attributes, call, truth, len,
repr) and no other: no `__add__`/`__radd__`, `__getitem__`, `__iter__`, rich comparison other
than identity, `__lshift__`/`__or__`; its comparisons with `0` are identity (false). The
decoder, encoder and buffer fields are `None` or objects (a re-entrant callback that stores a
`bytes` or `str` there, whose `decode`/`encode` exist, is out of scope). Re-entrant code
changes the wrapper's fields only to values of the types the class itself stores there
(`_decoded_chars_used` a non-negative int, `_b2cratio` a non-negative float, `_has_read1` and
the newline flags bools). `__index__` answers are checked only as far as the bodies compare
them (`size < 0`). `assert` statements run (no `-O`). No float values: the answers of
callbacks are among the types above.
-/

namespace PyLean.PyIO.Txt

open Dlg (Exc R)

/-- A Python value. -/
inductive PV where
  | none
  | bool (b : Bool)
  | int (i : Int)
  | bytes (b : List Nat)
  | str (s : List Nat)
  | tup (xs : List PV)
  | obj (cls : String) (id : Nat)
  deriving Repr, Inhabited

namespace PV

/-- `type(v).__name__`. -/
def tn : PV → String
  | .none => "NoneType" | .bool _ => "bool" | .int _ => "int" | .bytes _ => "bytes"
  | .str _ => "str" | .tup _ => "tuple" | .obj c _ => c

/-- `v is None`. -/
def isNone : PV → Bool
  | .none => true
  | _ => false

/-- The int value of an `int` or `bool`. -/
def asInt : PV → Option Int
  | .int i => some i
  | .bool b => some (if b then 1 else 0)
  | _ => Option.none

/-- `v == 0` (`v != 0` is its negation): an int or bool equal to 0; for every other type
`int.__eq__` answers `NotImplemented` and the reflected/identity fallback is false. -/
def eq0 (v : PV) : Bool := v.asInt == some 0

end PV

/-- The classes of the exceptions the bodies raise (for `except C:`). -/
def mroOf : String → List String
  | "TypeError" => ["TypeError", "Exception", "BaseException"]
  | "ValueError" => ["ValueError", "Exception", "BaseException"]
  | "AttributeError" => ["AttributeError", "Exception", "BaseException"]
  | "OSError" => ["OSError", "Exception", "BaseException"]
  | "UnsupportedOperation" => ["UnsupportedOperation", "OSError", "ValueError", "Exception", "BaseException"]
  | "BlockingIOError" => ["BlockingIOError", "OSError", "Exception", "BaseException"]
  | "AssertionError" => ["AssertionError", "Exception", "BaseException"]
  | "OverflowError" => ["OverflowError", "ArithmeticError", "Exception", "BaseException"]
  | "ZeroDivisionError" => ["ZeroDivisionError", "ArithmeticError", "Exception", "BaseException"]
  | "UnboundLocalError" => ["UnboundLocalError", "NameError", "Exception", "BaseException"]
  | "LookupError" => ["LookupError", "Exception", "BaseException"]
  | c => [c]

def mkE (c m : String) : Exc := ⟨c, m, mroOf c⟩

/-- Not a Python outcome: a loop ran out of the fuel the caller gave it. -/
def fuelE : Exc := ⟨"ModelFuel", "", ["ModelFuel"]⟩

/-- The wrapper's attributes the bodies read or write. -/
structure W where
  buffer : PV
  decoder : PV
  encoder : PV
  /-- `_decoded_chars` -/
  decoded : PV
  /-- `_decoded_chars_used` -/
  used : Nat
  /-- `_snapshot` -/
  snapshot : PV
  seekable : PV
  telling : PV
  hasRead1 : Bool
  /-- `_b2cratio` -/
  b2c : Dbl
  encoding : PV
  errors : PV
  readuniversal : Bool
  readtranslate : Bool
  readnl : PV
  writetranslate : Bool
  writenl : PV
  lineBuffering : PV
  writeThrough : PV
  deriving Repr, Inhabited

/-- The state: the wrapper and the rest of the world. -/
structure S (σ : Type) where
  w : W
  world : σ

abbrev M (σ α : Type) := EStateM Exc (S σ) α

/-- The object protocol and the module functions the bodies call; every field runs
arbitrary code. -/
structure Env (σ : Type) where
  /-- `obj.attr` for an object -/
  getattr : PV → String → M σ PV
  /-- `f(*args, **kwargs)` for an object `f` -/
  call : PV → List PV → List (String × PV) → M σ PV
  /-- `bool(obj)` -/
  truth : PV → M σ Bool
  /-- `len(obj)` (with `len`'s own checks of `__len__`'s answer) -/
  len : PV → M σ Nat
  /-- `repr(obj)` -/
  repr : PV → M σ String
  /-- `codecs.getincrementaldecoder(encoding)` -/
  getIncDec : PV → M σ PV
  /-- `codecs.getincrementalencoder(encoding)` -/
  getIncEnc : PV → M σ PV
  /-- `IncrementalNewlineDecoder(decoder, translate)` -/
  nlDec : PV → Bool → M σ PV
  /-- `text_encoding(encoding)` -/
  textEncoding : PV → M σ PV
  /-- `codecs.lookup(encoding)._is_text_encoding`, as `bool()` takes it -/
  isTextEncoding : PV → M σ Bool
  /-- `codecs.lookup_error(errors)` when `_CHECK_ERRORS` -/
  lookupError : Option (PV → M σ Unit)
  /-- `self._get_locale_encoding()` -/
  localeEncoding : M σ PV
  /-- `os.linesep` -/
  linesep : List Nat

variable {σ : Type}

def raise {α : Type} (c m : String) : M σ α := fun s => .error (mkE c m) s
def getW : M σ W := fun s => .ok s.w s
def setW (f : W → W) : M σ Unit := fun s => .ok () { s with w := f s.w }
def liftR {α : Type} (r : R α) : M σ α := fun s =>
  match r with
  | .ok a => .ok a s
  | .error e => .error e s

/-! ## Operations on values -/

def hexDigit (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

/-- `repr(b)` for `bytes` (Objects/bytesobject.c `PyBytes_Repr`): single quotes unless the
value has a `'` and no `"`. -/
def bytesRepr (b : List Nat) : String :=
  let q : Nat := if b.contains 39 && !b.contains 34 then 34 else 39
  let esc (c : Nat) : String :=
    if c == q || c == 92 then "\\" ++ (Char.ofNat c).toString
    else if c == 9 then "\\t" else if c == 10 then "\\n" else if c == 13 then "\\r"
    else if c < 32 || c ≥ 127 then "\\x" ++ (hexDigit (c / 16)).toString ++ (hexDigit (c % 16)).toString
    else (Char.ofNat c).toString
  "b" ++ (Char.ofNat q).toString ++ String.join (b.map esc) ++ (Char.ofNat q).toString

mutual
/-- `repr(v)`. -/
def pyRepr (env : Env σ) : PV → M σ String
  | .none => pure "None"
  | .bool b => pure (if b then "True" else "False")
  | .int i => pure (toString i)
  | .bytes b => pure (bytesRepr b)
  | .str s => pure (FIO.strOf (UnicodeObj.unicodeRepr s))
  | .tup xs => do
    let rs ← reprList env xs
    match rs with
    | [r] => pure ("(" ++ r ++ ",)")
    | rs => pure ("(" ++ ", ".intercalate rs ++ ")")
  | o@(.obj _ _) => env.repr o
def reprList (env : Env σ) : List PV → M σ (List String)
  | [] => pure []
  | x :: xs => do let r ← pyRepr env x; let rs ← reprList env xs; pure (r :: rs)
end

/-- `bool(v)`. -/
def truth (env : Env σ) : PV → M σ Bool
  | .none => pure false
  | .bool b => pure b
  | .int i => pure (i != 0)
  | .bytes l => pure !l.isEmpty
  | .str l => pure !l.isEmpty
  | .tup l => pure !l.isEmpty
  | o@(.obj _ _) => env.truth o

/-- `len(v)`. -/
def plen (env : Env σ) : PV → M σ Nat
  | .bytes l => pure l.length
  | .str l => pure l.length
  | .tup l => pure l.length
  | o@(.obj _ _) => env.len o
  | v => raise "TypeError" ("object of type '" ++ v.tn ++ "' has no len()")

/-- `v[a:b]` (`v[a:]` for `none`), `0 <= a`, `0 <= b`. -/
def slice (v : PV) (a : Nat) (b : Option Nat) : R PV :=
  let cut {α : Type} (l : List α) : List α := match b with
    | some b => (l.drop a).take (b - a)
    | none => l.drop a
  match v with
  | .bytes l => .ok (.bytes (cut l))
  | .str l => .ok (.str (cut l))
  | .tup l => .ok (.tup (cut l))
  | v => .error (mkE "TypeError" ("'" ++ v.tn ++ "' object is not subscriptable"))

/-- `a + b` (`op` is `+` or `+=`, as the message names it). -/
def add (a b : PV) (op : String := "+") : R PV :=
  match a, b with
  | .str x, .str y => .ok (.str (x ++ y))
  | .str _, b => .error (mkE "TypeError" ("can only concatenate str (not \"" ++ b.tn ++ "\") to str"))
  | .bytes x, .bytes y => .ok (.bytes (x ++ y))
  | .bytes _, b => .error (mkE "TypeError" ("can't concat " ++ b.tn ++ " to bytes"))
  | .tup x, .tup y => .ok (.tup (x ++ y))
  | .tup _, b => .error (mkE "TypeError" ("can only concatenate tuple (not \"" ++ b.tn ++ "\") to tuple"))
  | a, b => match a.asInt, b.asInt with
    | some x, some y => .ok (.int (x + y))
    | _, _ => .error (mkE "TypeError"
        ("unsupported operand type(s) for " ++ op ++ ": '" ++ a.tn ++ "' and '" ++ b.tn ++ "'"))

/-- `a OP n` for an arithmetic operator on a value and an int (`-=`, `<<`, `|`, `divmod()`):
the int value, or the `TypeError` naming the operator. -/
def intOperand (a : PV) (op : String) : R Int :=
  match a.asInt with
  | some x => .ok x
  | none => .error (mkE "TypeError" ("unsupported operand type(s) for " ++ op ++ ": '" ++ a.tn ++ "' and 'int'"))

/-- `v < 0`, `v >= 0`, ...: the int value for comparison, or the `TypeError`. -/
def cmpOperand (a : PV) (op : String) : R Int :=
  match a.asInt with
  | some x => .ok x
  | none => .error (mkE "TypeError" ("'" ++ op ++ "' not supported between instances of '" ++ a.tn ++ "' and 'int'"))

/-- The first index `>= start` where `n` occurs in `h`, or -1 (`str.find`; a start past the
end gives -1). -/
def findFrom (h n : List Nat) (start : Nat) : Int :=
  if start > h.length then -1 else
  let rec go (i : Nat) (fuel : Nat) : Int :=
    match fuel with
    | 0 => -1
    | f + 1 => if (h.drop i).take n.length = n then i else go (i + 1) f
  go start (h.length + 1 - start - n.length + 1)

/-- `line.find(sub[, start])`. -/
def pyFind (line sub : PV) (start : Option Nat) : R Int :=
  match line, sub with
  | .str h, .str n => .ok (findFrom h n (start.getD 0))
  | .str _, s => .error (mkE "TypeError"
      ("find() argument 1 must be str, not " ++ (if s.isNone then "None" else s.tn)))
  | .bytes h, .bytes n => .ok (findFrom h n (start.getD 0))
  | .bytes h, n => match n.asInt with
    | some i => if 0 ≤ i ∧ i < 256 then .ok (findFrom h [i.toNat] (start.getD 0))
        else .error (mkE "ValueError" "byte must be in range(0, 256)")
    | none => .error (mkE "TypeError" ("argument should be integer or bytes-like object, not '" ++ n.tn ++ "'"))
  | l, _ => .error (mkE "AttributeError" ("'" ++ l.tn ++ "' object has no attribute 'find'"))

/-- `x, y = v`. -/
def unpack2 (v : PV) : R (PV × PV) :=
  let fromList (l : List PV) (counted : Bool) : R (PV × PV) := match l with
    | [a, b] => .ok (a, b)
    | l => if l.length < 2 then
        .error (mkE "ValueError" ("not enough values to unpack (expected 2, got " ++ toString l.length ++ ")"))
      else .error (mkE "ValueError" ("too many values to unpack (expected 2" ++
        (if counted then ", got " ++ toString l.length else "") ++ ")"))
  match v with
  | .tup l => fromList l true
  | .str l => fromList (l.map fun c => .str [c]) false
  | .bytes l => fromList (l.map fun (c : Nat) => PV.int (Int.ofNat c)) false
  | v => .error (mkE "TypeError" ("cannot unpack non-iterable " ++ v.tn ++ " object"))

/-- `obj.attr` -/
def gattr (env : Env σ) (o : PV) (a : String) : M σ PV :=
  match o with
  | .obj _ _ => env.getattr o a
  | o => raise "AttributeError" ("'" ++ o.tn ++ "' object has no attribute '" ++ a ++ "'")

/-- `f(*args, **kw)` -/
def pcall (env : Env σ) (f : PV) (args : List PV) (kw : List (String × PV)) : M σ PV :=
  match f with
  | .obj _ _ => env.call f args kw
  | f => raise "TypeError" ("'" ++ f.tn ++ "' object is not callable")

/-- `o.m(*args, **kw)`: the lookup, then the call. -/
def callM (env : Env σ) (o : PV) (m : String) (args : List PV) (kw : List (String × PV) := []) :
    M σ PV := do
  let f ← gattr env o m
  pcall env f args kw

/-! ## Floats -/

/-- The double is at least `2**1024` (an overflow to infinity). -/
def dOver (d : Dbl) : Bool := d.m != 0 && decide (d.e ≥ 972)

/-- `x * y` for doubles, correctly rounded (ties to even). -/
def dMul (x y : Dbl) : Dbl :=
  let e := x.e + y.e
  if e ≥ 0 then roundRat (x.m * y.m * 2 ^ e.toNat) 1 else roundRat (x.m * y.m) (2 ^ (-e).toNat)

/-- `int(x * c)` for a non-negative double and an int: `float(c)` (`PyLong_AsDouble`, half to
even, `OverflowError` from `2**1024` up), the product, then `int()` (infinity is an
`OverflowError`). -/
def truncMul (x : Dbl) (c : Nat) : R Int :=
  let cf := roundRat c 1
  if dOver cf then .error (mkE "OverflowError" "int too large to convert to float") else
  let p := dMul x cf
  if dOver p then .error (mkE "OverflowError" "cannot convert float infinity to integer")
  else .ok (dTrunc p)

/-! ## `TextIOWrapper` -/

/-- Python's `try: body finally: fin`: the finalizer's exception replaces the body's
outcome. -/
def tryFin {α : Type} (body : M σ α) (fin : M σ Unit) : M σ α := fun s =>
  match body s with
  | .ok a s => match fin s with
    | .ok _ s => .ok a s
    | .error e s => .error e s
  | .error e s => match fin s with
    | .ok _ s => .error e s
    | .error e' s => .error e' s

/-- `self.flush()` (:2255-2257). -/
def flush (env : Env σ) : M σ Unit := do
  let _ ← callM env (← getW).buffer "flush" []
  setW fun w => { w with telling := w.seekable }

/-- `self.closed` taken for truth (:2266-2268): `bool(self.buffer.closed)`. -/
def isClosed (env : Env σ) : M σ Bool := do
  let c ← gattr env (← getW).buffer "closed"
  truth env c

/-- `_set_decoded_chars(chars)` (:2320-2323). -/
def setDecoded (v : PV) : M σ Unit := setW fun w => { w with decoded := v, used := 0 }

/-- `_get_decoded_chars(n)` (:2325-2333). -/
def getDecoded (env : Env σ) (n : Option Nat) : M σ PV := do
  let w ← getW
  let offset := w.used
  let chars ← liftR (slice w.decoded offset (n.map (offset + ·)))
  let l ← plen env chars
  setW fun w => { w with used := w.used + l }
  pure chars

/-- `_rewind_decoded_chars(n)` (:2344-2348). -/
def rewindDecoded (n : Int) : M σ Unit := do
  let w ← getW
  if (w.used : Int) < n then raise "AssertionError" "rewind decoded_chars out of bounds"
  setW fun w => { w with used := ((w.used : Int) - n).toNat }

/-- `_get_decoder()` (:2309-2315). -/
def getDecoder (env : Env σ) : M σ PV := do
  let mk ← env.getIncDec (← getW).encoding
  let d ← pcall env mk [(← getW).errors] []
  let d ← if (← getW).readuniversal then env.nlDec d (← getW).readtranslate else pure d
  setW fun w => { w with decoder := d }
  pure d

/-- `_get_encoder()` (:2304-2307). -/
def getEncoder (env : Env σ) : M σ PV := do
  let mk ← env.getIncEnc (← getW).encoding
  let e ← pcall env mk [(← getW).errors] []
  setW fun w => { w with encoder := e }
  pure e

/-- `_read_chunk()` (:2350-2390). -/
def readChunk (env : Env σ) : M σ Bool := do
  -- :2360-2361
  if (← getW).decoder.isNone then raise "ValueError" "no decoder"
  -- :2363-2367 `if self._telling: dec_buffer, dec_flags = self._decoder.getstate()`
  let st ← if ← truth env (← getW).telling then do
      let g ← callM env (← getW).decoder "getstate" []
      let p ← liftR (unpack2 g)
      pure (some p)
    else pure Option.none
  -- :2372-2375
  let inputChunk ← if (← getW).hasRead1 then callM env (← getW).buffer "read1" [.int 2048]
    else callM env (← getW).buffer "read" [.int 2048]
  -- :2376 `eof = not input_chunk`
  let eof := !(← truth env inputChunk)
  -- :2377-2378
  let decoded ← callM env (← getW).decoder "decode" [inputChunk, .bool eof]
  setDecoded decoded
  -- :2379-2382
  if ← truth env decoded then
    let a ← plen env inputChunk
    let b ← plen env (← getW).decoded
    if b = 0 then raise "ZeroDivisionError" "division by zero"
    setW fun w => { w with b2c := dDiv a b }
  else setW fun w => { w with b2c := ⟨0, 0⟩ }
  -- :2384-2388 `self._snapshot = (dec_flags, dec_buffer + input_chunk)`
  if ← truth env (← getW).telling then
    match st with
    | Option.none =>
      raise "UnboundLocalError" "cannot access local variable 'dec_flags' where it is not associated with a value"
    | some (decBuffer, decFlags) =>
      let nx ← liftR (add decBuffer inputChunk)
      setW fun w => { w with snapshot := .tup [decFlags, nx] }
  -- :2390
  pure !eof

/-- `size` of `read`/`readline` (:2600-2607, :2641-2648): `None` is -1, else
`size.__index__()` (an `AttributeError` of the lookup is `TypeError(f"{size!r} is not an
integer")`; the call's answer is not checked here). -/
def sizeArg (env : Env σ) (size : PV) : M σ PV :=
  match size with
  | .none => pure (.int (-1))
  | .int i => pure (.int i)
  | .bool b => pure (.int (if b then 1 else 0))
  | o@(.obj _ _) => fun s =>
    match env.getattr o "__index__" s with
    | .error e s => if e.isa "AttributeError" then
        (do let r ← pyRepr env o; raise "TypeError" (r ++ " is not an integer")) s
      else .error e s
    | .ok f s => pcall env f [] [] s
  | v => do let r ← pyRepr env v; raise "TypeError" (r ++ " is not an integer")

/-- `self._checkReadable()` (IOBase, :444-449) with `readable()` (:2249-2250). -/
def checkReadable (env : Env σ) : M σ Unit := do
  let r ← callM env (← getW).buffer "readable" []
  if !(← truth env r) then raise "UnsupportedOperation" "File or stream is not readable."

/-- `while len(result) < size and not eof:` (:2624-2626), `fuel` iterations at most. -/
def readLoop (env : Env σ) (size : Nat) : Nat → PV → Bool → M σ PV
  | fuel, result, eof => do
    let l ← plen env result
    if l < size && !eof then
      match fuel with
      | 0 => throw fuelE
      | f + 1 =>
        let eof := !(← readChunk env)
        let more ← getDecoded env (some (size - l))
        let result ← liftR (add result more "+=")
        readLoop env size f result eof
    else pure result

/-- `read(size=None)` (:2597-2627). -/
def read (env : Env σ) (fuel : Nat) (size : PV) : M σ PV := do
  checkReadable env
  let size ← sizeArg env size
  -- :2608 `decoder = self._decoder or self._get_decoder()`
  let d := (← getW).decoder
  let decoder ← if ← truth env d then pure d else getDecoder env
  let sz ← liftR (cmpOperand size "<")
  if sz < 0 then
    let chunk ← callM env (← getW).buffer "read" []
    if chunk.isNone then raise "BlockingIOError" "Read returned None."
    let a ← getDecoded env Option.none
    let b ← callM env decoder "decode" [chunk] [("final", .bool true)]
    let result ← liftR (add a b)
    if !(← getW).snapshot.isNone then
      setDecoded (.str [])
      setW fun w => { w with snapshot := .none }
    pure result
  else
    let result ← getDecoded env (some sz.toNat)
    readLoop env sz.toNat fuel result false

/-- What one round of `readline`'s `while True:` (:2660-2722) ends with. -/
inductive LStep where
  /-- `break` with the line so far and `endpos` -/
  | brk (line : PV) (endpos : Int)
  /-- `return line` -/
  | ret (line : PV)
  /-- go round again with `line`, `start` -/
  | cont (line : PV) (start : Nat)

/-- The newline search of one round (:2661-2701): `some endpos` for a `break`, else the
new `start`. -/
def lineSearch (env : Env σ) (line : PV) (start : Nat) : M σ (Sum Int Nat) := do
  let w ← getW
  if w.readtranslate then
    let pos ← liftR (pyFind line (.str [10]) (some start))
    if pos ≥ 0 then pure (.inl (pos + 1)) else pure (.inr (← plen env line))
  else if w.readuniversal then
    let nlpos ← liftR (pyFind line (.str [10]) (some start))
    let crpos ← liftR (pyFind line (.str [13]) (some start))
    if crpos = -1 then
      if nlpos = -1 then pure (.inr (← plen env line)) else pure (.inl (nlpos + 1))
    else if nlpos = -1 then pure (.inl (crpos + 1))
    else if nlpos < crpos then pure (.inl (nlpos + 1))
    else if nlpos = crpos + 1 then pure (.inl (crpos + 2))
    else pure (.inl (crpos + 1))
  else
    let pos ← liftR (pyFind line w.readnl Option.none)
    if pos ≥ 0 then pure (.inl (pos + (← plen env (← getW).readnl))) else pure (.inr start)

/-- `while self._read_chunk(): if self._decoded_chars: break` (:2711-2713). -/
def chunkLoop (env : Env σ) : Nat → M σ Unit
  | 0 => throw fuelE
  | f + 1 => do
    if ← readChunk env then
      if ← truth env (← getW).decoded then pure () else chunkLoop env f
    else pure ()

/-- `readline`'s `while True:` (:2660-2722), `fuel` rounds and chunk reads at most. -/
def lineLoop (env : Env σ) (size : PV) : Nat → PV → Nat → M σ LStep
  | 0, _, _ => throw fuelE
  | f + 1, line, start => do
    match ← lineSearch env line start with
    | .inl endpos => pure (.brk line endpos)
    | .inr start =>
      -- :2703-2705 `if size >= 0 and len(line) >= size:`
      let sz ← liftR (cmpOperand size ">=")
      let full ← if sz ≥ 0 then do let l ← plen env line; pure (decide ((l : Int) ≥ sz)) else pure false
      if full then pure (.brk line sz) else
      chunkLoop env f
      if ← truth env (← getW).decoded then
        let more ← getDecoded env Option.none
        let line ← liftR (add line more "+=")
        lineLoop env size f line start
      else
        setDecoded (.str [])
        setW fun w => { w with snapshot := .none }
        pure (.ret line)

/-- `readline(size=None)` (:2638-2729). -/
def readline (env : Env σ) (fuel : Nat) (size : PV) : M σ PV := do
  if ← isClosed env then raise "ValueError" "read from closed file"
  let size ← sizeArg env size
  let line ← getDecoded env Option.none
  if !(← truth env (← getW).decoder) then discard (getDecoder env)
  match ← lineLoop env size fuel line 0 with
  | .ret l => pure l
  | .cont l _ => pure l
  | .brk line endpos =>
    -- :2724-2725
    let sz ← liftR (cmpOperand size ">=")
    let endpos := if sz ≥ 0 && endpos > sz then sz else endpos
    -- :2728-2729
    rewindDecoded ((← plen env line : Int) - endpos)
    liftR (slice line 0 (some endpos.toNat))

/-- `_pack_cookie(position, dec_flags, bytes_to_feed, need_eof, chars_to_skip)`
(:2392-2400), with `dec_flags` a value (its `<<` raises for a non-int). -/
def pack (position : Int) (decFlags : PV) (btf : Int) (needEof : Bool) (cts : Int) : R PV := do
  let d ← intOperand decFlags "<<"
  pure (.int (packCookie position d btf needEof cts))

/-- `while skip_bytes > 0: ... else: ...` of `tell` (:2446-2466); returns `skip_bytes`,
`dec_flags`, `chars_to_skip`. `fuel` bounds the rounds; `oof` is what running out gives
(`skipLoop` below: the model's `ModelFuel`). -/
def skipLoopG (env : Env σ) (oof : M σ (Int × PV × Int)) (decoder nextInput : PV) :
    Nat → Int → Int → PV → Int → M σ (Int × PV × Int)
  | fuel, sb, back, flags, cts =>
    if sb > 0 then
      match fuel with
      | 0 => oof
      | f + 1 => do
        let _ ← callM env decoder "setstate" [.tup [.bytes [], flags]]
        let dm ← gattr env decoder "decode"
        let arg ← liftR (slice nextInput 0 (some sb.toNat))
        let r ← pcall env dm [arg] []
        let n ← plen env r
        if (n : Int) ≤ cts then
          let g ← callM env decoder "getstate" []
          let (b, d) ← liftR (unpack2 g)
          if !(← truth env b) then pure (sb, d, cts - n)
          else
            let lb ← plen env b
            skipLoopG env oof decoder nextInput f (sb - lb) 1 flags cts
        else skipLoopG env oof decoder nextInput f (sb - back) (back * 2) flags cts
    else do
      let _ ← callM env decoder "setstate" [.tup [.bytes [], flags]]
      pure (0, flags, cts)

/-- The skip loop as `tell` runs it: out of fuel is `ModelFuel`. -/
def skipLoop (env : Env σ) (decoder nextInput : PV) : Nat → Int → Int → PV → Int → M σ (Int × PV × Int) :=
  skipLoopG env (throw fuelE) decoder nextInput

/-- `for i in range(skip_bytes, len(next_input)): ... else: ...` of `tell` (:2482-2500);
`i` is the index, `rem` the rounds left; returns the cookie fields. -/
def feedLoop (env : Env σ) (decoder nextInput : PV) :
    Nat → Nat → Int → PV → Int → Int → Int → M σ (Int × PV × Int × Bool × Int)
  | _, 0, startPos, startFlags, bytesFed, charsDecoded, cts => do
    let r ← callM env decoder "decode" [.bytes []] [("final", .bool true)]
    let l ← plen env r
    let charsDecoded := charsDecoded + l
    if charsDecoded < cts then raise "OSError" "can't reconstruct logical file position"
    pure (startPos, startFlags, bytesFed, true, cts)
  | i, rem + 1, startPos, startFlags, bytesFed, charsDecoded, cts => do
    let bytesFed := bytesFed + 1
    let dm ← gattr env decoder "decode"
    let arg ← liftR (slice nextInput i (some (i + 1)))
    let r ← pcall env dm [arg] []
    let l ← plen env r
    let charsDecoded := charsDecoded + l
    let g ← callM env decoder "getstate" []
    let (decBuffer, decFlags) ← liftR (unpack2 g)
    let safe := !(← truth env decBuffer) && decide (charsDecoded ≤ cts)
    let (startPos, cts, startFlags, bytesFed, charsDecoded) :=
      if safe then (startPos + bytesFed, cts - charsDecoded, decFlags, (0 : Int), (0 : Int))
      else (startPos, cts, startFlags, bytesFed, charsDecoded)
    if charsDecoded ≥ cts then pure (startPos, startFlags, bytesFed, false, cts)
    else feedLoop env decoder nextInput (i + 1) rem startPos startFlags bytesFed charsDecoded cts

/-- `tell()` (:2409-2506). `stall` is extra fuel for the rounds of the skip loop that do not
move (a `getstate()` buffer that is true with length 0); without such rounds it is never
used. -/
def tell (env : Env σ) (stall : Nat) : M σ PV := do
  -- :2410-2413
  if !(← truth env (← getW).seekable) then
    raise "UnsupportedOperation" "underlying stream is not seekable"
  if !(← truth env (← getW).telling) then raise "OSError" "telling position disabled by next() call"
  -- :2414-2416
  flush env
  let position ← callM env (← getW).buffer "tell" []
  let decoder := (← getW).decoder
  -- :2417-2421
  if decoder.isNone || (← getW).snapshot.isNone then
    if ← truth env (← getW).decoded then raise "AssertionError" "pending decoded text"
    pure position
  else
  -- :2424-2425
  let (decFlags, nextInput) ← liftR (unpack2 (← getW).snapshot)
  let ln ← plen env nextInput
  let position ← liftR (intOperand position "-=")
  let position := position - ln
  -- :2428-2431
  let cts := (← getW).used
  if cts = 0 then liftR (pack position decFlags 0 false 0) else
  -- :2435-2436
  let saved ← callM env decoder "getstate" []
  tryFin (do
    -- :2444-2446
    let sb ← liftR (truncMul (← getW).b2c cts)
    let ln2 ← plen env nextInput
    if !(sb ≤ ln2) then raise "AssertionError" ""
    let (sb, flags, cts) ← skipLoop env decoder nextInput (sb.toNat + stall) sb 1 decFlags (cts : Int)
    -- :2469-2473
    let startPos := position + sb
    if cts = 0 then liftR (pack startPos flags 0 false 0) else
    -- :2479-2500
    let ln3 ← plen env nextInput
    let (sp, sf, bf, ne, cts) ←
      feedLoop env decoder nextInput sb.toNat (ln3 - sb.toNat) startPos flags 0 0 cts
    -- :2503-2504
    liftR (pack sp sf bf ne cts))
    (do let _ ← callM env decoder "setstate" [saved]; pure ())

/-- `truncate(pos=None)` (:2508-2512). -/
def truncate (env : Env σ) (stall : Nat) (pos : PV) : M σ PV := do
  flush env
  let pos ← if pos.isNone then tell env stall else pure pos
  callM env (← getW).buffer "truncate" [pos]

/-- `_reset_encoder(position)` inside `seek` (:2523-2534). -/
def resetEncoder (env : Env σ) (position : PV) : M σ Unit := fun s =>
  -- `encoder = self._encoder or self._get_encoder()` under `except LookupError: pass`
  let body : M σ PV := do
    let e := (← getW).encoder
    if ← truth env e then pure e else getEncoder env
  match body s with
  | .error e s => if e.isa "LookupError" then .ok () s else .error e s
  | .ok enc s =>
    (if !position.eq0 then discard (callM env enc "setstate" [.int 0])
     else discard (callM env enc "reset" [])) s

/-- `seek(cookie, whence=0)` (:2522-2595). -/
def seek (env : Env σ) (stall : Nat) (cookie whence : PV) : M σ PV := do
  -- :2536-2539
  if ← isClosed env then raise "ValueError" "tell on closed file"
  if !(← truth env (← getW).seekable) then
    raise "UnsupportedOperation" "underlying stream is not seekable"
  -- :2540-2557
  let (cookie, whence) ← if whence.asInt == some 1 then do
      if !cookie.eq0 then raise "UnsupportedOperation" "can't do nonzero cur-relative seeks"
      let c ← tell env stall
      pure (c, PV.int 0)
    else pure (cookie, whence)
  if whence.asInt == some 2 then
    if !cookie.eq0 then raise "UnsupportedOperation" "can't do nonzero end-relative seeks"
    flush env
    let position ← callM env (← getW).buffer "seek" [.int 0, whence]
    setDecoded (.str [])
    setW fun w => { w with snapshot := .none }
    if ← truth env (← getW).decoder then
      discard (callM env (← getW).decoder "reset" [])
    resetEncoder env position
    pure position
  else
  -- :2558-2561
  if !(whence.asInt == some 0) then
    let r ← pyRepr env whence
    raise "ValueError" ("unsupported whence (" ++ r ++ ")")
  let c ← liftR (cmpOperand cookie "<")
  if c < 0 then
    let r ← pyRepr env cookie
    raise "ValueError" ("negative seek position " ++ r)
  flush env
  -- :2567-2568
  let (startPos, decFlags, btf, needEof, cts) := unpackCookie c
  -- :2571-2573
  let _ ← callM env (← getW).buffer "seek" [.int startPos]
  setDecoded (.str [])
  setW fun w => { w with snapshot := .none }
  -- :2576-2581
  let d0 ← if cookie.eq0 then truth env (← getW).decoder else pure false
  if cookie.eq0 && d0 then
    discard (callM env (← getW).decoder "reset" [])
  else if (← truth env (← getW).decoder) || decFlags != 0 || cts != 0 then
    let d := (← getW).decoder
    let d ← if ← truth env d then pure d else getDecoder env
    setW fun w => { w with decoder := d }
    let _ ← callM env (← getW).decoder "setstate" [.tup [.bytes [], .int decFlags]]
    setW fun w => { w with snapshot := .tup [.int decFlags, .bytes []] }
  -- :2583-2592
  if cts != 0 then
    let inputChunk ← callM env (← getW).buffer "read" [.int btf]
    let dec ← callM env (← getW).decoder "decode" [inputChunk, .bool needEof]
    setDecoded dec
    setW fun w => { w with snapshot := .tup [.int decFlags, inputChunk] }
    let l ← plen env (← getW).decoded
    if (l : Int) < cts then raise "OSError" "can't restore logical file position"
    setW fun w => { w with used := cts.toNat }
  -- :2594-2595
  resetEncoder env cookie
  pure cookie

end PyLean.PyIO.Txt

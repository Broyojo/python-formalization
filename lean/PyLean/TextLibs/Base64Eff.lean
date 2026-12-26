import PyLean.CoreLibs.Functools.Eff
import PyLean.TextLibs.BinasciiC
import PyLean.TextLibs.PathNtModel

/-!
The bodies of `Lib/base64.py` (CPython 3.15.2) as programs over the state that user code can see, in the manner of
CoreLibs/Misc/Types/Eff.lean.

An argument is any object (`Val`): `None`, a `bool`, `int`, `str` or `bytes` of exactly that type, given by its value,
or an object `obj r` of any other type, given by its identity. A `BWorld σ` says what the operations of this module do
with it. On an `obj` every operation is any function of the state: it can raise any exception, change anything, and give
another answer the next time. So a `__buffer__`, `__len__`, `__bool__`, `__index__`, `read` or `write` that raises or
changes another argument is inside the model; the bytes behind a buffer are read when the C loop runs, after every
argument was converted.

The codecs of `Modules/binascii.c` are those of `BinasciiC.lean`; here their clinic wrappers get the arguments as
objects, in the order of `Modules/clinic/binascii.c.h`.

Limits: releasing a buffer (`__release_buffer__`) is not an operation of the world, `import warnings` does not fail, and
`type(x).__name__` is a `str`. An alphabet of a decoder that is an instance of a subclass of `bytes` (only the `__radd__` of
an `altchars` can give one) hashes and compares as its bytes: `get_reverse_table` (`Modules/binascii.c:663-706`) looks it up
in a `dict`, so a `__hash__` or `__eq__` of its own would run there and could raise or pick another table.
-/

namespace PyLean.TextLibs.Base64

open PyLean PyLean.TextLibs.Binascii
open PyLean.CoreLibs.Functools.Eff (EM Ref raise tryE lift bind_run pure_run raise_run ite_run tryE_run lift_run)

/-- A Python object. -/
inductive Val where
  | none
  | bool (b : Bool)
  | int (n : Int)
  | str (cps : List Nat)
  | bytes (b : List Nat)
  | obj (r : Ref)
  deriving DecidableEq, Repr, Inhabited

/-- `type(v).__name__` of an exact built-in value. -/
def Val.tname : Val → String
  | .none => "NoneType"
  | .bool _ => "bool"
  | .int _ => "int"
  | .str _ => "str"
  | .bytes _ => "bytes"
  | .obj _ => ""

/-- The value is of an exact built-in type. -/
def Val.exact : Val → Bool
  | .obj _ => false
  | _ => true

def Val.isStrV : Val → Bool
  | .str _ => true
  | _ => false

def Val.isBytesV : Val → Bool
  | .bytes _ => true
  | _ => false

def Val.truthV : Val → Bool
  | .none => false
  | .bool b => b
  | .int n => n != 0
  | .str l | .bytes l => !l.isEmpty
  | .obj _ => false

/-- The value of an `int` or a `bool`. -/
def Val.intV : Val → Option Int
  | .int n => some n
  | .bool b => some (if b then 1 else 0)
  | _ => Option.none

/-- Code points as message text. -/
def txt (l : List Nat) : String := String.ofList (l.map Char.ofNat)

def cps (s : String) : List Nat := s.toList.map Char.toNat

/-- A buffer that a C function holds: the bytes of a `bytes` or an ASCII `str`, which never change, or the export `n` of
an object. -/
inductive Hdl where
  | fixed (b : List Nat)
  | ext (n : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- `bytes.maketrans(frm, to)`, kept as its two arguments. -/
abbrev Table := List Nat × List Nat

/-- What the operations of `Lib/base64.py` and of the clinic wrappers do. -/
structure BWorld (σ : Type) where
  /-- `isinstance(o, str)`, `isinstance(o, (bytes, bytearray))` and `isinstance(o, bytes)`. -/
  isStr : Val → EM σ Bool
  isBin : Val → EM σ Bool
  isBytes : Val → EM σ Bool
  /-- `o.encode('ascii')`. -/
  encodeAscii : Val → EM σ Val
  /-- `memoryview(o).tobytes()`, which is also `bytes(memoryview(o))`. -/
  tobytes : Val → EM σ (List Nat)
  /-- `m = memoryview(o)`: `m.format` and `m.ndim`. -/
  view : Val → EM σ (List Nat × Nat)
  /-- `o.__class__.__name__`. -/
  className : Val → EM σ (List Nat)
  len : Val → EM σ Int
  repr : Val → EM σ (List Nat)
  /-- `b in o`, for an `int` `b`. -/
  contains : Nat → Val → EM σ Bool
  /-- `o.translate(table)`, and `o.translate(None, delete=...)`. -/
  translate : Val → Table → EM σ Val
  delete : Val → List Nat → EM σ Val
  upper : Val → EM σ Val
  /-- `b + o`, for a `bytes` `b`. -/
  cat : List Nat → Val → EM σ Val
  /-- `bool(o)`, and the truth of `o < n`. -/
  truth : Val → EM σ Bool
  lt : Val → Int → EM σ Bool
  /-- `o // 2` and `-o`. -/
  half : Val → EM σ Val
  neg : Val → EM σ Val
  /-- `_PyNumber_Index(o)`. -/
  index : Val → EM σ Int
  /-- `PyObject_GetBuffer(o, PyBUF_SIMPLE)`, and the bytes behind the export `n`. -/
  buffer : Val → EM σ Hdl
  mem : Nat → σ → List Nat
  /-- The characters when `PyUnicode_Check(o)`, the bytes when `PyBytes_Check(o)`; both kinds never change. -/
  strData : Val → Option (List Nat)
  bytesData : Val → Option (List Nat)
  /-- `Py_TYPE(o)->tp_name`, cut to `n` bytes as `%.<n>s` does. -/
  tpName : Nat → Val → String
  /-- `warnings.warn(text, category, stacklevel=n)`. -/
  warn : String → String → Nat → EM σ Unit
  /-- `f.read(n)`, `f.readline()` and `f.write(x)`. -/
  read : Val → Int → EM σ Val
  readline : Val → EM σ Val
  write : Val → Val → EM σ Unit
  /-- `a += b`. -/
  iadd : Val → Val → EM σ Val
  /-- `isinstance(e, TypeError)` and `isinstance(e, UnicodeEncodeError)`. -/
  isTypeErr : PyExc → Bool
  isEncodeErr : PyExc → Bool
  isStr_v : ∀ v s, v.exact = true → isStr v s = (.ok v.isStrV, s)
  isBin_v : ∀ v s, v.exact = true → isBin v s = (.ok v.isBytesV, s)
  isBytes_v : ∀ v s, v.exact = true → isBytes v s = (.ok v.isBytesV, s)
  encode_str : ∀ l s, encodeAscii (.str l) s =
    (if l.all (· < 128) then .ok (.bytes l) else .error (.named "UnicodeEncodeError" "~"), s)
  tobytes_bytes : ∀ b s, tobytes (.bytes b) s = (.ok b, s)
  tobytes_v : ∀ v s, v.exact = true → v.isBytesV = false → tobytes v s =
    (.error (.typeError s!"memoryview: a bytes-like object is required, not '{v.tname}'"), s)
  view_bytes : ∀ b s, view (.bytes b) s = (.ok ([66], 1), s)
  view_v : ∀ v s, v.exact = true → v.isBytesV = false → view v s =
    (.error (.typeError s!"memoryview: a bytes-like object is required, not '{v.tname}'"), s)
  className_v : ∀ v s, v.exact = true → className v s = (.ok (cps v.tname), s)
  len_str : ∀ l s, len (.str l) s = (.ok l.length, s)
  len_bytes : ∀ l s, len (.bytes l) s = (.ok l.length, s)
  len_int : ∀ n s, len (.int n) s = (.error (.typeError "object of type 'int' has no len()"), s)
  repr_bytes : ∀ b s, repr (.bytes b) s = (.ok (Path.bytesReprNt b), s)
  repr_str : ∀ l s, repr (.str l) s = (.ok (UnicodeObj.unicodeRepr l), s)
  contains_bytes : ∀ n b s, contains n (.bytes b) s = (.ok (b.contains n), s)
  translate_bytes : ∀ b (t : Table) s, translate (.bytes b) t s = (.ok (.bytes (Binascii.translate t.1 t.2 b)), s)
  delete_bytes : ∀ b d s, delete (.bytes b) d s = (.ok (.bytes (b.filter fun c => !d.contains c)), s)
  upper_bytes : ∀ b s, upper (.bytes b) s = (.ok (.bytes (Binascii.upper b)), s)
  cat_bytes : ∀ a b s, cat a (.bytes b) s = (.ok (.bytes (a ++ b)), s)
  cat_str : ∀ a l s, cat a (.str l) s = (.error (.typeError "can't concat str to bytes"), s)
  truth_v : ∀ v s, v.exact = true → truth v s = (.ok v.truthV, s)
  lt_v : ∀ v n k s, v.intV = some n → lt v k s = (.ok (decide (n < k)), s)
  half_v : ∀ v n s, v.intV = some n → half v s = (.ok (.int (n / 2)), s)
  neg_int : ∀ n s, neg (.int n) s = (.ok (.int (-n)), s)
  index_int : ∀ v n s, v.intV = some n → index v s = (.ok n, s)
  index_v : ∀ v s, v.exact = true → v.intV = Option.none →
    index v s = (.error (.typeError s!"'{v.tname}' object cannot be interpreted as an integer"), s)
  buffer_bytes : ∀ b s, buffer (.bytes b) s = (.ok (.fixed b), s)
  buffer_v : ∀ v s, v.exact = true → v.isBytesV = false → buffer v s =
    (.error (.typeError s!"a bytes-like object is required, not '{v.tname}'"), s)
  strData_str : ∀ l, strData (.str l) = some l
  strData_v : ∀ v, v.exact = true → v.isStrV = false → strData v = Option.none
  bytesData_bytes : ∀ b, bytesData (.bytes b) = some b
  bytesData_v : ∀ v, v.exact = true → v.isBytesV = false → bytesData v = Option.none
  tpName_v : ∀ n v, 50 ≤ n → v.exact = true → tpName n v = v.tname
  iadd_bytes : ∀ a b s, iadd (.bytes a) (.bytes b) s = (.ok (.bytes (a ++ b)), s)
  type_isType : ∀ m, isTypeErr (.typeError m) = true
  encode_isEncode : ∀ m, isEncodeErr (.named "UnicodeEncodeError" m) = true

variable {σ α β : Type}

/-- The bytes a held buffer shows in the state `s`. -/
def BWorld.rd (W : BWorld σ) : Hdl → σ → List Nat
  | .fixed b, _ => b
  | .ext n, s => W.mem n s

/-- The C loop on the buffers as they are now. -/
def now (f : σ → Py α) : EM σ α := fun s => (f s, s)

theorem now_run (f : σ → Py α) (s : σ) : now f s = (f s, s) := rfl

/-! ### The clinic converters -/

def nonAscii : String := "string argument should contain only ASCII characters"

/-- `ascii_buffer_converter`, `Modules/binascii.c:428-455`: every exception of the buffer request is replaced. -/
def asciiBuf (W : BWorld σ) (v : Val) : EM σ Hdl :=
  match W.strData v with
  | some l => if l.all (· < 128) then pure (.fixed l) else raise (.valueError nonAscii)
  | none => tryE (W.buffer v) (fun _ => true)
      (raise (.typeError s!"argument should be bytes, buffer or ASCII string, not '{W.tpName 100 v}'"))

/-- `size_t`: `_PyLong_Size_t_Converter`, `Objects/longobject.c:1812-1836`. -/
def sizeE (W : BWorld σ) (v : Val) : EM σ Nat := do
  let n ← W.index v
  lift (sizeT n)

/-- An option of a call, evaluated by `f` only when it is given. -/
def optE (f : Val → EM σ α) : Option Val → EM σ (Option α)
  | none => pure none
  | some v => do let a ← f v; pure (some a)

/-- The type of a refused argument as `_PyArg_BadArgument` names it, `Python/getargs.c:663-670`: `None` for `None`, else
`%.50s` of the `tp_name`. -/
def BWorld.badName (W : BWorld σ) (v : Val) : String := if v = .none then "None" else W.tpName 50 v

/-- `alphabet: PyBytesObject` of a decoder. -/
def alphaE (W : BWorld σ) (fname : String) : Option Val → EM σ AlphaArg
  | none => pure .absent
  | some v =>
    match W.bytesData v with
    | some b => pure (.bytes b)
    | none => raise (.typeError s!"{fname}() argument 'alphabet' must be bytes, not {W.badName v}")

/-! ### The functions of `binascii` that `base64` calls; an option left out is `none` -/

def b2aBase64E (W : BWorld σ) (data : Val) (padded wrapcol newline alphabet : Option Val) : EM σ (List Nat) := do
  let d ← W.buffer data
  let p ← optE W.truth padded
  let w ← optE (sizeE W) wrapcol
  let n ← optE W.truth newline
  let a ← optE W.buffer alphabet
  now fun s => b2aB64 (.bytes (W.rd d s)) (p.getD true) (w.getD 0 : Nat) (n.getD true) (a.map fun a => .bytes (W.rd a s))

def a2bBase64E (W : BWorld σ) (data : Val) (strict padded alphabet ignorechars canonical : Option Val) :
    EM σ (List Nat) := do
  let d ← asciiBuf W data
  let m ← optE W.truth strict
  let p ← optE W.truth padded
  let a ← alphaE W "a2b_base64" alphabet
  let g ← optE W.buffer ignorechars
  let c ← optE W.truth canonical
  now fun s => a2bB64 (.bytes (W.rd d s)) m (p.getD true) a (g.map fun g => .bytes (W.rd g s)) (c.getD false)

def b2aBase32E (W : BWorld σ) (data : Val) (padded wrapcol alphabet : Option Val) : EM σ (List Nat) := do
  let d ← W.buffer data
  let p ← optE W.truth padded
  let w ← optE (sizeE W) wrapcol
  let a ← optE W.buffer alphabet
  now fun s => b2aB32 (.bytes (W.rd d s)) (p.getD true) (w.getD 0 : Nat) (a.map fun a => .bytes (W.rd a s))

def a2bBase32E (W : BWorld σ) (data : Val) (padded alphabet ignorechars canonical : Option Val) : EM σ (List Nat) := do
  let d ← asciiBuf W data
  let p ← optE W.truth padded
  let a ← alphaE W "a2b_base32" alphabet
  let g ← optE W.buffer ignorechars
  let c ← optE W.truth canonical
  now fun s => a2bB32 (.bytes (W.rd d s)) (p.getD true) a (.bytes ((g.map fun g => W.rd g s).getD [])) (c.getD false)

def b2aAscii85E (W : BWorld σ) (data : Val) (foldspaces wrapcol pad adobe : Option Val) : EM σ (List Nat) := do
  let d ← W.buffer data
  let f ← optE W.truth foldspaces
  let w ← optE (sizeE W) wrapcol
  let p ← optE W.truth pad
  let a ← optE W.truth adobe
  now fun s => b2aA85 (.bytes (W.rd d s)) (f.getD false) (w.getD 0 : Nat) (p.getD false) (a.getD false)

def a2bAscii85E (W : BWorld σ) (data : Val) (foldspaces adobe ignorechars canonical : Option Val) : EM σ (List Nat) := do
  let d ← asciiBuf W data
  let f ← optE W.truth foldspaces
  let a ← optE W.truth adobe
  let g ← optE W.buffer ignorechars
  let c ← optE W.truth canonical
  now fun s => a2bA85 (.bytes (W.rd d s)) (f.getD false) (a.getD false) (.bytes ((g.map fun g => W.rd g s).getD []))
    (c.getD false)

def b2aBase85E (W : BWorld σ) (data : Val) (pad wrapcol alphabet : Option Val) : EM σ (List Nat) := do
  let d ← W.buffer data
  let p ← optE W.truth pad
  let w ← optE (sizeE W) wrapcol
  let a ← optE W.buffer alphabet
  now fun s => b2aB85 (.bytes (W.rd d s)) (p.getD false) (w.getD 0 : Nat) (a.map fun a => .bytes (W.rd a s))

def a2bBase85E (W : BWorld σ) (data : Val) (alphabet ignorechars canonical : Option Val) : EM σ (List Nat) := do
  let d ← asciiBuf W data
  let a ← alphaE W "a2b_base85" alphabet
  let g ← optE W.buffer ignorechars
  let c ← optE W.truth canonical
  now fun s => a2bB85 (.bytes (W.rd d s)) a (.bytes ((g.map fun g => W.rd g s).getD [])) (c.getD false)

/-- `Py_ssize_t`: `_PyNumber_Index`, then `PyLong_AsSsize_t`. -/
def ssizeE (W : BWorld σ) (v : Val) : EM σ Int := do
  let n ← W.index v
  if n < -(2 ^ 63) ∨ n > 2 ^ 63 - 1 then raise (.overflowError "Python int too large to convert to C ssize_t")
  else pure n

/-- `binascii.hexlify(data)`, and `binascii.hexlify(data, bytes_per_sep=k, sep=b'\n')`. -/
def hexlifyE (W : BWorld σ) (data : Val) (sepBy : Option Val) : EM σ (List Nat) := do
  let d ← W.buffer data
  let k ← optE (ssizeE W) sepBy
  now fun s => match k with
    | none => strhexBytes (W.rd d s) .absent 1
    | some k => strhexBytes (W.rd d s) (.bytes [10]) k

def unhexlifyE (W : BWorld σ) (data ignorechars : Val) : EM σ (List Nat) := do
  let d ← asciiBuf W data
  let g ← W.buffer ignorechars
  now fun s => a2bHexI (.bytes (W.rd d s)) (.bytes (W.rd g s))

/-! ### `Lib/base64.py` -/

/-- `_bytes_from_decode_data`, `Lib/base64.py:32-44`. -/
def bytesFromDecode (W : BWorld σ) (v : Val) : EM σ Val := do
  if ← W.isStr v then
    tryE (W.encodeAscii v) W.isEncodeErr (raise (.valueError nonAscii))
  else if ← W.isBin v then return v
  else tryE (do let b ← W.tobytes v; pure (.bytes b)) W.isTypeErr (do
    let n ← W.className v
    raise (.typeError
      s!"argument should be a bytes-like object or ASCII string, not {txt (UnicodeObj.unicodeRepr n)}"))

/-- `raise ValueError(f'invalid altchars: {altchars!r}')`. -/
def badAltchars (W : BWorld σ) (alt : Val) : EM σ α := do
  let r ← W.repr alt
  raise (.valueError s!"invalid altchars: {txt r}")

/-- `b64encode`, `Lib/base64.py:49-67`. -/
def b64encodeE (W : BWorld σ) (s : Val) (altchars padded wrapcol : Option Val) : EM σ (List Nat) := do
  let alt := altchars.getD .none
  let padded := padded.getD (.bool true)
  let wrapcol := wrapcol.getD (.int 0)
  if alt ≠ .none then
    let n ← W.len alt
    if n ≠ 2 then badAltchars W alt
    else
      let alphabet ← W.cat (b64Alpha.take 62) alt
      b2aBase64E W s (some padded) (some wrapcol) (some (.bool false)) (some alphabet)
  else b2aBase64E W s (some padded) (some wrapcol) (some (.bool false)) none

/-- `for b in b'+/': if b not in altchars and b in s: badchar = b; break`, `Lib/base64.py:103-107`, and without
`altchars` the scan of `urlsafe_b64decode`, `:181-185`. -/
def badcharE (W : BWorld σ) (alt : Option Val) (s : Val) : List Nat → EM σ (Option Nat)
  | [] => pure none
  | b :: bs => do
    let covered ← optE (W.contains b) alt
    if covered = some true then badcharE W alt s bs
    else if ← W.contains b s then return some b
    else badcharE W alt s bs

/-- `bytes.maketrans(frm, to)`: both buffers are taken, `frm` first. -/
def maketransE (W : BWorld σ) (frm to : Val) : EM σ Table := do
  let f ← W.buffer frm
  let t ← W.buffer to
  now fun s =>
    if (W.rd f s).length ≠ (W.rd t s).length then .error (.valueError "maketrans arguments must have same length")
    else .ok (W.rd f s, W.rd t s)

/-- `{chr(badchar)!a}`, for `+` and `/`. -/
def quoted (b : Nat) : String := txt [39, b, 39]

/-- The two warnings of `b64decode`, `Lib/base64.py:119-131`. -/
def b64WarnE (W : BWorld σ) (badchar : Nat) (alt validate : Val) : EM σ Unit := do
  if ← W.truth validate then
    let r ← W.repr alt
    W.warn "DeprecationWarning" ("invalid character " ++ quoted badchar ++ " in Base64 data with altchars=" ++ txt r ++
      " and validate=True will be an error in future Python versions") 2
  else
    let r ← W.repr alt
    W.warn "FutureWarning" ("invalid character " ++ quoted badchar ++ " in Base64 data with altchars=" ++ txt r ++
      " and validate=False will be discarded in future Python versions") 2

/-- `if badchar is not None: warn`, then `return result`, `Lib/base64.py:117-132`. -/
def b64FinishE (W : BWorld σ) (alt validate : Val) (result : List Nat) : Option Nat → EM σ (List Nat)
  | none => pure result
  | some b => do b64WarnE W b alt validate; pure result

/-- `b64decode`, `Lib/base64.py:70-132`. `validate` and `ignorechars` are `none` when not specified. -/
def b64decodeE (W : BWorld σ) (s0 : Val) (altchars validate padded ignorechars canonical : Option Val) :
    EM σ (List Nat) := do
  let altchars := altchars.getD .none
  let padded := padded.getD (.bool true)
  let canonical := canonical.getD (.bool false)
  let s ← bytesFromDecode W s0
  let validate := validate.getD (.bool ignorechars.isSome)
  if altchars ≠ .none then
    let alt ← bytesFromDecode W altchars
    let n ← W.len alt
    if n ≠ 2 then badAltchars W alt
    else match ignorechars with
      | none => do
        let badchar ← badcharE W (some alt) s [43, 47]
        let t ← maketransE W alt (.bytes [43, 47])
        let s ← W.translate s t
        let result ← a2bBase64E W s (some validate) (some padded) none (some (.bytes [])) (some canonical)
        b64FinishE W alt validate result badchar
      | some g => do
        let alphabet ← W.cat (b64Alpha.take 62) alt
        a2bBase64E W s (some validate) (some padded) (some alphabet) (some g) (some canonical)
  else a2bBase64E W s (some validate) (some padded) none (some (ignorechars.getD (.bytes []))) (some canonical)

/-- `standard_b64encode`, `Lib/base64.py:135-140`. -/
def standardB64encodeE (W : BWorld σ) (s : Val) : EM σ (List Nat) := b64encodeE W s none none none

/-- `standard_b64decode`, `Lib/base64.py:142-150`. -/
def standardB64decodeE (W : BWorld σ) (s : Val) : EM σ (List Nat) := b64decodeE W s none none none none none

/-- `urlsafe_b64encode`, `Lib/base64.py:155-165`. -/
def urlsafeB64encodeE (W : BWorld σ) (s : Val) (padded : Option Val) : EM σ (List Nat) :=
  b2aBase64E W s (some (padded.getD (.bool true))) none (some (.bool false)) (some (.bytes urlAlpha))

/-- `if badchar is not None: warn`, then `return result`, `Lib/base64.py:188-193`. -/
def urlFinishE (W : BWorld σ) (result : List Nat) : Option Nat → EM σ (List Nat)
  | none => pure result
  | some b => do
    W.warn "FutureWarning" ("invalid character " ++ quoted b ++ " in URL-safe Base64 data will be discarded in future Python versions") 2
    pure result

/-- `urlsafe_b64decode`, `Lib/base64.py:167-193`. -/
def urlsafeB64decodeE (W : BWorld σ) (s0 : Val) (padded : Option Val) : EM σ (List Nat) := do
  let s ← bytesFromDecode W s0
  let badchar ← badcharE W none s [43, 47]
  let s ← W.translate s ([45, 95], [43, 47])
  let result ← a2bBase64E W s (some (.bool false)) (some (padded.getD (.bool false))) none none none
  urlFinishE W result badchar

/-- `b32encode`, `Lib/base64.py:231-232`. -/
def b32encodeE (W : BWorld σ) (s : Val) (padded wrapcol : Option Val) : EM σ (List Nat) :=
  b2aBase32E W s (some (padded.getD (.bool true))) (some (wrapcol.getD (.int 0))) none

/-- `b32hexencode`, `Lib/base64.py:251-253`. -/
def b32hexencodeE (W : BWorld σ) (s : Val) (padded wrapcol : Option Val) : EM σ (List Nat) :=
  b2aBase32E W s (some (padded.getD (.bool true))) (some (wrapcol.getD (.int 0))) (some (.bytes b32hexAlpha))

/-- `if casefold: s = s.upper()`. -/
def casefoldE (W : BWorld σ) (casefold s : Val) : EM σ Val := do
  if ← W.truth casefold then W.upper s else return s

/-- `b32decode`, `Lib/base64.py:235-247`. -/
def b32decodeE (W : BWorld σ) (s0 : Val) (casefold map01 padded ignorechars canonical : Option Val) :
    EM σ (List Nat) := do
  let map01 := map01.getD .none
  let s ← bytesFromDecode W s0
  let s ← if map01 ≠ .none then do
      let m ← bytesFromDecode W map01
      let to ← W.cat [79] m
      let t ← maketransE W (.bytes [48, 49]) to
      W.translate s t
    else pure s
  let s ← casefoldE W (casefold.getD (.bool false)) s
  a2bBase32E W s (some (padded.getD (.bool true))) none (some (ignorechars.getD (.bytes [])))
    (some (canonical.getD (.bool false)))

/-- `b32hexdecode`, `Lib/base64.py:256-264`. -/
def b32hexdecodeE (W : BWorld σ) (s0 : Val) (casefold padded ignorechars canonical : Option Val) :
    EM σ (List Nat) := do
  let s ← bytesFromDecode W s0
  let s ← casefoldE W (casefold.getD (.bool false)) s
  a2bBase32E W s (some (padded.getD (.bool true))) (some (.bytes b32hexAlpha)) (some (ignorechars.getD (.bytes [])))
    (some (canonical.getD (.bool false)))

/-- `b16encode`, `Lib/base64.py:272-284`. `upper` is that of an exact `bytes`. -/
def b16encodeE (W : BWorld σ) (s : Val) (wrapcol : Option Val) : EM σ (List Nat) := do
  let wrapcol := wrapcol.getD (.int 0)
  if !(← W.truth wrapcol) then
    let r ← hexlifyE W s none
    return Binascii.upper r
  else if ← W.lt wrapcol 0 then raise (.valueError "Negative wrapcol")
  else do
    let small ← W.lt wrapcol 2
    let h ← W.half (if small then .int 2 else wrapcol)
    let k ← W.neg h
    let r ← hexlifyE W s (some k)
    return Binascii.upper r

/-- `for b in b'abcdef': if b in s and b not in ignorechars: raise ...`, `Lib/base64.py:304-306`. -/
def lowerScanE (W : BWorld σ) (s ig : Val) : List Nat → EM σ Unit
  | [] => pure ()
  | b :: bs => do
    if ← W.contains b s then
      if ← W.contains b ig then lowerScanE W s ig bs
      else raise (err "Non-base16 digit found")
    else lowerScanE W s ig bs

def abcdef : List Nat := [97, 98, 99, 100, 101, 102]

/-- `b16decode`, `Lib/base64.py:287-308`. -/
def b16decodeE (W : BWorld σ) (s0 : Val) (casefold ignorechars : Option Val) : EM σ (List Nat) := do
  let ig := ignorechars.getD (.bytes [])
  if ← W.truth (casefold.getD (.bool false)) then unhexlifyE W s0 ig
  else do
    let s ← bytesFromDecode W s0
    let ig ← if ← W.isBytes ig then pure ig else do let b ← W.tobytes ig; pure (.bytes b)
    lowerScanE W s ig abcdef
    let s ← W.delete s abcdef
    unhexlifyE W s ig

/-- `a85encode`, `Lib/base64.py:313-334`. -/
def a85encodeE (W : BWorld σ) (b : Val) (foldspaces wrapcol pad adobe : Option Val) : EM σ (List Nat) :=
  b2aAscii85E W b (some (foldspaces.getD (.bool false))) (some (wrapcol.getD (.int 0))) (some (pad.getD (.bool false)))
    (some (adobe.getD (.bool false)))

/-- `a85decode`, `Lib/base64.py:336-359`. -/
def a85decodeE (W : BWorld σ) (b : Val) (foldspaces adobe ignorechars canonical : Option Val) : EM σ (List Nat) :=
  a2bAscii85E W b (some (foldspaces.getD (.bool false))) (some (adobe.getD (.bool false)))
    (some (ignorechars.getD (.bytes a85Ignore))) (some (canonical.getD (.bool false)))

/-- `b85encode`, `Lib/base64.py:361-372`. -/
def b85encodeE (W : BWorld σ) (b : Val) (pad wrapcol : Option Val) : EM σ (List Nat) :=
  b2aBase85E W b (some (pad.getD (.bool false))) (some (wrapcol.getD (.int 0))) none

/-- `b85decode`, `Lib/base64.py:374-382`. -/
def b85decodeE (W : BWorld σ) (b : Val) (ignorechars canonical : Option Val) : EM σ (List Nat) :=
  a2bBase85E W b none (some (ignorechars.getD (.bytes []))) (some (canonical.getD (.bool false)))

/-- `z85encode`, `Lib/base64.py:384-396`. -/
def z85encodeE (W : BWorld σ) (s : Val) (pad wrapcol : Option Val) : EM σ (List Nat) :=
  b2aBase85E W s (some (pad.getD (.bool false))) (some (wrapcol.getD (.int 0))) (some (.bytes z85Alpha))

/-- `z85decode`, `Lib/base64.py:398-406`. -/
def z85decodeE (W : BWorld σ) (s : Val) (ignorechars canonical : Option Val) : EM σ (List Nat) :=
  a2bBase85E W s (some (.bytes z85Alpha)) (some (ignorechars.getD (.bytes []))) (some (canonical.getD (.bool false)))

/-! ### The legacy interface -/

/-- `while`: a pass gives the variables of the next one, or the value the loop ends with. -/
def whileE (pass : β → EM σ (β ⊕ α)) : Nat → β → EM σ α
  | 0, _ => raise .modelFuel
  | fuel + 1, b => do
    match ← pass b with
    | .inl b => whileE pass fuel b
    | .inr a => pure a

/-- A pass of `while len(s) < MAXBINSIZE and (ns := input.read(MAXBINSIZE-len(s))): s += ns`, `Lib/base64.py:418-419`.
`len(s)` is called twice. -/
def fillPass (W : BWorld σ) (input s : Val) : EM σ (Val ⊕ Val) := do
  let n ← W.len s
  if n < 57 then
    let n ← W.len s
    let ns ← W.read input (57 - n)
    if ← W.truth ns then
      let s ← W.iadd s ns
      return .inl s
    else return .inr s
  else return .inr s

/-- A pass of the outer loop of `encode`, `Lib/base64.py:417-421`. -/
def encodePass (W : BWorld σ) (fuel : Nat) (input output : Val) (_ : Unit) : EM σ (Unit ⊕ Unit) := do
  let s ← W.read input 57
  if ← W.truth s then
    let s ← whileE (fillPass W input) fuel s
    let line ← b2aBase64E W s none none none none
    W.write output (.bytes line)
    return .inl ()
  else return .inr ()

/-- `encode`, `Lib/base64.py:415-421`. -/
def encodeE (W : BWorld σ) (fuel : Nat) (input output : Val) : EM σ Unit := whileE (encodePass W fuel input output) fuel ()

/-- A pass of the loop of `decode`, `Lib/base64.py:426-428`. -/
def decodePass (W : BWorld σ) (input output : Val) (_ : Unit) : EM σ (Unit ⊕ Unit) := do
  let line ← W.readline input
  if ← W.truth line then
    let s ← a2bBase64E W line none none none none none
    W.write output (.bytes s)
    return .inl ()
  else return .inr ()

/-- `decode`, `Lib/base64.py:424-428`. -/
def decodeE (W : BWorld σ) (fuel : Nat) (input output : Val) : EM σ Unit := whileE (decodePass W input output) fuel ()

/-- `_input_type_check`, `Lib/base64.py:430-443`. -/
def inputTypeCheckE (W : BWorld σ) (s : Val) : EM σ Unit := do
  let m ← tryE (W.view s) W.isTypeErr (do
    let n ← W.className s
    raise (.typeError s!"expected bytes-like object, not {txt n}"))
  if m.1 ∉ [[99], [98], [66]] then
    let n ← W.className s
    raise (.typeError s!"expected single byte elements, not {txt (UnicodeObj.unicodeRepr m.1)} from {txt n}")
  else if m.2 ≠ 1 then
    let n ← W.className s
    raise (.typeError s!"expected 1-D data, not {m.2}-D data from {txt n}")
  else pure ()

/-- `encodebytes`, `Lib/base64.py:446-453`. -/
def encodebytesE (W : BWorld σ) (s : Val) : EM σ (List Nat) := do
  inputTypeCheckE W s
  let result ← b2aBase64E W s none (some (.int 76)) none none
  if result = [10] then return [] else return result

/-- `decodebytes`, `Lib/base64.py:456-459`. -/
def decodebytesE (W : BWorld σ) (s : Val) : EM σ (List Nat) := do
  inputTypeCheckE W s
  a2bBase64E W s none none none none none

end PyLean.TextLibs.Base64

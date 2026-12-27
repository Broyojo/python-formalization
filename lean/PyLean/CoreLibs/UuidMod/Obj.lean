import PyLean.CoreLibs.UuidMod.Bits
import PyLean.LongObj.PylongInt
import PyLean.Datetime.IsoPy

/-! The class `UUID` of Lib/uuid.py, :114-421, CPython 3.15.2. -/

namespace PyLean.CoreLibs.UuidMod

open PyLean PyLean.CoreLibs.Cli

/-- `SafeUUID`, :94-98. -/
inductive Safe where | safe | notSafe | unknown
  deriving DecidableEq, Repr
def Safe.value : Safe → Option Int | .safe => some 0 | .notSafe => some (-1) | .unknown => none
def showOpt : Option Int → String | none => "None" | some n => toString n
/-- `SafeUUID(v)` for an int or None. -/
def Safe.of (v : Option Int) : Py Safe :=
  if v = some 0 then .ok .safe else if v = some (-1) then .ok .notSafe else if v = none then .ok .unknown
  else .error (.valueError (showOpt v ++ " is not a valid SafeUUID"))
structure UUID where
  int : Int
  safe : Safe
  deriving DecidableEq, Repr

/-- `_UINT_128_MAX`, :101. -/
def intMax : Nat := (1 <<< 128) - 1
/-- `_RFC_4122_CLEARFLAGS_MASK` is `~clearFlags`, :103. -/
def clearFlags : Nat := (0xf000 <<< 64) ||| (0xc000 <<< 48)
/-- `_RFC_4122_VERSION_n_FLAGS`, :105-111. -/
def flags (n : Nat) : Nat := (n <<< 76) ||| (0x8000 <<< 48)

/-! ### `__init__` -/

/-- An argument for `bytes`: an instance of bytes, or anything else, with what its `len()` and `repr()` are. -/
inductive BArg where
  | bytes (b : Bytes)
  | other (len : Py Nat) (repr : Py String)
def BArg.len : BArg → Py Nat | .bytes b => .ok b.length | .other l _ => l
/-- `assert isinstance(b, bytes_), repr(b)`. -/
def BArg.get : BArg → Py Bytes | .bytes b => .ok b | .other _ r => do let r ← r; .error (.assertionError r)
structure Args where
  hex : Option PStr := none
  bytes : Option BArg := none
  bytesLe : Option BArg := none
  fields : Option (List Int) := none
  int : Option Int := none
  version : Option Int := none
  safe : Safe := .unknown
def Args.given (a : Args) : Nat := (if a.hex.isSome then 1 else 0) + (if a.bytes.isSome then 1 else 0) + (if a.bytesLe.isSome then 1 else 0) +
  (if a.fields.isSome then 1 else 0) + (if a.int.isSome then 1 else 0)

/-- `s.replace(p, '')` for a `p` that is not empty: from the left, each occurrence after the end of the one before. The number is what is still to be skipped. -/
def removeGo (p : PStr) : Nat → PStr → PStr
  | _, [] => []
  | k + 1, _ :: s => removeGo p k s
  | 0, c :: s => if p.isPrefixOf (c :: s) then removeGo p (p.length - 1) s else c :: removeGo p 0 s
def remove (p s : PStr) : PStr := removeGo p 0 s
/-- `s.strip('{}')`. -/
def stripBraces (s : PStr) : PStr :=
  let b (c : Nat) : Bool := c = 123 || c = 125
  ((s.dropWhile b).reverse.dropWhile b).reverse
/-- :216-217. -/
def cleanHex (s : PStr) : PStr := remove (cs "-") (stripBraces (remove (cs "uuid:") (remove (cs "urn:") s)))
def ofStr (s : PStr) : String := String.ofList (s.map Char.ofNat)
/-- The ValueError of `int(s, 16)`, Objects/longobject.c: at most 200 characters of the repr. -/
def msgLiteral (s : PStr) : String := "invalid literal for int() with base 16: " ++ ofStr ((UnicodeObj.unicodeRepr s).take 200)
/-- `int(s, 16)` for a str. There is no limit for the digits to this base, so every error is that one. -/
def hexInt (s : PStr) : Py Int := match LongObj.intOfStr 4300 s 16 with | .ok n => .ok n.toInt | .error _ => .error (.valueError (msgLiteral s))
/-- `b[4-1::-1] + b[6-1:4-1:-1] + b[8-1:6-1:-1] + b[8:]`, for at least 8 bytes. -/
def swapLe (b : Bytes) : Bytes := (b.take 4).reverse ++ ((b.drop 4).take 2).reverse ++ ((b.drop 6).take 2).reverse ++ b.drop 8
def msgCount : String := "one of the hex, bytes, bytes_le, fields, or int arguments must be given"
def msgRange : String := "int is out of range (need a 128-bit value)"
/-- `if not 0 <= v < (1 << w): raise ValueError(msg)`. -/
def inWidth (v : Int) (w : Nat) (msg : String) : Py Unit := if ¬ (0 ≤ v ∧ v < 2 ^ w) then .error (.valueError msg) else .ok ()
/-- :234-252. -/
def fieldsInt : List Int → Py Int
  | [low, mid, hi, chv, cl, node] => do
    inWidth low 32 "field 1 out of range (need a 32-bit value)"
    inWidth mid 16 "field 2 out of range (need a 16-bit value)"
    inWidth hi 16 "field 3 out of range (need a 16-bit value)"
    inWidth chv 8 "field 4 out of range (need an 8-bit value)"
    inWidth cl 8 "field 5 out of range (need an 8-bit value)"
    inWidth node 48 "field 6 out of range (need a 48-bit value)"
    let clock := (chv.toNat <<< 8) ||| cl.toNat
    return ((((low.toNat <<< 96) ||| (mid.toNat <<< 80)) ||| (hi.toNat <<< 64)) ||| (clock <<< 48)) ||| node.toNat
  | _ => .error (.valueError "fields is not a 6-tuple")
/-- :213-252, the int of the argument that is given. -/
def argInt (a : Args) : Py Int :=
  match a.int, a.hex, a.bytesLe, a.bytes, a.fields with
  | some v, _, _, _, _ => .ok v
  | none, some h, _, _, _ => do
    let h := cleanHex h
    if h.length ≠ 32 then .error (.valueError "badly formed hexadecimal UUID string") else hexInt h
  | none, none, some b, _, _ => do
    if (← b.len) ≠ 16 then .error (.valueError "bytes_le is not a 16-char string") else do
      let b ← b.get
      return fromBytes (swapLe b)
  | none, none, none, some b, _ => do
    if (← b.len) ≠ 16 then .error (.valueError "bytes is not a 16-char string") else do
      let b ← b.get
      return fromBytes b
  | none, none, none, none, some f => fieldsInt f
  | none, none, none, none, none => .error (.assertionError "")
/-- `UUID.__init__`, :178-265. -/
def init (a : Args) : Py UUID := do
  if a.given ≠ 1 then .error (.typeError msgCount) else do
    let v ← argInt a
    if ¬ (0 ≤ v ∧ v ≤ intMax) then .error (.valueError msgRange)
    else match a.version with
      | none => return ⟨v, a.safe⟩
      | some n =>
        if ¬ (1 ≤ n ∧ n ≤ 8) then .error (.valueError "illegal version number")
        else return ⟨((andNot v.toNat clearFlags ||| 0x8000000000000000) ||| (n.toNat <<< 76) : Nat), a.safe⟩
/-- `UUID._from_int`, :268-274. -/
def fromInt (v : Int) : Py UUID := if 0 ≤ v ∧ v ≤ intMax then .ok ⟨v, .unknown⟩ else .error (.assertionError (toString v))

/-! ### State, comparisons -/

/-- The dict of `__getstate__`; `is_safe` may be missing. -/
structure State where
  int : Option Int
  safe : Option (Option Int) := none
  deriving DecidableEq, Repr
/-- :276-282. -/
def getState (u : UUID) : State := { int := some u.int, safe := if u.safe ≠ .unknown then some u.safe.value else none }
/-- `__setstate__`, :284-289, on an object whose slots may be unset: the outcome and the slots. -/
def setState (s : State) (o : Option Int × Option Safe) : Py Unit × (Option Int × Option Safe) :=
  match s.int with
  | none => (.error (.keyError "'int'"), o)
  | some n => match (match s.safe with | some v => Safe.of v | none => .ok .unknown) with
    | .ok f => (.ok (), (some n, some f))
    | .error e => (.error e, (some n, o.2))
/-- The comparisons, :291-317: the other object is a UUID or anything else; `none` is NotImplemented. -/
def cmp (op : Int → Int → Bool) (u : UUID) (o : Option UUID) : Option Bool := match o with | some o => some (op u.int o.int) | none => none
def eq := cmp (fun a b => decide (a = b))
def lt := cmp (fun a b => decide (a < b))
def gt := cmp (fun a b => decide (a > b))
def le := cmp (fun a b => decide (a ≤ b))
def ge := cmp (fun a b => decide (a ≥ b))
/-- `hash(n)` of an int: the remainder by 2**61 - 1 with the sign of `n`, and -2 for -1. -/
def intHash (n : Int) : Int := let h := n.sign * (n.natAbs % (2 ^ 61 - 1) : Nat); if h = -1 then -2 else h
def hash (u : UUID) : Int := intHash u.int
def toInt (u : UUID) : Int := u.int
def setAttr (_ : UUID) (_ : String) : Py Unit := .error (.typeError "UUID objects are immutable")

/-! ### Properties -/

/-- `n.to_bytes(16)`. -/
def toBytes16 (n : Int) : Py Bytes :=
  if n < 0 then .error (.overflowError "can't convert negative int to unsigned")
  else if n.toNat ≥ 256 ^ 16 then .error (.overflowError "int too big to convert") else .ok (beBytes 16 n.toNat)
def bytes (u : UUID) : Py Bytes := toBytes16 u.int
def bytesLe (u : UUID) : Py Bytes := do return swapLe (← bytes u)
def hexDigit (n : Nat) : Nat := if n < 10 then 48 + n else 87 + n
/-- `b.hex()`. -/
def hexText (b : Bytes) : PStr := b.flatMap fun c => [hexDigit (c.toNat / 16), hexDigit (c.toNat % 16)]
def hex (u : UUID) : Py PStr := do return hexText (← bytes u)
/-- :331-333. -/
def str (u : UUID) : Py PStr := do
  let x ← hex u
  return x.take 8 ++ cs "-" ++ (x.drop 8).take 4 ++ cs "-" ++ (x.drop 12).take 4 ++ cs "-" ++ (x.drop 16).take 4 ++ cs "-" ++ x.drop 20
def urn (u : UUID) : Py PStr := do return cs "urn:uuid:" ++ (← str u)
/-- :325-326. -/
def repr (cls : PStr) (u : UUID) : Py PStr := do return cls ++ cs "(" ++ UnicodeObj.unicodeRepr (← str u) ++ cs ")"
def timeLow (u : UUID) : Int := u.int >>> 96
def timeMid (u : UUID) : Int := band (u.int >>> 80) 0xffff
def timeHiVersion (u : UUID) : Int := band (u.int >>> 64) 0xffff
def clockSeqHiVariant (u : UUID) : Int := band (u.int >>> 56) 0xff
def clockSeqLow (u : UUID) : Int := band (u.int >>> 48) 0xff
def node (u : UUID) : Int := band u.int 0xffffffffffff
def fields (u : UUID) : List Int := [timeLow u, timeMid u, timeHiVersion u, clockSeqHiVariant u, clockSeqLow u, node u]
/-- :390-392. The operands are not negative. -/
def clockSeq (u : UUID) : Int := ((band (clockSeqHiVariant u) 0x3f) <<< 8) ||| (clockSeqLow u).toNat
inductive Variant where | ncs | rfc | microsoft | future
  deriving DecidableEq, Repr
/-- :86-88. -/
def Variant.text : Variant → String
  | .ncs => "reserved for NCS compatibility" | .rfc => "specified in RFC 4122"
  | .microsoft => "reserved for Microsoft compatibility" | .future => "reserved for future definition"
/-- :407-415. -/
def variant (u : UUID) : Variant :=
  if band u.int (0x8000 <<< 48) = 0 then .ncs
  else if band u.int (0x4000 <<< 48) = 0 then .rfc
  else if band u.int (0x2000 <<< 48) = 0 then .microsoft else .future
/-- :418-421. -/
def version (u : UUID) : Option Int := if variant u = .rfc then some (band (u.int >>> 76) 0xf) else none
/-- `x | m` for an int `x` and `m >= 0`. -/
def bor : Int → Nat → Int
  | .ofNat a, m => .ofNat (a ||| m)
  | .negSucc n, m => .negSucc (andNot n m)
/-- :371-387. `|` has its operands exchanged where the last one can be negative. -/
def time (u : UUID) : Int :=
  if version u = some 6 then
    let hi := u.int >>> 96
    let lo := band (u.int >>> 64) 0x0fff
    bor (bor (hi <<< 28) ((timeMid u).toNat <<< 12)) lo
  else if version u = some 7 then u.int >>> 80
  else
    let hi := band (u.int >>> 64) 0x0fff
    let lo := u.int >>> 96
    bor lo ((hi <<< 48) ||| ((timeMid u).toNat <<< 32))
end PyLean.CoreLibs.UuidMod

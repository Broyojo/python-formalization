import PyLean.TextLibs.Sh.Base
import PyLean.TextLibs.Zf.Base
import PyLean.Binary64.Model

/-!
Lib/tarfile.py:156-289, CPython 3.15.2: the helpers for the fields of a header, for copies of data, and `_safe_print`.
-/

set_option linter.deprecated false
namespace PyLean.TextLibs.Ta

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B)

/-- A piece of the code: from the state outside a value or an exception, and the state after it -/
abbrev M (U α : Type) := Sh.M U PyExc α

/-! ### Strings in a field -/

/-- One encoding with one error handler: `s.encode(encoding, errors)` and `b.decode(encoding, errors)`. Each can give anything and raise anything, but gives the same for the same argument. -/
structure Codec where
  enc : T → Py B
  dec : B → Py T
def noneMeta : PyExc := .valueError "metadata cannot contain None"
/-- `stn(s, length, encoding, errors)` (:156-162) -/
def stn (C : Codec) (s : Option T) (length : Nat) : Py B := do
  match s with
  | none => .error noneMeta
  | some s =>
    let s ← C.enc s
    return s.take length ++ List.replicate (length - s.length) 0
/-- `nts(s, encoding, errors)` (:164-170) -/
def nts (C : Codec) (s : B) : Py T :=
  let s := match s.findIdx? (· = 0) with | some p => s.take p | none => s
  C.dec s
/-- `'ascii'` with `'strict'` -/
def asciiErr : PyExc := .named "UnicodeDecodeError" "~'ascii' codec can't decode byte"
def ascii : Codec where
  enc s := if s.all (· < 128) = true then .ok s else .error (.named "UnicodeEncodeError" "~'ascii' codec can't encode character")
  dec b := if b.all (· < 128) = true then .ok b else .error asciiErr

/-! ### Numbers in a field -/

/-- `0` to `7` -/
def IsOct (c : Nat) : Prop := 48 ≤ c ∧ c ≤ 55
instance (c : Nat) : Decidable (IsOct c) := inferInstanceAs (Decidable (_ ∧ _))
/-- The digits of `int(s, 8)`; `need` says that a digit must follow, as at the start and after `_` -/
def octDigits : Bool → Nat → T → Option Nat
  | need, acc, [] => if need = true then none else some acc
  | need, acc, c :: r => if c = 95 then (if need = true then none else octDigits true acc r) else if IsOct c then octDigits false (acc * 8 + (c - 48)) r else none
/-- `0o`, `0O`, and `_` behind one of them -/
def octPrefix : T → T
  | 48 :: x :: r => if x = 111 ∨ x = 79 then (match r with | 95 :: r => r | r => r) else 48 :: x :: r
  | s => s
/-- `int(s, 8)` of an ASCII text without white space at its ends; none is a ValueError -/
def int8 (s : T) : Option Int := match s with
  | 43 :: r => (octDigits true 0 (octPrefix r)).map fun n : Nat => (n : Int)
  | 45 :: r => (octDigits true 0 (octPrefix r)).map fun n : Nat => -(n : Int)
  | r => (octDigits true 0 (octPrefix r)).map fun n : Nat => (n : Int)
/-- White space of ASCII, for `str.strip()` -/
def isWs (c : Nat) : Bool := c = 32 || (9 ≤ c && c ≤ 13) || (28 ≤ c && c ≤ 31)
def strip (s : T) : T := ((s.dropWhile isWs).reverse.dropWhile isWs).reverse
def hdrErr (m : String) : PyExc := .named "InvalidHeaderError" m
/-- `nti(s)` (:172-190) for the bytes of a field -/
def nti (s : B) : Py Int := match s with
  | [] => .error (.indexError "index out of range")
  | a :: r =>
    if a = 128 ∨ a = 255 then do
      let n : Int := (r.foldl (fun n b => n * 256 + b) 0 : Nat)
      return if a = 255 then -(256 ^ r.length - n) else n
    else match nts ascii s with
      | .error _ => .error (hdrErr "invalid header")
      | .ok s => let s := strip s; match int8 (if s = [] then [48] else s) with
        | none => .error (hdrErr "invalid header")
        | some n => .ok n
/-- What stands in a number field of a TarInfo: an int, a float, or None -/
inductive Num | int (n : Int) | float (x : Binary64.F64) | none
  deriving DecidableEq
/-- `int(n)` -/
def Num.toInt : Num → Py Int
  | .int n => .ok n
  | .float x => if x.isNaN = true then .error (.valueError "cannot convert float NaN to integer") else if x.isInf = true then .error (.overflowError "cannot convert float infinity to integer") else .ok x.truncInt
  | .none => .error (.typeError "int() argument must be a string, a bytes-like object or a real number, not 'NoneType'")
/-- `'%0*o' % (w, n)` for an `n` that is not negative -/
def octGo : Nat → Nat → B → B
  | 0, _, l => l
  | f + 1, n, l => if n < 8 then (48 + n) :: l else octGo f (n / 8) ((48 + n % 8) :: l)
def oct (w n : Nat) : B := let d := octGo (n + 1) n []; List.replicate (w - d.length) 48 ++ d
/-- `for i in range(digits - 1): s.insert(1, n & 0o377); n >>= 8` -/
def gnuGo : Nat → Int → B → B
  | 0, _, s => s
  | k + 1, n, s => gnuGo k (n / 256) (s.take 1 ++ [(n % 256).toNat] ++ s.drop 1)
def tooBig : PyExc := .valueError "overflow in number field"
/-- `itn(n, digits, format)` (:192-219), for `digits` from 1 on; `GNU_FORMAT` is 1. -/
def itn (n : Num) (digits : Nat) (format : Int) : Py B := do
  let n ← n.toInt
  if 0 ≤ n ∧ n < 8 ^ (digits - 1) then return oct (digits - 1) n.toNat ++ [0]
  else if format = 1 ∧ -256 ^ (digits - 1) ≤ n ∧ n < 256 ^ (digits - 1) then
    let (s, n) := if 0 ≤ n then (([128] : B), n) else ([255], 256 ^ digits + n)
    return gnuGo (digits - 1) n s
  else .error tooBig
/-- A byte as a signed char -/
def schar (b : Nat) : Int := if b < 128 then b else (b : Int) - 256
/-- `calc_chksums(buf)` (:221-232) -/
def calcChksums (buf : B) : Py (Int × Int) :=
  if buf.length < 512 then .error (.named "error" s!"unpack_from requires a buffer of at least 512 bytes for unpacking 512 bytes at offset 0 (actual buffer size is {buf.length})")
  else
    let l := buf.take 148 ++ (buf.drop 156).take 356
    .ok (256 + ((l.foldl (· + ·) 0 : Nat) : Int), 256 + l.foldl (fun a b => a + schar b) 0)

/-! ### Copies -/

/-- The two files of a copy, and `shutil.copyfileobj(src, dst, bufsize)`: any steps -/
structure CopyW (U : Type) where
  read : Int → M U B
  write : B → M U Unit
  copyAll : Int → M U Unit
section
variable {U : Type}
/-- `raise exception("unexpected end of data")` when less was read than asked for, else the bytes are written -/
def copyOne (W : CopyW U) (exc : String → PyExc) (n : Int) : M U Unit := do
  let buf ← W.read n
  if (buf.length : Int) < n then raise (exc "unexpected end of data") else W.write buf
def times (m : M U Unit) : Nat → M U Unit
  | 0 => pure ()
  | k + 1 => do m; times m k
/-- `bufsize or 16 * 1024` -/
def orSize (n : Option Int) : Int := match n with | some n => if n = 0 then 16384 else n | none => 16384
/-- `copyfileobj(src, dst, length, exception, bufsize)` (:234-257); `exc` makes the exception from its text -/
def copyfileobj (W : CopyW U) (exc : String → PyExc) (length bufsize : Option Int) : M U Unit := do
  let bufsize := orSize bufsize
  match length with
  | none => W.copyAll bufsize
  | some n =>
    if n = 0 then return ()
    else do
      times (copyOne W exc bufsize) (n.fdiv bufsize).toNat
      if n.fmod bufsize ≠ 0 then copyOne W exc (n.fmod bufsize) else return ()
/-- `while size > 0` of `_safe_read` -/
def chunksGo (read : Int → M U B) : Nat → Int → B → M U B
  | 0, _, _ => raise .modelFuel
  | f + 1, size, done => if 0 < size then do
      let c ← read (min size 1048576)
      if c = [] then return done else chunksGo read f (size - c.length) (done ++ c)
    else return done
/-- `_safe_read(fileobj, size)` (:267-283); each pass but the last takes at least one from `size` -/
def safeRead (read : Int → M U B) (size : Int) : M U B :=
  if size ≤ 1048576 then read size else chunksGo read (size.toNat + 1) size []

/-! ### `_safe_print` -/

/-- `getattr(sys.stdout, 'encoding', None)`, `s.encode(e, 'backslashreplace')`, `b.decode(e)` and `print(s, end=...)` -/
structure OutW (U E : Type) where
  encoding : M U (Option E)
  encode : T → E → String → M U B
  decode : B → E → M U T
  print : T → String → M U Unit
/-- `_safe_print(s)` (:285-289) -/
def safePrint {E : Type} (W : OutW U E) (s : T) : M U Unit := do
  let s ← match ← W.encoding with
    | none => pure s
    | some e => do W.decode (← W.encode s e "backslashreplace") e
  W.print s " "
end
end PyLean.TextLibs.Ta

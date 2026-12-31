import PyLean.CoreLibs.Gta.Model
import PyLean.LongObj.NativeBytes

/-! The world of the difftest difftest/corelibs_gta.py: ints, floats, strs, bytes, tuples, lists, dicts and objects with special methods. An object is its number in a table; 0 is None. -/

namespace PyLean.CoreLibs.Gta.Real

open PyLean.Binary64 (F64)
open PyLean.CoreLibs.Gta

/-- What a special method does: it gives an object, or raises the exception with this number. -/
inductive Act | val (o : Nat) | exc (k : Nat)
  deriving DecidableEq
structure Meth where
  index : Option Act := none
  float : Option Act := none
  complex : Option Act := none
  bool : Option Act := none
  len : Option Act := none
  /-- the answers of `__getitem__`; behind them IndexError, or an exception -/
  items : Option (List Nat × Option Nat) := none
  buffer : Option Act := none
  deriving DecidableEq
inductive Val | none | int (i : Int) | bool (b : Bool) | intSub (cls : Nat) (i : Int) | float (x : F64) | cplx (re im : F64) | str (cls : Option Nat) (t : List Nat) | bytes (cls : Option Nat) (b : B) | ba (b : B)
  | tup (cls : Option Nat) (l : List Nat) | list (l : List Nat) | dict (cls : Option Nat) (l : List (Nat × Nat)) | obj (cls : Nat) (m : Meth) | typ (c : String) | cls (k : Nat) | wrapper (o : Nat)
  deriving DecidableEq
structure Out where
  log : List String := []
  tab : List Val := [.none]
  deriving DecidableEq
abbrev O := Nat
abbrev R := St O Out
def say (t : String) (s : R) : R := { s with out := { s.out with log := t :: s.out.log } }
def valOf (o : O) (s : R) : Val := s.out.tab.getD o .none
def alloc (v : Val) (s : R) : O × R := (s.out.tab.length, { s with out := { s.out with tab := s.out.tab ++ [v] } })
structure Cfg where
  /-- the names of the classes; whether a warning is an error -/
  names : List T := []
  error : Bool := false

section
variable (G : Cfg)
def nameOf (k : Nat) : T := G.names.getD k []
def typeStr : Val → Option Nat × T
  | .none => (.none, cs "NoneType") | .int _ => (.none, cs "int") | .bool _ => (.none, cs "bool") | .intSub k _ => (some k, []) | .float _ => (.none, cs "float") | .cplx .. => (.none, cs "complex")
  | .str k _ => (k, cs "str") | .bytes k _ => (k, cs "bytes") | .ba _ => (.none, cs "bytearray") | .tup k _ => (k, cs "tuple") | .list _ => (.none, cs "list") | .dict k _ => (k, cs "dict")
  | .obj k _ => (some k, []) | .typ _ => (.none, cs "type") | .cls _ => (.none, cs "type") | .wrapper _ => (.none, cs "_buffer_wrapper")
def tp (o : O) (s : R) : T := match typeStr (valOf o s) with | (some k, _) => nameOf G k | (.none, t) => t
def full (o : O) (s : R) : T := match typeStr (valOf o s) with | (some k, _) => cs "m." ++ nameOf G k | (.none, t) => t
def meth (o : O) (s : R) : Meth := match valOf o s with | .obj _ m => m | _ => {}
def err {α : Type} (cls : String) (t : T) (s : R) : Except (Exc O) α × R := (.error (.new cls t), s)
/-- A special method of Python code -/
def call (name : String) (o : O) (a : Act) (s : R) : Except (Exc O) O × R :=
  let s := say s!"{name} {o}" s
  match a with | .val v => (.ok v, s) | .exc k => (.error (.out k), s)
def warn (cls : String) (t : T) (_ : Nat) (s : R) : Except (Exc O) Unit × R := if G.error = true then err cls t s else (.ok (), say s!"{cls}: {String.ofList t}" s)
def bind {α β : Type} (r : Except (Exc O) α × R) (k : α → R → Except (Exc O) β × R) : Except (Exc O) β × R := match r with | (.error e, s) => (.error e, s) | (.ok a, s) => k a s
def intOf : Val → Option Int | .int i => some i | .bool b => some (if b then 1 else 0) | .intSub _ i => some i | _ => .none
/-- _PyNumber_Index() -/
def index (o : O) (s : R) : Except (Exc O) O × R :=
  if (intOf (valOf o s)).isSome then (.ok o, s) else match (meth o s).index with
  | .none => err "TypeError" (['\''] ++ cutUtf8 200 (tp G o s) ++ cs "' object cannot be interpreted as an integer") s
  | some a => bind (call "index" o a s) fun r s => match valOf r s with
    | .int _ => (.ok r, s)
    | v => if (intOf v).isNone then err "TypeError" (full G o s ++ cs ".__index__() must return an int, not " ++ full G r s) s
      else bind (warn G "DeprecationWarning" (full G o s ++ cs ".__index__() must return an int, not " ++ full G r s ++ cs ".  The ability to return an instance of a strict subclass of int is deprecated, and may be removed in a future version of Python.") 1 s)
        fun _ s => (.ok r, s)
def asInt (lo hi : Int) (ty : String) (o : O) (s : R) : Except (Exc O) Int × R := bind (index G o s) fun r s => match intOf (valOf r s) with
  | some i => if lo ≤ i ∧ i ≤ hi then (.ok i, s) else err "OverflowError" (cs s!"Python int too large to convert to C {ty}") s
  | .none => (.ok 0, s)
def native (o : O) (n : Nat) (s : R) : Except (Exc O) (Nat × Nat) × R := bind (index G o s) fun r s =>
  let i := (intOf (valOf r s)).getD 0
  match LongObj.asNativeBytes false (some (.int i)) (List.replicate n 0) n 23 with
  | (.ok k, b) => (.ok (b.reverse.foldl (fun x b => x * 256 + b) 0, k.toNat), s)
  | (.error _, _) => (.ok (0, 0), s)
def double (o : O) (s : R) : Except (Exc O) F64 × R :=
  let ofInt (i : Int) (s : R) : Except (Exc O) F64 × R := match TextLibs.intToDouble i with | some b => (.ok (F64.ofBits b), s) | .none => err "OverflowError" (cs "int too large to convert to float") s
  match valOf o s with
  | .float x => (.ok x, s)
  | v => match intOf v with
    | some i => ofInt i s
    | .none => match (meth o s).float with
      | some a => bind (call "float" o a s) fun r s => match valOf r s with
        | .float x => (.ok x, s)
        | _ => err "TypeError" (full G o s ++ cs ".__float__() must return a float, not " ++ full G r s) s
      | .none => if (meth o s).index.isSome then bind (index G o s) fun r s => ofInt ((intOf (valOf r s)).getD 0) s
        else err "TypeError" (cs "must be real number, not " ++ cutUtf8 50 (tp G o s)) s
def complex (o : O) (s : R) : Except (Exc O) (F64 × F64) × R := match valOf o s with
  | .cplx a b => (.ok (a, b), s)
  | _ =>
  -- PyComplex_AsCComplex() takes an exception that is set already for one of `__complex__`.
  if s.cur.isSome = true ∧ (meth o s).complex.isNone = true then (.ok (F64.ofBits 0xbff0000000000000, F64.ofBits 0), s) else match (meth o s).complex with
    | some a => bind (call "complex" o a s) fun r s => match valOf r s with
      | .cplx a b => (.ok (a, b), s)
      | _ => err "TypeError" (full G o s ++ cs ".__complex__() must return a complex, not " ++ full G r s) s
    | .none => bind (double G o s) fun x s => (.ok (x, F64.ofBits 0), s)
def size (o : O) (s : R) : Except (Exc O) Int × R :=
  let n (k : Nat) : Except (Exc O) Int × R := (.ok k, s)
  match valOf o s with
  | .str _ t => n t.length | .bytes _ b => n b.length | .ba b => n b.length | .tup _ l => n l.length | .list l => n l.length
  | _ => match (meth o s).len with
    | some a => bind (call "len" o a s) fun r s => match intOf (valOf r s) with
      | some i => if i < 0 then err "ValueError" (cs "__len__() should return >= 0") s else (.ok i, s)
      | .none => (.ok 0, s)
    | .none => err "TypeError" (cs "object of type '" ++ cutUtf8 200 (tp G o s) ++ cs "' has no len()") s
def truth (o : O) (s : R) : Except (Exc O) Bool × R := match valOf o s with
  | .none => (.ok false, s)
  | .float x => (.ok (x.bits % 2 ^ 63 ≠ 0), s)
  | .cplx x y => (.ok (x.bits % 2 ^ 63 ≠ 0 ∨ y.bits % 2 ^ 63 ≠ 0), s)
  | .dict _ l => (.ok (l ≠ []), s)
  | v => match intOf v with
    | some i => (.ok (i ≠ 0), s)
    | .none => match (meth o s).bool with
      | some a => bind (call "bool" o a s) fun r s => match valOf r s with
        | .bool b => (.ok b, s)
        | _ => err "TypeError" (full G o s ++ cs ".__bool__() must return a bool, not " ++ full G r s) s
      | .none => match v with
        | .obj _ m => if m.len.isSome then bind (size G o s) fun n s => (.ok (n > 0), s) else (.ok true, s)
        | .typ _ => (.ok true, s) | .cls _ => (.ok true, s) | .wrapper _ => (.ok true, s)
        | _ => bind (size G o s) fun n s => (.ok (n > 0), s)
def hex (w n : Nat) : T := let d := (Nat.toDigits 16 n); List.replicate (w - d.length) '0' ++ d
def esc (c : Nat) : T := if c < 256 then cs "\\x" ++ hex 2 c else if c < 65536 then cs "\\u" ++ hex 4 c else cs "\\U" ++ hex 8 c
/-- The UnicodeEncodeError of a codec for the first run of characters that it refuses -/
def encodeErr (codec reason : String) (bad : Nat → Bool) (t : List Nat) : Option T :=
  let i := (t.takeWhile (!bad ·)).length
  let l := (t.drop i).takeWhile bad
  match l with
  | [] => .none
  | [c] => some (cs s!"'{codec}' codec can't encode character '" ++ esc c ++ cs s!"' in position {i}: {reason}")
  | l => some (cs s!"'{codec}' codec can't encode characters in position {i}-{i + l.length - 1}: {reason}")
/-- The class is called; with an exception set before, that call is a SystemError. -/
def uerr {α : Type} (t : T) (s : R) : Except (Exc O) α × R := if s.cur.isSome = true then err "SystemError" (cs "<class 'UnicodeEncodeError'> returned a result with an exception set") s else err "UnicodeEncodeError" t s
def surrogate (c : Nat) : Bool := 0xd800 ≤ c && c ≤ 0xdfff
def toUtf8 (t : List Nat) (s : R) : Except (Exc O) B × R := match encodeErr "utf-8" "surrogates not allowed" surrogate t with
  | some m => uerr m s | .none => (.ok (t.flatMap utf8c), s)
def textOf : Val → List Nat | .str _ t => t | _ => []
def encode (o : O) (enc : T) (s : R) : Except (Exc O) O × R :=
  let t := textOf (valOf o s)
  let fin (b : B) (s : R) : Except (Exc O) O × R := let (o, s) := alloc (.bytes .none b) s; (.ok o, s)
  if enc = cs "utf-8" then bind (toUtf8 t s) fin
  else if enc = cs "latin-1" then match encodeErr "latin-1" "ordinal not in range(256)" (256 ≤ ·) t with | some m => uerr m s | .none => fin t s
  else if enc = cs "ascii" then match encodeErr "ascii" "ordinal not in range(128)" (128 ≤ ·) t with | some m => uerr m s | .none => fin t s
  else err "LookupError" (cs "unknown encoding: " ++ enc) s
def buffer (o : O) (w : Bool) (p : Nat) (s : R) : Except (Exc O) (Buf O) × R := match valOf o s with
  | .bytes _ b => if w = true then err "BufferError" (cs "Object is not writable.") s else (.ok ⟨some o, some b, true⟩, s)
  | .ba b => (.ok ⟨some o, some b, false⟩, s)
  | _ => match (meth o s).buffer with
    | some a => bind (call "buffer" o a s) fun r s => match valOf r s with
      | .bytes _ b => if w = true then err "BufferError" (cs "memoryview: underlying buffer is not writable") (s.put p .released) else let (o, s) := alloc (.wrapper o) s; (.ok ⟨some o, some b, true⟩, s)
      | .ba b => let (o, s) := alloc (.wrapper o) s; (.ok ⟨some o, some b, false⟩, s)
      | _ => (.ok ⟨some o, .none, true⟩, s)
    | .none => err "TypeError" (cs "a bytes-like object is required, not '" ++ cutUtf8 100 (tp G o s) ++ cs "'") s
def release (b : Buf O) (s : R) : R := match b.obj with
  | some o => match valOf o s with | .wrapper o => say s!"release {o}" s | _ => s
  | .none => s
def toTuple (o : O) (s : R) : Except (Exc O) O × R :=
  let fin (l : List Nat) (s : R) : Except (Exc O) O × R := let (o, s) := alloc (.tup .none l) s; (.ok o, s)
  match valOf o s with
  | .list l => fin l s
  | .tup _ l => fin l s
  | _ => match (meth o s).items with
    | some (l, e) =>
      let s := (List.range (l.length + 1)).foldl (fun s i => say s!"getitem {o} {i}" s) s
      match e with | some k => (.error (.out k), s) | .none => fin l s
    | .none => err "TypeError" (['\''] ++ cutUtf8 200 (tp G o s) ++ cs "' object is not iterable") s
/-- Six converters: one that keeps the object, two that fail without and with an exception, one that supports a clean-up, one that leaves an exception set, one that gives -1 -/
def convert (f : Nat) (o : Option O) (p : Nat) (s : R) : Int × R := match o with
  | .none => (0, (say s!"clean {f}" s).put p .null)
  | some o => match f with
    | 0 => (1, s.put p (.obj o))
    | 1 => (0, s)
    | 2 => (0, s.format "ValueError" (cs "conv"))
    | 3 => (0x20000, s.put p (.obj o))
    | 4 => (1, (s.put p (.obj o)).format "KeyError" (cs "left"))
    | _ => (-1, s.put p (.obj o))
def typeCode : Val → String
  | .none => "NoneType" | .int _ | .intSub .. => "int" | .bool _ => "bool" | .float _ => "float" | .cplx .. => "complex" | .str .. => "str" | .bytes .. => "bytes" | .ba _ => "bytearray" | .tup .. => "tuple" | .list _ => "list"
  | .dict .. => "dict" | .obj .. => "" | .typ _ | .cls _ => "type" | .wrapper _ => ""
def world : World O Out where
  none := 0
  isTuple o s := match valOf o s with | .tup .. => true | _ => false
  tupleExact o s := match valOf o s with | .tup .none _ => true | _ => false
  items o s := match valOf o s with | .tup _ l => l | _ => []
  isDict o s := match valOf o s with | .dict .. => true | _ => false
  dictExact o s := match valOf o s with | .dict .none _ => true | _ => false
  keys o s := match valOf o s with | .dict _ l => l.map (·.1) | _ => []
  isSeq o s := match valOf o s with | .str .. | .bytes .. | .ba _ | .tup .. | .list _ => true | .obj _ m => m.items.isSome | _ => false
  isIndex o s := (intOf (valOf o s)).isSome || (meth o s).index.isSome
  isStr o s := match valOf o s with | .str .. => true | _ => false
  chars o s := textOf (valOf o s)
  isBytes o s := match valOf o s with | .bytes .. => true | _ => false
  isBytearray o s := match valOf o s with | .ba _ => true | _ => false
  bytesOf o s := match valOf o s with | .bytes _ b => b | .ba b => b | _ => []
  tpName := tp G
  fullName := full G
  className o s := match valOf o s with | .typ c => cs c | .cls k => nameOf G k | _ => []
  isInstance o c s := match valOf c s with
    | .typ "object" => true
    | .typ c => typeCode (valOf o s) = c || (c = "int" && typeCode (valOf o s) = "bool")
    | .cls k => (typeStr (valOf o s)).1 = some k
    | _ => false
  releases o s := match valOf o s with | .ba _ => true | .obj _ m => m.buffer.isSome | _ => false
  asLong := asInt G (-2 ^ 63) (2 ^ 63 - 1) "long"
  asLongLong := fun o s => bind (index G o s) fun r s => match intOf (valOf r s) with
    | some i => if -2 ^ 63 ≤ i ∧ i < 2 ^ 63 then (.ok i, s) else err "OverflowError" (cs "int too big to convert") s
    | .none => (.ok 0, s)
  index := index G
  asSsize := asInt G (-2 ^ 63) (2 ^ 63 - 1) "ssize_t"
  asNative := native G
  asDouble := double G
  asComplex := complex G
  isTrue := truth G
  asUtf8 o s := toUtf8 (textOf (valOf o s)) s
  encode := encode
  getBuffer := buffer G
  release := release
  warn := warn G
  size := size G
  toTuple := toTuple G
  convert := convert
  alloc _ _ := true
  file := cs "Python/getargs.c"
end
end PyLean.CoreLibs.Gta.Real

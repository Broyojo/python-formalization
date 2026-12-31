import PyLean.CoreLibs.Gta.Laws

/-! Python/modsupport.c:50-598, CPython 3.15.2, as it is written: Py_BuildValue() and what it calls -/

namespace PyLean.CoreLibs.Bvl

open PyLean.Binary64 (F64)
open PyLean.CoreLibs.Gta (T B St Exc Op cs b8)

variable {O S : Type}

/-- An argument behind the format: an int of any C type, also a length, a double, a Py_complex, a char * or wchar_t * with the characters from there on, an object, a converter; NULL is none. -/
inductive Arg (O : Type) | int (n : Int) | flt (x : F64) | cplx (x y : F64) | str (b : Option B) | wide (w : Option (List Nat)) | obj (o : Option O) | conv (f : Nat)
  deriving DecidableEq
/-- Where the reading is: the memory from the place in the format on, with the NUL at its end and what may stand behind it, and the arguments that are left -/
structure Cur (O : Type) where
  f : T
  va : List (Arg O)
  deriving DecidableEq
/-- What is asked of the outside -/
structure World (O S : Type) where
  none : O
  bool : Bool → O
  /-- PyLong_FromLong() and the others for an int, PyFloat_FromDouble(), PyComplex_FromCComplex(), PyBytes_FromStringAndSize(), PyUnicode_FromStringAndSize(), PyUnicode_FromWideChar(), PyUnicode_FromOrdinal() -/
  long : Int → Op O S O
  float : F64 → Op O S O
  complex : F64 → F64 → Op O S O
  bytes : B → Op O S O
  str : B → Op O S O
  wide : List Nat → Op O S O
  ordinal : Int → Op O S O
  /-- PyTuple_New(), PyList_New(), PyDict_New(), PyTuple_SET_ITEM() and PyList_SET_ITEM(), PyDict_SetItem(), Py_INCREF() -/
  newTuple : Nat → Op O S O
  newList : Nat → Op O S O
  newDict : Op O S O
  put : O → Nat → O → St O S → St O S
  setItem : O → O → O → Op O S Unit
  incref : O → St O S → St O S
  /-- a converter of 'O&' with its argument: the object or NULL, with or without an exception -/
  convert : Nat → Int → St O S → Option O × St O S
  /-- PyMem_Malloc() of so many bytes finds memory -/
  alloc : Nat → St O S → Bool

def at0 (f : T) : Char := f.headD '\x00'
def isOpen (c : Char) : Bool := c = '(' || c = '[' || c = '{'
def isClose (c : Char) : Bool := c = ')' || c = ']' || c = '}'
/-- countformat() (:52-93): -1 with an exception -/
def countLoop (e : Char) : Int → Int → T → St O S → Int × St O S
  | count, level, [], s => if 0 < level ∨ '\x00' ≠ e then (-1, s.setString "SystemError" (b8 "unmatched paren in format")) else (count, s)
  | count, level, c :: f, s =>
    if 0 < level ∨ c ≠ e then
      if c = '\x00' then (-1, s.setString "SystemError" (b8 "unmatched paren in format"))
      else if isOpen c then countLoop e (if level = 0 then count + 1 else count) (level + 1) f s
      else if isClose c then countLoop e count (level - 1) f s
      else if c = '#' ∨ c = '&' ∨ c = ',' ∨ c = ':' ∨ c = ' ' ∨ c = '\t' then countLoop e count level f s
      else countLoop e (if level = 0 then count + 1 else count) level f s
    else (count, s)
def count_ (f : T) (e : Char) (s : St O S) : Int × St O S := countLoop e 0 0 f s
/-- check_end() (:105-122): the rest of the format in the end -/
def endLoop (e : Char) (start : T) : T → St O S → Bool × T × St O S
  | [], s => if '\x00' ≠ e then (false, start, s.setString "SystemError" (b8 "Unmatched paren in format")) else (true, [], s)
  | c :: f, s =>
    if c ≠ e then
      if c ≠ ' ' ∧ c ≠ '\t' ∧ c ≠ ',' ∧ c ≠ ':' then (false, start, s.setString "SystemError" (b8 "Unmatched paren in format")) else endLoop e start f s
    else (true, if e ≠ '\x00' then f else c :: f, s)
def checkEnd_ (f : T) (e : Char) (s : St O S) : Bool × T × St O S := endLoop e f f s

/-- do_mkvalue() of the C code, for the functions that it calls and that call it -/
abbrev Mk (O S : Type) := Cur O → St O S → Option O × Cur O × St O S
section
variable (W : World O S) (mk : Mk O S)
/-- The loop of do_ignore() from the place i on -/
def ignoreLoop (v : Option O) (i : Nat) : Nat → Cur O → St O S → Cur O × St O S
  | 0, c, s => (c, s)
  | n + 1, c, s =>
    let exc := s.cur
    let (w, c, s) := mk c s.clear
    let s := { s with cur := exc }
    ignoreLoop v (i + 1) n c (match w, v with | some w, some v => W.put v i w s | _, _ => s)
/-- do_ignore() (:124-146) -/
def ignore_ (c : Cur O) (e : Char) (n : Nat) (s : St O S) : Cur O × St O S :=
  let (v, s) := match W.newTuple n s with | (.error x, s) => (none, { s with cur := some x }) | (.ok v, s) => (some v, s)
  let (c, s) := ignoreLoop W mk v 0 n c s
  let (_, f, s) := checkEnd_ c.f e s
  ({ c with f := f }, s)
/-- The loop of do_mktuple(), do_mklist() and do_mkstack(), which is the same: `put i w` is what is done with the value i. -/
def fillLoop (put : Nat → O → St O S → St O S) (e : Char) (i : Nat) : Nat → Cur O → St O S → Bool × Cur O × St O S
  | 0, c, s => let (ok, f, s) := checkEnd_ c.f e s; (ok, { c with f := f }, s)
  | n + 1, c, s => match mk c s with
    | (none, c, s) => (false, ignore_ W mk c e n s)
    | (some w, c, s) => fillLoop put e (i + 1) n c (put i w s)
/-- The part of do_mktuple() and do_mklist() that is the same, for the call that makes the object -/
def seq_ (new : Nat → Op O S O) (c : Cur O) (e : Char) (n : Int) (s : St O S) : Option O × Cur O × St O S :=
  if n < 0 then (none, c, s) else match new n.toNat s with
  | (.error x, s) => (none, ignore_ W mk c e n.toNat { s with cur := some x })
  | (.ok v, s) => match fillLoop W mk (W.put v) e 0 n.toNat c s with
    | (true, c, s) => (some v, c, s)
    | (false, c, s) => (none, c, s)
/-- do_mktuple() (:256-283), do_mklist() (:194-222) -/
def tuple_ (c : Cur O) (e : Char) (n : Int) (s : St O S) : Option O × Cur O × St O S := seq_ W mk W.newTuple c e n s
def list_ (c : Cur O) (e : Char) (n : Int) (s : St O S) : Option O × Cur O × St O S := seq_ W mk W.newList c e n s
/-- do_mkstack() (:224-254): the array is the targets of the state. -/
def stack_ (c : Cur O) (e : Char) (n : Int) (s : St O S) : Bool × Cur O × St O S :=
  if n < 0 then (false, c, s) else fillLoop W mk (fun i w s => s.put i (.obj w)) e 0 n.toNat c s
/-- The loop of do_mkdict(), for n pairs that are left -/
def dictLoop (d : O) (e : Char) : Nat → Cur O → St O S → Bool × Cur O × St O S
  | 0, c, s => let (ok, f, s) := checkEnd_ c.f e s; (ok, { c with f := f }, s)
  | n + 1, c, s => match mk c s with
    | (none, c, s) => (false, ignore_ W mk c e (2 * n + 1) s)
    | (some k, c, s) => match mk c s with
      | (none, c, s) => (false, ignore_ W mk c e (2 * n) s)
      | (some v, c, s) => match W.setItem d k v s with
        | (.error x, s) => (false, ignore_ W mk c e (2 * n) { s with cur := some x })
        | (.ok _, s) => dictLoop d e n c s
/-- do_mkdict() (:148-192) -/
def dict_ (c : Cur O) (e : Char) (n : Int) (s : St O S) : Option O × Cur O × St O S :=
  if n < 0 then (none, c, s) else
  if n % 2 ≠ 0 then (none, ignore_ W mk c e n.toNat (s.setString "SystemError" (b8 "Bad dict format"))) else match W.newDict s with
  | (.error x, s) => (none, ignore_ W mk c e n.toNat { s with cur := some x })
  | (.ok d, s) => match dictLoop W mk d e (n.toNat / 2) c s with
    | (true, c, s) => (some d, c, s)
    | (false, c, s) => (none, c, s)
end

def intOf : List (Arg O) → Int | .int n :: _ => n | _ => 0
/-- A number of 32 or 64 bits with its sign -/
def wrap (w : Nat) (n : Int) : Int := (n + 2 ^ (w - 1)) % 2 ^ w - 2 ^ (w - 1)
def give (r : Except (Exc O) O × St O S) (c : Cur O) : Option O × Cur O × St O S := match r with
  | (.error x, s) => (none, c, { s with cur := some x })
  | (.ok o, s) => (some o, c, s)
/-- `strlen(str)`, `wcslen(u)` and the call that makes the object -/
def upToNul (make : List Nat → Op O S O) (long : Option String) (b : List Nat) (c : Cur O) (s : St O S) : Option O × Cur O × St O S :=
  let m := (b.takeWhile (· ≠ 0)).length
  match long with
  | some t => if 9223372036854775807 < m then (none, c, s.setString "OverflowError" (b8 t)) else give (make (b.take m) s) c
  | none => give (make (b.take m) s) c
/-- The units s, z, U, u and y: g is the format behind the letter; without '#' the length is -1. -/
def text (W : World O S) (p : Option (List Nat)) (make : List Nat → Op O S O) (long : Option String) (g : T) (va : List (Arg O)) (s : St O S) : Option O × Cur O × St O S :=
  let hash : Bool := at0 g = '#'
  let c : Cur O := if hash then ⟨g.tail, va.tail.tail⟩ else ⟨g, va.tail⟩
  let n : Int := if hash then wrap 64 (intOf va.tail) else -1
  match p with
  | none => (some W.none, c, s)
  | some b =>
    if n < 0 then upToNul make long b c s
    else give (make (b.take n.toNat) s) c
/-- The body of do_mkvalue() (:285-492), where mk is do_mkvalue() for what is called from here and for the next turn of the loop -/
def body_ (W : World O S) (mk : Mk O S) (c : Cur O) (s : St O S) : Option O × Cur O × St O S :=
    let g := c.f.tail
    let va := c.va
    let c1 : Cur O := ⟨g, va⟩
    let c2 : Cur O := ⟨g, va.tail⟩
    let int (n : Int) := give (W.long n s) c2
    let object (steals : Bool) : Option O × Cur O × St O S :=
      if at0 g = '&' then
        let (o, s) := W.convert (match va with | .conv f :: _ => f | _ => 0) (intOf va.tail) s
        (o, ⟨g.tail, va.tail.tail⟩, s)
      else match va with
        | .obj (some v) :: _ => (some v, c2, if steals then s else W.incref v s)
        | _ => (none, c2, if s.cur.isNone = true then s.setString "SystemError" (b8 "NULL object passed to Py_BuildValue") else s)
    let utf8 := text W (match va with | .str b :: _ => b | _ => none) W.str (some "string too long for Python string") g va s
    match at0 c.f with
    | '(' => let (n, s) := count_ g ')' s; tuple_ W mk c1 ')' n s
    | '[' => let (n, s) := count_ g ']' s; list_ W mk c1 ']' n s
    | '{' => let (n, s) := count_ g '}' s; dict_ W mk c1 '}' n s
    | 'b' => int (wrap 32 (intOf va))
    | 'B' => int (wrap 32 (intOf va))
    | 'h' => int (wrap 32 (intOf va))
    | 'i' => int (wrap 32 (intOf va))
    | 'H' => int (intOf va % 4294967296)
    | 'I' => int (intOf va % 4294967296)
    | 'n' => int (wrap 64 (intOf va))
    | 'l' => int (wrap 64 (intOf va))
    | 'k' => int (intOf va % 18446744073709551616)
    | 'L' => int (wrap 64 (intOf va))
    | 'K' => int (intOf va % 18446744073709551616)
    | 'u' => text W (match va with | .wide b :: _ => b | _ => none) W.wide none g va s
    | 'f' => give (W.float (match va with | .flt x :: _ => x | _ => F64.ofBits 0) s) c2
    | 'd' => give (W.float (match va with | .flt x :: _ => x | _ => F64.ofBits 0) s) c2
    | 'D' => give (match va with | .cplx x y :: _ => W.complex x y s | _ => W.complex (F64.ofBits 0) (F64.ofBits 0) s) c2
    | 'c' => give (W.bytes [(intOf va % 256).toNat] s) c2
    | 'C' => give (W.ordinal (wrap 32 (intOf va)) s) c2
    | 'p' => (some (W.bool (wrap 32 (intOf va) ≠ 0)), c2, s)
    | 's' => utf8
    | 'z' => utf8
    | 'U' => utf8
    | 'y' => text W (match va with | .str b :: _ => b | _ => none) W.bytes (some "string too long for Python bytes") g va s
    | 'N' => object true
    | 'S' => object false
    | 'O' => object false
    | ':' => mk c1 s
    | ',' => mk c1 s
    | ' ' => mk c1 s
    | '\t' => mk c1 s
    | _ => (none, c1, s.setString "SystemError" (b8 "bad format char passed to Py_BuildValue"))
/-- do_mkvalue() that calls itself at most so often, one in the other; `mk_` is given a number that is never used up (`stable` in Bvl/Proofs.lean). -/
def mkvalue_ (W : World O S) : Nat → Mk O S
  | 0 => fun c s => (none, c, { s with cur := some (.new "TOO DEEP" []) })
  | k + 1 => body_ W (mkvalue_ W k)
def mk_ (W : World O S) : Mk O S := fun c s => mkvalue_ W (c.f.length + 1) c s

/-- va_build_value() (:529-550) -/
def vaBuild_ (W : World O S) (f : T) (va : List (Arg O)) (s : St O S) : Option O × St O S :=
  let (n, s) := count_ f '\x00' s
  if n < 0 then (none, s) else
  if n = 0 then (some W.none, s) else
  if n = 1 then let (v, _, s) := mk_ W ⟨f, va⟩ s; (v, s)
  else let (v, _, s) := tuple_ W (mk_ W) ⟨f, va⟩ '\x00' n s; (v, s)
/-- The answer of _Py_VaBuildStack(): NULL, the array that is given, a new one -/
inductive Ptr | null | small | fresh
  deriving DecidableEq
/-- _Py_VaBuildStack() (:552-598): the array, what `*p_nargs` gets, if anything -/
def vaStack_ (W : World O S) (len : Int) (f : T) (va : List (Arg O)) (s : St O S) : Ptr × Option Int × St O S :=
  let (n, s) := count_ f '\x00' s
  if n < 0 then (.null, some 0, s) else
  if n = 0 then (.small, some 0, s) else
  let go (p : Ptr) : Ptr × Option Int × St O S := match stack_ W (mk_ W) ⟨f, va⟩ '\x00' n s with
    | (false, _, s) => (.null, none, s)
    | (true, _, s) => (p, some n, s)
  if n ≤ len then go .small else if W.alloc (n.toNat * 8) s = true then go .fresh else (.null, none, s.format "MemoryError" [])
end PyLean.CoreLibs.Bvl

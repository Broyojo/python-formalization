import PyLean.TextLibs.Base64Tape
import PyLean.TextLibs.QuopriEff

/-!
A concrete world for the bodies of `QuopriEff.lean`, on top of that of `Base64Tape.lean`: an object is a `bytearray`, the
iterator of a `str` or a `bytearray`, or a scripted object, every operation of which writes a line to a log, takes its outcome
from the script and may first set a byte of another object. The quopri area of `difftest/textlibs_diff.py` runs
`Lib/quopri.py` on objects with the same scripts and compares the outcome, the log and the memory left behind.
-/

namespace PyLean.TextLibs.Quopri.Any.Tape

open PyLean PyLean.TextLibs.Binascii
open PyLean.CoreLibs.Functools.Eff (EM Ref raise tryE)
open PyLean.TextLibs.Base64 (Val BWorld cps txt)
open PyLean.TextLibs.Base64.Tape (TS TObj Ans act getO onObj newArray asBool asInt bufT showList nameOf bad tapeWorld)

/-- A value in the log: a `bytearray` by what it holds, a scripted object by its number. -/
def showE : Val → EM TS String
  | .obj r => do
    let o ← getO r
    return if o.array then "a" ++ showList o.mem else "o" ++ toString r
  | v => pure (Base64.Tape.showVal v)

def showI : Option Int → String
  | none => "None"
  | some i => toString i

def Cmp.name : Cmp → String
  | .eq => "eq" | .ne => "ne" | .ge => "ge" | .le => "le"

/-- A new object that no script describes. -/
def newObj (o : TObj) : EM TS Ref := fun s => (.ok s.objs.length, { s with objs := s.objs ++ [o] })

def notItem (v : Val) : PyExc := .typeError ("'" ++ v.tname ++ "' object is not subscriptable")

/-- A `StopIteration` of a script is the end of the iterator. -/
def ended : PyExc → Bool
  | .stopIteration => true
  | .named c _ => c = "StopIteration"
  | _ => false

def noConcat (n : String) : PyExc := .typeError ("can't concat " ++ n ++ " to bytes")

def tapeQ (names : Ref → String) : QWorld TS where
  toBWorld := tapeWorld names
  slice v i j := match v with
    | .bytes b => pure (.bytes (bslice b i j))
    | .str l => pure (.str (bslice l i j))
    | .obj r => onObj r (fun m => newArray (bslice m i j)) (act r "getitem" (showI i ++ ":" ++ showI j))
    | v => raise (notItem v)
  cmp c v b := match v with
    | .bytes a => pure (.bool (c.run a b))
    | .obj r => onObj r (fun m => pure (.bool (c.run m b))) (act r (Cmp.name c) (showList b))
    | v => match c with
      | .eq => pure (.bool false)
      | .ne => pure (.bool true)
      | .ge => raise (.typeError ("'<=' not supported between instances of 'bytes' and '" ++ v.tname ++ "'"))
      | .le => raise (.typeError ("'<=' not supported between instances of '" ++ v.tname ++ "' and 'bytes'"))
  elem v b :=
    let num (n : Int) : EM TS Bool :=
      if 0 ≤ n ∧ n < 256 then pure (b.contains n.toNat) else raise (.valueError "byte must be in range(0, 256)")
    match v with
    | .bytes a => pure (within a b)
    | .int n => num n
    | .bool x => num (if x then 1 else 0)
    | .obj r => onObj r (fun m => pure (within m b)) (do
        let n ← tryE (do let n ← asInt (← act r "index" ""); pure (some n)) (fun _ => true) (pure none)
        match n with
        | some n => num n
        | none => do
          bufT false r
          let o ← getO r
          pure (within o.mem b))
    | v => raise (.typeError ("a bytes-like object is required, not '" ++ v.tname ++ "'"))
  iter
    | .bytes b => pure (.ints b)
    | .str l => do let r ← newObj { array := true, name := cps "str_iterator", mem := l }; pure (.obj r)
    | .obj r => onObj r (fun _ => do
        let i ← newObj { array := true, name := cps "bytearray_iterator", mem := [r, 0] }
        pure (.obj i)) (do
          match ← act r "iter" "" with
          | .obj i => pure (.obj i)
          | _ => bad)
    | v => raise (.typeError ("'" ++ v.tname ++ "' object is not iterable"))
  next r := do
    let o ← getO r
    if o.array then
      if o.name = cps "str_iterator" then
        match o.mem with
        | [] => pure none
        | c :: l => fun s => (.ok (some (.str [c])), s.setMem r l)
      else do
        let i := o.mem.getD 1 0
        let src ← getO (o.mem.getD 0 0)
        match src.mem[i]? with
        | none => pure none
        | some c => fun s => (.ok (some (.int c)), s.setMem r [o.mem.getD 0 0, i + 1])
    else tryE (do let v ← act r "next" ""; pure (some v)) ended (pure none)
  add
    | .bytes a, .bytes b => pure (.bytes (a ++ b))
    | .bytes a, .obj r => onObj r (fun m => pure (.bytes (a ++ m))) (act r "radd" (Base64.Tape.showVal (.bytes a)))
    | .bytes _, v => raise (noConcat v.tname)
    | .str a, .str b => pure (.str (a ++ b))
    | .str a, .obj r => onObj r (fun _ => raise (.typeError "can only concatenate str (not \"bytearray\") to str"))
        (act r "radd" (Base64.Tape.showVal (.str a)))
    | .str _, v => raise (.typeError ("can only concatenate str (not \"" ++ v.tname ++ "\") to str"))
    | .obj r, v => onObj r (fun m => match v with
        | .bytes b => newArray (m ++ b)
        | .obj q => onObj q (fun k => newArray (m ++ k)) (act q "radd" ("a" ++ showList m))
        | v => raise (.typeError ("can't concat " ++ v.tname ++ " to bytearray"))) (do act r "add" (← showE v))
    | a, .obj r => onObj r (fun _ => raise (.typeError ("unsupported operand type(s) for +: '" ++ a.tname ++ "' and 'bytearray'")))
        (act r "radd" (Base64.Tape.showVal a))
    | a, b => raise (.typeError ("unsupported operand type(s) for +: '" ++ a.tname ++ "' and '" ++ b.tname ++ "'"))
  ord
    | .bytes [c] => pure c
    | .bytes l => raise (.typeError ("ord() expected a character, but string of length " ++ toString l.length ++ " found"))
    | .obj r => raise (.typeError ("ord() expected string of length 1, but " ++ names r ++ " found"))
    | v => raise (.typeError ("ord() expected string of length 1, but " ++ v.tname ++ " found"))
  slice_bytes _ _ _ _ := rfl
  cmp_bytes _ _ _ _ := rfl
  elem_bytes _ _ _ := rfl
  iter_bytes _ _ := rfl
  add_bytes _ _ _ := rfl
  ord_byte _ _ := rfl

/-- The world of the objects of `s`. -/
def worldOf (s : TS) : QWorld TS := tapeQ fun r => nameOf (s.obj r)

/-- The scripted objects `i` and `o` as `input` and `output`. -/
def files (i o : Ref) : QFiles TS where
  read := act i "read" ""
  readline := act i "readline" ""
  writer := do let _ ← act o "attr" "write"; pure o
  write w v := do let _ ← act w "write" (← showE v); pure ()

end PyLean.TextLibs.Quopri.Any.Tape

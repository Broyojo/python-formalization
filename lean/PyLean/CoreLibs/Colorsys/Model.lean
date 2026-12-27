import PyLean.CoreLibs.CBisect.Spec
import PyLean.Binary64.Float

/-!
Lib/colorsys.py, CPython 3.15.2, on any objects. `NWorld` says what `+ - * / %`, the comparisons and `int()` do on them: each may run code of
the user, change the state and raise. The literals of the file are exact binary64 values. An operation that gives a value gives an object of
`V`; a comparison gives its truth.
-/

namespace PyLean.CoreLibs.Colorsys

open PyLean PyLean.Binary64
open PyLean.CoreLibs.Functools.Eff (EM raise)

inductive Op where | add | sub | mul | div | mod
  deriving DecidableEq
inductive Cmp where | lt | le | gt | eq
  deriving DecidableEq

structure NWorld (σ V : Type) where
  flt : F64 → V
  int : Int → V
  bin : Op → V → V → EM σ V
  /-- The truth of `a < b`, `a <= b`, `a > b` or `a == b`. -/
  cmp : Cmp → V → V → EM σ Bool
  /-- `int(a)`. -/
  toInt : V → EM σ Int

/-- An expression of the source. `%` and `/`, `*` bind stronger than `+` and `-`; all group to the left. -/
inductive Ex (V : Type) where
  | v (x : V)
  | n (x : F64)
  | op (o : Op) (a b : Ex V)

instance {V} : Coe V (Ex V) := ⟨.v⟩
instance {V} : Add (Ex V) := ⟨.op .add⟩
instance {V} : Sub (Ex V) := ⟨.op .sub⟩
instance {V} : Mul (Ex V) := ⟨.op .mul⟩
instance {V} : Div (Ex V) := ⟨.op .div⟩
instance {V} : Mod (Ex V) := ⟨.op .mod⟩

section
variable {σ V : Type} (W : NWorld σ V)

/-- The left operand first, then the right one, then the operation. -/
def ev : Ex V → EM σ V
  | .v x => pure x
  | .n x => pure (W.flt x)
  | .op o a b => do
    let a ← ev a
    let b ← ev b
    W.bin o a b

def lit (bits : Nat) : F64 := F64.ofBits bits
def f0 := lit 0
def f05 := lit 0x3fe0000000000000
def f1 := lit 0x3ff0000000000000
def f2 := lit 0x4000000000000000
def f4 := lit 0x4010000000000000
def f6 := lit 0x4018000000000000
/-- `ONE_THIRD = 1.0/3.0`, `ONE_SIXTH = 1.0/6.0`, `TWO_THIRD = 2.0/3.0`, :29-31. -/
def oneThird := lit 0x3fd5555555555555
def oneSixth := lit 0x3fc5555555555555
def twoThird := lit 0x3fe5555555555555

variable (r g b : V)

/-- `rgb_to_yiq`, :40-44, with 0.30, 0.59, 0.11, 0.74, 0.27, 0.48, 0.41. -/
def rgbToYiq : EM σ (V × V × V) := do
  let y ← ev W (.n (lit 0x3fd3333333333333) * .v r + .n (lit 0x3fe2e147ae147ae1) * .v g + .n (lit 0x3fbc28f5c28f5c29) * .v b)
  let i ← ev W (.n (lit 0x3fe7ae147ae147ae) * (.v r - .v y) - .n (lit 0x3fd147ae147ae148) * (.v b - .v y))
  let q ← ev W (.n (lit 0x3fdeb851eb851eb8) * (.v r - .v y) + .n (lit 0x3fda3d70a3d70a3d) * (.v b - .v y))
  pure (y, i, q)

/-- `if x < 0.0: x = 0.0`, and `if x > 1.0: x = 1.0`. -/
def low (x : V) : EM σ V := do if ← W.cmp .lt x (W.flt f0) then pure (W.flt f0) else pure x
def high (x : V) : EM σ V := do if ← W.cmp .gt x (W.flt f1) then pure (W.flt f1) else pure x

/-- `yiq_to_rgb`, :46-67. -/
def yiqToRgb (y i q : V) : EM σ (V × V × V) := do
  let r ← ev W (.v y + .n (lit 0x3fee4cdbef721b32) * .v i + .n (lit 0x3fe3f42ceedac0be) * .v q)
  let g ← ev W (.v y - .n (lit 0x3fd1961eec8cbb3a) * .v i - .n (lit 0x3fe45794d16efff3) * .v q)
  let b ← ev W (.v y - .n (lit 0x3ff1bc99b7dee436) * .v i + .n (lit 0x3ffb5817a6224a7f) * .v q)
  let r ← low W r
  let g ← low W g
  let b ← low W b
  let r ← high W r
  let g ← high W g
  let b ← high W b
  pure (r, g, b)

/-- `max(r, g, b)` and `min(r, g, b)`, `min_max` of Python/bltinmodule.c: a later one replaces the best so far if it is `>` or `<`. -/
def best (c : Cmp) : EM σ V := do
  let m ← (do if ← W.cmp c g r then pure g else pure r : EM σ V)
  if ← W.cmp c b m then pure b else pure m

/-- The hue, :87-96 and :132-142. -/
def hue (maxc rc gc bc : V) : EM σ V := do
  let h ← (do
    if ← W.cmp .eq r maxc then ev W (.v bc - .v gc)
    else if ← W.cmp .eq g maxc then ev W (.n f2 + .v rc - .v bc)
    else ev W (.n f4 + .v gc - .v rc) : EM σ V)
  ev W ((.v h / .n f6) % .n f1)

/-- `rgb_to_hls`, :75-97. -/
def rgbToHls : EM σ (V × V × V) := do
  let maxc ← best W r g b .gt
  let minc ← best W r g b .lt
  let sumc ← ev W (.v maxc + .v minc)
  let rangec ← ev W (.v maxc - .v minc)
  let l ← ev W (.v sumc / .n f2)
  if ← W.cmp .eq minc maxc then pure (W.flt f0, l, W.flt f0)
  else
    let s ← (do
      if ← W.cmp .le l (W.flt f05) then ev W (.v rangec / .v sumc)
      else ev W (.v rangec / (.n f2 - .v maxc - .v minc)) : EM σ V)
    let rc ← ev W ((.v maxc - .v r) / .v rangec)
    let gc ← ev W ((.v maxc - .v g) / .v rangec)
    let bc ← ev W ((.v maxc - .v b) / .v rangec)
    let h ← hue W r g maxc rc gc bc
    pure (h, l, s)

/-- `_v`, :109-117. -/
def v (m1 m2 h : V) : EM σ V := do
  let h ← ev W (.v h % .n f1)
  if ← W.cmp .lt h (W.flt oneSixth) then ev W (.v m1 + (.v m2 - .v m1) * .v h * .n f6)
  else if ← W.cmp .lt h (W.flt f05) then pure m2
  else if ← W.cmp .lt h (W.flt twoThird) then ev W (.v m1 + (.v m2 - .v m1) * (.n twoThird - .v h) * .n f6)
  else pure m1

/-- `hls_to_rgb`, :99-107. -/
def hlsToRgb (h l s : V) : EM σ (V × V × V) := do
  if ← W.cmp .eq s (W.flt f0) then pure (l, l, l)
  else
    let m2 ← (do
      if ← W.cmp .le l (W.flt f05) then ev W (.v l * (.n f1 + .v s))
      else ev W (.v l + .v s - .v l * .v s) : EM σ V)
    let m1 ← ev W (.n f2 * .v l - .v m2)
    let h1 ← ev W (.v h + .n oneThird)
    let r ← v W m1 m2 h1
    let g ← v W m1 m2 h
    let h3 ← ev W (.v h - .n oneThird)
    let b ← v W m1 m2 h3
    pure (r, g, b)

/-- `rgb_to_hsv`, :125-143. -/
def rgbToHsv : EM σ (V × V × V) := do
  let maxc ← best W r g b .gt
  let minc ← best W r g b .lt
  let rangec ← ev W (.v maxc - .v minc)
  if ← W.cmp .eq minc maxc then pure (W.flt f0, W.flt f0, maxc)
  else
    let s ← ev W (.v rangec / .v maxc)
    let rc ← ev W ((.v maxc - .v r) / .v rangec)
    let gc ← ev W ((.v maxc - .v g) / .v rangec)
    let bc ← ev W ((.v maxc - .v b) / .v rangec)
    let h ← hue W r g maxc rc gc bc
    pure (h, s, maxc)

/-- The six cases, :153-164. -/
def sector (i : Int) (v p q t : V) : V × V × V :=
  if i = 0 then (v, t, p)
  else if i = 1 then (q, v, p)
  else if i = 2 then (p, v, t)
  else if i = 3 then (p, q, v)
  else if i = 4 then (t, p, v)
  else (v, p, q)

/-- `hsv_to_rgb`, :145-165. -/
def hsvToRgb (h s v : V) : EM σ (V × V × V) := do
  if ← W.cmp .eq s (W.flt f0) then pure (v, v, v)
  else
    let h6 ← ev W (.v h * .n f6)
    let i ← W.toInt h6
    let f ← ev W (.v h * .n f6 - .v (W.int i))
    let p ← ev W (.v v * (.n f1 - .v s))
    let q ← ev W (.v v * (.n f1 - .v s * .v f))
    let t ← ev W (.v v * (.n f1 - .v s * (.n f1 - .v f)))
    pure (sector (i % 6) v p q t)

end

/-! ### Floats, ints and scripted objects -/

/-- `s` is an object of the difftest whose operations write to a log and take their outcome from a tape. -/
inductive Num where
  | f (x : F64)
  | i (n : Int)
  | s (id : Nat)
  deriving DecidableEq

/-- A tape outcome: `none` is `ValueError`. -/
structure Tape where
  tape : List (Option Num)
  log : List String

def nameOf : Num → String
  | .f x => "f" ++ toString x.bits
  | .i n => toString n
  | .s k => "S" ++ toString k

def toF : Num → Py F64
  | .f x => .ok x
  | .i n => PyLong_AsDouble n
  | .s _ => .error .modelFuel

/-- `long_true_divide`: the quotient rounded once. -/
def intDiv (a b : Int) : Py F64 :=
  if b = 0 then zeroDiv
  else if a = 0 then .ok (F64.zero (decide (b < 0)))
  else
    let r := F64.ofRat ((a : Rat) / (b : Rat))
    if r.isInf then .error (.overflowError "integer division result too large for a float") else .ok r

def binF (o : Op) (a b : F64) : Py F64 :=
  match o with
  | .add => .ok (F64.add a b)
  | .sub => .ok (F64.sub a b)
  | .mul => .ok (F64.mul a b)
  | .div => if F64.eq b d0 then zeroDiv else .ok (F64.div a b)
  | .mod => floatRemCore a b

def binN (o : Op) (a b : Num) : Py Num :=
  match a, b with
  | .i a, .i b =>
    match o with
    | .add => .ok (.i (a + b))
    | .sub => .ok (.i (a - b))
    | .mul => .ok (.i (a * b))
    | .div => (intDiv a b).map .f
    | .mod => if b = 0 then zeroDiv else .ok (.i (a.fmod b))
  | a, b => do
    let a ← toF a
    let b ← toF b
    (binF o a b).map .f

def cmpOp : Cmp → CmpOp | .lt => .lt | .le => .le | .gt => .gt | .eq => .eq
def swap : CmpOp → CmpOp | .lt => .gt | .gt => .lt | .le => .ge | .ge => .le | o => o

def cmpN (c : Cmp) (a b : Num) : Bool :=
  match a, b with
  | .i a, .i b => compareInts (cmpOp c) a b
  | .f a, .i b => (float_richcompare a (.int b) (cmpOp c)).getD false
  | .i a, .f b => (float_richcompare b (.int a) (swap (cmpOp c))).getD false
  | .f a, .f b => compareDoubles (cmpOp c) a b
  | _, _ => false

def opName : Op → String | .add => "+" | .sub => "-" | .mul => "*" | .div => "/" | .mod => "%"
def cmpName : CmpOp → String | .lt => "<" | .le => "<=" | .gt => ">" | .ge => ">=" | .eq => "==" | .ne => "!="

def take (line : String) (dflt : Num) : EM Tape Num := fun s =>
  let s' := { s with log := line :: s.log }
  match s.tape with
  | [] => (.ok dflt, s')
  | none :: t => (.error (.valueError "S"), { s' with tape := t })
  | some v :: t => (.ok v, { s' with tape := t })

/-- The truth of a tape value. -/
def truthN : Num → Bool | .f x => F64.ne x d0 | .i n => n != 0 | .s _ => true

def numW : NWorld Tape Num where
  flt := .f
  int := .i
  bin o a b :=
    match a, b with
    | .s _, _ | _, .s _ => take (nameOf a ++ opName o ++ nameOf b) (.f F64.one)
    | _, _ => fun s => (binN o a b, s)
  cmp c a b :=
    match a, b with
    | .s _, _ => do pure (truthN (← take (nameOf a ++ cmpName (cmpOp c) ++ nameOf b) (.i 1)))
    | _, .s _ => do pure (truthN (← take (nameOf b ++ cmpName (swap (cmpOp c)) ++ nameOf a) (.i 1)))
    | _, _ => fun s => (.ok (cmpN c a b), s)
  toInt a :=
    match a with
    | .f x => fun s => (PyLong_FromDouble x, s)
    | .i n => pure n
    | .s _ => do match ← take ("int " ++ nameOf a) (.i 3) with | .i n => pure n | _ => pure 3

/-- Floats alone, without state. -/
def fltW : NWorld Unit F64 where
  flt := id
  int := F64.ofInt
  bin o a b s := (binF o a b, s)
  cmp c a b s := (.ok (compareDoubles (cmpOp c) a b), s)
  toInt a s := (PyLong_FromDouble a, s)

end PyLean.CoreLibs.Colorsys

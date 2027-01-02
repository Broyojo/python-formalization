import PyLean.Binary64.FloatObj

/-!
Python/pytime.c of CPython 3.15.2, as it is compiled for a 64-bit Linux: time_t, long and PyTime_t have 64 bits, int has 32, HAVE_CLOCK_GETTIME is set, CLOCK_HIGHRES is not, NDEBUG is set.

A C integer is an `Int`; `c64` is a signed operation, and gives `none` when the exact result does not fit, which C leaves undefined. A double is an `F64`. An out parameter that is left as it was is `none`. The functions of the system and of the C API that the file calls are in `World`.
-/

namespace PyLean.CoreLibs.Ptm
open PyLean.Binary64

def MAX : Int := 2 ^ 63 - 1
def MIN : Int := -(2 ^ 63)
/-- The values of a PyTime_t, a time_t, a long and a long long -/
def I64 (x : Int) : Prop := MIN ≤ x ∧ x ≤ MAX
instance (x : Int) : Decidable (I64 x) := inferInstanceAs (Decidable (_ ∧ _))
/-- A signed operation of 64 bits -/
def c64 (x : Int) : Option Int := if I64 x then some x else none

/-- The exception that is set: one of this file with its text, or another, of which the file asks only whether it is an OverflowError -/
inductive Exc where
  | overflow (text : String)
  | value (text : String)
  | other (overflows : Bool) (id : Nat)
  deriving DecidableEq, Repr

def Exc.isOverflow : Exc → Bool
  | .overflow _ => true
  | .value _ => false
  | .other b _ => b

structure St (S : Type) where
  exc : Option Exc
  errno : Int
  rest : S
  deriving DecidableEq, Repr

def St.set {S : Type} (s : St S) (e : Exc) : St S := { s with exc := some e }

/-- What the file calls. `gettime` and `getres` give `none` for an answer that is not 0. -/
structure World (O S T : Type) where
  isIndex : O → Bool
  asLongLong : O → St S → Int × St S
  asDouble : O → St S → F64 × St S
  fromLongLong : Int → St S → Option O × St S
  gettime : Int → St S → Option (Int × Int) × St S
  getres : Int → St S → Option (Int × Int) × St S
  /-- PyErr_SetFromErrno(PyExc_<cls>), which reads errno -/
  fromErrno : (cls : String) → St S → St S
  localtime : Int → St S → Option T × St S
  gmtime : Int → St S → Option T × St S

variable {O S T : Type}

/-- pytime.c:62-74; the fuel is enough, for y gets smaller -/
def gcdLoop : Nat → Int → Int → Int
  | 0, x, _ => x
  | n + 1, x, y => if y ≠ 0 then gcdLoop n y (x.tmod y) else x
def gcd_ (x y : Int) : Int := gcdLoop (y.toNat + 1) x y

/-- pytime.c:78-88: the code, and *frac -/
def fracSet_ (numer denom : Int) : Int × Option (Int × Int) :=
  if numer < 1 ∨ denom < 1 then (-1, none)
  else
    let gcd := gcd_ numer denom
    (0, some (numer.tdiv gcd, denom.tdiv gcd))

/-- 1e9 and 1e-9 -/
def e9 : F64 := F64.ofBits 0x41cdcd6500000000
def em9 : F64 := F64.ofBits 0x3e112e0be826d695

/-- pytime.c:92-95 -/
def resolution_ (numer denom : Int) : F64 := F64.div (F64.div (F64.ofInt numer) (F64.ofInt denom)) e9

/-- pytime.c:99-103 -/
def timeTOverflow_ (s : St S) : St S := s.set (.overflow "timestamp out of range for platform time_t")
/-- pytime.c:107-111 -/
def overflow_ (s : St S) : St S := s.set (.overflow "timestamp out of range for C PyTime_t")

/-- pytime.c:116-130: *t1 and the code. The differences in the tests fit, by the sign of t2. -/
def add_ (t1 t2 : Int) : Option (Int × Int) :=
  if t2 > 0 ∧ t1 > MAX - t2 then some (MAX, -1)
  else if t2 < 0 ∧ t1 < MIN - t2 then some (MIN, -1)
  else (c64 (t1 + t2)).map (·, 0)
/-- pytime.c:134-138 -/
def Add_ (t1 t2 : Int) : Option Int := (add_ t1 t2).map (·.1)

/-- pytime.c:142-151 -/
def mulCheck_ (a b : Int) : Bool := if b ≠ 0 then decide (a < MIN.tdiv b) || decide (MAX.tdiv b < a) else false
/-- pytime.c:156-167: *t and the code -/
def mul_ (t k : Int) : Option (Int × Int) :=
  if mulCheck_ t k then some (if t ≥ 0 then MAX else MIN, -1) else (c64 (t * k)).map (·, 0)
/-- pytime.c:172-176 -/
def Mul_ (t k : Int) : Option Int := (mul_ t k).map (·.1)

/-- pytime.c:180-201, with the fraction mul / div -/
def fracMul_ (ticks mul div : Int) : Option Int :=
  if div = 1 then Mul_ ticks mul
  else do
    let intpart := ticks.tdiv div
    let ticks := ticks.tmod div
    let m ← Mul_ ticks mul
    let remaining := m.tdiv div
    let p ← Mul_ intpart mul
    Add_ p remaining

/-- pytime.c:205-221 -/
def asTimeT_ (W : World O S T) (o : O) (s : St S) : Int × St S :=
  let (val, s) := W.asLongLong o s
  if val = -1 ∧ s.exc.isSome then
    (-1, if (s.exc.map Exc.isOverflow).getD false then timeTOverflow_ s else s)
  else (val, s)
/-- pytime.c:225-234 -/
def fromTimeT_ (W : World O S T) (t : Int) (s : St S) : Option O × St S := W.fromLongLong t s
/-- pytime.c:240-254, where both types have 64 bits: the code and *t2 -/
def narrow_ (t : Int) : Int × Int := (0, t)

/-- pytime.c:369-377 -/
def halfEven_ (x : F64) : F64 :=
  let rounded := F64.roundAway x
  if F64.eq (F64.sub x rounded).abs dHalf then F64.mul d2 (F64.roundAway (F64.div x d2)) else rounded
/-- pytime.c:381-401: 0 is FLOOR, 1 is CEILING, 2 is HALF_EVEN, and each other number is UP -/
def round_ (x : F64) (round : Int) : F64 :=
  if round = 2 then halfEven_ x
  else if round = 1 then F64.ceil x
  else if round = 0 then F64.floor x
  else if F64.ge x d0 then F64.ceil x else F64.floor x

/-- C modf(): the rest and the whole part, each with the sign of x -/
def modf (x : F64) : F64 × F64 :=
  if x.isNaN then (x, x) else if x.isInf then (F64.zero x.sign, x) else (F64.sub x (F64.trunc x), F64.trunc x)

/-- (double)PY_TIME_T_MIN -/
def dmin : F64 := F64.ofInt MIN

/-- What a function with two out parameters leaves: the code, *sec and *numerator -/
structure Two where
  code : Int
  sec : Option Int
  num : Option Int
  deriving DecidableEq, Repr

/-- pytime.c:405-449 -/
def doubleTo_ (d : F64) (idenominator round : Int) (s : St S) : Two × St S :=
  let denominator := F64.ofInt idenominator
  let (floatpart, intpart) := modf d
  let floatpart := F64.mul floatpart denominator
  let floatpart := round_ floatpart round
  let (floatpart, intpart) :=
    if F64.ge floatpart denominator then (F64.sub floatpart denominator, F64.add intpart d1)
    else if F64.lt floatpart d0 then (F64.add floatpart denominator, F64.sub intpart d1)
    else (floatpart, intpart)
  if !(F64.le dmin intpart && F64.lt intpart dmin.neg) then (⟨-1, none, none⟩, timeTOverflow_ s)
  else (⟨0, some intpart.truncInt, some floatpart.truncInt⟩, s)

def nan (s : St S) : St S := s.set (.value "Invalid value NaN (not a number)")

/-- pytime.c:453-480 -/
def objectTo_ (W : World O S T) (o : O) (denominator round : Int) (s : St S) : Two × St S :=
  if W.isIndex o then
    let (sec, s) := asTimeT_ W o s
    if sec = -1 ∧ s.exc.isSome then (⟨-1, some sec, some 0⟩, s) else (⟨0, some sec, some 0⟩, s)
  else
    let (d, s) := W.asDouble o s
    if F64.eq d dm1 ∧ s.exc.isSome then (⟨-1, none, some 0⟩, s)
    else if d.isNaN then (⟨-1, none, some 0⟩, nan s)
    else doubleTo_ d denominator round s

/-- pytime.c:484-518: the code and *sec -/
def objectToTimeT_ (W : World O S T) (o : O) (round : Int) (s : St S) : (Int × Option Int) × St S :=
  if W.isIndex o then
    let (sec, s) := asTimeT_ W o s
    if sec = -1 ∧ s.exc.isSome then ((-1, some sec), s) else ((0, some sec), s)
  else
    let (d, s) := W.asDouble o s
    if F64.eq d dm1 ∧ s.exc.isSome then ((-1, none), s)
    else if d.isNaN then ((-1, none), nan s)
    else
      let d := round_ d round
      let intpart := (modf d).2
      if !(F64.le dmin intpart && F64.lt intpart dmin.neg) then ((-1, none), timeTOverflow_ s)
      else ((0, some intpart.truncInt), s)

/-- pytime.c:522-526 -/
def objectToTimespec_ (W : World O S T) (o : O) (round : Int) (s : St S) : Two × St S := objectTo_ W o 1000000000 round s
/-- pytime.c:530-534 -/
def objectToTimeval_ (W : World O S T) (o : O) (round : Int) (s : St S) : Two × St S := objectTo_ W o 1000000 round s

/-- pytime.c:538-551 -/
def fromSeconds_ (seconds : Int) : Option Int := c64 (seconds * 1000000000)
/-- pytime.c:555-559 -/
def fromMicroseconds_ (us : Int) : Option Int := Mul_ us 1000

/-- pytime.c:564-584: the code and *tp -/
def fromTimespec_ (sec nsec : Int) (raise : Bool) (s : St S) : Option ((Int × Int) × St S) := do
  let (t, res1) ← mul_ sec 1000000000
  let (t, res2) ← add_ t nsec
  if raise ∧ (res1 < 0 ∨ res2 < 0) then return ((-1, t), overflow_ s)
  return ((0, t), s)
/-- pytime.c:587-590 -/
def FromTimespec_ (sec nsec : Int) (s : St S) : Option ((Int × Int) × St S) := fromTimespec_ sec nsec true s
/-- pytime.c:596-614 -/
def fromTimeval_ (sec usec : Int) (raise : Bool) (s : St S) : Option ((Int × Int) × St S) := do
  let (t, res1) ← mul_ sec 1000000000
  let usec ← c64 (usec * 1000)
  let (t, res2) ← add_ t usec
  if raise ∧ (res1 < 0 ∨ res2 < 0) then return ((-1, t), overflow_ s)
  return ((0, t), s)
/-- pytime.c:618-621 -/
def FromTimeval_ (sec usec : Int) (s : St S) : Option ((Int × Int) × St S) := fromTimeval_ sec usec true s

/-- pytime.c:626-647: the code and *tp -/
def fromDouble_ (value : F64) (round unit : Int) (s : St S) : (Int × Option Int) × St S :=
  let d := F64.mul value (F64.ofInt unit)
  let d := round_ d round
  if !(F64.le dmin d && F64.lt d dmin.neg) then ((-1, some 0), overflow_ s)
  else ((0, some d.truncInt), s)

/-- pytime.c:651-686 -/
def fromObject_ (W : World O S T) (o : O) (round unit : Int) (s : St S) : Option ((Int × Option Int) × St S) :=
  if W.isIndex o then
    let (sec, s) := W.asLongLong o s
    if sec = -1 ∧ s.exc.isSome then
      some ((-1, none), if (s.exc.map Exc.isOverflow).getD false then overflow_ s else s)
    else do
      let (ns, res) ← mul_ sec unit
      if res < 0 then return ((-1, none), overflow_ s)
      return ((0, some ns), s)
  else
    let (d, s) := W.asDouble o s
    if F64.eq d dm1 ∧ s.exc.isSome then some ((-1, none), s)
    else if d.isNaN then some ((-1, none), nan s)
    else some (fromDouble_ d round unit s)
/-- pytime.c:690-693 -/
def fromSecondsObject_ (W : World O S T) (o : O) (round : Int) (s : St S) := fromObject_ W o round 1000000000 s
/-- pytime.c:697-700 -/
def fromMillisecondsObject_ (W : World O S T) (o : O) (round : Int) (s : St S) := fromObject_ W o round 1000000 s

/-- pytime.c:704-720 -/
def asSecondsDouble_ (ns : Int) : F64 :=
  if ns.tmod 1000000000 = 0 then F64.ofInt (ns.tdiv 1000000000) else F64.div (F64.ofInt ns) e9
/-- pytime.c:724-727 -/
def fromSecondsDouble_ (seconds : F64) (round : Int) (s : St S) : (Int × Option Int) × St S := fromDouble_ seconds round 1000000000 s

/-- pytime.c:731-752 -/
def divideUp_ (t k : Int) : Option Int :=
  if t ≥ 0 then
    let q := t.tdiv k
    if t.tmod k ≠ 0 then c64 (q + 1) else some q
  else
    let q := t.tdiv k
    if t.tmod k ≠ 0 then c64 (q - 1) else some q

/-- Py_ABS -/
def cabs (x : Int) : Option Int := if x < 0 then c64 (-x) else some x

/-- pytime.c:756-794 -/
def divide_ (t k round : Int) : Option Int :=
  if round = 2 then do
    let x := t.tdiv k
    let r := t.tmod k
    let abs_r ← cabs r
    let abs_x ← cabs x
    if abs_r > k.tdiv 2 ∨ (abs_r = k.tdiv 2 ∧ abs_x.tmod 2 ≠ 0) then
      if t ≥ 0 then c64 (x + 1) else c64 (x - 1)
    else return x
  else if round = 1 then if t ≥ 0 then divideUp_ t k else some (t.tdiv k)
  else if round = 0 then if t ≥ 0 then some (t.tdiv k) else divideUp_ t k
  else divideUp_ t k

/-- pytime.c:802-822: the code, *pq and *pr -/
def divmod_ (t k : Int) : Option (Int × Int × Int) :=
  let q := t.tdiv k
  let r := t.tmod k
  if r < 0 then
    if q = MIN then some (-1, MIN, 0)
    else do
      let r ← c64 (r + k)
      let q ← c64 (q - 1)
      return (0, q, r)
  else some (0, q, r)

/-- pytime.c:835-838 -/
def asMicroseconds_ (ns round : Int) : Option Int := divide_ ns 1000 round
/-- pytime.c:842-845 -/
def asMilliseconds_ (ns round : Int) : Option Int := divide_ ns 1000000 round

/-- (int)x -/
def toInt32 (x : Int) : Int := (x + 2 ^ 31) % 2 ^ 32 - 2 ^ 31

/-- pytime.c:849-859: the code, *ptv_sec and *ptv_usec -/
def timeval_ (ns round : Int) : Option (Int × Int × Int) := do
  let us ← divide_ ns 1000 round
  let (res, sec, usec) ← divmod_ us 1000000
  return (res, sec, toInt32 usec)
/-- pytime.c:863-886: the code, tv->tv_sec and tv->tv_usec -/
def timevalStruct_ (t round : Int) (raise : Bool) (s : St S) : Option ((Int × Int × Int) × St S) := do
  let (res, sec, usec) ← timeval_ t round
  let (res2, sec) := narrow_ sec
  let usec := if res2 < 0 then 0 else usec
  if raise ∧ (res < 0 ∨ res2 < 0) then return ((-1, sec, usec), timeTOverflow_ s)
  return ((0, sec, usec), s)
/-- pytime.c:890-893 -/
def asTimeval_ (t round : Int) (s : St S) := timevalStruct_ t round true s
/-- pytime.c:897-900: the two fields -/
def asTimevalClamp_ (t round : Int) (s : St S) : Option ((Int × Int) × St S) := (timevalStruct_ t round false s).map fun r => (r.1.2, r.2)
/-- pytime.c:904-918: the code, *p_secs (`none` when it is left as it was) and *us -/
def asTimevalTimeT_ (t round : Int) (s : St S) : Option ((Int × Option Int × Int) × St S) := do
  let (res, secs, us) ← timeval_ t round
  if res < 0 then return ((-1, none, us), timeTOverflow_ s)
  let (res2, p) := narrow_ secs
  if res2 < 0 then return ((-1, some p, us), timeTOverflow_ s)
  return ((0, some p, us), s)

/-- pytime.c:923-939: the code, ts->tv_sec and ts->tv_nsec -/
def timespec_ (ns : Int) (raise : Bool) (s : St S) : Option ((Int × Int × Int) × St S) := do
  let (res, sec, nsec) ← divmod_ ns 1000000000
  let (res2, sec) := narrow_ sec
  let nsec := if res2 < 0 then 0 else nsec
  if raise ∧ (res < 0 ∨ res2 < 0) then return ((-1, sec, nsec), timeTOverflow_ s)
  return ((0, sec, nsec), s)
/-- pytime.c:942-945 -/
def asTimespecClamp_ (t : Int) (s : St S) : Option ((Int × Int) × St S) := (timespec_ t false s).map fun r => (r.1.2, r.2)
/-- pytime.c:948-951 -/
def asTimespec_ (t : Int) (s : St S) := timespec_ t true s

/-- _Py_clock_info_t; `none` is a resolution that is not written -/
structure Info where
  implementation : String
  monotonic : Int
  adjustable : Int
  resolution : Option F64
  deriving DecidableEq

/-- What a clock leaves: the code, *tp and *info -/
structure Clock where
  code : Int
  time : Option Int
  info : Option Info
  deriving DecidableEq

/-- (double)res.tv_sec + (double)res.tv_nsec * 1e-9 -/
def resOf (sec nsec : Int) : F64 := F64.add (F64.ofInt sec) (F64.mul (F64.ofInt nsec) em9)

/-- pytime.c:957-1059, with CLOCK_REALTIME (0) -/
def system_ (W : World O S T) (info raise : Bool) (s : St S) : Option (Clock × St S) :=
  match W.gettime 0 s with
  | (none, s) => some (⟨-1, none, none⟩, if raise then W.fromErrno "OSError" s else s)
  | (some (sec, nsec), s) => do
    let ((code, t), s) ← fromTimespec_ sec nsec raise s
    if code < 0 then return (⟨-1, some t, none⟩, s)
    if info then
      let i : Info := ⟨"clock_gettime(CLOCK_REALTIME)", 0, 1, none⟩
      match W.getres 0 s with
      | (some (a, b), s) => return (⟨0, some t, some { i with resolution := some (resOf a b) }⟩, s)
      | (none, s) => return (⟨0, some t, some { i with resolution := some em9 }⟩, s)
    return (⟨0, some t, none⟩, s)

/-- PyTime_Time() and its kind: *result is 0 after a failure -/
def orZero (r : Clock × St S) : (Int × Option Int) × St S :=
  if r.1.code < 0 then ((-1, some 0), r.2) else ((0, r.1.time), r.2)
/-- pytime.c:1063-1070 -/
def time_ (W : World O S T) (s : St S) : Option ((Int × Option Int) × St S) := (system_ W false true s).map orZero
/-- pytime.c:1074-1081 -/
def timeRaw_ (W : World O S T) (s : St S) : Option ((Int × Option Int) × St S) := (system_ W false false s).map orZero
/-- pytime.c:1085-1088 -/
def timeWithInfo_ (W : World O S T) (info : Bool) (s : St S) : Option (Clock × St S) := system_ W info true s

/-- pytime.c:1178-1187: PyStatus_Ok(), and nothing is done -/
def init_ (s : St S) : Bool × St S := (true, s)

/-- pytime.c:1191-1273, with CLOCK_MONOTONIC (1) -/
def monotonic_ (W : World O S T) (info raise : Bool) (s : St S) : Option (Clock × St S) :=
  match W.gettime 1 s with
  | (none, s) => some (⟨-1, none, none⟩, if raise then W.fromErrno "OSError" s else s)
  | (some (sec, nsec), s) => do
    let ((code, t), s) ← fromTimespec_ sec nsec raise s
    if code < 0 then return (⟨-1, some t, none⟩, s)
    if info then
      let i : Info := ⟨"clock_gettime(CLOCK_MONOTONIC)", 1, 0, none⟩
      match W.getres 1 s with
      | (none, s) => return (⟨-1, some t, some i⟩, W.fromErrno "OSError" s)
      | (some (a, b), s) => return (⟨0, some t, some { i with resolution := some (resOf a b) }⟩, s)
    return (⟨0, some t, none⟩, s)
/-- pytime.c:1277-1284 -/
def Monotonic_ (W : World O S T) (s : St S) : Option ((Int × Option Int) × St S) := (monotonic_ W false true s).map orZero
/-- pytime.c:1288-1295 -/
def monotonicRaw_ (W : World O S T) (s : St S) : Option ((Int × Option Int) × St S) := (monotonic_ W false false s).map orZero
/-- pytime.c:1299-1302 -/
def monotonicWithInfo_ (W : World O S T) (info : Bool) (s : St S) : Option (Clock × St S) := monotonic_ W info true s
/-- pytime.c:1306-1309 -/
def perfWithInfo_ (W : World O S T) (info : Bool) (s : St S) : Option (Clock × St S) := monotonicWithInfo_ W info s
/-- pytime.c:1313-1316 -/
def perf_ (W : World O S T) (s : St S) := Monotonic_ W s
/-- pytime.c:1320-1323 -/
def perfRaw_ (W : World O S T) (s : St S) := monotonicRaw_ W s

def EINVAL : Int := 22
/-- pytime.c:1327-1366: the code and *tm -/
def localtime_ (W : World O S T) (t : Int) (s : St S) : (Int × Option T) × St S :=
  match W.localtime t { s with errno := 0 } with
  | (none, s) =>
    let s := if s.errno = 0 then { s with errno := EINVAL } else s
    ((-1, none), W.fromErrno "OSError" s)
  | (some tm, s) => ((0, some tm), s)
/-- pytime.c:1370-1398 -/
def gmtime_ (W : World O S T) (t : Int) (s : St S) : (Int × Option T) × St S :=
  match W.gmtime t s with
  | (none, s) =>
    let s := if s.errno = 0 then { s with errno := EINVAL } else s
    ((-1, none), W.fromErrno "OSError" s)
  | (some tm, s) => ((0, some tm), s)

/-- pytime.c:1402-1408 -/
def deadlineInit_ (W : World O S T) (timeout : Int) (s : St S) : Option (Int × St S) := do
  let ((_, now), s) ← monotonicRaw_ W s
  let now ← now
  let r ← Add_ now timeout
  return (r, s)
/-- pytime.c:1412-1418 -/
def deadlineGet_ (W : World O S T) (deadline : Int) (s : St S) : Option (Int × St S) := do
  let ((_, now), s) ← monotonicRaw_ W s
  let now ← now
  let r ← c64 (deadline - now)
  return (r, s)

end PyLean.CoreLibs.Ptm

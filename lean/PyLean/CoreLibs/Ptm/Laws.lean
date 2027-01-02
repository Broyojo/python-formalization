import PyLean.CoreLibs.Ptm.Model

/-! What the functions of Python/pytime.c give, for every input: exact quotients, rounded as the mode says, and the clamps. -/

namespace PyLean.CoreLibs.Ptm
open PyLean.Binary64

/-- The value of a PyTime_t that is nearest to x -/
def clamp (x : Int) : Int := if x < MIN then MIN else if MAX < x then MAX else x
/-- 0, or -1 when x does not fit -/
def code (x : Int) : Int := if I64 x then 0 else -1

/-- q rounded to a whole number: 2 to the nearest, and halfway to the even one; 1 up; 0 down; each other mode away from 0 -/
def rq (mode : Int) (q : Rat) : Int :=
  if mode = 2 then
    if q - q.floor < 1 / 2 then q.floor else if 1 / 2 < q - q.floor then q.floor + 1
    else if q.floor % 2 = 0 then q.floor else q.floor + 1
  else if mode = 1 then q.ceil
  else if mode = 0 then q.floor
  else if 0 ≤ q then q.ceil else q.floor

/-- The whole part of a double, to 0 -/
def whole (d : F64) : Int := if d.toRat < 0 then d.toRat.ceil else d.toRat.floor

/-- y is the double with the value n -/
def Is (y : F64) (n : Int) : Prop := y.isFinite = true ∧ y.toRat = (n : Rat)
instance (y : F64) (n : Int) : Decidable (Is y n) := inferInstanceAs (Decidable (_ ∧ _))

/-- A double d > -inf in units of 1 / den: the whole part is exact, and the rest times den is one rounding of a double, which the mode rounds to a whole number -/
def units (d : F64) (den mode : Int) : Int := whole d * den + rq mode (F64.mul (F64.sub d (F64.trunc d)) (F64.ofInt den)).toRat

def TIME_T : Exc := .overflow "timestamp out of range for platform time_t"
def PYTIME : Exc := .overflow "timestamp out of range for C PyTime_t"
def NAN : Exc := .value "Invalid value NaN (not a number)"

/-- sec * 10 ** 9 + more, clamped after each step -/
def nanos (sec more : Int) : Int := clamp (clamp (sec * 1000000000) + more)
/-- Both steps fit -/
def Fits (sec more : Int) : Prop := I64 (sec * 1000000000) ∧ I64 (sec * 1000000000 + more)
instance (a b : Int) : Decidable (Fits a b) := inferInstanceAs (Decidable (_ ∧ _))

/-- PyLong_AsLongLong() or PyFloat_AsDouble() failed: the exception that it left -/
def failed (minus : Bool) (s : St S) : Option Exc := if minus then s.exc else none

/-- What an answer of a clock makes: with `raise` an OverflowError when it does not fit, else the clamped time -/
def told (sec nsec : Int) (raise : Bool) (s : St S) : (Int × Int) × St S :=
  if Fits sec nsec then ((0, sec * 1000000000 + nsec), s)
  else if raise then ((-1, nanos sec nsec), s.set PYTIME) else ((0, nanos sec nsec), s)

/-- The types of C: a long long, and the two fields of a struct timespec -/
def Typed (W : World O S T) : Prop :=
  (∀ o s, I64 (W.asLongLong o s).1) ∧ (∀ i s a b s', W.gettime i s = (some (a, b), s') → I64 a ∧ I64 b)

/-- A clock i, with its name: `raise` and `info` as in C; `get` is what a failure of clock_getres() gives -/
def ClockSays (W : World O S T) (i : Int) (name : String) (mono adj : Int) (get : Int → St S → Clock × St S)
    (info raise : Bool) (s : St S) (r : Option (Clock × St S)) : Prop :=
  match W.gettime i s with
  | (none, s1) => r = some (⟨-1, none, none⟩, if raise then W.fromErrno "OSError" s1 else s1)
  | (some (a, b), s1) =>
    if raise = true ∧ ¬ Fits a b then r = some (⟨-1, some (nanos a b), none⟩, s1.set PYTIME)
    else if info then
      match W.getres i s1 with
      | (some (x, y), s2) => r = some (⟨0, some (nanos a b), some ⟨name, mono, adj, some (F64.add (F64.ofInt x) (F64.mul (F64.ofInt y) em9))⟩⟩, s2)
      | (none, s2) => r = some (get (nanos a b) s2)
    else r = some (⟨0, some (nanos a b), none⟩, s1)

/-- The same without info, where a failure makes *result 0 -/
def TimeSays (W : World O S T) (i : Int) (raise : Bool) (s : St S) (r : Option ((Int × Option Int) × St S)) : Prop :=
  match W.gettime i s with
  | (none, s1) => r = some ((-1, some 0), if raise then W.fromErrno "OSError" s1 else s1)
  | (some (a, b), s1) =>
    if raise = true ∧ ¬ Fits a b then r = some ((-1, some 0), s1.set PYTIME) else r = some ((0, some (nanos a b)), s1)

/-- clock_getres() failed: for the wall clock the resolution is 1e-9, for the other it is an OSError -/
def systemRes (t : Int) (s : St S) : Clock × St S := (⟨0, some t, some ⟨"clock_gettime(CLOCK_REALTIME)", 0, 1, some em9⟩⟩, s)
def monoRes (W : World O S T) (t : Int) (s : St S) : Clock × St S := (⟨-1, some t, some ⟨"clock_gettime(CLOCK_MONOTONIC)", 1, 0, none⟩⟩, W.fromErrno "OSError" s)

/-- The time of the deadline functions: 0 when there is no clock -/
def now (W : World O S T) (s : St S) : Int × St S :=
  match W.gettime 1 s with
  | (none, s1) => (0, s1)
  | (some (a, b), s1) => (nanos a b, s1)

/-- localtime_r() or gmtime_r() gave NULL: errno, or EINVAL when it is 0 -/
def TmSays (W : World O S T) (r : Option T × St S) (o : (Int × Option T) × St S) : Prop :=
  match r with
  | (some tm, s) => o = ((0, some tm), s)
  | (none, s) => o = ((-1, none), W.fromErrno "OSError" { s with errno := if s.errno = 0 then 22 else s.errno })

/-- The functions -/
structure Fns (O S T : Type) where
  gcd : Int → Int → Int
  fracSet : Int → Int → Int × Option (Int × Int)
  resolution : Int → Int → F64
  timeTOverflow : St S → St S
  overflow : St S → St S
  add : Int → Int → Option (Int × Int)
  Add : Int → Int → Option Int
  mulCheck : Int → Int → Bool
  mul : Int → Int → Option (Int × Int)
  Mul : Int → Int → Option Int
  fracMul : Int → Int → Int → Option Int
  asTimeT : O → St S → Int × St S
  fromTimeT : Int → St S → Option O × St S
  narrow : Int → Int × Int
  halfEven : F64 → F64
  round : F64 → Int → F64
  doubleTo : F64 → Int → Int → St S → Two × St S
  objectTo : O → Int → Int → St S → Two × St S
  objectToTimeT : O → Int → St S → (Int × Option Int) × St S
  objectToTimespec : O → Int → St S → Two × St S
  objectToTimeval : O → Int → St S → Two × St S
  fromSeconds : Int → Option Int
  fromMicroseconds : Int → Option Int
  fromTimespec : Int → Int → Bool → St S → Option ((Int × Int) × St S)
  FromTimespec : Int → Int → St S → Option ((Int × Int) × St S)
  fromTimeval : Int → Int → Bool → St S → Option ((Int × Int) × St S)
  FromTimeval : Int → Int → St S → Option ((Int × Int) × St S)
  fromDouble : F64 → Int → Int → St S → (Int × Option Int) × St S
  fromObject : O → Int → Int → St S → Option ((Int × Option Int) × St S)
  fromSecondsObject : O → Int → St S → Option ((Int × Option Int) × St S)
  fromMillisecondsObject : O → Int → St S → Option ((Int × Option Int) × St S)
  asSecondsDouble : Int → F64
  fromSecondsDouble : F64 → Int → St S → (Int × Option Int) × St S
  divideUp : Int → Int → Option Int
  divide : Int → Int → Int → Option Int
  divmod : Int → Int → Option (Int × Int × Int)
  asMicroseconds : Int → Int → Option Int
  asMilliseconds : Int → Int → Option Int
  timeval : Int → Int → Option (Int × Int × Int)
  timevalStruct : Int → Int → Bool → St S → Option ((Int × Int × Int) × St S)
  asTimeval : Int → Int → St S → Option ((Int × Int × Int) × St S)
  asTimevalClamp : Int → Int → St S → Option ((Int × Int) × St S)
  asTimevalTimeT : Int → Int → St S → Option ((Int × Option Int × Int) × St S)
  timespec : Int → Bool → St S → Option ((Int × Int × Int) × St S)
  asTimespecClamp : Int → St S → Option ((Int × Int) × St S)
  asTimespec : Int → St S → Option ((Int × Int × Int) × St S)
  system : Bool → Bool → St S → Option (Clock × St S)
  time : St S → Option ((Int × Option Int) × St S)
  timeRaw : St S → Option ((Int × Option Int) × St S)
  timeWithInfo : Bool → St S → Option (Clock × St S)
  init : St S → Bool × St S
  monotonic : Bool → Bool → St S → Option (Clock × St S)
  Monotonic : St S → Option ((Int × Option Int) × St S)
  monotonicRaw : St S → Option ((Int × Option Int) × St S)
  monotonicWithInfo : Bool → St S → Option (Clock × St S)
  perfWithInfo : Bool → St S → Option (Clock × St S)
  perf : St S → Option ((Int × Option Int) × St S)
  perfRaw : St S → Option ((Int × Option Int) × St S)
  localtime : Int → St S → (Int × Option T) × St S
  gmtime : Int → St S → (Int × Option T) × St S
  deadlineInit : Int → St S → Option (Int × St S)
  deadlineGet : Int → St S → Option (Int × St S)

/-- The functions as they are written -/
def fns (W : World O S T) : Fns O S T :=
  ⟨gcd_, fracSet_, resolution_, timeTOverflow_, overflow_, add_, Add_, mulCheck_, mul_, Mul_, fracMul_, asTimeT_ W, fromTimeT_ W, narrow_, halfEven_, round_, doubleTo_, objectTo_ W, objectToTimeT_ W, objectToTimespec_ W, objectToTimeval_ W, fromSeconds_, fromMicroseconds_, fromTimespec_, FromTimespec_, fromTimeval_, FromTimeval_, fromDouble_, fromObject_ W, fromSecondsObject_ W, fromMillisecondsObject_ W, asSecondsDouble_, fromSecondsDouble_, divideUp_, divide_, divmod_, asMicroseconds_, asMilliseconds_, timeval_, timevalStruct_, asTimeval_, asTimevalClamp_, asTimevalTimeT_, timespec_, asTimespecClamp_, asTimespec_, system_ W, time_ W, timeRaw_ W, timeWithInfo_ W, init_, monotonic_ W, Monotonic_ W, monotonicRaw_ W, monotonicWithInfo_ W, perfWithInfo_ W, perf_ W, perfRaw_ W, localtime_ W, gmtime_ W, deadlineInit_ W, deadlineGet_ W⟩

/-- A double to seconds and a numerator -/
def DoubleSays (d : F64) (den mode : Int) (s : St S) (r : Two × St S) : Prop :=
  if d.isFinite = true ∧ I64 (units d den mode / den) then r = (⟨0, some (units d den mode / den), some (units d den mode % den)⟩, s)
  else r = (⟨-1, none, none⟩, s.set TIME_T)

/-- An object to seconds and a numerator -/
def ObjectSays (W : World O S T) (o : O) (den mode : Int) (s : St S) (r : Two × St S) : Prop :=
  if W.isIndex o then
    match W.asLongLong o s with
    | (v, s1) => match failed (v == -1) s1 with
      | some e => r = (⟨-1, some (-1), some 0⟩, s1.set (if e.isOverflow then TIME_T else e))
      | none => r = (⟨0, some v, some 0⟩, s1)
  else
    match W.asDouble o s with
    | (d, s1) => match failed (F64.eq d dm1) s1 with
      | some _ => r = (⟨-1, none, some 0⟩, s1)
      | none => if d.isNaN then r = (⟨-1, none, some 0⟩, s1.set NAN) else DoubleSays d den mode s1 r

/-- An object to seconds -/
def SecondsSays (W : World O S T) (o : O) (mode : Int) (s : St S) (r : (Int × Option Int) × St S) : Prop :=
  if W.isIndex o then
    match W.asLongLong o s with
    | (v, s1) => match failed (v == -1) s1 with
      | some e => r = ((-1, some (-1)), s1.set (if e.isOverflow then TIME_T else e))
      | none => r = ((0, some v), s1)
  else
    match W.asDouble o s with
    | (d, s1) => match failed (F64.eq d dm1) s1 with
      | some _ => r = ((-1, none), s1)
      | none => if d.isNaN then r = ((-1, none), s1.set NAN)
        else if d.isFinite = true ∧ I64 (rq mode d.toRat) then r = ((0, some (rq mode d.toRat)), s1)
        else r = ((-1, none), s1.set TIME_T)

/-- A double times unit: the product is one rounding of a double, which the mode rounds to a whole number -/
def ProductSays (d : F64) (mode unit : Int) (s : St S) (r : (Int × Option Int) × St S) : Prop :=
  let p := F64.mul d (F64.ofInt unit)
  if p.isFinite = true ∧ I64 (rq mode p.toRat) then r = ((0, some (rq mode p.toRat)), s) else r = ((-1, some 0), s.set PYTIME)

/-- An object times unit -/
def TimesSays (W : World O S T) (o : O) (mode unit : Int) (s : St S) (r : Option ((Int × Option Int) × St S)) : Prop :=
  if W.isIndex o then
    match W.asLongLong o s with
    | (v, s1) => match failed (v == -1) s1 with
      | some e => r = some ((-1, none), s1.set (if e.isOverflow then PYTIME else e))
      | none => if I64 (v * unit) then r = some ((0, some (v * unit)), s1) else r = some ((-1, none), s1.set PYTIME)
  else
    match W.asDouble o s with
    | (d, s1) => match failed (F64.eq d dm1) s1 with
      | some _ => r = some ((-1, none), s1)
      | none => if d.isNaN then r = some ((-1, none), s1.set NAN) else ∃ q, r = some q ∧ ProductSays d mode unit s1 q

/-- t nanoseconds as microseconds, rounded -/
def us (t mode : Int) : Int := rq mode ((t : Rat) / 1000)

/-- The laws -/
structure Law (W : World O S T) (F : Fns O S T) : Prop where
  gcd : ∀ x y, 1 ≤ x → 1 ≤ y → F.gcd x y = (Int.gcd x y : Int)
  fracSet : ∀ n d, (n < 1 ∨ d < 1 → F.fracSet n d = (-1, none)) ∧ (1 ≤ n → 1 ≤ d → (F.fracSet n d).1 = 0 ∧ match (F.fracSet n d).2 with
    | none => False
    | some (a, b) => 1 ≤ a ∧ 1 ≤ b ∧ a * d = b * n ∧ Int.gcd a b = 1)
  resolution : ∀ n d, F.resolution n d = F64.div (F64.div (F64.ofInt n) (F64.ofInt d)) (F64.ofInt 1000000000)
  timeTOverflow : ∀ s, F.timeTOverflow s = s.set TIME_T
  overflow : ∀ s, F.overflow s = s.set PYTIME
  add : ∀ a b, I64 a → I64 b → F.add a b = some (clamp (a + b), code (a + b))
  Add : ∀ a b, I64 a → I64 b → F.Add a b = some (clamp (a + b))
  mulCheck : ∀ a b, I64 a → 0 ≤ b → (F.mulCheck a b = true ↔ ¬ I64 (a * b))
  mul : ∀ a b, I64 a → 0 ≤ b → F.mul a b = some (clamp (a * b), code (a * b))
  Mul : ∀ a b, I64 a → 0 ≤ b → F.Mul a b = some (clamp (a * b))
  fracMul : ∀ t n d, I64 t → 0 ≤ n → 1 ≤ d →
    F.fracMul t n d = some (if I64 (t.tmod d * n) then clamp ((t * n).tdiv d) else clamp (clamp (t.tdiv d * n) + (clamp (t.tmod d * n)).tdiv d))
  asTimeT : ∀ o s, match W.asLongLong o s with
    | (v, s1) => match failed (v == -1) s1 with
      | some e => F.asTimeT o s = (-1, s1.set (if e.isOverflow then TIME_T else e))
      | none => F.asTimeT o s = (v, s1)
  fromTimeT : ∀ t s, F.fromTimeT t s = W.fromLongLong t s
  narrow : ∀ t, F.narrow t = (0, t)
  halfEven : ∀ x, (x.isFinite = true → Is (F.halfEven x) (rq 2 x.toRat)) ∧ (x.isInf = true → F.halfEven x = x) ∧ (x.isNaN = true → (F.halfEven x).isNaN = true)
  round : ∀ x m, (x.isFinite = true → Is (F.round x m) (rq m x.toRat)) ∧ (x.isInf = true → F.round x m = x) ∧ (x.isNaN = true → (F.round x m).isNaN = true)
  doubleTo : ∀ d den m s, den = 1000000 ∨ den = 1000000000 → DoubleSays d den m s (F.doubleTo d den m s)
  objectTo : ∀ o den m s, den = 1000000 ∨ den = 1000000000 → ObjectSays W o den m s (F.objectTo o den m s)
  objectToTimeT : ∀ o m s, SecondsSays W o m s (F.objectToTimeT o m s)
  objectToTimespec : ∀ o m s, ObjectSays W o 1000000000 m s (F.objectToTimespec o m s)
  objectToTimeval : ∀ o m s, ObjectSays W o 1000000 m s (F.objectToTimeval o m s)
  fromSeconds : ∀ n, -2147483648 ≤ n → n ≤ 2147483647 → F.fromSeconds n = some (n * 1000000000)
  fromMicroseconds : ∀ n, I64 n → F.fromMicroseconds n = some (clamp (n * 1000))
  fromTimespec : ∀ a b r s, I64 a → I64 b → F.fromTimespec a b r s = some (told a b r s)
  FromTimespec : ∀ a b s, I64 a → I64 b → F.FromTimespec a b s = some (told a b true s)
  fromTimeval : ∀ a b r s, I64 a → I64 b → F.fromTimeval a b r s = if I64 (b * 1000) then some (told a (b * 1000) r s) else none
  FromTimeval : ∀ a b s, I64 a → I64 b → F.FromTimeval a b s = if I64 (b * 1000) then some (told a (b * 1000) true s) else none
  fromDouble : ∀ d m u s, ProductSays d m u s (F.fromDouble d m u s)
  fromObject : ∀ o m u s, 0 ≤ u → TimesSays W o m u s (F.fromObject o m u s)
  fromSecondsObject : ∀ o m s, TimesSays W o m 1000000000 s (F.fromSecondsObject o m s)
  fromMillisecondsObject : ∀ o m s, TimesSays W o m 1000000 s (F.fromMillisecondsObject o m s)
  asSecondsDouble : ∀ n, F.asSecondsDouble n = if n % 1000000000 = 0 then F64.ofInt (n / 1000000000) else F64.div (F64.ofInt n) (F64.ofInt 1000000000)
  fromSecondsDouble : ∀ d m s, ProductSays d m 1000000000 s (F.fromSecondsDouble d m s)
  divideUp : ∀ t k, I64 t → 1 < k → F.divideUp t k = some (rq 3 ((t : Rat) / k))
  divide : ∀ t k m, I64 t → 1 < k → k % 2 = 0 → I64 k → F.divide t k m = some (rq m ((t : Rat) / k))
  divmod : ∀ t k, I64 t → 1 < k → I64 k → F.divmod t k = some (0, t / k, t % k)
  asMicroseconds : ∀ t m, I64 t → F.asMicroseconds t m = some (rq m ((t : Rat) / 1000))
  asMilliseconds : ∀ t m, I64 t → F.asMilliseconds t m = some (rq m ((t : Rat) / 1000000))
  timeval : ∀ t m, I64 t → F.timeval t m = some (0, us t m / 1000000, us t m % 1000000)
  timevalStruct : ∀ t m r s, I64 t → F.timevalStruct t m r s = some ((0, us t m / 1000000, us t m % 1000000), s)
  asTimeval : ∀ t m s, I64 t → F.asTimeval t m s = some ((0, us t m / 1000000, us t m % 1000000), s)
  asTimevalClamp : ∀ t m s, I64 t → F.asTimevalClamp t m s = some ((us t m / 1000000, us t m % 1000000), s)
  asTimevalTimeT : ∀ t m s, I64 t → F.asTimevalTimeT t m s = some ((0, some (us t m / 1000000), us t m % 1000000), s)
  timespec : ∀ t r s, I64 t → F.timespec t r s = some ((0, t / 1000000000, t % 1000000000), s)
  asTimespecClamp : ∀ t s, I64 t → F.asTimespecClamp t s = some ((t / 1000000000, t % 1000000000), s)
  asTimespec : ∀ t s, I64 t → F.asTimespec t s = some ((0, t / 1000000000, t % 1000000000), s)
  system : ∀ i r s, ClockSays W 0 "clock_gettime(CLOCK_REALTIME)" 0 1 systemRes i r s (F.system i r s)
  time : ∀ s, TimeSays W 0 true s (F.time s)
  timeRaw : ∀ s, TimeSays W 0 false s (F.timeRaw s)
  timeWithInfo : ∀ i s, ClockSays W 0 "clock_gettime(CLOCK_REALTIME)" 0 1 systemRes i true s (F.timeWithInfo i s)
  init : ∀ s, F.init s = (true, s)
  monotonic : ∀ i r s, ClockSays W 1 "clock_gettime(CLOCK_MONOTONIC)" 1 0 (monoRes W) i r s (F.monotonic i r s)
  Monotonic : ∀ s, TimeSays W 1 true s (F.Monotonic s)
  monotonicRaw : ∀ s, TimeSays W 1 false s (F.monotonicRaw s)
  monotonicWithInfo : ∀ i s, ClockSays W 1 "clock_gettime(CLOCK_MONOTONIC)" 1 0 (monoRes W) i true s (F.monotonicWithInfo i s)
  perfWithInfo : ∀ i s, ClockSays W 1 "clock_gettime(CLOCK_MONOTONIC)" 1 0 (monoRes W) i true s (F.perfWithInfo i s)
  perf : ∀ s, TimeSays W 1 true s (F.perf s)
  perfRaw : ∀ s, TimeSays W 1 false s (F.perfRaw s)
  localtime : ∀ t s, TmSays W (W.localtime t { s with errno := 0 }) (F.localtime t s)
  gmtime : ∀ t s, TmSays W (W.gmtime t s) (F.gmtime t s)
  deadlineInit : ∀ t s, I64 t → F.deadlineInit t s = some (clamp ((now W s).1 + t), (now W s).2)
  deadlineGet : ∀ d s, F.deadlineGet d s = if I64 (d - (now W s).1) then some (d - (now W s).1, (now W s).2) else none

end PyLean.CoreLibs.Ptm

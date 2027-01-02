import PyLean.CoreLibs.Tmk.Model

/-! What the conversions of times, strftime(), the time zone functions and the module itself do. -/

namespace PyLean.CoreLibs.Tmk
open PyLean.Binary64 (F64)
variable {S : Type}

/-- Calls one after the other whose answers are not looked at -/
def does (W : World S) (l : List Call) (s : S) : S := l.foldl (fun s c => (W.ask c s).2) s
def gives (W : World S) (c : Call) (s : S) : Obj × S := ((W.ask c s).1.r.toNat, (W.ask c s).2)

/-- One item of the struct_time v, unless an item before it could not be made -/
def putItem (W : World S) (v : Obj) (r : Bool × S) (i : Nat) (c : Call) : Bool × S :=
  let o := gives W c r.2
  if r.1 = false then r else if o.1 = 0 then (false, does W [.decref v] o.2) else (true, does W [.setItem v i o.1] o.2)
/-- The struct_time of a struct tm: the year and the months and days of Python, and Monday is 0 -/
def TupleOf (W : World S) (p : Tm) (s : S) : Obj × S :=
  let v := gives W .newStruct s
  let wrap (x : Int) : Int := (x + 2147483648) % 4294967296 - 2147483648
  let r := ([.long (wrap (p.year + 1900)), .long (wrap (p.mon + 1)), .long p.mday, .long p.hour, .long p.min, .long p.sec,
    .long ((wrap (p.wday + 6)).tmod 7), .long (wrap (p.yday + 1)), .long p.isdst, .decodeLocale p.zone, .long p.gmtoff] : List Call).zipIdx.foldl (fun r c => putItem W v.1 r c.2 c.1) (true, v.2)
  if v.1 = 0 then (0, v.2) else (if r.1 then v.1 else 0, r.2)
/-- The argument of gmtime(), localtime() and ctime(): now for None or for none, else a number rounded down -/
def Seconds (W : World S) (format : String) (s : S) : Option Int × S :=
  let p := W.ask (.parse format) s
  let o := (p.1.xs.getD 0 0).toNat
  let t := W.ask (.toTimeT o 0) p.2
  if p.1.r = 0 then (none, p.2)
  else if o ≤ 1 then (some (W.ask .time p.2).1.r, (W.ask .time p.2).2)
  else (if t.1.r = -1 then none else some (t.1.xs.getD 0 0), t.2)
/-- The struct tm that a function of the system makes of the seconds -/
def Broken (W : World S) (f : Int → Call) (r : Option Int × S) : Option Tm × S :=
  match r with
  | (none, s) => (none, s)
  | (some t, s) => let a := W.ask (f t) s; (if a.1.r = 0 then some a.1.tm else none, a.2)
def Tuple (W : World S) (module : Obj) (r : Option Tm × S) : Obj × S :=
  match r with | (none, s) => (0, s) | (some p, s) => TupleOf W p (does W [.moduleState module] s)

/-- The nine ints of a time tuple as C has them: months and days of the year from 0, Sunday is 0 -/
def fields (x : List Int) : Tm :=
  let wrap (x : Int) : Int := (x + 2147483648) % 4294967296 - 2147483648
  ⟨x.getD 0 0 - 1900, wrap (x.getD 1 0 - 1), x.getD 2 0, x.getD 3 0, x.getD 4 0, x.getD 5 0, (wrap (x.getD 6 0 + 1)).tmod 7, wrap (x.getD 7 0 - 1), x.getD 8 0, none, 0⟩
/-- tm_zone and tm_gmtoff, where the tuple is a struct_time and they are not None -/
def Zoned (W : World S) (o : Obj) (p : Tm) (s : S) : Option Tm × S :=
  let k := W.ask (.isStruct o) s
  let i := gives W (.getItem o 9) k.2
  let z := W.ask (.asUtf8 i.1) i.2
  let j := gives W (.getItem o 10) (if i.1 = 1 then i.2 else z.2)
  let n := W.ask (.asLong j.1) j.2
  let e := W.ask .occurred n.2
  let zone := if i.1 = 1 then none else z.1.text
  if k.1.r = 0 then (some p, k.2)
  else if i.1 ≠ 1 ∧ z.1.text = none then (none, z.2)
  else if j.1 = 1 then (some { p with zone := zone }, j.2)
  else (if e.1.r = 0 then some { p with zone := zone, gmtoff := n.1.r } else none, e.2)
def FromTuple (W : World S) (o : Obj) (format : String) (s : S) : Option Tm × S :=
  let t := W.ask (.isTuple o) s
  let x := W.ask (.parseOf o format) t.2
  if t.1.r = 0 then (none, does W [.raise "TypeError" "Tuple or struct_time argument required"] t.2)
  else if x.1.r = 0 then (none, x.2)
  else if x.1.xs.getD 0 0 < -2147481748 then (none, does W [.raise "OverflowError" "year out of range"] x.2)
  else Zoned W o (fields x.1.xs) x.2
/-- The first field out of its range, in this order; a month, a day and a day of the year of 0 are the first ones. -/
def wrongField (b : Tm) : Option String :=
  (([(-1 ≤ b.mon ∧ b.mon ≤ 11, "month"), (0 ≤ b.mday ∧ b.mday ≤ 31, "day of month"), (0 ≤ b.hour ∧ b.hour ≤ 23, "hour"), (0 ≤ b.min ∧ b.min ≤ 59, "minute"), (0 ≤ b.sec ∧ b.sec ≤ 61, "seconds"),
    (0 ≤ b.wday, "day of week"), (-1 ≤ b.yday ∧ b.yday ≤ 365, "day of year")] : List (Bool × String)).find? (fun c => !c.1)).map (·.2 ++ " out of range")
def Checked (W : World S) (b : Tm) (s : S) : Option Tm × S :=
  match wrongField b with
  | some t => (none, does W [.raise "ValueError" t] s)
  | none => (some { b with mon := max b.mon 0, mday := max b.mday 1, yday := max b.yday 0 }, s)
/-- The time of asctime() and strftime(): now, as local time, or the tuple, checked -/
def Given (W : World S) (o : Obj) (format : String) (s : S) : Option Tm × S :=
  if o = 0 then Broken W .localtime (some (W.ask .time s).1.r, (W.ask .time s).2)
  else match FromTuple W o format s with | (none, s) => (none, s) | (some b, s) => Checked W b s

/-- wcsftime() with a buffer of this size, in the block b, and with one of the double size as long as the answer is empty and the size is below 256 times the length of the format -/
inductive Grown (W : World S) (format : List Nat) (tm : Tm) : Obj → Nat → S → (Obj × Obj × Nat) × S → Prop
  | huge {b n s} : 2305843009213693951 < n → Grown W format tm b n s ((0, b, n), does W [.noMemory] s)
  | none {b n s} : n ≤ 2305843009213693951 → (gives W (.realloc b (4 * n)) s).1 = 0 →
      Grown W format tm b n s ((0, 0, n), does W [.free b, .noMemory] (gives W (.realloc b (4 * n)) s).2)
  | again {b n s r} : n ≤ 2305843009213693951 → (gives W (.realloc b (4 * n)) s).1 ≠ 0 →
      (W.ask (.wcsftime n format tm) (gives W (.realloc b (4 * n)) s).2).1.text.getD [] = [] → n < 256 * format.length →
      Grown W format tm (gives W (.realloc b (4 * n)) s).1 (2 * n) (W.ask (.wcsftime n format tm) (gives W (.realloc b (4 * n)) s).2).2 r → Grown W format tm b n s r
  | done {b n s a} : n ≤ 2305843009213693951 → (gives W (.realloc b (4 * n)) s).1 ≠ 0 →
      W.ask (.wcsftime n format tm) (gives W (.realloc b (4 * n)) s).2 = a → a.1.text.getD [] ≠ [] ∨ 256 * format.length ≤ n →
      Grown W format tm b n s (((gives W (.fromWide (a.1.text.getD [])) a.2).1, (gives W (.realloc b (4 * n)) s).1, n), (gives W (.fromWide (a.1.text.getD [])) a.2).2)

/-- A format in its parts: characters of ASCII but NUL, which go to wcsftime(), and then the ones up to the next "%", which are copied -/
def Parts : Nat → List Nat → List (List Nat × List Nat)
  | 0, _ => []
  | n + 1, l =>
    let a := l.takeWhile fun c => 0 < c ∧ c < 128
    let m := l.dropWhile fun c => 0 < c ∧ c < 128
    if l = [] then [] else (a, m.takeWhile (· ≠ 37)) :: Parts n (m.dropWhile (· ≠ 37))
/-- What is written so far: whether no step failed, the buffer with its size, and the place in the format -/
structure Writing where
  ok : Bool
  buf : Obj
  size : Nat
  at_ : Nat
/-- One part: the text of its first half is written, when there is one, and then the other half. -/
def Write (W : World S) (one : List Nat → Obj → Nat → S → (Obj × Obj × Nat) × S) (writer format : Obj) (r : Writing × S) (p : List Nat × List Nat) : Writing × S :=
  let (r, s) := r
  let u := one p.1 r.buf r.size s
  let w := W.ask (.writeStr writer u.1.1) u.2
  let i := r.at_ + p.1.length
  let copy (buf : Obj) (size : Nat) (s : S) : Writing × S :=
    let c := W.ask (.writeSub writer format i (i + p.2.length)) s
    (⟨decide (0 ≤ c.1.r), buf, size, i + p.2.length⟩, c.2)
  if r.ok = false then (r, s)
  else if p.1 = [] then copy r.buf r.size s
  else if u.1.1 = 0 then (⟨false, u.1.2.1, u.1.2.2, i⟩, u.2)
  else if w.1.r < 0 then (⟨false, u.1.2.1, u.1.2.2, i⟩, does W [.decref u.1.1] w.2)
  else copy u.1.2.1 u.1.2.2 (does W [.decref u.1.1] w.2)
def Formatted (W : World S) (format : Obj) (b : Tm) (s : S) : Obj × S :=
  let l := W.chars format
  let b := { b with isdst := max (-1) (min b.isdst 1) }
  let m := gives W (.malloc (4 * (l.length + 1))) s
  let w := gives W .writer m.2
  let r := (Parts l.length l).foldl (Write W (fun a => strftime1 W a b 64) w.1 format) (⟨true, 0, 1024, 0⟩, w.2)
  if 2305843009213693950 < l.length then (0, does W [.noMemory] s)
  else if m.1 = 0 then (0, does W [.noMemory] m.2)
  else if w.1 = 0 then (0, does W [.free 0, .free m.1, .discard 0] w.2)
  else if r.1.ok then gives W (.finish w.1) (does W [.free r.1.buf, .free m.1] r.2)
  else (0, does W [.free r.1.buf, .free m.1, .discard w.1] r.2)
def StrftimeSays (W : World S) (module : Obj) (s : S) : Obj × S :=
  let p := W.ask (.parse "U|O:strftime") s
  let g := Given W (p.1.xs.getD 1 0).toNat "iiiiiiiii;strftime(): illegal time tuple argument" (does W [.moduleState module] p.2)
  if p.1.r = 0 then (0, p.2)
  else match g with | (none, s) => (0, s) | (some b, s) => Formatted W (p.1.xs.getD 0 0).toNat b s

/-- "Sat Jun  6 16:26:11 1998"; the day has at least 3 places and hour, minute and second at least 2 digits. -/
def dated (t : Tm) : String :=
  let three := "SunMonTueWedThuFriSat".toList.drop (3 * t.wday.toNat) |>.take 3
  let month := "JanFebMarAprMayJunJulAugSepOctNovDec".toList.drop (3 * t.mon.toNat) |>.take 3
  let two (n : Int) := digits2 n
  s!"{String.ofList three} {String.ofList month}{width3 t.mday} {two t.hour}:{two t.min}:{two t.sec} {(t.year + 1900 + 2147483648) % 4294967296 - 2147483648}"
def sane (t : Tm) : Prop := 0 ≤ t.wday ∧ t.wday ≤ 6 ∧ 0 ≤ t.mon ∧ t.mon ≤ 11
/-- The system gives a day of the week and a month -/
def Sane (W : World S) : Prop := ∀ t s, (W.ask (.localtime t) s).1.r = 0 → sane (W.ask (.localtime t) s).1.tm
def Dated (W : World S) (r : Option Tm × S) : Obj × S := match r with | (none, s) => (0, s) | (some t, s) => gives W (.str (dated t)) s
def MktimeSays (W : World S) (module o : Obj) (s : S) : Obj × S :=
  match FromTuple W o "iiiiiiiii;mktime(): illegal time tuple argument" (does W [.moduleState module] s) with
  | (none, s) => (0, s)
  | (some b, s) =>
    let a := W.ask (.mktime { b with wday := -1 }) s
    if a.1.r = -1 ∧ a.1.tm.wday = -1 then (0, does W [.raise "OverflowError" "mktime argument out of range"] a.2)
    else gives W (.float (F64.ofInt a.1.r)) a.2

/-- Calls until one of them gives less than 0 -/
def all (W : World S) (l : List Call) (r : Bool × S) : Bool × S :=
  l.foldl (fun r c => if r.1 then (decide (0 ≤ (W.ask c r.2).1.r), (W.ask c r.2).2) else r) r
/-- The constants for the zones of winter and summer, where the smaller offset is the one of winter -/
def Zones (W : World S) (m : Obj) (jan jul : Tm) (s : S) : Int × S :=
  let name (t : Tm) : List Nat := ((t.zone.getD [32, 32, 32]).takeWhile (· ≠ 0)).take 9
  let far (t : Tm) : Bool := decide (172800 < t.gmtoff ∨ t.gmtoff < -172800)
  let std := if jul.gmtoff < jan.gmtoff then jul else jan
  let dst := if jul.gmtoff < jan.gmtoff then jan else jul
  let k := all W [.addInt m "timezone" (-std.gmtoff), .addInt m "altzone" (-dst.gmtoff), .addInt m "daylight" (if std.gmtoff = dst.gmtoff then 0 else 1)] (true, s)
  let o := gives W (.pair (name std) (name dst)) k.2
  let a := W.ask (.add m "tzname" o.1) o.2
  let e := W.ask .occurred a.2
  if far jan ∨ far jul then (-1, does W [.raise "RuntimeError" "invalid GMT offset"] s)
  else if k.1 = false then (-1, k.2)
  else if a.1.r < 0 then (-1, a.2)
  else (if e.1.r = 0 then 0 else -1, e.2)
/-- The zone is looked at twice, at the start of a year of 365.25 days and in the middle of it. -/
def ZoneSays (W : World S) (m : Obj) (s : S) : Int × S :=
  let now := W.ask .time s
  let start := now.1.r.tdiv 31557600 * 31557600
  let jan := W.ask (.localtime start) now.2
  let jul := W.ask (.localtime (start + 15778800)) jan.2
  Zones W m jan.1.tm jul.1.tm jul.2
def TzsetSays (W : World S) (s : S) : Obj × S :=
  let m := gives W (.import' "time") s
  let z := ZoneSays W m.1 (does W [.tzset] m.2)
  let e := W.ask .occurred (does W [.decref m.1] z.2)
  if m.1 = 0 then (0, m.2)
  else if z.1 < 0 then (0, does W [.decref m.1] z.2)
  else (if e.1.r = 0 then 1 else 0, e.2)

/-- The count of fields, the type struct_time, and the bases of the two clocks that count in ticks -/
def Rest (W : World (St S)) (module : Obj) (s : St S) : Int × St S :=
  let n := W.ask (.addInt module "_STRUCT_TM_ITEMS" 11) s
  let t := gives W .newType n.2
  let a := W.ask (.addType module t.1) { t.2 with type := t.1 }
  let h := W.ask .ticksPerSecond a.2
  let f := W.ask (.fraction true 1000000000 (h.1.xs.getD 0 0)) h.2
  let g := W.ask (.fraction false 1000000000 1000000) f.2
  if n.1.r ≠ 0 then (-1, n.2)
  else if t.1 = 0 then (-1, { t.2 with type := 0 })
  else if a.1.r ≠ 0 then (-1, a.2)
  else if h.1.r < 0 then (-1, does W [.raise "RuntimeError" "cannot read ticks_per_second"] h.2)
  else if f.1.r < 0 then (-1, does W [.raise "OverflowError" "ticks_per_second is too large"] f.2)
  else if g.1.r < 0 then (-1, does W [.raise "OverflowError" "CLOCKS_PER_SEC is too large"] g.2)
  else (0, g.2)
def ExecSays (W : World (St S)) (module : Obj) (s : St S) : Int × St S :=
  let z := ZoneSays W module (does W [.moduleState module] s)
  let k := all W ([("CLOCK_REALTIME", 0), ("CLOCK_MONOTONIC", 1), ("CLOCK_MONOTONIC_RAW", 4), ("CLOCK_PROCESS_CPUTIME_ID", 2), ("CLOCK_THREAD_CPUTIME_ID", 3), ("CLOCK_BOOTTIME", 7), ("CLOCK_TAI", 11)].map fun c => .addInt module c.1 c.2) (true, z.2)
  if z.1 < 0 then (-1, z.2) else if k.1 = false then (-1, k.2) else Rest W module k.2
def ClearSays (W : World (St S)) (module : Obj) (s : St S) : St S :=
  let m := does W [.moduleState module] s
  if m.type = 0 then m else does W [.decref m.type] { m with type := 0 }

structure Fns (S : Type) where
  tuple : World S → Tm → S → Obj × S
  seconds : World S → String → S → Option Int × S
  gmtime : World S → Obj → S → Obj × S
  localtime : World S → Obj → S → Obj × S
  fromTuple : World S → Obj → String → S → Option Tm × S
  check : World S → Tm → S → Option Tm × S
  grow : World S → List Nat → Tm → Obj → Nat → S → (Obj × Obj × Nat) × S
  strftime : World S → Obj → S → Obj × S
  strptime : World S → Obj → S → Obj × S
  asctimeOf : World S → Tm → S → Obj × S
  asctime : World S → Obj → S → Obj × S
  ctime : World S → S → Obj × S
  mktime : World S → Obj → Obj → S → Obj × S
  zone : Nat → Tm → List Nat
  gmtoff : Int → Tm → Int
  initZone : World S → Obj → S → Int × S
  tzset : World S → S → Obj × S
  exec : World (St S) → Obj → St S → Int × St S
  clear : World (St S) → Obj → St S → Int × St S
  free : World (St S) → Obj → St S → St S
  init : World S → S → Obj × S
def fns : Fns S := ⟨tmtotuple, parseTimeT, Tmk.gmtime, Tmk.localtime, gettmarg, checktm, fun W f t b n s => strftime1 W f t 64 b n s, Tmk.strftime, Tmk.strptime, Tmk.asctimeOf, Tmk.asctime, Tmk.ctime, Tmk.mktime, getZone, getGmtoff, initTimezone, Tmk.tzset, Tmk.exec, Tmk.clear, Tmk.free, Tmk.init⟩

structure Law (F : Fns S) : Prop where
  tuple : ∀ W p s, F.tuple W p s = TupleOf W p s
  seconds : ∀ W f s, F.seconds W f s = Seconds W f s
  gmtime : ∀ W m s, F.gmtime W m s = Tuple W m (Broken W .gmtime (Seconds W "|O:gmtime" s))
  localtime : ∀ W m s, F.localtime W m s = Tuple W m (Broken W .localtime (Seconds W "|O:localtime" s))
  fromTuple : ∀ W o f s, F.fromTuple W o f s = FromTuple W o f s
  check : ∀ W b s, F.check W b s = Checked W b s
  grow : ∀ W f t b n s, 0 < n → Grown W f t b n s (F.grow W f t b n s)
  strftime : ∀ W m s, F.strftime W m s = StrftimeSays W m s
  strptime : ∀ W a s, F.strptime W a s =
    let f := gives W (.importAttr "_strptime" "_strptime_time") s
    let r := gives W (.call f.1 a) f.2
    if f.1 = 0 then (0, f.2) else (r.1, does W [.decref f.1] r.2)
  asctimeOf : ∀ W t s, sane t → F.asctimeOf W t s = gives W (.str (dated t)) s
  asctime : ∀ W m s, Sane W → F.asctime W m s =
    let p := W.ask (.unpack "asctime" 0 1) s
    if p.1.r = 0 then (0, p.2) else Dated W (Given W (p.1.xs.getD 0 0).toNat "iiiiiiiii;asctime(): illegal time tuple argument" (does W [.moduleState m] p.2))
  ctime : ∀ W s, Sane W → F.ctime W s = Dated W (Broken W .localtime (Seconds W "|O:ctime" s))
  mktime : ∀ W m o s, F.mktime W m o s = MktimeSays W m o s
  zone : ∀ n p, F.zone n p = match p.zone with | none => [32, 32, 32].take n | some z => (z.takeWhile (· ≠ 0)).take n
  gmtoff : ∀ t p, F.gmtoff t p = p.gmtoff
  initZone : ∀ W m s, F.initZone W m s = ZoneSays W m s
  tzset : ∀ W s, F.tzset W s = TzsetSays W s
  exec : ∀ W m s, F.exec W m s = ExecSays W m s
  clear : ∀ W m s, F.clear W m s = (0, ClearSays W m s)
  free : ∀ W m s, F.free W m s = ClearSays W m s
  init : ∀ W s, F.init W s = gives W (.moduleDef "time") s

end PyLean.CoreLibs.Tmk

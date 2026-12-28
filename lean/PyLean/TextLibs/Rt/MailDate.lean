import PyLean.TextLibs.Rt.MailTime
import PyLean.TextLibs.Em.UtilLaw
import PyLean.Datetime.Ordinal

/-!
`email.utils.format_datetime` and `formatdate` (Lib/email/utils.py:268-284 and :239-266) on actual dates.
A datetime is its class with the seconds from the start of 1970 to what its fields say, and its tzinfo: None, `timezone.utc`, or another one with an offset
in minutes.
-/

namespace PyLean.TextLibs.Rt.Mail

open PyLean PyLean.JsonMod PyLean.JsonMod.Any PyLean.TextLibs.Gp PyLean.TextLibs.Ck PyLean.TextLibs.Em
open PyLean.JsonMod.DecObj (JM Exn Out raise lift bind_run pure_run)
open PyLean.Datetime (ymd2ord ord2ymd)

def utcV : V := .glob "datetime.timezone.utc"
def zoneV (off : Int) : V := .cons (.glob "tzinfo") (.int off)
def stampV (wall : Int) (tz : V) : V := .cons (.glob "datetime") (.cons (.int wall) (.cons tz .nil))
/-- `%z` for an offset in minutes -/
def offText (m : Int) : PStr := (if m < 0 then [45] else [43]) ++ dig 2 (m.natAbs / 60) ++ dig 2 (m.natAbs % 60)
/-- `timetuple()`: the day of the year and the flag are not looked at by the bodies here. -/
def tupleV (wall : Int) : V :=
  let p := ord2ymd (wall / 86400 + 719163)
  .tup (.chain [.int p.1, .int p.2.1, .int p.2.2, .int (wall % 86400 / 3600), .int (wall % 3600 / 60), .int (wall % 60), .int ((wall / 86400 + 3) % 7), .int 0, .int (-1)])

/-- `off` is the offset in minutes that the zone of the machine has at a time. -/
def sW (off : Int → Int) (below : V → List V → JM St V V) : XWorld St V := { emR0 with
  op := fun o l => match o, l with
    | .meth "timetuple", [.cons (.glob "datetime") (.cons (.int w) _)] => pure (tupleV w)
    | .meth "strftime", [.cons (.glob "datetime") (.cons _ (.cons z .nil)), .str f] => if f = cs "%z" then (match z with
      | .glob "datetime.timezone.utc" => pure (.str (offText 0))
      | .cons (.glob "tzinfo") (.int m) => pure (.str (offText m))
      | _ => outside) else outside
    | .meth "astimezone", [.cons (.glob "datetime") (.cons (.int w) (.cons (.glob "datetime.timezone.utc") .nil))] => pure (stampV (w + 60 * off w) (zoneV (off w)))
    | .meth "replace(tzinfo=)", [.cons (.glob "datetime") (.cons (.int w) _), z] => pure (stampV w z)
    | _, _ => outside
  prim := fun n l => match n, l with
    | "!=", [a, b] => pure (.bool (decide (a ≠ b)))
    | _, _ => outside
  getattr := fun o k => match o, k with
    | .cons (.glob "datetime") (.cons _ (.cons z .nil)), "tzinfo" => pure z
    | _, _ => outside
  call := below }
def sCall0 (f : V) (l : List V) : JM St V V := match f, l with
  | .glob "_format_timetuple_and_zone", [a, b] => fmtTimeP (utQ 0 1) (a, b)
  | _, _ => outside
def sCall (off : Int → Int) (now : Int) (f : V) (l : List V) : JM St V V := match f, l with
  | .glob "time.time", [] => pure (.int now)
  | .glob "datetime.datetime.fromtimestamp", [.int t, .glob "datetime.timezone.utc"] => pure (stampV t utcV)
  | .glob "format_datetime", [a, b] => formatDtP (sW off sCall0) (a, b)
  | _, _ => outside

/-- `t` seconds after the start of 1970 it is `h`:`mi`:`s` on the day `d`.`m`.`y` of the calendar (years 1 to 9999). -/
structure Falls (t : Int) (y m d h mi s : Nat) : Prop where
  y1 : 1 ≤ y
  y2 : y ≤ 9999
  m1 : 1 ≤ m
  m2 : m ≤ 12
  d1 : 1 ≤ d
  d2 : d ≤ monthLen y m
  hh : h < 24
  mm : mi < 60
  ss : s < 60
  is : t = secondsTo y m d h mi s
/-- `Fri, 09 Nov 2001 01:08:47 ` and the zone; 1 January 1970 was a Thursday. -/
def dateText (t : Int) (y m d h mi s : Nat) (zone : PStr) : PStr :=
  (["Mon", "Tue", "Wed", "Thu", "Fri", "Sat", "Sun"].map cs).getD ((t / 86400 + 3) % 7).toNat [] ++ cs ", " ++ dig 2 d ++ [32] ++
    (["Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec"].map cs).getD (m - 1) [] ++ [32] ++ dig 4 y ++ [32] ++
    dig 2 h ++ [58] ++ dig 2 mi ++ [58] ++ dig 2 s ++ [32] ++ zone

/-- `f(dt, usegmt)` for a datetime whose fields say this date and time: the text with GMT for a true `usegmt` and the tzinfo `timezone.utc`; a ValueError
for a true `usegmt` and any other tzinfo or none; else the text with -0000 without a tzinfo and with the offset of the tzinfo if there is one. -/
def FormatDtLaw (f : V × V → JM St V V) : Prop := ∀ (st : St) (t : Int) (y m d h mi s : Nat), Falls t y m d h mi s →
  let out (z : PStr) : Out St V V := (.ok (.str (dateText t y m d h mi s z)), st)
  let bad : Out St V V := (.error (.py (.valueError "usegmt option requires a UTC datetime")), st)
  f (stampV t utcV, .bool true) st = out (cs "GMT") ∧ f (stampV t .none, .bool true) st = bad ∧ (∀ o, f (stampV t (zoneV o), .bool true) st = bad) ∧
  f (stampV t .none, .bool false) st = out (cs "-0000") ∧ f (stampV t utcV, .bool false) st = out (cs "+0000") ∧ ∀ o, f (stampV t (zoneV o), .bool false) st = out (offText o)
def FormatDtReal : Prop := ∀ off, FormatDtLaw (formatDtP (sW off sCall0))

/-- `f(timeval, localtime, usegmt)`: the date and time in UTC of `timeval` seconds after the start of 1970, of the time now for None, with GMT for a true `usegmt` and else
-0000; for a true `localtime` those of the zone of the machine at that time with its offset, whatever `usegmt` is. -/
def FormatdateLaw (f : (Int → Int) → Int → V × V × V → JM St V V) : Prop := ∀ (off : Int → Int) (now : Int) (st : St) (t : Int) (v : V), v = .int t ∨ (v = .none ∧ t = now) →
  (∀ y m d h mi s, Falls t y m d h mi s →
    f off now (v, .bool false, .bool true) st = (.ok (.str (dateText t y m d h mi s (cs "GMT"))), st) ∧
    f off now (v, .bool false, .bool false) st = (.ok (.str (dateText t y m d h mi s (cs "-0000"))), st)) ∧
  ∀ y m d h mi s, Falls (t + 60 * off t) y m d h mi s → ∀ g, f off now (v, .bool true, .bool g) st = (.ok (.str (dateText (t + 60 * off t) y m d h mi s (offText (off t)))), st)
def FormatdateReal : Prop := FormatdateLaw fun off now => formatdateP (sW off (sCall off now))

theorem monthLen_eq (y m : Nat) (h1 : 1 ≤ m) (h2 : m ≤ 12) : Datetime.daysInMonth y m = monthLen y m := by
  unfold Datetime.daysInMonth monthLen
  rw [leapY_eq]
  have k : ∀ (b : Bool) (m : Nat), m < 13 → 1 ≤ m → (if (m : Int) = 2 ∧ b = true then 29 else Datetime.daysInMonthTable (m : Int)) =
    ((if m = 2 then (if b then 29 else 28) else if m = 4 ∨ m = 6 ∨ m = 9 ∨ m = 11 then 30 else 31 : Nat) : Int) := by decide
  exact k (leapY y) m (by omega) h1

theorem tuple_is {t : Int} {y m d h mi s : Nat} (f : Falls t y m d h mi s) :
    tupleV t = .tup (.chain [.int y, .int m, .int d, .int h, .int mi, .int s, .int ((t / 86400 + 3) % 7), .int 0, .int (-1)]) := by
  have valid : Datetime.ValidDate y m d := ⟨by unfold Datetime.MINYEAR; have := f.y1; omega, by unfold Datetime.MAXYEAR; have := f.y2; omega, by have := f.m1; omega, by have := f.m2; omega,
    by have := f.d1; omega, by rw [monthLen_eq y m f.m1 f.m2]; have := f.d2; omega⟩
  have e0 : (daysTo 1970 1 : Int) + 1 = 719163 := by rw [← ord_daysTo (by decide) (by decide) (by decide)]; decide
  have e1 := ord_daysTo f.y1 f.m1 f.m2
  have e2 : ymd2ord y m d = ymd2ord y m 1 + d - 1 := by unfold ymd2ord; omega
  have e := f.is
  unfold secondsTo at e
  generalize daysTo 1970 1 = a at *
  have := f.hh; have := f.mm; have := f.ss
  have key : t / 86400 + 719163 = ymd2ord y m d := by omega
  unfold tupleV
  rw [key, (Datetime.ord_roundtrip _ _ _ valid.1 ⟨valid.2.2.1, valid.2.2.2.1⟩ valid.2.2.2.2).1]
  rw [show t % 86400 / 3600 = h by omega, show t % 3600 / 60 = mi by omega, show t % 60 = s by omega]

theorem made {t : Int} {y m d h mi s : Nat} (f : Falls t y m d h mi s) (z : PStr) (st : St) :
    fmtTimeP (utQ 0 1) (tupleV t, .str z) st = (.ok (.str (dateText t y m d h mi s z)), st) := by
  have h1 := f.y2; have h2 := f.d2; have h3 := f.m1; have h4 := f.m2; have h5 := f.hh; have h6 := f.mm; have h7 := f.ss
  have h8 : monthLen y m ≤ 31 := by unfold monthLen; split <;> split <;> omega
  have r := fmt_ok 0 0 y ⟨m - 1, by omega⟩ d h mi s ⟨((t / 86400 + 3) % 7).toNat, by omega⟩ (.int 0) (.int (-1)) z st (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [tuple_is f]
  have e1 : ((m - 1 : Nat) : Int) + 1 = m := by omega
  have e2 : ((((t / 86400 + 3) % 7).toNat : Nat) : Int) = (t / 86400 + 3) % 7 := by omega
  simp only [e1, e2] at r
  exact r

theorem formatDtReal_proven : FormatDtReal := by
  intro off st t y m d h mi s f
  refine ⟨(made f _ st), rfl, fun o => rfl, made f _ st, made f _ st, fun o => made f _ st⟩

theorem formatdateReal_proven : FormatdateReal := by
  intro off now st t v hv
  have go : ∀ l g, formatdateP (sW off (sCall off now)) (v, l, g) st = formatdateP (sW off (sCall off now)) (.int t, l, g) st := by
    rcases hv with rfl | ⟨rfl, rfl⟩ <;> intro l g <;> rfl
  refine ⟨fun y m d h mi s f => ⟨?_, ?_⟩, fun y m d h mi s f g => ?_⟩ <;> refine (go _ _).trans ?_
  · exact (formatDtReal_proven off st t y m d h mi s f).1
  · exact (formatDtReal_proven off st t y m d h mi s f).2.2.2.1
  · exact (formatDtReal_proven off st _ y m d h mi s f).2.2.2.2.2 (off t)
end PyLean.TextLibs.Rt.Mail

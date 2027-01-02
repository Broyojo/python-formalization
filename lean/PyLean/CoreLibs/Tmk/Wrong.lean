import PyLean.CoreLibs.Tmk.Proofs

/-! Wrong functions that the laws for the conversions of times, strftime(), the time zone and the module itself refute. -/

namespace PyLean.CoreLibs.Tmk
open PyLean.Binary64 (F64)
set_option maxRecDepth 20000

abbrev L := List Call
def now : Tm := ⟨126, 1, 2, 3, 4, 5, 6, 7, 0, some [85, 84, 67], 3600⟩
/-- No call fails -/
def good : Call → Ans
  | .parse "U|O:strftime" => { r := 1, xs := [8, 20] }
  | .parse _ | .unpack .. => { r := 1, xs := [20] }
  | .parseOf .. => { r := 1, xs := [2026, 1, 2, 3, 4, 5, 6, 7, 2] }
  | .isTuple _ | .isStruct _ => { r := 1 }
  | .time => { r := 1000000000 } | .asLong _ => { r := 3600 } | .mktime _ => { r := 77, tm := now }
  | .toTimeT .. => { r := 0, xs := [5] }
  | .gmtime _ | .localtime _ => { r := 0, tm := now }
  | .asUtf8 _ => { text := some [85, 84, 67] } | .wcsftime .. => { text := some [65] }
  | .getItem .. => { r := 60 } | .malloc _ => { r := 51 } | .writer => { r := 52 }
  | .newStruct | .long _ | .float _ | .decodeLocale _ | .str _ | .realloc .. | .fromWide _ | .finish _ | .importAttr .. | .call .. | .import' _ | .pair .. | .newType | .moduleDef _ => { r := 50 }
  | .ticksPerSecond => { r := 0, xs := [100] }
  | _ => { r := 0 }
/-- A world that writes down the calls and answers each in the same way; each format is "%a", "é" and "%b" -/
def w (ans : Call → Ans) : World L := ⟨fun c s => (ans c, c :: s), fun _ => [37, 97, 233, 37, 98]⟩
def v (ans : Call → Ans) : World (St L) := ⟨fun c s => (ans c, { s with rest := c :: s.rest }), fun _ => []⟩
def but (p : Call → Bool) (a : Ans) : Call → Ans := fun c => if p c then a else good c
def W0 := w good
instance (t : Tm) : Decidable (sane t) := by unfold sane; infer_instance
def V0 := v good
def no (p : Call → Bool) (r : Int := 0) : World L := w (but p { r := r })
def noV (p : Call → Bool) (r : Int := -1) : World (St L) := v (but p { r := r })
theorem sane0 {ans : Call → Ans} (h : ∀ t, ans (.localtime t) = good (.localtime t)) : Sane (w ans) := by
  intro t s _
  show sane (ans (.localtime t)).tm
  rw [h]; exact (by decide : sane now)
theorem saneNo {ans : Call → Ans} (h : ∀ t, (ans (.localtime t)).r = -1) : Sane (w ans) := by
  intro t s g
  have g : (ans (.localtime t)).r = 0 := g
  rw [h] at g; exact absurd g (by decide)
/-- Each call is replaced by another, is left out, or its number is replaced. -/
def alter {S : Type} (W : World S) (g : Call → Call) : World S := ⟨fun c => W.ask (g c), W.chars⟩
def without {S : Type} (W : World S) (p : Call → Bool) (a : Ans := {}) : World S := ⟨fun c s => if p c then (a, s) else W.ask c s, W.chars⟩
def deaf {S : Type} (W : World S) (p : Call → Bool) (n : Int := 0) : World S := ⟨fun c s => if p c then ({ (W.ask c s).1 with r := n }, (W.ask c s).2) else W.ask c s, W.chars⟩
def edit {S : Type} (W : World S) (f : Call → Tm → Tm) : World S := ⟨fun c s => ({ (W.ask c s).1 with tm := f c (W.ask c s).1.tm }, (W.ask c s).2), W.chars⟩
def isRaise : Call → Bool | .raise .. => true | _ => false
def isDecref : Call → Bool | .decref _ => true | _ => false
def isOccurred : Call → Bool | .occurred => true | _ => false
def isState : Call → Bool | .moduleState _ => true | _ => false
def isLocal : Call → Bool | .localtime _ => true | _ => false
def isGm : Call → Bool | .gmtime _ => true | _ => false
def isParse : Call → Bool | .parse _ | .unpack .. => true | _ => false
def isParseOf : Call → Bool | .parseOf .. => true | _ => false
def isTup : Call → Bool | .isTuple _ => true | _ => false
def isStru : Call → Bool | .isStruct _ => true | _ => false
def isFree : Call → Bool | .free _ => true | _ => false
def isTime : Call → Bool | .toTimeT .. => true | _ => false
def isMk : Call → Bool | .mktime _ => true | _ => false
def isStr : Call → Bool | .str _ => true | _ => false
def isAdd : Call → Bool | .add .. => true | _ => false
def isAddInt : Call → Bool | .addInt .. => true | _ => false
def argNone : Call → Ans := but isParse { r := 1, xs := [0] }
def tupled (x : List Int) : World L := w (but isParseOf { r := 1, xs := x })
def zoned (a b : Tm) : World L := w fun c => match c with | .localtime 978285600 => { r := 0, tm := a } | .localtime _ => { r := 0, tm := b } | _ => good c
def west (n : Int) : Tm := { now with gmtoff := n }
abbrev F0 : Fns L := fns

theorem grown_det {W : World L} {f t b n s a} (x : Grown W f t b n s a) : ∀ {c}, Grown W f t b n s c → a = c := by
  induction x with
  | huge h => intro c y; cases y <;> first | rfl | omega
  | none h k => intro c y; cases y <;> first | rfl | omega | contradiction
  | again h k e l _ ih =>
    intro c y
    cases y with
    | huge h' => omega
    | none _ k' => contradiction
    | again _ _ _ _ y => exact ih y
    | done _ _ e' d => subst e'; rcases d with d | d; exact absurd e d; omega
  | done h k e d =>
    intro c y
    cases y with
    | huge h' => omega
    | none _ k' => contradiction
    | again _ _ e' l => subst e; rcases d with d | d; exact absurd e' d; omega
    | done _ _ e' => subst e; subst e'; rfl
theorem grown_is {W : World L} {f t b n s a} (h : 0 < n) (x : Grown W f t b n s a) : a = strftime1 W f t 64 b n s := grown_det x (law.grow W f t b n s h)

theorem tuple_wrong1 : ¬ Law { F0 with tuple := fun W p s => tmtotuple W { p with year := p.year - 1900 } s } := fun q => absurd (q.tuple W0 now []) (by decide +kernel)
theorem tuple_wrong2 : ¬ Law { F0 with tuple := fun W p s => tmtotuple W { p with mon := p.mon - 1 } s } := fun q => absurd (q.tuple W0 now []) (by decide +kernel)
theorem tuple_wrong3 : ¬ Law { F0 with tuple := fun W p s => tmtotuple W { p with wday := p.wday + 1 } s } := fun q => absurd (q.tuple W0 now []) (by decide +kernel)
theorem tuple_wrong4 : ¬ Law { F0 with tuple := fun W p s => tmtotuple W { p with yday := p.yday - 1 } s } := fun q => absurd (q.tuple W0 now []) (by decide +kernel)
theorem tuple_wrong5 : ¬ Law { F0 with tuple := fun W p s => tmtotuple W { p with zone := none } s } := fun q => absurd (q.tuple W0 now []) (by decide +kernel)
theorem tuple_wrong6 : ¬ Law { F0 with tuple := fun W p s => tmtotuple W { p with gmtoff := 0 } s } := fun q => absurd (q.tuple W0 now []) (by decide +kernel)
theorem tuple_wrong7 : ¬ Law { F0 with tuple := fun W p s => tmtotuple (deaf W (fun c => c = .newStruct) 50) p s } := fun q => absurd (q.tuple (no fun c => c = .newStruct) now []) (by decide +kernel)
theorem tuple_wrong8 : ¬ Law { F0 with tuple := fun W p s => tmtotuple (without W isDecref) p s } := fun q => absurd (q.tuple (no fun c => c = .long 5) now []) (by decide +kernel)
theorem seconds_wrong1 : ¬ Law { F0 with seconds := fun W f s => (none, s) } := fun q => absurd (q.seconds W0 "|O:x" []) (by decide +kernel)
theorem seconds_wrong2 : ¬ Law { F0 with seconds := fun W f s => parseTimeT (alter W fun c => match c with | .toTimeT o _ => .toTimeT o 1 | c => c) f s } := fun q => absurd (q.seconds W0 "|O:x" []) (by decide +kernel)
theorem seconds_wrong3 : ¬ Law { F0 with seconds := fun W f s => (let (r, s) := parseTimeT W f s; (r.map fun _ => 0, s)) } := fun q => absurd (q.seconds (w argNone) "|O:x" []) (by decide +kernel)
theorem seconds_wrong4 : ¬ Law { F0 with seconds := fun W f s => parseTimeT (deaf W isTime) f s } := fun q => absurd (q.seconds (no isTime (-1)) "|O:x" []) (by decide +kernel)
theorem seconds_wrong5 : ¬ Law { F0 with seconds := fun W f s => parseTimeT (deaf W isParse 1) f s } := fun q => absurd (q.seconds (no isParse) "|O:x" []) (by decide +kernel)
theorem gmtime_wrong1 : ¬ Law { F0 with gmtime := fun W m s => Tmk.localtime W m s } := fun q => absurd (q.gmtime W0 9 []) (by decide +kernel)
theorem gmtime_wrong2 : ¬ Law { F0 with gmtime := fun W m s => Tmk.gmtime (alter W fun c => match c with | .gmtime t => .localtime t | c => c) m s } := fun q => absurd (q.gmtime W0 9 []) (by decide +kernel)
theorem gmtime_wrong3 : ¬ Law { F0 with gmtime := fun W m s => Tmk.gmtime (deaf W isGm) m s } := fun q => absurd (q.gmtime (no isGm (-1)) 9 []) (by decide +kernel)
theorem gmtime_wrong4 : ¬ Law { F0 with gmtime := fun W m s => Tmk.gmtime (without W isState) m s } := fun q => absurd (q.gmtime W0 9 []) (by decide +kernel)
theorem localtime_wrong1 : ¬ Law { F0 with localtime := fun W m s => Tmk.gmtime W m s } := fun q => absurd (q.localtime W0 9 []) (by decide +kernel)
theorem localtime_wrong2 : ¬ Law { F0 with localtime := fun W m s => Tmk.localtime (alter W fun c => match c with | .localtime t => .gmtime t | c => c) m s } := fun q => absurd (q.localtime W0 9 []) (by decide +kernel)
theorem localtime_wrong3 : ¬ Law { F0 with localtime := fun W m s => Tmk.localtime (deaf W isLocal) m s } := fun q => absurd (q.localtime (no isLocal (-1)) 9 []) (by decide +kernel)
theorem localtime_wrong4 : ¬ Law { F0 with localtime := fun W m s => Tmk.localtime (edit W fun _ t => { t with isdst := -1 }) m s } := fun q => absurd (q.localtime W0 9 []) (by decide +kernel)
theorem fromTuple_wrong1 : ¬ Law { F0 with fromTuple := fun W o f s => (let (r, s) := gettmarg W o f s; (r.map fun t => { t with year := t.year + 1900 }, s)) } := fun q => absurd (q.fromTuple W0 20 "f" []) (by decide +kernel)
theorem fromTuple_wrong2 : ¬ Law { F0 with fromTuple := fun W o f s => (let (r, s) := gettmarg W o f s; (r.map fun t => { t with mon := t.mon + 1 }, s)) } := fun q => absurd (q.fromTuple W0 20 "f" []) (by decide +kernel)
theorem fromTuple_wrong3 : ¬ Law { F0 with fromTuple := fun W o f s => (let (r, s) := gettmarg W o f s; (r.map fun t => { t with wday := 6 }, s)) } := fun q => absurd (q.fromTuple W0 20 "f" []) (by decide +kernel)
theorem fromTuple_wrong4 : ¬ Law { F0 with fromTuple := fun W o f s => (let (r, s) := gettmarg W o f s; (r.map fun t => { t with zone := none, gmtoff := 0 }, s)) } := fun q => absurd (q.fromTuple W0 20 "f" []) (by decide +kernel)
theorem fromTuple_wrong5 : ¬ Law { F0 with fromTuple := fun W o f s => gettmarg (deaf W isTup 1) o f s } := fun q => absurd (q.fromTuple (no isTup) 20 "f" []) (by decide +kernel)
theorem fromTuple_wrong6 : ¬ Law { F0 with fromTuple := fun W o f s => gettmarg (deaf W isParseOf 1) o f s } := fun q => absurd (q.fromTuple (no isParseOf) 20 "f" []) (by decide +kernel)
theorem fromTuple_wrong7 : ¬ Law { F0 with fromTuple := fun W o f s => gettmarg (deaf W isStru 1) o f s } := fun q => absurd (q.fromTuple (no isStru) 20 "f" []) (by decide +kernel)
theorem fromTuple_wrong8 : ¬ Law { F0 with fromTuple := fun W o f s => gettmarg (deaf W isOccurred) o f s } := fun q => absurd (q.fromTuple (no isOccurred 1) 20 "f" []) (by decide +kernel)
theorem fromTuple_wrong9 : ¬ Law { F0 with fromTuple := fun W o f s => structZone W o (tmOf fun _ => 1) (W.ask (.parseOf o f) (W.ask (.isTuple o) s).2).2 } := fun q => absurd (q.fromTuple (tupled [-2147483648, 1, 1, 0, 0, 0, 0, 1, 0]) 20 "f" []) (by decide +kernel)
theorem check_wrong1 : ¬ Law { F0 with check := fun W b s => (some now, W.act .time s) } := fun q => absurd (q.check W0 now []) (by decide +kernel)
theorem check_wrong2 : ¬ Law { F0 with check := fun W b s => (some b, s) } := fun q => absurd (q.check W0 { now with mon := 12 } []) (by decide +kernel)
theorem check_wrong3 : ¬ Law { F0 with check := fun W b s => checktm W { b with sec := b.sec + 1 } s } := fun q => absurd (q.check W0 { now with sec := 61 } []) (by decide +kernel)
theorem check_wrong4 : ¬ Law { F0 with check := fun W b s => (some b, s) } := fun q => absurd (q.check W0 { now with mon := -1 } []) (by decide +kernel)
theorem check_wrong5 : ¬ Law { F0 with check := fun W b s => (let (r, s) := checktm W b s; (r.map fun t => { t with mday := 0 }, s)) } := fun q => absurd (q.check W0 { now with mday := 0 } []) (by decide +kernel)
theorem check_wrong6 : ¬ Law { F0 with check := fun W b s => (if b.hour > 23 then checktm W { b with mon := 0 } s else checktm W b s) } := fun q => absurd (q.check W0 { now with mon := 12, hour := 24 } []) (by decide +kernel)
theorem check_wrong7 : ¬ Law { F0 with check := fun W b s => checktm W { b with wday := 0 } s } := fun q => absurd (q.check W0 { now with wday := -1 } []) (by decide +kernel)
theorem check_wrong8 : ¬ Law { F0 with check := fun W b s => checktm W { b with yday := 0 } s } := fun q => absurd (q.check W0 { now with yday := 366 } []) (by decide +kernel)
theorem strftime_wrong1 : ¬ Law { F0 with strftime := fun W m s => Tmk.strftime (without W isState) m s } := fun q => absurd (q.strftime W0 9 []) (by decide +kernel)
theorem strftime_wrong2 : ¬ Law { F0 with strftime := fun W m s => Tmk.strftime (deaf W isParse 1) m s } := fun q => absurd (q.strftime (no isParse) 9 []) (by decide +kernel)
theorem strftime_wrong3 : ¬ Law { F0 with strftime := fun W m s => Tmk.strftime (without W isFree) m s } := fun q => absurd (q.strftime W0 9 []) (by decide +kernel)
theorem strftime_wrong4 : ¬ Law { F0 with strftime := fun W m s => Tmk.strftime (alter W fun c => match c with | .wcsftime n f t => .wcsftime n f { t with isdst := 2 } | c => c) m s } := fun q => absurd (q.strftime W0 9 []) (by decide +kernel)
theorem strftime_wrong5 : ¬ Law { F0 with strftime := fun W m s => Tmk.strftime (alter W fun c => match c with | .writeSub a b i j => .writeSub a b (i + 1) j | c => c) m s } := fun q => absurd (q.strftime W0 9 []) (by decide +kernel)
theorem strftime_wrong6 : ¬ Law { F0 with strftime := fun W m s => Tmk.strftime ⟨W.ask, fun _ => []⟩ m s } := fun q => absurd (q.strftime W0 9 []) (by decide +kernel)
theorem strftime_wrong7 : ¬ Law { F0 with strftime := fun W m s => Tmk.strftime (deaf W (fun c => c = .writer) 52) m s } := fun q => absurd (q.strftime (no fun c => c = .writer) 9 []) (by decide +kernel)
theorem strptime_wrong1 : ¬ Law { F0 with strptime := fun W a s => Tmk.strptime (alter W fun c => match c with | .importAttr m _ => .importAttr m "_strptime" | c => c) a s } := fun q => absurd (q.strptime W0 20 []) (by decide +kernel)
theorem strptime_wrong2 : ¬ Law { F0 with strptime := fun W a s => Tmk.strptime (without W isDecref) a s } := fun q => absurd (q.strptime W0 20 []) (by decide +kernel)
theorem strptime_wrong3 : ¬ Law { F0 with strptime := fun W a s => Tmk.strptime W 0 s } := fun q => absurd (q.strptime W0 20 []) (by decide +kernel)
theorem strptime_wrong4 : ¬ Law { F0 with strptime := fun W a s => Tmk.strptime (deaf W (fun c => c = .importAttr "_strptime" "_strptime_time") 50) a s } := fun q => absurd (q.strptime (no fun c => c = .importAttr "_strptime" "_strptime_time") 20 []) (by decide +kernel)
theorem asctimeOf_wrong1 : ¬ Law { F0 with asctimeOf := fun W t s => Tmk.asctimeOf W { t with wday := (t.wday + 6) % 7 } s } := fun q => absurd (q.asctimeOf W0 now [] (by decide)) (by decide +kernel)
theorem asctimeOf_wrong2 : ¬ Law { F0 with asctimeOf := fun W t s => Tmk.asctimeOf W { t with mon := t.mon - 1 } s } := fun q => absurd (q.asctimeOf W0 now [] (by decide)) (by decide +kernel)
theorem asctimeOf_wrong3 : ¬ Law { F0 with asctimeOf := fun W t s => Tmk.asctimeOf W { t with year := t.year - 1900 } s } := fun q => absurd (q.asctimeOf W0 now [] (by decide)) (by decide +kernel)
theorem asctimeOf_wrong4 : ¬ Law { F0 with asctimeOf := fun W t s => Tmk.asctimeOf W { t with sec := t.min } s } := fun q => absurd (q.asctimeOf W0 now [] (by decide)) (by decide +kernel)
theorem asctime_wrong1 : ¬ Law { F0 with asctime := fun W m s => Tmk.ctime W s } := fun q => absurd (q.asctime W0 9 [] (sane0 fun _ => rfl)) (by decide +kernel)
theorem asctime_wrong2 : ¬ Law { F0 with asctime := fun W m s => Tmk.asctime (without W isState) m s } := fun q => absurd (q.asctime W0 9 [] (sane0 fun _ => rfl)) (by decide +kernel)
theorem asctime_wrong3 : ¬ Law { F0 with asctime := fun W m s => Tmk.asctime (without W isLocal) m s } := fun q => absurd (q.asctime (w argNone) 9 [] (sane0 fun _ => rfl)) (by decide +kernel)
theorem asctime_wrong4 : ¬ Law { F0 with asctime := fun W m s => Tmk.asctime (without W isRaise) m s } := fun q => absurd (q.asctime (tupled [2026, 13, 2, 3, 4, 5, 6, 7, 0]) 9 [] (sane0 fun _ => rfl)) (by decide +kernel)
theorem asctime_wrong5 : ¬ Law { F0 with asctime := fun W m s => Tmk.asctime (deaf W isParse 1) m s } := fun q => absurd (q.asctime (no isParse) 9 [] (sane0 fun _ => rfl)) (by decide +kernel)
theorem ctime_wrong1 : ¬ Law { F0 with ctime := fun W s => Tmk.asctime W 9 s } := fun q => absurd (q.ctime W0 [] (sane0 fun _ => rfl)) (by decide +kernel)
theorem ctime_wrong2 : ¬ Law { F0 with ctime := fun W s => Tmk.ctime (alter W fun c => match c with | .localtime t => .gmtime t | c => c) s } := fun q => absurd (q.ctime W0 [] (sane0 fun _ => rfl)) (by decide +kernel)
theorem ctime_wrong3 : ¬ Law { F0 with ctime := fun W s => Tmk.ctime (deaf W isLocal) s } := fun q => absurd (q.ctime (no isLocal (-1)) [] (saneNo fun _ => rfl)) (by decide +kernel)
theorem ctime_wrong4 : ¬ Law { F0 with ctime := fun W s => Tmk.ctime (deaf W isTime) s } := fun q => absurd (q.ctime (no isTime (-1)) [] (sane0 fun _ => rfl)) (by decide +kernel)
theorem mktime_wrong1 : ¬ Law { F0 with mktime := fun W m o s => Tmk.mktime (alter W fun c => match c with | .mktime t => .mktime { t with wday := 0 } | c => c) m o s } := fun q => absurd (q.mktime W0 9 20 []) (by decide +kernel)
theorem mktime_wrong2 : ¬ Law { F0 with mktime := fun W m o s => Tmk.mktime (deaf W fun c => match c with | .mktime _ => true | _ => false) m o s } := fun q => absurd (q.mktime W0 9 20 []) (by decide +kernel)
theorem mktime_wrong3 : ¬ Law { F0 with mktime := fun W m o s => Tmk.mktime (alter W fun c => match c with | .mktime t => .mktime { t with isdst := -1 } | c => c) m o s } := fun q => absurd (q.mktime W0 9 20 []) (by decide +kernel)
theorem mktime_wrong4 : ¬ Law { F0 with mktime := fun W m o s => (let (r, s) := Tmk.mktime W m o s; (if s.contains (.float (F64.ofInt (-1))) then 0 else r, s)) } := fun q => absurd (q.mktime (w (but isMk { r := -1, tm := now })) 9 20 []) (by decide +kernel)
theorem mktime_wrong5 : ¬ Law { F0 with mktime := fun W m o s => Tmk.mktime (edit W fun _ t => { t with wday := 0 }) m o s } := fun q => absurd (q.mktime (w (but isMk { r := -1, tm := { now with wday := -1 } })) 9 20 []) (by decide +kernel)
theorem zone_wrong1 : ¬ Law { F0 with «zone» := fun n p => [] } := fun q => absurd (q.zone 9 now) (by decide +kernel)
theorem zone_wrong2 : ¬ Law { F0 with «zone» := fun n p => getZone (n + 1) p } := fun q => absurd (q.zone 2 now) (by decide +kernel)
theorem zone_wrong3 : ¬ Law { F0 with «zone» := fun n p => (p.zone.getD []).take n } := fun q => absurd (q.zone 9 { now with zone := none }) (by decide +kernel)
theorem zone_wrong4 : ¬ Law { F0 with «zone» := fun n p => (p.zone.getD []).take n } := fun q => absurd (q.zone 9 { now with zone := some [65, 0, 66] }) (by decide +kernel)
theorem gmtoff_wrong1 : ¬ Law { F0 with gmtoff := fun t p => 0 } := fun q => absurd (q.gmtoff 5 now) (by decide +kernel)
theorem gmtoff_wrong2 : ¬ Law { F0 with gmtoff := fun t p => -p.gmtoff } := fun q => absurd (q.gmtoff 5 now) (by decide +kernel)
theorem gmtoff_wrong3 : ¬ Law { F0 with gmtoff := fun t p => t } := fun q => absurd (q.gmtoff 5 now) (by decide +kernel)
theorem initZone_wrong1 : ¬ Law { F0 with initZone := fun W m s => initTimezone (edit W fun _ t => { t with gmtoff := -t.gmtoff }) m s } := fun q => absurd (q.initZone (zoned (west 3600) (west 7200)) 9 []) (by decide +kernel)
theorem initZone_wrong2 : ¬ Law { F0 with initZone := fun W m s => initTimezone (edit W fun _ t => { t with zone := none }) m s } := fun q => absurd (q.initZone (zoned (west 3600) (west 7200)) 9 []) (by decide +kernel)
theorem initZone_wrong3 : ¬ Law { F0 with initZone := fun W m s => initTimezone (alter W fun c => match c with | .addInt m "timezone" x => .addInt m "timezone" (x - 3600) | c => c) m s } := fun q => absurd (q.initZone (zoned (west 7200) (west 3600)) 9 []) (by decide +kernel)
theorem initZone_wrong4 : ¬ Law { F0 with initZone := fun W m s => initTimezone (edit W fun _ t => { t with gmtoff := min t.gmtoff 172800 }) m s } := fun q => absurd (q.initZone (zoned (west 172801) (west 0)) 9 []) (by decide +kernel)
theorem initZone_wrong5 : ¬ Law { F0 with initZone := fun W m s => initTimezone (alter W fun c => match c with | .addInt m "daylight" _ => .addInt m "daylight" 0 | c => c) m s } := fun q => absurd (q.initZone (zoned (west 3600) (west 7200)) 9 []) (by decide +kernel)
theorem initZone_wrong6 : ¬ Law { F0 with initZone := fun W m s => initTimezone (deaf W isAdd) m s } := fun q => absurd (q.initZone (no isAdd (-1)) 9 []) (by decide +kernel)
theorem initZone_wrong7 : ¬ Law { F0 with initZone := fun W m s => initTimezone (deaf W isAddInt) m s } := fun q => absurd (q.initZone (no isAddInt (-1)) 9 []) (by decide +kernel)
theorem initZone_wrong8 : ¬ Law { F0 with initZone := fun W m s => initTimezone (deaf W isOccurred) m s } := fun q => absurd (q.initZone (no isOccurred 1) 9 []) (by decide +kernel)
theorem tzset_wrong1 : ¬ Law { F0 with tzset := fun W s => Tmk.tzset (without W fun c => c = .tzset) s } := fun q => absurd (q.tzset W0 []) (by decide +kernel)
theorem tzset_wrong2 : ¬ Law { F0 with tzset := fun W s => Tmk.tzset (without W isDecref) s } := fun q => absurd (q.tzset W0 []) (by decide +kernel)
theorem tzset_wrong3 : ¬ Law { F0 with tzset := fun W s => (NONE, s) } := fun q => absurd (q.tzset W0 []) (by decide +kernel)
theorem tzset_wrong4 : ¬ Law { F0 with tzset := fun W s => ((1 : Obj), (Tmk.tzset W s).2) } := fun q => absurd (q.tzset (no isOccurred 1) []) (by decide +kernel)
theorem tzset_wrong5 : ¬ Law { F0 with tzset := fun W s => Tmk.tzset (deaf W (fun c => c = .import' "time") 50) s } := fun q => absurd (q.tzset (no fun c => c = .import' "time") []) (by decide +kernel)
theorem exec_wrong1 : ¬ Law { F0 with exec := fun W m s => (let (r, s) := Tmk.exec W m s; (r, { s with type := 0 })) } := fun q => absurd (q.exec V0 9 ⟨0, []⟩) (by decide +kernel)
theorem exec_wrong2 : ¬ Law { F0 with exec := fun W m s => Tmk.exec (without W fun c => c = .addInt 9 "CLOCK_TAI" 11) m s } := fun q => absurd (q.exec V0 9 ⟨0, []⟩) (by decide +kernel)
theorem exec_wrong3 : ¬ Law { F0 with exec := fun W m s => Tmk.exec (alter W fun c => match c with | .fraction b n _ => .fraction b n 1000 | c => c) m s } := fun q => absurd (q.exec V0 9 ⟨0, []⟩) (by decide +kernel)
theorem exec_wrong4 : ¬ Law { F0 with exec := fun W m s => Tmk.exec (deaf W fun c => c = .ticksPerSecond) m s } := fun q => absurd (q.exec (noV fun c => c = .ticksPerSecond) 9 ⟨0, []⟩) (by decide +kernel)
theorem exec_wrong5 : ¬ Law { F0 with exec := fun W m s => Tmk.exec (deaf W fun c => c = .addType 9 50) m s } := fun q => absurd (q.exec (noV fun c => c = .addType 9 50) 9 ⟨0, []⟩) (by decide +kernel)
theorem exec_wrong6 : ¬ Law { F0 with exec := fun W m s => (let (r, s) := Tmk.exec W m s; (r, { s with type := 7 })) } := fun q => absurd (q.exec (noV (fun c => c = .newType) 0) 9 ⟨7, []⟩) (by decide +kernel)
theorem clear_wrong1 : ¬ Law { F0 with clear := fun W m s => (0, s) } := fun q => absurd (q.clear V0 9 ⟨7, []⟩) (by decide +kernel)
theorem clear_wrong2 : ¬ Law { F0 with clear := fun W m s => Tmk.clear (without W isDecref) m s } := fun q => absurd (q.clear V0 9 ⟨7, []⟩) (by decide +kernel)
theorem clear_wrong3 : ¬ Law { F0 with clear := fun W m s => (let (r, t) := Tmk.clear W m s; (r, { t with type := s.type })) } := fun q => absurd (q.clear V0 9 ⟨7, []⟩) (by decide +kernel)
theorem clear_wrong4 : ¬ Law { F0 with clear := fun W m s => (0, W.act (.decref 0) (Tmk.clear W m s).2) } := fun q => absurd (q.clear V0 9 ⟨0, []⟩) (by decide +kernel)
theorem free_wrong1 : ¬ Law { F0 with free := fun W m s => s } := fun q => absurd (q.free V0 9 ⟨7, []⟩) (by decide +kernel)
theorem free_wrong2 : ¬ Law { F0 with free := fun W m s => Tmk.free (without W isDecref) m s } := fun q => absurd (q.free V0 9 ⟨7, []⟩) (by decide +kernel)
theorem free_wrong3 : ¬ Law { F0 with free := fun W m s => { Tmk.free W m s with type := s.type } } := fun q => absurd (q.free V0 9 ⟨7, []⟩) (by decide +kernel)
theorem init_wrong1 : ¬ Law { F0 with init := fun W s => (0, s) } := fun q => absurd (q.init W0 []) (by decide +kernel)
theorem init_wrong2 : ¬ Law { F0 with init := fun W s => W.obj (.moduleDef "_time") s } := fun q => absurd (q.init W0 []) (by decide +kernel)
theorem init_wrong3 : ¬ Law { F0 with init := fun W s => W.obj (.import' "time") s } := fun q => absurd (q.init W0 []) (by decide +kernel)
theorem grow_wrong1 : ¬ Law { F0 with grow := fun W f t b n s => strftime1 (alter W fun c => match c with | .realloc b n => .realloc b (n / 4) | c => c) f t 64 b n s } := fun q => absurd (grown_is (by decide) (q.grow W0 [37, 97] now 0 1024 [] (by decide))) (by decide +kernel)
theorem grow_wrong2 : ¬ Law { F0 with grow := fun W f t b n s => ((0, 0, n), s) } := fun q => absurd (grown_is (by decide) (q.grow W0 [37, 97] now 0 4611686018427387904 [] (by decide))) (by decide +kernel)
theorem grow_wrong3 : ¬ Law { F0 with grow := fun W f t b n s => (match f with | [_, _, _, _, _] => strftime1 W [37] t 64 b n s | _ => strftime1 W f t 64 b n s) } := fun q => absurd (grown_is (by decide) (q.grow (w (but (fun c => match c with | .wcsftime .. => true | _ => false) {})) [37, 97, 98, 99, 100] now 0 1024 [] (by decide))) (by decide +kernel)
theorem grow_wrong4 : ¬ Law { F0 with grow := fun W f t b n s => strftime1 (alter W fun c => match c with | .wcsftime _ f t => .wcsftime 1024 f t | c => c) f t 64 b n s } := fun q => absurd (grown_is (by decide) (q.grow (w (but (fun c => match c with | .wcsftime .. => true | _ => false) {})) [37, 97, 98, 99, 100] now 0 1024 [] (by decide))) (by decide +kernel)
theorem grow_wrong5 : ¬ Law { F0 with grow := fun W f t b n s => strftime1 (without W isFree) f t 64 b n s } := fun q => absurd (grown_is (by decide) (q.grow (no fun c => c = .realloc 7 4096) [37, 97] now 7 1024 [] (by decide))) (by decide +kernel)

end PyLean.CoreLibs.Tmk

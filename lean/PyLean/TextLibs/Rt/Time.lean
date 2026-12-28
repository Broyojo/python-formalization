import PyLean.TextLibs.Rt.Send2
import PyLean.TextLibs.Lh.Files
import PyLean.TextLibs.Lg.Fmt

/-! Times in Lib/logging on actual values: the text of a time, the attributes of a TimedRotatingFileHandler, and its rollover -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxRecDepth 100000
namespace PyLean.TextLibs.Rt

open PyLean PyLean.TextLibs.Sh PyLean.TextLibs.Op
open PyLean.CoreLibs.Cli (raise tryX cs bind_run pure_run raise_run)

/-- A finite float as the quotient of two ints, the second above 0 -/
def flo (n d : Int) : V := .clo "float" [.int n, .int d]
/-- The text `t` is the number `n` in `w` decimal digits. -/
def Digits : Nat → Nat → T → Prop
  | 0, n, t => t = [] ∧ n = 0
  | w + 1, n, t => ∃ t' m d, t = t' ++ [48 + d] ∧ d < 10 ∧ n = 10 * m + d ∧ Digits w m t'
def digs : Nat → Nat → T
  | 0, _ => []
  | w + 1, n => digs w (n / 10) ++ [48 + n % 10]
theorem digs_is : ∀ (w n : Nat), n < 10 ^ w → Digits w n (digs w n)
  | 0, n, h => ⟨rfl, by simpa using h⟩
  | w + 1, n, h => ⟨_, n / 10, n % 10, rfl, Nat.mod_lt _ (by decide), by omega, digs_is w _ (by rw [Nat.pow_succ] at h; omega)⟩
/-- The fields of a time: year, month, day, hour, minute, second; day of the week from Monday 0, and whether the summer time holds -/
structure Stamp where
  y : Nat
  mo : Nat
  d : Nat
  h : Nat
  mi : Nat
  s : Nat
  wd : Nat
  dst : Bool
def Stamp.ok (t : Stamp) : Prop := 1000 ≤ t.y ∧ t.y < 10000 ∧ t.mo < 100 ∧ t.d < 100 ∧ t.h < 100 ∧ t.mi < 100 ∧ t.s < 100
/-- The struct_time; the day of the year is not used. -/
def Stamp.v (t : Stamp) : V := .tup [.int t.y, .int t.mo, .int t.d, .int t.h, .int t.mi, .int t.s, .int t.wd, .none, .int (if t.dst = true then 1 else 0)]
/-- A piece of a format of `strftime`: a text without `%`, or `%Y`, `%m`, `%d`, `%H`, `%M`, `%S` -/
inductive Piece | lit (t : T) | Y | m | d | H | M | S
def Piece.src : Piece → T | .lit t => t | .Y => cs "%Y" | .m => cs "%m" | .d => cs "%d" | .H => cs "%H" | .M => cs "%M" | .S => cs "%S"
def Piece.plain : Piece → Prop | .lit t => 37 ∉ t | _ => True
/-- What a piece is written as: four digits for the year, two for the others -/
def Piece.Is (t : Stamp) : Piece → T → Prop
  | .lit x, r => r = x | .Y, r => Digits 4 t.y r | .m, r => Digits 2 t.mo r | .d, r => Digits 2 t.d r | .H, r => Digits 2 t.h r | .M, r => Digits 2 t.mi r | .S, r => Digits 2 t.s r
/-- The text `r` is the format `f` with each piece written in its place. -/
def Written (t : Stamp) (f r : T) : Prop := ∃ l : List (Piece × T), (∀ p ∈ l, p.1.plain ∧ p.1.Is t p.2) ∧ f = l.flatMap (·.1.src) ∧ r = l.flatMap (·.2)
/-- `time.strftime`, for these directives -/
def strf (t : Stamp) : T → Option T
  | 37 :: 89 :: f => (strf t f).map (digs 4 t.y ++ ·)
  | 37 :: 109 :: f => (strf t f).map (digs 2 t.mo ++ ·)
  | 37 :: 100 :: f => (strf t f).map (digs 2 t.d ++ ·)
  | 37 :: 72 :: f => (strf t f).map (digs 2 t.h ++ ·)
  | 37 :: 77 :: f => (strf t f).map (digs 2 t.mi ++ ·)
  | 37 :: 83 :: f => (strf t f).map (digs 2 t.s ++ ·)
  | 37 :: _ => none
  | c :: f => (strf t f).map (c :: ·)
  | [] => some []
theorem strf_lit (t : Stamp) : ∀ (x f : T), 37 ∉ x → strf t (x ++ f) = (strf t f).map (x ++ ·)
  | [], f, _ => by simp
  | c :: x, f, h => by
    simp only [List.mem_cons, not_or] at h
    have : strf t (c :: (x ++ f)) = (strf t (x ++ f)).map (c :: ·) := by
      have hc : c ≠ 37 := Ne.symm h.1
      rw [strf.eq_def]; split <;> simp_all
    rw [List.cons_append, this, strf_lit t x f h.2]; cases strf t f <;> rfl
/-- For a format of such pieces there is one text, and `strf` gives it. -/
theorem strf_is {t : Stamp} (h : t.ok) : ∀ (l : List Piece), (∀ p ∈ l, p.plain) → ∃ r, strf t (l.flatMap (·.src)) = some r ∧ Written t (l.flatMap (·.src)) r
  | [], _ => ⟨[], rfl, [], by simp, rfl, rfl⟩
  | p :: l, hp => by
    obtain ⟨r, e, m, h1, h2, h3⟩ := strf_is h l fun q hq => hp q (by simp [hq])
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h
    have go : ∀ x : T, p.Is t x → strf t (p.src ++ l.flatMap (·.src)) = some (x ++ r) → ∃ r, strf t ((p :: l).flatMap (·.src)) = some r ∧ Written t ((p :: l).flatMap (·.src)) r := fun x hx hs =>
      ⟨x ++ r, by rw [List.flatMap_cons]; exact hs, (p, x) :: m, by
        intro q hq; rcases List.mem_cons.1 hq with rfl | hq
        · exact ⟨hp p (by simp), hx⟩
        · exact h1 q hq, by rw [List.flatMap_cons, List.flatMap_cons, ← h2], by rw [List.flatMap_cons, ← h3]⟩
    cases p with
    | lit x => exact go x rfl (by rw [show (Piece.lit x).src = x from rfl, strf_lit t x _ (hp (.lit x) (by simp)), e]; rfl)
    | Y => exact go (digs 4 t.y) (digs_is 4 _ (by omega)) (by show strf t (37 :: 89 :: l.flatMap (·.src)) = _; simp only [strf, e]; rfl)
    | m => exact go (digs 2 t.mo) (digs_is 2 _ (by omega)) (by show strf t (37 :: 109 :: l.flatMap (·.src)) = _; simp only [strf, e]; rfl)
    | d => exact go (digs 2 t.d) (digs_is 2 _ (by omega)) (by show strf t (37 :: 100 :: l.flatMap (·.src)) = _; simp only [strf, e]; rfl)
    | H => exact go (digs 2 t.h) (digs_is 2 _ (by omega)) (by show strf t (37 :: 72 :: l.flatMap (·.src)) = _; simp only [strf, e]; rfl)
    | M => exact go (digs 2 t.mi) (digs_is 2 _ (by omega)) (by show strf t (37 :: 77 :: l.flatMap (·.src)) = _; simp only [strf, e]; rfl)
    | S => exact go (digs 2 t.s) (digs_is 2 _ (by omega)) (by show strf t (37 :: 83 :: l.flatMap (·.src)) = _; simp only [strf, e]; rfl)

theorem digs_one : ∀ {w n : Nat} {t : T}, Digits w n t → t = digs w n
  | 0, _, _, h => h.1
  | w + 1, n, _, ⟨t', m, d, h1, h2, h3, h4⟩ => by
    subst h1; rw [digs, digs_one h4, show n / 10 = m by omega, show n % 10 = d by omega]
/-- There is only one text for a format. -/
theorem strf_of {t : Stamp} {f r : T} (h : Written t f r) : strf t f = some r := by
  obtain ⟨m, h1, rfl, rfl⟩ := h
  induction m with
  | nil => rfl
  | cons q m ih =>
    obtain ⟨p, x⟩ := q
    have e := ih fun a ha => h1 a (by simp [ha])
    obtain ⟨hp, hx⟩ := h1 (p, x) (by simp)
    rw [List.flatMap_cons, List.flatMap_cons]
    cases p with
    | lit y => obtain rfl : x = y := hx; show strf t (x ++ _) = _; rw [strf_lit t x _ hp, e]; rfl
    | Y => rw [digs_one hx]; show strf t (37 :: 89 :: m.flatMap (·.1.src)) = _; simp only [strf, e]; rfl
    | m => rw [digs_one hx]; show strf t (37 :: 109 :: m.flatMap (·.1.src)) = _; simp only [strf, e]; rfl
    | d => rw [digs_one hx]; show strf t (37 :: 100 :: m.flatMap (·.1.src)) = _; simp only [strf, e]; rfl
    | H => rw [digs_one hx]; show strf t (37 :: 72 :: m.flatMap (·.1.src)) = _; simp only [strf, e]; rfl
    | M => rw [digs_one hx]; show strf t (37 :: 77 :: m.flatMap (·.1.src)) = _; simp only [strf, e]; rfl
    | S => rw [digs_one hx]; show strf t (37 :: 83 :: m.flatMap (·.1.src)) = _; simp only [strf, e]; rfl

/-! ### `Formatter.formatTime` -/

/-- `f % (s, x)` for a float `x`, with the places %s and %03d; the second takes the whole number of the float, which has here at most three digits. -/
def msecF (s : T) (ms : Nat) : T → Option T
  | 37 :: 115 :: f => (msecF s ms f).map (s ++ ·)
  | 37 :: 48 :: 51 :: 100 :: f => if ms < 1000 then (msecF s ms f).map (digs 3 ms ++ ·) else none
  | 37 :: _ => none
  | c :: f => (msecF s ms f).map (c :: ·)
  | [] => some []
def timeOf : V → Option Stamp
  | .tup [.int y, .int mo, .int d, .int h, .int mi, .int s, .int wd, _, .int dst] => some ⟨y.toNat, mo.toNat, d.toNat, h.toNat, mi.toNat, s.toNat, wd.toNat, dst != 0⟩
  | _ => none
theorem timeOf_v (t : Stamp) : timeOf t.v = some t := by unfold timeOf Stamp.v; cases t with | mk y mo d h mi s wd dst => cases dst <;> rfl
def strftimeM (f : T) (t : V) : Mv V := match timeOf t with | some t => (match strf t f with | some r => pure (.str r) | none => unmodelled) | none => unmodelled
/-- `conv` is `self.converter`: a function from the time in seconds, a float, to the fields. -/
def fmtTm (conv : Int → Int → Stamp) (n : String) (a : List V) : Option (Mv V) := match n, a with
  | "_.converter(_)", [_, .clo "float" [.int n, .int d]] => some (pure (conv n d).v)
  | "time.strftime(_, _)", [.str f, t] => some (strftimeM f t)
  | "_ % _", [.str f, .tup [.str s, .clo "float" [.int n, .int d]]] => some (if 0 ≤ n then (match msecF s (n.toNat / d.toNat) f with | some t => pure (.str t) | none => unmodelled) else unmodelled)
  | _, _ => none
rtable fmtTm
abbrev Wfmt (conv : Int → Int → Stamp) : World St V := vW (also (fmtTm conv) base) cmps
/-- `formatTime(record, datefmt)`: with a true `datefmt` it is this format with each piece written in its place for the fields that the converter gives for `record.created`. Without one it is `default_time_format` written so, and behind it, for a `default_msec_format` that is `%s`, a text and `%03d`, this text and the whole number of `record.msecs` in three digits, and nothing for None or an empty one. So with the defaults the time 2024-03-05 07:08:09 and 45.0 give `2024-03-05 07:08:09,045`. Nothing changes. -/
def TimeTextLaw (f : (Int → Int → Stamp) → V × V × Option V → Mv V) : Prop := ∀ (conv : Int → Int → Stamp) (s : St) (k r : Nat) (n d : Int) (ms : Nat) (def_ : List Piece) (sep : Option T), (conv n d).ok → ms < 1000 → (∀ p ∈ def_, p.plain) → (∀ t ∈ sep, 37 ∉ t) →
  s.heap r "created" = some (flo n d) → s.heap r "msecs" = some (flo ms 1) → s.heap k "default_time_format" = some (.str (def_.flatMap (·.src))) →
  (s.heap k "default_msec_format" = some (match sep with | some t => .str (cs "%s" ++ t ++ cs "%03d") | none => .none) ∨ sep = none ∧ s.heap k "default_msec_format" = some (.str [])) →
  (∀ l : List Piece, (∀ p ∈ l, p.plain) → l.flatMap (·.src) ≠ [] → ∃ t, f conv (.obj k, .obj r, some (.str (l.flatMap (·.src)))) s = (.ok (.str t), s) ∧ Written (conv n d) (l.flatMap (·.src)) t) ∧
  ∀ o : Option V, (o = none ∨ o = some .none ∨ o = some (.str [])) → ∃ t m, f conv (.obj k, .obj r, o) s = (.ok (.str (t ++ m)), s) ∧ Written (conv n d) (def_.flatMap (·.src)) t ∧
    match sep with | none => m = [] | some x => ∃ y, Digits 3 ms y ∧ m = x ++ y
def TimeTextReal : Prop := TimeTextLaw fun conv => Lg.formatTime (Wfmt conv)
theorem msec_lit (s : T) (ms : Nat) : ∀ (x f : T), 37 ∉ x → msecF s ms (x ++ f) = (msecF s ms f).map (x ++ ·)
  | [], f, _ => by simp
  | c :: x, f, h => by
    simp only [List.mem_cons, not_or] at h
    have : msecF s ms (c :: (x ++ f)) = (msecF s ms (x ++ f)).map (c :: ·) := by
      have hc : c ≠ 37 := Ne.symm h.1
      rw [msecF.eq_def]; split <;> simp_all
    rw [List.cons_append, this, msec_lit s ms x f h.2]; cases msecF s ms f <;> rfl
theorem timeTextReal_proven : TimeTextReal := by
  intro conv s k r n d ms def_ sep ho hm hd hs h1 h2 h3 h4
  unfold flo at h1 h2
  refine ⟨fun l hl hne => ?_, fun o ho' => ?_⟩
  · obtain ⟨t, e, w⟩ := strf_is ho l hl
    refine ⟨t, ?_, w⟩
    have ne : (l.flatMap (·.src)).isEmpty = false := by cases x : l.flatMap (·.src) with | nil => exact absurd x hne | cons => rfl
    unfold Lg.formatTime; vrun [h1, ne, strftimeM, timeOf_v, e]
  · obtain ⟨t, e, w⟩ := strf_is ho def_ hd
    cases sep with
    | none =>
      refine ⟨t, [], ?_, w, rfl⟩
      rw [List.append_nil]
      rcases h4 with h4 | ⟨_, h4⟩ <;> rcases ho' with rfl | rfl | rfl <;> (unfold Lg.formatTime; vrun [h1, h3, h4, strftimeM, timeOf_v, e, List.isEmpty_nil])
    | some x =>
      have h4 : s.heap k "default_msec_format" = some (.str (cs "%s" ++ x ++ cs "%03d")) := by rcases h4 with h4 | ⟨h, _⟩; exact h4; cases h
      have m1 : msecF t (Int.toNat ms / Int.toNat 1) (cs "%s" ++ x ++ cs "%03d") = some (t ++ (x ++ digs 3 ms)) := by
        rw [show Int.toNat (ms : Int) / Int.toNat 1 = ms by simp, List.append_assoc]
        show msecF t ms (37 :: 115 :: (x ++ cs "%03d")) = _
        simp only [msecF]; rw [msec_lit t ms x _ (hs x rfl), show cs "%03d" = 37 :: 48 :: 51 :: 100 :: [] from rfl]; simp only [msecF, hm, if_true]; simp
      refine ⟨t, x ++ digs 3 ms, ?_, w, _, digs_is 3 ms (by omega), rfl⟩
      have ne : (cs "%s" ++ x ++ cs "%03d").isEmpty = false := rfl
      rcases ho' with rfl | rfl | rfl <;> (unfold Lg.formatTime; vrun [h1, h2, h3, h4, ne, strftimeM, timeOf_v, e, List.isEmpty_nil, Int.natCast_nonneg, m1])

/-! ### `TimedRotatingFileHandler.__init__` -/

/-- The outside: which file is there with which time of change, the clock (floats), and `computeRollover`, which is a function of the attributes and the time -/
structure RollW where
  mtime : T → Option (Int × Int)
  now : Int × Int
  base : T → T
  roll : List V → Int → Int
  bad : String → List V → Option V
  utf8 : Bool
/-- `io.text_encoding(None)`: the name for the UTF-8 mode, which is the default of 3.15, and the one without it -/
def RollW.enc (w : RollW) : T := if w.utf8 = true then cs "utf-8" else cs "locale"
/-- `dayOfWeek`, or None if it is not there -/
def dayV : V → Mv V
  | .obj k => fun s => (.ok ((s.heap k "dayOfWeek").getD .none), s)
  | _ => unmodelled
@[rrun] theorem dayV_run (k : Nat) (s : St) : dayV (.obj k) s = (.ok ((s.heap k "dayOfWeek").getD .none), s) := rfl
/-- The attributes that `computeRollover` reads -/
def rollArgs (k : V) : Mv (List V) := do
  let day ← dayV k
  return [← attrV "when" k, ← attrV "interval" k, ← attrV "utc" k, ← attrV "atTime" k, day]
def initT (w : RollW) (n : String) (a : List V) : Option (Mv V) := match n, a with
  | "io.text_encoding(_)", [.none] => some (pure (.str w.enc))
  | "io.text_encoding(_)", [.str t] => some (pure (.str t))
  | "BaseRotatingHandler.__init__(_, _, _, encoding=_, delay=_, errors=_)", [k, .str f, m, e, d, r] => some do let _ ← out w.bad "init" [.str f, m, e, d, r] .none; setV "baseFilename" k (.str (w.base f)); return .none
  | "re.compile(_, _)", [p, _] => some (pure (.clo "pattern" [p]))
  | "os.path.exists(_)", [.str f] => some (pure (.bool (w.mtime f).isSome))
  | "os.stat(_)", [.str f] => some (match w.mtime f with | some _ => pure (.clo "stat" [.str f]) | none => raise (.exc "FileNotFoundError" []))
  | "time.time()", [] => some (pure (flo w.now.1 w.now.2))
  | "int(_)", [.clo "float" [.int n, .int d]] => some (pure (.int (n.tdiv d)))
  | "int(_)", [.str [c]] => some (if 48 ≤ c ∧ c ≤ 57 then pure (.int (c - 48 : Nat)) else unmodelled)
  | "_.computeRollover(_)", [k, .int t] => some do return .int (w.roll (← rollArgs k) t)
  | _, _ => none
rtable initT
def txtLt (n : String) (a : List V) : Option Bool := match n, a with
  | "_ < _", [.str a, .str b] => some (decide (a < b))
  | "_ > _", [.str a, .str b] => some (decide (b < a))
  | _, _ => none
rtable txtLt
def statA (w : RollW) (n : String) (v : V) : Mv V := match v with
  | .clo "stat" [.str f] => (match n with | "st_mtime" => (match w.mtime f with | some t => pure (flo t.1 t.2) | none => unmodelled) | _ => unmodelled)
  | v => attrV n v
@[rrun] theorem statA_obj (w : RollW) (n : String) (k : Nat) (s : St) : statA w n (.obj k) s = match s.heap k n with | some v => (.ok v, s) | none => (.error (bad "AttributeError" (cs n)), s) := rfl
@[rrun] theorem statA_stat (w : RollW) (f : T) (s : St) : statA w "st_mtime" (.clo "stat" [.str f]) s = match w.mtime f with | some t => (.ok (flo t.1 t.2), s) | none => (.error (.exc "unmodelled" []), s) := by
  show (match w.mtime f with | some t => pure (flo t.1 t.2) | none => unmodelled : Mv V) s = _; cases w.mtime f <;> rfl
abbrev Winit (w : RollW) : World St V := vX (also (initT w) base) (alsoT txtLt cmps) [] numV (statA w)
/-- For a `when` in upper case: the seconds of its unit, how many of the fields year, month, day, hour, minute, second a file name shows, and the day of the week, if it has one -/
def Kind (when_ : T) (sec : Int) (n : Nat) (day : Option Nat) : Prop := (when_ = cs "S" ∧ sec = 1 ∧ n = 6 ∧ day = none) ∨ (when_ = cs "M" ∧ sec = 60 ∧ n = 5 ∧ day = none) ∨ (when_ = cs "H" ∧ sec = 60 * 60 ∧ n = 4 ∧ day = none) ∨
  ((when_ = cs "D" ∨ when_ = cs "MIDNIGHT") ∧ sec = 24 * 60 * 60 ∧ n = 3 ∧ day = none) ∨ ∃ d, d ≤ 6 ∧ when_ = [87, 48 + d] ∧ sec = 7 * 24 * 60 * 60 ∧ n = 3 ∧ day = some d
/-- The first `n` fields: what is before each, its directive, and its number of digits -/
def suffixOf (n : Nat) : T := ((["%Y", "-%m", "-%d", "_%H", "-%M", "-%S"].take n).map cs).flatten
def patternOf (n : Nat) : T := cs "(?<!\\d)" ++ (((["\\d{4}", "-\\d{2}", "-\\d{2}", "_\\d{2}", "-\\d{2}", "-\\d{2}"].take n).map cs).flatten) ++ cs "(?!\\d)"
/-- `TimedRotatingFileHandler(filename, when, interval, backupCount, ..., utc, atTime)`. In upper case, `when` is S, M, H, D or MIDNIGHT, or W and a digit from 0 to 6: the unit is a second, a minute, an hour, a day, a day, a week. `interval` becomes this many units in seconds. The suffix of a file name shows the time from the year down to the unit (to the day for a day or a week), and `extMatch` is the same with `\d{4}` and `\d{2}` for the directives and no digit before or after it. `dayOfWeek` is the digit. `rolloverAt` is what `computeRollover` gives, with these attributes, for the time of the last change of the file in whole seconds, or for the time now if there is no file. Another `when` is a ValueError with it in the text: one text for a W that has not two characters, one for a W and another character, one for the rest. If the base class raises, the exception goes on and no attribute is set. No other attribute changes. -/
def InitLaw2 (f : RollW → V × Lh.TimeArgs V → Mv Unit) : Prop := ∀ (w : RollW) (s : St) (k : Nat) (file : T) (whenO : Option T) (intervalO backupO : Option Int) (utcO : Option Bool) (at_ delayO : Option V) (l : List V), s.heap 7 "log" = some (.lst l) → (∀ t ∈ whenO, Ascii t) →
  let when_ := (whenO.getD (cs "h")).map upc
  let r := f w (.obj k, { filename := .str file, when_ := whenO.map .str, interval := intervalO.map .int, backupCount := backupO.map .int, encoding := none, delay := delayO, utc := utcO.map .bool, atTime := at_, errors := none }) s
  let first : List V := [.str file, .str (cs "a"), .str w.enc, delayO.getD (.bool false), .none]
  let given (h : Heap) : Prop := h k "when" = some (.str when_) ∧ h k "backupCount" = some (.int (backupO.getD 0)) ∧ h k "utc" = some (.bool (utcO.getD false)) ∧ h k "atTime" = some (at_.getD .none) ∧ h k "baseFilename" = some (.str (w.base file))
  let keeps (l : List String) : Prop := ∀ j a, ¬(j = 7 ∧ a = "log") → ¬(j = k ∧ a ∈ l) → r.2.heap j a = s.heap j a
  (∀ e, w.bad "init" first = some e → r.1 = .error e ∧ keeps []) ∧
  (w.bad "init" first = none →
    (∀ sec n day, Kind when_ sec n day → r.1 = .ok () ∧ given r.2.heap ∧ r.2.heap k "interval" = some (.int (sec * intervalO.getD 1)) ∧ r.2.heap k "suffix" = some (.str (suffixOf n)) ∧ r.2.heap k "extMatch" = some (.clo "pattern" [.str (patternOf n)]) ∧
      (∀ d, day = some d → r.2.heap k "dayOfWeek" = some (.int d)) ∧ (day = none → r.2.heap k "dayOfWeek" = s.heap k "dayOfWeek") ∧
      (let t := (w.mtime (w.base file)).getD w.now
       r.2.heap k "rolloverAt" = some (.int (w.roll [.str when_, .int (sec * intervalO.getD 1), .bool (utcO.getD false), at_.getD .none, (day.map fun d => V.int d).getD ((s.heap k "dayOfWeek").getD .none)] (t.1.tdiv t.2)))) ∧
      keeps ["baseFilename", "when", "backupCount", "utc", "atTime", "interval", "suffix", "extMatch", "dayOfWeek", "rolloverAt"]) ∧
    ((¬∃ sec n day, Kind when_ sec n day) → given r.2.heap ∧ r.1 = .error (bad "ValueError" (
      (if when_.head? ≠ some 87 then cs "Invalid rollover interval specified: " else if when_.length = 2 then cs "Invalid day specified for weekly rollover: " else cs "You must specify a day for weekly rollover from 0 to 6 (0 is Monday): ") ++ when_))))
def InitReal2 : Prop := InitLaw2 fun w => Lh.timedInit (Winit w)
/-- What `__init__` does up to the unit -/
def upHeap (h : Heap) (w : RollW) (k : Nat) (file W : T) (b : Int) (u : Bool) (a : V) : Heap := (((((h.set k "baseFilename" (.str (w.base file))).set k "when" (.str W)).set k "backupCount" (.int b)).set k "utc" (.bool u)).set k "atTime" a)
theorem one_lt (a b : Nat) : decide (([a] : T) < [b]) = decide (a < b) := by simp [List.cons_lt_cons_iff]
theorem whenIs_run (w : RollW) (s : St) (k : Nat) (W : T) (t : String) (h : s.heap k "when" = some (.str W)) : Lh.whenIs (Winit w) (.obj k) t s = (.ok (W == cs t), s) := by unfold Lh.whenIs; vrun [h]
theorem weekly_run (w : RollW) (s : St) (k : Nat) (W : T) (h : s.heap k "when" = some (.str W)) : Lh.weekly (Winit w) (.obj k) s = (.ok ((cs "W").isPrefixOf W), s) := by unfold Lh.weekly; vrun [h]
theorem fail_run (w : RollW) (s : St) (W : T) (c : String) (x : String) (hx : 37 ∉ cs x) (t : String) (ht : cs t = cs x ++ cs "%s") : (Lg.failF (Winit w) c t (.str W) : Mv V) s = (.error (bad c (cs x ++ W)), s) := by
  have : pct (cs x ++ cs "%s") [.str W] = some (cs x ++ W) := by rw [pct_lit _ _ _ hx]; simp [pct, cs, strV]
  unfold Lg.failF fmt; vrun [ht, pctM, this]; rfl
def withDay (h : Heap) (k : Nat) (sec : Int) : Option Nat → Heap
  | none => h.set k "interval" (.int sec)
  | some d => (h.set k "interval" (.int sec)).set k "dayOfWeek" (.int d)
def dayOr (o : Option V) : Option Nat → Option V
  | none => o
  | some d => some (.int d)
/-- What the chain of the units does, for a `when` in the attribute -/
theorem when_run (w : RollW) (s : St) (k : Nat) (W : T) (h : s.heap k "when" = some (.str W)) :
    (∀ sec n day, Kind W sec n day → Lh.whenPeriod (Winit w) (.obj k) s = (.ok (.str (patternOf n)), { s with heap := (withDay s.heap k sec day).set k "suffix" (.str (suffixOf n)) })) ∧
    ((¬∃ sec n day, Kind W sec n day) → ∃ s', Lh.whenPeriod (Winit w) (.obj k) s = (.error (bad "ValueError" ((if W.head? ≠ some 87 then cs "Invalid rollover interval specified: " else if W.length = 2 then cs "Invalid day specified for weekly rollover: " else cs "You must specify a day for weekly rollover from 0 to 6 (0 is Monday): ") ++ W)), s') ∧
      ∀ j a, a ≠ "interval" → s'.heap j a = s.heap j a) := by
  have wi := fun t => whenIs_run w s k W t h
  have we := weekly_run w s k W h
  constructor
  · rintro sec n day (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl | rfl, rfl, rfl, rfl⟩ | ⟨d, hd, rfl, rfl, rfl, rfl⟩)
    · unfold Lh.whenPeriod Lh.period; vrun [wi, show (cs "S" == cs "S") = true from rfl]; rfl
    · unfold Lh.whenPeriod Lh.period; vrun [wi, show (cs "M" == cs "S") = false from rfl, show (cs "M" == cs "M") = true from rfl]; rfl
    · unfold Lh.whenPeriod Lh.period; vrun [wi, show (cs "H" == cs "S") = false from rfl, show (cs "H" == cs "M") = false from rfl, show (cs "H" == cs "H") = true from rfl]; rfl
    · unfold Lh.whenPeriod Lh.period Lg.orM; vrun [wi, show (cs "D" == cs "S") = false from rfl, show (cs "D" == cs "M") = false from rfl, show (cs "D" == cs "H") = false from rfl, show (cs "D" == cs "D") = true from rfl]; rfl
    · unfold Lh.whenPeriod Lh.period Lg.orM; vrun [wi, show (cs "MIDNIGHT" == cs "S") = false from rfl, show (cs "MIDNIGHT" == cs "M") = false from rfl, show (cs "MIDNIGHT" == cs "H") = false from rfl, show (cs "MIDNIGHT" == cs "D") = false from rfl, show (cs "MIDNIGHT" == cs "MIDNIGHT") = true from rfl]; rfl
    · have a : ∀ x : String, x ∈ ["S", "M", "H", "D", "MIDNIGHT"] → (([87, 48 + d] : T) == cs x) = false := by
        intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp [cs]
      have l1 : decide (([48 + d] : T) < cs "0") = false := by rw [show cs "0" = [48] from rfl, one_lt]; simp
      have l2 : decide (cs "6" < ([48 + d] : T)) = false := by rw [show cs "6" = [54] from rfl, one_lt]; simp; omega
      have e : (48 ≤ 48 + d ∧ 48 + d ≤ 57) := by omega
      unfold Lh.whenPeriod Lh.weekPeriod Lh.dayChar Lg.orM
      vrun [wi, we, h, a "S" (by simp), a "M" (by simp), a "H" (by simp), a "D" (by simp), a "MIDNIGHT" (by simp), show ((cs "W").isPrefixOf [87, 48 + d]) = true by simp [cs], show (([87, 48 + d] : T).length : Int) = 2 from rfl, l1, l2, Int.reduceAdd, not_true_eq_false, ne_eq, eq_self]
      rw [if_pos e, show 48 + d - 48 = d by omega]; rfl
  · intro hn
    have a : ∀ x : String, x ∈ ["S", "M", "H", "D", "MIDNIGHT"] → (W == cs x) = false := by
      intro x hx; rw [Bool.eq_false_iff]; intro e; have e := eq_of_beq e; subst e
      apply hn; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact ⟨_, _, _, .inl ⟨rfl, rfl, rfl, rfl⟩⟩
      · exact ⟨_, _, _, .inr (.inl ⟨rfl, rfl, rfl, rfl⟩)⟩
      · exact ⟨_, _, _, .inr (.inr (.inl ⟨rfl, rfl, rfl, rfl⟩))⟩
      · exact ⟨_, _, _, .inr (.inr (.inr (.inl ⟨.inl rfl, rfl, rfl, rfl⟩)))⟩
      · exact ⟨_, _, _, .inr (.inr (.inr (.inl ⟨.inr rfl, rfl, rfl, rfl⟩)))⟩
    have ne : ((cs "W").isPrefixOf W) = decide (W.head? = some 87) := by 
      cases W with
      | nil => rfl
      | cons c R =>
        rw [show (cs "W").isPrefixOf (c :: R) = (87 == c) by show (87 == c && List.isPrefixOf [] R) = _; simp]
        by_cases q : c = 87
        · subst q; rfl
        · have : ¬87 = c := Ne.symm q
          simp [q, this]
    unfold Lh.whenPeriod Lg.orM
    vrun [wi, we, a "S" (by simp), a "M" (by simp), a "H" (by simp), a "D" (by simp), a "MIDNIGHT" (by simp), ne]
    by_cases hw : W.head? = some 87
    · simp only [hw, decide_true, if_true, not_true_eq_false, if_false]
      refine ⟨{ s with heap := s.heap.set k "interval" (.int 604800) }, ?_, fun j a ha => by simp [Heap.set, ha]⟩
      unfold Lh.weekPeriod
      by_cases hl : W.length = 2
      · obtain ⟨c, rfl⟩ : ∃ c, W = [87, c] := by match W, hl, hw with | [b, c], _, hw => simp at hw; exact ⟨c, by rw [hw]⟩
        have hc : c < 48 ∨ 54 < c := by
          by_cases x : c < 48; exact .inl x
          by_cases y : 54 < c; exact .inr y
          exact absurd ⟨_, _, _, .inr (.inr (.inr (.inr ⟨c - 48, by omega, by rw [show 48 + (c - 48) = c by omega], rfl, rfl, rfl⟩)))⟩ hn
        unfold Lh.dayChar Lg.orM
        vrun [h, show (([87, c] : T).length : Int) = 2 from rfl, show cs "0" = [48] from rfl, show cs "6" = [54] from rfl, one_lt, Int.reduceAdd, not_true_eq_false, ne_eq, eq_self]
        rcases hc with hc | hc
        · simp only [hc, decide_true, if_true]; vrun [h]; exact fail_run w _ _ _ "Invalid day specified for weekly rollover: " (by decide) _ rfl
        · have : ¬c < 48 := by omega
          simp only [hc, this, decide_true, decide_false, if_true, Bool.false_eq_true, if_false]; vrun [h, hc, decide_true]; exact fail_run w _ _ _ "Invalid day specified for weekly rollover: " (by decide) _ rfl
      · have : ¬((W.length : Int) = 2) := by omega
        vrun [h]; simp only [this, hl, not_false_eq_true, if_true, if_false]
        exact fail_run w _ _ _ "You must specify a day for weekly rollover from 0 to 6 (0 is Monday): " (by decide) _ rfl
    · simp only [hw, decide_false, Bool.false_eq_true, if_false, not_false_eq_true, if_true]
      exact ⟨s, by vrun [h]; exact fail_run w _ _ _ "Invalid rollover interval specified: " (by decide) _ rfl, fun _ _ _ => rfl⟩
theorem dayOr_get (o : Option V) (day : Option Nat) : (dayOr o day).getD .none = (day.map fun d => V.int d).getD (o.getD .none) := by
  cases day <;> cases o <;> rfl
theorem upc_h : (cs "h").map upc = cs "H" := rfl
theorem initReal2_proven : InitReal2 := by
  intro w s k file whenO intervalO backupO utcO at_ delayO l hl ha
  dsimp only
  have up : upper (whenO.getD (cs "h")) = (whenO.getD (cs "h")).map upc := by
    cases whenO with | none => rfl | some t => exact upper_ascii (ha t rfl)
  have o1 : ((whenO.map V.str).getD (.str (cs "h"))) = .str (whenO.getD (cs "h")) := by cases whenO <;> rfl
  have o2 : ((backupO.map V.int).getD (.int 0)) = .int (backupO.getD 0) := by cases backupO <;> rfl
  have o3 : ((utcO.map V.bool).getD (.bool false)) = .bool (utcO.getD false) := by cases utcO <;> rfl
  have o4 : ((intervalO.map V.int).getD (.int 1)) = .int (intervalO.getD 1) := by cases intervalO <;> rfl
  generalize hW : (whenO.getD (cs "h")).map upc = W at up ⊢
  constructor
  · intro e he
    have : Lh.timedInit (Winit w) (.obj k, { filename := .str file, when_ := whenO.map .str, interval := intervalO.map .int, backupCount := backupO.map .int, encoding := none, delay := delayO, utc := utcO.map .bool, atTime := at_, errors := none }) s = (.error e, noted s (.tup (.str (cs "init") :: [.str file, .str (cs "a"), .str w.enc, delayO.getD (.bool false), .none]))) := by
      unfold Lh.timedInit; vrun [he]
    rw [this]; exact ⟨rfl, fun j a h _ => noted_other _ _ _ _ h⟩
  · intro hb
    let s0 := noted s (.tup (.str (cs "init") :: [.str file, .str (cs "a"), .str w.enc, delayO.getD (.bool false), .none]))
    let s1 : St := { s0 with heap := upHeap s0.heap w k file W (backupO.getD 0) (utcO.getD false) (at_.getD .none) }
    have h0 : ∀ j a, ¬(j = 7 ∧ a = "log") → s0.heap j a = s.heap j a := fun j a h => noted_other _ _ _ _ h
    have gv : ∀ H : Heap, (∀ a ∈ ["when", "backupCount", "utc", "atTime", "baseFilename"], H k a = s1.heap k a) → H k "when" = some (.str W) ∧ H k "backupCount" = some (.int (backupO.getD 0)) ∧ H k "utc" = some (.bool (utcO.getD false)) ∧ H k "atTime" = some (at_.getD .none) ∧ H k "baseFilename" = some (.str (w.base file)) := by
      intro H hH; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [hH _ (by simp)] <;> simp [s1, upHeap, Heap.set]
    have hw1 : s1.heap k "when" = some (.str W) := (gv s1.heap fun _ _ => rfl).1
    have begin_ : Lh.timedInit (Winit w) (.obj k, { filename := .str file, when_ := whenO.map .str, interval := intervalO.map .int, backupCount := backupO.map .int, encoding := none, delay := delayO, utc := utcO.map .bool, atTime := at_, errors := none }) s =
        (do
          let ext ← Lh.whenPeriod (Winit w) (.obj k)
          (Winit w).setattr "extMatch" (.obj k) (← (Winit w).call "re.compile(_, _)" [ext, (Winit w).glob "re.ASCII"])
          (Winit w).setattr "interval" (.obj k) (← (Winit w).call "_ * _" [← (Winit w).attr "interval" (.obj k), .int (intervalO.getD 1)])
          let filename ← (Winit w).attr "baseFilename" (.obj k)
          let t ← if (← asks (Winit w) "os.path.exists(_)" [filename]) = true then (Winit w).attr "st_mtime" (← (Winit w).call "os.stat(_)" [filename]) else (Winit w).call "time.time()" []
          (Winit w).setattr "rolloverAt" (.obj k) (← (Winit w).call "_.computeRollover(_)" [.obj k, ← (Winit w).call "int(_)" [t]])) s1 := by
      unfold Lh.timedInit; vrun [hb, o1, o2, o3, o4, up]; rfl
    rw [begin_]
    obtain ⟨w1, w2⟩ := when_run w s1 k W hw1
    constructor
    · intro sec n day hk
      have e := w1 sec n day hk
      rw [bind_run, e]; dsimp only
      generalize hH : (withDay s1.heap k sec day).set k "suffix" (.str (suffixOf n)) = H1
      have g1 : ∀ j a, ¬(j = k ∧ a ∈ ["interval", "dayOfWeek", "suffix"]) → H1 j a = s1.heap j a := by
        intro j a h; rw [← hH]
        have : ¬(j = k ∧ a = "interval") ∧ ¬(j = k ∧ a = "dayOfWeek") ∧ ¬(j = k ∧ a = "suffix") := ⟨fun x => h ⟨x.1, by simp [x.2]⟩, fun x => h ⟨x.1, by simp [x.2]⟩, fun x => h ⟨x.1, by simp [x.2]⟩⟩
        cases day <;> simp only [withDay, Heap.set, this, if_false]
      have i1 : H1 k "interval" = some (.int sec) := by rw [← hH]; cases day <;> simp [withDay, Heap.set]
      have i2 : H1 k "suffix" = some (.str (suffixOf n)) := by rw [← hH]; simp [Heap.set]
      have i3 : H1 k "dayOfWeek" = dayOr (s.heap k "dayOfWeek") day := by
        rw [← hH]; cases day with
        | some d => simp [withDay, dayOr, Heap.set]
        | none => simp only [withDay, dayOr, Heap.set]; simp only [String.reduceEq, and_false, if_false, s1, upHeap, Heap.set]; exact h0 k _ (by simp)
      obtain ⟨b1, b2, b3, b4, b5⟩ := gv H1 fun a ha => g1 k a (by simp at ha ⊢; rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp)
      have ra : ∀ s2 : St, s2.heap k "when" = some (.str W) → s2.heap k "interval" = some (.int (sec * intervalO.getD 1)) → s2.heap k "utc" = some (.bool (utcO.getD false)) → s2.heap k "atTime" = some (at_.getD .none) → s2.heap k "dayOfWeek" = H1 k "dayOfWeek" →
          rollArgs (.obj k) s2 = (.ok [.str W, .int (sec * intervalO.getD 1), .bool (utcO.getD false), at_.getD .none, (day.map fun d => V.int d).getD ((s.heap k "dayOfWeek").getD .none)], s2) := by
        intro s2 a1 a2 a3 a4 a5
        have dw' : (H1 k "dayOfWeek").getD .none = (day.map fun d => V.int d).getD ((s.heap k "dayOfWeek").getD .none) := by rw [i3]; exact dayOr_get _ _
        unfold rollArgs; vrun [a1, a2, a3, a4, a5, dw']
      let H2 := (H1.set k "extMatch" (.clo "pattern" [.str (patternOf n)])).set k "interval" (.int (sec * intervalO.getD 1))
      have r2 := ra { s1 with heap := H2 } (by simp [H2, Heap.set, b1]) (by simp [H2, Heap.set]) (by simp [H2, Heap.set, b3]) (by simp [H2, Heap.set, b4]) (by simp [H2, Heap.set])
      let t := (w.mtime (w.base file)).getD w.now
      have run_ : (do
          (Winit w).setattr "extMatch" (.obj k) (← (Winit w).call "re.compile(_, _)" [.str (patternOf n), (Winit w).glob "re.ASCII"])
          (Winit w).setattr "interval" (.obj k) (← (Winit w).call "_ * _" [← (Winit w).attr "interval" (.obj k), .int (intervalO.getD 1)])
          let filename ← (Winit w).attr "baseFilename" (.obj k)
          let t ← if (← asks (Winit w) "os.path.exists(_)" [filename]) = true then (Winit w).attr "st_mtime" (← (Winit w).call "os.stat(_)" [filename]) else (Winit w).call "time.time()" []
          (Winit w).setattr "rolloverAt" (.obj k) (← (Winit w).call "_.computeRollover(_)" [.obj k, ← (Winit w).call "int(_)" [t]]) : Mv Unit) { s1 with heap := H1 } =
          (.ok (), { s1 with heap := H2.set k "rolloverAt" (.int (w.roll [.str W, .int (sec * intervalO.getD 1), .bool (utcO.getD false), at_.getD .none, (day.map fun d => V.int d).getD ((s.heap k "dayOfWeek").getD .none)] (t.1.tdiv t.2))) }) := by
        cases hm : w.mtime (w.base file) with
        | none => vrun [i1, b5, hm, Option.isSome_none, flo]; rw [r2]; simp only [t, hm]; rfl
        | some x => vrun [i1, b5, hm, Option.isSome_some, flo]; rw [r2]; simp only [t, hm]; rfl
      rw [run_]
      refine ⟨rfl, gv _ fun a ha => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [← g1 k a (by simp at ha ⊢; rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp)]
        simp at ha; rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp [H2, Heap.set]
      · simp [H2, Heap.set]
      · simp [H2, Heap.set, i2]
      · simp [H2, Heap.set]
      · rintro d rfl; simp [H2, Heap.set, i3, dayOr]
      · rintro rfl; simp [H2, Heap.set, i3, dayOr]
      · simp [Heap.set, t]
      · intro j a h1 h2
        have h2 : ∀ x ∈ ["baseFilename", "when", "backupCount", "utc", "atTime", "interval", "suffix", "extMatch", "dayOfWeek", "rolloverAt"], ¬(j = k ∧ a = x) := by rintro x hx ⟨rfl, rfl⟩; exact h2 ⟨rfl, hx⟩
        have g := g1 j a (by rintro ⟨rfl, hx⟩; simp at hx; rcases hx with rfl | rfl | rfl <;> exact h2 _ (by simp) ⟨rfl, rfl⟩)
        have q := fun x hx => h2 x hx
        simp only [H2, Heap.set, h2 "rolloverAt" (by simp), h2 "interval" (by simp), h2 "extMatch" (by simp), if_false]
        rw [g]; simp only [s1, upHeap, Heap.set, h2 "baseFilename" (by simp), h2 "when" (by simp), h2 "backupCount" (by simp), h2 "utc" (by simp), h2 "atTime" (by simp), if_false]
        exact h0 j a h1
    · intro hn
      obtain ⟨s', e, q⟩ := w2 hn
      rw [bind_run, e]
      exact ⟨gv _ fun a ha => q k a (by simp at ha; rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp), rfl⟩
end PyLean.TextLibs.Rt

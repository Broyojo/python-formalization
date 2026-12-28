import PyLean.CoreLibs.ValMod.Dates

/-! `time2isoz`, `time2netscape` and `offset_from_tz_string` of Lib/http/cookiejar.py on actual values -/

namespace PyLean.CoreLibs.ValMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.NetMod
open PyLean.CoreLibs.Cli (raise cs bind_run pure_run raise_run)
open PyLean.Datetime (ymd2ord ord2ymd ValidDate MAXORDINAL)

variable {U : Type}

/-- The clock: `now` is the number of seconds that `datetime.datetime.now` sees. -/
def nowT (now : Int) (n : String) (a : List V) : Option (M U V V) := match n, a with
  | "datetime.datetime.now(tz=_)", [.name "datetime.UTC"] => some (fromStamp now)
  | _, _ => none
table nowT
abbrev Wn (now : Int) : World U V := vW (also (nowT now) (also dateT txt)) cmps dateG

/-- The date and the time of day that lie `t` seconds after the start of 1970: `y`-`m`-`d` is a date of the calendar, `t` is its day number times 86400 and the seconds of the day. -/
structure Moment (t : Int) (y m d h mi s : Nat) : Prop where
  date : ValidDate y m d
  hour : h < 24
  min : mi < 60
  sec : s < 60
  is : t = (ymd2ord y m d - ymd2ord 1970 1 1) * 86400 + h * 3600 + mi * 60 + s
/-- The seconds that a datetime can say: the years 1 to 9999 -/
def InYears (t : Int) : Prop := 1 ≤ t / 86400 + ymd2ord 1970 1 1 ∧ t / 86400 + ymd2ord 1970 1 1 ≤ MAXORDINAL
def isoText (y m d h mi s : Nat) : T := pad 4 y ++ [45] ++ pad 2 m ++ [45] ++ pad 2 d ++ [32] ++ pad 2 h ++ [58] ++ pad 2 mi ++ [58] ++ pad 2 s ++ [90]
/-- `Wdy, DD-Mon-YYYY HH:MM:SS GMT`; 1 January 1970 was a Thursday. -/
def netText (t : Int) (y m d h mi s : Nat) : T :=
  dayNames.getD ((t / 86400 + 3) % 7).toNat [] ++ [44, 32] ++ pad 2 d ++ [45] ++ monthNames.getD (m - 1) [] ++ [45] ++ pad 4 y ++ [32] ++ pad 2 h ++ [58] ++ pad 2 mi ++ [58] ++ pad 2 s ++ cs " GMT"

theorem epoch_is : ymd2ord 1970 1 1 = 719163 := by decide
theorem epochOrd_is : CalStat.epochOrd = 719163 := by decide
/-- The moment of `t`, as `fromtimestamp` finds it -/
theorem moment_of {t : Int} (ht : InYears t) : ∃ y m d h mi s : Nat, Moment t y m d h mi s ∧
    fromStamp (U := U) t = pure (.obj "datetime" [("year", .int y), ("month", .int m), ("day", .int d), ("hour", .int h), ("minute", .int mi), ("second", .int s), ("ordinal", .int (t / 86400 + 719163))]) := by
  unfold InYears at ht; rw [epoch_is] at ht
  obtain ⟨hv, ho, _⟩ := Datetime.ord2ymd_valid _ ht.1 ht.2
  have hv' := hv
  unfold ValidDate Datetime.MINYEAR at hv'
  generalize hp : ord2ymd (t / 86400 + 719163) = p at *
  refine ⟨p.1.toNat, p.2.1.toNat, p.2.2.toNat, (t % 86400 / 3600).toNat, (t % 3600 / 60).toNat, (t % 60).toNat, ⟨?_, by omega, by omega, by omega, ?_⟩, ?_⟩
  · rw [show ((p.1.toNat : Nat) : Int) = p.1 by omega, show ((p.2.1.toNat : Nat) : Int) = p.2.1 by omega, show ((p.2.2.toNat : Nat) : Int) = p.2.2 by omega]; exact hv
  · rw [show ((p.1.toNat : Nat) : Int) = p.1 by omega, show ((p.2.1.toNat : Nat) : Int) = p.2.1 by omega, show ((p.2.2.toNat : Nat) : Int) = p.2.2 by omega, ho, epoch_is]; omega
  · unfold fromStamp
    simp only [epochOrd_is, hp]
    rw [ite_eq_left ht, show ((p.1.toNat : Nat) : Int) = p.1 by omega, show ((p.2.1.toNat : Nat) : Int) = p.2.1 by omega, show ((p.2.2.toNat : Nat) : Int) = p.2.2 by omega,
      show (((t % 86400 / 3600).toNat : Nat) : Int) = t % 86400 / 3600 by omega, show (((t % 3600 / 60).toNat : Nat) : Int) = t % 3600 / 60 by omega, show (((t % 60).toNat : Nat) : Int) = t % 60 by omega]

/-- What an argument says: an int, a float of integer value, or none for now -/
def stampOf (now : Int) : V → Option Int | .none => some now | .int t => some t | .flt t => some t | _ => none

theorem time2isoz_v (now : Int) (st : U) (v : V) (t : Int) (hv : stampOf now v = some t) (ht : InYears t) :
    ∃ y m d h mi s, Moment t y m d h mi s ∧ time2isoz (Wn now) (some v) st = (.ok (.str (isoText y m d h mi s)), st) := by
  obtain ⟨y, m, d, h, mi, s, hm, hf⟩ := moment_of (U := U) ht
  refine ⟨y, m, d, h, mi, s, hm, ?_⟩
  unfold time2isoz
  cases v <;> simp only [stampOf, Option.some.injEq, reduceCtorEq] at hv <;> subst hv <;>
  · run [dateG, hf]
    simp [isoText]
theorem names_item (l : List T) (i : Nat) (h : i < l.length) (st : U) : itemV (.lst (l.map .str)) (i : Int) st = (.ok (.str (l.getD i [])), st) := by
  simp only [itemV]
  rw [ite_eq_left (by omega)]
  simp [h, List.getD, pure_run]
theorem time2netscape_v (now : Int) (st : U) (v : V) (t : Int) (hv : stampOf now v = some t) (ht : InYears t) :
    ∃ y m d h mi s, Moment t y m d h mi s ∧ time2netscape (Wn now) (some v) st = (.ok (.str (netText t y m d h mi s)), st) := by
  obtain ⟨y, m, d, h, mi, s, hm, hf⟩ := moment_of (U := U) ht
  refine ⟨y, m, d, h, mi, s, hm, ?_⟩
  have h1 : (t / 86400 + 719163 + 6) % 7 = (((t / 86400 + 3) % 7).toNat : Nat) := by omega
  have h2 : (m : Int) - 1 = ((m - 1 : Nat) : Int) := by have := hm.date.2.2.1; omega
  have h3 : m - 1 < monthNames.length := by have := hm.date.2.2.2.1; show _ < 12; omega
  have h4 : ((t / 86400 + 3) % 7).toNat < dayNames.length := by show _ < 7; omega
  have key : ∀ v : V, (v = .none ∧ t = now) ∨ v = .int t ∨ v = .flt t → time2netscape (Wn now) (some v) st = (.ok (.str (netText t y m d h mi s)), st) := by
    intro v hv
    unfold netText
    generalize ((t / 86400 + 3) % 7).toNat = w at *
    generalize m - 1 = k at *
    have e1 : dayNames[w]? = some (dayNames.getD w []) := by simp [h4, List.getD]
    have e2 : monthNames[k]? = some (monthNames.getD k []) := by simp [h3, List.getD]
    unfold time2netscape
    rcases hv with ⟨rfl, rfl⟩ | rfl | rfl <;>
    · run [dateG, hf, h1, h2]
      simp only [Int.natCast_nonneg, ite_true, Int.toNat_natCast, List.getElem?_map, e1, e2, Option.map_some]
      run []
      simp [cs]
  apply key
  cases v <;> simp only [stampOf, Option.some.injEq, reduceCtorEq] at hv <;> subst hv <;> simp

/-! ### offset_from_tz_string -/

/-- The groups of TIMEZONE_RE = `^([-+])?(\d\d?):?(\d\d)?$`, re.ASCII: the sign, the hours, the minutes. `$` lets one line feed follow. -/
def tzRest : T → Option (T × Option T)
  | [a] => if digit a then some ([a], none) else none
  | [a, b] => if digit a then (if digit b then some ([a, b], none) else if b = 58 then some ([a], none) else none) else none
  | [a, b, c] => if digit a ∧ digit b then (if digit c then some ([a], some [b, c]) else if c = 58 then some ([a, b], none) else none) else none
  | [a, b, c, d] => if digit a ∧ digit c ∧ digit d then (if digit b then some ([a, b], some [c, d]) else if b = 58 then some ([a], some [c, d]) else none) else none
  | [a, b, c, d, e] => if digit a ∧ digit b ∧ c = 58 ∧ digit d ∧ digit e then some ([a, b], some [d, e]) else none
  | _ => none
def tzGroups (t : T) : Option (Option Nat × T × Option T) :=
  let u := if t.getLast? = some 10 then t.dropLast else t
  match u with
  | c :: r => if c = 43 ∨ c = 45 then (tzRest r).map fun p => (some c, p) else (tzRest u).map fun p => (none, p)
  | [] => none
def optV : Option T → V | some t => .str t | none => .none
def tzT (n : String) (a : List V) : Option (M U V V) := match n, a with
  | "TIMEZONE_RE.search(_)", [.str t] => some (pure (match tzGroups t with | some (s, h, m) => .mat t 0 t.length [optV (s.map fun c => [c]), .str h, optV m] | none => .none))
  | "_.group(_)", [.mat _ _ _ [a, b, c], .int 1] => some (pure a)
  | "_.group(_)", [.mat _ _ _ [a, b, c], .int 2] => some (pure b)
  | "_.group(_)", [.mat _ _ _ [a, b, c], .int 3] => some (pure c)
  | "int(_)", [.int n] => some (pure (.int n))
  | "int(_)", [.str t] => some (match HttpMod.intOfStr t with | some n => pure (.int n) | none => raise (.exc "ValueError" [.none, .none]))
  | _, _ => none
table tzT
def zones : List T := [cs "GMT", cs "UTC", cs "UT", cs "Z"]
/-- `tz in UTC_ZONES`, a dict of four names -/
def tzC (n : String) (a : List V) : Option Bool := match n, a with
  | "_ in _", [.str t, .name "UTC_ZONES"] => some (zones.contains t)
  | _, _ => none
table tzC
abbrev Wz : World U V := vW (also tzT txt) (alsoT tzC cmps)

def Offset.Sign (g : T) (n : Int) : Prop := (g = [] ∧ n = 1) ∨ (g = [43] ∧ n = 1) ∨ (g = [45] ∧ n = -1)
def Offset.Hours (h : T) : Prop := (h.length = 1 ∨ h.length = 2) ∧ ∀ x ∈ h, digit x = true
/-- The texts that say an offset, and the seconds: a sign or none, one or two digits of hours, perhaps a colon, perhaps two digits of minutes, perhaps a line feed -/
inductive Offset : T → Int → Prop
  | zone {t} : t ∈ zones → Offset t 0
  | hours {g n h k e} : Offset.Sign g n → Offset.Hours h → (k = [] ∨ k = [58]) → (e = [] ∨ e = [10]) → Offset (g ++ h ++ k ++ e) (n * (numOf h * 3600))
  | minutes {g n h k a b e} : Offset.Sign g n → Offset.Hours h → (k = [] ∨ k = [58]) → digit a = true → digit b = true → (e = [] ∨ e = [10]) →
      Offset (g ++ h ++ k ++ [a, b] ++ e) (n * (numOf h * 3600 + numOf [a, b] * 60))

theorem digit_iff {a : Nat} : digit a = true ↔ 48 ≤ a ∧ a ≤ 57 := by simp [digit]
theorem digit_ne {a : Nat} (h : digit a = true) : a ≠ 10 ∧ a ≠ 43 ∧ a ≠ 45 ∧ a ≠ 58 := by rw [digit_iff] at h; omega
theorem rest_iff (r h : T) (m : Option T) : tzRest r = some (h, m) ↔ Offset.Hours h ∧ ∃ k, (k = [] ∨ k = [58]) ∧
    ((m = none ∧ r = h ++ k) ∨ ∃ a b, m = some [a, b] ∧ digit a = true ∧ digit b = true ∧ r = h ++ k ++ [a, b]) := by
  have h58 : digit 58 = false := by decide
  constructor
  · intro e
    unfold tzRest at e
    split at e <;> (try split at e) <;> (try split at e) <;> (try split at e) <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at e <;> obtain ⟨rfl, rfl⟩ := e
    · exact ⟨⟨by simp, by simpa⟩, [], by simp, by simp⟩
    · exact ⟨⟨by simp, by simp_all⟩, [], by simp, by simp⟩
    · exact ⟨⟨by simp, by simp_all⟩, [58], by simp, by simp_all⟩
    · exact ⟨⟨by simp, by simp_all⟩, [], by simp, .inr ⟨_, _, rfl, by simp_all, by simp_all, rfl⟩⟩
    · exact ⟨⟨by simp, by simp_all⟩, [58], by simp, by simp_all⟩
    · exact ⟨⟨by simp, by simp_all⟩, [], by simp, .inr ⟨_, _, rfl, by simp_all, by simp_all, rfl⟩⟩
    · exact ⟨⟨by simp, by simp_all⟩, [58], by simp, .inr ⟨_, _, rfl, by simp_all, by simp_all, by simp_all⟩⟩
    · exact ⟨⟨by simp, by simp_all⟩, [58], by simp, .inr ⟨_, _, rfl, by simp_all, by simp_all, by simp_all⟩⟩
  · rintro ⟨⟨hl, hd⟩, k, hk, hm⟩
    have hh : (∃ x, h = [x]) ∨ ∃ x y, h = [x, y] := by
      match h, hl with
      | [x], _ => exact .inl ⟨x, rfl⟩
      | [x, y], _ => exact .inr ⟨x, y, rfl⟩
      | [], hl => simp at hl
      | _ :: _ :: _ :: _, hl => simp at hl
    rcases hh with ⟨x, rfl⟩ | ⟨x, y, rfl⟩ <;> rcases hk with rfl | rfl <;> rcases hm with ⟨rfl, rfl⟩ | ⟨a, b, rfl, ha, hb, rfl⟩ <;> simp_all [tzRest]
def offV (t : T) : Option Int := if t ∈ zones then some 0 else (tzGroups t).map fun p => (if p.1 = some 45 then -1 else 1) * ((numOf p.2.1 : Int) * 3600 + (match p.2.2 with | some m => (numOf m : Int) * 60 | none => 0))
theorem tail_nl (t : T) : ∃ e, (e = [] ∨ e = [10]) ∧ t = (if t.getLast? = some 10 then t.dropLast else t) ++ e := by
  by_cases h : t.getLast? = some 10
  · refine ⟨[10], .inr rfl, ?_⟩
    rw [ite_eq_left h]
    obtain ⟨l, rfl⟩ := List.getLast?_eq_some_iff.1 h; simp
  · exact ⟨[], .inl rfl, by rw [ite_eq_right h]; simp⟩
theorem groups_sound {t : T} {s : Option Nat} {h : T} {m : Option T} (e : tzGroups t = some (s, h, m)) :
    ∃ g r nl, (nl = [] ∨ nl = [10]) ∧ t = g ++ r ++ nl ∧ tzRest r = some (h, m) ∧ ((g = [] ∧ s = none) ∨ (g = [43] ∧ s = some 43) ∨ (g = [45] ∧ s = some 45)) := by
  obtain ⟨nl, h1, h2⟩ := tail_nl t
  unfold tzGroups at e
  generalize hu : (if t.getLast? = some 10 then t.dropLast else t) = u at *
  dsimp only at e
  cases u with
  | nil => cases e
  | cons c r =>
    dsimp only at e
    split at e
    · rename_i hc
      cases h3 : tzRest r with
      | none => rw [h3] at e; cases e
      | some p =>
        rw [h3] at e; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        exact ⟨[c], r, nl, h1, by rw [h2]; simp, h3, by rcases hc with rfl | rfl <;> simp⟩
    · cases h3 : tzRest (c :: r) with
      | none => rw [h3] at e; cases e
      | some p =>
        rw [h3] at e; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        exact ⟨[], c :: r, nl, h1, by rw [h2]; simp, h3, by simp⟩
theorem groups_complete {g r h nl : T} {m : Option T} {s : Option Nat} (h1 : nl = [] ∨ nl = [10]) (h2 : tzRest r = some (h, m))
    (h3 : (g = [] ∧ s = none) ∨ (g = [43] ∧ s = some 43) ∨ (g = [45] ∧ s = some 45)) : tzGroups (g ++ r ++ nl) = some (s, h, m) := by
  obtain ⟨⟨hl, hd⟩, k, hk, hm⟩ := (rest_iff r h m).1 h2
  have hr : ∃ c r', r = c :: r' ∧ digit c = true := by
    cases h with
    | nil => simp at hl
    | cons c h' => refine ⟨c, ?_⟩; rcases hm with ⟨_, e⟩ | ⟨a, b, _, _, _, e⟩ <;> exact ⟨_, by rw [e]; rfl, hd c (by simp)⟩
  have hlast : (g ++ r).getLast? ≠ some 10 := by
    have : ∀ x, r.getLast? = some x → x ≠ 10 := by
      intro x hx
      have : digit x = true ∨ x = 58 := by
        have hx := List.mem_of_getLast? hx
        rcases hm with ⟨_, e⟩ | ⟨a, b, _, ha, hb, e⟩ <;> rw [e] at hx <;> rcases hk with rfl | rfl <;> simp at hx
        · exact .inl (hd x hx)
        · rcases hx with hx | rfl
          · exact .inl (hd x hx)
          · exact .inr rfl
        · rcases hx with hx | rfl | rfl
          · exact .inl (hd x hx)
          · exact .inl ha
          · exact .inl hb
        · rcases hx with hx | rfl | rfl | rfl
          · exact .inl (hd x hx)
          · exact .inr rfl
          · exact .inl ha
          · exact .inl hb
      rcases this with h | h
      · exact (digit_ne h).1
      · omega
    obtain ⟨c, r', rfl, _⟩ := hr
    rw [List.getLast?_append]
    cases h : (c :: r').getLast? with
    | none => simp at h
    | some x => simp only [Option.some_or, ne_eq, Option.some.injEq]; exact this x h
  have hu : (if (g ++ r ++ nl).getLast? = some 10 then (g ++ r ++ nl).dropLast else g ++ r ++ nl) = g ++ r := by
    rcases h1 with rfl | rfl
    · rw [List.append_nil, ite_eq_right hlast]
    · rw [ite_eq_left (by simp)]; simp [List.dropLast_append_of_ne_nil]
  unfold tzGroups; rw [hu]
  obtain ⟨c, r', rfl, hc⟩ := hr
  have hc := digit_ne hc
  rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [h2, hc]
theorem offV_iff (t : T) (n : Int) : Offset t n ↔ offV t = some n := by
  have nz : ∀ {g r h : T} {m : Option T} {nl : T}, tzRest r = some (h, m) → g ++ r ++ nl ∉ zones := by
    intro g r h m nl h2 hz
    obtain ⟨⟨hl, hd⟩, k, hk, hm⟩ := (rest_iff r h m).1 h2
    have : ∃ c ∈ g ++ r ++ nl, digit c = true := by
      cases h with
      | nil => simp at hl
      | cons c h' => refine ⟨c, ?_, hd c (by simp)⟩; rcases hm with ⟨_, e⟩ | ⟨a, b, _, _, _, e⟩ <;> rw [e] <;> simp
    exact absurd this ((by decide : ∀ t ∈ zones, ¬∃ c ∈ t, digit c = true) _ hz)
  constructor
  · intro h
    cases h with
    | zone h => unfold offV; rw [ite_eq_left h]
    | @hours g n h k e h1 h2 h3 h4 =>
      have hr := (rest_iff (h ++ k) h none).2 ⟨h2, k, h3, .inl ⟨rfl, rfl⟩⟩
      unfold offV
      rw [show g ++ h ++ k ++ e = g ++ (h ++ k) ++ e by simp, ite_eq_right (nz hr)]
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [groups_complete (s := none) h4 hr (by simp)]; simp
      · rw [groups_complete (s := some 43) h4 hr (by simp)]; simp
      · rw [groups_complete (s := some 45) h4 hr (by simp)]; simp
    | @minutes g n h k a b e h1 h2 h3 ha hb h4 =>
      have hr := (rest_iff (h ++ k ++ [a, b]) h (some [a, b])).2 ⟨h2, k, h3, .inr ⟨a, b, rfl, ha, hb, rfl⟩⟩
      unfold offV
      rw [show g ++ h ++ k ++ [a, b] ++ e = g ++ (h ++ k ++ [a, b]) ++ e by simp, ite_eq_right (nz hr)]
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [groups_complete (s := none) h4 hr (by simp)]; simp
      · rw [groups_complete (s := some 43) h4 hr (by simp)]; simp
      · rw [groups_complete (s := some 45) h4 hr (by simp)]; simp
  · intro h
    unfold offV at h
    split at h
    · cases h; exact .zone (by assumption)
    · cases hg : tzGroups t with
      | none => rw [hg] at h; cases h
      | some p =>
        obtain ⟨s, hh, m⟩ := p
        rw [hg] at h
        obtain ⟨g, r, nl, h1, rfl, h2, h3⟩ := groups_sound hg
        obtain ⟨h4, k, hk, hm⟩ := (rest_iff r hh m).1 h2
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        have hs : Offset.Sign g (if s = some 45 then -1 else 1) := by
          rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Offset.Sign]
        rcases hm with ⟨rfl, rfl⟩ | ⟨a, b, rfl, ha, hb, rfl⟩
        · have := Offset.hours hs h4 hk h1
          simpa using this
        · have := Offset.minutes hs h4 hk ha hb h1
          simpa using this

/-! ### int() of decimal digits -/

theorem digits_num (t : T) (h : ∀ x ∈ t, digit x = true) (last : Bool) (n : Nat) (hl : last = true ∨ t ≠ []) :
    HttpMod.digits 10 last n t = some (t.foldl (fun a c => a * 10 + (c - 48)) n) := by
  induction t generalizing last n with
  | nil => rcases hl with rfl | hl
           · rfl
           · exact absurd rfl hl
  | cons c t ih =>
    have hc := digit_iff.1 (h c (by simp))
    have hv : HttpMod.digitVal c = c - 48 := by unfold HttpMod.digitVal; rw [ite_eq_left hc]
    unfold HttpMod.digits
    rw [ite_eq_right (by omega), hv, ite_eq_left (by omega), ih (fun x hx => h x (by simp [hx])) true _ (.inl rfl)]
    rfl
theorem dropWhile_none {p : Nat → Bool} (t : T) (h : ∀ x ∈ t, p x = false) : t.dropWhile p = t := by
  cases t with
  | nil => rfl
  | cons c t => rw [List.dropWhile_cons, ite_eq_right (by simp [h c (by simp)])]
/-- `int(t)` for one to 4300 decimal digits of ASCII is the number that they say. -/
theorem int_digits (t : T) (h : ∀ x ∈ t, digit x = true) (h0 : t ≠ []) (hl : t.length ≤ 4300) : HttpMod.intOfStr t = some ((numOf t : Nat) : Int) := by
  have h1 : t.all (· < 128) = true := by rw [List.all_eq_true]; intro x hx; have := digit_iff.1 (h x hx); simp; omega
  have h2 : HttpMod.stripBy HttpMod.asciiWs t = t := by
    have hw : ∀ x ∈ t, HttpMod.asciiWs x = false := by intro x hx; have := digit_iff.1 (h x hx); simp [HttpMod.asciiWs]; omega
    unfold HttpMod.stripBy
    rw [dropWhile_none t hw, dropWhile_none t.reverse (by simpa using hw), List.reverse_reverse]
  have h3 : HttpMod.signOf t = (false, t) := by
    cases t with
    | nil => rfl
    | cons c t =>
      have := digit_ne (h c (by simp))
      unfold HttpMod.signOf; split
      · simp_all
      · simp_all
      · rfl
  have h4 : HttpMod.noPrefix 10 t = t := by unfold HttpMod.noPrefix; split <;> simp
  have h5 : t.filter (· ≠ 95) = t := by rw [List.filter_eq_self]; intro x hx; have := digit_iff.1 (h x hx); simp; omega
  unfold HttpMod.intOfStr HttpMod.intOf
  rw [ite_eq_left h1]
  simp only [h2, h3, h4]
  rw [ite_eq_right (by rw [h5]; omega), digits_num t h false 0 (.inr h0)]
  rfl

def optI : Option Int → V | some n => .int n | none => .none
theorem offset_run (st : U) (t : T) : offsetFromTz Wz (.str t) st = (.ok (optI (offV t)), st) := by
  unfold offsetFromTz offV
  run []
  by_cases hz : t ∈ zones
  · simp [hz, optI]
  · have hz' : zones.contains t = false := by simp [hz]
    simp only [hz', hz, ite_false, Bool.false_eq_true]
    cases hg : tzGroups t with
    | none => run [optI, Option.map_none]
    | some p =>
      obtain ⟨s, h, m⟩ := p
      obtain ⟨g, r, nl, _, _, h2, h3⟩ := groups_sound hg
      obtain ⟨⟨hl, hd⟩, k, hk, hm⟩ := (rest_iff r h m).1 h2
      have e1 := int_digits h hd (by rintro rfl; simp at hl) (by omega)
      rcases hm with ⟨rfl, _⟩ | ⟨a, b, rfl, ha, hb, _⟩
      · rcases h3 with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> run [optV, Option.map_none, Option.map_some, e1, optI] <;> simp [optI, cs, pure_run, Int.mul_comm] <;> omega
      · have e2 := int_digits [a, b] (by simp [ha, hb]) (by simp) (by simp)
        rcases h3 with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> run [optV, Option.map_none, Option.map_some, e1, e2, optI] <;> simp [optI, cs, pure_run, Int.mul_comm] <;> rfl
end PyLean.CoreLibs.ValMod

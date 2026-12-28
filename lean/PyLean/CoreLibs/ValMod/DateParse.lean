import PyLean.CoreLibs.ValMod.Stamps

/-! `_str2time`, `http2time` and `iso2time` of Lib/http/cookiejar.py on actual texts -/

namespace PyLean.CoreLibs.ValMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.NetMod
open PyLean.CoreLibs.Cli (raise cs bind_run pure_run raise_run)
open PyLean.Datetime (ymd2ord ValidDate)

variable {U : Type}

/-! ### The regular expressions, all with re.ASCII -/

def wsp (c : Nat) : Bool := (decide (9 ≤ c) && decide (c ≤ 13)) || c == 32
def letter (c : Nat) : Bool := (decide (65 ≤ c) && decide (c ≤ 90)) || (decide (97 ≤ c) && decide (c ≤ 122))
def wordc (c : Nat) : Bool := digit c || letter c || c == 95
def small (c : Nat) : Bool := decide (97 ≤ c) && decide (c ≤ 122)
/-- WEEKDAY_RE.sub("", t, 1): a name of a day in front, in any case, goes with the letters after it, one comma and the white space. -/
def noDay (t : T) : T :=
  if (dayNames.map lower).contains ((t.take 3).map fun c => if 65 ≤ c ∧ c ≤ 90 then c + 32 else c) then
    let r := (t.drop 3).dropWhile letter
    (match r with | 44 :: r => r | r => r).dropWhile wsp
  else t
/-- STRICT_DATE_RE: the six groups -/
def strictGroups (t : T) : Option (List T) := match (if t.getLast? = some 10 then t.dropLast else t) with
  | [w1, w2, w3, p1, p2, d1, d2, p3, m1, m2, m3, p4, y1, y2, y3, y4, p5, h1, h2, p6, i1, i2, p7, s1, s2, p8, g1, g2, g3] =>
    if (cs "SMTWF").contains w1 ∧ small w2 ∧ small w3 ∧ [p1, p2, p3, p4, p5, p6, p7, p8, g1, g2, g3] = cs ",    ::" ++ cs " GMT" ∧ (cs "JFMASOND").contains m1 ∧ small m2 ∧ small m3 ∧
      [d1, d2, y1, y2, y3, y4, h1, h2, i1, i2, s1, s2].all digit then some [[d1, d2], [m1, m2, m3], [y1, y2, y3, y4], [h1, h2], [i1, i2], [s1, s2]] else none
  | _ => none
/-- `(?:\s+|[-\/])`, and `(?:\s+|:)` for `c = d = 58` -/
def sepOf (c d : Nat) (t : T) : Option T := match t with
  | x :: r => if wsp x then some (r.dropWhile wsp) else if x = c ∨ x = d then some r else none
  | [] => none
/-- `\d\d?:\d\d(?::\d\d)?` -/
def clockOf (t : T) : Option ((T × T × Option T) × T) :=
  let more (h : T) (r : T) : Option ((T × T × Option T) × T) := match r with
    | 58 :: a :: b :: r => if digit a ∧ digit b then (match r with
        | 58 :: c :: d :: r' => if digit c ∧ digit d then some ((h, [a, b], some [c, d]), r') else some ((h, [a, b], none), r)
        | r => some ((h, [a, b], none), r)) else none
    | _ => none
  match t with
  | a :: b :: r => if digit a then (if digit b then more [a, b] r else more [a] (b :: r)) else none
  | _ => none
/-- `\s*` `(?:([-+]?\d{2,4}|(?![APap][Mm]\b)[A-Za-z]+)\s*)?` `(?:\(\w+\)\s*)?$`: the group -/
def zoneOf (t : T) : Option (Option T) :=
  let t := t.dropWhile wsp
  let fin (z : Option T) (r : T) : Option (Option T) := match r.dropWhile wsp with
    | [] => some z
    | c :: r => if c = 40 ∧ r.takeWhile wordc ≠ [] then (match r.dropWhile wordc with | 41 :: r => if r.dropWhile wsp = [] then some z else none | _ => none) else none
  match t with
  | [] => some none
  | c :: r =>
    if letter c then
      let w := (c :: r).takeWhile letter
      if [cs "am", cs "pm"].contains (lower w) then none else fin (some w) ((c :: r).dropWhile letter)
    else
      let g := if c = 43 ∨ c = 45 then [c] else []
      let r' := if c = 43 ∨ c = 45 then r else c :: r
      let d := r'.takeWhile digit
      if 2 ≤ d.length ∧ d.length ≤ 4 then fin (some (g ++ d)) (r'.dropWhile digit) else if g = [] ∧ d = [] then fin none (c :: r) else none
structure Parts where
  day : T
  mon : T
  yr : T
  hr : Option T
  min : Option T
  sec : Option T
  tz : Option T
/-- LOOSE_HTTP_DATE_RE. A day, a month and a year take all the digits or letters that there are, since something else must follow; so nothing has to be tried twice. -/
def looseGroups (t : T) : Option Parts := do
  let d := t.takeWhile digit
  if d.length = 1 ∨ d.length = 2 then
    let r ← sepOf 45 47 (t.dropWhile digit)
    let m := r.takeWhile wordc
    if m = [] then none else
    let r ← sepOf 45 47 (r.dropWhile wordc)
    let y := r.takeWhile digit
    if y = [] then none else
    let r := r.dropWhile digit
    match (sepOf 58 58 r).bind clockOf with
    | some ((h, i, s), r) => (zoneOf r).map fun z => ⟨d, m, y, some h, some i, s, z⟩
    | none => (zoneOf r).map fun z => ⟨d, m, y, none, none, none, z⟩
  else none
/-- All ways to go on, the preferred one first -/
abbrev Ways (α : Type) := T → List (α × T)
def digs (n : Nat) : Ways T := fun t => if t.length ≥ n ∧ (t.take n).all digit then [(t.take n, t.drop n)] else []
def orW {α : Type} (a b : Ways α) : Ways α := fun t => a t ++ b t
def optW (p : Nat → Bool) : Ways Unit := fun t => match t with | c :: r => if p c then [((), r), ((), t)] else [((), t)] | [] => [((), t)]
def theW {α β : Type} (a : Ways α) (f : α → Ways β) : Ways β := fun t => (a t).flatMap fun p => f p.1 p.2
def nil {α : Type} (a : α) : Ways α := fun t => [(a, t)]
def isoSep : Ways Unit := fun t => match t with | c :: r => if wsp c then [((), r.dropWhile wsp)] else if c = 45 ∨ c = 58 ∨ c = 84 ∨ c = 116 then [((), r)] else [] | [] => []
/-- `\d\d(?:\.\d*)?` -/
def isoSec : Ways T := fun t => (digs 2 t).flatMap fun p => match p.2 with
  | 46 :: r => ((List.range ((r.takeWhile digit).length + 1)).reverse.map fun k => (p.1 ++ 46 :: r.take k, r.drop k)) ++ [p]
  | _ => [p]
def isoClock : Ways (Option T × Option T × Option T) := theW isoSep fun _ => theW (orW (digs 2) (digs 1)) fun h => theW (optW (· == 58)) fun _ => theW (digs 2) fun i =>
  orW (theW (optW (· == 58)) fun _ => theW isoSec fun s => nil (some h, some i, some s)) (nil (some h, some i, none))
/-- `[-+]?\d\d?:?(:?\d\d)?|Z|z`: the text -/
def isoZone : Ways (Option T) := fun t =>
  let num := theW (optW fun c => c == 43 || c == 45) fun _ => theW (orW (digs 2) (digs 1)) fun _ => theW (optW (· == 58)) fun _ => orW (theW (optW (· == 58)) fun _ => digs 2) (nil [])
  ((num t).map fun p => (some (t.take (t.length - p.2.length)), p.2)) ++ (match t with | c :: r => if c = 90 ∨ c = 122 then [(some [c], r)] else [] | [] => [])
/-- ISO_DATE_RE without its last group. `\s*` before a zone or the end takes all white space, as neither begins with one, but for the line feed that `$` accepts, which changes no group. -/
def isoGroups (t : T) : Option Parts :=
  let all := theW (digs 4) fun y => theW (optW fun c => c == 45 || c == 47) fun _ => theW (orW (digs 2) (digs 1)) fun m => theW (optW fun c => c == 45 || c == 47) fun _ => theW (orW (digs 2) (digs 1)) fun d =>
    theW (orW isoClock (nil (none, none, none))) fun c => theW (fun t => [((), t.dropWhile wsp)]) fun _ => theW (orW isoZone (nil none)) fun z => nil (⟨d, m, y, c.1, c.2.1, c.2.2, z⟩ : Parts)
  ((all t).find? fun p => (p.2.dropWhile wsp).isEmpty).map (·.1)

/-! ### The steps -/

section
variable (cy : Int)
def groupsV (t : T) (p : Option Parts) (iso : Bool) : V := match p with
  | none => .none
  | some p => .mat t 0 t.length (if iso then [.str p.yr, .str p.mon, .str p.day, optV p.hr, optV p.min, optV p.sec, optV p.tz, .none] else [.str p.day, .str p.mon, .str p.yr, optV p.hr, optV p.min, optV p.sec, optV p.tz])
def monthIdx (t : T) : Option Nat := (monthNames.map lower).idxOf? t
/-- The ValueError of `list.index` -/
def noMonth : V := bad "ValueError" "list.index(x): x not in list"
@[vrun] theorem noMonth_is : noMonth = .exc "ValueError" [.str (cs "list.index(x): x not in list")] := rfl
def parseT (n : String) (a : List V) : Option (M U V V) := match n, a with
  | "MONTHS_LOWER.index(_)", [.str t] => some (match monthIdx t with | some i => pure (.int i) | none => raise noMonth)
  | "time.time()", [] => some (pure (.name "now"))
  | "time.localtime(_)", [.name "now"] => some (pure (.tup [.int cy]))
  | "float(_)", [.str t] => some (match HttpMod.intOfStr t with | some n => pure (.flt n) | none => unmodelled)
  | "_timegm(_)", [t] => some (cjTimegm Wd t)
  | "offset_from_tz_string(_)", [t] => some (offsetFromTz Wz t)
  | "STRICT_DATE_RE.search(_)", [.str t] => some (pure (match strictGroups t with | some g => .mat t 0 t.length (g.map .str) | none => .none))
  | "WEEKDAY_RE.sub(_, _, _)", [.str [], .str t, .int 1] => some (pure (.str (noDay t)))
  | "LOOSE_HTTP_DATE_RE.search(_)", [.str t] => some (pure (groupsV t (looseGroups t) false))
  | "ISO_DATE_RE.search(_)", [.str t] => some (pure (groupsV t (isoGroups t) true))
  | "_.groups()", [.mat _ _ _ g] => some (pure (.tup g))
  | _, _ => none
table parseT
abbrev Wp0 : World U V := vW (also (parseT cy) (also tzT txt)) (alsoT tzC cmps) [("datetime.MAXYEAR", .int 9999)]
def parseFns (n : String) (a : List V) : Option (M U V V) := match n, a with
  | "_str2time(_, _, _, _, _, _, _)", [d, m, y, h, i, s, z] => some (str2time (Wp0 cy) (d, m, y, h, i, s, z))
  | _, _ => none
table parseFns
abbrev Wpt : World U V := vW (also (parseFns cy) (also (parseT cy) (also tzT txt))) (alsoT tzC cmps) [("datetime.MAXYEAR", .int 9999)]

/-! ### _str2time -/

/-- The month that a text names: the first three letters of its English name in any case, or a number from 1 to 12 -/
def monthOf (t : T) : Option Int := match monthIdx (lower t) with
  | some i => some (i + 1)
  | none => match HttpMod.intOfStr t with | some i => if 1 ≤ i ∧ i ≤ 12 then some i else none | none => none
/-- The year that a number below 1000 means in the year `cy` -/
def yearOf (y : Int) : Int := if y < 1000 then (let z := y + cy - cy.fmod 100; let m := cy.fmod 100 - y; if m > 50 then z + 100 else if m < -50 then z - 100 else z) else y
/-- A year of two digits is the one closest to now that ends with them. -/
theorem yearOf_near (y : Int) (h : 0 ≤ y) (h' : y < 100) (hc : 0 ≤ cy) : (yearOf cy y).fmod 100 = y ∧ -50 ≤ yearOf cy y - cy ∧ yearOf cy y - cy ≤ 50 := by
  unfold yearOf
  rw [ite_eq_left (by omega)]
  simp only [Int.fmod_eq_emod_of_nonneg _ (show (0 : Int) ≤ 100 by decide)]
  split
  · omega
  · split <;> omega
/-- The seconds of the date that the parts say, or none -/
def dateSecs (p : Parts) : Option Int :=
  let n (o : Option T) : Int := match o with | some t => numOf t | none => 0
  if (numOf p.yr : Int) > 9999 then none else
  match monthOf p.mon with
  | none => none
  | some m =>
    let y := yearOf cy (numOf p.yr)
    if InRanges y m (numOf p.day) (n p.hr) (n p.min) (n p.sec) then
      (offV (upper (p.tz.getD (cs "UTC")))).map fun o => secsOf y.toNat m.toNat (numOf p.day) (n p.hr) (n p.min) (n p.sec) - o
    else none
def zeroO (o : Option T) : V := match o with | some t => .str t | none => .int 0
def numO (o : Option T) : Int := match o with | some t => numOf t | none => 0
theorem cur_item (n : Int) : itemV (U := U) (.tup [.int n]) 0 = pure (.int n) := rfl
theorem zero_run (o : Option T) (s : U) [Decidable (isNoneV (optV o) = true)] : (if isNoneV (optV o) = true then ((.ok (.int 0), s) : Except V V × U) else (.ok (optV o), s)) = (.ok (zeroO o), s) := by cases o <;> simp [optV, isNoneV, zeroO]
theorem utc_run (o : Option T) (s : U) [Decidable (isNoneV (optV o) = true)] : (if isNoneV (optV o) = true then ((.ok (.str (cs "UTC")), s) : Except V V × U) else (.ok (optV o), s)) = (.ok (.str (o.getD (cs "UTC"))), s) := by cases o <;> simp [optV, isNoneV]
def Num (t : T) : Prop := t ≠ [] ∧ t.length ≤ 4300 ∧ ∀ x ∈ t, digit x = true
def NumO (t : Option T) : Prop := ∀ x, t = some x → Num x
set_option maxHeartbeats 1000000 in
theorem str2time_v (st : U) (p : Parts) (h1 : Num p.day) (h2 : Num p.yr) (h3 : NumO p.hr) (h4 : NumO p.min) (h5 : NumO p.sec) (hc : 0 ≤ cy ∧ cy ≤ 9000) :
    str2time (Wp0 cy) (.str p.day, .str p.mon, .str p.yr, optV p.hr, optV p.min, optV p.sec, optV p.tz) st = (.ok (optI (dateSecs cy p)), st) := by
  have num : ∀ {t}, Num t → HttpMod.intOfStr t = some ((numOf t : Nat) : Int) := fun h => int_digits _ h.2.2 h.1 h.2.1
  obtain ⟨d, m, y, h, i, s, z⟩ := p
  simp only at h1 h2 h3 h4 h5
  have hy : yearOf cy (numOf y) ≤ 9999 ∨ (numOf y : Int) > 9999 := by
    unfold yearOf; simp only [Int.fmod_eq_emod_of_nonneg _ (show (0 : Int) ≤ 100 by decide)]
    split
    · left; split
      · omega
      · split <;> omega
    · omega
  have key : ∀ (mm : Int) (h' i' s' : Int) , (numOf y : Int) ≤ 9999 →
      cjTimegm Wd (.tup [.int (yearOf cy (numOf y)), .int mm, .int (numOf d), .int h', .int i', .int s', optV z]) st = (.ok (if InRanges (yearOf cy (numOf y)) mm (numOf d) h' i' s' then .int (secsOf (yearOf cy (numOf y)).toNat mm.toNat (numOf d) h' i' s') else .none), st) :=
    fun mm h' i' s' hh => (timegm_v st _ _ _ _ _ _ [optV z] (by omega)).1
  have hi : ∀ o, NumO o → tzT (U := U) "int(_)" [zeroO o] = some (pure (.int (numO o))) := by
    intro o ho; cases o with
    | none => rfl
    | some t => simp only [zeroO, vrun, num (ho t rfl)]; rfl
  have fin : ∀ mm : Int, (numOf y : Int) ≤ 9999 → monthOf m = some mm → dateSecs cy ⟨d, m, y, h, i, s, z⟩ =
      if InRanges (yearOf cy (numOf y)) mm (numOf d) (numO h) (numO i) (numO s) then (offV (upper (z.getD (cs "UTC")))).map fun o => secsOf (yearOf cy (numOf y)).toNat mm.toNat (numOf d) (numO h) (numO i) (numO s) - o else none := by
    intro mm h9 hm
    unfold dateSecs; dsimp only; rw [ite_eq_right (by omega), hm]; rfl
  by_cases h9 : (numOf y : Int) > 9999
  · unfold str2time dateSecs
    run [num h2, h9, decide_true]
    simp [h9, optI]
  · have hz : (if isNoneV (optV z) = true then ((.ok (.str (cs "UTC")), st) : Res U V V) else (.ok (optV z), st)) = (.ok (.str (z.getD (cs "UTC"))), st) := by cases z <;> rfl
    have h50 : ∀ mm : Int, monthOf m = some mm → (monthIdx (lower m) = none → HttpMod.intOfStr m = some mm ∧ 1 ≤ mm ∧ mm ≤ 12) → (∀ k, monthIdx (lower m) = some k → mm = k + 1) →
        str2time (Wp0 cy) (.str d, .str m, .str y, optV h, optV i, optV s, optV z) st = (.ok (optI (dateSecs cy ⟨d, m, y, h, i, s, z⟩)), st) := by
      intro mm hmm hn hs
      rw [fin mm (by omega) hmm]
      have key := key mm (numO h) (numO i) (numO s) (by omega)
      have goal : ∀ (r : R U), r = (.ok (match (if InRanges (yearOf cy (numOf y)) mm (numOf d) (numO h) (numO i) (numO s) then V.int (secsOf (yearOf cy (numOf y)).toNat mm.toNat (numOf d) (numO h) (numO i) (numO s)) else V.none) with
          | .int t => (match offV (upper (z.getD (cs "UTC"))) with | some o => .int (t - o) | none => .none) | _ => .none), st) →
          r = (.ok (optI (if InRanges (yearOf cy (numOf y)) mm (numOf d) (numO h) (numO i) (numO s) then (offV (upper (z.getD (cs "UTC")))).map fun o => secsOf (yearOf cy (numOf y)).toNat mm.toNat (numOf d) (numO h) (numO i) (numO s) - o else none)), st) := by
        rintro r rfl
        by_cases q : InRanges (yearOf cy (numOf y)) mm (numOf d) (numO h) (numO i) (numO s)
        · simp only [ite_eq_left q]; cases offV (upper (z.getD (cs "UTC"))) <;> rfl
        · simp only [ite_eq_right q]; rfl
      apply goal
      have years : ∃ (a b c : Bool), decide ((numOf y : Int) < 1000) = a ∧ (a = true → decide (((cy.fmod 100 - (numOf y : Int)).natAbs : Int) > 50) = b) ∧ (a = true → b = true → decide (cy.fmod 100 - (numOf y : Int) > 0) = c) ∧
          yearOf cy (numOf y) = (match a, b, c with | true, true, true => (numOf y : Int) + cy - cy.fmod 100 + 100 | true, true, false => (numOf y : Int) + cy - cy.fmod 100 - 100 | true, false, _ => (numOf y : Int) + cy - cy.fmod 100 | false, _, _ => numOf y) := by
        refine ⟨_, _, _, rfl, fun _ => rfl, fun _ _ => rfl, ?_⟩
        unfold yearOf; dsimp only
        by_cases a : (numOf y : Int) < 1000
        · by_cases b : ((cy.fmod 100 - (numOf y : Int)).natAbs : Int) > 50
          · by_cases c : cy.fmod 100 - (numOf y : Int) > 0
            · simp only [a, b, c, decide_true, ite_true]; rw [ite_eq_left (by omega)]
            · simp only [a, b, c, decide_true, decide_false, ite_true]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
          · simp only [a, b, decide_true, decide_false, ite_true]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        · simp only [a, decide_false, ite_false]
      obtain ⟨a, b, c, ha, hb, hc', e⟩ := years
      generalize hY : yearOf cy (numOf y) = Y at *
      unfold str2time
      have hm : ∃ w : Option Nat, monthIdx (lower m) = w ∧ ((w = none ∧ HttpMod.intOfStr m = some mm ∧ decide (1 ≤ mm) = true ∧ decide (mm ≤ 12) = true) ∨ ∃ k, w = some k ∧ ((k : Int) + 1) = mm) := by
        cases hx : monthIdx (lower m) with
        | none => have := hn hx; exact ⟨_, rfl, .inl ⟨rfl, this.1, by simp [this], by simp [this]⟩⟩
        | some k => exact ⟨_, rfl, .inr ⟨k, rfl, (hs k hx).symm⟩⟩
      obtain ⟨w, hw, hm⟩ := hm
      have n1 := num h1
      have n2 := num h2
      have i1 := hi h h3
      have i2 := hi i h4
      have i3 := hi s h5
      clear hi num goal fin hn hs h1 h2 h3 h4 h5 hy hz
      rcases hm with ⟨rfl, hq, q1, q2⟩ | ⟨k, rfl, rfl⟩
      · cases a <;> (try cases b) <;> (try cases c) <;>
        · simp only [true_implies, Bool.false_eq_true, false_implies] at hb hc' e
          subst e
          split at key <;> rename_i q
          · cases ho : offV (upper (z.getD (cs "UTC"))) <;>
            · run [key, n2, h9, decide_false, hw, isExcV, beq_self_eq_true, Bool.true_or, ite_true, ↓cur_item, zero_run, utc_run, offset_run, ho, optI, i1, i2, i3, n1, ha, hb, hc', sumE, hq, q1, q2, (by decide : ¬(100 : Int) = 0), ite_eq_left q]
          · run [key, n2, h9, decide_false, hw, isExcV, beq_self_eq_true, Bool.true_or, ite_true, ↓cur_item, zero_run, i1, i2, i3, n1, ha, hb, hc', sumE, hq, q1, q2, (by decide : ¬(100 : Int) = 0), ite_eq_right q]
      · cases a <;> (try cases b) <;> (try cases c) <;>
        · simp only [true_implies, Bool.false_eq_true, false_implies] at hb hc' e
          subst e
          split at key <;> rename_i q
          · cases ho : offV (upper (z.getD (cs "UTC"))) <;>
            · run [key, n2, h9, decide_false, hw, isExcV, beq_self_eq_true, Bool.true_or, ite_true, ↓cur_item, zero_run, utc_run, offset_run, ho, optI, i1, i2, i3, n1, ha, hb, hc', sumE, (by decide : ¬(100 : Int) = 0), ite_eq_left q]
          · run [key, n2, h9, decide_false, hw, isExcV, beq_self_eq_true, Bool.true_or, ite_true, ↓cur_item, zero_run, i1, i2, i3, n1, ha, hb, hc', sumE, (by decide : ¬(100 : Int) = 0), ite_eq_right q]
    cases hx : monthIdx (lower m) with
    | some k => exact h50 (k + 1) (by simp [monthOf, hx]) (by simp [hx]) (by simp [hx])
    | none =>
      cases hq : HttpMod.intOfStr m with
      | none => 
        have : monthOf m = none := by simp [monthOf, hx, hq]
        unfold str2time dateSecs
        run [num h2, h9, decide_false, hx, hq, isExcV, beq_self_eq_true, Bool.true_or, ite_true]
        simp [h9, optI, this, sumE]
      | some q =>
        by_cases hr : 1 ≤ q ∧ q ≤ 12
        · exact h50 q (by simp [monthOf, hx, hq, hr]) (by simp [hx, hq, hr]) (by simp [hx])
        · have : monthOf m = none := by simp [monthOf, hx, hq, hr]
          unfold str2time dateSecs
          run [num h2, h9, decide_false, hx, hq, isExcV, beq_self_eq_true, Bool.true_or, ite_true]
          by_cases u : 1 ≤ q
          · have u' : ¬q ≤ 12 := by omega
            simp [h9, optI, this, sumE, u, u', pure_run]
          · simp [h9, optI, this, sumE, u, pure_run]
end
end PyLean.CoreLibs.ValMod

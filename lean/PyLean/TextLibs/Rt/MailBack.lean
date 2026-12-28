import PyLean.TextLibs.Rt.MailDate
import PyLean.TextLibs.Em.DateLaw

/-! `email.utils.parsedate_to_datetime` (Lib/email/utils.py:315-326) on every text: the way back from `format_datetime`. -/

set_option linter.deprecated false
namespace PyLean.TextLibs.Rt.Mail

open PyLean PyLean.JsonMod PyLean.JsonMod.Any PyLean.TextLibs.Gp PyLean.TextLibs.Ck PyLean.TextLibs.Em
open PyLean.JsonMod.DecObj (JM Exn Out raise lift bind_run pure_run)

/-- A `timedelta` of whole seconds, and the `timezone` with this offset -/
def deltaV (sec : Int) : V := .cons (.glob "timedelta") (.int sec)
def fixedV (sec : Int) : V := .cons (.glob "timezone") (.int sec)
def isC (i : Int) : Bool := decide (-2147483648 ≤ i ∧ i ≤ 2147483647)
def num (i : Int) : String := toString i
/-- `datetime.datetime(y, m, d, h, mi, s, tzinfo=tz)` for ints: an OverflowError for one that is no C int; a ValueError for the first that is out of its range. -/
def newStamp (y m d h mi s : Int) (tz : V) : Except PyExc V :=
  if ¬(isC y ∧ isC m ∧ isC d ∧ isC h ∧ isC mi ∧ isC s) then .error (.overflowError "Python int too large to convert to C int")
  else if ¬(1 ≤ y ∧ y ≤ 9999) then .error (.valueError ("year must be in 1..9999, not " ++ num y))
  else if ¬(1 ≤ m ∧ m ≤ 12) then .error (.valueError ("month must be in 1..12, not " ++ num m))
  else if ¬(1 ≤ d ∧ d ≤ monthLen y.toNat m.toNat) then .error (.valueError ("day " ++ num d ++ " must be in range 1.." ++ num (monthLen y.toNat m.toNat) ++ " for month " ++ num m ++ " in year " ++ num y))
  else if ¬(0 ≤ h ∧ h < 24) then .error (.valueError ("hour must be in 0..23, not " ++ num h))
  else if ¬(0 ≤ mi ∧ mi < 60) then .error (.valueError ("minute must be in 0..59, not " ++ num mi))
  else if ¬(0 ≤ s ∧ s < 60) then .error (.valueError ("second must be in 0..59, not " ++ num s))
  else .ok (stampV (secondsTo y.toNat m.toNat d h mi s) tz)
/-- `timedelta(seconds=sec)`: an OverflowError for more than 999999999 days -/
def newDelta (sec : Int) : Except PyExc V :=
  if -999999999 ≤ sec / 86400 ∧ sec / 86400 ≤ 999999999 then .ok (deltaV sec) else .error (.overflowError "days")
/-- `repr` of a timedelta of whole seconds -/
def deltaText (sec : Int) : String :=
  let l := (if sec / 86400 = 0 then [] else ["days=" ++ num (sec / 86400)]) ++ (if sec % 86400 = 0 then [] else ["seconds=" ++ num (sec % 86400)])
  "datetime.timedelta(" ++ (if l = [] then "0" else ", ".intercalate l) ++ ")"
def newZone (sec : Int) : Except PyExc V :=
  if -86400 < sec ∧ sec < 86400 then .ok (fixedV sec)
  else .error (.valueError ("offset must be a timedelta strictly between -timedelta(hours=24) and timedelta(hours=24), not " ++ deltaText sec))
def give (r : Except PyExc V) : JM St V V := match r with | .ok v => pure v | .error e => raise (.py e)
/-- `_parsedate_tz` is `parse`; the classes of datetime are those above. -/
def bW (parse : V → JM St V V) : XWorld St V := ut { emR0 with
  op := fun o l => match o, l with
    | .slice, [.list l, .none, .int 6] => pure (.list (.chain (l.items.take 6)))
    | _, _ => emOp o l
  call := fun f l => match f, l with
    | .glob "_parsedate_tz", [t] => fun s => ((parse t { tape := [] }).1, s)
    | .glob "str", [.str t] => pure (.str t)
    | .glob "datetime.timedelta(seconds=)", [.int i] => give (newDelta i)
    | .glob "datetime.timezone", [.cons (.glob "timedelta") (.int i)] => give (newZone i)
    | .glob "datetime.datetime", [.int y, .int m, .int d, .int h, .int mi, .int s] => give (newStamp y m d h mi s .none)
    | .glob "datetime.datetime", [.int y, .int m, .int d, .int h, .int mi, .int s, tz] => give (newStamp y m d h mi s tz)
    | _, _ => outside }
def backP : V → JM St V V := toDatetimeP (bW (parsedateTzP dtQ0))

/-- The offset in seconds that a zone says -/
def zoneIs (z : PStr) (sec : Option Int) : Prop := Zone z sec
def tzV : Option Int → V | none => .none | some i => fixedV i
def invalid (t : PStr) (s : St) : Out St V V := (.error ((bW (parsedateTzP dtQ0)).exc "ValueError" (cs "Invalid date value or format \"" ++ t ++ cs "\"")), s)
/-- What `_parsedate_tz` reads in a text: six numbers and an offset -/
def Reads (t : PStr) (r : Option Date) : Prop := ∃ s', parsedateTzP dtQ0 (.str t) { tape := [] } = (.ok (dateR r), s')
/-- `f(text)`. (1) If `_parsedate_tz` reads nothing: a ValueError with the text. (2) If it reads a date and time of the calendar and an offset below 24 hours or none: the
datetime with these fields and this offset, without tzinfo if there is none. (3) If it reads an offset of 24 hours or more, or a field out of its range, a ValueError; it is
the one with the text if a number is too big for the classes of datetime. (4) The text that `format_datetime` writes of a datetime with a year from 100 on gives this
datetime back: without a tzinfo it has none, and else the offset is the same. -/
def BackLaw (f : V → JM St V V) : Prop := ∀ s : St,
  (∀ t, Reads t none → f (.str t) s = invalid t s) ∧
  (∀ t w y m d h mi sec o, Reads t (some ((y : Nat), (m : Nat), (d : Nat), (h : Nat), (mi : Nat), (sec : Nat), o)) → Falls w y m d h mi sec → (∀ i, o = some i → -86400 < i ∧ i < 86400) → f (.str t) s = (.ok (stampV w (tzV o)), s)) ∧
  (∀ t y m d h mi sec o, Reads t (some (y, m, d, h, mi, sec, o)) →
    (∀ i, o = some i → (i ≤ -86400 ∨ 86400 ≤ i) → if -999999999 * 86400 ≤ i ∧ i < 1000000000 * 86400 then ∃ e, newZone i = .error e ∧ f (.str t) s = (.error (.py e), s) else f (.str t) s = invalid t s) ∧
    ((∀ i, o = some i → -86400 < i ∧ i < 86400) → (∃ x ∈ [y, m, d, h, mi, sec], x < -2147483648 ∨ 2147483647 < x) → f (.str t) s = invalid t s) ∧
    ((∀ i, o = some i → -86400 < i ∧ i < 86400) → (∀ x ∈ [y, m, d, h, mi, sec], -2147483648 ≤ x ∧ x ≤ 2147483647) → (∀ w (y' m' d' h' mi' sec' : Nat), [y, m, d, h, mi, sec] = [(y' : Int), (m' : Int), (d' : Int), (h' : Int), (mi' : Int), (sec' : Int)] → ¬Falls w y' m' d' h' mi' sec') →
      ∃ e, newStamp y m d h mi sec (tzV o) = .error (.valueError e) ∧ f (.str t) s = (.error (.py (.valueError e)), s))) ∧
  (∀ w y m d h mi sec, Falls w y m d h mi sec → 100 ≤ y →
    f (.str (dateText w y m d h mi sec (cs "-0000"))) s = (.ok (stampV w .none), s) ∧
    f (.str (dateText w y m d h mi sec (cs "+0000"))) s = (.ok (stampV w (fixedV 0)), s) ∧ f (.str (dateText w y m d h mi sec (cs "GMT"))) s = (.ok (stampV w (fixedV 0)), s) ∧
    ∀ off : Int, -1440 < off → off < 1440 → f (.str (dateText w y m d h mi sec (offText off))) s = (.ok (stampV w (fixedV (60 * off))), s))
def BackReal : Prop := BackLaw backP

theorem read_is {t : PStr} {r : Option Date} (h : Reads t r) : ∃ s', parsedateTzP dtQ0 (.str t) { tape := [] } = (.ok (dateR r), s') := h
theorem bad_ok (t : PStr) (s : St) : badDate (bW (parsedateTzP dtQ0)) (.str t) s = invalid t s := by
  unfold badDate
  rw [bind_run, show g (bW (parsedateTzP dtQ0)) "str" [.str t] s = (.ok (.str t), s) from rfl]
  dsimp only
  have : (bW (parsedateTzP dtQ0)).text (.str t) s = (.ok t, s) := by
    show (do match ← pctOne (cs "%s") (.str t) with | .str t => return t | _ => outside : JM St V PStr) s = _
    rw [bind_run, show pctOne (cs "%s") (.str t) s = (.ok (.str ([] ++ t)), s) from rfl]; rfl
  exact (b_ok _ this).trans rfl
theorem back_none (t : PStr) (s : St) (h : Reads t none) : backP (.str t) s = invalid t s := by
  obtain ⟨s', e⟩ := h
  unfold backP toDatetimeP
  have k : g (bW (parsedateTzP dtQ0)) "_parsedate_tz" [.str t] s = (.ok .none, s) := by
    show ((parsedateTzP dtQ0 (.str t) { tape := [] }).1, s) = _
    rw [e]; rfl
  rw [bind_run, k]; exact bad_ok t s
def after' (t : PStr) (s : St) (r : Except PyExc V) : Out St V V := match r with | .ok v => (.ok v, s) | .error e => if e.className = "OverflowError" then invalid t s else (.error (.py e), s)
def build (y m d h mi sec : Int) : Option Int → Except PyExc V
  | none => newStamp y m d h mi sec .none
  | some i => match newDelta i with | .error e => .error e | .ok _ => match newZone i with | .error e => .error e | .ok z => newStamp y m d h mi sec z
theorem back_some (t : PStr) (s : St) (y m d h mi sec : Int) (o : Option Int) (q : Reads t (some (y, m, d, h, mi, sec, o))) :
    backP (.str t) s = after' t s (build y m d h mi sec o) := by
  obtain ⟨s', e⟩ := q
  unfold backP toDatetimeP
  have k : g (bW (parsedateTzP dtQ0)) "_parsedate_tz" [.str t] s = (.ok (dateR (some (y, m, d, h, mi, sec, o))), s) := by
    show ((parsedateTzP dtQ0 (.str t) { tape := [] }).1, s) = _
    rw [e]
  rw [bind_run, k]
  have cat : ∀ (r : Except PyExc V) (s : St), tryX (give r) ((bW (parsedateTzP dtQ0)).excIs "OverflowError") (fun _ => badDate (bW (parsedateTzP dtQ0)) (.str t)) s = after' t s r := by
    intro r s
    cases r with
    | ok v => rfl
    | error e =>
      show (if decide (e.className = "OverflowError") = true then badDate (bW (parsedateTzP dtQ0)) (.str t) s else (.error (.py e), s)) = _
      unfold after'; by_cases c : e.className = "OverflowError"
      · simp only [c, decide_true, if_true]; exact bad_ok t s
      · simp only [c, decide_false, Bool.false_eq_true, if_false]
  cases o with
  | none => exact cat _ s
  | some i =>
    refine Eq.trans ?_ (cat _ s)
    show tryX (do let d ← give (newDelta i); let z ← g (bW (parsedateTzP dtQ0)) "datetime.timezone" [d]; (bW (parsedateTzP dtQ0)).prim "f(*args, tzinfo=)" [_, _, z]) _ _ s = _
    have bd : build y m d h mi sec (some i) = match newDelta i with | .error e => .error e | .ok _ => match newZone i with | .error e => .error e | .ok z => newStamp y m d h mi sec z := rfl
    rw [bd]
    cases h1 : newDelta i with
    | error e => rfl
    | ok dl =>
      have : dl = deltaV i := by unfold newDelta at h1; split at h1 <;> cases h1; rfl
      subst this
      show tryX (do let z ← give (newZone i); (bW (parsedateTzP dtQ0)).prim "f(*args, tzinfo=)" [_, _, z]) _ _ s = _
      cases h2 : newZone i with
      | error e => rfl
      | ok z =>
        have : z = fixedV i := by unfold newZone at h2; split at h2 <;> cases h2; rfl
        subst this; rfl
theorem stamp_ok {w : Int} {y m d h mi s : Nat} (f : Falls w y m d h mi s) (tz : V) : newStamp y m d h mi s tz = .ok (stampV w tz) := by
  have h1 := f.y1; have h2 := f.y2; have h3 := f.m1; have h4 := f.m2; have h5 := f.d1; have h6 := f.d2; have h7 := f.hh; have h8 := f.mm; have h9 := f.ss
  have h10 : monthLen y m ≤ 31 := by unfold monthLen; split <;> split <;> omega
  unfold newStamp isC
  simp only [Int.toNat_natCast, decide_eq_true_eq]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), ← f.is]
theorem zone_in {i : Int} (h : -86400 < i ∧ i < 86400) : newDelta i = .ok (deltaV i) ∧ newZone i = .ok (fixedV i) := by
  unfold newDelta newZone; exact ⟨if_pos (by omega), if_pos h⟩
theorem back_good {t : PStr} {w : Int} {y m d h mi sec : Nat} {o : Option Int} (s : St) (q : Reads t (some ((y : Nat), (m : Nat), (d : Nat), (h : Nat), (mi : Nat), (sec : Nat), o)))
    (f : Falls w y m d h mi sec) (ho : ∀ i, o = some i → -86400 < i ∧ i < 86400) : backP (.str t) s = (.ok (stampV w (tzV o)), s) := by
  rw [back_some t s _ _ _ _ _ _ o q]
  cases o with
  | none => rw [show build y m d h mi sec none = _ from stamp_ok f .none]; rfl
  | some i =>
    obtain ⟨a, b⟩ := zone_in (ho i rfl)
    unfold build; dsimp only
    rw [a, b]
    show after' t s (newStamp y m d h mi sec (fixedV i)) = _
    rw [stamp_ok f]; rfl
theorem written_reads {w : Int} {y m d h mi sec : Nat} (f : Falls w y m d h mi sec) (hy : 100 ≤ y) {z : PStr} {o : Option Int} (hz : Zone z o) :
    Reads (dateText w y m d h mi sec z) (some ((y : Nat), (m : Nat), (d : Nat), (h : Nat), (mi : Nat), (sec : Nat), o)) := by
  have h1 := f.y2; have h3 := f.m1; have h4 := f.m2; have h6 := f.d2; have h7 := f.hh; have h8 := f.mm; have h9 := f.ss
  have h10 : monthLen y m ≤ 31 := by unfold monthLen; split <;> split <;> omega
  obtain ⟨s', e⟩ := dateLaw_proven (some ⟨((w / 86400 + 3) % 7).toNat, by omega⟩) d false ⟨m - 1, by omega⟩ y h mi (some sec) z o { tape := [] } (by omega) (by simp) hy (by omega) (by omega) (by omega)
    (fun x e => by cases e; omega) hz
  refine ⟨s', ?_⟩
  have e1 : ((m - 1 : Nat) : Int) + 1 = m := by omega
  dsimp only at e
  rw [e1] at e
  refine Eq.trans (congrArg (fun t => parsedateTzP dtQ0 (.str t) { tape := [] }) ?_) (e.trans ?_)
  · unfold dateText dayAbbr monthAbbr; simp
  · cases o <;> rfl
theorem off_zone (off : Int) (h1 : -1440 < off) (h2 : off < 1440) : Zone (offText off) (some (60 * off)) := by
  unfold offText
  by_cases n : off < 0
  · rw [if_pos n]
    have := Zone.minus (off.natAbs / 60) (off.natAbs % 60) (by omega) (by omega) (by omega)
    rwa [show -((3600 : Int) * ((off.natAbs / 60 : Nat) : Int) + 60 * ((off.natAbs % 60 : Nat) : Int)) = 60 * off by omega] at this
  · rw [if_neg n]
    have := Zone.plus (off.natAbs / 60) (off.natAbs % 60) (by omega) (by omega)
    rwa [show ((3600 : Int) * ((off.natAbs / 60 : Nat) : Int) + 60 * ((off.natAbs % 60 : Nat) : Int)) = 60 * off by omega] at this
theorem backReal_proven : BackReal := by
  intro s
  refine ⟨fun t h => back_none t s h, fun t w y m d h mi sec o q f ho => back_good s q f ho, fun t y m d h mi sec o q => ⟨fun i ho hi => ?_, fun ho big => ?_, fun ho small no => ?_⟩, fun w y m d h mi sec f hy => ?_⟩
  · subst ho
    rw [back_some t s _ _ _ _ _ _ _ q]
    unfold build; dsimp only
    split
    · rename_i r
      have a : newDelta i = .ok (deltaV i) := by unfold newDelta; exact if_pos (by omega)
      have b : newZone i = .error (.valueError ("offset must be a timedelta strictly between -timedelta(hours=24) and timedelta(hours=24), not " ++ deltaText i)) := by unfold newZone; exact if_neg (by omega)
      exact ⟨_, b, by rw [a, b]; rfl⟩
    · rename_i r
      have a : newDelta i = .error (.overflowError "days") := by unfold newDelta; exact if_neg (by omega)
      rw [a]; rfl
  · rw [back_some t s _ _ _ _ _ _ _ q]
    have b : ∀ tz, newStamp y m d h mi sec tz = .error (.overflowError "Python int too large to convert to C int") := fun tz => by
      unfold newStamp isC
      simp only [decide_eq_true_eq]
      refine if_pos ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left] at big
      omega
    cases o with
    | none => unfold build; dsimp only; rw [b]; rfl
    | some i =>
      obtain ⟨z1, z2⟩ := zone_in (ho i rfl)
      unfold build; dsimp only; rw [z1, z2]
      show after' t s (newStamp y m d h mi sec (fixedV i)) = _
      rw [b]; rfl
  · have key : ∀ tz, ∃ e, newStamp y m d h mi sec tz = .error (.valueError e) := fun tz => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at small
      unfold newStamp isC
      simp only [decide_eq_true_eq]
      rw [if_neg (by omega)]
      split; exact ⟨_, rfl⟩
      split; exact ⟨_, rfl⟩
      split; exact ⟨_, rfl⟩
      split; exact ⟨_, rfl⟩
      split; exact ⟨_, rfl⟩
      split; exact ⟨_, rfl⟩
      exfalso
      refine no (secondsTo y.toNat m.toNat d.toNat h.toNat mi.toNat sec.toNat) y.toNat m.toNat d.toNat h.toNat mi.toNat sec.toNat ?_ ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, rfl⟩
      rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
    obtain ⟨e, he⟩ := key (tzV o)
    refine ⟨e, he, ?_⟩
    rw [back_some t s _ _ _ _ _ _ _ q]
    cases o with
    | none => unfold build; dsimp only; rw [show newStamp y m d h mi sec .none = _ from he]; rfl
    | some i =>
      obtain ⟨z1, z2⟩ := zone_in (ho i rfl)
      unfold build; dsimp only; rw [z1, z2]
      show after' t s (newStamp y m d h mi sec (fixedV i)) = _
      rw [show newStamp y m d h mi sec (fixedV i) = _ from he]; rfl
  · have go : ∀ {z : PStr} {o : Option Int}, Zone z o → (∀ i, o = some i → -86400 < i ∧ i < 86400) → backP (.str (dateText w y m d h mi sec z)) s = (.ok (stampV w (tzV o)), s) :=
      fun hz ho => back_good s (written_reads f hy hz) f ho
    refine ⟨go .unknown (by simp), ?_, ?_, fun off h1 h2 => go (off_zone off h1 h2) (fun i e => by cases e; omega)⟩
    · have := off_zone 0 (by omega) (by omega)
      rw [show offText 0 = cs "+0000" by decide] at this
      exact go this (fun i e => by cases e; omega)
    · exact go (.name "GMT" 0 (by simp)) (fun i e => by cases e; omega)
end PyLean.TextLibs.Rt.Mail

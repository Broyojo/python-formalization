import PyLean.TextLibs.Em.HvParam
import PyLean.TextLibs.Em.DateLaw
import PyLean.Datetime.Ordinal

/-! `DateHeader.parse` (Lib/email/headerregistry.py:290-309) on texts and on datetimes. `dateT` is the function of a text that `_parsedate_tz` computes (`r_date`). -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Email.Dh

open PyLean.TextLibs.Em (dateT dig monthAbbr dayAbbr Zone DateLaw dateLaw_proven r_date dtQ0 parsedateTzP dateR dateV offV)
open PyLean.Datetime (ymd2ord daysInMonth)

/-! ### The body -/
/-- A datetime: its fields and the offset of its tzinfo in seconds, None without one. The microsecond is not looked at. -/
structure Dt where
  y : Int
  mo : Int
  d : Int
  h : Int
  mi : Int
  s : Int
  off : Option Int
deriving DecidableEq
/-- What datetime() and timezone() take -/
def Dt.Ok (t : Dt) : Prop := (1 ≤ t.y ∧ t.y ≤ 9999) ∧ (1 ≤ t.mo ∧ t.mo ≤ 12) ∧ (1 ≤ t.d ∧ t.d ≤ daysInMonth t.y t.mo) ∧ (0 ≤ t.h ∧ t.h < 24) ∧ (0 ≤ t.mi ∧ t.mi < 60) ∧ (0 ≤ t.s ∧ t.s < 60) ∧
  (∀ o ∈ t.off, -86400 < o ∧ o < 86400)
instance (t : Dt) : Decidable t.Ok := by unfold Dt.Ok; infer_instance
/-- `parsedate_to_datetime(v)`, utils.py:315-327; none is a ValueError, which an OverflowError of datetime() or timedelta() becomes too -/
def toDt (v : Str) : Option Dt := match dateT v with
  | none => none
  | some (y, mo, d, h, mi, s, o) => if Dt.Ok ⟨y, mo, d, h, mi, s, o⟩ then some ⟨y, mo, d, h, mi, s, o⟩ else none
/-- `strftime('%z')` -/
def zText (o : Int) : Str := (if o < 0 then [45] else [43]) ++ dig 2 (o.natAbs / 3600) ++ dig 2 (o.natAbs % 3600 / 60) ++ (if o.natAbs % 60 = 0 then [] else dig 2 (o.natAbs % 60))
def zoneText : Option Int → Str | none => [45, 48, 48, 48, 48] | some o => zText o
/-- `format_datetime(dt)`: '%s, %02d %s %04d %02d:%02d:%02d %s' -/
def fmtDt (t : Dt) : Str :=
  dayAbbr.getD ((ymd2ord t.y t.mo t.d + 6) % 7).toNat [] ++ [44, 32] ++ dig 2 t.d.toNat ++ [32] ++ monthAbbr.getD (t.mo - 1).toNat [] ++ [32] ++ dig 4 t.y.toNat ++ [32] ++
    dig 2 t.h.toNat ++ [58] ++ dig 2 t.mi.toNat ++ [58] ++ dig 2 t.s.toNat ++ [32] ++ zoneText t.off
inductive DKV
  | kv (x : KV) | dt (t : Dt)
abbrev DKw := List (String × DKV) × Option EExc
/-- None, a text, or a datetime -/
inductive DVal | none | text (v : Str) | dt (t : Dt)
def missing : Defect := ⟨"HeaderMissingRequiredValue", []⟩
def badDate : Defect := ⟨"InvalidDateDefect", S "Invalid date value or format"⟩
def emptyTree : Tok := mkL .plain
/-- The last three lines, for the entries that are there before -/
def finish (cfg : Cfg) (n : Nat) (d0 : List Defect) (textFirst : Bool) (t : Dt) : DKw :=
  let a : String × DKV := ("datetime", .dt t)
  let b : String × DKV := ("decoded", .kv (.text (fmtDt t)))
  let l := ("defects", .kv (.defs d0)) :: if textFirst then [b, a] else [a, b]
  match getUnstructured cfg n (fmtDt t) with
  | .ok x => (l ++ [("parse_tree", .kv (.tree x))], none)
  | .error e => (l, some e)
def noValue (d0 : List Defect) : DKw := ([("defects", .kv (.defs (d0 ++ [missing]))), ("datetime", .kv .none), ("decoded", .kv (.text [])), ("parse_tree", .kv (.tree emptyTree))], none)
/-- `DateHeader.parse`, with the defects d0 in the kwds -/
def dhParse (cfg : Cfg) (n : Nat) (v : DVal) (d0 : List Defect) : DKw := match v with
  | .none => noValue d0
  | .dt t => finish cfg n d0 false t
  | .text v => if v.isEmpty then noValue d0 else
    match toDt v with
    | none => ([("defects", .kv (.defs (d0 ++ [badDate]))), ("decoded", .kv (.text v)), ("datetime", .kv .none), ("parse_tree", .kv (.tree emptyTree))], none)
    | some t => finish cfg n d0 true t

/-! ### The law -/
/-- The entries for the datetime t and the text s, in the one order or the other -/
def Good (cfg : Cfg) (n : Nat) (d0 : List Defect) (first : Bool) (t : Dt) (s : Str) (x : DKw) : Prop :=
  let l : List (String × DKV) := ("defects", .kv (.defs d0)) :: if first then [("decoded", .kv (.text s)), ("datetime", .dt t)] else [("datetime", .dt t), ("decoded", .kv (.text s))]
  (∀ tr, getUnstructured cfg n s = .ok tr → x = (l ++ [("parse_tree", .kv (.tree tr))], none)) ∧ (∀ e, getUnstructured cfg n s = .error e → x = (l, some e))
/-- The date text of RFC 5322, section 3.3: an optional name of a day, a day of one or two digits, the name of the month, a year of four digits, the time with or without seconds, and a zone -/
def rfc (w : Option (Fin 7)) (d : Nat) (short : Bool) (m : Fin 12) (y hh mm : Nat) (ss : Option Nat) (z : Str) : Str :=
  (match w with | none => [] | some i => dayAbbr.getD i [] ++ [44, 32]) ++ (if short then dig 1 d else dig 2 d) ++ [32] ++ monthAbbr.getD m [] ++ [32] ++
    dig 4 y ++ [32] ++ dig 2 hh ++ [58] ++ dig 2 mm ++ (match ss with | none => [] | some x => 58 :: dig 2 x) ++ [32] ++ z
/-- The day of the week, 0 for Monday: 1 January of the year 1 was a Monday -/
def weekday (y m d : Int) : Int := (ymd2ord y m d - 1) % 7
/-- s is the date t with all its parts: the right name of the day, two digits of the day, seconds, and the zone: -0000 without an offset, else sign, hours and minutes, and seconds if there are some -/
def Writes (t : Dt) (s : Str) : Prop := ∃ (w : Fin 7) (d : Nat) (m : Fin 12) (y hh mm ss : Nat) (z : Str), (w : Int) = weekday t.y t.mo t.d ∧ t = ⟨y, ((m : Nat) : Int) + 1, d, hh, mm, ss, t.off⟩ ∧
  s = rfc (some w) d false m y hh mm (some ss) z ∧
  (t.off = none → z = [45, 48, 48, 48, 48]) ∧
  (∀ o, t.off = some o → ∃ (sg h' m' s' : Nat), m' < 60 ∧ s' < 60 ∧ ((sg = 43 ∧ o = 3600 * h' + 60 * m' + s') ∨ (sg = 45 ∧ o < 0 ∧ o = -(3600 * h' + 60 * m' + s'))) ∧ z = sg :: (dig 2 h' ++ dig 2 m' ++ if s' = 0 then [] else dig 2 s'))
abbrev DF := Cfg → Nat → DVal → List Defect → DKw
def DateHeadLaw (f : DF) : Prop := ∀ cfg n d0,
  -- no value
  f cfg n .none d0 = noValue d0 ∧ f cfg n (.text []) d0 = noValue d0 ∧
  -- a datetime
  (∀ t, t.Ok → ∃ s, Writes t s ∧ Good cfg n d0 false t s (f cfg n (.dt t) d0)) ∧
  -- every text
  (∀ v, v ≠ [] → (∀ t : Dt, dateT v = some (t.y, t.mo, t.d, t.h, t.mi, t.s, t.off) → t.Ok → ∃ s, Writes t s ∧ Good cfg n d0 true t s (f cfg n (.text v) d0)) ∧
    ((∀ t : Dt, dateT v = some (t.y, t.mo, t.d, t.h, t.mi, t.s, t.off) → ¬ t.Ok) →
      f cfg n (.text v) d0 = ([("defects", .kv (.defs (d0 ++ [badDate]))), ("decoded", .kv (.text v)), ("datetime", .kv .none), ("parse_tree", .kv (.tree emptyTree))], none))) ∧
  -- a date as RFC 5322 writes it, with any name of a day
  (∀ (w : Option (Fin 7)) (d : Nat) (short : Bool) (m : Fin 12) (y hh mm : Nat) (ss : Option Nat) (z : Str) (o : Option Int), d < 100 → (short = true → d < 10) → 100 ≤ y → y < 10000 → hh < 100 → mm < 100 → (∀ x, ss = some x → x < 100) → Zone z o →
    let t : Dt := ⟨y, ((m : Nat) : Int) + 1, d, hh, mm, ((ss.getD 0 : Nat) : Int), o⟩
    let v := rfc w d short m y hh mm ss z
    (t.Ok → ∃ s, Writes t s ∧ Good cfg n d0 true t s (f cfg n (.text v) d0)) ∧
    (¬ t.Ok → f cfg n (.text v) d0 = ([("defects", .kv (.defs (d0 ++ [badDate]))), ("decoded", .kv (.text v)), ("datetime", .kv .none), ("parse_tree", .kv (.tree emptyTree))], none)))

theorem writes_fmt (t : Dt) (h : t.Ok) : Writes t (fmtDt t) := by
  obtain ⟨y, mo, d, hh, mi, s, off⟩ := t
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩, ⟨e1, e2⟩, ⟨f1, f2⟩, g⟩ := h
  dsimp only at *
  clear g
  have hw : (ymd2ord y mo d + 6) % 7 = weekday y mo d := by unfold weekday; omega
  have w0 : 0 ≤ weekday y mo d ∧ weekday y mo d < 7 := by unfold weekday; omega
  refine ⟨⟨(weekday y mo d).toNat, by omega⟩, d.toNat, ⟨(mo - 1).toNat, by omega⟩, y.toNat, hh.toNat, mi.toNat, s.toNat, zoneText off, ?_, ?_, ?_, ?_, ?_⟩
  · simp only; omega
  · simp only [Dt.mk.injEq, and_true]; omega
  · unfold fmtDt rfc; simp only [hw, Bool.false_eq_true, if_false, List.append_assoc, List.cons_append, List.nil_append]
  · rintro rfl; rfl
  · rintro o rfl
    refine ⟨if o < 0 then 45 else 43, o.natAbs / 3600, o.natAbs % 3600 / 60, o.natAbs % 60, by omega, by omega, ?_, ?_⟩
    · split
      · exact .inr ⟨rfl, by omega, by omega⟩
      · exact .inl ⟨rfl, by omega⟩
    · show zText o = _
      unfold zText; by_cases ho : o < 0 <;> simp [ho]
theorem good_finish (cfg : Cfg) (n : Nat) (d0 : List Defect) (b : Bool) (t : Dt) : Good cfg n d0 b t (fmtDt t) (finish cfg n d0 b t) :=
  ⟨fun tr h => by unfold finish; simp only [h], fun e h => by unfold finish; simp only [h]⟩
set_option maxHeartbeats 1000000 in
theorem rfc_date {w : Option (Fin 7)} {d : Nat} {short : Bool} {m : Fin 12} {y hh mm : Nat} {ss : Option Nat} {z : Str} {o : Option Int} (h1 : d < 100) (h2 : short = true → d < 10) (h3 : 100 ≤ y) (h4 : y < 10000)
    (h5 : hh < 100) (h6 : mm < 100) (h7 : ∀ x, ss = some x → x < 100) (h8 : Zone z o) : dateT (rfc w d short m y hh mm ss z) = some ((y : Int), ((m : Nat) : Int) + 1, (d : Int), (hh : Int), (mm : Int), ((ss.getD 0 : Nat) : Int), o) := by
  obtain ⟨s', e⟩ := dateLaw_proven w d short m y hh mm ss z o ⟨[], [], []⟩ h1 h2 h3 h4 h5 h6 h7 h8
  obtain ⟨v, s2, e2, q⟩ := r_date (rfc w d short m y hh mm ss z) ⟨[], [], []⟩
  have e3 := e2.symm.trans e
  injection e3 with e3 _
  injection e3 with e3
  rw [q] at e3
  cases hd : dateT (rfc w d short m y hh mm ss z) with
  | none => rw [hd] at e3; cases e3
  | some r =>
    rw [hd] at e3
    obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := r
    simp only [dateR, dateV, JsonMod.Any.V.chain, JsonMod.Any.V.list.injEq, JsonMod.Any.V.cons.injEq, JsonMod.Any.V.int.injEq] at e3
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, _, _, _, e4, _⟩ := e3
    cases o <;> cases r7 <;> simp [offV] at e4 ⊢
    exact e4
theorem dateHeadLaw_proven : DateHeadLaw dhParse := by
  intro cfg n d0
  have key : ∀ v, v ≠ [] → (∀ t : Dt, dateT v = some (t.y, t.mo, t.d, t.h, t.mi, t.s, t.off) → t.Ok → ∃ s, Writes t s ∧ Good cfg n d0 true t s (dhParse cfg n (.text v) d0)) ∧
    ((∀ t : Dt, dateT v = some (t.y, t.mo, t.d, t.h, t.mi, t.s, t.off) → ¬ t.Ok) →
      dhParse cfg n (.text v) d0 = ([("defects", .kv (.defs (d0 ++ [badDate]))), ("decoded", .kv (.text v)), ("datetime", .kv .none), ("parse_tree", .kv (.tree emptyTree))], none)) := by
    intro v hv
    have he : v.isEmpty = false := by cases v; exact absurd rfl hv; rfl
    refine ⟨fun t h ok => ⟨_, writes_fmt t ok, ?_⟩, fun h => ?_⟩
    · have : toDt v = some t := by unfold toDt; rw [h]; exact if_pos ok
      unfold dhParse; simp only [he, this, Bool.false_eq_true, if_false]; exact good_finish cfg n d0 true t
    · have : toDt v = none := by
        unfold toDt
        cases hd : dateT v with
        | none => rfl
        | some r => obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := r; exact if_neg (h ⟨r1, r2, r3, r4, r5, r6, r7⟩ hd)
      unfold dhParse; simp only [he, this, Bool.false_eq_true, if_false]
  refine ⟨rfl, rfl, fun t ok => ⟨_, writes_fmt t ok, good_finish cfg n d0 false t⟩, key, ?_⟩
  intro w d short m y hh mm ss z o h1 h2 h3 h4 h5 h6 h7 h8 t v
  have hd := rfc_date (w := w) h1 h2 h3 h4 h5 h6 h7 h8 (m := m)
  have hv : v ≠ [] := by
    intro e; have := congrArg List.length e; simp [v, rfc] at this
  obtain ⟨a, b⟩ := key v hv
  refine ⟨fun ok => a t hd ok, fun no => b fun t' h' ok => no ?_⟩
  have := hd.symm.trans h'
  simp only [Option.some.injEq, Prod.mk.injEq] at this
  obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := this
  have : t = t' := by obtain ⟨_, _, _, _, _, _, _⟩ := t'; simp only [t, Dt.mk.injEq]; exact ⟨q1, q2, q3, q4, q5, q6, q7⟩
  rw [this]; exact ok

/-! ### The law leaves one result -/
theorem writes_unique (t : Dt) (s : Str) (h : Writes t s) : s = fmtDt t := by
  obtain ⟨w, d, m, y, hh, mm, ss, z, hw, ht, rfl, z1, z2⟩ := h
  obtain ⟨y', mo, d', h', mi, s', off⟩ := t
  simp only [Dt.mk.injEq, and_true] at ht
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := ht
  have hz : z = zoneText off := by
    cases off with
    | none => exact z1 rfl
    | some o =>
      obtain ⟨sg, a, b, c, h1, h2, h3, rfl⟩ := z2 o rfl
      have e0 : o.natAbs = 3600 * a + 60 * b + c := by rcases h3 with ⟨_, h3⟩ | ⟨_, _, h3⟩ <;> omega
      have e1 : o.natAbs / 3600 = a ∧ o.natAbs % 3600 / 60 = b ∧ o.natAbs % 60 = c := by
        rw [e0]; have : (3600 * a + 60 * b + c) % 3600 = 60 * b + c := by omega
        rw [this]; omega
      show _ = zText o
      unfold zText; rw [e1.1, e1.2.1, e1.2.2]
      rcases h3 with ⟨rfl, h3⟩ | ⟨rfl, h4, h3⟩
      · have : ¬ o < 0 := by omega
        simp [this]
      · simp [h4]
  have hw' : (ymd2ord y (((m : Nat) : Int) + 1) d + 6) % 7 = ((w : Nat) : Int) := by unfold weekday at hw; dsimp only at hw; omega
  have hm : ((((m : Nat) : Int) + 1) - 1).toNat = m := by omega
  unfold fmtDt rfc
  simp only [hw', hm, Int.toNat_natCast, hz, Bool.false_eq_true, if_false, List.append_assoc, List.cons_append, List.nil_append]
theorem good_unique {cfg : Cfg} {n : Nat} {d0 : List Defect} {b : Bool} {t : Dt} {s : Str} {x y : DKw} (h : Good cfg n d0 b t s x) (g : Good cfg n d0 b t s y) : x = y := by
  cases e : getUnstructured cfg n s with
  | ok tr => rw [h.1 tr e, g.1 tr e]
  | error r => rw [h.2 r e, g.2 r e]
/-- What fits the law gives what CPython gives, for None, every text and every datetime. -/
theorem dh_eq {f : DF} (h : DateHeadLaw f) (cfg : Cfg) (n : Nat) (v : DVal) (hv : ∀ t, v = .dt t → t.Ok) (d0 : List Defect) : f cfg n v d0 = dhParse cfg n v d0 := by
  obtain ⟨a1, a2, a3, a4, _⟩ := h cfg n d0
  obtain ⟨_, _, b3, b4, _⟩ := dateHeadLaw_proven cfg n d0
  cases v with
  | none => exact a1
  | dt t =>
    obtain ⟨s, w, g⟩ := a3 t (hv t rfl); obtain ⟨s', w', g'⟩ := b3 t (hv t rfl)
    rw [writes_unique t s w] at g; rw [writes_unique t s' w'] at g'; exact good_unique g g'
  | text v =>
    by_cases e : v = []
    · subst e; exact a2
    · obtain ⟨c1, c2⟩ := a4 v e; obtain ⟨d1, d2⟩ := b4 v e
      by_cases hx : ∃ t : Dt, dateT v = some (t.y, t.mo, t.d, t.h, t.mi, t.s, t.off) ∧ t.Ok
      · obtain ⟨t, h1, h2⟩ := hx
        obtain ⟨s, w, g⟩ := c1 t h1 h2; obtain ⟨s', w', g'⟩ := d1 t h1 h2
        rw [writes_unique t s w] at g; rw [writes_unique t s' w'] at g'; exact good_unique g g'
      · have no : ∀ t : Dt, dateT v = some (t.y, t.mo, t.d, t.h, t.mi, t.s, t.off) → ¬ t.Ok := fun t h1 h2 => hx ⟨t, h1, h2⟩
        rw [c2 no, d2 no]
end PyLean.TextLibs.Email.Dh

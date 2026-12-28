import PyLean.Datetime.TimeProps
import PyLean.Datetime.DtProps
import PyLean.Datetime.IsoformatCProps

/-! `time_hash`, Modules/_datetimemodule.c:5098-5154, CPython 3.15.2: what is hashed. -/

namespace PyLean.Datetime.HashMend

open PyLean PyLean.Datetime

/-- Microseconds since midnight, local. -/
def localUs (t : TM) : Int := (t.h * 3600 + t.mi * 60 + t.s) * 1000000 + t.us

/-- `hash(t)` of a valid `time`. An exception of `utcoffset()` passes. Without an offset the 6 bytes hour,
minute, second and microsecond (big-endian) are hashed. With an offset `o` it is the hash of the
timedelta `local time - o`, normalized; so two times with offsets hash the same key exactly when they
are the same moment. `fold` never counts. -/
def TimeHashOf (hash : TzEnv → TM → Py HashKey) : Prop :=
  ∀ (env : TzEnv) (a : TM), env.Valid → a.Valid →
    (∀ e, a.utcoffsetC env = .error e → hash env a = .error e) ∧
    (a.utcoffsetC env = .ok none → hash env a = .ok (.bytes
      [a.h.toNat, a.mi.toNat, a.s.toNat, a.us.toNat / 65536, a.us.toNat / 256 % 256, a.us.toNat % 256])) ∧
    (∀ o, a.utcoffsetC env = .ok (some o) → ∃ d s us : Int, 0 ≤ s ∧ s < 86400 ∧ 0 ≤ us ∧ us < 1000000 ∧
      (d * 86400 + s) * 1000000 + us = localUs a - o.toUs ∧ hash env a = .ok (.ints [d, s, us])) ∧
    (∀ b o p, b.Valid → a.utcoffsetC env = .ok (some o) → b.utcoffsetC env = .ok (some p) →
      (hash env a = hash env b ↔ localUs a - o.toUs = localUs b - p.toUs)) ∧
    (∀ f, (f = 0 ∨ f = 1) → hash env { a with fold := f } = hash env a)

def TimeHash : Prop := TimeHashOf tmHashKeyC

theorem offset_range {env : TzEnv} {a : TM} {o : Delta} (h : a.utcoffsetC env = .ok (some o)) (hv : 0 ≤ o.seconds ∧
    o.seconds < 86400 ∧ 0 ≤ o.us ∧ o.us < 1000000) : -86400000000 < o.toUs ∧ o.toUs < 86400000000 := by
  unfold TM.utcoffsetC at h
  split at h
  · cases h
  · rename_i tz _
    cases ht : tzUtcoffsetRaw env tz none with
    | error e => rw [ht] at h; cases h
    | ok r =>
      rw [ht] at h
      simp only [bind, Except.bind] at h
      cases r with
      | none => cases h
      | other ty => cases h
      | delta q =>
        simp only [callTzinfoCheckC] at h
        split at h
        · cases h
        · cases h
          unfold Delta.toUs
          omega

theorem hash_none (env : TzEnv) (a : TM) (h : a.utcoffsetC env = .ok none) : tmHashKeyC env a = .ok (.bytes (timeData a)) := by
  have h0 : (if a.fold ≠ 0 then a.fold0 else a).utcoffsetC env = .ok none := by split <;> exact h
  simp only [tmHashKeyC, h0, bind, Except.bind, pure, Except.pure]

theorem hash_some (env : TzEnv) (a : TM) (ha : a.Valid) (o : Delta) (h : a.utcoffsetC env = .ok (some o))
    (hr : -86400000000 * 1000 < o.toUs ∧ o.toUs < 86400000000 * 1000) :
    tmHashKeyC env a = .ok (.ints [(localUs a - o.toUs) / 86400000000, (localUs a - o.toUs) / 1000000 % 86400,
      (localUs a - o.toUs) % 1000000]) := by
  have h0 : (if a.fold ≠ 0 then a.fold0 else a).utcoffsetC env = .ok (some o) := by split <;> exact h
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, _⟩ := ha
  have e1 : newDeltaNormC 0 (a.h * 3600 + a.mi * 60 + a.s) a.us = .ok (canon (localUs a)) := by
    rw [newDeltaNormC_eq, ← mkDeltaN_in (localUs a) (by unfold MIN_US localUs; omega) (by unfold END_US localUs; omega)]
    congr 1; unfold localUs; omega
  have e3 : (canon (localUs a)).toUs = localUs a := by unfold canon Delta.toUs; simp only; omega
  have e2 : (canon (localUs a)).subC o = .ok (canon (localUs a - o.toUs)) := by
    rw [subC_eq, e3, mkDeltaN_in _ (by unfold MIN_US localUs; omega) (by unfold END_US localUs; omega)]
  simp only [tmHashKeyC, h0, bind, Except.bind, pure, Except.pure, e1, e2]
  rfl

theorem in_range {env : TzEnv} (henv : env.Valid) {a : TM} (ha : a.Valid) {o : Delta} (h : a.utcoffsetC env = .ok (some o)) :
    -86400000000 * 1000 < o.toUs ∧ o.toUs < 86400000000 * 1000 := by
  have hp : a.utcoffsetPy env = .ok (some o) := by
    have tw := tm_utcoffset_twin env henv a ha.2.2.2.2.2.2.2.2.2
    first
      | rw [tw]; exact h
      | rw [← tw]; exact h
      | (rw [h] at tw; cases hq : a.utcoffsetPy env with
          | error e => rw [hq] at tw; simp [SameOutcome] at tw
          | ok q => rw [hq] at tw; simp only [SameOutcome] at tw; rw [tw])
  have hv := tm_offset_valid env henv a ha.2.2.2.2.2.2.2.2.2 o hp
  have := offset_range h ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1⟩
  omega

theorem timeHash_proven : TimeHash := by
  intro env a henv ha
  refine ⟨fun e h => ?_, fun h => ?_, fun o h => ?_, fun b o p hb h1 h2 => ?_, fun f hf => ?_⟩
  · have h0 : (if a.fold ≠ 0 then a.fold0 else a).utcoffsetC env = .error e := by split <;> exact h
    simp only [tmHashKeyC, h0, bind, Except.bind]
  · rw [hash_none env a h]
    obtain ⟨_, _, _, _, _, _, a7, a8, _⟩ := ha
    have x1 : (a.us / 65536).toNat = a.us.toNat / 65536 := by omega
    have x2 : (a.us / 256 % 256).toNat = a.us.toNat / 256 % 256 := by omega
    have x3 : (a.us % 256).toNat = a.us.toNat % 256 := by omega
    simp only [timeData, x1, x2, x3]
  · exact ⟨_, _, _, by omega, by omega, by omega, by omega, by omega, hash_some env a ha o h (in_range henv ha h)⟩
  · rw [hash_some env a ha o h1 (in_range henv ha h1), hash_some env b hb p h2 (in_range henv hb h2)]
    simp only [Except.ok.injEq, HashKey.ints.injEq, List.cons.injEq, and_true]
    constructor
    · rintro ⟨e1, e2, e3⟩; omega
    · intro e; rw [e]; exact ⟨rfl, rfl, rfl⟩
  · have hv : TM.Valid { a with fold := f } := by
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, _, a10⟩ := ha
      exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, hf, a10⟩
    cases h : a.utcoffsetC env with
    | error e =>
      have h0 : (if a.fold ≠ 0 then a.fold0 else a).utcoffsetC env = .error e := by split <;> exact h
      have h1 : (if ({ a with fold := f } : TM).fold ≠ 0 then ({ a with fold := f } : TM).fold0 else { a with fold := f }).utcoffsetC env
          = .error e := by split <;> exact h
      simp only [tmHashKeyC, h0, h1, bind, Except.bind]
    | ok o =>
      cases o with
      | none => rw [hash_none env a h, hash_none env { a with fold := f } h]; rfl
      | some o =>
        rw [hash_some env a ha o h (in_range henv ha h), hash_some env { a with fold := f } hv o h (in_range henv ha h)]
        rfl

/-- 12:00 at +01:00, and 11:00 UTC, the same moment. -/
def noon : TM := ⟨12, 0, 0, 0, 0, some ⟨1, .timezone ⟨0, 3600, 0⟩ none⟩⟩
def eleven : TM := ⟨11, 0, 0, 0, 0, some ⟨2, .timezone ⟨0, 0, 0⟩ (some "X")⟩⟩

theorem noon_valid : noon.Valid := ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
  Or.inl rfl, by simp [noon, OptTzOk, Tz.Ok, Delta.Valid, MAX_DELTA_DAYS, Delta.toUs]⟩
theorem eleven_valid : eleven.Valid := ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
  Or.inl rfl, by simp [eleven, OptTzOk, Tz.Ok, Delta.Valid, MAX_DELTA_DAYS, Delta.toUs]⟩

theorem same {hash : TzEnv → TM → Py HashKey} (h : TimeHashOf hash) : hash emptyEnv noon = hash emptyEnv eleven :=
  ((h emptyEnv noon emptyEnv_valid noon_valid).2.2.2.1 eleven ⟨0, 3600, 0⟩ ⟨0, 0, 0⟩ eleven_valid (by decide) (by decide)).2 (by decide)

/-- The packed fields with the offset ignored (the review's), the offset added, one key for every time. -/
theorem fields_wrong : ¬ TimeHashOf (fun _ t => .ok (.bytes (timeData t))) := fun h => absurd (same h) (by decide)
theorem added_wrong : ¬ TimeHashOf (fun env t => do
    match ← t.utcoffsetC env with
    | none => return .bytes (timeData t)
    | some o => return (← (← newDeltaNormC 0 (t.h * 3600 + t.mi * 60 + t.s) t.us).addC o).hashKey) :=
  fun h => absurd (same h) (by decide)
theorem oneKey_wrong : ¬ TimeHashOf (fun _ _ => .ok (.ints [0, 0, 0])) := fun h =>
  absurd (((h emptyEnv noon emptyEnv_valid noon_valid).2.2.2.1 { noon with s := 1 } ⟨0, 3600, 0⟩ ⟨0, 3600, 0⟩
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, Or.inl rfl, noon_valid.2.2.2.2.2.2.2.2.2⟩
    (by decide) (by decide)).1 rfl) (by decide)
/-- `fold` counted. -/
theorem fold_wrong : ¬ TimeHashOf (fun env t => tmHashKeyC env { t with s := t.s + t.fold }) := fun h =>
  absurd ((h emptyEnv noon emptyEnv_valid noon_valid).2.2.2.2 1 (.inr rfl)) (by decide)

/-! ### `time.__hash__`, Lib/_pydatetime.py:1578-1597 -/

/-- `hash(t)` of `_pydatetime`. An exception of `utcoffset()` passes. Without an offset, or with a zero one,
the 6 bytes hour, minute, second and microsecond. With another offset `o` that is a whole number of
minutes, let `m` be the minutes `hour:minute - o`: for a time of the same day the 6 bytes of the
time `m // 60 : m % 60` with the seconds and microseconds, else the tuple
`(m // 60, m % 60, second, microsecond)`. With an `o` that is not, the failed `assert`. `fold` never
counts. -/
def TimeHashPyOf (hash : TzEnv → TM → Py HashKey) : Prop :=
  ∀ (env : TzEnv) (a : TM), a.Valid →
    let bytes := fun h mi : Int => HashKey.bytes
      [h.toNat, mi.toNat, a.s.toNat, a.us.toNat / 65536, a.us.toNat / 256 % 256, a.us.toNat % 256]
    (∀ e, a.utcoffsetPy env = .error e → hash env a = .error e) ∧
    (a.utcoffsetPy env = .ok none → hash env a = .ok (bytes a.h a.mi)) ∧
    (∀ o, a.utcoffsetPy env = .ok (some o) → o.toUs = 0 → hash env a = .ok (bytes a.h a.mi)) ∧
    (∀ (o : Delta) (k : Int), a.utcoffsetPy env = .ok (some o) → o.toUs = k * 60000000 → k ≠ 0 →
      let m := a.h * 60 + a.mi - k
      hash env a = .ok (if 0 ≤ m ∧ m < 1440 then bytes (m / 60) (m % 60) else .ints [m / 60, m % 60, a.s, a.us])) ∧
    (∀ o, a.utcoffsetPy env = .ok (some o) → o.toUs % 60000000 ≠ 0 →
      hash env a = .error (.assertionError "whole minute")) ∧
    (∀ f, (f = 0 ∨ f = 1) → hash env { a with fold := f } = hash env a)

def TimeHashPy : Prop := TimeHashPyOf tmHashKeyPy

/-- The result written over `a`, whatever its fold. -/
def pyKey (a : TM) : Py (Option Delta) → Py HashKey
  | .error e => .error e
  | .ok none => .ok (.bytes (timeData a))
  | .ok (some o) =>
    if o.toUs = 0 then .ok (.bytes (timeData a))
    else
      let x := (a.h * 3600 + a.mi * 60) * 1000000 - o.toUs
      if x % 3600000000 % 60000000 ≠ 0 then .error (.assertionError "whole minute")
      else if 0 ≤ x / 3600000000 ∧ x / 3600000000 < 24 then
        .ok (.bytes (timeData ⟨x / 3600000000, x % 3600000000 / 60000000, a.s, a.us, 0, none⟩))
      else .ok (.ints [x / 3600000000, x % 3600000000 / 60000000, a.s, a.us])

theorem py_key (env : TzEnv) (a : TM) : tmHashKeyPy env a = pyKey a (a.utcoffsetPy env) := by
  have h0 : (if a.fold ≠ 0 then a.fold0 else a).utcoffsetPy env = a.utcoffsetPy env := by split <;> rfl
  have hd : timeData (if a.fold ≠ 0 then a.fold0 else a) = timeData a := by split <;> rfl
  unfold tmHashKeyPy
  simp only [h0, hd, bind, Except.bind]
  cases a.utcoffsetPy env with
  | error e => rfl
  | ok o =>
    cases o with
    | none => rfl
    | some o =>
      simp only [pyKey, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

theorem timeHashPy_proven : TimeHashPy := by
  intro env a ha bytes
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, _, _⟩ := ha
  have x1 : (a.us / 65536).toNat = a.us.toNat / 65536 := by omega
  have x2 : (a.us / 256 % 256).toNat = a.us.toNat / 256 % 256 := by omega
  have x3 : (a.us % 256).toNat = a.us.toNat % 256 := by omega
  have key : ∀ r, a.utcoffsetPy env = r → tmHashKeyPy env a = pyKey a r := fun r h => h ▸ py_key env a
  refine ⟨fun e h => by rw [key _ h]; rfl, fun h => ?_, fun o h h0 => ?_, fun o k h h0 hk => ?_, fun o h h0 => ?_, fun f _ => ?_⟩
  · rw [key _ h]; simp only [pyKey, timeData, x1, x2, x3, bytes]
  · rw [key _ h]; simp only [pyKey, h0, ite_true, timeData, x1, x2, x3, bytes]
  · rw [key _ h]
    simp only [pyKey]
    have e1 : ((a.h * 3600 + a.mi * 60) * 1000000 - o.toUs) / 3600000000 = (a.h * 60 + a.mi - k) / 60 := by omega
    have e2 : ((a.h * 3600 + a.mi * 60) * 1000000 - o.toUs) % 3600000000 / 60000000 = (a.h * 60 + a.mi - k) % 60 := by omega
    rw [if_neg (by omega), if_neg (by omega), e1, e2]
    by_cases hm : 0 ≤ a.h * 60 + a.mi - k ∧ a.h * 60 + a.mi - k < 1440
    · rw [if_pos hm, if_pos (by omega)]
      simp only [timeData, x1, x2, x3, bytes]
    · rw [if_neg hm, if_neg (by omega)]
  · rw [key _ h]
    simp only [pyKey]
    rw [if_neg (by omega), if_pos (by omega)]
  · rw [py_key, py_key env a]; rfl

theorem noonPy {hash : TzEnv → TM → Py HashKey} (h : TimeHashPyOf hash) :
    hash emptyEnv noon = .ok (.bytes [11, 0, 0, 0, 0, 0]) :=
  (h emptyEnv noon noon_valid).2.2.2.1 ⟨0, 3600, 0⟩ 60 (by decide) (by decide) (by decide)

/-- Always the failed `assert` (the review's), the local time with the offset ignored, the offset added. -/
theorem assert_wrong : ¬ TimeHashPyOf (fun _ _ => .error (.assertionError "whole minute")) := fun h =>
  absurd (noonPy h) (by decide)
theorem local_wrong : ¬ TimeHashPyOf (fun _ t => .ok (.bytes (timeData t))) := fun h =>
  absurd (noonPy h) (by decide)
/-- The tuple also for a time of the same day. -/
theorem tuple_wrong : ¬ TimeHashPyOf (fun env t => do
    match ← t.utcoffsetPy env with
    | none => return .bytes (timeData t)
    | some o =>
      let x := (t.h * 3600 + t.mi * 60) * 1000000 - o.toUs
      return .ints [x / 3600000000, x % 3600000000 / 60000000, t.s, t.us]) := fun h =>
  absurd (noonPy h) (by decide)

end PyLean.Datetime.HashMend

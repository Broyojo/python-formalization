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

end PyLean.Datetime.HashMend

import PyLean.CoreLibs.Rand.MtObjects

/-!
The statements of `MtWords.lean` and `MtObjects.lean` leave no choice: `x_unique` says that a function that satisfies one is
the mirror, on every input and in every world. So a wrong function is rejected by one input on which it differs from the
mirror; here are at least three for each row, most of them ones that the earlier statements about the row let through.
-/

namespace PyLean.CoreLibs.Rand

open PyLean PyLean.Binary64
open PyLean.MathInt (Eff Warn Conv conv_total)

section
variable {σ : Type}

/-! ### Uniqueness -/

theorem tempered_det {y z z' : UInt32} (h : Tempered y z) (h' : Tempered y z') : z = z' := by
  obtain ⟨_, _, _, rfl, rfl, rfl, rfl⟩ := h
  obtain ⟨_, _, _, rfl, rfl, rfl, rfl⟩ := h'
  rfl

theorem recurrence_det {x x' : Nat → UInt32} (h : Recurrence x) (h' : Recurrence x') (h0 : ∀ k, k < 624 → x k = x' k) :
    ∀ k, k < 1248 → x k = x' k := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro hk
    by_cases hl : k < 624
    · exact h0 k hl
    · have e := h (k - 624) (by omega)
      have e' := h' (k - 624) (by omega)
      dsimp only at e e'
      rw [show k - 624 + 624 = k by omega] at e e'
      rw [e, e', ih (k - 624) (by omega) (by omega), ih (k - 624 + 1) (by omega) (by omega),
        ih (k - 624 + 397) (by omega) (by omega)]

theorem genrand_unique {f : State → UInt32 × State} (h : GenrandIs f) {s : State} (hs : s.WF) : f s = genrand s := by
  have a := h s hs
  have b := genrandWord_proven s hs
  by_cases hi : s.index < 624
  · obtain ⟨a1, a2⟩ := a.1 hi
    obtain ⟨b1, b2⟩ := b.1 hi
    exact Prod.ext (tempered_det a1 b1) (a2.trans b2.symm)
  · have hi : s.index = 624 := by have := hs.2; unfold N at this; omega
    obtain ⟨a1, a2, a3, a4⟩ := a.2 hi
    obtain ⟨b1, b2, b3, b4⟩ := b.2 hi
    have hx := recurrence_det a3 b3 (fun k hk => by simp only [if_pos hk])
    have hm : (f s).2.mt = (genrand s).2.mt := arr_ext a2 b2 fun i hi => by
      have := hx (i + 624) (by unfold N at hi; omega)
      simpa only [if_neg (show ¬ i + 624 < 624 by omega), Nat.add_sub_cancel] using this
    rw [hm] at a4
    exact Prod.ext (tempered_det a4 b4) (state_ext hm (a1.trans b1.symm))

theorem keyRounds_det {key : Array UInt32} {steps : Nat} {u u' : Nat → UInt32} (hs : 624 ≤ steps) (h : KeyRounds key steps u)
    (h' : KeyRounds key steps u') : ∀ n, n < steps + 1247 → u n = u' n := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro hn
    by_cases h0 : n = 0
    · subst h0; exact h.1.trans h'.1.symm
    by_cases h1 : n < 624
    · rw [h.2.1 n (by omega) h1, h'.2.1 n (by omega) h1, ih (n - 1) (by omega) (by omega)]
    obtain ⟨t, rfl⟩ : ∃ t, n = 624 + t := ⟨n - 624, by omega⟩
    by_cases h2 : t < steps
    · have e := h.2.2.1 t h2
      have e' := h'.2.2.1 t h2
      dsimp only at e e'
      rw [e, e', ih (t + 1) (by omega) (by omega), ih (if t = 0 then 0 else 623 + t) (by split <;> omega) (by split <;> omega)]
    · have e := h.2.2.2 t (by omega) (by omega)
      have e' := h'.2.2.2 t (by omega) (by omega)
      dsimp only at e e'
      rw [e, e', ih (t + 1) (by omega) (by omega), ih (623 + t) (by omega) (by omega)]

theorem initByArray_unique {f : State → Array UInt32 → State} (h : InitByArrayIs f) {self : State} {key : Array UInt32}
    (hs : self.mt.size = 624) (hk : 0 < key.size) : f self key = initByArray self key := by
  obtain ⟨u, a, a1, a2, a3, a4⟩ := h self key hs hk
  obtain ⟨u', b, b1, b2, b3, b4⟩ := initByArrayWords_proven self key hs hk
  refine state_ext (arr_ext a2 b2 fun i hi => ?_) (a1.trans b1.symm)
  have hi : i < 624 := hi
  by_cases h0 : i = 0
  · subst h0; exact a3.trans b3.symm
  obtain ⟨t, h1, h2, h3⟩ : ∃ t, max 624 key.size ≤ t ∧ t < max 624 key.size + 623 ∧ t % 623 + 1 = i :=
    ⟨max 624 key.size + (i - 1 + 623 - max 624 key.size % 623) % 623, by omega, by omega, by omega⟩
  rw [← h3, a4 t h1 h2, b4 t h1 h2]
  exact keyRounds_det (by omega) a b _ (by omega)

theorem random_unique {f : State → F64 × State} (h : RandomIs f) (s : State) : f s = randomF64 s :=
  Prod.ext ((h s).2.2.2.2.2.trans (randomDouble_proven s).2.2.2.2.2.symm) ((h s).2.1.trans (randomDouble_proven s).2.1.symm)

theorem getrandbits_unique {f : (Nat → Bool) → Nat → State → Py Nat × State} (h : GetrandbitsIs f) (m : Nat → Bool) {k : Nat}
    (hk : k < 2 ^ 64) (s : State) : f m k s = getrandbitsImpl m k s := by
  obtain ⟨a1, a2, a3, a4⟩ := h m k s hk
  obtain ⟨b1, b2, b3, b4⟩ := getrandbitsBits_proven m k s hk
  by_cases h0 : k = 0
  · exact (a1 h0).trans (b1 h0).symm
  by_cases h1 : k ≤ 32
  · exact (a2 (by omega) h1).trans (b2 (by omega) h1).symm
  cases hm : m (4 * ((k - 1) / 32 + 1))
  · exact (a3 (by omega) hm).trans (b3 (by omega) hm).symm
  · exact (a4 (by omega) hm).trans (b4 (by omega) hm).symm

theorem clockOut_det {W : RWorld σ} {s : State × σ} {R R' : Py Unit × (State × σ)} (h : ClockOut W s R)
    (h' : ClockOut W s R') : R = R' := by
  rcases h1 : W.time s.2 with ⟨e | now, w1⟩
  · exact (h.1 e w1 h1).trans (h'.1 e w1 h1).symm
  · rcases h2 : W.monotonic w1 with ⟨e | mono, w2⟩
    · exact ((h.2 now w1 h1).1 e w2 h2).trans ((h'.2 now w1 h1).1 e w2 h2).symm
    · exact ((h.2 now w1 h1).2 mono w2 h2).trans ((h'.2 now w1 h1).2 mono w2 h2).symm

theorem wordsOut_det {W : RWorld σ} {n : Nat} {s : State × σ} {R R' : Py Unit × (State × σ)} (h : WordsOut W n s R)
    (h' : WordsOut W n s R') : R = R' := by
  cases hm : W.malloc (4 * (seedWords n).size) s.2
  · exact (h.1 hm).trans (h'.1 hm).symm
  · exact (h.2 hm).trans (h'.2 hm).symm

theorem seedOut_det {W : RWorld σ} {arg : SArg (State × σ)} {s : State × σ} {R R' : Py Unit × (State × σ)}
    (h : SeedOut W arg s R) (h' : SeedOut W arg s R') : R = R' := by
  obtain ⟨a, b, c⟩ := h
  obtain ⟨a', b', c'⟩ := h'
  have key : arg = .null ∨ arg = .none → R = R' := fun hn => by
    rcases hu : W.urandom s.2 with ⟨e | k, w⟩
    · exact clockOut_det ((a hn).2 e w hu) ((a' hn).2 e w hu)
    · exact ((a hn).1 k w hu).trans ((a' hn).1 k w hu).symm
  cases arg with
  | null => exact key (.inl rfl)
  | none => exact key (.inr rfl)
  | int n => exact wordsOut_det (b n (.inl rfl)) (b' n (.inl rfl))
  | sub n => exact wordsOut_det (b n (.inr rfl)) (b' n (.inr rfl))
  | other hash =>
    rcases hh : hash s with ⟨e | v, s'⟩
    · exact ((c hash rfl).1 e s' hh).trans ((c' hash rfl).1 e s' hh).symm
    · exact wordsOut_det ((c hash rfl).2 v s' hh) ((c' hash rfl).2 v s' hh)

theorem timePid_unique {f : {σ : Type} → RWorld σ → Eff (State × σ) Unit} (h : SeedTimePidIs f) (W : RWorld σ)
    (s : State × σ) : f W s = timePidE W s := clockOut_det (h σ W s) (seedTimePidBody_proven σ W s)

theorem seed_unique {f : {σ : Type} → RWorld σ → SArg (State × σ) → Eff (State × σ) Unit} (h : SeedIs f) (W : RWorld σ)
    (arg : SArg (State × σ)) (s : State × σ) : f W arg s = seedE W arg s := seedOut_det (h σ W arg s) (seedBody_proven σ W arg s)

theorem seedMethod_unique {f : {σ : Type} → RWorld σ → List (SArg (State × σ)) → Eff (State × σ) Unit} (h : SeedMethodIs f)
    (W : RWorld σ) (args : List (SArg (State × σ))) (s : State × σ) : f W args s = seedMethodE W args s := by
  by_cases hl : args.length ≤ 1
  · exact seedOut_det ((h σ W args s).1 hl) ((seedMethodBody_proven σ W args s).1 hl)
  · exact ((h σ W args s).2 (by omega)).trans ((seedMethodBody_proven σ W args s).2 (by omega)).symm

theorem init_unique {f : {σ : Type} → RWorld σ → Bool → Nat → List (SArg (State × σ)) → Eff (State × σ) Unit} (h : InitIs f)
    (W : RWorld σ) (o : Bool) (k : Nat) (args : List (SArg (State × σ))) (s : State × σ) :
    f W o k args s = initE W o k args s := by
  obtain ⟨a, b⟩ := h σ W o k args s
  obtain ⟨a', b'⟩ := initBody_proven σ W o k args s
  by_cases hk : o = true ∨ k = 0
  · by_cases hl : args.length ≤ 1
    · exact seedOut_det ((b hk).1 hl) ((b' hk).1 hl)
    · exact ((b hk).2 (by omega)).trans ((b' hk).2 (by omega)).symm
  · have ho : o = false := by cases o <;> simp_all
    exact (a ho (by omega)).trans (a' ho (by omega)).symm

/-- An item of the state is a word or fails, and all are words or one is the first to fail. -/
theorem word_cases (x : PObj σ) : (∃ n : Nat, HasInt x n ∧ n < 2 ^ 64) ∨ ∃ e, WordFails x e := by
  have int : ∀ n : Int, HasInt x n → (∃ n : Nat, HasInt x n ∧ n < 2 ^ 64) ∨ ∃ e, WordFails x e := by
    intro n h
    by_cases h1 : n < 0
    · exact .inr ⟨_, .inr (.inl ⟨n, h, h1, rfl⟩)⟩
    by_cases h2 : 2 ^ 64 ≤ n
    · exact .inr ⟨_, .inr (.inr ⟨n, h, h2, rfl⟩)⟩
    · refine .inl ⟨n.toNat, ?_, by omega⟩
      rw [Int.toNat_of_nonneg (by omega)]; exact h
  cases x with
  | int n => exact int n (.inl rfl)
  | sub fq n => exact int n (.inr ⟨fq, rfl⟩)
  | _ => exact .inr ⟨_, .inl ⟨fun n h => (by rcases h with h | ⟨_, h⟩ <;> cases h), rfl⟩⟩

theorem first_fails (P : Nat → Prop) : ∀ n, (∀ i, i < n → P i) ∨ ∃ i, i < n ∧ (∀ j, j < i → P j) ∧ ¬ P i
  | 0 => .inl fun i h => absurd h (by omega)
  | n + 1 => by
    rcases first_fails P n with h | ⟨i, h1, h2, h3⟩
    · by_cases hn : P n
      · exact .inl fun i hi => by
          by_cases e : i = n
          · rw [e]; exact hn
          · exact h i (by omega)
      · exact .inr ⟨n, by omega, h, hn⟩
    · exact .inr ⟨i, by omega, h2, h3⟩

theorem setstate_unique {f : {σ : Type} → RWorld σ → TupleArg (State × σ) → Eff (State × σ) Unit} (h : SetstateIs f)
    (W : RWorld σ) (arg : TupleArg (State × σ)) (s : State × σ) : f W arg s = setstateE W arg s := by
  obtain ⟨a, b⟩ := h σ W s
  obtain ⟨a', b'⟩ := setstateBody_proven σ W s
  cases arg with
  | notTuple => exact a.trans a'.symm
  | tuple xs =>
    by_cases hl : xs.length = 625
    · obtain ⟨c, d⟩ := (b xs).2 hl
      obtain ⟨c', d'⟩ := (b' xs).2 hl
      rcases first_fails (fun i => ∃ n : Nat, HasInt (xs.getD i .none) n ∧ n < 2 ^ 64) 624 with hw | ⟨i, hi, hj, hn⟩
      · have hw' : ∀ i, ∃ n : Nat, i < 624 → HasInt (xs.getD i .none) n ∧ n < 2 ^ 64 := fun i => by
          by_cases hi : i < 624
          · obtain ⟨n, hn⟩ := hw i hi; exact ⟨n, fun _ => hn⟩
          · exact ⟨0, fun h => absurd h hi⟩
        obtain ⟨w, hw⟩ := Classical.axiomOfChoice hw'
        obtain ⟨r, s', hc⟩ := conv_total W.warn (xs.getD 624 .none) s
        have q := d w hw r s' hc
        have q' := d' w hw r s' hc
        rcases r with e | n
        · exact (q.1 e rfl).trans (q'.1 e rfl).symm
        · have q := q.2 n rfl
          have q' := q'.2 n rfl
          by_cases h1 : n < -2 ^ 63 ∨ 2 ^ 63 ≤ n
          · exact (q.1 h1).trans (q'.1 h1).symm
          by_cases h2 : n < 0 ∨ 624 < n
          · exact (q.2.1 (by omega) (by omega) h2).trans (q'.2.1 (by omega) (by omega) h2).symm
          · exact (q.2.2 (by omega) (by omega)).trans (q'.2.2 (by omega) (by omega)).symm
      · rcases word_cases (xs.getD i .none) with h | ⟨e, he⟩
        · exact absurd h hn
        · exact (c i e hi hj he).trans (c' i e hi hj he).symm
    · exact ((b xs).1 hl).trans ((b' xs).1 hl).symm

theorem getrandbitsObj_unique {f : {σ : Type} → RWorld σ → PObj (State × σ) → Eff (State × σ) Nat} (h : GetrandbitsObjIs f)
    (W : RWorld σ) (k : PObj (State × σ)) (s : State × σ) : f W k s = getrandbitsE W k s := by
  obtain ⟨r, s', hc⟩ := conv_total W.warn k s
  have a := h σ W k s r s' hc
  have b := getrandbitsBody_proven σ W k s r s' hc
  rcases r with e | n
  · exact (a.1 e rfl).trans (b.1 e rfl).symm
  · have a := a.2 n rfl
    have b := b.2 n rfl
    by_cases h1 : n < 0
    · exact (a.1 h1).trans (b.1 h1).symm
    by_cases h2 : 2 ^ 64 ≤ n
    · exact (a.2.1 h2).trans (b.2.1 h2).symm
    · exact (a.2.2 (by omega) (by omega)).trans (b.2.2 (by omega) (by omega)).symm

end

/-! ### Wrong functions -/

section
variable {σ : Type}

/-- 624 words 1, and `index`. -/
def ones (index : Nat) : State := { mt := Array.replicate 624 1, index }

theorem ones_size (i : Nat) : (ones i).mt.size = 624 := Array.size_replicate

theorem ones_wf {i : Nat} (h : i ≤ 624) : (ones i).WF := ⟨by simp [ones, N], h⟩

theorem genrand_reject {f : State → UInt32 × State} (i : Nat) (hi : i ≤ 624) (hne : f (ones i) ≠ genrand (ones i)) :
    ¬ GenrandIs f := fun h => hne (genrand_unique h (ones_wf hi))

/-- The word as it is in the array, without the tempering. -/
def genrandRaw (s : State) : UInt32 × State :=
  let s := if s.index ≥ N then { mt := regenerate s.mt, index := 0 } else s
  (rd s.mt s.index, { s with index := s.index + 1 })
/-- The last step of the tempering is left out. -/
def genrandShort (s : State) : UInt32 × State :=
  let r := genrandRaw s
  let y := r.1 ^^^ (r.1 >>> 11)
  let y := y ^^^ ((y <<< 7) &&& 0x9d2c5680)
  (y ^^^ ((y <<< 15) &&& 0xefc60000), r.2)
/-- `index` stays. -/
def genrandStuck (s : State) : UInt32 × State := ((genrand s).1, s)
/-- The refill comes one word early. -/
def genrandEarly (s : State) : UInt32 × State :=
  if s.index ≥ 623 then genrand { s with index := 624 } else genrand s
/-- No refill: the old words are used again. -/
def genrandWrap (s : State) : UInt32 × State := genrand { s with index := s.index % 624 }

theorem genrand_wrong : ¬ GenrandIs genrandRaw ∧ ¬ GenrandIs genrandShort ∧ ¬ GenrandIs genrandStuck ∧
    ¬ GenrandIs genrandEarly ∧ ¬ GenrandIs genrandWrap :=
  ⟨genrand_reject 0 (by omega) fun h => absurd (congrArg Prod.fst h) (by decide +kernel),
   genrand_reject 0 (by omega) fun h => absurd (congrArg Prod.fst h) (by decide +kernel),
   genrand_reject 0 (by omega) fun h => absurd (congrArg (·.2.index) h) (by decide +kernel),
   genrand_reject 623 (by omega) fun h => absurd (congrArg (·.2.index) h) (by decide +kernel),
   genrand_reject 624 (by omega) fun h => absurd (congrArg Prod.fst h) (by decide +kernel)⟩

/-! The kernel cannot run `init_by_array` on arrays, so its words are computed from `KeyRounds`, with a queue for the last
623 words, each of them evaluated when it is made. -/

/-- `k x`, with `x` evaluated first. -/
def force {α : Type} (x : Nat) (k : Nat → α) : α := Nat.rec (k 0) (fun n _ => k (Nat.succ n)) x

theorem force_eq {α : Type} (x : Nat) (k : Nat → α) : force x k = k x := by cases x <;> rfl

/-- Round `t`: the new word from the last one and from the one 623 rounds older. -/
def roundWord (key : Array UInt32) (steps t p o : Nat) : Nat :=
  let p := UInt32.ofNat p
  if t < steps then
    ((UInt32.ofNat o ^^^ ((p ^^^ (p >>> 30)) * 1664525)) + rd key (t % key.size) + (t % key.size).toUInt32).toNat
  else ((UInt32.ofNat o ^^^ ((p ^^^ (p >>> 30)) * 1566083941)) - (t % 623 + 1).toUInt32).toNat

def runRounds (key : Array UInt32) (steps : Nat) : Nat → Nat → List Nat → List Nat → Nat → Nat
  | 0, _, _, _, p => p
  | n + 1, t, o :: front, back, p => force (roundWord key steps t p o) fun v => runRounds key steps n (t + 1) front (v :: back) v
  | n + 1, t, [], back, p =>
    match back.reverse with
    | o :: front => force (roundWord key steps t p o) fun v => runRounds key steps n (t + 1) front [v] v
    | [] => 0

/-- The words 1 to 623 of `init_genrand(19650218)`, the last one first. -/
def runInit : Nat → Nat → Nat → List Nat → List Nat
  | 0, _, _, acc => acc
  | n + 1, i, p, acc =>
    force ((1812433253 : UInt32) * (UInt32.ofNat p ^^^ (UInt32.ofNat p >>> 30)) + i.toUInt32).toNat fun v =>
      runInit n (i + 1) v (v :: acc)

/-- The last word that `init_by_array` writes, but for word 0. -/
def lastWord (key : Array UInt32) : Nat :=
  runRounds key (max 624 key.size) (max 624 key.size + 623) 0 (runInit 623 1 19650218 []).reverse [] 19650218

theorem runInit_eq {key : Array UInt32} {steps : Nat} {u : Nat → UInt32} (hu : KeyRounds key steps u) :
    ∀ (n i : Nat) (acc : List Nat), 1 ≤ i → i + n = 624 →
      (runInit n i (u (i - 1)).toNat acc).reverse = acc.reverse ++ (List.range n).map fun d => (u (i + d)).toNat
  | 0, i, acc, _, _ => by simp [runInit]
  | n + 1, i, acc, h1, h2 => by
    have e := hu.2.1 i h1 (by omega)
    have ih := runInit_eq hu n (i + 1) ((u i).toNat :: acc) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at ih
    simp only [runInit, force_eq, UInt32.ofNat_toNat]
    rw [← e, ih, List.range_succ_eq_map]
    simp only [List.reverse_cons, List.append_assoc, List.map_cons, List.map_map, Nat.add_zero, List.cons_append,
      List.nil_append, Function.comp_def, Nat.succ_eq_add_one]
    congr 3
    funext d
    rw [show i + 1 + d = i + (d + 1) by omega]

theorem roundWord_eq {key : Array UInt32} {steps : Nat} {u : Nat → UInt32} (hu : KeyRounds key steps u) {t : Nat}
    (ht : t < steps + 623) (hs : 0 < steps) :
    roundWord key steps t (u (if t = 0 then 0 else 623 + t)).toNat (u (t + 1)).toNat = (u (624 + t)).toNat := by
  unfold roundWord
  simp only [UInt32.ofNat_toNat]
  by_cases h : t < steps
  · rw [if_pos h, hu.2.2.1 t h]
  · rw [if_neg h, hu.2.2.2 t (by omega) ht, if_neg (by omega)]

theorem runRounds_eq {key : Array UInt32} {steps : Nat} {u : Nat → UInt32} (hu : KeyRounds key steps u) (hs : 0 < steps) :
    ∀ (n t : Nat) (front back : List Nat), t + n = steps + 623 →
      front ++ back.reverse = (List.range 623).map (fun d => (u (t + 1 + d)).toNat) →
      runRounds key steps n t front back (u (if t = 0 then 0 else 623 + t)).toNat =
        (u (if steps + 623 = 0 then 0 else 623 + (steps + 623))).toNat
  | 0, t, _, _, h, _ => by
    have : t = steps + 623 := by omega
    subst this; simp only [runRounds]
  | n + 1, t, front, back, h, hq => by
    have step : ∀ (o : Nat) (front back : List Nat),
        o :: (front ++ back.reverse) = (List.range 623).map (fun d => (u (t + 1 + d)).toNat) →
        force (roundWord key steps t (u (if t = 0 then 0 else 623 + t)).toNat o)
          (fun v => runRounds key steps n (t + 1) front (v :: back) v) =
          (u (if steps + 623 = 0 then 0 else 623 + (steps + 623))).toNat := by
      intro o front back hq
      rw [List.range_succ_eq_map (n := 622), List.map_cons, List.map_map] at hq
      obtain ⟨h1, h2⟩ := List.cons.inj hq
      rw [force_eq, h1, Nat.add_zero, roundWord_eq hu (by omega) hs]
      have ih := runRounds_eq hu hs n (t + 1) front ((u (624 + t)).toNat :: back) (by omega) (by
        rw [List.reverse_cons, ← List.append_assoc, h2, List.range_succ (n := 622), List.map_append]
        refine congr (congrArg _ ?_) ?_
        · apply List.map_congr_left
          intro d _
          simp only [Function.comp, Nat.succ_eq_add_one]
          rw [show t + 1 + (d + 1) = t + 1 + 1 + d by omega]
        · simp only [List.map_cons, List.map_nil]
          rw [show t + 1 + 1 + 622 = 624 + t by omega])
      rw [if_neg (by omega), show 623 + (t + 1) = 624 + t by omega] at ih
      exact ih
    cases front with
    | cons o front => exact step o front back hq
    | nil =>
      simp only [runRounds]
      rw [List.nil_append] at hq
      cases hb : back.reverse with
      | nil => rw [hb] at hq; exact absurd (congrArg List.length hq) (by simp only [List.length_nil, List.length_map, List.length_range]; omega)
      | cons o front => rw [hb] at hq; exact step o front [] (by simpa using hq)

/-- The slot written last, and its word. -/
theorem lastWord_eq (self : State) (key : Array UInt32) (hs : self.mt.size = 624) (hk : 0 < key.size) :
    (rd (initByArray self key).mt ((max 624 key.size + 622) % 623 + 1)).toNat = lastWord key := by
  obtain ⟨u, hu, _, _, _, h⟩ := initByArrayWords_proven self key hs hk
  rw [h _ (by omega) (by omega)]
  have hi := runInit_eq hu 623 1 [] (by omega) (by omega)
  have h0 : (u 0).toNat = 19650218 := by rw [hu.1]; rfl
  rw [Nat.sub_self, h0, List.reverse_nil, List.nil_append] at hi
  have hr := runRounds_eq hu (by omega) (max 624 key.size + 623) 0 (runInit 623 1 19650218 []).reverse [] (by omega)
    (by rw [List.reverse_nil, List.append_nil, hi])
  rw [show (if 0 = 0 then 0 else 623 + 0) = 0 from rfl, h0, if_neg (by omega)] at hr
  unfold lastWord
  rw [show 624 + (max 624 key.size + 622) = 623 + (max 624 key.size + 623) by omega]
  exact hr.symm

theorem lastWord_of {f : State → Array UInt32 → State} (h : InitByArrayIs f) (key : Array UInt32) (hk : 0 < key.size) (i : Nat)
    (hi : (max 624 key.size + 622) % 623 + 1 = i) : (rd (f (ones 0) key).mt i).toNat = lastWord key := by
  subst hi
  rw [initByArray_unique h (ones_size 0) hk]
  exact lastWord_eq _ _ (ones_size 0) hk

/-- A function that does with `key` what `init_by_array` does with `key'`. -/
theorem init_reject {f : State → Array UInt32 → State} (key key' : Array UInt32) (hk : 0 < key.size) (hk' : 0 < key'.size)
    (hf : f (ones 0) key = initByArray (ones 0) key') (hm : max 624 key'.size = max 624 key.size)
    (hne : lastWord key' ≠ lastWord key) : ¬ InitByArrayIs f := fun h => hne (by
  rw [← lastWord_of h key hk _ rfl, hf, ← hm]
  exact (lastWord_eq _ _ (ones_size 0) hk').symm)

/-- The key is ignored: one state for all seeds. -/
def initConst (self : State) (_ : Array UInt32) : State := initByArray self #[0]
/-- `init_key[0]` in every round. -/
def initFirstWord (self : State) (key : Array UInt32) : State := initByArray self #[rd key 0]
/-- `+ (uint32_t)j` is left out: word `j` counts for `init_key[j] - j`. -/
def initNoJ (self : State) (key : Array UInt32) : State := initByArray self (key.mapIdx fun j w => w - j.toUInt32)
/-- The words of the key are taken from the last to the first. -/
def initReversed (self : State) (key : Array UInt32) : State := initByArray self key.reverse
/-- No loop at all: `init_genrand` alone, then word 0. -/
def initNoLoops (self : State) (_ : Array UInt32) : State :=
  { mt := wr (initGenrand self 19650218).mt 0 0x80000000, index := N }

theorem initNoLoops_word {self : State} (hs : self.mt.size = N) (key : Array UInt32) : rd (initNoLoops self key).mt 1 =
    (1812433253 : UInt32) * ((19650218 : UInt32) ^^^ ((19650218 : UInt32) >>> 30)) + 1 := by
  obtain ⟨_, _, h2, h3⟩ := initGenrandRecurrence_proven self 19650218 hs
  have h3 := h3 1 (Nat.le_refl 1) (by decide)
  rw [Nat.sub_self, h2] at h3
  simp only [initNoLoops]
  generalize (initGenrand self 19650218).mt = a at h3 ⊢
  rw [rd_wr_ne _ _ (by decide), h3]
  rfl

theorem initNoLoops_wrong : ¬ InitByArrayIs initNoLoops := fun h => by
  have h1 := lastWord_of h #[1] (by decide) 1 (by decide +kernel)
  have h2 := initNoLoops_word (self := ones 0) (by unfold N; exact ones_size 0) #[1]
  exact absurd ((congrArg UInt32.toNat h2).symm.trans h1) (by decide +kernel)

theorem initByArray_wrong : ¬ InitByArrayIs initConst ∧ ¬ InitByArrayIs initFirstWord ∧ ¬ InitByArrayIs initNoJ ∧
    ¬ InitByArrayIs initReversed ∧ ¬ InitByArrayIs initNoLoops :=
  ⟨init_reject #[1] #[0] (by decide) (by decide) (congrArg (initByArray (ones 0)) (by decide +kernel)) (by decide +kernel) (by decide +kernel),
   init_reject #[1, 2] #[1] (by decide) (by decide) (congrArg (initByArray (ones 0)) (by decide +kernel)) (by decide +kernel) (by decide +kernel),
   init_reject #[1, 2] #[1, 1] (by decide) (by decide) (congrArg (initByArray (ones 0)) (by decide +kernel)) (by decide +kernel) (by decide +kernel),
   init_reject #[1, 2] #[2, 1] (by decide) (by decide) (congrArg (initByArray (ones 0)) (by decide +kernel)) (by decide +kernel) (by decide +kernel),
   initNoLoops_wrong⟩

/-! `random()` and `getrandbits` -/

/-- The words 0, 1, 2, ..., so that two draws differ. -/
def ramp : State := { mt := Array.ofFn (n := 624) fun i => i.val.toUInt32, index := 0 }

def f64 (n : Nat) : F64 := F64.ofInt (n : Int)

/-- Divided by `2^52`. -/
def random52 (s : State) : F64 × State :=
  let r := randomF64 s
  (F64.mul r.1 (f64 2), r.2)
/-- The first word gives the low bits. -/
def randomSwapped (s : State) : F64 × State :=
  let w1 := genrand s
  let w2 := genrand w1.2
  (F64.div (F64.add (F64.mul (f64 (w2.1 >>> 5).toNat) (f64 67108864)) (f64 (w1.1 >>> 6).toNat)) (f64 9007199254740992), w2.2)
/-- One word for both parts. -/
def randomOneWord (s : State) : F64 × State :=
  let w := genrand s
  (F64.div (F64.add (F64.mul (f64 (w.1 >>> 5).toNat) (f64 67108864)) (f64 (w.1 >>> 6).toNat)) (f64 9007199254740992), w.2)
/-- Always `0.0`, with two words drawn. -/
def randomZero (s : State) : F64 × State := (F64.zero false, advance 2 s)

theorem random_reject {f : State → F64 × State} (hne : (f ramp).1 ≠ (randomF64 ramp).1) : ¬ RandomIs f := fun h =>
  hne (by rw [random_unique h])

theorem random_wrong : ¬ RandomIs random52 ∧ ¬ RandomIs randomSwapped ∧ ¬ RandomIs randomOneWord ∧ ¬ RandomIs randomZero :=
  ⟨random_reject (by decide +kernel), random_reject (by decide +kernel), random_reject (by decide +kernel),
   random_reject (by decide +kernel)⟩

/-- The low bits of the last word, not the high ones. -/
def bitsLow (_ : Nat → Bool) (k : Nat) (s : State) : Py Nat × State :=
  if k = 0 then (.ok 0, s)
  else (.ok (wordsToNat (stream ((k - 1) / 32 + 1) s) % 2 ^ k), advance ((k - 1) / 32 + 1) s)
/-- The first word drawn gives the highest bits. -/
def bitsBig (m : Nat → Bool) (k : Nat) (s : State) : Py Nat × State :=
  if k ≤ 32 then getrandbitsImpl m k s
  else (.ok (wordsToNat (fillWords ((k - 1) / 32 + 1) k s).1.reverse), advance ((k - 1) / 32 + 1) s)
/-- A word is drawn for `k = 0`. -/
def bitsDraw0 (m : Nat → Bool) (k : Nat) (s : State) : Py Nat × State :=
  if k = 0 then (.ok 0, (genrand s).2) else getrandbitsImpl m k s
/-- The words are drawn before the memory is asked for. -/
def bitsLate (m : Nat → Bool) (k : Nat) (s : State) : Py Nat × State :=
  match getrandbitsImpl m k s with
  | (.error e, s) => (.error e, advance ((k - 1) / 32 + 1) s)
  | r => r
/-- One word more than needed when `k` is a multiple of 32. -/
def bitsExtra (m : Nat → Bool) (k : Nat) (s : State) : Py Nat × State :=
  let r := getrandbitsImpl m k s
  if 32 < k ∧ k % 32 = 0 then (r.1, (genrand r.2).2) else r

theorem bits_reject {f : (Nat → Bool) → Nat → State → Py Nat × State} (m : Nat → Bool) (k : Nat) (hk : k < 2 ^ 64)
    (hne : f m k ramp ≠ getrandbitsImpl m k ramp) : ¬ GetrandbitsIs f := fun h => hne (getrandbits_unique h m hk ramp)

theorem getrandbits_wrong : ¬ GetrandbitsIs bitsLow ∧ ¬ GetrandbitsIs bitsBig ∧ ¬ GetrandbitsIs bitsDraw0 ∧
    ¬ GetrandbitsIs bitsLate ∧ ¬ GetrandbitsIs bitsExtra :=
  ⟨bits_reject (fun _ => true) 40 (by decide) fun h => absurd (congrArg Prod.fst h) (by decide +kernel),
   bits_reject (fun _ => true) 64 (by decide) fun h => absurd (congrArg Prod.fst h) (by decide +kernel),
   bits_reject (fun _ => true) 0 (by decide) fun h => absurd (congrArg (·.2.index) h) (by decide +kernel),
   bits_reject (fun _ => false) 64 (by decide) fun h => absurd (congrArg (·.2.index) h) (by decide +kernel),
   bits_reject (fun _ => true) 64 (by decide) fun h => absurd (congrArg (·.2.index) h) (by decide +kernel)⟩

/-! ### Wrong entry points -/

/-- No entropy, two clocks that fail in their own way, memory for one word, and a filter that lets every warning pass. The
log says which clocks were asked. -/
def broken : RWorld (List String) where
  urandom := fun s => (.error (.named "OSError" "urandom"), s)
  time := fun s => (.error (.named "OSError" "time"), "time" :: s)
  monotonic := fun s => (.error (.named "OSError" "monotonic"), "monotonic" :: s)
  pid _ := 7
  malloc n _ := decide (n ≤ 4)
  warn _ := fun s => (.ok (), s)

/-- The clocks work. -/
def working : RWorld (List String) :=
  { broken with time := fun s => (.ok 5, "time" :: s), monotonic := fun s => (.ok 6, "monotonic" :: s) }

abbrev S0 := State × List String
def s0 : S0 := (ones 0, [])

/-- The monotonic clock is asked first. -/
def clocksSwapped (W : RWorld σ) : Eff (State × σ) Unit := timePidE { W with time := W.monotonic, monotonic := W.time }
/-- A failing monotonic clock counts as 0. -/
def clocksIgnore (W : RWorld σ) : Eff (State × σ) Unit := timePidE { W with
  monotonic := fun s => match W.monotonic s with | (.error _, s) => (.ok 0, s) | r => r }
/-- The process id is left out. -/
def clocksNoPid (W : RWorld σ) : Eff (State × σ) Unit := timePidE { W with pid := fun _ => 0 }
/-- The wall clock is used twice. -/
def clocksTwice (W : RWorld σ) : Eff (State × σ) Unit := timePidE { W with monotonic := W.time }

theorem clocks_reject {f : {σ : Type} → RWorld σ → Eff (State × σ) Unit} (W : RWorld (List String))
    (hne : (f W s0).1 ≠ (timePidE W s0).1 ∨ (f W s0).2.2 ≠ (timePidE W s0).2.2) : ¬ SeedTimePidIs f := fun h => by
  rw [timePid_unique h W s0] at hne
  rcases hne with h | h <;> exact h rfl

theorem clocksNoPid_wrong : ¬ SeedTimePidIs clocksNoPid := fun h => by
  have e := congrArg (·.2.1) (timePid_unique h working s0)
  have e1 := lastWord_eq (ones 0) #[5, 0, 0, 6, 0] (ones_size 0) (by decide)
  have e2 := lastWord_eq (ones 0) #[5, 0, 7, 6, 0] (ones_size 0) (by decide)
  have k1 : (clocksNoPid working s0).2.1 = initByArray (ones 0) #[5, 0, 0, 6, 0] :=
    congrArg (initByArray (ones 0)) (by decide +kernel)
  have k2 : (timePidE working s0).2.1 = initByArray (ones 0) #[5, 0, 7, 6, 0] :=
    congrArg (initByArray (ones 0)) (by decide +kernel)
  have e : initByArray (ones 0) #[5, 0, 0, 6, 0] = initByArray (ones 0) #[5, 0, 7, 6, 0] := k1.symm.trans (e.trans k2)
  rw [e] at e1
  exact absurd (e1.symm.trans e2) (by decide +kernel)

theorem timePid_wrong : ¬ SeedTimePidIs clocksSwapped ∧ ¬ SeedTimePidIs clocksIgnore ∧ ¬ SeedTimePidIs clocksNoPid ∧
    ¬ SeedTimePidIs clocksTwice :=
  ⟨clocks_reject broken (.inl (by decide +kernel)),
   clocks_reject { working with monotonic := broken.monotonic } (.inl (by decide +kernel)), clocksNoPid_wrong,
   clocks_reject working (.inr (by decide +kernel))⟩

/-- Only the low 32 bits of an int count. -/
def seedLow (W : RWorld σ) (arg : SArg (State × σ)) : Eff (State × σ) Unit :=
  match arg with
  | .int n | .sub n => seedChunks W (n.natAbs % 2 ^ 32)
  | a => seedE W a
/-- A negative int is taken modulo `2^64`, as a hash is. -/
def seedTwos (W : RWorld σ) (arg : SArg (State × σ)) : Eff (State × σ) Unit :=
  match arg with
  | .int n | .sub n => seedChunks W (if n < 0 then (n % 2 ^ 64).toNat else n.natAbs)
  | a => seedE W a
/-- The absolute value of a hash. -/
def seedAbsHash (W : RWorld σ) (arg : SArg (State × σ)) : Eff (State × σ) Unit :=
  match arg with
  | .other hash => do let h ← hash; seedChunks W h.natAbs
  | a => seedE W a
/-- An exception of the hash becomes the `TypeError` of an unhashable type. -/
def seedTypeError (W : RWorld σ) (arg : SArg (State × σ)) : Eff (State × σ) Unit :=
  match arg with
  | .other hash => fun s => match hash s with
    | (.error _, s) => (.error (.typeError "unhashable type"), s)
    | (.ok h, s) => seedChunks W (h % 2 ^ 64).toNat s
  | a => seedE W a
/-- No fallback: the exception of the entropy source is the outcome. -/
def seedNoFallback (W : RWorld σ) (arg : SArg (State × σ)) : Eff (State × σ) Unit :=
  match arg with
  | .null | .none => do let key ← outside W.urandom; writeSelf (fun self => initByArray self key)
  | a => seedE W a
/-- The generator is cleared before the argument is looked at. -/
def seedClears (W : RWorld σ) (arg : SArg (State × σ)) : Eff (State × σ) Unit := fun s =>
  seedE W arg ({ s.1 with index := 624 }, s.2)

/-- What a case compares: the exception, and the state but for the array. -/
def shape {α : Type} (r : Py α × S0) : Option PyExc × Nat × List String :=
  (match r.1 with | .error e => some e | .ok _ => none, r.2.1.index, r.2.2)

theorem seed_reject {f : {σ : Type} → RWorld σ → SArg (State × σ) → Eff (State × σ) Unit} (arg : SArg S0)
    (hne : shape (f broken arg s0) ≠ shape (seedE broken arg s0)) : ¬ SeedIs f := fun h => hne (by rw [seed_unique h])

/-- A hash that raises `e`. -/
def raises (e : PyExc) : SArg S0 := .other fun s => (.error e, s)

theorem seed_wrong : ¬ SeedIs seedLow ∧ ¬ SeedIs seedTwos ∧ ¬ SeedIs seedAbsHash ∧ ¬ SeedIs seedTypeError ∧
    ¬ SeedIs seedNoFallback ∧ ¬ SeedIs seedClears :=
  ⟨seed_reject (.int (2 ^ 32)) (by decide +kernel), seed_reject (.int (-1)) (by decide +kernel),
   seed_reject (.other fun s => (.ok (-2), s)) (by decide +kernel), seed_reject (raises (.valueError "x")) (by decide +kernel),
   seed_reject .none (by decide +kernel), seed_reject (raises (.valueError "x")) (by decide +kernel)⟩

/-- `seed(x)` seeds as `seed()` does, whatever `x` is. -/
def methodIgnores (W : RWorld σ) (args : List (SArg (State × σ))) : Eff (State × σ) Unit :=
  if args.length ≤ 1 then seedE W .none else seedMethodE W args
/-- `seed()` does nothing. -/
def methodNothing (W : RWorld σ) (args : List (SArg (State × σ))) : Eff (State × σ) Unit :=
  if args.length = 0 then pure () else seedMethodE W args
/-- `seed(a, version)` is accepted, as `random.Random.seed` does. -/
def methodTwo (W : RWorld σ) (args : List (SArg (State × σ))) : Eff (State × σ) Unit := seedE W (args.headD .none)
/-- Exceptions are swallowed. -/
def methodQuiet (W : RWorld σ) (args : List (SArg (State × σ))) : Eff (State × σ) Unit := fun s =>
  (.ok (), (seedMethodE W args s).2)

theorem method_reject {f : {σ : Type} → RWorld σ → List (SArg (State × σ)) → Eff (State × σ) Unit} (args : List (SArg S0))
    (hne : shape (f broken args s0) ≠ shape (seedMethodE broken args s0)) : ¬ SeedMethodIs f := fun h =>
  hne (by rw [seedMethod_unique h])

theorem seedMethod_wrong : ¬ SeedMethodIs methodIgnores ∧ ¬ SeedMethodIs methodNothing ∧ ¬ SeedMethodIs methodTwo ∧
    ¬ SeedMethodIs methodQuiet :=
  ⟨method_reject [.int 1] (by decide +kernel), method_reject [] (by decide +kernel),
   method_reject [.int 1, .int 2] (by decide +kernel), method_reject [raises (.valueError "x")] (by decide +kernel)⟩

/-- Nothing is seeded without an argument. -/
def initNothing (W : RWorld σ) (o : Bool) (k : Nat) (args : List (SArg (State × σ))) : Eff (State × σ) Unit :=
  if args.length = 0 then pure () else initE W o k args
/-- Keyword arguments are refused for every class. -/
def initStrict (W : RWorld σ) (_ : Bool) (k : Nat) (args : List (SArg (State × σ))) : Eff (State × σ) Unit := initE W false k args
/-- The arguments are counted before the keyword arguments are looked at. -/
def initCountFirst (W : RWorld σ) (o : Bool) (k : Nat) (args : List (SArg (State × σ))) : Eff (State × σ) Unit :=
  if 1 < args.length then Eff.throw (atMostOne "Random" args.length) else initE W o k args
/-- The seed is not used. -/
def initIgnores (W : RWorld σ) (o : Bool) (k : Nat) (args : List (SArg (State × σ))) : Eff (State × σ) Unit :=
  if args.length = 1 then initE W o k [] else initE W o k args

theorem objInit_reject {f : {σ : Type} → RWorld σ → Bool → Nat → List (SArg (State × σ)) → Eff (State × σ) Unit} (o : Bool)
    (k : Nat) (args : List (SArg S0)) (hne : shape (f broken o k args s0) ≠ shape (initE broken o k args s0)) : ¬ InitIs f :=
  fun h => hne (by rw [init_unique h])

theorem init_wrong : ¬ InitIs initNothing ∧ ¬ InitIs initStrict ∧ ¬ InitIs initCountFirst ∧ ¬ InitIs initIgnores :=
  ⟨objInit_reject false 0 [] (by decide +kernel), objInit_reject true 1 [.int 1] (by decide +kernel),
   objInit_reject false 1 [.int 1, .int 2] (by decide +kernel), objInit_reject false 0 [.int 1] (by decide +kernel)⟩

/-- The index is converted before the words. -/
def setIndexFirst (W : RWorld σ) (state : TupleArg (State × σ)) : Eff (State × σ) Unit :=
  match state with
  | .tuple xs => if xs.length = 625 then do
      let _ ← asLongE W.warn (xs.getD 624 .none)
      setstateE W state
    else setstateE W state
  | _ => setstateE W state
/-- A word of 2^32 or more is refused. -/
def setNarrow (W : RWorld σ) (state : TupleArg (State × σ)) : Eff (State × σ) Unit :=
  match state with
  | .tuple xs =>
    if xs.length = 625 ∧ (xs.take 624).any (fun x => match x with | .int n => decide (2 ^ 32 ≤ n) | _ => false) then
      Eff.throw (.overflowError "Python int too large to convert to C unsigned long")
    else setstateE W state
  | _ => setstateE W state
/-- `__index__` of the last item is not called. -/
def setNoIndex (W : RWorld σ) (state : TupleArg (State × σ)) : Eff (State × σ) Unit :=
  match state with
  | .tuple xs => match xs.getD 624 .none with
    | .index _ _ => Eff.throw (.typeError "an integer is required")
    | _ => setstateE W state
  | _ => setstateE W state
/-- The words are written before the index is checked. -/
def setEarly (W : RWorld σ) (state : TupleArg (State × σ)) : Eff (State × σ) Unit := fun s =>
  match setstateE W state s with
  | (.error (.valueError "invalid state"), s) => (.error (.valueError "invalid state"), ({ s.1 with index := 0 }, s.2))
  | r => r

/-- 624 items `x`, then `i`. -/
def items (x i : PObj S0) : TupleArg S0 := .tuple (List.replicate 624 x ++ [i])

theorem setstate_reject {f : {σ : Type} → RWorld σ → TupleArg (State × σ) → Eff (State × σ) Unit} (arg : TupleArg S0) (s : S0)
    (hne : shape (f broken arg s) ≠ shape (setstateE broken arg s)) : ¬ SetstateIs f := fun h =>
  hne (by rw [setstate_unique h])

theorem setstate_wrong : ¬ SetstateIs setIndexFirst ∧ ¬ SetstateIs setNarrow ∧ ¬ SetstateIs setNoIndex ∧ ¬ SetstateIs setEarly :=
  ⟨setstate_reject (items (.int (-1)) (.int (2 ^ 64))) s0 (by decide +kernel),
   setstate_reject (items (.int (2 ^ 32)) (.int 3)) s0 (by decide +kernel),
   setstate_reject (items (.int 1) (.index "m.I" fun s => (.ok (.int 3), s))) s0 (by decide +kernel),
   setstate_reject (items (.int 1) (.int 625)) (ones 5, []) (by decide +kernel)⟩

/-- `2^64` wraps to 0. -/
def objWraps (W : RWorld σ) (k : PObj (State × σ)) : Eff (State × σ) Nat :=
  match k with
  | .int n => getrandbitsE W (.int (if n ≥ 2 ^ 64 then n % 2 ^ 64 else n))
  | k => getrandbitsE W k
/-- Only an `int` is accepted, as `PyLong_AsUnsignedLong` does. -/
def objNoIndex (W : RWorld σ) (k : PObj (State × σ)) : Eff (State × σ) Nat :=
  match k with
  | .index _ _ => Eff.throw (.typeError "an integer is required")
  | k => getrandbitsE W k
/-- `OverflowError` for a negative int. -/
def objNegative (W : RWorld σ) (k : PObj (State × σ)) : Eff (State × σ) Nat :=
  match k with
  | .int n => if n < 0 then Eff.throw (.overflowError "can't convert negative value to unsigned int") else getrandbitsE W k
  | k => getrandbitsE W k

theorem obj_reject {f : {σ : Type} → RWorld σ → PObj (State × σ) → Eff (State × σ) Nat} (k : PObj S0)
    (hne : shape (f broken k s0) ≠ shape (getrandbitsE broken k s0)) : ¬ GetrandbitsObjIs f := fun h =>
  hne (by rw [getrandbitsObj_unique h])

theorem getrandbitsObj_wrong : ¬ GetrandbitsObjIs objWraps ∧ ¬ GetrandbitsObjIs objNoIndex ∧ ¬ GetrandbitsObjIs objNegative :=
  ⟨obj_reject (.int (2 ^ 64)) (by decide +kernel),
   obj_reject (.index "m.I" fun s => (.ok (.int 3), s)) (by decide +kernel), obj_reject (.int (-1)) (by decide +kernel)⟩

end

end PyLean.CoreLibs.Rand

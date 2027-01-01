import PyLean.CoreLibs.Ccd.Laws
import PyLean.CoreLibs.Cln.Proofs

/-! Ccd: the functions as they are written have the laws, and the laws leave one answer. -/

namespace PyLean.CoreLibs.Ccd
open PyLean.CoreLibs.Flp (T cs)
open PyLean.CoreLibs.Cwx (Err)
open PyLean.CoreLibs.Cln (Field)

section
variable {caches : Nat → Nat} {base : Int → Unit2} {len : Nat}
/-- Behind the start of an instruction the next one is behind its cache entries. -/
theorem gap : ∀ n i k, i + k ≤ n → Starts caches base len i → Starts caches base len k → i < k → i + caches (base i).1 + 1 ≤ k := by
  intro n; induction n with
  | zero => intro i k h _ _ l; omega
  | succ n ih =>
    intro i k h a b l
    cases b with
    | first => omega
    | @next k' b c =>
      by_cases x : i < k'
      · have := ih i k' (by omega) a b x; omega
      · by_cases y : i = k'
        · subst y; exact Nat.le_refl _
        · have := ih k' i (by omega) b a (by omega); omega
theorem zero_ok (i : Nat) : ∀ n j (l : List Unit2), (zero_ i n j l).length = l.length ∧ ∀ k, k < l.length → (i + j ≤ k → k < i + j + n → (zero_ i n j l)[k]? = some (0, 0)) ∧ (k < i + j ∨ i + j + n ≤ k → (zero_ i n j l)[k]? = l[k]?)
  | 0, j, l => ⟨rfl, fun k h => ⟨fun a b => by omega, fun _ => rfl⟩⟩
  | n + 1, j, l => by
    have ih := zero_ok i n (j + 1) (l.set (i + j) (0, 0))
    refine ⟨by rw [zero_, ih.1, List.length_set], fun k h => ?_⟩
    have ih := ih.2 k (by rwa [List.length_set])
    refine ⟨fun a b => ?_, fun a => ?_⟩
    · by_cases e : k = i + j
      · subst e; rw [zero_, ih.2 (by omega), List.getElem?_set_self h]
      · exact ih.1 (by omega) (by omega)
    · rw [zero_, ih.2 (by omega), List.getElem?_set_ne (by omega)]
theorem deopt_ok (w : Whole caches base len) : ∀ n i (l : List Unit2), l.length = len → len ≤ i + n → Starts caches base len i →
    (deopt_ caches base len n i l).length = len ∧ ∀ k, k < len → (k < i → (deopt_ caches base len n i l)[k]? = l[k]?) ∧
      (i ≤ k → (Starts caches base len k → (deopt_ caches base len n i l)[k]? = some (base k)) ∧ (¬Starts caches base len k → (deopt_ caches base len n i l)[k]? = some (0, 0)))
  | 0, i, l, e, h, _ => ⟨e, fun k g => ⟨fun _ => rfl, fun x => by omega⟩⟩
  | n + 1, i, l, e, h, st => by
    unfold deopt_
    by_cases c : i < len
    · rw [if_pos c]; dsimp only
      have wi := w i st c
      have z := zero_ok i (caches (base i).1) 1 (l.set i (base i))
      rw [List.length_set] at z
      have ih := deopt_ok w n (i + caches (base i).1 + 1) _ (z.1.trans e) (by omega) (.next st c)
      refine ⟨ih.1, fun k g => ?_⟩
      have ihk := ih.2 k g
      have zk := z.2 k (by omega)
      refine ⟨fun a => ?_, fun a => ?_⟩
      · rw [ihk.1 (by omega), zk.2 (by omega), List.getElem?_set_ne (by omega)]
      · by_cases x : i + caches (base i).1 + 1 ≤ k
        · exact ihk.2 x
        · by_cases y : k = i
          · subst y
            refine ⟨fun _ => ?_, fun a => absurd st a⟩
            rw [ihk.1 (by omega), zk.2 (by omega), List.getElem?_set_self (by omega)]
          · refine ⟨fun a => ?_, fun _ => ?_⟩
            · have := gap (i + k) i k (Nat.le_refl _) st a (by omega); omega
            · rw [ihk.1 (by omega), zk.1 (by omega) (by omega)]
    · rw [if_neg c]; exact ⟨e, fun k g => ⟨fun _ => rfl, fun x => by omega⟩⟩
theorem plain_ok (w : Whole caches base len) (l : List Unit2) (e : l.length = len) : Plain caches base len (deopt_ caches base len len 0 l) := by
  have h := deopt_ok w len 0 l e (by omega) .first
  exact ⟨h.1, fun i g => (h.2 i g).2 (Nat.zero_le _)⟩
theorem plain_det {l l' : List Unit2} (a : Plain caches base len l) (b : Plain caches base len l') : l = l' := by
  apply List.ext_getElem?; intro i
  by_cases h : i < len
  · rcases Classical.em (Starts caches base len i) with s | s
    · rw [(a.2 i h).1 s, (b.2 i h).1 s]
    · rw [(a.2 i h).2 s, (b.2 i h).2 s]
  · rw [List.getElem?_eq_none (by rw [a.1]; omega), List.getElem?_eq_none (by rw [b.1]; omega)]
end
section
variable {O S : Type} [DecidableEq O]
theorem getCode_ok (W : World O S) (len : Nat) (s : St O S) : Coded W len s (getCode_ W len s) := by
  have made : ∀ (c : Field → Option O) (x : S), c .code = none → let q := W.newBytes len x
      let r : Except Err O × St O S := (match W.newBytes len x with
        | (none, x) => (.error Cln.memory, { (⟨some c, s.bytes, x⟩ : St O S) with out := x })
        | (some b, x) => (.ok b, { cached := some (Cln.put c .code (some b)), bytes := Cln.put s.bytes b (deopt_ W.caches (W.base x) len len 0 ((List.range len).map (W.raw x))), out := x }))
      (q.1 = none → r = (.error ("MemoryError", []), { s with cached := some c, out := q.2 })) ∧
      ∀ b, q.1 = some b → Whole W.caches (W.base q.2) len → ∃ l, Plain W.caches (W.base q.2) len l ∧ r = (.ok b, ⟨some fun f => if f = .code then some b else c f, fun o => if o = b then l else s.bytes o, q.2⟩) := by
    intro c x _
    generalize W.newBytes len x = q
    obtain ⟨b, y⟩ := q
    refine ⟨fun e => by cases e; rfl, fun b e w => ?_⟩
    cases e
    exact ⟨_, plain_ok w _ (by simp), rfl⟩
  unfold getCode_
  cases c : s.cached with
  | some f =>
    refine ⟨fun b h => ?_, fun h => ?_⟩
    · rw [c] at h; have h : f .code = some b := h
      simp [c, h]
    · rw [c] at h; have h : f .code = none := h
      have m := made f s.out h
      have e : (⟨some f, s.bytes, s.out⟩ : St O S) = s := by rw [← c]
      simp only [c, Option.isSome_some, if_true, Option.getD_some, h]
      refine ⟨fun x => absurd x (by decide), fun _ => ?_⟩
      exact m
  | none =>
    refine ⟨fun b h => (Option.some_ne_none b (by rw [c] at h; exact h.symm)).elim, fun _ => ?_⟩
    simp only [c, Option.isSome_none, Bool.false_eq_true, if_false, Option.getD_none]
    generalize W.newCache s.out = p
    obtain ⟨p, x⟩ := p
    cases p with
    | false => exact ⟨fun _ => by simp only [if_true]; rw [← c]; rfl, fun h => (by cases h)⟩
    | true => exact ⟨fun h => (by cases h), fun _ => made (fun _ => none) x rfl⟩
end
theorem pure_ok (flags : Nat) (p : Option (Option T)) : let say (t : String) := pure_ flags p = (0, p.map fun _ => some (cs t))
    (flags.testBit 5 = true → say "generators not supported") ∧
    (flags.testBit 5 = false → flags.testBit 7 = true ∨ flags.testBit 8 = true → say "coroutines not supported") ∧
    (flags.testBit 5 = false → flags.testBit 7 = false → flags.testBit 8 = false → flags.testBit 9 = true → say "generators not supported") ∧
    (flags.testBit 5 = false → flags.testBit 7 = false → flags.testBit 8 = false → flags.testBit 9 = false → pure_ flags p = (1, p)) := by
  have b5 : (flags &&& 0x20 ≠ 0) = (flags.testBit 5 = true) := propext (Flp.and_pow flags 5)
  have b7 : (flags &&& 0x80 ≠ 0) = (flags.testBit 7 = true) := propext (Flp.and_pow flags 7)
  have b8 : (flags &&& 0x100 ≠ 0) = (flags.testBit 8 = true) := propext (Flp.and_pow flags 8)
  have b9 : (flags &&& 0x200 ≠ 0) = (flags.testBit 9 = true) := propext (Flp.and_pow flags 9)
  unfold pure_; simp only [b5, b7, b8, b9]
  cases flags.testBit 5 <;> cases flags.testBit 7 <;> cases flags.testBit 8 <;> cases flags.testBit 9 <;> simp
theorem pure_one (flags : Nat) : (pure_ flags none).1 = 0 ↔ ¬(flags.testBit 5 = false ∧ flags.testBit 7 = false ∧ flags.testBit 8 = false ∧ flags.testBit 9 = false) := by
  have h := pure_ok flags none
  dsimp only at h
  cases a : flags.testBit 5 <;> cases b : flags.testBit 7 <;> cases c : flags.testBit 8 <;> cases d : flags.testBit 9 <;> simp_all
theorem noneIndex_ok (consts : List Bool) : ∀ n i, i + n = consts.length → (∀ j, j < i → consts[j]? = some false) →
    (∃ k, FirstNone consts k ∧ noneIndex_ consts n i = k) ∨ ((∀ k, ¬FirstNone consts k) ∧ noneIndex_ consts n i = consts.length)
  | 0, i, e, h => .inr ⟨fun k f => (by
      have : k < consts.length := by
        apply Classical.byContradiction; intro g; have := f.1; rw [List.getElem?_eq_none (by omega)] at this; cases this
      have := h k (by omega); rw [f.1] at this; cases this), by rw [noneIndex_]; omega⟩
  | n + 1, i, e, h => by
    have g : consts[i]? = some (consts.getD i false) := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    rw [noneIndex_]
    cases c : consts.getD i false with
    | true => rw [if_pos rfl]; exact .inl ⟨i, ⟨by rw [g, c], h⟩, rfl⟩
    | false =>
      rw [if_neg (by decide)]
      refine noneIndex_ok consts n (i + 1) (by omega) fun j hj => ?_
      by_cases x : j = i
      · subst x; rw [g, c]
      · exact h j (by omega)
theorem first_one {consts : List Bool} {j k : Nat} (a : FirstNone consts j) (b : FirstNone consts k) : j = k := by
  rcases Nat.lt_trichotomy j k with h | h | h
  · have := b.2 j h; rw [a.1] at this; cases this
  · exact h
  · have := a.2 k h; rw [b.1] at this; cases this
theorem flagged (flags : Nat) : (pure_ flags none).1 = 0 ↔ Flagged flags := by
  have h := pure_one flags
  rw [h]; unfold Flagged
  cases flags.testBit 5 <;> cases flags.testBit 7 <;> cases flags.testBit 8 <;> cases flags.testBit 9 <;> simp
section
variable {caches : Nat → Nat} {base : Int → Option Unit2} {len : Nat}
theorem before_ok (consts : List Bool) (i : Nat) {p : Unit2} (e : base ((i : Int) - 1) = some p) :
    (p.1 = 80 ∧ p.2 = 7 ∨ noneIndex_ consts consts.length 0 < consts.length ∧ p.1 = 81 ∧ p.2 = noneIndex_ consts consts.length 0) ↔ NoneBefore base consts i := by
  unfold NoneBefore; rw [e]
  have h := noneIndex_ok consts consts.length 0 (by omega) (fun j hj => absurd hj (Nat.not_lt_zero j))
  refine or_congr ⟨fun a => congrArg some (Prod.ext a.1 a.2), fun a => by cases a; exact ⟨rfl, rfl⟩⟩ ⟨fun a => ?_, fun ⟨k, f, a⟩ => ?_⟩
  · rcases h with ⟨k, f, e⟩ | ⟨_, e⟩
    · exact ⟨k, f, congrArg some (Prod.ext a.2.1 (a.2.2.trans e))⟩
    · omega
  · rcases h with ⟨j, f', g⟩ | ⟨n, _⟩
    · cases first_one f f'
      cases a; rw [g]; refine ⟨?_, rfl, rfl⟩
      apply Classical.byContradiction; intro g
      have := f.1; rw [List.getElem?_eq_none (by omega)] at this; cases this
    · exact absurd f (n k)
def Dead (base : Int → Option Unit2) (i : Nat) : Prop := base i = none ∨ base ((i : Int) - 1) = none
theorem loop_ok (consts : List Bool) : ∀ n i, len ≤ i + n → Starts caches (unitOr base) len i →
    let r := onlyLoop_ caches base len consts.length (noneIndex_ consts consts.length 0) n i
    (r = some 1 ∧ ∀ k, i ≤ k → ¬Stop caches base len consts k) ∨
    ∃ k, i ≤ k ∧ Stop caches base len consts k ∧ (∀ j, i ≤ j → j < k → ¬Stop caches base len consts j) ∧ (Dead base k → r = none) ∧ (¬Dead base k → r = some 0)
  | 0, i, h, _ => .inl ⟨rfl, fun k a b => by have := b.2.1; omega⟩
  | n + 1, i, h, st => by
    dsimp only
    unfold onlyLoop_
    by_cases c : i < len
    · rw [if_pos c]
      cases u : base i with
      | none => exact .inr ⟨i, Nat.le_refl _, ⟨st, c, .inl u⟩, fun j a b => by omega, fun _ => rfl, fun d => absurd (.inl u) d⟩
      | some inst =>
        have un : unitOr base i = inst := by unfold unitOr; rw [u]; rfl
        dsimp only
        have e : i + (1 + caches inst.1) = i + caches (unitOr base i).1 + 1 := by rw [un]; omega
        rw [e]
        have ih := loop_ok consts n (i + caches (unitOr base i).1 + 1) (by omega) (.next st c)
        dsimp only at ih
        generalize onlyLoop_ caches base len consts.length (noneIndex_ consts consts.length 0) n (i + caches (unitOr base i).1 + 1) = r at ih ⊢
        have step : ¬Stop caches base len consts i → (r = some 1 ∧ ∀ k, i ≤ k → ¬Stop caches base len consts k) ∨
            ∃ k, i ≤ k ∧ Stop caches base len consts k ∧ (∀ j, i ≤ j → j < k → ¬Stop caches base len consts j) ∧ (Dead base k → r = none) ∧ (¬Dead base k → r = some 0) := by
          intro g
          have skip : ∀ k, i ≤ k → Stop caches base len consts k → i + caches (unitOr base i).1 + 1 ≤ k := fun k hk s => by
            by_cases x : k = i
            · subst x; exact absurd s g
            · exact gap (i + k) i k (Nat.le_refl _) st s.1 (by omega)
          rcases ih with a | ⟨k, a, b, d, f⟩
          · exact .inl ⟨a.1, fun k hk s => a.2 k (skip k hk s) s⟩
          · exact .inr ⟨k, by omega, b, fun j hj hk s => d j (skip j hj s) hk s, f⟩
        by_cases r33 : inst.1 = 33
        · rw [if_neg (fun x => x r33)]
          cases v : base ((i : Int) - 1) with
          | none =>
            refine .inr ⟨i, Nat.le_refl _, ⟨st, c, .inr ⟨by rw [un]; exact r33, fun nb => ?_⟩⟩, fun j a b => by omega, fun _ => rfl, fun d => absurd (.inr v) d⟩
            rcases nb with x | ⟨_, _, x⟩ <;> rw [v] at x <;> cases x
          | some p =>
            dsimp only
            have q := before_ok consts i v
            have alive : ¬Dead base i := fun d => by rcases d with d | d <;> simp_all
            by_cases p1 : p.1 = 80 ∧ p.2 = 7
            · rw [if_pos p1]; exact step fun s => s.2.2.elim (fun x => by rw [u] at x; cases x) fun x => x.2 (q.1 (.inl p1))
            · rw [if_neg p1]
              by_cases p2 : noneIndex_ consts consts.length 0 < consts.length ∧ p.1 = 81 ∧ p.2 = noneIndex_ consts consts.length 0
              · rw [if_pos p2]; exact step fun s => s.2.2.elim (fun x => by rw [u] at x; cases x) fun x => x.2 (q.1 (.inr p2))
              · rw [if_neg p2]
                exact .inr ⟨i, Nat.le_refl _, ⟨st, c, .inr ⟨by rw [un]; exact r33, fun nb => (q.2 nb).elim p1 p2⟩⟩, fun j a b => by omega, fun d => absurd d alive, fun _ => rfl⟩
        · rw [if_pos r33]; exact step fun s => s.2.2.elim (fun x => by rw [u] at x; cases x) fun x => r33 (by rw [← un]; exact x.1)
    · rw [if_neg c]; exact .inl ⟨rfl, fun k a b => by have := b.2.1; omega⟩
end
theorem only_ok (caches : Nat → Nat) (R : Reads) (len flags : Nat) (consts : List Bool) : Answer caches (unit_ R) len flags consts (onlyNone_ caches R len flags consts) := by
  unfold onlyNone_
  by_cases p : Flagged flags
  · rw [if_pos ((flagged flags).2 p)]
    exact ⟨fun _ => rfl, fun n => absurd p n, fun n => absurd p n⟩
  · rw [if_neg (fun x => p ((flagged flags).1 x))]
    have l := loop_ok (caches := caches) (base := unit_ R) (len := len) consts len 0 (by omega) .first
    dsimp only at l
    refine ⟨fun f => absurd f p, fun _ a => ?_, fun _ i s f => ?_⟩
    · rcases l with x | ⟨k, _, x, _⟩
      · exact x.1
      · exact absurd x (a k)
    · rcases l with x | ⟨k, _, x, y, z, w⟩
      · exact absurd s (x.2 i (Nat.zero_le _))
      · have e : k = i := by
          rcases Nat.lt_trichotomy k i with h | h | h
          · exact absurd x (f k h)
          · exact h
          · exact absurd s (y i (Nat.zero_le _) h)
        subst e
        exact ⟨z, fun a b => w fun d => d.elim a b⟩
theorem unit_ok (R : Reads) (i : Int) : let n := (R.raw i).1
    let a := (R.raw i).2
    let plain (o : Nat) := unit_ R i = some (if R.strip o = 0 then R.deopt o else R.strip o, a)
    (n < 233 → unit_ R i = some (R.deopt n, a)) ∧
    (n = 254 → (∀ e x, R.execs = some e → e a = some x → unit_ R i = some (R.deopt x.1, x.2)) ∧ (R.execs = none ∨ (∃ e, R.execs = some e ∧ e a = none) → unit_ R i = none)) ∧
    (233 ≤ n → n ≠ 237 → n ≠ 253 → n ≠ 254 → plain n) ∧
    (n = 237 → (∀ p, R.per = some p → plain (p i)) ∧ (R.per = none → unit_ R i = none)) ∧
    (n = 253 → (R.lines = none → unit_ R i = none) ∧ ∀ l, R.lines = some l → (l i ≠ 237 → plain (l i)) ∧ (l i = 237 → (∀ p, R.per = some p → plain (p i)) ∧ (R.per = none → unit_ R i = none))) := by
  unfold unit_
  generalize R.raw i = u
  obtain ⟨n, a⟩ := u
  dsimp only
  refine ⟨fun h => by rw [if_pos h], fun h => ?_, fun h h1 h2 h3 => ?_, fun h => ?_, fun h => ?_⟩
  · subst h
    refine ⟨fun e x h1 h2 => by simp [h1, h2], fun h => ?_⟩
    rcases h with h | ⟨e, h, h'⟩ <;> simp [*]
  · rw [if_neg (by omega), if_neg h3, if_neg h2]
    simp only [Option.bind_some, if_neg h1, Option.map_some, ite_not]
  · subst h
    exact ⟨fun p h => by simp [h], fun h => by simp [h]⟩
  · subst h
    refine ⟨fun h => by simp [h], fun l h => ⟨fun h' => by simp [h, h'], fun h' => ⟨fun p h1 => by simp [h, h', h1], fun h1 => by simp [h, h', h1]⟩⟩⟩
theorem law : Law fns where
  deopt caches base len l e w := plain_ok w l e
  getCode W len s := getCode_ok W len s
  getCodeC W len s := getCode_ok W len s
  getCodeG W len s := getCode_ok W len s
  adaptive W len s := by
    show let q := W.newBytes len s.out; (_ → adaptive_ W len s = _) ∧ ∀ b, _ → adaptive_ W len s = _
    unfold adaptive_
    generalize W.newBytes len s.out = q
    obtain ⟨b, x⟩ := q
    exact ⟨fun e => by cases e; rfl, fun b e => by cases e; rfl⟩
  pure := pure_ok
  unit := unit_ok
  onlyNone := only_ok
  onlyNoneC := only_ok

section
variable {F : Fns} (q : Law F) {O S : Type} [DecidableEq O]
/-- The code is whole in each state, as the code of the compiler is. -/
def AllWhole (W : World O S) (len : Nat) : Prop := ∀ x, Whole W.caches (W.base x) len
theorem coded_det {W : World O S} {len : Nat} (w : AllWhole W len) {s : St O S} {r r' : Except Err O × St O S} (a : Coded W len s r) (b : Coded W len s r') : r = r' := by
  cases c : s.cached.bind (· .code) with
  | some v => exact (a.1 v c).trans (b.1 v c).symm
  | none =>
    have a := a.2 c; have b := b.2 c
    dsimp only at a b
    generalize (if s.cached.isSome = true then (true, s.out) else W.newCache s.out) = p at a b
    obtain ⟨p, x⟩ := p
    cases p with
    | false => exact (a.1 rfl).trans (b.1 rfl).symm
    | true =>
      have a := a.2 rfl; have b := b.2 rfl
      generalize W.newBytes len x = t at a b
      obtain ⟨t, y⟩ := t
      cases t with
      | none => exact (a.1 rfl).trans (b.1 rfl).symm
      | some t =>
        obtain ⟨l, h, e⟩ := a.2 t rfl (w y); obtain ⟨l', h', e'⟩ := b.2 t rfl (w y)
        rw [e, e', plain_det h h']
include q
omit [DecidableEq O] in
theorem deopt_det (caches : Nat → Nat) (base : Int → Unit2) (len : Nat) (l : List Unit2) (e : l.length = len) (w : Whole caches base len) : F.deopt caches base len l = deopt_ caches base len len 0 l := plain_det (q.deopt caches base len l e w) (law.deopt caches base len l e w)
theorem getCode_det (W : World O S) (len : Nat) (w : AllWhole W len) (s : St O S) : F.getCode W len s = getCode_ W len s := coded_det w (q.getCode W len s) (law.getCode W len s)
theorem getCodeC_det (W : World O S) (len : Nat) (w : AllWhole W len) (s : St O S) : F.getCodeC W len s = getCodeC_ W len s := coded_det w (q.getCodeC W len s) (law.getCodeC W len s)
theorem getCodeG_det (W : World O S) (len : Nat) (w : AllWhole W len) (s : St O S) : F.getCodeG W len s = getCodeG_ W len s := coded_det w (q.getCodeG W len s) (law.getCodeG W len s)
theorem adaptive_det (W : World O S) (len : Nat) (s : St O S) : F.adaptive W len s = adaptive_ W len s := by
  have a := q.adaptive W len s; have b := law.adaptive W len s
  cases e : (W.newBytes len s.out).1 with
  | none => exact (a.1 e).trans (b.1 e).symm
  | some t => exact (a.2 t e).trans (b.2 t e).symm
omit [DecidableEq O] in
theorem pure_det (flags : Nat) (p : Option (Option T)) : F.pure flags p = pure_ flags p := by
  have x := q.pure flags p; have y := law.pure flags p
  cases a : flags.testBit 5 with
  | true => exact (x.1 a).trans (y.1 a).symm
  | false => cases b : flags.testBit 7 with
    | true => exact (x.2.1 a (.inl b)).trans (y.2.1 a (.inl b)).symm
    | false => cases c : flags.testBit 8 with
      | true => exact (x.2.1 a (.inr c)).trans (y.2.1 a (.inr c)).symm
      | false => cases d : flags.testBit 9 with
        | true => exact (x.2.2.1 a b c d).trans (y.2.2.1 a b c d).symm
        | false => exact (x.2.2.2 a b c d).trans (y.2.2.2 a b c d).symm
omit [DecidableEq O] in
theorem unit_det (R : Reads) (i : Int) : F.unit R i = unit_ R i := by
  have x := q.unit R i; have y := law.unit R i
  dsimp only at x y
  by_cases h1 : (R.raw i).1 < 233
  · exact (x.1 h1).trans (y.1 h1).symm
  by_cases h2 : (R.raw i).1 = 254
  · have x := x.2.1 h2; have y := y.2.1 h2
    cases e : R.execs with
    | none => exact (x.2 (.inl e)).trans (y.2 (.inl e)).symm
    | some f => cases g : f (R.raw i).2 with
      | none => exact (x.2 (.inr ⟨f, e, g⟩)).trans (y.2 (.inr ⟨f, e, g⟩)).symm
      | some v => exact (x.1 f v e g).trans (y.1 f v e g).symm
  by_cases h3 : (R.raw i).1 = 237
  · have x := x.2.2.2.1 h3; have y := y.2.2.2.1 h3
    cases e : R.per with
    | none => exact (x.2 e).trans (y.2 e).symm
    | some f => exact (x.1 f e).trans (y.1 f e).symm
  by_cases h4 : (R.raw i).1 = 253
  · have x := x.2.2.2.2 h4; have y := y.2.2.2.2 h4
    cases e : R.lines with
    | none => exact (x.1 e).trans (y.1 e).symm
    | some l =>
      have x := x.2 l e; have y := y.2 l e
      by_cases h5 : l i = 237
      · have x := x.2 h5; have y := y.2 h5
        cases e : R.per with
        | none => exact (x.2 e).trans (y.2 e).symm
        | some f => exact (x.1 f e).trans (y.1 f e).symm
      · exact (x.1 h5).trans (y.1 h5).symm
  · exact (x.2.2.1 (by omega) h3 h4 h2).trans (y.2.2.1 (by omega) h3 h4 h2).symm
omit [DecidableEq O] q in
theorem answer_det {caches : Nat → Nat} {base : Int → Option Unit2} {len flags : Nat} {consts : List Bool} {r r' : Option Nat} (a : Answer caches base len flags consts r) (b : Answer caches base len flags consts r') : r = r' := by
  by_cases f : Flagged flags
  · exact (a.1 f).trans (b.1 f).symm
  by_cases s : ∃ i, Stop caches base len consts i
  · have least : ∀ n, (∃ i, i < n ∧ Stop caches base len consts i) → ∃ i, Stop caches base len consts i ∧ ∀ j, j < i → ¬Stop caches base len consts j := by
      intro n; induction n with
      | zero => exact fun ⟨i, h, _⟩ => absurd h (Nat.not_lt_zero i)
      | succ n ih =>
        intro ⟨i, h, t⟩
        by_cases g : ∃ i, i < n ∧ Stop caches base len consts i
        · exact ih g
        · exact ⟨i, t, fun j hj tj => g ⟨j, by omega, tj⟩⟩
    obtain ⟨i, s⟩ := s
    obtain ⟨i, s, m⟩ := least (i + 1) ⟨i, Nat.lt_succ_self i, s⟩
    have a := a.2.2 f i s m; have b := b.2.2 f i s m
    by_cases d : base i = none ∨ base ((i : Int) - 1) = none
    · exact (a.1 d).trans (b.1 d).symm
    · exact (a.2 (fun x => d (.inl x)) fun x => d (.inr x)).trans (b.2 (fun x => d (.inl x)) fun x => d (.inr x)).symm
  · have s : ∀ i, ¬Stop caches base len consts i := fun i x => s ⟨i, x⟩
    exact (a.2.1 f s).trans (b.2.1 f s).symm
omit [DecidableEq O] in
theorem onlyNone_det (caches : Nat → Nat) (R : Reads) (len flags : Nat) (consts : List Bool) : F.onlyNone caches R len flags consts = onlyNone_ caches R len flags consts := by
  have h := q.onlyNone caches R len flags consts
  rw [show F.unit R = unit_ R from funext (unit_det q R)] at h
  exact answer_det h (law.onlyNone caches R len flags consts)
omit [DecidableEq O] in
theorem onlyNoneC_det (caches : Nat → Nat) (R : Reads) (len flags : Nat) (consts : List Bool) : F.onlyNoneC caches R len flags consts = onlyNoneC_ caches R len flags consts := by
  have h := q.onlyNoneC caches R len flags consts
  rw [show F.unit R = unit_ R from funext (unit_det q R)] at h
  exact answer_det h (law.onlyNoneC caches R len flags consts)
end
/-- co_code is asked for a second time: the same object, though the code in the object has changed in between. -/
theorem same_again {O S : Type} [DecidableEq O] {W : World O S} {len : Nat} {s s1 : St O S} {b : O} (w : AllWhole W len) (a : Coded W len s (.ok b, s1)) : s1.cached.bind (· .code) = some b := by
  cases c : s.cached.bind (· .code) with
  | some v => have := a.1 v c; cases this; exact c
  | none =>
    have a := a.2 c
    dsimp only at a
    generalize (if s.cached.isSome = true then (true, s.out) else W.newCache s.out) = p at a
    obtain ⟨p, x⟩ := p
    cases p with
    | false => have := a.1 rfl; cases this
    | true =>
      have a := a.2 rfl
      generalize W.newBytes len x = u at a
      obtain ⟨u, y⟩ := u
      cases u with
      | none => have := a.1 rfl; cases this
      | some u => obtain ⟨l, _, h⟩ := a.2 u rfl (w y); cases h; simp
end PyLean.CoreLibs.Ccd

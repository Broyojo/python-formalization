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
section
variable {caches : Nat → Nat} {base : Int → Unit2} {len : Nat}
def Good (base : Int → Unit2) (nc ni i : Nat) : Prop := (base ((i : Int) - 1)).1 = 80 ∧ (base ((i : Int) - 1)).2 = 7 ∨ ni < nc ∧ (base ((i : Int) - 1)).1 = 81 ∧ (base ((i : Int) - 1)).2 = ni
theorem loop_ok (nc ni : Nat) : ∀ n i, len ≤ i + n → Starts caches base len i →
    (onlyLoop_ caches base len nc ni n i = 1 ∧ ∀ k, i ≤ k → Starts caches base len k → k < len → (base k).1 = 33 → Good base nc ni k) ∨
    (onlyLoop_ caches base len nc ni n i = 0 ∧ ∃ k, Starts caches base len k ∧ k < len ∧ (base k).1 = 33 ∧ ¬Good base nc ni k)
  | 0, i, h, _ => .inl ⟨rfl, fun k a _ b => by omega⟩
  | n + 1, i, h, st => by
    unfold onlyLoop_
    by_cases c : i < len
    · rw [if_pos c]; dsimp only
      have e : i + (1 + caches (base i).1) = i + caches (base i).1 + 1 := by omega
      rw [e]
      have ih := loop_ok nc ni n (i + caches (base i).1 + 1) (by omega) (.next st c)
      have step : ((base i).1 = 33 → Good base nc ni i) → (onlyLoop_ caches base len nc ni n (i + caches (base i).1 + 1) = 1 ∧ ∀ k, i ≤ k → Starts caches base len k → k < len → (base k).1 = 33 → Good base nc ni k) ∨
          (onlyLoop_ caches base len nc ni n (i + caches (base i).1 + 1) = 0 ∧ ∃ k, Starts caches base len k ∧ k < len ∧ (base k).1 = 33 ∧ ¬Good base nc ni k) := by
        intro g
        rcases ih with a | a
        · refine .inl ⟨a.1, fun k hk sk lk ok => ?_⟩
          by_cases x : k = i
          · subst x; exact g ok
          · exact a.2 k (gap (i + k) i k (Nat.le_refl _) st sk (by omega)) sk lk ok
        · exact .inr a
      by_cases r : (base i).1 = 33
      · rw [if_neg (fun x => x r)]
        by_cases p : (base ((i : Int) - 1)).1 = 80 ∧ (base ((i : Int) - 1)).2 = 7
        · rw [if_pos p]; exact step fun _ => .inl p
        · rw [if_neg p]
          by_cases p' : ni < nc ∧ (base ((i : Int) - 1)).1 = 81 ∧ (base ((i : Int) - 1)).2 = ni
          · rw [if_pos p']; exact step fun _ => .inr p'
          · rw [if_neg p']; exact .inr ⟨rfl, i, st, c, r, fun g => g.elim p p'⟩
      · rw [if_pos r]; exact step fun x => absurd x r
    · rw [if_neg c]; exact .inl ⟨rfl, fun k a _ b => by omega⟩
theorem only_ok (flags : Nat) (consts : List Bool) : (Only caches base len flags consts → onlyNone_ caches base len flags consts = 1) ∧ (¬Only caches base len flags consts → onlyNone_ caches base len flags consts = 0) := by
  unfold onlyNone_
  have good : ∀ i : Nat, Good base consts.length (noneIndex_ consts consts.length 0) i ↔ base ((i : Int) - 1) = (80, 7) ∨ ∃ k, FirstNone consts k ∧ base ((i : Int) - 1) = (81, k) := by
    intro i; unfold Good
    have h := noneIndex_ok consts consts.length 0 (by omega) (fun j hj => absurd hj (Nat.not_lt_zero j))
    refine or_congr ⟨fun a => Prod.ext a.1 a.2, fun a => by rw [a]; exact ⟨rfl, rfl⟩⟩ ⟨fun a => ?_, fun ⟨k, f, a⟩ => ?_⟩
    · rcases h with ⟨k, f, e⟩ | ⟨_, e⟩
      · exact ⟨k, f, Prod.ext a.2.1 (a.2.2.trans e)⟩
      · omega
    · rcases h with ⟨j, f', e⟩ | ⟨n, _⟩
      · cases first_one f f'
        rw [a, e]; refine ⟨?_, rfl, rfl⟩
        apply Classical.byContradiction; intro g
        have := f.1; rw [List.getElem?_eq_none (by omega)] at this; cases this
      · exact absurd f (n k)
  by_cases p : (pure_ flags none).1 = 0
  · rw [if_pos p]; have p := (pure_one flags).1 p
    exact ⟨fun o => absurd ⟨o.1, o.2.1, o.2.2.1, o.2.2.2.1⟩ p, fun _ => rfl⟩
  · rw [if_neg p]
    have p : flags.testBit 5 = false ∧ flags.testBit 7 = false ∧ flags.testBit 8 = false ∧ flags.testBit 9 = false := Classical.not_not.1 fun x => p ((pure_one flags).2 x)
    have l := loop_ok (caches := caches) (base := base) (len := len) consts.length (noneIndex_ consts consts.length 0) len 0 (by omega) .first
    refine ⟨fun o => ?_, fun o => ?_⟩
    · rcases l with a | ⟨_, k, a, b, c, d⟩
      · exact a.1
      · exact absurd ((good k).2 (o.2.2.2.2 k a b c)) d
    · rcases l with a | a
      · exact absurd ⟨p.1, p.2.1, p.2.2.1, p.2.2.2, fun i s h r => (good i).1 (a.2 i (Nat.zero_le _) s h r)⟩ o
      · exact a.1
end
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
  onlyNone _ _ _ flags consts := only_ok flags consts
  onlyNoneC _ _ _ flags consts := only_ok flags consts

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
theorem onlyNone_det (caches : Nat → Nat) (base : Int → Unit2) (len flags : Nat) (consts : List Bool) : F.onlyNone caches base len flags consts = onlyNone_ caches base len flags consts :=
  (Classical.em (Only caches base len flags consts)).elim (fun h => ((q.onlyNone ..).1 h).trans ((law.onlyNone ..).1 h).symm) fun h => ((q.onlyNone ..).2 h).trans ((law.onlyNone ..).2 h).symm
omit [DecidableEq O] in
theorem onlyNoneC_det (caches : Nat → Nat) (base : Int → Unit2) (len flags : Nat) (consts : List Bool) : F.onlyNoneC caches base len flags consts = onlyNoneC_ caches base len flags consts :=
  (Classical.em (Only caches base len flags consts)).elim (fun h => ((q.onlyNoneC ..).1 h).trans ((law.onlyNoneC ..).1 h).symm) fun h => ((q.onlyNoneC ..).2 h).trans ((law.onlyNoneC ..).2 h).symm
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

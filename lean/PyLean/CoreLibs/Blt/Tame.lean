import PyLean.CoreLibs.Blt.Sum
import PyLean.MathInt.FltEft
import PyLean.Binary64.DtoaKeeps

/-! Python/bltinmodule.c, CPython 3.15.2: what the laws of Loops, Zip, MinMax and Sum come to for objects that behave: closed forms -/

namespace PyLean.CoreLibs.Blt

open PyLean.Binary64 (F64)
open PyLean.MathInt (dlFastSumExactI_proven)

variable {O E S α β : Type}

/-- From s on the iterator gives the items l and then its end, by NULL or by StopIteration; s' is the state then. -/
inductive Feeds (W : World O E S) (it : O) : S → List O → S → Prop
  | null {s s'} : W.next it s = (.ok none, s') → Feeds W it s [] s'
  | stop {s e s'} : W.next it s = (.error e, s') → W.isStop e = true → Feeds W it s [] s'
  | item {s x s' l s''} : W.next it s = (.ok (some x), s') → Feeds W it s' l s'' → Feeds W it s (x :: l) s''
theorem nextOf_nil {W : World O E S} {it s s'} {y : Res E S β} {K0 K1} (h : Feeds W it s [] s') (k : K0 s') : NextOf W it s y K0 K1 := by
  unfold NextOf; cases h with
  | null h => rw [h]; exact ⟨fun _ => k, nofun⟩
  | stop h e => rw [h]; exact ⟨fun _ => k, fun n => absurd e n⟩
theorem nextOf_cons {W : World O E S} {it s x s'} {y : Res E S β} {K0 K1} (h : W.next it s = (.ok (some x), s')) (k : K1 x s') : NextOf W it s y K0 K1 := by
  unfold NextOf; rw [h]; exact ⟨nofun, fun _ e => by cases e; exact k⟩

/-! ### all and any -/
/-- The truth of each item is a fixed one, and asking for it changes nothing. -/
def TrueAs (W : World O E S) (t : O → Bool) : Prop := ∀ x s, W.truth x s = (.ok (t x), s)
/-- The iterator gives these items one after the other; nothing is said of what comes behind them. -/
def Taken (W : World O E S) (it : O) : S → List O → S → Prop
  | s, [], s' => s = s'
  | s, x :: l, s' => ∃ s1, W.next it s = (.ok (some x), s1) ∧ Taken W it s1 l s'
/-- all(x) is True exactly when every item is true, any(x) is True exactly when one is; the iterator is asked up to the first item that decides, and no further. -/
def QuantClosed (f g : ∀ {O E S : Type}, World O E S → O → L E S O) : Prop := ∀ (O E S : Type) (W : World O E S) (t : O → Bool), TrueAs W t → ∀ x it s s1, W.iter x s = (.ok it, s1) →
  (∀ l s2, Feeds W it s1 l s2 → (∀ a ∈ l, t a = true) → Gives (f W x) s (.ok (W.ofBool true), s2)) ∧
  (∀ l s2, Feeds W it s1 l s2 → (∀ a ∈ l, t a = false) → Gives (g W x) s (.ok (W.ofBool false), s2)) ∧
  (∀ (l : List O) (a : O) s2, Taken W it s1 (l ++ [a]) s2 → (∀ b ∈ l, t b = true) → t a = false → Gives (f W x) s (.ok (W.ofBool false), s2)) ∧
  (∀ (l : List O) (a : O) s2, Taken W it s1 (l ++ [a]) s2 → (∀ b ∈ l, t b = false) → t a = true → Gives (g W x) s (.ok (W.ofBool true), s2))
theorem quant_end {W : World O E S} {t stop it} (T : TrueAs W t) : ∀ {l s s2}, Feeds W it s l s2 → (∀ a ∈ l, t a = !stop) → Runs (QuantTurn W stop it) () s (.ok (W.ofBool !stop), s2)
  | [], _, _, h, _ => .ends (nextOf_nil h rfl)
  | a :: l, _, _, .item h g, q => .goes (nextOf_cons h (by rw [T]; exact ⟨fun e => (by rw [q a (by simp)] at e; cases stop <;> cases e), fun _ => rfl⟩)) (quant_end T g fun b hb => q b (by simp [hb]))
theorem quant_stop {W : World O E S} {t stop it a} (T : TrueAs W t) (ha : t a = stop) : ∀ {l s s2}, Taken W it s (l ++ [a]) s2 → (∀ b ∈ l, t b = !stop) → Runs (QuantTurn W stop it) () s (.ok (W.ofBool stop), s2)
  | [], _, _, ⟨_, h, rfl⟩, _ => .ends (nextOf_cons h (by rw [T]; exact ⟨fun _ => rfl, fun n => absurd ha n⟩))
  | b :: l, _, _, ⟨_, h, g⟩, q => .goes (nextOf_cons h (by rw [T]; exact ⟨fun e => (by rw [q b (by simp)] at e; cases stop <;> cases e), fun _ => rfl⟩)) (quant_stop T ha g fun c hc => q c (by simp [hc]))
theorem quantClosed : QuantClosed @builtinAll @builtinAny := fun _ _ _ W t T x it s s1 h =>
  ⟨fun l s2 F q => all_iff.1 (by unfold AllAt; rw [h]; exact quant_end (stop := false) T F q), fun l s2 F q => any_iff.1 (by unfold AnyAt; rw [h]; exact quant_end (stop := true) T F q),
   fun l a s2 F q ha => all_iff.1 (by unfold AllAt; rw [h]; exact quant_stop (stop := false) T ha F q), fun l a s2 F q ha => any_iff.1 (by unfold AnyAt; rw [h]; exact quant_stop (stop := true) T ha F q)⟩

/-! ### sum -/
/-- int objects: what ofInt() makes is an exact int of this value, and adding an int or a bool to it is the addition of the numbers. -/
structure Ints (W : World O E S) (v : O → Int) : Prop where
  kind : ∀ i, W.kind (W.ofInt i) = .intExact i
  val : ∀ i, v (W.ofInt i) = i
  add : ∀ i x s, (W.kind x = .intExact (v x) ∨ ∃ b, W.kind x = .bool b ∧ v x = b.toInt) → W.add (W.ofInt i) x s = (.ok (W.ofInt (i + v x)), s)
/-- The sum of ints and bools is the exact sum, on every way through the C code: a partial sum that leaves a C long changes nothing. -/
def SumInts (f : ∀ {O E S : Type}, World O E S → O → Option O → L E S O) : Prop := ∀ (O E S : Type) (W : World O E S) (v : O → Int), Ints W v → ∀ x it s s1 l s2,
  W.iter x s = (.ok it, s1) → Feeds W it s1 l s2 → (∀ a ∈ l, W.kind a = .intExact (v a) ∨ ∃ b, W.kind a = .bool b ∧ v a = b.toInt) →
  Gives (f W x none) s (.ok (W.ofInt (l.map v).sum), s2) ∧ ∀ i, Gives (f W x (some (W.ofInt i))) s (.ok (W.ofInt (i + (l.map v).sum)), s2)
theorem runs_objs {W : World O E S} {v it} (I : Ints W v) : ∀ {l s s2 i}, Feeds W it s l s2 → (∀ a ∈ l, W.kind a = .intExact (v a) ∨ ∃ b, W.kind a = .bool b ∧ v a = b.toInt) →
    Runs (SumTurn W it) (.objs (W.ofInt i)) s (.ok (W.ofInt (i + (l.map v).sum)), s2)
  | [], _, _, i, h, _ => .ends (nextOf_nil h (by simp [Acc.val]))
  | a :: l, _, _, i, .item h g, q => by
    refine .goes (b := .objs (W.ofInt (i + v a))) (nextOf_cons h (by show Ask _ _ _; rw [I.add _ _ _ (q a (by simp))]; rfl)) ?_
    have := runs_objs I (i := i + v a) g fun b hb => q b (by simp [hb])
    rw [List.map_cons, List.sum_cons, ← Int.add_assoc]; exact this
theorem runs_ints {W : World O E S} {v it} (I : Ints W v) : ∀ {l s s2 i}, Feeds W it s l s2 → (∀ a ∈ l, W.kind a = .intExact (v a) ∨ ∃ b, W.kind a = .bool b ∧ v a = b.toInt) →
    Runs (SumTurn W it) (.ints i) s (.ok (W.ofInt (i + (l.map v).sum)), s2)
  | [], _, _, i, h, _ => .ends (nextOf_nil h (by simp [Acc.val]))
  | a :: l, _, _, i, .item (s' := s1) h g, q => by
    rw [List.map_cons, List.sum_cons, ← Int.add_assoc]
    have q' : ∀ b ∈ l, _ := fun b hb => q b (by simp [hb])
    have slow : accOf W 1 (W.ofInt (i + v a)) = .objs (W.ofInt (i + v a)) := by unfold accOf; rw [I.kind]; simp
    have add := I.add i a s1 (q a (by simp))
    by_cases f : Fits (v a) ∧ Fits (i + v a)
    · refine .goes (b := .ints (i + v a)) (nextOf_cons h ?_) (runs_ints I g q')
      rcases q a (by simp) with k | ⟨b, k, e⟩ <;> unfold PutAt <;> rw [k] <;> dsimp only
      · exact ⟨fun _ => rfl, fun n => absurd f n⟩
      · rw [← e]; exact ⟨fun _ => rfl, fun n => absurd f.2 n⟩
    · refine .goes (b := .objs (W.ofInt (i + v a))) (nextOf_cons h ?_) (runs_objs I g q')
      rcases q a (by simp) with k | ⟨b, k, e⟩ <;> unfold PutAt <;> rw [k] <;> dsimp only <;> rw [add]
      · exact ⟨fun n => absurd n f, fun _ => by show _ = _; rw [slow]⟩
      · have fb : Fits (v a) := by rw [e]; cases b <;> decide
        rw [← e]; exact ⟨fun n => absurd ⟨fb, n⟩ f, fun _ => by show _ = _; rw [slow]⟩
theorem runs_start {W : World O E S} {v it} (I : Ints W v) {l s s2 i} (h : Feeds W it s l s2) (q : ∀ a ∈ l, W.kind a = .intExact (v a) ∨ ∃ b, W.kind a = .bool b ∧ v a = b.toInt) :
    Runs (SumTurn W it) (accOf W 0 (W.ofInt i)) s (.ok (W.ofInt (i + (l.map v).sum)), s2) := by
  unfold accOf; rw [I.kind]; dsimp only; split; exact runs_ints I h q; exact runs_objs I h q
theorem sumInts : SumInts @builtinSum := fun _ _ _ W v I x it s s1 l s2 h F q => by
  constructor
  · refine sum_iff.1 ?_; unfold SumAt; rw [h]; refine ⟨fun _ => ?_, nofun⟩
    have := runs_start I (i := 0) F q; rwa [Int.zero_add] at this
  · intro i; refine sum_iff.1 ?_; unfold SumAt; rw [h]; refine ⟨nofun, fun _ e => ?_⟩; cases e
    refine ⟨?_, ?_, ?_, fun _ _ _ => runs_start I F q⟩ <;> (intro k; rw [I.kind] at k; cases k)
/-- The sum of floats, start 0.0 or another float: one compensated sum of all of them, from the left -/
def SumFloats (f : ∀ {O E S : Type}, World O E S → O → Option O → L E S O) : Prop := ∀ (O E S : Type) (W : World O E S) (v : O → F64) x it s s1 l s2 st,
  W.iter x s = (.ok it, s1) → Feeds W it s1 l s2 → (∀ a ∈ st :: l, W.kind a = .flt (v a)) →
  Gives (f W x (some st)) s (.ok (W.ofFlt (csToDouble ((l.map v).foldl csAdd ⟨v st, F64.zero false⟩))), s2)
theorem runs_flts {W : World O E S} {v : O → F64} {it} : ∀ {l s s2 c}, Feeds W it s l s2 → (∀ a ∈ l, W.kind a = .flt (v a)) → Runs (SumTurn W it) (.flts c) s (.ok (W.ofFlt (csToDouble ((l.map v).foldl csAdd c))), s2)
  | [], _, _, _, h, _ => .ends (nextOf_nil h rfl)
  | a :: l, _, _, c, .item h g, q => .goes (b := .flts (csAdd c (v a))) (nextOf_cons h (by unfold PutAt; rw [q a (by simp)])) (runs_flts g fun b hb => q b (by simp [hb]))
theorem sumFloats : SumFloats @builtinSum := fun _ _ _ W v x it s s1 l s2 st h F q => by
  have k := q st (by simp)
  refine sum_iff.1 ?_; unfold SumAt; rw [h]; refine ⟨nofun, fun _ e => ?_⟩; cases e
  refine ⟨?_, ?_, ?_, fun _ _ _ => ?_⟩ <;> try (intro k'; rw [k] at k'; cases k')
  unfold accOf; rw [k]; simp only [Nat.zero_le, ite_true]; exact runs_flts F fun a ha => q a (by simp [ha])

/-! ### The compensated sum -/
/-- cs_from_double(x) is x with the correction 0.0. cs_add(c, x): the new hi is c.hi + x rounded. For finite c.hi and x with a finite hi, the correction gets the rounding error of this addition, which is a double: hi + e is c.hi + x exactly.
When hi overflows, what is added to the correction is -hi or a NaN, so that it is not finite, and cs_to_double() gives hi alone; it adds the correction when it is finite and not zero. -/
def CsLaw (mk : F64 → CSum) (add : CSum → F64 → CSum) (out : CSum → F64) : Prop :=
  (∀ x, (mk x).hi = x ∧ (mk x).lo = F64.zero false) ∧
  (∀ c x, (add c x).hi = F64.add c.hi x) ∧
  (∀ c x, c.hi.isFinite = true → x.isFinite = true → ∃ e, (add c x).lo = F64.add c.lo e ∧
    ((F64.add c.hi x).isFinite = true → e.isFinite = true ∧ (F64.add c.hi x).toRat + e.toRat = c.hi.toRat + x.toRat) ∧ ((F64.add c.hi x).isFinite = false → e = F64.neg (F64.add c.hi x))) ∧
  ∀ c, (c.lo.isFinite = false ∨ c.lo.isZero = true → out c = c.hi) ∧ (c.lo.isFinite = true → c.lo.isZero = false → out c = F64.add c.hi c.lo)
theorem csLaw : CsLaw csFromDouble csAdd csToDouble := by
  refine ⟨fun _ => ⟨rfl, rfl⟩, fun c x => by unfold csAdd; dsimp only; split <;> rfl, fun c x f1 f2 => ?_, fun c => ?_⟩
  · have fa : ∀ {z : F64}, z.isFinite = true → (F64.abs z).isFinite = true := fun {z} h => by
      exact (PyLean.Binary64.Dk.abs_facts h).2.1
    have com : F64.add x c.hi = F64.add c.hi x := by
      rw [PyLean.Binary64.add_of_finite f1 f2, PyLean.Binary64.add_of_finite f2 f1, Rat.add_comm, Bool.and_comm]
    have n1 := F64.isNaN_false_of_finite f1
    have n2 := F64.isNaN_false_of_finite f2
    by_cases g : F64.ge (F64.abs c.hi) (F64.abs x) = true
    · obtain ⟨_, k, _⟩ := dlFastSumExactI_proven c.hi x n1 n2 g
      refine ⟨F64.add (F64.sub c.hi (F64.add c.hi x)) x, by unfold csAdd; dsimp only; rw [ite_eq_left g], (k f1).2.1, (k f1).2.2⟩
    · have g' : F64.le (F64.abs c.hi) (F64.abs x) = true := by
        unfold F64.ge at g; rw [PyLean.Binary64.le_of_finite (fa f2) (fa f1), decide_eq_true_eq] at g
        rw [PyLean.Binary64.le_of_finite (fa f1) (fa f2), decide_eq_true_eq]
        exact Rat.le_total.resolve_right g
      obtain ⟨_, k, _⟩ := dlFastSumExactI_proven x c.hi n2 n1 g'
      have k := (k f2).2
      unfold PyLean.MathInt.dl_fast_sumI at k; dsimp only at k; rw [com, Rat.add_comm x.toRat] at k
      exact ⟨F64.add (F64.sub x (F64.add c.hi x)) c.hi, by unfold csAdd; dsimp only; rw [ite_eq_right g], k.1, k.2⟩
  · have ne : c.lo.isFinite = true → (F64.ne c.lo (F64.zero false) = true ↔ c.lo.isZero = false) := fun f => by
      unfold F64.ne; rw [PyLean.Binary64.eq_of_finite f (F64.zero_isFinite false), ← Bool.not_eq_true c.lo.isZero, PyLean.Binary64.isZero_iff_toRat f,
        (PyLean.Binary64.isZero_iff_toRat (F64.zero_isFinite false)).1 (by decide)]; simp
    refine ⟨fun h => ?_, fun f z => by unfold csToDouble; rw [ite_eq_left ⟨(ne f).2 z, f⟩]⟩
    unfold csToDouble; rw [ite_eq_right]; rintro ⟨a, b⟩
    rcases h with h | h
    · rw [h] at b; cases b
    · rw [(ne b).1 a] at h; cases h

/-! ### min and max -/
/-- The value of each item is a fixed one, `<` of two values has the truth R, and nothing of this changes the state. -/
structure Ordered (W : World O E S) (c : O → O → Op E S O) (key : Option O) (v : O → O) (R : O → O → Prop) : Prop where
  val : ∀ x s, (key = none ∨ key = some W.none) ∧ v x = x ∨ ∃ k, key = some k ∧ k ≠ W.none ∧ W.call k [x] [] s = (.ok (v x), s)
  cmp : ∀ a b s, ∃ r t, c a b s = (.ok r, s) ∧ W.truth r s = (.ok t, s) ∧ (t = true ↔ R a b)
/-- R is a strict weak order: what is not below b, and b not below c, gives not below. -/
def Weak (R : O → O → Prop) : Prop := (∀ a, ¬R a a) ∧ (∀ a b c, R a b → R b c → R a c) ∧ ∀ a b c, ¬R a b → ¬R b c → ¬R a c
/-- m is the first of the least ones: its value is below the values of all before it, and none behind it is below. -/
def FirstLeast (v : O → O) (R : O → O → Prop) (l : List O) (m : O) : Prop := ∃ l1 l2, l = l1 ++ m :: l2 ∧ (∀ a ∈ l1, R (v m) (v a)) ∧ ∀ a ∈ l2, ¬R (v a) (v m)
/-- min gives the first least item under `<`, max the first one under `>`, so the first of the largest: the item itself, not its value. -/
def MinMaxClosed (f g : ∀ {O E S : Type} [DecidableEq O], World O E S → List O → Option (List (String × O)) → L E S O) : Prop := ∀ (O E S : Type) [DecidableEq O] (W : World O E S) (key : Option O) (v : O → O) (R : O → O → Prop), Weak R →
  let kw := key.map fun k => [("key", k)]
  (Ordered W W.lt key v R → (∀ a b l s, ∃ m, FirstLeast v R (a :: b :: l) m ∧ Gives (f W (a :: b :: l) kw) s (.ok m, s)) ∧
    ∀ x it s s1 l s2, W.iter x s = (.ok it, s1) → Feeds W it s1 l s2 → l ≠ [] → ∃ m, FirstLeast v R l m ∧ Gives (f W [x] kw) s (.ok m, s2)) ∧
  (Ordered W W.gt key v R → (∀ a b l s, ∃ m, FirstLeast v R (a :: b :: l) m ∧ Gives (g W (a :: b :: l) kw) s (.ok m, s)) ∧
    ∀ x it s s1 l s2, W.iter x s = (.ok it, s1) → Feeds W it s1 l s2 → l ≠ [] → ∃ m, FirstLeast v R l m ∧ Gives (g W [x] kw) s (.ok m, s2))
theorem better_quiet {W : World O E S} {c key v R} (Q : Ordered W c key v R) {b : Option (O × O)} {x s} {y : Res E S β} {K : O × O → S → Prop} (h : ∀ p, (b = none → p = (x, v x)) → (∀ q, b = some q → (R (v x) q.2 → p = (x, v x)) ∧ (¬R (v x) q.2 → p = q)) → K p s) :
    Better W c key b x s y K := by
  have g : ∀ K' : O → S → Prop, K' (v x) s → ValOf W key x s y K' := fun K' k => by
    rcases Q.val x s with ⟨e, r⟩ | ⟨f, e, n, r⟩
    · rw [r] at k; exact ⟨fun _ => k, fun f q n => by rcases e with e | e <;> rw [e] at q <;> cases q; exact absurd rfl n⟩
    · subst e; exact ⟨fun q => by rcases q with q | q <;> cases q; exact absurd rfl n, fun _ q _ => by cases q; rw [r]; exact k⟩
  refine g _ ⟨fun e => h _ (fun _ => rfl) (by rw [e]; nofun), fun q e => ?_⟩
  obtain ⟨r, t, h1, h2, h3⟩ := Q.cmp (v x) q.2 s
  rw [h1]; show Ask (W.truth r s) y _; rw [h2]
  refine ⟨fun ht => h _ (by rw [e]; nofun) fun q' e' => ?_, fun ht => h _ (by rw [e]; nofun) fun q' e' => ?_⟩ <;> rw [e] at e' <;> cases e'
  · exact ⟨fun _ => rfl, fun n => absurd (h3.1 ht) n⟩
  · exact ⟨fun n => absurd (h3.2 n) ht, fun _ => rfl⟩
theorem first_snoc {v : O → O} {R} (w : Weak R) {l m x} (h : FirstLeast v R l m) : (R (v x) (v m) → FirstLeast v R (l ++ [x]) x) ∧ (¬R (v x) (v m) → FirstLeast v R (l ++ [x]) m) := by
  obtain ⟨l1, l2, rfl, h1, h2⟩ := h
  refine ⟨fun r => ⟨l1 ++ m :: l2, [], by simp, fun a ha => ?_, by simp⟩, fun r => ⟨l1, l2 ++ [x], by simp, h1, fun a ha => ?_⟩⟩
  · simp only [List.mem_append, List.mem_cons] at ha
    rcases ha with ha | rfl | ha
    · exact w.2.1 _ _ _ r (h1 a ha)
    · exact r
    · exact Classical.byContradiction fun n => w.2.2 _ _ _ n (h2 a ha) r
  · simp only [List.mem_append, List.mem_singleton] at ha; rcases ha with ha | rfl; exact h2 a ha; exact r
theorem over_closed {W : World O E S} {c key v R} (w : Weak R) (Q : Ordered W c key v R) : ∀ {l d m s}, FirstLeast v R d m → ∃ m', FirstLeast v R (d ++ l) m' ∧ OverArgs W c key (.ok m', s) (fun b s' => ((.ok m', s) : Res E S O) = (.ok b.1, s')) l (m, v m) s
  | [], d, m, s, h => ⟨m, by simpa using h, rfl⟩
  | x :: l, d, m, s, h => by
    have h' := first_snoc (x := x) w h
    by_cases r : R (v x) (v m)
    · obtain ⟨m', h1, h2⟩ := over_closed w Q (l := l) (s := s) (h'.1 r)
      refine ⟨m', by simpa using h1, better_quiet Q fun p _ g => ?_⟩; rw [(g _ rfl).1 r]; exact h2
    · obtain ⟨m', h1, h2⟩ := over_closed w Q (l := l) (s := s) (h'.2 r)
      refine ⟨m', by simpa using h1, better_quiet Q fun p _ g => ?_⟩; rw [(g _ rfl).2 r]; exact h2
theorem iter_closed {W : World O E S} {c key v R it} (w : Weak R) (Q : Ordered W c key v R) : ∀ {l d m s s2}, Feeds W it s l s2 → FirstLeast v R d m → ∃ m', FirstLeast v R (d ++ l) m' ∧ Runs (IterTurn W c key it) (some (m, v m)) s (.ok (some (m', v m')), s2)
  | [], d, m, s, _, F, h => ⟨m, by simpa using h, .ends (nextOf_nil F rfl)⟩
  | x :: l, d, m, s, _, .item n F, h => by
    have h' := first_snoc (x := x) w h
    by_cases r : R (v x) (v m)
    · obtain ⟨m', h1, h2⟩ := iter_closed w Q (l := l) F (h'.1 r)
      exact ⟨m', by simpa using h1, .goes (nextOf_cons n (better_quiet Q fun p _ g => by rw [(g _ rfl).1 r])) h2⟩
    · obtain ⟨m', h1, h2⟩ := iter_closed w Q (l := l) F (h'.2 r)
      exact ⟨m', by simpa using h1, .goes (nextOf_cons n (better_quiet Q fun p _ g => by rw [(g _ rfl).2 r])) h2⟩
theorem minMax_closed [DecidableEq O] {W : World O E S} {less : Bool} {key v R} (w : Weak R) (Q : Ordered W (if less = true then W.lt else W.gt) key v R) :
    (∀ a b l s, ∃ m, FirstLeast v R (a :: b :: l) m ∧ Gives (minMax W (a :: b :: l) (key.map fun k => [("key", k)]) less) s (.ok m, s)) ∧
    ∀ x it s s1 l s2, W.iter x s = (.ok it, s1) → Feeds W it s1 l s2 → l ≠ [] → ∃ m, FirstLeast v R l m ∧ Gives (minMax W [x] (key.map fun k => [("key", k)]) less) s (.ok m, s2) := by
  have one : ∀ a, FirstLeast v R [a] a := fun a => ⟨[], [], rfl, by simp, by simp⟩
  have names : ∀ {name} {s : S} {y : Res E S O} {K : Option O → Option O → S → Prop}, K key none s → NamesOf W name ((key.map fun k => [("key", k)]).getD []) s y K := fun k => by
    cases key with
    | none => exact ⟨fun q => absurd q (by simp), fun _ => ⟨fun l k v r e => (by cases l <;> cases e), fun _ => k⟩⟩
    | some f => exact ⟨fun q => absurd q (by simp), fun _ => ⟨fun l k v r e _ n => (by
        rcases l with _ | ⟨_, _ | _⟩ <;> cases e; exact absurd rfl n), fun _ => k⟩⟩
  constructor
  · intro a b l s
    obtain ⟨m, h1, h2⟩ := over_closed w Q (l := b :: l) (s := s) (one a)
    refine ⟨m, h1, minMax_iff.1 ⟨nofun, fun _ => names ⟨fun _ => ⟨nofun, fun _ x l' e => ?_⟩, nofun⟩⟩⟩
    cases e; exact better_quiet Q fun p g _ => by rw [g rfl]; exact h2
  · intro x it s s1 l s2 hi F n
    match l, F, n with
    | a :: l, .item hn F, _ =>
      obtain ⟨m, h1, h2⟩ := iter_closed w Q F (one a)
      refine ⟨m, h1, minMax_iff.1 ⟨nofun, fun _ => names ⟨fun q => absurd q (by simp), fun _ e => ?_⟩⟩⟩
      cases e; rw [hi]
      exact ⟨_, .goes (nextOf_cons hn (better_quiet Q fun p g _ => by rw [g rfl])) h2, fun _ e => by cases e; rfl, nofun⟩
theorem minMaxClosed : MinMaxClosed @builtinMin @builtinMax := fun _ _ _ _ _ _ _ _ w => ⟨fun Q => minMax_closed (less := true) w Q, fun Q => minMax_closed (less := false) w Q⟩
end PyLean.CoreLibs.Blt

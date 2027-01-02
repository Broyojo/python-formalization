import PyLean.CoreLibs.Ucf.Laws
import PyLean.CoreLibs.Ucn.Proofs

/-! The canonical order: a function that gives it, and the two sorts. -/

namespace PyLean.CoreLibs.Ucf
open PyLean.CoreLibs
variable (D : Db)

/-- c goes behind the characters in front that it has to let pass. -/
def ins (c : Nat) : List Nat → List Nat
  | [] => [c]
  | y :: l => if 0 < D.ccc y ∧ D.ccc y < D.ccc c then y :: ins c l else c :: y :: l
def canon (l : List Nat) : List Nat := l.foldr (ins D) []
@[simp] theorem canon_nil : canon D [] = [] := rfl
@[simp] theorem canon_cons (c : Nat) (l : List Nat) : canon D (c :: l) = ins D c (canon D l) := rfl
theorem canon_app (p l : List Nat) : canon D (p ++ l) = p.foldr (ins D) (canon D l) := by simp [canon]
theorem canon_right (p : List Nat) {l m : List Nat} (h : canon D l = canon D m) : canon D (p ++ l) = canon D (p ++ m) := by rw [canon_app, canon_app, h]

theorem ins_swap (a b : Nat) (h : Reorderable D a b) (x : List Nat) : ins D a (ins D b x) = ins D b (ins D a x) := by
  obtain ⟨h1, h2⟩ := h
  have n : ¬ D.ccc a < D.ccc b := by omega
  induction x with
  | nil => simp [ins, h1, h2, n]
  | cons y l ih =>
    by_cases c1 : 0 < D.ccc y ∧ D.ccc y < D.ccc b
    · have c2 : 0 < D.ccc y ∧ D.ccc y < D.ccc a := ⟨c1.1, by omega⟩
      simp only [ins, c1, c2, and_self, if_true, ih]
    · by_cases c2 : 0 < D.ccc y ∧ D.ccc y < D.ccc a
      · have c3 : ¬ D.ccc y < D.ccc b := fun z => c1 ⟨c2.1, z⟩
        simp only [ins, c2, c3, h1, h2, and_self, and_false, if_true, if_false]
      · simp only [ins, c1, c2, h1, h2, n, and_self, and_false, if_true, if_false]
theorem canon_swaps {s t : List Nat} (h : Swaps D s t) : canon D s = canon D t := by
  induction h with
  | refl => rfl
  | step r _ ih => rw [← ih]; apply canon_right; simp [ins_swap D _ _ r]
theorem swaps_trans {s t u : List Nat} (a : Swaps D s t) (b : Swaps D t u) : Swaps D s u := by
  induction a with
  | refl => exact b
  | step r _ ih => exact .step r (ih b)
theorem swaps_cons (c : Nat) {s t : List Nat} (a : Swaps D s t) : Swaps D (c :: s) (c :: t) := by
  induction a with
  | refl => exact .refl _
  | @step p q t a b r _ ih => exact .step (p := c :: p) r ih
theorem swaps_ins (c : Nat) (l : List Nat) : Swaps D (c :: l) (ins D c l) := by
  induction l with
  | nil => exact .refl _
  | cons y l ih =>
    unfold ins; split
    · rename_i h; exact .step (p := []) h (swaps_cons D y ih)
    · exact .refl _
theorem swaps_canon (l : List Nat) : Swaps D l (canon D l) := by
  induction l with
  | nil => exact .refl _
  | cons c l ih => exact swaps_trans D (swaps_cons D c ih) (swaps_ins D c _)
/-- Canonical, from left to right -/
def Steady : List Nat → Prop
  | a :: b :: l => ¬ Reorderable D a b ∧ Steady (b :: l)
  | _ => True
theorem canonical_iff (s : List Nat) : Canonical D s ↔ Steady D s := by
  constructor
  · intro h
    induction s with
    | nil => trivial
    | cons a s ih =>
      have t := ih fun p x y q e => h (a :: p) x y q (by rw [e]; rfl)
      cases s with
      | nil => trivial
      | cons b s => exact ⟨h [] a b s rfl, t⟩
  · intro h p
    induction p generalizing s with
    | nil => rintro a b q rfl; exact h.1
    | cons x p ih =>
      rintro a b q rfl
      cases p with
      | nil => exact ih _ h.2 a b q rfl
      | cons y p => exact ih _ h.2 a b q rfl
theorem steady_ins (c : Nat) (l : List Nat) (h : Steady D l) : Steady D (ins D c l) := by
  induction l with
  | nil => trivial
  | cons y l ih =>
    unfold ins; split
    · rename_i k
      cases l with
      | nil => exact ⟨fun r => by have := r.2; omega, trivial⟩
      | cons z l =>
        have := ih h.2
        unfold ins at this ⊢
        split at this
        · rename_i m; rw [if_pos m]; exact ⟨h.1, this⟩
        · rename_i m; rw [if_neg m]; exact ⟨fun r => by have := r.2; omega, this⟩
    · rename_i k; exact ⟨k, h⟩
theorem steady_canon (l : List Nat) : Steady D (canon D l) := by
  induction l with
  | nil => trivial
  | cons c l ih => exact steady_ins D c _ ih
theorem canon_steady (s : List Nat) (h : Steady D s) : canon D s = s := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    cases s with
    | nil => rfl
    | cons b s =>
      rw [canon_cons, ih h.2]
      unfold ins; exact if_neg h.1
/-- The text in canonical order is the only one. -/
theorem order_iff (l t : List Nat) : (Swaps D l t ∧ Canonical D t) ↔ t = canon D l := by
  constructor
  · rintro ⟨a, b⟩; rw [canon_swaps D a, canon_steady D t ((canonical_iff D t).1 b)]
  · rintro rfl; exact ⟨swaps_canon D l, (canonical_iff D _).2 (steady_canon D l)⟩

/-! A run -/
/-- Nothing, or a text that begins with a starter -/
def Front (t : List Nat) : Prop := ∀ z l, t = z :: l → D.ccc z = 0
theorem canon_front {t : List Nat} (h : Front D t) : Front D (canon D t) := by
  cases t with
  | nil => intro z l e; simp at e
  | cons a t =>
    have := h a t rfl
    intro z l e
    rw [canon_cons] at e
    cases x : canon D t with
    | nil => rw [x] at e; simp [ins] at e; rw [← e.1]; exact this
    | cons y m => rw [x] at e; simp [ins, this] at e; rw [← e.1]; exact this
theorem ins_app (c : Nat) (l t : List Nat) (h : Front D t) : ins D c (l ++ t) = ins D c l ++ t := by
  induction l with
  | nil =>
    cases t with
    | nil => rfl
    | cons z t => simp [ins, h z t rfl]
  | cons y l ih =>
    simp only [List.cons_append, ins]
    split
    · rw [ih]; rfl
    · rfl
theorem canon_split (r t : List Nat) (h : Front D t) : canon D (r ++ t) = canon D r ++ canon D t := by
  induction r with
  | nil => rfl
  | cons c r ih => rw [List.cons_append, canon_cons, ih, ins_app D c _ _ (canon_front D h)]; rfl
theorem ins_pass (c : Nat) (lo hi : List Nat) (h1 : ∀ y ∈ lo, 0 < D.ccc y ∧ D.ccc y < D.ccc c) (h2 : ∀ y ∈ hi, D.ccc c ≤ D.ccc y) : ins D c (lo ++ hi) = lo ++ c :: hi := by
  induction lo with
  | nil =>
    cases hi with
    | nil => rfl
    | cons y hi => have := h2 y (by simp); simp only [List.nil_append, ins]; rw [if_neg (by omega)]
  | cons y lo ih =>
    simp only [List.cons_append, ins]
    rw [if_pos (h1 y (by simp)), ih fun z hz => h1 z (by simp [hz])]
def part (l : List Nat) (c : Nat) : List Nat := l.filter fun x => D.ccc x = c
theorem ordered_eq (l : List Nat) : Ucn.ordered D.classes l = (List.range 256).flatMap (part D l) := rfl
theorem ccc_lt (c : Nat) : D.ccc c < 256 := Nat.mod_lt _ (by decide)
theorem range_split (c : Nat) (h : c < 256) : List.range 256 = List.range c ++ c :: List.range' (c + 1) (255 - c) := by
  have a := List.range'_append_1 (s := 0) (m := c) (n := 256 - c)
  rw [show c + (256 - c) = 256 by omega] at a
  rw [List.range_eq_range', List.range_eq_range', ← a, show 0 + c = c by omega, show 256 - c = (255 - c) + 1 by omega, List.range'_succ]
theorem ordered_cons (c : Nat) (l : List Nat) (h : ∀ x ∈ l, 0 < D.ccc x) : Ucn.ordered D.classes (c :: l) = ins D c (Ucn.ordered D.classes l) := by
  have lt := ccc_lt D c
  have other (d : Nat) (n : d ≠ D.ccc c) : part D (c :: l) d = part D l d := by
    unfold part; rw [List.filter_cons, if_neg (by simpa using fun e => n e.symm)]
  have same : part D (c :: l) (D.ccc c) = c :: part D l (D.ccc c) := by unfold part; rw [List.filter_cons, if_pos (by simp)]
  rw [ordered_eq, ordered_eq, range_split _ lt]
  simp only [List.flatMap_append, List.flatMap_cons]
  rw [Ucn.flat_congr (l := List.range (D.ccc c)) (g := part D l) fun d hd => other d (by rw [List.mem_range] at hd; omega),
    Ucn.flat_congr (l := List.range' (D.ccc c + 1) (255 - D.ccc c)) (g := part D l) fun d hd => other d (by rw [List.mem_range'_1] at hd; omega), same]
  rw [ins_pass]
  · rfl
  · intro y hy
    simp only [List.mem_flatMap, List.mem_range, part, List.mem_filter, decide_eq_true_eq] at hy
    obtain ⟨d, a, b, e⟩ := hy
    exact ⟨h y b, by omega⟩
  · intro y hy
    simp only [List.mem_append, List.mem_flatMap, List.mem_range'_1, part, List.mem_filter, decide_eq_true_eq] at hy
    rcases hy with ⟨_, e⟩ | ⟨d, a, _, e⟩ <;> omega
theorem ordered_canon (l : List Nat) (h : ∀ x ∈ l, 0 < D.ccc x) : Ucn.ordered D.classes l = canon D l := by
  induction l with
  | nil => simp [ordered_eq, part, Ucn.flat_nil, canon]
  | cons c l ih => rw [ordered_cons D c l fun x hx => h x (by simp [hx]), ih fun x hx => h x (by simp [hx])]; rfl

/-! The counting sort -/
theorem set_split (A B C : List Nat) (x y : Nat) (i : Nat) (h : i = A.length + B.length) : (A ++ (B ++ x :: C)).set i y = A ++ (B ++ y :: C) := by subst h; simp
def add (f : Nat → Nat) (c : Nat) : Nat → Nat := fun d => if d = c then f d + 1 else f d
theorem count_law (run : List Nat) (f : Nat → Nat) (d : Nat) : run.foldl (fun f code => add f (D.ccc code)) f d = f d + (part D run d).length := by
  induction run generalizing f with
  | nil => rfl
  | cons x run ih =>
    rw [List.foldl_cons, ih]
    unfold add part
    rw [List.filter_cons]
    by_cases e : d = D.ccc x
    · simp [e]; omega
    · simp [e, Ne.symm e]
/-- The number of characters of a class below c -/
def below (run : List Nat) (c : Nat) : Nat := ((List.range c).flatMap (part D run)).length
theorem below_succ (run : List Nat) (c : Nat) : below D run (c + 1) = below D run c + (part D run c).length := by simp [below, List.range_succ]
theorem starts_law (run : List Nat) (n : Nat) (f : Nat → Nat) (h : ∀ d, f d = (part D run d).length) :
    ∃ g, (List.range n).foldl (fun (p : (Nat → Nat) × Nat) i => (fun d => if d = i then p.2 else p.1 d, p.2 + p.1 i)) (f, 0) = (g, below D run n) ∧ ∀ d, g d = if d < n then below D run d else f d := by
  induction n with
  | zero => exact ⟨f, rfl, by simp⟩
  | succ n ih =>
    obtain ⟨g, e, k⟩ := ih
    rw [List.range_succ, List.foldl_append, e]
    refine ⟨fun d => if d = n then below D run n else g d, ?_, ?_⟩
    · simp only [List.foldl_cons, List.foldl_nil, Prod.mk.injEq, true_and]
      rw [k, if_neg (by omega), h, below_succ]
    · intro d
      dsimp only
      by_cases a : d = n
      · simp [a]
      · rw [if_neg a, k]
        by_cases b : d < n
        · rw [if_pos b, if_pos (by omega)]
        · rw [if_neg b, if_neg (by omega)]
theorem fill_law (run p r : List Nat) (e : run = p ++ r) (g : Nat → Nat) (hg : ∀ d, d < 256 → g d = below D run d + (part D p d).length) (J : Nat → List Nat) (hJ : ∀ d, (part D p d).length + (J d).length = (part D run d).length) (tail : List Nat) :
    (r.foldl (fun (q : (Nat → Nat) × List Nat) code => (add q.1 (D.ccc code), q.2.set (q.1 (D.ccc code)) code)) (g, (List.range 256).flatMap (fun d => part D p d ++ J d) ++ tail)).2 = (List.range 256).flatMap (part D run) ++ tail := by
  induction r generalizing p g J with
  | nil =>
    simp only [List.append_nil] at e; subst e
    have : ∀ d, J d = [] := fun d => List.length_eq_zero_iff.1 (by have := hJ d; omega)
    simp [this]
  | cons x r ih =>
    have lt := ccc_lt D x
    have px (d : Nat) : part D (p ++ [x]) d = if d = D.ccc x then part D p d ++ [x] else part D p d := by
      unfold part; rw [List.filter_append]
      by_cases a : d = D.ccc x
      · simp [a]
      · simp [a, Ne.symm a]
    have len (d : Nat) : (part D run d).length = (part D (p ++ [x]) d).length + (part D r d).length := by rw [e, show p ++ x :: r = (p ++ [x]) ++ r by simp]; unfold part; rw [List.filter_append, List.length_append]
    obtain ⟨j, js, ej⟩ : ∃ j js, J (D.ccc x) = j :: js := by
      cases q : J (D.ccc x) with
      | nil => have a := hJ (D.ccc x); have b := len (D.ccc x); rw [px, if_pos rfl, List.length_append] at b; rw [q] at a; simp at a b; omega
      | cons j js => exact ⟨j, js, rfl⟩
    rw [List.foldl_cons]
    have place : ((List.range 256).flatMap (fun d => part D p d ++ J d) ++ tail).set (g (D.ccc x)) x = (List.range 256).flatMap (fun d => part D (p ++ [x]) d ++ (if d = D.ccc x then js else J d)) ++ tail := by
      rw [range_split _ lt]
      simp only [List.flatMap_append, List.flatMap_cons]
      rw [Ucn.flat_congr (l := List.range (D.ccc x)) (f := fun d => part D (p ++ [x]) d ++ (if d = D.ccc x then js else J d)) (g := fun d => part D p d ++ J d) fun d hd => by
          have : d ≠ D.ccc x := by rw [List.mem_range] at hd; omega
          rw [px, if_neg this, if_neg this],
        Ucn.flat_congr (l := List.range' (D.ccc x + 1) (255 - D.ccc x)) (f := fun d => part D (p ++ [x]) d ++ (if d = D.ccc x then js else J d)) (g := fun d => part D p d ++ J d) fun d hd => by
          have : d ≠ D.ccc x := by rw [List.mem_range'_1] at hd; omega
          rw [px, if_neg this, if_neg this]]
      simp only [px, if_true]; rw [ej, hg _ lt]
      have bl : below D run (D.ccc x) = ((List.range (D.ccc x)).flatMap fun d => part D p d ++ J d).length := by
        unfold below; rw [List.length_flatMap, List.length_flatMap]
        congr 1; apply List.map_congr_left; intro d _; rw [List.length_append]; exact (hJ d).symm
      have := set_split ((List.range (D.ccc x)).flatMap fun d => part D p d ++ J d) (part D p (D.ccc x)) (js ++ (((List.range' (D.ccc x + 1) (255 - D.ccc x)).flatMap fun d => part D p d ++ J d) ++ tail)) j x (below D run (D.ccc x) + (part D p (D.ccc x)).length) (by rw [bl])
      simpa using this
    rw [place]
    refine ih (p ++ [x]) (by rw [e]; simp) _ ?_ _ ?_
    · intro d hd
      show add g (D.ccc x) d = _
      unfold add; rw [px, hg d hd]
      by_cases a : d = D.ccc x
      · simp [a]; omega
      · simp [a]
    · intro d
      rw [px]
      by_cases a : d = D.ccc x
      · subst a; have := hJ (D.ccc x); rw [ej] at this; simp at this ⊢; omega
      · rw [if_neg a, if_neg a]; exact hJ d
theorem blocks (run : List Nat) : ∀ (cs : List Nat) (buf : List Nat), (cs.flatMap (part D run)).length ≤ buf.length → cs.Nodup → ∃ (J : Nat → List Nat) (tail : List Nat), (∀ d ∈ cs, (J d).length = (part D run d).length) ∧ buf = cs.flatMap J ++ tail := by
  intro cs
  induction cs with
  | nil => intro buf _ _; exact ⟨fun _ => [], buf, by simp, by simp⟩
  | cons c cs ih =>
    intro buf h nd
    rw [List.flatMap_cons, List.length_append] at h
    rw [List.nodup_cons] at nd
    obtain ⟨J, tail, a, b⟩ := ih (buf.drop (part D run c).length) (by rw [List.length_drop]; omega) nd.2
    refine ⟨fun d => if d = c then buf.take (part D run c).length else J d, tail, ?_, ?_⟩
    · intro d hd
      by_cases e : d = c
      · subst e; simp; omega
      · simp only [e, if_false]; exact a d (by simpa [e] using hd)
    · rw [List.flatMap_cons, if_pos rfl, Ucn.flat_congr (l := cs) (g := J) fun d hd => if_neg (by rintro rfl; exact nd.1 hd), List.append_assoc, ← b, List.take_append_drop]
theorem copy_law (a b x y : List Nat) (buf : List Nat) (h : x.length = y.length) (hb : ∀ i, i < x.length → buf.getD i 0 = x.getD i 0) :
    (List.range x.length).foldl (fun data i => data.set (a.length + i) (buf.getD i 0)) (a ++ y ++ b) = a ++ x ++ b := by
  suffices key : ∀ n, n ≤ x.length → (List.range n).foldl (fun data i => data.set (a.length + i) (buf.getD i 0)) (a ++ y ++ b) = a ++ (x.take n ++ y.drop n) ++ b by
    have := key x.length (Nat.le_refl _)
    rw [this, List.take_length, h, List.drop_length, List.append_nil]
  intro n hn
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih (by omega), List.foldl_cons, List.foldl_nil, hb n (by omega)]
    obtain ⟨z, zs, e⟩ : ∃ z zs, y.drop n = z :: zs := by
      cases q : y.drop n with
      | nil => have := congrArg List.length q; simp at this; omega
      | cons z zs => exact ⟨z, zs, rfl⟩
    have e' : y.drop (n + 1) = zs := by rw [← List.drop_drop, e]; rfl
    rw [e, e']
    have t : x.take (n + 1) = x.take n ++ [x.getD n 0] := by rw [List.take_succ]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show n < x.length by omega)]
    rw [t]
    have := set_split a (x.take n) (zs ++ b) z (x.getD n 0) (a.length + n) (by rw [List.length_take]; omega)
    simpa using this
theorem counting_law (a run b buf : List Nat) (h : run.length ≤ buf.length) : counting D (a ++ run ++ b) a.length (a.length + run.length) buf = a ++ Ucn.ordered D.classes run ++ b := by
  have hr : ((a ++ run ++ b).drop a.length).take (a.length + run.length - a.length) = run := by
    rw [show a.length + run.length - a.length = run.length by omega, List.append_assoc, List.drop_left, List.take_left]
  have ol := Ucn.ordered_length D.classes run
  rw [ordered_eq] at ol ⊢
  obtain ⟨J, tail, j1, j2⟩ := blocks D run (List.range 256) buf (by rw [ol]; exact h) List.nodup_range
  obtain ⟨g, g1, g2⟩ := starts_law D run 256 (run.foldl (fun f code => add f (D.ccc code)) fun _ => 0) fun d => by rw [count_law]; omega
  have f := fill_law D run [] run rfl g (fun d hd => by rw [g2, if_pos hd]; simp [part]) (fun d => if d < 256 then J d else part D run d) (fun d => by
    by_cases q : d < 256
    · simp [q, part]; simpa [part] using j1 d (by simpa using q)
    · simp [q, part]) tail
  rw [Ucn.flat_congr (l := List.range 256) (g := J) fun d hd => by rw [List.mem_range] at hd; simp [part, hd], ← j2] at f
  unfold counting
  simp only [hr]
  show (List.range (a.length + run.length - a.length)).foldl _ _ = _
  have g1' : (List.range 256).foldl (fun (p : (Nat → Nat) × Nat) i => (fun d => if d = i then p.2 else p.1 d, p.2 + p.1 i)) (run.foldl (fun f code => fun d => if d = D.ccc code then f d + 1 else f d) (fun _ => 0), 0) = (g, below D run 256) := g1
  rw [g1']
  rw [show a.length + run.length - a.length = ((List.range 256).flatMap (part D run)).length by rw [ol]; omega]
  apply copy_law
  · exact ol
  · intro i hi
    have f' : (run.foldl (fun (q : (Nat → Nat) × List Nat) code => ((fun d => if d = D.ccc code then q.1 d + 1 else q.1 d), q.2.set (q.1 (D.ccc code)) code)) (g, buf)).2 = (List.range 256).flatMap (part D run) ++ tail := f
    rw [f', List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

end PyLean.CoreLibs.Ucf

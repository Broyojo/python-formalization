import PyLean.CoreLibs.Cht.Laws

/-! The laws hold for the functions as they are written, and leave one answer for each of them. -/

namespace PyLean.CoreLibs.Cht

theorem drop_mid {A : Type} (a : List A) (e : A) (l : List A) : (a ++ e :: l).drop (a.length + 1) = l := by
  induction a with
  | nil => rfl
  | cons x a ih => simpa using ih
theorem take_mid {A : Type} (a : List A) (e : A) (l : List A) : (a ++ e :: l).take (a.length + 1) = a ++ [e] := by
  induction a with
  | nil => simp
  | cons x a ih => simpa using ih
theorem hashPtr_says (a b : Nat) (ha : a < 2 ^ 60) (hb : b < 16) : hashPtr_ (16 * a + b) = 2 ^ 60 * b + a := by
  unfold hashPtr_
  rw [show (16 * a + b) >>> 4 = a by rw [Nat.shiftRight_eq_div_pow]; omega, Nat.or_comm, Nat.shiftLeft_eq, Nat.or_mod_two_pow, Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega),
    show (16 * a + b) * 2 ^ 60 % 2 ^ 64 = 2 ^ 60 * b by omega, ← Nat.two_pow_add_eq_or_of_lt ha]
theorem double_end (s : Nat) (h : s ≤ 2 ^ 63) (n k : Nat) (h1 : k ≤ 63) (h2 : 64 ≤ n + k) (h3 : ∀ j, j < k → 2 ^ j < s) : ∃ m, double_ s n (2 ^ k) = some (2 ^ m) ∧ s ≤ 2 ^ m ∧ ∀ j, s ≤ 2 ^ j → m ≤ j := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    unfold double_
    by_cases h4 : 2 ^ k < s
    · have h5 : k < 63 := by
        rcases Nat.lt_or_ge k 63 with h5 | h5
        · exact h5
        · have : 2 ^ 63 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) h5
          omega
      have h6 : 2 ^ k * 2 % 2 ^ 64 = 2 ^ (k + 1) := by
        rw [← Nat.pow_succ]; exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))
      rw [ite_eq_left h4, h6]
      refine ih (k + 1) (by omega) (by omega) ?_
      intro j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h7 | h7
      · exact h3 j h7
      · subst h7; exact h4
    · rw [ite_eq_right h4]
      refine ⟨k, rfl, by omega, fun j hj => ?_⟩
      rcases Nat.lt_or_ge j k with h7 | h7
      · have := h3 j h7; omega
      · exact h7
theorem double_zero (s : Nat) (h : 0 < s) (n : Nat) : double_ s n 0 = none := by
  induction n with
  | zero => rfl
  | succ n ih => unfold double_; rw [ite_eq_left h]; exact ih
theorem double_none (s : Nat) (h : 2 ^ 63 < s) (n k : Nat) (h1 : k ≤ 63) : double_ s n (2 ^ k) = none := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    unfold double_
    have : 2 ^ k ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) h1
    rw [ite_eq_left (by omega)]
    rcases Nat.lt_or_ge k 63 with h5 | h5
    · rw [show 2 ^ k * 2 % 2 ^ 64 = 2 ^ (k + 1) by rw [← Nat.pow_succ]; exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))]
      exact ih (k + 1) (by omega)
    · have : k = 63 := by omega
      subst this; exact double_zero s (by omega) n
theorem round_says (s : Nat) : (s < 16 → roundSize_ s = some 16) ∧ (2 ^ 63 < s → roundSize_ s = none) ∧ (16 ≤ s → s ≤ 2 ^ 63 → ∃ k, roundSize_ s = some (2 ^ k) ∧ s ≤ 2 ^ k ∧ ∀ j, s ≤ 2 ^ j → k ≤ j) := by
  unfold roundSize_
  refine ⟨fun h => by rw [ite_eq_left h], fun h => ?_, fun h h2 => ?_⟩
  · rw [ite_eq_right (by omega)]; exact double_none s h 65 0 (by omega)
  · rw [ite_eq_right (by omega)]; exact double_end s h2 65 0 (by omega) (by omega) (by intro j hj; omega)
theorem round_pos {s n : Nat} (h : roundSize_ s = some n) : 0 < n := by
  obtain ⟨a, b, c⟩ := round_says s
  rcases Nat.lt_or_ge s 16 with h1 | h1
  · rw [a h1] at h; cases h; decide
  rcases Nat.lt_or_ge (2 ^ 63) s with h2 | h2
  · rw [b h2] at h; cases h
  obtain ⟨k, h3, _, _⟩ := c h1 h2
  rw [h3] at h; cases h; exact Nat.pow_pos (by decide)

section
variable {K V S : Type}
theorem move_get {n : Nat} (hn : 0 < n) (l : List (Ent K V)) (bs : List (List (Ent K V))) (j : Nat) (hl : bs.length = n) (hj : j < n) :
    (l.foldl (fun bs e => bs.modify (e.hash &&& (n - 1)) (prepend_ · e)) bs)[j]? = some ((l.filter fun e => decide (e.hash &&& (n - 1) = j)).reverse ++ bs[j]?.getD []) := by
  induction l generalizing bs with
  | nil => simp [List.getElem?_eq_getElem (hl ▸ hj)]
  | cons e l ih =>
    rw [List.foldl_cons, ih _ (by simpa using hl)]
    have hb : bs[j]? = some bs[j] := List.getElem?_eq_getElem (hl ▸ hj)
    by_cases h : e.hash &&& (n - 1) = j
    · simp [h, List.getElem?_modify, hb, prepend_]
    · simp [h, List.getElem?_modify, hb]
theorem move_length (n : Nat) (l : List (Ent K V)) (bs : List (List (Ent K V))) : (l.foldl (fun bs e => bs.modify (e.hash &&& (n - 1)) (prepend_ · e)) bs).length = bs.length := by
  induction l generalizing bs with
  | nil => rfl
  | cons e l ih => rw [List.foldl_cons, ih]; simp
theorem rehash_iff {t : Tab K V S} {s : S} {r} {g : Option Nat} (pos : ∀ n, g = some n → 0 < n) : RehashTo t s r g ↔ r = rehashTo_ t g s := by
  unfold RehashTo rehashTo_
  rcases g with _ | n
  · simp
  · simp only [reduceCtorEq, false_imp_iff, true_and, Option.some.injEq, forall_eq']
    by_cases h2 : n = t.nbuckets
    · simp [h2]
    · rcases h3 : t.alloc.malloc (n * 8) s with ⟨_ | _, s1⟩
      · simp [h2, h3]
      · have hn := pos n rfl
        simp only [h2, false_imp_iff, true_and, ne_eq, not_false_iff, true_imp_iff, Bool.true_eq_false, ite_false, ← List.foldl_flatten]
        constructor
        · rintro ⟨bs, h4, h5, h6⟩
          rw [h4]
          have : bs = t.buckets.flatten.foldl (fun bs e => bs.modify (e.hash &&& (n - 1)) (prepend_ · e)) (List.replicate n []) := by
            apply List.ext_getElem?
            intro j
            rcases Nat.lt_or_ge j n with h7 | h7
            · rw [h6 j h7, move_get hn _ _ _ (by simp) h7]; simp [h7]
            · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by rw [move_length]; simpa using h7)]
          rw [this]
        · rintro rfl
          refine ⟨_, rfl, by rw [move_length]; simp, fun j h7 => ?_⟩
          rw [move_get hn _ _ _ (by simp) h7]; simp [h7]
theorem each_append (f : K → V → S → Int × S) (a b : List (Ent K V)) (s : S) : each_ f (a ++ b) s = (if (each_ f a s).1 ≠ 0 then each_ f a s else each_ f b (each_ f a s).2) := by
  induction a generalizing s with
  | nil => simp [each_]
  | cons e a ih =>
    simp only [List.cons_append, each_]
    by_cases h : (f e.key e.val s).1 = 0
    · simp [h, ih]
    · simp [h]
theorem foreach_flat (t : List (List (Ent K V))) (f : K → V → S → Int × S) (s : S) : foreachIn_ f t s = each_ f t.flatten s := by
  induction t generalizing s with
  | nil => rfl
  | cons l t ih => simp only [foreachIn_, List.flatten_cons, each_append, ih]
theorem each_iff {U : Type} {f : Tab K V S → K → V → Option U → S → Int × S} {t : Tab K V S} {u : Option U} {l : List (Ent K V)} {s : S} {r} : Each f t u r l s ↔ r = each_ (fun k v => f t k v u) l s := by
  induction l generalizing s with
  | nil => rfl
  | cons e l ih =>
    simp only [Each, each_, ih]
    by_cases h : (f t e.key e.val u s).1 = 0 <;> simp [h]
theorem new_iff {W : World K V S} {h c dk dv a s r} : NewSays W h c dk dv a s r ↔ r = newFull_ W h c dk dv a s := by
  have red : ∀ P : Alloc K V S → Prop, (∀ m, (a = none → m = W.mem) → (∀ x, a = some x → m = x) → P m) ↔ P (a.getD W.mem) := by
    intro P; rcases a with _ | a <;> simp
  unfold NewSays newFull_
  rw [red]
  generalize a.getD W.mem = m
  rcases h1 : m.malloc 80 s with ⟨_ | _, s1⟩
  · simp [h1]
  simp only [h1, Bool.true_eq_false, false_imp_iff, true_and, true_imp_iff, forall_eq]
  rcases h2 : m.malloc 128 s1 with ⟨_ | _, s2⟩
  · simp [h2]
  simp only [h2, Bool.true_eq_false, false_imp_iff, true_and, true_imp_iff]
  rcases h with _ | f <;> rcases c with _ | g <;> simp
theorem destroyEntry_says (t : Tab K V S) (e : Ent K V) (s s1 s2 : S) (a : t.dropKey = none → s1 = s) (b : ∀ f, t.dropKey = some f → s1 = f e.key s) (c : t.dropVal = none → s2 = s1) (d : ∀ f, t.dropVal = some f → s2 = f e.val s1) : destroyEntry_ t e s = t.alloc.free (.entry e) s2 := by
  unfold destroyEntry_
  rcases h : t.dropKey with _ | f <;> rcases h2 : t.dropVal with _ | g <;> simp_all
theorem clear_says (t : Tab K V S) (s : S) : clear_ t s = (rehash_ { t with nentries := 0, buckets := t.buckets.map fun _ => [] } (t.buckets.flatten.foldl (fun s e => destroyEntry_ t e s) s)).map fun r => (r.1.2, r.2) := by
  have : ∀ (bs : List (List (Ent K V))) (a : List (List (Ent K V))) (s : S), bs.foldl (fun r l => (r.1 ++ [init_ l], l.foldl (fun s e => destroyEntry_ t e s) r.2)) (a, s) = (a ++ bs.map fun _ => [], bs.flatten.foldl (fun s e => destroyEntry_ t e s) s) := by
    intro bs
    induction bs with
    | nil => intro a s; simp
    | cons l bs ih => intro a s; rw [List.foldl_cons, ih]; simp [init_]
  unfold clear_; simp only [this, List.nil_append]
theorem destroy_says (t : Tab K V S) (s : S) : destroy_ t s = t.alloc.free .table (t.alloc.free (.buckets t.nbuckets) (t.buckets.flatten.foldl (fun s e => destroyEntry_ t e s) s)) := by
  unfold destroy_; rw [List.foldl_flatten]
theorem set_iff {W : World K V S} {t : Tab K V S} {k : K} {v : V} {s : S} {r} : SetSays fns W t k v s r ↔ r = set_ W t k v s := by
  unfold SetSays set_
  simp only [show (fns.rehash : Tab K V S → S → _) = rehash_ from rfl]
  rcases h1 : t.alloc.malloc 32 s with ⟨_ | _, s1⟩
  · simp
  have red : ∀ P : Nat → S → Prop, HashOf fns W t.hash k s1 P ↔ P (callHash W t.hash k s1).1 (callHash W t.hash k s1).2 := by
    intro P; unfold HashOf callHash; rcases t.hash with _ | f <;> simp [fns]
  simp only [Bool.true_eq_false, false_imp_iff, true_and, true_imp_iff, red]
  rcases h2 : high (t.nentries + 1) t.nbuckets
  · simp [place, prepend_]
  · rcases h3 : rehash_ { t with nentries := t.nentries + 1 } (callHash W t.hash k s1).2 with _ | ⟨⟨i, t'⟩, s'⟩
    · simp
    · simp only [Bool.true_eq_false, false_imp_iff, true_and, true_imp_iff, reduceCtorEq, Option.some.injEq, Prod.mk.injEq, and_imp]
      by_cases h4 : i < 0
      · have h5 : ¬0 ≤ i := by omega
        constructor
        · intro q; exact ((q i t' s' rfl rfl rfl).1 h4).trans (by simp [h4])
        · rintro rfl _ _ _ rfl rfl rfl; simp [h4, h5]
      · have h5 : 0 ≤ i := by omega
        constructor
        · intro q; exact ((q i t' s' rfl rfl rfl).2 h5).trans (by simp [h4, place, prepend_])
        · rintro rfl _ _ _ rfl rfl rfl; simp [h4, h5, place, prepend_]
variable [DecidableEq K]
theorem compare_says (a b : K) : (a = b → compareDirect_ a b = 1) ∧ (a ≠ b → compareDirect_ a b = 0) := by
  unfold compareDirect_; constructor <;> intro h <;> simp [h]
theorem hashOf_iff {W : World K V S} {h : HashFn K S} {k : K} {s : S} {P : Nat → S → Prop} : HashOf fns W h k s P ↔ P (callHash W h k s).1 (callHash W h k s).2 := by
  unfold HashOf callHash; rcases h with _ | f <;> simp [fns]
theorem cmpOf_iff {c : CmpFn K S} {k : K} {P : (K → S → Int × S) → Prop} : CmpOf fns c k P ↔ P (callCmp c k) := by
  rcases c with _ | f
  · exact ⟨fun q => q.1 rfl, fun q => ⟨fun _ => q, fun f h => by cases h⟩⟩
  · simp only [CmpOf, reduceCtorEq, false_imp_iff, true_and, CmpFn.other.injEq, forall_eq']; exact Iff.rfl
theorem search_iff {c : CmpFn K S} {k : K} {h : Nat} {null : S → Prop} {found} {l front : List (Ent K V)} {s : S} :
    Search (callCmp c k) h null found front l s ↔ match walk_ c k h l front.length s with
      | (none, s) => null s
      | (some (i, e), s) => found ((front ++ l).take i) e ((front ++ l).drop (i + 1)) s := by
  induction l generalizing front s with
  | nil => simp [Search, walk_]
  | cons e l ih =>
    have next : ∀ s, Search (callCmp c k) h null found (front ++ [e]) l s ↔ match walk_ c k h l (front.length + 1) s with
      | (none, s) => null s
      | (some (i, x), s) => found ((front ++ e :: l).take i) x ((front ++ e :: l).drop (i + 1)) s := by
      intro s; rw [ih]; simp
    unfold Search walk_
    simp only [next]
    by_cases h1 : e.hash = h
    · by_cases h2 : (callCmp c k e.key s).1 = 0
      · simp [h1, h2]
      · simp [h1, h2, drop_mid]
    · simp [h1]
theorem walk_lt {c : CmpFn K S} {k : K} {h : Nat} {l : List (Ent K V)} {n : Nat} {s s' : S} {i : Nat} {e : Ent K V} (q : walk_ c k h l n s = (some (i, e), s')) : n ≤ i ∧ i < n + l.length := by
  induction l generalizing n s with
  | nil => simp [walk_] at q
  | cons x l ih =>
    unfold walk_ at q
    split at q
    · simp only at q
      split at q
      · simp only [Prod.mk.injEq, Option.some.injEq] at q; simp; omega
      · have := ih q; simp; omega
    · have := ih q; simp; omega
theorem generic_iff {W : World K V S} {t : Tab K V S} {k : K} {s : S} {r} : (HashOf fns W t.hash k s fun h s' => CmpOf fns t.cmp k fun cmp => Search cmp h (fun s' => r = (none, s')) (fun _ e _ s' => r = (some e, s')) [] (bucket t h) s') ↔ r = getGeneric_ W t k s := by
  simp only [hashOf_iff, cmpOf_iff, search_iff, getGeneric_, List.length_nil]
  rcases walk_ t.cmp k (callHash W t.hash k s).1 (bucket t (callHash W t.hash k s).1) 0 (callHash W t.hash k s).2 with ⟨_ | ⟨i, e⟩, s'⟩ <;> simp
theorem getPtr_says (k : K) (l : List (Ent K V)) : ((∀ e ∈ l, e.key ≠ k) → walkPtr_ k l = none) ∧ ∀ a e b, l = a ++ e :: b → e.key = k → (∀ x ∈ a, x.key ≠ k) → walkPtr_ k l = some e := by
  induction l with
  | nil => simp [walkPtr_]
  | cons x l ih =>
    constructor
    · intro h; unfold walkPtr_; rw [ite_eq_right (h x (by simp))]; exact ih.1 fun e he => h e (by simp [he])
    · intro a e b h1 h2 h3
      unfold walkPtr_
      rcases a with _ | ⟨y, a⟩
      · simp only [List.nil_append, List.cons.injEq] at h1; rw [h1.1, ite_eq_left h2]
      · simp only [List.cons_append, List.cons.injEq] at h1
        rw [h1.1, ite_eq_right (h3 y (by simp))]
        exact ih.2 a e b h1.2 h2 fun x hx => h3 x (by simp [hx])
theorem get_says (W : World K V S) (t : Tab K V S) (k : K) (s : S) : (t.ptr = true → get_ W t k s = ((getPtr_ W t k).map (·.val), s)) ∧ (t.ptr = false → get_ W t k s = ((getGeneric_ W t k s).1.map (·.val), (getGeneric_ W t k s).2)) := by
  unfold get_
  constructor <;> intro h <;> simp only [h]
  · rcases getPtr_ W t k with _ | e <;> simp
  · rcases getGeneric_ W t k s with ⟨_ | e, s⟩ <;> simp
theorem modify_bucket (t : Tab K V S) (h : Nat) (f : List (Ent K V) → List (Ent K V)) : t.buckets.modify (place t h) f = t.buckets.modify (place t h) fun _ => f (bucket t h) := by
  apply List.ext_getElem?
  intro j
  simp only [List.getElem?_modify, bucket, place]
  split
  · next e => subst e; rcases t.buckets[h &&& (t.nbuckets - 1)]? with _ | l <;> simp
  · rfl
theorem steal_iff {W : World K V S} {t : Tab K V S} {k : K} {s : S} {r} : StealSays fns W t k s r ↔ r = steal_ W t k s := by
  unfold StealSays steal_
  simp only [hashOf_iff, cmpOf_iff, search_iff, List.length_nil, show (fns.rehash : Tab K V S → S → _) = rehash_ from rfl]
  generalize (callHash W t.hash k s).2 = s0
  generalize (callHash W t.hash k s).1 = h
  rcases q : walk_ t.cmp k h (bucket t h) 0 s0 with ⟨_ | ⟨i, e⟩, s1⟩
  · simp
  · have lt := walk_lt q
    have same : t.buckets.modify (h &&& (t.nbuckets - 1)) (fun l => remove_ l (if i = 0 then none else some (i - 1)) i) = t.buckets.modify (place t h) fun _ => (bucket t h).take i ++ (bucket t h).drop (i + 1) := by
      show t.buckets.modify (place t h) _ = _
      rw [modify_bucket]
      congr 1; funext _
      unfold remove_
      rcases i with _ | i <;> simp
    simp only [List.nil_append, same]
    rcases low (t.nentries - 1) t.nbuckets <;> simp
end

theorem law : Law fns where
  init _ := rfl
  prepend _ _ := rfl
  remove a b p x := ⟨rfl, by
    show (a ++ p :: x :: b).take (a.length + 1) ++ (a ++ p :: x :: b).drop (a.length + 1 + 1) = _
    rw [take_mid, ← List.drop_drop, drop_mid]; simp⟩
  hashPtr := hashPtr_says
  compareDirect := compare_says
  roundSize := round_says
  size t := by show (80 + t.nbuckets * 8 + t.nentries * 32) % 2 ^ 64 = _; rw [Nat.mul_comm 8, Nat.mul_comm 32]
  len _ := rfl
  getGeneric W t k s := generic_iff.2 rfl
  getPtr W t k := getPtr_says k _
  get := get_says
  rehash t s := (rehash_iff fun _ => round_pos).2 rfl
  steal W t k s := steal_iff.2 rfl
  set W t k v s := set_iff.2 rfl
  foreach t f u s := each_iff.2 (foreach_flat _ (fun k v => f t k v u) s)
  newFull W h c dk dv a s := new_iff.2 rfl
  new _ _ _ _ := rfl
  destroyEntry := destroyEntry_says
  clear := clear_says
  destroy := destroy_says

/-- What the limits are for real numbers of entries: fewer than a tenth of the buckets, more than half of them, and ten thirds of the entries -/
def Numbers : Prop := (∀ n k, n < 2 ^ 24 → k < 54 → (low n (2 ^ k) = true ↔ 10 * n < 2 ^ k)) ∧ (∀ n b, n < 2 ^ 24 → (high n b = true ↔ b < 2 * n)) ∧ ∀ n, n < 3000 → grow n = 10 * n / 3
theorem numbers : Numbers := by
  have small : ∀ a, a < 55 → ∀ b, b < 55 → grow (55 * a + b) = 10 * (55 * a + b) / 3 := by decide +kernel
  refine ⟨fun n k h hk => ?_, fun n b h => ?_, fun n h => by have := small (n / 55) (by omega) (n % 55) (by omega); rwa [Nat.div_add_mod] at this⟩
  · have h5 : 2 ^ k % 10 ≠ 0 := by
      intro h6
      have : 5 ∣ 2 ^ k := Nat.dvd_trans (by decide : 5 ∣ 10) (Nat.dvd_of_mod_eq_zero h6)
      have := (Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.pow_right k (by decide : Nat.Coprime 5 2)) (by simpa using this) : 5 ∣ 1)
      omega
    have h7 : 2 ^ k < 2 ^ 54 := Nat.pow_lt_pow_right (by decide) hk
    simp only [low, f24, h, ite_true, decide_eq_true_eq]
    generalize 2 ^ k = b at h5 h7
    omega
  · simp [high, f24, h]

section
variable {F : Fns} (q : Law F) {K V S : Type}
include q
theorem hashPtr_det (a : Nat) (h : a < 2 ^ 64) : F.hashPtr a = hashPtr_ a := by
  have h1 := q.hashPtr (a / 16) (a % 16) (by omega) (by omega)
  have h2 := hashPtr_says (a / 16) (a % 16) (by omega) (by omega)
  rw [Nat.div_add_mod] at h1 h2; rw [h1, h2]
theorem compareDirect_det [DecidableEq K] (a b : K) : F.compareDirect a b = compareDirect_ a b := by
  by_cases h : a = b
  · rw [(q.compareDirect a b).1 h, (compare_says a b).1 h]
  · rw [(q.compareDirect a b).2 h, (compare_says a b).2 h]
theorem roundSize_det (s : Nat) : F.roundSize s = roundSize_ s := by
  obtain ⟨a, b, c⟩ := q.roundSize s
  obtain ⟨a', b', c'⟩ := round_says s
  rcases Nat.lt_or_ge s 16 with h | h
  · rw [a h, a' h]
  rcases Nat.lt_or_ge (2 ^ 63) s with h2 | h2
  · rw [b h2, b' h2]
  obtain ⟨k, h3, h4, h5⟩ := c h h2
  obtain ⟨k', h3', h4', h5'⟩ := c' h h2
  rw [h3, h3', Nat.le_antisymm (h5 k' h4') (h5' k h4)]
theorem rehash_det (t : Tab K V S) (s : S) : F.rehash t s = rehash_ t s := by
  have h := q.rehash t s
  rw [roundSize_det q] at h
  exact (rehash_iff fun _ => round_pos).1 h
theorem foreach_det {U : Type} (t : Tab K V S) (f : Tab K V S → K → V → Option U → S → Int × S) (u : Option U) (s : S) : F.foreach t f u s = foreach_ t f u s := (each_iff.1 (q.foreach t f u s)).trans (foreach_flat _ (fun k v => f t k v u) s).symm
theorem newFull_det (W : World K V S) (h c dk dv a s) : F.newFull W h c dk dv a s = newFull_ W h c dk dv a s := new_iff.1 (q.newFull W h c dk dv a s)
theorem new_det (W : World K V S) (h c s) : F.new W h c s = new_ W h c s := by rw [q.new, newFull_det q]; rfl
theorem destroyEntry_det (t : Tab K V S) (e : Ent K V) (s : S) : F.destroyEntry t e s = destroyEntry_ t e s := by
  have h1 := q.destroyEntry t e s (match t.dropKey with | some f => f e.key s | none => s) (match t.dropVal with | some f => f e.val (match t.dropKey with | some f => f e.key s | none => s) | none => match t.dropKey with | some f => f e.key s | none => s)
  exact h1 (by intro h; rw [h]) (by intro f h; rw [h]) (by intro h; rw [h]) (by intro f h; rw [h])
theorem clear_det (t : Tab K V S) (s : S) : F.clear t s = clear_ t s := by
  rw [q.clear, clear_says, rehash_det q, show F.destroyEntry t = destroyEntry_ t from funext fun e => funext fun s => destroyEntry_det q t e s]
theorem destroy_det (t : Tab K V S) (s : S) : F.destroy t s = destroy_ t s := by
  rw [q.destroy, destroy_says, show F.destroyEntry t = destroyEntry_ t from funext fun e => funext fun s => destroyEntry_det q t e s]
theorem hashOf_same (W : World K V S) (ha : ∀ k, W.addr k < 2 ^ 64) (h : HashFn K S) (k : K) (s : S) (P : Nat → S → Prop) : HashOf F W h k s P ↔ HashOf fns W h k s P := by
  unfold HashOf; rw [hashPtr_det q _ (ha k)]; exact Iff.rfl
theorem set_det (W : World K V S) (ha : ∀ k, W.addr k < 2 ^ 64) (t : Tab K V S) (k : K) (v : V) (s : S) : F.set W t k v s = set_ W t k v s := by
  have h := q.set W t k v s
  apply set_iff.1
  unfold SetSays at h ⊢
  rw [show (fns.rehash : Tab K V S → S → _) = rehash_ from rfl]
  simpa only [hashOf_same q W ha, rehash_det q] using h
variable [DecidableEq K]
theorem cmpOf_same (c : CmpFn K S) (k : K) (P : (K → S → Int × S) → Prop) : CmpOf F c k P ↔ CmpOf fns c k P := by
  unfold CmpOf; simp only [compareDirect_det q]; exact Iff.rfl
theorem getGeneric_det (W : World K V S) (ha : ∀ k, W.addr k < 2 ^ 64) (t : Tab K V S) (k : K) (s : S) : F.getGeneric W t k s = getGeneric_ W t k s := by
  have h := q.getGeneric W t k s
  simp only [hashOf_same q W ha, cmpOf_same q] at h
  exact generic_iff.1 h
theorem getPtr_det (W : World K V S) (ha : ∀ k, W.addr k < 2 ^ 64) (t : Tab K V S) (k : K) : F.getPtr W t k = getPtr_ W t k := by
  have h := q.getPtr W t k
  rw [hashPtr_det q _ (ha k)] at h
  obtain ⟨a, b⟩ := h
  obtain ⟨a', b'⟩ := getPtr_says k (bucket t (hashPtr_ (W.addr k)))
  by_cases h : ∀ e ∈ bucket t (hashPtr_ (W.addr k)), e.key ≠ k
  · rw [a h]; exact (a' h).symm
  · have : ∀ l : List (Ent K V), (¬∀ e ∈ l, e.key ≠ k) → ∃ a e b, l = a ++ e :: b ∧ e.key = k ∧ ∀ x ∈ a, x.key ≠ k := by
      intro l
      induction l with
      | nil => intro h; exact absurd (by simp) h
      | cons x l ih =>
        intro h
        by_cases h1 : x.key = k
        · exact ⟨[], x, l, rfl, h1, by simp⟩
        · obtain ⟨a, e, b, h2, h3, h4⟩ := ih fun h5 => h (by simpa [h1] using h5)
          exact ⟨x :: a, e, b, by rw [h2]; rfl, h3, by simpa [h1] using h4⟩
    obtain ⟨x, e, y, h1, h2, h3⟩ := this _ h
    rw [b x e y h1 h2 h3]; exact (b' x e y h1 h2 h3).symm
theorem get_det (W : World K V S) (ha : ∀ k, W.addr k < 2 ^ 64) (t : Tab K V S) (k : K) (s : S) : F.get W t k s = get_ W t k s := by
  rcases h : t.ptr
  · rw [(q.get W t k s).2 h, (get_says W t k s).2 h, getGeneric_det q W ha]
  · rw [(q.get W t k s).1 h, (get_says W t k s).1 h, getPtr_det q W ha]
theorem steal_det (W : World K V S) (ha : ∀ k, W.addr k < 2 ^ 64) (t : Tab K V S) (k : K) (s : S) : F.steal W t k s = steal_ W t k s := by
  have h := q.steal W t k s
  apply steal_iff.1
  unfold StealSays at h ⊢
  rw [show (fns.rehash : Tab K V S → S → _) = rehash_ from rfl]
  simpa only [hashOf_same q W ha, cmpOf_same q, rehash_det q] using h
end
end PyLean.CoreLibs.Cht

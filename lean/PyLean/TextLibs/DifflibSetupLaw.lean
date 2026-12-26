import PyLean.TextLibs.DifflibSetup

/-!
What `__chain_b` computes, in closed form: the table of the places of each element of `b` as far as `__hash__` and `__eq__`
let it get, and the junk and popular elements that leave it.
-/

namespace PyLean.TextLibs.Difflib

open PyLean
open PyLean.CoreLibs.Functools.Eff (EM)

variable {σ α : Type}

/-- The first of each group of equal elements of `l`, in order: `l[i]` stays when no `l[j]` with `j < i` equals it. -/
def distinct (o : Ops α) (l : List α) : List α :=
  (l.zipIdx.filter fun p => !(l.take p.2).any fun y => isT (o.eq y p.1)).map (·.1)

/-- The places of `l` that hold an element equal to `x`, increasing. -/
def places (o : Ops α) (l : List α) (x : α) : List Nat :=
  (List.range l.length).filter fun i => l[i]?.any fun y => isT (o.eq y x)

/-- `hash(x)`, for an `x` whose hash does not raise. -/
def hashOf (o : Ops α) (x : α) : Nat :=
  match o.hash x with
  | .ok h => h
  | .error _ => 0

/-- `b2j` before the purges: each distinct element with its places. -/
def table (o : Ops α) (l : List α) : DictO α (List Nat) := (distinct o l).map fun x => (x, hashOf o x, places o l x)

/-- The first loop of `__chain_b` on lawful elements, and on a sequence whose first bad element `x` comes after lawful ones:
the table of the elements before it is what stays, whether `x` has no hash, where a `TypeError` comes out as the `dict`
words it, or its comparison with a key raises, which is the first key of the same hash, in order, that `is` and `==` do not settle. -/
def TableLaw : Prop :=
  ∀ (α : Type) (o : Ops α) (p : List α), Lawful o p →
    buildO o p 0 [] = (table o p, .ok ()) ∧
    ∀ (x : α) (rest : List α) (e : PyExc),
      (o.hash x = .error e → buildO o (p ++ x :: rest) 0 [] = (table o p, .error (reword "dict key" (o.ty x) e))) ∧
      ∀ (h : Nat) (ks : List α) (k : α) (ks' : List α), o.hash x = .ok h → distinct o p = ks ++ k :: ks' →
        (∀ k' ∈ ks, o.same k' x = false ∧ (o.hash k' = .ok h → o.eq k' x = .ok false)) →
        o.same k x = false → o.hash k = .ok h → o.eq k x = .error e →
        buildO o (p ++ x :: rest) 0 [] = (table o p, .error e)

/-! ### The table grows by one element -/

theorem isT_iff (r : Py Bool) : isT r = true ↔ r = .ok true := by
  match r with
  | .ok true => simp [isT]
  | .ok false => simp [isT]
  | .error e => simp [isT]

theorem distinct_snoc (o : Ops α) (p : List α) (x : α) :
    distinct o (p ++ [x]) = distinct o p ++ if p.any (fun y => isT (o.eq y x)) then [] else [x] := by
  have h1 : (p.zipIdx.filter fun q => !((p ++ [x]).take q.2).any fun y => isT (o.eq y q.1)) =
      p.zipIdx.filter fun q => !(p.take q.2).any fun y => isT (o.eq y q.1) := by
    apply List.filter_congr
    intro q hq
    have hlt : q.2 < p.length := by
      have := List.snd_lt_add_of_mem_zipIdx hq
      simpa using this
    rw [List.take_append_of_le_length (by omega)]
  simp only [distinct, List.zipIdx_append, List.filter_append, List.map_append, h1, List.zipIdx_cons, List.zipIdx_nil,
    Nat.zero_add]
  congr 1
  simp only [List.filter_cons, List.filter_nil, List.take_left']
  cases p.any (fun y => isT (o.eq y x)) <;> simp

theorem places_snoc (o : Ops α) (p : List α) (x y : α) :
    places o (p ++ [x]) y = places o p y ++ if isT (o.eq x y) then [p.length] else [] := by
  have h1 : ((List.range p.length).filter fun i => (p ++ [x])[i]?.any fun z => isT (o.eq z y)) =
      (List.range p.length).filter fun i => p[i]?.any fun z => isT (o.eq z y) := by
    apply List.filter_congr
    intro i hi
    rw [List.getElem?_append_left (by simpa using hi)]
  simp only [places, List.length_append, List.length_cons, List.length_nil, Nat.zero_add, List.range_succ,
    List.filter_append, h1]
  congr 1
  simp only [List.filter_cons, List.filter_nil, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, Option.any_some]

theorem mem_distinct (o : Ops α) (p : List α) (x : α) (h : x ∈ distinct o p) : x ∈ p := by
  simp only [distinct, List.mem_map, List.mem_filter] at h
  obtain ⟨q, ⟨h1, _⟩, rfl⟩ := h
  exact List.fst_mem_of_mem_zipIdx h1

theorem places_nil (o : Ops α) (p : List α) (x : α) (h : p.any (fun y => isT (o.eq y x)) = false) : places o p x = [] := by
  simp only [places, List.filter_eq_nil_iff, List.mem_range]
  intro i hi
  rw [List.getElem?_eq_getElem hi]
  simp only [Option.any_some]
  rw [List.any_eq_false] at h
  exact h _ (List.getElem_mem hi)

section
variable {o : Ops α} {xs : List α} (L : Lawful o xs)
include L

theorem isT_val (x y : α) (hx : x ∈ xs) (hy : y ∈ xs) : isT (o.eq x y) = (cls o xs x == cls o xs y) := by
  rw [eq_val L x y hx hy]
  cases (cls o xs x == cls o xs y) <;> rfl

/-- An element equals one of `p` when it equals one of the distinct ones, and those differ. -/
theorem distinct_ok : ∀ n, ∀ p : List α, p.length = n → (∀ x ∈ p, x ∈ xs) →
    (∀ z ∈ xs, (distinct o p).any (fun y => isT (o.eq y z)) = p.any (fun y => isT (o.eq y z))) ∧
    (distinct o p).Pairwise fun x y => cls o xs x ≠ cls o xs y := by
  intro n
  induction n with
  | zero =>
    intro p hp _
    have : p = [] := List.length_eq_zero_iff.mp hp
    subst this
    simp [distinct]
  | succ n ih =>
    intro p hp hx
    rcases List.eq_nil_or_concat p with rfl | ⟨q, x, rfl⟩
    · simp at hp
    · simp only [List.concat_eq_append] at *
      have hq : ∀ z ∈ q, z ∈ xs := fun z hz => hx z (by simp [hz])
      have hX : x ∈ xs := hx x (by simp)
      obtain ⟨h1, h2⟩ := ih q (by simpa using hp) hq
      rw [distinct_snoc]
      cases hc : q.any (fun y => isT (o.eq y x)) with
      | true =>
        simp only [ite_true, List.append_nil]
        refine ⟨fun z hz => ?_, h2⟩
        rw [h1 z hz]
        simp only [List.any_append, List.any_cons, List.any_nil, Bool.or_false]
        cases hxz : isT (o.eq x z) with
        | false => simp
        | true =>
          obtain ⟨y, hy, hyx⟩ := List.any_eq_true.mp hc
          rw [isT_val L y x (hq y hy) hX] at hyx
          rw [isT_val L x z hX hz] at hxz
          have : q.any (fun y => isT (o.eq y z)) = true := by
            refine List.any_eq_true.mpr ⟨y, hy, ?_⟩
            rw [isT_val L y z (hq y hy) hz]
            simp only [beq_iff_eq] at *
            omega
          simp [this]
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        refine ⟨fun z hz => ?_, ?_⟩
        · simp only [List.any_append, h1 z hz]
        · refine List.pairwise_append.mpr ⟨h2, by simp, ?_⟩
          intro y hy z hz
          simp only [List.mem_singleton] at hz
          subst hz
          rw [List.any_eq_false] at hc
          have hy' := mem_distinct o q y hy
          have := hc y hy'
          rw [isT_val L y z (hq y hy') hX] at this
          simpa using this

end

/-- `d[x] = f(old)` when every comparison answers and at most one key is `x`. -/
theorem dput_map (o : Ops α) {V : Type} (x : α) (hx : Nat) (f : Option V → V) (c : α → Bool) : ∀ m : DictO α V,
    (∀ e ∈ m, keyIs o e.1 e.2.1 x hx = .ok (c e.1)) → m.Pairwise (fun e e' => ¬(c e.1 = true ∧ c e'.1 = true)) →
    dput o x hx f m = .ok ((m.map fun e => if c e.1 then (e.1, e.2.1, f (some e.2.2)) else e) ++
      if m.any (fun e => c e.1) then [] else [(x, hx, f none)]) := by
  intro m
  induction m with
  | nil => intro _ _; rfl
  | cons e r ih =>
    intro h1 h2
    obtain ⟨k, h, v⟩ := e
    obtain ⟨h3, h4⟩ := List.pairwise_cons.mp h2
    have hk := h1 (k, h, v) (by simp)
    simp only at hk h3
    simp only [dput, hk]
    cases hc : c k with
    | true =>
      have : (r.map fun e => if c e.1 then (e.1, e.2.1, f (some e.2.2)) else e) = r := by
        conv => rhs; rw [← List.map_id r]
        apply List.map_congr_left
        intro e he
        have := h3 e he
        rw [hc] at this
        simp only [true_and] at this
        simp [this]
      simp [hc, this]
    | false =>
      have h5 : (((k, h, v) :: r).any fun e => c e.1) = r.any fun e => c e.1 := by simp only [List.any_cons, hc, Bool.false_or]
      rw [h5]
      simp only [ih (fun e he => h1 e (by simp [he])) h4, List.map_cons, hc, Bool.false_eq_true, ite_false, List.cons_append]

theorem hashOf_eq {o : Ops α} {x : α} {h : Nat} (e : o.hash x = .ok h) : hashOf o x = h := by simp [hashOf, e]

theorem hash_of {o : Ops α} {xs : List α} (L : Lawful o xs) {x : α} (hx : x ∈ xs) : o.hash x = .ok (hashOf o x) := by
  obtain ⟨h, e⟩ := L.hash_ok x hx
  rw [hashOf_eq e, e]

/-- One step of the loop on lawful elements. -/
theorem table_step {o : Ops α} {xs : List α} (L : Lawful o xs) (p : List α) (x : α) (hp : ∀ y ∈ p, y ∈ xs) (hX : x ∈ xs) :
    dput o x (hashOf o x) (fun v => v.getD [] ++ [p.length]) (table o p) = .ok (table o (p ++ [x])) := by
  obtain ⟨h1, h2⟩ := distinct_ok L p.length p rfl hp
  have hd : ∀ y ∈ distinct o p, y ∈ xs := fun y hy => hp y (mem_distinct o p y hy)
  have hany : (table o p).any (fun e => isT (o.eq e.1 x)) = p.any (fun y => isT (o.eq y x)) := by
    rw [← h1 x hX]
    simp [table, List.any_map, Function.comp_def]
  rw [dput_map o x (hashOf o x) _ (fun k => isT (o.eq k x))]
  · rw [hany]
    congr 1
    simp only [table, distinct_snoc, List.map_append, List.map_map]
    congr 1
    · apply List.map_congr_left
      intro y hy
      have hsym : isT (o.eq x y) = isT (o.eq y x) := by rw [L.symm x hX y (hd y hy)]
      simp only [Function.comp_apply, places_snoc, hsym]
      cases isT (o.eq y x) <;> simp
    · cases hc : p.any (fun y => isT (o.eq y x)) with
      | true => simp
      | false =>
        have : isT (o.eq x x) = true := by rw [L.refl x hX]; rfl
        simp [places_snoc, this, places_nil o p x hc]
  · intro e he
    simp only [table, List.mem_map] at he
    obtain ⟨y, hy, rfl⟩ := he
    rw [keyIs_val L y x _ _ (hd y hy) hX (hash_of L (hd y hy)) (hash_of L hX), isT_val L y x (hd y hy) hX]
  · refine List.pairwise_map.mpr (h2.imp_of_mem ?_)
    intro y z hy hz hyz
    simp only [isT_val L y x (hd y hy) hX, isT_val L z x (hd z hz) hX, beq_iff_eq]
    omega

theorem build_snoc (o : Ops α) (x : α) : ∀ (p : List α) (i : Nat) (m m' : DictO α (List Nat)), buildO o p i m = (m', .ok ()) →
    ∀ rest, buildO o (p ++ x :: rest) i m = buildO o (x :: rest) (i + p.length) m' := by
  intro p
  induction p with
  | nil =>
    intro i m m' h rest
    simp only [buildO, Prod.mk.injEq, and_true] at h
    subst h
    rfl
  | cons y r ih =>
    intro i m m' h rest
    simp only [buildO] at h
    simp only [List.cons_append]
    rw [buildO]
    split at h
    · simp at h
    · split at h
      · simp at h
      · rename_i m1 h1
        rw [ih _ _ _ h rest]
        have : i + (y :: r).length = i + 1 + r.length := by rw [List.length_cons]; omega
        rw [this]

theorem build_table {o : Ops α} {xs : List α} (L : Lawful o xs) : ∀ n, ∀ p : List α, p.length = n → (∀ x ∈ p, x ∈ xs) →
    buildO o p 0 [] = (table o p, .ok ()) := by
  intro n
  induction n with
  | zero =>
    intro p hp _
    have : p = [] := List.length_eq_zero_iff.mp hp
    subst this
    rfl
  | succ n ih =>
    intro p hp hx
    rcases List.eq_nil_or_concat p with rfl | ⟨q, x, rfl⟩
    · simp at hp
    · simp only [List.concat_eq_append] at *
      have hq : ∀ z ∈ q, z ∈ xs := fun z hz => hx z (by simp [hz])
      have hX : x ∈ xs := hx x (by simp)
      rw [build_snoc o x q 0 [] _ (ih q (by simpa using hp) hq)]
      simp only [Nat.zero_add, buildO, Ops.dictHash_ok (hash_of L hX), table_step L q x hq hX]

theorem dput_raises (o : Ops α) {V : Type} (x : α) (h : Nat) (f : Option V → V) (e : PyExc) (g : α → V) (k : α) (ks' : List α)
    (hs : o.same k x = false) (hk : o.hash k = .ok h) (he : o.eq k x = .error e) : ∀ ks : List α,
    (∀ k' ∈ ks, (∃ h', o.hash k' = .ok h') ∧ o.same k' x = false ∧ (o.hash k' = .ok h → o.eq k' x = .ok false)) →
    dput o x h f ((ks ++ k :: ks').map fun y => (y, hashOf o y, g y)) = .error e := by
  intro ks
  induction ks with
  | nil => intro _; simp [dput, keyIs, hs, hashOf_eq hk, he]
  | cons y r ih =>
    intro hr
    obtain ⟨⟨h', h1⟩, h2, h3⟩ := hr y (by simp)
    have hf : keyIs o y (hashOf o y) x h = .ok false := by
      simp only [keyIs, h2, hashOf_eq h1, Bool.false_eq_true, ite_false]
      split
      · rename_i hh
        have hh : h' = h := by simpa using hh
        subst hh
        exact h3 h1
      · rfl
    simp only [List.cons_append, List.map_cons, dput, hf, ih (fun k' hk' => hr k' (by simp [hk']))]

theorem tableLaw_proven : TableLaw := by
  intro α o p L
  have h0 := build_table L p.length p rfl (fun _ h => h)
  refine ⟨h0, fun x rest e => ⟨fun hx => ?_, ?_⟩⟩
  · rw [build_snoc o x p 0 [] _ h0]
    simp only [buildO, Ops.dictHash_error hx]
  · intro h ks k ks' hx hd hks hs hk he
    rw [build_snoc o x p 0 [] _ h0]
    have : dput o x h (fun v => v.getD [] ++ [0 + p.length]) (table o p) = .error e := by
      rw [table, hd]
      refine dput_raises o x h _ e _ k ks' hs hk he ks ?_
      intro k' hk'
      refine ⟨L.hash_ok k' (mem_distinct o p k' ?_), hks k' hk'⟩
      rw [hd]
      simp [hk']
    simp only [buildO, Ops.dictHash_ok hx, this]

/-! ### All of `__chain_b` on lawful elements -/

/-- `isjunk` as a function that answers `g` and writes down what it was asked. -/
def logging (g : α → Bool) : α → EM (List α) Bool := fun x w => (.ok (g x), w ++ [x])

/-- `x` is on more than `n // 100 + 1` of the `n >= 200` places of `b`, with `autojunk`. -/
def Popular (o : Ops α) (auto : Bool) (b : List α) (x : α) : Bool :=
  auto && decide (b.length ≥ 200) && decide ((places o b x).length > b.length / 100 + 1)

/-- `__chain_b` on lawful elements, with an `isjunk` that answers `g` (or none, which is `g = False`): `b2j` has the places of
each distinct element that is neither junk nor popular, `bjunk` the junk ones, `bpopular` the popular ones that are not junk,
each in the order of the first places; `n` is the length of all of `b`, junk included. `isjunk` is called once with the first
of each group of equal elements, in that order. An `isjunk` that raises on `x`, after the elements `ks`, leaves all of the
table, the junk among `ks`, and the old `bpopular`. -/
def ChainLaw : Prop :=
  ∀ (α : Type) (o : Ops α) (b : List α) (i : Nat) (g : α → Bool) (s : MObj (List α) α) (w : List α), Lawful o b →
    s.b = .seq i b →
    let entry := fun x => (x, hashOf o x, places o b x)
    let key := fun x => (x, hashOf o x)
    let done : MObj (List α) α := { s with
      b2j := some (((distinct o b).filter fun x => !g x && !Popular o s.autojunk b x).map entry)
      bjunk := some (((distinct o b).filter g).map key)
      bpopular := some (((distinct o b).filter fun x => !g x && Popular o s.autojunk b x).map key) }
    (s.isjunk = some (logging g) → chainM o (s, w) = (.ok (), (done, w ++ distinct o b))) ∧
    (s.isjunk = none → (∀ x, g x = false) → chainM o (s, w) = (.ok (), (done, w))) ∧
    (∀ (ks : List α) (x : α) (ks' : List α) (e : PyExc) (f : α → EM (List α) Bool), distinct o b = ks ++ x :: ks' →
      s.isjunk = some f → (∀ y ∈ ks, f y = logging g y) → (∀ w, f x w = (.error e, w)) →
      chainM o (s, w) = (.error e, ({ s with b2j := some ((distinct o b).map entry), bjunk := some ((ks.filter g).map key) },
        w ++ ks)))

theorem asked_log (g : α → Bool) (E : α → α × Nat × List Nat) (hE : ∀ x, (E x).1 = x) : ∀ (l : List α) (w : List α),
    asked (logging g) (l.map E) w = ((l.filter g).map E, (l.filter fun x => !g x).map E, .ok (), w ++ l) := by
  intro l
  induction l with
  | nil => intro w; simp [asked]
  | cons x r ih =>
    intro w
    simp only [List.map_cons, asked, logging, hE]
    cases hg : g x <;> simp only [ih] <;> simp [hg]

theorem asked_raise (g : α → Bool) (E : α → α × Nat × List Nat) (hE : ∀ x, (E x).1 = x) (f : α → EM (List α) Bool) (x : α)
    (ks' : List α) (e : PyExc) (hx : ∀ w, f x w = (.error e, w)) : ∀ (ks : List α) (w : List α), (∀ y ∈ ks, f y = logging g y) →
    ∃ rest, asked f ((ks ++ x :: ks').map E) w = ((ks.filter g).map E, rest, .error e, w ++ ks) := by
  intro ks
  induction ks with
  | nil => intro w _; exact ⟨[], by simp [asked, hE, hx]⟩
  | cons y r ih =>
    intro w h
    have hy := h y (by simp)
    obtain ⟨rest, hr⟩ := ih (w ++ [y]) (fun z hz => h z (by simp [hz]))
    simp only [List.cons_append, List.map_cons, asked, hE, hy, logging]
    cases hg : g y <;> simp only [hr]
    · exact ⟨E y :: rest, by simp [hg]⟩
    · exact ⟨rest, by simp [hg]⟩

theorem popular_eq (o : Ops α) (auto : Bool) (b : List α) (x : α) :
    popular auto b.length (x, hashOf o x, places o b x) = Popular o auto b x := rfl

theorem chainLaw_proven : ChainLaw := by
  intro α o b i g s w L hb
  obtain ⟨ju, au, sa, sb, x1, x2, x3, x4, x5, x6⟩ := s
  simp only at hb
  subst hb
  have ht := (tableLaw_proven α o b L).1
  have hE : ∀ x, (((fun x => (x, hashOf o x, places o b x)) : α → α × Nat × List Nat) x).1 = x := fun _ => rfl
  have hfin : ∀ (q : α → Bool) (p : α → Bool) (E : α → α × Nat × List Nat) (P : α × Nat × List Nat → Bool), (∀ x, P (E x) = p x) →
      ((distinct o b).filter q |>.map E).filter P = ((distinct o b).filter fun x => q x && p x).map E := by
    intro q p E P hP
    rw [List.filter_map, List.filter_filter]
    congr 1
    apply List.filter_congr
    intro x _
    simp [hP, Bool.and_comm]
  refine ⟨fun hj => ?_, fun hj hg => ?_, ?_⟩
  · simp only at hj
    subst hj
    rw [chainM_run]
    simp only [chained, ht, table]
    rw [asked_log g _ hE]
    simp only
    rw [hfin _ (fun x => !Popular o au b x) _ _ (fun x => by rw [popular_eq]),
      hfin _ (fun x => Popular o au b x) _ _ (fun x => by rw [popular_eq])]
    simp [keySet, Function.comp_def]
  · simp only at hj
    subst hj
    rw [chainM_run]
    simp only [chained, ht, table]
    have h1 := hfin (fun _ => true) (fun x => !Popular o au b x) (fun x => (x, hashOf o x, places o b x))
      (fun e => !popular au b.length e) (fun x => by rw [popular_eq])
    have h2 := hfin (fun _ => true) (fun x => Popular o au b x) (fun x => (x, hashOf o x, places o b x))
      (popular au b.length) (fun x => by rw [popular_eq])
    have h3 : ((distinct o b).filter fun _ => true) = distinct o b := by simp
    simp only [h3, Bool.true_and] at h1 h2
    rw [h1, h2]
    simp [keySet, Function.comp_def, hg]
  · intro ks x ks' e f hd hj hf hx
    simp only at hj
    subst hj
    rw [chainM_run]
    simp only [chained, ht, table]
    obtain ⟨rest, hr⟩ := asked_raise g (fun x => (x, hashOf o x, places o b x)) hE f x ks' e hx ks w hf
    rw [hd, hr]
    simp [keySet, Function.comp_def]

end PyLean.TextLibs.Difflib

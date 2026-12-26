import PyLean.TextLibs.DifflibOps
import PyLean.TextLibs.DifflibObjLaws

/-!
`quick_ratio` (`Lib/difflib.py:623-650`), whole body on lawful elements and up to the first one that raises, and what the
docstrings of the three ratios say, on the floats.
-/

namespace PyLean.TextLibs.Difflib

open PyLean PyLean.Binary64

variable {α : Type}

/-- `quick_ratio`, `Lib/difflib.py:623-650`. -/
def quickM (o : Ops α) (s : SMO α) : SMO α × Py F64 :=
  match quickPairO o s with
  | (s, .error e) => (s, .error e)
  | (s, .ok (m, l)) => (s, calcRatioPy m l)

/-- How many elements of `l` equal `x`. -/
def cntEq (o : Ops α) (l : List α) (x : α) : Nat := l.countP fun y => isT (o.eq y x)

/-- A dict of the distinct elements `ks` with the values `v`. -/
def tab (o : Ops α) {V : Type} (ks : List α) (v : α → V) : DictO α V := ks.map fun x => (x, hashOf o x, v x)

/-- `fullbcount` for the sequence `c`: how often each distinct element occurs. -/
def counts (o : Ops α) (c : List α) : DictO α Nat := tab o (distinct o c) (cntEq o c)

/-- The size of the intersection of `a` and `c` as multisets: each distinct element as often as both have it. -/
def common (o : Ops α) (a c : List α) : Nat := ((distinct o a).map fun x => min (cntEq o a x) (cntEq o c x)).sum

/-- Looking `x` up among the keys `ks` raises `e`: it has no hash for a `dict`, or the first key that is not settled as another raises in
`==`. A key is settled when it is not `x` itself and has another hash or `==` answers False. -/
def Fails (o : Ops α) (ks : List α) (x : α) (e : PyExc) : Prop :=
  o.dictHash x = .error e ∨ ∃ h k ks1 ks2, o.hash x = .ok h ∧ ks = ks1 ++ k :: ks2 ∧
    (∀ k' ∈ ks1, o.same k' x = false ∧ (o.hash k' = .ok h → o.eq k' x = .ok false)) ∧
    o.same k x = false ∧ o.hash k = .ok h ∧ o.eq k x = .error e

/-- `f` is `quick_ratio`. The counts are those in `fullbcount` when it is set, whatever sequence `c` they are of, else those of
`b`, which stay in it. (1) The result is `_calculate_ratio` of the size of the multiset intersection and both lengths. (2) An
element of `a` that fails against the elements of `a` before it or the counted ones: its exception, and the counts stay. (3) An
element of `b` that fails while `b` is counted: its exception, and the counts of the elements before it stay in `fullbcount`.
(4) So the next call raises nothing and gives the ratio for that part of `b`. -/
def QuickIs (f : ∀ {α : Type}, Ops α → SMO α → SMO α × Py F64) : Prop :=
  ∀ (α : Type) (o : Ops α) (s : SMO α),
    (∀ c, (s.fullb = some (counts o c) ∨ s.fullb = none ∧ s.b = c) →
      (Lawful o (s.a ++ c) →
        f o s = ({ s with fullb := some (counts o c) }, calcRatioPy (common o s.a c : Nat) (s.a.length + s.b.length : Nat))) ∧
      ∀ p x rest e, s.a = p ++ x :: rest → Lawful o (p ++ c) → Fails o (distinct o p ++ distinct o c) x e →
        f o s = ({ s with fullb := some (counts o c) }, .error e)) ∧
    ∀ p x rest e, s.fullb = none → s.b = p ++ x :: rest → Lawful o p → Fails o (distinct o p) x e →
      f o s = ({ s with fullb := some (counts o p) }, .error e) ∧
      (Lawful o (s.a ++ p) →
        f o (f o s).1 = ((f o s).1, calcRatioPy (common o s.a p : Nat) (s.a.length + s.b.length : Nat)))

/-! ### Dicts of counts -/

theorem cntEq_snoc (o : Ops α) (p : List α) (x y : α) : cntEq o (p ++ [x]) y = cntEq o p y + if isT (o.eq x y) then 1 else 0 := by
  simp [cntEq, List.countP_append, List.countP_cons]

theorem cntEq_zero (o : Ops α) (p : List α) (x : α) (h : p.any (fun y => isT (o.eq y x)) = false) : cntEq o p x = 0 := by
  rw [cntEq, List.countP_eq_zero]
  intro y hy
  have := List.any_eq_false.mp h y hy
  simpa using this

section
variable {o : Ops α} {xs : List α} (L : Lawful o xs)
include L

theorem isT_symm (x y : α) (hx : x ∈ xs) (hy : y ∈ xs) : isT (o.eq x y) = isT (o.eq y x) := by rw [L.symm x hx y hy]

theorem cntEq_congr (p : List α) (hp : ∀ y ∈ p, y ∈ xs) (x z : α) (hx : x ∈ xs) (hz : z ∈ xs) (h : isT (o.eq z x) = true) :
    cntEq o p z = cntEq o p x := by
  apply List.countP_congr
  intro y hy
  rw [isT_val L z x hz hx] at h
  have h : cls o xs z = cls o xs x := by simpa using h
  rw [isT_val L y z (hp y hy) hz, isT_val L y x (hp y hy) hx, h]

theorem tab_step {V : Type} (p : List α) (x : α) (hp : ∀ y ∈ p, y ∈ xs) (hX : x ∈ xs) (v v' : α → V) (f : Option V → V)
    (h1 : ∀ y ∈ distinct o p, v' y = if isT (o.eq y x) then f (some (v y)) else v y)
    (h2 : p.any (fun y => isT (o.eq y x)) = false → v' x = f none) :
    dput o x (hashOf o x) f (tab o (distinct o p) v) = .ok (tab o (distinct o (p ++ [x])) v') := by
  obtain ⟨d1, d2⟩ := distinct_ok L p.length p rfl hp
  have hd : ∀ y ∈ distinct o p, y ∈ xs := fun y hy => hp y (mem_distinct o p y hy)
  have hany : (tab o (distinct o p) v).any (fun e => isT (o.eq e.1 x)) = p.any (fun y => isT (o.eq y x)) := by
    rw [← d1 x hX]
    simp [tab, List.any_map, Function.comp_def]
  rw [dput_map o x (hashOf o x) _ (fun k => isT (o.eq k x))]
  · rw [hany]
    congr 1
    simp only [tab, distinct_snoc, List.map_append, List.map_map]
    congr 1
    · apply List.map_congr_left
      intro y hy
      simp only [Function.comp_apply, h1 y hy]
      cases isT (o.eq y x) <;> simp
    · cases hc : p.any (fun y => isT (o.eq y x)) with
      | true => simp
      | false => simp [h2 hc]
  · intro e he
    simp only [tab, List.mem_map] at he
    obtain ⟨y, hy, rfl⟩ := he
    exact keyIs_isT L y x (hd y hy) hX
  · refine List.pairwise_map.mpr (d2.imp_of_mem ?_)
    intro y z hy hz hyz
    simp only [isT_val L y x (hd y hy) hX, isT_val L z x (hd z hz) hX, beq_iff_eq]
    omega

theorem counts_step (p : List α) (x : α) (hp : ∀ y ∈ p, y ∈ xs) (hX : x ∈ xs) :
    dput o x (hashOf o x) (fun v => v.getD 0 + 1) (counts o p) = .ok (counts o (p ++ [x])) := by
  refine tab_step L p x hp hX _ _ _ (fun y hy => ?_) (fun hc => ?_)
  · rw [cntEq_snoc, isT_symm L x y hX (hp y (mem_distinct o p y hy))]
    cases isT (o.eq y x) <;> simp
  · have : isT (o.eq x x) = true := by rw [L.refl x hX]; rfl
    simp [cntEq_snoc, this, cntEq_zero o p x hc]

/-- The loop that counts, past the elements of `p`. -/
theorem count_run : ∀ n, ∀ p : List α, p.length = n → (∀ y ∈ p, y ∈ xs) → ∀ rest, countO o (p ++ rest) [] = countO o rest (counts o p) := by
  intro n
  induction n with
  | zero => intro p hn _ rest; rw [List.length_eq_zero_iff.mp hn]; rfl
  | succ n ih =>
    intro p hn hp rest
    have hne : p ≠ [] := by intro h; simp [h] at hn
    obtain ⟨q, x, rfl⟩ : ∃ q x, p = q ++ [x] := ⟨p.dropLast, p.getLast hne, (List.dropLast_concat_getLast hne).symm⟩
    have hx : x ∈ xs := hp x (by simp)
    have hq : ∀ y ∈ q, y ∈ xs := fun y hy => hp y (by simp [hy])
    rw [List.append_assoc, ih q (by simpa using hn) hq]
    simp only [List.singleton_append, countO, Ops.dictHash_ok (hash_of L hx), counts_step L q x hq hx]

/-! ### The loop over `a` -/

theorem sum_step (x : α) (hx : x ∈ xs) (F F' : α → Nat) (d : Nat) : ∀ l : List α, (∀ y ∈ l, y ∈ xs) →
    (l.Pairwise fun x y => cls o xs x ≠ cls o xs y) → (∀ y ∈ l, F' y = F y + if isT (o.eq y x) then d else 0) →
    (l.map F').sum = (l.map F).sum + if l.any (fun y => isT (o.eq y x)) then d else 0 := by
  intro l
  induction l with
  | nil => intro _ _ _; simp
  | cons y r ih =>
    intro h1 h2 h3
    obtain ⟨h4, h5⟩ := List.pairwise_cons.mp h2
    have := ih (fun z hz => h1 z (by simp [hz])) h5 (fun z hz => h3 z (by simp [hz]))
    have h6 := h3 y (by simp)
    simp only [List.map_cons, List.sum_cons, this]
    by_cases hy : isT (o.eq y x) = true
    · have hr : r.any (fun y => isT (o.eq y x)) = false := by
        rw [List.any_eq_false]
        intro z hz hzx
        rw [isT_val L z x (h1 z (by simp [hz])) hx] at hzx
        rw [isT_val L y x (h1 y (by simp)) hx] at hy
        simp only [beq_iff_eq] at hzx hy
        exact h4 z hz (by omega)
      rw [ite_eq_left hy] at h6
      have h7 : (y :: r).any (fun y => isT (o.eq y x)) = true := by simp [hy]
      rw [ite_eq_left h7, ite_eq_right (by rw [hr]; simp)]
      omega
    · rw [ite_eq_right hy] at h6
      have hy' : isT (o.eq y x) = false := by simpa using hy
      have h7 : (y :: r).any (fun y => isT (o.eq y x)) = r.any (fun y => isT (o.eq y x)) := by simp [hy']
      rw [h7]
      omega

theorem common_step (c p : List α) (x : α) (hp : ∀ y ∈ p, y ∈ xs) (hX : x ∈ xs) (hc : ∀ y ∈ c, y ∈ xs) :
    common o (p ++ [x]) c = common o p c + if cntEq o p x < cntEq o c x then 1 else 0 := by
  obtain ⟨d1, d2⟩ := distinct_ok L p.length p rfl hp
  have hd : ∀ y ∈ distinct o p, y ∈ xs := fun y hy => hp y (mem_distinct o p y hy)
  have hxx : isT (o.eq x x) = true := by rw [L.refl x hX]; rfl
  simp only [common, distinct_snoc, List.map_append, List.sum_append]
  rw [sum_step L x hX (fun y => min (cntEq o p y) (cntEq o c y)) _ (if cntEq o p x < cntEq o c x then 1 else 0) (distinct o p) hd d2, d1 x hX]
  · cases hcx : p.any (fun y => isT (o.eq y x)) with
    | true => simp
    | false =>
      have h0 := cntEq_zero o p x hcx
      simp only [Bool.false_eq_true, ite_false, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cntEq_snoc, h0, hxx, ite_true]
      split <;> omega
  · intro y hy
    rw [cntEq_snoc, isT_symm L x y hX (hd y hy)]
    cases hyx : isT (o.eq y x) with
    | false => simp
    | true =>
      rw [cntEq_congr L p hp x y hX (hd y hy) hyx, cntEq_congr L c hc x y hX (hd y hy) hyx]
      simp only [ite_true]
      split <;> omega

/-- `avail` after the elements `p` of `a`: what is left of each. -/
def avail (o : Ops α) (c p : List α) : DictO α Int := tab o (distinct o p) fun x => (cntEq o c x : Int) - cntEq o p x

theorem numb_val (c p : List α) (x : α) (hp : ∀ y ∈ p, y ∈ xs) (hX : x ∈ xs) (hc : ∀ y ∈ c, y ∈ xs) :
    dget o x (hashOf o x) (avail o c p) = .ok (some ((cntEq o c x : Int) - cntEq o p x)) ∨
    dget o x (hashOf o x) (avail o c p) = .ok none ∧
      ∃ w, dget o x (hashOf o x) (counts o c) = .ok w ∧ ((w.getD 0 : Nat) : Int) = (cntEq o c x : Int) - cntEq o p x := by
  have hd : ∀ (q : List α), (∀ y ∈ q, y ∈ xs) → ∀ y ∈ distinct o q, y ∈ xs := fun q hq y hy => hq y (mem_distinct o q y hy)
  have none_of : ∀ (q : List α), (∀ y ∈ q, y ∈ xs) → (distinct o q).find? (fun z => isT (o.eq z x)) = none → cntEq o q x = 0 := by
    intro q hq hf
    refine cntEq_zero o q x ?_
    rw [← (distinct_ok L q.length q rfl hq).1 x hX, List.any_eq_false]
    intro z hz
    exact List.find?_eq_none.mp hf z hz
  rw [avail, tab, dget_tab L _ x hX _ (hd p hp)]
  cases hf : (distinct o p).find? fun z => isT (o.eq z x) with
  | some z =>
    have hz := hd p hp z (List.mem_of_find?_eq_some hf)
    have he : isT (o.eq z x) = true := by simpa using List.find?_some hf
    left
    simp only [Option.map_some, cntEq_congr L p hp x z hX hz he, cntEq_congr L c hc x z hX hz he]
  | none =>
    refine .inr ⟨rfl, _, dget_tab L _ x hX _ (hd c hc), ?_⟩
    rw [none_of p hp hf]
    cases hg : (distinct o c).find? fun z => isT (o.eq z x) with
    | some z =>
      have hz := hd c hc z (List.mem_of_find?_eq_some hg)
      have he : isT (o.eq z x) = true := by simpa using List.find?_some hg
      simp [cntEq_congr L c hc x z hX hz he]
    | none => simp [none_of c hc hg]

theorem quick_run (c : List α) (hc : ∀ y ∈ c, y ∈ xs) : ∀ n, ∀ p : List α, p.length = n → (∀ y ∈ p, y ∈ xs) → ∀ rest,
    quickO o (counts o c) (p ++ rest) [] 0 = quickO o (counts o c) rest (avail o c p) (common o p c) := by
  intro n
  induction n with
  | zero => intro p hn _ rest; rw [List.length_eq_zero_iff.mp hn]; rfl
  | succ n ih =>
    intro p hn hp rest
    have hne : p ≠ [] := by intro h; simp [h] at hn
    obtain ⟨q, x, rfl⟩ : ∃ q x, p = q ++ [x] := ⟨p.dropLast, p.getLast hne, (List.dropLast_concat_getLast hne).symm⟩
    have hx : x ∈ xs := hp x (by simp)
    have hq : ∀ y ∈ q, y ∈ xs := fun y hy => hp y (by simp [hy])
    rw [List.append_assoc, ih q (by simpa using hn) hq]
    have hstep : dput o x (hashOf o x) (fun _ => (cntEq o c x : Int) - cntEq o q x - 1) (avail o c q) = .ok (avail o c (q ++ [x])) := by
      refine tab_step L q x hq hx _ _ _ (fun y hy => ?_) (fun hcx => ?_)
      · have hY := hq y (mem_distinct o q y hy)
        rw [cntEq_snoc, isT_symm L x y hx hY]
        cases hyx : isT (o.eq y x) with
        | false => simp
        | true =>
          rw [cntEq_congr L q hq x y hx hY hyx, cntEq_congr L c hc x y hx hY hyx]
          simp only [ite_true]
          omega
      · have : isT (o.eq x x) = true := by rw [L.refl x hx]; rfl
        simp only [cntEq_snoc, this, ite_true]
        omega
    have hm : (if (cntEq o c x : Int) - cntEq o q x > 0 then common o q c + 1 else common o q c) = common o (q ++ [x]) c := by
      rw [common_step L c q x hq hx hc]
      by_cases h : cntEq o q x < cntEq o c x
      · rw [ite_eq_left h, ite_eq_left (by omega)]
      · rw [ite_eq_right h, ite_eq_right (by omega)]; rfl
    rcases numb_val L c q x hq hx hc with h | ⟨h, w, h2, h3⟩
    · simp only [List.singleton_append, quickO, Ops.dictHash_ok (hash_of L hx), h, hstep, hm]
    · simp only [List.singleton_append, quickO, Ops.dictHash_ok (hash_of L hx), h, h2, h3, hstep, hm]

end

/-! ### Failures -/

theorem hash_ok_of {o : Ops α} {p : List α} (L : Lawful o p) (k : α) (hk : k ∈ distinct o p) : ∃ h, o.hash k = .ok h :=
  L.hash_ok k (mem_distinct o p k hk)

theorem keyIs_settled (o : Ops α) (y x : α) (h : Nat) (h1 : ∃ h', o.hash y = .ok h') (h2 : o.same y x = false)
    (h3 : o.hash y = .ok h → o.eq y x = .ok false) : keyIs o y (hashOf o y) x h = .ok false := by
  obtain ⟨h', h1⟩ := h1
  simp only [keyIs, h2, hashOf_eq h1, Bool.false_eq_true, ite_false]
  split
  · rename_i hh
    have hh : h' = h := by simpa using hh
    subst hh
    exact h3 h1
  · rfl

theorem dget_settled (o : Ops α) {V : Type} (x : α) (h : Nat) (v : α → V) (m : DictO α V) : ∀ ks : List α,
    (∀ k' ∈ ks, (∃ h', o.hash k' = .ok h') ∧ o.same k' x = false ∧ (o.hash k' = .ok h → o.eq k' x = .ok false)) →
    dget o x h (tab o ks v ++ m) = dget o x h m := by
  intro ks
  induction ks with
  | nil => intro _; rfl
  | cons y r ih =>
    intro hr
    obtain ⟨h1, h2, h3⟩ := hr y (by simp)
    have := ih fun k' hk' => hr k' (by simp [hk'])
    simp only [tab] at this
    simp only [tab, List.map_cons, List.cons_append, dget, keyIs_settled o y x h h1 h2 h3, this]

theorem dget_fails (o : Ops α) {V : Type} (x : α) (h : Nat) (v : α → V) (ks1 : List α) (k : α) (ks2 : List α) (e : PyExc)
    (h1 : ∀ k' ∈ ks1, (∃ h', o.hash k' = .ok h') ∧ o.same k' x = false ∧ (o.hash k' = .ok h → o.eq k' x = .ok false))
    (hs : o.same k x = false) (hk : o.hash k = .ok h) (he : o.eq k x = .error e) :
    dget o x h (tab o (ks1 ++ k :: ks2) v) = .error e := by
  have : tab o (ks1 ++ k :: ks2) v = tab o ks1 v ++ tab o (k :: ks2) v := by simp [tab]
  rw [this, dget_settled o x h v _ ks1 h1]
  simp [tab, dget, keyIs, hs, hashOf_eq hk, he]

theorem count_fails (o : Ops α) (p rest : List α) (x : α) (e : PyExc) (L : Lawful o p) (h : Fails o (distinct o p) x e) :
    countO o (p ++ x :: rest) [] = (counts o p, .error e) := by
  rw [count_run L p.length p rfl (fun _ h => h)]
  rcases h with h | ⟨h, k, ks1, ks2, h1, h2, h3, h4, h5, h6⟩
  · simp only [countO, h]
  · have : dput o x h (fun v => v.getD 0 + 1) (counts o p) = .error e := by
      rw [counts, tab, h2]
      refine dput_raises o x h _ e _ k ks2 h4 h5 h6 ks1 fun k' hk' => ⟨hash_ok_of L k' (by simp [h2, hk']), h3 k' hk'⟩
    simp only [countO, Ops.dictHash_ok h1, this]

theorem quick_fails (o : Ops α) (c p rest : List α) (x : α) (e : PyExc) (L : Lawful o (p ++ c))
    (h : Fails o (distinct o p ++ distinct o c) x e) : quickO o (counts o c) (p ++ x :: rest) [] 0 = .error e := by
  rw [quick_run L c (fun _ h => by simp [h]) p.length p rfl (fun _ h => by simp [h])]
  rcases h with h | ⟨h, k, ks1, ks2, h1, h2, h3, h4, h5, h6⟩
  · simp only [quickO, h]
  · have hok : ∀ k' ∈ distinct o p ++ distinct o c, ∃ h', o.hash k' = .ok h' := by
      intro k' hk'
      rcases List.mem_append.mp hk' with hk' | hk'
      · exact L.hash_ok k' (by simp [mem_distinct o p k' hk'])
      · exact L.hash_ok k' (by simp [mem_distinct o c k' hk'])
    rcases List.append_eq_append_iff.mp h2 with ⟨w, w1, w2⟩ | ⟨w, w1, w2⟩
    · -- every key of `avail` is settled, and one of `fullbcount` raises
      have g1 : dget o x h (avail o c p) = .ok none := by
        have := dget_settled o x h (fun x => (cntEq o c x : Int) - cntEq o p x) [] (distinct o p)
          fun k' hk' => ⟨hok k' (by simp [hk']), h3 k' (by simp [w1, hk'])⟩
        simpa [avail, dget] using this
      have g2 : dget o x h (counts o c) = .error e := by
        rw [counts, w2]
        exact dget_fails o x h _ w k ks2 e (fun k' hk' => ⟨hok k' (by simp [w2, hk']), h3 k' (by simp [w1, hk'])⟩) h4 h5 h6
      simp only [quickO, Ops.dictHash_ok h1, g1, g2]
    · cases w with
      | nil =>
        simp only [List.append_nil, List.nil_append] at w1 w2
        have g1 : dget o x h (avail o c p) = .ok none := by
          have := dget_settled o x h (fun x => (cntEq o c x : Int) - cntEq o p x) [] (distinct o p)
            fun k' hk' => ⟨hok k' (by simp [hk']), h3 k' (by rw [← w1]; exact hk')⟩
          simpa [avail, dget] using this
        have g2 : dget o x h (counts o c) = .error e := by
          rw [counts, ← w2]
          exact dget_fails o x h _ [] k ks2 e (by simp) h4 h5 h6
        simp only [quickO, Ops.dictHash_ok h1, g1, g2]
      | cons k0 w =>
        simp only [List.cons_append, List.cons.injEq] at w2
        obtain ⟨rfl, w2⟩ := w2
        have g1 : dget o x h (avail o c p) = .error e := by
          rw [avail, w1]
          exact dget_fails o x h _ ks1 k w e (fun k' hk' => ⟨hok k' (by simp [w1, hk']), h3 k' hk'⟩) h4 h5 h6
        simp only [quickO, Ops.dictHash_ok h1, g1]

def QuickBody : Prop := QuickIs quickM
theorem quickBody_proven : QuickBody := by
  intro α o s
  have key : ∀ (s : SMO α) (c : List α), s.fullb = some (counts o c) → 
      (Lawful o (s.a ++ c) → quickM o s = (s, calcRatioPy (common o s.a c : Nat) (s.a.length + s.b.length : Nat))) ∧
      ∀ p x rest e, s.a = p ++ x :: rest → Lawful o (p ++ c) → Fails o (distinct o p ++ distinct o c) x e → quickM o s = (s, .error e) := by
    intro s c hs
    have hself : { s with fullb := some (counts o c) } = s := by rw [← hs]
    refine ⟨fun L => ?_, fun p x rest e ha L h => ?_⟩
    · have := quick_run L c (fun _ h => by simp [h]) s.a.length s.a rfl (fun _ h => by simp [h]) []
      rw [List.append_nil] at this
      simp only [quickM, quickPairO, hs, this, quickO, hself]
    · simp only [quickM, quickPairO, hs, ha, quick_fails o c p rest x e L h]
      rw [← ha, hself]
  have reuse : ∀ c, s.fullb = none → countO o s.b [] = (counts o c, .ok ()) →
      quickM o s = quickM o { s with fullb := some (counts o c) } := by
    intro c h1 h2
    simp only [quickM, quickPairO, h1, h2]
  have cok : ∀ c, Lawful o c → countO o c [] = (counts o c, .ok ()) := by
    intro c L
    have := count_run L c.length c rfl (fun _ h => h) []
    rw [List.append_nil] at this
    rw [this]; rfl
  have sub : ∀ q c : List α, Lawful o (q ++ c) → Lawful o c := fun q c L =>
    ⟨fun x h => L.hash_ok x (by simp [h]), fun x h y h' => L.eq_ok x (by simp [h]) y (by simp [h']), fun x h => L.refl x (by simp [h]),
      fun x h y h' => L.symm x (by simp [h]) y (by simp [h']), fun x h y h' z h'' => L.trans x (by simp [h]) y (by simp [h']) z (by simp [h'']),
      fun x h y h' => L.hash_eq x (by simp [h]) y (by simp [h']), fun x h y h' => L.same_eq x (by simp [h]) y (by simp [h'])⟩
  constructor
  · intro c hc
    rcases hc with hc | ⟨hc, hb⟩
    · have hself : { s with fullb := some (counts o c) } = s := by rw [← hc]
      rw [hself]
      exact key s c hc
    · refine ⟨fun L => ?_, fun p x rest e ha L h => ?_⟩
      · refine (reuse c hc (hb ▸ cok c (sub _ _ L))).trans ?_
        exact (key { s with fullb := some (counts o c) } c rfl).1 L
      · refine (reuse c hc (hb ▸ cok c (sub _ _ L))).trans ?_
        exact (key { s with fullb := some (counts o c) } c rfl).2 p x rest e ha L h
  · intro p x rest e hn hb L h
    have h1 : quickM o s = ({ s with fullb := some (counts o p) }, .error e) := by
      simp only [quickM, quickPairO, hn, hb, count_fails o p rest x e L h]
    refine ⟨h1, fun L' => ?_⟩
    dsimp only
    rw [h1]
    exact (key { s with fullb := some (counts o p) } p rfl).1 L'

/-! ### What the docstrings say -/

/-- `2.0 * matches / length` rounded once, `1.0` for length 0. Exact for fewer than `2**52` matches and `2**53` elements. -/
theorem ratio_float (m l : Nat) (h : 2 * m ≤ l) (hl : l < 2 ^ 53) :
    calcRatioPy (m : Nat) (l : Nat) = .ok (if l = 0 then F64.one else F64.ofRat (2 * (m : Rat) / (l : Rat))) := by
  by_cases h0 : l = 0
  · subst h0
    simp [calcRatioPy]
  · have := (calcRatioBody_proven (m : Int) (l : Int)).2.1 (by omega) (by omega) (by omega)
    rw [this, ite_eq_right h0]
    by_cases hm : m = 0
    · subst hm
      have h1 : ¬((l : Int) < 0) := by omega
      have h2 : (2 * ((0 : Nat) : Rat) / (l : Rat)) = 0 := by simp [Rat.div_def]
      rw [h2, F64.ofRat_zero]
      simp only [Int.ofNat_zero, ite_true, h1, decide_false]
    · have : ((m : Nat) : Int) ≠ 0 := by omega
      rw [ite_eq_right this]
      rfl

theorem distinct_sum_le {o : Ops α} {xs : List α} (L : Lawful o xs) (l : List α) (hl : ∀ y ∈ l, y ∈ xs)
    (hd : l.Pairwise fun x y => cls o xs x ≠ cls o xs y) : ∀ n, ∀ c : List α, c.length = n → (∀ y ∈ c, y ∈ xs) →
    (l.map (cntEq o c)).sum ≤ c.length := by
  intro n
  induction n with
  | zero =>
    intro c hn _
    rw [List.length_eq_zero_iff.mp hn]
    have : l.map (cntEq o []) = l.map fun _ => 0 := rfl
    rw [this]
    clear hl hd this
    induction l with
    | nil => simp
    | cons y r ih => simpa using ih
  | succ n ih =>
    intro c hn hc
    have hne : c ≠ [] := by intro h; simp [h] at hn
    obtain ⟨q, x, rfl⟩ : ∃ q x, c = q ++ [x] := ⟨c.dropLast, c.getLast hne, (List.dropLast_concat_getLast hne).symm⟩
    have hx : x ∈ xs := hc x (by simp)
    have hq : ∀ y ∈ q, y ∈ xs := fun y hy => hc y (by simp [hy])
    have h1 := ih q (by simpa using hn) hq
    rw [sum_step L x hx (cntEq o q) (cntEq o (q ++ [x])) 1 l hl hd fun y hy => by
      rw [cntEq_snoc, isT_symm L x y hx (hl y hy)]]
    simp only [List.length_append, List.length_singleton]
    split <;> omega

theorem sum_le {β : Type} (f g : β → Nat) : ∀ l : List β, (∀ x ∈ l, f x ≤ g x) → (l.map f).sum ≤ (l.map g).sum := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons x r ih =>
    intro h
    have h1 := ih fun y hy => h y (by simp [hy])
    have h2 := h x (by simp)
    simp only [List.map_cons, List.sum_cons]
    omega

theorem common_le {o : Ops α} {a c : List α} (L : Lawful o (a ++ c)) : common o a c ≤ min a.length c.length := by
  have ha : ∀ y ∈ a, y ∈ a ++ c := fun y h => by simp [h]
  have hc : ∀ y ∈ c, y ∈ a ++ c := fun y h => by simp [h]
  obtain ⟨_, d2⟩ := distinct_ok L a.length a rfl ha
  have hd : ∀ y ∈ distinct o a, y ∈ a ++ c := fun y hy => ha y (mem_distinct o a y hy)
  have h1 := distinct_sum_le L _ hd d2 a.length a rfl ha
  have h2 := distinct_sum_le L _ hd d2 c.length c rfl hc
  have h3 : common o a c ≤ ((distinct o a).map (cntEq o a)).sum := sum_le _ _ _ fun x _ => Nat.min_le_left ..
  have h4 : common o a c ≤ ((distinct o a).map (cntEq o c)).sum := sum_le _ _ _ fun x _ => Nat.min_le_right ..
  omega

/-- "An upper bound on ratio()": on a new matcher over lawful elements the three ratios are floats with
`0.0 <= ratio() <= quick_ratio() <= real_quick_ratio() <= 1.0`. `real_quick_ratio()` is `2 * min(la, lb) / (la + lb)` rounded
once, and `1.0` for two empty sequences, as the other two are. Two sequences of `2**53` elements together do not fit in memory. -/
def RatioOrder : Prop :=
  ∀ (α : Type) (o : Ops α) (isjunk : Option (α → Py Bool)) (a b : List α) (auto : Bool) (s : SMO α), Lawful o (a ++ b) →
    makeO o isjunk a b auto = .ok s → a.length + b.length < 2 ^ 53 →
    ∃ r q w : F64, (ratioM o s).2 = .ok r ∧ (quickM o s).2 = .ok q ∧ realQuickM s = (s, .ok w) ∧
      r.isFinite = true ∧ q.isFinite = true ∧ w.isFinite = true ∧
      0 ≤ r.toRat ∧ r.toRat ≤ q.toRat ∧ q.toRat ≤ w.toRat ∧ w.toRat ≤ 1 ∧
      w = (if a.length + b.length = 0 then F64.one else F64.ofRat (2 * ((min a.length b.length : Nat) : Rat) / ((a.length + b.length : Nat) : Rat))) ∧
      (a = [] → b = [] → r = F64.one ∧ q = F64.one)

theorem quot_mono {m n l : Nat} (h : m ≤ n) (hl : l ≠ 0) (h2 : 2 * n ≤ l) :
    0 ≤ 2 * (m : Rat) / (l : Rat) ∧ 2 * (m : Rat) / (l : Rat) ≤ 2 * (n : Rat) / (l : Rat) ∧ 2 * (n : Rat) / (l : Rat) ≤ 1 := by
  have hl' : (0 : Rat) < (l : Rat) := by exact_mod_cast Nat.pos_of_ne_zero hl
  have hi : (0 : Rat) ≤ (l : Rat)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr hl')
  have hm : (0 : Rat) ≤ (m : Rat) := by exact_mod_cast Nat.zero_le m
  have hmn : (m : Rat) ≤ (n : Rat) := by exact_mod_cast h
  have hnl : 2 * (n : Rat) ≤ (l : Rat) := by exact_mod_cast h2
  have e1 : (l : Rat) * (l : Rat)⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
  refine ⟨?_, ?_, ?_⟩
  · rw [Rat.div_def]; exact Rat.mul_nonneg (by grind) hi
  · rw [Rat.div_def, Rat.div_def]; exact Rat.mul_le_mul_of_nonneg_right (by grind) hi
  · rw [Rat.div_def, ← e1]; exact Rat.mul_le_mul_of_nonneg_right hnl hi

theorem one_facts : F64.one.isFinite = true ∧ F64.one.toRat = 1 ∧ F64.ofRat 1 = F64.one := by decide +kernel

theorem unit_finite {q : Rat} (h0 : 0 ≤ q) (h1 : q ≤ 1) : (F64.ofRat q).isFinite = true := by
  rw [F64.ofRat_isFinite, abs_of_nonneg h0]
  have : (1 : Rat) < overflowLimit := by decide +kernel
  grind

theorem makeO_ab (o : Ops α) (isjunk : Option (α → Py Bool)) (a b : List α) (auto : Bool) (s : SMO α)
    (h : makeO o isjunk a b auto = .ok s) : s.a = a ∧ s.b = b ∧ s.blocks = none := by
  simp only [makeO, setSeq2O, chainBO, Bool.false_eq_true, ite_false] at h
  split at h
  · rename_i s1 he
    simp only [Except.ok.injEq] at h
    subst h
    split at he
    · cases he
    · split at he
      · cases he
      · simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, -⟩ := he
        exact ⟨rfl, rfl, rfl⟩
  · cases h

theorem ratioOrder_proven : RatioOrder := by
  intro α o isjunk a b auto s L h hlen
  obtain ⟨s1, m, l, s2, q, k, e1, e2, hmq⟩ := quickBoundO_proven α o isjunk a b auto s L h
  obtain ⟨s1', m', l', e1', hl, _⟩ := ratioBoundO_proven α o isjunk a b auto s L h
  rw [e1] at e1'
  simp only [Except.ok.injEq, Prod.mk.injEq] at e1'
  obtain ⟨rfl, rfl, rfl⟩ := e1'
  obtain ⟨F, t, _, _, S, _, h7⟩ := make_sim L isjunk auto s h
  obtain ⟨ha, hb, _⟩ := makeO_ab o isjunk a b auto s h
  have r1 : (ratioM o s).2 = calcRatioPy (m : Nat) (l : Nat) := by
    simp only [ratioPairO] at e1
    cases hg : getBlocksO o s with
    | error e => rw [hg] at e1; cases e1
    | ok p =>
      rw [hg] at e1
      simp only [Except.ok.injEq, Prod.mk.injEq] at e1
      obtain ⟨e3, e4, e5⟩ := e1
      simp only [ratioM, hg, e4, e5]
  have q1 : (quickM o s).2 = calcRatioPy (q : Nat) (k : Nat) := by simp only [quickM, e2]
  have q2 : q = common o a b ∧ k = a.length + b.length := by
    have hc : ∀ y ∈ b, y ∈ a ++ b := fun _ h => mem_right h
    have c1 := count_run L b.length b rfl hc []
    have c2 := quick_run L b hc a.length a rfl (fun _ h => mem_left h) []
    rw [List.append_nil] at c1 c2
    simp only [quickPairO, h7, ha, hb, c1, c2, countO, quickO, Prod.mk.injEq, Except.ok.injEq] at e2
    exact ⟨e2.2.1.symm, e2.2.2.symm⟩
  obtain ⟨hq, rfl⟩ := q2
  subst hl
  have hcom := common_le L
  rw [← hq] at hcom
  have hmin : 2 * min a.length b.length ≤ a.length + b.length := by omega
  have w1 : realQuickM s = (s, .ok (if a.length + b.length = 0 then F64.one else
      F64.ofRat (2 * ((min a.length b.length : Nat) : Rat) / ((a.length + b.length : Nat) : Rat)))) := by
    simp only [realQuickM, ha, hb]
    rw [ratio_float _ _ hmin hlen]
  refine ⟨_, _, _, r1.trans (ratio_float _ _ (by omega) hlen), q1.trans (ratio_float _ _ (by omega) hlen), w1, ?_⟩
  by_cases h0 : a.length + b.length = 0
  · simp only [h0, ite_true, one_facts]
    refine ⟨trivial, trivial, trivial, by decide, Rat.le_refl, Rat.le_refl, Rat.le_refl, trivial, fun _ _ => ⟨trivial, trivial⟩⟩
  · simp only [h0, ite_false]
    obtain ⟨m0, m1, _⟩ := quot_mono (l := a.length + b.length) hmq h0 (by omega)
    obtain ⟨n0, n1, n2⟩ := quot_mono (l := a.length + b.length) hcom h0 hmin
    have w0 := Rat.le_trans n0 n1
    have u1 := unit_finite m0 (Rat.le_trans m1 (Rat.le_trans n1 n2))
    have u2 := unit_finite n0 (Rat.le_trans n1 n2)
    have u3 := unit_finite w0 n2
    refine ⟨u1, u2, u3, DQ.ofRat_nonneg m0 u1, DQ.ofRat_mono m1 u1 u2, DQ.ofRat_mono n1 u2 u3, ?_, trivial, ?_⟩
    · have := DQ.ofRat_mono n2 u3 (by rw [one_facts.2.2]; exact one_facts.1)
      rw [one_facts.2.2, one_facts.2.1] at this
      exact this
    · intro h1 h2
      subst h1 h2
      exact absurd rfl h0

/-! ### Equal and disjoint sequences -/

/-- "This is 1 if the sequences are identical, and 0 if they have nothing in common", for any `isjunk` and `autojunk`: `SetUp` is
the matcher that `__chain_b` leaves (`ChainLaw`), here with no cached blocks. -/
def RatioEnds : Prop :=
  ∀ (α : Type) (o : Ops α) (a b : List α) (g : α → Bool) (auto : Bool) (s : SMO α), Lawful o (a ++ b) → SetUp o a b g auto s →
    s.blocks = none → a.length + b.length < 2 ^ 53 →
    ((∃ h : a.length = b.length, ∀ i (hi : i < a.length), o.eq a[i] (b[i]'(h ▸ hi)) = .ok true) → (ratioM o s).2 = .ok F64.one) ∧
    ((∀ x ∈ a, ∀ y ∈ b, o.eq x y = .ok false) → a ≠ [] ∨ b ≠ [] → (ratioM o s).2 = .ok (F64.zero false))

theorem junk_congr {o : Ops α} {a b : List α} (L : Lawful o (a ++ b)) (g : α → Bool) (auto : Bool) (x y : α) (hX : x ∈ a ++ b)
    (hY : y ∈ a ++ b) (he : isT (o.eq y x) = true) : Junk o b g y = Junk o b g x ∧ Popular o auto b y = Popular o auto b x := by
  have hp := places_eq L b (fun _ h => mem_right h) x y hX hY he
  refine ⟨?_, by simp only [Popular, hp]⟩
  rw [isT_val L y x hY hX] at he
  have he : cls o (a ++ b) y = cls o (a ++ b) x := by simpa using he
  simp only [Junk]
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  constructor <;> rintro ⟨z, hz, hw⟩ <;> refine ⟨z, hz, ?_⟩ <;>
    (have hZ : z ∈ a ++ b := mem_right (mem_distinct o b z hz)
     rw [isT_val L z _ hZ (by assumption)] at hw ⊢
     rw [he] at *
     exact hw)

theorem joined_sum : ∀ l : List T, ((joined l).map (·.2.2)).sum = (l.map (·.2.2)).sum := by
  intro l
  induction l with
  | nil => rfl
  | cons x r ih =>
    obtain ⟨i, j, k⟩ := x
    simp only [joined, List.map_cons, List.sum_cons, ← ih]
    cases joined r with
    | nil => simp
    | cons y r' =>
      obtain ⟨i', j', k'⟩ := y
      simp only
      split
      · simp only [List.map_cons, List.sum_cons]; omega
      · simp

/-- On a box of the same lines of two sequences that are equal element by element, the match is on the diagonal and not empty. -/
theorem find_diag {o : Ops α} {a b : List α} (L : Lawful o (a ++ b)) {g : α → Bool} {auto : Bool} {s : SMO α}
    (S : SetUp o a b g auto s) (hab : a.length = b.length)
    (he : ∀ i (hi : i < a.length), o.eq a[i] (b[i]'(hab ▸ hi)) = .ok true) (lo hi : Nat) (h1 : lo ≤ hi) (h2 : hi ≤ a.length) :
    ∃ x k, findLongestO o s lo hi lo hi = .ok (x, x, k) ∧ (lo < hi → k ≠ 0) := by
  obtain ⟨i, j, k, p, q, u, v, ⟨b1, b2, b3, b4, b5, b6, b7⟩, _, hq, _, hv, hf⟩ :=
    findDoc_proven α o a b g auto s lo hi lo hi L S h1 h2 h1 (by omega)
  have hself : ∀ (P : α → Prop) t (ht : t < a.length), P (b[t]'(hab ▸ ht)) → SameAt o a b P t t := fun P t ht hP =>
    ⟨_, _, List.getElem?_eq_getElem ht, List.getElem?_eq_getElem (hab ▸ ht), he t ht, hP⟩
  have hij : i = j := by
    by_cases hk : k = 0
    · have := b6 hk; omega
    · have h3 := b7 j j k (by omega) (by omega) (by omega) (by omega) (by omega) fun t ht => by
        obtain ⟨x, y, _, y2, _, y4⟩ := b5 t ht
        obtain ⟨hlt, hy⟩ := List.getElem?_eq_some_iff.mp y2
        subst hy
        exact hself _ (j + t) (by omega) y4
      have h4 := b7 i i k (by omega) (by omega) (by omega) (by omega) (by omega) fun t ht => by
        obtain ⟨x, y, y1, y2, y3, y4⟩ := b5 t ht
        obtain ⟨hlt, hx⟩ := List.getElem?_eq_some_iff.mp y1
        subst hx
        have hX : a[i + t] ∈ a ++ b := mem_left (List.getElem_mem hlt)
        have hY : y ∈ a ++ b := mem_right (List.mem_of_getElem? y2)
        have hZ : (b[i + t]'(hab ▸ hlt)) ∈ a ++ b := mem_right (List.getElem_mem _)
        have hzy : isT (o.eq (b[i + t]'(hab ▸ hlt)) y) = true := by
          have e1 : o.eq (b[i + t]'(hab ▸ hlt)) a[i + t] = .ok true := by rw [L.symm _ hZ _ hX]; exact he _ hlt
          rw [L.trans _ hZ _ hX _ hY e1 y3]; rfl
        obtain ⟨c1, c2⟩ := junk_congr L g auto y _ hY hZ hzy
        exact hself _ (i + t) hlt ⟨c1.trans y4.1, c2.trans y4.2⟩
      omega
  subst hij
  refine ⟨_, _, hf, fun hlt h0 => ?_⟩
  have k0 : k = 0 := by omega
  have := b6 k0
  have q0 : q = 0 := by omega
  have v0 : v = 0 := by omega
  subst k0 q0 v0
  obtain ⟨rfl, _⟩ := this
  cases hJ : Junk o b g (b[i]'(by omega)) with
  | false => exact hq.2 ⟨by omega, by omega, by simpa using hself (fun y => Junk o b g y = false) i (by omega) hJ⟩
  | true => exact hv.2 ⟨by omega, by omega, by simpa using hself (fun y => Junk o b g y = true) i (by omega) hJ⟩

theorem walk_diag {o : Ops α} {s : SMO α} (hs : Incr s) (n : Nat)
    (hd : ∀ lo hi, lo ≤ hi → hi ≤ n → ∃ x k, findLongestO o s lo hi lo hi = .ok (x, x, k) ∧ (lo < hi → k ≠ 0)) :
    ∀ {a1 a2 b1 b2 : Nat} {r : Py (List T)}, Walk (findLongestO o s) a1 a2 b1 b2 r → b1 = a1 → b2 = a2 → a1 ≤ a2 → a2 ≤ n →
      ∃ l, r = .ok l ∧ (l.map (·.2.2)).sum = a2 - a1 := by
  intro a1 a2 b1 b2 r h
  induction h with
  | raises h =>
    intro e1 e2 h1 h2
    subst e1 e2
    obtain ⟨x, k, h3, _⟩ := hd _ _ h1 h2
    rw [h] at h3; cases h3
  | none h =>
    intro e1 e2 h1 h2
    subst e1 e2
    obtain ⟨x, k, h3, h4⟩ := hd _ _ h1 h2
    rw [h] at h3; cases h3
    refine ⟨[], rfl, ?_⟩
    simp only [List.map_nil, List.sum_nil]
    apply Classical.byContradiction
    intro hc
    exact h4 (by omega) rfl
  | @some _ _ b1 b2 x y k r l h hk hr hr' hl hl' ihr ihl =>
    intro e1 e2 h1 h2
    subst e1 e2
    obtain ⟨x', k', h3, h4⟩ := hd _ _ h1 h2
    have h3 := h.symm.trans h3
    simp only [Except.ok.injEq, Prod.mk.injEq] at h3
    have hxy : x = y := by omega
    subst hxy
    have hb := find_box o s hs _ _ _ _ h1 h1 _ _ _ h
    have R : ∃ l, r = Except.ok l ∧ (l.map (·.2.2)).sum = b2 - (x + k) := by
      by_cases hc : x + k < b2 ∧ x + k < b2
      · exact ihr hc rfl rfl (by omega) h2
      · exact ⟨[], hr' hc, by simp only [List.map_nil, List.sum_nil]; omega⟩
    have Q : ∃ l', l = Except.ok l' ∧ (l'.map (·.2.2)).sum = x - b1 := by
      by_cases hc : b1 < x ∧ b1 < x
      · exact ihl hc rfl rfl (by omega) (by omega)
      · exact ⟨[], hl' hc, by simp only [List.map_nil, List.sum_nil]; omega⟩
    obtain ⟨l1, g1, g2⟩ := R
    obtain ⟨l2, g3, g4⟩ := Q
    subst g1 g3
    refine ⟨_, rfl, ?_⟩
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, g2, g4]
    obtain ⟨c1, c2, _, _⟩ := hb
    clear g2 g4 hd h h3 h4 hr hr' hl hl' ihr ihl
    omega

theorem ratioEnds_proven : RatioEnds := by
  intro α o a b g auto s L S hn hlen
  have hs := setUp_incr S
  obtain ⟨w, w1, w2⟩ := (blocksBody_proven α o s hs).2 hn
  have val : ∀ l, w = .ok l → (ratioM o s).2 = calcRatioPy ((l.map (·.2.2)).sum : Nat) (a.length + b.length : Nat) := by
    intro l hl
    subst hl
    have h1 := (ratioBody_proven α o s).2 _ (by dsimp only at w2; rw [w2])
    dsimp only at h1
    rw [h1, S.1, S.2.1]
    simp only [List.map_append, List.sum_append, joined_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  rw [S.1, S.2.1] at w1
  constructor
  · rintro ⟨hab, he⟩
    rw [← hab] at w1
    obtain ⟨l, h1, h2⟩ := walk_diag hs a.length (find_diag L S hab he) w1 rfl rfl (by omega) (by omega)
    rw [val l h1, h2, ratio_float _ _ (by omega) hlen]
    congr 1
    by_cases h0 : a.length + b.length = 0
    · rw [ite_eq_left h0]
    · rw [ite_eq_right h0]
      have hl' : (0 : Rat) < ((a.length + b.length : Nat) : Rat) := by exact_mod_cast Nat.pos_of_ne_zero h0
      have : 2 * ((a.length - 0 : Nat) : Rat) = ((a.length + b.length : Nat) : Rat) := by
        rw [← hab]; push_cast; grind
      rw [this, Rat.div_def, Rat.mul_inv_cancel _ (by grind), one_facts.2.2]
  · intro hdis hne
    have h0 : a.length + b.length ≠ 0 := by
      rcases hne with h | h <;> (have := List.length_pos_iff.mpr h; omega)
    have no : ∀ P i j, ¬SameAt o a b P i j := by
      rintro P i j ⟨x, y, h1, h2, h3, _⟩
      rw [hdis x (List.mem_of_getElem? h1) y (List.mem_of_getElem? h2)] at h3
      cases h3
    obtain ⟨i, j, k, p, q, u, v, ⟨_, _, _, _, b5, _, _⟩, hp, hq, hu, hv, hf⟩ :=
      findDoc_proven α o a b g auto s 0 a.length 0 b.length L S (by omega) (by omega) (by omega) (by omega)
    have z : ∀ {C : Nat → Prop} {n}, Most C n → (∀ t, ¬C t) → n = 0 := by
      intro C n hm hC
      cases n with
      | zero => rfl
      | succ n => exact absurd (hm.1 0 (by omega)) (hC 0)
    have k0 : k = 0 := by
      cases k with
      | zero => rfl
      | succ k => exact absurd (b5 0 (by omega)) (no _ _ _)
    have p0 := z hp fun t h => no _ _ _ h.2.2
    have q0 := z hq fun t h => no _ _ _ h.2.2
    have u0 := z hu fun t h => no _ _ _ h.2.2
    have v0 := z hv fun t h => no _ _ _ h.2.2
    subst k0 p0 q0 u0 v0
    have hw := walk_det w1 (.none hf)
    rw [val [] hw, List.map_nil, List.sum_nil, ratio_float _ _ (by omega) hlen, ite_eq_right h0]
    have h2 : (2 * ((0 : Nat) : Rat) / ((a.length + b.length : Nat) : Rat)) = 0 := by simp [Rat.div_def]
    rw [h2, F64.ofRat_zero]

end PyLean.TextLibs.Difflib

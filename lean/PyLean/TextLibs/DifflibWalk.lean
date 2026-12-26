import PyLean.TextLibs.DifflibFind

/-!
`get_matching_blocks`, `get_opcodes`, `get_grouped_opcodes` and `ratio` (`Lib/difflib.py:422-621`), whole bodies, for any
elements and any matcher whose places increase.
-/

namespace PyLean.TextLibs.Difflib

open PyLean

variable {α : Type}

/-! ### `get_matching_blocks` -/

/-- What comes out of the two parts of a box around its block: the part on the right is searched first, so its exception
wins; else the blocks on the left, the block, the blocks on the right. -/
def around (x : T) : Py (List T) → Py (List T) → Py (List T)
  | .error e, _ => .error e
  | _, .error e => .error e
  | .ok r, .ok l => .ok (l ++ x :: r)

/-- The blocks of the box `(alo, ahi, blo, bhi)`: that of `find_longest_match`, and those of the parts of the box before it
and after it in both sequences, when neither side of such a part is empty. -/
inductive Walk (find : Nat → Nat → Nat → Nat → Py Best) : Nat → Nat → Nat → Nat → Py (List T) → Prop
  | raises {alo ahi blo bhi : Nat} {e : PyExc} (h : find alo ahi blo bhi = .error e) : Walk find alo ahi blo bhi (.error e)
  | none {alo ahi blo bhi i j : Nat} (h : find alo ahi blo bhi = .ok (i, j, 0)) : Walk find alo ahi blo bhi (.ok [])
  | some {alo ahi blo bhi i j k : Nat} {r l : Py (List T)} (h : find alo ahi blo bhi = .ok (i, j, k)) (hk : k ≠ 0)
      (hr : i + k < ahi ∧ j + k < bhi → Walk find (i + k) ahi (j + k) bhi r) (hr' : ¬(i + k < ahi ∧ j + k < bhi) → r = .ok [])
      (hl : alo < i ∧ blo < j → Walk find alo i blo j l) (hl' : ¬(alo < i ∧ blo < j) → l = .ok []) :
      Walk find alo ahi blo bhi (around (i, j, k) r l)

/-- Blocks that touch in both sequences become one. -/
def joined : List T → List T
  | [] => []
  | (i, j, k) :: r =>
    match joined r with
    | (i', j', k') :: r' => if i + k = i' ∧ j + k = j' then (i, j, k + k') :: r' else (i, j, k) :: (i', j', k') :: r'
    | [] => [(i, j, k)]

/-- `f` is `get_matching_blocks`: the cached list as it is; else the blocks of the whole box, those that touch joined, then
`(len(a), len(b), 0)`, which are cached; an exception of `find_longest_match` comes out, and nothing is cached. -/
def BlocksIs (f : ∀ {α : Type}, Ops α → SMO α → SMO α × Py (List T)) : Prop :=
  ∀ (α : Type) (o : Ops α) (s : SMO α), Incr s →
    (∀ l, s.blocks = some l → f o s = (s, .ok l)) ∧
    (s.blocks = none → ∃ w, Walk (findLongestO o s) 0 s.a.length 0 s.b.length w ∧
      match w with
      | .error e => f o s = (s, .error e)
      | .ok l => f o s = ({ s with blocks := some (joined l ++ [(s.a.length, s.b.length, 0)]) },
          .ok (joined l ++ [(s.a.length, s.b.length, 0)])))

/-- `get_matching_blocks` with the matcher it leaves, which is the one it got when it raises. -/
def blocksM (o : Ops α) (s : SMO α) : SMO α × Py (List T) :=
  match getBlocksO o s with
  | .error e => (s, .error e)
  | .ok (s, l) => (s, .ok l)

theorem walk_det {find : Nat → Nat → Nat → Nat → Py Best} {alo ahi blo bhi : Nat} {w w' : Py (List T)}
    (h : Walk find alo ahi blo bhi w) (h' : Walk find alo ahi blo bhi w') : w = w' := by
  induction h generalizing w' with
  | raises h =>
    cases h' with
    | raises h2 => rw [h] at h2; cases h2; rfl
    | none h2 => rw [h] at h2; cases h2
    | some h2 _ _ _ _ _ => rw [h] at h2; cases h2
  | none h =>
    cases h' with
    | raises h2 => rw [h] at h2; cases h2
    | none h2 => rfl
    | some h2 hk _ _ _ _ => rw [h] at h2; cases h2; exact absurd rfl hk
  | @some alo ahi blo bhi i j k r l h hk hr hr' hl hl' ihr ihl =>
    cases h' with
    | raises h2 => rw [h] at h2; cases h2
    | none h2 => rw [h] at h2; cases h2; exact absurd rfl hk
    | some h2 hk2 gr gr' gl gl' =>
      rename_i r2 l2
      rw [h] at h2
      cases h2
      have e1 : r = r2 := by
        by_cases hc : i + k < ahi ∧ j + k < bhi
        · exact ihr hc (gr hc)
        · exact (hr' hc).trans (gr' hc).symm
      have e2 : l = l2 := by
        by_cases hc : alo < i ∧ blo < j
        · exact ihl hc (gl hc)
        · exact (hl' hc).trans (gl' hc).symm
      rw [e1, e2]

/-- The block of `find_longest_match` lies in its box. -/
theorem find_box (o : Ops α) (s : SMO α) (hs : Incr s) (alo ahi blo bhi : Nat) (h1 : alo ≤ ahi) (h2 : blo ≤ bhi) (i j k : Nat)
    (h : findLongestO o s alo ahi blo bhi = .ok (i, j, k)) : alo ≤ i ∧ i + k ≤ ahi ∧ blo ≤ j ∧ j + k ≤ bhi := by
  have H := findLongestO_steps o s hs alo ahi blo bhi
  rcases rows_or o s alo (ahi - alo) with hr | ⟨m, e, c1, c2, c3, c4⟩
  · let r : Nat → List Nat := fun i => if alo ≤ i ∧ i < ahi then (match rowO o s i with | .ok l => l | .error _ => []) else []
    have r1 : ∀ i, alo ≤ i → i < ahi → rowO o s i = .ok (r i) := by
      intro i a b
      obtain ⟨l, hl⟩ := hr i a (by omega)
      simp only [r, a, b, and_self, ite_true, hl]
    have r2 : ∀ i, ¬(alo ≤ i ∧ i < ahi) → r i = [] := fun i hi => ite_eq_right hi
    obtain ⟨i0, j0, k0, ⟨b1, b2, b3, b4, _, b6, _⟩, hA⟩ := H.2 r r1 r2
    have hjk : j0 + k0 ≤ bhi := by
      by_cases hk : k0 = 0
      · have := b6 hk; omega
      · exact b4 hk
    have step : ∀ (T : Nat → Py Bool) (Q : Nat → Prop), After T (findLongestO o s alo ahi blo bhi) Q → ∃ n, (∀ t, t < n → T t = .ok true) ∧ Q n := by
      intro T Q ⟨n, ⟨n1, n2⟩, n3, n4⟩
      refine ⟨n, n1, ?_⟩
      cases ht : T n with
      | error e => rw [n3 e ht] at h; cases h
      | ok b =>
        cases b with
        | true => exact absurd ht n2
        | false => exact n4 ht
    have lft : ∀ jk (i j n : Nat), alo ≤ i → blo ≤ j → (∀ t, t < n → leftC o s jk alo blo i j t = .ok true) →
        alo ≤ i - n ∧ blo ≤ j - n ∧ n ≤ i ∧ n ≤ j := by
      intro jk i j n hi hj hn
      cases n with
      | zero => omega
      | succ n =>
        have := hn n (by omega)
        simp only [leftC] at this
        by_cases hc : alo < i - n ∧ blo < j - n
        · omega
        · rw [ite_eq_right hc] at this; cases this
    have rgt : ∀ jk (i j k n : Nat), i + k ≤ ahi → j + k ≤ bhi → (∀ t, t < n → rightC o s jk ahi bhi i j k t = .ok true) →
        i + (k + n) ≤ ahi ∧ j + (k + n) ≤ bhi := by
      intro jk i j k n hi hj hn
      cases n with
      | zero => omega
      | succ n =>
        have := hn n (by omega)
        simp only [rightC] at this
        by_cases hc : i + (k + n) < ahi ∧ j + (k + n) < bhi
        · omega
        · rw [ite_eq_right hc] at this; cases this
    obtain ⟨p, p1, hA⟩ := step _ _ hA
    have p2 := lft _ _ _ _ b1 b3 p1
    obtain ⟨q, q1, hA⟩ := step _ _ hA
    have q2 := rgt _ _ _ _ _ (by omega) (by omega) q1
    obtain ⟨u, u1, hA⟩ := step _ _ hA
    have u2 := lft _ _ _ _ p2.1 p2.2.1 u1
    obtain ⟨v, v1, hA⟩ := step _ _ hA
    have v2 := rgt _ _ _ _ _ (by omega) (by omega) v1
    rw [h] at hA
    simp only [Except.ok.injEq, Prod.mk.injEq] at hA
    omega
  · rw [H.1 m e c1 (by omega) c3 c4] at h
    cases h

/-- Blocks in order, none empty, inside a box. -/
def InBox (alo ahi blo bhi : Nat) (l : List T) : Prop :=
  l.Pairwise BfT ∧ ∀ t ∈ l, 1 ≤ t.2.2 ∧ alo ≤ t.1 ∧ t.1 + t.2.2 ≤ ahi ∧ blo ≤ t.2.1 ∧ t.2.1 + t.2.2 ≤ bhi

/-- The queue works a box off within `2 * width + 1` steps, and then goes on with the rest. -/
theorem walk_loop (o : Ops α) (s : SMO α) (hs : Incr s) : ∀ w alo ahi blo bhi, ahi - alo ≤ w → alo ≤ ahi → blo ≤ bhi →
    ∃ n r, Walk (findLongestO o s) alo ahi blo bhi r ∧ n ≤ 2 * (ahi - alo) + 1 ∧
      (∀ e, r = .error e → ∀ fuel q found, blockLoopO o s (fuel + n) ((alo, ahi, blo, bhi) :: q) found = .error e) ∧
      (∀ l, r = .ok l → InBox alo ahi blo bhi l ∧ ∃ l' : List T, l'.Perm l ∧
        ∀ fuel q found, blockLoopO o s (fuel + n) ((alo, ahi, blo, bhi) :: q) found = blockLoopO o s fuel q (l' ++ found)) := by
  intro w
  induction w with
  | zero =>
    intro alo ahi blo bhi hw h1 h2
    cases hf : findLongestO o s alo ahi blo bhi with
    | error e =>
      refine ⟨1, _, .raises hf, by omega, ?_, by simp⟩
      intro e' he fuel q found
      cases he
      simp only [blockLoopO, hf]
    | ok b =>
      obtain ⟨i, j, k⟩ := b
      have := find_box o s hs alo ahi blo bhi h1 h2 i j k hf
      have hk : k = 0 := by omega
      subst hk
      refine ⟨1, _, .none hf, by omega, by simp, ?_⟩
      intro l hl
      cases hl
      refine ⟨⟨List.Pairwise.nil, by simp⟩, [], .refl _, ?_⟩
      intro fuel q found
      simp [blockLoopO, hf]
  | succ w ih =>
    intro alo ahi blo bhi hw h1 h2
    cases hf : findLongestO o s alo ahi blo bhi with
    | error e =>
      refine ⟨1, _, .raises hf, by omega, ?_, by simp⟩
      intro e' he fuel q found
      cases he
      simp only [blockLoopO, hf]
    | ok b =>
      obtain ⟨i, j, k⟩ := b
      have hb := find_box o s hs alo ahi blo bhi h1 h2 i j k hf
      by_cases hk : k = 0
      · subst hk
        refine ⟨1, _, .none hf, by omega, by simp, ?_⟩
        intro l hl
        cases hl
        refine ⟨⟨List.Pairwise.nil, by simp⟩, [], .refl _, ?_⟩
        intro fuel q found
        simp [blockLoopO, hf]
      · -- a part of the box, which may be left out
        have part : ∀ a1 a2 b1 b2 : Nat, a2 - a1 ≤ w → a1 ≤ a2 → b1 ≤ b2 → ∀ (c : Prop) [Decidable c], (c → a1 < a2) →
            ∃ n r, (c → Walk (findLongestO o s) a1 a2 b1 b2 r) ∧ (¬c → r = .ok []) ∧ n ≤ 2 * (a2 - a1) + 1 ∧ (¬c → n = 0) ∧
              (∀ e, r = .error e → ∀ fuel q found, blockLoopO o s (fuel + n) (if c then (a1, a2, b1, b2) :: q else q) found = .error e) ∧
              (∀ l, r = .ok l → InBox a1 a2 b1 b2 l ∧ ∃ l' : List T, l'.Perm l ∧
                ∀ fuel q found, blockLoopO o s (fuel + n) (if c then (a1, a2, b1, b2) :: q else q) found =
                  blockLoopO o s fuel q (l' ++ found)) := by
          intro a1 a2 b1 b2 c1 c2 c3 c hc c4
          by_cases h : c
          · obtain ⟨n, r, d1, d2, d3, d4⟩ := ih a1 a2 b1 b2 c1 c2 c3
            exact ⟨n, r, fun _ => d1, fun h' => absurd h h', d2, fun h' => absurd h h', by simpa [h] using d3, by simpa [h] using d4⟩
          · refine ⟨0, .ok [], fun h' => absurd h' h, fun _ => rfl, by omega, fun _ => rfl, by simp, ?_⟩
            intro l hl
            cases hl
            exact ⟨⟨List.Pairwise.nil, by simp⟩, [], .refl _, fun fuel q found => by simp [h]⟩
        obtain ⟨nR, r, r1, r2, r3, r4, r5, r6⟩ := part (i + k) ahi (j + k) bhi (by omega) (by omega) (by omega)
          (i + k < ahi ∧ j + k < bhi) (fun h => h.1)
        obtain ⟨nL, l, l1, l2, l3, l4, l5, l6⟩ := part alo i blo j (by omega) (by omega) (by omega)
          (alo < i ∧ blo < j) (fun h => h.1)
        have hstep : ∀ fuel q found, blockLoopO o s (fuel + (nL + nR + 1)) ((alo, ahi, blo, bhi) :: q) found =
            blockLoopO o s (fuel + nL + nR) (if i + k < ahi ∧ j + k < bhi then (i + k, ahi, j + k, bhi) ::
              (if alo < i ∧ blo < j then (alo, i, blo, j) :: q else q) else (if alo < i ∧ blo < j then (alo, i, blo, j) :: q else q))
              ((i, j, k) :: found) := by
          intro fuel q found
          have e : fuel + (nL + nR + 1) = (fuel + nL + nR) + 1 := by omega
          have hk' : (k != 0) = true := by simpa using hk
          rw [e]
          simp only [blockLoopO, hf, hk', ite_true, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨nL + nR + 1, _, .some hf hk r1 r2 l1 l2, ?_, ?_, ?_⟩
        · by_cases c1 : i + k < ahi ∧ j + k < bhi
          · by_cases c2 : alo < i ∧ blo < j
            · omega
            · have := l4 c2; omega
          · have := r4 c1
            by_cases c2 : alo < i ∧ blo < j
            · omega
            · have := l4 c2; omega
        · intro e he fuel q found
          rw [hstep]
          cases r with
          | error e' =>
            simp only [around, Except.error.injEq] at he
            subst he
            exact r5 _ rfl _ _ _
          | ok rl =>
            cases l with
            | ok ll => simp [around] at he
            | error e' =>
              simp only [around, Except.error.injEq] at he
              subst he
              obtain ⟨_, l', _, g⟩ := r6 _ rfl
              rw [g]
              exact l5 _ rfl _ _ _
        · intro x hx
          cases r with
          | error e' => simp [around] at hx
          | ok rl =>
            cases l with
            | error e' => simp [around] at hx
            | ok ll =>
              simp only [around, Except.ok.injEq] at hx
              subst hx
              obtain ⟨⟨u1, u2⟩, r', u3, u4⟩ := r6 _ rfl
              obtain ⟨⟨v1, v2⟩, l', v3, v4⟩ := l6 _ rfl
              refine ⟨⟨?_, ?_⟩, l' ++ (r' ++ [(i, j, k)]), ?_, ?_⟩
              · refine List.pairwise_append.mpr ⟨v1, List.pairwise_cons.mpr ⟨fun t ht => ?_, u1⟩, fun t ht t' ht' => ?_⟩
                · have := u2 t ht
                  exact ⟨by simp only [toBox]; omega, by simp only [toBox]; omega⟩
                · have h3 := v2 t ht
                  rcases List.mem_cons.mp ht' with rfl | ht'
                  · exact ⟨by simp only [toBox]; omega, by simp only [toBox]; omega⟩
                  · have := u2 t' ht'
                    exact ⟨by simp only [toBox]; omega, by simp only [toBox]; omega⟩
              · intro t ht
                rcases List.mem_append.mp ht with ht | ht
                · have := v2 t ht; omega
                · rcases List.mem_cons.mp ht with rfl | ht
                  · simp only; omega
                  · have := u2 t ht; omega
              · refine List.Perm.append v3 ?_
                exact (List.perm_append_singleton _ _).trans (List.Perm.cons _ u3)
              · intro fuel q found
                rw [hstep, u4, v4]
                simp

theorem tLe_of_bf {x y : T} (hx : 1 ≤ x.2.2) (h : BfT x y) : tLe x y = true := by
  have := h.1
  simp only [toBox] at this
  simp only [tLe, Bool.or_eq_true, decide_eq_true_eq]
  left; omega

theorem insert_perm (x : T) : ∀ l : List T, (insertT x l).Perm (x :: l) := by
  intro l
  induction l with
  | nil => exact .refl _
  | cons y r ih =>
    simp only [insertT]
    split
    · exact .refl _
    · exact (List.Perm.cons y ih).trans (List.Perm.swap x y r)

theorem sort_perm : ∀ l : List T, (sortT l).Perm l := by
  intro l
  induction l with
  | nil => exact .refl _
  | cons x r ih => exact (insert_perm x _).trans (List.Perm.cons x ih)

/-- The sort puts blocks that are before one another in order, whatever order they were found in. -/
theorem sort_eq {l l' : List T} (h : l'.Perm l) (hp : l.Pairwise BfT) (hk : ∀ t ∈ l, 1 ≤ t.2.2) : sortT l' = l := by
  have hk' : ∀ t ∈ l', 1 ≤ t.2.2 := fun t ht => hk t (h.mem_iff.mp ht)
  have hrel : l'.Pairwise fun u v => Rel (toBox u) (toBox v) := by
    refine h.symm.pairwise (hp.imp fun h => .inl h) ?_
    intro u v huv
    exact huv.symm
  refine List.Perm.eq_of_pairwise ?_ (sort_chain l' hk' hrel) hp ((sort_perm l').trans h)
  intro x y hx hy h1 h2
  have h3 := hk' x ((sort_perm l').mem_iff.mp hx)
  have h4 := hk y hy
  have := h1.1
  have := h2.1
  simp only [toBox] at *
  omega

theorem joined_cons_join (i j k k2 : Nat) (r : List T) : joined ((i, j, k) :: (i + k, j + k, k2) :: r) = joined ((i, j, k + k2) :: r) := by
  simp only [joined]
  cases joined r with
  | nil => simp
  | cons t r' =>
    obtain ⟨i', j', k'⟩ := t
    by_cases hc : i + k + k2 = i' ∧ j + k + k2 = j'
    · have hc' : i + (k + k2) = i' ∧ j + (k + k2) = j' := by omega
      simp [hc, hc', Nat.add_assoc]
    · have hc' : ¬(i + (k + k2) = i' ∧ j + (k + k2) = j') := by omega
      simp [hc, hc']

theorem joined_head (i j k : Nat) : ∀ r : List T, ∃ k' r', joined ((i, j, k) :: r) = (i, j, k') :: r' := by
  intro r
  simp only [joined]
  split
  · split
    · exact ⟨_, _, rfl⟩
    · exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩

theorem collapse_joined : ∀ (l : List T) (i j k : Nat), k ≠ 0 → (∀ t ∈ l, 1 ≤ t.2.2) → collapse (i, j, k) l = joined ((i, j, k) :: l) := by
  intro l
  induction l with
  | nil => intro i j k hk _; simp [collapse, joined, hk]
  | cons t r ih =>
    intro i j k hk ht
    obtain ⟨i2, j2, k2⟩ := t
    have h2 : 1 ≤ k2 := ht (i2, j2, k2) (by simp)
    have hr : ∀ u ∈ r, 1 ≤ u.2.2 := fun u hu => ht u (by simp [hu])
    simp only [collapse, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
    by_cases hc : i + k = i2 ∧ j + k = j2
    · obtain ⟨rfl, rfl⟩ := hc
      rw [ite_eq_left ⟨rfl, rfl⟩, joined_cons_join, ih _ _ _ (by omega) hr]
    · rw [ite_eq_right hc, ite_eq_left hk, ih _ _ _ (by omega) hr]
      obtain ⟨k', r', he⟩ := joined_head i2 j2 k2 r
      conv => rhs; rw [joined, he]
      simp only [hc, ite_false, he]

/-- `Lib/difflib.py:470-487`, from the dummy block it starts with. -/
theorem collapse_start (l : List T) (hk : ∀ t ∈ l, 1 ≤ t.2.2) : collapse (0, 0, 0) l = joined l := by
  cases l with
  | nil => simp [collapse, joined]
  | cons t r =>
    obtain ⟨i, j, k⟩ := t
    have h2 : 1 ≤ k := hk (i, j, k) (by simp)
    have hr : ∀ u ∈ r, 1 ≤ u.2.2 := fun u hu => hk u (by simp [hu])
    simp only [collapse, Bool.and_eq_true, beq_iff_eq, bne_self_eq_false, Bool.false_eq_true, ite_false, Nat.zero_add]
    by_cases hc : 0 = i ∧ 0 = j
    · obtain ⟨rfl, rfl⟩ := hc
      rw [ite_eq_left ⟨rfl, rfl⟩]
      exact collapse_joined r 0 0 k (by omega) hr
    · rw [ite_eq_right hc]
      exact collapse_joined r i j k (by omega) hr

def BlocksBody : Prop := BlocksIs blocksM
theorem blocksBody_proven : BlocksBody := by
  intro α o s hs
  refine ⟨fun l hl => by simp only [blocksM, getBlocksO, hl], fun hn => ?_⟩
  obtain ⟨n, r, h1, h2, h3, h4⟩ := walk_loop o s hs s.a.length 0 s.a.length 0 s.b.length (by omega) (by omega) (by omega)
  have hf : 2 * s.a.length + 2 = (2 * s.a.length + 2 - n) + n := by omega
  refine ⟨r, h1, ?_⟩
  cases r with
  | error e =>
    have := h3 e rfl (2 * s.a.length + 2 - n) [] []
    rw [← hf] at this
    simp only [blocksM, getBlocksO, hn, this]
  | ok l =>
    obtain ⟨⟨p1, p2⟩, l', p3, p4⟩ := h4 l rfl
    have := p4 (2 * s.a.length + 2 - n) [] []
    rw [← hf] at this
    have hpos : 2 * s.a.length + 2 - n = (2 * s.a.length + 1 - n) + 1 := by omega
    have e0 : blockLoopO o s (2 * s.a.length + 1 - n + 1) [] (l' ++ []) = .ok l' := by simp only [blockLoopO, List.append_nil]
    rw [hpos, e0] at this
    have hk : ∀ t ∈ l, 1 ≤ t.2.2 := fun t ht => (p2 t ht).1
    simp only [blocksM, getBlocksO, hn, this, sort_eq p3 p1 hk, collapse_start l hk]

theorem blocks_unique {f : ∀ {α : Type}, Ops α → SMO α → SMO α × Py (List T)} (h : BlocksIs f) (o : Ops α) (s : SMO α)
    (hs : Incr s) : f o s = blocksM o s := by
  cases hb : s.blocks with
  | some l => exact ((h α o s hs).1 l hb).trans ((blocksBody_proven α o s hs).1 l hb).symm
  | none =>
    obtain ⟨w, w1, w2⟩ := (h α o s hs).2 hb
    obtain ⟨w', v1, v2⟩ := (blocksBody_proven α o s hs).2 hb
    have := walk_det w1 v1
    subst this
    cases w with
    | error e => exact w2.trans v2.symm
    | ok l => exact w2.trans v2.symm

end PyLean.TextLibs.Difflib

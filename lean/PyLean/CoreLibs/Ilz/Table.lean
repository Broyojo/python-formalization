import PyLean.CoreLibs.Ilz.Small

/-! What the pending names are after a lazy import of a dotted name has been registered, and after a name has been cleared, in the world of Ilz/Small.lean: the steps of the laws give a table, read here for all names. -/

namespace PyLean.CoreLibs.Ilz.Small
open PyLean.CoreLibs.Flp (T cs)

/-- What stands for the child c in the dict of the pending children of the parent p; `none` when nothing does. The dict of the dicts is dict 0. -/
def pendingOf (s : StD) (p c : Name) : Option Obj := match look (s.out.heap 0) p with
  | some d => look (s.out.heap (num d)) c
  | none => none
/-- interp->imports.lazy_pending_submodules is dict 0, and each parent in it has a dict of its own. -/
structure Ok (s : StD) : Prop where
  exc : s.exc = none
  pending : s.pending = some (.dict 0)
  next : 0 < s.out.next
  dicts : ∀ p d, look (s.out.heap 0) p = some d → ∃ n, d = .dict n ∧ 0 < n ∧ n < s.out.next
  own : ∀ p q n, look (s.out.heap 0) p = some (.dict n) → look (s.out.heap 0) q = some (.dict n) → p = q
/-- In t the first i characters are a parent, and those between i and j its child: a '.' stands at i, another one or the end at j, and none between them. -/
def Seg (t : Name) (stop i j : Nat) : Prop := i < j ∧ j ≤ stop ∧ t[i]? = some 46 ∧ (j = stop ∨ t[j]? = some 46) ∧ ∀ k, i < k → k < j → t[k]? ≠ some 46
def part (t : Name) (i j : Nat) : Name := (t.take j).drop i
/-- What is stored for a child: None when its module is there already, else the source; with None as source what is there stays. -/
def Stored (s : StD) (source : Obj) (p c full : Name) (v : Obj) : Prop :=
  (source = .none → ∀ o, pendingOf s p c = some o → v = o) ∧
  (source ≠ .none ∨ pendingOf s p c = none → ((look s.out.modules full = none ∨ look s.out.modules full = some .none) → v = source) ∧ ∀ m, look s.out.modules full = some m → m ≠ .none → v = .none)

theorem ensure_small {s : StD} (h : Ok s) (p : Name) : ∃ n u, ensure_ D (.dict 0) (.str p) s = (some (.dict n), u) ∧ 0 < n ∧ Ok u ∧ u.out.modules = s.out.modules ∧ look (u.out.heap 0) p = some (.dict n) ∧ ∀ q c, pendingOf u q c = pendingOf s q c := by
  unfold ensure_
  cases hl : look (s.out.heap 0) p with
  | some d =>
    obtain ⟨n, e, n0, n1⟩ := h.dicts p d hl
    subst e
    refine ⟨n, s, ?_, n0, h, rfl, hl, fun _ _ => rfl⟩
    simp only [D, num, key, hl]
  | none =>
    have n0 : 0 ≠ s.out.next := Nat.ne_of_lt h.next
    let u : StD := { s with out := { s.out with next := s.out.next + 1, heap := fun n => if n = 0 then put (if n = s.out.next then [] else s.out.heap n) p (.dict s.out.next) else if n = s.out.next then [] else s.out.heap n } }
    have e : ensure_ D (.dict 0) (.str p) s = (some (.dict s.out.next), u) := by
      unfold ensure_
      simp only [D, num, key, hl]
      exact if_neg (Int.lt_irrefl 0)
    unfold ensure_ at e
    refine ⟨s.out.next, u, e, h.next, ?_, rfl, ?_, ?_⟩
    all_goals dsimp only [u]
    · refine ⟨h.exc, h.pending, Nat.succ_pos _, fun q d e => ?_, fun q r n e1 e2 => ?_⟩
      · simp only [if_true, if_neg n0, look_put] at e
        by_cases c : q = p
        · rw [if_pos c] at e; cases e
          exact ⟨_, rfl, h.next, Nat.lt_succ_self _⟩
        · rw [if_neg c] at e
          obtain ⟨n, a, b, x⟩ := h.dicts q d e
          exact ⟨n, a, b, Nat.lt_succ_of_lt x⟩
      · simp only [if_true, if_neg n0, look_put] at e1 e2
        by_cases c : q = p
        · by_cases c2 : r = p
          · rw [c, c2]
          · rw [if_pos c] at e1; rw [if_neg c2] at e2; cases e1
            obtain ⟨n, a, b, x⟩ := h.dicts r _ e2
            cases a; exact absurd x (Nat.lt_irrefl _)
        · by_cases c2 : r = p
          · rw [if_neg c] at e1; rw [if_pos c2] at e2; cases e2
            obtain ⟨n, a, b, x⟩ := h.dicts q _ e1
            cases a; exact absurd x (Nat.lt_irrefl _)
          · rw [if_neg c] at e1; rw [if_neg c2] at e2; exact h.own q r n e1 e2
    · simp only [if_true, if_neg n0, look_put]
    · intro q c
      unfold pendingOf
      simp only [if_true, if_neg n0, look_put]
      by_cases e : q = p
      · subst e
        rw [if_pos rfl, hl]
        simp only [num, if_neg n0.symm, if_true]
        rfl
      · rw [if_neg e]
        cases hq : look (s.out.heap 0) q with
        | none => rfl
        | some d =>
          obtain ⟨n, a, b, x⟩ := h.dicts q d hq
          subst a
          simp [num, Nat.ne_of_gt b, Nat.ne_of_lt x]
/-- A store into the dict of one parent is seen there alone. -/
theorem stored_small {u : StD} (h : Ok u) {n : Nat} {p : Name} (hp : look (u.out.heap 0) p = some (.dict n)) (n0 : 0 < n) (f : Dict → Dict) :
    let w : StD := { u with out := { u.out with heap := fun m => if m = n then f (u.out.heap m) else u.out.heap m } }
    Ok w ∧ ∀ q c, pendingOf w q c = if q = p then look (f (u.out.heap n)) c else pendingOf u q c := by
  have z : 0 ≠ n := Nat.ne_of_lt n0
  refine ⟨⟨h.exc, h.pending, h.next, fun q d e => ?_, fun q r m e1 e2 => ?_⟩, fun q c => ?_⟩
  · dsimp only at e; rw [if_neg z] at e; exact h.dicts q d e
  · dsimp only at e1 e2; rw [if_neg z] at e1 e2; exact h.own q r m e1 e2
  · unfold pendingOf
    dsimp only
    rw [if_neg z]
    by_cases e : q = p
    · rw [if_pos e, e, hp]
      simp only [num, if_true]
    · rw [if_neg e]
      cases hq : look (u.out.heap 0) q with
      | none => rfl
      | some d =>
        obtain ⟨m, a, b, x⟩ := h.dicts q d hq
        subst a
        have : m ≠ n := fun y => e (h.own q p n (by rw [hq, y]) hp)
        simp [num, this]
/-- u with v for the name k in dict n -/
def store (u : StD) (n : Nat) (k : Name) (v : Obj) : StD := { u with out := { u.out with heap := fun m => if m = n then put (u.out.heap m) k v else u.out.heap m } }
theorem setDefault_new {u : StD} {n : Nat} {k : Name} {v : Obj} (h : look (u.out.heap n) k = none) : D.num (.setDefault (.dict n) (.str k) v) u = (0, store u n k v) := if_pos h
theorem setDefault_old {u : StD} {n : Nat} {k : Name} {v : Obj} (h : ¬look (u.out.heap n) k = none) : D.num (.setDefault (.dict n) (.str k) v) u = (1, u) := if_neg h
theorem setItem_eq {u : StD} {n : Nat} {k : Name} {v : Obj} : D.num (.setItem (.dict n) (.str k) v) u = (0, store u n k v) := rfl
theorem level_small {s : StD} (h : Ok s) (t : Name) (source : Obj) (dot stop : Nat) : ∃ u, (0 ≤ (level_ D (.dict 0) (.str t) source dot stop s).1 ∧ (level_ D (.dict 0) (.str t) source dot stop s).2 = u) ∧ Ok u ∧ u.out.modules = s.out.modules ∧
    (∃ v, pendingOf u (part t 0 dot) (part t (dot + 1) stop) = some v ∧ Stored s source (part t 0 dot) (part t (dot + 1) stop) (part t 0 stop) v) ∧
    ∀ p c, ¬(p = part t 0 dot ∧ c = part t (dot + 1) stop) → pendingOf u p c = pendingOf s p c := by
  obtain ⟨n, u, e, n0, hu, hm, hp, hs⟩ := ensure_small h (part t 0 dot)
  have e : ensure_ D (.dict 0) (.str ((List.take dot t).drop 0)) s = (some (.dict n), u) := e
  have hc : D.call (.lookup (.str (part t 0 stop))) u = (look s.out.modules (part t 0 stop), u) := by show (look u.out.modules _, u) = _; rw [hm]; rfl
  have hpo : ∀ c, pendingOf s (part t 0 dot) c = look (u.out.heap n) c := fun c => by rw [← hs]; unfold pendingOf; rw [hp]; rfl
  unfold level_
  simp only [show ∀ a b, D.sub (.str t) a b s.out = .ok (.str (part t a b)) from fun _ _ => rfl, show ∀ a b, D.sub (.str t) a b u.out = .ok (.str (part t a b)) from fun _ _ => rfl]
  rw [show ensure_ D (.dict 0) (.str (part t 0 dot)) s = (some (.dict n), u) from e]
  simp only [show ∀ a b, D.sub (.str t) a b u.out = .ok (.str (part t a b)) from fun _ _ => rfl, hc, hu.exc, ne_eq, not_true_eq_false, if_false]
  generalize hv : (if ¬look s.out.modules (part t 0 stop) = none ∧ ¬look s.out.modules (part t 0 stop) = some D.nothing then D.nothing else source) = v
  have hv2 : ((look s.out.modules (part t 0 stop) = none ∨ look s.out.modules (part t 0 stop) = some .none) → v = source) ∧ ∀ m, look s.out.modules (part t 0 stop) = some m → m ≠ .none → v = .none := by
    rw [← hv]
    have : D.nothing = Obj.none := rfl
    rw [this]
    refine ⟨fun q => ?_, fun m q w => ?_⟩
    · rcases q with q | q <;> simp [q]
    · simp [q, w]
  obtain ⟨o1, o2⟩ := stored_small hu hp n0 (fun l => put l (part t (dot + 1) stop) v)
  have o1 : Ok (store u n (part t (dot + 1) stop) v) := o1
  have o2 : ∀ q c, pendingOf (store u n (part t (dot + 1) stop) v) q c = if q = part t 0 dot then look (put (u.out.heap n) (part t (dot + 1) stop) v) c else pendingOf u q c := o2
  have a3 : pendingOf (store u n (part t (dot + 1) stop) v) (part t 0 dot) (part t (dot + 1) stop) = some v := by rw [o2, if_pos rfl, look_put, if_pos rfl]
  have a5 : ∀ p c, ¬(p = part t 0 dot ∧ c = part t (dot + 1) stop) → pendingOf (store u n (part t (dot + 1) stop) v) p c = pendingOf s p c := fun p c q => by
    rw [o2]
    by_cases y : p = part t 0 dot
    · rw [if_pos y, look_put, if_neg fun z => q ⟨y, z⟩, y, hpo]
    · rw [if_neg y, hs]
  by_cases c : source = D.nothing
  · rw [if_pos c]
    have c : source = .none := c
    by_cases k : look (u.out.heap n) (part t (dot + 1) stop) = none
    · rw [setDefault_new k]
      exact ⟨_, ⟨Int.le_refl _, rfl⟩, o1, hm, ⟨v, a3, by
        unfold Stored
        exact ⟨fun _ o q => (by rw [hpo, k] at q; cases q), fun _ => hv2⟩⟩, a5⟩
    · rw [setDefault_old k]
      obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.1 k
      refine ⟨u, ⟨(by decide : (0 : Int) ≤ 1), rfl⟩, hu, hm, ⟨o, by rw [hs, hpo, ho], fun _ o' q => ?_, fun q => ?_⟩, fun p c _ => hs p c⟩
      · rw [hpo, ho] at q; exact Option.some.inj q
      · rcases q with q | q
        · exact absurd c q
        · rw [hpo, ho] at q; cases q
  · rw [if_neg c, setItem_eq]
    exact ⟨_, ⟨Int.le_refl _, rfl⟩, o1, hm, ⟨v, a3, fun q => absurd q c, fun _ => hv2⟩, a5⟩
theorem part_ne {t : Name} {i j : Nat} (h : i < j) (k : j ≤ t.length) : part t 0 i ≠ part t 0 j := fun e => by
  have := congrArg List.length e
  simp only [part, List.drop_zero, List.length_take] at this
  omega
theorem walk_small (t : Name) (source : Obj) : ∀ (n stop : Nat) (s : StD), stop < n → stop ≤ t.length → Ok s → ∃ u, walk_ D (.dict 0) (.str t) source n stop s = (0, u) ∧ Ok u ∧ u.out.modules = s.out.modules ∧
    (∀ i j, Seg t stop i j → ∃ v, pendingOf u (part t 0 i) (part t (i + 1) j) = some v ∧ Stored s source (part t 0 i) (part t (i + 1) j) (part t 0 j) v) ∧
    ∀ p c, (∀ i j, Seg t stop i j → ¬(p = part t 0 i ∧ c = part t (i + 1) j)) → pendingOf u p c = pendingOf s p c
  | 0, _, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, stop, s, h, hl, ok => by
    unfold walk_
    simp only [show D.findFails (.str t) stop s.out = none from rfl, show D.text (.str t) = t from rfl]
    cases hd : lastDot t stop with
    | none =>
      have no := lastDot_none hd
      refine ⟨s, rfl, ok, rfl, fun i j q => absurd q.2.2.1 (no i (by have := q.1; have := q.2.1; omega)), fun _ _ _ => rfl⟩
    | some dot =>
      obtain ⟨d1, d2, d3⟩ := lastDot_some hd
      obtain ⟨u, ⟨e1, e2⟩, ok2, m2, ⟨v, v1, v2⟩, f2⟩ := level_small ok t source dot stop
      dsimp only
      rw [if_neg (Int.not_lt.2 e1), e2]
      obtain ⟨w, x1, x2, x3, x4, x5⟩ := walk_small t source n dot u (by omega) (by omega) ok2
      have seg : ∀ i j, Seg t stop i j → (i = dot ∧ j = stop) ∨ Seg t dot i j := by
        rintro i j ⟨a, b, c, d, e⟩
        rcases d with d | d
        · left
          refine ⟨?_, d⟩
          rcases Nat.lt_trichotomy i dot with z | z | z
          · exact absurd d2 (e dot z (by omega))
          · exact z
          · exact absurd c (d3 i z (by omega))
        · by_cases z : j = stop
          · left
            refine ⟨?_, z⟩
            rcases Nat.lt_trichotomy i dot with y | y | y
            · exact absurd d2 (e dot y (by omega))
            · exact y
            · exact absurd c (d3 i y (by omega))
          · right
            have : j ≤ dot := by
              rcases Nat.lt_or_ge dot j with y | y
              · exact absurd d (d3 j y (by omega))
              · exact y
            exact ⟨a, this, c, .inr d, e⟩
      have back : ∀ i j, Seg t dot i j → Seg t stop i j := fun i j ⟨a, b, c, d, e⟩ => ⟨a, by omega, c, .inr (by rcases d with d | d; rw [d]; exact d2; exact d), e⟩
      have first : Seg t stop dot stop := ⟨d1, Nat.le_refl _, d2, .inl rfl, d3⟩
      refine ⟨w, x1, x2, x3.trans m2, fun i j q => ?_, fun p c q => ?_⟩
      · rcases seg i j q with ⟨a, b⟩ | a
        · subst a; subst b
          refine ⟨v, ?_, v2⟩
          rw [x5 _ _ fun i' j' q' z => part_ne (Nat.lt_of_lt_of_le q'.1 q'.2.1) (by omega) z.1.symm]
          exact v1
        · obtain ⟨y, y1, y2⟩ := x4 i j a
          refine ⟨y, y1, ?_⟩
          have g : pendingOf u (part t 0 i) (part t (i + 1) j) = pendingOf s (part t 0 i) (part t (i + 1) j) := f2 _ _ fun z => part_ne (Nat.lt_of_lt_of_le a.1 a.2.1) (by omega) z.1
          unfold Stored at y2 ⊢
          rw [g, m2] at y2
          exact y2
      · rw [x5 p c fun i j z => q i j (back i j z)]
        exact f2 p c (q dot stop first)

/-- After register_lazy_on_parent(t, source): it works; for each '.' of t the child behind it is pending for the name in front of it; nothing else is changed. -/
def Registers (register : Obj → Obj → StD → Int × StD) : Prop := ∀ (t : Name) (source : Obj) (s : StD), Ok s → let r := register (.str t) source s
  r.1 = 0 ∧ Ok r.2 ∧ r.2.out.modules = s.out.modules ∧
  (∀ i j, Seg t t.length i j → ∃ v, pendingOf r.2 (part t 0 i) (part t (i + 1) j) = some v ∧ Stored s source (part t 0 i) (part t (i + 1) j) (part t 0 j) v) ∧
  ∀ p c, (∀ i j, Seg t t.length i j → ¬(p = part t 0 i ∧ c = part t (i + 1) j)) → pendingOf r.2 p c = pendingOf s p c
theorem registers : Registers (register_ D) := by
  intro t source s h
  obtain ⟨u, e, r⟩ := walk_small t source (t.length + 1) t.length s (Nat.lt_succ_self _) (Nat.le_refl _) h
  have e : register_ D (.str t) source s = (0, u) := by unfold register_; rw [h.pending]; exact e
  rw [e]
  exact ⟨rfl, r⟩
end PyLean.CoreLibs.Ilz.Small

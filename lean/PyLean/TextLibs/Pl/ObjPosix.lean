import PyLean.TextLibs.Pl.ObjWalk

/-! What the texts of a path say about its parts, and what `relative_to` finds, on POSIX -/

namespace PyLean.TextLibs.Pl.Text

open PyLean

/-- `p / t` for a text: `t` itself, if it begins with a slash, else the names of both -/
def over (p : Parts) (t : T) : Parts := if t.head? = some 47 then parse false t else (p.1, p.2.1, p.2.2 ++ names 47 t)
theorem names_nil (sep : Nat) : names sep [] = [] := by unfold names cut; rfl
theorem names_sep (sep : Nat) (z : T) : names sep (sep :: z) = names sep z := by have := names_append (sep := sep) [] z; simpa [names_nil] using this
theorem parse_root3 (z : T) : parse false (47 :: 47 :: 47 :: z) = ([], [47], names 47 z) := by
  have e : Path.splitrootP (47 :: 47 :: 47 :: z) = ([], [47], 47 :: 47 :: z) := rfl
  unfold parse; rw [ite_eq_right (by simp)]
  simp only [splitroot, Bool.false_eq_true, ite_false, sepOf, e]
  rw [names_sep, names_sep]; rfl
theorem rel_nil : Rel [] := by intro c t h; cases h
theorem rel_cons {c : Nat} {z : T} (h : c ≠ 47) : Rel (c :: z) := by intro c' t e; cases e; exact h
theorem rel_of {t : T} (h : ¬t.head? = some 47) : Rel t := by intro c z e; subst e; simpa using h
/-- A text is a root and the rest, or it has three slashes at least. -/
theorem root_rest (a : T) : (∃ r y, a = r ++ y ∧ (r = [] ∨ r = [47] ∨ r = [47, 47]) ∧ Rel y) ∨ ∃ z, a = 47 :: 47 :: 47 :: z := by
  by_cases h1 : a.head? = some 47
  · cases a with
    | nil => cases h1
    | cons c a =>
      obtain rfl : c = 47 := by simpa using h1
      by_cases h2 : a.head? = some 47
      · cases a with
        | nil => cases h2
        | cons c a =>
          obtain rfl : c = 47 := by simpa using h2
          by_cases h3 : a.head? = some 47
          · cases a with
            | nil => cases h3
            | cons c a => obtain rfl : c = 47 := by simpa using h3
                          exact .inr ⟨a, rfl⟩
          · exact .inl ⟨[47, 47], a, rfl, .inr (.inr rfl), rel_of h3⟩
      · exact .inl ⟨[47], a, rfl, .inr (.inl rfl), rel_of h2⟩
  · exact .inl ⟨[], a, rfl, .inl rfl, rel_of h1⟩
theorem joinTwo_root {r y t : T} (hy : y ≠ []) (h : ¬t.head? = some 47) : joinTwo (r ++ y) t = r ++ joinTwo y t := by
  unfold joinTwo; rw [ite_eq_right h, ite_eq_right h, last_append _ hy]
  have : (r ++ y).isEmpty = y.isEmpty := by rw [Bool.eq_iff_iff]; simp [hy]
  rw [this]; split <;> simp
theorem joinTwo_ne {y t : T} (hy : y ≠ []) (h : ¬t.head? = some 47) : ∃ u, joinTwo y t = y ++ u := by unfold joinTwo; rw [ite_eq_right h]; split <;> exact ⟨_, rfl⟩
/-- `posixpath.join(a, t)` is read as the path `a` with `t` put after it. -/
theorem parse_join (a t : T) : parse false (joinTwo a t) = over (parse false a) t := by
  unfold over
  by_cases h : t.head? = some 47
  · rw [ite_eq_left h]; unfold joinTwo; rw [ite_eq_left h]
  · rw [ite_eq_right h]
    by_cases ha : a = []
    · subst ha
      have : joinTwo [] t = t := by unfold joinTwo; rw [ite_eq_right h]; rfl
      rw [this]
      by_cases ht : t = []
      · subst ht; rw [names_nil]; rfl
      · exact parse_root (r := []) (.inl rfl) (rel_of h) ht
    · rcases root_rest a with ⟨r, y, rfl, hr, hy⟩ | ⟨z, rfl⟩
      · rw [parse_root hr hy ha]
        by_cases y0 : y = []
        · subst y0; rw [List.append_nil] at ha ⊢
          have : joinTwo r t = r ++ t := by
            unfold joinTwo; rw [ite_eq_right h, ite_eq_left]; rcases hr with rfl | rfl | rfl
            · exact absurd rfl ha
            · rfl
            · rfl
          rw [this, names_nil, parse_root hr (rel_of h) (by simp [ha])]; rfl
        · rw [joinTwo_root y0 h]
          have hh : Rel (joinTwo y t) := by
            obtain ⟨u, e⟩ := joinTwo_ne y0 h; rw [e]; intro c z e'
            cases y with
            | nil => exact absurd rfl y0
            | cons a y => cases e'; exact hy _ _ rfl
          have ne : joinTwo y t ≠ [] := by obtain ⟨u, e⟩ := joinTwo_ne y0 h; rw [e]; simp [y0]
          rw [parse_root hr hh (by simp [ne])]
          rcases names_glue (b := t) y0 with e | e
          · rw [e]
          · exact absurd e h
      · have e1 : (47 :: 47 :: 47 :: z : T) = [47, 47] ++ (47 :: z) := rfl
        rw [parse_root3, e1, joinTwo_root (by simp) h]
        obtain ⟨u, e⟩ := joinTwo_ne (y := 47 :: z) (by simp) h
        have g : names 47 (joinTwo (47 :: z) t) = names 47 (47 :: z) ++ names 47 t := by
          rcases names_glue (y := 47 :: z) (b := t) (by simp) with e | e
          · exact e
          · exact absurd e h
        rw [e] at g ⊢
        show parse false (47 :: 47 :: 47 :: (z ++ u)) = _
        rw [parse_root3]; rw [List.cons_append, names_sep, names_sep] at g; rw [g]

/-! ### The longest common start -/

/-- How many names two lists have in common at their start -/
def common : List T → List T → Nat
  | a :: l, b :: r => if a = b then common l r + 1 else 0
  | _, _ => 0
theorem common_spec : ∀ a b : List T, a.take (common a b) = b.take (common a b) ∧ common a b ≤ a.length ∧ common a b ≤ b.length ∧ ∀ k, k ≤ b.length → (b.take k <+: a ↔ k ≤ common a b)
  | [], b => by
    refine ⟨rfl, Nat.le_refl _, Nat.zero_le _, fun k h => ?_⟩
    unfold common; rw [List.prefix_nil, Nat.le_zero]
    constructor
    · intro e; rw [List.take_eq_nil_iff] at e; rcases e with e | rfl
      · exact e
      · simpa using h
    · rintro rfl; rfl
  | a :: l, [] => by
    refine ⟨rfl, Nat.zero_le _, Nat.zero_le _, fun k h => ?_⟩
    simp at h; subst h; simp
  | a :: l, b :: r => by
    have ⟨i1, i2, i3, i4⟩ := common_spec l r
    unfold common; by_cases e : a = b
    · subst e; rw [ite_eq_left rfl]
      refine ⟨by simp [i1], by simp [i2], by simp [i3], fun k h => ?_⟩
      cases k with
      | zero => simp
      | succ k => simp only [List.take_succ_cons, List.cons_prefix_cons, true_and]; rw [i4 k (by simpa using h)]; omega
    · rw [ite_eq_right e]
      refine ⟨rfl, Nat.zero_le _, Nat.zero_le _, fun k h => ?_⟩
      cases k with
      | zero => simp
      | succ k => simp only [List.take_succ_cons, List.cons_prefix_cons]; constructor
                  · rintro ⟨rfl, _⟩; exact absurd rfl e
                  · intro h; omega

/-! ### What the loop of `relative_to` finds -/

open PyLean.TextLibs.Pl.Obj (Env under eqP walk relTo dd norm)

theorem eqP_px (E : Env) {p q : Parts} (hp : Px p) (hq : Px q) : eqP E false p false q = true ↔ p = q := by
  have e : eqP E false p false q = (show_ false p == show_ false q) := by unfold eqP norm; simp
  rw [e, beq_iff_eq]; exact ⟨show_inj hp hq, fun h => by rw [h]⟩
/-- A path is the path or one of its parents just if it has the same root and the first names. -/
theorem under_px (E : Env) {p q : Parts} (hp : Px p) (hq : Px q) : under E false p q = true ↔ p.2.1 = q.2.1 ∧ q.2.2 <+: p.2.2 := by
  unfold under; rw [Bool.or_eq_true, eqP_px E hq hp, List.any_eq_true]
  constructor
  · rintro (h | ⟨x, hx, h⟩)
    · subst h; exact ⟨rfl, List.prefix_refl _⟩
    · obtain ⟨n, hn, rfl⟩ := mem_parents.1 hx
      rw [eqP_px E (px_take hp n) hq] at h; subst h; exact ⟨rfl, List.take_prefix _ _⟩
  · rintro ⟨h1, h2⟩
    have e := List.prefix_iff_eq_take.1 h2
    have eq : q = (p.1, p.2.1, p.2.2.take q.2.2.length) := by
      obtain ⟨a, b, c⟩ := q; obtain ⟨a', b', c'⟩ := p
      have h3 : a = a' := by rw [show a = [] from hq.1, show a' = [] from hp.1]
      subst h3; dsimp only at h1 e ⊢; subst h1; rw [← e]
    by_cases l : q.2.2.length < p.2.2.length
    · exact .inr ⟨q, mem_parents.2 ⟨_, l, eq⟩, (eqP_px E hq hq).2 rfl⟩
    · left; rw [List.take_of_length_le (by omega)] at eq; exact eq
/-- The candidate `k` -/
def cand (q : Parts) (k : Nat) : Parts := (q.1, q.2.1, q.2.2.take (q.2.2.length - k))
theorem cands (q : Parts) : q :: parentsOf q = (List.range' 0 (q.2.2.length + 1)).map (cand q) := by
  rw [List.range'_succ, List.map_cons]
  have : cand q 0 = q := by unfold cand; simp
  rw [this]; congr 1
  unfold parentsOf; rw [List.range'_eq_map_range (s := 0 + 1), List.map_map]; apply List.map_congr_left; intro k _; unfold cand; simp [Nat.sub_sub, Nat.add_comm]
theorem name_cand (q : Parts) {k : Nat} (h : k < q.2.2.length) : nameOf (cand q k) = q.2.2[q.2.2.length - k - 1]'(by omega) := by
  unfold nameOf cand; rw [List.getLast?_eq_getElem?, List.length_take]
  rw [List.getElem?_take]; have : min (q.2.2.length - k) q.2.2.length - 1 = q.2.2.length - k - 1 := by omega
  rw [this, ite_eq_left (by omega), List.getElem?_eq_getElem (by omega)]; rfl
theorem under_cand (E : Env) {p q : Parts} (hp : Px p) (hq : Px q) {k : Nat} : under E false p (cand q k) = true ↔ p.2.1 = q.2.1 ∧ q.2.2.length - k ≤ common p.2.2 q.2.2 := by
  unfold cand; refine (under_px E hp (px_take hq _)).trans ?_; exact and_congr Iff.rfl ((common_spec p.2.2 q.2.2).2.2.2 _ (by omega))
/-- The loop from the candidate `m` on, where the roots are the same: with `up` it passes the names of `q` from the end to those in common, each of them no '..'. -/
theorem walk_same (E : Env) {p q : Parts} (hp : Px p) (hq : Px q) (hr : p.2.1 = q.2.1) (up : Bool) : ∀ j m, m + j = q.2.2.length + 1 → m ≤ q.2.2.length - common p.2.2 q.2.2 →
    (∃ r, walk E false up p q ((List.range' m j).map (cand q)) m = .ok r) = (if up = true then dd ∉ (q.2.2.take (q.2.2.length - m)).drop (common p.2.2 q.2.2) else m = q.2.2.length - common p.2.2 q.2.2) ∧
    ∀ r, walk E false up p q ((List.range' m j).map (cand q)) m = .ok r → r = (cand q (q.2.2.length - common p.2.2 q.2.2), q.2.2.length - common p.2.2 q.2.2) := by
  intro j; induction j with
  | zero => intro m h1 h2; omega
  | succ j ih =>
    intro m h1 h2
    have cl := (common_spec p.2.2 q.2.2).2.2.1
    rw [List.range'_succ, List.map_cons]; unfold walk
    by_cases e : m = q.2.2.length - common p.2.2 q.2.2
    · rw [ite_eq_left ((under_cand E hp hq).2 ⟨hr, by omega⟩)]
      refine ⟨?_, fun r h => by cases h; rw [← e]⟩
      have : (q.2.2.take (q.2.2.length - m)).drop (common p.2.2 q.2.2) = [] := by rw [List.drop_eq_nil_iff, List.length_take]; omega
      rw [this]; simp [e]
    · rw [ite_eq_right (fun h => by have := ((under_cand E hp hq).1 h).2; omega)]
      cases up with
      | false => rw [ite_eq_left rfl]; exact ⟨by simp [e], fun r h => by cases h⟩
      | true =>
        rw [ite_eq_right (by decide), name_cand q (by omega)]
        have split : (q.2.2.take (q.2.2.length - m)).drop (common p.2.2 q.2.2) = (q.2.2.take (q.2.2.length - (m + 1))).drop (common p.2.2 q.2.2) ++ [q.2.2[q.2.2.length - m - 1]'(by omega)] := by
          have : q.2.2.length - m = (q.2.2.length - (m + 1)) + 1 := by omega
          rw [show List.take (q.2.2.length - m) q.2.2 = List.take (q.2.2.length - (m + 1) + 1) q.2.2 by rw [this], List.take_succ_eq_append_getElem (by omega), List.drop_append_of_le_length (by rw [List.length_take]; omega)]
          congr 2
        have ⟨i1, i2⟩ := ih (m + 1) (by omega) (by omega)
        rw [ite_eq_left rfl] at i1 ⊢; rw [split]
        by_cases d : q.2.2[q.2.2.length - m - 1]'(by omega) = dd
        · rw [ite_eq_left (by rw [d]; decide)]
          exact ⟨by simp [d], fun r h => by cases h⟩
        · rw [ite_eq_right (by simpa using d)]
          refine ⟨i1.trans ?_, i2⟩
          simp [List.mem_append, Ne.symm d]
/-- Where the roots differ, the loop finds nothing. -/
theorem walk_other (E : Env) {p q : Parts} (hp : Px p) (hq : Px q) (hr : ¬p.2.1 = q.2.1) (up : Bool) : ∀ j m, ¬∃ r, walk E false up p q ((List.range' m j).map (cand q)) m = .ok r := by
  intro j; induction j with
  | zero => rintro m ⟨r, h⟩; cases h
  | succ j ih =>
    rintro m ⟨r, h⟩
    rw [List.range'_succ, List.map_cons] at h; unfold walk at h
    rw [ite_eq_right (fun h => hr ((under_cand E hp hq).1 h).1)] at h
    split at h
    · cases h
    · split at h
      · cases h
      · exact ih _ ⟨r, h⟩
/-- What `relative_to` gives for two POSIX paths -/
theorem relTo_px (E : Env) {p q : Parts} (hp : Px p) (hq : Px q) (up : Bool) :
    ((∃ r, relTo E false up p q = .ok r) ↔ p.2.1 = q.2.1 ∧ if up = true then dd ∉ q.2.2.drop (common p.2.2 q.2.2) else q.2.2 <+: p.2.2) ∧
    ∀ r, relTo E false up p q = .ok r → r = ([], [], List.replicate (q.2.2.length - common p.2.2 q.2.2) dd ++ p.2.2.drop (common p.2.2 q.2.2)) := by
  have cl := (common_spec p.2.2 q.2.2).2.2
  have e : (∃ r, relTo E false up p q = .ok r) ↔ ∃ r, walk E false up p q (q :: parentsOf q) 0 = .ok r := by
    unfold relTo; cases walk E false up p q (q :: parentsOf q) 0 with
    | ok c => exact Iff.intro (fun _ => ⟨c, rfl⟩) (fun _ => ⟨([], [], List.replicate c.2 dd ++ p.2.2.drop c.1.2.2.length), rfl⟩)
    | error t => exact Iff.intro (fun ⟨_, h⟩ => nomatch h) (fun ⟨_, h⟩ => nomatch h)
  rw [e, cands]
  by_cases hr : p.2.1 = q.2.1
  · have ⟨w1, w2⟩ := walk_same E hp hq hr up (q.2.2.length + 1) 0 (by omega) (by omega)
    refine ⟨by
      rw [w1]; cases up with
      | true => simp [hr]
      | false =>
        have := cl.2 q.2.2.length (Nat.le_refl _); rw [List.take_length] at this
        simp only [Bool.false_eq_true, ite_false, hr, true_and]; rw [this]; omega, fun r h => ?_⟩
    unfold relTo at h; rw [cands] at h
    cases k : walk E false up p q ((List.range' 0 (q.2.2.length + 1)).map (cand q)) 0 with
    | error t => rw [k] at h; cases h
    | ok c =>
      rw [k] at h; have := w2 c k; subst this; cases h
      have : (cand q (q.2.2.length - common p.2.2 q.2.2)).2.2.length = common p.2.2 q.2.2 := by unfold cand; simp only [List.length_take]; omega
      rw [this]
  · have := walk_other E hp hq hr up (q.2.2.length + 1) 0
    refine ⟨⟨fun h => absurd h this, fun h => absurd h.1 hr⟩, fun r h => ?_⟩
    exact absurd (cands q ▸ e.1 ⟨r, h⟩) this

/-! ### Names with '..' after others -/

/-- A name put after others, the last first: '..' takes the last one away, if that is none itself. -/
def put : List T → T → List T
  | x :: r, n => if n = dd then if x = dd then n :: x :: r else r else n :: x :: r
  | [], n => [n]
/-- The names without each name that a '..' follows, the last first -/
def tidy (l : List T) : List T := l.foldl put []
theorem put_plain : ∀ (d st : List T), dd ∉ d → d.foldl put st = d.reverse ++ st
  | [], _, _ => rfl
  | n :: d, st, h => by
    have h1 : ¬n = dd := fun e => h (e ▸ .head _)
    have : put st n = n :: st := by cases st with
      | nil => rfl
      | cons x r => unfold put; dsimp only; rw [ite_eq_right h1]
    rw [List.foldl_cons, this, put_plain d _ fun m => h (.tail _ m)]; simp
theorem put_up : ∀ (d st : List T), dd ∉ d → (List.replicate d.length dd).foldl put (d ++ st) = st
  | [], _, _ => rfl
  | n :: d, st, h => by
    have h1 : ¬n = dd := fun e => h (e ▸ .head _)
    rw [List.length_cons, List.replicate_succ, List.foldl_cons, List.cons_append]
    have : put (n :: (d ++ st)) dd = d ++ st := by unfold put; dsimp only; rw [ite_eq_left rfl, ite_eq_right h1]
    rw [this]; exact put_up d st fun m => h (.tail _ m)
/-- The names of `q`, then those of `p.relative_to(q, walk_up=True)`, are those of `p`, but for names that a '..' takes away. -/
theorem tidy_walk (p q : List T) (h : dd ∉ q.drop (common p q)) : tidy (q ++ (List.replicate (q.length - common p q) dd ++ p.drop (common p q))) = tidy p := by
  have c := (common_spec p q).1
  have e : q = p.take (common p q) ++ q.drop (common p q) := by rw [c, List.take_append_drop]
  have l : q.length - common p q = (q.drop (common p q)).reverse.length := by simp
  unfold tidy; rw [l]
  conv => lhs; arg 3; arg 1; rw [e]
  rw [List.foldl_append, List.foldl_append, List.foldl_append, put_plain _ _ h, put_up _ _ (by simpa using h), ← List.foldl_append, List.take_append_drop]
end PyLean.TextLibs.Pl.Text

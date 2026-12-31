import PyLean.CoreLibs.Lct.Steps

/-! Lct: the loops over the entries -/

namespace PyLean.CoreLibs.Lct

theorem at_start (first n : Int) (d : Table) (c : List Nat × Ent) : (at_ first n (d ++ [c])).start = width d := by rw [at_append]
theorem table_short (t : Table) (g : Good t) : t.length ≤ (bytes t).length := by
  induction t with
  | nil => simp
  | cons c t ih =>
    have := ih (fun x h => g x (by simp [h])); have := (entry_pos (g c (by simp))).2
    rw [bytes_cons]; simp only [List.length_cons, List.length_append]; omega
theorem next_at {m : Mem} {fuel : Nat} {first : Int} {done rest : Table} (L : Laid m fuel first (done ++ rest)) : (rest = [] → next_ m fuel (at_ first (size (done ++ rest)) done) = (false, at_ first (size (done ++ rest)) done)) ∧
    ∀ c more, rest = c :: more → next_ m fuel (at_ first (size (done ++ rest)) done) = (true, at_ first (size (done ++ rest)) (done ++ [c])) := by
  constructor
  · rintro rfl; simp [next_, atEnd_, at_]
  · rintro c more rfl
    obtain ⟨he, _, _, hs, _⟩ := laid_at L
    have := (entry_pos he).2; have := size_nonneg more
    have ne : ¬atEnd_ (at_ first (size (done ++ c :: more)) done) = true := by
      show ¬decide (size done ≥ size (done ++ c :: more)) = true
      rw [decide_eq_true_eq]; omega
    unfold next_; rw [if_neg ne, advance_at L]
theorem previous_at {m : Mem} {fuel : Nat} {first : Int} {done rest : Table} (L : Laid m fuel first (done ++ rest)) : (done.length ≤ 1 → previous_ m fuel (at_ first (size (done ++ rest)) done) = (false, at_ first (size (done ++ rest)) done)) ∧
    ∀ before c, before ≠ [] → done = before ++ [c] → previous_ m fuel (at_ first (size (done ++ rest)) done) = (true, at_ first (size (done ++ rest)) before) := by
  constructor
  · intro h
    have : (at_ first (size (done ++ rest)) done).start ≤ 0 := by
      match done, h with
      | [], _ => simp [at_]
      | [c], _ => simp [at_, width]
    unfold previous_; rw [if_pos this]
  · rintro before c nz rfl
    have L' : Laid m fuel first (before ++ c :: rest) := by simpa using L
    have w : 0 < width before := by
      obtain ⟨ds, d, rfl⟩ : ∃ ds d, before = ds ++ [d] := ⟨before.dropLast, before.getLast nz, (List.dropLast_concat_getLast nz).symm⟩
      rw [width_append, width_one]; have := width_nonneg ds; have := (entry_pos (L.good d (by simp))).1; omega
    unfold previous_
    rw [if_neg (by rw [at_start]; omega)]
    have := (retreat_at L').1 nz
    rw [show before ++ [c] ++ rest = before ++ c :: rest by simp, this]

theorem forth_at {m : Mem} {fuel : Nat} {first a : Int} : ∀ (to_ from_ : Table) f, Laid m fuel first (from_ ++ to_) → to_.length < f →
    (width (from_ ++ to_) ≤ a → forth_ m fuel a f (at_ first (size (from_ ++ to_)) from_) = (false, at_ first (size (from_ ++ to_)) (from_ ++ to_))) ∧
    (a < width (from_ ++ to_) → ∃ d r, from_ ++ to_ = d ++ r ∧ from_ <+: d ∧ a < width d ∧ (a < width from_ → d = from_) ∧ forth_ m fuel a f (at_ first (size (from_ ++ to_)) from_) = (true, at_ first (size (from_ ++ to_)) d))
  | _, _, 0, _, h => by omega
  | [], from_, f + 1, L, _ => by
    simp only [List.append_nil] at L ⊢
    have n := (next_at (rest := []) (by simpa using L)).1 rfl; simp only [List.append_nil] at n
    constructor
    · intro h; unfold forth_; rw [if_pos (show (at_ first (size from_) from_).fin ≤ a from h), n]
    · intro h; refine ⟨from_, [], by simp, List.prefix_refl _, h, fun _ => rfl, ?_⟩
      unfold forth_; rw [if_neg (show ¬(at_ first (size from_) from_).fin ≤ a from by show ¬width from_ ≤ a; omega)]
  | c :: to_, from_, f + 1, L, hf => by
    have n := (next_at L).2 c to_ rfl
    have e : from_ ++ c :: to_ = from_ ++ [c] ++ to_ := by simp
    obtain ⟨i1, i2⟩ := forth_at (a := a) to_ (from_ ++ [c]) f (e ▸ L) (by simpa using hf)
    rw [← e] at i1 i2
    by_cases h : width from_ ≤ a
    · have u : forth_ m fuel a (f + 1) (at_ first (size (from_ ++ c :: to_)) from_) = forth_ m fuel a f (at_ first (size (from_ ++ c :: to_)) (from_ ++ [c])) := by
        conv => lhs; unfold forth_
        rw [if_pos (show (at_ first (size (from_ ++ c :: to_)) from_).fin ≤ a from h), n]
      rw [u]
      refine ⟨i1, fun g => ?_⟩
      obtain ⟨d, r, x1, x2, x3, _, x5⟩ := i2 g
      exact ⟨d, r, x1, (List.prefix_append _ _).trans x2, x3, fun k => by omega, x5⟩
    · have w : width from_ ≤ width (from_ ++ c :: to_) := by rw [width_append]; have := width_nonneg (c :: to_); omega
      refine ⟨fun g => by omega, fun _ => ⟨from_, c :: to_, rfl, List.prefix_refl _, by omega, fun _ => rfl, ?_⟩⟩
      unfold forth_; rw [if_neg (show ¬(at_ first (size (from_ ++ c :: to_)) from_).fin ≤ a from h)]
theorem down_at {m : Mem} {fuel : Nat} {first a : Int} : ∀ f (d r : Table), Laid m fuel first (d ++ r) → d.length < f → a < width d →
    (a < 0 → (d = [] ∧ down_ m fuel a f (at_ first (size (d ++ r)) d) = (true, at_ first (size (d ++ r)) [])) ∨ down_ m fuel a f (at_ first (size (d ++ r)) d) = (false, at_ first (size (d ++ r)) (d.take 1))) ∧
    (0 ≤ a → ∃ e c s, d = e ++ c :: s ∧ width e ≤ a ∧ a < width (e ++ [c]) ∧ down_ m fuel a f (at_ first (size (d ++ r)) d) = (true, at_ first (size (d ++ r)) (e ++ [c])))
  | 0, _, _, _, h, _ => by omega
  | f + 1, d, r, L, hf, hw => by
    obtain ⟨p1, p2⟩ := previous_at L
    rcases Classical.em (d = []) with rfl | nz
    · have w : width [] = 0 := rfl
      refine ⟨fun h => ?_, fun h => by omega⟩
      unfold down_
      by_cases k : (at_ first (size ([] ++ r)) []).start > a
      · right; rw [if_pos k, p1 (by simp)]; rfl
      · left; rw [if_neg k]; exact ⟨rfl, rfl⟩
    · obtain ⟨e, c, rfl⟩ : ∃ ds x, d = ds ++ [x] := ⟨d.dropLast, d.getLast nz, (List.dropLast_concat_getLast nz).symm⟩
      by_cases k : width e > a
      · rcases Classical.em (e = []) with rfl | ne
        · have w : width [] = 0 := rfl
          refine ⟨fun _ => .inr ?_, fun h => by omega⟩
          unfold down_; rw [if_pos (by rw [at_start]; exact k), p1 (by simp)]; rfl
        · have u : down_ m fuel a (f + 1) (at_ first (size (e ++ [c] ++ r)) (e ++ [c])) = down_ m fuel a f (at_ first (size (e ++ [c] ++ r)) e) := by
            conv => lhs; unfold down_
            rw [if_pos (by rw [at_start]; exact k), p2 e c ne rfl]
          have q : e ++ [c] ++ r = e ++ (c :: r) := by simp
          obtain ⟨i1, i2⟩ := down_at (a := a) f e (c :: r) (q ▸ L) (by simp at hf; omega) k
          rw [← q] at i1 i2
          rw [u]
          refine ⟨fun h => ?_, fun h => ?_⟩
          · rcases i1 h with ⟨z, _⟩ | z
            · exact absurd z ne
            · right; rw [z]; congr 2; cases e with
              | nil => exact absurd rfl ne
              | cons => simp
          · obtain ⟨e', c', s, x1, x2, x3, x4⟩ := i2 h
            exact ⟨e', c', s ++ [c], by rw [x1]; simp, x2, x3, x4⟩
      · have wn := width_nonneg e
        refine ⟨fun h => by omega, fun _ => ⟨e, c, [], rfl, by omega, hw, ?_⟩⟩
        unfold down_; rw [if_neg (by rw [at_start]; exact k)]
theorem width_mono {a b : Table} (h : a <+: b) : width a ≤ width b := by
  obtain ⟨r, rfl⟩ := h; rw [width_append]; have := width_nonneg r; omega
/-- One entry has the byte a. -/
theorem split_unique {t d1 r1 d2 r2 : Table} {c1 c2 : List Nat × Ent} {a : Int} (e1 : t = d1 ++ c1 :: r1) (e2 : t = d2 ++ c2 :: r2) (h1 : width d1 ≤ a) (h1' : a < width (d1 ++ [c1])) (h2 : width d2 ≤ a) (h2' : a < width (d2 ++ [c2])) : d1 ++ [c1] = d2 ++ [c2] := by
  have p1 : d1 ++ [c1] <+: t := ⟨r1, by rw [e1]; simp⟩
  have p2 : d2 ++ [c2] <+: t := ⟨r2, by rw [e2]; simp⟩
  have q1 : d1 <+: t := ⟨_, e1.symm⟩
  have q2 : d2 <+: t := ⟨_, e2.symm⟩
  rcases Nat.lt_trichotomy d1.length d2.length with h | h | h
  · have := width_mono (List.prefix_of_prefix_length_le p1 q2 (by simp; omega)); omega
  · exact List.IsPrefix.eq_of_length (List.prefix_of_prefix_length_le p1 p2 (by simp; omega)) (by simp [h])
  · have := width_mono (List.prefix_of_prefix_length_le p2 q1 (by simp; omega)); omega
theorem laid_len {m : Mem} {fuel : Nat} {first : Int} {t : Table} (L : Laid m fuel first t) : t.length < fuel := by have := table_short t L.good; have := L.rounds; omega
theorem check_at {m : Mem} {fuel : Nat} {first : Int} {t from_ to_ : Table} {a : Int} (L : Laid m fuel first t) (e : t = from_ ++ to_) :
    (a < 0 → check_ m fuel a (at_ first (size t) from_) = (-1, at_ first (size t) (from_.take 1))) ∧
    (∀ done c rest, t = done ++ c :: rest → width done ≤ a → a < width (done ++ [c]) → check_ m fuel a (at_ first (size t) from_) = (lineAt first (done ++ [c]), at_ first (size t) (done ++ [c]))) ∧
    (0 ≤ a → width t ≤ a → check_ m fuel a (at_ first (size t) from_) = (-1, at_ first (size t) t)) := by
  subst e
  have len := laid_len L
  obtain ⟨f1, f2⟩ := forth_at (a := a) to_ from_ fuel L (by simp at len; omega)
  refine ⟨fun h => ?_, fun done c rest e h h' => ?_, fun h h' => ?_⟩
  · have w := width_nonneg from_
    have w' : width from_ ≤ width (from_ ++ to_) := width_mono (List.prefix_append _ _)
    obtain ⟨d, r, x1, x2, x3, x4, x5⟩ := f2 (by omega)
    have := x4 (by omega); subst this
    unfold check_; rw [x5]; dsimp only
    rcases (down_at fuel d to_ L (by simp at len; omega) x3).1 h with ⟨z, y⟩ | y
    · rw [y]; subst z; rfl
    · rw [y]
  · have w : width (done ++ [c]) ≤ width (from_ ++ to_) := width_mono ⟨rest, by rw [e]; simp⟩
    obtain ⟨d, r, x1, x2, x3, x4, x5⟩ := f2 (by omega)
    have g := width_nonneg done
    rw [x1] at len L
    obtain ⟨e', c', s, y1, y2, y3, y4⟩ := (down_at fuel d r L (by simp at len; omega) x3).2 (by omega)
    have q := split_unique (t := from_ ++ to_) (d2 := e') (c2 := c') (r2 := s ++ r) e (by rw [x1, y1]; simp) h h' y2 y3
    unfold check_; rw [x5]; dsimp only
    rw [x1, y4, q]; rfl
  · unfold check_; rw [f1 h']

theorem joined_head (x : Int × Int × Int) (l : List (Int × Int × Int)) : ∃ e r, joined (x :: l) = (x.1, e, x.2.2) :: r := by
  simp only [joined]
  cases joined l with
  | nil => exact ⟨_, _, rfl⟩
  | cons y r => dsimp only; split
                · exact ⟨_, _, rfl⟩
                · exact ⟨x.2.1, _, rfl⟩
theorem joined_same (s w w' l : Int) (r : List (Int × Int × Int)) : joined ((s, w, l) :: (w, w', l) :: r) = joined ((s, w', l) :: r) := by
  simp only [joined]
  cases joined r with
  | nil => simp
  | cons y r => dsimp only; by_cases h : l = y.2.2 <;> simp [h]
theorem joined_other (s w w' l l' : Int) (r : List (Int × Int × Int)) (h : l ≠ l') : joined ((s, w, l) :: (w, w', l') :: r) = (s, w, l) :: joined ((w, w', l') :: r) := by
  obtain ⟨e, q, z⟩ := joined_head (w, w', l') r
  conv => lhs; unfold joined
  rw [z]; simp [h]
theorem merge_at {m : Mem} {fuel : Nat} {first line s : Int} : ∀ (rest done : Table) f, Laid m fuel first (done ++ rest) → done ≠ [] → rest.length < f →
    ∃ mid more, rest = mid ++ more ∧ merge_ m fuel line f (at_ first (size (done ++ rest)) done) = at_ first (size (done ++ rest)) (done ++ mid) ∧
      joined ((s, width done, line) :: ranges first done rest) = (s, width (done ++ mid), line) :: joined (ranges first (done ++ mid) more)
  | _, _, 0, _, _, h => by omega
  | [], done, f + 1, L, _, _ => by
    refine ⟨[], [], rfl, ?_, by simp [ranges, joined]⟩
    unfold merge_; rw [(next_at L).1 rfl]; simp
  | c :: rest, done, f + 1, L, nz, hf => by
    have n := (next_at L).2 c rest rfl
    have e : done ++ c :: rest = done ++ [c] ++ rest := by simp
    by_cases h : lineAt first (done ++ [c]) = line
    · obtain ⟨mid, more, x1, x2, x3⟩ := merge_at (line := line) (s := s) rest (done ++ [c]) f (e ▸ L) (by simp) (by simpa using hf)
      refine ⟨c :: mid, more, by rw [x1]; rfl, ?_, ?_⟩
      · conv => lhs; unfold merge_
        rw [n]; dsimp only
        rw [if_neg (by intro k; exact k h), e, x2]; simp
      · rw [ranges, h, joined_same, x3]; simp
    · refine ⟨[], c :: rest, rfl, ?_, ?_⟩
      · unfold merge_; rw [n]; dsimp only
        rw [if_pos (show (at_ first (size (done ++ c :: rest)) (done ++ [c])).line ≠ line from h), e, (previous_at (e ▸ L)).2 done c nz rfl]; simp
      · rw [ranges, joined_other _ _ _ _ _ _ (fun k => h k.symm)]; simp [ranges]
theorem placeAt_line (first : Int) (d : Table) : (placeAt first d).1 = lineAt first d := by
  unfold placeAt lineAt; cases d.getLast? with
  | none => rfl
  | some c => dsimp only; cases c.2.place <;> simp
theorem drop_step {α : Type} {L : List α} {j : Nat} : (L.drop j = [] → L[j]? = none) ∧ ∀ x r, L.drop j = x :: r → L[j]? = some x ∧ L.drop (j + 1) = r := by
  refine ⟨fun h => ?_, fun x r h => ⟨?_, ?_⟩⟩
  · have := congrArg (·[0]?) h; simpa using this
  · have := congrArg (·[0]?) h; simpa using this
  · have := congrArg List.tail h; simpa using this
theorem lineNext_at {fuel : Nat} {c : Code} {done rest : Table} (L : Laid c.mem fuel c.first (done ++ rest)) :
    (rest = [] → lineNext_ fuel c (at_ c.first (size (done ++ rest)) done) = (none, at_ c.first (size (done ++ rest)) done)) ∧
    (rest ≠ [] → ∃ x mid more, rest = mid ++ more ∧ joined (ranges c.first done rest) = x :: joined (ranges c.first (done ++ mid) more) ∧
      lineNext_ fuel c (at_ c.first (size (done ++ rest)) done) = (some (x.1, x.2.1, orNone x.2.2), at_ c.first (size (done ++ rest)) (done ++ mid))) := by
  constructor
  · intro h; unfold lineNext_; rw [(next_at L).1 h]
  · intro h
    match rest, h with
    | e :: rest, _ =>
      have q : done ++ e :: rest = done ++ [e] ++ rest := by simp
      have len := laid_len L
      obtain ⟨mid, more, x1, x2, x3⟩ := merge_at (line := lineAt c.first (done ++ [e])) (s := width done) rest (done ++ [e]) fuel (q ▸ L) (by simp) (by simp at len; omega)
      refine ⟨(width done, width (done ++ [e] ++ mid), lineAt c.first (done ++ [e])), e :: mid, more, by rw [x1]; rfl, ?_, ?_⟩
      · rw [ranges, x3]; simp
      · unfold lineNext_; rw [(next_at L).2 e rest rfl]; dsimp only
        rw [q, show (at_ c.first (size (done ++ [e] ++ rest)) (done ++ [e])).line = lineAt c.first (done ++ [e]) from rfl, x2, at_start]; simp [offset_, orNone, at_]
theorem at_nil {first n : Int} (h : I32 first) : at_ first n [] = initRange_ n first := by simp [at_, initRange_, lineOf_nil h, size, bytes, width, lineAt]
theorem after_at {fuel : Nat} {c : Code} {t : Table} (L : Laid c.mem fuel c.first t) (hl : c.length = (bytes t).length) : ∀ j, ∃ done rest, t = done ++ rest ∧ after (lineNext_ fuel c) (newLines_ c) j = at_ c.first (size t) done ∧
    (joined (ranges c.first [] t)).drop j = joined (ranges c.first done rest)
  | 0 => ⟨[], t, rfl, by rw [at_nil L.int]; simp [after, newLines_, codeRange_, size, hl], rfl⟩
  | j + 1 => by
    obtain ⟨done, rest, e, a, b⟩ := after_at L hl j
    obtain ⟨n1, n2⟩ := lineNext_at (e ▸ L)
    rw [← e] at n1 n2
    rcases Classical.em (rest = []) with z | z
    · refine ⟨done, rest, e, by rw [after, a, n1 z], ?_⟩
      rw [← List.drop_drop, b, z]; simp [ranges, joined]
    · obtain ⟨x, mid, more, x1, x2, x3⟩ := n2 z
      exact ⟨done ++ mid, more, by rw [e, x1]; simp, by rw [after, a, x3], (drop_step.2 _ _ (b.trans x2)).2⟩
theorem lineNext_all {fuel : Nat} {c : Code} {t : Table} (j : Nat) (h : Has c fuel t) : (lineNext_ fuel c (after (lineNext_ fuel c) (newLines_ c) j)).1 = (joined (ranges c.first [] t))[j]?.map fun x => (x.1, x.2.1, orNone x.2.2) := by
  obtain ⟨L, hl⟩ := h
  obtain ⟨done, rest, e, a, b⟩ := after_at L hl j
  obtain ⟨n1, n2⟩ := lineNext_at (e ▸ L)
  rw [← e] at n1 n2
  rw [a]
  rcases Classical.em (rest = []) with z | z
  · rw [n1 z, drop_step.1 (b.trans (by rw [z]; rfl))]; rfl
  · obtain ⟨x, mid, more, x1, x2, x3⟩ := n2 z
    rw [x3, (drop_step.2 _ _ (b.trans x2)).1]; rfl

/-- The state between two calls: k units of the last entry are still to come. -/
theorem posNext_at {fuel : Nat} {c : Code} {done rest : Table} (L : Laid c.mem fuel c.first (done ++ rest)) (k : Nat) (cols : Cols) (hk : k = 0 ∨ cols = (placeAt c.first done).2) :
    let p : Pos := ⟨at_ c.first (size (done ++ rest)) done, width done - 2 * k, cols⟩
    (k = 0 → rest = [] → posNext_ fuel c p = (none, p)) ∧
    (k ≠ 0 ∨ rest ≠ [] → ∃ done' rest' k' cols', done ++ rest = done' ++ rest' ∧ (k' = 0 ∨ cols' = (placeAt c.first done').2) ∧
      List.replicate k (placeAt c.first done) ++ places c.first done rest = placeAt c.first done' :: (List.replicate k' (placeAt c.first done') ++ places c.first done' rest') ∧
      posNext_ fuel c p = (some (shown (placeAt c.first done')), ⟨at_ c.first (size (done ++ rest)) done', width done' - 2 * k', cols'⟩)) := by
  intro p
  constructor
  · rintro rfl rfl
    unfold posNext_; rw [if_pos (by simp [p, at_]), if_pos (by simp [p, atEnd_, at_])]
  · intro h
    by_cases z : k = 0
    · subst z
      have h : rest ≠ [] := by simpa using h
      obtain ⟨e, rest, rfl⟩ := List.exists_cons_of_ne_nil h
      · obtain ⟨u, _⟩ := entry_pos (L.good e (by simp))
        refine ⟨done ++ [e], rest, e.2.units - 1, (placeAt c.first (done ++ [e])).2, by simp, .inr rfl, ?_, ?_⟩
        · obtain ⟨n, hn⟩ : ∃ n, e.2.units = n + 1 := ⟨e.2.units - 1, by omega⟩
          rw [places, hn]; simp [List.replicate_succ]
        · obtain ⟨_, _, _, hs, _⟩ := laid_at L
          have := (entry_pos (L.good e (by simp))).2; have := size_nonneg rest
          have a := advanceLoc_at (at_ c.first (size (done ++ e :: rest)) done).start (at_ c.first (size (done ++ e :: rest)) done).line L
          have ne : ¬atEnd_ p.range = true := by
            show ¬decide (size done ≥ size (done ++ e :: rest)) = true
            rw [decide_eq_true_eq]; omega
          unfold posNext_
          rw [if_pos (by simp [p, at_]), if_neg ne]
          simp only [p]
          rw [show (⟨(at_ c.first (size (done ++ e :: rest)) done).lo, (at_ c.first (size (done ++ e :: rest)) done).limit, (at_ c.first (size (done ++ e :: rest)) done).start, (at_ c.first (size (done ++ e :: rest)) done).fin, (at_ c.first (size (done ++ e :: rest)) done).comp, (at_ c.first (size (done ++ e :: rest)) done).line⟩ : Range) = at_ c.first (size (done ++ e :: rest)) done from rfl] at a
          rw [a]
          simp only [Prod.mk.injEq, Pos.mk.injEq, true_and, and_true]
          refine ⟨?_, ?_⟩
          · simp only [shown, placeAt_line]; rfl
          · rw [width_append, width_one]; omega
    · have hc : cols = (placeAt c.first done).2 := by simpa [z] using hk
      obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
      refine ⟨done, rest, n, cols, rfl, .inr hc, by simp [List.replicate_succ], ?_⟩
      unfold posNext_
      rw [if_neg (by simp only [p, at_]; omega)]
      simp only [p, Prod.mk.injEq, Pos.mk.injEq, true_and, and_true]
      refine ⟨?_, by omega⟩
      rw [hc]; simp only [shown, placeAt_line]; rfl
theorem afterPos_at {fuel : Nat} {c : Code} {t : Table} (L : Laid c.mem fuel c.first t) (hl : c.length = (bytes t).length) : ∀ j, ∃ done rest k cols, t = done ++ rest ∧ (k = 0 ∨ cols = (placeAt c.first done).2) ∧
    after (posNext_ fuel c) (newPositions_ c) j = ⟨at_ c.first (size t) done, width done - 2 * (k : Nat), cols⟩ ∧ (places c.first [] t).drop j = List.replicate k (placeAt c.first done) ++ places c.first done rest
  | 0 => ⟨[], t, 0, ⟨0, 0, 0⟩, rfl, .inl rfl, by rw [at_nil L.int]; simp [after, newPositions_, codeRange_, size, hl, initRange_, width], by simp⟩
  | j + 1 => by
    obtain ⟨done, rest, k, cols, e, hk, a, b⟩ := afterPos_at L hl j
    obtain ⟨n1, n2⟩ := posNext_at (e ▸ L) k cols hk
    rw [← e] at n1 n2
    rcases Classical.em (k = 0 ∧ rest = []) with ⟨z, z'⟩ | z
    · refine ⟨done, rest, k, cols, e, hk, by rw [after, a, n1 z z'], ?_⟩
      rw [← List.drop_drop, b, z, z']; simp [places]
    · obtain ⟨d', r', k', cols', x1, x2, x3, x4⟩ := n2 (by rcases Classical.em (k = 0) with y | y; exact .inr (fun q => z ⟨y, q⟩); exact .inl y)
      exact ⟨d', r', k', cols', x1, x2, by rw [after, a, x4], (drop_step.2 _ _ (b.trans x3)).2⟩
theorem posNext_all {fuel : Nat} {c : Code} {t : Table} (j : Nat) (h : Has c fuel t) : (posNext_ fuel c (after (posNext_ fuel c) (newPositions_ c) j)).1 = (places c.first [] t)[j]?.map shown := by
  obtain ⟨L, hl⟩ := h
  obtain ⟨done, rest, k, cols, e, hk, a, b⟩ := afterPos_at L hl j
  obtain ⟨n1, n2⟩ := posNext_at (e ▸ L) k cols hk
  rw [← e] at n1 n2
  rw [a]
  rcases Classical.em (k = 0 ∧ rest = []) with ⟨z, z'⟩ | z
  · rw [n1 z z', drop_step.1 (b.trans (by rw [z, z']; rfl))]; rfl
  · obtain ⟨d', r', k', cols', x1, x2, x3, x4⟩ := n2 (by rcases Classical.em (k = 0) with y | y; exact .inr (fun q => z ⟨y, q⟩); exact .inl y)
    rw [x4, (drop_step.2 _ _ (b.trans x3)).1]; rfl
end PyLean.CoreLibs.Lct

import PyLean.Pickle.CW.Save

/-!
The batches of 1000 in which the C pickler saves the items of a list, dict or set, stated as a plan: the steps in their order, for a container that does not change while it is saved; and what happens if its size changes.
-/

namespace PyLean.Pickle.CW
open PyLean
variable {ω α : Type}

theorem seq_append (a b : List (Step ω)) (w s) : seq (a ++ b) w s = match seq a w s with
    | (.error e, w, s) => (.error e, w, s)
    | (.ok _, w, s) => seq b w s := by
  induction a generalizing w s with
  | nil => rfl
  | cons f a ih =>
    simp only [List.cons_append, seq]
    rcases f w s with ⟨_ | _, w, s⟩
    · rfl
    · exact ih w s

/-- The items `l` from index `i` on, each saved by `sv` -/
def svs (sv : Nat → α → Step ω) (i : Nat) (l : List α) : List (Step ω) := (l.zipIdx i).map fun e => sv e.2 e.1
/-- One batch: a single item goes without a mark if there is an opcode `one` for it. -/
def acts (sv : Nat → α → Step ω) (one : Option Bytes) (many : Bytes) (i : Nat) (c : List α) : List (Step ω) := match one with
  | some b => if c.length = 1 then svs sv i c ++ [put b] else put [0x28] :: svs sv i c ++ [put many]
  | none => put [0x28] :: svs sv i c ++ [put many]
/-- Batches of 1000, the last with what is left -/
def plan (sv : Nat → α → Step ω) (one : Option Bytes) (many : Bytes) (i : Nat) (l : List α) : List (Step ω) :=
  (List.range ((l.length + 999) / 1000)).flatMap fun k => acts sv one many (i + 1000 * k) ((l.drop (1000 * k)).take 1000)
theorem plan_nil (sv : Nat → α → Step ω) (one many i) : plan sv one many i [] = [] := by simp [plan]
theorem acts_one (sv : Nat → α → Step ω) (b many i x) : acts sv (some b) many i [x] = [sv i x, put b] := rfl
theorem take1 (x : α) : [x].take 1000 = [x] := by simp
theorem drop1 (x : α) : [x].drop 1000 = [] := by simp
theorem plan_cons (sv : Nat → α → Step ω) (one many i) {l : List α} (h : l ≠ []) : plan sv one many i l = acts sv one many i (l.take 1000) ++ plan sv one many (i + 1000) (l.drop 1000) := by
  have hl : 0 < l.length := List.length_pos_iff.2 h
  have e : (l.length + 999) / 1000 = ((l.drop 1000).length + 999) / 1000 + 1 := by rw [List.length_drop]; omega
  unfold plan
  rw [e, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
  congr 1
  congr 1; funext k
  show acts sv one many (i + 1000 * (k + 1)) ((l.drop (1000 * (k + 1))).take 1000) = _
  rw [List.drop_drop, show i + 1000 * (k + 1) = i + 1000 + 1000 * k by omega, show 1000 * (k + 1) = 1000 + 1000 * k by omega]
theorem svs_cons (sv : Nat → α → Step ω) (i x l) : svs sv i (x :: l) = sv i x :: svs sv (i + 1) l := rfl

/-! ### Lists -/
def itemStep (E : Env ω) (o : Nat) : Nat → Nat → Step ω := fun i x => noted E ("when serializing " ++ E.fullName o ++ " item " ++ toString i) (E.save x)
theorem listInner_eq (E : Env ω) (o : Nat) (xs : List Nat) (h : ∀ s, E.list o s = xs) (n t : Nat) (w s) : listInner E o n t w s = match seq (svs (itemStep E o) t ((xs.drop t).take n)) w s with
    | (.error e, w, s) => (.error e, w, s)
    | (.ok _, w, s) => (.ok (t + ((xs.drop t).take n).length), w, s) := by
  induction n generalizing t w s with
  | zero => simp [listInner, svs, seq]
  | succ n ih =>
    rw [listInner, h]
    rcases hx : xs[t]? with _ | x
    · rw [List.drop_eq_nil_of_le (List.getElem?_eq_none_iff.1 hx)]; simp [svs, seq]
    · obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.1 hx
      rw [List.drop_eq_getElem_cons hl, List.take_succ_cons, svs_cons, seq, itemStep, noted]
      dsimp only
      rcases E.save xs[t] w s with ⟨_ | _, w, s⟩
      · rfl
      · dsimp only; rw [ih]
        rcases seq _ w s with ⟨_ | _, w, s⟩
        · rfl
        · simp only [List.length_cons]; congr 2; omega
theorem listOuter_eq (E : Env ω) (o : Nat) (xs : List Nat) (h : ∀ s, E.list o s = xs) (f t : Nat) (w s) (ht : t < xs.length) (hf : xs.length - t < f) :
    listOuter E o xs.length f t w s = seq (plan (itemStep E o) (some [0x61]) [0x65] t (xs.drop t)) w s := by
  induction f generalizing t w s with
  | zero => omega
  | succ f ih =>
    have hne : xs.drop t ≠ [] := by rw [Ne, List.drop_eq_nil_iff]; omega
    have hld : (xs.drop t).length = xs.length - t := List.length_drop
    rw [plan_cons _ _ _ _ hne, listOuter]
    by_cases c : xs.length - t = 1
    · rw [if_pos c, h, List.getElem?_eq_getElem ht]
      have e1 : xs.drop t = [xs[t]] := by rw [List.drop_eq_getElem_cons ht, List.drop_eq_nil_of_le (by omega)]
      rw [e1, take1, drop1, plan_nil, acts_one, List.append_nil]
      simp only [seq, itemStep, noted, put]
      rcases E.save xs[t] w s with ⟨_ | _, w, s⟩ <;> rfl
    · rw [if_neg c, listInner_eq E o xs h, acts]
      dsimp only
      rw [if_neg (by rw [List.length_take, hld]; omega), seq_append]
      show _ = match seq (put [0x28] :: (_ ++ _)) w s with | (.error e, w, s) => _ | (.ok _, w, s) => _
      simp only [seq, put]
      rw [seq_append]
      rcases seq (svs (itemStep E o) t ((xs.drop t).take 1000)) (wr [0x28] w) s with ⟨_ | _, w, s⟩
      · rfl
      · simp only [seq, put, h, ne_eq, not_true, if_false]
        rw [List.length_take, hld]
        by_cases d : t + min 1000 (xs.length - t) < xs.length
        · have m : t + min 1000 (xs.length - t) = t + 1000 := by omega
          rw [if_pos d, m, ih _ _ _ (by omega) (by omega), List.drop_drop]
        · rw [if_neg d, List.drop_eq_nil_of_le (by omega)]; rfl

/-! ### Tables of dicts and sets -/
theorem nextEntry_spec (t : List (Option α)) (pos : Nat) : match nextEntry t pos with
    | none => (t.drop pos).filterMap id = []
    | some (x, p) => (t.drop pos).filterMap id = x :: (t.drop p).filterMap id := by
  unfold nextEntry
  rcases h : (t.drop pos).findIdx? Option.isSome with _ | i
  · rw [List.findIdx?_eq_none_iff] at h
    dsimp only
    rw [List.filterMap_eq_nil_iff]
    intro a ha; have := h a ha; cases a with | none => rfl | some _ => cases this
  · rw [List.findIdx?_eq_some_iff_getElem] at h
    obtain ⟨hl, hs, hb⟩ := h
    have hl' : pos + i < t.length := by rw [List.length_drop] at hl; omega
    have hg : (t.drop pos)[i] = t[pos + i] := List.getElem_drop
    dsimp only
    rw [List.getElem?_eq_getElem hl']
    rcases hx : t[pos + i] with _ | x
    · rw [hg, hx] at hs; cases hs
    · simp only [Option.join, Option.bind, id, Option.map]
      have e : t.drop pos = (t.drop pos).take i ++ some x :: t.drop (pos + i + 1) := by
        conv => lhs; rw [← List.take_append_drop i (t.drop pos)]
        rw [List.drop_drop, List.drop_eq_getElem_cons hl', hx]
      have z : ((t.drop pos).take i).filterMap id = [] := by
        rw [List.filterMap_eq_nil_iff]
        intro a ha
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 ha
        rw [List.length_take] at hj
        have := hb j (by omega)
        rw [List.getElem_take]
        cases k : (t.drop pos)[j]'(by omega) with
        | none => rfl
        | some y => rw [k] at this; exact absurd rfl this
      rw [e, List.filterMap_append, z]; rfl
/-- An exception of `f` gets a note with the repr of the key `k`. If that repr raises, its exception goes on in its place. -/
def notedKey (E : Env ω) (o k : Nat) (f : Step ω) : Step ω := fun w s => match f w s with
  | (.error e, w, s) => (match E.repr k w.pub s with
    | (.error e, p, s) => (.error e, { w with pub := p }, s)
    | (.ok r, p, s) => (.error (E.note e ("when serializing " ++ E.fullName o ++ " item " ++ r)), { w with pub := p }, s))
  | (.ok _, w, s) => (.ok (), w, s)
/-- The key, then the value; an exception of the value alone gets a note. -/
def pairStep (E : Env ω) (o : Nat) : Nat → Nat × Nat → Step ω := fun _ x => seq [E.save x.1, notedKey E o x.1 (E.save x.2)]
theorem savePair_eq (E : Env ω) (o i x) : savePair E o x = pairStep E o i x := by
  funext w s
  simp only [savePair, pairStep, seq, notedKey]
  rcases E.save x.1 w s with ⟨_ | _, w, s⟩
  · rfl
  · dsimp only; rcases E.save x.2 w s with ⟨_ | _, w, s⟩
    · dsimp only [noteKey]; rcases E.repr x.1 w.pub s with ⟨_ | _, p, s⟩ <;> rfl
    · rfl
def elemStep (E : Env ω) (o : Nat) : Nat → Nat → Step ω := fun _ x => noted E ("when serializing " ++ E.fullName o ++ " element") (E.save x)
theorem setInner_eq (E : Env ω) (o : Nat) (T : List (Option Nat)) (h : ∀ s, E.set o s = T) (n t pos : Nat) (w s) : ∃ p, (T.drop p).filterMap id = ((T.drop pos).filterMap id).drop n ∧
    setInner E o n t pos w s = match seq (svs (elemStep E o) t (((T.drop pos).filterMap id).take n)) w s with
    | (.error e, w, s) => (.error e, w, s)
    | (.ok _, w, s) => (.ok (t + (((T.drop pos).filterMap id).take n).length, p), w, s) := by
  induction n generalizing t pos w s with
  | zero => exact ⟨pos, rfl, by simp [setInner, svs, seq]⟩
  | succ n ih =>
    have k := nextEntry_spec T pos
    rw [setInner, h]
    rcases hx : nextEntry T pos with _ | ⟨x, p⟩
    · rw [hx] at k; dsimp only at k; exact ⟨pos, by rw [k]; rfl, by rw [k]; simp [svs, seq]⟩
    · rw [hx] at k; dsimp only at k
      rw [k, List.take_succ_cons, svs_cons, seq, elemStep, noted]
      dsimp only
      rcases E.save x w s with ⟨_ | _, w, s⟩
      · obtain ⟨q, a, -⟩ := ih t p w s; exact ⟨q, a, rfl⟩
      · obtain ⟨q, a, b⟩ := ih (t + 1) p w s
        refine ⟨q, a, ?_⟩
        dsimp only; rw [b]
        show (match seq (svs (elemStep E o) (t + 1) _) w s with | (.error e, w, s) => _ | (.ok _, w, s) => _) = _
        rcases seq _ w s with ⟨_ | _, w, s⟩
        · rfl
        · simp only [List.length_cons]; congr 3; omega
theorem setOuter_eq (E : Env ω) (o : Nat) (T : List (Option Nat)) (h : ∀ s, E.set o s = T) (f t pos : Nat) (w s) (ht : t < count T) (hf : count T - t < f) (hp : ((T.drop pos).filterMap id).length = count T - t) :
    setOuter E o (count T) f t pos w s = seq (plan (elemStep E o) none [0x90] t ((T.drop pos).filterMap id)) w s := by
  induction f generalizing t pos w s with
  | zero => omega
  | succ f ih =>
    have hne : (T.drop pos).filterMap id ≠ [] := by intro c; rw [c] at hp; simp at hp; omega
    obtain ⟨p, a, b⟩ := setInner_eq E o T h 1000 t pos (wr [0x28] w) s
    rw [plan_cons _ _ _ _ hne, setOuter, b, acts]
    dsimp only
    rw [seq_append]
    show _ = match seq (put [0x28] :: (_ ++ _)) w s with | (.error e, w, s) => _ | (.ok _, w, s) => _
    simp only [seq, put]
    rw [seq_append]
    rcases seq (svs (elemStep E o) t _) (wr [0x28] w) s with ⟨_ | _, w, s⟩
    · rfl
    · simp only [seq, put, h, ne_eq, not_true, if_false]
      rw [List.length_take, hp]
      by_cases d : t + min 1000 (count T - t) < count T
      · have m : t + min 1000 (count T - t) = t + 1000 := by omega
        rw [if_pos d, m, ih _ _ _ _ (by omega) (by omega) (by rw [a, List.length_drop, hp]; omega), a]
      · rw [if_neg d, List.drop_eq_nil_of_le (by omega)]; rfl
theorem dictInner_eq (E : Env ω) (o : Nat) (T : List (Option (Nat × Nat))) (h : ∀ s, E.dict o s = T) (n t pos : Nat) (w s) : ∃ p, (T.drop p).filterMap id = ((T.drop pos).filterMap id).drop n ∧
    dictInner E o n t pos w s = match seq (svs (pairStep E o) t (((T.drop pos).filterMap id).take n)) w s with
    | (.error e, w, s) => (.error e, w, s)
    | (.ok _, w, s) => (.ok (t + (((T.drop pos).filterMap id).take n).length, p), w, s) := by
  induction n generalizing t pos w s with
  | zero => exact ⟨pos, rfl, by simp [dictInner, svs, seq]⟩
  | succ n ih =>
    have k := nextEntry_spec T pos
    rw [dictInner, h]
    rcases hx : nextEntry T pos with _ | ⟨x, p⟩
    · rw [hx] at k; dsimp only at k; exact ⟨pos, by rw [k]; rfl, by rw [k]; simp [svs, seq]⟩
    · rw [hx] at k; dsimp only at k
      rw [k, List.take_succ_cons, svs_cons, seq]
      dsimp only
      rw [savePair_eq E o t]
      rcases pairStep E o t x w s with ⟨_ | _, w, s⟩
      · obtain ⟨q, a, -⟩ := ih t p w s; exact ⟨q, a, rfl⟩
      · obtain ⟨q, a, b⟩ := ih (t + 1) p w s
        refine ⟨q, a, ?_⟩
        dsimp only; rw [b]
        show (match seq (svs (pairStep E o) (t + 1) _) w s with | (.error e, w, s) => _ | (.ok _, w, s) => _) = _
        rcases seq _ w s with ⟨_ | _, w, s⟩
        · rfl
        · simp only [List.length_cons]; congr 3; omega
theorem dictOuter_eq (E : Env ω) (o : Nat) (T : List (Option (Nat × Nat))) (h : ∀ s, E.dict o s = T) (f t pos : Nat) (w s) (ht : t < count T) (hf : count T - t < f) (hp : ((T.drop pos).filterMap id).length = count T - t) :
    dictOuter E o (count T) f t pos w s = seq (plan (pairStep E o) (some [0x73]) [0x75] t ((T.drop pos).filterMap id)) w s := by
  induction f generalizing t pos w s with
  | zero => omega
  | succ f ih =>
    have hne : (T.drop pos).filterMap id ≠ [] := by intro c; rw [c] at hp; simp at hp; omega
    rw [plan_cons _ _ _ _ hne, dictOuter]
    by_cases c : count T - t = 1
    · have k := nextEntry_spec T pos
      rw [if_pos c, h]
      rcases hx : nextEntry T pos with _ | ⟨x, p⟩
      · rw [hx] at k; exact absurd k hne
      · rw [hx] at k; dsimp only at k
        rw [k] at hp ⊢
        have : (T.drop p).filterMap id = [] := List.length_eq_zero_iff.1 (by simp only [List.length_cons] at hp; omega)
        rw [this, take1, drop1, plan_nil, acts_one, List.append_nil]
        dsimp only
        rw [savePair_eq E o t]
        simp only [seq, put]
    · obtain ⟨p, a, b⟩ := dictInner_eq E o T h 1000 t pos (wr [0x28] w) s
      rw [if_neg c, b, acts]
      dsimp only
      rw [if_neg (by rw [List.length_take, hp]; omega), seq_append]
      show _ = match seq (put [0x28] :: (_ ++ _)) w s with | (.error e, w, s) => _ | (.ok _, w, s) => _
      simp only [seq, put]
      rw [seq_append]
      rcases seq (svs (pairStep E o) t _) (wr [0x28] w) s with ⟨_ | _, w, s⟩
      · rfl
      · simp only [seq, put, h, ne_eq, not_true, if_false]
        rw [List.length_take, hp]
        by_cases d : t + min 1000 (count T - t) < count T
        · have m : t + min 1000 (count T - t) = t + 1000 := by omega
          rw [if_pos d, m, ih _ _ _ _ (by omega) (by omega) (by rw [a, List.length_drop, hp]; omega), a]
        · rw [if_neg d, List.drop_eq_nil_of_le (by omega)]; rfl

/-! ### Iterators -/
/-- A `PyIter_Next` whose item is used later -/
def pullS (next : Pub → ω → Except Exc (Option α) × Pub × ω) : Step ω := fun w s => let r := pull next w s; (r.1.map fun _ => (), r.2)
/-- The iterator gives the items `l`, or raises at any time. `pos` is how many times it was asked; it is a part of the state, and only `next` moves it. -/
def Feeds (next : Pub → ω → Except Exc (Option α) × Pub × ω) (l : List α) (pos : ω → Nat) : Prop :=
  ∀ p s, ((next p s).1 = .ok l[pos s]? ∨ ∃ e, (next p s).1 = .error e) ∧ pos (next p s).2.2 = pos s + 1
/-- `f` does not move the iterator, unless it raises. -/
def Keeps (pos : ω → Nat) (f : Step ω) : Prop := ∀ w s, (f w s).1 = .ok () → pos (f w s).2.2 = pos s
/-- Protocol 0: each item is fetched, saved and added, and the last fetch finds the end. -/
def iterPlan0 (next : Pub → ω → Except Exc (Option α) × Pub × ω) (sv : Nat → α → Step ω) (one : Bytes) (i : Nat) (l : List α) : List (Step ω) :=
  (l.zipIdx i).flatMap (fun e => [pullS next, sv e.2 e.1, put one]) ++ [pullS next]
/-- One batch: two items are fetched before the first is saved, the others one by one. A batch that is not full ends with the fetch that finds the end. `chk` is what is looked at right after the first fetch. -/
def iterActs (next : Pub → ω → Except Exc (Option α) × Pub × ω) (chk : α → Step ω) (sv : Nat → α → Step ω) (one many : Bytes) (i : Nat) (c : List α) : List (Step ω) := match c with
  | [] => []
  | [x] => [pullS next, chk x, pullS next, sv i x, put one]
  | x :: y :: r => [pullS next, chk x, pullS next, put [0x28], sv i x, sv (i + 1) y] ++ (r.zipIdx (i + 2)).flatMap (fun e => [pullS next, sv e.2 e.1]) ++ (if r.length = 998 then [] else [pullS next]) ++ [put many]
/-- Batches of 1000; after a full one there is one more fetch. -/
def iterPlan (next : Pub → ω → Except Exc (Option α) × Pub × ω) (chk : α → Step ω) (sv : Nat → α → Step ω) (one many : Bytes) (i : Nat) (l : List α) : List (Step ω) :=
  (List.range ((l.length + 999) / 1000)).flatMap (fun k => iterActs next chk sv one many (i + 1000 * k) ((l.drop (1000 * k)).take 1000)) ++ (if l.length % 1000 = 0 then [pullS next] else [])
theorem iterPlan_cons (next : Pub → ω → Except Exc (Option α) × Pub × ω) (chk sv one many i) {l : List α} (h : l ≠ []) : iterPlan next chk sv one many i l =
    iterActs next chk sv one many i (l.take 1000) ++ (if l.length < 1000 then [] else iterPlan next chk sv one many (i + 1000) (l.drop 1000)) := by
  have hl : 0 < l.length := List.length_pos_iff.2 h
  have e : (l.length + 999) / 1000 = ((l.drop 1000).length + 999) / 1000 + 1 := by rw [List.length_drop]; omega
  unfold iterPlan
  rw [e, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, List.append_assoc]
  congr 1
  by_cases c : l.length < 1000
  · rw [if_pos c, if_neg (by omega), List.drop_eq_nil_of_le (by omega : l.length ≤ 1000)]; simp
  · rw [if_neg c]
    have m : (l.length % 1000 = 0) = ((l.drop 1000).length % 1000 = 0) := by rw [List.length_drop]; apply propext; omega
    simp only [m]
    congr 2; funext k
    show iterActs next chk sv one many (i + 1000 * (k + 1)) ((l.drop (1000 * (k + 1))).take 1000) = _
    rw [List.drop_drop, show i + 1000 * (k + 1) = i + 1000 + 1000 * k by omega, show 1000 * (k + 1) = 1000 + 1000 * k by omega]
theorem pull_case {next : Pub → ω → Except Exc (Option α) × Pub × ω} {l : List α} {pos : ω → Nat} (h : Feeds next l pos) (w s) :
    (∃ e w' s', pull next w s = (.error e, w', s') ∧ pullS next w s = (.error e, w', s')) ∨
    (∃ w' s', pull next w s = (.ok l[pos s]?, w', s') ∧ pullS next w s = (.ok (), w', s') ∧ pos s' = pos s + 1) := by
  obtain ⟨h1 | ⟨e, h1⟩, h2⟩ := h w.pub s
  · exact .inr ⟨_, _, by simp only [pull, h1]; rfl, by simp only [pullS, pull, h1]; rfl, h2⟩
  · exact .inl ⟨e, _, _, by simp only [pull, h1]; rfl, by simp only [pullS, pull, h1]; rfl⟩
theorem noted_keeps {E : Env ω} {pos n f} (h : Keeps pos f) : Keeps pos (noted E n f) := by
  intro w s; have := h w s; unfold noted; rcases hh : f w s with ⟨_ | _, w', s'⟩ <;> rw [hh] at this <;> intro k
  · cases k
  · exact this rfl
theorem notedKey_keeps {E : Env ω} {pos o n f} (h : Keeps pos f) : Keeps pos (notedKey E o n f) := by
  intro w s; have := h w s; unfold notedKey; rcases hh : f w s with ⟨_ | _, w', s'⟩ <;> rw [hh] at this <;> dsimp only
  · rcases E.repr n w'.pub s' with ⟨_ | _, p, s2⟩ <;> intro k <;> cases k
  · intro _; exact this rfl
theorem listOne_eq (E : Env ω) (it o : Nat) (l : List Nat) (pos : ω → Nat) (h : Feeds (E.next it) l pos) (hk : ∀ x, Keeps pos (E.save x)) (f t : Nat) (w s) (hf : l.length - pos s < f) :
    listOne E it o f t w s = seq (iterPlan0 (E.next it) (itemStep E o) [0x61] t (l.drop (pos s))) w s := by
  induction f generalizing t w s with
  | zero => omega
  | succ f ih =>
    rw [listOne]
    rcases pull_case h w s with ⟨e, w', s', a, b⟩ | ⟨w', s', a, b, c⟩
    · rw [a]
      rcases l.drop (pos s) with _ | ⟨x, r⟩
      · simp [iterPlan0, seq, b]
      · simp [iterPlan0, List.zipIdx_cons, seq, b]
    · rw [a]
      rcases hx : l[pos s]? with _ | x
      · rw [List.drop_eq_nil_of_le (List.getElem?_eq_none_iff.1 hx)]; simp [iterPlan0, seq, b]
      · obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.1 hx
        rw [List.drop_eq_getElem_cons hl]
        have e : iterPlan0 (E.next it) (itemStep E o) [0x61] t (l[pos s] :: l.drop (pos s + 1)) = pullS (E.next it) :: itemStep E o t l[pos s] :: put [0x61] :: iterPlan0 (E.next it) (itemStep E o) [0x61] (t + 1) (l.drop (pos s + 1)) := by
          simp only [iterPlan0, List.zipIdx_cons, List.flatMap_cons, List.cons_append, List.nil_append]
        rw [e]
        simp only [seq, b, itemStep, noted, put]
        have k := hk l[pos s] w' s'
        rcases hv : E.save l[pos s] w' s' with ⟨_ | _, w2, s2⟩
        · rfl
        · rw [hv] at k; replace k := k rfl; dsimp only at k ⊢
          rw [ih _ _ _ (by omega), k, c]
theorem iterInner_eq (E : Env ω) (it o : Nat) (l : List Nat) (pos : ω → Nat) (h : Feeds (E.next it) l pos) (hk : ∀ x, Keeps pos (E.save x)) (m t x : Nat) (w s) :
    ∃ q, (q = pos s + m ∨ (l.drop (pos s)).length < m) ∧
    match seq (itemStep E o t x :: (((l.drop (pos s)).take m).zipIdx (t + 1)).flatMap (fun e => [pullS (E.next it), itemStep E o e.2 e.1]) ++ (if (l.drop (pos s)).length < m then [pullS (E.next it)] else [])) w s with
    | (.error e, w', s') => iterInner E it o (m + 1) t x w s = (.error e, w', s')
    | (.ok _, w', s') => iterInner E it o (m + 1) t x w s = (.ok (decide (m ≤ (l.drop (pos s)).length), t + 1 + ((l.drop (pos s)).take m).length), w', s') ∧ (m ≤ (l.drop (pos s)).length → pos s' = pos s + m) := by
  refine ⟨pos s + m, .inl rfl, ?_⟩
  induction m generalizing t x w s with
  | zero =>
    have k := hk x w s
    simp only [iterInner, List.take_zero, List.zipIdx_nil, List.flatMap_nil, Nat.not_lt_zero, if_false, List.append_nil, List.cons_append, List.nil_append, seq, itemStep, noted, if_true]
    rcases hv : E.save x w s with ⟨_ | _, w2, s2⟩
    · rfl
    · rw [hv] at k; exact ⟨by simp, fun _ => k rfl⟩
  | succ m ih =>
    have k := hk x w s
    rw [List.cons_append, seq]
    rw [show itemStep E o t x w s = (match E.save x w s with | (.error e, w, s) => (.error (E.note e ("when serializing " ++ E.fullName o ++ " item " ++ toString t)), w, s) | (.ok _, w, s) => (.ok (), w, s)) from rfl]
    rw [iterInner]
    rcases hv : E.save x w s with ⟨_ | _, w2, s2⟩
    · rfl
    · rw [hv] at k; replace k := k rfl; dsimp only at k ⊢
      rw [if_neg (Nat.succ_ne_zero m)]
      rcases pull_case h w2 s2 with ⟨e, w', s', a, b⟩ | ⟨w', s', a, b, c⟩
      · rw [a]
        rcases l.drop (pos s) with _ | ⟨y, r⟩
        · simp [seq, b]
        · simp [List.zipIdx_cons, seq, b]
      · rw [a, k]
        rcases hx : l[pos s]? with _ | y
        · rw [List.drop_eq_nil_of_le (List.getElem?_eq_none_iff.1 hx)]
          simp [seq, b]
        · obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.1 hx
          rw [List.drop_eq_getElem_cons hl]
          have i := ih (t + 1) l[pos s] w' s'
          rw [c, k] at i
          simp only [List.take_succ_cons, List.zipIdx_cons, List.flatMap_cons, List.cons_append, List.nil_append, seq, b, List.length_cons, Nat.add_lt_add_iff_right, Nat.add_le_add_iff_right] at i ⊢
          have z : ∀ (α : Type) (u : α), u = u := fun _ _ => rfl
          revert i
          rcases itemStep E o (t + 1) l[pos s] w' s' with ⟨_ | _, w3, s3⟩
          · exact id
          dsimp only
          rcases seq _ w3 s3 with ⟨_ | _, w3, s3⟩
          · exact id
          intro i
          · refine ⟨i.1.trans ?_, fun d => (i.2 d).trans (by omega)⟩
            congr 3; omega
theorem iterPlan_nil (next : Pub → ω → Except Exc (Option α) × Pub × ω) (chk sv one many i) : iterPlan next chk sv one many i [] = [pullS next] := by simp [iterPlan]
theorem iterPlan_one (next : Pub → ω → Except Exc (Option α) × Pub × ω) (chk sv one many i x) : iterPlan next chk sv one many i [x] = [pullS next, chk x, pullS next, sv i x, put one] := by
  rw [iterPlan_cons _ _ _ _ _ _ (by simp), take1, if_pos (by simp), List.append_nil]; rfl
theorem iterPlan_two (next : Pub → ω → Except Exc (Option α) × Pub × ω) (chk sv one many i x y) (r : List α) : iterPlan next chk sv one many i (x :: y :: r) =
    pullS next :: chk x :: pullS next :: put [0x28] :: sv i x :: ((sv (i + 1) y :: ((r.take 998).zipIdx (i + 1 + 1)).flatMap (fun e => [pullS next, sv e.2 e.1]) ++ (if r.length < 998 then [pullS next] else [])) ++
      put many :: (if r.length < 998 then [] else iterPlan next chk sv one many (i + 1000) (r.drop 998))) := by
  rw [iterPlan_cons _ _ _ _ _ _ (by simp)]
  have a : (x :: y :: r).take 1000 = x :: y :: r.take 998 := by rw [List.take_succ_cons, List.take_succ_cons]
  have b : (x :: y :: r).drop 1000 = r.drop 998 := by rw [List.drop_succ_cons, List.drop_succ_cons]
  have c : ((x :: y :: r).length < 1000) = (r.length < 998) := by simp only [List.length_cons]; apply propext; omega
  rw [a, b, iterActs]
  simp only [c, List.length_take]
  by_cases d : r.length < 998
  · rw [if_pos d, if_pos d, if_neg (by omega)]; simp
  · rw [if_neg d, if_neg d, if_pos (by omega)]; simp
theorem iterOuter_eq (E : Env ω) (it o : Nat) (l : List Nat) (pos : ω → Nat) (h : Feeds (E.next it) l pos) (hk : ∀ x, Keeps pos (E.save x)) (f t : Nat) (w s) (hf : l.length - pos s < f) :
    iterOuter E it o f t w s = seq (iterPlan (E.next it) (fun _ => seq []) (itemStep E o) [0x61] [0x65] t (l.drop (pos s))) w s := by
  induction f generalizing t w s with
  | zero => omega
  | succ f ih =>
    have hd : ∃ r, iterPlan (E.next it) (fun _ => seq []) (itemStep E o) [0x61] [0x65] t (l.drop (pos s)) = pullS (E.next it) :: r := by
      rcases l.drop (pos s) with _ | ⟨x, _ | ⟨y, r⟩⟩
      · exact ⟨_, iterPlan_nil ..⟩
      · exact ⟨_, iterPlan_one ..⟩
      · exact ⟨_, iterPlan_two ..⟩
    rw [iterOuter]
    rcases pull_case h w s with ⟨e, w1, s1, a, b⟩ | ⟨w1, s1, a, b, c⟩
    · obtain ⟨r, hr⟩ := hd; rw [a, hr, seq, b]
    · rw [a]
      rcases hx : l[pos s]? with _ | x
      · rw [List.drop_eq_nil_of_le (List.getElem?_eq_none_iff.1 hx), iterPlan_nil]; simp [seq, b]
      · obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.1 hx
        rw [List.drop_eq_getElem_cons hl]
        dsimp only
        rcases pull_case h w1 s1 with ⟨e, w2, s2, a2, b2⟩ | ⟨w2, s2, a2, b2, c2⟩
        · rw [a2]
          rcases l.drop (pos s + 1) with _ | ⟨y, r⟩
          · rw [iterPlan_one]; simp [seq, b, b2]
          · rw [iterPlan_two]; simp [seq, b, b2]
        · rw [a2, c]
          rcases hy : l[pos s + 1]? with _ | y
          · rw [List.drop_eq_nil_of_le (List.getElem?_eq_none_iff.1 hy), iterPlan_one]
            simp only [seq, b, b2, itemStep, noted, put]
            rcases E.save l[pos s] w2 s2 with ⟨_ | _, w3, s3⟩ <;> rfl
          · obtain ⟨hl2, rfl⟩ := List.getElem?_eq_some_iff.1 hy
            rw [List.drop_eq_getElem_cons hl2, iterPlan_two]
            simp only [seq, b, b2, put]
            rw [show itemStep E o t l[pos s] (wr [0x28] w2) s2 = (match E.save l[pos s] (wr [0x28] w2) s2 with | (.error e, w, s) => (.error (E.note e ("when serializing " ++ E.fullName o ++ " item " ++ toString t)), w, s) | (.ok _, w, s) => (.ok (), w, s)) from rfl]
            have k := hk l[pos s] (wr [0x28] w2) s2
            rcases hv : E.save l[pos s] (wr [0x28] w2) s2 with ⟨_ | _, w3, s3⟩
            · rfl
            · rw [hv] at k; replace k := k rfl; dsimp only at k ⊢
              rw [seq_append]
              obtain ⟨-, -, i⟩ := iterInner_eq E it o l pos h hk 998 (t + 1) l[pos s + 1] w3 s3
              rw [k, c2, c] at i
              rcases hq : seq (itemStep E o (t + 1) l[pos s + 1] :: (((l.drop (pos s + 1 + 1)).take 998).zipIdx (t + 1 + 1)).flatMap (fun e => [pullS (E.next it), itemStep E o e.2 e.1]) ++ (if (l.drop (pos s + 1 + 1)).length < 998 then [pullS (E.next it)] else [])) w3 s3 with ⟨_ | _, w4, s4⟩
              · rw [hq] at i; dsimp only at i ⊢; rw [i]
              · rw [hq] at i; dsimp only at i ⊢; rw [i.1]
                by_cases d : (l.drop (pos s + 1 + 1)).length < 998
                · rw [if_pos d, decide_eq_false (by omega)]; rfl
                · have p := i.2 (by omega)
                  rw [if_neg d, decide_eq_true (by omega : 998 ≤ _)]
                  dsimp only
                  rw [if_pos rfl, ih _ _ _ (by omega), p, List.drop_drop, List.length_take, seq, put]
                  dsimp only
                  rw [show t + 1 + 1 + min 998 (l.drop (pos s + 1 + 1)).length = t + 1000 by omega]
                  rfl

/-! ### `dict.items()` of a protocol 0 pickle, and iterators of pairs -/
/-- An item that is no tuple of two raises. -/
def pairOpt (E : Env ω) (o : Nat) : Nat → Option (Nat × Nat) → Step ω := fun i x => match x with | none => fail (.py (.typeError "dict items iterator must return 2-tuples")) | some x => pairStep E o i x
def pairChk : Option (Nat × Nat) → Step ω := fun x => match x with | none => fail (.py (.typeError "dict items iterator must return 2-tuples")) | some _ => seq []
theorem pairOpt_keeps {E : Env ω} {pos : ω → Nat} (hk : ∀ x, Keeps pos (E.save x)) (o i x) : Keeps pos (pairOpt E o i x) := by
  intro w s
  cases x with
  | none => intro k; cases k
  | some x =>
    have a := hk x.1 w s
    simp only [pairOpt, pairStep, seq]
    rcases h1 : E.save x.1 w s with ⟨_ | _, w1, s1⟩
    · intro k; cases k
    · rw [h1] at a
      have b := notedKey_keeps (E := E) (o := o) (n := x.1) (hk x.2) w1 s1
      dsimp only at a ⊢
      rcases h2 : notedKey E o x.1 (E.save x.2) w1 s1 with ⟨_ | _, w2, s2⟩ <;> rw [h2] at b <;> intro k
      · cases k
      · exact (b rfl).trans (a rfl)
theorem pairInner_step (E : Env ω) (it o m i x) (w s) : pairInner E it o (m + 1) x w s = match pairOpt E o i x w s with
    | (.error e, w, s) => (.error e, w, s)
    | (.ok _, w, s) =>
      if m = 0 then (.ok true, w, s)
      else match pull (E.nextPair it) w s with
        | (.error e, w, s) => (.error e, w, s)
        | (.ok none, w, s) => (.ok false, w, s)
        | (.ok (some y), w, s) => pairInner E it o m y w s := by
  cases x with
  | none => rfl
  | some x => rw [pairInner, savePair_eq E o i]; rfl
theorem dictOne_eq (E : Env ω) (it o : Nat) (l : List (Option (Nat × Nat))) (pos : ω → Nat) (h : Feeds (E.nextPair it) l pos) (hk : ∀ x, Keeps pos (E.save x)) (f t : Nat) (w s) (hf : l.length - pos s < f) :
    dictOne E it o f w s = seq (iterPlan0 (E.nextPair it) (pairOpt E o) [0x73] t (l.drop (pos s))) w s := by
  induction f generalizing t w s with
  | zero => omega
  | succ f ih =>
    rw [dictOne]
    rcases pull_case h w s with ⟨e, w', s', a, b⟩ | ⟨w', s', a, b, c⟩
    · rw [a]
      rcases l.drop (pos s) with _ | ⟨x, r⟩
      · simp [iterPlan0, seq, b]
      · simp [iterPlan0, List.zipIdx_cons, seq, b]
    · rw [a]
      rcases hx : l[pos s]? with _ | x
      · rw [List.drop_eq_nil_of_le (List.getElem?_eq_none_iff.1 hx)]; simp [iterPlan0, seq, b]
      · obtain ⟨hl, hx⟩ := List.getElem?_eq_some_iff.1 hx
        rw [List.drop_eq_getElem_cons hl, hx]
        have e : iterPlan0 (E.nextPair it) (pairOpt E o) [0x73] t (x :: l.drop (pos s + 1)) = pullS (E.nextPair it) :: pairOpt E o t x :: put [0x73] :: iterPlan0 (E.nextPair it) (pairOpt E o) [0x73] (t + 1) (l.drop (pos s + 1)) := by
          simp only [iterPlan0, List.zipIdx_cons, List.flatMap_cons, List.cons_append, List.nil_append]
        rw [e]
        simp only [seq, b, put]
        cases x with
        | none => rfl
        | some x =>
          have k := pairOpt_keeps hk o t (some x) w' s'
          dsimp only
          rw [savePair_eq E o t, show pairOpt E o t (some x) = pairStep E o t x from rfl]
          rw [show pairOpt E o t (some x) = pairStep E o t x from rfl] at k
          rcases hv : pairStep E o t x w' s' with ⟨_ | _, w2, s2⟩
          · rfl
          · rw [hv] at k; replace k := k rfl; dsimp only at k ⊢
            rw [ih (t + 1) _ _ (by omega), k, c]
theorem pairInner_eq (E : Env ω) (it o : Nat) (l : List (Option (Nat × Nat))) (pos : ω → Nat) (h : Feeds (E.nextPair it) l pos) (hk : ∀ x, Keeps pos (E.save x)) (m t : Nat) (x) (w s) :
    match seq (pairOpt E o t x :: (((l.drop (pos s)).take m).zipIdx (t + 1)).flatMap (fun e => [pullS (E.nextPair it), pairOpt E o e.2 e.1]) ++ (if (l.drop (pos s)).length < m then [pullS (E.nextPair it)] else [])) w s with
    | (.error e, w', s') => pairInner E it o (m + 1) x w s = (.error e, w', s')
    | (.ok _, w', s') => pairInner E it o (m + 1) x w s = (.ok (decide (m ≤ (l.drop (pos s)).length)), w', s') ∧ (m ≤ (l.drop (pos s)).length → pos s' = pos s + m) := by
  induction m generalizing t x w s with
  | zero =>
    have k := pairOpt_keeps hk o t x w s
    rw [pairInner_step E it o 0 t]
    simp only [List.take_zero, List.zipIdx_nil, List.flatMap_nil, Nat.not_lt_zero, if_false, List.append_nil, List.cons_append, List.nil_append, seq, if_true]
    rcases hv : pairOpt E o t x w s with ⟨_ | _, w2, s2⟩
    · rfl
    · rw [hv] at k; exact ⟨by simp, fun _ => k rfl⟩
  | succ m ih =>
    have k := pairOpt_keeps hk o t x w s
    rw [List.cons_append, seq, pairInner_step E it o (m + 1) t]
    rcases hv : pairOpt E o t x w s with ⟨_ | _, w2, s2⟩
    · rfl
    · rw [hv] at k; replace k := k rfl; dsimp only at k ⊢
      rw [if_neg (Nat.succ_ne_zero m)]
      rcases pull_case h w2 s2 with ⟨e, w', s', a, b⟩ | ⟨w', s', a, b, c⟩
      · rw [a]
        rcases l.drop (pos s) with _ | ⟨y, r⟩
        · simp [seq, b]
        · simp [List.zipIdx_cons, seq, b]
      · rw [a, k]
        rcases hx : l[pos s]? with _ | y
        · rw [List.drop_eq_nil_of_le (List.getElem?_eq_none_iff.1 hx)]
          simp [seq, b]
        · obtain ⟨hl, hx⟩ := List.getElem?_eq_some_iff.1 hx
          rw [List.drop_eq_getElem_cons hl, hx]
          have i := ih (t + 1) y w' s'
          rw [c, k] at i
          simp only [List.take_succ_cons, List.zipIdx_cons, List.flatMap_cons, List.cons_append, List.nil_append, seq, b, List.length_cons, Nat.add_lt_add_iff_right, Nat.add_le_add_iff_right] at i ⊢
          revert i
          rcases pairOpt E o (t + 1) y w' s' with ⟨_ | _, w3, s3⟩
          · exact id
          dsimp only
          rcases seq _ w3 s3 with ⟨_ | _, w3, s3⟩
          · exact id
          intro i
          exact ⟨i.1, fun d => (i.2 d).trans (by omega)⟩
theorem pairOuter_step (E : Env ω) (it o f i : Nat) (w s) : pairOuter E it o (f + 1) w s = match pull (E.nextPair it) w s with
    | (.error e, w, s) => (.error e, w, s)
    | (.ok none, w, s) => (.ok (), w, s)
    | (.ok (some x), w, s) => match pairChk x w s with
      | (.error e, w, s) => (.error e, w, s)
      | (.ok _, w, s) => match pull (E.nextPair it) w s with
        | (.error e, w, s) => (.error e, w, s)
        | (.ok none, w, s) => match pairOpt E o i x w s with
          | (.error e, w, s) => (.error e, w, s)
          | (.ok _, w, s) => (.ok (), wr [0x73] w, s)
        | (.ok (some y), w, s) => match pairOpt E o i x (wr [0x28] w) s with
          | (.error e, w, s) => (.error e, w, s)
          | (.ok _, w, s) => match pairInner E it o 999 y w s with
            | (.error e, w, s) => (.error e, w, s)
            | (.ok again, w, s) => if again then pairOuter E it o f (wr [0x75] w) s else (.ok (), wr [0x75] w, s) := by
  rw [pairOuter]
  rcases pull (E.nextPair it) w s with ⟨_ | _ | _ | x, w, s⟩
  · rfl
  · rfl
  · rfl
  · simp only [savePair_eq E o i]; rfl
theorem pairOuter_eq (E : Env ω) (it o : Nat) (l : List (Option (Nat × Nat))) (pos : ω → Nat) (h : Feeds (E.nextPair it) l pos) (hk : ∀ x, Keeps pos (E.save x)) (f t : Nat) (w s) (hf : l.length - pos s < f) :
    pairOuter E it o f w s = seq (iterPlan (E.nextPair it) pairChk (pairOpt E o) [0x73] [0x75] t (l.drop (pos s))) w s := by
  induction f generalizing t w s with
  | zero => omega
  | succ f ih =>
    have hd : ∃ r, iterPlan (E.nextPair it) pairChk (pairOpt E o) [0x73] [0x75] t (l.drop (pos s)) = pullS (E.nextPair it) :: r := by
      rcases l.drop (pos s) with _ | ⟨x, _ | ⟨y, r⟩⟩
      · exact ⟨_, iterPlan_nil ..⟩
      · exact ⟨_, iterPlan_one ..⟩
      · exact ⟨_, iterPlan_two ..⟩
    rw [pairOuter_step E it o f t]
    rcases pull_case h w s with ⟨e, w1, s1, a, b⟩ | ⟨w1, s1, a, b, c⟩
    · obtain ⟨r, hr⟩ := hd; rw [a, hr, seq, b]
    · rw [a]
      rcases hx : l[pos s]? with _ | x
      · rw [List.drop_eq_nil_of_le (List.getElem?_eq_none_iff.1 hx), iterPlan_nil]; simp [seq, b]
      · obtain ⟨hl, hx⟩ := List.getElem?_eq_some_iff.1 hx
        rw [List.drop_eq_getElem_cons hl, hx]
        dsimp only
        have hc : (∃ e, pairChk x w1 s1 = (.error e, w1, s1)) ∨ pairChk x w1 s1 = (.ok (), w1, s1) := by cases x with | none => exact .inl ⟨_, rfl⟩ | some x => exact .inr rfl
        rcases hc with ⟨e, hc⟩ | hc
        · rw [hc]
          rcases l.drop (pos s + 1) with _ | ⟨y, r⟩
          · rw [iterPlan_one]; simp only [seq, b, hc]
          · rw [iterPlan_two]; simp only [seq, b, hc]
        rw [hc]
        dsimp only
        rcases pull_case h w1 s1 with ⟨e, w2, s2, a2, b2⟩ | ⟨w2, s2, a2, b2, c2⟩
        · rw [a2]
          rcases l.drop (pos s + 1) with _ | ⟨y, r⟩
          · rw [iterPlan_one]; simp only [seq, b, b2, hc]
          · rw [iterPlan_two]; simp only [seq, b, b2, hc]
        · rw [a2, c]
          rcases hy : l[pos s + 1]? with _ | y
          · rw [List.drop_eq_nil_of_le (List.getElem?_eq_none_iff.1 hy), iterPlan_one]
            simp only [seq, b, b2, hc, put]
            rcases pairOpt E o t x w2 s2 with ⟨_ | _, w3, s3⟩ <;> rfl
          · obtain ⟨hl2, hy⟩ := List.getElem?_eq_some_iff.1 hy
            rw [List.drop_eq_getElem_cons hl2, hy, iterPlan_two]
            simp only [seq, b, b2, hc, put]
            have k := pairOpt_keeps hk o t x (wr [0x28] w2) s2
            rcases hv : pairOpt E o t x (wr [0x28] w2) s2 with ⟨_ | _, w3, s3⟩
            · rfl
            · rw [hv] at k; replace k := k rfl; dsimp only at k ⊢
              rw [seq_append]
              have i := pairInner_eq E it o l pos h hk 998 (t + 1) y w3 s3
              rw [k, c2, c] at i
              rcases hq : seq (pairOpt E o (t + 1) y :: (((l.drop (pos s + 1 + 1)).take 998).zipIdx (t + 1 + 1)).flatMap (fun e => [pullS (E.nextPair it), pairOpt E o e.2 e.1]) ++ (if (l.drop (pos s + 1 + 1)).length < 998 then [pullS (E.nextPair it)] else [])) w3 s3 with ⟨_ | _, w4, s4⟩
              · rw [hq] at i; dsimp only at i ⊢; rw [i]
              · rw [hq] at i; dsimp only at i ⊢; rw [i.1]
                by_cases d : (l.drop (pos s + 1 + 1)).length < 998
                · rw [if_pos d, decide_eq_false (by omega)]; rfl
                · have p := i.2 (by omega)
                  rw [if_neg d, decide_eq_true (by omega : 998 ≤ _)]
                  dsimp only
                  rw [if_pos rfl, ih (t + 1000) _ _ (by omega), p, List.drop_drop]
                  rfl
end PyLean.Pickle.CW

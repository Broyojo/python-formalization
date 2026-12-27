import PyLean.TextLibs.Fs.World

/-! What the calls of Kernel.lean do to a file system that is well formed, and how paths are resolved in it -/

namespace PyLean.TextLibs.Fs

/-- A name that a directory can hold -/
def Plain (n : Name) : Prop := n ≠ [] ∧ n ≠ dot ∧ n ≠ dotdot
/-- What holds of every file system: the root is a directory, a path is there once, what is in something is in a directory, no two paths have the same inode, new inodes are new, no name is `.` or `..`, and no link has an empty text. -/
structure Wf (s : FS) : Prop where
  root : s.isDir [] = true
  keys : (s.nodes.map Prod.fst).Nodup
  up : ∀ p c n, s.get (p ++ [c]) = some n → s.isDir p = true
  inos : ∀ p q n m, s.get p = some n → s.get q = some m → n.ino = m.ino → p = q
  fresh : ∀ p n, s.get p = some n → n.ino < s.next
  names : ∀ p c n, s.get (p ++ [c]) = some n → Plain c
  links : ∀ p i t, s.get p = some ⟨i, .link t⟩ → ¬(t.abs = false ∧ t.comps = [])

theorem isDir_iff {s : FS} {p : Path} : s.isDir p = true ↔ ∃ i, s.get p = some ⟨i, .dir⟩ := by
  unfold FS.isDir; split
  · rename_i i h; exact ⟨fun _ => ⟨i, h⟩, fun _ => rfl⟩
  · rename_i h; exact ⟨fun x => (nomatch x), fun x => (h x.choose x.choose_spec).elim⟩
theorem mem_get {s : FS} (hk : (s.nodes.map Prod.fst).Nodup) {p : Path} {n : Node} : (p, n) ∈ s.nodes ↔ s.get p = some n := by
  unfold FS.get
  generalize s.nodes = l at hk
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨a, b⟩ := x
    simp only [List.map_cons, List.nodup_cons] at hk
    simp only [List.mem_cons, Prod.mk.injEq, List.lookup_cons, ih hk.2]
    by_cases e : p = a
    · subst e
      simp only [true_and, beq_self_eq_true, Option.some.injEq]
      refine ⟨fun h => h.elim Eq.symm fun h => (hk.1 ?_).elim, fun h => .inl h.symm⟩
      exact List.mem_map.2 ⟨(p, n), (ih hk.2).2 h, rfl⟩
    · simp [e, beq_eq_false_iff_ne.2 e]
theorem get_filter (l : List (Path × Node)) (P : Path → Bool) (q : Path) : (l.filter fun x => P x.1).lookup q = if P q = true then l.lookup q else none := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨a, b⟩ := x
    simp only [List.filter_cons]
    by_cases e : q = a
    · subst e; by_cases h : P q = true
      · simp [h]
      · simp [h, ih]
    · by_cases h : P a = true
      · simp [h, List.lookup_cons, beq_eq_false_iff_ne.2 e, ih]
      · simp [h, List.lookup_cons, beq_eq_false_iff_ne.2 e, ih]
theorem get_add (s : FS) (p : Path) (k : Kind) (q : Path) : (s.add p k).get q = match s.get q with | some n => some n | none => if q = p then some ⟨s.next, k⟩ else none := by
  unfold FS.get FS.add; dsimp only
  rw [List.lookup_append]
  cases s.nodes.lookup q with
  | some n => rfl
  | none => by_cases e : q = p
            · simp [e]
            · simp [List.lookup_cons, beq_eq_false_iff_ne.2 e, e]
theorem mem_kids {s : FS} {p : Path} {c : Name} {n : Node} : (c, n) ∈ s.kids p ↔ (p ++ [c], n) ∈ s.nodes := by
  unfold FS.kids; rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨q, m⟩, hm, h⟩
    dsimp only at h; split at h
    · rename_i hq
      rw [List.getLast?_eq_some_getLast hq.1] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h; obtain ⟨hq, rfl⟩ := hq; subst h1 h2; rw [List.dropLast_concat_getLast]; exact hm
    · cases h
  · intro h; exact ⟨(p ++ [c], n), h, by simp⟩

/-! ### Paths -/

variable {s : FS} {f : Bool} {deep : Path → List Name → R Path}
theorem walk_eq (s : FS) (f : Bool) : ∀ k, walk s f k = walkIn s f (match k with | 0 => fun _ _ => .error .ELOOP | n + 1 => walk s f n) | 0 => rfl | _ + 1 => rfl
theorem walkIn_nil (p : Path) : walkIn s f deep p [] = .ok p := by unfold walkIn; rfl
theorem walkIn_plain {p : Path} {c : Name} {r : List Name} (hd : s.isDir p = true) (hc : Plain c) : walkIn s f deep p (c :: r) = match s.get (p ++ [c]) with
    | none => if r = [] then .ok (p ++ [c]) else .error .ENOENT
    | some ⟨_, .link t⟩ => if r = [] ∧ f = false then .ok (p ++ [c]) else deep (if t.abs = true then [] else p) (t.comps ++ r)
    | some _ => walkIn s f deep (p ++ [c]) r := by
  conv => lhs; unfold walkIn
  rw [hd, ite_eq_right (by decide), ite_eq_right hc.2.1, ite_eq_right hc.2.2]
  rcases s.get (p ++ [c]) with _ | ⟨i, _ | _ | _⟩ <;> rfl
/-- One name in a directory -/
theorem walk_one {k : Nat} {p : Path} {c : Name} (hd : s.isDir p = true) (hc : Plain c) (h : f = false ∨ ∀ i t, s.get (p ++ [c]) ≠ some ⟨i, .link t⟩) : walk s f k p [c] = .ok (p ++ [c]) := by
  rw [walk_eq, walkIn_plain hd hc]
  split
  · rfl
  · rename_i i t e; rcases h with h | h
    · simp [h]
    · exact (h i t e).elim
  · exact walkIn_nil _
/-- A name more, after a path that leads to a directory -/
theorem walk_join (s : FS) (f : Bool) {c : Name} {D : Path} (hD : s.isDir D = true) (hc : Plain c) (hl : f = false ∨ ∀ i t, s.get (D ++ [c]) ≠ some ⟨i, .link t⟩) :
    ∀ (k : Nat) (r : List Name) (p : Path), walk s true k p r = .ok D → walk s f k p (r ++ [c]) = .ok (D ++ [c]) := by
  intro k
  have inner (deep deep' : Path → List Name → R Path) (H : ∀ r p, deep' p r = .ok D → deep p (r ++ [c]) = .ok (D ++ [c])) : ∀ (r : List Name) (p : Path), walkIn s true deep' p r = .ok D → walkIn s f deep p (r ++ [c]) = .ok (D ++ [c]) := by
    intro r
    induction r with
    | nil =>
      intro p h; rw [walkIn_nil] at h; cases h
      rw [List.nil_append, walkIn_plain hD hc]
      split
      · rfl
      · rename_i i t e; rcases hl with h | h
        · simp [h]
        · exact (h i t e).elim
      · exact walkIn_nil _
    | cons x r ih =>
      intro p h
      rw [List.cons_append]
      unfold walkIn at h ⊢
      by_cases h0 : s.isDir p = false
      · rw [ite_eq_left h0] at h; cases h
      rw [ite_eq_right h0] at h ⊢
      by_cases h1 : x = dot
      · rw [ite_eq_left h1] at h ⊢; exact ih p h
      rw [ite_eq_right h1] at h ⊢
      by_cases h2 : x = dotdot
      · rw [ite_eq_left h2] at h ⊢; exact ih _ h
      rw [ite_eq_right h2] at h ⊢
      rcases e : s.get (p ++ [x]) with _ | ⟨i, _ | t | _⟩ <;> rw [e] at h <;> dsimp only at h ⊢
      · split at h
        · cases h; obtain ⟨i, e'⟩ := isDir_iff.1 hD; rw [e] at e'; cases e'
        · cases h
      · exact ih _ h
      · rw [ite_eq_right (by simp)] at h ⊢
        rw [← List.append_assoc]; exact H _ _ h
      · exact ih _ h
  induction k with
  | zero => exact inner _ _ fun _ _ h => nomatch h
  | succ k ih => exact inner _ _ ih
theorem dir_nolink {s : FS} {D : Path} (h : s.isDir D = true) : ∀ i t, s.get D ≠ some ⟨i, .link t⟩ := fun i t e => by obtain ⟨j, e'⟩ := isDir_iff.1 h; rw [e] at e'; cases e'
/-- What was there is still there: a path that led somewhere leads there still, to something that was there, or to a new place that is no link. -/
theorem walk_mono {s s' : FS} (H : ∀ q n, s.get q = some n → s'.get q = some n) {f f' : Bool} (hf : f = f' ∨ f' = true) {D : Path} (hD : (∃ n, s.get D = some n ∧ (f = f' ∨ ∀ t, n.kind ≠ .link t)) ∨ f' = false ∨ ∀ i t, s'.get D ≠ some ⟨i, .link t⟩) :
    ∀ (k : Nat) (r : List Name) (p : Path), walk s f k p r = .ok D → walk s' f' k p r = .ok D := by
  intro k
  have inner (deep deep' : Path → List Name → R Path) (H' : ∀ r p, deep p r = .ok D → deep' p r = .ok D) : ∀ (r : List Name) (p : Path), walkIn s f deep p r = .ok D → walkIn s' f' deep' p r = .ok D := by
    intro r
    induction r with
    | nil => intro p h; rw [walkIn_nil] at h ⊢; exact h
    | cons x r ih =>
      intro p h
      unfold walkIn at h ⊢
      by_cases h0 : s.isDir p = false
      · rw [ite_eq_left h0] at h; cases h
      have h0' : ¬s'.isDir p = false := by
        obtain ⟨i, e⟩ := isDir_iff.1 (by simpa using h0 : s.isDir p = true)
        rw [isDir_iff.2 ⟨i, H _ _ e⟩]; decide
      rw [ite_eq_right h0] at h; rw [ite_eq_right h0']
      by_cases h1 : x = dot
      · rw [ite_eq_left h1] at h ⊢; exact ih p h
      rw [ite_eq_right h1] at h ⊢
      by_cases h2 : x = dotdot
      · rw [ite_eq_left h2] at h ⊢; exact ih _ h
      rw [ite_eq_right h2] at h ⊢
      rcases e : s.get (p ++ [x]) with _ | ⟨i, _ | t | _⟩ <;> rw [e] at h <;> dsimp only at h
      · split at h
        · rename_i hr; subst hr; cases h
          rcases e' : s'.get (p ++ [x]) with _ | ⟨i, _ | t | _⟩ <;> dsimp only
          · rfl
          · exact walkIn_nil _
          · rcases hD with ⟨n, h, _⟩ | h | h
            · rw [e] at h; cases h
            · simp [h]
            · exact (h _ _ e').elim
          · exact walkIn_nil _
        · cases h
      · rw [H _ _ e]; exact ih _ h
      · rw [H _ _ e]; dsimp only
        split at h
        · rename_i c; cases h
          rcases hD with ⟨n, h, h'⟩ | h | h
          · rw [e] at h; cases h
            rcases h' with h' | h'
            · subst h'; rw [ite_eq_left c]
            · exact (h' t rfl).elim
          · rw [ite_eq_left ⟨c.1, h⟩]
          · exact (h _ _ (H _ _ e)).elim
        · rename_i c
          rw [ite_eq_right fun c' => c ⟨c'.1, hf.elim (fun h => h.trans c'.2) fun h => by rw [h] at c'; cases c'.2⟩]; exact H' _ _ h
      · rw [H _ _ e]; exact ih _ h
  induction k with
  | zero => exact inner _ _ fun _ _ h => nomatch h
  | succ k ih => exact inner _ _ ih
/-- The directory of a place that a walk finds is there; and a place found through a last link is no link. -/
theorem walk_parent (hw : Wf s) (f : Bool) {D : Path} : ∀ (k : Nat) (r : List Name) (p : Path), s.isDir p = true → walk s f k p r = .ok D → (D = [] ∨ s.isDir D.dropLast = true) ∧ (f = true → ∀ i t, s.get D ≠ some ⟨i, .link t⟩) := by
  have up (p : Path) (h : s.isDir p = true) : s.isDir p.dropLast = true := by
    rcases List.eq_nil_or_concat p with rfl | ⟨a, c, rfl⟩
    · exact h
    · obtain ⟨i, e⟩ := isDir_iff.1 h; rw [List.concat_eq_append] at e ⊢; rw [List.dropLast_concat]; exact hw.up _ _ _ e
  intro k
  have inner (deep : Path → List Name → R Path) (H : ∀ r p, s.isDir p = true → deep p r = .ok D → (D = [] ∨ s.isDir D.dropLast = true) ∧ (f = true → ∀ i t, s.get D ≠ some ⟨i, .link t⟩)) :
      ∀ (r : List Name) (p : Path), (s.isDir p = true ∨ r = [] ∧ (p = [] ∨ s.isDir p.dropLast = true) ∧ ∀ i t, s.get p ≠ some ⟨i, .link t⟩) → walkIn s f deep p r = .ok D → (D = [] ∨ s.isDir D.dropLast = true) ∧ (f = true → ∀ i t, s.get D ≠ some ⟨i, .link t⟩) := by
    intro r
    induction r with
    | nil =>
      intro p hp h; rw [walkIn_nil] at h; cases h
      rcases hp with hp | ⟨_, hp, hn⟩
      · refine ⟨.inr (up _ hp), fun _ i t e => ?_⟩
        obtain ⟨j, e'⟩ := isDir_iff.1 hp; rw [e] at e'; cases e'
      · exact ⟨hp, fun _ => hn⟩
    | cons x r ih =>
      intro p hp h
      have hp : s.isDir p = true := hp.elim id fun h => nomatch h.1
      unfold walkIn at h
      rw [ite_eq_right (by rw [hp]; decide)] at h
      by_cases h1 : x = dot
      · rw [ite_eq_left h1] at h; exact ih p (.inl hp) h
      rw [ite_eq_right h1] at h
      by_cases h2 : x = dotdot
      · rw [ite_eq_left h2] at h; exact ih _ (.inl (up p hp)) h
      rw [ite_eq_right h2] at h
      have hd : s.isDir (p ++ [x]).dropLast = true := by rw [List.dropLast_concat]; exact hp
      rcases e : s.get (p ++ [x]) with _ | ⟨i, _ | t | _⟩ <;> rw [e] at h <;> dsimp only at h
      · split at h
        · cases h; exact ⟨.inr hd, fun _ i t e' => by rw [e] at e'; cases e'⟩
        · cases h
      · cases r with
        | nil => exact ih _ (.inr ⟨rfl, .inr hd, fun i t e' => by rw [e] at e'; cases e'⟩) h
        | cons y r =>
          unfold walkIn at h; rw [ite_eq_left (by unfold FS.isDir; rw [e])] at h; cases h
      · split at h
        · rename_i c; cases h; exact ⟨.inr hd, fun hf => by rw [hf] at c; cases c.2⟩
        · refine H _ _ ?_ h; split
          · exact hw.root
          · exact hp
      · exact ih _ (.inl (isDir_iff.2 ⟨i, e⟩)) h
  induction k with
  | zero => exact fun r p hp => inner (deep := fun _ _ => .error .ELOOP) (fun _ _ _ h => nomatch h) r p (.inl hp)
  | succ k ih => exact fun r p hp => inner _ ih r p (.inl hp)
end PyLean.TextLibs.Fs

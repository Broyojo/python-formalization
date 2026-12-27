import PyLean.CoreLibs.EmailMod.LawWorld

/-!
`Message.walk` (Lib/email/iterators.py:20-28) visits each part once, in order. The world: a tree of messages, each a leaf or a multipart with its parts; `is_multipart()` and `get_payload()` answer from the tree.
-/

set_option linter.unusedVariables false

namespace PyLean.CoreLibs.EmailMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Op (over)
open PyLean.CoreLibs.Cli (raise tryX bind_run pure_run raise_run)

/-- Lib/email/iterators.py:20-28, the list of what it yields; `d` bounds how deep it goes. -/
def walk {U O : Type} (W : World U O) (n : Nat) : Nat → O → M U O (List O)
  | 0, _ => raise W.out
  | d + 1, self => do
    if (← asks W "_.is_multipart()" [self]) = true then
      over W n (← W.call "_.get_payload()" [self]) [self] fun l part => do return l ++ (← walk W n d part)
    else return [self]

/-- A leaf, or a multipart with its parts; each node has its own payload object. -/
inductive Mail where
  | leaf (name : Nat)
  | multi (name : Nat) (parts : List Mail)
mutual
/-- The message itself is a value of the world: its name, whether it is a multipart, and its parts -/
def Mail.val : Mail → Val
  | .leaf n => .tup [.int n, .bool false, .none]
  | .multi n l => .tup [.int n, .bool true, .lst (vals l)]
def vals : List Mail → List Val
  | [] => []
  | m :: r => m.val :: vals r
end
mutual
def Mail.deep : Mail → Nat
  | .leaf _ => 1
  | .multi _ l => deeps l + 1
def deeps : List Mail → Nat
  | [] => 0
  | m :: r => max m.deep (deeps r)
end
mutual
/-- The most parts that a multipart of the tree has -/
def Mail.wide : Mail → Nat
  | .leaf _ => 0
  | .multi _ l => max l.length (wides l)
def wides : List Mail → Nat
  | [] => 0
  | m :: r => max m.wide (wides r)
end
mutual
/-- Where the messages are: a path says which part to take at each level -/
def Mail.paths : Mail → List (List Nat)
  | .leaf _ => [[]]
  | .multi _ l => [] :: pathsFrom 0 l
def pathsFrom : Nat → List Mail → List (List Nat)
  | _, [] => []
  | i, m :: r => m.paths.map (i :: ·) ++ pathsFrom (i + 1) r
end
/-- The message at a path -/
def Mail.at : Mail → List Nat → Option Mail
  | m, [] => some m
  | .leaf _, _ :: _ => none
  | .multi _ l, i :: p => match l[i]? with | some m => m.at p | none => none
/-- A path comes before all paths that go on from it, and before those that turn to a later part. -/
def before : List Nat → List Nat → Prop
  | [], _ :: _ => True
  | i :: p, j :: q => i < j ∨ i = j ∧ before p q
  | _, _ => False
def mailOut : Out' Unit where
  attr _ _ _ := .none
  setattr _ _ _ s := s
  call n a s := match n, a with
    | "_.is_multipart()", [.tup [_, b, _]] => (.ok b, s)
    | "_.get_payload()", [.tup [_, _, l]] => (.ok l, s)
    | _, _ => (.ok .none, s)
  num _ _ _ := 0
  test _ _ _ := false
  same _ _ := false
  isExc _ _ := false
  view _ _ := none

section
variable (n : Nat)
abbrev MW : World (Store Unit) Val := mailOut.W
theorem m_multi (a b c : Val) (u : Store Unit) : MW.call "_.is_multipart()" [.tup [a, b, c]] u = (.ok b, u) := by rcases u with ⟨s, l⟩; rw [call_eq _ (by decide)]; simp [mailOut]
theorem m_parts (a b c : Val) (u : Store Unit) : MW.call "_.get_payload()" [.tup [a, b, c]] u = (.ok c, u) := by rcases u with ⟨s, l⟩; rw [call_eq _ (by decide)]; simp [mailOut]
theorem next_at (i : Nat) (u : Store Unit) : MW.next (.iter i) u = match u.its[i]? with
    | some (x :: r) => (.ok (some x), { u with its := u.its.set i r })
    | _ => (.ok none, u) := rfl
/-- Nothing changes but iterators that are new. -/
def Keeps (u u' : Store Unit) : Prop := u.its.length ≤ u'.its.length ∧ ∀ i < u.its.length, u'.its[i]? = u.its[i]?
def visited (m : Mail) : List Val := m.paths.map fun p => ((m.at p).map Mail.val).getD .none
def visitedFrom (l : List Mail) (i : Nat) : List Val := (l.drop i).flatMap visited
theorem visited_from (nm : Nat) (l : List Mail) : ∀ (r : List Mail) (i : Nat), l.drop i = r → (pathsFrom i r).map (fun p => (((Mail.multi nm l).at p).map Mail.val).getD .none) = r.flatMap visited
  | [], _, _ => rfl
  | m :: r, i, h => by
    have h1 : l[i]? = some m := by rw [← List.head?_drop, h]; rfl
    have h2 : l.drop (i + 1) = r := by rw [← List.tail_drop, h]; rfl
    simp only [pathsFrom, List.map_append, List.map_map, List.flatMap_cons, visited_from nm l r (i + 1) h2]
    congr 1
    unfold visited; apply List.map_congr_left; intro p _
    simp [Mail.at, h1]
theorem visited_multi (nm : Nat) (l : List Mail) : visited (.multi nm l) = (Mail.multi nm l).val :: l.flatMap visited := by
  show _ :: _ = _
  rw [← visited_from nm l l 0 rfl]; rfl
theorem walk_leaf (nm d : Nat) (u : Store Unit) : walk MW n (d + 1) (Mail.leaf nm).val u = (.ok [(Mail.leaf nm).val], u) := by
  unfold walk asks; simp only [Mail.val, bind_run, m_multi]; rfl
mutual
theorem walk_computes : ∀ (m : Mail) (d : Nat) (u : Store Unit), m.deep ≤ d → m.wide < n → ∃ u', walk MW n d m.val u = (.ok (visited m), u') ∧ Keeps u u'
  | .leaf nm, d, u, hd, _ => by
    obtain ⟨d, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by simp [Mail.deep] at hd; omega⟩
    exact ⟨u, walk_leaf n nm d u, Nat.le_refl _, fun _ _ => rfl⟩
  | .multi nm l, d, u, hd, hw => by
    obtain ⟨d, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by simp [Mail.deep] at hd; omega⟩
    simp only [Mail.deep, Mail.wide] at hd hw
    rcases u with ⟨s, b⟩
    unfold walk asks over; simp only [Mail.val, bind_run, m_multi, m_parts]
    rw [show MW.truth (.bool true) = pure true from rfl, pure_run]; dsimp only
    rw [if_pos rfl, bind_run, m_parts]; dsimp only
    rw [bind_run, iter_lst]; dsimp only
    obtain ⟨u', h1, h2, h3⟩ := parts_computes l d n [(Mail.multi nm l).val] ⟨s, b ++ [vals l]⟩ b.length (by omega) (by omega) (by omega) (by simp)
    refine ⟨u', h1.trans (by rw [visited_multi]; rfl), by simp at h2; show b.length ≤ _; omega, fun i hi => ?_⟩
    have hi : i < b.length := hi
    rw [h3 i (by simp; omega) (by omega)]
    simp [List.getElem?_append_left hi]
theorem parts_computes : ∀ (l : List Mail) (d k : Nat) (a : List Val) (u : Store Unit) (i : Nat), deeps l ≤ d → wides l < n → l.length < k → u.its[i]? = some (vals l) →
    ∃ u', forX MW (fun a part => do return a ++ (← walk MW n d part)) (.iter i) k a u = (.ok (a ++ l.flatMap visited), u') ∧ u.its.length ≤ u'.its.length ∧ ∀ j < u.its.length, j ≠ i → u'.its[j]? = u.its[j]?
  | [], d, k, a, u, i, _, _, hk, hi => by
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by simp at hk; omega⟩
    refine ⟨u, ?_, Nat.le_refl _, fun _ _ _ => rfl⟩
    unfold forX whileX; rw [bind_run, bind_run]
    rw [show MW.next (.iter i) u = (.ok none, u) from by rw [next_at, hi]; rfl]
    simp [pure_run]
  | m :: r, d, k, a, u, i, hd, hw, hk, hi => by
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by simp at hk; omega⟩
    simp only [deeps, wides] at hd hw
    have hl : i < u.its.length := by have := List.getElem?_eq_some_iff.1 hi; exact this.1
    unfold forX whileX; rw [bind_run, bind_run]
    rw [show MW.next (.iter i) u = (.ok (some m.val), { u with its := u.its.set i (vals r) }) from by rw [next_at, hi]; rfl]
    dsimp only
    obtain ⟨u1, h1, h2, h3⟩ := walk_computes m d { u with its := u.its.set i (vals r) } (by omega) (by omega)
    simp only [bind_run, h1, pure_run]
    simp only [List.length_set] at h2 h3
    obtain ⟨u2, h4, h5, h6⟩ := parts_computes r d k (a ++ visited m) u1 i (by omega) (by omega) (by simp at hk; omega) (by rw [h3 i hl]; simp [hl])
    refine ⟨u2, ?_, by omega, fun j hj hne => ?_⟩
    · unfold forX at h4; simp only [bind_run, pure_run] at h4 ⊢; rw [h4]; simp
    · rw [h6 j (by omega) hne, h3 j hj, List.getElem?_set_ne (Ne.symm hne)]
end
end

/-! ### Each once, and in order -/

mutual
theorem mem_paths : ∀ (m : Mail) (p : List Nat), p ∈ m.paths ↔ (m.at p).isSome
  | .leaf _, [] => by simp [Mail.paths, Mail.at]
  | .leaf _, _ :: _ => by simp [Mail.paths, Mail.at]
  | .multi _ l, [] => by simp [Mail.paths, Mail.at]
  | .multi nm l, i :: p => by
    simp only [Mail.paths, List.mem_cons, reduceCtorEq, false_or, mem_from l 0 (i :: p), Mail.at]
    constructor
    · rintro ⟨j, q, m, h1, h2, h3⟩; simp at h1; obtain ⟨rfl, rfl⟩ := h1; rw [h2]; exact h3
    · intro h; cases h1 : l[i]? with
      | none => rw [h1] at h; simp at h
      | some m => rw [h1] at h; exact ⟨i, p, m, by simp, h1, h⟩
theorem mem_from : ∀ (l : List Mail) (i : Nat) (p : List Nat), p ∈ pathsFrom i l ↔ ∃ j q m, p = (i + j) :: q ∧ l[j]? = some m ∧ (m.at q).isSome
  | [], i, p => by simp [pathsFrom]
  | m :: r, i, p => by
    simp only [pathsFrom, List.mem_append, List.mem_map, mem_from r (i + 1) p]
    constructor
    · rintro (⟨q, h, rfl⟩ | ⟨j, q, m', h1, h2, h3⟩)
      · exact ⟨0, q, m, rfl, rfl, (mem_paths m q).1 h⟩
      · exact ⟨j + 1, q, m', by rw [h1]; congr 1; omega, h2, h3⟩
    · rintro ⟨j, q, m', h1, h2, h3⟩
      cases j with
      | zero => simp at h2; subst h2; exact .inl ⟨q, (mem_paths m q).2 h3, h1.symm⟩
      | succ j => exact .inr ⟨j, q, m', by rw [h1]; congr 1; omega, h2, h3⟩
end
theorem from_ge {l : List Mail} {i : Nat} {p : List Nat} (h : p ∈ pathsFrom i l) : ∃ j q, p = j :: q ∧ i ≤ j := by
  obtain ⟨j, q, _, h1, _⟩ := (mem_from l i p).1 h; exact ⟨_, q, h1, by omega⟩
mutual
theorem paths_sorted : ∀ m : Mail, m.paths.Pairwise before
  | .leaf _ => by simp [Mail.paths]
  | .multi _ l => by
    simp only [Mail.paths, List.pairwise_cons]
    refine ⟨fun p h => ?_, from_sorted l 0⟩
    obtain ⟨j, q, rfl, _⟩ := from_ge h; trivial
theorem from_sorted : ∀ (l : List Mail) (i : Nat), (pathsFrom i l).Pairwise before
  | [], _ => by simp [pathsFrom]
  | m :: r, i => by
    simp only [pathsFrom, List.pairwise_append, List.pairwise_map]
    refine ⟨(paths_sorted m).imp fun h => .inr ⟨rfl, h⟩, from_sorted r (i + 1), fun p hp q hq => ?_⟩
    obtain ⟨p', _, rfl⟩ := List.mem_map.1 hp
    obtain ⟨j, q', rfl, hj⟩ := from_ge hq
    exact .inl (by omega)
end
theorem before_irrefl : ∀ p, ¬before p p
  | [] => by simp [before]
  | i :: p => by simp [before]; exact before_irrefl p
/-- For every tree of messages: `walk` gives the messages at a list of places; every place of the tree is in this list, no place is there twice, and each comes before those inside it and before those of later parts. -/
def WalkOnceInOrder : Prop := ∀ (m : Mail) (n d : Nat) (u : Store Unit), m.wide < n → m.deep ≤ d → ∃ places : List (List Nat),
  (walk MW n d m.val u).1 = .ok (places.map fun p => ((m.at p).map Mail.val).getD .none) ∧
  (∀ p, p ∈ places ↔ (m.at p).isSome) ∧ places.Nodup ∧ places.Pairwise before
theorem walkOnceInOrder_proven : WalkOnceInOrder := by
  intro m n d u hn hd
  obtain ⟨u', h, _⟩ := walk_computes n m d u hd hn
  exact ⟨m.paths, by rw [h]; rfl, mem_paths m, List.nodup_iff_pairwise_ne.2 ((paths_sorted m).imp fun {a b} (h : before a b) (e : a = b) => before_irrefl b (e ▸ h)), paths_sorted m⟩
end PyLean.CoreLibs.EmailMod

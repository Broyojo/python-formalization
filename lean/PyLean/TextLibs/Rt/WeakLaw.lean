import PyLean.TextLibs.Rt.WeakVal

/-! The operators of `WeakSet` on actual items: each is the operation of sets that its name says. -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace PyLean.TextLibs.Rt.Wk

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb PyLean.TextLibs.Ws

section
variable (weak : Nat → Bool)
/-- The items before the first one to which there is no weak reference -/
def before (l : List Nat) : List Nat := l.takeWhile weak

/-- `self -= other` takes away the items of `other` (all of them if `other` is `self`); up to the first that cannot be referred to, which is a TypeError. -/
def SubLaw (f : FO) : Prop := InPlace weak (fun a l i => i ∈ a ∧ i ∉ l) (fun a l i => i ∈ a ∧ i ∉ before weak l) f
/-- The loop over `other` comes to an answer: each item can be referred to, or all items of `self` (at least one) stand before the first that cannot, because the loop ends when it has found them all. -/
def Sees (a l : List Nat) : Prop := l.all weak = true ∨ (a ≠ [] ∧ ∀ i ∈ a, i ∈ before weak l)
/-- `self &= other` keeps the items that are in both. If the loop meets an item that cannot be referred to, it is a TypeError and all stay. -/
def AndLaw (f : FO) : Prop := ∀ (s : St) (n x : Nat) (o : O), Ok weak s n → x < s.top → Operand s n o →
  let r := f n (.ws x) o s
  (Sees weak (members s x) (gives s o) → r.1 = .ok (.ws x) ∧ ∀ i, i ∈ members r.2 x ↔ i ∈ members s x ∧ i ∈ gives s o) ∧ (¬Sees weak (members s x) (gives s o) → r.1 = .error noRef ∧ members r.2 x = members s x) ∧ (members r.2 x).Nodup ∧ Kept s r.2 [s.dat x]
/-- `self ^= other` keeps and takes the items that are in one of the two only; at a TypeError all stay. -/
def XorLaw (f : FO) : Prop := InPlace weak (fun a l i => ¬(i ∈ a ↔ i ∈ l)) (fun a _ i => i ∈ a) f
/-- `<=` is whether each item of `self` is in `other`; a TypeError if the loop meets an item that cannot be referred to. -/
def LeLaw (f : FO) : Prop := ∀ (s : St) (n x : Nat) (o : O), Ok weak s n → x < s.top → Operand s n o →
  let r := f n (.ws x) o s
  (Sees weak (members s x) (gives s o) → ∃ b, r.1 = .ok (.bool b) ∧ (b = true ↔ ∀ i ∈ members s x, i ∈ gives s o)) ∧ (¬Sees weak (members s x) (gives s o) → r.1 = .error noRef) ∧ Kept s r.2 []
/-- `<` is whether each item of `self` is in `other` and one of `other` is not in `self`; `>` is that turned round. -/
def LtLaw (f : FO) : Prop := Compare weak (fun a l => (∀ i ∈ a, i ∈ l) ∧ ∃ i ∈ l, i ∉ a) f
def GtLaw (f : FO) : Prop := Compare weak (fun a l => (∀ i ∈ l, i ∈ a) ∧ ∃ i ∈ a, i ∉ l) f
/-- `issuperset` looks at the items of `other` in their order: the first that is not in `self` gives False, or TypeError if it cannot be referred to; if there is none it is True. -/
def GeLaw (f : FO) : Prop := ∀ (s : St) (n x : Nat) (o : O), Ok weak s n → x < s.top → Operand s n o →
  let r := f n (.ws x) o s
  r.1 = (match (gives s o).find? (fun i => i ∉ members s x) with | none => .ok (.bool true) | some i => if weak i = true then .ok (.bool false) else .error noRef) ∧ Kept s r.2 []
/-- `==` is whether both WeakSets have the same items; for another iterable it is NotImplemented. -/
def EqLaw (f : FO) : Prop := ∀ (s : St) (n x : Nat) (o : O), Ok weak s n → x < s.top → Operand s n o →
  let r := f n (.ws x) o s
  (∀ j, o = .ws j → ∃ b, r.1 = .ok (.bool b) ∧ (b = true ↔ ∀ i, i ∈ members s x ↔ i ∈ members s j)) ∧ (∀ l, o = .lst l → r = (.ok .notImplemented, s)) ∧ Kept s r.2 []
/-- `intersection` is a new WeakSet with the items that are in both; an item to which there is no weak reference is in no WeakSet. -/
def InterLaw (f : FO) : Prop := Fresh weak (fun _ => true) (fun a l i => i ∈ a ∧ i ∈ l) f
/-- `union` is a new WeakSet with the items of both. -/
def UnionLaw (f : FO) : Prop := Fresh weak (fun l => l.all weak) (fun a l i => i ∈ a ∨ i ∈ l) f
/-- `isdisjoint` is whether no item is in both. -/
def DisjointLaw (f : Nat → O → O → Mk Bool) : Prop := ∀ (s : St) (n x : Nat) (o : O), Ok weak s n → x < s.top → Operand s n o →
  let r := f n (.ws x) o s
  (∃ b, r.1 = .ok b ∧ (b = true ↔ ∀ i, ¬(i ∈ members s x ∧ i ∈ gives s o))) ∧ Kept s r.2 []

variable {weak}
theorem gives_weak {s : St} {n x : Nat} (h : Ok weak s n) (hx : x < s.top) : (gives s (.ws x)).all weak = true := List.all_eq_true.2 (h.weak x hx)
theorem kept_self {s s' : St} {k : Nat} {a : List Nat} (h1 : s'.sets = upd s.sets k a) (h2 : s'.dat = s.dat) : Kept s s' [k] :=
  ⟨fun j _ => by rw [h2], fun m _ hm => by rw [h1]; simp at hm; simp [upd, hm]⟩
theorem kept_new {s s' : St} {k : Nat} {a : List Nat} (hk : s.top ≤ k) (h1 : s'.sets = upd s.sets k a) (h2 : s'.dat = s.dat) : Kept s s' [] :=
  ⟨fun j _ => by rw [h2], fun m hm _ => by rw [h1]; simp [upd, show m ≠ k by omega]⟩

theorem same_ws {x : Nat} {o : O} : (w2 weak n).same (.ws x) o = true ↔ O.ws x = o := same_iff _ _
/-- `self.data.clear()` for `other is self` -/
theorem clear_run (n x : Nat) (s : St) (method gen : String) (b : Bool) : orClear (w2 weak n) method gen b (.ws x) (.ws x) s = (.ok (.ws x), { s with sets := upd s.sets (s.dat x) [] }) := by
  unfold orClear; rw [if_pos (same_ws.2 rfl)]; rfl
theorem genRefs_eq (n : Nat) (a : List O) : call2 weak n genRefs a = pure (.gen genRefs a) := rfl
theorem genRem_eq (n : Nat) (a : List O) : call2 weak n genRem a = pure (.gen genRem a) := rfl

theorem sub_proven : SubLaw weak (isub weak) := by
  intro s n x o hs hx ho
  dsimp only [isub]
  by_cases hxo : O.ws x = o
  · subst hxo; rw [clear_run, gives_weak hs hx]
    refine ⟨rfl, fun i => ?_, ?_, kept_self rfl rfl⟩ <;> simp [members, upd, gives]
  · unfold orClear; rw [if_neg (fun h => hxo (same_ws.1 h)), bind_run, if_neg (by decide), withRefs_run weak ho x _ (fun _ => []) genRefs [] (genRefs_eq n)]
    obtain ⟨s', e, h1, h2, h3⟩ := drain_does weak (g := .gen genRefs [.it s.top]) (j := s.top) (.inl rfl) (s.dat x) n discard (begun s o) (by rw [begun_its]; exact gives_len weak hs ho)
    rw [begun_its] at e h1; have e4 : (begun s o).sets = s.sets := rfl
    rw [e4, fold_ref] at e h1
    have : call2 weak n "_.difference_update(_)" [.set (s.dat x), .gen genRefs [.it s.top]] (begun s o) = (match (if (gives s o).all weak = true then (.ok () : Except PyExc Unit) else .error noRef) with | .ok _ => .ok O.none | .error e => .error e, s') := by
      show ((drain weak n (intoSet (s.dat x) discard) (.gen genRefs [.it s.top]) >>= fun _ => (pure O.none : Mk O)) (begun s o)) = _
      rw [bind_run, e]; rcases Bool.eq_false_or_eq_true ((gives s o).all weak) with ha | ha <;> rw [ha] <;> rfl
    rw [this]
    have k := kept_self h1 h2
    have hd : members s' x = _ := (congrArg s'.sets (congrFun h2 x)).trans ((congrFun h1 (s.dat x)).trans (if_pos rfl))
    by_cases ha : (gives s o).all weak = true
    · simp only [ha, if_true] at hd ⊢
      refine ⟨by first | trivial | rfl, fun i => ?_, ?_, k⟩
      · show i ∈ members s' x ↔ _; rw [hd]; exact (discards _ _).1 i
      · show (members s' x).Nodup; rw [hd]; exact (discards _ _).2 (hs.once x hx)
    · simp only [ha, if_false, Bool.false_eq_true] at hd ⊢
      refine ⟨by first | trivial | rfl, fun i => ?_, ?_, k⟩
      · show i ∈ members s' x ↔ _; rw [hd]; exact (discards _ _).1 i
      · show (members s' x).Nodup; rw [hd]; exact (discards _ _).2 (hs.once x hx)
/-- What a set method that takes first all items of the generator into a new set `t` then does -/
theorem collected {s : St} {n : Nat} {o : O} (hs : Ok weak s n) (ho : Operand s n o) {g : O} (hg : RefGen g s.top) (K : Nat → Mk O) :
    ∃ s', (collect weak n g >>= K) (begun s o) = (if (gives s o).all weak = true then K (s.top + 1) s' else (.error noRef, s')) ∧ (∃ t, s'.sets = upd s.sets (s.top + 1) t ∧ t.Nodup ∧ ((gives s o).all weak = true → ∀ i, i ∈ t ↔ i ∈ gives s o)) ∧ s'.dat = s.dat ∧ s'.top = s.top + 2 := by
  obtain ⟨s', e, h1, h2, h3⟩ := collect_run weak hg n (begun s o) (by rw [begun_its]; exact gives_len weak hs ho)
  rw [begun_its, fold_ref] at e h1
  refine ⟨s', ?_, ⟨_, h1, ?_, ?_⟩, h2, h3⟩
  · rw [bind_run, e]; rcases Bool.eq_false_or_eq_true ((gives s o).all weak) with ha | ha <;> rw [ha] <;> rfl
  · split <;> exact (inserts _ _).2 List.nodup_nil
  · intro ha i; rw [if_pos ha, (inserts _ _).1]; simp
theorem fresh_at {s s' : St} {t : List Nat} (h : s'.sets = upd s.sets (s.top + 1) t) : s'.sets (s.top + 1) = t ∧ ∀ k, k < s.top → s'.sets k = s.sets k := by
  rw [h]; exact ⟨by simp [upd], fun k hk => by simp [upd, show k ≠ s.top + 1 by omega]⟩
/-- An operator that changes `data` to `F data items` when it has all items -/
theorem inPlace_of {P : List Nat → List Nat → Nat → Prop} {F : List Nat → List Nat → List Nat} (hF : ∀ a t, t.Nodup → a.Nodup → (F a t).Nodup) (hP : ∀ a t l i, t.Nodup → (∀ i, i ∈ t ↔ i ∈ l) → (i ∈ F a t ↔ P a l i))
    {s : St} {n x : Nat} {o : O} (hs : Ok weak s n) (hx : x < s.top) (ho : Operand s n o) {m : Mk O} {g : O} (hg : RefGen g s.top)
    (hm : m s = ((do let t ← collect weak n g; let l ← setOf t; change (s.dat x) (F · l); return O.none : Mk O) >>= fun _ => (pure (.ws x) : Mk O)) (begun s o)) :
    let r := m s
    r.1 = (if (gives s o).all weak = true then .ok (.ws x) else .error noRef) ∧ (∀ i, i ∈ members r.2 x ↔ if (gives s o).all weak = true then P (members s x) (gives s o) i else i ∈ members s x) ∧ (members r.2 x).Nodup ∧ Kept s r.2 [s.dat x] := by
  obtain ⟨s', e, ⟨t, h1, ht, h4⟩, h2, h3⟩ := collected hs ho hg fun t => do let l ← setOf t; change (s.dat x) (F · l); return O.none
  obtain ⟨f1, f2⟩ := fresh_at h1
  dsimp only; rw [hm, bind_run, e]
  have hd : s'.dat x = s.dat x := congrFun h2 x
  have hb := hs.below x hx
  by_cases ha : (gives s o).all weak = true
  · simp only [if_pos ha]
    have hr : ((setOf (s.top + 1) >>= fun l => (change (s.dat x) (F · l) >>= fun _ => (pure O.none : Mk O))) : Mk O) s' = (.ok .none, { s' with sets := upd s'.sets (s.dat x) (F (s.sets (s.dat x)) t) }) := by
      show (_, { s' with sets := upd s'.sets (s.dat x) (F (s'.sets (s.dat x)) (s'.sets (s.top + 1))) }) = _; rw [f1, f2 _ hb]
    rw [hr]; dsimp only
    have hm : members { s' with sets := upd s'.sets (s.dat x) (F (s.sets (s.dat x)) t) } x = F (members s x) t := by show upd _ _ _ (s'.dat x) = _; rw [hd]; exact if_pos rfl
    refine ⟨by first | trivial | rfl, fun i => by show i ∈ members { s' with sets := upd s'.sets (s.dat x) (F (s.sets (s.dat x)) t) } x ↔ _; rw [hm]; exact hP _ _ _ i ht (h4 ha), by show (members { s' with sets := upd s'.sets (s.dat x) (F (s.sets (s.dat x)) t) } x).Nodup; rw [hm]; exact hF _ _ ht (hs.once x hx), ⟨fun j _ => congrFun h2 j, fun k hk hk2 => ?_⟩⟩
    simp at hk2; show upd _ _ _ k = _; simp only [upd, hk2, if_false]; exact f2 k hk
  · simp only [if_neg ha]
    have hm : members s' x = members s x := by show s'.sets (s'.dat x) = _; rw [hd]; exact f2 _ hb
    exact ⟨by first | trivial | rfl, fun i => by rw [hm], by rw [hm]; exact hs.once x hx, ⟨fun j _ => congrFun h2 j, fun k hk _ => f2 k hk⟩⟩
theorem xor_proven : XorLaw weak (ixor weak) := by
  intro s n x o hs hx ho
  by_cases hxo : O.ws x = o
  · subst hxo; dsimp only [ixor]; rw [clear_run, gives_weak hs hx]
    refine ⟨rfl, fun i => ?_, ?_, kept_self rfl rfl⟩ <;> simp [members, upd, gives]
  · refine inPlace_of (P := fun a l i => ¬(i ∈ a ↔ i ∈ l)) (F := fun a t => t.foldl (fun a i => toggle i a) a) (fun a t h h2 => (toggles t a h).2 h2) (fun a t l i h h2 => by rw [(toggles t a h).1, h2]) hs hx ho (g := .gen genRem [.it s.top, .ws x]) (.inr (.inl ⟨x, rfl⟩)) ?_
    unfold ixor orClear; rw [if_neg (fun h => hxo (same_ws.1 h)), bind_run, if_pos rfl, withRefs_run weak ho x _ (fun _ => []) genRem [.ws x] (genRem_eq n)]; rfl

/-! ### Comparisons -/

theorem sub_iff (a b : List Nat) : sub a b = true ↔ ∀ i ∈ a, i ∈ b := by simp [sub, List.all_eq_true]
theorem len_le {a b : List Nat} (h : a.Nodup) (h2 : ∀ i ∈ a, i ∈ b) : a.length ≤ b.length := PyLean.CoreLibs.Misc.Graphlib.nodup_length_le a b h h2
/-- A set of the same size or more has all if it is in the other. -/
theorem back {a b : List Nat} (h : a.Nodup) (hb : b.Nodup) (h2 : ∀ i ∈ a, i ∈ b) (hl : b.length ≤ a.length) : ∀ i ∈ b, i ∈ a := by
  intro i hi; by_cases e : i ∈ a
  · exact e
  · have := len_le (a := i :: a) (b := b) (List.nodup_cons.2 ⟨e, h⟩) (fun j hj => by rcases List.mem_cons.1 hj with rfl | hj; exact hi; exact h2 j hj)
    simp at this; omega
theorem lt_iff {a b : List Nat} (h : a.Nodup) (hb : b.Nodup) : (decide (a.length < b.length) && sub a b) = true ↔ (∀ i ∈ a, i ∈ b) ∧ ∃ i ∈ b, i ∉ a := by
  rw [Bool.and_eq_true, decide_eq_true_eq, sub_iff]
  refine ⟨fun ⟨hl, h2⟩ => ⟨h2, ?_⟩, fun ⟨h2, i, hi, hn⟩ => ⟨Classical.byContradiction fun hl => hn (back h hb h2 (by omega) i hi), h2⟩⟩
  exact Classical.byContradiction fun hn => by
    have := len_le hb fun i hi => Classical.byContradiction fun e => hn ⟨i, hi, e⟩
    omega
theorem eq_iff {a b : List Nat} (h : a.Nodup) (hb : b.Nodup) : (decide (a.length = b.length) && sub a b) = true ↔ ∀ i, i ∈ a ↔ i ∈ b := by
  rw [Bool.and_eq_true, decide_eq_true_eq, sub_iff]
  refine ⟨fun ⟨hl, h2⟩ i => ⟨h2 i, back h hb h2 (by omega) i⟩, fun h2 => ⟨?_, fun i => (h2 i).1⟩⟩
  have := len_le h fun i => (h2 i).1; have := len_le hb fun i => (h2 i).2; omega
/-- A comparison that is `F data items` when it has all items -/
theorem compare_of {P : List Nat → List Nat → Prop} {F : List Nat → List Nat → Bool} (hP : ∀ a t l, a.Nodup → t.Nodup → (∀ i, i ∈ t ↔ i ∈ l) → (F a t = true ↔ P a l))
    {s : St} {n x : Nat} {o : O} (hs : Ok weak s n) (hx : x < s.top) (ho : Operand s n o) {m : Mk O} {g : O} (hg : RefGen g s.top)
    (hm : m s = (do let t ← collect weak n g; return O.bool (F (← setOf (s.dat x)) (← setOf t)) : Mk O) (begun s o)) :
    let r := m s
    (if (gives s o).all weak = true then ∃ b, r.1 = .ok (.bool b) ∧ (b = true ↔ P (members s x) (gives s o)) else r.1 = .error noRef) ∧ Kept s r.2 [] := by
  obtain ⟨s', e, ⟨t, h1, ht, h4⟩, h2, h3⟩ := collected hs ho hg fun t => do return O.bool (F (← setOf (s.dat x)) (← setOf t))
  obtain ⟨f1, f2⟩ := fresh_at h1
  dsimp only; rw [hm, e]
  have k : Kept s s' [] := ⟨fun j _ => congrFun h2 j, fun k hk _ => f2 k hk⟩
  by_cases ha : (gives s o).all weak = true
  · simp only [if_pos ha]
    refine ⟨⟨_, rfl, ?_⟩, k⟩
    show F (s'.sets (s.dat x)) (s'.sets (s.top + 1)) = true ↔ _
    rw [f1, f2 _ (hs.below x hx)]; exact hP _ _ _ (hs.once x hx) ht (h4 ha)
  · simp only [if_neg ha]; exact ⟨by first | trivial | rfl, k⟩

/-! ### The loop that ends when all are found: `&=` and `issubset` -/

def meetG (weak : Nat → Bool) (A : List Nat) (i : Nat) (b : List Nat) : Except PyExc Unit × List Nat :=
  if weak i = true then if i ∈ A then (if (insert i b).length ≥ A.length then .error stop else .ok (), insert i b) else (.ok (), b) else (.error noRef, b)
theorem before_cons {i : Nat} (l : List Nat) (h : weak i = true) : before weak (i :: l) = i :: before weak l := by simp [before, h]
theorem fold_meet {A : List Nat} (hA : A.Nodup) : ∀ (l b : List Nat), b.Nodup → (∀ i ∈ b, i ∈ A) → (b.length < A.length ∨ A = []) →
    let r := fold (meetG weak A) l b
    r.2.Nodup ∧ ((r.1 = .ok () ∧ l.all weak = true ∧ ∀ i, i ∈ r.2 ↔ i ∈ b ∨ (i ∈ l ∧ i ∈ A)) ∨ (r.1 = .error stop ∧ A ≠ [] ∧ (∀ i ∈ A, i ∈ b ∨ i ∈ before weak l) ∧ ∀ i, i ∈ r.2 ↔ i ∈ A) ∨ (r.1 = .error noRef ∧ l.all weak = false ∧ (A ≠ [] → ∃ i ∈ A, i ∉ b ∧ i ∉ before weak l)))
  | [], b, hb, h, _ => ⟨hb, .inl ⟨rfl, rfl, fun i => by simp [fold]⟩⟩
  | i :: l, b, hb, h, hl => by
    have free : ∀ c : List Nat, c.length < A.length → ∃ j ∈ A, j ∉ c := fun c hc => Classical.byContradiction fun hn => by
      have := len_le hA (b := c) fun j hj => Classical.byContradiction fun e => hn ⟨j, hj, e⟩
      omega
    by_cases w : weak i = true
    · by_cases ha : i ∈ A
      · have hne : A ≠ [] := List.ne_nil_of_mem ha
        have sub' : ∀ j ∈ insert i b, j ∈ A := fun j hj => ((mem_insert i j b).1 hj).elim (h j) fun e => e ▸ ha
        by_cases hs : (insert i b).length ≥ A.length
        · have e : fold (meetG weak A) (i :: l) b = (.error stop, insert i b) := by unfold fold meetG; rw [if_pos w, if_pos ha, if_pos hs]
          have bk := back (insert_nodup hb) hA sub' hs
          rw [e]; refine ⟨insert_nodup hb, .inr (.inl ⟨rfl, hne, fun j hj => ?_, fun j => ⟨sub' j, bk j⟩⟩)⟩
          rw [before_cons l w]; exact ((mem_insert i j b).1 (bk j hj)).imp id fun e => by simp [e]
        · have e : fold (meetG weak A) (i :: l) b = fold (meetG weak A) l (insert i b) := by rw [fold]; unfold meetG; rw [if_pos w, if_pos ha, if_neg hs]
          rw [e]; obtain ⟨n, c⟩ := fold_meet hA l (insert i b) (insert_nodup hb) sub' (.inl (by omega))
          refine ⟨n, ?_⟩
          rcases c with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3⟩
          · refine .inl ⟨e1, by simp [w, List.all_eq_true.1 e2]; exact List.all_eq_true.1 e2, fun j => ?_⟩
            rw [e3, mem_insert, List.mem_cons]; constructor
            · rintro ((h | h) | h); exact .inl h; exact .inr ⟨.inl h, h ▸ ha⟩; exact .inr ⟨.inr h.1, h.2⟩
            · rintro (h | ⟨h | h, h2⟩); exact .inl (.inl h); exact .inl (.inr h); exact .inr ⟨h, h2⟩
          · refine .inr (.inl ⟨e1, e2, fun j hj => ?_, e4⟩)
            rw [before_cons l w, List.mem_cons]; rcases e3 j hj with h | h
            · exact ((mem_insert i j b).1 h).imp id .inl
            · exact .inr (.inr h)
          · refine .inr (.inr ⟨e1, by simp [w]; simpa using e2, fun hn => ?_⟩)
            obtain ⟨j, h1, h2, h3⟩ := e3 hn
            rw [mem_insert] at h2
            exact ⟨j, h1, fun h => h2 (.inl h), by rw [before_cons l w, List.mem_cons]; rintro (h | h); exact h2 (.inr h); exact h3 h⟩
      · have e : fold (meetG weak A) (i :: l) b = fold (meetG weak A) l b := by rw [fold]; unfold meetG; rw [if_pos w, if_neg ha]
        rw [e]; obtain ⟨n, c⟩ := fold_meet hA l b hb h hl
        refine ⟨n, ?_⟩
        rcases c with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3⟩
        · refine .inl ⟨e1, by simp [w]; exact List.all_eq_true.1 e2, fun j => ?_⟩
          rw [e3, List.mem_cons]; constructor
          · rintro (h | h); exact .inl h; exact .inr ⟨.inr h.1, h.2⟩
          · rintro (h | ⟨h | h, h2⟩); exact .inl h; exact absurd (h ▸ h2) ha; exact .inr ⟨h, h2⟩
        · exact .inr (.inl ⟨e1, e2, fun j hj => (e3 j hj).imp id fun h => by rw [before_cons l w]; exact .tail _ h, e4⟩)
        · refine .inr (.inr ⟨e1, by simp [w]; simpa using e2, fun hn => ?_⟩)
          obtain ⟨j, h1, h2, h3⟩ := e3 hn
          exact ⟨j, h1, h2, by rw [before_cons l w, List.mem_cons]; rintro (h | h); exact ha (h ▸ h1); exact h3 h⟩
    · have e : fold (meetG weak A) (i :: l) b = (.error noRef, b) := by unfold fold meetG; rw [if_neg w]
      rw [e]; refine ⟨hb, .inr (.inr ⟨rfl, by simp [w], fun hn => ?_⟩)⟩
      obtain ⟨j, h1, h2⟩ := free b (hl.resolve_right hn)
      exact ⟨j, h1, h2, by simp [before, w]⟩
def meets (k t : Nat) : O → Mk Unit := fun r => match r with
  | .ref i => do if i ∈ (← setOf k) then (do change t (insert i); if (← setOf t).length ≥ (← setOf k).length then raise stop else pure ()) else pure ()
  | _ => unmodelled
/-- `set_intersection(data, generator)`: the new set has the items of both if the loop comes to an answer. -/
theorem meet_run {s : St} {n x : Nat} {o : O} (hs : Ok weak s n) (hx : x < s.top) (ho : Operand s n o) :
    ∃ s' t, s'.sets = upd s.sets (s.top + 1) t ∧ s'.dat = s.dat ∧ t.Nodup ∧ ((Sees weak (members s x) (gives s o) ∧ meet weak n (s.dat x) (.gen genRefs [.it s.top]) (begun s o) = (.ok (s.top + 1), s') ∧ ∀ i, i ∈ t ↔ i ∈ members s x ∧ i ∈ gives s o) ∨
      (¬Sees weak (members s x) (gives s o) ∧ meet weak n (s.dat x) (.gen genRefs [.it s.top]) (begun s o) = (.error noRef, s'))) := by
  have hb := hs.below x hx
  let s1 : St := { begun s o with sets := upd s.sets (s.top + 1) [], top := s.top + 2 }
  have z : s1.sets (s.top + 1) = [] := by simp [s1, upd]
  obtain ⟨s', e, h1, h2, h3⟩ := loop (W := w1 weak) (body := fun (_ : Unit) i => do meets (s.dat x) (s.top + 1) (← (w1 weak).call "ref(_)" [i])) rfl (s.top + 1) s.top s1.sets s1.dat (s.top + 1) (G := meetG weak (members s x)) (fun i t _ hS _ => by
      have e2 : t.sets (s.dat x) = members s x := by rw [hS _ (by omega) (by omega)]; simp [s1, upd, members, show s.dat x ≠ s.top + 1 by omega]
      have e3 : ∀ v, upd t.sets (s.top + 1) v (s.dat x) = members s x := fun v => by simp only [upd, show s.dat x ≠ s.top + 1 by omega, if_false]; exact e2
      show ((refO weak i >>= meets (s.dat x) (s.top + 1)) : Mk Unit) t = _
      unfold refO meetG; rw [bind_run]; by_cases w : weak i = true
      · rw [if_pos w, if_pos w]
        show (if i ∈ t.sets (s.dat x) then (change (s.top + 1) (insert i) >>= fun _ => (setOf (s.top + 1) >>= fun a => setOf (s.dat x) >>= fun b => if a.length ≥ b.length then raise stop else pure ())) else pure () : Mk Unit) t = _
        rw [e2]; by_cases ha : i ∈ members s x
        · rw [if_pos ha, if_pos ha]
          show (if (upd t.sets (s.top + 1) (insert i (t.sets (s.top + 1))) (s.top + 1)).length ≥ (upd t.sets (s.top + 1) (insert i (t.sets (s.top + 1))) (s.dat x)).length then raise stop else pure () : Mk Unit) { t with sets := upd t.sets (s.top + 1) (insert i (t.sets (s.top + 1))) } = _
          rw [e3, show ∀ v, upd t.sets (s.top + 1) v (s.top + 1) = v from fun v => if_pos rfl]; dsimp only; split <;> rfl
        · rw [if_neg ha, if_neg ha]; dsimp only; rw [noChange]; rfl
      · rw [if_neg w, if_neg w]; dsimp only; rw [noChange]; rfl) (gives s o) n s1 (gives_len weak hs ho) (begun_its s o) rfl (fun _ _ _ => rfl) (by show s.top + 1 ≤ s.top + 2; omega)
  rw [z] at e h1
  have h1 : s'.sets = upd s.sets (s.top + 1) (fold (meetG weak (members s x)) (gives s o) []).2 := by rw [h1]; funext m; simp only [s1, upd]; split <;> rfl
  obtain ⟨nd, c⟩ := fold_meet (weak := weak) (A := members s x) (hs.once x hx) (gives s o) [] List.nodup_nil (by simp) (by
    cases members s x with | nil => exact .inr rfl | cons a b => left; simp)
  have hm : meet weak n (s.dat x) (.gen genRefs [.it s.top]) (begun s o) = (match (fold (meetG weak (members s x)) (gives s o) []).1 with | .ok _ => (.ok (s.top + 1), s') | .error e => if e = stop then (.ok (s.top + 1), s') else (.error e, s')) := by
    show (tryX (forX (w1 weak) (fun (_ : Unit) i => do meets (s.dat x) (s.top + 1) (← (w1 weak).call "ref(_)" [i])) (.it s.top) n ()) (fun e => if e = stop then some (pure ()) else Option.none) >>= fun _ => (pure (s.top + 1) : Mk Nat)) s1 = _
    rw [bind_run]; unfold tryX; rw [e]
    cases (fold (meetG weak (members s x)) (gives s o) []).1 with
    | ok a => rfl
    | error e => dsimp only; by_cases h : e = stop <;> simp only [h, if_true, if_false] <;> rfl
  refine ⟨s', _, h1, h2, nd, ?_⟩
  have bw : ∀ i ∈ before weak (gives s o), i ∈ gives s o := fun i hi => (List.takeWhile_sublist _).mem hi
  rcases c with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3⟩
  · exact .inl ⟨.inl e2, by rw [hm, e1], fun i => by rw [e3]; simp [and_comm]⟩
  · have e3 : ∀ i ∈ members s x, i ∈ before weak (gives s o) := fun i hi => (e3 i hi).resolve_left (by simp)
    exact .inl ⟨.inr ⟨e2, e3⟩, by rw [hm, e1]; exact if_pos rfl, fun i => by rw [e4]; exact ⟨fun h => ⟨h, bw i (e3 i h)⟩, fun h => h.1⟩⟩
  · refine .inr ⟨?_, by rw [hm, e1]; exact if_neg (by decide)⟩
    rintro (h | ⟨h, h'⟩)
    · rw [h] at e2; exact absurd e2 (by decide)
    · obtain ⟨j, j1, _, j3⟩ := e3 h; exact j3 (h' j j1)
theorem and_proven : AndLaw weak (iandV weak) := by
  intro s n x o hs hx ho
  have hb := hs.below x hx
  obtain ⟨s', t, h1, h2, nd, c⟩ := meet_run (weak := weak) hs hx ho
  obtain ⟨f1, f2⟩ := fresh_at h1
  have hd : s'.dat x = s.dat x := congrFun h2 x
  have hr : iandV weak n (.ws x) o s = ((meet weak n (s.dat x) (.gen genRefs [.it s.top]) >>= fun t => setOf t >>= fun l => change (s.dat x) (fun _ => l) >>= fun _ => (pure (O.ws x) : Mk O)) : Mk O) (begun s o) := by
    unfold iandV iand; rw [bind_run, withRefs_run weak ho x _ (fun _ => []) genRefs [] (genRefs_eq n)]
    rw [show call2 weak n "_.intersection_update(_)" [.set (s.dat x), .gen genRefs [.it s.top]] (begun s o) = (meet weak n (s.dat x) (.gen genRefs [.it s.top]) >>= fun t => setOf t >>= fun l => change (s.dat x) (fun _ => l) >>= fun _ => (pure O.none : Mk O)) (begun s o) from rfl, bind_run, bind_run]; rcases meet weak n (s.dat x) (.gen genRefs [.it s.top]) (begun s o) with ⟨_ | _, _⟩ <;> rfl
  dsimp only; rw [hr, bind_run]
  rcases c with ⟨h, e, ht⟩ | ⟨h, e⟩ <;> rw [e]
  · have hm : members { s' with sets := upd s'.sets (s.dat x) t } x = t := by show upd _ _ _ (s'.dat x) = _; rw [hd]; exact if_pos rfl
    have e2 : ((setOf (s.top + 1) >>= fun l => change (s.dat x) (fun _ => l) >>= fun _ => (pure (O.ws x) : Mk O)) : Mk O) s' = (.ok (.ws x), { s' with sets := upd s'.sets (s.dat x) t }) := by
      show (_, { s' with sets := upd s'.sets (s.dat x) (s'.sets (s.top + 1)) }) = _; rw [f1]
    dsimp only; rw [e2]
    refine ⟨fun _ => ⟨rfl, fun i => by rw [show members _ x = t from hm]; exact ht i⟩, fun h' => absurd h h', by rw [show members _ x = t from hm]; exact nd, ⟨fun j _ => congrFun h2 j, fun k hk hk2 => ?_⟩⟩
    simp at hk2; show upd _ _ _ k = _; simp only [upd, hk2, if_false]; exact f2 k hk
  · have hm : members s' x = members s x := by show s'.sets (s'.dat x) = _; rw [hd]; exact f2 _ hb
    exact ⟨fun h' => absurd h' h, fun _ => ⟨rfl, hm⟩, by rw [show members _ x = _ from hm]; exact hs.once x hx, ⟨fun j _ => congrFun h2 j, fun k hk _ => f2 k hk⟩⟩
theorem le_proven : LeLaw weak (le weak) := by
  intro s n x o hs hx ho
  obtain ⟨s', t, h1, h2, nd, c⟩ := meet_run (weak := weak) hs hx ho
  obtain ⟨f1, f2⟩ := fresh_at h1
  have k : Kept s s' [] := ⟨fun j _ => congrFun h2 j, fun k hk _ => f2 k hk⟩
  dsimp only [le]; rw [withRefs_run weak ho x _ (fun _ => []) genRefs [] (genRefs_eq n)]
  have hr : call2 weak n "_.issubset(_)" [.set (s.dat x), .gen genRefs [.it s.top]] (begun s o) = (meet weak n (s.dat x) (.gen genRefs [.it s.top]) >>= fun t => setOf t >>= fun l => setOf (s.dat x) >>= fun a => (pure (.bool (decide (l.length = a.length))) : Mk O)) (begun s o) := rfl
  rw [hr, bind_run]
  rcases c with ⟨h, e, ht⟩ | ⟨h, e⟩ <;> rw [e]
  · have e2 : ((setOf (s.top + 1) >>= fun l => setOf (s.dat x) >>= fun a => (pure (.bool (decide (l.length = a.length))) : Mk O)) : Mk O) s' = (.ok (.bool (decide (t.length = (members s x).length))), s') := by
      show ((.ok (.bool (decide ((s'.sets (s.top + 1)).length = (s'.sets (s.dat x)).length))), s') : Except PyExc O × St) = _; rw [f1, f2 _ (hs.below x hx)]; rfl
    dsimp only; rw [e2]
    refine ⟨fun _ => ⟨_, rfl, ?_⟩, fun h' => absurd h h', k⟩
    rw [decide_eq_true_eq]; constructor
    · intro hl i hi; exact ((ht i).1 (back nd (hs.once x hx) (fun j hj => ((ht j).1 hj).1) (by rw [hl]; exact Nat.le_refl _) i hi)).2
    · intro h; exact Nat.le_antisymm (len_le nd fun j hj => ((ht j).1 hj).1) (len_le (hs.once x hx) fun j hj => (ht j).2 ⟨hj, h j hj⟩)
  · exact ⟨fun h' => absurd h' h, fun _ => rfl, k⟩
/-- `data op set(map(ref, other))` -/
theorem order_run {s : St} {n : Nat} {o : O} (ho : Operand s n o) (x : Nat) (op : String) (F : List Nat → List Nat → Bool) (hF : ∀ a b, cmp op a b = some (F a b)) (hop : ∀ a b, call2 weak n op [.set a, .set b] = (do match cmp op (← setOf a) (← setOf b) with | some b => return .bool b | Option.none => unmodelled : Mk O)) :
    order (w2 weak n) op (.ws x) o s = (do let t ← collect weak n (.gen "map(ref, _)" [.it s.top]); return O.bool (F (← setOf (s.dat x)) (← setOf t)) : Mk O) (begun s o) := by
  unfold order; rw [bind_run]
  show (((iterO o >>= fun it => (pure (O.gen "map(ref, _)" [it]) : Mk O)) >>= fun g => (collect weak n g >>= fun t => (pure (O.set t) : Mk O)) >>= fun q => call2 weak n op [.set (s.dat x), q]) : Mk O) s = _
  rw [bind_run, bind_run, iter_gives ho]; dsimp only
  show ((collect weak n (.gen "map(ref, _)" [.it s.top]) >>= fun t => (pure (O.set t) : Mk O)) >>= fun q => call2 weak n op [.set (s.dat x), q]) (begun s o) = _
  rw [bind_run, bind_run, bind_run]
  rcases collect weak n (.gen "map(ref, _)" [.it s.top]) (begun s o) with ⟨e | t, s1⟩
  · rfl
  · show call2 weak n op [.set (s.dat x), .set t] s1 = _
    rw [hop]; show (match cmp op (s1.sets (s.dat x)) (s1.sets t) with | some b => _ | Option.none => _ : Mk O) s1 = _; rw [hF]; rfl
theorem lt_proven : LtLaw weak (lt weak) := by
  intro s n x o hs hx ho
  refine compare_of (P := fun a l => (∀ i ∈ a, i ∈ l) ∧ ∃ i ∈ l, i ∉ a) (F := fun a b => decide (a.length < b.length) && sub a b) (fun a t l h1 h2 h => by rw [lt_iff h1 h2]; simp [h]) hs hx ho (g := .gen "map(ref, _)" [.it s.top]) (.inr (.inr rfl)) ?_
  exact order_run ho x _ _ (fun _ _ => rfl) (fun _ _ => rfl)
theorem gt_proven : GtLaw weak (gt weak) := by
  intro s n x o hs hx ho
  refine compare_of (P := fun a l => (∀ i ∈ l, i ∈ a) ∧ ∃ i ∈ a, i ∉ l) (F := fun a b => decide (b.length < a.length) && sub b a) (fun a t l h1 h2 h => by rw [lt_iff h2 h1]; simp [h]) hs hx ho (g := .gen "map(ref, _)" [.it s.top]) (.inr (.inr rfl)) ?_
  exact order_run ho x _ _ (fun _ _ => rfl) (fun _ _ => rfl)
theorem eq_proven : EqLaw weak (eqV weak) := by
  intro s n x o hs hx ho
  dsimp only
  rcases ho with ⟨j, rfl, hj⟩ | ⟨l, rfl, hl⟩
  · have ho : Operand s n (.ws j) := .inl ⟨j, rfl, hj⟩
    have h := compare_of (P := fun a l => ∀ i, i ∈ a ↔ i ∈ l) (F := fun a b => decide (a.length = b.length) && sub a b) (fun a t l h1 h2 h => by rw [eq_iff h1 h2]; simp [h]) hs hx ho (m := eqV weak n (.ws x) (.ws j)) (g := .gen "map(ref, _)" [.it s.top]) (.inr (.inr rfl))
      (order_run ho x _ _ (fun _ _ => rfl) (fun _ _ => rfl))
    dsimp only at h; rw [if_pos (gives_weak hs hj)] at h
    refine ⟨fun i hi => ?_, fun l hl => by simp at hl, h.2⟩
    cases hi; exact h.1
  · exact ⟨fun j h => by simp at h, fun _ _ => rfl, ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩⟩

/-! ### `issuperset` -/

def geG (weak : Nat → Bool) (i : Nat) (a : List Nat) : Except PyExc Unit × List Nat := (if weak i = true then if i ∈ a then .ok () else .error stop else .error noRef, a)
theorem fold_ge : ∀ (l a : List Nat), (∀ i ∈ a, weak i = true) → fold (geG weak) l a = ((match l.find? (fun i => i ∉ a) with | none => .ok () | some i => if weak i = true then .error stop else .error noRef), a)
  | [], a, _ => rfl
  | i :: l, a, h => by
    unfold fold geG; by_cases e : i ∈ a
    · simp only [h i e, e, if_true, List.find?_cons, not_true_eq_false, decide_false]; exact fold_ge l a h
    · by_cases w : weak i = true <;> simp [e, w]
def asks (k : Nat) : O → Mk Unit := fun r => match r with | .ref i => (do if i ∈ (← setOf k) then pure () else raise stop) | _ => unmodelled
theorem ge_does (k j n : Nat) (s : St) (h : (s.its j).length < n) : Does (refsGen (w1 weak) n (asks k) (.it j)) s k (fold (geG weak) (s.its j) (s.sets k)) := by
  refine loop (W := w1 weak) rfl k j s.sets s.dat s.top (fun i t _ _ _ => ?_) _ _ s h rfl rfl (fun _ _ _ => rfl) (Nat.le_refl _)
  show ((refO weak i >>= asks k) : Mk Unit) t = _
  unfold refO geG; dsimp only; rw [noChange, bind_run]; by_cases w : weak i = true
  · rw [if_pos w, if_pos w]; show (if i ∈ t.sets k then pure () else raise stop : Mk Unit) t = _; split <;> rfl
  · rw [if_neg w, if_neg w]; rfl
theorem ge_proven : GeLaw weak (ge weak) := by
  intro s n x o hs hx ho
  dsimp only [ge]; rw [withRefs_run weak ho x _ (fun _ => []) genRefs [] (genRefs_eq n)]
  obtain ⟨s', e, h1, h2, h3⟩ := ge_does (weak := weak) (s.dat x) s.top n (begun s o) (by rw [begun_its]; exact gives_len weak hs ho)
  have fg := fold_ge (weak := weak) (gives s o) (members s x) (hs.weak x hx)
  rw [begun_its, show (begun s o).sets (s.dat x) = members s x from rfl, fg] at e h1
  have hr : call2 weak n "_.issuperset(_)" [.set (s.dat x), .gen genRefs [.it s.top]] (begun s o) = tryX (refsGen (w1 weak) n (asks (s.dat x)) (.it s.top) >>= fun _ => (pure (.bool true) : Mk O)) (fun e => if e = stop then some (pure (.bool false)) else Option.none) (begun s o) := rfl
  have k : Kept s s' [] := ⟨fun j _ => congrFun h2 j, fun m _ _ => by rw [h1]; show upd s.sets _ _ m = _; simp only [upd]; split <;> simp_all [members]⟩
  rw [hr]; unfold tryX; rw [bind_run, e]
  dsimp only
  cases (gives s o).find? (fun i => i ∉ members s x) with
  | none => exact ⟨rfl, k⟩
  | some i => by_cases w : weak i = true
              · simp only [if_pos w]; exact ⟨rfl, k⟩
              · simp only [if_neg w]; exact ⟨rfl, k⟩

/-! ### New WeakSets -/

/-- `WeakSet(g)` in the state `s`: the new WeakSet and its new empty set -/
def made (s : St) : St := { s with sets := upd s.sets (s.top + 1) [], dat := upd s.dat s.top (s.top + 1), top := s.top + 2 }
def addTo (weak : Nat → Bool) (y : Nat) : O → Mk Unit := fun i => Ws.add (w1 weak) (.ws y) i
theorem add_step (y i : Nat) (t : St) : addTo weak y (.item i) t = ((refG weak insert i (t.sets (t.dat y))).1, { t with sets := upd t.sets (t.dat y) (refG weak insert i (t.sets (t.dat y))).2 }) := by
  show ((refO weak i >>= fun r => (call1 weak "_.add(_)" [.set (t.dat y), r] >>= fun _ => pure ())) : Mk Unit) t = _
  unfold refO refG; by_cases h : weak i = true
  · rw [if_pos h, if_pos h]; rfl
  · rw [if_neg h, if_neg h]; dsimp only; rw [noChange]; rfl
/-- An item of `other` in `(item for item in other if item in self)` -/
def inG (weak : Nat → Bool) (A : List Nat) (i : Nat) (a : List Nat) : Except PyExc Unit × List Nat := (.ok (), if weak i = true ∧ i ∈ A then insert i a else a)
theorem fold_in (A : List Nat) : ∀ l a, fold (inG weak A) l a = (.ok (), (l.filter fun i => weak i && decide (i ∈ A)).foldl (fun a i => insert i a) a)
  | [], a => rfl
  | i :: l, a => by
    unfold fold; simp only [inG]; rw [show fold (inG weak A) l _ = _ from fold_in A l _, List.filter_cons]
    by_cases h : weak i = true ∧ i ∈ A
    · simp [h]
    · rw [if_neg h, if_neg (by simpa using h)]
theorem contains_run (x i : Nat) (t : St) : contains (w1 weak) (.ws x) (.item i) t = (.ok (weak i && decide (i ∈ t.sets (t.dat x))), t) := by
  unfold contains; rw [bind_run]
  have : (tryX (do return some (← (w1 weak).call "ref(_)" [.item i])) fun e => if (w1 weak).isExc "TypeError" e = true then some (pure Option.none) else Option.none : Mk (Option O)) t = (.ok (if weak i = true then some (.ref i) else none), t) := by
    show tryX ((refO weak i >>= fun r => (pure (some r) : Mk (Option O)))) _ t = _
    unfold tryX refO; by_cases h : weak i = true
    · rw [if_pos h, if_pos h]; rfl
    · rw [if_neg h, if_neg h]; rfl
  rw [this]; by_cases h : weak i = true <;> simp only [h, if_true, if_false, Bool.true_and, Bool.false_and, Bool.false_eq_true] <;> rfl
theorem inter_does (n x : Nat) (s : St) (j : Nat) (hx : x < s.top) (hd : s.dat x < s.top) (h : (s.its j).length < n) :
    Does (inGen (wIn weak) n (addTo weak s.top) (.ws x) (.it j)) (made s) (s.top + 1) (fold (inG weak (s.sets (s.dat x))) (s.its j) []) := by
  have := loop (W := wIn weak) (body := fun _ i => do let t ← (wIn weak).test "_ in _" [i, .ws x]; if t = true then addTo weak s.top i else pure ()) rfl (s.top + 1) j (made s).sets (made s).dat (s.top + 2) (G := inG weak (s.sets (s.dat x))) (fun i t hD hS _ => ?_) _ n (made s) h rfl rfl (fun _ _ _ => rfl) (Nat.le_refl _)
  · rw [show (made s).sets (s.top + 1) = [] by simp [made, upd]] at this; exact this
  · have e1 : t.dat x = s.dat x := by rw [hD]; simp [made, upd, show x ≠ s.top by omega]
    have e2 : t.sets (s.dat x) = s.sets (s.dat x) := by rw [hS _ (by omega) (by omega)]; simp [made, upd, show s.dat x ≠ s.top + 1 by omega]
    have e3 : t.dat s.top = s.top + 1 := by rw [hD]; simp [made, upd]
    rw [bind_run, show (wIn weak).test "_ in _" [.item i, .ws x] t = _ from contains_run x i t, e1, e2]; dsimp only
    by_cases h : weak i = true ∧ i ∈ s.sets (s.dat x)
    · rw [if_pos (by simpa using h), add_step, e3]; unfold inG refG; simp only [if_pos h, if_pos h.1]
    · rw [if_neg (by simpa using h)]; unfold inG; simp only [if_neg h]; rw [noChange]; rfl
theorem made_kept {s t : St} {a : List Nat} (h1 : t.sets = upd (made s).sets (s.top + 1) a) (h2 : t.dat = (made s).dat) : members t s.top = a ∧ Kept s t [] := by
  refine ⟨?_, fun j hj => by rw [h2]; simp [made, upd, show j ≠ s.top by omega], fun k hk _ => by rw [h1]; simp [made, upd, show k ≠ s.top + 1 by omega]⟩
  show t.sets (t.dat s.top) = a; rw [h2, h1]; simp [made, upd]
/-- The class called with a generator -/
theorem new_run {s : St} {n x : Nat} {g : O} {m : Mk Unit} {r : Except PyExc Unit × List Nat} (hg : drain weak n (addTo weak s.top) g = m) (h : ∃ s', m (made s) = (r.1, s') ∧ s'.sets = upd (made s).sets (s.top + 1) r.2 ∧ s'.dat = (made s).dat) :
    ∃ s', call2 weak n "_.__class__(_)" [.ws x, g] s = ((match r.1 with | .ok _ => .ok (.ws s.top) | .error e => .error e), s') ∧ members s' s.top = r.2 ∧ Kept s s' [] := by
  obtain ⟨s', e, h1, h2⟩ := h
  refine ⟨s', ?_, made_kept h1 h2⟩
  show (drain weak n (addTo weak s.top) g >>= fun _ => (pure (O.ws s.top) : Mk O)) (made s) = _
  rw [hg, bind_run, e]; cases r.1 <;> rfl
theorem inter_run {s : St} {n x : Nat} {o : O} (hs : Ok weak s n) (hx : x < s.top) (ho : Operand s n o) :
    ∃ s', interV weak n (.ws x) o s = (.ok (.ws (s.top + 1)), s') ∧ (∀ i, i ∈ members s' (s.top + 1) ↔ i ∈ members s x ∧ i ∈ gives s o) ∧ (members s' (s.top + 1)).Nodup ∧ Kept s s' [] := by
  have hb := hs.below x hx
  obtain ⟨s', e, h1, h2⟩ := new_run (x := x) (g := .gen "(item for item in _ if item in self), self" [.it s.top, .ws x]) (s := begun s o) (n := n) rfl (by
    obtain ⟨s', e, h1, h2, _⟩ := inter_does (weak := weak) n x (begun s o) s.top (by show x < s.top + 1; omega) (by show s.dat x < s.top + 1; omega) (by rw [begun_its]; exact gives_len weak hs ho)
    exact ⟨s', e, h1, h2⟩)
  rw [begun_its, fold_in] at e h1
  refine ⟨s', ?_, fun i => ?_, ?_, fun j hj => h2.1 j (by show j < s.top + 1; omega), fun k hk hn => h2.2 k (by show k < s.top + 1; omega) hn⟩
  · unfold interV inter; rw [bind_run]
    rw [show (w2 weak n).call "iter(_)" [o] s = _ from iter_gives ho]; exact e
  · rw [show members s' (s.top + 1) = _ from h1, (inserts _ _).1]
    show _ ∨ i ∈ (gives s o).filter (fun i => weak i && decide (i ∈ members s x)) ↔ _
    simp only [List.not_mem_nil, false_or, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun h => ⟨h.2.2, h.1⟩, fun h => ⟨h.2, hs.weak x hx i h.1, h.1⟩⟩
  · rw [show members s' (s.top + 1) = _ from h1]; exact (inserts _ _).2 List.nodup_nil
theorem inter_proven : InterLaw weak (interV weak) := by
  intro s n x o hs hx ho
  obtain ⟨s', e, h1, h2, h3⟩ := inter_run (weak := weak) hs hx ho
  dsimp only; rw [e]; exact ⟨by rw [if_pos rfl]; exact ⟨_, rfl, by omega, h1, h2⟩, h3⟩
theorem disjoint_proven : DisjointLaw weak (disjointV weak) := by
  intro s n x o hs hx ho
  obtain ⟨s', e, h1, h2, h3⟩ := inter_run (weak := weak) hs hx ho
  have : disjointV weak n (.ws x) o s = (.ok (decide (((members s' (s.top + 1)).length : Int) = 0)), s') := by
    show ((interV weak n (.ws x) o >>= fun y => ((w3 weak n).num "len(_)" [y] >>= fun k => (pure (decide (k = 0)) : Mk Bool))) : Mk Bool) s = _
    rw [bind_run, e]; rfl
  dsimp only; rw [this]
  refine ⟨⟨_, rfl, ?_⟩, h3⟩
  rw [decide_eq_true_eq]
  constructor
  · intro h i hi; have hm := (h1 i).2 hi; have hp := List.length_pos_of_mem hm; omega
  · intro h; rw [List.eq_nil_iff_forall_not_mem.2 fun i hi => h i ((h1 i).1 hi)]; rfl

/-! ### `union` -/

theorem add_does (n j y : Nat) (s : St) (h : (s.its j).length < n) (hy : s.dat y = y + 1) :
    Does (forX (w1 weak) (fun (_ : Unit) e => addTo weak y e) (.it j) n ()) s (y + 1) (fold (refG weak insert) (s.its j) (s.sets (y + 1))) :=
  loop (W := w1 weak) rfl (y + 1) j s.sets s.dat s.top (fun i t hD _ _ => by show addTo weak y (.item i) t = _; rw [add_step, show t.dat y = y + 1 by rw [hD, hy]]) _ _ s h rfl rfl (fun _ _ _ => rfl) (Nat.le_refl _)
theorem union_proven : UnionLaw weak (unionV weak) := by
  intro s n x o hs hx ho
  have hb := hs.below x hx
  have hxo : Operand s n (.ws x) := .inl ⟨x, rfl, hx⟩
  have gm : ∀ (s1 : St), s1.sets = (made s).sets ∨ (∃ a, s1.sets = upd (made s).sets (s.top + 1) a) → s1.dat = (made s).dat → ∀ o, Operand s n o → iterO o s1 = (.ok (.it s1.top), { s1 with its := upd s1.its s1.top (gives s o), top := s1.top + 1 }) := by
    intro s1 h1 h2 o ho
    rcases ho with ⟨j, rfl, hj⟩ | ⟨l, rfl, _⟩
    · have := hs.below j hj
      have e : s1.sets (s1.dat j) = s.sets (s.dat j) := by
        rw [h2]; rcases h1 with h1 | ⟨a, h1⟩ <;> rw [h1] <;> simp [made, upd, show j ≠ s.top by omega, show s.dat j ≠ s.top + 1 by omega]
      show openIt (s1.sets (s1.dat j)) s1 = _; rw [e]; rfl
    · rfl
  -- the first loop, over `self`
  have i1 := gm (made s) (.inl rfl) rfl (.ws x) hxo
  obtain ⟨s2, e2, a1, a2, a3⟩ := add_does (weak := weak) n (made s).top s.top { made s with its := upd (made s).its (made s).top (gives s (.ws x)), top := (made s).top + 1 } (by simp only [upd, if_true]; exact gives_len weak hs hxo) (by simp [made, upd])
  have z : (made s).sets (s.top + 1) = [] := by simp [made, upd]
  have w := gives_weak hs hx
  simp only [upd, if_true] at e2 a1
  rw [fold_ref, if_pos w] at e2 a1
  have a1 : s2.sets = upd (made s).sets (s.top + 1) ((gives s (.ws x)).foldl (fun a i => insert i a) []) := by rw [← z]; exact a1
  have i2 := gm s2 (.inr ⟨_, a1⟩) a2 o ho
  obtain ⟨s3, e3, b1, b2, b3⟩ := add_does (weak := weak) n s2.top s.top { s2 with its := upd s2.its s2.top (gives s o), top := s2.top + 1 } (by simp only [upd, if_true]; exact gives_len weak hs ho) (by show s2.dat s.top = _; rw [a2]; simp [made, upd])
  simp only [upd, if_true] at e3 b1
  have a4 : s2.sets (s.top + 1) = (gives s (.ws x)).foldl (fun a i => insert i a) [] := by rw [a1]; simp [upd]
  rw [a4, fold_ref] at e3 b1
  obtain ⟨s', e, h1, h2⟩ := new_run (weak := weak) (s := s) (n := n) (x := x) (g := .gen "(e for s in (self, other) for e in s), self, other" [.ws x, o]) (r := if (gives s o).all weak = true then (.ok (), (gives s o).foldl (fun a i => insert i a) ((gives s (.ws x)).foldl (fun a i => insert i a) [])) else (.error noRef, ((gives s o).takeWhile weak).foldl (fun a i => insert i a) ((gives s (.ws x)).foldl (fun a i => insert i a) []))) rfl (by
    refine ⟨s3, ?_, ?_, by rw [b2]; exact a2⟩
    · show unionGen (w1 weak) n (addTo weak s.top) (.ws x) o (made s) = _
      unfold unionGen eachX eachX eachX
      rw [bind_run, bind_run, show (w1 weak).call "iter(_)" [.ws x] (made s) = _ from i1]; dsimp only
      rw [e2]; dsimp only
      rw [bind_run, bind_run, show (w1 weak).call "iter(_)" [o] s2 = _ from i2]; dsimp only
      rw [e3]; rcases Bool.eq_false_or_eq_true ((gives s o).all weak) with ha | ha <;> rw [ha] <;> rfl
    · rw [b1]; show upd s2.sets _ _ = _; rw [a1]; funext m; simp only [upd]; split <;> rfl)
  have hr : unionV weak n (.ws x) o s = call2 weak n "_.__class__(_)" [.ws x, .gen "(e for s in (self, other) for e in s), self, other" [.ws x, o]] s := rfl
  dsimp only; rw [hr, e]
  have mem : ∀ i, i ∈ (gives s (.ws x)).foldl (fun a i => insert i a) [] ↔ i ∈ members s x := fun i => by rw [(inserts _ _).1]; simp [gives, members]
  rcases Bool.eq_false_or_eq_true ((gives s o).all weak) with ha | ha
  · rw [if_pos ha, if_pos ha]; rw [if_pos ha] at h1
    exact ⟨⟨_, rfl, Nat.le_refl _, fun i => by rw [h1, (inserts _ _).1, mem], by rw [h1]; exact (inserts _ _).2 ((inserts _ _).2 List.nodup_nil)⟩, h2⟩
  · rw [if_neg (by simp [ha]), if_neg (by simp [ha])]; exact ⟨rfl, h2⟩
end
end PyLean.TextLibs.Rt.Wk

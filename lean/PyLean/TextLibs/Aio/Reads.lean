import PyLean.TextLibs.Aio.Reader

/-! Lib/asyncio/streams.py:558-790, CPython 3.15.2: readline(), readuntil(), read(), readexactly() and the iteration of a StreamReader, with their laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-! ### Where a separator is -/
/-- u stands in b at the place i. -/
def Stands (b u : T) (i : Nat) : Prop := ∃ a c, b = a ++ u ++ c ∧ a.length = i
def stands (b u : T) (i : Nat) : Bool := decide (i ≤ b.length) && u.isPrefixOf (b.drop i)
theorem stands_iff {b u i} : Stands b u i ↔ stands b u i = true := by
  unfold Stands stands; rw [Bool.and_eq_true, decide_eq_true_eq, List.isPrefixOf_iff_prefix]; constructor
  · rintro ⟨a, c, rfl, rfl⟩; refine ⟨by simp only [List.length_append]; omega, c, ?_⟩; rw [List.append_assoc, List.drop_left]
  · rintro ⟨h, c, e⟩; exact ⟨b.take i, c, by rw [List.append_assoc, e, List.take_append_drop], by simp [h]⟩
/-- `b.find(u, k)`: r is the first place from k on where u stands, or none. -/
def FirstAt (b u : T) (k : Nat) (r : Option Nat) : Prop := (∀ i, r = some i → k ≤ i ∧ Stands b u i ∧ ∀ j, k ≤ j → j < i → ¬Stands b u j) ∧ (r = none → ∀ j, k ≤ j → ¬Stands b u j)
def firstAt (b u : T) (k : Nat) : Option Nat := (List.range (b.length + 1)).find? fun i => decide (k ≤ i) && stands b u i
theorem firstAt_is (b u : T) (k : Nat) : FirstAt b u k (firstAt b u k) := by
  have low : ∀ j, stands b u j = true → j < b.length + 1 := fun j h => by unfold stands at h; rw [Bool.and_eq_true, decide_eq_true_eq] at h; omega
  constructor
  · intro i h; have h := List.find?_range_eq_some.1 h; obtain ⟨h1, h2, h3⟩ := h; rw [Bool.and_eq_true, decide_eq_true_eq] at h1
    refine ⟨h1.1, stands_iff.2 h1.2, fun j q l g => ?_⟩; have := h3 j l; rw [stands_iff.1 g] at this; simp [q] at this
  · intro h j q g; have h := List.find?_eq_none.1 h j (List.mem_range.2 (low j (stands_iff.1 g))); exact h (by rw [stands_iff.1 g]; simp [q])
theorem firstAt_iff {b u k r} : FirstAt b u k r ↔ r = firstAt b u k := by
  refine ⟨fun h => ?_, fun h => h ▸ firstAt_is b u k⟩
  have g := firstAt_is b u k; cases r with
  | none => cases e : firstAt b u k with
    | none => rfl
    | some i => rw [e] at g; have := g.1 i rfl; exact absurd this.2.1 (h.2 rfl i this.1)
  | some i => have h1 := h.1 i rfl; cases e : firstAt b u k with
    | none => rw [e] at g; exact absurd h1.2.1 (g.2 rfl i h1.1)
    | some j =>
      rw [e] at g; have g1 := g.1 j rfl
      have a : ¬j < i := fun l => h1.2.2 j g1.1 l g1.2.1
      have b : ¬i < j := fun l => g1.2.2 i h1.1 l h1.2.1
      congr 1; omega
/-- The match that ends first: start and end of the first place, from k on, of one of the separators; of two that end at one place that of the earlier separator. -/
def BestAt (b : T) (l : List T) (k : Nat) (r : Option (Nat × Nat)) : Prop :=
  (∀ i e, r = some (i, e) → ∃ p u q, l = p ++ u :: q ∧ FirstAt b u k (some i) ∧ e = i + u.length ∧ (∀ v ∈ p, ∀ j, FirstAt b v k (some j) → e < j + v.length) ∧ ∀ v ∈ q, ∀ j, FirstAt b v k (some j) → e ≤ j + v.length) ∧
  (r = none → ∀ u ∈ l, FirstAt b u k none)
/-- One turn of the for loop -/
def better (b : T) (k : Nat) (r : Option (Nat × Nat)) (u : T) : Option (Nat × Nat) := match firstAt b u k with
  | none => r
  | some i => match r with | none => some (i, i + u.length) | some p => if i + u.length < p.2 then some (i, i + u.length) else r
def bestAt (b : T) (l : List T) (k : Nat) : Option (Nat × Nat) := l.foldl (better b k) none
theorem best_turn {b k r u l} (h : BestAt b l k r) : BestAt b (l ++ [u]) k (better b k r u) := by
  unfold better; cases f : firstAt b u k with
  | none =>
    have no : ∀ j, ¬FirstAt b u k (some j) := fun j g => by rw [firstAt_iff, f] at g; cases g
    refine ⟨fun i e g => ?_, fun g v m => ?_⟩
    · obtain ⟨p, x, q, a1, a2, a3, a4, a5⟩ := h.1 i e g
      refine ⟨p, x, q ++ [u], by rw [a1]; simp, a2, a3, a4, fun v m j g => ?_⟩
      rcases List.mem_append.1 m with m | m
      · exact a5 v m j g
      · cases List.mem_singleton.1 m; exact absurd g (no j)
    · rcases List.mem_append.1 m with m | m
      · exact h.2 g v m
      · cases List.mem_singleton.1 m; exact firstAt_iff.2 f.symm
  | some i =>
    have is : FirstAt b u k (some i) := firstAt_iff.2 f.symm
    have one : ∀ j, FirstAt b u k (some j) → j = i := fun j g => by rw [firstAt_iff, f] at g; exact Option.some.inj g
    dsimp only; cases r with
    | none =>
      refine ⟨fun i' e g => ?_, fun g => by cases g⟩; cases g
      exact ⟨l, u, [], rfl, is, rfl, fun v m j g => (by have := h.2 rfl v m; rw [firstAt_iff] at this g; rw [← this] at g; cases g), fun v m => by cases m⟩
    | some p =>
      dsimp only; obtain ⟨p1, p2⟩ := p; obtain ⟨p, x, q, a1, a2, a3, a4, a5⟩ := h.1 p1 p2 rfl; split
      · next lt =>
        refine ⟨fun i' e g => ?_, fun g => by cases g⟩; cases g; dsimp only at lt
        refine ⟨l, u, [], rfl, is, rfl, fun v m j g => ?_, fun v m => by cases m⟩
        rw [a1] at m; rcases List.mem_append.1 m with m | m
        · have := a4 v m j g; omega
        · rcases List.mem_cons.1 m with m | m
          · subst m; rw [firstAt_iff] at g a2; rw [← a2] at g; cases g; omega
          · have := a5 v m j g; omega
      · next lt =>
        refine ⟨fun i' e g => ?_, fun g => by cases g⟩; cases g; dsimp only at lt
        refine ⟨p, x, q ++ [u], by rw [a1]; simp, a2, a3, a4, fun v m j g => ?_⟩
        rcases List.mem_append.1 m with m | m
        · exact a5 v m j g
        · cases List.mem_singleton.1 m; cases one j g; omega
theorem best_is (b : T) (k : Nat) : ∀ (m l : List T) (r), BestAt b l k r → BestAt b (l ++ m) k (m.foldl (better b k) r)
  | [], l, r, h => by simpa using h
  | u :: m, l, r, h => by have := best_is b k m (l ++ [u]) _ (best_turn (u := u) h); simpa using this
theorem bestAt_is (b : T) (l : List T) (k : Nat) : BestAt b l k (bestAt b l k) := best_is b k l [] none ⟨fun _ _ e => (by cases e), fun _ _ m => by cases m⟩
theorem best_one {b l k r r'} (h : BestAt b l k r) (g : BestAt b l k r') : r = r' := by
  have cmp : ∀ {i e i' e'}, BestAt b l k (some (i, e)) → BestAt b l k (some (i', e')) → e ≤ e' := by
    intro i e i' e' h g; obtain ⟨p, u, q, a1, a2, a3, a4, a5⟩ := h.1 i e rfl; obtain ⟨p', u', q', b1, b2, b3, _⟩ := g.1 i' e' rfl
    have m : u' ∈ l := by rw [b1]; simp
    rw [a1] at m; rcases List.mem_append.1 m with m | m
    · have := a4 u' m i' b2; omega
    · rcases List.mem_cons.1 m with m | m
      · subst m; rw [firstAt_iff] at a2 b2; rw [← a2] at b2; cases b2; omega
      · have := a5 u' m i' b2; omega
  rcases r with _ | ⟨i, e⟩ <;> rcases r' with _ | ⟨i', e'⟩
  · rfl
  · obtain ⟨p, u, q, a1, a2, _⟩ := g.1 i' e' rfl; have := h.2 rfl u (by rw [a1]; simp); rw [firstAt_iff] at this a2; rw [← this] at a2; cases a2
  · obtain ⟨p, u, q, a1, a2, _⟩ := h.1 i e rfl; have := g.2 rfl u (by rw [a1]; simp); rw [firstAt_iff] at this a2; rw [← this] at a2; cases a2
  · have x := cmp h g; have z := cmp g h; have ee : e = e' := by omega
    subst ee
    obtain ⟨p, u, q, a1, a2, a3, a4, a5⟩ := h.1 i e rfl; obtain ⟨p', u', q', b1, b2, b3, b4, b5⟩ := g.1 i' e rfl
    -- the two separators are at one place of the list, or one of them is before the other
    rw [a1] at b1; rcases List.append_eq_append_iff.1 b1 with ⟨t, h1, h2⟩ | ⟨t, h1, h2⟩
    · cases t with
      | nil => simp only [List.nil_append, List.cons.injEq] at h2; cases h2.1; rw [firstAt_iff] at a2 b2; rw [← a2] at b2; cases b2; rfl
      | cons c t => simp only [List.cons_append, List.cons.injEq] at h2; have := b4 u (by rw [h1, h2.1]; simp) i a2; omega
    · cases t with
      | nil => simp only [List.nil_append, List.cons.injEq] at h2; cases h2.1; rw [firstAt_iff] at a2 b2; rw [← a2] at b2; cases b2; rfl
      | cons c t => simp only [List.cons_append, List.cons.injEq] at h2; have := a4 u' (by rw [h1, h2.1]; simp) i' b2; omega
theorem bestAt_iff {b l k r} : BestAt b l k r ↔ r = bestAt b l k := ⟨fun h => best_one h (bestAt_is b l k), fun h => h ▸ bestAt_is b l k⟩

/-! ### The separators (:614-623) -/
/-- `len(v)` for a v that is no object -/
def lenD (v : V) : Except X Nat := if isObj v = true then .error badShape else match rawIn v with
  | some t => .ok t.length
  | none => match kdOf v with
    | .str t => .ok t.length
    | .tup l | .lst l => .ok l.length
    | _ => match pairsIn v with | some l => .ok l.length | none => .error (typeX (cs "object of type '" ++ (kindName v ++ cs "' has no len()")))
/-- n is the number of the bytes, characters, members or keys of v. -/
def LenOf (v : V) (n : Nat) : Prop := isObj v = false ∧ ((∃ t, rawIn v = some t ∧ t.length = n) ∨ (rawIn v = none ∧ ((∃ t, kdOf v = .str t ∧ t.length = n) ∨ (∃ l, kdOf v = .tup l ∧ l.length = n) ∨ (∃ l, kdOf v = .lst l ∧ l.length = n) ∨
  ((∀ t, kdOf v ≠ .str t) ∧ (∀ l, kdOf v ≠ .tup l) ∧ (∀ l, kdOf v ≠ .lst l) ∧ ∃ l, pairsIn v = some l ∧ l.length = n))))
theorem lenOf_iff {v n} : LenOf v n ↔ lenD v = .ok n := by
  unfold LenOf lenD; cases isObj v with
  | true => simp
  | false =>
    cases rawIn v with
    | some t => simp
    | none => cases kdOf v <;> cases pairsIn v <;> simp
def noLenX (v : V) : X := if isObj v = true then badShape else typeX (cs "object of type '" ++ (kindName v ++ cs "' has no len()"))
theorem lenD_err {v e} (h : lenD v = .error e) : e = noLenX v := by
  unfold lenD at h; unfold noLenX; cases o : isObj v with
  | true => rw [o] at h; cases h; rfl
  | false =>
    rw [o] at h; simp only [Bool.false_eq_true, if_false] at h ⊢; cases r : rawIn v with
    | some t => rw [r] at h; cases h
    | none => rw [r] at h; dsimp only at h; cases k : kdOf v <;> rw [k] at h <;> dsimp only at h <;> first | cases h | (cases p : pairsIn v <;> rw [p] at h <;> cases h; rfl)
def lenN (v : V) : Nat := (lenD v).toOption.getD 0
/-- `sorted(l, key=len)`: the shortest first, those of one length in their order -/
def byLen (l : List V) : List V := l.mergeSort fun a b => decide (lenN a ≤ lenN b)
def noSepX : X := builtinX "ValueError" [] (cs "Separator should contain at least one element")
def emptySepX : X := builtinX "ValueError" [] (cs "Separator should be at least one-byte string")
/-- The separators, the shortest length and the longest one -/
def sepsM (v : V) : M (List V × Nat × Nat) := fun _ s => (match (if isTuple v = true then v.members.getD [] else [v]).find? fun x => (lenD x).toOption.isNone with
  | some x => .error (noLenX x)
  | none => if isTuple v = true then (match (byLen (v.members.getD [])).head?, (byLen (v.members.getD [])).getLast? with | some a, some b => if lenN a = 0 then .error emptySepX else .ok (byLen (v.members.getD []), lenN a, lenN b) | _, _ => .error noSepX)
    else if lenN v = 0 then .error emptySepX else .ok ([v], lenN v, lenN v), s)
/-- The members of a tuple are the separators, else v is the one. The first that has no len() is refused. -/
def SepsAt {β : Type} (v : V) (s : S) (y : R β) (K : List V × Nat × Nat → S → Prop) : Prop := ∀ m, (isTuple v = true → m = v.members.getD []) → (¬isTuple v = true → m = [v]) →
  (∀ p x q, m = p ++ x :: q → (∀ z ∈ p, ∃ n, LenOf z n) → (¬∃ n, LenOf x n) → (isObj x = true → y = (.error badShape, s)) ∧ (¬isObj x = true → y = (.error (typeX (cs "object of type '" ++ (kindName x ++ cs "' has no len()"))), s))) ∧
  ((∀ x ∈ m, ∃ n, LenOf x n) → (m = [] → y = (.error (builtinX "ValueError" [] (cs "Separator should contain at least one element")), s)) ∧
    ∀ a z l r, byLen m = a :: r → byLen m = l ++ [z] → ∀ i j, LenOf a i → LenOf z j → (i = 0 → y = (.error (builtinX "ValueError" [] (cs "Separator should be at least one-byte string")), s)) ∧ (i ≠ 0 → K (byLen m, i, j) s))
theorem lenN_of {v n} (h : LenOf v n) : lenN v = n := by unfold lenN; rw [lenOf_iff.1 h]; rfl
theorem len_some {v} : (∃ n, LenOf v n) ↔ (lenD v).toOption.isNone = false := by
  simp only [lenOf_iff]; cases lenD v <;> simp [Except.toOption]
theorem seps_iff {β : Type} {v} {w : World} {s} {y : R β} {K} {k : List V × Nat × Nat → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : SepsAt v s y K ↔ y = Then (sepsM v w s) k := by
  have one : byLen [v] = [v] := by unfold byLen; simp
  have key : ∀ m : List V, (isTuple v = true → m = v.members.getD []) → (¬isTuple v = true → m = [v]) → sepsM v w s = (match m.find? fun x => (lenD x).toOption.isNone with
      | some x => .error (noLenX x)
      | none => (match (byLen m).head?, (byLen m).getLast? with | some a, some b => if lenN a = 0 then .error emptySepX else .ok (byLen m, lenN a, lenN b) | _, _ => .error noSepX), s) := by
    intro m h1 h2; unfold sepsM; by_cases t : isTuple v = true
    · rw [if_pos t, if_pos t, h1 t]
    · rw [if_neg t, if_neg t, h2 t, one]; rfl
  unfold SepsAt
  refine Iff.trans ⟨fun g => g (if isTuple v = true then v.members.getD [] else [v]) (fun t => if_pos t) (fun t => if_neg t), fun g m h1 h2 => ?_⟩ ?_
  · by_cases t : isTuple v = true
    · rw [h1 t]; rw [if_pos t] at g; exact g
    · rw [h2 t]; rw [if_neg t] at g; exact g
  · rw [key _ (fun t => if_pos t) (fun t => if_neg t)]; generalize (if isTuple v = true then v.members.getD [] else [v]) = m
    cases f : m.find? fun x => (lenD x).toOption.isNone with
    | some x =>
      obtain ⟨hx, p, q, e, hp⟩ := List.find?_eq_some_iff_append.1 f
      have hp' : ∀ z ∈ p, ∃ n, LenOf z n := fun z m => len_some.2 (by simpa using hp z m)
      have hx' : ¬∃ n, LenOf x n := fun n => by rw [len_some] at n; rw [n] at hx; cases hx
      have rr : ((isObj x = true → y = (.error badShape, s)) ∧ (¬isObj x = true → y = (.error (typeX (cs "object of type '" ++ (kindName x ++ cs "' has no len()"))), s))) ↔ y = (.error (noLenX x), s) := by
        unfold noLenX; by_cases o : isObj x = true
        · rw [if_pos o]; exact ⟨fun g => g.1 o, fun g => ⟨fun _ => g, fun n => absurd o n⟩⟩
        · rw [if_neg o]; exact ⟨fun g => g.2 o, fun g => ⟨fun n => absurd n o, fun _ => g⟩⟩
      refine ⟨fun g => rr.1 (g.1 p x q e hp' hx'), fun g => ⟨fun p' x' q' e' hp1 hx1 => ?_, fun al => absurd (al x (by rw [e]; simp)) hx'⟩⟩
      have xx : x' = x := by
        rw [e] at e'; rcases List.append_eq_append_iff.1 e' with ⟨t, h1, h2⟩ | ⟨t, h1, h2⟩
        · cases t with
          | nil => simp only [List.nil_append, List.cons.injEq] at h2; exact h2.1.symm
          | cons c t => simp only [List.cons_append, List.cons.injEq] at h2; exact absurd (hp1 x (by rw [h1, h2.1]; simp)) hx'
        · cases t with
          | nil => simp only [List.nil_append, List.cons.injEq] at h2; exact h2.1
          | cons c t => simp only [List.cons_append, List.cons.injEq] at h2; exact absurd (hp' x' (by rw [h1, h2.1]; simp)) hx1
      subst xx; exact rr.2 g
    | none =>
      have al : ∀ x ∈ m, ∃ n, LenOf x n := fun x hm => len_some.2 (by have := List.find?_eq_none.1 f x hm; revert this; cases (lenD x).toOption.isNone <;> simp)
      refine Iff.trans ⟨fun g => g.2 al, fun g => ⟨fun p x q e _ hx => absurd (al x (by rw [e]; simp)) hx, fun _ => g⟩⟩ ?_
      have mem : ∀ x, x ∈ byLen m ↔ x ∈ m := fun x => by unfold byLen; exact List.mem_mergeSort
      have nil : byLen m = [] ↔ m = [] := by rw [List.eq_nil_iff_forall_not_mem, List.eq_nil_iff_forall_not_mem]; simp only [mem]
      cases b : byLen m with
      | nil => exact ⟨fun g => g.1 (nil.1 b), fun g => ⟨fun _ => g, fun a z l r e => by cases e⟩⟩
      | cons a r =>
        obtain ⟨l, z, e⟩ : ∃ l z, a :: r = l ++ [z] := ⟨(a :: r).dropLast, (a :: r).getLast (by simp), (List.dropLast_concat_getLast _).symm⟩
        have la : (a :: r).getLast? = some z := by rw [e]; simp
        obtain ⟨i, hi⟩ := al a ((mem a).1 (by rw [b]; simp)); obtain ⟨j, hj⟩ := al z ((mem z).1 (by rw [b, e]; simp))
        rw [la]; dsimp only [List.head?_cons]
        have st : (∀ a' z' l' r', a :: r = a' :: r' → a :: r = l' ++ [z'] → ∀ i j, LenOf a' i → LenOf z' j → (i = 0 → y = (.error (builtinX "ValueError" [] (cs "Separator should be at least one-byte string")), s)) ∧ (i ≠ 0 → K (a :: r, i, j) s)) ↔
            ((lenN a = 0 → y = (.error emptySepX, s)) ∧ (¬lenN a = 0 → K (a :: r, lenN a, lenN z) s)) := by
          refine ⟨fun g => by rw [lenN_of hi, lenN_of hj]; exact g a z l r rfl e i j hi hj, fun g a' z' l' r' e1 e2 i' j' h1 h2 => ?_⟩
          cases e1; have zz : z' = z := by rw [e] at e2; exact ((List.append_inj' e2 rfl).2 |> List.cons.inj |>.1).symm
          subst zz; rw [lenN_of h1, lenN_of h2] at g; exact g
        refine Iff.trans ⟨fun g => st.1 g.2, fun g => ⟨fun n => (by rw [nil.2 n] at b; cases b), st.2 g⟩⟩ ?_
        by_cases o : lenN a = 0
        · rw [if_pos o]; exact ⟨fun g => g.1 o, fun g => ⟨fun _ => g, fun n => absurd o n⟩⟩
        · rw [if_neg o]; exact Iff.trans ⟨fun g => g.2 o, fun g => ⟨fun n => absurd n o, fun _ => g⟩⟩ (h _ _)
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

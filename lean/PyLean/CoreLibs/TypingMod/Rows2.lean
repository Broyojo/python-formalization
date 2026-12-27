import PyLean.CoreLibs.TypingMod.Rows1

/-! What the registry names for Lib/typing.py, second part: `_type_repr`, `_unpack_args`, `_flatten_literal_params`, `_deduplicate`, `_check_generic_specialization`, and the substitution of a TypeVar and a ParamSpec. -/

namespace PyLean.CoreLibs.TypingMod

open PyLean.CoreLibs.Cli (PStr cs)
open PyLean.CoreLibs.InspectMod (OnlyP notOnlyP)

variable (E : Env)

/-! ### `_type_repr` -/

/-- For a tuple the texts that `_type_repr` gives for its items, joined by ", ", in brackets; for a class its name, for `...` three dots, for an object that is not of typing what `annotationlib.type_repr` gives, and for any other object its repr. -/
def TypeReprIs (a : Ob) (r : R PStr) : Prop :=
  (∀ l, a = .tup l → After (l.mapM (typeRepr E)) r fun t => r = .ok (cs "[" ++ sjoin (cs ", ") t ++ cs "]")) ∧ (∀ n, a = .cls n → r = .ok (E.cName n)) ∧ (a = .ell → r = .ok (cs "...")) ∧ (∀ v t, a = .val v t → r = E.vTr v t) ∧
  ((∀ l, a ≠ .tup l) → (∀ n, a ≠ .cls n) → a ≠ .ell → (∀ v t, a ≠ .val v t) → r = rep E a)
theorem repsL_map {β : Type} (f : Reps → R β) : ∀ l : List Ob, ((repsL E l).map f).mapM id = l.mapM fun a => f (reps E a)
  | [] => rfl
  | a :: l => by rw [repsL, List.map_cons, List.mapM_cons, List.mapM_cons, repsL_map f l]; rfl
theorem typeReprE : OnlyP (TypeReprIs E) (typeRepr E) := by
  intro a r
  unfold TypeReprIs
  cases a with
  | tup l =>
    have h : typeRepr E (.tup l) = (do let t ← l.mapM (typeRepr E); .ok (cs "[" ++ sjoin (cs ", ") t ++ cs "]")) := by
      unfold typeRepr; rw [reps]; dsimp only; unfold commas; rw [repsL_map]
      cases (l.mapM fun a => (reps E a).2.1) <;> rfl
    rw [h, ← after_iff]
    exact ⟨fun k => k.1 l rfl, fun k => ⟨fun m e => by cases e; exact k, fun _ e => (by cases e), fun e => (by cases e), fun _ _ e => (by cases e), fun k => absurd rfl (k l)⟩⟩
  | cls n => exact ⟨fun k => k.2.1 n rfl, fun k => ⟨fun _ e => (by cases e), fun _ e => (by cases e; exact k), fun e => (by cases e), fun _ _ e => (by cases e), fun _ k => absurd rfl (k n)⟩⟩
  | ell => exact ⟨fun k => k.2.2.1 rfl, fun k => ⟨fun _ e => (by cases e), fun _ e => (by cases e), fun _ => k, fun _ _ e => (by cases e), fun _ _ k => absurd rfl k⟩⟩
  | val v t => exact ⟨fun k => k.2.2.2.1 v t rfl, fun k => ⟨fun _ e => (by cases e), fun _ e => (by cases e), fun e => (by cases e), fun _ _ e => (by cases e; exact k), fun _ _ _ k => absurd rfl (k v t)⟩⟩
  | _ => exact ⟨fun k => k.2.2.2.2 (fun _ e => (by cases e)) (fun _ e => (by cases e)) (fun e => (by cases e)) (fun _ _ e => (by cases e)), fun k => ⟨fun _ e => (by cases e), fun _ e => (by cases e), fun e => (by cases e), fun _ _ e => (by cases e), fun _ _ _ _ => k⟩⟩
/-- Wrong: repr; repr for the items of a tuple; a tuple in round brackets; what C writes for None; the items of a list as those of a tuple. -/
theorem typeReprWrong : let S := TypeReprIs E0
    ¬ OnlyP S (rep E0) ∧ ¬ OnlyP S (fun a => match a with | .tup l => do pure (cs "[" ++ (← commas (l.map (rep E0))) ++ cs "]") | a => typeRepr E0 a) ∧ ¬ OnlyP S (fun a => match a with | .tup _ => rep E0 a | a => typeRepr E0 a) ∧
    ¬ OnlyP S (fun a => (reps E0 a).2.2.1) ∧ ¬ OnlyP S (fun a => match a with | .lst l => typeRepr E0 (.tup l) | a => typeRepr E0 a) :=
  ⟨notOnlyP (typeReprE E0) .ell (by decide +kernel), notOnlyP (typeReprE E0) (.tup [.ell]) (by decide +kernel), notOnlyP (typeReprE E0) (.tup []) (by decide +kernel), notOnlyP (typeReprE E0) noneType (by decide +kernel), notOnlyP (typeReprE E0) (.lst [intT]) (by decide +kernel)⟩
def TypeReprRow : Prop := (∀ E : Env, OnlyP (TypeReprIs E) (typeRepr E)) ∧ (type_of% typeReprWrong)
theorem typeReprRow_proven : TypeReprRow := ⟨typeReprE, typeReprWrong⟩

/-! ### Lists of arguments -/

/-- Two lists of one length, with `P` at each place. -/
def Each {α β : Type} (P : α → β → Prop) (l : List α) (m : List β) : Prop := l.length = m.length ∧ ∀ (i : Nat) a b, l[i]? = some a → m[i]? = some b → P a b
theorem forall2_map {α β : Type} (P : α → β → Prop) (g : α → β) (h : ∀ a b, P a b ↔ b = g a) (l : List α) (m : List β) : Each P l m ↔ m = l.map g := by
  constructor
  · rintro ⟨h1, h2⟩
    apply List.ext_getElem (by simp [h1]); intro i hi hj
    rw [List.getElem_map]; exact (h _ _).1 (h2 i _ _ (List.getElem?_eq_getElem (by simpa using hj)) (List.getElem?_eq_getElem hi))
  · rintro rfl
    refine ⟨by simp, fun i a b h1 h2 => ?_⟩
    rw [List.getElem?_map, h1] at h2; cases h2; exact (h _ _).2 rfl
/-- What stands for an argument with the unpacked arguments `u`: these, unless there are none to know or the last one is `...`; else the argument itself. -/
def PieceIs (x : Ob × Option (List Ob)) (p : List Ob) : Prop := (∀ s, x.2 = some s → (∀ t, s ≠ t ++ [.ell]) → p = s) ∧ ((x.2 = none ∨ ∃ t, x.2 = some (t ++ [.ell])) → p = [x.1])
def piece (x : Ob × Option (List Ob)) : List Ob := match x.2 with | some s => if s ≠ [] ∧ s.getLast? = some .ell then [x.1] else s | none => [x.1]
theorem pieceE (x : Ob × Option (List Ob)) (p : List Ob) : PieceIs x p ↔ p = piece x := by
  obtain ⟨a, u⟩ := x; unfold PieceIs piece; cases u with
  | none => simp
  | some s =>
    have h : (s ≠ [] ∧ s.getLast? = some .ell) ↔ ∃ t, s = t ++ [.ell] := by
      rw [List.getLast?_eq_some_iff]; exact ⟨fun h => h.2, fun ⟨t, h⟩ => ⟨by rw [h]; simp, t, h⟩⟩
    dsimp only
    by_cases hs : ∃ t, s = t ++ [.ell]
    · rw [if_pos (h.2 hs)]; obtain ⟨t, rfl⟩ := hs
      exact ⟨fun k => k.2 (.inr ⟨t, rfl⟩), fun k => ⟨fun s hs h => by cases hs; exact absurd rfl (h t), fun _ => k⟩⟩
    · rw [if_neg fun k => hs (h.1 k)]
      exact ⟨fun k => k.1 s rfl fun t ht => hs ⟨t, ht⟩, fun k => ⟨fun _ e _ => by cases e; exact k, fun e => absurd (e.resolve_left (by simp)) fun ⟨t, ht⟩ => hs ⟨t, by simpa using ht⟩⟩⟩
/-- The pieces of the arguments one after the other, as a list; the first exception of the attribute passes. -/
def UnpackIs (l : List Ob) (r : R (List Ob)) : Prop := After (l.mapM unpackedArgs) r fun us => ∃ ps, Each PieceIs (l.zip us) ps ∧ r = .ok ps.flatten
theorem unpackArgs_eq : ∀ l, unpackArgs l = do let us ← l.mapM unpackedArgs; .ok ((l.zip us).map piece).flatten
  | [] => rfl
  | a :: l => by
    rw [unpackArgs, unpackArgs_eq l, List.mapM_cons]
    cases h : unpackedArgs a with
    | error e => rfl
    | ok u => cases h' : l.mapM unpackedArgs with
      | error e => rfl
      | ok us => rfl
theorem unpackE : OnlyP UnpackIs unpackArgs := by
  intro l r; rw [unpackArgs_eq, ← after_iff]; unfold UnpackIs After
  refine and_congr_right fun _ => forall_congr' fun us => imp_congr_right fun _ => ?_
  constructor
  · rintro ⟨ps, h, e⟩; rw [(forall2_map _ _ pieceE _ _).1 h] at e; exact e
  · intro e; exact ⟨_, (forall2_map _ _ pieceE _ _).2 rfl, e⟩
/-- The arguments of a `Literal` alias, or the item itself. -/
def LitPiece (a : Ob) (p : List Ob) : Prop := (∀ o l n i, a = .gen .literal o l n i → p = l) ∧ ((∀ o l n i, a ≠ .gen .literal o l n i) → p = [a])
def litPiece (a : Ob) : List Ob := match a with | .gen .literal _ args _ _ => args | a => [a]
theorem litPieceE (a : Ob) (p : List Ob) : LitPiece a p ↔ p = litPiece a := by
  unfold LitPiece litPiece; split
  · rename_i o l n i; exact ⟨fun k => k.1 o l n i rfl, fun k => ⟨fun _ _ _ _ e => by cases e; exact k, fun h => absurd rfl (h o l n i)⟩⟩
  · rename_i h; exact ⟨fun k => k.2 fun o l n i => h o l n i, fun k => ⟨fun o l n i e => absurd e (h o l n i), fun _ => k⟩⟩
def FlattenIs (l r : List Ob) : Prop := ∃ ps, Each LitPiece l ps ∧ r = ps.flatten
theorem flattenLit_eq : ∀ l, flattenLit l = (l.map litPiece).flatten
  | [] => rfl
  | a :: l => by
    rw [List.map_cons, List.flatten_cons, ← flattenLit_eq l]; unfold litPiece
    cases a with
    | gen k => cases k <;> rfl
    | _ => rfl
theorem flattenE : OnlyP FlattenIs flattenLit := by
  intro l r; rw [flattenLit_eq]; unfold FlattenIs
  constructor
  · rintro ⟨ps, h, e⟩; rw [(forall2_map _ _ litPieceE _ _).1 h] at e; exact e
  · intro e; exact ⟨_, (forall2_map _ _ litPieceE _ _).2 rfl, e⟩
def lit (l : List Ob) : Ob := .gen .literal (.form "Literal") l none true
/-- Wrong `_unpack_args`: also an unpacked tuple of any length; also without a star; only the first argument; the order of the unpacked ones turned round; an empty tuple stays. Wrong `_flatten_literal_params`: also a tuple; each alias of typing; a `Literal` with one argument only; in depth, for a list; the last first. -/
theorem listWrong : (let S := UnpackIs;
      ¬ OnlyP S (fun l => do pure ((← l.mapM fun a => do pure ((← unpackedArgs a).getD [a])).flatten)) ∧ ¬ OnlyP S (fun l => unpackArgs (l.map fun a => match a with | .ga o m _ => .ga o m true | a => a)) ∧ ¬ OnlyP S (fun l => do pure ((← unpackArgs (l.take 1)) ++ l.drop 1)) ∧
      ¬ OnlyP S (fun l => do pure ((← l.mapM fun a => do pure (← unpackArgs [a]).reverse).flatten)) ∧ ¬ OnlyP S (fun l => do pure ((← l.mapM fun a => do let p ← unpackArgs [a]; pure (if p = [] then [a] else p)).flatten))) ∧
    (let S := FlattenIs;
      ¬ OnlyP S (fun l => l.flatMap fun a => match a with | .tup m => m | a => litPiece a) ∧ ¬ OnlyP S (fun l => l.flatMap fun a => if isGen a then genArgs a else [a]) ∧ ¬ OnlyP S (fun l => l.flatMap fun a => if (litPiece a).length = 1 then litPiece a else [a]) ∧
      ¬ OnlyP S (fun l => flattenLit (flattenLit l)) ∧ ¬ OnlyP S (fun l => (l.reverse.map litPiece).flatten)) :=
  ⟨⟨notOnlyP unpackE [.ga tupleT [intT, .ell] true] (by decide +kernel), notOnlyP unpackE [.ga tupleT [intT] false] (by decide +kernel), notOnlyP unpackE [intT, .ga tupleT [intT] true] (by decide +kernel), notOnlyP unpackE [.ga tupleT [intT, strT] true] (by decide +kernel), notOnlyP unpackE [.ga tupleT [] true] (by decide +kernel)⟩,
    ⟨notOnlyP flattenE [.tup []] (by decide +kernel), notOnlyP flattenE [concatI] (by decide +kernel), notOnlyP flattenE [lit [.none, .none]] (by decide +kernel), notOnlyP flattenE [lit [lit [.none]]] (by decide +kernel), notOnlyP flattenE [.none, intT] (by decide +kernel)⟩⟩

/-! ### `_deduplicate` -/

/-- The items that are not equal to one before them, in their order. -/
def firstItems {α : Type} (eq : α → α → Bool) (l : List α) : List α := (l.zipIdx.filter fun p => !(l.take p.2).any (eq · p.1)).map (·.1)
/-- What Python asks of `==` for the keys of a dict. -/
structure Equiv {α : Type} (eq : α → α → Bool) : Prop where
  refl : ∀ a, eq a a = true
  symm : ∀ a b, eq a b = true → eq b a = true
  trans : ∀ a b c, eq a b = true → eq b c = true → eq a c = true
theorem firstItems_snoc {α : Type} (eq : α → α → Bool) (l : List α) (a : α) : firstItems eq (l ++ [a]) = firstItems eq l ++ if l.any (eq · a) then [] else [a] := by
  unfold firstItems
  rw [List.zipIdx_append, List.filter_append, List.map_append]
  congr 1
  · congr 1; apply List.filter_congr; rintro ⟨x, i⟩ h
    have := List.mem_zipIdx h; rw [List.take_append_of_le_length (by simp at this; omega)]
  · simp only [List.zipIdx_cons, List.zipIdx_nil, Nat.zero_add]
    rw [List.filter_cons, show (l ++ [a]).take l.length = l by simp]
    cases l.any (eq · a) <;> simp
theorem firstsBy_snoc {α : Type} (eq : α → α → Bool) : ∀ (l s : List α) (a : α), firstsBy eq s (l ++ [a]) = (let t := firstsBy eq s l; if t.any (eq a) then t else t ++ [a])
  | [], s, a => rfl
  | b :: l, s, a => by rw [List.cons_append, firstsBy, firstsBy_snoc eq l]; rfl
theorem snocInd {α : Type} {P : List α → Prop} (h0 : P []) (h1 : ∀ l a, P l → P (l ++ [a])) (l : List α) : P l := by
  rw [← l.reverse_reverse]; induction l.reverse with
  | nil => exact h0
  | cons a m ih => rw [List.reverse_cons]; exact h1 _ _ ih
theorem firstItems_any {α : Type} {eq : α → α → Bool} (h : Equiv eq) (l : List α) (a : α) : (firstItems eq l).any (eq a) = l.any (eq · a) := by
  induction l using snocInd with
  | h0 => rfl
  | h1 l b ih =>
    rw [firstItems_snoc, List.any_append, List.any_append, ih]
    by_cases hb : l.any (eq · b) = true
    · rw [if_pos hb]; simp only [List.any_nil, Bool.or_false, List.any_cons]
      by_cases hab : eq b a = true
      · obtain ⟨c, hc, hcb⟩ := List.any_eq_true.1 hb
        rw [show l.any (eq · a) = true from List.any_eq_true.2 ⟨c, hc, h.trans _ _ _ hcb hab⟩]; rfl
      · rw [eq_false_of_ne_true hab, Bool.or_false]
    · rw [if_neg hb]; congr 1; simp only [List.any_cons, List.any_nil, Bool.or_false]
      exact Bool.eq_iff_iff.2 ⟨h.symm _ _, h.symm _ _⟩
theorem firstsBy_eq {α : Type} {eq : α → α → Bool} (h : Equiv eq) (l : List α) : firstsBy eq [] l = firstItems eq l := by
  induction l using snocInd with
  | h0 => rfl
  | h1 l a ih =>
    rw [firstsBy_snoc, firstItems_snoc, ih]; dsimp only; rw [firstItems_any h]
    cases l.any (eq · a) <;> simp
/-- An item type: the hash, and `==`. -/
abbrev DedupIn (α : Type) := List α × Bool
/-- If each item has a hash, a dict with the items that are not equal to an earlier one, in their order. If not, the exception of the first item without one decides: a TypeError with `unhashable_fallback` gives a list of the same items, any other case the exception. -/
def DedupIs {α : Type} (hash : α → Option Er) (eq : α → α → Bool) (i : DedupIn α) (r : R (List α ⊕ List α)) : Prop :=
  ((∀ a ∈ i.1, hash a = none) → r = .ok (.inl (firstItems eq i.1))) ∧
  ∀ p a q c t, i.1 = p ++ a :: q → (∀ b ∈ p, hash b = none) → hash a = some (c, t) → (c = "TypeError" ∧ i.2 = true → r = .ok (.inr (firstItems eq i.1))) ∧ (¬ (c = "TypeError" ∧ i.2 = true) → r = .error (c, t))
theorem findSome_split {α β : Type} (f : α → Option β) : ∀ (p : List α) (a : α) (q : List α) (b : β), (∀ b ∈ p, f b = none) → f a = some b → (p ++ a :: q).findSome? f = some b
  | [], a, q, b, _, h => by simp [h]
  | c :: p, a, q, b, h1, h => by rw [List.cons_append, List.findSome?_cons, h1 c (by simp)]; exact findSome_split f p a q b (fun b hb => h1 b (by simp [hb])) h
theorem split_of_findSome {α β : Type} (f : α → Option β) : ∀ (l : List α) (b : β), l.findSome? f = some b → ∃ p a q, l = p ++ a :: q ∧ (∀ b ∈ p, f b = none) ∧ f a = some b
  | [], b, h => by simp at h
  | c :: l, b, h => by
    rw [List.findSome?_cons] at h
    cases hc : f c with
    | some d => rw [hc] at h; exact ⟨[], c, l, rfl, by simp, by rw [hc]; exact h⟩
    | none =>
      rw [hc] at h; obtain ⟨p, a, q, rfl, h1, h2⟩ := split_of_findSome f l b h
      exact ⟨c :: p, a, q, rfl, by simpa [hc] using h1, h2⟩
theorem dedupE {α : Type} (hash : α → Option Er) {eq : α → α → Bool} (he : Equiv eq) : OnlyP (DedupIs hash eq) (fun i => dedup hash eq i.1 i.2) := by
  rintro ⟨l, fb⟩ r
  unfold DedupIs dedup; dsimp only; rw [firstsBy_eq he]
  cases h : l.findSome? hash with
  | none =>
    have h1 := List.findSome?_eq_none_iff.1 h
    exact ⟨fun k => k.1 h1, fun k => ⟨fun _ => k, fun p a q c t e _ h2 => by rw [h1 a (by simp [e])] at h2; cases h2⟩⟩
  | some e =>
    obtain ⟨p, a, q, rfl, h1, h2⟩ := split_of_findSome hash l e h
    obtain ⟨c, t⟩ := e
    dsimp only
    constructor
    · intro k; have k := k.2 p a q c t rfl h1 h2
      by_cases hc : c = "TypeError" <;> cases fb <;> simp_all
    · intro k
      refine ⟨fun h3 => (by rw [h3 a (by simp)] at h2; cases h2), fun p' a' q' c' t' e h1' h2' => ?_⟩
      have := findSome_split hash p' a' q' _ h1' h2'; rw [← e, h] at this; cases this
      by_cases hc : c = "TypeError" <;> cases fb <;> simp_all
/-- Numbers of which two are equal if they have the same rest by 10; from 100 on there is no hash, from 200 on with another exception. -/
def h10 (n : Nat) : Option Er := if n < 100 then none else if n < 200 then some ("TypeError", cs "u") else some ("ValueError", cs "h")
def eq10 (a b : Nat) : Bool := a % 10 = b % 10
theorem equiv10 : Equiv eq10 := ⟨fun a => by simp [eq10], fun a b h => by simp [eq10] at *; omega, fun a b c h h' => by simp [eq10] at *; omega⟩
/-- Wrong: the last of the equal ones stays; only neighbours are compared; only identical ones are dropped; the list where all have a hash; the fallback for each exception; no fallback; a TypeError always; the items turned round. -/
theorem dedupWrong : let S := DedupIs h10 eq10; let f := fun (i : DedupIn Nat) => dedup h10 eq10 i.1 i.2
    let on := fun (g : List Nat → List Nat) (i : DedupIn Nat) => do let r ← f i; pure (match r with | .inl _ => .inl (g i.1) | .inr _ => .inr (g i.1))
    ¬ OnlyP S (on fun l => (firstItems eq10 l.reverse).reverse) ∧ ¬ OnlyP S (on fun l => (l.zip (none :: l.map some)).filterMap fun p => if (p.2.map (eq10 p.1)).getD false then none else some p.1) ∧ ¬ OnlyP S (on fun l => firstItems (· == ·) l) ∧
    ¬ OnlyP S (fun i => do let r ← f i; pure (match r with | .inl l | .inr l => .inr l)) ∧ ¬ OnlyP S (fun i => match f i with | .error _ => .ok (.inr (firstItems eq10 i.1)) | r => r) ∧ ¬ OnlyP S (fun i => f (i.1, false)) ∧ ¬ OnlyP S (fun i => f (i.1, true)) ∧ ¬ OnlyP S (on fun l => (firstItems eq10 l).reverse) :=
  ⟨notOnlyP (dedupE h10 equiv10) ([1, 11], false) (by decide +kernel), notOnlyP (dedupE h10 equiv10) ([1, 2, 1], false) (by decide +kernel), notOnlyP (dedupE h10 equiv10) ([1, 11], false) (by decide +kernel), notOnlyP (dedupE h10 equiv10) ([1], false) (by decide +kernel),
    notOnlyP (dedupE h10 equiv10) ([201], true) (by decide +kernel), notOnlyP (dedupE h10 equiv10) ([101], true) (by decide +kernel), notOnlyP (dedupE h10 equiv10) ([101], false) (by decide +kernel), notOnlyP (dedupE h10 equiv10) ([2, 1], false) (by decide +kernel)⟩
def ListRow : Prop := (OnlyP UnpackIs unpackArgs ∧ OnlyP FlattenIs flattenLit ∧ ∀ (α : Type) (hash : α → Option Er) (eq : α → α → Bool), Equiv eq → OnlyP (DedupIs hash eq) (fun i => dedup hash eq i.1 i.2)) ∧ (type_of% listWrong) ∧ (type_of% dedupWrong)
theorem listRow_proven : ListRow := ⟨⟨unpackE, flattenE, fun _ h _ he => dedupE h he⟩, listWrong, dedupWrong⟩
end PyLean.CoreLibs.TypingMod

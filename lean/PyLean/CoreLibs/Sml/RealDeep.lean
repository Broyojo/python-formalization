import PyLean.CoreLibs.Sml.Deep
import PyLean.CoreLibs.Sml.Real

/-! The hypotheses of the laws of Sml/Deep.lean hold in the world of the difftest, and some plain programs run there. -/

namespace PyLean.CoreLibs.Sml.Real
open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt PyLean.CoreLibs.Sml

variable (os : Array Obj) (n : Nat)

/-! ### Arrays -/
theorem getD_push_lt {α : Type} {a : Array α} {x d : α} {i : Nat} (h : i < a.size) : (a.push x).getD i d = a.getD i d := by
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_push, Nat.ne_of_lt h]
theorem getD_push_eq {α : Type} {a : Array α} {x d : α} : (a.push x).getD a.size d = x := by simp [Array.getD_eq_getD_getElem?]
theorem getD_modify {α : Type} {a : Array α} {f : α → α} {d : α} {i j : Nat} (h : i < a.size) : (a.modify j f).getD i d = if j = i then f (a.getD i d) else a.getD i d := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify, Array.getElem?_eq_getElem h]; split <;> rfl

/-! ### Cells -/
def LiveCell (x : V) (s : St) : Prop := ∃ k, x = .cell k ∧ k < s.cells.size
/-- The world, with those cells only that were made -/
def cellWorld : World V X St := { level os (n + 1) with isCell := fun x s => match x with | .cell k => decide (k < s.cells.size) | _ => false }
theorem cells : Cells (cellWorld os n) where
  put c v s h := by
    cases c <;> first | exact absurd (show false = true from h) (by decide) | skip
    have h : _ < _ := of_decide_eq_true h
    refine ⟨?_, decide_eq_true ?_⟩
    · show (s.cells.modify _ _).getD _ _ = _; rw [getD_modify h, ite_eq_left rfl]
    · show _ < (s.cells.modify _ _).size; rw [Array.size_modify]; exact h
  other c c' v s ne := by
    cases c <;> cases c' <;> try rfl
    rename_i i j
    show (s.cells.modify i _).getD j _ = s.cells.getD j _
    have : i ≠ j := fun e => ne (by rw [e])
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_modify, this]

/-! ### reversed -/
def LiveRev (x : V) (s : St) : Prop := ∃ k, x = .rev k ∧ k < s.revs.size
theorem revs : Revs (level os (n + 1)) LiveRev where
  put r v s h := by
    obtain ⟨k, rfl, h⟩ := h
    refine ⟨⟨k, rfl, ?_⟩, ?_⟩
    · show _ < (s.revs.modify _ _).size; rw [Array.size_modify]; exact h
    · show ((s.revs.modify _ _).getD _ _).2 = _; rw [getD_modify h, ite_eq_left rfl]
  new t v s := ⟨⟨_, rfl, by show _ < (s.revs.push _).size; rw [Array.size_push]; exact Nat.lt_succ_self _⟩, by show ((s.revs.push _).getD _ _).2 = _; rw [getD_push_eq]⟩
/-- A tuple is a sequence with its items, whatever they are. -/
theorem tuples (k : Nat) (l : List V) : Items (level os (n + 1)) LiveRev (fun s => s.tups.getD k [] = l) (.t k) l where
  special s h := ⟨s, rfl, h, fun _ v => ⟨v, rfl⟩⟩
  isSeq _ _ := rfl
  size s h := ⟨s, by show (Except.ok ((s.tups.getD k []).length : Int), s) = _; rw [h], h, fun _ v => ⟨v, rfl⟩⟩
  item s i lt h := ⟨s, by
    show (match (s.tups.getD k [])[(i : Int).toNat]? with | some v => (Except.ok v, s) | none => _) = _
    rw [h, Int.toNat_natCast, List.getElem?_eq_getElem lt], h, fun _ v => ⟨v, rfl⟩⟩
  put r v s h := by cases r <;> exact h
  new _ _ _ h := h
/-- An object that logs, without `__reversed__`, whose `__getitem__` gives values and whose `__len__` counts them: both change the state (they write the log). -/
theorem logged (k : Nat) (o : Obj) (l : List V) (e : obj os k = o) (b : o.back = none) (i : o.items = some (l.map .val)) (r : o.re = none) : Items (level os (n + 1)) LiveRev (fun s => s.lens.getD k none = some l.length) (.o k) l where
  special s h := ⟨s, by show (Except.ok ((obj os k).back.map _), s) = _; rw [e, b]; rfl, h, fun _ v => ⟨v, rfl⟩⟩
  isSeq _ _ := by show (obj os k).items.isSome = true; rw [e, i]; rfl
  size s h := ⟨{ s with log := s.log.push s!"len o{k}" }, by
    show (match s.lens.getD k none with | some n => (Except.ok (n : Int), _) | none => _) = _; rw [h], h, fun _ v => ⟨v, rfl⟩⟩
  item s j lt h := ⟨{ s with log := s.log.push s!"item o{k} {(j : Int)}" }, by
    show thn (match (obj os k).re with | some (j', all) => _ | _ => ret ()) (fun _ => match ((obj os k).items.getD [])[(j : Int).toNat]? with | some a => act a "item" | none => err "IndexError" "item") _ = _
    rw [e, r, i, Int.toNat_natCast, Option.getD_some, List.getElem?_map, List.getElem?_eq_getElem lt]; rfl, h, fun _ v => ⟨v, rfl⟩⟩
  put r v s h := by cases r <;> exact h
  new _ _ _ h := h

/-! ### Dicts and namespaces -/
def at_ (d k : V) (s : St) : Option V := look (dictOf d s) k
def Old (x : V) (s : St) : Prop := (∃ k, x = .d k ∧ k < s.dicts.size) ∨ ∃ k, x = .ns k ∧ k < s.nss.size
def IsStr (x : V) : Prop := ∃ t, x = .str t
theorem look_from (k : V) : ∀ (l : List (V × V)) (a : Option V), l.foldl (fun a p => if p.1 = k then some p.2 else a) a = (look l k).or a
  | [], a => rfl
  | p :: l, a => by
    show l.foldl _ (if p.1 = k then some p.2 else a) = (l.foldl _ (if p.1 = k then some p.2 else none)).or a
    rw [look_from k l, look_from k l]; split
    · cases look l k <;> rfl
    · cases look l k <;> rfl
theorem look_cons (p : V × V) (l : List (V × V)) (k : V) : look (p :: l) k = (look l k).or (if p.1 = k then some p.2 else none) := look_from k l _
theorem look_append (l m : List (V × V)) (k : V) : look (l ++ m) k = (look m k).or (look l k) := by unfold look; rw [List.foldl_append]; exact look_from k m _
theorem look_map (k v j : V) : ∀ l : List (V × V), look (l.map fun p => if p.1 = k then (k, v) else p) j = if j = k then (if l.any (fun p => p.1 = k) then some v else none) else look l j
  | [] => by simp [look]
  | p :: l => by
    rw [List.map_cons, look_cons, look_cons, look_map k v j l, List.any_cons]
    by_cases a : p.1 = k <;> by_cases b : j = k
    · subst b; simp only [a, if_true, decide_true, Bool.true_or]; split <;> rfl
    · have : ¬k = j := fun e => b e.symm
      simp [a, b, this]
    · subst b; simp only [if_neg a, if_true, decide_eq_false a, Bool.false_or, Option.or_none]
    · simp [a, b]
theorem look_put (l : List (V × V)) (k v j : V) : look (put l k v) j = if j = k then some v else look l j := by
  unfold put; split
  · rename_i h; rw [look_map, h]; rfl
  · rw [look_append, look_cons]
    by_cases b : j = k
    · subst b; simp [look]
    · have : ¬k = j := fun e => b e.symm
      simp [look, b, this]
theorem look_puts (k : V) : ∀ (e d : List (V × V)), look (e.foldl (fun l p => put l p.1 p.2) d) k = (look e k).or (look d k)
  | [], d => rfl
  | p :: e, d => by
    rw [List.foldl_cons, look_puts k e, look_put, look_cons]
    by_cases a : p.1 = k
    · subst a; simp only [if_true]; cases look e p.1 <;> rfl
    · have b : ¬k = p.1 := fun h => a h.symm
      simp [a, b]
theorem look_mem (k : V) : ∀ l : List (V × V), (∃ p ∈ l, p.1 = k) → ∃ v, look l k = some v
  | p :: l, ⟨q, m, e⟩ => by
    rw [look_cons]
    cases h : look l k with
    | some v => exact ⟨v, rfl⟩
    | none =>
      rcases List.mem_cons.1 m with rfl | m
      · exact ⟨_, by rw [if_pos e]; rfl⟩
      · obtain ⟨v, g⟩ := look_mem k l ⟨q, m, e⟩; rw [g] at h; cases h
def IsD (x : V) : Prop := ∃ k, x = .d k
theorem dicts : Dicts (level os (n + 1)) at_ Old IsD IsStr where
  keys d s _ h := by
    show (dictOf d s).all _ = true
    refine List.all_eq_true.2 fun p m => ?_
    obtain ⟨v, e⟩ := look_mem p.1 _ ⟨p, m, rfl⟩
    obtain ⟨t, g⟩ := h p.1 v e
    rw [g]
  update d e s i0 _ o _ := by
    obtain ⟨i, rfl⟩ := i0
    have h : i < s.dicts.size := by
      rcases o with ⟨j, e, h⟩ | ⟨j, e, h⟩
      · cases e; exact h
      · cases e
    refine ⟨_, rfl, fun k => ?_, fun z oz => ?_, fun _ => rfl⟩
    · show look ((s.dicts.modify i _).getD i _).1 k = _; rw [getD_modify h, ite_eq_left rfl]; exact look_puts k _ _
    · rcases oz with ⟨j, rfl, g⟩ | ⟨j, rfl, g⟩
      · refine ⟨.inl ⟨j, rfl, by show _ < (s.dicts.modify _ _).size; rw [Array.size_modify]; exact g⟩, rfl, ?_, fun ne k => ?_⟩
        · show (!((s.dicts.modify i _).getD j _).2) = !(s.dicts.getD j _).2; rw [getD_modify g]; split <;> rfl
        · show look ((s.dicts.modify i _).getD j _).1 k = _; rw [getD_modify g, ite_eq_right fun e => ne (by rw [e])]; rfl
      · exact ⟨.inr ⟨j, rfl, g⟩, rfl, rfl, fun _ _ => rfl⟩
  made t s := by
    have e : ((s.nss.push ((match t with | .ty n => n | _ => ""), V.none)).modify s.nss.size fun p => (p.1, V.d s.dicts.size)).getD s.nss.size ("", V.none) = ((match t with | .ty n => n | _ => ""), V.d s.dicts.size) := by
      rw [getD_modify (by rw [Array.size_push]; exact Nat.lt_succ_self _), ite_eq_left rfl, getD_push_eq]
    have e' : (level os (n + 1)).dict ((level os (n + 1)).alloc t s).1 ((level os (n + 1)).putDict ((level os (n + 1)).alloc t s).1 ((level os (n + 1)).newDict ((level os (n + 1)).alloc t s).2).1 ((level os (n + 1)).newDict ((level os (n + 1)).alloc t s).2).2) = .d s.dicts.size := congrArg Prod.snd e
    refine ⟨⟨?_, .inr ⟨_, rfl, ?_⟩, rfl, ?_, ?_, ?_, fun z oz => ?_⟩, fun k => ?_⟩
    · rintro (⟨j, e, _⟩ | ⟨j, e, h⟩)
      · cases e
      · cases e; exact Nat.lt_irrefl _ h
    · show _ < ((s.nss.push _).modify _ _).size; rw [Array.size_modify, Array.size_push]; exact Nat.lt_succ_self _
    · refine fun h => ?_
      rw [e'] at h
      rcases h with ⟨j, e, h⟩ | ⟨j, e, _⟩
      · cases e; exact Nat.lt_irrefl _ h
      · cases e
    · rw [e']
      exact .inl ⟨_, rfl, by show _ < (s.dicts.push _).size; rw [Array.size_push]; exact Nat.lt_succ_self _⟩
    · exact ⟨_, e'⟩
    · rcases oz with ⟨j, rfl, g⟩ | ⟨j, rfl, g⟩
      · refine ⟨.inl ⟨j, rfl, by show _ < (s.dicts.push _).size; rw [Array.size_push]; exact Nat.lt_succ_of_lt g⟩, rfl, ?_, fun _ k => ?_⟩
        · show (!((s.dicts.push _).getD j _).2) = !(s.dicts.getD j _).2; rw [getD_push_lt g]
        · show look ((s.dicts.push _).getD j _).1 k = _; rw [getD_push_lt g]; rfl
      · refine ⟨.inr ⟨j, rfl, by show _ < ((s.nss.push _).modify _ _).size; rw [Array.size_modify, Array.size_push]; exact Nat.lt_succ_of_lt g⟩, ?_, rfl, fun _ _ => rfl⟩
        show (((s.nss.push _).modify _ _).getD j _).2 = (s.nss.getD j _).2
        rw [getD_modify (by rw [Array.size_push]; exact Nat.lt_succ_of_lt g), ite_eq_right (Nat.ne_of_gt g), getD_push_lt g]
    · rw [e']
      show look ((s.dicts.push _).getD _ _).1 k = none; rw [getD_push_eq]; rfl
/-- The hypothesis of `replace` about the call of the type: for SimpleNamespace, and for a subclass without methods of its own, it gives a new empty namespace. -/
theorem call_fresh (t : String) (a : t ≠ "NZ") (b : t ≠ "NB") (s : St) : ∃ r s1, (level os (n + 1)).callNo (.ty t) s = (.ok r, s1) ∧ New (level os (n + 1)) at_ Old IsD r s s1 ∧ ∀ q, at_ ((level os (n + 1)).dict r s1) q s1 = none := by
  have h := (dicts os n).made (.ty t) s
  have e : (level os (n + 1)).callNo (.ty t) s = (.ok (.ns s.nss.size), { s with nss := s.nss.push (t, .d s.dicts.size), dicts := s.dicts.push ([], false) }) := by
    show (if t = "NZ" then _ else if t = "NB" then _ else _ : M V) s = _
    rw [if_neg a, if_neg b]
  refine ⟨_, _, e, ?_⟩
  have g : (s.nss.push (t, V.none)).modify s.nss.size (fun p => (p.1, V.d s.dicts.size)) = s.nss.push (t, .d s.dicts.size) := by
    apply Array.ext
    · rw [Array.size_modify, Array.size_push, Array.size_push]
    · intro i h1 h2; rw [Array.getElem_modify]; split
      · rename_i e; subst e; simp
      · rename_i ne; rw [Array.getElem_push, Array.getElem_push]; split
        · rfl
        · rw [Array.size_push] at h2; omega
  have g : (level os (n + 1)).putDict ((level os (n + 1)).alloc (.ty t) s).1 ((level os (n + 1)).newDict ((level os (n + 1)).alloc (.ty t) s).2).1 ((level os (n + 1)).newDict ((level os (n + 1)).alloc (.ty t) s).2).2 = { s with nss := s.nss.push (t, .d s.dicts.size), dicts := s.dicts.push ([], false) } := by
    show { s with nss := (s.nss.push (t, V.none)).modify s.nss.size (fun p => (p.1, V.d s.dicts.size)), dicts := s.dicts.push ([], false) } = _; rw [g]
  dsimp only at h; rw [g] at h; exact h

/-! ### Values -/
/-- The hypothesis of `order` for contents that are ints -/
theorem order_ints (a b : Int) (c : Cmp) (s : St) : (level os (n + 1)).richCmp (.i a) (.i b) c s = (.ok ((level os (n + 1)).ofBool (cmpInt a b c)), s) := by
  show (Except.ok (V.b (ofOrd (compare a b) c)), s) = _
  congr 3; rcases Int.lt_trichotomy a b with h | h | h
  · rw [show compare a b = .lt from Int.compare_eq_lt.2 h]; cases c <;> simp [ofOrd, cmpInt] <;> omega
  · subst h; rw [show compare a a = .eq from Int.compare_eq_eq.2 rfl]; cases c <;> simp [ofOrd, cmpInt]
  · rw [show compare a b = .gt from Int.compare_eq_gt.2 h]; cases c <;> simp [ofOrd, cmpInt] <;> omega
/-- The hypothesis of `jump` and `copy` about the state, for an int that fits -/
theorem state_ints (i : Int) (a : -9223372036854775808 ≤ i) (b : i ≤ 9223372036854775807) (s : St) : (level os (n + 1)).asSsize (.i i) s = (.ok i, s) := by
  show (if -9223372036854775808 ≤ i ∧ i ≤ 9223372036854775807 then _ else _ : M Int) s = _
  rw [if_pos ⟨a, b⟩]; rfl
/-- The hypotheses of `text`: the repr() of an int changes nothing, and repr() of a namespace that is not being written begins. -/
theorem repr_ints (i : Int) (s : St) : (level os (n + 1)).repr (.i i) s = (.ok (toString i), s) := rfl
theorem enter_new (x : V) (s : St) (h : x ∉ s.active) : (level os (n + 1)).enter x s = (.ok false, { s with active := x :: s.active }) := by
  show (if x ∈ s.active then _ else _) = _; rw [if_neg h]

/-! ### Plain programs -/
def answer {α} (p : L X St α) (s : St) : Option (Except (Exc X) α) := (p.run 100 s).map (·.1)
/-- list(reversed((1, 2, 3))) -/
theorem walk_tuple : answer (do let r ← fns.revNew (level #[] 3) (.ty "reversed") (.t 0); nexts fns (level #[] 3) r 5) { tups := #[[.i 1, .i 2, .i 3]] } = some (.ok [some (.i 3), some (.i 2), some (.i 1), none, none]) := by decide +kernel
/-- SimpleNamespace({'a': 1, 'b': 2}, b=None), its repr() and that of copy.replace(x, a='z') -/
theorem repr_ns : answer (do
    let W := level #[] 6
    let x ← made fns W (.ty "types.SimpleNamespace") [.d 0] (some (.d 1))
    let a ← fns.nsRepr W x
    let y ← fns.nsReplace W x [] (some (.d 2))
    let b ← fns.nsRepr W y
    let c ← fns.nsRepr W x
    return [a, b, c]) { dicts := #[([(.str "a", .i 1), (.str "b", .i 2)], false), ([(.str "b", .none)], false), ([(.str "a", .str "z")], false)] } = some (.ok ["namespace(a=1, b=None)", "namespace(a='z', b=None)", "namespace(a=1, b=None)"]) := by decide +kernel
/-- An empty cell is less than one with None, and two empty ones are equal. -/
theorem empty_cells : answer (do
    let W := level #[] 6
    let a ← fns.cellRich W (.cell 0) (.cell 1) .lt
    let b ← fns.cellRich W (.cell 0) (.cell 2) .eq
    let c ← fns.cellRepr W (.cell 1)
    return (a, b, c)) { cells := #[none, some .none, none] } = some (.ok (.b true, .b true, "<cell at @: NoneType object at @>")) := by decide +kernel
end PyLean.CoreLibs.Sml.Real

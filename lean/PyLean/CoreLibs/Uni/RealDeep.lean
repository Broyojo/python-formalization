import PyLean.CoreLibs.Uni.Deep

/-! The hypotheses of the laws of Uni/Deep.lean hold in the world of the difftest, and some plain programs run there. -/

namespace PyLean.CoreLibs.Uni.Real
open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt PyLean.CoreLibs.Uni

/-- Everything but the classes whose metaclass has methods of its own, and the frozensets of the unions -/
def Builtin (x : V) : Prop := (∀ n, x ≠ .k n) ∧ ∀ n, x ≠ .fs n
def eqV (a b : V) : Bool := decide (a = b)
theorem hash_builtin (cs : Array Cls) {x : V} (h : Builtin x) (s : St) : hashOf cs x s = (if hashable x then .ok 0 else .error ⟨"TypeError", "unhashable type: 'dict'"⟩, s) := by
  cases x <;> first | rfl | exact absurd rfl (h.1 _) | exact absurd rfl (h.2 _)
theorem find_builtin (cs : Array Cls) {x : V} (h : Builtin x) : ∀ (l : List V) (s : St), find cs x l s = (.ok (l.any fun y => decide (y = x)), s)
  | [], _ => rfl
  | y :: l, s => by
    unfold find; by_cases e : y = x
    · rw [ite_eq_left e, List.any_cons, decide_eq_true e]; rfl
    · rw [ite_eq_right e, List.any_cons, decide_eq_false e, Bool.false_or]
      cases x <;> first | exact absurd rfl (h.1 _) | exact find_builtin cs h l s | (cases y <;> exact find_builtin cs h l s)
/-- The hypothesis Quiet holds for the builtin objects. -/
theorem quiet (cs : Array Cls) (how : Nat) : Quiet (world cs how) Builtin hashable eqV where
  hash x s h := ⟨fun t => ⟨0, by show hashOf cs x s = _; rw [hash_builtin cs h, t]; rfl⟩, fun t => ⟨_, by show hashOf cs x s = _; rw [hash_builtin cs h, t]; rfl⟩⟩
  eq x y s h _ _ := by cases x <;> first | rfl | exact absurd rfl (h.1 _) | exact absurd rfl (h.2 _)
  refl _ := decide_eq_true rfl
  has l x s _ k t := by show (match hashOf cs x s with | (.error e, s) => _ | (.ok _, s) => find cs x l s) = _; rw [hash_builtin cs k, t]; exact find_builtin cs k l s
  add l x s _ k t n := by
    show (match hashOf cs x s with | (.error e, s) => _ | (.ok _, s) => match find cs x l s with | (.ok true, s) => _ | (.ok false, s) => _ | (.error e, s) => _) = _
    rw [hash_builtin cs k, t]; show (match find cs x l s with | (.ok true, s) => _ | (.ok false, s) => _ | (.error e, s) => _) = _
    have n : (l.any fun y => decide (y = x)) = false := n
    rw [find_builtin cs k, n]
/-- What typing._type_check() makes of an object: of a str its ForwardRef -/
def checked (x : V) : V := match typeCheck x "" with | .ok v => v | .error _ => x
/-- Union['A', T, 5] is one of the programs of `build`: a str, a type variable and any other object but a tuple is ready, when typing is there; so are None's class, the classes, list[...], a sentinel and a type alias, whatever typing does. -/
theorem ready (cs : Array Cls) (s : St) : (∀ t, Ready (world cs 0) Builtin checked s (.str t)) ∧ (∀ n, Ready (world cs 0) Builtin checked s (.tv n)) ∧ (∀ t, Ready (world cs 0) Builtin checked s (.fr t)) ∧ (∀ n, Ready (world cs 0) Builtin checked s (.i n)) ∧ (∀ n, Ready (world cs 0) Builtin checked s (.dict n)) ∧
    ∀ how, (∀ n, Ready (world cs how) Builtin checked s (.ty n)) ∧ (∀ x, Ready (world cs how) Builtin checked s (.ga x)) ∧ Ready (world cs how) Builtin checked s .sen ∧ Ready (world cs how) Builtin checked s .ta := by
  have ch : ∀ x v, (∀ msg, typeCheck x msg = .ok v) → Checked (world cs 0) checked x s := fun x v h => ⟨_, .typing, .check, rfl, rfl, rfl, by show (typeCheck x _, s) = (.ok (checked x), s); unfold checked; rw [h, h]⟩
  refine ⟨fun t => ⟨nofun, rfl, ⟨nofun, nofun⟩, fun _ => ch _ _ fun _ => rfl⟩, fun t => ⟨nofun, rfl, ⟨nofun, nofun⟩, fun _ => ch _ _ fun _ => rfl⟩, fun t => ⟨nofun, rfl, ⟨nofun, nofun⟩, fun _ => ch _ _ fun _ => rfl⟩, fun t => ⟨nofun, rfl, ⟨nofun, nofun⟩, fun _ => ch _ _ fun _ => rfl⟩, fun t => ⟨nofun, rfl, ⟨nofun, nofun⟩, fun _ => ch _ _ fun _ => rfl⟩,
    fun how => ⟨fun _ => ⟨nofun, rfl, ⟨nofun, nofun⟩, fun n => absurd (.inr (.inl rfl)) n⟩, fun _ => ⟨nofun, rfl, ⟨nofun, nofun⟩, fun n => absurd (.inr (.inr (.inr (.inl rfl)))) n⟩, ⟨nofun, rfl, ⟨nofun, nofun⟩, fun n => absurd (.inr (.inr (.inl rfl))) n⟩, ⟨nofun, rfl, ⟨nofun, nofun⟩, fun n => absurd (.inr (.inr (.inr (.inr (.inr rfl))))) n⟩⟩⟩
/-- What stands for them: a ForwardRef for a str, the object itself for the others -/
theorem stands (cs : Array Cls) (s : St) : (∀ t, stand (world cs 0) checked s (.str t) = .fr t) ∧ (∀ n, stand (world cs 0) checked s (.tv n) = .tv n) ∧ (∀ t, stand (world cs 0) checked s (.fr t) = .fr t) ∧ ∀ n, stand (world cs 0) checked s (.ty n) = .ty n :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
/-- The tuples, frozensets and unions that are there -/
def look : Look V St where
  tup o s := match o with | .t n => s.tuples[n]? | _ => none
  fs o s := match o with | .fs n => s.sets[n]? | _ => none
  un o s := match o with | .u n => s.unions[n]? | _ => none
theorem push_old {α : Type} {l : Array α} {n : Nat} {x a : α} (h : l[n]? = some a) : (l.push x)[n]? = some a := by
  have := (Array.getElem?_eq_some_iff.1 h).1; rw [Array.getElem?_push, ite_eq_right (by omega)]; exact h
theorem heap (cs : Array Cls) (how : Nat) : Heap (world cs how) look where
  items o l s h := by cases o <;> first | (cases h; done) | (show Array.getD _ _ _ = _; rw [Array.getD_eq_getD_getElem?]; rw [show s.tuples[_]? = some l from h]; rfl)
  union o x s h := by cases o <;> first | (cases h; done) | (refine ⟨rfl, ?_⟩; show Array.getD _ _ _ = _; rw [Array.getD_eq_getD_getElem?]; rw [show s.unions[_]? = some x from h]; rfl)
  newTuple l s := ⟨by show (s.tuples.push l)[s.tuples.size]? = _; simp, fun o m h => by cases o <;> first | (cases h; done) | exact push_old h, fun _ _ => id, fun _ _ => id⟩
  newFrozen l s := ⟨by show (s.sets.push l)[s.sets.size]? = _; simp, fun _ _ => id, fun o m h => by cases o <;> first | (cases h; done) | exact push_old h, fun _ _ => id⟩
  newUnion x s := ⟨by show (s.unions.push x)[s.unions.size]? = _; simp, by show s.unions[s.unions.size]? = none; simp, fun _ _ => id, fun _ _ => id, fun o m h => by cases o <;> first | (cases h; done) | exact push_old h⟩
theorem within_builtin (cs : Array Cls) (m : List V) : ∀ (l : List V) (s : St), (∀ x ∈ l, Builtin x) → within cs m l s = (.ok (l.all fun x => m.any fun y => decide (y = x)), s)
  | [], _, _ => rfl
  | x :: l, s, h => by
    unfold within; rw [find_builtin cs (h x List.mem_cons_self), List.all_cons]
    cases m.any fun y => decide (y = x)
    · rfl
    · exact within_builtin cs m l s fun z k => h z (List.mem_cons_of_mem _ k)
theorem places_mem (cs : Array Cls) (l : List V) (x : V) : x ∈ places cs l ↔ x ∈ l := by
  unfold places; dsimp only
  split
  · rename_i h; exact ⟨h.1 x, h.2 x⟩
  · exact Iff.rfl
theorem inside_same (H : V → Bool) {l m : List V} : inside H eqV l m = l.all fun x => m.any fun y => decide (y = x) := by
  rw [Bool.eq_iff_iff, inside_iff]; simp only [List.all_eq_true, List.any_eq_true]
  refine forall_congr' fun x => forall_congr' fun _ => exists_congr fun y => and_congr_right fun _ => ?_
  unfold like1 eqV; by_cases e : y = x
  · subst e; simp
  · simp [e]
/-- The hypothesis Frozens holds for the frozensets of builtin objects. -/
theorem frozens (cs : Array Cls) (how : Nat) : Frozens (world cs how) look Builtin hashable eqV where
  symm a b := decide_eq_decide.2 eq_comm
  trans a b c e f := decide_eq_true ((of_decide_eq_true e).trans (of_decide_eq_true f))
  hash a b l m s ha hb _ _ _ _ _ := by cases a <;> first | (cases ha; done) | (cases b <;> first | (cases hb; done) | exact ⟨1, _, _, rfl, rfl⟩)
  eq a b l m s ha hb nab kl km dl dm := by
    cases a <;> first | (cases ha; done) | skip
    rename_i n
    cases b <;> first | (cases hb; done) | skip
    rename_i k
    show setEq cs n k s = _
    have ga : s.sets.getD n [] = l := by rw [Array.getD_eq_getD_getElem?, show s.sets[n]? = some l from ha]; rfl
    have gb : s.sets.getD k [] = m := by rw [Array.getD_eq_getD_getElem?, show s.sets[k]? = some m from hb]; rfl
    have sy : ∀ a b, eqV a b = eqV b a := fun a b => decide_eq_decide.2 eq_comm
    have tr : ∀ a b c, eqV a b = true → eqV b c = true → eqV a c = true := fun a b c e f => decide_eq_true ((of_decide_eq_true e).trans (of_decide_eq_true f))
    unfold setEq; dsimp only; rw [ga, gb]
    by_cases len : l.length = m.length
    · rw [ite_eq_right (not_not_intro len)]
      have zero : ∀ {l : List V}, (∀ x ∈ l, Builtin x ∧ hashable x = true) → l.map (hashNo cs) = List.replicate l.length 0 := fun {l} h =>
        List.eq_replicate_iff.2 ⟨List.length_map _, fun b mb => by obtain ⟨x, mx, e⟩ := List.mem_map.1 mb; rw [← e]; have := (h x mx).1; cases x <;> first | rfl | exact absurd rfl (this.1 _)⟩
      rw [ite_eq_right fun h => h.2.2 (by rw [zero kl, zero km, len])]
      rw [within_builtin cs m _ s fun x h => (kl x ((places_mem cs l x).1 h)).1]
      have e1 : ((places cs l).all fun x => m.any fun y => decide (y = x)) = inside hashable eqV l m := by
        rw [inside_same, Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
        exact forall_congr' fun x => ⟨fun h k => h ((places_mem cs l x).2 k), fun h k => h ((places_mem cs l x).1 k)⟩
      rw [e1]; unfold alike2
      cases i : inside hashable eqV l m with
      | false => rfl
      | true =>
        suffices inside hashable eqV m l = true by rw [this]; rfl
        refine inside_iff.2 fun x mx => ?_
        refine Classical.byContradiction fun no => ?_
        have d : Distinct hashable eqV (x :: l) := List.pairwise_cons.2 ⟨fun a ma => by
          cases e : (hashable x == hashable a) && eqV x a with
          | false => rfl
          | true => exact absurd ⟨a, ma, by rw [like1_symm sy]; exact e⟩ no, dl⟩
        have := short sy tr (x :: l) m d fun z mz => by
          rcases List.mem_cons.1 mz with rfl | mz
          · exact ⟨z, mx, by unfold like1 eqV; simp⟩
          · exact inside_iff.1 i z mz
        rw [List.length_cons] at this; omega
    · rw [ite_eq_left len]
      have : alike2 hashable eqV l m = false := by
        cases e : alike2 hashable eqV l m with
        | false => rfl
        | true => unfold alike2 at e; obtain ⟨e1, e2⟩ := Bool.and_eq_true_iff.1 e; exact absurd (Nat.le_antisymm (short sy tr _ _ dl (inside_iff.1 e1)) (short sy tr _ _ dm (inside_iff.1 e2))) len
      rw [this]

def text (p : L X St String) : Option (Option String) := (p.run 100 {}).map fun r => match r.1 with | .ok t => some t | .error _ => none
/-- int | str == str | int, and != -/
theorem order_free : let W := world #[] 0; (text do let a ← fns.typeOr W (.ty "int") (.ty "str"); let b ← fns.typeOr W (.ty "str") (.ty "int"); let r ← fns.compare W a b .eq; let q ← fns.compare W a b .ne; return shown r ++ shown q) = some (some "truefalse") := by decide +kernel
/-- repr(Union[int, None, int | str, list[int]]) -/
theorem shows : let W := world #[] 0; (text do
    let a ← fns.typeOr W (.ty "int") (.ty "str"); let t ← make (W.newTuple [.ty "int", .none, a, .ga (.ty "int")]); let u ← fns.fromTuple W t; fns.repr W u) = some (some "int | None | str | list[int]") := by decide +kernel
/-- repr(Union['A', int, None]) and repr((int | None) | T): a str has become its ForwardRef. -/
theorem forward : let W := world #[] 0; (text do
    let t ← make (W.newTuple [.str "A", .ty "int", .none]); let u ← fns.fromTuple W t; fns.repr W u) = some (some "ForwardRef('A') | int | None") ∧
    (text do let u ← fns.typeOr W (.ty "int") .none; let v ← fns.nbOr W u (.tv 0); fns.repr W v) = some (some "int | None | ~T0") := by decide +kernel
end PyLean.CoreLibs.Uni.Real

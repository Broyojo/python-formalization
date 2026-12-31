import PyLean.CoreLibs.Mnw.Laws

/-! The functions of Mnw have the laws. -/

namespace PyLean.CoreLibs.Mnw
open PyLean.CoreLibs.Flp (Exc T cs)

variable {O S : Type} [DecidableEq O] (W : World O S)
theorem after_eq {α β : Type} (r : Except (Exc O) α × St O S) (k : α → St O S → Res O S β) : after r k = match r with | (.error e, s) => (.error (.plain e), s) | (.ok a, s) => k a s := rfl
theorem on_on (s : St O S) (m : O) (f g : Mod O → Mod O) : (s.on m f).on m g = s.on m fun r => g (f r) := by
  unfold St.on; dsimp only; congr 1; funext x; split <;> simp_all
theorem on_congr (s : St O S) (m : O) {f g : Mod O → Mod O} (h : ∀ r, f r = g r) : s.on m f = s.on m g := by rw [funext h]

theorem ready_iff (r : Mod O) (f : Nat) : (f ≠ 0 ∧ (r.size ≤ 0 ∨ r.state ≠ none)) ↔ Ready r f := by
  unfold Ready
  refine and_congr_right fun _ => ⟨fun h ⟨a, b⟩ => h.elim (fun c => by omega) (fun c => c b), fun h => ?_⟩
  by_cases c : r.size ≤ 0
  · exact .inl c
  · exact .inr fun d => h ⟨by omega, d⟩

/-- The variables of the loop are what the slots say that were read. -/
def Inv (original : Option Nat) (l : Items) (v : Vars) : Prop :=
  v.create = value l 84 0 ∧ v.multiple = value l 86 1 ∧ v.token = value l 110 0 ∧ v.exec = (if original = none then value l 85 0 else 0) ∧ v.like = like W original l ∧ v.seen = l.map (·.1)
theorem value_cons (i : Nat × Nat) (l : Items) (id d : Nat) : value (i :: l) id d = if id = i.1 then i.2 else value l id d := by
  obtain ⟨a, b⟩ := i; unfold value; rw [List.lookup_cons]
  by_cases h : id = a
  · rw [if_pos h, h]; simp
  · rw [if_neg h, show (id == a) = false by simpa using h]
theorem contains_has (l : Items) (id : Nat) : (l.map (·.1)).contains id = has l id := by
  unfold has; induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.contains_cons, List.any_cons, ih, Bool.beq_comm]; rfl
theorem member_none (name : T) (id : Nat) (m : String) (same : Def → Bool) (d : Def) (k : Def → Def) : setMember_ (conflict_ W name none same id m) d k = .ok (k d) := rfl
theorem member_some (name : T) (p id : Nat) (m : String) (same : Def → Bool) (k : Def → Def) (h : same (W.defs p) = true → k (W.defs p) = W.defs p) :
    setMember_ (conflict_ W name (some p) same id m) (W.defs p) k = if same (W.defs p) = true then .ok (W.defs p) else .error (module name (cs ": " ++ cs (Slt.names.getD id "") ++ cs " conflicts with PyModuleDef." ++ cs m)) := by
  unfold setMember_ conflict_ module; dsimp only
  cases e : same (W.defs p) with
  | true => simp [h e]
  | false => simp

/-- One slot: refused with the text of the law, or the variables follow. -/
def Follows (name : T) (original : Option Nat) (l : Items) (id w : Nat) : Except T Vars → Prop
  | .error t => objection W name original l id w = some t
  | .ok v => objection W name original l id w = none ∧ Inv W original ((id, w) :: l) v
theorem slot_other (name : T) (original : Option Nat) (id w : Nat) (v : Vars) (h : ¬(id = 84 ∨ id = 85 ∨ id = 86 ∨ id = 87 ∨ id = 110 ∨ id = 100 ∨ id = 101 ∨ id = 102 ∨ id = 103 ∨ id = 104 ∨ id = 105 ∨ id = 106)) :
    slot_ W name original id w v = .ok v := by unfold slot_; split <;> first | (exfalso; omega) | rfl
theorem inv_step {original : Option Nat} {l : Items} {id w : Nat} {v : Vars} (a : v.create = if id = 84 then w else value l 84 0) (b : v.multiple = if id = 86 then w else value l 86 1) (c : v.token = if id = 110 then w else value l 110 0)
    (d : v.exec = if original = none then (if id = 85 then w else value l 85 0) else 0) (e : v.like = like W original ((id, w) :: l)) (f : v.seen = id :: l.map (·.1)) : Inv W original ((id, w) :: l) v := by
  have k : ∀ i d, value ((id, w) :: l) i d = if id = i then w else value l i d := fun i d => by
    rw [value_cons]; by_cases h : i = id
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (Ne.symm h)]
  exact ⟨by rw [a, k], by rw [b, k], by rw [c, k], by rw [d, k], e, f⟩
theorem slot_ok (name : T) (original : Option Nat) (l : Items) (v : Vars) (id w : Nat) (h : Inv W original l v) : Follows W name original l id w (slot_ W name original id w { v with seen := id :: v.seen }) := by
  obtain ⟨a, b, c, d, e, f⟩ := h
  by_cases o : ¬(id = 84 ∨ id = 85 ∨ id = 86 ∨ id = 87 ∨ id = 110 ∨ id = 100 ∨ id = 101 ∨ id = 102 ∨ id = 103 ∨ id = 104 ∨ id = 105 ∨ id = 106)
  · rw [slot_other W _ _ _ _ _ o]
    have m : members.lookup id = none := by
      unfold members; simp only [List.lookup_cons]
      rw [show (id == 100) = false by simp; omega, show (id == 101) = false by simp; omega, show (id == 102) = false by simp; omega, show (id == 103) = false by simp; omega, show (id == 104) = false by simp; omega, show (id == 105) = false by simp; omega, show (id == 106) = false by simp; omega]; rfl
    refine ⟨?_, inv_step W (by rw [if_neg (by omega)]; exact a) (by rw [if_neg (by omega)]; exact b) (by rw [if_neg (by omega)]; exact c) (by rw [if_neg (show ¬id = 85 by omega)]; exact d) ?_ (by rw [← f])⟩
    · unfold objection; cases original with
      | none => exact if_neg (by omega)
      | some p => dsimp only; rw [if_neg (by omega), m]
    · refine e.trans ?_
      unfold like; cases original with
      | none => simp only [value_cons]; simp only [show (100 = id) = False by simp; omega, show (101 = id) = False by simp; omega, show (102 = id) = False by simp; omega, show (103 = id) = False by simp; omega, show (104 = id) = False by simp; omega, show (105 = id) = False by simp; omega, show (106 = id) = False by simp; omega, if_false]
      | some p => rfl
  cases original with
  | none =>
    rw [if_pos rfl] at d
    rcases Classical.not_not.1 o with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    case inr.inl =>
      show Follows _ _ _ _ _ _ (if v.exec ≠ 0 then _ else _)
      rw [d]
      split
      · next h => exact if_pos ⟨rfl, h⟩
      · next h => exact ⟨if_neg fun x => h x.2, inv_step W a b c rfl (e.trans rfl) (by rw [← f])⟩
    all_goals exact ⟨rfl, inv_step W (by first | exact a | rfl) (by first | exact b | rfl) (by first | exact c | rfl) (by first | exact d | rfl) (by first | exact e.trans rfl | (dsimp only; rw [e]; rfl)) (by rw [← f])⟩
  | some p =>
    rw [if_neg nofun] at d
    have e : v.like = W.defs p := e
    have mem : ∀ (k : Nat) (m : String) (same : Def → Nat → Bool) (g : Def → Def), members.lookup k = some (m, same) → k ≠ 110 → k ≠ 84 → k ≠ 86 → (same (W.defs p) w = true → g (W.defs p) = W.defs p) →
        Follows W name (some p) l k w ((setMember_ (conflict_ W name (some p) (fun d => same d w) k m) v.like g).map fun d => { v with like := d, seen := k :: v.seen }) := by
      intro k m same g h n n1 n2 q
      rw [e, member_some W _ _ _ _ _ _ q]
      cases r : same (W.defs p) w with
      | true =>
        refine ⟨?_, inv_step W (by rw [if_neg n1]; exact a) (by rw [if_neg n2]; exact b) (by rw [if_neg n]; exact c) d rfl (by rw [← f])⟩
        unfold objection; dsimp only; rw [if_neg fun x => n x.1, h]; exact if_pos r
      | false =>
        show objection W name (some p) l k w = _
        unfold objection; dsimp only; rw [if_neg fun x => n x.1, h]; exact if_neg (by rw [r]; decide)
    rcases Classical.not_not.1 o with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨rfl, inv_step W rfl b c d e (by rw [← f])⟩
    · exact ⟨rfl, inv_step W a b c d e (by rw [← f])⟩
    · exact ⟨rfl, inv_step W a rfl c d e (by rw [← f])⟩
    · exact ⟨rfl, inv_step W a b c d e (by rw [← f])⟩
    · show Follows _ _ _ _ _ _ (if some p ≠ none ∧ some p ≠ some w then _ else _)
      split
      · next h => exact if_pos ⟨rfl, fun x => h.2 (by rw [x])⟩
      · next h =>
        have h : w = p := Classical.byContradiction fun x => h ⟨nofun, fun y => x (Option.some.inj y).symm⟩
        exact ⟨if_neg fun x => x.2 h, inv_step W a b rfl d e (by rw [← f])⟩
    · exact mem 100 "m_name" _ (fun d => { d with name := w }) rfl (by decide) (by decide) (by decide) fun h => by 
        have h : (W.defs p).name = w := of_decide_eq_true h
        rw [← h]
    · exact mem 101 "m_doc" _ (fun d => { d with doc := w }) rfl (by decide) (by decide) (by decide) fun h => by 
        have h : (W.defs p).doc = w := of_decide_eq_true h
        rw [← h]
    · exact mem 102 "m_size" _ (fun d => { d with size := ssize w }) rfl (by decide) (by decide) (by decide) fun h => by 
        have h : (W.defs p).size = ssize w := of_decide_eq_true h
        rw [← h]
    · exact mem 103 "m_methods" _ (fun d => { d with methods := w }) rfl (by decide) (by decide) (by decide) fun h => by 
        have h : (W.defs p).methods = w := of_decide_eq_true h
        rw [← h]
    · exact mem 104 "m_traverse" _ (fun d => { d with traverse := w }) rfl (by decide) (by decide) (by decide) fun h => by 
        have h : (W.defs p).traverse = w := of_decide_eq_true h
        rw [← h]
    · exact mem 105 "m_clear" _ (fun d => { d with clear := w }) rfl (by decide) (by decide) (by decide) fun h => by 
        have h : (W.defs p).clear = w := of_decide_eq_true h
        rw [← h]
    · exact mem 106 "m_free" _ (fun d => { d with free := w }) rfl (by decide) (by decide) (by decide) fun h => by 
        have h : (W.defs p).free = w := of_decide_eq_true h
        rw [← h]

/-- The loop: the same exception in the same state, or variables that follow from the slots -/
theorem read_ok (name : T) (original : Option Nat) : ∀ (fs : List (Op O S (Nat × Nat))) (l : Items) (v : Vars) (s : St O S), Inv W original l v →
    (∃ e s', read_ W name original fs v s = (.error e, s') ∧ walked W name original fs l s = (.error e, s')) ∨
    ∃ v' l' s', read_ W name original fs v s = (.ok v', s') ∧ walked W name original fs l s = (.ok l', s') ∧ Inv W original l' v' := by
  intro fs; induction fs with
  | nil => intro l v s h; exact .inr ⟨v, l, s, rfl, rfl, h⟩
  | cons f fs ih =>
    intro l v s h
    unfold read_ walked after
    generalize f s = r; obtain ⟨r, s1⟩ := r
    cases r with
    | error e => exact .inl ⟨_, _, rfl, rfl⟩
    | ok i =>
      obtain ⟨id, w⟩ := i
      dsimp only
      have q : (if id = 109 then W.abi w name s1 else (.ok (), s1)) = ifSo (id = 109) (W.abi w name) s1 := rfl
      rw [q]; generalize ifSo (id = 109) (W.abi w name) s1 = r; obtain ⟨r, s2⟩ := r
      cases r with
      | error e => exact .inl ⟨_, _, rfl, rfl⟩
      | ok _ =>
        dsimp only
        have k := slot_ok W name original l v id w h
        generalize slot_ W name original id w { v with seen := id :: v.seen } = r at k ⊢
        cases r with
        | error t => exact .inl ⟨_, _, rfl, by rw [show objection W name original l id w = some t from k]; rfl⟩
        | ok v' => rw [k.1]; exact ih _ _ _ k.2

theorem track_ok (m : O) (s : St O S) : ∃ g h, trackModule_ m s = { s with tag := g, tracked := h } ∧ h m = true ∧ (∀ x, x ≠ m → h x = s.tracked x) ∧ ∀ x k, (g x).testBit k = true ↔ (s.tag x).testBit k = true ∨ (k = 2 ∧ (s.mods m).dict = some x) := by
  unfold trackModule_
  cases e : (s.mods m).dict with
  | none => exact ⟨s.tag, _, rfl, if_pos rfl, fun x h => if_neg h, fun x k => ⟨.inl, fun a => a.elim (fun a => a) fun a => nomatch a.2⟩⟩
  | some d =>
    refine ⟨_, _, rfl, if_pos rfl, fun x h => if_neg h, fun x k => ?_⟩
    dsimp only
    by_cases h : x = d
    · subst x; rw [if_pos rfl, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_iff]
      exact or_congr .rfl ⟨fun a => ⟨a.symm, rfl⟩, fun a => a.1.symm⟩
    · rw [if_neg h]; exact ⟨.inl, fun a => a.elim (fun a => a) fun a => absurd (Option.some.inj a.2).symm h⟩
theorem notrack_ok (mt : O) (s : St O S) : newNotrack_ W mt s = after (W.alloc mt s) fun m s => after (W.newDict (s.on m fun r => { dict := r.dict })) fun d s => (.ok m, s.on m fun r => { r with dict := some d }) := by
  unfold newNotrack_ after
  generalize W.alloc mt s = r; obtain ⟨r, s⟩ := r
  cases r with
  | error e => rfl
  | ok m =>
    dsimp only
    generalize W.newDict _ = r; obtain ⟨r, s⟩ := r
    cases r <;> rfl
theorem fill_ok (m : O) (p : Nat) (s : St O S) : fill_ W m p s = dressed W m (W.addFunctions m) (W.defs p) s fun s =>
    (.ok m, s.on m fun r => { r with token := p, tokenIsDef := true, size := (W.defs p).size, traverse := (W.defs p).traverse, clear := (W.defs p).clear, free := (W.defs p).free }) := by
  unfold fill_ dressed after ifSo copyMembers_; dsimp only; simp only [on_on]
  generalize (if (W.defs p).methods ≠ 0 then W.addFunctions m (W.defs p).methods s else (.ok (), s)) = r; obtain ⟨r, s⟩ := r
  cases r with
  | error e => rfl
  | ok _ =>
    dsimp only
    generalize (if (W.defs p).doc ≠ 0 then W.setDoc m (W.defs p).doc s else (.ok (), s)) = r; obtain ⟨r, s⟩ := r
    cases r <;> rfl
theorem created_ok (p : Nat) (version : Int) (s : St O S) : createInitialized_ W p version s =
    after (W.checkApi (W.text (W.defs p).name) version (defInit_ p s).2) fun _ s =>
    barring (if (W.defs p).slots = 0 then none else some (module (W.text (W.defs p).name) (cs ": PyModule_Create is incompatible with m_slots"))) s <|
    chain (new_ W (W.resolve (W.defs p).name s).1 (W.resolve (W.defs p).name s).2) fun m s =>
    if 0 < (W.defs p).size ∧ W.enough (W.defs p).size = false then (.error (.plain (.msg "MemoryError" [])), s) else
    dressed W m (W.addFunctions m) (W.defs p) (if 0 < (W.defs p).size then s.on m fun r => { r with state := some (List.replicate (W.defs p).size.toNat 0) } else s) fun s =>
    (.ok m, s.on m fun r => { r with token := p, tokenIsDef := true, size := (W.defs p).size, traverse := (W.defs p).traverse, clear := (W.defs p).clear, free := (W.defs p).free }) := by
  unfold createInitialized_ after; dsimp only
  generalize W.checkApi _ _ _ = r; obtain ⟨r, s1⟩ := r
  cases r with
  | error e => rfl
  | ok _ =>
    dsimp only
    by_cases h : (W.defs p).slots = 0
    · rw [if_neg (fun x => x h), if_pos h]
      show _ = chain _ _
      unfold chain
      dsimp only
      generalize new_ W (W.resolve (W.defs p).name s1).1 (W.resolve (W.defs p).name s1).2 = r; obtain ⟨r, s3⟩ := r
      cases r with
      | error e => rfl
      | ok m =>
        dsimp only; simp only [fill_ok, gt_iff_lt]
        by_cases z : 0 < (W.defs p).size
        · rw [if_pos z, if_pos z]
          by_cases q : W.enough (W.defs p).size = false
          · rw [if_pos q, if_pos ⟨z, q⟩]; rfl
          · rw [if_neg q, if_neg fun x => q x.2]
        · rw [if_neg z, if_neg z, if_neg fun x => z x.1]
    · rw [if_pos h, if_neg h]; rfl
theorem make_ok (name : T) (nameobj spec : O) (c p : Nat) (s : St O S) : make_ W name nameobj spec c p s = if c = 0 then newObject_ W nameobj s else Created name (W.create c spec p s) := by
  unfold make_
  by_cases h : c = 0
  · rw [if_neg (fun x => x h), if_pos h]
  · rw [if_pos h, if_neg h]; generalize W.create c spec p s = r; obtain ⟨⟨a, b⟩, s⟩ := r; cases a <;> cases b <;> rfl
theorem tail_ok (nameobj m : O) (d : Def) (s : St O S) : tail_ W nameobj m d s = dressed W m (W.addMethods m nameobj) d s fun s => (.ok m, s) := by
  unfold tail_ dressed after ifSo
  generalize (if d.methods ≠ 0 then W.addMethods m nameobj d.methods s else (.ok (), s)) = r; obtain ⟨r, s⟩ := r
  cases r with
  | error e => rfl
  | ok _ =>
    dsimp only
    generalize (if d.doc ≠ 0 then W.setDoc m d.doc s else (.ok (), s)) = r; obtain ⟨r, s⟩ := r
    cases r <;> rfl
theorem first_yes {b : Bool} {t : T} {l : List (Bool × T)} (h : b = true) : firstOf ((b, t) :: l) = some t := by rw [firstOf, if_pos h]
theorem first_no {b : Bool} {t : T} {l : List (Bool × T)} (h : ¬b = true) : firstOf ((b, t) :: l) = firstOf l := by rw [firstOf, if_neg h]
theorem finish_ok (name : T) (nameobj m : O) (original : Option Nat) (l : Items) (v : Vars) (s : St O S) (h : Inv W original l v) : finish_ W name nameobj m original v s =
    barring (if W.isModule m = true then none else misfit W name original l) s
      (dressed W m (W.addMethods m nameobj) (like W original l) (if W.isModule m = true then s.on m (keeps W original l) else s) fun s => (.ok m, s)) := by
  obtain ⟨-, -, c, d, e, f⟩ := h
  have tail : ∀ s, tail_ W nameobj m v.like s = dressed W m (W.addMethods m nameobj) (like W original l) s fun s => (.ok m, s) := fun s => by rw [e]; exact tail_ok W nameobj m _ s
  unfold finish_; dsimp only; simp only [tail, on_on, copyMembers_]
  by_cases h : W.isModule m = true
  · simp only [if_pos h]
    show dressed W m _ _ _ _ = dressed W m _ _ _ _
    congr 1
    cases original with
    | none => simp only [on_on]; exact on_congr s m fun r => by unfold keeps; simp [c, d, e]
    | some p => simp only [on_on]; exact on_congr s m fun r => by unfold keeps; simp [c, d, e]
  · simp only [if_neg h, f, contains_has, c, e]
    unfold misfit; dsimp only
    have q : ((like W original l).size > 0 ∨ (like W original l).traverse ≠ 0 ∨ (like W original l).clear ≠ 0 ∨ (like W original l).free ≠ 0) ↔ (decide (0 < (like W original l).size) || (like W original l).traverse != 0 || (like W original l).clear != 0 || (like W original l).free != 0) = true := by
      simp [or_assoc]
    by_cases x : (decide (0 < (like W original l).size) || (like W original l).traverse != 0 || (like W original l).clear != 0 || (like W original l).free != 0) = true
    · rw [if_pos (q.2 x)]; rw [first_yes x]; rfl
    · rw [if_neg fun y => x (q.1 y)]; rw [first_no x]
      by_cases y : has l 85 = true
      · rw [if_pos y]; rw [first_yes y]; rfl
      · rw [if_neg y]; rw [first_no y]
        by_cases z : value l 110 0 = 0
        · rw [if_neg (fun x => x z)]; unfold firstOf; rw [if_neg (by simp [z])]; rfl
        · rw [if_pos z]; rw [first_yes (by simpa using z)]; rfl
theorem from_ok (slots : Nat) (spec : O) (version : Int) (original : Option Nat) (s : St O S) (src : Src) (d : Def)
    (h : (if slots ≠ 0 then (.array slots, {}) else (.legacy (original.getD 0), W.defs (original.getD 0)) : Src × Def) = (src, d)) (k : d = like W original []) :
    fromSlots_ W slots spec version original s = FromSlots fns W src spec version original s := by
  unfold fromSlots_ FromSlots after
  generalize W.getName spec s = r; obtain ⟨r, s1⟩ := r
  cases r with
  | error e => rfl
  | ok n =>
    dsimp only
    cases W.asUTF8 n with
    | error e => rfl
    | ok name =>
      dsimp only
      generalize W.checkApi name version s1 = r; obtain ⟨r, s2⟩ := r
      cases r with
      | error e => rfl
      | ok _ =>
        dsimp only; rw [h]; dsimp only
        have i : Inv W original [] { like := d } := ⟨rfl, rfl, rfl, by cases original <;> rfl, k, rfl⟩
        rcases read_ok W name original (W.steps src name) [] { like := d } s2 i with ⟨e, s3, a, b⟩ | ⟨v, l, s3, a, b, i⟩
        · rw [a, b]; rfl
        · rw [a, b]; show _ = barring _ _ _; dsimp only
          have ⟨i1, i2, i3, i4, i5, i6⟩ := i
          rw [i6, contains_has, i5, i2, i1]
          unfold refusal
          by_cases x : original = none ∧ has l 109 = false
          · rw [if_pos x]; unfold firstOf; rw [if_pos (by simp [x.1, x.2])]; rfl
          · rw [if_neg x]; rw [first_no (by simpa using x)]
            by_cases y : (like W original l).size < 0
            · rw [if_pos y]; rw [first_yes (by simpa using y)]; rfl
            · rw [if_neg y]; rw [first_no (by simpa using y)]
              have z : (if value l 86 1 = 0 then (if W.isMain = false then W.subinterp name s3 else (.ok (), s3)) else if value l 86 1 ≠ 2 ∧ W.ownGil = true ∧ W.isMain = false then W.subinterp name s3 else (.ok (), s3)) = ifSo (Foreign W (value l 86 1)) (W.subinterp name) s3 := by
                unfold ifSo Foreign
                by_cases a : value l 86 1 = 0
                · rw [if_pos a]; simp [a]
                · rw [if_neg a]; by_cases b : W.isMain = false <;> simp [a, b]
              rw [z]
              show _ = after _ _
              unfold after
              generalize ifSo (Foreign W (value l 86 1)) (W.subinterp name) s3 = r; obtain ⟨r, s4⟩ := r
              cases r with
              | error e => rfl
              | ok _ =>
                dsimp only; rw [make_ok]
                show _ = chain (if value l 84 0 = 0 then newObject_ W n s4 else _) _
                unfold chain
                generalize (if value l 84 0 = 0 then newObject_ W n s4 else Created name (W.create (value l 84 0) spec (original.getD 0) s4)) = r; obtain ⟨r, s5⟩ := r
                cases r with
                | error e => rfl
                | ok m => exact finish_ok W name n m original l v s5 i

theorem law : Law fns where
  defInit d s := ⟨fun h => if_neg h, fun h => ⟨_, if_pos h, (by
      rw [if_pos rfl]; unfold setRefs_
      by_cases c : (s.heads d).refs < 2 ^ 31
      · rw [if_neg (by omega), if_pos c]
      · rw [if_pos (by omega), if_neg c]), fun x k => if_neg k⟩⟩
  dictWatcher W modified dict new s := by
    have q : (modified = true ∧ (match new with | none => false | some v => W.isLazy v) = true) ↔ (modified = true ∧ ∃ v, new = some v ∧ W.isLazy v = true) := by cases new <;> simp
    exact ⟨fun h => ⟨_, if_pos (q.2 h), if_pos rfl, fun x k => if_neg k⟩, fun h => if_neg fun x => h (q.1 x)⟩
  initWatcher f s := ⟨_, rfl, List.length_set .., fun h => by rw [show watcherId = 2 from rfl, List.getElem?_set]; simp [h], fun i h => List.getElem?_set_ne (Ne.symm h)⟩
  trackModule m s := track_ok m s
  newNotrack W mt s := notrack_ok W mt s
  newModule W mt s := by
    show newModule_ W mt s = chain (newNotrack_ W mt s) fun m s => (.ok m, trackModule_ m s)
    unfold newModule_ chain; generalize newNotrack_ W mt s = r; obtain ⟨r, s⟩ := r; cases r <;> rfl
  newObject W name s := by
    show newObject_ W name s = chain (newNotrack_ W W.moduleType s) fun m s => after (W.initDict m ((s.mods m).dict.getD m) name s) fun _ s => (.ok m, trackModule_ m s)
    unfold newObject_ chain; generalize newNotrack_ W W.moduleType s = r; obtain ⟨r, s⟩ := r
    cases r with
    | error e => rfl
    | ok m => dsimp only; unfold after; generalize W.initDict m ((s.mods m).dict.getD m) name s = r; obtain ⟨r, s⟩ := r; cases r <;> rfl
  new W name s := by
    show new_ W name s = after (W.fromString name s) fun n s => newObject_ W n s
    unfold new_ after; generalize W.fromString name s = r; obtain ⟨r, s⟩ := r; cases r <;> rfl
  copyMembers _ _ _ := rfl
  createInitialized W p version s := created_ok W p version s
  create2 W p version s := ⟨fun h => if_neg (by rw [h]; decide), fun h => if_pos h⟩
  fromSlots W spec version s := ⟨fun a h => from_ok W a spec version none s _ _ (if_pos h) rfl, fun p => from_ok W 0 spec version (some p) s _ _ (if_neg (by decide)) rfl⟩
  fromDef W p spec version s := from_ok W 0 spec version (some p) _ _ _ (if_neg (by decide)) rfl
  fromArray W a spec s := ⟨fun h => if_pos h, fun h => (if_neg h).trans (from_ok W a spec 1013 none s _ _ (if_pos h) rfl)⟩
  dealloc W verbose m s := by
    refine ⟨if verbose ≠ 0 then (match (s.mods m).name with | some n => W.destroy n { s with tracked := fun x => if x = m then false else s.tracked x } | none => { s with tracked := fun x => if x = m then false else s.tracked x }) else { s with tracked := fun x => if x = m then false else s.tracked x }, fun n v h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rw [if_pos v, h]
    · rcases h with h | h
      · exact if_neg fun x => x h
      · rw [h]; split <;> rfl
    · exact if_pos ((ready_iff _ _).2 h)
    · exact if_neg fun x => h ((ready_iff _ _).1 x)
  traverse W m s := by
    show ∃ r s1, _ ∧ _ ∧ (r ≠ 0 → traverse_ W m s = _) ∧ (r = 0 → (∀ d, _ → traverse_ W m s = _) ∧ (_ → traverse_ W m s = _))
    unfold traverse_; dsimp only; simp only [ready_iff]
    generalize e : (if Ready (s.mods m) (s.mods m).traverse then W.traverse (s.mods m).traverse m s else (0, s)) = r; obtain ⟨r, s1⟩ := r
    refine ⟨r, s1, fun h => by rw [if_pos h] at e; exact e, fun h => by rw [if_neg h] at e; cases e; exact ⟨rfl, rfl⟩, fun h => if_pos h, fun h => ⟨fun d k => ?_, fun k => ?_⟩⟩
    · rw [if_neg (fun x => x h)]; dsimp only; rw [k]; dsimp only
      split
      · rfl
      · next q => exact Prod.ext (Classical.not_not.1 q).symm rfl
    · rw [if_neg (fun x => x h)]; dsimp only; rw [k]
end PyLean.CoreLibs.Mnw

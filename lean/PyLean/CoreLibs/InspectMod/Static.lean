import PyLean.CoreLibs.InspectMod.ObjWrong

/-! Lib/inspect.py, CPython 3.15.2: `getattr_static` and its helpers, :1702-1806. Everything that these functions ask is a slot of the interpreter: the type of an object, `tp_mro`, `tp_dict`, and the dict of an instance.
The world here has no state: the questions are taken as slots that run no code. That is not so for `entry.__dict__`, :1721-1722, if the metaclass of `entry` has a `__getattribute__`: see `NoCode` and `StaticQuiet` in TextReg.lean. -/

namespace PyLean.CoreLibs.InspectMod

open PyLean PyLean.CoreLibs.Cli
set_option linter.unusedSimpArgs false

/-- What `object.__getattribute__(obj, "__dict__")` gives: nothing (an AttributeError), a dict, an object of another type with this name, or another exception, as from a member descriptor of a class that is not in the mro. -/
inductive InstD (U : Type) where
  | none
  | dict (get : PStr → Option U)
  | other (type : PStr)
  | fail (e : Exc U)
structure Stat (U : Type) where
  /-- `type(o)`; `type.__dict__["__mro__"].__get__(c)`; an item of the dict of a class. -/
  typeOf : U → U
  mro : U → List U
  dict : U → PStr → Option U
  inst : U → InstD U
  /-- `type`; whether `d`, which is `__dict__` in the dict of the class `c`, is the getset descriptor that the interpreter made for `c`, or that of `object`; whether `type(d)` is `types.MemberDescriptorType`. -/
  type_ : U
  own : U → U → Bool
  isMember : U → Bool

section
variable {U : Type} [DecidableEq U] (E : Stat U)

/-- `_shadowed_dict_from_weakref_mro_tuple`, :1727-1743. -/
def shadowMro : List U → Option U
  | [] => none
  | c :: l => match E.dict c (cs "__dict__") with
    | some d => if E.own c d then shadowMro l else some d
    | none => shadowMro l
/-- `_shadowed_dict`, :1746-1756. -/
def shadowed (c : U) : Option U := shadowMro E (E.mro c)
/-- The loop of `_check_class`, :1719-1723, and of the metaclass, :1796-1803. -/
def classLoop (a : PStr) : List U → Option U
  | [] => none
  | c :: l => if shadowed E (E.typeOf c) = none ∧ (E.dict c a).isSome then E.dict c a else classLoop a l
def checkClass (c : U) (a : PStr) : Option U := classLoop E a (E.mro c)
/-- `_check_instance`, :1710-1716. -/
def checkInstance (o : U) (a : PStr) : Except (Exc U) (Option U) := match E.inst o with
  | .none => .ok none
  | .dict g => .ok (g a)
  | .other t => .error (.py "TypeError" (cs "descriptor 'get' for 'dict' objects doesn't apply to a '" ++ t ++ cs "' object"))
  | .fail e => .error e
/-- What is asked of the instance itself, :1770-1780, with the class to look in. -/
def instPart (o : U) (a : PStr) : Except (Exc U) (Option U) × U :=
  if E.type_ ∉ E.mro (E.typeOf o) then
    (match shadowed E (E.typeOf o) with
      | none => checkInstance E o a
      | some d => if E.isMember d then checkInstance E o a else .ok none, E.typeOf o)
  else (.ok none, o)
/-- `getattr_static`, :1759-1806. -/
def getattrStatic (o : U) (a : PStr) (d : Option U) : Except (Exc U) U :=
  let p := instPart E o a
  match p.1 with
  | .error e => .error e
  | .ok ir =>
    let cr := checkClass E p.2 a
    let data (v : U) : Bool := (checkClass E (E.typeOf v) (cs "__get__")).isSome && ((checkClass E (E.typeOf v) (cs "__set__")).isSome || (checkClass E (E.typeOf v) (cs "__delete__")).isSome)
    match ir, cr with
    | some i, some c => if data c then .ok c else .ok i
    | some i, none => .ok i
    | none, some c => .ok c
    | none, none =>
      match (if o = p.2 then classLoop E a (E.mro (E.typeOf p.2)) else none), d with
      | some v, _ => .ok v
      | none, some d => .ok d
      | none, none => .error (.py "AttributeError" a)

/-! ### What they find -/

/-- The first `__dict__` in the classes that the interpreter did not make. -/
def ShadowIs (l : List U) (r : Option U) : Prop :=
  (∀ d, r = some d → ∃ pre c post, l = pre ++ c :: post ∧ E.dict c (cs "__dict__") = some d ∧ E.own c d = false ∧ ∀ x ∈ pre, ∀ y, E.dict x (cs "__dict__") = some y → E.own x y = true) ∧
  (r = none → ∀ x ∈ l, ∀ y, E.dict x (cs "__dict__") = some y → E.own x y = true)
theorem shadow_is : ∀ l : List U, ShadowIs E l (shadowMro E l)
  | [] => by simp [ShadowIs, shadowMro]
  | c :: l => by
    have ih := shadow_is l
    unfold shadowMro
    cases hd : E.dict c (cs "__dict__") with
    | none =>
      dsimp only
      refine ⟨fun d h => ?_, fun h x hx y hy => ?_⟩
      · obtain ⟨pre, x, post, e, a, b, g⟩ := ih.1 d h
        exact ⟨c :: pre, x, post, by rw [e]; rfl, a, b, fun z hz y hy => by
          rcases List.mem_cons.1 hz with rfl | hz
          · rw [hd] at hy; simp at hy
          · exact g z hz y hy⟩
      · rcases List.mem_cons.1 hx with rfl | hx
        · rw [hd] at hy; simp at hy
        · exact ih.2 h x hx y hy
    | some z =>
      dsimp only
      by_cases ho : E.own c z = true
      · rw [if_pos ho]
        refine ⟨fun d h => ?_, fun h x hx y hy => ?_⟩
        · obtain ⟨pre, x, post, e, a, b, g⟩ := ih.1 d h
          exact ⟨c :: pre, x, post, by rw [e]; rfl, a, b, fun w hw y hy => by
            rcases List.mem_cons.1 hw with rfl | hw
            · rw [hd] at hy; cases hy; exact ho
            · exact g w hw y hy⟩
        · rcases List.mem_cons.1 hx with rfl | hx
          · rw [hd] at hy; cases hy; exact ho
          · exact ih.2 h x hx y hy
      · rw [if_neg ho]
        exact ⟨fun d h => by cases h; exact ⟨[], c, l, rfl, hd, by simpa using ho, by simp⟩, by simp⟩
theorem shadow_only (l : List U) (r : Option U) (h : ShadowIs E l r) : r = shadowMro E l := by
  have h' := shadow_is E l
  have cut : ∀ (pre pre' : List U) (c c' : U) (post post' : List U) (d d' : U), pre ++ c :: post = pre' ++ c' :: post' → E.dict c (cs "__dict__") = some d → E.own c d = false → E.dict c' (cs "__dict__") = some d' → E.own c' d' = false →
      (∀ x ∈ pre, ∀ y, E.dict x (cs "__dict__") = some y → E.own x y = true) → (∀ x ∈ pre', ∀ y, E.dict x (cs "__dict__") = some y → E.own x y = true) → d = d' := by
    intro pre
    induction pre with
    | nil =>
      intro pre' c c' post post' d d' e a b a' b' g g'
      cases pre' with
      | nil => simp at e; obtain ⟨rfl, _⟩ := e; rw [a] at a'; exact Option.some.inj a'
      | cons x p => simp at e; obtain ⟨rfl, _⟩ := e; have := g' c (by simp) d a; rw [b] at this; simp at this
    | cons x p ih =>
      intro pre' c c' post post' d d' e a b a' b' g g'
      cases pre' with
      | nil => simp at e; obtain ⟨rfl, _⟩ := e; have := g x (by simp) d' a'; rw [b'] at this; simp at this
      | cons y q => simp at e; exact ih q c c' post post' d d' e.2 a b a' b' (fun z hz => g z (List.mem_cons_of_mem _ hz)) fun z hz => g' z (List.mem_cons_of_mem _ hz)
  cases hr : r with
  | none =>
    cases hm : shadowMro E l with
    | none => rfl
    | some d => obtain ⟨pre, c, post, e, a, b, _⟩ := h'.1 d hm; have := h.2 hr c (by rw [e]; simp) d a; rw [b] at this; simp at this
  | some d =>
    obtain ⟨pre, c, post, e, a, b, g⟩ := h.1 d hr
    cases hm : shadowMro E l with
    | none => have := h'.2 hm c (by rw [e]; simp) d a; rw [b] at this; simp at this
    | some d' =>
      obtain ⟨pre', c', post', e', a', b', g'⟩ := h'.1 d' hm
      rw [cut pre pre' c c' post post' d d' (by rw [← e, ← e']) a b a' b' g g']
/-- A class whose dict can be trusted: no class of its metaclass has a `__dict__` of its own. -/
def Open_ (c : U) : Prop := shadowed E (E.typeOf c) = none
/-- `Found l a v`: the first class of `l` that can be trusted and has the name `a` has the value `v` for it. -/
def Found (l : List U) (a : PStr) (v : U) : Prop := ∃ pre c post, l = pre ++ c :: post ∧ Open_ E c ∧ E.dict c a = some v ∧ ∀ x ∈ pre, Open_ E x → E.dict x a = none
def Missing (l : List U) (a : PStr) : Prop := ∀ x ∈ l, Open_ E x → E.dict x a = none
theorem classLoop_found (a : PStr) : ∀ (l : List U), (∀ v, classLoop E a l = some v ↔ Found E l a v) ∧ (classLoop E a l = none ↔ Missing E l a)
  | [] => ⟨fun v => by simp [classLoop, Found], by simp [classLoop, Missing]⟩
  | c :: l => by
    obtain ⟨i1, i2⟩ := classLoop_found a l
    unfold classLoop
    by_cases h : shadowed E (E.typeOf c) = none ∧ (E.dict c a).isSome = true
    · rw [if_pos h]
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 h.2
      refine ⟨fun w => ⟨fun e => ⟨[], c, l, rfl, h.1, e, by simp⟩, ?_⟩, ⟨fun e => ?_, fun m => m c (by simp) h.1⟩⟩
      · rintro ⟨pre, x, post, e, o, d, g⟩
        cases pre with
        | nil => simp at e; rw [e.1]; exact d
        | cons y p => simp at e; have := g y (by simp) (by rw [← e.1]; exact h.1); rw [← e.1, hv] at this; simp at this
      · rw [hv] at e; simp at e
    · rw [if_neg h]
      have hc : Open_ E c → E.dict c a = none := fun o => by
        cases hd : E.dict c a with
        | none => rfl
        | some v => exact absurd ⟨o, by rw [hd]; rfl⟩ h
      refine ⟨fun v => (i1 v).trans ⟨?_, ?_⟩, i2.trans ⟨fun m x hx => ?_, fun m x hx => m x (List.mem_cons_of_mem _ hx)⟩⟩
      · rintro ⟨pre, x, post, e, o, d, g⟩
        exact ⟨c :: pre, x, post, by rw [e]; rfl, o, d, fun y hy => by
          rcases List.mem_cons.1 hy with rfl | hy
          · exact hc
          · exact g y hy⟩
      · rintro ⟨pre, x, post, e, o, d, g⟩
        cases pre with
        | nil => simp at e; obtain ⟨rfl, _⟩ := e; rw [hc o] at d; simp at d
        | cons y p => simp at e; exact ⟨p, x, post, e.2, o, d, fun z hz => g z (List.mem_cons_of_mem _ hz)⟩
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact hc
        · exact m x hx

/-- `v` is a data descriptor: its type has `__get__`, and `__set__` or `__delete__`. -/
def Data (v : U) : Prop := let has n := ∃ w, Found E (E.mro (E.typeOf v)) (cs n) w
  has "__get__" ∧ (has "__set__" ∨ has "__delete__")
/-- The value in the instance: none for a class, and none if a class of the object has a `__dict__` of its own that is no member descriptor. -/
def InstIs (o : U) (a : PStr) (r : Except (Exc U) (Option U)) : Prop :=
  let ask := E.type_ ∉ E.mro (E.typeOf o) ∧ ∀ d, shadowed E (E.typeOf o) = some d → E.isMember d = true
  (¬ ask → r = .ok none) ∧ (ask → match E.inst o with
    | .none => r = .ok none
    | .dict g => r = .ok (g a)
    | .other t => r = .error (.py "TypeError" (cs "descriptor 'get' for 'dict' objects doesn't apply to a '" ++ t ++ cs "' object"))
    | .fail e => r = .error e)
/-- The order: a data descriptor of the class, only if the instance has the name too, where it matters; the instance; the class, or for a class its own classes; for a class then its metaclass; the default; an AttributeError. -/
def StaticIs (o : U) (a : PStr) (d : Option U) (r : Except (Exc U) U) : Prop :=
  let isClass := E.type_ ∈ E.mro (E.typeOf o)
  let l := E.mro (if isClass then o else E.typeOf o)
  ∃ i, InstIs E o a i ∧ (∀ e, i = .error e → r = .error e) ∧
    (∀ v, i = .ok (some v) → (∀ c, Found E l a c → Data E c → r = .ok c) ∧ ((¬ ∃ c, Found E l a c ∧ Data E c) → r = .ok v)) ∧
    (i = .ok none → (∀ c, Found E l a c → r = .ok c) ∧ (Missing E l a →
      let self := o = (if isClass then o else E.typeOf o)
      (∀ v, self → Found E (E.mro (E.typeOf o)) a v → r = .ok v) ∧
      ((self → Missing E (E.mro (E.typeOf o)) a) → r = match d with | some d => .ok d | none => .error (.py "AttributeError" a))))
theorem instPart_is (o : U) (a : PStr) (r : Except (Exc U) (Option U)) : InstIs E o a r ↔ r = (instPart E o a).1 := by
  unfold InstIs instPart checkInstance
  dsimp only
  by_cases h : E.type_ ∈ E.mro (E.typeOf o)
  · simp [h]
  · cases hs : shadowed E (E.typeOf o) with
    | none => cases E.inst o <;> simp [h]
    | some d => cases hm : E.isMember d <;> cases E.inst o <;> simp [h, hm]
theorem found_some {l : List U} {a : PStr} : (∃ w, Found E l a w) ↔ (classLoop E a l).isSome = true := by
  rw [Option.isSome_iff_exists]; exact ⟨fun ⟨w, h⟩ => ⟨w, ((classLoop_found E a l).1 w).2 h⟩, fun ⟨w, h⟩ => ⟨w, ((classLoop_found E a l).1 w).1 h⟩⟩
theorem static_is (o : U) (a : PStr) (d : Option U) (r : Except (Exc U) U) : StaticIs E o a d r ↔ r = getattrStatic E o a d := by
  unfold StaticIs getattrStatic
  dsimp only
  simp only [instPart_is, exists_eq_left]
  have hp : (instPart E o a).2 = if E.type_ ∈ E.mro (E.typeOf o) then o else E.typeOf o := by unfold instPart; by_cases h : E.type_ ∈ E.mro (E.typeOf o) <;> simp [h]
  have hm : (if E.type_ ∈ E.mro (E.typeOf o) then o else E.typeOf o) = o → E.mro (E.typeOf (if E.type_ ∈ E.mro (E.typeOf o) then o else E.typeOf o)) = E.mro (E.typeOf o) := fun h => by rw [h]
  rw [hp]
  generalize (if E.type_ ∈ E.mro (E.typeOf o) then o else E.typeOf o) = k at hm ⊢
  have kc := classLoop_found E a (E.mro k)
  cases (instPart E o a).1 with
  | error e => simp
  | ok i =>
    unfold checkClass
    cases i with
    | some v =>
      simp only [reduceCtorEq, false_implies, implies_true, true_and, Except.ok.injEq, Option.some.injEq, and_true, forall_eq']
      cases hc : classLoop E a (E.mro k) with
      | none =>
        dsimp only
        have no : ∀ c, ¬ Found E (E.mro k) a c := fun c h => by rw [(kc.1 c).2 h] at hc; simp at hc
        exact ⟨fun h => h.2 fun ⟨c, h, _⟩ => no c h, fun h => ⟨fun c h => absurd h (no c), fun _ => h⟩⟩
      | some c =>
        have hf := (kc.1 c).1 hc
        have uniq : ∀ c', Found E (E.mro k) a c' → c' = c := fun c' h => by have := (kc.1 c').2 h; rw [hc] at this; exact (Option.some.inj this).symm
        have hd : Data E c ↔ ((classLoop E (cs "__get__") (E.mro (E.typeOf c))).isSome && ((classLoop E (cs "__set__") (E.mro (E.typeOf c))).isSome || (classLoop E (cs "__delete__") (E.mro (E.typeOf c))).isSome)) = true := by
          unfold Data; dsimp only; rw [found_some, found_some, found_some, Bool.and_eq_true, Bool.or_eq_true]
        dsimp only
        by_cases h : Data E c
        · rw [if_pos (hd.1 h)]
          exact ⟨fun H => H.1 c hf h, fun H => ⟨fun c' hc' _ => by rw [uniq c' hc']; exact H, fun n => absurd ⟨c, hf, h⟩ n⟩⟩
        · rw [if_neg (fun h' => h (hd.2 h'))]
          exact ⟨fun H => H.2 fun ⟨c', a', b'⟩ => h (uniq c' a' ▸ b'), fun H => ⟨fun c' hc' h' => absurd (uniq c' hc' ▸ h') h, fun _ => H⟩⟩
    | none =>
      simp only [reduceCtorEq, false_implies, implies_true, true_and, Except.ok.injEq, true_implies]
      cases hc : classLoop E a (E.mro k) with
      | some c =>
        have hf := (kc.1 c).1 hc
        dsimp only
        refine ⟨fun H => H.1 c hf, fun H => ⟨fun c' h => ?_, fun m => ?_⟩⟩
        · have := (kc.1 c').2 h; rw [hc] at this; rw [H, Option.some.inj this]
        · rw [kc.2.2 m] at hc; simp at hc
      | none =>
        have no : ∀ c, ¬ Found E (E.mro k) a c := fun c h => by rw [(kc.1 c).2 h] at hc; simp at hc
        have mm := kc.2.1 hc
        dsimp only
        have t := classLoop_found E a (E.mro (E.typeOf o))
        by_cases ho : o = k
        · rw [if_pos ho]
          subst ho
          cases hx : classLoop E a (E.mro (E.typeOf o)) with
          | some v =>
            have hv := (t.1 v).1 hx
            dsimp only
            refine ⟨fun H => (H.2 mm).1 v rfl hv, fun H => ⟨fun c h => absurd h (no c), fun _ => ⟨fun w _ h => ?_, fun h => ?_⟩⟩⟩
            · have := (t.1 w).2 h; rw [hx] at this; rw [H, Option.some.inj this]
            · have := t.2.2 (h rfl); rw [hx] at this; simp at this
          | none =>
            have hv := t.2.1 hx
            have e : (match (none : Option U), d with | some v, _ => (.ok v : Except (Exc U) U) | none, some d => .ok d | none, none => .error (.py "AttributeError" a)) = match d with | some d => .ok d | none => .error (.py "AttributeError" a) := by cases d <;> rfl
            rw [e]
            refine ⟨fun H => (H.2 mm).2 fun _ => hv, fun H => ⟨fun c h => absurd h (no c), fun _ => ⟨fun w _ h => ?_, fun _ => H⟩⟩⟩
            have := (t.1 w).2 h; rw [hx] at this; simp at this
        · rw [if_neg ho]
          have e : (match (none : Option U), d with | some v, _ => (.ok v : Except (Exc U) U) | none, some d => .ok d | none, none => .error (.py "AttributeError" a)) = match d with | some d => .ok d | none => .error (.py "AttributeError" a) := by cases d <;> rfl
          rw [e]
          exact ⟨fun H => (H.2 mm).2 fun h => absurd h ho, fun H => ⟨fun c h => absurd h (no c), fun _ => ⟨fun _ h => absurd h ho, fun _ => H⟩⟩⟩
end
end PyLean.CoreLibs.InspectMod

import PyLean.TextLibs.Ut.Mock

/-! Lib/unittest/mock.py, CPython 3.15.2: _Call and call (:2564-2746), _CallList (:374-391), _calls_repr (:1100-1110) and ANY (:2530-2540), with their laws. `l` is what the tuple or list self has in it. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- `len(v)` and what the unpacking gives, for a tuple, a list, a text, a dict; None, a bool or an int has no length. -/
def itemsOr (v : V) (k : List V → M V) : M V := match itemsU v with | some l => k l | none => if plain v = true then raise (lenX v) else raise badShape
def ItemsOr (v : V) (s : S) (y : R V) (K : List V → Prop) : Prop := (∀ l, itemsU v = some l → K l) ∧ (itemsU v = none → (plain v = true → y = (.error (typeX (cs "object of type '" ++ (typeName v ++ cs "' has no len()"))), s)) ∧ (¬plain v = true → y = (.error badShape, s)))
theorem itemsOr_iff {v w s y K} {k : List V → M V} (h : ∀ l, K l ↔ y = k l w s) : ItemsOr v s y K ↔ y = itemsOr v k w s := by
  unfold ItemsOr itemsOr; refine opt_iff.trans ?_
  cases itemsU v with
  | some l => exact h l
  | none => dsimp only; rw [ite_run]; exact if_iff Iff.rfl Iff.rfl
abbrev Kall := V × V × V

/-! ### Making (:2583-2619) -/
def kallParts (name : V) : List V → M Kall
  | [n, a, k] => return (n, a, k)
  | [f, g] => do
    if (← askM "isinstance" f (cls "str")) = true then (do if (← askM "isinstance" g (cls "tuple")) = true then return (f, g, .dict .nil) else return (f, .nil, g))
    else return (name, f, g)
  | [v] => do
    if (← askM "isinstance" v (cls "str")) = true then return (v, .nil, .dict .nil)
    else if (← askM "isinstance" v (cls "tuple")) = true then return (name, v, .dict .nil) else return (name, .nil, v)
  | _ => return (name, .nil, .dict .nil)
def KallParts (name : V) (w : World) (s : S) (y : R V) (K : V → V → V → S → Prop) : List V → Prop
  | [n, a, k] => K n a k s
  | [f, g] => Ask "isinstance" f (.meth (cs "str")) w s y fun b s => (b = true → Ask "isinstance" g (.meth (cs "tuple")) w s y fun b s => (b = true → K f g (.dict .nil) s) ∧ (¬b = true → K f .nil g s)) ∧ (¬b = true → K name f g s)
  | [v] => Ask "isinstance" v (.meth (cs "str")) w s y fun b s => (b = true → K v .nil (.dict .nil) s) ∧ (¬b = true → Ask "isinstance" v (.meth (cs "tuple")) w s y fun b s => (b = true → K name v (.dict .nil) s) ∧ (¬b = true → K name .nil v s))
  | _ => K name .nil (.dict .nil) s
theorem kallParts_iff {n w s y K} {k : Kall → S → R V} (h : ∀ a b c s, K a b c s ↔ y = k (a, b, c) s) : ∀ l, KallParts n w s y K l ↔ y = Then (kallParts n l w s) k
  | [_, _, _] => h _ _ _ _
  | [_, _] => by unfold KallParts kallParts; simp only [bind_run, ite_run, then_then, then_ite]; exact ask_iff fun _ _ => if_iff (ask_iff fun _ _ => if_iff (h _ _ _ _) (h _ _ _ _)) (h _ _ _ _)
  | [_] => by unfold KallParts kallParts; simp only [bind_run, ite_run, then_then, then_ite]; exact ask_iff fun _ _ => if_iff (h _ _ _ _) (ask_iff fun _ _ => if_iff (h _ _ _ _) (h _ _ _ _))
  | [] => h _ _ _ _
  | _ :: _ :: _ :: _ :: _ => h _ _ _ _
/-- The class, value, name, parent, two, from_kall; parent and from_kall are not looked at. -/
structure NewArgs where
  c : V
  value : Option V := none
  name : Option V := none
  parent : Option V := none
  two : Option V := none
  kall : Option V := none
def kallNewU (c value name two : V) : M V := itemsOr value fun l => do
  let p ← kallParts name l
  if (← truthM two) = true then return V.list [c, V.list [p.2.1, p.2.2]] else return V.list [c, V.list [p.1, p.2.1, p.2.2]]
def kallNew (a : NewArgs) : M V := kallNewU a.c (dflt a.value .nil) (dflt a.name (st "")) (dflt a.two (.bool false))
def KallNewAt (a : NewArgs) (w : World) (s : S) (y : R V) : Prop := ∀ v, Arg a.value .nil v → ∀ n, Arg a.name (.str []) n → ∀ t, Arg a.two (.bool false) t → ItemsOr v s y fun l => KallParts n w s y (fun n p k s => Truth t w s y fun b s =>
  (b = true → y = (.ok (V.list [a.c, V.list [p, k]]), s)) ∧ (¬b = true → y = (.ok (V.list [a.c, V.list [n, p, k]]), s))) l
theorem kallNew_iff {a w s y} : KallNewAt a w s y ↔ y = kallNew a w s := by
  unfold KallNewAt kallNew; rw [one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff]; unfold kallNewU
  refine itemsOr_iff fun l => ?_
  simp only [bind_run, ite_run]; exact kallParts_iff (fun _ _ _ _ => truth_iff fun _ _ => if_iff Iff.rfl Iff.rfl) l
/-- value, name, parent, two, from_kall; value and two are not looked at. -/
structure KallInitArgs where
  value : Option V := none
  name : Option V := none
  parent : Option V := none
  two : Option V := none
  kall : Option V := none
def kallInit (a : KallInitArgs) : M V := do set "self._mock_name" (dflt a.name .none); set "self._mock_parent" (dflt a.parent .none); set "self._mock_from_kall" (dflt a.kall (.bool true)); return .none
def KallInitAt (a : KallInitArgs) (_ : World) (s : S) (y : R V) : Prop := ∀ n, Arg a.name .none n → ∀ p, Arg a.parent .none p → ∀ k, Arg a.kall (.bool true) k → y = (.ok .none, s.put [(cs "self._mock_name", n), (cs "self._mock_parent", p), (cs "self._mock_from_kall", k)])
theorem kallInit_iff {a w s y} : KallInitAt a w s y ↔ y = kallInit a w s := by
  unfold KallInitAt kallInit; rw [one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff]; simp only [bind_run, then_set, put_put]; exact Iff.rfl

/-! ### Comparing (:2622-2675) -/
def unpack3X (n : Nat) : X := valueX (if n < 3 then cs "not enough values to unpack (expected 3, got " ++ (cs (toString n) ++ cs ")") else cs "too many values to unpack (expected 3)")
/-- name, args and kwargs of self; without a name d stands for it. -/
def ownParts (d : V) : List V → M Kall | [a, k] => return (d, a, k) | [n, a, k] => return (n, a, k) | l => raise (unpack3X l.length)
def OwnParts (d : V) (s : S) (y : R V) (K : V → V → V → Prop) : List V → Prop | [a, k] => K d a k | [n, a, k] => K n a k | l => y = (.error (unpack3X l.length), s)
theorem ownParts_iff {d w s y K} {k : Kall → S → R V} (h : ∀ a b c, K a b c ↔ y = k (a, b, c) s) : ∀ l, OwnParts d s y K l ↔ y = Then (ownParts d l w s) k
  | [_, _] => h _ _ _
  | [_, _, _] => h _ _ _
  | [] => Iff.rfl
  | [_] => Iff.rfl
  | _ :: _ :: _ :: _ :: _ => Iff.rfl
def lackM (n : String) : M V := heldM n badShape
def Lack {β : Type} (s : S) (n : String) (y : R β) (K : V → Prop) : Prop := Held s n badShape y K
theorem lack_iff {β : Type} {s n w} {y : R β} {K} {k : V → S → R β} (h : ∀ v, K v ↔ y = k v s) : Lack s n y K ↔ y = Then (lackM n w s) k := held_iff h
/-- The parents of both are true and differ; q is getattr(other, '_mock_parent', None). -/
def parentsDiffer (q : V) : M Bool := do
  if (← truthM (← lackM "self._mock_parent")) = true then (do if (← truthM q) = true then (do truthM (← neM (← lackM "self._mock_parent") q)) else return false) else return false
def ParentsDiffer (q : V) (w : World) (s : S) (y : R V) (K : Bool → S → Prop) : Prop := Lack s "self._mock_parent" y fun p => Truth p w s y fun b s => (b = true → Truth q w s y fun b s => (b = true → Lack s "self._mock_parent" y fun p => NotSame p q w s y fun r s => Truth r w s y K) ∧ (¬b = true → K false s)) ∧ (¬b = true → K false s)
theorem parentsDiffer_iff {q w s y K} {k : Bool → S → R V} (h : ∀ b s, K b s ↔ y = k b s) : ParentsDiffer q w s y K ↔ y = Then (parentsDiffer q w s) k := by
  unfold ParentsDiffer parentsDiffer; simp only [bind_run, ite_run, then_then, then_ite]
  exact lack_iff fun _ => truth_iff fun _ _ => if_iff (truth_iff fun _ _ => if_iff (lack_iff fun _ => notSame_iff fun _ _ => truth_iff h) (h _ _)) (h _ _)
/-- name, args and kwargs of the other; none for more than three members -/
def otherParts : List V → M (Option Kall)
  | [] => return some (st "", .nil, .dict .nil)
  | [n, a, k] => return some (n, a, k)
  | [v] => do
    if (← askM "isinstance" v (cls "tuple")) = true then return some (st "", v, .dict .nil)
    else if (← askM "isinstance" v (cls "str")) = true then return some (v, .nil, .dict .nil) else return some (st "", .nil, v)
  | [f, g] => do
    if (← askM "isinstance" f (cls "str")) = true then (do if (← askM "isinstance" g (cls "tuple")) = true then return some (f, g, .dict .nil) else return some (f, .nil, g))
    else return some (st "", f, g)
  | _ => return none
def OtherParts (w : World) (s : S) (y : R V) (N : S → Prop) (K : V → V → V → S → Prop) : List V → Prop
  | [] => K (.str []) .nil (.dict .nil) s
  | [n, a, k] => K n a k s
  | [v] => Ask "isinstance" v (.meth (cs "tuple")) w s y fun b s => (b = true → K (.str []) v (.dict .nil) s) ∧ (¬b = true → Ask "isinstance" v (.meth (cs "str")) w s y fun b s => (b = true → K v .nil (.dict .nil) s) ∧ (¬b = true → K (.str []) .nil v s))
  | [f, g] => Ask "isinstance" f (.meth (cs "str")) w s y fun b s => (b = true → Ask "isinstance" g (.meth (cs "tuple")) w s y fun b s => (b = true → K f g (.dict .nil) s) ∧ (¬b = true → K f .nil g s)) ∧ (¬b = true → K (.str []) f g s)
  | _ => N s
theorem otherParts_iff {w s y N K} {k : Option Kall → S → R V} (h0 : ∀ s, N s ↔ y = k none s) (h : ∀ a b c s, K a b c s ↔ y = k (some (a, b, c)) s) : ∀ l, OtherParts w s y N K l ↔ y = Then (otherParts l w s) k
  | [] => h _ _ _ _
  | [_, _, _] => h _ _ _ _
  | [_] => by unfold OtherParts otherParts; simp only [bind_run, ite_run, then_then, then_ite]; exact ask_iff fun _ _ => if_iff (h _ _ _ _) (ask_iff fun _ _ => if_iff (h _ _ _ _) (h _ _ _ _))
  | [_, _] => by unfold OtherParts otherParts; simp only [bind_run, ite_run, then_then, then_ite]; exact ask_iff fun _ _ => if_iff (ask_iff fun _ _ => if_iff (h _ _ _ _) (h _ _ _ _)) (h _ _ _ _)
  | _ :: _ :: _ :: _ :: _ => h0 _
/-- None, a bool, an int, a text, () and {} -/
def bareV (v : V) : Bool := plain v || decide (v = .nil) || decide (v = .dict .nil)
/-- `a != b`, for its truth -/
def unlike (a b : V) : M Bool := if bareV a = true ∧ bareV b = true then return !sameV a b else do truthM (← call "!=" [a, b])
def Unlike (a b : V) (w : World) (s : S) (y : R V) (K : Bool → S → Prop) : Prop := (bareV a = true ∧ bareV b = true → K (!sameV a b) s) ∧ (¬(bareV a = true ∧ bareV b = true) → On (w.ask "!=" [a, b] s) y fun r s => Truth r w s y K)
theorem unlike_iff {a b w s y K} {k : Bool → S → R V} (h : ∀ b s, K b s ↔ y = k b s) : Unlike a b w s y K ↔ y = Then (unlike a b w s) k := by
  unfold Unlike unlike; simp only [ite_run, then_ite, bind_run, then_then]; exact if_iff (h _ _) (on_iff fun _ _ => truth_iff h)
/-- Members of two tuples as == of the tuples compares them: one object is equal to itself, without a question. -/
def memberEq (a b : V) : M Bool := if a = b then return true else if bareV a = true ∧ bareV b = true then return sameV a b else do truthM (← call "==" [a, b])
def MemberEq (a b : V) (w : World) (s : S) (y : R V) (K : Bool → S → Prop) : Prop := (a = b → K true s) ∧ (¬a = b → (bareV a = true ∧ bareV b = true → K (sameV a b) s) ∧ (¬(bareV a = true ∧ bareV b = true) → On (w.ask "==" [a, b] s) y fun r s => Truth r w s y K))
theorem memberEq_iff {a b w s y K} {k : Bool → S → R V} (h : ∀ b s, K b s ↔ y = k b s) : MemberEq a b w s y K ↔ y = Then (memberEq a b w s) k := by
  unfold MemberEq memberEq; simp only [ite_run, then_ite, bind_run, then_then]; exact if_iff (h _ _) (if_iff (h _ _) (on_iff fun _ _ => truth_iff h))
/-- What self has in it, other, and getattr(other, '_mock_parent', None) -/
abbrev EqArgs := List V × V × V
def kallEq (a : EqArgs) : M V := match itemsU a.2.1 with
  | none => if plain a.2.1 = true then return cls "NotImplemented" else raise badShape
  | some o => do
    let m ← ownParts (st "") a.1
    if (← parentsDiffer a.2.2) = true then return .bool false else do
      match ← otherParts o with
      | none => return .bool false
      | some t => do
        let other ← (do if (← truthM m.1) = true then unlike t.1 m.1 else return false : M Bool)
        if other = true then return .bool false
        else if (← memberEq t.2.1 m.2.1) = true then return .bool (← memberEq t.2.2 m.2.2) else return .bool false
def KallEqAt (a : EqArgs) (w : World) (s : S) (y : R V) : Prop :=
  (∀ o, itemsU a.2.1 = some o → OwnParts (.str []) s y (fun n p k => ParentsDiffer a.2.2 w s y fun b s => (b = true → y = (.ok (.bool false), s)) ∧ (¬b = true →
    OtherParts w s y (fun s => y = (.ok (.bool false), s)) (fun n' p' k' s =>
      let rest := fun s => MemberEq p' p w s y fun b s => (b = true → MemberEq k' k w s y fun b s => y = (.ok (.bool b), s)) ∧ (¬b = true → y = (.ok (.bool false), s))
      Truth n w s y fun b s => (b = true → Unlike n' n w s y fun b s => (b = true → y = (.ok (.bool false), s)) ∧ (¬b = true → rest s)) ∧ (¬b = true → rest s)) o)) a.1) ∧
  (itemsU a.2.1 = none → (plain a.2.1 = true → y = (.ok (.meth (cs "NotImplemented")), s)) ∧ (¬plain a.2.1 = true → y = (.error badShape, s)))
theorem kallEq_iff {a w s y} : KallEqAt a w s y ↔ y = kallEq a w s := by
  unfold KallEqAt kallEq; refine opt_iff.trans ?_
  cases itemsU a.2.1 with
  | none => dsimp only; rw [ite_run]; exact if_iff Iff.rfl Iff.rfl
  | some o =>
    dsimp only; simp only [bind_run, ite_run]
    refine ownParts_iff (fun n p k => parentsDiffer_iff fun _ s => if_iff Iff.rfl ?_) a.1
    refine otherParts_iff (fun _ => by exact Iff.rfl) (fun n' p' k' s => ?_) o
    simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok, Bool.false_eq_true, if_false]
    have rest : ∀ s, (MemberEq p' p w s y fun b s => (b = true → MemberEq k' k w s y fun b s => y = (.ok (.bool b), s)) ∧ (¬b = true → y = (.ok (.bool false), s))) ↔ y = Then (memberEq p' p w s) fun b s => if b = true then Then (memberEq k' k w s) fun b s => (.ok (.bool b), s) else (.ok (.bool false), s) :=
      fun s => memberEq_iff fun _ _ => if_iff (memberEq_iff fun _ _ => Iff.rfl) Iff.rfl
    exact truth_iff fun _ _ => if_iff (unlike_iff fun _ _ => if_iff Iff.rfl (rest _)) (rest _)

/-! ### Calling and naming (:2678-2696) -/
def textX : V → M T | .str t => return t | _ => raise badShape
def kallCall (args : List V) (kw : Names) : M V := do
  let n ← lackM "self._mock_name"
  if n = .none then call "_Call" [V.list [st "", V.list args, dictV kw]] [(cs "name", st "()")]
  else do let t ← textX n; call "_Call" [V.list [n, V.list args, dictV kw]] [(cs "name", .str (t ++ cs "()")), (cs "parent", me)]
def IsStrK (v : V) (s : S) (y : R V) (K : T → Prop) : Prop := (∀ t, v = .str t → K t) ∧ ((∀ t, v ≠ .str t) → y = (.error badShape, s))
theorem isStrK_iff {v w s y K} {k : T → S → R V} (h : ∀ t, K t ↔ y = k t s) : IsStrK v s y K ↔ y = Then (textX v w s) k := by
  have other : ∀ v : V, (∀ l, v ≠ .str l) → (IsStrK v s y K ↔ y = (.error badShape, s)) := fun v h => ⟨fun l => l.2 h, fun l => ⟨fun _ q => absurd q (h _), fun _ => l⟩⟩
  cases v with
  | str t => exact Iff.trans ⟨fun l => l.1 t rfl, fun l => ⟨fun _ q => (by cases q; exact l), fun q => absurd rfl (q t)⟩⟩ (h t)
  | _ => exact other _ fun _ q => by cases q
def KallCallAt (a : List V × Names) (w : World) (s : S) (y : R V) : Prop := Lack s "self._mock_name" y fun n =>
  (n = .none → y = w.ask "_Call" [V.list [.str [], V.list a.1, dictV a.2]] s [(cs "name", .str (cs "()"))]) ∧
  (¬n = .none → IsStrK n s y fun t => y = w.ask "_Call" [V.list [n, V.list a.1, dictV a.2]] s [(cs "name", .str (t ++ cs "()")), (cs "parent", .meth (cs "self"))])
theorem kallCall_iff {a w s y} : KallCallAt a w s y ↔ y = kallCall a.1 a.2 w s := by
  unfold KallCallAt kallCall; simp only [bind_run, ite_run]; exact lack_iff fun _ => if_iff Iff.rfl (isStrK_iff fun _ => Iff.rfl)
def kallAttr (attr : V) : M V := do
  let n ← lackM "self._mock_name"
  if n = .none then call "_Call" [] [(cs "name", attr), (cs "from_kall", .bool false)]
  else do let t ← textX n; let u ← strM attr; call "_Call" [] [(cs "name", .str (t ++ (cs "." ++ u))), (cs "parent", me), (cs "from_kall", .bool false)]
def KallAttrAt (attr : V) (w : World) (s : S) (y : R V) : Prop := Lack s "self._mock_name" y fun n =>
  (n = .none → y = w.ask "_Call" [] s [(cs "name", attr), (cs "from_kall", .bool false)]) ∧
  (¬n = .none → IsStrK n s y fun t => Str attr w s y fun u s => y = w.ask "_Call" [] s [(cs "name", .str (t ++ (cs "." ++ u))), (cs "parent", .meth (cs "self")), (cs "from_kall", .bool false)])
theorem kallAttr_iff {a w s y} : KallAttrAt a w s y ↔ y = kallAttr a w s := by
  unfold KallAttrAt kallAttr; simp only [bind_run, ite_run]; exact lack_iff fun _ => if_iff Iff.rfl (isStrK_iff fun _ => str_iff fun _ _ => Iff.rfl)
/-- The names in tuple.__dict__ -/
def tupleNames : List String := ["__add__", "__class_getitem__", "__contains__", "__doc__", "__eq__", "__ge__", "__getitem__", "__getnewargs__", "__gt__", "__hash__", "__iter__", "__le__", "__len__", "__lt__", "__mul__", "__ne__", "__new__", "__repr__", "__rmul__", "count", "index"]
def kallGet (attr : T) : M V := do if attr ∈ tupleNames.map cs then raise (builtinX "AttributeError" []) else call "tuple.__getattribute__" [me, .str attr]
def KallGetAt (attr : T) (w : World) (s : S) (y : R V) : Prop := ((∃ n ∈ tupleNames, attr = cs n) → y = (.error (builtinX "AttributeError" []), s)) ∧ ((¬∃ n ∈ tupleNames, attr = cs n) → y = w.ask "tuple.__getattribute__" [.meth (cs "self"), .str attr] s)
theorem kallGet_iff {a w s y} : KallGetAt a w s y ↔ y = kallGet a w s := by
  unfold KallGetAt kallGet; rw [ite_run, show (∃ n ∈ tupleNames, a = cs n) ↔ a ∈ tupleNames.map cs from by rw [List.mem_map]; exact ⟨fun ⟨n, h, e⟩ => ⟨n, h, e.symm⟩, fun ⟨n, h, e⟩ => ⟨n, h, e.symm⟩⟩]; exact if_iff Iff.rfl Iff.rfl

/-! ### args, kwargs, the text and the list (:2699-2746) -/
def kallArgs (l : List V) : M V := do let p ← ownParts .none l; return V.list [p.2.1, p.2.2]
def KallArgsAt (l : List V) (_ : World) (s : S) (y : R V) : Prop := OwnParts .none s y (fun _ a k => y = (.ok (.cons a (.cons k .nil)), s)) l
theorem kallArgs_iff {l w s y} : KallArgsAt l w s y ↔ y = kallArgs l w s := by unfold KallArgsAt kallArgs; rw [bind_run]; exact ownParts_iff (fun _ _ _ => by exact Iff.rfl) l
def argsOf : M V := do firstU (← call "self._get_call_arguments")
def kwargsOf : M V := do secondU (← call "self._get_call_arguments")
def ArgsOfAt (w : World) (s : S) (y : R V) : Prop := On (w.ask "self._get_call_arguments" [] s) y fun r s => FirstU r w s y fun v s => y = (.ok v, s)
def KwargsOfAt (w : World) (s : S) (y : R V) : Prop := On (w.ask "self._get_call_arguments" [] s) y fun r s => SecondU r w s y fun v s => y = (.ok v, s)
theorem argsOf_iff {w s y} : ArgsOfAt w s y ↔ y = argsOf w s := by unfold ArgsOfAt argsOf; rw [bind_run]; exact on_iff fun _ _ => (firstU_iff fun _ _ => Iff.rfl).trans (by rw [then_pure])
theorem kwargsOf_iff {w s y} : KwargsOfAt w s y ↔ y = kwargsOf w s := by unfold KwargsOfAt kwargsOf; rw [bind_run]; exact on_iff fun _ _ => (secondU_iff fun _ _ => Iff.rfl).trans (by rw [then_pure])
/-- `name.startswith('()')`, for its truth -/
def paren : V → M Bool | .str t => return (cs "()").isPrefixOf t | v => do truthM (← meth v "startswith" [st "()"])
def Paren (v : V) (w : World) (s : S) (y : R V) (K : Bool → S → Prop) : Prop := match v with
  | .str t => ((∃ r, t = cs "()" ++ r) → K true s) ∧ ((¬∃ r, t = cs "()" ++ r) → K false s)
  | v => Meth v "startswith" [.str (cs "()")] w s y fun r s => Truth r w s y K
theorem paren_iff {v w s y K} {k : Bool → S → R V} (h : ∀ b s, K b s ↔ y = k b s) : Paren v w s y K ↔ y = Then (paren v w s) k := by
  unfold Paren paren; split
  · next t =>
    rw [pure_run, then_ok, ← h, show (∃ r, t = cs "()" ++ r) ↔ (cs "()").isPrefixOf t = true from by rw [List.isPrefixOf_iff_prefix]; exact ⟨fun ⟨r, e⟩ => ⟨r, e.symm⟩, fun ⟨r, e⟩ => ⟨r, e.symm⟩⟩]
    cases (cs "()").isPrefixOf t
    · exact ⟨fun l => l.2 (by decide), fun l => ⟨fun q => (by cases q), fun _ => l⟩⟩
    · exact ⟨fun l => l.1 rfl, fun l => ⟨fun _ => l, fun q => absurd rfl q⟩⟩
  · simp only [bind_run, then_then]; exact meth_iff fun _ _ => truth_iff h
def kallText (l : List V) : M V := do
  if (← truthM (← lackM "self._mock_from_kall")) = true then
    match l with
    | [a, k] => call "_format_call_signature" [st "call", a, k]
    | l => do
      let p ← ownParts .none l
      if (← truthM p.1) = true then do
        if (← paren p.1) = true then (do let t ← oneS p.1; call "_format_call_signature" [.str (cs "call" ++ t), p.2.1, p.2.2])
        else (do let t ← oneS p.1; call "_format_call_signature" [.str (cs "call." ++ t), p.2.1, p.2.2])
      else call "_format_call_signature" [st "call", p.2.1, p.2.2]
  else do
    let n ← lackM "self._mock_name"
    if n = .none ∨ n = .str [] then return st "call" else do
      let t ← textX n
      return .str (if (cs "()").isPrefixOf t = true then cs "call" ++ t else t)
def KallTextAt (l : List V) (w : World) (s : S) (y : R V) : Prop := Lack s "self._mock_from_kall" y fun f => Truth f w s y fun b s =>
  (b = true → (∀ a k, l = [a, k] → y = w.ask "_format_call_signature" [.str (cs "call"), a, k] s) ∧ ((∀ a k, l ≠ [a, k]) → OwnParts .none s y (fun n a k => Truth n w s y fun b s =>
    (b = true → Paren n w s y fun b s => (b = true → OneS n w s y fun t s => y = w.ask "_format_call_signature" [.str (cs "call" ++ t), a, k] s) ∧ (¬b = true → OneS n w s y fun t s => y = w.ask "_format_call_signature" [.str (cs "call." ++ t), a, k] s)) ∧
    (¬b = true → y = w.ask "_format_call_signature" [.str (cs "call"), a, k] s)) l)) ∧
  (¬b = true → Lack s "self._mock_name" y fun n => (n = .none ∨ n = .str [] → y = (.ok (.str (cs "call")), s)) ∧ (¬(n = .none ∨ n = .str []) → IsStrK n s y fun t =>
    ((cs "()").isPrefixOf t = true → y = (.ok (.str (cs "call" ++ t)), s)) ∧ (¬(cs "()").isPrefixOf t = true → y = (.ok (.str t), s))))
theorem kallText_iff {l w s y} : KallTextAt l w s y ↔ y = kallText l w s := by
  unfold KallTextAt kallText; simp only [bind_run, ite_run]
  refine lack_iff fun _ => truth_iff fun _ s => if_iff ?_ (lack_iff fun _ => if_iff Iff.rfl (isStrK_iff fun t => (if_iff Iff.rfl Iff.rfl).trans ?_))
  · split
    · next a k => exact ⟨fun h => h.1 a k rfl, fun h => ⟨fun _ _ q => (by cases q; exact h), fun q => absurd rfl (q a k)⟩⟩
    · next n =>
      refine Iff.trans ⟨fun h => h.2 fun a k q => n a k q, fun h => ⟨fun a k q => absurd q (n a k), fun _ => h⟩⟩ ?_
      simp only [bind_run, ite_run]
      exact ownParts_iff (fun _ _ _ => truth_iff fun _ _ => if_iff (paren_iff fun _ _ => if_iff (oneS_iff fun _ _ => Iff.rfl) (oneS_iff fun _ _ => Iff.rfl)) Iff.rfl) _
  · rw [pure_run]; split <;> exact Iff.rfl
/-- One turn of the loop of call_list: thing, and what vals has -/
def listStep (a : V × List V) : M ((V × List V) ⊕ V) :=
  if a.1 = .none then (do return .inr (← call "_CallList" [listV a.2.reverse]))
  else do
    let b ← truthM (← readP a.1 "_mock_from_kall")
    return .inl (← readP a.1 "_mock_parent", if b = true then a.2 ++ [a.1] else a.2)
def ListStepAt (w : World) (a : V × List V) (s : S) (x : R ((V × List V) ⊕ V)) : Prop :=
  (a.1 = .none → On (w.ask "_CallList" [listV a.2.reverse] s) x fun r s => x = (.ok (.inr r), s)) ∧
  (¬a.1 = .none → ReadP a.1 "_mock_from_kall" w s x fun f s => Truth f w s x fun b s => ReadP a.1 "_mock_parent" w s x fun p s => ∀ l, (b = true → l = a.2 ++ [a.1]) → (¬b = true → l = a.2) → x = (.ok (.inl (p, l)), s))
theorem listStep_iff (w a s x) : ListStepAt w a s x ↔ x = listStep a w s := by
  unfold ListStepAt listStep; simp only [ite_run, bind_run]
  refine if_iff (on_iff fun _ _ => Iff.rfl) (readP_iff fun _ _ => truth_iff fun b _ => readP_iff fun _ _ => ?_)
  cases b
  · exact ⟨fun l => l _ (fun q => by cases q) fun _ => rfl, fun l m _ q => by rw [q (by decide)]; exact l⟩
  · exact ⟨fun l => l _ (fun _ => rfl) fun q => absurd rfl q, fun l m q _ => by rw [q rfl]; exact l⟩

/-! ### _CallList, _calls_repr, ANY -/
def anySub (l : List V) (v : V) (n : Nat) : List Nat → M V
  | [] => return .bool false
  | i :: r => do if (← truthM (← call "==" [listV ((l.drop i).take n), v])) = true then return .bool true else anySub l v n r
def AnySub (l : List V) (v : V) (n : Nat) (w : World) (y : R V) : List Nat → S → Prop
  | [], s => y = (.ok (.bool false), s)
  | i :: r, s => On (w.ask "==" [listV ((l.drop i).take n), v] s) y fun b s => Truth b w s y fun b s => (b = true → y = (.ok (.bool true), s)) ∧ (¬b = true → AnySub l v n w y r s)
theorem anySub_iff {l v n w y} : ∀ {r s}, AnySub l v n w y r s ↔ y = anySub l v n r w s
  | [], _ => Iff.rfl
  | i :: r, s => by unfold AnySub anySub; simp only [bind_run, ite_run]; exact on_iff fun _ _ => truth_iff fun _ _ => if_iff Iff.rfl anySub_iff
def listHas (a : List V × V) : M V := do
  if (← askM "isinstance" a.2 (cls "list")) = true then do
    let n ← lenM a.2
    if (a.1.length : Int) < n then return .bool false else anySub a.1 a.2 n.toNat (List.range (a.1.length - n.toNat + 1))
  else call "list.__contains__" [me, a.2]
def ListHasAt (a : List V × V) (w : World) (s : S) (y : R V) : Prop := Ask "isinstance" a.2 (.meth (cs "list")) w s y fun b s =>
  (b = true → Len a.2 w s y fun n s => ((a.1.length : Int) < n → y = (.ok (.bool false), s)) ∧ (¬(a.1.length : Int) < n → AnySub a.1 a.2 n.toNat w y (List.range (a.1.length - n.toNat + 1)) s)) ∧
  (¬b = true → y = w.ask "list.__contains__" [.meth (cs "self"), a.2] s)
theorem listHas_iff {a w s y} : ListHasAt a w s y ↔ y = listHas a w s := by
  unfold ListHasAt listHas; simp only [bind_run, ite_run]; exact ask_iff fun _ _ => if_iff (len_iff fun _ _ => if_iff Iff.rfl anySub_iff) Iff.rfl
def listText (l : List V) : M V := call "pprint.pformat" [listV l]
def ListTextAt (l : List V) (w : World) (s : S) (y : R V) : Prop := y = w.ask "pprint.pformat" [listV l] s
theorem listText_iff {l w s y} : ListTextAt l w s y ↔ y = listText l w s := Iff.rfl
def callsRepr (o : V) : M V := do
  if (← truthM (← readA o "mock_calls")) = true then do
    let t ← shown (← call "safe_repr" [← readA o "mock_calls"])
    return .str (cs "\nCalls: " ++ (t ++ cs "."))
  else return st ""
def CallsReprAt (o : V) (w : World) (s : S) (y : R V) : Prop := Read o "mock_calls" w s y fun c s => Truth c w s y fun b s =>
  (b = true → Read o "mock_calls" w s y fun c s => On (w.ask "safe_repr" [c] s) y fun r s => Shown r w s y fun t s => y = (.ok (.str (cs "\nCalls: " ++ (t ++ cs "."))), s)) ∧ (¬b = true → y = (.ok (.str []), s))
theorem callsRepr_iff {o w s y} : CallsReprAt o w s y ↔ y = callsRepr o w s := by
  unfold CallsReprAt callsRepr; simp only [bind_run, ite_run]; exact read_iff fun _ _ => truth_iff fun _ _ => if_iff (read_iff fun _ _ => on_iff fun _ _ => shown_iff fun _ _ => Iff.rfl) Iff.rfl
/-- Constant bodies; other is not looked at. -/
def anyEq (_ : V) : M V := return .bool true
def anyNe (_ : V) : M V := return .bool false
def anyText : M V := return st "<ANY>"
end PyLean.TextLibs.Pdb.Out.Dt.Ut

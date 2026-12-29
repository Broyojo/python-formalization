import PyLean.TextLibs.Ut.Nc
import PyLean.TextLibs.Ut.Kinds

/-! Lib/unittest/mock.py:692-863, 1062-1098, CPython 3.15.2: NonCallableMock, its attributes, its name and its text, with the laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### The names of the module (:348-358, 1114-1118, 2032-2093) -/
def namesL (l : List String) : List T := l.map cs
def allowedNames : List T := namesL ["return_value", "_mock_return_value", "side_effect", "_mock_side_effect", "_mock_parent", "_mock_new_parent", "_mock_name", "_mock_new_name",
  "called", "call_count", "call_args", "call_args_list", "mock_calls", "await_count", "await_args", "await_args_list"]
def unsupportedMagics : List T := namesL ["__getattr__", "__setattr__", "__init__", "__new__", "__prepare__", "__instancecheck__", "__subclasscheck__", "__del__"]
def denyNames : List T := namesL ["any_call", "called_once_with", "has_calls", "called_with", "not_called", "called_once", "called"]
def asyncMagics : List T := namesL ["__aenter__", "__aexit__", "__anext__"]
def syncMagics : List T := namesL ["__abs__", "__add__", "__aiter__", "__and__", "__bool__", "__ceil__", "__complex__", "__contains__", "__delete__", "__delitem__", "__dir__", "__divmod__", "__enter__", "__eq__", "__exit__", "__float__", "__floor__", "__floordiv__", "__format__", "__fspath__",
  "__ge__", "__get__", "__getformat__", "__getinitargs__", "__getitem__", "__getnewargs__", "__getnewargs_ex__", "__getstate__", "__gt__", "__hash__", "__iadd__", "__iand__", "__ifloordiv__", "__ilshift__", "__imatmul__", "__imod__", "__imul__", "__index__", "__int__", "__invert__", "__ior__", "__ipow__", "__irshift__", "__isub__", "__iter__", "__itruediv__", "__ixor__",
  "__le__", "__len__", "__lshift__", "__lt__", "__matmul__", "__missing__", "__mod__", "__mul__", "__ne__", "__neg__", "__next__", "__or__", "__pos__", "__pow__", "__radd__", "__rand__", "__rdivmod__", "__reduce__", "__reduce_ex__", "__repr__", "__reversed__", "__rfloordiv__", "__rlshift__", "__rmatmul__", "__rmod__", "__rmul__", "__ror__", "__round__", "__rpow__", "__rrshift__", "__rshift__", "__rsub__", "__rtruediv__", "__rxor__",
  "__set__", "__setitem__", "__setstate__", "__sizeof__", "__str__", "__sub__", "__subclasses__", "__truediv__", "__trunc__", "__xor__"]
def allMagics : List T := syncMagics ++ asyncMagics

/-! ### What the functions share -/
def attrX (t : T) : X := builtinX "AttributeError" [] t
/-- `self._mock_methods is not None and name not in self._mock_methods` -/
def notIn (o : V) (n : T) : M Bool := do if (← readP o "_mock_methods") = .none then return false else return !(← inM (.str n) (← readP o "_mock_methods"))
def NotIn {β : Type} (o : V) (n : T) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := ReadP o "_mock_methods" w s y fun m s => (m = .none → K false s) ∧ (¬m = .none → ReadP o "_mock_methods" w s y fun m s => InAt (.str n) m w s y fun b s => K (!b) s)
theorem notIn_iff {β : Type} {o n w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : NotIn o n w s y K ↔ y = Then (notIn o n w s) k := by
  unfold NotIn notIn; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]
  exact readP_iff fun _ _ => if_iff (h _ _) (readP_iff fun _ _ => in_iff fun _ _ => h _ _)
/-- `d[t] = v` for the attribute d of o -/
def store (o : V) (d : String) (t : T) (v : V) : M V := do let c ← readP o d; call "[]=" [c, .str t, v]
def Store {β : Type} (o : V) (d : String) (t : T) (v : V) (w : World) (s : S) (y : R β) (K : S → Prop) : Prop := ReadP o d w s y fun c s => On (w.ask "[]=" [c, .str t, v] s) y fun _ s => K s
theorem store_iff {β : Type} {o d t v w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K s ↔ y = k v s) : Store o d t v w s y K ↔ y = Then (store o d t v w s) k := by
  unfold Store store; rw [bind_run, then_then]; exact readP_iff fun _ _ => on_iff h
/-- `name in o.d` for a text -/
def among (o : V) (d : String) (t : T) : M Bool := do inM (.str t) (← readP o d)
def Among {β : Type} (o : V) (d : String) (t : T) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := ReadP o d w s y fun c s => InAt (.str t) c w s y K
theorem among_iff {β : Type} {o d t w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Among o d t w s y K ↔ y = Then (among o d t w s) k := by
  unfold Among among; rw [bind_run, then_then]; exact readP_iff fun _ _ => in_iff h
/-- `__` at both ends, which may lie one over the other -/
def Magic (n : T) : Prop := ∃ m, n = cs "__" ++ (m ++ cs "__")
theorem magic_iff {n : T} : Magic n ↔ isMagicT n = true := isMagicT_iff.symm

/-! ### __getattr__ (:692-737) -/
def typoHeads : List T := namesL ["assert", "assret", "asert", "aseert", "assrt"]
def typoT (n : T) : Bool := typoHeads.any (fun p => p.isPrefixOf n) || decide (n ∈ denyNames)
/-- It begins like an assertion, or is the name of one without `assert_`. -/
def Typo (n : T) : Prop := (∃ p ∈ namesL ["assert", "assret", "asert", "aseert", "assrt"], ∃ r, n = p ++ r) ∨ n ∈ denyNames
theorem typo_iff {n : T} : Typo n ↔ typoT n = true := by
  unfold Typo typoT; rw [Bool.or_eq_true, List.any_eq_true, decide_eq_true_iff]
  refine or_congr ⟨fun ⟨p, h, r, e⟩ => ⟨p, h, List.isPrefixOf_iff_prefix.2 ⟨r, e.symm⟩⟩, fun ⟨p, h, e⟩ => ⟨p, h, ?_⟩⟩ Iff.rfl
  obtain ⟨r, e⟩ := List.isPrefixOf_iff_prefix.1 e; exact ⟨r, e.symm⟩
def rT (n : T) : T := UnicodeObj.unicodeRepr n
def typoNameX (n : T) : X := attrX (rT n ++ (cs " is not a valid assertion. Use a spec for the mock if " ++ (rT n ++ cs " is meant to be an attribute")))
def lacksR (n : T) : X := attrX (cs "Mock object has no attribute " ++ rT n)
/-- A child that was not there -/
def newChild (o : V) (n : T) : M V := do
  let w ← (do if (← readP o "_mock_wraps") = .none then return .none else readN (← readP o "_mock_wraps") n : M V)
  let c ← methK o "_get_child_mock" [] [(cs "parent", o), (cs "name", .str n), (cs "wraps", w), (cs "_new_name", .str n), (cs "_new_parent", o)]
  let _ ← store o "_mock_children" n c
  return c
def NewChild (o : V) (n : T) (w : World) (s : S) (y : R V) : Prop :=
  let Rest := fun u s => MethK o "_get_child_mock" [] [(cs "parent", o), (cs "name", .str n), (cs "wraps", u), (cs "_new_name", .str n), (cs "_new_parent", o)] w s y fun c s => Store o "_mock_children" n c w s y fun s => y = (.ok c, s)
  ReadP o "_mock_wraps" w s y fun u s => (u = .none → Rest .none s) ∧ (¬u = .none → ReadP o "_mock_wraps" w s y fun u s => ReadN u n w s y Rest)
theorem newChild_iff {o n w s y} : NewChild o n w s y ↔ y = newChild o n w s := by
  unfold NewChild newChild; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]
  have r := fun u (s : S) => methK_iff (o := o) (n := "_get_child_mock") (a := []) (b := [(cs "parent", o), (cs "name", .str n), (cs "wraps", u), (cs "_new_name", .str n), (cs "_new_parent", o)]) (w := w) (s := s) (y := y) fun c s => store_iff (o := o) (d := "_mock_children") (t := n) (v := c) (w := w) (s := s) (y := y) (K := fun s => y = (.ok c, s)) (k := fun _ s => (.ok c, s)) fun _ _ => Iff.rfl
  exact readP_iff fun _ _ => if_iff (r _ _) (readP_iff fun _ _ => readN_iff r)
/-- `create_autospec(result.spec, result.spec_set, result.instance, result.parent, result.name)` -/
def autoOf (r : V) : M V := do
  let a ← readP r "spec"; let b ← readP r "spec_set"; let c ← readP r "instance"; let d ← readP r "parent"; let e ← readP r "name"
  call "create_autospec" [a, b, c, d, e]
def AutoOf (r : V) (w : World) (s : S) (x : R V) : Prop := ReadP r "spec" w s x fun a s => ReadP r "spec_set" w s x fun b s => ReadP r "instance" w s x fun c s => ReadP r "parent" w s x fun d s => ReadP r "name" w s x fun e s => x = w.ask "create_autospec" [a, b, c, d, e] s
theorem autoOf_iff {r w s x} : AutoOf r w s x ↔ x = autoOf r w s := by unfold AutoOf autoOf; nc
/-- The error that names what was to be specced -/
def autoX (o r : V) (n : T) : M V := do
  let t ← orV (← call "[]" [← readP o "__dict__", st "_mock_name"]) o
  let a ← reprM t; let b ← reprM o; let c ← reprM (← readP r "spec")
  raise (specX (cs "Cannot autospec attr " ++ (rT n ++ (cs " from target " ++ (a ++ (cs " as it has already been mocked out. [target=" ++ (b ++ (cs ", attr=" ++ (c ++ cs "]")))))))))
def AutoX (o r : V) (n : T) (w : World) (s : S) (y : R V) : Prop := ReadP o "__dict__" w s y fun d s => On (w.ask "[]" [d, .str (cs "_mock_name")] s) y fun m s => OrV m o w s y fun t s =>
  Repr t w s y fun a s => Repr o w s y fun b s => ReadP r "spec" w s y fun c s => Repr c w s y fun c s =>
    y = (.error (builtinX "InvalidSpecError" [] (cs "Cannot autospec attr " ++ (UnicodeObj.unicodeRepr n ++ (cs " from target " ++ (a ++ (cs " as it has already been mocked out. [target=" ++ (b ++ (cs ", attr=" ++ (c ++ cs "]"))))))))), s)
theorem autoX_iff {o r n w s y} : AutoX o r n w s y ↔ y = autoX o r n w s := by unfold AutoX autoX; nc
/-- What is done with the lock held -/
def childIn (o : V) (n : T) : M V := do
  let r ← meth (← readP o "_mock_children") "get" [.str n]
  if r = .meth (cs "_deleted") then raise (attrX n)
  else if r = .none then newChild o n
  else if (← isA "isinstance" [r, cls "_SpecState"]) = true then do
    let c ← tryX (autoOf r) ["InvalidSpecError"] fun _ => autoX o r n
    let _ ← store o "_mock_children" n c
    return c
  else return r
def ChildIn (o : V) (n : T) (w : World) (s : S) (y : R V) : Prop := ReadP o "_mock_children" w s y fun c s => Meth c "get" [.str n] w s y fun r s =>
  (r = .meth (cs "_deleted") → y = (.error (attrX n), s)) ∧ (¬r = .meth (cs "_deleted") → (r = .none → NewChild o n w s y) ∧ (¬r = .none → IsA "isinstance" [r, .meth (cs "_SpecState")] w s y fun b s =>
    (b = true → ∀ x, AutoOf r w s x → Or x ["InvalidSpecError"] y (fun _ s => AutoX o r n w s y) fun c s => Store o "_mock_children" n c w s y fun s => y = (.ok c, s)) ∧ (¬b = true → y = (.ok r, s))))
theorem autoX_fails {o r n w s} {k : V → S → R V} : Then (autoX o r n w s) k = autoX o r n w s := by
  unfold autoX; simp only [bind_run, then_then, raise_run, then_error]
theorem childIn_iff {o n w s y} : ChildIn o n w s y ↔ y = childIn o n w s := by
  unfold ChildIn childIn; simp only [bind_run, ite_run, then_then, try_run, then_else, pure_run, then_ok, raise_run, cls, autoX_fails]
  exact readP_iff fun _ _ => meth_iff fun _ _ => if_iff Iff.rfl (if_iff newChild_iff (isA_iff fun _ _ => if_iff ((one_iff fun _ => autoOf_iff).trans (or_iff (fun _ _ => autoX_iff) fun _ _ => store_iff fun _ _ => Iff.rfl)) Iff.rfl))
def lockedChild (o : V) (n : T) : M V := do let _ ← call "NonCallableMock._lock.__enter__"; (fun w s => unlock (childIn o n w s) w : M V)
def LockedChild (o : V) (n : T) (w : World) (s : S) (y : R V) : Prop := On (w.ask "NonCallableMock._lock.__enter__" [] s) y fun _ s => ∀ x, ChildIn o n w s x → Unlock x y w
theorem lockedChild_iff {o n w s y} : LockedChild o n w s y ↔ y = lockedChild o n w s := by
  unfold LockedChild lockedChild; rw [bind_run, ask_run]; exact on_iff fun _ _ => (one_iff fun _ => childIn_iff).trans unlock_iff
/-- The name is no assertion, or may be one -/
def unlessTypo (o : V) (n : T) : M V := do
  if (← truthM (← readP o "_mock_unsafe")) = true then lockedChild o n
  else do
    let free ← (do if (← truthM (← readP o "_mock_methods")) = true then return !(← among o "_mock_methods" n) else return true : M Bool)
    if free = true ∧ typoT n = true then raise (typoNameX n) else lockedChild o n
def UnlessTypo (o : V) (n : T) (w : World) (s : S) (y : R V) : Prop := ReadP o "_mock_unsafe" w s y fun u s => Truth u w s y fun u s => (u = true → LockedChild o n w s y) ∧ (¬u = true →
  let Free := fun (free : Bool) s => (free = true ∧ Typo n → y = (.error (typoNameX n), s)) ∧ (¬(free = true ∧ Typo n) → LockedChild o n w s y)
  ReadP o "_mock_methods" w s y fun m s => Truth m w s y fun m s => (m = true → Among o "_mock_methods" n w s y fun b s => Free (!b) s) ∧ (¬m = true → Free true s))
theorem unlessTypo_iff {o n w s y} : UnlessTypo o n w s y ↔ y = unlessTypo o n w s := by
  unfold UnlessTypo unlessTypo; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok, raise_run, typo_iff]
  exact readP_iff fun _ _ => truth_iff fun _ _ => if_iff lockedChild_iff (readP_iff fun _ _ => truth_iff fun _ _ => if_iff (among_iff fun _ _ => if_iff Iff.rfl lockedChild_iff) (if_iff Iff.rfl lockedChild_iff))
def getAttrU (o : V) (n : T) : M V := do
  if n = cs "_mock_methods" ∨ n = cs "_mock_unsafe" then raise (attrX n)
  else if (← readP o "_mock_methods") = .none then (if isMagicT n = true then raise (attrX n) else unlessTypo o n)
  else if (← among o "_mock_methods" n) = true then (if n ∈ allMagics then raise (lacksR n) else unlessTypo o n) else raise (lacksR n)
def GetAttrAt (o : V) (n : T) (w : World) (s : S) (y : R V) : Prop := (n = cs "_mock_methods" ∨ n = cs "_mock_unsafe" → y = (.error (attrX n), s)) ∧ (¬(n = cs "_mock_methods" ∨ n = cs "_mock_unsafe") → ReadP o "_mock_methods" w s y fun m s =>
  (m = .none → (Magic n → y = (.error (attrX n), s)) ∧ (¬Magic n → UnlessTypo o n w s y)) ∧
  (¬m = .none → Among o "_mock_methods" n w s y fun b s => (b = true → (n ∈ allMagics → y = (.error (lacksR n), s)) ∧ (¬n ∈ allMagics → UnlessTypo o n w s y)) ∧ (¬b = true → y = (.error (lacksR n), s))))
theorem getAttrU_iff {o n w s y} : GetAttrAt o n w s y ↔ y = getAttrU o n w s := by
  unfold GetAttrAt getAttrU; simp only [bind_run, ite_run, raise_run, magic_iff]
  exact if_iff Iff.rfl (readP_iff fun _ _ => if_iff (if_iff Iff.rfl unlessTypo_iff) (among_iff fun _ _ => if_iff (if_iff Iff.rfl unlessTypo_iff) Iff.rfl))

/-! ### _extract_mock_name (:740-765) -/
/-- the parent that is next, the names so far, the last parent, and the dot -/
structure Climb where
  up : V
  names : List V
  last : V
  dot : T
/-- `f += '.'` for what is no text -/
def plusDot (f : V) : M V := match f with | .str t => return .str (t ++ cs ".") | f => if plain f = true then raise (typeX (cs "unsupported operand type(s) for +=: '" ++ (typeName f ++ cs "' and 'str'"))) else call "+" [f, st "."]
def PlusDot (f : V) (w : World) (s : S) (y : R V) (K : V → S → Prop) : Prop := match f with
  | .str t => K (.str (t ++ cs ".")) s
  | f => (plain f = true → y = (.error (typeX (cs "unsupported operand type(s) for +=: '" ++ (typeName f ++ cs "' and 'str'"))), s)) ∧ (¬plain f = true → On (w.ask "+" [f, .str (cs ".")] s) y K)
theorem plusDot_iff {f w s y K} {k : V → S → R V} (h : ∀ v s, K v s ↔ y = k v s) : PlusDot f w s y K ↔ y = Then (plusDot f w s) k := by
  cases f with
  | str t => exact h _ _
  | _ => unfold PlusDot plusDot; dsimp only; rw [ite_run, then_ite]; exact if_iff Iff.rfl (on_iff h)
/-- `''.join(l)`, from the member i on -/
def notStrX (i : Nat) (k : T) : X := typeX (cs "sequence item " ++ (Bd.num i ++ (cs ": expected str instance, " ++ (cut80 k ++ cs " found"))))
def joinU (k : Kinds) : Nat → List V → M T
  | _, [] => return []
  | i, v :: l => match k.see v with | .str t => do return t ++ (← joinU k (i + 1) l) | _ => raise (notStrX i (k.of v))
inductive JoinU (k : Kinds) (s : S) : Nat → List V → (Py' : Except X T) → Prop
  | nil {i} : JoinU k s i [] (.ok [])
  | text {i v t l r} : k.see v = .str t → JoinU k s (i + 1) l (.ok r) → JoinU k s i (v :: l) (.ok (t ++ r))
  | later {i v t l e} : k.see v = .str t → JoinU k s (i + 1) l (.error e) → JoinU k s i (v :: l) (.error e)
  | bad {i v l} : (∀ t, k.see v ≠ .str t) → JoinU k s i (v :: l) (.error (builtinX "TypeError" [] (cs "sequence item " ++ (Bd.num i ++ (cs ": expected str instance, " ++ (cut80 (k.of v) ++ cs " found"))))))
theorem joinU_ok {k w s} : ∀ {l i}, ∃ r, joinU k i l w s = (r, s) ∧ JoinU k s i l r
  | [], _ => ⟨_, rfl, .nil⟩
  | v :: l, i => by
    by_cases h : ∃ t, k.see v = .str t
    · obtain ⟨t, h⟩ := h
      obtain ⟨r, e, j⟩ := joinU_ok (k := k) (w := w) (s := s) (l := l) (i := i + 1)
      unfold joinU; rw [h]; dsimp only; rw [bind_run, e]
      cases r with
      | error x => exact ⟨_, rfl, .later h j⟩
      | ok x => exact ⟨_, rfl, .text h j⟩
    · refine ⟨_, ?_, .bad fun t q => h ⟨t, q⟩⟩
      unfold joinU
      cases q : k.see v <;> first | rfl | exact absurd ⟨_, q⟩ h
theorem joinU_one {k s l i r r'} (h : JoinU k s i l r) (h' : JoinU k s i l r') : r = r' := by
  induction h generalizing r' with
  | nil => cases h'; rfl
  | text q _ ih => cases h' with
    | text p j => cases ih j; rw [q] at p; cases p; rfl
    | later _ j => cases ih j
    | bad n => exact absurd q (n _)
  | later q _ ih => cases h' with
    | text _ j => cases ih j
    | later _ j => exact ih j
    | bad n => exact absurd q (n _)
  | bad n => cases h' with
    | text q => exact absurd q (n _)
    | later q => exact absurd q (n _)
    | bad => rfl
theorem joined_iff {k w s l} {y : R (Climb ⊕ V)} : (∀ r, JoinU k s 0 l r → (∀ t, r = .ok t → y = (.ok (.inr (.str t)), s)) ∧ (∀ e, r = .error e → y = (.error e, s))) ↔ y = Then (joinU k 0 l w s) fun t s => (.ok (.inr (.str t)), s) := by
  obtain ⟨r, e, j⟩ := joinU_ok (k := k) (w := w) (s := s) (l := l) (i := 0)
  rw [e]; refine Iff.trans ⟨fun h => h r j, fun h r' j' => joinU_one j j' ▸ h⟩ ?_
  cases r with
  | error x => exact ⟨fun h => h.2 x rfl, fun h => ⟨fun _ q => (by cases q), fun _ q => by cases q; exact h⟩⟩
  | ok x => exact ⟨fun h => h.1 x rfl, fun h => ⟨fun _ q => (by cases q; exact h), fun _ q => by cases q⟩⟩
def eqT (v : V) (t : String) : M Bool := do truthM (← eqM v (st t))
def EqT {β : Type} (v : V) (t : String) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := Compared v (.str (cs t)) w s y fun b s => Truth b w s y K
theorem eqT_iff {β : Type} {v t w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ b s, K b s ↔ y = k b s) : EqT v t w s y K ↔ y = Then (eqT v t w s) k := by unfold EqT eqT; rw [bind_run, then_then]; exact compared_iff fun _ _ => truth_iff h
/-- `v in (a, b)` for two texts -/
def eitherT (v : V) (a b : String) : M Bool := do if (← eqT v a) = true then return true else eqT v b
def EitherT {β : Type} (v : V) (a b : String) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := EqT v a w s y fun r s => (r = true → K true s) ∧ (¬r = true → EqT v b w s y K)
theorem eitherT_iff {β : Type} {v a b w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ b s, K b s ↔ y = k b s) : EitherT v a b w s y K ↔ y = Then (eitherT v a b w s) k := by
  unfold EitherT eitherT; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]; exact eqT_iff fun _ _ => if_iff (h _ _) (eqT_iff h)
/-- The end: the name of the last parent takes the place of the first of the names, which stand in reverse. -/
def climbEnd (k : Kinds) (last : V) (names : List V) : M (Climb ⊕ V) := do
  let f ← orV (← readP last "_mock_name") (st "mock")
  match names.reverse with
  | _ :: v :: l => do
    if (← eitherT v "()" "().") = true then return .inr (.str (← joinU k 0 (f :: v :: l))) else do let f ← plusDot f; return .inr (.str (← joinU k 0 (f :: v :: l)))
  | _ => return .inr (.str (← joinU k 0 [f]))
def ClimbEnd (k : Kinds) (last : V) (names : List V) (w : World) (s : S) (y : R (Climb ⊕ V)) : Prop :=
  let Out := fun l s => ∀ r, JoinU k s 0 l r → (∀ t, r = .ok t → y = (.ok (.inr (.str t)), s)) ∧ (∀ e, r = .error e → y = (.error e, s))
  ReadP last "_mock_name" w s y fun n s => OrV n (.str (cs "mock")) w s y fun f s => match names.reverse with
  | _ :: v :: l => EitherT v "()" "()." w s y fun b s => (b = true → Out (f :: v :: l) s) ∧ (¬b = true → (∀ r, PlusDot f w s r (fun f s => r = (.ok f, s)) → On r y fun f s => Out (f :: v :: l) s))
  | _ => Out [f] s
theorem climbEnd_iff {k o l w s y} : ClimbEnd k o l w s y ↔ y = climbEnd k o l w s := by
  unfold ClimbEnd climbEnd; simp only [bind_run, st]
  refine readP_iff fun _ _ => orV_iff fun f s => ?_
  have p : ∀ (f : V) (s : S) r, PlusDot f w s r (fun f s => r = (.ok f, s)) ↔ r = plusDot f w s := fun f s r => by rw [plusDot_iff fun _ _ => Iff.rfl, then_pure]
  generalize l.reverse = z
  rcases z with _ | ⟨_, _ | ⟨v, l⟩⟩
  · show _ ↔ y = (do return .inr (.str (← joinU k 0 [f])) : M (Climb ⊕ V)) w s; rw [bind_run]; exact joined_iff
  · show _ ↔ y = (do return .inr (.str (← joinU k 0 [f])) : M (Climb ⊕ V)) w s; rw [bind_run]; exact joined_iff
  · dsimp only; simp only [bind_run, ite_run, pure_run]
    refine eitherT_iff fun _ s => ?_; refine if_iff joined_iff ?_; rw [one_iff (p f s)]; exact on_iff fun _ _ => joined_iff
def climbStep (k : Kinds) (o : V) : Option Climb → M (Option Climb ⊕ V)
  | none => do
    let n ← readP o "_mock_new_name"; let p ← readP o "_mock_new_parent"; let c ← eqT n "()"
    return .inl (some ⟨p, [n], o, if c = true then [] else cs "."⟩)
  | some a => if a.up = .none then (fun w s => Then (climbEnd k a.last a.names w s) fun r s => match r with | .inl c => (.ok (.inl (some c)), s) | .inr v => (.ok (.inr v), s)) else do
    let n ← plusM (← readP a.up "_mock_new_name") (.str a.dot); let c ← eqT (← readP a.up "_mock_new_name") "()"; let p ← readP a.up "_mock_new_parent"
    return .inl (some ⟨p, a.names ++ [n], a.up, if c = true then [] else cs "."⟩)
/-- d is the dot behind a name: none behind '()'. -/
def DotOf (c : Bool) (d : T) : Prop := (c = true → d = []) ∧ (¬c = true → d = cs ".")
theorem dotOf_iff {c d} : DotOf c d ↔ d = if c = true then [] else cs "." := by unfold DotOf; cases c <;> simp
def ClimbAt (k : Kinds) (o : V) (w : World) (a : Option Climb) (s : S) (x : R (Option Climb ⊕ V)) : Prop := match a with
  | none => ReadP o "_mock_new_name" w s x fun n s => ReadP o "_mock_new_parent" w s x fun p s => EqT n "()" w s x fun c s => ∀ d, DotOf c d → x = (.ok (.inl (some ⟨p, [n], o, d⟩)), s)
  | some a => (a.up = .none → ∀ r, ClimbEnd k a.last a.names w s r → On r x fun r s => (∀ v, r = .inr v → x = (.ok (.inr v), s)) ∧ ∀ c, r = .inl c → x = (.ok (.inl (some c)), s)) ∧
    (¬a.up = .none → ReadP a.up "_mock_new_name" w s x fun n s => Plus n (.str a.dot) w s x fun n s => ReadP a.up "_mock_new_name" w s x fun m s => EqT m "()" w s x fun c s => ReadP a.up "_mock_new_parent" w s x fun p s =>
      ∀ d, DotOf c d → x = (.ok (.inl (some ⟨p, a.names ++ [n], a.up, d⟩)), s))
theorem climb_iff {k o} (w a s x) : ClimbAt k o w a s x ↔ x = climbStep k o a w s := by
  cases a with
  | none => unfold ClimbAt climbStep; simp only [bind_run, pure_run, one_iff fun _ => dotOf_iff]; exact readP_iff fun _ _ => readP_iff fun _ _ => eqT_iff fun _ _ => Iff.rfl
  | some a =>
    unfold ClimbAt climbStep; simp only [bind_run, pure_run, ite_run, one_iff fun _ => dotOf_iff]
    refine if_iff ((one_iff fun _ => climbEnd_iff).trans (on_iff fun r s => ?_)) (readP_iff fun _ _ => plus_iff fun _ _ => readP_iff fun _ _ => eqT_iff fun _ _ => readP_iff fun _ _ => Iff.rfl)
    cases r with
    | inl c => exact ⟨fun h => h.2 c rfl, fun h => ⟨fun _ q => (by cases q), fun _ q => by cases q; exact h⟩⟩
    | inr v => exact ⟨fun h => h.1 v rfl, fun h => ⟨fun _ q => (by cases q; exact h), fun _ q => by cases q⟩⟩

/-! ### __repr__ (:767-785) -/
/-- `'%r' % v`: a tuple is the tuple of the arguments. -/
def oneR (v : V) : M T := match v with | .nil => raise fewArgs | .cons a .nil => reprM a | .cons a (.cons _ l) => do let _ ← reprM a; raise (manyArgs (2 + lenOf l)) | v => reprM v
def OneR {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : T → S → Prop) : Prop := match v with
  | .nil => y = (.error fewArgs, s) | .cons a .nil => Repr a w s y K | .cons a (.cons _ l) => Repr a w s y fun _ s => y = (.error (manyArgs (2 + lenOf l)), s) | v => Repr v w s y K
theorem oneR_iff {β : Type} {v w s} {y : R β} {K} {k : T → S → R β} (h : ∀ t s, K t s ↔ y = k t s) : OneR v w s y K ↔ y = Then (oneR v w s) k := by
  unfold OneR oneR; split
  · exact Iff.rfl
  · exact repr_iff h
  · rw [bind_run, then_then]; exact repr_iff fun _ _ => Iff.rfl
  · exact repr_iff h
/-- The compiler makes one f-string of the `%` with its tuple: the text of the first member is made before the last member is looked at. -/
def reprEnd (o : V) (name spec : T) : M V := do
  let c ← strM (← readP (← call "type" [o]) "__name__"); let i ← strM (← call "id" [o])
  return .str (cs "<" ++ (c ++ (name ++ (spec ++ (cs " id='" ++ (i ++ cs "'>"))))))
def ReprEnd (o : V) (name spec : T) (w : World) (s : S) (y : R V) : Prop := On (w.ask "type" [o] s) y fun t s => ReadP t "__name__" w s y fun n s => Str n w s y fun n s => On (w.ask "id" [o] s) y fun i s => Str i w s y fun i s =>
  y = (.ok (.str (cs "<" ++ (n ++ (name ++ (spec ++ (cs " id='" ++ (i ++ cs "'>"))))))), s)
theorem reprEnd_iff {o a b w s y} : ReprEnd o a b w s y ↔ y = reprEnd o a b w s := by unfold ReprEnd reprEnd; nc
def mockRepr (o : V) : M V := do
  let n ← meth o "_extract_mock_name"
  let name ← (do if (← eitherT n "mock" "mock.") = true then return [] else return cs " name=" ++ (← oneR n) : M T)
  if (← readP o "_spec_class") = .none then reprEnd o name []
  else do
    let set ← truthM (← readP o "_spec_set")
    let c ← oneR (← readP (← readP o "_spec_class") "__name__")
    reprEnd o name ((if set = true then cs " spec_set=" else cs " spec=") ++ c)
def MockReprAt (o : V) (w : World) (s : S) (y : R V) : Prop := Meth o "_extract_mock_name" [] w s y fun n s =>
  let Rest := fun name s => ReadP o "_spec_class" w s y fun c s => (c = .none → ReprEnd o name [] w s y) ∧ (¬c = .none → ReadP o "_spec_set" w s y fun b s => Truth b w s y fun b s => ReadP o "_spec_class" w s y fun c s => ReadP c "__name__" w s y fun c s => OneR c w s y fun c s =>
    ReprEnd o name ((if b = true then cs " spec_set=" else cs " spec=") ++ c) w s y)
  EitherT n "mock" "mock." w s y fun b s => (b = true → Rest [] s) ∧ (¬b = true → OneR n w s y fun r s => Rest (cs " name=" ++ r) s)
theorem mockRepr_iff {o w s y} : MockReprAt o w s y ↔ y = mockRepr o w s := by
  unfold MockReprAt mockRepr; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]
  have r := fun name (s : S) => readP_iff (o := o) (n := "_spec_class") (w := w) (s := s) (y := y) fun c s => if_iff (c := c = .none) (reprEnd_iff (o := o) (a := name) (b := []) (w := w) (s := s)) (readP_iff (o := o) (n := "_spec_set") (w := w) (s := s) (y := y) fun b s => truth_iff (v := b) (w := w) (s := s) fun b s =>
    readP_iff (o := o) (n := "_spec_class") (w := w) (s := s) (y := y) fun c s => readP_iff (o := c) (n := "__name__") (w := w) (s := s) (y := y) fun c s => oneR_iff (v := c) (w := w) (s := s) fun c s => reprEnd_iff (o := o) (a := name) (b := (if b = true then cs " spec_set=" else cs " spec=") ++ c) (w := w) (s := s))
  exact meth_iff fun _ _ => eitherT_iff fun _ _ => if_iff (r _ _) (oneR_iff fun _ _ => r _ _)

/-! ### __dir__ (:788-803) -/
def dedup : List T → List T | [] => [] | a :: l => if a ∈ l then dedup l else a :: dedup l
theorem mem_dedup {x} : ∀ {l : List T}, x ∈ dedup l ↔ x ∈ l
  | [] => Iff.rfl
  | a :: l => by unfold dedup; split
                 · next h => rw [mem_dedup]; exact ⟨List.mem_cons_of_mem _, fun q => (List.mem_cons.1 q).elim (fun e => e ▸ h) id⟩
                 · rw [List.mem_cons, List.mem_cons, mem_dedup]
theorem nodup_dedup : ∀ {l : List T}, (dedup l).Nodup
  | [] => .nil
  | a :: l => by unfold dedup; split
                 · exact nodup_dedup
                 · next h => exact List.nodup_cons.2 ⟨fun q => h (mem_dedup.1 q), nodup_dedup⟩
/-- r has the members of l, each once, in the order of their code points. -/
def Sorts (l r : List T) : Prop := (∀ x, x ∈ r ↔ x ∈ l) ∧ r.Pairwise (· < ·)
theorem sorts_iff {l r} : Sorts l r ↔ r = sortNames (dedup l) := by
  have q := sorted_iff.2 (rfl : sortNames (dedup l) = _)
  have strict : ∀ {r : List T}, r.Pairwise (· < ·) → r.Nodup := fun h => h.imp fun h e => by subst e; exact List.lt_irrefl (α := Nat) _ h
  have mem : ∀ x, x ∈ sortNames (dedup l) ↔ x ∈ l := fun x => (q.1.mem_iff).trans mem_dedup
  constructor
  · intro h
    refine sorted_iff.1 ⟨(List.perm_ext_iff_of_nodup (strict h.2) nodup_dedup).2 fun x => (h.1 x).trans mem_dedup.symm, h.2.imp fun h k => List.lt_asymm (α := Nat) h k⟩
  · rintro rfl
    refine ⟨mem, ?_⟩
    have nd : (sortNames (dedup l)).Nodup := q.1.nodup_iff.2 nodup_dedup
    exact (List.pairwise_and_iff.2 ⟨q.2, nd⟩).imp fun {a b} h => by
      rcases List.le_iff_lt_or_eq.1 (List.not_lt.1 h.1) with h' | h'
      · exact h'
      · exact absurd h' h.2
/-- The members of _mock_children whose value is not _deleted -/
def kidNames : List V → Option (List V) | [] => some [] | .cons k (.cons v .nil) :: l => (kidNames l).map fun r => if v = .meth (cs "_deleted") then r else k :: r | _ => none
/-- `extras + from_type`, extras being what _mock_methods is: a list, also the new one that _mock_extend_spec_methods stores, a dict, a tuple, a text or a plain value -/
def extrasOf (v : V) : Except X (List V) := match v with
  | .dict (.dict l) => (match l.members with | some l => .ok l | none => .error badShape)
  | .dict (.cons (.int _) (.cons (.int _) (.cons v .nil))) => (match v.members with | some l => .ok l | none => .error (typeX (cs "unsupported operand type(s) for +: 'dict' and 'list'")))
  | .dict (.cons (.cons _ _) _) => .error (typeX (cs "unsupported operand type(s) for +: 'dict' and 'list'"))
  | .cons _ _ => .error (typeX (cs "can only concatenate tuple (not \"list\") to tuple"))
  | .str _ => .error (typeX (cs "can only concatenate str (not \"list\") to str"))
  | .bool _ => .error (typeX (cs "unsupported operand type(s) for +: 'bool' and 'list'"))
  | .int _ => .error (typeX (cs "unsupported operand type(s) for +: 'int' and 'list'"))
  | _ => .error badShape
def under (t : T) : Bool := t.head? == some 95
def mockDir (o filter : V) : M V := do
  if (← truthM filter) = false then call "object.__dir__" [o]
  else do
    let extras ← orV (← readP o "_mock_methods") (listV [])
    let d ← call "dir" [← call "type" [o]]
    let own ← iterM (← readP o "__dict__")
    let kids ← iterM (← meth (← readP o "_mock_children") "items")
    match kidNames kids with
    | none => raise badShape
    | some kids => do
      let types ← namesT (← iterM d); let own ← namesT own
      match extrasOf extras with
      | .error e => raise e
      | .ok l => do
        let l ← namesT l; let kids ← namesT kids
        let r := sortNames (dedup (l ++ (types.filter (fun t => !under t) ++ (own.filter (fun t => !under t || isMagicT t) ++ kids))))
        fun _ s => (.ok (newV s 0 (V.list (r.map .str))), s)
/-- What r has: the extras, the names of the type and of the __dict__ without `_` at the front, the magic ones of the __dict__, and the children -/
def Shows (l types own kids r : List T) : Prop := (∀ x, x ∈ r ↔ x ∈ l ∨ (x ∈ types ∧ ¬∃ q, x = 95 :: q) ∨ (x ∈ own ∧ ((¬∃ q, x = 95 :: q) ∨ Magic x)) ∨ x ∈ kids) ∧ r.Pairwise (· < ·)
theorem under_iff {x : T} : under x = true ↔ ∃ q, x = 95 :: q := by
  cases x with
  | nil => simp [under]
  | cons a l => simp [under]
theorem shows_iff {l a b k r} : Shows l a b k r ↔ r = sortNames (dedup (l ++ (a.filter (fun t => !under t) ++ (b.filter (fun t => !under t || isMagicT t) ++ k)))) := by
  rw [← sorts_iff]; unfold Shows Sorts
  simp only [List.mem_append, List.mem_filter, Bool.or_eq_true, Bool.not_eq_true', magic_iff, ← under_iff, Bool.not_eq_true]
def MockDirAt (o filter : V) (w : World) (s : S) (y : R V) : Prop := Truth filter w s y fun f s => (f = false → y = w.ask "object.__dir__" [o] s) ∧ (¬f = false →
  ReadP o "_mock_methods" w s y fun m s => OrV m (listV []) w s y fun extras s => On (w.ask "type" [o] s) y fun t s => On (w.ask "dir" [t] s) y fun d s => ReadP o "__dict__" w s y fun e s => Iter e w s y fun own s =>
  ReadP o "_mock_children" w s y fun c s => Meth c "items" [] w s y fun i s => Iter i w s y fun kids s => match kidNames kids with
  | none => y = (.error badShape, s)
  | some kids => Iter d w s y fun types s => NamesT types s y fun types => NamesT own s y fun own => match extrasOf extras with
    | .error e => y = (.error e, s)
    | .ok l => NamesT l s y fun l => NamesT kids s y fun kids => ∀ r, Shows l types own kids r → y = (.ok (newV s 0 (V.list (r.map .str))), s))
theorem mockDir_iff {o f w s y} : MockDirAt o f w s y ↔ y = mockDir o f w s := by
  unfold MockDirAt mockDir; simp only [bind_run, ite_run]
  refine truth_iff fun _ _ => if_iff Iff.rfl (readP_iff fun _ _ => orV_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => readP_iff fun _ _ => iter_iff fun _ _ => readP_iff fun _ _ => meth_iff fun _ _ => iter_iff fun _ _ => ?_)
  rename_i kids _
  cases kidNames kids with
  | none => exact Iff.rfl
  | some kids =>
    simp only [bind_run]; refine iter_iff fun _ _ => namesT_iff fun _ => namesT_iff fun _ => ?_
    generalize extrasOf _ = e
    cases e with
    | error e => exact Iff.rfl
    | ok l => simp only [bind_run]; exact namesT_iff fun _ => namesT_iff fun _ => one_iff fun _ => shows_iff

/-! ### __setattr__ (:806-845) -/
def lacksS (n : T) : X := attrX (cs "Mock object has no attribute '" ++ (n ++ cs "'"))
/-- `hasattr(o, t)` for a text t -/
def hasT (o : V) (t : T) : M Bool := if plain o = true then return false else tryX (do let _ ← call "getattr" [o, .str t]; return true) ["AttributeError"] fun _ => return false
def HasT {β : Type} (o : V) (t : T) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := (plain o = true → K false s) ∧ (¬plain o = true → Or (w.ask "getattr" [o, .str t] s) ["AttributeError"] y (fun _ s => K false s) fun _ s => K true s)
theorem hasT_iff {β : Type} {o t w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : HasT o t w s y K ↔ y = Then (hasT o t w s) k := by
  have e : tryX (do let _ ← call "getattr" [o, .str t]; return true : M Bool) ["AttributeError"] (fun _ => return false) w s = Else (w.ask "getattr" [o, .str t] s) ["AttributeError"] (fun _ s => (.ok false, s)) fun _ s => (.ok true, s) := by
    rw [try_run, bind_run, ask_run]; unfold Else; rcases w.ask "getattr" [o, .str t] s with ⟨_ | _, _⟩ <;> rfl
  unfold HasT hasT; rw [ite_run, then_ite, e, then_else]; exact if_iff (h _ _) (or_iff (fun _ _ => h _ _) fun _ _ => h _ _)
/-- What is done at the end: a sealed mock takes no new attribute; a PropertyMock goes into the __dict__. -/
def setEnd (o : V) (n : T) (v : V) : M V := do
  let new ← (do if (← truthM (← readP o "_mock_sealed")) = true then return !(← hasT o n) else return false : M Bool)
  if new = true then do let t ← shown (← meth o "_extract_mock_name"); raise (attrX (cs "Cannot set " ++ (t ++ (cs "." ++ n))))
  else if (← isA "isinstance" [v, cls "PropertyMock"]) = true then do let _ ← store o "__dict__" n v; return .none
  else call "object.__setattr__" [o, .str n, v]
def SetEnd (o : V) (n : T) (v : V) (w : World) (s : S) (y : R V) : Prop :=
  let Rest := fun s => IsA "isinstance" [v, .meth (cs "PropertyMock")] w s y fun b s => (b = true → Store o "__dict__" n v w s y fun s => y = (.ok .none, s)) ∧ (¬b = true → y = w.ask "object.__setattr__" [o, .str n, v] s)
  ReadP o "_mock_sealed" w s y fun b s => Truth b w s y fun b s => (b = true → HasT o n w s y fun h s => (h = false → Meth o "_extract_mock_name" [] w s y fun t s => Shown t w s y fun t s => y = (.error (attrX (cs "Cannot set " ++ (t ++ (cs "." ++ n)))), s)) ∧ (h = true → Rest s)) ∧ (¬b = true → Rest s)
theorem setEnd_iff {o n v w s y} : SetEnd o n v w s y ↔ y = setEnd o n v w s := by
  unfold SetEnd setEnd; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok, ask_run, raise_run, cls]
  have r := fun (s : S) => isA_iff (f := "isinstance") (l := [v, .meth (cs "PropertyMock")]) (w := w) (s := s) (y := y) fun b s => if_iff (c := b = true) (store_iff (o := o) (d := "__dict__") (t := n) (v := v) (w := w) (s := s) (y := y) (K := fun s => y = (.ok .none, s)) (k := fun _ s => (.ok .none, s)) fun _ _ => Iff.rfl) (Iff.rfl (a := y = w.ask "object.__setattr__" [o, .str n, v] s))
  refine readP_iff fun _ _ => truth_iff fun _ _ => if_iff (hasT_iff fun h s => ?_) (by rw [if_neg (by decide)]; exact r _)
  cases h with
  | false => exact ⟨fun l => (meth_iff fun _ _ => shown_iff fun _ _ => Iff.rfl).1 (l.1 rfl), fun l => ⟨fun _ => (meth_iff fun _ _ => shown_iff fun _ _ => Iff.rfl).2 l, fun q => by cases q⟩⟩
  | true => exact ⟨fun l => (r _).1 (l.2 rfl), fun l => ⟨fun q => (by cases q), fun _ => (r _).2 l⟩⟩
/-- `lambda *args, **kw: original(self, *args, **kw)`, a new function -/
def magicFn (o v : V) : V := V.list [cls "NonCallableMock.__setattr__.<locals>.<lambda>", v, o]
/-- a call of it -/
def magicRun (o v : V) (args : List V) (kw : Names) : M V := callV v (o :: args) kw
def MagicRunAt (o v : V) (args : List V) (kw : Names) (w : World) (s : S) (y : R V) : Prop := Called v (o :: args) kw w s y fun r s => y = (.ok r, s)
theorem magicRun_iff {o v a k w s y} : MagicRunAt o v a k w s y ↔ y = magicRun o v a k w s := called_end
/-- The magic methods -/
def putMagic (o : V) (n : T) (v : V) : M V := do
  if (← notIn o n) = true then raise (lacksS n)
  else if (← isA "_is_instance_mock" [v]) = true then do
    let _ ← call "_check_and_set_parent" [o, v, .none, .str n]
    let t ← call "type" [o]; let _ ← call "setattr" [t, .str n, v]
    let _ ← store o "_mock_children" n v
    setEnd o n v
  else do
    let t ← call "type" [o]; let f ← call "_get_method" [.str n, v]; let _ ← call "setattr" [t, .str n, f]
    setEnd o n (magicFn o v)
def PutMagic (o : V) (n : T) (v : V) (w : World) (s : S) (y : R V) : Prop := NotIn o n w s y fun b s => (b = true → y = (.error (lacksS n), s)) ∧ (¬b = true → IsA "_is_instance_mock" [v] w s y fun b s =>
  (b = true → On (w.ask "_check_and_set_parent" [o, v, .none, .str n] s) y fun _ s => On (w.ask "type" [o] s) y fun t s => On (w.ask "setattr" [t, .str n, v] s) y fun _ s => Store o "_mock_children" n v w s y fun s => SetEnd o n v w s y) ∧
  (¬b = true → On (w.ask "type" [o] s) y fun t s => On (w.ask "_get_method" [.str n, v] s) y fun f s => On (w.ask "setattr" [t, .str n, f] s) y fun _ s =>
    SetEnd o n (.cons (.meth (cs "NonCallableMock.__setattr__.<locals>.<lambda>")) (.cons v (.cons o .nil))) w s y))
theorem putMagic_iff {o n v w s y} : PutMagic o n v w s y ↔ y = putMagic o n v w s := by
  unfold PutMagic putMagic; simp only [bind_run, ite_run]
  exact notIn_iff fun _ _ => if_iff Iff.rfl (isA_iff fun _ _ => if_iff (on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => store_iff fun _ _ => setEnd_iff) (on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => setEnd_iff))
/-- The names that object.__setattr__ does not take at once -/
def setOther (o : V) (n : T) (v : V) : M V :=
  if n ∈ unsupportedMagics then raise (attrX (cs "Attempting to set unsupported magic method " ++ (rT n ++ cs ".")))
  else if n ∈ allMagics then putMagic o n v
  else if n = cs "__class__" then do let _ ← setV o "_spec_class" v; return .none
  else do if (← isA "_check_and_set_parent" [o, v, .str n, .str n]) = true then do let _ ← store o "_mock_children" n v; setEnd o n v else setEnd o n v
def SetOther (o : V) (n : T) (v : V) (w : World) (s : S) (y : R V) : Prop := (n ∈ unsupportedMagics → y = (.error (attrX (cs "Attempting to set unsupported magic method " ++ (rT n ++ cs "."))), s)) ∧ (¬n ∈ unsupportedMagics →
  (n ∈ allMagics → PutMagic o n v w s y) ∧ (¬n ∈ allMagics → (n = cs "__class__" → Put o "_spec_class" v w s y fun s => y = (.ok .none, s)) ∧ (¬n = cs "__class__" → IsA "_check_and_set_parent" [o, v, .str n, .str n] w s y fun b s =>
    (b = true → Store o "_mock_children" n v w s y fun s => SetEnd o n v w s y) ∧ (¬b = true → SetEnd o n v w s y))))
theorem setOther_iff {o n v w s y} : SetOther o n v w s y ↔ y = setOther o n v w s := by
  unfold SetOther setOther; simp only [ite_run]
  refine if_iff Iff.rfl (if_iff putMagic_iff (if_iff ?_ ?_))
  · rw [bind_run]; exact put_iff fun _ _ => Iff.rfl
  · simp only [bind_run, ite_run]; exact isA_iff fun _ _ => if_iff (store_iff fun _ _ => setEnd_iff) setEnd_iff
def setAttrU (o : V) (n : T) (v : V) : M V :=
  if n ∈ allowedNames then call "object.__setattr__" [o, .str n, v]
  else do
    if (← truthM (← readP o "_spec_set")) = true then do
      if (← notIn o n) = true then do if (← among o "__dict__" n) = true then setOther o n v else raise (lacksS n)
      else setOther o n v
    else setOther o n v
def SetAttrAt (o : V) (n : T) (v : V) (w : World) (s : S) (y : R V) : Prop := (n ∈ allowedNames → y = w.ask "object.__setattr__" [o, .str n, v] s) ∧ (¬n ∈ allowedNames → ReadP o "_spec_set" w s y fun b s => Truth b w s y fun b s =>
  (b = true → NotIn o n w s y fun b s => (b = true → Among o "__dict__" n w s y fun b s => (b = true → SetOther o n v w s y) ∧ (¬b = true → y = (.error (lacksS n), s))) ∧ (¬b = true → SetOther o n v w s y)) ∧ (¬b = true → SetOther o n v w s y))
theorem setAttrU_iff {o n v w s y} : SetAttrAt o n v w s y ↔ y = setAttrU o n v w s := by
  unfold SetAttrAt setAttrU; rw [ite_run]; refine if_iff Iff.rfl ?_; simp only [bind_run, ite_run]
  exact readP_iff fun _ _ => truth_iff fun _ _ => if_iff (notIn_iff fun _ _ => if_iff (among_iff fun _ _ => if_iff setOther_iff Iff.rfl) setOther_iff) setOther_iff

/-! ### __delattr__ (:848-863) -/
def delRest (o : V) (n : T) : M V := do
  let c ← meth (← readP o "_mock_children") "get" [.str n, cls "_missing"]
  let rest : M V := do
    if c = .meth (cs "_missing") then do let _ ← store o "_mock_children" n (cls "_deleted"); return .none
    else do let d ← readP o "_mock_children"; let _ ← call "del []" [d, .str n]; let _ ← store o "_mock_children" n (cls "_deleted"); return .none
  if (← among o "__dict__" n) = true then do let p ← call "_safe_super" [cls "NonCallableMock", o]; let _ ← meth p "__delattr__" [.str n]; rest
  else if c = .meth (cs "_deleted") then raise (attrX n) else rest
def DelRest (o : V) (n : T) (w : World) (s : S) (y : R V) : Prop := ReadP o "_mock_children" w s y fun c s => Meth c "get" [.str n, .meth (cs "_missing")] w s y fun c s =>
  let Mark := fun s => Store o "_mock_children" n (.meth (cs "_deleted")) w s y fun s => y = (.ok .none, s)
  let Rest := fun s => (c = .meth (cs "_missing") → Mark s) ∧ (¬c = .meth (cs "_missing") → ReadP o "_mock_children" w s y fun d s => On (w.ask "del []" [d, .str n] s) y fun _ s => Mark s)
  Among o "__dict__" n w s y fun b s => (b = true → On (w.ask "_safe_super" [.meth (cs "NonCallableMock"), o] s) y fun p s => Meth p "__delattr__" [.str n] w s y fun _ s => Rest s) ∧
    (¬b = true → (c = .meth (cs "_deleted") → y = (.error (attrX n), s)) ∧ (¬c = .meth (cs "_deleted") → Rest s))
theorem delRest_iff {o n w s y} : DelRest o n w s y ↔ y = delRest o n w s := by
  unfold DelRest delRest; simp only [bind_run, ite_run, cls]
  have m := fun (s : S) => store_iff (o := o) (d := "_mock_children") (t := n) (v := .meth (cs "_deleted")) (w := w) (s := s) (y := y) (K := fun s => y = (.ok .none, s)) (k := fun _ s => (.ok .none, s)) fun _ _ => Iff.rfl
  have r := fun (c : V) (s : S) => if_iff (c := c = .meth (cs "_missing")) (m s) (readP_iff (o := o) (n := "_mock_children") (w := w) (s := s) (y := y) fun d s => on_iff (r := w.ask "del []" [d, .str n] s) (y := y) fun _ s => m s)
  exact readP_iff fun _ _ => meth_iff fun _ _ => among_iff fun _ _ => if_iff (on_iff fun _ _ => meth_iff fun _ _ => r _ _) (if_iff Iff.rfl (r _ _))
def delAttrU (o : V) (n : T) : M V :=
  if n ∈ allMagics then do
    let t ← call "type" [o]
    if (← among t "__dict__" n) = true then do
      let t ← call "type" [o]; let _ ← call "delattr" [t, .str n]
      if (← among o "__dict__" n) = true then delRest o n else return .none
    else delRest o n
  else delRest o n
def DelAttrAt (o : V) (n : T) (w : World) (s : S) (y : R V) : Prop := (n ∈ allMagics → On (w.ask "type" [o] s) y fun t s => Among t "__dict__" n w s y fun b s =>
    (b = true → On (w.ask "type" [o] s) y fun t s => On (w.ask "delattr" [t, .str n] s) y fun _ s => Among o "__dict__" n w s y fun b s => (b = true → DelRest o n w s y) ∧ (¬b = true → y = (.ok .none, s))) ∧ (¬b = true → DelRest o n w s y)) ∧
  (¬n ∈ allMagics → DelRest o n w s y)
theorem delAttrU_iff {o n w s y} : DelAttrAt o n w s y ↔ y = delAttrU o n w s := by
  unfold DelAttrAt delAttrU; simp only [bind_run, ite_run]
  exact if_iff (on_iff fun _ _ => among_iff fun _ _ => if_iff (on_iff fun _ _ => on_iff fun _ _ => among_iff fun _ _ => if_iff delRest_iff Iff.rfl) delRest_iff) delRest_iff

/-! ### _get_child_mock (:1062-1098) -/
/-- `v in l` for a set of names -/
def isOneOf (v : V) (l : List T) : Bool := match v with | .str t => decide (t ∈ l) | _ => false
def OneOf (v : V) (l : List T) : Prop := ∃ t ∈ l, v = .str t
theorem oneOf_iff {v l} : OneOf v l ↔ isOneOf v l = true := by
  unfold OneOf isOneOf; cases v with
  | str t => rw [decide_eq_true_iff]; exact ⟨fun ⟨_, h, e⟩ => (by cases e; exact h), fun h => ⟨t, h, rfl⟩⟩
  | _ => exact ⟨fun ⟨_, _, e⟩ => (by cases e), fun h => by cases h⟩
/-- `super()`-like choice of the class, for the kind t of the mock -/
def kidOfKind (o t name : V) (kw : Names) : M V := do
  if (← isA "issubclass" [t, cls "AsyncMockMixin"]) = true then
    if isOneOf name syncMagics = true then call "MagicMock" [] kw
    else do
      let m ← readP o "_mock_methods"
      if (← truthM m) = true then do if (← inM name (← readP o "_mock_methods")) = true then call "MagicMock" [] kw else call "AsyncMock" [] kw else call "AsyncMock" [] kw
  else if (← isA "issubclass" [t, cls "CallableMixin"]) = true then do let k ← second (← readP t "__mro__"); callV k [] kw
  else if (← isA "issubclass" [t, cls "NonCallableMagicMock"]) = true then call "MagicMock" [] kw
  else if (← isA "issubclass" [t, cls "NonCallableMock"]) = true then call "Mock" [] kw
  else raise (unboundX "klass")
def KidOfKind (o t name : V) (kw : Names) (w : World) (s : S) (y : R V) : Prop := IsA "issubclass" [t, .meth (cs "AsyncMockMixin")] w s y fun b s =>
  (b = true → (OneOf name syncMagics → y = w.ask "MagicMock" [] s kw) ∧ (¬OneOf name syncMagics → ReadP o "_mock_methods" w s y fun m s => Truth m w s y fun b s =>
    (b = true → ReadP o "_mock_methods" w s y fun m s => InAt name m w s y fun b s => (b = true → y = w.ask "MagicMock" [] s kw) ∧ (¬b = true → y = w.ask "AsyncMock" [] s kw)) ∧ (¬b = true → y = w.ask "AsyncMock" [] s kw))) ∧
  (¬b = true → IsA "issubclass" [t, .meth (cs "CallableMixin")] w s y fun b s => (b = true → ReadP t "__mro__" w s y fun m s => Second m w s y fun k s => Called k [] kw w s y fun r s => y = (.ok r, s)) ∧
    (¬b = true → IsA "issubclass" [t, .meth (cs "NonCallableMagicMock")] w s y fun b s => (b = true → y = w.ask "MagicMock" [] s kw) ∧
      (¬b = true → IsA "issubclass" [t, .meth (cs "NonCallableMock")] w s y fun b s => (b = true → y = w.ask "Mock" [] s kw) ∧
        (¬b = true → y = (.error (builtinX "UnboundLocalError" ["NameError"] (cs "cannot access local variable 'klass' where it is not associated with a value")), s)))))
theorem kidOfKind_iff {o t n k w s y} : KidOfKind o t n k w s y ↔ y = kidOfKind o t n k w s := by
  unfold KidOfKind kidOfKind; simp only [bind_run, ite_run, oneOf_iff, cls]
  exact isA_iff fun _ _ => if_iff (if_iff Iff.rfl (readP_iff fun _ _ => truth_iff fun _ _ => if_iff (readP_iff fun _ _ => in_iff fun _ _ => if_iff Iff.rfl Iff.rfl) Iff.rfl))
    (isA_iff fun _ _ => if_iff (readP_iff fun _ _ => second_iff fun _ _ => called_end) (isA_iff fun _ _ => if_iff Iff.rfl (isA_iff fun _ _ => if_iff Iff.rfl Iff.rfl)))
def childMock (o : V) (kw : Names) : M V := do
  if (← truthM (← readP o "_mock_sealed")) = true then do
    let a ← (match kw.find? fun p => decide (p.1 = cs "name") with | some p => do return cs "." ++ (← shown p.2) | none => return cs "()" : M T)
    let t ← text (← plusM (← meth o "_extract_mock_name") (.str a))
    raise (attrX t)
  else do
    let name := kwGet kw "_new_name"
    let l ← call "[]" [← readP o "__dict__", st "_spec_asyncs"]
    if (← inM name l) = true then call "AsyncMock" [] kw
    else do
      let t ← call "type" [o]
      if (← isA "issubclass" [t, cls "MagicMock"]) = true then (if isOneOf name asyncMagics = true then call "AsyncMock" [] kw else kidOfKind o t name kw) else kidOfKind o t name kw
def ChildMockAt (o : V) (kw : Names) (w : World) (s : S) (y : R V) : Prop := ReadP o "_mock_sealed" w s y fun b s => Truth b w s y fun b s =>
  (b = true → let Refuse := fun (a : T) s => Meth o "_extract_mock_name" [] w s y fun m s => Plus m (.str a) w s y fun m s => IsText m s y fun t => y = (.error (attrX t), s)
    (∀ p, kw.find? (fun p => decide (p.1 = cs "name")) = some p → Shown p.2 w s y fun t s => Refuse (cs "." ++ t) s) ∧ (kw.find? (fun p => decide (p.1 = cs "name")) = none → Refuse (cs "()") s)) ∧
  (¬b = true → ReadP o "__dict__" w s y fun d s => On (w.ask "[]" [d, .str (cs "_spec_asyncs")] s) y fun l s => InAt (kwGet kw "_new_name") l w s y fun b s => (b = true → y = w.ask "AsyncMock" [] s kw) ∧
    (¬b = true → On (w.ask "type" [o] s) y fun t s => IsA "issubclass" [t, .meth (cs "MagicMock")] w s y fun b s =>
      (b = true → (OneOf (kwGet kw "_new_name") asyncMagics → y = w.ask "AsyncMock" [] s kw) ∧ (¬OneOf (kwGet kw "_new_name") asyncMagics → KidOfKind o t (kwGet kw "_new_name") kw w s y)) ∧ (¬b = true → KidOfKind o t (kwGet kw "_new_name") kw w s y)))
theorem childMock_iff {o k w s y} : ChildMockAt o k w s y ↔ y = childMock o k w s := by
  unfold ChildMockAt childMock; simp only [bind_run, ite_run, oneOf_iff, cls]
  refine readP_iff fun _ _ => truth_iff fun _ _ => if_iff ?_ (readP_iff fun _ _ => on_iff fun _ _ => in_iff fun _ _ => if_iff Iff.rfl (on_iff fun _ _ => isA_iff fun _ _ => if_iff (if_iff Iff.rfl kidOfKind_iff) kidOfKind_iff))
  have r := fun (a : T) (s : S) => meth_iff (o := o) (n := "_extract_mock_name") (a := []) (w := w) (s := s) (y := y) fun m s => plus_iff (a := m) (b := .str a) (w := w) (s := s) (y := y) fun m s => isText_iff (v := m) (w := w) (s := s) (y := y) (K := fun t => y = (.error (attrX t), s)) (k := fun t s => (.error (attrX t), s)) fun _ => Iff.rfl
  rw [opt_iff]
  cases k.find? fun p => decide (p.1 = cs "name") with
  | none => exact r _ _
  | some p => dsimp only; simp only [bind_run, then_then, pure_run, then_ok]; exact shown_iff fun _ _ => r _ _
end PyLean.TextLibs.Pdb.Out.Dt.Ut

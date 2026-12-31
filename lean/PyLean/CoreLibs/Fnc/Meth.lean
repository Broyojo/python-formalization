import PyLean.CoreLibs.Blt.World
import PyLean.CoreLibs.Mobj.ObjLaws

/-! Methods and instance methods, Objects/classobject.c, CPython 3.15.2: the functions as they are written, and their laws. Programs, steps and laws are written as in Blt/Base.lean. -/

namespace PyLean.CoreLibs.Fnc.Mt

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Mobj

variable {O E S α β : Type}

inductive Cmp | lt | le | eq | ne | gt | ge
  deriving DecidableEq
/-- What the functions ask the rest of the interpreter for -/
structure MtEnv (O E S : Type) where
  none : O
  true_ : O
  false_ : O
  notImplemented : O
  /-- the str with this text, which the names in the C code are too -/
  str : String → O
  /-- __FILE__ -/
  file : String
  isAttrErr : E → Bool
  isStr : O → Bool
  strText : O → String
  callable : O → Bool
  /-- PyMethod_Check(), PyInstanceMethod_Check(), PyType_Check() -/
  isMethod : O → Bool
  isInstance : O → Bool
  isType : O → Bool
  /-- im_func and im_self of a method, and func of an instancemethod; they do not change. -/
  imFunc : O → O
  imSelf : O → O
  func : O → O
  /-- a new method and a new instancemethod with these fields, and a new tuple -/
  newMethod : O → O → S → O × S
  newInstance : O → S → O × S
  tuple : List O → S → O × S
  /-- Py_TYPE(), the text of PyType_GetName(), and `%p` -/
  typeOf : O → S → O
  className : O → S → String
  address : O → String
  /-- _PyType_LookupRef(), whether the type of an object has tp_descr_get, and a call of it with the descriptor, the object and the type -/
  lookup : O → O → S → Option O
  hasGet : O → S → Bool
  get : O → O → O → Op E S O
  /-- PyObject_GetAttr(), PyObject_GetOptionalAttr(), `%R`, PyObject_RichCompareBool() with Py_EQ, _PyEval_GetBuiltin() -/
  getAttr : O → O → Op E S O
  optAttr : O → O → Op E S (Option O)
  repr : O → Op E S String
  eq : O → O → Op E S Bool
  builtin : String → Op E S O
  /-- a call with the arguments and the keywords, and PyObject_Call() with a tuple and a dict or NULL -/
  vectorcall : O → List O → List (String × O) → Op E S O
  call : O → O → Option O → Op E S O

/-- PyErr_BadInternalCall() in this line of the file -/
def badCall_ (N : MtEnv O E S) (line : Nat) : L E S α := fail "SystemError" s!"{N.file}:{line}: bad argument to internal function"
/-- _Py_IsPrivateName() for a str (Python/symtable.c:3311-3329) -/
def isPrivate (s : List Char) : Bool := !(s.length < 3 || s[0]? != some '_' || s[1]? != some '_') && !(s[s.length - 1]? == some '_' && s[s.length - 2]? == some '_')
/-- _Py_Mangle() for a private name (Python/symtable.c:3332-3391): `none` is the name itself. -/
def mangle (cls name : List Char) : Option (List Char) :=
  if name.contains '.' then none
  else match cls.dropWhile (· == '_') with | [] => none | c => some ('_' :: c ++ name)

/-- PyMethod_Function() (:26-33) -/
def methodFunction_ (N : MtEnv O E S) (im : O) : L E S O := if N.isMethod im = false then badCall_ N 29 else return N.imFunc im
/-- PyMethod_Self() (:36-43) -/
def methodSelf_ (N : MtEnv O E S) (im : O) : L E S O := if N.isMethod im = false then badCall_ N 39 else return N.imSelf im
/-- method_vectorcall() (:47-56) -/
def methodCall_ (N : MtEnv O E S) (m : O) (args : List O) (kw : List (String × O)) : L E S O := op (N.vectorcall (N.imFunc m) (N.imSelf m :: args) kw)
/-- PyMethod_New() (:65-84); self is NULL when it is left out. -/
def methodNew_ (N : MtEnv O E S) (func : O) (self : Option O) : L E S O := match self with
  | none => badCall_ N 68
  | some self => make (N.newMethod func self)
/-- The name in method___reduce___impl() (:98-113) -/
def plainName (N : MtEnv O E S) (m name : O) (s : S) : O := if (N.isStr name && isPrivate (N.strText name).toList) = true then
    match mangle (N.className (if N.isType (N.imSelf m) = true then N.imSelf m else N.typeOf (N.imSelf m) s) s).toList (N.strText name).toList with
      | none => name | some t => N.str (String.ofList t)
  else name
/-- method___reduce___impl() (:91-116) -/
def reduce_ (N : MtEnv O E S) (m : O) : L E S O := do
  let name ← op (N.getAttr (N.imFunc m) (N.str "__name__"))
  let name ← withS fun s => return plainName N m name s
  let g ← op (N.builtin "getattr")
  let pair ← make (N.tuple [N.imSelf m, name])
  make (N.tuple [g, pair])
/-- method_get_doc() (:143-147) -/
def methodDoc_ (N : MtEnv O E S) (m : O) : L E S O := op (N.getAttr (N.imFunc m) (N.str "__doc__"))
/-- method_getattro() (:155-182) and instancemethod_getattro() (:388-412) from the look into the type on; both types are ready. -/
def attr_ (N : MtEnv O E S) (func m name : O) : L E S O := withS fun s => match N.lookup (N.typeOf m s) name s with
  | none => op (N.getAttr func name)
  | some d => if N.hasGet d s = true then op (N.get d m (N.typeOf m s)) else return d
/-- method_getattro() -/
def methodAttr_ (N : MtEnv O E S) (m name : O) : L E S O := attr_ N (N.imFunc m) m name
/-- method_repr() (:253-278) -/
def methodRepr_ (N : MtEnv O E S) (m : O) : L E S String := do
  let q ← op (N.optAttr (N.imFunc m) (N.str "__qualname__"))
  let q ← (match q with
    | some q => pure (some q)
    | none => op (N.optAttr (N.imFunc m) (N.str "__name__")) : L E S (Option O))
  let t := match q with | none => "?" | some q => if N.isStr q = true then N.strText q else "?"
  let r ← op (N.repr (N.imSelf m))
  return s!"<bound method {t} of {r}>"
/-- method_descr_get() (:307-311) -/
def methodGet_ (_ : MtEnv O E S) (m : O) (_obj _cls : Option O) : L E S O := return m
/-- PyInstanceMethod_New() (:347-355) -/
def instNew_ (N : MtEnv O E S) (func : O) : L E S O := make (N.newInstance func)
/-- PyInstanceMethod_Function() (:358-365) -/
def instFunction_ (N : MtEnv O E S) (im : O) : L E S O := if N.isInstance im = false then badCall_ N 361 else return N.func im
/-- instancemethod_get_doc() (:376-380) -/
def instDoc_ (N : MtEnv O E S) (m : O) : L E S O := op (N.getAttr (N.func m) (N.str "__doc__"))
/-- instancemethod_getattro() -/
def instAttr_ (N : MtEnv O E S) (m name : O) : L E S O := attr_ N (N.func m) m name
/-- instancemethod_call() (:428-431) -/
def instCall_ (N : MtEnv O E S) (m args : O) (kw : Option O) : L E S O := op (N.call (N.func m) args kw)
/-- instancemethod_descr_get() (:434-441) -/
def instGet_ (N : MtEnv O E S) (m : O) (obj _type : Option O) : L E S O := match obj with
  | none => return N.func m
  | some obj => methodNew_ N (N.func m) (some obj)
/-- instancemethod_richcompare() (:444-466) -/
def instCompare_ (N : MtEnv O E S) (a b : O) (c : Cmp) : L E S O :=
  if (c ≠ .eq ∧ c ≠ .ne) ∨ N.isInstance a = false ∨ N.isInstance b = false then return N.notImplemented
  else do
    let e ← op (N.eq (N.func a) (N.func b))
    return if c = .eq then (if e = true then N.true_ else N.false_) else (if e = true then N.false_ else N.true_)
/-- instancemethod_repr() (:469-492); for another object the second PyErr_BadInternalCall() takes the place of the first. -/
def instRepr_ (N : MtEnv O E S) (m : O) : L E S String := if N.isInstance m = false then badCall_ N 476 else do
  let q ← op (N.optAttr (N.func m) (N.str "__name__"))
  return s!"<instancemethod {match q with | none => "?" | some q => if N.isStr q = true then N.strText q else "?"} at {N.address m}>"
/-- instancemethod_new_impl() (:504-514) -/
def instNewImpl_ (N : MtEnv O E S) (func : O) : L E S O := if N.callable func = false then fail "TypeError" "first argument must be callable" else instNew_ N func

/-! ### The laws -/
/-- name is `__` and at least one character more, and does not end with `__`. -/
def Private (name : String) : Prop := ∃ r, name.toList = '_' :: '_' :: r ∧ r ≠ [] ∧ ¬∃ p, name.toList = p ++ ['_', '_']
/-- What a method looks up instead of name: `_Class__name` for a private one, where the underscores in front of the name of the class are left out; the name itself when it has a dot or the class only underscores. -/
def Mangled (cls name : String) (r : Option String) : Prop :=
  ('.' ∈ name.toList → r = none) ∧ ('.' ∉ name.toList → ∀ u c, cls.toList = u ++ c → (∀ x ∈ u, x = '_') → c.head? ≠ some '_' → (c = [] → r = none) ∧ (c ≠ [] → r = some ("_" ++ String.ofList c ++ name)))
/-- The attribute of the type, bound to the object when it is a descriptor; else the attribute of the function -/
def AttrAt (N : MtEnv O E S) (func m name : O) (s : S) (y : Res E S O) : Prop :=
  Opt (N.lookup (N.typeOf m s) name s) (Ask (N.getAttr func name s) y fun v s => y = (.ok v, s)) fun d =>
    (N.hasGet d s = true → Ask (N.get d m (N.typeOf m s) s) y fun v s => y = (.ok v, s)) ∧ (¬N.hasGet d s = true → y = (.ok d, s))
def NameIs (N : MtEnv O E S) (q : Option O) (t : String) : Prop := (∀ v, q = some v → N.isStr v = true → t = N.strText v) ∧ ((∀ v, q = some v → N.isStr v = false) → t = "?")
def PairAt (N : MtEnv O E S) (m name : O) (s : S) (y : Res E S O) : Prop := Ask (N.builtin "getattr" s) y fun g s => ∀ t s', (t, s') = N.tuple [N.imSelf m, name] s → y = (.ok (N.tuple [g, t] s').1, (N.tuple [g, t] s').2)
def ReduceAt (N : MtEnv O E S) (m : O) (s : S) (y : Res E S O) : Prop := Ask (N.getAttr (N.imFunc m) (N.str "__name__") s) y fun name s =>
  ∀ v, (¬(N.isStr name = true ∧ Private (N.strText name)) → v = name) →
    (N.isStr name = true ∧ Private (N.strText name) → ∀ cls, (N.isType (N.imSelf m) = true → cls = N.imSelf m) → (N.isType (N.imSelf m) = false → cls = N.typeOf (N.imSelf m) s) →
      ∀ r, Mangled (N.className cls s) (N.strText name) r → v = r.elim name N.str) → PairAt N m v s y

theorem private_iff (n : String) : Private n ↔ isPrivate n.toList = true := by
  unfold Private isPrivate
  generalize n.toList = l
  have tail : (∃ p, l = p ++ ['_', '_']) ↔ (2 ≤ l.length ∧ l[l.length - 1]? = some '_' ∧ l[l.length - 2]? = some '_') := by
    constructor
    · rintro ⟨p, rfl⟩; simp
    · rintro ⟨h, h1, h2⟩
      refine ⟨l.take (l.length - 2), ?_⟩
      apply List.ext_getElem?; intro i
      by_cases a : i < l.length - 2
      · rw [List.getElem?_append_left (by simp; omega), List.getElem?_take]; simp [a]
      · rw [List.getElem?_append_right (by simp; omega)]
        have e : min (l.length - 2) l.length = l.length - 2 := by omega
        simp only [List.length_take, e]
        by_cases b : i = l.length - 2
        · subst b; simp [h2]
        · by_cases c : i = l.length - 1
          · subst c; rw [h1, show l.length - 1 - (l.length - 2) = 1 by omega]; rfl
          · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
  rw [tail]
  match l with
  | [] => simp
  | [a] => simp
  | [a, b] => simp; intro x _ _ h k; exact absurd h k
  | a :: b :: c :: r =>
    have h2 : 2 ≤ (a :: b :: c :: r).length := by simp
    have h3 : ¬(a :: b :: c :: r).length < 3 := by simp
    simp only [h2, h3, true_and]
    generalize (a :: b :: c :: r)[(a :: b :: c :: r).length - 1]? = p
    generalize (a :: b :: c :: r)[(a :: b :: c :: r).length - 2]? = q
    by_cases ha : a = '_' <;> by_cases hb : b = '_' <;> by_cases hp : p = some '_' <;> by_cases hq : q = some '_' <;> simp [ha, hb, hp, hq]
theorem split_ : ∀ l : List Char, ∃ u, l = u ++ l.dropWhile (· == '_') ∧ ∀ x ∈ u, x = '_'
  | [] => ⟨[], rfl, by simp⟩
  | x :: l => by
    by_cases h : x = '_'
    · obtain ⟨u, e, a⟩ := split_ l
      refine ⟨x :: u, ?_, fun y m => ?_⟩
      · subst h; simpa using e
      · rcases List.mem_cons.1 m with m | m
        · rw [m, h]
        · exact a y m
    · exact ⟨[], by simp [h], by simp⟩
theorem drop_ : ∀ (u k : List Char), (∀ x ∈ u, x = '_') → k.head? ≠ some '_' → (u ++ k).dropWhile (· == '_') = k
  | [], [], _, _ => rfl
  | [], x :: k, _, h => by simp at h; simp [h]
  | x :: u, k, a, h => by have := drop_ u k (fun x m => a x (by simp [m])) h; rw [a x (by simp)]; simpa using this
theorem mangled_iff (c n : String) (r : Option String) : Mangled c n r ↔ r = (mangle c.toList n.toList).map String.ofList := by
  unfold Mangled mangle
  by_cases d : '.' ∈ n.toList
  · simp [d]
  · have ex := split_ c.toList
    have hd : (c.toList.dropWhile (· == '_')).head? ≠ some '_' := by
      intro h; have := List.head?_dropWhile_not (· == '_') c.toList; rw [h] at this; simp at this
    have nd : n.toList.contains '.' = false := by simpa using d
    rw [nd]
    constructor
    · rintro ⟨_, h⟩
      obtain ⟨u, e, a⟩ := ex
      have h := h d u _ e a hd
      rcases k : c.toList.dropWhile (· == '_') with _ | ⟨x, k'⟩
      · exact h.1 k
      · rw [k] at h; rw [h.2 (by simp)]; simp [← String.toList_inj]
    · intro h; refine ⟨fun q => absurd q d, fun _ u k e a b => ?_⟩
      rw [e, drop_ u k a b] at h
      constructor
      · intro z; subst z; exact h
      · intro z; cases k with | nil => exact absurd rfl z | cons x k => rw [h]; simp [← String.toList_inj]

structure MtFns where
  methodFunction : ∀ {O E S}, MtEnv O E S → O → L E S O
  methodSelf : ∀ {O E S}, MtEnv O E S → O → L E S O
  methodCall : ∀ {O E S}, MtEnv O E S → O → List O → List (String × O) → L E S O
  methodNew : ∀ {O E S}, MtEnv O E S → O → Option O → L E S O
  reduce : ∀ {O E S}, MtEnv O E S → O → L E S O
  methodDoc : ∀ {O E S}, MtEnv O E S → O → L E S O
  methodAttr : ∀ {O E S}, MtEnv O E S → O → O → L E S O
  methodRepr : ∀ {O E S}, MtEnv O E S → O → L E S String
  methodGet : ∀ {O E S}, MtEnv O E S → O → Option O → Option O → L E S O
  instNew : ∀ {O E S}, MtEnv O E S → O → L E S O
  instFunction : ∀ {O E S}, MtEnv O E S → O → L E S O
  instDoc : ∀ {O E S}, MtEnv O E S → O → L E S O
  instAttr : ∀ {O E S}, MtEnv O E S → O → O → L E S O
  instCall : ∀ {O E S}, MtEnv O E S → O → O → Option O → L E S O
  instGet : ∀ {O E S}, MtEnv O E S → O → Option O → Option O → L E S O
  instCompare : ∀ {O E S}, MtEnv O E S → O → O → Cmp → L E S O
  instRepr : ∀ {O E S}, MtEnv O E S → O → L E S String
  instNewImpl : ∀ {O E S}, MtEnv O E S → O → L E S O
def mtFns : MtFns := ⟨methodFunction_, methodSelf_, methodCall_, methodNew_, reduce_, methodDoc_, methodAttr_, methodRepr_, methodGet_, instNew_, instFunction_, instDoc_, instAttr_, instCall_, instGet_, instCompare_, instRepr_, instNewImpl_⟩
structure MtAt (F : MtFns) {O E S : Type} (N : MtEnv O E S) (s : S) (m a : O) (d t : Option O) (args : List O) (kw : List (String × O)) (c : Cmp) : Prop where
  methodFunction : ∀ y, ((N.isMethod m = false → y = (.error (.new "SystemError" s!"{N.file}:{(29 : Nat)}: bad argument to internal function"), s)) ∧ (¬N.isMethod m = false → y = (.ok (N.imFunc m), s))) ↔ Gives (F.methodFunction N m) s y
  methodSelf : ∀ y, ((N.isMethod m = false → y = (.error (.new "SystemError" s!"{N.file}:{(39 : Nat)}: bad argument to internal function"), s)) ∧ (¬N.isMethod m = false → y = (.ok (N.imSelf m), s))) ↔ Gives (F.methodSelf N m) s y
  methodCall : ∀ y, (Ask (N.vectorcall (N.imFunc m) ([N.imSelf m] ++ args) kw s) y fun v s => y = (.ok v, s)) ↔ Gives (F.methodCall N m args kw) s y
  methodNew : ∀ y, (Opt d (y = (.error (.new "SystemError" s!"{N.file}:{(68 : Nat)}: bad argument to internal function"), s)) fun o => y = (.ok (N.newMethod m o s).1, (N.newMethod m o s).2)) ↔ Gives (F.methodNew N m d) s y
  reduce : ∀ y, ReduceAt N m s y ↔ Gives (F.reduce N m) s y
  methodDoc : ∀ y, (Ask (N.getAttr (N.imFunc m) (N.str "__doc__") s) y fun v s => y = (.ok v, s)) ↔ Gives (F.methodDoc N m) s y
  methodAttr : ∀ y, AttrAt N (N.imFunc m) m a s y ↔ Gives (F.methodAttr N m a) s y
  methodRepr : ∀ y, (Ask (N.optAttr (N.imFunc m) (N.str "__qualname__") s) y fun q s =>
    Opt q (Ask (N.optAttr (N.imFunc m) (N.str "__name__") s) y fun q s => Ask (N.repr (N.imSelf m) s) y fun r s => ∀ t, NameIs N q t → y = (.ok s!"<bound method {t} of {r}>", s))
      fun q => Ask (N.repr (N.imSelf m) s) y fun r s => ∀ t, NameIs N (some q) t → y = (.ok s!"<bound method {t} of {r}>", s)) ↔ Gives (F.methodRepr N m) s y
  methodGet : ∀ y, y = (.ok m, s) ↔ Gives (F.methodGet N m d t) s y
  instNew : ∀ y, y = (.ok (N.newInstance m s).1, (N.newInstance m s).2) ↔ Gives (F.instNew N m) s y
  instFunction : ∀ y, ((N.isInstance m = false → y = (.error (.new "SystemError" s!"{N.file}:{(361 : Nat)}: bad argument to internal function"), s)) ∧ (¬N.isInstance m = false → y = (.ok (N.func m), s))) ↔ Gives (F.instFunction N m) s y
  instDoc : ∀ y, (Ask (N.getAttr (N.func m) (N.str "__doc__") s) y fun v s => y = (.ok v, s)) ↔ Gives (F.instDoc N m) s y
  instAttr : ∀ y, AttrAt N (N.func m) m a s y ↔ Gives (F.instAttr N m a) s y
  instCall : ∀ y, (Ask (N.call (N.func m) a d s) y fun v s => y = (.ok v, s)) ↔ Gives (F.instCall N m a d) s y
  instGet : ∀ y, (Opt d (y = (.ok (N.func m), s)) fun o => y = (.ok (N.newMethod (N.func m) o s).1, (N.newMethod (N.func m) o s).2)) ↔ Gives (F.instGet N m d t) s y
  instCompare : ∀ y, ((((c ≠ .eq ∧ c ≠ .ne) ∨ N.isInstance m = false ∨ N.isInstance a = false) → y = (.ok N.notImplemented, s)) ∧ (¬((c ≠ .eq ∧ c ≠ .ne) ∨ N.isInstance m = false ∨ N.isInstance a = false) →
    Ask (N.eq (N.func m) (N.func a) s) y fun e s => ∀ b : Bool, (b = true ↔ (c = .eq ↔ e = true)) → y = (.ok (if b = true then N.true_ else N.false_), s))) ↔ Gives (F.instCompare N m a c) s y
  instRepr : ∀ y, ((N.isInstance m = false → y = (.error (.new "SystemError" s!"{N.file}:{(476 : Nat)}: bad argument to internal function"), s)) ∧ (¬N.isInstance m = false →
    Ask (N.optAttr (N.func m) (N.str "__name__") s) y fun q s => ∀ t, NameIs N q t → y = (.ok s!"<instancemethod {t} at {N.address m}>", s))) ↔ Gives (F.instRepr N m) s y
  instNewImpl : ∀ y, ((N.callable m = false → y = (.error (.new "TypeError" "first argument must be callable"), s)) ∧ (¬N.callable m = false → y = (.ok (N.newInstance m s).1, (N.newInstance m s).2))) ↔ Gives (F.instNewImpl N m) s y
def MtLaw (F : MtFns) : Prop := ∀ (O E S : Type) (N : MtEnv O E S) s m a d t args kw c, MtAt F N s m a d t args kw c
def MtLaws : Prop := MtLaw mtFns

theorem name_iff {N : MtEnv O E S} {q : Option O} {t : String} : NameIs N q t ↔ t = (match q with | none => "?" | some q => if N.isStr q = true then N.strText q else "?") := by
  unfold NameIs; cases q with
  | none => simp
  | some v => by_cases h : N.isStr v = true <;> simp [h]
theorem named {N : MtEnv O E S} {q : Option O} {g : String → String} {s : S} {y : Res E S String} : (∀ t, NameIs N q t → y = (.ok (g t), s)) ↔ y = (.ok (g (match q with | none => "?" | some q => if N.isStr q = true then N.strText q else "?")), s) :=
  ⟨fun h => h _ (name_iff.2 rfl), fun h t k => by rw [name_iff.1 k]; exact h⟩
theorem attr_iff {N : MtEnv O E S} {f m a : O} {s y} : AttrAt N f m a s y ↔ Gives (attr_ N f m a) s y := by
  unfold AttrAt attr_; refine Iff.trans ?_ withS_iff.symm
  exact opt_iff ask_last fun _ => if_iff ask_last gives_pure
theorem pair_iff {N : MtEnv O E S} {m v : O} {s y} : PairAt N m v s y ↔ Gives (do let g ← op (N.builtin "getattr"); let pair ← make (N.tuple [N.imSelf m, v]); make (N.tuple [g, pair])) s y :=
  ask_iff fun g s => by
    refine Iff.trans ?_ (make_iff (f := N.tuple [N.imSelf m, v]) (K := fun t s => y = (.ok (N.tuple [g, t] s).1, (N.tuple [g, t] s).2)) fun t s => make_last (f := N.tuple [g, t]))
    exact ⟨fun h => h _ _ rfl, fun h t s' e => by rw [← e] at h; exact h⟩
theorem plain_iff {N : MtEnv O E S} {m name v : O} {s : S} : ((¬(N.isStr name = true ∧ Private (N.strText name)) → v = name) ∧
    (N.isStr name = true ∧ Private (N.strText name) → ∀ cls, (N.isType (N.imSelf m) = true → cls = N.imSelf m) → (N.isType (N.imSelf m) = false → cls = N.typeOf (N.imSelf m) s) →
      ∀ r, Mangled (N.className cls s) (N.strText name) r → v = r.elim name N.str)) ↔ v = plainName N m name s := by
  unfold plainName
  simp only [mangled_iff, private_iff, Bool.and_eq_true]
  by_cases h : N.isStr name = true ∧ isPrivate (N.strText name).toList = true
  · rw [ite_eq_left h]
    have e : ∀ o : Option (List Char), (o.map String.ofList).elim name N.str = (match o with | none => name | some t => N.str (String.ofList t)) := fun o => by cases o <;> rfl
    constructor
    · intro q
      rw [← e]
      by_cases k : N.isType (N.imSelf m) = true
      · rw [ite_eq_left k]; exact q.2 h _ (fun _ => rfl) (fun z => by rw [k] at z; cases z) _ rfl
      · rw [ite_eq_right k]; exact q.2 h _ (fun z => absurd z k) (fun _ => rfl) _ rfl
    · intro q
      refine ⟨fun z => absurd h z, fun _ cls c1 c2 r z => ?_⟩
      rw [z, e, q]
      by_cases k : N.isType (N.imSelf m) = true
      · rw [ite_eq_left k, c1 k]
      · rw [ite_eq_right k, c2 (by simpa using k)]
  · rw [ite_eq_right h]; exact ⟨fun q => q.1 h, fun q => ⟨fun _ => q, fun z => absurd z h⟩⟩
theorem reduce_iff {N : MtEnv O E S} {m : O} {s y} : ReduceAt N m s y ↔ Gives (reduce_ N m) s y := by
  refine ask_iff fun name s => ?_
  refine Iff.trans ?_ (gives_of_run (m := withS fun s => pure (plainName N m name s)) (r := (.ok (plainName N m name s), s)) fun _ => rfl).symm
  refine Iff.trans ?_ (pair_iff (v := plainName N m name s))
  exact ⟨fun h => h _ (plain_iff.2 rfl).1 (plain_iff.2 rfl).2, fun h v a b => by rw [plain_iff.1 ⟨a, b⟩]; exact h⟩
theorem compare_iff {N : MtEnv O E S} {c : Cmp} {e : Bool} {s : S} {y : Res E S O} (h : c = .eq ∨ c = .ne) : (∀ b : Bool, (b = true ↔ (c = .eq ↔ e = true)) → y = (.ok (if b = true then N.true_ else N.false_), s)) ↔
    y = (.ok (if c = .eq then (if e = true then N.true_ else N.false_) else (if e = true then N.false_ else N.true_)), s) := by
  rcases h with rfl | rfl <;> cases e <;> simp
theorem mtLaws : MtLaws := fun O E S N s m a d t args kw c =>
  { methodFunction := fun _ => if_iff gives_fail gives_pure
    methodSelf := fun _ => if_iff gives_fail gives_pure
    methodCall := fun _ => ask_last
    methodNew := fun _ => opt_iff gives_fail fun _ => make_last (f := N.newMethod m _)
    reduce := fun _ => reduce_iff
    methodDoc := fun _ => ask_last
    methodAttr := fun _ => attr_iff
    methodRepr := fun y => by
      show _ ↔ Gives (methodRepr_ N m) s _; unfold methodRepr_
      refine ask_iff fun q s => ?_
      cases q with
      | none =>
        refine Iff.trans ⟨fun h => h.1 rfl, fun h => ⟨fun _ => h, nofun⟩⟩ ?_
        exact ask_iff fun q s => ask_iff fun r s => named.trans gives_pure
      | some q =>
        refine Iff.trans ⟨fun h => h.2 q rfl, fun h => ⟨nofun, fun _ e => by cases e; exact h⟩⟩ ?_
        refine Iff.trans ?_ pure_bind_iff.symm
        exact ask_iff fun r s => named.trans gives_pure
    methodGet := fun _ => gives_pure
    instNew := fun _ => make_last (f := N.newInstance m)
    instFunction := fun _ => if_iff gives_fail gives_pure
    instDoc := fun _ => ask_last
    instAttr := fun _ => attr_iff
    instCall := fun _ => ask_last
    instGet := fun _ => opt_iff gives_pure fun _ => make_last (f := N.newMethod (N.func m) _)
    instCompare := fun y => by
      show _ ↔ Gives (instCompare_ N m a c) s _; unfold instCompare_
      by_cases h : (c ≠ .eq ∧ c ≠ .ne) ∨ N.isInstance m = false ∨ N.isInstance a = false
      · rw [ite_eq_left h]; exact Iff.trans ⟨fun q => q.1 h, fun q => ⟨fun _ => q, fun z => absurd h z⟩⟩ gives_pure
      · rw [ite_eq_right h]; refine Iff.trans ⟨fun q => q.2 h, fun q => ⟨fun z => absurd z h, fun _ => q⟩⟩ ?_
        have k : c = .eq ∨ c = .ne := by cases c <;> simp at h ⊢
        exact ask_iff fun e s => (compare_iff k).trans gives_pure
    instRepr := fun y => by
      show _ ↔ Gives (instRepr_ N m) s _; unfold instRepr_
      exact if_iff gives_fail (ask_iff fun q s => (named (g := fun t => s!"<instancemethod {t} at {N.address m}>")).trans gives_pure)
    instNewImpl := fun _ => if_iff gives_fail (make_last (f := N.newInstance m)) }

/-! ### The classes MethodType and Function of Doc/howto/descriptor.rst (:1160-1200) -/
/-- object.__getattribute__() for an object without a dictionary: the attribute of the type, else AttributeError -/
def genericStep (N : MtEnv O E S) (noAttr : O → O → E) (m name : O) : Op E S O := fun s => match N.lookup (N.typeOf m s) name s with
  | some d => if N.hasGet d s = true then N.get d m (N.typeOf m s) s else (.ok d, s)
  | none => (.error (noAttr m name), s)
/-- `__getattr__` after an AttributeError of `__getattribute__` -/
def else_ (N : MtEnv O E S) (f g : Op E S O) : L E S O := do
  match ← try_ f with
  | .ok v => return v
  | .error e => if N.isAttrErr e = true then op g else throwX (.out e)
/-- MethodType.__getattribute__ and, after an AttributeError, MethodType.__getattr__ -/
def pyAttr_ (N : MtEnv O E S) [DecidableEq O] (noAttr : O → O → E) (m name : O) : L E S O :=
  if name = N.str "__doc__" then
    else_ N (N.getAttr (N.imFunc m) (N.str "__doc__")) (N.getAttr (N.imFunc m) name)
  else else_ N (genericStep N noAttr m name) (N.getAttr (N.imFunc m) name)
/-- MethodType.__call__ -/
def pyCall_ (N : MtEnv O E S) (m : O) (args : List O) (kw : List (String × O)) : L E S O := do
  let func := N.imFunc m
  let obj := N.imSelf m
  op (N.vectorcall func (obj :: args) kw)
/-- Function.__get__ -/
def pyGet_ (N : MtEnv O E S) [DecidableEq O] (f obj : O) : L E S O := if obj = N.none then return f else make (N.newMethod f obj)
structure TwFns where
  attr : ∀ {O E S}, MtEnv O E S → O → O → L E S O
  call : ∀ {O E S}, MtEnv O E S → O → List O → List (String × O) → L E S O
  inst : ∀ {O E S}, MtEnv O E S → O → Option O → Option O → L E S O
def twFns : TwFns := ⟨methodAttr_, methodCall_, instGet_⟩
structure TwAt (F : TwFns) {O E S : Type} [DecidableEq O] (N : MtEnv O E S) (noAttr : O → O → E) (s : S) (m name o : O) (t : Option O) (args : List O) (kw : List (String × O)) : Prop where
  call : ∀ y, Gives (F.call N m args kw) s y ↔ Gives (pyCall_ N m args kw) s y
  /-- the attribute of the type or of the function, when the one of the type does not raise -/
  same : name ≠ N.str "__doc__" → N.isAttrErr (noAttr m name) = true →
    (∀ d, N.lookup (N.typeOf m s) name s = some d → N.hasGet d s = true → ∀ e s', N.get d m (N.typeOf m s) s = (.error e, s') → N.isAttrErr e = false) → ∀ y, Gives (F.attr N m name) s y ↔ Gives (pyAttr_ N noAttr m name) s y
  /-- an AttributeError of the attribute of the type comes out in C, and Python asks the function then -/
  differ : name ≠ N.str "__doc__" → ∀ d e s', N.lookup (N.typeOf m s) name s = some d → N.hasGet d s = true → N.get d m (N.typeOf m s) s = (.error e, s') → N.isAttrErr e = true →
    (∀ y, Gives (F.attr N m name) s y ↔ y = (.error (.out e), s')) ∧ ∀ y, Gives (pyAttr_ N noAttr m name) s y ↔ Ask (N.getAttr (N.imFunc m) name s') y fun v s => y = (.ok v, s)
  /-- `__doc__`: the type has a getter for it, which asks the function once; Python asks twice when the first time is an AttributeError -/
  doc : ∀ d, N.lookup (N.typeOf m s) (N.str "__doc__") s = some d → N.hasGet d s = true → N.get d m (N.typeOf m s) s = N.getAttr (N.imFunc m) (N.str "__doc__") s →
    (∀ e s', N.getAttr (N.imFunc m) (N.str "__doc__") s = (.error e, s') → N.isAttrErr e = false) → ∀ y, Gives (F.attr N m (N.str "__doc__")) s y ↔ Gives (pyAttr_ N noAttr m (N.str "__doc__")) s y
  /-- Function.__get__, and the one of an instancemethod: the same for an object but None; None is an object for an instancemethod, which only NULL leaves unbound. -/
  bind : o ≠ N.none → ∀ y, Gives (F.inst N m (some o) t) s y ↔ Gives (pyGet_ N (N.func m) o) s y
  unbound : ∀ y, (Gives (F.inst N m none t) s y ↔ Gives (pyGet_ N (N.func m) N.none) s y) ∧ (Gives (F.inst N m (some N.none) t) s y ↔ y = (.ok (N.newMethod (N.func m) N.none s).1, (N.newMethod (N.func m) N.none s).2))
def TwLaw (F : TwFns) : Prop := ∀ (O E S : Type) [DecidableEq O] (N : MtEnv O E S) noAttr s m name o t args kw, TwAt F N noAttr s m name o t args kw
def TwLaws : Prop := TwLaw twFns
theorem try_op {N : MtEnv O E S} {f g : Op E S O} {s : S} {y : Res E S O} : Gives (else_ N f g) s y ↔ Try (f s) (fun e s => if N.isAttrErr e = true then Gives (op g) s y else y = (.error (.out e), s)) fun v s => y = (.ok v, s) := by
  refine Iff.symm (try_iff (k := fun r => match r with | .ok v => pure v | .error e => if N.isAttrErr e = true then op g else throwX (.out e)) (fun e s => ?_) fun _ _ => gives_pure)
  by_cases h : N.isAttrErr e = true
  · simp only [h, ite_true]
  · simp only [h, ite_false, Bool.false_eq_true]; exact gives_throw
theorem twLaws : TwLaws := fun O E S _ N noAttr s m name o t args kw =>
  { call := fun _ => Iff.rfl
    same := fun h1 h2 h3 y => by
      show Gives (methodAttr_ N m name) s y ↔ Gives (pyAttr_ N noAttr m name) s y
      unfold pyAttr_ methodAttr_; rw [ite_eq_right h1, try_op, ← attr_iff]; unfold AttrAt genericStep Opt
      rcases hl : N.lookup (N.typeOf m s) name s with _ | d
      · simp only [Try, h2, ite_true]; exact Iff.trans ⟨fun q => q.1 trivial, fun q => ⟨fun _ => q, nofun⟩⟩ ask_last
      · refine Iff.trans ⟨fun q => q.2 d rfl, fun q => ⟨nofun, fun _ e => by cases e; exact q⟩⟩ ?_
        by_cases hg : N.hasGet d s = true
        · simp only [hg, ite_true]
          refine Iff.trans ⟨fun q => q.1 trivial, fun q => ⟨fun _ => q, fun z => absurd trivial z⟩⟩ ?_
          rcases hr : N.get d m (N.typeOf m s) s with ⟨e | v, s'⟩
          · simp only [Ask, Try, h3 d hl hg e s' hr, Bool.false_eq_true, ite_false]
          · exact Iff.rfl
        · simp only [hg, Bool.false_eq_true, ite_false, Try]; exact ⟨fun q => q.2 (by simp), fun q => ⟨nofun, fun _ => q⟩⟩
    differ := fun h1 d e s' hl hg hr he => by
      constructor
      · intro y; show Gives (methodAttr_ N m name) s y ↔ _
        unfold methodAttr_; rw [← attr_iff]; unfold AttrAt Opt; rw [hl]
        refine Iff.trans ⟨fun q => q.2 d rfl, fun q => ⟨nofun, fun _ e => by cases e; exact q⟩⟩ ?_
        show ((N.hasGet d s = true → Ask (N.get d m (N.typeOf m s) s) y fun v s => y = (.ok v, s)) ∧ (¬N.hasGet d s = true → y = (.ok d, s))) ↔ _; rw [hr]; exact ⟨fun q => q.1 hg, fun q => ⟨fun _ => q, fun z => absurd hg z⟩⟩
      · intro y; unfold pyAttr_; rw [ite_eq_right h1, try_op]; unfold genericStep; simp only [hl, hg, ite_true, hr, Try, he]; exact ask_last.symm
    doc := fun d hl hg hd h3 y => by
      show Gives (methodAttr_ N m (N.str "__doc__")) s y ↔ Gives (pyAttr_ N noAttr m (N.str "__doc__")) s y
      unfold pyAttr_ methodAttr_; rw [ite_eq_left rfl, try_op, ← attr_iff]; unfold AttrAt Opt; rw [hl]
      refine Iff.trans ⟨fun q => q.2 d rfl, fun q => ⟨nofun, fun _ e => by cases e; exact q⟩⟩ ?_
      refine Iff.trans ⟨fun q => q.1 hg, fun q => ⟨fun _ => q, fun z => absurd hg z⟩⟩ ?_
      show Ask (N.get d m (N.typeOf m s) s) y (fun v s => y = (.ok v, s)) ↔ _; rw [hd]
      rcases hr : N.getAttr (N.imFunc m) (N.str "__doc__") s with ⟨e | v, s'⟩
      · simp only [Ask, Try, h3 e s' hr, Bool.false_eq_true, ite_false]
      · exact Iff.rfl
    bind := fun h y => by show Gives (instGet_ N m (some o) t) s y ↔ _; unfold pyGet_; rw [ite_eq_right h]; exact Iff.rfl
    unbound := fun y => ⟨by show Gives (instGet_ N m none t) s y ↔ _; unfold pyGet_; rw [ite_eq_left rfl]; exact Iff.rfl, (make_last (f := N.newMethod (N.func m) N.none)).symm⟩ }
end PyLean.CoreLibs.Fnc.Mt

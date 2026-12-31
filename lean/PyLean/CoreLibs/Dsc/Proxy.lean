import PyLean.CoreLibs.Mobj.ObjLaws

/-! mappingproxy, Objects/descrobject.c:1034-1317, CPython 3.15.2: the functions as they are written, and their laws. Programs, steps and laws are written as in Blt/Base.lean. -/

namespace PyLean.CoreLibs.Dsc

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Mobj

variable {O E S α β : Type}

/-- Py_LT and so on -/
inductive Cmp | lt | le | eq | ne | gt | ge
  deriving DecidableEq

/-- What mappingproxy asks the rest of the interpreter for -/
structure PxEnv (O E S : Type) where
  none : O
  notImpl : O
  /-- the field `mapping` of a proxy, which nothing changes -/
  mapping : O → O
  /-- Py_TYPE(x)->tp_name -/
  tname : O → S → String
  /-- PyObject_TypeCheck(x, &PyDictProxy_Type); this type has no subclasses -/
  isProxy : O → Bool
  /-- PyDict_CheckExact(), PyAnyDict_CheckExact() (dict and frozendict), PyODict_CheckExact() -/
  exactDict : O → Bool
  exactAnyDict : O → Bool
  exactODict : O → Bool
  /-- PyMapping_Check(), PyList_Check(), PyTuple_Check() -/
  isMapping : O → Bool
  isList : O → Bool
  isTuple : O → Bool
  /-- PyObject_Size(), PyObject_GetItem(), PyNumber_Or(), PyDict_Contains(), PySequence_Contains() -/
  size : O → Op E S Int
  getItem : O → O → Op E S O
  numberOr : O → O → Op E S O
  dictContains : O → O → Op E S Bool
  seqContains : O → O → Op E S Bool
  /-- PyObject_VectorcallMethod(): the lookup and the call of a method -/
  method : O → String → List O → Op E S O
  /-- PyObject_GetIter(), PyObject_Hash(), PyObject_Str(), PyObject_Repr() -/
  iter : O → Op E S O
  hash : O → Op E S Int
  str : O → Op E S O
  repr : O → Op E S String
  /-- PyObject_RichCompare(), PyDict_Copy() -/
  richCompare : O → O → Cmp → Op E S O
  dictCopy : O → Op E S O
  /-- a new mappingproxy with this mapping -/
  newProxy : O → S → O × S

/-- mappingproxy_len() (:1045-1049) -/
def pxLen_ (N : PxEnv O E S) (p : O) : L E S Int := op (N.size (N.mapping p))
/-- mappingproxy_getitem() (:1052-1056) -/
def pxGetitem_ (N : PxEnv O E S) (p key : O) : L E S O := op (N.getItem (N.mapping p) key)
/-- mappingproxy_or() (:1065-1074) -/
def pxOr_ (N : PxEnv O E S) (left right : O) : L E S O :=
  let left := if N.isProxy left = true then N.mapping left else left
  let right := if N.isProxy right = true then N.mapping right else right
  op (N.numberOr left right)
/-- mappingproxy_ior() (:1077-1081) -/
def pxIor_ (N : PxEnv O E S) (p _other : O) : L E S O := withS fun s => fail "TypeError" s!"'|=' is not supported by {N.tname p s}; use '|' instead"
/-- mappingproxy_contains() (:1089-1096) -/
def pxContains_ (N : PxEnv O E S) (p key : O) : L E S Bool :=
  if N.exactDict (N.mapping p) = true then op (N.dictContains (N.mapping p) key) else op (N.seqContains (N.mapping p) key)
/-- mappingproxy_get() (:1112-1128) -/
def pxGet_ (N : PxEnv O E S) (p : O) (args : List O) : L E S O := do
  let _ ← checkArgs "get" args.length 1 2
  match args with
  | key :: rest => op (N.method (N.mapping p) "get" [key, rest.head?.getD N.none])
  | [] => fail "SystemError" "NOT REACHED"
/-- mappingproxy_keys() and so on (:1131-1163) -/
def pxKeys_ (N : PxEnv O E S) (p : O) : L E S O := op (N.method (N.mapping p) "keys" [])
def pxValues_ (N : PxEnv O E S) (p : O) : L E S O := op (N.method (N.mapping p) "values" [])
def pxItems_ (N : PxEnv O E S) (p : O) : L E S O := op (N.method (N.mapping p) "items" [])
def pxCopy_ (N : PxEnv O E S) (p : O) : L E S O := op (N.method (N.mapping p) "copy" [])
def pxReversed_ (N : PxEnv O E S) (p : O) : L E S O := op (N.method (N.mapping p) "__reversed__" [])
/-- mappingproxy_getiter(), mappingproxy_hash(), mappingproxy_str(), mappingproxy_repr() (:1197-1222) -/
def pxIter_ (N : PxEnv O E S) (p : O) : L E S O := op (N.iter (N.mapping p))
def pxHash_ (N : PxEnv O E S) (p : O) : L E S Int := op (N.hash (N.mapping p))
def pxStr_ (N : PxEnv O E S) (p : O) : L E S O := op (N.str (N.mapping p))
def pxRepr_ (N : PxEnv O E S) (p : O) : L E S String := do let r ← op (N.repr (N.mapping p)); return s!"mappingproxy({r})"
/-- mappingproxy_richcompare() (:1233-1261) -/
def pxCompare_ (N : PxEnv O E S) (v w : O) (c : Cmp) : L E S O :=
  if c = .eq ∨ c = .ne then
    if N.exactDict (N.mapping v) = true ∧ ¬(N.exactAnyDict w = true ∨ N.isProxy w = true ∨ N.exactODict w = true) then do
      let copy ← op (N.dictCopy (N.mapping v))
      op (N.richCompare copy w c)
    else op (N.richCompare (N.mapping v) w c)
  else return N.notImpl
/-- mappingproxy_check_mapping() (:1264-1275) -/
def pxCheck_ (N : PxEnv O E S) (m : O) : L E S Unit :=
  if ¬N.isMapping m = true ∨ N.isList m = true ∨ N.isTuple m = true then withS fun s => fail "TypeError" s!"mappingproxy() argument must be a mapping, not {N.tname m s}" else return ()
/-- mappingproxy_new_impl() (:1287-1301): type is not looked at. -/
def pxNew_ (N : PxEnv O E S) (_type m : O) : L E S O := do
  let _ ← pxCheck_ N m
  make (N.newProxy m)
/-- PyDictProxy_New() (:1304-1317) -/
def dictProxyNew_ (N : PxEnv O E S) (m : O) : L E S O := do
  let _ ← pxCheck_ N m
  make (N.newProxy m)

/-! ### The laws -/
structure PxFns where
  len : ∀ {O E S : Type}, PxEnv O E S → O → L E S Int
  getitem : ∀ {O E S : Type}, PxEnv O E S → O → O → L E S O
  or : ∀ {O E S : Type}, PxEnv O E S → O → O → L E S O
  ior : ∀ {O E S : Type}, PxEnv O E S → O → O → L E S O
  contains : ∀ {O E S : Type}, PxEnv O E S → O → O → L E S Bool
  get : ∀ {O E S : Type}, PxEnv O E S → O → List O → L E S O
  keys : ∀ {O E S : Type}, PxEnv O E S → O → L E S O
  values : ∀ {O E S : Type}, PxEnv O E S → O → L E S O
  items : ∀ {O E S : Type}, PxEnv O E S → O → L E S O
  copy : ∀ {O E S : Type}, PxEnv O E S → O → L E S O
  reversed : ∀ {O E S : Type}, PxEnv O E S → O → L E S O
  iter : ∀ {O E S : Type}, PxEnv O E S → O → L E S O
  hash : ∀ {O E S : Type}, PxEnv O E S → O → L E S Int
  str : ∀ {O E S : Type}, PxEnv O E S → O → L E S O
  repr : ∀ {O E S : Type}, PxEnv O E S → O → L E S String
  compare : ∀ {O E S : Type}, PxEnv O E S → O → O → Cmp → L E S O
  check : ∀ {O E S : Type}, PxEnv O E S → O → L E S Unit
  new : ∀ {O E S : Type}, PxEnv O E S → O → O → L E S O
  dictProxyNew : ∀ {O E S : Type}, PxEnv O E S → O → L E S O
def pxFns : PxFns := ⟨pxLen_, pxGetitem_, pxOr_, pxIor_, pxContains_, pxGet_, pxKeys_, pxValues_, pxItems_, pxCopy_, pxReversed_, pxIter_, pxHash_, pxStr_, pxRepr_, pxCompare_, pxCheck_, pxNew_, dictProxyNew_⟩
/-- u is what `|` sees of x: the mapping of a proxy, and any other object itself. -/
def Seen (N : PxEnv O E S) (x u : O) : Prop := (N.isProxy x = true ∧ u = N.mapping x) ∨ (N.isProxy x = false ∧ u = x)
/-- What the constructor takes: an object with the slot mp_subscript that is no list and no tuple. -/
def Mapping (N : PxEnv O E S) (m : O) : Prop := N.isMapping m = true ∧ N.isList m = false ∧ N.isTuple m = false
/-- K holds behind the check for a mapping. -/
def Checked (N : PxEnv O E S) (m : O) (s : S) (y : Res E S β) (K : Prop) : Prop :=
  (¬Mapping N m → y = (.error (.new "TypeError" s!"mappingproxy() argument must be a mapping, not {N.tname m s}"), s)) ∧ (Mapping N m → K)
structure PxAt (F : PxFns) {O E S : Type} (N : PxEnv O E S) (s : S) (p k d w t : O) (c : Cmp) : Prop where
  len : ∀ y, Out (N.size (N.mapping p) s) y id ↔ Gives (F.len N p) s y
  getitem : ∀ y, Out (N.getItem (N.mapping p) k s) y id ↔ Gives (F.getitem N p k) s y
  or : ∀ y, (∀ u v, Seen N p u → Seen N w v → Out (N.numberOr u v s) y id) ↔ Gives (F.or N p w) s y
  ior : ∀ y, y = (.error (.new "TypeError" s!"'|=' is not supported by {N.tname p s}; use '|' instead"), s) ↔ Gives (F.ior N p w) s y
  contains : ∀ y, ((N.exactDict (N.mapping p) = true → Out (N.dictContains (N.mapping p) k s) y id) ∧ (¬N.exactDict (N.mapping p) = true → Out (N.seqContains (N.mapping p) k s) y id)) ↔ Gives (F.contains N p k) s y
  get1 : ∀ y, Out (N.method (N.mapping p) "get" [k, N.none] s) y id ↔ Gives (F.get N p [k]) s y
  get2 : ∀ y, Out (N.method (N.mapping p) "get" [k, d] s) y id ↔ Gives (F.get N p [k, d]) s y
  get0 : ∀ y, y = (.error (.new "TypeError" "get expected at least 1 argument, got 0"), s) ↔ Gives (F.get N p []) s y
  getN : ∀ l : List O, 2 < l.length → ∀ y, y = (.error (.new "TypeError" s!"get expected at most 2 arguments, got {l.length}"), s) ↔ Gives (F.get N p l) s y
  keys : ∀ y, Out (N.method (N.mapping p) "keys" [] s) y id ↔ Gives (F.keys N p) s y
  values : ∀ y, Out (N.method (N.mapping p) "values" [] s) y id ↔ Gives (F.values N p) s y
  items : ∀ y, Out (N.method (N.mapping p) "items" [] s) y id ↔ Gives (F.items N p) s y
  copy : ∀ y, Out (N.method (N.mapping p) "copy" [] s) y id ↔ Gives (F.copy N p) s y
  reversed : ∀ y, Out (N.method (N.mapping p) "__reversed__" [] s) y id ↔ Gives (F.reversed N p) s y
  iter : ∀ y, Out (N.iter (N.mapping p) s) y id ↔ Gives (F.iter N p) s y
  hash : ∀ y, Out (N.hash (N.mapping p) s) y id ↔ Gives (F.hash N p) s y
  str : ∀ y, Out (N.str (N.mapping p) s) y id ↔ Gives (F.str N p) s y
  repr : ∀ y, Out (N.repr (N.mapping p) s) y (fun r => s!"mappingproxy({r})") ↔ Gives (F.repr N p) s y
  /-- `<`, `<=`, `>` and `>=` ask nothing. -/
  order : c ≠ .eq → c ≠ .ne → ∀ y, y = (.ok N.notImpl, s) ↔ Gives (F.compare N p w c) s y
  /-- A dict, of no subclass, is shown to its own kind, to an OrderedDict and to a proxy only; any other object gets a copy of it. -/
  equal : c = .eq ∨ c = .ne → ∀ y,
    ((N.exactDict (N.mapping p) = true ∧ N.exactAnyDict w = false ∧ N.isProxy w = false ∧ N.exactODict w = false → Ask (N.dictCopy (N.mapping p) s) y fun m s => Out (N.richCompare m w c s) y id) ∧
     (N.exactDict (N.mapping p) = false ∨ N.exactAnyDict w = true ∨ N.isProxy w = true ∨ N.exactODict w = true → Out (N.richCompare (N.mapping p) w c s) y id)) ↔ Gives (F.compare N p w c) s y
  check : ∀ y, Checked N k s y (y = (.ok (), s)) ↔ Gives (F.check N k) s y
  new : ∀ y, Checked N k s y (y = (.ok (N.newProxy k s).1, (N.newProxy k s).2)) ↔ Gives (F.new N t k) s y
  dictProxyNew : ∀ y, Checked N k s y (y = (.ok (N.newProxy k s).1, (N.newProxy k s).2)) ↔ Gives (F.dictProxyNew N k) s y
def PxLaw (F : PxFns) : Prop := ∀ (O E S : Type) (N : PxEnv O E S) s p k d w t c, PxAt F N s p k d w t c

theorem seen_iff {N : PxEnv O E S} {x u : O} : Seen N x u ↔ u = if N.isProxy x = true then N.mapping x else x := by
  unfold Seen; cases h : N.isProxy x <;> simp
theorem mapping_iff {N : PxEnv O E S} {m : O} : ¬Mapping N m ↔ (¬N.isMapping m = true ∨ N.isList m = true ∨ N.isTuple m = true) := by
  unfold Mapping; cases N.isMapping m <;> cases N.isList m <;> cases N.isTuple m <;> simp
theorem checked_iff {N : PxEnv O E S} {m : O} {k : L E S β} {K : Prop} {s y} (h : K ↔ Gives k s y) : Checked N m s y K ↔ Gives (pxCheck_ N m >>= fun _ => k) s y := by
  unfold Checked pxCheck_; rw [ite_bind]
  by_cases g : Mapping N m
  · rw [ite_eq_right (fun q => mapping_iff.2 q g), pure_bind_iff]; exact ⟨fun l => h.1 (l.2 g), fun l => ⟨fun q => absurd g q, fun _ => h.2 l⟩⟩
  · rw [ite_eq_left (mapping_iff.1 g)]
    refine Iff.trans ⟨fun l => l.1 g, fun l => ⟨fun _ => l, fun q => absurd q g⟩⟩ ?_
    exact fail_bind
theorem check_iff {N : PxEnv O E S} {m : O} {s y} : Checked N m s y (y = (.ok (), s)) ↔ Gives (pxCheck_ N m) s y := by
  unfold Checked pxCheck_
  by_cases g : Mapping N m
  · rw [ite_eq_right (fun q => mapping_iff.2 q g)]; exact Iff.trans ⟨fun l => l.2 g, fun l => ⟨fun q => absurd g q, fun _ => l⟩⟩ gives_pure
  · rw [ite_eq_left (mapping_iff.1 g)]; exact Iff.trans ⟨fun l => l.1 g, fun l => ⟨fun _ => l, fun q => absurd q g⟩⟩ gives_fail
theorem getText0 : argText "get" 0 1 2 = "get expected at least 1 argument, got 0" := by decide
theorem getTextN {n : Nat} (h : 2 < n) : argText "get" n 1 2 = s!"get expected at most 2 arguments, got {n}" := by
  have e : "get expected at most 2 arguments, got " = "get" ++ " expected at most 2 arguments, got " := by decide
  rw [text12' h]; simp only [toStr, e, String.append_assoc]
theorem get_ok {N : PxEnv O E S} {p k : O} {l : List O} {s y} (h : l.length < 2) : Out (N.method (N.mapping p) "get" [k, l.head?.getD N.none] s) y id ↔ Gives (pxGet_ N p (k :: l)) s y := by
  unfold pxGet_; rw [check_ok (by simp; omega)]; exact out_one
def PxLaws : Prop := PxLaw pxFns
theorem pxLaws : PxLaws := fun O E S N s p k d w t c =>
  { len := fun _ => out_one
    getitem := fun _ => out_one
    or := fun y => by
      refine Iff.trans ⟨fun h => h _ _ (seen_iff.2 rfl) (seen_iff.2 rfl), fun h u v hu hv => ?_⟩ out_one
      rw [seen_iff.1 hu, seen_iff.1 hv]; exact h
    ior := fun _ => gives_fail
    contains := fun _ => if_iff out_one out_one
    get1 := fun _ => get_ok (l := []) (by simp)
    get2 := fun _ => get_ok (l := [d]) (by simp)
    get0 := fun y => by rw [← getText0]; exact check_bad (.inl (by decide))
    getN := fun l h y => by rw [← getTextN h]; exact check_bad (.inr h)
    keys := fun _ => out_one
    values := fun _ => out_one
    items := fun _ => out_one
    copy := fun _ => out_one
    reversed := fun _ => out_one
    iter := fun _ => out_one
    hash := fun _ => out_one
    str := fun _ => out_one
    repr := fun _ => out_bind
    order := fun h1 h2 y => by show _ ↔ Gives (pxCompare_ N p w c) s y; unfold pxCompare_; rw [ite_eq_right (by simp [h1, h2])]; exact gives_pure
    equal := fun h y => by
      show _ ↔ Gives (pxCompare_ N p w c) s y
      unfold pxCompare_; rw [ite_eq_left h]
      refine Iff.trans ?_ (if_iff (ask_iff fun _ _ => out_one) out_one)
      cases N.exactDict (N.mapping p) <;> cases N.exactAnyDict w <;> cases N.isProxy w <;> cases N.exactODict w <;> simp
    check := fun _ => check_iff
    new := fun _ => checked_iff make_last
    dictProxyNew := fun _ => checked_iff make_last }
end PyLean.CoreLibs.Dsc

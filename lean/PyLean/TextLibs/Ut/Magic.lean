import PyLean.TextLibs.Ut.DictPatch

/-! Lib/unittest/mock.py, CPython 3.15.2: the functions behind the magic methods (:2067-2072, 2120-2180), MagicMixin.__init__ and the methods of the magic mocks (:2185-2277), PropertyMock (:3070-3076) and _AsyncIterator (:3197-3212), with their laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### _get_method, _get_eq, _get_ne, _get_iter, _get_async_iter -/
/-- The function `method`, which holds func and has the name name -/
def getMethod (name func : V) : M V := match name with | .str t => return V.list [cls "_get_method.<locals>.method", func, .str t] | _ => raise (typeX (cs "__name__ must be set to a string object"))
def GetMethodAt (name func : V) (s : S) (y : R V) : Prop := (∀ t, name = .str t → y = (.ok (.cons (.meth (cs "_get_method.<locals>.method")) (.cons func (.cons name .nil))), s)) ∧ ((∀ t, name ≠ .str t) → y = (.error (builtinX "TypeError" [] (cs "__name__ must be set to a string object")), s))
theorem getMethod_iff {n f w s y} : GetMethodAt n f s y ↔ y = getMethod n f w s := by
  unfold GetMethodAt getMethod; split
  · next t => exact ⟨fun l => l.1 t rfl, fun l => ⟨fun _ _ => l, fun q => absurd rfl (q t)⟩⟩
  · next q => exact ⟨fun l => l.2 fun t p => q t p, fun l => ⟨fun t p => absurd p (q t), fun _ => l⟩⟩
/-- A call of it: `func(self, *args, **kw)` -/
def theMethod (func self : V) (args : List V) (kw : Names) : M V := callV func (self :: args) kw
/-- `_get_<n>(self)`: a function that holds self -/
def getSide (n m : String) (self : V) : M V := return V.list [cls (n ++ ".<locals>." ++ m), self]
def niV : V := cls "NotImplemented"
def eqInner (self other : V) : M V := do
  let r ← readP (← readP self "__eq__") "_mock_return_value"
  if r ≠ defaultV then return r else if self = other then return .bool true else return niV
def EqInnerAt (self other : V) (w : World) (s : S) (y : R V) : Prop := ReadP self "__eq__" w s y fun f s => ReadP f "_mock_return_value" w s y fun r s =>
  (r ≠ .meth (cs "DEFAULT") → y = (.ok r, s)) ∧ (¬r ≠ .meth (cs "DEFAULT") → (self = other → y = (.ok (.bool true), s)) ∧ (¬self = other → y = (.ok (.meth (cs "NotImplemented")), s)))
theorem eqInner_iff {o a w s y} : EqInnerAt o a w s y ↔ y = eqInner o a w s := by unfold EqInnerAt eqInner; simp only [bind_run, ite_run]; exact readP_iff fun _ _ => readP_iff fun _ _ => if_iff Iff.rfl (if_iff Iff.rfl Iff.rfl)
def neInner (self other : V) : M V := do
  let r ← readP (← readP self "__ne__") "_mock_return_value"
  if r ≠ defaultV then return defaultV else if self = other then return .bool false else return niV
def NeInnerAt (self other : V) (w : World) (s : S) (y : R V) : Prop := ReadP self "__ne__" w s y fun f s => ReadP f "_mock_return_value" w s y fun r s =>
  (r ≠ .meth (cs "DEFAULT") → y = (.ok (.meth (cs "DEFAULT")), s)) ∧ (¬r ≠ .meth (cs "DEFAULT") → (self = other → y = (.ok (.bool false), s)) ∧ (¬self = other → y = (.ok (.meth (cs "NotImplemented")), s)))
theorem neInner_iff {o a w s y} : NeInnerAt o a w s y ↔ y = neInner o a w s := by unfold NeInnerAt neInner; simp only [bind_run, ite_run]; exact readP_iff fun _ _ => readP_iff fun _ _ => if_iff Iff.rfl (if_iff Iff.rfl Iff.rfl)
def iterInner (self : V) : M V := do
  let r ← readP (← readP self "__iter__") "_mock_return_value"
  if r = defaultV then call "iter" [listV []] else call "iter" [r]
def IterInnerAt (self : V) (w : World) (s : S) (y : R V) : Prop := ReadP self "__iter__" w s y fun f s => ReadP f "_mock_return_value" w s y fun r s => (r = .meth (cs "DEFAULT") → y = w.ask "iter" [listV []] s) ∧ (¬r = .meth (cs "DEFAULT") → y = w.ask "iter" [r] s)
theorem iterInner_iff {o w s y} : IterInnerAt o w s y ↔ y = iterInner o w s := by unfold IterInnerAt iterInner; simp only [bind_run, ite_run]; exact readP_iff fun _ _ => readP_iff fun _ _ => if_iff Iff.rfl Iff.rfl
def aiterInner (self : V) : M V := do
  let r ← readP (← readP self "__aiter__") "_mock_return_value"
  if r = defaultV then do call "_AsyncIterator" [← call "iter" [listV []]] else do call "_AsyncIterator" [← call "iter" [r]]
def AiterInnerAt (self : V) (w : World) (s : S) (y : R V) : Prop := ReadP self "__aiter__" w s y fun f s => ReadP f "_mock_return_value" w s y fun r s =>
  (r = .meth (cs "DEFAULT") → On (w.ask "iter" [listV []] s) y fun i s => y = w.ask "_AsyncIterator" [i] s) ∧ (¬r = .meth (cs "DEFAULT") → On (w.ask "iter" [r] s) y fun i s => y = w.ask "_AsyncIterator" [i] s)
theorem aiterInner_iff {o w s y} : AiterInnerAt o w s y ↔ y = aiterInner o w s := by unfold AiterInnerAt aiterInner; simp only [bind_run, ite_run]; exact readP_iff fun _ _ => readP_iff fun _ _ => if_iff (on_iff fun _ _ => Iff.rfl) (on_iff fun _ _ => Iff.rfl)

/-! ### _set_return_value (:2085-2117, 2166-2180) -/
/-- _return_values; the float 1.0 and the complex 1j are known by their texts. -/
def fixedValue (t : T) : Option V :=
  if t = cs "__lt__" ∨ t = cs "__gt__" ∨ t = cs "__le__" ∨ t = cs "__ge__" then some niV
  else if t = cs "__int__" ∨ t = cs "__index__" then some (.int 1)
  else if t = cs "__contains__" ∨ t = cs "__exit__" ∨ t = cs "__aexit__" then some (.bool false)
  else if t = cs "__len__" then some (.int 0) else if t = cs "__complex__" then some (cls "1j") else if t = cs "__float__" then some (cls "1.0") else if t = cs "__bool__" then some (.bool true) else none
/-- f"{type(self).__name__}/{self._extract_mock_name()}/{id(self)}" -/
def fspathText (m : V) : M V := do
  let a ← shown (← readP (← call "type" [m]) "__name__"); let b ← shown (← meth m "_extract_mock_name"); let c ← shown (← call "id" [m])
  return .str (a ++ (cs "/" ++ (b ++ (cs "/" ++ c))))
def FspathText (m : V) (w : World) (s : S) (y : R V) (K : V → S → Prop) : Prop := On (w.ask "type" [m] s) y fun t s => ReadP t "__name__" w s y fun a s => Shown a w s y fun a s => Meth m "_extract_mock_name" [] w s y fun b s => Shown b w s y fun b s =>
  On (w.ask "id" [m] s) y fun c s => Shown c w s y fun c s => K (.str (a ++ (cs "/" ++ (b ++ (cs "/" ++ c))))) s
theorem fspathText_iff {m w s y K} {k : V → S → R V} (h : ∀ v s, K v s ↔ y = k v s) : FspathText m w s y K ↔ y = Then (fspathText m w s) k := by
  unfold FspathText fspathText; simp only [bind_run, then_then, pure_run, then_ok]
  exact on_iff fun _ _ => readP_iff fun _ _ => shown_iff fun _ _ => meth_iff fun _ _ => shown_iff fun _ _ => on_iff fun _ _ => shown_iff fun _ _ => h _ _
def setMagic (mock method : V) (t : T) : M V :=
  let put (n : String) (v : V) : M V := do let _ ← setV method n v; return .none
  match fixedValue t with
  | some v => put "return_value" v
  | none =>
    if t = cs "__hash__" then do let v ← call "object.__hash__" [mock]; put "return_value" v
    else if t = cs "__str__" then do let v ← call "object.__str__" [mock]; put "return_value" v
    else if t = cs "__sizeof__" then do let v ← call "object.__sizeof__" [mock]; put "return_value" v
    else if t = cs "__fspath__" then do let v ← fspathText mock; put "return_value" v
    else if t = cs "__eq__" then put "side_effect" (V.list [cls "_get_eq.<locals>.__eq__", mock])
    else if t = cs "__ne__" then put "side_effect" (V.list [cls "_get_ne.<locals>.__ne__", mock])
    else if t = cs "__iter__" then put "side_effect" (V.list [cls "_get_iter.<locals>.__iter__", mock])
    else if t = cs "__aiter__" then put "side_effect" (V.list [cls "_get_async_iter.<locals>.__aiter__", mock])
    else return .none
def setMagics (mock method name : V) : M V := match badKey name with
  | some t => raise (keyX t)
  | none => match name with | .str t => setMagic mock method t | _ => return .none
/-- One line for each name of the four tables -/
def SetMagicAt (mock method : V) (t : T) (w : World) (s : S) (y : R V) : Prop :=
  let put := fun (n : String) (v : V) s => Put method n v w s y fun s => y = (.ok .none, s)
  let fixed := fun (n : String) (v : V) => t = cs n → put "return_value" v s
  let made := fun (n f : String) => t = cs n → On (w.ask f [mock] s) y fun v s => put "return_value" v s
  let side := fun (n f : String) => t = cs n → put "side_effect" (.cons (.meth (cs f)) (.cons mock .nil)) s
  (fixed "__lt__" (.meth (cs "NotImplemented")) ∧ fixed "__gt__" (.meth (cs "NotImplemented")) ∧ fixed "__le__" (.meth (cs "NotImplemented")) ∧ fixed "__ge__" (.meth (cs "NotImplemented")) ∧
    fixed "__int__" (.int 1) ∧ fixed "__contains__" (.bool false) ∧ fixed "__len__" (.int 0) ∧ fixed "__exit__" (.bool false) ∧ fixed "__complex__" (.meth (cs "1j")) ∧ fixed "__float__" (.meth (cs "1.0")) ∧ fixed "__bool__" (.bool true) ∧
    fixed "__index__" (.int 1) ∧ fixed "__aexit__" (.bool false)) ∧
  (made "__hash__" "object.__hash__" ∧ made "__str__" "object.__str__" ∧ made "__sizeof__" "object.__sizeof__" ∧ (t = cs "__fspath__" → FspathText mock w s y fun v s => put "return_value" v s)) ∧
  (side "__eq__" "_get_eq.<locals>.__eq__" ∧ side "__ne__" "_get_ne.<locals>.__ne__" ∧ side "__iter__" "_get_iter.<locals>.__iter__" ∧ side "__aiter__" "_get_async_iter.<locals>.__aiter__") ∧
  (t ∉ ["__lt__", "__gt__", "__le__", "__ge__", "__int__", "__contains__", "__len__", "__exit__", "__complex__", "__float__", "__bool__", "__index__", "__aexit__", "__hash__", "__str__", "__sizeof__", "__fspath__", "__eq__", "__ne__", "__iter__", "__aiter__"].map cs → y = (.ok .none, s))
def SetMagicsAt (mock method name : V) (w : World) (s : S) (y : R V) : Prop := (∀ t, badKey name = some t → y = (.error (builtinX "TypeError" [] (cs "cannot use '" ++ (t ++ (cs "' as a dict key (unhashable type: '" ++ (t ++ cs "')"))))), s)) ∧ (badKey name = none → (∀ t, name = .str t → SetMagicAt mock method t w s y) ∧ ((∀ t, name ≠ .str t) → y = (.ok .none, s)))

theorem cs_eq (a b : String) : (cs a = cs b) = (a = b) := by
  apply propext; constructor
  · intro h; unfold cs at h
    exact String.toList_inj.1 ((List.map_inj_right fun _ _ q => Char.toNat_inj.1 q).1 h)
  · rintro rfl; rfl
theorem setMagic_iff {m f t w s y} : SetMagicAt m f t w s y ↔ y = setMagic m f t w s := by
  by_cases h : t ∈ ["__lt__", "__gt__", "__le__", "__ge__", "__int__", "__contains__", "__len__", "__exit__", "__complex__", "__float__", "__bool__", "__index__", "__aexit__", "__hash__", "__str__", "__sizeof__", "__fspath__", "__eq__", "__ne__", "__iter__", "__aiter__"].map cs
  · obtain ⟨n, hn, rfl⟩ := List.mem_map.1 h
    have n' : ¬cs n ∉ ["__lt__", "__gt__", "__le__", "__ge__", "__int__", "__contains__", "__len__", "__exit__", "__complex__", "__float__", "__bool__", "__index__", "__aexit__", "__hash__", "__str__", "__sizeof__", "__fspath__", "__eq__", "__ne__", "__iter__", "__aiter__"].map cs := fun q => q h
    unfold SetMagicAt setMagic fixedValue
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    simp only [n', cs_eq]
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [String.reduceEq, or_true, true_or, or_false, false_or, or_self, if_true, if_false, false_implies, true_implies, forall_const, and_true, true_and, bind_run, pure_run, ask_run]
    iterate 13 exact putNone
    iterate 3 exact on_iff fun _ _ => putNone
    · exact fspathText_iff fun _ _ => putNone
    iterate 4 exact putNone
  · have a : ∀ n ∈ ["__lt__", "__gt__", "__le__", "__ge__", "__int__", "__contains__", "__len__", "__exit__", "__complex__", "__float__", "__bool__", "__index__", "__aexit__", "__hash__", "__str__", "__sizeof__", "__fspath__", "__eq__", "__ne__", "__iter__", "__aiter__"], (t = cs n) = False := fun n q => eq_false fun e => h (e ▸ List.mem_map_of_mem q)
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at a
    unfold SetMagicAt setMagic fixedValue
    simp only [a, h, not_false_eq_true, or_self, if_false, false_implies, true_implies, forall_const, and_true, true_and, and_self, pure_run]
theorem setMagics_iff {m f n w s y} : SetMagicsAt m f n w s y ↔ y = setMagics m f n w s := by
  unfold SetMagicsAt setMagics; cases badKey n with
  | some t => exact ⟨fun l => l.1 t rfl, fun l => ⟨fun _ q => (by cases q; exact l), fun q => by cases q⟩⟩
  | none =>
    refine Iff.trans ⟨fun l => l.2 rfl, fun l => ⟨fun _ q => (by cases q), fun _ => l⟩⟩ ?_
    dsimp only; split
    · next t => exact Iff.trans ⟨fun l => l.1 t rfl, fun l => ⟨fun _ q => (by cases q; exact l), fun q => absurd rfl (q t)⟩⟩ setMagic_iff
    · next q => exact ⟨fun l => l.2 fun t p => q t p, fun l => ⟨fun t p => absurd p (q t), fun _ => l⟩⟩

/-! ### MagicMixin.__init__, mock_add_spec, reset_mock (:2185-2188, 2215-2259) -/
def mxInit (o : V) (args : List V) (kw : Names) : M V := do
  let _ ← meth o "_mock_set_magics"; let p ← call "_safe_super" [cls "MagicMixin", o]; let _ ← methK p "__init__" args kw; let _ ← meth o "_mock_set_magics"; return .none
def MxInitAt (o : V) (args : List V) (kw : Names) (w : World) (s : S) (y : R V) : Prop := Meth o "_mock_set_magics" [] w s y fun _ s => On (w.ask "_safe_super" [.meth (cs "MagicMixin"), o] s) y fun p s => MethK p "__init__" args kw w s y fun _ s =>
  Meth o "_mock_set_magics" [] w s y fun _ s => y = (.ok .none, s)
theorem mxInit_iff {o a k w s y} : MxInitAt o a k w s y ↔ y = mxInit o a k w s := by unfold MxInitAt mxInit; simp only [bind_run]; exact meth_iff fun _ _ => on_iff fun _ _ => methK_iff fun _ _ => meth_iff fun _ _ => Iff.rfl
def mxSpec (o spec : V) (specSet : Option V) : M V := do let _ ← meth o "_mock_add_spec" [spec, dflt specSet (.bool false)]; let _ ← meth o "_mock_set_magics"; return .none
def MxSpecAt (o spec : V) (specSet : Option V) (w : World) (s : S) (y : R V) : Prop := ∀ v, Arg specSet (.bool false) v → Meth o "_mock_add_spec" [spec, v] w s y fun _ s => Meth o "_mock_set_magics" [] w s y fun _ s => y = (.ok .none, s)
theorem mxSpec_iff {o a b w s y} : MxSpecAt o a b w s y ↔ y = mxSpec o a b w s := by unfold MxSpecAt mxSpec; rw [one_iff fun _ => arg_iff]; simp only [bind_run]; exact meth_iff fun _ _ => meth_iff fun _ _ => Iff.rfl
def mxReset (o : V) (args : List V) (ret : Option V) (kw : Names) : M V := do
  let r := dflt ret (.bool false)
  let up (v : V) : M V := do let _ ← call "super().reset_mock" args ((cs "return_value", v) :: kw); return .none
  if (← truthM r) = true then do
    if (← truthM (← readP o "_mock_name")) = true then do if (← isA "_is_magic" [← readP o "_mock_name"]) = true then up (.bool false) else up r
    else up r
  else up r
def MxResetAt (o : V) (args : List V) (ret : Option V) (kw : Names) (w : World) (s : S) (y : R V) : Prop := ∀ r, Arg ret (.bool false) r →
  let up := fun v s => On (w.ask "super().reset_mock" args s ((cs "return_value", v) :: kw)) y fun _ s => y = (.ok .none, s)
  Truth r w s y fun b s => (b = true → ReadP o "_mock_name" w s y fun n s => Truth n w s y fun b s => (b = true → ReadP o "_mock_name" w s y fun n s => IsA "_is_magic" [n] w s y fun b s => (b = true → up (.bool false) s) ∧ (¬b = true → up r s)) ∧ (¬b = true → up r s)) ∧ (¬b = true → up r s)
theorem mxReset_iff {o a r k w s y} : MxResetAt o a r k w s y ↔ y = mxReset o a r k w s := by
  unfold MxResetAt mxReset; rw [one_iff fun _ => arg_iff]; simp only [bind_run, ite_run]
  have up : ∀ v s, (On (w.ask "super().reset_mock" a s ((cs "return_value", v) :: k)) y fun _ s => y = (.ok .none, s)) ↔ y = Then (w.ask "super().reset_mock" a s ((cs "return_value", v) :: k)) fun _ s => (.ok .none, s) := fun _ _ => on_iff fun _ _ => Iff.rfl
  exact truth_iff fun _ _ => if_iff (readP_iff fun _ _ => truth_iff fun _ _ => if_iff (readP_iff fun _ _ => isA_iff fun _ _ => if_iff (up _ _) (up _ _)) (up _ _)) (up _ _)

/-! ### MagicProxy (:2263-2277) -/
def pxInit (o name parent : V) : M V := do let _ ← setV o "name" name; let _ ← setV o "parent" parent; return .none
def PxInitAt (o name parent : V) (w : World) (s : S) (y : R V) : Prop := Put o "name" name w s y fun s => Put o "parent" parent w s y fun s => y = (.ok .none, s)
theorem pxInit_iff {o n p w s y} : PxInitAt o n p w s y ↔ y = pxInit o n p w s := by
  unfold PxInitAt pxInit; rw [bind_run]; refine put_iff fun _ _ => ?_
  exact putNone
def pxMake (o : V) : M V := do
  let e ← readP o "name"; let p ← readP o "parent"
  let m ← methK p "_get_child_mock" [] [(cs "name", e), (cs "_new_name", e), (cs "_new_parent", p)]
  let _ ← call "setattr" [p, e, m]; let _ ← call "_set_return_value" [p, m, e]
  return m
def PxMakeAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "name" w s y fun e s => ReadP o "parent" w s y fun p s => MethK p "_get_child_mock" [] [(cs "name", e), (cs "_new_name", e), (cs "_new_parent", p)] w s y fun m s =>
  On (w.ask "setattr" [p, e, m] s) y fun _ s => On (w.ask "_set_return_value" [p, m, e] s) y fun _ s => y = (.ok m, s)
theorem pxMake_iff {o w s y} : PxMakeAt o w s y ↔ y = pxMake o w s := by unfold PxMakeAt pxMake; simp only [bind_run]; exact readP_iff fun _ _ => readP_iff fun _ _ => methK_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => Iff.rfl
/-- obj and _type are not used. -/
def pxGet (o _obj : V) (_type : Option V) : M V := meth o "create_mock"
def PxGetAt (o _obj : V) (_type : Option V) (w : World) (s : S) (y : R V) : Prop := Meth o "create_mock" [] w s y fun v s => y = (.ok v, s)
theorem pxGet_iff {o b t w s y} : PxGetAt o b t w s y ↔ y = pxGet o b t w s := meth_last

/-! ### PropertyMock (:3070-3076), _AsyncIterator (:3201-3212) -/
/-- self is not used. -/
def prChild (_o : V) (kw : Names) : M V := call "MagicMock" [] kw
def PrChildAt (_o : V) (kw : Names) (w : World) (s : S) (y : R V) : Prop := y = w.ask "MagicMock" [] s kw
def prGet (o _obj : V) (_type : Option V) : M V := callV o
def PrGetAt (o _obj : V) (_type : Option V) (w : World) (s : S) (y : R V) : Prop := Called o [] [] w s y fun v s => y = (.ok v, s)
theorem prGet_iff {o b t w s y} : PrGetAt o b t w s y ↔ y = prGet o b t w s := called_end
def prSet (o _obj v : V) : M V := do let _ ← callV o [v]; return .none
def PrSetAt (o _obj v : V) (w : World) (s : S) (y : R V) : Prop := Called o [v] [] w s y fun _ s => y = (.ok .none, s)
theorem prSet_iff {o b v w s y} : PrSetAt o b v w s y ↔ y = prSet o b v w s := by unfold PrSetAt prSet; rw [bind_run]; exact called_iff fun _ _ => Iff.rfl
/-- CO_ITERABLE_COROUTINE is 256. -/
def aiInit (o iterator : V) : M V := do
  let _ ← setV o "iterator" iterator
  let c ← call "NonCallableMock" [] [(cs "spec_set", cls "CodeType")]
  let _ ← setV c "co_flags" (.int 256)
  let d ← readP o "__dict__"; let _ ← call "[]=" [d, st "__code__", c]
  return .none
def AiInitAt (o iterator : V) (w : World) (s : S) (y : R V) : Prop := Put o "iterator" iterator w s y fun s => On (w.ask "NonCallableMock" [] s [(cs "spec_set", .meth (cs "CodeType"))]) y fun c s => Put c "co_flags" (.int 256) w s y fun s =>
  ReadP o "__dict__" w s y fun d s => On (w.ask "[]=" [d, .str (cs "__code__"), c] s) y fun _ s => y = (.ok .none, s)
theorem aiInit_iff {o i w s y} : AiInitAt o i w s y ↔ y = aiInit o i w s := by
  unfold AiInitAt aiInit; simp only [bind_run]
  refine put_iff fun _ _ => on_iff fun _ _ => ?_
  refine put_iff fun _ _ => readP_iff fun _ _ => ?_
  exact on_iff fun _ _ => Iff.rfl
/-- `next(self.iterator)`: a StopIteration of the attribute counts also. -/
def aiNext (o : V) : M V := tryX (do let i ← readP o "iterator"; call "next" [i]) ["StopIteration"] fun _ => raise (builtinX "StopAsyncIteration" [])
def AiNextAt (o : V) (w : World) (s : S) (y : R V) : Prop :=
  let stop := fun s => y = (.error (builtinX "StopAsyncIteration" []), s)
  (plain o = true → y = (.error (noAttrOf o "iterator"), s)) ∧ (¬plain o = true → Or (w.ask "getattr" [o, .str (cs "iterator")] s) ["StopIteration"] y (fun _ s => stop s) fun i s => Or (w.ask "next" [i] s) ["StopIteration"] y (fun _ s => stop s) fun v s => y = (.ok v, s))
theorem aiNext_iff {o w s y} : AiNextAt o w s y ↔ y = aiNext o w s := by
  unfold AiNextAt aiNext; rw [try_run, bind_run, else_then]; unfold readP
  by_cases p : plain o = true
  · simp only [p, if_true, not_true_eq_false, false_implies, true_implies, and_true]; exact Iff.rfl
  · simp only [p, if_false, Bool.false_eq_true, not_false_eq_true, false_implies, true_implies, true_and]
    exact or_iff (fun _ _ => Iff.rfl) fun _ _ => or_iff (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
end PyLean.TextLibs.Pdb.Out.Dt.Ut

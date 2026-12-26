import PyLean.TypeObj.MethObjProps

/-!
Wrong functions that the specifications of `TypeObj/MethObjProps.lean` reject, at least three for each function, each refuted on a
concrete object. Several are the mirror run in a changed world: the body with one step left out or replaced.
-/

namespace PyLean.TypeObj.MethObj.Wrong

open PyLean PyLean.TypeObj PyLean.TypeObj.ObjProto PyLean.TypeObj.DescrObj PyLean.TypeObj.MethObj

abbrev W := MWorld (List Nat) Nat

def boom : Exn Nat := { cls := "ValueError", msg := "boom" }

/-- Objects 1 and 2 are the equal strings `"ab"` and `"a" + "b"`, two objects. 10 to 19 are built-in methods (13 of the type
`builtin_method`), 20 to 29 bound methods, 30 and 31 functions whose `==` is `True`, 32 one whose `==` is `False` and 33 one whose
`==` raises; 5 is a module. The state is the log of the calls. -/
def w0 : W where
  signals s := (s, none)
  stack _ := none
  typeOf _ v := match v with
    | .obj n => if n = 13 then .obj 101 else if n / 10 = 1 then .obj 100 else if n / 10 = 2 then .obj 102
      else if n = 32 then .obj 104 else if n = 33 then .obj 105 else .obj 103
    | v => v
  tpName _ _ := "T"
  typeT _ _ := "m.T"
  addr v := match v with | .obj n => 16 * n | _ => 0
  isStr _ := false
  isStrExact _ := false
  isSubtype _ a b := a = b || (a = .obj 101 && b = .obj 100)
  tpRepr _ _ := none
  tpStr _ _ := none
  tpRichcompare _ v := match v with
    | .obj 103 => some fun s _ _ _ => (1 :: s, .ok (.bool true))
    | .obj 104 => some fun s _ _ _ => (2 :: s, .ok (.bool false))
    | .obj 105 => some fun s _ _ _ => (3 :: s, .error boom)
    | _ => none
  nbBool _ _ := none
  mpLength _ _ := none
  sqLength _ _ := none
  file := "object.c"
  strText _ := "n"
  strRepr t := "'" ++ t ++ "'"
  isType _ _ := false
  wrapperT := .obj 140
  propertyT := .obj 120
  descr _ := default
  wrapper _ := default
  prop _ _ := {}
  setPropName s _ _ := s
  call s _ _ := (s, .error boom)
  optName s _ := (s, .error boom)
  lookupGetattr s := (4 :: s, .ok (some (.obj 70)))
  qualName _ _ := .ok (.str "Q")
  oom _ := none
  pyClass _ _ := .obj 101
  pyHash s v := match v with | .obj 33 => (5 :: s, .error boom) | _ => (5 :: s, .ok 7)
  cfunctionT := .obj 100
  methodT := .obj 102
  cfun v := match v with
    | .obj 10 => { ml := ⟨"upper", 4, 7⟩, self := some (.obj 1) }
    | .obj 11 => { ml := ⟨"upper", 4, 7⟩, self := some (.obj 2) }
    | .obj 12 => { ml := ⟨"lower", 4, 8⟩, self := some (.obj 1) }
    | .obj 13 => { ml := ⟨"__copy__", 0x282, 7⟩, self := some (.obj 1), module := some (.obj 5), cls := some (.obj 6) }
    | .obj 14 => { ml := ⟨"len", 8, 9⟩, self := some (.obj 5), cls := some (.obj 6) }
    | _ => { ml := ⟨"f", 8, 9⟩, self := none }
  meth v := match v with
    | .obj 20 => ⟨.obj 30, .obj 1⟩
    | .obj 21 => ⟨.obj 31, .obj 1⟩
    | .obj 22 => ⟨.obj 30, .obj 2⟩
    | .obj 23 => ⟨.obj 32, .obj 1⟩
    | _ => ⟨.obj 33, .obj 1⟩
  isModule _ v := v = .obj 5

section
variable {σ α : Type}

/-! ## The two comparisons -/

/-- `m_self` compared as values: all objects of this kind are equal. -/
def cmpByValue [DecidableEq α] (w : MWorld σ α) (s : σ) (a b : Ref α) (op : CmpOp) : Res σ α (Ref α) :=
  methRichcompare { w with cfun := fun v => { w.cfun v with self := none } } s a b op
/-- The names compared, not the C functions. -/
def cmpNames [DecidableEq α] (w : MWorld σ α) (s : σ) (a b : Ref α) (op : CmpOp) : Res σ α (Ref α) :=
  methRichcompare { w with cfun := fun v => let m := w.cfun v; { m with ml := { m.ml with fn := m.ml.name.length } } } s a b op
/-- `False` where `NotImplemented` is right. -/
def cmpFalse [DecidableEq α] (F : MWorld σ α → σ → Ref α → Ref α → CmpOp → Res σ α (Ref α)) (w : MWorld σ α) (s : σ) (a b : Ref α)
    (op : CmpOp) : Res σ α (Ref α) :=
  match F w s a b op with
  | (s, .ok .notImpl) => (s, .ok (.bool false))
  | r => r
/-- Only `builtin_function_or_method` itself. -/
def cmpExact [DecidableEq α] (w : MWorld σ α) (s : σ) (a b : Ref α) (op : CmpOp) : Res σ α (Ref α) :=
  methRichcompare { w with isSubtype := fun _ _ _ => false } s a b op
/-- `!=` like `==`. -/
def cmpNeEq [DecidableEq α] (F : MWorld σ α → σ → Ref α → Ref α → CmpOp → Res σ α (Ref α)) (w : MWorld σ α) (s : σ) (a b : Ref α)
    (op : CmpOp) : Res σ α (Ref α) := F w s a b (if op = .ne then .eq else op)
/-- The functions compared by identity, no `__eq__`. -/
def cmpFuncIs [DecidableEq α] (w : MWorld σ α) (s : σ) (a b : Ref α) (op : CmpOp) : Res σ α (Ref α) :=
  methodRichcompareC { w with tpRichcompare := fun _ _ => none } s a b op
/-- The selves alone compared, after the functions were asked. -/
def cmpSelfOnly [DecidableEq α] (w : MWorld σ α) (s : σ) (a b : Ref α) (op : CmpOp) : Res σ α (Ref α) :=
  match methodRichcompareC w s a b op with
  | (s, .ok (.bool _)) => (s, .ok (.bool (decide ((w.meth a).self = (w.meth b).self) == decide (op = .eq))))
  | r => r
/-- The functions alone compared. -/
def cmpFuncOnly [DecidableEq α] (w : MWorld σ α) (s : σ) (a b : Ref α) (op : CmpOp) : Res σ α (Ref α) :=
  methodRichcompareC { w with meth := fun v => { w.meth v with self := .none } } s a b op
/-- An exception of `__eq__` is a `False`. -/
def cmpSwallow [DecidableEq α] (w : MWorld σ α) (s : σ) (a b : Ref α) (op : CmpOp) : Res σ α (Ref α) :=
  match methodRichcompareC w s a b op with
  | (s, .error _) => (s, .ok (.bool false))
  | r => r

/-! ## The two hashes -/

def hashConst (_ : MWorld σ α) (s : σ) (_ : Ref α) : Res σ α Int := (s, .ok 0)
/-- `__self__` left out. -/
def hashNoSelf (w : MWorld σ α) (s : σ) (a : Ref α) : Res σ α Int :=
  methHash { w with cfun := fun v => { w.cfun v with self := none } } s a
def hashNoSelf' (w : MWorld σ α) (s : σ) (a : Ref α) : Res σ α Int := methodHashC { w with addr := fun _ => 0 } s a
/-- The C function left out. -/
def hashNoFn (w : MWorld σ α) (s : σ) (a : Ref α) : Res σ α Int :=
  methHash { w with cfun := fun v => let m := w.cfun v; { m with ml := { m.ml with fn := 0 } } } s a
/-- -1 is returned as it is. -/
def hashMinusOne (w : MWorld σ α) (s : σ) (a : Ref α) : Res σ α Int :=
  (s, .ok (hashPointer (addrOf w (w.cfun a).self) ^^^ hashPointer (w.cfun a).ml.fn).toInt)
def hashMinusOne' (w : MWorld σ α) (s : σ) (a : Ref α) : Res σ α Int :=
  match w.pyHash s (w.meth a).func with
  | (s, .error x) => (s, .error x)
  | (s, .ok y) => (s, .ok (hashPointer (w.addr (w.meth a).self) ^^^ BitVec.ofInt 64 y).toInt)
/-- `hash(__self__)` is asked. -/
def hashSelfHash (w : MWorld σ α) (s : σ) (a : Ref α) : Res σ α Int :=
  match w.pyHash s (w.meth a).self with
  | (s, .error x) => (s, .error x)
  | (s, .ok _) => methodHashC w s a
/-- An unhashable function counts as 0. -/
def hashSwallow (w : MWorld σ α) (s : σ) (a : Ref α) : Res σ α Int :=
  methodHashC { w with pyHash := fun s v => match w.pyHash s v with | (s, .error _) => (s, .ok 0) | r => r } s a

/-! ## `meth_reduce`, `cfunction_enter_call` -/

/-- `(getattr, (module, name))` for a function of a module. -/
def reduceModule (w : MWorld σ α) (s : σ) (a : Ref α) : Res σ α (Reduced α) := methReduceC { w with isModule := fun _ _ => false } s a
/-- The name always. -/
def reduceName (w : MWorld σ α) (s : σ) (a : Ref α) : Res σ α (Reduced α) := (s, .ok (.name (w.cfun a).ml.name))
/-- A lookup that raises is a missing `getattr`. -/
def reduceMissing (w : MWorld σ α) (s : σ) (a : Ref α) : Res σ α (Reduced α) :=
  methReduceC { w with lookupGetattr := fun s => match w.lookupGetattr s with | (s, .error _) => (s, .ok none) | r => r } s a
/-- `getattr` is looked up first, for a function of a module too. -/
def reduceEarly (w : MWorld σ α) (s : σ) (a : Ref α) : Res σ α (Reduced α) :=
  match w.lookupGetattr s with
  | (s, r) => methReduceC { w with lookupGetattr := fun s => (s, r) } s a

/-- The stack is not looked at. -/
def enterAlways (w : MWorld σ α) (s : σ) (f : Ref α) : Res σ α Nat := (s, .ok (w.cfun f).ml.fn)
/-- The `where` text left out. -/
def enterNoText (w : MWorld σ α) (s : σ) (f : Ref α) : Res σ α Nat :=
  match w.stack s with
  | some kb => (s, .error (stackErr kb ""))
  | none => (s, .ok (w.cfun f).ml.fn)
def enterRefuses (_ : MWorld σ α) (s : σ) (_ : Ref α) : Res σ α Nat := (s, .error (stackErr 0 " while calling a Python object"))

/-! ## The two deallocators -/

/-- The objects are released before the callbacks run. -/
def deallocEarly (w : MWorld σ α) (drop : Ref α → σ → σ) (a : Ref α) (l : List (WRef σ α)) (s : σ) : σ × List (Exn α) :=
  ftClearWeakrefs l (methDealloc w drop a [] s).1
def deallocEarly' (w : MWorld σ α) (drop : Ref α → σ → σ) (a : Ref α) (l : List (WRef σ α)) (s : σ) : σ × List (Exn α) :=
  ftClearWeakrefs l (methodDealloc w drop a [] s).1
def upToRaise : List (WRef σ α) → σ → List (WRef σ α)
  | [], _ => []
  | .basic :: l, s => upToRaise l s
  | .cb f :: l, s => .cb f :: (match f false s with | (_, some _) => [] | (s, none) => upToRaise l s)
/-- The first callback that raises is the last one that runs. -/
def deallocStops (F : MWorld σ α → (Ref α → σ → σ) → Ref α → List (WRef σ α) → σ → σ × List (Exn α)) (w : MWorld σ α)
    (drop : Ref α → σ → σ) (a : Ref α) (l : List (WRef σ α)) (s : σ) : σ × List (Exn α) := F w drop a (upToRaise l s) s
/-- The callbacks see the object. -/
def deallocAlive (F : MWorld σ α → (Ref α → σ → σ) → Ref α → List (WRef σ α) → σ → σ × List (Exn α)) (w : MWorld σ α)
    (drop : Ref α → σ → σ) (a : Ref α) (l : List (WRef σ α)) (s : σ) : σ × List (Exn α) :=
  F w drop a (l.map fun r => match r with | .cb f => .cb fun _ => f true | r => r) s
/-- No callback runs: what the reason of the old exclusion claimed. -/
def deallocSilent (F : MWorld σ α → (Ref α → σ → σ) → Ref α → List (WRef σ α) → σ → σ × List (Exn α)) (w : MWorld σ α)
    (drop : Ref α → σ → σ) (a : Ref α) (_ : List (WRef σ α)) (s : σ) : σ × List (Exn α) := F w drop a [] s
/-- The class is released whatever the flags say. -/
def deallocClass (w : MWorld σ α) (drop : Ref α → σ → σ) (a : Ref α) (l : List (WRef σ α)) (s : σ) : σ × List (Exn α) :=
  methDealloc { w with cfun := fun v => let m := w.cfun v; { m with ml := { m.ml with flags := 0x200 } } } drop a l s
/-- `__self__` is released before `__func__`. -/
def deallocSwapped (w : MWorld σ α) (drop : Ref α → σ → σ) (a : Ref α) (l : List (WRef σ α)) (s : σ) : σ × List (Exn α) :=
  methodDealloc { w with meth := fun v => ⟨(w.meth v).self, (w.meth v).func⟩ } drop a l s

end

/-! ## Refutations -/

theorem not_cmpByValue : ¬ MethCompareSpec @cmpByValue := fun h => by
  have := methCompare_unique h w0 [] (.obj 10) (.obj 11) .eq; revert this; decide +kernel
theorem not_cmpNames : ¬ MethCompareSpec @cmpNames := fun h => by
  have := methCompare_unique h w0 [] (.obj 10) (.obj 12) .eq; revert this; decide +kernel
theorem not_cmpFalse : ¬ MethCompareSpec (fun _ _ => cmpFalse methRichcompare) := fun h => by
  have := methCompare_unique h w0 [] (.obj 10) (.obj 1) .eq; revert this; decide +kernel
theorem not_cmpFalse_ordering : ¬ MethCompareSpec (fun _ _ => cmpFalse methRichcompare) := fun h => by
  have := methCompare_unique h w0 [] (.obj 10) (.obj 10) .lt; revert this; decide +kernel
theorem not_cmpExact : ¬ MethCompareSpec @cmpExact := fun h => by
  have := methCompare_unique h w0 [] (.obj 10) (.obj 13) .eq; revert this; decide +kernel
theorem not_cmpNeEq : ¬ MethCompareSpec (fun _ _ => cmpNeEq methRichcompare) := fun h => by
  have := methCompare_unique h w0 [] (.obj 10) (.obj 10) .ne; revert this; decide +kernel

theorem not_cmpFuncIs : ¬ MethodCompareSpec @cmpFuncIs := fun h => by
  have := methodCompare_unique h w0 [] (.obj 20) (.obj 21) .eq; revert this; decide +kernel
/-- An `==` that compares only the selves, which the earlier entries let through. -/
theorem not_cmpSelfOnly : ¬ MethodCompareSpec @cmpSelfOnly := fun h => by
  have := methodCompare_unique h w0 [] (.obj 23) (.obj 20) .eq; revert this; decide +kernel
theorem not_cmpFuncOnly : ¬ MethodCompareSpec @cmpFuncOnly := fun h => by
  have := methodCompare_unique h w0 [] (.obj 20) (.obj 22) .eq; revert this; decide +kernel
theorem not_cmpSwallow : ¬ MethodCompareSpec @cmpSwallow := fun h => by
  have := methodCompare_unique h w0 [] (.obj 24) (.obj 20) .eq; revert this; decide +kernel
theorem not_cmpFalse' : ¬ MethodCompareSpec (fun _ _ => cmpFalse methodRichcompareC) := fun h => by
  have := methodCompare_unique h w0 [] (.obj 20) (.obj 1) .eq; revert this; decide +kernel

theorem not_hashConst : ¬ MethHashSpec @hashConst := fun h => by
  have := methHash_unique h w0 [] (.obj 10); revert this; decide +kernel
theorem not_hashNoSelf : ¬ MethHashSpec @hashNoSelf := fun h => by
  have := methHash_unique h w0 [] (.obj 10); revert this; decide +kernel
theorem not_hashNoFn : ¬ MethHashSpec @hashNoFn := fun h => by
  have := methHash_unique h w0 [] (.obj 10); revert this; decide +kernel
/-- With the C function at an address whose hash is the complement of that of `__self__`. -/
theorem not_hashMinusOne : ¬ MethHashSpec @hashMinusOne := fun h => by
  have := methHash_unique h { w0 with cfun := fun _ => { ml := ⟨"f", 8, 2 ^ 64 - 17⟩, self := some (.obj 1) } } [] (.obj 10)
  revert this; decide +kernel

theorem not_hashConst' : ¬ MethodHashSpec @hashConst := fun h => by
  have := methodHash_unique h w0 [] (.obj 20); revert this; decide +kernel
theorem not_hashNoSelf' : ¬ MethodHashSpec @hashNoSelf' := fun h => by
  have := methodHash_unique h w0 [] (.obj 20); revert this; decide +kernel
theorem not_hashSelfHash : ¬ MethodHashSpec @hashSelfHash := fun h => by
  have := methodHash_unique h w0 [] (.obj 20); revert this; decide +kernel
theorem not_hashSwallow : ¬ MethodHashSpec @hashSwallow := fun h => by
  have := methodHash_unique h w0 [] (.obj 24); revert this; decide +kernel
/-- `hash(__func__)` is the complement of the hash of the address, 1. -/
theorem not_hashMinusOne' : ¬ MethodHashSpec @hashMinusOne' := fun h => by
  have := methodHash_unique h { w0 with pyHash := fun s _ => (s, .ok (-2)) } [] (.obj 20); revert this; decide +kernel

theorem not_reduceModule : ¬ MethReduceSpec @reduceModule := fun h => by
  have := methReduce_unique h w0 [] (.obj 14); revert this; decide +kernel
theorem not_reduceName : ¬ MethReduceSpec @reduceName := fun h => by
  have := methReduce_unique h w0 [] (.obj 10); revert this; decide +kernel
theorem not_reduceMissing : ¬ MethReduceSpec @reduceMissing := fun h => by
  have := methReduce_unique h { w0 with lookupGetattr := fun s => (s, .error boom) } [] (.obj 10); revert this; decide +kernel
theorem not_reduceEarly : ¬ MethReduceSpec @reduceEarly := fun h => by
  have := methReduce_unique h w0 [] (.obj 14); revert this; decide +kernel

theorem not_enterAlways : ¬ EnterCallSpec @enterAlways := fun h => by
  have := enterCall_unique h { w0 with stack := fun _ => some 8000 } [] (.obj 10); revert this; decide +kernel
theorem not_enterNoText : ¬ EnterCallSpec @enterNoText := fun h => by
  have := enterCall_unique h { w0 with stack := fun _ => some 8000 } [] (.obj 10); revert this; decide +kernel
theorem not_enterRefuses : ¬ EnterCallSpec @enterRefuses := fun h => by
  have := enterCall_unique h w0 [] (.obj 10); revert this; decide +kernel

/-- Three references: a callback that raises, one without a callback, and a callback; a dead reference logs 97 or 98. -/
def refs : List (WRef (List Nat) Nat) :=
  [.cb fun alive s => ((if alive then 0 else 97) :: s, some boom), .basic, .cb fun alive s => ((if alive then 0 else 98) :: s, none)]
def drop (o : Ref Nat) (s : List Nat) : List Nat := match o with | .obj n => n :: s | _ => 0 :: s

theorem not_deallocEarly : ¬ DeallocSpec methReleased @deallocEarly := fun h => by
  have := (h _ _ w0 drop (.obj 13) refs []).trans (methDeallocAny_proven _ _ w0 drop (.obj 13) refs []).symm
  revert this; decide +kernel
theorem not_deallocStops : ¬ DeallocSpec methReleased (fun _ _ => deallocStops methDealloc) := fun h => by
  have := (h _ _ w0 drop (.obj 13) refs []).trans (methDeallocAny_proven _ _ w0 drop (.obj 13) refs []).symm
  revert this; decide +kernel
theorem not_deallocAlive : ¬ DeallocSpec methReleased (fun _ _ => deallocAlive methDealloc) := fun h => by
  have := (h _ _ w0 drop (.obj 13) refs []).trans (methDeallocAny_proven _ _ w0 drop (.obj 13) refs []).symm
  revert this; decide +kernel
theorem not_deallocSilent : ¬ DeallocSpec methReleased (fun _ _ => deallocSilent methDealloc) := fun h => by
  have := (h _ _ w0 drop (.obj 13) refs []).trans (methDeallocAny_proven _ _ w0 drop (.obj 13) refs []).symm
  revert this; decide +kernel
theorem not_deallocClass : ¬ DeallocSpec methReleased @deallocClass := fun h => by
  have := (h _ _ w0 drop (.obj 14) refs []).trans (methDeallocAny_proven _ _ w0 drop (.obj 14) refs []).symm
  revert this; decide +kernel

theorem not_deallocEarly' : ¬ DeallocSpec methodReleased @deallocEarly' := fun h => by
  have := (h _ _ w0 drop (.obj 20) refs []).trans (methodDeallocAny_proven _ _ w0 drop (.obj 20) refs []).symm
  revert this; decide +kernel
theorem not_deallocStops' : ¬ DeallocSpec methodReleased (fun _ _ => deallocStops methodDealloc) := fun h => by
  have := (h _ _ w0 drop (.obj 20) refs []).trans (methodDeallocAny_proven _ _ w0 drop (.obj 20) refs []).symm
  revert this; decide +kernel
theorem not_deallocSilent' : ¬ DeallocSpec methodReleased (fun _ _ => deallocSilent methodDealloc) := fun h => by
  have := (h _ _ w0 drop (.obj 20) refs []).trans (methodDeallocAny_proven _ _ w0 drop (.obj 20) refs []).symm
  revert this; decide +kernel
theorem not_deallocSwapped : ¬ DeallocSpec methodReleased @deallocSwapped := fun h => by
  have := (h _ _ w0 drop (.obj 20) refs []).trans (methodDeallocAny_proven _ _ w0 drop (.obj 20) refs []).symm
  revert this; decide +kernel

end PyLean.TypeObj.MethObj.Wrong

import PyLean.TextLibs.Mp.Give

/-! Lib/multiprocessing/managers.py: what is registered for pickling, Token, the messages, and the names of the methods -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Mp.Mgr

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Po
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sv
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Wb
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Bw (newList NewList newList_iff)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Sc (sysA SysA sysA_iff)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Sc (neV NeV neV_iff)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Mp

/-! ### reduce_array, rebuild_as_list (:49-55), Token (:63-82) -/
/-- The class of self in full, with its module, as `%T` writes it. For a Token of this module it is the one that is given here. -/
def fullName (s : S) : T := ((s.attrs (cs "type(self) in full")).bind textOf).getD (cs "multiprocessing.managers.Token")
/-- self.n for a slot: one that is not set is an AttributeError with the class in full (`member_get_object`, Python/structmember.c:12-22). -/
def slotA (n : String) : M V := fun _ s => match s.attrs (cs ("self." ++ n)) with | some v => (.ok v, s) | none => (.error (builtinX "AttributeError" [] (cs "'" ++ (fullName s ++ (cs "' object has no attribute '" ++ (cs n ++ cs "'"))))), s)
def SlotAt (n : String) (_ : World) (s : S) (y : R V) : Prop := OnSome (s.attrs (cs ("self." ++ n))) (fun v => y = (.ok v, s)) (y = (.error (builtinX "AttributeError" [] (cs "'" ++ (fullName s ++ (cs "' object has no attribute '" ++ (cs n ++ cs "'"))))), s))
theorem slot_iff {n w s y} : SlotAt n w s y ↔ y = slotA n w s := by
  unfold slotA SlotAt OnSome; cases s.attrs (cs ("self." ++ n)) <;> simp
/-- `array.array, (a.typecode, a.tobytes())`: a new pair, where array.array is not called -/
def reduceArray (a : V) : M (V) := do
  let t ← method ".typecode" a []
  let b ← method "tobytes" a []
  return (tup [cls "array.array", tup [t, b]])
def ReduceArrayAt (a : V) (w : World) (s : S) (y : R (V)) : Prop := Got (Method ".typecode" a [] [] w s) y fun t s =>
  Got (Method "tobytes" a [] [] w s) y fun b s =>
  y = (.ok (tup [cls "array.array", tup [t, b]]), s)
theorem reduceArray_iff {a : V} {w s y} : ReduceArrayAt a w s y ↔ y = reduceArray a w s := by
  unfold ReduceArrayAt reduceArray; mq

/-- `list, (list(obj),)`: a new pair with a new list of the members -/
def rebuildAsList (n : Nat) (obj : V) : M (V) := do
  let l ← listOfAll n obj
  return (tup [cls "list", tup [l]])
def RebuildAsListAt (n : Nat) (obj : V) (w : World) (s : S) (y : R (V)) : Prop := Got (ListOfAll n obj w s) y fun l s =>
  y = (.ok (tup [cls "list", tup [l]]), s)
theorem rebuildAsList_iff {n : Nat} {obj : V} {w s y} : RebuildAsListAt n obj w s y ↔ y = rebuildAsList n obj w s := by
  unfold RebuildAsListAt rebuildAsList; mq

theorem rebuildAsList_settled (a : V) : Settled fun n => rebuildAsList n a := settled fun n => by unfold rebuildAsList listOfAll; more
/-- The three, in their order -/
def tokInit (a : V) (b : V) (c : V) : M (V) := do
  let _ ← keep [("self.typeid", a)]
  let _ ← keep [("self.address", b)]
  let _ ← keep [("self.id", c)]
  return V.none
def TokInitAt (a : V) (b : V) (c : V) (w : World) (s : S) (y : R (V)) : Prop := Got (fun z0 : R V => z0 = (.ok .none, told [("self.typeid", a)] s)) y fun _ s =>
  Got (fun z0 : R V => z0 = (.ok .none, told [("self.address", b)] s)) y fun _ s =>
  Got (fun z0 : R V => z0 = (.ok .none, told [("self.id", c)] s)) y fun _ s =>
  y = (.ok V.none, s)
theorem tokInit_iff {a : V} {b : V} {c : V} {w s y} : TokInitAt a b c w s y ↔ y = tokInit a b c w s := by
  unfold TokInitAt tokInit; mq

/-- A new triple of the three -/
def tokGet : M (V) := do
  let a ← slotA "typeid"
  let b ← slotA "address"
  let c ← slotA "id"
  return (tup [a, b, c])
def TokGetAt (w : World) (s : S) (y : R (V)) : Prop := Got (SlotAt "typeid" w s) y fun a s =>
  Got (SlotAt "address" w s) y fun b s =>
  Got (SlotAt "id" w s) y fun c s =>
  y = (.ok (tup [a, b, c]), s)
theorem tokGet_iff {w s y} : TokGetAt w s y ↔ y = tokGet w s := by
  unfold TokGetAt tokGet; mq

/-- The state is taken apart into three before the first is kept. -/
def tokSet (state : V) : M (V) := do
  let q ← unpack3 state; let a := q.1; let b := q.2.1; let c := q.2.2
  let _ ← keep [("self.typeid", a)]
  let _ ← keep [("self.address", b)]
  let _ ← keep [("self.id", c)]
  return V.none
def TokSetAt (state : V) (w : World) (s : S) (y : R (V)) : Prop := Unpack3 state w s y fun a b c s =>
  Got (fun z0 : R V => z0 = (.ok .none, told [("self.typeid", a)] s)) y fun _ s =>
  Got (fun z0 : R V => z0 = (.ok .none, told [("self.address", b)] s)) y fun _ s =>
  Got (fun z0 : R V => z0 = (.ok .none, told [("self.id", c)] s)) y fun _ s =>
  y = (.ok V.none, s)
theorem tokSet_iff {state : V} {w s y} : TokSetAt state w s y ↔ y = tokSet state w s := by
  unfold TokSetAt tokSet; mq

/-- The name of the class and the repr of the three; each is made a text before the next is read, as CPython compiles this % with a tuple. -/
def tokRepr : M (V) := do
  let c ← glob "self.__class__.__name__"
  let c ← strN c
  let a ← slotA "typeid"
  let a ← reprV a
  let b ← slotA "address"
  let b ← reprV b
  let d ← slotA "id"
  let d ← reprV d
  return (.str (c ++ (cs "(typeid=" ++ (a ++ (cs ", address=" ++ (b ++ (cs ", id=" ++ (d ++ cs ")"))))))))
def TokReprAt (w : World) (s : S) (y : R (V)) : Prop := Glob s "self.__class__.__name__" y fun c =>
  StrN c w s y fun c s =>
  Got (SlotAt "typeid" w s) y fun a s =>
  ReprV w y a s fun a s =>
  Got (SlotAt "address" w s) y fun b s =>
  ReprV w y b s fun b s =>
  Got (SlotAt "id" w s) y fun d s =>
  ReprV w y d s fun d s =>
  y = (.ok (.str (c ++ (cs "(typeid=" ++ (a ++ (cs ", address=" ++ (b ++ (cs ", id=" ++ (d ++ cs ")")))))))), s)
theorem tokRepr_iff {w s y} : TokReprAt w s y ↔ y = tokRepr w s := by
  unfold TokReprAt tokRepr; mq

/-! ### dispatch (:88-101), convert_to_error (:103-117), RemoteError (:119-121) -/
/-- 75 times `-` -/
def dashes : T := List.replicate 75 45
/-- `str(e)` of a RemoteError whose first argument has the text t -/
def remoteText (t : T) : T := cs "\n" ++ (dashes ++ (cs "\n" ++ (t ++ dashes)))
/-- A new RemoteError(t) as a value -/
def remoteV (t : T) : V := excV (builtinX "RemoteError" [] (remoteText t))
/-- `format(type(v), "")` behind type(v): the text of a class, or for the answer of an object its format -/
def classText (c : V) : M T := match c with | .meth n => return cs "<class '" ++ (n ++ cs "'>") | c => Im.fmt c
def ClassText (c : V) (w : World) (s : S) (y : R T) : Prop := (∀ n, c = .meth n → y = (.ok (cs "<class '" ++ (n ++ cs "'>")), s)) ∧ ((∀ n, c ≠ .meth n) → Im.Fmt c w s y fun t s => y = (.ok t, s))
theorem classText_iff {c w s y} : ClassText c w s y ↔ y = classText c w s := by
  have h : Im.Fmt c w s y (fun t s => y = (.ok t, s)) ↔ y = Im.fmt c w s := (Im.fmt_iff (k := fun t s => (.ok t, s)) fun _ _ => Iff.rfl).trans (by rw [endT])
  unfold ClassText classText
  cases c with
  | meth n => exact ⟨fun q => q.1 n rfl, fun q => ⟨fun _ e => (by cases e; exact q), fun k => absurd rfl (k n)⟩⟩
  | _ => exact ⟨fun q => h.1 (q.2 fun _ e => by cases e), fun q => ⟨fun _ e => (by cases e), fun _ => h.2 q⟩⟩
/-- One message goes and one comes: the result, or the exception that convert_to_error makes of it is raised. -/
def dispatchM (c : V) (id : V) (name : V) (args0 : O) (kwds0 : O) : M (V) := do
  let args := dflt args0 (tup [])
  let kwds := dflt kwds0 (dictV [])
  let _ ← method "send" c [tup [id, name, args, kwds]]
  let r ← method "recv" c []
  let q ← unpack2 r; let kind := q.1; let result := q.2
  let b ← eqV kind (st "#RETURN")
  ifV b (return result) (do let e ← call "convert_to_error" [kind, result]; raiseIt e)
def DispatchMAt (c : V) (id : V) (name : V) (args0 : O) (kwds0 : O) (w : World) (s : S) (y : R (V)) : Prop := ∀ args : V, Arg args0 (tup []) args → ∀ kwds : V, Arg kwds0 (dictV []) kwds → Got (Method "send" c [tup [id, name, args, kwds]] [] w s) y fun _ s =>
  Got (Method "recv" c [] [] w s) y fun r s =>
  Unpack2 r w s y fun kind result s =>
  Got (Wb.EqV kind (st "#RETURN") w s) y fun b s =>
  IfV b w s y (fun s => y = (.ok result, s)) fun s => On (w.ask "convert_to_error" [kind, result] s) y fun e s =>
  RaiseIt e w s y
theorem dispatchM_iff {c : V} {id : V} {name : V} {args0 : O} {kwds0 : O} {w s y} : DispatchMAt c id name args0 kwds0 w s y ↔ y = dispatchM c id name args0 kwds0 w s := by
  unfold DispatchMAt dispatchM; simp only [arg_all]; mq

/-- The exception for a kind of message; `in` asks one text after the other; a text knows no other object, so that an object as kind is asked each time. -/
def convertToError (kind : V) (result : V) : M (V) := do
  let b ← eqV kind (st "#ERROR")
  ifV b (return result) (do let b ← eqV kind (st "#TRACEBACK"); let b ← (ifV b (return (V.bool true)) (do let b ← eqV kind (st "#UNSERIALIZABLE"); ifV b (return (V.bool true)) (return (V.bool false)))); if b = .bool true then (onSome (textOf result) (fun t => (do let b ← eqV kind (st "#UNSERIALIZABLE"); ifV b (return (remoteV (cs "Unserializable message: " ++ (t ++ cs "\n")))) (return (remoteV t)))) (do let c ← typeOf result; let r ← reprV result; let k ← fmt kind; let t ← classText c; raise (typeX (cs "Result " ++ (r ++ (cs " (kind '" ++ (k ++ (cs "') type is " ++ (t ++ cs ", not str"))))))))) else (do let t ← reprV kind; return (excV (builtinX "ValueError" [] (cs "Unrecognized message type " ++ t)))))
def ConvertToErrorAt (kind : V) (result : V) (w : World) (s : S) (y : R (V)) : Prop := Got (Wb.EqV kind (st "#ERROR") w s) y fun b s =>
  IfV b w s y (fun s => y = (.ok result, s)) fun s => Got (Wb.EqV kind (st "#TRACEBACK") w s) y fun b s =>
  Got (fun z0 => IfV b w s z0 (fun s => z0 = (.ok (V.bool true), s)) fun s => Got (Wb.EqV kind (st "#UNSERIALIZABLE") w s) z0 fun b s =>
  IfV b w s z0 (fun s => z0 = (.ok (V.bool true), s)) fun s => z0 = (.ok (V.bool false), s)) y fun b s =>
  (b = .bool true → OnSome (textOf result) (fun t => Got (Wb.EqV kind (st "#UNSERIALIZABLE") w s) y fun b s =>
  IfV b w s y (fun s => y = (.ok (remoteV (cs "Unserializable message: " ++ (t ++ cs "\n"))), s)) fun s => y = (.ok (remoteV t), s)) (Got (TypeOf result w s) y fun c s =>
  ReprV w y result s fun r s =>
  Fmt kind w s y fun k s =>
  Got (ClassText c w s) y fun t s =>
  y = (.error (typeX (cs "Result " ++ (r ++ (cs " (kind '" ++ (k ++ (cs "') type is " ++ (t ++ cs ", not str"))))))), s))) ∧ (¬(b = .bool true) → ReprV w y kind s fun t s =>
  y = (.ok (excV (builtinX "ValueError" [] (cs "Unrecognized message type " ++ t))), s))
theorem convertToError_iff {kind : V} {result : V} {w s y} : ConvertToErrorAt kind result w s y ↔ y = convertToError kind result w s := by
  unfold ConvertToErrorAt convertToError; mq

/-- The text of the first argument between two lines of 75 dashes; the second line follows it at once. -/
def remoteStr : M (V) := do
  let a ← ownA "self.args" "RemoteError"
  let a ← nthM a 0
  let t ← strN a
  return (.str (remoteText t))
def RemoteStrAt (w : World) (s : S) (y : R (V)) : Prop := Own s "self.args" "RemoteError" y fun a =>
  Got (NthAt a 0 w s) y fun a s =>
  StrN a w s y fun t s =>
  y = (.ok (.str (remoteText t)), s)
theorem remoteStr_iff {w s y} : RemoteStrAt w s y ↔ y = remoteStr w s := by
  unfold RemoteStrAt remoteStr; mq

/-! ### all_methods, public_methods (:127-143) -/
/-- One name: it is kept when the attribute can be called. -/
def ifCalled (obj name : V) (a : List V) : M (List V) := do
  let f ← call "getattr" [obj, name]
  let b ← canCall f
  ifV b (return a ++ [name]) (return a)
def IfCalled (obj name : V) (a : List V) (w : World) (s : S) (y : R (List V)) : Prop := On (w.ask "getattr" [obj, name] s) y fun f s => Got (CanCall f w s) y fun b s => IfV b w s y (fun s => y = (.ok (a ++ [name]), s)) fun s => y = (.ok a, s)
theorem ifCalled_iff {obj name a w s y} : IfCalled obj name a w s y ↔ y = ifCalled obj name a w s := by unfold IfCalled ifCalled; mq
/-- A new list of the names of dir(obj) whose attribute can be called -/
def allMethods (n : Nat) (obj : V) : M V := do
  let d ← call "dir" [obj]
  let l ← forL d (ifCalled obj) n []
  return V.list l
def AllMethodsAt (n : Nat) (obj : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "dir" [obj] s) y fun d s => Got (ForL d (fun x a s z => IfCalled obj x a w s z) n [] w s) y fun l s => y = (.ok (V.list l), s)
theorem allMethods_iff {n obj w s y} : AllMethodsAt n obj w s y ↔ y = allMethods n obj w s := by
  unfold AllMethodsAt allMethods; simp only [bind_run]
  exact on_iff fun _ _ => got_iff (fun _ => forL_iff fun _ _ _ _ => ifCalled_iff) fun _ _ => Iff.rfl
theorem allMethods_settled (obj : V) : Settled fun n => allMethods n obj := settled fun n => by unfold allMethods; more
/-- One name: it is kept when its first character is no `_`. -/
def ifPublic (name : V) (a : List V) : M (List V) := do
  let c ← nthM name 0
  let b ← neV c (st "_")
  ifV b (return a ++ [name]) (return a)
def IfPublic (name : V) (a : List V) (w : World) (s : S) (y : R (List V)) : Prop := Got (NthAt name 0 w s) y fun c s => Got (NeV c (st "_") w s) y fun b s => IfV b w s y (fun s => y = (.ok (a ++ [name]), s)) fun s => y = (.ok a, s)
theorem ifPublic_iff {name a w s y} : IfPublic name a w s y ↔ y = ifPublic name a w s := by unfold IfPublic ifPublic; mq
/-- A new list of those of all_methods(obj) that do not begin with `_` -/
def publicMethods (n : Nat) (obj : V) : M V := do
  let d ← call "all_methods" [obj]
  let l ← forL d ifPublic n []
  return V.list l
def PublicMethodsAt (n : Nat) (obj : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "all_methods" [obj] s) y fun d s => Got (ForL d (fun x a s z => IfPublic x a w s z) n [] w s) y fun l s => y = (.ok (V.list l), s)
theorem publicMethods_iff {n obj w s y} : PublicMethodsAt n obj w s y ↔ y = publicMethods n obj w s := by
  unfold PublicMethodsAt publicMethods; simp only [bind_run]
  exact on_iff fun _ _ => got_iff (fun _ => forL_iff fun _ _ _ _ => ifPublic_iff) fun _ _ => Iff.rfl
theorem publicMethods_settled (obj : V) : Settled fun n => publicMethods n obj := settled fun n => by unfold publicMethods; more

end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Mp.Mgr

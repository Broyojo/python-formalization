import PyLean.TextLibs.Cod.Model

/-! Lib/copyreg.py, CPython 3.15.2: the mirrors with their laws. The line numbers are those of this file. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)
open Cs (starPre StarPre starPre_iff)

def cprObject : V := cls "object"
def cprRegistry : V := cls "_extension_registry"
def cprInverted : V := cls "_inverted_registry"
def cprCache : V := cls "_extension_cache"
/-- constructor(object) (:22-24) -/
def cprCons (v : V) : L V := do let b ← hmaCallable v; if b = true then return V.none else fail (typeX (cs "constructors must be callable"))
def CprCons (v : V) (w : World) (s : S) (y : R V) : Prop := Behind (HmaCallable v w s) y fun b s => (b = true → y = (.ok (V.none), s)) ∧ (¬b = true → y = (.error (typeX (cs "constructors must be callable")), s))
theorem cprCons_iff {v w s y} : CprCons v w s y ↔ Gives (cprCons v) w s y := by
  unfold CprCons cprCons; exact behind_iff (fun _ => hmaCallable_iff) fun _ _ => gives_if (gives_pure) (gives_raise)
structure CprReg where
  typ : V
  fn : V
  cons : Option V := none
/-- pickle(ob_type, pickle_function, constructor_ob=None) (:12-20) -/
def cprPickle (a : CprReg) : L V := do let c := dflt a.cons .none; let b ← hmaCallable a.fn; if b = true then do let _ ← lift (itemSet (cls "dispatch_table") a.typ a.fn); if c = .none then return V.none else do let _ ← cprCons c; return V.none else fail (typeX (cs "reduction functions must be callable"))
def CprPickle (a : CprReg) (w : World) (s : S) (y : R V) : Prop := ∀ c, Arg a.cons .none c → Behind (HmaCallable a.fn w s) y fun b s => (b = true → ItemSet (cls "dispatch_table") a.typ a.fn w s y fun s => (c = .none → y = (.ok (V.none), s)) ∧ (¬c = .none → Behind (CprCons c w s) y fun _ s => y = (.ok (V.none), s))) ∧ (¬b = true → y = (.error (typeX (cs "reduction functions must be callable")), s))
theorem cprPickle_iff {a w s y} : CprPickle a w s y ↔ Gives (cprPickle a) w s y := by
  unfold CprPickle cprPickle; exact (one_iff fun _ => arg_iff).trans (behind_iff (fun _ => hmaCallable_iff) fun _ _ => gives_if (step_iff (fun _ h => itemSet_iff h) fun _ _ => gives_if (gives_pure) (behind_iff (fun _ => cprCons_iff) fun _ _ => gives_pure)) (gives_raise))
/-- pickle_complex(c) (:28-29) -/
def cprComplex (c : V) : L V := do let r ← rd c "real"; let i ← rd c "imag"; return V.list [cls "complex", V.list [r, i]]
def CprComplex (c : V) (w : World) (s : S) (y : R V) : Prop := ReadP c "real" w s y fun r s => ReadP c "imag" w s y fun i s => y = (.ok (V.list [cls "complex", V.list [r, i]]), s)
theorem cprComplex_iff {c w s y} : CprComplex c w s y ↔ Gives (cprComplex c) w s y := by
  unfold CprComplex cprComplex; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => gives_pure
/-- pickle_union(obj) (:33-35); the class typing.Union has the name Union -/
def cprUnion (o : V) : L V := do let a ← rd o "__args__"; return V.list [cls "operator.getitem", V.list [cls "Union", a]]
def CprUnion (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "__args__" w s y fun a s => y = (.ok (V.list [cls "operator.getitem", V.list [cls "Union", a]]), s)
theorem cprUnion_iff {o w s y} : CprUnion o w s y ↔ Gives (cprUnion o) w s y := by
  unfold CprUnion cprUnion; exact step_iff (fun _ h => readP_iff h) fun _ _ => gives_pure
/-- pickle_super(obj) (:39-40) -/
def cprSuper (o : V) : L V := do let c ← rd o "__thisclass__"; let s' ← rd o "__self__"; return V.list [cls "super", V.list [c, s']]
def CprSuper (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "__thisclass__" w s y fun c s => ReadP o "__self__" w s y fun s' s => y = (.ok (V.list [cls "super", V.list [c, s']]), s)
theorem cprSuper_iff {o w s y} : CprSuper o w s y ↔ Gives (cprSuper o) w s y := by
  unfold CprSuper cprSuper; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => gives_pure
/-- _reconstructor(cls, base, state) (:46-53) -/
def cprRebuild (a : V × V × V) : L V := do if a.2.1 = cprObject then me cprObject "__new__" [a.1] [] >>= fun o => return o else do let o ← me a.2.1 "__new__" [a.1, a.2.2] []; let i ← rd a.2.1 "__init__"; let j ← rd cprObject "__init__"; let n ← lift (Ut.neM (if isObj i = true then i else j) (if isObj i = true then j else i)); let b ← lift (truthM n); if b = true then do let _ ← me a.2.1 "__init__" [o, a.2.2] []; return o else return o
def CprRebuild (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := (a.2.1 = cprObject → MethK cprObject "__new__" [a.1] [] w s y fun o s => y = (.ok (o), s)) ∧ (¬a.2.1 = cprObject → MethK a.2.1 "__new__" [a.1, a.2.2] [] w s y fun o s => ReadP a.2.1 "__init__" w s y fun i s => ReadP cprObject "__init__" w s y fun j s => NotSame (if isObj i = true then i else j) (if isObj i = true then j else i) w s y fun n s => Truth n w s y fun b s => (b = true → MethK a.2.1 "__init__" [o, a.2.2] [] w s y fun _ s => y = (.ok (o), s)) ∧ (¬b = true → y = (.ok (o), s)))
theorem cprRebuild_iff {a w s y} : CprRebuild a w s y ↔ Gives (cprRebuild a) w s y := by
  unfold CprRebuild cprRebuild; exact gives_if (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => notSame_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (gives_pure))
/-- v & _HEAPTYPE, where _HEAPTYPE is 1 << 9, is not 0. -/
def cprHeap (i : Int) : Bool := i / 512 % 2 = 1
/-- `hasattr(base, '__flags__') and not base.__flags__ & _HEAPTYPE` (:64) -/
def cprStatic (b : V) : L Bool := do let h ← lift (Wh.hasA b "__flags__"); if h = true then do let f ← rd b "__flags__"; optL (numOf f) (fun i => (return !cprHeap i)) (fail badShape) else return false
def CprStatic (b : V) (w : World) (s : S) (y : R Bool) : Prop := Wh.HasA b "__flags__" w s y fun h s => (h = true → ReadP b "__flags__" w s y fun f s => (∀ i, (numOf f) = some i → y = (.ok (!cprHeap i), s)) ∧ ((numOf f) = none → y = (.error badShape, s))) ∧ (¬h = true → y = (.ok (false), s))
theorem cprStatic_iff {b w s y} : CprStatic b w s y ↔ Gives (cprStatic b) w s y := by
  unfold CprStatic cprStatic; exact step_iff (fun _ h => Wh.hasA_iff h) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => optL_iff (fun _ => gives_pure) (gives_raise)) (gives_pure)
/-- One turn of the loop (:64-68): b is what the loop ends with, or it goes on. -/
def cprBase (b : V) : L (Option V) := do let h ← cprStatic b; if h = true then return some b else do let n ← rd b "__new__"; let h ← askF "isinstance" [n, cls "_new_type"] []; if h = true then do let o ← rd n "__self__"; return (if o = b then some b else none) else return none
def CprBase (b : V) (w : World) (s : S) (y : R (Option V)) : Prop := Behind (CprStatic b w s) y fun h s => (h = true → y = (.ok (some b), s)) ∧ (¬h = true → ReadP b "__new__" w s y fun n s => Behind (AskF "isinstance" [n, cls "_new_type"] [] w s) y fun h s => (h = true → ReadP n "__self__" w s y fun o s => y = (.ok ((if o = b then some b else none)), s)) ∧ (¬h = true → y = (.ok (none), s)))
theorem cprBase_iff {b w s y} : CprBase b w s y ↔ Gives (cprBase b) w s y := by
  unfold CprBase cprBase; exact behind_iff (fun _ => cprStatic_iff) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => askF_iff) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => gives_pure) (gives_pure))
/-- state (:71-76), where b is base -/
def cprState (o c b : V) : L V := do if b = cprObject then return V.none else do if b = c then do let n ← rd c "__name__"; let r ← lift (repA n); fail (typeX (cs "cannot pickle " ++ (r ++ cs " object"))) else app b [o] [] >>= fun v => return v
def CprState (o c b : V) (w : World) (s : S) (y : R V) : Prop := (b = cprObject → y = (.ok (V.none), s)) ∧ (¬b = cprObject → (b = c → ReadP c "__name__" w s y fun n s => RepW w y .whole n s fun r s => y = (.error (typeX (cs "cannot pickle " ++ (r ++ cs " object"))), s)) ∧ (¬b = c → Called b [o] [] w s y fun v s => y = (.ok (v), s)))
theorem cprState_iff {o c b w s y} : CprState o c b w s y ↔ Gives (cprState o c b) w s y := by
  unfold CprState cprState; exact gives_if (gives_pure) (gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => repW_iff h) fun _ _ => gives_raise) (step_iff (fun _ h => called_iff h) fun _ _ => gives_pure))
/-- the truth of getattr(self, "__slots__", None) -/
def cprSlots (o : V) : L Bool := do let v ← tryA o "__slots__"; lift (truthM (v.getD .none)) >>= fun b => return b
def CprSlots (o : V) (w : World) (s : S) (y : R Bool) : Prop := Behind (TryA o "__slots__" w s) y fun v s => Truth (v.getD .none) w s y fun b s => y = (.ok (b), s)
theorem cprSlots_iff {o w s y} : CprSlots o w s y ↔ Gives (cprSlots o) w s y := by
  unfold CprSlots cprSlots; exact behind_iff (fun _ => tryA_iff) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_pure
/-- dict, when self has no __getstate__ (:81-89) -/
def cprPlain (o c p : V) : L V := do let b ← cprSlots o; if b = true then do let n ← rd c "__name__"; let r ← lift (repA n); let p ← lift (fmtA p); fail (typeX (cs "cannot pickle " ++ (r ++ (cs " object: a class that defines __slots__ without defining __getstate__ cannot be pickled with protocol " ++ p)))) else do let d ← tryA o "__dict__"; return d.getD .none
def CprPlain (o c p : V) (w : World) (s : S) (y : R V) : Prop := Behind (CprSlots o w s) y fun b s => (b = true → ReadP c "__name__" w s y fun n s => RepW w y .whole n s fun r s => FmtA p w s y fun p s => y = (.error (typeX (cs "cannot pickle " ++ (r ++ (cs " object: a class that defines __slots__ without defining __getstate__ cannot be pickled with protocol " ++ p)))), s)) ∧ (¬b = true → Behind (TryA o "__dict__" w s) y fun d s => y = (.ok (d.getD .none), s))
theorem cprPlain_iff {o c p w s y} : CprPlain o c p w s y ↔ Gives (cprPlain o c p) w s y := by
  unfold CprPlain cprPlain; exact behind_iff (fun _ => cprSlots_iff) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => repW_iff h) fun _ _ => step_iff (fun _ h => fmtA_iff h) fun _ _ => gives_raise) (behind_iff (fun _ => tryA_iff) fun _ _ => gives_pure)
/-- `type(self).__getstate__ is object.__getstate__ and getattr(self, "__slots__", None)` (:91-92) -/
def cprSame (o : V) : L Bool := do let t ← fn "type" [o] []; let g ← rd t "__getstate__"; let h ← rd cprObject "__getstate__"; if g = h then cprSlots o >>= fun b => return b else return false
def CprSame (o : V) (w : World) (s : S) (y : R Bool) : Prop := On (w.ask "type" [o] s []) y fun t s => ReadP t "__getstate__" w s y fun g s => ReadP cprObject "__getstate__" w s y fun h s => (g = h → Behind (CprSlots o w s) y fun b s => y = (.ok (b), s)) ∧ (¬g = h → y = (.ok (false), s))
theorem cprSame_iff {o w s y} : CprSame o w s y ↔ Gives (cprSame o) w s y := by
  unfold CprSame cprSame; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (behind_iff (fun _ => cprSlots_iff) fun _ _ => gives_pure) (gives_pure)
/-- dict (:78-95) -/
def cprDict (o c p : V) : L V := do let g ← tryA o "__getstate__"; optL g (fun f => (do let b ← cprSame o; if b = true then fail (typeX (cs "a class that defines __slots__ without defining __getstate__ cannot be pickled")) else app f [] [] >>= fun d => return d)) (cprPlain o c p >>= fun d => return d)
def CprDict (o c p : V) (w : World) (s : S) (y : R V) : Prop := Behind (TryA o "__getstate__" w s) y fun g s => (∀ f, g = some f → Behind (CprSame o w s) y fun b s => (b = true → y = (.error (typeX (cs "a class that defines __slots__ without defining __getstate__ cannot be pickled")), s)) ∧ (¬b = true → Called f [] [] w s y fun d s => y = (.ok (d), s))) ∧ (g = none → Behind (CprPlain o c p w s) y fun d s => y = (.ok (d), s))
theorem cprDict_iff {o c p w s y} : CprDict o c p w s y ↔ Gives (cprDict o c p) w s y := by
  unfold CprDict cprDict; exact behind_iff (fun _ => tryA_iff) fun _ _ => optL_iff (fun _ => behind_iff (fun _ => cprSame_iff) fun _ _ => gives_if (gives_raise) (step_iff (fun _ h => called_iff h) fun _ _ => gives_pure)) (behind_iff (fun _ => cprPlain_iff) fun _ _ => gives_pure)
/-- _reduce_ex(self, proto) (:60-99) -/
def cprReduce (a : V × V) : L V := do let b ← lift (ltZ a.2 (.int 2)); let b ← lift (truthM b); if b = true then do let c ← rd a.1 "__class__"; let m ← rd c "__mro__"; let r ← forB m fun x => (cprBase x >>= fun r => return r); let b := r.getD cprObject; let v ← cprState a.1 c b; let d ← cprDict a.1 c a.2; let t ← lift (truthM d); if t = true then return V.list [cls "_reconstructor", V.list [c, b, v], d] else return V.list [cls "_reconstructor", V.list [c, b, v]] else fail (builtinX "AssertionError" [] [])
def CprReduce (a : V × V) (w : World) (s : S) (y : R V) : Prop := LtZ a.2 (.int 2) w s y fun b s => Truth b w s y fun b s => (b = true → ReadP a.1 "__class__" w s y fun c s => ReadP c "__mro__" w s y fun m s => ForB m (fun x s z' => Behind (CprBase x w s) z' fun r s => z' = (.ok (r), s)) w s y fun r s => (let b := r.getD cprObject; Behind (CprState a.1 c b w s) y fun v s => Behind (CprDict a.1 c a.2 w s) y fun d s => Truth d w s y fun t s => (t = true → y = (.ok (V.list [cls "_reconstructor", V.list [c, b, v], d]), s)) ∧ (¬t = true → y = (.ok (V.list [cls "_reconstructor", V.list [c, b, v]]), s)))) ∧ (¬b = true → y = (.error (builtinX "AssertionError" [] []), s))
theorem cprReduce_iff {a w s y} : CprReduce a w s y ↔ Gives (cprReduce a) w s y := by
  unfold CprReduce cprReduce; exact step_iff (fun _ h => ltZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => forB_iff (fun _ _ _ => behind_iff (fun _ => cprBase_iff) fun _ _ => gives_pure) fun _ _ => behind_iff (fun _ => cprState_iff) fun _ _ => behind_iff (fun _ => cprDict_iff) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (gives_pure)) (gives_raise)
/-- __newobj__(cls, *args) (:103-104) -/
def cprNew (c : V) (l : List V) : L V := me c "__new__" (c :: l) [] >>= fun o => return o
def CprNew (c : V) (l : List V) (w : World) (s : S) (y : R V) : Prop := MethK c "__new__" (c :: l) [] w s y fun o s => y = (.ok (o), s)
theorem cprNew_iff {c l w s y} : CprNew c l w s y ↔ Gives (cprNew c l) w s y := by
  unfold CprNew cprNew; exact step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- __newobj_ex__(cls, args, kwargs) (:106-110) -/
def cprNewEx (c a k : V) : L V := do let f ← rd c "__new__"; starPre f [c] a k [] >>= fun o => return o
def CprNewEx (c a k : V) (w : World) (s : S) (y : R V) : Prop := ReadP c "__new__" w s y fun f s => Behind (StarPre f [c] a k [] w s) y fun o s => y = (.ok (o), s)
theorem cprNewEx_iff {c a k w s y} : CprNewEx c a k w s y ↔ Gives (cprNewEx c a k) w s y := by
  unfold CprNewEx cprNewEx; exact step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => starPre_iff) fun _ _ => gives_pure
/-- t.lstrip('_') -/
def cprStrip (t : T) : T := t.dropWhile (· = 95)
/-- name.startswith('__') and not name.endswith('__') -/
def cprHidden (t : T) : Bool := (cs "__").isPrefixOf t && !(cs "__").isSuffixOf t
/-- One turn of the inner loop (:143-153): l is names. -/
def cprName (c : V) (l : List V) (n : V) : L (List V) := optL (hmaText n) (fun t => (do if t = cs "__dict__" ∨ t = cs "__weakref__" then return l else do if cprHidden t = true then do let m ← rd c "__name__"; optL (hmaText m) (fun q => (return l ++ [V.str (if cprStrip q = [] then t else cs "_" ++ (cprStrip q ++ t))])) (fail badShape) else return l ++ [n])) (fail badShape)
def CprName (c : V) (l : List V) (n : V) (w : World) (s : S) (y : R (List V)) : Prop := (∀ t, (hmaText n) = some t → (t = cs "__dict__" ∨ t = cs "__weakref__" → y = (.ok (l), s)) ∧ (¬(t = cs "__dict__" ∨ t = cs "__weakref__") → (cprHidden t = true → ReadP c "__name__" w s y fun m s => (∀ q, (hmaText m) = some q → y = (.ok (l ++ [V.str (if cprStrip q = [] then t else cs "_" ++ (cprStrip q ++ t))]), s)) ∧ ((hmaText m) = none → y = (.error badShape, s))) ∧ (¬(cprHidden t = true) → y = (.ok (l ++ [n]), s)))) ∧ ((hmaText n) = none → y = (.error badShape, s))
theorem cprName_iff {c l n w s y} : CprName c l n w s y ↔ Gives (cprName c l n) w s y := by
  unfold CprName cprName; exact optL_iff (fun _ => gives_if (gives_pure) (gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => optL_iff (fun _ => gives_pure) (gives_raise)) (gives_pure))) (gives_raise)
/-- One turn of the outer loop (:136-153) -/
def cprClass (l : List V) (c : V) : L (List V) := do let d ← rd c "__dict__"; let b ← lift (inM (st "__slots__") d); if b = true then do let d ← rd c "__dict__"; let v ← lift (itemGet d (st "__slots__")); (forL (if (hmaText v).isSome = true then V.list [v] else v) l fun l n => (cprName c l n >>= fun l => return l)) >>= fun l => return l else return l
def CprClass (l : List V) (c : V) (w : World) (s : S) (y : R (List V)) : Prop := ReadP c "__dict__" w s y fun d s => InAt (st "__slots__") d w s y fun b s => (b = true → ReadP c "__dict__" w s y fun d s => ItemGet d (st "__slots__") w s y fun v s => For (if (hmaText v).isSome = true then V.list [v] else v) l (fun l n s z' => Behind (CprName c l n w s) z' fun l s => z' = (.ok (l), s)) w s y fun l s => y = (.ok (l), s)) ∧ (¬b = true → y = (.ok (l), s))
theorem cprClass_iff {l c w s y} : CprClass l c w s y ↔ Gives (cprClass l c) w s y := by
  unfold CprClass cprClass; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => in_iff h) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => itemGet_iff h) fun _ _ => for_iff (fun _ _ _ _ => behind_iff (fun _ => cprName_iff) fun _ _ => gives_pure) fun _ _ => gives_pure) (gives_pure)
/-- names (:129-153) -/
def cprCollect (c : V) : L (List V) := do let b ← lift (Wh.hasA c "__slots__"); if b = true then do let m ← rd c "__mro__"; (forL m ([] : List V) fun l x => (cprClass l x >>= fun l => return l)) >>= fun l => return l else return []
def CprCollect (c : V) (w : World) (s : S) (y : R (List V)) : Prop := Wh.HasA c "__slots__" w s y fun b s => (b = true → ReadP c "__mro__" w s y fun m s => For m ([] : List V) (fun l x s z' => Behind (CprClass l x w s) z' fun l s => z' = (.ok (l), s)) w s y fun l s => y = (.ok (l), s)) ∧ (¬b = true → y = (.ok ([]), s))
theorem cprCollect_iff {c w s y} : CprCollect c w s y ↔ Gives (cprCollect c) w s y := by
  unfold CprCollect cprCollect; exact step_iff (fun _ h => Wh.hasA_iff h) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => for_iff (fun _ _ _ _ => behind_iff (fun _ => cprClass_iff) fun _ _ => gives_pure) fun _ _ => gives_pure) (gives_pure)
/-- `try: cls.__slotnames__ = names`, `except: pass` (:156-159) -/
def cprKeep (c v : V) : L V := do match ← tryL (α := V) (do let _ ← sets c "__slotnames__" v; return V.none) ["BaseException"] with | .inl _e => (return V.none) | .inr _v => (return V.none)
def CprKeep (c v : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z' : R V => Put c "__slotnames__" v w s z' fun s => z' = (.ok (V.none), s)) ["BaseException"] y (fun _e s => y = (.ok (V.none), s)) (fun _v s => y = (.ok (V.none), s))
theorem cprKeep_iff {c v w s y} : CprKeep c v w s y ↔ Gives (cprKeep c v) w s y := by
  unfold CprKeep cprKeep; exact caught_iff (fun _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure) (fun _ _ => gives_pure) (fun _ _ => gives_pure)
/-- _slotnames(cls) (:112-161) -/
def cprSlotNames (c : V) : L V := do let d ← rd c "__dict__"; let n ← me d "get" [st "__slotnames__"] []; if n = .none then do let l ← cprCollect c; let m ← lift (newM 0 (V.list l)); let _ ← cprKeep c m; return m else return n
def CprSlotNames (c : V) (w : World) (s : S) (y : R V) : Prop := ReadP c "__dict__" w s y fun d s => MethK d "get" [st "__slotnames__"] [] w s y fun n s => (n = .none → Behind (CprCollect c w s) y fun l s => NewD (V.list l) s y fun m s => Behind (CprKeep c m w s) y fun _ s => y = (.ok (m), s)) ∧ (¬n = .none → y = (.ok (n), s))
theorem cprSlotNames_iff {c w s y} : CprSlotNames c w s y ↔ Gives (cprSlotNames c) w s y := by
  unfold CprSlotNames cprSlotNames; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_if (behind_iff (fun _ => cprCollect_iff) fun _ _ => step_iff (fun _ h => newD_iff h) fun _ _ => behind_iff (fun _ => cprKeep_iff) fun _ _ => gives_pure) (gives_pure)
/-- A text, an int, a bool, a finite float or None -/
def cprLeaf (v : V) : Bool := plain v || (numQ v).isSome
/-- One of these, or a tuple of them -/
def cprFlat (v : V) : Bool := cprLeaf v || (isTuple v && (v.members.getD []).all cprLeaf)
/-- a == b for two of the first: numbers by their value, whatever their type is -/
def cprAlike (a b : V) : Bool := match numQ a, numQ b with | some x, some y => decide (x = y) | none, none => decide (a = b) | _, _ => false
/-- a == b for two of the second -/
def cprEqual (a b : V) : Bool := if isTuple a = true ∧ isTuple b = true then decide ((a.members.getD []).length = (b.members.getD []).length) && ((a.members.getD []).zip (b.members.getD [])).all fun x => cprAlike x.1 x.2 else !isTuple a && !isTuple b && cprAlike a b
/-- `d.get(k) == v` -/
def cprIs (d k v : V) : L Bool := do let g ← me d "get" [k] []; if cprFlat g = true ∧ cprFlat v = true then return cprEqual g v else do let e ← lift (eqM (if isObj g = true then g else v) (if isObj g = true then v else g)); lift (truthM e) >>= fun e => return e
def CprIs (d k v : V) (w : World) (s : S) (y : R Bool) : Prop := MethK d "get" [k] [] w s y fun g s => (cprFlat g = true ∧ cprFlat v = true → y = (.ok (cprEqual g v), s)) ∧ (¬(cprFlat g = true ∧ cprFlat v = true) → Compared (if isObj g = true then g else v) (if isObj g = true then v else g) w s y fun e s => Truth e w s y fun e s => y = (.ok (e), s))
theorem cprIs_iff {d k v w s y} : CprIs d k v w s y ↔ Gives (cprIs d k v) w s y := by
  unfold CprIs cprIs; exact step_iff (fun _ h => methK_iff' h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => compared_iff' h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_pure)
/-- `d.get(k) != v` -/
def cprIsNot (d k v : V) : L Bool := do let g ← me d "get" [k] []; if cprFlat g = true ∧ cprFlat v = true then return !cprEqual g v else do let e ← lift (Ut.neM (if isObj g = true then g else v) (if isObj g = true then v else g)); lift (truthM e) >>= fun e => return e
def CprIsNot (d k v : V) (w : World) (s : S) (y : R Bool) : Prop := MethK d "get" [k] [] w s y fun g s => (cprFlat g = true ∧ cprFlat v = true → y = (.ok (!cprEqual g v), s)) ∧ (¬(cprFlat g = true ∧ cprFlat v = true) → NotSame (if isObj g = true then g else v) (if isObj g = true then v else g) w s y fun e s => Truth e w s y fun e s => y = (.ok (e), s))
theorem cprIsNot_iff {d k v w s y} : CprIsNot d k v w s y ↔ Gives (cprIsNot d k v) w s y := by
  unfold CprIsNot cprIsNot; exact step_iff (fun _ h => methK_iff' h) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => notSame_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_pure)
/-- `raise ValueError("key %s is already registered with code %s" % (key, _extension_registry[key]))` -/
def cprTaken (t u : String) (d k : V) : L V := do let a ← lift (strA k); let v ← lift (itemGet d k); let b ← lift (strA v); fail (valueX (cs t ++ (a ++ (cs u ++ b))))
def CprTaken (t u : String) (d k : V) (w : World) (s : S) (y : R V) : Prop := StrA k w s y fun a s => ItemGet d k w s y fun v s => StrA v w s y fun b s => y = (.error (valueX (cs t ++ (a ++ (cs u ++ b)))), s)
theorem cprTaken_iff {t u d k w s y} : CprTaken t u d k w s y ↔ Gives (cprTaken t u d k) w s y := by
  unfold CprTaken cprTaken; exact step_iff (fun _ h => strA_iff h) fun _ _ => step_iff (fun _ h => itemGet_iff h) fun _ _ => step_iff (fun _ h => strA_iff h) fun _ _ => gives_raise
/-- :187-194 -/
def cprPut (k c : V) : L V := do let b ← lift (inM k cprRegistry); if b = true then cprTaken "key " " is already registered with code " cprRegistry k >>= fun r => return r else do let b ← lift (inM c cprInverted); if b = true then cprTaken "code " " is already in use for key " cprInverted c >>= fun r => return r else do let _ ← lift (itemSet cprRegistry k c); let _ ← lift (itemSet cprInverted c k); return V.none
def CprPut (k c : V) (w : World) (s : S) (y : R V) : Prop := InAt k cprRegistry w s y fun b s => (b = true → Behind (CprTaken "key " " is already registered with code " cprRegistry k w s) y fun r s => y = (.ok (r), s)) ∧ (¬b = true → InAt c cprInverted w s y fun b s => (b = true → Behind (CprTaken "code " " is already in use for key " cprInverted c w s) y fun r s => y = (.ok (r), s)) ∧ (¬b = true → ItemSet cprRegistry k c w s y fun s => ItemSet cprInverted c k w s y fun s => y = (.ok (V.none), s)))
theorem cprPut_iff {k c w s y} : CprPut k c w s y ↔ Gives (cprPut k c) w s y := by
  unfold CprPut cprPut; exact step_iff (fun _ h => in_iff h) fun _ _ => gives_if (behind_iff (fun _ => cprTaken_iff) fun _ _ => gives_pure) (step_iff (fun _ h => in_iff h) fun _ _ => gives_if (behind_iff (fun _ => cprTaken_iff) fun _ _ => gives_pure) (step_iff (fun _ h => itemSet_iff h) fun _ _ => step_iff (fun _ h => itemSet_iff h) fun _ _ => gives_pure))
/-- int(code), which for what is no int is a call of the outside -/
def cprInt (c : V) : L Int := optL (numOf c) (fun i => (return i)) (do let v ← fn "int" [c] []; lift (intL v) >>= fun i => return i)
def CprInt (c : V) (w : World) (s : S) (y : R Int) : Prop := (∀ i, (numOf c) = some i → y = (.ok (i), s)) ∧ ((numOf c) = none → On (w.ask "int" [c] s []) y fun v s => IntIs v s y fun i s => y = (.ok (i), s))
theorem cprInt_iff {c w s y} : CprInt c w s y ↔ Gives (cprInt c) w s y := by
  unfold CprInt cprInt; exact optL_iff (fun _ => gives_pure) (step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => intL_iff h) fun _ _ => gives_pure)
/-- add_extension(module, name, code) (:178-194) -/
def cprAdd (a : V × V × V) : L V := do let c ← cprInt a.2.2; if 1 ≤ c ∧ c ≤ 0x7fffffff then do let b ← cprIs cprRegistry (V.list [a.1, a.2.1]) (.int c); if b = true then do let b ← cprIs cprInverted (.int c) (V.list [a.1, a.2.1]); if b = true then return V.none else cprPut (V.list [a.1, a.2.1]) (.int c) >>= fun r => return r else cprPut (V.list [a.1, a.2.1]) (.int c) >>= fun r => return r else fail (valueX (cs "code out of range"))
def CprAdd (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := Behind (CprInt a.2.2 w s) y fun c s => (1 ≤ c ∧ c ≤ 0x7fffffff → Behind (CprIs cprRegistry (V.list [a.1, a.2.1]) (.int c) w s) y fun b s => (b = true → Behind (CprIs cprInverted (.int c) (V.list [a.1, a.2.1]) w s) y fun b s => (b = true → y = (.ok (V.none), s)) ∧ (¬b = true → Behind (CprPut (V.list [a.1, a.2.1]) (.int c) w s) y fun r s => y = (.ok (r), s))) ∧ (¬b = true → Behind (CprPut (V.list [a.1, a.2.1]) (.int c) w s) y fun r s => y = (.ok (r), s))) ∧ (¬(1 ≤ c ∧ c ≤ 0x7fffffff) → y = (.error (valueX (cs "code out of range")), s))
theorem cprAdd_iff {a w s y} : CprAdd a w s y ↔ Gives (cprAdd a) w s y := by
  unfold CprAdd cprAdd; exact behind_iff (fun _ => cprInt_iff) fun _ _ => gives_if (behind_iff (fun _ => cprIs_iff) fun _ _ => gives_if (behind_iff (fun _ => cprIs_iff) fun _ _ => gives_if (gives_pure) (behind_iff (fun _ => cprPut_iff) fun _ _ => gives_pure)) (behind_iff (fun _ => cprPut_iff) fun _ _ => gives_pure)) (gives_raise)
/-- :201-202 -/
def cprWrong (k c : V) : L V := do let a ← lift (strA k); let b ← lift (strA c); fail (valueX (cs "key " ++ (a ++ (cs " is not registered with code " ++ b))))
def CprWrong (k c : V) (w : World) (s : S) (y : R V) : Prop := StrA k w s y fun a s => StrA c w s y fun b s => y = (.error (valueX (cs "key " ++ (a ++ (cs " is not registered with code " ++ b)))), s)
theorem cprWrong_iff {k c w s y} : CprWrong k c w s y ↔ Gives (cprWrong k c) w s y := by
  unfold CprWrong cprWrong; exact step_iff (fun _ h => strA_iff h) fun _ _ => step_iff (fun _ h => strA_iff h) fun _ _ => gives_raise
/-- remove_extension(module, name, code) (:196-206) -/
def cprRemove (a : V × V × V) : L V := do let b ← cprIsNot cprRegistry (V.list [a.1, a.2.1]) a.2.2; if b = true then cprWrong (V.list [a.1, a.2.1]) a.2.2 >>= fun r => return r else do let b ← cprIsNot cprInverted a.2.2 (V.list [a.1, a.2.1]); if b = true then cprWrong (V.list [a.1, a.2.1]) a.2.2 >>= fun r => return r else do let _ ← lift (itemDel cprRegistry (V.list [a.1, a.2.1])); let _ ← lift (itemDel cprInverted a.2.2); let b ← lift (inM a.2.2 cprCache); if b = true then do let _ ← lift (itemDel cprCache a.2.2); return V.none else return V.none
def CprRemove (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := Behind (CprIsNot cprRegistry (V.list [a.1, a.2.1]) a.2.2 w s) y fun b s => (b = true → Behind (CprWrong (V.list [a.1, a.2.1]) a.2.2 w s) y fun r s => y = (.ok (r), s)) ∧ (¬b = true → Behind (CprIsNot cprInverted a.2.2 (V.list [a.1, a.2.1]) w s) y fun b s => (b = true → Behind (CprWrong (V.list [a.1, a.2.1]) a.2.2 w s) y fun r s => y = (.ok (r), s)) ∧ (¬b = true → ItemDel cprRegistry (V.list [a.1, a.2.1]) w s y fun _ s => ItemDel cprInverted a.2.2 w s y fun _ s => InAt a.2.2 cprCache w s y fun b s => (b = true → ItemDel cprCache a.2.2 w s y fun _ s => y = (.ok (V.none), s)) ∧ (¬b = true → y = (.ok (V.none), s))))
theorem cprRemove_iff {a w s y} : CprRemove a w s y ↔ Gives (cprRemove a) w s y := by
  unfold CprRemove cprRemove; exact behind_iff (fun _ => cprIsNot_iff) fun _ _ => gives_if (behind_iff (fun _ => cprWrong_iff) fun _ _ => gives_pure) (behind_iff (fun _ => cprIsNot_iff) fun _ _ => gives_if (behind_iff (fun _ => cprWrong_iff) fun _ _ => gives_pure) (step_iff (fun _ h => itemDel_iff h) fun _ _ => step_iff (fun _ h => itemDel_iff h) fun _ _ => step_iff (fun _ h => in_iff h) fun _ _ => gives_if (step_iff (fun _ h => itemDel_iff h) fun _ _ => gives_pure) (gives_pure)))
/-- clear_extension_cache() (:208-209) -/
def cprClear (_u : Unit) : L V := do let _ ← me cprCache "clear" [] []; return V.none
def CprClear (_u : Unit) (w : World) (s : S) (y : R V) : Prop := MethK cprCache "clear" [] [] w s y fun _ s => y = (.ok (V.none), s)
theorem cprClear_iff {_u w s y} : CprClear _u w s y ↔ Gives (cprClear _u) w s y := by
  unfold CprClear cprClear; exact step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio


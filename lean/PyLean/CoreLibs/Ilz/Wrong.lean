import PyLean.CoreLibs.Ilz.Table

/-! Functions that the laws of Ilz refuse, each with one change: one call in the world of Ilz/Small.lean, or in one where a call of it fails, has another answer, or leaves another state, than the law does. -/

namespace PyLean.CoreLibs.Ilz.Wrong
open PyLean.CoreLibs.Flp (T cs)
open Small
set_option synthInstance.maxSize 1000

/-- A package p is there, and p.c and q are being imported. Dict 0 has the pending names: p has c, with the declaration l, and d, with None. Dict 1 is the globals. -/
def l : Obj := .lazy false (nm (cs "p.c")) []
def p0 : List Dict := [[(nm (cs "p"), .dict 2)], [(nm (cs "__name__"), .str (nm (cs "m")))], [(nm (cs "c"), l), (nm (cs "d"), .none)], [(nm (cs "__name__"), .str (nm (cs "p"))), (nm (cs "__spec__"), .spec none), (nm (cs "x"), .yes)],
  [(nm (cs "__name__"), .str (nm (cs "p.c"))), (nm (cs "__spec__"), .spec (some true))], [(nm (cs "__name__"), .str (nm (cs "p.d"))), (nm (cs "__spec__"), .spec (some false))]]
def M (n : Nat) (t : String) : Name × Obj := (nm (cs t), .mod n)
def s0 (modules : Dict := [M 3 "p"]) (heap : List Dict := p0) (top : Option Bool := some true) (decision : Option Obj := none) (finds : Dict := []) : StD :=
  ⟨none, some .set, some (.dict 0), decision.map fun _ => .other 9 [], ⟨fun n => heap.getD n [], 7, modules, [nm (cs "p.c")], finds, top, decision.getD .none, .inl (nm (cs "p.c")), []⟩⟩
def str (t : String) : Obj := .str (nm (cs t))
/-- The state with the dicts 0 to 8 alone -/
def see (s : StD) : (Option Obj × Option Obj × Option Obj) × List Dict × Dict × List Name × List (List Obj) := ((s.exc, s.lazyModules, s.pending), (List.range 9).map s.out.heap, s.out.modules, s.out.lazySet, s.out.log)
def sees {A : Type} (r : A × StD) := (r.1, see r.2)
def sees2 {A B : Type} (r : A × B × StD) := (r.1, r.2.1, see r.2.2)
/-- The same world, but the numbers of these calls are others: the call fails -/
def B (bad : Num Obj → Bool) (exc : Obj := .err (nm (cs "MemoryError")) []) : World Obj Sd := { D with num := fun k s => if bad k then (-1, { s with exc := some exc }) else D.num k s }
def setItemBad : Num Obj → Bool | .setItem .. => true | _ => false
def discardBad : Num Obj → Bool | .discardLazy _ => true | _ => false
def containsBad : Num Obj → Bool | .contains .. => true | _ => false
def initBad : Num Obj → Bool | .isInitializing _ => true | _ => false

/-- What is ordinary: `lazy import p.c.e` with p there and p.c not is the lazy object, c and e are pending from then on, and p.c.e is in sys.lazy_modules, where p.c was; p.c, once it is asked for, is the module that importlib finds, is bound in p and is no longer pending. -/
theorem lazy_use : let r := lazyImport_ D (str "p.c.e") .none (.dict 1) none none 0 (s0 [M 3 "p"] [[], [], [], []])
    r.1 = some (.lazy false (nm (cs "p.c.e")) []) ∧ r.2.exc = none ∧ pendingOf r.2 (nm (cs "p.c")) (nm (cs "e")) = r.1 ∧ pendingOf r.2 (nm (cs "p")) (nm (cs "c")) = r.1 ∧ r.2.out.lazySet = [nm (cs "p.c"), nm (cs "p.c.e")] := by decide +kernel
theorem try_use : let r := tryLoad_ D (.mod 3) (str "c") 0 (s0 [M 3 "p"] p0 (finds := [M 5 "p.c"]))
    r.1 = some (.mod 5) ∧ r.2.1 = 1 ∧ r.2.2.exc = none ∧ pendingOf r.2.2 (nm (cs "p")) (nm (cs "c")) = none ∧ look (r.2.2.out.heap 3) (nm (cs "c")) = r.1 := by decide +kernel

/-! ### lazy_modules_add(): what was found is not stored, None in sys.modules is a module that is there, a module that is being imported too, a module that is there is added, a missing `__spec__` is one that is not ready -/
theorem add_wrong1 : ¬Law { fns with add := fun W _ => add_ W false } := fun q => absurd (congrArg sees2 (add_det q D true (str "p") (s0))) (by decide +kernel)
theorem add_wrong2 : ¬Law { fns with add := fun W => add_ { W with nothing := W.no } } := fun q => absurd (congrArg sees2 (add_det q D true (str "q") (s0 [(nm (cs "q"), .none)]))) (by decide +kernel)
theorem add_wrong3 : ¬Law { fns with add := fun W => add_ { W with isModule := fun _ _ => false } } := fun q => absurd (congrArg sees2 (add_det q D true (str "q") (s0 [M 4 "q"]))) (by decide +kernel)
theorem add_wrong4 : ¬Law { fns with add := fun W => add_ { W with inlineValues := fun _ _ => false } } := fun q => absurd (congrArg sees2 (add_det q D true (str "q") (s0 [M 5 "q"]))) (by decide +kernel)
theorem add_wrong5 : ¬Law { fns with add := fun W b n s => let r := add_ W b n s; if (s.lazyModules).isSome then (0, r.2.1, (W.num (.setAdd W.nothing n) r.2.2).2) else r } := fun q => absurd (congrArg sees2 (add_det q D true (str "p") (s0))) (by decide +kernel)
/-! ### ensure_lazy_pending_submodules(): the new dict is not put there, each call makes a new dict, a failure to put it there is not seen -/
theorem ensure_wrong1 : ¬Law { fns with ensure := fun W p n s => match W.get (.item p n) s with | (.missing, s) => W.call .newDict s | _ => ensure_ W p n s } := fun q => absurd (congrArg sees (ensure_det q D (.dict 0) (str "q") (s0))) (by decide +kernel)
theorem ensure_wrong2 : ¬Law { fns with ensure := fun W => ensure_ { W with get := fun _ s => (.missing, s) } } := fun q => absurd (congrArg sees (ensure_det q D (.dict 0) (str "p") (s0))) (by decide +kernel)
theorem ensure_wrong3 : ¬Law { fns with ensure := fun W p n s => let r := ensure_ W p n s; if r.1 = none then W.call .newDict s else r } := fun q => absurd (congrArg sees (ensure_det q (B setItemBad) (.dict 0) (str "q") (s0))) (by decide +kernel)
/-! ### register_lazy_on_parent(): the last '.' alone, None takes the place of a declaration, a child that is imported keeps the declaration, the whole name is the child, a failure is not seen -/
theorem register_wrong1 : ¬Law { fns with register := fun W n o s => match s.pending with | none => (0, s) | some p => walk_ W p n o 1 (W.text n).length s } := fun q => absurd (congrArg sees (register_det q D (str "p.q.r") l (s0))) (by decide +kernel)
theorem register_wrong2 : ¬Law { fns with register := fun W => register_ { W with num := fun k s => match k with | .setDefault d k v => W.num (.setItem d k v) s | k => W.num k s } } := fun q => absurd (congrArg sees (register_det q D (str "p.c") .none (s0))) (by decide +kernel)
theorem register_wrong3 : ¬Law { fns with register := fun W => register_ { W with call := fun k s => match k with | .lookup _ => (none, s) | k => W.call k s } } := fun q => absurd (congrArg sees (register_det q D (str "p.c") l (s0 [M 3 "p", M 5 "p.c"]))) (by decide +kernel)
theorem register_wrong4 : ¬Law { fns with register := fun W => register_ { W with sub := fun n _ b => W.sub n 0 b } } := fun q => absurd (congrArg sees (register_det q D (str "p.c") l (s0))) (by decide +kernel)
theorem register_wrong5 : ¬Law { fns with register := fun W n o s => (0, (register_ W n o s).2) } := fun q => absurd (congrArg sees (register_det q (B setItemBad) (str "p.c") l (s0))) (by decide +kernel)
/-! ### register_from_lazy_on_parent(): an attribute of the module is not looked for, the name of the package goes into sys.lazy_modules, a failure of the look is a name that is not there, the name is pending with itself and not with None -/
theorem from_wrong1 : ¬Law { fns with registerFrom := fun W _ => registerFrom_ W none } := fun q => absurd (congrArg sees (registerFrom_det q D (some (.mod 3)) (str "p") (str "x") (s0))) (by decide +kernel)
theorem from_wrong2 : ¬Law { fns with registerFrom := fun W e a f => registerFrom_ { W with num := fun k s => match k with | .setAdd m _ => W.num (.setAdd m a) s | k => W.num k s } e a f } := fun q => absurd (congrArg sees (registerFrom_det q D none (str "p") (str "x") (s0))) (by decide +kernel)
theorem from_wrong3 : ¬Law { fns with registerFrom := fun W e a f s => let r := registerFrom_ W e a f s; if r.1 < 0 then registerFrom_ W none a f { r.2 with exc := none } else r } := fun q => absurd (congrArg sees (registerFrom_det q (B containsBad) (some (.mod 3)) (str "p") (str "x") (s0))) (by decide +kernel)
theorem from_wrong4 : ¬Law { fns with registerFrom := fun W e a f s => match e with | none => (match W.call (.join a f) s with | (some o, s) => register_ W o o (add_ W false o s).2.2 | (none, s) => (-1, s)) | e => registerFrom_ W e a f s } := fun q => absurd (congrArg sees (registerFrom_det q D none (str "p") (str "x") (s0))) (by decide +kernel)
/-! ### _PyImport_ClearLazySubmodule(): the child is never bound, always bound, goes while it is being imported, goes while the parent is being imported, a failure of `__spec__` is one of the function -/
def pc : Dict := [M 3 "p", M 5 "p.c"]
theorem clear_wrong1 : ¬Law { fns with clear := fun W n _ => clear_ W n 0 } := fun q => absurd (congrArg sees (clear_det q D (str "p.c") 1 (s0 pc))) (by decide +kernel)
theorem clear_wrong2 : ¬Law { fns with clear := fun W n _ => clear_ W n 1 } := fun q => absurd (congrArg sees (clear_det q D (str "p.c") 0 (s0 pc))) (by decide +kernel)
theorem clear_wrong3 : ¬Law { fns with clear := fun W => clear_ { W with num := fun k s => match k with | .isInitializing _ => (0, s) | k => W.num k s } } := fun q => absurd (congrArg sees (clear_det q D (str "p.c") 0 (s0 [M 3 "p", M 4 "p.c"]))) (by decide +kernel)
theorem clear_wrong4 : ¬Law { fns with clear := fun W n b s => clear_ { W with num := fun k s => match k with | .isInitializing _ => (0, s) | k => W.num k s } n b s } := fun q => absurd (congrArg sees (clear_det q D (str "p.c") 0 (s0 [M 4 "p", M 5 "p.c"]))) (by decide +kernel)
theorem clear_wrong5 : ¬Law { fns with clear := fun W => clear_ { W with isException := fun _ => false } } := fun q => absurd (congrArg sees (clear_det q (B initBad) (str "p.c") 0 (s0 pc))) (by decide +kernel)
/-! ### lazy_submodule_matches(): always, never, the other way round -/
theorem matches_wrong1 : ¬Law { fns with matches' := fun _ _ => 1 } := fun q => absurd (matches_det q (0 : Nat) 1) (by decide +kernel)
theorem matches_wrong2 : ¬Law { fns with matches' := fun _ _ => 0 } := fun q => absurd (matches_det q (0 : Nat) 0) (by decide +kernel)
theorem matches_wrong3 : ¬Law { fns with matches' := fun a b => if a = b then 0 else 1 } := fun q => absurd (matches_det q (0 : Nat) 0) (by decide +kernel)
/-! ### _PyImport_TryLoadLazySubmodule(): *recheck_dict is always 1, the child is not bound, it stays pending, it is bound while it is being imported, None is bound, the exception of the import is lost, an active declaration is not told from another one -/
theorem try_wrong1 : ¬Law { fns with tryLoad := fun W m a b s => let r := tryLoad_ W m a b s; (r.1, 1, r.2.2) } := fun q => absurd (congrArg sees2 (tryLoad_det q D (.mod 5) (str "c") 0 (s0))) (by decide +kernel)
theorem try_wrong2 : ¬Law { fns with tryLoad := fun W => tryLoad_ { W with num := fun k s => match k with | .setItem .. => (0, s) | k => W.num k s } } := fun q => absurd (congrArg sees2 (tryLoad_det q D (.mod 3) (str "c") 0 (s0 pc))) (by decide +kernel)
theorem try_wrong3 : ¬Law { fns with tryLoad := fun W => tryLoad_ { W with num := fun k s => match k with | .pop .. => (0, s) | k => W.num k s } } := fun q => absurd (congrArg sees2 (tryLoad_det q D (.mod 3) (str "c") 0 (s0 pc))) (by decide +kernel)
theorem try_wrong4 : ¬Law { fns with tryLoad := fun W => tryLoad_ { W with num := fun k s => match k with | .isInitializing .. => (0, s) | k => W.num k s } } := fun q => absurd (congrArg sees2 (tryLoad_det q D (.mod 3) (str "c") 0 (s0 [M 3 "p", M 4 "p.c"]))) (by decide +kernel)
theorem try_wrong5 : ¬Law { fns with tryLoad := fun W m a b s => let r := tryLoad_ W m a b s; if r.1 = none ∧ r.2.2.exc = none ∧ r.2.1 = 1 then (some W.nothing, 1, (W.num (.setItem (W.dict m) a W.nothing) r.2.2).2) else r } := fun q => absurd (congrArg sees2 (tryLoad_det q D (.mod 3) (str "d") 0 (s0))) (by decide +kernel)
theorem try_wrong6 : ¬Law { fns with tryLoad := fun W m a b s => let r := tryLoad_ W m a b s; if r.1 = none then (r.1, r.2.1, { r.2.2 with exc := none }) else r } := fun q => absurd (congrArg sees2 (tryLoad_det q D (.mod 3) (str "c") 0 (s0))) (by decide +kernel)
/-- With `__getattr__` in the module, a declaration that is not active is left to importlib, and one that is active is used. -/
theorem try_wrong7 : ¬Law { fns with tryLoad := fun W => tryLoad_ { W with isActive := fun _ _ => true } } := fun q => absurd (congrArg sees2 (tryLoad_det q D (.mod 3) (str "c") 0 (s0 [M 3 "p"] (p0.set 3 [(nm (cs "__name__"), str "p"), (nm (cs "__getattr__"), .yes)])))) (by decide +kernel)
/-! ### _PyImport_LazyImportModuleLevelObject(): an exception for a level below 0 with another text, a lazy import in a function, the filter is asked with the name first, an import that it refuses is lazy, a str as fromlist is NULL, the names of the fromlist are pending with the lazy object, the import of a name that is no str -/
theorem lazy_wrong1 : ¬Law { fns with lazyImport := fun W n b g l f i s => if i < 0 then (none, W.eff (.error .valueError (cs "level must be > 0")) s) else lazyImport_ W n b g l f i s } := fun q => absurd (congrArg sees (lazyImport_det q D (str "p") .none (.dict 1) none none (-1) (s0))) (by decide +kernel)
theorem lazy_wrong2 : ¬Law { fns with lazyImport := fun W => lazyImport_ { W with localsOf := W.globalsOf } } := fun q => absurd (congrArg sees (lazyImport_det q D (str "q") .none (.dict 1) none none 0 (s0 (top := some false)))) (by decide +kernel)
theorem lazy_wrong3 : ¬Law { fns with lazyImport := fun W => lazyImport_ { W with call := fun k s => match k with | .vector f [a, b, c] => W.call (.vector f [b, a, c]) s | k => W.call k s } } := fun q => absurd (congrArg sees (lazyImport_det q D (str "q") .none (.dict 1) none none 0 (s0 (decision := some .yes)))) (by decide +kernel)
theorem lazy_wrong4 : ¬Law { fns with lazyImport := fun W => lazyImport_ { W with num := fun k s => match k with | .isTrue _ => (1, s) | k => W.num k s } } := fun q => absurd (congrArg sees (lazyImport_det q D (str "q") .none (.dict 1) none none 0 (s0 (decision := some .no)))) (by decide +kernel)
theorem lazy_wrong5 : ¬Law { fns with lazyImport := fun W n b g l f => lazyImport_ W n b g l (match f with | some x => if W.isStr x = true then none else f | none => none) } := fun q => absurd (congrArg sees (lazyImport_det q D (str "q") .none (.dict 1) none (some (str "e")) 0 (s0))) (by decide +kernel)
theorem lazy_wrong6 : ¬Law { fns with lazyImport := fun W n b g l f i s => let r := lazyImport_ W n b g l f i s; match r.1 with | some o => (some o, (register_ W n o r.2).2) | none => r } := fun q => absurd (congrArg sees (lazyImport_det q D (str "q.e") .none (.dict 1) none (some (.tuple [.inl (nm (cs "x"))])) 0 (s0))) (by decide +kernel)
/-- The type of the item that is no str is named for the last one, and the names in front of it are registered. -/
theorem lazy_wrong7 : ¬Law { fns with lazyImport := fun W n b g l f i s => let r := lazyImport_ W n b g l f i s; if r.1 = none ∧ (f.bind W.items).isSome then (none, { (registerFrom_ W none n n s).2 with exc := r.2.exc }) else r } := fun q => absurd (congrArg sees (lazyImport_det q D (str "q") .none (.dict 1) none (some (.tuple [.inl (nm (cs "x")), .inr (nm (cs "int"))])) 0 (s0))) (by decide +kernel)
/-! ### _imp._set_lazy_attributes(): the child is bound, the name stays in sys.lazy_modules, a failure there is not seen, the module is the result -/
theorem set_wrong1 : ¬Law { fns with setAttributes := fun W _ _ n s => let d := W.num (.discardLazy n) s; let c := clear_ W n 1 d.2; (if c.1 < 0 then none else some W.nothing, c.2) } := fun q => absurd (congrArg sees (setAttributes_det q D .none .none (str "p.c") (s0 pc))) (by decide +kernel)
theorem set_wrong2 : ¬Law { fns with setAttributes := fun W _ _ n s => let c := clear_ W n 0 s; (if c.1 < 0 then none else some W.nothing, c.2) } := fun q => absurd (congrArg sees (setAttributes_det q D .none .none (str "p.c") (s0 pc))) (by decide +kernel)
theorem set_wrong3 : ¬Law { fns with setAttributes := fun W _ _ n s => let c := clear_ W n 0 (W.num (.discardLazy n) s).2; (if c.1 < 0 then none else some W.nothing, c.2) } := fun q => absurd (congrArg sees (setAttributes_det q (B discardBad) .none .none (str "p.c") (s0 pc))) (by decide +kernel)
theorem set_wrong4 : ¬Law { fns with setAttributes := fun W a m n s => let r := setAttributes_ W a m n s; (r.1.map fun _ => m, r.2) } := fun q => absurd (congrArg sees (setAttributes_det q D .none (.mod 5) (str "p.c") (s0 pc))) (by decide +kernel)
end PyLean.CoreLibs.Ilz.Wrong

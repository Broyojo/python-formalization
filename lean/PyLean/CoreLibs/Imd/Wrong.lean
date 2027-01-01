import PyLean.CoreLibs.Imd.Proofs

/-! Functions that the laws of Imd refuse, each with one change: one call in a small world shows another answer than the law leaves. -/

namespace PyLean.CoreLibs.Imd.Wrong
open PyLean.CoreLibs.Flp (T cs)

deriving instance DecidableEq for St
deriving instance DecidableEq for Res
abbrev O0 := List Int
abbrev S0 := List O0
def tx (t : T) : O0 := (t.length : Int) :: t.map fun c => (c.toNat : Int)
def code : Call O0 → O0
  | .newDict => [10] | .newSet => [11] | .str t => 12 :: tx t | .newModule n => 13 :: n | .weakref o => 14 :: o | .encode o a b => 15 :: o ++ tx a ++ tx b | .method o n a => 16 :: o ++ tx n ++ a
def codeN : Num O0 → O0
  | .setItem m k v => 20 :: m ++ k ++ v | .setItemString m k v => 21 :: m ++ tx k ++ v | .dictPop m k => 22 :: m ++ k | .delItem m k => 23 :: m ++ k | .isInitializing s => 24 :: s.getD [-1]
def codeO : Opt O0 → O0
  | .getItem m k => 30 :: m ++ k | .getAttr o k => 31 :: o ++ tx k
def codeE : Eff O0 → O0
  | .lock => [40] | .unlock => [41] | .fputs t => 42 :: tx t | .fprintf f w t => 43 :: w :: tx f ++ tx t | .trim => [44] | .drop o => 45 :: o | .setContext a b => 46 :: a ++ b
/-- The state is what was called; the calls with the number `bad` fail with the exception [99, bad], which is a KeyError for 23. `found` is what the look-ups give: a module starts with 7. None is [0]. init: `__spec__._initializing` is true. -/
def W0 (bad : Int) (found : Option O0 := some [7]) (init : Bool := false) (dict : Bool := true) : World O0 S0 where
  nothing := [0]
  call c s := if (code c).head? = some bad then (none, { s with exc := some [99, bad] }) else (some (code c), { s with out := s.out ++ [code c] })
  num c s := if (codeN c).head? = some bad then (-1, { s with exc := some [99, bad] }) else ((if (codeN c).head? = some 24 ∧ init = true then 1 else 0), { s with out := s.out ++ [codeN c] })
  opt c s := if (codeO c).head? = some bad then (-1, none, { s with exc := some [99, bad] }) else match c with
    | .getItem _ _ => (if found.isSome then 1 else 0, found, { s with out := s.out ++ [codeO c] })
    | .getAttr _ _ => (1, some [8], { s with out := s.out ++ [codeO c] })
  eff c s := { s with out := s.out ++ [codeE c] }
  isModule o := o.head? = some 7
  dictExact _ := dict
  isKeyError o := o = [99, 23]
  target o s := if bad = 50 then none else some o
  bytes o := (o.map fun _ => 'b')
  ident := 1234
  error _ t := 98 :: tx t
def s0 : St O0 S0 := ⟨none, some [5], none, none, [6], 0, 1, 2, 0, []⟩
def G := W0 0
def nm : O0 := [9]
/-- Ordinary calls -/
theorem get_use : getModule_ G nm s0 = .val (some [7]) { s0 with out := [[30, 5, 9], 31 :: 7 :: tx (cs "__spec__"), [24, 8], [30, 5, 9]] } ∧ getModule_ (W0 0 none) nm s0 = .val none { s0 with out := [[30, 5, 9]] } := by decide +kernel
theorem add_use : addObject_ G nm s0 = .val (some [14, 7]) { s0 with out := [[30, 5, 9], [14, 7], [45, 7]] } ∧ addModule_ (W0 0 none) nm s0 = .val (some [13, 9]) { s0 with out := [[30, 5, 9], [13, 9], [20, 5, 9, 13, 9]] } := by decide +kernel
theorem remove_use : remove_ G nm { s0 with exc := some [1] } = .val () { s0 with exc := some [1], out := [[22, 5, 9]] } := by decide +kernel

/-! ### The lock: nothing, twice, the other call; the old thread, 0, the lock is taken -/
theorem acquire_wrong1 : ¬Law { fns with acquire := fun _ s => s } := fun q => absurd (q.acquire G s0) (by decide +kernel)
theorem acquire_wrong2 : ¬Law { fns with acquire := fun W s => W.eff .lock (W.eff .lock s) } := fun q => absurd (q.acquire G s0) (by decide +kernel)
theorem acquire_wrong3 : ¬Law { fns with acquire := fun W => W.eff .unlock } := fun q => absurd (q.acquire G s0) (by decide +kernel)
theorem release_wrong1 : ¬Law { fns with release := fun _ s => s } := fun q => absurd (q.release G s0) (by decide +kernel)
theorem release_wrong2 : ¬Law { fns with release := fun W s => W.eff .unlock (W.eff .unlock s) } := fun q => absurd (q.release G s0) (by decide +kernel)
theorem release_wrong3 : ¬Law { fns with release := fun W => W.eff .lock } := fun q => absurd (q.release G s0) (by decide +kernel)
theorem reinit_wrong1 : ¬Law { fns with reinit := fun _ s => s } := fun q => absurd (q.reinit G s0) (by decide +kernel)
theorem reinit_wrong2 : ¬Law { fns with reinit := fun _ s => { s with lockThread := 0 } } := fun q => absurd (q.reinit G s0) (by decide +kernel)
theorem reinit_wrong3 : ¬Law { fns with reinit := fun W s => { W.eff .lock s with lockThread := W.ident } } := fun q => absurd (q.reinit G s0) (by decide +kernel)
/-! ### _PyImport_InitModules(): the dict is not kept, the old one stays after a failure, a set -/
theorem initModules_wrong1 : ¬Law { fns with initModules := fun W s => W.call .newDict s } := fun q => absurd (initModules_det q G s0) (by decide +kernel)
theorem initModules_wrong2 : ¬Law { fns with initModules := fun W s => match W.call .newDict s with | (none, s) => (none, s) | (some d, s) => (some d, { s with modules := some d }) } := fun q => absurd (initModules_det q (W0 10) s0) (by decide +kernel)
theorem initModules_wrong3 : ¬Law { fns with initModules := fun W s => let c := W.call .newSet s; (c.1, { c.2 with modules := c.1 }) } := fun q => absurd (initModules_det q G s0) (by decide +kernel)
/-! ### _PyImport_GetModules(): always NULL, None for NULL, an exception for NULL; _PyImport_GetModulesRef(): NULL before the start, without the lock, the lock is kept -/
theorem getModules_wrong1 : ¬Law { fns with getModules := fun _ s => (none, s) } := fun q => absurd (q.getModules G s0) (by decide +kernel)
theorem getModules_wrong2 : ¬Law { fns with getModules := fun W s => (some (s.modules.getD W.nothing), s) } := fun q => absurd (q.getModules G { s0 with modules := none }) (by decide +kernel)
theorem getModules_wrong3 : ¬Law { fns with getModules := fun W s => (s.modules, if s.modules.isNone then { s with exc := some (W.error .runtimeError (cs "unable to get sys.modules")) } else s) } := fun q => absurd (q.getModules G { s0 with modules := none }) (by decide +kernel)
theorem modulesRef_wrong1 : ¬Law { fns with modulesRef := fun W s => let t := W.eff .lock s; (t.modules, W.eff .unlock t) } := fun q => absurd (modulesRef_det q G { s0 with modules := none }) (by decide +kernel)
theorem modulesRef_wrong2 : ¬Law { fns with modulesRef := fun W s => (some (s.modules.getD W.nothing), s) } := fun q => absurd (modulesRef_det q G s0) (by decide +kernel)
theorem modulesRef_wrong3 : ¬Law { fns with modulesRef := fun W s => let t := W.eff .lock s; (some (t.modules.getD W.nothing), t) } := fun q => absurd (modulesRef_det q G s0) (by decide +kernel)
/-! ### _PyImport_ClearModules(): nothing, the lazy modules go too, an exception is dropped -/
theorem clearModules_wrong1 : ¬Law { fns with clearModules := fun _ s => s } := fun q => absurd (q.clearModules G s0 (by decide)) (by decide +kernel)
theorem clearModules_wrong2 : ¬Law { fns with clearModules := fun _ s => { s with modules := none, lazyModules := none } } := fun q => absurd (q.clearModules G { s0 with lazyModules := some [3] } (by decide)) (by decide +kernel)
theorem clearModules_wrong3 : ¬Law { fns with clearModules := fun _ s => { s with modules := none, exc := none } } := fun q => absurd (q.clearModules G { s0 with exc := some [1] } (by decide)) (by decide +kernel)
/-! ### get_modules_dict(): never fatal, another text, NULL without an exception; PyImport_GetModuleDict(): a RuntimeError, NULL, always NULL -/
theorem getDict_wrong1 : ¬Law { fns with getDict := fun W _ => getDict_ W false } := fun q => absurd (getDict_det q G true { s0 with modules := none }) (by decide +kernel)
theorem getDict_wrong2 : ¬Law { fns with getDict := fun W => getDict_ { W with error := fun c _ => W.error c (cs "no sys.modules") } } := fun q => absurd (getDict_det q G false { s0 with modules := none }) (by decide +kernel)
theorem getDict_wrong3 : ¬Law { fns with getDict := fun _ _ s => .val s.modules s } := fun q => absurd (getDict_det q G false { s0 with modules := none }) (by decide +kernel)
theorem moduleDict_wrong1 : ¬Law { fns with moduleDict := fun W => getDict_ W false } := fun q => absurd (moduleDict_det q G { s0 with modules := none }) (by decide +kernel)
theorem moduleDict_wrong2 : ¬Law { fns with moduleDict := fun _ s => .val s.modules s } := fun q => absurd (moduleDict_det q G { s0 with modules := none }) (by decide +kernel)
theorem moduleDict_wrong3 : ¬Law { fns with moduleDict := fun _ s => .val none s } := fun q => absurd (moduleDict_det q G s0) (by decide +kernel)
/-! ### _PyImport_SetModule(), _PyImport_SetModuleString(): a failure is not looked at, None is stored, -1 without a dict -/
theorem setModule_wrong1 : ¬Law { fns with setModule := fun W n m s => match setModule_ W n m s with | .val _ s => .val 0 s | r => r } := fun q => absurd (setModule_det q (W0 20) nm [7] s0) (by decide +kernel)
theorem setModule_wrong2 : ¬Law { fns with setModule := fun W n _ => setModule_ W n W.nothing } := fun q => absurd (setModule_det q G nm [7] s0) (by decide +kernel)
theorem setModule_wrong3 : ¬Law { fns with setModule := fun W n m s => match setModule_ W n m s with | .fatal _ _ s => .val (-1) s | r => r } := fun q => absurd (setModule_det q G nm [7] { s0 with modules := none }) (by decide +kernel)
theorem setModuleString_wrong1 : ¬Law { fns with setModuleString := fun W n m s => match setModuleString_ W n m s with | .val _ s => .val 0 s | r => r } := fun q => absurd (setModuleString_det q (W0 21) (cs "a") [7] s0) (by decide +kernel)
theorem setModuleString_wrong2 : ¬Law { fns with setModuleString := fun W n _ => setModuleString_ W n W.nothing } := fun q => absurd (setModuleString_det q G (cs "a") [7] s0) (by decide +kernel)
theorem setModuleString_wrong3 : ¬Law { fns with setModuleString := fun W n m s => match setModuleString_ W n m s with | .fatal _ _ s => .val (-1) s | r => r } := fun q => absurd (setModuleString_det q G (cs "a") [7] { s0 with modules := none }) (by decide +kernel)
/-! ### The lazy modules: the set is not kept, the result is the dict, a failure of the dict ends it; only one goes, nothing, sys.modules goes too -/
theorem initLazy_wrong1 : ¬Law { fns with initLazy := fun W s => let r := initLazy_ W s; (r.1, { r.2 with lazyModules := none }) } := fun q => absurd (q.initLazy G s0) (by decide +kernel)
theorem initLazy_wrong2 : ¬Law { fns with initLazy := fun W s => let r := initLazy_ W s; (r.2.lazyPending, r.2) } := fun q => absurd (q.initLazy G s0) (by decide +kernel)
theorem initLazy_wrong3 : ¬Law { fns with initLazy := fun W s => match W.call .newDict s with | (none, s) => (none, s) | _ => initLazy_ W s } := fun q => absurd (q.initLazy (W0 10) s0) (by decide +kernel)
theorem clearLazy_wrong1 : ¬Law { fns with clearLazy := fun _ s => { s with lazyModules := none } } := fun q => absurd (q.clearLazy G { s0 with lazyPending := some [3] }) (by decide +kernel)
theorem clearLazy_wrong2 : ¬Law { fns with clearLazy := fun _ s => s } := fun q => absurd (q.clearLazy G { s0 with lazyPending := some [3] }) (by decide +kernel)
theorem clearLazy_wrong3 : ¬Law { fns with clearLazy := fun _ s => { s with lazyModules := none, lazyPending := none, modules := none } } := fun q => absurd (q.clearLazy G s0) (by decide +kernel)
/-! ### get_importtime_name(): 'strict', the exception of the encoding stays, the one of before is lost -/
theorem timeName_wrong1 : ¬Law { fns with timeName := fun W => timeName_ { W with call := fun c => match c with | .encode o a _ => W.call (.encode o a (cs "strict")) | c => W.call c } } := fun q => absurd (timeName_det q G nm s0) (by decide +kernel)
theorem timeName_wrong2 : ¬Law { fns with timeName := fun W n => W.call (.encode n (cs "utf-8") (cs "backslashreplace")) } := fun q => absurd (timeName_det q (W0 15) nm s0) (by decide +kernel)
theorem timeName_wrong3 : ¬Law { fns with timeName := fun W n s => let r := timeName_ W n s; (r.1, { r.2 with exc := none }) } := fun q => absurd (timeName_det q G nm { s0 with exc := some [1] }) (by decide +kernel)
/-! ### import_ensure_initialized(): it does not wait, a failure of waiting is not looked at, 0 after waiting, no line, the header comes each time, `_initializing` is asked of the module -/
theorem ensure_wrong1 : ¬Law { fns with ensure := fun W m n s => let r := ensureRc_ W m s; if r.1 < 0 then r else done_ W r.1 n r.2 } := fun q => absurd (ensure_det q (W0 0 (init := true)) [7] nm s0) (by decide +kernel)
theorem ensure_wrong2 : ¬Law { fns with ensure := fun W m n s => let r := ensure_ W m n s; (max 0 r.1, r.2) } := fun q => absurd (ensure_det q (W0 16 (init := true)) [7] nm s0) (by decide +kernel)
theorem ensure_wrong3 : ¬Law { fns with ensure := fun W m n s => let r := ensure_ W m n s; (min 0 r.1, r.2) } := fun q => absurd (ensure_det q (W0 0 (init := true)) [7] nm s0) (by decide +kernel)
theorem ensure_wrong4 : ¬Law { fns with ensure := fun W m n s => let r := ensure_ W m n { s with importTime := 0 }; (r.1, { r.2 with importTime := s.importTime }) } := fun q => absurd (ensure_det q G [7] nm { s0 with importTime := 2 }) (by decide +kernel)
theorem ensure_wrong5 : ¬Law { fns with ensure := fun W m n s => ensure_ W m n { s with header := 1 } } := fun q => absurd (ensure_det q G [7] nm { s0 with importTime := 2, header := 0 }) (by decide +kernel)
theorem ensure_wrong6 : ¬Law { fns with ensure := fun W m => ensure_ { W with num := fun c => match c with | .isInitializing _ => W.num (.isInitializing (some m)) | c => W.num c } m } := fun q => absurd (ensure_det q G [7] nm s0) (by decide +kernel)
/-! ### PyImport_GetModule(): no second look, None is NULL, the frames are not removed, it does not wait, the new module is the result -/
theorem getModule_wrong1 : ¬Law { fns with getModule := fun W n s => match lookup_ W n s with
    | .val (some m) s => if m = W.nothing then .val (some m) s else let r := ensure_ W m n s; if r.1 < 0 then .val none (W.eff .trim r.2) else .val (some m) r.2
    | r => r } := fun q => absurd (getModule_det q G nm s0) (by decide +kernel)
theorem getModule_wrong2 : ¬Law { fns with getModule := fun W n s => match getModule_ W n s with | .val c s => .val (if c = some W.nothing then none else c) s | r => r } := fun q => absurd (getModule_det q (W0 0 (some [0])) nm s0) (by decide +kernel)
theorem getModule_wrong3 : ¬Law { fns with getModule := fun W => getModule_ { W with eff := fun c s => match c with | .trim => s | c => W.eff c s } } := fun q => absurd (getModule_det q (W0 31) nm s0) (by decide +kernel)
theorem getModule_wrong4 : ¬Law { fns with getModule := fun W => lookup_ W } := fun q => absurd (getModule_det q G nm s0) (by decide +kernel)
theorem getModule_wrong5 : ¬Law { fns with getModule := fun W => getModule_ { W with num := fun c s => (0, (W.num c s).2) } } := fun q => absurd (getModule_det q (W0 24) nm s0) (by decide +kernel)
/-! ### import_add_module_lock_held(): each object that is there is taken, a module is always made, the new one is not stored, a failure of the store is not looked at -/
theorem addHeld_wrong1 : ¬Law { fns with addHeld := fun W => addHeld_ { W with isModule := fun _ => true } } := fun q => absurd (addHeld_det q (W0 0 (some [1])) [5] nm s0) (by decide +kernel)
theorem addHeld_wrong2 : ¬Law { fns with addHeld := fun W => addHeld_ { W with isModule := fun _ => false } } := fun q => absurd (addHeld_det q G [5] nm s0) (by decide +kernel)
theorem addHeld_wrong3 : ¬Law { fns with addHeld := fun W => addHeld_ { W with num := fun _ s => (0, s) } } := fun q => absurd (addHeld_det q (W0 0 none) [5] nm s0) (by decide +kernel)
theorem addHeld_wrong4 : ¬Law { fns with addHeld := fun W => addHeld_ { W with num := fun c s => (0, (W.num c s).2) } } := fun q => absurd (addHeld_det q (W0 20 none) [5] nm s0) (by decide +kernel)
/-! ### import_add_module(): fatal without a dict, another text, NULL for None; PyImport_AddModuleRef(): another name, the weak reference too, a failure of the str is not looked at -/
theorem addModule_wrong1 : ¬Law { fns with addModule := fun W n s => match getDict_ W true s with | .val (some d) s => let r := addHeld_ W d n s; .val r.1 r.2 | r => r } := fun q => absurd (addModule_det q G nm { s0 with modules := none }) (by decide +kernel)
theorem addModule_wrong2 : ¬Law { fns with addModule := fun W => addModule_ { W with error := fun c _ => W.error c (cs "no sys.modules") } } := fun q => absurd (addModule_det q G nm { s0 with modules := none }) (by decide +kernel)
theorem addModule_wrong3 : ¬Law { fns with addModule := fun W => lookup_ W } := fun q => absurd (addModule_det q (W0 0 none) nm s0) (by decide +kernel)
theorem addRef_wrong1 : ¬Law { fns with addRef := fun W n => addRef_ W (n ++ n) } := fun q => absurd (addRef_det q G (cs "a") s0) (by decide +kernel)
theorem addRef_wrong2 : ¬Law { fns with addRef := fun W => addString_ W } := fun q => absurd (addRef_det q G (cs "a") s0) (by decide +kernel)
theorem addRef_wrong3 : ¬Law { fns with addRef := fun W n s => match W.call (.str n) s with | (none, s) => addModule_ W W.nothing s | (some o, s) => addModule_ W o s } := fun q => absurd (addRef_det q (W0 12) (cs "a") s0) (by decide +kernel)
/-! ### PyImport_AddModuleObject(): the module without a look whether it lives, no exception for a dead one, another text, a failure of the weak reference is not looked at; PyImport_AddModule(): as PyImport_AddModuleRef(), another name, None for a failure -/
theorem addObject_wrong1 : ¬Law { fns with addObject := fun W => addModule_ W } := fun q => absurd (addObject_det q G nm s0) (by decide +kernel)
theorem addObject_wrong2 : ¬Law { fns with addObject := fun W n s => match addModule_ W n s with
    | .val (some m) s => let w := W.call (.weakref m) s; let u := W.eff (.drop m) w.2; .val (w.1.bind fun r => W.target r u) u
    | r => r } := fun q => absurd (addObject_det q (W0 50) nm s0) (by decide +kernel)
theorem addObject_wrong3 : ¬Law { fns with addObject := fun W => addObject_ { W with error := fun c _ => W.error c (cs "the module is gone") } } := fun q => absurd (addObject_det q (W0 50) nm s0) (by decide +kernel)
theorem addObject_wrong4 : ¬Law { fns with addObject := fun W => addObject_ { W with call := fun c s => match c, W.call c s with | .weakref m, (none, s) => (some m, s) | _, r => r } } := fun q => absurd (addObject_det q (W0 14) nm s0) (by decide +kernel)
theorem addString_wrong1 : ¬Law { fns with addString := fun W => addRef_ W } := fun q => absurd (addString_det q G (cs "a") s0) (by decide +kernel)
theorem addString_wrong2 : ¬Law { fns with addString := fun W n => addString_ W (n ++ n) } := fun q => absurd (addString_det q G (cs "a") s0) (by decide +kernel)
theorem addString_wrong3 : ¬Law { fns with addString := fun W n s => match addString_ W n s with | .val none s => .val (some W.nothing) s | r => r } := fun q => absurd (addString_det q (W0 12) (cs "a") s0) (by decide +kernel)
/-! ### remove_module(): the exception of before is lost, a KeyError of a mapping comes out, each exception is dropped, a failure takes the place of the old exception without a context, a mapping gets dict.pop() -/
theorem remove_wrong1 : ¬Law { fns with remove := fun W n s => remove_ W n { s with exc := none } } := fun q => absurd (remove_det q G nm { s0 with exc := some [1] }) (by decide +kernel)
theorem remove_wrong2 : ¬Law { fns with remove := fun W => remove_ { W with isKeyError := fun _ => false } } := fun q => absurd (remove_det q (W0 23 (dict := false)) nm s0) (by decide +kernel)
theorem remove_wrong3 : ¬Law { fns with remove := fun W n s => match remove_ W n s with | .val _ t => .val () { t with exc := s.exc } | r => r } := fun q => absurd (remove_det q (W0 22) nm s0) (by decide +kernel)
theorem remove_wrong4 : ¬Law { fns with remove := fun W => remove_ { W with eff := fun c s => match c with | .setContext _ _ => s | c => W.eff c s } } := fun q => absurd (remove_det q (W0 22) nm { s0 with exc := some [1] }) (by decide +kernel)
theorem remove_wrong5 : ¬Law { fns with remove := fun W => remove_ { W with dictExact := fun _ => true } } := fun q => absurd (remove_det q (W0 0 (dict := false)) nm s0) (by decide +kernel)
end PyLean.CoreLibs.Imd.Wrong

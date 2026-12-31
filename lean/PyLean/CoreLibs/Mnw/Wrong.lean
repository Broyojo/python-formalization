import PyLean.CoreLibs.Mnw.Use

/-! Functions that the laws of Mnw refuse, each with one change: one call in the world W0 shows another answer than the law leaves. -/

namespace PyLean.CoreLibs.Mnw.Wrong
open PyLean.CoreLibs.Flp (Exc T cs)

/-- Calls of the outside: a number for the function, and what it was called with -/
abbrev L := List (Nat × List Nat)
abbrev R := St Nat L
def note (a : Nat) (l : List Nat) (s : R) : R := { s with out := s.out ++ [(a, l)] }
def ok {O S : Type} (i v : Nat) : Op O S (Nat × Nat) := fun s => (.ok (i, v), s)
/-- The objects are numbers: 1 the type `module`, 9 a spec without a name, 20 no module, 30 a name, 40 a dict, 41 a lazy import, 100 to 102 modules. Definitions 50 to 54, arrays 90 to 97, create functions 1 (a module), 2 (no module), 3 (nothing), 4 (an exception), 5 (both). -/
def W0 : World Nat L where
  isModule o := decide (100 ≤ o)
  moduleType := 1
  defs p := match p with
    | 50 => { name := 60, doc := 61, size := 2, methods := 62, traverse := 71, clear := 72, free := 70 }
    | 51 => { name := 60, doc := 61, size := 3, slots := 80, free := 70 }
    | 52 => { name := 60, size := -1, slots := 81 }
    | 53 => { name := 60, size := 1000 }
    | _ => { name := 63, size := -1 }
  initialized := true
  isMain := false
  ownGil := true
  text _ := cs "m"
  fromString p s := if p = 63 then (.error (.out 1), s) else (.ok p, s)
  getName o s := if o = 9 then (.error (.out 2), note 1 [o] s) else (.ok 30, note 1 [o] s)
  asUTF8 _ := .ok (cs "m")
  checkApi _ v s := if v = 5 then (.error (.out 3), s) else (.ok (), note 2 [v.toNat] s)
  steps x _ := match x with
    | .legacy 51 => [ok 86 2, ok 101 61, ok 110 51]
    | .legacy 52 => [ok 86 2]
    | .legacy _ => [ok 110 7]
    | .array 90 => [ok 109 1, ok 86 2, ok 85 11, ok 102 4, ok 101 61, ok 103 62, ok 110 7, ok 104 71]
    | .array 91 => [ok 86 2, ok 101 61]
    | .array 92 => [ok 109 1, ok 101 61]
    | .array 93 => [ok 109 1, ok 86 2, ok 85 11, ok 85 12]
    | .array 94 => [ok 109 1, ok 86 2, ok 84 2, ok 85 11]
    | .array 95 => [ok 109 1, ok 86 2, ok 84 5]
    | .array 96 => [ok 109 1, ok 86 2, ok 84 3]
    | .array 97 => [ok 109 0, ok 86 2]
    | .array 98 => [ok 109 1, ok 86 2, ok 84 1, ok 102 4]
    | .array 99 => [ok 109 1, ok 86 2, ok 84 2, ok 110 7]
    | _ => [ok 109 1, ok 86 2, fun s => (.error (.out 4), s)]
  abi p _ s := if p = 0 then (.error (.out 5), s) else (.ok (), note 3 [p] s)
  subinterp _ s := (.error (.out 6), s)
  create f o p s := ((if f = 1 then some 101 else if f = 2 ∨ f = 5 then some 20 else none, if f = 4 ∨ f = 5 then some (.out 7) else none), note 4 [f, o, p] s)
  resolve p s := (p + 5, note 5 [p] s)
  alloc o s := if o = 2 then (.error (.out 8), s) else (.ok 100, note 6 [o] s)
  newDict s := (.ok 40, s)
  initDict m d n s := (.ok (), note 7 [m, d, n] s)
  enough n := decide (n < 100)
  addMethods m n t s := (.ok (), note 8 [m, n, t] s)
  addFunctions m t s := (.ok (), note 9 [m, t] s)
  setDoc m p s := (.ok (), note 10 [m, p] s)
  isLazy o := decide (o = 41)
  visit o s := (if o = 43 then 3 else 0, note 11 [o] s)
  traverse f o s := (if f = 73 then 2 else 0, note 12 [f, o] s)
  freeFn f o s := note 13 [f, o, (s.tracked o).toNat] s
  destroy n s := note 14 [n] s
  clearWeak m s := if (s.mods m).weak = 0 then s else (note 15 [m] s).on m fun r => { r with weak := 0 }
def s0 : R where
  mods m := match m with
    | 100 => { dict := some 45, state := some [1], size := 1, weak := 9 }
    | 101 => { dict := some 42, state := some [1], size := 1, traverse := 71, free := 70, exec := 5, token := 6, tokenIsDef := true, name := some 31, weak := 1 }
    | 102 => { dict := some 43, size := 1, traverse := 73, free := 70, name := none }
    | 103 => { dict := some 43, size := 0, traverse := 73, free := 70 }
    | 104 => { dict := some 43 }
    | _ => {}
  heads d := if d = 51 then ⟨4, 1, true⟩ else ⟨0, if d = 50 then 7 else 2 ^ 31, false⟩
  last := 8
  tag _ := 1
  version _ := 5
  tracked o := decide (o = 101)
  watchers := [0, 0, 3, 0]
  out := []
structure Seen where
  mods : List (Mod Nat)
  heads : List Head
  last : Int
  dicts : List (Nat × Nat)
  tracked : List Bool
  watchers : List Nat
  out : L
  deriving DecidableEq
def st (s : R) : Seen := ⟨[20, 100, 101, 102].map s.mods, [50, 51, 53].map s.heads, s.last, [40, 41, 42, 43].map fun d => (s.tag d, s.version d), [100, 101, 102].map s.tracked, s.watchers, s.out⟩
deriving instance DecidableEq for Except
def obs {α : Type} (y : α × R) : α × Seen := (y.1, st y.2)
theorem differ {α : Type} {a b : α × R} (h : a = b) (n : obs a ≠ obs b) : False := n (congrArg obs h)
theorem differs {a b : R} (h : a = b) (n : st a ≠ st b) : False := n (congrArg st h)

/-! ### PyModuleDef_Init(): a second call gives another index; the last index for the next one; the count of an immortal definition is set; the type is not set -/
theorem defInit_wrong1 : ¬Law { fns with defInit := fun d s => ({ s with heads := s.heads } |> fun s => defInit_ d { s with heads := fun x => if x = d then { s.heads d with index := 0 } else s.heads x }) } := fun q => differ (defInit_det q 51 s0) (by decide +kernel)
theorem defInit_wrong2 : ¬Law { fns with defInit := fun d s => (d, { (defInit_ d s).2 with heads := fun x => if x = d ∧ (s.heads d).index = 0 then { index := s.last, refs := setRefs_ (s.heads d).refs, typed := true } else s.heads x }) } := fun q => differ (defInit_det q 50 s0) (by decide +kernel)
theorem defInit_wrong3 : ¬Law { fns with defInit := fun d s => (d, { (defInit_ d s).2 with heads := fun x => if x = d ∧ (s.heads d).index = 0 then { index := s.last + 1, refs := 1, typed := true } else s.heads x }) } := fun q => differ (defInit_det q 53 s0) (by decide +kernel)
theorem defInit_wrong4 : ¬Law { fns with defInit := fun d s => (d, { (defInit_ d s).2 with heads := fun x => { (defInit_ d s).2.heads x with typed := (s.heads x).typed } }) } := fun q => differ (defInit_det q 50 s0) (by decide +kernel)

/-! ### module_dict_watcher(): each event; each value; never; -1 for the answer -/
theorem dictWatcher_wrong1 : ¬Law { fns with dictWatcher := fun W m d n s => dictWatcher_ W true d n s } := fun q => differ (dictWatcher_det q W0 false 40 (some 41) s0) (by decide +kernel)
theorem dictWatcher_wrong2 : ¬Law { fns with dictWatcher := fun W m d n s => dictWatcher_ { W with isLazy := fun _ => true } m d n s } := fun q => differ (dictWatcher_det q W0 true 40 (some 42) s0) (by decide +kernel)
theorem dictWatcher_wrong3 : ¬Law { fns with dictWatcher := fun W m d n s => (0, s) } := fun q => differ (dictWatcher_det q W0 true 40 (some 41) s0) (by decide +kernel)
theorem dictWatcher_wrong4 : ¬Law { fns with dictWatcher := fun W m d n s => (-1, (dictWatcher_ W m d n s).2) } := fun q => differ (dictWatcher_det q W0 true 40 (some 41) s0) (by decide +kernel)

/-! ### _PyModule_InitModuleDictWatcher(): the first place; a new place at the end; only when the place is free -/
theorem initWatcher_wrong1 : ¬Law { fns with initWatcher := fun f s => (0, { s with watchers := s.watchers.set 0 f }) } := fun q => differ (initWatcher_det q 9 s0) (by decide +kernel)
theorem initWatcher_wrong2 : ¬Law { fns with initWatcher := fun f s => (0, { s with watchers := s.watchers ++ [f] }) } := fun q => differ (initWatcher_det q 9 s0) (by decide +kernel)
theorem initWatcher_wrong3 : ¬Law { fns with initWatcher := fun f s => if s.watchers[2]? = some 0 then initWatcher_ f s else (0, s) } := fun q => differ (initWatcher_det q 9 s0) (by decide +kernel)

/-! ### track_module(): the dict is not watched; the module is not tracked; the other watchers are lost; another watcher -/
theorem trackModule_wrong1 : ¬Law { fns with trackModule := fun m s => { s with tracked := fun x => if x = m then true else s.tracked x } } := fun q => differs (trackModule_det q 102 s0) (by decide +kernel)
theorem trackModule_wrong2 : ¬Law { fns with trackModule := fun m s => { trackModule_ m s with tracked := s.tracked } } := fun q => differs (trackModule_det q 102 s0) (by decide +kernel)
theorem trackModule_wrong3 : ¬Law { fns with trackModule := fun m s => { trackModule_ m s with tag := fun x => if some x = (s.mods m).dict then 4 else s.tag x } } := fun q => differs (trackModule_det q 101 s0) (by decide +kernel)
theorem trackModule_wrong4 : ¬Law { fns with trackModule := fun m s => { trackModule_ m s with tag := fun x => if some x = (s.mods m).dict then s.tag x ||| 2 else s.tag x } } := fun q => differs (trackModule_det q 101 s0) (by decide +kernel)

/-! ### new_module_notrack(): the fields stay as the memory was; tracked already; the type `module` for each type; no dict -/
theorem newNotrack_wrong1 : ¬Law { fns with newNotrack := fun W mt s => match W.alloc mt s with | (.ok m, s) => (match W.newDict s with | (.ok d, s) => (.ok m, s.on m fun r => { r with dict := some d }) | (.error e, s) => (.error (.plain e), s)) | (.error e, s) => (.error (.plain e), s) } := fun q => differ (newNotrack_det q W0 1 s0) (by decide +kernel)
theorem newNotrack_wrong2 : ¬Law { fns with newNotrack := fun W mt s => newModule_ W mt s } := fun q => differ (newNotrack_det q W0 1 s0) (by decide +kernel)
theorem newNotrack_wrong3 : ¬Law { fns with newNotrack := fun W mt s => newNotrack_ W W.moduleType s } := fun q => differ (newNotrack_det q W0 3 s0) (by decide +kernel)
theorem newNotrack_wrong4 : ¬Law { fns with newNotrack := fun W mt s => match newNotrack_ W mt s with | (.ok m, s) => (.ok m, s.on m fun r => { r with dict := none }) | y => y } := fun q => differ (newNotrack_det q W0 1 s0) (by decide +kernel)

/-! ### new_module(): not tracked; the type `module` for each type; no memory is no error -/
theorem newModule_wrong1 : ¬Law { fns with newModule := fun W mt s => newNotrack_ W mt s } := fun q => differ (newModule_det q W0 1 s0) (by decide +kernel)
theorem newModule_wrong2 : ¬Law { fns with newModule := fun W mt s => newModule_ W W.moduleType s } := fun q => differ (newModule_det q W0 3 s0) (by decide +kernel)
theorem newModule_wrong3 : ¬Law { fns with newModule := fun W mt s => match newModule_ W mt s with | (.error _, s) => (.ok mt, s) | y => y } := fun q => differ (newModule_det q W0 2 s0) (by decide +kernel)

/-! ### PyModule_NewObject(): the dict stays empty; not tracked; the module for its name -/
theorem newObject_wrong1 : ¬Law { fns with newObject := fun W n s => newModule_ W W.moduleType s } := fun q => differ (newObject_det q W0 30 s0) (by decide +kernel)
theorem newObject_wrong2 : ¬Law { fns with newObject := fun W n s => match newNotrack_ W W.moduleType s with | (.ok m, s) => (match W.initDict m ((s.mods m).dict.getD m) n s with | (.error e, s) => (.error (.plain e), s) | (.ok (), s) => (.ok m, s)) | y => y } := fun q => differ (newObject_det q W0 30 s0) (by decide +kernel)
theorem newObject_wrong3 : ¬Law { fns with newObject := fun W n s => newObject_ { W with initDict := fun m d _ s => W.initDict m d m s } n s } := fun q => differ (newObject_det q W0 30 s0) (by decide +kernel)

/-! ### PyModule_New(): a name that is no UTF-8 is passed; the name is resolved; the module has no name -/
theorem new_wrong1 : ¬Law { fns with new := fun W n s => match W.fromString n s with | (.error _, s) => newObject_ W W.moduleType s | (.ok o, s) => newObject_ W o s } := fun q => differ (new_det q W0 63 s0) (by decide +kernel)
theorem new_wrong2 : ¬Law { fns with new := fun W n s => new_ W (W.resolve n s).1 (W.resolve n s).2 } := fun q => differ (new_det q W0 60 s0) (by decide +kernel)
theorem new_wrong3 : ¬Law { fns with new := fun W n s => match W.fromString n s with | (.error e, s) => (.error (.plain e), s) | (.ok _, s) => newModule_ W W.moduleType s } := fun q => differ (new_det q W0 60 s0) (by decide +kernel)

/-! ### module_copy_members_from_deflike(): m_size left out; m_clear left out; m_traverse and m_clear in the wrong places; the state is dropped -/
theorem copyMembers_wrong1 : ¬Law { fns with copyMembers := fun m d s => (copyMembers_ m d s).on m fun r => { r with size := (s.mods m).size } } := fun q => differs (copyMembers_det q 101 (W0.defs 50) s0) (by decide +kernel)
theorem copyMembers_wrong2 : ¬Law { fns with copyMembers := fun m d s => (copyMembers_ m d s).on m fun r => { r with clear := (s.mods m).clear } } := fun q => differs (copyMembers_det q 101 (W0.defs 50) s0) (by decide +kernel)
theorem copyMembers_wrong3 : ¬Law { fns with copyMembers := fun m d s => (copyMembers_ m d s).on m fun r => { r with clear := d.traverse, traverse := d.clear } } := fun q => differs (copyMembers_det q 101 (W0.defs 50) s0) (by decide +kernel)
theorem copyMembers_wrong4 : ¬Law { fns with copyMembers := fun m d s => (copyMembers_ m d s).on m fun r => { r with state := none } } := fun q => differs (copyMembers_det q 101 (W0.defs 50) s0) (by decide +kernel)

/-! ### _PyModule_CreateInitialized(): a definition with slots is taken; the definition gets no index; the name is not resolved; the version is not looked at; no state; no doc; a state that is too big is no error; the token is no definition -/
theorem createInitialized_wrong1 : ¬Law { fns with createInitialized := fun W p v s => createInitialized_ { W with defs := fun p => { W.defs p with slots := 0 } } p v s } := fun q => differ (createInitialized_det q W0 51 1013 s0) (by decide +kernel)
theorem createInitialized_wrong2 : ¬Law { fns with createInitialized := fun W p v s => match createInitialized_ W p v s with | (r, t) => (r, { t with heads := s.heads, last := s.last }) } := fun q => differ (createInitialized_det q W0 50 1013 s0) (by decide +kernel)
theorem createInitialized_wrong3 : ¬Law { fns with createInitialized := fun W p v s => createInitialized_ { W with resolve := fun p s => (p, s) } p v s } := fun q => differ (createInitialized_det q W0 50 1013 s0) (by decide +kernel)
theorem createInitialized_wrong4 : ¬Law { fns with createInitialized := fun W p v s => createInitialized_ W p 1013 s } := fun q => differ (createInitialized_det q W0 50 5 s0) (by decide +kernel)
theorem createInitialized_wrong5 : ¬Law { fns with createInitialized := fun W p v s => match createInitialized_ W p v s with | (.ok m, s) => (.ok m, s.on m fun r => { r with state := none }) | y => y } := fun q => differ (createInitialized_det q W0 50 1013 s0) (by decide +kernel)
theorem createInitialized_wrong6 : ¬Law { fns with createInitialized := fun W p v s => createInitialized_ { W with defs := fun p => { W.defs p with doc := 0 } } p v s } := fun q => differ (createInitialized_det q W0 50 1013 s0) (by decide +kernel)
theorem createInitialized_wrong7 : ¬Law { fns with createInitialized := fun W p v s => createInitialized_ { W with enough := fun _ => true } p v s } := fun q => differ (createInitialized_det q W0 53 1013 s0) (by decide +kernel)
theorem createInitialized_wrong8 : ¬Law { fns with createInitialized := fun W p v s => match createInitialized_ W p v s with | (.ok m, s) => (.ok m, s.on m fun r => { r with tokenIsDef := false }) | y => y } := fun q => differ (createInitialized_det q W0 50 1013 s0) (by decide +kernel)

/-! ### PyModule_Create2(): without sys.modules too; its own version for the one of the caller; another text; the index is given before the check -/
theorem create2_wrong1 : ¬Law { fns with create2 := fun W p v s => createInitialized_ W p v s } := fun q => differ (create2_det q { W0 with initialized := false } 50 1013 s0) (by decide +kernel)
theorem create2_wrong2 : ¬Law { fns with create2 := fun W p v s => create2_ W p 1013 s } := fun q => differ (create2_det q W0 50 5 s0) (by decide +kernel)
theorem create2_wrong3 : ¬Law { fns with create2 := fun W p v s => if W.initialized = false then system (cs "import machinery not initialized") s else create2_ W p v s } := fun q => differ (create2_det q { W0 with initialized := false } 50 1013 s0) (by decide +kernel)
theorem create2_wrong4 : ¬Law { fns with create2 := fun W p v s => create2_ W p v (defInit_ p s).2 } := fun q => differ (create2_det q { W0 with initialized := false } 50 1013 s0) (by decide +kernel)

/-! ### module_from_slots_and_spec(): the default for Py_mod_multiple_interpreters is that all are supported; Py_mod_abi may be missing; Py_mod_abi must be there with a definition too; a second Py_mod_exec slot is taken; another token than the definition is taken; a negative m_size is taken as 0; PyABIInfo_Check() is not asked; the exception of a create function that gives an object is lost; the cause of that error is lost; another text when a create function gives nothing and no exception; an object that is no module goes with m_exec; an object that is no module goes with a token; the state of a module that comes back stays; the state is made here; the exec functions run here; the name is asked for twice; a spec without a name is taken; a warning that is an exception is passed; an exception of the iterator ends the slots without an error; the doc is left out -/
theorem fromSlots_wrong1 : ¬Law { fns with fromSlots := fun W a o v p s => fromSlots_ { W with steps := fun x n => ok 86 2 :: W.steps x n } a o v p s } := fun q => differ (fromSlots_det q W0 92 8 1013 none s0 (.inl ⟨by decide, rfl⟩)) (by decide +kernel)
theorem fromSlots_wrong2 : ¬Law { fns with fromSlots := fun W a o v p s => fromSlots_ { W with steps := fun x n => match x with | .array _ => W.steps x n ++ [ok 109 1] | _ => W.steps x n } a o v p s } := fun q => differ (fromSlots_det q W0 91 8 1013 none s0 (.inl ⟨by decide, rfl⟩)) (by decide +kernel)
theorem fromSlots_wrong3 : ¬Law { fns with fromSlots := fun W a o v p s => match p with | some _ => (match W.getName o s with | (.ok _, s) => system (cs "module m does not define Py_mod_abi, which is mandatory for modules defined from slots only.") s | _ => fromSlots_ W a o v p s) | none => fromSlots_ W a o v p s } := fun q => differ (fromSlots_det q W0 0 8 1013 (some 51) s0 (.inr ⟨rfl, by decide⟩)) (by decide +kernel)
theorem fromSlots_wrong4 : ¬Law { fns with fromSlots := fun W a o v p s => fromSlots_ { W with steps := fun x n => match x with | .array 93 => [ok 109 1, ok 86 2, ok 85 12] | _ => W.steps x n } a o v p s } := fun q => differ (fromSlots_det q W0 93 8 1013 none s0 (.inl ⟨by decide, rfl⟩)) (by decide +kernel)
theorem fromSlots_wrong5 : ¬Law { fns with fromSlots := fun W a o v p s => fromSlots_ { W with steps := fun x n => match x with | .legacy 50 => [ok 86 2] | _ => W.steps x n } a o v p s } := fun q => differ (fromSlots_det q W0 0 8 1013 (some 50) s0 (.inr ⟨rfl, by decide⟩)) (by decide +kernel)
theorem fromSlots_wrong6 : ¬Law { fns with fromSlots := fun W a o v p s => fromSlots_ { W with defs := fun d => { W.defs d with size := max 0 (W.defs d).size } } a o v p s } := fun q => differ (fromSlots_det q W0 0 8 1013 (some 52) s0 (.inr ⟨rfl, by decide⟩)) (by decide +kernel)
theorem fromSlots_wrong7 : ¬Law { fns with fromSlots := fun W a o v p s => fromSlots_ { W with abi := fun _ _ s => (.ok (), s) } a o v p s } := fun q => differ (fromSlots_det q W0 97 8 1013 none s0 (.inl ⟨by decide, rfl⟩)) (by decide +kernel)
theorem fromSlots_wrong8 : ¬Law { fns with fromSlots := fun W a o v p s => fromSlots_ { W with create := fun f o p s => match W.create f o p s with | ((some m, _), s) => ((some m, none), s) | y => y } a o v p s } := fun q => differ (fromSlots_det q W0 95 8 1013 none s0 (.inl ⟨by decide, rfl⟩)) (by decide +kernel)
theorem fromSlots_wrong9 : ¬Law { fns with fromSlots := fun W a o v p s => match fromSlots_ W a o v p s with | (.error (.caused e _), s) => (.error (.plain e), s) | y => y } := fun q => differ (fromSlots_det q W0 95 8 1013 none s0 (.inl ⟨by decide, rfl⟩)) (by decide +kernel)
theorem fromSlots_wrong10 : ¬Law { fns with fromSlots := fun W a o v p s => fromSlots_ { W with create := fun f o p s => match W.create f o p s with | ((none, none), s) => ((none, some (.msg "SystemError" (cs "NULL without an exception"))), s) | y => y } a o v p s } := fun q => differ (fromSlots_det q W0 96 8 1013 none s0 (.inl ⟨by decide, rfl⟩)) (by decide +kernel)
theorem fromSlots_wrong11 : ¬Law { fns with fromSlots := fun W a o v p s => fromSlots_ { W with steps := fun x n => match x with | .array 94 => [ok 109 1, ok 86 2, ok 84 2] | _ => W.steps x n } a o v p s } := fun q => differ (fromSlots_det q W0 94 8 1013 none s0 (.inl ⟨by decide, rfl⟩)) (by decide +kernel)
theorem fromSlots_wrong12 : ¬Law { fns with fromSlots := fun W a o v p s => fromSlots_ { W with steps := fun x n => match x with | .array 99 => [ok 109 1, ok 86 2, ok 84 2] | _ => W.steps x n } a o v p s } := fun q => differ (fromSlots_det q W0 99 8 1013 none s0 (.inl ⟨by decide, rfl⟩)) (by decide +kernel)
theorem fromSlots_wrong13 : ¬Law { fns with fromSlots := fun W a o v p s => match fromSlots_ W a o v p s with | (.ok m, t) => (.ok m, t.on m fun r => { r with state := (s.mods m).state }) | y => y } := fun q => differ (fromSlots_det q W0 98 8 1013 none s0 (.inl ⟨by decide, rfl⟩)) (by decide +kernel)
theorem fromSlots_wrong14 : ¬Law { fns with fromSlots := fun W a o v p s => match fromSlots_ W a o v p s with | (.ok m, t) => (.ok m, t.on m fun r => { r with state := some (List.replicate r.size.toNat 0) }) | y => y } := fun q => differ (fromSlots_det q W0 90 8 1013 none s0 (.inl ⟨by decide, rfl⟩)) (by decide +kernel)
theorem fromSlots_wrong15 : ¬Law { fns with fromSlots := fun W a o v p s => match fromSlots_ W a o v p s with | (.ok m, t) => (.ok m, (W.traverse (t.mods m).exec m t).2) | y => y } := fun q => differ (fromSlots_det q W0 90 8 1013 none s0 (.inl ⟨by decide, rfl⟩)) (by decide +kernel)
theorem fromSlots_wrong16 : ¬Law { fns with fromSlots := fun W a o v p s => match W.getName o s with | (.ok _, s) => fromSlots_ W a o v p s | (.error e, s) => (.error (.plain e), s) } := fun q => differ (fromSlots_det q W0 90 8 1013 none s0 (.inl ⟨by decide, rfl⟩)) (by decide +kernel)
theorem fromSlots_wrong17 : ¬Law { fns with fromSlots := fun W a o v p s => fromSlots_ { W with getName := fun o s => (.ok o, (W.getName o s).2) } a o v p s } := fun q => differ (fromSlots_det q W0 90 9 1013 none s0 (.inl ⟨by decide, rfl⟩)) (by decide +kernel)
theorem fromSlots_wrong18 : ¬Law { fns with fromSlots := fun W a o v p s => fromSlots_ { W with checkApi := fun _ _ s => (.ok (), s) } a o v p s } := fun q => differ (fromSlots_det q W0 90 8 5 none s0 (.inl ⟨by decide, rfl⟩)) (by decide +kernel)
theorem fromSlots_wrong19 : ¬Law { fns with fromSlots := fun W a o v p s => fromSlots_ { W with steps := fun x n => match x with | .array 89 => [ok 109 1, ok 86 2] | _ => W.steps x n } a o v p s } := fun q => differ (fromSlots_det q W0 89 8 1013 none s0 (.inl ⟨by decide, rfl⟩)) (by decide +kernel)
theorem fromSlots_wrong20 : ¬Law { fns with fromSlots := fun W a o v p s => fromSlots_ { W with setDoc := fun _ _ s => (.ok (), s) } a o v p s } := fun q => differ (fromSlots_det q W0 90 8 1013 none s0 (.inl ⟨by decide, rfl⟩)) (by decide +kernel)

/-! ### PyModule_FromDefAndSpec2(): the definition gets no index; its own version for the one of the caller; as if it were slots alone: the token is no definition; m_methods and the other members of the definition do not count -/
theorem fromDef_wrong1 : ¬Law { fns with fromDef := fun W p o v s => fromSlots_ W 0 o v (some p) s } := fun q => differ (fromDef_det q W0 50 8 1013 s0) (by decide +kernel)
theorem fromDef_wrong2 : ¬Law { fns with fromDef := fun W p o v s => fromDef_ W p o 1013 s } := fun q => differ (fromDef_det q W0 51 8 5 s0) (by decide +kernel)
theorem fromDef_wrong3 : ¬Law { fns with fromDef := fun W p o v s => match fromDef_ W p o v s with | (.ok m, s) => (.ok m, s.on m fun r => { r with tokenIsDef := false }) | y => y } := fun q => differ (fromDef_det q W0 51 8 1013 s0) (by decide +kernel)
theorem fromDef_wrong4 : ¬Law { fns with fromDef := fun W p o v s => fromDef_ { W with defs := fun _ => {} } p o v s } := fun q => differ (fromDef_det q W0 51 8 1013 s0) (by decide +kernel)

/-! ### PyModule_FromSlotsAndSpec(): NULL for no slots; NULL is another error; the version of the stable ABI; the token is a definition -/
theorem fromArray_wrong1 : ¬Law { fns with fromArray := fun W a o s => if a = 0 then newObject_ W o s else fromArray_ W a o s } := fun q => differ (fromArray_det q W0 0 8 s0) (by decide +kernel)
theorem fromArray_wrong2 : ¬Law { fns with fromArray := fun W a o s => if a = 0 then (.error (.plain (.msg "ValueError" (cs "PyModule_FromSlotsAndSpec called with NULL slots"))), s) else fromArray_ W a o s } := fun q => differ (fromArray_det q W0 0 8 s0) (by decide +kernel)
theorem fromArray_wrong3 : ¬Law { fns with fromArray := fun W a o s => if a = 0 then fromArray_ W a o s else fromSlots_ W a o 3 none s } := fun q => differ (fromArray_det q W0 90 8 s0) (by decide +kernel)
theorem fromArray_wrong4 : ¬Law { fns with fromArray := fun W a o s => match fromArray_ W a o s with | (.ok m, s) => (.ok m, s.on m fun r => { r with tokenIsDef := true }) | y => y } := fun q => differ (fromArray_det q W0 90 8 s0) (by decide +kernel)

/-! ### module_dealloc(): m_free without a state that is wanted; no m_free; still tracked when m_free runs; the text also without verbose; weak references are left -/
theorem dealloc_wrong1 : ¬Law { fns with dealloc := fun W v m s => dealloc_ { W with clearWeak := fun m s => W.clearWeak m (s.on m fun r => { r with size := 0 }) } v m s } := fun q => differs (dealloc_det q W0 0 102 s0) (by decide +kernel)
theorem dealloc_wrong2 : ¬Law { fns with dealloc := fun W v m s => dealloc_ { W with freeFn := fun _ _ s => s } v m s } := fun q => differs (dealloc_det q W0 1 101 s0) (by decide +kernel)
theorem dealloc_wrong3 : ¬Law { fns with dealloc := fun W v m s => { dealloc_ { W with freeFn := fun f o s => W.freeFn f o { s with tracked := fun _ => true } } v m s with tracked := fun x => if x = m then false else s.tracked x } } := fun q => differs (dealloc_det q W0 1 101 s0) (by decide +kernel)
theorem dealloc_wrong4 : ¬Law { fns with dealloc := fun W v m s => dealloc_ W 1 m s } := fun q => differs (dealloc_det q W0 0 101 s0) (by decide +kernel)
theorem dealloc_wrong5 : ¬Law { fns with dealloc := fun W v m s => dealloc_ { W with clearWeak := fun _ s => s } v m s } := fun q => differs (dealloc_det q W0 1 101 s0) (by decide +kernel)

/-! ### module_traverse(): m_traverse without a state that is wanted; the answer of m_traverse is lost; the answer of visit is lost; the dict is not visited; no m_traverse -/
theorem traverse_wrong1 : ¬Law { fns with traverse := fun W m s => traverse_ W m (s.on m fun r => { r with size := 0 }) } := fun q => differ (traverse_det q W0 102 s0) (by decide +kernel)
theorem traverse_wrong2 : ¬Law { fns with traverse := fun W m s => traverse_ { W with traverse := fun f o s => (0, (W.traverse f o s).2) } m s } := fun q => differ (traverse_det q W0 103 s0) (by decide +kernel)
theorem traverse_wrong3 : ¬Law { fns with traverse := fun W m s => (0, (traverse_ W m s).2) } := fun q => differ (traverse_det q W0 104 s0) (by decide +kernel)
theorem traverse_wrong4 : ¬Law { fns with traverse := fun W m s => traverse_ { W with visit := fun _ s => (0, s) } m s } := fun q => differ (traverse_det q W0 101 s0) (by decide +kernel)
theorem traverse_wrong5 : ¬Law { fns with traverse := fun W m s => traverse_ { W with traverse := fun _ _ s => (0, s) } m s } := fun q => differ (traverse_det q W0 101 s0) (by decide +kernel)

end PyLean.CoreLibs.Mnw.Wrong

import PyLean.CoreLibs.Ibx.Proofs

/-! Functions that the laws of Ibx refuse, each with one change: one call in a small world has another answer, or leaves another state, than the law does. -/

namespace PyLean.CoreLibs.Ibx.Wrong
open PyLean.CoreLibs.Flp (T cs)
set_option synthInstance.maxSize 1000

/-- What a call was: a mark for the function, numbers, and a text -/
abbrev Ev := Nat × List Nat × T
abbrev Log := List Ev
/-- 0 is None; 1 is a str, 2 the str '', 3 a module with a state, 4 one without, 5 another object. The spec 10 has the name 1, 12 the name 2, 15 the name 5. -/
structure Opts where
  found : Option Nat := none
  cached : Bool := false
  /-- an exception of import_find_extension() -/
  bad : Bool := false
  entry : Option (Option Nat) := some (some 70)
  hooks : Option Nat × Option Nat := (some 80, none)
  fails : List Nat := []
  text : Nat → List Nat := fun n => if n = 100 then [112, 46, 113, 46, 109] else if n = 101 then [109] else if n = 102 then [113, 46, 109] else [120]
  flags : Bool × Bool × Bool × Int × Int := (false, false, true, 1, 0)
def say (e : Ev) (s : St Nat Log) : St Nat Log := { s with out := s.out ++ [e] }
def o (x : Option Nat) : Nat := x.getD 999
def i (x : Info Nat) : List Nat := [x.name, x.path, x.filename, o x.newcontext]
def W0 (p : Opts := {}) : World Nat Log where
  nothing := 0
  call c s := match c with
    | .getName x b => if x = 10 then (some 1, s) else if x = 12 then (some 2, s) else if x = 15 then (some 5, s) else (none, say (0, [x, b.toNat], []) { s with exc := some 90 })
    | .addModule n => (some 31, say (1, [n], []) s)
    | .runExtension f x sp m => (some 32, say (2, f :: sp :: m :: i x, []) s)
    | .runModexport f x sp => (some 33, say (3, f :: sp :: i x, []) s)
    | .fromWide t => (if 4 ∈ p.fails then none else some 34, say (4, [], t) s)
    | .defInit d => (some 35, say (5, [d.methods.length, d.slots.length, d.size.toNat], d.name) s)
  num c s := match c with
    | .audit l => (if 6 ∈ p.fails then -1 else 0, say (6, l, []) s)
    | .exec m => (if 7 ∈ p.fails then -1 else 0, say (7, [m], []) s)
    | .add m n v => (if v = none then -1 else 0, say (8, [m, o v], n) s)
    | .addInt m n v => (if 9 ∈ p.fails then -1 else 1, say (9, [m, v.toNat], n) s)
  eff c s := match c with
    | .error _ t => { s with exc := some (200 + t.length) }
    | .format _ t x => { s with exc := some (300 + t.length + 1000 * x) }
    | .formatText c t x => { s with exc := some (400 + t.length + 1000 * x.length + (if c = .importError then 100000 else 0)) }
    | .badCall n => { s with exc := some n }
    | .notFound n => { s with exc := some (500 + n) }
    | .cacheDelete a b => say (10, [a, b], []) s
    | .close f => say (11, [f], []) s
  addr c s := match c with
    | .utf8 n => (some (100 + n), s)
    | .fopen n m => (if 12 ∈ p.fails then none else some 60, say (12, [n], m) s)
  infoBuiltin n s := (some ⟨n, n, 0, none⟩, s)
  infoSpec x s := if x = 10 then (some ⟨1, 41, 41, some 101⟩, s) else (none, { s with exc := some 91 })
  find x s := ((p.found, p.cached), say (13, i x, []) (if p.bad then { s with exc := some 92 } else s))
  hooks x f s := (p.hooks, say (14, o f :: i x, []) s)
  lookup _ _ := p.entry
  modules _ := 50
  isStr n := n = 1 ∨ n = 2
  isEmpty n := n = 2
  typeName _ := [105, 110, 116]
  isModule n _ := n = 3 ∨ n = 4
  hasState n _ := n ≠ 4
  text n _ := p.text n
  isMain _ := p.flags.1
  mainObmalloc _ := p.flags.2.1
  multiInterp _ := p.flags.2.2.1
  ownGil _ := p.flags.2.2.2.1
  override _ := p.flags.2.2.2.2
  hashMode _ := cs "default"
def s0 (context : Option Nat := none) : St Nat Log := ⟨none, context, []⟩
def sees {A : Type} (r : A × St Nat Log) : A × Option Nat × Option Nat × Log := (r.1, r.2.exc, r.2.context, r.2.out)
/-- What is ordinary: a built-in module is made by its entry of the table with the spec and sys.modules; an extension module by the function that the file has, after the audit event; a module without a state is run, one with a state is not. -/
theorem make_use : sees (createBuiltin_ (W0) 10 (s0)) = (some 32, none, none, [(13, [1, 1, 0, 999], []), (2, [70, 10, 50, 1, 1, 0, 999], [])]) ∧
    sees (createDynamic_ (W0) 10 none (s0)) = (some 32, none, none, [(13, [1, 41, 41, 101], []), (6, [1, 41, 0, 0, 0], []), (14, [999, 1, 41, 41, 101], []), (2, [80, 10, 50, 1, 41, 41, 101], [])]) ∧
    sees (execBuiltin_ (W0) 0 4 (s0)) = (0, none, none, [(7, [4], [])]) ∧ sees (execBuiltin_ (W0) 0 3 (s0)) = (0, none, none, []) := by decide +kernel
/-- The module m of the package p.q gets its whole name, once. -/
theorem resolve_use : (resolve_ (W0) 101 (s0 (some 100))).1 = 100 ∧ (resolve_ (W0) 101 (s0 (some 100))).2.context = none ∧ (resolve_ (W0) 102 (s0 (some 100))).1 = 102 := by decide +kernel

/-! ### is_interpreter_isolated(): the main one too, one with the memory of the main one, one without a GIL of its own -/
theorem isolated_wrong1 : ¬Law { fns with isolated := fun W s => !W.mainObmalloc s && decide (W.ownGil s ≠ 0) } := fun q => absurd (isolated_det q (W0 { flags := (true, false, true, 1, 0) }) []) (by decide +kernel)
theorem isolated_wrong2 : ¬Law { fns with isolated := fun W s => !W.isMain s && decide (W.ownGil s ≠ 0) } := fun q => absurd (isolated_det q (W0 { flags := (false, true, true, 1, 0) }) []) (by decide +kernel)
theorem isolated_wrong3 : ¬Law { fns with isolated := fun W s => !W.isMain s && !W.mainObmalloc s } := fun q => absurd (isolated_det q (W0 { flags := (false, false, true, 0, 0) }) []) (by decide +kernel)
/-! ### _PyImport_ResolveNameWithPackageContext(): the context stays, it is used for any name, what follows the first '.' is compared, it is gone also when it was not used, a copy of the name -/
theorem resolve_wrong1 : ¬Law { fns with resolve := fun W n s => ((resolve_ W n s).1, s) } := fun q => absurd (congrArg sees (resolve_det q (W0) 101 (s0 (some 100)))) (by decide +kernel)
theorem resolve_wrong2 : ¬Law { fns with resolve := fun _ n s => (s.context.getD n, { s with context := none }) } := fun q => absurd (congrArg sees (resolve_det q (W0) 103 (s0 (some 100)))) (by decide +kernel)
theorem resolve_wrong3 : ¬Law { fns with resolve := fun W n s => match s.context with | none => (n, s) | some p => if (W.text p s.out).drop 2 = W.text n s.out then (p, { s with context := none }) else (n, s) } := fun q => absurd (congrArg sees (resolve_det q (W0) 102 (s0 (some 100)))) (by decide +kernel)
theorem resolve_wrong4 : ¬Law { fns with resolve := fun W n s => ((resolve_ W n s).1, { s with context := none }) } := fun q => absurd (congrArg sees (resolve_det q (W0) 103 (s0 (some 100)))) (by decide +kernel)
theorem resolve_wrong5 : ¬Law { fns with resolve := fun W n s => let r := resolve_ W n s; (if r.1 = n then n else 7, r.2) } := fun q => absurd (congrArg sees (resolve_det q (W0) 101 (s0 (some 100)))) (by decide +kernel)
/-! ### _PyImport_SwapPackageContext(): the new one is given, the old one stays, NULL leaves it as it is -/
theorem swap_wrong1 : ¬Law { fns with swap := fun n s => (n, { s with context := n }) } := fun q => absurd (congrArg sees (swap_det q (some 1) (s0 (some 100)))) (by decide +kernel)
theorem swap_wrong2 : ¬Law { fns with swap := fun _ s => (s.context, s) } := fun q => absurd (congrArg sees (swap_det q (some 1) (s0 (some 100)))) (by decide +kernel)
theorem swap_wrong3 : ¬Law { fns with swap := fun n s => (s.context, if n.isSome then { s with context := n } else s) } := fun q => absurd (congrArg sees (swap_det q none (s0 (some 100)))) (by decide +kernel)
/-! ### exec_builtin_or_dynamic() and the two functions of _imp: a module with a state is run once more, -1 for an object that is no module, a failure is not seen; the first argument is run -/
theorem exec_wrong1 : ¬Law { fns with exec := fun W m s => if W.isModule m s.out = true then W.num (.exec m) s else (0, s) } := fun q => absurd (congrArg sees (exec_det q (W0) 3 (s0))) (by decide +kernel)
theorem exec_wrong2 : ¬Law { fns with exec := fun W m s => if W.isModule m s.out = true then exec_ W m s else (-1, s) } := fun q => absurd (congrArg sees (exec_det q (W0) 5 (s0))) (by decide +kernel)
theorem exec_wrong3 : ¬Law { fns with exec := fun W m s => (0, (exec_ W m s).2) } := fun q => absurd (congrArg sees (exec_det q (W0 { fails := [7] }) 4 (s0))) (by decide +kernel)
theorem execDynamic_wrong1 : ¬Law { fns with execDynamic := fun W a _ s => exec_ W a s } := fun q => absurd (congrArg sees (execDynamic_det q (W0) 3 4 (s0))) (by decide +kernel)
theorem execDynamic_wrong2 : ¬Law { fns with execDynamic := fun W _ m s => W.num (.exec m) s } := fun q => absurd (congrArg sees (execDynamic_det q (W0) 3 3 (s0))) (by decide +kernel)
theorem execDynamic_wrong3 : ¬Law { fns with execDynamic := fun _ _ _ s => (0, s) } := fun q => absurd (congrArg sees (execDynamic_det q (W0) 3 4 (s0))) (by decide +kernel)
theorem execBuiltin_wrong1 : ¬Law { fns with execBuiltin := fun W a _ s => exec_ W a s } := fun q => absurd (congrArg sees (execBuiltin_det q (W0) 3 4 (s0))) (by decide +kernel)
theorem execBuiltin_wrong2 : ¬Law { fns with execBuiltin := fun W _ m s => W.num (.exec m) s } := fun q => absurd (congrArg sees (execBuiltin_det q (W0) 3 3 (s0))) (by decide +kernel)
theorem execBuiltin_wrong3 : ¬Law { fns with execBuiltin := fun _ _ _ s => (0, s) } := fun q => absurd (congrArg sees (execBuiltin_det q (W0) 3 4 (s0))) (by decide +kernel)
/-! ### check_multi_interp_extensions(): the override is not looked at, a number below 0 is an override too, 0 is no; _PyImport_CheckSubinterpIncompatibleExtensionAllowed(): another class, always, the answer alone -/
theorem multi_wrong1 : ¬Law { fns with multi := fun W s => W.multiInterp s } := fun q => absurd (multi_det q (W0 { flags := (false, false, true, 1, -1) }) []) (by decide +kernel)
theorem multi_wrong2 : ¬Law { fns with multi := fun W s => if W.override s = 0 then W.multiInterp s else true } := fun q => absurd (multi_det q (W0 { flags := (false, false, true, 1, -1) }) []) (by decide +kernel)
theorem multi_wrong3 : ¬Law { fns with multi := fun W s => decide (0 < W.override s) } := fun q => absurd (multi_det q (W0) []) (by decide +kernel)
theorem allowed_wrong1 : ¬Law { fns with allowed := fun W n s => if multi_ W s.out = true then (-1, W.eff (.formatText .valueError (cs "module %s does not support loading in subinterpreters") (W.text n s.out)) s) else (0, s) } := fun q => absurd (congrArg sees (allowed_det q (W0) 101 (s0))) (by decide +kernel)
theorem allowed_wrong2 : ¬Law { fns with allowed := fun W n s => (-1, W.eff (.formatText .importError (cs "module %s does not support loading in subinterpreters") (W.text n s.out)) s) } := fun q => absurd (congrArg sees (allowed_det q (W0 { flags := (false, false, false, 1, 0) }) 101 (s0))) (by decide +kernel)
theorem allowed_wrong3 : ¬Law { fns with allowed := fun W n s => ((allowed_ W n s).1, s) } := fun q => absurd (congrArg sees (allowed_det q (W0) 101 (s0))) (by decide +kernel)
/-! ### create_builtin(): the cached module is not taken, the entry in the cache stays, the exception of the look is dropped, a module without initfunc is not found, newcontext is not set, the table is asked for a given initfunc too, a name that is not there gives None -/
theorem create_wrong1 : ¬Law { fns with create := fun W => create_ { W with find := fun _ s => ((none, false), s) } } := fun q => absurd (congrArg sees (create_det q (W0 { found := some 3, cached := true }) 1 10 none (s0))) (by decide +kernel)
theorem create_wrong2 : ¬Law { fns with create := fun W => create_ { W with find := fun i s => let r := W.find i s; ((r.1.1, false), r.2) } } := fun q => absurd (congrArg sees (create_det q (W0 { cached := true }) 1 10 none (s0))) (by decide +kernel)
theorem create_wrong3 : ¬Law { fns with create := fun W => create_ { W with find := fun i s => let r := W.find i s; (r.1, { r.2 with exc := none }) } } := fun q => absurd (congrArg sees (create_det q (W0 { bad := true }) 1 10 none (s0))) (by decide +kernel)
theorem create_wrong4 : ¬Law { fns with create := fun W => create_ { W with lookup := fun i s => match W.lookup i s with | some none => none | r => r } } := fun q => absurd (congrArg sees (create_det q (W0 { entry := some none }) 1 10 none (s0))) (by decide +kernel)
theorem create_wrong5 : ¬Law { fns with create := fun W n sp f => create_ { W with lookup := fun _ _ => some f } n sp none } := fun q => absurd (congrArg sees (create_det q (W0) 1 10 (some 71) (s0))) (by decide +kernel)
theorem create_wrong6 : ¬Law { fns with create := fun W n sp _ => create_ W n sp none } := fun q => absurd (congrArg sees (create_det q (W0) 1 10 (some 71) (s0))) (by decide +kernel)
theorem create_wrong7 : ¬Law { fns with create := fun W n sp f s => let r := create_ W n sp f s; if r.1 = none then (some W.nothing, { r.2 with exc := none }) else r } := fun q => absurd (congrArg sees (create_det q (W0 { entry := none }) 1 10 none (s0))) (by decide +kernel)
/-! ### PyImport_CreateModuleFromInitfunc(): NULL as initfunc is looked up in the table, the text of the other function, the spec is the name -/
theorem fromInitfunc_wrong1 : ¬Law { fns with fromInitfunc := fun W sp f s => match f with | none => createBuiltin_ W sp s | f => fromInitfunc_ W sp f s } := fun q => absurd (congrArg sees (fromInitfunc_det q (W0) 10 none (s0))) (by decide +kernel)
theorem fromInitfunc_wrong2 : ¬Law { fns with fromInitfunc := fun W sp f s => match f with | none => fromInitfunc_ W sp f s | some f => match W.call (.getName sp true) s with | (none, s) => (none, s) | (some n, s) => if W.isStr n = false then (none, W.eff (.format .typeError (cs "name must be string, not %T") n) s) else create_ W n sp (some f) s } := fun q => absurd (congrArg sees (fromInitfunc_det q (W0) 15 (some 71) (s0))) (by decide +kernel)
theorem fromInitfunc_wrong3 : ¬Law { fns with fromInitfunc := fun W sp f s => match f with | none => fromInitfunc_ W sp f s | some f => match W.call (.getName sp true) s with | (none, s) => (none, s) | (some n, s) => create_ W n n (some f) s } := fun q => absurd (congrArg sees (fromInitfunc_det q (W0) 10 (some 71) (s0))) (by decide +kernel)
/-! ### _imp.create_builtin(): an empty name is looked up, a name that is no str too, the class of the error for an empty name is another -/
theorem createBuiltin_wrong1 : ¬Law { fns with createBuiltin := fun W => createBuiltin_ { W with isEmpty := fun _ => false } } := fun q => absurd (congrArg sees (createBuiltin_det q (W0) 12 (s0))) (by decide +kernel)
theorem createBuiltin_wrong2 : ¬Law { fns with createBuiltin := fun W => createBuiltin_ { W with isStr := fun _ => true } } := fun q => absurd (congrArg sees (createBuiltin_det q (W0) 15 (s0))) (by decide +kernel)
theorem createBuiltin_wrong3 : ¬Law { fns with createBuiltin := fun W sp s => let r := createBuiltin_ W sp s; if W.call (.getName sp false) s |>.1.any W.isEmpty then (none, W.eff (.error .valueError (cs "name is empty")) s) else r } := fun q => absurd (congrArg sees (createBuiltin_det q (W0) 12 (s0))) (by decide +kernel)
/-! ### _imp.create_dynamic(): no audit event, its first two arguments the other way round, the file stays open, the file is opened without `file`, the older function is taken first, the module is made in spite of an auditing hook that raises -/
theorem createDynamic_wrong1 : ¬Law { fns with createDynamic := fun W => createDynamic_ { W with num := fun c s => match c with | .audit _ => (0, s) | c => W.num c s } } := fun q => absurd (congrArg sees (createDynamic_det q (W0) 10 none (s0))) (by decide +kernel)
theorem createDynamic_wrong2 : ¬Law { fns with createDynamic := fun W => createDynamic_ { W with num := fun c s => match c with | .audit [a, b, c, d, e] => W.num (.audit [b, a, c, d, e]) s | c => W.num c s } } := fun q => absurd (congrArg sees (createDynamic_det q (W0) 10 none (s0))) (by decide +kernel)
theorem createDynamic_wrong3 : ¬Law { fns with createDynamic := fun W => createDynamic_ { W with eff := fun c s => match c with | .close _ => s | c => W.eff c s } } := fun q => absurd (congrArg sees (createDynamic_det q (W0) 10 (some 5) (s0))) (by decide +kernel)
theorem createDynamic_wrong4 : ¬Law { fns with createDynamic := fun W sp _ => createDynamic_ W sp (some sp) } := fun q => absurd (congrArg sees (createDynamic_det q (W0) 10 none (s0))) (by decide +kernel)
theorem createDynamic_wrong5 : ¬Law { fns with createDynamic := fun W => createDynamic_ { W with hooks := fun i f s => let r := W.hooks i f s; ((r.1.1, if r.1.1.isSome then none else r.1.2), r.2) } } := fun q => absurd (congrArg sees (createDynamic_det q (W0 { hooks := (some 80, some 81) }) 10 none (s0))) (by decide +kernel)
theorem createDynamic_wrong6 : ¬Law { fns with createDynamic := fun W => createDynamic_ { W with num := fun c s => (0, (W.num c s).2) } } := fun q => absurd (congrArg sees (createDynamic_det q (W0 { fails := [6] }) 10 none (s0))) (by decide +kernel)
/-! ### imp_module_exec(): the magic number without '\r' and '\n', the two names the other way round, a failure is not seen; PyInit__imp(): a module of another name, with a state, without the slots -/
theorem moduleExec_wrong1 : ¬Law { fns with moduleExec := fun W => moduleExec_ { W with num := fun c s => match c with | .addInt m n _ => W.num (.addInt m n 3666) s | c => W.num c s } } := fun q => absurd (congrArg sees (moduleExec_det q (W0) 3 (s0))) (by decide +kernel)
theorem moduleExec_wrong2 : ¬Law { fns with moduleExec := fun W => moduleExec_ { W with num := fun c s => match c with | .addInt m _ v => W.num (.addInt m (cs "pyc_magic_number") v) s | c => W.num c s } } := fun q => absurd (congrArg sees (moduleExec_det q (W0) 3 (s0))) (by decide +kernel)
theorem moduleExec_wrong3 : ¬Law { fns with moduleExec := fun W m s => (0, (moduleExec_ W m s).2) } := fun q => absurd (congrArg sees (moduleExec_det q (W0 { fails := [4] }) 3 (s0))) (by decide +kernel)
theorem init_wrong1 : ¬Law { fns with init := fun W => W.call (.defInit { impModule with name := cs "imp" }) } := fun q => absurd (congrArg sees (init_det q (W0) (s0))) (by decide +kernel)
theorem init_wrong2 : ¬Law { fns with init := fun W => W.call (.defInit { impModule with size := 8 }) } := fun q => absurd (congrArg sees (init_det q (W0) (s0))) (by decide +kernel)
theorem init_wrong3 : ¬Law { fns with init := fun W => W.call (.defInit { impModule with slots := [] }) } := fun q => absurd (congrArg sees (init_det q (W0) (s0))) (by decide +kernel)
end PyLean.CoreLibs.Ibx.Wrong

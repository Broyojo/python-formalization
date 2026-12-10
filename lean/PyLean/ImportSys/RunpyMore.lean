import PyLean.ImportSys.RunpyGmd

/-!
`_run_code`, `_run_module_code`, `run_module`, `_get_main_module_details`,
`_run_module_as_main` and `_get_code_from_file` (`Lib/runpy.py`), clause by clause.
-/

namespace PyLean.ImportSys.Run

/-- `run_globals.update(items)` as a state change. -/
def updSt {U : Type} (g : Nat) (items : List (String × Obj)) (s : St U) : St U :=
  dictSet g (updK (dictGet g s) items) s

/-- `_run_code(code, run_globals, init_globals, mod_name, mod_spec, pkg_name, script_name)`,
`Lib/runpy.py:65-88`. Branches: `init_globals` not `None` → `run_globals.update(init_globals)`
first; `mod_spec is None` → `__file__` is `script_name`, `__loader__` `None`, `__package__`
`pkg_name`, no attribute read; otherwise `loader`, `origin`, `cached` are read in that order
(each exception propagating; `cached` is read but unused) and `parent` only when `pkg_name` is
`None`; then the six keys `__name__`, `__file__`, `__doc__` (`None`), `__loader__`,
`__package__`, `__spec__` are updated in that order, `exec(code, run_globals)` runs (its
exception propagating with every update kept), and `run_globals` is returned. -/
def RunCodeRules : Prop :=
  ∀ (U : Type) (O : Ops U) (code : Obj) (g : Nat) (init : Option (List (String × Obj)))
    (mn spec pkg script : Obj) (s : St U),
    let s0 := match init with
      | some i => updSt g i s
      | none => s
    let fin := fun (t : St U) (f l p : Obj) =>
      match O.exec code g (updSt g [("__name__", mn), ("__file__", f), ("__doc__", .none),
          ("__loader__", l), ("__package__", p), ("__spec__", spec)] t) with
      | (t2, .ok ()) => (t2, .ok g)
      | (t2, .error e) => (t2, .error e)
    (spec = .none → runCode O code g init mn spec pkg script s = fin s0 script .none pkg) ∧
    (spec ≠ .none →
      (∀ s1 e, O.getAttr spec "loader" s0 = (s1, .error e) →
        runCode O code g init mn spec pkg script s = (s1, .error e)) ∧
      (∀ s1 l s2 e, O.getAttr spec "loader" s0 = (s1, .ok l) → O.getAttr spec "origin" s1 = (s2, .error e) →
        runCode O code g init mn spec pkg script s = (s2, .error e)) ∧
      (∀ s1 l s2 f s3 e, O.getAttr spec "loader" s0 = (s1, .ok l) → O.getAttr spec "origin" s1 = (s2, .ok f) →
        O.getAttr spec "cached" s2 = (s3, .error e) →
        runCode O code g init mn spec pkg script s = (s3, .error e)) ∧
      (∀ s1 l s2 f s3 c, O.getAttr spec "loader" s0 = (s1, .ok l) → O.getAttr spec "origin" s1 = (s2, .ok f) →
        O.getAttr spec "cached" s2 = (s3, .ok c) →
        (pkg ≠ .none → runCode O code g init mn spec pkg script s = fin s3 f l pkg) ∧
        (pkg = .none → ∀ s4 r, O.getAttr spec "parent" s3 = (s4, r) →
          runCode O code g init mn spec pkg script s = match r with
            | .error e => (s4, .error e)
            | .ok p => fin s4 f l p)))

theorem runCodeRules_proven : RunCodeRules := by
  intro U O code g init mn spec pkg script s
  cases init <;>
  refine ⟨?_, ?_⟩ <;>
  (try (intro hs; refine ⟨?_, ?_, ?_, ?_⟩)) <;>
  simp only [runCode, bind_run, dictUpdate, modS_run, pure_run, updSt]
  case none.refine_1 | some.refine_1 =>
    intro hs; rw [if_pos hs]
    simp only [pure_run, bind_run, modS_run]
    rcases O.exec code g _ with ⟨t2, _ | _⟩ <;> rfl
  all_goals first
    | (intro s1 e h1; rw [if_neg hs]; simp [h1]; done)
    | (intro s1 l s2 e h1 h2; rw [if_neg hs]; simp [h1, h2]; done)
    | (intro s1 l s2 f s3 e h1 h2 h3; rw [if_neg hs]; simp [h1, h2, h3]; done)
    | (intro s1 l s2 f s3 c h1 h2 h3
       refine ⟨?_, ?_⟩
       · intro hp
         rw [if_neg hs]; simp only [bind_run, h1, h2, h3]
         rw [if_neg hp]
         simp only [pure_run, bind_run, modS_run]
         rcases O.exec code g _ with ⟨t2, _ | _⟩ <;> rfl
       · intro hp s4 r h4
         rw [if_neg hs]; simp only [bind_run, h1, h2, h3]
         rw [if_pos hp]
         simp only [bind_run, h4]
         cases r with
         | error e => rfl
         | ok p =>
           simp only [pure_run, bind_run, modS_run]
           rcases O.exec code g _ with ⟨t2, _ | _⟩ <;> rfl)

@[simp] theorem modItem_run {U : Type} (k : String) (s : St U) : (modItem k : RM U Obj) s =
    (match lk k s.modules with
     | some v => (s, .ok v)
     | none => (s, .error (keyErr k))) := rfl

@[simp] theorem path0_run {U : Type} (s : St U) : (path0 : RM U Obj) s = (match s.path with
    | v :: _ => (s, .ok v)
    | [] => (s, .error (mkE "IndexError" "list index out of range"))) := rfl

/-- `run_module(mod_name, init_globals, run_name, alter_sys)`, `Lib/runpy.py:204-232`. Branches:
`_get_module_details` raising propagates; `run_name` `None` → the module name; `alter_sys` →
`_run_module_code` (the temporary module, its dict copied); otherwise `_run_code` on a new empty
dict, which is returned. -/
def RunModuleRules : Prop :=
  ∀ (U : Type) (O : Ops U) (n : String) (init : Option (List (String × Obj))) (rn : Obj)
    (alter : Bool) (s : St U),
    (∀ s1 e, gmd O importErrorMro n s = (s1, .error e) → runModule O n init rn alter s = (s1, .error e)) ∧
    (∀ s1 d, gmd O importErrorMro n s = (s1, .ok d) →
      (alter = true → runModule O n init rn alter s =
        runModuleCode O d.code init (if rn = .none then .str d.name else rn) d.spec .none .none s1) ∧
      (alter = false → runModule O n init rn alter s =
        runCode O d.code s1.dicts.length init (if rn = .none then .str d.name else rn) d.spec .none .none
          { s1 with dicts := s1.dicts ++ [[]] }))

theorem runModuleRules_proven : RunModuleRules := by
  intro U O n init rn alter s
  refine ⟨?_, ?_⟩
  · intro s1 e h; simp [runModule, h]
  · intro s1 d h
    refine ⟨?_, ?_⟩
    · intro ha; subst ha; simp only [runModule, bind_run, h]; rfl
    · intro ha; subst ha; simp only [runModule, bind_run, h]; rfl

/-- `_get_main_module_details(error)`, `Lib/runpy.py:234-252`. Branches: `sys.modules['__main__']`
absent → `KeyError('__main__')`, nothing changed; present: deleted, then
`_get_module_details('__main__')`; its success is returned; an `ImportError` whose text contains
`__main__` becomes `error("can't find '__main__' module in %r" % sys.path[0]) from it` (an empty
`sys.path` gives the `IndexError`), other exceptions propagate; in every case the saved module is
put back as `sys.modules['__main__']` afterwards (`finally`). -/
def GetMainRules : Prop :=
  ∀ (U : Type) (O : Ops U) (error : List String) (s : St U),
    (lk "__main__" s.modules = none →
      getMainModuleDetails O error s = (s, .error (keyErr "__main__"))) ∧
    (∀ v s1 r, lk "__main__" s.modules = some v →
      gmd O importErrorMro "__main__" { s with modules := delK "__main__" s.modules } = (s1, r) →
      getMainModuleDetails O error s =
        ({ s1 with modules := setK "__main__" v s1.modules }, match r with
          | .ok d => .ok d
          | .error e =>
            if e.isA "ImportError" && containsStr e.msg "__main__" then
              match s1.path with
              | p :: _ => .error { errOf error "__main__" s!"can't find '__main__' module in {p.repr}" with
                  cause := some e.cls }
              | [] => .error (mkE "IndexError" "list index out of range")
            else .error e))

theorem mainHandler_run (U : Type) (error : List String) (e : PExc) (s : St U) :
    mainHandler error e s = (s, if e.isA "ImportError" && containsStr e.msg "__main__" then
      match s.path with
      | p :: _ => .error { errOf error "__main__" s!"can't find '__main__' module in {p.repr}" with
          cause := some e.cls }
      | [] => .error (mkE "IndexError" "list index out of range")
    else .error e) := by
  unfold mainHandler
  by_cases hI : e.isA "ImportError" = true
  · by_cases hc : containsStr e.msg "__main__" = true
    · rw [if_pos hI, if_pos hc]
      cases hp : s.path <;> simp [hp, hI, hc]
    · rw [if_pos hI, if_neg hc]; simp [hI, hc]
  · rw [if_neg hI]; simp [hI]

theorem getMainRules_proven : GetMainRules := by
  intro U O error s
  refine ⟨?_, ?_⟩
  · intro h; simp [getMainModuleDetails, h]
  · intro v s1 r h hg
    simp only [getMainModuleDetails, bind_run, modItem_run, h, modDel_run, finallyE_run, tryE_run,
      hg]
    cases r with
    | ok d => rfl
    | error e =>
      simp only [mainHandler_run, modSet_run]

/-- `_run_module_as_main(mod_name, alter_argv)`, `Lib/runpy.py:177-202`. Branches: `alter_argv`
or a name other than `__main__` → `_get_module_details(mod_name, _Error)`, else
`_get_main_module_details(_Error)`; an `_Error` becomes `SystemExit("%s: %s" % (sys.executable,
exc))`, other exceptions propagate; `sys.modules["__main__"]` absent → `KeyError`; its
`__dict__` (its exception propagates, nothing run); with `alter_argv`, `mod_spec.origin` (its
exception propagates, `sys.argv` untouched and nothing run), then `sys.argv[0] = origin`
(`IndexError` on an empty list); then `_run_code(code, main_globals, None, "__main__",
mod_spec)`. -/
def RunAsMainRules : Prop :=
  ∀ (U : Type) (O : Ops U) (n : String) (alter : Bool) (s : St U),
    let det : RM U Details := if alter || n != "__main__" then gmd O runpyErrorMro n
      else getMainModuleDetails O runpyErrorMro
    (∀ s1 e, det s = (s1, .error e) → runModuleAsMain O n alter s =
      (s1, .error (if e.isA "_Error" then mkE "SystemExit" s!"{O.executable}: {e.msg}" else e))) ∧
    (∀ s1 d, det s = (s1, .ok d) →
      (lk "__main__" s1.modules = none → runModuleAsMain O n alter s = (s1, .error (keyErr "__main__"))) ∧
      (∀ m s2 e, lk "__main__" s1.modules = some m → dictOfM O m s1 = (s2, .error e) →
        runModuleAsMain O n alter s = (s2, .error e)) ∧
      (∀ m s2 gd, lk "__main__" s1.modules = some m → dictOfM O m s1 = (s2, .ok gd) →
        (alter = true → ∀ s3 e, O.getAttr d.spec "origin" s2 = (s3, .error e) →
          runModuleAsMain O n alter s = (s3, .error e)) ∧
        (alter = false → runModuleAsMain O n alter s =
          runCode O d.code gd none (.str "__main__") d.spec .none .none s2) ∧
        (alter = true → ∀ s3 o, O.getAttr d.spec "origin" s2 = (s3, .ok o) →
          runModuleAsMain O n alter s = match s3.argv with
            | _ :: r => runCode O d.code gd none (.str "__main__") d.spec .none .none { s3 with argv := o :: r }
            | [] => (s3, .error (mkE "IndexError" "list assignment index out of range")))))

theorem runAsMainRules_proven : RunAsMainRules := by
  intro U O n alter s det
  refine ⟨?_, ?_⟩
  · intro s1 e h
    simp only [runModuleAsMain, bind_run, tryE_run]
    rw [show ((if (alter || n != "__main__") = true then gmd O runpyErrorMro n
      else getMainModuleDetails O runpyErrorMro) : RM U Details) s = (s1, .error e) from h]
    by_cases hE : e.isA "_Error" = true <;> simp [hE]
  · intro s1 d h
    have h' : tryE (if (alter || n != "__main__") = true then gmd O runpyErrorMro n
        else getMainModuleDetails O runpyErrorMro)
        (fun e => if e.isA "_Error" then raise (mkE "SystemExit" s!"{O.executable}: {e.msg}")
          else raise e) s = (s1, .ok d) := by
      simp only [tryE_run]; rw [show ((if (alter || n != "__main__") = true then gmd O runpyErrorMro n
        else getMainModuleDetails O runpyErrorMro) : RM U Details) s = (s1, .ok d) from h]
    refine ⟨?_, ?_, ?_⟩
    · intro hm; simp only [runModuleAsMain, bind_run, h', modItem_run, hm]
    · intro m s2 e hm hd; simp only [runModuleAsMain, bind_run, h', modItem_run, hm, hd]
    · intro m s2 gd hm hd
      refine ⟨?_, ?_, ?_⟩
      · intro ha s3 e ho; subst ha
        simp only [runModuleAsMain, bind_run, h', modItem_run, hm, hd, if_true, ho]
      · intro ha; subst ha
        simp only [runModuleAsMain, bind_run, h', modItem_run, hm, hd]; rfl
      · intro ha s3 o ho; subst ha
        simp only [runModuleAsMain, bind_run, h', modItem_run, hm, hd, if_true, ho, setArgv0_run]
        cases s3.argv <;> rfl

end PyLean.ImportSys.Run

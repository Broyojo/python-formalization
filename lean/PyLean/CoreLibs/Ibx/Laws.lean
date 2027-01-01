import PyLean.CoreLibs.Ibx.Model

/-! What the functions of Ibx do (Python/import.c, CPython 3.15.2). `r` is always the answer with the state that is left. -/

namespace PyLean.CoreLibs.Ibx
open PyLean.CoreLibs.Flp (T cs)

section
variable {O S : Type}
/-- After a call that gives something or NULL -/
def Then {A : Type} (c : Option A × St O S) (bad : St O S → Prop) (next : A → St O S → Prop) : Prop :=
  (c.1 = none → bad c.2) ∧ ∀ a, c.1 = some a → next a c.2
/-- After a call that gives a number, below 0 for a failure -/
def Works (c : Int × St O S) (bad next : St O S → Prop) : Prop := (c.1 < 0 → bad c.2) ∧ (0 ≤ c.1 → next c.2)
variable (W : World O S)
def ResolveSays (name : Nat) (s : St O S) (r : Nat × St O S) : Prop :=
  (s.context = none → r = (name, s)) ∧ ∀ p, s.context = some p → (46 ∉ W.text p s.out → r = (name, s)) ∧
    ∀ front last, W.text p s.out = front ++ 46 :: last → 46 ∉ last → (W.text name s.out = last → r = (p, { s with context := none })) ∧ (W.text name s.out ≠ last → r = (name, s))
/-- After import_find_extension(): a module is the answer, an exception is a failure, and else what it found in the cache is deleted. -/
def Fresh (info : Info O) (s : St O S) (r : Option O × St O S) (next : St O S → Prop) : Prop :=
  let e := W.find info s
  (∀ m, e.1.1 = some m → r = (some m, e.2)) ∧
  (e.1.1 = none → (e.2.exc ≠ none → r = (none, e.2)) ∧ (e.2.exc = none → (e.1.2 = true → next (W.eff (.cacheDelete info.path info.name) e.2)) ∧ (e.1.2 = false → next e.2)))
def CreateSays (name spec : O) (initfunc : Option Nat) (s : St O S) (r : Option O × St O S) : Prop :=
  Then (W.infoBuiltin name s) (fun s => r = (none, s)) fun info s =>
    (∀ f, initfunc = some f → Then (W.addr (.utf8 info.name) s) (fun s => r = (none, s)) fun p s => let info := { info with newcontext := some p }
      Fresh W info s r fun s => r = W.call (.runExtension f info spec (W.modules s.out)) s) ∧
    (initfunc = none → Fresh W info s r fun s =>
      (W.lookup info s.out = none → r = (none, W.eff (.notFound name) s)) ∧
      (W.lookup info s.out = some none → r = W.call (.addModule info.name) s) ∧
      ∀ f, W.lookup info s.out = some (some f) → r = W.call (.runExtension f info spec (W.modules s.out)) s)
/-- From _PyImport_GetModuleExportHooks() on, with the open file or NULL -/
def Hooked (info : Info O) (spec : O) (fp : Option Nat) (s : St O S) (r : Option O × St O S) : Prop :=
  let h := W.hooks info fp s
  let done (u : Option O × St O S) : Prop := (fp = none → r = u) ∧ ∀ f, fp = some f → r = (u.1, W.eff (.close f) u.2)
  (∀ x, h.1.2 = some x → done (W.call (.runModexport x info spec) h.2)) ∧
  (h.1.2 = none → (h.1.1 = none → done (none, h.2)) ∧ ∀ f, h.1.1 = some f → done (W.call (.runExtension f info spec (W.modules h.2.out)) h.2))
def DynamicSays (spec : O) (file : Option O) (s : St O S) (r : Option O × St O S) : Prop :=
  Then (W.infoSpec spec s) (fun s => r = (none, s)) fun info s => Fresh W info s r fun s =>
    Works (W.num (.audit [info.name, info.filename, W.nothing, W.nothing, W.nothing]) s) (fun s => r = (none, s)) fun s =>
      (file = none → Hooked W info spec none s r) ∧
      (file ≠ none → Then (W.addr (.fopen info.filename (cs "r")) s) (fun s => r = (none, s)) fun f s => Hooked W info spec (some f) s r)
def ExecSays (mod : O) (s : St O S) (r : Int × St O S) : Prop :=
  (W.isModule mod s.out = false ∨ W.hasState mod s.out = true → r = (0, s)) ∧ (W.isModule mod s.out = true → W.hasState mod s.out = false → r = W.num (.exec mod) s)
end

structure Fns where
  isolated : ∀ {O S : Type}, World O S → S → Bool
  resolve : ∀ {O S : Type}, World O S → Nat → St O S → Nat × St O S
  swap : ∀ {O S : Type}, Option Nat → St O S → Option Nat × St O S
  exec : ∀ {O S : Type}, World O S → O → St O S → Int × St O S
  multi : ∀ {O S : Type}, World O S → S → Bool
  allowed : ∀ {O S : Type}, World O S → Nat → St O S → Int × St O S
  create : ∀ {O S : Type}, World O S → O → O → Option Nat → St O S → Option O × St O S
  fromInitfunc : ∀ {O S : Type}, World O S → O → Option Nat → St O S → Option O × St O S
  createBuiltin : ∀ {O S : Type}, World O S → O → St O S → Option O × St O S
  createDynamic : ∀ {O S : Type}, World O S → O → Option O → St O S → Option O × St O S
  execDynamic : ∀ {O S : Type}, World O S → O → O → St O S → Int × St O S
  execBuiltin : ∀ {O S : Type}, World O S → O → O → St O S → Int × St O S
  moduleExec : ∀ {O S : Type}, World O S → O → St O S → Int × St O S
  init : ∀ {O S : Type}, World O S → St O S → Option O × St O S
def fns : Fns := ⟨isolated_, resolve_, swap_, exec_, multi_, allowed_, create_, fromInitfunc_, createBuiltin_, createDynamic_, execDynamic_, execBuiltin_, moduleExec_, init_⟩

structure Law (F : Fns) : Prop where
  isolated : ∀ {O S : Type} (W : World O S) s, F.isolated W s = true ↔ W.isMain s = false ∧ W.mainObmalloc s = false ∧ W.ownGil s ≠ 0
  resolve : ∀ {O S : Type} (W : World O S) name s, ResolveSays W name s (F.resolve W name s)
  swap : ∀ {O S : Type} new (s : St O S), F.swap new s = (s.context, { s with context := new })
  exec : ∀ {O S : Type} (W : World O S) mod s, ExecSays W mod s (F.exec W mod s)
  multi : ∀ {O S : Type} (W : World O S) s, F.multi W s = true ↔ 0 < W.override s ∨ W.override s = 0 ∧ W.multiInterp s = true
  allowed : ∀ {O S : Type} (W : World O S) name s, (F.multi W s.out = false → F.allowed W name s = (0, s)) ∧
    (F.multi W s.out = true → F.allowed W name s = (-1, W.eff (.formatText .importError (cs "module %s does not support loading in subinterpreters") (W.text name s.out)) s))
  create : ∀ {O S : Type} (W : World O S) name spec initfunc s, CreateSays W name spec initfunc s (F.create W name spec initfunc s)
  fromInitfunc : ∀ {O S : Type} (W : World O S) spec s, F.fromInitfunc W spec none s = (none, W.eff (.badCall 2604) s) ∧
    ∀ f, let r := F.fromInitfunc W spec (some f) s
      Then (W.call (.getName spec true) s) (fun s => r = (none, s)) fun name s =>
        (W.isStr name = false → r = (none, W.eff (.format .typeError (cs "spec name must be string, not %T") name) s)) ∧ (W.isStr name = true → r = F.create W name spec (some f) s)
  createBuiltin : ∀ {O S : Type} (W : World O S) spec s, let r := F.createBuiltin W spec s
    Then (W.call (.getName spec false) s) (fun s => r = (none, s)) fun name s =>
      (W.isStr name = false → r = (none, W.eff (.formatText .typeError (cs "name must be string, not %.200s") (W.typeName name)) s)) ∧
      (W.isStr name = true → (W.isEmpty name = true → r = (none, W.eff (.error .valueError (cs "name must not be empty")) s)) ∧ (W.isEmpty name = false → r = F.create W name spec none s))
  createDynamic : ∀ {O S : Type} (W : World O S) spec file s, DynamicSays W spec file s (F.createDynamic W spec file s)
  execDynamic : ∀ {O S : Type} (W : World O S) module mod s, F.execDynamic W module mod s = F.exec W mod s
  execBuiltin : ∀ {O S : Type} (W : World O S) module mod s, F.execBuiltin W module mod s = F.exec W mod s
  /-- PYC_MAGIC_NUMBER_TOKEN: 3666 in the first two bytes, then '\r' and '\n' -/
  moduleExec : ∀ {O S : Type} (W : World O S) module s, let r := F.moduleExec W module s
    let m := W.call (.fromWide (W.hashMode s.out)) s
    Works (W.num (.add module (cs "check_hash_based_pycs") m.1) m.2) (fun s => r = (-1, s)) fun s =>
      Works (W.num (.addInt module (cs "pyc_magic_number_token") 168627794) s) (fun s => r = (-1, s)) fun s => r = (0, s)
  init : ∀ {O S : Type} (W : World O S) s, F.init W s = W.call (.defInit impModule) s
end PyLean.CoreLibs.Ibx

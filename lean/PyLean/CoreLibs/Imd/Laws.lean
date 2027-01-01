import PyLean.CoreLibs.Imd.Model

/-! What the functions of Imd do (Python/import.c, CPython 3.15.2) -/

namespace PyLean.CoreLibs.Imd
open PyLean.CoreLibs.Flp (T cs)

section
variable {O S : Type} (W : World O S)
/-- NULL with this RuntimeError -/
def raised (t : String) (s : St O S) : Res O S (Option O) := .val none { s with exc := some (W.error .runtimeError (cs t)) }
/-- With -X importtime=2 there is a line for a module that was imported before, and the header before the first line; (rc, the state) is the answer. -/
def Shown (timeName : O → St O S → Option O × St O S) (rc : Int) (name : O) (s : St O S) (r : Int × St O S) : Prop :=
  (s.importTime ≠ 2 → r = (rc, s)) ∧
  (s.importTime = 2 → ∀ u, (s.header = 0 → u = s) → (s.header ≠ 0 → u = { W.eff (.fputs (cs "import time: self [us] | cumulative | imported package\n")) s with header := 0 }) →
    let e := timeName name u
    let line (t : T) : Int × St O S := (rc, W.eff (.fprintf (cs "import time: cached    | cached     | %*s\n") (e.2.importLevel * 2) t) e.2)
    (e.1 = none → r = line (cs "?")) ∧ ∀ o, e.1 = some o → r = line (W.bytes o))
end

structure Fns where
  acquire : ∀ {O S : Type}, World O S → St O S → St O S
  release : ∀ {O S : Type}, World O S → St O S → St O S
  reinit : ∀ {O S : Type}, World O S → St O S → St O S
  initModules : ∀ {O S : Type}, World O S → St O S → Option O × St O S
  getModules : ∀ {O S : Type}, World O S → St O S → Option O × St O S
  modulesRef : ∀ {O S : Type}, World O S → St O S → Option O × St O S
  clearModules : ∀ {O S : Type}, World O S → St O S → St O S
  getDict : ∀ {O S : Type}, World O S → Bool → St O S → Res O S (Option O)
  moduleDict : ∀ {O S : Type}, World O S → St O S → Res O S (Option O)
  setModule : ∀ {O S : Type}, World O S → O → O → St O S → Res O S Int
  setModuleString : ∀ {O S : Type}, World O S → T → O → St O S → Res O S Int
  lookup : ∀ {O S : Type}, World O S → O → St O S → Res O S (Option O)
  initLazy : ∀ {O S : Type}, World O S → St O S → Option O × St O S
  clearLazy : ∀ {O S : Type}, World O S → St O S → St O S
  timeName : ∀ {O S : Type}, World O S → O → St O S → Option O × St O S
  ensure : ∀ {O S : Type}, World O S → O → O → St O S → Int × St O S
  getModule : ∀ {O S : Type} [DecidableEq O], World O S → O → St O S → Res O S (Option O)
  addHeld : ∀ {O S : Type}, World O S → O → O → St O S → Option O × St O S
  addModule : ∀ {O S : Type}, World O S → O → St O S → Res O S (Option O)
  addRef : ∀ {O S : Type}, World O S → T → St O S → Res O S (Option O)
  addObject : ∀ {O S : Type}, World O S → O → St O S → Res O S (Option O)
  addString : ∀ {O S : Type}, World O S → T → St O S → Res O S (Option O)
  remove : ∀ {O S : Type}, World O S → O → St O S → Res O S Unit
def fns : Fns := ⟨fun W => acquire_ W, fun W => release_ W, fun W => reinit_ W, fun W => initModules_ W, fun _ => getModules_, fun W => modulesRef_ W, fun _ => clearModules_, fun W => getDict_ W, fun W => moduleDict_ W, fun W => setModule_ W, fun W => setModuleString_ W, fun W => lookup_ W, fun W => initLazy_ W, fun _ => clearLazy_, fun W => timeName_ W, fun W => ensure_ W, fun W => getModule_ W, fun W => addHeld_ W, fun W => addModule_ W, fun W => addRef_ W, fun W => addObject_ W, fun W => addString_ W, fun W => remove_ W⟩

structure Law (F : Fns) : Prop where
  acquire : ∀ {O S : Type} (W : World O S) s, F.acquire W s = W.eff .lock s
  release : ∀ {O S : Type} (W : World O S) s, F.release W s = W.eff .unlock s
  reinit : ∀ {O S : Type} (W : World O S) s, F.reinit W s = { s with lockThread := W.ident }
  initModules : ∀ {O S : Type} (W : World O S) s, let c := W.call .newDict s; F.initModules W s = (c.1, { c.2 with modules := c.1 })
  getModules : ∀ {O S : Type} (W : World O S) s, F.getModules W s = (s.modules, s)
  modulesRef : ∀ {O S : Type} (W : World O S) s, let t := W.eff .lock s
    (t.modules = none → F.modulesRef W s = (some W.nothing, W.eff .unlock t)) ∧ ∀ m, t.modules = some m → F.modulesRef W s = (some m, W.eff .unlock t)
  clearModules : ∀ {O S : Type} (W : World O S) s, s.modules ≠ none → F.clearModules W s = { s with modules := none }
  getDict : ∀ {O S : Type} (W : World O S) fatal s,
    (∀ m, s.modules = some m → F.getDict W fatal s = .val (some m) s) ∧
    (s.modules = none → (fatal = true → F.getDict W fatal s = .fatal (cs "get_modules_dict") (cs "interpreter has no modules dictionary") s) ∧ (fatal = false → F.getDict W fatal s = raised W "unable to get sys.modules" s))
  moduleDict : ∀ {O S : Type} (W : World O S) s, F.moduleDict W s = F.getDict W true s
  setModule : ∀ {O S : Type} (W : World O S) name m s,
    (s.modules = none → F.setModule W name m s = .fatal (cs "get_modules_dict") (cs "interpreter has no modules dictionary") s) ∧
    ∀ d, s.modules = some d → let c := W.num (.setItem d name m) s; F.setModule W name m s = .val c.1 c.2
  setModuleString : ∀ {O S : Type} (W : World O S) name m s,
    (s.modules = none → F.setModuleString W name m s = .fatal (cs "get_modules_dict") (cs "interpreter has no modules dictionary") s) ∧
    ∀ d, s.modules = some d → let c := W.num (.setItemString d name m) s; F.setModuleString W name m s = .val c.1 c.2
  lookup : ∀ {O S : Type} (W : World O S) name s,
    (s.modules = none → F.lookup W name s = raised W "unable to get sys.modules" s) ∧
    ∀ d, s.modules = some d → let c := W.opt (.getItem d name) s; F.lookup W name s = .val c.2.1 c.2.2
  initLazy : ∀ {O S : Type} (W : World O S) s, let p := W.call .newDict s; let l := W.call .newSet { p.2 with lazyPending := p.1 }
    F.initLazy W s = (l.1, { l.2 with lazyModules := l.1 })
  clearLazy : ∀ {O S : Type} (W : World O S) s, F.clearLazy W s = { s with lazyModules := none, lazyPending := none }
  timeName : ∀ {O S : Type} (W : World O S) name s, let c := W.call (.encode name (cs "utf-8") (cs "backslashreplace")) { s with exc := none }
    F.timeName W name s = (c.1, { c.2 with exc := s.exc })
  ensure : ∀ {O S : Type} (W : World O S) mod name s, let a := W.opt (.getAttr mod (cs "__spec__")) s
    ∀ rc t, (a.1 ≤ 0 → rc = a.1 ∧ t = a.2.2) → (0 < a.1 → (rc, t) = W.num (.isInitializing a.2.1) a.2.2) → let r := F.ensure W mod name s
      (rc < 0 → r = (rc, t)) ∧ (rc = 0 → Shown W (F.timeName W) 0 name t r) ∧
      (0 < rc → let w := W.call (.method t.importlib (cs "_lock_unlock_module") name) t
        (w.1 = none → r = (-1, w.2)) ∧ (w.1 ≠ none → Shown W (F.timeName W) rc name w.2 r))
  getModule : ∀ {O S : Type} [DecidableEq O] (W : World O S) name s c t, F.lookup W name s = .val c t → let r := F.getModule W name s
    (c = none ∨ c = some W.nothing → r = .val c t) ∧
    ∀ mod, c = some mod → mod ≠ W.nothing → let e := F.ensure W mod name t
      (e.1 < 0 → r = .val none (W.eff .trim e.2)) ∧
      (0 ≤ e.1 → ∀ again u, F.lookup W name e.2 = .val again u →
        (again = some mod → r = .val (some mod) u) ∧
        (again ≠ some mod → (u.exc ≠ none → r = .val none (W.eff .trim u)) ∧ (u.exc = none → r = .val none u)))
  addHeld : ∀ {O S : Type} (W : World O S) d name s, let g := W.opt (.getItem d name) s; let r := F.addHeld W d name s
    (g.1 < 0 → r = (none, g.2.2)) ∧
    (0 ≤ g.1 → (∀ m, g.2.1 = some m → W.isModule m = true → r = (some m, g.2.2)) ∧
      ((∀ m, g.2.1 = some m → W.isModule m = false) → let n := W.call (.newModule name) g.2.2
        (n.1 = none → r = (none, n.2)) ∧
        ∀ m, n.1 = some m → let c := W.num (.setItem d name m) n.2
          (c.1 ≠ 0 → r = (none, c.2)) ∧ (c.1 = 0 → r = (some m, c.2))))
  addModule : ∀ {O S : Type} (W : World O S) name s,
    (s.modules = none → F.addModule W name s = raised W "unable to get sys.modules" s) ∧
    ∀ d, s.modules = some d → let c := F.addHeld W d name s; F.addModule W name s = .val c.1 c.2
  addRef : ∀ {O S : Type} (W : World O S) name s, let n := W.call (.str name) s
    (n.1 = none → F.addRef W name s = .val none n.2) ∧ ∀ o, n.1 = some o → F.addRef W name s = F.addModule W o n.2
  addObject : ∀ {O S : Type} (W : World O S) name s c t, F.addModule W name s = .val c t → let r := F.addObject W name s
    (c = none → r = .val none t) ∧
    ∀ mod, c = some mod → let w := W.call (.weakref mod) t; let u := W.eff (.drop mod) w.2
      (w.1 = none → r = .val none u) ∧
      ∀ ref, w.1 = some ref → (∀ m, W.target ref u = some m → r = .val (some m) u) ∧
        (W.target ref u = none → (u.exc ≠ none → r = .val none u) ∧ (u.exc = none → r = raised W "sys.modules does not hold a strong reference to the module" u))
  addString : ∀ {O S : Type} (W : World O S) name s, let n := W.call (.str name) s
    (n.1 = none → F.addString W name s = .val none n.2) ∧ ∀ o, n.1 = some o → F.addString W name s = F.addObject W o n.2
  remove : ∀ {O S : Type} (W : World O S) name s, let s0 : St O S := { s with exc := none }; let r := F.remove W name s
    (s.modules = none → r = .fatal (cs "get_modules_dict") (cs "interpreter has no modules dictionary") s0) ∧
    ∀ d, s.modules = some d → let p := W.num (.dictPop d name) s0; let c := W.num (.delItem d name) s0
      ∀ u, (W.dictExact d = true → u = p.2) →
        (W.dictExact d = false → (∀ e, c.1 < 0 → c.2.exc = some e → W.isKeyError e = true → u = { c.2 with exc := none }) ∧ ((∀ e, c.1 < 0 → c.2.exc = some e → W.isKeyError e = false) → u = c.2)) →
        (s.exc = none → r = .val () u) ∧
        ∀ old, s.exc = some old → (u.exc = none → r = .val () { u with exc := some old }) ∧
          ∀ new, u.exc = some new → r = .val () { W.eff (.setContext new old) { u with exc := none } with exc := some new }
end PyLean.CoreLibs.Imd

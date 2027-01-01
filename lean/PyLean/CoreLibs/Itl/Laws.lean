import PyLean.CoreLibs.Itl.Model

/-! What the functions of Itl do (Python/import.c, CPython 3.15.2). `r` is always the answer with the state that is left. -/

namespace PyLean.CoreLibs.Itl
open PyLean.CoreLibs.Flp (T cs)
open PyLean.CoreLibs.Irx (Thread)

section
variable {O S : Type}
/-- After a call that gives something or NULL -/
def Then {A : Type} (c : Option A × St O S) (fails : St O S → Prop) (next : A → St O S → Prop) : Prop :=
  (c.1 = none → fails c.2) ∧ ∀ a, c.1 = some a → next a c.2
/-- After a call that gives a number, below 0 for a failure -/
def Works (c : Int × St O S) (fails next : St O S → Prop) : Prop := (c.1 < 0 → fails c.2) ∧ (0 ≤ c.1 → next c.2)
/-- u is s with v in one field of one interpreter -/
def Put (i : Nat) (f : Field) (v : Option O) (s u : St O S) : Prop :=
  u.imports i f = v ∧ (∀ j g, j ≠ i ∨ g ≠ f → u.imports j g = s.imports j g) ∧ u.exc = s.exc ∧ u.inittab = s.inittab ∧ u.table = s.table ∧ u.copy = s.copy ∧ u.out = s.out
variable (W : World O S)
/-- The text is written when verbose is not 0. -/
def Said (verbose : Int) (formatted : Bool) (t : T) (s : St O S) (next : St O S → Prop) : Prop := (verbose = 0 → next s) ∧ (verbose ≠ 0 → next (W.eff (.stderr formatted t) s))
def BootSays (t : Thread) (s : St O S) (r : Option O × St O S) : Prop :=
  let null (s : St O S) : Prop := r = (none, s)
  Then (W.call (.text (cs "_imp")) s) null fun name s => Then (W.call (.attrs (cs "name") name) s) null fun attrs s => Then (W.call (.namespace' attrs) s) null fun spec s =>
    Then (W.call (.createBuiltin t name spec none) s) null fun mod s => Works (W.num (.exec mod) s) null fun s => r = (some mod, s)
def ExternalSays (interp : Nat) (s : St O S) (r : Int × St O S) : Prop :=
  Then (W.call (.method (s.imports interp .importlib) (cs "_install_external_importers") []) s) (fun s => r = (-1, s)) fun _ s => r = (0, s)
def ZipSays (verbose : Int) (s : St O S) (r : Int × St O S) : Prop :=
  Then (W.call (.sysAttr (cs "path_hooks")) s) (fun s => r = (-1, s)) fun hooks s => Said W verbose false (cs "# installing zipimport hook\n") s fun s =>
    let z := W.call (.importAttr (cs "zipimport") (cs "zipimporter")) s
    (z.1 = none → Said W verbose false (cs "# can't import zipimport.zipimporter\n") { z.2 with exc := none } fun s => r = (0, s)) ∧
    ∀ i, z.1 = some i → Works (W.num (.insert hooks 0 i) z.2) (fun s => r = (-1, s)) fun s => Said W verbose false (cs "# installed zipimport hook\n") s fun s => r = (0, s)
/-- Each field that is not NULL becomes NULL, and then the reference goes, one field after the other. -/
def Clears (interp : Nat) : List Field → St O S → St O S → Prop
  | [], s, r => r = s
  | f :: l, s, r => (s.imports interp f = none → Clears interp l s r) ∧ ∀ o, s.imports interp f = some o → ∀ u, Put interp f none s u → Clears interp l (W.eff (.drop o) u) r
/-- An attribute of sys becomes None, and a failure is told by the hook for exceptions that cannot be raised. -/
def Off (interp : Nat) (verbose : Int) (name t : T) (s : St O S) (next : St O S → Prop) : Prop :=
  Works (W.num (.clearAttr interp name verbose) s) (fun s => next (W.eff (.unraisable t) s)) next
end

structure Fns where
  boot : ∀ {O S : Type}, World O S → Thread → St O S → Option O × St O S
  initLib : ∀ {O S : Type}, World O S → Thread → O → St O S → Int × St O S
  initLibExternal : ∀ {O S : Type}, World O S → Nat → St O S → Int × St O S
  init : ∀ {O S : Type}, World O S → St O S → Status × St O S
  fini : ∀ {O S : Type}, World O S → St O S → St O S
  fini2 : ∀ {O S : Type}, World O S → St O S → St O S
  initCore : ∀ {O S : Type}, World O S → Thread → O → Int → St O S → Status × St O S
  isInit : ∀ {O S : Type}, Nat → St O S → Int
  clearCore : ∀ {O S : Type}, World O S → Nat → St O S → St O S
  finiCore : ∀ {O S : Type}, World O S → Nat → St O S → St O S
  initZip : ∀ {O S : Type}, World O S → Thread → Int → St O S → Int × St O S
  initExternal : ∀ {O S : Type}, World O S → Thread → St O S → Status × St O S
  finiExternal : ∀ {O S : Type}, World O S → Nat → St O S → St O S
def fns : Fns := ⟨boot_, initLib_, initLibExternal_, init_, fini_, fini2_, initCore_, isInit_, clearCore_, finiCore_, initZip_, initExternal_, finiExternal_⟩

section
variable {O S : Type} (F : Fns) (W : World O S)
def LibSays (t : Thread) (sysmod : O) (s : St O S) (r : Int × St O S) : Prop :=
  let fails (s : St O S) : Prop := r = (-1, s)
  let verbose := W.verbose t.interp s.out
  Said W verbose true (cs "import _frozen_importlib # frozen\n") s fun s => let a := W.num (.importFrozen (cs "_frozen_importlib")) s
    (a.1 ≤ 0 → fails a.2) ∧ (0 < a.1 → Then (W.call (.addModule (cs "_frozen_importlib")) a.2) fails fun lib s => ∀ u, Put t.interp .importlib (some lib) s u →
      Said W verbose true (cs "import _imp # builtin\n") u fun s => Then (F.boot W t s) fails fun imp s => Works (W.num (.setModule (cs "_imp") imp) s) fails fun s =>
        Then (W.call (.method (some lib) (cs "_install") [sysmod, imp]) s) fails fun _ s => r = (0, s))
def InitExternalSays (t : Thread) (s : St O S) (r : Status × St O S) : Prop :=
  let a := F.initLibExternal W t.interp s
  (a.1 ≠ 0 → r = (.error (some (cs "_PyImport_InitExternal")) (cs "external importer setup failed"), W.eff (.print (some t)) a.2)) ∧
  (a.1 = 0 → let b := F.initZip W t (W.verbose t.interp s.out) a.2
    (b.1 ≠ 0 → r = (.error (some (cs "_PyImport_InitExternal")) (cs "initializing zipimport failed"), W.eff (.print none) b.2)) ∧ (b.1 = 0 → r = (.ok, b.2)))
end

structure Law (F : Fns) : Prop where
  boot : ∀ {O S : Type} (W : World O S) t s, BootSays W t s (F.boot W t s)
  initLib : ∀ {O S : Type} (W : World O S) t sysmod s, LibSays F W t sysmod s (F.initLib W t sysmod s)
  initLibExternal : ∀ {O S : Type} (W : World O S) interp s, ExternalSays W interp s (F.initLibExternal W interp s)
  init : ∀ {O S : Type} (W : World O S) s, (s.inittab ≠ none → F.init W s = (.error (some (cs "_PyImport_Init")) (cs "global import state already initialized"), s)) ∧
    (s.inittab = none → let a := W.num .initTable s
      (a.1 ≠ 0 → F.init W s = (.error none (cs "memory allocation failed"), a.2)) ∧ (a.1 = 0 → F.init W s = (.ok, a.2)))
  fini : ∀ {O S : Type} (W : World O S) s, F.fini W s = W.eff .finiTable (W.eff .cacheClear s)
  fini2 : ∀ {O S : Type} (W : World O S) s, F.fini2 W s = { W.eff (.free s.copy) { s with table := W.static' } with copy := none }
  initCore : ∀ {O S : Type} (W : World O S) t sysmod s, F.initCore W t sysmod 0 s = (.ok, s) ∧ ∀ n, n ≠ 0 →
    Works (F.initLib W t sysmod s) (fun u => F.initCore W t sysmod n s = (.error (some (cs "_PyImport_InitCore")) (cs "failed to initialize importlib"), u)) fun u => F.initCore W t sysmod n s = (.ok, u)
  isInit : ∀ {O S : Type} interp (s : St O S), (s.imports interp .modules = none → F.isInit interp s = 0) ∧ (s.imports interp .modules ≠ none → F.isInit interp s = 1)
  clearCore : ∀ {O S : Type} (W : World O S) interp s, Clears W interp [.modules, .modulesByIndex, .importlib, .importFunc, .lazyImportFunc, .lazyPending, .lazyModules, .lazyFilter] s (F.clearCore W interp s)
  finiCore : ∀ {O S : Type} (W : World O S) interp s, Off W interp (W.verbose interp s.out) (cs "meta_path") (cs "Exception ignored while clearing sys.meta_path") s fun u =>
    Off W interp (W.verbose interp s.out) (cs "modules") (cs "Exception ignored while clearing sys.modules") u fun u => F.finiCore W interp s = F.clearCore W interp u
  initZip : ∀ {O S : Type} (W : World O S) t verbose s, ZipSays W verbose s (F.initZip W t verbose s)
  initExternal : ∀ {O S : Type} (W : World O S) t s, InitExternalSays F W t s (F.initExternal W t s)
  finiExternal : ∀ {O S : Type} (W : World O S) interp s, Off W interp (W.verbose interp s.out) (cs "path_importer_cache") (cs "Exception ignored while clearing sys.path_importer_cache") s fun u =>
    Off W interp (W.verbose interp s.out) (cs "path_hooks") (cs "Exception ignored while clearing sys.path_hooks") u fun u => F.finiExternal W interp s = u
end PyLean.CoreLibs.Itl

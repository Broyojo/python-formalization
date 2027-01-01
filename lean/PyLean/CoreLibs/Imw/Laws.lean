import PyLean.CoreLibs.Imw.Model

/-! What the functions of Imw do (Python/import.c, CPython 3.15.2) -/

namespace PyLean.CoreLibs.Imw
open PyLean.CoreLibs.Flp (T cs)

section
variable {O S : Type} (W : World O S)
/-- The result is NULL with this exception in the place of the one before; nothing else changes. -/
def Refused {A : Type} (bad : A) (c : Cls) (t : String) (s : St O S) (r : A × St O S) : Prop := r = (bad, { s with exc := some (W.error c (cs t)) })
/-- How a step goes on: with NULL the whole result is NULL, else `next` tells the result. -/
def Then {A : Type} (c : Option O × St O S) (r : Option A × St O S) (next : O → St O S → Prop) : Prop :=
  (c.1 = none → r = (none, c.2)) ∧ ∀ o, c.1 = some o → next o c.2
/-- The globals and the builtins of PyImport_Import() -/
def Found (s : St O S) (r : Option (O × O) × St O S) : Prop :=
  let g := W.call .globals s
  (∀ x, g.1 = some x → Then (W.call (.getItem x (cs "__builtins__")) g.2) r fun b u => r = (some (x, b), u)) ∧
  (g.1 = none → g.2.exc ≠ none → r = (none, g.2)) ∧
  (g.1 = none → g.2.exc = none → Then (W.call .newDict g.2) r fun x t => Then (W.call (.ensureBuiltins x) t) r fun b u => r = (some (x, b), u))
/-- The function `__import__` of these builtins -/
def Func (builtins : O) (s : St O S) (r : Option O × St O S) : Prop :=
  let i := W.call (.getItem builtins (cs "__import__")) s
  (W.isDict builtins = true → (i.1 = none → r = (none, W.eff (.keyErrorId (cs "__import__")) i.2)) ∧ ∀ f, i.1 = some f → r = (some f, i.2)) ∧
  (W.isDict builtins = false → r = W.call (.getAttr builtins (cs "__import__")) s)
/-- PyImport_Import(): the answer of `__import__` is not looked at, but for NULL; what the modules have under this name is the result. -/
def Imports (name : O) (s : St O S) (r : Option O × St O S) : Prop :=
  Then (W.call .newList s) r fun fromlist s => ∀ f, Found W s f → (f.1 = none → r = (none, f.2)) ∧
    ∀ globals builtins, f.1 = some (globals, builtins) → ∀ i, Func W builtins f.2 i →
      Then i r fun imp s => Then (W.call (.importCall imp name globals globals fromlist 0) s) r fun _ s =>
        let m := W.call (.lookup name) s
        (m.1 = none → m.2.exc = none → r = (none, W.eff (.keyError name) m.2)) ∧ (m.1 ≠ none ∨ m.2.exc ≠ none → r = m)
/-- The hooks are asked one after the other, `left` of them from number j on: each answer that is not NULL ends it, and so does each exception that is no ImportError, and no exception; an ImportError is dropped. -/
inductive Asks (hooks p : O) : Nat → Nat → St O S → End O × St O S → Prop
  | all (j s) : Asks hooks p j 0 s (.nobody, s)
  | noHook {j left s t} : W.call (.listItem hooks j) s = (none, t) → Asks hooks p j (left + 1) s (.error, t)
  | gives {j left s hook t o u} : W.call (.listItem hooks j) s = (some hook, t) → W.call (.call hook p) t = (some o, u) → Asks hooks p j (left + 1) s (.importer o, u)
  | raises {j left s hook t u} : W.call (.listItem hooks j) s = (some hook, t) → W.call (.call hook p) t = (none, u) → (∀ e, u.exc = some e → W.isImportError e = false) → Asks hooks p j (left + 1) s (.error, u)
  | next {j left s hook t u e r} : W.call (.listItem hooks j) s = (some hook, t) → W.call (.call hook p) t = (none, u) → u.exc = some e → W.isImportError e = true → Asks hooks p (j + 1) left { u with exc := none } r → Asks hooks p j (left + 1) s r
/-- The texts become str and are appended in order. -/
inductive Adds (list : O) : List T → St O S → Option O × St O S → Prop
  | all (s) : Adds list [] s (some list, s)
  | noStr {t l s u} : W.call (.str t) s = (none, u) → Adds list (t :: l) s (none, u)
  | noAppend {t l s o u n v} : W.call (.str t) s = (some o, u) → W.num (.append list o) u = (n, v) → n < 0 → Adds list (t :: l) s (none, v)
  | next {t l s o u n v r} : W.call (.str t) s = (some o, u) → W.num (.append list o) u = (n, v) → 0 ≤ n → Adds list l v r → Adds list (t :: l) s r
end

structure Fns where
  import' : ∀ {O S : Type}, World O S → O → St O S → Option O × St O S
  importModule : ∀ {O S : Type}, World O S → T → St O S → Option O × St O S
  noBlock : ∀ {O S : Type}, World O S → T → St O S → Option O × St O S
  importLevel : ∀ {O S : Type}, World O S → T → Option O → Option O → Option O → Int → St O S → Option O × St O S
  attr : ∀ {O S : Type}, World O S → O → O → St O S → Option O × St O S
  attrString : ∀ {O S : Type}, World O S → T → T → St O S → Option O × St O S
  reload : ∀ {O S : Type}, World O S → O → St O S → Option O × St O S
  pathImporter : ∀ {O S : Type}, World O S → O → O → O → St O S → Option O × St O S
  importer : ∀ {O S : Type}, World O S → O → St O S → Option O × St O S
  setFilter : ∀ {O S : Type} [DecidableEq O], World O S → Option O → St O S → Int × St O S
  getFilter : ∀ {O S : Type}, World O S → St O S → Option O × St O S
  setMode : ∀ {O S : Type}, World O S → Int → St O S → Int × St O S
  getMode : ∀ {O S : Type}, World O S → St O S → Int × St O S
  getDlopen : ∀ {O S : Type}, World O S → St O S → Int × St O S
  setDlopen : ∀ {O S : Type}, World O S → Int → St O S → St O S
  initDefault : ∀ {O S : Type}, World O S → St O S → Int × St O S
  isDefault : ∀ {O S : Type} [DecidableEq O], World O S → Option O → St O S → Int × St O S
  isDefaultLazy : ∀ {O S : Type} [DecidableEq O], World O S → Option O → St O S → Int × St O S
  lockHeld : ∀ {O S : Type}, World O S → St O S → Option O × St O S
  acquireLock : ∀ {O S : Type}, World O S → St O S → Option O × St O S
  releaseLock : ∀ {O S : Type}, World O S → St O S → Option O × St O S
  suffixes : ∀ {O S : Type}, World O S → St O S → Option O × St O S
  initFrozen : ∀ {O S : Type}, World O S → O → St O S → Option O × St O S
  overrideFrozen : ∀ {O S : Type}, World O S → Int → St O S → Option O × St O S
  overrideMulti : ∀ {O S : Type}, World O S → Int → St O S → Option O × St O S
  sourceHash : ∀ {O S : Type}, World O S → Int → List Nat → St O S → Option O × St O S
def fns : Fns := ⟨fun W => import_ W, fun W => importModule_ W, fun W => noBlock_ W, fun W => importLevel_ W, fun W => attr_ W, fun W => attrString_ W, fun W => reload_ W, fun W => pathImporter_ W, fun W => importer_ W, fun W => setFilter_ W, fun _ => getFilter_, fun _ => setMode_, fun _ => getMode_, fun _ => getDlopen_, fun _ => setDlopen_, fun W => initDefault_ W, fun _ => isDefault_, fun _ => isDefaultLazy_, fun W => lockHeld_ W, fun W => acquireLock_ W, fun W => releaseLock_ W, fun W => suffixes_ W, fun W => initFrozen_ W, fun W => overrideFrozen_ W, fun W => overrideMulti_ W, fun W => sourceHash_ W⟩

structure Law (F : Fns) : Prop where
  import' : ∀ {O S : Type} (W : World O S) name s, Imports W name s (F.import' W name s)
  importModule : ∀ {O S : Type} (W : World O S) name s, let r := F.importModule W name s; Then (W.call (.str name) s) r fun o t => r = F.import' W o t
  noBlock : ∀ {O S : Type} (W : World O S) name s, let w := W.num (.warn (cs "PyImport_ImportModuleNoBlock() is deprecated and scheduled for removal in Python 3.15. Use PyImport_ImportModule() instead.") 1) s
    (w.1 ≠ 0 → F.noBlock W name s = (none, w.2)) ∧ (w.1 = 0 → F.noBlock W name s = F.importModule W name w.2)
  importLevel : ∀ {O S : Type} (W : World O S) name globals locals fromlist level s, let r := F.importLevel W name globals locals fromlist level s
    Then (W.call (.str name) s) r fun o t => r = W.call (.importLevel o globals locals fromlist level) t
  attr : ∀ {O S : Type} (W : World O S) modname attrname s, let r := F.attr W modname attrname s
    Then (F.import' W modname s) r fun m t => r = W.call (.getAttrO m attrname) t
  attrString : ∀ {O S : Type} (W : World O S) modname attrname s, let r := F.attrString W modname attrname s
    Then (W.call (.str modname) s) r fun m t => Then (W.call (.str attrname) t) r fun a u => r = F.attr W m a u
  reload : ∀ {O S : Type} (W : World O S) m s, let r := F.reload W m s; let g := W.call (.getModule (cs "importlib")) s
    (∀ i, g.1 = some i → r = W.call (.method i (cs "reload") m) g.2) ∧ (g.1 = none → g.2.exc ≠ none → r = (none, g.2)) ∧
    (g.1 = none → g.2.exc = none → Then (F.importModule W (cs "importlib") g.2) r fun i t => r = W.call (.method i (cs "reload") m) t)
  pathImporter : ∀ {O S : Type} (W : World O S) cache hooks p s, let r := F.pathImporter W cache hooks p s
    (W.isList hooks = false → Refused W none .runtimeError "sys.path_hooks is not a list" s r) ∧
    (W.isList hooks = true → W.isDict cache = false → Refused W none .runtimeError "sys.path_importer_cache is not a dict" s r) ∧
    (W.isList hooks = true → W.isDict cache = true → let n := W.num (.listSize hooks) s
      (n.1 < 0 → r = (none, n.2)) ∧
      (0 ≤ n.1 → let g := W.opt (.getRef cache p) n.2
        (g.1 ≠ 0 → r = (g.2.1, g.2.2)) ∧
        (g.1 = 0 → let b := W.num (.setItem cache p W.nothing) g.2.2
          (b.1 ≠ 0 → r = (none, b.2)) ∧
          (b.1 = 0 → ∀ e u, Asks W hooks p 0 n.1.toNat b.2 (e, u) →
            (e = .error → r = (none, u)) ∧ (e = .nobody → r = (some W.nothing, u)) ∧
            ∀ o, e = .importer o → let c := W.num (.setItem cache p o) u; (c.1 < 0 → r = (none, c.2)) ∧ (0 ≤ c.1 → r = (some o, c.2))))))
  importer : ∀ {O S : Type} (W : World O S) p s, let r := F.importer W p s
    Then (W.call (.sysAttr (cs "path_importer_cache")) s) r fun cache t => Then (W.call (.sysAttr (cs "path_hooks")) t) r fun hooks u => r = F.pathImporter W cache hooks p u
  setFilter : ∀ {O S : Type} [DecidableEq O] (W : World O S) filter s, let r := F.setFilter W filter s
    (filter = none ∨ filter = some W.nothing → r = (0, { s with filter := none })) ∧
    ∀ f, filter = some f → f ≠ W.nothing → (W.callable f = true → r = (0, { s with filter := some f })) ∧ (W.callable f = false → Refused W (-1) .valueError "filter provided but is not callable" s r)
  getFilter : ∀ {O S : Type} (W : World O S) s, F.getFilter W s = (s.filter, s)
  setMode : ∀ {O S : Type} (W : World O S) n s, F.setMode W n s = (0, { s with mode := n })
  getMode : ∀ {O S : Type} (W : World O S) s, F.getMode W s = (s.mode, s)
  getDlopen : ∀ {O S : Type} (W : World O S) s, F.getDlopen W s = (s.dlopen, s)
  setDlopen : ∀ {O S : Type} (W : World O S) n s, F.setDlopen W n s = { s with dlopen := n }
  initDefault : ∀ {O S : Type} (W : World O S) s, let r := F.initDefault W s; let a := W.opt (.getRefString W.builtins (cs "__import__")) s
    (a.1 ≤ 0 → r = (-1, a.2.2)) ∧ (0 < a.1 → let b := W.opt (.getRefString W.builtins (cs "__lazy_import__")) { a.2.2 with importFunc := a.2.1 }
      (b.1 ≤ 0 → r = (-1, b.2.2)) ∧ (0 < b.1 → r = (0, { b.2.2 with lazyImportFunc := b.2.1 })))
  isDefault : ∀ {O S : Type} [DecidableEq O] (W : World O S) f s, (f = s.importFunc → F.isDefault W f s = (1, s)) ∧ (f ≠ s.importFunc → F.isDefault W f s = (0, s))
  isDefaultLazy : ∀ {O S : Type} [DecidableEq O] (W : World O S) f s, (f = s.lazyImportFunc → F.isDefaultLazy W f s = (1, s)) ∧ (f ≠ s.lazyImportFunc → F.isDefaultLazy W f s = (0, s))
  lockHeld : ∀ {O S : Type} (W : World O S) s, (s.locked = true → F.lockHeld W s = (some W.true_, s)) ∧ (s.locked = false → F.lockHeld W s = (some W.false_, s))
  acquireLock : ∀ {O S : Type} (W : World O S) s, F.acquireLock W s = (some W.nothing, W.eff .lock s)
  releaseLock : ∀ {O S : Type} (W : World O S) s, (s.mine = true → F.releaseLock W s = (some W.nothing, W.eff .unlock s)) ∧ (s.mine = false → Refused W none .runtimeError "not holding the import lock" s (F.releaseLock W s))
  suffixes : ∀ {O S : Type} (W : World O S) s, let r := F.suffixes W s; Then (W.call .newList s) r fun l t => Adds W l W.suffixes t r
  initFrozen : ∀ {O S : Type} (W : World O S) name s, let r := F.initFrozen W name s; let n := W.num (.importFrozen name) s
    (n.1 < 0 → r = (none, n.2)) ∧ (n.1 = 0 → r = (some W.nothing, n.2)) ∧ (0 < n.1 → r = W.call (.addModule name) n.2)
  overrideFrozen : ∀ {O S : Type} (W : World O S) n s, F.overrideFrozen W n s = (some W.nothing, { s with overrideFrozen := n })
  overrideMulti : ∀ {O S : Type} (W : World O S) n s, let r := F.overrideMulti W n s
    (W.main = true → Refused W none .runtimeError "_imp._override_multi_interp_extensions_check() cannot be used in the main interpreter" s r) ∧
    (W.main = false → W.gilDisabled = true → Refused W none .runtimeError "_imp._override_multi_interp_extensions_check() cannot be used in the free-threaded build" s r) ∧
    (W.main = false → W.gilDisabled = false → r = W.call (.long s.overrideMulti) { s with overrideMulti := n })
  sourceHash : ∀ {O S : Type} (W : World O S) key source s, ∀ l : List Nat, l.length = 8 → (∀ i, i < 8 → l[i]? = some (W.keyedHash (key % 2 ^ 64).toNat source / 256 ^ i % 256)) → F.sourceHash W key source s = W.call (.bytes l) s
end PyLean.CoreLibs.Imw

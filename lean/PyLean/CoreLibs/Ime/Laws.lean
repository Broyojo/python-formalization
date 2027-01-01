import PyLean.CoreLibs.Ime.Model

/-! What the functions of Ime do (Python/import.c, CPython 3.15.2) -/

namespace PyLean.CoreLibs.Ime
open PyLean.CoreLibs.Flp (T cs)
open PyLean.CoreLibs.Imf (Status)

section
variable {O I S R : Type} (W : World O I S)
/-- How a step goes on: with NULL the whole result is `bad` in the state that the step leaves, else `next` tells it. -/
def Then (bad : R) (c : Option O × St O S) (r : R × St O S) (next : O → St O S → Prop) : Prop :=
  (c.1 = none → r = (bad, c.2)) ∧ ∀ o, c.1 = some o → next o c.2
/-- The same, where the process can end -/
def Goes (c : Option O × St O S) (r : Res O S) (next : O → St O S → Prop) : Prop :=
  (c.1 = none → r = .val none c.2) ∧ ∀ o, c.1 = some o → next o c.2
/-- The file is found out of the cached path: what `_bootstrap_external._get_sourcefile(cpath)` of importlib gives; a failure is NULL without an exception. -/
def Source (cpath : O) (s : St O S) (r : Option O × St O S) : Prop :=
  let e := W.call (.getAttr W.importlib (b8 "_bootstrap_external")) s
  (e.1 = none → r = (none, { e.2 with exc := none })) ∧
  ∀ x, e.1 = some x → let g := W.call (.methodOne x (cs "_get_sourcefile") cpath) e.2
    (g.1 = none → r = (none, { g.2 with exc := none })) ∧ (g.1 ≠ none → r = g)
/-- A package gets a new empty list as `__path__` first; `next` tells how it goes on. -/
def Package (isPackage : Bool) (name : O) (s : St O S) (r : Int × St O S) (next : St O S → Prop) : Prop :=
  (isPackage = false → next s) ∧
  (isPackage = true → Then (-1) (W.call (.addModule name) s) r fun m s => Then (-1) (W.call .newList s) r fun l s =>
    let n := W.num (.setItemString (W.dict m) (b8 "__path__") l) s
    (n.1 ≠ 0 → r = (-1, n.2)) ∧ (n.1 = 0 → next n.2))
/-- `__origname__` is the last step. -/
def Named (d o : O) (s : St O S) (r : Int × St O S) : Prop :=
  let n := W.num (.setItemString d (b8 "__origname__") o) s
  (n.1 ≠ 0 → r = (-1, n.2)) ∧ (n.1 = 0 → r = (1, n.2))
end
/-- x is co or a code object in it, in any depth, and co, x and each code object on the way between them have a file name with the text of old. -/
inductive Reached {O : Type} (C : Codes O) (old : O) (names : O → O) : O → O → Prop
  | here {co : O} : C.text (names co) = C.text old → Reached C old names co co
  | inner {co k x : O} : C.text (names co) = C.text old → k ∈ C.consts co → C.isCode k = true → Reached C old names k x → Reached C old names co x

structure Fns where
  magicNumber : Int
  magicTag : Bytes
  moduleDict : ∀ {O I S : Type}, World O I S → O → St O S → Option O × St O S
  exec : ∀ {O I S : Type}, World O I S → O → O → O → St O S → Option O × St O S
  execObject : ∀ {O I S : Type}, World O I S → O → O → Option O → Option O → St O S → Option O × St O S
  execPaths : ∀ {O I S : Type}, World O I S → Bytes → O → Option Bytes → Option Bytes → St O S → Res O S
  execModule : ∀ {O I S : Type}, World O I S → Bytes → O → St O S → Res O S
  execEx : ∀ {O I S : Type}, World O I S → Bytes → O → Option Bytes → St O S → Res O S
  frozen : ∀ {O I S : Type}, World O I S → O → St O S → Int × St O S
  frozenName : ∀ {O I S : Type}, World O I S → Bytes → St O S → Int × St O S
  loader : ∀ {O I S : Type}, World O I S → Bytes → St O S → Option O × St O S
  externalLoader : ∀ {O I S : Type}, World O I S → Bytes → St O S → Option O × St O S
  bless : ∀ {O I S : Type}, World O I S → O → St O S → Option O × St O S
  moduleRepr : ∀ {O I S : Type}, World O I S → O → St O S → Option O × St O S
  update : ∀ {O : Type} [DecidableEq O], Codes O → O → O → O → (O → O) → O → O
  updateCompiled : ∀ {O : Type} [DecidableEq O], Codes O → O → O → (O → O) → O → O
def fns : Fns := ⟨magicNumber_, magicTag_, fun W => moduleDict_ W, fun W => exec_ W, fun W => execObject_ W, fun W => execPaths_ W, fun W => execModule_ W, fun W => execEx_ W, fun W => frozen_ W, fun W => frozenName_ W, fun W => loader_ W, fun W => externalLoader_ W, fun W => bless_ W, fun W => moduleRepr_ W, fun C => update_ C, fun C => updateCompiled_ C⟩

structure Law (F : Fns) : Prop where
  magicNumber : F.magicNumber = 168627794
  magicTag : F.magicTag = b8 "cpython-315"
  moduleDict : ∀ {O I S : Type} (W : World O I S) name s, let r := F.moduleDict W name s
    Then none (W.call (.addModule name) s) r fun m s => let c := W.num (.contains (W.dict m) (cs "__builtins__")) s
      (c.1 < 0 → r = (none, W.eff (.remove name) c.2)) ∧ (0 < c.1 → r = (some (W.dict m), c.2)) ∧
      (c.1 = 0 → let t := W.num (.setItem (W.dict m) (cs "__builtins__") (W.builtins c.2)) c.2
        (t.1 < 0 → r = (none, W.eff (.remove name) t.2)) ∧ (0 ≤ t.1 → r = (some (W.dict m), t.2)))
  exec : ∀ {O I S : Type} (W : World O I S) name dict code s, let r := F.exec W name dict code s; let e := W.call (.eval code dict dict) s
    (e.1 = none → r = (none, W.eff (.remove name) e.2)) ∧
    (e.1 ≠ none → let m := W.call (.lookup name) e.2
      (m.1 = none → m.2.exc = none → r = (none, W.eff (.format .importError (cs "Loaded module %R not found in sys.modules") name) m.2)) ∧
      (m.1 ≠ none ∨ m.2.exc ≠ none → r = m))
  execObject : ∀ {O I S : Type} (W : World O I S) name co pathname cpathname s, let r := F.execObject W name co pathname cpathname s
    Then none (F.moduleDict W name s) r fun d s => ∀ path args, (pathname = none → path = W.filename co s) → (∀ p, pathname = some p → path = p) →
      (cpathname = none → args = [d, name, path]) → (∀ c, cpathname = some c → args = [d, name, path, c]) →
      Then none (W.call (.getAttr W.importlib (b8 "_bootstrap_external")) s) r fun external s =>
        Then none (W.call (.methodObjs external (cs "_fix_up_module") args) s) r fun _ s => r = F.exec W name d co s
  execPaths : ∀ {O I S : Type} (W : World O I S) name co pathname cpathname s, let r := F.execPaths W name co pathname cpathname s
    Goes (W.call (.str name) s) r fun n s =>
      let run (path cpath : Option O) (s : St O S) : Prop := let e := F.execObject W n co path cpath s; r = .val e.1 e.2
      (cpathname = none → (pathname = none → run none none s) ∧ ∀ p, pathname = some p → Goes (W.call (.decodeFs p) s) r fun p s => run (some p) none s) ∧
      ∀ c, cpathname = some c → Goes (W.call (.decodeFs c) s) r fun c s =>
        (∀ p, pathname = some p → Goes (W.call (.decodeFs p) s) r fun p s => run (some p) (some c) s) ∧
        (pathname = none → (W.interp = false → r = .fatal (cs "PyImport_ExecCodeModuleWithPathnames") (cs "no current interpreter") s) ∧
          (W.interp = true → ∀ p t, Source W c s (p, t) → run p (some c) t))
  execModule : ∀ {O I S : Type} (W : World O I S) name co s, F.execModule W name co s = F.execPaths W name co none none s
  execEx : ∀ {O I S : Type} (W : World O I S) name co pathname s, F.execEx W name co pathname s = F.execPaths W name co pathname none s
  frozen : ∀ {O I S : Type} (W : World O I S) name s, let r := F.frozen W name s; let f := W.find name s; let status := f.1; let info := f.2.1; let s := f.2.2
    (status = .notFound ∨ status = .disabled ∨ status = .badName → r = (0, s)) ∧
    (status = .excluded ∨ status = .invalid → r = (-1, W.eff (.frozenError status name) s)) ∧
    (status = .okay → Then (-1) (W.call (.unmarshal info) s) r fun co s => Package W info.isPackage name s r fun s =>
      Then (-1) (F.moduleDict W name s) r fun d s => Then (-1) (F.exec W name d co s) r fun _ s =>
        (info.origname = none → Named W d W.nothing s r) ∧
        ∀ t, info.origname = some t → Then (-1) (W.call (.str t) s) r fun o s => Named W d o s r)
  frozenName : ∀ {O I S : Type} (W : World O I S) name s, let r := F.frozenName W name s
    Then (-1) (W.call (.intern name) s) r fun n s => r = F.frozen W n s
  loader : ∀ {O I S : Type} (W : World O I S) name s, F.loader W name s = W.call (.getAttr W.importlib name) s
  externalLoader : ∀ {O I S : Type} (W : World O I S) name s, let r := F.externalLoader W name s
    Then none (W.call (.getAttr W.importlib (b8 "_bootstrap_external")) s) r fun e s => r = W.call (.getAttr e name) s
  bless : ∀ {O I S : Type} (W : World O I S) globals s, let r := F.bless W globals s
    Then none (W.call (.getAttr W.importlib (b8 "_bootstrap_external")) s) r fun e s => r = W.call (.methodFormat e (b8 "_bless_my_loader") (b8 "O") [globals]) s
  moduleRepr : ∀ {O I S : Type} (W : World O I S) m s, F.moduleRepr W m s = W.call (.methodFormat W.importlib (b8 "_module_repr") (b8 "O") [m]) s
  update : ∀ {O : Type} [DecidableEq O] (C : Codes O) co old new names x,
    (Reached C old names co x → F.update C co old new names x = new) ∧ (¬Reached C old names co x → F.update C co old new names x = names x)
  updateCompiled : ∀ {O : Type} [DecidableEq O] (C : Codes O) co new names,
    (C.text (names co) = C.text new → F.updateCompiled C co new names = names) ∧
    (C.text (names co) ≠ C.text new → F.updateCompiled C co new names = F.update C co (names co) new names)
end PyLean.CoreLibs.Ime

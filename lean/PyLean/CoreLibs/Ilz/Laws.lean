import PyLean.CoreLibs.Ilz.Model

/-! What the functions of Ilz do (Python/import.c, CPython 3.15.2). `r` is always the answer with the state that is left; a step is told with what follows when it fails and what follows else. -/

namespace PyLean.CoreLibs.Ilz
open PyLean.CoreLibs.Flp (T cs)

section
variable {O S : Type}
/-- After a call that gives an object -/
def Then {A : Type} (c : Option A × St O S) (bad : St O S → Prop) (next : A → St O S → Prop) : Prop :=
  (c.1 = none → bad c.2) ∧ ∀ a, c.1 = some a → next a c.2
/-- After a look that can fail, find nothing, or find an object -/
def Finds (g : Got O × St O S) (bad miss : St O S → Prop) (next : O → St O S → Prop) : Prop :=
  (g.1 = .bad → bad g.2) ∧ (g.1 = .missing → miss g.2) ∧ ∀ o, g.1 = .found o → next o g.2
/-- After a call that gives a number, below 0 for a failure -/
def Works (c : Int × St O S) (bad next : St O S → Prop) : Prop := (c.1 < 0 → bad c.2) ∧ (0 ≤ c.1 → next c.2)
/-- After a part of a name has been made into a str -/
def Cut (c : Except O O) (s : St O S) (bad : St O S → Prop) (next : O → Prop) : Prop :=
  (∀ x, c = .error x → bad { s with exc := some x }) ∧ ∀ o, c = .ok o → next o

variable (W : World O S)
/-- Whether `_initializing` of a spec, read from the object itself, says that the import is over: it is not there, or it is False. -/
def Ready (spec : O) (s : St O S) : Prop :=
  W.inlineValues spec s.out = true ∧ ∃ i, W.inlineAttr spec (W.id (cs "_initializing")) s.out = some i ∧ (i = none ∨ i = some W.no)
/-- What lazy_modules_add() finds for a module: a failure, that it is there and ready, or that it is not -/
def Loaded (m : Option O) (s : St O S) (bad yes no : St O S → Prop) : Prop :=
  (m = none ∨ m = some W.nothing → no s) ∧ ∀ o, m = some o → o ≠ W.nothing →
    (W.isModule o s.out = false → yes s) ∧
    (W.isModule o s.out = true → Finds (W.get (.item (W.dict o) (W.id (cs "__spec__"))) s) bad yes fun spec s =>
      (spec = W.nothing ∨ Ready W spec s → yes s) ∧ (spec ≠ W.nothing → ¬Ready W spec s → no s))
def AddSays (wants : Bool) (name : O) (s : St O S) (r : Int × Option (Option O) × St O S) : Prop :=
  let m := W.call (.lookup name) s
  (m.1 = none → m.2.exc ≠ none → r = (-1, none, m.2)) ∧
  (m.1 ≠ none ∨ m.2.exc = none → ∀ stored, (wants = true → stored = some m.1) → (wants = false → stored = none) →
    Loaded W m.1 m.2 (fun s => r = (-1, none, s)) (fun s => r = (0, stored, s)) fun s =>
      (s.lazyModules = none → r = (0, stored, s)) ∧ ∀ l, s.lazyModules = some l → let a := W.num (.setAdd l name) s; r = (a.1, stored, a.2))
def EnsureSays (pending parent : O) (s : St O S) (r : Option O × St O S) : Prop :=
  Finds (W.get (.item pending parent) s) (fun s => r = (none, s))
    (fun s => Then (W.call .newDict s) (fun s => r = (none, s)) fun d s => Works (W.num (.setItem pending parent d) s) (fun s => r = (none, s)) fun s => r = (some d, s))
    fun d s => r = (some d, s)
/-- One turn of register_lazy_on_parent(): the '.' is at dot, and the name ends at stop. -/
def Level (ensure : O → O → St O S → Option O × St O S) (pending name source : O) (dot stop : Nat) (s : St O S) (bad next : St O S → Prop) : Prop :=
  Cut (W.sub name 0 dot s.out) s bad fun parent => Cut (W.sub name (dot + 1) stop s.out) s bad fun child =>
    let d := ensure pending parent s
    Cut (W.sub name 0 stop d.2.out) d.2 bad fun full => let c := W.call (.lookup full) d.2
      (d.1 = none ∨ c.2.exc ≠ none → bad c.2) ∧
      ∀ subs, d.1 = some subs → c.2.exc = none → ∀ value, (c.1 = none ∨ c.1 = some W.nothing → value = source) → (∀ m, c.1 = some m → m ≠ W.nothing → value = W.nothing) →
        (source = W.nothing → Works (W.num (.setDefault subs child value) c.2) bad next) ∧ (source ≠ W.nothing → Works (W.num (.setItem subs child value) c.2) bad next)
/-- The places of '.' in the first `stop` characters, the last one first -/
def Dots (t : List Nat) (stop : Nat) (l : List Nat) : Prop := l.Pairwise (· > ·) ∧ ∀ i, i ∈ l ↔ i < stop ∧ t[i]? = some 46
/-- One turn for each '.', from the last one on -/
def Walk (ensure : O → O → St O S → Option O × St O S) (pending name source : O) : List Nat → Nat → St O S → Int × St O S → Prop
  | [], stop, s, r => (∀ x, W.findFails name stop s.out = some x → r = (-1, { s with exc := x })) ∧ (W.findFails name stop s.out = none → r = (0, s))
  | dot :: l, stop, s, r => (∀ x, W.findFails name stop s.out = some x → r = (-1, { s with exc := x })) ∧
    (W.findFails name stop s.out = none → Level W ensure pending name source dot stop s (fun s => r = (-1, s)) fun s => Walk ensure pending name source l dot s r)
def RegisterSays (ensure : O → O → St O S → Option O × St O S) (name source : O) (s : St O S) (r : Int × St O S) : Prop :=
  (s.pending = none → r = (0, s)) ∧ ∀ p, s.pending = some p → ∀ l, Dots (W.text name) (W.text name).length l → Walk W ensure p name source l (W.text name).length s r
def FromSays (add : Bool → O → St O S → Int × Option (Option O) × St O S) (register : O → O → St O S → Int × St O S) (existing : Option O) (absName frm : O) (s : St O S) (r : Int × St O S) : Prop :=
  let rest (s : St O S) : Prop := Then (W.call (.join absName frm) s) (fun s => r = (-1, s)) fun full s =>
    let a := add false full s
    (a.1 ≠ 0 → r = (a.1, a.2.2)) ∧ (a.1 = 0 → r = register full W.nothing a.2.2)
  (existing = none → rest s) ∧ ∀ m, existing = some m → (W.isModule m s.out = false → rest s) ∧
    (W.isModule m s.out = true → let c := W.num (.contains (W.dict m) frm) s
      (c.1 < 0 → r = (-1, c.2)) ∧ (0 < c.1 → r = (0, c.2)) ∧ (c.1 = 0 → rest c.2))

/-- An exception of the class Exception is set. -/
def IsExc (s : St O S) : Prop := ∃ e, s.exc = some e ∧ W.isException e = true
/-- Whether a module that was looked up is being initialized, by `_initializing` of its `__spec__` -/
def Initializing (m : Option O × St O S) (bad yes no : St O S → Prop) : Prop :=
  (m.1 = none → (m.2.exc ≠ none → bad m.2) ∧ (m.2.exc = none → no m.2)) ∧
  ∀ o, m.1 = some o → Finds (W.get (.attr o (W.id (cs "__spec__"))) m.2) bad no fun spec s =>
    let n := W.num (.isInitializing spec) s
    (n.1 < 0 → bad n.2) ∧ (n.1 = 0 → no n.2) ∧ (0 < n.1 → yes n.2)
/-- _PyImport_ClearLazySubmodule(), when the child is pending in the dict `subs` of its parent -/
def Release (name parent child subs : O) (bind : Int) (s : St O S) (r : Int × St O S) : Prop :=
  let keep (rc : Int) (s : St O S) : Prop := (IsExc W s → r = (0, { s with exc := none })) ∧ (¬IsExc W s → r = (rc, s))
  let drop (s : St O S) : Prop := Works (W.num (.pop subs child) s) (fun s => r = (-1, s)) fun s => r = (0, s)
  Initializing W (W.call (.lookup name) s) (keep (-1)) (keep 0) fun s =>
    let m := W.call (.lookup parent) s
    Initializing W m (fun s => r = (-1, s)) (fun s => Works (W.num (.setItem subs child W.nothing) s) (fun s => r = (-1, s)) fun s => r = (0, s)) fun s =>
      (bind = 0 ∨ m.1 = none → drop s) ∧ ∀ mod, m.1 = some mod → bind ≠ 0 →
        (W.isExactModule mod s.out = false → drop s) ∧
        (W.isExactModule mod s.out = true → let c := W.num (.contains subs child) s
          (c.1 ≤ 0 → drop c.2) ∧
          (0 < c.1 → let v := W.call (.lookup name) c.2
            (v.1 = none ∨ v.1 = some W.nothing → drop v.2) ∧
            ∀ o, v.1 = some o → o ≠ W.nothing → Works (W.num (.setDefault (W.dict mod) child o) v.2) (fun s => r = (-1, s)) drop))
def ClearSays (name : O) (bind : Int) (s : St O S) (r : Int × St O S) : Prop :=
  (s.pending = none → r = (0, s)) ∧ ∀ p, s.pending = some p → (W.size p s.out = 0 → r = (0, s)) ∧
    (W.size p s.out ≠ 0 → let stop := (W.text name).length
      (∀ x, W.findFails name stop s.out = some x → r = (-1, { s with exc := x })) ∧
      (W.findFails name stop s.out = none → (46 ∉ W.text name → r = (0, s)) ∧
        ∀ front last, W.text name = front ++ 46 :: last → 46 ∉ last →
          let a := W.sub name 0 front.length s.out
          let b := W.sub name (front.length + 1) stop s.out
          (∀ x, b = .error x → r = (-1, { s with exc := some x })) ∧
          ∀ child, b = .ok child → Cut a s (fun s => r = (-1, s)) fun parent =>
            Finds (W.get (.item p parent) s) (fun s => r = (-1, s)) (fun s => r = (0, s)) fun subs s =>
              let c := W.num (.contains subs child) s
              (c.1 < 0 → r = (-1, c.2)) ∧ (c.1 = 0 → r = (0, c.2)) ∧ (0 < c.1 → Release W name parent child subs bind c.2 r)))

/-- How the child is imported, with the module or NULL after it: by the declaration that stands in the dict, or by importlib -/
def Loads (md source full : O) (suppress : Int) (s : St O S) (m : Option O × St O S → Prop) : Prop :=
  let declared (s : St O S) : Prop := m (W.call (.loadChild source full) s)
  let plain (s : St O S) : Prop := let g := W.call (.getModule full) s
    ((g.1 = none ∧ g.2.exc = none) ∨ g.1 = some W.nothing → m (W.call (.findWith full (W.id (cs "_find_and_load_lazy_submodule")) W.nothing) g.2)) ∧
    ((g.1 = none → g.2.exc ≠ none) → g.1 ≠ some W.nothing → m g)
  (source = W.nothing ∨ suppress ≠ 0 → plain s) ∧
  (source ≠ W.nothing → suppress = 0 → (W.isActive source s.out = true → declared s) ∧
    (W.isActive source s.out = false → let n := W.num (.contains md (W.id (cs "__getattr__"))) s
      (n.1 = 0 → declared n.2) ∧ (n.1 ≠ 0 → plain n.2)))
/-- After the child could not be imported: `s` is the state then. -/
def Failed (matches' : O → O → Int) (md attr subs source full : O) (s : St O S) (r : Option O × Int × St O S) : Prop :=
  let done (u : St O S) : Prop := r = (none, 1, W.eff .trim { u with exc := s.exc })
  let l := W.call (.lookup full) { s with exc := none }
  (l.1 = none ∨ l.1 = some W.nothing → done l.2) ∧
  ∀ o, l.1 = some o → o ≠ W.nothing → done (W.num (.setDefault subs attr source) (W.num (.delItemIf md attr matches' o) l.2).2).2
/-- After the child has been imported: it is bound in the dict of the parent and is no longer pending, when it is not being initialized. -/
def Bound (md attr subs mod : O) (s : St O S) (r : Option O × Int × St O S) : Prop :=
  let bind (s : St O S) : Prop := Works (W.num (.setItem md attr mod) s) (fun s => r = (none, 1, s)) fun s => Works (W.num (.pop subs attr) s) (fun s => r = (none, 1, s)) fun s => r = (some mod, 1, s)
  let bad (s : St O S) : Prop := (IsExc W s → bind { s with exc := none }) ∧ (¬IsExc W s → r = (none, 1, s))
  Finds (W.get (.attr mod (W.id (cs "__spec__"))) s) bad bind fun spec s => let n := W.num (.isInitializing spec) s
    (n.1 < 0 → bad n.2) ∧ (n.1 = 0 → bind n.2) ∧ (0 < n.1 → r = (some mod, 1, n.2))
def TrySays (matches' : O → O → Int) (module attr : O) (suppress : Int) (s : St O S) (r : Option O × Int × St O S) : Prop :=
  let md := W.dict module
  let no (n : Int) (s : St O S) : Prop := r = (none, n, s)
  Finds (W.get (.item md (W.id (cs "__name__"))) s) (no 0) (no 0) fun modName s => (W.isStr modName = false → no 0 s) ∧
    (W.isStr modName = true → (s.pending = none → no 0 s) ∧ ∀ p, s.pending = some p →
      Finds (W.get (.item p modName) s) (no 0) (no 0) fun subs s => Finds (W.get (.item subs attr) s) (no 1) (no 1) fun source s =>
        Then (W.call (.join modName attr) s) (no 1) fun full s => Loads W md source full suppress s fun m =>
          (m.1 = none → Failed W matches' md attr subs source full m.2 r) ∧ (m.1 = some W.nothing → no 1 m.2) ∧
          ∀ mod, m.1 = some mod → mod ≠ W.nothing → Bound W md attr subs mod m.2 r)

/-- register_from_lazy_on_parent() for each name of the fromlist in order, up to the first that fails -/
def Each (from' : O → St O S → Int × St O S) (res : O) : List O → St O S → Option O × St O S → Prop
  | [], s, r => r = (some res, s)
  | x :: l, s, r => Works (from' x s) (fun s => r = (none, s)) fun s => Each from' res l s r
/-- The declaration, when no filter has asked for an import at once -/
def Declare (F : (Bool → O → St O S → Int × Option (Option O) × St O S) × (O → O → St O S → Int × St O S) × (Option O → O → O → St O S → Int × St O S)) (frame builtins absName fromlist : O) (s : St O S) (r : Option O × St O S) : Prop :=
  let go : Prop := Then (W.call (.newLazy frame builtins absName fromlist) s) (fun s => r = (none, s)) fun res s =>
    let a := F.1 true absName s
    (a.1 < 0 → r = (none, a.2.2)) ∧
    (0 ≤ a.1 → ∀ existing, (a.2.1 = none → existing = none) → (∀ e, a.2.1 = some e → existing = e) →
      (∀ l, W.items fromlist = some l → l ≠ [] → Each (F.2.2 existing absName) res l a.2.2 r) ∧
      (W.items fromlist = none ∨ W.items fromlist = some [] → Works (F.2.1 absName res a.2.2) (fun s => r = (none, s)) fun s => r = (some res, s)))
  (W.items fromlist = none → go) ∧ ∀ l, W.items fromlist = some l → ((∀ x ∈ l, W.isStr x = true) → go) ∧
    ∀ before x after, l = before ++ x :: after → (∀ y ∈ before, W.isStr y = true) → W.isStr x = false →
      r = (none, W.eff (.formatText .typeError (cs "Item in ``from list'' must be str, not %.200s") (W.typeName x)) s)
def LazySays (F : (Bool → O → St O S → Int × Option (Option O) × St O S) × (O → O → St O S → Int × St O S) × (Option O → O → O → St O S → Int × St O S)) (name builtins globals : O) (locals fromlist : Option O) (level : Int) (s : St O S) (r : Option O × St O S) : Prop :=
  let fail (s : St O S) : Prop := r = (none, s)
  (W.isStr name = false → fail (W.eff (.format .typeError (cs "module name must be a string, got %T") name) s)) ∧
  (W.isStr name = true → (level < 0 → fail (W.eff (.error .valueError (cs "level must be >= 0")) s)) ∧
    (0 ≤ level → Then (W.call (.absName name globals level) s) fail fun absName s =>
      let bad : Prop := fail (W.eff (.error .syntaxError (cs "'lazy import' is only allowed at module level")) s)
      (W.frame s.out = none → bad) ∧ ∀ frame, W.frame s.out = some frame → (W.globalsOf frame s.out ≠ W.localsOf frame s.out → bad) ∧
        (W.globalsOf frame s.out = W.localsOf frame s.out →
          let next (l : O) (s : St O S) : Prop := (s.filter = none → Declare W F frame builtins absName l s r) ∧
            ∀ filter, s.filter = some filter →
              let ask (modname : O) (s : St O S) : Prop := Then (W.call (.vector filter [modname, absName, l]) s) fail fun decision s => let t := W.num (.isTrue decision) s
                (t.1 < 0 → fail t.2) ∧ (t.1 = 0 → r = W.call (.importLevel name globals locals l level) t.2) ∧ (0 < t.1 → Declare W F frame builtins absName l t.2 r)
              Finds (W.get (.item globals (W.id (cs "__name__"))) s) fail (ask W.nothing) ask
          (fromlist = none → next W.nothing s) ∧ ∀ f, fromlist = some f → (W.isStr f = false → next f s) ∧ (W.isStr f = true → Then (W.call (.pack f) s) fail next))))
end

structure Fns where
  add : ∀ {O S : Type} [DecidableEq O], World O S → Bool → O → St O S → Int × Option (Option O) × St O S
  ensure : ∀ {O S : Type} [DecidableEq O], World O S → O → O → St O S → Option O × St O S
  register : ∀ {O S : Type} [DecidableEq O], World O S → O → O → St O S → Int × St O S
  registerFrom : ∀ {O S : Type} [DecidableEq O], World O S → Option O → O → O → St O S → Int × St O S
  clear : ∀ {O S : Type} [DecidableEq O], World O S → O → Int → St O S → Int × St O S
  matches' : ∀ {O : Type} [DecidableEq O], O → O → Int
  tryLoad : ∀ {O S : Type} [DecidableEq O], World O S → O → O → Int → St O S → Option O × Int × St O S
  lazyImport : ∀ {O S : Type} [DecidableEq O], World O S → O → O → O → Option O → Option O → Int → St O S → Option O × St O S
  setAttributes : ∀ {O S : Type} [DecidableEq O], World O S → O → O → O → St O S → Option O × St O S
def fns : Fns := ⟨fun W => add_ W, fun W => ensure_ W, fun W => register_ W, fun W => registerFrom_ W, fun W => clear_ W, matches_, fun W => tryLoad_ W, fun W => lazyImport_ W, fun W => setAttributes_ W⟩

structure Law (F : Fns) : Prop where
  add : ∀ {O S : Type} [DecidableEq O] (W : World O S) wants name s, AddSays W wants name s (F.add W wants name s)
  ensure : ∀ {O S : Type} [DecidableEq O] (W : World O S) pending parent s, EnsureSays W pending parent s (F.ensure W pending parent s)
  register : ∀ {O S : Type} [DecidableEq O] (W : World O S) name source s, RegisterSays W (F.ensure W) name source s (F.register W name source s)
  registerFrom : ∀ {O S : Type} [DecidableEq O] (W : World O S) existing absName frm s, FromSays W (F.add W) (F.register W) existing absName frm s (F.registerFrom W existing absName frm s)
  clear : ∀ {O S : Type} [DecidableEq O] (W : World O S) name bind s, ClearSays W name bind s (F.clear W name bind s)
  matches' : ∀ {O : Type} [DecidableEq O] (value expected : O), (value = expected → F.matches' value expected = 1) ∧ (value ≠ expected → F.matches' value expected = 0)
  tryLoad : ∀ {O S : Type} [DecidableEq O] (W : World O S) module attr suppress s, TrySays W F.matches' module attr suppress s (F.tryLoad W module attr suppress s)
  lazyImport : ∀ {O S : Type} [DecidableEq O] (W : World O S) name builtins globals locals fromlist level s,
    LazySays W (F.add W, F.register W, F.registerFrom W) name builtins globals locals fromlist level s (F.lazyImport W name builtins globals locals fromlist level s)
  setAttributes : ∀ {O S : Type} [DecidableEq O] (W : World O S) module modobj name s, let r := F.setAttributes W module modobj name s
    Works (W.num (.discardLazy name) s) (fun s => r = (none, s)) fun s => Works (F.clear W name 0 s) (fun s => r = (none, s)) fun s => r = (some W.nothing, s)
end PyLean.CoreLibs.Ilz

import PyLean.CoreLibs.Iml.Model

/-! What the functions of Iml do (Python/import.c, CPython 3.15.2) -/

namespace PyLean.CoreLibs.Iml
open PyLean.CoreLibs.Flp (T cs)

/-- PyUnicode_Substring(o, 0, n) gives a str with the first n characters of o, when it gives one (Objects/unicodeobject.c:12387-12419). -/
def Cuts {O S : Type} (W : World O S) : Prop := ∀ o t n f s u, W.text o = some t → W.call (.substring o 0 (n : Nat)) s = (some f, u) → W.text f = some (t.take n)
/-- n is the number of microseconds of t nanoseconds, rounded up. -/
def Ceiling (t n : Int) : Prop := t ≤ n * 1000 ∧ n * 1000 < t + 1000

section
variable {O S : Type} (W : World O S)
/-- NULL, after the frames of importlib have been taken out of the traceback -/
def Fails (s : St O S) (r : Option O × St O S) : Prop := r = (none, W.eff .trim s)
/-- How a step goes on: with NULL the whole result is NULL, else `next` tells it. -/
def Then {A : Type} (c : Option A × St O S) (bad : St O S → Prop) (next : A → St O S → Prop) : Prop :=
  (c.1 = none → bad c.2) ∧ ∀ a, c.1 = some a → next a c.2
/-- The module under the absolute name, with the state after it -/
def Found (load : O → St O S → Option O × St O S) (absName : O) (s : St O S) (r : Option O × St O S) : Prop :=
  let m := W.call (.lookup absName) s
  (m.1 = none → m.2.exc ≠ none → r = (none, m.2)) ∧
  ((m.1 = none ∧ m.2.exc = none) ∨ m.1 = some W.nothing → r = load absName m.2) ∧
  ∀ mod, m.1 = some mod → mod ≠ W.nothing → let i := W.num (.ensure mod absName) m.2
    (i.1 < 0 → r = (none, i.2)) ∧
    (0 ≤ i.1 → let c := W.call (.lookup absName) i.2
      (c.1 ≠ some mod → (c.2.exc ≠ none → r = (none, c.2)) ∧ (c.2.exc = none → r = load absName c.2)) ∧
      (c.1 = some mod → (i.1 ≠ 0 ∨ c.2.hasLazy = 0 → r = (some mod, c.2)) ∧
        (i.1 = 0 → c.2.hasLazy ≠ 0 → let l := W.num (.clearLazy absName 1) c.2
          (l.1 < 0 → r = (none, l.2)) ∧ (0 ≤ l.1 → r = (some mod, l.2)))))
/-- Whether there is a fromlist that counts: NULL and None do not, and are not asked. -/
def From (fromlist : Option O) (s : St O S) (r : Option Bool × St O S) : Prop :=
  (fromlist = none ∨ fromlist = some W.nothing → r = (some false, s)) ∧
  ∀ f, fromlist = some f → f ≠ W.nothing → let t := W.num (.isTrue f) s
    (t.1 < 0 → r = (none, t.2)) ∧ (t.1 = 0 → r = (some false, t.2)) ∧ (0 < t.1 → r = (some true, t.2))
/-- What PyImport_ImportModuleLevelObject(name, globals, locals, fromlist, level) does; load is import_find_and_load(), again the function itself with the name alone. -/
def Says (load again : O → St O S → Option O × St O S) (name globals fromlist : Option O) (level : Int) (s : St O S) (r : Option O × St O S) : Prop :=
  (name = none → Fails W (W.eff (.error .valueError (cs "Empty module name")) s) r) ∧
  ∀ n, name = some n → (W.text n = none → Fails W (W.eff (.error .typeError (cs "module name must be a string")) s) r) ∧
    ∀ text, W.text n = some text → (level < 0 → Fails W (W.eff (.error .valueError (cs "level must be >= 0")) s) r) ∧
    (0 ≤ level → Then (W.call (.absName n globals level) s) (Fails W · r) fun absName s =>
      ∀ m, Found W (load) absName s m → Then m (Fails W · r) fun mod s =>
      ∀ b, From W fromlist s b → Then b (Fails W · r) fun hasFrom s =>
        (hasFrom = true → let p := W.num (.hasAttr mod (W.id (cs "__path__"))) s
          (p.1 < 0 → Fails W p.2 r) ∧ (p.1 = 0 → r = (some mod, p.2)) ∧
          (0 < p.1 → ∀ f args, fromlist = some f → (p.2.importFunc = none → args = [mod, f]) → (∀ i, p.2.importFunc = some i → args = [mod, f, i]) →
            Then (W.call (.method W.importlib (W.id (cs "_handle_fromlist")) args) p.2) (Fails W · r) fun o s => r = (some o, s))) ∧
        (hasFrom = false → (0 < level → text = [] → r = (some mod, s)) ∧
          (level = 0 ∨ text ≠ [] → let l := W.looks n s
            (l.1 = false → Fails W l.2 r) ∧
            (l.1 = true → (46 ∉ text → r = (some mod, l.2)) ∧
              ∀ front rest, text = front ++ 46 :: rest → 46 ∉ front →
                (level = 0 → Then (W.call (.substring n 0 (front.length : Nat)) l.2) (Fails W · r) fun o s =>
                  Then (again o s) (Fails W · r) fun o s => r = (some o, s)) ∧
                (0 < level → ∀ whole, W.text absName = some whole → Then (W.call (.substring absName 0 ((whole.length : Int) - (rest.length + 1))) l.2) (Fails W · r) fun o s =>
                  let g := W.call (.lookup o) s
                  (∀ x, g.1 = some x → r = (some x, g.2)) ∧ (g.1 = none → g.2.exc ≠ none → Fails W g.2 r) ∧
                  (g.1 = none → g.2.exc = none → Fails W (W.eff (.format .keyError (cs "%R not in sys.modules as expected") o) g.2) r))))))
end

structure Fns where
  loadWith : ∀ {O S : Type} [DecidableEq O], World O S → O → O → Option O → St O S → Option O × St O S
  load : ∀ {O S : Type} [DecidableEq O], World O S → O → St O S → Option O × St O S
  level : ∀ {O S : Type} [DecidableEq O], World O S → Option O → Option O → Option O → Option O → Int → St O S → Option O × St O S
def fns : Fns := ⟨fun W => loadWith_ W, fun W => load_ W, fun W => level_ W⟩

structure Law (F : Fns) : Prop where
  loadWith : ∀ {O S : Type} [DecidableEq O] (W : World O S) absName find notFound s, let r := F.loadWith W absName find notFound s
    -- the two probes of DTrace around the call of importlib
    let called (s : St O S) (m : Option O) (u : St O S) : Prop := ∃ a b, (W.startEnabled s = true → a = W.eff (.loadStart absName) s) ∧ (W.startEnabled s = false → a = s) ∧
      (∀ args, (a.importFunc = none → args = [absName]) → (∀ f, a.importFunc = some f → args = [absName, f]) → (m, b) = W.call (.method W.importlib find args) a) ∧
      (W.doneEnabled b = true → (m = none ∨ m = notFound → u = W.eff (.loadDone absName false) b) ∧ (m ≠ none → m ≠ notFound → u = W.eff (.loadDone absName true) b)) ∧ (W.doneEnabled b = false → u = b)
    (s.importTime = 0 → ∀ m u, called s m u → r = (m, u)) ∧
    (s.importTime ≠ 0 → ∀ h, (s.header = 0 → h = s) → (s.header ≠ 0 → h = { W.eff (.fputs (cs "import time: self [us] | cumulative | imported package\n")) s with header := 0 }) →
      let c := W.clock { h with level := h.level + 1 }
      ∀ m u, called { c.2 with accumulated := 0 } m u → let d := W.clock u; let cum := d.1 - c.1
        let e := W.call (.timeName absName) { d.2 with level := d.2.level - 1 }
        ∀ self all text, Ceiling (cum - e.2.accumulated) self → Ceiling cum all → (e.1 = none → text = cs "?") → (∀ o, e.1 = some o → text = W.bytes o) →
          r = (m, { W.eff (.fprintf (cs "import time: %9ld | %10ld | %*s%s\n") self all (e.2.level * 2) [] text) e.2 with accumulated := s.accumulated + cum }))
  load : ∀ {O S : Type} [DecidableEq O] (W : World O S) absName s, F.load W absName s = F.loadWith W absName (W.id (cs "_find_and_load")) none s
  level : ∀ {O S : Type} [DecidableEq O] (W : World O S), Cuts W → ∀ name globals locals fromlist level s,
    Says W (F.load W) (fun o => F.level W (some o) none none none 0) name globals fromlist level s (F.level W name globals locals fromlist level s)
end PyLean.CoreLibs.Iml

import PyLean.CoreLibs.Imf.Model

/-! What the functions of Imf do (Python/import.c, CPython 3.15.2) -/

namespace PyLean.CoreLibs.Imf
open PyLean.CoreLibs.Flp (T cs)

section
variable {O S : Type} (W : World O S)
/-- The first of these entries that has the name; `none` when none has it -/
def First (name : T) (l : List Entry) (r : Option Entry) : Prop :=
  ((∀ p ∈ l, p.name ≠ name) → r = none) ∧ ∀ a p b, l = a ++ p :: b → p.name = name → (∀ x ∈ a, x.name ≠ name) → r = some p
/-- The names are made into str and appended in order; one with the mark is left out when the list has it. The Bool tells whether all went well. -/
inductive Added (names : O) : List (Bool × Entry) → St O S → Bool × St O S → Prop
  | all (s) : Added names [] s (true, s)
  | noStr {ask p l s t} : W.call (.str p.name) s = (none, t) → Added names ((ask, p) :: l) s (false, t)
  | noLook {p l s o t n u} : W.call (.str p.name) s = (some o, t) → W.num (.contains names o) t = (n, u) → n < 0 → Added names ((true, p) :: l) s (false, u)
  | there {p l s o t n u r} : W.call (.str p.name) s = (some o, t) → W.num (.contains names o) t = (n, u) → 0 < n → Added names l u r → Added names ((true, p) :: l) s r
  | append {ask p l s o t u n v r} : W.call (.str p.name) s = (some o, t) → ((ask = false ∧ u = t) ∨ (ask = true ∧ W.num (.contains names o) t = (0, u))) → W.num (.append names o) u = (n, v) →
      (n ≠ 0 → r = (false, v)) → (n = 0 → Added names l v r) → Added names ((ask, p) :: l) s r
/-- An ImportError with this text about the name; when the text cannot be made, its exception is dropped, and the message is NULL. -/
def Says (text : String) (name : Option O) (s r : St O S) : Prop :=
  let m := W.call (.format (cs text) name) s
  (m.1 = none → r = W.eff (.importError none name none) { m.2 with exc := none }) ∧ ∀ o, m.1 = some o → r = W.eff (.importError (some o) name none) m.2
/-- What find_frozen() tells of an entry p that has the name n, and the status -/
structure Tells (resolve : T → List (T × Option T) → Option (Option T) → Bool × Option (Option T)) (o : O) (n : T) (p : Entry) (st : Status) (i : Info O) : Prop where
  nameobj : i.nameobj = some o
  data : i.data = p.code
  size : i.size = p.size.natAbs
  isPackage : i.isPackage = true ↔ p.isPackage = true ∨ p.size < 0
  alias : resolve n W.aliases (some (some n)) = (i.isAlias, some i.origname)
  excluded : p.code = none → st = .excluded
  invalid : ∀ c, p.code = some c → c.head? = some 0 ∨ p.size = 0 → st = .invalid
  okay : ∀ c, p.code = some c → c.head? ≠ some 0 → p.size ≠ 0 → st = .okay
end

structure Fns where
  resolve : T → List (T × Option T) → Option (Option T) → Bool × Option (Option T)
  useFrozen : ∀ {O S : Type}, World O S → St O S → Bool
  names : ∀ {O S : Type}, World O S → St O S → Option O × St O S
  setError : ∀ {O S : Type}, World O S → Status → Option O → St O S → St O S
  lookUp : ∀ {O S : Type}, World O S → T → St O S → Option Entry
  find : ∀ {O S : Type} [DecidableEq O], World O S → Option O → Option (Info O) → St O S → Status × Option (Info O) × St O S
  unmarshal : ∀ {O S : Type}, World O S → Info O → St O S → Option O × St O S
  isBuiltin : ∀ {O S : Type}, World O S → O → List (T × Bool) → Int
  findFrozen : ∀ {O S : Type} [DecidableEq O], World O S → O → Int → St O S → Option O × St O S
  getObject : ∀ {O S : Type} [DecidableEq O], World O S → O → O → St O S → Option O × St O S
  isPackage : ∀ {O S : Type} [DecidableEq O], World O S → O → St O S → Option O × St O S
  isBuiltinObj : ∀ {O S : Type}, World O S → O → St O S → Option O × St O S
  isFrozen : ∀ {O S : Type} [DecidableEq O], World O S → O → St O S → Option O × St O S
  namesObj : ∀ {O S : Type}, World O S → St O S → Option O × St O S
def fns : Fns := ⟨resolve_, fun W => useFrozen_ W, fun W => names_ W, fun W => setError_ W, fun W => lookUp_ W, fun W => find_ W, fun W => unmarshal_ W, fun W => isBuiltin_ W, fun W => findFrozen_ W, fun W => getObject_ W, fun W => isPackage_ W, fun W => isBuiltinObj_ W, fun W => isFrozen_ W, fun W => namesObj_ W⟩

structure Law (F : Fns) : Prop where
  resolve : ∀ name l alias, ((∀ e ∈ l, e.1 ≠ name) → F.resolve name l alias = (false, alias)) ∧
    ∀ a orig b, l = a ++ (name, orig) :: b → (∀ e ∈ a, e.1 ≠ name) → (alias = none → F.resolve name l alias = (true, none)) ∧ (alias ≠ none → F.resolve name l alias = (true, some orig))
  useFrozen : ∀ {O S : Type} (W : World O S) s, F.useFrozen W s = true ↔ 0 < s.override ∨ (s.override = 0 ∧ W.config ≠ 0)
  names : ∀ {O S : Type} (W : World O S) s, let c := W.call .newList s; let r := F.names W s
    (c.1 = none → r = (none, c.2)) ∧ ∀ names, c.1 = some names → ∀ ok t, Added W names ((W.boot ++ if F.useFrozen W c.2 = true then W.stdlib ++ W.tests else []).map (Prod.mk false) ++ (W.custom.getD []).map (Prod.mk true)) c.2 (ok, t) →
      (ok = true → r = (some names, t)) ∧ (ok = false → r = (none, t))
  setError : ∀ {O S : Type} (W : World O S) st name s, let r := F.setError W st name s
    (st = .okay → r = s) ∧ (st = .badName ∨ st = .notFound → Says W "No such frozen object named %R" name s r) ∧
    (st = .disabled → Says W "Frozen modules are disabled and the frozen object named %R is not essential" name s r) ∧
    (st = .excluded → Says W "Excluded frozen object named %R" name s r) ∧ (st = .invalid → Says W "Frozen object named %R is invalid" name s r)
  lookUp : ∀ {O S : Type} (W : World O S) name s, First name (W.boot ++ W.custom.getD [] ++ if F.useFrozen W s = true then W.stdlib ++ W.tests else []) (F.lookUp W name s)
  find : ∀ {O S : Type} [DecidableEq O] (W : World O S) name info s, let r := F.find W name info s
    (r.2.1.isSome = info.isSome) ∧
    (name = none ∨ name = some W.nothing → r = (.badName, info.map fun _ => {}, s)) ∧
    ∀ o, name = some o → o ≠ W.nothing → let u := W.utf8 o s
      (u.1 = none → r = (.badName, info.map fun _ => {}, { u.2 with exc := none })) ∧
      ∀ n, u.1 = some n → (F.lookUp W n u.2 = none → r = (.notFound, info.map fun _ => {}, u.2)) ∧
        ∀ p, F.lookUp W n u.2 = some p → r.2.2 = u.2 ∧ ∃ i, Tells W F.resolve o n p r.1 i ∧ r.2.1 = info.map fun _ => i
  unmarshal : ∀ {O S : Type} (W : World O S) info s, let r := F.unmarshal W info s; let c := W.call (.read info.data info.size) s
    (c.1 = none → r = (none, F.setError W .invalid info.nameobj { c.2 with exc := none })) ∧
    ∀ o, c.1 = some o → (W.isCode o = true → r = (some o, c.2)) ∧ (W.isCode o = false → r = (none, W.eff (.typeError (cs "frozen object %R is not a code object") info.nameobj) c.2))
  isBuiltin : ∀ {O S : Type} (W : World O S) name l, ((∀ e ∈ l, W.equals name e.1 = false) → F.isBuiltin W name l = 0) ∧
    ∀ a n init b, l = a ++ (n, init) :: b → W.equals name n = true → (∀ e ∈ a, W.equals name e.1 = false) → F.isBuiltin W name l = if init then 1 else -1
  findFrozen : ∀ {O S : Type} [DecidableEq O] (W : World O S) name withdata s, let r := F.findFrozen W name withdata s
    ∀ st i t, F.find W (some name) (some {}) s = (st, some i, t) →
      (st = .notFound ∨ st = .disabled ∨ st = .badName → r = (some W.nothing, t)) ∧ (st = .excluded ∨ st = .invalid → r = (none, F.setError W st (some name) t)) ∧
      (st = .okay → let v := W.call (.view i.data i.size 256) t; (withdata ≠ 0 → v.1 = none → r = (none, v.2)) ∧
        ∀ d u, (withdata = 0 → d = W.nothing ∧ u = t) → (withdata ≠ 0 → v = (some d, u)) →
          let pack (o : O) (w : St O S) := W.call (.pack d (if i.isPackage = true then W.true_ else W.false_) o) w
          (i.origname = none ∨ i.origname = some [] → r = pack W.nothing u) ∧
          ∀ n, i.origname = some n → n ≠ [] → let c := W.call (.str n) u; (c.1 = none → r = (none, c.2)) ∧ ∀ o, c.1 = some o → r = pack o c.2)
  /-- An object with a buffer: the bytes are read by unmarshal_frozen_code(), and the buffer is given back after it, but not when there are no bytes. None: the frozen module of this name. -/
  getObject : ∀ {O S : Type} [DecidableEq O] (W : World O S) name data s, W.isBuffer W.nothing = false → let r := F.getObject W name data s
    (W.isBuffer data = true → let b := W.getBuffer data s
      (b.1 = none → r = (none, b.2)) ∧ (b.1 = some [] → r = (none, F.setError W .invalid (some name) b.2)) ∧
      ∀ l, b.1 = some l → l ≠ [] → let c := F.unmarshal W { nameobj := some name, data := some l, size := l.length } b.2; r = (c.1, W.eff .release c.2)) ∧
    (W.isBuffer data = false → data ≠ W.nothing → r = (none, W.eff (.badArgument (cs "get_frozen_object") (cs "argument 2") (cs "bytes") data) s)) ∧
    (data = W.nothing → ∀ st i t, F.find W (some name) (some {}) s = (st, some i, t) →
      (st ≠ .okay → r = (none, F.setError W st (some name) t)) ∧ (st = .okay → r = F.unmarshal W i t))
  isPackage : ∀ {O S : Type} [DecidableEq O] (W : World O S) name s, ∀ st i t, F.find W (some name) (some {}) s = (st, some i, t) → let r := F.isPackage W name s
    (st = .okay ∨ st = .excluded → r = (some (if i.isPackage = true then W.true_ else W.false_), t)) ∧ (st ≠ .okay → st ≠ .excluded → r = (none, F.setError W st (some name) t))
  isBuiltinObj : ∀ {O S : Type} (W : World O S) name s, F.isBuiltinObj W name s = W.call (.long (F.isBuiltin W name W.inittab)) s
  isFrozen : ∀ {O S : Type} [DecidableEq O] (W : World O S) name s, ∀ st i t, F.find W (some name) (some {}) s = (st, i, t) →
    (st = .okay → F.isFrozen W name s = (some W.true_, t)) ∧ (st ≠ .okay → F.isFrozen W name s = (some W.false_, t))
  namesObj : ∀ {O S : Type} (W : World O S) s, F.namesObj W s = F.names W s
end PyLean.CoreLibs.Imf

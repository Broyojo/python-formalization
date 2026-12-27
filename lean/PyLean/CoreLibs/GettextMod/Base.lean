import PyLean.CoreLibs.GettextMod.Plural

/-!
The objects of Lib/gettext.py:172-196 and 277-644, CPython 3.15.2: what the methods and module functions ask of them, and the models of those that
are chains of such operations. Each operation is any function of the state: it may run Python code, change everything and raise.
-/

namespace PyLean.CoreLibs.GettextMod

open PyLean PyLean.CoreLibs.CBisect
open PyLean.CoreLibs.Functools.Eff (EM Then raise bind_run pure_run raise_run)

/-- A key of a catalog: an object, or a tuple of two. -/
inductive Key (V : Type) where
  | one (a : V) | pair (a b : V)
  deriving DecidableEq, Repr

structure World (σ V : Type) where
  none : V
  int : Nat → V
  /-- `o.name`, `o.name = v`, `o.name(args)`. -/
  attr : V → String → EM σ V
  setattr : V → String → V → EM σ Unit
  call : V → String → List V → EM σ V
  truth : V → EM σ Bool
  /-- The truth of `n == 1`. -/
  eqOne : V → EM σ Bool
  /-- `round(n)`, `operator.index(n)`, `n.__class__.__name__`. -/
  round : V → EM σ Unit
  index : V → EM σ V
  className : V → EM σ String
  /-- `warnings.warn(message, DeprecationWarning, stacklevel)`. -/
  warn : String → Nat → EM σ Unit
  /-- The frames of the program that calls the module, innermost first: whether `__name__` is that of gettext in their globals. -/
  frames : σ → List Bool
  /-- `f % (a, b)`. -/
  format : V → V → V → EM σ V
  /-- `d.get(key, missing)`, `none` if it is `missing`, and `d[key]`. -/
  get : V → Key V → EM σ (Option V)
  item : V → Key V → EM σ V
  /-- `builtins.__dict__[name] = v`. -/
  setBuiltin : String → V → EM σ Unit
  /-- `set(names)`, and the order in which a set of strings is iterated. -/
  setOf : V → EM σ (List String)
  order : List String → List String
  order_perm : ∀ l, (order l).Perm l
  /-- `_current_domain`, `_localedirs`, `_default_localedir`. -/
  domain : σ → V
  setDomain : V → σ → σ
  dirGet : V → V → EM σ V
  dirSet : V → V → EM σ Unit
  defaultDir : σ → V
  /-- `translation(domain, localedir)`, and with `fallback=True`. -/
  translation : V → V → Bool → EM σ V
  /-- `isinstance(e, C)` for a class of the name. -/
  isA : PyExc → String → Bool

section
variable {σ α β : Type}

/-- `try: a = m; except C: h; else: k(a)`. -/
def tryElse (m : EM σ α) (isC : PyExc → Bool) (h : EM σ β) (k : α → EM σ β) : EM σ β := fun s =>
  match m s with
  | (.error e, s) => if isC e then h s else (.error e, s)
  | (.ok a, s) => k a s
/-- The outcome of that: `H` in the state after an exception of the class, `K` after a value; another exception is the outcome. -/
def TryIs (m : Py α × σ) (isC : PyExc → Bool) (r : Py β × σ) (H : σ → Prop) (K : α → σ → Prop) : Prop :=
  (∀ e s, m = (.error e, s) → (isC e = true → H s) ∧ (isC e = false → r = (.error e, s))) ∧ (∀ a s, m = (.ok a, s) → K a s)

theorem try_iff {m : EM σ α} {isC : PyExc → Bool} {h : EM σ β} {k : α → EM σ β} {s : σ} {r : Py β × σ} {H : σ → Prop} {K : α → σ → Prop}
    (hH : ∀ s, H s ↔ r = h s) (hK : ∀ a s, K a s ↔ r = k a s) : TryIs (m s) isC r H K ↔ r = tryElse m isC h k s := by
  unfold TryIs tryElse
  rcases m s with ⟨e | a, s1⟩
  · dsimp only
    by_cases c : isC e = true
    · rw [ite_eq_left c, ← hH]
      exact ⟨fun g => (g.1 _ _ rfl).1 c, fun g => ⟨by rintro _ _ ⟨⟩; exact ⟨fun _ => g, fun h => by rw [c] at h; cases h⟩, by rintro _ _ ⟨⟩⟩⟩
    · rw [ite_eq_right c]
      exact ⟨fun g => (g.1 _ _ rfl).2 (by simpa using c), fun g => ⟨by rintro _ _ ⟨⟩; exact ⟨fun h => absurd h c, fun _ => g⟩, by rintro _ _ ⟨⟩⟩⟩
  · rw [← hK]
    exact ⟨fun g => g.2 _ _ rfl, fun g => ⟨by rintro _ _ ⟨⟩, by rintro _ _ ⟨⟩; exact g⟩⟩

theorem bool_iff {b : Bool} {x y : EM σ β} {s : σ} {r : Py β × σ} {P Q : Prop} (h1 : P ↔ r = x s) (h2 : Q ↔ r = y s) :
    ((b = true → P) ∧ (b = false → Q)) ↔ r = (if b then x else y) s := by
  cases b <;> simp [h1, h2]
theorem prop_iff {c : Prop} [Decidable c] {x y : EM σ β} {s : σ} {r : Py β × σ} {P Q : Prop} (h1 : P ↔ r = x s) (h2 : Q ↔ r = y s) :
    ((c → P) ∧ (¬ c → Q)) ↔ r = (if c then x else y) s := by
  by_cases h : c <;> simp [h, h1, h2]
theorem option_iff {o : Option α} {x : EM σ β} {y : α → EM σ β} {s : σ} {r : Py β × σ} {P : Prop} {Q : α → Prop} (h1 : P ↔ r = x s)
    (h2 : ∀ a, Q a ↔ r = y a s) : ((o = none → P) ∧ (∀ a, o = some a → Q a)) ↔ r = (match o with | none => x | some a => y a) s := by
  cases o <;> simp [h1, h2]
def getS (f : σ → α) : EM σ α := fun s => (.ok (f s), s)
end

section
variable {σ V : Type} [DecidableEq V] (W : World σ V)

/-! ### `_as_int` -/

def pluralMsg (name : String) : String := "Plural value must be an integer, got " ++ name
/-- The loop over the frames, :187-191: the caller and those outside it, innermost first. -/
def stacklevel : Nat → List Bool → Nat
  | k, b :: c :: l => if b then stacklevel (k + 1) (c :: l) else k
  | k, _ => k
/-- `_as_int2`, :180-196, called from the innermost of `inner` nested functions of the module. -/
def asInt2 (inner : Nat) (n : V) : EM σ V :=
  tryElse (W.index n) (W.isA · "TypeError")
    (do let level ← getS fun s => stacklevel 2 (List.replicate inner true ++ W.frames s)
        let name ← W.className n
        W.warn (pluralMsg name) level
        pure n)
    pure
/-- `_as_int`, :172-178, called from the innermost of `inner` nested functions of the module. -/
def asInt (inner : Nat) (n : V) : EM σ V :=
  tryElse (W.round n) (W.isA · "TypeError")
    (do let name ← W.className n; raise (.typeError (pluralMsg name)))
    fun _ => asInt2 W (inner + 1) n

/-! ### `NullTranslations` -/

/-- `NullTranslations.__init__`, :278-283; `dict` is the new `{}`. -/
def nullInit (dict : V) (self fp : V) : EM σ V := do
  W.setattr self "_info" dict
  W.setattr self "_charset" W.none
  W.setattr self "_fallback" W.none
  if fp ≠ W.none then do let _ ← W.call self "_parse" [fp]; pure W.none
  else pure W.none
/-- `if self._fallback: return self._fallback.<name>(args)`, else `k`. -/
def viaFallback (self : V) (name : String) (args : List V) (k : EM σ V) : EM σ V := do
  let f ← W.attr self "_fallback"
  if ← W.truth f then do let f ← W.attr self "_fallback"; W.call f name args
  else k
/-- `NullTranslations.add_fallback`, :288-292. -/
def nullAdd (self fallback : V) : EM σ V := do
  let f ← W.attr self "_fallback"
  if ← W.truth f then do let f ← W.attr self "_fallback"; let _ ← W.call f "add_fallback" [fallback]; pure W.none
  else do W.setattr self "_fallback" fallback; pure W.none
/-- `n = _as_int2(n)`, then `msgid1 if n == 1 else msgid2`. -/
def germanic (inner : Nat) (msgid1 msgid2 n : V) : EM σ V := do
  let n ← asInt2 W inner n
  if ← W.eqOne n then pure msgid1 else pure msgid2
/-- :294-297. -/
def nullGettext (self message : V) : EM σ V := viaFallback W self "gettext" [message] (pure message)
/-- :299-306. -/
def nullNgettext (self msgid1 msgid2 n : V) : EM σ V := viaFallback W self "ngettext" [msgid1, msgid2, n] (germanic W 1 msgid1 msgid2 n)
/-- :308-311. -/
def nullPgettext (self context message : V) : EM σ V := viaFallback W self "pgettext" [context, message] (pure message)
/-- :313-320. -/
def nullNpgettext (self context msgid1 msgid2 n : V) : EM σ V :=
  viaFallback W self "npgettext" [context, msgid1, msgid2, n] (germanic W 1 msgid1 msgid2 n)

def allowed : List String := ["gettext", "ngettext", "npgettext", "pgettext"]
/-- `for name in l: builtins.__dict__[name] = getattr(self, name)`. -/
def installAll (self : V) : List String → EM σ V
  | [] => pure W.none
  | name :: l => do let f ← W.attr self name; W.setBuiltin name f; installAll self l
/-- `NullTranslations.install`, :328-334. -/
def nullInstall (self names : V) : EM σ V := do
  let f ← W.attr self "gettext"
  W.setBuiltin "_" f
  if names ≠ W.none then do
    let l ← W.setOf names
    installAll W self (W.order (allowed.filter (· ∈ l)))
  else pure W.none

/-! ### `GNUTranslations` -/

/-- `self._catalog.get(key, missing)`, then `self._catalog.get((key, self.plural(1)), missing)`; then the fallback, then `message`. -/
def lookup1 (self key : V) (name : String) (args : List V) (message : V) : EM σ V := do
  let c ← W.attr self "_catalog"
  let t ← W.get c (.one key)
  let t ← (match t with
    | some t => pure (some t)
    | none => do let c ← W.attr self "_catalog"; let p ← W.call self "plural" [W.int 1]; W.get c (.pair key p) : EM σ (Option V))
  match t with
  | some t => pure t
  | none => viaFallback W self name args (pure message)
/-- `self._catalog[(key, self.plural(n))]`; for a KeyError the fallback, then `msgid1 if n == 1 else msgid2`. -/
def lookupN (self key n : V) (name : String) (args : List V) (msgid1 msgid2 : V) : EM σ V :=
  tryElse (do let c ← W.attr self "_catalog"; let p ← W.call self "plural" [n]; W.item c (.pair key p)) (W.isA · "KeyError")
    (viaFallback W self name args (do if ← W.eqOne n then pure msgid1 else pure msgid2))
    pure
/-- :442-451. -/
def gnuGettext (self message : V) : EM σ V := lookup1 W self message "gettext" [message] message
/-- :453-463. -/
def gnuNgettext (self msgid1 msgid2 n : V) : EM σ V := lookupN W self msgid1 n "ngettext" [msgid1, msgid2, n] msgid1 msgid2
/-- :465-475. -/
def gnuPgettext (self context message : V) : EM σ V := do
  let f ← W.attr self "CONTEXT"
  let id ← W.format f context message
  lookup1 W self id "pgettext" [context, message] message
/-- :477-488. -/
def gnuNpgettext (self context msgid1 msgid2 n : V) : EM σ V := do
  let f ← W.attr self "CONTEXT"
  let id ← W.format f context msgid1
  lookupN W self id n "npgettext" [context, msgid1, msgid2, n] msgid1 msgid2

/-! ### The module functions -/

/-- `install`, :566-568. -/
def modInstall (domain localedir names : V) : EM σ V := do
  let t ← W.translation domain localedir true
  let _ ← W.call t "install" [names]
  pure W.none
/-- `textdomain`, :577-581. -/
def textdomain (domain : V) : EM σ V :=
  if domain ≠ W.none then fun s => (.ok (W.domain (W.setDomain domain s)), W.setDomain domain s) else getS W.domain
/-- `bindtextdomain`, :584-588. -/
def bindtextdomain (domain localedir : V) : EM σ V := do
  if localedir ≠ W.none then W.dirSet domain localedir
  let d ← getS W.defaultDir
  W.dirGet domain d
/-- `translation(domain, _localedirs.get(domain, None))`, with `h` for an OSError. -/
def inDomain (domain : V) (h : EM σ V) (k : V → EM σ V) : EM σ V :=
  tryElse (do let d ← W.dirGet domain W.none; W.translation domain d false) (W.isA · "OSError") h k
/-- :591-596. -/
def dgettext (domain message : V) : EM σ V := inDomain W domain (pure message) fun t => W.call t "gettext" [message]
/-- :599-608, called from `inner - 1` functions of the module. -/
def dngettext (inner : Nat) (domain msgid1 msgid2 n : V) : EM σ V :=
  inDomain W domain (germanic W inner msgid1 msgid2 n) fun t => W.call t "ngettext" [msgid1, msgid2, n]
/-- :611-616. -/
def dpgettext (domain context message : V) : EM σ V := inDomain W domain (pure message) fun t => W.call t "pgettext" [context, message]
/-- :619-628. -/
def dnpgettext (inner : Nat) (domain context msgid1 msgid2 n : V) : EM σ V :=
  inDomain W domain (germanic W inner msgid1 msgid2 n) fun t => W.call t "npgettext" [context, msgid1, msgid2, n]
/-- :631-644. -/
def gettext (message : V) : EM σ V := do let d ← getS W.domain; dgettext W d message
def ngettext (msgid1 msgid2 n : V) : EM σ V := do let d ← getS W.domain; dngettext W 2 d msgid1 msgid2 n
def pgettext (context message : V) : EM σ V := do let d ← getS W.domain; dpgettext W d context message
def npgettext (context msgid1 msgid2 n : V) : EM σ V := do let d ← getS W.domain; dnpgettext W 2 d context msgid1 msgid2 n

end
end PyLean.CoreLibs.GettextMod

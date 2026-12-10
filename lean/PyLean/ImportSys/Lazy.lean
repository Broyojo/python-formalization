import PyLean.ImportSys.Spec

/-!
`importlib.util._LazyModule` and `LazyLoader` (`Lib/importlib/util.py:167-273`, CPython 3.15.2).

The lazy module is modelled concretely, the rest of the world abstractly:
* `LzS` is the module's class (an object id; `lazyCls` is `_LazyModule`), its `__dict__` (keys in
  insertion order, values object ids, so `id(a) != id(b)` is `≠`), the `loader_state` dict that
  `LazyLoader.exec_module` stored on its spec (`'__dict__'` snapshot, `'__class__'`,
  `'is_loading'`), and everything else `σ` (`sys.modules`, other objects).
* Everything the body calls on other objects is a fallible callback of the whole state
  (`LzOps`): reading `__spec__.loader_state`, the original class's `__getattribute__` and
  `__delattr__` (which may run a module `__getattr__`), `__spec__.name`,
  `__spec__.loader.exec_module(self)` (any code: it may change the module, `sys.modules` and the
  class, and re-enter `__getattribute__`), `sys.modules` membership and lookup, `repr`.
* Scope: one thread, so `with loader_state['lock']` (an `RLock`, re-entrant) always enters and
  leaves without effect; `loader_state` is the dict `exec_module` stored (its keys are read, never
  missing); the module dict has no `__getattribute__` key; the classes involved are
  `_LazyModule` or classes not derived from it; `__class__.__getattribute__(self, '__dict__')`
  returns the module dict; `object.__setattr__(self, '__class__', cls)` back to the module's own
  class succeeds.
* Python's recursion limit is a depth budget: a call of `__getattribute__` or `__delattr__` with
  no depth left raises `RecursionError`. The exact depth CPython allows is not modelled;
  properties hold for every budget.
-/

namespace PyLean.ImportSys.Lazy

open PyLean.ImportSys

abbrev PyE := Except Exc

/-- The class `_LazyModule`, as an object id. -/
def lazyCls : Nat := 0

/-- The lazy module and its loader state. -/
structure LzS (σ : Type) where
  /-- `type(self)`. -/
  cls : Nat
  /-- `self.__dict__`. -/
  dict : List (String × Nat)
  /-- `loader_state['__dict__']`, the copy taken by `LazyLoader.exec_module`. -/
  snap : List (String × Nat)
  /-- `loader_state['__class__']`. -/
  saved : Nat
  /-- `loader_state['is_loading']`. -/
  loading : Bool
  ext : σ

/-- The callbacks (see the module docstring). -/
structure LzOps (σ : Type) where
  /-- `__spec__.loader_state` for the spec object `sp` (`:174`). -/
  lsRead : Nat → LzS σ → PyE Unit
  /-- `C.__getattribute__(self, attr)` for a class `C` other than `_LazyModule`. -/
  clsGA : Nat → String → LzS σ → LzS σ × PyE Nat
  /-- `__spec__.name` (`:195`). -/
  specName : Nat → LzS σ → PyE Nat
  /-- `__spec__.loader.exec_module(self)` (`:208`). -/
  exec : Nat → LzS σ → LzS σ × PyE Unit
  /-- `original_name in sys.modules` (`:211`). -/
  smHas : Nat → LzS σ → PyE Bool
  /-- `sys.modules[original_name]` (`:212`). -/
  smGet : Nat → LzS σ → PyE Nat
  repr : Nat → PyE String
  /-- `id(self)`. -/
  selfId : Nat
  /-- `C.__delattr__(self, attr)` for a class `C` other than `_LazyModule`. -/
  clsDel : Nat → String → LzS σ → LzS σ × PyE Unit

def recErr : Exc := { cls := "RecursionError", msg := "~maximum recursion depth exceeded" }

def noSpecErr : Exc := .attrError "'_LazyModule' object has no attribute '__spec__'"

def substErr (r : String) : Exc :=
  .valueError s!"module object for {r} substituted in sys.modules during a lazy load"

/-- `d[k] = v` on a dict: an existing key keeps its place, a new key goes last. -/
def dictSet (k : String) (v : Nat) : List (String × Nat) → List (String × Nat)
  | [] => [(k, v)]
  | (k', w) :: rest => if k' = k then (k', v) :: rest else (k', w) :: dictSet k v rest

/-- `d.update(u)` for a dict `u`, in `u`'s order. -/
def dictUpdate (d u : List (String × Nat)) : List (String × Nat) :=
  u.foldl (fun acc kv => dictSet kv.1 kv.2 acc) d

/-- `attrs_updated`, `:200-207`: the items of `attrs_now` whose key is not in `attrs_then` or
whose value is not the same object. -/
def attrsUpdated (now thenD : List (String × Nat)) : List (String × Nat) :=
  now.filter fun kv => thenD.lookup kv.1 != some kv.2

variable {σ : Type} (O : LzOps σ)

/-- `getattr(self, attr)` through `type(self)`, with `lz` standing for
`_LazyModule.__getattribute__`. -/
def selfGA (lz : String → LzS σ → LzS σ × PyE Nat) (attr : String) (st : LzS σ) :
    LzS σ × PyE Nat :=
  if st.cls = lazyCls then lz attr st else O.clsGA st.cls attr st

/-- The load, `:187-222`, from `loader_state['is_loading'] = True` on, for the spec `sp`; then
`k` is `getattr(self, attr)` (`:224`). -/
def lzLoad (sp : Nat) (k : LzS σ → LzS σ × PyE Nat) (st : LzS σ) : LzS σ × PyE Nat :=
  let st1 := { st with loading := true }
  match O.specName sp st1 with
  | .error e => (st1, .error e)
  | .ok oname =>
    let upd := attrsUpdated st1.dict st1.snap
    match O.exec sp st1 with
    | (st2, .error e) => (st2, .error e)
    | (st2, .ok ()) =>
      let finish (st2 : LzS σ) : LzS σ × PyE Nat :=
        let st3 := { st2 with dict := dictUpdate st2.dict upd }
        let st4 := if st3.cls = lazyCls then { st3 with cls := st3.saved } else st3
        k st4
      match O.smHas oname st2 with
      | .error e => (st2, .error e)
      | .ok false => finish st2
      | .ok true =>
        match O.smGet oname st2 with
        | .error e => (st2, .error e)
        | .ok m =>
          if m ≠ O.selfId then
            match O.repr oname with
            | .error e => (st2, .error e)
            | .ok r => (st2, .error (substErr r))
          else finish st2

/-- `_LazyModule.__getattribute__(self, attr)`, `Lib/importlib/util.py:171-224`, with `d` calls
left before the recursion limit. -/
def lzGA : Nat → String → LzS σ → LzS σ × PyE Nat
  | 0, _, st => (st, .error recErr)
  | d + 1, attr, st =>
    -- `object.__getattribute__(self, '__spec__')`, :173 (an instance-dict lookup)
    match st.dict.lookup "__spec__" with
    | none => (st, .error noSpecErr)
    | some sp =>
      -- `__spec__.loader_state`, :174
      match O.lsRead sp st with
      | .error e => (st, .error e)
      | .ok () =>
        -- :178
        if st.cls ≠ lazyCls then selfGA O (lzGA d) attr st
        -- :185-186
        else if st.loading then O.clsGA st.saved attr st
        else lzLoad O sp (selfGA O (lzGA d) attr) st

/-- `_LazyModule.__delattr__(self, attr)`, `:226-231`: `self.__getattribute__(attr)` (the
lookup of `__getattribute__` on `self`, which finds `type(self).__getattribute__`, then the call),
then `delattr(self, attr)`. -/
def lzDel : Nat → String → LzS σ → LzS σ × PyE Unit
  | 0, _, st => (st, .error recErr)
  | d + 1, attr, st =>
    match selfGA O (lzGA O d) "__getattribute__" st with
    | (st1, .error e) => (st1, .error e)
    | (st1, .ok _) =>
      match selfGA O (lzGA O d) attr st1 with
      | (st2, .error e) => (st2, .error e)
      | (st2, .ok _) =>
        if st2.cls = lazyCls then lzDel d attr st2 else O.clsDel st2.cls attr st2

/-! ### `LazyLoader` -/

/-- `LazyLoader.__check_eager_loader(loader)`, `:239-241`: `hasattr(loader, 'exec_module')`
(its non-`AttributeError` exception propagating). -/
def checkEager (hasExec : PyE Bool) : PyE Unit := do
  if !(← hasExec) then throw (.typeError "loader must define exec_module()")

/-- `LazyLoader.factory(cls, loader)`, `:244-247`: the check, then the closure; `callClosure`
is a call of that closure with some arguments: `loader(*args, **kwargs)` (`callLoader`), then
`cls(...)` of its result (`callCls`). -/
def factory {β γ : Type} (hasExec : PyE Bool) (callLoader : PyE β) (callCls : β → PyE γ) :
    PyE (PyE γ) := do
  checkEager hasExec
  pure (do let l ← callLoader; callCls l)

/-- `LazyLoader.__init__(self, loader)`, `:249-251`: the check, then `self.loader = loader`
(`set`, fallible). -/
def lazyInit {S : Type} (hasExec : PyE Bool) (set : S → S × PyE Unit) (s : S) : S × PyE Unit :=
  match checkEager hasExec with
  | .error e => (s, .error e)
  | .ok () => set s

/-- `LazyLoader.create_module(self, spec)`, `:253-254`: `self.loader` (fallible), then
`.create_module` of it looked up and called with `spec` (fallible). -/
def lazyCreate {L A R : Type} (selfLoader : PyE L) (createOf : L → A → PyE R) (spec : A) : PyE R := do
  let l ← selfLoader
  createOf l spec

/-- What `LazyLoader.exec_module` stores as `spec.loader_state` (`:267-271`). -/
structure LoaderState where
  dict : List (String × Nat)
  cls : Nat
  loading : Bool
  deriving Repr, DecidableEq

/-- The operations `LazyLoader.exec_module(self, module)` applies, each fallible and changing a
state `S`: reads of `self.loader`, `module.__spec__`, `module.__dict__` (copied) and
`module.__class__`, and the stores. -/
structure LlOps (S : Type) where
  selfLoader : S → PyE Nat
  modSpec : S → PyE Nat
  setSpecLoader : Nat → Nat → S → S × PyE Unit
  setModLoader : Nat → S → S × PyE Unit
  dictCopy : S → PyE (List (String × Nat))
  modClass : S → PyE Nat
  setLoaderState : Nat → LoaderState → S → S × PyE Unit
  setClass : Nat → S → S × PyE Unit

/-- `LazyLoader.exec_module(self, module)`, `:256-273`. Each assignment evaluates its right side
before its target (`:261`: `self.loader`, then `module.__spec__`, then the store). `import
threading` finds it loaded and `threading.RLock()` does not fail (scope). -/
def lazyExec {S : Type} (L : LlOps S) (s : S) : S × PyE Unit :=
  match L.selfLoader s with
  | .error e => (s, .error e)
  | .ok l1 =>
  match L.modSpec s with
  | .error e => (s, .error e)
  | .ok sp1 =>
  match L.setSpecLoader sp1 l1 s with
  | (s1, .error e) => (s1, .error e)
  | (s1, .ok ()) =>
  match L.selfLoader s1 with
  | .error e => (s1, .error e)
  | .ok l2 =>
  match L.setModLoader l2 s1 with
  | (s2, .error e) => (s2, .error e)
  | (s2, .ok ()) =>
  match L.dictCopy s2 with
  | .error e => (s2, .error e)
  | .ok d =>
  match L.modClass s2 with
  | .error e => (s2, .error e)
  | .ok c =>
  match L.modSpec s2 with
  | .error e => (s2, .error e)
  | .ok sp2 =>
  match L.setLoaderState sp2 { dict := d, cls := c, loading := false } s2 with
  | (s3, .error e) => (s3, .error e)
  | (s3, .ok ()) => L.setClass lazyCls s3

end PyLean.ImportSys.Lazy

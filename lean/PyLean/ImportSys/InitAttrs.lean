import PyLean.ImportSys.Bind

/-!
`_init_module_attrs` and `module_from_spec`, `Lib/importlib/_bootstrap.py:713-793`, CPython 3.15.2
(no `__cached__` any more): the import-related module attributes are filled in only where unset.
-/

namespace PyLean.ImportSys

/-- The `__file__` value `spec.origin` gives, `:772`. -/
def originVal (sp : SpecObj) : Val := match sp.origin with | some o => .str o | none => .none

theorem heap_mod_modify (h : Heap) (i j : Nat) (f : ModObj → ModObj) :
    ({ h with mods := h.mods.modify i f } : Heap).mod j =
      if i = j ∧ j < h.mods.length then f (h.mod j) else h.mod j := by
  simp only [Heap.mod, List.getD_eq_getElem?_getD, List.getElem?_modify]
  by_cases hij : i = j
  · subst hij
    by_cases hl : i < h.mods.length
    · simp [hl]
    · have : h.mods[i]? = none := List.getElem?_eq_none (by omega)
      simp [this, hl]
  · simp [hij]

theorem heap_spec_modify (h : Heap) (i j : Nat) (f : SpecObj → SpecObj) :
    ({ h with specs := h.specs.modify i f } : Heap).spec j =
      if i = j ∧ j < h.specs.length then f (h.spec j) else h.spec j := by
  simp only [Heap.spec, List.getD_eq_getElem?_getD, List.getElem?_modify]
  by_cases hij : i = j
  · subst hij
    by_cases hl : i < h.specs.length
    · simp [hl]
    · have : h.specs[i]? = none := List.getElem?_eq_none (by omega)
      simp [this, hl]
  · simp [hij]

/-- `_init_module_attrs(spec, module)` (`override=False`), `Lib/importlib/_bootstrap.py:713-776`,
for a valid module `m` and spec `s`, as the reference "Module attributes the import machinery
fills in" (5.4.4) and `importlib.util.module_from_spec` describe it: `__spec__` is set; each of
`__name__`, `__loader__`, `__package__`, `__path__` and `__file__` is set only when it is missing
or `None` (`__name__` to `spec.name`, `__package__` to `spec.parent`, `__path__` for a package,
`__file__` to `spec.origin` when `spec.has_location`); a package spec without a loader gets a
`NamespaceLoader` (on the spec and the module) and `__file__ = None`. Nothing else changes, no
warning, no exception. -/
def InitModuleAttrs : Prop :=
  ∀ (s m : Nat) (h : Heap), m < h.mods.length → s < h.specs.length →
    let r := initModuleAttrs s m h
    let o := h.mod m
    let sp := h.spec s
    let ns := !o.loaderSet && sp.loader == .none && sp.isPkg
    r.val = .ok () ∧ r.warns = [] ∧ r.heap.modules = h.modules ∧ r.heap.lazy = h.lazy ∧
    (r.heap.mod m).spec = .spec s ∧
    (r.heap.mod m).name = (if o.name = .none then .str sp.name else o.name) ∧
    (r.heap.mod m).package = (if o.package = .none then .str sp.parent else o.package) ∧
    (r.heap.mod m).path = (o.path || sp.isPkg) ∧
    (r.heap.mod m).loaderSet = (o.loaderSet || sp.loader != .none || sp.isPkg) ∧
    (r.heap.spec s).loader = (if ns then .ns else sp.loader) ∧
    (r.heap.mod m).file =
      (let f := if ns then some .none else o.file
       if sp.hasLocation && (f == none || f == some .none) then some (originVal sp) else f) ∧
    (r.heap.mod m).attrs = o.attrs ∧ (r.heap.mod m).all = o.all ∧ (r.heap.mod m).bound = o.bound

theorem getD_modify {α : Type} (l : List α) (i j : Nat) (f : α → α) (d : α) :
    (l.modify i f).getD j d = if i = j ∧ j < l.length then f (l.getD j d) else l.getD j d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_modify]
  by_cases hij : i = j
  · subst hij
    by_cases hl : i < l.length
    · simp [hl]
    · have : l[i]? = none := List.getElem?_eq_none (by omega)
      simp [this, hl]
  · simp [hij]

def modsAt (l : List ModObj) (j : Nat) : ModObj := l.getD j default
def specsAt (l : List SpecObj) (j : Nat) : SpecObj := l.getD j default

theorem heap_mod_eq (h : Heap) (j : Nat) : h.mod j = modsAt h.mods j := rfl
theorem heap_spec_eq (h : Heap) (j : Nat) : h.spec j = specsAt h.specs j := rfl

theorem modsAt_modify (l : List ModObj) (i j : Nat) (f : ModObj → ModObj) :
    modsAt (l.modify i f) j = if i = j ∧ j < l.length then f (modsAt l j) else modsAt l j :=
  getD_modify l i j f default

theorem specsAt_modify (l : List SpecObj) (i j : Nat) (f : SpecObj → SpecObj) :
    specsAt (l.modify i f) j = if i = j ∧ j < l.length then f (specsAt l j) else specsAt l j :=
  getD_modify l i j f default

set_option maxHeartbeats 8000000 in
theorem initModuleAttrs_proven : InitModuleAttrs := by
  intro s m h hm hs
  simp only [heap_mod_eq, heap_spec_eq]
  by_cases c1 : (modsAt h.mods m).name = .none <;>
  by_cases c2 : (modsAt h.mods m).loaderSet = true <;>
  by_cases c3 : (specsAt h.specs s).loader = .none <;>
  by_cases c4 : (specsAt h.specs s).isPkg = true <;>
  by_cases c5 : (modsAt h.mods m).package = .none <;>
  by_cases c6 : (modsAt h.mods m).path = true <;>
  by_cases c7 : (specsAt h.specs s).hasLocation = true <;>
  by_cases c8 : (modsAt h.mods m).file = none ∨ (modsAt h.mods m).file = some .none <;>
  simp only [initModuleAttrs, bind_assoc', getH_bind, updMod, updSpec, modifyH_bind, pure_bind,
    heap_mod_eq, heap_spec_eq, modsAt_modify, specsAt_modify, List.length_modify, hm, hs,
    and_self, if_true, if_false, c1, c2, c3, c4, c5, c6, c7, c8, beq_self_eq_true, beq_iff_eq,
    Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, eq_self_iff_true,
    true_and] <;>
  simp [c1, c2, c3, c4, c5, c6, c7, c8, SpecObj.parent, originVal, modsAt_modify, specsAt_modify,
    hm, hs, getH_bind, modifyH_bind, bind_assoc', pure_bind, heap_mod_eq, heap_spec_eq] <;>
  (cases (specsAt h.specs s).origin <;> rfl)

/-- The loader has no `create_module` (a `None` loader, a `NamespaceLoader`, or a user loader
without the method). -/
def NoCreate (env : Env) : LoaderRef → Prop
  | .user l => env.hasCreate l = false ∧ env.hasExec l = false
  | _ => True

theorem moduleFromSpec_fresh (env : Env) (s : Nat) (h : Heap) (hl : NoCreate env (h.spec s).loader) :
    moduleFromSpec env s h =
      (initModuleAttrs s h.mods.length >>= fun _ => pure h.mods.length)
        { h with mods := h.mods ++ [{ name := .str (h.spec s).name }] } := by
  simp only [moduleFromSpec, getH_bind]
  cases hld : (h.spec s).loader with
  | user l =>
    rw [hld] at hl
    obtain ⟨hc, hx⟩ := hl
    simp only [hc, hx, Bool.false_eq_true, if_false, pure_bind, getH_bind, bind_assoc']
    rfl
  | ns => simp only [pure_bind, getH_bind, bind_assoc']; rfl
  | none => simp only [pure_bind, getH_bind, bind_assoc']; rfl

/-- `module_from_spec(spec)`, `Lib/importlib/_bootstrap.py:779-793`, as `importlib.util.
module_from_spec` documents it ("If spec.loader.create_module does not return None, then any
pre-existing attributes will not be reset"): a loader with `exec_module` but no `create_module`
is refused with `ImportError('loaders that define exec_module() must also define
create_module()')` before anything changes; a loader without `create_module` gets a fresh module
(the next object) with `__name__ = spec.name`, `__spec__ = spec`, `__package__ = spec.parent`,
`__path__` exactly for a package, `__loader__` set unless both loader and search locations are
missing, and `__file__` = `spec.origin` when `spec.has_location` (else `None` for a namespace
package, else absent); a module `create_module` returns gets `_init_module_attrs` on top of
whatever the callback did. -/
def ModuleFromSpec : Prop :=
  ∀ (env : Env) (s : Nat) (h : Heap), s < h.specs.length →
    (∀ l, (h.spec s).loader = .user l → env.hasCreate l = false → env.hasExec l = true →
      moduleFromSpec env s h = ⟨h, [], .error (.importError
        "loaders that define exec_module() must also define create_module()")⟩) ∧
    (∀ l h1 w1 m, (h.spec s).loader = .user l → env.hasCreate l = true →
      env.create l s h = ⟨h1, w1, .ok (some m)⟩ →
      moduleFromSpec env s h =
        ⟨(initModuleAttrs s m h1).heap, w1 ++ ((initModuleAttrs s m h1).warns ++ []),
          match (initModuleAttrs s m h1).val with | .ok _ => .ok m | .error e => .error e⟩) ∧
    (NoCreate env (h.spec s).loader →
      let r := moduleFromSpec env s h
      let m := h.mods.length
      let sp := h.spec s
      r.val = .ok m ∧ r.warns = [] ∧ r.heap.modules = h.modules ∧
      (r.heap.mod m).name = .str sp.name ∧ (r.heap.mod m).spec = .spec s ∧
      (r.heap.mod m).package = .str sp.parent ∧ (r.heap.mod m).path = sp.isPkg ∧
      (r.heap.mod m).loaderSet = (sp.loader != .none || sp.isPkg) ∧
      (r.heap.mod m).file = (if sp.hasLocation then some (originVal sp)
        else if sp.loader == .none && sp.isPkg then some .none else none))

theorem moduleFromSpec_proven : ModuleFromSpec := by
  intro env s h hs
  refine ⟨fun l hl hc hx => ?_, fun l h1 w1 m hl hc hcr => ?_, fun hn => ?_⟩
  · simp [moduleFromSpec, getH_bind, hl, hc, hx, raise_bind]
  · simp only [moduleFromSpec, getH_bind, hl, hc, if_true]
    rw [bind_apply, hcr]
    simp only [pure_bind]
    rw [bind_apply]
    rcases (initModuleAttrs s m h1) with ⟨H, W, V⟩
    cases V <;> simp
  · rw [moduleFromSpec_fresh env s h hn]
    have hm : h.mods.length < ({ h with mods := h.mods ++ [{ name := .str (h.spec s).name }] } : Heap).mods.length := by
      simp
    have hs' : s < ({ h with mods := h.mods ++ [{ name := .str (h.spec s).name }] } : Heap).specs.length := hs
    obtain ⟨hv, hw, hmods, _, hspec, hname, hpkg, hpath, hld, _, hfile, _⟩ :=
      initModuleAttrs_proven s h.mods.length _ hm hs'
    have hfresh : ({ h with mods := h.mods ++ [{ name := .str (h.spec s).name }] } : Heap).mod h.mods.length =
        { name := .str (h.spec s).name } := by
      simp [Heap.mod]
    rw [bind_apply]
    rcases hr : initModuleAttrs s h.mods.length { h with mods := h.mods ++ [{ name := .str (h.spec s).name }] }
      with ⟨H, W, V⟩
    rw [hr] at hv hw hmods hspec hname hpkg hpath hld hfile
    simp only at hv hw hmods hspec hname hpkg hpath hld hfile
    subst hv hw
    simp only [pure_apply, List.append_nil]
    rw [hfresh] at hname hpkg hpath hld hfile
    have hsp : ({ h with mods := h.mods ++ [{ name := .str (h.spec s).name }] } : Heap).spec s = h.spec s := rfl
    rw [hsp] at hname hpkg hpath hld hfile
    refine ⟨by simp, by simp, hmods, ?_, hspec, ?_, ?_, ?_, ?_⟩
    · simpa using hname
    · simpa using hpkg
    · simpa using hpath
    · rw [hld]; simp
    · rw [hfile]
      cases h1 : (h.spec s).hasLocation <;> cases h2 : (h.spec s).loader <;>
        cases h3 : (h.spec s).isPkg <;> simp

end PyLean.ImportSys

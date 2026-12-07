import PyLean.ImportSys.FindLoad

/-!
After a submodule import, `_find_and_load_unlocked` binds the module on its parent and clears it
from `sys.lazy_modules` (`Lib/importlib/_bootstrap.py:1253-1267`); and C's
`import_ensure_initialized` agrees with importlib's `_is_initializing`.
-/

namespace PyLean.ImportSys

theorem bind_ok_dec {α β : Type} {x : M α} {f : α → M β} {h : Heap} {b : β}
    (hv : ((x >>= f) h).val = .ok b) : ∃ a h1 w1, x h = ⟨h1, w1, .ok a⟩ ∧
      (x >>= f) h = ⟨(f a h1).heap, w1 ++ (f a h1).warns, (f a h1).val⟩ := by
  rw [bind_apply] at hv ⊢
  rcases hx : x h with ⟨h1, w1, v⟩
  rw [hx] at hv
  cases v with
  | error e => simp at hv
  | ok a => exact ⟨a, h1, w1, rfl, rfl⟩

theorem mod_modify_self (h : Heap) (i : Nat) (f : ModObj → ModObj) (hi : i < h.mods.length) :
    ({ h with mods := h.mods.modify i f } : Heap).mod i = f (h.mod i) := by
  simp [Heap.mod, List.getD_eq_getElem?_getD, List.getElem?_modify, hi]

/-- The warning of `:1259-1260` (a `None` parent refuses `setattr`). -/
def setattrWarn (parent child : String) : Warn :=
  ("ImportWarning", s!"Cannot set an attribute on {reprStr parent} for child module {reprStr child}")

/-- What a successful submodule import leaves, `:1253-1267`: `name` is out of `sys.lazy_modules`,
and the parent in `sys.modules` (a valid module reference) has the attribute `child` bound to the
module returned, or is `None` and the `ImportWarning` was given. -/
def BoundOnParent (name parent child : String) (v : Option Nat) (H : Heap) (W : List Warn) : Prop :=
  name ∉ H.lazy ∧
  match H.get? parent with
  | some (some pm) => pm < H.mods.length →
      (H.mod pm).bound.lookup child = some v ∧ child ∈ (H.mod pm).attrs
  | some none => setattrWarn parent child ∈ W
  | none => False

theorem lookup_setBound (child : String) (v : Option Nat) (o : ModObj) :
    (o.setBound child v).bound.lookup child = some v ∧ child ∈ (o.setBound child v).attrs := by
  refine ⟨?_, ?_⟩
  · simp [ModObj.setBound, List.lookup]
  · simp only [ModObj.setBound]
    by_cases hc : child ∈ o.attrs
    · simp [hc]
    · simp [hc]

theorem catchM_setLazy (name : String) (k : Exc → M Unit) (h : Heap) :
    catchM (setLazyAttributes name) k h = ⟨{ h with lazy := h.lazy.filter (· != name) }, [], .ok ()⟩ :=
  rfl

theorem tail_post (name parent child : String) (module : Option Nat)
    (hpne : parent.isEmpty = false) (H : Heap) (v : Option Nat)
    (hv : (unlockedTail name parent child module H).val = .ok v) :
    v = module ∧ BoundOnParent name parent child v (unlockedTail name parent child module H).heap
      (unlockedTail name parent child module H).warns := by
  simp only [unlockedTail, hpne, Bool.not_false, if_true, sysModulesItem, bind_assoc',
    getH_bind] at hv ⊢
  cases hg : H.get? parent with
  | none => simp [hg, raise_bind] at hv
  | some pv =>
    cases pv with
    | none =>
      simp only [hg, pure_bind, warn_bind] at hv ⊢
      simp only [bind_apply, catchM_setLazy, pure_apply] at hv ⊢
      simp only [Except.ok.injEq] at hv
      subst hv
      refine ⟨rfl, ?_, ?_⟩
      · simp
      · simp [Heap.get?] at hg ⊢; simp [hg, setattrWarn]
    | some pm =>
      simp only [hg, pure_bind, updMod, modifyH_bind] at hv ⊢
      simp only [bind_apply, catchM_setLazy, pure_apply] at hv ⊢
      simp only [Except.ok.injEq] at hv
      subst hv
      refine ⟨rfl, ?_, ?_⟩
      · simp
      · simp only [Heap.get?] at hg ⊢
        simp only [hg]
        intro hlt
        have := mod_modify_self H pm (ModObj.setBound child module) (by simpa using hlt)
        simp only [Heap.mod] at this ⊢
        rw [this]
        exact lookup_setBound child module (H.mod pm)

theorem BoundOnParent.prefix {name parent child : String} {v : Option Nat} {H : Heap}
    {W : List Warn} (W' : List Warn) (hb : BoundOnParent name parent child v H W) :
    BoundOnParent name parent child v H (W' ++ W) := by
  refine ⟨hb.1, ?_⟩
  have h2 := hb.2
  revert h2
  cases H.get? parent with
  | none => exact id
  | some pv =>
    cases pv with
    | none => intro h2; exact List.mem_append_right _ h2
    | some pm => exact id

/-- `_find_and_load_unlocked(name, import_)`, from `_find_spec` on (`unlockedLoad`,
`Lib/importlib/_bootstrap.py:1238-1267`), for a submodule (`parent` not empty), any meta path,
any loader, and any `import_`: when it returns a module (or the `None` a loader left in
`sys.modules`), that value is bound as attribute `child` of the parent module in `sys.modules`
("the module is bound to its parent's namespace", reference 5.4.2 "Submodules"), or the parent
entry is `None` and the `ImportWarning` is given; and `name` is no longer in `sys.lazy_modules`
(`_imp._set_lazy_attributes`, new in 3.15). -/
def ParentBinding : Prop :=
  ∀ (env : Env) (name parent : String) (path ps : Option Nat) (child : String) (h : Heap)
    (v : Option Nat), parent.isEmpty = false →
    (unlockedLoad env name parent false path ps child h).val = .ok v →
    BoundOnParent name parent child v (unlockedLoad env name parent false path ps child h).heap
      (unlockedLoad env name parent false path ps child h).warns

theorem parentBinding_proven : ParentBinding := by
  intro env name parent path ps child h v hpne hv
  simp only [unlockedLoad] at hv ⊢
  obtain ⟨spec, h1, w1, _, eq1⟩ := bind_ok_dec hv
  rw [eq1] at hv ⊢
  cases spec with
  | none => simp at hv
  | some s =>
    dsimp only at hv ⊢
    cases ps with
    | some ps =>
      dsimp only at hv ⊢
      obtain ⟨u, h2, w2, _, eq2⟩ := bind_ok_dec hv
      rw [eq2] at hv ⊢
      obtain ⟨module, h3, w3, _, eq3⟩ := bind_ok_dec hv
      rw [eq3] at hv ⊢
      have ht := tail_post name parent child module hpne h3 v hv
      exact ((ht.2.prefix w3).prefix w2).prefix w1
    | none =>
      dsimp only at hv ⊢
      obtain ⟨module, h3, w3, _, eq3⟩ := bind_ok_dec hv
      rw [eq3] at hv ⊢
      have ht := tail_post name parent child module hpne h3 v hv
      exact (ht.2.prefix w3).prefix w1

/-- C's `import_ensure_initialized` (`Python/import.c:313-358`, 3.15.2: it now returns whether the
module was still initializing) and importlib's `_is_initializing` (`Lib/importlib/_bootstrap.py:
1274-1275`) agree on every module object in every state: both answer whether
`__spec__._initializing` is true (an absent or `None` `__spec__` counts as not initializing), and
the C function changes nothing (in one thread `_lock_unlock_module` takes and drops a lock that is
free or ours). -/
def EnsureInitializedTwin : Prop :=
  ∀ (m : Nat) (h : Heap), importEnsureInitialized m h = ⟨h, [], .ok (isInitializing h (some m))⟩

theorem ensureInitializedTwin_proven : EnsureInitializedTwin := by
  intro m h
  simp only [importEnsureInitialized, getH_bind, isInitializing]
  cases (h.mod m).spec <;> rfl

end PyLean.ImportSys

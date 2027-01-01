import PyLean.CoreLibs.Imx.Model

/-! What the functions of Imx do (Python/import.c, CPython 3.15.2) -/

namespace PyLean.CoreLibs.Imx
open PyLean.CoreLibs.Flp (T cs)

section
variable {O D : Type} (W : World O D)
/-- The list is filled with None to n items: it is `long`, or the append to a list of k items failed with e. -/
def Filled (l : List O) (n : Nat) (ok : List O → Prop) (bad : O → List O → Prop) : Prop :=
  ((∀ k, l.length ≤ k → k < n → W.append k = none) → ok (l ++ List.replicate (n - l.length) W.nothing)) ∧
  ∀ k e, l.length ≤ k → k < n → (∀ j, l.length ≤ j → j < k → W.append j = none) → W.append k = some e → bad e (l ++ List.replicate (k - l.length) W.nothing)
/-- m is stored at place i, after the list l was made so long. -/
def Stored (i : Int) (m : O) (l : List O) (s : St O D) (r : Int × St O D) : Prop :=
  (i < 0 → r = (-1, { s with modules := some l, exc := some (.told .indexError (cs "list assignment index out of range")) })) ∧
  (0 ≤ i → Filled W l (i.toNat + 1) (fun l => r = (0, { s with modules := some (l.set i.toNat m) })) fun e l => r = (-1, { s with modules := some l, exc := some (.other e) }))
end

structure Fns where
  next : ∀ {O D : Type}, St O D → Int × St O D
  getIndex : ∀ {O D : Type}, D → St O D → Int
  setIndex : ∀ {O D : Type} [DecidableEq D], D → Int → St O D → St O D
  check : ∀ {O D : Type}, Int → St O D → Option T
  get : ∀ {O D : Type} [DecidableEq O], World O D → Int → St O D → Option O
  set : ∀ {O D : Type}, World O D → Int → O → St O D → Int × St O D
  clearOne : ∀ {O D : Type}, World O D → Int → St O D → Res Int O D
  find : ∀ {O D : Type} [DecidableEq O], World O D → D → St O D → Option O × St O D
  addOld : ∀ {O D : Type}, World O D → O → Option D → St O D → Int × St O D
  add : ∀ {O D : Type} [DecidableEq O], World O D → O → Option D → St O D → Res Int O D
  remove : ∀ {O D : Type}, World O D → D → St O D → Res Int O D
  clear : ∀ {O D : Type} [DecidableEq D], World O D → St O D → St O D
def fns : Fns := ⟨next_, getIndex_, setIndex_, check_, fun W => get_ W, fun W => set_ W, fun W => clearOne_ W, fun W => find_ W, fun W => addOld_ W, fun W => add_ W, fun W => remove_ W, fun W => clear_ W⟩

structure Law (F : Fns) : Prop where
  next : ∀ {O D : Type} (s : St O D), F.next s = (s.last + 1, { s with last := s.last + 1 })
  getIndex : ∀ {O D : Type} (d : D) (s : St O D), F.getIndex d s = s.index d
  setIndex : ∀ {O D : Type} [DecidableEq D] (d : D) i (s : St O D), ∀ f, f d = i → (∀ x, x ≠ d → f x = s.index x) → F.setIndex d i s = { s with index := f }
  check : ∀ {O D : Type} i (s : St O D), (i ≤ 0 → F.check i s = some (cs "invalid module index")) ∧
    (0 < i → (s.modules = none → F.check i s = some (cs "Interpreters module-list not accessible.")) ∧
      ∀ l, s.modules = some l → (l.length ≤ i → F.check i s = some (cs "Module index out of bounds.")) ∧ (i < l.length → F.check i s = none))
  get : ∀ {O D : Type} [DecidableEq O] (W : World O D) i (s : St O D) m, F.get W i s = some m ↔ m ≠ W.nothing ∧ 0 < i ∧ ∃ l, s.modules = some l ∧ l[i.toNat]? = some m
  set : ∀ {O D : Type} (W : World O D) i m (s : St O D), (∀ l, s.modules = some l → Stored W i m l s (F.set W i m s)) ∧
    (s.modules = none → (∀ e, W.newList = some e → F.set W i m s = (-1, { s with exc := some (.other e) })) ∧ (W.newList = none → Stored W i m [] s (F.set W i m s)))
  clearOne : ∀ {O D : Type} (W : World O D) i (s : St O D), (∀ t, F.check i s = some t → F.clearOne W i s = .fatal (cs "_modules_by_index_clear_one") t none s) ∧
    (F.check i s = none → ∀ l, s.modules = some l → F.clearOne W i s = .val 0 { s with modules := some (l.set i.toNat W.nothing) })
  find : ∀ {O D : Type} [DecidableEq O] (W : World O D) d (s : St O D), (W.slots d = true → F.find W d s = (none, s)) ∧ (W.slots d = false → F.find W d s = (F.get W (s.index d) s, s))
  addOld : ∀ {O D : Type} (W : World O D) m (s : St O D), F.addOld W m none s = (-1, s) ∧
    ∀ d, (W.slots d = true → F.addOld W m (some d) s = (-1, { s with exc := some (.told .systemError (cs "PyState_AddModule called on module with slots")) })) ∧
      (W.slots d = false → F.addOld W m (some d) s = F.set W (s.index d) m s)
  add : ∀ {O D : Type} [DecidableEq O] (W : World O D) m (s : St O D), F.add W m none s = .fatal (cs "PyState_AddModule") (cs "module definition is NULL") none s ∧
    ∀ d, (W.slots d = true → F.add W m (some d) s = .val (-1) { s with exc := some (.told .systemError (cs "PyState_AddModule called on module with slots")) }) ∧
      (W.slots d = false → 0 ≤ s.index d →
        ((∃ l, s.modules = some l ∧ l[(s.index d).toNat]? = some m) → F.add W m (some d) s = .fatal (cs "PyState_AddModule") (cs "module %p already added") (some m) s) ∧
        ((∀ l, s.modules = some l → l[(s.index d).toNat]? ≠ some m) → let r := F.set W (s.index d) m s; F.add W m (some d) s = .val r.1 r.2))
  remove : ∀ {O D : Type} (W : World O D) d (s : St O D), (W.slots d = true → F.remove W d s = .val (-1) { s with exc := some (.told .systemError (cs "PyState_RemoveModule called on module with slots")) }) ∧
    (W.slots d = false → F.remove W d s = F.clearOne W (s.index d) s)
  clear : ∀ {O D : Type} [DecidableEq D] (W : World O D) (s : St O D), (s.modules = none → F.clear W s = s) ∧
    ∀ l, s.modules = some l → ∀ c, (∀ d, (∃ m ∈ l, W.isModule m = true ∧ W.defOf m = some d) → c d = none) → (∀ d, (¬∃ m ∈ l, W.isModule m = true ∧ W.defOf m = some d) → c d = s.copy d) →
      (W.setSlice = none → F.clear W s = { s with copy := c, modules := some [] }) ∧
      ∀ e, W.setSlice = some e → F.clear W s = { s with copy := c, exc := none, unraisable := s.unraisable ++ [(some (.other e), cs "Exception ignored while clearing interpreters module list")] }
end PyLean.CoreLibs.Imx

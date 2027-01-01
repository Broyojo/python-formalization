import PyLean.CoreLibs.Irx.Model

/-! What the functions of Irx do (Python/import.c, CPython 3.15.2). `r` is always the answer with the state that is left; where it can be `none`, that is a read from NULL. -/

namespace PyLean.CoreLibs.Irx
open PyLean.CoreLibs.Flp (T cs)
open PyLean.CoreLibs.Ixc (Val Base)

section
variable {O S : Type}
/-- After a call that gives something or NULL -/
def Then {A : Type} (c : Option A × St O S) (fails : St O S → Prop) (next : A → St O S → Prop) : Prop :=
  (c.1 = none → fails c.2) ∧ ∀ a, c.1 = some a → next a c.2
/-- After a call that gives a number, below 0 for a failure -/
def Works (c : Int × St O S) (fails next : St O S → Prop) : Prop := (c.1 < 0 → fails c.2) ∧ (0 ≤ c.1 → next c.2)
/-- u is s with no exception in the current thread state -/
def Cleared (s u : St O S) : Prop := u.exc s.thread.id = none ∧ (∀ n, n ≠ s.thread.id → u.exc n = s.exc n) ∧ u.thread = s.thread ∧ u.base = s.base ∧ u.out = s.out
/-- u is s with t as the current thread state -/
def Current (t : Thread) (s u : St O S) : Prop := u.thread = t ∧ u.exc = s.exc ∧ u.base = s.base ∧ u.out = s.out
variable (W : World O S)
def SwitchTo (t : Thread) (s : St O S) (r : Option Thread × St O S) : Prop :=
  (t.interp = W.main → r = (some t, s)) ∧ (t.interp ≠ W.main → Then (W.newThread W.main 5 s) (fun s => r = (none, s)) fun n s =>
    ∀ u, Current ⟨n, W.main⟩ (W.eff (.threadSwap ⟨n, W.main⟩) s) u → r = (some ⟨n, W.main⟩, u))
def SwitchBack (t m : Thread) (tempobj : Option O) (s r : St O S) : Prop :=
  let after (s : St O S) : Prop := ∀ u, Current t (W.eff (.threadSwap t) (W.eff (.threadClear m) s)) u → r = W.eff (.threadDelete m) u
  let next (s : St O S) : Prop := (tempobj = none → after s) ∧ ∀ o, tempobj = some o → after (W.eff (.drop o) s)
  (s.exc s.thread.id = none → next s) ∧ ∀ e, s.exc s.thread.id = some e →
    (W.isMemoryError e = true → ∀ u, Cleared s u → next u) ∧ (W.isMemoryError e = false → next (W.eff .print s))
def UpdateSays (t : Thread) (path name : O) (d : Nat) (single : Option (Update O)) (s : St O S) (r : Option (Option (Val O) × St O S)) : Prop :=
  let stored (u : Update O) (mInit : Option Nat) (mDict : Option O) : Prop := r = some (W.cacheSet path name d mInit u.mIndex mDict u.origin u.requiresGil s)
  (t.interp ≠ W.main → W.size d s.out ≠ -1 → r = some (none, s)) ∧
  (t.interp = W.main ∨ W.size d s.out = -1 → (single = none → r = none) ∧ ∀ u, single = some u → (u.mInit = none → stored u none u.mDict) ∧ ∀ f, u.mInit = some f → stored u (some f) none)
def FinishSays (t : Thread) (mod : O) (cached : Val O) (name : O) (modules : Option O) (s : St O S) (r : Int × St O S) : Prop :=
  Works (W.num (.indexSet t.interp cached.mIndex mod) s) (fun s => r = (-1, s)) fun s =>
    (modules = none → r = (0, s)) ∧ ∀ m, modules = some m → Works (W.num (.setItem m name mod) s) (fun s => r = (-1, s)) fun s => r = (0, s)
/-- The module gets its place in modules_by_index, or it goes out of sys.modules and the result is NULL. -/
def Placed (t : Thread) (cached : Val O) (modules name mod : O) (s : St O S) (r : Option (Option O × St O S)) : Prop :=
  Works (W.num (.indexSet t.interp cached.mIndex mod) s) (fun s => r = some (none, (W.num (.delItem modules name) s).2)) fun s => r = some (some mod, s)
/-- The module gets its `__file__`; a failure is cleared. -/
def Filed (mod filename : O) (s : St O S) (next : St O S → Prop) : Prop :=
  Works (W.num (.addObject mod (cs "__file__") filename) s) (fun s => ∀ u, Cleared s u → next u) next
def ReloadSays (t : Thread) (cached : Val O) (info : Info O) (s : St O S) (r : Option (Option O × St O S)) : Prop :=
  let name := W.utf8 info.name s
  let null (s : St O S) : Prop := r = some (none, s)
  Works (W.num (.allowed name.1) name.2) null fun s =>
    let modules := W.modules t.interp s.out
    (W.size cached.definition s.out = -1 →
      (W.cachedDict cached info.name info.path s = none → null s) ∧ ∀ copy, W.cachedDict cached info.name info.path s = some copy →
        Then (W.call (.addModule t info.name) s) null fun mod s => Then (W.call (.moduleDict mod) s) null fun dict s =>
          Works (W.num (.dictUpdate dict copy) s) null fun s => Placed W t cached modules info.name mod s r) ∧
    (W.size cached.definition s.out ≠ -1 →
      ((s.base cached.definition).mInit = none → null s) ∧ ∀ p0, (s.base cached.definition).mInit = some p0 → let i := W.runInit p0 info s
        (∀ e, i.1 = .failed e → null (W.eff (.applyError e name.1) i.2)) ∧ (∀ d, i.1 = .multi d → r = none) ∧
        ∀ mod d, i.1 = .single mod d →
          let store (s : St O S) : Prop := let b := W.num (.setItem modules info.name mod) s
            (b.1 = -1 → null b.2) ∧ (b.1 ≠ -1 → Placed W t cached modules info.name mod b.2 r)
          (info.filename = none → store i.2) ∧ ∀ f, info.filename = some f → Filed W mod f i.2 store)
def ModexportSays (ex0 : Nat) (info : Info O) (spec : O) (s : St O S) (r : Option O × St O S) : Prop :=
  let x := W.export' ex0 s
  (x.1 = none → (x.2.exc x.2.thread.id ≠ none → r = (none, x.2)) ∧
    (x.2.exc x.2.thread.id = none → r = (none, W.eff (.format .systemError (cs "module export hook for module %R failed without setting an exception") info.name) x.2))) ∧
  ∀ slots, x.1 = some slots →
    let make (s : St O S) : Prop := Then (W.call (.fromSlots slots spec) s) (fun s => r = (none, s)) fun mod s =>
      (W.isModule mod = false ∨ W.hasToken mod s.out = true → r = (some mod, s)) ∧ (W.isModule mod = true → W.hasToken mod s.out = false → r = (some mod, W.eff (.setToken mod slots) s))
    (x.2.exc x.2.thread.id = none → make x.2) ∧ (x.2.exc x.2.thread.id ≠ none → make (W.eff (.format .systemError (cs "module export hook for module %R raised unreported exception") info.name) x.2))
end

structure Fns where
  switchTo : ∀ {O S : Type}, World O S → Thread → St O S → Option Thread × St O S
  switchBack : ∀ {O S : Type}, World O S → Thread → Thread → Option O → St O S → St O S
  update : ∀ {O S : Type}, World O S → Thread → O → O → Nat → Option (Update O) → St O S → Option (Option (Val O) × St O S)
  finish : ∀ {O S : Type}, World O S → Thread → O → Val O → O → Option O → St O S → Int × St O S
  reload : ∀ {O S : Type}, World O S → Thread → Val O → Info O → St O S → Option (Option O × St O S)
  find : ∀ {O S : Type}, World O S → Thread → Info O → St O S → Option ((Option O × Option (Val O)) × St O S)
  modexport : ∀ {O S : Type}, World O S → Nat → Info O → O → St O S → Option O × St O S
  run : ∀ {O S : Type}, World O S → Thread → Nat → Info O → O → O → St O S → Option (Option O × St O S)
  clearSingle : ∀ {O S : Type}, World O S → Nat → O → O → St O S → Int × St O S
  clearExtension : ∀ {O S : Type}, World O S → O → O → St O S → Int × St O S
  fixup : ∀ {O S : Type}, World O S → Thread → O → List Nat → Option O → St O S → Option (Int × St O S)
def fns : Fns := ⟨switchTo_, switchBack_, update_, finish_, reload_, find_, modexport_, run_, clearSingle_, clearExtension_, fixup_⟩

section
variable {O S : Type} (F : Fns) (W : World O S)
def FindSays (t : Thread) (info : Info O) (s : St O S) (r : Option ((Option O × Option (Val O)) × St O S)) : Prop :=
  Then (W.cacheGet info.path info.name s) (fun s => r = some ((none, none), s)) fun cached s =>
    let null (s : St O S) : Prop := r = some ((none, some cached), s)
    let name := W.utf8 info.name s
    Works (W.num (.allowed name.1) name.2) null fun s =>
      (F.reload W t cached info s = none → r = none) ∧ ∀ c, F.reload W t cached info s = some c → Then c null fun mod s =>
        (W.verbose t.interp s.out = 0 → r = some ((some mod, some cached), s)) ∧
        (W.verbose t.interp s.out ≠ 0 → r = some ((some mod, some cached), W.eff (.stderr (cs "import %U # previously loaded (%R)\n") info.name info.path) s))
/-- After the init function gave a module, in the thread state m: the definition goes into the cache, the thread state is t again, and the module gets its places, or is made once more from the cache. -/
def Added (t m : Thread) (p0 : Nat) (info : Info O) (mod : O) (d : Nat) (s : St O S) (r : Option (Option O × St O S)) : Prop :=
  let null (s : St O S) : Prop := r = some (none, s)
  let allowed := W.num (.allowed (some (W.bytes info.nameEncoded)))
  let here (c : Option (Val O)) (s : St O S) : Prop := Works (allowed s) null fun s => (c = none → r = none) ∧ ∀ v, c = some v →
    Works (F.finish W t mod v info.name (some (W.modules t.interp s.out)) s) null fun s => r = some (some mod, s)
  let away (c : Option (Val O)) (s : St O S) : Prop := Works (allowed (F.switchBack W t m (some mod) s)) null fun s => (c = none → r = none) ∧ ∀ v, c = some v → r = F.reload W t v info s
  let cache (u : Update O) (s : St O S) : Prop := let c := F.update W m info.path info.name d (some u) s
    (c = none → r = none) ∧ ∀ x, c = some x → (m.id = t.id → here x.1 x.2) ∧ (m.id ≠ t.id → away x.1 x.2)
  let index := (s.base d).mIndex
  (W.size d s.out = -1 → let x := W.call (.moduleDict mod) s; cache ⟨none, index, x.1, info.origin, false⟩ x.2) ∧ (W.size d s.out ≠ -1 → cache ⟨some p0, index, none, info.origin, false⟩ s)
/-- The same with the filename before it: in another thread state than t, a copy of it. When there is no copy, the result is NULL, and the thread state stays m. -/
def Single (t m : Thread) (p0 : Nat) (info : Info O) (mod : O) (d : Nat) (s : St O S) (r : Option (Option O × St O S)) : Prop :=
  let add (s : St O S) : Prop := Added F W t m p0 info mod d s r
  let file (f : O) (s : St O S) : Prop := let i := W.intern s.thread.interp f s; Filed W mod i.1 i.2 add
  (info.filename = none → add s) ∧ ∀ f, info.filename = some f → (m.id = t.id → file f s) ∧ (m.id ≠ t.id → Then (W.call (.copy f) s) (fun s => r = some (none, s)) file)
def RunSays (t : Thread) (p0 : Nat) (info : Info O) (spec : O) (s : St O S) (r : Option (Option O × St O S)) : Prop :=
  Then (F.switchTo W t s) (fun s => r = some (none, s)) fun m s => let i := W.runInit p0 info s
    (∀ e, i.1 = .failed e → let u := W.eff (.applyError e (some (W.bytes info.nameEncoded))) i.2
      (m.id = t.id → r = some (none, u)) ∧
      (m.id ≠ t.id → r = some (none, W.eff (.error .importError (cs "failed to import from subinterpreter due to exception")) (F.switchBack W t m none (W.eff (.unraisable (cs "Exception while importing from subinterpreter")) u))))) ∧
    (∀ d, i.1 = .multi d → (m.id = t.id → r = some (W.call (.fromDef d spec) i.2)) ∧ (m.id ≠ t.id → r = some (W.call (.fromDef d spec) (F.switchBack W t m none i.2)))) ∧
    ∀ mod d, i.1 = .single mod d → Single F W t m p0 info mod d i.2 r
def ClearSays (interp : Nat) (name path : O) (s : St O S) (r : Int × St O S) : Prop :=
  let c := W.cacheGet path name s
  (c.1 = none → (c.2.exc c.2.thread.id ≠ none → r = (-1, c.2)) ∧ (c.2.exc c.2.thread.id = none → r = (0, c.2))) ∧
  ∀ v, c.1 = some v → ∀ u : St O S, u.base v.definition = ⟨none, 0, none⟩ → (∀ n, n ≠ v.definition → u.base n = c.2.base n) → u.exc = c.2.exc → u.thread = c.2.thread → u.out = c.2.out →
    let next (s : St O S) : Prop := Then (F.switchTo W s.thread s) (fun s => r = (-1, s)) fun m u => let u := W.eff (.cacheDelete path name) u
      (m.id = s.thread.id → r = (0, u)) ∧ (m.id ≠ s.thread.id → r = (0, F.switchBack W s.thread m none u))
    (W.indexOk interp v.mIndex u.out = false → next u) ∧ (W.indexOk interp v.mIndex u.out = true → Works (W.num (.indexClear interp v.mIndex) u) (fun s => r = (-1, s)) next)
def FixupSays (t : Thread) (mod : O) (name : List Nat) (modules : Option O) (s : St O S) (r : Option (Int × St O S)) : Prop :=
  Then (W.call (.internText name) s) (fun s => r = some (-1, s)) fun name s =>
    (W.defOf mod s.out = none → r = some (-1, W.eff (.badCall 2426) s)) ∧ ∀ d, W.defOf mod s.out = some d →
      let end' (v : Val O) (s : St O S) : Prop := Works (F.finish W t mod v name modules s) (fun s => r = some (-1, s)) fun s => r = some (0, s)
      Then (W.cacheGet name name s) (fun s => let c := F.update W t name name d (some ⟨none, (s.base d).mIndex, none, 1, false⟩) s
        (c = none → r = none) ∧ ∀ x, c = some x → Then x (fun s => r = some (-1, s)) end') end'
end

structure Law (F : Fns) : Prop where
  switchTo : ∀ {O S : Type} (W : World O S) t s, SwitchTo W t s (F.switchTo W t s)
  switchBack : ∀ {O S : Type} (W : World O S) t m o s, SwitchBack W t m o s (F.switchBack W t m o s)
  update : ∀ {O S : Type} (W : World O S) t path name d u s, UpdateSays W t path name d u s (F.update W t path name d u s)
  finish : ∀ {O S : Type} (W : World O S) t mod v name modules s, FinishSays W t mod v name modules s (F.finish W t mod v name modules s)
  reload : ∀ {O S : Type} (W : World O S) t v info s, ReloadSays W t v info s (F.reload W t v info s)
  find : ∀ {O S : Type} (W : World O S) t info s, FindSays F W t info s (F.find W t info s)
  modexport : ∀ {O S : Type} (W : World O S) ex0 info spec s, ModexportSays W ex0 info spec s (F.modexport W ex0 info spec s)
  run : ∀ {O S : Type} (W : World O S) t p0 info spec modules s, RunSays F W t p0 info spec s (F.run W t p0 info spec modules s)
  clearSingle : ∀ {O S : Type} (W : World O S) interp name path s, ClearSays F W interp name path s (F.clearSingle W interp name path s)
  clearExtension : ∀ {O S : Type} (W : World O S) name filename s, let r := F.clearSingle W s.thread.interp name filename s
    (r.1 < 0 → F.clearExtension W name filename s = (-1, r.2)) ∧ (0 ≤ r.1 → F.clearExtension W name filename s = (0, r.2))
  fixup : ∀ {O S : Type} (W : World O S) t mod name modules s, FixupSays F W t mod name modules s (F.fixup W t mod name modules s)
end PyLean.CoreLibs.Irx

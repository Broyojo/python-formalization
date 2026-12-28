import PyLean.ImportSys.Zip

/-!
The two loaders of Lib/zipimport.py (CPython 3.15.2) with the objects that they return and store:
`_get_zlib_decompress_func` (:566-588) and `_get_zstd_decompressor_class` (:597-622). ZipImp.lean, whose reader needs only
success or failure, has the same bodies without the objects.

The module globals hold objects. The import machinery is outside: it may do anything to the globals (an archive may
hold a zlib.py, whose import comes back here) and may raise.
-/

namespace PyLean.ImportSys.ZipLoad

open PyLean PyLean.ImportSys PyLean.ImportSys.Zip

/-- The globals of `zipimport` that the loaders use, the lines given to `_bootstrap._verbose_message`, and the rest
of the world. -/
structure G (O W : Type) where
  zlib : O
  importingZlib : Bool
  zstdCls : O
  zstdFs : O
  importingZstd : Bool
  said : List String
  world : W

structure Env (O W : Type) where
  /-- `bool(x)`. -/
  truth : O → Bool
  /-- `IMPORT_NAME`: the module, or an exception; the globals as it leaves them. -/
  importName : String → G O W → G O W × PyE O
  /-- `IMPORT_FROM`: the module's attribute. -/
  importFrom : O → String → G O W → G O W × PyE O

abbrev SE (O W α : Type) := G O W → G O W × PyE α

variable {O W : Type}

def say (m : String) (g : G O W) : G O W := { g with said := g.said ++ [m] }

/-- `from zlib import decompress as _zlib_decompress` (:580): the global is stored last. -/
def fromZlib (E : Env O W) : SE O W Unit := fun g =>
  match E.importName "zlib" g with
  | (g, .error e) => (g, .error e)
  | (g, .ok m) =>
    match E.importFrom m "decompress" g with
    | (g, .error e) => (g, .error e)
    | (g, .ok d) => ({ g with zlib := d }, .ok ())

/-- `_get_zlib_decompress_func()`, :566-588. -/
def zlibLoader (E : Env O W) : SE O W O := fun g =>
  if E.truth g.zlib then (g, .ok g.zlib)
  else if g.importingZlib then
    (say "zipimport: zlib UNAVAILABLE" g, .error (zie "can't decompress data; zlib not available"))
  else
    match fromZlib E { g with importingZlib := true } with
    | (g, .ok ()) =>
      let g := { g with importingZlib := false }
      let g := say "zipimport: zlib available" g
      (g, .ok g.zlib)
    | (g, .error e) =>
      if isException e then
        let g := say "zipimport: zlib UNAVAILABLE" g
        ({ g with importingZlib := false }, .error (zie "can't decompress data; zlib not available"))
      else ({ g with importingZlib := false }, .error e)

/-- `from _zstd import (ZstdDecompressor as ..., get_frame_size as ...)` (:611-614): each global is stored before the
next name is looked up. -/
def fromZstd (E : Env O W) : SE O W Unit := fun g =>
  match E.importName "_zstd" g with
  | (g, .error e) => (g, .error e)
  | (g, .ok m) =>
    match E.importFrom m "ZstdDecompressor" g with
    | (g, .error e) => (g, .error e)
    | (g, .ok c) =>
      match E.importFrom m "get_frame_size" { g with zstdCls := c } with
      | (g, .error e) => (g, .error e)
      | (g, .ok f) => ({ g with zstdFs := f }, .ok ())

/-- `_get_zstd_decompressor_class()`, :597-622. -/
def zstdLoader (E : Env O W) : SE O W O := fun g =>
  if E.truth g.zstdCls && E.truth g.zstdFs then (g, .ok g.zstdCls)
  else if g.importingZstd then
    (say "zipimport: zstd UNAVAILABLE" g, .error (zie "can't decompress data; zstd not available"))
  else
    match fromZstd E { g with importingZstd := true } with
    | (g, .ok ()) =>
      let g := { g with importingZstd := false }
      let g := say "zipimport: zstd available" g
      (g, .ok g.zstdCls)
    | (g, .error e) =>
      if isException e then
        let g := say "zipimport: zstd UNAVAILABLE" g
        ({ g with importingZstd := false }, .error (zie "can't decompress data; zstd not available"))
      else ({ g with importingZstd := false }, .error e)

/-! ### What they do -/

abbrev Loader := {O W : Type} → Env O W → SE O W O

/-- The exception that leaves the loader when the import raised `e`, with the message that is written before. -/
def Fails (lib : String) (e : Exc) (g g' : G O W) (r : PyE O) : Prop :=
  if isException e then g'.said = g.said ++ [s!"zipimport: {lib} UNAVAILABLE"] ∧ r = .error (zie s!"can't decompress data; {lib} not available")
  else g'.said = g.said ∧ r = .error e

/-- `load` is `_get_zlib_decompress_func`. -/
def IsZlibLoader (load : Loader) : Prop :=
  ∀ (O W : Type) (E : Env O W) (g : G O W),
    -- a true `_zlib_decompress` is returned as it is, and nothing is imported, written or changed
    (E.truth g.zlib = true → load E g = (g, .ok g.zlib)) ∧
    -- an import that is running already is not started again
    (E.truth g.zlib = false → g.importingZlib = true → load E g =
      ({ g with said := g.said ++ ["zipimport: zlib UNAVAILABLE"] }, .error (zie "can't decompress data; zlib not available"))) ∧
    -- else zlib is imported with the flag set
    (E.truth g.zlib = false → g.importingZlib = false →
      -- success with the object `d`: `d` is returned and is in the global, true or not; the flag is false again
      (∀ g1 m g2 d, E.importName "zlib" { g with importingZlib := true } = (g1, .ok m) → E.importFrom m "decompress" g1 = (g2, .ok d) →
        load E g = ({ g2 with zlib := d, importingZlib := false, said := g2.said ++ ["zipimport: zlib available"] }, .ok d)) ∧
      -- failure: the globals are as the import left them, with the flag false
      (∀ g1 e, (E.importName "zlib" { g with importingZlib := true } = (g1, .error e) ∨
          ∃ g0 m, E.importName "zlib" { g with importingZlib := true } = (g0, .ok m) ∧ E.importFrom m "decompress" g0 = (g1, .error e)) →
        ∃ said, (load E g).1 = { g1 with importingZlib := false, said := said } ∧ Fails "zlib" e g1 (load E g).1 (load E g).2)) ∧
    -- so a second call after a success gives the same object and imports nothing
    (∀ g' d, load E g = (g', .ok d) → E.truth d = true → load E g' = (g', .ok d))

/-- `load` is `_get_zstd_decompressor_class`: it returns the class and never `get_frame_size`, but wants both. -/
def IsZstdLoader (load : Loader) : Prop :=
  ∀ (O W : Type) (E : Env O W) (g : G O W),
    (E.truth g.zstdCls = true ∧ E.truth g.zstdFs = true → load E g = (g, .ok g.zstdCls)) ∧
    (¬ (E.truth g.zstdCls = true ∧ E.truth g.zstdFs = true) → g.importingZstd = true → load E g =
      ({ g with said := g.said ++ ["zipimport: zstd UNAVAILABLE"] }, .error (zie "can't decompress data; zstd not available"))) ∧
    (¬ (E.truth g.zstdCls = true ∧ E.truth g.zstdFs = true) → g.importingZstd = false →
      -- success with the class `c` and the function `f`: the class is returned as the global holds it when the second name has been looked up
      (∀ g1 m g2 c g3 f, E.importName "_zstd" { g with importingZstd := true } = (g1, .ok m) →
        E.importFrom m "ZstdDecompressor" g1 = (g2, .ok c) → E.importFrom m "get_frame_size" { g2 with zstdCls := c } = (g3, .ok f) →
        load E g = ({ g3 with zstdFs := f, importingZstd := false, said := g3.said ++ ["zipimport: zstd available"] }, .ok g3.zstdCls)) ∧
      -- failure; when only the second name fails the class stays in its global
      (∀ g1 e, (E.importName "_zstd" { g with importingZstd := true } = (g1, .error e) ∨
          (∃ g0 m, E.importName "_zstd" { g with importingZstd := true } = (g0, .ok m) ∧ E.importFrom m "ZstdDecompressor" g0 = (g1, .error e)) ∨
          (∃ g0 m g2 c, E.importName "_zstd" { g with importingZstd := true } = (g0, .ok m) ∧ E.importFrom m "ZstdDecompressor" g0 = (g2, .ok c) ∧
            E.importFrom m "get_frame_size" { g2 with zstdCls := c } = (g1, .error e))) →
        ∃ said, (load E g).1 = { g1 with importingZstd := false, said := said } ∧ Fails "zstd" e g1 (load E g).1 (load E g).2)) ∧
    (∀ g' d, load E g = (g', .ok d) → E.truth d = true → E.truth g'.zstdFs = true → load E g' = (g', .ok d))

def Loaders : Prop := IsZlibLoader @zlibLoader ∧ IsZstdLoader @zstdLoader

theorem zlib_ok : IsZlibLoader @zlibLoader := by
  intro O W E g
  have a1 : E.truth g.zlib = true → zlibLoader E g = (g, .ok g.zlib) := fun h => by simp [zlibLoader, h]
  refine ⟨a1, fun h h2 => by simp [zlibLoader, h, h2, say], fun h h2 => ⟨fun g1 m g2 d e1 e2 => ?_, fun g1 e he => ?_⟩, fun g' d hr ht => ?_⟩
  · simp [zlibLoader, h, h2, fromZlib, e1, e2, say]
  · have hf : fromZlib E { g with importingZlib := true } = (g1, .error e) := by
      rcases he with e1 | ⟨g0, m, e1, e2⟩ <;> simp [fromZlib, *]
    cases hx : isException e
    · exact ⟨g1.said, by simp [zlibLoader, h, h2, hf, hx], by simp [zlibLoader, h, h2, hf, hx, Fails]⟩
    · exact ⟨g1.said ++ ["zipimport: zlib UNAVAILABLE"], by simp [zlibLoader, h, h2, hf, hx, say], by
        simp [zlibLoader, h, h2, hf, hx, Fails, say]; decide⟩
  · have : g'.zlib = d := by
      unfold zlibLoader at hr
      split at hr
      · cases hr; rfl
      · split at hr
        · cases hr
        · split at hr
          · cases hr; rfl
          · split at hr <;> cases hr
    subst this
    simp [zlibLoader, ht]

theorem zstd_ok : IsZstdLoader @zstdLoader := by
  intro O W E g
  have neg : ¬ (E.truth g.zstdCls = true ∧ E.truth g.zstdFs = true) → (E.truth g.zstdCls && E.truth g.zstdFs) = false := by
    intro h; cases h1 : E.truth g.zstdCls <;> cases h2 : E.truth g.zstdFs <;> simp_all
  refine ⟨fun h => by simp [zstdLoader, h.1, h.2], fun h h2 => by simp [zstdLoader, neg h, h2, say],
    fun h h2 => ⟨fun g1 m g2 c g3 f e1 e2 e3 => ?_, fun g1 e he => ?_⟩, fun g' d hr ht hf => ?_⟩
  · simp [zstdLoader, neg h, h2, fromZstd, e1, e2, e3, say]
  · have hf : fromZstd E { g with importingZstd := true } = (g1, .error e) := by
      rcases he with e1 | ⟨g0, m, e1, e2⟩ | ⟨g0, m, g2, c, e1, e2, e3⟩ <;> simp [fromZstd, *]
    cases hx : isException e
    · exact ⟨g1.said, by simp [zstdLoader, neg h, h2, hf, hx], by simp [zstdLoader, neg h, h2, hf, hx, Fails]⟩
    · exact ⟨g1.said ++ ["zipimport: zstd UNAVAILABLE"], by simp [zstdLoader, neg h, h2, hf, hx, say], by
        simp [zstdLoader, neg h, h2, hf, hx, Fails, say]; decide⟩
  · have : g'.zstdCls = d := by
      unfold zstdLoader at hr
      split at hr
      · cases hr; rfl
      · split at hr
        · cases hr
        · split at hr
          · cases hr; rfl
          · split at hr <;> cases hr
    subst this
    simp [zstdLoader, ht, hf]

theorem loaders_proven : Loaders := ⟨zlib_ok, zstd_ok⟩

/-! ### Wrong functions -/

/-- Objects are numbers, 0 is `None`; the module is 1 and its attributes are 7, 8 and 9. -/
def tEnv : Env Nat Unit where
  truth n := n != 0
  importName _ g := (g, .ok 1)
  importFrom _ n g := (g, .ok (if n = "decompress" then 7 else if n = "ZstdDecompressor" then 8 else 9))

def g0 : G Nat Unit := ⟨0, false, 0, 0, false, [], ()⟩

def okOf {α : Type} : PyE α → Option α
  | .ok a => some a
  | .error _ => none

/-- `load` with its result, or its final globals, replaced. -/
def mapRet (f : Loader) (k : {O W : Type} → G O W → O → O) : Loader := fun E g =>
  match f E g with
  | (g', .ok x) => (g', .ok (k g' x))
  | r => r
def mapEnd (f : Loader) (k : {O W : Type} → G O W → G O W → G O W) : Loader := fun E g => (k g (f E g).1, (f E g).2)

theorem zlibFresh {load : Loader} (h : IsZlibLoader load) : okOf (load tEnv g0).2 = some 7 ∧ (load tEnv g0).1.zlib = 7 ∧
    (load tEnv g0).1.importingZlib = false := by
  have := ((h Nat Unit tEnv g0).2.2.1 rfl rfl).1 _ _ _ _ rfl rfl
  change load tEnv g0 = _ at this
  rw [this]; exact ⟨rfl, rfl, rfl⟩
theorem zstdFresh {load : Loader} (h : IsZstdLoader load) : okOf (load tEnv g0).2 = some 8 ∧ (load tEnv g0).1.zstdCls = 8 ∧
    (load tEnv g0).1.zstdFs = 9 := by
  have := ((h Nat Unit tEnv g0).2.2.1 (by decide) rfl).1 _ _ _ _ _ _ rfl rfl rfl
  change load tEnv g0 = _ at this
  rw [this]; exact ⟨rfl, rfl, rfl⟩

/-- Another object is returned: what the global held before (`None`) for zlib, `get_frame_size` for zstd (the reviews'). -/
theorem zlibReturnsOld_wrong : ¬ IsZlibLoader (fun E g => match zlibLoader E g with | (g', .ok _) => (g', .ok g.zlib) | r => r) :=
  fun h => absurd (zlibFresh h).1 (by decide)
theorem zstdReturnsFs_wrong : ¬ IsZstdLoader (mapRet @zstdLoader fun g _ => g.zstdFs) := fun h => absurd (zstdFresh h).1 (by decide)
/-- The object is returned but not stored: a local variable, without the `global` statement. -/
theorem zlibNotStored_wrong : ¬ IsZlibLoader (mapEnd @zlibLoader fun g g' => { g' with zlib := g.zlib }) :=
  fun h => absurd (zlibFresh h).2.1 (by decide)
theorem zstdFsNotStored_wrong : ¬ IsZstdLoader (mapEnd @zstdLoader fun g g' => { g' with zstdFs := g.zstdFs }) :=
  fun h => absurd (zstdFresh h).2.2 (by decide)
/-- The flag stays set. -/
theorem zlibFlag_wrong : ¬ IsZlibLoader (mapEnd @zlibLoader fun _ g' => { g' with importingZlib := true }) :=
  fun h => absurd (zlibFresh h).2.2 (by decide)
/-- Imported at every call. -/
theorem zlibNoCache_wrong : ¬ IsZlibLoader (fun E g => zlibLoader { E with truth := fun _ => false } g) := fun h =>
  absurd (congrArg (fun r => okOf r.2) ((h Nat Unit tEnv { g0 with zlib := 5 }).1 rfl)) (by decide)
/-- The class alone counts as loaded. -/
theorem zstdHalf_wrong : ¬ IsZstdLoader (fun E g => if E.truth g.zstdCls then (g, .ok g.zstdCls) else zstdLoader E g) := fun h =>
  absurd (congrArg (fun r => okOf r.2) (((h Nat Unit tEnv { g0 with zstdCls := 5 }).2.2.1 (by decide) rfl).1 _ _ _ _ _ _ rfl rfl rfl)) (by decide)
/-- The class is dropped again when `get_frame_size` is missing. -/
theorem zstdRollback_wrong : ¬ IsZstdLoader (fun E g => match zstdLoader E g with
    | (g', .error e) => ({ g' with zstdCls := g.zstdCls }, .error e) | r => r) := fun h => by
  obtain ⟨said, h1, _⟩ := ((h Nat Unit { tEnv with importFrom := fun _ n g => if n = "get_frame_size" then (g, .error (.valueError "x")) else (g, .ok 8) }
    g0).2.2.1 (by decide) rfl).2 { g0 with importingZstd := true, zstdCls := 8 } (.valueError "x") (.inr (.inr ⟨_, _, _, _, rfl, rfl, rfl⟩))
  have h2 : (0 : Nat) = 8 := congrArg G.zstdCls h1
  omega

end PyLean.ImportSys.ZipLoad

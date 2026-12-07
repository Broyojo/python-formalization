import PyLean.ImportSys.Twins

/-!
The whole of `builtins.__import__` against `importlib.__import__`, given the same `import_`.
-/

namespace PyLean.ImportSys

@[simp] theorem valAgree_self {α : Type} [DecidableEq α] (v : Except Exc α) :
    valAgree v v = true := by
  cases v <;> simp [valAgree]

/-- importlib's `_sanity_check` and `_resolve_name` for a known package, as `_gcd_import` runs
them (`Lib/importlib/_bootstrap.py:1386-1388`). -/
def pyAbsName (nm : String) (p : Val) (level : Int) : M String :=
  sanityCheck (.str nm) p level >>= fun _ =>
    match p with
    | .str ps => resolveName nm ps level
    | _ => raise .unreachable

/-- The absolute name importlib's `__import__` reaches before `_find_and_load`. -/
def pyAbs (nm : String) (g : Globals) (level : Int) : M String :=
  if level = 0 then (if nm = "" then raise (.valueError "Empty module name") else pure nm)
  else calcPackage (match g with | .absent | .none => .dict [] | g => g) >>= fun p =>
    pyAbsName nm p level

def noParent : Exc := .importError "attempted relative import with no known parent package"

theorem resolveTail_empty (nm : String) (level : Int) :
    resolveTail nm "" level = raise noParent := by
  funext h; simp [resolveTail, bind_apply, noParent]

theorem pyAbsName_str (nm p : String) (level : Int) (h1 : 0 < level) (h2 : level ≤ intMax) :
    pyAbsName nm (.str p) level = resolveTail nm p level := by
  by_cases hp : p = ""
  · subst hp
    rw [resolveTail_empty]
    funext h
    simp [pyAbsName, sanityCheck, bind_apply, noParent, h1, show ¬ level < 0 by omega]
  · have he : p.isEmpty = false := String.isEmpty_eq_false_iff.mpr hp
    rw [← resolveNameTwins_proven nm p level (by omega) h2 hp]
    funext h
    simp [pyAbsName, sanityCheck, bind_apply, h1, show ¬ level < 0 by omega, he,
      show level ≠ 0 by omega]

theorem pyAbsName_nonstr (nm : String) (v : Val) (level : Int) (h1 : 0 < level)
    (hv : ∀ s, v ≠ .str s) :
    pyAbsName nm v level = raise (.typeError "__package__ not set to a string") := by
  funext h
  cases v with
  | str s => exact absurd rfl (hv s)
  | _ => simp [pyAbsName, sanityCheck, bind_apply, h1, show ¬ level < 0 by omega]

/-- The globals both twins can read the same way: at level 0 they are not read; otherwise a dict
whose `__package__` is a str or None and whose `__name__` is a str, where present. -/
def GlobalsOk (level : Int) (g : Globals) : Prop :=
  level ≠ 0 → ∃ d, g = .dict d ∧
    (∀ v, d.lookup "__package__" = some v → v = .none ∨ ∃ s, v = .str s) ∧
    (∀ v, d.lookup "__name__" = some v → ∃ s, v = .str s)

theorem agree_warn {α : Type} [DecidableEq α] (c m1 m2 : String) (r : Res α) :
    Agree ⟨r.heap, (c, m1) :: r.warns, r.val⟩ ⟨r.heap, (c, m2) :: r.warns, r.val⟩ :=
  ⟨rfl, by simp, by simp⟩

theorem absName_agree (nm : String) (g : Globals) (level : Int) (h : Heap) (h0 : 0 ≤ level)
    (h1 : level ≤ intMax) (hg : GlobalsOk level g) :
    Agree (getAbsName nm g level h) (pyAbs nm g level h) := by
  by_cases hl : level = 0
  · subst hl
    by_cases hn : nm = ""
    · subst hn; simp [getAbsName, pyAbs]; exact Agree.refl _
    · have he : nm.isEmpty = false := String.isEmpty_eq_false_iff.mpr hn
      simp [getAbsName, pyAbs, hn, he]; exact Agree.refl _
  have hpos : 0 < level := by omega
  obtain ⟨d, rfl, hpk, hnm⟩ := hg hl
  have hga : getAbsName nm (.dict d) level = resolveNameC nm (.dict d) level := by
    funext h; simp [getAbsName, hpos]
  rw [hga]
  simp only [pyAbs, hl, if_false]
  have hS := pyAbsName_str nm
  -- __package__
  rcases hp : d.lookup "__package__" with _ | pv
  · -- no __package__
    rcases hs : d.lookup "__spec__" with _ | sv
    · -- fallback on __name__
      rcases hn : d.lookup "__name__" with _ | nv
      · simp [resolveNameC, resolvePackageC, calcPackage, dictGet, hp, hs, hn, bind_apply, warn_bind]
        exact ⟨rfl, rfl, by simp [valAgree, Exc.keyError]⟩
      · obtain ⟨s, rfl⟩ := hnm _ hn
        rcases hpa : d.lookup "__path__" with _ | pa
        · cases hr : rfindChar '.' s.toList with
          | none =>
            simp [resolveNameC, resolvePackageC, calcPackage, dictGet, hp, hs, hn, hpa, hr, bind_apply, rpartition0,
              hS _ level hpos h1, resolveTail_empty, noParent]
            exact Agree.refl _
          | some dot =>
            simp [resolveNameC, resolvePackageC, calcPackage, dictGet, hp, hs, hn, hpa, hr, bind_apply, rpartition0,
              hS _ level hpos h1]
            exact Agree.refl _
        · simp [resolveNameC, resolvePackageC, calcPackage, dictGet, hp, hs, hn, hpa, bind_apply,
            hS _ level hpos h1]
          exact Agree.refl _
    · by_cases hsn : sv = .none
      · subst hsn
        rcases hn : d.lookup "__name__" with _ | nv
        · simp [resolveNameC, resolvePackageC, calcPackage, dictGet, hp, hs, hn, bind_apply]
          exact ⟨rfl, rfl, by simp [valAgree, Exc.keyError]⟩
        · obtain ⟨s, rfl⟩ := hnm _ hn
          rcases hpa : d.lookup "__path__" with _ | pa
          · cases hr : rfindChar '.' s.toList with
            | none =>
              simp [resolveNameC, resolvePackageC, calcPackage, dictGet, hp, hs, hn, hpa, hr, bind_apply,
                rpartition0, hS _ level hpos h1, resolveTail_empty, noParent]
              exact Agree.refl _
            | some dot =>
              simp [resolveNameC, resolvePackageC, calcPackage, dictGet, hp, hs, hn, hpa, hr, bind_apply,
                rpartition0, hS _ level hpos h1]
              exact Agree.refl _
          · simp [resolveNameC, resolvePackageC, calcPackage, dictGet, hp, hs, hn, hpa, bind_apply,
              hS _ level hpos h1]
            exact Agree.refl _
      · -- __spec__.parent
        cases sv with
        | none => exact absurd rfl hsn
        | ns q =>
          cases q with
          | str s =>
            simp [resolveNameC, resolvePackageC, calcPackage, dictGet, hp, hs, bind_apply, getParent,
              hS _ level hpos h1]
            exact Agree.refl _
          | _ =>
            simp [resolveNameC, resolvePackageC, calcPackage, dictGet, hp, hs, bind_apply, getParent, pyAbsName,
              sanityCheck, hpos, show ¬ level < 0 by omega]
            exact ⟨rfl, rfl, by simp [valAgree, Exc.typeError]⟩
        | _ =>
          simp [resolveNameC, resolvePackageC, calcPackage, dictGet, hp, hs, bind_apply, getParent]
          exact ⟨rfl, rfl, by simp [valAgree, Exc.attrError]⟩
  · rcases hpk _ hp with rfl | ⟨p, rfl⟩
    · -- `__package__ = None` reads as missing in both
      rcases hs : d.lookup "__spec__" with _ | sv
      · rcases hn : d.lookup "__name__" with _ | nv
        · simp [resolveNameC, resolvePackageC, calcPackage, dictGet, hp, hs, hn, bind_apply]
          exact ⟨rfl, rfl, by simp [valAgree, Exc.keyError]⟩
        · obtain ⟨s, rfl⟩ := hnm _ hn
          rcases hpa : d.lookup "__path__" with _ | pa
          · cases hr : rfindChar '.' s.toList with
            | none =>
              simp [resolveNameC, resolvePackageC, calcPackage, dictGet, hp, hs, hn, hpa, hr, bind_apply,
                rpartition0, hS _ level hpos h1, resolveTail_empty, noParent]
              exact Agree.refl _
            | some dot =>
              simp [resolveNameC, resolvePackageC, calcPackage, dictGet, hp, hs, hn, hpa, hr, bind_apply,
                rpartition0, hS _ level hpos h1]
              exact Agree.refl _
          · simp [resolveNameC, resolvePackageC, calcPackage, dictGet, hp, hs, hn, hpa, bind_apply,
              hS _ level hpos h1]
            exact Agree.refl _
      · by_cases hsn : sv = .none
        · subst hsn
          rcases hn : d.lookup "__name__" with _ | nv
          · simp [resolveNameC, resolvePackageC, calcPackage, dictGet, hp, hs, hn, bind_apply]
            exact ⟨rfl, rfl, by simp [valAgree, Exc.keyError]⟩
          · obtain ⟨s, rfl⟩ := hnm _ hn
            rcases hpa : d.lookup "__path__" with _ | pa
            · cases hr : rfindChar '.' s.toList with
              | none =>
                simp [resolveNameC, resolvePackageC, calcPackage, dictGet, hp, hs, hn, hpa, hr, bind_apply,
                  rpartition0, hS _ level hpos h1, resolveTail_empty, noParent]
                exact Agree.refl _
              | some dot =>
                simp [resolveNameC, resolvePackageC, calcPackage, dictGet, hp, hs, hn, hpa, hr, bind_apply,
                  rpartition0, hS _ level hpos h1]
                exact Agree.refl _
            · simp [resolveNameC, resolvePackageC, calcPackage, dictGet, hp, hs, hn, hpa, bind_apply,
                hS _ level hpos h1]
              exact Agree.refl _
        · cases sv with
          | none => exact absurd rfl hsn
          | ns q =>
            cases q with
            | str s =>
              simp [resolveNameC, resolvePackageC, calcPackage, dictGet, hp, hs, bind_apply, getParent,
                hS _ level hpos h1]
              exact Agree.refl _
            | _ =>
              simp [resolveNameC, resolvePackageC, calcPackage, dictGet, hp, hs, bind_apply, getParent, pyAbsName,
                sanityCheck, hpos, show ¬ level < 0 by omega]
              exact ⟨rfl, rfl, by simp [valAgree, Exc.typeError]⟩
          | _ =>
            simp [resolveNameC, resolvePackageC, calcPackage, dictGet, hp, hs, bind_apply, getParent]
            exact ⟨rfl, rfl, by simp [valAgree, Exc.attrError]⟩
    · -- `__package__` a str
      rcases hs : d.lookup "__spec__" with _ | sv
      · simp [resolveNameC, resolvePackageC, calcPackage, dictGet, hp, hs, bind_apply, hS _ level hpos h1]
        exact Agree.refl _
      · by_cases hsn : sv = .none
        · subst hsn
          simp [resolveNameC, resolvePackageC, calcPackage, dictGet, hp, hs, bind_apply, hS _ level hpos h1]
          exact Agree.refl _
        · cases sv with
          | none => exact absurd rfl hsn
          | ns q =>
            by_cases heq : (Val.str p).pyEq q = true
            · simp [resolveNameC, resolvePackageC, calcPackage, dictGet, hp, hs, bind_apply, getParent, heq,
                hS _ level hpos h1]
              exact Agree.refl _
            · simp [resolveNameC, resolvePackageC, calcPackage, dictGet, hp, hs, bind_apply, getParent, heq,
                hS _ level hpos h1]
              exact agree_warn _ _ _ _
          | _ =>
            simp [resolveNameC, resolvePackageC, calcPackage, dictGet, hp, hs, bind_apply, getParent]
            exact ⟨rfl, rfl, by simp [valAgree, Exc.attrError]⟩

theorem bind_ok_inv {α β : Type} {x : M α} {f : α → M β} {h : Heap} {b : β}
    (hv : ((x >>= f) h).val = .ok b) : ∃ a h', (f a h').val = .ok b := by
  rw [bind_apply] at hv
  rcases hx : x h with ⟨h1, w1, v⟩
  rw [hx] at hv
  cases v with
  | error e => simp at hv
  | ok a => exact ⟨a, h1, hv⟩

theorem resolveTail_len {nm p : String} {level : Int} {h : Heap} {b : String}
    (hv : (resolveTail nm p level h).val = .ok b) : nm.length ≤ b.length := by
  simp only [resolveTail] at hv
  by_cases h0 : p.length = 0
  · simp [h0, bind_apply] at hv
  · simp only [h0, beq_iff_eq] at hv
    obtain ⟨d, h', hv⟩ := bind_ok_inv hv
    simp at hv
    subst hv
    split
    · next hn => subst hn; simp
    · simp [String.length_append]

theorem getAbsName_ok {nm : String} {g : Globals} {level : Int} {h : Heap} {a : String}
    (hv : (getAbsName nm g level h).val = .ok a) (h0 : 0 ≤ level) :
    (level = 0 → a = nm ∧ nm ≠ "") ∧ (level ≠ 0 → nm.length ≤ a.length) := by
  by_cases hl : level = 0
  · subst hl
    refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
    by_cases hn : nm = ""
    · subst hn; simp [getAbsName] at hv
    · have he : nm.isEmpty = false := String.isEmpty_eq_false_iff.mpr hn
      simp [getAbsName, he] at hv
      exact ⟨hv.symm, hn⟩
  · refine ⟨fun h => absurd h hl, fun _ => ?_⟩
    have hpos : level > 0 := by omega
    simp only [getAbsName, hpos, ite_true, resolveNameC] at hv
    obtain ⟨p, h2, hv⟩ := bind_ok_inv hv
    exact resolveTail_len hv

theorem builtin_eq (env : Env) (imp : ImportFn) (f : Nat) (nm : String) (g : Globals)
    (fl : Option (List Val)) (level : Int) (h0 : 0 ≤ level) (h1 : level ≤ intMax) :
    builtinImport env imp (f + 2) (.str nm) g fl level =
      (getAbsName nm g level >>= fun a => findAndLoad env imp retryFuel a >>= fun mod =>
        importCTail imp (fun s => importC env imp (f + 1) (.str s) .absent none 0) nm fl level a
          mod) := by
  have hr1 : ¬ level < intMin := by unfold intMin; omega
  have hr2 : ¬ level > intMax := by unfold intMax at h1 ⊢; omega
  simp only [builtinImport, hr1, hr2, decide_false, Bool.or_false, Bool.false_eq_true, ite_false]
  simp only [importC]
  simp [show ¬ level < 0 by omega, pure_bind, importCGetOrLoad_fun]

theorem gcdImport_pos (env : Env) (imp : ImportFn) (nm : String) (p : Val) (level : Int)
    (hpos : 0 < level) :
    gcdImport env imp (.str nm) p level =
      (pyAbsName nm p level >>= findAndLoad env imp retryFuel) := by
  simp only [gcdImport, pyAbsName]
  rw [bind_assoc']
  simp only [hpos, ite_true, gt_iff_lt]
  congr 1; funext _; cases p <;> rfl

theorem importPy_eq (env : Env) (imp : ImportFn) (nm : String) (g : Globals)
    (fl : Option (List Val)) (level : Int) (h0 : 0 ≤ level) :
    importPy env imp (.str nm) g fl level =
      (pyAbs nm g level >>= fun a => findAndLoad env imp retryFuel a >>= fun mod =>
        importPyTail env imp nm fl level mod) := by
  simp only [importPy, importPyModule]
  by_cases hl : level = 0
  · subst hl
    by_cases hn : nm = ""
    · subst hn
      simp [pyAbs, gcdImport, sanityCheck, raise_bind, pure_bind]
    · simp [pyAbs, gcdImport, sanityCheck, hn, pure_bind, bind_assoc']
  · have hpos : 0 < level := by omega
    simp only [hl, beq_iff_eq, if_false, pyAbs]
    simp only [gcdImport_pos env imp nm _ level hpos, bind_assoc']
    rfl

/-- `NoFromlist`, `TailBad` hold for the shared first step: C's absolute name and the module the
shared `_find_and_load` returned. -/
def TailDiffers (env : Env) (imp : ImportFn) (nm : String) (g : Globals)
    (fl : Option (List Val)) (level : Int) (h : Heap) : Prop :=
  ∃ absName h1 w mod h' w', getAbsName nm g level h = ⟨h1, w, .ok absName⟩ ∧
    findAndLoad env imp retryFuel absName h1 = ⟨h', w', .ok mod⟩ ∧
    TailBad level nm fl absName mod h'

/-- `builtins.__import__` (`Python/bltinmodule.c:282-288`, `PyImport_ImportModuleLevelObject`,
`Python/import.c:3761-4155`) and `importlib.__import__` (`Lib/importlib/_bootstrap.py:1131-1490`)
given the same `import_` callback, for a str name, `0 <= level <= INT_MAX` and globals both can
read (`GlobalsOk`): they leave the same `sys.modules` and module state, emit warnings of the same
categories, and return the same module or raise exceptions of the same class and `name`; except
in the case `TailDiffers`, with no fromlist, where C returns the module `_find_and_load` gave
(level 0 without a dot) or slices the absolute name (relative) while importlib looks the name up
in `sys.modules` again or slices the module's `__name__`. `2 <= fuel` lets C's recursive call for
the first component run. -/
def ImportTwinsAgreeExceptTail : Prop :=
  ∀ (env : Env) (imp : ImportFn) (fuel : Nat) (nm : String) (g : Globals)
    (fl : Option (List Val)) (level : Int) (h : Heap),
    2 ≤ fuel → 0 ≤ level → level ≤ intMax → GlobalsOk level g →
    Agree (builtinImport env imp fuel (.str nm) g fl level h)
      (importPy env imp (.str nm) g fl level h) ∨
    TailDiffers env imp nm g fl level h

theorem importTwinsAgreeExceptTail_proven : ImportTwinsAgreeExceptTail := by
  intro env imp fuel nm g fl level h hf h0 h1 hg
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 2 := ⟨fuel - 2, by omega⟩
  rw [builtin_eq env imp f nm g fl level h0 h1, importPy_eq env imp nm g fl level h0]
  have hA := absName_agree nm g level h h0 h1 hg
  rw [bind_apply, bind_apply]
  rcases e1 : getAbsName nm g level h with ⟨h1', w1, v1⟩
  rcases e2 : pyAbs nm g level h with ⟨h2', w2, v2⟩
  rw [e1, e2] at hA
  obtain ⟨hh, hw, hv⟩ := hA
  simp only at hh hw hv
  subst hh
  cases v1 with
  | error e1' =>
    cases v2 with
    | ok _ => simp [valAgree] at hv
    | error e2' =>
      left
      exact ⟨rfl, by simpa using hw, by simpa [valAgree] using hv⟩
  | ok a =>
    cases v2 with
    | error _ => simp [valAgree] at hv
    | ok a' =>
      simp [valAgree] at hv
      subst hv
      have habs := getAbsName_ok (by rw [e1]) h0
      simp only
      rw [bind_apply, bind_apply]
      rcases e3 : findAndLoad env imp retryFuel a h1' with ⟨h3, w3, v3⟩
      cases v3 with
      | error e =>
        left
        exact ⟨rfl, by simp [hw], by simp [valAgree]⟩
      | ok mod =>
        by_cases hb : TailBad level nm fl a mod h3
        · right
          exact ⟨a, h1', w1, mod, h3, w3, e1, e3, hb⟩
        · left
          obtain ⟨t1, t2, t3⟩ :=
            tail_agree env imp f nm fl level a mod h3 h0 habs.1 habs.2 hb
          exact ⟨t1, by simp [hw, t2], t3⟩

end PyLean.ImportSys

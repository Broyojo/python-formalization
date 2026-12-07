import PyLean.ImportSys.Algebra
import PyLean.ImportSys.Cache
import PyLean.ImportSys.Resolve

/-!
`builtins.__import__` (C, `Python/import.c`) against `importlib.__import__`
(`Lib/importlib/_bootstrap.py`), given the same `import_` callback.
-/

namespace PyLean.ImportSys

theorem importCGetOrLoad_fun (env : Env) (imp : ImportFn) :
    importCGetOrLoad env imp = findAndLoad env imp retryFuel :=
  funext fun a => funext fun h => importCGetOrLoad_eq env imp a h

/-- The recursive call of C for the first component of a dotted name and importlib's
`_gcd_import` of it are the same computation. -/
theorem importC_front (env : Env) (imp : ImportFn) (f : Nat) (s : String) (h : Heap)
    (hs : findChar '.' s.toList = none) :
    importC env imp (f + 1) (.str s) .absent none 0 h = gcdImport env imp (.str s) .none 0 h := by
  by_cases hs0 : s = ""
  · subst hs0
    simp [importC, getAbsName, gcdImport, sanityCheck, bind_apply]
  · have he : s.isEmpty = false := String.isEmpty_eq_false_iff.mpr hs0
    have hC : importC env imp (f + 1) (.str s) .absent none 0 = findAndLoad env imp retryFuel s := by
      simp only [importC]
      simp [getAbsName, he, importCGetOrLoad_fun, importCTail, hs, bind_pure', pure_bind]
    have hP : gcdImport env imp (.str s) .none 0 = findAndLoad env imp retryFuel s := by
      simp only [gcdImport, sanityCheck]
      simp [hs0, pure_bind]
    rw [hC, hP]

def NoFromlist (fl : Option (List Val)) : Prop := fl = none ∨ fl = some []

/-- Where the two tails look at different things: no fromlist, and either a level-0 name without a
dot (C returns the module `_find_and_load` gave, importlib looks the name up again) or a relative
non-empty name (C slices the absolute name, importlib the module's `__name__`); the module is not
one that makes the two lookups coincide. -/
def TailBad (level : Int) (nm : String) (fl : Option (List Val)) (absName : String)
    (mod : Option Nat) (h : Heap) : Prop :=
  NoFromlist fl ∧ ((level = 0 ∧ findChar '.' nm.toList = none) ∨ (level ≠ 0 ∧ nm ≠ "")) ∧
  ¬ ∃ m, mod = some m ∧ (level ≠ 0 → (h.mod m).name = .str absName) ∧
    (findChar '.' nm.toList = none → h.get? absName = some (some m))

theorem findChar_take {c : Char} : ∀ {l : List Char} {i : Nat}, findChar c l = some i →
    findChar c (l.take i) = none
  | [], _, h => by simp [findChar] at h
  | x :: xs, i, h => by
    simp only [findChar] at h
    by_cases hx : x = c
    · simp [hx] at h; subst h; simp [findChar]
    · simp [hx] at h
      obtain ⟨j, hj, rfl⟩ := h
      simp [findChar, hx, findChar_take hj]

theorem findChar_lt {c : Char} : ∀ {l : List Char} {i : Nat}, findChar c l = some i → i < l.length
  | [], _, h => by simp [findChar] at h
  | x :: xs, i, h => by
    simp only [findChar] at h
    by_cases hx : x = c
    · simp [hx] at h; subst h; simp
    · simp [hx] at h
      obtain ⟨j, hj, rfl⟩ := h
      have := findChar_lt hj; simp; omega

theorem partition0_of_none {s : String} (h : findChar '.' s.toList = none) : partition0 s = s := by
  simp [partition0, h]

theorem partition0_of_some {s : String} {i : Nat} (h : findChar '.' s.toList = some i) :
    partition0 s = String.ofList (s.toList.take i) := by
  simp [partition0, h]

theorem sliceTo_full (s : String) : sliceTo s (s.length : Int) = s := by
  have hk' : ¬ ((s.length : Int) < 0) := by omega
  simp [sliceTo, hk']
  rw [← String.length_toList, List.take_length, String.ofList_toList]

theorem sliceTo_eq (s : String) (k : Nat) (hk : k ≤ s.length) :
    sliceTo s (k : Int) = String.ofList (s.toList.take k) := by
  have hk' : ¬ ((k : Int) < 0) := by omega
  simp [sliceTo, hk', Nat.min_eq_left hk]

theorem importCTail_nofrom (imp : ImportFn) (front : String → M (Option Nat)) (nm : String)
    (fl : Option (List Val)) (level : Int) (a : String) (mod : Option Nat) (hf : NoFromlist fl) :
    importCTail imp front nm fl level a mod = importCTail imp front nm none level a mod := by
  rcases hf with rfl | rfl <;> rfl

theorem importPyTail_nofrom (env : Env) (imp : ImportFn) (nm : String) (fl : Option (List Val))
    (level : Int) (mod : Option Nat) (hf : NoFromlist fl) :
    importPyTail env imp nm fl level mod = importPyTail env imp nm none level mod := by
  rcases hf with rfl | rfl <;> rfl

/-- The two tails agree whenever `TailBad` fails. `absName` is what both computed: the name
itself at level 0 (not empty), at least as long as the name otherwise. -/
theorem tail_agree (env : Env) (imp : ImportFn) (f : Nat) (nm : String) (fl : Option (List Val))
    (level : Int) (absName : String) (mod : Option Nat) (h : Heap) (h0 : 0 ≤ level)
    (habs0 : level = 0 → absName = nm ∧ nm ≠ "")
    (habs1 : level ≠ 0 → nm.length ≤ absName.length)
    (hgood : ¬ TailBad level nm fl absName mod h) :
    Agree (importCTail imp (fun s => importC env imp (f + 1) (.str s) .absent none 0) nm fl level
        absName mod h)
      (importPyTail env imp nm fl level mod h) := by
  by_cases hnf : NoFromlist fl
  · rw [importCTail_nofrom _ _ _ _ _ _ _ hnf, importPyTail_nofrom _ _ _ _ _ _ hnf]
    by_cases hl : level = 0
    · subst hl
      obtain ⟨rfl, hne⟩ := habs0 rfl
      cases hd : findChar '.' absName.toList with
      | some dot =>
        have hfront := findChar_take hd
        have := importC_front env imp f (String.ofList (absName.toList.take dot)) h
          (by simpa [String.toList_ofList] using hfront)
        simp [importCTail, importPyTail, hd, partition0_of_some hd, this]
        exact Agree.refl _
      | none =>
        have hm : ∃ m, mod = some m ∧ h.get? absName = some (some m) := by
          refine Classical.byContradiction fun hc => ?_
          exact hgood ⟨hnf, Or.inl ⟨rfl, hd⟩, fun ⟨m, h1, _, h3⟩ => hc ⟨m, h1, h3 hd⟩⟩
        obtain ⟨m, rfl, hget⟩ := hm
        have he : absName.isEmpty = false := String.isEmpty_eq_false_iff.mpr hne
        have hfl := findAndLoad_hit env imp 1 absName h m hget
        simp [importCTail, importPyTail, hd, partition0_of_none hd, gcdImport, sanityCheck,
          bind_apply, hne, he, retryFuel, hfl]
        exact Agree.refl _
    · by_cases hn : nm = ""
      · subst hn
        simp [importCTail, importPyTail, hl]
        exact Agree.refl _
      · have hm : ∃ m, mod = some m ∧ (h.mod m).name = .str absName ∧
            (findChar '.' nm.toList = none → h.get? absName = some (some m)) := by
          refine Classical.byContradiction fun hc => ?_
          exact hgood ⟨hnf, Or.inr ⟨hl, hn⟩, fun ⟨m, h1, h2, h3⟩ => hc ⟨m, h1, h2 hl, h3⟩⟩
        obtain ⟨m, rfl, hname, hget⟩ := hm
        have hlenpos : nm.length > 0 :=
          Nat.pos_of_ne_zero (fun h0 => hn (String.length_eq_zero_iff.mp h0))
        have hal := habs1 hl
        cases hd : findChar '.' nm.toList with
        | none =>
          have hg := hget hd
          simp [importCTail, importPyTail, hd, hl, hn, hlenpos, partition0_of_none hd, modNameAttr,
            bind_apply, hname, sysModulesItem, sliceTo_full, hg]
          exact Agree.refl _
        | some dot =>
          have hdl := findChar_lt hd
          rw [String.length_toList] at hdl
          have hcut : nm.length - (partition0 nm).length = nm.length - dot := by
            rw [partition0_of_some hd]
            have := String.length_toList (s := nm)
            simp [String.length_ofList]; omega
          have hk : ((absName.length : Int) - ((nm.length - dot : Nat) : Int)) =
              ((absName.length - (nm.length - dot) : Nat) : Int) := by omega
          simp [importCTail, importPyTail, hd, hl, hn, hlenpos, hcut, bind_apply, modNameAttr,
            hname, sysModulesItem, importGetModule, hk, sliceTo_eq absName _ (Nat.sub_le _ _)]
          cases hk2 : h.get? (String.ofList (List.take (absName.length - (nm.length - dot))
              absName.toList)) <;> simp [hk2, Agree, valAgree, Exc.keyError]
  · -- a non-empty fromlist: both hand over to `_handle_fromlist` on a package
    obtain ⟨x, xs, rfl⟩ : ∃ x xs, fl = some (x :: xs) := by
      rcases fl with _ | ⟨⟩ | ⟨x, xs⟩
      · exact absurd (Or.inl rfl) hnf
      · exact absurd (Or.inr rfl) hnf
      · exact ⟨x, xs, rfl⟩
    cases mod with
    | none => simp [importCTail, importPyTail, bind_apply]; exact Agree.refl _
    | some m =>
      simp only [importCTail, importPyTail]
      simp only [getH_bind]
      by_cases hp : (h.mod m).path = true
      · simp [hp]; exact Agree.refl _
      · simp [hp]; exact Agree.refl _

end PyLean.ImportSys

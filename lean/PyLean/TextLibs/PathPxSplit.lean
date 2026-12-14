import PyLean.TextLibs.PathPxModel
import PyLean.TextLibs.PathProps
import PyLean.TextLibs.PathNtSplit

/-! `posixpath._get_sep`, `normcase`, `isabs`, `splitdrive`, `basename` and `dirname`, whole bodies. -/

namespace PyLean.TextLibs.Path

open PyLean

set_option linter.unusedSimpArgs false

/-! ### `_get_sep` -/

/-- `_get_sep(path)` is `b'/'` exactly when `path` is a `bytes`, and `'/'` for any other object: a
`str`, an `os.PathLike` (its `__fspath__` is not called, whatever it would return) or anything
else. -/
def PxGetSepSpec : Prop :=
  ∀ a : PathArg, getSepP a = ⟨a.isBytes, [47]⟩

theorem pxGetSepSpec_proven : PxGetSepSpec := by
  intro a
  cases a with
  | val v =>
    obtain ⟨isb, s⟩ := v
    cases isb <;> simp [getSepP, PathArg.isBytes]
  | fsp c r bad => simp [getSepP, PathArg.isBytes]
  | other c => simp [getSepP, PathArg.isBytes]

/-! ### `normcase` -/

/-- `posixpath.normcase(s)` is `os.fspath(s)`: a `str` or `bytes` unchanged; what `__fspath__`
returns when that is a `str` or `bytes`; its exception; a `TypeError` naming both classes when it
returns anything else; a `TypeError` for an object without `__fspath__`. -/
def PxNormcaseSpec : Prop :=
  (∀ v : PV, normcaseP (.val v) = .ok v) ∧
  (∀ c bad v, normcaseP (.fsp c (.ok (some v)) bad) = .ok v) ∧
  (∀ c bad e, normcaseP (.fsp c (.error e) bad) = .error e) ∧
  (∀ c bad, normcaseP (.fsp c (.ok none) bad) =
    .error (.typeError s!"expected {c}.__fspath__() to return str or bytes, not {bad}")) ∧
  (∀ c, normcaseP (.other c) = .error (.typeError s!"expected str, bytes or os.PathLike object, not {c}"))

theorem pxNormcaseSpec_proven : PxNormcaseSpec :=
  ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

/-! ### `isabs` -/

/-- `posixpath.isabs(s)`: the error of `os.fspath`, else whether the `str` or `bytes` it returns
starts with `/`. -/
def PxIsabsSpec : Prop :=
  ∀ a : PathArg,
    (∀ e, fspath a = .error e → isabsP a = .error e) ∧
    (∀ v, fspath a = .ok v → isabsP a = .ok (decide (v.s.head? = some 47)))

theorem startsWith_slash (s : List Nat) : startsWithL s [47] = decide (s.head? = some 47) := by
  cases s with
  | nil => rfl
  | cons x t => by_cases h : x = 47 <;> simp [startsWithL, h]

theorem getSep_val (v : PV) : getSepP (.val v) = ⟨v.isb, [47]⟩ := by
  obtain ⟨isb, s⟩ := v
  cases isb <;> rfl

theorem pxIsabsSpec_proven : PxIsabsSpec := by
  intro a
  refine ⟨fun e h => by simp [isabsP, h, bind, Except.bind], fun v h => ?_⟩
  simp only [isabsP, h, bind, Except.bind, getSep_val, startsWith_slash, pure, Except.pure]

/-! ### `splitdrive` -/

/-- `posixpath.splitdrive(p)`: the error of `os.fspath`, else an empty drive of the path's kind and
the path itself. -/
def PxSplitdriveSpec : Prop :=
  ∀ a : PathArg,
    (∀ e, fspath a = .error e → splitdriveP a = .error e) ∧
    (∀ v, fspath a = .ok v → splitdriveP a = .ok (⟨v.isb, []⟩, v))

theorem pxSplitdriveSpec_proven : PxSplitdriveSpec := by
  intro a
  refine ⟨fun e h => by simp [splitdriveP, h, bind, Except.bind], fun v h => ?_⟩
  simp [splitdriveP, h, bind, Except.bind, pure, Except.pure]

/-! ### `basename` and `dirname` -/

/-- `T` is what follows the last `/` of `s`: `s` is `h ++ T` with no `/` in `T` and `h` empty or
ending in `/` (so `T` is all of `s` when it has no `/`). -/
def PxTailShape (s T : List Nat) : Prop :=
  ∃ h, s = h ++ T ∧ 47 ∉ T ∧ (h = [] ∨ h.getLast? = some 47)

/-- `H` is the head of `s`: with `s = h ++ T` as in `PxTailShape`, `h` itself when it is all `/`
(or empty), otherwise `h` without its trailing `/`s. -/
def PxHeadShape (s H : List Nat) : Prop :=
  ∃ h T, s = h ++ T ∧ 47 ∉ T ∧ (h = [] ∨ h.getLast? = some 47) ∧
    ((∀ c ∈ h, c = 47) ∧ H = h ∨
     ∃ w, h = H ++ w ∧ (∀ c ∈ w, c = 47) ∧ H ≠ [] ∧ H.getLast? ≠ some 47)

theorem rfind_cut (s : List Nat) :
    let d := (rfind 47 s + 1).toNat
    s = s.take d ++ s.drop d ∧ 47 ∉ s.drop d ∧ (s.take d = [] ∨ (s.take d).getLast? = some 47) := by
  intro d
  have hge := rfind_ge 47 s
  have hlt := rfind_lt 47 s
  refine ⟨(List.take_append_drop _ _).symm, not_mem_drop 47 s d (by omega), ?_⟩
  by_cases h0 : rfind 47 s = -1
  · left
    have : d = 0 := by simp only [d, h0]; rfl
    simp [this]
  · right
    have hpos : 0 ≤ rfind 47 s := by omega
    have hg := rfind_get 47 s hpos
    have hd : d = (rfind 47 s).toNat + 1 := by simp only [d]; omega
    have hl : (rfind 47 s).toNat < s.length := by omega
    rw [List.getLast?_eq_getElem?, hd]
    simp only [List.length_take]
    rw [List.getElem?_take]
    have e : min ((rfind 47 s).toNat + 1) s.length - 1 = (rfind 47 s).toNat := by omega
    rw [e, if_pos (by omega), List.getElem?_eq_getElem hl]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some] at hg
    rw [hg]

/-- `posixpath.basename(p)`: the error of `os.fspath`, else what follows the last `/` of the `str` or
`bytes` it returns, of the same kind. -/
def PxBasenameSpec : Prop :=
  ∀ a : PathArg,
    (∀ e, fspath a = .error e → basenameP a = .error e) ∧
    (∀ v, fspath a = .ok v → ∃ T, basenameP a = .ok ⟨v.isb, T⟩ ∧ PxTailShape v.s T)

theorem pxBasenameSpec_proven : PxBasenameSpec := by
  intro a
  refine ⟨fun e h => by simp [basenameP, h, bind, Except.bind], fun v h => ?_⟩
  obtain ⟨h1, h2, h3⟩ := rfind_cut v.s
  refine ⟨_, ?_, _, h1, h2, h3⟩
  simp [basenameP, h, bind, Except.bind, getSep_val, pure, Except.pure]

theorem all47_iff (l : List Nat) : (∀ c ∈ l, c = 47) ↔ l = List.replicate l.length 47 := by
  rw [List.eq_replicate_iff]
  simp

/-- `posixpath.dirname(p)`: the error of `os.fspath`, else the head of the `str` or `bytes` it returns
(`PxHeadShape`), of the same kind. -/
def PxDirnameSpec : Prop :=
  ∀ a : PathArg,
    (∀ e, fspath a = .error e → dirnameP a = .error e) ∧
    (∀ v, fspath a = .ok v → ∃ H, dirnameP a = .ok ⟨v.isb, H⟩ ∧ PxHeadShape v.s H)

theorem pxDirnameSpec_proven : PxDirnameSpec := by
  intro a
  refine ⟨fun e h => by simp [dirnameP, h, bind, Except.bind], fun v h => ?_⟩
  obtain ⟨h1, h2, h3⟩ := rfind_cut v.s
  generalize hhd : v.s.take (rfind 47 v.s + 1).toNat = hd at h1 h3
  refine ⟨if (!hd.isEmpty && hd != List.replicate hd.length 47) = true then rstrip isSepP hd else hd,
    ?_, hd, _, h1, h2, h3, ?_⟩
  · simp only [dirnameP, h, bind, Except.bind, getSep_val, pure, Except.pure, List.headD_cons, hhd]
  · by_cases hall : hd = List.replicate hd.length 47
    · left
      refine ⟨(all47_iff hd).2 hall, ?_⟩
      rw [if_neg]
      intro hc
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
      exact hc.2 hall
    · right
      have hne : hd ≠ [] := by intro e; subst e; simp at hall
      have hc : (!hd.isEmpty && hd != List.replicate hd.length 47) = true := by
        cases hd with
        | nil => exact absurd rfl hne
        | cons x t => simpa using hall
      rw [if_pos hc]
      obtain ⟨w, hw1, hw2, hw3⟩ := rstrip_shape isSepP hd
      refine ⟨w, hw1, fun c hc => by simpa [isSepP] using hw2 c hc, ?_, ?_⟩
      · intro e
        rw [e, List.nil_append] at hw1
        apply hall
        rw [← all47_iff, hw1]
        exact fun c hc => by simpa [isSepP] using hw2 c hc
      · rcases hw3 with e | ⟨c, h1c, h2c⟩
        · intro _
          rw [e, List.nil_append] at hw1
          apply hall
          rw [← all47_iff, hw1]
          exact fun c hc => by simpa [isSepP] using hw2 c hc
        · rw [h1c]
          intro e
          simp only [Option.some.injEq] at e
          subst e
          simp [isSepP] at h2c

end PyLean.TextLibs.Path

import PyLean.TextLibs.PathPxSplit

/-!
`posixpath.split` and `posixpath.splitext` (`Lib/posixpath.py:101-126`, 3.15.2), exactly: the error of `os.fspath`, or the two
parts of the `str` or `bytes` it gives, of the same kind. `split_unique` and `splitext_unique` say that the two mirrors of
`PathModel.lean` are the only functions that satisfy the statements, and the end of the file refutes wrong ones.
-/

namespace PyLean.TextLibs.Path

open PyLean

/-- `posixpath.split(p)`: the error of `os.fspath`, else the head (`PxHeadShape`) and the tail (`PxTailShape`) of the `str` or
`bytes` it returns, both of its kind. -/
def PxSplitSpec (F : PathArg → Py (PV × PV)) : Prop :=
  ∀ a : PathArg,
    (∀ e, fspath a = .error e → F a = .error e) ∧
    (∀ v, fspath a = .ok v → ∃ H T, F a = .ok (⟨v.isb, H⟩, ⟨v.isb, T⟩) ∧ PxHeadShape v.s H ∧ PxTailShape v.s T)

/-- `R` and `E` are the root and the extension of `s`: together they are `s`, and with `T` the last component, what follows the last
`/`, the extension is the part of `T` from its last dot if something other than a dot comes before that in `T`, and empty if there is
no such dot. -/
def PxExtShape (s R E : List Nat) : Prop :=
  R ++ E = s ∧ ∃ T, PxTailShape s T ∧
    ((∃ X e, T = X ++ 46 :: e ∧ 46 ∉ e ∧ (∃ c ∈ X, c ≠ 46) ∧ E = 46 :: e) ∨
     (E = [] ∧ ∀ X e, T = X ++ 46 :: e → 46 ∉ e → ∀ c ∈ X, c = 46))

/-- `posixpath.splitext(p)`: the error of `os.fspath`, else the root and the extension (`PxExtShape`) of the `str` or `bytes` it
returns, both of its kind. -/
def PxSplitextSpec (F : PathArg → Py (PV × PV)) : Prop :=
  ∀ a : PathArg,
    (∀ e, fspath a = .error e → F a = .error e) ∧
    (∀ v, fspath a = .ok v → ∃ R E, F a = .ok (⟨v.isb, R⟩, ⟨v.isb, E⟩) ∧ PxExtShape v.s R E)

def PxSplitAny : Prop := PxSplitSpec splitP
def PxSplitextAny : Prop := PxSplitextSpec splitextP

/-! ### `split` -/

theorem splitP_pair (a : PathArg) (v : PV) (h : fspath a = .ok v) (H T : PV) (h1 : dirnameP a = .ok H) (h2 : basenameP a = .ok T) :
    splitP a = .ok (H, T) := by
  simp only [dirnameP, basenameP, h, bind, Except.bind, getSep_val, pure, Except.pure, List.headD_cons, Except.ok.injEq] at h1 h2
  subst h1 h2
  simp [splitP, h, bind, Except.bind, pure, Except.pure]

theorem pxSplitAny_proven : PxSplitAny := by
  intro a
  refine ⟨fun e h => by simp [splitP, h, bind, Except.bind], fun v h => ?_⟩
  obtain ⟨H, h1, h2⟩ := (pxDirnameSpec_proven a).2 v h
  obtain ⟨T, h3, h4⟩ := (pxBasenameSpec_proven a).2 v h
  exact ⟨H, T, splitP_pair a v h _ _ h1 h3, h2, h4⟩

theorem getLast_app (l : List Nat) {m : List Nat} (h : m ≠ []) : (l ++ m).getLast? = m.getLast? := by
  rw [List.getLast?_append, List.getLast?_eq_some_getLast h]
  rfl

/-- A list is cut in one way before a last part without `c`, the first part being empty or ending in `c`. -/
theorem cut_unique (c : Nat) : ∀ (h1 h2 t1 t2 : List Nat), h1 ++ t1 = h2 ++ t2 → c ∉ t1 → c ∉ t2 →
    (h1 = [] ∨ h1.getLast? = some c) → (h2 = [] ∨ h2.getLast? = some c) → h1 = h2 ∧ t1 = t2 := by
  have key : ∀ (h1 h2 t1 t2 : List Nat), h1 ++ t1 = h2 ++ t2 → c ∉ t1 → (h2 = [] ∨ h2.getLast? = some c) →
      h2.length ≤ h1.length := by
    intro h1 h2 t1 t2 e n1 l2
    rcases l2 with rfl | l2
    · simp
    · apply Nat.le_of_not_lt
      intro hlt
      obtain ⟨m, hm⟩ : ∃ m, h2 = h1 ++ m := by
        have : h1 <+: h2 := List.prefix_of_prefix_length_le ⟨t1, rfl⟩ ⟨t2, e.symm⟩ (by omega)
        obtain ⟨m, hm⟩ := this
        exact ⟨m, hm.symm⟩
      subst hm
      have hne : m ≠ [] := by rintro rfl; simp at hlt
      rw [List.append_assoc, List.append_cancel_left_eq] at e
      rw [getLast_app _ hne] at l2
      exact n1 (e ▸ List.mem_append_left _ (List.mem_of_getLast? l2))
  intro h1 h2 t1 t2 e n1 n2 l1 l2
  have a := key h1 h2 t1 t2 e n1 l2
  have b := key h2 h1 t2 t1 e.symm n2 l1
  exact List.append_inj e (by omega)

theorem tail_unique {s T T' : List Nat} (h : PxTailShape s T) (h' : PxTailShape s T') : T = T' := by
  obtain ⟨p, rfl, n, l⟩ := h
  obtain ⟨p', e, n', l'⟩ := h'
  exact (cut_unique 47 p p' T T' e n n' l l').2

/-- `H` is a list without its trailing `/`s in one way. -/
theorem strip_unique : ∀ (h H H' w w' : List Nat), h = H ++ w → h = H' ++ w' → (∀ c ∈ w, c = 47) → (∀ c ∈ w', c = 47) →
    H.getLast? ≠ some 47 → H'.getLast? ≠ some 47 → H.length ≤ H'.length := by
  intro h H H' w w' e e' aw aw' l l'
  apply Nat.le_of_not_lt
  intro hlt
  have : H' <+: H := List.prefix_of_prefix_length_le ⟨w', e'.symm⟩ ⟨w, e.symm⟩ (by omega)
  obtain ⟨m, hm⟩ := this
  subst hm
  have hne : m ≠ [] := by rintro rfl; simp at hlt
  have e2 : m ++ w = w' := by
    have := e.symm.trans e'
    rwa [List.append_assoc, List.append_cancel_left_eq] at this
  apply l
  rw [getLast_app _ hne, List.getLast?_eq_some_getLast hne]
  exact congrArg some (aw' _ (e2 ▸ List.mem_append_left _ (List.getLast_mem hne)))

theorem head_unique {s H H' : List Nat} (h : PxHeadShape s H) (h' : PxHeadShape s H') : H = H' := by
  obtain ⟨p, T, rfl, n, l, c⟩ := h
  obtain ⟨p', T', e, n', l', c'⟩ := h'
  obtain ⟨rfl, rfl⟩ := cut_unique 47 p p' T T' e n n' l l'
  rcases c with ⟨a, rfl⟩ | ⟨w, e1, aw, ne, hl⟩
  · rcases c' with ⟨_, rfl⟩ | ⟨w', e2, _, ne', hl'⟩
    · rfl
    · exfalso
      obtain ⟨x, hx⟩ := List.getLast?_isSome.2 ne' |> Option.isSome_iff_exists.1
      have : x = 47 := a x (e2 ▸ List.mem_append_left _ (List.mem_of_getLast? hx))
      exact hl' (this ▸ hx)
  · rcases c' with ⟨a, rfl⟩ | ⟨w', e2, aw', ne', hl'⟩
    · exfalso
      obtain ⟨x, hx⟩ := List.getLast?_isSome.2 ne |> Option.isSome_iff_exists.1
      have : x = 47 := a x (e1 ▸ List.mem_append_left _ (List.mem_of_getLast? hx))
      exact hl (this ▸ hx)
    · have q1 := strip_unique p H H' w w' e1 e2 aw aw' hl hl'
      have q2 := strip_unique p H' H w' w e2 e1 aw' aw hl' hl
      exact (List.append_inj (e1.symm.trans e2) (by omega)).1

theorem split_unique {F : PathArg → Py (PV × PV)} (hF : PxSplitSpec F) (a : PathArg) : F a = splitP a := by
  cases h : fspath a with
  | error e => exact ((hF a).1 e h).trans ((pxSplitAny_proven a).1 e h).symm
  | ok v =>
    obtain ⟨H, T, h1, h2, h3⟩ := (hF a).2 v h
    obtain ⟨H', T', h1', h2', h3'⟩ := (pxSplitAny_proven a).2 v h
    rw [h1, h1', head_unique h2 h2', tail_unique h3 h3']

/-! ### `splitext` -/

/-- The scan for something other than a dot, `Lib/genericpath.py:182-186`. -/
theorem extGo_iff (p : List Nat) (dot : Int) : ∀ (fuel i : Nat), dot ≤ fuel + i →
    (splitextL.go p dot fuel i = true ↔ ∃ j, i ≤ j ∧ (j : Int) < dot ∧ p.getD j 0 ≠ 46)
  | 0, i, h => by
    simp only [splitextL.go]
    constructor
    · intro h; cases h
    · rintro ⟨j, h1, h2, _⟩; omega
  | fuel + 1, i, h => by
    unfold splitextL.go
    by_cases h1 : (i : Int) < dot
    · rw [if_pos h1]
      by_cases h2 : p.getD i 0 = 46
      · have : (p.getD i 0 != 46) = false := by rw [h2]; rfl
        rw [this, if_neg (by simp), extGo_iff p dot fuel (i + 1) (by omega)]
        constructor
        · rintro ⟨j, a, b, c⟩; exact ⟨j, by omega, b, c⟩
        · rintro ⟨j, a, b, c⟩
          refine ⟨j, ?_, b, c⟩
          rcases Nat.eq_or_lt_of_le a with rfl | a
          · exact absurd h2 c
          · exact a
      · have : (p.getD i 0 != 46) = true := by simpa using h2
        rw [this, if_pos rfl]
        exact ⟨fun _ => ⟨i, Nat.le_refl _, h1, h2⟩, fun _ => rfl⟩
    · rw [if_neg h1]
      constructor
      · intro h; cases h
      · rintro ⟨j, a, b, _⟩; omega

/-- A list is cut in one way at its last dot. -/
theorem dot_unique {X X' e e' : List Nat} (h : X ++ 46 :: e = X' ++ 46 :: e') (n : 46 ∉ e) (n' : 46 ∉ e') : X = X' ∧ e = e' := by
  have h : (X ++ [46]) ++ e = (X' ++ [46]) ++ e' := by simpa using h
  obtain ⟨a, b⟩ := cut_unique 46 _ _ _ _ h n n' (.inr (by simp)) (.inr (by simp))
  exact ⟨List.append_cancel_right a, b⟩

theorem ext_shape (s : List Nat) : PxExtShape s (splitextL s 47 none).1 (splitextL s 47 none).2 := by
  obtain ⟨h1, h2, h3⟩ := rfind_cut s
  have hT : PxTailShape s (s.drop (rfind 47 s + 1).toNat) := ⟨_, h1, h2, h3⟩
  have hge := rfind_ge 47 s
  have hlt := rfind_lt 46 s
  generalize hd : (rfind 47 s + 1).toNat = d at hT
  have hd' : (sepIdx s 47 none + 1).toNat = d := hd
  unfold splitextL
  simp only []
  by_cases hdot : rfind 46 s > rfind 47 s
  · rw [if_pos (show rfind 46 s > sepIdx s 47 none from hdot)]
    have h0 : 0 ≤ rfind 46 s := by omega
    have hg := rfind_get 46 s h0
    obtain ⟨n, hn⟩ : ∃ n : Nat, rfind 46 s = n := ⟨(rfind 46 s).toNat, by omega⟩
    have hnl : n < s.length := by omega
    have hsn : s[n] = 46 := by
      rw [hn] at hg
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hnl] using hg
    have hdn : d ≤ n := by omega
    have hcut : s.drop n = 46 :: s.drop (n + 1) := by rw [List.drop_eq_getElem_cons hnl, hsn]
    have hTcut : s.drop d = (s.drop d).take (n - d) ++ 46 :: s.drop (n + 1) := by
      rw [← hcut]
      have : s.drop n = (s.drop d).drop (n - d) := by rw [List.drop_drop]; congr 1; omega
      rw [this, List.take_append_drop]
    have hne : 46 ∉ s.drop (n + 1) := not_mem_drop 46 s (n + 1) (by omega)
    have hiff := extGo_iff s (rfind 46 s) s.length d (by omega)
    have hX : (∃ c ∈ (s.drop d).take (n - d), c ≠ 46) ↔ ∃ j, d ≤ j ∧ (j : Int) < rfind 46 s ∧ s.getD j 0 ≠ 46 := by
      constructor
      · rintro ⟨c, hc, hc2⟩
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
        simp only [List.length_take, List.length_drop] at hi
        refine ⟨d + i, by omega, by omega, ?_⟩
        simp only [List.getElem_take, List.getElem_drop] at hc2
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
        exact hc2
      · rintro ⟨j, a, b, c⟩
        have hj : j < s.length := by omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] at c
        refine ⟨s[j], ?_, c⟩
        refine List.mem_of_getElem (i := j - d) (h := by simp only [List.length_take, List.length_drop]; omega) ?_
        simp only [List.getElem_take, List.getElem_drop]
        congr 1; omega
    rw [hd']
    cases hgo : splitextL.go s (rfind 46 s) s.length d with
    | true =>
      rw [if_pos rfl]
      refine ⟨List.take_append_drop _ _, _, hT, .inl ⟨_, _, hTcut, hne, hX.2 (hiff.1 hgo), ?_⟩⟩
      simp only [hn, Int.toNat_natCast]
      exact hcut
    | false =>
      rw [if_neg (by simp)]
      refine ⟨by simp, _, hT, .inr ⟨rfl, fun X e he hne' c hc => ?_⟩⟩
      obtain ⟨rfl, _⟩ := dot_unique (hTcut.symm.trans he) hne hne'
      apply Classical.byContradiction
      intro hc2
      have := hiff.2 (hX.1 ⟨c, hc, hc2⟩)
      rw [hgo] at this
      cases this
  · rw [if_neg (show ¬ rfind 46 s > sepIdx s 47 none from hdot)]
    refine ⟨by simp, _, hT, .inr ⟨rfl, fun X e he _ => ?_⟩⟩
    have : 46 ∉ s.drop d := not_mem_drop 46 s d (by omega)
    rw [he] at this
    simp at this

theorem pxSplitextAny_proven : PxSplitextAny := by
  intro a
  refine ⟨fun e h => by simp [splitextP, h, bind, Except.bind], fun v h => ⟨_, _, ?_, ext_shape v.s⟩⟩
  simp [splitextP, h, bind, Except.bind, pure, Except.pure]

theorem ext_unique {s R E R' E' : List Nat} (h : PxExtShape s R E) (h' : PxExtShape s R' E') : R = R' ∧ E = E' := by
  obtain ⟨e, T, hT, c⟩ := h
  obtain ⟨e', T', hT', c'⟩ := h'
  obtain rfl := tail_unique hT hT'
  have hE : E = E' := by
    rcases c with ⟨X, x, h1, h2, ⟨c0, h3, h4⟩, rfl⟩ | ⟨rfl, h1⟩
    · rcases c' with ⟨X', x', h1', h2', _, rfl⟩ | ⟨rfl, h1'⟩
      · rw [(dot_unique (h1.symm.trans h1') h2 h2').2]
      · exact absurd (h1' X x h1 h2 c0 h3) h4
    · rcases c' with ⟨X', x', h1', h2', ⟨c0, h3, h4⟩, rfl⟩ | ⟨rfl, _⟩
      · exact absurd (h1 X' x' h1' h2' c0 h3) h4
      · rfl
  subst hE
  exact ⟨List.append_cancel_right (e.trans e'.symm), rfl⟩

theorem splitext_unique {F : PathArg → Py (PV × PV)} (hF : PxSplitextSpec F) (a : PathArg) : F a = splitextP a := by
  cases h : fspath a with
  | error e => exact ((hF a).1 e h).trans ((pxSplitextAny_proven a).1 e h).symm
  | ok v =>
    obtain ⟨R, E, h1, h2⟩ := (hF a).2 v h
    obtain ⟨R', E', h1', h2'⟩ := (pxSplitextAny_proven a).2 v h
    obtain ⟨rfl, rfl⟩ := ext_unique h2 h2'
    rw [h1, h1']

/-! ### Wrong functions -/

namespace Wrong

/-- The function `f` on the `str` or `bytes` that `os.fspath` gives. -/
def onText (f : List Nat → List Nat × List Nat) (a : PathArg) : Py (PV × PV) := do
  let v ← fspath a
  let (x, y) := f v.s
  return (⟨v.isb, x⟩, ⟨v.isb, y⟩)

def cut (s : List Nat) : List Nat × List Nat := let i := (rfind 47 s + 1).toNat; (s.take i, s.drop i)
/-- The head keeps its trailing slashes. -/
def splitKeeps := onText cut
/-- The head is stripped to nothing when it is all slashes. -/
def splitRootLost := onText fun s => (rstrip isSepP (cut s).1, (cut s).2)
/-- One slash is taken off, not all. -/
def splitOne := onText fun s => ((cut s).1.dropLast, (cut s).2)
/-- `str` parts for `bytes`. -/
def splitStr (a : PathArg) : Py (PV × PV) := do
  let (h, t) ← splitP a
  return (⟨false, h.s⟩, ⟨false, t.s⟩)
/-- An exception of `__fspath__` is a `TypeError`. -/
def splitTypeError (F : PathArg → Py (PV × PV)) (a : PathArg) : Py (PV × PV) :=
  match F a with
  | .ok r => .ok r
  | .error _ => .error (.typeError "expected str, bytes or os.PathLike object, not PL")

/-- No extension ever: `SplitextLaw` lets it through. -/
def extNone := onText fun s => (s, [])
/-- Leading dots count: `.bashrc` is an extension. -/
def extLeading := onText fun s =>
  if rfind 46 s > rfind 47 s then (s.take (rfind 46 s).toNat, s.drop (rfind 46 s).toNat) else (s, [])
/-- The first dot of the name, not the last. -/
def extFirst := onText fun s =>
  let i := (rfind 47 s + 2).toNat
  match (s.drop i).findIdx? (· == 46) with
  | some j => (s.take (i + j), s.drop (i + j))
  | none => (s, [])
/-- The separator is not looked at. -/
def extNoSep := onText fun s => splitextL s 46 none
/-- A backslash is a separator too. -/
def extNt := splitextN

def str (s : List Nat) : PathArg := .val ⟨false, s⟩

/-- `split('/a//b')`, `split('/a')`, `split(b'a/b')`. -/
theorem not_splitKeeps : ¬ PxSplitSpec splitKeeps := fun h => by
  have := split_unique h (str [47, 97, 47, 47, 98]); revert this; decide +kernel
theorem not_splitRootLost : ¬ PxSplitSpec splitRootLost := fun h => by
  have := split_unique h (str [47, 97]); revert this; decide +kernel
theorem not_splitOne : ¬ PxSplitSpec splitOne := fun h => by
  have := split_unique h (str [47, 97, 47, 47, 98]); revert this; decide +kernel
theorem not_splitStr : ¬ PxSplitSpec splitStr := fun h => by
  have := split_unique h (.val ⟨true, [97, 47, 98]⟩); revert this; decide +kernel
theorem not_splitTypeError : ¬ PxSplitSpec (splitTypeError splitP) := fun h => by
  have := split_unique h (.fsp "PL" (.error (.valueError "x")) ""); revert this; decide +kernel

/-- `splitext('a.b')`, `splitext('.b')`, `splitext('a.b.c')`, `splitext('a.b/c')`, `splitext('a.b\\c')`. -/
theorem not_extNone : ¬ PxSplitextSpec extNone := fun h => by
  have := splitext_unique h (str [97, 46, 98]); revert this; decide +kernel
theorem not_extLeading : ¬ PxSplitextSpec extLeading := fun h => by
  have := splitext_unique h (str [46, 98]); revert this; decide +kernel
theorem not_extFirst : ¬ PxSplitextSpec extFirst := fun h => by
  have := splitext_unique h (str [97, 46, 98, 46, 99]); revert this; decide +kernel
theorem not_extNoSep : ¬ PxSplitextSpec extNoSep := fun h => by
  have := splitext_unique h (str [97, 46, 98]); revert this; decide +kernel
theorem not_extNt : ¬ PxSplitextSpec extNt := fun h => by
  have := splitext_unique h (str [97, 46, 98, 92, 99]); revert this; decide +kernel
theorem not_extTypeError : ¬ PxSplitextSpec (splitTypeError splitextP) := fun h => by
  have := splitext_unique h (.fsp "PL" (.error (.valueError "x")) ""); revert this; decide +kernel

end Wrong

end PyLean.TextLibs.Path

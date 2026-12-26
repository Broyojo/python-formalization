import PyLean.TextLibs.PathPxJoin

/-!
`posixpath.split` and `posixpath.splitext` (`Lib/posixpath.py:101-126`, 3.15.2), exactly: the error of `os.fspath`, or the two
parts of the `str` or `bytes` it gives, of the same kind. The argument is any object (`JArg`), and `__fspath__` an arbitrary function of
the interpreter state. `split_unique` and `splitext_unique` say that the two mirrors `splitJ` and `splitextJ` are the only functions
that satisfy the statements, and the end of the file refutes wrong ones.

Scope: a `str` or `bytes` is one that behaves as its text: an instance of a subclass that overrides something the bodies use (`rfind`,
slicing, `len`, `!=`, `rstrip`) is not modelled.
-/

namespace PyLean.TextLibs.Path

open PyLean

/-- `p = os.fspath(p)` and the rest of a body, which sees only the `str` or `bytes`. -/
def withPath {σ β : Type} (body : PathArg → Py β) (a : JArg σ) (s : σ) : Py β × σ :=
  match fspathJ a s with
  | (.error e, s) => (.error e.exc, s)
  | (.ok v, s) => (body (.val v), s)

/-- `posixpath.split(p)`, `Lib/posixpath.py:101-110`: `splitP` runs :105-110 on the `str` or `bytes`, which its own `os.fspath`
returns as it is. -/
def splitJ {σ : Type} : JArg σ → σ → Py (PV × PV) × σ := withPath splitP
/-- `posixpath.splitext(p)`, `Lib/posixpath.py:118-126`: `splitextP` runs :120-126, with `_splitext` of `Lib/genericpath.py:167-188`. -/
def splitextJ {σ : Type} : JArg σ → σ → Py (PV × PV) × σ := withPath splitextP

abbrev SplitFn := ∀ {σ : Type}, JArg σ → σ → Py (PV × PV) × σ

/-- A function that asks `os.fspath(p)` once, whose error is the result, and gives two parts of the kind of the `str` or `bytes` that it
returns; `Shape` relates the text to them. -/
def PairSpec (Shape : List Nat → List Nat → List Nat → Prop) (F : SplitFn) : Prop :=
  ∀ (σ : Type) (a : JArg σ) (s s1 : σ),
    (∀ e, fspathJ a s = (.error e, s1) → F a s = (.error e.exc, s1)) ∧
    (∀ v, fspathJ a s = (.ok v, s1) → ∃ X Y, F a s = (.ok (⟨v.isb, X⟩, ⟨v.isb, Y⟩), s1) ∧ Shape v.s X Y)

theorem pairSpec_withPath {Shape : List Nat → List Nat → List Nat → Prop} {body : PathArg → Py (PV × PV)}
    (h : ∀ v : PV, ∃ X Y, body (.val v) = .ok (⟨v.isb, X⟩, ⟨v.isb, Y⟩) ∧ Shape v.s X Y) : PairSpec Shape (withPath body) := by
  intro σ a s s1
  refine ⟨fun e h1 => by simp only [withPath, h1], fun v h1 => ?_⟩
  obtain ⟨X, Y, h2, h3⟩ := h v
  exact ⟨X, Y, by simp only [withPath, h1, h2], h3⟩

theorem pair_unique {Shape : List Nat → List Nat → List Nat → Prop} (hS : ∀ s X Y X' Y', Shape s X Y → Shape s X' Y' → X = X' ∧ Y = Y')
    {F G : SplitFn} (hF : PairSpec Shape F) (hG : PairSpec Shape G) {σ : Type} (a : JArg σ) (s : σ) : F a s = G a s := by
  rcases h : fspathJ a s with ⟨e | v, s1⟩
  · exact ((hF σ a s s1).1 e h).trans ((hG σ a s s1).1 e h).symm
  · obtain ⟨X, Y, h1, h2⟩ := (hF σ a s s1).2 v h
    obtain ⟨X', Y', h1', h2'⟩ := (hG σ a s s1).2 v h
    obtain ⟨rfl, rfl⟩ := hS _ _ _ _ _ h2 h2'
    exact h1.trans h1'.symm

/-- `posixpath.split(p)`: the error of `os.fspath`, else the head (`PxHeadShape`) and the tail (`PxTailShape`) of the `str` or
`bytes` it returns, both of its kind. -/
def PxSplitSpec : SplitFn → Prop := PairSpec fun s H T => PxHeadShape s H ∧ PxTailShape s T

/-- `R` and `E` are the root and the extension of `s`: together they are `s`, and with `T` the last component, what follows the last
`/`, the extension is the part of `T` from its last dot if something other than a dot comes before that in `T`, and empty if there is
no such dot. -/
def PxExtShape (s R E : List Nat) : Prop :=
  R ++ E = s ∧ ∃ T, PxTailShape s T ∧
    ((∃ X e, T = X ++ 46 :: e ∧ 46 ∉ e ∧ (∃ c ∈ X, c ≠ 46) ∧ E = 46 :: e) ∨
     (E = [] ∧ ∀ X e, T = X ++ 46 :: e → 46 ∉ e → ∀ c ∈ X, c = 46))

/-- The last clause of `PxExtShape`: the extension `E` of a last component `T`. -/
def ExtOf (T E : List Nat) : Prop :=
  (∃ X e, T = X ++ 46 :: e ∧ 46 ∉ e ∧ (∃ c ∈ X, c ≠ 46) ∧ E = 46 :: e) ∨ (E = [] ∧ ∀ X e, T = X ++ 46 :: e → 46 ∉ e → ∀ c ∈ X, c = 46)

/-- `posixpath.splitext(p)`: the error of `os.fspath`, else the root and the extension (`PxExtShape`) of the `str` or `bytes` it
returns, both of its kind. -/
def PxSplitextSpec : SplitFn → Prop := PairSpec PxExtShape

def PxSplitAny : Prop := PxSplitSpec @splitJ
def PxSplitextAny : Prop := PxSplitextSpec @splitextJ

/-! ### `split` -/

theorem splitP_pair (a : PathArg) (v : PV) (h : fspath a = .ok v) (H T : PV) (h1 : dirnameP a = .ok H) (h2 : basenameP a = .ok T) :
    splitP a = .ok (H, T) := by
  simp only [dirnameP, basenameP, h, bind, Except.bind, getSep_val, pure, Except.pure, List.headD_cons, Except.ok.injEq] at h1 h2
  subst h1 h2
  simp [splitP, h, bind, Except.bind, pure, Except.pure]

theorem pxSplitAny_proven : PxSplitAny := by
  refine pairSpec_withPath (Shape := fun s H T => PxHeadShape s H ∧ PxTailShape s T) (body := splitP) fun v => ?_
  obtain ⟨H, h1, h2⟩ := (pxDirnameSpec_proven (.val v)).2 v rfl
  obtain ⟨T, h3, h4⟩ := (pxBasenameSpec_proven (.val v)).2 v rfl
  exact ⟨H, T, splitP_pair _ v rfl _ _ h1 h3, h2, h4⟩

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

theorem split_unique {F : SplitFn} (hF : PxSplitSpec F) {σ : Type} (a : JArg σ) (s : σ) : F a s = splitJ a s :=
  pair_unique (Shape := fun s H T => PxHeadShape s H ∧ PxTailShape s T) (fun _ _ _ _ _ h h' => ⟨head_unique h.1 h'.1, tail_unique h.2 h'.2⟩) hF pxSplitAny_proven a s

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

/-- `_splitext` with any separators: the extension of what follows the last one. -/
theorem ext_cases (s : List Nat) (sep : Nat) (alt : Option Nat) (hge : -1 ≤ sepIdx s sep alt) :
    (splitextL s sep alt).1 ++ (splitextL s sep alt).2 = s ∧
      ExtOf (s.drop (sepIdx s sep alt + 1).toNat) (splitextL s sep alt).2 := by
  have hlt := rfind_lt 46 s
  generalize hd : (sepIdx s sep alt + 1).toNat = d
  have hd' := hd
  unfold splitextL
  simp only []
  by_cases hdot : rfind 46 s > sepIdx s sep alt
  · rw [if_pos hdot]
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
      refine ⟨List.take_append_drop _ _, .inl ⟨_, _, hTcut, hne, hX.2 (hiff.1 hgo), ?_⟩⟩
      simp only [hn, Int.toNat_natCast]
      exact hcut
    | false =>
      rw [if_neg (by simp)]
      refine ⟨by simp, .inr ⟨rfl, fun X e he hne' c hc => ?_⟩⟩
      obtain ⟨rfl, _⟩ := dot_unique (hTcut.symm.trans he) hne hne'
      apply Classical.byContradiction
      intro hc2
      have := hiff.2 (hX.1 ⟨c, hc, hc2⟩)
      rw [hgo] at this
      cases this
  · rw [if_neg hdot]
    refine ⟨by simp, .inr ⟨rfl, fun X e he _ => ?_⟩⟩
    have : 46 ∉ s.drop d := not_mem_drop 46 s d (by omega)
    rw [he] at this
    simp at this

theorem ext_shape (s : List Nat) : PxExtShape s (splitextL s 47 none).1 (splitextL s 47 none).2 := by
  obtain ⟨h1, h2, h3⟩ := rfind_cut s
  obtain ⟨a, b⟩ := ext_cases s 47 none (rfind_ge 47 s)
  exact ⟨a, _, ⟨_, h1, h2, h3⟩, b⟩

theorem pxSplitextAny_proven : PxSplitextAny := by
  refine pairSpec_withPath (Shape := PxExtShape) (body := splitextP) fun v => ⟨_, _, ?_, ext_shape v.s⟩
  simp [splitextP, fspath, bind, Except.bind, pure, Except.pure]

theorem extOf_unique {T E E' : List Nat} (c : ExtOf T E) (c' : ExtOf T E') : E = E' := by
  rcases c with ⟨X, x, h1, h2, ⟨c0, h3, h4⟩, rfl⟩ | ⟨rfl, h1⟩
  · rcases c' with ⟨X', x', h1', h2', _, rfl⟩ | ⟨rfl, h1'⟩
    · rw [(dot_unique (h1.symm.trans h1') h2 h2').2]
    · exact absurd (h1' X x h1 h2 c0 h3) h4
  · rcases c' with ⟨X', x', h1', h2', ⟨c0, h3, h4⟩, rfl⟩ | ⟨rfl, _⟩
    · exact absurd (h1 X' x' h1' h2' c0 h3) h4
    · rfl

theorem ext_unique {s R E R' E' : List Nat} (h : PxExtShape s R E) (h' : PxExtShape s R' E') : R = R' ∧ E = E' := by
  obtain ⟨e, T, hT, c⟩ := h
  obtain ⟨e', T', hT', c'⟩ := h'
  obtain rfl := tail_unique hT hT'
  obtain rfl := extOf_unique c c'
  exact ⟨List.append_cancel_right (e.trans e'.symm), rfl⟩

theorem splitext_unique {F : SplitFn} (hF : PxSplitextSpec F) {σ : Type} (a : JArg σ) (s : σ) : F a s = splitextJ a s :=
  pair_unique (Shape := PxExtShape) (fun _ _ _ _ _ h h' => ext_unique h h') hF pxSplitextAny_proven a s

/-! ### Wrong functions -/

namespace Wrong

/-- The function `f` on the `str` or `bytes` that `os.fspath` gives. -/
def onText (f : List Nat → List Nat × List Nat) : SplitFn := withPath fun a => do
  let v ← fspath a
  let (x, y) := f v.s
  return (⟨v.isb, x⟩, ⟨v.isb, y⟩)

def cut (s : List Nat) : List Nat × List Nat := let i := (rfind 47 s + 1).toNat; (s.take i, s.drop i)
/-- The head keeps its trailing slashes. -/
def splitKeeps : SplitFn := onText cut
/-- The head is stripped to nothing when it is all slashes. -/
def splitRootLost : SplitFn := onText fun s => (rstrip isSepP (cut s).1, (cut s).2)
/-- One slash is taken off, not all. -/
def splitOne : SplitFn := onText fun s => ((cut s).1.dropLast, (cut s).2)
/-- `str` parts for `bytes`. -/
def splitStr : SplitFn := withPath fun a => do
  let (h, t) ← splitP a
  return (⟨false, h.s⟩, ⟨false, t.s⟩)
/-- An exception of `__fspath__` is a `TypeError`. -/
def splitTypeError (F : SplitFn) : SplitFn := fun a s =>
  match F a s with
  | (.ok r, s) => (.ok r, s)
  | (.error _, s) => (.error (.typeError "expected str, bytes or os.PathLike object, not PL"), s)
/-- `os.fspath` is called twice. -/
def twice (F : SplitFn) : SplitFn := fun a s => F a (fspathJ a s).2

/-- No extension ever: `SplitextLaw` lets it through. -/
def extNone : SplitFn := onText fun s => (s, [])
/-- Leading dots count: `.bashrc` is an extension. -/
def extLeading : SplitFn := onText fun s =>
  if rfind 46 s > rfind 47 s then (s.take (rfind 46 s).toNat, s.drop (rfind 46 s).toNat) else (s, [])
/-- The first dot of the name, not the last. -/
def extFirst : SplitFn := onText fun s =>
  let i := (rfind 47 s + 2).toNat
  match (s.drop i).findIdx? (· == 46) with
  | some j => (s.take (i + j), s.drop (i + j))
  | none => (s, [])
/-- The separator is not looked at. -/
def extNoSep : SplitFn := onText fun s => splitextL s 46 none
/-- A backslash is a separator too. -/
def extNt : SplitFn := withPath splitextN

def str (s : List Nat) : JArg Nat := .val ⟨false, s⟩
/-- `__fspath__` counts its calls. -/
def pl (r : FsRes) : JArg Nat :=
  .obj ⟨"PL", some fun n => (r, n + 1), fun n => (.ok false, n), fun n => (.ok false, n), fun n => (.ok "'PL'", n)⟩

/-- `split('/a//b')`, `split('/a')`, `split(b'a/b')`. -/
theorem not_splitKeeps : ¬ PxSplitSpec @splitKeeps := fun h => by
  have := split_unique h (str [47, 97, 47, 47, 98]) 0; revert this; decide +kernel
theorem not_splitRootLost : ¬ PxSplitSpec @splitRootLost := fun h => by
  have := split_unique h (str [47, 97]) 0; revert this; decide +kernel
theorem not_splitOne : ¬ PxSplitSpec @splitOne := fun h => by
  have := split_unique h (str [47, 97, 47, 47, 98]) 0; revert this; decide +kernel
theorem not_splitStr : ¬ PxSplitSpec @splitStr := fun h => by
  have := split_unique h (.val ⟨true, [97, 47, 98]⟩) 0; revert this; decide +kernel
theorem not_splitTypeError : ¬ PxSplitSpec (splitTypeError @splitJ) := fun h => by
  have := split_unique h (pl (.raised ⟨.valueError "x", false⟩)) 0; revert this; decide +kernel
theorem not_splitTwice : ¬ PxSplitSpec (twice @splitJ) := fun h => by
  have := split_unique h (pl (.path ⟨false, [97]⟩)) 0; revert this; decide +kernel

/-- `splitext('a.b')`, `splitext('.b')`, `splitext('a.b.c')`, `splitext('a.b/c')`, `splitext('a.b\\c')`. -/
theorem not_extNone : ¬ PxSplitextSpec @extNone := fun h => by
  have := splitext_unique h (str [97, 46, 98]) 0; revert this; decide +kernel
theorem not_extLeading : ¬ PxSplitextSpec @extLeading := fun h => by
  have := splitext_unique h (str [46, 98]) 0; revert this; decide +kernel
theorem not_extFirst : ¬ PxSplitextSpec @extFirst := fun h => by
  have := splitext_unique h (str [97, 46, 98, 46, 99]) 0; revert this; decide +kernel
theorem not_extNoSep : ¬ PxSplitextSpec @extNoSep := fun h => by
  have := splitext_unique h (str [97, 46, 98]) 0; revert this; decide +kernel
theorem not_extNt : ¬ PxSplitextSpec @extNt := fun h => by
  have := splitext_unique h (str [97, 46, 98, 92, 99]) 0; revert this; decide +kernel
theorem not_extTypeError : ¬ PxSplitextSpec (splitTypeError @splitextJ) := fun h => by
  have := splitext_unique h (pl (.raised ⟨.valueError "x", false⟩)) 0; revert this; decide +kernel
theorem not_extTwice : ¬ PxSplitextSpec (twice @splitextJ) := fun h => by
  have := splitext_unique h (pl (.path ⟨false, [97]⟩)) 0; revert this; decide +kernel

end Wrong

end PyLean.TextLibs.Path

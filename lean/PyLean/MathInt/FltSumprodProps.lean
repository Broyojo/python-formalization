import PyLean.MathInt.FltProd
import PyLean.MathInt.FltSumprod

/-!
# Property: `sumprod` against the generic loop

`math_sumprod_impl` (Modules/mathmodule.c:2137-2347) is documented as "roughly equivalent to
`sum(map(operator.mul, p, q, strict=True))`" with extended precision for floats
(Doc/library/math.rst:564-575). `SumprodTwin` compares it with the generic loop `genLoop`
(`total = 0; total = total + p_i * q_i` with `PyNumber_Multiply`/`PyNumber_Add` and the same
iteration and length check) for every pair of iterables:

* always the same exception, or both a result, and then the same int or both floats: the fast
  paths never add, drop or reorder an error, and change no result type;
* without exact floats among the items (ints of any size, bools, float subclasses, other
  objects) exactly the same result: the C `long` path is exact, because
  `_check_long_mult_overflow` never misses a product overflow and `long_add_would_overflow`
  is exact.

Not stated: the value of the triple-length float path.
-/

namespace PyLean.MathInt

open PyLean PyLean.Binary64

/-! ## Statement -/

/-- Results of the same kind: equal ints, or two floats. -/
def RetRel : Ret → Ret → Prop
  | .int a, .int b => a = b
  | .float _, .float _ => True
  | _, _ => False

/-- The same exception, or results of the same kind. -/
def PyRel : Py Ret → Py Ret → Prop
  | .error e, .error e' => e = e'
  | .ok a, .ok b => RetRel a b
  | _, _ => False

/-- No exact `float` among an iterable's items. -/
def NoExactFloat (p : Py It) : Prop :=
  ∀ it, p = .ok it → ∀ a ∈ it.items, ∀ x, a ≠ .float x

def SumprodTwin : Prop :=
  (∀ a b : Int, LONG_MIN ≤ a → a ≤ LONG_MAX → LONG_MIN ≤ b → b ≤ LONG_MAX →
    (long_add_would_overflow a b = false ↔ LONG_MIN ≤ a + b ∧ a + b ≤ LONG_MAX)) ∧
  (∀ p q : Py It, PyRel (math_sumprod p q) (sumprodGeneric p q)) ∧
  (∀ p q : Py It, NoExactFloat p → NoExactFloat q → math_sumprod p q = sumprodGeneric p q)

/-! ## Small facts -/

theorem long_add_iff {a b : Int} (ha1 : LONG_MIN ≤ a) (ha2 : a ≤ LONG_MAX) (hb1 : LONG_MIN ≤ b)
    (hb2 : b ≤ LONG_MAX) :
    long_add_would_overflow a b = false ↔ LONG_MIN ≤ a + b ∧ a + b ≤ LONG_MAX := by
  unfold long_add_would_overflow
  unfold LONG_MIN LONG_MAX at *
  split <;> simp <;> omega

/-- What one int-path step guarantees. -/
theorem intStep_some {t t' : Int} {p q : Arg} (ht1 : LONG_MIN ≤ t) (ht2 : t ≤ LONG_MAX)
    (h : intStep t p q = some t') :
    ∃ a b, p = .int a ∧ q = .int b ∧ t' = t + a * b ∧ LONG_MIN ≤ t' ∧ t' ≤ LONG_MAX := by
  unfold intStep at h
  split at h
  · rename_i a b
    split at h
    · rename_i hr
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
      obtain ⟨⟨⟨ha1, ha2⟩, hb1⟩, hb2⟩ := hr
      split at h
      · cases h
      · rename_i hc
        simp only [Bool.not_eq_true] at hc
        have hw := check_sound ha1 ha2 hb1 hb2 hc
        rw [hw] at h
        have hr := wrap_range (a * b)
        rw [hw] at hr
        dsimp only at h
        split at h
        · cases h
        · rename_i hl
          simp only [Bool.not_eq_true] at hl
          have := (long_add_iff ht1 ht2 (by unfold LONG_MIN; omega) (by unfold LONG_MAX; omega)).1 hl
          cases h
          exact ⟨a, b, rfl, rfl, rfl, this.1, this.2⟩
    · cases h
  · cases h

theorem pyAddX_int (a b : Int) : pyAddX (.int a) (.int b) = .ok (.int (a + b)) := rfl
theorem pyMulX_int (a b : Int) : pyMulX (.int a) (.int b) = .ok (.int (a * b)) := rfl

theorem pyAddX_long_float {t : Int} (h1 : LONG_MIN ≤ t) (h2 : t ≤ LONG_MAX) (x : F64) :
    ∃ y, pyAddX (.int t) (.float x) = .ok (.float y) := by
  refine ⟨x86Add (F64.ofInt t) x, ?_⟩
  simp only [pyAddX, pyBinX, Ret.num, longAsDouble_long h1 h2, bind, Except.bind, pure,
    Except.pure]

theorem pyAddX_float_float (x y : F64) : ∃ z, pyAddX (.float x) (.float y) = .ok (.float z) :=
  ⟨_, rfl⟩

theorem asDouble_bool (b : Bool) :
    PyLong_AsDouble (if b = true then 1 else 0) = .ok (F64.ofInt (if b = true then 1 else 0)) :=
  longAsDouble_long (by unfold LONG_MIN; split <;> decide) (by unfold LONG_MAX; split <;> decide)

/-- A pair the float path takes multiplies, as objects, to a float without error. -/
theorem fltOperands_mul {p q : Arg} {x y : F64} (h : fltOperands p q = some (x, y)) :
    ∃ m, pyMulX p.toRet q.toRet = .ok (.float m) := by
  cases p <;> cases q <;> simp only [fltOperands, Arg.intVal] at h
  all_goals first
    | exact ⟨_, rfl⟩
    | (rename_i a k
       cases hk : PyLong_AsDouble k <;> simp only [hk, reduceCtorEq, Option.some.injEq,
         Prod.mk.injEq] at h
       rename_i v
       exact ⟨x86Mul a v, by simp [pyMulX, pyBinX, Arg.toRet, Ret.num, hk, bind, Except.bind,
         pure, Except.pure]⟩)
    | (rename_i k a
       cases hk : PyLong_AsDouble k <;> simp only [hk, reduceCtorEq, Option.some.injEq,
         Prod.mk.injEq] at h
       rename_i v
       exact ⟨x86Mul v a, by simp [pyMulX, pyBinX, Arg.toRet, Ret.num, hk, bind, Except.bind,
         pure, Except.pure]⟩)
    | (rename_i a b
       exact ⟨x86Mul a (F64.ofInt (if b = true then 1 else 0)), by
         simp [pyMulX, pyBinX, Arg.toRet, Ret.num, asDouble_bool, bind, Except.bind, pure,
           Except.pure]⟩)
    | (rename_i b a
       exact ⟨x86Mul (F64.ofInt (if b = true then 1 else 0)) a, by
         simp [pyMulX, pyBinX, Arg.toRet, Ret.num, asDouble_bool, bind, Except.bind, pure,
           Except.pure]⟩)
    | simp at h

theorem fltOperands_none {p q : Arg} (hp : ∀ x, p ≠ .float x) (hq : ∀ x, q ≠ .float x) :
    fltOperands p q = none := by
  cases p <;> cases q <;> first | rfl | (exfalso; apply hp _ rfl) | (exfalso; apply hq _ rfl)

/-- Adding a term to totals of the same kind gives the same exception or totals of the same
kind. -/
theorem add_rel {T G : Ret} (h : RetRel T G) (term : Ret) :
    PyRel (pyAddX T term) (pyAddX G term) := by
  unfold pyAddX pyBinX
  generalize hn : term.num = tn
  cases T <;> cases G <;> simp only [RetRel] at h
  all_goals (try subst h)
  all_goals
    cases tn with
    | none => simp [Ret.num, PyRel, Ret.fq]
    | some v =>
      cases v with
      | inl n =>
        cases hd : PyLong_AsDouble n <;> simp [Ret.num, hd, Functor.map, Except.map, PyRel, RetRel]
      | inr z =>
        first
          | (simp [Ret.num, PyRel, RetRel]; done)
          | (rename_i a
             cases hd : PyLong_AsDouble a <;>
               simp [Ret.num, hd, Functor.map, Except.map, PyRel, RetRel])

/-! ## The loops step by step -/

/-- One step of the generic loop. -/
def genStep (G : Ret) (p q : Arg) : Py Ret := do
  let term ← pyMulX p.toRet q.toRet
  pyAddX G term

theorem genLoop_cons (pe qe : Option PyExc) (G : Ret) (p q : Arg) (ps qs : List Arg) :
    genLoop pe qe G (p :: ps) (q :: qs) =
      (match genStep G p q with
       | .error e => .error e
       | .ok G' => genLoop pe qe G' ps qs) := by
  simp only [genLoop, genStep, bind, Except.bind]
  cases pyMulX p.toRet q.toRet <;> simp only
  rename_i term
  cases pyAddX G term <;> rfl

theorem spLoop_cons (pe qe : Option PyExc) (st : SpState) (p q : Arg) (ps qs : List Arg) :
    spLoop pe qe st (p :: ps) (q :: qs) =
      (match spStep st p q with
       | .error e => .error e
       | .ok st' => spLoop pe qe st' ps qs) := by
  cases h : spStep st p q <;> simp [spLoop, h, bind, Except.bind]

/-- How the fast state stands to the generic total `G`: on the int path (`total` still `0`,
`G` the running `long` sum); past it with the float path unused (`total` and `G` the same
`long`); on the float path (`total` a `long`, `G` a float); or on the generic path (totals of
the same kind). -/
def Inv (st : SpState) (G : Ret) : Prop :=
  (st.intOn = true ∧ st.total = .int 0 ∧ st.fltOn = true ∧ st.fltUse = false ∧
    G = .int st.intTotal ∧ LONG_MIN ≤ st.intTotal ∧ st.intTotal ≤ LONG_MAX ∧
    (st.intUse = false → st.intTotal = 0)) ∨
  (st.intOn = false ∧ st.fltOn = true ∧ st.fltUse = false ∧
    ∃ t, st.total = .int t ∧ G = .int t ∧ LONG_MIN ≤ t ∧ t ≤ LONG_MAX) ∨
  (st.intOn = false ∧ st.fltOn = true ∧ st.fltUse = true ∧
    (∃ t, st.total = .int t ∧ LONG_MIN ≤ t ∧ t ≤ LONG_MAX) ∧ ∃ g, G = .float g) ∨
  (st.intOn = false ∧ st.fltOn = false ∧ RetRel st.total G)

def StepRel (r : Py SpState) (g : Py Ret) : Prop :=
  match r, g with
  | .error e, .error e' => e = e'
  | .ok st, .ok G => Inv st G
  | _, _ => False

theorem gen_step (st : SpState) (G : Ret) (p q : Arg) (hi : st.intOn = false)
    (hf : st.fltOn = false) (h : RetRel st.total G) :
    StepRel (spGeneric st p q) (genStep G p q) := by
  unfold spGeneric genStep
  cases pyMulX p.toRet q.toRet with
  | error e => simp [bind, Except.bind, StepRel]
  | ok term =>
    have hr := add_rel h term
    simp only [bind, Except.bind]
    revert hr
    cases pyAddX st.total term <;> cases pyAddX G term <;>
      simp [PyRel, StepRel, pure, Except.pure, Inv, hi, hf]

theorem s2_step (st : SpState) (G : Ret) (p q : Arg) (t : Int) (hi : st.intOn = false)
    (hf : st.fltOn = true) (hu : st.fltUse = false) (ht : st.total = .int t) (hG : G = .int t)
    (h1 : LONG_MIN ≤ t) (h2 : t ≤ LONG_MAX) :
    StepRel (spFlt st p q) (genStep G p q) := by
  have hfin : finFlt st = .ok { st with fltOn := false } := by simp [finFlt, hu, pure, Except.pure]
  have hgen : StepRel (spGeneric { st with fltOn := false } p q) (genStep G p q) :=
    gen_step _ G p q hi rfl (by simp [ht, hG, RetRel])
  unfold spFlt
  simp only [hf, ↓reduceIte]
  cases hfo : fltOperands p q with
  | none => simp only [hfin, bind, Except.bind]; exact hgen
  | some xy =>
    obtain ⟨x, y⟩ := xy
    simp only
    split
    · obtain ⟨m, hm⟩ := fltOperands_mul hfo
      obtain ⟨z, hz⟩ := pyAddX_long_float h1 h2 m
      simp only [genStep, hm, hG, bind, Except.bind, hz, StepRel]
      exact Or.inr (Or.inr (Or.inl ⟨hi, rfl, rfl, ⟨t, ht, h1, h2⟩, z, rfl⟩))
    · simp only [hfin, bind, Except.bind]; exact hgen

theorem s3_step (st : SpState) (G : Ret) (p q : Arg) (t : Int) (g : F64) (hi : st.intOn = false)
    (hf : st.fltOn = true) (hu : st.fltUse = true) (ht : st.total = .int t) (hG : G = .float g)
    (h1 : LONG_MIN ≤ t) (h2 : t ≤ LONG_MAX) :
    StepRel (spFlt st p q) (genStep G p q) := by
  obtain ⟨y, hy⟩ := pyAddX_long_float h1 h2 (tl_to_d st.fltTotal)
  have hfin : finFlt st =
      .ok { st with total := .float y, fltOn := false, fltTotal := tl_zero, fltUse := false } := by
    simp [finFlt, hu, ht, hy, bind, Except.bind, pure, Except.pure]
  have hgen : StepRel
      (spGeneric { st with total := .float y, fltOn := false, fltTotal := tl_zero, fltUse := false }
        p q) (genStep G p q) :=
    gen_step _ G p q hi rfl (by simp [hG, RetRel])
  unfold spFlt
  simp only [hf, ↓reduceIte]
  cases hfo : fltOperands p q with
  | none => simp only [hfin, bind, Except.bind]; exact hgen
  | some xy =>
    obtain ⟨x, y'⟩ := xy
    simp only
    split
    · obtain ⟨m, hm⟩ := fltOperands_mul hfo
      simp only [genStep, hm, hG, bind, Except.bind, pyAddX, pyBinX, Ret.num, StepRel]
      exact Or.inr (Or.inr (Or.inl ⟨hi, rfl, rfl, ⟨t, ht, h1, h2⟩, _, rfl⟩))
    · simp only [hfin, bind, Except.bind]; exact hgen

theorem s1_step (st : SpState) (G : Ret) (p q : Arg) (hi : st.intOn = true)
    (ht : st.total = .int 0) (hf : st.fltOn = true) (hu : st.fltUse = false)
    (hG : G = .int st.intTotal) (h1 : LONG_MIN ≤ st.intTotal) (h2 : st.intTotal ≤ LONG_MAX)
    (hz : st.intUse = false → st.intTotal = 0) :
    StepRel (spStep st p q) (genStep G p q) := by
  unfold spStep
  simp only [hi, ↓reduceIte]
  cases hs : intStep st.intTotal p q with
  | some t' =>
    obtain ⟨a, b, rfl, rfl, rfl, r1, r2⟩ := intStep_some h1 h2 hs
    simp only [genStep, Arg.toRet, pyMulX_int, hG, bind, Except.bind, pyAddX_int, StepRel]
    exact Or.inl ⟨rfl, ht, hf, hu, rfl, r1, r2, fun h => by cases h⟩
  | none =>
    simp only [bind, Except.bind]
    cases hiu : st.intUse
    · have hfin : finInt st = .ok { st with intOn := false } := by
        simp [finInt, hiu, pure, Except.pure]
      rw [hfin]
      exact s2_step _ G p q 0 rfl hf hu ht (by rw [hG, hz hiu]) (by decide) (by decide)
    · have hfin : finInt st =
          .ok { st with total := .int st.intTotal, intOn := false, intTotal := 0, intUse := false } := by
        simp [finInt, hiu, ht, pyAddX_int, bind, Except.bind, pure, Except.pure]
      rw [hfin]
      exact s2_step _ G p q st.intTotal rfl hf hu rfl hG h1 h2

theorem inv_step {st : SpState} {G : Ret} (h : Inv st G) (p q : Arg) :
    StepRel (spStep st p q) (genStep G p q) := by
  rcases h with ⟨hi, ht, hf, hu, hG, h1, h2, hz⟩ | ⟨hi, hf, hu, t, ht, hG, h1, h2⟩ |
      ⟨hi, hf, hu, ⟨t, ht, h1, h2⟩, g, hG⟩ | ⟨hi, hf, hr⟩
  · exact s1_step st G p q hi ht hf hu hG h1 h2 hz
  · unfold spStep; simp only [hi, Bool.false_eq_true, ↓reduceIte]
    exact s2_step st G p q t hi hf hu ht hG h1 h2
  · unfold spStep; simp only [hi, Bool.false_eq_true, ↓reduceIte]
    exact s3_step st G p q t g hi hf hu ht hG h1 h2
  · unfold spStep spFlt; simp only [hi, hf, Bool.false_eq_true, ↓reduceIte]
    exact gen_step st G p q hi hf hr

theorem inv_finish {st : SpState} {G : Ret} (h : Inv st G) : PyRel (spFinish st) (.ok G) := by
  rcases h with ⟨hi, ht, hf, hu, hG, h1, h2, hz⟩ | ⟨hi, hf, hu, t, ht, hG, h1, h2⟩ |
      ⟨hi, hf, hu, ⟨t, ht, h1, h2⟩, g, hG⟩ | ⟨hi, hf, hr⟩
  · cases hiu : st.intUse
    · simp [spFinish, finInt, finFlt, hi, hiu, hu, ht, hG, hz hiu, bind, Except.bind, pure,
        Except.pure, PyRel, RetRel]
    · simp [spFinish, finInt, finFlt, hi, hiu, hu, ht, hG, pyAddX_int, bind, Except.bind, pure,
        Except.pure, PyRel, RetRel]
  · simp [spFinish, finFlt, hi, hf, hu, ht, hG, bind, Except.bind, pure, Except.pure, PyRel,
      RetRel]
  · obtain ⟨y, hy⟩ := pyAddX_long_float h1 h2 (tl_to_d st.fltTotal)
    simp [spFinish, finFlt, hi, hf, hu, ht, hG, hy, bind, Except.bind, pure, Except.pure, PyRel,
      RetRel]
  · simp [spFinish, hi, hf, bind, Except.bind, pure, Except.pure, PyRel, hr]

theorem loop_rel (pe qe : Option PyExc) :
    ∀ (ps qs : List Arg) (st : SpState) (G : Ret), Inv st G →
      PyRel (spLoop pe qe st ps qs) (genLoop pe qe G ps qs) := by
  intro ps
  induction ps with
  | nil =>
    intro qs st G h
    cases pe with
    | some e => simp [spLoop, genLoop, PyRel]
    | none =>
      cases qs with
      | cons _ _ => simp [spLoop, genLoop, PyRel]
      | nil =>
        cases qe with
        | some e => simp [spLoop, genLoop, PyRel]
        | none => simp only [spLoop, genLoop]; exact inv_finish h
  | cons p ps ih =>
    intro qs st G h
    cases qs with
    | nil => cases qe <;> simp [spLoop, genLoop, PyRel]
    | cons q qs =>
      rw [spLoop_cons, genLoop_cons]
      have hs := inv_step h p q
      revert hs
      cases spStep st p q <;> cases genStep G p q <;> simp only [StepRel, PyRel] <;> intro hs <;>
        first | exact hs | exact hs.elim | exact ih qs _ _ hs

theorem init_inv : Inv SpState.init (.int 0) :=
  Or.inl ⟨rfl, rfl, rfl, rfl, rfl, by decide, by decide, fun _ => rfl⟩

theorem sumprod_rel (p q : Py It) : PyRel (math_sumprod p q) (sumprodGeneric p q) := by
  unfold math_sumprod sumprodGeneric
  cases p with
  | error e => simp [bind, Except.bind, PyRel]
  | ok pit =>
    cases q with
    | error e => simp [bind, Except.bind, PyRel]
    | ok qit =>
      simp only [bind, Except.bind]
      exact loop_rel _ _ _ _ _ _ init_inv

/-! ## Without exact floats the results are equal -/

/-- `Inv` without the float path, and with equal totals on the generic path. -/
def InvE (st : SpState) (G : Ret) : Prop :=
  (st.intOn = true ∧ st.total = .int 0 ∧ st.fltOn = true ∧ st.fltUse = false ∧
    G = .int st.intTotal ∧ LONG_MIN ≤ st.intTotal ∧ st.intTotal ≤ LONG_MAX ∧
    (st.intUse = false → st.intTotal = 0)) ∨
  (st.intOn = false ∧ st.fltOn = true ∧ st.fltUse = false ∧ st.total = G) ∨
  (st.intOn = false ∧ st.fltOn = false ∧ st.total = G)

def StepRelE (r : Py SpState) (g : Py Ret) : Prop :=
  match r, g with
  | .error e, .error e' => e = e'
  | .ok st, .ok G => InvE st G
  | _, _ => False

theorem gen_stepE (st : SpState) (G : Ret) (p q : Arg) (hi : st.intOn = false)
    (hf : st.fltOn = false) (h : st.total = G) :
    StepRelE (spGeneric st p q) (genStep G p q) := by
  unfold spGeneric genStep
  cases pyMulX p.toRet q.toRet with
  | error e => simp [bind, Except.bind, StepRelE]
  | ok term =>
    simp only [bind, Except.bind, h]
    cases pyAddX G term <;> simp [StepRelE, pure, Except.pure, InvE, hi, hf]

theorem s2_stepE (st : SpState) (G : Ret) (p q : Arg) (hi : st.intOn = false)
    (hf : st.fltOn = true) (hu : st.fltUse = false) (h : st.total = G)
    (hp : ∀ x, p ≠ .float x) (hq : ∀ x, q ≠ .float x) :
    StepRelE (spFlt st p q) (genStep G p q) := by
  have hfin : finFlt st = .ok { st with fltOn := false } := by simp [finFlt, hu, pure, Except.pure]
  unfold spFlt
  simp only [hf, ↓reduceIte, fltOperands_none hp hq, hfin, bind, Except.bind]
  exact gen_stepE _ G p q hi rfl h

theorem s1_stepE (st : SpState) (G : Ret) (p q : Arg) (hi : st.intOn = true)
    (ht : st.total = .int 0) (hf : st.fltOn = true) (hu : st.fltUse = false)
    (hG : G = .int st.intTotal) (h1 : LONG_MIN ≤ st.intTotal) (h2 : st.intTotal ≤ LONG_MAX)
    (hz : st.intUse = false → st.intTotal = 0) (hp : ∀ x, p ≠ .float x) (hq : ∀ x, q ≠ .float x) :
    StepRelE (spStep st p q) (genStep G p q) := by
  unfold spStep
  simp only [hi, ↓reduceIte]
  cases hs : intStep st.intTotal p q with
  | some t' =>
    obtain ⟨a, b, rfl, rfl, rfl, r1, r2⟩ := intStep_some h1 h2 hs
    simp only [genStep, Arg.toRet, pyMulX_int, hG, bind, Except.bind, pyAddX_int, StepRelE]
    exact Or.inl ⟨rfl, ht, hf, hu, rfl, r1, r2, fun h => by cases h⟩
  | none =>
    simp only [bind, Except.bind]
    cases hiu : st.intUse
    · have hfin : finInt st = .ok { st with intOn := false } := by
        simp [finInt, hiu, pure, Except.pure]
      rw [hfin]
      exact s2_stepE _ G p q rfl hf hu (by rw [hG, ht, hz hiu]) hp hq
    · have hfin : finInt st =
          .ok { st with total := .int st.intTotal, intOn := false, intTotal := 0, intUse := false } := by
        simp [finInt, hiu, ht, pyAddX_int, bind, Except.bind, pure, Except.pure]
      rw [hfin]
      exact s2_stepE _ G p q rfl hf hu hG.symm hp hq

theorem inv_stepE {st : SpState} {G : Ret} (h : InvE st G) (p q : Arg) (hp : ∀ x, p ≠ .float x)
    (hq : ∀ x, q ≠ .float x) : StepRelE (spStep st p q) (genStep G p q) := by
  rcases h with ⟨hi, ht, hf, hu, hG, h1, h2, hz⟩ | ⟨hi, hf, hu, ht⟩ | ⟨hi, hf, ht⟩
  · exact s1_stepE st G p q hi ht hf hu hG h1 h2 hz hp hq
  · unfold spStep; simp only [hi, Bool.false_eq_true, ↓reduceIte]
    exact s2_stepE st G p q hi hf hu ht hp hq
  · unfold spStep spFlt; simp only [hi, hf, Bool.false_eq_true, ↓reduceIte]
    exact gen_stepE st G p q hi hf ht

theorem inv_finishE {st : SpState} {G : Ret} (h : InvE st G) : spFinish st = .ok G := by
  rcases h with ⟨hi, ht, hf, hu, hG, h1, h2, hz⟩ | ⟨hi, hf, hu, ht⟩ | ⟨hi, hf, ht⟩
  · cases hiu : st.intUse
    · simp [spFinish, finInt, finFlt, hi, hiu, hu, ht, hG, hz hiu, bind, Except.bind, pure,
        Except.pure]
    · simp [spFinish, finInt, finFlt, hi, hiu, hu, ht, hG, pyAddX_int, bind, Except.bind, pure,
        Except.pure]
  · simp [spFinish, finFlt, hi, hf, hu, ht, bind, Except.bind, pure, Except.pure]
  · simp [spFinish, hi, hf, ht, bind, Except.bind, pure, Except.pure]

theorem loop_eq (pe qe : Option PyExc) :
    ∀ (ps qs : List Arg) (st : SpState) (G : Ret), (∀ a ∈ ps, ∀ x, a ≠ .float x) →
      (∀ a ∈ qs, ∀ x, a ≠ .float x) → InvE st G →
      spLoop pe qe st ps qs = genLoop pe qe G ps qs := by
  intro ps
  induction ps with
  | nil =>
    intro qs st G _ _ h
    cases pe with
    | some e => simp [spLoop, genLoop]
    | none =>
      cases qs with
      | cons _ _ => simp [spLoop, genLoop]
      | nil =>
        cases qe with
        | some e => simp [spLoop, genLoop]
        | none => simp only [spLoop, genLoop]; exact inv_finishE h
  | cons p ps ih =>
    intro qs st G hps hqs h
    cases qs with
    | nil => cases qe <;> simp [spLoop, genLoop]
    | cons q qs =>
      rw [spLoop_cons, genLoop_cons]
      have hs := inv_stepE h p q (hps p (by simp)) (hqs q (by simp))
      revert hs
      cases spStep st p q <;> cases genStep G p q <;> simp only [StepRelE] <;> intro hs
      · rw [hs]
      · exact hs.elim
      · exact hs.elim
      · exact ih qs _ _ (fun a ha => hps a (by simp [ha])) (fun a ha => hqs a (by simp [ha])) hs

theorem sumprod_eq (p q : Py It) (hp : NoExactFloat p) (hq : NoExactFloat q) :
    math_sumprod p q = sumprodGeneric p q := by
  unfold math_sumprod sumprodGeneric
  cases p with
  | error e => rfl
  | ok pit =>
    cases q with
    | error e => rfl
    | ok qit =>
      simp only [bind, Except.bind]
      exact loop_eq _ _ _ _ _ _ (hp pit rfl) (hq qit rfl)
        (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, by decide, by decide, fun _ => rfl⟩)

theorem sumprodTwin_proven : SumprodTwin :=
  ⟨fun _ _ h1 h2 h3 h4 => long_add_iff h1 h2 h3 h4, sumprod_rel, sumprod_eq⟩

end PyLean.MathInt

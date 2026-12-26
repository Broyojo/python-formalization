import PyLean.MathInt.IntArg
import PyLean.MathInt.Isqrt
import PyLean.MathInt.Comb
import PyLean.MathInt.Factorial
import PyLean.MathInt.Lehmer
import PyLean.MathInt.Errors

/-!
What `gcd`, `lcm`, `isqrt`, `factorial`, `perm` and `comb` do with any objects, stated apart from
the mirror (`IntArg.lean`): `Conv` is the result of converting one object, `ConvAll` of converting
objects one after the other from the left up to the first failure, and each function is that
conversion followed by its documented value or its exact error. The conversions are total
(`conv_total`, `convAll_total`), so every call is covered.
-/

namespace PyLean.MathInt

open PyLean

section
variable {σ : Type}

/-! ## Conversions -/

/-- `Conv warn o s r s'`: converting `o` to an int in state `s` ends in state `s'` with the int or
the exception `r`. An `int`, of a subclass or not, is its value and runs nothing; an object with no
`__index__` is a `TypeError` naming its type (cut to 200 bytes); otherwise `__index__` is called
once: what it raises is raised, what is no int is a `TypeError` naming both types, and an instance
of a strict subclass of `int` is its value after a `DeprecationWarning`, which may be raised. -/
inductive Conv (warn : Warn σ) : IntArg σ → σ → Py Int → σ → Prop
  | int (n : Int) (s : σ) : Conv warn (.int n) s (.ok n) s
  | sub (fq : String) (n : Int) (s : σ) : Conv warn (.sub fq n) s (.ok n) s
  | none (s : σ) :
      Conv warn .none s (.error (.typeError "'NoneType' object cannot be interpreted as an integer")) s
  | noIndex (ty : String) (s : σ) : Conv warn (.noIndex ty) s
      (.error (.typeError s!"'{tpNameCut 200 ty}' object cannot be interpreted as an integer")) s
  | raises {fq : String} {f : Eff σ IdxRet} {s s' : σ} {e : PyExc} (h : f s = (.error e, s')) :
      Conv warn (.index fq f) s (.error e) s'
  | retInt {fq : String} {f : Eff σ IdxRet} {s s' : σ} {n : Int} (h : f s = (.ok (.int n), s')) :
      Conv warn (.index fq f) s (.ok n) s'
  | retOther {fq t : String} {f : Eff σ IdxRet} {s s' : σ} (h : f s = (.ok (.other t), s')) :
      Conv warn (.index fq f) s (.error (.typeError s!"{fq}.__index__() must return an int, not {t}")) s'
  | retSub {fq t : String} {f : Eff σ IdxRet} {s s1 s' : σ} {n : Int} (h : f s = (.ok (.sub t n), s1))
      (hw : warn s!"{fq}.__index__() must return an int, not {t}.  The ability to return an instance of a strict subclass of int is deprecated, and may be removed in a future version of Python." s1 = (.ok (), s')) :
      Conv warn (.index fq f) s (.ok n) s'
  | retSubRaises {fq t : String} {f : Eff σ IdxRet} {s s1 s' : σ} {n : Int} {e : PyExc}
      (h : f s = (.ok (.sub t n), s1))
      (hw : warn s!"{fq}.__index__() must return an int, not {t}.  The ability to return an instance of a strict subclass of int is deprecated, and may be removed in a future version of Python." s1 = (.error e, s')) :
      Conv warn (.index fq f) s (.error e) s'

/-- `ConvAll warn args s r s'`: `args` are converted one after the other from the left, each in the
state the one before left. The first failure is the result and nothing after it is converted;
otherwise the result is all the ints. -/
inductive ConvAll (warn : Warn σ) : List (IntArg σ) → σ → Py (List Int) → σ → Prop
  | nil (s : σ) : ConvAll warn [] s (.ok []) s
  | fail {a : IntArg σ} {rest : List (IntArg σ)} {s s' : σ} {e : PyExc} (h : Conv warn a s (.error e) s') :
      ConvAll warn (a :: rest) s (.error e) s'
  | later {a : IntArg σ} {rest : List (IntArg σ)} {s s1 s' : σ} {n : Int} {e : PyExc}
      (h : Conv warn a s (.ok n) s1) (hr : ConvAll warn rest s1 (.error e) s') :
      ConvAll warn (a :: rest) s (.error e) s'
  | ok {a : IntArg σ} {rest : List (IntArg σ)} {s s1 s' : σ} {n : Int} {ns : List Int}
      (h : Conv warn a s (.ok n) s1) (hr : ConvAll warn rest s1 (.ok ns) s') :
      ConvAll warn (a :: rest) s (.ok (n :: ns)) s'

theorem eff_pure (a : α) (s : σ) : (pure a : Eff σ α) s = (.ok a, s) := rfl
theorem eff_lift (x : Py α) (s : σ) : (Eff.lift x : Eff σ α) s = (x, s) := rfl
theorem eff_throw (e : PyExc) (s : σ) : (Eff.throw e : Eff σ α) s = (.error e, s) := rfl
theorem eff_bind_ok {m : Eff σ α} {f : α → Eff σ β} {s s' : σ} {a : α} (h : m s = (.ok a, s')) :
    (m >>= f) s = f a s' := by show (match m s with | (.ok a, s') => f a s' | (.error e, s') => (.error e, s')) = _; rw [h]
theorem eff_bind_err {m : Eff σ α} {f : α → Eff σ β} {s s' : σ} {e : PyExc} (h : m s = (.error e, s')) :
    (m >>= f) s = (.error e, s') := by
  show (match m s with | (.ok a, s') => f a s' | (.error e, s') => (.error e, s')) = _; rw [h]

theorem conv_total (warn : Warn σ) (a : IntArg σ) (s : σ) : ∃ r s', Conv warn a s r s' := by
  cases a with
  | none => exact ⟨_, _, .none s⟩
  | int n => exact ⟨_, _, .int n s⟩
  | sub fq n => exact ⟨_, _, .sub fq n s⟩
  | noIndex ty => exact ⟨_, _, .noIndex ty s⟩
  | index fq f =>
    rcases h : f s with ⟨e | (n | ⟨t, n⟩ | t), s1⟩
    · exact ⟨_, _, .raises h⟩
    · exact ⟨_, _, .retInt h⟩
    · rcases hw : warn s!"{fq}.__index__() must return an int, not {t}.  The ability to return an instance of a strict subclass of int is deprecated, and may be removed in a future version of Python." s1 with ⟨e | ⟨⟩, s2⟩
      · exact ⟨_, _, .retSubRaises h hw⟩
      · exact ⟨_, _, .retSub h hw⟩
    · exact ⟨_, _, .retOther h⟩

theorem convAll_total (warn : Warn σ) : ∀ (args : List (IntArg σ)) (s : σ), ∃ r s', ConvAll warn args s r s'
  | [], s => ⟨_, _, .nil s⟩
  | a :: rest, s => by
    obtain ⟨r, s1, h⟩ := conv_total warn a s
    rcases r with e | n
    · exact ⟨_, _, .fail h⟩
    · obtain ⟨r2, s2, h2⟩ := convAll_total warn rest s1
      rcases r2 with e | ns
      · exact ⟨_, _, .later h h2⟩
      · exact ⟨_, _, .ok h h2⟩

/-- `_PyNumber_Index` follows `Conv`; the object it gives has the value. -/
theorem pyIndexRaw_conv {warn : Warn σ} {a : IntArg σ} {s s' : σ} {r : Py Int} (h : Conv warn a s r s') :
    match r with
    | .error e => pyIndexRaw warn a s = (.error e, s')
    | .ok n => ∃ o : IntObj, o.val = n ∧ pyIndexRaw warn a s = (.ok o, s') := by
  cases h with
  | int n => exact ⟨.exact n, rfl, rfl⟩
  | sub fq n => exact ⟨.sub fq n, rfl, rfl⟩
  | none =>
    show (Except.error (PyExc.typeError (notIntegerMsg "NoneType")), s) = _
    rw [show notIntegerMsg "NoneType" = "'NoneType' object cannot be interpreted as an integer" by decide +kernel]
  | noIndex ty => rfl
  | raises h => exact eff_bind_err h
  | retInt h => exact ⟨.exact _, rfl, eff_bind_ok h⟩
  | retOther h => exact eff_bind_ok h
  | @retSub fq t f s s1 s' n h hw =>
    exact ⟨.sub t n, rfl, (eff_bind_ok h).trans (eff_bind_ok (m := warn (subIndexMsg fq t)) hw)⟩
  | @retSubRaises fq t f s s1 s' n e h hw =>
    exact (eff_bind_ok h).trans (eff_bind_err (m := warn (subIndexMsg fq t)) hw)

theorem pyIndex_err {warn : Warn σ} {a : IntArg σ} {s s' : σ} {e : PyExc} (h : Conv warn a s (.error e) s') :
    pyIndex warn a s = (.error e, s') := eff_bind_err (pyIndexRaw_conv h)

/-- `PyNumber_Index` gives an exact int. -/
theorem pyIndex_ok {warn : Warn σ} {a : IntArg σ} {s s' : σ} {n : Int} (h : Conv warn a s (.ok n) s') :
    pyIndex warn a s = (.ok (.exact n), s') := by
  obtain ⟨o, ho, hr⟩ := pyIndexRaw_conv h
  refine (eff_bind_ok hr).trans ?_
  cases o <;> (cases ho; rfl)

/-! ## `gcd` and `lcm` -/

theorem gcdLoopO_spec {warn : Warn σ} : ∀ (args : List (IntArg σ)) (g : Nat) (s s' : σ) (r : Py (List Int)),
    ConvAll warn args s r s' →
    gcdLoopO warn (.exact g) args s =
      (r.map (fun ns => .exact (ns.foldl (fun g a => Nat.gcd g a.natAbs) g : Nat)), s')
  | [], g, s, s', r, h => by cases h; rfl
  | a :: rest, g, s, s', r, h => by
    have go : ∀ n s1, Conv warn a s (.ok n) s1 →
        gcdLoopO warn (.exact g) (a :: rest) s = gcdLoopO warn (.exact (Nat.gcd g n.natAbs : Nat)) rest s1 := by
      intro n s1 hc
      obtain ⟨o, ho, hr⟩ := pyIndexRaw_conv hc
      refine (eff_bind_ok hr).trans ?_
      by_cases h1 : (g : Int) = 1
      · have : g = 1 := by omega
        subst this
        simp [IntObj.val]
      · simp only [IntObj.val, h1, ↓reduceIte]
        refine (eff_bind_ok (a := Int.gcd g o.val) (s' := s1) ?_).trans ?_
        · rw [eff_lift, pyLongGCD_eq]; rfl
        · have ho' : o.val = n := ho
          rw [ho']; rfl
    cases h with
    | fail h => exact eff_bind_err (pyIndexRaw_conv h)
    | later h hr => rw [go _ _ h, gcdLoopO_spec rest _ _ _ _ hr]; rfl
    | ok h hr => rw [go _ _ h, gcdLoopO_spec rest _ _ _ _ hr]; rfl

theorem pyLongGCD_natAbs (a : Int) (b : Int) : pyLongGCD a b = .ok (Nat.gcd a.natAbs b.natAbs) := pyLongGCD_eq a b

/-- The loop from a first value that may be negative, with at least one argument left. -/
theorem gcdLoopO_first {warn : Warn σ} (m : Int) (b : IntArg σ) (rest : List (IntArg σ)) (s s' : σ)
    (r : Py (List Int)) (h : ConvAll warn (b :: rest) s r s') :
    gcdLoopO warn (.exact m) (b :: rest) s =
      (r.map (fun ns => .exact (ns.foldl (fun g a => Nat.gcd g a.natAbs) m.natAbs : Nat)), s') := by
  by_cases h1 : m = 1
  · subst h1; exact gcdLoopO_spec (b :: rest) 1 s s' r h
  have go : ∀ n s1, Conv warn b s (.ok n) s1 →
      gcdLoopO warn (.exact m) (b :: rest) s = gcdLoopO warn (.exact (Nat.gcd m.natAbs n.natAbs : Nat)) rest s1 := by
    intro n s1 hc
    obtain ⟨o, ho, hr⟩ := pyIndexRaw_conv hc
    refine (eff_bind_ok hr).trans ?_
    simp only [IntObj.val, h1, ↓reduceIte]
    refine (eff_bind_ok (a := Int.gcd m o.val) (s' := s1) ?_).trans ?_
    · rw [eff_lift, pyLongGCD_eq]; rfl
    · have ho' : o.val = n := ho
      rw [ho']; rfl
  cases h with
  | fail h => exact eff_bind_err (pyIndexRaw_conv h)
  | later h hr => rw [go _ _ h, gcdLoopO_spec rest _ _ _ _ hr]; rfl
  | ok h hr => rw [go _ _ h, gcdLoopO_spec rest _ _ _ _ hr]; rfl

theorem gcdObj_loop {warn : Warn σ} (a : IntArg σ) (rest : List (IntArg σ)) (s s' : σ) (r : Py (List Int))
    (h : ConvAll warn (a :: rest) s r s') :
    ((do let res ← pyIndex warn a
         if rest.length = 0 then pure (pyAbs res) else gcdLoopO warn res rest) : Eff σ IntObj) s =
      (r.map (fun ns => .exact (listGcd ns : Nat)), s') := by
  cases h with
  | fail h => exact eff_bind_err (pyIndex_err h)
  | later h hr =>
    refine (eff_bind_ok (pyIndex_ok h)).trans ?_
    cases rest with
    | nil => cases hr
    | cons b rest => simp only [List.length_cons, Nat.add_eq_zero_iff, Nat.succ_ne_self, and_false, ↓reduceIte]; rw [gcdLoopO_first _ _ _ _ _ _ hr]; rfl
  | @ok _ _ _ _ _ n ns h hr =>
    refine (eff_bind_ok (pyIndex_ok h)).trans ?_
    cases rest with
    | nil =>
      cases hr
      simp only [List.length_nil, ↓reduceIte, eff_pure, pyAbs, IntObj.val, Except.map, listGcd, List.foldl_cons,
        List.foldl_nil, Nat.gcd_zero_left]
    | cons b rest =>
      simp only [List.length_cons, Nat.add_eq_zero_iff, Nat.succ_ne_self, and_false, ↓reduceIte]
      rw [gcdLoopO_first _ _ _ _ _ _ hr]
      simp only [Except.map, listGcd, List.foldl_cons, Nat.gcd_zero_left]

/-- `gcd(*args)` for any objects, any number of them: they are converted one at a time from the
left, all of them (also once the result can only be 1), and the first failure is the call's; then
the result is an exact `int`, the greatest common divisor of the converted ints (`listGcd`: `gcd()`
is 0, `gcd(a)` is `abs(a)`). Every call converts (`ConvAll` is total), so this is every call. -/
def GcdIs (f : (σ : Type) → Warn σ → List (IntArg σ) → Eff σ IntObj) : Prop :=
  ∀ (σ : Type) (warn : Warn σ) (args : List (IntArg σ)) (s : σ),
    (∃ r s', ConvAll warn args s r s') ∧
    ∀ r s', ConvAll warn args s r s' →
      f σ warn args s = (r.map (fun ns => .exact (listGcd ns : Nat)), s')

/-- `math_integer_gcd_impl` is that function. -/
def GcdObjects : Prop := GcdIs fun _ => gcdObj

theorem gcdObjects_proven : GcdObjects := by
  intro σ warn args s
  refine ⟨convAll_total warn args s, fun r s' h => ?_⟩
  show gcdObj warn args s = _
  unfold gcdObj
  split
  · rename_i a b
    cases h with
    | fail h => cases h
    | later h hr =>
      cases hr with
      | fail h => cases h
      | later _ hr => cases hr
    | ok h hr =>
      cases h
      cases hr with
      | ok h hr =>
        cases h; cases hr
        refine (eff_bind_ok (a := Int.gcd a b) (s' := s) (by rw [eff_lift, pyLongGCD_eq])).trans ?_
        simp only [eff_pure, Except.map, listGcd, List.foldl_cons, List.foldl_nil, Nat.gcd_zero_left]
        rfl
  · cases h; rfl
  · exact gcdObj_loop _ _ _ _ _ h

/-- `lcm` of a list of ints, as the docs define it: `lcm()` is 1. -/
def listLcm (xs : List Int) : Nat := xs.foldl (fun l a => Nat.lcm l a.natAbs) 1

theorem lcmLoopO_spec {warn : Warn σ} : ∀ (args : List (IntArg σ)) (m : Int) (s s' : σ) (r : Py (List Int)),
    (args = [] → 0 ≤ m) → ConvAll warn args s r s' →
    lcmLoopO warn (.exact m) args s =
      (r.map (fun ns => .exact (ns.foldl (fun l a => Nat.lcm l a.natAbs) m.natAbs : Nat)), s')
  | [], m, s, s', r, hm, h => by
    cases h
    have := hm rfl
    simp only [lcmLoopO, eff_pure, Except.map, List.foldl_nil]
    rw [Int.natAbs_of_nonneg this]
  | a :: rest, m, s, s', r, _, h => by
    have go : ∀ n s1, Conv warn a s (.ok n) s1 →
        lcmLoopO warn (.exact m) (a :: rest) s = lcmLoopO warn (.exact (Nat.lcm m.natAbs n.natAbs : Nat)) rest s1 := by
      intro n s1 hc
      refine (eff_bind_ok (pyIndex_ok hc)).trans ?_
      by_cases h1 : m = 0
      · subst h1; simp [IntObj.val]
      · simp only [IntObj.val, h1, ↓reduceIte]
        exact eff_bind_ok (a := ((Nat.lcm m.natAbs n.natAbs : Nat) : Int)) (s' := s1) (by rw [eff_lift, longLcm_eq])
    cases h with
    | fail h => exact eff_bind_err (pyIndex_err h)
    | later h hr => rw [go _ _ h, lcmLoopO_spec rest _ _ _ _ (fun _ => by omega) hr]; rfl
    | ok h hr => rw [go _ _ h, lcmLoopO_spec rest _ _ _ _ (fun _ => by omega) hr]; rfl

/-- `lcm(*args)` for any objects, any number of them: they are converted one at a time from the
left, all of them (also once the result can only be 0), and the first failure is the call's; then
the result is an exact `int`, the least common multiple of the converted ints (`listLcm`: `lcm()`
is 1, `lcm(a)` is `abs(a)`, 0 when one of them is 0). -/
def LcmIs (f : (σ : Type) → Warn σ → List (IntArg σ) → Eff σ IntObj) : Prop :=
  ∀ (σ : Type) (warn : Warn σ) (args : List (IntArg σ)) (s : σ),
    (∃ r s', ConvAll warn args s r s') ∧
    ∀ r s', ConvAll warn args s r s' →
      f σ warn args s = (r.map (fun ns => .exact (listLcm ns : Nat)), s')

/-- `math_integer_lcm_impl` is that function. -/
def LcmObjects : Prop := LcmIs fun _ => lcmObj

theorem lcmObjects_proven : LcmObjects := by
  intro σ warn args s
  refine ⟨convAll_total warn args s, fun r s' h => ?_⟩
  cases args with
  | nil => cases h; rfl
  | cons a rest =>
    cases h with
    | fail h => exact eff_bind_err (pyIndex_err h)
    | later h hr =>
      refine (eff_bind_ok (pyIndex_ok h)).trans ?_
      cases rest with
      | nil => cases hr
      | cons b rest =>
        simp only [List.length_cons, Nat.add_eq_zero_iff, Nat.succ_ne_self, and_false, ↓reduceIte]
        rw [lcmLoopO_spec _ _ _ _ _ (by simp) hr]; rfl
    | ok h hr =>
      refine (eff_bind_ok (pyIndex_ok h)).trans ?_
      cases rest with
      | nil =>
        cases hr
        simp only [List.length_nil, ↓reduceIte, eff_pure, pyAbs, IntObj.val, Except.map, listLcm, List.foldl_cons,
          List.foldl_nil, Nat.lcm_one_left]
      | cons b rest =>
        simp only [List.length_cons, Nat.add_eq_zero_iff, Nat.succ_ne_self, and_false, ↓reduceIte]
        rw [lcmLoopO_spec _ _ _ _ _ (by simp) hr]
        simp only [Except.map, listLcm, List.foldl_cons, Nat.lcm_one_left]

/-! ## `isqrt` and `factorial` -/

/-- `isqrt(n)` for any object: a failed conversion is the call's failure; a converted int below 0 is
`ValueError('isqrt() argument must be nonnegative')`; for any other the result is the exact `int`
`r` with `r*r <= n < (r+1)*(r+1)`. -/
def IsqrtIs (f : (σ : Type) → Warn σ → IntArg σ → Eff σ IntObj) : Prop :=
  ∀ (σ : Type) (warn : Warn σ) (n : IntArg σ) (s : σ),
    (∃ r s', Conv warn n s r s') ∧
    (∀ e s', Conv warn n s (.error e) s' → f σ warn n s = (.error e, s')) ∧
    (∀ v s', Conv warn n s (.ok v) s' →
      (v < 0 → f σ warn n s = (.error (.valueError "isqrt() argument must be nonnegative"), s')) ∧
      (0 ≤ v → ∃ r : Nat, f σ warn n s = (.ok (.exact r), s') ∧
        (r : Int) * r ≤ v ∧ v < ((r : Int) + 1) * (r + 1)))

/-- `math_integer_isqrt` is that function. -/
def IsqrtObjects : Prop := IsqrtIs fun _ => isqrtObj

theorem isqrtObjects_proven : IsqrtObjects := by
  intro σ warn n s
  refine ⟨conv_total warn n s, fun e s' h => eff_bind_err (pyIndexRaw_conv h), fun v s' h => ?_⟩
  show (v < 0 → isqrtObj warn n s = _) ∧ (0 ≤ v → ∃ r : Nat, isqrtObj warn n s = _ ∧ _ ∧ _)
  obtain ⟨o, ho, hr⟩ := pyIndexRaw_conv h
  have ho' : o.val = v := ho
  have hb : isqrtObj warn n s = ((do let r ← Eff.lift (isqrt v); pure (.exact r)) : Eff σ IntObj) s' := by
    rw [← ho']; exact eff_bind_ok hr
  rw [hb]
  constructor
  · intro hv
    exact eff_bind_err (by rw [eff_lift]; simp [isqrt, hv])
  · intro hv
    obtain ⟨m, rfl⟩ : ∃ m : Nat, v = m := ⟨v.toNat, by omega⟩
    obtain ⟨r, h1, h2, h3⟩ := isqrtFloorSqrt_proven m
    exact ⟨r, eff_bind_ok (by rw [eff_lift, h1]), by exact_mod_cast h2, by exact_mod_cast h3⟩

/-- The documented outcome of `n!` for an int `n`, with the error texts: negative first, then too
large for a C `long`. -/
def factorialOutcome (v : Int) : Py IntObj :=
  if v < 0 then .error (.valueError "factorial() not defined for negative values")
  else if v > 9223372036854775807 then
    .error (.overflowError "factorial() argument should not exceed 9223372036854775807")
  else .ok (.exact (fact v.toNat))

/-- `factorial(n)` for any object: a failed conversion is the call's failure, else the outcome for
the converted int. An int below `LONG_MIN` is negative, not too large. -/
def FactorialIs (f : (σ : Type) → Warn σ → IntArg σ → Eff σ IntObj) : Prop :=
  ∀ (σ : Type) (warn : Warn σ) (n : IntArg σ) (s : σ),
    (∃ r s', Conv warn n s r s') ∧
    ∀ r s', Conv warn n s r s' → f σ warn n s = (r.bind factorialOutcome, s')

/-- `math_integer_factorial` is that function. -/
def FactorialObjects : Prop := FactorialIs fun _ => factorialObj

theorem factorialTail_eq (v : Int) (h0 : 0 ≤ v) (h1 : v ≤ llongMax) :
    factorialTail v.toNat = .ok (fact v.toNat) := by
  have h := (factorialExact_proven v h0 h1).1
  rw [← h]
  unfold factorial factorialTail
  simp only [show ¬ v > (llongMax : Int) by omega, show ¬ v < 0 by omega, ↓reduceIte]

theorem factorialObj_conv {warn : Warn σ} {n : IntArg σ} {s s' : σ} {r : Py Int} (h : Conv warn n s r s') :
    factorialObj warn n s = (r.bind factorialOutcome, s') := by
  have hL : (llongMax : Int) = 9223372036854775807 := by decide
  rcases r with e | v
  · exact eff_bind_err (eff_bind_err (pyIndexRaw_conv h))
  · obtain ⟨o, ho, hr⟩ := pyIndexRaw_conv h
    have ho' : o.val = v := ho
    simp only [Except.bind, factorialOutcome]
    by_cases hb : v > (llongMax : Int)
    · have ha : asLongAndOverflow warn n s = (.ok (-1, 1), s') := by
        refine (eff_bind_ok hr).trans ?_
        rw [ho', ite_eq_left hb]; rfl
      refine (eff_bind_ok ha).trans ?_
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      rfl
    · by_cases hs : v < longMin
      · have ha : asLongAndOverflow warn n s = (.ok (-1, -1), s') := by
          refine (eff_bind_ok hr).trans ?_
          rw [ho', ite_eq_right hb, ite_eq_left hs]; rfl
        refine (eff_bind_ok ha).trans ?_
        have : v < 0 := by unfold longMin at hs; omega
        rw [ite_eq_left this]
        rfl
      · have ha : asLongAndOverflow warn n s = (.ok (v, 0), s') := by
          refine (eff_bind_ok hr).trans ?_
          rw [ho', ite_eq_right hb, ite_eq_right hs]; rfl
        refine (eff_bind_ok ha).trans ?_
        by_cases hn : v < 0
        · simp only [show ¬ ((0 : Int) = 1) by decide, hn, or_true, ↓reduceIte]; rfl
        · simp only [show ¬ ((0 : Int) = 1) by decide, show ¬ ((0 : Int) = -1) by decide, hn, or_false, ↓reduceIte]
          rw [ite_eq_right (by omega)]
          exact eff_bind_ok (by rw [eff_lift, factorialTail_eq v (by omega) (by omega)])

theorem factorialObjects_proven : FactorialObjects :=
  fun _ warn n s => ⟨conv_total warn n s, fun _ _ h => factorialObj_conv h⟩

/-! ## `perm` and `comb` -/

/-- The documented outcome of `perm(n, k)` for two ints, with the error texts in order: `n`
negative, `k` negative, 0 when `k > n`, `k` too large, `n! / (n - k)!`. -/
def permOutcome (n k : Int) : Py IntObj :=
  if n < 0 then .error (.valueError "n must be a non-negative integer")
  else if k < 0 then .error (.valueError "k must be a non-negative integer")
  else if k > n then .ok (.exact 0)
  else if k > 9223372036854775807 then
    .error (.overflowError "k must not exceed 9223372036854775807")
  else .ok (.exact (fact n.toNat / fact (n - k).toNat : Nat))

/-- The documented outcome of `comb(n, k)` for two ints, with the error texts in order: `n`
negative, `k` negative, 0 when `k > n`, the smaller of `k` and `n - k` too large,
`n! / (k! * (n - k)!)`. -/
def combOutcome (n k : Int) : Py IntObj :=
  if n < 0 then .error (.valueError "n must be a non-negative integer")
  else if k < 0 then .error (.valueError "k must be a non-negative integer")
  else if k > n then .ok (.exact 0)
  else if min (n - k) k > 9223372036854775807 then
    .error (.overflowError "min(n - k, k) must not exceed 9223372036854775807")
  else .ok (.exact (fact n.toNat / (fact k.toNat * fact (n - k).toNat) : Nat))

/-- Two converted arguments and what follows them: the outcome `f` for the two ints. -/
def onTwo (f : Int → Int → Py IntObj) : Py (List Int) → Py IntObj
  | .error e => .error e
  | .ok [n, k] => f n k
  | .ok _ => .error .modelFuel

/-- `perm(n, k)` for any objects: with `k` None (the default), it is `factorial(n)`, its errors
included; otherwise `n` is converted, then `k`, before anything is checked, and the first failure is
the call's; then the outcome for the two ints. The result is an exact `int`. -/
def PermIs (f : (σ : Type) → Warn σ → IntArg σ → IntArg σ → Eff σ IntObj) : Prop :=
  ∀ (σ : Type) (warn : Warn σ) (n : IntArg σ) (s : σ),
    (∀ r s', Conv warn n s r s' → f σ warn n .none s = (r.bind factorialOutcome, s')) ∧
    ∀ k : IntArg σ, k ≠ .none →
      (∃ r s', ConvAll warn [n, k] s r s') ∧
      ∀ r s', ConvAll warn [n, k] s r s' → f σ warn n k s = (onTwo permOutcome r, s')

/-- `math_integer_perm_impl` is that function. -/
def PermObjects : Prop := PermIs fun _ => permObj

/-- `comb(n, k)` for any objects: `n` is converted, then `k` (`None` is no int), before anything is
checked, and the first failure is the call's; then the outcome for the two ints. The result is an
exact `int`. -/
def CombIs (f : (σ : Type) → Warn σ → IntArg σ → IntArg σ → Eff σ IntObj) : Prop :=
  ∀ (σ : Type) (warn : Warn σ) (n k : IntArg σ) (s : σ),
    (∃ r s', ConvAll warn [n, k] s r s') ∧
    ∀ r s', ConvAll warn [n, k] s r s' → f σ warn n k s = (onTwo combOutcome r, s')

/-- `math_integer_comb_impl` is that function. -/
def CombObjects : Prop := CombIs fun _ => combObj

theorem fact_ratio_one (n : Nat) (h : 1 ≤ n) : fact n / fact (n - 1) = n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [fact_succ, Nat.add_sub_cancel, Nat.mul_div_cancel _ (fact_pos m)]

/-- The body of `perm` after the conversions. -/
theorem perm_tail (n k : Int) (s : σ) :
    ((do let r ← Eff.lift (perm n (some k))
         pure (if n < k then .exact r else permCombRet (.exact n) k r)) : Eff σ IntObj) s = (permOutcome n k, s) := by
  have hL : (llongMax : Int) = 9223372036854775807 := by decide
  unfold permOutcome
  by_cases h1 : n < 0
  · rw [ite_eq_left h1]; exact eff_bind_err (by rw [eff_lift]; simp [perm, h1])
  rw [ite_eq_right h1]
  by_cases h2 : k < 0
  · rw [ite_eq_left h2]; exact eff_bind_err (by rw [eff_lift]; simp [perm, h1, h2])
  rw [ite_eq_right h2]
  by_cases h3 : k > n
  · rw [ite_eq_left h3]
    refine (eff_bind_ok (a := 0) (s' := s) (by rw [eff_lift, (combPermZeroAbove_proven n k (by omega) h3).2])).trans ?_
    rw [ite_eq_left h3]; rfl
  rw [ite_eq_right h3]
  by_cases h4 : k > 9223372036854775807
  · rw [ite_eq_left h4]
    exact eff_bind_err (by
      rw [eff_lift]
      simp only [perm, h1, h2, show ¬ n < k by omega, show k > (llongMax : Int) by omega, ↓reduceIte]
      rfl)
  rw [ite_eq_right h4]
  refine (eff_bind_ok (s' := s) (by rw [eff_lift, (permFormula_proven n k (by omega) (by omega)).1 (by omega)])).trans ?_
  rw [ite_eq_right (by omega), eff_pure]
  unfold permCombRet
  split
  · rename_i hk
    subst hk
    have := fact_ratio_one n.toNat (by omega)
    rw [show (n - 1).toNat = n.toNat - 1 by omega, this]
    congr 3; omega
  · rfl

/-- The body of `comb` after the conversions. -/
theorem comb_tail (n k : Int) (s : σ) :
    ((do let r ← Eff.lift (comb n k)
         pure (if n < k then .exact r else permCombRet (.exact n) (min k (n - k)) r)) : Eff σ IntObj) s =
      (combOutcome n k, s) := by
  have hL : (llongMax : Int) = 9223372036854775807 := by decide
  unfold combOutcome
  by_cases h1 : n < 0
  · rw [ite_eq_left h1]; exact eff_bind_err (by rw [eff_lift]; simp [comb, h1])
  rw [ite_eq_right h1]
  by_cases h2 : k < 0
  · rw [ite_eq_left h2]; exact eff_bind_err (by rw [eff_lift]; simp [comb, h1, h2])
  rw [ite_eq_right h2]
  by_cases h3 : k > n
  · rw [ite_eq_left h3]
    refine (eff_bind_ok (a := 0) (s' := s) (by rw [eff_lift, (combPermZeroAbove_proven n k (by omega) h3).1])).trans ?_
    rw [ite_eq_left h3]; rfl
  rw [ite_eq_right h3]
  by_cases h4 : min (n - k) k > 9223372036854775807
  · rw [ite_eq_left h4]
    refine eff_bind_err ?_
    rw [eff_lift]
    have hk : (if n - k < k then n - k else k) > (llongMax : Int) := by split <;> omega
    simp only [comb, h1, h2, show ¬ n ≤ (llongMax : Int) by omega, show ¬ n - k < 0 by omega, hk, ↓reduceIte]
    rfl
  rw [ite_eq_right h4]
  refine (eff_bind_ok (s' := s) (by rw [eff_lift, (combFormula_proven n k (by omega) (by omega)).1 (by omega)])).trans ?_
  rw [ite_eq_right (by omega), eff_pure]
  unfold permCombRet
  split
  · rename_i hk
    have key : fact n.toNat / (fact k.toNat * fact (n - k).toNat) = n.toNat := by
      have hr := fact_ratio_one n.toNat (by omega)
      have f1 : fact 1 = 1 := rfl
      by_cases hk1 : k = 1
      · subst hk1
        rw [show (n - 1).toNat = n.toNat - 1 by omega, show (1 : Int).toNat = 1 from rfl, f1, Nat.one_mul, hr]
      · rw [show (n - k).toNat = 1 by omega, show k.toNat = n.toNat - 1 by omega, f1, Nat.mul_one, hr]
    rw [key]
    congr 3; omega
  · rfl

/-- Two conversions, then a body: the shape of `perm` and `comb`. -/
theorem two_conv {warn : Warn σ} {n k : IntArg σ} {s s' : σ} {r : Py (List Int)} (body : IntObj → IntObj → Eff σ IntObj)
    (f : Int → Int → Py IntObj) (hb : ∀ (a b : Int) (s : σ), body (.exact a) (.exact b) s = (f a b, s))
    (h : ConvAll warn [n, k] s r s') :
    ((do let n ← pyIndex warn n
         let k ← pyIndex warn k
         body n k) : Eff σ IntObj) s = (onTwo f r, s') := by
  cases h with
  | fail h => exact eff_bind_err (pyIndex_err h)
  | later h hr =>
    refine (eff_bind_ok (pyIndex_ok h)).trans ?_
    cases hr with
    | fail h => exact eff_bind_err (pyIndex_err h)
    | later _ hr => cases hr
  | ok h hr =>
    refine (eff_bind_ok (pyIndex_ok h)).trans ?_
    cases hr with
    | ok h hr =>
      cases hr
      exact (eff_bind_ok (pyIndex_ok h)).trans (hb _ _ _)

theorem permObjects_proven : PermObjects := by
  intro σ warn n s
  refine ⟨fun r s' h => factorialObj_conv h, fun k hk => ⟨convAll_total warn _ s, fun r s' h => ?_⟩⟩
  have := two_conv (fun n k => do
    let r ← Eff.lift (perm n.val (some k.val))
    pure (if n.val < k.val then .exact r else permCombRet n k.val r)) permOutcome perm_tail h
  cases k with
  | none => exact absurd rfl hk
  | _ => exact this

theorem combObjects_proven : CombObjects := by
  intro σ warn n k s
  exact ⟨convAll_total warn _ s, fun r s' h => two_conv _ combOutcome comb_tail h⟩

/-! ## Nothing else satisfies the statements -/

theorem GcdIs.unique {f} (h : GcdIs f) (warn : Warn σ) (args : List (IntArg σ)) (s : σ) :
    f σ warn args s = gcdObj warn args s := by
  obtain ⟨r, s', hc⟩ := (h σ warn args s).1
  rw [(h σ warn args s).2 r s' hc]
  exact ((gcdObjects_proven σ warn args s).2 r s' hc).symm

theorem LcmIs.unique {f} (h : LcmIs f) (warn : Warn σ) (args : List (IntArg σ)) (s : σ) :
    f σ warn args s = lcmObj warn args s := by
  obtain ⟨r, s', hc⟩ := (h σ warn args s).1
  rw [(h σ warn args s).2 r s' hc]
  exact ((lcmObjects_proven σ warn args s).2 r s' hc).symm

theorem sqrt_unique {v : Int} {a b : Nat} (h1 : (a : Int) * a ≤ v) (h2 : v < ((a : Int) + 1) * (a + 1))
    (h3 : (b : Int) * b ≤ v) (h4 : v < ((b : Int) + 1) * (b + 1)) : a = b := by
  have k1 : a * a < (b + 1) * (b + 1) := by exact_mod_cast Int.lt_of_le_of_lt h1 h4
  have k2 : b * b < (a + 1) * (a + 1) := by exact_mod_cast Int.lt_of_le_of_lt h3 h2
  rcases Nat.lt_trichotomy a b with h | h | h
  · have := Nat.mul_self_le_mul_self (show a + 1 ≤ b by omega); omega
  · exact h
  · have := Nat.mul_self_le_mul_self (show b + 1 ≤ a by omega); omega

theorem IsqrtIs.unique {f} (h : IsqrtIs f) (warn : Warn σ) (n : IntArg σ) (s : σ) :
    f σ warn n s = isqrtObj warn n s := by
  obtain ⟨⟨r, s', hc⟩, he, hv⟩ := h σ warn n s
  obtain ⟨-, he', hv'⟩ := isqrtObjects_proven σ warn n s
  rcases r with e | v
  · rw [he _ _ hc]; exact (he' _ _ hc).symm
  · by_cases h0 : v < 0
    · rw [(hv _ _ hc).1 h0]; exact ((hv' _ _ hc).1 h0).symm
    · obtain ⟨a, a1, a2, a3⟩ := (hv _ _ hc).2 (by omega)
      obtain ⟨b, b1, b2, b3⟩ := (hv' _ _ hc).2 (by omega)
      rw [a1, sqrt_unique a2 a3 b2 b3]; exact b1.symm

theorem FactorialIs.unique {f} (h : FactorialIs f) (warn : Warn σ) (n : IntArg σ) (s : σ) :
    f σ warn n s = factorialObj warn n s := by
  obtain ⟨r, s', hc⟩ := (h σ warn n s).1
  rw [(h σ warn n s).2 r s' hc]
  exact ((factorialObjects_proven σ warn n s).2 r s' hc).symm

theorem PermIs.unique {f} (h : PermIs f) (warn : Warn σ) (n k : IntArg σ) (s : σ) :
    f σ warn n k s = permObj warn n k s := by
  by_cases hk : k = .none
  · subst hk
    obtain ⟨r, s', hc⟩ := conv_total warn n s
    rw [(h σ warn n s).1 r s' hc]
    exact ((permObjects_proven σ warn n s).1 r s' hc).symm
  · obtain ⟨⟨r, s', hc⟩, h2⟩ := (h σ warn n s).2 k hk
    rw [h2 r s' hc]
    exact (((permObjects_proven σ warn n s).2 k hk).2 r s' hc).symm

theorem CombIs.unique {f} (h : CombIs f) (warn : Warn σ) (n k : IntArg σ) (s : σ) :
    f σ warn n k s = combObj warn n k s := by
  obtain ⟨r, s', hc⟩ := (h σ warn n k s).1
  rw [(h σ warn n k s).2 r s' hc]
  exact ((combObjects_proven σ warn n k s).2 r s' hc).symm

end

end PyLean.MathInt

import PyLean.CoreLibs.CalStat.NDModel
import PyLean.CoreLibs.CalStat.StatFix

/-!
# Whole-body statements for the `NormalDist` methods, Lib/statistics.py:1239-1443

Each statement gives the exact outcome of one method for every input, in primitive terms: binary64
operations in source order (`Flt`), the C callees as named functions (`_normal_dist_inv_cdf` is
`normalDistInvCdf`, `math.hypot` is `hypot`, `repr(float)` is `fltRepr`), the libm functions as the
abstract `Libm` parameter, and every exception with its message, in the order the body raises them.
-/

namespace PyLean.CoreLibs.CalStat

open PyLean

theorem mk'_flt_sigma (m : Val) (s : Flt) :
    ND.mk' m (.flt s) =
      if Flt.lt s Flt.pz then .error (statErr "sigma must be non-negative")
      else do return ⟨← toFloat m, s⟩ := by
  simp only [ND.mk', vltPy_flt, bind, Except.bind, pure, Except.pure, toFloat]
  split <;> rfl

/-! ## `__init__` -/

/-- `NormalDist.__init__`, statistics.py:1241-1244, for every `mu` and `sigma` of any type: first
`sigma < 0.0` (a `TypeError` naming the type for a non-number, `InvalidOperation` for a Decimal NaN,
`StatisticsError` for a negative number), then `float(mu)`, then `float(sigma)`, each of which can
raise (`OverflowError` for an int past the float range, `ValueError`/`TypeError` for a non-number
`mu`). A NaN `sigma` passes the check. -/
def NormalDistInitExact : Prop :=
  ∀ mu sigma : Val, ND.mk' mu sigma =
    match sigma with
    | .dec .nan => .error (cmpNanErr false)
    | .dec .snan => .error (cmpNanErr true)
    | .str _ | .none | .other _ | .abc _ _ =>
      .error (.typeError s!"~'<' not supported between instances of '{sigma.tpName 100}' and '{"float"}'")
    | _ =>
      if vlt sigma (.flt Flt.pz) then .error (statErr "sigma must be non-negative")
      else
        match toFloat mu with
        | .error e => .error e
        | .ok m => match toFloat sigma with
          | .error e => .error e
          | .ok s => .ok ⟨m, s⟩

theorem normalDistInitExact_proven : NormalDistInitExact := by
  intro mu sigma
  have key : ∀ b, vltPy sigma (.flt Flt.pz) = .ok b →
      ND.mk' mu sigma = if b then .error (statErr "sigma must be non-negative") else
        match toFloat mu with
        | .error e => .error e
        | .ok m => match toFloat sigma with
          | .error e => .error e
          | .ok s => .ok ⟨m, s⟩ := by
    intro b h
    simp only [ND.mk', h, bind, Except.bind]
    cases b
    · simp only [Bool.false_eq_true, ite_false, pure, Except.pure]
      cases toFloat mu <;> (try rfl) <;> (cases toFloat sigma <;> rfl)
    · rfl
  cases sigma with
  | int i => exact key _ rfl
  | flt x => exact key _ rfl
  | frac q => exact key _ rfl
  | dec d =>
    cases d with
    | nan | snan => rfl
    | inf n => exact key _ rfl
    | fin q => exact key _ rfl
  | str _ | none | other _ | abc _ _ => rfl

/-! ## `samples` -/

/-- `NormalDist.samples(n)`, statistics.py:1253-1257: for an int `n`, draw `rnd()` and pass it with
the two slots to the C `_normal_dist_inv_cdf`, `max(n, 0)` times in order; the first call that raises
(it raises `ValueError` when the draw is `0.0`) ends the method with its error; a non-int `n` is the
`TypeError` of `repeat`. -/
def NDSamplesExact : Prop :=
  ∀ (L : Libm) (X : ND) (n : Val) (rnd : Nat → Flt),
    ndSamples L X n rnd =
      match n with
      | .int k => (List.range k.toNat).mapM (fun i => normalDistInvCdf L (rnd i) X.mu X.sigma)
      | v => .error (.typeError s!"'{v.tpName 200}' object cannot be interpreted as an integer")

theorem ndSamplesExact_proven : NDSamplesExact := by
  intro L X n rnd
  cases n with
  | int k => rfl
  | _ => rfl

/-! ## `cdf` and `zscore` -/

theorem vsub_flt_left (m : Flt) (x : Val) :
    vsub (.flt m) x =
      match mixF x with
      | some r => do return .flt (Flt.sub m (← r))
      | none => .error (unsupported "-" (.flt m) x) := by
  cases x <;> simp [vsub, arith, subOp, mixF, bind, Except.bind, pure, Except.pure, Functor.map,
    Except.map] <;> (try split) <;> rfl

theorem vsub_flt_right (m : Flt) (x : Val) :
    vsub x (.flt m) =
      match mixF x with
      | some r => do return .flt (Flt.sub (← r) m)
      | none => .error (unsupported "-" x (.flt m)) := by
  cases x <;> simp [vsub, arith, subOp, mixF, bind, Except.bind, pure, Except.pure, Functor.map,
    Except.map] <;> (try split) <;> rfl

/-- `NormalDist.cdf(x)`, statistics.py:1269-1271, for every `x`: a zero `sigma` raises; otherwise
`mu - x` (with `x` converted as float arithmetic converts it, and the `TypeError` for anything
else), divided by `sigma * sqrt(2.0)` (raising `ZeroDivisionError` if that is zero), then
`0.5 * erfc(...)` with `erfc` from libm. -/
def NDCdfExact : Prop :=
  ∀ (L : Libm) (X : ND) (x : Val), ndCdf L X x =
    if !X.sigma.truthy then .error (statErr "cdf() not defined when sigma is zero")
    else match mixF x with
      | none => .error (unsupported "-" (.flt X.mu) x)
      | some r => match r with
        | .error e => .error e
        | .ok y => match fltDiv (Flt.sub X.mu y) (Flt.mul X.sigma (Flt.sqrt (.fin 2))) with
          | .error e => .error e
          | .ok a => .ok (Flt.mul (.fin (mkRat 1 2)) (L.erfc a))

theorem ndCdfExact_proven : NDCdfExact := by
  intro L X x
  unfold ndCdf
  rw [vsub_flt_left]
  cases hs : X.sigma.truthy
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true, if_false]
    cases mixF x with
    | none => rfl
    | some r =>
      cases r with
      | error e => rfl
      | ok y =>
        simp only [bind, Except.bind, pure, Except.pure, vdiv, arith, divOp, Functor.map, Except.map,
          sqrt2, Flt.two, Flt.half]
        unfold fltDiv
        generalize Flt.mul X.sigma (Flt.sqrt (Flt.fin 2)) = d
        cases d <;> rfl

/-- `NormalDist.zscore(x)`, statistics.py:1339-1341, for every `x`: a zero `sigma` raises; otherwise
`(x - mu) / sigma` with `x` converted as float arithmetic converts it. -/
def NDZscoreExact : Prop :=
  ∀ (X : ND) (x : Val), ndZscore X x =
    if !X.sigma.truthy then .error (statErr "zscore() not defined when sigma is zero")
    else match mixF x with
      | none => .error (unsupported "-" x (.flt X.mu))
      | some r => match r with
        | .error e => .error e
        | .ok y => fltDiv (Flt.sub y X.mu) X.sigma

theorem ndZscoreExact_proven : NDZscoreExact := by
  intro X x
  unfold ndZscore
  rw [vsub_flt_right]
  cases hs : X.sigma.truthy
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true, if_false]
    cases mixF x with
    | none => rfl
    | some r =>
      cases r with
      | error e => rfl
      | ok y =>
        simp only [bind, Except.bind, pure, Except.pure, vdiv, arith, divOp, Functor.map, Except.map,
          toFloat]
        unfold fltDiv
        generalize X.sigma = d
        cases d <;> rfl

/-! ## `inv_cdf` and `quantiles` -/

/-- `NormalDist.inv_cdf(p)`, statistics.py:1283-1285, for every `p`: `p <= 0.0` raises for a
non-number (the `<=` text) and for a Decimal NaN; a number outside `(0, 1)`, or a NaN, is refused
with `StatisticsError`... except a float NaN, which passes both comparisons and reaches the C
function; otherwise the C `_normal_dist_inv_cdf(float(p), mu, sigma)`. -/
def NDInvCdfExact : Prop :=
  ∀ (L : Libm) (X : ND) (p : Val), ndInvCdf L X p =
    match p with
    | .dec .nan => .error (cmpNanErr false)
    | .dec .snan => .error (cmpNanErr true)
    | .str _ | .none | .other _ | .abc _ _ =>
      .error (.typeError s!"'<=' not supported between instances of '{p.tpName 100}' and 'float'")
    | _ =>
      if vle p (.flt (.zero false)) || vle (.flt (.fin 1)) p then
        .error (statErr "p must be in the range 0.0 < p < 1.0")
      else do normalDistInvCdf L (← toFloat p) X.mu X.sigma

theorem ndInvCdfExact_proven : NDInvCdfExact := by
  intro L X p
  cases p with
  | dec d => cases d <;> simp only [ndInvCdf, vleFlt, bind, Except.bind, pure, Except.pure] <;>
      (try split) <;> (try rfl) <;> (first | rfl | simp_all [throw, throwThe, MonadExceptOf.throw, Flt.pz, Flt.one] | (split <;> simp_all))
  | str _ | none | other _ | abc _ _ => rfl
  | _ =>
    simp only [ndInvCdf, vleFlt, bind, Except.bind, pure, Except.pure, Flt.pz, Flt.one]
    split <;> (first | rfl | simp_all [throw, throwThe, MonadExceptOf.throw] | (split <;> simp_all))

/-- `NormalDist.quantiles(n)`, statistics.py:1296, for every `n` and every `self.inv_cdf` (looked up
through `type(self)`, so `inv` is the bound method of the instance's class): for an int `n`, the
results of `inv(i / n)` for `i` in `range(1, n)` in order, `i / n` the correctly rounded quotient,
the first error ending the method; a non-int `n` is the `TypeError` of `range`. -/
def NDQuantilesExact : Prop :=
  ∀ {α : Type} (inv : Val → Py α) (n : Val), ndQuantiles inv n =
    match n with
    | .int k => (rangeI 1 k).mapM (fun i => match intTrueDiv i k with
        | .error e => .error e
        | .ok q => inv (.flt q))
    | v => .error (.typeError s!"'{v.tpName 200}' object cannot be interpreted as an integer")

theorem mapM_congr' {α β : Type} (f g : α → Py β) :
    ∀ l : List α, (∀ a ∈ l, f a = g a) → l.mapM f = l.mapM g
  | [], _ => rfl
  | a :: t, h => by
    simp only [List.mapM_cons]
    rw [h a (by simp), mapM_congr' f g t (fun b hb => h b (by simp [hb]))]

theorem ndQuantilesExact_proven : NDQuantilesExact := by
  intro α inv n
  cases n with
  | int k =>
    simp only [ndQuantiles, rangeFrom1, bind, Except.bind, pure, Except.pure]
    apply mapM_congr'
    intro i _
    split <;> simp_all
  | _ => rfl

/-- For `n >= 2` every quotient `i / n` is computed without error, so the base class's
`quantiles(n)` is exactly `[inv_cdf(fl(i/n)) for i in range(1, n)]` with `fl` the binary64 rounding. -/
def NDQuantilesBase : Prop :=
  ∀ (L : Libm) (X : ND) (k : Int), 2 ≤ k →
    ndQuantiles (ndInvCdf L X) (.int k) =
      (rangeI 1 k).mapM (fun (i : Int) => ndInvCdf L X (.flt (Flt.ofRat ((i : Rat) / (k : Rat)))))

theorem rep_one' : PyLean.Binary64.Rep PyLean.Binary64.binary64 1 :=
  ⟨1, 0, by decide, by decide, Or.inl (by simp [PyLean.Binary64.pw])⟩

theorem ofRat_le_one_not_inf {q : Rat} (h0 : 0 < q) (h1 : q ≤ 1) (s : Bool) :
    Flt.ofRat q ≠ .inf s := by
  intro h
  have hq : q ≠ 0 := by intro e; rw [e] at h0; exact absurd h0 (by decide)
  have hn := roundMag_nearest hq rep_one'
  have hnn : ¬ q < 0 := Rat.not_lt.mpr (Rat.le_of_lt h0)
  unfold Flt.ofRat at h
  rw [if_neg hq] at h
  simp only at h
  generalize hRM : Flt.roundMag q.num.natAbs q.den = RM at h hn
  obtain ⟨m, e⟩ := RM
  simp only [hnn, if_false, decide_false] at h hn
  split at h
  · cases h
  · split at h
    · rename_i hv
      have hp : (2 : Rat) < Flt.pow2 1024 := by decide +kernel
      generalize Flt.pow2 1024 = P at hv hp
      generalize (m : Rat) * Flt.pow2 e = v at hv hn
      unfold Rat.abs at hn
      split at hn <;> split at hn <;> grind
    · cases h

theorem intTrueDiv_pos (i k : Int) (hi : 1 ≤ i) (hk : i < k) :
    intTrueDiv i k = .ok (Flt.ofRat ((i : Rat) / (k : Rat))) := by
  have hk0 : k ≠ 0 := by omega
  have hi0 : i ≠ 0 := by omega
  simp only [intTrueDiv, hk0, hi0, if_false]
  have hkpos : (0 : Rat) < (k : Rat) := by exact_mod_cast (show (0:Int) < k by omega)
  have hlt : (i : Rat) / (k : Rat) ≤ 1 := by
    apply Rat.le_of_lt
    rw [Rat.div_lt_iff hkpos, Rat.one_mul]; exact_mod_cast hk
  have hpos : (0 : Rat) < (i : Rat) / (k : Rat) := by
    have hi' : (0 : Rat) < (i : Rat) := by exact_mod_cast (show (0:Int) < i by omega)
    rw [Rat.div_def]; exact Rat.mul_pos hi' (Rat.inv_pos.mpr hkpos)
  split
  · rename_i s hs
    exact absurd hs (ofRat_le_one_not_inf hpos hlt s)
  · rfl

theorem ndQuantilesBase_proven : NDQuantilesBase := by
  intro L X k hk
  rw [ndQuantilesExact_proven]
  apply mapM_congr'
  intro i hi
  simp only [rangeI, List.mem_map, List.mem_range] at hi
  obtain ⟨j, hj, rfl⟩ := hi
  rw [intTrueDiv_pos _ _ (by omega) (by omega)]

/-! ## `overlap` -/

/-- `NormalDist.overlap(other)`, statistics.py:1314-1330, for every pair of instances and any
`variance` and `cdf` their classes define: a non-instance raises `TypeError`; the pair is ordered by
the tuple comparison of `(sigma, mu)`, a slot object shared by both instances counting as equal
(the identity shortcut: a shared NaN sigma falls through to comparing `mu`); a zero variance raises; equal variances give `erfc(|dmu| / (2 sigma_X sqrt 2))`;
otherwise the two crossing points `x1, x2` of the densities and `1 - (|F_Y(x1) - F_X(x1)| +
|F_Y(x2) - F_X(x2)|)`, with the `cdf` calls in that order. -/
def NDOverlapExact : Prop :=
  ∀ (L : Libm) (A : NDView) (o : Option NDOvArg), ndOverlap L A o =
    match o with
    | none => .error (.typeError "Expected another NormalDist instance")
    | some ⟨B, sameS, sameM⟩ =>
      let XY := if (if sameS || Flt.eq B.d.sigma A.d.sigma then
          (if sameM || Flt.eq B.d.mu A.d.mu then false else Flt.lt B.d.mu A.d.mu)
        else Flt.lt B.d.sigma A.d.sigma) then (B, A) else (A, B)
      let X := XY.1
      let Y := XY.2
      match X.variance, Y.variance with
      | .error e, _ => .error e
      | .ok _, .error e => .error e
      | .ok xv, .ok yv =>
        if xv = .zero false ∨ xv = .zero true ∨ yv = .zero false ∨ yv = .zero true then
          .error (statErr "overlap() not defined when sigma is zero")
        else
          let dv := Flt.sub yv xv
          let dm := Flt.abs (Flt.sub Y.d.mu X.d.mu)
          if dv = .zero false ∨ dv = .zero true then
            match fltDiv dm (Flt.mul (Flt.mul (.fin 2) X.d.sigma) (Flt.sqrt (.fin 2))) with
            | .error e => .error e
            | .ok t => .ok (L.erfc t)
          else
            let a := Flt.sub (Flt.mul X.d.mu yv) (Flt.mul Y.d.mu xv)
            match mathLogF L (Flt.div yv xv) with
            | .error e => .error e
            | .ok lg => match mathSqrt (Flt.add (Flt.mul dm dm) (Flt.mul dv lg)) with
              | .error e => .error e
              | .ok s =>
                let b := Flt.mul (Flt.mul X.d.sigma Y.d.sigma) s
                let x1 := Flt.div (Flt.add a b) dv
                let x2 := Flt.div (Flt.sub a b) dv
                match Y.cdf x1, X.cdf x1, Y.cdf x2, X.cdf x2 with
                | .error e, _, _, _ => .error e
                | .ok _, .error e, _, _ => .error e
                | .ok _, .ok _, .error e, _ => .error e
                | .ok _, .ok _, .ok _, .error e => .error e
                | .ok c1, .ok c2, .ok c3, .ok c4 =>
                  .ok (Flt.sub (.fin 1) (Flt.add (Flt.abs (Flt.sub c1 c2)) (Flt.abs (Flt.sub c3 c4))))

theorem fltDiv_nz (x y : Flt) (h : ¬ (y = .zero false ∨ y = .zero true)) : fltDiv x y = .ok (Flt.div x y) := by
  cases y with
  | zero s => cases s <;> simp at h
  | _ => rfl

theorem truthy_iff (x : Flt) : (!x.truthy) = true ↔ (x = .zero false ∨ x = .zero true) := by
  cases x with
  | zero s => cases s <;> simp [Flt.truthy]
  | _ => simp [Flt.truthy]

theorem ndOverlapExact_proven : NDOverlapExact := by
  intro L A o
  cases o with
  | none => rfl
  | some O =>
    obtain ⟨B, sameS, sameM⟩ := O
    simp only [ndOverlap]
    generalize (if (if sameS || Flt.eq B.d.sigma A.d.sigma then
          (if sameM || Flt.eq B.d.mu A.d.mu then false else Flt.lt B.d.mu A.d.mu)
        else Flt.lt B.d.sigma A.d.sigma) = true then (B, A) else (A, B)) = XY
    obtain ⟨X, Y⟩ := XY
    simp only [bind, Except.bind, pure, Except.pure]
    cases X.variance with
    | error e => rfl
    | ok xv =>
      cases Y.variance with
      | error e => rfl
      | ok yv =>
        simp only
        by_cases hz : (xv = .zero false ∨ xv = .zero true ∨ yv = .zero false ∨ yv = .zero true)
        · have : ((!xv.truthy) || (!yv.truthy)) = true := by
            rcases hz with h | h | h | h <;> subst h <;> simp [Flt.truthy]
          simp only [this, if_true, hz]; rfl
        · have hx : ¬ (xv = .zero false ∨ xv = .zero true) := fun h => hz (h.elim Or.inl (fun h => Or.inr (Or.inl h)))
          have hy : (yv.truthy) = true := by
            cases yv with
            | zero s => cases s <;> simp at hz
            | _ => rfl
          have hx' : (xv.truthy) = true := by
            cases xv with
            | zero s => cases s <;> simp at hx
            | _ => rfl
          simp only [hx', hy, Bool.not_true, Bool.or_false, Bool.false_eq_true, if_false, hz,
            Flt.two, Flt.one, sqrt2]
          rw [fltDiv_nz yv xv hx]
          by_cases hd : (Flt.sub yv xv = .zero false ∨ Flt.sub yv xv = .zero true)
          · have : (!(Flt.sub yv xv).truthy) = true := (truthy_iff _).mpr hd
            simp only [this, if_true, hd, mathErfc]
            cases fltDiv (Flt.abs (Flt.sub Y.d.mu X.d.mu)) _ <;> rfl
          · have : (!(Flt.sub yv xv).truthy) = false := by
              cases h : (!(Flt.sub yv xv).truthy)
              · rfl
              · exact absurd ((truthy_iff _).mp h) hd
            simp only [this, Bool.false_eq_true, if_false, hd]
            cases mathLogF L (Flt.div yv xv) with
            | error e => rfl
            | ok lg =>
              simp only
              cases mathSqrt _ with
              | error e => rfl
              | ok s =>
                simp only [fltDiv_nz _ _ hd]
                cases Y.cdf _ <;> simp only <;> cases X.cdf _ <;> simp only <;>
                  cases Y.cdf _ <;> simp only <;> cases X.cdf _ <;> rfl

/-! ## `variance` -/

/-- The `variance` property, statistics.py:1370, `sigma * sigma`, in exact terms: the square of a
finite non-zero `sigma` correctly rounded (an underflow to zero is `+0.0`), `+0.0` for either zero, `+inf` for either infinity, NaN
for NaN. So it is never negative, even for a negative `sigma` (one set by `__setstate__`), which a
body `sigma * abs(sigma)` would not give, and it is not `sigma`. -/
def NDVarianceExact : Prop :=
  ∀ X : ND, X.variance =
    match X.sigma with
    | .nan => .nan
    | .inf _ => .inf false
    | .zero _ => .zero false
    | .fin q => match Flt.ofRat (q * q) with
      | .zero _ => .zero false
      | r => r

theorem ndVarianceExact_proven : NDVarianceExact := by
  intro X
  simp only [ND.variance]
  cases X.sigma with
  | nan => rfl
  | inf s => cases s <;> rfl
  | zero s => cases s <;> rfl
  | fin q =>
    simp only [Flt.mul, Rat.not_lt.mpr (rat_sq_nonneg q), decide_false]
    cases Flt.ofRat (q * q) <;> rfl

/-! ## The operators -/

/-- `NormalDist(m, s)` for two floats: the `sigma < 0.0` check, then the instance. -/
def ndNewF (m s : Flt) : Py NDObj :=
  if Flt.lt s Flt.pz then .error (statErr "sigma must be non-negative")
  else .ok ⟨"NormalDist", ⟨m, s⟩⟩

theorem ndNew_flt (m : Flt) (s : Flt) :
    ndNew (.flt m) (.flt s) =
      if Flt.lt s Flt.pz then .error (statErr "sigma must be non-negative")
      else .ok ⟨"NormalDist", ⟨m, s⟩⟩ := by
  simp only [ndNew, mk'_flt_sigma]
  split <;> rfl

theorem ndNew_fltF (m : Flt) (s : Flt) : ndNew (.flt m) (.flt s) = ndNewF m s := ndNew_flt m s

/-- `NormalDist.__add__` (and `__radd__`), statistics.py:1382-1384, for every operand: with an
instance (of any class), `NormalDist(mu1 + mu2, hypot(sigma1, sigma2))`; with a number, `mu + x`
converted as float arithmetic converts it, `sigma` kept and checked again by `__init__`; any other
operand raises the operator's `TypeError`. The result is always of class `NormalDist`. -/
def NDAddExact : Prop :=
  ∀ (X : NDObj) (o : NDArg), ndAdd X o =
    match o with
    | .nd Y =>
      if Flt.lt (hypot X.d.sigma Y.d.sigma) (.zero false) then .error (statErr "sigma must be non-negative")
      else .ok ⟨"NormalDist", ⟨Flt.add X.d.mu Y.d.mu, hypot X.d.sigma Y.d.sigma⟩⟩
    | .val c => match mixF c with
      | none => .error (unsupported "+" (.flt X.d.mu) c)
      | some (.error e) => .error e
      | some (.ok y) =>
        if Flt.lt X.d.sigma (.zero false) then .error (statErr "sigma must be non-negative")
        else .ok ⟨"NormalDist", ⟨Flt.add X.d.mu y, X.d.sigma⟩⟩

theorem vadd_flt_left (m : Flt) (x : Val) :
    vadd (.flt m) x =
      match mixF x with
      | some r => do return .flt (Flt.add m (← r))
      | none => .error (unsupported "+" (.flt m) x) := by
  cases x <;> simp [vadd, arith, addOp, mixF, bind, Except.bind, pure, Except.pure, Functor.map,
    Except.map] <;> (try split) <;> rfl

theorem ndAddExact_proven : NDAddExact := by
  intro X o
  cases o with
  | nd Y => simp only [ndAdd, ndNew_flt]; rfl
  | val c =>
    simp only [ndAdd, vadd_flt_left]
    rcases h : mixF c with _ | r
    · rfl
    · cases r <;> simp only [bind, Except.bind, pure, Except.pure, ndNew_flt] <;> rfl

/-- `NormalDist.__sub__`, statistics.py:1396-1398, as `NDAddExact` with `-` for the means. -/
def NDSubExact : Prop :=
  ∀ (X : NDObj) (o : NDArg), ndSub X o =
    match o with
    | .nd Y =>
      if Flt.lt (hypot X.d.sigma Y.d.sigma) (.zero false) then .error (statErr "sigma must be non-negative")
      else .ok ⟨"NormalDist", ⟨Flt.sub X.d.mu Y.d.mu, hypot X.d.sigma Y.d.sigma⟩⟩
    | .val c => match mixF c with
      | none => .error (unsupported "-" (.flt X.d.mu) c)
      | some (.error e) => .error e
      | some (.ok y) =>
        if Flt.lt X.d.sigma (.zero false) then .error (statErr "sigma must be non-negative")
        else .ok ⟨"NormalDist", ⟨Flt.sub X.d.mu y, X.d.sigma⟩⟩

theorem ndSubExact_proven : NDSubExact := by
  intro X o
  cases o with
  | nd Y => simp only [ndSub, ndNew_flt]; rfl
  | val c =>
    simp only [ndSub, vsub_flt_left]
    rcases h : mixF c with _ | r
    · rfl
    · cases r <;> simp only [bind, Except.bind, pure, Except.pure, ndNew_flt] <;> rfl

/-- `NormalDist.__mul__` (and `__rmul__`), statistics.py:1406, for every operand: a number `x` gives
`NormalDist(mu * x, sigma * fabs(x))`; a `str` is the sequence-repeat `TypeError`; another non-number
the operator's `TypeError`; an instance `Y` first builds `Y * mu` through `Y.__rmul__` (which can
raise `StatisticsError` for a negative `sigma` of `Y`) and then `fabs(Y)` raises `TypeError` naming
`Y`'s class: `math_1` calls `PyFloat_AsDouble` (Objects/floatobject.c:273-274, "must be real number,
not %.50s"), so the name is cut to 50 UTF-8 bytes (`Binary64.tpCut 50`). -/
def NDMulExact : Prop :=
  ∀ (X : NDObj) (o : NDArg), ndMul X o =
    match o with
    | .nd Y =>
      if Flt.lt (Flt.mul Y.d.sigma (Flt.abs X.d.mu)) (.zero false) then
        .error (statErr "sigma must be non-negative")
      else .error (.typeError s!"must be real number, not {Binary64.tpCut 50 Y.cls}")
    | .val (.str _) => .error (.typeError "can't multiply sequence by non-int of type 'float'")
    | .val c => match mixF c with
      | none => .error (unsupported "*" (.flt X.d.mu) c)
      | some (.error e) => .error e
      | some (.ok y) =>
        if Flt.lt (Flt.mul X.d.sigma (Flt.abs y)) (.zero false) then
          .error (statErr "sigma must be non-negative")
        else .ok ⟨"NormalDist", ⟨Flt.mul X.d.mu y, Flt.mul X.d.sigma (Flt.abs y)⟩⟩

theorem ndMulExact_proven : NDMulExact := by
  intro X o
  cases o with
  | nd Y =>
    simp only [ndMul, ndNew_flt, bind, Except.bind, Flt.pz]
    by_cases hc : Flt.lt (Flt.mul Y.d.sigma (Flt.abs X.d.mu)) (.zero false) = true
    · simp only [hc, ite_true]; (try rfl)
    · simp only [hc, Bool.false_eq_true, ite_false]; (try rfl)
  | val c =>
    cases c with
    | str _ => rfl
    | int i =>
      simp only [ndMul, fltMulVal, vmul, arith, mulOp, mixF, mathFabs, asDouble, toFloat, bind,
        Except.bind, pure, Except.pure]
      cases intToFlt i <;> simp only [ndNew_flt] <;> rfl
    | frac q =>
      simp only [ndMul, fltMulVal, vmul, arith, mulOp, mixF, mathFabs, asDouble, toFloat, bind,
        Except.bind, pure, Except.pure]
      cases ratToFlt q <;> simp only [ndNew_flt] <;> rfl
    | flt y =>
      simp only [ndMul, fltMulVal, vmul, arith, mulOp, mixF, mathFabs, asDouble, toFloat, bind,
        Except.bind, pure, Except.pure, Functor.map, Except.map, ndNew_flt]
      rfl
    | _ => rfl

/-- `NormalDist.__truediv__`, statistics.py:1414, for every operand: a number `x` gives
`NormalDist(mu / x, sigma / fabs(x))`, `mu / x` raising `ZeroDivisionError` first for a zero `x`;
another non-instance raises the operator's `TypeError`; an instance raises `TypeError` because
`float / NormalDist` has no reflected method: `binop_type_error` (Objects/abstract.c:998-1008,
`'%.100s'`) cuts the class name to 100 UTF-8 bytes (`Binary64.tpCut 100`). -/
def NDDivExact : Prop :=
  ∀ (X : NDObj) (o : NDArg), ndDiv X o =
    match o with
    | .nd Y => .error (.typeError s!"unsupported operand type(s) for /: 'float' and '{Binary64.tpCut 100 Y.cls}'")
    | .val c => match mixF c with
      | none => .error (unsupported "/" (.flt X.d.mu) c)
      | some (.error e) => .error e
      | some (.ok y) =>
        if y = .zero false ∨ y = .zero true then .error (.zeroDivisionError "division by zero")
        else ndNewF (Flt.div X.d.mu y) (Flt.div X.d.sigma (Flt.abs y))

theorem divKey (X : NDObj) (y : Flt) :
    (match fltDiv X.d.mu y with
      | .error e => .error e
      | .ok m => match fltDiv X.d.sigma (Flt.abs y) with
        | .error e => .error e
        | .ok s => ndNew (.flt m) (.flt s) : Py NDObj) =
      if y = .zero false ∨ y = .zero true then .error (.zeroDivisionError "division by zero")
      else ndNewF (Flt.div X.d.mu y) (Flt.div X.d.sigma (Flt.abs y)) := by
  cases y with
  | zero s => cases s <;> rfl
  | _ => simp [fltDiv, Flt.abs, ndNew_fltF]

theorem ndDivExact_proven : NDDivExact := by
  intro X o
  cases o with
  | nd Y => rfl
  | val c =>
    cases c with
    | int i =>
      simp only [ndDiv, vdiv, arith, divOp, mixF, mathFabs, asDouble, toFloat]
      cases intToFlt i with
      | error e => rfl
      | ok y =>
        simp only [bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
        rw [← divKey X y]
        cases fltDiv X.d.mu y <;> (try rfl) <;> (cases fltDiv X.d.sigma (Flt.abs y) <;> rfl)
    | frac q =>
      simp only [ndDiv, vdiv, arith, divOp, mixF, mathFabs, asDouble, toFloat]
      cases ratToFlt q with
      | error e => rfl
      | ok y =>
        simp only [bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
        rw [← divKey X y]
        cases fltDiv X.d.mu y <;> (try rfl) <;> (cases fltDiv X.d.sigma (Flt.abs y) <;> rfl)
    | flt y =>
      simp only [ndDiv, vdiv, arith, divOp, mixF, mathFabs, asDouble, toFloat, bind, Except.bind,
        pure, Except.pure, Functor.map, Except.map]
      rw [← divKey X y]
      cases fltDiv X.d.mu y <;> (try rfl) <;> (cases fltDiv X.d.sigma (Flt.abs y) <;> rfl)
    | _ => rfl

/-- The class name in the `*` and `/` errors is cut by UTF-8 bytes, a multibyte character that
straddles the cut dropped: a subclass named 'é'*30 (60 bytes) shows 25 'é' after "must be real
number, not " and all 30 in the `/` error; 'A'*60 shows 50 'A' in the first; 'é'*60 shows 50 'é' in
the `/` error; 'A'*99 + 'é' (101 bytes) loses the 'é' there (all checked on 3.15.2). -/
theorem ndCut_witness :
    Binary64.tpCut 50 (String.ofList (List.replicate 30 'é')) = String.ofList (List.replicate 25 'é') ∧
    Binary64.tpCut 100 (String.ofList (List.replicate 30 'é')) = String.ofList (List.replicate 30 'é') ∧
    Binary64.tpCut 50 (String.ofList (List.replicate 60 'A')) = String.ofList (List.replicate 50 'A') ∧
    Binary64.tpCut 100 (String.ofList (List.replicate 60 'é')) = String.ofList (List.replicate 50 'é') ∧
    Binary64.tpCut 100 (String.ofList (List.replicate 99 'A' ++ ['é'])) =
      String.ofList (List.replicate 99 'A') := by
  decide +kernel

/-! ## `__repr__` -/

/-- `NormalDist.__repr__`, statistics.py:1443: the name of the instance's own class (a subclass
prints its own name), then `mu=` and `sigma=` with the `repr` of each float slot. -/
def NDReprExact : Prop :=
  ∀ X : NDObj, ndRepr X = X.cls ++ "(mu=" ++ fltRepr X.d.mu ++ ", sigma=" ++ fltRepr X.d.sigma ++ ")"

theorem ndReprExact_proven : NDReprExact := by
  intro X
  simp only [ndRepr, ND.repr]
  rfl

end PyLean.CoreLibs.CalStat

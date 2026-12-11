import PyLean.Decimal.ExpLogPins

/-!
Whole-body statements for `_ilog`, `_iexp`, `_Log10Memoize.getdigits`, `_dlog10`, `_dlog` and
`_dexp` (`ExpLog.lean`), for all inputs, relative to their callees (`_div_nearest`,
`_rshift_nearest`, `_sqrt_nearest`, `str`, `_ilog`, `_iexp`, `_log10_digits`).

Each states the result as the exact sequence of steps of the source, written here independently of
the mirror: `dn a b` is the value of `_div_nearest(a, b)` (`q + (2*r + (q&1) > b)` with
`q, r = divmod(a, b)`), the loops are explicit recursions over their exact ranges
(`range(T-1, 0, -1)`, `range(R-1, -1, -1)`, `extra = 3, 6, 9, ...`), and every rounding site
names its operation (`_div_nearest` or floor `//`). A changed rounding call, loop bound or term
count changes the value on some input, so it fails the statement.
-/

namespace PyLean.Decimal

open PyLean

/-! ## Small lemmas -/

/-- `_div_nearest(a, b)` for any `b != 0` is `dn a b`. -/
theorem pyDivNearest_dn' (a b : Int) (hb : b ≠ 0) : pyDivNearest a b = .ok (dn a b) := by
  simp [pyDivNearest, dn, hb]

theorem sqrt_ok_ge (n a s : Int) (h : pySqrtNearest n a = .ok s) : 1 ≤ s := by
  by_cases hb : n ≤ 0 ∨ a ≤ 0
  · rw [noFuel_sqrt_bad n a hb] at h; cases h
  · obtain ⟨r, hr, hr1⟩ := sqrt_ok n a (by omega) (by omega)
    rw [hr] at h; cases h; exact hr1

/-- `T = -int(-10*len(str(M))//(3*L))` for `M > 0`, _pydecimal.py:5847 and :5994. -/
def ilogT (M L : Int) : Int := -((-10 * (numDigits M.natAbs : Int)).fdiv (3 * L))

theorem taylorT_val (M L : Int) (hM : 0 < M) (hL : 0 < L) (hl : numDigits M.natAbs ≤ maxStrDigits) :
    taylorT M L = .ok (ilogT M L) ∧ 1 ≤ ilogT M L := by
  have h : taylorT M L = .ok (ilogT M L) := by
    simp [taylorT, ilogT, lenStr_ok M hl, lenC_pos M hM, floorDiv, show 3 * L ≠ 0 by omega, bind,
      Except.bind, pure, Except.pure]
  obtain ⟨T, hT, hT1⟩ := taylorT_pos M L hL hl
  rw [h] at hT; cases hT
  exact ⟨h, hT1⟩

theorem downFrom_succ (n : Nat) : downFrom ((n : Int) + 1 + 1) = ((n : Int) + 1) :: downFrom ((n : Int) + 1) := by
  simp only [downFrom, show ((n : Int) + 1 + 1 - 1).toNat = n + 1 by omega,
    show ((n : Int) + 1 - 1).toNat = n by omega, List.range_succ, List.map_append, List.reverse_append]
  rfl

/-! ## `_ilog` -/

/-- The loop condition of `_ilog`, _pydecimal.py:5840-5841, as a proposition:
`R <= L and abs(y) << L-R >= M or R > L and abs(y) >> R-L >= M`. -/
def IlogGo (M L y R : Int) : Prop :=
  (R ≤ L ∧ M ≤ (y.natAbs : Int) * 2 ^ (L - R).toNat) ∨ (L < R ∧ M ≤ (y.natAbs : Int) / 2 ^ (R - L).toNat)

/-- The argument reduction of `_ilog`, _pydecimal.py:5837-5844: from `(y, R)` the loop ends at
`(yf, Rf)`. While the condition holds, one pass sets
`y = _div_nearest((M*y) << 1, M + _sqrt_nearest(M*(M+_rshift_nearest(y, R)), M))` and `R += 1`. -/
inductive IlogRed (M L : Int) : Int → Int → Int → Int → Prop
  | stop (y R : Int) : ¬ IlogGo M L y R → IlogRed M L y R y R
  | step (y R t s yf Rf : Int) : IlogGo M L y R → pyRshiftNearest y R = .ok t →
      pySqrtNearest (M * (M + t)) M = .ok s →
      IlogRed M L (dn (M * y * 2) (M + s)) (R + 1) yf Rf → IlogRed M L y R yf Rf

/-- The Taylor loop of `_ilog`, _pydecimal.py:5850-5851, run `n` times from `w`:
`for k in range(n, 0, -1): w = _div_nearest(M, k) - _div_nearest(yshift*w, M)`. -/
def ilogTw (M ys : Int) : Nat → Int → Int
  | 0, w => w
  | n + 1, w => ilogTw M ys n (dn M ((n : Int) + 1) - dn (ys * w) M)

/-- `_ilog(x, M, L)`, _pydecimal.py:5807-5853, for all ints `x > 0`, `M > 0` (docstring:
"Given positive integers x and M") with `M` within the int/str limit, and every int `L` (the
docstring gives no sign for `L`, whose default is 8):

* `L = 0`: the reduction loop ends and `-10*len(str(M))//(3*L)` raises `ZeroDivisionError`;
* `L ≠ 0`: the argument reduction ends at some `(y, R)` (`IlogRed` from `(x-M, 0)`), and for every
  such end, with `yshift = _rshift_nearest(y, R)` and `T = -int(-10*len(str(M))//(3*L))` (`ilogT`,
  `T <= 0` when `L < 0`): `T = 0` raises `_div_nearest(M, 0)`'s `ZeroDivisionError`; otherwise
  `w = _div_nearest(M, T)` runs through the steps `k = T-1, ..., 1` (none when `T <= 1`), and the
  result is `_div_nearest(w*y, M)`. -/
def IlogBody : Prop :=
  ∀ x M L : Int, 0 < M → 0 < x → numDigits M.natAbs ≤ maxStrDigits →
    (L = 0 → pyIlog x M L = .error (.zeroDivisionError zeroDivMsg)) ∧
    (L ≠ 0 →
      (∃ y R ys, IlogRed M L (x - M) 0 y R ∧ pyRshiftNearest y R = .ok ys) ∧
      ∀ y R ys, IlogRed M L (x - M) 0 y R → pyRshiftNearest y R = .ok ys →
        (ilogT M L = 0 → pyIlog x M L = .error (.zeroDivisionError zeroDivMsg)) ∧
        (ilogT M L ≠ 0 →
          pyIlog x M L = .ok (dn (ilogTw M ys (ilogT M L - 1).toNat (dn M (ilogT M L)) * y) M)))

theorem ilogCond_iff (M L y R : Int) : ilogCond M L y R = true ↔ IlogGo M L y R := by
  simp [ilogCond, IlogGo]

theorem taylorT_val' (M L : Int) (hM : 0 < M) (hL : L ≠ 0) (hl : numDigits M.natAbs ≤ maxStrDigits) :
    taylorT M L = .ok (ilogT M L) := by
  simp [taylorT, ilogT, lenStr_ok M hl, lenC_pos M hM, floorDiv, show 3 * L ≠ 0 by omega, bind,
    Except.bind, pure, Except.pure]

theorem ilogLoop_red (M L : Int) (hM : 0 < M) :
    ∀ (k : Nat) (y R a b : Int), ilogLoop M L k y R = .ok (a, b) → IlogRed M L y R a b := by
  intro k
  induction k with
  | zero => intro y R a b h; simp [ilogLoop] at h
  | succ k ih =>
    intro y R a b h
    by_cases hc : ilogCond M L y R = true
    · simp only [ilogLoop, hc, ↓reduceIte, bind, Except.bind] at h
      cases ht : pyRshiftNearest y R with
      | error e => rw [ht] at h; cases h
      | ok t =>
        rw [ht] at h
        simp only at h
        cases hs : pySqrtNearest (M * (M + t)) M with
        | error e => rw [hs] at h; cases h
        | ok s =>
          rw [hs] at h
          simp only at h
          have hs1 := sqrt_ok_ge _ _ _ hs
          rw [pyDivNearest_dn _ _ (by omega)] at h
          exact .step y R t s a b ((ilogCond_iff M L y R).1 hc) ht hs (ih _ _ _ _ h)
    · simp only [ilogLoop, hc, Bool.false_eq_true, ↓reduceIte] at h
      cases h
      exact .stop y R (fun hg => hc ((ilogCond_iff M L y R).2 hg))

theorem ilogLoop_det (M L : Int) (hM : 0 < M) (y R yf Rf : Int) (hr : IlogRed M L y R yf Rf) :
    ∀ (k : Nat) (a b : Int), ilogLoop M L k y R = .ok (a, b) → a = yf ∧ b = Rf := by
  induction hr with
  | stop y R hg =>
    intro k a b h
    cases k with
    | zero => simp [ilogLoop] at h
    | succ k =>
      have hc : ilogCond M L y R = false := by
        cases h' : ilogCond M L y R
        · rfl
        · exact absurd ((ilogCond_iff M L y R).1 h') hg
      simp only [ilogLoop, hc, Bool.false_eq_true, ↓reduceIte] at h
      cases h; exact ⟨rfl, rfl⟩
  | step y R t s yf Rf hg ht hs _ ih =>
    intro k a b h
    cases k with
    | zero => simp [ilogLoop] at h
    | succ k =>
      have hs1 := sqrt_ok_ge _ _ _ hs
      simp only [ilogLoop, (ilogCond_iff M L y R).2 hg, ↓reduceIte, ht, hs, bind, Except.bind,
        pyDivNearest_dn _ _ (show 0 < M + s by omega)] at h
      exact ih k a b h

theorem ilogTw_fold (M ys : Int) (hM : 0 < M) :
    ∀ (n : Nat) (w : Int), (downFrom ((n : Int) + 1)).foldlM (taylorStep M ys) w = .ok (ilogTw M ys n w) := by
  intro n
  induction n with
  | zero => intro w; rfl
  | succ n ih =>
    intro w
    rw [show ((n + 1 : Nat) : Int) + 1 = (n : Int) + 1 + 1 by omega, downFrom_succ, List.foldlM_cons]
    simp only [taylorStep, pyDivNearest_dn M ((n : Int) + 1) (by omega), pyDivNearest_dn _ M hM, bind,
      Except.bind, pure, Except.pure]
    rw [ih]; rfl

theorem ilogBody_proven : IlogBody := by
  intro x M L hM hx hl
  refine ⟨fun hL0 => (ilogExact_proven x M L).2.2.2.2.2.1 hM hx hl hL0, fun hL => ?_⟩
  obtain ⟨y0, R0, hloop, hR0, -, -, -, -, hpy⟩ := (ilogExact_proven x M L).2.2.2.1 hM hx
  have hred0 := ilogLoop_red M L hM _ _ _ _ _ hloop
  refine ⟨?_, fun y R ys hred hys => ?_⟩
  · obtain ⟨ys, hys, -⟩ := rsh_ok y0 R0 hR0
    exact ⟨y0, R0, ys, hred0, hys⟩
  · obtain ⟨rfl, rfl⟩ := ilogLoop_det M L hM _ _ _ _ hred _ _ _ hloop
    rw [hpy]
    have hT := taylorT_val' M L hM hL hl
    refine ⟨fun h0 => ?_, fun h0 => ?_⟩
    · simp [ilogTaylor, hT, hys, h0, pyDivNearest, zeroDivMsg, bind, Except.bind]
    · simp only [ilogTaylor, hT, hys, pyDivNearest_dn' M _ h0, bind, Except.bind]
      generalize ilogT M L = T at h0 ⊢
      by_cases h1 : 1 ≤ T
      · obtain ⟨n, rfl⟩ : ∃ n : Nat, T = (n : Int) + 1 := ⟨(T - 1).toNat, by omega⟩
        rw [show ((n : Int) + 1 - 1).toNat = n by omega, ilogTw_fold M ys hM n]
        exact pyDivNearest_dn _ M hM
      · have hd : downFrom T = [] := by simp [downFrom, show (T - 1).toNat = 0 by omega]
        rw [hd, show (T - 1).toNat = 0 by omega]
        exact pyDivNearest_dn _ M hM

/-- `_ilog` with `L < 0` (CPython 3.15.2): `_ilog(1, 10, -1) = 1` (`T = -int(-20 // -3) = -6`, so
`w = _div_nearest(10, -6)` and no Taylor step); a term count from `abs(L)` (`T = 7`) gives `-19`.
`_ilog(1, 10, -10)` has `T = -int(-20 // -30) = 0` and raises `ZeroDivisionError`. -/
def IlogNegL : Prop :=
  ilogT 10 (-1) = -6 ∧ pyIlog 1 10 (-1) = .ok 1 ∧
  pyIlog 1 10 (-10) = .error (.zeroDivisionError zeroDivMsg) ∧
  pyIlog 5 10 (-3) = .ok 2 ∧ pyIlog 123 100 (-2) = .ok (-4)

theorem ilogNegL_proven : IlogNegL := by
  unfold IlogNegL
  refine ⟨by decide, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## `_iexp` -/

/-- The Taylor loop of `_iexp`, _pydecimal.py:5997-5998, run `n` times from `y`:
`for i in range(n, 0, -1): y = _div_nearest(x*(Mshift + y), Mshift * i)`. -/
def iexpTay (x Ms : Int) : Nat → Int → Int
  | 0, y => y
  | n + 1, y => iexpTay x Ms n (dn (x * (Ms + y)) (Ms * ((n : Int) + 1)))

/-- The expansion loop of `_iexp`, _pydecimal.py:6001-6003, run for `k = R-1, ..., 0`:
`Mshift = M<<(k+2); y = _div_nearest(y*(y+Mshift), Mshift)`. -/
def iexpSq (M : Int) : Nat → Int → Int
  | 0, y => y
  | k + 1, y => iexpSq M k (dn (y * (y + M * 2 ^ (k + 2))) (M * 2 ^ (k + 2)))

/-- `R = _nbits((x<<L)//M)`, _pydecimal.py:5991 (`_nbits` is `int.bit_length`, of `|q|`). -/
def iexpR (x M L : Int) : Nat := bitLen ((x * 2 ^ L.toNat).fdiv M).natAbs

/-- `_iexp(x, M, L)`, _pydecimal.py:5970-6005, for every int `x`, every `M > 0` (docstring:
"M > 0") within the int/str limit and every `L > 0` (`L = 0` and `L < 0` raise, see
`IexpExact`): with `R`, `T` as in the source and `Mshift = M<<R`, `y = _div_nearest(x, T)` runs
through the `T-1` Taylor steps `i = T-1, ..., 1`, then the `R` squaring steps `k = R-1, ..., 0`,
and the result is `M + y`. -/
def IexpBody : Prop :=
  ∀ x M L : Int, 0 < M → 0 < L → numDigits M.natAbs ≤ maxStrDigits →
    pyIexp x M L = .ok (M + iexpSq M (iexpR x M L)
      (iexpTay x (M * 2 ^ iexpR x M L) (ilogT M L - 1).toNat (dn x (ilogT M L))))

theorem iexpTay_fold (x Ms : Int) (hMs : 0 < Ms) :
    ∀ (n : Nat) (y : Int), (downFrom ((n : Int) + 1)).foldlM
      (fun y i => pyDivNearest (x * (Ms + y)) (Ms * i)) y = .ok (iexpTay x Ms n y) := by
  intro n
  induction n with
  | zero => intro y; rfl
  | succ n ih =>
    intro y
    rw [show ((n + 1 : Nat) : Int) + 1 = (n : Int) + 1 + 1 by omega, downFrom_succ, List.foldlM_cons]
    simp only [pyDivNearest_dn _ _ (Int.mul_pos hMs (show (0 : Int) < (n : Int) + 1 by omega)), bind,
      Except.bind]
    rw [ih]; rfl

theorem iexpSq_fold (M : Int) (hM : 0 < M) :
    ∀ (R : Nat) (y : Int), ((List.range R).reverse).foldlM (fun y (k : Nat) =>
      pyDivNearest (y * (y + M * 2 ^ (k + 2))) (M * 2 ^ (k + 2))) y = .ok (iexpSq M R y) := by
  intro R
  induction R with
  | zero => intro y; rfl
  | succ k ih =>
    intro y
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.foldlM_cons]
    have hd : pyDivNearest (y * (y + M * 2 ^ (k + 2))) (M * 2 ^ (k + 2)) =
        .ok (dn (y * (y + M * 2 ^ (k + 2))) (M * 2 ^ (k + 2))) :=
      pyDivNearest_dn _ _ (Int.mul_pos hM (Int.pow_pos (by decide)))
    rw [hd]
    exact ih _

theorem iexpBody_proven : IexpBody := by
  intro x M L hM hL hl
  obtain ⟨hT, hT1⟩ := taylorT_val M L hM hL hl
  simp only [pyIexp, show ¬ L < 0 by omega, ↓reduceIte, floorDiv, show M ≠ 0 by omega, hT,
    pyDivNearest_dn x _ (show 0 < ilogT M L by omega), bind, Except.bind, pure, Except.pure]
  have hMs : 0 < M * 2 ^ iexpR x M L := Int.mul_pos hM (Int.pow_pos (by decide))
  unfold iexpR at hMs ⊢
  generalize bitLen _ = R at hMs ⊢
  have hTn : ilogT M L = (((ilogT M L - 1).toNat : Nat) : Int) + 1 := by omega
  generalize ilogT M L = T at hTn ⊢
  generalize (T - 1).toNat = n at hTn ⊢
  subst hTn
  rw [iexpTay_fold x _ hMs n]
  dsimp only
  rw [iexpSq_fold M hM R]

/-! ## `_Log10Memoize.getdigits` -/

/-- The `while True` loop of `getdigits`, _pydecimal.py:5956-5962, from `extra`, ending with the
digit string `d`: each pass sets `M = 10**(p+extra+2)` and
`digits = str(_div_nearest(_ilog(10*M, M), 100))`; it breaks when `digits[-extra:] != '0'*extra`,
else continues with `extra += 3`. -/
inductive GdRuns (p : Int) : Int → List Char → Prop
  | brk (extra il : Int) (ds : List Char) :
      pyIlog (10 * 10 ^ (p + extra + 2).toNat) (10 ^ (p + extra + 2).toNat) = .ok il →
      pyStrInt (dn il 100) = .ok ds →
      ds.drop (ds.length - extra.toNat) ≠ List.replicate extra.toNat '0' → GdRuns p extra ds
  | cont (extra il : Int) (ds d : List Char) :
      pyIlog (10 * 10 ^ (p + extra + 2).toNat) (10 ^ (p + extra + 2).toNat) = .ok il →
      pyStrInt (dn il 100) = .ok ds →
      ds.drop (ds.length - extra.toNat) = List.replicate extra.toNat '0' →
      GdRuns p (extra + 3) d → GdRuns p extra d

/-- `_Log10Memoize.getdigits(p)`, _pydecimal.py:5940-5966, on a cache miss, for every `p >= 0`
and every cached string `st` with `len(st) <= p`: whenever the loop from `extra = 3` ends with
`digits` (`GdRuns p 3 digits`, any number of passes), the cache becomes
`digits.rstrip('0')[:-1]` and the result is `int` of its first `p+1` characters. -/
def GetdigitsBody : Prop :=
  ∀ (p : Int) (st d : List Char), 0 ≤ p → st.length ≤ p → GdRuns p 3 d →
    (getdigits p).run st =
      liftRes (pyIntOfStr ((rstripZeros d).dropLast.take (p + 1).toNat)) (rstripZeros d).dropLast

theorem gdRuns_loop (p : Int) (hp : 0 ≤ p) (extra : Int) (d : List Char) (hr : GdRuns p extra d) :
    0 ≤ extra → ∀ k : Nat, 4300 ≤ p + extra + 2 + 3 * k → getdigitsLoop p (k + 1) extra = .ok d := by
  induction hr with
  | brk extra il ds hil hds htail =>
    intro _ k _
    simp [getdigitsLoop, hil, pyDivNearest_dn il 100 (by decide), hds, htail, bind, Except.bind]
  | cont extra il ds d hil hds htail _ ih =>
    intro he k hk
    have hstep : getdigitsLoop p (k + 1) extra = getdigitsLoop p k (extra + 3) := by
      simp [getdigitsLoop, hil, pyDivNearest_dn il 100 (by decide), hds, htail, bind, Except.bind]
    cases k with
    | zero =>
      have hbig := getdigitsLoop_big p extra 0 hp he (by omega)
      rw [hstep] at hbig; simp [getdigitsLoop] at hbig
    | succ k =>
      rw [hstep]; exact ih (by omega) k (by omega)

theorem getdigitsBody_proven : GetdigitsBody := by
  intro p st d hp hl hr
  rw [getdigits_large st p hp (by omega), gdRuns_loop p hp 3 d hr (by decide) 1499 (by omega)]

/-! ## `_dlog10`, `_dlog` -/

/-- `c *= 10**k` for `k >= 0`, else `c = _div_nearest(c, 10**-k)`, _pydecimal.py:5874-5877 and
:5907-5910. -/
def scaleOf (c k : Int) : Int := if 0 ≤ k then c * 10 ^ k.toNat else dn c (10 ^ (-k).toNat)

theorem dlogScale_val (c k : Int) : dlogScale c k = .ok (scaleOf c k) := by
  unfold dlogScale scaleOf
  by_cases hk : 0 ≤ k
  · simp [hk]
  · simp [show ¬ k ≥ 0 by omega, show ¬ 0 ≤ k by omega, pyDivNearest_pow10]

/-- `_dlog10(c, e, p)`, _pydecimal.py:5855-5887, for all ints and every `_log10_digits` cache
`st`, `c` within the int/str limit, with `P = p+2`, `f = e+l - (e+l >= 1)`, `M = 10**P`: for
`P <= 0` the result is `_div_nearest(_div_nearest(f, 10**-P), 100)` with the cache unchanged;
for `P > 0`, whenever `_ilog(c', M)` returns `log_d` on the rescaled `c' = scaleOf c (e+P-f)` and
`_log10_digits(P)` then returns a non-zero `log_10` leaving cache `s'`, the result is
`_div_nearest(f*M + _div_nearest(log_d*M, log_10), 100)` with cache `s'`. -/
def Dlog10Body : Prop :=
  ∀ (c e p0 : Int) (st : List Char), numDigits c.natAbs ≤ maxStrDigits →
    (p0 + 2 ≤ 0 →
      (pyDlog10 c e p0).run st = .ok (dn (dn (fOf c e) (10 ^ (-(p0 + 2)).toNat)) 100) st) ∧
    (0 < p0 + 2 → ∀ (r lg : Int) (s' : List Char),
      pyIlog (scaleOf c (e + (p0 + 2) - fOf c e)) (10 ^ (p0 + 2).toNat) = .ok r →
      (getdigits (p0 + 2)).run st = .ok lg s' → lg ≠ 0 →
      (pyDlog10 c e p0).run st =
        .ok (dn (fOf c e * 10 ^ (p0 + 2).toNat + dn (r * 10 ^ (p0 + 2).toNat) lg) 100) s')

theorem dlog10Body_proven : Dlog10Body := by
  intro c e p0 st hc
  refine ⟨fun hp => ?_, fun hp r lg s' hr hg hlg => ?_⟩
  · simp [pyDlog10, dlogF_ok c e hc, show ¬ (0 < p0 + 2) by omega, pyDivNearest_pow10,
      pyDivNearest_dn _ 100 (by decide), liftMS, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]
  · simp only [EStateM.run] at hg
    simp [pyDlog10, dlogF_ok c e hc, hp, dlogScale_val, hr, hg, pyDivNearest_dn' _ lg hlg,
      pyDivNearest_dn _ 100 (by decide), liftMS, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]

/-- `_dlog(c, e, p)`, _pydecimal.py:5889-5931, for all ints and every cache `st`, `c` within the
int/str limit, with `P = p+2`, `f = e+l - (e+l >= 1)`: `log_d` is `_ilog(scaleOf c (e+P-f), 10**P)`
for `P > 0`, else 0; for every such `log_d`, `f = 0` gives `_div_nearest(log_d, 100)` with the
cache unchanged; for `f != 0` (within the limit), `extra = len(str(abs(f)))-1`, `P + extra < 0`
gives the same; otherwise, whenever `_log10_digits(P+extra)` returns `d` leaving `s'`, the result
is `_div_nearest(_div_nearest(f*d, 10**extra) + log_d, 100)` with cache `s'`. -/
def DlogBody : Prop :=
  ∀ (c e p0 : Int) (st : List Char) (D : Int), numDigits c.natAbs ≤ maxStrDigits →
    (if 0 < p0 + 2 then pyIlog (scaleOf c (e + (p0 + 2) - fOf c e)) (10 ^ (p0 + 2).toNat)
      else .ok 0) = .ok D →
    (fOf c e = 0 → (pyDlog c e p0).run st = .ok (dn D 100) st) ∧
    (fOf c e ≠ 0 → numDigits (fOf c e).natAbs ≤ maxStrDigits →
      (p0 + 2 + ((numDigits (fOf c e).natAbs : Int) - 1) < 0 →
        (pyDlog c e p0).run st = .ok (dn D 100) st) ∧
      (∀ (d : Int) (s' : List Char),
        (getdigits (p0 + 2 + ((numDigits (fOf c e).natAbs : Int) - 1))).run st = .ok d s' →
        (pyDlog c e p0).run st =
          .ok (dn (dn (fOf c e * d) (10 ^ ((numDigits (fOf c e).natAbs : Int) - 1).toNat) + D) 100) s'))

theorem dlogBody_proven : DlogBody := by
  intro c e p0 st D hc hD
  have hD' : dlogD c e (p0 + 2) (fOf c e) = .ok D := by
    by_cases hp : 0 < p0 + 2
    · simp only [hp, ↓reduceIte] at hD
      simp [dlogD, hp, dlogScale_val, hD, bind, Except.bind]
    · simp only [hp, ↓reduceIte] at hD
      cases hD; exact dlogD_nonpos _ _ _ _ (by omega)
  have hF := dlogF_ok c e hc
  generalize fOf c e = f at *
  refine ⟨fun hf => ?_, fun hf hl => ⟨fun hneg => ?_, fun d s' hg => ?_⟩⟩
  · subst hf
    simp [pyDlog, hF, hD', pyDivNearest_dn _ 100 (by decide), liftMS, EStateM.run, bind, EStateM.bind,
      pure, EStateM.pure]
  · simp [pyDlog, hF, hD', hf, lenStr_natAbs f hl,
      show ¬ (0 ≤ p0 + 2 + ((numDigits f.natAbs : Int) - 1)) by omega, pyDivNearest_dn _ 100 (by decide),
      liftMS, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]
  · have hpos : 0 ≤ p0 + 2 + ((numDigits f.natAbs : Int) - 1) := by
      rcases Int.lt_or_le (p0 + 2 + ((numDigits f.natAbs : Int) - 1)) 0 with hneg | hpos
      · rw [getdigits_neg _ st hneg] at hg; cases hg
      · exact hpos
    simp only [EStateM.run] at hg
    simp [pyDlog, hF, hD', hf, lenStr_natAbs f hl, hpos, hg, pyDivNearest_pow10,
      pyDivNearest_dn _ 100 (by decide), liftMS, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]

/-! ## `_dexp` -/

/-- `_dexp(c, e, p)`, _pydecimal.py:6007-6041, for all ints and every cache `st`, `c` within the
int/str limit and `P = p+2` with `0 <= P < 4300` (below, `10**P` is a float, outside the int
model; above, `_iexp` raises, see `DexpExact`): with `extra = max(0, e + len(str(c)) - 1)`,
`q = P + extra`, `shift = e + q` and `cshift = c*10**shift` for `shift >= 0`, else the floor
`c // 10**-shift`, whenever `_log10_digits(q)` returns a non-zero `lg` leaving `s'` and
`_iexp(_div_nearest(cshift mod lg, 10**extra), 10**P)` returns `r`, the result is
`(_div_nearest(r, 1000), cshift // lg - P + 3)` with cache `s'`. -/
def DexpBody : Prop :=
  ∀ (c e p0 : Int) (st : List Char) (lg : Int) (s' : List Char) (r : Int),
    numDigits c.natAbs ≤ maxStrDigits → 0 ≤ p0 + 2 →
    (getdigits (dexpQ c e p0)).run st = .ok lg s' → lg ≠ 0 →
    pyIexp (dn ((if 0 ≤ e + dexpQ c e p0 then c * 10 ^ (e + dexpQ c e p0).toNat
        else c.fdiv (10 ^ (-(e + dexpQ c e p0)).toNat)).fmod lg)
        (10 ^ (max 0 (e + lenC c - 1)).toNat)) (10 ^ (p0 + 2).toNat) = .ok r →
    (pyDexp c e p0).run st = .ok (dn r 1000,
      (if 0 ≤ e + dexpQ c e p0 then c * 10 ^ (e + dexpQ c e p0).toNat
        else c.fdiv (10 ^ (-(e + dexpQ c e p0)).toNat)).fdiv lg - (p0 + 2) + 3) s'

theorem dexpBody_proven : DexpBody := by
  intro c e p0 st lg s' r hc hp hg hlg hr
  unfold dexpQ at hg hr ⊢
  simp only [EStateM.run] at hg
  by_cases hs : 0 ≤ e + (p0 + 2 + max 0 (e + lenC c - 1))
  · simp only [hs, ↓reduceIte] at hr
    simp [pyDexp, lenStr_ok c hc, show e + (p0 + 2 + max 0 (e + lenC c - 1)) ≥ 0 by omega, hg, hlg,
      pyDivNearest_pow10, pow10_ok _ hp, hr, pyDivNearest_dn _ 1000 (by decide), liftMS, EStateM.run,
      bind, EStateM.bind, pure, EStateM.pure]
  · simp only [hs, ↓reduceIte] at hr
    simp [pyDexp, lenStr_ok c hc, show ¬ e + (p0 + 2 + max 0 (e + lenC c - 1)) ≥ 0 by omega, hg, hlg,
      floorDiv, Int.ne_of_gt (tenPow_pos _), pyDivNearest_pow10, pow10_ok _ hp, hr,
      pyDivNearest_dn _ 1000 (by decide), liftMS, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]

/-! ## A cache miss that runs the loop twice (CPython 3.15.2) -/

/-- The first pass of `getdigits(409)` (`extra = 3`, `M = 10**414`) ends in `'000'`, so the loop
continues (_pydecimal.py:5960-5962); the second pass (`extra = 6`) ends in `'000278'` and breaks.
`GdRuns 409 3` holds of the second pass's digits, and `getdigits(409)` on a new instance returns
the 410-digit int and leaves the 412-digit cache, exactly as on 3.15.2. (409 is the only
`p < 1200` whose first pass ends in `'000'`.) -/
def GetdigitsTwoPass : Prop :=
  pyStrInt (dn 2302585092994045684017991454684364207601101488628772976033327900967572609677352480235997205089598298341967784042286248633409525465082806756666287369098781689482907208325554680843799894826233198528393505308965377732628846163366222287698219886746543667474404243274365155048934314939391479619404400222105101714174800368808401264708068556774321622835522011480466371565912137345074785694768346361679210180644507064800029 100) = .ok "23025850929940456840179914546843642076011014886287729760333279009675726096773524802359972050895982983419677840422862486334095254650828067566662873690987816894829072083255546808437998948262331985283935053089653777326288461633662222876982198867465436674744042432743651550489343149393914796194044002221051017141748003688084012647080685567743216228355220114804663715659121373450747856947683463616792101806445070648000".toList ∧
  GdRuns 409 3 "23025850929940456840179914546843642076011014886287729760333279009675726096773524802359972050895982983419677840422862486334095254650828067566662873690987816894829072083255546808437998948262331985283935053089653777326288461633662222876982198867465436674744042432743651550489343149393914796194044002221051017141748003688084012647080685567743216228355220114804663715659121373450747856947683463616792101806445070648000278".toList ∧
  msOut (getdigits 409) log10Init = .ok (23025850929940456840179914546843642076011014886287729760333279009675726096773524802359972050895982983419677840422862486334095254650828067566662873690987816894829072083255546808437998948262331985283935053089653777326288461633662222876982198867465436674744042432743651550489343149393914796194044002221051017141748003688084012647080685567743216228355220114804663715659121373450747856947683463616792101806445070648, "2302585092994045684017991454684364207601101488628772976033327900967572609677352480235997205089598298341967784042286248633409525465082806756666287369098781689482907208325554680843799894826233198528393505308965377732628846163366222287698219886746543667474404243274365155048934314939391479619404400222105101714174800368808401264708068556774321622835522011480466371565912137345074785694768346361679210180644507064800027".toList)

set_option maxHeartbeats 2000000 in
theorem getdigitsTwoPass_proven : GetdigitsTwoPass := by
  have h3 : pyIlog (10 * 10 ^ ((409 : Int) + 3 + 2).toNat) (10 ^ ((409 : Int) + 3 + 2).toNat) = .ok 2302585092994045684017991454684364207601101488628772976033327900967572609677352480235997205089598298341967784042286248633409525465082806756666287369098781689482907208325554680843799894826233198528393505308965377732628846163366222287698219886746543667474404243274365155048934314939391479619404400222105101714174800368808401264708068556774321622835522011480466371565912137345074785694768346361679210180644507064800029 := by
    decide +kernel
  have h6 : pyIlog (10 * 10 ^ ((409 : Int) + (3 + 3) + 2).toNat) (10 ^ ((409 : Int) + (3 + 3) + 2).toNat) = .ok 2302585092994045684017991454684364207601101488628772976033327900967572609677352480235997205089598298341967784042286248633409525465082806756666287369098781689482907208325554680843799894826233198528393505308965377732628846163366222287698219886746543667474404243274365155048934314939391479619404400222105101714174800368808401264708068556774321622835522011480466371565912137345074785694768346361679210180644507064800027753 := by
    decide +kernel
  have s3 : pyStrInt (dn 2302585092994045684017991454684364207601101488628772976033327900967572609677352480235997205089598298341967784042286248633409525465082806756666287369098781689482907208325554680843799894826233198528393505308965377732628846163366222287698219886746543667474404243274365155048934314939391479619404400222105101714174800368808401264708068556774321622835522011480466371565912137345074785694768346361679210180644507064800029 100) = .ok "23025850929940456840179914546843642076011014886287729760333279009675726096773524802359972050895982983419677840422862486334095254650828067566662873690987816894829072083255546808437998948262331985283935053089653777326288461633662222876982198867465436674744042432743651550489343149393914796194044002221051017141748003688084012647080685567743216228355220114804663715659121373450747856947683463616792101806445070648000".toList := by decide +kernel
  have s6 : pyStrInt (dn 2302585092994045684017991454684364207601101488628772976033327900967572609677352480235997205089598298341967784042286248633409525465082806756666287369098781689482907208325554680843799894826233198528393505308965377732628846163366222287698219886746543667474404243274365155048934314939391479619404400222105101714174800368808401264708068556774321622835522011480466371565912137345074785694768346361679210180644507064800027753 100) = .ok "23025850929940456840179914546843642076011014886287729760333279009675726096773524802359972050895982983419677840422862486334095254650828067566662873690987816894829072083255546808437998948262331985283935053089653777326288461633662222876982198867465436674744042432743651550489343149393914796194044002221051017141748003688084012647080685567743216228355220114804663715659121373450747856947683463616792101806445070648000278".toList := by decide +kernel
  have t3 : ("23025850929940456840179914546843642076011014886287729760333279009675726096773524802359972050895982983419677840422862486334095254650828067566662873690987816894829072083255546808437998948262331985283935053089653777326288461633662222876982198867465436674744042432743651550489343149393914796194044002221051017141748003688084012647080685567743216228355220114804663715659121373450747856947683463616792101806445070648000".toList).drop (("23025850929940456840179914546843642076011014886287729760333279009675726096773524802359972050895982983419677840422862486334095254650828067566662873690987816894829072083255546808437998948262331985283935053089653777326288461633662222876982198867465436674744042432743651550489343149393914796194044002221051017141748003688084012647080685567743216228355220114804663715659121373450747856947683463616792101806445070648000".toList).length - (3 : Int).toNat) =
      List.replicate (3 : Int).toNat '0' := by decide +kernel
  have t6 : ("23025850929940456840179914546843642076011014886287729760333279009675726096773524802359972050895982983419677840422862486334095254650828067566662873690987816894829072083255546808437998948262331985283935053089653777326288461633662222876982198867465436674744042432743651550489343149393914796194044002221051017141748003688084012647080685567743216228355220114804663715659121373450747856947683463616792101806445070648000278".toList).drop (("23025850929940456840179914546843642076011014886287729760333279009675726096773524802359972050895982983419677840422862486334095254650828067566662873690987816894829072083255546808437998948262331985283935053089653777326288461633662222876982198867465436674744042432743651550489343149393914796194044002221051017141748003688084012647080685567743216228355220114804663715659121373450747856947683463616792101806445070648000278".toList).length - ((3 : Int) + 3).toNat) ≠
      List.replicate ((3 : Int) + 3).toNat '0' := by decide +kernel
  have hb : GdRuns 409 (3 + 3) "23025850929940456840179914546843642076011014886287729760333279009675726096773524802359972050895982983419677840422862486334095254650828067566662873690987816894829072083255546808437998948262331985283935053089653777326288461633662222876982198867465436674744042432743651550489343149393914796194044002221051017141748003688084012647080685567743216228355220114804663715659121373450747856947683463616792101806445070648000278".toList := .brk (3 + 3) 2302585092994045684017991454684364207601101488628772976033327900967572609677352480235997205089598298341967784042286248633409525465082806756666287369098781689482907208325554680843799894826233198528393505308965377732628846163366222287698219886746543667474404243274365155048934314939391479619404400222105101714174800368808401264708068556774321622835522011480466371565912137345074785694768346361679210180644507064800027753 _ h6 s6 t6
  have hv : msOut (getdigits 409) log10Init = .ok (23025850929940456840179914546843642076011014886287729760333279009675726096773524802359972050895982983419677840422862486334095254650828067566662873690987816894829072083255546808437998948262331985283935053089653777326288461633662222876982198867465436674744042432743651550489343149393914796194044002221051017141748003688084012647080685567743216228355220114804663715659121373450747856947683463616792101806445070648, "2302585092994045684017991454684364207601101488628772976033327900967572609677352480235997205089598298341967784042286248633409525465082806756666287369098781689482907208325554680843799894826233198528393505308965377732628846163366222287698219886746543667474404243274365155048934314939391479619404400222105101714174800368808401264708068556774321622835522011480466371565912137345074785694768346361679210180644507064800027".toList) := by decide +kernel
  exact ⟨s3, .cont 3 2302585092994045684017991454684364207601101488628772976033327900967572609677352480235997205089598298341967784042286248633409525465082806756666287369098781689482907208325554680843799894826233198528393505308965377732628846163366222287698219886746543667474404243274365155048934314939391479619404400222105101714174800368808401264708068556774321622835522011480466371565912137345074785694768346361679210180644507064800029 _ _ h3 s3 t3 hb, hv⟩

end PyLean.Decimal

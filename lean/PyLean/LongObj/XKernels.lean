import PyLean.LongObj.Div
import PyLean.LongObj.LongAlloc

/-!
`x_mul` (Objects/longobject.c:3934-4029) and `x_divrem` (:3324-3453), CPython 3.15.2, with
every failure path: `long_alloc`'s OverflowError and MemoryError (`LongAlloc.lean`) and the
`SIGCHECK` at the top of each outer iteration (`#define SIGCHECK`, :116-119:
`if (PyErr_CheckSignals()) { ...; return NULL; }`, at :3960-3963 and :4012-4015 in `x_mul`,
:3387-3393 in `x_divrem`).

`PyErr_CheckSignals()` runs the Python-level handlers of pending signals; a handler can raise
(SIGINT's default handler raises KeyboardInterrupt) and then the kernel frees its buffers and
returns `NULL`. The oracle `sig i` is what the check at outer iteration `i` raises, `none`
when no handler runs or every handler returns. The digit arithmetic is the existing mirrors
`schoolLoop`/`mulRow`, `sqLoop`/`sqRow` (Mul.lean) and `divStep` (Knuth.lean); `xMul` and
`xDivrem` are the instances with no pending signal and ample memory.
-/

namespace PyLean.LongObj

open PyLean PyLean.MathInt

/-! ## Signals -/

/-- `SIGCHECK` at outer iteration `i`. -/
def sigcheck (sig : Nat → Option PyExc) (i : Nat) : Py Unit :=
  match sig i with
  | some e => .error e
  | none => .ok ()

/-- The first exception among the checks at iterations `i, i+1, ..., i+n-1`. -/
def firstSig (sig : Nat → Option PyExc) : Nat → Nat → Option PyExc
  | _, 0 => none
  | i, n + 1 =>
    match sig i with
    | some e => some e
    | none => firstSig sig (i + 1) n

/-- The outcome of a loop whose iterations all succeed with result `r`, when its checks
raise `o`. -/
def sigOr {α : Type} (o : Option PyExc) (r : α) : Py α :=
  match o with
  | some e => .error e
  | none => .ok r

theorem firstSig_succ (sig : Nat → Option PyExc) (i n : Nat) :
    firstSig sig i (n + 1) = match sig i with
      | some e => some e
      | none => firstSig sig (i + 1) n := rfl

theorem firstSig_none (i n : Nat) : firstSig (fun _ => none) i n = none := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => exact ih (i + 1)

/-! ## `x_mul` -/

/-- The gradeschool outer loop with `SIGCHECK` (:4005-4026, the check at :4012-4015). -/
def schoolLoopS (sig : Nat → Option PyExc) (bs : List Nat) :
    Nat → List Nat → List Nat → Py (List Nat)
  | _, [], zs => .ok zs
  | i, f :: as, zs =>
    sigcheck sig i >>= fun _ =>
    mulRow f zs bs 0 >>= fun zs' =>
    match zs' with
    | z0 :: t => schoolLoopS sig bs (i + 1) as t >>= fun r => pure (z0 :: r)
    | [] => .error cOverflow

/-- The squaring outer loop with `SIGCHECK` (:3954-4002, the check at :3960-3963). -/
def sqLoopS (sig : Nat → Option PyExc) : Nat → List Nat → List Nat → Py (List Nat)
  | _, [], zs => .ok zs
  | i, f :: as, zs =>
    sigcheck sig i >>= fun _ =>
    sqRow f as zs >>= fun r =>
    match r with
    | z0 :: z1 :: t => sqLoopS sig (i + 1) as t >>= fun s => pure (z0 :: z1 :: s)
    | _ => .error cOverflow

/-- `x_mul(a, b)`, longobject.c:3934-4029: `long_alloc(size_a + size_b)` (:3941-3943),
the zeroed digits (:3945), the squaring path when `a == b` (:3946-4003) or the gradeschool
path (:4004-4027), each outer iteration starting with `SIGCHECK`, then `long_normalize`
(:4028). `same` is the pointer test `a == b`. -/
def xMulS (env : AllocEnv) (sig : Nat → Option PyExc) (same : Bool) (a b : List Nat) :
    Py (List Nat) :=
  allocM env (a.length + b.length) >>= fun _ =>
  let z := List.replicate (a.length + b.length) 0
  (if same then sqLoopS sig 0 a z else schoolLoopS sig b 0 a z) >>= fun r =>
  pure (normalize r)

theorem schoolLoopS_of (sig : Nat → Option PyExc) (bs : List Nat) :
    ∀ (as zs r : List Nat) (i : Nat), schoolLoop bs as zs = .ok r →
      schoolLoopS sig bs i as zs = sigOr (firstSig sig i as.length) r
  | [], zs, r, i, h => by
    simp only [schoolLoop] at h
    cases h; rfl
  | f :: as, zs, r, i, h => by
    simp only [schoolLoop] at h
    cases hrow : mulRow f zs bs 0 with
    | error e => rw [hrow] at h; cases h
    | ok zs' =>
      rw [hrow] at h
      simp only [bind_ok] at h
      match zs', h with
      | z0 :: t, h =>
        dsimp only at h
        cases hl : schoolLoop bs as t with
        | error e => rw [hl] at h; cases h
        | ok s =>
          rw [hl] at h
          simp only [bind_ok, pure_ok] at h
          cases h
          have ih := schoolLoopS_of sig bs as t s (i + 1) hl
          simp only [schoolLoopS, sigcheck, List.length_cons, firstSig_succ]
          cases hs : sig i with
          | some e => rfl
          | none =>
            simp only [bind_ok, hrow, ih]
            cases firstSig sig (i + 1) as.length <;> rfl
      | [], h => cases h

theorem sqLoopS_of (sig : Nat → Option PyExc) :
    ∀ (as zs r : List Nat) (i : Nat), sqLoop as zs = .ok r →
      sqLoopS sig i as zs = sigOr (firstSig sig i as.length) r
  | [], zs, r, i, h => by
    simp only [sqLoop] at h
    cases h; rfl
  | f :: as, zs, r, i, h => by
    simp only [sqLoop] at h
    cases hrow : sqRow f as zs with
    | error e => rw [hrow] at h; cases h
    | ok r0 =>
      rw [hrow] at h
      simp only [bind_ok] at h
      match r0, h with
      | z0 :: z1 :: t, h =>
        dsimp only at h
        cases hl : sqLoop as t with
        | error e => rw [hl] at h; cases h
        | ok s =>
          rw [hl] at h
          simp only [bind_ok, pure_ok] at h
          cases h
          have ih := sqLoopS_of sig as t s (i + 1) hl
          simp only [sqLoopS, sigcheck, List.length_cons, firstSig_succ]
          cases hs : sig i with
          | some e => rfl
          | none =>
            simp only [bind_ok, hrow, ih]
            cases firstSig sig (i + 1) as.length <;> rfl
      | [], h => cases h
      | [_], h => cases h

theorem allocM_le {env : AllocEnv} {n : Nat} (h : allocM env n = .ok ()) : n ≤ maxLongDigits := by
  unfold allocM longAllocR at h
  by_cases hn : n > maxLongDigits
  · rw [if_pos hn] at h; cases h
  · omega

theorem sigOr_bind {α β : Type} (o : Option PyExc) (r : α) (f : α → β) :
    (sigOr o r >>= fun x => pure (f x)) = sigOr o (f r) := by
  cases o <;> rfl

/-- `x_mul(a, b)` for every pair of digit vectors (`same` only for one object), every
allocator and every signal: the allocation's OverflowError or MemoryError first; then the
first exception a signal handler raises at the start of an outer iteration, one per digit of
`a` on both paths; otherwise the canonical digits of the product, with no `twodigits`
overflow and no store outside `z`. -/
def XMulExactS : Prop :=
  ∀ (env : AllocEnv) (sig : Nat → Option PyExc) (same : Bool) (a b : List Nat),
    IsDigits a → IsDigits b → (same = true → a = b) →
    xMulS env sig same a b =
      (allocM env (a.length + b.length) >>= fun _ =>
        sigOr (firstSig sig 0 a.length) (digitsOf (val a * val b)))

theorem xMulExactS_proven : XMulExactS := by
  intro env sig same a b ha hb hsame
  unfold xMulS
  cases hal : allocM env (a.length + b.length) with
  | error e => rfl
  | ok u =>
    cases u
    have hs := allocM_le hal
    have hold := xMul_spec ha hb hsame hs
    unfold xMul at hold
    rw [longAlloc_ok hs] at hold
    simp only [bind_ok] at hold ⊢
    cases same with
    | true =>
      simp only [ite_true] at hold ⊢
      cases hl : sqLoop a (List.replicate (a.length + b.length) 0) with
      | error e => rw [hl] at hold; cases hold
      | ok r =>
        rw [hl] at hold
        simp only [bind_ok, pure_ok] at hold
        rw [sqLoopS_of sig a _ r 0 hl, sigOr_bind, Except.ok.inj hold]
    | false =>
      simp only [Bool.false_eq_true, ite_false] at hold ⊢
      cases hl : schoolLoop b a (List.replicate (a.length + b.length) 0) with
      | error e => rw [hl] at hold; cases hold
      | ok r =>
        rw [hl] at hold
        simp only [bind_ok, pure_ok] at hold
        rw [schoolLoopS_of sig b a _ r 0 hl, sigOr_bind, Except.ok.inj hold]

/-- With no pending signal and memory available, `xMulS` is `xMul`, the model `k_mul` and
`long_mul` call. -/
theorem xMulS_quiet (env : AllocEnv) (henv : env.ample) (same : Bool) (a b : List Nat) :
    (∃ r, xMul same a b = .ok r) → xMulS env (fun _ => none) same a b = xMul same a b := by
  rintro ⟨r, hr⟩
  unfold xMulS
  unfold xMul at hr ⊢
  cases hl : longAlloc (a.length + b.length) with
  | error e => rw [hl] at hr; cases hr
  | ok u =>
    have hs : a.length + b.length ≤ maxLongDigits := by
      unfold longAlloc at hl; split at hl
      · cases hl
      · omega
    have hal : allocM env (a.length + b.length) = .ok () :=
      ((longAllocExact_proven.2.2.1 env _ henv).2 (longAlloc_ok hs))
    rw [hal]
    rw [hl] at hr
    simp only [bind_ok] at hr ⊢
    cases same with
    | true =>
      simp only [ite_true] at hr ⊢
      cases hq : sqLoop a (List.replicate (a.length + b.length) 0) with
      | error e => rw [hq] at hr; cases hr
      | ok r' =>
        rw [sqLoopS_of _ a _ r' 0 hq, firstSig_none]
        rfl
    | false =>
      simp only [Bool.false_eq_true, ite_false] at hr ⊢
      cases hq : schoolLoop b a (List.replicate (a.length + b.length) 0) with
      | error e => rw [hq] at hr; cases hr
      | ok r' =>
        rw [schoolLoopS_of _ b a _ r' 0 hq, firstSig_none]
        rfl

/-! ## `x_divrem` -/

/-- `d = PyLong_SHIFT - bit_length_digit(w1->ob_digit[size_w-1])`, longobject.c:3358, with
`bl` the bit-length function. -/
def xdD (bl : Nat → Nat) (w1 : List Nat) : Nat := 30 - bl (w1.getD (w1.length - 1) 0)

/-- The shifted dividend after :3360-3364: `v_lshift(v, v1, size_v, d)`, extended by the
carry when it is non-zero or the top digit is not below `w`'s (:3361-3364). -/
def xdV (d : Nat) (v1 w : List Nat) (sw : Nat) : List Nat :=
  if (vLshiftGo d v1 0).2 ≠ 0 ∨ (vLshiftGo d v1 0).1.getD (v1.length - 1) 0 ≥ w.getD (sw - 1) 0
  then (vLshiftGo d v1 0).1 ++ [(vLshiftGo d v1 0).2] else (vLshiftGo d v1 0).1

/-- The outer loop of `x_divrem` with its `SIGCHECK` (:3383-3444, the check at :3387-3393):
`i` counts iterations, `low` the digits still to bring down, `rem` is `vk[1:size_w+1]`. -/
def divLoopS (sig : Nat → Option PyExc) (w : List Nat) (wm1 wm2 : Nat) :
    Nat → List Nat → List Nat → List Nat → Py (List Nat × List Nat)
  | _, [], rem, acc => .ok (acc, rem)
  | i, d :: low, rem, acc =>
    sigcheck sig i >>= fun _ =>
    divStep w wm1 wm2 (d :: rem) >>= fun p =>
    divLoopS sig w wm1 wm2 (i + 1) low p.2 (p.1 :: acc)

/-- `x_divrem(v1, w1, &prem)`, longobject.c:3324-3453: `long_alloc(size_v+1)` (:3344-3348),
`long_alloc(size_w)` (:3349-3354), the normalizing shift by `d` (:3358-3365),
`k = size_v - size_w` (:3369), `long_alloc(k)` (:3371-3376; 3.15 stores `ob_digit[0] = 0`
at :3377, which only matters for `k = 0` and leaves the normalized quotient 0), the loop with
`SIGCHECK`, Algorithm D's digit step, the unshift of the remainder (:3447) and both
`long_normalize` calls (:3451-3452). -/
def xDivremS (env : AllocEnv) (sig : Nat → Option PyExc) (v1 w1 : List Nat) :
    Py (List Nat × List Nat) :=
  allocM env (v1.length + 1) >>= fun _ =>
  allocM env w1.length >>= fun _ =>
  let d := xdD bitLengthDigitC w1
  let w := (vLshiftGo d w1 0).1
  let v := xdV d v1 w w1.length
  let k := v.length - w1.length
  allocM env k >>= fun _ =>
  divLoopS sig w (w.getD (w1.length - 1) 0) (w.getD (w1.length - 2) 0) 0 (v.take k).reverse
    (v.drop k) [] >>= fun p =>
  pure (normalize p.1, normalize (vRshiftGo d p.2).1)

/-- The existing `xDivrem` in the shape of `xDivremS`. -/
theorem xDivrem_alt (v1 w1 : List Nat) : xDivrem v1 w1 =
    (longAlloc (v1.length + 1) >>= fun _ =>
    longAlloc w1.length >>= fun _ =>
    let d := xdD bitLength w1
    let w := (vLshiftGo d w1 0).1
    let v := xdV d v1 w w1.length
    let k := v.length - w1.length
    longAlloc k >>= fun _ =>
    divLoop w (w.getD (w1.length - 1) 0) (w.getD (w1.length - 2) 0) (v.take k).reverse
      (v.drop k) [] >>= fun p =>
    pure (normalize p.1, normalize (vRshiftGo d p.2).1)) := rfl

theorem divLoopS_of (sig : Nat → Option PyExc) (w : List Nat) (wm1 wm2 : Nat) :
    ∀ (low rem acc : List Nat) (i : Nat) (res : List Nat × List Nat),
      divLoop w wm1 wm2 low rem acc = .ok res →
      divLoopS sig w wm1 wm2 i low rem acc = sigOr (firstSig sig i low.length) res
  | [], rem, acc, i, res, h => by
    simp only [divLoop] at h
    cases h; rfl
  | d :: low, rem, acc, i, res, h => by
    simp only [divLoop] at h
    cases hs : divStep w wm1 wm2 (d :: rem) with
    | error e => rw [hs] at h; cases h
    | ok p =>
      rw [hs] at h
      simp only [bind_ok] at h
      have ih := divLoopS_of sig w wm1 wm2 low p.2 (p.1 :: acc) (i + 1) res h
      simp only [divLoopS, sigcheck, List.length_cons, firstSig_succ]
      cases sig i with
      | some e => rfl
      | none => simp only [bind_ok, hs, ih]

theorem getD_top : ∀ (n : Nat) (l : List Nat), IsDigits l → l.length = n + 1 →
    l.getD n 0 = val l / 2 ^ (30 * n)
  | 0, [x], _, _ => by simp
  | n + 1, x :: t, h, hl => by
    have ⟨hx, ht⟩ := isDigits_cons.1 h
    have ih := getD_top n t ht (by simpa using hl)
    simp only [List.getD_cons_succ, ih, val_cons]
    rw [show 30 * (n + 1) = 30 + 30 * n by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul]
    congr 1
    rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos 30), Nat.div_eq_of_lt hx, Nat.zero_add]

/-- The number of outer iterations of `x_divrem`, in terms of the values: with
`d = 30 - bit_length(top digit of w)`, `size_v - size_w` plus one when the top digit of
`v * 2**d` (counting `size_v` digits) is at least that of `w * 2**d`. -/
def xdIters (v1 w1 : List Nat) : Nat :=
  let d := 30 - bitLength (w1.getD (w1.length - 1) 0)
  v1.length - w1.length +
    (if (val w1 * 2 ^ d) / 2 ^ (30 * (w1.length - 1)) ≤ (val v1 * 2 ^ d) / 2 ^ (30 * (v1.length - 1))
     then 1 else 0)

theorem xd_k_eq {v1 w1 : List Nat} (hv : IsDigits v1) (hw : IsDigits w1) (nw : Normal w1)
    (h2 : 2 ≤ w1.length) (hle : w1.length ≤ v1.length) :
    (xdV (xdD bitLength w1) v1 (vLshiftGo (xdD bitLength w1) w1 0).1 w1.length).length
      - w1.length = xdIters v1 w1 := by
  have hne : w1 ≠ [] := by intro h; simp [h] at h2
  obtain ⟨l, top, hl⟩ : ∃ l t, w1 = l ++ [t] :=
    ⟨w1.dropLast, w1.getLast hne, (List.dropLast_concat_getLast hne).symm⟩
  have htop0 : top ≠ 0 := by
    have := nw hne
    simpa [hl] using this
  have hdl : IsDigits l := (isDigits_append.1 (hl ▸ hw)).1
  have htop : top < 2 ^ 30 := (isDigits_cons.1 (isDigits_append.1 (hl ▸ hw)).2).1
  have hgetTop : w1.getD (w1.length - 1) 0 = top := by
    subst hl; simp [List.getD]
  have hlenl : w1.length = l.length + 1 := by subst hl; simp
  obtain ⟨b1, b2⟩ := bitLength_bounds top (by omega)
  have hbl : bitLength top ≤ 30 := bitLength_le_of_lt' htop
  have hbl1 : 1 ≤ bitLength top := ((bitLength_facts top).2.1 (by omega)).2
  unfold xdIters xdD xdV
  simp only [hgetTop]
  generalize hdd : 30 - bitLength top = d
  have hd : d < 30 := by omega
  have hdp : bitLength top + d = 30 := by omega
  have hp : 0 < 2 ^ d := Nat.pow_pos (by decide)
  obtain ⟨wd, wlen, wc, wv⟩ := vLshiftGo_spec hd w1 0 hw hp
  obtain ⟨vd, vlen, vc, vv⟩ := vLshiftGo_spec hd v1 0 hv hp
  simp only [Nat.add_zero] at wv vv
  generalize hwp : vLshiftGo d w1 0 = pw at *
  generalize hvp : vLshiftGo d v1 0 = pv at *
  obtain ⟨w, c0⟩ := pw
  obtain ⟨v, carry⟩ := pv
  simp only at wd wlen wc wv vd vlen vc vv ⊢
  -- the shifted divisor has no carry
  generalize hX1 : 2 ^ (30 * l.length) = X1 at *
  have hW : val w1 = val l + X1 * top := by
    rw [hl, val_append, hX1]; simp
  have hlX : val l < X1 := by rw [← hX1]; exact val_lt hdl
  have hPn : 2 ^ (30 * w1.length) = X1 * 2 ^ 30 := by
    rw [hlenl, show 30 * (l.length + 1) = 30 * l.length + 30 by omega, Nat.pow_add, hX1]
  have hshift : val w1 * 2 ^ d < X1 * 2 ^ 30 := by
    have a1 : (top + 1) * 2 ^ d ≤ 2 ^ bitLength top * 2 ^ d := Nat.mul_le_mul_right _ b2
    rw [← Nat.pow_add, hdp] at a1
    have a2 : val w1 < X1 * (top + 1) := by
      rw [hW, Nat.mul_add, Nat.mul_one]; omega
    calc val w1 * 2 ^ d < X1 * (top + 1) * 2 ^ d := Nat.mul_lt_mul_of_pos_right a2 hp
      _ = X1 * ((top + 1) * 2 ^ d) := Nat.mul_assoc _ _ _
      _ ≤ X1 * 2 ^ 30 := Nat.mul_le_mul_left _ a1
  have hc0 : c0 = 0 := by
    rcases Nat.eq_zero_or_pos c0 with h | h
    · exact h
    · rw [hPn] at wv
      have := Nat.mul_le_mul_left (X1 * 2 ^ 30) h
      omega
  subst hc0
  simp only [Nat.mul_zero, Nat.add_zero] at wv
  -- top digits as quotients
  have hy : w.getD (w1.length - 1) 0 = (val w1 * 2 ^ d) / 2 ^ (30 * (w1.length - 1)) := by
    rw [← wv]
    exact getD_top _ w wd (by omega)
  have hyB : w.getD (w1.length - 1) 0 < 2 ^ 30 := by
    rw [getD_top _ w wd (by omega)]
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add,
      show 30 + 30 * (w1.length - 1) = 30 * w.length by omega]
    exact val_lt wd
  have hx : v.getD (v1.length - 1) 0 = val v / 2 ^ (30 * (v1.length - 1)) :=
    getD_top _ v vd (by omega)
  have hV : (val v1 * 2 ^ d) / 2 ^ (30 * (v1.length - 1)) =
      v.getD (v1.length - 1) 0 + 2 ^ 30 * carry := by
    rw [hx, ← vv, show 30 * v1.length = 30 * (v1.length - 1) + 30 by omega, Nat.pow_add,
      Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _)]
  rw [← hy, hV]
  have hB : 0 < 2 ^ 30 := Nat.two_pow_pos 30
  by_cases hc : carry ≠ 0 ∨ v.getD (v1.length - 1) 0 ≥ w.getD (w1.length - 1) 0
  · rw [if_pos hc]
    have : w.getD (w1.length - 1) 0 ≤ v.getD (v1.length - 1) 0 + 2 ^ 30 * carry := by
      rcases hc with hc | hc
      · have : 2 ^ 30 ≤ 2 ^ 30 * carry := Nat.le_mul_of_pos_right _ (by omega)
        omega
      · omega
    rw [if_pos this]
    simp [vlen]
    omega
  · rw [if_neg hc]
    have hc0 : carry = 0 := by omega
    have : ¬ (w.getD (w1.length - 1) 0 ≤ v.getD (v1.length - 1) 0 + 2 ^ 30 * carry) := by
      rw [hc0]; omega
    rw [if_neg this]
    omega

/-- `x_divrem(v1, w1)` for every dividend and divisor in its documented precondition
(`2 <= size(w1) <= size(v1)`, longobject.c:3320-3321; digit vectors with a normalized
divisor, and at most `MAX_LONG_DIGITS` digits, the type invariant of an int), every allocator
and every signal: the three allocations' OverflowError or MemoryError in order (`size_v + 1`,
`size_w`, then the quotient's `k` digits), then the first exception a signal handler raises at
the start of one of the `k` outer iterations, otherwise `v // w` and `v % w` exactly.
`k` is `xdIters`: `size_v - size_w`, plus one when the top digit of `v * 2**d` is not below
that of `w * 2**d`. -/
def XDivremExactS : Prop :=
  ∀ (env : AllocEnv) (sig : Nat → Option PyExc) (v w : List Nat),
    IsDigits v → IsDigits w → Normal w → 2 ≤ w.length → w.length ≤ v.length →
    v.length ≤ maxLongDigits →
    xDivremS env sig v w =
      (allocM env (v.length + 1) >>= fun _ =>
        allocM env w.length >>= fun _ =>
        allocM env (xdIters v w) >>= fun _ =>
        sigOr (firstSig sig 0 (xdIters v w)) (digitsOf (val v / val w), digitsOf (val v % val w)))

theorem xDivremExactS_proven : XDivremExactS := by
  intro env sig v1 w1 hv hw nw h2 hle _
  unfold xDivremS
  cases ha1 : allocM env (v1.length + 1) with
  | error e => rfl
  | ok u =>
    cases u
    have hs := allocM_le ha1
    simp only [bind_ok]
    cases ha2 : allocM env w1.length with
    | error e => rfl
    | ok u =>
      cases u
      simp only [bind_ok]
      have htopd : w1.getD (w1.length - 1) 0 < 2 ^ 64 := by
        have hne : w1.getD (w1.length - 1) 0 ∈ w1 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
          exact List.getElem_mem _
        exact Nat.lt_of_lt_of_le (hw _ hne) (by decide)
      have hD : xdD bitLengthDigitC w1 = xdD bitLength w1 := by
        unfold xdD; rw [bitLengthDigitC_eq htopd]
      have hold := xDivrem_spec hv hw nw h2 hle hs
      rw [xDivrem_alt, longAlloc_ok hs, longAlloc_ok (by omega)] at hold
      simp only [bind_ok] at hold
      have hK := xd_k_eq hv hw nw h2 hle
      rw [hD, ← hK]
      generalize xdD bitLength w1 = d at hold ⊢
      generalize (vLshiftGo d w1 0).1 = w at hold ⊢
      generalize xdV d v1 w w1.length = v at hold ⊢
      have hkle : v.length - w1.length ≤ v.length := Nat.sub_le _ _
      generalize v.length - w1.length = k at hold hkle ⊢
      cases ha3 : allocM env k with
      | error e => rfl
      | ok u =>
        cases u
        simp only [bind_ok]
        rw [longAlloc_ok (allocM_le ha3)] at hold
        simp only [bind_ok] at hold
        cases hl : divLoop w (w.getD (w1.length - 1) 0) (w.getD (w1.length - 2) 0)
            (List.take k v).reverse (List.drop k v) [] with
        | error e => rw [hl] at hold; cases hold
        | ok p =>
          rw [hl] at hold
          simp only [bind_ok, pure_ok] at hold
          rw [divLoopS_of _ _ _ _ _ _ _ 0 p hl, sigOr_bind, ← Except.ok.inj hold]
          simp [List.length_reverse, List.length_take, Nat.min_eq_left hkle]

end PyLean.LongObj

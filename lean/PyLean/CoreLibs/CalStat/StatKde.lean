import PyLean.CoreLibs.CalStat.StatLast

/-!
# `kde` and `kde_random`, Lib/statistics.py:936-1137 (CPython 3.15.2)

`kde(...)` is modelled as what it does when called (`kdeMake`): the checks, the kernel spec looked up
in the table the nine `register` decorations build (`kernelTable`), and, for a kernel with bounded
support, `sample = sorted(data)` and `bandwidth = h * support` computed then; the closure's
`__doc__`. Each call of the returned function (`kdeCall`) sees the list `data` as it is at that
moment and the closure state (`n`, `sample`), which it may refresh (`nonlocal`, :1067-1070 and
:1077-1080). `kde_random(...)` (`kdeRandomMake`) does the same checks, takes `invcdf`, then
`_random.Random(seed)` (the abstract outcome `init`); each call (`kdeRandCall`) is `prng.choice(data)`
(`Random.choice`, Lib/random.py:347-354, through `_randbelow_with_getrandbits`, :245-252), then
`prng.random()`, then `invcdf`, then `h * ...` and `+`. The generator `R` is a parameter: any
`getrandbits`/`random` state machine.

Scope limits: the kernels take `float(t)` for `t = (x - x_i) / h`, which is `t` itself whenever `x`,
the data and `h` are ints and floats (the documented types; `/` then gives a float); a `Decimal` or
`IntEnum` `h` has no rendered `repr` (`__doc__` is `none`, the bandwidth message keeps its `~`).
-/

namespace PyLean.CoreLibs.CalStat

open PyLean
open PyLean.ListSort (PLt)

/-! ## Shared checks, statistics.py:1036-1048 and :1115-1126 -/

/-- `h <= 0.0`: Objects/object.c `do_richcompare`: a Decimal NaN signals `InvalidOperation`, a value
with no order against a float is the `TypeError` naming `'<='`. -/
def hLeZero (h : Val) : Py Bool :=
  match h with
  | .dec .nan | .dec .snan => .error invalidOp
  | h =>
    if h.ordered then .ok (vle h (.flt Flt.pz))
    else .error (.typeError s!"'<=' not supported between instances of '{h.tyName}' and 'float'")

/-- `repr(int)` with the 4300-digit limit (Objects/longobject.c `long_to_decimal_string_internal`). -/
def intReprPy (i : Int) : Py String :=
  let s := toString i.natAbs
  if s.length > 4300 then
    .error (.valueError "Exceeds the limit (4300 digits) for integer string conversion; use sys.set_int_max_str_digits() to increase the limit")
  else .ok (if i < 0 then "-" ++ s else s)

/-- `repr(h)` for an `int` (or plain subclass), `bool`, `float` (or subclass) or `Fraction` (or
subclass: `Fraction.__repr__` prints `type(self).__name__`); `none` where it is not modelled. -/
def reprN (h : PyN) : Option (Py String) :=
  match h.v with
  | .int i =>
    if h.cls.name = "bool" then some (.ok (if i = 0 then "False" else "True"))
    else if h.cls.members.isSome then none
    else some (intReprPy i)
  | .flt x => some (.ok (fltRepr x))
  | .frac q => some (.ok s!"{h.cls.name}({q.num}, {q.den})")
  | _ => none

/-- `StatisticsError(f'Bandwidth h must be positive, not {h=!r}')`: `repr(h)` can itself raise. -/
def hErr (h : PyN) : Py PyExc :=
  match reprN h with
  | some (.ok r) => .ok (statErr s!"Bandwidth h must be positive, not h={r}")
  | some (.error e) => .error e
  | none => .ok (statErr "~Bandwidth h must be positive, not h=")

/-- A `str` whose `repr` is `'...'` with no escapes. -/
def plainStr (k : String) : Bool :=
  k.toList.all (fun c => 32 ≤ c.toNat && c.toNat < 127 && c != '\'' && c != '\\')

def kernelErr (k : String) : PyExc :=
  if plainStr k then statErr s!"Unknown kernel name: '{k}'" else statErr s!"~Unknown kernel name: '{k}'"

/-- The checks: empty data, `isinstance(data[0], (int, float))`, `h <= 0.0`, the kernel name. -/
def kdeChecks (L : Libm) (data : List PyN) (h : PyN) (kernel : String) : Py Kernel := do
  if data.length = 0 then throw (statErr "Empty data sequence")
  let d0 := pick data 0
  if !(isSubclass d0.cls clsInt || isSubclass d0.cls clsFloat) then
    throw (.typeError "Data sequence must contain ints or floats")
  if ← hLeZero h.v then throw (← hErr h)
  match kernelTable L kernel with
  | none => throw (kernelErr kernel)
  | some k => return k

/-- `sorted(xs)` of numbers with the fallible `<` (`vltPy`). -/
def sortedV (xs : List PyN) : Py (List PyN) :=
  match ListSort.listSortCntF (fun a b => vltPy a.v b.v) xs false with
  | (r, _, none) => .ok r
  | (_, _, some e) => .error e

/-- `f.__doc__` for a closure of kind `what` (`PDF estimate`, `CDF estimate`, `Random KDE
selection`). -/
def kdeDoc (what : String) (h : PyN) (kernel : String) : Py (Option String) :=
  match reprN h with
  | some r => do
    let r ← r
    return some s!"{what} with h={r} and kernel='{kernel}'"
  | none => .ok none

/-! ## `kde` -/

/-- The function `kde` returns, with its closure state. -/
structure KdeFn where
  kernel : Kernel
  h : Val
  cumulative : Bool
  /-- `bandwidth = h * support`; `none` for an unbounded kernel. -/
  bw : Option Val
  n : Nat
  sample : List PyN
  doc : Option String

/-- `kde(data, h, kernel, cumulative=cumulative)`. -/
def kdeMake (L : Libm) (data : List PyN) (h : PyN) (kernel : String) (cumulative : Bool) : Py KdeFn := do
  let k ← kdeChecks L data h kernel
  match k.support with
  | none =>
    let doc ← kdeDoc (if cumulative then "CDF estimate" else "PDF estimate") h kernel
    return ⟨k, h.v, cumulative, none, data.length, [], doc⟩
  | some s =>
    let sample ← sortedV data
    let bw ← vmul h.v (.flt s)
    let doc ← kdeDoc (if cumulative then "CDF estimate" else "PDF estimate") h kernel
    return ⟨k, h.v, cumulative, some bw, data.length, sample, doc⟩

/-- The terms of `sum(K((x - x_i) / h) for x_i in xs)`: the generator is consumed by `sum`, each
`(x - x_i) / h` computed just before its kernel call. -/
def kTerms (K : Flt → Py Flt) (h x : Val) (xs : List PyN) : Py (List Flt) :=
  xs.mapM (fun p => do K (← toFloat (← vdiv (← vsub x p.v) h)))

/-- One call `f(x)` with `data` as it is now: the result and the closure state afterwards. -/
def kdeCall (c : KdeFn) (data : List PyN) (x : Val) : Py Val × KdeFn :=
  let K := if c.cumulative then c.kernel.cdf else c.kernel.pdf
  match c.bw with
  | none =>
    -- :1055-1059
    ((do
      let vals ← kTerms K c.h x data
      if c.cumulative then vdiv (sumF 0 vals) (.int data.length)
      else vdiv (sumF 0 vals) (← vmul (.int data.length) c.h)), c)
  | some bw =>
    -- :1066-1084: the refresh, then the window
    match (if data.length != c.n then
        (fun s => { c with sample := s, n := data.length }) <$> sortedV data
      else .ok c) with
    | .error e => (.error e, c)
    | .ok c' =>
      ((do
        let i ← bisectLeftF (fun a b => vltPy a.v b.v) c'.sample (← vsub x bw).toN
        let j ← bisectRightF (fun a b => vltPy a.v b.v) c'.sample (← vadd x bw).toN
        let vals ← kTerms K c.h x ((c'.sample.take j).drop i)
        if c.cumulative then vdiv (sumF i vals) (.int c'.n)
        else vdiv (sumF 0 vals) (← vmul (.int c'.n) c.h)), c')

/-- `kde(...)` followed by calls `f(x_k)` with `data` set to `d_k` before each. -/
def kdeCalls : KdeFn → List (List PyN × Val) → List (Py Val)
  | _, [] => []
  | c, (d, x) :: rest => (kdeCall c d x).1 :: kdeCalls (kdeCall c d x).2 rest

/-- `kde` whole: `kde(data, h, kernel, cumulative)` for every list, `h`, kernel name and flag: the four
checks in source order (with `repr(h)` in the bandwidth message, itself able to raise), the spec from
the registered table; for an unbounded kernel nothing more; for a bounded one `sorted(data)` then
`h * support`, both at this point; then `__doc__` (`repr(h)` again). And every call: an unbounded
kernel sums `K((x - x_i)/h)` over the current `data` and divides by `len(data) * h` (pdf) or
`len(data)` (cdf); a bounded one re-sorts when `len(data)` changed (state updated before the window
is computed, kept if `sorted` raises), takes `i = bisect_left(sample, x - bandwidth)` and
`j = bisect_right(sample, x + bandwidth)`, sums over `sample[i:j]` (the cdf starting from `i`) and
divides by `n * h` or `n`. Finally a call with an unchanged length leaves the state as it was. -/
def KdeExact : Prop :=
  (∀ (L : Libm) (data : List PyN) (h : PyN) (kernel : String),
    kdeChecks L data h kernel = do
      if data.length = 0 then throw (statErr "Empty data sequence")
      if !(isSubclass (pick data 0).cls clsInt || isSubclass (pick data 0).cls clsFloat) then
        throw (.typeError "Data sequence must contain ints or floats")
      if ← hLeZero h.v then throw (← hErr h)
      match kernelTable L kernel with
      | none => throw (kernelErr kernel)
      | some k => return k) ∧
  (∀ (L : Libm) (data : List PyN) (h : PyN) (kernel : String) (cumulative : Bool),
    kdeMake L data h kernel cumulative = do
      let k ← kdeChecks L data h kernel
      match k.support with
      | none =>
        let doc ← kdeDoc (if cumulative then "CDF estimate" else "PDF estimate") h kernel
        return ⟨k, h.v, cumulative, none, data.length, [], doc⟩
      | some s =>
        let sample ← sortedV data
        let bw ← vmul h.v (.flt s)
        let doc ← kdeDoc (if cumulative then "CDF estimate" else "PDF estimate") h kernel
        return ⟨k, h.v, cumulative, some bw, data.length, sample, doc⟩) ∧
  (∀ (c : KdeFn) (data : List PyN) (x : Val), c.bw = none →
    kdeCall c data x =
      ((do
        let vals ← (data.mapM (fun p => do
          (if c.cumulative then c.kernel.cdf else c.kernel.pdf) (← toFloat (← vdiv (← vsub x p.v) c.h)))
          : Py (List Flt))
        if c.cumulative then vdiv (sumF 0 vals) (.int data.length)
        else vdiv (sumF 0 vals) (← vmul (.int data.length) c.h)), c)) ∧
  (∀ (c : KdeFn) (data : List PyN) (x bw : Val), c.bw = some bw →
    kdeCall c data x =
      match (if data.length != c.n then
          (fun s => { c with sample := s, n := data.length }) <$> sortedV data
        else .ok c) with
      | .error e => (.error e, c)
      | .ok c' =>
        ((do
          let lo ← vsub x bw
          let i ← bisectLeftF (fun a b => vltPy a.v b.v) c'.sample lo.toN
          let hi ← vadd x bw
          let j ← bisectRightF (fun a b => vltPy a.v b.v) c'.sample hi.toN
          let vals ← ((((c'.sample.take j).drop i).mapM (fun p => do
            (if c.cumulative then c.kernel.cdf else c.kernel.pdf) (← toFloat (← vdiv (← vsub x p.v) c.h))))
            : Py (List Flt))
          if c.cumulative then vdiv (sumF i vals) (.int c'.n)
          else vdiv (sumF 0 vals) (← vmul (.int c'.n) c.h)), c')) ∧
  (∀ (c : KdeFn) (data : List PyN) (x : Val), data.length = c.n → (kdeCall c data x).2 = c)

theorem kdeExact_proven : KdeExact := by
  refine ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, ?_, ?_, ?_⟩
  · intro c data x hb
    simp only [kdeCall, hb]
    rfl
  · intro c data x bw hb
    simp only [kdeCall, hb]
    by_cases hn : (data.length != c.n) = true
    · simp only [hn, ite_true]
      cases sortedV data <;> rfl
    · simp only [hn, ite_false]
      rfl
  · intro c data x hn
    unfold kdeCall
    cases hb : c.bw with
    | none => rfl
    | some bw =>
      simp only [hn, bne_self_eq_false, Bool.false_eq_true, ite_false]

/-! ## `kde_random` -/

/-- A pseudo-random generator: `getrandbits(k)` and `random()` as state transitions. -/
structure RandSrc (σ : Type) where
  getrandbits : σ → Nat → Nat × σ
  random : σ → Flt × σ

variable {σ : Type}

/-- `_randbelow_with_getrandbits(n)`, Lib/random.py:245-252: `r = getrandbits(k)` until `r < n`. The
fuel is never a Python outcome. -/
def randbelowLoop (R : RandSrc σ) (n k : Nat) : Nat → σ → Py (Nat × σ)
  | 0, _ => .error .modelFuel
  | f + 1, s =>
    let p := R.getrandbits s k
    if p.1 ≥ n then randbelowLoop R n k f p.2 else .ok p

/-- `Random.choice(seq)`, Lib/random.py:347-354. -/
def choiceR (R : RandSrc σ) (s : σ) (data : List PyN) : Py (PyN × σ) :=
  if data.length = 0 then .error (.indexError "Cannot choose from an empty sequence")
  else do
    let p ← randbelowLoop R data.length (bitLength data.length) 4096 s
    return (pick data p.1, p.2)

structure KdeRand (σ : Type) where
  invcdf : Flt → Py Flt
  h : Val
  state : σ
  doc : Option String

/-- `kde_random(data, h, kernel, seed=seed)`, `init` being the outcome of `_random.Random(seed)`. -/
def kdeRandomMake (L : Libm) (data : List PyN) (h : PyN) (kernel : String) (init : Py σ) :
    Py (KdeRand σ) := do
  let k ← kdeChecks L data h kernel
  let invcdf := k.invcdf
  let s ← init
  let doc ← kdeDoc "Random KDE selection" h kernel
  return ⟨invcdf, h.v, s, doc⟩

/-- `rand()`: `choice(data) + h * invcdf(random())`, left operand first. -/
def kdeRandCall (R : RandSrc σ) (c : KdeRand σ) (data : List PyN) : Py Val × KdeRand σ :=
  match choiceR R c.state data with
  | .error e => (.error e, c)
  | .ok (x, s1) =>
    let u := R.random s1
    ((do
      let v ← c.invcdf u.1
      let hv ← vmul c.h (.flt v)
      vadd x.v hv), { c with state := u.2 })

def kdeRandCalls (R : RandSrc σ) : KdeRand σ → List (List PyN) → List (Py Val)
  | _, [] => []
  | c, d :: rest => (kdeRandCall R c d).1 :: kdeRandCalls R (kdeRandCall R c d).2 rest

/-- `kde_random` whole, for every generator: the same four checks, then `invcdf` from the registered
table, then `Random(seed)`, then `__doc__`; each call draws `getrandbits(len(data).bit_length())`
until below `len(data)` (an `IndexError` for an empty `data`, no draw), picks that item, draws
`random()`, and returns `item + h * invcdf(u)`. -/
def KdeRandomExact : Prop :=
  (∀ (L : Libm) (data : List PyN) (h : PyN) (kernel : String),
    kdeChecks L data h kernel = do
      if data.length = 0 then throw (statErr "Empty data sequence")
      if !(isSubclass (pick data 0).cls clsInt || isSubclass (pick data 0).cls clsFloat) then
        throw (.typeError "Data sequence must contain ints or floats")
      if ← hLeZero h.v then throw (← hErr h)
      match kernelTable L kernel with
      | none => throw (kernelErr kernel)
      | some k => return k) ∧
  (∀ (L : Libm) (data : List PyN) (h : PyN) (kernel : String) (init : Py σ),
    kdeRandomMake L data h kernel init = do
      let k ← kdeChecks L data h kernel
      let s ← init
      let doc ← kdeDoc "Random KDE selection" h kernel
      return ⟨k.invcdf, h.v, s, doc⟩) ∧
  (∀ (R : RandSrc σ) (c : KdeRand σ) (data : List PyN),
    kdeRandCall R c data =
      if data.length = 0 then (.error (.indexError "Cannot choose from an empty sequence"), c)
      else
        match randbelowLoop R data.length (bitLength data.length) 4096 c.state with
        | .error e => (.error e, c)
        | .ok (r, s1) =>
          ((do
            let v ← c.invcdf (R.random s1).1
            let hv ← vmul c.h (.flt v)
            vadd (pick data r).v hv), { c with state := (R.random s1).2 })) ∧
  (∀ (R : RandSrc σ) (n k f : Nat) (s : σ),
    randbelowLoop R n k (f + 1) s =
      if (R.getrandbits s k).1 ≥ n then randbelowLoop R n k f (R.getrandbits s k).2
      else .ok (R.getrandbits s k))

theorem kdeRandomExact_proven : KdeRandomExact (σ := σ) := by
  refine ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, ?_, ?_⟩
  · intro R c data
    unfold kdeRandCall choiceR
    by_cases h0 : data.length = 0
    · simp only [h0, ite_true]
    · simp only [h0, ite_false, bind, Except.bind]
      cases randbelowLoop R data.length (bitLength data.length) 4096 c.state with
      | error e => rfl
      | ok p => rfl
  · intro R n k f s
    rfl

/-! ## The row statements, closed over the element types -/

def MedianGroupedRow : Prop := ∀ α : Type, MedianGroupedExact (α := α) ∧ BisectSteps (α := α)
theorem medianGroupedRow_proven : MedianGroupedRow :=
  fun _ => ⟨medianGroupedExact_proven, bisectSteps_proven⟩

def CovarianceRow : Prop := ∀ α : Type, CovarianceExact (α := α) ∧ GenSubSteps (α := α)
theorem covarianceRow_proven : CovarianceRow := fun _ => ⟨covarianceExact_proven, genSubSteps_proven⟩

def RankRow : Prop := ∀ α β : Type, RankExact (α := α) (β := β)
theorem rankRow_proven : RankRow := fun _ _ => rankExact_proven

def KdeRandomRow : Prop := ∀ σ : Type, KdeRandomExact (σ := σ)
theorem kdeRandomRow_proven : KdeRandomRow := fun _ => kdeRandomExact_proven

end PyLean.CoreLibs.CalStat

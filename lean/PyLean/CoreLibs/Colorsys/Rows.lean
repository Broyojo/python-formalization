import PyLean.CoreLibs.Colorsys.Model

/-! What each function of Lib/colorsys.py computes, step by step for any objects, and that it is the only function that does. `Then r out k`
says that an exception of `r` is the outcome, in the state it left, and that else `k` holds of its value. -/

namespace PyLean.CoreLibs.Colorsys

open PyLean PyLean.Binary64 PyLean.CoreLibs.CBisect
open PyLean.CoreLibs.Functools.Eff (EM Then raise bind_run pure_run raise_run)

section
variable {σ V : Type} (W : NWorld σ V)

def dec' (n d : Nat) : F64 := F64.ofRat ((n : Rat) / (d : Rat))

def YiqIs (r g b : V) (s : σ) (out : Py (V × V × V) × σ) : Prop :=
  Then (ev W (.n (dec' 30 100) * .v r + .n (dec' 59 100) * .v g + .n (dec' 11 100) * .v b) s) out fun y s =>
  Then (ev W (.n (dec' 74 100) * (.v r - .v y) - .n (dec' 27 100) * (.v b - .v y)) s) out fun i s =>
  Then (ev W (.n (dec' 48 100) * (.v r - .v y) + .n (dec' 41 100) * (.v b - .v y)) s) out fun q s => out = (.ok (y, i, q), s)

/-- `x` is compared with 0.0 (`lt`) or 1.0 (`gt`), and that bound takes its place if the comparison is true. -/
def ClampIs (c : Cmp) (bound : F64) (x : V) (s : σ) (out : Py V × σ) : Prop :=
  Then (W.cmp c x (W.flt bound) s) out fun out' s => out = (.ok (if out' then W.flt bound else x), s)

def RgbIs (y i q : V) (s : σ) (out : Py (V × V × V) × σ) : Prop :=
  Then (ev W (.v y + .n (dec' 9468822170900693 (10 ^ 16)) * .v i + .n (dec' 6235565819861433 (10 ^ 16)) * .v q) s) out fun r s =>
  Then (ev W (.v y - .n (dec' 27478764629897834 (10 ^ 17)) * .v i - .n (dec' 6356910791873801 (10 ^ 16)) * .v q) s) out fun g s =>
  Then (ev W (.v y - .n (dec' 11085450346420322 (10 ^ 16)) * .v i + .n (dec' 17090069284064666 (10 ^ 16)) * .v q) s) out fun b s =>
  ∃ o1, ClampIs W .lt (dec' 0 1) r s o1 ∧ Then o1 out fun r s =>
  ∃ o2, ClampIs W .lt (dec' 0 1) g s o2 ∧ Then o2 out fun g s =>
  ∃ o3, ClampIs W .lt (dec' 0 1) b s o3 ∧ Then o3 out fun b s =>
  ∃ o4, ClampIs W .gt (dec' 1 1) r s o4 ∧ Then o4 out fun r s =>
  ∃ o5, ClampIs W .gt (dec' 1 1) g s o5 ∧ Then o5 out fun g s =>
  ∃ o6, ClampIs W .gt (dec' 1 1) b s o6 ∧ Then o6 out fun b s => out = (.ok (r, g, b), s)

/-- `max` (`gt`) and `min` (`lt`) of three: the first, unless `g` beats it, unless `b` beats that. -/
def BestIs (r g b : V) (c : Cmp) (s : σ) (out : Py V × σ) : Prop :=
  Then (W.cmp c g r s) out fun more s => Then (W.cmp c b (if more then g else r) s) out fun more' s =>
    out = (.ok (if more' then b else if more then g else r), s)

/-- The hue from the distances of the three from the maximum: a sixth of the turn from the colour that is the maximum, the first of the three
that equals it. -/
def HueIs (r g maxc rc gc bc : V) (s : σ) (out : Py V × σ) : Prop :=
  Then (W.cmp .eq r maxc s) out fun isR s =>
    (isR = true → Then (ev W (.v bc - .v gc) s) out fun h s => out = ev W (.v h / .n (dec' 6 1) % .n (dec' 1 1)) s) ∧
    (isR = false → Then (W.cmp .eq g maxc s) out fun isG s =>
      Then (ev W (if isG then .n (dec' 2 1) + .v rc - .v bc else .n (dec' 4 1) + .v gc - .v rc) s) out fun h s =>
        out = ev W (.v h / .n (dec' 6 1) % .n (dec' 1 1)) s)

def HlsIs (r g b : V) (s : σ) (out : Py (V × V × V) × σ) : Prop :=
  ∃ o1, BestIs W r g b .gt s o1 ∧ Then o1 out fun maxc s =>
  ∃ o2, BestIs W r g b .lt s o2 ∧ Then o2 out fun minc s =>
  Then (ev W (.v maxc + .v minc) s) out fun sumc s =>
  Then (ev W (.v maxc - .v minc) s) out fun rangec s =>
  Then (ev W (.v sumc / .n (dec' 2 1)) s) out fun l s =>
  Then (W.cmp .eq minc maxc s) out fun grey s =>
    (grey = true → out = (.ok (W.flt (dec' 0 1), l, W.flt (dec' 0 1)), s)) ∧
    (grey = false → Then (W.cmp .le l (W.flt (dec' 1 2)) s) out fun dark s =>
      Then (ev W (if dark then .v rangec / .v sumc else .v rangec / (.n (dec' 2 1) - .v maxc - .v minc)) s) out fun sat s =>
      Then (ev W ((.v maxc - .v r) / .v rangec) s) out fun rc s =>
      Then (ev W ((.v maxc - .v g) / .v rangec) s) out fun gc s =>
      Then (ev W ((.v maxc - .v b) / .v rangec) s) out fun bc s =>
      ∃ o3, HueIs W r g maxc rc gc bc s o3 ∧ Then o3 out fun h s => out = (.ok (h, l, sat), s))

def HsvIs (r g b : V) (s : σ) (out : Py (V × V × V) × σ) : Prop :=
  ∃ o1, BestIs W r g b .gt s o1 ∧ Then o1 out fun maxc s =>
  ∃ o2, BestIs W r g b .lt s o2 ∧ Then o2 out fun minc s =>
  Then (ev W (.v maxc - .v minc) s) out fun rangec s =>
  Then (W.cmp .eq minc maxc s) out fun grey s =>
    (grey = true → out = (.ok (W.flt (dec' 0 1), W.flt (dec' 0 1), maxc), s)) ∧
    (grey = false → Then (ev W (.v rangec / .v maxc) s) out fun sat s =>
      Then (ev W ((.v maxc - .v r) / .v rangec) s) out fun rc s =>
      Then (ev W ((.v maxc - .v g) / .v rangec) s) out fun gc s =>
      Then (ev W ((.v maxc - .v b) / .v rangec) s) out fun bc s =>
      ∃ o3, HueIs W r g maxc rc gc bc s o3 ∧ Then o3 out fun h s => out = (.ok (h, sat, maxc), s))

/-- `_v(m1, m2, h)`: with `h` taken modulo 1, the ramp from `m1` to `m2` over the first sixth, `m2` up to a half, the ramp back up to two
thirds, and `m1` after it. -/
def VIs (m1 m2 h : V) (s : σ) (out : Py V × σ) : Prop :=
  Then (ev W (.v h % .n (dec' 1 1)) s) out fun h s =>
  Then (W.cmp .lt h (W.flt (F64.div (dec' 1 1) (dec' 6 1))) s) out fun up s =>
    (up = true → out = ev W (.v m1 + (.v m2 - .v m1) * .v h * .n (dec' 6 1)) s) ∧
    (up = false → Then (W.cmp .lt h (W.flt (dec' 1 2)) s) out fun top s =>
      (top = true → out = (.ok m2, s)) ∧
      (top = false → Then (W.cmp .lt h (W.flt (F64.div (dec' 2 1) (dec' 3 1))) s) out fun down s =>
        (down = true → out = ev W (.v m1 + (.v m2 - .v m1) * (.n (F64.div (dec' 2 1) (dec' 3 1)) - .v h) * .n (dec' 6 1)) s) ∧
        (down = false → out = (.ok m1, s))))

def FromHlsIs (h l sat : V) (s : σ) (out : Py (V × V × V) × σ) : Prop :=
  Then (W.cmp .eq sat (W.flt (dec' 0 1)) s) out fun grey s =>
    (grey = true → out = (.ok (l, l, l), s)) ∧
    (grey = false → Then (W.cmp .le l (W.flt (dec' 1 2)) s) out fun dark s =>
      Then (ev W (if dark then .v l * (.n (dec' 1 1) + .v sat) else .v l + .v sat - .v l * .v sat) s) out fun m2 s =>
      Then (ev W (.n (dec' 2 1) * .v l - .v m2) s) out fun m1 s =>
      Then (ev W (.v h + .n (F64.div (dec' 1 1) (dec' 3 1))) s) out fun h1 s =>
      ∃ o1, VIs W m1 m2 h1 s o1 ∧ Then o1 out fun r s =>
      ∃ o2, VIs W m1 m2 h s o2 ∧ Then o2 out fun g s =>
      Then (ev W (.v h - .n (F64.div (dec' 1 1) (dec' 3 1))) s) out fun h3 s =>
      ∃ o3, VIs W m1 m2 h3 s o3 ∧ Then o3 out fun b s => out = (.ok (r, g, b), s))

/-- The sector `i` of the colour wheel. -/
def SectorIs (i : Int) (v p q t : V) (c : V × V × V) : Prop :=
  (i % 6 = 0 → c = (v, t, p)) ∧ (i % 6 = 1 → c = (q, v, p)) ∧ (i % 6 = 2 → c = (p, v, t)) ∧
  (i % 6 = 3 → c = (p, q, v)) ∧ (i % 6 = 4 → c = (t, p, v)) ∧ (i % 6 = 5 → c = (v, p, q))

def FromHsvIs (h sat val : V) (s : σ) (out : Py (V × V × V) × σ) : Prop :=
  Then (W.cmp .eq sat (W.flt (dec' 0 1)) s) out fun grey s =>
    (grey = true → out = (.ok (val, val, val), s)) ∧
    (grey = false → Then (ev W (.v h * .n (dec' 6 1)) s) out fun h6 s =>
      Then (W.toInt h6 s) out fun i s =>
      Then (ev W (.v h * .n (dec' 6 1) - .v (W.int i)) s) out fun f s =>
      Then (ev W (.v val * (.n (dec' 1 1) - .v sat)) s) out fun p s =>
      Then (ev W (.v val * (.n (dec' 1 1) - .v sat * .v f)) s) out fun q s =>
      Then (ev W (.v val * (.n (dec' 1 1) - .v sat * (.n (dec' 1 1) - .v f))) s) out fun t s =>
      ∃ c, SectorIs i val p q t c ∧ out = (.ok c, s))

theorem lits : dec' 30 100 = lit 0x3fd3333333333333 ∧ dec' 59 100 = lit 0x3fe2e147ae147ae1 ∧ dec' 11 100 = lit 0x3fbc28f5c28f5c29 ∧
    dec' 74 100 = lit 0x3fe7ae147ae147ae ∧ dec' 27 100 = lit 0x3fd147ae147ae148 ∧ dec' 48 100 = lit 0x3fdeb851eb851eb8 ∧
    dec' 41 100 = lit 0x3fda3d70a3d70a3d := by decide +kernel
theorem lits2 : dec' 9468822170900693 (10 ^ 16) = lit 0x3fee4cdbef721b32 ∧ dec' 6235565819861433 (10 ^ 16) = lit 0x3fe3f42ceedac0be ∧
    dec' 27478764629897834 (10 ^ 17) = lit 0x3fd1961eec8cbb3a ∧ dec' 6356910791873801 (10 ^ 16) = lit 0x3fe45794d16efff3 ∧
    dec' 11085450346420322 (10 ^ 16) = lit 0x3ff1bc99b7dee436 ∧ dec' 17090069284064666 (10 ^ 16) = lit 0x3ffb5817a6224a7f := by decide +kernel
theorem lits3 : dec' 0 1 = f0 ∧ dec' 1 2 = f05 ∧ dec' 1 1 = f1 ∧ dec' 2 1 = f2 ∧ dec' 4 1 = f4 ∧ dec' 6 1 = f6 := by decide +kernel
theorem lits4 : F64.div f1 (dec' 3 1) = oneThird ∧ F64.div f1 f6 = oneSixth ∧ F64.div f2 (dec' 3 1) = twoThird := by decide +kernel

theorem br_iff {α : Type} {c : Bool} {P Q : Prop} {a b : EM σ α} {s : σ} {r : Py α × σ} (h1 : P ↔ r = a s) (h2 : Q ↔ r = b s) :
    ((c = true → P) ∧ (c = false → Q)) ↔ r = (if c = true then a else b) s := by
  cases c <;> simp [h1, h2]

theorem sel_iff {c : Bool} {α : Type} (a b : α) (s : σ) (r : Py α × σ) :
    r = (.ok (if c = true then a else b), s) ↔ r = (if c = true then pure a else pure b : EM σ α) s := by cases c <;> exact Iff.rfl

theorem assoc {α β γ : Type} (m : EM σ α) (f : α → EM σ β) (g : β → EM σ γ) : (m >>= f) >>= g = m >>= fun x => f x >>= g := by
  funext s
  simp only [bind_run]
  rcases m s with ⟨_ | _, _⟩ <;> rfl

theorem if_ev {c : Bool} (a b : Ex V) : (if c = true then ev W a else ev W b) = ev W (if c = true then a else b) := by cases c <;> rfl

/-- A step whose outcome a relation describes. -/
theorem step_iff {α β : Type} {P : Py α × σ → Prop} {m : EM σ α} {f : α → EM σ β} {s : σ} {r : Py β × σ} {k : α → σ → Prop}
    (hP : ∀ o, P o ↔ o = m s) (h : ∀ a s', k a s' ↔ r = f a s') : (∃ o, P o ∧ Then o r k) ↔ r = (m >>= f) s :=
  (ex_iff hP).trans (then_iff h)

theorem yiq_iff (r g b : V) (s : σ) (out) : YiqIs W r g b s out ↔ out = rgbToYiq W r g b s := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := lits
  rw [YiqIs, h1, h2, h3, h4, h5, h6, h7]
  exact then_iff fun _ _ => then_iff fun _ _ => then_iff fun _ _ => Iff.rfl

theorem low_iff (x : V) (s : σ) (out) : ClampIs W .lt f0 x s out ↔ out = low W x s := then_iff fun _ _ => sel_iff _ _ _ _
theorem high_iff (x : V) (s : σ) (out) : ClampIs W .gt f1 x s out ↔ out = high W x s := then_iff fun _ _ => sel_iff _ _ _ _

theorem rgb_iff (y i q : V) (s : σ) (out) : RgbIs W y i q s out ↔ out = yiqToRgb W y i q s := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := lits2
  rw [RgbIs, h1, h2, h3, h4, h5, h6, lits3.1, lits3.2.2.1]
  exact then_iff fun _ _ => then_iff fun _ _ => then_iff fun _ _ => step_iff (low_iff W _ _) fun _ _ => step_iff (low_iff W _ _) fun _ _ =>
    step_iff (low_iff W _ _) fun _ _ => step_iff (high_iff W _ _) fun _ _ => step_iff (high_iff W _ _) fun _ _ =>
    step_iff (high_iff W _ _) fun _ _ => Iff.rfl

theorem best_iff (r g b : V) (c : Cmp) (s : σ) (out) : BestIs W r g b c s out ↔ out = best W r g b c s := by
  have e : best W r g b c = W.cmp c g r >>= fun more => W.cmp c b (if more = true then g else r) >>= fun more' =>
      if more' = true then pure b else pure (if more = true then g else r) := by
    unfold best
    rw [assoc]
    congr 1; funext more; cases more <;> rfl
  rw [e]
  exact then_iff fun _ _ => then_iff fun _ _ => sel_iff _ _ _ _

theorem hue_eq (r g maxc rc gc bc : V) : hue W r g maxc rc gc bc = W.cmp .eq r maxc >>= fun isR =>
      if isR = true then ev W (.v bc - .v gc) >>= fun h => ev W (.v h / .n f6 % .n f1)
      else W.cmp .eq g maxc >>= fun isG => ev W (if isG = true then .n f2 + .v rc - .v bc else .n f4 + .v gc - .v rc) >>= fun h =>
        ev W (.v h / .n f6 % .n f1) := by
  unfold hue
  rw [assoc]
  congr 1; funext isR
  cases isR
  · refine (assoc _ _ _).trans ?_
    congr 1; funext isG; rw [← if_ev]
  · rfl

theorem hue_iff (r g maxc rc gc bc : V) (s : σ) (out) : HueIs W r g maxc rc gc bc s out ↔ out = hue W r g maxc rc gc bc s := by
  rw [hue_eq, HueIs, lits3.2.2.1, lits3.2.2.2.1, lits3.2.2.2.2.1, lits3.2.2.2.2.2]
  exact then_iff fun _ _ => br_iff (then_iff fun _ _ => Iff.rfl) (then_iff fun _ _ => then_iff fun _ _ => Iff.rfl)

theorem sat_step {α : Type} (c : EM σ Bool) (a b : Ex V) (k : V → EM σ α) :
    ((do if ← c then ev W a else ev W b : EM σ V) >>= k) = c >>= fun x => ev W (if x = true then a else b) >>= k := by
  rw [assoc]; congr 1; funext x; rw [← if_ev]

theorem hls_iff (r g b : V) (s : σ) (out) : HlsIs W r g b s out ↔ out = rgbToHls W r g b s := by
  rw [HlsIs, lits3.1, lits3.2.1, lits3.2.2.2.1]
  unfold rgbToHls
  refine step_iff (best_iff W r g b _ _) fun _ _ => step_iff (best_iff W r g b _ _) fun _ _ => then_iff fun _ _ => then_iff fun _ _ =>
    then_iff fun _ _ => then_iff fun _ _ => br_iff Iff.rfl ?_
  rw [sat_step]
  exact then_iff fun _ _ => then_iff fun _ _ => then_iff fun _ _ => then_iff fun _ _ => then_iff fun _ _ =>
    step_iff (hue_iff W r g _ _ _ _ _) fun _ _ => Iff.rfl

theorem hsv_iff (r g b : V) (s : σ) (out) : HsvIs W r g b s out ↔ out = rgbToHsv W r g b s := by
  rw [HsvIs, lits3.1]
  exact step_iff (best_iff W r g b _ _) fun _ _ => step_iff (best_iff W r g b _ _) fun _ _ => then_iff fun _ _ => then_iff fun _ _ =>
    br_iff Iff.rfl (then_iff fun _ _ => then_iff fun _ _ => then_iff fun _ _ => then_iff fun _ _ =>
      step_iff (hue_iff W r g _ _ _ _ _) fun _ _ => Iff.rfl)

theorem v_iff (m1 m2 h : V) (s : σ) (out) : VIs W m1 m2 h s out ↔ out = v W m1 m2 h s := by
  obtain ⟨_, h2, h3⟩ := lits4
  rw [VIs, lits3.2.2.1, lits3.2.1, lits3.2.2.2.1, lits3.2.2.2.2.2, h2, h3]
  exact then_iff fun _ _ => then_iff fun _ _ => br_iff Iff.rfl (then_iff fun _ _ => br_iff Iff.rfl (then_iff fun _ _ => br_iff Iff.rfl Iff.rfl))

theorem fromHls_iff (h l sat : V) (s : σ) (out) : FromHlsIs W h l sat s out ↔ out = hlsToRgb W h l sat s := by
  rw [FromHlsIs, lits3.1, lits3.2.2.1, lits3.2.1, lits3.2.2.2.1, lits4.1]
  unfold hlsToRgb
  refine then_iff fun _ _ => br_iff Iff.rfl ?_
  rw [sat_step]
  exact then_iff fun _ _ => then_iff fun _ _ => then_iff fun _ _ => then_iff fun _ _ => step_iff (v_iff W _ _ _ _) fun _ _ =>
    step_iff (v_iff W _ _ _ _) fun _ _ => then_iff fun _ _ => step_iff (v_iff W _ _ _ _) fun _ _ => Iff.rfl

theorem sector_iff (i : Int) (v p q t : V) (c : V × V × V) : SectorIs i v p q t c ↔ c = sector (i % 6) v p q t := by
  have : i % 6 = 0 ∨ i % 6 = 1 ∨ i % 6 = 2 ∨ i % 6 = 3 ∨ i % 6 = 4 ∨ i % 6 = 5 := by omega
  unfold SectorIs
  rcases this with h | h | h | h | h | h <;> rw [h] <;> simp [sector]

theorem fromHsv_iff (h sat val : V) (s : σ) (out) : FromHsvIs W h sat val s out ↔ out = hsvToRgb W h sat val s := by
  rw [FromHsvIs, lits3.1, lits3.2.2.1, lits3.2.2.2.2.2]
  exact then_iff fun _ _ => br_iff Iff.rfl (then_iff fun _ _ => then_iff fun _ _ => then_iff fun _ _ => then_iff fun _ _ =>
    then_iff fun _ _ => then_iff fun _ _ => ex_iff (sector_iff _ _ _ _ _))

end

abbrev Fn3 := {σ V : Type} → NWorld σ V → V → V → V → EM σ (V × V × V)
abbrev Fn1 := {σ V : Type} → NWorld σ V → V → V → V → EM σ V
abbrev Spec3 := {σ V : Type} → NWorld σ V → V → V → V → σ → Py (V × V × V) × σ → Prop

/-- `f` is the function that `P` describes, for every world, three arguments and state. -/
def Is (P : Spec3) (f : Fn3) : Prop := ∀ (σ V : Type) (W : NWorld σ V) (a b c : V) (s : σ) (out : Py (V × V × V) × σ), P W a b c s out ↔ out = f W a b c s
def IsV (f : Fn1) : Prop := ∀ (σ V : Type) (W : NWorld σ V) (a b c : V) (s : σ) (out : Py V × σ), VIs W a b c s out ↔ out = f W a b c s

theorem is_unique {P : Spec3} {f g : Fn3} (hf : Is P f) (hg : Is P g) {σ V : Type} (W : NWorld σ V) (a b c : V) (s : σ) : f W a b c s = g W a b c s :=
  (hg σ V W a b c s _).1 ((hf σ V W a b c s _).2 rfl)
theorem isV_unique {f : Fn1} (hf : IsV f) {σ V : Type} (W : NWorld σ V) (a b c : V) (s : σ) : f W a b c s = v W a b c s :=
  (v_iff W a b c s _).1 ((hf σ V W a b c s _).2 rfl)

namespace Wrong

/-- The value alone, as bits. -/
def val (r : Py (F64 × F64 × F64) × Unit) : Option (Nat × Nat × Nat) := match r.1 with
  | .ok (a, b, c) => some (a.bits, b.bits, c.bits)
  | .error _ => none
def val1 (r : Py F64 × Unit) : Option Nat := match r.1 with | .ok a => some a.bits | .error _ => none

/-- The world where `%` is the remainder of C, with the sign of the left operand. -/
def cMod {σ V : Type} (W : NWorld σ V) : NWorld σ V :=
  { W with bin := fun o a b => if o = .mod then W.bin .sub a (W.flt f0) else W.bin o a b }

def yiqSwapped : Fn3 := fun W r g b => do let (y, i, q) ← rgbToYiq W r g b; pure (y, q, i)
def yiqBgr : Fn3 := fun W r g b => rgbToYiq W b g r
def yiqClamped : Fn3 := fun W r g b => do let (y, i, q) ← rgbToYiq W r g b; let i ← low W i; pure (y, i, q)

/-- The colours are not brought into the range. -/
def noClamp : Fn3 := fun W y i q => yiqToRgb { W with cmp := fun _ _ _ => pure false } y i q
def onlyLow : Fn3 := fun W y i q => yiqToRgb { W with cmp := fun c a b => if c = .gt then pure false else W.cmp c a b } y i q
def rgbSwapped : Fn3 := fun W y i q => yiqToRgb W y q i

/-- `2.0 - sumc` in one step, as before gh-106498. -/
def sumFirst : Fn3 := fun W r g b => do
  let (h, l, s) ← rgbToHls W r g b
  let maxc ← best W r g b .gt
  let minc ← best W r g b .lt
  if ← W.cmp .le l (W.flt f05) then pure (h, l, s)
  else
    let s ← ev W ((.v maxc - .v minc) / (.n f2 - (.v maxc + .v minc)))
    pure (h, l, s)
def hlsCMod : Fn3 := fun W r g b => rgbToHls (cMod W) r g b
def asHsl : Fn3 := fun W r g b => do let (h, l, s) ← rgbToHls W r g b; pure (h, s, l)

def hsvCMod : Fn3 := fun W r g b => rgbToHsv (cMod W) r g b
/-- The saturation of `rgb_to_hls`. -/
def hlsSat : Fn3 := fun W r g b => do let (h, _, s) ← rgbToHls W r g b; let v ← best W r g b .gt; pure (h, s, v)
def hsvMin : Fn3 := fun W r g b => do let (h, s, _) ← rgbToHsv W r g b; let v ← best W r g b .lt; pure (h, s, v)

def vNoMod : Fn1 := fun W a b h => v (cMod W) a b h
def vSwapped : Fn1 := fun W a b h => v W b a h
def vSteps : Fn1 := fun W a b h => do
  let h ← ev W (.v h % .n f1)
  if ← W.cmp .lt h (W.flt f05) then pure b else pure a

def fromHsl : Fn3 := fun W h l s => hlsToRgb W h s l
def noThird : Fn3 := fun W h l s => do let (_, g, _) ← hlsToRgb W h l s; pure (g, g, g)
def hlsBgr : Fn3 := fun W h l s => do let (r, g, b) ← hlsToRgb W h l s; pure (b, g, r)

/-- `floor` for `int()`: another colour for a negative hue. -/
def floorI : Fn3 := fun W h s v => hsvToRgb { W with toInt := fun x => do
  let i ← W.toInt x
  if ← W.cmp .lt x (W.flt f0) then pure (i - 1) else pure i } h s v
def noWrap : Fn3 := fun W h s v => do
  let h6 ← ev W (.v h * .n f6)
  if ← W.cmp .lt h6 (W.flt f6) then hsvToRgb W h s v else pure (v, v, v)
def hsvBgr : Fn3 := fun W h s v => do let (r, g, b) ← hsvToRgb W h s v; pure (b, g, r)

theorem no3 {P : Spec3} {f g : Fn3} (hg : Is P g) (a b c : F64) (h : val (f fltW a b c ()) ≠ val (g fltW a b c ())) : ¬ Is P f :=
  fun hf => h (congrArg val (is_unique hf hg fltW a b c ()))
theorem noV {f : Fn1} (a b c : F64) (h : val1 (f fltW a b c ()) ≠ val1 (v fltW a b c ())) : ¬ IsV f :=
  fun hf => h (congrArg val1 (isV_unique hf fltW a b c ()))

end Wrong

open Wrong in
def YiqRow : Prop := Is YiqIs rgbToYiq ∧ ¬ Is YiqIs yiqSwapped ∧ ¬ Is YiqIs yiqBgr ∧ ¬ Is YiqIs yiqClamped
open Wrong in
def RgbRow : Prop := Is RgbIs yiqToRgb ∧ ¬ Is RgbIs noClamp ∧ ¬ Is RgbIs onlyLow ∧ ¬ Is RgbIs rgbSwapped
open Wrong in
def HlsRow : Prop := Is HlsIs rgbToHls ∧ ¬ Is HlsIs sumFirst ∧ ¬ Is HlsIs hlsCMod ∧ ¬ Is HlsIs asHsl
open Wrong in
def HsvRow : Prop := Is HsvIs rgbToHsv ∧ ¬ Is HsvIs hsvCMod ∧ ¬ Is HsvIs hlsSat ∧ ¬ Is HsvIs hsvMin
open Wrong in
def VRow : Prop := IsV v ∧ ¬ IsV vNoMod ∧ ¬ IsV vSwapped ∧ ¬ IsV vSteps
open Wrong in
def FromHlsRow : Prop := Is FromHlsIs hlsToRgb ∧ ¬ Is FromHlsIs fromHsl ∧ ¬ Is FromHlsIs noThird ∧ ¬ Is FromHlsIs hlsBgr
open Wrong in
def FromHsvRow : Prop := Is FromHsvIs hsvToRgb ∧ ¬ Is FromHsvIs floorI ∧ ¬ Is FromHsvIs noWrap ∧ ¬ Is FromHsvIs hsvBgr

open Wrong
def q1 := dec' 1 4
def q3 := dec' 3 4

theorem yiqRow_proven : YiqRow :=
  have h : Is YiqIs rgbToYiq := fun _ _ W a b c s o => yiq_iff W a b c s o
  ⟨h, no3 h f1 f0 f0 (by decide +kernel), no3 h f1 f0 f0 (by decide +kernel), no3 h f0 f1 f0 (by decide +kernel)⟩
theorem rgbRow_proven : RgbRow :=
  have h : Is RgbIs yiqToRgb := fun _ _ W a b c s o => rgb_iff W a b c s o
  ⟨h, no3 h f2 f0 f0 (by decide +kernel), no3 h f2 f0 f0 (by decide +kernel), no3 h f05 q1 f0 (by decide +kernel)⟩
theorem hlsRow_proven : HlsRow :=
  have h : Is HlsIs rgbToHls := fun _ _ W a b c s o => hls_iff W a b c s o
  ⟨h, no3 h f1 (lit 0x3fefffffffffffff) f1 (by decide +kernel), no3 h f1 f0 f05 (by decide +kernel), no3 h f1 f05 f05 (by decide +kernel)⟩
theorem hsvRow_proven : HsvRow :=
  have h : Is HsvIs rgbToHsv := fun _ _ W a b c s o => hsv_iff W a b c s o
  ⟨h, no3 h f1 f0 f05 (by decide +kernel), no3 h f1 f05 f05 (by decide +kernel), no3 h f1 f05 f05 (by decide +kernel)⟩
theorem vRow_proven : VRow :=
  ⟨fun _ _ W a b c s o => v_iff W a b c s o, noV f0 f1 (dec' 5 4) (by decide +kernel), noV f0 f1 q1 (by decide +kernel),
    noV f0 f1 (dec' 1 8) (by decide +kernel)⟩
theorem fromHlsRow_proven : FromHlsRow :=
  have h : Is FromHlsIs hlsToRgb := fun _ _ W a b c s o => fromHls_iff W a b c s o
  ⟨h, no3 h f0 q1 f05 (by decide +kernel), no3 h f0 q1 f05 (by decide +kernel), no3 h q1 q1 f05 (by decide +kernel)⟩
theorem fromHsvRow_proven : FromHsvRow :=
  have h : Is FromHsvIs hsvToRgb := fun _ _ W a b c s o => fromHsv_iff W a b c s o
  ⟨h, no3 h (F64.neg q1) f1 f1 (by decide +kernel), no3 h f1 f1 f1 (by decide +kernel), no3 h f0 f1 f1 (by decide +kernel)⟩

end PyLean.CoreLibs.Colorsys

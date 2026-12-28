import PyLean.CoreLibs.CalStat.SqrtSpec

/-!
`math.fsum` and `math.sumprod` where every partial result is a float: numbers on a common grid `2 ** k` whose absolute values add up to
less than `2 ** (53 + k)`. Then the sums are exact.
-/

namespace PyLean.CoreLibs.CalStat.PairP

open PyLean
open PyLean.Binary64
open PyLean.Binary64.F64 (abs_eq_ite abs_neg rep_neg)
open PyLean.MathInt (OnGrid onGrid_add onGrid_neg onGrid_sub rep_onGrid rep_of_onGrid onGrid_zero)
open SqrtP

/-- A finite float with this value, and `0.0` if the value is 0. -/
def Iz (x : Flt) (q : Rat) : Prop := Is x q ∧ (q = 0 → x = .zero false)

theorem iz_eq {x : Flt} {q : Rat} (h : Iz x q) : x = Flt.ofRat q := by
  by_cases h0 : q = 0
  · rw [h.2 h0, h0]; rfl
  · rw [is_fin h.1 h0, ofRat_exact h0 h.1.2.2.1 (by rw [pow2_eq]; exact h.1.2.2.2)]

/-- Not a `.fin 0`, which is no float. -/
def Ne0 (x : Flt) : Prop := x ≠ .fin 0

theorem ofRat_ne0 (q : Rat) : Ne0 (Flt.ofRat q) := by
  unfold Ne0 Flt.ofRat
  split
  · simp
  · dsimp only
    split
    · simp
    · rename_i hm
      split
      · simp
      · intro h; injection h with h
        have : (0 : Rat) < ((Flt.roundMag q.num.natAbs q.den).1 : Rat) * Flt.pow2 (Flt.roundMag q.num.natAbs q.den).2 := by
          rw [pow2_eq]; exact Rat.mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hm) (pw_pos _)
        split at h <;> grind

theorem mul_ne0 (x y : Flt) : Ne0 (Flt.mul x y) := by
  cases x with
  | fin a => cases y with
    | fin b =>
      show Ne0 (match Flt.ofRat (a * b) with | .zero _ => Flt.zero (decide (a * b < 0)) | r => r)
      have := ofRat_ne0 (a * b)
      cases hz : Flt.ofRat (a * b) <;> rw [hz] at this <;> first | exact this | simp [Ne0]
    | _ => simp [Ne0, Flt.mul]
  | inf a => cases y with
    | inf b => simp [Ne0, Flt.mul]
    | _ => simp [Ne0, Flt.mul]
  | _ => cases y <;> simp [Ne0, Flt.mul]

theorem add_ne0 {x y : Flt} (hx : Ne0 x) (hy : Ne0 y) : Ne0 (Flt.add x y) := by
  cases x with
  | fin a => cases y with
    | fin b => exact ofRat_ne0 _
    | zero _ => exact hx
    | _ => simp [Ne0, Flt.add]
  | zero a => cases y with
    | fin b => exact hy
    | _ => simp [Ne0, Flt.add]
  | inf a => cases y with
    | inf b => cases a <;> cases b <;> simp [Ne0, Flt.add]
    | _ => simp [Ne0, Flt.add]
  | nan => cases y <;> simp [Ne0, Flt.add]

theorem neg_ne0 {x : Flt} (hx : Ne0 x) : Ne0 (Flt.neg x) := by
  cases x <;> simp_all [Ne0, Flt.neg]
  intro h; apply hx; grind

theorem fma_ne0 (x y : Flt) : Ne0 (Flt.fma x y (Flt.neg (Flt.mul x y))) := by
  have h := neg_ne0 (mul_ne0 x y)
  have k := add_ne0 (mul_ne0 x y) h
  generalize Flt.neg (Flt.mul x y) = z at *
  cases x with
  | fin a => cases y with
    | fin b => cases z <;> first | exact ofRat_ne0 _ | exact h
    | _ => exact k
  | _ => exact k

theorem dlSum_ne0 {x y : Flt} (hx : Ne0 x) (hy : Ne0 y) : Ne0 (dlSum x y).hi ∧ Ne0 (dlSum x y).lo := by
  have h1 := add_ne0 hx hy
  have h2 := add_ne0 h1 (neg_ne0 hx)
  exact ⟨h1, add_ne0 (add_ne0 hx (neg_ne0 (add_ne0 h1 (neg_ne0 h2)))) (add_ne0 hy (neg_ne0 h2))⟩

theorem iz_ne0 {x : Flt} {q : Rat} (h : Iz x q) : Ne0 x := by rw [iz_eq h]; exact ofRat_ne0 q

/-- A sum that is a float: exact, and `0.0` for 0. -/
theorem add_iz {x y : Flt} {a b : Rat} (hx : Iz x a) (hy : Is y b) (hn : Ne0 y) (hr : Rep binary64 (a + b)) (h : Rat.abs (a + b) < overflowLimit) :
    Iz (Flt.add x y) (a + b) := by
  have i := is_add hx.1 hy h
  rw [R_exact h hr] at i
  refine ⟨i, fun h0 => ?_⟩
  by_cases a0 : a = 0
  · rw [hx.2 a0]
    have b0 : b = 0 := by grind
    subst b0
    obtain ⟨h1, h2, -, -⟩ := hy
    cases y <;> first | (cases h1; done) | rfl | skip
    exact absurd (congrArg Flt.fin h2) hn
  · have b0 : b ≠ 0 := by grind
    rw [is_fin hx.1 a0, is_fin hy b0]
    show Flt.ofRat (a + b) = _
    rw [h0]; rfl

/-! ### `math.sumprod` -/

theorem fma_exact {x y : Flt} {a b : Rat} (hx : Is x a) (hy : Is y b) (hr : Rep binary64 (a * b)) (h : Rat.abs (a * b) < overflowLimit) :
    Is (Flt.mul x y) (a * b) ∧ Is (Flt.fma x y (Flt.neg (Flt.mul x y))) 0 := by
  have m := is_mul hx hy h
  rw [R_exact h hr] at m
  refine ⟨m, ?_⟩
  have z : Rat.abs (a * b + -(a * b)) < overflowLimit := by rw [show a * b + -(a * b) = 0 by grind]; exact lim_pos
  have key : Is (Flt.add (Flt.mul x y) (Flt.neg (Flt.mul x y))) 0 := by
    have := is_add m (is_neg m) z
    rwa [show a * b + -(a * b) = 0 by grind, R_zero] at this
  by_cases a0 : a = 0
  · by_cases hc : ∃ q, x = .fin q
    · obtain ⟨q, rfl⟩ := hc
      by_cases hd : ∃ r, y = .fin r
      · obtain ⟨r, rfl⟩ := hd
        have e1 : q = a := hx.2.1
        have e2 : r = b := hy.2.1
        subst e1 e2
        have := is_fma (a := q) (b := r) (is_neg m) z
        rwa [show q * r + -(q * r) = 0 by grind, R_zero] at this
      · obtain ⟨h1, -, -, -⟩ := hy
        cases y <;> first | (cases h1; done) | (exact absurd ⟨_, rfl⟩ hd) | exact key
    · obtain ⟨h1, -, -, -⟩ := hx
      cases x <;> first | (cases h1; done) | (exact absurd ⟨_, rfl⟩ hc) | exact key
  · rw [is_fin hx a0] at m key ⊢
    by_cases hd : ∃ r, y = .fin r
    · obtain ⟨r, rfl⟩ := hd
      have e2 : r = b := hy.2.1
      subst e2
      have := is_fma (a := a) (b := r) (is_neg m) z
      rwa [show a * r + -(a * r) = 0 by grind, R_zero] at this
    · obtain ⟨h1, -, -, -⟩ := hy
      cases y <;> first | (cases h1; done) | (exact absurd ⟨_, rfl⟩ hd) | exact key

/-- The triple while everything is exact. -/
def Exact (T : TL) (A : Rat) : Prop := Iz T.hi A ∧ (Is T.lo 0 ∧ Ne0 T.lo) ∧ Is T.tiny 0 ∧ Ne0 T.tiny

theorem z00 : Rat.abs ((0 : Rat) + 0) < overflowLimit := by rw [Rat.add_zero]; exact lim_pos

theorem tlFma_exact {T : TL} {A a b : Rat} {x y : Flt} (hT : Exact T A) (hx : Is x a) (hy : Is y b)
    (l1 : Rat.abs A < overflowLimit) (r2 : Rep binary64 (a * b)) (l2 : Rat.abs (a * b) < overflowLimit)
    (r3 : Rep binary64 (A + a * b)) (l3 : Rat.abs (A + a * b) < overflowLimit) : Exact (tlFma x y T) (A + a * b) := by
  obtain ⟨t1, ⟨t2, n2⟩, t3, n3⟩ := hT
  obtain ⟨m1, m2⟩ := fma_exact hx hy r2 l2
  have b1 := dlSum_exact t1.1 m1 l1 l2 r3 l3
  have rz : Rep binary64 (0 + 0) := by rw [Rat.add_zero]; exact rep_zero
  have b2 := dlSum_exact t2 m2 lim_pos lim_pos rz z00
  rw [Rat.add_zero] at b2
  have b3 := dlSum_exact b2.1 b1.2 lim_pos lim_pos rz z00
  rw [Rat.add_zero] at b3
  have b4 := is_add t3 b2.2 z00
  rw [Rat.add_zero, R_zero] at b4
  have b5 := is_add b4 b3.2 z00
  rw [Rat.add_zero, R_zero] at b5
  have c1 := dlSum_ne0 (iz_ne0 t1) (mul_ne0 x y)
  have c2 := dlSum_ne0 n2 (fma_ne0 x y)
  have c3 := dlSum_ne0 c2.1 c1.2
  exact ⟨add_iz t1 m1 (mul_ne0 x y) r3 l3, ⟨b3.1, c3.1⟩, b5, add_ne0 (add_ne0 n3 c2.2) c3.2⟩

theorem add_zero_iz {z y : Flt} {b : Rat} (hz : Is z 0) (hn : Ne0 z) (hy : Iz y b) (hb : Rat.abs b < overflowLimit) : Iz (Flt.add z y) b := by
  have i := is_add hz hy.1 (by rw [Rat.zero_add]; exact hb)
  rw [Rat.zero_add, R_exact hb hy.1.2.2.1] at i
  refine ⟨i, fun h0 => ?_⟩
  rw [hy.2 h0]
  obtain ⟨h1, h2, -, -⟩ := hz
  cases z <;> first | (cases h1; done) | (rename_i s; cases s <;> rfl) | skip
  exact absurd (congrArg Flt.fin h2) hn

theorem tlToD_exact {T : TL} {A : Rat} (hT : Exact T A) (hA : Rat.abs A < overflowLimit) : Iz (tlToD T) A := by
  obtain ⟨t1, ⟨t2, n2⟩, t3, n3⟩ := hT
  have b := dlSum_exact t2 t1.1 lim_pos hA (by rw [Rat.zero_add]; exact t1.1.2.2.1) (by rw [Rat.zero_add]; exact hA)
  have c := dlSum_ne0 n2 (iz_ne0 t1)
  have d := is_add t3 b.2 z00
  rw [Rat.add_zero, R_zero] at d
  exact add_zero_iz d (add_ne0 n3 c.2) (add_zero_iz t2 n2 t1 hA) hA

/-- The items are floats with these values. -/
def Vec : List PyN → List Rat → Prop
  | [], [] => True
  | p :: ps, q :: qs => (∃ X, p = (Val.flt X).toN ∧ Is X q) ∧ Vec ps qs
  | _, _ => False

/-- The sum of the products, and that of their absolute values. -/
def dot : List Rat → List Rat → Rat
  | a :: as, b :: bs => a * b + dot as bs
  | _, _ => 0
def adot : List Rat → List Rat → Rat
  | a :: as, b :: bs => Rat.abs (a * b) + adot as bs
  | _, _ => 0

theorem adot_nonneg : ∀ as bs, 0 ≤ adot as bs
  | [], _ => Rat.le_refl
  | _ :: _, [] => Rat.le_refl
  | a :: as, b :: bs => by have := adot_nonneg as bs; have := abs_nonneg (a * b); unfold adot; grind

theorem step_exact (T : TL) (tot : SP) (h : tot = { intEnabled := false, fltInUse := true, fltTotal := T } ∨ (tot = {} ∧ T = {})) (x y : Flt)
    (hf : (tlFma x y T).hi.isFinite = true) :
    spStep tot (Val.flt x).toN (Val.flt y).toN = .ok { intEnabled := false, fltInUse := true, fltTotal := tlFma x y T } := by
  rcases h with rfl | ⟨rfl, rfl⟩
  · show (match (if (tlFma x y T).hi.isFinite then some (tlFma x y T) else none) with | some nt => _ | none => _) = _
    rw [if_pos hf]; rfl
  · show (match (if (tlFma x y {}).hi.isFinite then some (tlFma x y {}) else none) with | some nt => _ | none => _) = _
    rw [if_pos hf]; rfl

/-- The conditions of an exact sum on a grid. -/
def Range (K : Int) (B : Rat) : Prop := -1074 ≤ K ∧ K ≤ 900 ∧ B < pw (53 + K)

theorem range_ok {K : Int} {B q : Rat} (h : Range K B) (hq : Rat.abs q ≤ B) (hg : OnGrid K q) : Rep binary64 q ∧ Rat.abs q < overflowLimit := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨rep_of_onGrid h1 hg (by grind), ?_⟩
  have : pw (53 + K) ≤ pw 1001 := pw_le (by omega)
  have := lim_big
  grind

theorem loop_exact {K : Int} {B : Rat} (hB : Range K B) : ∀ (ps rs : List PyN) (qs ss : List Rat) (T : TL) (tot : SP) (A : Rat), Vec ps qs → Vec rs ss →
    qs.length = ss.length → (∀ p ∈ qs.zip ss, OnGrid K (p.1 * p.2)) → OnGrid K A → Exact T A → Rat.abs A + adot qs ss ≤ B →
    (tot = { intEnabled := false, fltInUse := true, fltTotal := T } ∨ (tot = {} ∧ T = {} ∧ qs ≠ [])) →
    ∃ S, sumprodLoop tot ps rs = .ok (.flt S) ∧ Iz S (A + dot qs ss)
  | [], [], [], [], T, tot, A, _, _, _, _, gA, hT, hb, ht => by
    rcases ht with rfl | ⟨-, -, h⟩
    · have hA := (range_ok hB (by unfold adot at hb; rwa [Rat.add_zero] at hb) gA).2
      refine ⟨Flt.add (.zero false) (tlToD T), rfl, ?_⟩
      rw [show A + dot [] [] = A by simp [dot]; grind]
      exact add_zero_iz is_pz (by simp [Ne0]) (tlToD_exact hT hA) hA
    · exact absurd rfl h
  | p :: ps, r :: rs, q :: qs, s :: ss, T, tot, A, hp, hr, hl, hg, gA, hT, hb, ht => by
    obtain ⟨⟨X, rfl, hX⟩, hp⟩ := hp
    obtain ⟨⟨Y, rfl, hY⟩, hr⟩ := hr
    have hg0 : OnGrid K (q * s) := hg (q, s) (by simp)
    have g2 := onGrid_add gA hg0
    unfold adot at hb
    have n0 := adot_nonneg qs ss
    have n1 := abs_nonneg A
    have n2 := abs_nonneg (q * s)
    have n3 := MathInt.abs_add_le A (q * s)
    have rA := range_ok hB (by grind) gA
    have rq := range_ok hB (by grind) hg0
    have r2 := range_ok hB (q := A + q * s) (by grind) g2
    have e := tlFma_exact hT hX hY rA.2 rq.1 rq.2 r2.1 r2.2
    obtain ⟨S, e1, e2⟩ := loop_exact hB ps rs qs ss _ _ _ hp hr (by simpa using hl) (fun x hx => hg x (by simp [hx])) g2 e (by grind) (.inl rfl)
    refine ⟨S, ?_, by rw [show A + dot (q :: qs) (s :: ss) = A + q * s + dot qs ss by rw [show dot (q :: qs) (s :: ss) = q * s + dot qs ss from rfl]; grind]; exact e2⟩
    unfold sumprodLoop
    rw [step_exact T tot (by rcases ht with h | h
                             · exact .inl h
                             · exact .inr ⟨h.1, h.2.1⟩) X Y e.1.1.1]
    exact e1
  | [], [], [], _ :: _, _, _, _, _, h, _, _, _, _, _, _ => h.elim
  | [], [], _ :: _, _, _, _, _, h, _, _, _, _, _, _, _ => h.elim
  | [], _ :: _, _, [], _, _, _, _, h, _, _, _, _, _, _ => h.elim
  | [], _ :: _, _ :: _, _, _, _, _, h, _, _, _, _, _, _, _ => h.elim
  | [], _ :: _, [], _ :: _, _, _, _, _, _, h, _, _, _, _, _ => by simp at h
  | _ :: _, _, [], _, _, _, _, h, _, _, _, _, _, _, _ => h.elim
  | _ :: _, [], _, _ :: _, _, _, _, _, h, _, _, _, _, _, _ => h.elim
  | _ :: _, _, _ :: _, [], _, _, _, _, _, h, _, _, _, _, _ => by simp at h

/-- `sumprod` of floats whose products are on a grid: the exact sum. -/
theorem sumprod_exact {K : Int} {ps rs : List PyN} {qs ss : List Rat} (hB : Range K (adot qs ss)) (hp : Vec ps qs) (hr : Vec rs ss) (hl : qs.length = ss.length)
    (hg : ∀ p ∈ qs.zip ss, OnGrid K (p.1 * p.2)) (hn : qs ≠ []) : ∃ S, sumprod ps rs = .ok (.flt S) ∧ Iz S (dot qs ss) := by
  have e : Exact {} 0 := ⟨⟨is_pz, fun _ => rfl⟩, ⟨is_pz, by simp [Ne0, Flt.pz]⟩, is_pz, by simp [Ne0, Flt.pz]⟩
  have := loop_exact hB ps rs qs ss {} {} 0 hp hr hl hg (onGrid_zero K) e (by rw [show Rat.abs 0 = 0 from rfl, Rat.zero_add]; exact Rat.le_refl) (.inr ⟨rfl, rfl, hn⟩)
  rwa [Rat.zero_add] at this

/-! ### `math.fsum` -/

/-- The sum, and that of the absolute values. -/
def sumQ : List Rat → Rat
  | [] => 0
  | a :: as => a + sumQ as
def asum : List Rat → Rat
  | [] => 0
  | a :: as => Rat.abs a + asum as
theorem asum_nonneg : ∀ as, 0 ≤ asum as
  | [] => Rat.le_refl
  | a :: as => by have := asum_nonneg as; have := abs_nonneg a; unfold asum; grind

/-- What `math` reads: the item converts to a float with this value. -/
def Conv (v : Val) (q : Rat) : Prop := ∃ X, asDouble v = .ok X ∧ Is X q
def Convs : List Val → List Rat → Prop
  | [], [] => True
  | v :: vs, q :: qs => Conv v q ∧ Convs vs qs
  | _, _ => False

/-- The partials of an exact sum: none, or the sum. -/
def Part (st : FsumState) (A : Rat) : Prop := st.special = Flt.pz ∧ st.infSum = Flt.pz ∧ ((A = 0 ∧ st.partials = []) ∨ (A ≠ 0 ∧ st.partials = [.fin A]))

theorem eq_pz {x : Flt} {q : Rat} (h : Is x q) : Flt.eq x Flt.pz = decide (q = 0) := by
  obtain ⟨h1, h2, -, -⟩ := h
  cases x <;> first | (cases h1; done) | skip
  · have : (0 : Rat) = q := h2
    subst this; rfl
  · have := h2; subst this; rfl

theorem inner_exact {X : Flt} {A q : Rat} (hA : A ≠ 0) (rA : Rep binary64 A) (lA : Rat.abs A < overflowLimit) (hX : Is X q) (lq : Rat.abs q < overflowLimit)
    (r : Rep binary64 (A + q)) (l : Rat.abs (A + q) < overflowLimit) : ∃ H, fsumInner [.fin A] X [] = ([], H) ∧ Is H (A + q) := by
  have iA : Is (.fin A) A := ⟨rfl, rfl, rA, by have := lim_lt; grind⟩
  have key : ∀ (x y : Flt) (a b : Rat), Is x a → Is y b → Rat.abs a < overflowLimit → Rat.abs b < overflowLimit → a + b = A + q →
      Is (Flt.add x y) (A + q) ∧ Is (Flt.sub y (Flt.sub (Flt.add x y) x)) 0 := by
    intro x y a b hx hy la lb e
    have h1 := is_add hx hy (by rw [e]; exact l)
    rw [e, R_exact l r] at h1
    have e1 : A + q - a = b := by grind
    have h2 := is_sub h1 hx (by rw [e1]; exact lb)
    rw [e1, R_exact lb hy.2.2.1] at h2
    have h3 := is_sub hy h2 (by rw [show b - b = 0 by grind]; exact lim_pos)
    rw [show b - b = 0 by grind, R_zero] at h3
    exact ⟨h1, h3⟩
  unfold fsumInner fsumInner
  by_cases hc : Flt.lt (Flt.abs X) (Flt.abs (.fin A)) = true
  · obtain ⟨k1, k2⟩ := key _ _ _ _ iA hX lA lq rfl
    refine ⟨_, ?_, k1⟩
    simp only [hc, if_true]
    rw [eq_pz k2]; rfl
  · obtain ⟨k1, k2⟩ := key _ _ _ _ hX iA lq lA (by grind)
    refine ⟨_, ?_, k1⟩
    simp only [hc, Bool.false_eq_true, if_false]
    rw [eq_pz k2]; rfl

theorem step_part {st : FsumState} {A q : Rat} {X : Flt} (h : Part st A) (hX : Is X q) (rA : Rep binary64 A) (lA : Rat.abs A < overflowLimit) (lq : Rat.abs q < overflowLimit)
    (r : Rep binary64 (A + q)) (l : Rat.abs (A + q) < overflowLimit) : ∃ st', fsumStep st X = .ok st' ∧ Part st' (A + q) := by
  obtain ⟨s1, s2, h⟩ := h
  have : ∃ H, fsumInner st.partials X [] = ([], H) ∧ Is H (A + q) := by
    rcases h with ⟨a0, hp⟩ | ⟨a0, hp⟩ <;> rw [hp]
    · subst a0; exact ⟨X, rfl, by rw [Rat.zero_add]; exact hX⟩
    · exact inner_exact a0 rA lA hX lq r l
  obtain ⟨H, h1, h2⟩ := this
  unfold fsumStep
  rw [h1]; dsimp only
  rw [eq_pz h2]
  by_cases h0 : A + q = 0
  · rw [if_pos (by simpa using h0)]; exact ⟨_, rfl, s1, s2, .inl ⟨h0, rfl⟩⟩
  · rw [if_neg (by simpa using h0), if_neg (by rw [h2.1]; decide), is_fin h2 h0]
    exact ⟨_, rfl, s1, s2, .inr ⟨h0, rfl⟩⟩

theorem fsum_go {K : Int} {B : Rat} (hB : Range K B) : ∀ (vs : List Val) (qs : List Rat) (st : FsumState) (A : Rat), Convs vs qs → (∀ q ∈ qs, OnGrid K q) → OnGrid K A →
    Part st A → Rat.abs A + asum qs ≤ B → ∃ st', vs.foldlM (fun st v => do fsumStep st (← asDouble v)) st = .ok st' ∧ Part st' (A + sumQ qs)
  | [], [], st, A, _, _, _, h, _ => ⟨st, rfl, by rw [show A + sumQ [] = A by simp [sumQ]; grind]; exact h⟩
  | v :: vs, q :: qs, st, A, hc, hg, gA, h, hb => by
    obtain ⟨⟨X, h1, h2⟩, hc⟩ := hc
    unfold asum at hb
    have n0 := asum_nonneg qs
    have n1 := abs_nonneg A
    have n2 := abs_nonneg q
    have n3 := MathInt.abs_add_le A q
    have gq := hg q (by simp)
    have rA := range_ok hB (by grind) gA
    have rq := range_ok hB (q := q) (by grind) gq
    have r2 := range_ok hB (q := A + q) (by grind) (onGrid_add gA gq)
    obtain ⟨st1, e1, p1⟩ := step_part h h2 rA.1 rA.2 rq.2 r2.1 r2.2
    obtain ⟨st2, e2, p2⟩ := fsum_go hB vs qs st1 _ hc (fun x hx => hg x (by simp [hx])) (onGrid_add gA gq) p1 (by grind)
    refine ⟨st2, ?_, by rw [show A + sumQ (q :: qs) = A + q + sumQ qs by rw [show sumQ (q :: qs) = q + sumQ qs from rfl]; grind]; exact p2⟩
    rw [List.foldlM_cons, h1]
    show (fsumStep st X >>= _) = _
    rw [e1]; exact e2
  | [], _ :: _, _, _, h, _, _, _, _ => h.elim
  | _ :: _, [], _, _, h, _, _, _, _ => h.elim

/-- `fsum` of floats on a grid: the exact sum. -/
theorem fsum_exact {K : Int} {vs : List Val} {qs : List Rat} (hB : Range K (asum qs)) (hc : Convs vs qs) (hg : ∀ q ∈ qs, OnGrid K q) (rs : Rep binary64 (sumQ qs)) (ls : Rat.abs (sumQ qs) < pw 1024) :
    ∃ F, fsumV vs = .ok F ∧ Iz F (sumQ qs) := by
  obtain ⟨st, e, p⟩ := fsum_go hB vs qs {} 0 hc hg (onGrid_zero K) ⟨rfl, rfl, .inl ⟨rfl, rfl⟩⟩ (by rw [show Rat.abs 0 = 0 from rfl, Rat.zero_add]; exact Rat.le_refl)
  rw [Rat.zero_add] at p
  obtain ⟨s1, s2, h⟩ := p
  unfold fsumV
  rw [e]
  show ∃ F, fsumEnd st = _ ∧ _
  unfold fsumEnd
  rw [s1, if_neg (by decide)]
  rcases h with ⟨a0, hp⟩ | ⟨a0, hp⟩
  · rw [hp, a0]; exact ⟨_, rfl, is_pz, fun _ => rfl⟩
  · rw [hp]; exact ⟨_, rfl, ⟨rfl, rfl, rs, ls⟩, fun h => absurd h a0⟩

end PyLean.CoreLibs.CalStat.PairP

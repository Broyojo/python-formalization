import PyLean.CoreLibs.CBisect.Spec

/-! Where `_bisect` and `Lib/bisect.py` do the same and where they do not, and what the C functions give for a sorted sequence. -/

namespace PyLean.CoreLibs.CBisect

open PyLean PyLean.Accel.BisectObj
open PyLean.CoreLibs.Functools.Eff (Ref EM raise bind_run pure_run raise_run)

/-- `Lib/bisect.py`'s functions. -/
def bisectPy {σ : Type} (d : Side) (W : World σ) : Nat → Obj → Obj → Obj → Obj → Obj → EM σ Obj :=
  match d with | .right => bisectRightE W | .left => bisectLeftE W
def insortPy {σ : Type} (d : Side) (W : World σ) : Nat → Obj → Obj → Obj → Obj → Obj → EM σ Unit :=
  match d with | .right => insortRightE W | .left => insortLeftE W

/-- The slots do what the operators of Python do: `sq_item` is `a[i]` and `PySequence_Size` is `len(a)`; and between objects of one type
`tp_richcompare` is `<`, which it is unless it gives `NotImplemented` (Objects/object.c, `do_richcompare`). The types and slots do not
change during the search. -/
structure Twin {σ : Type} (W : CWorld σ) (a : Obj) : Prop where
  len : ∀ s, W.len a s = ((W.size a s).1.map fun n => .int n, (W.size a s).2)
  item : ∀ s0, ∃ f, W.sqItem a s0 = some f ∧ ∀ (i : Nat) s, W.item f a i s = W.getitem a (.int i) s
  less : ∀ x v p q s0 s g, (p = x ∧ q = v ∨ p = v ∧ q = x) → W.richcompare (W.tp x s0) s0 = some g → W.tp v s = W.tp x s0 →
    ltE W.toWorld p q s = (W.compare g p q >>= truthE W.toWorld) s ∧ ∀ s', W.compare g p q s ≠ (.ok notImpl, s')
  tru : ∀ s, truthE W.toWorld true' s = (.ok true, s)
  fls : ∀ s, truthE W.toWorld false' s = (.ok false, s)

/-- `PyList_Insert` is the `insert` of an exact list, for a position that is not negative; and what `a.insert` gives can be called. -/
def InsertTwin {σ : Type} (W : CWorld σ) (a : Obj) : Prop :=
  (∀ s (i : Nat) x, W.isList a s = true → W.listInsert a i x s = insertE W.toWorld a (.int i) x s) ∧
  ∀ s f s', W.getInsert a s = (.ok f, s') → W.callable f s' = true

/-- A `hi` that means the same in both, and passes allowed to the Python loop that are enough for it: `None`, or an int that fits in
`Py_ssize_t` other than -1. -/
def HiGood {σ : Type} (W : CWorld σ) (a hi : Obj) (fuel : Nat) : Prop :=
  0 < fuel ∧ ((hi = none' ∧ ∀ s n s', W.size a s = (.ok n, s') → n < fuel) ∨ ∃ h : Int, hi = .int h ∧ Fits h ∧ h ≠ -1 ∧ h < fuel)

/-- With an int `lo` from 0 to `sys.maxsize` and such a `hi`, the two modules do the same: every call in the same order, and the same
result or exception. -/
def TwinsAgree : Prop := ∀ (σ : Type) (W : CWorld σ) (d : Side) (a x hi key : Obj) (lo : Int) (fuel : Nat) (s : σ),
  Twin W a → 0 ≤ lo → lo ≤ ssizeMax → HiGood W a hi fuel →
  bisectC W d a x (.int lo) hi key s = bisectPy d W.toWorld fuel a x (.int lo) hi key s ∧
  (InsertTwin W a → insortC W d a x (.int lo) hi key s = insortPy d W.toWorld fuel a x (.int lo) hi key s)

section
variable {σ : Type} (W : CWorld σ)

def lift (r : Py Int × σ) : Py Obj × σ := (r.1.map .int, r.2)

def testD (d : Side) (a x key mid : Obj) : EM σ Bool :=
  match d with | .right => testR W.toWorld a x key mid | .left => testL W.toWorld a x key mid >>= fun b => pure !b

theorem less_twin {a : Obj} (T : Twin W a) {x : Obj} {s0 : σ} (v p q : Obj) (h : p = x ∧ q = v ∨ p = v ∧ q = x) (s : σ) :
    lessC W (W.tp x s0) (W.richcompare (W.tp x s0) s0) v p q s =
      (ltE W.toWorld p q >>= fun b => pure (b, W.richcompare (W.tp x s0) s0)) s := by
  unfold lessC
  rw [look_run]
  by_cases ht : W.tp v s = W.tp x s0
  · cases hg : W.richcompare (W.tp x s0) s0 with
    | none => rfl
    | some g =>
      obtain ⟨h1, h2⟩ := T.less x v p q s0 s g h hg ht
      simp only [ht, decide_true]
      rw [bind_run, bind_run, h1, bind_run]
      rcases hc : W.compare g p q s with ⟨e | o, s1⟩
      · rfl
      · dsimp only
        by_cases h3 : o = true'
        · subst h3; rw [ite_eq_left rfl, T.tru]
        · rw [ite_eq_right h3]
          by_cases h4 : o = false'
          · subst h4; rw [ite_eq_left rfl, T.fls]
          · rw [ite_eq_right h4, ite_eq_right fun h5 : o = notImpl => h2 s1 (by rw [hc, h5])]; rfl
  · simp only [ht, decide_false]
    cases W.richcompare (W.tp x s0) s0 <;> rfl

theorem loop_twin {a : Obj} (T : Twin W a) (d : Side) (x key : Obj) (s0 s1 : σ) (q : Nat) (hq : W.sqItem a s1 = some q) :
    ∀ (n f : Nat) (lo hi : Int) (s : σ), 0 ≤ lo → (hi - lo).toNat ≤ n → n < f →
      lift (loopC W d a x key q (W.tp x s0) n (W.richcompare (W.tp x s0) s0) lo hi s) =
        rightLoop W.toWorld (testD W d a x key) f (.int lo) (.int hi) s := by
  have hitem : ∀ (i : Int) s, 0 ≤ i → W.item q a i s = W.getitem a (.int i) s := by
    intro i s hi
    obtain ⟨f, h1, h2⟩ := T.item s1
    rw [hq] at h1
    obtain rfl := Option.some.inj h1
    have := h2 i.toNat s
    rwa [Int.toNat_of_nonneg hi] at this
  intro n
  induction n with
  | zero =>
    intro f lo hi s h0 hn hf
    obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hf)
    have hl : ¬ lo < hi := by omega
    rw [rightLoop_int, ite_eq_right hl, loopC, ite_eq_right hl]; rfl
  | succ n ih =>
    intro f lo hi s h0 hn hf
    obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show f ≠ 0 by omega)
    rw [rightLoop_int, loopC]
    by_cases hl : lo < hi
    · rw [ite_eq_left hl, ite_eq_left hl]
      have low := fun s => ih f lo ((lo + hi) / 2) s h0 (by omega) (by omega)
      have high := fun s => ih f ((lo + hi) / 2 + 1) hi s (by omega) (by omega) (by omega)
      simp only [bind_run, hitem ((lo + hi) / 2) s (by omega)]
      cases d with
      | right =>
        simp only [testD, testR, bind_run]
        rcases W.getitem a (.int ((lo + hi) / 2)) s with ⟨_ | v, s⟩
        · rfl
        dsimp only
        rcases keyedE W.toWorld key v s with ⟨_ | v, s⟩
        · rfl
        dsimp only [Side.lhs, Side.rhs]
        rw [less_twin W T v x v (.inl ⟨rfl, rfl⟩), bind_run]
        rcases ltE W.toWorld x v s with ⟨_ | b, s⟩
        · rfl
        cases b
        · exact high s
        · exact low s
      | left =>
        simp only [testD, testL, bind_run]
        rcases W.getitem a (.int ((lo + hi) / 2)) s with ⟨_ | v, s⟩
        · rfl
        dsimp only
        rcases keyedE W.toWorld key v s with ⟨_ | v, s⟩
        · rfl
        dsimp only [Side.lhs, Side.rhs]
        rw [less_twin W T v v x (.inr ⟨rfl, rfl⟩), bind_run]
        rcases ltE W.toWorld v x s with ⟨_ | b, s⟩
        · rfl
        cases b
        · exact low s
        · exact high s
    · rw [ite_eq_right hl, ite_eq_right hl]; rfl

theorem py_eq (d : Side) (W : World σ) (fuel : Nat) (a x lo hi key : Obj) (C : CWorld σ) (h : C.toWorld = W) :
    bisectPy d W fuel a x lo hi key = searchE W (rightLoop W (testD C d a x key) fuel) a lo hi := by
  subst h
  cases d with
  | right => exact right_eq _ _ _ _ _ _ _
  | left =>
    show bisectLeftE _ _ _ _ _ _ _ = _
    rw [left_eq]
    congr 1
    funext l h
    exact leftLoop_eq _ _ _ _ _

theorem fits_run {β : Type} {lo : Int} (h0 : 0 ≤ lo) (h1 : lo ≤ ssizeMax) (f : Int → EM σ β) (s : σ) :
    (convLo W (.int lo) >>= f) s = f lo s := by
  have a : ¬ (lo < ssizeMin ∨ lo > ssizeMax) := by unfold ssizeMin; omega
  have b : ¬ lo < 0 := by omega
  simp only [convLo, indexE, bind_run, pure_run, a, b, ite_false]

theorem hi_run {β : Type} {h : Int} (hf : Fits h) (f : Int → EM σ β) (s : σ) : (convHi W (.int h) >>= f) s = f h s := by
  have a : ¬ (h < ssizeMin ∨ h > ssizeMax) := fun g => (fits_iff h).1 g hf
  simp [convHi, indexE, bind_run, look, isIndexE, none', a, pure_run]

theorem hi_none {β : Type} (f : Int → EM σ β) (s : σ) : (convHi W none' >>= f) s = f (-1) s := by
  simp [convHi, bind_run, pure_run]

/-- The search of the C code is the Python one, after `lo` and `hi` are known. -/
theorem search_twin {a : Obj} (T : Twin W a) (d : Side) (x hi key : Obj) (lo : Int) (fuel : Nat) (s : σ) (h0 : 0 ≤ lo)
    (hh : HiGood W a hi fuel) {β : Type} (g : Obj → EM σ β) :
    (convHi W hi >>= fun h => internal W d a x lo h key >>= fun i => g (.int i)) s =
      (bisectPy d W.toWorld fuel a x (.int lo) hi key >>= g) s := by
  have core : ∀ (h : Int) (s : σ), h < fuel → 0 < fuel →
      ((getSqItem W a >>= fun f => look (W.tp x) >>= fun tp => look (W.richcompare tp) >>= fun c =>
        loopC W d a x key f tp (h - lo).toNat c lo h) >>= fun i => g (.int i)) s =
      (rightLoop W.toWorld (testD W d a x key) fuel (.int lo) (.int h) >>= g) s := by
    intro h s hf hf0
    obtain ⟨q, hq, _⟩ := T.item s
    have e : ((getSqItem W a >>= fun f => look (W.tp x) >>= fun tp => look (W.richcompare tp) >>= fun c =>
        loopC W d a x key f tp (h - lo).toNat c lo h) >>= fun i => g (.int i)) s =
        (loopC W d a x key q (W.tp x s) (h - lo).toNat (W.richcompare (W.tp x s) s) lo h >>= fun i => g (.int i)) s := by
      simp only [getSqItem, bind_run, look, hq, pure_run]
    rw [e, bind_run, bind_run, ← loop_twin W T d x key s s q hq _ fuel lo h s h0 (Nat.le_refl _) (by omega)]
    rcases loopC W d a x key q (W.tp x s) (h - lo).toNat (W.richcompare (W.tp x s) s) lo h s with ⟨_ | _, _⟩ <;> rfl
  rw [py_eq d W.toWorld fuel a x (.int lo) hi key W rfl]
  have neg : ltE W.toWorld (.int lo) (.int 0) s = (.ok false, s) := by
    rw [ltE_int, decide_eq_false (by omega)]
  obtain ⟨hf0, ⟨rfl, hz⟩ | ⟨h, rfl, hf, hm, hlt⟩⟩ := hh
  · rw [hi_none]
    simp only [internal, ite_true, searchE, hiE, bind_run, neg, T.len, Bool.false_eq_true, ite_false]
    rcases hs : W.size a s with ⟨_ | n, s1⟩
    · rfl
    · have := core n s1 (by have := hz _ _ _ hs; omega) hf0
      simp only [bind_run] at this
      simpa [Except.map, pure_run] using this
  · rw [hi_run W hf]
    have := core h s hlt hf0
    simp only [internal, ite_eq_right hm, searchE, hiE, bind_run, neg, Bool.false_eq_true, ite_false, none', reduceCtorEq, pure_run]
    simpa only [bind_run] using this

theorem hi_good {a hi : Obj} {fuel : Nat} (hh : HiGood W a hi fuel) : ∃ h, ∀ {β : Type} (f : Int → EM σ β) (s : σ), (convHi W hi >>= f) s = f h s := by
  obtain ⟨_, ⟨rfl, _⟩ | ⟨h, rfl, hf, _, _⟩⟩ := hh
  · exact ⟨-1, fun f s => hi_none W f s⟩
  · exact ⟨h, fun f s => hi_run W hf f s⟩

/-- The position lies between `lo` and `hi`, or is `lo` if `hi` is below it. -/
theorem loop_range (d : Side) (a x key : Obj) (q t : Nat) : ∀ (n : Nat) (c : Option Nat) (lo hi : Int) (s s' : σ) (i : Int),
    loopC W d a x key q t n c lo hi s = (.ok i, s') → lo ≤ i ∧ i ≤ max lo hi
  | 0, c, lo, hi, s, s', i, h => by
    rw [loopC] at h
    split at h
    · exact absurd (congrArg Prod.fst h) (by simp [raise])
    · obtain rfl := Except.ok.inj (congrArg Prod.fst h); omega
  | n + 1, c, lo, hi, s, s', i, h => by
    rw [loopC] at h
    split at h
    next hl =>
      simp only [bind_run] at h
      split at h
      · exact absurd (congrArg Prod.fst h) (by simp)
      split at h
      · exact absurd (congrArg Prod.fst h) (by simp)
      split at h
      · exact absurd (congrArg Prod.fst h) (by simp)
      split at h
      · have := loop_range d a x key q t n _ _ _ _ _ _ h; omega
      · have := loop_range d a x key q t n _ _ _ _ _ _ h; omega
    · obtain rfl := Except.ok.inj (congrArg Prod.fst h); omega

theorem internal_range {d : Side} {a x : Obj} {lo hi : Int} {key : Obj} {s s' : σ} {i : Int}
    (h : internal W d a x lo hi key s = (.ok i, s')) : lo ≤ i := by
  unfold internal at h
  have rest : ∀ (hi : Int) s, (getSqItem W a >>= fun q => look (W.tp x) >>= fun t => look (W.richcompare t) >>= fun c =>
      loopC W d a x key q t (hi - lo).toNat c lo hi) s = (.ok i, s') → lo ≤ i := by
    intro hi s h
    rw [bind_run] at h
    rcases hq : getSqItem W a s with ⟨_ | q, s1⟩ <;> rw [hq] at h
    · exact absurd (congrArg Prod.fst h) (by simp)
    · exact (loop_range W d a x key _ _ _ _ _ _ _ _ _ h).1
  split at h
  · simp only [bind_run] at h
    rcases hz : W.size a s with ⟨_ | n, s1⟩ <;> rw [hz] at h
    · exact absurd (congrArg Prod.fst h) (by simp)
    · exact rest n s1 h
  · exact rest hi s h

end

theorem insortPy_eq {σ : Type} (d : Side) (W : World σ) (fuel : Nat) (a x lo hi key : Obj) : insortPy d W fuel a x lo hi key =
    (keyedE W key x >>= fun k => bisectPy d W fuel a k lo hi key >>= fun lo => insertE W a lo x) := by
  cases d
  · exact insortRight_eq _ _ _ _ _ _ _
  · exact insortLeft_eq _ _ _ _ _ _ _

theorem twinsAgree_proven : TwinsAgree := by
  intro σ W d a x hi key lo fuel s T h0 h1 hh
  constructor
  · have h := search_twin W T d x hi key lo fuel s h0 hh (g := pure)
    rw [bisectC, fits_run W h0 h1, h, bind_run]
    rcases bisectPy d W.toWorld fuel a x (.int lo) hi key s with ⟨_ | _, _⟩ <;> rfl
  · intro hI
    obtain ⟨h, hc⟩ := hi_good W hh
    rw [insortC, fits_run W h0 h1, hc]
    refine (keyed_if W d a x lo h key (fun i => insertC W a i x) s).trans ?_
    rw [insortPy_eq, bind_run, bind_run]
    rcases keyedE W.toWorld key x s with ⟨_ | k, s⟩
    · rfl
    dsimp only
    have t := search_twin W T d k hi key lo fuel s h0 hh (g := fun o => insertE W.toWorld a o x)
    rw [hc] at t
    refine Eq.trans ?_ t
    rw [bind_run, bind_run]
    rcases hr : internal W d a k lo h key s with ⟨_ | i, s1⟩
    · rfl
    have hi0 := internal_range W hr
    dsimp only
    rw [insertC, look_run]
    cases hl : W.isList a s1 with
    | true =>
      rw [ite_eq_left rfl]
      have := hI.1 s1 i.toNat x hl
      rwa [Int.toNat_of_nonneg (by omega)] at this
    | false =>
      simp only [Bool.false_eq_true, ite_false, insertE, bind_run]
      rcases hg : W.getInsert a s1 with ⟨_ | f, s2⟩
      · rfl
      · dsimp only
        simp only [look, hI.2 _ _ _ hg, ite_true]
        rfl

/-! ### In a sorted sequence -/

/-- `ip` is right of every item of `a[lo:h]` that is not above `x` and left of every other (`right`), or right of every item below `x` and
left of every other (`left`): `k i` is `a[i]`, or its key. -/
def Splits (d : Side) (lt : Obj → Obj → Bool) (x : Obj) (k : Nat → Obj) (lo h ip : Nat) : Prop :=
  lo ≤ ip ∧ ip ≤ h ∧ match d with
    | .right => (∀ j, lo ≤ j → j < ip → lt x (k j) = false) ∧ (∀ j, ip ≤ j → j < h → lt x (k j) = true)
    | .left => (∀ j, lo ≤ j → j < ip → lt (k j) x = true) ∧ (∀ j, ip ≤ j → j < h → lt (k j) x = false)

/-- The keys after `x` has been put at `ip`. -/
def put (k : Nat → Obj) (ip : Nat) (x : Obj) (j : Nat) : Obj := if j < ip then k j else if j = ip then x else k (j - 1)

/-- What the docstrings promise. Documented preconditions: `a` has `n` items, sorted by key under a strict weak order; reading an item, its
key and `<` give the same answer each time and raise nothing. Then `bisect_right` and `bisect_left` give the position that splits `a[lo:hi]`
as above, and it is the only one that does; `insort_right` and `insort_left` are one insertion of `x` there, after `key(x)`; and with `x` in
the whole of `a` the items are still sorted. -/
def Position : Prop := ∀ (σ : Type) (W : CWorld σ) (d : Side) (a x kx key hi : Obj) (n lo h : Nat) (k : Nat → Obj) (lt : Obj → Obj → Bool)
    (s : σ), Twin W a → Honest W.toWorld a kx key n k lt → Sorted kx n k lt → (n : Int) ≤ ssizeMax → lo ≤ h → h ≤ n →
    (hi = .int h ∨ hi = none' ∧ ∀ s, W.size a s = (.ok h, s)) →
    ∃ ip, Splits d lt kx k lo h ip ∧ (∀ ip', Splits d lt kx k lo h ip' → ip' = ip) ∧
      bisectC W d a kx (.int lo) hi key s = (.ok (.int ip), s) ∧
      (InsertTwin W a → KeyedIs W.toWorld key x s (.ok kx, s) → insortC W d a x (.int lo) hi key s = insertE W.toWorld a (.int ip) x s) ∧
      (lo = 0 → h = n → ∀ i j, i < j → j ≤ n → lt (put k ip kx j) (put k ip kx i) = false)

theorem splits_unique {d : Side} {lt : Obj → Obj → Bool} {x : Obj} {k : Nat → Obj} {lo h p q : Nat} (hp : Splits d lt x k lo h p)
    (hq : Splits d lt x k lo h q) : p = q := by
  obtain ⟨p1, p2, hp⟩ := hp
  obtain ⟨q1, q2, hq⟩ := hq
  rcases Nat.lt_trichotomy p q with g | g | g
  · cases d with
    | right => exact absurd (hp.2 p (Nat.le_refl _) (by omega)) (by simp [hq.1 p p1 g])
    | left => exact absurd (hq.1 p p1 g) (by simp [hp.2 p (Nat.le_refl _) (by omega)])
  · exact g
  · cases d with
    | right => exact absurd (hq.2 q (Nat.le_refl _) (by omega)) (by simp [hp.1 q q1 g])
    | left => exact absurd (hp.1 q q1 g) (by simp [hq.2 q (Nat.le_refl _) (by omega)])

theorem put_sorted {d : Side} {lt : Obj → Obj → Bool} {x : Obj} {k : Nat → Obj} {n ip : Nat} (hS : Sorted x n k lt)
    (hp : Splits d lt x k 0 n ip) (i j : Nat) (hij : i < j) (hj : j ≤ n) : lt (put k ip x j) (put k ip x i) = false := by
  obtain ⟨_, p2, hp⟩ := hp
  have below : ∀ j, j < ip → lt x (k j) = false := fun j hj => by
    cases d with
    | right => exact hp.1 j (Nat.zero_le _) hj
    | left => exact hS.asymm _ _ (.inr ⟨j, by omega, rfl⟩) (.inl rfl) (hp.1 j (Nat.zero_le _) hj)
  have above : ∀ j, ip ≤ j → j < n → lt (k j) x = false := fun j hj hn => by
    cases d with
    | right => exact hS.asymm _ _ (.inl rfl) (.inr ⟨j, hn, rfl⟩) (hp.2 j hj hn)
    | left => exact hp.2 j hj hn
  unfold put
  by_cases h1 : j < ip
  · rw [ite_eq_left h1, ite_eq_left (by omega)]; exact hS.sorted i j hij (by omega)
  · rw [ite_eq_right h1]
    by_cases h2 : j = ip
    · rw [ite_eq_left h2, ite_eq_left (by omega)]; exact below i (by omega)
    · rw [ite_eq_right h2]
      by_cases h3 : i < ip
      · rw [ite_eq_left h3]; exact hS.sorted i (j - 1) (by omega) (by omega)
      · rw [ite_eq_right h3]
        by_cases h4 : i = ip
        · rw [ite_eq_left h4]; exact above (j - 1) (by omega) (by omega)
        · rw [ite_eq_right h4]; exact hS.sorted (i - 1) (j - 1) (by omega) (by omega)

theorem position_proven : Position := by
  intro σ W d a x kx key hi n lo h k lt s T hH hS hn hlo hh hu
  have hz : ssizeMin ≤ 0 := by decide
  have good : HiGood W a hi (h + 1) := by
    refine ⟨by omega, ?_⟩
    rcases hu with rfl | ⟨rfl, hl⟩
    · exact .inr ⟨h, rfl, ⟨by omega, by omega⟩, by omega, by omega⟩
    · exact .inl ⟨rfl, fun s m s' hm => by rw [hl] at hm; have := Except.ok.inj (congrArg Prod.fst hm); omega⟩
  have upto : Upto W.toWorld a hi h := by
    rcases hu with rfl | ⟨rfl, hl⟩
    · exact .inl rfl
    · exact .inr ⟨rfl, fun s => by rw [T.len, hl]; rfl⟩
  have pow : h - lo < 2 ^ (h - lo) := Nat.lt_two_pow_self
  have pos : ∃ ip, Splits d lt kx k lo h ip ∧ bisectPy d W.toWorld (h + 1) a kx (.int lo) hi key s = (.ok (.int ip), s) := by
    cases d with
    | right =>
      obtain ⟨ip, p1, p2, p3, p4⟩ := rightPosition_proven.2 σ W.toWorld a kx key hi n lo h (h - lo) (h + 1) k lt s hH hS upto hlo hh pow (by omega)
      exact ⟨ip, ⟨p1, p2, p4⟩, p3⟩
    | left =>
      obtain ⟨ip, p1, p2, p3, p4⟩ := leftPosition_proven.2 σ W.toWorld a kx key hi n lo h (h - lo) (h + 1) k lt s hH hS upto hlo hh pow (by omega)
      exact ⟨ip, ⟨p1, p2, p4⟩, p3⟩
  obtain ⟨ip, hs, hp⟩ := pos
  refine ⟨ip, hs, fun ip' h' => splits_unique h' hs, ?_, fun hI hk => ?_, fun h0 h1 => ?_⟩
  · rw [(twinsAgree_proven σ W d a kx hi key lo (h + 1) s T (by omega) (by omega) good).1, hp]
  · rw [(twinsAgree_proven σ W d a x hi key lo (h + 1) s T (by omega) (by omega) good).2 hI, insortPy_eq, bind_run, keyed_run hk]
    dsimp only
    rw [bind_run, hp]
  · subst h0; subst h1
    exact put_sorted hS hs

/-! ### Where they differ -/

/-- In every world and for every other argument:
- a negative `lo` is `ValueError` in both, with another text;
- a `hi` of -1 is `None` for the C code, and an empty range for the Python code;
- a sequence without `sq_item`, such as a dict, is a `TypeError` for the C code also if the range is empty, where the Python code does not
  look at it;
- a `hi` that has no `__index__`, such as a float, is a `TypeError` for the C code; the Python code compares and adds it. -/
def TwinsDiffer : Prop := ∀ (σ : Type) (W : CWorld σ) (d : Side) (a x hi key : Obj) (lo : Int) (fuel : Nat) (s : σ),
  (Fits lo → lo < 0 → bisectC W d a x (.int lo) hi key s = (.error (.valueError "lo cannot be negative"), s) ∧
    bisectPy d W.toWorld fuel a x (.int lo) hi key s = (.error (.valueError "lo must be non-negative"), s)) ∧
  (∀ lo, bisectC W d a x lo (.int (-1)) key s = bisectC W d a x lo none' key s) ∧
  (0 ≤ lo → bisectPy d W.toWorld (fuel + 1) a x (.int lo) (.int (-1)) key s = (.ok (.int lo), s)) ∧
  (∀ h, 0 ≤ h → h ≤ lo → lo ≤ ssizeMax → W.sqItem a s = none → W.hasSubscript a s = true →
    bisectC W d a x (.int lo) (.int h) key s = (.error (.typeError (W.tpName a s ++ " is not a sequence")), s) ∧
    bisectPy d W.toWorld (fuel + 1) a x (.int lo) (.int h) key s = (.ok (.int lo), s)) ∧
  (∀ q, hi = .ref q → hi ≠ none' → W.isIndex q s = false → 0 ≤ lo → lo ≤ ssizeMax →
    bisectC W d a x (.int lo) hi key s = (.error (.typeError ("argument should be integer or None, not '" ++ W.tpName hi s ++ "'")), s))

theorem twinsDiffer_proven : TwinsDiffer := by
  intro σ W d a x hi key lo fuel s
  have py : ∀ h : Int, 0 ≤ lo → h ≤ lo → bisectPy d W.toWorld (fuel + 1) a x (.int lo) (.int h) key s = (.ok (.int lo), s) := by
    intro h h0 hl
    have neg : ltE W.toWorld (.int lo) (.int 0) s = (.ok false, s) := by rw [ltE_int, decide_eq_false (by omega)]
    rw [py_eq d W.toWorld _ a x _ _ key W rfl]
    simp only [searchE, hiE, bind_run, neg, Bool.false_eq_true, ite_false, none', reduceCtorEq, pure_run]
    rw [rightLoop_int, ite_eq_right (by omega)]
  refine ⟨fun hf hn => ⟨?_, ?_⟩, fun l => ?_, fun h0 => py _ h0 (by omega), fun h h0 hl hm hs ht => ⟨?_, py h (by omega) hl⟩, fun q hq hn hi' h0 hm => ?_⟩
  · have a' : ¬ (lo < ssizeMin ∨ lo > ssizeMax) := fun g => (fits_iff lo).1 g hf
    simp only [bisectC, convLo, indexE, bind_run, pure_run, a', hn, ite_true, ite_false, raise_run, loNegErr]
  · have neg : ltE W.toWorld (.int lo) (.int 0) s = (.ok true, s) := by rw [ltE_int, decide_eq_true hn]
    rw [py_eq d W.toWorld _ a x _ _ key W rfl]
    simp only [searchE, bind_run, neg, ite_true, raise_run, loErr]
  · have hf : Fits (-1) := by unfold Fits ssizeMin ssizeMax; omega
    simp only [bisectC]
    rw [bind_run, bind_run]
    rcases convLo W l s with ⟨_ | l, s⟩
    · rfl
    · dsimp only
      rw [hi_run W hf, hi_none]
  · have hf : Fits h := ⟨by unfold ssizeMin; omega, by omega⟩
    rw [bisectC, fits_run W (by omega) hm, hi_run W hf]
    simp only [internal, ite_eq_right (show ¬ h = -1 by omega), getSqItem, bind_run, pure_run, look, hs, ht, ite_true, raise_run, mappingErr]
  · subst hq
    rw [bisectC, fits_run W h0 hm]
    simp [convHi, bind_run, look, isIndexE, hn, hi', raise_run, hiTypeErr]

end PyLean.CoreLibs.CBisect

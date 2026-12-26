import PyLean.Accel.BisectObj

/-!
The exact outcomes of the functions of `BisectObj.lean`, on any objects and in any world, and what they come to on a sorted
sequence. `Then r R k` (CoreLibs/Functools/Eff.lean) says that an exception of the operation `r` is the outcome `R`, in the state it
leaves, and that `k` holds after a value. The relations `...Is ... r` say that `r` is the outcome of a step.
`BisectObjWrong.lean` proves that each exact statement leaves one function.
-/

namespace PyLean.Accel.BisectObj

open PyLean
open PyLean.CoreLibs.Functools.Eff (Ref EM raise Then Stops then_run bind_run pure_run raise_run)

section
variable {σ : Type}

/-! ### The search -/

/-- `r` is what is compared for the object `v`: `v` itself without a key, else `key(v)`, called once. -/
def KeyedIs (W : World σ) (key v : Obj) (s : σ) (r : Py Obj × σ) : Prop :=
  (key = none' → r = (.ok v, s)) ∧ (key ≠ none' → r = W.call key v s)

/-- `r` is the outcome of the search of `bisect_right` between `lo` and `hi`: while `lo < hi`, one probe, `x < a[mid]` or
`x < key(a[mid])` at `mid = (lo + hi) // 2`; when that is true it goes on below `mid`, else from `mid + 1` on. The first argument
bounds the tests of `lo < hi`; at 0 the outcome is `modelFuel`, which is none of Python's. -/
def RightLoopIs (W : World σ) (a x key : Obj) : Nat → Obj → Obj → σ → Py Obj × σ → Prop
  | 0, _, _, s, r => r = (.error .modelFuel, s)
  | n + 1, lo, hi, s, r => Then (ltE W lo hi s) r fun more s =>
    (more = false → r = (.ok lo, s)) ∧
    (more = true → Then (addE W lo hi s) r fun sum s => Then (halfE W sum s) r fun mid s =>
      Then (W.getitem a mid s) r fun v s => ∃ k, KeyedIs W key v s k ∧ Then k r fun v s =>
      Then (ltE W x v s) r fun above s =>
        (above = true → RightLoopIs W a x key n lo mid s r) ∧
        (above = false → Then (addE W mid (.int 1) s) r fun lo s => RightLoopIs W a x key n lo hi s r))

/-- The search of `bisect_left`: the probe is `a[mid] < x` or `key(a[mid]) < x`, and it goes on from `mid + 1` when that is true. -/
def LeftLoopIs (W : World σ) (a x key : Obj) : Nat → Obj → Obj → σ → Py Obj × σ → Prop
  | 0, _, _, s, r => r = (.error .modelFuel, s)
  | n + 1, lo, hi, s, r => Then (ltE W lo hi s) r fun more s =>
    (more = false → r = (.ok lo, s)) ∧
    (more = true → Then (addE W lo hi s) r fun sum s => Then (halfE W sum s) r fun mid s =>
      Then (W.getitem a mid s) r fun v s => ∃ k, KeyedIs W key v s k ∧ Then k r fun v s =>
      Then (ltE W v x s) r fun below s =>
        (below = true → Then (addE W mid (.int 1) s) r fun lo s => LeftLoopIs W a x key n lo hi s r) ∧
        (below = false → LeftLoopIs W a x key n lo mid s r))

/-- `r` is the outcome of a bisection whose search is `Loop`: `lo < 0` is tested first, then `len(a)` stands for a `hi` of `None`. -/
def SearchIs (Loop : Nat → Obj → Obj → σ → Py Obj × σ → Prop) (W : World σ) (fuel : Nat) (a lo hi : Obj) (s : σ)
    (r : Py Obj × σ) : Prop :=
  Then (ltE W lo (.int 0) s) r fun neg s =>
    (neg = true → r = (.error (.valueError "lo must be non-negative"), s)) ∧
    (neg = false → ∃ h, (hi = none' → h = W.len a s) ∧ (hi ≠ none' → h = (.ok hi, s)) ∧ Then h r fun hi s => Loop fuel lo hi s r)

/-- `r` is the outcome of `bisect_right(a, x, lo, hi, key=key)`. -/
def RightIs (W : World σ) (fuel : Nat) (a x lo hi key : Obj) : σ → Py Obj × σ → Prop :=
  SearchIs (RightLoopIs W a x key) W fuel a lo hi

/-- `r` is the outcome of `bisect_left(a, x, lo, hi, key=key)`. -/
def LeftIs (W : World σ) (fuel : Nat) (a x lo hi key : Obj) : σ → Py Obj × σ → Prop :=
  SearchIs (LeftLoopIs W a x key) W fuel a lo hi

/-- `r` is the outcome of an insertion whose search is `Search`: `key(x)` first, once, when there is a key; then the search for that;
then `a.insert` is looked up and called with the position and `x` itself. -/
def InsortIs (Search : Obj → σ → Py Obj × σ → Prop) (W : World σ) (a x key : Obj) (s : σ) (r : Py Unit × σ) : Prop :=
  ∃ k, KeyedIs W key x s k ∧ Then k r fun k s => ∃ p, Search k s p ∧ Then p r fun ip s =>
    Then (W.getInsert a s) r fun f s => Then (W.callInsert f ip x s) r fun _ s => r = (.ok (), s)

end

abbrev Bisect := {σ : Type} → World σ → Nat → Obj → Obj → Obj → Obj → Obj → EM σ Obj
abbrev Insort := {σ : Type} → World σ → Nat → Obj → Obj → Obj → Obj → Obj → EM σ Unit

def BisectRightIs (f : Bisect) : Prop :=
  ∀ (σ : Type) (W : World σ) (fuel : Nat) (a x lo hi key : Obj) (s : σ), RightIs W fuel a x lo hi key s (f W fuel a x lo hi key s)
def BisectLeftIs (f : Bisect) : Prop :=
  ∀ (σ : Type) (W : World σ) (fuel : Nat) (a x lo hi key : Obj) (s : σ), LeftIs W fuel a x lo hi key s (f W fuel a x lo hi key s)
def InsortRightIs (f : Insort) : Prop :=
  ∀ (σ : Type) (W : World σ) (fuel : Nat) (a x lo hi key : Obj) (s : σ),
    InsortIs (fun k => RightIs W fuel a k lo hi key) W a x key s (f W fuel a x lo hi key s)
def InsortLeftIs (f : Insort) : Prop :=
  ∀ (σ : Type) (W : World σ) (fuel : Nat) (a x lo hi key : Obj) (s : σ),
    InsortIs (fun k => LeftIs W fuel a k lo hi key) W a x key s (f W fuel a x lo hi key s)

def BisectRightBody : Prop := BisectRightIs bisectRightE
def BisectLeftBody : Prop := BisectLeftIs bisectLeftE
def InsortRightBody : Prop := InsortRightIs insortRightE
def InsortLeftBody : Prop := InsortLeftIs insortLeftE

/-! ### Proofs -/

section
variable {σ : Type}

/-- `v` or `key(v)`. -/
def keyedE (W : World σ) (key v : Obj) : EM σ Obj := if key = none' then pure v else W.call key v

theorem keyed_is (W : World σ) (key v : Obj) (s : σ) : KeyedIs W key v s (keyedE W key v s) :=
  ⟨fun h => by rw [keyedE, if_pos h]; rfl, fun h => by rw [keyedE, if_neg h]⟩

/-- The tests of the two loops of `bisect_right` in one. -/
def testR (W : World σ) (a x key mid : Obj) : EM σ Bool := do
  let v ← W.getitem a mid
  let k ← keyedE W key v
  ltE W x k

def testL (W : World σ) (a x key mid : Obj) : EM σ Bool := do
  let v ← W.getitem a mid
  let k ← keyedE W key v
  ltE W k x

theorem rightLoop_is (W : World σ) (a x key : Obj) : ∀ (n : Nat) (lo hi : Obj) (s : σ),
    RightLoopIs W a x key n lo hi s (rightLoop W (testR W a x key) n lo hi s)
  | 0, _, _, _ => rfl
  | n + 1, lo, hi, s0 => by
    refine then_run (m := ltE W lo hi) rfl fun b s _ h => ⟨?_, ?_⟩
    · rintro rfl; exact h
    · rintro rfl
      rw [if_pos rfl] at h
      have h : rightLoop W (testR W a x key) (n + 1) lo hi s0 = (addE W lo hi >>= fun sum => halfE W sum >>= fun mid => W.getitem a mid >>= fun v => keyedE W key v >>= fun k =>
          ltE W x k >>= fun b => if b = true then rightLoop W (testR W a x key) n lo mid
            else addE W mid (.int 1) >>= fun lo => rightLoop W (testR W a x key) n lo hi) s := by
        rw [h]
        simp only [midE, testR, bind_run]
        rcases addE W lo hi s with ⟨_ | u, s⟩ <;> try rfl
        dsimp only
        rcases halfE W u s with ⟨_ | m, s⟩ <;> try rfl
        dsimp only
        rcases W.getitem a m s with ⟨_ | v, s⟩ <;> try rfl
        dsimp only
        rcases keyedE W key v s with ⟨_ | v, s⟩ <;> rfl
      refine then_run h fun _ s _ h => then_run h fun mid s _ h => then_run h fun v s _ h => ⟨_, keyed_is W key v s,
        then_run h fun v s _ h => then_run h fun b s _ h => ⟨?_, ?_⟩⟩
      · rintro rfl; exact h ▸ rightLoop_is W a x key n lo mid s
      · rintro rfl; exact then_run h fun lo s _ h => h ▸ rightLoop_is W a x key n lo hi s

theorem leftLoop_is (W : World σ) (a x key : Obj) : ∀ (n : Nat) (lo hi : Obj) (s : σ),
    LeftLoopIs W a x key n lo hi s (leftLoop W (testL W a x key) n lo hi s)
  | 0, _, _, _ => rfl
  | n + 1, lo, hi, s0 => by
    refine then_run (m := ltE W lo hi) rfl fun b s _ h => ⟨?_, ?_⟩
    · rintro rfl; exact h
    · rintro rfl
      rw [if_pos rfl] at h
      have h : leftLoop W (testL W a x key) (n + 1) lo hi s0 = (addE W lo hi >>= fun sum => halfE W sum >>= fun mid => W.getitem a mid >>= fun v => keyedE W key v >>= fun k =>
          ltE W k x >>= fun b => if b = true then addE W mid (.int 1) >>= fun lo => leftLoop W (testL W a x key) n lo hi
            else leftLoop W (testL W a x key) n lo mid) s := by
        rw [h]
        simp only [midE, testL, bind_run]
        rcases addE W lo hi s with ⟨_ | u, s⟩ <;> try rfl
        dsimp only
        rcases halfE W u s with ⟨_ | m, s⟩ <;> try rfl
        dsimp only
        rcases W.getitem a m s with ⟨_ | v, s⟩ <;> try rfl
        dsimp only
        rcases keyedE W key v s with ⟨_ | v, s⟩ <;> rfl
      refine then_run h fun _ s _ h => then_run h fun mid s _ h => then_run h fun v s _ h => ⟨_, keyed_is W key v s,
        then_run h fun v s _ h => then_run h fun b s _ h => ⟨?_, ?_⟩⟩
      · rintro rfl; exact then_run h fun lo s _ h => h ▸ leftLoop_is W a x key n lo hi s
      · rintro rfl; exact h ▸ leftLoop_is W a x key n lo mid s

/-- The head of both bisections, before a loop. -/
def searchE (W : World σ) (loop : Obj → Obj → EM σ Obj) (a lo hi : Obj) : EM σ Obj := do
  if ← ltE W lo (.int 0) then raise loErr
  else
    let hi ← hiE W a hi
    loop lo hi

theorem right_eq (W : World σ) (fuel : Nat) (a x lo hi key : Obj) :
    bisectRightE W fuel a x lo hi key = searchE W (rightLoop W (testR W a x key) fuel) a lo hi := by
  by_cases hk : key = none'
  · have : testR W a x key = fun mid => (do let v ← W.getitem a mid; ltE W x v) := by
      funext mid; simp only [testR, keyedE, if_pos hk]; rfl
    simp only [bisectRightE, searchE, if_pos hk, this]
  · have : testR W a x key = fun mid => (do let v ← W.getitem a mid; let k ← W.call key v; ltE W x k) := by
      funext mid; simp only [testR, keyedE, if_neg hk]
    simp only [bisectRightE, searchE, if_neg hk, this]

theorem left_eq (W : World σ) (fuel : Nat) (a x lo hi key : Obj) :
    bisectLeftE W fuel a x lo hi key = searchE W (leftLoop W (testL W a x key) fuel) a lo hi := by
  by_cases hk : key = none'
  · have : testL W a x key = fun mid => (do let v ← W.getitem a mid; ltE W v x) := by
      funext mid; simp only [testL, keyedE, if_pos hk]; rfl
    simp only [bisectLeftE, searchE, if_pos hk, this]
  · have : testL W a x key = fun mid => (do let v ← W.getitem a mid; let k ← W.call key v; ltE W k x) := by
      funext mid; simp only [testL, keyedE, if_neg hk]
    simp only [bisectLeftE, searchE, if_neg hk, this]

theorem search_is {Loop : Nat → Obj → Obj → σ → Py Obj × σ → Prop} {W : World σ} {loop : Obj → Obj → EM σ Obj} {fuel : Nat}
    (hl : ∀ lo hi s, Loop fuel lo hi s (loop lo hi s)) (a lo hi : Obj) (s : σ) :
    SearchIs Loop W fuel a lo hi s (searchE W loop a lo hi s) := by
  refine then_run (m := ltE W lo (.int 0)) rfl fun b s _ h => ⟨?_, ?_⟩
  · rintro rfl; exact h
  · rintro rfl
    exact ⟨hiE W a hi s, fun h => by rw [hiE, if_pos h], fun h => by rw [hiE, if_neg h]; rfl,
      then_run (m := hiE W a hi) h fun hi s _ h => h ▸ hl lo hi s⟩

theorem right_is (W : World σ) (fuel : Nat) (a x lo hi key : Obj) (s : σ) :
    RightIs W fuel a x lo hi key s (bisectRightE W fuel a x lo hi key s) := by
  rw [right_eq]; exact search_is (rightLoop_is W a x key fuel) a lo hi s

theorem left_is (W : World σ) (fuel : Nat) (a x lo hi key : Obj) (s : σ) :
    LeftIs W fuel a x lo hi key s (bisectLeftE W fuel a x lo hi key s) := by
  rw [left_eq]; exact search_is (leftLoop_is W a x key fuel) a lo hi s

theorem insort_is {Search : Obj → σ → Py Obj × σ → Prop} {W : World σ} {search : Obj → EM σ Obj}
    (hs : ∀ k s, Search k s (search k s)) (a x key : Obj) (s : σ) :
    InsortIs Search W a x key s ((keyedE W key x >>= fun k => search k >>= fun lo => insertE W a lo x) s) :=
  ⟨_, keyed_is W key x s, then_run (m := keyedE W key x) rfl fun k s _ h => ⟨_, hs k s, then_run h fun _ _ _ h =>
    then_run (m := W.getInsert a) h fun _ _ _ h => then_run h fun _ _ _ h => h⟩⟩

theorem insortRight_eq (W : World σ) (fuel : Nat) (a x lo hi key : Obj) : insortRightE W fuel a x lo hi key =
    (keyedE W key x >>= fun k => bisectRightE W fuel a k lo hi key >>= fun lo => insertE W a lo x) := by
  by_cases hk : key = none'
  · subst hk; simp only [insortRightE, keyedE, if_true]; rfl
  · simp only [insortRightE, keyedE, if_neg hk]

theorem insortLeft_eq (W : World σ) (fuel : Nat) (a x lo hi key : Obj) : insortLeftE W fuel a x lo hi key =
    (keyedE W key x >>= fun k => bisectLeftE W fuel a k lo hi key >>= fun lo => insertE W a lo x) := by
  by_cases hk : key = none'
  · subst hk; simp only [insortLeftE, keyedE, if_true]; rfl
  · simp only [insortLeftE, keyedE, if_neg hk]

end

theorem bisectRightBody_proven : BisectRightBody := fun _ W fuel a x lo hi key s => right_is W fuel a x lo hi key s
theorem bisectLeftBody_proven : BisectLeftBody := fun _ W fuel a x lo hi key s => left_is W fuel a x lo hi key s
theorem insortRightBody_proven : InsortRightBody := fun _ W fuel a x lo hi key s => by
  show InsortIs _ W a x key s (insortRightE W fuel a x lo hi key s)
  rw [insortRight_eq]; exact insort_is (fun k s => right_is W fuel a k lo hi key s) a x key s
theorem insortLeftBody_proven : InsortLeftBody := fun _ W fuel a x lo hi key s => by
  show InsortIs _ W a x key s (insortLeftE W fuel a x lo hi key s)
  rw [insortLeft_eq]; exact insort_is (fun k s => left_is W fuel a k lo hi key s) a x key s

/-! ### How many probes, and where: plain `int` bounds -/

section
variable {σ : Type}

theorem ltE_int (W : World σ) (a b : Int) (s : σ) : ltE W (.int a) (.int b) s = (.ok (decide (a < b)), s) := rfl

theorem rightLoop_int (W : World σ) (test : Obj → EM σ Bool) (n : Nat) (lo hi : Int) (s : σ) :
    rightLoop W test (n + 1) (.int lo) (.int hi) s =
      if lo < hi then (test (.int ((lo + hi) / 2)) >>= fun b =>
        if b = true then rightLoop W test n (.int lo) (.int ((lo + hi) / 2))
        else rightLoop W test n (.int ((lo + hi) / 2 + 1)) (.int hi)) s
      else (.ok (.int lo), s) := by
  by_cases h : lo < hi
  · rw [if_pos h]
    simp only [rightLoop, bind_run, ltE_int, h, decide_true, if_true]
    rfl
  · rw [if_neg h]
    simp only [rightLoop, bind_run, ltE_int, h, decide_false, Bool.false_eq_true, if_false]
    rfl

/-- `m` probes are enough for a range shorter than `2 ^ m`, whatever the tests do. -/
theorem rightLoop_enough (W : World σ) (test : Obj → EM σ Bool) : ∀ (m f f' : Nat) (lo hi : Int) (s : σ), hi - lo < 2 ^ m →
    m < f → m < f' → rightLoop W test f (.int lo) (.int hi) s = rightLoop W test f' (.int lo) (.int hi) s := by
  intro m
  induction m with
  | zero =>
    intro f f' lo hi s h hf hf'
    obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hf)
    obtain ⟨f', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hf')
    have : ¬lo < hi := by simp at h; omega
    rw [rightLoop_int, rightLoop_int, if_neg this, if_neg this]
  | succ m ih =>
    intro f f' lo hi s h hf hf'
    obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show f ≠ 0 by omega)
    obtain ⟨f', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show f' ≠ 0 by omega)
    rw [rightLoop_int, rightLoop_int]
    split
    · rw [Int.pow_succ] at h
      simp only [bind_run]
      rcases test (.int ((lo + hi) / 2)) s with ⟨_ | b, s⟩
      · rfl
      · cases b
        · exact ih f f' _ _ s (by omega) (by omega) (by omega)
        · exact ih f f' _ _ s (by omega) (by omega) (by omega)
    · rfl

/-- `leftLoop` goes where `rightLoop` goes with the opposite test. -/
theorem leftLoop_eq (W : World σ) (test : Obj → EM σ Bool) : ∀ (n : Nat) (lo hi : Obj),
    leftLoop W test n lo hi = rightLoop W (fun mid => test mid >>= fun b => pure !b) n lo hi
  | 0, _, _ => rfl
  | n + 1, lo, hi => by
    funext s
    simp only [leftLoop, rightLoop, leftLoop_eq W test n, bind_run]
    rcases ltE W lo hi s with ⟨_ | b, s⟩ <;> try rfl
    cases b <;> try rfl
    simp only [if_true, bind_run]
    rcases midE W lo hi s with ⟨_ | m, s⟩ <;> try rfl
    dsimp only
    rcases test m s with ⟨_ | b, s⟩ <;> try rfl
    cases b <;> rfl

/-- The position between the tests that are false and those that are true. -/
theorem rightLoop_position (W : World σ) (test : Obj → EM σ Bool) (g : Nat → Bool) (n : Nat)
    (hg : ∀ (i : Nat), i < n → ∀ s, test (.int i) s = (.ok (g i), s)) (hm : ∀ i j, i ≤ j → j < n → g i = true → g j = true) :
    ∀ (m f lo hi : Nat) (s : σ), hi - lo < 2 ^ m → m < f → lo ≤ hi → hi ≤ n → ∃ ip : Nat, lo ≤ ip ∧ ip ≤ hi ∧
      rightLoop W test f (.int lo) (.int hi) s = (.ok (.int ip), s) ∧
      (∀ j, lo ≤ j → j < ip → g j = false) ∧ (∀ j, ip ≤ j → j < hi → g j = true) := by
  intro m
  induction m with
  | zero =>
    intro f lo hi s h hf hle hn
    obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hf)
    have : ¬((lo : Int) < hi) := by simp at h; omega
    refine ⟨lo, Nat.le_refl _, hle, by rw [rightLoop_int, if_neg this], fun j _ _ => by omega, fun j _ _ => by omega⟩
  | succ m ih =>
    intro f lo hi s h hf hle hn
    obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show f ≠ 0 by omega)
    rw [rightLoop_int]
    by_cases hlt : (lo : Int) < hi
    · rw [Nat.pow_succ] at h
      have e : ((lo : Int) + hi) / 2 = ((lo + hi) / 2 : Nat) := by omega
      have e1 : (((lo + hi) / 2 : Nat) : Int) + 1 = ((lo + hi) / 2 + 1 : Nat) := by omega
      rw [if_pos hlt, bind_run, e, hg _ (by omega) s, e1]
      dsimp only
      cases hb : g ((lo + hi) / 2) with
      | true =>
        obtain ⟨ip, h1, h2, h3, h4, h5⟩ := ih f lo ((lo + hi) / 2) s (by omega) (by omega) (by omega) (by omega)
        refine ⟨ip, h1, by omega, by rw [if_pos rfl]; exact h3, h4, fun j hj hj' => ?_⟩
        by_cases hc : j < (lo + hi) / 2
        · exact h5 j hj hc
        · exact hm _ j (by omega) (by omega) hb
      | false =>
        obtain ⟨ip, h1, h2, h3, h4, h5⟩ := ih f ((lo + hi) / 2 + 1) hi s (by omega) (by omega) (by omega) (by omega)
        refine ⟨ip, by omega, h2, by rw [if_neg (by decide)]; exact h3, fun j hj hj' => ?_, h5⟩
        by_cases hc : (lo + hi) / 2 < j
        · exact h4 j (by omega) hj'
        · cases hj2 : g j with
          | false => rfl
          | true => exact absurd (hm j ((lo + hi) / 2) (by omega) (by omega) hj2) (by simp [hb])
    · rw [if_neg hlt]
      exact ⟨lo, Nat.le_refl _, hle, rfl, fun j _ _ => by omega, fun j _ _ => by omega⟩

end

/-- Code that never raises and leaves the state: the items `0 ... n - 1` of `a`, whose keys are `k`, and `<` between these and `x`,
with the truth `lt`. -/
structure Honest {σ : Type} (W : World σ) (a x key : Obj) (n : Nat) (k : Nat → Obj) (lt : Obj → Obj → Bool) : Prop where
  item : ∀ i, i < n → ∀ s, ∃ v, W.getitem a (.int i) s = (.ok v, s) ∧ KeyedIs W key v s (.ok (k i), s)
  left : ∀ i, i < n → ∀ s, ltE W (k i) x s = (.ok (lt (k i) x), s)
  right : ∀ i, i < n → ∀ s, ltE W x (k i) s = (.ok (lt x (k i)), s)

/-- `lt` is a strict weak order on the keys and `x`, and the keys are sorted by it: no later one is less than an earlier one. -/
structure Sorted (x : Obj) (n : Nat) (k : Nat → Obj) (lt : Obj → Obj → Bool) : Prop where
  asymm : ∀ a b, (a = x ∨ ∃ i, i < n ∧ a = k i) → (b = x ∨ ∃ i, i < n ∧ b = k i) → lt a b = true → lt b a = false
  weak : ∀ a b c, (a = x ∨ ∃ i, i < n ∧ a = k i) → (b = x ∨ ∃ i, i < n ∧ b = k i) → (c = x ∨ ∃ i, i < n ∧ c = k i) →
    lt a b = true → lt a c = true ∨ lt c b = true
  sorted : ∀ i j, i < j → j < n → lt (k j) (k i) = false

/-- `hi` is this number, given as it is or as a `None` for which `len(a)` gives it. -/
def Upto {σ : Type} (W : World σ) (a hi : Obj) (h : Nat) : Prop := hi = .int h ∨ hi = none' ∧ ∀ s, W.len a s = (.ok (.int h), s)

/-- `f` makes at most `m` probes when `hi - lo < 2 ^ m`, so at most `(hi - lo).bit_length()`, whatever the objects do: allowing more
changes nothing. -/
def ProbesIs (f : Bisect) : Prop :=
  ∀ (σ : Type) (W : World σ) (m fuel : Nat) (a x key : Obj) (lo hi : Int) (s : σ), hi - lo < 2 ^ m → m < fuel →
    f W fuel a x (.int lo) (.int hi) key s = f W (m + 1) a x (.int lo) (.int hi) key s

/-- In a sorted sequence the outcome is the position right of every item that `x` is not less than. -/
def RightPosition : Prop := ProbesIs bisectRightE ∧
  ∀ (σ : Type) (W : World σ) (a x key hi : Obj) (n lo h m fuel : Nat) (k : Nat → Obj) (lt : Obj → Obj → Bool) (s : σ),
    Honest W a x key n k lt → Sorted x n k lt → Upto W a hi h → lo ≤ h → h ≤ n → h - lo < 2 ^ m → m < fuel →
    ∃ ip : Nat, lo ≤ ip ∧ ip ≤ h ∧ bisectRightE W fuel a x (.int lo) hi key s = (.ok (.int ip), s) ∧
      (∀ j, lo ≤ j → j < ip → lt x (k j) = false) ∧ (∀ j, ip ≤ j → j < h → lt x (k j) = true)

/-- In a sorted sequence the outcome is the position right of every item that is less than `x`. -/
def LeftPosition : Prop := ProbesIs bisectLeftE ∧
  ∀ (σ : Type) (W : World σ) (a x key hi : Obj) (n lo h m fuel : Nat) (k : Nat → Obj) (lt : Obj → Obj → Bool) (s : σ),
    Honest W a x key n k lt → Sorted x n k lt → Upto W a hi h → lo ≤ h → h ≤ n → h - lo < 2 ^ m → m < fuel →
    ∃ ip : Nat, lo ≤ ip ∧ ip ≤ h ∧ bisectLeftE W fuel a x (.int lo) hi key s = (.ok (.int ip), s) ∧
      (∀ j, lo ≤ j → j < ip → lt (k j) x = true) ∧ (∀ j, ip ≤ j → j < h → lt (k j) x = false)

/-- In a sorted sequence `insort_right` is one `a.insert(ip, x)`, with `ip` right of every item that `kx` is not less than, where `kx`
is `key(x)`, or `x` without a key. -/
def InsortRightPosition : Prop :=
  ∀ (σ : Type) (W : World σ) (a x kx key hi : Obj) (n lo h m fuel : Nat) (k : Nat → Obj) (lt : Obj → Obj → Bool) (s : σ),
    KeyedIs W key x s (.ok kx, s) → Honest W a kx key n k lt → Sorted kx n k lt → Upto W a hi h → lo ≤ h → h ≤ n →
    h - lo < 2 ^ m → m < fuel →
    ∃ ip : Nat, lo ≤ ip ∧ ip ≤ h ∧ insortRightE W fuel a x (.int lo) hi key s = insertE W a (.int ip) x s ∧
      (∀ j, lo ≤ j → j < ip → lt kx (k j) = false) ∧ (∀ j, ip ≤ j → j < h → lt kx (k j) = true)

/-- In a sorted sequence `insort_left` is one `a.insert(ip, x)`, with `ip` right of every item that is less than `kx`. -/
def InsortLeftPosition : Prop :=
  ∀ (σ : Type) (W : World σ) (a x kx key hi : Obj) (n lo h m fuel : Nat) (k : Nat → Obj) (lt : Obj → Obj → Bool) (s : σ),
    KeyedIs W key x s (.ok kx, s) → Honest W a kx key n k lt → Sorted kx n k lt → Upto W a hi h → lo ≤ h → h ≤ n →
    h - lo < 2 ^ m → m < fuel →
    ∃ ip : Nat, lo ≤ ip ∧ ip ≤ h ∧ insortLeftE W fuel a x (.int lo) hi key s = insertE W a (.int ip) x s ∧
      (∀ j, lo ≤ j → j < ip → lt (k j) kx = true) ∧ (∀ j, ip ≤ j → j < h → lt (k j) kx = false)

section
variable {σ : Type}

theorem keyed_run {W : World σ} {key v k : Obj} {s : σ} (h : KeyedIs W key v s (.ok k, s)) : keyedE W key v s = (.ok k, s) := by
  by_cases hk : key = none'
  · rw [keyedE, if_pos hk]; exact (h.1 hk).symm
  · rw [keyedE, if_neg hk]; exact (h.2 hk).symm

theorem search_run {W : World σ} {a hi : Obj} {h : Nat} (hh : Upto W a hi h) (loop : Obj → Obj → EM σ Obj) (lo : Nat) (s : σ) :
    searchE W loop a (.int lo) hi s = loop (.int lo) (.int h) s := by
  have h0 : ltE W (.int lo) (.int 0) s = (.ok false, s) := by
    rw [ltE_int, decide_eq_false (by omega)]
  rw [searchE, bind_run, h0]
  dsimp only
  rw [if_neg (by decide)]
  rcases hh with rfl | ⟨rfl, hl⟩
  · rfl
  · rw [bind_run, hiE, if_pos rfl, hl s]

theorem right_probes : ProbesIs bisectRightE := by
  intro σ W m fuel a x key lo hi s h hf
  simp only [right_eq, searchE, hiE, bind_run, if_neg (show ¬Obj.int hi = none' by simp [none'])]
  rcases ltE W (.int lo) (.int 0) s with ⟨_ | b, s⟩
  · rfl
  · cases b
    · exact rightLoop_enough W _ m _ _ lo hi s h hf (Nat.lt_succ_self m)
    · rfl

theorem left_probes : ProbesIs bisectLeftE := by
  intro σ W m fuel a x key lo hi s h hf
  simp only [left_eq, searchE, hiE, bind_run, if_neg (show ¬Obj.int hi = none' by simp [none']), leftLoop_eq]
  rcases ltE W (.int lo) (.int 0) s with ⟨_ | b, s⟩
  · rfl
  · cases b
    · exact rightLoop_enough W _ m _ _ lo hi s h hf (Nat.lt_succ_self m)
    · rfl

end

theorem rightPosition_proven : RightPosition := by
  refine ⟨right_probes, fun σ W a x key hi n lo h m fuel k lt s hW hS hh h1 h2 h3 h4 => ?_⟩
  rw [right_eq, search_run hh]
  refine rightLoop_position W _ (fun i => lt x (k i)) n (fun i hi s => ?_) (fun i j hij hj ht => ?_) m fuel lo h s h3 h4 h1 h2
  · obtain ⟨v, v1, v2⟩ := hW.item i hi s
    simp only [testR, bind_run, v1, keyed_run v2, hW.right i hi s]
  · by_cases e : i = j
    · exact e ▸ ht
    · have hlt : i < j := by omega
      rcases hS.weak x (k i) (k j) (.inl rfl) (.inr ⟨i, by omega, rfl⟩) (.inr ⟨j, hj, rfl⟩) ht with h | h
      · exact h
      · exact absurd h (by simp [hS.sorted i j hlt hj])

theorem leftPosition_proven : LeftPosition := by
  refine ⟨left_probes, fun σ W a x key hi n lo h m fuel k lt s hW hS hh h1 h2 h3 h4 => ?_⟩
  rw [left_eq, search_run hh, leftLoop_eq]
  have hg : ∀ (i : Nat), i < n → ∀ s, (testL W a x key (.int i) >>= fun b => pure !b) s = (.ok (!lt (k i) x), s) := fun i hi s => by
    obtain ⟨v, v1, v2⟩ := hW.item i hi s
    simp only [testL, bind_run, v1, keyed_run v2, hW.left i hi s, pure_run]
  have hm : ∀ i j, i ≤ j → j < n → (!lt (k i) x) = true → (!lt (k j) x) = true := fun i j hij hj ht => by
    by_cases e : i = j
    · exact e ▸ ht
    · have hlt : i < j := by omega
      cases hc : lt (k j) x with
      | false => rfl
      | true =>
        rcases hS.weak (k j) x (k i) (.inr ⟨j, hj, rfl⟩) (.inl rfl) (.inr ⟨i, by omega, rfl⟩) hc with h | h
        · exact absurd h (by simp [hS.sorted i j hlt hj])
        · simp [h] at ht
  obtain ⟨ip, p1, p2, p3, p4, p5⟩ := rightLoop_position W (fun mid => testL W a x key mid >>= fun b => pure !b)
    (fun i => !lt (k i) x) n hg hm m fuel lo h s h3 h4 h1 h2
  exact ⟨ip, p1, p2, p3, fun j a b => by simpa using p4 j a b, fun j a b => by simpa using p5 j a b⟩

theorem insortRightPosition_proven : InsortRightPosition := by
  intro σ W a x kx key hi n lo h m fuel k lt s hk hW hS hh h1 h2 h3 h4
  obtain ⟨ip, p1, p2, p3, p4⟩ := rightPosition_proven.2 σ W a kx key hi n lo h m fuel k lt s hW hS hh h1 h2 h3 h4
  exact ⟨ip, p1, p2, by simp only [insortRight_eq, bind_run, keyed_run hk, p3], p4⟩

theorem insortLeftPosition_proven : InsortLeftPosition := by
  intro σ W a x kx key hi n lo h m fuel k lt s hk hW hS hh h1 h2 h3 h4
  obtain ⟨ip, p1, p2, p3, p4⟩ := leftPosition_proven.2 σ W a kx key hi n lo h m fuel k lt s hW hS hh h1 h2 h3 h4
  exact ⟨ip, p1, p2, by simp only [insortLeft_eq, bind_run, keyed_run hk, p3], p4⟩

end PyLean.Accel.BisectObj

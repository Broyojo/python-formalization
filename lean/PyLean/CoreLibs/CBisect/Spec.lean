import PyLean.CoreLibs.CBisect.Model

/-!
The exact outcomes of the functions of `Model.lean`. `Then r R k` says that an exception of the step `r` is the outcome `R`, in the state it
leaves, and that `k` holds after a value. Each `...Is ... r ↔ r = f ...` says what the outcome is, and that there is no other.
-/

namespace PyLean.CoreLibs.CBisect

open PyLean PyLean.Accel.BisectObj
open PyLean.CoreLibs.Functools.Eff (Ref EM raise Then Stops bind_run pure_run raise_run)

section
variable {σ α β : Type}

theorem then_iff {m : EM σ α} {f : α → EM σ β} {s : σ} {r : Py β × σ} {k : α → σ → Prop} (h : ∀ a s', k a s' ↔ r = f a s') :
    Then (m s) r k ↔ r = (m >>= f) s := by
  rw [bind_run]
  unfold Then Stops
  rcases m s with ⟨e | a, s1⟩
  · constructor
    · exact fun g => g.1 e s1 rfl
    · rintro rfl
      exact ⟨by rintro _ _ ⟨⟩; rfl, by rintro _ _ ⟨⟩⟩
  · constructor
    · exact fun g => (h a s1).1 (g.2 a s1 rfl)
    · intro g
      exact ⟨by rintro _ _ ⟨⟩, by rintro _ _ ⟨⟩; exact (h a s1).2 g⟩

variable (W : CWorld σ)

def Fits (n : Int) : Prop := ssizeMin ≤ n ∧ n ≤ ssizeMax

/-- `lo` as an index that fits and is not negative; then `k`. -/
def LoIs (o : Obj) (s : σ) (r : Py β × σ) (k : Int → σ → Prop) : Prop :=
  Then (indexE W o s) r fun n s =>
    (¬ Fits n → r = (.error (.overflowError "Python int too large to convert to C ssize_t"), s)) ∧
    (Fits n → n < 0 → r = (.error (.valueError "lo cannot be negative"), s)) ∧ (Fits n → 0 ≤ n → k n s)

/-- `None` is -1; else an object with `__index__` as an index that fits. -/
def HiIs (o : Obj) (s : σ) (r : Py β × σ) (k : Int → σ → Prop) : Prop :=
  let ok : Prop := ∀ q, o = .ref q → W.isIndex q s = true
  (o = none' → k (-1) s) ∧
  (o ≠ none' → ¬ ok → r = (.error (.typeError ("argument should be integer or None, not '" ++ W.tpName o s ++ "'")), s)) ∧
  (o ≠ none' → ok → Then (indexE W o s) r fun n s =>
    (¬ Fits n → r = (.error (.overflowError ("cannot fit '" ++ W.tpName o s ++ "' into an index-sized integer")), s)) ∧ (Fits n → k n s))

/-- The slot, or the `TypeError` for an object without one: one text for a mapping, one for any other. -/
def SlotIs (o : Obj) (s : σ) (r : Py β × σ) (k : Nat → σ → Prop) : Prop :=
  (∀ f, W.sqItem o s = some f → k f s) ∧
  (W.sqItem o s = none → W.hasSubscript o s = true → r = (.error (.typeError (W.tpName o s ++ " is not a sequence")), s)) ∧
  (W.sqItem o s = none → W.hasSubscript o s = false →
    r = (.error (.typeError ("'" ++ W.tpName o s ++ "' object does not support indexing")), s))

/-- `a < b` for a probe `litem`. If there is a slot and `litem` has the type `tp`, the slot is called first: `True` and `False` count as they
are and any other object by its truth, but after `NotImplemented` the whole `a < b` runs, slot and all, and the slot is not used again.
Without a slot or for another type `a < b` runs at once. -/
def LessIs (tp : Nat) (c : Option Nat) (litem a b : Obj) (s : σ) (r : Py β × σ) (k : Bool → Option Nat → σ → Prop) : Prop :=
  (∀ f, c = some f → W.tp litem s = tp → Then (W.compare f a b s) r fun o s =>
    (o = true' → k true c s) ∧ (o = false' → k false c s) ∧
    (o = notImpl → Then (ltE W.toWorld a b s) r fun res s => k res none s) ∧
    (o ≠ true' → o ≠ false' → o ≠ notImpl → Then (truthE W.toWorld o s) r fun res s => k res c s)) ∧
  (c = none ∨ W.tp litem s ≠ tp → Then (ltE W.toWorld a b s) r fun res s => k res c s)

/-- The search between `lo` and `hi`, at most `n` apart: while `lo < hi`, one probe at `mid = (lo + hi) // 2`, by the slot; `key` is called
once on what it gives, if there is one. `right` asks `item < litem` and goes on below `mid` if that is true, else from `mid + 1` on; `left`
asks `litem < item` and goes on from `mid + 1` if that is true, else below `mid`. -/
def LoopIs (d : Side) (list item key : Obj) (f tp : Nat) : Nat → Option Nat → Int → Int → σ → Py Int × σ → Prop
  | 0, _, lo, _, s, r => r = (.ok lo, s)
  | n + 1, c, lo, hi, s, r => (hi ≤ lo → r = (.ok lo, s)) ∧ (lo < hi →
    let mid := (lo + hi) / 2
    Then (W.item f list mid s) r fun v s => ∃ k, KeyedIs W.toWorld key v s k ∧ Then k r fun v s =>
      match d with
      | .right => LessIs W tp c v item v s r fun res c s =>
        (res = true → LoopIs d list item key f tp n c lo mid s r) ∧ (res = false → LoopIs d list item key f tp n c (mid + 1) hi s r)
      | .left => LessIs W tp c v v item s r fun res c s =>
        (res = true → LoopIs d list item key f tp n c (mid + 1) hi s r) ∧ (res = false → LoopIs d list item key f tp n c lo mid s r))

/-- `internal_bisect_right` and `_left`: a `hi` of -1 is the length, taken first; then the slot of the sequence is read, which fails even
for an empty range; the type of `item` and its comparison are read once, before the first probe. -/
def InternalIs (d : Side) (list item : Obj) (lo hi : Int) (key : Obj) (s : σ) (r : Py Int × σ) : Prop :=
  let go (hi : Int) (s : σ) : Prop := SlotIs W list s r fun f s =>
    LoopIs W d list item key f (W.tp item s) (hi - lo).toNat (W.richcompare (W.tp item s) s) lo hi s r
  (hi = -1 → Then (W.size list s) r fun n s => go n s) ∧ (hi ≠ -1 → go hi s)

/-- `bisect_right` and `bisect_left`: `lo` is converted, then `hi`, then the search, whose result is a new `int`. -/
def BisectIs (d : Side) (a x lo hi key : Obj) (s : σ) (r : Py Obj × σ) : Prop :=
  LoIs W lo s r fun lo s => HiIs W hi s r fun hi s => ∃ p, InternalIs W d a x lo hi key s p ∧ Then p r fun i s => r = (.ok (.int i), s)

/-- `insort_right` and `insort_left`: `lo` and `hi` are converted, then `key(x)`, once, if there is a key; the search for that; then an
exact list takes `x` itself at the position, and for any other object `insert` is looked up and, if it can be called, called with the
position and `x`. -/
def InsortIs (d : Side) (a x lo hi key : Obj) (s : σ) (r : Py Unit × σ) : Prop :=
  LoIs W lo s r fun lo s => HiIs W hi s r fun hi s => ∃ k, KeyedIs W.toWorld key x s k ∧ Then k r fun kx s =>
    ∃ p, InternalIs W d a kx lo hi key s p ∧ Then p r fun i s =>
      (W.isList a s = true → r = W.listInsert a i x s) ∧
      (W.isList a s = false → Then (W.getInsert a s) r fun f s =>
        (W.callable f s = true → Then (W.callInsert f (.int i) x s) r fun _ s => r = (.ok (), s)) ∧
        (W.callable f s = false → r = (.error (.typeError ("attribute of type '" ++ W.tpName f s ++ "' is not callable")), s)))

/-! ### Each is the body -/

theorem fits_iff (n : Int) : (n < ssizeMin ∨ n > ssizeMax) ↔ ¬ Fits n := by unfold Fits; omega

theorem look_run {γ : Type} (f : σ → α) (g : α → EM σ γ) (s : σ) : (look f >>= g) s = g (f s) s := rfl

theorem lo_iff {f : Int → EM σ β} {k : Int → σ → Prop} {r : Py β × σ} (o : Obj) (s : σ) (h : ∀ n s, Fits n → 0 ≤ n → (k n s ↔ r = f n s)) :
    LoIs W o s r k ↔ r = (convLo W o >>= f) s := by
  have e : (convLo W o >>= f) s = (indexE W o >>= fun n => (if n < ssizeMin ∨ n > ssizeMax then raise tooLargeErr
      else if n < 0 then raise loNegErr else pure n) >>= f) s := by
    simp only [convLo, bind_run]
    rcases indexE W o s with ⟨_ | n, s⟩ <;> rfl
  rw [e]
  refine then_iff fun n s => ?_
  by_cases hf : Fits n
  · rw [ite_eq_right fun g => (fits_iff n).1 g hf]
    by_cases h0 : n < 0
    · rw [ite_eq_left h0]
      exact ⟨fun g => g.2.1 hf h0, fun g => ⟨fun g' => absurd hf g', fun _ _ => g, fun _ _ => by omega⟩⟩
    · rw [ite_eq_right h0]
      have := h n s hf (by omega)
      exact ⟨fun g => this.1 (g.2.2 hf (by omega)), fun g => ⟨fun g' => absurd hf g', fun _ g' => absurd g' h0, fun _ _ => this.2 g⟩⟩
  · rw [ite_eq_left ((fits_iff n).2 hf)]
    exact ⟨fun g => g.1 hf, fun g => ⟨fun _ => g, fun g' => absurd g' hf, fun g' => absurd g' hf⟩⟩

theorem hi_iff {f : Int → EM σ β} {k : Int → σ → Prop} {r : Py β × σ} (o : Obj) (s : σ) (h : ∀ n s, Fits n → (k n s ↔ r = f n s)) :
    HiIs W o s r k ↔ r = (convHi W o >>= f) s := by
  unfold HiIs
  by_cases ho : o = none'
  · have e : (convHi W o >>= f) s = f (-1) s := by simp only [convHi, ite_eq_left ho]; rfl
    rw [e]
    have := h (-1) s (by unfold Fits ssizeMin ssizeMax; omega)
    exact ⟨fun g => this.1 (g.1 ho), fun g => ⟨fun _ => this.2 g, fun g' => absurd ho g', fun g' => absurd ho g'⟩⟩
  · have hb : (∀ q, o = .ref q → W.isIndex q s = true) ↔ isIndexE W o s = true := by
      cases o <;> simp [isIndexE]
    by_cases hi : ∀ q, o = .ref q → W.isIndex q s = true
    · have e : (convHi W o >>= f) s = (indexE W o >>= fun n => (if n < ssizeMin ∨ n > ssizeMax then
          (look (W.tpName o) >>= fun t => raise (fitErr t)) else pure n) >>= f) s := by
        simp only [convHi, ite_eq_right ho, bind_run, look, hb.1 hi, ite_true]
        rcases indexE W o s with ⟨_ | n, s⟩ <;> rfl
      rw [e]
      have t := then_iff (m := indexE W o) (s := s) (r := r) (f := fun n => (if n < ssizeMin ∨ n > ssizeMax then
          (look (W.tpName o) >>= fun t => raise (fitErr t)) else pure n) >>= f)
        (k := fun n s => (¬ Fits n → r = (.error (.overflowError ("cannot fit '" ++ W.tpName o s ++ "' into an index-sized integer")), s)) ∧
          (Fits n → k n s)) fun n s => by
          by_cases hf : Fits n
          · rw [ite_eq_right fun g => (fits_iff n).1 g hf]
            exact ⟨fun g => (h n s hf).1 (g.2 hf), fun g => ⟨fun g' => absurd hf g', fun _ => (h n s hf).2 g⟩⟩
          · rw [ite_eq_left ((fits_iff n).2 hf)]
            exact ⟨fun g => g.1 hf, fun g => ⟨fun _ => g, fun g' => absurd g' hf⟩⟩
      exact ⟨fun g => t.1 (g.2.2 ho hi), fun g => ⟨fun g' => absurd g' ho, fun _ g' => absurd hi g', fun _ _ => t.2 g⟩⟩
    · have e : (convHi W o >>= f) s = (.error (hiTypeErr (W.tpName o s)), s) := by
        have : isIndexE W o s = false := by
          cases hc : isIndexE W o s with
          | false => rfl
          | true => exact absurd (hb.2 hc) hi
        simp only [convHi, ite_eq_right ho, bind_run, look, this, Bool.false_eq_true, ite_false, raise_run]
      rw [e]
      exact ⟨fun g => g.2.1 ho hi, fun g => ⟨fun g' => absurd g' ho, fun _ _ => g, fun _ g' => absurd g' hi⟩⟩

theorem slot_iff {f : Nat → EM σ β} {k : Nat → σ → Prop} {r : Py β × σ} (o : Obj) (s : σ) (h : ∀ n, k n s ↔ r = f n s) :
    SlotIs W o s r k ↔ r = (getSqItem W o >>= f) s := by
  unfold SlotIs
  simp only [getSqItem, bind_run, look]
  cases hq : W.sqItem o s with
  | some q => simp only [Option.some.injEq, forall_eq', reduceCtorEq, false_implies, and_true, pure_run]; exact h q
  | none =>
    cases hm : W.hasSubscript o s <;>
      simp [bind_run, look, raise_run, mappingErr, noIndexErr, hm]

theorem less_iff {f : Bool × Option Nat → EM σ β} {k : Bool → Option Nat → σ → Prop} {r : Py β × σ} (tp : Nat) (c : Option Nat)
    (litem a b : Obj) (s : σ) (h : ∀ res c s, k res c s ↔ r = f (res, c) s) :
    LessIs W tp c litem a b s r k ↔ r = (lessC W tp c litem a b >>= f) s := by
  unfold LessIs
  have plain : Then (ltE W.toWorld a b s) r (fun res s => k res c s) ↔ r = (ltE W.toWorld a b >>= fun res => f (res, c)) s :=
    then_iff fun res s => h res c s
  have ep : ∀ (g : Bool → EM σ β), ((ltE W.toWorld a b >>= fun res => pure (res, c)) >>= f) s = (ltE W.toWorld a b >>= fun res => f (res, c)) s := by
    intro _
    simp only [bind_run]
    rcases ltE W.toWorld a b s with ⟨_ | n, s⟩ <;> rfl
  by_cases ht : W.tp litem s = tp
  · cases c with
    | none =>
      have e : (lessC W tp none litem a b >>= f) s = (ltE W.toWorld a b >>= fun res => f (res, none)) s := ep (fun _ => pure () >>= fun _ => f (true, none))
      rw [e, ← plain]
      exact ⟨fun g => g.2 (.inl rfl), fun g => ⟨by simp, fun _ => g⟩⟩
    | some q =>
      have e : (lessC W tp (some q) litem a b >>= f) s = (W.compare q a b >>= fun o => (if o = true' then pure (true, some q)
          else if o = false' then pure (false, some q) else if o = notImpl then (ltE W.toWorld a b >>= fun res => pure (res, none))
          else (truthE W.toWorld o >>= fun res => pure (res, some q))) >>= f) s := by
        simp only [lessC, bind_run, look, ht, decide_true]
        rcases W.compare q a b s with ⟨_ | o, s⟩ <;> rfl
      rw [e, ← then_iff (k := fun o s => (o = true' → k true (some q) s) ∧ (o = false' → k false (some q) s) ∧
        (o = notImpl → Then (ltE W.toWorld a b s) r fun res s => k res none s) ∧
        (o ≠ true' → o ≠ false' → o ≠ notImpl → Then (truthE W.toWorld o s) r fun res s => k res (some q) s))]
      · constructor
        · exact fun g => g.1 q rfl ht
        · exact fun g => ⟨by rintro _ ⟨⟩ _; exact g, by rintro (⟨⟨⟩⟩ | g'); exact absurd ht g'⟩
      · intro o s
        by_cases h1 : o = true'
        · subst h1
          rw [ite_eq_left rfl]
          exact ⟨fun g => (h _ _ _).1 (g.1 rfl), fun g => ⟨fun _ => (h _ _ _).2 g, by simp [true', false'], by simp [true', notImpl], by simp⟩⟩
        · rw [ite_eq_right h1]
          by_cases h2 : o = false'
          · subst h2
            rw [ite_eq_left rfl]
            exact ⟨fun g => (h _ _ _).1 (g.2.1 rfl), fun g => ⟨fun g' => absurd g' h1, fun _ => (h _ _ _).2 g, by simp [false', notImpl], by simp⟩⟩
          · rw [ite_eq_right h2]
            by_cases h3 : o = notImpl
            · subst h3
              rw [ite_eq_left rfl]
              have e : ((ltE W.toWorld a b >>= fun res => pure (res, none)) >>= f) s = (ltE W.toWorld a b >>= fun res => f (res, none)) s := by
                simp only [bind_run]
                rcases ltE W.toWorld a b s with ⟨_ | n, s⟩ <;> rfl
              rw [e, ← then_iff (k := fun res s => k res none s) fun res s => h res none s]
              exact ⟨fun g => g.2.2.1 rfl, fun g => ⟨fun g' => absurd g' h1, fun g' => absurd g' h2, fun _ => g, by simp⟩⟩
            · rw [ite_eq_right h3]
              have e : ((truthE W.toWorld o >>= fun res => pure (res, some q)) >>= f) s = (truthE W.toWorld o >>= fun res => f (res, some q)) s := by
                simp only [bind_run]
                rcases truthE W.toWorld o s with ⟨_ | n, s⟩ <;> rfl
              rw [e, ← then_iff (k := fun res s => k res (some q) s) fun res s => h res (some q) s]
              exact ⟨fun g => g.2.2.2 h1 h2 h3, fun g => ⟨fun g' => absurd g' h1, fun g' => absurd g' h2, fun g' => absurd g' h3, fun _ _ _ => g⟩⟩
  · have e : (lessC W tp c litem a b >>= f) s = (ltE W.toWorld a b >>= fun res => f (res, c)) s := by
      rw [← ep (fun _ => f (true, none))]
      simp only [lessC, look_run, bind_run, look, ht, decide_false]
    rw [e, ← plain]
    exact ⟨fun g => g.2 (.inr ht), fun g => ⟨fun _ _ g' => absurd g' ht, fun _ => g⟩⟩

theorem keyed_iff (key v : Obj) (s : σ) (k : Py Obj × σ) : KeyedIs W.toWorld key v s k ↔ k = keyedE W.toWorld key v s :=
  ⟨fun h => keyed_det h (keyed_is W.toWorld key v s), fun h => h ▸ keyed_is W.toWorld key v s⟩

theorem keyed_then (key v : Obj) (s : σ) (r : Py β × σ) (K : Obj → σ → Prop) :
    (∃ k, KeyedIs W.toWorld key v s k ∧ Then k r K) ↔ Then (keyedE W.toWorld key v s) r K :=
  ⟨fun ⟨_, h1, h2⟩ => (keyed_iff W key v s _).1 h1 ▸ h2, fun g => ⟨_, (keyed_iff W key v s _).2 rfl, g⟩⟩

theorem ex_iff {P : α → Prop} {Q : α → Prop} {a : α} (h : ∀ x, P x ↔ x = a) : (∃ x, P x ∧ Q x) ↔ Q a :=
  ⟨fun ⟨x, h1, h2⟩ => (h x).1 h1 ▸ h2, fun g => ⟨a, (h a).2 rfl, g⟩⟩

theorem loop_iff (d : Side) (list item key : Obj) (f tp : Nat) : ∀ (n : Nat) (c : Option Nat) (lo hi : Int) (s : σ) (r : Py Int × σ),
    (hi - lo).toNat ≤ n → (LoopIs W d list item key f tp n c lo hi s r ↔ r = loopC W d list item key f tp n c lo hi s)
  | 0, c, lo, hi, s, r, hn => by
    rw [loopC, ite_eq_right (show ¬ lo < hi by omega)]; exact Iff.rfl
  | n + 1, c, lo, hi, s, r, hn => by
    unfold LoopIs loopC
    by_cases hl : lo < hi
    · rw [ite_eq_left hl]
      have step : ∀ (v : Obj) (s : σ), (match d with
          | .right => LessIs W tp c v item v s r fun res c s =>
            (res = true → LoopIs W d list item key f tp n c lo ((lo + hi) / 2) s r) ∧
              (res = false → LoopIs W d list item key f tp n c ((lo + hi) / 2 + 1) hi s r)
          | .left => LessIs W tp c v v item s r fun res c s =>
            (res = true → LoopIs W d list item key f tp n c ((lo + hi) / 2 + 1) hi s r) ∧
              (res = false → LoopIs W d list item key f tp n c lo ((lo + hi) / 2) s r)) ↔
          r = (lessC W tp c v (d.lhs item v) (d.rhs item v) >>= fun p => if d.below p.1 = true then
            loopC W d list item key f tp n p.2 lo ((lo + hi) / 2) else loopC W d list item key f tp n p.2 ((lo + hi) / 2 + 1) hi) s := by
        intro v s
        have low := fun c s => loop_iff d list item key f tp n c lo ((lo + hi) / 2) s r (by omega)
        have high := fun c s => loop_iff d list item key f tp n c ((lo + hi) / 2 + 1) hi s r (by omega)
        cases d with
        | right =>
          refine less_iff W tp c v item v s fun res c s => ?_
          cases res with
          | true => simpa [Side.below] using low c s
          | false => simpa [Side.below] using high c s
        | left =>
          refine less_iff W tp c v v item s fun res c s => ?_
          cases res with
          | true => simpa [Side.below] using high c s
          | false => simpa [Side.below] using low c s
      have h := then_iff (m := W.item f list ((lo + hi) / 2)) (s := s) (r := r) fun v s =>
        (keyed_then W key v s r _).trans (then_iff fun v s => step v s)
      exact ⟨fun g => h.1 (g.2 hl), fun g => ⟨fun g' => by omega, fun _ => h.2 g⟩⟩
    · rw [ite_eq_right hl]
      exact ⟨fun g => g.1 (by omega), fun g => ⟨fun _ => g, fun g' => absurd g' hl⟩⟩

theorem internal_iff (d : Side) (list item : Obj) (lo hi : Int) (key : Obj) (s : σ) (r : Py Int × σ) :
    InternalIs W d list item lo hi key s r ↔ r = internal W d list item lo hi key s := by
  have go : ∀ (hi : Int) (s : σ), (SlotIs W list s r fun f s =>
      LoopIs W d list item key f (W.tp item s) (hi - lo).toNat (W.richcompare (W.tp item s) s) lo hi s r) ↔
      r = (getSqItem W list >>= fun f => look (W.tp item) >>= fun tp => look (W.richcompare tp) >>= fun c =>
        loopC W d list item key f tp (hi - lo).toNat c lo hi) s := fun hi s =>
    slot_iff W list s fun f => loop_iff W d list item key f _ _ _ lo hi s r (Nat.le_refl _)
  unfold InternalIs internal
  by_cases h : hi = -1
  · have e := then_iff (m := W.size list) (s := s) (r := r) fun (n : Nat) s => go n s
    simp only [ite_eq_left h]
    refine Iff.trans ⟨fun g => e.1 (g.1 h), fun g => ⟨fun _ => e.2 g, fun g' => absurd h g'⟩⟩ (Iff.of_eq (congrArg (r = ·) ?_))
    simp only [bind_run]
    rcases W.size list s with ⟨_ | n, s⟩ <;> rfl
  · simp only [ite_eq_right h]
    exact ⟨fun g => (go hi s).1 (g.2 h), fun g => ⟨fun g' => absurd g' h, fun _ => (go hi s).2 g⟩⟩

theorem bisect_iff (d : Side) (a x lo hi key : Obj) (s : σ) (r : Py Obj × σ) :
    BisectIs W d a x lo hi key s r ↔ r = bisectC W d a x lo hi key s :=
  lo_iff W lo s fun _ s _ _ => hi_iff W hi s fun _ s _ => (ex_iff fun p => internal_iff W d a x _ _ key s p).trans (then_iff fun _ _ => Iff.rfl)

theorem keyed_if (d : Side) (a x : Obj) (l h : Int) (key : Obj) (g : Int → EM σ β) (s : σ) :
    (if key = none' then internal W d a x l h key >>= g else W.call key x >>= fun k => internal W d a k l h key >>= g) s =
      (keyedE W.toWorld key x >>= fun k => internal W d a k l h key >>= g) s := by
  by_cases hk : key = none'
  · simp only [keyedE, ite_eq_left hk]; rfl
  · simp only [keyedE, ite_eq_right hk]

theorem insort_iff (d : Side) (a x lo hi key : Obj) (s : σ) (r : Py Unit × σ) :
    InsortIs W d a x lo hi key s r ↔ r = insortC W d a x lo hi key s := by
  refine lo_iff W lo s fun l s _ _ => hi_iff W hi s fun h s _ => ?_
  have e := fun (g : Int → EM σ Unit) => keyed_if W d a x l h key g s
  refine Iff.trans ?_ (Iff.of_eq (congrArg (r = ·) (e _).symm))
  refine (keyed_then W key x s r _).trans (then_iff fun kx s =>
    (ex_iff fun p => internal_iff W d a kx _ _ key s p).trans (then_iff fun i s => ?_))
  change _ ↔ r = (if W.isList a s = true then W.listInsert a i x
    else W.getInsert a >>= fun f => look (W.callable f) >>= fun c => if c = true then W.callInsert f (.int i) x >>= fun _ => pure ()
      else look (W.tpName f) >>= fun t => raise (notCallableErr t)) s
  cases hl : W.isList a s with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, false_implies, true_and, true_implies, ite_false]
    refine then_iff fun f s => ?_
    rw [look_run]
    cases hc : W.callable f s with
    | true =>
      simp only [Bool.true_eq_false, false_implies, and_true, true_implies, ite_true]
      exact then_iff fun _ s => Iff.rfl
    | false => simp [look_run, raise_run, notCallableErr]

end

end PyLean.CoreLibs.CBisect

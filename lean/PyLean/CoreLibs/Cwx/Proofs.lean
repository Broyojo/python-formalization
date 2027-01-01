import PyLean.CoreLibs.Cwx.Laws

/-! Cwx: the functions as they are written have the laws, and the laws leave one answer. -/

namespace PyLean.CoreLibs.Cwx
open PyLean.CoreLibs.Flp (T cs)

theorem loop_told {C O X : Type} (W : World C O X) (event : Event) (co : O) : ∀ n b i (s : Interp C × X), notifyLoop_ W event co n b i s = told W eventName_ event co ((List.range' i n).filter fun j => b.testBit (j - i)) s
  | 0, _, _, _ => rfl
  | n + 1, b, i, s => by
    have tail : ((List.range' (i + 1) n).filter fun j => b.testBit (j - i)) = (List.range' (i + 1) n).filter fun j => (b >>> 1).testBit (j - (i + 1)) := by
      refine List.filter_congr fun j hj => ?_
      have := (List.mem_range'_1.1 hj).1
      rw [Nat.testBit_shiftRight, show 1 + (j - (i + 1)) = j - i by omega]
    have bit : b.testBit (i - i) = decide (b &&& 1 ≠ 0) := by
      rw [Nat.sub_self, Nat.testBit_zero, Nat.and_one_is_mod]
      rcases Nat.mod_two_eq_zero_or_one b with h | h <;> simp [h]
    rw [notifyLoop_, List.range'_succ, List.filter_cons, bit, tail]
    by_cases z : b = 0
    · subst z
      have e : ((List.range' (i + 1) n).filter fun j => (0 >>> 1).testBit (j - (i + 1))) = [] := by simp
      rw [if_pos rfl, e]; rfl
    · rw [if_neg z]
      by_cases k : b &&& 1 ≠ 0
      · rw [if_pos k, if_pos (decide_eq_true k), told]
        cases s.1.watchers i with
        | none => rfl
        | some cb => exact loop_told W event co n _ _ _
      · rw [if_neg k, if_neg (show ¬decide (b &&& 1 ≠ 0) = true by simpa using k)]
        exact loop_told W event co n _ _ _
theorem or_bit : ∀ (a : Fin 256) (i : Fin 8), Fin.ofNat 256 (a.val ||| (1 <<< i.val)) = if h : a.val.testBit i.val = false ∧ a.val + 2 ^ i.val < 256 then ⟨a.val + 2 ^ i.val, h.2⟩ else a := by decide +kernel
theorem and_bit : ∀ (a : Fin 256) (i : Fin 8), Fin.ofNat 256 (a.val &&& (255 ^^^ (1 <<< i.val))) = if a.val.testBit i.val = true then ⟨a.val - 2 ^ i.val, Nat.lt_of_le_of_lt (Nat.sub_le ..) a.isLt⟩ else a := by decide +kernel
theorem add_loop {C : Type} (cb : C) (t : Interp C) (i : Nat) (hi : i < 8) (h : t.watchers i = none) (b : ∀ j, j < i → t.watchers j ≠ none) : ∀ n, n ≤ 8 → 8 - n ≤ i →
    addLoop_ cb t n = (.ok i, ⟨t.put i (some cb), Fin.ofNat 256 (t.active.val ||| (1 <<< i))⟩)
  | 0, _, k => by omega
  | n + 1, l, k => by
    rw [addLoop_]
    by_cases e : 7 - n = i
    · rw [e, h]
    · have := b (7 - n) (by omega)
      cases c : t.watchers (7 - n) with
      | none => exact absurd c this
      | some _ => exact add_loop cb t i hi h b n (by omega) (by omega)
theorem add_full {C : Type} (cb : C) (t : Interp C) (h : ∀ i, i < 8 → t.watchers i ≠ none) : ∀ n, addLoop_ cb t n = (.error ("RuntimeError", cs "no more code watcher IDs available"), t)
  | 0 => rfl
  | n + 1 => by
    rw [addLoop_]
    cases c : t.watchers (7 - n) with
    | none => exact absurd c (h _ (by omega))
    | some _ => exact add_full cb t h n
theorem getD_at {V : Type} (l : List (Option V)) (i : Nat) : l.getD i none = at_ (some l) i := by
  unfold at_; rw [List.getD_eq_getElem?_getD]
  by_cases h : i < l.length
  · simp [h]
  · simp [h, Nat.not_lt.1 h]
theorem size_nat (n : Nat) (h : n < 2 ^ 60) : extraSize_ n = 8 + 8 * n := by unfold extraSize_; omega
theorem grown {V : Type} (old : Extra V) (n i : Nat) (extra : Option V) (h : size old ≤ n) (k : i < n) : IsGrown old (some ((((old.getD []).take (size old)) ++ List.replicate (n - size old) none).set i extra)) n i extra := by
  have e : (old.getD []).take (size old) = old.getD [] := by cases old <;> simp [size]
  have l : (old.getD []).length = size old := by cases old <;> simp [size]
  rw [e]
  have len : ((old.getD [] ++ List.replicate (n - size old) none).set i extra).length = n := by rw [List.length_set, List.length_append, List.length_replicate, l]; omega
  refine ⟨rfl, len, fun j hj => ?_⟩
  unfold at_
  dsimp only
  rw [dif_pos (by omega), List.getElem_set]
  by_cases a : i = j
  · rw [if_pos a, if_pos a.symm]
  · rw [if_neg a, if_neg (Ne.symm a), List.getElem_append]
    cases old with
    | none => simp
    | some x =>
      simp only [Option.getD_some]
      by_cases g : j < x.length
      · simp [g]
      · simp [g]
theorem placed {V : Type} (l : List (Option V)) (i : Nat) (extra : Option V) (h : i < l.length) : IsGrown (some l) (some (l.set i extra)) l.length i extra := by
  refine ⟨rfl, by simp [size], fun j hj => ?_⟩
  unfold at_; dsimp only
  rw [dif_pos (by simpa using hj), dif_pos hj, List.getElem_set]
  by_cases a : i = j
  · rw [if_pos a, if_pos a.symm]
  · rw [if_neg a, if_neg (Ne.symm a)]
theorem law : Law fns where
  eventName := ⟨rfl, rfl⟩
  notify W event co s := by
    show notifyLoop_ W event co 8 _ 0 s = _
    rw [loop_told, List.range_eq_range']; rfl
  add cb t := by
    refine ⟨fun i hi h b => ?_, fun h => add_full cb t h 8⟩
    show addLoop_ cb t 8 = _
    rw [add_loop cb t i hi h b 8 (Nat.le_refl _) (by omega)]
    exact congrArg (fun a => (Except.ok (i : Int), Interp.mk (t.put i (some cb)) a)) (or_bit t.active ⟨i, hi⟩)
  validate t id := by
    refine ⟨fun h => ?_, fun i e h => ?_⟩
    · show validate_ t id = _
      unfold validate_; rw [if_pos (by omega)]
    · show validate_ t id = _
      subst e; unfold validate_; rw [if_neg (by omega), Int.toNat_natCast]
      cases t.watchers i <;> rfl
  clear t id := by
    refine ⟨fun e h => ?_, fun i e h => ?_⟩
    · show clear_ id t = _
      unfold clear_; rw [show validate_ t id = .error e from h]
    · have g : i < 8 := by
        apply Classical.byContradiction; intro g
        have h : validate_ t id = .ok 0 := h
        unfold validate_ at h; rw [if_pos (by omega)] at h; cases h
      show clear_ id t = _
      unfold clear_; rw [show validate_ t id = .ok 0 from h, e, Int.toNat_natCast]
      exact congrArg (fun a => (Except.ok (0 : Int), Interp.mk (t.put i none) a)) (and_bit t.active ⟨i, g⟩)
  extraSize := size_nat
  getExtra index out := by
    refine ⟨rfl, fun x => ⟨fun h => ?_, fun i e => ?_⟩⟩
    · show getExtra_ (some x) index out = _
      unfold getExtra_; dsimp only; rw [if_pos h]
    · subst e; show getExtra_ (some x) i out = _
      unfold getExtra_; dsimp only; rw [if_neg (by omega)]
      cases x with
      | none => rfl
      | some l =>
        dsimp only
        by_cases h : i < l.length
        · rw [if_pos (by omega), Int.toNat_natCast, getD_at]
        · rw [if_neg (by omega)]; unfold at_; dsimp only; rw [dif_neg h]
  grow mem old n i extra h k := by
    refine ⟨fun m => ?_, fun m => ?_⟩
    · show grow_ _ _ _ _ _ _ = _
      unfold grow_; exact if_pos m
    · have m : ¬mem (extraSize_ n) = false := by intro g; exact absurd (m.symm.trans g) (by decide)
      have e : fns.grow mem old (size old) n i extra = (.ok 0, some ((((old.getD []).take (size old)) ++ List.replicate (n - size old) none).set i extra)) := by
        show grow_ _ _ _ _ _ _ = _
        unfold grow_; exact if_neg m
      rw [e]; exact ⟨rfl, grown old n i extra h k⟩
  setExtra U isCode index extra s := by
    refine ⟨fun h => ?_, fun i c e h => ?_⟩
    · show setExtra_ U isCode index extra s = _
      unfold setExtra_; exact if_pos h
    · obtain ⟨x, s⟩ := s
      subst c e
      have g : ¬(true = false ∨ (i : Int) < 0 ∨ (i : Int) ≥ U.count) := by simp; omega
      refine ⟨fun l => ?_, fun l => ?_⟩
      · show setExtra_ U true i extra (x, s) = _
        unfold setExtra_; rw [if_neg g]
        dsimp only [Int.toNat_natCast]
        cases x with
        | none => dsimp only; rw [if_neg (Nat.not_lt_zero i)]; rfl
        | some x => dsimp only; rw [if_neg (show ¬i < x.length from Nat.not_lt.2 l)]; rfl
      · cases x with
        | none => exact absurd l (Nat.not_lt_zero _)
        | some x =>
          refine ⟨some (x.set i extra), placed x i extra l, ?_⟩
          show setExtra_ U true i extra (some x, s) = _
          unfold setExtra_; rw [if_neg g]
          dsimp only [Int.toNat_natCast]
          rw [if_pos (show i < x.length from l)]
          dsimp only [Option.getD_some, Option.map_some]
          rw [getD_at]
          cases at_ (some x) i with
          | none => rfl
          | some old => cases U.freefuncs i <;> rfl
  sizeof b n x hb hx := by
    refine ⟨(b + n * 2 + 7) / 8 * 8, by omega, by omega, by omega, ?_⟩
    cases x with
    | none => rfl
    | some l =>
      show sizeof_ b n (some l) = _
      unfold sizeof_; dsimp only [size, Option.isSome] at hx ⊢
      rw [if_pos rfl]; omega
  codeInit _ := rfl
  codeFini _ := rfl

theorem extra_ext {V : Type} {a b : Extra V} (h : a.isSome = true) (k : b.isSome = true) (l : size a = size b) (e : ∀ j, j < size a → at_ a j = at_ b j) : a = b := by
  cases a with
  | none => cases h
  | some a => cases b with
    | none => cases k
    | some b =>
      refine congrArg some (List.ext_getElem l fun j h1 h2 => ?_)
      have := e j h1
      unfold at_ at this; dsimp only at this
      rwa [dif_pos h1, dif_pos h2] at this
theorem grown_one {V : Type} {old a b : Extra V} {n i : Nat} {e : Option V} (p : IsGrown old a n i e) (q : IsGrown old b n i e) : a = b :=
  extra_ext p.1 q.1 (p.2.1.trans q.2.1.symm) fun j h => (p.2.2 j (p.2.1 ▸ h)).trans (q.2.2 j (p.2.1 ▸ h)).symm

section
variable {F : Fns} (q : Law F)
include q
theorem eventName_det (e : Event) : F.eventName e = eventName_ e := by cases e; exact q.eventName.1; exact q.eventName.2
theorem notify_det {C O X : Type} (W : World C O X) (event : Event) (co : O) (s : Interp C × X) : F.notify W event co s = notify_ W event co s := by
  have := q.notify W event co s
  rw [show F.eventName = eventName_ from funext (eventName_det q)] at this
  exact this.trans (law.notify W event co s).symm
theorem add_det {C : Type} (cb : C) (t : Interp C) : F.add cb t = add_ cb t := by
  obtain ⟨p1, p2⟩ := q.add cb t; obtain ⟨r1, r2⟩ := law.add cb t
  by_cases h : ∃ i, i < 8 ∧ t.watchers i = none
  · have : ∀ n, (∃ i, i < n ∧ t.watchers i = none) → ∃ i, i < n ∧ t.watchers i = none ∧ ∀ j, j < i → t.watchers j ≠ none := by
      intro n; induction n with
      | zero => rintro ⟨i, h, _⟩; omega
      | succ n ih =>
        rintro ⟨i, h, e⟩
        by_cases g : ∃ i, i < n ∧ t.watchers i = none
        · obtain ⟨i, a, b⟩ := ih g; exact ⟨i, by omega, b⟩
        · refine ⟨i, h, e, fun j hj k => g ⟨j, by omega, k⟩⟩
    obtain ⟨i, a, b, c⟩ := this 8 h
    exact (p1 i a b c).trans (r1 i a b c).symm
  · have h : ∀ i, i < 8 → t.watchers i ≠ none := fun i a b => h ⟨i, a, b⟩
    exact (p2 h).trans (r2 h).symm
theorem validate_det {C : Type} (t : Interp C) (id : Int) : F.validate t id = validate_ t id := by
  obtain ⟨p1, p2⟩ := q.validate t id; obtain ⟨r1, r2⟩ := law.validate t id
  by_cases h : id < 0 ∨ 7 < id
  · exact (p1 h).trans (r1 h).symm
  · exact (p2 id.toNat (by omega) (by omega)).trans (r2 id.toNat (by omega) (by omega)).symm
theorem clear_det {C : Type} (t : Interp C) (id : Int) : F.clear id t = clear_ id t := by
  obtain ⟨p1, p2⟩ := q.clear t id; obtain ⟨r1, r2⟩ := law.clear t id
  have v := validate_det q t id
  cases h : validate_ t id with
  | error e => exact (p1 e (v.trans h)).trans (r1 e h).symm
  | ok n =>
    have b : 0 ≤ id ∧ n = 0 := by
      unfold validate_ at h
      by_cases g : id < 0 ∨ id ≥ 8
      · rw [if_pos g] at h; cases h
      · rw [if_neg g] at h
        cases c : t.watchers id.toNat with
        | none => rw [c] at h; cases h
        | some => rw [c] at h; cases h; exact ⟨by omega, rfl⟩
    obtain ⟨b, rfl⟩ := b
    exact (p2 id.toNat (by omega) (v.trans h)).trans (r2 id.toNat (by omega) h).symm
theorem getExtra_det {V : Type} (co : Option (Extra V)) (index : Int) (out : Option V) : F.getExtra co index out = getExtra_ co index out := by
  cases co with
  | none => exact (q.getExtra index out).1.trans (law.getExtra index out).1.symm
  | some x =>
    obtain ⟨p1, p2⟩ := (q.getExtra index out).2 x; obtain ⟨r1, r2⟩ := (law.getExtra index out).2 x
    by_cases h : index < 0
    · exact (p1 h).trans (r1 h).symm
    · exact (p2 index.toNat (by omega)).trans (r2 index.toNat (by omega)).symm
theorem grow_det {V : Type} (mem : Nat → Bool) (old : Extra V) (n i : Nat) (extra : Option V) (h : size old ≤ n) (k : i < n) (b : n < 2 ^ 60) : F.grow mem old (size old) n i extra = grow_ mem old (size old) n i extra := by
  obtain ⟨p1, p2⟩ := q.grow mem old n i extra h k; obtain ⟨r1, r2⟩ := law.grow mem old n i extra h k
  have e : F.extraSize n = fns.extraSize n := (q.extraSize n b).trans (law.extraSize n b).symm
  rw [e] at p1 p2
  cases m : mem (fns.extraSize n) with
  | false => exact (p1 m).trans (r1 m).symm
  | true => exact Prod.ext ((p2 m).1.trans (r2 m).1.symm) (grown_one (p2 m).2 (r2 m).2)
theorem setExtra_det {F' V X : Type} (U : Users F' V X) (isCode : Bool) (index : Int) (extra : Option V) (s : Extra V × X) (c : U.count < 2 ^ 60) (z : size s.1 ≤ U.count) : F.setExtra U isCode index extra s = setExtra_ U isCode index extra s := by
  obtain ⟨p1, p2⟩ := q.setExtra U isCode index extra s; obtain ⟨r1, r2⟩ := law.setExtra U isCode index extra s
  by_cases h : isCode = false ∨ index < 0 ∨ (U.count : Int) ≤ index
  · exact (p1 h).trans (r1 h).symm
  · have a : isCode = true := by cases isCode <;> simp_all
    have p := p2 index.toNat a (by omega) (by omega); have r := r2 index.toNat a (by omega) (by omega)
    by_cases l : size s.1 ≤ index.toNat
    · rw [p.1 l, grow_det q _ _ _ _ _ z (by omega) c]; exact (r.1 l).symm
    · obtain ⟨x, hx, ex⟩ := p.2 (by omega); obtain ⟨y, hy, ey⟩ := r.2 (by omega)
      rw [grown_one hx hy] at ex
      exact ex.trans ey.symm
theorem sizeof_det {V : Type} (b n : Nat) (x : Extra V) (hb : b + 2 * n < 2 ^ 62) (hx : size x < 2 ^ 60) : F.sizeof b n x = sizeof_ b n x := by
  obtain ⟨r, a, c, d, e⟩ := q.sizeof b n x hb hx; obtain ⟨r', a', c', d', e'⟩ := law.sizeof b n x hb hx
  have : r = r' := by omega
  rw [this] at e
  exact e.trans e'.symm
end
end PyLean.CoreLibs.Cwx

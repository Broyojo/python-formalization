import PyLean.TextLibs.ReSreProps

/-!
Properties of the loops of `Modules/_sre/sre.c` (`findall`, `split`, `pattern_subx`) and of
`expand_template`, CPython 3.15.2, over every engine oracle.
-/

namespace PyLean.TextLibs.Re.Sre

open PyLean PyLean.TextLibs.Re

theorem mapM_length {α β : Type} (f : α → Py β) : ∀ (l : List α) (r : List β), l.mapM f = .ok r → r.length = l.length
  | [], r, h => by cases h; rfl
  | x :: xs, r, h => by
    rw [List.mapM_cons] at h
    simp only [bind, Except.bind] at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i v hv
        simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        simp [mapM_length f xs v hv]

/-! ### `findall` -/

/-- What `findall` puts in its list for a pattern with `groups` groups: one object for 0 or 1 group,
else a tuple of one item per group. -/
def ShapeOK (groups : Nat) : FItem → Prop
  | .one _ => groups ≤ 1
  | .tuple vs => 2 ≤ groups ∧ vs.length = groups

theorem findItem_shape {p : PatO} {s : State} {st : SSt} {x : FItem} (h : findItem p s st = .ok x) :
    ShapeOK p.groups x := by
  unfold findItem at h
  split at h
  · rename_i h0
    simp only [Functor.map, Except.map] at h
    split at h
    · cases h
    · cases h; simp [ShapeOK]; omega
  · split at h
    · rename_i h1
      simp only [bind, Except.bind, pure, Except.pure] at h
      split at h
      · cases h
      · cases h; simp [ShapeOK]; omega
    · rename_i h0 h1
      simp only [bind, Except.bind, pure, Except.pure] at h
      split at h
      · cases h
      · rename_i vs hvs
        cases h
        have := mapM_length _ _ _ hvs
        simp only [ShapeOK, List.length_map, this]
        exact ⟨by omega, by simp⟩

theorem findallLoop_shape (eng : Eng) (p : PatO) (s : State) :
    ∀ fuel k st l, findallLoop eng p s fuel k st = .ok l → ∀ x ∈ l, ShapeOK p.groups x
  | 0, _, _, _, h => by simp [findallLoop] at h
  | fuel + 1, k, st, l, h => by
    unfold findallLoop at h
    split at h
    · cases h; simp
    · split at h
      · cases h
      · split at h
        · split at h <;> cases h; simp
        · simp only [bind, Except.bind] at h
          split at h
          · cases h
          · rename_i item hi
            split at h
            · cases h
            · rename_i rest hr
              simp only [pure, Except.pure, Except.ok.injEq] at h
              subst h
              intro x hx
              rcases List.mem_cons.mp hx with rfl | hx
              · exact findItem_shape hi
              · exact findallLoop_shape eng p s fuel _ _ _ hr x hx

/-- `Pattern.findall` (`_sre_SRE_Pattern_findall_impl`, `Modules/_sre/sre.c:916-1000`): the
arguments in the order `pos`, `endpos`, subject; when the clamped `pos` is past the clamped
`endpos` the list is empty and the engine is never called; otherwise the engine searches from
`pos` with the state reset, an exception or a negative status propagates (status through
`pattern_error`), status 0 gives `[]`, and a wrong span from `state_getslice` is `SystemError`;
every item of a returned list is one object for a pattern with 0 or 1 group and a tuple of
`groups` items otherwise. -/
def FindallSpec : Prop := ∀ (eng : Eng) (p : PatO) (o : SObj) (pos endpos : IArg),
  (∀ e, ssizeArg pos = .error e → findall eng p o pos endpos = .error e) ∧
  (∀ a e, ssizeArg pos = .ok a → ssizeArg endpos = .error e → findall eng p o pos endpos = .error e) ∧
  (∀ a b e, ssizeArg pos = .ok a → ssizeArg endpos = .ok b → stateInit p o a b = .error e →
    findall eng p o pos endpos = .error e) ∧
  (∀ a b s, ssizeArg pos = .ok a → ssizeArg endpos = .ok b → stateInit p o a b = .ok s →
    (s.endpos < s.pos → findall eng p o pos endpos = .ok []) ∧
    (s.pos ≤ s.endpos →
      let st0 := stateReset s.st
      (∀ e st, eng 0 true (s.env p) st0 = .exc e st → findall eng p o pos endpos = .error e) ∧
      (∀ st, eng 0 true (s.env p) st0 = .done 0 st → findall eng p o pos endpos = .ok []) ∧
      (∀ status st, status < 0 → eng 0 true (s.env p) st0 = .done status st →
        findall eng p o pos endpos = .error (patternError status)) ∧
      (∀ status st e, 0 < status → eng 0 true (s.env p) st0 = .done status st → findItem p s st = .error e →
        findall eng p o pos endpos = .error e)) ∧
    ∀ l, findall eng p o pos endpos = .ok l → ∀ x ∈ l, ShapeOK p.groups x)

theorem loopFuel_pos (s : State) : ∃ f, loopFuel s = f + 1 := ⟨2 * s.g.length + 3, by simp [loopFuel]⟩

theorem findall_proven : FindallSpec := by
  intro eng p o pos endpos
  refine ⟨fun e h => ?_, fun a e h1 h2 => ?_, fun a b e h1 h2 h3 => ?_, fun a b s h1 h2 h3 => ?_⟩
  · simp [findall, h, bind, Except.bind]
  · simp [findall, h1, h2, bind, Except.bind]
  · simp [findall, h1, h2, h3, bind, Except.bind]
  · have hs := stateInit_ok h3
    have hf : findall eng p o pos endpos = findallLoop eng p s (loopFuel s) 0 s.st := by
      simp [findall, h1, h2, h3, bind, Except.bind]
    obtain ⟨f, hfuel⟩ := loopFuel_pos s
    have hptr : { s.st with ptr := s.st.start } = s.st := by
      rw [hs.1, ← hs.2.1]
    refine ⟨fun hlt => ?_, fun hle => ⟨fun e st he => ?_, fun st he => ?_, fun status st hneg he => ?_,
      fun status st e hpos he hi => ?_⟩, fun l hl => ?_⟩
    · rw [hf, hfuel]; unfold findallLoop; rw [if_pos (by rw [hs.1]; exact hlt)]
    · rw [hf, hfuel]; unfold findallLoop; rw [if_neg (by rw [hs.1]; omega), hptr, he]
    · rw [hf, hfuel]; unfold findallLoop; rw [if_neg (by rw [hs.1]; omega), hptr, he]; rfl
    · rw [hf, hfuel]; unfold findallLoop; rw [if_neg (by rw [hs.1]; omega), hptr, he]
      simp only
      rw [if_pos (by omega), if_neg (by omega)]
    · rw [hf, hfuel]; unfold findallLoop; rw [if_neg (by rw [hs.1]; omega), hptr, he]
      simp only
      rw [if_neg (by omega)]
      simp [hi, bind, Except.bind]
    · rw [hf] at hl
      exact findallLoop_shape eng p s _ _ _ _ hl

/-! ### `split` -/

theorem splitLoop_bound (eng : Eng) (p : PatO) (s : State) (maxsplit : Int) (hm : 0 < maxsplit) :
    ∀ fuel k (n : Int) last st items l, 0 ≤ n → splitLoop eng p s maxsplit fuel k n last st = .ok (items, l) →
      (items.length : Int) ≤ (maxsplit - n) * (p.groups + 1) ∨ (maxsplit ≤ n ∧ items = [])
  | 0, _, _, _, _, _, _, _, h => by simp [splitLoop] at h
  | fuel + 1, k, n, last, st, items, l, hn, h => by
    unfold splitLoop at h
    split at h
    · rename_i hc
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      right; exact ⟨by omega, h.1.symm⟩
    · rename_i hc
      have hlt : n < maxsplit := by omega
      split at h
      · cases h
      · split at h
        · split at h
          · simp only [Except.ok.injEq, Prod.mk.injEq] at h
            left; rw [← h.1]
            have : (0 : Int) ≤ (maxsplit - n) * (p.groups + 1) := Int.mul_nonneg (by omega) (by omega)
            simpa using this
          · cases h
        · simp only [bind, Except.bind] at h
          split at h
          · cases h
          · split at h
            · cases h
            · rename_i gs hgs
              split at h
              · cases h
              · rename_i r hr
                obtain ⟨rest, l'⟩ := r
                simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
                have hlen := mapM_length _ _ _ hgs
                have ih := splitLoop_bound eng p s maxsplit hm fuel _ _ _ _ rest l' (by omega) hr
                left
                rw [← h.1]
                simp only [List.length_cons, List.length_append, hlen, List.length_range]
                rcases ih with ih | ⟨ih1, ih2⟩
                · push_cast
                  have : (maxsplit - n) * (p.groups + 1) = (maxsplit - (n + 1)) * (p.groups + 1) + (p.groups + 1) := by
                    rw [show maxsplit - n = (maxsplit - (n + 1)) + 1 by omega, Int.add_mul, Int.one_mul]
                  omega
                · subst ih2
                  have : (1 : Int) * (p.groups + 1) ≤ (maxsplit - n) * (p.groups + 1) :=
                    Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
                  simp at this ⊢; omega

/-- `Pattern.split` (`_sre_SRE_Pattern_split_impl`, `Modules/_sre/sre.c:1075-1166`): `maxsplit` is
converted before the subject is read; a negative `maxsplit` splits nothing (the loop runs while
`!maxsplit || n < maxsplit`) and, like a first search that finds nothing, gives the one-item list
of the whole subject, which is the subject itself when it is an exact `str` or `bytes`; an
exception or negative status of the engine propagates; with `maxsplit > 0` the list has at most
`maxsplit * (groups + 1) + 1` items. -/
def SplitSpec : Prop := ∀ (eng : Eng) (p : PatO) (o : SObj) (maxsplit : IArg),
  (∀ e, ssizeArg maxsplit = .error e → split eng p o maxsplit = .error e) ∧
  (∀ m e, ssizeArg maxsplit = .ok m → stateInit p o 0 PY_SSIZE_T_MAX = .error e → split eng p o maxsplit = .error e) ∧
  (∀ m s, ssizeArg maxsplit = .ok m → stateInit p o 0 PY_SSIZE_T_MAX = .ok s →
    (m < 0 → split eng p o maxsplit = (fun v => [some v]) <$> getslice s.g.isbytes s.g.data o 0 s.endpos) ∧
    (0 ≤ m → (∀ st, eng 0 true (s.env p) (stateReset s.st) = .done 0 st →
      split eng p o maxsplit = (fun v => [some v]) <$> getslice s.g.isbytes s.g.data o 0 s.endpos)) ∧
    (0 ≤ m → ∀ e st, eng 0 true (s.env p) (stateReset s.st) = .exc e st → split eng p o maxsplit = .error e) ∧
    (0 ≤ m → ∀ status st, status < 0 → eng 0 true (s.env p) (stateReset s.st) = .done status st →
      split eng p o maxsplit = .error (patternError status)) ∧
    (0 < m → ∀ l, split eng p o maxsplit = .ok l → (l.length : Int) ≤ m * (p.groups + 1) + 1)) ∧
  (∀ s, (o.isExactStr = true ∨ o.isExactBytes = true) → o.chars.length ≤ 2 ^ 63 - 1 →
    (∃ m, ssizeArg maxsplit = .ok m ∧ m < 0) → stateInit p o 0 PY_SSIZE_T_MAX = .ok s →
    split eng p o maxsplit = .ok [some ⟨o, .subject⟩])

theorem stateInit_full {p : PatO} {o : SObj} {s : State} (h : stateInit p o 0 PY_SSIZE_T_MAX = .ok s) :
    s.pos = 0 ∧ s.st.start = 0 ∧ s.st.ptr = 0 ∧ (s.g.length ≤ 2 ^ 63 - 1 → s.endpos = s.g.length) := by
  have hs := stateInit_ok h
  have h0 : s.pos = 0 := by rw [hs.2.2.2.2.2.1]; unfold clamp; split <;> (try split) <;> omega
  refine ⟨h0, by rw [hs.1, h0], by rw [hs.2.1, h0], fun hl => ?_⟩
  rw [hs.2.2.2.2.2.2]
  by_cases hlt : (s.g.length : Int) < PY_SSIZE_T_MAX
  · exact clamp_big _ _ hlt
  · have h2 : PY_SSIZE_T_MAX = 2 ^ 63 - 1 := rfl
    have h1 := clamp_mid PY_SSIZE_T_MAX s.g.length (by omega) (by omega)
    omega


/-- The subject read whole: an exact `str` or `bytes` of at most `sys.maxsize` items is the object
itself. -/
theorem getslice_whole {p : PatO} {o : SObj} {s : State} (h : stateInit p o 0 PY_SSIZE_T_MAX = .ok s)
    (he : o.isExactStr = true ∨ o.isExactBytes = true) (hl : o.chars.length ≤ 2 ^ 63 - 1) :
    getslice s.g.isbytes s.g.data o 0 s.endpos = .ok ⟨o, .subject⟩ := by
  have hs := stateInit_ok h
  have hg := hs.2.2.2.1
  have hf := stateInit_full h
  cases o with
  | str cs e c =>
    simp only [getstring] at hg
    have hgd := (Except.ok.inj hg).symm
    simp [SObj.isExactStr, SObj.isExactBytes] at he
    subst he
    have hend : s.endpos = s.g.length := hf.2.2.2 (by rw [hgd]; simpa [SObj.chars] using hl)
    rw [hend, hgd]
    simp [getslice, SObj.isExactStr]
  | buf bs bk n c =>
    simp only [SObj.isExactStr, SObj.isExactBytes, false_or] at he
    cases bk <;> simp at he
    simp only [getstring] at hg
    cases n with
    | true => simp at hg
    | false =>
      simp only [Bool.false_eq_true, if_false] at hg
      have hgd := (Except.ok.inj hg).symm
      have hend : s.endpos = s.g.length := hf.2.2.2 (by rw [hgd]; simpa [SObj.chars] using hl)
      rw [hend, hgd]
      simp [getslice, SObj.isExactBytes]
  | badbuf => simp [getstring] at hg
  | other => simp [getstring] at hg

theorem split_base (eng : Eng) (p : PatO) (o : SObj) (maxsplit : IArg) (m : Int) (s : State)
    (h1 : ssizeArg maxsplit = .ok m) (h2 : stateInit p o 0 PY_SSIZE_T_MAX = .ok s) :
    ∃ f, split eng p o maxsplit = (do
        let r ← splitLoop eng p s m (f + 1) 0 0 0 s.st
        let tail ← getslice s.g.isbytes s.g.data o r.2 s.endpos
        pure (r.1 ++ [some tail])) := by
  have hs := stateInit_ok h2
  have hf := stateInit_full h2
  obtain ⟨f, hfuel⟩ := loopFuel_pos s
  refine ⟨f, ?_⟩
  simp only [split, h1, h2, bind, Except.bind, hfuel, hf.2.1, hs.2.2.2.2.1]

theorem split_neg (eng : Eng) (p : PatO) (o : SObj) (maxsplit : IArg) (m : Int) (s : State)
    (h1 : ssizeArg maxsplit = .ok m) (h2 : stateInit p o 0 PY_SSIZE_T_MAX = .ok s) (hneg : m < 0) :
    split eng p o maxsplit = (fun v => [some v]) <$> getslice s.g.isbytes s.g.data o 0 s.endpos := by
  obtain ⟨f, base⟩ := split_base eng p o maxsplit m s h1 h2
  rw [base]
  have hc : ¬ (m = 0 ∨ (0 : Int) < m) := by omega
  simp only [splitLoop, hc, not_false_eq_true, ↓reduceIte, bind, Except.bind]
  cases getslice s.g.isbytes s.g.data o 0 s.endpos <;> rfl

theorem split_proven : SplitSpec := by
  intro eng p o maxsplit
  refine ⟨fun e h => ?_, fun m e h1 h2 => ?_, fun m s h1 h2 => ?_, fun s he hl ⟨m, h1, hm⟩ h2 => ?_⟩
  · simp [split, h, bind, Except.bind]
  · simp [split, h1, h2, bind, Except.bind]
  · have hf := stateInit_full h2
    obtain ⟨f, base⟩ := split_base eng p o maxsplit m s h1 h2
    have hst : { s.st with ptr := s.st.start } = s.st := by rw [hf.2.1]; rw [← hf.2.2.1]
    refine ⟨fun hneg => ?_, fun hnn st he => ?_, fun hnn e st he => ?_, fun hnn status st hneg he => ?_,
      fun hpos l hl => ?_⟩
    · exact split_neg eng p o maxsplit m s h1 h2 hneg
    · rw [base]
      have hc' : m = 0 ∨ (0 : Int) < m := by omega
      simp [splitLoop, hst, he, hc', bind, Except.bind]
      cases getslice s.g.isbytes s.g.data o 0 s.endpos <;> rfl
    · rw [base]
      have hc' : m = 0 ∨ (0 : Int) < m := by omega
      simp [splitLoop, hst, he, hc', bind, Except.bind]
    · rw [base]
      have hc' : m = 0 ∨ (0 : Int) < m := by omega
      have h1' : status ≤ 0 := by omega
      have h2' : ¬ status = 0 := by omega
      simp [splitLoop, hst, he, hc', h1', h2', bind, Except.bind]
    · rw [base] at hl
      simp only [bind, Except.bind] at hl
      split at hl
      · cases hl
      · rename_i r hr
        split at hl
        · cases hl
        · simp only [pure, Except.pure, Except.ok.injEq] at hl
          subst hl
          obtain ⟨items, last⟩ := r
          rcases splitLoop_bound eng p s m hpos (f + 1) 0 0 0 s.st items last (by omega) hr with hb | ⟨hb, _⟩
          · simp only [List.length_append, List.length_cons, List.length_nil]
            rw [Int.sub_zero] at hb
            push_cast
            omega
          · omega
  · rw [split_neg eng p o maxsplit m s h1 h2 hm, getslice_whole h2 he hl]
    rfl


/-! ### `sub`, `subn`, `pattern_subx` -/

theorem getslice_zero_ok (isb : Bool) (data : List Nat) (o : SObj) (b : Nat) :
    ∃ v, getslice isb data o 0 b = .ok v := by
  unfold getslice
  cases isb with
  | true =>
    simp only [if_true]
    split
    · exact ⟨_, rfl⟩
    · rw [if_neg (show ¬ ((b : Int) - 0 < 0) by omega)]; exact ⟨_, rfl⟩
  | false =>
    simp only [Bool.false_eq_true, if_false]
    split
    · exact ⟨_, rfl⟩
    · split
      · rename_i h; exfalso; rcases h with h | h <;> omega
      · split <;> exact ⟨_, rfl⟩

theorem bind_eq_ok {α β : Type} {x : Py α} {f : α → Py β} {v : β} (h : (x >>= f) = .ok v) :
    ∃ a, x = .ok a ∧ f a = .ok v := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem subLoop_bound (eng : Eng) (p : PatO) (s : State) (f : Filter) (count : Int) (hc : 0 < count) :
    ∀ fuel k c i (n : Int) st items i' n', n ≤ count →
      subLoop eng p s f count fuel k c i n st = .ok (items, i', n') → n ≤ n' ∧ n' ≤ count
  | 0, _, _, _, _, _, _, _, _, _, h => by simp [subLoop] at h
  | fuel + 1, k, c, i, n, st, items, i', n', hn, h => by
    unfold subLoop at h
    split at h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h
      omega
    · rename_i hcnd
      have hlt : n < count := by omega
      split at h
      · cases h
      · split at h
        · split at h
          · simp only [Except.ok.injEq, Prod.mk.injEq] at h; omega
          · cases h
        · obtain ⟨pre, -, h⟩ := bind_eq_ok h
          obtain ⟨⟨item, c'⟩, -, h⟩ := bind_eq_ok h
          obtain ⟨⟨rest, i2, n2⟩, hr, h⟩ := bind_eq_ok h
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          have := subLoop_bound eng p s f count hc fuel _ _ _ _ _ rest i2 n2 (by omega) hr
          omega

theorem subx_base (eng : Eng) (ct : SObj → Py CTOut) (p : PatO) (repl : Repl) (o : SObj) (count : IArg)
    (c : Int) (f : Filter) (s : State) (h1 : ssizeArg count = .ok c) (h2 : subFilter ct repl = .ok f)
    (h3 : stateInit p o 0 PY_SSIZE_T_MAX = .ok s) :
    ∃ fu, subx eng ct p repl o count = (do
      let r ← subLoop eng p s f c (fu + 1) 0 0 0 0 s.st
      let v ← subxFinish s r.1 r.2.1
      pure (v, r.2.2)) := by
  obtain ⟨fu, hfuel⟩ := loopFuel_pos s
  refine ⟨fu, ?_⟩
  simp only [subx, h1, h2, h3, bind, Except.bind, hfuel]

/-- When nothing is replaced, the result is the subject itself for an exact `str` or `bytes`. -/
theorem subxFinish_nothing {p : PatO} {o : SObj} {s : State} (h3 : stateInit p o 0 PY_SSIZE_T_MAX = .ok s)
    (he : o.isExactStr = true ∨ o.isExactBytes = true) (hl : o.chars.length ≤ 2 ^ 63 - 1) :
    subxFinish s [] 0 = .ok ⟨o, .subject⟩ := by
  have hw := getslice_whole h3 he hl
  have hs := stateInit_ok h3
  unfold subxFinish
  rw [hs.2.2.2.2.1]
  by_cases h0 : s.endpos = 0
  · have hw0 : getslice s.g.isbytes s.g.data o 0 0 = .ok ⟨o, .subject⟩ := by
      have := hw; rw [h0] at this; exact this
    have hlt : ¬ ((0 : Nat) : Int) < (s.endpos : Int) := by omega
    simp only [hlt, ↓reduceIte, bind, Except.bind, pure, Except.pure, List.append_nil, List.isEmpty_nil, hw0]
  · have hpos : ((0 : Nat) : Int) < s.endpos := by omega
    obtain ⟨j, hj⟩ := getslice_zero_ok s.g.isbytes s.g.data o 0
    have hw' : getslice s.g.isbytes s.g.data o ((0 : Nat) : Int) s.endpos = .ok ⟨o, .subject⟩ := hw
    have hj' : getslice s.g.isbytes s.g.data o 0 ((0 : Nat) : Int) = .ok j := hj
    simp only [hpos, ↓reduceIte, hw', hj, hj', bind, Except.bind, Functor.map, Except.map, List.nil_append,
      List.isEmpty_cons, Bool.false_eq_true]
    have hgs := hs.2.2.2.1
    cases o with
    | str cs e cl =>
      simp only [getstring] at hgs
      have hgd := (Except.ok.inj hgs).symm
      simp [SObj.isExactStr, SObj.isExactBytes] at he
      subst he
      obtain ⟨z, hz⟩ := getslice_zero_ok false cs (SObj.str cs true cl) 0
      have hz' : getslice false cs (SObj.str cs true cl) 0 0 = .ok z := hz
      simp [hgd, hz', unicodeJoin, SObj.isExactStr]
    | buf bs bk n cl =>
      simp [SObj.isExactStr, SObj.isExactBytes] at he
      cases bk <;> simp at he
      simp only [getstring] at hgs
      cases n with
      | true => simp at hgs
      | false =>
        simp only [Bool.false_eq_true, if_false] at hgs
        have hgd := (Except.ok.inj hgs).symm
        obtain ⟨z, hz⟩ := getslice_zero_ok true bs (SObj.buf bs BKind.bytes false cl) 0
        have hz' : getslice true bs (SObj.buf bs BKind.bytes false cl) 0 0 = .ok z := hz
        simp [hgd, hz', bytesJoin, SObj.isExactBytes]
    | badbuf => simp [getstring] at hgs
    | other => simp [getstring] at hgs

/-- `Pattern.sub`/`subn` (`Modules/_sre/sre.c:1436-1443`, `:1459-1467`) through `pattern_subx`
(`:1228-1420`): `count` is converted first, then `repl` becomes a filter (a callable as is; a
`str` or buffer without a backslash is used as is, without compiling; anything else goes through
`re._compile_template`, whose template without group references is its literal), then the subject
is read; an engine exception propagates, as does an exception of a callable `repl`; `subn` replaces
at most `count` times when `count > 0`; and when nothing is replaced (a negative `count`, or no
match) both return an exact `str` or `bytes` subject itself, `subn` with 0. -/
def SubSpec : Prop := ∀ (eng : Eng) (ct : SObj → Py CTOut) (p : PatO) (repl : Repl) (o : SObj) (count : IArg),
  (∀ e, ssizeArg count = .error e → subn eng ct p repl o count = .error e ∧ sub eng ct p repl o count = .error e) ∧
  (∀ c e, ssizeArg count = .ok c → subFilter ct repl = .error e →
    subn eng ct p repl o count = .error e ∧ sub eng ct p repl o count = .error e) ∧
  (∀ c f e, ssizeArg count = .ok c → subFilter ct repl = .ok f → stateInit p o 0 PY_SSIZE_T_MAX = .error e →
    subn eng ct p repl o count = .error e ∧ sub eng ct p repl o count = .error e) ∧
  (∀ c f s, ssizeArg count = .ok c → subFilter ct repl = .ok f → stateInit p o 0 PY_SSIZE_T_MAX = .ok s →
    (0 ≤ c → ∀ e st, eng 0 true (s.env p) (stateReset s.st) = .exc e st →
      subn eng ct p repl o count = .error e ∧ sub eng ct p repl o count = .error e) ∧
    (0 ≤ c → ∀ g status st m e, f = .callable g → 0 < status →
      eng 0 true (s.env p) (stateReset s.st) = .done status st → newMatch p s 1 st = .ok (some m) →
      g 0 m = .error e → subn eng ct p repl o count = .error e ∧ sub eng ct p repl o count = .error e) ∧
    (0 < c → ∀ v n, subn eng ct p repl o count = .ok (v, n) → 0 ≤ n ∧ n ≤ c) ∧
    ((o.isExactStr = true ∨ o.isExactBytes = true) → o.chars.length ≤ 2 ^ 63 - 1 →
      (c < 0 ∨ ∃ st, 0 ≤ c ∧ eng 0 true (s.env p) (stateReset s.st) = .done 0 st) →
      subn eng ct p repl o count = .ok (⟨o, .subject⟩, 0) ∧ sub eng ct p repl o count = .ok ⟨o, .subject⟩)) ∧
  (∀ g, subFilter ct (.callable g) = .ok (.callable g)) ∧
  (∀ r gs, getstring r = .ok gs → 92 ∉ gs.data → subFilter ct (.obj r) = .ok (.literal ⟨r, .repl⟩)) ∧
  (∀ r, (∀ gs, getstring r = .ok gs → 92 ∈ gs.data) →
    (∀ e, compileTemplate ct r = .error e → subFilter ct (.obj r) = .error e) ∧
    (∀ t, compileTemplate ct r = .ok t → t.items = [] → subFilter ct (.obj r) = .ok (.literal (t.literal.val 0))) ∧
    (∀ t, compileTemplate ct r = .ok t → t.items ≠ [] → subFilter ct (.obj r) = .ok (.template t)))

theorem sub_proven : SubSpec := by
  intro eng ct p repl o count
  have hsub : ∀ x, subn eng ct p repl o count = x → sub eng ct p repl o count = Prod.fst <$> x := by
    intro x hx; simp only [sub, ← hx]; rfl
  refine ⟨fun e h => ?_, fun c e h1 h2 => ?_, fun c f e h1 h2 h3 => ?_, fun c f s h1 h2 h3 => ?_,
    fun g => rfl, fun r gs hg hn => ?_, fun r hr => ?_⟩
  · have : subn eng ct p repl o count = .error e := by simp [subn, subx, h, bind, Except.bind]
    exact ⟨this, by rw [hsub _ this]; rfl⟩
  · have : subn eng ct p repl o count = .error e := by simp [subn, subx, h1, h2, bind, Except.bind]
    exact ⟨this, by rw [hsub _ this]; rfl⟩
  · have : subn eng ct p repl o count = .error e := by simp [subn, subx, h1, h2, h3, bind, Except.bind]
    exact ⟨this, by rw [hsub _ this]; rfl⟩
  · have hf := stateInit_full h3
    have hst : { s.st with ptr := s.st.start } = s.st := by rw [hf.2.1]; rw [← hf.2.2.1]
    obtain ⟨fu, base⟩ := subx_base eng ct p repl o count c f s h1 h2 h3
    refine ⟨fun hc e st he => ?_, fun hc g status st m e hfg hpos he hm hg => ?_, fun hc v n hv => ?_,
      fun hex hl hno => ?_⟩
    · have : subn eng ct p repl o count = .error e := by
        simp only [subn]; rw [base]
        have hc' : c = 0 ∨ (0 : Int) < c := by omega
        simp [subLoop, hst, he, hc', bind, Except.bind]
      exact ⟨this, by rw [hsub _ this]; rfl⟩
    · have : subn eng ct p repl o count = .error e := by
        simp only [subn]; rw [base]
        have hc' : c = 0 ∨ (0 : Int) < c := by omega
        have hs1 : ¬ status ≤ 0 := by omega
        subst hfg
        obtain ⟨pre, hpre⟩ := getslice_zero_ok s.g.isbytes s.g.data s.string st.start
        have hp : ∃ pre, subPre s 0 st.start = .ok pre := by
          unfold subPre
          split
          · exact ⟨[pre], by simp [hpre, Functor.map, Except.map]⟩
          · exact ⟨[], rfl⟩
        obtain ⟨pr, hpr⟩ := hp
        have hit : subItem p s (.callable g) 0 st = .error e := by
          simp [subItem, hm, hg, bind, Except.bind]
        simp [subLoop, hst, he, hc', hs1, hpr, hit, bind, Except.bind]
      exact ⟨this, by rw [hsub _ this]; rfl⟩
    · simp only [subn] at hv
      rw [base] at hv
      obtain ⟨⟨items, i', n'⟩, hr, hv⟩ := bind_eq_ok hv
      obtain ⟨w, -, hv⟩ := bind_eq_ok hv
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hv
      have hb := subLoop_bound eng p s f c hc (fu + 1) 0 0 0 0 s.st items i' n' (by omega) hr
      rw [← hv.2]; exact hb
    · have hloop : ∀ fu, subLoop eng p s f c (fu + 1) 0 0 0 0 s.st = .ok ([], 0, 0) := by
        intro fu
        rcases hno with hneg | ⟨st, hc, he⟩
        · have hc' : ¬ (c = 0 ∨ (0 : Int) < c) := by omega
          simp [subLoop, hc']
        · have hc' : c = 0 ∨ (0 : Int) < c := by omega
          simp [subLoop, hst, he, hc']
      have : subn eng ct p repl o count = .ok (⟨o, .subject⟩, 0) := by
        simp only [subn]; rw [base, hloop fu]
        simp only [bind, Except.bind, subxFinish_nothing h3 hex hl]
        rfl
      exact ⟨this, by rw [hsub _ this]; rfl⟩
  · simp [subFilter, hg, hn]
  · have hlit : subFilter ct (.obj r) = (do
        let t ← compileTemplate ct r
        if t.items.isEmpty then pure (.literal (t.literal.val 0)) else pure (.template t)) := by
      unfold subFilter
      cases hg : getstring r with
      | error _ => simp [hg]
      | ok gs => simp [hg, hr gs hg]
    refine ⟨fun e he => ?_, fun t ht hi => ?_, fun t ht hi => ?_⟩
    · rw [hlit]; simp [he, bind, Except.bind]
    · rw [hlit]; simp [ht, hi, bind, Except.bind, pure, Except.pure]
    · have : t.items.isEmpty = false := by cases h : t.items <;> simp_all
      rw [hlit]; simp [ht, this, bind, Except.bind, pure, Except.pure]


/-! ### `expand_template`, `Match.expand` -/

/-- The text a group contributes: its slice, or nothing for an unset group. -/
def groupChars (m : MObj) (idx : Nat) : List Nat :=
  match getsliceByIndex m idx with
  | .ok (some v) => v.o.chars
  | _ => []

def litChars : Option TArg → List Nat
  | some (.obj o) => o.chars
  | _ => []

/-- What `pattern_new_match` guarantees of the spans: unset, or `0 <= start <= end`. -/
def MarksOK (m : MObj) : Prop := ∀ x ∈ m.mark, x.1 < 0 ∨ (0 ≤ x.1 ∧ x.1 ≤ x.2)

theorem getslice_str_ok (data : List Nat) (o : SObj) (i j : Int) (hi : 0 ≤ i) (hj : 0 ≤ j)
    (ho : o.isStr = true) : ∃ v, getslice false data o i j = .ok v ∧ v.o.isStr = true := by
  unfold getslice
  simp only [Bool.false_eq_true, ↓reduceIte]
  split
  · exact ⟨_, rfl, by split <;> first | exact ho | simp [SObj.isStr, mkStr]⟩
  · split
    · rename_i h2; exfalso; rcases h2 with h2 | h2 <;> omega
    · split
      · exact ⟨_, rfl, by simp [SObj.isStr, mkStr]⟩
      · exact ⟨_, rfl, by simp [SObj.isStr, mkStr]⟩

theorem getsliceByIndex_str (m : MObj) (cs : List Nat) (e : Bool) (c : String) (hs : m.string = .str cs e c)
    (hm : MarksOK m) (idx : Nat) :
    ∃ r, getsliceByIndex m idx = .ok r ∧ ∀ v, r = some v → v.o.isStr = true := by
  unfold getsliceByIndex
  have hx : m.mark.getD idx (-1, -1) = (-1, -1) ∨ m.mark.getD idx (-1, -1) ∈ m.mark := by
    rw [List.getD_eq_getElem?_getD]
    cases h : m.mark[idx]? with
    | none => left; rfl
    | some x => right; simp only [Option.getD_some]; exact List.mem_of_getElem? h
  generalize hxy : m.mark.getD idx (-1, -1) = xy at hx
  obtain ⟨a, b⟩ := xy
  have hab : a < 0 ∨ (0 ≤ a ∧ a ≤ b) := by
    rcases hx with h | h
    · simp at h; omega
    · exact hm _ h
  simp only
  split
  · exact ⟨none, rfl, fun v h => by cases h⟩
  · rename_i ha
    rw [hs]
    simp only [getstring, bind, Except.bind, Functor.map, Except.map]
    obtain ⟨v, hv, hvs⟩ := getslice_str_ok cs (.str cs e c) (min a cs.length) (min b cs.length)
      (by omega) (by omega) rfl
    rw [hv]
    exact ⟨some v, rfl, fun w h => by cases h; exact hvs⟩

theorem unicodeJoin_go_str : ∀ (l : List Val) (i : Nat) (acc : List Nat), (∀ v ∈ l, v.o.isStr = true) →
    unicodeJoin.go l i acc = .ok ⟨mkStr (acc ++ (l.map (·.o.chars)).flatten), .fresh⟩
  | [], _, acc, _ => by simp [unicodeJoin.go]
  | x :: r, i, acc, h => by
    have hx := h x List.mem_cons_self
    obtain ⟨o, id⟩ := x
    cases o with
    | str cs e c =>
      simp only [unicodeJoin.go]
      rw [unicodeJoin_go_str r (i + 1) (acc ++ cs) (fun v hv => h v (List.mem_cons_of_mem _ hv))]
      simp [SObj.chars]
    | _ => simp [SObj.isStr] at hx

theorem unicodeJoin_str (l : List Val) (h : ∀ v ∈ l, v.o.isStr = true) :
    ∃ r, unicodeJoin l = .ok r ∧ r.o.chars = (l.map (·.o.chars)).flatten := by
  unfold unicodeJoin
  split
  · exact ⟨_, rfl, by simp [mkStr, SObj.chars]⟩
  · rename_i x
    split
    · exact ⟨x, rfl, by simp⟩
    · exact ⟨_, unicodeJoin_go_str _ 0 [] h, by simp [mkStr, SObj.chars]⟩
  · exact ⟨_, unicodeJoin_go_str _ 0 [] h, by simp [mkStr, SObj.chars]⟩

theorem expandItems_str (m : MObj) (cs : List Nat) (e : Bool) (c : String) (hs : m.string = .str cs e c)
    (hm : MarksOK m) :
    ∀ (items : List (Int × Option TArg)) (i : Nat), (∀ x ∈ items, 0 ≤ x.1 ∧ x.1 < m.mark.length) →
      (∀ x ∈ items, ∀ l, x.2 = some l → ∃ a b d, l = .obj (.str a b d)) →
      ∃ out, expandItems m items i = .ok out ∧ (∀ v ∈ out, v.o.isStr = true) ∧
        (out.map (·.o.chars)).flatten = (items.map fun x => groupChars m x.1.toNat ++ litChars x.2).flatten
  | [], _, _, _ => ⟨[], rfl, by simp, rfl⟩
  | (index, lit) :: rest, i, h1, h2 => by
    have hi := h1 _ List.mem_cons_self
    obtain ⟨r, hr, hrs⟩ := getsliceByIndex_str m cs e c hs hm index.toNat
    obtain ⟨out, ho, hos, hoc⟩ := expandItems_str m cs e c hs hm rest (i + 1)
      (fun x hx => h1 x (List.mem_cons_of_mem _ hx)) (fun x hx => h2 x (List.mem_cons_of_mem _ hx))
    have hl := h2 _ List.mem_cons_self
    refine ⟨r.toList ++ (match lit with
      | some l => [l.val (i + 1)]
      | none => []) ++ out, ?_, ?_, ?_⟩
    · simp only [expandItems, bind, Except.bind]
      have : ¬ index ≥ (m.mark.length : Int) := by simp at hi; omega
      simp only [this, ↓reduceIte, hr, ho, pure, Except.pure]
      cases lit <;> rfl
    · intro v hv
      simp only [List.mem_append] at hv
      rcases hv with (hv | hv) | hv
      · cases r with
        | none => simp at hv
        | some w => simp at hv; rw [hv]; exact hrs w rfl
      · cases lit with
        | none => simp at hv
        | some l =>
          obtain ⟨a, b, d, rfl⟩ := hl l rfl
          simp at hv; subst hv; simp [TArg.val, SObj.isStr]
      · exact hos v hv
    · simp only [List.map_append, List.flatten_append, hoc, List.map_cons, List.flatten_cons]
      have hg : groupChars m index.toNat = (r.toList.map (·.o.chars)).flatten := by
        simp only [groupChars, hr]
        cases r <;> simp
      rw [hg]
      cases lit with
      | none => simp [litChars]
      | some l =>
        obtain ⟨a, b, d, rfl⟩ := hl l rfl
        simp [litChars, TArg.val, SObj.chars]

/-- `expand_template` (`Modules/_sre/sre.c:3022-3085`) and `Match.expand`
(`_sre_SRE_Match_expand_impl`, `:2390-2401`): a template without group references gives its
literal object itself; a group index at or past the number of groups is `IndexError('no such
group')`; on a `str` match with a `str` template, the result is the literal followed, for each
reference, by the group's text (nothing for a group that did not take part) and the next literal.
`Match.expand` compiles the template first (`compile_template`), whose error comes first. -/
def ExpandSpec : Prop :=
  (∀ (t : TplO) (m : MObj), t.items = [] → expandTemplate t m = .ok (t.literal.val 0)) ∧
  (∀ (t : TplO) (m : MObj) cs e c, m.string = .str cs e c → MarksOK m →
    (∀ x ∈ t.items, 0 ≤ x.1) → (∃ x ∈ t.items, (m.mark.length : Int) ≤ x.1) →
    expandTemplate t m = .error (.indexError "no such group")) ∧
  (∀ (t : TplO) (m : MObj) cs e c lc le lcl, m.string = .str cs e c → MarksOK m →
    (∀ x ∈ t.items, 0 ≤ x.1 ∧ x.1 < m.mark.length) → t.literal = .obj (.str lc le lcl) →
    (∀ x ∈ t.items, ∀ l, x.2 = some l → ∃ a b d, l = .obj (.str a b d)) →
    ∃ v, expandTemplate t m = .ok v ∧
      v.o.chars = lc ++ (t.items.map fun x => groupChars m x.1.toNat ++ litChars x.2).flatten) ∧
  (∀ ct (m : MObj) (o : SObj), (∀ e, compileTemplate ct o = .error e → matchExpand ct m o = .error e) ∧
    (∀ t, compileTemplate ct o = .ok t → matchExpand ct m o = expandTemplate t m))

theorem expandItems_idx (m : MObj) (cs : List Nat) (e : Bool) (c : String) (hs : m.string = .str cs e c)
    (hm : MarksOK m) :
    ∀ (items : List (Int × Option TArg)) (i : Nat), (∀ x ∈ items, 0 ≤ x.1) →
      (∃ x ∈ items, (m.mark.length : Int) ≤ x.1) → expandItems m items i = .error (.indexError "no such group")
  | [], _, _, ⟨_, h, _⟩ => by simp at h
  | (index, lit) :: rest, i, h1, ⟨x, hx, hge⟩ => by
    simp only [expandItems, bind, Except.bind]
    by_cases hb : index ≥ (m.mark.length : Int)
    · simp [hb, throw, throwThe, MonadExceptOf.throw]
    · simp only [hb, ↓reduceIte]
      obtain ⟨r, hr, -⟩ := getsliceByIndex_str m cs e c hs hm index.toNat
      have hx' : x ∈ rest := by
        rcases List.mem_cons.mp hx with rfl | hx
        · simp at hge; omega
        · exact hx
      rw [hr, expandItems_idx m cs e c hs hm rest (i + 1) (fun y hy => h1 y (List.mem_cons_of_mem _ hy))
        ⟨x, hx', hge⟩]

theorem expand_proven : ExpandSpec := by
  refine ⟨fun t m h => ?_, fun t m cs e c hs hm h1 h2 => ?_, fun t m cs e c lc le lcl hs hm h1 hl h2 => ?_,
    fun ct m o => ⟨fun e he => ?_, fun t ht => ?_⟩⟩
  · simp [expandTemplate, h, pure, Except.pure]
  · have hne : t.items.isEmpty = false := by
      obtain ⟨x, hx, _⟩ := h2; cases h : t.items <;> simp_all
    simp only [expandTemplate, hne, Bool.false_eq_true, ↓reduceIte, bind, Except.bind]
    rw [expandItems_idx m cs e c hs hm t.items 0 h1 h2]
  · by_cases hne : t.items = []
    · refine ⟨t.literal.val 0, by simp [expandTemplate, hne, pure, Except.pure], ?_⟩
      simp [hne, hl, TArg.val, SObj.chars]
    · have hne' : t.items.isEmpty = false := by cases h : t.items <;> simp_all
      obtain ⟨out, ho, hos, hoc⟩ := expandItems_str m cs e c hs hm t.items 0 h1 h2
      have hall : ∀ v ∈ t.literal.val 0 :: out, v.o.isStr = true := by
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · simp [hl, TArg.val, SObj.isStr]
        · exact hos v hv
      obtain ⟨r, hr, hrc⟩ := unicodeJoin_str _ hall
      refine ⟨r, ?_, ?_⟩
      · simp only [expandTemplate, hne', Bool.false_eq_true, ↓reduceIte, bind, Except.bind, ho]
        rw [hl] at hr ⊢
        exact hr
      · rw [hrc, List.map_cons, List.flatten_cons, hoc, hl]
        rfl
  · simp [matchExpand, he, bind, Except.bind]
  · simp [matchExpand, ht, bind, Except.bind]


/-! ### Entries that pair two statements -/

/-- `Scanner.prefixmatch`/`search` with the `state_reset` the engine call starts from. -/
def ScannerStepSpec : Prop := ScanStepSpec ∧ StateResetSpec
theorem scannerStep_proven : ScannerStepSpec := ⟨scanStep_proven, stateReset_proven⟩

/-- `_sre.compile`: the code words and the whole call. -/
def CompileSpec : Prop := CodeWordSpec ∧ SreCompileSpec
theorem compile_proven : CompileSpec := ⟨codeWord_proven, sreCompile_proven⟩

/-- `finditer`: creation and iteration. -/
def FinditerSpec : Prop := ScannerSpec ∧ FinditerNextSpec
theorem finditer_proven : FinditerSpec := ⟨scanner_proven, finditerNext_proven⟩

end PyLean.TextLibs.Re.Sre

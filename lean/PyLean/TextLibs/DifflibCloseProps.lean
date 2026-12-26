import PyLean.TextLibs.DifflibCloseDiff

/-!
`get_close_matches` (`Lib/difflib.py:667-715`): the whole body, for every element type, possibility
objects, `n` and `cutoff`. The one matcher the source reuses across possibilities is shown to score each
possibility exactly as a matcher set up for it alone would (`set_seq2(word)` then `set_seq1(x)`), so the
caches it keeps (`fullbcount`, `matching_blocks`) change nothing; `heapq.nlargest` enters by its reviewed
model.
-/

namespace PyLean.TextLibs.Difflib

open PyLean PyLean.Binary64

variable {β X : Type}

/-- `SequenceMatcher()`: `a = b = ''`, no junk, `autojunk=True`, nothing cached. -/
def smInit : SMO β := { a := [], b := [] }

/-- How a possibility with elements `a` scores on the matcher `s0` that `set_seq2(word)` left, after
`set_seq1(x)` on it: `none` when `real_quick_ratio()` (`_calculate_ratio(min(la, lb), la + lb)`, the two
lengths), `quick_ratio()` or `ratio()` falls below the cutoff (in that order, each computed only when the
previous one passed), else the ratio. -/
def scoreOf (o : Ops β) (s0 : SMO β) (cutoff : Cutoff) (a : List β) : Py (Option F64) :=
  let s := setSeq1O s0 a false
  if cutoff.gtR (calcRatio (min a.length s0.b.length) (a.length + s0.b.length)) then .ok none
  else
    match (quickPairO o s).2 with
    | .error e => .error e
    | .ok (m, l) =>
      if cutoff.gtR (calcRatio m l) then .ok none
      else
        match ratioPairO o s with
        | .error e => .error e
        | .ok (_, m, l) => .ok (if cutoff.leR (calcRatio m l) then some (calcRatio m l) else none)

/-- The `(ratio, x)` list: the possibilities that scored, in order. -/
def closeResult (poss : List X) (sc : List (Option F64)) : List (F64 × X) :=
  (poss.zip sc).filterMap fun p => p.2.map fun r => (r, p.1)

/-- `get_close_matches(word, possibilities, n, cutoff)` (`Lib/difflib.py:667-715`) for every element type
with any `__hash__` and `__eq__` (which may raise), every list of possibility objects with any `==`, `<`
and `>` (which may raise), every int `n`, every float or int `cutoff` and every `list.sort`:
* `n <= 0` raises `ValueError('n must be > 0: <repr(n)>')` (the `str` limit's `ValueError` when `n` has
  more than 4300 digits); then a cutoff outside `[0.0, 1.0]` (NaN included) raises
  `ValueError('cutoff must be in [0.0, 1.0]: <repr(cutoff)>')`;
* then `set_seq2(word)` on a new matcher, whose exception (a raising `__hash__`/`__eq__` of `word`'s
  elements) comes out;
* then each possibility, in order, is scored as by `scoreOf` on that matcher after `set_seq1(x)`, the
  first exception ending the call: the reuse of one matcher, with its `fullbcount` and
  `matching_blocks` caches and the `x is self.a` shortcut, is unobservable;
* the scored ones, as `(ratio, x)` in order, go through `heapq.nlargest(n, result)` (the reviewed model,
  with the C heap functions, the tuples compared as tuples), and the result is their `x`s in that order.
Type invariants: the same object (`is`) has the same elements, and `''` has none. -/
def GetCloseMatchesBody : Prop :=
  ∀ (β X : Type) (o : Ops β) (P : PossOps X β) (So : PyLean.Accel.Heapq.Sorter Nat) (word : List β)
    (wordSame : Bool) (poss : List X) (n : Int) (cutoff : Cutoff),
    (∀ x y, P.same x y = true → P.elems x = P.elems y) →
    (∀ x, P.isEmptyStr x = true → P.elems x = []) →
    closeMatchesG o P So word wordSame poss n cutoff =
      if n ≤ 0 then
        match intStr n with
        | .error e => .error e
        | .ok s => .error (.valueError ("n must be > 0: " ++ String.ofList (s.map Char.ofNat)))
      else if cutoff.outOfRange then
        match cutoff.repr with
        | .error e => .error e
        | .ok s => .error (.valueError ("cutoff must be in [0.0, 1.0]: " ++ String.ofList (s.map Char.ofNat)))
      else
        match setSeq2O o smInit word wordSame with
        | (_, .error e) => .error e
        | (s0, .ok ()) =>
          match poss.mapM (fun x => scoreOf o s0 cutoff (P.elems x)) with
          | .error e => .error e
          | .ok sc =>
            match ((PyLean.Accel.Heapq.nSelect (closeEnv P (closeResult poss sc)) So true true
                ((closeResult poss sc).length + 1) n .src none).run 0).1 with
            | .error e => .error e
            | .ok tags => .ok (tags.filterMap fun i => ((closeResult poss sc)[i]?).map (·.2))

/-! ### The matcher's state -/

section Proofs

variable (o : Ops β)

theorem makeO_init : makeO o none [] [] true = .ok (smInit : SMO β) := rfl

theorem chainBO_keep (s s' : SMO β) (r : Py Unit) (h : chainBO o s = (s', r)) :
    s'.a = s.a ∧ s'.b = s.b ∧ s'.blocks = s.blocks ∧ s'.opcodes = s.opcodes ∧ s'.fullb = s.fullb := by
  simp only [chainBO] at h
  split at h
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · split at h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem setSeq2_init (word : List β) (ws : Bool) (s0 : SMO β) (h : setSeq2O o smInit word ws = (s0, .ok ())) :
    s0.a = [] ∧ s0.blocks = none ∧ s0.opcodes = none ∧ s0.fullb = none := by
  unfold setSeq2O at h
  by_cases hw : ws = true
  · simp only [hw, ite_true, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact ⟨rfl, rfl, rfl, rfl⟩
  · simp only [hw, Bool.false_eq_true, ite_false] at h
    obtain ⟨h1, -, h3, h4, h5⟩ := chainBO_keep o _ _ _ h
    exact ⟨h1, h3, h4, h5⟩

/-- The fields `find_longest_match` reads. -/
def Core (s t : SMO β) : Prop := s.a = t.a ∧ s.b = t.b ∧ s.b2j = t.b2j ∧ s.bjunk = t.bjunk ∧
  s.enda = t.enda ∧ s.endb = t.endb

theorem outerO_congr {s t : SMO β} (h : Core s t) (blo bhi ahi : Nat) :
    ∀ fuel i j2len best, outerO o s blo bhi ahi fuel i j2len best = outerO o t blo bhi ahi fuel i j2len best := by
  intro fuel
  induction fuel with
  | zero => intro i j2len best; rfl
  | succ f ih => intro i j2len best; simp only [outerO, h.1, h.2.2.1, h.2.2.2.2.1, ih]

theorem extTestO_congr {s t : SMO β} (h : Core s t) (junk : Bool) (ia ib : Nat) :
    extTestO o s junk ia ib = extTestO o t junk ia ib := by
  simp only [extTestO, h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2]

theorem extendLeftO_congr {s t : SMO β} (h : Core s t) (junk : Bool) (alo blo : Nat) :
    ∀ fuel b, extendLeftO o s junk alo blo fuel b = extendLeftO o t junk alo blo fuel b := by
  intro fuel
  induction fuel with
  | zero => intro b; rfl
  | succ f ih => intro b; obtain ⟨i, j, k⟩ := b; simp only [extendLeftO, extTestO_congr o h, ih]

theorem extendRightO_congr {s t : SMO β} (h : Core s t) (junk : Bool) (ahi bhi : Nat) :
    ∀ fuel b, extendRightO o s junk ahi bhi fuel b = extendRightO o t junk ahi bhi fuel b := by
  intro fuel
  induction fuel with
  | zero => intro b; rfl
  | succ f ih => intro b; obtain ⟨i, j, k⟩ := b; simp only [extendRightO, extTestO_congr o h, ih]

theorem findLongestO_congr {s t : SMO β} (h : Core s t) (alo ahi blo bhi : Nat) :
    findLongestO o s alo ahi blo bhi = findLongestO o t alo ahi blo bhi := by
  simp only [findLongestO, outerO_congr o h, extendLeftO_congr o h, extendRightO_congr o h]

theorem blockLoopO_congr {s t : SMO β} (h : Core s t) :
    ∀ fuel q found, blockLoopO o s fuel q found = blockLoopO o t fuel q found := by
  intro fuel
  induction fuel with
  | zero => intro q found; rfl
  | succ f ih =>
    intro q found
    cases q with
    | nil => rfl
    | cons bx q => obtain ⟨alo, ahi, blo, bhi⟩ := bx; simp only [blockLoopO, findLongestO_congr o h, ih]

theorem getBlocksO_fields (t st : SMO β) (bl : List T) (h : getBlocksO o t = .ok (st, bl)) :
    st.a = t.a ∧ st.b = t.b := by
  unfold getBlocksO at h
  cases hb : t.blocks with
  | some b =>
    simp only [hb, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact ⟨rfl, rfl⟩
  | none =>
    simp only [hb] at h
    split at h
    · cases h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact ⟨rfl, rfl⟩

theorem getBlocks_congr_none {s t : SMO β} (hc : Core s t) (hs : s.blocks = none) (ht : t.blocks = none) :
    getBlocksO o s = match getBlocksO o t with
      | .error e => .error e
      | .ok (_, r) => .ok ({ s with blocks := some r }, r) := by
  have e1 : s.a.length = t.a.length := by rw [hc.1]
  have e2 : s.b.length = t.b.length := by rw [hc.2.1]
  simp only [getBlocksO, hs, ht, e1, e2, blockLoopO_congr o hc]
  cases blockLoopO o t (2 * t.a.length + 2) [(0, t.a.length, 0, t.b.length)] [] <;> rfl

/-- The `fullbcount` that `quick_ratio` uses: the cached one, else a count of `b`. -/
def cnt (s : SMO β) : DictO β Nat × Py Unit :=
  match s.fullb with
  | some f => (f, .ok ())
  | none => countO o s.b []

/-- `quick_ratio` through `cnt`. -/
def qpOf (s : SMO β) (c : DictO β Nat × Py Unit) : SMO β × Py (Nat × Nat) :=
  match c.2 with
  | .error e => ({ s with fullb := some c.1 }, .error e)
  | .ok () =>
    match quickO o c.1 s.a [] 0 with
    | .error e => ({ s with fullb := some c.1 }, .error e)
    | .ok m => ({ s with fullb := some c.1 }, .ok (m, s.a.length + s.b.length))

theorem quickPair_eq (s : SMO β) : quickPairO o s = qpOf o s (cnt o s) := by
  unfold quickPairO qpOf cnt
  cases s.fullb <;> rfl

theorem qpOf_fst (s : SMO β) (c : DictO β Nat × Py Unit) : (qpOf o s c).1 = { s with fullb := some c.1 } := by
  obtain ⟨f, r⟩ := c
  cases r with
  | error e => rfl
  | ok u => cases u; simp only [qpOf]; cases quickO o f s.a [] 0 <;> rfl

theorem qpOf_snd (s : SMO β) (c : DictO β Nat × Py Unit) : (qpOf o s c).2 =
    match c.2 with
    | .error e => .error e
    | .ok () =>
      match quickO o c.1 s.a [] 0 with
      | .error e => .error e
      | .ok m => .ok (m, s.a.length + s.b.length) := by
  obtain ⟨f, r⟩ := c
  cases r with
  | error e => rfl
  | ok u => cases u; simp only [qpOf]; cases quickO o f s.a [] 0 <;> rfl

theorem quickPair_fst (s : SMO β) : (quickPairO o s).1 = { s with fullb := some (cnt o s).1 } := by
  rw [quickPair_eq, qpOf_fst]

theorem quickPair_snd (s : SMO β) : (quickPairO o s).2 =
    match (cnt o s).2 with
    | .error e => .error e
    | .ok () =>
      match quickO o (cnt o s).1 s.a [] 0 with
      | .error e => .error e
      | .ok m => .ok (m, s.a.length + s.b.length) := by
  rw [quickPair_eq, qpOf_snd]

/-- A matcher holding `a` that `set_seq2(word)` left as `s0` and nothing else touched. -/
def fresh (s0 : SMO β) (a : List β) : SMO β := setSeq1O s0 a false

/-- The matcher while the loop runs: it agrees with `fresh s0 s.a` on everything `find_longest_match`
reads, its `fullbcount` is what a count of `b` gives, and its `matching_blocks`, when cached, are what the
fresh matcher computes. -/
def LInv (s0 s : SMO β) : Prop :=
  Core s (fresh s0 s.a) ∧ cnt o s = cnt o (fresh s0 s.a) ∧
    (s.blocks = none ∨ ∃ bl st, s.blocks = some bl ∧ getBlocksO o (fresh s0 s.a) = .ok (st, bl))

theorem cnt_fresh (s0 : SMO β) (a a' : List β) : cnt o (fresh s0 a) = cnt o (fresh s0 a') := rfl

theorem linv_init (s0 : SMO β) (h0 : s0.a = [] ∧ s0.blocks = none ∧ s0.opcodes = none ∧ s0.fullb = none) :
    LInv o s0 s0 := by
  refine ⟨⟨?_, rfl, rfl, rfl, rfl, rfl⟩, ?_, Or.inl h0.2.1⟩
  · simp only [fresh, setSeq1O, Bool.false_eq_true, ite_false]
  · simp only [cnt, fresh, setSeq1O, Bool.false_eq_true, ite_false]

theorem linv_seq1 {s0 s : SMO β} (h : LInv o s0 s) (a : List β) (same : Bool) (hsame : same = true → s.a = a) :
    LInv o s0 (setSeq1O s a same) ∧ (setSeq1O s a same).a = a := by
  by_cases hs : same = true
  · have e : setSeq1O s a same = s := by simp only [setSeq1O, hs, ite_true]
    rw [e]
    exact ⟨h, hsame hs⟩
  · have e : setSeq1O s a same = { s with a, blocks := none, opcodes := none } := by
      simp only [setSeq1O, hs, Bool.false_eq_true, ite_false]
    rw [e]
    obtain ⟨⟨-, hb, hj, hk⟩, hc, -⟩ := h
    refine ⟨⟨⟨rfl, hb, hj, hk⟩, ?_, Or.inl rfl⟩, rfl⟩
    rw [cnt_fresh o s0 a s.a, ← hc]
    rfl

theorem linv_b {s0 s : SMO β} (h : LInv o s0 s) : s.b = s0.b := h.1.2.1

theorem linv_quick_eq {s0 s : SMO β} (h : LInv o s0 s) :
    (quickPairO o s).2 = (quickPairO o (fresh s0 s.a)).2 := by
  rw [quickPair_snd, quickPair_snd, h.2.1, h.1.2.1]
  rfl

theorem linv_quick_inv {s0 s : SMO β} (h : LInv o s0 s) (p : Nat × Nat) (hq : (quickPairO o s).2 = .ok p) :
    LInv o s0 (quickPairO o s).1 ∧ (quickPairO o s).1.a = s.a := by
  rw [quickPair_fst]
  have hok : (cnt o s).2 = .ok () := by
    rw [quickPair_snd] at hq
    revert hq
    cases (cnt o s).2 with
    | error e => intro hq; cases hq
    | ok u => intro _; rfl
  obtain ⟨⟨ha, hb, hj, hk⟩, hc, hB⟩ := h
  refine ⟨⟨⟨ha, hb, hj, hk⟩, ?_, hB⟩, rfl⟩
  show ((cnt o s).1, Except.ok ()) = cnt o (fresh s0 s.a)
  rw [← hc, ← hok]

theorem linv_ratio {s0 s : SMO β} (h : LInv o s0 s) :
    (∀ e, ratioPairO o (fresh s0 s.a) = .error e → ratioPairO o s = .error e) ∧
    (∀ t m l, ratioPairO o (fresh s0 s.a) = .ok (t, m, l) →
      ∃ s', ratioPairO o s = .ok (s', m, l) ∧ LInv o s0 s' ∧ s'.a = s.a) := by
  obtain ⟨hcore, hc, hB⟩ := h
  have hfb : (fresh s0 s.a).blocks = none := rfl
  rcases hB with hn | ⟨bl, st, hs, hg⟩
  · have hgb := getBlocks_congr_none o hcore hn hfb
    unfold ratioPairO
    rw [hgb]
    generalize hG : getBlocksO o (fresh s0 s.a) = G
    cases G with
    | error e => exact ⟨fun e' he' => by simpa using he', fun t m l h' => by simp at h'⟩
    | ok q =>
      obtain ⟨t', r⟩ := q
      obtain ⟨ht1, ht2⟩ := getBlocksO_fields o _ _ _ hG
      refine ⟨fun e' he' => by simp at he', fun t m l h' => ?_⟩
      simp only [Except.ok.injEq, Prod.mk.injEq] at h'
      obtain ⟨-, rfl, rfl⟩ := h'
      refine ⟨{ s with blocks := some r }, ?_, ⟨hcore, hc, Or.inr ⟨r, t', rfl, hG⟩⟩, rfl⟩
      rw [ht1, ht2, ← hcore.2.1]
      rfl
  · have hgs : getBlocksO o s = .ok (s, bl) := by simp only [getBlocksO, hs]
    obtain ⟨ht1, ht2⟩ := getBlocksO_fields o _ _ _ hg
    unfold ratioPairO
    rw [hgs, hg]
    refine ⟨fun e' he' => by simp at he', fun t m l h' => ?_⟩
    simp only [Except.ok.injEq, Prod.mk.injEq] at h'
    obtain ⟨-, rfl, rfl⟩ := h'
    refine ⟨s, ?_, ⟨hcore, hc, Or.inr ⟨bl, st, hs, hg⟩⟩, rfl⟩
    rw [ht1, ht2, ← hcore.2.1]
    rfl

theorem closeLoop_eq (P : PossOps X β) (cutoff : Cutoff) (s0 : SMO β)
    (hsm : ∀ x y, P.same x y = true → P.elems x = P.elems y) (hem : ∀ x, P.isEmptyStr x = true → P.elems x = []) :
    ∀ (poss : List X) (s : SMO β) (prev : Option X) (acc : List (F64 × X)), LInv o s0 s →
      (match prev with | none => s.a = [] | some p => s.a = P.elems p) →
      closeLoopG o P cutoff s prev poss acc =
        match poss.mapM (fun x => scoreOf o s0 cutoff (P.elems x)) with
        | .error e => .error e
        | .ok sc => .ok (acc ++ closeResult poss sc) := by
  intro poss
  induction poss with
  | nil => intro s prev acc _ _; simp [closeLoopG, closeResult, pure, Except.pure]
  | cons x r ih =>
    intro s prev acc hI hP
    have hsame : sameAs P prev x = true → s.a = P.elems x := by
      intro hx
      cases prev with
      | none => simp only [sameAs] at hx; rw [hem x hx]; exact hP
      | some p => simp only [sameAs] at hx; rw [hsm x p hx]; exact hP
    obtain ⟨hI1, hA1⟩ := linv_seq1 o hI (P.elems x) (sameAs P prev x) hsame
    have hB1 := linv_b o hI1
    simp only [List.mapM_cons]
    have ih' : ∀ (s' : SMO β) (acc' : List (F64 × X)), LInv o s0 s' → s'.a = P.elems x →
        closeLoopG o P cutoff s' (some x) r acc' =
          match r.mapM (fun x => scoreOf o s0 cutoff (P.elems x)) with
          | .error e => .error e
          | .ok sc => .ok (acc' ++ closeResult r sc) := fun s' acc' h1 h2 => ih s' (some x) acc' h1 h2
    generalize r.mapM (fun x => scoreOf o s0 cutoff (P.elems x)) = T at ih' ⊢
    simp only [closeLoopG, scoreOf]
    generalize setSeq1O s (P.elems x) (sameAs P prev x) = s1 at hI1 hA1 hB1 ⊢
    have hq := linv_quick_eq o hI1
    rw [hA1] at hq
    rw [hA1, hB1]
    by_cases hrq : cutoff.gtR (calcRatio (min (P.elems x).length s0.b.length) ((P.elems x).length + s0.b.length)) = true
    · simp only [hrq, ite_true]
      rw [ih' s1 acc hI1 hA1]
      cases T <;> simp [bind, Except.bind, pure, Except.pure, closeResult]
    · simp only [hrq, Bool.false_eq_true, ite_false]
      have hfr : setSeq1O s0 (P.elems x) false = fresh s0 (P.elems x) := rfl
      rw [hfr]
      generalize hQ : quickPairO o s1 = Q at hq
      obtain ⟨sq, rq⟩ := Q
      simp only at hq
      rw [← hq]
      cases rq with
      | error e => simp [bind, Except.bind]
      | ok mp =>
        obtain ⟨m, l⟩ := mp
        have hIq0 := linv_quick_inv o hI1 (m, l) (by rw [hQ])
        rw [hQ] at hIq0
        obtain ⟨hIq, hAq⟩ := hIq0
        simp only at hIq hAq
        rw [hA1] at hAq
        by_cases hqq : cutoff.gtR (calcRatio m l) = true
        · simp only [hqq, ite_true]
          rw [ih' sq acc hIq hAq]
          cases T <;> simp [bind, Except.bind, pure, Except.pure, closeResult]
        · simp only [hqq, Bool.false_eq_true, ite_false]
          have hr2 := linv_ratio o hIq
          rw [hAq] at hr2
          generalize hR : ratioPairO o (fresh s0 (P.elems x)) = R at hr2
          cases R with
          | error e =>
            rw [hr2.1 e rfl]
            simp [bind, Except.bind]
          | ok trip =>
            obtain ⟨t, m', l'⟩ := trip
            obtain ⟨s', hs', hI', hA'⟩ := hr2.2 t m' l' rfl
            rw [hs']
            simp only
            rw [ih' s' _ hI' hA']
            cases T with
            | error e => simp [bind, Except.bind]
            | ok sc =>
              by_cases hc : cutoff.leR (calcRatio m' l') = true
              · simp [hc, bind, Except.bind, pure, Except.pure, closeResult]
              · simp [hc, bind, Except.bind, pure, Except.pure, closeResult]

theorem getCloseMatchesBody_proven : GetCloseMatchesBody := by
  intro β X o P So word wordSame poss n cutoff hsm hem
  unfold closeMatchesG
  by_cases hn : n ≤ 0
  · have : (!(decide (n > 0))) = true := by simp; omega
    simp only [this, ite_true, hn, strOfS]
    rfl
  · have : (!(decide (n > 0))) = false := by simp; omega
    simp only [this, Bool.false_eq_true, ite_false, hn, strOfS]
    by_cases hc : cutoff.outOfRange = true
    · simp only [hc, ite_true]
      rfl
    · simp only [hc, Bool.false_eq_true, ite_false]
      rw [makeO_init]
      simp only
      generalize hss : setSeq2O o smInit word wordSame = p
      obtain ⟨s0, r⟩ := p
      cases r with
      | error e => rfl
      | ok u =>
        cases u
        have h0 := setSeq2_init o word wordSame s0 hss
        simp only
        rw [closeLoop_eq o P cutoff s0 hsm hem poss s0 none [] (linv_init o s0 h0) h0.1]
        cases poss.mapM (fun x => scoreOf o s0 cutoff (P.elems x)) with
        | error e => rfl
        | ok sc => simp only [List.nil_append]; rfl

end Proofs

/-! ### Witnesses against wrong functions, each run on CPython 3.15.2

`str` words and possibilities (`charOps`, `strPoss`), and objects: elements whose `__hash__` is `1` below
2 and whose `==` raises between `0` and `1`; possibility objects as in the difftest (`poOps`). `So` is
`list.sort` below 64 items. -/

section Witnesses

open CloseDiff

def cl (ps : List Str) (w : Str) (n : Int) (c : Cutoff) : Py (List Str) :=
  closeMatchesG charOps strPoss sorter w false ps n c

def half : F64 := F64.ofBits 0x3FE0000000000000
def sixTenths : F64 := F64.ofBits 0x3FE3333333333333

/-- `get_close_matches('ab', ['ab'], 3, 1.0)` is `['ab']`: the test is `ratio >= cutoff` (`>` gives `[]`). -/
theorem clW_ge : cl [[97, 98]] [97, 98] 3 (.float F64.one) = .ok [[97, 98]] := by decide +kernel

/-- `get_close_matches('ab', ['ax', 'ay'], 3, 0.5)` is `['ay', 'ax']`: equal ratios go by the possibilities,
largest first (keeping the list order, or keying on the ratio alone, gives `['ax', 'ay']`). -/
theorem clW_tie : cl [[97, 120], [97, 121]] [97, 98] 3 (.float half) = .ok [[97, 121], [97, 120]] := by
  decide +kernel

/-- `n = 0` raises (`if n < 0` would return `[]`). -/
theorem clW_n0 : cl [[97, 98]] [97, 98] 0 (.float sixTenths) = .error (.valueError "n must be > 0: 0") := by
  decide +kernel

/-- `cutoff = 0.0` is allowed and keeps a ratio of 0 (`0.0 < cutoff` would raise). -/
theorem clW_cut0 : cl [[122, 122]] [97, 98] 3 (.float (F64.zero false)) = .ok [[122, 122]] := by decide +kernel

/-- The docstring example: `get_close_matches('appel', ['ape', 'apple', 'peach', 'puppy'])` is
`['apple', 'ape']` (without `_nlargest`, `['ape', 'apple']`). -/
theorem clW_doc : cl [toStr "ape", toStr "apple", toStr "peach", toStr "puppy"] (toStr "appel") 3 (.float sixTenths) =
    .ok [toStr "apple", toStr "ape"] := by decide +kernel

def wOps : Ops Nat where
  hash i := .ok (if i < 2 then 1 else i)
  eq i j := if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then .error (.valueError "eq") else .ok (i == j)
  same i j := i == j

def clO (t : Array PO) (w : List Nat) (ps : List Nat) (n : Int) : Py (List Nat) :=
  closeMatchesG wOps (poOps t) sorter w false ps n (.float sixTenths)

/-- A possibility `[0, 1]` against `[5, 6]`: `real_quick_ratio()` is 1, and `quick_ratio()` compares `1`
with `0` in its `avail` dict, which raises (with no `quick_ratio()` test, `ratio()` never compares them and
the result is `[]`). -/
theorem clW_quick : clO #[⟨[0, 1], 0, false, false, false⟩] [5, 6] [0] 3 = .error (.valueError "eq") := by
  decide +kernel

/-- The same possibility against ten other elements: `real_quick_ratio()` is `4/12 < 0.6`, so it is
skipped before `quick_ratio()` could raise. -/
theorem clW_real : clO #[⟨[0, 1], 0, false, false, false⟩] (List.range' 5 10) [0] 3 = .ok [] := by
  decide +kernel

/-- `n = 1` goes through `max`, which compares by `>`: the possibilities' raising `__gt__` comes out (sorting
would compare by `<` and give `[1]`). -/
theorem clW_max : clO #[⟨[5], 0, false, false, true⟩, ⟨[5], 1, false, false, true⟩] [5] [0, 1] 1 =
    .error (.valueError "pgt 1 0") := by decide +kernel

/-- Three equal possibilities with equal ratios, `n = 3 >= len(result)`: the stable `sorted(reverse=True)`
keeps their order (sorting ascending and reversing would give `[2, 1, 0]`). -/
theorem clW_stable : clO #[⟨[5], 0, false, false, false⟩, ⟨[5], 0, false, false, false⟩, ⟨[5], 0, false, false, false⟩]
    [5] [0, 1, 2] 3 = .ok [0, 1, 2] := by decide +kernel

end Witnesses

end PyLean.TextLibs.Difflib

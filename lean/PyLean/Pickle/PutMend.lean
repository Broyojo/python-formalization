import PyLean.Pickle.DecC
import PyLean.Pickle.TextRoundtrip
import PyLean.Pickle.IntLineProps

/-! `load_put`, Modules/_pickle.c:6700-6729, CPython 3.15.2: `p`, a decimal index and a newline. -/

namespace PyLean.Pickle.PutMend

open PyLean PyLean.Pickle

/-- What a GET of `y` finds: the array first, then the dict. -/
def cell (s : CSt) (y : Nat) : Option DV :=
  match (if y < s.memoSize then s.memo.lookup y else none) with
  | some v => some v
  | none => s.memoDict.lookup y

/-- The array has room and no cell past its size, as every unpickler has. -/
def Well (s : CSt) : Prop := 0 < s.memoSize ∧ ∀ y, s.memoSize ≤ y → s.memo.lookup y = none

/-- The unread bytes that are in the buffer (in a frame, up to its end). -/
def unread (s : CSt) : Bytes := (s.inp.drop s.idx).take (s.inputLen - s.idx)

/-- `PUT` with a line `body` and its newline ahead. An empty line is truncated data; an empty stack (above
the last mark) is the stack underflow, whatever the line says; then a decimal number `x` of up to 4300
digits: past `sys.maxsize` in size OverflowError, negative ValueError, else the item on top of the stack is
what a GET of `x` finds, every other index finds what it found, and the stack stays; a body that `int()`
refuses raises that error. An error of the read passes. -/
def PutOf (put : CM Unit) : Prop :=
  (∀ s e, cReadline s = .error e → put s = .error e) ∧
  ∀ (s : CSt) (body rest : Bytes), unread s = body ++ nl :: rest → nl ∉ body →
    (body = [] → put s = .error (unpicklingError "pickle data was truncated")) ∧
    (body ≠ [] → s.stack.length ≤ s.marks.headD 0 → put s = .error (unpicklingError
      (if s.marks = [] then "unpickling stack underflow" else "unexpected MARK found"))) ∧
    (body ≠ [] → s.marks.headD 0 < s.stack.length →
      (∀ e, cLongFromLine (body ++ [nl]) = .error e → put s = .error e) ∧
      ∀ x : Int, body = decInt x → (decDigits x.natAbs).length ≤ maxStrDigits →
        (x < -2 ^ 63 ∨ 2 ^ 63 ≤ x →
          put s = .error (.overflowError "Python int too large to convert to C ssize_t")) ∧
        (-2 ^ 63 ≤ x → x < 0 → put s = .error (.valueError "negative PUT argument")) ∧
        (0 ≤ x → x < 2 ^ 63 → Well s → ∃ s2, put s = .ok ((), s2) ∧
          s2.stack = s.stack ∧ s2.marks = s.marks ∧ s2.idx = s.idx + body.length + 1 ∧
          cell s2 x.toNat = s.stack.head? ∧ ∀ y, y ≠ x.toNat → cell s2 y = cell s y))

def Put : Prop := PutOf cLoadPut

theorem lookup_cell_self (m : List (Nat × DV)) (i : Nat) (v : DV) : (memoCell m i v).lookup i = some v := by
  induction m with
  | nil => simp [memoCell]
  | cons p m ih =>
    unfold memoCell at *
    by_cases h : p.1 = i
    · simp [h]
    · have h' : (p.1 == i) = false := by simpa using h
      have h2 : (i == p.1) = false := by simpa using fun e => h e.symm
      by_cases h3 : m.any (·.1 == i) = true
      · simp only [h3, ite_true] at ih
        rw [if_pos (by simp [h3]), List.map_cons, if_neg (by simp [h]), List.lookup, h2]
        exact ih
      · simp only [h3] at ih
        simp only [Bool.not_eq_true] at h3
        simp [h', h3, List.lookup, h2] at ih ⊢
        exact ih

theorem lookup_cell_other (m : List (Nat × DV)) (i j : Nat) (v : DV) (hj : j ≠ i) :
    (memoCell m i v).lookup j = m.lookup j := by
  have hji : (j == i) = false := by simpa using hj
  have hm : ∀ m : List (Nat × DV), (m.map fun p => if p.1 == i then (i, v) else p).lookup j = m.lookup j := by
    intro m
    induction m with
    | nil => rfl
    | cons p m ih =>
      by_cases h : p.1 = i
      · rw [List.map_cons, if_pos (by simp [h]), List.lookup, List.lookup, h, hji]
        exact ih
      · simp only [List.map_cons, beq_iff_eq, h, ite_false, List.lookup]
        rw [show (m.map fun p => if p.1 = i then (i, v) else p) = m.map fun p => if p.1 == i then (i, v) else p by simp, ih]
  unfold memoCell
  split
  · exact hm m
  · induction m with
    | nil => simp [List.lookup, hji]
    | cons p m ih => simp_all [List.lookup]

theorem cell_put (s : CSt) (h : Well s) (i : Nat) (v : DV) : ∃ s2, cMemoPutD i v s = .ok ((), s2) ∧
    s2.stack = s.stack ∧ s2.marks = s.marks ∧ s2.idx = s.idx ∧ cell s2 i = some v ∧ ∀ y, y ≠ i → cell s2 y = cell s y := by
  obtain ⟨h0, h1⟩ := h
  refine ⟨_, rfl, ?_⟩
  by_cases hc : i ≥ s.memoSize ∧ i > s.memoLen * 2
  · simp only [hc, and_self, ite_true]
    refine ⟨trivial, trivial, trivial, ?_, fun y hy => ?_⟩
    · have : ¬ i < s.memoSize := by omega
      simp [cell, this, lookup_cell_self]
    · simp [cell, lookup_cell_other _ _ _ _ hy]
  · simp only [hc, ite_false]
    refine ⟨trivial, trivial, trivial, ?_, fun y hy => ?_⟩
    · have : i < (if i ≥ s.memoSize then i * 2 else s.memoSize) := by split <;> omega
      simp [cell, this, lookup_cell_self]
    · simp only [cell, lookup_cell_other _ _ _ _ hy]
      by_cases hy1 : y < s.memoSize
      · have : y < (if i ≥ s.memoSize then i * 2 else s.memoSize) := by split <;> omega
        simp [hy1, this]
      · simp [hy1, h1 y (by omega)]

theorem readline_eq (s : CSt) (body rest : Bytes) (h : unread s = body ++ nl :: rest) (hn : nl ∉ body) :
    cReadline s = .ok (body ++ [nl], { s with idx := s.idx + body.length + 1 }) := by
  have hf : (body ++ nl :: rest).findIdx? (· == nl) = some body.length := by
    rw [List.findIdx?_append, List.findIdx?_eq_none_iff.2 (by
      intro x hx
      have : x ≠ nl := fun e => hn (by rw [← e]; exact hx)
      simpa using this)]
    simp [List.findIdx?_cons]
  have ht : (body ++ nl :: rest).take (body.length + 1) = body ++ [nl] := by
    rw [show body ++ nl :: rest = (body ++ [nl]) ++ rest by simp]
    exact List.take_left' (by simp)
  have h' : (s.inp.drop s.idx).take (s.inputLen - s.idx) = body ++ nl :: rest := h
  simp only [cReadline, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, Except.pure, Except.bind, h', hf, ht]
  rfl

theorem put_proven : Put := by
  refine ⟨fun s e h => ?_, fun s body rest h hn => ?_⟩
  · simp only [cLoadPut, bind, StateT.bind, h, Except.bind]
  have hr := readline_eq s body rest h hn
  refine ⟨fun hb => ?_, fun hb hs => ?_, fun hb hs => ?_⟩
  · subst hb
    simp only [cLoadPut, bind, StateT.bind, hr, Except.bind]
    rfl
  · have hl : ¬ (body ++ [nl]).length < 2 := by
      have := List.length_pos_iff.2 hb
      simp; omega
    have ht : cTopChecked { s with idx := s.idx + body.length + 1 } = .error (unpicklingError
        (if s.marks = [] then "unpickling stack underflow" else "unexpected MARK found")) := by
      have h1 : cTopChecked { s with idx := s.idx + body.length + 1 } =
          (if s.stack.length ≤ s.marks.headD 0 then cUnderflow else match s.stack with
            | v :: _ => pure v
            | [] => cUnderflow) { s with idx := s.idx + body.length + 1 } := rfl
      rw [h1, if_pos hs]
      have h2 : (cUnderflow : CM DV) { s with idx := s.idx + body.length + 1 } =
          (if s.marks ≠ [] then cThrow (unpicklingError "unexpected MARK found")
            else cThrow (unpicklingError "unpickling stack underflow") : CM DV) { s with idx := s.idx + body.length + 1 } := rfl
      rw [h2]
      by_cases hm : s.marks = []
      · rw [if_neg (by simp [hm]), if_pos hm]; rfl
      · rw [if_pos hm, if_neg hm]; rfl
    simp only [cLoadPut, bind, StateT.bind, hr, Except.bind, hl, ite_false, ht]
  · have hl : ¬ (body ++ [nl]).length < 2 := by
      have := List.length_pos_iff.2 hb
      simp; omega
    have hs' : ¬ s.stack.length ≤ s.marks.headD 0 := by omega
    obtain ⟨v, tl, hv⟩ : ∃ v tl, s.stack = v :: tl := by
      cases hst : s.stack with
      | nil => rw [hst] at hs; simp at hs
      | cons v tl => exact ⟨v, tl, rfl⟩
    have ht : cTopChecked { s with idx := s.idx + body.length + 1 } = .ok (v, { s with idx := s.idx + body.length + 1 }) := by
      have h1 : cTopChecked { s with idx := s.idx + body.length + 1 } =
          (if s.stack.length ≤ s.marks.headD 0 then cUnderflow else match s.stack with
            | v :: _ => pure v
            | [] => cUnderflow) { s with idx := s.idx + body.length + 1 } := rfl
      rw [h1, if_neg hs', hv]
      rfl
    have run : ∀ r, cLongFromLine (body ++ [nl]) = r → cLoadPut s =
        (match r with
          | .error e => .error e
          | .ok key => match asSsize key with
            | .error e => .error e
            | .ok idx => if idx < 0 then .error (.valueError "negative PUT argument")
              else cMemoPutD idx.toNat v { s with idx := s.idx + body.length + 1 }) := by
      intro r hk
      simp only [cLoadPut, bind, StateT.bind, hr, Except.bind, hl, ite_false, ht, hk]
      cases r with
      | error e => rfl
      | ok key =>
        cases ha : asSsize key with
        | error e => simp only [cLift, pure, StateT.pure, Except.pure, ha]; rfl
        | ok idx =>
          simp only [cLift, pure, StateT.pure, Except.pure, ha]
          split <;> rfl
    refine ⟨fun e he => by rw [run _ he], fun x hx hd => ?_⟩
    have hk : cLongFromLine (body ++ [nl]) = .ok x := by
      subst hx
      have hz : (0 : UInt8) ∉ decInt x ++ [nl] := by
        simp only [List.mem_append, List.mem_singleton, not_or]
        exact ⟨dec_no_zero x, by decide⟩
      unfold cLongFromLine
      dsimp only
      rw [takeWhile_ne_zero_of_not_mem hz,
        pyLongFromString_append_space _ isSpace_nl, pyLong_dec x hd]
    rw [run _ hk]
    have big : ∀ hx : (x < -2 ^ 63 ∨ 2 ^ 63 ≤ x), asSsize x =
        .error (.overflowError "Python int too large to convert to C ssize_t") := fun hx => by
      unfold asSsize ssizeMin ssizeMax; exact if_pos (by omega)
    have fits : ∀ hx : ¬ (x < -2 ^ 63 ∨ 2 ^ 63 ≤ x), asSsize x = .ok x := fun hx => by
      unfold asSsize ssizeMin ssizeMax; exact if_neg (by omega)
    refine ⟨fun hx2 => by simp only [big hx2], fun h1 h2 => ?_, fun h1 h2 hw => ?_⟩
    · simp only [fits (show ¬ (x < -2 ^ 63 ∨ 2 ^ 63 ≤ x) by omega)]
      exact if_pos h2
    · simp only [fits (show ¬ (x < -2 ^ 63 ∨ 2 ^ 63 ≤ x) by omega)]
      obtain ⟨s2, e1, e2, e3, e4, e5, e6⟩ := cell_put { s with idx := s.idx + body.length + 1 } hw x.toNat v
      exact ⟨s2, (if_neg (by omega)).trans e1, e2, e3, e4, by rw [e5, hv]; rfl, e6⟩

/-- `N`, then `p7\n` at index 1. -/
def st7 (body : Bytes) (st : List DV) : CSt := { inp := body ++ [nl], inputLen := body.length + 1, stack := st }

def okState : Except PyExc (Unit × CSt) → Option CSt
  | .ok (_, s) => some s
  | .error _ => none

theorem facts {put : CM Unit} (h : PutOf put) :
    (∃ s2, put (st7 (decInt 7) [.int 5]) = .ok ((), s2) ∧ cell s2 7 = some (.int 5) ∧ s2.stack = [.int 5]) ∧
    put (st7 (decInt (-7)) [.int 5]) = .error (.valueError "negative PUT argument") := by
  have a := ((h.2 (st7 (decInt 7) [.int 5]) (decInt 7) [] (by decide +kernel) (by decide +kernel)).2.2 (by decide +kernel)
    (by decide)).2 7 rfl (by decide +kernel)
  have b := ((h.2 (st7 (decInt (-7)) [.int 5]) (decInt (-7)) [] (by decide +kernel) (by decide +kernel)).2.2 (by decide +kernel)
    (by decide)).2 (-7) rfl (by decide +kernel)
  obtain ⟨s2, e1, e2, _, _, e5, _⟩ := a.2.2 (by decide) (by decide) ⟨by decide, fun _ _ => rfl⟩
  exact ⟨⟨s2, e1, e5, e2⟩, b.2.1 (by decide) (by decide)⟩

/-- Always OverflowError (the review's). -/
theorem overflow_wrong : ¬ PutOf (cThrow (.overflowError "Python int too large to convert to C ssize_t")) := fun h => by
  obtain ⟨⟨_, e, _⟩, _⟩ := facts h
  cases e
/-- The item taken off the stack. -/
theorem pops_wrong : ¬ PutOf (do cLoadPut; let _ ← cPop) := fun h => by
  obtain ⟨⟨s2, e, _, e2⟩, _⟩ := facts h
  have h1 := congrArg (fun r => (okState r).map fun s => s.stack.length) e
  simp only [okState, Option.map, e2] at h1
  exact absurd h1 (by decide +kernel)
/-- Stored at the next free index, as MEMOIZE does. -/
theorem memoize_wrong : ¬ PutOf (do let _ ← cReadline; cLoadMemoize) := fun h => by
  obtain ⟨⟨s2, e, e2, _⟩, _⟩ := facts h
  have h1 := congrArg (fun r => (okState r).map fun s => (cell s 7).isSome) e
  simp only [okState, Option.map, e2] at h1
  exact absurd h1 (by decide +kernel)
/-- A negative index taken by its size. -/
theorem negative_wrong : ¬ PutOf (do
    let line ← cReadline
    if line.length < 2 then cThrow truncated
    else
      let v ← cTopChecked
      let key ← cLift (cLongFromLine line)
      let idx ← cLift (asSsize key)
      cMemoPutD idx.natAbs v) := fun h => by
  have e := (facts h).2
  have h1 := congrArg (fun r => (okState r).isSome) e
  exact absurd h1 (by decide +kernel)

end PyLean.Pickle.PutMend

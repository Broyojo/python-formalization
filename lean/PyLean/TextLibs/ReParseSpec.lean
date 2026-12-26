import PyLean.TextLibs.ReTemplateProps

/-!
The branches of `_parse` (`Lib/re/_parser.py:511-884`) read by position: what each one gives at an index of
the text, with every warning and every exception. The recursion is in `ReParseFuel.lean`.
-/

namespace PyLean.TextLibs.Re.Psr

open PyLean PyLean.TextLibs.Re
open PyLean.UnicodeObj (unicodeRepr pyUnicodeIsIdentifier)

set_option linter.unusedSimpArgs false

abbrev Log := List (Str × Nat)

/-- What a caller of a method over `St` sees: the value and the state, or the exception and the warnings
issued before it. -/
abbrev Seen (α : Type) := Except (Exc × Log) (α × St)

def obsS {α : Type} (r : Except Exc α × St) : Seen α :=
  match r with
  | (.ok a, s) => .ok (a, s)
  | (.error e, s) => .error (e, s.log)

def thenS {α β : Type} (r : Seen α) (f : α → St → Seen β) : Seen β :=
  match r with
  | .ok (a, s) => f a s
  | .error e => .error e

theorem thenS_ok {α β : Type} (a : α) (s : St) (f : α → St → Seen β) : thenS (.ok (a, s)) f = f a s := rfl
theorem thenS_error {α β : Type} (e : Exc × Log) (f : α → St → Seen β) : thenS (.error e) f = .error e := rfl

theorem obsS_bind {α β : Type} (m : M St α) (f : α → M St β) (s : St) :
    obsS ((m >>= f) s) = thenS (obsS (m s)) fun a s' => obsS (f a s') := by
  rw [M.bind_app]
  cases m s with
  | mk r s' => cases r <;> rfl

theorem obsS_pure {α : Type} (a : α) (s : St) : obsS ((Pure.pure a : M St α) s) = .ok (a, s) := rfl
theorem obsS_get (s : St) : obsS ((M.get : M St St) s) = .ok (s, s) := rfl

/-- `s` with its tokenizer at `j`. -/
def St.mv (s : St) (j : Nat) : St := { s with tk := stand s.tk j }

theorem mv_mv (s : St) (i j : Nat) : (s.mv i).mv j = s.mv j := rfl
theorem mv_dec (s : St) (i : Nat) : (s.mv i).tk.dec = s.tk.dec := rfl
theorem mv_self {s : St} {i : Nat} (h : At s.tk i) : s.mv i = s := by rw [St.mv, ← h.2]
theorem at_mv (s : St) {j : Nat} (h : ¬lone s.tk.dec j) : At (s.mv j).tk j := at_stand s.tk j h

/-- `raise source.error(...)`. -/
def fail {α : Type} (s : St) (msg : Str) (pos : Int) : Seen α := .error (perr s.tk msg pos, s.log)
/-- The lone backslash at the end. -/
def failEnd {α : Type} (s : St) : Seen α := .error (badEnd s.tk, s.log)

/-- A result of the tokenizer in the state. -/
def liftT {α : Type} (s : St) (r : Except Exc (α × Tk)) : Seen α :=
  match r with
  | .ok (a, t) => .ok (a, { s with tk := t })
  | .error e => .error (e, s.log)

theorem obsS_tkM {α : Type} (m : M Tk α) (s : St) : obsS (tkM m s) = liftT s (obs (m s.tk)) := by
  unfold tkM
  cases m s.tk with
  | mk r t => cases r <;> rfl

theorem obsS_serr {α : Type} {s : St} {i : Nat} (h : At s.tk i) (msg : Str) (off : Int) :
    obsS ((serr msg off : M St α) s) = fail s msg (i - off) := by
  rw [serr, obsS_tkM, obs_err h]; rfl

theorem obsS_stell {s : St} {i : Nat} (h : At s.tk i) : obsS (stell s) = .ok ((i : Int), s) := by
  show Except.ok (s.tk.tell, s) = _
  rw [tell_at h]

theorem obsS_snext {s : St} {i : Nat} (h : At s.tk i) : obsS (snext s) = .ok (tokAt s.tk.dec i, s) := by
  show Except.ok (s.tk.next, s) = _
  rw [at_next h]

theorem obsS_sget {s : St} {i : Nat} (h : At s.tk i) :
    obsS (sget s) = if lone s.tk.dec (tokEnd s.tk.dec i) then failEnd s
      else .ok (tokAt s.tk.dec i, s.mv (tokEnd s.tk.dec i)) := by
  rw [sget, obsS_tkM, obs_get_ h]; split <;> rfl

theorem obsS_smatch {s : St} {i : Nat} (h : At s.tk i) (c : Nat) :
    obsS (smatch c s) = if tokAt s.tk.dec i = some [c] then
        if lone s.tk.dec (i + 1) then failEnd s else .ok (true, s.mv (i + 1))
      else .ok (false, s) := by
  rw [smatch, obsS_tkM, obs_match h]
  split
  · split <;> rfl
  · rfl

theorem obsS_loopFuel (s : St) : obsS (loopFuel s) = .ok (s.tk.dec.length + 2, s) := rfl

theorem obsS_ite {α : Type} (c : Prop) [Decidable c] (a b : M St α) (s : St) :
    obsS ((if c then a else b) s) = if c then obsS (a s) else obsS (b s) := by split <;> rfl

/-- `warnings.warn(msg, FutureWarning, stacklevel=nested + 6)`: recorded, or raised under an error filter. -/
def warned (E : Env) (msg : Str) (nested : Nat) (s : St) : Seen Unit :=
  match E.warn msg (nested + 6) with
  | .ok () => .ok ((), { s with log := s.log ++ [(msg, nested + 6)] })
  | .error e => .error (e, s.log ++ [(msg, nested + 6)])

theorem obsS_warn (E : Env) (msg : Str) (nested : Nat) (s : St) : obsS (warn E msg nested s) = warned E msg nested s := by
  unfold warn warned obsS
  cases E.warn msg (nested + 6) <;> rfl

theorem tokEnd_one {s : Str} {i c : Nat} (h : tokAt s i = some [c]) : tokEnd s i = i + 1 := by simp [tokEnd, h]

/-- A token that is there ends after it starts, inside the text. -/
theorem tokEnd_lt {s : Str} {i : Nat} {x : Str} (h : tokAt s i = some x) :
    tokEnd s i = i + x.length ∧ i < tokEnd s i ∧ i < s.length := by
  obtain ⟨h0, h1⟩ := tokAt_some h
  have hl : 0 < x.length := List.length_pos_iff.2 h0
  have he : tokEnd s i = i + x.length := by simp [tokEnd, h]
  refine ⟨he, by omega, ?_⟩
  rcases Nat.lt_or_ge i s.length with h' | h'
  · exact h'
  · rw [List.drop_eq_nil_of_le h'] at h1
    exact absurd (List.append_eq_nil_iff.1 h1.symm).1 h0

/-! ### Comments -/

/-- To the character `c` that no backslash escapes, and past it: whether there is one, and the position. -/
def skipTo (c : Nat) (s : St) (i : Nat) : Seen (Bool × Nat) :=
  let (r, rest) := untilSplit c (s.tk.dec.drop i)
  match rest with
  | [] => .ok ((false, i + r.length), s.mv (i + r.length))
  | x :: rest => if x = 92 ∨ rest = [92] then failEnd s else .ok ((true, i + r.length + 1), s.mv (i + r.length + 1))

/-- The two loops over the tokens of a comment share this step. -/
theorem skipTo_step (c : Nat) (hc : c ≠ 92) (s : St) {i : Nat} (h : ¬lone s.tk.dec i) :
    skipTo c s i = match tokAt s.tk.dec i with
      | none => .ok ((false, i), s.mv i)
      | some x =>
        if lone s.tk.dec (i + x.length) then failEnd s
        else if x = [c] then .ok ((true, i + 1), s.mv (i + 1))
        else skipTo c s (i + x.length) := by
  cases hx : tokAt s.tk.dec i with
  | none =>
    have hd := tokAt_none h hx
    simp [skipTo, hd, untilSplit]
  | some x =>
    obtain ⟨hx0, hx1⟩ := tokAt_some hx
    by_cases ht : x = [c]
    · subst ht
      have hsp : untilSplit c (s.tk.dec.drop i) = ([], c :: s.tk.dec.drop (i + 1)) := by
        rw [hx1]
        simp only [List.length_singleton, List.singleton_append]
        cases s.tk.dec.drop (i + 1) <;> simp [untilSplit, hc]
      simp only [skipTo, hsp, hc, false_or, List.length_singleton, List.length_nil, Nat.add_zero, if_true, lone]
    · have hsp := untilSplit_tok c hc hx ht
      simp only [skipTo, hsp, ht, if_false]
      by_cases hl : lone s.tk.dec (i + x.length)
      · have hd : s.tk.dec.drop (i + x.length) = [92] := hl
        simp [hl, hd, untilSplit]
      · simp only [hl, if_false]
        obtain ⟨⟨r, rest⟩, hq⟩ : ∃ q, untilSplit c (s.tk.dec.drop (i + x.length)) = q := ⟨_, rfl⟩
        simp only [hq, List.length_append, Nat.add_assoc]

theorem lineComment_law : ∀ (fuel : Nat) (s : St) (i : Nat), At s.tk i → s.tk.dec.length - i < fuel →
    obsS (lineComment fuel s) = thenS (skipTo 10 s i) fun _ s => .ok ((), s) := by
  intro fuel
  induction fuel with
  | zero => intro s i _ hf; omega
  | succ fuel ih =>
    intro s i h hf
    rw [lineComment, obsS_bind, obsS_sget h, skipTo_step 10 (by decide) s h.1]
    cases hx : tokAt s.tk.dec i with
    | none =>
      simp only [tokEnd_none hx, h.1, if_false, thenS_ok, obsS_pure]
    | some x =>
      obtain ⟨he, hlt, hin⟩ := tokEnd_lt hx
      rw [he] at hlt ⊢
      by_cases hl : lone s.tk.dec (i + x.length)
      · simp only [hl, if_true]; rfl
      simp only [hl, if_false, thenS_ok]
      rw [obsS_ite]
      by_cases ht : x = [10]
      · subst ht; rfl
      · rw [if_neg ht, if_neg ht, ih _ _ (at_mv s hl) (by rw [mv_dec]; omega)]
        rfl

theorem comment_law (start : Int) : ∀ (fuel : Nat) (s : St) (i : Nat), At s.tk i → s.tk.dec.length - i < fuel →
    obsS (comment start fuel s) = thenS (skipTo 41 s i) fun r s =>
      if r.1 then .ok ((), s) else fail s (lit "missing ), unterminated comment") start := by
  intro fuel
  induction fuel with
  | zero => intro s i _ hf; omega
  | succ fuel ih =>
    intro s i h hf
    rw [comment, obsS_bind, obsS_snext h, thenS_ok, obsS_ite, skipTo_step 41 (by decide) s h.1]
    cases hx : tokAt s.tk.dec i with
    | none =>
      rw [if_pos rfl, obsS_bind, obsS_stell h, thenS_ok, obsS_serr h, mv_self h]
      simp only [thenS_ok, Bool.false_eq_true, if_false]
      congr 1; omega
    | some x =>
      obtain ⟨he, hlt, hin⟩ := tokEnd_lt hx
      rw [if_neg (by simp), obsS_bind, obsS_sget h]
      rw [he] at hlt ⊢
      by_cases hl : lone s.tk.dec (i + x.length)
      · simp only [hl, if_true]; rfl
      simp only [hl, if_false, thenS_ok, hx, Option.some.injEq]
      rw [obsS_ite]
      by_cases ht : x = [41]
      · subst ht; rfl
      · rw [if_neg ht, if_neg ht, ih _ _ (at_mv s hl) (by rw [mv_dec]; omega)]
        rfl

theorem skipTo_ok {c : Nat} {s s' : St} {i j : Nat} {b : Bool} (h : skipTo c s i = .ok ((b, j), s')) :
    i ≤ j ∧ ¬lone s.tk.dec j ∧ s' = s.mv j := by
  have hsp := (untilSplit_spec c (s.tk.dec.drop i)).1
  unfold skipTo at h
  obtain ⟨⟨r, rest⟩, hr⟩ : ∃ q, untilSplit c (s.tk.dec.drop i) = q := ⟨_, rfl⟩
  rw [hr] at hsp
  simp only [hr] at h
  have hd : ∀ k, s.tk.dec.drop (i + (r.length + k)) = rest.drop k := by
    intro k; rw [← List.drop_drop, ← hsp, ← List.drop_drop]; simp
  cases rest with
  | nil =>
    cases h
    refine ⟨by omega, ?_, rfl⟩
    have := hd 0
    simp only [Nat.add_zero, List.drop_zero] at this
    rw [lone, this]; simp
  | cons x rest =>
    simp only at h
    split at h
    · cases h
    · rename_i hc
      cases h
      refine ⟨by omega, ?_, rfl⟩
      have := hd 1
      rw [lone, Nat.add_assoc, this]
      exact fun e => hc (.inr e)

/-! ### Character sets -/

/-- One end of a range, or one member: the escape or character `x`, reading on from `i`. -/
def memberSpec (E : Env) (t : Tk) (x : Str) (i : Nat) : Except Exc (Node × Nat) :=
  if x.head? = some 92 then classSpec E t i (x.getD 1 0) else .ok (.literal (x.headD 0), i)

/-- A result by position in the state. -/
def atPos {α : Type} (s : St) (r : Except Exc (α × Nat)) : Seen α :=
  match r with
  | .ok (a, j) => .ok (a, s.mv j)
  | .error e => .error (e, s.log)

theorem tok_shape {s : Str} {i : Nat} {x : Str} (h : tokAt s i = some x) :
    (∃ c, x = [c] ∧ c ≠ 92) ∨ ∃ c, x = [92, c] := by
  unfold tokAt at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h; exact .inl ⟨_, rfl, ‹_›⟩
  · split at h
    · cases h; exact .inr ⟨_, rfl⟩
    · cases h; exact .inl ⟨_, rfl, ‹_›⟩

theorem setCode_law (E : Env) {s : St} {i k : Nat} {x : Str} (h : At s.tk i) (hx : tokAt s.tk.dec k = some x) :
    obsS (setCode E x s) = atPos s (memberSpec E s.tk x i) := by
  unfold setCode memberSpec
  rw [obsS_ite]
  rcases tok_shape hx with ⟨c, rfl, hc⟩ | ⟨c, rfl⟩
  · rw [if_neg (by simpa using hc), if_neg (by simpa using hc), obsS_pure, atPos, mv_self h]
  · have h9 : ([92, c] : Str).head? = some 92 := rfl
    rw [if_pos h9, if_pos h9, obsS_tkM, classEscapeLaw_proven E s.tk i c h]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    cases classSpec E s.tk i c with
    | error e => rfl
    | ok p => rfl

theorem hexSpec_ok {t : Tk} {i c n j : Nat} {x : Node} (h : hexSpec t i c n = .ok (x, j)) :
    i ≤ j ∧ ¬lone t.dec j := by
  unfold hexSpec at h
  simp only at h
  split at h
  · cases h
  · rename_i hl
    split at h
    · cases h
    · rename_i hn
      split at h
      · cases h
      · cases h
        have : (whileText isHex n (t.dec.drop i)).length = n := Decidable.not_not.1 hn
        rw [this] at hl
        exact ⟨by omega, hl⟩

theorem nameSpec_ok {E : Env} {t : Tk} {i j : Nat} {x : Node} (h : nameSpec E t i = .ok (x, j)) :
    i ≤ j ∧ ¬lone t.dec j := by
  unfold nameSpec at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · rename_i name t' hq
        obtain ⟨_, hl2, _, _⟩ := untilSpec_ok hq
        split at h <;> cases h
        exact ⟨by omega, hl2⟩

theorem classSpec_ok {E : Env} {t : Tk} {i c j : Nat} {x : Node} (hi : ¬lone t.dec i)
    (h : classSpec E t i c = .ok (x, j)) : i ≤ j ∧ ¬lone t.dec j := by
  unfold classSpec at h
  simp only at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; exact ⟨Nat.le_refl _, hi⟩)
    | exact hexSpec_ok h
    | exact nameSpec_ok h
    | (cases h; exact ⟨by omega, by assumption⟩)

theorem refSpec_ok {s : GS} {t : Tk} {i j g k : Nat} {x : Node} (h : refSpec s t i j g = .ok (x, k)) : k = j := by
  unfold refSpec at h
  repeat' split at h
  all_goals cases h
  rfl

theorem escapeSpec_ok {E : Env} {s : GS} {t : Tk} {i c j : Nat} {x : Node} (hi : ¬lone t.dec i)
    (h : escapeSpec E s t i c = .ok (x, j)) : i ≤ j ∧ ¬lone t.dec j := by
  unfold escapeSpec digitSpec at h
  simp only at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; exact ⟨Nat.le_refl _, hi⟩)
    | exact hexSpec_ok h
    | exact nameSpec_ok h
    | (cases h; exact ⟨by omega, by assumption⟩)
    | (have := refSpec_ok h; subst this; exact ⟨by omega, by assumption⟩)

theorem memberSpec_ok {E : Env} {t : Tk} {i j : Nat} {y : Str} {x : Node} (hi : ¬lone t.dec i)
    (h : memberSpec E t y i = .ok (x, j)) : i ≤ j ∧ ¬lone t.dec j := by
  unfold memberSpec at h
  split at h
  · exact classSpec_ok hi h
  · cases h; exact ⟨Nat.le_refl _, hi⟩

/-- `s` with another log. -/
def St.wl (s : St) (l : Log) : St := { s with log := l }

theorem at_wl {s : St} {i : Nat} (h : At s.tk i) (l : Log) : At (s.wl l).tk i := h

/-- `if c: warnings.warn(...)`. -/
def warnIf (c : Prop) [Decidable c] (E : Env) (msg : Str) (nested : Nat) (s : St) : Seen Unit :=
  if c then warned E msg nested s else .ok ((), s)

theorem warnIf_ok {c : Prop} [Decidable c] {E : Env} {msg : Str} {n : Nat} {s s' : St} {u : Unit}
    (h : warnIf c E msg n s = .ok (u, s')) : ∃ l, s' = s.wl l := by
  unfold warnIf warned at h
  split at h
  · split at h <;> cases h; exact ⟨_, rfl⟩
  · cases h; exact ⟨s.log, rfl⟩

/-- `x-` read, reading on from `k`; `lo` is what `x` stands for. -/
def rangeSpec (E : Env) (here : Int) (nested : Nat) (x : Str) (lo : Node) (s : St) (k : Nat) : Seen (SetT × Nat) :=
  match tokAt s.tk.dec k with
  | none => fail s (lit "unterminated character set") here
  | some y =>
    let l := k + y.length
    if lone s.tk.dec l then failEnd s
    else if y = [93] then .ok ((.stop [asItem lo, .literal 45], l), s.mv l)
    else
      thenS (warnIf (y = [45]) E (lit "Possible set difference at position " ++ intStr ((k : Int) - 1)) nested (s.mv l))
        fun _ s =>
      match memberSpec E s.tk y l with
      | .error e => .error (e, s.log)
      | .ok (hi, m) =>
        let bad := fail s (lit "bad character range " ++ x ++ [45] ++ y) ((m : Int) - (x.length + 1 + y.length))
        match lo, hi with
        | .literal lo, .literal hi => if hi < lo then bad else .ok ((.more (.range lo hi), m), s.mv m)
        | _, _ => bad

/-- One turn at `i`: `here` is where the set's `[` is, and `some_` says whether it has a member already. -/
def setStep (E : Env) (here : Int) (nested : Nat) (some_ : Bool) (s : St) (i : Nat) : Seen (SetT × Nat) :=
  match tokAt s.tk.dec i with
  | none => fail s (lit "unterminated character set") here
  | some x =>
    let j := i + x.length
    if lone s.tk.dec j then failEnd s
    else if x = [93] ∧ some_ then .ok ((.stop [], j), s.mv j)
    else
      thenS (warnIf (x.head? ≠ some 92 ∧ some_ ∧ (x = [45] ∨ x = [38] ∨ x = [126] ∨ x = [124]) ∧
          tokAt s.tk.dec j = some x) E
          (lit "Possible set " ++ setOpName x ++ lit " at position " ++ intStr i) nested (s.mv j)) fun _ s =>
      match memberSpec E s.tk x j with
      | .error e => .error (e, s.log)
      | .ok (lo, k) =>
        if tokAt s.tk.dec k = some [45] then
          if lone s.tk.dec (k + 1) then failEnd s else rangeSpec E here nested x lo s (k + 1)
        else .ok ((.more (asItem lo), k), s.mv k)

theorem obsS_stell_ {α : Type} {s : St} {i : Nat} (h : At s.tk i) (f : Int → M St α) :
    obsS ((stell >>= f) s) = obsS (f i s) := by
  rw [obsS_bind, obsS_stell h, thenS_ok]

theorem obsS_warnIf (c : Prop) [Decidable c] (E : Env) (msg : Str) (n : Nat) (s : St) :
    (if c then warned E msg n s else .ok ((), s)) = warnIf c E msg n s := rfl

theorem warnIf_then {β : Type} {c : Prop} [Decidable c] {E : Env} {msg : Str} {n : Nat} {s : St}
    {f : Unit → St → Seen β} {r : β × St} (h : thenS (warnIf c E msg n s) f = .ok r) :
    ∃ l, f () (s.wl l) = .ok r := by
  cases hq : warnIf c E msg n s with
  | error e => rw [hq] at h; cases h
  | ok p =>
    obtain ⟨u, s'⟩ := p
    obtain ⟨l, rfl⟩ := warnIf_ok hq
    rw [hq] at h
    exact ⟨l, h⟩

/-- `r` without the position. -/
def dropPos {α : Type} (r : Seen (α × Nat)) : Seen α :=
  match r with
  | .ok ((a, _), s) => .ok (a, s)
  | .error e => .error e

theorem warnIf_two {β : Type} {c : Prop} [Decidable c] {E : Env} {msg : Str} {n : Nat} {s : St}
    {f : Unit → St → Seen β} {g : Unit → St → Seen (β × Nat)}
    (h : ∀ l, f () (s.wl l) = dropPos (g () (s.wl l))) :
    thenS (warnIf c E msg n s) f = dropPos (thenS (warnIf c E msg n s) g) := by
  cases hq : warnIf c E msg n s with
  | error e => rfl
  | ok p =>
    obtain ⟨u, s'⟩ := p
    obtain ⟨l, rfl⟩ := warnIf_ok hq
    exact h l

theorem rangeSpec_mv (E : Env) (here : Int) (n : Nat) (x : Str) (lo : Node) (s : St) (j k : Nat) :
    rangeSpec E here n x lo (s.mv j) k = rangeSpec E here n x lo s k := rfl

theorem setRange_law (E : Env) (here : Int) (nested : Nat) {x : Str} (lo : Node) {s : St} {k : Nat}
    (hk : At s.tk k) :
    obsS (setRange E here nested x lo s) = dropPos (rangeSpec E here nested x lo s k) := by
  unfold setRange rangeSpec
  rw [obsS_bind, obsS_sget hk]
  cases hy : tokAt s.tk.dec k with
  | none =>
    simp only [tokEnd_none hy, hk.1, if_false, thenS_ok, mv_self hk]
    rw [obsS_stell_ hk, obsS_serr hk]
    simp only [fail, dropPos]
    congr 3; omega
  | some y =>
    obtain ⟨he, hlt, hin⟩ := tokEnd_lt hy
    rw [he]
    simp only
    by_cases hl : lone s.tk.dec (k + y.length)
    · simp only [hl, if_true]; rfl
    simp only [hl, if_false, thenS_ok]
    rw [obsS_ite]
    by_cases hs : y = [93]
    · rw [if_pos hs, if_pos hs]; rfl
    rw [if_neg hs, if_neg hs]
    have h1 := at_mv s hl
    rw [obsS_bind]
    have hw : obsS (dashWarn E nested y (s.mv (k + y.length))) =
        warnIf (y = [45]) E (lit "Possible set difference at position " ++ intStr ((k : Int) - 1)) nested
          (s.mv (k + y.length)) := by
      unfold dashWarn warnIf
      rw [obsS_ite]
      by_cases hy4 : y = [45]
      · rw [if_pos hy4, if_pos hy4, obsS_stell_ h1, obsS_warn]
        have : (((k + y.length : Nat) : Int) - 2) = (k : Int) - 1 := by rw [hy4]; simp; omega
        rw [this]
      · rw [if_neg hy4, if_neg hy4]; rfl
    rw [hw]
    cases hq : warnIf (y = [45]) E (lit "Possible set difference at position " ++ intStr ((k : Int) - 1)) nested
          (s.mv (k + y.length)) with
    | error e => rfl
    | ok p =>
      obtain ⟨u, s'⟩ := p
      obtain ⟨l, rfl⟩ := warnIf_ok hq
      simp only [thenS_ok]
      rw [obsS_bind, setCode_law E (at_wl h1 l) (k := k) hy]
      cases hm : memberSpec E ((s.mv (k + y.length)).wl l).tk y (k + y.length) with
      | error e => rfl
      | ok q =>
        obtain ⟨hi, m⟩ := q
        obtain ⟨_, hlm⟩ := memberSpec_ok h1.1 hm
        simp only [atPos, thenS_ok]
        have hA := at_mv ((s.mv (k + y.length)).wl l) hlm
        have hbad := obsS_serr (α := SetT) hA (lit "bad character range " ++ x ++ [45] ++ y) (x.length + 1 + y.length)
        unfold rangeItem
        cases lo <;> cases hi <;> simp only <;> first
          | exact hbad
          | (rw [obsS_ite]
             split
             · exact hbad
             · rfl)

theorem setTurn_law (E : Env) (here : Int) (nested : Nat) (set : List SetItem) {s : St} {i : Nat}
    (h : At s.tk i) :
    obsS (setTurn E here nested set s) = dropPos (setStep E here nested (decide (set ≠ [])) s i) := by
  unfold setTurn setStep
  rw [obsS_bind, obsS_sget h]
  cases hx : tokAt s.tk.dec i with
  | none =>
    simp only [tokEnd_none hx, h.1, if_false, thenS_ok, mv_self h]
    rw [obsS_stell_ h, obsS_serr h]
    simp only [fail, dropPos]
    congr 3; omega
  | some x =>
    obtain ⟨he, hlt, hin⟩ := tokEnd_lt hx
    rw [he]
    simp only
    by_cases hl : lone s.tk.dec (i + x.length)
    · simp only [hl, if_true]; rfl
    simp only [hl, if_false, thenS_ok]
    rw [obsS_ite]
    by_cases hs : x = [93] ∧ set ≠ []
    · rw [if_pos hs, if_pos (by simpa using hs)]; rfl
    rw [if_neg hs, if_neg (by simpa using hs)]
    have h1 := at_mv s hl
    have hw : obsS (setWarn E nested set x (s.mv (i + x.length))) =
        warnIf (x.head? ≠ some 92 ∧ decide (set ≠ []) ∧ (x = [45] ∨ x = [38] ∨ x = [126] ∨ x = [124]) ∧
          tokAt s.tk.dec (i + x.length) = some x) E
          (lit "Possible set " ++ setOpName x ++ lit " at position " ++ intStr i) nested (s.mv (i + x.length)) := by
      unfold setWarn warnIf
      rw [obsS_bind, obsS_snext h1, thenS_ok, obsS_ite, mv_dec]
      by_cases hc : x.head? ≠ some 92 ∧ set ≠ [] ∧ (x = [45] ∨ x = [38] ∨ x = [126] ∨ x = [124]) ∧
          tokAt s.tk.dec (i + x.length) = some x
      · rw [if_pos hc, if_pos (by simpa using hc), obsS_stell_ h1, obsS_warn]
        have : x.length = 1 := by rcases hc.2.2.1 with h | h | h | h <;> simp [h]
        have : (((i + x.length : Nat) : Int) - 1) = i := by omega
        rw [this]
      · rw [if_neg hc, if_neg (by simpa using hc)]; rfl
    rw [obsS_bind, hw]
    refine warnIf_two fun l => ?_
    · skip
      rw [obsS_bind, setCode_law E (at_wl h1 l) (k := i) hx]
      cases hm : memberSpec E ((s.mv (i + x.length)).wl l).tk x (i + x.length) with
      | error e => rfl
      | ok q =>
        obtain ⟨lo, k⟩ := q
        obtain ⟨_, hlm⟩ := memberSpec_ok h1.1 hm
        simp only [atPos, thenS_ok]
        have hA := at_mv ((s.mv (i + x.length)).wl l) hlm
        rw [obsS_bind, obsS_smatch hA]
        by_cases h45 : tokAt s.tk.dec k = some [45]
        · have h45' : tokAt (((s.mv (i + x.length)).wl l).mv k).tk.dec k = some [45] := h45
          have h45'' : tokAt ((s.mv (i + x.length)).wl l).tk.dec k = some [45] := h45
          rw [if_pos h45', if_pos h45'']
          by_cases hl2 : lone s.tk.dec (k + 1)
          · have a : lone (((s.mv (i + x.length)).wl l).mv k).tk.dec (k + 1) := hl2
            have b : lone ((s.mv (i + x.length)).wl l).tk.dec (k + 1) := hl2
            rw [if_pos a, if_pos b]; rfl
          · have a : ¬lone (((s.mv (i + x.length)).wl l).mv k).tk.dec (k + 1) := hl2
            have b : ¬lone ((s.mv (i + x.length)).wl l).tk.dec (k + 1) := hl2
            rw [if_neg a, if_neg b]
            exact setRange_law E here nested lo (at_mv ((s.mv (i + x.length)).wl l) b)
        · have h45' : ¬tokAt (((s.mv (i + x.length)).wl l).mv k).tk.dec k = some [45] := h45
          have h45'' : ¬tokAt ((s.mv (i + x.length)).wl l).tk.dec k = some [45] := h45
          rw [if_neg h45', if_neg h45'']; rfl

/-- `s'` is `s` further on: another log, the tokenizer at `j`, everything else as it was. -/
def Moved (s s' : St) (i j : Nat) : Prop := i ≤ j ∧ ¬lone s.tk.dec j ∧ ∃ l, s' = (s.mv j).wl l

theorem rangeSpec_ok {E : Env} {here : Int} {n : Nat} {x : Str} {lo : Node} {s s' : St} {k j : Nat} {r : SetT}
    (h : rangeSpec E here n x lo s k = .ok ((r, j), s')) : Moved s s' k j := by
  unfold rangeSpec at h
  cases hy : tokAt s.tk.dec k with
  | none => rw [hy] at h; cases h
  | some y =>
    rw [hy] at h
    simp only at h
    split at h
    · cases h
    · rename_i hl
      split at h
      · cases h; exact ⟨by omega, hl, _, rfl⟩
      · obtain ⟨l, h⟩ := warnIf_then h
        · skip
          generalize hm : memberSpec E _ y (k + y.length) = m at h
          cases m with
          | error e => cases h
          | ok q =>
            obtain ⟨hi, m⟩ := q
            obtain ⟨hle, hlm⟩ := memberSpec_ok (at_mv s hl).1 hm
            simp only at h
            repeat' split at h
            all_goals cases h
            exact ⟨by omega, hlm, l, rfl⟩

theorem setStep_ok {E : Env} {here : Int} {n : Nat} {b : Bool} {s s' : St} {i j : Nat} {r : SetT}
    (h : setStep E here n b s i = .ok ((r, j), s')) : Moved s s' (i + 1) j ∧ i < s.tk.dec.length := by
  unfold setStep at h
  cases hx : tokAt s.tk.dec i with
  | none => rw [hx] at h; cases h
  | some x =>
    obtain ⟨he, hlt, hin⟩ := tokEnd_lt hx
    rw [he] at hlt
    refine ⟨?_, hin⟩
    rw [hx] at h
    simp only at h
    split at h
    · cases h
    · rename_i hl
      split at h
      · cases h; exact ⟨by omega, hl, _, rfl⟩
      · obtain ⟨l, h⟩ := warnIf_then h
        · skip
          generalize hm : memberSpec E _ x (i + x.length) = m at h
          cases m with
          | error e => cases h
          | ok q =>
            obtain ⟨lo, k⟩ := q
            obtain ⟨hle, hlm⟩ := memberSpec_ok (at_mv s hl).1 hm
            simp only at h
            split at h
            · split at h
              · cases h
              · obtain ⟨h1, h2, l', h3⟩ := rangeSpec_ok h
                exact ⟨by omega, h2, l', h3⟩
            · cases h; exact ⟨by omega, hlm, l, rfl⟩

/-- The members of a set from `i` on, after those of `set`, to its `]`. A turn ends after it starts
(`setStep_ok`), so the last case never happens. -/
def setRun (E : Env) (here : Int) (nested : Nat) (set : List SetItem) (s : St) (i : Nat) :
    Seen (List SetItem × Nat) :=
  match setStep E here nested (decide (set ≠ [])) s i with
  | .error e => .error e
  | .ok ((.stop last, j), s') => .ok ((set ++ last, j), s')
  | .ok ((.more item, j), s') =>
    if _h : i < j ∧ i < s.tk.dec.length ∧ s'.tk.dec = s.tk.dec then setRun E here nested (set ++ [item]) s' j
    else .error (.fuel, [])
termination_by s.tk.dec.length - i
decreasing_by rw [_h.2.2]; omega

theorem setItems_law (E : Env) (here : Int) (nested : Nat) : ∀ (fuel : Nat) (set : List SetItem) (s : St) (i : Nat),
    At s.tk i → s.tk.dec.length - i < fuel →
    obsS (setItems E here nested fuel set s) = dropPos (setRun E here nested set s i) := by
  intro fuel
  induction fuel with
  | zero => intro set s i _ hf; omega
  | succ fuel ih =>
    intro set s i h hf
    rw [setItems, obsS_bind, setTurn_law E here nested set h, setRun]
    cases hq : setStep E here nested (decide (set ≠ [])) s i with
    | error e => rfl
    | ok p =>
      obtain ⟨⟨r, j⟩, s'⟩ := p
      obtain ⟨⟨hij, hl, l, rfl⟩, hin⟩ := setStep_ok hq
      cases r with
      | stop last => rfl
      | more item =>
        simp only [dropPos, thenS_ok]
        rw [dif_pos ⟨by omega, hin, rfl⟩]
        exact ih _ _ j (at_mv s hl) (by show s.tk.dec.length - j < fuel; omega)

theorem setRun_ok {E : Env} {here : Int} {n : Nat} : ∀ (k : Nat) {set r : List SetItem} {s s' : St} {i j : Nat},
    s.tk.dec.length - i ≤ k → setRun E here n set s i = .ok ((r, j), s') → Moved s s' (i + 1) j := by
  intro k
  induction k with
  | zero =>
    intro set r s s' i j hk h
    rw [setRun] at h
    cases hq : setStep E here n (decide (set ≠ [])) s i with
    | error e => rw [hq] at h; cases h
    | ok p =>
      obtain ⟨⟨r, j⟩, s'⟩ := p
      have := (setStep_ok hq).2
      omega
  | succ k ih =>
    intro set r s s' i j hk h
    rw [setRun] at h
    cases hq : setStep E here n (decide (set ≠ [])) s i with
    | error e => rw [hq] at h; cases h
    | ok p =>
      obtain ⟨⟨r', j'⟩, s1⟩ := p
      obtain ⟨⟨hij, hl, l, rfl⟩, hin⟩ := setStep_ok hq
      rw [hq] at h
      cases r' with
      | stop last => cases h; exact ⟨hij, hl, l, rfl⟩
      | more item =>
        simp only at h
        rw [dif_pos ⟨by omega, hin, rfl⟩] at h
        obtain ⟨h1, h2, l', h3⟩ := ih (by show s.tk.dec.length - j' ≤ k; omega) h
        exact ⟨by omega, h2, l', h3⟩

/-- The item for the members of a set: one character is that character, or any other when negated. -/
def setNode (negate : Bool) : List SetItem → Node
  | [.literal c] => if negate then .notLiteral c else .literal c
  | set => .in_ (if negate then .negate :: set else set)

theorem setNode_law (negate : Bool) (u : List SetItem) (s : St) :
    obsS ((match u with
      | [.literal c] => pure (if negate then .notLiteral c else .literal c)
      | _ => pure (.in_ (if negate then .negate :: u else u)) : M St Node) s) = .ok (setNode negate u, s) := by
  rcases u with _ | ⟨a, _ | ⟨b, r⟩⟩
  · rfl
  · cases a <;> rfl
  · cases a <;> rfl

/-- The item of a whole set, `i` the index after its `[`. -/
def charSetSpec (E : Env) (nested : Nat) (s : St) (i : Nat) : Seen (Node × Nat) :=
  thenS (warnIf (tokAt s.tk.dec i = some [91]) E (lit "Possible nested set at position " ++ intStr i) nested s)
    fun _ s =>
  let negate := decide (tokAt s.tk.dec i = some [94])
  let k := if negate then i + 1 else i
  if lone s.tk.dec k then failEnd s
  else thenS (setRun E ((i : Int) - 1) nested [] (s.mv k) k) fun r s =>
    .ok ((setNode negate (uniq r.1), r.2), s)

theorem charSet_law (E : Env) (nested : Nat) {s : St} {i : Nat} (h : At s.tk i) :
    obsS (charSet E nested s) = dropPos (charSetSpec E nested s i) := by
  unfold charSet charSetSpec
  rw [obsS_stell_ h, obsS_bind]
  have hw : obsS (nestWarn E nested s) =
      warnIf (tokAt s.tk.dec i = some [91]) E (lit "Possible nested set at position " ++ intStr i) nested s := by
    unfold nestWarn warnIf
    rw [obsS_bind, obsS_snext h, thenS_ok, obsS_ite]
    split
    · rw [obsS_stell_ h, obsS_warn]
    · rfl
  rw [hw]
  refine warnIf_two fun l => ?_
  · have h' : At ((s).wl l).tk i := h
    simp only
    rw [obsS_bind, obsS_smatch h']
    have tail : ∀ (negate : Bool) (k : Nat), ¬lone s.tk.dec k →
        obsS ((do
          let set ← setItems E ((i : Int) - 1) nested (← loopFuel) []
          let set := uniq set
          match set with
          | [.literal c] => pure (if negate then .notLiteral c else .literal c)
          | _ => pure (.in_ (if negate then .negate :: set else set)) : M St Node) ((s.wl l).mv k)) =
        dropPos (thenS (setRun E ((i : Int) - 1) nested [] ((s.wl l).mv k) k) fun r s =>
          .ok ((setNode negate (uniq r.1), r.2), s)) := by
      intro negate k hk
      rw [obsS_bind, obsS_loopFuel, thenS_ok, obsS_bind,
        setItems_law E _ nested _ [] _ k (at_mv ((s).wl l) hk) (by omega)]
      cases setRun E ((i : Int) - 1) nested [] ((s.wl l).mv k) k with
      | error e => rfl
      | ok p =>
        obtain ⟨⟨r, j⟩, s'⟩ := p
        exact setNode_law negate (uniq r) s'
    by_cases hn : tokAt s.tk.dec i = some [94]
    · have hn' : tokAt ((s).wl l).tk.dec i = some [94] := hn
      simp only [hn', if_true, decide_true]
      by_cases hl : lone s.tk.dec (i + 1)
      · have hl' : lone ((s).wl l).tk.dec (i + 1) := hl
        rw [if_pos hl', if_pos hl']; rfl
      · have hl' : ¬lone ((s).wl l).tk.dec (i + 1) := hl
        rw [if_neg hl', if_neg hl', thenS_ok]
        exact tail true (i + 1) hl
    · have hn' : ¬tokAt ((s).wl l).tk.dec i = some [94] := hn
      simp only [hn', if_false, decide_false, Bool.false_eq_true, thenS_ok]
      have hl' : ¬lone ((s).wl l).tk.dec i := h.1
      rw [if_neg hl']
      have := tail false i h.1
      rw [mv_self h'] at this ⊢
      exact this

end PyLean.TextLibs.Re.Psr

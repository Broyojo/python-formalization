import PyLean.TextLibs.ReParseSpec

/-!
Quantifiers and what follows a `(` (`Lib/re/_parser.py:638-703`, `:708-852`), read by position.
-/

namespace PyLean.TextLibs.Re.Psr

open PyLean PyLean.TextLibs.Re
open PyLean.UnicodeObj (unicodeRepr)

set_option linter.unusedSimpArgs false

/-- The tokenizer of `s'` is that of `s` moved to `j`, at or after `i`. -/
def Adv (s s' : St) (i j : Nat) : Prop := i ≤ j ∧ ¬lone s.tk.dec j ∧ s'.tk = stand s.tk j

theorem Moved.adv {s s' : St} {i j : Nat} (h : Moved s s' i j) : Adv s s' i j := by
  obtain ⟨h1, h2, l, rfl⟩ := h; exact ⟨h1, h2, rfl⟩

theorem Adv.at {s s' : St} {i j : Nat} (h : Adv s s' i j) : At s'.tk j := by
  rw [h.2.2]; exact at_stand _ _ h.2.1

theorem Adv.dec {s s' : St} {i j : Nat} (h : Adv s s' i j) : s'.tk.dec = s.tk.dec := by rw [h.2.2]; rfl

theorem Adv.trans {s s' s'' : St} {i j k : Nat} (h : Adv s s' i j) (h' : Adv s' s'' j k) : Adv s s'' i k := by
  refine ⟨Nat.le_trans h.1 h'.1, by have := h'.2.1; rwa [h.dec] at this, ?_⟩
  rw [h'.2.2, h.2.2]; rfl

theorem Adv.refl {s : St} {i : Nat} (h : At s.tk i) : Adv s s i i := ⟨Nat.le_refl _, h.1, h.2⟩

theorem charSetSpec_ok {E : Env} {n : Nat} {s s' : St} {i j : Nat} {r : Node} (_h : At s.tk i)
    (hq : charSetSpec E n s i = .ok ((r, j), s')) : Adv s s' i j := by
  unfold charSetSpec at hq
  obtain ⟨l, hq⟩ := warnIf_then hq
  dsimp only at hq
  by_cases c : tokAt s.tk.dec i = some [94]
  · have c' : tokAt (s.wl l).tk.dec i = some [94] := c
    rw [decide_eq_true c', if_pos rfl] at hq
    by_cases l1 : lone (s.wl l).tk.dec (i + 1)
    · rw [if_pos l1] at hq; cases hq
    rw [if_neg l1] at hq
    cases hr : setRun E ((i : Int) - 1) n [] ((s.wl l).mv (i + 1)) (i + 1) with
    | error e => rw [hr] at hq; cases hq
    | ok p =>
      obtain ⟨⟨r', j'⟩, t⟩ := p
      obtain ⟨m1, m2, l', rfl⟩ := setRun_ok _ (Nat.le_refl _) hr
      rw [hr] at hq; cases hq
      exact ⟨by omega, m2, rfl⟩
  · have c' : ¬tokAt (s.wl l).tk.dec i = some [94] := c
    rw [decide_eq_false c', if_neg Bool.false_ne_true] at hq
    by_cases l1 : lone (s.wl l).tk.dec i
    · rw [if_pos l1] at hq; cases hq
    rw [if_neg l1] at hq
    cases hr : setRun E ((i : Int) - 1) n [] ((s.wl l).mv i) i with
    | error e => rw [hr] at hq; cases hq
    | ok p =>
      obtain ⟨⟨r', j'⟩, t⟩ := p
      obtain ⟨m1, m2, l', rfl⟩ := setRun_ok _ (Nat.le_refl _) hr
      rw [hr] at hq; cases hq
      exact ⟨by omega, m2, rfl⟩

/-! ### Quantifiers -/

/-- The digits that stand at `i`. -/
def digitsAt (s : Str) (i : Nat) : Str := (s.drop i).takeWhile isDigit

theorem digitsAt_step {s : Str} {i : Nat} (hl : ¬lone s i) :
    (inSet isDigit (tokAt s i) = true ∧ ∃ d, tokAt s i = some [d] ∧ digitsAt s i = d :: digitsAt s (i + 1)) ∨
    (inSet isDigit (tokAt s i) = false ∧ digitsAt s i = []) := by
  rcases inSet_while isDigit hl with ⟨h1, d, r, hd, h9, hdig, htok, _⟩ | ⟨h1, _⟩
  · left
    exact ⟨h1, d, htok, by rw [digitsAt, digitsAt, drop_succ hd, hd]; simp [List.takeWhile_cons, hdig]⟩
  · right
    refine ⟨h1, ?_⟩
    rw [inSet_tokAt isDigit hl] at h1
    unfold digitsAt
    match hd : s.drop i with
    | [] => rfl
    | c :: r =>
      rw [hd] at h1
      simp only at h1
      by_cases hc : isDigit c = true
      · have : c = 92 := by simpa [hc] using h1
        subst this; exact absurd hc (by decide)
      · simp [List.takeWhile_cons, hc]

theorem digitsRun_law : ∀ (fuel : Nat) (lo : Str) (s : St) (i : Nat), At s.tk i → s.tk.dec.length - i < fuel →
    obsS (digitsRun fuel lo s) =
      if lone s.tk.dec (i + (digitsAt s.tk.dec i).length) then failEnd s
      else .ok (lo ++ digitsAt s.tk.dec i, s.mv (i + (digitsAt s.tk.dec i).length)) := by
  intro fuel
  induction fuel with
  | zero => intro lo s i _ hf; omega
  | succ fuel ih =>
    intro lo s i h hf
    rw [digitsRun, obsS_bind, obsS_snext h, thenS_ok, obsS_ite]
    rcases digitsAt_step h.1 with ⟨h1, d, ht, hd⟩ | ⟨h1, hd⟩
    · rw [if_pos h1, obsS_bind, obsS_sget h, tokEnd_one ht, hd]
      simp only [List.length_cons]
      by_cases hl : lone s.tk.dec (i + 1)
      · have hz : digitsAt s.tk.dec (i + 1) = [] := by
          rw [digitsAt, show s.tk.dec.drop (i + 1) = [92] from hl]; rfl
        rw [if_pos hl, hz]
        rw [if_pos (by simpa using hl)]; rfl
      · obtain ⟨_, _, hin⟩ := tokEnd_lt ht
        rw [if_neg hl, thenS_ok, ih _ _ (i + 1) (at_mv s hl) (by rw [mv_dec]; omega)]
        simp only [ht, Option.getD_some, mv_dec, List.append_assoc, List.singleton_append,
          show i + ((digitsAt s.tk.dec (i + 1)).length + 1) = i + 1 + (digitsAt s.tk.dec (i + 1)).length by omega]
        rfl
    · rw [if_neg (by simp [h1]), hd]
      simp only [List.length_nil, Nat.add_zero, h.1, if_false, List.append_nil, obsS_pure, mv_self h]

/-- `int(s)`, below `MAXREPEAT`. -/
def boundSpec (E : Env) (x : Str) : Except Exc Nat :=
  match intDec E.maxDigits x with
  | .error e => .error e
  | .ok v => if v ≥ MAXREPEAT then .error (.overflow (lit "the repetition number is too large")) else .ok v

/-- The bounds of `x`, one of `?*+{`, reading on from `i`, and where they end; `none` for a `{` that is
itself, after which reading goes on at `i`. -/
def boundsSpec (E : Env) (t : Tk) (x : Str) (i : Nat) : Except Exc (Option (Nat × Nat) × Nat) :=
  if x = [63] then .ok (some (0, 1), i)
  else if x = [42] then .ok (some (0, MAXREPEAT), i)
  else if x = [43] then .ok (some (1, MAXREPEAT), i)
  else if tokAt t.dec i = some [125] then .ok (none, i)
  else
    let lo := digitsAt t.dec i
    let a := i + lo.length
    let comma := decide (tokAt t.dec a = some [44])
    let hi := if comma then digitsAt t.dec (a + 1) else lo
    let b := if comma then a + 1 + hi.length else a
    if lone t.dec a ∨ (comma ∧ lone t.dec (a + 1)) ∨ lone t.dec b then .error (badEnd t)
    else if tokAt t.dec b ≠ some [125] then .ok (none, i)
    else if lone t.dec (b + 1) then .error (badEnd t)
    else match (if lo = [] then .ok 0 else boundSpec E lo : Except Exc Nat) with
      | .error e => .error e
      | .ok mn =>
        if hi = [] then .ok (some (mn, MAXREPEAT), b + 1)
        else match boundSpec E hi with
          | .error e => .error e
          | .ok mx =>
            if mx < mn then .error (perr t (lit "min repeat greater than max repeat") i)
            else .ok (some (mn, mx), b + 1)

theorem obsS_lift {α : Type} (r : Except Exc α) (s : St) :
    obsS ((M.lift r : M St α) s) = match r with
      | .ok a => .ok (a, s)
      | .error e => .error (e, s.log) := by cases r <;> rfl

theorem repeatBound_law (E : Env) (x : Str) (s : St) :
    obsS (repeatBound E x s) = match boundSpec E x with
      | .ok a => .ok (a, s)
      | .error e => .error (e, s.log) := by
  unfold repeatBound boundSpec
  rw [obsS_bind, obsS_lift]
  cases intDec E.maxDigits x with
  | error e => rfl
  | ok v =>
    simp only [thenS_ok]
    rw [obsS_ite]
    split <;> rfl

theorem quantBounds_law (E : Env) (x : Str) {s : St} {i : Nat} (h : At s.tk i) :
    obsS (quantBounds E x i s) = atPos s (boundsSpec E s.tk x i) := by
  have keep : ∀ r : Option (Nat × Nat), obsS ((pure r : M St (Option (Nat × Nat))) s) = atPos s (.ok (r, i)) := by
    intro r; rw [obsS_pure, atPos, mv_self h]
  unfold quantBounds boundsSpec
  by_cases c1 : x = [63]
  · rw [if_pos c1, if_pos c1]; exact keep _
  rw [if_neg c1, if_neg c1]
  by_cases c2 : x = [42]
  · rw [if_pos c2, if_pos c2]; exact keep _
  rw [if_neg c2, if_neg c2]
  by_cases c3 : x = [43]
  · rw [if_pos c3, if_pos c3]; exact keep _
  rw [if_neg c3, if_neg c3, obsS_bind, obsS_snext h, thenS_ok, obsS_ite]
  by_cases c4 : tokAt s.tk.dec i = some [125]
  · rw [if_pos c4, if_pos c4]; exact keep _
  rw [if_neg c4, if_neg c4, obsS_bind, obsS_loopFuel, thenS_ok, obsS_bind,
    digitsRun_law _ [] s i h (by omega)]
  simp only [List.nil_append]
  generalize digitsAt s.tk.dec i = lo
  by_cases l1 : lone s.tk.dec (i + lo.length)
  · simp only [l1, if_true, true_or]; rfl
  have hA := at_mv s l1
  simp only [l1, if_false, thenS_ok, false_or]
  -- the second number, then the rest
  have rest : ∀ (hi : Str) (b : Nat), ¬lone s.tk.dec b →
      obsS ((do
        if !(← smatch 125) then do
          tkM (seek (i : Int).toNat)
          pure none
        else do
          let mn ← (if lo ≠ [] then repeatBound E lo else pure 0)
          if hi ≠ [] then do
            let mx ← repeatBound E hi
            if mx < mn then serr (lit "min repeat greater than max repeat") ((← stell) - i)
            else pure (some (mn, mx))
          else pure (some (mn, MAXREPEAT)) : M St (Option (Nat × Nat))) (s.mv b)) =
      atPos s (if tokAt s.tk.dec b ≠ some [125] then .ok (none, i)
        else if lone s.tk.dec (b + 1) then .error (badEnd s.tk)
        else match (if lo = [] then .ok 0 else boundSpec E lo : Except Exc Nat) with
          | .error e => .error e
          | .ok mn =>
            if hi = [] then .ok (some (mn, MAXREPEAT), b + 1)
            else match boundSpec E hi with
              | .error e => .error e
              | .ok mx =>
                if mx < mn then .error (perr s.tk (lit "min repeat greater than max repeat") i)
                else .ok (some (mn, mx), b + 1)) := by
    intro hi b hb
    have hB := at_mv s hb
    rw [obsS_bind, obsS_smatch hB, mv_dec]
    by_cases d1 : tokAt s.tk.dec b = some [125]
    · rw [if_pos d1, if_neg (not_not_intro d1 : ¬tokAt s.tk.dec b ≠ some [125])]
      by_cases d2 : lone s.tk.dec (b + 1)
      · rw [if_pos d2, if_pos d2]; rfl
      rw [if_neg d2, if_neg d2, thenS_ok, mv_mv]
      have hC := at_mv s d2
      rw [if_neg (by simp), obsS_bind]
      have hmn : obsS ((if lo ≠ [] then repeatBound E lo else pure 0 : M St Nat) (s.mv (b + 1))) =
          match (if lo = [] then .ok 0 else boundSpec E lo : Except Exc Nat) with
          | .ok a => .ok (a, s.mv (b + 1))
          | .error e => .error (e, s.log) := by
        by_cases e0 : lo = []
        · simp only [e0, ne_eq, not_true_eq_false, if_false, if_true]; rfl
        · simp only [e0, ne_eq, not_false_eq_true, if_false, if_true]
          rw [repeatBound_law]; rfl
      rw [hmn]
      cases (if lo = [] then .ok 0 else boundSpec E lo : Except Exc Nat) with
      | error e => rfl
      | ok mn =>
        simp only [thenS_ok]
        by_cases e1 : hi = []
        · simp only [e1, ne_eq, not_true_eq_false, if_false, if_true]; rfl
        · simp only [e1, ne_eq, not_false_eq_true, if_false, if_true]
          rw [obsS_bind, repeatBound_law]
          cases boundSpec E hi with
          | error e => rfl
          | ok mx =>
            simp only [thenS_ok]
            rw [obsS_ite]
            by_cases e2 : mx < mn
            · rw [if_pos e2, if_pos e2, obsS_stell_ hC, obsS_serr hC]
              simp only [fail, atPos]
              congr 2
              show perr s.tk _ _ = _
              congr 1; omega
            · rw [if_neg e2, if_neg e2]; rfl
    · rw [if_neg d1, if_pos d1, thenS_ok, if_pos (by rfl), obsS_bind, obsS_tkM, seekLaw_proven]
      have : ¬lone (s.mv b).tk.dec (i : Int).toNat := h.1
      rw [if_neg this]; rfl
  rw [obsS_bind, obsS_bind, obsS_smatch hA, mv_dec]
  by_cases c5 : tokAt s.tk.dec (i + lo.length) = some [44]
  · simp only [c5, if_true, decide_true, true_and]
    by_cases l2 : lone s.tk.dec (i + lo.length + 1)
    · simp only [l2, if_true, true_or]; rfl
    simp only [l2, if_false, false_or, thenS_ok, mv_mv]
    have hB := at_mv s l2
    rw [if_pos trivial, obsS_bind, obsS_loopFuel, thenS_ok, digitsRun_law _ [] _ _ hB (by omega), mv_dec]
    simp only [List.nil_append]
    by_cases l3 : lone s.tk.dec (i + lo.length + 1 + (digitsAt s.tk.dec (i + lo.length + 1)).length)
    · simp only [l3, if_true]; rfl
    simp only [l3, if_false, thenS_ok, mv_mv]
    exact rest _ _ l3
  · simp only [c5, if_false, decide_false, Bool.false_eq_true, false_and, false_or, thenS_ok, l1]
    rw [obsS_pure, thenS_ok]
    exact rest lo _ l1

/-- The item a quantifier repeats (:691-694): the contents of `(?:...)` without flags, else the item. -/
def repeated : Node → List Node
  | .subpattern none 0 0 p => p
  | n => [n]

/-- The quantifier `x` after `sub`, reading on from `i`: the new `subpattern`. A quantifier needs an item
before it that is no `^`, `$` or other place and no repeat; its error is at the quantifier. -/
def quantSpec (E : Env) (sub : List Node) (x : Str) (s : St) (i : Nat) : Seen (List Node × Nat) :=
  match boundsSpec E s.tk x i with
  | .error e => .error (e, s.log)
  | .ok (none, j) => .ok ((sub ++ [.literal (x.headD 0)], j), s.mv j)
  | .ok (some (mn, mx), j) =>
    match sub.getLast? with
    | none | some (.at_ _) => fail s (lit "nothing to repeat") ((i : Int) - x.length)
    | some (.repeat_ _ _ _ _) => fail s (lit "multiple repeat") ((i : Int) - x.length)
    | some n =>
      let ends (k : RepeatKind) (j : Nat) : Seen (List Node × Nat) :=
        if lone s.tk.dec j then failEnd s else .ok ((sub.dropLast ++ [.repeat_ k mn mx (repeated n)], j), s.mv j)
      if tokAt s.tk.dec j = some [63] then ends .min (j + 1)
      else if tokAt s.tk.dec j = some [43] then ends .possessive (j + 1)
      else ends .max j

theorem boundsSpec_ok {E : Env} {t : Tk} {x : Str} {i j : Nat} {r : Option (Nat × Nat)} (hi : ¬lone t.dec i)
    (h : boundsSpec E t x i = .ok (r, j)) : i ≤ j ∧ ¬lone t.dec j := by
  unfold boundsSpec at h
  by_cases c1 : x = [63]
  · rw [if_pos c1] at h; cases h; exact ⟨Nat.le_refl _, hi⟩
  rw [if_neg c1] at h
  by_cases c2 : x = [42]
  · rw [if_pos c2] at h; cases h; exact ⟨Nat.le_refl _, hi⟩
  rw [if_neg c2] at h
  by_cases c3 : x = [43]
  · rw [if_pos c3] at h; cases h; exact ⟨Nat.le_refl _, hi⟩
  rw [if_neg c3] at h
  by_cases c4 : tokAt t.dec i = some [125]
  · rw [if_pos c4] at h; cases h; exact ⟨Nat.le_refl _, hi⟩
  rw [if_neg c4] at h
  simp only at h
  generalize decide (tokAt t.dec (i + (digitsAt t.dec i).length) = some [44]) = comma at h
  generalize (if comma = true then digitsAt t.dec (i + (digitsAt t.dec i).length + 1) else digitsAt t.dec i) = hi' at h
  have hb : i ≤ if comma = true then i + (digitsAt t.dec i).length + 1 + hi'.length else i + (digitsAt t.dec i).length := by
    split <;> omega
  generalize (if comma = true then i + (digitsAt t.dec i).length + 1 + hi'.length
    else i + (digitsAt t.dec i).length) = b at h hb
  split at h
  · cases h
  split at h
  · cases h; exact ⟨Nat.le_refl _, hi⟩
  split at h
  · cases h
  rename_i hl
  split at h
  · cases h
  split at h
  · cases h; exact ⟨by omega, hl⟩
  split at h
  · cases h
  split at h
  · cases h
  · cases h; exact ⟨by omega, hl⟩

theorem quantifier_law (E : Env) (sub : List Node) (x : Str) {s : St} {i : Nat} (h : At s.tk i) :
    obsS (quantifier E sub x s) = dropPos (quantSpec E sub x s i) := by
  unfold quantifier quantSpec
  rw [obsS_stell_ h, obsS_bind, quantBounds_law E x h]
  cases hq : boundsSpec E s.tk x i with
  | error e => rfl
  | ok p =>
    obtain ⟨r, j⟩ := p
    obtain ⟨_, hl⟩ := boundsSpec_ok h.1 hq
    have hJ := at_mv s hl
    cases r with
    | none => rfl
    | some b =>
      obtain ⟨mn, mx⟩ := b
      simp only [atPos, thenS_ok]
      have bad : ∀ msg : String, obsS ((do serr (lit msg) ((← stell) - i + x.length) : M St (List Node)) (s.mv j)) =
          dropPos (fail s (lit msg) ((i : Int) - x.length)) := by
        intro msg
        rw [obsS_stell_ hJ, obsS_serr hJ]
        simp only [fail, dropPos]
        congr 2
        show perr s.tk _ _ = _
        congr 1; omega
      have good : ∀ (item : List Node), obsS ((do
          let kind ← (do
            if ← smatch 63 then pure RepeatKind.min
            else if ← smatch 43 then pure RepeatKind.possessive
            else pure RepeatKind.max)
          pure (sub.dropLast ++ [.repeat_ kind mn mx item]) : M St (List Node)) (s.mv j)) =
          dropPos (
            let ends (k : RepeatKind) (j : Nat) : Seen (List Node × Nat) :=
              if lone s.tk.dec j then failEnd s else .ok ((sub.dropLast ++ [.repeat_ k mn mx item], j), s.mv j)
            if tokAt s.tk.dec j = some [63] then ends .min (j + 1)
            else if tokAt s.tk.dec j = some [43] then ends .possessive (j + 1)
            else ends .max j) := by
        intro item
        rw [obsS_bind, obsS_bind, obsS_smatch hJ, mv_dec]
        by_cases d1 : tokAt s.tk.dec j = some [63]
        · simp only [d1, if_true]
          by_cases l1 : lone s.tk.dec (j + 1)
          · simp only [l1, if_true]; rfl
          · simp only [l1, if_false]; rfl
        · simp only [d1, if_false, thenS_ok]
          rw [if_neg Bool.false_ne_true, obsS_bind, obsS_smatch hJ, mv_dec]
          by_cases d2 : tokAt s.tk.dec j = some [43]
          · simp only [d2, if_true]
            by_cases l1 : lone s.tk.dec (j + 1)
            · simp only [l1, if_true]; rfl
            · simp only [l1, if_false]; rfl
          · simp only [d2, if_false, thenS_ok, hl]
            rw [if_neg Bool.false_ne_true]; rfl
      unfold applyRepeat
      cases hg : sub.getLast? with
      | none => exact bad _
      | some n =>
        cases n with
        | at_ a => exact bad _
        | repeat_ k a b p => exact bad _
        | subpattern g a d p =>
          cases g with
          | some g => exact good _
          | none =>
            cases a with
            | succ a => exact good _
            | zero =>
              cases d with
              | succ d => exact good _
              | zero => exact good _
        | _ => exact good _

theorem quantSpec_ok {E : Env} {sub r : List Node} {x : Str} {s s' : St} {i j : Nat} (h : At s.tk i)
    (hq : quantSpec E sub x s i = .ok ((r, j), s')) : Adv s s' i j := by
  unfold quantSpec at hq
  cases hb : boundsSpec E s.tk x i with
  | error e => rw [hb] at hq; cases hq
  | ok p =>
    obtain ⟨b, k⟩ := p
    obtain ⟨h1, h2⟩ := boundsSpec_ok h.1 hb
    rw [hb] at hq
    rcases b with _ | ⟨mn, mx⟩ <;> simp only [fail, failEnd] at hq
    all_goals repeat' split at hq
    all_goals first
      | (cases hq; done)
      | (cases hq; exact ⟨by omega, by assumption, rfl⟩)

/-! ### What follows a `(` -/

/-- `checkgroupname` on a name that starts at `pos`. -/
def nameS (s : St) (name : Str) (pos : Int) : Seen Unit :=
  match nameCheck s.tk name pos with
  | .error e => .error (e, s.log)
  | .ok () => .ok ((), s)

theorem obsS_name {s : St} {j : Nat} (h : At s.tk j) (name : Str) (off pos : Int)
    (hp : (j : Int) - (name.length + off) = pos) :
    obsS (tkM (checkgroupname name off) s) = nameS s name pos := by
  rw [obsS_tkM, obs_checkgroupname h, hp]
  unfold nameS
  cases nameCheck s.tk name pos <;> rfl

/-- `getuntil(term, "group name")` from `i`: the name, and the state after its terminator. -/
def untilS (term : Nat) (s : St) (i : Nat) : Seen Str :=
  match untilSpec term (lit "group name") s.tk i with
  | .error e => .error (e, s.log)
  | .ok (name, _) => .ok (name, s.mv (i + name.length + 1))

theorem obsS_until {term : Nat} (ht : term ≠ 92) {s : St} {i : Nat} (h : At s.tk i) :
    obsS (tkM (getuntil term (lit "group name")) s) = untilS term s i := by
  rw [obsS_tkM, getuntil_at term _ ht h]
  unfold untilS
  cases hq : untilSpec term (lit "group name") s.tk i with
  | error e => rfl
  | ok p =>
    obtain ⟨name, t'⟩ := p
    obtain ⟨rfl, _, _, _⟩ := untilSpec_ok hq
    rfl

theorem untilS_ok {term : Nat} {s s' : St} {i : Nat} {name : Str} (h : untilS term s i = .ok (name, s')) :
    s' = s.mv (i + name.length + 1) ∧ ¬lone s.tk.dec (i + name.length + 1) := by
  unfold untilS at h
  cases hq : untilSpec term (lit "group name") s.tk i with
  | error e => rw [hq] at h; cases h
  | ok p =>
    obtain ⟨name', t'⟩ := p
    obtain ⟨_, hl, _, _⟩ := untilSpec_ok hq
    rw [hq] at h; cases h
    exact ⟨rfl, hl⟩

/-- `state.checklookbehindgroup(gid, source)` at `i`. -/
def lookS (s : St) (gid : Nat) (i : Nat) : Seen Unit :=
  match s.gs.lookbehindgroups with
  | none => .ok ((), s)
  | some lb =>
    if checkgroup s.gs gid = false then fail s (lit "cannot refer to an open group") i
    else if lb ≤ gid then fail s (lit "cannot refer to group defined in the same lookbehind subpattern") i
    else .ok ((), s)

theorem obsS_look {s : St} {i : Nat} (h : At s.tk i) (gs : GS) (hg : gs = s.gs) (gid : Nat) :
    obsS (tkM (checklookbehindgroup gs gid) s) = lookS s gid i := by
  subst hg
  have hb := lookbehindLaw_proven s.gs gid s.tk i h
  rw [obsS_tkM]
  unfold lookS
  cases h1 : s.gs.lookbehindgroups with
  | none => rw [hb.1 h1]; rfl
  | some lb =>
    by_cases h2 : checkgroup s.gs gid = false
    · rw [(hb.2 lb h1).1 h2]; simp only [h2, if_true]; rfl
    · have h2' : checkgroup s.gs gid = true := by simpa using h2
      by_cases h3 : lb ≤ gid
      · rw [(hb.2 lb h1).2.1 h2' h3]; simp only [h2, h3, if_true, if_false]; rfl
      · rw [(hb.2 lb h1).2.2 h2' (Nat.not_le.1 h3)]; simp only [h2, h3, if_false]; rfl

theorem lookS_ok {s s' : St} {gid i : Nat} {u : Unit} (h : lookS s gid i = .ok (u, s')) : s' = s := by
  unfold lookS at h
  simp only [fail] at h
  repeat' split at h
  all_goals cases h
  all_goals rfl

/-- `(?P...`, reading on from `i`. -/
def headPSpec (s : St) (i : Nat) : Seen (Head × Nat) :=
  if tokAt s.tk.dec i = some [60] then
    if lone s.tk.dec (i + 1) then failEnd s
    else thenS (untilS 62 s (i + 1)) fun name s =>
      thenS (nameS s name (i + 1 : Nat)) fun _ s =>
      .ok ((.group true false (some name) 0 0, i + 1 + name.length + 1), s)
  else if tokAt s.tk.dec i = some [61] then
    if lone s.tk.dec (i + 1) then failEnd s
    else thenS (untilS 41 s (i + 1)) fun name s =>
      thenS (nameS s name (i + 1 : Nat)) fun _ s =>
      match s.gs.groupdict.lookup name with
      | none => fail s (lit "unknown group name " ++ unicodeRepr name) (i + 1 : Nat)
      | some gid =>
        if checkgroup s.gs gid = false then fail s (lit "cannot refer to an open group") (i + 1 : Nat)
        else thenS (lookS s gid (i + 1 + name.length + 1)) fun _ s =>
          .ok ((.item (.groupref gid), i + 1 + name.length + 1), s)
  else match tokAt s.tk.dec i with
    | none => fail s (lit "unexpected end of pattern") i
    | some x =>
      if lone s.tk.dec (i + x.length) then failEnd s
      else fail s (lit "unknown extension ?P" ++ x) ((i : Int) - 2)

theorem headP_law {s : St} {i : Nat} (h : At s.tk i) : obsS (headP s) = dropPos (headPSpec s i) := by
  unfold headP headPSpec
  rw [obsS_bind, obsS_smatch h]
  have epos : ∀ n : Nat, ((i + 1 + n + 1 : Nat) : Int) - ((n : Int) + 1) = (i + 1 : Nat) := by intro n; omega
  by_cases c1 : tokAt s.tk.dec i = some [60]
  · simp only [c1, if_true]
    by_cases l1 : lone s.tk.dec (i + 1)
    · simp only [l1, if_true]; rfl
    have h1 := at_mv s l1
    simp only [l1, if_false, thenS_ok]
    rw [if_pos trivial, obsS_bind, obsS_until (by decide) h1]
    have : untilS 62 (s.mv (i + 1)) (i + 1) = untilS 62 s (i + 1) := rfl
    rw [this]
    cases hq : untilS 62 s (i + 1) with
    | error e => rfl
    | ok p =>
      obtain ⟨name, s'⟩ := p
      obtain ⟨rfl, l2⟩ := untilS_ok hq
      simp only [thenS_ok]
      rw [obsS_bind, obsS_name (at_mv s l2) name 1 _ (epos _)]
      cases nameS (s.mv (i + 1 + name.length + 1)) name (i + 1 : Nat) <;> rfl
  simp only [c1, if_false, thenS_ok]
  rw [if_neg (by simp), obsS_bind, obsS_smatch h]
  by_cases c2 : tokAt s.tk.dec i = some [61]
  · simp only [c2, if_true]
    by_cases l1 : lone s.tk.dec (i + 1)
    · simp only [l1, if_true]; rfl
    have h1 := at_mv s l1
    simp only [l1, if_false, thenS_ok]
    rw [if_pos trivial, obsS_bind, obsS_until (by decide) h1]
    have : untilS 41 (s.mv (i + 1)) (i + 1) = untilS 41 s (i + 1) := rfl
    rw [this]
    cases hq : untilS 41 s (i + 1) with
    | error e => rfl
    | ok p =>
      obtain ⟨name, s'⟩ := p
      obtain ⟨rfl, l2⟩ := untilS_ok hq
      have h2 := at_mv s l2
      simp only [thenS_ok]
      rw [obsS_bind, obsS_name h2 name 1 _ (epos _)]
      unfold nameS
      cases nameCheck (s.mv (i + 1 + name.length + 1)).tk name (i + 1 : Nat) with
      | error e => rfl
      | ok u =>
        simp only [thenS_ok]
        rw [obsS_bind, obsS_get, thenS_ok]
        cases (s.mv (i + 1 + name.length + 1)).gs.groupdict.lookup name with
        | none =>
          simp only
          rw [obsS_serr h2, epos]; rfl
        | some gid =>
          simp only
          rw [obsS_ite]
          by_cases c3 : checkgroup (s.mv (i + 1 + name.length + 1)).gs gid = false
          · rw [if_pos (by simpa using c3), if_pos c3, obsS_serr h2, epos]; rfl
          · rw [if_neg (by simpa using c3), if_neg c3, obsS_bind, obsS_look h2 _ rfl]
            cases lookS (s.mv (i + 1 + name.length + 1)) gid (i + 1 + name.length + 1) <;> rfl
  simp only [c2, if_false, thenS_ok]
  rw [if_neg (by simp), obsS_bind, obsS_sget h]
  cases hx : tokAt s.tk.dec i with
  | none =>
    simp only [tokEnd_none hx, h.1, if_false, thenS_ok, mv_self h]
    rw [obsS_serr h, Int.sub_zero]; rfl
  | some x =>
    obtain ⟨he, hlt, hin⟩ := tokEnd_lt hx
    rw [he]
    by_cases hl : lone s.tk.dec (i + x.length)
    · simp only [hl, if_true]; rfl
    simp only [hl, if_false, thenS_ok]
    rw [obsS_serr (at_mv s hl)]
    simp only [fail, dropPos]
    congr 2
    show perr s.tk _ _ = _
    congr 1; omega

theorem headPSpec_ok {s s' : St} {i j : Nat} {r : Head} (hq : headPSpec s i = .ok ((r, j), s')) :
    Adv s s' i j := by
  unfold headPSpec at hq
  have nm : ∀ {s s' : St} {n : Str} {p : Int} {u : Unit}, nameS s n p = .ok (u, s') → s' = s := by
    intro s s' n p u h; unfold nameS at h; split at h <;> cases h; rfl
  split at hq
  · split at hq
    · cases hq
    · cases h1 : untilS 62 s (i + 1) with
      | error e => rw [h1] at hq; cases hq
      | ok p =>
        obtain ⟨name, s1⟩ := p
        obtain ⟨rfl, l2⟩ := untilS_ok h1
        rw [h1] at hq
        simp only [thenS_ok] at hq
        cases h2 : nameS (s.mv (i + 1 + name.length + 1)) name (i + 1 : Nat) with
        | error e => rw [h2] at hq; cases hq
        | ok p =>
          obtain ⟨u, s2⟩ := p
          have := nm h2; subst this
          rw [h2] at hq; cases hq
          exact ⟨by omega, l2, rfl⟩
  · split at hq
    · split at hq
      · cases hq
      · cases h1 : untilS 41 s (i + 1) with
        | error e => rw [h1] at hq; cases hq
        | ok p =>
          obtain ⟨name, s1⟩ := p
          obtain ⟨rfl, l2⟩ := untilS_ok h1
          rw [h1] at hq
          simp only [thenS_ok] at hq
          cases h2 : nameS (s.mv (i + 1 + name.length + 1)) name (i + 1 : Nat) with
          | error e => rw [h2] at hq; cases hq
          | ok p =>
            obtain ⟨u, s2⟩ := p
            have := nm h2; subst this
            rw [h2] at hq
            simp only [thenS_ok] at hq
            split at hq
            · cases hq
            · split at hq
              · cases hq
              · rename_i gid _ _
                cases h3 : lookS (s.mv (i + 1 + name.length + 1)) gid (i + 1 + name.length + 1) with
                | error e => rw [h3] at hq; cases hq
                | ok p =>
                  obtain ⟨u, s3⟩ := p
                  have := lookS_ok h3; subst this
                  rw [h3] at hq; cases hq
                  exact ⟨by omega, l2, rfl⟩
    · split at hq
      · cases hq
      · split at hq <;> cases hq

/-- `s` with another `State`. -/
def St.wg (s : St) (g : GS) : St := { s with gs := g }

/-- The state in a lookbehind: the groups from `state.groups` on are its own, unless an outer lookbehind
says so already. -/
def lookbehindOn (s : St) : St :=
  if s.gs.lookbehindgroups = none then s.wg { s.gs with lookbehindgroups := some s.gs.groups } else s

/-- `(?=`, `(?!` and `(?<`, `x` being the character, reading on from `i`. -/
def lookSpec (x : Str) (s : St) (i : Nat) : Seen (Head × Nat) :=
  if x = [60] then
    match tokAt s.tk.dec i with
    | none => fail s (lit "unexpected end of pattern") i
    | some y =>
      if lone s.tk.dec (i + y.length) then failEnd s
      else if y = [61] ∨ y = [33] then
        .ok ((.look (y = [33]) (-1) (s.gs.lookbehindgroups = none), i + y.length), lookbehindOn (s.mv (i + y.length)))
      else fail s (lit "unknown extension ?<" ++ y) ((i : Int) - 2)
  else .ok ((.look (x = [33]) 1 false, i), s)

theorem headLook_law (x : Str) {s : St} {i : Nat} (h : At s.tk i) :
    obsS (headLook x s) = dropPos (lookSpec x s i) := by
  unfold headLook lookSpec
  rw [obsS_ite]
  by_cases c1 : x = [60]
  rotate_left
  · rw [if_neg c1, if_neg c1]; rfl
  rw [if_pos c1, if_pos c1, obsS_bind, obsS_sget h]
  cases hx : tokAt s.tk.dec i with
  | none =>
    simp only [tokEnd_none hx, h.1, if_false, thenS_ok, mv_self h]
    rw [obsS_serr h, Int.sub_zero]; rfl
  | some y =>
    obtain ⟨he, hlt, hin⟩ := tokEnd_lt hx
    rw [he]
    by_cases hl : lone s.tk.dec (i + y.length)
    · simp only [hl, if_true]; rfl
    simp only [hl, if_false, thenS_ok]
    rw [obsS_ite]
    by_cases c2 : y = [61] ∨ y = [33]
    · rw [if_neg (not_not_intro c2), if_pos c2]; rfl
    · rw [if_pos c2, if_neg c2, obsS_serr (at_mv s hl)]
      simp only [fail, dropPos]
      congr 2
      show perr s.tk _ _ = _
      congr 1; omega

theorem lookSpec_ok {x : Str} {s s' : St} {i j : Nat} {r : Head} (h : At s.tk i)
    (hq : lookSpec x s i = .ok ((r, j), s')) : Adv s s' i j := by
  unfold lookSpec at hq
  split at hq
  · split at hq
    · cases hq
    · split at hq
      · cases hq
      · rename_i hl
        split at hq
        · cases hq
          refine ⟨by omega, hl, ?_⟩
          unfold lookbehindOn; split <;> rfl
        · cases hq
  · cases hq; exact Adv.refl h

/-- The first place where a conditional names a group is kept, for the check at the end of `parse`. -/
def notePos (s : St) (g : Nat) (pos : Int) : St :=
  if (s.gs.grouprefpos.lookup g).isSome then s
  else s.wg { s.gs with grouprefpos := s.gs.grouprefpos ++ [(g, pos)] }

/-- `(?(`, reading on from `i`: the condition, a group's number or name. -/
def condSpec (E : Env) (s : St) (i : Nat) : Seen (Head × Nat) :=
  thenS (untilS 41 s i) fun name s =>
  thenS (if name.all isDigit then
      match intDec E.maxDigits name with
      | .error e => .error (e, s.log)
      | .ok g =>
        if g = 0 then fail s (lit "bad group number") i
        else if g ≥ MAXGROUPS then fail s (lit "invalid group reference " ++ dec g) i
        else .ok (g, notePos s g i)
    else thenS (nameS s name i) fun _ s =>
      match s.gs.groupdict.lookup name with
      | none => fail s (lit "unknown group name " ++ unicodeRepr name) i
      | some g => .ok (g, s)) fun g s =>
  thenS (lookS s g (i + name.length + 1)) fun _ s => .ok ((.cond g, i + name.length + 1), s)

theorem headCond_law (E : Env) {s : St} {i : Nat} (h : At s.tk i) :
    obsS (headCond E s) = dropPos (condSpec E s i) := by
  unfold headCond condSpec
  have epos : ∀ n : Nat, ((i + n + 1 : Nat) : Int) - ((n : Int) + 1) = i := by intro n; omega
  rw [obsS_bind, obsS_until (by decide) h]
  cases hq : untilS 41 s i with
  | error e => rfl
  | ok p =>
    obtain ⟨name, s'⟩ := p
    obtain ⟨rfl, l2⟩ := untilS_ok hq
    have hne : name ≠ [] := by
      unfold untilS at hq
      cases hu : untilSpec 41 (lit "group name") s.tk i with
      | error e => rw [hu] at hq; cases hq
      | ok p =>
        obtain ⟨n', t'⟩ := p
        rw [hu] at hq
        have := (untilSpec_ok hu).2.2.1
        cases hq; exact this
    have h2 := at_mv s l2
    simp only [thenS_ok]
    generalize hw : s.mv (i + name.length + 1) = w at h2
    have fin : ∀ (g : Nat) (w' : St), At w'.tk (i + name.length + 1) →
        obsS ((do tkM (checklookbehindgroup (← M.get).gs g); pure (.cond g) : M St Head) w') =
          dropPos (thenS (lookS w' g (i + name.length + 1)) fun _ s => .ok ((.cond g, i + name.length + 1), s)) := by
      intro g w' hw'
      rw [obsS_bind, obsS_get, thenS_ok, obsS_bind, obsS_look hw' _ rfl]
      cases lookS w' g (i + name.length + 1) <;> rfl
    rw [obsS_bind, obsS_ite]
    by_cases hd : name.all isDigit = true
    · rw [if_neg (by simp [hd, hne]), if_pos hd, obsS_bind, obsS_lift]
      cases intDec E.maxDigits name with
      | error e => rfl
      | ok g =>
        simp only [thenS_ok]
        rw [obsS_ite]
        by_cases d1 : g = 0
        · rw [if_pos d1, if_pos d1, obsS_serr h2, epos]; rfl
        rw [if_neg d1, if_neg d1, obsS_ite]
        by_cases d2 : g ≥ MAXGROUPS
        · rw [if_pos d2, if_pos d2, obsS_serr h2, epos]; rfl
        rw [if_neg d2, if_neg d2, obsS_stell_ h2, obsS_bind]
        have : obsS ((M.modify fun s : St =>
            if (s.gs.grouprefpos.lookup g).isSome then s
            else { s with gs := { s.gs with
              grouprefpos := s.gs.grouprefpos ++ [(g, ((i + name.length + 1 : Nat) : Int) - name.length - 1)] } }) w) =
            .ok ((), notePos w g i) := by
          have e : ((i + name.length + 1 : Nat) : Int) - name.length - 1 = i := by omega
          rw [e]; rfl
        rw [this]
        simp only [thenS_ok, obsS_pure]
        exact fin g (notePos w g i) (by unfold notePos; split <;> exact h2)
    · rw [if_pos (by simp [hd]), if_neg hd, obsS_bind, obsS_name h2 name 1 _ (epos _)]
      unfold nameS
      cases nameCheck w.tk name i with
      | error e => rfl
      | ok u =>
        simp only [thenS_ok]
        rw [obsS_bind, obsS_get, thenS_ok]
        cases w.gs.groupdict.lookup name with
        | none =>
          simp only
          rw [obsS_serr h2, epos]; rfl
        | some g => exact fin g w h2

theorem condSpec_ok {E : Env} {s s' : St} {i j : Nat} {r : Head}
    (hq : condSpec E s i = .ok ((r, j), s')) : Adv s s' i j := by
  unfold condSpec at hq
  cases h1 : untilS 41 s i with
  | error e => rw [h1] at hq; cases hq
  | ok p =>
    obtain ⟨name, s1⟩ := p
    obtain ⟨rfl, l2⟩ := untilS_ok h1
    rw [h1] at hq
    simp only [thenS_ok] at hq
    have fin : ∀ {g : Nat} {w : St}, w.tk = (s.mv (i + name.length + 1)).tk →
        thenS (lookS w g (i + name.length + 1)) (fun _ s => .ok ((Head.cond g, i + name.length + 1), s)) =
          .ok ((r, j), s') → Adv s s' i j := by
      intro g w hw h
      cases h3 : lookS w g (i + name.length + 1) with
      | error e => rw [h3] at h; cases h
      | ok p =>
        obtain ⟨u, s3⟩ := p
        have := lookS_ok h3; subst this
        rw [h3] at h; cases h
        exact ⟨by omega, l2, hw⟩
    split at hq
    · split at hq
      · cases hq
      · split at hq
        · cases hq
        · split at hq
          · cases hq
          · exact fin (by unfold notePos; split <;> rfl) hq
    · unfold nameS at hq
      cases hnc : nameCheck (s.mv (i + name.length + 1)).tk name i with
      | error e => rw [hnc] at hq; cases hq
      | ok u =>
        rw [hnc] at hq
        simp only [thenS_ok] at hq
        split at hq
        · cases hq
        · exact fin rfl hq

/-- What stands after the `(` at `start`, reading on from `i`. -/
def headSpec (E : Env) (atStart : Bool) (start : Int) (s : St) (i : Nat) : Seen (Head × Nat) :=
  if tokAt s.tk.dec i ≠ some [63] then .ok ((.group true false none 0 0, i), s)
  else if lone s.tk.dec (i + 1) then failEnd s
  else match tokAt s.tk.dec (i + 1) with
    | none => fail s (lit "unexpected end of pattern") (i + 1 : Nat)
    | some x =>
      let j := i + 1 + x.length
      if lone s.tk.dec j then failEnd s
      else if x = [80] then headPSpec (s.mv j) j
      else if x = [58] then .ok ((.group false false none 0 0, j), s.mv j)
      else if x = [35] then
        thenS (skipTo 41 s j) fun r s =>
          if r.1 then .ok ((.nothing, r.2), s)
          else fail s (lit "missing ), unterminated comment") start
      else if x = [61] ∨ x = [33] ∨ x = [60] then lookSpec x (s.mv j) j
      else if x = [40] then condSpec E (s.mv j) j
      else if x = [62] then .ok ((.group false true none 0 0, j), s.mv j)
      else if (flagOf x).isSome ∨ x = [45] then
        match flagsSpec s.tk j (x.headD 0) with
        | .error e => .error (e, s.log)
        | .ok (.glob add k) =>
          if atStart then .ok ((.flags, k), (s.mv k).wg { s.gs with flags := s.gs.flags ||| add })
          else fail s (lit "global flags not at the start of the expression") start
        | .ok (.inner add del k) => .ok ((.group false false none add del, k), s.mv k)
      else fail s (lit "unknown extension ?" ++ x) i

theorem onSpec_le (t : Tk) : ∀ (rest : Str) (add c i a x j : Nat),
    onSpec t add c rest i = .ok (a, x, j) → i ≤ j := by
  intro rest
  induction rest with
  | nil =>
    intro add c i a x j h
    unfold onSpec at h
    simp only at h
    repeat' split at h
    all_goals cases h
  | cons y r ih =>
    intro add c i a x j h
    unfold onSpec at h
    simp only at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h; omega)
      | (have := ih _ _ _ _ _ _ h; omega)

theorem offSpec_le (t : Tk) : ∀ (rest : Str) (del c i a j : Nat), offSpec t del c rest i = .ok (a, j) → i ≤ j := by
  intro rest
  induction rest with
  | nil =>
    intro add c i a j h
    unfold offSpec at h
    simp only at h
    repeat' split at h
    all_goals cases h
  | cons y r ih =>
    intro add c i a j h
    unfold offSpec at h
    simp only at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h; omega)
      | (have := ih _ _ _ _ _ h; omega)

theorem offSpecTop_ok {t : Tk} {add i : Nat} {r : FlagR} (h : offSpecTop t add i = .ok r) :
    i ≤ r.pos ∧ ¬lone t.dec r.pos := by
  unfold offSpecTop at h
  obtain ⟨rest, hr⟩ : ∃ rest, t.dec.drop i = rest := ⟨_, rfl⟩
  rw [hr] at h
  cases rest with
  | nil => cases h
  | cons x r' =>
    simp only at h
    by_cases c1 : x = 92
    · rw [if_pos c1] at h
      by_cases c2 : r'.drop 1 = [92]
      · rw [if_pos c2] at h; cases h
      · rw [if_neg c2] at h; cases h
    rw [if_neg c1] at h
    by_cases c2 : r' = [92]
    · rw [if_pos c2] at h; cases h
    rw [if_neg c2] at h
    by_cases c3 : (flagBits.lookup x).isSome = true
    · rw [if_pos c3] at h
      cases hq : offSpec t 0 x r' (i + 1) with
      | error e => rw [hq] at h; cases h
      | ok p =>
        obtain ⟨del, j⟩ := p
        have h1 := offSpec_le t _ _ _ _ _ _ hq
        have h2 := offSpec_stop t _ _ _ _ _ _ (drop_succ hr) hq
        rw [hq] at h
        simp only at h
        split at h
        · cases h
        · cases h; exact ⟨by simp only [FlagR.pos]; omega, h2⟩
    · rw [if_neg c3] at h
      split at h <;> (rename_i hq; split at hq <;> cases hq)
      all_goals cases h

theorem flagsSpec_ok {t : Tk} {i c : Nat} {r : FlagR} (h : flagsSpec t i c = .ok r) :
    i ≤ r.pos ∧ ¬lone t.dec r.pos := by
  have hoff : flagsSpec t i c = if c = 45 then offSpecTop t 0 i
      else match onSpec t 0 c (t.dec.drop i) i with
        | .error e => .error e
        | .ok (add, x, j) =>
          if x = 41 then .ok (.glob add j) else if x = 45 then offSpecTop t add j else .ok (.inner add 0 j) := rfl
  rw [hoff] at h
  split at h
  · exact offSpecTop_ok h
  · cases hq : onSpec t 0 c (t.dec.drop i) i with
    | error e => rw [hq] at h; cases h
    | ok p =>
      obtain ⟨add, x, j⟩ := p
      have h1 := onSpec_le t _ _ _ _ _ _ _ hq
      have h2 := (onSpec_stop t _ _ _ _ _ _ _ rfl hq).1
      rw [hq] at h
      simp only at h
      split at h
      · cases h; exact ⟨h1, h2⟩
      · split at h
        · have := offSpecTop_ok h; exact ⟨by omega, this.2⟩
        · cases h; exact ⟨h1, h2⟩

theorem flagsSpec_stand (t : Tk) (k i c : Nat) : flagsSpec (stand t k) i c = flagsSpec t i c := by
  unfold flagsSpec
  simp only [offSpec_stand, onSpec_stand, perr_stand, badEnd_stand, dec_stand]

/-- `_parse_flags` in the state, with the warnings kept. -/
theorem obsS_flags {s : St} {i c : Nat} (h : At s.tk i) (hc : (flagBits.lookup c).isSome ∨ c = 45) :
    obsS (parseFlags [c] s) = match flagsSpec s.tk i c with
      | .error e => .error (e, s.log)
      | .ok (.glob add j) => .ok (none, (s.mv j).wg { s.gs with flags := s.gs.flags ||| add })
      | .ok (.inner add del j) => .ok (some (add, del), s.mv j) := by
  unfold parseFlags
  rw [obsS_bind, obsS_tkM, flagsBody_law h hc]
  cases flagsSpec s.tk i c with
  | error e => rfl
  | ok r =>
    cases r with
    | glob add j => rfl
    | inner add del j =>
      simp only [Except.map, liftT, thenS_ok, flagRes, FlagR.pos]
      rw [obsS_bind]
      simp only [M.modify_app, obsS, thenS_ok, M.pure_app, Nat.or_zero]
      rfl

theorem flag_char {x : Str} (h : (flagOf x).isSome ∨ x = [45]) :
    ∃ c, x = [c] ∧ ((flagBits.lookup c).isSome ∨ c = 45) := by
  rcases h with h | h
  · unfold flagOf at h
    split at h
    all_goals first
      | exact ⟨_, rfl, .inl (by decide)⟩
      | cases h
  · exact ⟨45, h, .inr rfl⟩

theorem groupHead_law (E : Env) (atStart : Bool) (start : Int) {s : St} {i : Nat} (h : At s.tk i) :
    obsS (groupHead E atStart start s) = dropPos (headSpec E atStart start s i) := by
  unfold groupHead headSpec
  rw [obsS_bind, obsS_smatch h]
  by_cases c1 : tokAt s.tk.dec i = some [63]
  rotate_left
  · simp only [c1, if_false, thenS_ok, ne_eq, not_false_eq_true, if_true]
    rw [if_pos (by simp)]; rfl
  simp only [c1, if_true, ne_eq, not_true_eq_false, if_false]
  by_cases l1 : lone s.tk.dec (i + 1)
  · simp only [l1, if_true]; rfl
  have h1 := at_mv s l1
  simp only [l1, if_false, thenS_ok]
  rw [if_neg (by simp), obsS_bind, obsS_sget h1, mv_dec]
  cases hx : tokAt s.tk.dec (i + 1) with
  | none =>
    simp only [tokEnd_none hx, l1, if_false, thenS_ok, mv_mv]
    rw [obsS_serr h1, Int.sub_zero]; rfl
  | some x =>
    obtain ⟨he, hlt, hin⟩ := tokEnd_lt hx
    rw [he]
    by_cases l2 : lone s.tk.dec (i + 1 + x.length)
    · simp only [l2, if_true]; rfl
    simp only [l2, if_false, thenS_ok, mv_mv]
    have h2 := at_mv s l2
    rw [obsS_ite]
    by_cases d1 : x = [80]
    · rw [if_pos d1, if_pos d1]; exact headP_law h2
    rw [if_neg d1, if_neg d1, obsS_ite]
    by_cases d2 : x = [58]
    · rw [if_pos d2, if_pos d2]; rfl
    rw [if_neg d2, if_neg d2, obsS_ite]
    by_cases d3 : x = [35]
    · rw [if_pos d3, if_pos d3, obsS_bind, obsS_loopFuel, thenS_ok, obsS_bind,
        comment_law start _ _ _ h2 (by omega)]
      have : skipTo 41 (s.mv (i + 1 + x.length)) (i + 1 + x.length) = skipTo 41 s (i + 1 + x.length) := rfl
      rw [this]
      cases skipTo 41 s (i + 1 + x.length) with
      | error e => rfl
      | ok p =>
        obtain ⟨⟨b, j⟩, s'⟩ := p
        cases b <;> rfl
    rw [if_neg d3, if_neg d3, obsS_ite]
    by_cases d4 : x = [61] ∨ x = [33] ∨ x = [60]
    · rw [if_pos d4, if_pos d4]; exact headLook_law x h2
    rw [if_neg d4, if_neg d4, obsS_ite]
    by_cases d5 : x = [40]
    · rw [if_pos d5, if_pos d5]; exact headCond_law E h2
    rw [if_neg d5, if_neg d5, obsS_ite]
    by_cases d6 : x = [62]
    · rw [if_pos d6, if_pos d6]; rfl
    rw [if_neg d6, if_neg d6, obsS_ite]
    by_cases d7 : (flagOf x).isSome ∨ x = [45]
    · rw [if_pos d7, if_pos d7]
      obtain ⟨c, rfl, hc⟩ := flag_char d7
      rw [obsS_bind, obsS_flags h2 hc]
      have : flagsSpec (s.mv (i + 1 + ([c] : Str).length)).tk (i + 1 + ([c] : Str).length) c =
          flagsSpec s.tk (i + 1 + ([c] : Str).length) c := flagsSpec_stand _ _ _ _
      rw [this]
      simp only [List.headD_cons]
      cases hq : flagsSpec s.tk (i + 1 + ([c] : Str).length) c with
      | error e => rfl
      | ok r =>
        cases r with
        | inner add del j => rfl
        | glob add j =>
          have hl := (flagsSpec_ok hq).2
          have h3 : At ((s.mv j).wg { s.gs with flags := s.gs.flags ||| add }).tk j := at_mv s hl
          simp only [thenS_ok]
          cases atStart with
          | true => rfl
          | false =>
            refine (obsS_stell_ h3 fun p => serr _ (p - start)).trans ?_
            rw [obsS_serr h3]
            simp only [fail, dropPos, Bool.false_eq_true, if_false]
            congr 2
            show perr s.tk _ _ = _
            congr 1; omega
    · rw [if_neg d7, if_neg d7, obsS_serr h2]
      simp only [fail, dropPos]
      congr 2
      show perr s.tk _ _ = _
      congr 1; omega

theorem headSpec_ok {E : Env} {b : Bool} {start : Int} {s s' : St} {i j : Nat} {r : Head} (h : At s.tk i)
    (hq : headSpec E b start s i = .ok ((r, j), s')) : Adv s s' i j := by
  unfold headSpec at hq
  by_cases c1 : tokAt s.tk.dec i = some [63]
  rotate_left
  · rw [if_pos c1] at hq; cases hq; exact Adv.refl h
  rw [if_neg (not_not_intro c1)] at hq
  by_cases l1 : lone s.tk.dec (i + 1)
  · rw [if_pos l1] at hq; cases hq
  rw [if_neg l1] at hq
  cases hx : tokAt s.tk.dec (i + 1) with
  | none => rw [hx] at hq; cases hq
  | some x =>
  rw [hx] at hq
  dsimp only at hq
  by_cases l2 : lone s.tk.dec (i + 1 + x.length)
  · rw [if_pos l2] at hq; cases hq
  rw [if_neg l2] at hq
  have h2 := at_mv s l2
  have a1 : Adv s (s.mv (i + 1 + x.length)) i (i + 1 + x.length) := ⟨by omega, l2, rfl⟩
  by_cases d1 : x = [80]
  · rw [if_pos d1] at hq; exact a1.trans (headPSpec_ok hq)
  rw [if_neg d1] at hq
  by_cases d2 : x = [58]
  · rw [if_pos d2] at hq; cases hq; exact a1
  rw [if_neg d2] at hq
  by_cases d3 : x = [35]
  · rw [if_pos d3] at hq
    cases hk : skipTo 41 s (i + 1 + x.length) with
    | error e => rw [hk] at hq; cases hq
    | ok p =>
      obtain ⟨⟨b', j'⟩, s1⟩ := p
      obtain ⟨k1, k2, rfl⟩ := skipTo_ok hk
      rw [hk] at hq
      cases b' with
      | false => cases hq
      | true => cases hq; exact ⟨by omega, k2, rfl⟩
  rw [if_neg d3] at hq
  by_cases d4 : x = [61] ∨ x = [33] ∨ x = [60]
  · rw [if_pos d4] at hq; exact a1.trans (lookSpec_ok h2 hq)
  rw [if_neg d4] at hq
  by_cases d5 : x = [40]
  · rw [if_pos d5] at hq; exact a1.trans (condSpec_ok hq)
  rw [if_neg d5] at hq
  by_cases d6 : x = [62]
  · rw [if_pos d6] at hq; cases hq; exact a1
  rw [if_neg d6] at hq
  by_cases d7 : (flagOf x).isSome ∨ x = [45]
  · rw [if_pos d7] at hq
    cases hf : flagsSpec s.tk (i + 1 + x.length) (x.headD 0) with
    | error e => rw [hf] at hq; cases hq
    | ok r' =>
      obtain ⟨f1, f2⟩ := flagsSpec_ok hf
      rw [hf] at hq
      cases r' with
      | inner add del k => cases hq; exact ⟨by simp only [FlagR.pos] at f1; omega, f2, rfl⟩
      | glob add k =>
        simp only at hq
        split at hq
        · cases hq; exact ⟨by simp only [FlagR.pos] at f1; omega, f2, rfl⟩
        · cases hq
  · rw [if_neg d7] at hq; cases hq

end PyLean.TextLibs.Re.Psr

import PyLean.TextLibs.PathNtSplit

/-! `ntpath.expandvars`, whole body: the scan of `sub(repl, path)` pinned clause by clause. -/

namespace PyLean.TextLibs.Path

open PyLean

set_option linter.unusedSimpArgs false

theorem pctParts_len (r : List Nat) : (pctParts r).2.length ≤ r.length := by
  unfold pctParts
  split
  · simp
  · simp only
    split <;> simp <;> omega

theorem braceParts_len (r : List Nat) : (braceParts r).2.length ≤ r.length := by
  unfold braceParts
  simp only
  split <;> simp <;> omega

theorem map_ok {α β : Type} (x : Py α) (f : α → β) (y : β) (h : x.map f = .ok y) :
    ∃ a, x = .ok a ∧ f a = y := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, by simpa [Except.map] using h⟩

theorem varTok_len (look : List Nat → Py (Option (List Nat))) (c : Nat) (r rep rest : List Nat)
    (h : varTok look c r = .ok (rep, rest)) : rest.length ≤ r.length := by
  unfold varTok at h
  split at h
  · simp only at h
    split at h <;> (simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨_, rfl⟩ := h; simp; try omega)
  · split at h
    · have := pctParts_len r
      dsimp only at h
      split at h
      · simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨_, rfl⟩ := h; exact this
      · split at h
        · simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨_, rfl⟩ := h; exact this
        · obtain ⟨_, _, h2⟩ := map_ok _ _ _ h
          simp only [Prod.mk.injEq] at h2; obtain ⟨_, rfl⟩ := h2; exact this
    · split at h
      · split at h
        · simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨_, rfl⟩ := h; simp
        · split at h
          · obtain ⟨_, _, h2⟩ := map_ok _ _ _ h
            simp only [Prod.mk.injEq] at h2; obtain ⟨_, rfl⟩ := h2; simp
          · split at h
            · have := braceParts_len r
              dsimp only at h
              split at h
              · simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨_, rfl⟩ := h; exact this
              · obtain ⟨_, _, h2⟩ := map_ok _ _ _ h
                simp only [Prod.mk.injEq] at h2; obtain ⟨_, rfl⟩ := h2; exact this
            · simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨_, rfl⟩ := h; simp
      · simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨_, rfl⟩ := h; simp

theorem varScan_fuel (look : List Nat → Py (Option (List Nat))) :
    ∀ n m (s : List Nat), s.length < n → s.length < m → varScan look n s = varScan look m s
  | 0, _, s, h, _ => absurd h (by omega)
  | _, 0, s, _, h => absurd h (by omega)
  | n + 1, m + 1, [], _, _ => rfl
  | n + 1, m + 1, c :: r, h1, h2 => by
    simp only [varScan]
    cases ht : varTok look c r with
    | error e => rfl
    | ok p =>
      obtain ⟨rep, rest⟩ := p
      have := varTok_len look c r rep rest ht
      simp only [List.length_cons] at h1 h2
      dsimp only
      rw [varScan_fuel look n m rest (by omega) (by omega)]

/-- `sub(repl, s)` with `_varpattern` and the lookup `look`. -/
def varExpand (look : List Nat → Py (Option (List Nat))) (s : List Nat) : Py (List Nat) :=
  varScan look (s.length + 1) s

theorem varExpand_cons (look : List Nat → Py (Option (List Nat))) (c : Nat) (r : List Nat) :
    varExpand look (c :: r) =
      (varTok look c r).bind fun p => (varExpand look p.2).map (p.1 ++ ·) := by
  unfold varExpand
  simp only [List.length_cons, varScan]
  cases ht : varTok look c r with
  | error e => rfl
  | ok p =>
    obtain ⟨rep, rest⟩ := p
    have := varTok_len look c r rep rest ht
    simp only [Except.bind]
    rw [varScan_fuel look (r.length + 1) (rest.length + 1) rest (by omega) (by omega)]
    cases varScan look (rest.length + 1) rest <;> rfl

theorem varLook_eq (look : List Nat → Py (Option (List Nat))) (n m0 : List Nat) :
    varLook look n m0 = (look n).map (·.getD m0) := by
  unfold varLook
  cases look n with
  | error e => rfl
  | ok x => cases x <;> rfl

theorem tw_stop (p : Nat → Bool) (q : List Nat) (x : Nat) (r : List Nat)
    (hq : ∀ c ∈ q, p c = true) (hx : p x = false) : (q ++ x :: r).takeWhile p = q := by
  rw [List.takeWhile_append_of_pos hq]
  simp [hx]

theorem tw_all (p : Nat → Bool) (q : List Nat) (hq : ∀ c ∈ q, p c = true) : q.takeWhile p = q := by
  simpa using List.takeWhile_append_of_pos (l₂ := []) hq

theorem ne_all (q : List Nat) (x : Nat) (h : x ∉ q) : ∀ c ∈ q, (c != x) = true := by
  intro c hc
  simp only [bne_iff_ne, ne_eq]
  intro e
  subst e
  exact h hc

theorem bind_map {α β γ : Type} (x : Py α) (f : α → β) (g : β → Py γ) :
    (x.map f).bind g = x.bind fun a => g (f a) := by
  cases x <;> rfl

/-- The scan of `expandvars`, `sub(repl, ·)` with `_varpattern`, for any lookup `look` (`none` is a
`KeyError`, an error is raised): copying, quoting and the three kinds of reference, each pinned
on what follows, with `L name m0` the value of `name`, or `m0` (the whole match) when it is unset.
Lookups happen from the left, each before the rest is scanned, so the first error raised wins. -/
def NtVarScanSpec : Prop :=
  ∀ look : List Nat → Py (Option (List Nat)),
    let E := varExpand look
    let L (name m0 : List Nat) : Py (List Nat) := (look name).map (·.getD m0)
    E [] = .ok [] ∧
    (∀ c r, c ≠ 39 → c ≠ 37 → c ≠ 36 → E (c :: r) = (E r).map (c :: ·)) ∧
    (∀ q r, 39 ∉ q → E (39 :: q ++ 39 :: r) = (E r).map ((39 :: q ++ [39]) ++ ·)) ∧
    (∀ q, 39 ∉ q → E (39 :: q) = .ok (39 :: q)) ∧
    (∀ r, E (37 :: 37 :: r) = (E r).map (37 :: ·)) ∧
    (∀ q r, 37 ∉ q → q ≠ [] →
      E (37 :: q ++ 37 :: r) = (L q (37 :: q ++ [37])).bind fun x => (E r).map (x ++ ·)) ∧
    (∀ q, 37 ∉ q → E (37 :: q) = .ok (37 :: q)) ∧
    (∀ r, E (36 :: 36 :: r) = (E r).map (36 :: ·)) ∧
    (∀ g r, g ≠ [] → (∀ c ∈ g, isVarChar c = true) → (∀ c, r.head? = some c → isVarChar c = false) →
      E (36 :: g ++ r) = (L g (36 :: g)).bind fun x => (E r).map (x ++ ·)) ∧
    (∀ q r, 125 ∉ q →
      E (36 :: 123 :: q ++ 125 :: r) = (L q (36 :: 123 :: q ++ [125])).bind fun x => (E r).map (x ++ ·)) ∧
    (∀ q, 125 ∉ q → E (36 :: 123 :: q) = .ok (36 :: 123 :: q)) ∧
    (∀ d r, d ≠ 36 → d ≠ 123 → isVarChar d = false → E (36 :: d :: r) = (E (d :: r)).map (36 :: ·)) ∧
    E [36] = .ok [36]

theorem expand_nil (look : List Nat → Py (Option (List Nat))) : varExpand look [] = .ok [] := rfl

theorem ntVarScanSpec_proven : NtVarScanSpec := by
  intro look
  simp only
  refine ⟨rfl, ?c1, ?c2, ?c3, ?c4, ?c5, ?c6, ?c7, ?c8, ?c9, ?c10, ?c11, ?c12⟩
  case c1 =>
    intro c r h1 h2 h3
    rw [varExpand_cons]
    simp [varTok, h1, h2, h3, Except.bind]
    try (cases varExpand look r <;> rfl)
  case c2 =>
    intro q r hq
    rw [List.cons_append, varExpand_cons]
    have ht : (q ++ 39 :: r).takeWhile (· != 39) = q := tw_stop _ q 39 r (ne_all q 39 hq) (by decide)
    simp [varTok, ht, Except.bind]
    try (cases varExpand look r <;> rfl)
  case c3 =>
    intro q hq
    rw [varExpand_cons]
    have ht : q.takeWhile (· != 39) = q := tw_all _ q (ne_all q 39 hq)
    simp [varTok, ht, Except.bind, expand_nil, Except.map]
  case c4 =>
    intro r
    rw [varExpand_cons]
    simp [varTok, pctParts, Except.bind]
    try (cases varExpand look r <;> rfl)
  case c5 =>
    intro q r hq hne
    rw [List.cons_append, varExpand_cons]
    obtain ⟨q0, qs, rfl⟩ : ∃ q0 qs, q = q0 :: qs := by
      cases q with
      | nil => exact absurd rfl hne
      | cons a b => exact ⟨a, b, rfl⟩
    have hq0 : q0 ≠ 37 := fun h => hq (by simp [h])
    have ht : (q0 :: qs ++ 37 :: r).takeWhile (· != 37) = q0 :: qs :=
      tw_stop _ (q0 :: qs) 37 r (ne_all _ 37 hq) (by decide)
    have hp : pctParts (q0 :: (qs ++ 37 :: r)) = (q0 :: qs ++ [37], r) := by
      unfold pctParts
      simp only [List.head?_cons, beq_iff_eq, Option.some.injEq, hq0, if_false]
      rw [show q0 :: (qs ++ 37 :: r) = q0 :: qs ++ 37 :: r from rfl, ht]
      simp
    simp only [List.cons_append] at hp ⊢
    have hl : (q0 :: (qs ++ [37])).getLast? = some 37 := by rw [← List.cons_append, List.getLast?_append]; simp
    have hd : (q0 :: (qs ++ [37])).dropLast = q0 :: qs := by
      rw [← List.cons_append, List.dropLast_concat]
    simp only [varTok, hp, varLook_eq]
    simp [hl, hd, Except.bind]
    cases look (q0 :: qs) <;> rfl
  case c6 =>
    intro q hq
    rw [varExpand_cons]
    have ht : q.takeWhile (· != 37) = q := tw_all _ q (ne_all q 37 hq)
    cases q with
    | nil => simp [varTok, pctParts, Except.bind, expand_nil, Except.map]
    | cons q0 qs =>
      have hq0 : q0 ≠ 37 := fun h => hq (by simp [h])
      have hp : pctParts (q0 :: qs) = (q0 :: qs, []) := by
        unfold pctParts
        simp only [List.head?_cons, beq_iff_eq, Option.some.injEq, hq0, if_false]
        rw [ht]
        simp
      have hl : (q0 :: qs).getLast? ≠ some 37 := by
        intro h
        exact hq (List.mem_of_getLast? h)
      have hne : (q0 :: qs == [37]) = false := by simp [hq0]
      simp only [varTok, hp, hne]
      simp [hl, Except.bind, expand_nil, Except.map]
  case c7 =>
    intro r
    rw [varExpand_cons]
    simp [varTok, Except.bind]
    try (cases varExpand look r <;> rfl)
  case c8 =>
    intro g r hne hg hr
    rw [List.cons_append, varExpand_cons]
    obtain ⟨g0, gs, rfl⟩ : ∃ g0 gs, g = g0 :: gs := by
      cases g with
      | nil => exact absurd rfl hne
      | cons a b => exact ⟨a, b, rfl⟩
    have h0 : isVarChar g0 = true := hg g0 (by simp)
    have hg36 : g0 ≠ 36 := by intro h; subst h; simp [isVarChar] at h0
    have htw : (g0 :: gs ++ r).takeWhile isVarChar = g0 :: gs := by
      rw [List.takeWhile_append_of_pos hg]
      cases r with
      | nil => simp
      | cons x t => simp [hr x rfl]
    simp only [List.cons_append] at htw ⊢
    simp only [varTok, List.head?_cons, beq_iff_eq, Option.some.injEq, hg36, if_false,
      Option.map_some, h0, if_true, htw, varLook_eq]
    have hd : (g0 :: (gs ++ r)).drop (g0 :: gs).length = r := by simp
    rw [hd]
    simp [bind_map, Except.bind]
    cases look (g0 :: gs) <;> rfl
  case c9 =>
    intro q r hq
    rw [List.cons_append, List.cons_append, varExpand_cons]
    have ht : (q ++ 125 :: r).takeWhile (· != 125) = q := tw_stop _ q 125 r (ne_all q 125 hq) (by decide)
    have hb : braceParts (123 :: (q ++ 125 :: r)) = (123 :: q ++ [125], r) := by
      unfold braceParts
      simp [ht]
    have hl : (123 :: (q ++ [125])).getLast? = some 125 := by rw [← List.cons_append, List.getLast?_append]; simp
    have hd : (List.drop 1 (123 :: (q ++ [125]))).dropLast = q := by simp
    simp only [varTok, hb, varLook_eq]
    simp [isVarChar, hl, hd, Except.bind]
    cases look q <;> rfl
  case c10 =>
    intro q hq
    rw [varExpand_cons]
    have ht : q.takeWhile (· != 125) = q := tw_all _ q (ne_all q 125 hq)
    have hb : braceParts (123 :: q) = (123 :: q, []) := by
      unfold braceParts
      simp [ht]
    have hl : (123 :: q).getLast? ≠ some 125 := by
      intro h
      rcases List.mem_cons.1 (List.mem_of_getLast? h) with h | h
      · cases h
      · exact hq h
    simp only [varTok, hb]
    simp [isVarChar, hl, Except.bind, expand_nil, Except.map]
  case c11 =>
    intro d r h1 h2 h3
    rw [varExpand_cons]
    simp [varTok, h1, h2, h3, Except.bind]
    try (cases varExpand look (d :: r) <;> rfl)
  case c12 =>
    rw [varExpand_cons]
    simp [varTok, Except.bind, expand_nil, Except.map]

/-- `ntpath.expandvars` on Linux: the error of `os.fspath`; the path itself, of its kind, when it
has neither `$` nor `%`; else the scan of `NtVarScanSpec` over it, kind kept, with the lookup of
`os.environb[name]` for `bytes` (the environment as it is) and `os.environ[name]` for `str`, which
encodes the name with UTF-8 and `surrogateescape` (an error, such as for a lone surrogate, is raised
rather than leaving the reference) and decodes the value the same way. -/
def NtExpandvarsSpec : Prop :=
  NtVarScanSpec ∧
  ∀ (o : NtOs) (a : PathArg),
    (∀ e, fspath a = .error e → expandvarsNt o a = .error e) ∧
    (∀ v, fspath a = .ok v → 36 ∉ v.s → 37 ∉ v.s → expandvarsNt o a = .ok v) ∧
    (∀ v, fspath a = .ok v → (36 ∈ v.s ∨ 37 ∈ v.s) →
      expandvarsNt o a = (varExpand (varLookup o v.isb) v.s).map (⟨v.isb, ·⟩)) ∧
    (∀ n, varLookup o true n = .ok (envData o n)) ∧
    (∀ n, varLookup o false n = (fsenc n).bind fun k =>
      match envData o k with
      | none => .ok none
      | some b => (fsdec b).map some)

theorem ntExpandvarsSpec_proven : NtExpandvarsSpec := by
  refine ⟨ntVarScanSpec_proven, fun o a => ⟨fun e h => ?_, fun v h h1 h2 => ?_, fun v h h1 => ?_,
    fun n => rfl, fun n => ?_⟩⟩
  · simp [expandvarsNt, h, bind, Except.bind]
  · have : (!v.s.contains 36 && !v.s.contains 37) = true := by simp [h1, h2]
    simp [expandvarsNt, h, bind, Except.bind, h1, h2, pure, Except.pure]
  · have : (!v.s.contains 36 && !v.s.contains 37) = false := by
      rcases h1 with h1 | h1 <;> simp [h1]
    simp only [expandvarsNt, h, bind, Except.bind, this, Bool.false_eq_true, if_false, varExpand]
    cases varScan (varLookup o v.isb) (v.s.length + 1) v.s <;> rfl
  · simp only [varLookup, Bool.false_eq_true, if_false, environGet, bind, Except.bind]
    cases fsenc n with
    | error e => rfl
    | ok k =>
      simp only
      cases envData o k with
      | none => rfl
      | some b => cases fsdec b <;> rfl

end PyLean.TextLibs.Path

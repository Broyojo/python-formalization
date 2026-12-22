import PyLean.TextLibs.ReSreObj

/-!
`pattern_repr` and `match_getitem` of `Modules/_sre/sre.c`, CPython 3.15.2: what each returns for
every input, stated without the order of the C code (the flag loop as a filter, the clipped index as
a range check).
-/

namespace PyLean.TextLibs.Re.Sre

open PyLean PyLean.TextLibs.Re

/-! ### `pattern_repr` -/

/-- Each step of the walk keeps the bit it looks at inside the mask, and clearing it loses nothing
else. -/
def good : Nat → List (String × Nat) → Bool
  | _, [] => true
  | c, x :: l => (c &&& x.2 == x.2) && (((c &&& (2 ^ 32 - 1 - x.2)) ||| x.2) == c) &&
      good (c &&& (2 ^ 32 - 1 - x.2)) l

/-- The mask left after clearing every bit of `l`. -/
def maskAfter : Nat → List (String × Nat) → Nat
  | c, [] => c
  | c, x :: l => maskAfter (c &&& (2 ^ 32 - 1 - x.2)) l

theorem fold_gen : ∀ (l : List (String × Nat)) (ns : List String) (X c : Nat), good c l = true →
    l.foldl (fun acc x =>
      if acc.2 &&& x.2 ≠ 0 then (acc.1 ++ [x.1], acc.2 &&& (2 ^ 32 - 1 - x.2)) else acc) (ns, X &&& c)
    = (ns ++ (l.filter (fun x => X &&& x.2 != 0)).map (·.1), X &&& maskAfter c l)
  | [], ns, X, c, _ => by simp [maskAfter]
  | x :: l, ns, X, c, h => by
    simp only [good, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have e1 : (X &&& c) &&& x.2 = X &&& x.2 := by rw [Nat.and_assoc, h1]
    simp only [List.foldl_cons, e1]
    by_cases hb : X &&& x.2 = 0
    · have : X &&& c = X &&& (c &&& (2 ^ 32 - 1 - x.2)) := by
        conv => lhs; rw [← h2]
        rw [Nat.and_or_distrib_left, hb, Nat.or_zero]
      simp only [hb, ne_eq, not_true_eq_false, ite_false]
      rw [this, fold_gen l ns X _ h3]
      simp [hb, maskAfter]
    · simp only [ne_eq, hb, not_false_eq_true, ite_true]
      rw [Nat.and_assoc, fold_gen l _ X _ h3]
      simp [hb, maskAfter]

/-- The flag loop names, in table order, every table flag set in `fl`, and leaves the other bits. -/
theorem flagItems_eq (fl : Nat) (h : fl < 2 ^ 32) :
    flagItems fl = ((flagNames.filter (fun x => fl &&& x.2 != 0)).map (·.1), fl &&& 4294966785) := by
  have e : fl = fl &&& (2 ^ 32 - 1) := by
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h]
  have hg : good (2 ^ 32 - 1) flagNames = true := by decide
  have hm : maskAfter (2 ^ 32 - 1) flagNames = 4294966785 := by decide
  unfold flagItems
  conv => lhs; rw [e]
  rw [fold_gen _ [] fl _ hg, hm]
  simp

/-- The items `repr` lists for the flags `fl`: the names of the table flags set (`re.IGNORECASE`
`2` through `re.ASCII` `256`, in that order), then the remaining bits (`~0x1fe`) in hex if any. -/
def reprItems (fl : Nat) : List String :=
  (flagNames.filter (fun x => fl &&& x.2 != 0)).map (·.1) ++
    (if fl &&& 4294966785 = 0 then [] else ["0x" ++ hexOf (fl &&& 4294966785)])

/-- **`repr` of a pattern** (`pattern_repr`, `Modules/_sre/sre.c:1520-1598`), for every pattern
object and every outcome of `repr(pattern)`: an error of `repr(pattern)` is the result; otherwise
the text is `re.compile(` and the first 200 characters of that `repr`, then, when any flag item is
left, `, ` and the items joined by `|`, then `)`. The flags are `flags` as a 32-bit unsigned
value, less `re.UNICODE` (`32`) for a `str` pattern whose flags hold `re.UNICODE` and neither
`re.LOCALE` (`4`) nor `re.ASCII` (`256`). -/
def PatternReprExact : Prop := ∀ (p : PatO) (rep : Py (List Nat)),
  patternRepr p rep = rep.bind fun r =>
    let fl := u32 p.flags
    let fl := if p.isbytes = 0 ∧ fl &&& 292 = 32 then fl &&& 4294967263 else fl
    .ok (asciiNats "re.compile(" ++ r.take 200 ++
      (if reprItems fl = [] then [] else asciiNats ", " ++ asciiNats (String.intercalate "|" (reprItems fl))) ++
      asciiNats ")")

theorem u32_lt (x : Int) : u32 x < 2 ^ 32 := by
  unfold u32
  have h1 := Int.emod_nonneg x (by decide : (2 ^ 32 : Int) ≠ 0)
  have h2 := Int.emod_lt_of_pos x (by decide : (0 : Int) < 2 ^ 32)
  omega

theorem patternReprExact_proven : PatternReprExact := by
  intro p rep
  have hlt : ∀ fl : Nat, fl < 2 ^ 32 → fl &&& 4294967263 < 2 ^ 32 := fun fl h =>
    Nat.lt_of_le_of_lt Nat.and_le_left h
  have key : ∀ fl : Nat, fl < 2 ^ 32 →
      (let (names, rest) := flagItems fl
       if rest ≠ 0 then names ++ ["0x" ++ hexOf rest] else names) = reprItems fl := by
    intro fl h
    rw [flagItems_eq fl h]
    unfold reprItems
    by_cases h0 : fl &&& 4294966785 = 0 <;> simp [h0]
  cases rep with
  | error e => rfl
  | ok r =>
    unfold patternRepr
    simp only [bind, Except.bind, pure, Except.pure]
    have e1 : (4 ||| 32 ||| 256 : Nat) = 292 := by decide
    have e2 : (2 : Nat) ^ 32 - 1 - 32 = 4294967263 := by decide
    simp only [e1, e2]
    generalize hF : (if p.isbytes = 0 ∧ u32 p.flags &&& 292 = 32 then u32 p.flags &&& 4294967263
      else u32 p.flags) = F
    have hF' : F < 2 ^ 32 := by
      rw [← hF]; split
      · exact hlt _ (u32_lt _)
      · exact u32_lt _
    have k := key F hF'
    simp only at k
    rw [k]
    by_cases hI : reprItems F = [] <;> simp [hI]

/-! ### `match_getitem` -/

/-- What a key names, as the documentation reads (`m[g]` is `m.group(g)`): an object with
`__index__` names the group of that number, whatever its size (its `__index__` errors are the
result); a `str` names the group of that name when the pattern has named groups (a name bound to an
`int` outside `Py_ssize_t` raises `OverflowError`); any other key names nothing, except that a key
the `groupindex` lookup raises on raises when the pattern has named groups. -/
def keyGroup (m : MObj) : GKey → Py (Option Int)
  | .index a => some <$> numberIndex a
  | .str s =>
    match m.pat.groupindex with
    | none => .ok none
    | some (_, items) =>
      match items.lookup s with
      | some v =>
        if v < PY_SSIZE_T_MIN ∨ v > PY_SSIZE_T_MAX then
          .error (.overflowError "Python int too large to convert to C ssize_t")
        else .ok (some v)
      | none => .ok none
  | .other => .ok none
  | .raises e => if m.pat.groupindex.isSome then .error e else .ok none

/-- **`m[key]`** (`match_getitem`, `Modules/_sre/sre.c:2439-2444`, with `match_getindex` and
`match_getslice`), for every match object and key: the group the key names when that group exists
(`0 ≤ i < groups + 1`; no negative indexing), as `match_getslice_by_index` gives it (`None` for a
group that did not take part); `IndexError('no such group')` when the key names no group or a
group out of range, however large the number; the key's own error otherwise. Hypothesis (type
invariant): the match has at most `PY_SSIZE_T_MAX` groups (`_sre.compile` allows at most
`SRE_MAXGROUPS`). -/
def MatchGetitemExact : Prop := ∀ (m : MObj) (k : GKey), (m.mark.length : Int) ≤ PY_SSIZE_T_MAX →
  matchGetitem m k = (keyGroup m k).bind fun g =>
    match g with
    | some i => if 0 ≤ i ∧ i < m.mark.length then getsliceByIndex m i.toNat
                else .error (.indexError "no such group")
    | none => .error (.indexError "no such group")

theorem matchGetitemExact_proven : MatchGetitemExact := by
  intro m k hlen
  unfold matchGetitem matchGetindexO
  cases k with
  | index a =>
    simp only [keyGroup, numberAsSsizeClip]
    cases h : numberIndex a with
    | error e => rfl
    | ok v =>
      simp only [bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
      unfold PY_SSIZE_T_MIN PY_SSIZE_T_MAX at *
      by_cases h1 : v < -2 ^ 63
      · simp only [h1, ite_true]
        have : ¬ (0 ≤ v ∧ v < m.mark.length) := by omega
        simp [this, throw, throwThe, MonadExceptOf.throw]
      · by_cases h2 : v > 2 ^ 63 - 1
        · simp only [h1, h2, ite_true, ite_false]
          have : ¬ (0 ≤ v ∧ v < m.mark.length) := by omega
          simp [this, throw, throwThe, MonadExceptOf.throw]
          have hl : (m.mark.length : Int) ≤ 9223372036854775807 := by omega
          simp [hl]
        · simp only [h1, h2, ite_false]
          by_cases h3 : 0 ≤ v ∧ v < m.mark.length
          · have : ¬ (v < 0 ∨ v ≥ m.mark.length) := by omega
            simp [h3, this]
          · have : (v < 0 ∨ v ≥ m.mark.length) := by omega
            simp [h3, this, throw, throwThe, MonadExceptOf.throw]
  | str s =>
    simp only [keyGroup]
    cases hg : m.pat.groupindex with
    | none => simp [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
    | some d =>
      obtain ⟨_, items⟩ := d
      simp only
      cases hl : items.lookup s with
      | none => simp [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
      | some v =>
        simp only [asSsize]
        by_cases ho : v < PY_SSIZE_T_MIN ∨ v > PY_SSIZE_T_MAX
        · simp [ho, bind, Except.bind]
        · simp only [ho, ite_false, bind, Except.bind, pure, Except.pure]
          by_cases h3 : 0 ≤ v ∧ v < m.mark.length
          · have : ¬ (v < 0 ∨ v ≥ m.mark.length) := by omega
            simp [h3, this]
          · have : (v < 0 ∨ v ≥ m.mark.length) := by omega
            simp [h3, this, throw, throwThe, MonadExceptOf.throw]
  | other =>
    simp only [keyGroup]
    cases hg : m.pat.groupindex <;>
      simp [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
  | raises e =>
    simp only [keyGroup]
    cases hg : m.pat.groupindex <;>
      simp [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

end PyLean.TextLibs.Re.Sre

import PyLean.CoreLibs.Misc.Getopt.Props

/-!
`gnu_getopt` with a leading `'-'` (return in order) against its default GNU mode.
-/

namespace PyLean.CoreLibs.Misc.Getopt

open PyLean

/-- The `(option, value)` entries of an options list. -/
def pairsOnly (l : List Opt) : List Opt :=
  l.filter (fun o => match o with
    | .pair _ _ => true
    | .nonopts _ => false)

/-- The arguments of the `(None, [...])` entries, in order. -/
def nonoptArgs (l : List Opt) : List Str :=
  l.flatMap (fun o => match o with
    | .pair _ _ => []
    | .nonopts a => a)

/-- Every entry is an `(option, value)` pair. -/
def AllPairs (l : List Opt) : Prop := ∀ o ∈ l, ∃ n v, o = .pair n v

/-- The in-order state `(o1, p1)` against the default state `(o2, p2)`. -/
def InOrderRel (o1 : List Opt) (p1 : List Str) (o2 : List Opt) (p2 : List Str) : Prop :=
  pairsOnly o1 = o2 ∧ nonoptArgs o1 ++ p1 = p2 ∧ ∀ a, Opt.nonopts a ∈ o1 → a ≠ []

/-- Both runs raise the same exception, or both return and are related. -/
def InOrderOut (r1 r2 : G (List Opt × List Str)) : Prop :=
  match r1, r2 with
  | .ok (o1, p1), .ok (o2, p2) => InOrderRel o1 p1 o2 p2
  | .error e1, .error e2 => e1 = e2
  | _, _ => False

/-- Docs of `gnu_getopt`: "This means that option and non-option arguments may be intermixed"
and "If the first character of the option string is '-', non-option arguments that are followed
by options are added to the list of option-and-value pairs as a pair that has None as its first
element and the list of non-option arguments as its second element." For every `args`,
`shortopts` `s` without a leading `'-'` or `'+'`, `longopts` and an unset or empty
`POSIXLY_CORRECT`: `gnu_getopt(args, '-' + s, l)` and `gnu_getopt(args, s, l)` raise the same
exception, or both return, and then the first has the second's `(option, value)` pairs in the
same order, its `(None, [...])` entries are non-empty, and their arguments followed by its
remaining list are the second's remaining list. -/
def InOrderTwin : Prop :=
  ∀ args s l env, [45].isPrefixOf s = false → [43].isPrefixOf s = false →
    (env = none ∨ env = some []) →
    InOrderOut (gnuGetopt args (45 :: s) l env) (gnuGetopt args s l env)

@[simp] theorem pure_ok'' {α : Type} (a : α) : (pure a : G α) = .ok a := rfl

theorem pairsOnly_append (a b : List Opt) : pairsOnly (a ++ b) = pairsOnly a ++ pairsOnly b := by
  simp [pairsOnly]

theorem nonoptArgs_append (a b : List Opt) :
    nonoptArgs (a ++ b) = nonoptArgs a ++ nonoptArgs b := by
  simp [nonoptArgs]

theorem allPairs_pairsOnly {q : List Opt} (h : AllPairs q) : pairsOnly q = q := by
  induction q with
  | nil => rfl
  | cons o q ih =>
    obtain ⟨n, v, rfl⟩ := h o (by simp)
    simp only [pairsOnly, List.filter_cons] at ih ⊢
    simp [ih (fun o' ho' => h o' (by simp [ho']))]

theorem allPairs_nonoptArgs {q : List Opt} (h : AllPairs q) : nonoptArgs q = [] := by
  induction q with
  | nil => rfl
  | cons o q ih =>
    obtain ⟨n, v, rfl⟩ := h o (by simp)
    simp only [nonoptArgs, List.flatMap_cons] at ih ⊢
    simp [ih (fun o' ho' => h o' (by simp [ho']))]

theorem allPairs_append {a b : List Opt} (ha : AllPairs a) (hb : AllPairs b) :
    AllPairs (a ++ b) := by
  intro o ho
  rcases List.mem_append.1 ho with h | h
  · exact ha o h
  · exact hb o h

/-! `do_longs` and `do_shorts` append to `opts` and otherwise do not depend on it. -/

theorem doLongs_eq (opts : List Opt) (x : Str) (lo r : List Str) :
    doLongs opts x lo r = (fun p => (opts ++ p.1, p.2)) <$> doLongs [] x lo r := by
  unfold doLongs
  cases x.idxOf? 61 <;>
  · simp only []
    cases longHasArgs _ lo with
    | error e => rfl
    | ok p =>
      obtain ⟨h, n⟩ := p
      cases h <;> cases r <;> simp [HasArg.truth, HasArg.neQ, raiseG]

theorem doLongs_shape' (x : Str) (lo r : List Str) :
    (match doLongs [] x lo r with
     | .ok (q, _) => ∃ n v, q = [Opt.pair n v]
     | .error _ => True) := by
  unfold doLongs
  cases x.idxOf? 61 <;>
  · simp only []
    cases longHasArgs _ lo with
    | error e => trivial
    | ok p =>
      obtain ⟨h, n⟩ := p
      cases h <;> cases r <;> simp [HasArg.truth, HasArg.neQ, raiseG]

theorem doLongs_shape {x : Str} {lo r : List Str} {q : List Opt} {a : List Str}
    (h : doLongs [] x lo r = .ok (q, a)) : ∃ n v, q = [.pair n v] := by
  have := doLongs_shape' x lo r
  rw [h] at this
  exact this

theorem doShorts_eq (so : Str) : ∀ (x : Str) (opts : List Opt) (r : List Str),
    doShorts opts x so r = (opts ++ (doShorts [] x so r).1, (doShorts [] x so r).2) := by
  intro x
  induction x with
  | nil => intro opts r; simp [doShorts]
  | cons c x ih =>
    intro opts r
    simp only [doShorts]
    cases shortHasArg [c] so with
    | error e => simp
    | ok k =>
      cases k
      · simp only [HasArg.truth, Bool.false_eq_true, ite_false]
        rw [ih (opts ++ _) r, ih ([] ++ _) r]
        simp
      · cases x <;> cases r <;> simp [HasArg.truth, HasArg.neQ]
      · cases x <;> cases r <;> simp [HasArg.truth, HasArg.neQ]

theorem doShorts_pairs (so : Str) : ∀ (x : Str) (r : List Str) (o : Opt),
    o ∈ (doShorts [] x so r).1 → ∃ n v, o = .pair n v := by
  intro x
  induction x with
  | nil => intro r o h; simp [doShorts] at h
  | cons c x ih =>
    intro r o h
    simp only [doShorts] at h
    cases hs : shortHasArg [c] so with
    | error e => simp [hs] at h
    | ok k =>
      simp only [hs] at h
      cases k
      · simp only [HasArg.truth, Bool.false_eq_true, ite_false] at h
        rw [doShorts_eq so x _ r] at h
        simp at h
        rcases h with h | h
        · exact ⟨_, _, h⟩
        · exact ih r o h
      · cases x <;> cases r <;> simp [HasArg.truth, HasArg.neQ] at h <;> exact ⟨_, _, h⟩
      · cases x <;> cases r <;> simp [HasArg.truth, HasArg.neQ] at h <;> exact ⟨_, _, h⟩
/-- The `(None, prog_args)` entry gnu_getopt appends before an option (Lib/getopt.py:136-138,
141-143) keeps the relation. -/
theorem inOrderRel_step {o1 o2 : List Opt} {p1 p2 : List Str} (h : InOrderRel o1 p1 o2 p2) :
    InOrderRel
      (if (!p1.isEmpty) = true then (o1 ++ [Opt.nonopts p1], ([] : List Str)) else (o1, p1)).1
      (if (!p1.isEmpty) = true then (o1 ++ [Opt.nonopts p1], ([] : List Str)) else (o1, p1)).2
      o2 p2 := by
  obtain ⟨h1, h2, h3⟩ := h
  cases p1 with
  | nil =>
    simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact ⟨h1, h2, h3⟩
  | cons a p =>
    simp only [List.isEmpty_cons, Bool.not_false, ↓reduceIte]
    refine ⟨?_, ?_, ?_⟩
    · rw [pairsOnly_append, h1]; simp [pairsOnly]
    · rw [nonoptArgs_append, ← h2]; simp [nonoptArgs]
    · intro b hb
      rcases List.mem_append.1 hb with hb | hb
      · exact h3 b hb
      · simp at hb; subst hb; simp

theorem inOrderRel_add {o1 o2 q : List Opt} {p1 p2 : List Str} (h : InOrderRel o1 p1 o2 p2)
    (hq : AllPairs q) : InOrderRel (o1 ++ q) p1 (o2 ++ q) p2 := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [pairsOnly_append, h1, allPairs_pairsOnly hq]
  · rw [nonoptArgs_append, allPairs_nonoptArgs hq, List.append_nil, h2]
  · intro b hb
    rcases List.mem_append.1 hb with hb | hb
    · exact h3 b hb
    · obtain ⟨n, v, hv⟩ := hq _ hb; cases hv

theorem gnuLoop_inOrder (s : Str) (l : List Str) :
    ∀ n o1 p1 o2 p2 args, InOrderRel o1 p1 o2 p2 →
      InOrderOut (gnuLoop s l false true n o1 p1 args) (gnuLoop s l false false n o2 p2 args) := by
  intro n
  induction n with
  | zero => intro o1 p1 o2 p2 args _; simp [gnuLoop, InOrderOut]
  | succ n ih =>
    intro o1 p1 o2 p2 args hr
    cases args with
    | nil => simpa [gnuLoop, InOrderOut] using hr
    | cons a rest =>
      by_cases h1 : (a == [45, 45]) = true
      · simp only [gnuLoop, h1, ite_true, InOrderOut]
        obtain ⟨r1, r2, r3⟩ := hr
        exact ⟨r1, by rw [← List.append_assoc, r2], r3⟩
      · have hr' := inOrderRel_step hr
        by_cases h2 : (a.take 2 == [45, 45]) = true
        · simp only [gnuLoop, h1, h2, ite_true, ite_false, Bool.true_and, Bool.false_and,
            Bool.false_eq_true]
          generalize (if (!p1.isEmpty) = true then (o1 ++ [Opt.nonopts p1], ([] : List Str))
            else (o1, p1)) = st at hr' ⊢
          obtain ⟨o1', p1'⟩ := st
          dsimp only at hr' ⊢
          rw [doLongs_eq o1' (a.drop 2) l rest, doLongs_eq o2 (a.drop 2) l rest]
          cases hd : doLongs [] (a.drop 2) l rest with
          | error e => simp [InOrderOut]
          | ok p =>
            obtain ⟨q, a'⟩ := p
            obtain ⟨nm, v, rfl⟩ := doLongs_shape hd
            simp only [map_ok', bind_ok']
            exact ih _ _ _ _ _ (inOrderRel_add hr' (fun o ho => by simp at ho; exact ⟨nm, v, ho⟩))
        · by_cases h3 : (a.take 1 == [45] && a != [45]) = true
          · simp only [gnuLoop, h1, h2, h3, ite_true, ite_false, Bool.true_and, Bool.false_and,
              Bool.false_eq_true]
            generalize (if (!p1.isEmpty) = true then (o1 ++ [Opt.nonopts p1], ([] : List Str))
              else (o1, p1)) = st at hr' ⊢
            obtain ⟨o1', p1'⟩ := st
            dsimp only at hr' ⊢
            rw [doShorts_eq s (a.drop 1) o1' rest, doShorts_eq s (a.drop 1) o2 rest]
            have hp := doShorts_pairs s (a.drop 1) rest
            cases hd : doShorts [] (a.drop 1) s rest with
            | mk q res =>
              rw [hd] at hp
              cases res with
              | error e => simp [InOrderOut]
              | ok a' =>
                simp only [bind_ok']
                exact ih _ _ _ _ _ (inOrderRel_add hr' hp)
          · simp only [gnuLoop, h1, h2, h3, ite_false, Bool.false_eq_true]
            obtain ⟨r1, r2, r3⟩ := hr
            exact ih _ _ _ _ _ ⟨r1, by rw [← List.append_assoc, r2], r3⟩

theorem inOrderTwin_proven : InOrderTwin := by
  intro args s l env h45 h43 henv
  have he : envTruth env = false := by rcases henv with rfl | rfl <;> rfl
  simp only [gnuGetopt]
  cases l.toList with
  | error e => simp [InOrderOut]
  | ok lo =>
    simp only [bind_ok']
    simp [h45, h43, he]
    exact gnuLoop_inOrder s lo _ [] [] [] [] args ⟨rfl, rfl, fun _ h => by simp at h⟩

end PyLean.CoreLibs.Misc.Getopt

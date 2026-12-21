import PyLean.CoreLibs.Misc.Getopt.Props

/-!
`getopt` and `gnu_getopt` raise only `GetoptError` for a `longopts` that is a `str` or a list of
`str`: no `AssertionError` from `long_has_args`, no other exception, and the loops end (the model's
fuel, one step per argument, never runs out). A `longopts` whose `list()` raises makes both raise
that exception; a `GetoptError` keeps its `msg`, `opt` and `args` as they are.
-/

namespace PyLean.CoreLibs.Misc.Getopt

open PyLean

/-- Docs of `GetoptError`: "This is raised when an unrecognized option is found in the argument list
or when an option requiring an argument is given none", and the invariant that a parser neither
hangs nor leaks an internal error. For every `args`, `shortopts`, environment and every `longopts`
that is a `str` or a list of `str` (docs of `getopt`: "longopts, if specified, must be a list of
strings", "If longopts is a string it gets treated as a list of a single element"), an exception
from `getopt` or `gnu_getopt` is a `GetoptError`: no `AssertionError` from `long_has_args`, nothing
else, and the loops end. For a `longopts` whose `list()` gives any items and then raises `e` (a
non-iterable's `TypeError` included, and a `__class__` whose lookup in `isinstance` raises something
other than `AttributeError`), both raise `e`, whatever `args`, `shortopts` and the environment are:
`list(longopts)` runs before any of them is read (Lib/getopt.py:79-82, 111-114). `e` is any `Err`: a
`GetoptError` reaches the caller with the `msg`, `opt` and `args` it has, which need not be what
`__init__` set, and another exception as itself. -/
def OnlyGetoptError : Prop :=
  (∀ args s l lo, LongoptsGive l lo → ∀ e, getopt args s l = .error e → ∃ g, e = .getopt g) ∧
  (∀ args s l lo env, LongoptsGive l lo → ∀ e, gnuGetopt args s l env = .error e →
    ∃ g, e = .getopt g) ∧
  (∀ args s xs (e : Err), getopt args s (.iter xs (some e)) = .error e) ∧
  (∀ args s xs (e : Err) env, gnuGetopt args s (.iter xs (some e)) env = .error e)

@[simp] theorem pure_ok_r {α : Type} (a : α) : (pure a : G α) = .ok a := rfl

theorem doLongs_raises (opts : List Opt) (x : Str) (lo r : List Str) :
    (match doLongs opts x lo r with
     | .ok (_, a) => a.length ≤ r.length
     | .error e => ∃ g, e = .getopt g) := by
  unfold doLongs
  cases x.idxOf? 61 <;>
  · simp only []
    cases h : longHasArgs _ lo with
    | error e =>
      cases e with
      | getopt g => exact ⟨g, rfl⟩
      | py e' => exact absurd h (longHasArgsSpec_proven.2.2.2.2.2.2 _ _ e')
    | ok p =>
      obtain ⟨k, n⟩ := p
      cases k <;> cases r <;> simp [HasArg.truth, HasArg.neQ, raiseG]

theorem shortHasArg_raises {c : Nat} {so : Str} {e : Err} (h : shortHasArg [c] so = .error e) :
    ∃ g, e = .getopt g := by
  have hs := shortHasArgSpec_proven [c] so
  rw [h] at hs
  cases hk : shortSpec c so with
  | none => simp [hk, errShortUnknown] at hs; exact ⟨_, hs⟩
  | some k => simp [hk] at hs

theorem doShorts_raises (so : Str) :
    ∀ (x : Str) (opts : List Opt) (r : List Str),
      (match (doShorts opts x so r).2 with
       | .ok a => a.length ≤ r.length
       | .error e => ∃ g, e = .getopt g) := by
  intro x
  induction x with
  | nil => intro opts r; simp [doShorts]
  | cons c x ih =>
    intro opts r
    simp only [doShorts]
    cases h : shortHasArg [c] so with
    | error e => exact shortHasArg_raises h
    | ok k =>
      cases k
      · exact ih _ r
      · cases x <;> cases r <;> simp [HasArg.truth, HasArg.neQ, raiseG]
      · cases x <;> cases r <;> simp [HasArg.truth, HasArg.neQ]

theorem getoptLoop_raises (s : Str) (lo : List Str) :
    ∀ n opts args same, args.length < n → ∀ e,
      getoptLoop s lo n opts args same = .error e → ∃ g, e = .getopt g := by
  intro n
  induction n with
  | zero => intro opts args same hlen; simp at hlen
  | succ n ih =>
    intro opts args same hlen e h
    cases args with
    | nil => simp [getoptLoop] at h
    | cons a rest =>
      simp only [List.length_cons] at hlen
      simp only [getoptLoop] at h
      split at h
      · split at h
        · simp at h
        · split at h
          · have hl := doLongs_raises opts (a.drop 2) lo rest
            cases hd : doLongs opts (a.drop 2) lo rest with
            | error e' =>
              rw [hd] at h hl
              simp at h
              subst h
              exact hl
            | ok p =>
              obtain ⟨o, a'⟩ := p
              rw [hd] at h hl
              simp only [bind_ok'] at h hl
              exact ih o a' false (by omega) e h
          · have hs := doShorts_raises s (a.drop 1) opts rest
            cases hd : doShorts opts (a.drop 1) s rest with
            | mk o r =>
              rw [hd] at h hs
              simp only at h hs
              cases r with
              | error e' => simp at h; subst h; exact hs
              | ok a' =>
                simp only [bind_ok'] at h
                exact ih o a' false (by simp at hs; omega) e h
      · simp at h

theorem gnuLoop_raises (s : Str) (lo : List Str) (allFirst inOrder : Bool) :
    ∀ n opts progArgs args, args.length < n → ∀ e,
      gnuLoop s lo allFirst inOrder n opts progArgs args = .error e → ∃ g, e = .getopt g := by
  intro n
  induction n with
  | zero => intro opts progArgs args hlen; simp at hlen
  | succ n ih =>
    intro opts progArgs args hlen e h
    cases args with
    | nil => simp [gnuLoop] at h
    | cons a rest =>
      simp only [List.length_cons] at hlen
      simp only [gnuLoop] at h
      split at h
      · simp at h
      · split at h
        · generalize (if (inOrder && !progArgs.isEmpty) = true then
            (opts ++ [Opt.nonopts progArgs], ([] : List Str)) else (opts, progArgs)) = st at h
          obtain ⟨o1, p1⟩ := st
          dsimp only at h
          have hl := doLongs_raises o1 (a.drop 2) lo rest
          cases hd : doLongs o1 (a.drop 2) lo rest with
          | error e' =>
            rw [hd] at h hl
            simp at h
            subst h
            exact hl
          | ok p =>
            obtain ⟨o, a'⟩ := p
            rw [hd] at h hl
            simp only [bind_ok'] at h hl
            exact ih o p1 a' (by omega) e h
        · split at h
          · generalize (if (inOrder && !progArgs.isEmpty) = true then
              (opts ++ [Opt.nonopts progArgs], ([] : List Str)) else (opts, progArgs)) = st at h
            obtain ⟨o1, p1⟩ := st
            dsimp only at h
            have hs := doShorts_raises s (a.drop 1) o1 rest
            cases hd : doShorts o1 (a.drop 1) s rest with
            | mk o r =>
              rw [hd] at h hs
              simp only at h hs
              cases r with
              | error e' => simp at h; subst h; exact hs
              | ok a' =>
                simp only [bind_ok'] at h
                exact ih o p1 a' (by simp at hs; omega) e h
          · split at h
            · simp at h
            · exact ih opts _ rest (by omega) e h

theorem onlyGetoptError_proven : OnlyGetoptError := by
  refine ⟨?_, ?_, fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  · intro args s l lo hl e h
    simp only [getopt, toList_of_give hl, bind_ok'] at h
    exact getoptLoop_raises s lo _ [] args true (by omega) e h
  · intro args s l lo env hl e h
    simp only [gnuGetopt, toList_of_give hl, bind_ok'] at h
    split at h <;> (try split at h) <;> (try split at h) <;>
      exact gnuLoop_raises _ lo _ _ _ [] [] args (by omega) e h

end PyLean.CoreLibs.Misc.Getopt

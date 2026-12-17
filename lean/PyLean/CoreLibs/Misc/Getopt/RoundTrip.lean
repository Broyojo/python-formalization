import PyLean.CoreLibs.Misc.Getopt.Props

/-!
`getopt` reads back the options it is documented to return: for every list of declared options,
written on a command line the way the docs describe (short options in clusters, a required value
as the next argument, an optional value attached, long options by name, a required value as the
next argument and an optional one after `=`), followed by `--` and any arguments, `getopt` returns
exactly those `(option, value)` pairs in order and the arguments after `--`. The theorem runs
through `do_shorts` and `short_has_arg` for clusters, through `do_longs` and `long_has_args` for
long options, and through `getopt`'s loop.
-/

namespace PyLean.CoreLibs.Misc.Getopt

open PyLean

/-- The kind `longopts` declares for the exact name `n`, in `long_has_args`'s order. -/
def longKind (n : Str) (lo : List Str) : Option HasArg :=
  if n ∈ lo then some .no
  else if n ++ [61] ∈ lo then some .yes
  else if n ++ [61, 63] ∈ lo then some .opt
  else none

/-- One command-line argument's worth of options. `short cs last`: `-` followed by the letters
`cs` of options without an argument and, optionally, a letter `d` that takes one, with its value:
the next argument when `d` requires one, attached when it is optional. `long n v`: `--n`, with the
value as the next argument when `n` requires one, or as `--n=v` when it is optional. -/
inductive Tok where
  | short (cs : List Nat) (last : Option (Nat × Str))
  | long (n : Str) (v : Str)

/-- The arguments a `Tok` is written as. -/
def Tok.render (so : Str) (lo : List Str) : Tok → List Str
  | .short cs none => [45 :: cs]
  | .short cs (some (d, v)) =>
    if shortSpec d so = some .yes then [45 :: (cs ++ [d]), v] else [45 :: (cs ++ d :: v)]
  | .long n v =>
    if longKind n lo = some .yes then [[45, 45] ++ n, v]
    else if longKind n lo = some .opt then [[45, 45] ++ n ++ 61 :: v]
    else [[45, 45] ++ n]

/-- The `(option, value)` pairs the docs promise for a `Tok`. -/
def Tok.pairs : Tok → List Opt
  | .short cs last => cs.map (fun c => .pair [45, c] []) ++
      (match last with
       | none => []
       | some (d, v) => [.pair [45, d] v])
  | .long n v => [.pair ([45, 45] ++ n) v]

/-- A `Tok` of declared options: every letter in `cs` is an option without an argument, `d` one
with a required or optional argument, and the argument does not start with `--`; a long name is
non-empty, has no `=`, is declared exactly, and has the value `''` when it takes no argument. -/
def Tok.Valid (so : Str) (lo : List Str) : Tok → Prop
  | .short cs last =>
    (∀ c ∈ cs, shortSpec c so = some .no) ∧
    (match last with
     | none => cs ≠ []
     | some (d, _) => shortSpec d so = some .yes ∨ shortSpec d so = some .opt) ∧
    (cs ++ (match last with
      | none => []
      | some (d, _) => [d])).head? ≠ some 45
  | .long n v => n ≠ [] ∧ 61 ∉ n ∧ longKind n lo ≠ none ∧ (longKind n lo = some .no → v = [])

/-- Docs of `getopt`: "Each option-and-value pair returned has the option as its first element,
prefixed with a hyphen for short options (e.g., '-x') or two hyphens for long options (e.g.,
'--long-option'), and the option argument as its second element, or an empty string if the option
has no argument. The options occur in the list in the same order in which they were found, thus
allowing multiple occurrences. Long and short options may be mixed." and "the second is the list
of program arguments left after the option list was stripped". For every `shortopts`, every
`longopts` that `list()` turns into `lo`, every list of valid `Tok`s and every `rest`,
`getopt(args, shortopts, longopts)` with `args` the `Tok`s written out, then `'--'`, then `rest`,
returns the `Tok`s' pairs in order and `rest` (a new list). -/
def GetoptRoundTrip : Prop :=
  ∀ (so : Str) (l : LongArg) (lo : List Str) (toks : List Tok) (rest : List Str),
    l.toList = .ok lo → (∀ t ∈ toks, t.Valid so lo) →
    getopt (toks.flatMap (Tok.render so lo) ++ [45, 45] :: rest) so l =
      .ok (toks.flatMap Tok.pairs, rest, false)

@[simp] theorem pure_ok' {α : Type} (a : α) : (pure a : G α) = .ok a := rfl

theorem shortHasArg_of_spec {c : Nat} {so : Str} {k : HasArg} (h : shortSpec c so = some k) :
    shortHasArg [c] so = .ok k := by
  rw [shortHasArgSpec_proven [c] so]
  simp [h]

theorem orEmpty_some (v : Str) : orEmpty (some v) = v := by
  cases v <;> rfl

theorem doShorts_noarg (so : Str) :
    ∀ (cs : List Nat) (opts : List Opt) (x : Str) (args : List Str),
      (∀ c ∈ cs, shortSpec c so = some .no) →
      doShorts opts (cs ++ x) so args =
        doShorts (opts ++ cs.map (fun c => .pair [45, c] [])) x so args := by
  intro cs
  induction cs with
  | nil => intro opts x args _; simp
  | cons c cs ih =>
    intro opts x args h
    have hc := shortHasArg_of_spec (h c (by simp))
    simp only [List.cons_append, doShorts, hc, HasArg.truth, Bool.false_eq_true, if_false]
    rw [ih _ x args (fun c' hc' => h c' (by simp [hc']))]
    simp

theorem doShorts_yes {so : Str} {d : Nat} (h : shortSpec d so = some .yes) (opts : List Opt)
    (v : Str) (args : List Str) :
    doShorts opts [d] so (v :: args) = (opts ++ [.pair [45, d] v], .ok args) := by
  simp [doShorts, shortHasArg_of_spec h, HasArg.truth, HasArg.neQ]

theorem doShorts_opt {so : Str} {d : Nat} (h : shortSpec d so = some .opt) (opts : List Opt)
    (v : Str) (args : List Str) :
    doShorts opts (d :: v) so args = (opts ++ [.pair [45, d] v], .ok args) := by
  simp [doShorts, shortHasArg_of_spec h, HasArg.truth, HasArg.neQ]

theorem idxOf_none {n : Str} (h : 61 ∉ n) : n.idxOf? 61 = none :=
  List.idxOf?_eq_none_iff.2 h

theorem idxOf_sep {n : Str} (v : Str) (h : 61 ∉ n) : (n ++ 61 :: v).idxOf? 61 = some n.length := by
  induction n with
  | nil => simp [List.idxOf?_cons]
  | cons a t ih =>
    simp only [List.mem_cons, not_or] at h
    simp [List.idxOf?_cons, ih h.2, Ne.symm h.1]

theorem doLongs_no {n : Str} {lo : List Str} (h61 : 61 ∉ n) (hk : longKind n lo = some .no)
    (opts : List Opt) (args : List Str) :
    doLongs opts n lo args = .ok (opts ++ [.pair ([45, 45] ++ n) []], args) := by
  have h0 : n ∈ lo := by
    unfold longKind at hk; split at hk
    · assumption
    · split at hk <;> (try split at hk) <;> simp at hk
  simp [doLongs, idxOf_none h61, longHasArgsSpec_proven.1 n lo h0, HasArg.truth, orEmpty]

theorem doLongs_yes {n : Str} {lo : List Str} (h61 : 61 ∉ n) (hk : longKind n lo = some .yes)
    (opts : List Opt) (v : Str) (args : List Str) :
    doLongs opts n lo (v :: args) = .ok (opts ++ [.pair ([45, 45] ++ n) v], args) := by
  have h : n ∉ lo ∧ n ++ [61] ∈ lo := by
    unfold longKind at hk
    by_cases a : n ∈ lo
    · simp [a] at hk
    · by_cases b : n ++ [61] ∈ lo
      · exact ⟨a, b⟩
      · simp [a, b] at hk
  simp [doLongs, idxOf_none h61, longHasArgsSpec_proven.2.1 n lo h.1 h.2, HasArg.truth,
    HasArg.neQ, orEmpty_some]

theorem doLongs_opt {n : Str} {lo : List Str} (h61 : 61 ∉ n) (hk : longKind n lo = some .opt)
    (opts : List Opt) (v : Str) (args : List Str) :
    doLongs opts (n ++ 61 :: v) lo args = .ok (opts ++ [.pair ([45, 45] ++ n) v], args) := by
  have h : n ∉ lo ∧ n ++ [61] ∉ lo ∧ n ++ [61, 63] ∈ lo := by
    unfold longKind at hk
    by_cases a : n ∈ lo
    · simp [a] at hk
    · by_cases b : n ++ [61] ∈ lo
      · simp [a, b] at hk
      · by_cases c : n ++ [61, 63] ∈ lo
        · exact ⟨a, b, c⟩
        · simp [a, b, c] at hk
  have ht : (n ++ 61 :: v).take n.length = n := by simp
  have hd : (n ++ 61 :: v).drop (n.length + 1) = v := by
    rw [List.drop_append]
    simp
  simp only [doLongs, idxOf_sep v h61, ht, hd]
  simp [longHasArgsSpec_proven.2.2.1 n lo h.1 h.2.1 h.2.2, HasArg.truth, orEmpty_some]

theorem step_short {so : Str} {lo : List Str} {c : Nat} (hc : c ≠ 45) (w : Str) (f : Nat)
    (opts o : List Opt) (R a : List Str) (same : Bool)
    (h : doShorts opts (c :: w) so R = (o, .ok a)) :
    getoptLoop so lo (f + 1) opts ((45 :: c :: w) :: R) same = getoptLoop so lo f o a false := by
  simp [getoptLoop, hc, Ne.symm hc, h]

theorem step_long {so : Str} {lo : List Str} (c : Nat) (w : Str) (f : Nat)
    (opts o : List Opt) (R a : List Str) (same : Bool)
    (h : doLongs opts (c :: w) lo R = .ok (o, a)) :
    getoptLoop so lo (f + 1) opts ((45 :: 45 :: c :: w) :: R) same =
      getoptLoop so lo f o a false := by
  simp [getoptLoop, h]

theorem tok_step (so : Str) (lo : List Str) (t : Tok) (ht : t.Valid so lo) (f : Nat)
    (opts : List Opt) (R : List Str) (same : Bool) :
    getoptLoop so lo (f + 1) opts (t.render so lo ++ R) same =
      getoptLoop so lo f (opts ++ t.pairs) R false := by
  cases t with
  | short cs last =>
    obtain ⟨hcs, hlast, hhead⟩ := ht
    cases last with
    | none =>
      cases cs with
      | nil => simp at hlast
      | cons c cs' =>
        have hc : c ≠ 45 := by simpa using hhead
        have hd := doShorts_noarg so (c :: cs') opts [] R hcs
        simp only [List.append_nil] at hd
        rw [show Tok.render so lo (.short (c :: cs') none) ++ R = (45 :: c :: cs') :: R from rfl,
          step_short hc cs' f opts (opts ++ (c :: cs').map (fun c => .pair [45, c] [])) R R same
            (by rw [hd]; simp [doShorts])]
        simp [Tok.pairs]
    | some p =>
      obtain ⟨d, v⟩ := p
      have hpairs : Tok.pairs (.short cs (some (d, v))) =
          cs.map (fun c => .pair [45, c] []) ++ [.pair [45, d] v] := rfl
      rw [hpairs]
      by_cases hy : shortSpec d so = some .yes
      · have hr : Tok.render so lo (.short cs (some (d, v))) ++ R = (45 :: (cs ++ [d])) :: v :: R := by
          simp [Tok.render, hy]
        have hd : doShorts opts (cs ++ [d]) so (v :: R) =
            (opts ++ (cs.map (fun c => .pair [45, c] []) ++ [.pair [45, d] v]), .ok R) := by
          rw [doShorts_noarg so cs opts [d] (v :: R) hcs, doShorts_yes hy]
          simp
        rw [hr]
        obtain ⟨c, w, hw⟩ : ∃ c w, cs ++ [d] = c :: w := by
          cases cs with
          | nil => exact ⟨d, [], rfl⟩
          | cons c cs' => exact ⟨c, cs' ++ [d], rfl⟩
        have hc : c ≠ 45 := by
          intro h; apply hhead; simp only [hw, List.head?_cons, h]
        rw [hw] at hd ⊢
        exact step_short hc w f opts _ (v :: R) R same hd
      · have ho : shortSpec d so = some .opt := by
          rcases hlast with h | h
          · exact absurd h hy
          · exact h
        have hr : Tok.render so lo (.short cs (some (d, v))) ++ R = (45 :: (cs ++ d :: v)) :: R := by
          simp [Tok.render, hy]
        have hd : doShorts opts (cs ++ d :: v) so R =
            (opts ++ (cs.map (fun c => .pair [45, c] []) ++ [.pair [45, d] v]), .ok R) := by
          rw [doShorts_noarg so cs opts (d :: v) R hcs, doShorts_opt ho]
          simp
        rw [hr]
        obtain ⟨c, w, hw⟩ : ∃ c w, cs ++ d :: v = c :: w := by
          cases cs with
          | nil => exact ⟨d, v, rfl⟩
          | cons c cs' => exact ⟨c, cs' ++ d :: v, rfl⟩
        have hc : c ≠ 45 := by
          intro h
          apply hhead
          cases cs with
          | nil => simp at hw; simp [hw.1, h]
          | cons c' cs' => simp at hw; simp [hw.1, h]
        rw [hw] at hd ⊢
        exact step_short hc w f opts _ R R same hd
  | long n v =>
    obtain ⟨hn, h61, hk, hv⟩ := ht
    obtain ⟨c, w, hw⟩ : ∃ c w, n = c :: w := by
      cases n with
      | nil => exact absurd rfl hn
      | cons c w => exact ⟨c, w, rfl⟩
    have hpairs : Tok.pairs (.long n v) = [.pair ([45, 45] ++ n) v] := rfl
    rw [hpairs]
    by_cases hy : longKind n lo = some .yes
    · have hr : Tok.render so lo (.long n v) ++ R = ([45, 45] ++ n) :: v :: R := by
        simp [Tok.render, hy]
      rw [hr]
      have hd := doLongs_yes h61 hy opts v R
      subst hw
      exact step_long c w f opts _ (v :: R) R same hd
    · by_cases ho : longKind n lo = some .opt
      · have hr : Tok.render so lo (.long n v) ++ R = ([45, 45] ++ n ++ 61 :: v) :: R := by
          simp [Tok.render, ho]
        rw [hr]
        have hd := doLongs_opt h61 ho opts v R
        subst hw
        exact step_long c (w ++ 61 :: v) f opts _ R R same (by simpa using hd)
      · have hno : longKind n lo = some .no := by
          cases h : longKind n lo with
          | none => exact absurd h hk
          | some k => cases k <;> simp_all
        have hr : Tok.render so lo (.long n v) ++ R = ([45, 45] ++ n) :: R := by
          simp [Tok.render, hy, ho]
        rw [hr, hv hno]
        have hd := doLongs_no h61 hno opts R
        subst hw
        exact step_long c w f opts _ R R same hd

theorem loop_roundTrip (so : Str) (lo : List Str) (rest : List Str) :
    ∀ (toks : List Tok) (fuel : Nat) (opts : List Opt) (same : Bool),
      (∀ t ∈ toks, t.Valid so lo) →
      (toks.flatMap (Tok.render so lo) ++ [45, 45] :: rest).length < fuel →
      getoptLoop so lo fuel opts (toks.flatMap (Tok.render so lo) ++ [45, 45] :: rest) same =
        .ok (opts ++ toks.flatMap Tok.pairs, rest, false) := by
  intro toks
  induction toks with
  | nil =>
    intro fuel opts same _ hf
    cases fuel with
    | zero => simp at hf
    | succ f => simp [getoptLoop]
  | cons t toks ih =>
    intro fuel opts same hv hf
    have hlen : 0 < (t.render so lo).length := by
      cases t with
      | short cs last => cases last with
        | none => simp [Tok.render]
        | some p => obtain ⟨d, v⟩ := p; simp only [Tok.render]; split <;> simp
      | long n v => simp only [Tok.render]; split <;> (try split) <;> simp
    cases fuel with
    | zero => simp at hf
    | succ f =>
      simp only [List.flatMap_cons, List.append_assoc]
      rw [tok_step so lo t (hv t (by simp)) f opts _ same]
      rw [ih f (opts ++ t.pairs) false (fun t' ht' => hv t' (by simp [ht'])) (by
        simp only [List.flatMap_cons, List.length_append, List.length_cons] at hf ⊢
        omega)]
      simp

theorem getoptRoundTrip_proven : GetoptRoundTrip := by
  intro so l lo toks rest hl hv
  simp only [getopt, hl, bind_ok']
  exact loop_roundTrip so lo rest toks _ [] true hv (by omega)

/-- `GetoptError(msg, opt)` as `__init__` leaves it. -/
def errOf (msg opt : Str) : Err := .getopt { msg := msg, opt := opt, args := [msg, opt] }

/-- Docs of `GetoptError`: "raised when an unrecognized option is found in the argument list or
when an option requiring an argument is given none ... For long options, an argument given to an
option which does not require one will also cause this exception to be raised." For every
`shortopts`, `longopts`, caller's `opts` and declared options:
* `do_shorts` on a cluster of options without an argument ending in a letter that requires one,
  with no argument left, raises 'option -<d> requires argument', and the caller's list keeps the
  cluster's earlier options (they were appended before the raise);
* `do_shorts` on such a cluster followed by an undeclared letter raises 'option -<e> not
  recognized', with the same earlier options in the caller's list;
* `do_longs` on a long option that requires an argument, with no `=` and no argument left,
  raises 'option --<n> requires argument';
* `do_longs` on `n=v` for an option that takes no argument raises 'option --<n> must not have an
  argument';
each `GetoptError` with `opt` the option and `args` `(msg, opt)`. -/
def MissingArgErrors : Prop :=
  (∀ so opts cs d, (∀ c ∈ cs, shortSpec c so = some .no) → shortSpec d so = some .yes →
    doShorts opts (cs ++ [d]) so [] =
      (opts ++ cs.map (fun c => .pair [45, c] []), .error (errOf (msgShortReq [d]) [d]))) ∧
  (∀ so opts cs e x args, (∀ c ∈ cs, shortSpec c so = some .no) → shortSpec e so = none →
    doShorts opts (cs ++ e :: x) so args =
      (opts ++ cs.map (fun c => .pair [45, c] []), .error (errOf (msgShortUnknown [e]) [e]))) ∧
  (∀ lo opts n, 61 ∉ n → longKind n lo = some .yes →
    doLongs opts n lo [] = .error (errOf (msgLongReq n) n)) ∧
  (∀ lo opts n v args, 61 ∉ n → longKind n lo = some .no →
    doLongs opts (n ++ 61 :: v) lo args = .error (errOf (msgLongNoArg n) n))

theorem missingArgErrors_proven : MissingArgErrors := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro so opts cs d hcs hd
    rw [doShorts_noarg so cs opts [d] [] hcs]
    simp [doShorts, shortHasArg_of_spec hd, HasArg.truth, HasArg.neQ, raiseG, GErr.init, errOf]
  · intro so opts cs e x args hcs he
    rw [doShorts_noarg so cs opts (e :: x) args hcs]
    have h := shortHasArgSpec_proven [e] so
    simp only [he] at h
    simp [doShorts, h, errShortUnknown, errOf]
  · intro lo opts n h61 hk
    have h : n ∉ lo ∧ n ++ [61] ∈ lo := by
      unfold longKind at hk
      by_cases a : n ∈ lo
      · simp [a] at hk
      · by_cases b : n ++ [61] ∈ lo
        · exact ⟨a, b⟩
        · simp [a, b] at hk
    simp [doLongs, idxOf_none h61, longHasArgsSpec_proven.2.1 n lo h.1 h.2, HasArg.truth,
      HasArg.neQ, raiseG, GErr.init, errOf]
  · intro lo opts n v args h61 hk
    have h0 : n ∈ lo := by
      unfold longKind at hk; split at hk
      · assumption
      · split at hk <;> (try split at hk) <;> simp at hk
    have ht : (n ++ 61 :: v).take n.length = n := by simp
    have hd : (n ++ 61 :: v).drop (n.length + 1) = v := by
      rw [List.drop_append]
      simp
    simp only [doLongs, idxOf_sep v h61, ht, hd]
    simp [longHasArgsSpec_proven.1 n lo h0, HasArg.truth, raiseG, GErr.init, errOf]

end PyLean.CoreLibs.Misc.Getopt

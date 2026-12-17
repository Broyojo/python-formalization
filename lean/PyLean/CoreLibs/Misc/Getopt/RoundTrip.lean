import PyLean.CoreLibs.Misc.Getopt.Props
import PyLean.CoreLibs.Misc.Getopt.InOrder

/-!
`getopt` reads back the options it is documented to return: for every `longopts` (a list of `str`,
or one `str`) and every list of declared options,
written on a command line the way the docs describe (short options in clusters, a required value
attached to its letter or as the next argument, an optional value attached; long options by their
name or by a prefix of it that matches exactly one entry, a required value after `=` or as the next
argument, an optional one after `=` or left out), followed by `--` and any arguments, `getopt`
returns exactly those `(option, value)` pairs in order, each long option under its full name, and
the arguments after `--`; with nothing after the options, those pairs and `[]`; followed by an
operand (`-` or an argument not starting with `-`) and any arguments, those pairs and the operand
and the arguments after it, unchanged; when an argument that the docs say raises `GetoptError`
follows the options instead, `getopt` raises that error, its message written out. The theorem runs through `do_shorts` and
`short_has_arg` for clusters, through `do_longs` and `long_has_args` for long options, and through
`getopt`'s loop. `GnuRoundTrip.lean` states the same for `gnu_getopt` with operands between the
options.
-/

namespace PyLean.CoreLibs.Misc.Getopt

open PyLean

/-- The kind `longopts` declares for the exact name `n`, in `long_has_args`'s order. -/
def longKind (n : Str) (lo : List Str) : Option HasArg :=
  if n ∈ lo then some .no
  else if n ++ [61] ∈ lo then some .yes
  else if n ++ [61, 63] ∈ lo then some .opt
  else none

/-- The option `--p` stands for, by the docs ("a prefix of the option name that matches exactly
one of the accepted options"): `p` itself with its kind when `longopts` declares it exactly (as
`p`, `p=` or `p=?`), otherwise the name and kind of the one entry `p` is a prefix of; `none` when
`p` is a prefix of no entry or of several. -/
def longRes (p : Str) (lo : List Str) : Option (HasArg × Str) :=
  match longKind p lo with
  | some k => some (k, p)
  | none =>
    match possible p lo with
    | [u] => some (entryKind u, entryName u)
    | _ => none

/-- One command-line argument's worth of options. `short cs last att`: `-` followed by the letters
`cs` of options without an argument and, optionally, a letter `d` that takes one, with its value
`v`: attached (`-dv`) when `d` accepts an optional value; when `d` requires one, attached if `att`
and as the next argument otherwise. `long p v att`: `--p`, where `p` is a declared name or a prefix
of one; a value the option requires follows as `--p=v` if `att` and as the next argument
otherwise, and an optional one as `--p=v` if `att`; otherwise `--p` is written alone and its value
is `''` (the docs' `--color`). -/
inductive Tok where
  | short (cs : List Nat) (last : Option (Nat × Str)) (att : Bool)
  | long (p : Str) (v : Str) (att : Bool)

/-- The arguments a `Tok` is written as. -/
def Tok.render (so : Str) (lo : List Str) : Tok → List Str
  | .short cs none _ => [45 :: cs]
  | .short cs (some (d, v)) att =>
    if shortSpec d so = some .yes ∧ att = false then [45 :: (cs ++ [d]), v]
    else [45 :: (cs ++ d :: v)]
  | .long p v att =>
    match longRes p lo with
    | some (.yes, _) => if att then [[45, 45] ++ p ++ 61 :: v] else [[45, 45] ++ p, v]
    | some (.opt, _) => if att then [[45, 45] ++ p ++ 61 :: v] else [[45, 45] ++ p]
    | _ => [[45, 45] ++ p]

/-- The `(option, value)` pairs the docs promise for a `Tok`, a long option under its full name. -/
def Tok.pairs (lo : List Str) : Tok → List Opt
  | .short cs last _ => cs.map (fun c => .pair [45, c] []) ++
      (match last with
       | none => []
       | some (d, v) => [.pair [45, d] v])
  | .long p v _ =>
    match longRes p lo with
    | some (_, n) => [.pair ([45, 45] ++ n) v]
    | none => []

/-- A `Tok` of declared options: every letter in `cs` is an option without an argument, `d` one
with a required or optional argument, a required value written attached is not empty, and the
argument does not start with `--`; a typed long name is non-empty, has no `=`, names an option
exactly or is a prefix of exactly one entry, and has the value `''` when that option takes no
argument or takes an optional one written without `=`. -/
def Tok.Valid (so : Str) (lo : List Str) : Tok → Prop
  | .short cs last att =>
    (∀ c ∈ cs, shortSpec c so = some .no) ∧
    (match last with
     | none => cs ≠ []
     | some (d, v) => (shortSpec d so = some .yes ∧ (att = true → v ≠ [])) ∨
        shortSpec d so = some .opt) ∧
    (cs ++ (match last with
      | none => []
      | some (d, _) => [d])).head? ≠ some 45
  | .long p v att => p ≠ [] ∧ 61 ∉ p ∧ ∃ k n, longRes p lo = some (k, n) ∧
      ((k = .no ∨ (k = .opt ∧ att = false)) → v = [])

/-- `x` is an argument that, with the arguments `R` after it, the docs say raises `GetoptError`
("raised when an unrecognized option is found in the argument list or when an option requiring an
argument is given none ... For long options, an argument given to an option which does not require
one will also cause this exception to be raised"; "--f will not match uniquely, so GetoptError will
be raised"), and `e` is that error, its `msg` written out (Lib/getopt.py:167, 170, 180, 190-194,
211, 228), its `opt`, and `args` `(msg, opt)`:
* `-`, letters declared without an argument, then a letter `d` that requires one, with nothing after
  it: 'option -<d> requires argument', `opt` `d`;
* `-`, letters declared without an argument, then an undeclared letter `c` (`':'` included) and
  anything: 'option -<c> not recognized', `opt` `c`;
  in both, the first letter is not `-` (that would make it a long option);
* `--p` for a typed name `p` (non-empty, no `=`) that is a long option `n` or a prefix of that one
  entry, where `n` requires a value, with nothing after it: 'option --<n> requires argument',
  `opt` `n`;
* `--p=v` for such a typed name `p` of an option `n` that takes no value: 'option --<n> must not
  have an argument', `opt` `n`;
* `--p` or `--p=v` (not `--` itself) where `p` is a prefix of no entry: 'option --<p> not
  recognized', `opt` `p`;
* `--p` or `--p=v` (not `--` itself) where no entry is exactly `p`, `p=` or `p=?` and `p` is a
  prefix of two or more: 'option --<p> not a unique prefix; possible options: ' and those entries
  in `longopts` order joined by ', ', `opt` `p`. -/
def Rejects (so : Str) (lo : List Str) (x : Str) (R : List Str) (e : Err) : Prop :=
  (∃ cs d, (∀ c ∈ cs, shortSpec c so = some .no) ∧ shortSpec d so = some .yes ∧
    (cs ++ [d]).head? ≠ some 45 ∧ x = 45 :: (cs ++ [d]) ∧ R = [] ∧
    e = errOf (textShortReq [d]) [d]) ∨
  (∃ cs c w, (∀ c ∈ cs, shortSpec c so = some .no) ∧ shortSpec c so = none ∧
    (cs ++ [c]).head? ≠ some 45 ∧ x = 45 :: (cs ++ c :: w) ∧
    e = errOf (textShortUnknown [c]) [c]) ∨
  (∃ p n, p ≠ [] ∧ 61 ∉ p ∧ longRes p lo = some (.yes, n) ∧ x = [45, 45] ++ p ∧ R = [] ∧
    e = errOf (textLongReq n) n) ∨
  (∃ p n v, 61 ∉ p ∧ longRes p lo = some (.no, n) ∧ x = [45, 45] ++ p ++ 61 :: v ∧
    e = errOf (textLongNoArg n) n) ∨
  (∃ p w, 61 ∉ p ∧ (w = [] ∨ ∃ v, w = 61 :: v) ∧ p ++ w ≠ [] ∧ x = [45, 45] ++ p ++ w ∧
    possible p lo = [] ∧ e = errOf (textLongUnknown p) p) ∨
  (∃ p w, 61 ∉ p ∧ (w = [] ∨ ∃ v, w = 61 :: v) ∧ p ++ w ≠ [] ∧ x = [45, 45] ++ p ++ w ∧
    longKind p lo = none ∧ 2 ≤ (possible p lo).length ∧
    e = errOf (textNotUnique p (possible p lo)) p)

/-- Proof device, in no statement: `x` is an option argument that `do_longs` or `do_shorts`, on a
new list, rejects with `e` when the arguments `R` follow it. `rejectsBy_of_rejects` derives it from
`Rejects` through `MissingArgErrors`. -/
def RejectsBy (so : Str) (lo : List Str) (x : Str) (R : List Str) (e : Err) : Prop :=
  (∃ c w, x = 45 :: 45 :: c :: w ∧ doLongs [] (c :: w) lo R = .error e) ∨
  (∃ c w, c ≠ 45 ∧ x = 45 :: c :: w ∧ (doShorts [] (c :: w) so R).2 = .error e)

/-- Docs of `getopt`: "Each option-and-value pair returned has the option as its first element,
prefixed with a hyphen for short options (e.g., '-x') or two hyphens for long options (e.g.,
'--long-option'), and the option argument as its second element, or an empty string if the option
has no argument. The options occur in the list in the same order in which they were found, thus
allowing multiple occurrences. Long and short options may be mixed.", "the second is the list of
program arguments left after the option list was stripped", the examples `-cfoo` and
`--condition=foo`, the optional-argument example (`-Con -C --color=off --color` with `'C::'` and
`['color=?']` gives `('-C', 'on')`, `('-C', '')`, `('--color', 'off')`, `('--color', '')`), and
"Long options on the command line can be recognized so long as they provide a prefix of the option
name that matches exactly one of the accepted options. For example, if longopts is ['foo', 'frob'],
the option --fo will match as --foo". For every `shortopts`, every `longopts` that is a list of
`str` `lo` or a `str` `n` (docs: "If longopts is a string it gets treated as a list of a single
element"; then `lo` is `[n]`), every list of valid `Tok`s and every `rest`,
`getopt(args, shortopts, longopts)` with `args` the `Tok`s written out, then `'--'`, then `rest`,
returns the `Tok`s' pairs in order and `rest` (a new list). Docs of `getopt`: "Unlike GNU
getopt(), after a non-option argument, all further arguments are considered also non-options." and
"the second is the list of program arguments left after the option list was stripped (this is a
trailing slice of args)"; docs of `gnu_getopt`: "The getopt() function stops processing options as
soon as a non-option argument is encountered."; the three `getopt` examples, each ending `a1 a2`:
with the `Tok`s alone, `getopt` returns their pairs and `[]`; with the `Tok`s followed by an
operand `a` (`'-'`, or an argument not starting with `'-'`, `''` included) and any `rest`, it
returns their pairs and `a` followed by `rest` as they are, even where `rest` looks like options.
In both cases the remaining list is `args` itself exactly when there are no `Tok`s
(Lib/getopt.py:85-90 rebind `args` to a slice for each option argument read; the docs promise no
identity). Docs of `GetoptError`: "This is raised when an unrecognized option is found in the
argument list or when an option requiring an argument is given none": with the `Tok`s followed
instead by an argument `x` that the docs say raises `GetoptError` `e` (`Rejects`, which writes out
each message), `getopt` raises `e`. -/
def GetoptRoundTrip : Prop :=
  ∀ (so : Str) (l : LongArg) (lo : List Str) (toks : List Tok) (rest : List Str),
    LongoptsGive l lo → (∀ t ∈ toks, t.Valid so lo) →
    getopt (toks.flatMap (Tok.render so lo) ++ [45, 45] :: rest) so l =
      .ok (toks.flatMap (Tok.pairs lo), rest, false) ∧
    getopt (toks.flatMap (Tok.render so lo)) so l =
      .ok (toks.flatMap (Tok.pairs lo), [], toks.isEmpty) ∧
    (∀ a, (a = [45] ∨ a.head? ≠ some 45) →
      getopt (toks.flatMap (Tok.render so lo) ++ a :: rest) so l =
        .ok (toks.flatMap (Tok.pairs lo), a :: rest, toks.isEmpty)) ∧
    ∀ x R e, Rejects so lo x R e →
      getopt (toks.flatMap (Tok.render so lo) ++ x :: R) so l = .error e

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
    simp only [List.cons_append, doShorts, hc, HasArg.truth, Bool.false_eq_true, ite_false]
    rw [ih _ x args (fun c' hc' => h c' (by simp [hc']))]
    simp

theorem doShorts_yes {so : Str} {d : Nat} (h : shortSpec d so = some .yes) (opts : List Opt)
    (v : Str) (args : List Str) :
    doShorts opts [d] so (v :: args) = (opts ++ [.pair [45, d] v], .ok args) := by
  simp [doShorts, shortHasArg_of_spec h, HasArg.truth, HasArg.neQ]

/-- A letter that takes an argument, with a value attached: an optional one (possibly empty), or a
required one that is not empty. -/
theorem doShorts_att {so : Str} {d : Nat} {v : Str}
    (h : (shortSpec d so = some .yes ∧ v ≠ []) ∨ shortSpec d so = some .opt) (opts : List Opt)
    (args : List Str) :
    doShorts opts (d :: v) so args = (opts ++ [.pair [45, d] v], .ok args) := by
  rcases h with ⟨h, hv⟩ | h
  · cases v with
    | nil => exact absurd rfl hv
    | cons a t => simp [doShorts, shortHasArg_of_spec h, HasArg.truth]
  · simp [doShorts, shortHasArg_of_spec h, HasArg.truth, HasArg.neQ]

theorem idxOf_none {n : Str} (h : 61 ∉ n) : n.idxOf? 61 = none :=
  List.idxOf?_eq_none_iff.2 h

theorem idxOf_sep {n : Str} (v : Str) (h : 61 ∉ n) : (n ++ 61 :: v).idxOf? 61 = some n.length := by
  induction n with
  | nil => simp [List.idxOf?_cons]
  | cons a t ih =>
    simp only [List.mem_cons, not_or] at h
    simp [List.idxOf?_cons, ih h.2, Ne.symm h.1]

theorem longHasArgs_of_kind {p : Str} {lo : List Str} {k : HasArg} (h : longKind p lo = some k) :
    longHasArgs p lo = .ok (k, p) := by
  unfold longKind at h
  by_cases a : p ∈ lo
  · simp only [a, ite_true, Option.some.injEq] at h
    subst h
    exact longHasArgsSpec_proven.1 p lo a
  · by_cases b : p ++ [61] ∈ lo
    · simp only [a, b, ite_true, ite_false, Option.some.injEq] at h
      subst h
      exact longHasArgsSpec_proven.2.1 p lo a b
    · by_cases c : p ++ [61, 63] ∈ lo
      · simp only [a, b, c, ite_true, ite_false, Option.some.injEq] at h
        subst h
        exact longHasArgsSpec_proven.2.2.1 p lo a b c
      · simp [a, b, c] at h

/-- `long_has_args` gives what `longRes` says: the docs' reading of `--p`. -/
theorem longHasArgs_of_res {p : Str} {lo : List Str} {k : HasArg} {n : Str}
    (h : longRes p lo = some (k, n)) : longHasArgs p lo = .ok (k, n) := by
  unfold longRes at h
  cases hk : longKind p lo with
  | some k' =>
    rw [hk] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact longHasArgs_of_kind hk
  | none =>
    rw [hk] at h
    have hn : p ∉ lo ∧ p ++ [61] ∉ lo ∧ p ++ [61, 63] ∉ lo := by
      unfold longKind at hk
      by_cases a : p ∈ lo
      · simp [a] at hk
      · by_cases b : p ++ [61] ∈ lo
        · simp [a, b] at hk
        · by_cases c : p ++ [61, 63] ∈ lo
          · simp [a, b, c] at hk
          · exact ⟨a, b, c⟩
    simp only at h
    split at h
    · rename_i u hu
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact longHasArgsSpec_proven.2.2.2.1 p lo u hn.1 hn.2.1 hn.2.2 hu
    · simp at h

theorem doLongs_no {p : Str} {lo : List Str} {n : Str} (h61 : 61 ∉ p)
    (h : longHasArgs p lo = .ok (.no, n)) (opts : List Opt) (args : List Str) :
    doLongs opts p lo args = .ok (opts ++ [.pair ([45, 45] ++ n) []], args) := by
  simp [doLongs, idxOf_none h61, h, HasArg.truth, orEmpty]

theorem doLongs_yes {p : Str} {lo : List Str} {n : Str} (h61 : 61 ∉ p)
    (h : longHasArgs p lo = .ok (.yes, n)) (opts : List Opt) (v : Str) (args : List Str) :
    doLongs opts p lo (v :: args) = .ok (opts ++ [.pair ([45, 45] ++ n) v], args) := by
  simp [doLongs, idxOf_none h61, h, HasArg.truth, HasArg.neQ, orEmpty_some]

/-- `--p` with no `=` for an option that takes an optional argument: the value is `''` and no
argument is taken. -/
theorem doLongs_optNone {p : Str} {lo : List Str} {n : Str} (h61 : 61 ∉ p)
    (h : longHasArgs p lo = .ok (.opt, n)) (opts : List Opt) (args : List Str) :
    doLongs opts p lo args = .ok (opts ++ [.pair ([45, 45] ++ n) []], args) := by
  simp [doLongs, idxOf_none h61, h, HasArg.truth, HasArg.neQ, orEmpty]

theorem doLongs_take_drop {p : Str} (v : Str) :
    (p ++ 61 :: v).take p.length = p ∧ (p ++ 61 :: v).drop (p.length + 1) = v := by
  refine ⟨by simp, ?_⟩
  rw [List.drop_append]
  simp

/-- `--p=v` for an option that takes an argument, required or optional. -/
theorem doLongs_eqv {p : Str} {lo : List Str} {k : HasArg} {n : Str} (h61 : 61 ∉ p)
    (h : longHasArgs p lo = .ok (k, n)) (hk : k ≠ .no) (opts : List Opt) (v : Str)
    (args : List Str) :
    doLongs opts (p ++ 61 :: v) lo args = .ok (opts ++ [.pair ([45, 45] ++ n) v], args) := by
  obtain ⟨ht, hd⟩ := doLongs_take_drop (p := p) v
  simp only [doLongs, idxOf_sep v h61, ht, hd]
  cases k with
  | no => exact absurd rfl hk
  | yes => simp [h, HasArg.truth, orEmpty_some]
  | opt => simp [h, HasArg.truth, orEmpty_some]

/-- The first argument a valid `Tok` is written as is a long option (`--` and a non-empty rest) or
a cluster (`-` and a letter other than `-`), and `do_longs` or `do_shorts` on it and the arguments
after it gives the `Tok`'s pairs and leaves exactly the arguments that follow the `Tok`. -/
theorem tok_parse (so : Str) (lo : List Str) (t : Tok) (ht : t.Valid so lo) (opts : List Opt)
    (R : List Str) : ∃ a w, t.render so lo = a :: w ∧
      ((∃ c x, a = 45 :: 45 :: c :: x ∧
          doLongs opts (c :: x) lo (w ++ R) = .ok (opts ++ t.pairs lo, R)) ∨
       (∃ c x, c ≠ 45 ∧ a = 45 :: c :: x ∧
          doShorts opts (c :: x) so (w ++ R) = (opts ++ t.pairs lo, .ok R))) := by
  cases t with
  | short cs last att =>
    obtain ⟨hcs, hlast, hhead⟩ := ht
    cases last with
    | none =>
      cases cs with
      | nil => simp at hlast
      | cons c cs' =>
        have hc : c ≠ 45 := by simpa using hhead
        refine ⟨45 :: c :: cs', [], rfl, Or.inr ⟨c, cs', hc, rfl, ?_⟩⟩
        have hd := doShorts_noarg so (c :: cs') opts [] R hcs
        simp only [List.append_nil] at hd
        rw [List.nil_append, hd]
        simp [doShorts, Tok.pairs]
    | some p =>
      obtain ⟨d, v⟩ := p
      have hpairs : Tok.pairs lo (.short cs (some (d, v)) att) =
          cs.map (fun c => .pair [45, c] []) ++ [.pair [45, d] v] := rfl
      rw [hpairs]
      by_cases hy : shortSpec d so = some .yes ∧ att = false
      · have hr : Tok.render so lo (.short cs (some (d, v)) att) = [45 :: (cs ++ [d]), v] := by
          simp [Tok.render, hy]
        have hd : doShorts opts (cs ++ [d]) so (v :: R) =
            (opts ++ (cs.map (fun c => .pair [45, c] []) ++ [.pair [45, d] v]), .ok R) := by
          rw [doShorts_noarg so cs opts [d] (v :: R) hcs, doShorts_yes hy.1]
          simp
        obtain ⟨c, w, hw⟩ : ∃ c w, cs ++ [d] = c :: w := by
          cases cs with
          | nil => exact ⟨d, [], rfl⟩
          | cons c cs' => exact ⟨c, cs' ++ [d], rfl⟩
        have hc : c ≠ 45 := by
          intro h; apply hhead; simp only [hw, List.head?_cons, h]
        rw [hw] at hd hr
        exact ⟨_, _, hr, Or.inr ⟨c, w, hc, rfl, hd⟩⟩
      · have ha : (shortSpec d so = some .yes ∧ v ≠ []) ∨ shortSpec d so = some .opt := by
          rcases hlast with ⟨h1, h2⟩ | h
          · refine Or.inl ⟨h1, h2 ?_⟩
            cases att with
            | true => rfl
            | false => exact absurd ⟨h1, rfl⟩ hy
          · exact Or.inr h
        have hr : Tok.render so lo (.short cs (some (d, v)) att) = [45 :: (cs ++ d :: v)] := by
          simp only [Tok.render]
          rw [ite_eq_right hy]
        have hd : doShorts opts (cs ++ d :: v) so R =
            (opts ++ (cs.map (fun c => .pair [45, c] []) ++ [.pair [45, d] v]), .ok R) := by
          rw [doShorts_noarg so cs opts (d :: v) R hcs, doShorts_att ha]
          simp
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
        rw [hw] at hd hr
        exact ⟨_, _, hr, Or.inr ⟨c, w, hc, rfl, by simpa using hd⟩⟩
  | long p v att =>
    obtain ⟨hp, h61, k, n, hres, hv⟩ := ht
    obtain ⟨c, x, hw⟩ : ∃ c x, p = c :: x := by
      cases p with
      | nil => exact absurd rfl hp
      | cons c x => exact ⟨c, x, rfl⟩
    have hl := longHasArgs_of_res hres
    have hpairs : Tok.pairs lo (.long p v att) = [.pair ([45, 45] ++ n) v] := by
      simp [Tok.pairs, hres]
    rw [hpairs]
    cases k with
    | no =>
      obtain rfl := hv (Or.inl rfl)
      have hr : Tok.render so lo (.long p [] att) = [[45, 45] ++ p] := by
        simp [Tok.render, hres]
      refine ⟨_, [], hr, Or.inl ⟨c, x, by simp [hw], ?_⟩⟩
      rw [← hw]
      simpa using doLongs_no h61 hl opts R
    | yes =>
      cases att with
      | false =>
        have hr : Tok.render so lo (.long p v false) = [[45, 45] ++ p, v] := by
          simp [Tok.render, hres]
        refine ⟨_, [v], hr, Or.inl ⟨c, x, by simp [hw], ?_⟩⟩
        rw [← hw]
        simpa using doLongs_yes h61 hl opts v R
      | true =>
        have hr : Tok.render so lo (.long p v true) = [[45, 45] ++ p ++ 61 :: v] := by
          simp [Tok.render, hres]
        refine ⟨_, [], hr, Or.inl ⟨c, x ++ 61 :: v, by simp [hw], ?_⟩⟩
        have hd := doLongs_eqv h61 hl (by simp) opts v R
        rw [hw] at hd
        simpa using hd
    | opt =>
      cases att with
      | true =>
        have hr : Tok.render so lo (.long p v true) = [[45, 45] ++ p ++ 61 :: v] := by
          simp [Tok.render, hres]
        refine ⟨_, [], hr, Or.inl ⟨c, x ++ 61 :: v, by simp [hw], ?_⟩⟩
        have hd := doLongs_eqv h61 hl (by simp) opts v R
        rw [hw] at hd
        simpa using hd
      | false =>
        obtain rfl := hv (Or.inr ⟨rfl, rfl⟩)
        have hr : Tok.render so lo (.long p [] false) = [[45, 45] ++ p] := by
          simp [Tok.render, hres]
        refine ⟨_, [], hr, Or.inl ⟨c, x, by simp [hw], ?_⟩⟩
        rw [← hw]
        simpa using doLongs_optNone h61 hl opts R

theorem tok_render_ne (so : Str) (lo : List Str) (t : Tok) (ht : t.Valid so lo) :
    0 < (t.render so lo).length := by
  obtain ⟨a, w, hr, _⟩ := tok_parse so lo t ht [] []
  simp [hr]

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
      getoptLoop so lo f (opts ++ t.pairs lo) R false := by
  obtain ⟨a, w, hr, h | h⟩ := tok_parse so lo t ht opts R
  · obtain ⟨c, x, rfl, hd⟩ := h
    rw [hr, List.cons_append]
    exact step_long c x f opts _ (w ++ R) R same hd
  · obtain ⟨c, x, hc, rfl, hd⟩ := h
    rw [hr, List.cons_append]
    exact step_short hc x f opts _ (w ++ R) R same hd

/-- `getoptLoop` over valid `Tok`s and then `R`: what it does on `R` after their pairs, with the
flag for "still the caller's list" cleared once a `Tok` has been read. -/
theorem loop_prefix (so : Str) (lo : List Str) (R : List Str)
    (K : List Opt → Bool → G (List Opt × List Str × Bool))
    (hR : ∀ f opts same, R.length < f → getoptLoop so lo f opts R same = K opts same) :
    ∀ (toks : List Tok) (fuel : Nat) (opts : List Opt) (same : Bool),
      (∀ t ∈ toks, t.Valid so lo) →
      (toks.flatMap (Tok.render so lo) ++ R).length < fuel →
      getoptLoop so lo fuel opts (toks.flatMap (Tok.render so lo) ++ R) same =
        K (opts ++ toks.flatMap (Tok.pairs lo)) (same && toks.isEmpty) := by
  intro toks
  induction toks with
  | nil =>
    intro fuel opts same _ hf
    simpa using hR fuel opts same (by simpa using hf)
  | cons t toks ih =>
    intro fuel opts same hv hf
    have hlen := tok_render_ne so lo t (hv t (by simp))
    cases fuel with
    | zero => simp at hf
    | succ f =>
      simp only [List.flatMap_cons, List.append_assoc]
      rw [tok_step so lo t (hv t (by simp)) f opts _ same]
      rw [ih f (opts ++ t.pairs lo) false (fun t' ht' => hv t' (by simp [ht'])) (by
        simp only [List.flatMap_cons, List.length_append] at hf ⊢
        omega)]
      simp

/-- `do_longs` and `do_shorts` raise the same error whatever the caller's list holds. -/
theorem rejects_any {so : Str} {lo : List Str} {x : Str} {R : List Str} {e : Err}
    (h : RejectsBy so lo x R e) (opts : List Opt) :
    (∃ c w, x = 45 :: 45 :: c :: w ∧ doLongs opts (c :: w) lo R = .error e) ∨
    (∃ c w, c ≠ 45 ∧ x = 45 :: c :: w ∧ (doShorts opts (c :: w) so R).2 = .error e) := by
  rcases h with ⟨c, w, hx, hd⟩ | ⟨c, w, hc, hx, hd⟩
  · refine Or.inl ⟨c, w, hx, ?_⟩
    rw [doLongs_eq, hd]
    rfl
  · refine Or.inr ⟨c, w, hc, hx, ?_⟩
    rw [doShorts_eq]
    exact hd

theorem getoptLoop_rejects {so : Str} {lo : List Str} {x : Str} {R : List Str} {e : Err}
    (h : RejectsBy so lo x R e) (f : Nat) (opts : List Opt) (same : Bool) :
    getoptLoop so lo (f + 1) opts (x :: R) same = .error e := by
  rcases rejects_any h opts with ⟨c, w, rfl, hd⟩ | ⟨c, w, hc, rfl, hd⟩
  · simp [getoptLoop, hd]
  · cases hs : doShorts opts (c :: w) so R with
    | mk o r =>
      rw [hs] at hd
      simp only at hd
      subst hd
      simp [getoptLoop, hc, Ne.symm hc, hs]

theorem loop_roundTrip (so : Str) (lo : List Str) (rest : List Str) (toks : List Tok)
    (fuel : Nat) (opts : List Opt) (same : Bool) (hv : ∀ t ∈ toks, t.Valid so lo)
    (hf : (toks.flatMap (Tok.render so lo) ++ [45, 45] :: rest).length < fuel) :
    getoptLoop so lo fuel opts (toks.flatMap (Tok.render so lo) ++ [45, 45] :: rest) same =
      .ok (opts ++ toks.flatMap (Tok.pairs lo), rest, false) :=
  loop_prefix so lo ([45, 45] :: rest) (fun o _ => .ok (o, rest, false)) (fun f opts same hf => by
    cases f with
    | zero => simp at hf
    | succ f => simp [getoptLoop]) toks fuel opts same hv hf

/-- At an operand (`'-'` or an argument not starting with `'-'`) `getopt`'s loop stops and returns
it and the arguments after it, as they are (Lib/getopt.py:83, 92). -/
theorem getoptLoop_operand {so : Str} {lo : List Str} {a : Str}
    (ha : a = [45] ∨ a.head? ≠ some 45) (f : Nat) (opts : List Opt) (rest : List Str)
    (same : Bool) :
    getoptLoop so lo (f + 1) opts (a :: rest) same = .ok (opts, a :: rest, same) := by
  rcases ha with rfl | ha
  · simp [getoptLoop]
  · match a, ha with
    | [], _ => simp [getoptLoop]
    | b :: t, ha =>
      have hb : b ≠ 45 := by simpa using ha
      simp [getoptLoop, Ne.symm hb]

/-- Docs of `GetoptError`: "raised when an unrecognized option is found in the argument list or
when an option requiring an argument is given none ... For long options, an argument given to an
option which does not require one will also cause this exception to be raised." For every
`shortopts`, `longopts`, caller's `opts` and declared options:
* `do_shorts` on a cluster of options without an argument ending in a letter that requires one,
  with no argument left, raises 'option -<d> requires argument', and the caller's list keeps the
  cluster's earlier options (they were appended before the raise);
* `do_shorts` on such a cluster followed by an undeclared letter raises 'option -<e> not
  recognized', with the same earlier options in the caller's list;
* `do_longs` on a typed name `p` (an exact name or a unique prefix) of a long option `n` that
  requires an argument, with no `=` and no argument left, raises 'option --<n> requires argument';
* `do_longs` on `p=v` for a typed name `p` of an option `n` that takes no argument raises
  'option --<n> must not have an argument';
each `GetoptError` with `opt` the option's full name and `args` `(msg, opt)`. Docs of `getopt`:
"if longopts is ['foo', 'frob'], ... --f will not match uniquely, so GetoptError will be raised",
and of `GetoptError`: "raised when an unrecognized option is found". For every typed name `p`
without `=`, with no value (`--p`) or with one (`--p=v`), and any arguments left:
* `do_longs` raises 'option --<p> not recognized' when `p` is a prefix of no entry;
* when no entry is exactly `p`, `p=` or `p=?` and `p` is a prefix of two or more entries, it
  raises 'option --<p> not a unique prefix; possible options: ' followed by those entries, in
  `longopts` order, joined by ', ';
each with `opt` the typed name `p` and `args` `(msg, p)`. Docs of `GetoptError`: "if there is no
specific option to which the exception relates, opt is an empty string": `GetoptError(msg)` has
`msg`, `opt` `''` and `args` `(msg, '')`. -/
def MissingArgErrors : Prop :=
  (∀ so opts cs d, (∀ c ∈ cs, shortSpec c so = some .no) → shortSpec d so = some .yes →
    doShorts opts (cs ++ [d]) so [] =
      (opts ++ cs.map (fun c => .pair [45, c] []), .error (errOf (textShortReq [d]) [d]))) ∧
  (∀ so opts cs e x args, (∀ c ∈ cs, shortSpec c so = some .no) → shortSpec e so = none →
    doShorts opts (cs ++ e :: x) so args =
      (opts ++ cs.map (fun c => .pair [45, c] []), .error (errOf (textShortUnknown [e]) [e]))) ∧
  (∀ lo opts p n, 61 ∉ p → longRes p lo = some (.yes, n) →
    doLongs opts p lo [] = .error (errOf (textLongReq n) n)) ∧
  (∀ lo opts p n v args, 61 ∉ p → longRes p lo = some (.no, n) →
    doLongs opts (p ++ 61 :: v) lo args = .error (errOf (textLongNoArg n) n)) ∧
  (∀ lo opts p v args, 61 ∉ p → possible p lo = [] →
    doLongs opts p lo args = .error (errOf (textLongUnknown p) p) ∧
    doLongs opts (p ++ 61 :: v) lo args = .error (errOf (textLongUnknown p) p)) ∧
  (∀ lo opts p v args, 61 ∉ p → longKind p lo = none → 2 ≤ (possible p lo).length →
    doLongs opts p lo args = .error (errOf (textNotUnique p (possible p lo)) p) ∧
    doLongs opts (p ++ 61 :: v) lo args = .error (errOf (textNotUnique p (possible p lo)) p)) ∧
  (∀ msg : Str, GErr.init msg = { msg := msg, opt := [], args := [msg, []] })

theorem longKind_none {p : Str} {lo : List Str} (h : longKind p lo = none) :
    p ∉ lo ∧ p ++ [61] ∉ lo ∧ p ++ [61, 63] ∉ lo := by
  unfold longKind at h
  by_cases a : p ∈ lo
  · simp [a] at h
  · by_cases b : p ++ [61] ∈ lo
    · simp [a, b] at h
    · by_cases c : p ++ [61, 63] ∈ lo
      · simp [a, b, c] at h
      · exact ⟨a, b, c⟩

/-- `do_longs` raises what `long_has_args` raises on the typed name, with or without `=v`. -/
theorem doLongs_lhaErr {p : Str} {lo : List Str} {e : Err} (h61 : 61 ∉ p)
    (h : longHasArgs p lo = .error e) (opts : List Opt) (v : Str) (args : List Str) :
    doLongs opts p lo args = .error e ∧ doLongs opts (p ++ 61 :: v) lo args = .error e := by
  refine ⟨?_, ?_⟩
  · simp [doLongs, idxOf_none h61, h]
  · obtain ⟨ht, hd⟩ := doLongs_take_drop (p := p) v
    simp only [doLongs, idxOf_sep v h61, ht, hd]
    simp [h]

theorem missingArgErrors_proven : MissingArgErrors := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun _ => rfl⟩
  · intro so opts cs d hcs hd
    rw [doShorts_noarg so cs opts [d] [] hcs]
    simp [doShorts, shortHasArg_of_spec hd, HasArg.truth, HasArg.neQ, raiseG, GErr.init, errOf]
  · intro so opts cs e x args hcs he
    rw [doShorts_noarg so cs opts (e :: x) args hcs]
    have h := shortHasArgSpec_proven [e] so
    simp only [he] at h
    simp [doShorts, h, errShortUnknown]
  · intro lo opts p n h61 hr
    simp [doLongs, idxOf_none h61, longHasArgs_of_res hr, HasArg.truth, HasArg.neQ, raiseG,
      GErr.init, errOf]
  · intro lo opts p n v args h61 hr
    obtain ⟨ht, hd⟩ := doLongs_take_drop (p := p) v
    simp only [doLongs, idxOf_sep v h61, ht, hd]
    simp [longHasArgs_of_res hr, HasArg.truth, raiseG, GErr.init, errOf]
  · intro lo opts p v args h61 hp
    exact doLongs_lhaErr h61 (longHasArgsSpec_proven.2.2.2.2.1 p lo hp) opts v args
  · intro lo opts p v args h61 hk hn
    obtain ⟨a, b, c⟩ := longKind_none hk
    exact doLongs_lhaErr h61 (longHasArgsSpec_proven.2.2.2.2.2.1 p lo a b c hn) opts v args

/-- A `--` argument with a non-empty rest that `do_longs` rejects. -/
theorem rejectsBy_long {so : Str} {lo : List Str} {R : List Str} {e : Err} {y : Str} (hy : y ≠ [])
    (hd : doLongs [] y lo R = .error e) : RejectsBy so lo (45 :: 45 :: y) R e := by
  cases y with
  | nil => exact absurd rfl hy
  | cons c w => exact Or.inl ⟨c, w, rfl, hd⟩

/-- A `-` argument with a non-empty cluster not starting with `-` that `do_shorts` rejects. -/
theorem rejectsBy_short {so : Str} {lo : List Str} {R : List Str} {e : Err} {y : Str}
    (hy : y.head? ≠ some 45) (hne : y ≠ []) (hd : (doShorts [] y so R).2 = .error e) :
    RejectsBy so lo (45 :: y) R e := by
  cases y with
  | nil => exact absurd rfl hne
  | cons c w => exact Or.inr ⟨c, w, by simpa using hy, rfl, hd⟩

theorem head_append_cons (cs : List Nat) (c : Nat) (w : List Nat) :
    (cs ++ c :: w).head? = (cs ++ [c]).head? := by
  cases cs <;> rfl

/-- Every documented error of `Rejects` is one `do_longs` or `do_shorts` raises
(`MissingArgErrors`). -/
theorem rejectsBy_of_rejects {so : Str} {lo : List Str} {x : Str} {R : List Str} {e : Err}
    (h : Rejects so lo x R e) : RejectsBy so lo x R e := by
  have M := missingArgErrors_proven
  rcases h with ⟨cs, d, hcs, hd, hh, rfl, rfl, rfl⟩ | ⟨cs, c, w, hcs, hc, hh, rfl, rfl⟩ |
    ⟨p, n, hp, h61, hr, rfl, rfl, rfl⟩ | ⟨p, n, v, h61, hr, rfl, rfl⟩ |
    ⟨p, w, h61, hw, hne, rfl, hpos, rfl⟩ | ⟨p, w, h61, hw, hne, rfl, hk, hn, rfl⟩
  · exact rejectsBy_short hh (by simp) (by rw [M.1 so [] cs d hcs hd])
  · exact rejectsBy_short (by rw [head_append_cons]; exact hh) (by simp)
      (by rw [M.2.1 so [] cs c w R hcs hc])
  · exact rejectsBy_long hp (M.2.2.1 lo [] p n h61 hr)
  · have hx : [45, 45] ++ p ++ 61 :: v = 45 :: 45 :: (p ++ 61 :: v) := by simp
    rw [hx]
    exact rejectsBy_long (by simp) (M.2.2.2.1 lo [] p n v R h61 hr)
  · have hx : [45, 45] ++ p ++ w = 45 :: 45 :: (p ++ w) := by simp
    rw [hx]
    have h5 := M.2.2.2.2.1 lo [] p [] R h61 hpos
    rcases hw with rfl | ⟨v, rfl⟩
    · exact rejectsBy_long hne (by simpa using h5.1)
    · exact rejectsBy_long hne (M.2.2.2.2.1 lo [] p v R h61 hpos).2
  · have hx : [45, 45] ++ p ++ w = 45 :: 45 :: (p ++ w) := by simp
    rw [hx]
    rcases hw with rfl | ⟨v, rfl⟩
    · exact rejectsBy_long hne (by simpa using (M.2.2.2.2.2.1 lo [] p [] R h61 hk hn).1)
    · exact rejectsBy_long hne (M.2.2.2.2.2.1 lo [] p v R h61 hk hn).2

theorem getoptRoundTrip_proven : GetoptRoundTrip := by
  intro so l lo toks rest hl hv
  simp only [getopt, toList_of_give hl, bind_ok']
  refine ⟨loop_roundTrip so lo rest toks _ [] true hv (by omega), ?_, ?_, ?_⟩
  · have h := loop_prefix so lo [] (fun o s => .ok (o, [], s)) (fun f opts same hf => by
      cases f with
      | zero => simp at hf
      | succ f => simp [getoptLoop]) toks ((toks.flatMap (Tok.render so lo)).length + 1) []
      true hv (by simp)
    simpa using h
  · intro a ha
    have h := loop_prefix so lo (a :: rest) (fun o s => .ok (o, a :: rest, s))
      (fun f opts same hf => by
        cases f with
        | zero => simp at hf
        | succ f => exact getoptLoop_operand ha f opts rest same) toks
      ((toks.flatMap (Tok.render so lo) ++ a :: rest).length + 1) [] true hv (by omega)
    simpa using h
  · intro x R e hx
    exact loop_prefix so lo (x :: R) (fun _ _ => .error e) (fun f opts same hf => by
      cases f with
      | zero => simp at hf
      | succ f => exact getoptLoop_rejects (rejectsBy_of_rejects hx) f opts same) toks _ [] true hv
      (by omega)

end PyLean.CoreLibs.Misc.Getopt

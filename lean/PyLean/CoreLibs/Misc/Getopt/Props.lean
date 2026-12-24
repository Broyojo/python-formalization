import PyLean.CoreLibs.Misc.Getopt.Model

/-!
Properties of `Lib/getopt.py`, CPython 3.15.2, over the mirror in `Model.lean`.
-/

namespace PyLean.CoreLibs.Misc.Getopt

open PyLean

/-! ### What the statements expect, written apart from the mirror

No statement uses `Model.lean`'s message definitions, its `cps` or its `LongArg.toList`: the
expected messages and what a `str` or list `longopts` means are written here, so a wrong message or
a wrong `list(longopts)` in the mirror breaks a statement instead of appearing on both sides. -/

/-- A `str` literal as its code points (the statements' own conversion). -/
def txt (s : String) : Str := s.toList.map Char.toNat

/-- `", ".join(ps)`. -/
def joinComma : List Str → Str
  | [] => []
  | [p] => p
  | p :: q :: t => p ++ txt ", " ++ joinComma (q :: t)

/-- `'option -<o> not recognized'` (Lib/getopt.py:228). -/
def textShortUnknown (o : Str) : Str := txt "option -" ++ o ++ txt " not recognized"
/-- `'option -<o> requires argument'` (Lib/getopt.py:211). -/
def textShortReq (o : Str) : Str := txt "option -" ++ o ++ txt " requires argument"
/-- `'option --<o> not recognized'` (Lib/getopt.py:180). -/
def textLongUnknown (o : Str) : Str := txt "option --" ++ o ++ txt " not recognized"
/-- `'option --<o> requires argument'` (Lib/getopt.py:167). -/
def textLongReq (o : Str) : Str := txt "option --" ++ o ++ txt " requires argument"
/-- `'option --<o> must not have an argument'` (Lib/getopt.py:170). -/
def textLongNoArg (o : Str) : Str := txt "option --" ++ o ++ txt " must not have an argument"
/-- `'option --<o> not a unique prefix; possible options: '` followed by the entries `ps` joined by
`', '` (Lib/getopt.py:190-194). -/
def textNotUnique (o : Str) (ps : List Str) : Str :=
  txt "option --" ++ o ++ txt " not a unique prefix; possible options: " ++ joinComma ps

/-- A `GetoptError(msg, opt)` as `__init__` leaves it: `msg`, `opt`, and `args` `(msg, opt)`. -/
def errOf (msg opt : Str) : Err := .getopt { msg := msg, opt := opt, args := [msg, opt] }

/-- `longopts` as the docs describe it, with `lo` the names `getopt` and `gnu_getopt` go by: a list
of `str` (any other object that `isinstance` and `list()` turn into the items `lo` without raising),
or a `str` `n` (docs: "If longopts is a string it gets treated as a list of a single element."). -/
def LongoptsGive (l : LongArg) (lo : List Str) : Prop :=
  l = .iter lo none ∨ ∃ n, l = .str n ∧ lo = [n]

@[simp] theorem msgShortUnknown_text (o : Str) : msgShortUnknown o = textShortUnknown o := rfl
@[simp] theorem msgShortReq_text (o : Str) : msgShortReq o = textShortReq o := rfl
@[simp] theorem msgLongUnknown_text (o : Str) : msgLongUnknown o = textLongUnknown o := rfl
@[simp] theorem msgLongReq_text (o : Str) : msgLongReq o = textLongReq o := rfl
@[simp] theorem msgLongNoArg_text (o : Str) : msgLongNoArg o = textLongNoArg o := rfl

theorem flatten_intersperse_comma :
    ∀ ps : List Str, (ps.intersperse (cps ", ")).flatten = joinComma ps
  | [] => rfl
  | [p] => by simp [joinComma]
  | p :: q :: t => by
    rw [List.intersperse_cons_cons, List.flatten_cons, List.flatten_cons,
      flatten_intersperse_comma (q :: t)]
    simp only [joinComma, List.append_assoc]
    rfl

@[simp] theorem msgNotUnique_text (o : Str) (ps : List Str) :
    msgNotUnique o ps = textNotUnique o ps := by
  simp only [msgNotUnique, textNotUnique, flatten_intersperse_comma]
  rfl

theorem toList_of_give {l : LongArg} {lo : List Str} (h : LongoptsGive l lo) :
    l.toList = .ok lo := by
  rcases h with rfl | ⟨n, rfl, rfl⟩ <;> rfl

/-! ### `gnu_getopt` in POSIX mode is `getopt` -/

/-- Drop `getopt`'s flag for whether the remaining list is `args` itself. -/
def noFlag (r : List Opt × List Str × Bool) : List Opt × List Str := (r.1, r.2.1)

/-- Docs of `gnu_getopt`: "If the first character of the option string is '+', or if the
environment variable POSIXLY_CORRECT is set, then option processing stops as soon as a non-option
argument is encountered", which is what `getopt` does. Both clauses are stated for every `args`,
`shortopts` and `longopts` (including a failing `list(longopts)`): the results, options and
remaining arguments, and the exceptions are equal. The first clause holds in every environment.
The second needs `POSIXLY_CORRECT` set to a non-empty string `c :: t` (Lib/getopt.py:125 tests
`os.environ.get("POSIXLY_CORRECT")` for truth, so an empty value counts as unset) and a
`shortopts` without a leading `'-'` or `'+'`, which `gnu_getopt` would strip and act on first.
Only the identity of the remaining list differs: `getopt` can return `args` itself. -/
def GnuPosixTwin : Prop :=
  (∀ args s l env, gnuGetopt args (43 :: s) l env = noFlag <$> getopt args s l) ∧
  (∀ args s l (c : Nat) (t : Str), [45].isPrefixOf s = false → [43].isPrefixOf s = false →
    gnuGetopt args s l (some (c :: t)) = noFlag <$> getopt args s l)

@[simp] theorem map_ok' {α β : Type} (f : α → β) (a : α) :
    (f <$> (Except.ok a : G α)) = .ok (f a) := rfl
@[simp] theorem map_error' {α β : Type} (f : α → β) (e : Err) :
    (f <$> (Except.error e : G α)) = .error e := rfl
@[simp] theorem bind_ok' {α β : Type} (a : α) (f : α → G β) :
    ((Except.ok a : G α) >>= f) = f a := rfl
@[simp] theorem bind_error' {α β : Type} (e : Err) (f : α → G β) :
    ((Except.error e : G α) >>= f) = .error e := rfl

theorem gnuLoop_posix (s : Str) (l : List Str) :
    ∀ n opts args same, gnuLoop s l true false n opts [] args =
      noFlag <$> getoptLoop s l n opts args same := by
  intro n
  induction n with
  | zero => intro opts args same; rfl
  | succ n ih =>
    intro opts args same
    cases args with
    | nil => rfl
    | cons a rest =>
      rcases a with _ | ⟨x, _ | ⟨y, t⟩⟩
      · simp [gnuLoop, getoptLoop, noFlag]
      · by_cases hx : x = 45
        · subst hx; simp [gnuLoop, getoptLoop, noFlag]
        · simp [gnuLoop, getoptLoop, noFlag, hx, Ne.symm hx]
      · by_cases hx : x = 45
        · subst hx
          by_cases hy : y = 45
          · subst hy
            cases t with
            | nil => simp [gnuLoop, getoptLoop, noFlag]
            | cons z t' =>
              simp only [gnuLoop, getoptLoop]
              simp
              cases h : doLongs opts (z :: t') l rest with
              | error e => simp
              | ok p => obtain ⟨o, a'⟩ := p; simp [ih o a' false]
          · simp only [gnuLoop, getoptLoop]
            simp [hy, Ne.symm hy]
            cases h : doShorts opts (y :: t) s rest with
            | mk o r =>
              cases r with
              | error e => simp
              | ok a' => simp [ih o a' false]
        · simp [gnuLoop, getoptLoop, noFlag, hx, Ne.symm hx]

theorem gnuPosixTwin_proven : GnuPosixTwin := by
  refine ⟨?_, ?_⟩
  · intro args s l env
    simp only [gnuGetopt, getopt]
    cases l.toList with
    | error e => rfl
    | ok lo => simp [gnuLoop_posix s lo _ [] args true]
  · intro args s l c t h45 h43
    simp only [gnuGetopt, getopt]
    cases l.toList with
    | error e => rfl
    | ok lo => simp [h45, h43, envTruth, gnuLoop_posix s lo _ [] args true]

/-! ### `short_has_arg` -/

/-- What follows an option letter in `shortopts`: no colon, `False`; two or more, `'?'`; one,
`True` (docs: "options that require an argument followed by a colon (':') and options that
accept an optional argument followed by two colons ('::')"). -/
def colonKind (q : Str) : HasArg :=
  if ![58].isPrefixOf q then .no else if [58, 58].isPrefixOf q then .opt else .yes

/-- The first occurrence of the letter `c` in `shortopts` decides; `':'` is never a letter. -/
def shortSpec (c : Nat) : Str → Option HasArg
  | [] => none
  | d :: q => if d = c ∧ c ≠ 58 then some (colonKind q) else shortSpec c q

/-- `GetoptError('option -%s not recognized' % opt, opt)` as `__init__` leaves it. -/
def errShortUnknown (opt : Str) : Err := errOf (textShortUnknown opt) opt

/-- `short_has_arg(opt, shortopts)` for every `str` `opt` and `shortopts`: a one-letter `opt`
other than `':'` that occurs in `shortopts` gets the kind its first occurrence declares, by the
colons right after it; anything else raises `GetoptError` with `msg` 'option -<opt> not
recognized', `opt` the option, and `args` `(msg, opt)`. -/
def ShortHasArgSpec : Prop :=
  ∀ opt shortopts, shortHasArg opt shortopts =
    match opt with
    | [c] => match shortSpec c shortopts with
      | some k => .ok k
      | none => .error (errShortUnknown [c])
    | _ => .error (errShortUnknown opt)

theorem shortLoop_one (c : Nat) (s : Str) :
    ∀ n i, i + n = s.length → shortLoop [c] s i n =
      match shortSpec c (s.drop i) with
      | some k => .ok k
      | none => .error (errShortUnknown [c]) := by
  intro n
  induction n with
  | zero =>
    intro i hi
    simp at hi
    subst hi
    simp [shortLoop, shortSpec, raiseG, GErr.init, errShortUnknown, errOf]
  | succ n ih =>
    intro i hi
    have hlt : i < s.length := by omega
    have hd : s.drop i = s.getD i 0 :: s.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons hlt]
      simp [List.getD_eq_getElem?_getD, hlt]
    rw [hd]
    simp only [shortLoop, shortSpec, startsAt]
    generalize s.getD i 0 = d
    by_cases hc : d = c ∧ c ≠ 58
    · have hb : ([c] == [d] && d != 58) = true := by
        obtain ⟨h1, h2⟩ := hc
        subst h1
        simp [h2]
      rw [ite_eq_left hb, ite_eq_left hc]
      simp only [colonKind]
      by_cases h1 : (![58].isPrefixOf (List.drop (i + 1) s)) = true <;>
        by_cases h3 : [58, 58].isPrefixOf (List.drop (i + 1) s) = true <;>
        simp only [h1, h3, ite_true, ite_false, Bool.false_eq_true]
    · have hb : ¬ (([c] == [d] && d != 58) = true) := by
        intro h
        simp at h
        exact hc ⟨h.1.symm, fun h58 => h.2 (h.1 ▸ h58)⟩
      rw [ite_eq_right hb, ite_eq_right hc]
      exact ih (i + 1) (by omega)

theorem shortLoop_other (opt s : Str) (h : ∀ c, opt ≠ [c]) :
    ∀ n i, shortLoop opt s i n = .error (errShortUnknown opt) := by
  intro n
  induction n with
  | zero => intro i; simp [shortLoop, raiseG, GErr.init, errShortUnknown, errOf]
  | succ n ih =>
    intro i
    have : ¬ ((opt == [s.getD i 0] && s.getD i 0 != 58) = true) := by
      intro h'
      simp at h'
      exact h _ h'.1
    simp only [shortLoop, this]
    exact ih (i + 1)

theorem shortHasArgSpec_proven : ShortHasArgSpec := by
  intro opt s
  match opt with
  | [c] =>
    show shortLoop [c] s 0 s.length = (match shortSpec c s with
      | some k => .ok k
      | none => .error (errShortUnknown [c]))
    simpa using shortLoop_one c s s.length 0 (by simp)
  | [] => exact shortLoop_other [] s (by simp) _ _
  | a :: b :: t => exact shortLoop_other (a :: b :: t) s (by simp) _ _

/-! ### `long_has_args` -/

/-- The kind an entry of `longopts` declares: `'=?'` at the end, `'?'`; `'='`, `True`. -/
def entryKind (u : Str) : HasArg :=
  if [61, 63].isSuffixOf u then .opt else if [61].isSuffixOf u then .yes else .no

/-- The option name of an entry: without its `'=?'` or `'='`. -/
def entryName (u : Str) : Str :=
  if [61, 63].isSuffixOf u then u.dropLast.dropLast
  else if [61].isSuffixOf u then u.dropLast else u

/-- The entries `opt` is a prefix of, in `longopts` order. -/
def possible (opt : Str) (longopts : List Str) : List Str := longopts.filter (fun o => opt.isPrefixOf o)

/-- `long_has_args(opt, longopts)` for every `str` `opt` and list of `str` `longopts`.
Docs: "Long options on the command line can be recognized so long as they provide a prefix of the
option name that matches exactly one of the accepted options. For example, if longopts is
['foo', 'frob'], the option --fo will match as --foo, but --f will not match uniquely, so
GetoptError will be raised."
* an exact entry wins, in the order `opt`, `opt=`, `opt=?`, even when longer entries share the
  prefix;
* otherwise a prefix of exactly one entry is that entry's name and kind;
* a prefix of no entry raises `GetoptError('option --<opt> not recognized', opt)`;
* a prefix of two or more raises `GetoptError` naming them all, in order, joined by ', ';
every `GetoptError` has `args` `(msg, opt)`, and the `assert` never fails (no `AssertionError`). -/
def LongHasArgsSpec : Prop :=
  (∀ opt l, opt ∈ l → longHasArgs opt l = .ok (.no, opt)) ∧
  (∀ opt l, opt ∉ l → opt ++ [61] ∈ l → longHasArgs opt l = .ok (.yes, opt)) ∧
  (∀ opt l, opt ∉ l → opt ++ [61] ∉ l → opt ++ [61, 63] ∈ l → longHasArgs opt l = .ok (.opt, opt)) ∧
  (∀ opt l u, opt ∉ l → opt ++ [61] ∉ l → opt ++ [61, 63] ∉ l → possible opt l = [u] →
    longHasArgs opt l = .ok (entryKind u, entryName u)) ∧
  (∀ opt l, possible opt l = [] → longHasArgs opt l = .error (errOf (textLongUnknown opt) opt)) ∧
  (∀ opt l, opt ∉ l → opt ++ [61] ∉ l → opt ++ [61, 63] ∉ l → 2 ≤ (possible opt l).length →
    longHasArgs opt l = .error (errOf (textNotUnique opt (possible opt l)) opt)) ∧
  (∀ opt l e, longHasArgs opt l ≠ .error (.py e))

theorem possible_contains (opt x : Str) (l : List Str) (hx : opt.isPrefixOf x = true) :
    (possible opt l).contains x = decide (x ∈ l) := by
  simp [possible, List.mem_filter, hx]

theorem possible_contains_not (opt x : Str) (l : List Str) (hx : x ∉ l) :
    (possible opt l).contains x = false := by
  simp [possible, List.mem_filter, hx]

theorem prefix_self (opt t : Str) : opt.isPrefixOf (opt ++ t) = true := by
  simp [List.isPrefixOf_iff_prefix]

theorem possible_ne_nil (opt x : Str) (l : List Str) (hx : x ∈ l) (hp : opt.isPrefixOf x = true) :
    (possible opt l).isEmpty = false := by
  simp only [possible, List.isEmpty_eq_false_iff_exists_mem]
  exact ⟨x, List.mem_filter.2 ⟨hx, hp⟩⟩

theorem longHasArgsSpec_proven : LongHasArgsSpec := by
  have pre0 : ∀ opt : Str, opt.isPrefixOf opt = true := fun opt => by
    simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro opt l h
    simp only [longHasArgs]
    rw [show (l.filter fun o => opt.isPrefixOf o) = possible opt l from rfl,
      possible_ne_nil opt opt l h (pre0 opt), possible_contains opt opt l (pre0 opt)]
    simp [h]
  · intro opt l h0 h1
    simp only [longHasArgs]
    rw [show (l.filter fun o => opt.isPrefixOf o) = possible opt l from rfl,
      possible_ne_nil opt _ l h1 (prefix_self opt _), possible_contains_not opt opt l h0,
      possible_contains opt _ l (prefix_self opt _)]
    simp [h1]
  · intro opt l h0 h1 h2
    simp only [longHasArgs]
    rw [show (l.filter fun o => opt.isPrefixOf o) = possible opt l from rfl,
      possible_ne_nil opt _ l h2 (prefix_self opt _), possible_contains_not opt opt l h0,
      possible_contains_not opt _ l h1, possible_contains opt _ l (prefix_self opt _)]
    simp [h2]
  · intro opt l u h0 h1 h2 hu
    simp only [longHasArgs]
    rw [show (l.filter fun o => opt.isPrefixOf o) = possible opt l from rfl,
      possible_contains_not opt opt l h0, possible_contains_not opt _ l h1,
      possible_contains_not opt _ l h2, hu]
    simp only [List.isEmpty_cons, List.length_singleton, entryKind, entryName]
    by_cases ha : [61, 63].isSuffixOf u = true
    · simp [ha]
    · by_cases hb : [61].isSuffixOf u = true
      · simp [ha, hb]
      · simp [ha, hb]
  · intro opt l h
    simp only [longHasArgs]
    rw [show (l.filter fun o => opt.isPrefixOf o) = possible opt l from rfl, h]
    simp [raiseG, GErr.init, errOf]
  · intro opt l h0 h1 h2 hn
    simp only [longHasArgs]
    rw [show (l.filter fun o => opt.isPrefixOf o) = possible opt l from rfl,
      possible_contains_not opt opt l h0, possible_contains_not opt _ l h1,
      possible_contains_not opt _ l h2]
    have hne : (possible opt l).isEmpty = false := by
      cases h : possible opt l with
      | nil => rw [h] at hn; simp at hn
      | cons _ _ => rfl
    rw [hne]
    simp [show 1 < (possible opt l).length by omega, raiseG, GErr.init, errOf]
  · intro opt l e
    simp only [longHasArgs]
    generalize hp : (l.filter fun o => opt.isPrefixOf o) = ps
    split
    · simp [raiseG]
    split
    · simp
    split
    · simp
    split
    · simp
    split
    · simp [raiseG]
    rename_i h0 _ _ _ hlen
    match ps, h0, hlen with
    | [u], _, _ =>
      simp only
      split
      · simp
      · split <;> simp
    | [], h0, _ => simp at h0
    | _ :: _ :: _, _, hlen => simp at hlen

end PyLean.CoreLibs.Misc.Getopt

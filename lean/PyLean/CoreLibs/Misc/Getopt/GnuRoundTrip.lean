import PyLean.CoreLibs.Misc.Getopt.RoundTrip

/-!
`gnu_getopt` reads back declared options with operands between them. In its default GNU mode: the
options' pairs in order, and the operands in order followed by whatever comes after `--`. With a
leading `'-'` in `shortopts` (return in order): each run of operands that options follow becomes one
`(None, run)` entry right before those options' pairs, and the operands after the last option,
followed by whatever comes after `--`, are the remaining list. In both modes, an argument that the
docs say raises `GetoptError`, after such a command line, raises that error, its message written out.
-/

namespace PyLean.CoreLibs.Misc.Getopt

open PyLean

/-- One piece of a GNU-style command line: options written as a `Tok`, or an operand. -/
inductive GArg where
  | tok (t : Tok)
  | operand (a : Str)

/-- The arguments a `GArg` is written as. -/
def GArg.render (so : Str) (lo : List Str) : GArg → List Str
  | .tok t => t.render so lo
  | .operand a => [a]

/-- The `(option, value)` pairs of a `GArg`. -/
def GArg.pairs (lo : List Str) : GArg → List Opt
  | .tok t => t.pairs lo
  | .operand _ => []

/-- The operands of a `GArg`. -/
def GArg.operands : GArg → List Str
  | .tok _ => []
  | .operand a => [a]

/-- Valid options (`Tok.Valid`), and operands that are `'-'` or do not start with `'-'`. -/
def GArg.Valid (so : Str) (lo : List Str) : GArg → Prop
  | .tok t => t.Valid so lo
  | .operand a => a = [45] ∨ a.head? ≠ some 45

/-- A run of operands (possibly none) followed by options written as a `Tok`. -/
abbrev Block := List Str × Tok

/-- The arguments a `Block` is written as: its operands, then its `Tok`. -/
def Block.render (so : Str) (lo : List Str) (b : Block) : List Str := b.1 ++ b.2.render so lo

/-- What the docs promise for a `Block` in return-in-order mode: its operands as one
`(None, [...])` entry when there are any, then the `Tok`'s `(option, value)` pairs. -/
def Block.opts (lo : List Str) (b : Block) : List Opt :=
  (if b.1 = [] then [] else [.nonopts b.1]) ++ b.2.pairs lo

/-- Operands that are `'-'` or do not start with `'-'`, and a valid `Tok`. -/
def Block.Valid (so : Str) (lo : List Str) (b : Block) : Prop :=
  (∀ a ∈ b.1, a = [45] ∨ a.head? ≠ some 45) ∧ b.2.Valid so lo

/-- Docs of `gnu_getopt`: "This function works like getopt(), except that GNU style scanning mode
is used by default. This means that option and non-option arguments may be intermixed.", and "If
the first character of the option string is '-', non-option arguments that are followed by options
are added to the list of option-and-value pairs as a pair that has None as its first element and
the list of non-option arguments as its second element. The second element of the gnu_getopt()
result is a list of program arguments after the last option." (example: `a1 -x a2 a3 a4 --long a5
a6` with `'-x:'` and `['long=']` gives `(None, ['a1'])`, `('-x', 'a2')`, `(None, ['a3', 'a4'])`,
`('--long', 'a5')` and `['a6']`). For every `longopts` that is a list of `str` `lo` or a `str` `n`
(docs of `getopt`: "If longopts is a string it gets treated as a list of a single element"; then
`lo` is `[n]`) and every `rest`:
* default mode: for every `shortopts` without a leading `'-'` or `'+'`, an unset or empty
  `POSIXLY_CORRECT`, and every list of valid options and operands in any order, `gnu_getopt` on
  them written out returns the options' pairs in order (each long option under its full name) and
  the operands in order; with `'--'` and `rest` after them, the operands followed by `rest`;
* return in order: for every `shortopts` `'-' + s` and every environment, and every list of runs
  of operands each followed by valid options, then trailing operands: `gnu_getopt` returns, for
  each run in order, a `(None, run)` entry when the run is non-empty followed by its options'
  pairs, and the trailing operands; with `'--'` and `rest` after them, the trailing operands
  followed by `rest`;
in both modes, docs of `GetoptError` ("raised when an unrecognized option is found in the argument
list or when an option requiring an argument is given none"): when an argument `x` that the docs say
raises `GetoptError` `e` (`Rejects`, which writes out each message) follows such a command line,
`gnu_getopt` raises `e`. -/
def GnuRoundTrip : Prop :=
  (∀ (so : Str) (l : LongArg) (lo : List Str) (env : Option Str) (xs : List GArg)
    (rest : List Str),
    LongoptsGive l lo → [45].isPrefixOf so = false → [43].isPrefixOf so = false →
    (env = none ∨ env = some []) → (∀ x ∈ xs, x.Valid so lo) →
    gnuGetopt (xs.flatMap (GArg.render so lo)) so l env =
      .ok (xs.flatMap (GArg.pairs lo), xs.flatMap GArg.operands) ∧
    gnuGetopt (xs.flatMap (GArg.render so lo) ++ [45, 45] :: rest) so l env =
      .ok (xs.flatMap (GArg.pairs lo), xs.flatMap GArg.operands ++ rest) ∧
    ∀ x R e, Rejects so lo x R e →
      gnuGetopt (xs.flatMap (GArg.render so lo) ++ x :: R) so l env = .error e) ∧
  (∀ (s : Str) (l : LongArg) (lo : List Str) (env : Option Str) (bs : List Block)
    (trail rest : List Str),
    LongoptsGive l lo → (∀ b ∈ bs, b.Valid s lo) →
    (∀ a ∈ trail, a = [45] ∨ a.head? ≠ some 45) →
    gnuGetopt (bs.flatMap (Block.render s lo) ++ trail) (45 :: s) l env =
      .ok (bs.flatMap (Block.opts lo), trail) ∧
    gnuGetopt (bs.flatMap (Block.render s lo) ++ trail ++ [45, 45] :: rest) (45 :: s) l env =
      .ok (bs.flatMap (Block.opts lo), trail ++ rest) ∧
    ∀ x R e, Rejects s lo x R e →
      gnuGetopt (bs.flatMap (Block.render s lo) ++ trail ++ x :: R) (45 :: s) l env = .error e)

theorem gnu_tok_step (so : Str) (lo : List Str) (t : Tok) (ht : t.Valid so lo) (f : Nat)
    (opts : List Opt) (pa R : List Str) :
    gnuLoop so lo false false (f + 1) opts pa (t.render so lo ++ R) =
      gnuLoop so lo false false f (opts ++ t.pairs lo) pa R := by
  obtain ⟨a, w, hr, h | h⟩ := tok_parse so lo t ht opts R
  · obtain ⟨c, x, rfl, hd⟩ := h
    rw [hr, List.cons_append]
    simp [gnuLoop, hd]
  · obtain ⟨c, x, hc, rfl, hd⟩ := h
    rw [hr, List.cons_append]
    simp [gnuLoop, hc, hd]

theorem gnu_operand_step (so : Str) (lo : List Str) (io : Bool) (a : Str)
    (ha : a = [45] ∨ a.head? ≠ some 45) (f : Nat) (opts : List Opt) (pa R : List Str) :
    gnuLoop so lo false io (f + 1) opts pa (a :: R) =
      gnuLoop so lo false io f opts (pa ++ [a]) R := by
  rcases ha with rfl | ha
  · simp [gnuLoop]
  · match a, ha with
    | [], _ => simp [gnuLoop]
    | b :: t, ha =>
      have hb : b ≠ 45 := by simpa using ha
      simp [gnuLoop, hb]

/-- The `gnu_getopt` loop over valid options and operands and then `R`: what it does on `R` after
their pairs and operands. -/
theorem gnuLoop_roundTrip (so : Str) (lo : List Str) (R : List Str)
    (K : List Opt → List Str → G (List Opt × List Str))
    (hR : ∀ f opts pa, R.length < f → gnuLoop so lo false false f opts pa R = K opts pa) :
    ∀ (xs : List GArg) (fuel : Nat) (opts : List Opt) (pa : List Str),
      (∀ x ∈ xs, x.Valid so lo) → (xs.flatMap (GArg.render so lo) ++ R).length < fuel →
      gnuLoop so lo false false fuel opts pa (xs.flatMap (GArg.render so lo) ++ R) =
        K (opts ++ xs.flatMap (GArg.pairs lo)) (pa ++ xs.flatMap GArg.operands) := by
  intro xs
  induction xs with
  | nil =>
    intro fuel opts pa _ hf
    simpa using hR fuel opts pa (by simpa using hf)
  | cons x xs ih =>
    intro fuel opts pa hv hf
    have hx := hv x (by simp)
    have hv' : ∀ y ∈ xs, y.Valid so lo := fun y hy => hv y (by simp [hy])
    cases fuel with
    | zero => simp at hf
    | succ f =>
      cases x with
      | tok t =>
        have hlen := tok_render_ne so lo t hx
        simp only [List.flatMap_cons, List.append_assoc, GArg.render]
        rw [gnu_tok_step so lo t hx f opts pa _]
        rw [ih f (opts ++ t.pairs lo) pa hv' (by
          simp only [List.flatMap_cons, List.length_append, GArg.render] at hf ⊢
          omega)]
        simp [GArg.pairs, GArg.operands]
      | operand a =>
        simp only [List.flatMap_cons, GArg.render, List.nil_append, List.cons_append]
        rw [gnu_operand_step so lo false a hx f opts pa _]
        rw [ih f opts (pa ++ [a]) hv' (by
          simp only [List.flatMap_cons, List.length_append, GArg.render, List.length_cons,
            List.length_nil] at hf ⊢
          omega)]
        simp [GArg.pairs, GArg.operands]

/-! Return-in-order mode. -/

theorem gnu_operands_io (so : Str) (lo : List Str) :
    ∀ (ops : List Str) (f : Nat) (opts : List Opt) (pa R : List Str),
      (∀ a ∈ ops, a = [45] ∨ a.head? ≠ some 45) →
      gnuLoop so lo false true (ops.length + f) opts pa (ops ++ R) =
        gnuLoop so lo false true f opts (pa ++ ops) R := by
  intro ops
  induction ops with
  | nil => intro f opts pa R _; simp
  | cons a ops ih =>
    intro f opts pa R hv
    rw [show (a :: ops).length + f = (ops.length + f) + 1 by simp; omega, List.cons_append,
      gnu_operand_step so lo true a (hv a (by simp)) _ opts pa _,
      ih f opts (pa ++ [a]) R (fun b hb => hv b (by simp [hb]))]
    simp

/-- Options after a run `pa` of operands: the run goes in as one `(None, pa)` entry when it is
non-empty (Lib/getopt.py:136-138, 141-143), then the options' pairs, and the run starts again. -/
theorem gnu_tok_step_io (so : Str) (lo : List Str) (t : Tok) (ht : t.Valid so lo) (f : Nat)
    (opts : List Opt) (pa R : List Str) :
    gnuLoop so lo false true (f + 1) opts pa (t.render so lo ++ R) =
      gnuLoop so lo false true f
        (opts ++ ((if pa = [] then [] else [.nonopts pa]) ++ t.pairs lo)) [] R := by
  cases pa with
  | nil =>
    obtain ⟨a, w, hr, h | h⟩ := tok_parse so lo t ht opts R
    · obtain ⟨c, x, rfl, hd⟩ := h
      rw [hr, List.cons_append]
      simp [gnuLoop, hd]
    · obtain ⟨c, x, hc, rfl, hd⟩ := h
      rw [hr, List.cons_append]
      simp [gnuLoop, hc, hd]
  | cons p ps =>
    obtain ⟨a, w, hr, h | h⟩ := tok_parse so lo t ht (opts ++ [.nonopts (p :: ps)]) R
    · obtain ⟨c, x, rfl, hd⟩ := h
      rw [hr, List.cons_append]
      simp [gnuLoop, hd]
    · obtain ⟨c, x, hc, rfl, hd⟩ := h
      rw [hr, List.cons_append]
      simp [gnuLoop, hc, hd]

theorem gnuLoop_io_roundTrip (so : Str) (lo : List Str) (R : List Str)
    (K : List Opt → G (List Opt × List Str))
    (hR : ∀ f opts, R.length < f → gnuLoop so lo false true f opts [] R = K opts) :
    ∀ (bs : List Block) (fuel : Nat) (opts : List Opt),
      (∀ b ∈ bs, b.Valid so lo) → (bs.flatMap (Block.render so lo) ++ R).length < fuel →
      gnuLoop so lo false true fuel opts [] (bs.flatMap (Block.render so lo) ++ R) =
        K (opts ++ bs.flatMap (Block.opts lo)) := by
  intro bs
  induction bs with
  | nil =>
    intro fuel opts _ hf
    simpa using hR fuel opts (by simpa using hf)
  | cons b bs ih =>
    intro fuel opts hv hf
    obtain ⟨hops, ht⟩ := hv b (by simp)
    have hv' : ∀ y ∈ bs, y.Valid so lo := fun y hy => hv y (by simp [hy])
    have hlen := tok_render_ne so lo b.2 ht
    simp only [List.flatMap_cons, Block.render, List.length_append] at hf
    obtain ⟨m, rfl⟩ : ∃ m, fuel = b.1.length + (m + 1) :=
      ⟨fuel - b.1.length - 1, by omega⟩
    simp only [List.flatMap_cons, Block.render, List.append_assoc]
    rw [gnu_operands_io so lo b.1 (m + 1) opts [] _ hops, List.nil_append,
      gnu_tok_step_io so lo b.2 ht m opts b.1 _,
      ih m _ hv' (by simp only [List.length_append] at hf ⊢; omega)]
    simp [Block.opts]

theorem gnuLoop_rejects {so : Str} {lo : List Str} {x : Str} {R : List Str} {e : Err}
    (h : RejectsBy so lo x R e) (io : Bool) (f : Nat) (opts : List Opt) (pa : List Str) :
    gnuLoop so lo false io (f + 1) opts pa (x :: R) = .error e := by
  rcases h with ⟨c, w, rfl, hd⟩ | ⟨c, w, hc, rfl, hd⟩
  · have hd' : ∀ o, doLongs o (c :: w) lo R = .error e := fun o => by rw [doLongs_eq, hd]; rfl
    simp [gnuLoop, hd']
  · have hd' : ∀ o, (doShorts o (c :: w) so R).2 = .error e := fun o => by
      rw [doShorts_eq]; exact hd
    simp [gnuLoop, hc, hd']

theorem gnuRoundTrip_proven : GnuRoundTrip := by
  refine ⟨?_, ?_⟩
  · intro so l lo env xs rest hl h45 h43 henv hv
    have he : envTruth env = false := by rcases henv with rfl | rfl <;> rfl
    simp only [gnuGetopt, toList_of_give hl, bind_ok', h45, h43, he, Bool.false_eq_true, ite_false]
    refine ⟨?_, ?_, ?_⟩
    · have h := gnuLoop_roundTrip so lo [] (fun o p => .ok (o, p)) (fun f opts pa hf => by
        cases f with
        | zero => simp at hf
        | succ f => simp [gnuLoop]) xs ((xs.flatMap (GArg.render so lo)).length + 1) [] [] hv
        (by simp)
      simpa using h
    · have h := gnuLoop_roundTrip so lo ([45, 45] :: rest) (fun o p => .ok (o, p ++ rest))
        (fun f opts pa hf => by
          cases f with
          | zero => simp at hf
          | succ f => simp [gnuLoop]) xs
        ((xs.flatMap (GArg.render so lo) ++ [45, 45] :: rest).length + 1) [] [] hv (by simp)
      simpa using h
    · intro x R e hx
      exact gnuLoop_roundTrip so lo (x :: R) (fun _ _ => .error e) (fun f opts pa hf => by
        cases f with
        | zero => simp at hf
        | succ f => exact gnuLoop_rejects (rejectsBy_of_rejects hx) false f opts pa) xs _ [] []
          hv (by simp)
  · intro s l lo env bs trail rest hl hv htr
    simp only [gnuGetopt, toList_of_give hl, bind_ok']
    simp only [show [45].isPrefixOf (45 :: s) = true by simp, ite_true]
    refine ⟨?_, ?_, ?_⟩
    · have h := gnuLoop_io_roundTrip s lo trail (fun o => .ok (o, trail)) (fun f opts hf => by
        obtain ⟨m, rfl⟩ : ∃ m, f = trail.length + (m + 1) :=
          ⟨f - trail.length - 1, by omega⟩
        have h := gnu_operands_io s lo trail (m + 1) opts [] [] htr
        rw [List.append_nil] at h
        rw [h]
        simp [gnuLoop]) bs _ [] hv (Nat.lt_succ_self _)
      simpa using h
    · have h := gnuLoop_io_roundTrip s lo (trail ++ [45, 45] :: rest)
        (fun o => .ok (o, trail ++ rest)) (fun f opts hf => by
          obtain ⟨m, rfl⟩ : ∃ m, f = trail.length + (m + 1) :=
            ⟨f - trail.length - 1, by simp at hf; omega⟩
          rw [gnu_operands_io s lo trail (m + 1) opts [] _ htr]
          simp [gnuLoop]) bs _ [] hv (Nat.lt_succ_self _)
      simpa using h
    · intro x R e hx
      have h := gnuLoop_io_roundTrip s lo (trail ++ x :: R) (fun _ => .error e)
        (fun f opts hf => by
          obtain ⟨m, rfl⟩ : ∃ m, f = trail.length + (m + 1) :=
            ⟨f - trail.length - 1, by simp at hf; omega⟩
          rw [gnu_operands_io s lo trail (m + 1) opts [] _ htr]
          exact gnuLoop_rejects (rejectsBy_of_rejects hx) true m opts _) bs _ [] hv
            (Nat.lt_succ_self _)
      simpa using h

end PyLean.CoreLibs.Misc.Getopt

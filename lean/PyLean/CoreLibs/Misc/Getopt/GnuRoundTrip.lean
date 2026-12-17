import PyLean.CoreLibs.Misc.Getopt.RoundTrip

/-!
`gnu_getopt` in its default GNU mode reads back declared options with operands between them: the
options' pairs in order, and the operands in order followed by whatever comes after `--`.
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

/-- Docs of `gnu_getopt`: "This function works like getopt(), except that GNU style scanning mode
is used by default. This means that option and non-option arguments may be intermixed." For every
`shortopts` without a leading `'-'` or `'+'`, every `longopts` that `list()` turns into `lo`, an
unset or empty `POSIXLY_CORRECT`, every list of valid options and operands in any order, and every
`rest`: `gnu_getopt` on them written out returns the options' pairs in order (each long option under
its full name) and the operands in order; with `'--'` and `rest` after them, the operands followed
by `rest`. -/
def GnuRoundTrip : Prop :=
  ∀ (so : Str) (l : LongArg) (lo : List Str) (env : Option Str) (xs : List GArg)
    (rest : List Str),
    l.toList = .ok lo → [45].isPrefixOf so = false → [43].isPrefixOf so = false →
    envTruth env = false → (∀ x ∈ xs, x.Valid so lo) →
    gnuGetopt (xs.flatMap (GArg.render so lo)) so l env =
      .ok (xs.flatMap (GArg.pairs lo), xs.flatMap GArg.operands) ∧
    gnuGetopt (xs.flatMap (GArg.render so lo) ++ [45, 45] :: rest) so l env =
      .ok (xs.flatMap (GArg.pairs lo), xs.flatMap GArg.operands ++ rest)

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

theorem gnu_operand_step (so : Str) (lo : List Str) (a : Str) (ha : a = [45] ∨ a.head? ≠ some 45)
    (f : Nat) (opts : List Opt) (pa R : List Str) :
    gnuLoop so lo false false (f + 1) opts pa (a :: R) =
      gnuLoop so lo false false f opts (pa ++ [a]) R := by
  rcases ha with rfl | ha
  · simp [gnuLoop]
  · match a, ha with
    | [], _ => simp [gnuLoop]
    | b :: t, ha =>
      have hb : b ≠ 45 := by simpa using ha
      simp [gnuLoop, hb]

theorem gnuLoop_roundTrip (so : Str) (lo : List Str) (R T : List Str)
    (hR : ∀ f opts pa, R.length < f → gnuLoop so lo false false f opts pa R = .ok (opts, pa ++ T)) :
    ∀ (xs : List GArg) (fuel : Nat) (opts : List Opt) (pa : List Str),
      (∀ x ∈ xs, x.Valid so lo) → (xs.flatMap (GArg.render so lo) ++ R).length < fuel →
      gnuLoop so lo false false fuel opts pa (xs.flatMap (GArg.render so lo) ++ R) =
        .ok (opts ++ xs.flatMap (GArg.pairs lo), pa ++ xs.flatMap GArg.operands ++ T) := by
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
        simp only [List.flatMap_cons, List.append_assoc, GArg.render, List.nil_append,
          List.cons_append]
        rw [gnu_operand_step so lo a hx f opts pa _]
        rw [ih f opts (pa ++ [a]) hv' (by
          simp only [List.flatMap_cons, List.length_append, GArg.render, List.length_cons,
            List.length_nil] at hf ⊢
          omega)]
        simp [GArg.pairs, GArg.operands]

theorem gnuRoundTrip_proven : GnuRoundTrip := by
  intro so l lo env xs rest hl h45 h43 he hv
  simp only [gnuGetopt, hl, bind_ok', h45, h43, he, Bool.false_eq_true, ite_false]
  refine ⟨?_, ?_⟩
  · have h := gnuLoop_roundTrip so lo [] [] (fun f opts pa hf => by
      cases f with
      | zero => simp at hf
      | succ f => simp [gnuLoop]) xs ((xs.flatMap (GArg.render so lo)).length + 1) [] [] hv
      (by simp)
    simpa using h
  · have h := gnuLoop_roundTrip so lo ([45, 45] :: rest) rest (fun f opts pa hf => by
      cases f with
      | zero => simp at hf
      | succ f => simp [gnuLoop]) xs
      ((xs.flatMap (GArg.render so lo) ++ [45, 45] :: rest).length + 1) [] [] hv (by simp)
    simpa using h

end PyLean.CoreLibs.Misc.Getopt

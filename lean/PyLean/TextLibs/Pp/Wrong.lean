import PyLean.TextLibs.Pp.Call
import PyLean.TextLibs.Pp.EvalRead

/-! Functions that the statements of Call.lean and EvalRead.lean refute, on a small world. -/

namespace PyLean.TextLibs.Pp

open PyLean PyLean.CoreLibs.Cli Ev

/-- Objects are those of Round.lean, an int is a text with one character for its value. -/
def tW : World Heap Obj := { (hW (fun t => t) (fun l => l) fun _ => none).toWorld with int := fun n => .text [n.toNat] }
/-- `PrettyPrinter` gives back an argument, which `pprint` puts where the stream is; `pprint` as a global stores what it gets for `sort_dicts`, or raises. -/
def tF (part : Args Obj → Obj) : Front Heap Obj where
  make := fun a s => (.ok (part a), s)
  pprint := fun p _ s => (.ok (), { s with stream := p })
  pformat := fun p _ s => (.ok p, s)
  safeRepr := fun p _ _ _ _ s => (.ok (p, p, p), s)
  call := fun args kw s => match kw with
    | (_, v) :: _ => (.ok (), { s with stream := v, width := args.length })
    | [] => (.error (.keyError "sort_dicts"), s)
def s0 : PS Heap Obj := { depth := .none, stream := .none, sort := .none, underscore := .none, u := {} }

/-! `pp` with the default of `pprint`; without the rest of the arguments; without `sort_dicts`. -/
theorem pp_true : ¬PpSpec tW (tF (·.sort)) fun args kw => match args with
    | o :: r => (tF (·.sort)).call (o :: r) ((cs "sort_dicts", (kwarg kw "sort_dicts").getD (.flag true)) :: kw.filter fun p => !decide (p.1 = cs "object" ∨ p.1 = cs "sort_dicts"))
    | [] => raise refused := by
  intro h
  have := (h [.none] [] (by simp)).1 .none rfl ⟨by simp, .inl rfl⟩
  have := congrArg (fun f => (f s0).2.stream) this
  simp [tF, kwarg, tW, hW] at this
theorem pp_args : ¬PpSpec tW (tF (·.sort)) fun args kw => match args with
    | o :: _ => (tF (·.sort)).call [o] ((cs "sort_dicts", (kwarg kw "sort_dicts").getD (.flag false)) :: kw.filter fun p => !decide (p.1 = cs "object" ∨ p.1 = cs "sort_dicts"))
    | [] => raise refused := by
  intro h
  have := (h [.none, .none] [] (by simp)).1 .none rfl ⟨by simp, .inl rfl⟩
  have := congrArg (fun f => (f s0).2.width) this
  simp [tF] at this
theorem pp_dropped : ¬PpSpec tW (tF (·.sort)) fun args kw => match args with
    | o :: r => (tF (·.sort)).call (o :: r) (kw.filter fun p => !decide (p.1 = cs "object" ∨ p.1 = cs "sort_dicts"))
    | [] => raise refused := by
  intro h
  have := (h [.none] [] (by simp)).1 .none rfl ⟨by simp, .inl rfl⟩
  have := congrArg (fun f => (f s0).1) this
  simp [tF] at this
/-! `pprint(o)` with width 79, with `sort_dicts` False, with depth 1. -/
def badPprint (g : Args Obj → Args Obj) (part : Args Obj → Obj) (args : List Obj) (_ : List (T × Obj)) : M Heap Obj Unit := match args with
  | o :: _ => pprintF (tF part) o (g ⟨tW.int 1, tW.int 80, .none, .none, .flag false, .flag false, .flag true, .flag false⟩)
  | [] => raise refused
theorem bad_pprint (g : Args Obj → Args Obj) (part : Args Obj → Obj)
    (hg : part (g ⟨tW.int 1, tW.int 80, .none, .none, .flag false, .flag false, .flag true, .flag false⟩) ≠ part ⟨tW.int 1, tW.int 80, .none, .none, .flag false, .flag false, .flag true, .flag false⟩) :
    ¬PprintSpec tW (tF part) (badPprint g part) := by
  intro h
  have := (h [.none] [] (by simp)).1 .none rfl ⟨by simp, .inr (by decide)⟩
  exact hg (congrArg (fun f => (f s0).2.stream) this)
theorem pprint_wrong : ¬PprintSpec tW (tF (·.width)) (badPprint (fun a => { a with width := tW.int 79 }) (·.width)) ∧
    ¬PprintSpec tW (tF (·.sort)) (badPprint (fun a => { a with sort := .flag false }) (·.sort)) ∧
    ¬PprintSpec tW (tF (·.depth)) (badPprint (fun a => { a with depth := tW.int 1 }) (·.depth)) :=
  ⟨bad_pprint _ _ (by simp [tW]), bad_pprint _ _ (by simp), bad_pprint _ _ (by simp [tW])⟩
/-! `pformat(o)`: the same. -/
def badPformat (g : Args Obj → Args Obj) (part : Args Obj → Obj) (args : List Obj) (_ : List (T × Obj)) : M Heap Obj Obj := match args with
  | o :: _ => pformatF tW (tF part) o (g ⟨tW.int 1, tW.int 80, .none, .none, .flag false, .flag false, .flag true, .flag false⟩)
  | [] => raise refused
theorem bad_pformat (g : Args Obj → Args Obj) (part : Args Obj → Obj)
    (hg : part { g ⟨tW.int 1, tW.int 80, .none, .none, .flag false, .flag false, .flag true, .flag false⟩ with stream := .none } ≠ part ⟨tW.int 1, tW.int 80, .none, .none, .flag false, .flag false, .flag true, .flag false⟩) :
    ¬PformatSpec tW (tF part) (badPformat g part) := by
  intro h
  have := (h [.none] [] (by simp)).1 .none rfl ⟨by simp, .inr (by decide)⟩
  have := congrArg (fun f => (f s0).1) this
  exact hg (Except.ok.inj this)
theorem pformat_wrong : ¬PformatSpec tW (tF (·.width)) (badPformat (fun a => { a with width := tW.int 79 }) (·.width)) ∧
    ¬PformatSpec tW (tF (·.sort)) (badPformat (fun a => { a with sort := .flag false }) (·.sort)) ∧
    ¬PformatSpec tW (tF (·.indent)) (badPformat (fun a => { a with indent := tW.int 2 }) (·.indent)) :=
  ⟨bad_pformat _ _ (by simp [tW]), bad_pformat _ _ (by simp), bad_pformat _ _ (by simp [tW])⟩
/-! `_safe_key.__init__` that stores nothing, that fills another slot, that fills every slot. -/
theorem key_wrong {U O : Type} (o : O) (r : PS U O) : ¬KeyInitSpec (U := U) (O := O) (fun _ _ s => (.ok (), s)) ∧
    ¬KeyInitSpec (U := U) (O := O) (fun k o => keyInit (k + 1) o) ∧ ¬KeyInitSpec (U := U) (O := O) (fun _ o s => (.ok (), { s with slot := fun _ => some o })) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> obtain ⟨s', e, h1, h2, -⟩ := h 0 o { slot := fun _ => none, next := 0, rest := r } <;> cases e
  · simp at h1
  · simp at h1
  · have := h2 1 (by decide); simp at this

/-! Texts that `eval` does not read as the value: `(1)` for a tuple of one, two literals on two lines without parentheses. -/
/-- What `PformatLaw` asks of the text for each value. -/
def Right (f : Val → T) : Prop := ∀ v, Plain v → Nested 199 v → ∃ v', evalText (f v) = some v' ∧ Same v v'
theorem not_right {f : Val → T} {v : Val} (hv : Plain v) (hn : Nested 199 v) (h : ∀ v', evalText (f v) = some v' → ¬Same v v') : ¬Right f := fun H => by
  obtain ⟨v', e, hs⟩ := H v hv hn; exact h v' e hs
theorem one_plain : Plain (.tup [.atom (.int 1)]) := .tup fun x hx => by simp at hx; subst hx; exact .int (Nat.lt_of_lt_of_le (by decide : Int.natAbs 1 < 10 ^ 1) (Nat.pow_le_pow_right (by decide) (by decide)))
/-- Nothing; `(1)` for a tuple of one; a piece of a str left out; a list whose last item is left out. -/
theorem text_wrong : ¬Right (fun _ => []) ∧ (∀ f : Val → T, f (.tup [.atom (.int 1)]) = cs "(1)" → ¬Right f) ∧
    (∀ f : Val → T, f (.str (cs "ab")) = cs "('a')" → ¬Right f) ∧ (∀ f : Val → T, f (.list [.atom (.int 1)]) = cs "[]" → ¬Right f) := by
  refine ⟨not_right .none trivial fun v' e => ?_, fun f hf => not_right one_plain (by simp [Nested]) fun v' e hs => ?_,
    fun f hf => not_right (v := .str (cs "ab")) (.str (by decide)) trivial fun v' e hs => ?_, fun f hf => not_right (v := .list [.atom (.int 1)]) (.list fun x hx => by simp at hx; subst hx; exact .int (Nat.lt_of_lt_of_le (by decide : Int.natAbs 1 < 10 ^ 1) (Nat.pow_le_pow_right (by decide) (by decide)))) (fun x hx => by simp at hx; subst hx; trivial) fun v' e hs => ?_⟩
  · exact absurd e (by show ¬(none = some v'); simp)
  · rw [hf, show evalText (cs "(1)") = some (.atom (.int 1)) from rfl] at e; cases e; cases hs
  · rw [hf, show evalText (cs "('a')") = some (.str (cs "a")) from rfl] at e; cases e; cases hs
  · rw [hf, show evalText (cs "[]") = some (.list []) from rfl] at e; cases e; cases hs with | list h => cases h
end PyLean.TextLibs.Pp

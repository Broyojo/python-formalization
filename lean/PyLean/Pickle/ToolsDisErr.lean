import PyLean.Pickle.ToolsDisExact

/-!
The sanity checks of `dis` (`Lib/pickletools.py:2491-2540`, `:2568-2579`) in the form of
`DisExact`: a failing check does not raise at once. The round writes the position and the
whole offending line first (`print(line, file=out)`, `:2567`; "we delayed complaining until
the offending opcode was printed", `:2569-2571`), so a raising `out.write` wins over the
check, and only then raises the check's `ValueError`.
-/

namespace PyLean.Pickle

open PyLean

/-- A round whose mark and memo phases set `errormsg`: the position and the line are
written, then `ValueError(errormsg)`. -/
theorem step_err {σ : Type} (w : Writer σ) (th : PTheme) (il ann : Int) (s : DisS) (op : GenOp)
    (o : σ) (memo : List (Int × String)) (m : MarkRes) (k : MemoRes) (ra : Option (String × Bool))
    (msg : String)
    (hm : markPhase op.info s.stack s.markstack = .ok m)
    (hk : memoPhase op.info op.arg m.stack memo m.markmsg m.errormsg = .ok k)
    (har : ArgIs op ra) (he : k.errormsg = some msg) :
    disStepIO w th il ann s op ⟨o, memo⟩ =
      stepErr w o memo k.memo (posW th op.pos)
        [(lineSpec th il ann s.annocol s.markstack.length op.info ra k.markmsg).1, "\n"]
        (.valueError msg) := by
  rw [disStepIO_eq]
  have hl := line_eq th il ann s.annocol s.markstack.length op ra k.markmsg har
  cases hat : argTextC th op.info op.arg k.markmsg (lineHead th il s.markstack.length op.info).1
      (lineHead th il s.markstack.length op.info).2 with
  | error e => rw [hat] at hl; cases hl
  | ok la =>
    rw [hat] at hl
    simp only [Option.some.injEq] at hl
    unfold stepErr
    cases runWrites w o (posW th op.pos) with
    | mk o1 e1 =>
      cases e1 with
      | some e => rfl
      | none =>
        dsimp only
        rw [hm]
        dsimp only
        rw [hk]
        dsimp only
        rw [hat]
        dsimp only
        rw [hl, he]
        cases runWrites w o1 [(lineSpec th il ann s.annocol s.markstack.length op.info ra k.markmsg).1, "\n"] with
        | mk o2 e2 =>
          cases e2 with
          | some e => rfl
          | none => rfl

/-- **The failing checks of `dis`**, from any emulated state, memo, theme, indentation,
annotation and `out.write` (which may raise), for an opcode `genops` returned. Each writes
`stepErr`'s position and line (the line with its argument and mark message, as `lineSpec`
builds it) and then raises, leaving the memo as it was:
* `nomark`: an opcode taking a MARK, or POP with a markobject on top, with no MARK on the mark
  stack: `no MARK exists on stack` (`:2495-2519`);
* `putempty` / `putmark`: PUT, BINPUT, LONG_BINPUT or MEMOIZE (whose line still says
  `(as len(memo))`) on an empty stack, or with a markobject on top: `stack is empty -- can't
  store into memo`, `can't store markobject in the memo` (`:2522-2534`);
* `getmiss`: GET, BINGET or LONG_BINGET of a key not in the memo: `memo key %r has never been
  stored into` (`:2535-2540`);
* `pop`: an opcode without a MARK whose stack_before is longer than the stack:
  `tries to pop n items from stack with only m items` (`:2574-2576`), after the line.

A `dis` that raises before printing the line, prints only the position, or stores into the
memo before failing, fails these. -/
def DisErrExact : Prop :=
  -- nomark
  (∀ {σ : Type} (w : Writer σ) (th : PTheme) (il ann : Int) (s : DisS) (o : σ)
      (memo : List (Int × String)) (t : Bool) (pos : Nat) (d : Bytes) (op : GenOp) (pos' : Nat)
      (ra : Option (String × Bool)),
    genopStep t pos d = .ok (op, pos') → ArgIs op ra →
    (markObj ∈ op.info.before ∨ (op.info.name = "POP" ∧ s.stack.head? = some markObj)) →
    s.markstack = [] →
    disStepIO w th il ann s op ⟨o, memo⟩ =
      stepErr w o memo memo (posW th op.pos)
        [(lineSpec th il ann s.annocol 0 op.info ra none).1, "\n"]
        (.valueError "no MARK exists on stack")) ∧
  -- putempty
  (∀ {σ : Type} (w : Writer σ) (th : PTheme) (il ann : Int) (s : DisS) (o : σ)
      (memo : List (Int × String)) (t : Bool) (pos : Nat) (d : Bytes) (op : GenOp) (pos' : Nat)
      (ra : Option (String × Bool)),
    genopStep t pos d = .ok (op, pos') → ArgIs op ra → putName op.info.name = true →
    s.stack = [] →
    disStepIO w th il ann s op ⟨o, memo⟩ =
      stepErr w o memo memo (posW th op.pos)
        [(lineSpec th il ann s.annocol s.markstack.length op.info ra
          (if op.info.name = "MEMOIZE" then some ("(as " ++ toString (memo.length : Int) ++ ")") else none)).1, "\n"]
        (.valueError "stack is empty -- can't store into memo")) ∧
  -- putmark
  (∀ {σ : Type} (w : Writer σ) (th : PTheme) (il ann : Int) (s : DisS) (o : σ)
      (memo : List (Int × String)) (t : Bool) (pos : Nat) (d : Bytes) (op : GenOp) (pos' : Nat)
      (ra : Option (String × Bool)) (r : List String),
    genopStep t pos d = .ok (op, pos') → ArgIs op ra → putName op.info.name = true →
    s.stack = markObj :: r →
    disStepIO w th il ann s op ⟨o, memo⟩ =
      stepErr w o memo memo (posW th op.pos)
        [(lineSpec th il ann s.annocol s.markstack.length op.info ra
          (if op.info.name = "MEMOIZE" then some ("(as " ++ toString (memo.length : Int) ++ ")") else none)).1, "\n"]
        (.valueError "can't store markobject in the memo")) ∧
  -- getmiss
  (∀ {σ : Type} (w : Writer σ) (th : PTheme) (il ann : Int) (s : DisS) (o : σ)
      (memo : List (Int × String)) (t : Bool) (pos : Nat) (d : Bytes) (op : GenOp) (pos' : Nat)
      (ra : Option (String × Bool)) (a : TV) (rr : String),
    genopStep t pos d = .ok (op, pos') → ArgIs op ra → getName op.info.name = true →
    op.arg = some a → tvRepr a = .ok rr → memo.lookup (memoKey op.arg) = none →
    disStepIO w th il ann s op ⟨o, memo⟩ =
      stepErr w o memo memo (posW th op.pos)
        [(lineSpec th il ann s.annocol s.markstack.length op.info ra none).1, "\n"]
        (.valueError s!"memo key {rr} has never been stored into")) ∧
  -- pop
  (∀ {σ : Type} (w : Writer σ) (th : PTheme) (il ann : Int) (s : DisS) (o : σ)
      (memo : List (Int × String)) (t : Bool) (pos : Nat) (d : Bytes) (op : GenOp) (pos' : Nat)
      (ra : Option (String × Bool)),
    genopStep t pos d = .ok (op, pos') → ArgIs op ra →
    markObj ∉ op.info.before → ¬(op.info.name = "POP" ∧ s.stack.head? = some markObj) →
    putName op.info.name = false → getName op.info.name = false →
    s.stack.length < op.info.before.length →
    disStepIO w th il ann s op ⟨o, memo⟩ =
      stepErr w o memo memo (posW th op.pos)
        [(lineSpec th il ann s.annocol s.markstack.length op.info ra none).1, "\n"]
        (.valueError s!"tries to pop {op.info.before.length} items from stack with only {s.stack.length} items"))

theorem disErrExact_proven : DisErrExact := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro σ w th il ann s o memo t pos d op pos' ra hg har hc hms
    obtain ⟨hmem, _, _, _⟩ := genopStep_ok_info hg
    have hpg : putName op.info.name = false ∧ getName op.info.name = false := by
      rcases hc with hb | ⟨hn, _⟩
      · exact table_mark_not_memo op.info hmem hb
      · rw [hn]; decide
    have hm : markPhase op.info s.stack s.markstack =
        .ok ⟨s.stack, [], op.info.before.length, none, some "no MARK exists on stack"⟩ := by
      unfold markPhase
      rw [hms, if_pos]
      rcases hc with hb | ⟨hn, hh⟩
      · simp [hb]
      · simp [hn, hh]
    have hk := memoPhase_other op.info op.arg s.stack memo none (some "no MARK exists on stack") hpg.1 hpg.2
    have h := step_err w th il ann s op o memo _ _ ra _ hm hk har rfl
    rw [hms] at h
    exact h
  · intro σ w th il ann s o memo t pos d op pos' ra hg har hp hst
    obtain ⟨hmem, _, _, _⟩ := genopStep_ok_info hg
    obtain ⟨h1, h2, _⟩ := table_memo_no_mark op.info hmem (Or.inl hp)
    have hm := markPhase_pass op.info s.stack s.markstack h1 (fun c => h2 c.1)
    have hk : memoPhase op.info op.arg s.stack memo none none =
        .ok ⟨memo, op.info.after,
          (if op.info.name = "MEMOIZE" then some ("(as " ++ toString (memo.length : Int) ++ ")") else none),
          some "stack is empty -- can't store into memo"⟩ := by
      unfold memoPhase
      unfold putName at hp
      rw [hst]
      simp only [Bool.or_eq_true, beq_iff_eq] at hp
      rcases hp with ((h | h) | h) | h <;> simp [h] <;> rfl
    have h := step_err w th il ann s op o memo _ _ ra "stack is empty -- can't store into memo" hm hk har rfl
    exact h
  · intro σ w th il ann s o memo t pos d op pos' ra r hg har hp hst
    obtain ⟨hmem, _, _, _⟩ := genopStep_ok_info hg
    obtain ⟨h1, h2, _⟩ := table_memo_no_mark op.info hmem (Or.inl hp)
    have hm := markPhase_pass op.info s.stack s.markstack h1 (fun c => h2 c.1)
    have hk : memoPhase op.info op.arg s.stack memo none none =
        .ok ⟨memo, op.info.after,
          (if op.info.name = "MEMOIZE" then some ("(as " ++ toString (memo.length : Int) ++ ")") else none),
          some "can't store markobject in the memo"⟩ := by
      unfold memoPhase
      unfold putName at hp
      rw [hst]
      simp only [Bool.or_eq_true, beq_iff_eq] at hp
      rcases hp with ((h | h) | h) | h <;> simp [h] <;> rfl
    have h := step_err w th il ann s op o memo _ _ ra "can't store markobject in the memo" hm hk har rfl
    exact h
  · intro σ w th il ann s o memo t pos d op pos' ra a rr hg har hgn ha hr hl
    obtain ⟨hmem, _, _, _⟩ := genopStep_ok_info hg
    obtain ⟨h1, h2, h3⟩ := table_memo_no_mark op.info hmem (Or.inr hgn)
    have hp : putName op.info.name = false := by
      cases hpn : putName op.info.name
      · rfl
      · exact absurd ⟨hpn, hgn⟩ h3
    have hm := markPhase_pass op.info s.stack s.markstack h1 (fun c => h2 c.1)
    have hk : memoPhase op.info op.arg s.stack memo none none =
        .ok ⟨memo, op.info.after, none, some s!"memo key {rr} has never been stored into"⟩ := by
      unfold memoPhase
      unfold putName at hp
      unfold getName at hgn
      have hl' := hl
      rw [ha] at hl'
      simp only [hp, hgn, Bool.false_eq_true, if_false, if_true, ha, hl', hr]
    have h := step_err w th il ann s op o memo _ _ ra s!"memo key {rr} has never been stored into" hm hk har rfl
    exact h
  · intro σ w th il ann s o memo t pos d op pos' ra hg har h1 h2 hp hgn hlen
    have hm := markPhase_pass op.info s.stack s.markstack h1 h2
    have hk := memoPhase_other op.info op.arg s.stack memo none none hp hgn
    rw [step_shape w th il ann s op o memo _ _ ra hm hk har rfl]
    dsimp only
    unfold stackEff
    rw [if_pos hlen]

/-- The checks on concrete pickles, run on 3.15.2 with `io.StringIO`: the text written before
each `ValueError`. -/
def DisErrWitness : Prop :=
  (let r := disIO strW (pure PTheme.none) .yes [0x67, 0x30, 0x0a, 0x2e] [] 4 0 ""
   (r.1.out, r.1.memo, r.2) = ("    0: g    GET        0\n", ([] : List (Int × String)), some (.valueError "memo key 0 has never been stored into"))) ∧
  (let r := disIO strW (pure PTheme.none) .yes [0x30, 0x2e] [] 4 0 ""
   (r.1.out, r.1.memo, r.2) = ("    0: 0    POP\n", ([] : List (Int × String)), some (.valueError "tries to pop 1 items from stack with only 0 items"))) ∧
  (let r := disIO strW (pure PTheme.none) .yes [0x70, 0x30, 0x0a, 0x2e] [] 4 0 ""
   (r.1.out, r.1.memo, r.2) = ("    0: p    PUT        0\n", ([] : List (Int × String)), some (.valueError "stack is empty -- can't store into memo"))) ∧
  (let r := disIO strW (pure PTheme.none) .yes [0x28, 0x70, 0x30, 0x0a, 0x2e] [] 4 0 ""
   (r.1.out, r.1.memo, r.2) = ("    0: (    MARK\n    1: p        PUT        0\n", ([] : List (Int × String)), some (.valueError "can't store markobject in the memo"))) ∧
  (let r := disIO strW (pure PTheme.none) .yes [0x74, 0x2e] [] 4 0 ""
   (r.1.out, r.1.memo, r.2) = ("    0: t    TUPLE\n", ([] : List (Int × String)), some (.valueError "no MARK exists on stack"))) ∧
  (let r := disIO strW (pure PTheme.none) .yes [0x28, 0x94, 0x2e] [] 4 0 ""
   (r.1.out, r.1.memo, r.2) = ("    0: (    MARK\n    1: \\x94     MEMOIZE    (as 0)\n", ([] : List (Int × String)), some (.valueError "can't store markobject in the memo")))

theorem disErrWitness_proven : DisErrWitness := by
  unfold DisErrWitness
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- `dis` on every opcode that passes its checks and on the whole run (`DisExact`), on every
failing check with the text written before it (`DisErrExact`), and on the concrete pickles of
`DisWitness` and `DisErrWitness`. -/
def DisWhole : Prop := DisExact ∧ DisErrExact ∧ DisWitness ∧ DisErrWitness

theorem disWhole_proven : DisWhole :=
  ⟨disExact_proven, disErrExact_proven, disWitness_proven, disErrWitness_proven⟩

end PyLean.Pickle

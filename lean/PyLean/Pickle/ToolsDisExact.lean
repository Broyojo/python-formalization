import PyLean.Pickle.ToolsDisRun

/-!
`DisExact`: what `dis` does on every opcode that passes its checks, and on the whole run.
-/

namespace PyLean.Pickle

open PyLean

/-- A round that prints `ws1` (the position), then `ws2` (the line), with the memo `m0`
before and `m1` after the memo phase, and ends with `s'`. -/
def stepOk {σ : Type} (w : Writer σ) (o : σ) (m0 m1 : List (Int × String)) (ws1 ws2 : List String)
    (s' : DisS) : Except (PyExc × DW σ) (DisS × DW σ) :=
  match runWrites w o ws1 with
  | (o1, some e) => .error (e, ⟨o1, m0⟩)
  | (o1, none) =>
    match runWrites w o1 ws2 with
    | (o2, some e) => .error (e, ⟨o2, m1⟩)
    | (o2, none) => .ok (s', ⟨o2, m1⟩)

/-- The same round, raising `x` once the line is printed. -/
def stepErr {σ : Type} (w : Writer σ) (o : σ) (m0 m1 : List (Int × String)) (ws1 ws2 : List String)
    (x : PyExc) : Except (PyExc × DW σ) (DisS × DW σ) :=
  match runWrites w o ws1 with
  | (o1, some e) => .error (e, ⟨o1, m0⟩)
  | (o1, none) =>
    match runWrites w o1 ws2 with
    | (o2, some e) => .error (e, ⟨o2, m1⟩)
    | (o2, none) => .error (x, ⟨o2, m1⟩)

/-- One round once the mark and memo phases have passed: the line is `lineSpec`. -/
theorem step_shape {σ : Type} (w : Writer σ) (th : PTheme) (il ann : Int) (s : DisS) (op : GenOp)
    (o : σ) (memo : List (Int × String)) (m : MarkRes) (k : MemoRes) (ra : Option (String × Bool))
    (hm : markPhase op.info s.stack s.markstack = .ok m)
    (hk : memoPhase op.info op.arg m.stack memo m.markmsg m.errormsg = .ok k)
    (har : ArgIs op ra) (he : k.errormsg = none) :
    disStepIO w th il ann s op ⟨o, memo⟩ =
      match stackEff m.stack m.markstack m.numtopop k.after op.pos with
      | .ok (st, ms) =>
        stepOk w o memo k.memo (posW th op.pos)
          [(lineSpec th il ann s.annocol s.markstack.length op.info ra k.markmsg).1, "\n"]
          { stack := st, maxproto := max s.maxproto (op.info.proto : Int), markstack := ms,
            annocol := (lineSpec th il ann s.annocol s.markstack.length op.info ra k.markmsg).2 }
      | .error x =>
        stepErr w o memo k.memo (posW th op.pos)
          [(lineSpec th il ann s.annocol s.markstack.length op.info ra k.markmsg).1, "\n"] x := by
  rw [disStepIO_eq]
  have hl := line_eq th il ann s.annocol s.markstack.length op ra k.markmsg har
  cases hat : argTextC th op.info op.arg k.markmsg (lineHead th il s.markstack.length op.info).1
      (lineHead th il s.markstack.length op.info).2 with
  | error e => rw [hat] at hl; cases hl
  | ok la =>
    rw [hat] at hl
    simp only [Option.some.injEq] at hl
    unfold stepOk stepErr
    cases runWrites w o (posW th op.pos) with
    | mk o1 e1 =>
      cases e1 with
      | some e => cases stackEff m.stack m.markstack m.numtopop k.after op.pos <;> rfl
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
          | some e => cases stackEff m.stack m.markstack m.numtopop k.after op.pos <;> rfl
          | none =>
            dsimp only
            cases stackEff m.stack m.markstack m.numtopop k.after op.pos with
            | error x => rfl
            | ok r => rfl

theorem popToMark_split (above below : List String) (h : markObj ∉ above) :
    popToMark (above ++ markObj :: below) = .ok below := by
  induction above with
  | nil => simp [popToMark]
  | cons x r ih =>
    have hx : x ≠ markObj := fun e => h (e ▸ List.mem_cons_self)
    have hr : markObj ∉ r := fun m => h (List.mem_cons_of_mem _ m)
    simp only [List.cons_append, popToMark]
    rw [if_neg (by simpa using hx)]
    exact ih hr

/-! ## Facts of the opcode table -/

theorem table_mark_after : ∀ info ∈ opTable, markObj ∈ info.before → markObj ∉ info.after := by
  decide +kernel

theorem table_put : ∀ info ∈ opTable, putName info.name = true → info.name ≠ "MEMOIZE" →
    info.before = [] ∧ info.after = [] := by
  decide +kernel

theorem table_memoize : ∀ info ∈ opTable, info.name = "MEMOIZE" →
    info.before = ["any"] ∧ info.after = ["any"] ∧ info.arg = "" ∧ putName info.name = true := by
  decide +kernel

theorem table_get : ∀ info ∈ opTable, getName info.name = true →
    info.before = [] ∧ info.after = ["any"] := by
  decide +kernel

theorem table_pop2 : ∀ info ∈ opTable, info.name = "POP" →
    info.before = ["any"] ∧ info.after = [] ∧ info.arg = "" := by
  decide +kernel

/-! ## The whole run -/

/-- The rounds of `dis` over a list of opcodes, ending at `STOP`. -/
def runOps {σ : Type} (w : Writer σ) (t : PTheme) (il ann : Int) : List GenOp → DisS → DIO σ Unit
  | [], _ => dThrow .modelFuel
  | op :: r, s => do
    let s' ← disStepIO w t il ann s op
    if op.info.code == oSTOP then disEndIO w t s' else runOps w t il ann r s'

theorem disLoopIO_genops {σ : Type} (w : Writer σ) (t : PTheme) (b : Bool) (il ann : Int) (d : Bytes) :
    ∀ (f pos : Nat) (ops : List GenOp) (e : Nat) (s : DisS),
      genopsLoop b f pos d = .ok (ops, e) →
      disLoopIO w t b il ann d f pos s = runOps w t il ann ops s := by
  intro f
  induction f with
  | zero => intro pos ops e s h; simp [genopsLoop, tThrow] at h
  | succ f ih =>
    intro pos ops e s h
    rw [genopsLoop, tBind] at h
    funext st
    rw [disLoopIO, dBind]
    cases hg : genopStep b pos d with
    | error x => rw [hg] at h; cases h
    | ok r =>
      obtain ⟨op, p'⟩ := r
      rw [hg] at h
      dsimp only at h
      dsimp only [dLift]
      by_cases hc : (op.info.code == oSTOP) = true
      · rw [if_pos hc] at h
        cases h
        simp only [runOps]
        rw [dBind, dBind]
        cases disStepIO w t il ann s op st with
        | error x => rfl
        | ok q => obtain ⟨s', st'⟩ := q; dsimp only; rw [if_pos hc, if_pos hc]
      · rw [if_neg hc, tBind] at h
        cases hl : genopsLoop b f p' d with
        | error x => rw [hl] at h; cases h
        | ok q =>
          obtain ⟨rest, e'⟩ := q
          rw [hl] at h
          cases h
          simp only [runOps]
          rw [dBind, dBind]
          cases disStepIO w t il ann s op st with
          | error x => rfl
          | ok q =>
            obtain ⟨s', st'⟩ := q
            dsimp only
            rw [if_neg hc, if_neg hc, ih p' rest _ s' hl]

/-! ## The statement -/

/-- **`dis`** (`Lib/pickletools.py:2423-2592`, 3.15.2), for any writer `w` (`out.write`),
any theme, `indentlevel`, `annotate`, memo dict, and from any emulated state. One round
(`:2476-2584`) on an opcode `op` that `_genops` returned at any position of any stream,
whose argument prints as `ra` (`ascii` for the three string opcodes, else `repr`), writes
`posW` (the position, when `tell` gives one) and then the line `lineSpec` with its
newline, and:

* `plain`: an opcode that takes no MARK and is no memo opcode, with enough items: pops
  `len(stack_before)` items, pushes `stack_after` (`:2574-2584`), and pushes its position
  on the mark stack when it pushes the markobject (`MARK`); the memo is unchanged;
* `mark`: an opcode whose `stack_before` holds the markobject, with the mark stack
  `mp :: ms` and the stack `above ++ [mark] ++ below`: drops `above` and the mark
  (`:2509-2511`), prints `"(MARK at %d)"` (or `"(MARK at unknown opcode offset)"`),
  pops the mark stack, then pops `stack_before.index(markobject)` items of `below` and
  pushes `stack_after` (`:2513-2514`); with fewer items in `below` it raises
  `"tries to pop %d items from stack with only %d items"` once the line is printed;
* `popmark`: `POP` with the markobject on top pops it and the mark stack, with the same
  message;
* `put`: `PUT`, `BINPUT` or `LONG_BINPUT` with an item other than the markobject on top
  stores it as `memo[arg]` (`:2534`), after the position is printed and before the line
  is; the stack is unchanged;
* `memoize`: `MEMOIZE` stores the top as `memo[len(memo)]`, prints `"(as %d)"`
  (`:2523-2525`), and replaces the top by `anyobject` (its stack effect);
* `get`: `GET`, `BINGET` or `LONG_BINGET` of a stored key pushes the stored object
  (`:2536-2538`), and its position on the mark stack when that object is the markobject
  (a memo dict passed in may hold it, `:2581-2583`);
* in every case the highest protocol grows to the opcode's (`:2488`), and a write that
  raises ends the round with that exception;
* `end`: after `STOP`, `print("highest protocol among opcodes =", ...)` (four writes) and
  `"stack not empty after STOP: %r"` when items remain (`:2586-2592`);
* `run`: on a stream `genops` accepts, the loop is these rounds over `genops`' list in
  order; a theme that raises, or a `tell` that raises, ends `dis` before anything is
  written;
* `bridge`: with the colourless theme and an `io.StringIO`, the text and exception are
  those of the `dis` of `Tools.lean`, of which `DisChecks` states every failing check;
* witnesses run on 3.15.2: `b'(lp0\ng0\na.'` and `b'N.'`, colourless and coloured with
  `annotate=30`, `b'NNp0\n.'` with the memo `{0: any}` left after its `ValueError`, and a
  writer that raises on its third call.

A `dis` that never stores PUTs, never pushes `stack_after`, indents by the stack instead
of the mark stack, drops the `(as n)` message or the annotation column, or ignores a
raising `write`, fails. -/
def DisExact : Prop :=
  -- plain
  (∀ {σ : Type} (w : Writer σ) (th : PTheme) (il ann : Int) (s : DisS) (o : σ)
      (memo : List (Int × String)) (t : Bool) (pos : Nat) (d : Bytes) (op : GenOp) (pos' : Nat)
      (ra : Option (String × Bool)),
    genopStep t pos d = .ok (op, pos') → ArgIs op ra →
    markObj ∉ op.info.before → ¬(op.info.name = "POP" ∧ s.stack.head? = some markObj) →
    putName op.info.name = false → getName op.info.name = false →
    op.info.before.length ≤ s.stack.length →
    disStepIO w th il ann s op ⟨o, memo⟩ =
      stepOk w o memo memo (posW th op.pos)
        [(lineSpec th il ann s.annocol s.markstack.length op.info ra none).1, "\n"]
        { stack := op.info.after.reverse ++ s.stack.drop op.info.before.length,
          maxproto := max s.maxproto (op.info.proto : Int),
          markstack := if markObj ∈ op.info.after then op.pos :: s.markstack else s.markstack,
          annocol := (lineSpec th il ann s.annocol s.markstack.length op.info ra none).2 }) ∧
  -- mark
  (∀ {σ : Type} (w : Writer σ) (th : PTheme) (il ann : Int) (s : DisS) (o : σ)
      (memo : List (Int × String)) (t : Bool) (pos : Nat) (d : Bytes) (op : GenOp) (pos' : Nat)
      (ra : Option (String × Bool)) (mp : Option Nat) (ms : List (Option Nat)) (above below : List String),
    genopStep t pos d = .ok (op, pos') → ArgIs op ra →
    markObj ∈ op.info.before → s.markstack = mp :: ms → s.stack = above ++ markObj :: below →
    markObj ∉ above →
    disStepIO w th il ann s op ⟨o, memo⟩ =
      if below.length < op.info.before.idxOf markObj then
        stepErr w o memo memo (posW th op.pos)
          [(lineSpec th il ann s.annocol s.markstack.length op.info ra (some (markText mp))).1, "\n"]
          (.valueError s!"tries to pop {op.info.before.idxOf markObj} items from stack with only {below.length} items")
      else
        stepOk w o memo memo (posW th op.pos)
          [(lineSpec th il ann s.annocol s.markstack.length op.info ra (some (markText mp))).1, "\n"]
          { stack := op.info.after.reverse ++ below.drop (op.info.before.idxOf markObj),
            maxproto := max s.maxproto (op.info.proto : Int), markstack := ms,
            annocol := (lineSpec th il ann s.annocol s.markstack.length op.info ra (some (markText mp))).2 }) ∧
  -- popmark
  (∀ {σ : Type} (w : Writer σ) (th : PTheme) (il ann : Int) (s : DisS) (o : σ)
      (memo : List (Int × String)) (t : Bool) (pos : Nat) (d : Bytes) (op : GenOp) (pos' : Nat)
      (mp : Option Nat) (ms : List (Option Nat)) (below : List String),
    genopStep t pos d = .ok (op, pos') → op.info.name = "POP" →
    s.markstack = mp :: ms → s.stack = markObj :: below →
    disStepIO w th il ann s op ⟨o, memo⟩ =
      stepOk w o memo memo (posW th op.pos)
        [(lineSpec th il ann s.annocol s.markstack.length op.info none (some (markText mp))).1, "\n"]
        { stack := below, maxproto := max s.maxproto (op.info.proto : Int), markstack := ms,
          annocol := (lineSpec th il ann s.annocol s.markstack.length op.info none (some (markText mp))).2 }) ∧
  -- put
  (∀ {σ : Type} (w : Writer σ) (th : PTheme) (il ann : Int) (s : DisS) (o : σ)
      (memo : List (Int × String)) (t : Bool) (pos : Nat) (d : Bytes) (op : GenOp) (pos' : Nat)
      (ra : Option (String × Bool)) (x : String) (r : List String),
    genopStep t pos d = .ok (op, pos') → ArgIs op ra →
    putName op.info.name = true → op.info.name ≠ "MEMOIZE" → s.stack = x :: r → x ≠ markObj →
    disStepIO w th il ann s op ⟨o, memo⟩ =
      stepOk w o memo (memoStore memo (memoKey op.arg) x) (posW th op.pos)
        [(lineSpec th il ann s.annocol s.markstack.length op.info ra none).1, "\n"]
        { stack := s.stack, maxproto := max s.maxproto (op.info.proto : Int), markstack := s.markstack,
          annocol := (lineSpec th il ann s.annocol s.markstack.length op.info ra none).2 }) ∧
  -- memoize
  (∀ {σ : Type} (w : Writer σ) (th : PTheme) (il ann : Int) (s : DisS) (o : σ)
      (memo : List (Int × String)) (t : Bool) (pos : Nat) (d : Bytes) (op : GenOp) (pos' : Nat)
      (x : String) (r : List String),
    genopStep t pos d = .ok (op, pos') → op.info.name = "MEMOIZE" → s.stack = x :: r →
    x ≠ markObj →
    disStepIO w th il ann s op ⟨o, memo⟩ =
      stepOk w o memo (memoStore memo memo.length x) (posW th op.pos)
        [(lineSpec th il ann s.annocol s.markstack.length op.info none
          (some ("(as " ++ toString (memo.length : Int) ++ ")"))).1, "\n"]
        { stack := "any" :: r, maxproto := max s.maxproto (op.info.proto : Int), markstack := s.markstack,
          annocol := (lineSpec th il ann s.annocol s.markstack.length op.info none
            (some ("(as " ++ toString (memo.length : Int) ++ ")"))).2 }) ∧
  -- get
  (∀ {σ : Type} (w : Writer σ) (th : PTheme) (il ann : Int) (s : DisS) (o : σ)
      (memo : List (Int × String)) (t : Bool) (pos : Nat) (d : Bytes) (op : GenOp) (pos' : Nat)
      (ra : Option (String × Bool)) (v : String),
    genopStep t pos d = .ok (op, pos') → ArgIs op ra →
    getName op.info.name = true → memo.lookup (memoKey op.arg) = some v →
    disStepIO w th il ann s op ⟨o, memo⟩ =
      stepOk w o memo memo (posW th op.pos)
        [(lineSpec th il ann s.annocol s.markstack.length op.info ra none).1, "\n"]
        { stack := v :: s.stack, maxproto := max s.maxproto (op.info.proto : Int),
          markstack := if v = markObj then op.pos :: s.markstack else s.markstack,
          annocol := (lineSpec th il ann s.annocol s.markstack.length op.info ra none).2 }) ∧
  -- end
  (∀ {σ : Type} (w : Writer σ) (th : PTheme) (s : DisS) (o : σ) (memo : List (Int × String)),
    disEndIO w th s ⟨o, memo⟩ =
      match runWrites w o ["highest protocol among opcodes =", " ", th.proto ++ toString s.maxproto ++ th.reset, "\n"] with
      | (o', some e) => .error (e, ⟨o', memo⟩)
      | (o', none) =>
        if s.stack = [] then .ok ((), ⟨o', memo⟩)
        else .error (.valueError s!"stack not empty after STOP: [{", ".intercalate s.stack.reverse}]", ⟨o', memo⟩)) ∧
  -- run
  (∀ {σ : Type} (w : Writer σ) (theme : DIO σ PTheme) (b : Bool) (d : Bytes) (memo : List (Int × String))
      (il ann : Int) (o : σ) (ops : List GenOp),
    genops b d = .ok ops →
    disIO w theme (if b then .yes else .no) d memo il ann o =
      match (do let t ← theme; runOps w t il ann ops { annocol := ann } : DIO σ Unit) ⟨o, memo⟩ with
      | .ok ((), st) => (st, none)
      | .error (e, st) => (st, some e)) ∧
  (∀ {σ : Type} (w : Writer σ) (theme : DIO σ PTheme) (tell : TellMode) (d : Bytes)
      (memo : List (Int × String)) (il ann : Int) (o : σ) (e : PyExc) (st : DW σ),
    theme ⟨o, memo⟩ = .error (e, st) → disIO w theme tell d memo il ann o = (st, some e)) ∧
  (∀ {σ : Type} (w : Writer σ) (theme : DIO σ PTheme) (d : Bytes) (memo : List (Int × String))
      (il ann : Int) (o : σ) (e : PyExc) (th : PTheme) (st : DW σ),
    theme ⟨o, memo⟩ = .ok (th, st) → disIO w theme (.raises e) d memo il ann o = (st, some e)) ∧
  -- bridge
  (∀ (t : Bool) (d : Bytes) (memo : List (Int × String)) (i a : Nat),
    let r := disIO strW (pure PTheme.none) (if t then .yes else .no) d memo (i : Int) (a : Int) ""
    (r.1.out, r.2) = dis t d memo i a)

theorem disExact_proven : DisExact := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro σ w th il ann s o memo t pos d op pos' ra hg har h1 h2 hp hgn hlen
    have hm := markPhase_pass op.info s.stack s.markstack h1 h2
    have hk := memoPhase_other op.info op.arg s.stack memo none none hp hgn
    rw [step_shape w th il ann s op o memo _ _ ra hm hk har rfl]
    dsimp only
    unfold stackEff
    rw [if_neg (by omega)]
    simp only [List.contains_iff_mem]
  · intro σ w th il ann s o memo t pos d op pos' ra mp ms above below hg har hb hms hst hab
    obtain ⟨hmem, _, _, _⟩ := genopStep_ok_info hg
    obtain ⟨hpn, hgn⟩ := table_mark_not_memo op.info hmem hb
    have hna := table_mark_after op.info hmem hb
    have hc : op.info.before.contains markObj = true := by simp [List.contains_iff_mem, hb]
    have hm : markPhase op.info s.stack s.markstack =
        .ok ⟨below, ms, op.info.before.idxOf markObj, some (markText mp), none⟩ := by
      unfold markPhase
      rw [if_pos (by simp [hc, hb]), hms, hst, popToMark_split above below hab]
      simp [hc, hb]
    have hk := memoPhase_other op.info op.arg below memo (some (markText mp)) none hpn hgn
    rw [step_shape w th il ann s op o memo _ _ ra hm hk har rfl]
    dsimp only
    unfold stackEff
    have hna' : op.info.after.contains markObj = false := by
      simpa [List.contains_iff_mem] using hna
    by_cases hlt : below.length < op.info.before.idxOf markObj
    · rw [if_pos hlt, if_pos hlt]
    · rw [if_neg hlt, if_neg hlt]
      simp only [hna', Bool.false_eq_true, if_false]
  · intro σ w th il ann s o memo t pos d op pos' mp ms below hg hn hms hst
    obtain ⟨hmem, harg, _, _⟩ := genopStep_ok_info hg
    obtain ⟨hb, ha, hag⟩ := table_pop2 op.info hmem hn
    have hnone : op.arg = none := harg hag
    have har : ArgIs op none := by simp [ArgIs, hnone]
    have hm : markPhase op.info s.stack s.markstack = .ok ⟨below, ms, 0, some (markText mp), none⟩ := by
      unfold markPhase
      rw [hb, hn, hst, hms]
      simp [popToMark, markObj]
    have hk := memoPhase_other op.info op.arg below memo (some (markText mp)) none
      (by rw [hn]; decide) (by rw [hn]; decide)
    rw [step_shape w th il ann s op o memo _ _ none hm hk har rfl]
    dsimp only
    unfold stackEff
    rw [ha]
    simp
  · intro σ w th il ann s o memo t pos d op pos' ra x r hg har hp hnm hst hx
    obtain ⟨hmem, _, _, _⟩ := genopStep_ok_info hg
    obtain ⟨h1, h2, h3⟩ := table_memo_no_mark op.info hmem (Or.inl hp)
    obtain ⟨hb, ha⟩ := table_put op.info hmem hp hnm
    have hm := markPhase_pass op.info s.stack s.markstack h1 (fun c => h2 c.1)
    have hk : memoPhase op.info op.arg s.stack memo none none =
        .ok ⟨memoStore memo (memoKey op.arg) x, op.info.after, none, none⟩ := by
      unfold memoPhase
      unfold putName at hp
      have hnm' : (op.info.name == "MEMOIZE") = false := by simpa using hnm
      have hx' : (x == markObj) = false := by simpa using hx
      simp only [Bool.or_eq_true, beq_iff_eq] at hp
      rcases hp with ((h | h) | h) | h
      · simp [h, hst, hx']
      · simp [h, hst, hx']
      · simp [h, hst, hx']
      · exact absurd h hnm
    rw [step_shape w th il ann s op o memo _ _ ra hm hk har rfl]
    dsimp only
    unfold stackEff
    rw [hb, ha]
    simp
  · intro σ w th il ann s o memo t pos d op pos' x r hg hn hst hx
    obtain ⟨hmem, harg, _, _⟩ := genopStep_ok_info hg
    obtain ⟨hb, ha, hag, hp⟩ := table_memoize op.info hmem hn
    have hnone : op.arg = none := harg hag
    have har : ArgIs op none := by simp [ArgIs, hnone]
    obtain ⟨h1, h2, _⟩ := table_memo_no_mark op.info hmem (Or.inl hp)
    have hm := markPhase_pass op.info s.stack s.markstack h1 (fun c => h2 c.1)
    have hk : memoPhase op.info op.arg s.stack memo none none =
        .ok ⟨memoStore memo memo.length x, op.info.after,
          some ("(as " ++ toString (memo.length : Int) ++ ")"), none⟩ := by
      unfold memoPhase
      unfold putName at hp
      have hx' : (x == markObj) = false := by simpa using hx
      simp only [hp, if_true, hn, hst, hx', beq_self_eq_true, Bool.false_eq_true, if_false]
      rfl
    rw [step_shape w th il ann s op o memo _ _ none hm hk har rfl]
    dsimp only
    unfold stackEff
    rw [hb, ha, hst]
    simp [markObj]
  · intro σ w th il ann s o memo t pos d op pos' ra v hg har hgn hl
    obtain ⟨hmem, _, _, _⟩ := genopStep_ok_info hg
    obtain ⟨h1, h2, h3⟩ := table_memo_no_mark op.info hmem (Or.inr hgn)
    have hp : putName op.info.name = false := by
      cases hpn : putName op.info.name
      · rfl
      · exact absurd ⟨hpn, hgn⟩ h3
    obtain ⟨hb, ha⟩ := table_get op.info hmem hgn
    have hm := markPhase_pass op.info s.stack s.markstack h1 (fun c => h2 c.1)
    have hk : memoPhase op.info op.arg s.stack memo none none = .ok ⟨memo, [v], none, none⟩ := by
      unfold memoPhase
      unfold putName at hp
      unfold getName at hgn
      simp only [hp, hgn, Bool.false_eq_true, if_false, if_true, hl]
    rw [step_shape w th il ann s op o memo _ _ ra hm hk har rfl]
    dsimp only
    unfold stackEff
    rw [hb]
    by_cases hv : v = markObj
    · subst hv; simp
    · have : ([v].contains markObj) = false := by simpa [List.contains_iff_mem] using Ne.symm hv
      have hv' : ¬ markObj = v := fun h => hv h.symm
      simp [this, hv, hv']
  · intro σ w th s o memo
    unfold disEndIO
    rw [dBind, dPrint_eq]
    simp only [List.intersperse_cons₂, List.intersperse_singleton, List.cons_append, List.singleton_append,
      List.nil_append]
    cases runWrites w o ["highest protocol among opcodes =", " ", th.proto ++ toString s.maxproto ++ th.reset, "\n"] with
    | mk o' e =>
      cases e with
      | some e => rfl
      | none =>
        dsimp only
        by_cases h : s.stack = []
        · rw [if_pos h, if_pos (by simp [h])]; rfl
        · rw [if_neg h, if_neg (by simpa using h)]; rfl
  · intro σ w theme b d memo il ann o ops h
    unfold genops at h
    cases hq : genopsLoop b (d.length + 1) 0 d with
    | error x => rw [hq] at h; cases h
    | ok q =>
      obtain ⟨ops', e⟩ := q
      rw [hq] at h
      cases h
      unfold disIO
      dsimp only
      rw [dBind, dBind]
      cases theme ⟨o, memo⟩ with
      | error x => rfl
      | ok r =>
        obtain ⟨th, st⟩ := r
        dsimp only
        have hr : disRun w th (if b then .yes else .no) il ann d =
            disLoopIO w th b il ann d (d.length + 1) 0 { annocol := ann } := by
          cases b <;> rfl
        rw [hr, disLoopIO_genops w th b il ann d _ 0 ops e _ hq]
        rfl
  · intro σ w theme tell d memo il ann o e st h
    unfold disIO
    dsimp only
    rw [dBind, h]
  · intro σ w theme d memo il ann o e th st h
    unfold disIO
    dsimp only
    rw [dBind, h]
    rfl
  · exact disIO_bridge

/-- `out.write` that records its argument and raises `OSError('boom')` on its third call. -/
def failThird : Writer (List String) := fun ws x =>
  if ws.length = 2 then (ws, some (.named "OSError" "boom")) else (ws ++ [x], none)

/-- `dis` on concrete pickles, each run on 3.15.2 with `io.StringIO` (colour forced through
`get_theme`) or the recording writer: the full text, the memo afterwards and the exception. -/
def DisWitness : Prop :=
  (let r := disIO strW (pure PTheme.none) .yes [0x28, 0x6c, 0x70, 0x30, 0x0a, 0x67, 0x30, 0x0a, 0x61, 0x2e] [] 4 0 ""
   (r.1.out, r.1.memo, r.2) = ("    0: (    MARK\n    1: l        LIST       (MARK at 0)\n    2: p    PUT        0\n    5: g    GET        0\n    8: a    APPEND\n    9: .    STOP\nhighest protocol among opcodes = 0\n", [(0, "list")], none)) ∧
  (let r := disIO strW (pure PTheme.dflt) .yes [0x28, 0x6c, 0x70, 0x30, 0x0a, 0x67, 0x30, 0x0a, 0x61, 0x2e] [] 4 30 ""
   (r.1.out, r.2) = ("\x1b[90m    0:\x1b[0m \x1b[36m(   \x1b[0m \x1b[90mMARK\x1b[0m                      \x1b[90mPush markobject onto the stack.\x1b[0m\n\x1b[90m    1:\x1b[0m \x1b[36ml   \x1b[0m     \x1b[94mLIST\x1b[0m       \x1b[90m(MARK at 0)\x1b[0m \x1b[90mBuild a list out of the topmost stack slice, after markobject.\x1b[0m\n\x1b[90m    2:\x1b[0m \x1b[36mp   \x1b[0m \x1b[35mPUT\x1b[0m        \x1b[33m0\x1b[0m               \x1b[90mStore the stack top into the memo.  The stack is not popped.\x1b[0m\n\x1b[90m    5:\x1b[0m \x1b[36mg   \x1b[0m \x1b[35mGET\x1b[0m        \x1b[33m0\x1b[0m               \x1b[90mRead an object from the memo and push it on the stack.\x1b[0m\n\x1b[90m    8:\x1b[0m \x1b[36ma   \x1b[0m \x1b[94mAPPEND\x1b[0m                     \x1b[90mAppend an object to a list.\x1b[0m\n\x1b[90m    9:\x1b[0m \x1b[36m.   \x1b[0m \x1b[1;31mSTOP\x1b[0m                       \x1b[90mStop the unpickling machine.\x1b[0m\nhighest protocol among opcodes = \x1b[33m0\x1b[0m\n", none)) ∧
  (let r := disIO strW (pure PTheme.none) .yes [0x4e, 0x2e] [] 4 0 ""
   (r.1.out, r.2) = ("    0: N    NONE\n    1: .    STOP\nhighest protocol among opcodes = 0\n", none)) ∧
  (let r := disIO strW (pure PTheme.none) .yes [0x4e, 0x4e, 0x70, 0x30, 0x0a, 0x2e] [] 4 0 ""
   (r.1.out, r.1.memo, r.2) = ("    0: N    NONE\n    1: N    NONE\n    2: p    PUT        0\n    5: .    STOP\nhighest protocol among opcodes = 0\n", [(0, "None")],
     some (.valueError "stack not empty after STOP: [None]"))) ∧
  (let r := disIO failThird (pure PTheme.none) .yes [0x4e, 0x2e] [] 4 0 []
   (r.1.out, r.2) = (["    0:", " "], some (.named "OSError" "boom")))

theorem disWitness_proven : DisWitness := by
  unfold DisWitness
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

end PyLean.Pickle

namespace PyLean.Pickle

/-- `dis` on every opcode that passes its checks and on the whole run (`DisExact`), and on
the concrete pickles of `DisWitness`. -/
def DisWhole : Prop := DisExact ∧ DisWitness

theorem disWhole_proven : DisWhole := ⟨disExact_proven, disWitness_proven⟩

end PyLean.Pickle

import PyLean.Pickle.ToolsDisIO
import PyLean.Pickle.ToolsDis

/-!
The `dis` of `ToolsDisIO.lean` (theme, `out.write` callback, memo in the state), with
the colourless theme and a string buffer, is the `dis` of `Tools.lean`: the same text and
the same exception. So `DisChecks`, `DisFollowsGenops` and `DisNoIndexError` hold of the
3.15.2 body as mirrored there.
-/

namespace PyLean.Pickle

open PyLean

theorem dBind {σ α β : Type} (m : DIO σ α) (f : α → DIO σ β) (st : DW σ) :
    (m >>= f) st = (match m st with
      | .ok (a, st') => f a st'
      | .error e => .error e) := by
  simp only [Bind.bind, StateT.bind, Except.bind]
  cases m st <;> rfl

theorem dPure {σ α : Type} (a : α) (st : DW σ) : (pure a : DIO σ α) st = .ok (a, st) := rfl

/-- The writes in order. -/
def catS : List String → String
  | [] => ""
  | x :: r => x ++ catS r

theorem dWrites_strW (xs : List String) (st : DW String) :
    dWrites strW xs st = .ok ((), { st with out := st.out ++ catS xs }) := by
  induction xs generalizing st with
  | nil => simp [dWrites, dPure, catS]
  | cons x r ih =>
    rw [dWrites, dBind]
    show dWrites strW r { st with out := st.out ++ x } = _
    rw [ih]
    simp [catS, String.append_assoc]

theorem dPrint_strW (xs : List String) (e : String) (st : DW String) :
    dPrint strW xs e st = .ok ((), { st with out := st.out ++ catS (xs.intersperse " " ++ [e]) }) :=
  dWrites_strW _ st

theorem one_space : " ".length = 1 := rfl

theorem posPrint_strW (p : Option Nat) (st : DW String) :
    posPrint strW PTheme.none p st = .ok ((), { st with out := st.out ++ posText p }) := by
  cases p with
  | none => simp [posPrint, posText, dPure]
  | some n =>
    simp only [posPrint, dPrint_strW, posText]
    simp [catS, PTheme.none, String.append_assoc]

theorem spaces_length (n : Nat) : (spaces n).length = n := by
  simp [spaces, String.length_ofList]

theorem opColor_none (name : String) : opColor PTheme.none name = ("", "") := by
  unfold opColor
  cases h : opAttr PTheme.none name with
  | none => rfl
  | some c =>
    have : c = "" := by
      unfold opAttr at h
      repeat' split at h
      all_goals first | (cases h; rfl) | cases h
    subst this
    rfl

theorem lineHead_none (i : Nat) (s : DisSt) (op : GenOp) :
    lineHead PTheme.none (i : Int) s.markstack.length op.info = (disLine i s op, (disLine i s op).length) := by
  simp only [lineHead, opColor_none, disLine, Int.toNat_natCast]
  simp [PTheme.none, String.append_assoc, spaces_length, one_space]
  omega

theorem argTextC_none (info : OpInfo) (arg : Option TV) (mm : Option String) (line : String) :
    argTextC PTheme.none info arg mm line line.length =
      match argText info arg mm line with
      | .ok l => .ok (l, l.length)
      | .error e => .error e := by
  unfold argTextC argText
  by_cases h : (arg.isNone && mm.isNone) = true
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]
    cases arg with
    | none =>
      simp only [argPiece, bind, Except.bind, pure, Except.pure]
      cases mm with
      | none => simp at h
      | some m => simp [PTheme.none, String.append_assoc, spaces_length, one_space]; omega
    | some a =>
      simp only [argPiece, bind, Except.bind, pure, Except.pure]
      cases argRepr info.name a with
      | error e => rfl
      | ok r =>
        cases mm with
        | none => simp [PTheme.none, String.append_assoc, spaces_length, one_space]; omega
        | some m => simp [PTheme.none, String.append_assoc, spaces_length, one_space]; omega

theorem annotateC_none (info : OpInfo) (a col : Nat) (l : String) :
    annotateC PTheme.none info (a : Int) (col : Int) l l.length =
      ((annotateLine info a col l).1, ((annotateLine info a col l).2 : Int)) := by
  unfold annotateC annotateLine
  by_cases ha : a = 0
  · subst ha; simp
  · have ha' : ¬((a : Int) = 0) := by omega
    rw [if_neg ha', if_neg ha]
    have hsp : ((col : Int) - (l.length : Int)).toNat = col - l.length := by omega
    simp only [hsp, PTheme.none, String.append_empty, String.length_append, spaces_length, one_space]
    refine Prod.ext rfl ?_
    dsimp only
    split <;> split <;> omega

/-- The emulated state of `Tools.lean` as the state of `ToolsDisIO.lean`. -/
def toS (s : DisSt) : DisS :=
  { stack := s.stack, maxproto := s.maxproto, markstack := s.markstack, annocol := (s.annocol : Int) }

/-- One round: the same outcome, the same text. -/
theorem disStep_bridge (i a : Nat) (s : DisSt) (op : GenOp) :
    (∀ s', disStep i a s op = .ok s' →
      disStepIO strW PTheme.none (i : Int) (a : Int) (toS s) op ⟨s.out, s.memo⟩ =
        .ok (toS s', ⟨s'.out, s'.memo⟩)) ∧
    (∀ e out, disStep i a s op = .error (e, out) →
      ∃ m, disStepIO strW PTheme.none (i : Int) (a : Int) (toS s) op ⟨s.out, s.memo⟩ =
        .error (e, ⟨out, m⟩)) := by
  have hstep : disStepIO strW PTheme.none (i : Int) (a : Int) (toS s) op ⟨s.out, s.memo⟩ =
      match markPhase op.info s.stack s.markstack with
      | .error e => .error (e, ⟨s.out ++ posText op.pos, s.memo⟩)
      | .ok m =>
        match memoPhase op.info op.arg m.stack s.memo m.markmsg m.errormsg with
        | .error e => .error (e, ⟨s.out ++ posText op.pos, s.memo⟩)
        | .ok k =>
          match argText op.info op.arg k.markmsg (disLine i s op) with
          | .error e => .error (e, ⟨s.out ++ posText op.pos, k.memo⟩)
          | .ok l =>
            let o := s.out ++ posText op.pos ++ (annotateLine op.info a s.annocol l).1 ++ "\n"
            match k.errormsg with
            | some msg => .error (.valueError msg, ⟨o, k.memo⟩)
            | none =>
              match stackEff m.stack m.markstack m.numtopop k.after op.pos with
              | .error e => .error (e, ⟨o, k.memo⟩)
              | .ok (st, ms) =>
                .ok ({ stack := st, maxproto := max s.maxproto (op.info.proto : Int), markstack := ms,
                       annocol := ((annotateLine op.info a s.annocol l).2 : Int) }, ⟨o, k.memo⟩) := by
    unfold disStepIO
    rw [dBind, posPrint_strW]
    dsimp only
    rw [show (toS s).stack = s.stack from rfl, show (toS s).markstack = s.markstack from rfl,
      show (toS s).annocol = (s.annocol : Int) from rfl, show (toS s).maxproto = s.maxproto from rfl,
      lineHead_none]
    rw [dBind]
    cases markPhase op.info s.stack s.markstack with
    | error e => rfl
    | ok m =>
      dsimp only [dLift]
      rw [dBind]
      dsimp only [getMemo]
      rw [dBind]
      cases memoPhase op.info op.arg m.stack s.memo m.markmsg m.errormsg with
      | error e => rfl
      | ok k =>
        dsimp only [dLift]
        rw [dBind]
        dsimp only [setMemo]
        rw [dBind, argTextC_none]
        cases argText op.info op.arg k.markmsg (disLine i s op) with
        | error e => rfl
        | ok l =>
          dsimp only [dLift]
          rw [annotateC_none, dBind, dPrint_strW]
          dsimp only
          unfold disFinish
          cases k.errormsg with
          | some msg =>
            simp [dThrow, catS, String.append_assoc]
          | none =>
            dsimp only
            rw [dBind]
            cases stackEff m.stack m.markstack m.numtopop k.after op.pos with
            | error e => simp [dLift, catS, String.append_assoc]
            | ok r =>
              obtain ⟨st, ms⟩ := r
              simp [dLift, dPure, catS, String.append_assoc, toS]
  rw [hstep]
  unfold disStep
  have hout : (match op.pos with
      | some p => s.out ++ fmt5 p ++ ": "
      | none => s.out) = s.out ++ posText op.pos := by
    cases op.pos <;> simp [posText, String.append_assoc]
  simp only [bind, Except.bind, dmLift, hout]
  constructor
  · intro s' h
    cases hm : markPhase op.info s.stack s.markstack with
    | error e => rw [hm] at h; cases h
    | ok m =>
      rw [hm] at h
      dsimp only at h ⊢
      cases hk : memoPhase op.info op.arg m.stack s.memo m.markmsg m.errormsg with
      | error e => rw [hk] at h; cases h
      | ok k =>
        rw [hk] at h
        dsimp only at h ⊢
        have hl : pad4 (codeRepr op.info.code) ++ " " ++ spaces (i * s.markstack.length) ++ op.info.name =
            disLine i s op := rfl
        rw [hl] at h
        cases hl2 : argText op.info op.arg k.markmsg (disLine i s op) with
        | error e => rw [hl2] at h; cases h
        | ok l =>
          rw [hl2] at h
          dsimp only at h ⊢
          cases he : k.errormsg with
          | some msg => rw [he] at h; cases h
          | none =>
            rw [he] at h
            dsimp only at h ⊢
            unfold stackPhase at h
            unfold stackEff
            by_cases hlt : m.stack.length < m.numtopop
            · rw [if_pos hlt] at h; cases h
            · rw [if_neg hlt] at h
              rw [if_neg hlt]
              cases h
              cases hp : op.pos <;> simp_all [toS, posText, String.append_assoc]
  · intro e out h
    cases hm : markPhase op.info s.stack s.markstack with
    | error e' =>
      rw [hm] at h
      cases h
      refine ⟨s.memo, ?_⟩
      cases hp : op.pos <;> simp_all [posText, String.append_assoc]
    | ok m =>
      rw [hm] at h
      dsimp only at h ⊢
      cases hk : memoPhase op.info op.arg m.stack s.memo m.markmsg m.errormsg with
      | error e' =>
        rw [hk] at h
        cases h
        refine ⟨s.memo, ?_⟩
        cases hp : op.pos <;> simp_all [posText, String.append_assoc]
      | ok k =>
        rw [hk] at h
        dsimp only at h ⊢
        have hl : pad4 (codeRepr op.info.code) ++ " " ++ spaces (i * s.markstack.length) ++ op.info.name =
            disLine i s op := rfl
        rw [hl] at h
        cases hl2 : argText op.info op.arg k.markmsg (disLine i s op) with
        | error e' =>
          rw [hl2] at h
          cases h
          refine ⟨k.memo, ?_⟩
          cases hp : op.pos <;> simp_all [posText, String.append_assoc]
        | ok l =>
          rw [hl2] at h
          dsimp only at h ⊢
          cases he : k.errormsg with
          | some msg =>
            rw [he] at h
            cases h
            refine ⟨k.memo, ?_⟩
            cases hp : op.pos <;> simp_all [posText, String.append_assoc]
          | none =>
            rw [he] at h
            dsimp only at h ⊢
            unfold stackPhase at h
            unfold stackEff
            by_cases hlt : m.stack.length < m.numtopop
            · rw [if_pos hlt] at h
              rw [if_pos hlt]
              cases h
              refine ⟨k.memo, ?_⟩
              cases hp : op.pos <;> simp_all [posText, String.append_assoc]
            · rw [if_neg hlt] at h; cases h

theorem disEnd_bridge (s : DisSt) :
    disEndIO strW PTheme.none (toS s) ⟨s.out, s.memo⟩ =
      match disEnd s with
      | (out, none) => .ok ((), ⟨out, s.memo⟩)
      | (out, some e) => .error (e, ⟨out, s.memo⟩) := by
  unfold disEndIO disEnd
  rw [dBind, dPrint_strW]
  have ht : catS (["highest protocol among opcodes =",
      PTheme.none.proto ++ toString (toS s).maxproto ++ PTheme.none.reset].intersperse " " ++ ["\n"]) =
      s!"highest protocol among opcodes = {s.maxproto}\n" := by
    simp [catS, PTheme.none, toS, String.append_assoc]
    rfl
  dsimp only
  rw [ht]
  have hst : (toS s).stack = s.stack := rfl
  rw [hst]
  by_cases h : s.stack.isEmpty = true
  · rw [if_pos h, if_pos h]; rfl
  · rw [if_neg h, if_neg h]; rfl

/-- The loop: the same text and the same exception. -/
theorem disLoop_bridge (t : Bool) (i a : Nat) (d : Bytes) :
    ∀ (f pos : Nat) (s : DisSt),
      (∀ out, disLoop t i a d f pos s = (out, none) →
        ∃ m, disLoopIO strW PTheme.none t (i : Int) (a : Int) d f pos (toS s) ⟨s.out, s.memo⟩ =
          .ok ((), ⟨out, m⟩)) ∧
      (∀ out e, disLoop t i a d f pos s = (out, some e) →
        ∃ m, disLoopIO strW PTheme.none t (i : Int) (a : Int) d f pos (toS s) ⟨s.out, s.memo⟩ =
          .error (e, ⟨out, m⟩)) := by
  intro f
  induction f with
  | zero =>
    intro pos s
    refine ⟨fun out h => ?_, fun out e h => ?_⟩
    · simp [disLoop] at h
    · simp only [disLoop, Prod.mk.injEq, Option.some.injEq] at h
      obtain ⟨h1, h2⟩ := h
      subst h1; subst h2
      exact ⟨s.memo, rfl⟩
  | succ f ih =>
    intro pos s
    have hl : disLoopIO strW PTheme.none t (i : Int) (a : Int) d (f + 1) pos (toS s) ⟨s.out, s.memo⟩ =
        match genopStep t pos d with
        | .error e => .error (e, ⟨s.out, s.memo⟩)
        | .ok (op, pos') =>
          match disStepIO strW PTheme.none (i : Int) (a : Int) (toS s) op ⟨s.out, s.memo⟩ with
          | .error x => .error x
          | .ok (s', st) =>
            if op.info.code == oSTOP then disEndIO strW PTheme.none s' st
            else disLoopIO strW PTheme.none t (i : Int) (a : Int) d f pos' s' st := by
      rw [disLoopIO, dBind]
      cases genopStep t pos d with
      | error e => rfl
      | ok r =>
        obtain ⟨op, pos'⟩ := r
        dsimp only [dLift]
        rw [dBind]
        cases disStepIO strW PTheme.none (i : Int) (a : Int) (toS s) op ⟨s.out, s.memo⟩ with
        | error x => rfl
        | ok r =>
          obtain ⟨s', st⟩ := r
          dsimp only
          split <;> rfl
    rw [hl, disLoop]
    cases hg : genopStep t pos d with
    | error e =>
      refine ⟨fun out h => by simp at h, fun out e' h => ?_⟩
      simp only [Prod.mk.injEq, Option.some.injEq] at h
      obtain ⟨h1, h2⟩ := h
      subst h1; subst h2
      exact ⟨s.memo, rfl⟩
    | ok r =>
      obtain ⟨op, pos'⟩ := r
      dsimp only
      obtain ⟨b1, b2⟩ := disStep_bridge i a s op
      cases hd : disStep i a s op with
      | error x =>
        obtain ⟨e, out⟩ := x
        obtain ⟨m, hm⟩ := b2 e out hd
        rw [hm]
        refine ⟨fun out' h => by simp at h, fun out' e' h => ?_⟩
        simp only [Prod.mk.injEq, Option.some.injEq] at h
        obtain ⟨h1, h2⟩ := h
        subst h1; subst h2
        exact ⟨m, rfl⟩
      | ok s' =>
        rw [b1 s' hd]
        dsimp only
        by_cases hc : (op.info.code == oSTOP) = true
        · rw [if_pos hc, if_pos hc, disEnd_bridge]
          cases hde : disEnd s' with
          | mk out eo =>
            cases eo with
            | none =>
              refine ⟨fun out' h => ?_, fun out' e' h => by simp at h⟩
              simp only [Prod.mk.injEq] at h
              obtain ⟨h1, -⟩ := h
              subst h1
              exact ⟨s'.memo, rfl⟩
            | some e =>
              refine ⟨fun out' h => by simp at h, fun out' e' h => ?_⟩
              simp only [Prod.mk.injEq, Option.some.injEq] at h
              obtain ⟨h1, h2⟩ := h
              subst h1; subst h2
              exact ⟨s'.memo, rfl⟩
        · rw [if_neg hc, if_neg hc]
          exact ih pos' s'

/-- `dis` of `ToolsDisIO.lean` with the colourless theme and an `io.StringIO`: the text
and the exception of `dis` in `Tools.lean`. -/
theorem disIO_bridge (t : Bool) (d : Bytes) (memo : List (Int × String)) (i a : Nat) :
    let r := disIO strW (pure PTheme.none) (if t then .yes else .no) d memo (i : Int) (a : Int) ""
    (r.1.out, r.2) = dis t d memo i a := by
  have key := disLoop_bridge t i a d (d.length + 1) 0 { memo, annocol := a }
  have hrun : disRun strW PTheme.none (if t then .yes else .no) (i : Int) (a : Int) d =
      disLoopIO strW PTheme.none t (i : Int) (a : Int) d (d.length + 1) 0
        (toS { memo, annocol := a }) := by
    cases t <;> rfl
  simp only [disIO]
  rw [dBind, dPure]
  dsimp only
  rw [hrun]
  unfold dis
  cases hd : disLoop t i a d (d.length + 1) 0 { memo, annocol := a } with
  | mk out eo =>
    cases eo with
    | none =>
      obtain ⟨m, hm⟩ := key.1 out hd
      have : ({ out := "", memo } : DW String) = ⟨({ memo, annocol := a } : DisSt).out,
          ({ memo, annocol := a } : DisSt).memo⟩ := rfl
      rw [this, hm]
    | some e =>
      obtain ⟨m, hm⟩ := key.2 out e hd
      have : ({ out := "", memo } : DW String) = ⟨({ memo, annocol := a } : DisSt).out,
          ({ memo, annocol := a } : DisSt).memo⟩ := rfl
      rw [this, hm]

end PyLean.Pickle

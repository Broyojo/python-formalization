import PyLean.Pickle.ToolsDisBridge

/-!
What a successful opcode of `dis` does (`Lib/pickletools.py:2475-2592`, 3.15.2): the
calls to `out.write`, the text of the line with the theme and the annotation column, the
stack, memo and mark-stack effects, and the end of the run.
-/

namespace PyLean.Pickle

open PyLean

/-- Calls to `out.write` in order, stopping at the first that raises. -/
def runWrites {σ : Type} (w : Writer σ) : σ → List String → σ × Option PyExc
  | o, [] => (o, none)
  | o, x :: r =>
    match w o x with
    | (o', none) => runWrites w o' r
    | (o', some e) => (o', some e)

/-- The writes of `print(f"{t.position}{pos:5d}:{t.reset}", end=' ')` (`:2476-2477`). -/
def posW (t : PTheme) : Option Nat → List String
  | some p => [t.position ++ fmt5 p ++ ":" ++ t.reset, " "]
  | none => []

/-- The body of a line (`:2479-2557`) under theme `t`: the code, the indentation, the
coloured name, then, when there is an argument (its text `r`, and whether it is an int,
bool or float) or a mark message, the name padded to ten columns, the argument and the
message. -/
def lineBody (t : PTheme) (il : Int) (depth : Nat) (info : OpInfo) (arg : Option (String × Bool))
    (mm : Option String) : String :=
  t.opcode_code ++ pad4 (codeRepr info.code) ++ t.reset ++ " " ++ spaces (il.toNat * depth) ++
    (opColor t info.name).1 ++ info.name ++ (opColor t info.name).2 ++
    (if arg.isNone && mm.isNone then ""
     else spaces (10 - info.name.length) ++
       (match arg with
        | some (r, num) => " " ++ (if num then t.arg_number else t.arg_string) ++ r ++ t.reset
        | none => "") ++
       (match mm with
        | some m => " " ++ t.mark ++ m ++ t.reset
        | none => ""))

/-- The printed line and the next `annocol` (`:2558-2566`). The visible length is the
length of the same line without colour. -/
def lineSpec (t : PTheme) (il ann annocol : Int) (depth : Nat) (info : OpInfo)
    (arg : Option (String × Bool)) (mm : Option String) : String × Int :=
  let vis : Int := (lineBody PTheme.none il depth info arg mm).length
  if ann = 0 then (lineBody t il depth info arg mm, annocol)
  else
    (lineBody t il depth info arg mm ++ spaces (annocol - vis).toNat ++ " " ++ t.annotation ++
        info.doc ++ t.reset,
      if max vis annocol > 50 then ann else max vis annocol)

/-- `ra` is how the argument prints: `None`, or `ascii`/`repr` and whether it is a number. -/
def ArgIs (op : GenOp) (ra : Option (String × Bool)) : Prop :=
  match op.arg, ra with
  | none, none => True
  | some a, some (r, n) => argRepr op.info.name a = .ok r ∧ n = argNum a
  | _, _ => False

/-! ## Lemmas -/

theorem runWrites_append {σ : Type} (w : Writer σ) (o : σ) (xs ys : List String) :
    runWrites w o (xs ++ ys) =
      match runWrites w o xs with
      | (o', none) => runWrites w o' ys
      | (o', some e) => (o', some e) := by
  induction xs generalizing o with
  | nil => rfl
  | cons x r ih =>
    simp only [List.cons_append, runWrites]
    cases w o x with
    | mk o1 e1 => cases e1 with
      | none => exact ih o1
      | some e => rfl

theorem dWrites_eq {σ : Type} (w : Writer σ) (xs : List String) (o : σ) (m : List (Int × String)) :
    dWrites w xs ⟨o, m⟩ =
      match runWrites w o xs with
      | (o', none) => .ok ((), ⟨o', m⟩)
      | (o', some e) => .error (e, ⟨o', m⟩) := by
  induction xs generalizing o with
  | nil => rfl
  | cons x r ih =>
    rw [dWrites, dBind]
    simp only [runWrites, dWrite]
    cases w o x with
    | mk o1 e1 => cases e1 with
      | none => exact ih o1
      | some e => rfl

theorem dPrint_eq {σ : Type} (w : Writer σ) (xs : List String) (e : String) (o : σ)
    (m : List (Int × String)) :
    dPrint w xs e ⟨o, m⟩ =
      match runWrites w o (xs.intersperse " " ++ [e]) with
      | (o', none) => .ok ((), ⟨o', m⟩)
      | (o', some e) => .error (e, ⟨o', m⟩) :=
  dWrites_eq w _ o m

theorem posPrint_eq {σ : Type} (w : Writer σ) (t : PTheme) (p : Option Nat) (o : σ)
    (m : List (Int × String)) :
    posPrint w t p ⟨o, m⟩ =
      match runWrites w o (posW t p) with
      | (o', none) => .ok ((), ⟨o', m⟩)
      | (o', some e) => .error (e, ⟨o', m⟩) := by
  cases p with
  | none => rfl
  | some n => exact dPrint_eq w _ " " o m

/-- One round of `dis`, phase by phase, for any writer and theme. -/
theorem disStepIO_eq {σ : Type} (w : Writer σ) (t : PTheme) (il ann : Int) (s : DisS) (op : GenOp)
    (o : σ) (memo : List (Int × String)) :
    disStepIO w t il ann s op ⟨o, memo⟩ =
      match runWrites w o (posW t op.pos) with
      | (o1, some e) => .error (e, ⟨o1, memo⟩)
      | (o1, none) =>
        match markPhase op.info s.stack s.markstack with
        | .error e => .error (e, ⟨o1, memo⟩)
        | .ok m =>
          match memoPhase op.info op.arg m.stack memo m.markmsg m.errormsg with
          | .error e => .error (e, ⟨o1, memo⟩)
          | .ok k =>
            match argTextC t op.info op.arg k.markmsg (lineHead t il s.markstack.length op.info).1
                (lineHead t il s.markstack.length op.info).2 with
            | .error e => .error (e, ⟨o1, k.memo⟩)
            | .ok la =>
              match runWrites w o1 [(annotateC t op.info ann s.annocol la.1 la.2).1, "\n"] with
              | (o2, some e) => .error (e, ⟨o2, k.memo⟩)
              | (o2, none) =>
                match k.errormsg with
                | some msg => .error (.valueError msg, ⟨o2, k.memo⟩)
                | none =>
                  match stackEff m.stack m.markstack m.numtopop k.after op.pos with
                  | .error e => .error (e, ⟨o2, k.memo⟩)
                  | .ok (st, ms) =>
                    .ok ({ stack := st, maxproto := max s.maxproto (op.info.proto : Int),
                           markstack := ms,
                           annocol := (annotateC t op.info ann s.annocol la.1 la.2).2 },
                         ⟨o2, k.memo⟩) := by
  unfold disStepIO
  rw [dBind, posPrint_eq]
  cases runWrites w o (posW t op.pos) with
  | mk o1 e1 =>
    cases e1 with
    | some e => rfl
    | none =>
      dsimp only
      rw [dBind]
      cases markPhase op.info s.stack s.markstack with
      | error e => rfl
      | ok m =>
        dsimp only [dLift]
        rw [dBind]
        dsimp only [getMemo]
        rw [dBind]
        cases memoPhase op.info op.arg m.stack memo m.markmsg m.errormsg with
        | error e => rfl
        | ok k =>
          dsimp only [dLift]
          rw [dBind]
          dsimp only [setMemo]
          rw [dBind]
          cases argTextC t op.info op.arg k.markmsg (lineHead t il s.markstack.length op.info).1
              (lineHead t il s.markstack.length op.info).2 with
          | error e => rfl
          | ok la =>
            dsimp only [dLift]
            rw [dBind, dPrint_eq]
            simp only [List.intersperse_singleton, List.singleton_append]
            cases runWrites w o1 [(annotateC t op.info ann s.annocol la.1 la.2).1, "\n"] with
            | mk o2 e2 =>
              cases e2 with
              | some e => rfl
              | none =>
                dsimp only
                unfold disFinish
                cases k.errormsg with
                | some msg => rfl
                | none =>
                  dsimp only
                  rw [dBind]
                  cases stackEff m.stack m.markstack m.numtopop k.after op.pos with
                  | error e => rfl
                  | ok r => rfl

theorem spaces_len (n : Nat) : (spaces n).length = n := by
  simp [spaces, String.length_ofList]

theorem lineHead_snd (t : PTheme) (il : Int) (d : Nat) (info : OpInfo) :
    (lineHead t il d info).2 = (lineHead PTheme.none il d info).1.length := by
  simp only [lineHead, opColor_none]
  simp [PTheme.none, spaces_len, one_space]

/-- The line the model prints is `lineSpec`. -/
theorem line_eq (t : PTheme) (il ann annocol : Int) (d : Nat) (op : GenOp) (ra : Option (String × Bool))
    (mm : Option String) (har : ArgIs op ra) :
    (match argTextC t op.info op.arg mm (lineHead t il d op.info).1 (lineHead t il d op.info).2 with
     | .ok la => some (annotateC t op.info ann annocol la.1 la.2)
     | .error _ => none) = some (lineSpec t il ann annocol d op.info ra mm) := by
  have hv := lineHead_snd t il d op.info
  generalize hhd : lineHead t il d op.info = hd at hv
  obtain ⟨line, vis⟩ := hd
  have hl : line = t.opcode_code ++ pad4 (codeRepr op.info.code) ++ t.reset ++ " " ++
      spaces (il.toNat * d) ++ (opColor t op.info.name).1 ++ op.info.name ++ (opColor t op.info.name).2 := by
    simp only [lineHead, Prod.mk.injEq] at hhd; exact hhd.1.symm
  have hl0 : (lineHead PTheme.none il d op.info).1 = lineBody PTheme.none il d op.info none none := by
    simp [lineHead, lineBody, opColor_none, PTheme.none]
  dsimp only at hv
  rw [hl0] at hv
  -- the argument text
  have key : ∃ la, argTextC t op.info op.arg mm line vis = .ok la ∧
      la.1 = lineBody t il d op.info ra mm ∧ (la.2 : Int) = (lineBody PTheme.none il d op.info ra mm).length := by
    unfold argTextC
    cases harg : op.arg with
    | none =>
      cases ra with
      | some p => simp [ArgIs, harg] at har
      | none =>
        cases mm with
        | none =>
          refine ⟨(line, vis), rfl, ?_, ?_⟩
          · simp [lineBody, hl]
          · simp only [hv]
        | some m =>
          refine ⟨_, rfl, ?_, ?_⟩
          · simp [lineBody, hl, argPiece, String.append_assoc]
          · simp only [hv, lineBody, argPiece]
            simp [PTheme.none, spaces_len, one_space, String.append_assoc]
            omega
    | some a =>
      cases ra with
      | none => simp [ArgIs, harg] at har
      | some p =>
        obtain ⟨r, n⟩ := p
        simp only [ArgIs, harg] at har
        obtain ⟨hr, hn⟩ := har
        subst hn
        cases mm with
        | none =>
          refine ⟨_, by simp [argPiece, hr]; rfl, ?_, ?_⟩
          · simp [lineBody, hl, String.append_assoc]
          · simp only [hv, lineBody]
            simp [PTheme.none, spaces_len, one_space, String.append_assoc]
            omega
        | some m =>
          refine ⟨_, by simp [argPiece, hr]; rfl, ?_, ?_⟩
          · simp [lineBody, hl, String.append_assoc]
          · simp only [hv, lineBody]
            simp [PTheme.none, spaces_len, one_space, String.append_assoc]
            omega
  obtain ⟨la, h1, h2, h3⟩ := key
  rw [h1]
  dsimp only
  unfold annotateC lineSpec
  rw [h2, h3]

end PyLean.Pickle

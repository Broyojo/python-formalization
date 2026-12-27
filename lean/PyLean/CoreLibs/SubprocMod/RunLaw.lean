import PyLean.CoreLibs.SubprocMod.Run
import PyLean.CoreLibs.SubprocMod.Cmd
import PyLean.CoreLibs.SubprocMod.Popen
import PyLean.CoreLibs.SubprocMod.Posix
import PyLean.CoreLibs.SubprocMod.WaitWorld

/-! The output in the exceptions of `run(args, capture_output=True, timeout=t, check=True)`: `run`, `communicate`, `_communicate` and `_check_timeout` are the mirrored bodies. -/

set_option linter.unusedVariables false

namespace PyLean.CoreLibs.SubprocMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (cs)

/-- What the loop over the pipes has read until it ended, whether that was the end of both, whether the child ends in time after that, and its status -/
structure Talk where
  out : List Txt
  err : List Txt
  done : Bool
  ends : Bool
  status : Int
def Talk.world (k : Talk) : Out' Unit where
  attr n o _ := match n, o with
    | "stdout", .obj "p" => .obj "out"
    | "stderr", .obj "p" => .obj "err"
    | "args", _ => .str (cs "args")
    | "_communication_started", _ => .bool false
    | "closed", _ => .bool false
    | "text_mode", _ => .bool false
    | _, _ => .none
  setattr _ _ _ s := s
  call n a s := match n, a with
    | "Popen(*_, **_)", _ => (.ok (.obj "p"), s)
    | "_.__enter__()", [x] => (.ok x, s)
    | "_[_]", [_, .obj "out"] => (.ok (.lst (k.out.map .str)), s)
    | "_[_]", _ => (.ok (.lst (k.err.map .str)), s)
    | "_.join(_)", [_, .lst l] => (.ok (.str (l.flatMap fun x => match x with | .str t => t | _ => [])), s)
    | "_communicate_io_posix(_, _, _, _, _, _, close_on_eof=_)", _ => (.ok (.tup [.int 0, .bool k.done]), s)
    | "_time()", _ => (.ok (.int 0), s)
    | "_ + _", [_, x] => (.ok x, s)
    | "_deadline_remaining(_)", [x] => (.ok x, s)
    | "_.wait(timeout=_)", [_, t] => if k.ends = true then (.ok (.int k.status), s) else (.error (.exc "TimeoutExpired" [.str (cs "args"), t]), s)
    | "_.poll()", _ => (.ok (.int k.status), s)
    | _, _ => (.ok .none, s)
  num _ _ _ := 0
  test _ _ _ := false
  same _ _ := false
  isExc c e := match e with | .exc d _ => c == d | _ => false
  view _ _ := none
def Talk.W1 (k : Talk) : World (Store Unit) Val := tie k.world.W "_._check_timeout(_, _, _, _, skip_check_and_raise=_)" fun a => do checkTimeout k.world.W (arg a 0, arg a 1, arg a 2, arg a 3, arg a 4, some (arg a 5)); return .none
def Talk.W2 (k : Talk) : World (Store Unit) Val := tie k.W1 "_._communicate(_, _, _)" fun a => popenTalk k.W1 (arg a 0, arg a 1, arg a 2, arg a 3)
def Talk.W3 (k : Talk) : World (Store Unit) Val := tie k.W2 "_.communicate(_, timeout=_)" fun a => popenCommunicate k.W2 (arg a 0, some (arg a 1), some (arg a 2))
/-- `run(args, capture_output=True, timeout=t, check=True)` -/
def Talk.run (k : Talk) (t : Int) : Except Val Val := (runIt k.W3 ([.str (cs "args")], none, some (.bool true), some (.int t), some (.bool true), []) ⟨(), []⟩).1
/-- The keywords `output` and `stderr` of an exception -/
def outs (o e : Val) : Val := .clo "dict" [.tup [.str (cs "output"), o], .tup [.str (cs "stderr"), e]]
/-- None if there is no piece -/
def pieces (l : List Txt) : Val := if l = [] then .none else .str l.flatten
theorem flat (l : List Txt) : (l.map Val.str).flatMap (fun x => match x with | .str t => t | _ => []) = l.flatten := by induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.flatMap_cons, ih, List.flatten_cons]
/-- A timeout before both pipes have ended gives a TimeoutExpired with all that was read, None for an output of which nothing was read. If the child ends with a status that is not 0, the CalledProcessError has the status and all of both outputs. -/
def RunOutput : Prop := ∀ (k : Talk) (t : Int), (k.done = false → k.run t = .error (.exc "TimeoutExpired" [.str (cs "args"), .int t, outs (pieces k.out) (pieces k.err)])) ∧
  (k.done = true → k.ends = true → k.status ≠ 0 → k.run t = .error (.exc "CalledProcessError" [.int k.status, .str (cs "args"), outs (.str k.out.flatten) (.str k.err.flatten)]))
/-- Each TimeoutExpired has the output that was read. -/
def TimeoutOutput : Prop := ∀ (k : Talk) (t : Int) (l : List Val), k.run t = .error (.exc "TimeoutExpired" l) → l = [.str (cs "args"), .int t, outs (pieces k.out) (pieces k.err)]

/-- `b''.join` of the pieces, as the world does it -/
def glue (l : List Txt) : Txt := (l.map Val.str).flatMap fun x => match x with | .str t => t | _ => []
theorem early (o e : List Txt) (t st : Int) (en : Bool) : (Talk.mk o e false en st).run t = .error (.exc "TimeoutExpired" [.str (cs "args"), .int t, outs (match o with | [] => .none | a :: l => .str (glue (a :: l))) (match e with | [] => .none | a :: l => .str (glue (a :: l)))]) := by
  cases o <;> cases e <;> rfl
theorem failed (o e : List Txt) (t st : Int) (h : st ≠ 0) : (Talk.mk o e true true st).run t = .error (.exc "CalledProcessError" [.int st, .str (cs "args"), outs (.str (glue o)) (.str (glue e))]) := by
  rcases st with (_ | n) | n
  · exact absurd rfl h
  · rfl
  · rfl
theorem pieces_eq (l : List Txt) : (match l with | [] => Val.none | a :: l => .str (glue (a :: l))) = pieces l := by
  cases l with
  | nil => rfl
  | cons a l => unfold pieces glue; dsimp only; rw [flat, ite_eq_right (List.cons_ne_nil _ _)]
theorem runOutput_proven : RunOutput := by
  intro ⟨o, e, done, en, st⟩ t
  refine ⟨fun h => ?_, fun h h' h'' => ?_⟩
  · dsimp only at h; subst h
    rw [early, pieces_eq, pieces_eq]
  · dsimp only at h h'; subst h h'
    rw [failed _ _ _ _ h'']
    unfold glue; rw [flat, flat]
theorem timeoutOutput_refuted : ¬TimeoutOutput := by
  intro h
  have := h ⟨[[104, 105]], [], true, false, 0⟩ 1 [.str (cs "args"), .int 1] rfl
  exact absurd (congrArg List.length this) (by decide)
/-- A `_check_timeout` that gives only what was read of `stdout` -/
def Talk.runBad (k : Talk) (t : Int) : Except Val Val := (runIt ({ k with err := [] }).W3 ([.str (cs "args")], none, some (.bool true), some (.int t), some (.bool true), []) ⟨(), []⟩).1
theorem runOutput_wrong : ¬∀ (k : Talk) (t : Int), k.done = false → k.runBad t = .error (.exc "TimeoutExpired" [.str (cs "args"), .int t, outs (pieces k.out) (pieces k.err)]) := by
  intro h
  have a := h ⟨[], [[104]], false, false, 0⟩ 1 rfl
  have b : (Talk.mk [] [[104]] false false 0).runBad 1 = .error (.exc "TimeoutExpired" [.str (cs "args"), .int 1, outs .none .none]) := rfl
  rw [b] at a
  injection a with a; injection a with _ a; injection a with _ a; injection a with _ a; injection a with a; injection a with _ a; injection a with _ a; injection a with a; injection a with a; injection a with _ a; injection a with a
  cases a
end PyLean.CoreLibs.SubprocMod

import PyLean.CoreLibs.SubprocMod.PipeInv

/-! The body of `_communicate_io_posix` with a child, three pipes and a selector -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.SubprocMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Op (over)
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (bind_run pure_run raise_run tryX raise)

section
variable (cap pipeBuf : Nat) (s : Sys) (i : List (List Val))
theorem p_add (x : Int) (y : String) : (pipes cap pipeBuf).W.call "_ + _" [.int x, .obj y] ⟨s, i⟩ = (.ok (.int (x + pipeBuf)), ⟨s, i⟩) := rfl
theorem p_iadd (x y : Int) : (pipes cap pipeBuf).W.call "_ += _" [.int x, .int y] ⟨s, i⟩ = (.ok (.int (x + y)), ⟨s, i⟩) := rfl
theorem p_slice (v : Bytes) (x y : Int) : (pipes cap pipeBuf).W.call "_[_:_]" [.str v, .int x, .int y] ⟨s, i⟩ = (.ok (.str ((v.drop x.toNat).take (y - x).toNat)), ⟨s, i⟩) := rfl
theorem p_write (d : Val) (c : Bytes) : (pipes cap pipeBuf).W.call "os.write(_, _)" [d, .str c] ⟨s, i⟩ = ((s.write cap c).1, ⟨(s.write cap c).2, i⟩) := rfl
theorem p_readO (n : Int) : (pipes cap pipeBuf).W.call "os.read(_, _)" [.int 1, .int n] ⟨s, i⟩ = ((s.readO cap n.toNat).1, ⟨(s.readO cap n.toNat).2, i⟩) := rfl
theorem p_readE (n : Int) : (pipes cap pipeBuf).W.call "os.read(_, _)" [.int 2, .int n] ⟨s, i⟩ = ((s.readE cap n.toNat).1, ⟨(s.readE cap n.toNat).2, i⟩) := rfl
theorem p_unI (q : Val) (x : Int) : (pipes cap pipeBuf).W.call "_.unregister(_)" [q, .int x] ⟨s, i⟩ = (.ok .none, ⟨{ s with regI := false }, i⟩) := rfl
theorem p_unO (q : Val) : (pipes cap pipeBuf).W.call "_.unregister(_)" [q, .obj "file 1"] ⟨s, i⟩ = (.ok .none, ⟨{ s with regO := false }, i⟩) := rfl
theorem p_unE (q : Val) : (pipes cap pipeBuf).W.call "_.unregister(_)" [q, .obj "file 2"] ⟨s, i⟩ = (.ok .none, ⟨{ s with regE := false }, i⟩) := rfl
theorem p_closeI : (pipes cap pipeBuf).W.call "_.close()" [.obj "stdin"] ⟨s, i⟩ = (.ok .none, ⟨{ s with inOpen := false }, i⟩) := rfl
theorem p_closeO : (pipes cap pipeBuf).W.call "_.close()" [.obj "file 1"] ⟨s, i⟩ = (.ok .none, ⟨s, i⟩) := rfl
theorem p_closeE : (pipes cap pipeBuf).W.call "_.close()" [.obj "file 2"] ⟨s, i⟩ = (.ok .none, ⟨s, i⟩) := rfl
theorem p_listO (q : Val) : (pipes cap pipeBuf).W.call "_[_]" [q, .obj "file 1"] ⟨s, i⟩ = (.ok (.obj "list 1"), ⟨s, i⟩) := rfl
theorem p_listE (q : Val) : (pipes cap pipeBuf).W.call "_[_]" [q, .obj "file 2"] ⟨s, i⟩ = (.ok (.obj "list 2"), ⟨s, i⟩) := rfl
theorem p_appO (x : Bytes) : (pipes cap pipeBuf).W.call "_.append(_)" [.obj "list 1", .str x] ⟨s, i⟩ = (.ok .none, ⟨{ s with bufO := s.bufO ++ x }, i⟩) := rfl
theorem p_appE (x : Bytes) : (pipes cap pipeBuf).W.call "_.append(_)" [.obj "list 2", .str x] ⟨s, i⟩ = (.ok .none, ⟨{ s with bufE := s.bufE ++ x }, i⟩) := rfl
theorem p_map (q : Val) : (pipes cap pipeBuf).W.call "_.get_map()" [q] ⟨s, i⟩ = (.ok (.bool (s.regI || s.regO || s.regE)), ⟨s, i⟩) := rfl
theorem p_left0 : (pipes cap pipeBuf).W.call "_deadline_remaining(_)" [.none] ⟨s, i⟩ = (.ok .none, ⟨s, i⟩) := rfl
theorem p_left (e : Int) : (pipes cap pipeBuf).W.call "_deadline_remaining(_)" [.int e] ⟨s, i⟩ = (.ok (.int (e - s.now.1)), ⟨s.now.2, i⟩) := rfl
theorem p_time : (pipes cap pipeBuf).W.call "_time()" [] ⟨s, i⟩ = (.ok (.int s.now.1), ⟨s.now.2, i⟩) := rfl
theorem p_fileno (x : Val) : (pipes cap pipeBuf).W.call "_.fileno()" [x] ⟨s, i⟩ = (.ok (.int 0), ⟨s, i⟩) := rfl
/-- What `select` leaves when there is no timeout -/
def Sys.wait (s : Sys) : Sys := (s.tick cap).settle cap pipeBuf (cost (s.tick cap).child + 1)
theorem p_select0 (q : Val) (h : (s.wait cap pipeBuf).any cap pipeBuf = true) : (pipes cap pipeBuf).W.call "_.select(_)" [q, .none] ⟨s, i⟩ = (.ok (.lst ((s.wait cap pipeBuf).keys cap pipeBuf)), ⟨s.wait cap pipeBuf, i⟩) := by
  have : (pipes cap pipeBuf).W.call "_.select(_)" [q, .none] ⟨s, i⟩ = ((if (s.wait cap pipeBuf).any cap pipeBuf = true then (.ok (.lst ((s.wait cap pipeBuf).keys cap pipeBuf)), s.wait cap pipeBuf) else (.error (.exc "hang" []), s.wait cap pipeBuf) : Except Val Val × Sys).1,
      ⟨(if (s.wait cap pipeBuf).any cap pipeBuf = true then (.ok (.lst ((s.wait cap pipeBuf).keys cap pipeBuf)), s.wait cap pipeBuf) else (.error (.exc "hang" []), s.wait cap pipeBuf) : Except Val Val × Sys).2, i⟩) := rfl
  rw [this, ite_eq_left h]
theorem p_select (q : Val) (r : Int) : (pipes cap pipeBuf).W.call "_.select(_)" [q, .int r] ⟨s, i⟩ = (.ok (.lst ((s.tick cap).keys cap pipeBuf)), ⟨s.tick cap, i⟩) := rfl
theorem p_attr (n : String) (o : Val) : (pipes cap pipeBuf).W.attr n o ⟨s, i⟩ = (.ok (pipeAttr n o s), ⟨s, i⟩) := rfl
theorem p_test (n : String) (a : List Val) : (pipes cap pipeBuf).W.test n a ⟨s, i⟩ = (.ok (pipeTest n a s), ⟨s, i⟩) := rfl
theorem p_len (v : Bytes) : (pipes cap pipeBuf).W.num "len(_)" [.str v] ⟨s, i⟩ = (.ok v.length, ⟨s, i⟩) := rfl
theorem p_truth (o : Val) : (pipes cap pipeBuf).W.truth o ⟨s, i⟩ = (.ok o.truth, ⟨s, i⟩) := rfl
theorem p_pair (a b : Val) : (pipes cap pipeBuf).W.pair (.tup [a, b]) ⟨s, i⟩ = (.ok (a, b), ⟨s, i⟩) := rfl

variable {cap pipeBuf s} {view allO allE : Bytes} {off : Nat}
/-- What is left to do for the parent -/
def left_ (view allO allE : Bytes) (s : Sys) (off : Nat) : Nat := (allO.length - s.bufO.length) + (allE.length - s.bufE.length) + (view.length - off) + s.regI.toNat + s.regO.toNat + s.regE.toNat

theorem try_ok {α : Type} {m : LM Sys α} {h : Val → Option (LM Sys α)} {s s' : Store Sys} {a : α} (e : m s = (.ok a, s')) : tryX m h s = (.ok a, s') := by unfold tryX; rw [e]
theorem try_err {α : Type} {m : LM Sys α} {h : Val → Option (LM Sys α)} {s s' : Store Sys} {e : Val} {k : LM Sys α} (x : m s = (.error e, s')) (y : h e = some k) : tryX m h s = k s' := by unfold tryX; rw [x]; dsimp only; rw [y]
theorem quietClose_ok : quietClose (pipes cap pipeBuf).W (.obj "stdin") ⟨s, i⟩ = (.ok (), ⟨{ s with inOpen := false }, i⟩) := by
  unfold quietClose tryX do_; simp only [bind_run, p_closeI, pure_run]
theorem readyI_reg (r : s.readyI cap pipeBuf = true) : s.regI = true := by simp only [Sys.readyI, Bool.and_eq_true] at r; exact r.1
theorem closed_inv (I : Inv view allO allE s off) : Inv view allO allE { s with regI := false, inOpen := false } off := ⟨I.o, I.e, I.g, I.le, rfl, I.ro, I.re⟩
theorem write_eq (I : Inv view allO allE s off) (h0 : 0 < pipeBuf) (r : s.readyI cap pipeBuf = true) : let t := s.tick cap; let c := (view.drop off).take pipeBuf
    s.write cap c = if t.endI = true then (.error (.exc "BrokenPipeError" []), t) else (.ok (.int c.length), { t with inp := t.inp ++ c }) := by
  have r1 := (tick_later cap s).readyI cap pipeBuf r
  simp only [Sys.readyI, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at r1
  dsimp only; unfold Sys.write; dsimp only
  split
  · rfl
  · rename_i e
    have f := r1.2.resolve_left e
    have l : ((view.drop off).take pipeBuf).length ≤ pipeBuf := by rw [List.length_take]; omega
    rw [ite_eq_right (by omega), Nat.min_eq_left (by omega), List.take_of_length_le (l := (view.drop off).take pipeBuf) (by omega)]
def fed (view : Bytes) (cap pipeBuf : Nat) (s : Sys) (off : Nat) : Nat × Sys :=
  let t := s.tick cap; let c := (view.drop off).take pipeBuf
  if t.endI = true then (off, { t with regI := false, inOpen := false })
  else if view.length ≤ off + c.length then (off + c.length, { t with inp := t.inp ++ c, regI := false, inOpen := false })
  else (off + c.length, { t with inp := t.inp ++ c })
theorem feed_eq (I : Inv view allO allE s off) (h0 : 0 < pipeBuf) (r : s.readyI cap pipeBuf = true) (q : Val) :
    feed (pipes cap pipeBuf).W q (.obj "stdin") (.str view) (.int off) (.obj "key 0") ⟨s, i⟩ = (.ok (.int (fed view cap pipeBuf s off).1), ⟨(fed view cap pipeBuf s off).2, i⟩) := by
  have sl : ((view.drop (Int.toNat off)).take ((off : Int) + pipeBuf - off).toNat) = (view.drop off).take pipeBuf := by congr 1; omega
  have w := write_eq (cap := cap) (pipeBuf := pipeBuf) I h0 r
  dsimp only at w
  have glob : (pipes cap pipeBuf).W.glob "_PIPE_BUF" = Val.obj "_PIPE_BUF" := rfl
  have g : (Bool.true = Bool.false) = False := by simp
  unfold feed do_
  rw [glob]
  simp only [bind_run, p_add, p_slice, sl]
  unfold fed; dsimp only
  by_cases e : (s.tick cap).endI = true
  · rw [ite_eq_left e] at w
    rw [try_err (e := .exc "BrokenPipeError" []) (s' := ⟨s.tick cap, i⟩) (by simp only [bind_run, p_attr, p_write, w]) rfl]
    simp only [bind_run, p_attr, pipeAttr, p_unI, quietClose_ok, pure_run, ite_true, e]
  · rw [ite_eq_right e] at w
    rw [try_ok (a := (.int (off + ((view.drop off).take pipeBuf).length), true)) (s' := ⟨{ s.tick cap with inp := (s.tick cap).inp ++ (view.drop off).take pipeBuf }, i⟩) (by simp only [bind_run, p_attr, p_write, w, p_iadd, pure_run])]
    simp only [g, ite_false, ite_eq_right e, bind_run, p_len]
    rw [show (pipes cap pipeBuf).W.int (view.length : Int) = Val.int view.length from rfl]
    simp only [p_test, pipeTest]
    by_cases d : view.length ≤ off + ((view.drop off).take pipeBuf).length
    · have d' : decide ((view.length : Int) ≤ (off : Int) + (((view.drop off).take pipeBuf).length : Nat)) = true := by simp only [decide_eq_true_eq]; omega
      simp only [ite_eq_left d, d', g, ite_false, bind_run, p_attr, pipeAttr, p_unI, quietClose_ok, pure_run, Int.natCast_add]
    · have d' : decide ((view.length : Int) ≤ (off : Int) + (((view.drop off).take pipeBuf).length : Nat)) = false := by simp only [decide_eq_false_iff_not]; omega
      simp only [ite_eq_right d, d', ite_true, pure_run, Int.natCast_add]
theorem fed_ok (I : Inv view allO allE s off) (h0 : 0 < pipeBuf) (r : s.readyI cap pipeBuf = true) :
    let off' := (fed view cap pipeBuf s off).1; let s' := (fed view cap pipeBuf s off).2
    Inv view allO allE s' off' ∧ left_ view allO allE s' off' < left_ view allO allE s off ∧ (s.readyO = true → s'.readyO = true) ∧ (s.readyE = true → s'.readyE = true) := by
  have L := tick_later cap s
  have I1 := I.later L
  have rg := readyI_reg r
  have m : left_ view allO allE (s.tick cap) off = left_ view allO allE s off := by unfold left_; rw [L.bO, L.bE, L.rI, L.rO, L.rE]
  have rg1 : (s.tick cap).regI = true := L.rI.trans rg
  have g1 : s.readyO = true → (s.tick cap).readyO = true := L.readyO
  have g2 : s.readyE = true → (s.tick cap).readyE = true := L.readyE
  have ll : ((view.drop off).take pipeBuf).length = min pipeBuf (view.length - off) := by simp
  have le := I.le
  have gg : (s.tick cap).got ++ ((s.tick cap).inp ++ (view.drop off).take pipeBuf) = view.take (off + ((view.drop off).take pipeBuf).length) := by
    rw [← List.append_assoc, I1.g, ll, List.take_add]
    congr 1
    rw [← List.take_take, List.take_of_length_le (l := List.drop off view) (i := view.length - off) (by simp)]
  dsimp only; unfold fed; dsimp only
  split
  · refine ⟨⟨I1.o, I1.e, I1.g, I1.le, rfl, I1.ro, I1.re⟩, ?_, g1, g2⟩
    rw [← m]; unfold left_; dsimp only; rw [rg1]; simp
  · split
    · refine ⟨⟨I1.o, I1.e, gg, by dsimp only; omega, rfl, I1.ro, I1.re⟩, ?_, g1, g2⟩
      rw [← m]; unfold left_; dsimp only; rw [rg1]; simp only [Bool.toNat_true, Bool.toNat_false]; omega
    · refine ⟨⟨I1.o, I1.e, gg, by dsimp only; omega, I1.op, I1.ro, I1.re⟩, ?_, g1, g2⟩
      rw [← m]; unfold left_; dsimp only; omega
theorem fed_clock (view : Bytes) (cap pipeBuf : Nat) (s : Sys) (off : Nat) : (fed view cap pipeBuf s off).2.clock = s.clock ∧ (fed view cap pipeBuf s off).2.last = s.last := by
  have := tick_clock cap s
  unfold fed; dsimp only; split
  · exact this
  · split <;> exact this

/-! ### A pass for an output -/

def drO (cap : Nat) (s : Sys) : Sys := let t := s.tick cap; if t.out = [] then { t with regO := false } else { t with out := t.out.drop 32768, bufO := t.bufO ++ t.out.take 32768 }
def drE (cap : Nat) (s : Sys) : Sys := let t := s.tick cap; if t.err = [] then { t with regE := false } else { t with err := t.err.drop 32768, bufE := t.bufE ++ t.err.take 32768 }
theorem take_truth {x : Bytes} (h : x ≠ []) : (Val.str (x.take 32768)).truth = true := by
  cases x with
  | nil => exact absurd rfl h
  | cons a r => rfl
theorem a_fd0 (s : Sys) : pipeAttr "fd" (.obj "key 0") s = .int 0 := rfl
theorem a_fd1 (s : Sys) : pipeAttr "fd" (.obj "key 1") s = .int 1 := rfl
theorem a_fd2 (s : Sys) : pipeAttr "fd" (.obj "key 2") s = .int 2 := rfl
theorem a_fo1 (s : Sys) : pipeAttr "fileobj" (.obj "key 1") s = .obj "file 1" := rfl
theorem a_fo2 (s : Sys) : pipeAttr "fileobj" (.obj "key 2") s = .obj "file 2" := rfl
theorem truth_b (b : Bool) : (Val.bool b).truth = b := rfl
theorem drainO_eq (r : s.readyO = true) (b : Bool) (bufs : Val) (q : Val) : drain (pipes cap pipeBuf).W q bufs (.bool b) (.obj "key 1") ⟨s, i⟩ = (.ok (), ⟨drO cap s, i⟩) := by
  have r1 := (tick_later cap s).readyO r
  simp only [Sys.readyO, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at r1
  have rd : s.readO cap 32768 = (.ok (.str ((s.tick cap).out.take 32768)), { s.tick cap with out := (s.tick cap).out.drop 32768 }) := by
    unfold Sys.readO; dsimp only
    rw [ite_eq_right (by rintro ⟨x, y⟩; rcases r1.2 with h | h; exact h x; rw [h] at y; cases y)]
  have g : (Bool.true = Bool.false) = False := by simp
  have N : (32768 : Int).toNat = 32768 := rfl
  unfold drain do_
  rw [show (pipes cap pipeBuf).W.int 32768 = Val.int 32768 from rfl]
  simp only [bind_run, p_attr, a_fd1, a_fd2, a_fo1, a_fo2, p_test, pipeTest, g, ite_false, p_readO, N, rd, p_truth]
  unfold drO; dsimp only
  by_cases e : (s.tick cap).out = []
  · have : (Val.str ((s.tick cap).out.take 32768)).truth = false := by rw [e]; rfl
    simp only [this, ite_eq_left e, reduceCtorEq, ite_false, bind_run, p_attr, a_fd1, a_fd2, a_fo1, a_fo2, p_unO, p_truth, truth_b, pure_run]
    cases b
    · simp only [ite_true, pure_run, e, List.drop_nil]
    · simp only [g, ite_false]
      rw [try_ok (a := ()) (s' := ⟨{ s.tick cap with out := (s.tick cap).out.drop 32768, regO := false }, i⟩) (by simp only [bind_run, p_attr, a_fd1, a_fd2, a_fo1, a_fo2, p_closeO, pure_run])]
      simp only [e, List.drop_nil]
  · simp only [take_truth e, ite_eq_right e, ite_true, bind_run, p_attr, a_fd1, a_fd2, a_fo1, a_fo2, p_listO, p_appO, pure_run]
theorem drainE_eq (r : s.readyE = true) (b : Bool) (bufs : Val) (q : Val) : drain (pipes cap pipeBuf).W q bufs (.bool b) (.obj "key 2") ⟨s, i⟩ = (.ok (), ⟨drE cap s, i⟩) := by
  have r1 := (tick_later cap s).readyE r
  simp only [Sys.readyE, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at r1
  have rd : s.readE cap 32768 = (.ok (.str ((s.tick cap).err.take 32768)), { s.tick cap with err := (s.tick cap).err.drop 32768 }) := by
    unfold Sys.readE; dsimp only
    rw [ite_eq_right (by rintro ⟨x, y⟩; rcases r1.2 with h | h; exact h x; rw [h] at y; cases y)]
  have g : (Bool.true = Bool.false) = False := by simp
  have N : (32768 : Int).toNat = 32768 := rfl
  unfold drain do_
  rw [show (pipes cap pipeBuf).W.int 32768 = Val.int 32768 from rfl]
  simp only [bind_run, p_attr, a_fd1, a_fd2, a_fo1, a_fo2, p_test, pipeTest, g, ite_false, p_readE, N, rd, p_truth]
  unfold drE; dsimp only
  by_cases e : (s.tick cap).err = []
  · have : (Val.str ((s.tick cap).err.take 32768)).truth = false := by rw [e]; rfl
    simp only [this, ite_eq_left e, reduceCtorEq, ite_false, bind_run, p_attr, a_fd1, a_fd2, a_fo1, a_fo2, p_unE, p_truth, truth_b, pure_run]
    cases b
    · simp only [ite_true, pure_run, e, List.drop_nil]
    · simp only [g, ite_false]
      rw [try_ok (a := ()) (s' := ⟨{ s.tick cap with err := (s.tick cap).err.drop 32768, regE := false }, i⟩) (by simp only [bind_run, p_attr, a_fd1, a_fd2, a_fo1, a_fo2, p_closeE, pure_run])]
      simp only [e, List.drop_nil]
  · simp only [take_truth e, ite_eq_right e, ite_true, bind_run, p_attr, a_fd1, a_fd2, a_fo1, a_fo2, p_listE, p_appE, pure_run]
theorem left_tick : left_ view allO allE (s.tick cap) off = left_ view allO allE s off := by have L := tick_later cap s; unfold left_; rw [L.bO, L.bE, L.rI, L.rO, L.rE]
theorem drO_ok (I : Inv view allO allE s off) (r : s.readyO = true) : Inv view allO allE (drO cap s) off ∧ left_ view allO allE (drO cap s) off < left_ view allO allE s off ∧ (s.readyE = true → (drO cap s).readyE = true) := by
  have L := tick_later cap s
  have I1 := I.later L
  have r1 := L.readyO r
  have m : left_ view allO allE (s.tick cap) off = left_ view allO allE s off := left_tick
  simp only [Sys.readyO, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at r1
  rw [← m]; unfold drO; dsimp only
  split
  · rename_i e
    exact ⟨⟨I1.o, I1.e, I1.g, I1.le, I1.op, fun _ => ⟨e, r1.2.resolve_left (fun h => h e)⟩, I1.re⟩, by unfold left_; dsimp only; rw [r1.1]; simp, L.readyE⟩
  · rename_i e
    refine ⟨⟨?_, I1.e, I1.g, I1.le, I1.op, fun h => by { dsimp only at h; rw [r1.1] at h; cases h }, I1.re⟩, ?_, L.readyE⟩
    · have := I1.o; dsimp only [Sys.endO] at this ⊢; rw [← this, List.append_assoc, ← List.append_assoc ((s.tick cap).out.take _), List.take_append_drop]
    · have q := congrArg List.length I1.o
      have : (s.tick cap).out.length ≠ 0 := by simpa using e
      simp only [List.length_append] at q
      unfold left_; dsimp only; rw [List.length_append, List.length_take]; omega
theorem drE_ok (I : Inv view allO allE s off) (r : s.readyE = true) : Inv view allO allE (drE cap s) off ∧ left_ view allO allE (drE cap s) off < left_ view allO allE s off := by
  have L := tick_later cap s
  have I1 := I.later L
  have r1 := L.readyE r
  have m : left_ view allO allE (s.tick cap) off = left_ view allO allE s off := left_tick
  simp only [Sys.readyE, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at r1
  rw [← m]; unfold drE; dsimp only
  split
  · rename_i e
    exact ⟨⟨I1.o, I1.e, I1.g, I1.le, I1.op, I1.ro, fun _ => ⟨e, r1.2.resolve_left (fun h => h e)⟩⟩, by unfold left_; dsimp only; rw [r1.1]; simp⟩
  · rename_i e
    refine ⟨⟨I1.o, ?_, I1.g, I1.le, I1.op, I1.ro, fun h => by { dsimp only at h; rw [r1.1] at h; cases h }⟩, ?_⟩
    · have := I1.e; dsimp only [Sys.endE] at this ⊢; rw [← this, List.append_assoc, ← List.append_assoc ((s.tick cap).err.take _), List.take_append_drop]
    · have q := congrArg List.length I1.e
      have : (s.tick cap).err.length ≠ 0 := by simpa using e
      simp only [List.length_append] at q
      unfold left_; dsimp only; rw [List.length_append, List.length_take]; omega
theorem drO_clock (cap : Nat) (s : Sys) : (drO cap s).clock = s.clock ∧ (drO cap s).last = s.last := by
  have := tick_clock cap s
  unfold drO; dsimp only; split <;> exact this
theorem drE_clock (cap : Nat) (s : Sys) : (drE cap s).clock = s.clock ∧ (drE cap s).last = s.last := by
  have := tick_clock cap s
  unfold drE; dsimp only; split <;> exact this
end
end PyLean.CoreLibs.SubprocMod

import PyLean.CoreLibs.SubprocMod.PipeLaw

/-! The loop of `_communicate_io_posix` gives and takes everything and does not wait for ever. -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.SubprocMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Op (over)
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (bind_run pure_run raise_run tryX raise)

section
variable {S β : Type}
/-- The passes of a loop over a list, one after the other -/
inductive Passes (body : β → Val → LM S β) : List Val → β × S → β × S → Prop where
  | nil (a) : Passes body [] a a
  | cons {x l a b c} (h : ∀ i, body a.1 x ⟨a.2, i⟩ = (.ok b.1, ⟨b.2, i⟩)) (r : Passes body l b c) : Passes body (x :: l) a c
theorem Passes.append {body : β → Val → LM S β} {l l' : List Val} {a b c : β × S} (h : Passes body l a b) (h' : Passes body l' b c) : Passes body (l ++ l') a c := by
  induction h with
  | nil => exact h'
  | cons h _ ih => exact .cons h (ih h')
theorem over_passes (E : Out' S) {body : β → Val → LM S β} {o : Val} {l : List Val} {a c : β × S} (h : Passes body l a c) {n : Nat} (hn : l.length < n) {b : List (List Val)}
    (ho : E.W.call "iter(_)" [o] ⟨a.2, b⟩ = (.ok (.iter b.length), ⟨a.2, b ++ [l]⟩)) : over E.W n o a.1 body ⟨a.2, b⟩ = (.ok c.1, ⟨c.2, b ++ [[]]⟩) := by
  have key : ∀ (l : List Val) (a c : β × S), Passes body l a c → ∀ n, l.length < n → forX E.W body (.iter b.length) n a.1 ⟨a.2, b ++ [l]⟩ = (.ok c.1, ⟨c.2, b ++ [[]]⟩) := by
    intro l a c h; induction h with
    | nil a =>
      intro n hn; obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
      simp only [forX, whileX, bind_run, next_nil]; rfl
    | cons h _ ih =>
      intro n hn; obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
      have := ih n (by simp at hn; omega)
      unfold forX at this ⊢
      unfold whileX
      simp only [bind_run, next_cons, h, pure_run]
      exact this
  unfold over
  simp only [bind_run, ho]
  exact key l a c h n hn
end

section
variable {cap pipeBuf : Nat} {view allO allE : Bytes}
/-- What the loop over the ready keys does with one -/
def one (cap pipeBuf : Nat) (q sv f bufs eof : Val) (view : Bytes) (off x : Val) : LM Sys Val := do
  let p ← (pipes cap pipeBuf).W.pair x
  let d ← (pipes cap pipeBuf).W.attr "fd" p.1
  let b ← (pipes cap pipeBuf).W.test "_ == _" [d, f]
  if b = true then feed (pipes cap pipeBuf).W q sv (.str view) off p.1
  else do
    drain (pipes cap pipeBuf).W q bufs eof p.1
    return off
def fOf (sv : Val) : Val := if sv.truth = true then .int 0 else .none
/-- `stdin` is a file, or there is none and it is not registered. -/
def Fits (sv : Val) (s : Sys) : Prop := sv = .obj "stdin" ∨ (sv = .none ∧ s.regI = false)
theorem fit1 {sv : Val} {s : Sys} (h : Fits sv s) (k : Sys) : pipeTest "_ == _" [.int 1, fOf sv] k = false := by rcases h with h | h; · subst h; rfl
                                                                                                                 · rw [h.1]; rfl
theorem fit2 {sv : Val} {s : Sys} (h : Fits sv s) (k : Sys) : pipeTest "_ == _" [.int 2, fOf sv] k = false := by rcases h with h | h; · subst h; rfl
                                                                                                                 · rw [h.1]; rfl
theorem keys_pass (h0 : 0 < pipeBuf) {s : Sys} {off : Nat} (I : Inv view allO allE s off) {q sv bufs : Val} {eof : Bool} (F : Fits sv s) : ∃ off' s',
    Passes (one cap pipeBuf q sv (fOf sv) bufs (.bool eof) view) (s.keys cap pipeBuf) (.int (off : Nat), s) (.int (off' : Nat), s') ∧ Inv view allO allE s' off' ∧ Fits sv s' ∧ s'.clock = s.clock ∧ s'.last = s.last ∧
      left_ view allO allE s' off' ≤ left_ view allO allE s off ∧ (s.any cap pipeBuf = true → left_ view allO allE s' off' < left_ view allO allE s off) := by
  have g : (Bool.false = Bool.true) = False := by simp
  -- the input
  have A : ∃ off' s', Passes (one cap pipeBuf q sv (fOf sv) bufs (.bool eof) view) (if s.readyI cap pipeBuf = true then [.tup [.obj "key 0", .int 2]] else []) (.int (off : Nat), s) (.int (off' : Nat), s') ∧ Inv view allO allE s' off' ∧ Fits sv s' ∧
      s'.clock = s.clock ∧ s'.last = s.last ∧ left_ view allO allE s' off' ≤ left_ view allO allE s off ∧ (s.readyI cap pipeBuf = true → left_ view allO allE s' off' < left_ view allO allE s off) ∧
      (s.readyO = true → s'.readyO = true) ∧ (s.readyE = true → s'.readyE = true) ∧ (s.readyI cap pipeBuf = false → s' = s) := by
    by_cases r : s.readyI cap pipeBuf = true
    · have sv1 : sv = .obj "stdin" := F.resolve_right fun h => by have := readyI_reg r; rw [h.2] at this; cases this
      subst sv1
      have k := fed_ok I h0 r
      have c := fed_clock view cap pipeBuf s off
      refine ⟨_, _, ?_, k.1, Or.inl rfl, c.1, c.2, Nat.le_of_lt k.2.1, fun _ => k.2.1, k.2.2.1, k.2.2.2, fun h => by rw [r] at h; cases h⟩
      rw [ite_eq_left r]
      refine .cons (b := (_, _)) (fun i => ?_) (.nil _)
      unfold one
      simp only [bind_run, p_pair, p_attr, a_fd0, p_test]
      rw [show pipeTest "_ == _" [.int 0, fOf (.obj "stdin")] s = true from rfl]
      simp only [ite_true]
      exact feed_eq i I h0 r q
    · rw [ite_eq_right r]
      exact ⟨off, s, .nil _, I, F, rfl, rfl, Nat.le_refl _, fun h => absurd h r, id, id, fun _ => rfl⟩
  obtain ⟨o1, s1, P1, I1, F1, c1, l1, le1, lt1, rO, rE, same⟩ := A
  have B : ∃ s2, Passes (one cap pipeBuf q sv (fOf sv) bufs (.bool eof) view) (if s.readyO = true then [.tup [.obj "key 1", .int 1]] else []) (.int (o1 : Nat), s1) (.int (o1 : Nat), s2) ∧ Inv view allO allE s2 o1 ∧ Fits sv s2 ∧
      s2.clock = s.clock ∧ s2.last = s.last ∧ left_ view allO allE s2 o1 ≤ left_ view allO allE s1 o1 ∧ (s.readyO = true → left_ view allO allE s2 o1 < left_ view allO allE s1 o1) ∧ (s.readyE = true → s2.readyE = true) := by
    by_cases r : s.readyO = true
    · have k := drO_ok (cap := cap) I1 (rO r)
      have c := drO_clock cap s1
      have F2 : Fits sv (drO cap s1) := F1.imp id fun h => ⟨h.1, by unfold drO; dsimp only; split <;> exact (tick_later cap s1).rI.trans h.2⟩
      refine ⟨_, ?_, k.1, F2, c.1.trans c1, c.2.trans l1, Nat.le_of_lt k.2.1, fun _ => k.2.1, fun h => k.2.2 (rE h)⟩
      rw [ite_eq_left r]
      refine .cons (b := (_, _)) (fun i => ?_) (.nil _)
      unfold one
      simp only [bind_run, p_pair, p_attr, a_fd1, p_test, fit1 F, g, ite_false, drainO_eq i (rO r), pure_run]
    · rw [ite_eq_right r]
      exact ⟨s1, .nil _, I1, F1, c1, l1, Nat.le_refl _, fun h => absurd h r, rE⟩
  obtain ⟨s2, P2, I2, F2, c2, l2, le2, lt2, rE2⟩ := B
  have C : ∃ s3, Passes (one cap pipeBuf q sv (fOf sv) bufs (.bool eof) view) (if s.readyE = true then [.tup [.obj "key 2", .int 1]] else []) (.int (o1 : Nat), s2) (.int (o1 : Nat), s3) ∧ Inv view allO allE s3 o1 ∧ Fits sv s3 ∧
      s3.clock = s.clock ∧ s3.last = s.last ∧ left_ view allO allE s3 o1 ≤ left_ view allO allE s2 o1 ∧ (s.readyE = true → left_ view allO allE s3 o1 < left_ view allO allE s2 o1) := by
    by_cases r : s.readyE = true
    · have k := drE_ok (cap := cap) I2 (rE2 r)
      have c := drE_clock cap s2
      have F3 : Fits sv (drE cap s2) := F2.imp id fun h => ⟨h.1, by unfold drE; dsimp only; split <;> exact (tick_later cap s2).rI.trans h.2⟩
      refine ⟨_, ?_, k.1, F3, c.1.trans c2, c.2.trans l2, Nat.le_of_lt k.2, fun _ => k.2⟩
      rw [ite_eq_left r]
      refine .cons (b := (_, _)) (fun i => ?_) (.nil _)
      unfold one
      simp only [bind_run, p_pair, p_attr, a_fd2, p_test, fit2 F, g, ite_false, drainE_eq i (rE2 r), pure_run]
    · rw [ite_eq_right r]
      exact ⟨s2, .nil _, I2, F2, c2, l2, Nat.le_refl _, fun h => absurd h r⟩
  obtain ⟨s3, P3, I3, F3, c3, l3, le3, lt3⟩ := C
  refine ⟨o1, s3, (P1.append P2).append P3, I3, F3, c3, l3, by omega, fun h => ?_⟩
  simp only [Sys.any, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · have := lt1 h; omega
  · have := lt2 h; omega
  · have := lt3 h; omega
theorem keys_len (s : Sys) : (s.keys cap pipeBuf).length ≤ 3 := by unfold Sys.keys; repeat' split
                                                                   all_goals simp

/-- One pass of the `while` -/
def pass (cap pipeBuf n : Nat) (q sv f bufs eof e : Val) (view : Bytes) (off : Val) : LM Sys (Val ⊕ Val × Bool) := do
  let W := (pipes cap pipeBuf).W
  let m ← W.call "_.get_map()" [q]
  let b ← W.truth m
  if b = false then return .inr (off, true)
  else do
    let rem ← W.call "_deadline_remaining(_)" [e]
    let b ← spent W rem
    if b = true then return .inr (off, false)
    else do
      let l ← W.call "_.select(_)" [q, rem]
      let b ← late W e
      if b = true then return .inr (off, false)
      else do
        let off ← over W n l off (one cap pipeBuf q sv f bufs eof view)
        return .inl off
/-- What is true when the loop has ended -/
structure Ended (view allO allE : Bytes) (sv e : Val) (s : Sys) (off : Nat) (done : Bool) : Prop where
  inv : Inv view allO allE s off
  fits : Fits sv s
  all : done = true → s.regI = false ∧ s.regO = false ∧ s.regE = false
  whole : e = .none → done = true
/-- There is no end time, or the clock comes to it. -/
def Passing (e : Val) (s : Sys) : Prop := e = .none ∨ ∃ t : Int, e = .int t ∧ t ≤ s.last
theorem pass_ok (h0 : 0 < pipeBuf) (hp : pipeBuf ≤ cap) {n : Nat} (hn : 3 < n) {s : Sys} {off : Nat} (I : Inv view allO allE s off) {q sv bufs e : Val} {eof : Bool} (F : Fits sv s) (T : Passing e s) (i : List (List Val)) :
    (∃ (off' : Nat) (s' : Sys) (i' : List (List Val)), pass cap pipeBuf n q sv (fOf sv) bufs (.bool eof) e view (.int off) ⟨s, i⟩ = (.ok (.inl (.int off')), ⟨s', i'⟩) ∧ Inv view allO allE s' off' ∧ Fits sv s' ∧ Passing e s' ∧
      left_ view allO allE s' off' + s'.clock.length < left_ view allO allE s off + s.clock.length) ∨
    (∃ (s' : Sys) (i' : List (List Val)) (done : Bool), pass cap pipeBuf n q sv (fOf sv) bufs (.bool eof) e view (.int off) ⟨s, i⟩ = (.ok (.inr (.int off, done)), ⟨s', i'⟩) ∧ Ended view allO allE sv e s' off done) := by
  have g : (Bool.false = Bool.true) = False := by simp
  have g' : (Bool.true = Bool.false) = False := by simp
  have hc : 0 < cap := by omega
  unfold pass
  simp only [bind_run, p_map, p_truth, truth_b]
  rcases Bool.eq_false_or_eq_true (s.regI || s.regO || s.regE) with r | r'
  rotate_left
  · refine Or.inr ⟨s, i, true, by simp only [r', ite_true]; rfl, I, F, fun _ => ?_, fun _ => rfl⟩
    simp only [Bool.or_eq_false_iff] at r'; exact ⟨r'.1.1, r'.1.2, r'.2⟩
  simp only [r, g', ite_false]
  have fin : ∀ (s1 : Sys) (I1 : Inv view allO allE s1 off) (F1 : Fits sv s1), (∃ off' s', Passes (one cap pipeBuf q sv (fOf sv) bufs (.bool eof) view) (s1.keys cap pipeBuf) (.int (off : Nat), s1) (.int (off' : Nat), s') ∧ Inv view allO allE s' off' ∧ Fits sv s' ∧
      s'.clock = s1.clock ∧ s'.last = s1.last ∧ left_ view allO allE s' off' ≤ left_ view allO allE s1 off ∧ (s1.any cap pipeBuf = true → left_ view allO allE s' off' < left_ view allO allE s1 off)) := fun s1 I1 F1 => keys_pass h0 I1 F1
  rcases T with rfl | ⟨t, rfl, ht⟩
  · have L1 := tick_later cap s
    have L : Later s (s.wait cap pipeBuf) := L1.trans (settle_later cap pipeBuf _ _)
    have ready : (s.wait cap pipeBuf).any cap pipeBuf = true := settle_ready cap pipeBuf hc hp _ _ (I.later L1) (by rw [L1.rI, L1.rO, L1.rE]; exact r) (Nat.lt_succ_self _)
    have cl : (s.wait cap pipeBuf).clock = s.clock := by
      have : ∀ j (s : Sys), (Sys.settle cap pipeBuf j s).clock = s.clock := by
        intro j; induction j with
        | zero => intro s; rfl
        | succ j ih =>
          intro s; unfold Sys.settle; split
          · rfl
          · cases h : s.act cap with
            | none => rfl
            | some s' => exact (ih s').trans (act_clock cap h).1
      exact (this _ _).trans (tick_clock cap s).1
    obtain ⟨o', s', P, I', F', c', -, -, lt⟩ := fin _ (I.later L) (F.imp id fun h => ⟨h.1, L.rI.trans h.2⟩)
    have m : left_ view allO allE (s.wait cap pipeBuf) off = left_ view allO allE s off := by unfold left_; rw [L.bO, L.bE, L.rI, L.rO, L.rE]
    have O := over_passes (pipes cap pipeBuf) P (n := n) (by have := keys_len (cap := cap) (pipeBuf := pipeBuf) (s.wait cap pipeBuf); omega) (iter_lst (pipes cap pipeBuf) _ (s.wait cap pipeBuf) i)
    refine Or.inl ⟨o', s', i ++ [[]], ?_, I', F', Or.inl rfl, by have := lt ready; rw [c', cl]; omega⟩
    unfold spent late
    simp only [bind_run, p_left0, show (pipes cap pipeBuf).W.isNone .none = true from rfl, ite_true, pure_run, g, ite_false, p_select0 cap pipeBuf s i q ready]
    dsimp only at O
    rw [O]
  · have nn : ∀ x : Int, (pipes cap pipeBuf).W.isNone (.int x) = false := fun _ => rfl
    have W0 : (pipes cap pipeBuf).W.int 0 = Val.int 0 := rfl
    simp only [bind_run, p_left, spent, late, nn, W0, g, ite_false, p_test, pipeTest]
    have N1 := now_later s
    by_cases d : t - s.now.1 ≤ 0
    · refine Or.inr ⟨s.now.2, i, false, by simp only [d, decide_true, ite_true, pure_run], I.later N1, F.imp id fun h => ⟨h.1, N1.rI.trans h.2⟩, fun h => (by cases h), fun h => (by cases h)⟩
    · have d' : decide (t - s.now.1 ≤ 0) = false := by simpa using d
      have L2 := N1.trans (tick_later cap s.now.2)
      have T2 := tick_clock cap s.now.2
      have L3 := L2.trans (now_later (s.now.2.tick cap))
      simp only [d', g, ite_false, bind_run, p_select, p_time, p_test, pipeTest]
      by_cases a : t < ((s.now.2).tick cap).now.1
      · refine Or.inr ⟨_, i, false, by simp only [a, decide_true, ite_true, pure_run], I.later L3, F.imp id fun h => ⟨h.1, L3.rI.trans h.2⟩, fun h => (by cases h), fun h => (by cases h)⟩
      · have a' : decide (t < ((s.now.2).tick cap).now.1) = false := by simpa using a
        simp only [a', g, ite_false, bind_run]
        obtain ⟨o', s', P, I', F', c', l', le', -⟩ := fin _ (I.later L3) (F.imp id fun h => ⟨h.1, L3.rI.trans h.2⟩)
        have O := over_passes (pipes cap pipeBuf) P (n := n) (by have := keys_len (cap := cap) (pipeBuf := pipeBuf) ((s.now.2).tick cap).now.2; omega) (iter_lst (pipes cap pipeBuf) _ ((s.now.2).tick cap).now.2 i)
        have ks : (((s.now.2).tick cap).now.2).keys cap pipeBuf = ((s.now.2).tick cap).keys cap pipeBuf := rfl
        rw [ks] at O
        have ne : s.clock ≠ [] := by
          intro h; apply d; have : s.now.1 = s.last := by simp [Sys.now, h]
          omega
        have m : left_ view allO allE ((s.now.2).tick cap).now.2 off = left_ view allO allE s off := by unfold left_; rw [L3.bO, L3.bE, L3.rI, L3.rO, L3.rE]
        refine Or.inl ⟨o', s', i ++ [[]], ?_, I', F', Or.inr ⟨t, rfl, by rw [l']; show t ≤ ((s.now.2).tick cap).last; rw [T2.2]; exact ht⟩, ?_⟩
        · dsimp only at O; rw [O]; rfl
        · rw [c', show ((s.now.2).tick cap).now.2.clock = ((s.now.2).tick cap).clock.tail from rfl, T2.1, show s.now.2.clock = s.clock.tail from rfl]
          have : s.clock.length ≠ 0 := by simpa using ne
          simp only [List.length_tail]; omega
theorem loop_ok (h0 : 0 < pipeBuf) (hp : pipeBuf ≤ cap) {n : Nat} (hn : 3 < n) {q sv bufs e : Val} {eof : Bool} : ∀ (m : Nat) (s : Sys) (off : Nat) (i : List (List Val)), Inv view allO allE s off → Fits sv s → Passing e s →
    left_ view allO allE s off + s.clock.length < m → ∃ (off' : Nat) (s' : Sys) (i' : List (List Val)) (done : Bool),
      whileX (pipes cap pipeBuf).W (pass cap pipeBuf n q sv (fOf sv) bufs (.bool eof) e view) m (.int off) ⟨s, i⟩ = (.ok (.int off', done), ⟨s', i'⟩) ∧ Ended view allO allE sv e s' off' done
  | 0, _, _, _, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | m + 1, s, off, i, I, F, T, h => by
    unfold whileX
    rcases pass_ok h0 hp hn I (q := q) (bufs := bufs) (eof := eof) F T i with ⟨o', s', i', e1, I', F', T', lt⟩ | ⟨s', i', done, e1, E⟩
    · obtain ⟨o2, s2, i2, done, e2, E⟩ := loop_ok h0 hp hn m s' o' i' I' F' T' (by omega)
      exact ⟨o2, s2, i2, done, by simp only [bind_run, e1]; exact e2, E⟩
    · exact ⟨off, s', i', done, by simp only [bind_run, e1, pure_run], E⟩
/-- From any state of the invariant, with fuel enough, the body ends with the invariant, and says True only when nothing is registered any more. -/
theorem io_ok (h0 : 0 < pipeBuf) (hp : pipeBuf ≤ cap) {n : Nat} {q sv bufs e : Val} {eof : Option Bool} {s : Sys} {off : Nat} {i : List (List Val)} (I : Inv view allO allE s off) (F : Fits sv s) (T : Passing e s)
    (hn : left_ view allO allE s off + s.clock.length + 3 < n) : ∃ (off' : Nat) (s' : Sys) (i' : List (List Val)) (done : Bool),
      communicateIo (pipes cap pipeBuf).W n (q, sv, .str view, .int off, bufs, e, eof.map Val.bool) ⟨s, i⟩ = (.ok (.tup [.int off', .bool done]), ⟨s', i'⟩) ∧ Ended view allO allE sv e s' off' done := by
  obtain ⟨o', s', i', done, e1, E⟩ := loop_ok h0 hp (n := n) (by omega) (q := q) (bufs := bufs) (eof := eof.getD false) n s off i I F T (by omega)
  refine ⟨o', s', i', done, ?_, E⟩
  unfold communicateIo; dsimp only
  have eo : (eof.map Val.bool).getD ((pipes cap pipeBuf).W.bool false) = Val.bool (eof.getD false) := by cases eof <;> rfl
  rw [eo]
  have ff : (do let b ← (pipes cap pipeBuf).W.truth sv; if b = true then (pipes cap pipeBuf).W.call "_.fileno()" [sv] else return (pipes cap pipeBuf).W.none : LM Sys Val) ⟨s, i⟩ = (.ok (fOf sv), ⟨s, i⟩) := by
    rcases F with h | h
    · subst h; rfl
    · rw [h.1]; rfl
  rw [bind_run, ff]
  dsimp only
  have b := bind_run (whileX (pipes cap pipeBuf).W (pass cap pipeBuf n q sv (fOf sv) bufs (.bool (eof.getD false)) e view) n (.int off)) (fun r => (pure ((pipes cap pipeBuf).W.tup [r.1, (pipes cap pipeBuf).W.bool r.2]) : LM Sys Val)) ⟨s, i⟩
  rw [e1] at b
  exact b
end
end PyLean.CoreLibs.SubprocMod

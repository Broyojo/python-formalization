import PyLean.Pickle.DecSim

/-!
The readers of the two unpicklers in step: `_Unframer.read` and `readline`
(`Lib/pickle.py:284-308`) against `_Unpickler_Read` and `_Unpickler_Readline`
(`Modules/_pickle.c:1464-1503`, :1606-1637) with `_Unpickler_LeaveFrame`
(:1280-1289), from every pair of states related by `DR`, frames included.
-/

namespace PyLean.Pickle

open PyLean

/-! ## The frame as a slice of the input -/

theorem frame_slice {inp f : Bytes} {pos fp idx : Nat} (hf : f = (inp.drop (pos - f.length)).take f.length)
    (hfp : fp ≤ f.length) (hfl : f.length ≤ pos) (hidx : idx + (f.length - fp) = pos) :
    f.drop fp = (inp.drop idx).take (f.length - fp) := by
  conv => lhs; rw [hf]
  rw [List.drop_take, List.drop_drop]
  have e : pos - f.length + fp = idx := by omega
  rw [e]

theorem frame_take {inp f : Bytes} {pos fp idx n : Nat} (hf : f = (inp.drop (pos - f.length)).take f.length)
    (hfp : fp ≤ f.length) (hfl : f.length ≤ pos) (hidx : idx + (f.length - fp) = pos)
    (hn : n ≤ f.length - fp) : (f.drop fp).take n = (inp.drop idx).take n := by
  rw [frame_slice hf hfp hfl hidx, List.take_take, Nat.min_eq_left hn]

theorem take_drop_len {inp : Bytes} {pos n : Nat} (h : pos ≤ inp.length) :
    ((inp.drop pos).take n).length = min n (inp.length - pos) := by
  rw [List.length_take, List.length_drop]

/-! ## C's reader in the frame cases -/

theorem cRead_leave (c : CSt) (n fe : Nat) (h : ¬ c.idx + n ≤ c.inputLen) (ho : ¬ c.idx > ssizeMaxN - n)
    (hf : c.frameEnd = some fe) (hlt : ¬ c.idx < fe) :
    (cRead n).run c = if n ≤ c.savedInputLen - c.idx then
        .ok ((c.inp.drop c.idx).take n,
          { c with inputLen := c.savedInputLen, frameEnd := none, idx := c.idx + n })
      else .error truncated := by
  obtain ⟨inp, idx, inputLen, frameEnd, saved, stack, marks, memo, memoSize, memoLen, memoDict, heap, proto⟩ := c
  simp only at h ho hf hlt ⊢
  subst hf
  by_cases hle : n ≤ saved - idx
  · simp only [StateT.run, cRead, cLeaveFrame, Bind.bind, StateT.bind, Except.bind, get, getThe,
      MonadStateOf.get, StateT.get, set, MonadStateOf.set, StateT.set, pure, Except.pure, StateT.pure,
      modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, cThrow, throw, throwThe,
      MonadExceptOf.throw, StateT.lift, if_neg h, if_neg ho, decide_eq_false hlt, Bool.false_eq_true,
      if_false, if_pos hle]
  · simp only [StateT.run, cRead, cLeaveFrame, Bind.bind, StateT.bind, Except.bind, get, getThe,
      MonadStateOf.get, StateT.get, set, MonadStateOf.set, StateT.set, pure, Except.pure, StateT.pure,
      modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, cThrow, throw, throwThe,
      MonadExceptOf.throw, StateT.lift, if_neg h, if_neg ho, decide_eq_false hlt, Bool.false_eq_true,
      if_false, if_neg hle, Function.comp]

theorem cRead_overflow (c : CSt) (n : Nat) (h : ¬ c.idx + n ≤ c.inputLen) (ho : c.idx > ssizeMaxN - n) :
    (cRead n).run c = .error (unpicklingError "read would overflow (invalid bytecode)") := by
  simp only [StateT.run, cRead, Bind.bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get,
    StateT.get, cThrow, throw, throwThe, MonadExceptOf.throw, pure, Except.pure, StateT.pure, StateT.lift,
    if_neg h, if_pos ho, Function.comp]

/-! ## The read simulation -/

/-- A reader step that keeps everything else: the new states are related when the
readers are. -/
theorem DR.rd {inp : Bytes} {pos pos' : Nat} {fr fr' : Option (Bytes × Nat)} {stack : List DV}
    {mt : List (List DV)} {memo : List (Int × DV)} {heap : Heap} {proto : Nat}
    {cinp : Bytes} {idx idx' il il' : Nat} {fe fe' : Option Nat} {sv sv' : Nat} {cstack : List DV}
    {marks : List Nat} {cmemo : List (Nat × DV)} {ms ml : Nat} {md : List (Nat × DV)} {cheap : Heap}
    {cproto : Nat}
    (h : DR ⟨inp, pos, fr, stack, mt, memo, heap, proto⟩
      ⟨cinp, idx, il, fe, sv, cstack, marks, cmemo, ms, ml, md, cheap, cproto⟩)
    (hrr : RR ⟨inp, pos', fr', stack, mt, memo, heap, proto⟩
      ⟨cinp, idx', il', fe', sv', cstack, marks, cmemo, ms, ml, md, cheap, cproto⟩) :
    DR ⟨inp, pos', fr', stack, mt, memo, heap, proto⟩
      ⟨cinp, idx', il', fe', sv', cstack, marks, cmemo, ms, ml, md, cheap, cproto⟩ :=
  ⟨h.inp, hrr, h.stack, h.marks, h.memo, h.memoDict, h.memoLen, h.memoKeys, h.memoSize32, h.heap, h.proto,
    h.size⟩

/-- `_Unframer.read(n)` and `_Unpickler_Read(n)` from related states: the same bytes
and related states, or C fails and Python fails too or is left with nothing to read. -/
theorem sim_read (n : Nat) : MSim (fun a b => a = b ∧ b.length = n) (pyRead n) (cRead n) := by
  intro p c h
  obtain ⟨inp, pos, frame, stack, mt, memo, heap, proto⟩ := p
  obtain ⟨cinp, idx, inputLen, frameEnd, saved, cstack, marks, cmemo, memoSize, memoLen, memoDict, cheap,
    cproto⟩ := c
  have hrr := h.rr
  have hinp : cinp = inp := h.inp
  have hsz : inp.length ≤ ssizeMaxN := h.size
  subst hinp
  cases frame with
  | none =>
    simp only [RR] at hrr
    obtain ⟨hfe, hidx, hil, hpos⟩ := hrr
    subst hfe hidx hil
    rw [read_none _ rfl, fileRead_run]
    by_cases hfit : idx + n ≤ cinp.length
    · rw [cRead_fast _ n hfit]
      show (_ = _ ∧ _) ∧ DR _ _
      have hl : ((cinp.drop idx).take n).length = n := by simp only [List.length_take, List.length_drop]; omega
      refine ⟨⟨rfl, hl⟩, ?_⟩
      simp only [hl]
      exact h.rd (by simp only [RR, true_and]; omega)
    · obtain ⟨e, hre, he⟩ := cRead_noframe (CSt.mk cinp idx cinp.length none saved cstack marks cmemo memoSize
        memoLen memoDict cheap cproto) n hfit rfl
      rw [he]
      show Doom _ ∧ _
      refine ⟨⟨?_, trivial⟩, hre⟩
      show cinp.length ≤ idx + _
      simp only [List.length_take, List.length_drop]; omega
  | some fr =>
    obtain ⟨f, fp⟩ := fr
    simp only [RR] at hrr
    obtain ⟨hfp, hpos, hA | hB⟩ := hrr
    · obtain ⟨hfe, hfl, hidx, hil, hsv, hfs⟩ := hA
      subst hfe hil hsv
      by_cases hfit : fp + n ≤ f.length
      · have hl : ((f.drop fp).take n).length = n := by rw [List.length_take, List.length_drop]; omega
        rw [read_frame_ok _ f fp n rfl hl, cRead_fast _ n (by simp only; omega)]
        show (_ = _ ∧ _) ∧ DR _ _
        refine ⟨⟨frame_take hfs hfp hfl hidx (by omega), by rw [← frame_take hfs hfp hfl hidx (by omega)]; exact hl⟩, ?_⟩
        exact h.rd (by simp only [RR]; exact ⟨by omega, hpos, Or.inl ⟨trivial, hfl, by omega, trivial, trivial, hfs⟩⟩)
      · by_cases hmid : fp < f.length
        · have hne : (f.drop fp).take n ≠ [] := by
            intro e
            have := congrArg List.length e
            rw [List.length_take, List.length_drop] at this
            simp at this; omega
          have hsh : ((f.drop fp).take n).length < n := by rw [List.length_take, List.length_drop]; omega
          obtain ⟨e1, he1⟩ := read_frame_short (PySt.mk cinp inputLen (some (f, fp)) stack mt memo heap proto) f fp n rfl hne hsh
          obtain ⟨e2, hre2, he2⟩ := cRead_straddle (CSt.mk cinp idx inputLen (some inputLen) cinp.length cstack marks cmemo
            memoSize memoLen memoDict cheap cproto) n inputLen (by simp only; omega) rfl (by simp only; omega)
          rw [he1, he2]; exact Or.inr hre2
        · have hfpe : fp = f.length := by omega
          have hd : (f.drop fp).take n = [] := by rw [hfpe, List.drop_length, List.take_nil]
          have hn : n ≠ 0 := by omega
          rw [read_frame_empty _ f fp n rfl hd hn, fileRead_run]
          have hidx' : idx = inputLen := by omega
          subst hidx'
          by_cases ho : idx > ssizeMaxN - n
          · rw [cRead_overflow _ n (by simp only; omega) ho]
            show Doom _ ∧ _
            refine ⟨⟨?_, trivial⟩, Or.inr (Or.inr rfl)⟩
            show cinp.length ≤ idx + _
            simp only [List.length_take, List.length_drop]; omega
          · rw [cRead_leave _ n idx (by simp only; omega) ho rfl (by simp only; omega)]
            simp only
            by_cases hle : n ≤ cinp.length - idx
            · rw [if_pos hle]
              show (_ = _ ∧ _) ∧ DR _ _
              have hl : ((cinp.drop idx).take n).length = n := by simp only [List.length_take, List.length_drop]; omega
              refine ⟨⟨rfl, hl⟩, ?_⟩
              simp only [hl]
              exact h.rd (by simp only [RR, true_and]; omega)
            · rw [if_neg hle]
              show Doom _ ∧ _
              refine ⟨⟨?_, trivial⟩, Or.inl rfl⟩
              show cinp.length ≤ idx + _
              simp only [List.length_take, List.length_drop]; omega
    · obtain ⟨hfpe, hfe, hidx, hil⟩ := hB
      subst hfe hidx hil hfpe
      by_cases hn : n = 0
      · subst hn
        have hl : ((f.drop f.length).take 0).length = 0 := by simp
        rw [read_frame_ok _ f f.length 0 rfl hl, cRead_fast _ 0 (by simp only; omega)]
        show (_ = _ ∧ _) ∧ DR _ _
        refine ⟨⟨by simp, by simp⟩, ?_⟩
        exact h.rd (by simp only [RR]; exact ⟨by omega, hpos, Or.inr ⟨by first | trivial | omega, by first | trivial | omega, by first | trivial | omega, by first | trivial | omega⟩⟩)
      · have hd : (f.drop f.length).take n = [] := by rw [List.drop_length, List.take_nil]
        rw [read_frame_empty _ f f.length n rfl hd hn, fileRead_run]
        by_cases hfit : idx + n ≤ cinp.length
        · rw [cRead_fast _ n hfit]
          show (_ = _ ∧ _) ∧ DR _ _
          have hl : ((cinp.drop idx).take n).length = n := by simp only [List.length_take, List.length_drop]; omega
          refine ⟨⟨rfl, hl⟩, ?_⟩
          simp only [hl]
          exact h.rd (by simp only [RR, true_and]; omega)
        · obtain ⟨e, hre, he⟩ := cRead_noframe (CSt.mk cinp idx cinp.length none saved cstack marks cmemo memoSize
            memoLen memoDict cheap cproto) n hfit rfl
          rw [he]
          show Doom _ ∧ _
          refine ⟨⟨?_, trivial⟩, hre⟩
          show cinp.length ≤ idx + _
          simp only [List.length_take, List.length_drop]; omega

end PyLean.Pickle

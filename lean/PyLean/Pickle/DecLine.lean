import PyLean.Pickle.DecStep

/-!
`_Unframer.readline` (`Lib/pickle.py:297-308`) against `_Unpickler_Readline`
(`Modules/_pickle.c:1606-1637`) from every pair of related states, frames included.
-/

namespace PyLean.Pickle

open PyLean

theorem findIdx_lt {l : Bytes} {i : Nat} (h : l.findIdx? (· == nl) = some i) : i < l.length :=
  (List.findIdx?_eq_some_iff_getElem.mp h).1

theorem take_succ_len {l : Bytes} {i : Nat} (h : l.findIdx? (· == nl) = some i) :
    (l.take (i + 1)).length = i + 1 := by
  have := findIdx_lt h
  rw [List.length_take]; omega

theorem take_succ_last {l : Bytes} {i : Nat} (h : l.findIdx? (· == nl) = some i) :
    (l.take (i + 1)).getLast? = some nl := by
  obtain ⟨hi, hp, _⟩ := List.findIdx?_eq_some_iff_getElem.mp h
  rw [List.getLast?_take]
  simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel, List.getElem?_eq_getElem hi, Option.or_some]
  simp only [beq_iff_eq] at hp
  rw [hp]; rfl

theorem take_succ_ne {l : Bytes} {i : Nat} (h : l.findIdx? (· == nl) = some i) : l.take (i + 1) ≠ [] := by
  intro e
  have := congrArg List.length e
  rw [take_succ_len h] at this
  simp at this

theorem last_ne_nl {l : Bytes} (h : l.findIdx? (· == nl) = none) : l.getLast? ≠ some nl := by
  intro e
  have hm := List.mem_of_getLast? e
  have := (List.findIdx?_eq_none_iff.mp h) nl hm
  simp at this

/-! ## Python -/

theorem fileReadline_run (p : PySt) :
    fileReadline.run p =
      .ok ((match (p.inp.drop p.pos).findIdx? (· == nl) with
            | some i => (p.inp.drop p.pos).take (i + 1)
            | none => p.inp.drop p.pos),
        { p with pos := p.pos + (match (p.inp.drop p.pos).findIdx? (· == nl) with
            | some i => (p.inp.drop p.pos).take (i + 1)
            | none => p.inp.drop p.pos).length }) := rfl

theorem pyReadline_none (p : PySt) (h : p.frame = none) : pyReadline.run p = fileReadline.run p := by
  obtain ⟨inp, pos, frame, stack, mt, memo, heap, proto⟩ := p
  simp only at h
  subst h
  rfl

theorem pyReadline_found (p : PySt) (f : Bytes) (fp i : Nat) (h : p.frame = some (f, fp))
    (hi : (f.drop fp).findIdx? (· == nl) = some i) :
    pyReadline.run p = .ok ((f.drop fp).take (i + 1), { p with frame := some (f, fp + (i + 1)) }) := by
  obtain ⟨inp, pos, frame, stack, mt, memo, heap, proto⟩ := p
  simp only at h
  subst h
  have hne := take_succ_ne hi
  have hl := take_succ_last hi
  have hlen := take_succ_len hi
  simp only [StateT.run, pyReadline, Bind.bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get,
    StateT.get, set, MonadStateOf.set, StateT.set, pure, Except.pure, StateT.pure, hi, hlen, if_neg hne, hl,
    ne_eq, not_true_eq_false, if_false]

theorem pyReadline_empty (p : PySt) (f : Bytes) (fp : Nat) (h : p.frame = some (f, fp))
    (hr : f.drop fp = []) : pyReadline.run p = fileReadline.run { p with frame := none } := by
  obtain ⟨inp, pos, frame, stack, mt, memo, heap, proto⟩ := p
  simp only at h
  subst h
  simp only [StateT.run, pyReadline, Bind.bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get,
    StateT.get, set, MonadStateOf.set, StateT.set, pure, Except.pure, StateT.pure, hr, List.findIdx?_nil,
    List.length_nil, Nat.add_zero, if_true, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]

theorem pyReadline_nonl (p : PySt) (f : Bytes) (fp : Nat) (h : p.frame = some (f, fp))
    (hr : f.drop fp ≠ []) (hn : (f.drop fp).findIdx? (· == nl) = none) : ∃ e, pyReadline.run p = .error e := by
  obtain ⟨inp, pos, frame, stack, mt, memo, heap, proto⟩ := p
  simp only at h
  subst h
  have hl := last_ne_nl hn
  exact ⟨_, by
    simp only [StateT.run, pyReadline, Bind.bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get,
      StateT.get, set, MonadStateOf.set, StateT.set, pure, Except.pure, StateT.pure, hn, if_neg hr,
      if_pos hl, pyThrow, throw, throwThe, MonadExceptOf.throw, StateT.lift, Function.comp]; rfl⟩

/-! ## C -/

theorem cReadline_found (c : CSt) (i : Nat)
    (hw : ((c.inp.drop c.idx).take (c.inputLen - c.idx)).findIdx? (· == nl) = some i) :
    cReadline.run c = .ok (((c.inp.drop c.idx).take (c.inputLen - c.idx)).take (i + 1),
      { c with idx := c.idx + i + 1 }) := by
  simp only [StateT.run, cReadline, Bind.bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get,
    StateT.get, set, MonadStateOf.set, StateT.set, pure, Except.pure, StateT.pure, hw]

theorem cReadline_nf_noframe (c : CSt)
    (hw : ((c.inp.drop c.idx).take (c.inputLen - c.idx)).findIdx? (· == nl) = none)
    (hf : c.frameEnd = none) : ∃ e, ReadErr e ∧ cReadline.run c = .error e := ⟨_, Or.inl rfl, by
  simp only [StateT.run, cReadline, Bind.bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get,
    StateT.get, pure, Except.pure, StateT.pure, hw, hf, cThrow, throw, throwThe, MonadExceptOf.throw,
    StateT.lift, Function.comp]⟩

theorem cReadline_straddle (c : CSt) (fe : Nat)
    (hw : ((c.inp.drop c.idx).take (c.inputLen - c.idx)).findIdx? (· == nl) = none)
    (hf : c.frameEnd = some fe) (hlt : c.idx < fe) : ∃ e, ReadErr e ∧ cReadline.run c = .error e := ⟨_, Or.inr (Or.inl rfl), by
  simp only [StateT.run, cReadline, Bind.bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get,
    StateT.get, pure, Except.pure, StateT.pure, hw, hf, cLeaveFrame, decide_eq_true hlt, if_true, cThrow,
    throw, throwThe, MonadExceptOf.throw, StateT.lift, Function.comp]⟩

theorem cReadline_leave (c : CSt) (fe : Nat)
    (hw : ((c.inp.drop c.idx).take (c.inputLen - c.idx)).findIdx? (· == nl) = none)
    (hf : c.frameEnd = some fe) (hlt : ¬ c.idx < fe) :
    cReadline.run c =
      (match ((c.inp.drop c.idx).take (c.savedInputLen - c.idx)).findIdx? (· == nl) with
        | some i => .ok (((c.inp.drop c.idx).take (c.savedInputLen - c.idx)).take (i + 1),
            { c with inputLen := c.savedInputLen, frameEnd := none, idx := c.idx + i + 1 })
        | none => .error truncated) := by
  obtain ⟨inp, idx, inputLen, frameEnd, saved, stack, marks, memo, memoSize, memoLen, memoDict, heap, proto⟩ := c
  simp only at hw hf hlt ⊢
  subst hf
  cases h2 : ((inp.drop idx).take (saved - idx)).findIdx? (· == nl) with
  | some i =>
    simp only [StateT.run, cReadline, Bind.bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get,
      StateT.get, set, MonadStateOf.set, StateT.set, pure, Except.pure, StateT.pure, hw, cLeaveFrame,
      decide_eq_false hlt, Bool.false_eq_true, if_false, modify, modifyGet, MonadStateOf.modifyGet,
      StateT.modifyGet, h2]
  | none =>
    simp only [StateT.run, cReadline, Bind.bind, StateT.bind, Except.bind, get, getThe, MonadStateOf.get,
      StateT.get, set, MonadStateOf.set, StateT.set, pure, Except.pure, StateT.pure, hw, cLeaveFrame,
      decide_eq_false hlt, Bool.false_eq_true, if_false, modify, modifyGet, MonadStateOf.modifyGet,
      StateT.modifyGet, h2, cThrow, throw, throwThe, MonadExceptOf.throw, StateT.lift, Function.comp]

/-! ## The simulation -/

/-- Outside any frame, a C result that agrees with the line Python's `readline`
finds is related to it. -/
theorem flat_line {inp : Bytes} {pos0 pos : Nat} {fr0 : Option (Bytes × Nat)} {stack : List DV}
    {mt : List (List DV)} {memo : List (Int × DV)} {heap : Heap} {proto : Nat}
    {idx0 il0 : Nat} {fe0 : Option Nat} {sv0 sv : Nat} {cstack : List DV}
    {marks : List Nat} {cmemo : List (Nat × DV)} {ms ml : Nat} {md : List (Nat × DV)} {cheap : Heap}
    {cproto : Nat}
    (h : DR ⟨inp, pos0, fr0, stack, mt, memo, heap, proto⟩
      ⟨inp, idx0, il0, fe0, sv0, cstack, marks, cmemo, ms, ml, md, cheap, cproto⟩)
    (hpos : pos ≤ inp.length) (r : Except PyExc (Bytes × CSt))
    (hfound : ∀ i, (inp.drop pos).findIdx? (· == nl) = some i →
      r = .ok ((inp.drop pos).take (i + 1),
        ⟨inp, pos + i + 1, inp.length, none, sv, cstack, marks, cmemo, ms, ml, md, cheap, cproto⟩))
    (hnf : (inp.drop pos).findIdx? (· == nl) = none → ∃ e, ReadErr e ∧ r = .error e) :
    DOut (· = ·) r (fileReadline.run ⟨inp, pos, none, stack, mt, memo, heap, proto⟩) := by
  rw [fileReadline_run]
  simp only
  cases hfi : (inp.drop pos).findIdx? (· == nl) with
  | some i =>
    rw [hfound i hfi]
    simp only
    have hl := take_succ_len hfi
    have hlt := findIdx_lt hfi
    rw [List.length_drop] at hlt
    rw [hl]
    show _ = _ ∧ DR _ _
    refine ⟨rfl, ?_⟩
    have e : pos + i + 1 = pos + (i + 1) := by omega
    rw [e]
    exact h.rd (by simp only [RR, true_and]; omega)
  | none =>
    obtain ⟨e, hre, he⟩ := hnf hfi
    rw [he]
    show Doom _ ∧ _
    refine ⟨⟨?_, trivial⟩, hre⟩
    show inp.length ≤ pos + _
    rw [List.length_drop]; omega

theorem window_all {inp : Bytes} {idx : Nat} : (inp.drop idx).take (inp.length - idx) = inp.drop idx :=
  List.take_of_length_le (by rw [List.length_drop]; exact Nat.le_refl _)

/-- `_Unframer.readline()` and `_Unpickler_Readline` from related states: the same
line and related states, or C fails and Python fails too or reads to the end. -/
theorem sim_readline : MSim (· = ·) pyReadline cReadline := by
  intro p c h
  obtain ⟨inp, pos, frame, stack, mt, memo, heap, proto⟩ := p
  obtain ⟨cinp, idx, inputLen, frameEnd, saved, cstack, marks, cmemo, memoSize, memoLen, memoDict, cheap,
    cproto⟩ := c
  have hrr := h.rr
  have hinp : cinp = inp := h.inp
  subst hinp
  cases frame with
  | none =>
    simp only [RR] at hrr
    obtain ⟨hfe, hidx, hil, hpos⟩ := hrr
    subst hfe hidx hil
    rw [pyReadline_none _ rfl]
    apply flat_line (sv := saved) h hpos
    · intro i hi
      rw [← window_all] at hi
      rw [cReadline_found _ i hi]
      simp only [window_all]
    · intro hn
      rw [← window_all] at hn
      exact cReadline_nf_noframe _ hn rfl
  | some fr =>
    obtain ⟨f, fp⟩ := fr
    simp only [RR] at hrr
    obtain ⟨hfp, hpos, hA | hB⟩ := hrr
    · obtain ⟨hfe, hfl, hidx, hil, hsv, hfs⟩ := hA
      subst hfe hil hsv
      have hwin : (cinp.drop idx).take (inputLen - idx) = f.drop fp := by
        rw [frame_slice hfs hfp hfl hidx]
        congr 1; omega
      by_cases hmid : fp < f.length
      · cases hfi : (f.drop fp).findIdx? (· == nl) with
        | some i =>
          rw [pyReadline_found _ f fp i rfl hfi]
          have hw : ((cinp.drop idx).take (inputLen - idx)).findIdx? (· == nl) = some i := by rw [hwin]; exact hfi
          rw [cReadline_found (CSt.mk cinp idx inputLen (some inputLen) cinp.length cstack marks cmemo
            memoSize memoLen memoDict cheap cproto) i hw]
          simp only [hwin]
          show _ = _ ∧ DR _ _
          refine ⟨rfl, ?_⟩
          have hlt := findIdx_lt hfi
          rw [List.length_drop] at hlt
          exact h.rd (by simp only [RR]; exact ⟨by omega, hpos, Or.inl ⟨trivial, hfl, by omega, trivial, trivial, hfs⟩⟩)
        | none =>
          have hne : f.drop fp ≠ [] := by
            intro e; have := congrArg List.length e; simp at this; omega
          obtain ⟨e1, he1⟩ := pyReadline_nonl (PySt.mk cinp inputLen (some (f, fp)) stack mt memo heap proto)
            f fp rfl hne hfi
          have hw : ((cinp.drop idx).take (inputLen - idx)).findIdx? (· == nl) = none := by rw [hwin]; exact hfi
          obtain ⟨e2, hre2, he2⟩ := cReadline_straddle (CSt.mk cinp idx inputLen (some inputLen) cinp.length cstack
            marks cmemo memoSize memoLen memoDict cheap cproto) inputLen hw rfl (by simp only; omega)
          rw [he1, he2]; exact Or.inr hre2
      · have hfpe : fp = f.length := by omega
        have hr : f.drop fp = [] := by rw [hfpe, List.drop_length]
        rw [pyReadline_empty _ f fp rfl hr]
        have hidx' : idx = inputLen := by omega
        subst hidx'
        have hw : ((cinp.drop idx).take (idx - idx)).findIdx? (· == nl) = none := by
          rw [Nat.sub_self, List.take_zero]; rfl
        rw [cReadline_leave (CSt.mk cinp idx idx (some idx) cinp.length cstack marks cmemo memoSize memoLen
          memoDict cheap cproto) idx hw rfl (by simp only; omega)]
        simp only [window_all]
        apply flat_line (sv := cinp.length) h hpos
        · intro i hi
          simp only [hi]
        · intro hn
          simp only [hn]
          exact ⟨_, Or.inl rfl, rfl⟩
    · obtain ⟨hfpe, hfe, hidx, hil⟩ := hB
      subst hfe hidx hil hfpe
      have hr : f.drop f.length = [] := List.drop_length
      rw [pyReadline_empty _ f f.length rfl hr]
      apply flat_line (sv := saved) h hpos
      · intro i hi
        rw [← window_all] at hi
        rw [cReadline_found _ i hi]
        simp only [window_all]
      · intro hn
        rw [← window_all] at hn
        exact cReadline_nf_noframe _ hn rfl

end PyLean.Pickle

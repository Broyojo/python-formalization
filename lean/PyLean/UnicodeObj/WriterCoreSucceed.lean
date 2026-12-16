import PyLean.UnicodeObj.WriterCoreProps

/-!
# When nothing fails to allocate, every writer call succeeds

`CoreSim` and the other properties allow `MemoryError` on every call, as they must for an arbitrary
allocator. This file says the converse: with an allocator that never fails (`noFail`) and sizes
far below `PyUnicode_New`'s limit (`Small`, every count at most 2**58), every call returns 0, so by
`CoreSim` it writes exactly what it is given. The bound is `PyUnicode_New`'s documented
`MemoryError` for a size above `(PY_SSIZE_T_MAX - struct_size) / char_size - 1`
(unicodeobject.c:1325-1326) with room for the 25% overallocation; it is a precondition, not an
assumption of success.
-/

namespace PyLean.UnicodeObj.WCore

/-- The count a call asks for. -/
def opLen : CwOp → Nat
  | .prepare n _ => n
  | .char _ => 1
  | .str s => s.length
  | .sub s _ _ => s.length
  | .ascii b _ => b.length
  | .latin1 b _ => b.length
  | .setMinLength n => n
  | _ => 0

/-- Far below `PyUnicode_New`'s limit: the writer's counts and the call's are at most 2**58. -/
abbrev Small (w : CW) (n : Nat) : Prop :=
  w.pos ≤ 2 ^ 58 ∧ w.size ≤ 2 ^ 58 ∧ w.minLength ≤ 2 ^ 58 ∧ (n : Int) ≤ 2 ^ 58

def okP {α : Type} : Py α → Bool
  | .ok _ => true
  | .error _ => false

/-- **Success.** With an allocator that never fails and small sizes, `PyUnicodeWriter_Create`,
`_PyUnicodeWriter_PrepareInternal`, `_PyUnicodeWriter_PrepareKindInternal`, every writer call and
`_PyUnicodeWriter_Finish` succeed. -/
def CoreSucceed (F : Fns) : Prop :=
  (∀ n : Int, 0 ≤ n → n ≤ 2 ^ 58 → okP (F.create noFail n) = true) ∧
  (∀ (w : CW) (n m : Nat), Reach F noFail w → m ≤ maxUnicode → Small w n →
    okP (F.prepareInternal noFail w n m).2 = true) ∧
  (∀ (w : CW) (k : Nat), Reach F noFail w → (k = 1 ∨ k = 2 ∨ k = 4) → Small w 0 →
    okP (F.prepareKindInternal noFail w k).2 = true) ∧
  (∀ (w : CW) (op : CwOp), Reach F noFail w → op.ok = true → Small w (opLen op) →
    okP (F.step noFail w op).2 = true) ∧
  (∀ w : CW, Reach F noFail w → w.pos ≤ 2 ^ 58 → okP (F.finish noFail w).2 = true)

/-! ## No `MemoryError` below the limit -/

theorem noMem_ne_ub : ub ≠ noMem := by decide

theorem pyNew_noFail {size : Int} {m : Nat} (h : size ≤ 2 ^ 60) :
    pyNew noFail size m ≠ .error noMem := by
  intro he
  unfold pyNew at he
  split at he
  · cases he
  split at he
  · simp [noMem] at he
  split at he
  · simp [noMem] at he
  dsimp only at he
  split at he
  · rename_i hl
    rw [ssizeMax_eq] at hl
    unfold structOf asciiStruct compactStruct at hl
    rcases kindOf_cases (limitOf m) with hk | hk | hk <;> rw [hk] at hl <;> split at hl <;> omega
  split at he
  · rename_i ha; simp [noFail] at ha
  · cases he

theorem resize_noFail {u : SObj} {n : Int} (h : n ≤ 2 ^ 60) :
    resizeCompact noFail u n ≠ .error noMem := by
  intro he
  unfold resizeCompact at he
  split at he
  · unfold resizeCopy at he
    split at he
    · rename_i e he'; simp only [Except.error.injEq] at he; subst he; exact pyNew_noFail h he'
    · split at he
      · cases he
      · exact noMem_ne_ub (by simpa using he)
  · dsimp only at he
    split at he
    · rename_i hl
      rw [ssizeMax_eq] at hl
      unfold structOf asciiStruct compactStruct at hl
      rcases kindOf_cases u.maxv with hk | hk | hk <;> rw [hk] at hl <;> split at hl <;> omega
    split at he
    · rename_i ha; simp [noFail] at ha
    · cases he

theorem fromASCII_noFail {s : Bytes} (h : (s.length : Int) ≤ 2 ^ 60) :
    fromASCII noFail s ≠ .error noMem := by
  intro he
  unfold fromASCII at he
  split at he
  · cases he
  split at he
  · rename_i e he'; simp only [Except.error.injEq] at he; subst he; exact pyNew_noFail h he'
  · split at he
    · cases he
    · exact noMem_ne_ub (by simpa using he)

theorem newlen_bound (w : CW) {x : Int} (h0 : 0 ≤ x) (hx : x ≤ 2 ^ 59)
    (hm : w.minLength ≤ 2 ^ 58) : atLeastMin w (overalloc w x) ≤ 2 ^ 60 := by
  unfold atLeastMin overalloc
  split <;> split <;> omega

theorem prep_noFail {w : CW} (hw : Inv w) {n : Int} {m : Nat} (hn : 0 ≤ n) (hnb : n ≤ 2 ^ 58)
    (hs : w.pos ≤ 2 ^ 58 ∧ w.size ≤ 2 ^ 58 ∧ w.minLength ≤ 2 ^ 58) :
    (prepareInternalB update noFail w n m).2 ≠ .error noMem := by
  have hp := hw.pos
  have hnl := newlen_bound w (x := w.pos + n) (by omega) (by omega) hs.2.2
  have hsz : w.size ≤ 2 ^ 60 := by omega
  intro h
  unfold prepareInternalB at h
  split at h
  · rename_i hov; rw [ssizeMax_eq] at hov; omega
  repeat' ((try dsimp only at h); split at h)
  all_goals (try (exact noMem_ne_ub (by simpa using h)))
  all_goals (try (cases h))
  all_goals (try (rename_i he; exact pyNew_noFail hnl he))
  all_goals (try (rename_i he; exact pyNew_noFail hsz he))
  all_goals (try (rename_i he; exact resize_noFail hnl he))

theorem prepM_noFail {w : CW} (hw : Inv w) {n : Int} {m : Nat} (hn : 0 ≤ n) (hnb : n ≤ 2 ^ 58)
    (hs : w.pos ≤ 2 ^ 58 ∧ w.size ≤ 2 ^ 58 ∧ w.minLength ≤ 2 ^ 58) :
    (prepareM (prepareInternalB update) noFail w n m).2 ≠ .error noMem := by
  unfold prepareM
  split
  · intro h; cases h
  split
  · intro h; cases h
  · exact prep_noFail hw hn hnb hs

theorem put_ne (w : CW) (s : Str) : (put w s).2 ≠ .error noMem := by
  unfold put
  split
  · exact fun h => noMem_ne_ub (by simpa using h)
  · split
    · split
      · intro h; cases h
      · exact fun h => noMem_ne_ub (by simpa using h)
    · exact fun h => noMem_ne_ub (by simpa using h)

/-- After a `Prepare` that did not raise `MemoryError`, a write does not either. -/
theorem after_ne {p : CW × Py Unit} (hp : p.2 ≠ .error noMem) (g : CW → CW × Py Unit)
    (hg : ∀ w, (g w).2 ≠ .error noMem) :
    ((match p with
      | (w, .error e) => (w, .error e)
      | (w, .ok ()) => g w : CW × Py Unit)).2 ≠ .error noMem := by
  obtain ⟨w, r⟩ := p
  cases r with
  | error e => exact hp
  | ok u => exact hg w

theorem kindput_ne (bytes : Str) (w : CW) :
    (if w.kind = 1 ∨ w.kind = 2 ∨ w.kind = 4 then put w bytes else (w, .error ub)).2 ≠
      .error noMem := by
  split
  · exact put_ne _ _
  · exact fun h => noMem_ne_ub (by simpa using h)

/-- After a `Prepare` that did not raise `MemoryError`, the write that follows does not either. -/
macro "after_tac" hp:term : tactic => `(tactic| (
  split
  next _ e heq =>
    intro h; simp only [Except.error.injEq] at h; subst h
    have hq := $hp; rw [heq] at hq; exact hq rfl
  next => first | exact put_ne _ _ | exact kindput_ne _ _))

theorem step_noFail {w : CW} (hw : Inv w) {op : CwOp} (hv : op.ok = true)
    (hs : Small w (opLen op)) : (Bodies.real.link.step noFail w op).2 ≠ .error noMem := by
  obtain ⟨h1, h2, h3, h4⟩ := hs
  have hs3 : w.pos ≤ 2 ^ 58 ∧ w.size ≤ 2 ^ 58 ∧ w.minLength ≤ 2 ^ 58 := ⟨h1, h2, h3⟩
  cases op with
  | prepare n m => exact prepM_noFail hw (by omega) h4 hs3
  | prepareKind k =>
    show (prepareKindM (prepareKindInternalB (prepareInternalB update)) noFail w k).2 ≠ _
    unfold prepareKindM
    split
    · intro h; cases h
    · unfold prepareKindInternalB
      split
      · exact prep_noFail hw (Int.le_refl _) (by omega) hs3
      · exact prep_noFail hw (Int.le_refl _) (by omega) hs3
      · exact prep_noFail hw (Int.le_refl _) (by omega) hs3
      · exact fun h => noMem_ne_ub (by simpa using h)
  | char c =>
    show (writeCharB (prepareInternalB update) noFail w c).2 ≠ _
    unfold writeCharB
    after_tac (prepM_noFail hw (n := 1) (m := c) (by omega) (by omega) hs3)
  | str s =>
    show (writeStrB update (prepareInternalB update) noFail w s).2 ≠ _
    unfold writeStrB
    dsimp only
    split
    · intro h; cases h
    split
    · split
      · intro h; cases h
      · after_tac (prep_noFail hw (n := s.length) (m := strMaxv s) (by omega) (by simpa [opLen] using h4)
          hs3)
    · exact put_ne _ _
  | sub s a b =>
    simp only [CwOp.ok, Bool.and_eq_true, decide_eq_true_eq] at hv
    show (writeSubstringB (writeStrB update (prepareInternalB update)) (prepareInternalB update)
      noFail w s a b).2 ≠ _
    unfold writeSubstringB
    split
    · -- the whole str: `_PyUnicodeWriter_WriteStr`
      unfold writeStrB
      dsimp only
      split
      · intro h; cases h
      split
      · split
        · intro h; cases h
        · after_tac (prep_noFail hw (n := s.length) (m := strMaxv s) (by omega)
            (by simpa [opLen] using h4) hs3)
      · exact put_ne _ _
    dsimp only
    split
    · intro h; cases h
    · after_tac (prepM_noFail hw (n := (b : Int) - a)
        (m := if strMaxv s > w.maxchar then findMaxChar s a b else w.maxchar) (by omega)
        (by simp only [opLen] at h4; omega) hs3)
  | ascii b n =>
    simp only [CwOp.ok, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hv
    have hwl : (written (.ascii b n)).length ≤ b.length := by
      simp only [written]; split
      · exact (List.takeWhile_sublist _).length_le
      · simp only [List.length_take]; omega
    have hlen := ascii_len hv.1.1
    show (writeASCIIB update (prepareInternalB update) noFail w b n).2 ≠ _
    unfold writeASCIIB
    dsimp only
    have hbytes : (if n = -1 then b.takeWhile (· != 0) else b.take n.toNat) =
      written (.ascii b n) := rfl
    rw [hbytes]
    have hL0 : (if n = -1 then (((written (.ascii b n)).length : Nat) : Int) else n) =
        ((written (.ascii b n)).length : Int) := by
      by_cases hn1 : n = -1
      · simp only [hn1, ↓reduceIte]
      · simp only [hn1, ↓reduceIte] at hlen ⊢; omega
    rw [hL0]
    have hwl' : ((written (.ascii b n)).length : Int) ≤ 2 ^ 58 := by
      simp only [opLen] at h4; omega
    split
    · intro h; cases h
    split
    · split
      · rename_i e he
        intro h; simp only [Except.error.injEq] at h; subst h
        exact fromASCII_noFail (by omega) he
      · intro h; cases h
    · after_tac (prepM_noFail hw (n := ((written (.ascii b n)).length : Int)) (m := 127) (by omega)
        hwl' hs3)
  | latin1 b n =>
    simp only [CwOp.ok, Bool.and_eq_true, decide_eq_true_eq] at hv
    show (writeLatin1B (prepareInternalB update) noFail w b n).2 ≠ _
    unfold writeLatin1B
    split
    · intro h; cases h
    dsimp only
    · after_tac (prepM_noFail hw (n := (n : Int)) (m := ucs1FindMax (b.take n)) (by omega)
        (by simp only [opLen] at h4; omega) hs3)
  | setOverallocate v => intro h; cases h
  | setMinLength n => intro h; cases h

theorem finish_noFail {w : CW} (hw : Inv w) (hp : w.pos ≤ 2 ^ 58) :
    (finish noFail w).2 ≠ .error noMem := by
  unfold finish
  split
  · intro h; cases h
  split
  · exact fun h => noMem_ne_ub (by simpa using h)
  dsimp only
  split
  · intro h; cases h
  split
  · split
    · rename_i e he
      intro h; simp only [Except.error.injEq] at h; subst h
      exact resize_noFail (by omega) he
    · intro h; cases h
  · intro h; cases h

theorem okP_of {α : Type} {r : Py α} (h : r ≠ .error noMem) (h2 : r = .error noMem ∨ okP r = true) :
    okP r = true := by
  rcases h2 with h2 | h2
  · exact absurd h2 h
  · exact h2

theorem coreSucceed_proven : CoreSucceed Bodies.real.link := by
  refine ⟨fun n hn hb => ?_, fun w n m hr hm hs => ?_, fun w k hr hk hs => ?_,
    fun w op hr hv hs => ?_, fun w hr hp => ?_⟩
  · -- Create
    have hc := (coreCreate_proven noFail n).2.2 hn
    generalize hcr : Bodies.real.link.create noFail n = r at hc
    have hne : r ≠ .error noMem := by
      rw [← hcr]
      show createB init (prepareInternalB update) noFail n ≠ _
      unfold createB
      simp only [show ¬ n < 0 by omega, ↓reduceIte, noFail, Bool.false_eq_true]
      have := prepM_noFail (m := 127) inv_init hn hb (by simp [init])
      generalize prepareM (prepareInternalB update) noFail init n 127 = p at this
      obtain ⟨w1, r1⟩ := p
      cases r1 with
      | error e => intro h; simp only [Except.error.injEq] at h; subst h; exact this rfl
      | ok u => intro h; cases h
    cases r with
    | ok _ => rfl
    | error e => simp only [CreateOut] at hc; subst hc; exact absurd rfl hne
  · have hw := reach_inv hr
    have hne := prep_noFail hw (n := n) (m := m) (by omega) hs.2.2.2 ⟨hs.1, hs.2.1, hs.2.2.1⟩
    rcases prep_spec noFail hw (length := n) (maxchar := m) (by omega) hm with ⟨hok, _⟩ | he
    · show okP (prepareInternalB update noFail w n m).2 = true
      rw [hok]; rfl
    · exact absurd (by rw [he]) hne
  · have hw := reach_inv hr
    have key : ∀ m, m ≤ maxUnicode →
        okP (prepareInternalB update noFail w 0 m).2 = true := by
      intro m hm
      have hne := prep_noFail hw (n := 0) (m := m) (Int.le_refl _) (by omega) ⟨hs.1, hs.2.1, hs.2.2.1⟩
      rcases prep_spec noFail hw (length := 0) (maxchar := m) (Int.le_refl _) hm with ⟨hok, _⟩ | he
      · rw [hok]; rfl
      · exact absurd (by rw [he]) hne
    rcases hk with rfl | rfl | rfl
    · exact key _ (by decide)
    · exact key _ (by decide)
    · exact key _ (by decide)
  · have hw := reach_inv hr
    have hne := step_noFail hw hv hs
    rcases step_ok noFail hw hv with ⟨hok, _⟩ | ⟨he, _⟩
    · rw [hok]; rfl
    · exact absurd he hne
  · have hw := reach_inv hr
    have hne := finish_noFail hw hp
    obtain ⟨_, hf⟩ := finish_spec noFail hw
    show okP (finish noFail w).2 = true
    rcases hf with hf | ⟨o, ho, _⟩
    · exact absurd hf hne
    · rw [ho]; rfl

def RealCoreSucceed : Prop := CoreSucceed Bodies.real.link
theorem realCoreSucceed_proven : RealCoreSucceed := coreSucceed_proven

end PyLean.UnicodeObj.WCore

import PyLean.CoreLibs.Sau.Proofs

/-! Functions that the laws of Sau refuse, each with one change: one call in a small world shows another answer than the law leaves. -/

namespace PyLean.CoreLibs.Sau.Wrong
open PyLean.CoreLibs.Flp (T cs)

deriving instance DecidableEq for St
/-- Objects are numbers: 0 is None, 1 to 9 are hooks, 20 and more exceptions (20 a RuntimeError, 21 a ValueError, 22 a KeyboardInterrupt, 25 a StopIteration), 50 to 59 tuples. The state notes what is called. -/
abbrev S0 := St Nat Nat (List (List Nat))
def note (s : S0) (l : List Nat) : S0 := { s with out := s.out ++ [l ++ [s.tracing.toNat]] }
/-- The hook 1 of C answers, 2 refuses with a ValueError, 3 adds 1, and 4 leaves a StopIteration. The hook 1 of Python answers, 2 raises a ValueError, 3 has a true `__cantrace__`, 4 has one that raises, 5 adds 1, 6 raises a RuntimeError, 7 a KeyboardInterrupt. -/
def W0 : World Nat Nat (List Nat) (List (List Nat)) where
  nothing := 0
  isTuple o := 50 ≤ o ∧ o < 60
  isRuntimeError o := o = 20
  isException o := o = 20 ∨ o = 21 ∨ o = 25
  isStopIteration o := o = 25
  noargs := []
  one o := [o]
  build f v s := match f, v with
    | [79], [o] => (some o, s)
    | _, _ => (none, { s with exc := some 21 })
  empty s := (some 50, s)
  pack o s := (some 51, note s [0, o])
  chook h e a s := let s := note s ([1, h, a] ++ e); if h = 2 then (-1, { s with exc := some 21 }) else (0, if h = 4 then { s with exc := some 25 } else if h = 3 then { s with chooks := s.chooks ++ [1] } else s)
  str e s := (some (100 + e.length), s)
  cantrace h s := if h = 3 then (1, some 1, s) else if h = 4 then (-1, none, { s with exc := some 21 }) else (0, none, s)
  isTrue o s := (o, s)
  call h n a s := let s := note s [2, h, n, a]
    if h = 2 then (none, { s with exc := some 21 }) else if h = 6 then (none, { s with exc := some 20 }) else if h = 7 then (none, { s with exc := some 22 }) else
    (some 0, if h = 5 then { s with hooks := s.hooks.map (· ++ [1]) } else s)
  typeError t o s := note { s with exc := some 23 } [3, t.length, o]
  stderr t s := note s [4, t.length]
  malloc s := (true, s)
  noMemory s := { s with exc := some 24 }
  newList s := (true, s)
  append _ s := (true, s)
theorem grows : Grows W0 := fun e event args s => by
  simp only [W0, note]
  by_cases h2 : e = 2
  · exact ⟨[], by simp [h2]⟩
  · by_cases h3 : e = 3
    · exact ⟨[1], by simp [h3]⟩
    · by_cases h4 : e = 4
      · exact ⟨[], by simp [h4]⟩
      · exact ⟨[], by simp [h2, h3, h4]⟩
theorem appends : Appends W0 := fun _ _ => rfl
def s0 (chooks : List Nat) (hooks : Option (List Nat)) (exc : Option Nat := none) : S0 := ⟨exc, true, true, false, 0, 0, chooks, hooks, []⟩

/-! Ordinary calls: an event for one hook of C and two of Python, and sys.audit() without a hook -/
theorem audit_use : tstate_ W0 9 true [97] none [] (s0 [1] (some [1, 3]) (some 20)) = some (0, { s0 [1] (some [1, 3]) (some 20) with out := [[1, 1, 50, 97, 0], [2, 1, 101, 50, 1], [2, 3, 101, 50, 0]] }) := by decide +kernel
theorem audit_use2 : sysAudit_ W0 9 [97] 52 (s0 [] none) = some (some 0, s0 [] none) := by decide +kernel
theorem audit_use3 : sysAudit_ W0 9 [97] 52 (s0 [] (some [2, 1])) = some (none, { s0 [] (some [2, 1]) (some 21) with out := [[2, 2, 101, 52, 1]] }) := by decide +kernel
theorem addPy_use : addPy_ W0 9 1 (s0 [] none) = some (some 0, s0 [] (some [1])) := by decide +kernel

section
variable {F : Fns} (q : Law F)
include q
theorem tstate_det ts e f v s : (F.tstate W0 9 ts e f v s).isSome → (tstate_ W0 9 ts e f v s).isSome → F.tstate W0 9 ts e f v s = tstate_ W0 9 ts e f v s := (q.tstate W0 grows ts e f v s).eq (law.tstate W0 grows ts e f v s)
theorem audit_det ts e f v s : (F.audit W0 9 ts e f v s).isSome → (audit_ W0 9 ts e f v s).isSome → F.audit W0 9 ts e f v s = audit_ W0 9 ts e f v s := (q.audit W0 grows ts e f v s).eq (law.audit W0 grows ts e f v s)
theorem publicAudit_det e f v s : (F.publicAudit W0 9 e f v s).isSome → (publicAudit_ W0 9 e f v s).isSome → F.publicAudit W0 9 e f v s = publicAudit_ W0 9 e f v s := (q.publicAudit W0 grows e f v s).eq (law.publicAudit W0 grows e f v s)
theorem addPy_det h s : (F.addPy W0 9 h s).isSome → (addPy_ W0 9 h s).isSome → F.addPy W0 9 h s = addPy_ W0 9 h s := (q.addPy W0 grows appends h s).eq (law.addPy W0 grows appends h s)
theorem sysAudit_det e a s : (F.sysAudit W0 9 e a s).isSome → (sysAudit_ W0 9 e a s).isSome → F.sysAudit W0 9 e a s = sysAudit_ W0 9 e a s := (q.sysAudit W0 grows e a s).eq (law.sysAudit W0 grows e a s)
theorem tuple_det e a s : W0.isTuple a = true → (F.auditTuple W0 9 e (some a) s).isSome → (auditTuple_ W0 9 e (some a) s).isSome → F.auditTuple W0 9 e (some a) s = auditTuple_ W0 9 e (some a) s := fun h => (((q.auditTuple W0 grows e s).2 a).1 h).eq (((law.auditTuple W0 grows e s).2 a).1 h)
theorem noTuple_det e a s : W0.isTuple a = false → F.auditTuple W0 9 e (some a) s = auditTuple_ W0 9 e (some a) s := fun h => (((q.auditTuple W0 grows e s).2 a).2 h 9).trans (((law.auditTuple W0 grows e s).2 a).2 h 9).symm
theorem none_det e s : (F.auditTuple W0 9 e none s).isSome → (auditTuple_ W0 9 e none s).isSome → F.auditTuple W0 9 e none s = auditTuple_ W0 9 e none s := (q.auditTuple W0 grows e s).1.eq (law.auditTuple W0 grows e s).1
theorem clear_det s : s.finalizing = true → (F.clear W0 9 true s).isSome → (clear_ W0 9 true s).isSome → F.clear W0 9 true s = clear_ W0 9 true s := fun h => ((q.clear W0 grows true s).2 rfl h _ rfl).eq ((law.clear W0 grows true s).2 rfl h _ rfl)
theorem clear_det2 s : s.finalizing = false → F.clear W0 9 true s = some s := fun h => (q.clear W0 grows true s).1 (.inr h) 9
theorem addC_det h s : s.initialized = true → s.thread = true → (F.addC W0 9 h s).isSome → (addC_ W0 9 h s).isSome → F.addC W0 9 h s = addC_ W0 9 h s := fun i t => ((q.addC W0 grows h s).2 i t).eq ((law.addC W0 grows h s).2 i t)
end

/-! ### should_audit(): only one sort of hooks counts, or an interpreter that is NULL has hooks -/
theorem should_wrong1 : ¬Law { fns with should := fun i => match i with | none => false | some s => s.hooks.isSome } := fun q => absurd ((q.should.2 (s0 [1] none)).2 (.inl (by decide))) (by decide +kernel)
theorem should_wrong2 : ¬Law { fns with should := fun i => match i with | none => false | some s => !s.chooks.isEmpty } := fun q => absurd ((q.should.2 (s0 [] (some [1]))).2 (.inr (by decide))) (by decide +kernel)
theorem should_wrong3 : ¬Law { fns with should := fun i => match i with | none => true | some s => should_ (some s) } := fun q => absurd (q.should (O := Nat) (H := Nat) (S := Nat)).1 (by decide +kernel)

/-! ### sys_audit_tstate(), _PySys_Audit(), PySys_Audit(): the exception of before is lost; a hook that fails does not end it; `__cantrace__` is not asked; no tuple is made; another event; without a thread state too; a StopIteration of a hook of C stays at the end of the list -/
abbrev Tst := ∀ {O H V S : Type}, World O H V S → Nat → Bool → List Nat → Option (List Nat) → V → St O H S → Option (Int × St O H S)
def lost : Tst := fun W n ts e f v s => tstate_ W n ts e f v { s with exc := none }
def deaf : Tst := fun W => tstate_ { W with chook := fun h e a s => (0, (W.chook h e a s).2) }
def noTrace : Tst := fun W => tstate_ { W with cantrace := fun _ s => (0, none, s) }
def bare : Tst := fun W => tstate_ { W with isTuple := fun _ => true }
def nameless : Tst := fun W n ts _ => tstate_ W n ts []
def argless : Tst := fun W n ts e _ => tstate_ W n ts e none
theorem tstate_wrong1 : ¬Law { fns with tstate := lost } := fun q => absurd (tstate_det q true [97] none [] (s0 [1] none (some 20)) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem tstate_wrong2 : ¬Law { fns with tstate := deaf } := fun q => absurd (tstate_det q true [97] none [] (s0 [2, 1] none) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem tstate_wrong3 : ¬Law { fns with tstate := noTrace } := fun q => absurd (tstate_det q true [97] none [] (s0 [] (some [3])) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem tstate_wrong4 : ¬Law { fns with tstate := bare } := fun q => absurd (tstate_det q true [97] (some [79]) [5] (s0 [1] none) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem tstate_wrong5 : ¬Law { fns with tstate := nameless } := fun q => absurd (tstate_det q true [97] none [] (s0 [1] none) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem tstate_wrong6 : ¬Law { fns with tstate := fun W n _ => tstate_ W n true } := fun q => absurd (tstate_det q false [97] none [] (s0 [1] none) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem tstate_wrong7 : ¬Law { fns with tstate := fun W => tstate_ { W with isStopIteration := fun _ => false } } := fun q => absurd (tstate_det q true [97] none [] (s0 [4] (some [])) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem audit_wrong1 : ¬Law { fns with audit := lost } := fun q => absurd (audit_det q true [97] none [] (s0 [1] none (some 20)) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem audit_wrong2 : ¬Law { fns with audit := argless } := fun q => absurd (audit_det q true [97] (some [79]) [52] (s0 [1] none) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem audit_wrong3 : ¬Law { fns with audit := fun W n _ => tstate_ W n true } := fun q => absurd (audit_det q false [97] none [] (s0 [1] none) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem publicAudit_wrong1 : ¬Law { fns with publicAudit := fun W n e f v s => tstate_ W n true e f v s } := fun q => absurd (publicAudit_det q [97] none [] { s0 [1] none with thread := false } (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem publicAudit_wrong2 : ¬Law { fns with publicAudit := fun W n e _ v s => tstate_ W n s.thread e none v s } := fun q => absurd (publicAudit_det q [97] (some [79]) [52] (s0 [1] none) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem publicAudit_wrong3 : ¬Law { fns with publicAudit := fun W n e f v s => lost W n s.thread e f v s } := fun q => absurd (publicAudit_det q [97] none [] (s0 [] (some [1]) (some 21)) (by decide +kernel) (by decide +kernel)) (by decide +kernel)

/-! ### PySys_AuditTuple(): another text; an object that is no tuple goes to the hooks; NULL is refused; the tuple is lost -/
theorem auditTuple_wrong1 : ¬Law { fns with auditTuple := fun W => auditTuple_ { W with typeError := fun _ => W.typeError (cs "args must be a tuple, got ") } } := fun q => absurd (noTuple_det q [97] 5 (s0 [1] none) (by decide)) (by decide +kernel)
theorem auditTuple_wrong2 : ¬Law { fns with auditTuple := fun W n e a s => match a with | none => auditTuple_ W n e none s | some a => publicAudit_ W n e (some fmtO) (W.one a) s } := fun q => absurd (noTuple_det q [97] 5 (s0 [1] none) (by decide)) (by decide +kernel)
theorem auditTuple_wrong3 : ¬Law { fns with auditTuple := fun W n e a s => auditTuple_ W n e (some (a.getD W.nothing)) s } := fun q => absurd (none_det q [97] (s0 [1] none) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem auditTuple_wrong4 : ¬Law { fns with auditTuple := fun W n e a s => match a with | none => auditTuple_ W n e none s | some a => if W.isTuple a = true then auditTuple_ W n e none s else auditTuple_ W n e (some a) s } := fun q => absurd (tuple_det q [97] 52 (s0 [1] none) (by decide) (by decide +kernel) (by decide +kernel)) (by decide +kernel)

/-! ### _PySys_ClearAuditHooks(): the exception of a hook stays; a hook can keep the hooks; the hooks of Python go too; no line with -v; before the end of the interpreter too -/
def fin (c : List Nat) (h : Option (List Nat)) (v : Int := 0) : S0 := { s0 c h with finalizing := true, verbose := v }
theorem clear_wrong1 : ¬Law { fns with clear := fun W n ts s => (clear_ W n ts s).map fun t => if s.finalizing = true then (match tstate_ W n ts (bytes "cpython._PySys_ClearAuditHooks") none W.noargs s with | some r => { t with exc := r.2.exc } | none => t) else t } := fun q => absurd (clear_det q (fin [2] none) rfl (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem clear_wrong2 : ¬Law { fns with clear := fun W n ts s => (clear_ W n ts s).map fun t => { t with hooks := none } } := fun q => absurd (clear_det q (fin [1] (some [1])) rfl (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem clear_wrong3 : ¬Law { fns with clear := fun W => clear_ { W with stderr := fun _ s => s } } := fun q => absurd (clear_det q (fin [1] none 1) rfl (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem clear_wrong4 : ¬Law { fns with clear := fun W n ts s => clear_ W n ts { s with finalizing := true } } := fun q => absurd (clear_det2 q (s0 [1] none) rfl) (by decide +kernel)
theorem clear_wrong5 : ¬Law { fns with clear := fun W n ts s => (clear_ W n ts s).map fun t => { t with chooks := s.chooks } } := fun q => absurd (clear_det q (fin [1] none) rfl (by decide +kernel) (by decide +kernel)) (by decide +kernel)

/-! ### add_audit_hook_entry_unlocked(): the item comes first, behind the first one, or is lost when there is one -/
theorem insert_wrong1 : ¬Law { fns with insert := fun l e => e :: l } := fun q => absurd (q.insert [1] 2) (by decide)
theorem insert_wrong2 : ¬Law { fns with insert := fun l e => match l with | [] => [e] | a :: l => a :: e :: l } := fun q => absurd (q.insert [1, 2] 3) (by decide)
theorem insert_wrong3 : ¬Law { fns with insert := fun l e => if l.isEmpty then [e] else l } := fun q => absurd (q.insert [1] 2) (by decide)

/-! ### PySys_AddAuditHook(): each Exception is dropped, as sys.addaudithook() does it; the RuntimeError comes out; no event; the hook is added in spite of a refusal -/
theorem addC_wrong1 : ¬Law { fns with addC := fun W => addC_ { W with isRuntimeError := W.isException } } := fun q => absurd (addC_det q 1 (s0 [] (some [2])) rfl rfl (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem addC_wrong2 : ¬Law { fns with addC := fun W => addC_ { W with isRuntimeError := fun _ => false } } := fun q => absurd (addC_det q 1 (s0 [] (some [6])) rfl rfl (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem addC_wrong3 : ¬Law { fns with addC := fun W n h s => (addC_ W n h { s with initialized := false }).map fun r => (r.1, { r.2 with initialized := s.initialized }) } := fun q => absurd (addC_det q 1 (s0 [] (some [1])) rfl rfl (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem addC_wrong4 : ¬Law { fns with addC := fun W n h s => (addC_ W n h s).map fun r => (r.1, { r.2 with chooks := s.chooks ++ [h] }) } := fun q => absurd (addC_det q 1 (s0 [] (some [6])) rfl rfl (by decide +kernel) (by decide +kernel)) (by decide +kernel)

/-! ### sys.addaudithook(): only a RuntimeError is dropped, as in C; the ValueError comes out; no event; the new hook comes first -/
theorem addPy_wrong1 : ¬Law { fns with addPy := fun W => addPy_ { W with isException := W.isRuntimeError } } := fun q => absurd (addPy_det q 1 (s0 [] (some [2])) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem addPy_wrong2 : ¬Law { fns with addPy := fun W => addPy_ { W with isException := fun _ => true } } := fun q => absurd (addPy_det q 1 (s0 [] (some [7])) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem addPy_wrong3 : ¬Law { fns with addPy := fun W _ h s => some (some W.nothing, { s with hooks := some (s.hooks.getD [] ++ [h]) }) } := fun q => absurd (addPy_det q 1 (s0 [] (some [1])) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem addPy_wrong4 : ¬Law { fns with addPy := fun W n h s => (addPy_ W n h s).map fun r => (r.1, { r.2 with hooks := r.2.hooks.map List.reverse }) } := fun q => absurd (addPy_det q 3 (s0 [] (some [1])) (by decide +kernel) (by decide +kernel)) (by decide +kernel)

/-! ### sys.audit(): an exception of a hook is dropped; the number is the answer; the arguments are lost; they are in one more tuple -/
theorem sysAudit_wrong1 : ¬Law { fns with sysAudit := fun W n e a s => (sysAudit_ W n e a s).map fun r => (some W.nothing, { r.2 with exc := s.exc }) } := fun q => absurd (sysAudit_det q [97] 52 (s0 [] (some [2])) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem sysAudit_wrong2 : ¬Law { fns with sysAudit := fun W n e _ s => (audit_ W n true e none W.noargs s).map fun r => (if r.1 < 0 then none else some W.nothing, r.2) } := fun q => absurd (sysAudit_det q [97] 52 (s0 [] (some [1])) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem sysAudit_wrong3 : ¬Law { fns with sysAudit := fun W => sysAudit_ { W with isTuple := fun _ => false } } := fun q => absurd (sysAudit_det q [97] 52 (s0 [] (some [1])) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem sysAudit_wrong4 : ¬Law { fns with sysAudit := fun W n e a s => (sysAudit_ W n e a s).map fun r => (if r.1.isSome then some a else none, r.2) } := fun q => absurd (sysAudit_det q [97] 52 (s0 [] none) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
end PyLean.CoreLibs.Sau.Wrong

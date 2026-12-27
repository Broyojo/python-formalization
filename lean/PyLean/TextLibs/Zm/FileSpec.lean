import PyLean.TextLibs.Zm.Tool
import PyLean.TextLibs.Zf.ExtSpec

/-!
What the steps of `self.fp`, `_fpclose` and the lock do. `Sub m c u R k`: the next step outside is `m`; an exception of it is the outcome, with the object `c` as it is, else `k` holds of its value. `Then r R k` is the same for a step that may also change the object.
-/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Zm

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb PyLean.TextLibs.Zf
open PyLean.TextLibs.Wv (B low self_ set_ lift within Sub Within)

section
variable {U O P Mt α β : Type} (W : ZW U O P Mt)
abbrev ZR (U α : Type) := Res (Zip × U) α
/-- `self.fp.write(d)`: a `_Tellable` adds to its place what the file under it answers. -/
def FpWrite (d : B) (s : Zip × U) (R : ZR U β) (k : Zip × U → Prop) : Prop := match s.1.fp with
  | none => Err R (noAttr "write") s
  | some (.raw n) => Sub (W.write n d) s.1 s.2 R fun _ u => k (s.1, u)
  | some (.tl t) => Sub (W.write t.fp d) s.1 s.2 R fun n u => k ({ s.1 with fp := some (.tl ⟨t.fp, t.offset + n⟩) }, u)
def FpTell (s : Zip × U) (R : ZR U β) (k : Int → Zip × U → Prop) : Prop := match s.1.fp with
  | none => Err R (noAttr "tell") s
  | some (.raw n) => Sub (W.tell n) s.1 s.2 R fun p u => k p (s.1, u)
  | some (.tl t) => k t.offset s
def FpSeek (p : Int) (w : Option Int) (s : Zip × U) (R : ZR U β) (k : Zip × U → Prop) : Prop := match s.1.fp with
  | none => Err R (noAttr "seek") s
  | some (.raw n) => Sub (W.seek n p w) s.1 s.2 R fun _ u => k (s.1, u)
  | some (.tl _) => Err R (noTl "seek") s
def FpFlush (s : Zip × U) (R : ZR U β) (k : Zip × U → Prop) : Prop := match s.1.fp with
  | none => Err R (noAttr "flush") s
  | some f => Sub (W.flush f.id) s.1 s.2 R fun _ u => k (s.1, u)
def FpTrunc (s : Zip × U) (R : ZR U β) (k : Zip × U → Prop) : Prop := match s.1.fp with
  | none => Err R (noAttr "truncate") s
  | some (.raw n) => Sub (W.truncate n) s.1 s.2 R fun _ u => k (s.1, u)
  | some (.tl _) => Err R (noTl "truncate") s

theorem onSelf_iff (n : String) (raw : Nat → M U α) (tl : M (Tl × U) α) (s : Zip × U) (R : ZR U β) (k : α → Zip × U → Prop) : Then (onSelf n raw tl s) R k ↔ match s.1.fp with
    | none => Err R (noAttr n) s
    | some (.raw m) => Sub (raw m) s.1 s.2 R fun a u => k a (s.1, u)
    | some (.tl t) => Then ((tl (t, s.2)).1, { s.1 with fp := some (.tl (tl (t, s.2)).2.1) }, (tl (t, s.2)).2.2) R k := by
  unfold onSelf
  ways []
  rcases s.1.fp with _ | _ | _ <;> dsimp only <;> ways []
theorem tl_same (s : Zip × U) (t : Tl) (h : s.1.fp = some (.tl t)) : ({ s.1 with fp := some (.tl t) }, s.2) = s := by
  obtain ⟨z, u⟩ := s; cases z; simp only at h; subst h; rfl
theorem sub_then (m : M U α) (c : Zip) (u : U) (R : ZR U β) (k : α → U → Prop) : Sub m c u R k ↔ Then ((m u).1, c, (m u).2) R fun a s => k a s.2 := by
  unfold Wv.Sub; rcases h : m u with ⟨e | a, v⟩ <;> simp [then_ok, then_error]
theorem fpWrite_iff (d : B) (s : Zip × U) (R : ZR U β) (k : Unit → Zip × U → Prop) : Then (fpWrite W d s) R k ↔ FpWrite W d s R (k ()) := by
  unfold fpWrite FpWrite
  rw [onSelf_iff]
  rcases h : s.1.fp with _ | n | t <;> dsimp only
  · exact Iff.rfl
  · ways []
  · unfold Wv.Sub; simp only [bind_run, tlWrite, self_, low]
    rcases hw : W.write t.fp d s.2 with ⟨e | a, v⟩
    · simp only [then_error]; simp [tl_same s t h, ← h]
    · simp only [set_, pure_run, then_ok]; simp
theorem fpTell_iff (s : Zip × U) (R : ZR U β) (k : Int → Zip × U → Prop) : Then (fpTell W s) R k ↔ FpTell W s R k := by
  unfold fpTell FpTell
  rw [onSelf_iff]
  rcases h : s.1.fp with _ | n | t <;> dsimp only
  · exact Iff.rfl
  · exact Iff.rfl
  show Then ((.ok t.offset, { s.1 with fp := some (.tl t) }, s.2) : ZR U Int) R k ↔ _
  rw [then_ok, tl_same s t h]
theorem fpSeek_iff (p : Int) (w : Option Int) (s : Zip × U) (R : ZR U β) (k : Unit → Zip × U → Prop) : Then (fpSeek W p w s) R k ↔ FpSeek W p w s R (k ()) := by
  unfold fpSeek FpSeek
  rw [onSelf_iff]
  rcases h : s.1.fp with _ | n | t <;> dsimp only
  · exact Iff.rfl
  · exact Iff.rfl
  show Then ((.error (noTl "seek"), { s.1 with fp := some (.tl t) }, s.2) : ZR U Unit) R k ↔ _
  rw [then_error, tl_same s t h]; rfl
theorem fpTrunc_iff (s : Zip × U) (R : ZR U β) (k : Unit → Zip × U → Prop) : Then (fpTruncate W s) R k ↔ FpTrunc W s R (k ()) := by
  unfold fpTruncate FpTrunc
  rw [onSelf_iff]
  rcases h : s.1.fp with _ | n | t <;> dsimp only
  · exact Iff.rfl
  · exact Iff.rfl
  show Then ((.error (noTl "truncate"), { s.1 with fp := some (.tl t) }, s.2) : ZR U Unit) R k ↔ _
  rw [then_error, tl_same s t h]; rfl
theorem fpFlush_iff (s : Zip × U) (R : ZR U β) (k : Unit → Zip × U → Prop) : Then (fpFlush W s) R k ↔ FpFlush W s R (k ()) := by
  unfold fpFlush FpFlush
  rw [onSelf_iff]
  rcases h : s.1.fp with _ | n | t <;> dsimp only [FpO.id]
  · exact Iff.rfl
  · exact Iff.rfl
  unfold Wv.Sub; simp only [bind_run, tlFlush, self_, low]
  rcases hw : W.flush t.fp s.2 with ⟨e | a, v⟩
  · simp only [then_error]; simp [tl_same s t h, ← h]
  · simp only [then_ok]; simp [← h]
theorem fpWrite_congr {d : B} {s : Zip × U} {R : ZR U β} {k k' : Zip × U → Prop} (h : ∀ s, k s ↔ k' s) : FpWrite W d s R k ↔ FpWrite W d s R k' := by
  rw [show k = k' from funext fun s => propext (h s)]
theorem fpTell_congr {s : Zip × U} {R : ZR U β} {k k' : Int → Zip × U → Prop} (h : ∀ p s, k p s ↔ k' p s) : FpTell W s R k ↔ FpTell W s R k' := by
  rw [show k = k' from funext fun p => funext fun s => propext (h p s)]
theorem fpSeek_congr {p : Int} {w : Option Int} {s : Zip × U} {R : ZR U β} {k k' : Zip × U → Prop} (h : ∀ s, k s ↔ k' s) : FpSeek W p w s R k ↔ FpSeek W p w s R k' := by
  rw [show k = k' from funext fun s => propext (h s)]
theorem fpFlush_congr {s : Zip × U} {R : ZR U β} {k k' : Zip × U → Prop} (h : ∀ s, k s ↔ k' s) : FpFlush W s R k ↔ FpFlush W s R k' := by
  rw [show k = k' from funext fun s => propext (h s)]
theorem fpTrunc_congr {s : Zip × U} {R : ZR U β} {k k' : Zip × U → Prop} (h : ∀ s, k s ↔ k' s) : FpTrunc W s R k ↔ FpTrunc W s R k' := by
  rw [show k = k' from funext fun s => propext (h s)]

/-- `_fpclose(fp)`: an AssertionError if nobody uses the file any more. One user less; the last one closes the file, if the archive has opened it itself. -/
def FpCloseSteps : FpO → Zip × U → ZR U Unit → Prop := fun fp s R =>
  if s.1.refCnt ≤ 0 then Err R (.assertionError "") s else let z := { s.1 with refCnt := s.1.refCnt - 1 }
    if s.1.refCnt = 1 ∧ s.1.passed = false then Sub (W.close fp.id) z s.2 R fun _ u => Ret R () (z, u) else Ret R () (z, s.2)
theorem fpClose_only : Only (FpCloseSteps W) (fpclose W) := by
  intro fp s R
  rw [then_run]
  simp only [fpclose, FpCloseSteps]
  have e : (s.1.refCnt - 1 = 0) = (s.1.refCnt = 1) := by simp only [eq_iff_iff]; omega
  ways [e]
  refine ite_iff Iff.rfl ?_
  by_cases h : s.1.refCnt = 1 ∧ s.1.passed = false
  · rw [if_pos h, if_pos h]; cases fp <;> dsimp only [FpO.id] <;> ways []
  · rw [if_neg h, if_neg h]

/-! ### Loops, `try` and the lock -/

/-- `with self._lock:`: whatever the outcome of the block is, the lock is given back after it, and an exception of that takes its place. -/
def Locked (body : Zip × U → ZR U α → Prop) : Zip × U → ZR U α → Prop := fun s R =>
  Sub W.enter s.1 s.2 R fun _ u => ∃ R1, body (s.1, u) R1 ∧ Sub W.exit R1.2.1 R1.2.2 R fun _ u => R = (R1.1, R1.2.1, u)
theorem locked_iff (m : Z U α) (body : Zip × U → ZR U α → Prop) (h : ∀ s R, body s R ↔ R = m s) (s : Zip × U) (R : ZR U α) : Locked W body s R ↔ R = withLock W m s := by
  rw [then_run]
  simp only [withLock, Locked]
  ways []
  refine Wv.sub_congr fun _ u => ?_
  rw [then_finally, Wv.low_iff']
  constructor
  · rintro ⟨R1, h1, h2⟩; rw [h] at h1; subst h1
    exact (Wv.sub_congr fun _ u => (then_last _ _).symm).1 h2
  · exact fun h2 => ⟨_, (h _ _).2 rfl, (Wv.sub_congr fun _ u => (then_last _ _).symm).2 h2⟩
/-- `if self.debug > n: print(...)` -/
def Print (c : Prop) [Decidable c] (t : T) (l : List Int) (s : Zip × U) (R : ZR U β) (k : Zip × U → Prop) : Prop := if c then Sub (W.print t l) s.1 s.2 R fun _ u => k (s.1, u) else k s
/-- The next value is `x`, or its exception is the outcome. -/
def Val {S : Type} (x : Py α) (s : S) (R : Res S β) (k : α → Prop) : Prop := (∀ e, x = .error e → R = (.error e, s)) ∧ ∀ a, x = .ok a → k a
end
end PyLean.TextLibs.Zm

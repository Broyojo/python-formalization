import PyLean.TextLibs.Zm.PutSpec

/-! What `open` with every mode, `writestr`, `mkdir` and `write` do (Lib/zipfile/__init__.py:1718-1827, 2000-2108), step by step. -/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Zm

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb PyLean.TextLibs.Zf
open PyLean.TextLibs.Wv (B low self_ set_ lift within Within num unle)
open PyLean.UnicodeObj (unicodeRepr)

section
variable {U O P Mt α β : Type} (W : ZW U O P Mt)

/-- A new entry, at the end of all objects -/
def Added (i : Info) (s : Zip × U) (u : U) : Zip × U := ({ s.1 with objs := s.1.objs ++ [i] }, u)
/-- The mode is checked, then that no password is given for writing, and then the archive must be open. For reading, `pwd` goes on and `force_zip64` is not looked at. For writing, a name becomes a new entry with the method and the level of the archive, and an entry is taken as it is. -/
def AnySteps : Nm × T × Pwd × Bool → Zip × U → ZR U (Handle O) → Prop := fun a s R =>
  if a.2.1 = cs "r" then Then (openR W a.1 a.2.2.1 s) R fun f s => Ret R (.rd f) s
  else if a.2.1 ≠ cs "w" then Err R (.valueError "open() requires mode \"r\" or \"w\"") s
  else if a.2.2.1.truth = true then Err R (.valueError "pwd is only supported for reading files") s
  else if s.1.fp = none then Err R (.valueError "Attempt to use ZIP archive that was already closed") s
  else let go := fun r (s : Zip × U) => Then (openWrite W r a.2.2.2 s) R fun w s => Ret R (.wr w) s
    match a.1 with
    | .info r => go r s
    | .name t => Wv.Sub (newInfo W.os t) s.1 s.2 R fun i u => go s.1.objs.length (Added { i with ctype := s.1.compression, level := s.1.level } s u)
theorem any_only : Only (AnySteps W) fun a => zOpen W a.1 a.2.1 a.2.2.1 a.2.2.2 := by
  intro a s R
  obtain ⟨n, m, p, f⟩ := a
  rw [then_run]
  simp only [zOpen, AnySteps, closedArchive, newObj, Added]
  ways []
  by_cases h1 : m = cs "r"
  · subst h1
    have h2 : ¬cs "r" = cs "w" := by decide
    simp [h2]
  · by_cases h2 : m = cs "w"
    · subst h2
      simp only [h1, if_false, ne_eq, not_true_eq_false, and_false, and_true]
      refine ite_iff Iff.rfl (ite_iff Iff.rfl ?_)
      rcases n with t | r <;> dsimp only <;> ways [] <;> exact Iff.rfl
    · simp [h1, h2]
/-- `with self.open(entry, 'w') as dest: body`: the writer is closed after the body, whatever its outcome is, and an exception of that takes its place. -/
def UsingW (w : Wr O) (body : M (Wr O × (Zip × U)) α) (s : Zip × U) : ZR U α :=
  let r := body (w, s)
  let c := onArch (wrClose (wrOf W)) r.2
  (match c.1 with | .ok _ => r.1 | .error e => .error e, c.2.2)
theorem withWriter_iff (r : Nat) (body : M (Wr O × (Zip × U)) α) (s : Zip × U) (R : ZR U α) : (Then (openWrite W r false s) R fun w s => R = UsingW W w body s) ↔ R = withWriter W r body s := by
  rw [then_run]
  unfold withWriter
  rw [then_bind]
  refine then_congr fun w s => ?_
  rw [then_bind]
  have e : ∀ x : ZR U (α × Wr O), (Then x R fun a s => Then ((match a with | (a, _) => (pure a : Z U α)) s) R fun a s => R = (.ok a, s)) ↔ R = ((x.1.map (·.1)), x.2) := by
    rintro ⟨e | a, s⟩
    · rw [then_error]; rfl
    · rw [then_ok]; exact then_pure _ _ _ _
  refine Iff.trans ?_ (e _).symm
  unfold UsingW within finallyX
  rcases body (w, s) with ⟨r, w1, s1⟩
  dsimp only
  rcases onArch (wrClose (wrOf W)) (w1, s1) with ⟨e' | _, w2, s2⟩ <;> dsimp only
  · rfl
  · cases r <;> rfl
/-- The two refusals of the methods that write -/
def Writable (dot : String) (s : Zip × U) (R : ZR U β) (k : Prop) : Prop :=
  if s.1.fp = none then Err R (.valueError "Attempt to write to ZIP archive that was already closed") s
  else if s.1.writing = true then Err R (.valueError ("Can't write to ZIP archive while an open writing handle exists" ++ dot)) s else k
theorem canWrite_iff (dot : String) (s : Zip × U) (R : ZR U β) (k : Unit → Zip × U → Prop) : Then (canWrite dot s) R k ↔ Writable dot s R (k () s) := by
  unfold canWrite Writable; ways []; exact Iff.rfl
/-- A str is encoded, which can fail before anything else; a name becomes a new entry with the date, the method and the level that `_for_archive` gives it; only then it is looked at whether the archive can be written. A method and a level that are given take the place of those of the entry, which stay so; `file_size` is
the number of bytes. With the lock the member is opened, written in one call, and closed. -/
def WritestrSteps : (T ⊕ Nat) × (T ⊕ B) × Option Int × Option Int → Zip × U → ZR U Unit → Prop := fun a s R =>
  Val (match a.2.1 with | .inl t => encUtf8 t | .inr b => .ok b) s R fun d =>
  let go := fun r (s : Zip × U) => Writable "." s R (
    let s := ({ s.1 with objs := s.1.objs.modify r fun i => { i with ctype := a.2.2.1.getD i.ctype, level := a.2.2.2.or i.level, fsize := d.length } }, s.2)
    Locked W (fun s R => Then (openWrite W r false s) R fun w s => R = UsingW W w (do let _ ← onArch (wrWrite (wrOf W) (.ok d))) s) s R)
  match a.1 with
  | .inr r => go r s
  | .inl n => Wv.Sub (newInfo W.os n) s.1 s.2 R fun i u => Wv.Sub (within i (forArchive W.date s.1.compression s.1.level)) s.1 u R fun x u => go s.1.objs.length (Added x.2 s u)
theorem writestr_only : Only (WritestrSteps W) fun a => writestr W a.1 a.2.1 a.2.2.1 a.2.2.2 := by
  intro a s R
  obtain ⟨t, d, c, l⟩ := a
  rw [then_run]
  have key : ∀ (d : B) r (s : Zip × U), Writable "." s R (Locked W (fun s R => Then (openWrite W r false s) R fun w s => R = UsingW W w (do let _ ← onArch (wrWrite (wrOf W) (.ok d))) s)
        ({ s.1 with objs := s.1.objs.modify r fun i => { i with ctype := c.getD i.ctype, level := l.or i.level, fsize := d.length } }, s.2) R) ↔
      Then (writestrAt W r d c l s) R fun a s => R = (.ok a, s) := by
    intro d r s
    unfold writestrAt
    rw [then_bind, canWrite_iff]
    unfold Writable
    refine ite_iff Iff.rfl (ite_iff Iff.rfl ?_)
    rw [locked_iff W _ _ (fun s R => withWriter_iff W r _ s R)]
    cases c <;> cases l <;> dsimp only <;> simp only [then_bind, setObj, then_pure, Wv.set_iff, getD_same] <;> exact then_run
  simp only [writestr, WritestrSteps, Val]
  rcases d with d | d <;> dsimp only <;> rw [then_bind]
  · rw [Wv.lift_iff]
    refine and_congr Iff.rfl (forall_congr' fun d => forall_congr' fun _ => ?_)
    rcases t with n | r <;> dsimp only <;> rw [then_bind]
    · simp only [freshInfo, newObj, Added]; ways []
      exact Wv.sub_congr fun i u => Wv.sub_congr fun x u => key _ _ _
    · rw [then_pure]; exact key _ _ _
  · rw [then_pure]
    simp only [reduceCtorEq, false_implies, implies_true, true_and, Except.ok.injEq, forall_eq']
    rcases t with n | r <;> dsimp only <;> rw [then_bind]
    · simp only [freshInfo, newObj, Added]; ways []
      exact Wv.sub_congr fun i u => Wv.sub_congr fun x u => key _ _ _
    · rw [then_pure]; exact key _ _ _
end
end PyLean.TextLibs.Zm

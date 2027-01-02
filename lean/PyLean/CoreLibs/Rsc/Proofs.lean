import PyLean.CoreLibs.Rsc.Laws

/-! The functions of Rsc do what the laws say, and a function that obeys the laws gives the same answers. -/

namespace PyLean.CoreLibs.Rsc
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

section
variable {O S : Type}
theorem then_eq {A B : Type} {c : Option A × St O S} {r : B} {f : St O S → B} {g : A → St O S → B} : Then c (fun s => r = f s) (fun a s => r = g a s) ↔ r = ask c f g := by
  rcases c with ⟨_ | a, s⟩ <;> simp [Then, ask]
theorem after_eq {B : Type} {c : Int × St O S} {r : B} {f : St O S → B} {g : Int → St O S → B} : After c (fun s => r = f s) (fun n s => r = g n s) ↔ r = below c f g := by
  unfold After below; by_cases h : c.1 < 0
  · simp [h, show ¬0 ≤ c.1 by omega]
  · simp [h, show 0 ≤ c.1 by omega]
theorem look_eq {B : Type} {c : Got O × St O S} {r : B} {f m : St O S → B} {g : O → St O S → B} : Look c (fun s => r = f s) (fun s => r = m s) (fun a s => r = g a s) ↔ r = found c f m g := by
  rcases c with ⟨_ | _ | a, s⟩ <;> simp [Look, found]
theorem way_eq {B : Type} {p : Prop} [Decidable p] {r a b : B} : Way p (r = a) (r = b) ↔ r = if p then a else b := by by_cases h : p <;> simp [Way, h]
theorem way_t {p a b : Prop} (h : p) : Way p a b ↔ a := by simp [Way, h]
theorem way_f {p a b : Prop} (h : ¬p) : Way p a b ↔ b := by simp [Way, h]
theorem opt_n {A : Type} {P : Prop} {Q : A → Prop} : (((none : Option A) = none → P) ∧ ∀ a, (none : Option A) = some a → Q a) ↔ P := by simp
theorem opt_s {A : Type} {x : A} {P : Prop} {Q : A → Prop} : ((some x = none → P) ∧ ∀ a, some x = some a → Q a) ↔ Q x := by simp
theorem opt_n' {A : Type} {P : Prop} {Q : A → Prop} : ((True → P) ∧ ∀ a, (none : Option A) = some a → Q a) ↔ P := by simp
theorem opt_s' {A : Type} {x : A} {P : Prop} {Q : A → Prop} : ((False → P) ∧ ∀ a, some x = some a → Q a) ↔ Q x := by simp
variable {W : World O S}
theorem printed_eq {A : Type} {a : A} {r : End A × St O S} {s : St O S} : Printed W a r s ↔ r = printed W a s := by
  unfold Printed printed; rcases W.print s with ⟨_ | _, s⟩ <;> simp
theorem printed_fn {A : Type} {a : A} {r : End A × St O S} : Printed W a r = fun s => r = printed W a s := funext fun _ => propext printed_eq
theorem named_eq {B : Type} {g : Option O} {s : St O S} {r : B} {f : St O S → B} {n : Option O → St O S → B} : Named W g s (fun s => r = f s) (fun m s => r = n m s) ↔ r = named W g f n s := by
  unfold Named named; rcases g with _ | g
  · simp
  · simp only [opt_s]; exact look_eq
theorem start_iff {start : Int} {s : St O S} {r} : StartSays start s r ↔ r = checkStart_ start s := way_eq
theorem eval_iff {co : O} {g l : Option O} {s : St O S} {r} : EvalSays W co g l s r ↔ r = evalCode_ W co g l s := by
  unfold EvalSays evalCode_; rcases g with _ | g
  · simp
  · simp only [opt_s, way_eq, after_eq]; exact Iff.rfl
theorem name_iff {n : O} {c : Int} {s : St O S} {r} : NameSays W n c s r ↔ r = interactiveName_ W n c s := by
  unfold NameSays interactiveName_; simp only [then_eq, way_eq]; rfl
theorem mod_iff {m n : O} {g l : Option O} {fl : Bool} {a : O} {x : Option O} {gen : Int} {s : St O S} {r} : ModSays fns W m n g l fl a x gen s r ↔ r = runMod_ W m n g l fl a x gen s := by
  unfold ModSays runMod_; rcases x with _ | x
  · rw [way_t (.inl rfl)]
    simp only [opt_n, opt_n', after_eq, then_eq, named_eq]; exact Iff.rfl
  · simp only [opt_s, opt_s', after_eq, then_eq, way_eq, named_eq, reduceCtorEq, false_or]; exact Iff.rfl
theorem string_iff {t : O} {n : Option O} {st : Int} {g l : Option O} {fl : Bool} {gen : Int} {s : St O S} {r} : StringSays fns W t n st g l fl gen s r ↔ r = runString_ W t n st g l fl gen s := by
  unfold StringSays runString_; rcases n with _ | n
  · simp only [opt_n, opt_n', then_eq, named_eq, after_eq]; exact Iff.rfl
  · simp only [opt_s, opt_s', then_eq, named_eq, after_eq]; exact Iff.rfl
theorem file_iff {p n : O} {st : Int} {g l : Option O} {c : Int} {fl : Bool} {s : St O S} {r} : FileSays fns W p n st g l c fl s r ↔ r = runFile_ W p n st g l c fl s := by
  unfold FileSays runFile_; simp only [then_eq, after_eq]; rfl
theorem flush_iff {k : Str} {s r : St O S} : FlushSays W k s r ↔ r = flushStream_ W k s := by
  unfold FlushSays flushStream_; rcases W.look (.sys k) s with ⟨_ | _ | f, s⟩
  · simp [Look, found]
  · simp [Look, found]
  · simp only [Look, found, reduceCtorEq, false_imp_iff, true_and, Got.found.injEq, forall_eq']; exact after_eq
theorem pyc_iff {p : O} {g l : Option O} {fl : Bool} {s : St O S} {r} : PycSays fns W p g l fl s r ↔ r = runPyc_ W p g l fl s := by
  unfold PycSays runPyc_; dsimp only
  by_cases h : (W.num (.readLong p) s).1 = W.magic
  · rw [way_t h, ite_eq_right (fun a => a h)]
    generalize (W.num (.readLong p) (W.num (.readLong p) (W.num (.readLong p) (W.num (.readLong p) s).2).2).2).2 = s
    by_cases h1 : s.exc = none
    · rw [way_t h1, ite_eq_right (fun a => a h1)]
      rcases W.ptr (.readLast p) s with ⟨_ | co, s⟩
      · simp [Then, ask]
      · simp only [Then, reduceCtorEq, false_imp_iff, true_and, Option.some.injEq, forall_eq', ask, fns]
        by_cases h2 : W.isCode co = true
        · rw [way_t h2, ite_eq_left h2]
          by_cases h3 : (evalCode_ W co g l (does W (.fclose p) s)).1 ≠ none ∧ fl = true
          · rw [way_t h3, ite_eq_left h3]
          · rw [way_f h3, ite_eq_right h3]
        · rw [way_f h2, ite_eq_right h2]
    · rw [way_f h1, ite_eq_left h1]
  · rw [way_f h, ite_eq_left h]
    by_cases h1 : (W.num (.readLong p) s).2.exc = none
    · rw [way_t h1, ite_eq_left h1]
    · rw [way_f h1, ite_eq_right h1]
theorem compile_iff {t n : O} {st : Int} {fl : Bool} {o : Int} {m : Option O} {s : St O S} {r} : CompileSays fns W t n st fl o m s r ↔ r = compile_ W t n st fl o m s := by
  unfold CompileSays compile_; simp only [then_eq, after_eq, way_eq]; rfl
theorem source_iff {o : O} {f w : Str} {s : St O S} {r} : SourceSays W o f w s r ↔ r = source_ W o f w s := by
  unfold SourceSays source_; rcases W.kind o <;> simp [then_eq, way_eq]
theorem maybe_iff {p n : O} {c : Int} {s : St O S} {r} : MaybeSays W p n c s r ↔ r = maybePyc_ W p n c s := by
  unfold MaybeSays maybePyc_; dsimp only
  have h : ∀ (s : St O S), Way (∃ x y : Nat, (W.read2 p s).1 = [x, y] ∧ (y * 256 + x : Int) = W.magic % 65536) (r = (1, does W (.rewind p) (W.read2 p s).2)) (r = (0, does W (.rewind p) (W.read2 p s).2)) ↔
      r = (match (W.read2 p s).1 with | [x, y] => if (y * 256 + x : Int) = W.magic % 65536 then 1 else 0 | _ => 0, does W (.rewind p) (W.read2 p s).2) := fun s => by
    rcases (W.read2 p s).1 with _ | ⟨x, _ | ⟨y, _ | ⟨z, l⟩⟩⟩
    · simp [Way]
    · simp [Way]
    · by_cases h : (y * 256 + x : Int) = W.magic % 65536 <;> simp [Way, h]
    · simp [Way]
  simp only [h, way_eq, then_eq]; exact Iff.rfl
theorem loader_iff {d n : O} {t : Str} {s : St O S} {r} : LoaderSays W d n t s r ↔ r = mainLoader_ W d n t s := by
  unfold LoaderSays mainLoader_; simp only [then_eq, after_eq]
theorem simpleFile_iff {p n : O} {c : Int} {fl : Bool} {s : St O S} {r} : SimpleFileSays fns W p n c fl s r ↔ r = simpleFile_ W p n c fl s := by
  unfold SimpleFileSays simpleFile_
  simp only [way_t trivial, way_f not_false, after_eq, then_eq, way_eq, fns, Bool.false_eq_true, ite_true, ite_false]; exact Iff.rfl
end

theorem law : Law fns where
  checkStart _ _ := start_iff.2 rfl
  evalCode _ _ _ _ _ := eval_iff.2 rfl
  interactiveName _ _ _ _ := name_iff.2 rfl
  runMod _ _ _ _ _ _ _ _ _ _ := mod_iff.2 rfl
  runString _ _ _ _ _ _ _ _ _ := string_iff.2 rfl
  runFile _ _ _ _ _ _ _ _ _ := file_iff.2 rfl
  fileEx _ _ _ _ _ _ _ _ _ := by simp only [printed_fn]; exact then_eq.2 rfl
  flushStream _ _ _ := flush_iff.2 rfl
  flushIo _ _ := rfl
  runPyc _ _ _ _ _ _ := pyc_iff.2 rfl
  compile _ _ _ _ _ _ _ _ := compile_iff.2 rfl
  compileObject _ _ _ _ _ _ _ := rfl
  compileEx _ _ _ _ _ _ _ := then_eq.2 rfl
  supported W o s := by unfold Way; by_cases h : W.kind o = .other <;> simp [fns, supported_, h]
  source _ _ _ _ _ := source_iff.2 rfl
  maybePyc _ _ _ _ _ := maybe_iff.2 rfl
  mainLoader _ _ _ _ _ := loader_iff.2 rfl
  simpleFile _ _ _ _ _ _ := simpleFile_iff.2 rfl
  simpleFileEx _ _ _ _ _ _ := by simp only [printed_fn, then_eq]; rfl
  simpleString _ _ _ _ _ := then_eq.2 rfl
  simpleStringFlags _ _ _ _ := by simp only [printed_fn, then_eq]; rfl
  stringFlags _ _ _ _ _ _ _ := rfl
  file _ _ _ _ _ _ _ := rfl
  fileClose _ _ _ _ _ _ _ _ := rfl
  fileFlags _ _ _ _ _ _ _ _ := rfl
  simpleFile0 _ _ _ _ := rfl
  simpleFileClose _ _ _ _ _ := rfl
  string _ _ _ _ _ _ := rfl
  simpleString0 _ _ _ := rfl
  compileString _ _ _ _ _ := rfl
  compileFlags _ _ _ _ _ _ := rfl

section
variable {F : Fns} (q : Law F) {O S : Type} (W : World O S)
include q
theorem checkStart_det (start : Int) (s : St O S) : F.checkStart start s = checkStart_ start s := start_iff.1 (q.checkStart start s)
theorem evalCode_det (co : O) (g l) (s : St O S) : F.evalCode W co g l s = evalCode_ W co g l s := eval_iff.1 (q.evalCode W co g l s)
theorem interactiveName_det (n : O) (c) (s : St O S) : F.interactiveName W n c s = interactiveName_ W n c s := name_iff.1 (q.interactiveName W n c s)
theorem runMod_det (m n : O) (g l fl a x gen) (s : St O S) : F.runMod W m n g l fl a x gen s = runMod_ W m n g l fl a x gen s := by
  apply mod_iff.1; have h := q.runMod W m n g l fl a x gen s; unfold ModSays at h ⊢; simpa only [evalCode_det q, interactiveName_det q, fns] using h
theorem runString_det (t : O) (n st g l fl gen) (s : St O S) : F.runString W t n st g l fl gen s = runString_ W t n st g l fl gen s := by
  apply string_iff.1; have h := q.runString W t n st g l fl gen s; unfold StringSays at h ⊢; simpa only [checkStart_det q, runMod_det q, fns] using h
theorem runFile_det (p n : O) (st g l c fl) (s : St O S) : F.runFile W p n st g l c fl s = runFile_ W p n st g l c fl s := by
  apply file_iff.1; have h := q.runFile W p n st g l c fl s; unfold FileSays at h ⊢; simpa only [checkStart_det q, runMod_det q, fns] using h
theorem fileEx_det (p n : O) (st g l c fl) (s : St O S) : F.fileEx W p n st g l c fl s = fileEx_ W p n st g l c fl s := by
  have h := q.fileEx W p n st g l c fl s; simp only [printed_fn, then_eq, runFile_det q] at h; exact h
theorem flushStream_det (k : Str) (s : St O S) : F.flushStream W k s = flushStream_ W k s := flush_iff.1 (q.flushStream W k s)
theorem flushIo_det (s : St O S) : F.flushIo W s = flushIo_ W s := by rw [q.flushIo]; simp only [flushStream_det q]; rfl
theorem runPyc_det (p : O) (g l fl) (s : St O S) : F.runPyc W p g l fl s = runPyc_ W p g l fl s := by
  apply pyc_iff.1; have h := q.runPyc W p g l fl s; unfold PycSays at h ⊢; simpa only [evalCode_det q, fns] using h
theorem compile_det (t n : O) (st fl o m) (s : St O S) : F.compile W t n st fl o m s = compile_ W t n st fl o m s := by
  apply compile_iff.1; have h := q.compile W t n st fl o m s; unfold CompileSays at h ⊢; simpa only [checkStart_det q, fns] using h
theorem compileObject_det (t n : O) (st fl o) (s : St O S) : F.compileObject W t n st fl o s = compileObject_ W t n st fl o s := (q.compileObject W t n st fl o s).trans (compile_det q W _ _ _ _ _ _ _)
theorem compileEx_det (t n : O) (st fl o) (s : St O S) : F.compileEx W t n st fl o s = compileEx_ W t n st fl o s := by
  have h := q.compileEx W t n st fl o s; simp only [then_eq, compileObject_det q] at h; exact h
theorem supported_det (o : O) (s : St O S) : F.supported W o s = supported_ W o s := by
  have h := q.supported W o s; unfold supported_; by_cases h1 : W.kind o = .other
  · rw [h.1 h1]; simp [h1]
  · rw [h.2 h1]; simp [h1]
theorem source_det (o : O) (f w) (s : St O S) : F.source W o f w s = source_ W o f w s := source_iff.1 (q.source W o f w s)
theorem maybePyc_det (p n : O) (c) (s : St O S) : F.maybePyc W p n c s = maybePyc_ W p n c s := maybe_iff.1 (q.maybePyc W p n c s)
theorem mainLoader_det (d n : O) (t) (s : St O S) : F.mainLoader W d n t s = mainLoader_ W d n t s := loader_iff.1 (q.mainLoader W d n t s)
theorem simpleFile_det (p n : O) (c fl) (s : St O S) : F.simpleFile W p n c fl s = simpleFile_ W p n c fl s := by
  apply simpleFile_iff.1; have h := q.simpleFile W p n c fl s; unfold SimpleFileSays at h ⊢; simpa only [maybePyc_det q, runFile_det q, flushIo_det q, mainLoader_det q, runPyc_det q, fns] using h
theorem simpleFileEx_det (p n : O) (c fl) (s : St O S) : F.simpleFileEx W p n c fl s = simpleFileEx_ W p n c fl s := by
  have h := q.simpleFileEx W p n c fl s; simp only [printed_fn, then_eq, simpleFile_det q] at h; exact h
theorem simpleString_det (t : O) (n fl) (s : St O S) : F.simpleString W t n fl s = simpleString_ W t n fl s := by
  have h := q.simpleString W t n fl s; simp only [then_eq, runString_det q] at h; exact h
theorem simpleStringFlags_det (t : O) (fl) (s : St O S) : F.simpleStringFlags W t fl s = simpleStringFlags_ W t fl s := by
  have h := q.simpleStringFlags W t fl s; simp only [printed_fn, then_eq, simpleString_det q] at h; exact h
theorem stringFlags_det (t : O) (st g l fl) (s : St O S) : F.stringFlags W t st g l fl s = stringFlags_ W t st g l fl s := (q.stringFlags W t st g l fl s).trans (runString_det q W _ _ _ _ _ _ _ _)
theorem file_det (p n : O) (st g l) (s : St O S) : F.file W p n st g l s = file_ W p n st g l s := (q.file W p n st g l s).trans (fileEx_det q W _ _ _ _ _ _ _ _)
theorem fileClose_det (p n : O) (st g l c) (s : St O S) : F.fileClose W p n st g l c s = fileClose_ W p n st g l c s := (q.fileClose W p n st g l c s).trans (fileEx_det q W _ _ _ _ _ _ _ _)
theorem fileFlags_det (p n : O) (st g l fl) (s : St O S) : F.fileFlags W p n st g l fl s = fileFlags_ W p n st g l fl s := (q.fileFlags W p n st g l fl s).trans (fileEx_det q W _ _ _ _ _ _ _ _)
theorem simpleFile0_det (p n : O) (s : St O S) : F.simpleFile0 W p n s = simpleFile0_ W p n s := (q.simpleFile0 W p n s).trans (simpleFileEx_det q W _ _ _ _ _)
theorem simpleFileClose_det (p n : O) (c) (s : St O S) : F.simpleFileClose W p n c s = simpleFileClose_ W p n c s := (q.simpleFileClose W p n c s).trans (simpleFileEx_det q W _ _ _ _ _)
theorem string_det (t : O) (st g l) (s : St O S) : F.string W t st g l s = string_ W t st g l s := (q.string W t st g l s).trans (stringFlags_det q W _ _ _ _ _ _)
theorem simpleString0_det (t : O) (s : St O S) : F.simpleString0 W t s = simpleString0_ W t s := (q.simpleString0 W t s).trans (simpleStringFlags_det q W _ _ _)
theorem compileString_det (t n : O) (st) (s : St O S) : F.compileString W t n st s = compileString_ W t n st s := (q.compileString W t n st s).trans (compileEx_det q W _ _ _ _ _ _)
theorem compileFlags_det (t n : O) (st fl) (s : St O S) : F.compileFlags W t n st fl s = compileFlags_ W t n st fl s := (q.compileFlags W t n st fl s).trans (compileEx_det q W _ _ _ _ _ _)
end
end PyLean.CoreLibs.Rsc

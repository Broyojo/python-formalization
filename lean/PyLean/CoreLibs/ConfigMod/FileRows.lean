import PyLean.CoreLibs.ConfigMod.ReadRows
import PyLean.CoreLibs.ConfigMod.Access

/-! `read`, `read_file`, `read_string`, `read_dict`, `_read_defaults`. The methods `_read`, `add_section`, `set` and `read_dict` that they call are any functions. -/

namespace PyLean.CoreLibs.ConfigMod

open PyLean PyLean.CoreLibs.Cli
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

section
variable {ω U F I α β J : Type} [DecidableEq U] (W : World ω U F I) (C : Conf U)

theorem tries_bind (m : M ω U α) (f : α → M ω U β) (s : St ω U) (k : β → St ω U → Prop) (h : Exc U → St ω U → Prop) :
    Tries ((m >>= f) s) k h ↔ Tries (m s) (fun a s => Tries (f a s) k h) h := by
  rw [bind_run]
  rcases m s with ⟨e | a, s1⟩
  · simp only [tries_error]
  · simp only [tries_ok]
theorem tries_pure (a : α) (s : St ω U) (k : α → St ω U → Prop) (h : Exc U → St ω U → Prop) : Tries ((pure a : M ω U α) s) k h ↔ k a s := tries_ok _ _ _ _
theorem tries_finally (m : M ω U α) (c : M ω U Unit) (s : St ω U) (k : α → St ω U → Prop) (h : Exc U → St ω U → Prop) :
    Tries (finallyX m c s) k h ↔ Tries (c (m s).2) (fun _ s' => Tries ((m s).1, s') k h) h := by
  unfold finallyX
  rcases m s with ⟨r, s1⟩
  dsimp only
  rcases c s1 with ⟨e | a, s2⟩
  · simp only [tries_error]
  · simp only [tries_ok]
theorem tries_iff {r : Out (Exc U) (St ω U) α} {k k' : α → St ω U → Prop} {h h' : Exc U → St ω U → Prop} (hk : ∀ a s, k a s ↔ k' a s) (hh : ∀ a s, h a s ↔ h' a s) :
    Tries r k h ↔ Tries r k' h' := by
  rw [show k = k' from funext fun a => funext fun s => propext (hk a s), show h = h' from funext fun a => funext fun s => propext (hh a s)]

/-! ### `read` -/

/-- One file: opened, read by `_read` with its name, and closed whatever `_read` does. An OSError of any of the three, and no other exception, means that the
file is left out. The name in the result is the one that was given, or `os.fspath` of it for a path. -/
def ReadOneIs (rd : F → Obj U → M ω U Unit) (enc : Obj U) (ok : List (Obj U)) (name : Obj U) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : List (Obj U) → St ω U → Prop) : Prop :=
  let err : Exc U → St ω U → Prop := fun e s => if isA W "OSError" e then k ok s else R = (.error e, s)
  Tries (run (W.open_ name enc) s) (fun fp s => Tries (run (W.exit fp) (rd fp name s).2) (fun _ s' => Tries ((rd fp name s).1, s') (fun _ s =>
    match name with
    | .other u => if W.isPath u then Then (run (W.fspath u) s) R fun p s => k (ok ++ [p]) s else k (ok ++ [name]) s
    | _ => k (ok ++ [name]) s) err) err) err
local macro "os_error" : tactic => `(tactic| (split <;> dsimp only <;> first | exact Iff.rfl | (steps; simp)))
theorem readOne_iff (rd : F → Obj U → M ω U Unit) (enc : Obj U) (ok : List (Obj U)) (name : Obj U) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : List (Obj U) → St ω U → Prop) :
    ReadOneIs W rd enc ok name s R k ↔ Then (readOne W rd enc ok name s) R k := by
  unfold ReadOneIs readOne
  rw [then_bind, then_try, tries_bind]
  refine tries_iff (fun fp s => ?_) fun e s => by os_error
  rw [tries_bind, tries_finally]
  refine tries_iff (fun _ s' => ?_) fun e s => by os_error
  refine tries_iff (fun _ s'' => ?_) fun e s => by os_error
  rw [tries_pure]
  simp only [ite_true]
  cases name <;> dsimp only <;> steps
/-- The names of an iterator, one by one. -/
def NamesIs (rd : F → Obj U → M ω U Unit) (enc : Obj U) (it : I) : Nat → List (Obj U) → St ω U → Out (Exc U) (St ω U) (List (Obj U)) → Prop
  | 0, _, s, R => R = (.error (.py .modelFuel), s)
  | n + 1, ok, s, R => Then (run (W.next it) s) R fun o s => match o with
    | none => R = (.ok ok, s)
    | some name => ReadOneIs W rd enc ok name s R fun ok s => NamesIs rd enc it n ok s R
theorem names_iff (rd : F → Obj U → M ω U Unit) (enc : Obj U) (it : I) : ∀ (n : Nat) (ok : List (Obj U)) (s : St ω U) (R : Out (Exc U) (St ω U) (List (Obj U))),
    NamesIs W rd enc it n ok s R ↔ R = readNames W rd enc it n ok s
  | 0, _, _, _ => Iff.rfl
  | n + 1, ok, s, R => by
    unfold NamesIs readNames; rw [← then_last, then_bind]
    refine then_congr fun o s => ?_
    rcases o with _ | name
    · dsimp only; steps
    · dsimp only; steps
      rw [readOne_iff]
      exact then_congr fun ok s => (names_iff rd enc it n ok s R).trans (then_last ..).symm
/-- A str, bytes or path is one name; anything else is iterated. `io.text_encoding` is asked first. -/
def FilesIs (rd : F → Obj U → M ω U Unit) (n : Nat) (filenames encoding : Obj U) (s : St ω U) (R : Out (Exc U) (St ω U) (List (Obj U))) : Prop :=
  Then (run (W.textEncoding encoding) s) R fun enc s =>
    if isName W filenames then ReadOneIs W rd enc [] filenames s R fun ok s => R = (.ok ok, s)
    else Then (run (W.iter filenames) s) R fun it s => NamesIs W rd enc it n [] s R
theorem files_iff (rd : F → Obj U → M ω U Unit) (n : Nat) (filenames encoding : Obj U) (s : St ω U) (R : Out (Exc U) (St ω U) (List (Obj U))) :
    FilesIs W rd n filenames encoding s R ↔ R = readFiles W rd n filenames encoding s := by
  unfold FilesIs readFiles; rw [← then_last]; steps
  refine then_congr fun enc s => then_if (fun _ => readOne_iff ..) fun _ => then_congr fun it s => (names_iff ..).trans (then_last ..).symm

/-! ### `read_file` and `read_string` -/

/-- Without a source it is `f.name`, or `<???>` if that is an AttributeError. -/
def FileIs (rd : J → Obj U → M ω U Unit) (name : M ω U (Obj U)) (f : J) (source : Obj U) (s : St ω U) (R : Out (Exc U) (St ω U) Unit) : Prop :=
  if source = .none then Tries (name s) (fun v s => R = rd f v s) fun e s => if isA W "AttributeError" e then R = rd f (.str (cs "<???>")) s else R = (.error e, s)
  else R = rd f source s
theorem file_iff (rd : J → Obj U → M ω U Unit) (name : M ω U (Obj U)) (f : J) (source : Obj U) (s : St ω U) (R : Out (Exc U) (St ω U) Unit) :
    FileIs W rd name f source s R ↔ R = readFile W rd name f source s := by
  unfold FileIs readFile
  refine Iff.trans ?_ (then_last ..)
  refine Iff.trans ?_ (then_bind ..).symm
  refine Iff.trans ?_ (then_ite ..).symm
  refine then_if (fun _ => ?_) fun _ => (then_last ..).symm.trans (then_pure source s R fun a s => Then (rd f a s) R fun a s => R = (.ok a, s)).symm
  refine Iff.trans ?_ (then_try ..).symm
  refine tries_iff (fun _ _ => (then_last ..).symm) fun e s => ?_
  split
  · exact (then_last ..).symm.trans (then_pure (.str (cs "<???>")) s R fun a s => Then (rd f a s) R fun a s => R = (.ok a, s)).symm
  · exact Iff.rfl
/-- The lines are the text cut after each newline: none is empty, and only the last may be without a newline. -/
def AreLines (s : PStr) (l : List PStr) : Prop := l.flatten = s ∧ (∀ x ∈ l, x ≠ [] ∧ 10 ∉ x.dropLast) ∧ ∀ x ∈ l.dropLast, x.getLast? = some 10
theorem lines_are : ∀ s, AreLines s (linesOf s)
  | [] => ⟨rfl, by simp [linesOf], by simp [linesOf]⟩
  | c :: s => by
    obtain ⟨h1, h2, h3⟩ := lines_are s
    unfold linesOf
    split
    · next h =>
      subst h
      refine ⟨by simp [h1], ?_, ?_⟩
      · intro x hx; rcases List.mem_cons.1 hx with rfl | hx
        · simp
        · exact h2 x hx
      · intro x hx
        cases e : linesOf s with
        | nil => rw [e] at hx; simp at hx
        | cons a l =>
          rw [e] at hx h3; rw [List.dropLast_cons_of_ne_nil (by simp)] at hx
          rcases List.mem_cons.1 hx with rfl | hx
          · rfl
          · exact h3 x hx
    · next h =>
      cases e : linesOf s with
      | nil => rw [e] at h1; simp at h1; subst h1; exact ⟨rfl, by simp, by simp⟩
      | cons a l =>
        rw [e] at h1 h2 h3
        have ha := h2 a (by simp)
        refine ⟨by simpa using h1, ?_, ?_⟩
        · intro x hx; rcases List.mem_cons.1 hx with rfl | hx
          · refine ⟨by simp, ?_⟩
            rw [List.dropLast_cons_of_ne_nil ha.1]
            simp only [List.mem_cons, not_or]; exact ⟨fun e => h e.symm, ha.2⟩
          · exact h2 x (by simp [hx])
        · intro x hx
          cases l with
          | nil => simp at hx
          | cons b l =>
            rw [List.dropLast_cons_of_ne_nil (by simp)] at hx h3
            rcases List.mem_cons.1 hx with rfl | hx
            · have := h3 a (by simp)
              cases a with
              | nil => simp at this
              | cons d a => simpa using this
            · exact h3 x (by simp [hx])
/-- `read_string`: `_read` on the lines of the text, named `<string>` or as it is given, and `<???>` for a source None. -/
def StringIs (string : PStr) (source : Obj U) (s : St ω U) (R : Out (Exc U) (St ω U) Unit) : Prop :=
  ReadIs W C nextStr (linesOf string) (if source = .none then .str (cs "<???>") else source) ((linesOf string).length + 1) s R
theorem string_iff (ha : ∀ m, W.isPy "AttributeError" (.named "AttributeError" m) = true) (string : PStr) (source : Obj U) (s : St ω U) (R : Out (Exc U) (St ω U) Unit) :
    StringIs W C string source s R ↔ R = readString W C string source s := by
  unfold StringIs readString
  rw [← file_iff, read_iff]
  unfold FileIs
  split
  · rw [show (fail "AttributeError" "'_io.StringIO' object has no attribute 'name'" : M ω U (Obj U)) s =
      (.error (excOf "AttributeError" "'_io.StringIO' object has no attribute 'name'"), s) from rfl, tries_error, if_pos (show isA W "AttributeError" (excOf "AttributeError" "'_io.StringIO' object has no attribute 'name'") = true from ha _)]
  · exact Iff.rfl

/-! ### `read_dict` -/

/-- The options of one section: `str(key)`, then `optionxform`, then `str(value)` unless it is None; twice the same option in this section is an error for a
strict parser; else the method `set`. -/
def DictOptionsIs (set : Obj U → Obj U → Obj U → M ω U Unit) (source sec : Obj U) (it : I) : Nat → List (Elem U) → St ω U → Out (Exc U) (St ω U) β → (List (Elem U) → St ω U → Prop) → Prop
  | 0, _, s, R, _ => R = (.error (.py .modelFuel), s)
  | n + 1, added, s, R, k => Then (run (W.nextPair it) s) R fun o s => match o with
    | none => k added s
    | some (key, value) => Then (strM W key s) R fun t s => Then (run (W.xform (.str t)) s) R fun o s =>
      let k1 : Obj U → St ω U → Prop := fun v s =>
        if C.strict ∧ .opt sec o ∈ added then Then (dupOptionError W sec (.str o) source .none s) R fun e s => R = (.error (.cfg e), s)
        else Then (set sec (.str o) v s) R fun _ s => DictOptionsIs set source sec it n (added ++ [.opt sec o]) s R k
      if value = .none then k1 .none s else Then (strM W value s) R fun v s => k1 (.str v) s
theorem dictOptions_iff (set : Obj U → Obj U → Obj U → M ω U Unit) (source sec : Obj U) (it : I) : ∀ (n : Nat) (added : List (Elem U)) (s : St ω U) (R : Out (Exc U) (St ω U) β)
    (k : List (Elem U) → St ω U → Prop), DictOptionsIs W C set source sec it n added s R k ↔ Then (dictOptions W C set source sec it n added s) R k
  | 0, _, _, _, _ => by unfold DictOptionsIs dictOptions; steps
  | n + 1, added, s, R, k => by
    unfold DictOptionsIs dictOptions; steps
    refine then_congr fun o s => ?_
    rcases o with _ | ⟨key, value⟩
    · dsimp only; steps
    · dsimp only; steps
      refine then_congr fun t s => then_congr fun o s => ?_
      by_cases h : value = .none
      · subst h; simp only [ne_eq, not_true, ite_true, ite_false]
        exact then_if (fun _ => Iff.rfl) fun _ => then_congr fun _ s => dictOptions_iff set source sec it n _ s R k
      · simp only [ne_eq, h, not_false_eq_true, ite_true, ite_false]
        exact then_congr fun v s => then_if (fun _ => Iff.rfl) fun _ => then_congr fun _ s => dictOptions_iff set source sec it n _ s R k
/-- The sections: `str(name)` unless it is UNNAMED_SECTION; `add_section`, whose DuplicateSectionError and ValueError pass only for a strict parser that has had
the name in this dict; then the options. -/
def DictIs (next : J → M ω U (Option ((Obj U × Obj U) × J))) (addSection : Obj U → M ω U Unit) (set : Obj U → Obj U → Obj U → M ω U Unit) (source : Obj U) :
    Nat → J → List (Elem U) → St ω U → Out (Exc U) (St ω U) Unit → Prop
  | 0, _, _, s, R => R = (.error (.py .modelFuel), s)
  | n + 1, it, added, s, R => Then (next it s) R fun o s => match o with
    | none => R = (.ok (), s)
    | some ((name, keys), it) =>
      let k1 : Obj U → St ω U → Prop := fun sec s =>
        let k2 : St ω U → Prop := fun s => Then (run (W.items keys) s) R fun it' s => DictOptionsIs W C set source sec it' n (added ++ [.sect sec]) s R fun added s =>
          DictIs next addSection set source n it added s R
        Tries (addSection sec s) (fun _ s => k2 s) fun e s =>
          if (isA W "DuplicateSectionError" e ∨ isA W "ValueError" e) ∧ ¬ (C.strict ∧ .sect sec ∈ added) then k2 s else R = (.error e, s)
      if name = .unnamed then k1 .unnamed s else Then (strM W name s) R fun t s => k1 (.str t) s
theorem dict_iff (next : J → M ω U (Option ((Obj U × Obj U) × J))) (addSection : Obj U → M ω U Unit) (set : Obj U → Obj U → Obj U → M ω U Unit) (source : Obj U) :
    ∀ (n : Nat) (it : J) (added : List (Elem U)) (s : St ω U) (R : Out (Exc U) (St ω U) Unit),
    DictIs W C next addSection set source n it added s R ↔ R = dictSections W C next addSection set source n it added s
  | 0, _, _, _, _ => Iff.rfl
  | n + 1, it, added, s, R => by
    unfold DictIs dictSections; rw [← then_last]; steps
    refine then_congr fun o s => ?_
    rcases o with _ | ⟨⟨name, keys⟩, it⟩
    · dsimp only; steps
    · have key : ∀ (sec : Obj U) (s : St ω U), (Tries (addSection sec s) (fun _ s => Then (run (W.items keys) s) R fun it' s =>
            DictOptionsIs W C set source sec it' n (added ++ [.sect sec]) s R fun added s => DictIs W C next addSection set source n it added s R) fun e s =>
          if (isA W "DuplicateSectionError" e ∨ isA W "ValueError" e) ∧ ¬ (C.strict ∧ .sect sec ∈ added) then Then (run (W.items keys) s) R fun it' s =>
            DictOptionsIs W C set source sec it' n (added ++ [.sect sec]) s R fun added s => DictIs W C next addSection set source n it added s R
          else R = (.error e, s)) ↔
          Then (tryX (addSection sec) (fun e =>
              if isA W "DuplicateSectionError" e ∨ isA W "ValueError" e then
                if C.strict ∧ .sect sec ∈ added then none else some (pure ())
              else none) s) R fun _ s => Then (run (W.items keys) s) R fun it' s => Then (dictOptions W C set source sec it' n (added ++ [.sect sec]) s) R fun added s =>
            Then (dictSections W C next addSection set source n it added s) R fun a s => R = (.ok a, s) := by
        intro sec s
        have k2 : ∀ s : St ω U, (Then (run (W.items keys) s) R fun it' s =>
            DictOptionsIs W C set source sec it' n (added ++ [.sect sec]) s R fun added s => DictIs W C next addSection set source n it added s R) ↔
            Then (run (W.items keys) s) R fun it' s => Then (dictOptions W C set source sec it' n (added ++ [.sect sec]) s) R fun added s =>
              Then (dictSections W C next addSection set source n it added s) R fun a s => R = (.ok a, s) := fun s =>
          then_congr fun it' s => (dictOptions_iff ..).trans (then_congr fun added s => (dict_iff next addSection set source n it added s R).trans (then_last ..).symm)
        rw [then_try]
        refine tries_iff (fun _ s => k2 s) fun e s => ?_
        by_cases a : isA W "DuplicateSectionError" e ∨ isA W "ValueError" e
        · by_cases b : C.strict ∧ .sect sec ∈ added
          · rw [if_neg (fun h => h.2 b), if_pos a, if_pos b]
          · rw [if_pos ⟨a, b⟩, if_pos a, if_neg b]; dsimp only; rw [then_pure]; exact k2 s
        · rw [if_neg (fun h => a h.1), if_neg a]
      dsimp only; steps
      by_cases h : name = .unnamed
      · subst h; simp only [ne_eq, not_true, ite_true, ite_false]; exact key _ s
      · simp only [ne_eq, h, not_false_eq_true, ite_true, ite_false]; exact then_congr fun t s => key _ s
def ReadDictIs (addSection : Obj U → M ω U Unit) (set : Obj U → Obj U → Obj U → M ω U Unit) (n : Nat) (dictionary source : Obj U) (s : St ω U) (R : Out (Exc U) (St ω U) Unit) : Prop :=
  Then (run (W.items dictionary) s) R fun it s => DictIs W C (nextOf W) addSection set source n it [] s R
theorem readDict_iff (addSection : Obj U → M ω U Unit) (set : Obj U → Obj U → Obj U → M ω U Unit) (n : Nat) (dictionary source : Obj U) (s : St ω U) (R : Out (Exc U) (St ω U) Unit) :
    ReadDictIs W C addSection set n dictionary source s R ↔ R = readDict W C addSection set n dictionary source s := by
  unfold ReadDictIs readDict; rw [← then_last]; steps
  exact then_congr fun it s => (dict_iff ..).trans (then_last ..).symm

/-! ### `_read_defaults` -/

/-- RawConfigParser: each key goes through `optionxform` and gets its value as it is. -/
def DefaultsIs (it : I) : Nat → St ω U → Out (Exc U) (St ω U) Unit → Prop
  | 0, s, R => R = (.error (.py .modelFuel), s)
  | n + 1, s, R => Then (run (W.nextPair it) s) R fun o s => match o with
    | none => R = (.ok (), s)
    | some (k, v) => Then (run (W.xform k) s) R fun k s => DefaultsIs it n { s with defaults := put k v s.defaults } R
theorem defaults_iff (n : Nat) (defaults : Obj U) (s : St ω U) (R : Out (Exc U) (St ω U) Unit) :
    (Then (run (W.items defaults) s) R fun it s => DefaultsIs W it n s R) ↔ R = readDefaults W n defaults s := by
  unfold readDefaults; rw [← then_last]; steps
  refine then_congr fun it s => ?_
  induction n generalizing s with
  | zero => unfold DefaultsIs readDefaults.go; steps
  | succ n ih =>
    unfold DefaultsIs readDefaults.go; steps
    refine then_congr fun o s => ?_
    rcases o with _ | ⟨k, v⟩
    · dsimp only; steps
    · dsimp only; steps
      exact then_congr fun k s => ih _
/-- ConfigParser: `read_dict` with the dummy interpolation in place; the old one is put back whatever happens. -/
theorem cpDefaults_iff (readDict1 : Obj U → Obj U → M ω U Unit) (defaults : Obj U) (s : St ω U) (R : Out (Exc U) (St ω U) Unit) :
    (∃ R1, R1 = readDict1 C.dflt defaults { s with interp := .plain } ∧ R = (R1.1, { R1.2 with interp := s.interp })) ↔ R = cpReadDefaults C readDict1 defaults s := by
  simp only [exists_eq_left]; exact Iff.rfl
end
end PyLean.CoreLibs.ConfigMod

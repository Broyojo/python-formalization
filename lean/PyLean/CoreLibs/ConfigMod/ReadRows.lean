import PyLean.CoreLibs.ConfigMod.Stage1
import PyLean.CoreLibs.ConfigMod.Read

/-! The reader, function by function: each `XIs` says what the outcome is, step by step, and holds of exactly one outcome, that of the body. -/

namespace PyLean.CoreLibs.ConfigMod

open PyLean PyLean.CoreLibs.Cli
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

section
variable {ω U F I α β J : Type} [DecidableEq U] (W : World ω U F I) (C : Conf U)

/-! ### Steps -/

def excOf (cls msg : String) : Exc U := .py (match cls with
  | "ValueError" => .valueError msg | "TypeError" => .typeError msg | "IndexError" => .indexError msg | c => .named c msg)
theorem then_fail (cls msg : String) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : α → St ω U → Prop) :
    Then ((fail cls msg : M ω U α) s) R k ↔ R = (.error (excOf cls msg), s) := then_raise _ _ _ _
def attrExc (o : Obj U) (name : String) : Exc U := excOf "AttributeError" ("'" ++ typeName W o ++ "' object has no attribute '" ++ name ++ "'")
theorem then_noAttr (o : Obj U) (name : String) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : α → St ω U → Prop) :
    Then ((noAttr W o name : M ω U α) s) R k ↔ R = (.error (attrExc W o name), s) := then_raise _ _ _ _
/-- `d[o] = v` in the dict that `l` stands for. -/
def setSt (l : Loc U) (o : PStr) (v : Obj U) (s : St ω U) : St ω U := match l with
  | .dflt => { s with defaults := put o v s.defaults }
  | .sect k => { s with sections := put k (put o v ((s.sections.lookup k).getD [])) s.sections }
theorem then_setAt (l : Loc U) (o : PStr) (v : Obj U) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : Unit → St ω U → Prop) :
    Then (setAt l o v s) R k ↔ k () (setSt l o v s) := then_ok _ _ _ _
theorem then_if {c : Prop} [Decidable c] {P Q P' Q' : Prop} (h : c → (P ↔ P')) (g : ¬ c → (Q ↔ Q')) : (if c then P else Q) ↔ (if c then P' else Q') := by
  split
  · exact h ‹_›
  · exact g ‹_›
macro "steps" : tactic => `(tactic| simp only [then_bind, then_ite, then_pure, then_peek, then_change, then_cfg, then_key, then_fuel, then_raise, then_fail, then_noAttr, then_setAt])

/-! ### `SectionProxy.__init__` -/

def attrOf (s : St ω U) (name : PStr) : Option (Obj U) := (s.attrs.lookup name).or (W.classAttr name)
/-- `get` + the name of each converter is asked for, in the order of the converters: of the parser itself, then of its class. -/
def GettersIs : List PStr → St ω U → Out (Exc U) (St ω U) β → (List (PStr × Obj U) → St ω U → Prop) → Prop
  | [], s, _, k => k [] s
  | c :: cs', s, R, k => match attrOf W s (cs "get" ++ c) with
    | none => R = (.error (excOf "AttributeError" ("'" ++ W.className ++ "' object has no attribute '" ++ ofStr (cs "get" ++ c) ++ "'")), s)
    | some f => GettersIs cs' s R fun l s => k ((cs "get" ++ c, f) :: l) s
theorem getters_iff : ∀ (l : List PStr) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : List (PStr × Obj U) → St ω U → Prop),
    GettersIs W l s R k ↔ Then (getters W l s) R k
  | [], s, R, k => by unfold GettersIs getters; steps
  | c :: l, s, R, k => by
    unfold GettersIs getters getAttr attrOf
    simp only [then_bind, then_peek]
    cases s.attrs.lookup (cs "get" ++ c) with
    | some f => simp only [Option.some_or]; steps; exact getters_iff l s R _
    | none =>
      cases W.classAttr (cs "get" ++ c) with
      | none => simp only [Option.none_or]; steps
      | some f => simp only [Option.none_or]; steps; exact getters_iff l s R _
/-- A new proxy, with the next number. -/
def ProxyIs (name : Obj U) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : Proxy U → St ω U → Prop) : Prop :=
  GettersIs W (s.convs.map (·.1)) s R fun g s' => k ⟨s.count, name, g⟩ { s' with count := s'.count + 1 }
theorem proxy_iff (name : Obj U) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : Proxy U → St ω U → Prop) : ProxyIs W name s R k ↔ Then (newProxy W name s) R k := by
  unfold ProxyIs newProxy; steps; exact getters_iff W _ s R _

/-! ### The functions for one line -/

/-- `_handle_continuation_line`: a line belongs to the value before it if there is an open section, an option with a name that is not empty, and the line is
indented deeper. Its text is put at the end of the value; for an option without a value it is an error, with the line itself. -/
def ContIs (st : RS U) (line : Line) (fpname : Obj U) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : Obj U → St ω U → Prop) : Prop :=
  match st.cursect, st.optname with
  | none, _ => k (.bool false) s
  | some _, none => k .none s
  | some _, some [] => k (.str []) s
  | some l, some (c :: o) => if st.cur > st.indent then
      match (dictAt l s).lookup (c :: o) with
      | none => R = (.error (.key (.str (c :: o))), s)
      | some .none => Then (multilineError W fpname (.int st.lineno) (.str line.val) s) R fun e s => R = (.error (.cfg e), s)
      | some (.list v) => k (.bool true) (setSt l (c :: o) (.list (v ++ [line.clean])) s)
      | some v => R = (.error (attrExc W v "append"), s)
    else k (.bool false) s
theorem cont_iff (st : RS U) (line : Line) (fpname : Obj U) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : Obj U → St ω U → Prop) :
    ContIs W st line fpname s R k ↔ Then (handleContinuation W st line fpname s) R k := by
  unfold ContIs handleContinuation
  rcases h1 : st.cursect with _ | l
  · dsimp only; steps
  · rcases h2 : st.optname with _ | (_ | ⟨c, o⟩)
    · dsimp only; steps
    · dsimp only; steps
    · dsimp only; steps
      refine then_if (fun _ => ?_) fun _ => Iff.rfl
      cases h : (dictAt l s).lookup (c :: o) with
      | none => dsimp only; steps
      | some v => cases v <;> dsimp only <;> steps <;> unfold appendTo <;> steps <;> simp only [h] <;> steps
/-- `_handle_header`: an old section is opened again, or is an error if it was already in this source and the parser is strict; the default section is never
an error; a new section gets an empty dict and a proxy. No option is open after it. -/
def HeaderIs (st : RS U) (name fpname : Obj U) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : RS U → St ω U → Prop) : Prop :=
  if (s.sections.lookup name).isSome then
    if C.strict ∧ .sect name ∈ st.added then Then (dupSectionError W name fpname (.int st.lineno) s) R fun e s => R = (.error (.cfg e), s)
    else k { st with sectname := name, cursect := some (.sect name), added := st.added ++ [.sect name], optname := none } s
  else if name = C.dflt then k { st with sectname := name, cursect := some .dflt, optname := none } s
  else ProxyIs W name { s with sections := put name [] s.sections } R fun p s =>
    k { st with sectname := name, cursect := some (.sect name), added := st.added ++ [.sect name], optname := none } { s with proxies := put name p s.proxies }
theorem header_iff (st : RS U) (name fpname : Obj U) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : RS U → St ω U → Prop) :
    HeaderIs W C st name fpname s R k ↔ Then (handleHeader W C st name fpname s) R k := by
  unfold HeaderIs handleHeader setSection setProxy; steps
  simp only [proxy_iff]
/-- A parsing error for this line is kept, and the reading goes on. -/
def KeepsError (st : RS U) (line : Line) (fpname : Obj U) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : RS U → St ω U → Prop) : Prop :=
  ∃ r, ParsingIs W fpname (some (.int st.lineno, .str line.val)) s r ∧ Then r R fun e s => k { st with errors := st.errors ++ [e] } s
theorem keeps_iff (st : RS U) (line : Line) (fpname : Obj U) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : RS U → St ω U → Prop) :
    KeepsError W st line fpname s R k ↔ Then (parsingError W fpname (some (.int st.lineno, .str line.val)) s) R fun e s => k { st with errors := st.errors ++ [e] } s := by
  unfold KeepsError; simp only [parsing_iff, exists_eq_left]
/-- `_handle_option`: a line that does not match is kept as an error. An empty name is one too, but the value is stored. The name goes through `optionxform`
without the white space at its end; if a strict parser has had it in this section, that is an error; the value is a list of one text, or None. -/
def OptionIs (st : RS U) (l : Loc U) (line : Line) (fpname : Obj U) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : RS U → St ω U → Prop) : Prop :=
  match C.opt line.clean with
  | none => KeepsError W { st with indent := st.cur } line fpname s R k
  | some (name, _, val) =>
    let k1 : RS U → St ω U → Prop := fun st s => Then (run (W.xform (.str (rstrip name))) s) R fun o s =>
      if C.strict ∧ .opt st.sectname o ∈ st.added then Then (dupOptionError W st.sectname (.str o) fpname (.int st.lineno) s) R fun e s => R = (.error (.cfg e), s)
      else k { st with optname := some o, added := st.added ++ [.opt st.sectname o] } (setSt l o (match val with | some v => .list [trim v] | none => .none) s)
    if name = [] then KeepsError W { st with indent := st.cur } line fpname s R k1 else k1 { st with indent := st.cur } s
theorem option_iff (st : RS U) (l : Loc U) (line : Line) (fpname : Obj U) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : RS U → St ω U → Prop) :
    OptionIs W C st l line fpname s R k ↔ Then (handleOption W C st l line fpname s) R k := by
  unfold OptionIs handleOption
  simp only [keeps_iff]
  rcases C.opt line.clean with _ | ⟨name, vi, val⟩
  · dsimp only; steps
  · dsimp only; steps
    cases val <;> dsimp only <;> steps
/-- `_handle_rest`: the first line of a parser with an unnamed section opens that section, whatever the line is. Then a header, an error if there is no
section yet, or an option. The indentation of this line is the one that a continuation must exceed. -/
def RestIs (st : RS U) (line : Line) (fpname : Obj U) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : RS U → St ω U → Prop) : Prop :=
  let k1 : RS U → St ω U → Prop := fun st s => match C.sect line.clean, st.cursect with
    | some h, _ => HeaderIs W C { st with indent := st.cur } (.str h) fpname s R k
    | none, none => Then (missingHeaderError W fpname (.int st.lineno) (.str line.val) s) R fun e s => R = (.error (.cfg e), s)
    | none, some l => OptionIs W C { st with indent := st.cur } l line fpname s R k
  if C.allowUnnamed ∧ st.cursect = none then HeaderIs W C st .unnamed fpname s R k1 else k1 st s
theorem rest_iff (st : RS U) (line : Line) (fpname : Obj U) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : RS U → St ω U → Prop) :
    RestIs W C st line fpname s R k ↔ Then (handleRest W C st line fpname s) R k := by
  have h1 : ∀ (st : RS U) (s : St ω U), (match C.sect line.clean, st.cursect with
      | some h, _ => HeaderIs W C { st with indent := st.cur } (.str h) fpname s R k
      | none, none => Then (missingHeaderError W fpname (.int st.lineno) (.str line.val) s) R fun e s => R = (.error (.cfg e), s)
      | none, some l => OptionIs W C { st with indent := st.cur } l line fpname s R k) ↔
      Then ((match C.sect line.clean, ({ st with indent := st.cur } : RS U).cursect with
        | some h, _ => handleHeader W C { st with indent := st.cur } (.str h) fpname
        | none, none => cfg (missingHeaderError W fpname (.int st.lineno) (.str line.val))
        | none, some l => handleOption W C { st with indent := st.cur } l line fpname) s) R k := by
    intro st s
    dsimp only
    rcases C.sect line.clean with _ | h
    · rcases st.cursect with _ | l
      · dsimp only; steps
      · dsimp only; exact option_iff ..
    · dsimp only; exact header_iff ..
  unfold RestIs handleRest
  steps
  exact then_if (fun _ => (header_iff ..).trans (then_congr fun st s => h1 st s)) fun _ => h1 st s
/-- One line. An empty one, or one with a comment alone: with `empty_lines_in_values` an empty one is put at the end of an open value, a comment is nothing;
without, no line can continue the value. -/
def LineRuns (fpname : Obj U) (st : RS U) (val : PStr) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : RS U → St ω U → Prop) : Prop :=
  let line := wrapLine C.strip val
  if line.clean = [] then
    if C.emptyLines then
      if line.hasComments then k st s
      else match st.cursect, st.optname with
        | some l, some (c :: o) => match (dictAt l s).lookup (c :: o) with
          | none => R = (.error (.key (.str (c :: o))), s)
          | some .none => k st s
          | some (.list v) => k st (setSt l (c :: o) (.list (v ++ [[]])) s)
          | some v => R = (.error (attrExc W v "append"), s)
        | _, _ => k st s
    else k { st with indent := maxsize } s
  else ContIs W { st with cur := indentOf val } line fpname s R fun r s => Then (truth W r s) R fun b s =>
    if b then k { st with cur := indentOf val } s else RestIs W C { st with cur := indentOf val } line fpname s R k
theorem line_runs (fpname : Obj U) (st : RS U) (val : PStr) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : RS U → St ω U → Prop) :
    LineRuns W C fpname st val s R k ↔ Then (readLine W C fpname st val s) R k := by
  unfold LineRuns readLine
  dsimp only
  simp only [cont_iff, rest_iff]
  steps
  refine then_if (fun _ => then_if (fun _ => then_if (fun _ => Iff.rfl) fun _ => ?_) fun _ => Iff.rfl) fun _ => Iff.rfl
  rcases st.cursect with _ | l
  · dsimp only; steps
  · rcases st.optname with _ | (_ | ⟨c, o⟩)
    · dsimp only; steps
    · dsimp only; steps
    · dsimp only; steps
      cases h : (dictAt l s).lookup (c :: o) with
      | none => dsimp only; steps
      | some v => cases v <;> dsimp only <;> steps <;> unfold appendTo <;> steps <;> simp only [h] <;> steps
/-- The lines one by one, with their numbers from 1 on; at the end the errors that were kept. -/
def InnerIs (next : J → M ω U (Option (PStr × J))) (fpname : Obj U) : Nat → J → RS U → St ω U → Out (Exc U) (St ω U) β → (List (Err U) → St ω U → Prop) → Prop
  | 0, _, _, s, R, _ => R = (.error (.py .modelFuel), s)
  | n + 1, it, st, s, R, k => Then (next it s) R fun o s => match o with
    | none => k st.errors s
    | some (val, it) => LineRuns W C fpname { st with lineno := st.lineno + 1 } val s R fun st s => InnerIs next fpname n it st s R k
theorem inner_iff (next : J → M ω U (Option (PStr × J))) (fpname : Obj U) : ∀ (n : Nat) (it : J) (st : RS U) (s : St ω U) (R : Out (Exc U) (St ω U) β)
    (k : List (Err U) → St ω U → Prop), InnerIs W C next fpname n it st s R k ↔ Then (readInner W C next fpname n it st s) R k
  | 0, _, _, _, _, _ => (then_fuel _ _ _).symm
  | n + 1, it, st, s, R, k => by
    unfold InnerIs readInner; steps
    refine then_congr fun o s => ?_
    rcases o with _ | ⟨val, it⟩
    · dsimp only; steps
    · dsimp only; steps
      rw [line_runs]
      exact then_congr fun st s => inner_iff next fpname n it st s R k

/-! ### The end of the reading -/

/-- What stands in the dict after the reading: a list is joined with newlines and loses the white space at its end; then `before_read`. -/
def JoinedIs (sec : Obj U) (name : PStr) (v : Obj U) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : Obj U → St ω U → Prop) : Prop :=
  let k1 : Obj U → St ω U → Prop := fun v s => if s.interp = .user then Then (run (W.beforeRead sec (.str name) v) s) R k else k v s
  match v with
  | .list l => k1 (.str (rstrip (List.intercalate [10] l))) s
  | .other u => (match W.join u with
    | some f => Then (run f s) R fun t s => k1 (.str (rstrip t)) s
    | none => k1 (.other u) s)
  | v => k1 v s
theorem joined_iff (sec : Obj U) (name : PStr) (v : Obj U) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : Obj U → St ω U → Prop) :
    JoinedIs W sec name v s R k ↔ Then (joinValue W v s) R fun v s => Then (beforeRead W sec (.str name) v s) R k := by
  have h : ∀ v (s : St ω U), (if s.interp = .user then Then (run (W.beforeRead sec (.str name) v) s) R k else k v s) ↔ Then (beforeRead W sec (.str name) v s) R k := by
    intro v s
    unfold beforeRead; steps
    cases s.interp <;> simp <;> steps
  unfold JoinedIs joinValue
  simp only [h]
  cases v with
  | other u =>
    dsimp only
    cases W.join u with
    | none => dsimp only; steps
    | some f => dsimp only; steps
  | _ => dsimp only; steps
def JoinOptionsIs (l : Loc U) (sec : Obj U) : Dict U → St ω U → Out (Exc U) (St ω U) β → (St ω U → Prop) → Prop
  | [], s, _, k => k s
  | (name, val) :: rest, s, R, k => JoinedIs W sec name val s R fun v s => JoinOptionsIs l sec rest (setSt l name v s) R k
theorem joinOptions_iff (l : Loc U) (sec : Obj U) : ∀ (d : Dict U) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : St ω U → Prop),
    JoinOptionsIs W l sec d s R k ↔ Then (joinOptions W l sec d s) R fun _ s => k s
  | [], _, _, _ => by unfold JoinOptionsIs joinOptions; steps
  | (name, val) :: rest, s, R, k => by
    unfold JoinOptionsIs joinOptions; rw [joined_iff]; steps
    exact then_congr fun v s => then_congr fun v s => joinOptions_iff l sec rest _ R k
def JoinSectionsIs : List (Obj U × Dict U) → St ω U → Out (Exc U) (St ω U) β → (St ω U → Prop) → Prop
  | [], s, _, k => k s
  | (n, d) :: rest, s, R, k => JoinOptionsIs W (.sect n) n d s R fun s => JoinSectionsIs rest s R k
theorem joinSections_iff : ∀ (l : List (Obj U × Dict U)) (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : St ω U → Prop),
    JoinSectionsIs W l s R k ↔ Then (joinSections W l s) R fun _ s => k s
  | [], _, _, _ => by unfold JoinSectionsIs joinSections; steps
  | (n, d) :: rest, s, R, k => by
    unfold JoinSectionsIs joinSections; rw [joinOptions_iff]; steps
    exact then_congr fun _ s => joinSections_iff rest s R k
/-- `_join_multiline_values`: every option of the parser, also one that this reading did not touch: those of the default section, then the sections in their order. -/
def JoinIs (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : St ω U → Prop) : Prop :=
  JoinOptionsIs W .dflt C.dflt s.defaults s R fun s' => JoinSectionsIs W s.sections s' R k
theorem join_iff (s : St ω U) (R : Out (Exc U) (St ω U) β) (k : St ω U → Prop) : JoinIs W C s R k ↔ Then (joinMultiline W C s) R fun _ s => k s := by
  unfold JoinIs joinMultiline; rw [joinOptions_iff]; steps
  exact then_congr fun _ s => joinSections_iff W _ s R k
/-- `_read`: the lines; then one exception for all the errors that were kept, if there is any; and whatever happened, at the end the values are joined. An
exception of that takes the place of the first. -/
def ReadIs (next : J → M ω U (Option (PStr × J))) (fp : J) (fpname : Obj U) (n : Nat) (s : St ω U) (R : Out (Exc U) (St ω U) Unit) : Prop :=
  ∃ R1, (InnerIs W C next fpname n fp {} s R1 fun es s => RaiseAllIs W nextErr (es.length + 1) es s R1) ∧ JoinIs W C R1.2 R fun s => R = (R1.1, s)
theorem read_iff (next : J → M ω U (Option (PStr × J))) (fp : J) (fpname : Obj U) (n : Nat) (s : St ω U) (R : Out (Exc U) (St ω U) Unit) :
    ReadIs W C next fp fpname n s R ↔ R = read W C next fp fpname n s := by
  unfold ReadIs read
  simp only [join_iff]
  refine finally_ex (P := fun R1 => InnerIs W C next fpname n fp {} s R1 fun es s => RaiseAllIs W nextErr (es.length + 1) es s R1) fun R1 => ?_
  rw [inner_iff, ← then_last, then_bind]
  exact then_congr fun es s => (raiseAll_iff ..).trans (then_last ..).symm
end
end PyLean.CoreLibs.ConfigMod

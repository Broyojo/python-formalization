import PyLean.CoreLibs.LsprofMod.CallsWrong

/-! Modules/_lsprof.c, CPython 3.15.2: the end of a profiler object, and the module with its three types. -/

set_option linter.unusedVariables false

namespace PyLean.CoreLibs.LsprofMod
open PyLean.Binary64 PyLean.CoreLibs.PstatsMod

/-! ### profiler_dealloc -/

/-- What the end of an enabled profiler calls: `_PyEval_SetProfile(tstate, NULL, NULL)`, which takes away the function of `sys.setprofile` of this thread and can fail (an audit hook), and `sys.unraisablehook` with 'Exception ignored while destroying _lsprof profiler' and the exception -/
structure Gone (ω : Type) where
  setProfile : ω → Option Exc × ω
  unraisable : Exc → ω → ω
/-- `profiler_dealloc`, :980-1002. The object is gone afterwards; what is left is the outside. -/
def dealloc {ω : Type} (W : World ω) (G : Gone ω) (p : Prof) (w : ω) : ω :=
  let w := if p.flags.enabled then (match G.setProfile w with | (some e, w) => G.unraisable e w | (none, w) => w) else w
  let r := flush W p.stack.length { p with timer := none } w
  let _ := clear r.1
  r.2
/-- `n` readings of the clock -/
inductive Readings {ω : Type} (W : World ω) : Nat → ω → ω → Prop where
  | none (w) : Readings W 0 w w
  | one (n w t v u) : W.clock w = (t, v) → Readings W n v u → Readings W (n + 1) w u
abbrev GoneFn := ∀ {ω : Type}, World ω → Gone ω → Prof → ω → ω
/-- Of an enabled profiler the profile function of the thread is taken away first, and an exception of that goes to the hook. Then the clock is read once for each context that is left: never the timer, whatever the profiler had. -/
def GoneLaw (f : GoneFn) : Prop := ∀ (ω : Type) (W : World ω) (G : Gone ω) (p : Prof) w, ∃ u, Readings W p.stack.length u (f W G p w) ∧
  (p.flags.enabled = false → u = w) ∧ (p.flags.enabled = true → ∀ x v, G.setProfile w = (x, v) → (x = none → u = v) ∧ ∀ e, x = some e → u = G.unraisable e v)
theorem flushed_clock {ω : Type} {W : World ω} {p w q v} (h : Flushed W p w q v) (ht : p.timer = none) : Readings W p.stack.length w v := by
  induction h with
  | done p w h => rw [h]; exact .none w
  | next p w c rest t r v q p' v' hs hc st _ ih =>
    have e := (timer_law ω W p w).1 ht _ _ rfl
    rw [hc] at e; cases e
    have hl := stopped_len st
    have := st
    obtain ⟨_, _, _, _, ⟨_, _, a, _⟩, _⟩ := this
    rw [hs, List.length_cons, ← hl]
    exact .one _ w _ _ _ rfl (ih (a.trans ht))
theorem gone_law : GoneLaw @dealloc := by
  intro ω W G p w
  let u := if p.flags.enabled then (match G.setProfile w with | (some e, w) => G.unraisable e w | (none, w) => w) else w
  refine ⟨u, ?_, fun h => ?_, fun h x v e => ⟨fun hx => ?_, fun e' hx => ?_⟩⟩
  · obtain ⟨q, v, a, b, -⟩ := flush_law ω W { p with timer := none } u
    have : dealloc W G p w = v := by show (flush W p.stack.length { p with timer := none } u).2 = v; rw [show flush W p.stack.length { p with timer := none } u = (q, v) from a]
    rw [this]; exact flushed_clock (p := { p with timer := none }) b rfl
  · show (if _ then _ else _) = _; rw [h]; rfl
  · show (if _ then _ else _) = _; rw [h, e, hx]; rfl
  · show (if _ then _ else _) = _; rw [h, e, hx]; rfl

def GL (bad : Bool := false) : Gone Lg := ⟨fun w => (if bad then some (.ext 3) else none, w.say 0 (tx "setprofile")), fun _ w => w.say 0 (tx "destroying")⟩
theorem readings_log {bad n w v} (h : Readings (WL bad) n w v) : v.log = w.log ++ List.replicate n (0, tx "clock") := by
  induction h with
  | none => simp
  | one n w t v u h _ ih =>
    have : v = (w.next.2.say 0 (tx "clock")) := (congrArg Prod.snd h).symm
    have next (w : Lg) : w.next.2.log = w.log := by unfold Lg.next; split <;> rfl
    rw [ih, this]; simp only [Lg.say, next, List.replicate_succ, List.append_assoc]; rfl
theorem gone_no {f : GoneFn} (h : GoneLaw @f) (bad p) : (f (WL) (GL bad) p {}).log = (dealloc (WL) (GL bad) p {}).log := by
  obtain ⟨u, a, b, c⟩ := h Lg (WL) (GL bad) p {}
  obtain ⟨u', a', b', c'⟩ := gone_law Lg (WL) (GL bad) p {}
  have : u = u' := by
    cases e : p.flags.enabled with
    | false => rw [b e, b' e]
    | true =>
      have x := c e _ _ rfl; have y := c' e _ _ rfl
      cases bad with
      | false => rw [x.1 rfl, y.1 rfl]
      | true => rw [x.2 _ rfl, y.2 _ rfl]
  subst this; rw [readings_log a, readings_log a']
/-- The timer is still there while the contexts end. -/
def wGo1 : GoneFn := fun W G p w => (flush W p.stack.length p (dealloc W G { p with stack := [] } w)).2
/-- The profile function is taken away for every profiler. -/
def wGo2 : GoneFn := fun W G p w => dealloc W G { p with flags := { p.flags with enabled := true } } w
/-- An exception is not reported. -/
def wGo3 : GoneFn := fun W G p w => dealloc W { G with unraisable := fun _ w => w } p w
/-- The contexts are dropped without an end. -/
def wGo4 : GoneFn := fun W G p w => dealloc W G { p with stack := [] } w
/-- The profile function of the thread is left alone. -/
def wGo5 : GoneFn := fun W G p w => dealloc W G { p with flags := { p.flags with enabled := false } } w
theorem wGo1_no : ¬GoneLaw @wGo1 := fun h => absurd (gone_no h false pe) (by decide +kernel)
theorem wGo2_no : ¬GoneLaw @wGo2 := fun h => absurd (gone_no h false (pr 1 1)) (by decide +kernel)
theorem wGo3_no : ¬GoneLaw @wGo3 := fun h => absurd (gone_no h true pe) (by decide +kernel)
theorem wGo4_no : ¬GoneLaw @wGo4 := fun h => absurd (gone_no h false pe) (by decide +kernel)
theorem wGo5_no : ¬GoneLaw @wGo5 := fun h => absurd (gone_no h false pe) (by decide +kernel)

/-! ### The module -/

/-- What a type is made from: a `PyType_Spec` with its name, doc and methods and whether it can be a base, has GC, and is immutable; a `PyStructSequence_Desc` with its name, its fields with their docs and how many of them are in the sequence -/
inductive TypeSpec where
  | spec (name doc : Txt) (methods : List Txt) (base gc immutable : Bool)
  | seq (name : Txt) (doc : Option Txt) (fields : List (Txt × Txt)) (n : Nat)
  deriving DecidableEq, Repr
/-- `_lsprof_state`, :78-82: three types, NULL in a new module -/
structure State where
  profiler : Option Nat := none
  entry : Option Nat := none
  subentry : Option Nat := none
  deriving DecidableEq, Repr
/-- A module: its state, and what is not looked at here, as a number -/
structure Module where
  state : State := {}
  rest : Nat := 0
  deriving DecidableEq, Repr
/-- `_lsprof_get_state`, :84-89 -/
def getState (m : Module) : State × Module := (m.state, m)
/-- Making a type (`PyType_FromModuleAndSpec`, `PyStructSequence_NewType`), and `PyModule_AddType` -/
structure Types (ω : Type) where
  make : TypeSpec → ω → R Nat × ω
  add : Nat → ω → Option Exc × ω
/-- `_lsprof_profiler_type_spec`, :1061-1083, with the table of methods, :1052-1059 -/
def profilerSpec : TypeSpec := .spec (tx "_lsprof.Profiler")
  (tx "Profiler(timer=None, timeunit=0.0, subcalls=True, builtins=True)\n--\n\nBuild a profiler object using the specified timer function.\n\nThe default timer is a fast built-in one based on real time.\nFor custom timer functions returning integers, 'timeunit' can\nbe a float specifying a scale (that is, how long each integer unit\nis, in seconds).")
  [tx "getstats", tx "enable", tx "disable", tx "clear", tx "_pystart_callback", tx "_pythrow_callback", tx "_pyreturn_callback", tx "_ccall_callback", tx "_creturn_callback"] true true true
/-- `profiler_entry_desc`, :446-470 -/
def entrySpec : TypeSpec := .seq (tx "_lsprof.profiler_entry") none
  [(tx "code", tx "code object or built-in function name"), (tx "callcount", tx "how many times this was called"), (tx "reccallcount", tx "how many times called recursively"),
   (tx "totaltime", tx "total time in this entry"), (tx "inlinetime", tx "inline time in this entry (not in subcalls)"), (tx "calls", tx "details of the calls")] 6
/-- `profiler_subentry_desc`, :456-477 -/
def subentrySpec : TypeSpec := .seq (tx "_lsprof.profiler_subentry") none
  [(tx "code", tx "called code object or built-in function name"), (tx "callcount", tx "how many times this is called"), (tx "reccallcount", tx "how many times this is called recursively"),
   (tx "totaltime", tx "total time spent in this call"), (tx "inlinetime", tx "inline time (not in further subcalls)")] 5
/-- `_lsprof_exec`, :1112-1143 -/
def exec {ω : Type} (T : Types ω) (m : Module) (w : ω) : R Unit × Module × ω :=
  match T.make profilerSpec w with
  | (.error e, w) => (.error e, { m with state := { m.state with profiler := none } }, w)
  | (.ok t, w) =>
    let m := { m with state := { m.state with profiler := some t } }
    match T.add t w with
    | (some e, w) => (.error e, m, w)
    | (none, w) => match T.make entrySpec w with
      | (.error e, w) => (.error e, { m with state := { m.state with entry := none } }, w)
      | (.ok t, w) =>
        let m := { m with state := { m.state with entry := some t } }
        match T.add t w with
        | (some e, w) => (.error e, m, w)
        | (none, w) => match T.make subentrySpec w with
          | (.error e, w) => (.error e, { m with state := { m.state with subentry := none } }, w)
          | (.ok t, w) =>
            let m := { m with state := { m.state with subentry := some t } }
            match T.add t w with
            | (some e, w) => (.error e, m, w)
            | (none, w) => (.ok (), m, w)
/-- The types of `l` are made and added one after the other, up to the first exception; `ts` are the types that were made. -/
inductive Made {ω : Type} (T : Types ω) : List TypeSpec → ω → List Nat → Option Exc → ω → Prop where
  | done (w) : Made T [] w [] none w
  | noType (s l w e v) : T.make s w = (.error e, v) → Made T (s :: l) w [] (some e) v
  | notAdded (s l w t v e u) : T.make s w = (.ok t, v) → T.add t v = (some e, u) → Made T (s :: l) w [t] (some e) u
  | next (s l w t v u ts x y) : T.make s w = (.ok t, v) → T.add t v = (none, u) → Made T l u ts x y → Made T (s :: l) w (t :: ts) x y
abbrev ExecFn := ∀ {ω : Type}, Types ω → Module → ω → R Unit × Module × ω
def three : List TypeSpec := [profilerSpec, entrySpec, subentrySpec]
/-- For a new module: the three types, in this order, each in its field as soon as it is made. -/
def ExecLaw (f : ExecFn) : Prop := ∀ (ω : Type) (T : Types ω) (rest : Nat) w, ∃ ts x v, Made T three w ts x v ∧
  f T { rest := rest } w = ((match x with | none => .ok () | some e => .error e), { rest := rest, state := { profiler := ts[0]?, entry := ts[1]?, subentry := ts[2]? } }, v)
theorem exec_law : ExecLaw @exec := by
  intro ω T rest w
  unfold exec three
  rcases h1 : T.make profilerSpec w with ⟨e | t1, v1⟩
  · exact ⟨_, _, _, .noType _ _ _ _ _ h1, rfl⟩
  rcases a1 : T.add t1 v1 with ⟨_ | e, u1⟩
  case ok.some => exact ⟨_, _, _, .notAdded _ _ _ _ _ _ _ h1 a1, by simp only [a1]; rfl⟩
  rcases h2 : T.make entrySpec u1 with ⟨e | t2, v2⟩
  · exact ⟨_, _, _, .next _ _ _ _ _ _ _ _ _ h1 a1 (.noType _ _ _ _ _ h2), by simp only [a1, h2]; rfl⟩
  rcases a2 : T.add t2 v2 with ⟨_ | e, u2⟩
  case ok.some => exact ⟨_, _, _, .next _ _ _ _ _ _ _ _ _ h1 a1 (.notAdded _ _ _ _ _ _ _ h2 a2), by simp only [a1, h2, a2]; rfl⟩
  rcases h3 : T.make subentrySpec u2 with ⟨e | t3, v3⟩
  · exact ⟨_, _, _, .next _ _ _ _ _ _ _ _ _ h1 a1 (.next _ _ _ _ _ _ _ _ _ h2 a2 (.noType _ _ _ _ _ h3)), by simp only [a1, h2, a2, h3]; rfl⟩
  rcases a3 : T.add t3 v3 with ⟨_ | e, u3⟩
  · exact ⟨_, _, _, .next _ _ _ _ _ _ _ _ _ h1 a1 (.next _ _ _ _ _ _ _ _ _ h2 a2 (.next _ _ _ _ _ _ _ _ _ h3 a3 (.done _))), by simp only [a1, h2, a2, h3, a3]; rfl⟩
  · exact ⟨_, _, _, .next _ _ _ _ _ _ _ _ _ h1 a1 (.next _ _ _ _ _ _ _ _ _ h2 a2 (.notAdded _ _ _ _ _ _ _ h3 a3)), by simp only [a1, h2, a2, h3, a3]; rfl⟩
/-- `_lsprof_get_state` gives the state of the module, and the module stays as it is. -/
def StateLaw (f : Module → State × Module) : Prop := ∀ s n, f { state := s, rest := n } = (s, { state := s, rest := n })
theorem state_law : StateLaw getState := fun _ _ => rfl

/-- A slot of a module definition -/
inductive Slot where
  | abi | exec (f : Txt) | multipleInterpreters (v : Txt) | gil (v : Txt)
  deriving DecidableEq, Repr
structure ModDef where
  name : Txt
  doc : Txt
  methods : List Txt
  slots : List Slot
  deriving DecidableEq, Repr
/-- `PyInit__lsprof`, :1166-1169, with `_lsprofslots` and `_lsprofmodule`, :1145-1164: the definition itself, for a module made in several steps -/
def pyInit : ModDef := { name := tx "_lsprof", doc := tx "Fast profiler", methods := [], slots := [.abi, .exec (tx "_lsprof_exec"), .multipleInterpreters (tx "Py_MOD_PER_INTERPRETER_GIL_SUPPORTED"), .gil (tx "Py_MOD_GIL_NOT_USED")] }
def InitDefLaw (d : ModDef) : Prop := d.name = tx "_lsprof" ∧ d.doc = tx "Fast profiler" ∧ d.methods = [] ∧
  d.slots = [.abi, .exec (tx "_lsprof_exec"), .multipleInterpreters (tx "Py_MOD_PER_INTERPRETER_GIL_SUPPORTED"), .gil (tx "Py_MOD_GIL_NOT_USED")]
theorem initDef_law : InitDefLaw pyInit := ⟨rfl, rfl, rfl, rfl⟩

/-- Types are numbered as they are made; the names of what was made and added are written down; the step `bad` raises. -/
def TL (bad : Option Nat := none) : Types (List Txt) where
  make s w := if bad = some w.length then (.error (.ext 1), w) else (.ok (w.length + 10), w ++ [match s with | .spec n .. => n | .seq n .. => n])
  add t w := if bad = some w.length then (some (.ext 2), w) else (none, w ++ [[t]])
theorem made_one {ω : Type} {T : Types ω} {l w ts x v ts' x' v'} (h : Made T l w ts x v) (h' : Made T l w ts' x' v') : ts = ts' ∧ x = x' ∧ v = v' := by
  induction h generalizing ts' with
  | done => cases h'; exact ⟨rfl, rfl, rfl⟩
  | noType s l w e v a => cases h' <;> rename_i b <;> (try rename_i b' ) <;> simp_all
  | notAdded s l w t v e u a b => cases h' <;> simp_all
  | next s l w t v u ts x y a b _ ih =>
    cases h' with
    | noType _ _ _ _ _ c => rw [a] at c; cases c
    | notAdded _ _ _ _ _ _ _ c d => rw [a] at c; cases c; rw [b] at d; cases d
    | next _ _ _ _ _ _ _ _ _ c d g => rw [a] at c; cases c; rw [b] at d; cases d; obtain ⟨x, y, z⟩ := ih g; exact ⟨by rw [x], y, z⟩
theorem exec_no {f : ExecFn} (h : ExecLaw @f) (bad) : f (TL bad) {} [] = exec (TL bad) {} [] := by
  obtain ⟨ts, x, v, a, b⟩ := h _ (TL bad) 0 []
  obtain ⟨ts', x', v', a', b'⟩ := exec_law _ (TL bad) 0 []
  obtain ⟨rfl, rfl, rfl⟩ := made_one a a'
  exact b.trans b'.symm
/-- The two sequence types are exchanged in the state. -/
def wEx1 : ExecFn := fun T m w => let r := exec T m w; (r.1, { r.2.1 with state := { r.2.1.state with entry := r.2.1.state.subentry, subentry := r.2.1.state.entry } }, r.2.2)
/-- An exception of adding a type is dropped. -/
def wEx2 : ExecFn := fun T m w => exec { T with add := fun t w => (none, (T.add t w).2) } m w
/-- The types are not added to the module. -/
def wEx3 : ExecFn := fun T m w => exec { T with add := fun _ w => (none, w) } m w
/-- `calls` is not in the sequence. -/
def wEx4 : ExecFn := fun T m w => exec { T with make := fun s => T.make (match s with | .seq n d f 6 => .seq n d f 5 | s => s) } m w
theorem wEx1_no : ¬ExecLaw @wEx1 := fun h => absurd (exec_no h none) (by decide +kernel)
theorem wEx2_no : ¬ExecLaw @wEx2 := fun h => absurd (exec_no h (some 3)) (by decide +kernel)
theorem wEx3_no : ¬ExecLaw @wEx3 := fun h => absurd (exec_no h none) (by decide +kernel)
theorem wEx4_no : ¬ExecLaw @wEx4 := fun h => by
  let T : Types (List TypeSpec) := ⟨fun s w => (.ok 0, w ++ [s]), fun _ w => (none, w)⟩
  obtain ⟨ts, x, v, a, b⟩ := h _ T 0 []
  obtain ⟨ts', x', v', a', b'⟩ := exec_law _ T 0 []
  obtain ⟨rfl, rfl, rfl⟩ := made_one a a'
  have := congrArg (fun r => r.2.2) (b.trans b'.symm)
  revert this; decide +kernel
def wSt1 (m : Module) : State × Module := ({}, m)
def wSt2 (m : Module) : State × Module := (m.state, { m with state := {} })
def wSt3 (m : Module) : State × Module := ({ m.state with subentry := m.state.entry }, m)
theorem wSt1_no : ¬StateLaw wSt1 := fun h => absurd (h { entry := some 1 } 0) (by decide)
theorem wSt2_no : ¬StateLaw wSt2 := fun h => absurd (h { entry := some 1 } 0) (by decide)
theorem wSt3_no : ¬StateLaw wSt3 := fun h => absurd (h { entry := some 1 } 0) (by decide)
def wId1 : ModDef := { pyInit with slots := pyInit.slots.filter fun s => s ≠ .exec (tx "_lsprof_exec") }
def wId2 : ModDef := { pyInit with slots := pyInit.slots.map fun s => match s with | .gil _ => .gil (tx "Py_MOD_GIL_USED") | s => s }
def wId3 : ModDef := { pyInit with name := tx "lsprof" }
theorem wId1_no : ¬InitDefLaw wId1 := by unfold InitDefLaw; decide +kernel
theorem wId2_no : ¬InitDefLaw wId2 := by unfold InitDefLaw; decide +kernel
theorem wId3_no : ¬InitDefLaw wId3 := by unfold InitDefLaw; decide +kernel
end PyLean.CoreLibs.LsprofMod

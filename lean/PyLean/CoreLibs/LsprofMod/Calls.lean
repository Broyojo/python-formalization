import PyLean.CoreLibs.LsprofMod.Laws
import PyLean.CoreLibs.TraceMod.Init

/-! The laws of the callbacks, of getstats and of enable, disable, clear and the constructor. -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.LsprofMod
open PyLean.Binary64 PyLean.CoreLibs.PstatsMod
open PyLean.CoreLibs.TraceMod (Steps steps_fun)

/-! ### Builtins -/

/-- The text of a builtin. With a `self`: the repr of what the type of it has under the name, if there is such a thing and its repr does not raise. Else the name, with the module in front: for a builtin without `self` a module that is a str or a module object with a name, unless it is 'builtins'; with `self` only a str. -/
def DescribeLaw (f : CFn → Txt) : Prop := ∀ c : CFn,
  (∀ r, c.self = some (some (.ok r)) → f c = r) ∧
  (c.self ≠ none → (∀ r, c.self ≠ some (some (.ok r))) → (∀ m, c.module = .str m → f c = [tx "<built-in method ", m, tx ".", c.name, tx ">"].flatten) ∧ ((∀ m, c.module ≠ .str m) → f c = [tx "<built-in method ", c.name, tx ">"].flatten)) ∧
  (c.self = none → (∀ m, c.module = .str m ∨ c.module = .module (.ok m) → (m ≠ tx "builtins" → f c = [tx "<", m, tx ".", c.name, tx ">"].flatten) ∧ (m = tx "builtins" → f c = [tx "<", c.name, tx ">"].flatten)) ∧
    ((∀ m, c.module ≠ .str m ∧ c.module ≠ .module (.ok m)) → f c = [tx "<", c.name, tx ">"].flatten))
/-- Which builtin a call is of: the called object; for a method descriptor what binding it to the first argument gives, if there is an argument; else none. -/
def CfuncLaw (f : Callable → Nat → Option Nat → Option CFn) : Prop := ∀ a m, (∀ c, f (.cfunc c) a m = some c) ∧ (∀ b, f (.descr b) a (some a) = none ∧ (m ≠ some a → f (.descr b) a m = b)) ∧ f .other a m = none
theorem describe_law : DescribeLaw describe := by
  intro ⟨ml, name, self, module⟩
  refine ⟨fun r h => ?_, fun h h' => ⟨fun m hm => ?_, fun hm => ?_⟩, fun h => ⟨fun m hm => ⟨fun hb => ?_, fun hb => ?_⟩, fun hm => ?_⟩⟩
  · cases h; rfl
  · cases hm
    rcases self with _ | _ | _ | r
    · exact absurd rfl h
    · simp [describe, tx]
    · simp [describe, tx]
    · exact absurd rfl (h' r)
  · rcases self with _ | _ | _ | r
    · exact absurd rfl h
    · cases module <;> first | exact absurd rfl (hm _) | simp [describe, tx]
    · cases module <;> first | exact absurd rfl (hm _) | simp [describe, tx]
    · exact absurd rfl (h' r)
  · cases h; rcases hm with hm | hm <;> cases hm <;> (unfold describe; dsimp only; rw [if_pos hb]; simp [tx])
  · cases h; rcases hm with hm | hm <;> cases hm <;> (unfold describe; dsimp only; rw [if_neg (by simpa using hb)]; simp [tx])
  · cases h
    rcases module with _ | m | ⟨_ | m⟩ | _
    · simp [describe, tx]
    · exact absurd rfl (hm m).1
    · simp [describe, tx]
    · exact absurd rfl (hm m).2
    · simp [describe, tx]
theorem cfunc_law : CfuncLaw getCfunc := by
  intro a m
  refine ⟨fun _ => rfl, fun b => ⟨by simp [getCfunc], fun h => ?_⟩, rfl⟩
  unfold getCfunc; dsimp only; rw [if_neg (Ne.symm h)]
structure Callbacks where
  start : ∀ {ω : Type}, World ω → Prof → Nat → ω → R Unit × Prof × ω := @pyStart
  throw : ∀ {ω : Type}, World ω → Prof → Nat → ω → R Unit × Prof × ω := @pyThrow
  ret : ∀ {ω : Type}, World ω → Prof → Nat → ω → R Unit × Prof × ω := @pyReturn
  ccall : ∀ {ω : Type}, World ω → Prof → Callable → Nat → ω → R Unit × Prof × ω := @cCall
  creturn : ∀ {ω : Type}, World ω → Prof → Callable → Nat → ω → R Unit × Prof × ω := @cReturn
/-- All callbacks give None. A builtin is recorded under its method definition with its text, and only if builtins are recorded and the call is of a builtin. -/
def CallbacksLaw (C : Callbacks) : Prop := ∀ (ω : Type) (W : World ω) (p : Prof) (w : ω),
  (∀ k q v, enter W p k (.code k) w = (q, v) → C.start W p k w = (.ok (), q, v)) ∧ (∀ k q v, enter W p k (.code k) w = (q, v) → C.throw W p k w = (.ok (), q, v)) ∧ (∀ k q v, leave W p k w = (q, v) → C.ret W p k w = (.ok (), q, v)) ∧
  ∀ c a, (p.flags.builtins = false ∨ getCfunc c a p.missing = none → C.ccall W p c a w = (.ok (), p, w) ∧ C.creturn W p c a w = (.ok (), p, w)) ∧
    ∀ f, p.flags.builtins = true → getCfunc c a p.missing = some f → (∀ q v, enter W p f.ml (.text (describe f)) w = (q, v) → C.ccall W p c a w = (.ok (), q, v)) ∧ (∀ q v, leave W p f.ml w = (q, v) → C.creturn W p c a w = (.ok (), q, v))
theorem callbacks_law : CallbacksLaw {} := by
  intro ω W p w
  refine ⟨fun k q v h => by simp only [pyStart, h], fun k q v h => by simp only [pyThrow, h], fun k q v h => by simp only [pyReturn, h], fun c a => ⟨fun h => ?_, fun f hb hf => ⟨fun q v h => by simp only [cCall, hb, hf, h, if_true], fun q v h => by simp only [cReturn, hb, hf, h, if_true]⟩⟩⟩
  rcases h with h | h
  · constructor
    · show cCall W p c a w = _; unfold cCall; rw [h]; rfl
    · show cReturn W p c a w = _; unfold cReturn; rw [h]; rfl
  · constructor
    · show cCall W p c a w = _; unfold cCall; rw [h]; split <;> rfl
    · show cReturn W p c a w = _; unfold cReturn; rw [h]; split <;> rfl

/-! ### getstats -/

/-- Every sub-entry is of a function that has an entry. -/
def Rooted (p : Prof) : Prop := ∀ x ∈ p.entries, ∀ y ∈ x.2.calls, ∃ e, p.entries.get y.1 = some e
/-- The seconds of a time: `factor * time` as a product of floats -/
def Times (factor : F64) (tt : Int) (x : F64) : Prop := x = F64.mul factor (F64.ofRat (tt : Rat))
/-- A row for each item of `l`, in order -/
inductive Rows {A B : Type} (P : A → B → Prop) : List A → List B → Prop where
  | nil : Rows P [] []
  | cons (a b l r) : P a b → Rows P l r → Rows P (a :: l) (b :: r)
def SubRow (p : Prof) (factor : F64) (y : Nat × Sub) (s : SubStat) : Prop := (∃ e, p.entries.get y.1 = some e ∧ s.user = e.user) ∧ s.count = y.2.count ∧ s.recs = y.2.recs ∧ Times factor y.2.tt s.total ∧ Times factor y.2.it s.inline
def Row (p : Prof) (factor : F64) (x : Nat × Entry) (s : Stat) : Prop := s.user = x.2.user ∧ s.count = x.2.count ∧ s.recs = x.2.recs ∧ Times factor x.2.tt s.total ∧ Times factor x.2.it s.inline ∧
  (x.2.calls = [] → s.calls = none) ∧ (x.2.calls ≠ [] → ∃ l, s.calls = some l ∧ Rows (SubRow p factor) x.2.calls l)
/-- A MemoryError that was kept is raised once. Else a row for each entry with a call that has ended; the calls are None if none was recorded. The factor is the time unit; without a timer, or with a unit of 0, it is the float 1/1000000000. -/
def StatsLaw (f : Prof → R (List Stat) × Prof) : Prop := ∀ p, Rooted p →
  (p.flags.nomem = true → f p = (.error (.raised (tx "MemoryError") (tx "memory was exhausted while profiling")), { p with flags := { p.flags with nomem := false } })) ∧
  (p.flags.nomem = false → ∃ l factor, f p = (.ok l, p) ∧ (p.timer = none ∨ p.unit.isZero = true → factor = F64.div (F64.ofRat 1) (F64.ofRat 1000000000)) ∧ (p.timer ≠ none → p.unit.isZero = false → factor = p.unit) ∧
    Rows (Row p factor) (p.entries.filter fun x => x.2.count ≠ 0) l)
def PendingLaw (f : Prof → R Unit × Prof) : Prop := ∀ p, (p.flags.nomem = true → f p = (.error (.raised (tx "MemoryError") (tx "memory was exhausted while profiling")), { p with flags := { p.flags with nomem := false } })) ∧
  (p.flags.nomem = false → f p = (.ok (), p))
theorem pending_law : PendingLaw pending := fun p => ⟨fun h => by simp only [pending, h, if_true], fun h => by simp [pending, h]⟩
theorem subRows (p : Prof) (factor : F64) (l : List (Nat × Sub)) (h : ∀ y ∈ l, ∃ e, p.entries.get y.1 = some e) : Rows (SubRow p factor) l (l.flatMap (subStat p factor)) := by
  induction l with
  | nil => exact .nil
  | cons y l ih =>
    obtain ⟨e, he⟩ := h y (.head _)
    have : subStat p factor y = [⟨e.user, y.2.count, y.2.recs, F64.mul factor (F64.ofInt y.2.tt), F64.mul factor (F64.ofInt y.2.it)⟩] := by simp only [subStat, he]
    rw [List.flatMap_cons, this]
    exact .cons _ _ _ _ ⟨⟨e, he, rfl⟩, rfl, rfl, rfl, rfl⟩ (ih fun z hz => h z (.tail _ hz))
theorem stats_law : StatsLaw getstats := by
  intro p hr
  refine ⟨fun h => by simp only [getstats, (pending_law p).1 h], fun h => ⟨p.entries.flatMap fun x => entryStat p (factorOf p) x.2, factorOf p, by simp only [getstats, (pending_law p).2 h], fun c => ?_, fun c d => ?_, ?_⟩⟩
  · unfold factorOf; rw [if_pos c]; rfl
  · unfold factorOf; rw [if_neg (by simp [c, d])]
  · suffices ∀ l : List (Nat × Entry), (∀ x ∈ l, x ∈ p.entries) → Rows (Row p (factorOf p)) (l.filter fun x => x.2.count ≠ 0) (l.flatMap fun x => entryStat p (factorOf p) x.2) from this p.entries fun _ h => h
    intro l
    induction l with
    | nil => intro _; exact .nil
    | cons x l ih =>
      intro hl
      have := ih fun y hy => hl y (.tail _ hy)
      rw [List.flatMap_cons, List.filter_cons]
      by_cases c : x.2.count = 0
      · have z : entryStat p (factorOf p) x.2 = [] := by unfold entryStat; rw [if_pos c]
        rw [z, if_neg (by simpa using c)]; exact this
      · unfold entryStat; rw [if_neg c, if_pos (by simpa using c)]
        refine .cons _ _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, fun d => ?_, fun d => ⟨_, ?_, subRows p _ x.2.calls (hr x (hl x (.head _)))⟩⟩ this
        · simp [d]
        · simp [d]

/-! ### enable, disable, clear, the constructor -/

/-- The nine callbacks and the bits of their events: PY_START, PY_RESUME, PY_THROW, PY_RETURN, PY_YIELD, PY_UNWIND, CALL, C_RETURN, C_RAISE -/
def table : List (Int × Txt) := [(1, tx "_pystart_callback"), (2, tx "_pystart_callback"), (16384, tx "_pythrow_callback"), (4, tx "_pyreturn_callback"), (8, tx "_pyreturn_callback"), (8192, tx "_pyreturn_callback"),
  (16, tx "_ccall_callback"), (65536, tx "_creturn_callback"), (131072, tx "_creturn_callback")]
section
variable {ω : Type} (W : World ω)
def onSteps (tool : Int) : List (ω → Option Exc × ω) := W.monitoring :: W.mon (.use tool (tx "cProfile")) :: (table.flatMap fun e => [W.mon (.attr e.2), W.mon (.register tool e.1 (some e.2))]) ++ [W.mon (.set tool 221215)]
def offSteps (tool : Int) : List (ω → Option Exc × ω) := W.monitoring :: (table.map fun e => W.mon (.register tool e.1 none)) ++ [W.mon (.set tool 0), W.mon (.free tool)]
end
abbrev EnableFn := ∀ {ω : Type}, World ω → Prof → Bool → Bool → ω → R Unit × Prof × ω
/-- The two switches are set first. Then sys.monitoring is asked for the tool, the nine callbacks and the events, up to the first exception; only after all of them the profiler counts as enabled. -/
def EnableLaw (f : EnableFn) : Prop := ∀ (ω : Type) (W : World ω) (p : Prof) s b w, let q := { p with flags := { p.flags with subcalls := s, builtins := b } }
  ∀ x v, Steps (onSteps W p.tool) w x v → (∀ e, x = some e → f W p s b w = (.error e, q, v)) ∧ (x = none → f W p s b w = (.ok (), { q with flags := { q.flags with enabled := true } }, v))
abbrev DisableFn := ∀ {ω : Type}, World ω → Prof → ω → R Unit × Prof × ω
def busy (t : String) : Exc := .raised (tx "RuntimeError") (tx t)
/-- Refused while the timer runs. If the profiler is not enabled only a kept MemoryError is raised. Else sys.monitoring forgets the callbacks, the events and the tool, up to the first exception, which leaves the profiler enabled; then the contexts that are left end, and a kept MemoryError is raised. -/
def DisableLaw (f : DisableFn) : Prop := ∀ (ω : Type) (W : World ω) (p : Prof) w, (p.active ≠ 0 → f W p w = (.error (busy "cannot disable profiler in external timer"), p, w)) ∧
  (p.active = 0 → (p.flags.enabled = false → ∀ r q, pending p = (r, q) → f W p w = (r, q, w)) ∧
    (p.flags.enabled = true → ∀ x v, Steps (offSteps W p.tool) w x v → (∀ e, x = some e → f W p w = (.error e, p, v)) ∧
      (x = none → ∃ q u, flush W p.stack.length { p with flags := { p.flags with enabled := false } } v = (q, u) ∧ ∀ r q', pending q = (r, q') → f W p w = (r, q', u))))
def ClearLaw (f : Prof → R Unit × Prof) : Prop := ∀ p, (p.active ≠ 0 → f p = (.error (busy "cannot clear profiler in external timer"), p)) ∧ (p.active = 0 → ∃ q, f p = (.ok (), q) ∧ q.entries = [] ∧ q.stack = [] ∧ SameElse p q)
abbrev InitFn := ∀ {ω : Type}, World ω → Prof → Option Nat → F64 → Bool → Bool → ω → R Unit × Prof × ω
/-- Refused while the timer runs. Else the switches, the timer, its unit and the tool (2, the profiler's) are set; then `sys.monitoring.MISSING` is looked up, and an exception of that goes out. Entries, contexts and whether it is enabled stay, also in a second call. -/
def InitLaw (f : InitFn) : Prop := ∀ (ω : Type) (W : World ω) (p : Prof) t u s b w, (p.active ≠ 0 → f W p t u s b w = (.error (busy "cannot initialize profiler in external timer"), p, w)) ∧
  (p.active = 0 → let q : Prof := ⟨p.entries, p.stack, ⟨s, b, p.flags.enabled, p.flags.nomem⟩, 0, t, u, 2, p.missing⟩
    (∀ e v, W.monitoring w = (some e, v) → f W p t u s b w = (.error e, q, v)) ∧
    ∀ v, W.monitoring w = (none, v) → (∀ e z, W.missing v = (.error e, z) → f W p t u s b w = (.error e, { q with missing := none }, z)) ∧ (∀ m z, W.missing v = (.ok m, z) → f W p t u s b w = (.ok (), { q with missing := some m }, z)))
/-- `Profiler()`: no timer, unit 0.0, both switches on; `enable()`: both on -/
def DefaultsLaw (f : InitFn) (g : EnableFn) : Prop := ∀ (ω : Type) (W : World ω) (p : Prof) w, (init W p (w := w) = f W p none (F64.zero false) true true w) ∧ enable W p (w := w) = g W p true true w
def SwitchLaw (f g : Prof → Int → Prof) : Prop := ∀ p n, (n = 0 → f p n = { p with flags := { p.flags with subcalls := false } } ∧ g p n = { p with flags := { p.flags with builtins := false } }) ∧
  (0 < n → f p n = { p with flags := { p.flags with subcalls := true } } ∧ g p n = { p with flags := { p.flags with builtins := true } }) ∧ (n < 0 → f p n = p ∧ g p n = p)
theorem switch_law : SwitchLaw setSubcalls setBuiltins := by
  intro p n
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> unfold setSubcalls setBuiltins
  · rw [if_pos h, if_pos h]; exact ⟨rfl, rfl⟩
  · rw [if_neg (by omega), if_pos h, if_neg (by omega), if_pos h]; exact ⟨rfl, rfl⟩
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact ⟨rfl, rfl⟩
theorem switches (p : Prof) (s b : Bool) : setBuiltins (setSubcalls p (b01 s)) (b01 b) = { p with flags := { p.flags with subcalls := s, builtins := b } } := by cases s <;> cases b <;> rfl

section
variable {ω : Type} (W : World ω)
/-- The events and names as the table of the law has them -/
def asTable (l : List (Nat × Txt)) : List (Int × Txt) := l.map fun e => (((1 <<< e.1 : Nat) : Int), e.2)
theorem table_eq : asTable callbacks = table := by decide
theorem bits (l : List (Nat × Txt)) : ∀ (all : Nat) (w x v) (tool : Int) (rest : List (ω → Option Exc × ω)), Steps (((asTable l).flatMap fun e => [W.mon (.attr e.2), W.mon (.register tool e.1 (some e.2))]) ++ rest) w x v →
    (∃ e, x = some e ∧ registerAll W tool l all w = (.error e, v)) ∨ ∃ u, registerAll W tool l all w = (.ok (l.foldl (fun a e => a ||| (1 <<< e.1)) all), u) ∧ Steps rest u x v := by
  induction l with
  | nil => intro all w x v tool rest h; exact .inr ⟨w, rfl, h⟩
  | cons e l ih =>
    intro all w x v tool rest h
    cases h with
    | stop _ _ _ e' _ a => exact .inl ⟨e', rfl, by simp only [registerAll]; rw [a]⟩
    | next _ _ _ u _ _ a h =>
      cases h with
      | stop _ _ _ e' _ b => exact .inl ⟨e', rfl, by simp only [registerAll]; rw [a]; dsimp only; rw [b]⟩
      | next _ _ _ z _ _ b h =>
        have key : registerAll W tool (e :: l) all w = registerAll W tool l (all ||| (1 <<< e.1)) z := by simp only [registerAll]; rw [a]; dsimp only; rw [b]
        rw [key]; exact ih _ z x v tool rest h
theorem unbits (l : List (Nat × Txt)) : ∀ (w x v) (tool : Int) (rest : List (ω → Option Exc × ω)), Steps (((asTable l).map fun e => W.mon (.register tool e.1 none)) ++ rest) w x v →
    (∃ e, x = some e ∧ unregisterAll W tool l w = (some e, v)) ∨ ∃ u, unregisterAll W tool l w = (none, u) ∧ Steps rest u x v := by
  induction l with
  | nil => intro w x v tool rest h; exact .inr ⟨w, rfl, h⟩
  | cons e l ih =>
    intro w x v tool rest h
    cases h with
    | stop _ _ _ e' _ a =>
      have a : W.mon (.register tool ((1 <<< e.1 : Nat) : Int) none) w = _ := a
      exact .inl ⟨e', rfl, by simp only [unregisterAll]; rw [a]⟩
    | next _ _ _ u _ _ a h =>
      have a : W.mon (.register tool ((1 <<< e.1 : Nat) : Int) none) w = _ := a
      have key : unregisterAll W tool (e :: l) w = unregisterAll W tool l u := by simp only [unregisterAll]; rw [a]
      rw [key]; exact ih u x v tool rest h
end
theorem enable_law : EnableLaw (fun W p s b w => enable W p s b w) := by
  intro ω W p s b w q x v h
  have hq : setBuiltins (setSubcalls p (b01 s)) (b01 b) = q := switches p s b
  show (∀ e, x = some e → enable W p s b w = _) ∧ (x = none → enable W p s b w = _)
  unfold enable; simp only [hq]
  have ht : q.tool = p.tool := rfl
  rw [ht]
  cases h with
  | stop _ _ _ e _ a => rw [a]; exact ⟨fun e' he => by cases he; rfl, fun he => by cases he⟩
  | next _ _ _ u _ _ a h =>
    rw [a]; dsimp only
    cases h with
    | stop _ _ _ e _ a => rw [a]; exact ⟨fun e' he => by cases he; rfl, fun he => by cases he⟩
    | next _ _ _ z _ _ a h =>
      rw [a]; dsimp only
      rw [← table_eq] at h
      rcases bits W callbacks 0 z x v p.tool _ h with ⟨e, rfl, c⟩ | ⟨y, c, d⟩
      · rw [c]; exact ⟨fun e' he => by cases he; rfl, fun he => by cases he⟩
      · rw [c]; dsimp only
        rw [show ((callbacks.foldl (fun a e => a ||| (1 <<< e.1)) 0 : Nat) : Int) = 221215 from by decide]
        cases d with
        | stop _ _ _ e _ a => rw [a]; exact ⟨fun e' he => by cases he; rfl, fun he => by cases he⟩
        | next _ _ _ z _ _ a h => rw [a]; cases h; exact ⟨fun e' he => by (cases he), fun _ => rfl⟩
theorem disable_law : DisableLaw @disable := by
  intro ω W p w
  refine ⟨fun h => by unfold disable; rw [if_pos h]; rfl, fun h => ⟨fun he r q hp => by unfold disable; rw [if_neg (by omega), he]; simp only [hp]; rfl, fun he x v hs => ?_⟩⟩
  unfold disable; rw [if_neg (by omega), if_pos he]
  cases hs with
  | stop _ _ _ e _ a => rw [a]; exact ⟨fun e' he => by cases he; rfl, fun he => by cases he⟩
  | next _ _ _ u _ _ a h =>
    rw [a]; dsimp only
    rw [← table_eq] at h
    rcases unbits W callbacks u x v p.tool _ h with ⟨e, rfl, c⟩ | ⟨y, c, d⟩
    · rw [c]; exact ⟨fun e' he => by cases he; rfl, fun he => by cases he⟩
    · rw [c]; dsimp only
      cases d with
      | stop _ _ _ e _ a => rw [a]; exact ⟨fun e' he => by cases he; rfl, fun he => by cases he⟩
      | next _ _ _ z _ _ a h =>
        rw [a]; dsimp only
        cases h with
        | stop _ _ _ e _ a => rw [a]; exact ⟨fun e' he => by cases he; rfl, fun he => by cases he⟩
        | next _ _ _ z _ _ a h =>
          cases h; rw [a]; exact ⟨fun e' he => by (cases he), fun _ => ⟨_, _, rfl, fun r q' hp => by dsimp only; rw [hp]⟩⟩
theorem clear_law : ClearLaw clear := fun p => ⟨fun h => by unfold clear; rw [if_pos h]; rfl, fun h => ⟨{ p with entries := [], stack := [] }, by unfold clear; rw [if_neg (by omega)], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
theorem init_law' : InitLaw (fun W p t u s b w => init W p t u s b w) := by
  intro ω W p t u s b w
  refine ⟨fun h => by simp only [init, if_pos h]; rfl, fun h => ?_⟩
  have hp : p = { p with active := 0 } := by rw [← h]
  refine ⟨fun e v c => ?_, fun v c => ⟨fun e z d => ?_, fun m z d => ?_⟩⟩ <;>
    (show init W p t u s b w = _; unfold init; rw [if_neg (by omega)]; simp only [switches, c]) <;> (try simp only [d]) <;> simp [h]
theorem defaults_law : DefaultsLaw (fun W p t u s b w => init W p t u s b w) (fun W p s b w => enable W p s b w) := fun _ _ _ _ => ⟨rfl, rfl⟩

/-! ### While the timer runs -/

/-- What Python code can do to the profiler while `active` is not 0 (all of its methods, and the constructor): nothing but its flags changes. So the timer and the unraisable hook are functions that change the flags only. -/
def Quiet : Prop := ∀ (ω : Type) (W : World ω) (p : Prof), p.active ≠ 0 →
  let same (q : Prof) := ∃ fl, q = { p with flags := fl }
  (∀ k w, same (pyStart W p k w).2.1 ∧ same (pyReturn W p k w).2.1) ∧ (∀ c a w, same (cCall W p c a w).2.1 ∧ same (cReturn W p c a w).2.1) ∧ same (getstats p).2 ∧ (∀ s b w, same (enable W p s b w).2.1) ∧ (∀ w, same (disable W p w).2.1) ∧
  same (clear p).2 ∧ ∀ t u s b w, same (init W p t u s b w).2.1
theorem quiet : Quiet := by
  intro ω W p h same
  have self : same p := ⟨p.flags, rfl⟩
  have en (k u w) : (enter W p k u w).1 = p := by rw [(enter_law ω W p k u w).1 h]
  have le (k w) : (leave W p k w).1 = p := by rw [(leave_law ω W p k w).1 (.inl h)]
  refine ⟨fun k w => ⟨?_, ?_⟩, fun c a w => ⟨?_, ?_⟩, ?_, fun s b w => ?_, fun w => ?_, ?_, fun t u s b w => ?_⟩
  · show same (enter W p k _ w).1; rw [en]; exact self
  · show same (leave W p k w).1; rw [le]; exact self
  · unfold cCall; split
    · split
      · show same (enter W p _ _ w).1; rw [en]; exact self
      · exact self
    · exact self
  · unfold cReturn; split
    · split
      · show same (leave W p _ w).1; rw [le]; exact self
      · exact self
    · exact self
  · unfold getstats pending
    split <;> rename_i e <;> split at e <;> cases e <;> exact ⟨_, rfl⟩
  · obtain ⟨x, v, hs⟩ := TraceMod.steps_all ω (onSteps W p.tool) w
    have := enable_law ω W p s b w x v hs
    rcases x with _ | e
    · have e : enable W p s b w = _ := this.2 rfl
      rw [e]; exact ⟨_, rfl⟩
    · have e : enable W p s b w = _ := this.1 e rfl
      rw [e]; exact ⟨_, rfl⟩
  · rw [(disable_law ω W p w).1 h]; exact self
  · rw [(clear_law p).1 h]; exact self
  · have e : init W p t u s b w = _ := (init_law' ω W p t u s b w).1 h
    rw [e]; exact self
end PyLean.CoreLibs.LsprofMod

import PyLean.CoreLibs.LsprofMod.Rooted
import PyLean.CoreLibs.LsprofMod.Wrong

/-! Wrong functions that the laws of Calls.lean refuse. -/

set_option linter.unusedVariables false
set_option synthInstance.maxSize 2000
set_option synthInstance.maxHeartbeats 200000

namespace PyLean.CoreLibs.LsprofMod
open PyLean.Binary64 PyLean.CoreLibs.PstatsMod
open PyLean.CoreLibs.TraceMod (Steps steps_fun)

/-! ### Builtins -/

def len : CFn := ⟨7, tx "len", some none, .str (tx "builtins")⟩
def app : CFn := ⟨8, tx "append", some (some (.ok (tx "R"))), .none⟩
def dumps : CFn := ⟨9, tx "f", none, .module (.ok (tx "m"))⟩
/-- Always the name only -/
def wDe1 (f : CFn) : Txt := [tx "<", f.name, tx ">"].flatten
/-- 'builtins' too is written before the name. -/
def wDe2 (f : CFn) : Txt := match f.self, f.module with | none, .str m => [tx "<", m, tx ".", f.name, tx ">"].flatten | _, _ => describe f
/-- The repr is not asked for. -/
def wDe3 (f : CFn) : Txt := match f.self with | some (some (.ok _)) => describe { f with self := some none } | _ => describe f
/-- A module object counts for nothing. -/
def wDe4 (f : CFn) : Txt := match f.module with | .module _ => describe { f with module := .other } | _ => describe f
/-- A method shows 'builtins' neither. -/
def wDe5 (f : CFn) : Txt := match f.module with | .str m => if m = tx "builtins" then describe { f with module := .none } else describe f | _ => describe f
theorem wDe1_no : ¬DescribeLaw wDe1 := fun h => absurd (((h dumps).2.2 rfl).1 (tx "m") (.inr rfl) |>.1 (by decide +kernel)) (by decide +kernel)
theorem wDe2_no : ¬DescribeLaw wDe2 := fun h => absurd (((h { len with self := none }).2.2 rfl).1 (tx "builtins") (.inl rfl) |>.2 rfl) (by decide +kernel)
theorem wDe3_no : ¬DescribeLaw wDe3 := fun h => absurd ((h app).1 _ rfl) (by decide +kernel)
theorem wDe4_no : ¬DescribeLaw wDe4 := fun h => absurd (((h dumps).2.2 rfl).1 (tx "m") (.inr rfl) |>.1 (by decide +kernel)) (by decide +kernel)
theorem wDe5_no : ¬DescribeLaw wDe5 := fun h => absurd ((((h len).2.1 (by simp [len]) (by intro r; simp [len])).1) _ rfl) (by decide +kernel)
/-- MISSING is an argument like others. -/
def wCf1 (c : Callable) (a : Nat) (m : Option Nat) : Option CFn := getCfunc c a none
/-- No method descriptors -/
def wCf2 (c : Callable) (a : Nat) (m : Option Nat) : Option CFn := match c with | .cfunc f => some f | _ => none
/-- A builtin too needs an argument. -/
def wCf3 (c : Callable) (a : Nat) (m : Option Nat) : Option CFn := if some a = m then none else getCfunc c a m
theorem wCf1_no : ¬CfuncLaw wCf1 := fun h => absurd ((h 1 (some 1)).2.1 (some app)).1 (by decide +kernel)
theorem wCf2_no : ¬CfuncLaw wCf2 := fun h => absurd (((h 1 (some 2)).2.1 (some app)).2 (by decide)) (by decide +kernel)
theorem wCf3_no : ¬CfuncLaw wCf3 := fun h => absurd ((h 1 (some 1)).1 app) (by decide +kernel)

/-! ### Callbacks -/

def pb : Prof := { pr 1 1 with flags := { subcalls := true, builtins := true }, missing := some 99 }
def cw : Lg := { times := [50, 60] }
/-- What the answer, the profiler and the outside are -/
def seen (r : R Unit × Prof × Lg) := (r.1, view r.2)
/-- Builtins without the switch -/
def wCb1 : Callbacks := { ccall := fun W p c a w => let r := cCall W { p with flags := { p.flags with builtins := true } } c a w; (r.1, { r.2.1 with flags := p.flags }, r.2.2) }
/-- The return of a builtin is not seen. -/
def wCb2 : Callbacks := { creturn := fun _ p _ _ w => (.ok (), p, w) }
/-- Builtins under their name only -/
def wCb3 : Callbacks := { ccall := fun W p c a w => match getCfunc c a p.missing with | some f => if p.flags.builtins then let r := enter W p f.ml (.text f.name) w; (.ok (), r) else (.ok (), p, w) | none => (.ok (), p, w) }
/-- A start inside a function is not seen. -/
def wCb4 : Callbacks := { start := fun W p k w => if p.stack = [] then pyStart W p k w else (.ok (), p, w) }
/-- A return ends the function on top, whichever returns. -/
def wCb5 : Callbacks := { ret := fun W p k w => match p.stack with | c :: _ => pyReturn W p c.entry w | [] => (.ok (), p, w) }
/-- The return of a builtin with the switch off -/
def wCb6 : Callbacks := { creturn := fun W p c a w => let r := cReturn W { p with flags := { p.flags with builtins := true } } c a w; (r.1, { r.2.1 with flags := p.flags }, r.2.2) }
/-- An exception thrown into a function ends it, as its neighbour `_pyreturn_callback` does. -/
def wCb7 : Callbacks := { throw := @pyReturn }
/-- `_pythrow_callback` does nothing. -/
def wCb8 : Callbacks := { throw := fun _ p _ w => (.ok (), p, w) }
/-- `_pythrow_callback` describes the function by a text. -/
def wCb9 : Callbacks := { throw := fun W p k w => (.ok (), enter W p k (.text []) w) }
theorem wCb1_no : ¬CallbacksLaw wCb1 := fun h => absurd (congrArg seen ((((h Lg (WL) (pr 1 1) cw).2.2.2 (.cfunc len) 0).1 (.inl rfl)).1)) (by decide +kernel)
theorem wCb2_no : ¬CallbacksLaw wCb2 := fun h => absurd (congrArg seen ((((h Lg (WL) pb cw).2.2.2 (.cfunc { len with ml := 2 }) 0).2 _ rfl rfl).2 _ _ rfl)) (by decide +kernel)
theorem wCb3_no : ¬CallbacksLaw wCb3 := fun h => absurd (congrArg seen ((((h Lg (WL) pb cw).2.2.2 (.cfunc { len with ml := 3 }) 0).2 _ rfl rfl).1 _ _ rfl)) (by decide +kernel)
theorem wCb4_no : ¬CallbacksLaw wCb4 := fun h => absurd (congrArg seen ((h Lg (WL) pb cw).1 3 _ _ rfl)) (by decide +kernel)
theorem wCb5_no : ¬CallbacksLaw wCb5 := fun h => absurd (congrArg seen ((h Lg (WL) pb cw).2.2.1 3 _ _ rfl)) (by decide +kernel)
theorem wCb6_no : ¬CallbacksLaw wCb6 := fun h => absurd (congrArg seen ((((h Lg (WL) (pr 1 1) cw).2.2.2 (.cfunc { len with ml := 2 }) 0).1 (.inl rfl)).2)) (by decide +kernel)
theorem wCb7_no : ¬CallbacksLaw wCb7 := fun h => absurd (congrArg seen ((h Lg (WL) pb cw).2.1 3 _ _ rfl)) (by decide +kernel)
theorem wCb8_no : ¬CallbacksLaw wCb8 := fun h => absurd (congrArg seen ((h Lg (WL) pb cw).2.1 3 _ _ rfl)) (by decide +kernel)
theorem wCb9_no : ¬CallbacksLaw wCb9 := fun h => absurd (congrArg seen ((h Lg (WL) pb cw).2.1 3 _ _ rfl)) (by decide +kernel)

/-! ### getstats -/

theorem rows_one {A B : Type} {P : A → B → Prop} (hP : ∀ a b b', P a b → P a b' → b = b') {l r r'} (h : Rows P l r) (h' : Rows P l r') : r = r' := by
  induction h generalizing r' with
  | nil => cases h'; rfl
  | cons a b l r x _ ih => cases h' with | cons _ b' _ r2 y z => rw [hP a b b' x y, ih z]
theorem subRow_one {p f y s s'} (h : SubRow p f y s) (h' : SubRow p f y s') : s = s' := by
  obtain ⟨⟨e, a1, a2⟩, a3, a4, a5, a6⟩ := h
  obtain ⟨⟨e', b1, b2⟩, b3, b4, b5, b6⟩ := h'
  rw [a1] at b1; cases b1
  unfold Times at *
  cases s; cases s'; simp_all
theorem row_one {p f y s s'} (h : Row p f y s) (h' : Row p f y s') : s = s' := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h'
  have hc : s.calls = s'.calls := by
    by_cases c : y.2.calls = []
    · rw [a6 c, b6 c]
    · obtain ⟨l, l1, l2⟩ := a7 c
      obtain ⟨m, m1, m2⟩ := b7 c
      rw [l1, m1, rows_one (P := SubRow p f) (fun _ _ _ => subRow_one) l2 m2]
  unfold Times at *
  cases s; cases s'; simp_all
theorem stats_no {f} (h : StatsLaw f) (p : Prof) (hr : Rooted p) : f p = getstats p := by
  have h' := stats_law
  cases c : p.flags.nomem with
  | true => rw [(h p hr).1 c, (h' p hr).1 c]
  | false =>
    obtain ⟨l, x, a1, a2, a3, a4⟩ := (h p hr).2 c
    obtain ⟨m, y, b1, b2, b3, b4⟩ := (h' p hr).2 c
    have : x = y := by
      by_cases d : p.timer = none ∨ p.unit.isZero = true
      · rw [a2 d, b2 d]
      · have d1 : p.timer ≠ none := fun e => d (.inl e)
        have d2 : p.unit.isZero = false := by cases e : p.unit.isZero <;> simp_all
        rw [a3 d1 d2, b3 d1 d2]
    subst this
    rw [a1, b1, rows_one (P := Row p x) (fun _ _ _ => row_one) a4 b4]
/-- Two functions; one has never ended -/
def ps : Prof := { entries := [(1, { user := .code 1, tt := 30, it := 20, count := 2, recs := 1, calls := [(2, { tt := 10, it := 7, count := 1 })] }), (2, { user := .code 2, tt := 10, it := 7, count := 1 }), (3, { user := .code 3, level := 1 })], timer := some 1, unit := F64.ofInt 2 }
theorem ps_rooted : Rooted ps := by
  intro x hx y hy
  simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; subst hy; exact ⟨_, rfl⟩
  · cases hy
  · cases hy
/-- Functions that have not ended are in the list too. -/
def wGt1 (p : Prof) : R (List Stat) × Prof := let r := getstats { p with entries := p.entries.map fun x => (x.1, { x.2 with count := x.2.count + (if x.2.count = 0 then 1 else 0) }) }; (r.1, p)
/-- An empty list in place of None -/
def wGt2 (p : Prof) : R (List Stat) × Prof := match getstats p with | (.ok l, q) => (.ok (l.map fun s => { s with calls := some (s.calls.getD []) }), q) | r => r
/-- Always nanoseconds -/
def wGt3 (p : Prof) : R (List Stat) × Prof := let r := getstats { p with timer := none }; (r.1, { r.2 with timer := p.timer })
/-- The two times exchanged -/
def wGt4 (p : Prof) : R (List Stat) × Prof := match getstats p with | (.ok l, q) => (.ok (l.map fun s => { s with total := s.inline, inline := s.total }), q) | r => r
/-- The MemoryError again at every call -/
def wGt5 (p : Prof) : R (List Stat) × Prof := ((getstats p).1, p)
/-- The times of the calls without the factor -/
def wGt6 (p : Prof) : R (List Stat) × Prof := match getstats p with | (.ok l, q) => (.ok (l.map fun s => { s with calls := s.calls.map fun c => c.map fun x => { x with total := F64.ofInt x.count } }), q) | r => r
/-- The recursive calls taken off the number of calls -/
def wGt7 (p : Prof) : R (List Stat) × Prof := match getstats p with | (.ok l, q) => (.ok (l.map fun s => { s with count := s.count - s.recs }), q) | r => r
theorem wGt1_no : ¬StatsLaw wGt1 := fun h => absurd (stats_no h ps ps_rooted) (by decide +kernel)
theorem wGt2_no : ¬StatsLaw wGt2 := fun h => absurd (stats_no h ps ps_rooted) (by decide +kernel)
theorem wGt3_no : ¬StatsLaw wGt3 := fun h => absurd (stats_no h ps ps_rooted) (by decide +kernel)
theorem wGt4_no : ¬StatsLaw wGt4 := fun h => absurd (stats_no h ps ps_rooted) (by decide +kernel)
theorem wGt5_no : ¬StatsLaw wGt5 := fun h => absurd (stats_no h { ps with flags := { nomem := true } } ps_rooted) (by decide +kernel)
theorem wGt6_no : ¬StatsLaw wGt6 := fun h => absurd (stats_no h ps ps_rooted) (by decide +kernel)
theorem wGt7_no : ¬StatsLaw wGt7 := fun h => absurd (stats_no h ps ps_rooted) (by decide +kernel)
def wPe1 (p : Prof) : R Unit × Prof := ((pending p).1, p)
def wPe2 (p : Prof) : R Unit × Prof := (.ok (), (pending p).2)
/-- The other flags go too. -/
def wPe3 (p : Prof) : R Unit × Prof := if p.flags.nomem then ((pending p).1, { p with flags := {} }) else pending p
def pn : Prof := { flags := { nomem := true, enabled := true } }
theorem wPe1_no : ¬PendingLaw wPe1 := fun h => absurd ((h pn).1 rfl) (by decide +kernel)
theorem wPe2_no : ¬PendingLaw wPe2 := fun h => absurd ((h pn).1 rfl) (by decide +kernel)
theorem wPe3_no : ¬PendingLaw wPe3 := fun h => absurd ((h pn).1 rfl) (by decide +kernel)

/-! ### Switches, enable, disable, clear, the constructor -/

/-- A negative number switches on. -/
def wSw1 (p : Prof) (n : Int) : Prof := { p with flags := { p.flags with subcalls := n ≠ 0 } }
def wSw2 (p : Prof) (n : Int) : Prof := { p with flags := { p.flags with builtins := n ≠ 0 } }
/-- Only 1 switches on. -/
def wSw3 (p : Prof) (n : Int) : Prof := if n = 0 ∨ n = 1 then setSubcalls p n else p
def wSw4 (p : Prof) (n : Int) : Prof := if n = 0 ∨ n = 1 then setBuiltins p n else p
theorem wSw1_no : ¬SwitchLaw wSw1 setBuiltins := fun h => absurd ((h {} (-1)).2.2 (by decide)).1 (by decide +kernel)
theorem wSw2_no : ¬SwitchLaw setSubcalls wSw2 := fun h => absurd ((h {} (-1)).2.2 (by decide)).2 (by decide +kernel)
theorem wSw3_no : ¬SwitchLaw wSw3 setBuiltins := fun h => absurd ((h {} 2).2.1 (by decide)).1 (by decide +kernel)
theorem wSw4_no : ¬SwitchLaw setSubcalls wSw4 := fun h => absurd ((h {} 2).2.1 (by decide)).2 (by decide +kernel)
theorem swap_no : ¬SwitchLaw setBuiltins setSubcalls := fun h => absurd ((h {} 1).2.1 (by decide)).1 (by decide +kernel)
theorem enable_no {f : EnableFn} (h : EnableLaw @f) (bad p s b w) : f (WL bad) p s b w = enable (WL bad) p s b w := by
  obtain ⟨x, v, hs⟩ := TraceMod.steps_all Lg (onSteps (WL bad) p.tool) w
  have a := h Lg (WL bad) p s b w x v hs
  have b' := enable_law Lg (WL bad) p s b w x v hs
  rcases x with _ | e
  · exact (a.2 rfl).trans (b'.2 rfl).symm
  · exact (a.1 e rfl).trans (b'.1 e rfl).symm
/-- Enabled first -/
def wOn1 : EnableFn := fun W p s b w => let r := enable W p s b w; (r.1, { r.2.1 with flags := { r.2.1.flags with enabled := true } }, r.2.2)
/-- The two switches exchanged -/
def wOn2 : EnableFn := fun W p s b w => enable W p b s w
/-- An exception of sys.monitoring is dropped. -/
def wOn3 : EnableFn := fun W p s b w => match enable W p s b w with | (.error _, q, v) => (.ok (), q, v) | r => r
/-- Nothing if it is enabled already -/
def wOn4 : EnableFn := fun W p s b w => if p.flags.enabled then (.ok (), p, w) else enable W p s b w
/-- The old entries go. -/
def wOn5 : EnableFn := fun W p s b w => enable W { p with entries := [], stack := [] } s b w
theorem wOn1_no : ¬EnableLaw @wOn1 := fun h => absurd (enable_no h (some 5) {} true true {}) (by decide +kernel)
theorem wOn2_no : ¬EnableLaw @wOn2 := fun h => absurd (enable_no h none {} true false {}) (by decide +kernel)
theorem wOn3_no : ¬EnableLaw @wOn3 := fun h => absurd (enable_no h (some 5) {} true true {}) (by decide +kernel)
theorem wOn4_no : ¬EnableLaw @wOn4 := fun h => absurd (enable_no h none { flags := { enabled := true } } true true {}) (by decide +kernel)
theorem wOn5_no : ¬EnableLaw @wOn5 := fun h => absurd (enable_no h none ps true true {}) (by decide +kernel)
theorem disable_no {f : DisableFn} (h : DisableLaw @f) (bad p w) : f (WL bad) p w = disable (WL bad) p w := by
  have h' := disable_law Lg (WL bad) p w
  have h := h Lg (WL bad) p w
  by_cases a : p.active = 0
  · cases b : p.flags.enabled with
    | false => exact ((h.2 a).1 b _ _ rfl).trans ((h'.2 a).1 b _ _ rfl).symm
    | true =>
      obtain ⟨x, v, hs⟩ := TraceMod.steps_all Lg (offSteps (WL bad) p.tool) w
      have i := (h.2 a).2 b x v hs
      have j := (h'.2 a).2 b x v hs
      rcases x with _ | e
      · obtain ⟨q, u, c, d⟩ := i.2 rfl
        obtain ⟨q', u', c', d'⟩ := j.2 rfl
        have := c.symm.trans c'; cases this
        exact (d _ _ rfl).trans (d' _ _ rfl).symm
      · exact (i.1 e rfl).trans (j.1 e rfl).symm
  · exact (h.1 a).trans (h'.1 a).symm
def pe : Prof := { pr 1 1 with flags := { subcalls := true, enabled := true } }
/-- What is left on the stack is dropped. -/
def wOf1 : DisableFn := fun W p w => disable W { p with stack := [] } w
/-- Not refused while the timer runs -/
def wOf2 : DisableFn := fun W p w => let r := disable W { p with active := 0 } w; (r.1, { r.2.1 with active := p.active }, r.2.2)
/-- Disabled also after an exception -/
def wOf3 : DisableFn := fun W p w => let r := disable W p w; (r.1, { r.2.1 with flags := { r.2.1.flags with enabled := false } }, r.2.2)
/-- A MemoryError only if it was enabled -/
def wOf4 : DisableFn := fun W p w => if p.active = 0 ∧ p.flags.enabled = false then (.ok (), p, w) else disable W p w
/-- The contexts end also if it is not enabled. -/
def wOf5 : DisableFn := fun W p w => if p.active = 0 ∧ p.flags.enabled = false then (let r := flush W p.stack.length p w; let q := pending r.1; (q.1, q.2, r.2)) else disable W p w
theorem wOf1_no : ¬DisableLaw @wOf1 := fun h => absurd (disable_no h none pe cw) (by decide +kernel)
theorem wOf2_no : ¬DisableLaw @wOf2 := fun h => absurd (disable_no h none { pe with active := 1 } cw) (by decide +kernel)
theorem wOf3_no : ¬DisableLaw @wOf3 := fun h => absurd (disable_no h (some 5) pe cw) (by decide +kernel)
theorem wOf4_no : ¬DisableLaw @wOf4 := fun h => absurd (disable_no h none { flags := { nomem := true } } cw) (by decide +kernel)
theorem wOf5_no : ¬DisableLaw @wOf5 := fun h => absurd (disable_no h none (pr 1 1) cw) (by decide +kernel)
theorem clear_no {f} (h : ClearLaw f) (p : Prof) : f p = clear p := by
  by_cases a : p.active = 0
  · obtain ⟨q, b, c1, c2, c3, c4, c5, c6, c7, c8⟩ := (h p).2 a
    obtain ⟨q', b', d1, d2, d3, d4, d5, d6, d7, d8⟩ := (clear_law p).2 a
    rw [b, b']; cases q; cases q'; simp_all
  · rw [(h p).1 a, (clear_law p).1 a]
/-- The contexts stay. -/
def wCl1 (p : Prof) : R Unit × Prof := match clear p with | (.ok u, q) => (.ok u, { q with stack := p.stack }) | r => r
/-- Not refused while the timer runs -/
def wCl2 (p : Prof) : R Unit × Prof := (.ok (), { p with entries := [], stack := [] })
/-- The switches go too. -/
def wCl3 (p : Prof) : R Unit × Prof := match clear p with | (.ok u, q) => (.ok u, { q with flags := {} }) | r => r
theorem wCl1_no : ¬ClearLaw wCl1 := fun h => absurd (clear_no h (pr 1 1)) (by decide +kernel)
theorem wCl2_no : ¬ClearLaw wCl2 := fun h => absurd (clear_no h { pr 1 1 with active := 1 }) (by decide +kernel)
theorem wCl3_no : ¬ClearLaw wCl3 := fun h => absurd (clear_no h (pr 1 1)) (by decide +kernel)
theorem init_no {f : InitFn} (h : InitLaw @f) (bad p t u s b w) : f (WL bad) p t u s b w = init (WL bad) p t u s b w := by
  have h := h Lg (WL bad) p t u s b w
  have h' := init_law' Lg (WL bad) p t u s b w
  by_cases a : p.active = 0
  · rcases m : (WL bad).monitoring w with ⟨_ | e, v⟩
    · exact (((h.2 a).2 v m).2 _ _ rfl).trans (((h'.2 a).2 v m).2 _ _ rfl).symm
    · exact ((h.2 a).1 e v m).trans ((h'.2 a).1 e v m).symm
  · exact (h.1 a).trans (h'.1 a).symm
/-- A second call clears. -/
def wIn1 : InitFn := fun W p t u s b w => if p.active = 0 then init W { p with entries := [], stack := [] } t u s b w else init W p t u s b w
/-- Not refused while the timer runs -/
def wIn2 : InitFn := fun W p t u s b w => init W { p with active := 0 } t u s b w
/-- The unit only with a timer -/
def wIn3 : InitFn := fun W p t u s b w => init W p t (if t = none then F64.zero false else u) s b w
/-- The debugger's tool -/
def wIn4 : InitFn := fun W p t u s b w => let r := init W p t u s b w; (r.1, { r.2.1 with tool := if p.active = 0 then 0 else p.tool }, r.2.2)
/-- Off after a second call -/
def wIn5 : InitFn := fun W p t u s b w => let r := init W p t u s b w; (r.1, { r.2.1 with flags := { r.2.1.flags with enabled := false } }, r.2.2)
theorem wIn1_no : ¬InitLaw @wIn1 := fun h => absurd (init_no h none pe none rate true true {}) (by decide +kernel)
theorem wIn2_no : ¬InitLaw @wIn2 := fun h => absurd (init_no h none { pe with active := 1 } none rate true true {}) (by decide +kernel)
theorem wIn3_no : ¬InitLaw @wIn3 := fun h => absurd (init_no h none pe none rate true true {}) (by decide +kernel)
theorem wIn4_no : ¬InitLaw @wIn4 := fun h => absurd (init_no h none pe none rate true true {}) (by decide +kernel)
theorem wIn5_no : ¬InitLaw @wIn5 := fun h => absurd (init_no h none pe none rate true true {}) (by decide +kernel)
end PyLean.CoreLibs.LsprofMod

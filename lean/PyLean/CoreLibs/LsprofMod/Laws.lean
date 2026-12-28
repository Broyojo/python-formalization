import PyLean.CoreLibs.LsprofMod.Model
import PyLean.CoreLibs.PstatsMod.Laws

/-! The laws of the timer, of the entries and of getstats. -/

set_option linter.unusedVariables false

namespace PyLean.CoreLibs.LsprofMod
open PyLean.Binary64 PyLean.CoreLibs.PstatsMod
open PyLean.CoreLibs.TraceMod (Steps)

/-! ### Timer -/

def InRange (n : Int) : Prop := -9223372036854775808 ≤ n ∧ n ≤ 9223372036854775807
/-- What the int of an answer is: itself, or what `__index__` gives -/
inductive Whole : Ans → Int → Prop where
  | int (n) : Whole (.int n) n
  | index (n) : Whole (.index (.ok n)) n
/-- The number of units, if a time unit is given: an int as it is. -/
inductive Units : Ans → R Int → Prop where
  | ok (a n) : Whole a n → InRange n → Units a (.ok n)
  | far (a n) : Whole a n → ¬InRange n → Units a (.error (.raised (tx "OverflowError") (tx "Python int too large to convert to C int64_t")))
  | fails (e) : Units (.index (.error e)) (.error e)
  | float (x) : Units (.float x) (.error (.typeError (tx "'float' object cannot be interpreted as an integer")))
  | like (ty r) : Units (.asFloat ty r) (.error (.typeError ([tx "'", cut 200 ty, tx "' object cannot be interpreted as an integer"].flatten)))
  | other (ty) : Units (.other ty) (.error (.typeError ([tx "'", cut 200 ty, tx "' object cannot be interpreted as an integer"].flatten)))
def farTime : Exc := .raised (tx "OverflowError") (tx "timestamp out of range for C PyTime_t")
/-- The nanoseconds of a float: the product with 1e9 as a float, rounded down -/
inductive Floor (x : F64) : R Int → Prop where
  | nan : x.isNaN = true → Floor x (.error (.raised (tx "ValueError") (tx "Invalid value NaN (not a number)")))
  | inf : x.isNaN = false → (F64.mul x e9).isInf = true → Floor x (.error farTime)
  | far (n : Int) : x.isNaN = false → (F64.mul x e9).isInf = false → (n : Rat) ≤ (F64.mul x e9).toRat → (F64.mul x e9).toRat < (n + 1 : Int) → ¬InRange n → Floor x (.error farTime)
  | ok (n : Int) : x.isNaN = false → (F64.mul x e9).isInf = false → (n : Rat) ≤ (F64.mul x e9).toRat → (F64.mul x e9).toRat < (n + 1 : Int) → InRange n → Floor x (.ok n)
/-- The nanoseconds, if no time unit is given: an answer in seconds -/
inductive Nanos : Ans → R Int → Prop where
  | ok (a n) : Whole a n → InRange (n * 1000000000) → Nanos a (.ok (n * 1000000000))
  | far (a n) : Whole a n → ¬InRange (n * 1000000000) → Nanos a (.error farTime)
  | indexFar (t) : Nanos (.index (.error (.raised (tx "OverflowError") t))) (.error farTime)
  | indexFails (e) : (∀ t, e ≠ .raised (tx "OverflowError") t) → Nanos (.index (.error e)) (.error e)
  | float (x r) : Floor x r → Nanos (.float x) r
  | like (ty x r) : Floor x r → Nanos (.asFloat ty (.ok x)) r
  | likeFails (ty e) : Nanos (.asFloat ty (.error e)) (.error e)
  | other (ty) : Nanos (.other ty) (.error (.typeError ([tx "must be real number, not ", cut 50 ty].flatten)))
/-- An exception, or the number of the answer -/
def Reads (unit : F64) (a : Ans) (r : R Int) : Prop := match a with | .raised e => r = .error e | _ => if positive unit = true then Units a r else Nanos a r
abbrev TimerFn := ∀ {ω : Type}, World ω → Prof → ω → Int × Prof × ω
/-- Without a timer the clock. With one: it runs, and so does the hook, in a profiler whose number of running timers is one higher, so that `Quiet` holds for what they do. Its answer is the time; an exception goes to `sys.unraisablehook` and the time is 0. Afterwards the number is what it was, and only the flags can have changed. -/
def TimerLaw (f : TimerFn) : Prop := ∀ (ω : Type) (W : World ω) (p : Prof) (w : ω),
  (p.timer = none → ∀ t v, W.clock w = (t, v) → f W p w = (t, p, v)) ∧
  ∀ id, p.timer = some id → ∀ a fl v, W.timer id { p with active := p.active + 1 } w = (a, fl, v) → ∀ r, Reads p.unit a r →
    (∀ n, r = .ok n → f W p w = (n, { p with flags := fl }, v)) ∧ (∀ e, r = .error e → ∀ fl' v', W.unraisable id e { p with active := p.active + 1, flags := fl } v = (fl', v') → f W p w = (0, { p with flags := fl' }, v'))
/-- Every answer has a reading. -/
def ReadsAll : Prop := ∀ u a, ∃ r, Reads u a r

theorem inI64_iff (n : Int) : inI64 n = true ↔ InRange n := by unfold inI64 InRange; simp; omega
theorem units_eq {a : Ans} {r : R Int} (h : Units a r) : asInt64 a = r := by
  cases h with
  | ok _ n h1 h2 => cases h1 <;> simp only [asInt64, (inI64_iff n).2 h2, if_true]
  | far _ n h1 h2 => have : inI64 n = false := by rw [← Bool.not_eq_true, inI64_iff]; exact h2
                     cases h1 <;> simp only [asInt64, this] <;> rfl
  | fails e => rfl
  | float x => rfl
  | like ty r => simp [asInt64]
  | other ty => simp [asInt64]
theorem floor_eq {x : F64} {r : R Int} (h : Floor x r) : floatSeconds x = r := by
  have fl {n : Int} (a : (n : Rat) ≤ (F64.mul x e9).toRat) (b : (F64.mul x e9).toRat < (n + 1 : Int)) : (F64.mul x e9).toRat.floor = n := by
    have h1 := Rat.le_floor_iff.2 a
    have h2 := Rat.floor_lt_iff.2 b
    omega
  cases h with
  | nan h => simp only [floatSeconds, h, if_true]
  | inf h h' => simp [floatSeconds, h, h']; rfl
  | far n h h' a b c => have : inI64 n = false := by rw [← Bool.not_eq_true, inI64_iff]; exact c
                        simp [floatSeconds, h, h', fl a b, this]; rfl
  | ok n h h' a b c => simp [floatSeconds, h, h', fl a b, (inI64_iff n).2 c]
theorem seconds_ok {n : Int} (h : InRange (n * 1000000000)) : intSeconds n = .ok (n * 1000000000) := by
  have : InRange n := by unfold InRange at *; omega
  simp only [intSeconds, (inI64_iff _).2 h, (inI64_iff _).2 this, if_true]
theorem seconds_far {n : Int} (h : ¬InRange (n * 1000000000)) : intSeconds n = .error farTime := by
  have : inI64 (n * 1000000000) = false := by rw [← Bool.not_eq_true, inI64_iff]; exact h
  unfold intSeconds; rw [this]; split <;> rfl
theorem isOverflow_no {e : Exc} (h : ∀ t, e ≠ .raised (tx "OverflowError") t) : isOverflow e = false := by
  cases e <;> first | rfl | skip
  rename_i c t; unfold isOverflow; simp only [beq_eq_false_iff_ne]; intro hc; exact h t (by rw [hc])
theorem nanos_eq {a : Ans} {r : R Int} (h : Nanos a r) : fromSeconds a = r := by
  cases h with
  | ok _ n h1 h2 => cases h1 <;> exact seconds_ok h2
  | far _ n h1 h2 => cases h1 <;> exact seconds_far h2
  | indexFar t => rfl
  | indexFails e h => simp only [fromSeconds, isOverflow_no h]; rfl
  | float x r h => exact floor_eq h
  | like ty x r h => exact floor_eq h
  | likeFails ty e => rfl
  | other ty => simp [fromSeconds]
theorem floor_all (x : F64) : ∃ r, Floor x r := by
  by_cases a : x.isNaN = true
  · exact ⟨_, .nan a⟩
  have a := Bool.not_eq_true _ ▸ a
  by_cases b : (F64.mul x e9).isInf = true
  · exact ⟨_, .inf a b⟩
  have b := Bool.not_eq_true _ ▸ b
  have h1 : (((F64.mul x e9).toRat.floor : Int) : Rat) ≤ (F64.mul x e9).toRat := Rat.floor_le _
  have h2 : (F64.mul x e9).toRat < ((F64.mul x e9).toRat.floor + 1 : Int) := Rat.lt_floor_add_one _
  by_cases c : InRange (F64.mul x e9).toRat.floor
  · exact ⟨_, .ok _ a b h1 h2 c⟩
  · exact ⟨_, .far _ a b h1 h2 c⟩
theorem readsAll : ReadsAll := by
  intro u a
  unfold Reads
  have whole {n : Int} (h : Whole a n) : (∃ r, Units a r) ∧ ∃ r, Nanos a r := by
    constructor
    · by_cases c : InRange n
      · exact ⟨_, .ok a n h c⟩
      · exact ⟨_, .far a n h c⟩
    · by_cases c : InRange (n * 1000000000)
      · exact ⟨_, .ok a n h c⟩
      · exact ⟨_, .far a n h c⟩
  cases a with
  | raised e => exact ⟨_, rfl⟩
  | int n => dsimp only; split; exact (whole (.int n)).1; exact (whole (.int n)).2
  | float x => dsimp only; split; exact ⟨_, .float x⟩; exact (floor_all x).imp fun r h => .float x r h
  | index r =>
    dsimp only
    rcases r with e | n
    · split
      · exact ⟨_, .fails e⟩
      · by_cases h : ∃ t, e = .raised (tx "OverflowError") t
        · obtain ⟨t, rfl⟩ := h; exact ⟨_, .indexFar t⟩
        · exact ⟨_, .indexFails e fun t ht => h ⟨t, ht⟩⟩
    · split; exact (whole (.index n)).1; exact (whole (.index n)).2
  | asFloat ty r =>
    dsimp only; split
    · exact ⟨_, .like ty r⟩
    · rcases r with e | x
      · exact ⟨_, .likeFails ty e⟩
      · exact (floor_all x).imp fun r h => .like ty x r h
  | other ty => dsimp only; split; exact ⟨_, .other ty⟩; exact ⟨_, .other ty⟩
theorem timer_law : TimerLaw @callTimer := by
  intro ω W p w
  refine ⟨fun h t v c => by simp only [callTimer, h, c], fun id h a fl v c r hr => ?_⟩
  have key : callTimer W p w = match r with | .ok n => (n, { p with flags := fl }, v) | .error e => (0, { p with flags := (W.unraisable id e { p with active := p.active + 1, flags := fl } v).1 }, (W.unraisable id e { p with active := p.active + 1, flags := fl } v).2) := by
    have e1 : callTimer W p w = ((callExternal W id { p with active := p.active + 1 } w).1, { (callExternal W id { p with active := p.active + 1 } w).2.1 with active := (callExternal W id { p with active := p.active + 1 } w).2.1.active - 1 }, (callExternal W id { p with active := p.active + 1 } w).2.2) := by
      unfold callTimer; split
      · rename_i i hi; rw [h] at hi; cases hi; rfl
      · rename_i hi; rw [h] at hi; cases hi
    rw [e1]; unfold callExternal; rw [c]
    cases a with
    | raised e => cases hr; rfl
    | _ =>
      unfold Reads at hr; dsimp only at hr ⊢
      by_cases u : positive p.unit = true
      · rw [if_pos u] at hr ⊢; rw [units_eq hr]; rcases r with e | n <;> rfl
      · rw [if_neg u] at hr ⊢; rw [nanos_eq hr]; rcases r with e | n <;> rfl
  exact ⟨fun n hn => by subst hn; exact key, fun e he fl' v' hu => by subst he; rw [key]; simp only [hu]⟩

/-! ### Entering and leaving -/

section
variable {ω : Type}
theorem entry_get (p : Prof) (k j : Nat) (f : Entry → Entry) : (p.entry k f).entries.get j = (p.entries.get j).map (fun e => if j = k then f e else e) := by
  unfold Prof.entry
  rcases h : p.entries.get k with _ | e
  · by_cases c : j = k
    · subst c; simp [h]
    · simp [c]
  · show Dict.get (Dict.set _ _ _) j = _
    rw [PstatsMod.get_set]
    by_cases c : j = k
    · subst c; simp [h]
    · rw [if_neg (Ne.symm c)]; simp [c]
theorem entry_rest (p : Prof) (k : Nat) (f : Entry → Entry) : (p.entry k f).stack = p.stack ∧ (p.entry k f).flags = p.flags ∧ (p.entry k f).active = p.active ∧ (p.entry k f).timer = p.timer ∧ (p.entry k f).unit = p.unit ∧
    (p.entry k f).tool = p.tool ∧ (p.entry k f).missing = p.missing := by unfold Prof.entry; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
end
/-- Nothing but the entries and the stack is another in `q`. -/
def SameElse (p q : Prof) : Prop := q.flags = p.flags ∧ q.active = p.active ∧ q.timer = p.timer ∧ q.unit = p.unit ∧ q.tool = p.tool ∧ q.missing = p.missing
/-- The sub-entry for `k` in the calls of its caller: made if it is not there, one level deeper -/
def Deeper (k : Nat) (d d' : Dict Nat Sub) : Prop := ∀ i, d'.get i = if i = k then some { (d.get k).getD ⟨0, 0, 0, 0, 0⟩ with level := ((d.get k).getD ⟨0, 0, 0, 0, 0⟩).level + 1 } else d.get i
/-- The profiler while the timer runs for the start of a call of `k`: the entry (a new one with zeros and `u` if there is none) is one level deeper, and so is its sub-entry in the entry of the caller (the top of the stack), if subcalls are recorded. -/
def Entered (p q : Prof) (k : Nat) (u : User) : Prop := SameElse p q ∧ q.stack = ⟨0, 0, k⟩ :: p.stack ∧ ∀ j, 
  let old : Option Entry := if j = k then some ((p.entries.get k).getD ⟨u, 0, 0, 0, 0, 0, []⟩) else p.entries.get j
  (old = none → q.entries.get j = none) ∧ ∀ e, old = some e → ∃ calls, q.entries.get j = some { e with level := e.level + (if j = k then 1 else 0), calls := calls } ∧
    if p.flags.subcalls = true ∧ p.stack.head?.map Ctx.entry = some j then Deeper k e.calls calls else calls = e.calls
abbrev EnterFn := ∀ {ω : Type}, World ω → Prof → Nat → User → ω → Prof × ω
/-- While the timer runs nothing is recorded. Else the entries are changed, then the timer is read, and its time is the start of the new context. -/
def EnterLaw (f : EnterFn) : Prop := ∀ (ω : Type) (W : World ω) (p : Prof) (k : Nat) (u : User) (w : ω), (p.active ≠ 0 → f W p k u w = (p, w)) ∧
  (p.active = 0 → ∃ q, Entered p q k u ∧ ∀ t r v, callTimer W q w = (t, r, v) → f W p k u w = ({ r with stack := ⟨t, 0, k⟩ :: p.stack }, v))

theorem deeper_enterSub (k : Nat) (e : Entry) : Deeper k e.calls (enterSub k e).calls ∧ enterSub k e = { e with calls := (enterSub k e).calls } := by
  unfold enterSub
  rcases h : e.calls.get k with _ | s
  · refine ⟨fun i => ?_, rfl⟩
    show Dict.get (Dict.set _ _ _) i = _
    rw [PstatsMod.get_set, h]
    by_cases c : i = k
    · rw [if_pos c.symm, if_pos c]; rfl
    · rw [if_neg (Ne.symm c), if_neg c]
  · refine ⟨fun i => ?_, rfl⟩
    show Dict.get (Dict.set _ _ _) i = _
    rw [PstatsMod.get_set, h]
    by_cases c : i = k
    · rw [if_pos c.symm, if_pos c]; rfl
    · rw [if_neg (Ne.symm c), if_neg c]
/-- `call_timer` leaves all but the flags. -/
theorem timer_keeps {ω : Type} (W : World ω) (p : Prof) (w : ω) : ∃ fl, (callTimer W p w).2.1 = { p with flags := fl } := by
  obtain ⟨o, h⟩ : ∃ o, p.timer = o := ⟨_, rfl⟩
  rcases o with _ | id
  · exact ⟨p.flags, congrArg (fun x => x.2.1) ((timer_law ω W p w).1 h _ _ rfl)⟩
  · obtain ⟨r, hr⟩ := readsAll p.unit (W.timer id { p with active := p.active + 1 } w).1
    have := (timer_law ω W p w).2 id h _ _ _ rfl r hr
    rcases r with e | n
    · exact ⟨_, congrArg (fun x => x.2.1) (this.2 e rfl _ _ rfl)⟩
    · exact ⟨_, congrArg (fun x => x.2.1) (this.1 n rfl)⟩
theorem init_law {ω : Type} (W : World ω) (p p0 : Prof) (k : Nat) (u : User) (w : ω) (hs : SameElse p0 p) (hst : p.stack = p0.stack)
    (he : ∀ j, p.entries.get j = if j = k then some ((p0.entries.get k).getD ⟨u, 0, 0, 0, 0, 0, []⟩) else p0.entries.get j) :
    ∃ q, Entered p0 q k u ∧ ∀ t r v, callTimer W q w = (t, r, v) → initContext W p k w = ({ r with stack := ⟨t, 0, k⟩ :: p0.stack }, v) := by
  let p1 : Prof := { p with stack := { entry := k } :: p.stack }
  let p2 := p1.entry k fun e => { e with level := e.level + 1 }
  let q := match p.stack.head? with | some c => if p2.flags.subcalls then p2.entry c.entry (enterSub k) else p2 | none => p2
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := entry_rest p1 k fun e => { e with level := e.level + 1 }
  have g2 (j : Nat) : p2.entries.get j = (p.entries.get j).map (fun e => if j = k then { e with level := e.level + 1 } else e) := entry_get p1 k j _
  have hq : SameElse p2 q ∧ q.stack = p2.stack ∧ ∀ j, q.entries.get j = (p2.entries.get j).map (fun e => if p.flags.subcalls = true ∧ p.stack.head?.map Ctx.entry = some j then enterSub k e else e) := by
    show SameElse p2 (match p.stack.head? with | some c => if p2.flags.subcalls then p2.entry c.entry (enterSub k) else p2 | none => p2) ∧ _ ∧ _
    have hf : p2.flags = p.flags := a2
    show _ ∧ (match p.stack.head? with | some c => if p2.flags.subcalls then p2.entry c.entry (enterSub k) else p2 | none => p2).stack = _ ∧ ∀ j, (match p.stack.head? with | some c => if p2.flags.subcalls then p2.entry c.entry (enterSub k) else p2 | none => p2).entries.get j = _
    rcases h : p.stack.head? with _ | c
    · exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, fun j => by simp⟩
    · dsimp only
      rw [hf]
      by_cases d : p.flags.subcalls = true
      · rw [if_pos d]
        obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := entry_rest p2 c.entry (enterSub k)
        refine ⟨⟨b2, b3, b4, b5, b6, b7⟩, b1, fun j => ?_⟩
        rw [entry_get]; congr 1; funext e
        by_cases i : j = c.entry
        · subst i; simp [d]
        · simp [d, i, Ne.symm i]
      · rw [if_neg d]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, fun j => by simp [d]⟩
  obtain ⟨⟨c1, c2, c3, c4, c5, c6⟩, c7, c8⟩ := hq
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hs
  have hstack : q.stack = ⟨0, 0, k⟩ :: p0.stack := by rw [c7, a1]; show _ :: p.stack = _; rw [hst]
  refine ⟨q, ⟨⟨c1.trans (a2.trans s1), c2.trans (a3.trans s2), c3.trans (a4.trans s3), c4.trans (a5.trans s4), c5.trans (a6.trans s5), c6.trans (a7.trans s6)⟩, hstack, fun j => ?_⟩, fun t r v ht => ?_⟩
  · intro old
    have e1 : q.entries.get j = (old.map (fun e => if j = k then { e with level := e.level + 1 } else e)).map (fun e => if p0.flags.subcalls = true ∧ p0.stack.head?.map Ctx.entry = some j then enterSub k e else e) := by
      rw [c8, g2, he, s1, hst]
    refine ⟨fun h => by rw [e1, h]; rfl, fun e h => ?_⟩
    rw [e1, h]
    have lev : (if j = k then { e with level := e.level + 1 } else e) = { e with level := e.level + (if j = k then 1 else 0) } := by split <;> simp
    simp only [Option.map_some, lev]
    split
    · obtain ⟨x, y⟩ := deeper_enterSub k { e with level := e.level + (if j = k then 1 else 0) }
      exact ⟨_, by rw [y], x⟩
    · exact ⟨e.calls, rfl, rfl⟩
  · show ({ (callTimer W q w).2.1 with stack := match (callTimer W q w).2.1.stack with | c :: l => { c with t0 := (callTimer W q w).1 } :: l | [] => [] }, (callTimer W q w).2.2) = _
    obtain ⟨fl, hk⟩ := timer_keeps W q w
    have hr : r.stack = ⟨0, 0, k⟩ :: p0.stack := by have : (callTimer W q w).2.1.stack = q.stack := by rw [hk]
                                                    rw [ht, hstack] at this; exact this
    rw [ht]; simp only [hr]
theorem enter_law : EnterLaw @enter := by
  intro ω W p k u w
  refine ⟨fun h => by unfold enter; rw [if_pos h], fun h => ?_⟩
  have e0 : enter W p k u w = match p.entries.get k with | some _ => initContext W p k w | none => initContext W (newEntry p k u) k w := by unfold enter; rw [if_neg (by omega)]; cases p.entries.get k <;> rfl
  rcases c : p.entries.get k with _ | e
  · rw [c] at e0
    obtain ⟨q, a, b⟩ := init_law W (newEntry p k u) p k u w ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl fun j => by
      show Dict.get (Dict.set _ _ _) j = _
      rw [PstatsMod.get_set, c]
      by_cases d : j = k
      · rw [if_pos d.symm, if_pos d]; rfl
      · rw [if_neg (Ne.symm d), if_neg d]
    exact ⟨q, a, fun t r v ht => e0.trans (b t r v ht)⟩
  · rw [c] at e0
    obtain ⟨q, a, b⟩ := init_law W p p k u w ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl fun j => by
      by_cases d : j = k
      · subst d; rw [if_pos rfl, c]; rfl
      · rw [if_neg d]
    exact ⟨q, a, fun t r v ht => e0.trans (b t r v ht)⟩

/-- 64 bits, with wraparound -/
def Wraps (n m : Int) : Prop := InRange m ∧ ∃ c : Int, n = m + c * 18446744073709551616
/-- The end of a call that took `tt`, `it` of it not in calls of its own: the total time grows only with the outermost call; the others count as recursive. -/
def Ended (tt it : Int) (e e' : Entry) : Prop := e'.user = e.user ∧ e'.calls = e.calls ∧ e'.count = e.count + 1 ∧ e'.level = e.level - 1 ∧ Wraps (e.it + it) e'.it ∧
  (e.level = 1 → Wraps (e.tt + tt) e'.tt ∧ e'.recs = e.recs) ∧ (e.level ≠ 1 → e'.tt = e.tt ∧ e'.recs = e.recs + 1)
def EndedSub (tt it : Int) (e e' : Sub) : Prop := e'.count = e.count + 1 ∧ e'.level = e.level - 1 ∧ Wraps (e.it + it) e'.it ∧
  (e.level = 1 → Wraps (e.tt + tt) e'.tt ∧ e'.recs = e.recs) ∧ (e.level ≠ 1 → e'.tt = e.tt ∧ e'.recs = e.recs + 1)
/-- `Stop`: `t` is the time of the timer, `p` the profiler after it, `c` the context, `rest` the others, `k` the function that ends. The time goes to the entry of `k`, to the time of calls of the next context, and, if subcalls are recorded, to the sub-entry of `k` in the entry of that context, if it is there. -/
def Stopped (p q : Prof) (c : Ctx) (rest : List Ctx) (k : Nat) (t : Int) : Prop := ∃ tt it, Wraps (t - c.t0) tt ∧ Wraps (tt - c.subt) it ∧ SameElse p q ∧
  (rest = [] → q.stack = []) ∧ (∀ b l, rest = b :: l → ∃ s, Wraps (b.subt + tt) s ∧ q.stack = { b with subt := s } :: l) ∧
  ∀ j, (p.entries.get j = none → q.entries.get j = none) ∧ ∀ e, p.entries.get j = some e → ∃ e1 e2, q.entries.get j = some e2 ∧ (j = k → Ended tt it e e1) ∧ (j ≠ k → e1 = e) ∧
    let mine := p.flags.subcalls = true ∧ rest.head?.map Ctx.entry = some j
    (¬mine ∨ e.calls.get k = none → e2 = e1) ∧
    (mine → ∀ s, e.calls.get k = some s → ∃ d s', e2 = { e1 with calls := d } ∧ EndedSub tt it s s' ∧ ∀ i, d.get i = if i = k then some s' else e.calls.get i)
abbrev LeaveFn := ∀ {ω : Type}, World ω → Prof → Nat → ω → Prof × ω
/-- While the timer runs, and without a context, nothing. A function without an entry only takes the context away, without the timer. -/
def LeaveLaw (f : LeaveFn) : Prop := ∀ (ω : Type) (W : World ω) (p : Prof) (k : Nat) (w : ω), (p.active ≠ 0 ∨ p.stack = [] → f W p k w = (p, w)) ∧
  (p.active = 0 → ∀ c rest, p.stack = c :: rest → (p.entries.get k = none → f W p k w = ({ p with stack := rest }, w)) ∧
    (p.entries.get k ≠ none → ∀ t r v, callTimer W p w = (t, r, v) → ∃ q, Stopped r q c rest k t ∧ f W p k w = (q, v)))
abbrev StopFn := ∀ {ω : Type}, World ω → Prof → Ctx → List Ctx → Nat → ω → Prof × ω
def StopLaw (f : StopFn) : Prop := ∀ (ω : Type) (W : World ω) (p : Prof) c rest k w t r v, callTimer W p w = (t, r, v) → ∃ q, Stopped r q c rest k t ∧ f W p c rest k w = (q, v)
abbrev FlushFn := ∀ {ω : Type}, World ω → Nat → Prof → ω → Prof × ω
/-- One context after the other ends, from the top -/
inductive Flushed {ω : Type} (W : World ω) : Prof → ω → Prof → ω → Prop where
  | done (p w) : p.stack = [] → Flushed W p w p w
  | next (p w c rest t r v q p' v') : p.stack = c :: rest → callTimer W p w = (t, r, v) → Stopped r q c rest c.entry t → Flushed W q v p' v' → Flushed W p w p' v'
def FlushLaw (f : FlushFn) : Prop := ∀ (ω : Type) (W : World ω) (p : Prof) w, ∃ q v, f W p.stack.length p w = (q, v) ∧ Flushed W p w q v ∧ q.stack = []

theorem w64_wraps (n : Int) : Wraps n (w64 n) := by unfold Wraps InRange w64; refine ⟨by omega, (n + 2 ^ 63) / 2 ^ 64, by omega⟩
theorem addTime_ended (tt it : Int) (e : Entry) : Ended tt it e (addTime tt it e) := by
  unfold Ended addTime
  by_cases h : e.level = 1
  · have : e.level - 1 = 0 := by omega
    dsimp only; rw [if_pos this]
    exact ⟨rfl, rfl, rfl, by simp, w64_wraps _, fun _ => ⟨w64_wraps _, rfl⟩, fun c => absurd h c⟩
  · have : ¬e.level - 1 = 0 := by omega
    dsimp only; rw [if_neg this]
    exact ⟨rfl, rfl, rfl, rfl, w64_wraps _, fun c => absurd c h, fun _ => ⟨rfl, rfl⟩⟩
theorem addSubTime_ended (tt it : Int) (e : Sub) : EndedSub tt it e (addSubTime tt it e) := by
  unfold EndedSub addSubTime
  by_cases h : e.level = 1
  · have : e.level - 1 = 0 := by omega
    dsimp only; rw [if_pos this]
    exact ⟨rfl, by simp, w64_wraps _, fun _ => ⟨w64_wraps _, rfl⟩, fun c => absurd h c⟩
  · have : ¬e.level - 1 = 0 := by omega
    dsimp only; rw [if_neg this]
    exact ⟨rfl, rfl, w64_wraps _, fun c => absurd c h, fun _ => ⟨rfl, rfl⟩⟩
theorem stop_law : StopLaw @stop := by
  intro ω W p c rest k w t r v ht
  let tt := w64 (t - c.t0)
  let it := w64 (tt - c.subt)
  let p1 : Prof := { r with stack := pass tt rest }
  let p2 := p1.entry k (addTime tt it)
  let q : Prof := match rest.head? with | some b => if p2.flags.subcalls then p2.entry b.entry (endSub tt it k) else p2 | none => p2
  have hf : stop W p c rest k w = (q, v) := by unfold stop; rw [ht]; rfl
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := entry_rest p1 k (addTime tt it)
  have g2 (j : Nat) : p2.entries.get j = (r.entries.get j).map (fun e => if j = k then addTime tt it e else e) := entry_get p1 k j _
  have hq : SameElse p2 q ∧ q.stack = p2.stack ∧ ∀ j, q.entries.get j = (p2.entries.get j).map (fun e => if r.flags.subcalls = true ∧ rest.head?.map Ctx.entry = some j then endSub tt it k e else e) := by
    have hfl : p2.flags = r.flags := a2
    clear hf g2
    show SameElse p2 (match rest.head? with | some b => if p2.flags.subcalls then p2.entry b.entry (endSub tt it k) else p2 | none => p2) ∧ (match rest.head? with | some b => if p2.flags.subcalls then p2.entry b.entry (endSub tt it k) else p2 | none => p2).stack = _ ∧
      ∀ j, (match rest.head? with | some b => if p2.flags.subcalls then p2.entry b.entry (endSub tt it k) else p2 | none => p2).entries.get j = _
    clear_value p2
    rcases rest.head? with _ | b
    · exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, fun j => by simp⟩
    · dsimp only; rw [hfl]
      by_cases d : r.flags.subcalls = true
      · rw [if_pos d]
        obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := entry_rest p2 b.entry (endSub tt it k)
        refine ⟨⟨b2, b3, b4, b5, b6, b7⟩, b1, fun j => ?_⟩
        rw [entry_get]; congr 1; funext e
        by_cases i : j = b.entry
        · subst i; simp [d]
        · simp [d, i, Ne.symm i]
      · rw [if_neg d]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, fun j => by simp [d]⟩
  obtain ⟨⟨c1, c2, c3, c4, c5, c6⟩, c7, c8⟩ := hq
  have hs : q.stack = pass tt rest := c7.trans a1
  refine ⟨q, ⟨tt, it, w64_wraps _, w64_wraps _, ⟨c1.trans a2, c2.trans a3, c3.trans a4, c4.trans a5, c5.trans a6, c6.trans a7⟩, fun h => by rw [hs, h]; rfl,
    fun b l h => ⟨w64 (b.subt + tt), w64_wraps _, by rw [hs, h]; rfl⟩, fun j => ⟨fun h => by rw [c8, g2, h]; rfl, fun e h => ?_⟩⟩, hf⟩
  refine ⟨if j = k then addTime tt it e else e, _, by rw [c8, g2, h]; rfl, fun i => by rw [if_pos i]; exact addTime_ended tt it e, fun i => by rw [if_neg i], ?_⟩
  have hcalls : (if j = k then addTime tt it e else e).calls = e.calls := by
    split
    · exact (addTime_ended tt it e).2.1
    · rfl
  refine ⟨fun m => ?_, fun m s hs' => ?_⟩
  · rcases m with m | m
    · dsimp only; rw [if_neg m]
    · dsimp only; split
      · unfold endSub; rw [hcalls, m]
      · rfl
  · dsimp only; rw [if_pos m]
    refine ⟨e.calls.set k (addSubTime tt it s), addSubTime tt it s, ?_, addSubTime_ended tt it s, fun i => ?_⟩
    · unfold endSub; rw [hcalls, hs']
    · rw [PstatsMod.get_set]
      by_cases i' : i = k
      · rw [if_pos i'.symm, if_pos i']
      · rw [if_neg (Ne.symm i'), if_neg i']
theorem leave_law : LeaveLaw @leave := by
  intro ω W p k w
  refine ⟨fun h => ?_, fun h c rest hs => ⟨fun hn => ?_, fun hn t r v ht => ?_⟩⟩
  · unfold leave
    by_cases a : p.active ≠ 0
    · rw [if_pos a]
    · rw [if_neg a, (h.resolve_left a)]
  · unfold leave; rw [if_neg (by omega), hs]; simp only [hn]
  · obtain ⟨q, a, b⟩ := stop_law ω W p c rest k w t r v ht
    refine ⟨q, a, ?_⟩
    unfold leave; rw [if_neg (by omega), hs]
    rcases d : p.entries.get k with _ | e
    · exact absurd d hn
    · exact b
theorem stopped_len {p q : Prof} {c rest k t} (h : Stopped p q c rest k t) : q.stack.length = rest.length := by
  obtain ⟨tt, it, -, -, -, a, b, -⟩ := h
  rcases rest with _ | ⟨x, l⟩
  · rw [a rfl]
  · obtain ⟨s, -, e⟩ := b x l rfl; rw [e]; rfl
theorem flush_law : FlushLaw @flush := by
  intro ω W p w
  generalize hn : p.stack.length = n
  induction n generalizing p w with
  | zero => have := List.length_eq_zero_iff.1 hn; exact ⟨p, w, rfl, .done p w this, this⟩
  | succ n ih =>
    rcases hs : p.stack with _ | ⟨c, rest⟩
    · rw [hs] at hn; cases hn
    rcases ht : callTimer W p w with ⟨t, r, v⟩
    obtain ⟨q, a, b⟩ := stop_law ω W p c rest c.entry w t r v ht
    have hl : q.stack.length = n := by rw [stopped_len a]; rw [hs] at hn; simpa using hn
    obtain ⟨q', v', e, f, g⟩ := ih q v hl
    exact ⟨q', v', by simp only [flush, hs, b, e], .next p w c rest t r v q q' v' hs ht a f, g⟩
end PyLean.CoreLibs.LsprofMod

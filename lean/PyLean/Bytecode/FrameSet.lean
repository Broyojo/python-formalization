import PyLean.Bytecode.FrameLines
import PyLean.Bytecode.FrameMark

/-!
`frame_lineno_set_impl` (`Objects/frameobject.c:1651-1843`, 3.15.2), the setter of
`frame.f_lineno`: every check in order, the choice of the target, and what is done to the frame.
Only which jumps are accepted or refused, and the frame an accepted one leaves; running the frame
afterwards is not part of it.
-/

namespace PyLean.Bytecode.FrameObj

open PyLean.Bytecode

/-- What the setter reads of the code object. -/
structure CodeInfo where
  code : Array Unit'
  exctable : Array Nat
  linetable : Array Nat
  firstLine : Int

/-- What the setter reads and writes of the frame, over the objects `α`: `localsplus`, the
evaluation stack with its top first (`none` is `NULL`), `tstate->exc_info->exc_value`, whether the
frame is that of a suspended generator, `lasti`, `f_lineno`, and the unit of `instr_ptr`; `rest` is
everything else, for the warning to change. -/
structure SetState (σ α : Type) where
  locals : List (Option α)
  stack : List (Option α)
  excValue : Option α
  suspended : Bool
  lasti : Nat
  lineno : Int
  instr : Nat
  rest : σ
  deriving DecidableEq

/-- The value assigned: an exact `int`, or anything else (`True` and subclasses too). -/
inductive LinenoArg where
  | int (n : Int)
  | other

inductive SetErr (ε : Type) where
  | err (cls msg : String)
  | raised (x : ε)
  /-- -1 without an exception. -/
  | silent
  deriving DecidableEq

/-- What the setter meets outside the frame: `None`; whether `PyMem_New` fails in `marklines`;
the exception of `mark_stacks` when `_PyCode_GetCode` or its `PyMem_New` fails; and
`PyErr_WarnFormat`, which runs the warning filters and hooks, arbitrary code that may change the
frame, and raises when the filter says "error". -/
structure SetWorld (σ α ε : Type) where
  pyNone : α
  linesNull : Bool
  stacksFail : Option ε
  warn : String → SetState σ α → SetState σ α × Option ε

variable {σ α ε : Type}

/-- The `switch` on the event, :1672-1711, for an event that is not negative
(`PY_MONITORING_EVENT_*`, Include/cpython/monitoring.h). -/
def eventError (ev : Int) : Option (SetErr ε) :=
  match ev with
  | 1 | 7 | 18 | 8 | 9 | 5 | 3 => none
  | 0 => some (.err "ValueError" "can't jump from the 'call' trace event of a new frame")
  | 4 | 16 => some (.err "ValueError" "can't jump during a call")
  | 2 | 13 | 14 | 11 | 17 | 6 | 12 => some (.err "ValueError" "can only jump from a 'line' trace event")
  | _ => some (.err "SystemError" "unexpected event type")

/-- `exc == Py_None ? NULL : exc`, :1834. -/
def excOf [DecidableEq α] (none_ : α) (popped : Option α) : Option α :=
  if popped = some none_ then none else popped

/-- The `while (start_stack > best_stack)` loop, :1825-1839. -/
def popLoop [DecidableEq α] (none_ : α) (best : Int) : Nat → Int → SetState σ α → SetState σ α
  | 0, _, s => s
  | fuel + 1, start, s =>
    if start > best then
      let popped := s.stack.head?.join
      let s := { s with stack := s.stack.tail }
      let s := if topOfStack start = Except then { s with excValue := excOf none_ popped } else s
      popLoop none_ best fuel (popValue start) s
    else s

/-- The text of the warning, :1807-1809. -/
def unboundText (unbound : Nat) : String :=
  s!"assigning None to {unbound} unbound local{if unbound = 1 then "" else "s"}"

/-- :1821-1842. -/
def finishJump [DecidableEq α] (w : SetWorld σ α ε) (s : SetState σ α) (suspended : Bool) (start best : Int) (addr : Nat) :
    SetState σ α :=
  let start := if suspended then popValue start else start
  { popLoop w.pyNone best 64 start s with lineno := 0, instr := addr }

/-- `frame_lineno_set_impl(self, value)` with `what_event` = `ev`: the state it leaves, and its
exception. -/
def setLineno [DecidableEq α] (w : SetWorld σ α ε) (c : CodeInfo) (ev : Int) (s : SetState σ α) (value : LinenoArg) :
    SetState σ α × Option (SetErr ε) :=
  match value with
  | .other => (s, some (.err "ValueError" "lineno must be an integer"))
  | .int value =>
    let suspended := s.suspended
    if ev < 0 then (s, some (.err "ValueError" "f_lineno can only be set in a trace function"))
    else
      match eventError ev with
      | some e => (s, some e)
      | none =>
        if value > INT_MAX ∨ value < -INT_MAX - 1 then (s, some (.err "ValueError" "lineno out of range"))
        else if value < c.firstLine then
          (s, some (.err "ValueError" s!"line {value} comes before the current code block"))
        else if w.linesNull then (s, some .silent)
        else
          let lines := marklines c.linetable c.firstLine c.code.size
          let newLine := firstLineNotBefore lines value
          if newLine < 0 then (s, some (.err "ValueError" s!"line {value} comes after the current code block"))
          else
            match w.stacksFail with
            | some x => (s, some (.raised x))
            | none =>
              let stacks := markStacks c.code c.exctable
              let start := stacks.getD s.lasti UNINITIALIZED
              match chooseTarget stacks lines newLine start with
              | .error msg => (s, some (.err "ValueError" msg))
              | .ok addr best =>
                let unbound := s.locals.countP Option.isNone
                if unbound ≠ 0 then
                  match w.warn (unboundText unbound) s with
                  | (s, some x) => (s, some (.raised x))
                  | (s, none) =>
                    let s := { s with locals := s.locals.map fun l => some (l.getD w.pyNone) }
                    (finishJump w s suspended start best addr, none)
                else (finishJump w s suspended start best addr, none)

/-! ## The specification -/

/-- The message when no unit of the line can be a target; `target` is the stack of the first. -/
def refusal (start target : Int) : String :=
  if start = OVERFLOWED then "stack to deep to analyze"
  else if start = UNINITIALIZED then "can't jump from unreachable code"
  else explainIncompatible target

/-- Unit `i` starts the line and the current stack can become its stack. -/
def Candidate (stacks : Stacks) (lines : Array Int) (newLine start : Int) (i : Nat) : Prop :=
  i < lines.size ∧ lines.getD i (-1) = newLine ∧ compatibleStack start (stacks.getD i UNINITIALIZED) = true

/-- The candidate with the greatest stack, the first of them. -/
def IsBest (stacks : Stacks) (lines : Array Int) (newLine start : Int) (b : Nat) : Prop :=
  Candidate stacks lines newLine start b ∧ ∀ i, Candidate stacks lines newLine start i →
    stacks.getD i UNINITIALIZED ≤ stacks.getD b UNINITIALIZED ∧
    (i < b → stacks.getD i UNINITIALIZED < stacks.getD b UNINITIALIZED)

/-- The frame after the jump to unit `b`, with stack `best` there, from the stack `start` (of
which a suspended frame has already given its top away): the fewest entries are popped that bring
`start` to `best` or below it; each popped entry of kind `Except`, in order, becomes the handled
exception (`None` clears it); `f_lineno` is 0 and `instr_ptr` is at `b`. -/
def Jumped [DecidableEq α] (none_ : α) (s : SetState σ α) (start best : Int) (b : Nat) (out : SetState σ α) : Prop :=
  ∃ n : Nat, start / 8 ^ n ≤ best ∧ (∀ j < n, best < start / (8 : Int) ^ j) ∧
    out = { s with
      stack := s.stack.drop n
      excValue := (List.range n).foldl (fun e i =>
        if peek start (i + 1) = Except then excOf none_ (s.stack[i]?.join) else e) s.excValue
      lineno := 0, instr := b }

/-- `frame.f_lineno = value`, for every value, event, code and frame. The checks come in this
order, each with its exact text, and nothing is changed by a refusal: an exact `int`; a trace
function is running; the event allows it; the value fits an `int`; it is not before the first line
of the code; some line of the code is not before it (the smallest one is taken); some unit that
starts that line has a stack the current one can become (the message is that of the current stack,
or else of the first such unit). Then the target is the unit with the greatest such stack, the
first one of them. Unbound locals are counted and warned about, with the plural; if the warning
raises, that is the result and no local is bound and nothing popped; else each local unbound after
the warning is bound to `None`. Then the frame is as `Jumped` says. A failing allocation of
`marklines` gives -1 without an exception, one of `mark_stacks` its exception. -/
def SetLinenoSpec (F : ∀ {σ α ε : Type} [DecidableEq α], SetWorld σ α ε → CodeInfo → Int → SetState σ α → LinenoArg →
    SetState σ α × Option (SetErr ε)) : Prop :=
  ∀ (σ α ε : Type) [DecidableEq α] (w : SetWorld σ α ε) (c : CodeInfo) (ev : Int) (s : SetState σ α),
    F w c ev s .other = (s, some (.err "ValueError" "lineno must be an integer")) ∧
    ∀ n : Int,
      (ev < 0 → F w c ev s (.int n) = (s, some (.err "ValueError" "f_lineno can only be set in a trace function"))) ∧
      (ev = 0 → F w c ev s (.int n) = (s, some (.err "ValueError" "can't jump from the 'call' trace event of a new frame"))) ∧
      (ev ∈ [4, 16] → F w c ev s (.int n) = (s, some (.err "ValueError" "can't jump during a call"))) ∧
      (ev ∈ [2, 6, 11, 12, 13, 14, 17] → F w c ev s (.int n) = (s, some (.err "ValueError" "can only jump from a 'line' trace event"))) ∧
      (ev ∈ [10, 15] ∨ 18 < ev → F w c ev s (.int n) = (s, some (.err "SystemError" "unexpected event type"))) ∧
      (ev ∈ [1, 3, 5, 7, 8, 9, 18] →
        (n < -2147483648 ∨ 2147483647 < n → F w c ev s (.int n) = (s, some (.err "ValueError" "lineno out of range"))) ∧
        (-2147483648 ≤ n → n ≤ 2147483647 →
          (n < c.firstLine → F w c ev s (.int n) = (s, some (.err "ValueError" s!"line {n} comes before the current code block"))) ∧
          (c.firstLine ≤ n →
            (w.linesNull = true → F w c ev s (.int n) = (s, some .silent)) ∧
            (w.linesNull = false → ∀ lines newLine, lines = marklines c.linetable c.firstLine c.code.size →
              newLine = firstLineNotBefore lines n →
              (newLine < 0 → F w c ev s (.int n) = (s, some (.err "ValueError" s!"line {n} comes after the current code block"))) ∧
              (0 ≤ newLine →
                (∀ x, w.stacksFail = some x → F w c ev s (.int n) = (s, some (.raised x))) ∧
                (w.stacksFail = none → ∀ stacks start, stacks = markStacks c.code c.exctable →
                  start = stacks.getD s.lasti UNINITIALIZED →
                  ((∀ i, ¬ Candidate stacks lines newLine start i) →
                    ∀ f < lines.size, lines.getD f (-1) = newLine → (∀ i < f, lines.getD i (-1) ≠ newLine) →
                      F w c ev s (.int n) = (s, some (.err "ValueError" (refusal start (stacks.getD f UNINITIALIZED))))) ∧
                  (∀ b, IsBest stacks lines newLine start b →
                    (s.locals.countP Option.isNone = 0 →
                      ∃ s', F w c ev s (.int n) = (s', none) ∧
                        Jumped w.pyNone s (if s.suspended then popValue start else start) (stacks.getD b UNINITIALIZED) b s') ∧
                    (∀ k, s.locals.countP Option.isNone = k → 0 < k →
                      ∀ s1 r, w.warn s!"assigning None to {k} unbound local{if k = 1 then "" else "s"}" s = (s1, r) →
                      (∀ x, r = some x → F w c ev s (.int n) = (s1, some (.raised x))) ∧
                      (r = none → ∃ s', F w c ev s (.int n) = (s', none) ∧
                        Jumped w.pyNone { s1 with locals := s1.locals.map fun l => some (l.getD w.pyNone) }
                          (if s.suspended then popValue start else start) (stacks.getD b UNINITIALIZED) b s')))))))))

def SetLinenoAll : Prop := SetLinenoSpec setLineno

/-! ## The loop over the units -/

section
variable (stacks : Stacks) (lines : Array Int) (newLine start : Int)

/-- Before unit `n`. -/
def ChoiceInv (n : Nat) (c : Choice) : Prop :=
  ((∀ i < n, ¬ Candidate stacks lines newLine start i) ∧ c.best = OVERFLOWED ∧ (c.err = -1 ∨ c.err = 1) ∧
    ((∀ i < n, lines.getD i (-1) ≠ newLine) → c.err = -1) ∧
    (c.err = -1 → (∀ i < n, lines.getD i (-1) ≠ newLine) ∨ start = OVERFLOWED ∨ start = UNINITIALIZED) ∧
    ∀ f < n, lines.getD f (-1) = newLine → (∀ i < f, lines.getD i (-1) ≠ newLine) →
      c.msg = refusal start (stacks.getD f UNINITIALIZED)) ∨
  (c.err = 0 ∧ c.addr < n ∧ c.best = stacks.getD c.addr UNINITIALIZED ∧ Candidate stacks lines newLine start c.addr ∧
    ∀ i < n, Candidate stacks lines newLine start i → stacks.getD i UNINITIALIZED ≤ c.best ∧
      (i < c.addr → stacks.getD i UNINITIALIZED < c.best))

theorem compat_nonneg {a b : Int} (h : compatibleStack a b = true) : 0 ≤ a ∧ 0 ≤ b := by
  refine Classical.byContradiction fun hn => ?_
  unfold compatibleStack at h
  rw [ite_eq_left (by simp; omega)] at h
  exact absurd h (by decide)

theorem choose_inv : ∀ n ≤ lines.size,
    ChoiceInv stacks lines newLine start n ((List.range n).foldl (chooseStep stacks lines newLine start) {}) := by
  intro n
  induction n with
  | zero =>
    intro _
    exact .inl ⟨fun i h => by omega, rfl, .inl rfl, fun _ => rfl, fun _ => .inl fun i h => by omega, fun f h => by omega⟩
  | succ n ih =>
    intro hn
    have ih := ih (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize (List.range n).foldl (chooseStep stacks lines newLine start) {} = c at ih
    have below : ∀ {P : Nat → Prop}, (∀ i < n, P i) → P n → ∀ i < n + 1, P i := fun h h' i hi => by
      by_cases e : i = n
      · subst e; exact h'
      · exact h i (by omega)
    unfold chooseStep
    by_cases hl : lines.getD n (-1) = newLine
    case neg =>
      rw [ite_eq_right hl]
      have hnc : ¬ Candidate stacks lines newLine start n := fun h => hl h.2.1
      rcases ih with ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5⟩
      · refine .inl ⟨below h1 hnc, h2, h3, fun h => h4 fun i hi => h i (by omega), fun h => ?_, fun f hf hfl hff => ?_⟩
        · exact (h5 h).imp (fun h => below h hl) id
        · exact h6 f (by have : f ≠ n := fun e => hl (e ▸ hfl); omega) hfl hff
      · exact .inr ⟨h1, by omega, h3, h4, below h5 fun h => absurd h hnc⟩
    case pos =>
      rw [ite_eq_left hl]
      dsimp only
      by_cases hc : compatibleStack start (stacks.getD n UNINITIALIZED) = true
      · rw [ite_eq_left hc]
        have hcn : Candidate stacks lines newLine start n := ⟨by omega, hl, hc⟩
        have h0 := (compat_nonneg hc).2
        rcases ih with ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5⟩
        · rw [ite_eq_left (by rw [h2]; unfold OVERFLOWED; omega)]
          exact .inr ⟨rfl, by simp, rfl, hcn,
            below (fun i hi h => absurd h (h1 i hi)) fun _ => ⟨Int.le_refl _, fun h => absurd h (Nat.lt_irrefl _)⟩⟩
        · by_cases hg : stacks.getD n UNINITIALIZED > c.best
          · rw [ite_eq_left hg]
            refine .inr ⟨rfl, by simp, rfl, hcn, below (fun i hi h => ?_) fun _ => ⟨Int.le_refl _, fun h => absurd h (Nat.lt_irrefl _)⟩⟩
            have := h5 i hi h
            dsimp only
            exact ⟨by omega, fun _ => by omega⟩
          · rw [ite_eq_right hg]
            exact .inr ⟨rfl, by dsimp only; omega, h3, h4, below h5 fun _ => ⟨by dsimp only; omega, fun h => by dsimp only at h; omega⟩⟩
      · rw [ite_eq_right hc]
        have hnc : ¬ Candidate stacks lines newLine start n := fun h => hc h.2.2
        rcases ih with ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4, h5⟩
        · -- the first unit of the line, or a later one
          by_cases he : c.err < 0
          · have he' : c.err = -1 := by omega
            rw [ite_eq_left he]
            have first : ∀ f < n + 1, lines.getD f (-1) = newLine → (∀ i < f, lines.getD i (-1) ≠ newLine) →
                start ≠ OVERFLOWED → start ≠ UNINITIALIZED → f = n := by
              intro f hf hfl _ hs1 hs2
              rcases h5 he' with h | h | h
              · exact Classical.byContradiction fun hne => h f (by omega) hfl
              · exact absurd h hs1
              · exact absurd h hs2
            by_cases s1 : start = OVERFLOWED
            · rw [ite_eq_left s1]
              refine .inl ⟨below h1 hnc, h2, h3, fun h => absurd hl (h n (by omega)), fun _ => .inr (.inl s1), fun f _ _ _ => ?_⟩
              unfold refusal; rw [ite_eq_left s1]
            · rw [ite_eq_right s1]
              by_cases s2 : start = UNINITIALIZED
              · rw [ite_eq_left s2]
                refine .inl ⟨below h1 hnc, h2, h3, fun h => absurd hl (h n (by omega)), fun _ => .inr (.inr s2), fun f _ _ _ => ?_⟩
                unfold refusal; rw [ite_eq_right s1, ite_eq_left s2]
              · rw [ite_eq_right s2]
                refine .inl ⟨below h1 hnc, h2, .inr rfl, fun h => absurd hl (h n (by omega)),
                  fun h => absurd h (show ¬ (1 : Int) = -1 by decide), fun f hf hfl hff => ?_⟩
                have := first f hf hfl hff s1 s2
                subst this
                unfold refusal; rw [ite_eq_right s1, ite_eq_right s2]
          · rw [ite_eq_right he]
            refine .inl ⟨below h1 hnc, h2, h3, fun h => absurd hl (h n (by omega)), fun h => by omega, fun f hf hfl hff => ?_⟩
            refine h6 f ?_ hfl hff
            refine Classical.byContradiction fun hge => ?_
            have hfn : f = n := by omega
            subst hfn
            exact he (by rw [h4 hff]; decide)
        · rw [ite_eq_right (by omega)]
          exact .inr ⟨h1, by omega, h3, h4, below h5 fun h => absurd h hnc⟩

/-- What the loop decides. -/
theorem choose_spec :
    ((∀ i, ¬ Candidate stacks lines newLine start i) → ∀ f < lines.size, lines.getD f (-1) = newLine →
      (∀ i < f, lines.getD i (-1) ≠ newLine) →
      chooseTarget stacks lines newLine start = .error (refusal start (stacks.getD f UNINITIALIZED))) ∧
    ∀ b, IsBest stacks lines newLine start b →
      chooseTarget stacks lines newLine start = .ok b (stacks.getD b UNINITIALIZED) := by
  have h := choose_inv stacks lines newLine start lines.size (Nat.le_refl _)
  unfold chooseTarget
  generalize (List.range lines.size).foldl (chooseStep stacks lines newLine start) {} = c at h
  dsimp only
  constructor
  · intro hn f hf hfl hff
    rcases h with ⟨_, _, h3, _, _, h6⟩ | ⟨_, _, _, h4, _⟩
    · rw [ite_eq_left (by omega), h6 f hf hfl hff]
    · exact absurd h4 (hn _)
  · intro b hb
    rcases h with ⟨h1, _⟩ | ⟨h1, h2, h3, h4, h5⟩
    · exact absurd hb.1 (h1 b hb.1.1)
    · rw [ite_eq_right (by omega)]
      have x := h5 b hb.1.1 hb.1
      have y := hb.2 _ h4
      rw [h3] at x
      have : c.addr = b := by
        rcases Nat.lt_trichotomy c.addr b with h | h | h
        · have := y.2 h; omega
        · exact h
        · have := x.2 h; omega
      rw [h3, this]

/-- One of the two cases holds. -/
theorem best_or_none : (∀ i, ¬ Candidate stacks lines newLine start i) ∨ ∃ b, IsBest stacks lines newLine start b := by
  have h := choose_inv stacks lines newLine start lines.size (Nat.le_refl _)
  rcases h with ⟨h1, _⟩ | ⟨_, _, h3, h4, h5⟩
  · exact .inl fun i hi => h1 i hi.1 hi
  · exact .inr ⟨_, h4, fun i hi => by rw [← h3]; exact h5 i hi.1 hi⟩

end

/-! ## The popping -/

theorem peek_div (s : Int) (j : Nat) : topOfStack (s / 8 ^ j) = peek s (j + 1) := by
  rw [topOfStack_eq, peek_eq, Nat.add_sub_cancel, pow3]

theorem popLoop_step [DecidableEq α] (none_ : α) (best : Int) (fuel : Nat) (start : Int) (s : SetState σ α) :
    popLoop none_ best (fuel + 1) start s =
      if start > best then
        popLoop none_ best fuel (popValue start) (if topOfStack start = Except then
          { s with stack := s.stack.tail, excValue := excOf none_ s.stack.head?.join } else { s with stack := s.stack.tail })
      else s := rfl

theorem popLoop_spec [DecidableEq α] (none_ : α) (s : SetState σ α) (best : Int) (hb : 0 ≤ best) (start : Int) :
    ∀ (fuel j : Nat), 0 ≤ start → start < 8 ^ (fuel + j) → (∀ i < j, best < start / (8 : Int) ^ i) →
    ∃ n : Nat, start / 8 ^ n ≤ best ∧ (∀ i < n, best < start / (8 : Int) ^ i) ∧
      popLoop none_ best fuel (start / 8 ^ j) { s with
        stack := s.stack.drop j
        excValue := (List.range j).foldl (fun e i =>
          if peek start (i + 1) = Except then excOf none_ (s.stack[i]?.join) else e) s.excValue } =
      { s with
        stack := s.stack.drop n
        excValue := (List.range n).foldl (fun e i =>
          if peek start (i + 1) = Except then excOf none_ (s.stack[i]?.join) else e) s.excValue } := by
  intro fuel
  induction fuel with
  | zero =>
    intro j h0 h1 h2
    refine ⟨j, ?_, h2, rfl⟩
    rw [Nat.zero_add] at h1
    rw [Int.ediv_eq_zero_of_lt h0 h1]; exact hb
  | succ fuel ih =>
    intro j h0 h1 h2
    by_cases h : start / 8 ^ j > best
    · obtain ⟨n, a, b, e⟩ := ih (j + 1) h0 (by rw [show fuel + (j + 1) = fuel + 1 + j by omega]; exact h1) (by
        intro i hi
        by_cases hij : i = j
        · subst hij; exact h
        · exact h2 i (by omega))
      refine ⟨n, a, b, ?_⟩
      rw [← e, popLoop_step, ite_eq_left h, popValue_pow]
      dsimp only
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, peek_div, List.tail_drop, List.head?_drop]
      by_cases hx : peek start (j + 1) = Except
      · rw [ite_eq_left hx, ite_eq_left hx]
      · rw [ite_eq_right hx, ite_eq_right hx]
    · refine ⟨j, by omega, h2, ?_⟩
      unfold popLoop
      rw [ite_eq_right h]

theorem finish_jumped [DecidableEq α] (w : SetWorld σ α ε) (s : SetState σ α) (susp : Bool) (start best : Int)
    (addr : Nat) (hb : 0 ≤ best) (h0 : 0 ≤ start) (h1 : start < 2 ^ 63) :
    Jumped w.pyNone s (if susp then popValue start else start) best addr (finishJump w s susp start best addr) := by
  have hs : 0 ≤ (if susp then popValue start else start) ∧ (if susp then popValue start else start) < 2 ^ 63 := by
    cases susp
    · exact ⟨h0, h1⟩
    · simp only [ite_true, popValue_eq]; omega
  unfold finishJump
  dsimp only
  generalize (if susp then popValue start else start) = st at hs
  obtain ⟨n, a, b, e⟩ := popLoop_spec w.pyNone s best hb st 64 0 hs.1 (Int.lt_trans hs.2 (by decide)) (by omega)
  refine ⟨n, a, b, ?_⟩
  simp only [Int.pow_zero, Int.ediv_one, List.drop_zero, List.range_zero, List.foldl_nil] at e
  rw [e]

/-! ## The stacks are `int64_t` values -/

theorem i64_push {s : Int} (h : I64 s) {k : Nat} (hk : k < 8) : I64 (pushValue s k) := by
  have := pushValueAll_proven s k h hk
  by_cases hh : 0 ≤ s ∧ s < 2 ^ 60
  · rw [this.1 hh.1 hh.2]; unfold I64; omega
  · rw [this.2 (by omega)]; unfold I64; decide

theorem i64_pop {s : Int} (h : I64 s) : I64 (popValue s) := by
  rw [popValue_eq]; unfold I64 at h ⊢; omega

theorem i64_fold {β : Type} (f : Int → β → Int) (hf : ∀ s b, I64 s → I64 (f s b)) : ∀ (l : List β) (s : Int),
    I64 s → I64 (l.foldl f s) := by
  intro l
  induction l with
  | nil => intro s h; exact h
  | cons b l ih => intro s h; exact ih _ (hf s b h)

theorem i64_delta {s : Int} (h : I64 s) (d : Int) : I64 (applyDelta s d) := by
  unfold applyDelta
  by_cases hd : d < 0
  · rw [ite_eq_left hd]; exact i64_fold _ (fun _ _ h => i64_pop h) _ _ h
  · rw [ite_eq_right hd]; exact i64_fold _ (fun _ _ h => i64_push h (by decide)) _ _ h

theorem i64_swap (s : Int) (n : Nat) : I64 (stackSwap s n) := by
  rw [stackSwap_eq]; unfold I64; omega

theorem i64_peek (s : Int) (n : Nat) : peek s n < 8 := by rw [peek_eq]; omega

theorem i64_level {s : Int} (h : I64 s) (l : Nat) : I64 (popToLevel s l) := by
  unfold popToLevel
  by_cases hl : (l == 0) = true
  · rw [ite_eq_left hl]; unfold I64; decide
  · rw [ite_eq_right hl]
    have : ∀ (M : Int) (n : Nat) (s : Int), I64 s → I64 (popToLevel.go M n s) := by
      intro M n
      induction n with
      | zero => intro s h; exact h
      | succ n ih =>
        intro s h
        unfold popToLevel.go
        by_cases hc : s > M
        · rw [ite_eq_left hc]; exact ih _ (i64_pop h)
        · rw [ite_eq_right hc]; exact h
    exact this _ _ _ h

/-- Every stack `mark_stacks` writes is an `int64_t`, well formed code or not. -/
def AllI64 (st : Stacks) : Prop := ∀ p, I64 (at? st p)

theorem all_set {st : Stacks} (h : AllI64 st) (i : Nat) {v : Int} (hv : I64 v) : AllI64 (setS st i v) := by
  intro p
  rw [at_set]
  by_cases hc : i = p ∧ p < st.size
  · rw [ite_eq_left hc]; exact hv
  · rw [ite_eq_right hc]; exact h p

theorem flow_i64 (I : Instr) {s : Int} (h : I64 s) : ∀ w ∈ flow I s, I64 w.2 := by
  have hI : Iterator < 8 := by decide
  have hO : Object < 8 := by decide
  have hN : Null < 8 := by decide
  have hE : Except < 8 := by decide
  intro w hw
  unfold flow at hw
  split at hw <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hw <;>
    first
    | (rcases hw with rfl | rfl <;> first | exact i64_pop h | exact i64_push h hO | exact h)
    | (subst hw; first
        | exact i64_push (i64_push (i64_pop h) hI) hI
        | exact i64_push (i64_pop h) hI
        | exact i64_pop (i64_pop h)
        | exact i64_push h hE
        | exact i64_push h hN
        | exact i64_push h (i64_peek _ _)
        | exact i64_pop h
        | exact i64_swap _ _
        | exact i64_delta h _
        | exact h
        | (dsimp only; split <;> first
            | exact i64_push (i64_push (i64_pop h) hO) hN | exact i64_push (i64_push h hO) hN | exact i64_push h hO | exact h))

theorem all_writes (ws : List (Nat × Int)) (hw : ∀ w ∈ ws, I64 w.2) : ∀ {st : Stacks}, AllI64 st → AllI64 (writes ws st) := by
  intro st h p
  rcases writes_or ws st p with e | e
  · rw [e]; exact h p
  · exact hw _ e

theorem scan_i64 (code : Array Unit') (len : Nat) : ∀ (fuel i : Nat) (st : Stacks) (todo : Bool), AllI64 st →
    AllI64 (scanCode code len fuel i st todo).1 := by
  intro fuel
  induction fuel with
  | zero => intro i st todo h; exact h
  | succ fuel ih =>
    intro i st todo h
    unfold scanCode
    by_cases hlt : i < len
    case neg => rw [ite_eq_right hlt]; exact h
    case pos =>
      rw [ite_eq_left hlt]
      dsimp only
      obtain ⟨_, _, _, e4⟩ := extLoop_eq code (at? st i) code.size i 0 st
      have h1 : AllI64 (extLoop code (st.getD i UNINITIALIZED) code.size i 0 st).2.2 := by
        intro p
        rw [e4 p]
        by_cases hc : i < p ∧ p ≤ (skipExt code code.size i 0).1 ∧ p < st.size
        · rw [ite_eq_left hc]; exact h i
        · rw [ite_eq_right hc]; exact h p
      generalize extLoop code (st.getD i UNINITIALIZED) code.size i 0 st = r at h1
      by_cases hu : (st.getD i UNINITIALIZED == UNINITIALIZED) = true
      · rw [ite_eq_left hu]; exact ih _ _ _ h1
      · rw [ite_eq_right hu]
        refine ih _ _ _ ?_
        have := markOne_eq ⟨r.1, (code.getD r.1 default).op, (r.2.1 <<< 8) ||| (code.getD r.1 default).arg,
          r.1 + (code.getD r.1 default).op.caches + 1⟩ (st.getD i UNINITIALIZED) r.2.2
        dsimp only at this
        rw [this]
        exact all_writes _ (flow_i64 _ (h i)) h1

theorem table_i64 (es : List ExcEntry) : ∀ (acc : Stacks × Bool), AllI64 acc.1 → AllI64 (es.foldl tableStep acc).1 := by
  induction es with
  | nil => intro acc h; exact h
  | cons e es ih =>
    intro acc h
    refine ih _ ?_
    unfold tableStep
    by_cases hc : (at? acc.1 e.start != UNINITIALIZED && at? acc.1 e.handler == UNINITIALIZED) = true
    · rw [ite_eq_left hc]
      refine all_set h _ ?_
      unfold ExcEntry.stack
      refine i64_push ?_ (by decide)
      by_cases hl : e.lasti = true
      · rw [ite_eq_left hl]; exact i64_push (i64_level (h _) _) (by decide)
      · rw [ite_eq_right hl]; exact i64_level (h _) _
    · rw [ite_eq_right hc]; exact h

theorem markStacks_i64 (code : Array Unit') (table : Array Nat) : AllI64 (markStacks code table) := by
  have go : ∀ (n : Nat) (st : Stacks), AllI64 st → AllI64 (markStacks.go code table code.size n st) := by
    intro n
    induction n with
    | zero => intro st h; exact h
    | succ n ih =>
      intro st h
      unfold markStacks.go
      dsimp only
      rw [scanTable_eq]
      have h2 := table_i64 (entriesFrom table table.size 0) (scanCode code code.size (code.size + 1) 0 st false)
        (scan_i64 code _ _ 0 st false h)
      by_cases ht : (List.foldl tableStep ((scanCode code code.size (code.size + 1) 0 st false).1,
          (scanCode code code.size (code.size + 1) 0 st false).2) (entriesFrom table table.size 0)).2 = true
      · rw [ite_eq_left ht]; exact ih _ h2
      · rw [ite_eq_right ht]; exact h2
  refine go _ _ fun p => ?_
  simp only [at?, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds, Array.getElem?_replicate]
  by_cases hp : 0 = p
  · subst hp; simp [I64, EMPTY_STACK]
  · by_cases h : p < code.size + 1 <;> simp [hp, h, I64, UNINITIALIZED]

theorem setLinenoAll_proven : SetLinenoAll := by
  intro σ α ε _ w c ev s
  refine ⟨rfl, fun n => ?_⟩
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · simp only [setLineno]; rw [ite_eq_left h]
  · subst h; rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · simp only [setLineno]
    rw [ite_eq_right (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; omega)]
    have : eventError ev = some (SetErr.err (ε := ε) "SystemError" "unexpected event type") := by
      unfold eventError
      split <;> first | rfl | (exfalso; revert h; decide)
    rw [this]
  · have he : ¬ ev < 0 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h; omega
    have hev : eventError (ε := ε) ev = none := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    simp only [setLineno]
    rw [ite_eq_right he, hev]
    dsimp only
    refine ⟨fun h => ?_, fun h1 h2 => ?_⟩
    · rw [ite_eq_left (by unfold INT_MAX; omega)]
    rw [ite_eq_right (by unfold INT_MAX; omega)]
    refine ⟨fun h => by rw [ite_eq_left h], fun h => ?_⟩
    rw [ite_eq_right (by omega)]
    refine ⟨fun h => by rw [ite_eq_left h], fun h => ?_⟩
    rw [ite_eq_right (by rw [h]; decide)]
    intro lines newLine hlines hnew
    subst hlines
    rw [← hnew]
    refine ⟨fun h => by rw [ite_eq_left h], fun h => ?_⟩
    rw [ite_eq_right (by omega)]
    refine ⟨fun x hx => by rw [hx], fun hx => ?_⟩
    rw [hx]
    dsimp only
    intro stacks start hst hstart
    subst hst
    rw [← hstart]
    obtain ⟨c1, c2⟩ := choose_spec (markStacks c.code c.exctable) (marklines c.linetable c.firstLine c.code.size) newLine start
    refine ⟨fun hn f hf hfl hff => by rw [c1 hn f hf hfl hff], fun b hb => ?_⟩
    rw [c2 b hb]
    dsimp only
    obtain ⟨p1, p2⟩ := compat_nonneg hb.1.2.2
    have p3 : start < 2 ^ 63 := by rw [hstart]; exact (markStacks_i64 c.code c.exctable s.lasti).2
    refine ⟨fun hz => ?_, fun k hk hpos s1 r hw => ⟨fun x hr => ?_, fun hr => ?_⟩⟩
    · rw [ite_eq_right (by omega)]
      exact ⟨_, rfl, finish_jumped w s _ _ _ _ p2 p1 p3⟩
    · have hw : w.warn (unboundText k) s = (s1, r) := hw
      rw [hk, ite_eq_left (by omega), hw, hr]
    · have hw : w.warn (unboundText k) s = (s1, r) := hw
      rw [hk, ite_eq_left (by omega), hw, hr]
      exact ⟨_, rfl, finish_jumped w _ _ _ _ _ p2 p1 p3⟩

theorem jumped_unique [DecidableEq α] {none_ : α} {s : SetState σ α} {start best : Int} {b : Nat} {x y : SetState σ α}
    (hx : Jumped none_ s start best b x) (hy : Jumped none_ s start best b y) : x = y := by
  obtain ⟨n, a1, a2, a3⟩ := hx
  obtain ⟨m, b1, b2, b3⟩ := hy
  have : n = m := least_unique (P := fun j => start / (8 : Int) ^ j ≤ best) a1 b1
    (fun j hj => by have := a2 j hj; omega) (fun j hj => by have := b2 j hj; omega)
  subst this
  rw [a3, b3]

/-- The statement leaves one function. -/
theorem setLineno_unique {F : ∀ {σ α ε : Type} [DecidableEq α], SetWorld σ α ε → CodeInfo → Int → SetState σ α → LinenoArg →
    SetState σ α × Option (SetErr ε)} (hF : SetLinenoSpec F) {σ α ε : Type} [DecidableEq α] (w : SetWorld σ α ε)
    (c : CodeInfo) (ev : Int) (s : SetState σ α) (v : LinenoArg) : F w c ev s v = setLineno w c ev s v := by
  have a := hF σ α ε w c ev s
  have b := setLinenoAll_proven σ α ε w c ev s
  cases v with
  | other => exact a.1.trans b.1.symm
  | int n =>
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := a.2 n
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := b.2 n
    by_cases e1 : ev < 0
    · exact (a1 e1).trans (b1 e1).symm
    by_cases e2 : ev = 0
    · exact (a2 e2).trans (b2 e2).symm
    by_cases e3 : ev ∈ [4, 16]
    · exact (a3 e3).trans (b3 e3).symm
    by_cases e4 : ev ∈ [2, 6, 11, 12, 13, 14, 17]
    · exact (a4 e4).trans (b4 e4).symm
    by_cases e5 : ev ∈ [10, 15] ∨ 18 < ev
    · exact (a5 e5).trans (b5 e5).symm
    have e6 : ev ∈ [1, 3, 5, 7, 8, 9, 18] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at e3 e4 e5 ⊢; omega
    have a := a6 e6
    have b := b6 e6
    by_cases r : n < -2147483648 ∨ 2147483647 < n
    · exact (a.1 r).trans (b.1 r).symm
    have a := a.2 (by omega) (by omega)
    have b := b.2 (by omega) (by omega)
    by_cases f : n < c.firstLine
    · exact (a.1 f).trans (b.1 f).symm
    have a := a.2 (by omega)
    have b := b.2 (by omega)
    cases l : w.linesNull with
    | true => exact (a.1 l).trans (b.1 l).symm
    | false =>
      have a := a.2 l _ _ rfl rfl
      have b := b.2 l _ _ rfl rfl
      have hfl := firstLineAll_proven (marklines c.linetable c.firstLine c.code.size) n
      generalize marklines c.linetable c.firstLine c.code.size = lines at a b hfl
      generalize firstLineNotBefore lines n = newLine at a b hfl
      by_cases g : newLine < 0
      · exact (a.1 g).trans (b.1 g).symm
      have a := a.2 (by omega)
      have b := b.2 (by omega)
      cases m : w.stacksFail with
      | some x => exact (a.1 x m).trans (b.1 x m).symm
      | none =>
        have a := a.2 m _ _ rfl rfl
        have b := b.2 m _ _ rfl rfl
        generalize markStacks c.code c.exctable = stacks at a b
        rcases best_or_none stacks lines newLine (stacks.getD s.lasti UNINITIALIZED) with hn | ⟨t, ht⟩
        · -- the line was found in the table, so some unit has it, and there is a first one
          have hex : ∃ f, f < lines.size ∧ lines.getD f (-1) = newLine := by
            rcases hfl with ⟨h, _⟩ | ⟨h, _⟩
            · omega
            · obtain ⟨f, hf, e⟩ := List.getElem_of_mem h
              have hf' : f < lines.size := by simpa using hf
              exact ⟨f, hf', by simpa [Array.getD, hf'] using e⟩
          have least : ∀ k f, f ≤ k → f < lines.size → lines.getD f (-1) = newLine →
              ∃ f < lines.size, lines.getD f (-1) = newLine ∧ ∀ i < f, lines.getD i (-1) ≠ newLine := by
            intro k
            induction k with
            | zero => intro f h h1 h2; exact ⟨f, h1, h2, fun i hi => by omega⟩
            | succ k ih =>
              intro f h h1 h2
              by_cases hc : ∀ i < f, lines.getD i (-1) ≠ newLine
              · exact ⟨f, h1, h2, hc⟩
              · obtain ⟨i, hi⟩ := Classical.not_forall.1 hc
                obtain ⟨hi, hi'⟩ := Classical.not_imp.1 hi
                exact ih i (by omega) (by omega) (Classical.not_not.1 hi')
          obtain ⟨f, h1, h2⟩ := hex
          obtain ⟨f, h1, h2, h3⟩ := least f f (Nat.le_refl _) h1 h2
          exact (a.1 hn f h1 h2 h3).trans (b.1 hn f h1 h2 h3).symm
        · have a := a.2 t ht
          have b := b.2 t ht
          by_cases z : s.locals.countP Option.isNone = 0
          · obtain ⟨x, x1, x2⟩ := a.1 z
            obtain ⟨y, y1, y2⟩ := b.1 z
            exact x1.trans (by rw [jumped_unique x2 y2]; exact y1.symm)
          · have a := a.2 _ rfl (by omega) _ _ rfl
            have b := b.2 _ rfl (by omega) _ _ rfl
            cases r : (w.warn s!"assigning None to {s.locals.countP Option.isNone} unbound local{if s.locals.countP Option.isNone = 1 then "" else "s"}" s).2 with
            | some x => exact (a.1 x r).trans (b.1 x r).symm
            | none =>
              obtain ⟨x, x1, x2⟩ := a.2 r
              obtain ⟨y, y1, y2⟩ := b.2 r
              exact x1.trans (by rw [jumped_unique x2 y2]; exact y1.symm)

/-! ## Every refusal raises -/

/-- A failing `frame.f_lineno = n` has an exception set. False: `marklines` returns `NULL` without
one when it cannot allocate its array (:1588-1591), and the setter returns -1 (:1741-1744). -/
def SetLinenoRaises : Prop :=
  ∀ (w : SetWorld Unit Nat Nat) (c : CodeInfo) (ev : Int) (s : SetState Unit Nat) (v : LinenoArg),
    (setLineno w c ev s v).2 ≠ some .silent

/-! ## Wrong functions -/

section Wrong

/-- Two units on line 1, two on line 2: `LOAD_SMALL_INT 1`, `POP_TOP`, `LOAD_SMALL_INT 1`,
`RETURN_VALUE`, with a range for each unit on the lines 1, 2, 3, 3. -/
def lineCode : CodeInfo where
  code := #[⟨.LOAD_SMALL_INT, 1⟩, ⟨.POP_TOP, 0⟩, ⟨.LOAD_SMALL_INT, 1⟩, ⟨.RETURN_VALUE, 0⟩]
  exctable := #[]
  linetable := #[0xd0, 0, 0, 0xd8, 0, 0, 0xd9, 0, 0]
  firstLine := 1

/-- At `POP_TOP`, with one value on the stack and one unbound local. -/
def lineFrame : SetState Unit Nat :=
  { locals := [none], stack := [some 7], excValue := none, suspended := false, lasti := 1, lineno := 2, instr := 1, rest := () }

/-- `None` is 0; a warning raises 9. -/
def strictWorld : SetWorld Unit Nat Nat := { pyNone := 0, linesNull := false, stacksFail := none, warn := fun _ s => (s, some 9) }
def quietWorld : SetWorld Unit Nat Nat := { strictWorld with warn := fun _ s => (s, none) }

/-- What the setter does there: line 1 is unit 0, where the stack is empty, so the value goes. -/
theorem line_one : setLineno quietWorld lineCode 5 lineFrame (.int 1) =
    ({ lineFrame with locals := [some 0], stack := [], lineno := 0, instr := 0 }, none) := by decide +kernel

theorem setLinenoRaises_refuted : ¬ SetLinenoRaises := fun h =>
  h { quietWorld with linesNull := true } lineCode 5 lineFrame (.int 1) (by decide +kernel)

/-- Takes any value for a number. -/
def setAnyValue {σ α ε : Type} [DecidableEq α] (w : SetWorld σ α ε) (c : CodeInfo) (ev : Int) (s : SetState σ α) :
    LinenoArg → SetState σ α × Option (SetErr ε)
  | .other => setLineno w c ev s (.int 1)
  | v => setLineno w c ev s v
/-- Looks at the range before the event. -/
def setRangeFirst {σ α ε : Type} [DecidableEq α] (w : SetWorld σ α ε) (c : CodeInfo) (ev : Int) (s : SetState σ α) :
    LinenoArg → SetState σ α × Option (SetErr ε)
  | .int n => if n > INT_MAX then (s, some (.err "ValueError" "lineno out of range")) else setLineno w c ev s (.int n)
  | v => setLineno w c ev s v
/-- Allows every event. -/
def setAnyEvent {σ α ε : Type} [DecidableEq α] (w : SetWorld σ α ε) (c : CodeInfo) (ev : Int) (s : SetState σ α)
    (v : LinenoArg) : SetState σ α × Option (SetErr ε) := setLineno w c (if ev < 0 then ev else 5) s v
/-- Goes on when the warning raises. -/
def setNoRaise {σ α ε : Type} [DecidableEq α] (w : SetWorld σ α ε) (c : CodeInfo) (ev : Int) (s : SetState σ α)
    (v : LinenoArg) : SetState σ α × Option (SetErr ε) :=
  setLineno { w with warn := fun t s => ((w.warn t s).1, none) } c ev s v
/-- Leaves the stack as it is. -/
def setNoPop {σ α ε : Type} [DecidableEq α] (w : SetWorld σ α ε) (c : CodeInfo) (ev : Int) (s : SetState σ α)
    (v : LinenoArg) : SetState σ α × Option (SetErr ε) :=
  ({ (setLineno w c ev s v).1 with stack := s.stack }, (setLineno w c ev s v).2)
/-- Leaves unbound locals unbound. -/
def setNoBind {σ α ε : Type} [DecidableEq α] (w : SetWorld σ α ε) (c : CodeInfo) (ev : Int) (s : SetState σ α)
    (v : LinenoArg) : SetState σ α × Option (SetErr ε) :=
  ({ (setLineno w c ev s v).1 with locals := s.locals }, (setLineno w c ev s v).2)

theorem not_setAnyValue : ¬ SetLinenoSpec setAnyValue := fun h =>
  absurd (setLineno_unique h quietWorld lineCode 5 lineFrame .other) (by decide +kernel)
theorem not_setRangeFirst : ¬ SetLinenoSpec setRangeFirst := fun h =>
  absurd (setLineno_unique h quietWorld lineCode (-1) lineFrame (.int (2 ^ 31))) (by decide +kernel)
theorem not_setAnyEvent : ¬ SetLinenoSpec setAnyEvent := fun h =>
  absurd (setLineno_unique h quietWorld lineCode 2 lineFrame (.int 1)) (by decide +kernel)
theorem not_setNoRaise : ¬ SetLinenoSpec setNoRaise := fun h =>
  absurd (setLineno_unique h strictWorld lineCode 5 lineFrame (.int 1)) (by decide +kernel)
theorem not_setNoPop : ¬ SetLinenoSpec setNoPop := fun h =>
  absurd (setLineno_unique h quietWorld lineCode 5 lineFrame (.int 1)) (by decide +kernel)
theorem not_setNoBind : ¬ SetLinenoSpec setNoBind := fun h =>
  absurd (setLineno_unique h quietWorld lineCode 5 lineFrame (.int 1)) (by decide +kernel)

end Wrong

end PyLean.Bytecode.FrameObj

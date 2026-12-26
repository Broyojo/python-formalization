import PyLean.Bytecode.FrameStack

/-!
`mark_stacks` (`Objects/frameobject.c:1315-1531`, 3.15.2) for every code and exception table: the
stacks it finds are those of the paths through the code (`Reach`). The two arrays it allocates are
taken to be allocated (`frame_lineno_set_impl` in `FrameSet.lean` has the failures).
-/

namespace PyLean.Bytecode.FrameObj

open PyLean.Bytecode

/-! ## The specification -/

/-- The unit of the opcode of the instruction that starts at `j`, after its `EXTENDED_ARG`
prefixes, and the argument of the prefixes. -/
def skipExt (code : Array Unit') : Nat → Nat → Nat → Nat × Nat
  | 0, j, a => (j, a)
  | k + 1, j, a =>
    match code[j]? with
    | some u => if u.op == .EXTENDED_ARG then skipExt code k (j + 1) ((a <<< 8) ||| u.arg) else (j, a)
    | none => (j, a)

/-- An instruction: the unit of its opcode, the opcode, the whole argument, and the unit after its
inline caches. -/
structure Instr where
  at_ : Nat
  op : Op
  arg : Nat
  next : Nat

def instrAt (code : Array Unit') (i : Nat) : Instr :=
  let r := skipExt code code.size i 0
  let u := code.getD r.1 default
  { at_ := r.1, op := u.op, arg := (r.2 <<< 8) ||| u.arg, next := r.1 + u.op.caches + 1 }

/-- Where control goes after an instruction that starts with the stack `s`, with the stack there.
Nothing after `RETURN_VALUE`, `RAISE_VARARGS` and `RERAISE`; an opcode with no line of its own
goes on with its stack effect, whose pushes are objects. -/
def flow (I : Instr) (s : Int) : List (Nat × Int) :=
  match I.op with
  | .POP_JUMP_IF_FALSE | .POP_JUMP_IF_TRUE | .POP_JUMP_IF_NONE | .POP_JUMP_IF_NOT_NONE =>
    [(I.next + I.arg, popValue s), (I.next, popValue s)]
  | .SEND => [(I.arg + I.at_ + 1 + 1, s), (I.next, s)]
  | .JUMP_FORWARD => [(I.arg + I.at_ + 1, s)]
  | .JUMP_BACKWARD | .JUMP_BACKWARD_NO_INTERRUPT => [(I.next - I.arg, s)]
  | .GET_ITER => [(I.next, pushValue (pushValue (popValue s) Iterator) Iterator)]
  | .GET_AITER => [(I.next, pushValue (popValue s) Iterator)]
  | .FOR_ITER => [(I.next, pushValue s Object), (I.arg + 1 + 1 + I.at_, pushValue s Object)]
  | .END_ASYNC_FOR => [(I.next, popValue (popValue s))]
  | .PUSH_EXC_INFO => [(I.next, pushValue s Except)]
  | .POP_EXCEPT => [(I.next, popValue s)]
  | .RETURN_VALUE | .RAISE_VARARGS | .RERAISE => []
  | .PUSH_NULL => [(I.next, pushValue s Null)]
  | .LOAD_GLOBAL =>
    [(I.next, if I.arg &&& 1 != 0 then pushValue (pushValue s Object) Null else pushValue s Object)]
  | .LOAD_ATTR => [(I.next, if I.arg &&& 1 != 0 then pushValue (pushValue (popValue s) Object) Null else s)]
  | .SWAP => [(I.next, stackSwap s I.arg)]
  | .COPY => [(I.next, pushValue s (peek s I.arg))]
  | _ => [(I.next, applyDelta s (stackEffect I.op I.arg))]

/-- The units where an instruction starts, prefixes included. -/
inductive Start (code : Array Unit') : Nat → Prop
  | zero : Start code 0
  | next {i : Nat} : Start code i → i < code.size → Start code (instrAt code i).next

/-- An entry of the exception table. -/
structure ExcEntry where
  start : Nat
  handler : Nat
  level : Nat
  lasti : Bool

/-- The entries of an exception table in order. -/
def entriesFrom (t : Array Nat) : Nat → Nat → List ExcEntry
  | 0, _ => []
  | fuel + 1, p =>
    if p < t.size then
      let a := parseVarint t p
      let b := parseVarint t a.2
      let c := parseVarint t b.2
      let d := parseVarint t c.2
      { start := a.1, handler := c.1, level := d.1 >>> 1, lasti := d.1 &&& 1 != 0 } :: entriesFrom t fuel d.2
    else []

def excEntries (t : Array Nat) : List ExcEntry := entriesFrom t t.size 0

/-- The stack of a handler: the lowest `level` entries of the stack at the start of its range, the
instruction offset when asked for, and the exception. -/
def ExcEntry.stack (e : ExcEntry) (s : Int) : Int :=
  pushValue (if e.lasti then pushValue (popToLevel s e.level) Lasti else popToLevel s e.level) Except

/-- `Reach code table i s`: some path from the first instruction, with an empty stack, comes to
unit `i` with the stack `s`. The units after an `EXTENDED_ARG` prefix have the stack of their
instruction. -/
inductive Reach (code : Array Unit') (table : Array Nat) : Nat → Int → Prop
  | entry : Reach code table 0 EMPTY_STACK
  | ext {i p : Nat} {s : Int} : Start code i → i < code.size → Reach code table i s →
      i < p → p ≤ (instrAt code i).at_ → Reach code table p s
  | step {i j : Nat} {s s' : Int} : Start code i → i < code.size → Reach code table i s →
      (j, s') ∈ flow (instrAt code i) s → Reach code table j s'
  | handler {e : ExcEntry} {s : Int} : e ∈ excEntries table → Reach code table e.start s →
      Reach code table e.handler (e.stack s)

/-- What the compiler guarantees, and what the asserts at the jumps and handlers rest on: control
goes to starts of instructions only, and the units in the exception table are in the code. -/
def WellFormed (code : Array Unit') (table : Array Nat) : Prop :=
  (∀ i, Start code i → i < code.size → ∀ s, ∀ w ∈ flow (instrAt code i) s, Start code w.1) ∧
  ∀ e ∈ excEntries table, Start code e.handler ∧ e.handler < code.size ∧ e.start < code.size

/-- `mark_stacks(code, len)`: one stack for each unit and one more. A unit has a stack only if a
path comes there, and then the stack of such a path; it has one if any path comes there; so a unit
that no path reaches is `UNINITIALIZED`. Where all paths to a unit have one stack, which is what
the asserts `stacks[j] == UNINITIALIZED || stacks[j] == ...` say of compiled code, the stack of the
unit is that one. -/
def MarkStacksSpec (F : Array Unit' → Array Nat → Array Int) : Prop :=
  ∀ (code : Array Unit') (table : Array Nat), WellFormed code table →
    (F code table).size = code.size + 1 ∧
    (∀ i ≤ code.size, (F code table).getD i UNINITIALIZED ≠ UNINITIALIZED →
      Reach code table i ((F code table).getD i UNINITIALIZED)) ∧
    (∀ i ≤ code.size, ∀ s, Reach code table i s → (F code table).getD i UNINITIALIZED ≠ UNINITIALIZED) ∧
    ((∀ i s s', Reach code table i s → Reach code table i s' → s = s') →
      ∀ i ≤ code.size, ∀ s, Reach code table i s → (F code table).getD i UNINITIALIZED = s)

def MarkStacksAll : Prop := MarkStacksSpec markStacks

/-! ## Arrays of stacks -/

abbrev at? (st : Stacks) (p : Nat) : Int := st.getD p UNINITIALIZED

theorem at_set (st : Stacks) (i : Nat) (v : Int) (p : Nat) :
    at? (setS st i v) p = if i = p ∧ p < st.size then v else at? st p := by
  simp only [at?, setS, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases h : i = p
  · subst h
    by_cases h2 : i < st.size
    · simp [h2]
    · simp [h2]
  · simp [h]

theorem at_out (st : Stacks) (p : Nat) (h : st.size ≤ p) : at? st p = UNINITIALIZED := by
  simp [at?, Array.getD_eq_getD_getElem?, Array.getElem?_eq_none h]

@[simp] theorem size_set (st : Stacks) (i : Nat) (v : Int) : (setS st i v).size = st.size := by simp [setS]

def writes (ws : List (Nat × Int)) (st : Stacks) : Stacks := ws.foldl (fun st w => setS st w.1 w.2) st

theorem writes_size (ws : List (Nat × Int)) : ∀ st, (writes ws st).size = st.size := by
  induction ws with
  | nil => intro st; rfl
  | cons w ws ih => intro st; exact (ih _).trans (size_set ..)

theorem writes_or (ws : List (Nat × Int)) : ∀ st p, at? (writes ws st) p = at? st p ∨ (p, at? (writes ws st) p) ∈ ws := by
  induction ws with
  | nil => intro st p; exact .inl rfl
  | cons w ws ih =>
    intro st p
    have e : writes (w :: ws) st = writes ws (setS st w.1 w.2) := rfl
    rw [e]
    rcases ih (setS st w.1 w.2) p with h | h
    · rw [h, at_set]
      by_cases hc : w.1 = p ∧ p < st.size
      · rw [ite_eq_left hc]; right; rw [← hc.1]; exact List.mem_cons_self ..
      · rw [ite_eq_right hc]; exact .inl rfl
    · exact .inr (List.mem_cons_of_mem _ h)

theorem writes_keep (ws : List (Nat × Int)) (hv : ∀ w ∈ ws, w.2 ≠ UNINITIALIZED) : ∀ st p,
    at? st p ≠ UNINITIALIZED → at? (writes ws st) p ≠ UNINITIALIZED := by
  intro st p h
  rcases writes_or ws st p with e | e
  · rw [e]; exact h
  · exact hv _ e

theorem writes_hit (ws : List (Nat × Int)) (hv : ∀ w ∈ ws, w.2 ≠ UNINITIALIZED) : ∀ st, ∀ w ∈ ws,
    w.1 < st.size → at? (writes ws st) w.1 ≠ UNINITIALIZED := by
  induction ws with
  | nil => intro st w h; simp at h
  | cons x ws ih =>
    intro st w hw hs
    have e : writes (x :: ws) st = writes ws (setS st x.1 x.2) := rfl
    have hv' : ∀ w ∈ ws, w.2 ≠ UNINITIALIZED := fun w h => hv w (List.mem_cons_of_mem _ h)
    rw [e]
    rcases List.mem_cons.1 hw with rfl | hw
    · refine writes_keep ws hv' _ _ ?_
      rw [at_set, ite_eq_left ⟨rfl, hs⟩]; exact hv _ (List.mem_cons_self ..)
    · exact ih hv' _ w hw (by simpa using hs)

/-! ## The values -/

theorem push_ge {s : Int} (h : -1 ≤ s) (k : Nat) : -1 ≤ pushValue s k := by
  unfold pushValue
  by_cases hc : WILL_OVERFLOW ≤ asU64 s
  · rw [ite_eq_left hc]; decide
  · rw [ite_eq_right hc]
    unfold WILL_OVERFLOW asU64 at hc
    omega

theorem pop_ge {s : Int} (h : -1 ≤ s) : -1 ≤ popValue s := by rw [popValue_eq]; omega

theorem swap_ge (s : Int) (n : Nat) : -1 ≤ stackSwap s n := by
  rw [stackSwap_eq]
  exact Int.le_trans (by decide) (Int.emod_nonneg _ (by decide))

theorem foldl_ge {β : Type} (f : Int → β → Int) (hf : ∀ s b, -1 ≤ s → -1 ≤ f s b) : ∀ (l : List β) (s : Int),
    -1 ≤ s → -1 ≤ l.foldl f s := by
  intro l
  induction l with
  | nil => intro s h; exact h
  | cons b l ih => intro s h; exact ih _ (hf s b h)

theorem delta_ge {s : Int} (h : -1 ≤ s) (d : Int) : -1 ≤ applyDelta s d := by
  unfold applyDelta
  by_cases hd : d < 0
  · rw [ite_eq_left hd]; exact foldl_ge _ (fun _ _ h => pop_ge h) _ _ h
  · rw [ite_eq_right hd]; exact foldl_ge _ (fun _ _ h => push_ge h _) _ _ h

theorem level_ge {s : Int} (h : -1 ≤ s) (l : Nat) : -1 ≤ popToLevel s l := by
  unfold popToLevel
  by_cases hl : (l == 0) = true
  · rw [ite_eq_left hl]; decide
  · rw [ite_eq_right hl]
    have : ∀ (M : Int) (n : Nat) (s : Int), -1 ≤ s → -1 ≤ popToLevel.go M n s := by
      intro M n
      induction n with
      | zero => intro s h; exact h
      | succ n ih =>
        intro s h
        unfold popToLevel.go
        by_cases hc : s > M
        · rw [ite_eq_left hc]; exact ih _ (pop_ge h)
        · rw [ite_eq_right hc]; exact h
    exact this _ _ _ h

theorem entry_ge (e : ExcEntry) {s : Int} (h : -1 ≤ s) : -1 ≤ e.stack s := by
  unfold ExcEntry.stack
  refine push_ge ?_ _
  by_cases hc : e.lasti = true
  · rw [ite_eq_left hc]; exact push_ge (level_ge h _) _
  · rw [ite_eq_right hc]; exact level_ge h _

theorem flow_ge (I : Instr) {s : Int} (h : -1 ≤ s) : ∀ w ∈ flow I s, -1 ≤ w.2 := by
  intro w hw
  unfold flow at hw
  split at hw <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hw <;>
    first
    | (rcases hw with rfl | rfl <;> first | exact pop_ge h | exact push_ge h _ | exact h)
    | (subst hw; first
        | exact push_ge (push_ge (pop_ge h) _) _
        | exact push_ge (pop_ge h) _
        | exact pop_ge (pop_ge h)
        | exact push_ge h _
        | exact pop_ge h
        | exact swap_ge _ _
        | exact delta_ge h _
        | exact h
        | (dsimp only; split <;> first | exact push_ge (push_ge (pop_ge h) _) _ | exact push_ge (push_ge h _) _ | exact push_ge h _ | exact h))

theorem ge_ne {s : Int} (h : -1 ≤ s) : s ≠ UNINITIALIZED := by unfold UNINITIALIZED; omega

theorem reach_ge {code : Array Unit'} {table : Array Nat} {i : Nat} {s : Int} (h : Reach code table i s) : -1 ≤ s := by
  induction h with
  | entry => decide
  | ext _ _ _ _ _ ih => exact ih
  | step _ _ _ hf ih => exact flow_ge _ ih _ hf
  | handler _ _ ih => exact entry_ge _ ih

/-! ## The positions -/

def isBack : Op → Bool
  | .JUMP_BACKWARD | .JUMP_BACKWARD_NO_INTERRUPT => true
  | _ => false

theorem flow_back (I : Instr) (s : Int) (h : isBack I.op = true) : flow I s = [(I.next - I.arg, s)] := by
  unfold isBack at h
  unfold flow
  split at h
  · rename_i e; rw [e]
  · rename_i e; rw [e]
  · exact absurd h (by decide)

theorem markOne_eq (I : Instr) (s : Int) (st : Stacks) :
    markOne I.op I.arg I.at_ I.next s st = (writes (flow I s) st,
      isBack I.op && (at? st (I.next - I.arg) == UNINITIALIZED && decide (I.next - I.arg < I.at_))) := by
  obtain ⟨a, op, arg, next⟩ := I
  by_cases h : (arg &&& 1 != 0) = true
  · cases op <;> first | rfl | (simp only [markOne, flow, h, ite_true, writes, isBack, Bool.false_and]; rfl)
  · cases op <;> first | rfl | (simp only [markOne, flow, h, ite_false, writes, isBack, Bool.false_and]; rfl)

theorem flow_pos (I : Instr) (s t : Int) : ∀ w ∈ flow I s, ∃ v, (w.1, v) ∈ flow I t := by
  intro w hw
  unfold flow at hw ⊢
  split at hw <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢ <;>
    first
    | (rcases hw with rfl | rfl <;> first | exact ⟨_, .inl rfl⟩ | exact ⟨_, .inr rfl⟩)
    | (subst hw; exact ⟨_, rfl⟩)

theorem instr_next (code : Array Unit') (i : Nat) :
    (instrAt code i).next = (instrAt code i).at_ + (instrAt code i).op.caches + 1 := rfl

theorem flow_fwd (code : Array Unit') (i : Nat) (s : Int) (h : isBack (instrAt code i).op = false) :
    ∀ w ∈ flow (instrAt code i) s, (instrAt code i).next ≤ w.1 := by
  have hn := instr_next code i
  generalize instrAt code i = I at h hn
  obtain ⟨a, op, arg, next⟩ := I
  dsimp only at h hn
  subst hn
  intro w hw
  unfold flow at hw
  dsimp only at hw
  split at hw <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hw <;>
    first
    | (exact absurd h (by decide))
    | (rcases hw with rfl | rfl <;> simp only [Op.caches] <;> omega)
    | (subst hw; simp only [Op.caches] <;> omega)
    | (subst hw; exact Nat.le_refl _)

theorem skipExt_ge (code : Array Unit') : ∀ (k j a : Nat), j ≤ (skipExt code k j a).1 := by
  intro k
  induction k with
  | zero => intro j a; exact Nat.le_refl _
  | succ k ih =>
    intro j a
    unfold skipExt
    cases code[j]? with
    | none => exact Nat.le_refl _
    | some u =>
      dsimp only
      by_cases h : (u.op == .EXTENDED_ARG) = true
      · rw [ite_eq_left h]; exact Nat.le_trans (Nat.le_succ j) (ih _ _)
      · rw [ite_eq_right h]; exact Nat.le_refl _

theorem at_ge (code : Array Unit') (i : Nat) : i ≤ (instrAt code i).at_ := skipExt_ge code _ _ _

theorem next_gt (code : Array Unit') (i : Nat) : (instrAt code i).at_ < (instrAt code i).next := by
  rw [instr_next]; omega

theorem extLoop_eq (code : Array Unit') (s : Int) : ∀ (k j a : Nat) (st : Stacks),
    (extLoop code s k j a st).1 = (skipExt code k j a).1 ∧ (extLoop code s k j a st).2.1 = (skipExt code k j a).2 ∧
    (extLoop code s k j a st).2.2.size = st.size ∧
    ∀ p, at? (extLoop code s k j a st).2.2 p =
      if j < p ∧ p ≤ (skipExt code k j a).1 ∧ p < st.size then s else at? st p := by
  intro k
  induction k with
  | zero =>
    intro j a st
    refine ⟨rfl, rfl, rfl, fun p => ?_⟩
    have : ¬ (j < p ∧ p ≤ (skipExt code 0 j a).1 ∧ p < st.size) := by simp only [skipExt]; omega
    rw [ite_eq_right this]; rfl
  | succ k ih =>
    intro j a st
    have stop : ∀ p, ¬ (j < p ∧ p ≤ j ∧ p < st.size) := fun p => by omega
    have stay : extLoop code s (k + 1) j a st = (j, a, st) → skipExt code (k + 1) j a = (j, a) →
        (extLoop code s (k + 1) j a st).1 = (skipExt code (k + 1) j a).1 ∧
        (extLoop code s (k + 1) j a st).2.1 = (skipExt code (k + 1) j a).2 ∧
        (extLoop code s (k + 1) j a st).2.2.size = st.size ∧
        ∀ p, at? (extLoop code s (k + 1) j a st).2.2 p =
          if j < p ∧ p ≤ (skipExt code (k + 1) j a).1 ∧ p < st.size then s else at? st p := by
      intro x y
      simp only [x, y]
      exact ⟨trivial, trivial, trivial, fun p => by rw [ite_eq_right (stop p)]⟩
    cases hc : code[j]? with
    | none => exact stay (by simp only [extLoop, hc]) (by simp only [skipExt, hc])
    | some u =>
      by_cases h : (u.op == .EXTENDED_ARG) = true
      · have x : extLoop code s (k + 1) j a st = extLoop code s k (j + 1) ((a <<< 8) ||| u.arg) (setS st (j + 1) s) := by
          simp only [extLoop, hc, h, ite_true]
        have y : skipExt code (k + 1) j a = skipExt code k (j + 1) ((a <<< 8) ||| u.arg) := by
          simp only [skipExt, hc, h, ite_true]
        simp only [x, y]
        obtain ⟨h1, h2, h3, h4⟩ := ih (j + 1) ((a <<< 8) ||| u.arg) (setS st (j + 1) s)
        refine ⟨h1, h2, h3.trans (size_set ..), fun p => ?_⟩
        rw [h4 p, at_set, size_set]
        have hg := skipExt_ge code k (j + 1) ((a <<< 8) ||| u.arg)
        generalize (skipExt code k (j + 1) ((a <<< 8) ||| u.arg)).1 = e at hg
        by_cases c1 : j + 1 < p ∧ p ≤ e ∧ p < st.size
        · rw [ite_eq_left c1, ite_eq_left ⟨by omega, c1.2⟩]
        · rw [ite_eq_right c1]
          by_cases c2 : j + 1 = p ∧ p < st.size
          · rw [ite_eq_left c2, ite_eq_left (by omega)]
          · rw [ite_eq_right c2, ite_eq_right (by omega)]
      · exact stay (by simp only [extLoop, hc, h, ite_false]; rfl) (by simp only [skipExt, hc, h, ite_false]; rfl)

/-- No instruction starts inside another. -/
theorem start_step {code : Array Unit'} : ∀ (n i p : Nat), i + p ≤ n → Start code i → Start code p → i < p →
    (instrAt code i).next ≤ p := by
  intro n
  induction n with
  | zero => intro i p h _ _ hlt; omega
  | succ n ih =>
    intro i p h hi hp hlt
    cases hp with
    | zero => omega
    | @next q hq hql =>
      have hqn : q < (instrAt code q).next := Nat.lt_of_le_of_lt (at_ge code q) (next_gt code q)
      rcases Nat.lt_trichotomy i q with c | c | c
      · exact Nat.le_trans (ih i q (by omega) hi hq c) (Nat.le_of_lt hqn)
      · subst c; exact Nat.le_refl _
      · have := ih q i (by omega) hq hi c; omega

/-! ## One pass over the instructions -/

section
variable (code : Array Unit') (table : Array Nat)

/-- Every stack found so far is that of a path. -/
def Sound (st : Stacks) : Prop := st.size = code.size + 1 ∧ ∀ p, at? st p = UNINITIALIZED ∨ Reach code table p (at? st p)

/-- An instruction that has a stack keeps one. -/
def Mono (st st' : Stacks) : Prop := ∀ p, Start code p → at? st p ≠ UNINITIALIZED → at? st' p ≠ UNINITIALIZED

/-- Some instruction got its first stack. -/
def Progress (st st' : Stacks) : Prop :=
  ∃ p ≤ code.size, Start code p ∧ at? st p = UNINITIALIZED ∧ at? st' p ≠ UNINITIALIZED

/-- The successors of the instruction at `q` have stacks if it has one. -/
def Closed (st : Stacks) (q : Nat) : Prop := at? st q ≠ UNINITIALIZED →
  (∀ s, ∀ w ∈ flow (instrAt code q) s, w.1 ≤ code.size → at? st w.1 ≠ UNINITIALIZED) ∧
  ∀ p, q < p → p ≤ (instrAt code q).at_ → p ≤ code.size → at? st p ≠ UNINITIALIZED

variable {code table}

theorem Mono.trans {a b c : Stacks} (h : Mono code a b) (h' : Mono code b c) : Mono code a c :=
  fun p hp hn => h' p hp (h p hp hn)

theorem scan_inv (wf : WellFormed code table) : ∀ (fuel i : Nat) (st : Stacks) (todo : Bool),
    Start code i → code.size < fuel + i → Sound code table st →
    let r := scanCode code code.size fuel i st todo
    Sound code table r.1 ∧ Mono code st r.1 ∧ (r.2 = true → todo = true ∨ Progress code st r.1) ∧
    (∀ p, ¬ Start code p → p < i → at? r.1 p = at? st p) ∧
    (r.2 = false → todo = false ∧ (∀ p < i, Start code p → at? st p = UNINITIALIZED → at? r.1 p = UNINITIALIZED) ∧
      ∀ q, Start code q → i ≤ q → q < code.size → Closed code r.1 q) := by
  intro fuel
  induction fuel with
  | zero =>
    intro i st todo hi hf hs
    dsimp only [scanCode]
    exact ⟨hs, fun _ _ h => h, .inl, fun _ _ _ => rfl, fun h => ⟨h, fun _ _ _ h => h, fun q _ h1 h2 => by omega⟩⟩
  | succ fuel ih =>
    intro i st todo hi hf hs
    rcases Nat.lt_or_ge i code.size with hlt | hge
    case inr =>
      have hlt : ¬ i < code.size := by omega
      unfold scanCode
      rw [ite_eq_right hlt]
      exact ⟨hs, fun _ _ h => h, .inl, fun _ _ _ => rfl, fun h => ⟨h, fun _ _ _ h => h, fun q _ h1 h2 => by omega⟩⟩
    obtain ⟨e1, e2, e3, e4⟩ := extLoop_eq code (at? st i) code.size i 0 st
    have hstep : scanCode code code.size (fuel + 1) i st todo =
        (if (at? st i == UNINITIALIZED) = true then
          scanCode code code.size fuel (instrAt code i).next (extLoop code (at? st i) code.size i 0 st).2.2 todo
        else
          scanCode code code.size fuel (instrAt code i).next
            (markOne (instrAt code i).op (instrAt code i).arg (instrAt code i).at_ (instrAt code i).next (at? st i)
              (extLoop code (at? st i) code.size i 0 st).2.2).1
            (todo || (markOne (instrAt code i).op (instrAt code i).arg (instrAt code i).at_ (instrAt code i).next (at? st i)
              (extLoop code (at? st i) code.size i 0 st).2.2).2)) := by
      rw [scanCode, ite_eq_left hlt]
      simp only [instrAt, at?] at e1 e2 ⊢
      rw [e1, e2]
    rw [hstep]
    generalize (extLoop code (at? st i) code.size i 0 st).2.2 = st1 at e3 e4
    have e4 : ∀ p, at? st1 p = if i < p ∧ p ≤ (instrAt code i).at_ ∧ p < st.size then at? st i else at? st p := e4
    have hat := at_ge code i
    have hnx := next_gt code i
    have hns : Start code (instrAt code i).next := .next hi hlt
    -- the units after a prefix are not starts
    have inner : ∀ p, Start code p → i < p → ¬ p ≤ (instrAt code i).at_ := fun p hp h1 h2 => by
      have := start_step _ i p (Nat.le_refl _) hi hp h1; omega
    have keep1 : ∀ p, Start code p → at? st1 p = at? st p := fun p hp => by
      rw [e4, ite_eq_right (fun h => inner p hp h.1 h.2.1)]
    have low1 : ∀ p, p ≤ i → at? st1 p = at? st p := fun p hp => by rw [e4, ite_eq_right (by omega)]
    have sound1 : Sound code table st1 := by
      refine ⟨e3.trans hs.1, fun p => ?_⟩
      rw [e4]
      by_cases h : i < p ∧ p ≤ (instrAt code i).at_ ∧ p < st.size
      · rw [ite_eq_left h]
        rcases hs.2 i with hu | hr
        · exact .inl hu
        · exact .inr (.ext hi hlt hr h.1 h.2.1)
      · rw [ite_eq_right h]; exact hs.2 p
    by_cases hu : at? st i = UNINITIALIZED
    · rw [ite_eq_left (by simpa using hu)]
      obtain ⟨a, b, c, d, e⟩ := ih _ st1 todo hns (by omega) sound1
      refine ⟨a, fun p hp h => b p hp (by rw [keep1 p hp]; exact h), fun h => ?_, fun p hp h => ?_, fun h => ?_⟩
      · rcases c h with c | ⟨p, h1, h2, h3, h4⟩
        · exact .inl c
        · exact .inr ⟨p, h1, h2, by rw [← keep1 p h2]; exact h3, h4⟩
      · rw [d p hp (by omega), low1 p (by omega)]
      · obtain ⟨e1, e2, e3⟩ := e h
        refine ⟨e1, fun p hp hsp h => e2 p (by omega) hsp (by rw [low1 p (by omega)]; exact h), fun q hq h1 h2 => ?_⟩
        by_cases hqi : q = i
        · subst hqi
          intro hne
          exact absurd (e2 q (by omega) hq (by rw [low1 q (Nat.le_refl _)]; exact hu)) hne
        · exact e3 q hq (start_step _ i q (Nat.le_refl _) hi hq (by omega)) h2
    · rw [ite_eq_right (by simpa using hu), markOne_eq]
      dsimp only
      have hr : Reach code table i (at? st i) := (hs.2 i).resolve_left hu
      have hge := reach_ge hr
      generalize at? st i = s at hr hge hu e4
      have hv : ∀ w ∈ flow (instrAt code i) s, w.2 ≠ UNINITIALIZED := fun w hw => ge_ne (flow_ge _ hge w hw)
      have sound2 : Sound code table (writes (flow (instrAt code i) s) st1) := by
        refine ⟨(writes_size ..).trans sound1.1, fun p => ?_⟩
        rcases writes_or (flow (instrAt code i) s) st1 p with h | h
        · rw [h]; exact sound1.2 p
        · exact .inr (.step hi hlt hr h)
      have mono2 : ∀ p, at? st1 p ≠ UNINITIALIZED → at? (writes (flow (instrAt code i) s) st1) p ≠ UNINITIALIZED :=
        fun p => writes_keep _ hv st1 p
      -- a unit no edge goes to is left alone
      have miss : ∀ p, (∀ w ∈ flow (instrAt code i) s, w.1 ≠ p) →
          at? (writes (flow (instrAt code i) s) st1) p = at? st1 p := fun p h =>
        (writes_or _ st1 p).resolve_right fun h' => h _ h' rfl
      generalize hst2 : writes (flow (instrAt code i) s) st1 = st2 at sound2 mono2 miss
      have hit : ∀ w ∈ flow (instrAt code i) s, w.1 ≤ code.size → at? st2 w.1 ≠ UNINITIALIZED := fun w hw h => by
        rw [← hst2]; exact writes_hit _ hv st1 w hw (by rw [sound1.1]; omega)
      obtain ⟨a, b, c, d, e⟩ := ih (instrAt code i).next st2
        (todo || (isBack (instrAt code i).op && (at? st1 ((instrAt code i).next - (instrAt code i).arg) == UNINITIALIZED &&
          decide ((instrAt code i).next - (instrAt code i).arg < (instrAt code i).at_)))) hns (by omega) sound2
      refine ⟨a, fun p hp h => b p hp (mono2 p (by rw [keep1 p hp]; exact h)), fun h => ?_, fun p hp h => ?_, fun h => ?_⟩
      · rcases c h with c | ⟨p, h1, h2, h3, h4⟩
        · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at c
          rcases c with c | ⟨c1, c2, c3⟩
          · exact .inl c
          · -- a jump back to an instruction without a stack
            have hw : ((instrAt code i).next - (instrAt code i).arg, s) ∈ flow (instrAt code i) s := by
              rw [flow_back _ _ c1]; exact List.mem_cons_self ..
            have hsj := wf.1 i hi hlt s _ hw
            have hle : (instrAt code i).next - (instrAt code i).arg ≤ code.size := by
              refine Classical.byContradiction fun hgt => ?_
              have := inner _ hsj (by omega); omega
            exact .inr ⟨_, hle, hsj, by rw [← keep1 _ hsj]; exact c2, b _ hsj (hit _ hw hle)⟩
        · refine .inr ⟨p, h1, h2, ?_, h4⟩
          rw [← keep1 p h2]
          exact Classical.byContradiction fun hne => mono2 p hne h3
      · rw [d p hp (by omega), miss p (fun w hw he => hp (he ▸ wf.1 i hi hlt s w hw)), low1 p (by omega)]
      · obtain ⟨e1, e2, e3⟩ := e h
        simp only [Bool.or_eq_false_iff] at e1
        refine ⟨e1.1, fun p hp hsp h => e2 p (by omega) hsp ?_, fun q hq h1 h2 => ?_⟩
        · rw [miss p ?_, low1 p (by omega)]
          · exact h
          intro w hw he
          subst he
          cases hb : isBack (instrAt code i).op with
          | false => have := flow_fwd code i s hb w hw; omega
          | true =>
            rw [flow_back _ _ hb] at hw
            have hw := List.mem_singleton.1 hw
            subst hw
            have hb2 := e1.2
            rw [hb, low1 _ (by dsimp only at hp; omega), h] at hb2
            simp only [Bool.true_and, beq_self_eq_true, decide_eq_false_iff_not] at hb2
            dsimp only at hp
            omega
        · by_cases hqi : q = i
          · subst hqi
            intro _
            refine ⟨fun t w hw hle => ?_, fun p h1 h2 h3 => ?_⟩
            · obtain ⟨v, hv'⟩ := flow_pos _ t s w hw
              exact b _ (wf.1 q hi hlt t w hw) (hit (w.1, v) hv' hle)
            · have hnp : ¬ Start code p := fun hp => inner p hp h1 h2
              rw [d p hnp (by omega)]
              refine mono2 p ?_
              rw [e4, ite_eq_left ⟨h1, h2, by rw [hs.1]; omega⟩]
              exact hu
          · exact e3 q hq (start_step _ i q (Nat.le_refl _) hi hq (by omega)) h2

/-! ## One pass over the exception table -/

def tableStep (acc : Stacks × Bool) (e : ExcEntry) : Stacks × Bool :=
  if (at? acc.1 e.start != UNINITIALIZED && at? acc.1 e.handler == UNINITIALIZED) = true then
    (setS acc.1 e.handler (e.stack (at? acc.1 e.start)), true)
  else acc

theorem scanTable_eq (t : Array Nat) : ∀ (fuel p : Nat) (st : Stacks) (todo : Bool),
    scanTable t fuel p st todo = (entriesFrom t fuel p).foldl tableStep (st, todo) := by
  intro fuel
  induction fuel with
  | zero => intro p st todo; rfl
  | succ fuel ih =>
    intro p st todo
    unfold scanTable entriesFrom
    by_cases h : p < t.size
    · rw [ite_eq_left h, ite_eq_left h]
      simp only [List.foldl_cons]
      by_cases hc : (at? st (parseVarint t p).1 != UNINITIALIZED &&
          at? st (parseVarint t (parseVarint t (parseVarint t p).2).2).1 == UNINITIALIZED) = true
      · simp only [tableStep]
        rw [ite_eq_left hc, ite_eq_left hc, ih]; rfl
      · simp only [tableStep]
        rw [ite_eq_right hc, ite_eq_right hc, ih]
    · rw [ite_eq_right h, ite_eq_right h]; rfl

theorem table_inv (es : List ExcEntry) (hes : ∀ e ∈ es, e ∈ excEntries table)
    (wf : ∀ e ∈ es, Start code e.handler ∧ e.handler < code.size ∧ e.start < code.size) :
    ∀ (st : Stacks) (todo : Bool), Sound code table st →
    let r := es.foldl tableStep (st, todo)
    Sound code table r.1 ∧ Mono code st r.1 ∧ (r.2 = true → todo = true ∨ Progress code st r.1) ∧
    (r.2 = false → todo = false ∧ r.1 = st ∧ ∀ e ∈ es, at? st e.start ≠ UNINITIALIZED → at? st e.handler ≠ UNINITIALIZED) := by
  induction es with
  | nil => intro st todo hs; exact ⟨hs, fun _ _ h => h, .inl, fun h => ⟨h, rfl, by simp⟩⟩
  | cons e es ih =>
    intro st todo hs
    have ih := ih (fun e h => hes e (List.mem_cons_of_mem _ h)) (fun e h => wf e (List.mem_cons_of_mem _ h))
    have hw := wf e (List.mem_cons_self ..)
    simp only [List.foldl_cons]
    by_cases hc : (at? st e.start != UNINITIALIZED && at? st e.handler == UNINITIALIZED) = true
    · have ht : tableStep (st, todo) e = (setS st e.handler (e.stack (at? st e.start)), true) := by
        simp only [tableStep]; rw [ite_eq_left hc]
      rw [ht]
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hc
      have hr := (hs.2 e.start).resolve_left hc.1
      have hin : e.handler < st.size := by rw [hs.1]; omega
      have hv := ge_ne (entry_ge e (reach_ge hr))
      have sound1 : Sound code table (setS st e.handler (e.stack (at? st e.start))) := by
        refine ⟨(size_set ..).trans hs.1, fun p => ?_⟩
        rw [at_set]
        by_cases hp : e.handler = p ∧ p < st.size
        · rw [ite_eq_left hp, ← hp.1]; exact .inr (.handler (hes e (List.mem_cons_self ..)) hr)
        · rw [ite_eq_right hp]; exact hs.2 p
      have mono1 : Mono code st (setS st e.handler (e.stack (at? st e.start))) := by
        intro p _ h
        rw [at_set]
        by_cases hp : e.handler = p ∧ p < st.size
        · rw [ite_eq_left hp]; exact hv
        · rw [ite_eq_right hp]; exact h
      obtain ⟨a, b, _, d⟩ := ih _ true sound1
      refine ⟨a, mono1.trans b, fun _ => .inr ⟨e.handler, by omega, hw.1, hc.2, b _ hw.1 ?_⟩, fun h => ?_⟩
      · rw [at_set, ite_eq_left ⟨rfl, hin⟩]; exact hv
      · exact absurd (d h).1 (by decide)
    · have ht : tableStep (st, todo) e = (st, todo) := by simp only [tableStep]; rw [ite_eq_right hc]
      rw [ht]
      obtain ⟨a, b, c, d⟩ := ih st todo hs
      refine ⟨a, b, c, fun h => ⟨(d h).1, (d h).2.1, fun x hx => ?_⟩⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · intro h1 h2
        exact hc (by simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]; exact ⟨h1, h2⟩)
      · exact (d h).2.2 x hx

/-! ## The repetition -/

theorem countP_lt {α : Type} (p q : α → Bool) (hpq : ∀ x, q x = true → p x = true) : ∀ (l : List α),
    l.countP q ≤ l.countP p ∧ ((∃ x ∈ l, p x = true ∧ q x = false) → l.countP q < l.countP p) := by
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.countP_cons]
    cases hq : q a with
    | true =>
      have hp := hpq a hq
      refine ⟨by simp only [hp, ite_true]; omega, ?_⟩
      rintro ⟨x, hx, h1, h2⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · rw [hq] at h2; exact absurd h2 (by decide)
      · have := ih.2 ⟨x, hx, h1, h2⟩
        simp only [hp, ite_true]; omega
    | false =>
      refine ⟨by simp only [Bool.false_eq_true, ite_false]; omega, ?_⟩
      rintro ⟨x, hx, h1, h2⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · simp only [h1, Bool.false_eq_true, ite_false, ite_true]; omega
      · have := ih.2 ⟨x, hx, h1, h2⟩
        simp only [Bool.false_eq_true, ite_false]; omega

open Classical in
/-- The number of instructions without a stack. -/
noncomputable def missing (code : Array Unit') (st : Stacks) : Nat :=
  (List.range (code.size + 1)).countP fun p => decide (Start code p ∧ at? st p = UNINITIALIZED)

theorem missing_lt {st st' : Stacks} (hm : Mono code st st') (hp : Progress code st st') :
    missing code st' < missing code st := by
  classical
  refine (countP_lt _ _ (fun x hx => ?_) _).2 ?_
  · simp only [decide_eq_true_eq] at hx ⊢
    exact ⟨hx.1, Classical.byContradiction fun hne => hm x hx.1 hne hx.2⟩
  · obtain ⟨p, h1, h2, h3, h4⟩ := hp
    refine ⟨p, List.mem_range.2 (by omega), ?_, ?_⟩
    · simp only [decide_eq_true_eq]; exact ⟨h2, h3⟩
    · simp only [decide_eq_false_iff_not]; exact fun h => h4 h.2

/-- What the last pass leaves. -/
def Done (code : Array Unit') (table : Array Nat) (st : Stacks) : Prop :=
  Sound code table st ∧ at? st 0 ≠ UNINITIALIZED ∧
  (∀ q, Start code q → q < code.size → Closed code st q) ∧
  ∀ e ∈ excEntries table, at? st e.start ≠ UNINITIALIZED → at? st e.handler ≠ UNINITIALIZED

theorem go_done (wf : WellFormed code table) : ∀ (n : Nat) (st : Stacks), missing code st < n →
    Sound code table st → at? st 0 ≠ UNINITIALIZED → Done code table (markStacks.go code table code.size n st) := by
  intro n
  induction n with
  | zero => intro st h; omega
  | succ n ih =>
    intro st hn hs h0
    obtain ⟨a1, b1, c1, _, e1⟩ := scan_inv wf (code.size + 1) 0 st false .zero (by omega) hs
    unfold markStacks.go
    dsimp only
    generalize scanCode code code.size (code.size + 1) 0 st false = r1 at a1 b1 c1 e1
    obtain ⟨a2, b2, c2, d2⟩ := table_inv (code := code) (excEntries table) (fun _ h => h) wf.2 r1.1 r1.2 a1
    rw [scanTable_eq]
    have he : entriesFrom table table.size 0 = excEntries table := rfl
    rw [he]
    generalize (excEntries table).foldl tableStep (r1.1, r1.2) = r2 at a2 b2 c2 d2
    cases ht : r2.2 with
    | true =>
      rw [ite_eq_left rfl]
      refine ih _ ?_ a2 (b2 0 .zero (b1 0 .zero h0))
      refine Nat.lt_of_lt_of_le (missing_lt (b1.trans b2) ?_) (Nat.le_of_lt_succ hn)
      rcases c2 ht with h | ⟨p, h1, h2, h3, h4⟩
      · rcases c1 h with h | ⟨p, h1, h2, h3, h4⟩
        · exact absurd h (by decide)
        · exact ⟨p, h1, h2, h3, b2 p h2 h4⟩
      · exact ⟨p, h1, h2, Classical.byContradiction fun hne => b1 p h2 hne h3, h4⟩
    | false =>
      rw [ite_eq_right (by decide)]
      obtain ⟨d3, d4, d5⟩ := d2 ht
      rw [d4]
      exact ⟨a1, b1 0 .zero h0, fun q hq h => (e1 d3).2.2 q hq (Nat.zero_le _) h, d5⟩

theorem done_reach (wf : WellFormed code table) {st : Stacks} (hd : Done code table st) {i : Nat} {s : Int}
    (h : Reach code table i s) : i ≤ code.size → at? st i ≠ UNINITIALIZED := by
  induction h with
  | entry => intro _; exact hd.2.1
  | ext hi hlt _ h1 h2 ih => intro hle; exact (hd.2.2.1 _ hi hlt (ih (Nat.le_of_lt hlt))).2 _ h1 h2 hle
  | step hi hlt _ hw ih => intro hle; exact (hd.2.2.1 _ hi hlt (ih (Nat.le_of_lt hlt))).1 _ _ hw hle
  | handler he _ ih => intro _; exact hd.2.2.2 _ he (ih (Nat.le_of_lt (wf.2 _ he).2.2))

end

theorem markStacksAll_proven : MarkStacksAll := by
  intro code table wf
  have hinit : ∀ p, at? ((Array.replicate (code.size + 1) UNINITIALIZED).setIfInBounds 0 EMPTY_STACK) p =
      if p = 0 then EMPTY_STACK else UNINITIALIZED := by
    intro p
    have := at_set (Array.replicate (code.size + 1) UNINITIALIZED) 0 EMPTY_STACK p
    unfold setS at this
    rw [this]
    by_cases hp : p = 0
    · subst hp; rw [ite_eq_left (by simp), ite_eq_left rfl]
    · rw [ite_eq_right (by omega), ite_eq_right hp]
      simp only [at?, Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
      by_cases h : p < code.size + 1 <;> simp [h]
  have hd : Done code table (markStacks code table) := by
    refine go_done wf (code.size + 2) _ ?_ ⟨by simp, fun p => ?_⟩ (by rw [hinit, ite_eq_left rfl]; decide)
    · refine Nat.lt_of_le_of_lt List.countP_le_length ?_
      rw [List.length_range]; omega
    · rw [hinit]
      by_cases hp : p = 0
      · subst hp; rw [ite_eq_left rfl]; exact .inr .entry
      · rw [ite_eq_right hp]; exact .inl rfl
  have complete := fun i (hi : i ≤ code.size) s (h : Reach code table i s) => done_reach wf hd h hi
  have sound := fun i (_ : i ≤ code.size) (h : at? (markStacks code table) i ≠ UNINITIALIZED) => (hd.1.2 i).resolve_left h
  exact ⟨hd.1.1, sound, complete, fun hf i hi s h => hf i _ _ (sound i hi (complete i hi s h)) h⟩

/-- Where all paths to a unit agree, the statement leaves one function. -/
theorem markStacks_unique {F : Array Unit' → Array Nat → Array Int} (h : MarkStacksSpec F) (code : Array Unit')
    (table : Array Nat) (wf : WellFormed code table)
    (hf : ∀ i s s', Reach code table i s → Reach code table i s' → s = s') : F code table = markStacks code table := by
  obtain ⟨a1, a2, a3, a4⟩ := h code table wf
  obtain ⟨b1, b2, b3, b4⟩ := markStacksAll_proven code table wf
  refine Array.ext (a1.trans b1.symm) fun i h1 h2 => ?_
  have hi : i ≤ code.size := by omega
  have ea : at? (F code table) i = (F code table)[i] := by simp [at?, Array.getD, h1]
  have eb : at? (markStacks code table) i = (markStacks code table)[i] := by simp [at?, Array.getD, h2]
  rw [← ea, ← eb]
  by_cases hu : at? (F code table) i = UNINITIALIZED
  · rw [hu]
    exact (Classical.byContradiction fun hne => a3 i hi _ (b2 i hi (fun e => hne e.symm)) hu)
  · exact (b4 hf i hi _ (a2 i hi hu)).symm

/-! ## Checking a code

The two hypotheses, on a given code: `wellFormedB` decides enough for `WellFormed`, and
`coherentB` checks that the array found is a fixed point of the rules, so that all paths agree. The
difftest runs both on the code objects of the standard library. -/

section
variable (code : Array Unit') (table : Array Nat)

/-- The starts of instructions from `i` on. -/
def walk : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, i => if i < code.size then i :: walk n (instrAt code i).next else []

def starts : List Nat := walk code code.size 0

def wellFormedB : Bool :=
  (starts code).all (fun i => (flow (instrAt code i) 0).all fun w =>
    (starts code).contains w.1 || w.1 == (instrAt code i).next) &&
  (excEntries table).all fun e => (starts code).contains e.handler && decide (e.start < code.size)

def coherentB (m : Stacks) : Bool :=
  (at? m 0 == EMPTY_STACK) &&
  (starts code).all (fun i => at? m i == UNINITIALIZED ||
    ((List.range ((instrAt code i).at_ - i)).all fun k => at? m (i + 1 + k) == at? m i) &&
    (flow (instrAt code i) (at? m i)).all fun w => at? m w.1 == w.2) &&
  (excEntries table).all fun e => at? m e.start == UNINITIALIZED || at? m e.handler == e.stack (at? m e.start)

variable {code table}

theorem walk_start : ∀ (n i : Nat), Start code i → ∀ p ∈ walk code n i, Start code p ∧ p < code.size := by
  intro n
  induction n with
  | zero => intro i _ p hp; simp [walk] at hp
  | succ n ih =>
    intro i hi p hp
    unfold walk at hp
    by_cases h : i < code.size
    · rw [ite_eq_left h] at hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact ⟨hi, h⟩
      · exact ih _ (.next hi h) p hp
    · rw [ite_eq_right h] at hp; simp at hp

theorem start_walk {p : Nat} (hp : Start code p) (hlt : p < code.size) : ∀ (n i : Nat), Start code i → i ≤ p →
    p < n + i → p ∈ walk code n i := by
  intro n
  induction n with
  | zero => intro i _ h1 h2; omega
  | succ n ih =>
    intro i hi h1 h2
    unfold walk
    rw [ite_eq_left (by omega)]
    by_cases h : i = p
    · subst h; exact List.mem_cons_self ..
    · have a := start_step _ i p (Nat.le_refl _) hi hp (by omega)
      have b := Nat.lt_of_le_of_lt (at_ge code i) (next_gt code i)
      exact List.mem_cons_of_mem _ (ih _ (.next hi (by omega)) a (by omega))

theorem mem_starts {p : Nat} : p ∈ starts code ↔ Start code p ∧ p < code.size :=
  ⟨walk_start _ _ .zero p, fun h => start_walk h.1 h.2 _ _ .zero (Nat.zero_le _) (by omega)⟩

theorem wellFormed_of (h : wellFormedB code table = true) : WellFormed code table := by
  simp only [wellFormedB, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem, beq_iff_eq,
    decide_eq_true_eq] at h
  refine ⟨fun i hi hlt s w hw => ?_, fun e he => ?_⟩
  · obtain ⟨v, hv⟩ := flow_pos _ s 0 w hw
    rcases h.1 i (mem_starts.2 ⟨hi, hlt⟩) _ hv with h | h
    · exact (mem_starts.1 h).1
    · dsimp only at h; rw [h]; exact .next hi hlt
  · have := h.2 e he
    exact ⟨(mem_starts.1 this.1).1, (mem_starts.1 this.1).2, this.2⟩

theorem coherent_reach {m : Stacks} (h : coherentB code table m = true) {i : Nat} {s : Int}
    (hr : Reach code table i s) : s = at? m i := by
  simp only [coherentB, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, List.mem_range] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  induction hr with
  | entry => exact h1.symm
  | @ext i p s hi hlt hr a b ih =>
    have := (h2 i (mem_starts.2 ⟨hi, hlt⟩)).resolve_left (by rw [← ih]; exact ge_ne (reach_ge hr))
    have := this.1 (p - i - 1) (by omega)
    rw [show i + 1 + (p - i - 1) = p by omega] at this
    rw [this]; exact ih
  | @step i j s s' hi hlt hr hw ih =>
    have := (h2 i (mem_starts.2 ⟨hi, hlt⟩)).resolve_left (by rw [← ih]; exact ge_ne (reach_ge hr))
    rw [← ih] at this
    exact (this.2 _ hw).symm
  | @handler e s he hr ih =>
    have := (h3 e he).resolve_left (by rw [← ih]; exact ge_ne (reach_ge hr))
    rw [← ih] at this
    exact this.symm

/-- On a code that passes both checks the statement gives the array itself. -/
theorem markStacks_checked {F : Array Unit' → Array Nat → Array Int} (h : MarkStacksSpec F)
    (h1 : wellFormedB code table = true) (h2 : coherentB code table (markStacks code table) = true) :
    F code table = markStacks code table :=
  markStacks_unique h code table (wellFormed_of h1) fun _ _ _ a b =>
    (coherent_reach h2 a).trans (coherent_reach h2 b).symm

end

/-! ## Wrong functions -/

/-- `n` passes over the instructions and the exception table at most. -/
def markPasses (n : Nat) (code : Array Unit') (table : Array Nat) : Array Int :=
  markStacks.go code table code.size n ((Array.replicate (code.size + 1) UNINITIALIZED).setIfInBounds 0 EMPTY_STACK)
/-- Ignores the exception table. -/
def markNoTable (code : Array Unit') (_ : Array Nat) : Array Int := markStacks code #[]
/-- Leaves `lasti` out of the stack of a handler. -/
def markNoLasti (code : Array Unit') (table : Array Nat) : Array Int :=
  (markStacks code table).map fun s => if s = 42 then 2 else s
/-- Gives a unit that no path reaches the empty stack. -/
def markReachAll (code : Array Unit') (table : Array Nat) : Array Int :=
  (markStacks code table).map fun s => if s = UNINITIALIZED then EMPTY_STACK else s
/-- Takes every value for an object. -/
def markObjects (code : Array Unit') (table : Array Nat) : Array Int :=
  (markStacks code table).map fun s => if s = 4 then 3 else s

/-- Unit 0 jumps over units 1 and 2 to unit 3, which jumps back to unit 1. -/
def backCode : Array Unit' := #[⟨.JUMP_FORWARD, 2⟩, ⟨.PUSH_NULL, 0⟩, ⟨.RETURN_VALUE, 0⟩, ⟨.JUMP_BACKWARD, 4⟩, ⟨.CACHE, 0⟩]
/-- A range over unit 0 with its handler at unit 2, level 0, with `lasti`. -/
def excCode : Array Unit' := #[⟨.PUSH_NULL, 0⟩, ⟨.RETURN_VALUE, 0⟩, ⟨.RERAISE, 1⟩]
def excTab : Array Nat := #[0x80, 1, 2, 1]

theorem not_markOnePass : ¬ MarkStacksSpec (markPasses 1) := fun h =>
  absurd (markStacks_checked h (code := backCode) (table := #[]) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem not_markNoTable : ¬ MarkStacksSpec markNoTable := fun h =>
  absurd (markStacks_checked h (code := excCode) (table := excTab) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem not_markNoLasti : ¬ MarkStacksSpec markNoLasti := fun h =>
  absurd (markStacks_checked h (code := excCode) (table := excTab) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem not_markReachAll : ¬ MarkStacksSpec markReachAll := fun h =>
  absurd (markStacks_checked h (code := excCode) (table := #[]) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
theorem not_markObjects : ¬ MarkStacksSpec markObjects := fun h =>
  absurd (markStacks_checked h (code := excCode) (table := #[]) (by decide +kernel) (by decide +kernel)) (by decide +kernel)

end PyLean.Bytecode.FrameObj

import PyLean.TextLibs.ReDis

/-!
The law of `dis(code)`, `Lib/re/_compiler.py:608-754`, CPython 3.15.2: for every list of `int`s, what
`dis` writes and the exception that ends it. `DisLaw` pins

* `print_` and `print_2` in terms of the text written (`PrintLaw`, `Print2Law`): `labels.add(to)`
  before the `':'` test, the `'%*d'` offset, the `'  '*(level-1)` and `' '*(offset_width+2*level)`
  indents, the arguments separated by one space, and an argument whose `str()` fails (an `int` past
  4300 digits) leaving the line written up to and including the space before it;
* one pass of the loop body for every opcode value (`StepLaw`): which words it reads (and the
  `IndexError`, unpacking and `chr`/`to_bytes` errors when they are missing or out of range), the
  arguments printed, the `to` target, the nested `dis_` range, the `level` changes and the next
  offset; the `OPCODES[op]` lookup with negative and index-sized-overflow `op`; `SUBPATTERN` (the one
  opcode without a branch) raising `ValueError('SUBPATTERN')`;
* the `dis_` frame, the `while` loop, the `BRANCH` and `BIGCHARSET` loops and `dis` itself
  (`LoopLaw`), so the equations determine the output for every list (up to fuel, which the model
  needs because `dis` can loop for ever);
* `OPCODES[op]` for every `op` (`opIdx_lookup`) and the two `assert`s never failing (`names_prefix`).

`dis_witness_code` and `dis_witness_bad` replay runs of `re._compiler.dis` on 3.15.2, stdout
captured.
-/

namespace PyLean.TextLibs.Re.Compiler

open PyLean PyLean.TextLibs.Re

/-! ### Printing -/

/-- What `print(*args)` writes for its arguments, written independently of `printArgs`: each
argument's `str()`, a space before every one after the first; at the first `str()` that fails, the
space before it is written and the exception ends the call. -/
def argsOut : Bool → List PArg → Txt × Option PyExc
  | _, [] => ([], none)
  | first, a :: as =>
    let sep : Txt := if first then [] else [32]
    match a.str with
    | .error e => (sep, some e)
    | .ok t => ((sep ++ t) ++ (argsOut false as).1, (argsOut false as).2)

/-- The result and state after writing `t` and then raising `e` (or not). -/
def wrote (st : DisSt) (t : Txt) : Option PyExc → Py Unit × DisSt
  | none => (.ok (), { st with out := st.out ++ t })
  | some e => (.error e, { st with out := st.out ++ t })

/-- Running a computation from a state. -/
def R {α : Type} (m : DM α) (st : DisSt) : Py α × DisSt := m.run.run st

theorem R_bind {α β : Type} (x : DM α) (f : α → DM β) (st : DisSt) :
    R (x >>= f) st = (match R x st with
      | (.ok a, s) => R (f a) s
      | (.error e, s) => (.error e, s)) := by
  unfold R
  simp only [ExceptT.run_bind, StateT.run_bind]
  rcases x.run.run st with ⟨_ | _, s⟩ <;> rfl

theorem R_pure {α : Type} (a : α) (st : DisSt) : R (pure a : DM α) st = (.ok a, st) := rfl
theorem R_throw {α : Type} (e : PyExc) (st : DisSt) : R (throw e : DM α) st = (.error e, st) := rfl
theorem R_write (t : Txt) (st : DisSt) : R (write t) st = (.ok (), { st with out := st.out ++ t }) := rfl
theorem R_get (st : DisSt) : R (get : DM DisSt) st = (.ok st, st) := rfl
theorem R_liftD {α : Type} (r : Py α) (st : DisSt) : R (liftD r) st = (r, st) := by
  cases r <;> rfl
theorem R_modify (g : DisSt → DisSt) (st : DisSt) : R (modify g : DM Unit) st = (.ok (), g st) := rfl

theorem printArgs_run : ∀ (args : List PArg) (first : Bool) (st : DisSt),
    R (printArgs first args) st = wrote st (argsOut first args).1 (argsOut first args).2 := by
  intro args
  induction args with
  | nil => intro first st; cases first <;> simp [printArgs, argsOut, wrote, R_pure]
  | cons a as ih =>
    intro first st
    cases h : a.str with
    | error e =>
      cases first <;> simp [printArgs, argsOut, h, wrote, R_bind, R_liftD, R_write]
    | ok t =>
      cases first <;> simp [printArgs, argsOut, h, wrote, R_bind, R_liftD, R_write, ih] <;>
        cases (argsOut false as).2 <;> simp [wrote, List.append_assoc]

/-- The newline `print` ends with, unless an argument's `str()` raised first. -/
def nl : Option PyExc → Txt
  | none => [10]
  | some _ => []

/-- `print_(*args, to=to)` with `start`, `labels`, `level` and `offset_width = w`: `to` joins `labels`
first; `'(to %d)' % to` and `'%*d' % (w, start)` may raise before anything is written; then the
offset right-aligned in `w` columns, `':'` if `start` is in `labels` (the new `to` included) else
`'.'`, a space, `2*(level-1)` spaces, the arguments with `(to N)` last, and a newline. -/
def PrintLaw : Prop :=
  ∀ (w : Nat) (start : Int) (args : List PArg) (to : Option Int) (st : DisSt),
    R (print_ w start args to) st =
      let labels := match to with
        | some t => t :: st.labels
        | none => st.labels
      let st1 : DisSt := { st with labels := labels }
      let extra : Py (List PArg) := match to with
        | some t => (intStr t).map fun d => [PArg.s (txt "(to " ++ d ++ txt ")")]
        | none => .ok []
      match extra, intStr start with
      | .error e, _ => (.error e, st1)
      | .ok _, .error e => (.error e, st1)
      | .ok ex, .ok d =>
        wrote st1 (padL w d ++ [if start ∈ labels then 58 else 46, 32] ++ spaces (2 * (st.level - 1)) ++
          (argsOut true (args ++ ex)).1 ++ nl (argsOut true (args ++ ex)).2) (argsOut true (args ++ ex)).2

/-- `print_2(*args)`: `offset_width + 2*level` spaces, the arguments, a newline. -/
def Print2Law : Prop :=
  ∀ (w : Nat) (args : List PArg) (st : DisSt),
    R (print_2 w args) st =
      wrote st (spaces (w + 2 * st.level) ++ (argsOut true args).1 ++ nl (argsOut true args).2)
        (argsOut true args).2

theorem pyPrint_run (args : List PArg) (e : Txt) (st : DisSt) :
    R (pyPrint args e) st = match argsOut true args with
      | (t, none) => (.ok (), { st with out := st.out ++ t ++ e })
      | (t, some x) => (.error x, { st with out := st.out ++ t }) := by
  simp only [pyPrint, R_bind, printArgs_run]
  rcases h : argsOut true args with ⟨t, _ | x⟩ <;> simp [wrote, R_write, List.append_assoc]

theorem printLaw_proven : PrintLaw := by
  intro w start args to st
  cases to with
  | none =>
    cases hs : intStr start with
    | error e => simp [print_, R_bind, R_get, R_liftD, hs]
    | ok d =>
      simp only [print_, R_bind, R_pure, R_get, R_liftD, hs, pyPrint_run]
      simp only [argsOut, PArg.str, List.append_nil]
      rcases h : argsOut true args with ⟨t, _ | x⟩ <;> simp [wrote, nl, List.append_assoc]
  | some t =>
    cases ht : intStr t with
    | error e => simp [print_, R_bind, R_liftD, R_modify, ht, Except.map]
    | ok dt =>
      cases hs : intStr start with
      | error e => simp [print_, R_bind, R_get, R_liftD, R_modify, ht, hs, Except.map]
      | ok d =>
        simp only [print_, R_bind, R_pure, R_get, R_liftD, R_modify, ht, hs, pyPrint_run, Except.map]
        simp only [argsOut, PArg.str, List.append_nil]
        rcases h : argsOut true (args ++ [PArg.s (txt "(to " ++ dt ++ txt ")")]) with ⟨u, _ | x⟩ <;>
          simp [wrote, nl, List.append_assoc]

theorem print2Law_proven : Print2Law := by
  intro w args st
  simp only [print_2, R_bind, R_get, pyPrint_run, argsOut, List.append_nil]
  rcases h : argsOut true args with ⟨t, _ | x⟩ <;> simp [wrote, nl, List.append_assoc]

/-! ### One pass of the loop body -/

/-- `OPCODES[op]`: the opcode value itself for `0 ≤ op < 43`, `op + 43` for `-43 ≤ op < 0` (a
negative index counts from the end); any other `op` raises. -/
theorem opIdx_lookup (op : Int) (n : Nat) :
    pyIndex opIdx op = .ok n ↔
      ((0 ≤ op ∧ op < 43 ∧ (n : Int) = op) ∨ (-43 ≤ op ∧ op < 0 ∧ (n : Int) = op + 43)) := by
  unfold pyIndex opIdx
  simp only [List.length_range]
  by_cases h1 : op < -(2 ^ 63) ∨ 2 ^ 63 ≤ op
  · rw [if_pos h1]; simp only [reduceCtorEq, false_iff]; omega
  · rw [if_neg h1]
    by_cases h2 : op < 0
    · rw [if_pos h2]
      by_cases h3 : op + ((43 : Nat) : Int) < 0
      · rw [if_pos h3]; simp only [reduceCtorEq, false_iff]; omega
      · rw [if_neg h3, List.getElem?_range (by omega)]
        simp only [Except.ok.injEq]; omega
    · rw [if_neg h2]
      by_cases h3 : op < 0
      · omega
      · rw [if_neg h3]
        by_cases h4 : op.toNat < 43
        · rw [List.getElem?_range h4]; simp only [Except.ok.injEq]; omega
        · rw [List.getElem?_eq_none (by simp only [List.length_range]; omega)]
          simp only [reduceCtorEq, false_iff]; omega

/-- The `assert`s at `:650` and `:656` never fail: every `ATCODES` name starts with `AT_`, every
`CHCODES` name with `CATEGORY_`. -/
theorem names_prefix :
    (∀ a ∈ atNames, (txt a).take 3 = txt "AT_") ∧ (∀ a ∈ chNames, (txt a).take 9 = txt "CATEGORY_") := by
  decide +kernel

theorem liftD_ok {α : Type} (a : α) : liftD (.ok a : Py α) = pure a := rfl
theorem liftD_error {α : Type} (e : PyExc) : liftD (.error e : Py α) = throw e := rfl
theorem throw_bindD {α β : Type} (e : PyExc) (f : α → DM β) : (throw e : DM α) >>= f = throw e := rfl

macro "step_tac" : tactic => `(tactic| ((try simp only [stepR, *, liftD_ok, liftD_error, pure_bind, throw_bindD,
  OP_FAILURE, OP_SUCCESS, OP_ANY, OP_ANY_ALL, OP_ASSERT, OP_ASSERT_NOT, OP_AT, OP_BRANCH, OP_CATEGORY,
  OP_CHARSET, OP_BIGCHARSET, OP_GROUPREF, OP_GROUPREF_EXISTS, OP_IN, OP_INFO, OP_JUMP, OP_LITERAL, OP_MARK,
  OP_MAX_UNTIL, OP_MIN_UNTIL, OP_NOT_LITERAL, OP_NEGATE, OP_RANGE, OP_REPEAT, OP_REPEAT_ONE,
  OP_MIN_REPEAT_ONE, OP_ATOMIC_GROUP, OP_POSSESSIVE_REPEAT, OP_POSSESSIVE_REPEAT_ONE, OP_GROUPREF_IGNORE,
  OP_IN_IGNORE, OP_LITERAL_IGNORE, OP_NOT_LITERAL_IGNORE, OP_GROUPREF_LOC_IGNORE, OP_IN_LOC_IGNORE,
  OP_LITERAL_LOC_IGNORE, OP_NOT_LITERAL_LOC_IGNORE, OP_GROUPREF_UNI_IGNORE, OP_IN_UNI_IGNORE,
  OP_LITERAL_UNI_IGNORE, OP_NOT_LITERAL_UNI_IGNORE, OP_RANGE_UNI_IGNORE, MAXREPEAT] at *) <;>
  (try simp only [Nat.reduceEqDiff, false_or, or_false, or_true, true_or, ite_false, ite_true, reduceIte]) <;>
  try rfl))

/-- One pass of the `while` body at offset `i` (`start = i`), `:632-750`, for every value of
`code[i]` and of `OPCODES[code[i]]` (`n`); `i + 1` is the word after the opcode. -/
def StepLaw : Prop :=
  ∀ (C : List Int) (w f : Nat) (i : Int),
    -- `op = code[i]` raises
    (∀ e, pyIndex C i = .error e → stepR C w (f + 1) i = throw e) ∧
    ∀ op : Int,
    pyIndex C i = .ok op →
    -- `OPCODES[op]` raises
    (∀ e, pyIndex opIdx op = .error e → stepR C w (f + 1) i = throw e) ∧
    ∀ n : Nat, pyIndex opIdx op = .ok n →
    -- SUCCESS, FAILURE, ANY, ANY_ALL, MAX_UNTIL, MIN_UNTIL, NEGATE, :636-638
    ((n = 1 ∨ n = 0 ∨ n = 2 ∨ n = 3 ∨ n = 18 ∨ n = 19 ∨ n = 21) →
      stepR C w (f + 1) i = (do print_ w i [.s (opName n)] none; pure (i + 1))) ∧
    -- the eight LITERAL opcodes, :639-645
    ((n = 16 ∨ n = 20 ∨ n = 32 ∨ n = 33 ∨ n = 40 ∨ n = 41 ∨ n = 36 ∨ n = 37) →
      stepR C w (f + 1) i = (do
        let arg ← liftD (pyIndex C (i + 1))
        let c ← liftD (pyChr arg)
        print_ w i [.s (opName n), .s (hex2 arg ++ txt " (" ++ strRepr [c] ++ txt ")")] none
        pure (i + 1 + 1))) ∧
    -- AT, :646-651
    (n = 6 →
      stepR C w (f + 1) i = (do
        let arg ← liftD (pyIndex C (i + 1))
        let a ← liftD (pyIndex atNames arg)
        if (txt a).take 3 ≠ txt "AT_" then throw (.assertionError "")
        else (do print_ w i [.s (txt "AT"), .s ((txt a).drop 3)] none; pure (i + 1 + 1)))) ∧
    -- CATEGORY, :652-657
    (n = 8 →
      stepR C w (f + 1) i = (do
        let arg ← liftD (pyIndex C (i + 1))
        let a ← liftD (pyIndex chNames arg)
        if (txt a).take 9 ≠ txt "CATEGORY_" then throw (.assertionError "")
        else (do print_ w i [.s (txt "CATEGORY"), .s ((txt a).drop 9)] none; pure (i + 1 + 1)))) ∧
    -- IN, IN_IGNORE, IN_UNI_IGNORE, IN_LOC_IGNORE, :658-662
    ((n = 13 ∨ n = 31 ∨ n = 39 ∨ n = 35) →
      stepR C w (f + 1) i = (do
        let skip ← liftD (pyIndex C (i + 1))
        print_ w i [.s (opName n), .i skip] (some (i + 1 + skip))
        disR C w f (i + 1 + 1) (i + 1 + skip)
        pure (i + 1 + skip))) ∧
    -- RANGE, RANGE_UNI_IGNORE, :663-666
    ((n = 22 ∨ n = 42) →
      stepR C w (f + 1) i = (do
        let (lo, hi) ← liftD (unpack2 (pySlice C (i + 1) (i + 1 + 2)))
        let clo ← liftD (pyChr lo)
        let chi ← liftD (pyChr hi)
        print_ w i [.s (opName n), .s (hex2 lo ++ [32] ++ hex2 hi ++ txt " (" ++ strRepr [clo] ++ [45] ++
          strRepr [chi] ++ txt ")")] none
        pure (i + 1 + 2))) ∧
    -- CHARSET, :667-669
    (n = 9 →
      stepR C w (f + 1) i = (do
        print_ w i [.s (txt "CHARSET"), .s (txt (hexCode (pySlice C (i + 1) (i + 1 + 8))))] none
        pure (i + 1 + 8))) ∧
    -- BIGCHARSET, :670-681
    (n = 10 →
      stepR C w (f + 1) i = (do
        let arg ← liftD (pyIndex C (i + 1))
        let bs ← liftD ((pySlice C (i + 1 + 1) (i + 1 + 1 + 64)).mapM toBytes4)
        print_ w i [.s (txt "BIGCHARSET"), .i arg, .l (bs.flatten.map Int.ofNat)] none
        lvlUp
        let j ← bigR C w f arg.toNat (i + 1 + 1 + 64)
        lvlDown
        pure j)) ∧
    -- MARK and the four GROUPREF opcodes, :682-686
    ((n = 17 ∨ n = 11 ∨ n = 30 ∨ n = 38 ∨ n = 34) →
      stepR C w (f + 1) i = (do
        let arg ← liftD (pyIndex C (i + 1))
        print_ w i [.s (opName n), .i arg] none
        pure (i + 1 + 1))) ∧
    -- JUMP, :687-690
    (n = 15 →
      stepR C w (f + 1) i = (do
        let skip ← liftD (pyIndex C (i + 1))
        print_ w i [.s (txt "JUMP"), .i skip] (some (i + 1 + skip))
        pure (i + 1 + 1))) ∧
    -- BRANCH, :691-703
    (n = 7 →
      stepR C w (f + 1) i = (do
        let skip ← liftD (pyIndex C (i + 1))
        print_ w i [.s (txt "BRANCH"), .i skip] (some (i + 1 + skip))
        let j ← branchR C w f skip (i + 1)
        pure (j + 1))) ∧
    -- REPEAT, REPEAT_ONE, MIN_REPEAT_ONE, POSSESSIVE_REPEAT, POSSESSIVE_REPEAT_ONE, :704-711
    ((n = 23 ∨ n = 24 ∨ n = 26 ∨ n = 28 ∨ n = 29) →
      stepR C w (f + 1) i = (do
        let (skip, mn, mx) ← liftD (unpack3 (pySlice C (i + 1) (i + 1 + 3)))
        print_ w i [.s (opName n), .i skip, .i mn,
          if mx = 4294967295 then .s (txt "MAXREPEAT") else .i mx] (some (i + 1 + skip))
        disR C w f (i + 1 + 3) (i + 1 + skip)
        pure (i + 1 + skip))) ∧
    -- GROUPREF_EXISTS, :712-715
    (n = 12 →
      stepR C w (f + 1) i = (do
        let (arg, skip) ← liftD (unpack2 (pySlice C (i + 1) (i + 1 + 2)))
        print_ w i [.s (txt "GROUPREF_EXISTS"), .i arg, .i skip] (some (i + 1 + skip))
        pure (i + 1 + 2))) ∧
    -- ASSERT, ASSERT_NOT, :716-720
    ((n = 4 ∨ n = 5) →
      stepR C w (f + 1) i = (do
        let (skip, arg) ← liftD (unpack2 (pySlice C (i + 1) (i + 1 + 2)))
        print_ w i [.s (opName n), .i skip, .i arg] (some (i + 1 + skip))
        disR C w f (i + 1 + 2) (i + 1 + skip)
        pure (i + 1 + skip))) ∧
    -- ATOMIC_GROUP, :721-725
    (n = 27 →
      stepR C w (f + 1) i = (do
        let skip ← liftD (pyIndex C (i + 1))
        print_ w i [.s (txt "ATOMIC_GROUP"), .i skip] (some (i + 1 + skip))
        disR C w f (i + 1 + 1) (i + 1 + skip)
        pure (i + 1 + skip))) ∧
    -- INFO, :726-748
    (n = 14 →
      stepR C w (f + 1) i = (do
        let (skip, flags, mn, mx) ← liftD (unpack4 (pySlice C (i + 1) (i + 1 + 4)))
        print_ w i [.s (txt "INFO"), .i skip, .s (binStr flags), .i mn,
          if mx = 4294967295 then .s (txt "MAXREPEAT") else .i mx] (some (i + 1 + skip))
        let st ← if flags % 2 = 1 then do
            let (plen, pskip) ← liftD (unpack2 (pySlice C (i + 1 + 4) (i + 1 + 6)))
            print_2 w [.s (txt "  prefix_skip"), .i pskip]
            let pre := pySlice C (i + 1 + 6) (i + 1 + 6 + plen)
            let cs ← liftD (pre.mapM pyChr)
            print_2 w [.s (txt "  prefix"), .s ([91] ++ List.intercalate [44, 32] (pre.map hex2) ++ [93]),
              .s ([40] ++ strRepr cs ++ [41])]
            print_2 w [.s (txt "  overlap"), .l (pySlice C (i + 1 + 6 + plen) (i + 1 + 6 + plen + plen))]
            pure (i + 1 + 6 + plen + plen)
          else pure (i + 1 + 4)
        if flags / 4 % 2 = 1 then
          lvlUp
          print_2 w [.s (txt "in")]
          disR C w f st (i + 1 + skip)
          lvlDown
        pure (i + 1 + skip))) ∧
    -- SUBPATTERN, the one opcode without a branch: `raise ValueError(op)`, :749-750
    (n = 25 → stepR C w (f + 1) i = throw (.valueError "SUBPATTERN"))

theorem stepLaw_proven : StepLaw := by
  intro C w f i
  refine ⟨fun e hop => by step_tac, fun op hop => ⟨fun e hn => by step_tac, fun n hn => ?_⟩⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hf <;>
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> step_tac

/-! ### The loops and `dis` -/

/-- `dis_(start, end)` (`level += 1`, the loop, `level -= 1`), the `while i < end` loop, the `BRANCH`
alternatives loop (`dis_` of the alternative, `start = i` at its end word, `'branch'` with the next
skip and `to`, or `FAILURE` at the closing 0), the `BIGCHARSET` `range(arg)` loop, and `dis` itself
(`offset_width = len(str(len(code) - 1))`, empty `labels`, `level = 0`, `dis_(0, len(code))`). -/
def LoopLaw : Prop :=
  ∀ (C : List Int) (w f : Nat),
    (∀ start stop, disR C w (f + 1) start stop = (do
      modify fun s => { s with level := s.level + 1 }
      loopR C w f start stop
      modify fun s => { s with level := s.level - 1 })) ∧
    (∀ i stop, loopR C w (f + 1) i stop =
      if i < stop then (do let j ← stepR C w f i; loopR C w f j stop) else pure ()) ∧
    (∀ skip i, branchR C w (f + 1) skip i =
      if skip ≠ 0 then (do
        disR C w f (i + 1) (i + skip)
        let skip' ← liftD (pyIndex C (i + skip))
        if skip' ≠ 0 then print_ w (i + skip) [.s (txt "branch"), .i skip'] (some (i + skip + skip'))
        else print_ w (i + skip) [.s (txt "FAILURE")] none
        branchR C w f skip' (i + skip))
      else pure i) ∧
    (∀ i, bigR C w (f + 1) 0 i = pure i) ∧
    (∀ k i, bigR C w (f + 1) (k + 1) i = (do
      print_2 w [.s (txt (hexCode (pySlice C i (i + 8))))]
      bigR C w f k (i + 8))) ∧
    (disRun f C =
      let r := R (disR C (decDigits ((C.length : Int) - 1)).length f 0 C.length) ⟨[], 0, []⟩
      (r.1, r.2.out))

theorem loopLaw_proven : LoopLaw := fun _ _ _ =>
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, rfl⟩

/-- `dis(code)`, `Lib/re/_compiler.py:608-754`, for every list of `int`s. -/
def DisLaw : Prop :=
  PrintLaw ∧ Print2Law ∧ StepLaw ∧ LoopLaw ∧
  (∀ (op : Int) (n : Nat), pyIndex opIdx op = .ok n ↔
    ((0 ≤ op ∧ op < 43 ∧ (n : Int) = op) ∨ (-43 ≤ op ∧ op < 0 ∧ (n : Int) = op + 43))) ∧
  (∀ a ∈ atNames, (txt a).take 3 = txt "AT_") ∧ (∀ a ∈ chNames, (txt a).take 9 = txt "CATEGORY_")

theorem disLaw_proven : DisLaw :=
  ⟨printLaw_proven, print2Law_proven, stepLaw_proven, loopLaw_proven, opIdx_lookup, names_prefix⟩

/-! ### Runs on 3.15.2

`re._compiler.dis(code)` with `sys.stdout` replaced by an `io.StringIO`, on 3.15.2 (`python3`, Linux
x86-64, `sys.byteorder == 'little'`). -/

set_option maxHeartbeats 4000000 in
/-- The code `_code(parse(p, 0), 0)` makes for `(a)b|c[d-f]` (labels from forward `to`s, nested
levels in a `BRANCH`), `abc` (`INFO` with a literal prefix), `(?i)x[ab]+?\d` (`MAXREPEAT`,
`*_UNI_IGNORE`, `CATEGORY`) and `(a)(?<=a)(?>b*+)(?(1)c|d)` (lookbehind, atomic group, possessive
repeat, conditional). -/
theorem dis_witness_code :
    disRun 1000 [14, 4, 0, 2, 2, 7, 11, 17, 0, 16, 97, 17, 1, 16, 98, 15, 13, 11, 16, 99, 13, 5, 22, 100, 102, 0, 15, 2, 0, 1] = (.ok (), txt " 0. INFO 4 0b0 2 2 (to 5)\n 5: BRANCH 11 (to 17)\n 7.   MARK 0\n 9.   LITERAL 0x61 ('a')\n11.   MARK 1\n13.   LITERAL 0x62 ('b')\n15.   JUMP 13 (to 29)\n17: branch 11 (to 28)\n18.   LITERAL 0x63 ('c')\n20.   IN 5 (to 26)\n22.     RANGE 0x64 0x66 ('d'-'f')\n25.     FAILURE\n26:   JUMP 2 (to 29)\n28: FAILURE\n29: SUCCESS\n") ∧
    disRun 1000 [14, 12, 3, 3, 3, 3, 3, 97, 98, 99, 0, 0, 0, 16, 97, 16, 98, 16, 99, 1] = (.ok (), txt " 0. INFO 12 0b11 3 3 (to 13)\n      prefix_skip 3\n      prefix [0x61, 0x62, 0x63] ('abc')\n      overlap [0, 0, 0]\n13: LITERAL 0x61 ('a')\n15. LITERAL 0x62 ('b')\n17. LITERAL 0x63 ('c')\n19. SUCCESS\n") ∧
    disRun 1000 [14, 4, 0, 3, 4294967295, 40, 120, 26, 10, 1, 4294967295, 39, 5, 22, 97, 98, 0, 1, 13, 4, 8, 10, 0, 1] = (.ok (), txt " 0. INFO 4 0b0 3 MAXREPEAT (to 5)\n 5: LITERAL_UNI_IGNORE 0x78 ('x')\n 7. MIN_REPEAT_ONE 10 1 MAXREPEAT (to 18)\n11.   IN_UNI_IGNORE 5 (to 17)\n13.     RANGE 0x61 0x62 ('a'-'b')\n16.     FAILURE\n17:   SUCCESS\n18: IN 4 (to 23)\n20.   CATEGORY UNI_DIGIT\n22.   FAILURE\n23: SUCCESS\n") ∧
    disRun 1000 [14, 8, 1, 2, 4294967295, 1, 0, 97, 0, 17, 0, 16, 97, 17, 1, 4, 5, 1, 16, 97, 1, 27, 9, 29, 6, 0, 4294967295, 16, 98, 1, 1, 12, 0, 6, 16, 99, 15, 3, 16, 100, 1] = (.ok (), txt " 0. INFO 8 0b1 2 MAXREPEAT (to 9)\n      prefix_skip 0\n      prefix [0x61] ('a')\n      overlap [0]\n 9: MARK 0\n11. LITERAL 0x61 ('a')\n13. MARK 1\n15. ASSERT 5 1 (to 21)\n18.   LITERAL 0x61 ('a')\n20.   SUCCESS\n21: ATOMIC_GROUP 9 (to 31)\n23.   POSSESSIVE_REPEAT_ONE 6 0 MAXREPEAT (to 30)\n27.     LITERAL 0x62 ('b')\n29.     SUCCESS\n30:   SUCCESS\n31: GROUPREF_EXISTS 0 6 (to 38)\n34. LITERAL 0x63 ('c')\n36. JUMP 3 (to 40)\n38: LITERAL 0x64 ('d')\n40: SUCCESS\n") := by
  decide +kernel

/-- Lists `_code` never makes: a backward `to` names an offset already printed (`'.'` stays), a `to`
naming its own line gives `':'` (the label is added before the test), `chr(-1)`, `SUBPATTERN`,
`AT`/`CATEGORY` names, the offset width of an 11-word list, the empty list, an opcode word that does
not fit a `Py_ssize_t`, a `BIGCHARSET` word of 33 bits, an `int` of 5001 digits (the line is written
up to the space before it), and a `BIGCHARSET` with its 256-byte mapping (little-endian) and one
block. -/
theorem dis_witness_bad :
    disRun 1000 [2, 15, -2] = (.ok (), txt "0. ANY\n1. JUMP -2 (to 0)\n") ∧
    disRun 1000 [15, -1] = (.ok (), txt "0: JUMP -1 (to 0)\n") ∧
    disRun 1000 [16, -1] = (.error (.valueError "chr() arg not in range(0x110000)"), txt "") ∧
    disRun 1000 [25] = (.error (.valueError "SUBPATTERN"), txt "") ∧
    disRun 1000 [6, 3, 8, 13] = (.ok (), txt "0. AT BOUNDARY\n2. CATEGORY UNI_NOT_SPACE\n") ∧
    disRun 1000 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = (.ok (), txt " 0. FAILURE\n 1. FAILURE\n 2. FAILURE\n 3. FAILURE\n 4. FAILURE\n 5. FAILURE\n 6. FAILURE\n 7. FAILURE\n 8. FAILURE\n 9. FAILURE\n10. FAILURE\n") ∧
    disRun 1000 [] = (.ok (), txt "") ∧
    disRun 1000 [2 ^ 63] = (.error (.indexError "cannot fit 'int' into an index-sized integer"), txt "") ∧
    disRun 1000 [10, -1, 4294967296] = (.error (.overflowError "int too big to convert"), txt "") ∧
    disRun 1000 [17, 10 ^ 5000] = (.error (.valueError disStrLimitMsg), txt "0. MARK ") ∧
    disRun 1000 ([10, 1, 0x04030201] ++ List.replicate 63 0 ++ [1, 0, 0, 0, 0, 0, 0, 0xffffffff, 1]) =
      (.ok (), txt " 0. BIGCHARSET 1 [1, 2, 3, 4" ++ (List.replicate 252 (txt ", 0")).flatten ++
        txt "]\n      [0x00000001, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0x00000000, 0xffffffff]\n74. SUCCESS\n") := by
  decide +kernel

end PyLean.TextLibs.Re.Compiler

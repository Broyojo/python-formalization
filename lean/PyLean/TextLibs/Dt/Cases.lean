import PyLean.TextLibs.Dt.Tests

/-! Lib/doctest.py: _DocTestCaseRunner, DocTestCase, SkipDocTestCase, _DocTestSuite, DocTestSuite, DocFileCase, DocFileTest and DocFileSuite (:2308-2714), with their laws. The frame is that of Pdb/Out.lean. -/

namespace PyLean.TextLibs.Pdb.Out.Dt

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### Flags: ints of any sign -/
def intOr : Int → Int → Int
  | .ofNat a, .ofNat b => .ofNat (a ||| b)
  | .ofNat a, .negSucc b => .negSucc (b ^^^ (b &&& a))
  | .negSucc a, .ofNat b => .negSucc (a ^^^ (a &&& b))
  | .negSucc a, .negSucc b => .negSucc (a &&& b)
/-- c has the bits of a and those of b; an int below 0 has all bits from some place on. -/
def Union (a b c : Int) : Prop := ∀ k : Nat, Bit c (2 ^ k) ↔ Bit a (2 ^ k) ∨ Bit b (2 ^ k)
theorem pow_pos2 (k : Nat) : (0 : Int) < 2 ^ k := Int.pow_pos (by decide)
theorem flagOn_nat (n k : Nat) : flagOn (n : Int) (2 ^ k) = n.testBit k := by
  have e : (n : Int) / 2 ^ k = ((n / 2 ^ k : Nat) : Int) := by rw [Int.natCast_ediv, Int.natCast_pow]; rfl
  rw [Nat.testBit_eq_decide_div_mod_eq]; unfold flagOn; rw [e, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]; omega
theorem flagOn_neg (n k : Nat) : flagOn (Int.negSucc n) (2 ^ k) = !n.testBit k := by
  have e : Int.negSucc n / 2 ^ k = -(((n / 2 ^ k : Nat) : Int) + 1) := by rw [Int.negSucc_ediv _ (pow_pos2 k), Int.natCast_ediv, Int.natCast_pow]; rfl
  rw [Nat.testBit_eq_decide_div_mod_eq]; unfold flagOn; rw [e, Bool.eq_iff_iff, beq_iff_eq, Bool.not_eq_true', decide_eq_false_iff_not]; omega
theorem flags_ext : ∀ {a b : Int}, (∀ k : Nat, flagOn a (2 ^ k) = flagOn b (2 ^ k)) → a = b := by
  have mixed : ∀ (m n : Nat), ¬∀ k : Nat, m.testBit k = !n.testBit k := fun m n h => by
    have l1 : m < 2 ^ (m + n) := Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide) (by omega))
    have l2 : n < 2 ^ (m + n) := Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide) (by omega))
    have := h (m + n); rw [Nat.testBit_lt_two_pow l1, Nat.testBit_lt_two_pow l2] at this; cases this
  intro a b h
  cases a with
  | ofNat m => cases b with
    | ofNat n => exact congrArg Int.ofNat (Nat.eq_of_testBit_eq fun k => by have := h k; rwa [show Int.ofNat m = (m : Int) from rfl, show Int.ofNat n = (n : Int) from rfl, flagOn_nat, flagOn_nat] at this)
    | negSucc n => exact absurd (fun k => by have := h k; rwa [show Int.ofNat m = (m : Int) from rfl, flagOn_nat, flagOn_neg] at this) (mixed m n)
  | negSucc m => cases b with
    | ofNat n => exact absurd (fun k => by have := h k; rw [show Int.ofNat n = (n : Int) from rfl, flagOn_nat, flagOn_neg] at this; exact this.symm) (mixed n m)
    | negSucc n => exact congrArg Int.negSucc (Nat.eq_of_testBit_eq fun k => by have := h k; rw [flagOn_neg, flagOn_neg] at this; simpa using this)
theorem intOr_flag (a b : Int) (k : Nat) : flagOn (intOr a b) (2 ^ k) = (flagOn a (2 ^ k) || flagOn b (2 ^ k)) := by
  cases a with
  | ofNat m => cases b with
    | ofNat n => show flagOn ((m ||| n : Nat) : Int) _ = (flagOn (m : Int) _ || flagOn (n : Int) _); rw [flagOn_nat, flagOn_nat, flagOn_nat, Nat.testBit_or]
    | negSucc n => show flagOn (Int.negSucc (n ^^^ (n &&& m))) _ = (flagOn (m : Int) _ || _); rw [flagOn_neg, flagOn_nat, flagOn_neg, Nat.testBit_xor, Nat.testBit_and]; cases m.testBit k <;> cases n.testBit k <;> rfl
  | negSucc m => cases b with
    | ofNat n => show flagOn (Int.negSucc (m ^^^ (m &&& n))) _ = (_ || flagOn (n : Int) _); rw [flagOn_neg, flagOn_nat, flagOn_neg, Nat.testBit_xor, Nat.testBit_and]; cases m.testBit k <;> cases n.testBit k <;> rfl
    | negSucc n => show flagOn (Int.negSucc (m &&& n)) _ = _; rw [flagOn_neg, flagOn_neg, flagOn_neg, Nat.testBit_and]; cases m.testBit k <;> cases n.testBit k <;> rfl
theorem union_iff {a b c : Int} : Union a b c ↔ c = intOr a b := by
  unfold Union; simp only [fun (o : Int) (k : Nat) => bit_iff (o := o) (pow_pos2 k)]
  constructor
  · intro h; exact flags_ext fun k => by rw [intOr_flag, Bool.eq_iff_iff, Bool.or_eq_true]; exact h k
  · rintro rfl k; rw [intOr_flag, Bool.or_eq_true]
/-- `not (f & REPORTING_FLAGS)` is false -/
def hasReporting (f : V) : M V := match numOf f with
  | some i => return .bool ([64, 128, 256, 512, 1024].any (flagOn i))
  | none => if plain f = true then raise (opX "&" f (.int 1984)) else call "&" [f, .int 1984]
def SomeReport (i : Int) : Prop := Bit i 64 ∨ Bit i 128 ∨ Bit i 256 ∨ Bit i 512 ∨ Bit i 1024
/-- Yes holds when f has one of the flags 64 to 1024, No when it has none; another object is asked with &. -/
def Reports {β : Type} (f : V) (w : World) (s : S) (y : R β) (Yes No : S → Prop) : Prop :=
  (∀ i, numOf f = some i → (SomeReport i → Yes s) ∧ (¬SomeReport i → No s)) ∧
  (numOf f = none → (plain f = true → y = (.error (opX "&" f (.int 1984)), s)) ∧ (¬plain f = true → On (w.ask "&" [f, .int 1984] s) y fun r s => (r.truth = true → Yes s) ∧ (¬r.truth = true → No s)))
theorem someReport_iff {i : Int} : SomeReport i ↔ [64, 128, 256, 512, 1024].any (flagOn i) = true := by
  unfold SomeReport; simp only [bit_iff (o := i) (m := 64) (by decide), bit_iff (o := i) (m := 128) (by decide), bit_iff (o := i) (m := 256) (by decide), bit_iff (o := i) (m := 512) (by decide), bit_iff (o := i) (m := 1024) (by decide)]
  simp
theorem reports_iff {β : Type} {f w s} {y : R β} {A B : S → Prop} {a b : S → R β} (h1 : ∀ s, A s ↔ y = a s) (h2 : ∀ s, B s ↔ y = b s) : Reports f w s y A B ↔ y = Then (hasReporting f w s) fun r s => if r.truth = true then a s else b s := by
  unfold Reports hasReporting
  cases h : numOf f with
  | some i => simp only [Option.some.injEq, forall_eq', reduceCtorEq, false_implies, and_true, pure_run, then_ok, someReport_iff]; exact if_iff (h1 _) (h2 _)
  | none =>
    simp only [reduceCtorEq, false_implies, implies_true, true_and, true_implies, ite_run, then_ite]
    exact if_iff Iff.rfl (on_iff fun _ _ => if_iff (h1 _) (h2 _))
/-- `a |= b` -/
def orM (a b : V) : M V := match a, b with
  | .bool x, .bool z => return .bool (x || z)
  | a, b => match numOf a, numOf b with
    | some i, some j => return .int (intOr i j)
    | _, _ => if plain a = true ∧ plain b = true then raise (opX "|=" a b) else call "|=" [a, b]
def OrAt {β : Type} (a b : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop :=
  (∀ x z, a = .bool x → b = .bool z → K (.bool (x || z)) s) ∧ ((∀ x z, ¬(a = .bool x ∧ b = .bool z)) →
    (∀ i j, numOf a = some i → numOf b = some j → ∀ c, Union i j c → K (.int c) s) ∧
    (numOf a = none ∨ numOf b = none → (plain a = true ∧ plain b = true → y = (.error (opX "|=" a b), s)) ∧ (¬(plain a = true ∧ plain b = true) → On (w.ask "|=" [a, b] s) y K)))
theorem orAt_iff {β : Type} {a b w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : OrAt a b w s y K ↔ y = Then (orM a b w s) k := by
  by_cases q : ∃ x z, a = .bool x ∧ b = .bool z
  · obtain ⟨x, z, rfl, rfl⟩ := q
    exact ⟨fun l => (h _ _).1 (l.1 x z rfl rfl), fun l => ⟨fun _ _ p q => (by cases p; cases q; exact (h _ _).2 l), fun n => absurd ⟨rfl, rfl⟩ (n x z)⟩⟩
  · have n : ∀ x z, ¬(a = .bool x ∧ b = .bool z) := fun x z r => q ⟨x, z, r⟩
    have e : orM a b w s = (match numOf a, numOf b with
      | some i, some j => (.ok (.int (intOr i j)), s)
      | _, _ => if plain a = true ∧ plain b = true then (.error (opX "|=" a b), s) else w.ask "|=" [a, b] s : R V) := by
      cases a <;> cases b <;> first | exact absurd ⟨rfl, rfl⟩ (n _ _) | rfl
    rw [e]; unfold OrAt; simp only [union_iff]
    cases ha : numOf a with
    | none => simp only [reduceCtorEq, false_implies, implies_true, true_and, true_or, true_implies, then_ite]; exact ⟨fun l => (if_iff Iff.rfl (on_iff h)).1 (l.2 n), fun l => ⟨fun x z p q => absurd ⟨p, q⟩ (n x z), fun _ => (if_iff Iff.rfl (on_iff h)).2 l⟩⟩
    | some i => cases hb : numOf b with
      | none => simp only [reduceCtorEq, false_implies, implies_true, true_and, or_true, true_implies, then_ite]; exact ⟨fun l => (if_iff Iff.rfl (on_iff h)).1 (l.2 n), fun l => ⟨fun x z p q => absurd ⟨p, q⟩ (n x z), fun _ => (if_iff Iff.rfl (on_iff h)).2 l⟩⟩
      | some j => simp only [Option.some.injEq, reduceCtorEq, or_self, false_implies, and_true, then_ok]; exact ⟨fun l => (h _ _).1 (l.2 n i j rfl rfl _ rfl), fun l => ⟨fun x z p q => absurd ⟨p, q⟩ (n x z), fun _ i' j' p q c hc => by cases p; cases q; subst hc; exact (h _ _).2 l⟩⟩

/-! ### Names: `v.split('.')`, `t + v` -/
def nameParts (v : V) : M (List T) := match v with
  | .str t => return splitC 46 t
  | v => if plain v = true then raise (noAttrOf v "split") else do textsM (← call "split" [v, st "."])
def NameParts {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : List T → S → Prop) : Prop :=
  (∀ t, v = .str t → ∀ l, Parts 46 t l → K l s) ∧ ((∀ t, v ≠ .str t) → (plain v = true → y = (.error (noAttrOf v "split"), s)) ∧ (¬plain v = true → On (w.ask "split" [v, .str (cs ".")] s) y fun l s => IsTexts l s y fun l => K l s))
theorem nameParts_iff {β : Type} {v w s} {y : R β} {K} {k : List T → S → R β} (h : ∀ l s, K l s ↔ y = k l s) : NameParts v w s y K ↔ y = Then (nameParts v w s) k := by
  by_cases q : ∃ t, v = .str t
  · obtain ⟨t, rfl⟩ := q
    unfold NameParts; simp only [the_iff fun _ => parts_iff]
    exact ⟨fun l => (h _ _).1 (l.1 t rfl), fun l => ⟨fun _ p => (by cases p; exact (h _ _).2 l), fun n => absurd rfl (n t)⟩⟩
  · have n : ∀ t, v ≠ .str t := fun t p => q ⟨t, p⟩
    have e : nameParts v = if plain v = true then raise (noAttrOf v "split") else (do textsM (← call "split" [v, st "."]) : M (List T)) := by cases v <;> first | exact absurd rfl (n _) | rfl
    rw [e, ite_run, then_ite, bind_run, then_then, ask_run]
    have z := fun s => if_iff (c := plain v = true) (y := y) (A := y = (.error (noAttrOf v "split"), s)) Iff.rfl (on_iff (r := w.ask "split" [v, .str (cs ".")] s) (K := fun l s => IsTexts l s y fun l => K l s) (k := fun a s => Then (textsM a w s) k) fun _ _ => isTexts_iff fun _ => h _ _)
    exact ⟨fun l => (z s).1 (l.2 n), fun l => ⟨fun t p => absurd p (n t), fun _ => (z s).2 l⟩⟩
def concatX (v : V) : X := typeX (cs "can only concatenate str (not \"" ++ (typeName v ++ cs "\") to str"))
def concatM (a : T) (v : V) : M V := match v with
  | .str t => return .str (a ++ t)
  | v => if plain v = true then raise (concatX v) else call "+" [.str a, v]
def ConcatAt (a : T) (v : V) (w : World) (s : S) (y : R V) : Prop := (∀ t, v = .str t → y = (.ok (.str (a ++ t)), s)) ∧ ((∀ t, v ≠ .str t) → (plain v = true → y = (.error (concatX v), s)) ∧ (¬plain v = true → y = w.ask "+" [.str a, v] s))
theorem concat_iff {a v w s y} : ConcatAt a v w s y ↔ y = concatM a v w s := by
  by_cases q : ∃ t, v = .str t
  · obtain ⟨t, rfl⟩ := q; exact ⟨fun l => l.1 t rfl, fun l => ⟨fun _ p => (by cases p; exact l), fun n => absurd rfl (n t)⟩⟩
  · have n : ∀ t, v ≠ .str t := fun t p => q ⟨t, p⟩
    have e : concatM a v = if plain v = true then raise (concatX v) else call "+" [.str a, v] := by cases v <;> first | exact absurd rfl (n _) | rfl
    rw [e, ite_run, ← if_iff Iff.rfl Iff.rfl]; exact ⟨fun l => l.2 n, fun l => ⟨fun t p => absurd p (n t), fun _ => l⟩⟩
/-- `t.rstrip('\n')` -/
def noEnds (t : T) : T := (t.reverse.dropWhile (· == 10)).reverse
def Unended (t r : T) : Prop := ∃ e, t = r ++ e ∧ (∀ c ∈ e, c = 10) ∧ r.getLast? ≠ some 10
theorem unended_iff {t r} : Unended t r ↔ r = noEnds t := by
  unfold Unended noEnds
  constructor
  · rintro ⟨e, rfl, h1, h2⟩
    rw [List.reverse_append, (takeWhile_stop (p := (· == 10)) (w := e.reverse) (r := r.reverse) (fun c hc => by simp [h1 c (List.mem_reverse.1 hc)]) fun c hc => by
      rw [List.head?_reverse] at hc; simp; intro q; subst q; exact h2 hc).2, List.reverse_reverse]
  · rintro rfl
    refine ⟨(t.reverse.takeWhile (· == 10)).reverse, by rw [← List.reverse_append, List.takeWhile_append_dropWhile, List.reverse_reverse], fun c hc => by simpa using Pdb.mem_takeWhile (List.mem_reverse.1 hc), fun h => ?_⟩
    rw [List.getLast?_reverse] at h
    have := List.head?_dropWhile_not (p := (· == 10)) (l := t.reverse); rw [h] at this; simp at this

/-! ### _DocTestCaseRunner (:2308-2356) -/
def cr (n : String) : M V := getA (cs ("self." ++ n)) "_DocTestCaseRunner"
def CR {β : Type} (s : S) (n : String) (y : R β) (K : V → Prop) : Prop := Get s ("self." ++ n) "_DocTestCaseRunner" y K
theorem cr_iff {β : Type} {s : S} {n} {y : R β} {K} {k : V → S → R β} {w} (h : ∀ v, K v ↔ y = k v s) : CR s n y K ↔ y = Then (cr n w s) k := get_iff h
/-- The method of the result is looked for before its arguments are made. -/
def methodOf (v : V) (n : String) : M V := if plain v = true then raise (noAttrOf v n) else return v
def HasMethod {β : Type} (v : V) (n : String) (s : S) (y : R β) (K : Prop) : Prop := (plain v = true → y = (.error (noAttrOf v n), s)) ∧ (¬plain v = true → K)
theorem hasMethod_iff {β : Type} {v n} {s : S} {y : R β} {K} {k : V → S → R β} {w} (h : K ↔ y = k v s) : HasMethod v n s y K ↔ y = Then (methodOf v n w s) k := by
  unfold methodOf; rw [ite_run, then_ite]; exact if_iff Iff.rfl h
def caseRunnerInit (args : List V) (case result : V) (kw : List (T × V)) : M V := do
  let _ ← call "DocTestRunner.__init__" (me :: args) kw
  puts [(cs "self._test_case", case), (cs "self._test_result", result), (cs "self._examplenum", .int 0)]
  return .none
def subTest : M V := do
  let c ← cr "_test_case"
  let t ← strM (← cr "_examplenum")
  let r ← call "unittest.case._SubTest" [c, .str t, .dict .nil]
  let n ← number (← cr "_examplenum")
  set "self._examplenum" (.int (n + 1))
  return r
def addSkip (_out _test _exampl : V) : M V := do
  let r ← cr "_test_result"
  let t ← call "self._subTest"
  let _ ← call "unittest.case._addSkip" [r, t, st ""]
  return .none
/-- `self._test_result.addSubTest(self._test_case, self._subTest(), info)` -/
def tellResult (info : V) : M V := do
  let r ← methodOf (← cr "_test_result") "addSubTest"
  let c ← cr "_test_case"
  let t ← call "self._subTest"
  let _ ← call "addSubTest" [r, c, t, info]
  return .none
def addSuccess (_out _test _exampl _got : V) : M V := tellResult .none
def addUnexpected (_out test exampl info : V) : M V := do
  let (a, b, c) ← triple info
  let tb ← call "self._add_traceback" [c, test, exampl]
  tellResult (V.list [a, b, tb])
def addFailure (_out test exampl got : V) : M V := do
  let a ← indentV (← readA exampl "source")
  let c ← cr "_checker"
  let o ← cr "optionflags"
  let d ← text (← call "output_difference" [c, exampl, got, o])
  let case ← cr "_test_case"
  let e ← call "failureException" [case, .str (cs "Failed example:\n" ++ (a ++ noEnds d))]
  let tb ← call "self._add_traceback" [.none, test, exampl]
  let t ← call "type" [e]
  tellResult (V.list [t, e, tb])
def space_ (l : List (String × V)) : M V := call "types.SimpleNamespace" [] (l.map fun x => (cs x.1, x.2))
def lineSum (test exampl : V) : M V := do
  let b ← (if (← readA test "lineno") = .none then return true else return decide ((← readA exampl "lineno") = .none) : M Bool)
  if b = true then return .none else
  let i ← number (← readA test "lineno")
  let j ← number (← readA exampl "lineno")
  return .int (i + j + 1)
def addTraceback (traceback test exampl : V) : M V := do
  let n ← lineSum test exampl
  let g ← readA test "globs"
  let f ← readA test "filename"
  let a ← readA test "name"
  let code ← space_ [("co_filename", f), ("co_name", a)]
  let frame ← space_ [("f_globals", g), ("f_code", code)]
  space_ [("tb_frame", frame), ("tb_next", traceback), ("tb_lasti", .int (-1)), ("tb_lineno", n)]

def CaseRunnerInitAt (args : List V) (case result : V) (kw : List (T × V)) (w : World) (s : S) (y : R V) : Prop := On (w.ask "DocTestRunner.__init__" (me :: args) s kw) y fun _ s =>
  y = (.ok .none, s.put [(cs "self._test_case", case), (cs "self._test_result", result), (cs "self._examplenum", .int 0)])
theorem caseRunnerInit_iff {a b c d w s y} : CaseRunnerInitAt a b c d w s y ↔ y = caseRunnerInit a b c d w s := by
  unfold caseRunnerInit; simp only [bind_run, ask_run]; exact on_iff fun _ _ => Iff.rfl
/-- The number of the example as a text; it goes up by one behind the call. -/
def SubTestAt (w : World) (s : S) (y : R V) : Prop := CR s "_test_case" y fun c => CR s "_examplenum" y fun n => Str n w s y fun t s => On (w.ask "unittest.case._SubTest" [c, .str t, .dict .nil] s) y fun r s =>
  CR s "_examplenum" y fun n => IsNumber n s y fun i => y = (.ok r, s.put [(cs "self._examplenum", .int (i + 1))])
theorem subTest_iff {w s y} : SubTestAt w s y ↔ y = subTest w s := by
  unfold subTest; simp only [bind_run, ask_run]
  exact cr_iff fun _ => cr_iff fun _ => str_iff fun _ _ => on_iff fun _ _ => cr_iff fun _ => isNumber_iff fun _ => Iff.rfl
def AddSkipAt (w : World) (s : S) (y : R V) : Prop := CR s "_test_result" y fun r => On (w.ask "self._subTest" [] s) y fun t s => On (w.ask "unittest.case._addSkip" [r, t, .str []] s) y fun _ s => y = (.ok .none, s)
theorem addSkip_iff {a b c w s y} : AddSkipAt w s y ↔ y = addSkip a b c w s := by
  unfold addSkip; simp only [bind_run, ask_run]; exact cr_iff fun _ => on_iff fun _ _ => on_iff fun _ _ => Iff.rfl
/-- The result gets the case, the subtest and info; None and the like have no addSubTest, and this is seen first. -/
def ToldResult (info : V) (w : World) (s : S) (y : R V) : Prop := CR s "_test_result" y fun r => HasMethod r "addSubTest" s y (CR s "_test_case" y fun c => On (w.ask "self._subTest" [] s) y fun t s =>
  On (w.ask "addSubTest" [r, c, t, info] s) y fun _ s => y = (.ok .none, s))
theorem resultTold_iff {i w s y} : ToldResult i w s y ↔ y = tellResult i w s := by
  unfold tellResult; simp only [bind_run, ask_run, then_then]
  exact cr_iff fun _ => hasMethod_iff (cr_iff fun _ => on_iff fun _ _ => on_iff fun _ _ => Iff.rfl)
def AddUnexpectedAt (test exampl info : V) (w : World) (s : S) (y : R V) : Prop := IsTriple info s y fun a b c => On (w.ask "self._add_traceback" [c, test, exampl] s) y fun tb s => ToldResult (V.list [a, b, tb]) w s y
theorem addUnexpected_iff {o a b c w s y} : AddUnexpectedAt a b c w s y ↔ y = addUnexpected o a b c w s := by
  unfold addUnexpected; rw [bind_run]; exact isTriple_iff fun _ _ _ => on_iff fun _ _ => resultTold_iff
/-- The exception is failureException of the case, called with the source, indented, and the difference without the line ends at its end. -/
def AddFailureAt (test exampl got : V) (w : World) (s : S) (y : R V) : Prop := Read exampl "source" w s y fun u s => On (w.ask "_indent" [u] s) y fun a s => IsText a s y fun a => CR s "_checker" y fun c => CR s "optionflags" y fun o =>
  On (w.ask "output_difference" [c, exampl, got, o] s) y fun d s => IsText d s y fun d => CR s "_test_case" y fun case => ∀ r, Unended d r → On (w.ask "failureException" [case, .str (cs "Failed example:\n" ++ (a ++ r))] s) y fun e s =>
    On (w.ask "self._add_traceback" [.none, test, exampl] s) y fun tb s => On (w.ask "type" [e] s) y fun t s => ToldResult (V.list [t, e, tb]) w s y
theorem addFailure_iff {o a b c w s y} : AddFailureAt a b c w s y ↔ y = addFailure o a b c w s := by
  unfold addFailure indentV AddFailureAt; simp only [bind_run, ask_run, then_then, the_iff fun _ => unended_iff]
  exact read_iff fun _ _ => on_iff fun _ _ => isText_iff fun _ => cr_iff fun _ => cr_iff fun _ => on_iff fun _ _ => isText_iff fun _ => cr_iff fun _ => on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => resultTold_iff
/-- None when one of the two line numbers is None, and else their sum and 1; they are read a second time for this. -/
def LineSum (test exampl : V) (w : World) (s : S) (y : R V) : Prop := Read test "lineno" w s y fun a s => (a = .none → y = (.ok .none, s)) ∧ (¬a = .none → Read exampl "lineno" w s y fun b s => (b = .none → y = (.ok .none, s)) ∧ (¬b = .none →
  Read test "lineno" w s y fun a s => IsNumber a s y fun i => Read exampl "lineno" w s y fun b s => IsNumber b s y fun j => y = (.ok (.int (i + j + 1)), s)))
theorem lineSum_iff {a b w s y} : LineSum a b w s y ↔ y = lineSum a b w s := by
  unfold lineSum; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok, if_true, decide_eq_true_eq]
  exact read_iff fun _ _ => if_iff Iff.rfl (read_iff fun _ _ => if_iff Iff.rfl (read_iff fun _ _ => isNumber_iff fun _ => read_iff fun _ _ => isNumber_iff fun _ => Iff.rfl))
def AddTracebackAt (traceback test exampl : V) (w : World) (s : S) (y : R V) : Prop := Step (LineSum test exampl w s) y fun n s => Read test "globs" w s y fun g s => Read test "filename" w s y fun f s => Read test "name" w s y fun a s =>
  On (w.ask "types.SimpleNamespace" [] s [(cs "co_filename", f), (cs "co_name", a)]) y fun code s => On (w.ask "types.SimpleNamespace" [] s [(cs "f_globals", g), (cs "f_code", code)]) y fun frame s =>
    y = w.ask "types.SimpleNamespace" [] s [(cs "tb_frame", frame), (cs "tb_next", traceback), (cs "tb_lasti", .int (-1)), (cs "tb_lineno", n)]
theorem addTraceback_iff {a b c w s y} : AddTracebackAt a b c w s y ↔ y = addTraceback a b c w s := by
  unfold addTraceback space_; simp only [bind_run, ask_run]
  exact step_iff (fun _ => lineSum_iff) fun _ _ => read_iff fun _ _ => read_iff fun _ _ => read_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => Iff.rfl

/-! ### DocTestCase (:2359-2519) -/
def dc (n : String) : M V := getA (cs ("self." ++ n)) "DocTestCase"
def DC {β : Type} (s : S) (n : String) (y : R β) (K : V → Prop) : Prop := Get s ("self." ++ n) "DocTestCase" y K
theorem dc_iff {β : Type} {s : S} {n} {y : R β} {K} {k : V → S → R β} {w} (h : ∀ v, K v ↔ y = k v s) : DC s n y K ↔ y = Then (dc n w s) k := get_iff h
def caseInit (test flags setUp tearDown checker : V) : M V := do
  let _ ← call "unittest.TestCase.__init__" [me]
  puts [(cs "self._dt_optionflags", flags), (cs "self._dt_checker", checker), (cs "self._dt_test", test), (cs "self._dt_setUp", setUp), (cs "self._dt_tearDown", tearDown)]
  return .none
def caseInitA (test : V) (flags setUp tearDown checker : Option V) : M V := caseInit test (dflt flags (.int 0)) (dflt setUp .none) (dflt tearDown .none) (dflt checker .none)
/-- `f(test)` for the function in the attribute n, when it is not None -/
def hook (n : String) (test : V) : M V := do
  if (← dc n) = .none then return .none else
  let f ← dc n
  let _ ← call "call" [f, test]
  return .none
def caseSetUp : M V := do
  let test ← dc "_dt_test"
  let g ← call "copy" [← readP test "globs"]
  set "self._dt_globs" g
  hook "_dt_setUp" test
def caseTearDown : M V := do
  let test ← dc "_dt_test"
  let _ ← hook "_dt_tearDown" test
  let _ ← call "clear" [← readP test "globs"]
  let g ← readP test "globs"
  let _ ← call "update" [g, ← dc "_dt_globs"]
  return .none
def caseRun (result : V) : M V := do set "self._test_result" result; call "unittest.TestCase.run" [me, result]
def caseRunA (result : Option V) : M V := caseRun (dflt result .none)
def skipX (t : String) : X := builtinX "SkipTest" [] (cs t)
def caseFlags (flags : V) : M V := do
  let b ← hasReporting flags
  if b.truth = true then return flags else orM flags (← globM "_unittest_reportflags")
def runCase : M V := do
  let test ← dc "_dt_test"
  let flags ← dc "_dt_optionflags"
  let result ← dc "_test_result"
  let flags ← caseFlags flags
  let ff ← call "getattr" [result, st "failfast", .bool false]
  let flags ← (if ff.truth = true then orM flags (.int 1024) else return flags)
  let c ← dc "_dt_checker"
  let runner ← call "_DocTestCaseRunner" [] [(cs "optionflags", flags), (cs "checker", c), (cs "verbose", .bool false), (cs "test_case", me), (cs "test_result", result)]
  let r ← call "run" [runner, test] [(cs "clear_globs", .bool false)]
  let a ← readA r "skipped"
  let b ← readA r "attempted"
  if (← eqM a b).truth = true then raise (skipX "all examples were skipped") else return .none
def lineText (test : V) : M T := do
  if (← readP test "lineno") = .none then return cs "unknown line number" else pctM strM (← readP test "lineno")
def failureText (err : V) : M V := do
  let test ← dc "_dt_test"
  let line ← lineText test
  let l ← nameParts (← readP test "name")
  let a ← strM (← readP test "name")
  let b ← strM (← readP test "filename")
  let e ← strM err
  return .str (cs "Failed doctest test for " ++ (a ++ (cs "\n  File \"" ++ (b ++ (cs "\", line " ++ (line ++ (cs ", in " ++ (l.getLast?.getD [] ++ (cs "\n\n" ++ e)))))))))
def caseDebug : M V := do
  let _ ← call "self.setUp"
  let o ← dc "_dt_optionflags"
  let c ← dc "_dt_checker"
  let runner ← call "DebugRunner" [] [(cs "optionflags", o), (cs "checker", c), (cs "verbose", .bool false)]
  let _ ← call "run" [runner, ← dc "_dt_test"] [(cs "clear_globs", .bool false)]
  let _ ← call "self.tearDown"
  return .none
def caseId : M V := do readP (← dc "_dt_test") "name"
def caseFields : List String := ["_dt_test", "_dt_optionflags", "_dt_setUp", "_dt_tearDown", "_dt_checker"]
def caseEq (cls : T) (same : Bool) : M V := if same = false then return notImpl else sameAll cls caseFields
def caseHash (cls : T) : M V := do call "hash" [V.list (← fieldsOf cls ["_dt_optionflags", "_dt_setUp", "_dt_tearDown", "_dt_checker"])]
def indexX : X := builtinX "IndexError" ["LookupError"] (cs "list index out of range")
def caseRepr : M V := do
  let l ← nameParts (← readP (← dc "_dt_test") "name")
  match l.getLast? with
  | none => raise indexX
  | some x => return .str (x ++ (cs " (" ++ (joinC 46 l.dropLast ++ cs ")")))
def caseShort : M V := do concatM (cs "Doctest: ") (← readP (← dc "_dt_test") "name")

def CaseInitAt (test flags setUp tearDown checker : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "unittest.TestCase.__init__" [me] s) y fun _ s =>
  y = (.ok .none, s.put [(cs "self._dt_optionflags", flags), (cs "self._dt_checker", checker), (cs "self._dt_test", test), (cs "self._dt_setUp", setUp), (cs "self._dt_tearDown", tearDown)])
theorem caseInit_iff {a b c d e w s y} : CaseInitAt a b c d e w s y ↔ y = caseInit a b c d e w s := by
  unfold caseInit; simp only [bind_run, ask_run]; exact on_iff fun _ _ => Iff.rfl
/-- The function in n is called with the test, unless it is None. -/
def HookAt {β : Type} (n : String) (test : V) (w : World) (s : S) (y : R β) (K : S → Prop) : Prop := DC s n y fun f => (f = .none → K s) ∧ (¬f = .none → On (w.ask "call" [f, test] s) y fun _ s => K s)
theorem hook_iff {β : Type} {n t w s} {y : R β} {K} {k : V → S → R β} (h : ∀ s, K s ↔ y = k .none s) : HookAt n t w s y K ↔ y = Then (hook n t w s) k := by
  unfold hook; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]
  unfold HookAt DC
  cases q : s.attrs (cs ("self." ++ n)) with
  | none =>
    have e : dc n w s = (.error (noAttr (cs ("self." ++ n)) "DocTestCase"), s) := by unfold dc getA; rw [q]
    rw [e]; exact ⟨fun l => l.1 q, fun l => ⟨fun _ => l, fun _ p => by rw [q] at p; cases p⟩⟩
  | some f =>
    have e : dc n w s = (.ok f, s) := by unfold dc getA; rw [q]
    simp only [e, then_ok, ask_run]
    have := if_iff (c := f = .none) (h s) (on_iff (r := w.ask "call" [f, t] s) fun _ s => h s)
    rw [← this]; exact ⟨fun l => l.2 f q, fun l => ⟨fun p => (by rw [q] at p; cases p), fun _ p => by rw [q] at p; cases p; exact l⟩⟩
def SetUpAt (w : World) (s : S) (y : R V) : Prop := DC s "_dt_test" y fun test => ReadP test "globs" w s y fun g s => On (w.ask "copy" [g] s) y fun g s => HookAt "_dt_setUp" test w (s.put [(cs "self._dt_globs", g)]) y fun s => y = (.ok .none, s)
theorem setUp_iff {w s y} : SetUpAt w s y ↔ y = caseSetUp w s := by
  unfold caseSetUp; simp only [bind_run, ask_run, then_then, set_run, then_ok]
  refine dc_iff fun t => readP_iff fun _ _ => on_iff fun _ _ => ?_
  have := hook_iff (n := "_dt_setUp") (t := t) (w := w) (y := y) (K := fun s => y = (.ok .none, s)) (k := fun v s => (.ok v, s)) (s := ‹S›.put [(cs "self._dt_globs", ‹V›)]) fun _ => Iff.rfl
  rw [then_pure] at this; exact this
/-- The globals are emptied, and get those that setUp kept. -/
def TearDownAt (w : World) (s : S) (y : R V) : Prop := DC s "_dt_test" y fun test => HookAt "_dt_tearDown" test w s y fun s => ReadP test "globs" w s y fun g s => On (w.ask "clear" [g] s) y fun _ s => ReadP test "globs" w s y fun g s =>
  DC s "_dt_globs" y fun old => On (w.ask "update" [g, old] s) y fun _ s => y = (.ok .none, s)
theorem tearDown_iff {w s y} : TearDownAt w s y ↔ y = caseTearDown w s := by
  unfold caseTearDown; simp only [bind_run, ask_run, then_then]
  exact dc_iff fun _ => hook_iff fun _ => readP_iff fun _ _ => on_iff fun _ _ => readP_iff fun _ _ => dc_iff fun _ => on_iff fun _ _ => Iff.rfl
def CaseRunAt (result : V) (w : World) (s : S) (y : R V) : Prop := y = w.ask "unittest.TestCase.run" [me, result] (s.put [(cs "self._test_result", result)])
/-- The flags of the module are added when there is no reporting flag, and 1024 when the result says failfast. -/
def RunCaseAt (w : World) (s : S) (y : R V) : Prop := DC s "_dt_test" y fun test => DC s "_dt_optionflags" y fun flags => DC s "_test_result" y fun result =>
  Step (fun x : R V => Reports flags w s x (fun s => x = (.ok flags, s)) fun s => Glob s "_unittest_reportflags" x fun more => OrAt flags more w s x fun v s => x = (.ok v, s)) y fun flags s =>
  On (w.ask "getattr" [result, .str (cs "failfast"), .bool false] s) y fun ff s => Step (fun x : R V => (ff.truth = true → OrAt flags (.int 1024) w s x fun v s => x = (.ok v, s)) ∧ (¬ff.truth = true → x = (.ok flags, s))) y fun flags s =>
  DC s "_dt_checker" y fun c => On (w.ask "_DocTestCaseRunner" [] s [(cs "optionflags", flags), (cs "checker", c), (cs "verbose", .bool false), (cs "test_case", me), (cs "test_result", result)]) y fun runner s =>
  On (w.ask "run" [runner, test] s [(cs "clear_globs", .bool false)]) y fun r s => Read r "skipped" w s y fun a s => Read r "attempted" w s y fun b s => Compared a b w s y fun e s =>
    (e.truth = true → y = (.error (builtinX "SkipTest" [] (cs "all examples were skipped")), s)) ∧ (¬e.truth = true → y = (.ok .none, s))
theorem runCase_iff {w s y} : RunCaseAt w s y ↔ y = runCase w s := by
  unfold runCase; simp only [bind_run, ask_run, ite_run]
  have orR : ∀ a b (s : S) (x : R V), (OrAt a b w s x fun v s => x = (.ok v, s)) ↔ x = orM a b w s := fun a b s x => by
    have := orAt_iff (a := a) (b := b) (w := w) (s := s) (y := x) (k := fun v s => (.ok v, s)) fun _ _ => Iff.rfl
    rw [then_pure] at this; exact this
  refine dc_iff fun _ => dc_iff fun f => dc_iff fun _ => step_iff (fun x => ?_) fun _ _ => on_iff fun _ _ => step_iff (fun x => if_iff (orR _ _ _ _) Iff.rfl) fun _ _ => dc_iff fun _ => on_iff fun _ _ => on_iff fun _ _ => read_iff fun _ _ => read_iff fun _ _ =>
    compared_iff fun _ _ => if_iff Iff.rfl Iff.rfl
  unfold caseFlags; simp only [bind_run, ite_run]
  exact reports_iff (fun _ => Iff.rfl) fun _ => glob_iff fun _ => orR _ _ _ _
def LineText {β : Type} (test : V) (w : World) (s : S) (y : R β) (K : T → S → Prop) : Prop := ReadP test "lineno" w s y fun n s => (n = .none → K (cs "unknown line number") s) ∧ (¬n = .none → ReadP test "lineno" w s y fun n s => PctAt (fun v K => Str v w s y K) n s y K)
theorem lineText_iff {β : Type} {t w s} {y : R β} {K} {k : T → S → R β} (h : ∀ t s, K t s ↔ y = k t s) : LineText t w s y K ↔ y = Then (lineText t w s) k := by
  unfold lineText; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]
  exact readP_iff fun _ _ => if_iff (h _ _) (readP_iff fun _ s => pctM_iff (f := strM) (F := fun v K => Str v w s y K) (fun _ _ _ h => str_iff h) h)
/-- What stands behind the last dot of the name; the values become texts one behind the other. -/
def FailureTextAt (err : V) (w : World) (s : S) (y : R V) : Prop := DC s "_dt_test" y fun test => LineText test w s y fun line s => ReadP test "name" w s y fun n s => NameParts n w s y fun l s =>
  ReadP test "name" w s y fun a s => Str a w s y fun a s => ReadP test "filename" w s y fun b s => Str b w s y fun b s => Str err w s y fun e s => ∀ last, (l = [] → last = []) → (∀ i x, l = i ++ [x] → last = x) →
    y = (.ok (.str (cs "Failed doctest test for " ++ (a ++ (cs "\n  File \"" ++ (b ++ (cs "\", line " ++ (line ++ (cs ", in " ++ (last ++ (cs "\n\n" ++ e)))))))))), s)
theorem last_only {l : List T} {last : T} : ((l = [] → last = []) ∧ (∀ i x, l = i ++ [x] → last = x)) ↔ last = l.getLast?.getD [] := by
  constructor
  · intro ⟨h1, h2⟩
    rcases List.eq_nil_or_concat l with rfl | ⟨i, x, rfl⟩
    · exact h1 rfl
    · rw [List.concat_eq_append] at h2 ⊢; rw [h2 i x rfl]; simp
  · rintro rfl; exact ⟨fun h => by subst h; rfl, fun i x h => by subst h; simp⟩
theorem failureText_iff {e w s y} : FailureTextAt e w s y ↔ y = failureText e w s := by
  unfold failureText; simp only [bind_run]
  refine dc_iff fun _ => lineText_iff fun _ _ => readP_iff fun _ _ => nameParts_iff fun _ _ => readP_iff fun _ _ => str_iff fun _ _ => readP_iff fun _ _ => str_iff fun _ _ => str_iff fun _ _ => ?_
  exact ⟨fun h => h _ (last_only.2 rfl).1 (last_only.2 rfl).2, fun h last h1 h2 => by rw [last_only.1 ⟨h1, h2⟩]; exact h⟩
def CaseDebugAt (w : World) (s : S) (y : R V) : Prop := On (w.ask "self.setUp" [] s) y fun _ s => DC s "_dt_optionflags" y fun o => DC s "_dt_checker" y fun c =>
  On (w.ask "DebugRunner" [] s [(cs "optionflags", o), (cs "checker", c), (cs "verbose", .bool false)]) y fun runner s => DC s "_dt_test" y fun test => On (w.ask "run" [runner, test] s [(cs "clear_globs", .bool false)]) y fun _ s =>
    On (w.ask "self.tearDown" [] s) y fun _ s => y = (.ok .none, s)
theorem caseDebug_iff {w s y} : CaseDebugAt w s y ↔ y = caseDebug w s := by
  unfold caseDebug; simp only [bind_run, ask_run]
  exact on_iff fun _ _ => dc_iff fun _ => dc_iff fun _ => on_iff fun _ _ => dc_iff fun _ => on_iff fun _ _ => on_iff fun _ _ => Iff.rfl
theorem readP_run {o n w s} {y : R V} : (ReadP o n w s y fun v s => y = (.ok v, s)) ↔ y = readP o n w s := by
  have := readP_iff (o := o) (n := n) (w := w) (s := s) (y := y) (k := fun v s => (.ok v, s)) fun _ _ => Iff.rfl
  rw [then_pure] at this; exact this
def CaseIdAt (w : World) (s : S) (y : R V) : Prop := DC s "_dt_test" y fun test => ReadP test "name" w s y fun n s => y = (.ok n, s)
theorem caseId_iff {w s y} : CaseIdAt w s y ↔ y = caseId w s := by unfold caseId; rw [bind_run]; exact dc_iff fun _ => readP_run
theorem caseEq_iff {a b w s y} : EqAt ["_dt_test", "_dt_optionflags", "_dt_setUp", "_dt_tearDown", "_dt_checker"] a b w s y ↔ y = caseEq a b w s := by unfold caseEq; rw [ite_run]; exact if_iff Iff.rfl (fields_iff _ _)
def CaseHashAt (cls : T) (w : World) (s : S) (y : R V) : Prop := Field s "self" cls "_dt_optionflags" y fun a => Field s "self" cls "_dt_setUp" y fun b => Field s "self" cls "_dt_tearDown" y fun c => Field s "self" cls "_dt_checker" y fun d =>
  y = w.ask "hash" [V.list [a, b, c, d]] s
theorem caseHash_iff {c w s y} : CaseHashAt c w s y ↔ y = caseHash c w s := by
  unfold caseHash fieldsOf fieldsOf fieldsOf fieldsOf fieldsOf; simp only [bind_run, then_then, pure_run, then_ok]
  exact field_iff fun _ => field_iff fun _ => field_iff fun _ => field_iff fun _ => Iff.rfl
def CaseReprAt (w : World) (s : S) (y : R V) : Prop := DC s "_dt_test" y fun test => ReadP test "name" w s y fun n s => NameParts n w s y fun l s =>
  (l = [] → y = (.error (builtinX "IndexError" ["LookupError"] (cs "list index out of range")), s)) ∧ ∀ i x, l = i ++ [x] → y = (.ok (.str (x ++ (cs " (" ++ (joinC 46 i ++ cs ")")))), s)
theorem caseRepr_iff {w s y} : CaseReprAt w s y ↔ y = caseRepr w s := by
  unfold caseRepr; simp only [bind_run, then_then]
  refine dc_iff fun _ => readP_iff fun _ _ => nameParts_iff fun l _ => ?_
  rcases List.eq_nil_or_concat l with rfl | ⟨i, x, rfl⟩
  · exact ⟨fun l => l.1 rfl, fun l => ⟨fun _ => l, fun i x h => by cases i <;> cases h⟩⟩
  · rw [List.concat_eq_append]; simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, List.dropLast_concat]
    exact ⟨fun l => l.2 i x rfl, fun l => ⟨fun h => (by cases i <;> cases h), fun i' x' h => (by obtain ⟨rfl, h2⟩ := List.append_inj' h rfl; cases h2; exact l)⟩⟩
def CaseShortAt (w : World) (s : S) (y : R V) : Prop := DC s "_dt_test" y fun test => ReadP test "name" w s y fun n s => ConcatAt (cs "Doctest: ") n w s y
theorem caseShort_iff {w s y} : CaseShortAt w s y ↔ y = caseShort w s := by unfold caseShort; simp only [bind_run, then_then]; exact dc_iff fun _ => readP_iff fun _ _ => concat_iff

/-! ### SkipDocTestCase and _DocTestSuite (:2521-2541) -/
def skipInit (module : V) : M V := do
  set "self.module" module
  let _ ← call "DocTestCase.__init__" [me, .none]
  return .none
def skipSetUp : M V := do let _ ← call "self.skipTest" [st "DocTestSuite will not work with -O2 and above"]; return .none
def nothing0 : M V := return .none
def nothing1 (_ : V) : M V := return .none
def skipShort : M V := do return .str (cs "Skipping tests from " ++ (← pctM strM (← readP (← getA (cs "self.module") "SkipDocTestCase") "__name__")))
def SkipInitAt (module : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "DocTestCase.__init__" [me, .none] (s.put [(cs "self.module", module)])) y fun _ s => y = (.ok .none, s)
theorem skipInit_iff {a w s y} : SkipInitAt a w s y ↔ y = skipInit a w s := on_iff fun _ _ => Iff.rfl
def SkipSetUpAt (w : World) (s : S) (y : R V) : Prop := On (w.ask "self.skipTest" [.str (cs "DocTestSuite will not work with -O2 and above")] s) y fun _ s => y = (.ok .none, s)
theorem skipSetUp_iff {w s y} : SkipSetUpAt w s y ↔ y = skipSetUp w s := on_iff fun _ _ => Iff.rfl
def SkipShortAt (w : World) (s : S) (y : R V) : Prop := Get s "self.module" "SkipDocTestCase" y fun m => ReadP m "__name__" w s y fun n s => PctAt (fun v K => Str v w s y K) n s y fun t s => y = (.ok (.str (cs "Skipping tests from " ++ t)), s)
theorem skipShort_iff {w s y} : SkipShortAt w s y ↔ y = skipShort w s := by
  unfold skipShort; simp only [bind_run, then_then]
  exact get_iff fun _ => readP_iff fun _ s => pctM_iff (f := strM) (F := fun v K => Str v w s y K) (fun _ _ _ h => str_iff h) fun _ _ => Iff.rfl

/-! ### DocTestSuite (:2544-2606) -/
def subX (v : V) : X := typeX (cs "'" ++ (typeName v ++ cs "' object is not subscriptable"))
/-- module.__file__, without the c of .pyc -/
def cutC (f : V) : M V := match f with
  | .str t => return .str (if cs ".pyc" <:+ t then t.dropLast else t)
  | v => if plain v = true then raise (subX v) else raise badShape
def fileOf (module : V) : M V := do cutC (← readP module "__file__")
def suiteTest (module suite : V) (options : List (T × V)) (test : V) : M V := do
  let l ← listM (← readA test "examples")
  if l.length = 0 then return .none else
  let _ ← (if (← readA test "filename").truth = false then do let f ← fileOf module; call "setattr" [test, st "filename", f] else return .none : M V)
  let c ← call "DocTestCase" [test] options
  call "addTest" [suite, c]
def docTestSuite (module globs extraglobs finder : V) (options : List (T × V)) : M V := do
  let finder ← (if finder = .none then call "DocTestFinder" else return finder)
  let module ← call "_normalize_module" [module]
  let tests ← listM (← call "find" [finder, module] [(cs "globs", globs), (cs "extraglobs", extraglobs)])
  let skip ← (if tests = [] then return decide (2 ≤ (← number (← call "sys.flags.optimize"))) else return false : M Bool)
  if skip = true then do
    let suite ← call "_DocTestSuite"
    let c ← call "SkipDocTestCase" [module]
    let _ ← call "addTest" [suite, c]
    return suite
  else
    let tests ← listM (← call "sort" [V.list tests])
    let suite ← call "_DocTestSuite"
    let _ ← eachP (suiteTest module suite options) tests
    return suite
def docTestSuiteA (module globs extraglobs finder : Option V) (options : List (T × V)) : M V := docTestSuite (dflt module .none) (dflt globs .none) (dflt extraglobs .none) (dflt finder .none) options
def FileOf {β : Type} (module : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := ReadP module "__file__" w s y fun f s =>
  (∀ t, f = .str t → (∀ a, t = a ++ cs ".pyc" → K (.str (a ++ cs ".py")) s) ∧ ((¬∃ a, t = a ++ cs ".pyc") → K (.str t) s)) ∧
  ((∀ t, f ≠ .str t) → (plain f = true → y = (.error (typeX (cs "'" ++ (typeName f ++ cs "' object is not subscriptable"))), s)) ∧ (¬plain f = true → y = (.error badShape, s)))
theorem fileOf_iff {β : Type} {m w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : FileOf m w s y K ↔ y = Then (fileOf m w s) k := by
  unfold fileOf; simp only [bind_run, then_then]
  refine readP_iff fun f s => ?_
  by_cases q : ∃ t, f = .str t
  · obtain ⟨t, rfl⟩ := q
    show _ ↔ y = k (.str (if cs ".pyc" <:+ t then t.dropLast else t)) s
    rw [← h]
    have e : ((∀ a, t = a ++ cs ".pyc" → K (.str (a ++ cs ".py")) s) ∧ ((¬∃ a, t = a ++ cs ".pyc") → K (.str t) s)) ↔ K (.str (if cs ".pyc" <:+ t then t.dropLast else t)) s := by
      by_cases p : cs ".pyc" <:+ t
      · obtain ⟨a, rfl⟩ := p
        rw [if_pos ⟨a, rfl⟩, show (a ++ cs ".pyc").dropLast = a ++ cs ".py" by rw [List.dropLast_append_of_ne_nil (by decide)]; rfl]
        exact ⟨fun l => l.1 a rfl, fun l => ⟨fun b hb => by rw [← List.append_cancel_right hb]; exact l, fun n => absurd ⟨a, rfl⟩ n⟩⟩
      · rw [if_neg p]; exact ⟨fun l => l.2 fun ⟨a, ha⟩ => p ⟨a, ha.symm⟩, fun l => ⟨fun a ha => absurd ⟨a, ha.symm⟩ p, fun _ => l⟩⟩
    rw [← e]; exact ⟨fun l => l.1 t rfl, fun l => ⟨fun _ p => (by cases p; exact l), fun n => absurd rfl (n t)⟩⟩
  · have n : ∀ t, f ≠ .str t := fun t p => q ⟨t, p⟩
    have e : cutC f = if plain f = true then raise (subX f) else raise badShape := by cases f <;> first | exact absurd rfl (n _) | rfl
    rw [e, ite_run, then_ite, ← if_iff Iff.rfl Iff.rfl]; exact ⟨fun l => l.2 n, fun l => ⟨fun t p => absurd p (n t), fun _ => l⟩⟩
/-- A test without examples is left out; one without a filename gets that of the module. -/
def SuiteTestAt (module suite : V) (options : List (T × V)) (test : V) (w : World) (s : S) (y : R V) : Prop := Read test "examples" w s y fun l s => IsList l s y fun l => (l.length = 0 → y = (.ok .none, s)) ∧ (¬l.length = 0 →
  Read test "filename" w s y fun f s =>
    let Add (s : S) : Prop := On (w.ask "DocTestCase" [test] s options) y fun c s => y = w.ask "addTest" [suite, c] s
    (f.truth = false → FileOf module w s y fun f s => On (w.ask "setattr" [test, .str (cs "filename"), f] s) y fun _ s => Add s) ∧ (¬f.truth = false → Add s))
theorem suiteTest_iff {m u o t w s y} : SuiteTestAt m u o t w s y ↔ y = suiteTest m u o t w s := by
  unfold suiteTest; simp only [bind_run, ite_run, ask_run, then_then, then_ite, pure_run, then_ok]
  exact read_iff fun _ _ => isList_iff fun _ => if_iff Iff.rfl (read_iff fun _ _ => if_iff (fileOf_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => Iff.rfl) (on_iff fun _ _ => Iff.rfl))
/-- Without tests, and with -OO, the suite has one case that is skipped; the answer of sort is the list in its new order. -/
def DocTestSuiteAt (module globs extraglobs finder : V) (options : List (T × V)) (w : World) (s : S) (y : R V) : Prop := Step (Choice (finder = .none) (w.ask "DocTestFinder" [] s) (.ok finder, s)) y fun finder s =>
  On (w.ask "_normalize_module" [module] s) y fun module s => On (w.ask "find" [finder, module] s [(cs "globs", globs), (cs "extraglobs", extraglobs)]) y fun l s => IsList l s y fun l =>
    let Full (s : S) : Prop := On (w.ask "sort" [V.list l] s) y fun l s => IsList l s y fun l => On (w.ask "_DocTestSuite" [] s) y fun suite s => Step (Every (fun t s x => SuiteTestAt module suite options t w s x) · l s) y fun _ s => y = (.ok suite, s)
    (l = [] → On (w.ask "sys.flags.optimize" [] s) y fun n s => IsNumber n s y fun n => (2 ≤ n → On (w.ask "_DocTestSuite" [] s) y fun suite s => On (w.ask "SkipDocTestCase" [module] s) y fun c s => On (w.ask "addTest" [suite, c] s) y fun _ s => y = (.ok suite, s)) ∧
      (¬2 ≤ n → Full s)) ∧ (¬l = [] → Full s)
theorem docTestSuite_iff {a b c d o w s y} : DocTestSuiteAt a b c d o w s y ↔ y = docTestSuite a b c d o w s := by
  unfold docTestSuite; simp only [bind_run, ite_run, ask_run]
  have full : ∀ (m : V) (l : List V) (s : S), (On (w.ask "sort" [V.list l] s) y fun l s => IsList l s y fun l => On (w.ask "_DocTestSuite" [] s) y fun suite s => Step (Every (fun t s x => SuiteTestAt m suite o t w s x) · l s) y fun _ s => y = (.ok suite, s)) ↔
      y = Then (w.ask "sort" [V.list l] s) fun v s => Then (listM v w s) fun l s => Then (w.ask "_DocTestSuite" [] s) fun u s => Then (eachP (suiteTest m u o) l w s) fun _ s => (.ok u, s) := fun m l s =>
    on_iff fun _ _ => isList_iff fun _ => on_iff fun u _ => step_iff (fun _ => every_iff (w := w) (f := suiteTest m u o) (fun _ _ _ => suiteTest_iff) _ _) fun _ _ => Iff.rfl
  unfold DocTestSuiteAt; dsimp only
  refine step_iff (fun _ => choice_iff) fun _ _ => on_iff fun _ _ => on_iff fun _ _ => isList_iff fun _ => ?_
  simp only [then_then, then_ite, pure_run, then_ok, decide_eq_true_eq, Bool.false_eq_true, if_false]
  exact if_iff (on_iff fun _ _ => isNumber_iff fun _ => if_iff (on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => Iff.rfl) (full _ _ _)) (full _ _ _)

/-! ### DocFileCase, DocFileTest, DocFileSuite (:2608-2714) -/
def fc : M V := getA (cs "self._dt_test") "DocFileCase"
def FC {β : Type} (s : S) (y : R β) (K : V → Prop) : Prop := Get s "self._dt_test" "DocFileCase" y K
def fileId : M V := do return .str (joinC 95 (← nameParts (← readP (← fc) "name")))
def fileRepr : M V := do readP (← fc) "filename"
def fileFailure (err : V) : M V := do
  let a ← strM (← readP (← fc) "name")
  let b ← strM (← readP (← fc) "filename")
  let e ← strM err
  return .str (cs "Failed doctest test for " ++ (a ++ (cs "\n  File \"" ++ (b ++ (cs "\", line 0\n\n" ++ e)))))
def FileIdAt (w : World) (s : S) (y : R V) : Prop := FC s y fun test => ReadP test "name" w s y fun n s => NameParts n w s y fun l s => y = (.ok (.str (joinC 95 l)), s)
theorem fileId_iff {w s y} : FileIdAt w s y ↔ y = fileId w s := by unfold fileId fc; simp only [bind_run, then_then]; exact get_iff fun _ => readP_iff fun _ _ => nameParts_iff fun _ _ => Iff.rfl
def FileReprAt (w : World) (s : S) (y : R V) : Prop := FC s y fun test => ReadP test "filename" w s y fun n s => y = (.ok n, s)
theorem fileRepr_iff {w s y} : FileReprAt w s y ↔ y = fileRepr w s := by unfold fileRepr fc; simp only [bind_run]; exact get_iff fun _ => readP_run
def FileFailureAt (err : V) (w : World) (s : S) (y : R V) : Prop := FC s y fun test => ReadP test "name" w s y fun a s => Str a w s y fun a s => FC s y fun test => ReadP test "filename" w s y fun b s => Str b w s y fun b s => Str err w s y fun e s =>
  y = (.ok (.str (cs "Failed doctest test for " ++ (a ++ (cs "\n  File \"" ++ (b ++ (cs "\", line 0\n\n" ++ e)))))), s)
theorem fileFailure_iff {e w s y} : FileFailureAt e w s y ↔ y = fileFailure e w s := by
  unfold fileFailure fc; simp only [bind_run, then_then]
  exact get_iff fun _ => readP_iff fun _ _ => str_iff fun _ _ => get_iff fun _ => readP_iff fun _ _ => str_iff fun _ _ => str_iff fun _ _ => Iff.rfl
structure DocFileArgs (α : Type) where (moduleRelative package globs parser encoding : α)
def DocFileFilled (g : DocFileArgs (Option V)) (v : DocFileArgs V) : Prop := Arg g.moduleRelative (.bool true) v.moduleRelative ∧ Arg g.package .none v.package ∧ Arg g.globs .none v.globs ∧ Arg g.parser (.meth (cs "parser")) v.parser ∧ Arg g.encoding .none v.encoding
def docFileFill (g : DocFileArgs (Option V)) : DocFileArgs V := ⟨dflt g.moduleRelative (.bool true), dflt g.package .none, dflt g.globs .none, dflt g.parser (.meth (cs "parser")), dflt g.encoding .none⟩
theorem docFileFilled_iff {g v} : DocFileFilled g v ↔ v = docFileFill g := by
  unfold DocFileFilled docFileFill; simp only [arg_iff]; rcases v with ⟨_, _, _, _, _⟩; simp
/-- `if '__file__' not in globs: globs['__file__'] = path` -/
def withFile (globs path : V) : M V := match namesOf globs with
  | some l => return dictV (if cs "__file__" ∈ l.map (·.1) then l else l ++ [(cs "__file__", path)])
  | none => do
    if (← call "in" [st "__file__", globs]).truth = true then return globs
    let _ ← call "setitem" [globs, st "__file__", path]
    return globs
def docFileTest (path : V) (a : DocFileArgs V) (options : List (T × V)) : M V := do
  let globs ← (if a.globs = .none then return .dict .nil else call "copy" [a.globs])
  if a.package.truth = true ∧ ¬a.moduleRelative.truth = true then raise packageX else
  let (doc, path) ← unpack2 (← call "_load_testfile" [path, a.package, a.moduleRelative, orUtf8 a.encoding])
  let globs ← withFile globs path
  let name ← call "os.path.basename" [path]
  let test ← call "get_doctest" [a.parser, doc, globs, name, path, .int 0]
  call "DocFileCase" [test] options
def docFileTestA (path : V) (g : DocFileArgs (Option V)) (options : List (T × V)) : M V := docFileTest path (docFileFill g) options
def docFileSuite (paths : List V) (kw : Names) : M V := do
  let suite ← call "_DocTestSuite"
  let kw ← (if ((kw.lookup (cs "module_relative")).getD (.bool true)).truth = true then do return setOption kw (cs "package") (← call "_normalize_module" [(kw.lookup (cs "package")).getD .none]) else return kw : M Names)
  let _ ← eachP (fun p => do let t ← call "DocFileTest" [p] kw; call "addTest" [suite, t]) paths
  return suite
/-- A dict gets the entry `__file__` at its end when it has none; another object is asked. -/
def WithFile (globs path : V) (w : World) (s : S) (y : R V) : Prop :=
  (∀ l, namesOf globs = some l → (cs "__file__" ∈ l.map (·.1) → y = (.ok (dictV l), s)) ∧ (¬cs "__file__" ∈ l.map (·.1) → y = (.ok (dictV (l ++ [(cs "__file__", path)])), s))) ∧
  (namesOf globs = none → On (w.ask "in" [.str (cs "__file__"), globs] s) y fun b s => (b.truth = true → y = (.ok globs, s)) ∧ (¬b.truth = true → On (w.ask "setitem" [globs, .str (cs "__file__"), path] s) y fun _ s => y = (.ok globs, s)))
theorem withFile_iff {g p w s y} : WithFile g p w s y ↔ y = withFile g p w s := by
  unfold WithFile withFile
  cases h : namesOf g with
  | some l =>
    simp only [Option.some.injEq, forall_eq', reduceCtorEq, false_implies, and_true, pure_run]
    have e : (.ok (dictV (if cs "__file__" ∈ l.map (·.1) then l else l ++ [(cs "__file__", p)])), s) = (if cs "__file__" ∈ l.map (·.1) then (.ok (dictV l), s) else (.ok (dictV (l ++ [(cs "__file__", p)])), s) : R V) := by split <;> rfl
    rw [e]; exact if_iff Iff.rfl Iff.rfl
  | none =>
    simp only [reduceCtorEq, false_implies, implies_true, true_and, true_implies, bind_run, ite_run, ask_run]
    exact on_iff fun _ _ => if_iff Iff.rfl (on_iff fun _ _ => Iff.rfl)
def DocFileTestAt (path : V) (a : DocFileArgs V) (options : List (T × V)) (w : World) (s : S) (y : R V) : Prop := Step (Choice (a.globs = .none) (.ok (.dict .nil), s) (w.ask "copy" [a.globs] s)) y fun globs s =>
  (a.package.truth = true ∧ ¬a.moduleRelative.truth = true → y = (.error (builtinX "ValueError" [] (cs "Package may only be specified for module-relative paths.")), s)) ∧
  (¬(a.package.truth = true ∧ ¬a.moduleRelative.truth = true) → ∀ e, OrUtf8 a.encoding e → On (w.ask "_load_testfile" [path, a.package, a.moduleRelative, e] s) y fun p s => Unpack2 p s y fun doc path =>
    Step (WithFile globs path w s) y fun globs s => On (w.ask "os.path.basename" [path] s) y fun name s => On (w.ask "get_doctest" [a.parser, doc, globs, name, path, .int 0] s) y fun test s => y = w.ask "DocFileCase" [test] s options)
theorem docFileTest_iff {p a o w s y} : DocFileTestAt p a o w s y ↔ y = docFileTest p a o w s := by
  unfold DocFileTestAt docFileTest; simp only [the_iff fun _ => orUtf8_iff, bind_run, ite_run, ask_run]
  exact step_iff (fun _ => choice_iff) fun _ _ => if_iff Iff.rfl (on_iff fun _ _ => unpack2_iff fun _ _ => step_iff (fun _ => withFile_iff) fun _ _ => on_iff fun _ _ => on_iff fun _ _ => Iff.rfl)
/-- new is kw with v under the name n: at the place that n has, or at the end. -/
def Under (kw : Names) (n : T) (v : V) (new : Names) : Prop := (∀ a x b, kw = a ++ (n, x) :: b → new = a ++ (n, v) :: b) ∧ (¬n ∈ kw.map (·.1) → new = kw ++ [(n, v)])
theorem under_iff {kw n v new} (d : (kw.map (·.1)).Nodup) : Under kw n v new ↔ new = setOption kw n v := by
  unfold Under setOption
  by_cases h : n ∈ kw.map (·.1)
  · rw [if_pos h]
    have key : ∀ a x b, kw = a ++ (n, x) :: b → (kw.map fun x => if x.1 = n then (n, v) else x) = a ++ (n, v) :: b := fun a x b e => by
      subst e
      rw [List.map_append, List.map_cons, List.nodup_append] at d
      obtain ⟨_, d2, d3⟩ := d
      have ha : (a.map fun x => if x.1 = n then (n, v) else x) = a := List.map_congr_left (g := id) (fun z hz => if_neg fun q => d3 z.1 (List.mem_map_of_mem hz) n List.mem_cons_self q) |>.trans (List.map_id a)
      have hb : (b.map fun x => if x.1 = n then (n, v) else x) = b := List.map_congr_left (g := id) (fun z hz => if_neg fun (q : z.1 = n) => (List.nodup_cons.1 d2).1 (by rw [← q]; exact List.mem_map.2 ⟨z, hz, rfl⟩)) |>.trans (List.map_id b)
      rw [List.map_append, List.map_cons, ha, hb]; simp
    constructor
    · intro ⟨h1, _⟩
      obtain ⟨⟨_, x⟩, hx, rfl⟩ := List.mem_map.1 h
      obtain ⟨a, b, e⟩ := List.append_of_mem hx
      rw [h1 a x b e, key a x b e]
    · rintro rfl; exact ⟨key, fun q => absurd h q⟩
  · rw [if_neg h]; exact ⟨fun l => l.2 h, fun l => ⟨fun a x b e => absurd (by rw [e]; simp) h, fun _ => l⟩⟩
/-- package becomes a module, unless module_relative is false; each path gives a test. -/
def DocFileSuiteAt (paths : List V) (kw : Names) (w : World) (s : S) (y : R V) : Prop := On (w.ask "_DocTestSuite" [] s) y fun suite s =>
  let Tests (kw : Names) (s : S) : Prop := Step (Every (fun p s x => On (w.ask "DocFileTest" [p] s kw) x fun t s => x = w.ask "addTest" [suite, t] s) · paths s) y fun _ s => y = (.ok suite, s)
  ∀ rel, Arg (kw.lookup (cs "module_relative")) (.bool true) rel → ∀ pack, Arg (kw.lookup (cs "package")) .none pack →
    (rel.truth = true → On (w.ask "_normalize_module" [pack] s) y fun m s => ∀ new, Under kw (cs "package") m new → Tests new s) ∧ (¬rel.truth = true → Tests kw s)
theorem docFileSuite_iff {ps} {kw : Names} {w s y} (d : (kw.map (·.1)).Nodup) : DocFileSuiteAt ps kw w s y ↔ y = docFileSuite ps kw w s := by
  have g : ∀ (x : Option V) (d v : V), Arg x d v ↔ v = x.getD d := fun x d v => by rw [arg_iff]; cases x <;> rfl
  unfold docFileSuite DocFileSuiteAt; simp only [bind_run, ite_run, ask_run, then_then, then_ite, pure_run, then_ok, the_iff fun v => g _ _ v, the_iff fun new => under_iff (new := new) (n := cs "package") d]
  have tests : ∀ (u : V) (kw : Names) (s : S), (Step (Every (fun p s x => On (w.ask "DocFileTest" [p] s kw) x fun t s => x = w.ask "addTest" [u, t] s) · ps s) y fun _ s => y = (.ok u, s)) ↔
      y = Then (eachP (fun p => do let t ← call "DocFileTest" [p] kw; call "addTest" [u, t]) ps w s) fun _ s => (.ok u, s) := fun u kw s =>
    step_iff (fun _ => every_iff (w := w) (f := fun p => do let t ← call "DocFileTest" [p] kw; call "addTest" [u, t]) (fun _ _ _ => on_iff fun _ _ => Iff.rfl) _ _) fun _ _ => Iff.rfl
  exact on_iff fun _ _ => if_iff (on_iff fun _ _ => tests _ _ _) (tests _ _ _)
end PyLean.TextLibs.Pdb.Out.Dt

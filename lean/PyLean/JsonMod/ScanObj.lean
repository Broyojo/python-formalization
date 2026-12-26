import PyLean.JsonMod.AnyProg

/-!
`py_make_scanner` (Lib/json/scanner.py:15-72, CPython 3.15.2) over arbitrary objects: the context, the string, the index, the
three parsers, the hooks and the memo are any objects, and every operation on one can raise, change anything and answer
differently the next time (AnyProg.lean).

`_scan_once` is passed on to `parse_object` and `parse_array` as an object, `me`. What they do with it is what a call does in
the world, so a parser that scans again, and a hook that keeps state or calls the scanner, are inside the model.

Limits: the binding of the two arguments of `scan_once`, the recursion limit (DecRec.lean) and `__context__`.
-/

namespace PyLean.JsonMod.Any

open PyLean PyLean.JsonMod
open PyLean.JsonMod.DecObj (JM Exn Out Then raise bind_run pure_run raise_run ite_run)

/-- What `NUMBER_RE.match(string, idx)` finds: the three groups, always `str`, and the end. -/
structure NumMatch where
  integer : PStr
  frac : Option PStr
  exp : Option PStr
  stop : Int
  deriving DecidableEq, Repr

structure ScanWorld (σ O : Type) extends OWorld σ O where
  /-- `NUMBER_RE.match(string, idx)`: anything but a `str` is a `TypeError`. -/
  number : O → O → JM σ O (Option NumMatch)

/-- The variables of `py_make_scanner` that its functions use. -/
structure Ctx (O : Type) where
  parseObject : O
  parseArray : O
  parseString : O
  strict : O
  parseFloat : O
  parseInt : O
  parseConstant : O
  objectHook : O
  objectPairsHook : O
  arrayHook : O
  memo : O
  deriving DecidableEq

section
variable {σ O α β : Type}

/-- `py_make_scanner(context)` up to its functions, Lib/json/scanner.py:16-27. -/
def makeScannerP (W : ScanWorld σ O) (context : O) : JM σ O (Ctx O) := do
  let parseObject ← W.getattr context "parse_object"
  let parseArray ← W.getattr context "parse_array"
  let parseString ← W.getattr context "parse_string"
  let strict ← W.getattr context "strict"
  let parseFloat ← W.getattr context "parse_float"
  let parseInt ← W.getattr context "parse_int"
  let parseConstant ← W.getattr context "parse_constant"
  let objectHook ← W.getattr context "object_hook"
  let objectPairsHook ← W.getattr context "object_pairs_hook"
  let arrayHook ← W.getattr context "array_hook"
  let memo ← W.getattr context "memo"
  return { parseObject, parseArray, parseString, strict, parseFloat, parseInt, parseConstant, objectHook, objectPairsHook,
           arrayHook, memo }

def isIndexError (W : OWorld σ O) (e : Exn O) : Bool := W.excIs "IndexError" e

/-- `idx + n`. -/
def plus (W : OWorld σ O) (idx : O) (n : Int) : JM σ O O := W.op .add [idx, W.int n]

/-- `nextchar == c and string[idx:idx + len(w)] == w`, with `c` the first character of the `len(w)` ones of `w`. -/
def isWord (W : OWorld σ O) (string idx nextchar : O) (w : String) : JM σ O Bool := do
  if ← eqB W nextchar (W.str ((cs w).take 1)) then
    let e ← plus W idx (cs w).length
    let t ← W.op .slice [string, idx, e]
    eqB W t (W.str (cs w))
  else return false

/-- A literal: `return value, idx + len(w)`. -/
def wordEnd (W : OWorld σ O) (idx v : O) (w : String) : JM σ O O := do
  let e ← plus W idx (cs w).length
  return W.tuple [v, e]

/-- `_scan_once(string, idx)`, Lib/json/scanner.py:29-64. -/
def scanOnceP (W : ScanWorld σ O) (c : Ctx O) (me string idx : O) : JM σ O O := do
  let nextchar ← tryX (W.op .item [string, idx]) (isIndexError W.toOWorld) fun _ => raise (.stop idx)
  if ← eqB W.toOWorld nextchar (W.str [34]) then
    let e ← plus W.toOWorld idx 1
    W.call c.parseString [string, e, c.strict]
  else if ← eqB W.toOWorld nextchar (W.str [123]) then
    let e ← plus W.toOWorld idx 1
    W.call c.parseObject [W.tuple [string, e], c.strict, me, c.objectHook, c.objectPairsHook, c.memo]
  else if ← eqB W.toOWorld nextchar (W.str [91]) then
    let e ← plus W.toOWorld idx 1
    W.call c.parseArray [W.tuple [string, e], me, c.arrayHook]
  else if ← isWord W.toOWorld string idx nextchar "null" then wordEnd W.toOWorld idx W.none "null"
  else if ← isWord W.toOWorld string idx nextchar "true" then wordEnd W.toOWorld idx (W.bool true) "true"
  else if ← isWord W.toOWorld string idx nextchar "false" then wordEnd W.toOWorld idx (W.bool false) "false"
  else
    match ← W.number string idx with
    | some m =>
      -- `if frac or exp`: a group is `None` or not empty
      let res ← if (m.frac.getD []) ≠ [] ∨ (m.exp.getD []) ≠ [] then
          W.call c.parseFloat [W.str (m.integer ++ m.frac.getD [] ++ m.exp.getD [])]
        else W.call c.parseInt [W.str m.integer]
      return W.tuple [res, W.int m.stop]
    | none =>
      if ← isWord W.toOWorld string idx nextchar "NaN" then
        let v ← W.call c.parseConstant [W.str (cs "NaN")]
        wordEnd W.toOWorld idx v "NaN"
      else if ← isWord W.toOWorld string idx nextchar "Infinity" then
        let v ← W.call c.parseConstant [W.str (cs "Infinity")]
        wordEnd W.toOWorld idx v "Infinity"
      else if ← isWord W.toOWorld string idx nextchar "-Infinity" then
        let v ← W.call c.parseConstant [W.str (cs "-Infinity")]
        wordEnd W.toOWorld idx v "-Infinity"
      else raise (.stop idx)

/-- `scan_once(string, idx)`, Lib/json/scanner.py:66-70. -/
def scanOuterP (W : ScanWorld σ O) (c : Ctx O) (me string idx : O) : JM σ O O :=
  finallyX (scanOnceP W c me string idx) (do let _ ← W.op (.meth "clear") [c.memo])

/-- `py_make_scanner(context)(string, idx)`. -/
def scannerP (W : ScanWorld σ O) (me context string idx : O) : JM σ O O := do
  let c ← makeScannerP W context
  scanOuterP W c me string idx

/-! ### What they do -/

/-- The eleven attributes of the context, in this order, each read once. -/
def CtxThen (W : ScanWorld σ O) (context : O) (s : σ) (R : Out σ O β) (k : Ctx O → σ → Prop) : Prop :=
  Then (W.getattr context "parse_object" s) R fun a1 s => Then (W.getattr context "parse_array" s) R fun a2 s =>
  Then (W.getattr context "parse_string" s) R fun a3 s => Then (W.getattr context "strict" s) R fun a4 s =>
  Then (W.getattr context "parse_float" s) R fun a5 s => Then (W.getattr context "parse_int" s) R fun a6 s =>
  Then (W.getattr context "parse_constant" s) R fun a7 s => Then (W.getattr context "object_hook" s) R fun a8 s =>
  Then (W.getattr context "object_pairs_hook" s) R fun a9 s => Then (W.getattr context "array_hook" s) R fun a10 s =>
  Then (W.getattr context "memo" s) R fun a11 s => k ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ s

/-- `idx + n`. -/
def PlusThen (W : OWorld σ O) (idx : O) (n : Int) (s : σ) (R : Out σ O β) (k : O → σ → Prop) : Prop :=
  Then (W.op .add [idx, W.int n] s) R k

/-- Whether the word `w` is at `idx`: `nextchar` is compared with its first character, and only then the slice with all of
it. -/
def WordThen (W : OWorld σ O) (string idx nextchar : O) (w : String) (s : σ) (R : Out σ O β) (k : Bool → σ → Prop) : Prop :=
  EqThen W nextchar (W.str ((cs w).take 1)) s R fun b s =>
    if b then PlusThen W idx (cs w).length s R fun e s => Then (W.op .slice [string, idx, e] s) R fun t s =>
      EqThen W t (W.str (cs w)) s R k
    else k false s

/-- The outcome is that of the call `f(args)`. -/
def CallIs (W : OWorld σ O) (f : O) (args : List O) (s : σ) (R : Out σ O O) : Prop := R = W.call f args s

/-- The outcome is the pair of `v` and `idx + n`. -/
def PairIs (W : OWorld σ O) (v idx : O) (n : Int) (s : σ) (R : Out σ O O) : Prop :=
  PlusThen W idx n s R fun e s => R = (.ok (W.tuple [v, e]), s)

/-- `_scan_once(string, idx)` as steps to the outcome `R`. `string[idx]` with an `IndexError` is `StopIteration(idx)`. By the
character there: `"` hands over to `parse_string(string, idx + 1, strict)`, `{` to `parse_object` and `[` to `parse_array`,
whose results and exceptions are the outcome as they are; `null`, `true` and `false` give their value and the index after
them; a number goes to `parse_float` when it has a fraction or an exponent and to `parse_int` otherwise, as its text, and its
end is that of the match; `NaN`, `Infinity` and `-Infinity` go to `parse_constant`; anything else is `StopIteration(idx)`. -/
def ScanSteps (W : ScanWorld σ O) (c : Ctx O) (me string idx : O) (s : σ) (R : Out σ O O) : Prop :=
  let w := W.toOWorld
  Tries (W.op .item [string, idx] s) (W.excIs "IndexError") R (h := fun _ s => R = (.error (.stop idx), s)) fun ch s =>
  EqThen w ch (W.str (cs "\"")) s R fun b s =>
    if b then PlusThen w idx 1 s R fun e s => CallIs w c.parseString [string, e, c.strict] s R else
  EqThen w ch (W.str (cs "{")) s R fun b s =>
    if b then PlusThen w idx 1 s R fun e s =>
      CallIs w c.parseObject [W.tuple [string, e], c.strict, me, c.objectHook, c.objectPairsHook, c.memo] s R else
  EqThen w ch (W.str (cs "[")) s R fun b s =>
    if b then PlusThen w idx 1 s R fun e s => CallIs w c.parseArray [W.tuple [string, e], me, c.arrayHook] s R else
  WordThen w string idx ch "null" s R fun b s => if b then PairIs w W.none idx 4 s R else
  WordThen w string idx ch "true" s R fun b s => if b then PairIs w (W.bool true) idx 4 s R else
  WordThen w string idx ch "false" s R fun b s => if b then PairIs w (W.bool false) idx 5 s R else
  Then (W.number string idx s) R fun m s =>
    match m with
    | some ⟨i, f, x, stop⟩ =>
      let isFloat := (∃ t, f = some t ∧ t ≠ []) ∨ ∃ t, x = some t ∧ t ≠ []
      (isFloat → Then (W.call c.parseFloat [W.str (i ++ f.getD [] ++ x.getD [])] s) R fun v s =>
        R = (.ok (W.tuple [v, W.int stop]), s)) ∧
      (¬isFloat → Then (W.call c.parseInt [W.str i] s) R fun v s => R = (.ok (W.tuple [v, W.int stop]), s))
    | none =>
      WordThen w string idx ch "NaN" s R fun b s =>
        if b then Then (W.call c.parseConstant [W.str (cs "NaN")] s) R fun v s => PairIs w v idx 3 s R else
      WordThen w string idx ch "Infinity" s R fun b s =>
        if b then Then (W.call c.parseConstant [W.str (cs "Infinity")] s) R fun v s => PairIs w v idx 8 s R else
      WordThen w string idx ch "-Infinity" s R fun b s =>
        if b then Then (W.call c.parseConstant [W.str (cs "-Infinity")] s) R fun v s => PairIs w v idx 9 s R else
      R = (.error (.stop idx), s)

/-- `scan` is the `scan_once` of a scanner with the variables `c`: whatever `_scan_once` gives, `memo.clear()` runs once after
it, and an exception of that call takes the place of the outcome. -/
def OnceIs (W : ScanWorld σ O) (c : Ctx O) (me : O) (scan : O → O → JM σ O O) : Prop :=
  ∀ string idx s, ∃ r : Out σ O O, ScanSteps W c me string idx s r ∧
    Then (W.op (.meth "clear") [c.memo] r.2) (scan string idx s) fun _ s' => scan string idx s = (r.1, s')

/-- `f` is `py_make_scanner`: it reads the attributes, and gives a function that uses what was read, whatever happens to the
context later. -/
def MakeScannerIs (f : {σ O : Type} → ScanWorld σ O → O → O → JM σ O (O → O → JM σ O O)) : Prop :=
  ∀ (σ O : Type) (W : ScanWorld σ O) (me context : O) (s : σ),
    CtxThen W context s (f W me context s) fun c s' => ∃ scan, OnceIs W c me scan ∧ f W me context s = (.ok scan, s')

/-- `py_make_scanner`, with the function it returns. -/
def pyMakeScanner (W : ScanWorld σ O) (me context : O) : JM σ O (O → O → JM σ O O) := do
  let c ← makeScannerP W context
  return scanOuterP W c me

theorem ctx_iff (W : ScanWorld σ O) (x : O) (s : σ) (R : Out σ O β) (k : Ctx O → σ → Prop) :
    Then (makeScannerP W x s) R k ↔ CtxThen W x s R k := by
  simp only [makeScannerP, CtxThen, then_bind, then_pure]

theorem word_iff (W : OWorld σ O) (string idx ch : O) (w : String) (s : σ) (R : Out σ O β) (k : Bool → σ → Prop) :
    Then (isWord W string idx ch w s) R k ↔ WordThen W string idx ch w s R k := by
  simp only [isWord, WordThen, PlusThen, plus, then_bind, then_ite, then_pure, eq_iff]

theorem pair_iff (W : OWorld σ O) (v idx : O) (w : String) (s : σ) (R : Out σ O O) :
    Then (wordEnd W idx v w s) R (fun a s => R = (.ok a, s)) ↔ PairIs W v idx (cs w).length s R := by
  simp only [wordEnd, PairIs, PlusThen, plus, then_bind, then_pure]

theorem group_ne (o : Option PStr) : (o.getD [] ≠ []) ↔ ∃ t, o = some t ∧ t ≠ [] := by
  cases o <;> simp

theorem word_congr {W : OWorld σ O} {string idx ch : O} {w : String} {s : σ} {R : Out σ O β} {k k' : Bool → σ → Prop}
    (h : ∀ b s, k b s ↔ k' b s) : WordThen W string idx ch w s R k ↔ WordThen W string idx ch w s R k' := by
  have : k = k' := by funext b s; exact propext (h b s)
  rw [this]

theorem call_iff (W : OWorld σ O) (idx f : O) (n : Int) (args : O → List O) (s : σ) (R : Out σ O O) :
    Then ((do let e ← plus W idx n; W.call f (args e) : JM σ O O) s) R (fun a s => R = (.ok a, s)) ↔
      PlusThen W idx n s R fun e s => CallIs W f (args e) s R := by
  rw [then_bind]; exact then_congr fun e s => then_last _ _

theorem constant_iff (W : ScanWorld σ O) (f idx : O) (w : String) (s : σ) (R : Out σ O O) :
    Then ((do let v ← W.call f [W.str (cs w)]; wordEnd W.toOWorld idx v w : JM σ O O) s) R (fun a s => R = (.ok a, s)) ↔
      Then (W.call f [W.str (cs w)] s) R fun v s => PairIs W.toOWorld v idx (cs w).length s R := by
  rw [then_bind]; exact then_congr fun v s => pair_iff _ _ _ _ _ _

theorem scan_iff (W : ScanWorld σ O) (c : Ctx O) (me string idx : O) (s : σ) (R : Out σ O O) :
    ScanSteps W c me string idx s R ↔ R = scanOnceP W c me string idx s := by
  rw [← then_last (scanOnceP W c me string idx s) R]
  unfold ScanSteps scanOnceP
  dsimp only
  rw [then_bind, then_try]
  refine tries_congr (fun ch s => ?_) fun _ s => (then_raise _ _ _ _).symm
  rw [then_bind, eq_iff]
  refine eq_congr fun b s => ?_
  rw [then_ite, call_iff W.toOWorld idx c.parseString 1 fun e => [string, e, c.strict]]
  refine ite_iff Iff.rfl ?_
  rw [then_bind, eq_iff]
  refine eq_congr fun b s => ?_
  rw [then_ite, call_iff W.toOWorld idx c.parseObject 1 fun e =>
    [W.tuple [string, e], c.strict, me, c.objectHook, c.objectPairsHook, c.memo]]
  refine ite_iff Iff.rfl ?_
  rw [then_bind, eq_iff]
  refine eq_congr fun b s => ?_
  rw [then_ite, call_iff W.toOWorld idx c.parseArray 1 fun e => [W.tuple [string, e], me, c.arrayHook]]
  refine ite_iff Iff.rfl ?_
  rw [then_bind, word_iff]
  refine word_congr fun b s => ?_
  rw [then_ite, pair_iff]
  refine ite_iff Iff.rfl ?_
  rw [then_bind, word_iff]
  refine word_congr fun b s => ?_
  rw [then_ite, pair_iff]
  refine ite_iff Iff.rfl ?_
  rw [then_bind, word_iff]
  refine word_congr fun b s => ?_
  rw [then_ite, pair_iff]
  refine ite_iff Iff.rfl ?_
  rw [then_bind]
  refine then_congr fun m s => ?_
  cases m with
  | none =>
    dsimp only
    rw [then_bind, word_iff]
    refine word_congr fun b s => ?_
    rw [then_ite, constant_iff]
    refine ite_iff Iff.rfl ?_
    rw [then_bind, word_iff]
    refine word_congr fun b s => ?_
    rw [then_ite, constant_iff]
    refine ite_iff Iff.rfl ?_
    rw [then_bind, word_iff]
    refine word_congr fun b s => ?_
    rw [then_ite, constant_iff]
    exact ite_iff Iff.rfl (then_raise _ _ _ _).symm
  | some m =>
    obtain ⟨i, f, x, stop⟩ := m
    dsimp only
    simp only [then_ite, then_bind, then_pure, group_ne]
    split
    · rename_i h; simp only [h, true_implies, not_true, false_implies, and_true]
    · rename_i h; simp only [h, false_implies, not_false_iff, true_implies, true_and]

theorem once_iff (W : ScanWorld σ O) (c : Ctx O) (me : O) (scan : O → O → JM σ O O) :
    OnceIs W c me scan ↔ scan = scanOuterP W c me := by
  have key : ∀ string idx s (R : Out σ O O), (∃ r : Out σ O O, ScanSteps W c me string idx s r ∧
      Then (W.op (.meth "clear") [c.memo] r.2) R fun _ s' => R = (r.1, s')) ↔ R = scanOuterP W c me string idx s := by
    intro string idx s R
    rw [← then_last (scanOuterP W c me string idx s) R]
    simp only [scan_iff, exists_eq_left, scanOuterP, then_finally, then_bind, then_pure]
    refine then_congr fun _ s' => ?_
    rcases (scanOnceP W c me string idx s).1 with e | a
    · simp only [then_error]
    · simp only [then_ok]
  constructor
  · intro h; funext string idx s; exact (key string idx s _).1 (h string idx s)
  · rintro rfl string idx s; exact (key string idx s _).2 rfl

theorem makeScanner_iff (W : ScanWorld σ O) (me context : O) (s : σ) (R : Out σ O (O → O → JM σ O O)) :
    (CtxThen W context s R fun c s' => ∃ scan, OnceIs W c me scan ∧ R = (.ok scan, s')) ↔ R = pyMakeScanner W me context s := by
  rw [← then_last (pyMakeScanner W me context s) R]
  simp only [pyMakeScanner, then_bind, then_pure, ctx_iff, once_iff, exists_eq_left]

theorem makeScanner_is : MakeScannerIs pyMakeScanner := fun _ _ W me context s => (makeScanner_iff W me context s _).2 rfl

theorem makeScanner_unique {f : {σ O : Type} → ScanWorld σ O → O → O → JM σ O (O → O → JM σ O O)} (h : MakeScannerIs f)
    (W : ScanWorld σ O) (me context : O) (s : σ) : f W me context s = pyMakeScanner W me context s :=
  (makeScanner_iff W me context s _).1 (h σ O W me context s)

end
end PyLean.JsonMod.Any

import PyLean.TextLibs.ReAnyTape

/-!
Wrong functions for `PatternError.__init__`, `Scanner.__init__` and `Scanner.scan`, each refuted by the statement of the body
it is a wrong version of, in a tape world.
-/

namespace PyLean.TextLibs.ReAny

open PyLean PyLean.JsonMod PyLean.JsonMod.Any
open PyLean.JsonMod.DecObj (JM Exn Out Then raise lift bind_run pure_run raise_run ite_run)

section
variable {σ O P : Type}

/-! ### `PatternError.__init__` -/

/-- Never a line and a column in the text. -/
def peW1 (W : PeWorld σ O) (self msg pattern pos : O) : JM σ O Unit :=
  peInitP { W with truth := fun _ => pure false } self msg pattern pos
/-- The newlines before the position decide about the line and the column. -/
def peW2 (W : PeWorld σ O) (self msg pattern pos : O) : JM σ O Unit :=
  peInitP { W with op := fun o l => if o = .contains then W.op (.meth "count") (l ++ [W.int 0, pos]) else W.op o l }
    self msg pattern pos
/-- The column does not start again after a newline. -/
def peW3 (W : PeWorld σ O) (self msg pattern pos : O) : JM σ O Unit :=
  peInitP { W with op := fun o l => if o = .sub then W.op .add [pos, W.int 1] else W.op o l } self msg pattern pos
/-- A position without a pattern is in the text. -/
def peW4 (W : PeWorld σ O) (self msg pattern pos : O) : JM σ O Unit :=
  if W.isNone pattern ∧ W.isNone pos = false then do
    let m ← W.text msg
    let p ← W.decimal 2 pos
    peInitP W self (W.str (m ++ cs " at position " ++ p)) pattern pos
  else peInitP W self msg pattern pos
/-- `None` attributes stay unset. -/
def peW5 (W : PeWorld σ O) (self msg pattern pos : O) : JM σ O Unit := do
  W.setattr self "msg" msg
  W.setattr self "pattern" pattern
  W.setattr self "pos" pos
  if W.isNone pattern ∨ W.isNone pos then W.superInit self msg else peInitP W self msg pattern pos

abbrev PT : PeWorld St V := peTape 4300

theorem peW1_refuted : ¬PeInitIs peW1 := fun h =>
  absurd (peInit_unique h PT (N 0) (S "m") (S "a\nb") (I 0) (on (.replicate 5 (.ret .none) ++ [.ret (I 1), .ret (I 1)])))
    (by decide +kernel)
theorem peW2_refuted : ¬PeInitIs peW2 := fun h =>
  absurd (peInit_unique h PT (N 0) (S "m") (S "a\nb") (I 0) (on (.replicate 5 (.ret .none) ++ [.ret (I 1), .ret (I 1)])))
    (by decide +kernel)
theorem peW3_refuted : ¬PeInitIs peW3 := fun h =>
  absurd (peInit_unique h PT (N 0) (S "m") (S "a\nb") (I 2) (on [])) (by decide +kernel)
theorem peW4_refuted : ¬PeInitIs peW4 := fun h =>
  absurd (peInit_unique h PT (N 0) (S "m") .none (I 2) (on [])) (by decide +kernel)
theorem peW5_refuted : ¬PeInitIs peW5 := fun h =>
  absurd (peInit_unique h PT (N 0) (S "m") .none .none (on [])) (by decide +kernel)

/-! ### `Scanner.__init__` -/

/-- The flags are not used. -/
def initW1 (W : ReWorld σ O P) (n : Nat) (self lexicon _ : O) : JM σ O Unit := scannerInitP W n self lexicon (W.int 0)
/-- Groups are allowed. -/
def initW2 (W : ReWorld σ O P) (n : Nat) (self lexicon flags : O) : JM σ O Unit :=
  scannerInitP { W with groups := fun _ => 1 } n self lexicon flags
/-- The phrases in the other order. -/
def initW3 (W : ReWorld σ O P) (n : Nat) (self lexicon flags : O) : JM σ O Unit :=
  scannerInitP { W with compile := fun c => W.compile { c with alts := c.alts.reverse } } n self lexicon flags
/-- All phrases in group 1. -/
def initW4 (W : ReWorld σ O P) (n : Nat) (self lexicon flags : O) : JM σ O Unit :=
  scannerInitP { W with compile := fun c => W.compile { c with alts := c.alts.map fun a => (1, a.2) } } n self lexicon flags
/-- The lexicon is not stored. -/
def initW5 (W : ReWorld σ O P) (n : Nat) (self lexicon flags : O) : JM σ O Unit :=
  scannerInitP { W with setattr := fun o k v => if k = "lexicon" then pure () else W.setattr o k v } n self lexicon flags
/-- A `RegexFlag` is passed on as it is. -/
def initW6 (W : ReWorld σ O P) (n : Nat) (self lexicon flags : O) : JM σ O Unit :=
  scannerInitP { W with isinst := fun _ _ => pure false } n self lexicon flags

/-- Two phrases, whose parses have `g` groups and the widths 1 and 2. -/
def two (g : Int) : V := .list (.chain [.tup (.chain [S "a", .none]), .tup (.chain [S "bc", N 1])])
def parses (g : Int) : St := on [.ret .none, .ret (.tup (.chain [I g, I 1, I 1])), .ret (.tup (.chain [I g, I 2, I 2])), .ret (N 9)]
abbrev RT : ReWorld St V V := reTape 4300

theorem initW1_refuted : ¬InitIs initW1 := fun h =>
  absurd (init_unique h RT 9 (N 0) (two 1) (I 2) (parses 1)) (by decide +kernel)
theorem initW2_refuted : ¬InitIs initW2 := fun h =>
  absurd (init_unique h RT 9 (N 0) (two 2) (I 2) (parses 2)) (by decide +kernel)
theorem initW3_refuted : ¬InitIs initW3 := fun h =>
  absurd (init_unique h RT 9 (N 0) (two 1) (I 2) (parses 1)) (by decide +kernel)
theorem initW4_refuted : ¬InitIs initW4 := fun h =>
  absurd (init_unique h RT 9 (N 0) (two 1) (I 2) (parses 1)) (by decide +kernel)
theorem initW5_refuted : ¬InitIs initW5 := fun h =>
  absurd (init_unique h RT 9 (N 0) (two 1) (I 2) (parses 1)) (by decide +kernel)
theorem initW6_refuted : ¬InitIs initW6 := fun h =>
  absurd (init_unique h RT 9 (N 0) (two 1) (.flag 2) (parses 1)) (by decide +kernel)

/-! ### `Scanner.scan` -/

/-- Nothing is found. -/
def scanW1 (W : OWorld σ O) (_ : Nat) (_ string : O) : JM σ O O := pure (W.tuple [W.list [], string])
/-- An empty match does not end the scan. -/
def scanW2 (W : OWorld σ O) (n : Nat) (self string : O) : JM σ O O :=
  scanP { W with op := fun o l => if o = .eq then pure (W.bool false) else W.op o l, truth := W.truth } n self string
/-- A result `None` is kept. -/
def scanW3 (W : OWorld σ O) (n : Nat) (self string : O) : JM σ O O := scanP { W with isNone := fun _ => false } n self string
/-- The action gets the scanner and the match instead of the text. -/
def scanW4 (W : OWorld σ O) (n : Nat) (self string : O) : JM σ O O :=
  scanP { W with op := fun o l => if o = .meth "group" then pure (l.headD W.none) else W.op o l } n self string
/-- `self.match` is not stored. -/
def scanW5 (W : OWorld σ O) (n : Nat) (self string : O) : JM σ O O :=
  scanP { W with setattr := fun _ _ _ => pure () } n self string
/-- `lastindex` itself is the index of the pair. -/
def scanW6 (W : OWorld σ O) (n : Nat) (self string : O) : JM σ O O :=
  scanP { W with op := fun o l => if o = .sub then pure (l.headD W.none) else W.op o l } n self string

/-- `self.scanner.scanner(string).prefixmatch`, then a true match `N 5` with its end `j`, a lexicon with one pair whose action
is `a`, and `lastindex` 1. -/
def oneMatch (j : Int) (a : V) (rest : List Act) : St :=
  on ([.ret (N 1), .ret (N 2), .ret (N 3), .ret (N 4), .ret (N 5), .ret (.bool true), .ret (N 6), .ret (I j)] ++
    (if j = 0 then [] else [.ret (.list (.chain [.tup (.chain [S "a", a])])), .ret (I 1)]) ++ rest)
abbrev OT : OWorld St V := tape 4300

theorem scanW1_refuted : ¬ScanIs scanW1 := fun h =>
  absurd (scan_unique h OT 9 (N 0) (S "ab") (oneMatch 1 (N 200) [])) (by decide +kernel)
theorem scanW2_refuted : ¬ScanIs scanW2 := fun h =>
  absurd (scan_unique h OT 9 (N 0) (S "ab") (oneMatch 0 (N 200) [])) (by decide +kernel)
theorem scanW3_refuted : ¬ScanIs scanW3 := fun h =>
  absurd (scan_unique h OT 9 (N 0) (S "ab") (oneMatch 1 .none [])) (by decide +kernel)
theorem scanW4_refuted : ¬ScanIs scanW4 := fun h =>
  absurd (scan_unique h OT 9 (N 0) (S "ab") (oneMatch 1 (N 7) [.ret .none, .ret (N 8), .ret (S "a")])) (by decide +kernel)
theorem scanW5_refuted : ¬ScanIs scanW5 := fun h =>
  absurd (scan_unique h OT 9 (N 0) (S "ab") (oneMatch 1 (N 7) [.ret .none, .ret (N 8), .ret (S "a")])) (by decide +kernel)
theorem scanW6_refuted : ¬ScanIs scanW6 := fun h =>
  absurd (scan_unique h OT 9 (N 0) (S "ab") (oneMatch 1 (N 200) [])) (by decide +kernel)

end
end PyLean.TextLibs.ReAny

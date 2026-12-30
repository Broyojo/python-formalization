import PyLean.TextLibs.Tn.Wrong

/-! The laws of Tn/Space.lean for any function, and wrong functions that they refute -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Tn

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Po
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sv
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Wb
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Sc (env1 thenNone neV sysA)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Gw (errG ob yes_ no_ thenKeep)

def okI (n : Int) : A := .ok (.int n)
/-- What indent_level gives for " \t " and for the other, for the tab sizes 1, 2, ... by turns -/
def tup (l : List V) : V := Dt.tupleV l
def SpaceLaw (p : Nat → V → M V) : Prop := ∀ (a : V), (∀ n w s, SpaceInitAt n a w s (p n a w s)) ∧ Settled fun n => p n a
theorem spaceLaw : SpaceLaw spaceInit := fun _ => ⟨fun _ _ _ => spaceInit_iff.2 rfl, spaceInit_settled _⟩
theorem space_wrong {p : Nat → V → M V} (a : V) (w : World) (s : S) (dif : look nst (p 9 a w s) ≠ look nst (spaceInit 9 a w s)) : ¬SpaceLaw p := fun L => law_wrong (fun _ _ _ => spaceInit_iff) nst w s dif ((L a).1 9 w s)
/-- The count of the blanks is kept behind a tab. -/
theorem space_wrong1 : ¬SpaceLaw (fun n a => thenKeep [("self.norm", normV [0, 1] 2)] (spaceInit n a)) := space_wrong (st " \t ") (tell []) s0 (by decide +kernel)
/-- A letter does not end it. -/
theorem space_wrong2 : ¬SpaceLaw (fun n a => spaceInit n (if a = st "x\t" then st "\t" else a)) := space_wrong (st "x\t") (tell []) s0 (by decide +kernel)
/-- n is the number of the blanks alone. -/
theorem space_wrong3 : ¬SpaceLaw (fun n a => thenKeep [("self.n", .int 2)] (spaceInit n a)) := space_wrong (st " \t ") (tell []) s0 (by decide +kernel)
/-- Tabs and blanks mixed are simple. -/
theorem space_wrong4 : ¬SpaceLaw (fun n a => thenKeep [("self.is_simple", .bool true)] (spaceInit n a)) := space_wrong (st " \t") (tell []) s0 (by decide +kernel)
/-- A form feed is a blank. -/
theorem space_wrong5 : ¬SpaceLaw (fun n a => do let r ← spaceInit n a; if a = .str [12] then let _ ← keep [("self.n", .int 1)]; return r else return r) := space_wrong (.str [12]) (tell []) s0 (by decide +kernel)
/-- Without a tab count has one zero. -/
theorem space_wrong6 : ¬SpaceLaw (fun n a => do let r ← spaceInit n a; if a = st " " then let _ ← keep [("self.norm", normV [0] 1)]; return r else return r) := space_wrong (st " ") (tell []) s0 (by decide +kernel)
def LongestLaw (p : M V) : Prop := ∀ w s, LongestAt w s (p  w s)
theorem longestLaw : LongestLaw longest := fun _ _ => longest_iff.2 rfl
theorem longest_wrong {p : M V}  (w : World) (s : S) (dif : look nst (p  w s) ≠ look nst (longest  w s)) : ¬LongestLaw p := fun L => law_wrong (fun _ _ _ => longest_iff) nst w s dif (L  w s)
/-- The blanks at the end do not count. -/
theorem longest_wrong1 : ¬LongestLaw (do let _ ← longest; return .int 1) := longest_wrong (tell []) (tnS [("self.norm", normV [0, 1] 3)]) (by decide +kernel)
/-- The blanks before a tab do not count. -/
theorem longest_wrong2 : ¬LongestLaw (do let _ ← longest; return .int 0) := longest_wrong (tell []) (tnS [("self.norm", normV [0, 0, 1] 0)]) (by decide +kernel)
/-- One too many, the length of count -/
theorem longest_wrong3 : ¬LongestLaw (do let _ ← longest; return .int 2) := longest_wrong (tell []) s0 (by decide +kernel)
def LevelLaw (p : V → M V) : Prop := ∀ (a : V), ∀ w s, LevelAt a w s (p a w s)
theorem levelLaw : LevelLaw level := fun _ _ _ => level_iff.2 rfl
theorem level_wrong {p : V → M V} (a : V) (w : World) (s : S) (dif : look nst (p a w s) ≠ look nst (level a w s)) : ¬LevelLaw p := fun L => law_wrong (fun _ _ _ => level_iff) nst w s dif (L a w s)
/-- The tab size is always 8. -/
theorem level_wrong1 : ¬LevelLaw (fun _ => level (.int 8)) := level_wrong (.int 4) (tell []) s0 (by decide +kernel)
/-- A tab is as wide as the tab size, wherever it is. -/
theorem level_wrong2 : ¬LevelLaw (fun a => do let r ← level a; if a = .int 2 then return .int 7 else return r) := level_wrong (.int 2) (tell []) (tnS [("self.norm", normV [0, 0, 0, 1] 1)]) (by decide +kernel)
/-- The blanks at the end are lost. -/
theorem level_wrong3 : ¬LevelLaw (fun a => do let r ← level a; addM r (.int (-1))) := level_wrong (.int 4) (tell []) s0 (by decide +kernel)
/-- A tab size of 0 gives 0. -/
theorem level_wrong4 : ¬LevelLaw (fun a => calm "ZeroDivisionError" (.int 0) (level a)) := level_wrong (.int 0) (tell []) s0 (by decide +kernel)
/-- `//` rounds to 0. -/
theorem level_wrong5 : ¬LevelLaw (fun a => do let r ← level a; if a = .int (-3) then return .int 1 else return r) := level_wrong (.int (-3)) (tell []) (tnS [("self.norm", normV [0, 1, 1] 1)]) (by decide +kernel)
/-- A size far below 0 is a place that count does not have. -/
theorem level_wrong7 : ¬LevelLaw (fun a => tryX (level a) ["IndexError"] fun _ => raise (rangeX "tuple")) := level_wrong (.int (-2 ^ 64)) (tell []) s0 (by decide +kernel)
/-- A float is a tab size. -/
theorem level_wrong6 : ¬LevelLaw (fun a => calm "TypeError" (.int 9) (level a)) := level_wrong .none (tell []) s0 (by decide +kernel)
def EqualLaw (p : V → M V) : Prop := ∀ (a : V), ∀ w s, EqualAt a w s (p a w s)
theorem equalLaw : EqualLaw equal := fun _ _ _ => equal_iff.2 rfl
theorem equal_wrong {p : V → M V} (a : V) (w : World) (s : S) (dif : look nst (p a w s) ≠ look nst (equal a w s)) : ¬EqualLaw p := fun L => law_wrong (fun _ _ _ => equal_iff) nst w s dif (L a w s)
/-- n and nt are compared. -/
theorem equal_wrong1 : ¬EqualLaw (fun a => do let x ← ownA "self.n" "Whitespace"; let y ← method ".n" a []; eqV x y) := equal_wrong (.obj 5) (tell [okV (normV [0, 1] 1)]) s0 (by decide +kernel)
/-- True, whatever the object of == is -/
theorem equal_wrong2 : ¬EqualLaw (fun a => do let r ← equal a; let _ ← call "bool" [r]; return .bool true) := equal_wrong (.obj 5) (tell [ob 6, ob 7]) s0 (by decide +kernel)
/-- A tab counts as eight blanks. -/
theorem equal_wrong3 : ¬EqualLaw (fun _ => do let _ ← call ".norm" [.obj 5]; return .bool true) := equal_wrong (.obj 5) (tell [okV (normV [] 8)]) (tnS [("self.norm", normV [1] 0)]) (by decide +kernel)
def NotEqualLaw (p : V → M V) : Prop := ∀ (a : V), ∀ w s, NotEqualWAt a w s (p a w s)
theorem notEqualLaw : NotEqualLaw notEqualW := fun _ _ _ => notEqualW_iff.2 rfl
theorem notEqual_wrong {p : V → M V} (a : V) (w : World) (s : S) (dif : look nst (p a w s) ≠ look nst (notEqualW a w s)) : ¬NotEqualLaw p := fun L => law_wrong (fun _ _ _ => notEqualW_iff) nst w s dif (L a w s)
/-- The first is enough. -/
theorem notEqual_wrong1 : ¬NotEqualLaw (fun a => do let r ← notEqualW a; if r = V.list [tup [.int 1, .int 1, .int 2], tup [.int 2, .int 4, .int 5]] then return V.list [tup [.int 1, .int 1, .int 2]] else return r) := notEqual_wrong (.obj 5) (tell [okI 0, okI 1, okI 1, okI 2, okI 1, okI 2, okI 4, okI 5, okI 4, okI 5]) s0 (by decide +kernel)
/-- Only those where self is more -/
theorem notEqual_wrong2 : ¬NotEqualLaw (fun a => do let r ← notEqualW a; if r = V.list [] then return r else return V.list []) := notEqual_wrong (.obj 5) (tell [okI 0, okI 1, okI 1, okI 2, okI 1, okI 2, okI 4, okI 5, okI 4, okI 5]) s0 (by decide +kernel)
/-- One tab size less -/
theorem notEqual_wrong3 : ¬NotEqualLaw (fun a => fun w s => match notEqualW a w s with | (r, t) => (r, { t with log := t.log.take 6 })) := notEqual_wrong (.obj 5) (tell [okI 0, okI 1, okI 1, okI 2, okI 1, okI 2, okI 4, okI 5, okI 4, okI 5]) s0 (by decide +kernel)
/-- An error of the other is passed over. -/
theorem notEqual_wrong4 : ¬NotEqualLaw (fun a => calm "ValueError" (V.list []) (notEqualW a)) := notEqual_wrong (.obj 5) (tell [okI 0, okI 1, okI 1, errG "ValueError"]) s0 (by decide +kernel)
def NotLessLaw (p : V → M V) : Prop := ∀ (a : V), ∀ w s, NotLessWAt a w s (p a w s)
theorem notLessLaw : NotLessLaw notLessW := fun _ _ _ => notLessW_iff.2 rfl
theorem notLess_wrong {p : V → M V} (a : V) (w : World) (s : S) (dif : look nst (p a w s) ≠ look nst (notLessW a w s)) : ¬NotLessLaw p := fun L => law_wrong (fun _ _ _ => notLessW_iff) nst w s dif (L a w s)
/-- Equal levels are no witness. -/
theorem notLess_wrong1 : ¬NotLessLaw (fun a => do let r ← notLessW a; if r = V.list [tup [.int 1, .int 3, .int 3]] then return V.list [] else return r) := notLess_wrong (.obj 5) (tell [okI 0, okI 0, okI 3, okI 3, okI 3, okI 3]) s0 (by decide +kernel)
/-- The levels are those of the comparison, without a second call. -/
theorem notLess_wrong2 : ¬NotLessLaw (fun a => fun w s => match notLessW a w s with | (r, t) => (r, { t with log := t.log.take 4 })) := notLess_wrong (.obj 5) (tell [okI 0, okI 0, okI 3, okI 3, okI 4, okI 5]) s0 (by decide +kernel)
/-- Always tab size 2 -/
theorem notLess_wrong3 : ¬NotLessLaw (fun a => withArgs "self.indent_level" (fun _ => [.int 2]) (notLessW a)) := notLess_wrong (.obj 5) (tell [okI 0, okI 0, okI 3, okI 3, okI 4, okI 5]) s0 (by decide +kernel)
def LessLaw (p : V → M V) : Prop := ∀ (a : V), ∀ w s, LessAt a w s (p a w s)
theorem lessLaw : LessLaw less := fun _ _ _ => less_iff.2 rfl
theorem less_wrong {p : V → M V} (a : V) (w : World) (s : S) (dif : look nst (p a w s) ≠ look nst (less a w s)) : ¬LessLaw p := fun L => law_wrong (fun _ _ _ => less_iff) nst w s dif (L a w s)
/-- As many blanks and tabs are enough. -/
theorem less_wrong1 : ¬LessLaw (fun a => do let _ ← less a; return .bool true) := less_wrong (.obj 5) (tell [okI 3]) s0 (by decide +kernel)
/-- Simple ones are compared by n alone. -/
theorem less_wrong2 : ¬LessLaw (fun a => do let _ ← less a; return .bool true) := less_wrong (.obj 5) (tell [okI 9, yes_, okI 1]) (tnS [("self.is_simple", .bool true), ("self.nt", .int 2), ("self.n", .int 2)]) (by decide +kernel)
/-- nt has to be less. -/
theorem less_wrong3 : ¬LessLaw (fun a => do let _ ← less a; return .bool false) := less_wrong (.obj 5) (tell [okI 9, yes_, okI 2]) (tnS [("self.is_simple", .bool true), ("self.nt", .int 2), ("self.n", .int 2)]) (by decide +kernel)
/-- One tab size at which it is less is enough. -/
theorem less_wrong4 : ¬LessLaw (fun a => do let r ← less a; if r = .bool false then return .bool true else return r) := less_wrong (.obj 5) (tell [okI 9, okI 2, okI 2, okI 2, okI 3, okI 5, okI 4]) s0 (by decide +kernel)
/-- Tab size 1 is compared too. -/
theorem less_wrong5 : ¬LessLaw (fun a => do let _ ← call "self.indent_level" [.int 1]; less a) := less_wrong (.obj 5) (tell [okI 9, okI 1, okI 1]) s0 (by decide +kernel)
/-- The last tab size is left out. -/
theorem less_wrong6 : ¬LessLaw (fun a => fun w s => match less a w s with | (r, t) => (r, { t with log := t.log.take 3 })) := less_wrong (.obj 5) (tell [okI 9, okI 1, okI 1, okI 1, okI 2]) s0 (by decide +kernel)
def WitnessesLaw (p : Nat → V → M V) : Prop := ∀ (a : V), (∀ n w s, WitnessesAt n a w s (p n a w s)) ∧ Settled fun n => p n a
theorem witnessesLaw : WitnessesLaw witnesses := fun _ => ⟨fun _ _ _ => witnesses_iff.2 rfl, witnesses_settled _⟩
theorem witnesses_wrong {p : Nat → V → M V} (a : V) (w : World) (s : S) (dif : look nst (p 9 a w s) ≠ look nst (witnesses 9 a w s)) : ¬WitnessesLaw p := fun L => law_wrong (fun _ _ _ => witnesses_iff) nst w s dif ((L a).1 9 w s)
/-- Always one size -/
theorem witnesses_wrong1 : ¬WitnessesLaw (fun n a => turn (st "at tab sizes 1, 2") (st "at tab size 1, 2") (witnesses n a)) := witnesses_wrong (V.list [tup [.int 1], tup [.int 2]]) (tell []) s0 (by decide +kernel)
/-- No blank behind the comma -/
theorem witnesses_wrong2 : ¬WitnessesLaw (fun n a => turn (st "at tab sizes 1, 2") (st "at tab sizes 1,2") (witnesses n a)) := witnesses_wrong (V.list [tup [.int 1], tup [.int 2]]) (tell []) s0 (by decide +kernel)
/-- Nothing is said without a witness. -/
theorem witnesses_wrong3 : ¬WitnessesLaw (fun n a => turn (st "at tab size ") (st "") (witnesses n a)) := witnesses_wrong (V.list []) (tell []) s0 (by decide +kernel)
/-- The level instead of the size -/
theorem witnesses_wrong4 : ¬WitnessesLaw (fun n a => turn (st "at tab size 1") (st "at tab size 3") (witnesses n a)) := witnesses_wrong (V.list [tup [.int 1, .int 3, .int 3]]) (tell []) s0 (by decide +kernel)
/-- An empty tuple is passed over. -/
theorem witnesses_wrong5 : ¬WitnessesLaw (fun n a => calm "IndexError" (st "at tab size ") (witnesses n a)) := witnesses_wrong (V.list [tup []]) (tell []) s0 (by decide +kernel)
/-- A StopIteration of str() ends the list. -/
theorem witnesses_wrong6 : ¬WitnessesLaw (fun n a => calm "RuntimeError" (st "at tab size ") (witnesses n a)) := witnesses_wrong (V.list [tup [.obj 5]]) (tell [errG "StopIteration"]) s0 (by decide +kernel)
def ProcessLaw (p : V → M V) : Prop := ∀ (a : V), ∀ w s, ProcessAt a w s (p a w s)
theorem processLaw : ProcessLaw process := fun _ _ _ => process_iff.2 rfl
theorem process_wrong {p : V → M V} (a : V) (w : World) (s : S) (dif : look nst (p a w s) ≠ look nst (process a w s)) : ¬ProcessLaw p := fun L => law_wrong (fun _ _ _ => process_iff) nst w s dif (L a w s)
/-- The TabError goes out. -/
theorem process_wrong1 : ¬ProcessLaw (fun a => do let _ ← call "_process_tokens" [a]; return .none) := process_wrong (.obj 5) (tell [errG "TabError"]) (tnS [("error.lineno", .int 4), ("error.msg", st "tabs"), ("error.text", st "\tx")]) (by decide +kernel)
/-- The text of the line is lost. -/
theorem process_wrong2 : ¬ProcessLaw (fun a => fun w s => match process a w s with | (r, t) => (r, t.put [(cs "raised.line", .none)])) := process_wrong (.obj 5) (tell [errG "TabError"]) (tnS [("error.lineno", .int 4), ("error.msg", st "tabs"), ("error.text", st "\tx")]) (by decide +kernel)
/-- The answer of _process_tokens -/
theorem process_wrong3 : ¬ProcessLaw (fun a => tryX (call "_process_tokens" [a]) ["TabError"] fun _ => process a) := process_wrong (.obj 5) (tell [ob 6]) (tnS [("error.lineno", .int 4), ("error.msg", st "tabs"), ("error.text", st "\tx")]) (by decide +kernel)
/-- Any SyntaxError becomes a NannyNag. -/
theorem process_wrong4 : ¬ProcessLaw (fun a => tryX (process a) ["IndentationError"] fun _ => nag .none .none .none) := process_wrong (.obj 5) (tell [errG "IndentationError"]) (tnS [("error.lineno", .int 4), ("error.msg", st "tabs"), ("error.text", st "\tx")]) (by decide +kernel)
/-- A token of the kind k with the text t in line 3 -/
def tok (k : Int) (t : String) : V := Dt.tupleV [.int k, st t, tup [.int 3, .int 0], tup [.int 3, .int 1], st "  x\n"]
def ProcessAllLaw (p : Nat → V → M V) : Prop := ∀ (a : V), (∀ n w s, ProcessAllAt n a w s (p n a w s)) ∧ Settled fun n => p n a
theorem processAllLaw : ProcessAllLaw processAll := fun _ => ⟨fun _ _ _ => processAll_iff.2 rfl, processAll_settled _⟩
theorem processAll_wrong {p : Nat → V → M V} (a : V) (w : World) (s : S) (dif : look nst (p 9 a w s) ≠ look nst (processAll 9 a w s)) : ¬ProcessAllLaw p := fun L => law_wrong (fun _ _ _ => processAll_iff) nst w s dif ((L a).1 9 w s)
/-- An indentation that is not more is passed over. -/
theorem processAll_wrong1 : ¬ProcessAllLaw (fun n a => calm "NannyNag" .none (processAll n a)) := processAll_wrong (V.list [tok 5 "  "]) (tell [ob 1, ob 2, no_, ob 3, okS "at tab size 1"]) s0 (by decide +kernel)
/-- A DEDENT leaves the stack as it was. -/
theorem processAll_wrong2 : ¬ProcessAllLaw (fun n a => withArgs "equal" (fun l => .obj 2 :: l.drop 1) (processAll n a)) := processAll_wrong (V.list [tok 5 "  ", tok 6 "", tok 1 "x"]) (tell [ob 1, ob 2, yes_, ob 3, yes_]) s0 (by decide +kernel)
/-- A comment is a statement. -/
theorem processAll_wrong3 : ¬ProcessAllLaw (fun n a => do let r ← processAll n a; let _ ← call "Whitespace" [st "  x\n"]; return r) := processAll_wrong (V.list [tok 4 "", tok 65 "#"]) (tell [ob 1]) s0 (by decide +kernel)
/-- The line behind a NEWLINE is not looked at. -/
theorem processAll_wrong4 : ¬ProcessAllLaw (fun n a => without "equal" (processAll n a)) := processAll_wrong (V.list [tok 4 "", tok 1 "x"]) (tell [ob 1, ob 2, yes_]) s0 (by decide +kernel)
/-- Every token is looked at. -/
theorem processAll_wrong5 : ¬ProcessAllLaw (fun n a => do let r ← processAll n a; let _ ← call "Whitespace" [st "  x\n"]; return r) := processAll_wrong (V.list [tok 4 "", tok 1 "x", tok 1 "y"]) (tell [ob 1, ob 2, yes_]) s0 (by decide +kernel)
/-- The number of the line is that of the token before. -/
theorem processAll_wrong6 : ¬ProcessAllLaw (fun n a => fun w s => match processAll n a w s with | (r, t) => (r, t.put [(cs "raised.lineno", .int 2)])) := processAll_wrong (V.list [tok 4 "", tok 1 "x"]) (tell [ob 1, ob 2, no_, ob 3, okS "at tab size 1"]) s0 (by decide +kernel)
/-- Another message for a line that is not equal -/
theorem processAll_wrong7 : ¬ProcessAllLaw (fun n a => fun w s => match processAll n a w s with | (r, t) => (r, t.put [(cs "raised.msg", st "indent not greater e.g. at tab size 1")])) := processAll_wrong (V.list [tok 4 "", tok 1 "x"]) (tell [ob 1, ob 2, no_, ob 3, okS "at tab size 1"]) s0 (by decide +kernel)
def GetattrLaw (p : V → M V) : Prop := ∀ (a : V), ∀ w s, GetattrAt a w s (p a w s)
theorem getattrLaw : GetattrLaw getattr := fun _ _ _ => getattr_iff.2 rfl
theorem getattr_wrong {p : V → M V} (a : V) (w : World) (s : S) (dif : look nst (p a w s) ≠ look nst (getattr a w s)) : ¬GetattrLaw p := fun L => law_wrong (fun _ _ _ => getattr_iff) nst w s dif (L a w s)
/-- No warning -/
theorem getattr_wrong1 : ¬GetattrLaw (fun a => without "_deprecated" (getattr a)) := getattr_wrong (st "__version__") (tell []) s0 (by decide +kernel)
/-- The number 6 -/
theorem getattr_wrong2 : ¬GetattrLaw (fun a => turn (st "6") (.int 6) (getattr a)) := getattr_wrong (st "__version__") (tell []) s0 (by decide +kernel)
/-- Another version for the removal -/
theorem getattr_wrong3 : ¬GetattrLaw (fun a => noKw "_deprecated" (getattr a)) := getattr_wrong (st "__version__") (tell []) s0 (by decide +kernel)
/-- None for any other name -/
theorem getattr_wrong4 : ¬GetattrLaw (fun a => calm "AttributeError" .none (getattr a)) := getattr_wrong (st "x") (tell []) s0 (by decide +kernel)
/-- Whitespace.__init__, longest_run_of_spaces, indent_level, equal, not_equal_witness, not_less_witness, less -/
def SpaceHere : Prop := SpaceLaw spaceInit ∧ LongestLaw longest ∧ LevelLaw level ∧ EqualLaw equal ∧ NotEqualLaw notEqualW ∧ NotLessLaw notLessW ∧ LessLaw less
theorem spaceHere : SpaceHere := ⟨spaceLaw, longestLaw, levelLaw, equalLaw, notEqualLaw, notLessLaw, lessLaw⟩
/-- format_witnesses, process_tokens, _process_tokens, __getattr__ -/
def WalkHere : Prop := WitnessesLaw witnesses ∧ ProcessLaw process ∧ ProcessAllLaw processAll ∧ GetattrLaw getattr
theorem walkHere : WalkHere := ⟨witnessesLaw, processLaw, processAllLaw, getattrLaw⟩
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Tn

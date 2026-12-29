import PyLean.TextLibs.Ut.AssertsWrong
import PyLean.TextLibs.Ut.Diffs

/-! The laws of Ut/Diffs.lean, and wrong functions that do not have them -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- A world for the methods with a diff, where self.fail raises -/
def sF : World := by_ [("safe_repr", .ok (st "r")), ("_common_shorten_repr", .ok (V.list [st "x", st "y"])), ("==", no), ("!=", no), ("pprint.pformat", .ok (st "p")), ("difflib.ndiff", .ok (V.list [st "- p", st "+ q"])),
  ("self._truncateMessage", o 6), ("self._formatMessage", o 8), ("self.fail", .error AS)]
/-- A world where the first set has l more, and the second r -/
def setW (l r : List V) : World := ⟨fun c s => (match c.fn, c.args with
  | f, [.obj n, _] => if f = cs "getattr" then o (n + 2) else if f = cs "()" then .ok (V.list (if n = 3 then l else r)) else ok
  | f, _ => if f = cs "self.fail" then .error AS else ok, s.attrs), fun _ _ => ([], none)⟩
def NI : X := builtinX "NotImplementedError" ["RuntimeError"] (cs "n")
/-- seqMain, whose loop knows TypeError and IndexError only -/
def seqNarrow (a b msg : V) : M V := do
  let _ ← lenM a; let _ ← lenM b
  if (← truthM (← eqM a b)) = true then return .none
  else do let c ← capM (cs "sequence"); let _ ← twoM a b; let _ ← tryX (itemM a 0) ["TypeError", "IndexError"] fun _ => return .none; seqEnd a b msg c

/-! ### assertAlmostEqual -/
def AssertAlmostEqualL (p : (T × V × V × Option V × Option V) × Option V → M V) : Prop := Obeys (OptMsg fun a m => (fun w s y => ∀ p, Arg a.2.2.2.1 .none p → ∀ d, Arg a.2.2.2.2 .none d → AlmostEqualAt a.1 a.2.1 a.2.2.1 p d m w s y)) p
theorem assertAlmostEqual_iffs : ∀ (a : (T × V × V × Option V × Option V)) m w s y, (fun (a : (T × V × V × Option V × Option V)) m => (fun w s y => ∀ p, Arg a.2.2.2.1 .none p → ∀ d, Arg a.2.2.2.2 .none d → AlmostEqualAt a.1 a.2.1 a.2.2.1 p d m w s y)) a m w s y ↔ y = (fun (a : (T × V × V × Option V × Option V)) m => almostEqual a.1 a.2.1 a.2.2.1 (dflt a.2.2.2.1 .none) (dflt a.2.2.2.2 .none) m) a m w s := fun _ _ _ _ _ => (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans almostEqual_iff)
theorem assertAlmostEqual_law : AssertAlmostEqualL fun a => (fun (a : (T × V × V × Option V × Option V)) m => almostEqual a.1 a.2.1 a.2.2.1 (dflt a.2.2.2.1 .none) (dflt a.2.2.2.2 .none) m) a.1 (dflt a.2 .none) := optMsg_law assertAlmostEqual_iffs
theorem assertAlmostEqual_wrong {p} (a m w) (d : look [] (p (a, m) w (have_ [("self.failureException", .obj 7)])) ≠ look [] ((fun (a : (T × V × V × Option V × Option V)) m => almostEqual a.1 a.2.1 a.2.2.1 (dflt a.2.2.2.1 .none) (dflt a.2.2.2.2 .none) m) a (dflt m .none) w (have_ [("self.failureException", .obj 7)]))) : ¬AssertAlmostEqualL p := optMsg_wrong assertAlmostEqual_iffs a m w _ d
/-- The message of the user is not looked at. -/
theorem assertAlmostEqual_wrong1 : ¬AssertAlmostEqualL (fun a => (fun (a : (T × V × V × Option V × Option V)) m => almostEqual a.1 a.2.1 a.2.2.1 (dflt a.2.2.2.1 .none) (dflt a.2.2.2.2 .none) m) a.1 .none) := assertAlmostEqual_wrong (C1, .int 5, .int 9, none, none) (some (.obj 9)) (aF) (by decide +kernel)
/-- Without a message there is an empty one. -/
theorem assertAlmostEqual_wrong2 : ¬AssertAlmostEqualL (fun a => (fun (a : (T × V × V × Option V × Option V)) m => almostEqual a.1 a.2.1 a.2.2.1 (dflt a.2.2.2.1 .none) (dflt a.2.2.2.2 .none) m) a.1 (dflt a.2 (.str []))) := assertAlmostEqual_wrong (C1, .int 5, .int 9, none, none) none (aF) (by decide +kernel)
/-- The failure is not told. -/
theorem assertAlmostEqual_wrong3 : ¬AssertAlmostEqualL (fun a => quiet ((fun (a : (T × V × V × Option V × Option V)) m => almostEqual a.1 a.2.1 a.2.2.1 (dflt a.2.2.2.1 .none) (dflt a.2.2.2.2 .none) m) a.1 (dflt a.2 .none))) := assertAlmostEqual_wrong (C1, .int 5, .int 9, none, none) none (aF) (by decide +kernel)
/-- It is the other of the two. -/
theorem assertAlmostEqual_wrong4 : ¬AssertAlmostEqualL (fun a => notAlmostEqual a.1.1 a.1.2.1 a.1.2.2.1 (dflt a.1.2.2.2.1 .none) (dflt a.1.2.2.2.2 .none) (dflt a.2 .none)) := assertAlmostEqual_wrong (C1, .int 5, .int 9, none, none) none (aF) (by decide +kernel)
/-- Six places are the default. -/
theorem assertAlmostEqual_wrong5 : ¬AssertAlmostEqualL (fun a => almostEqual a.1.1 a.1.2.1 a.1.2.2.1 (dflt a.1.2.2.2.1 (.int 6)) (dflt a.1.2.2.2.2 .none) (dflt a.2 .none)) := assertAlmostEqual_wrong (C1, .obj 1, .obj 2, none, none) none (by_ [("-", o 3), ("abs", o 4), ("round", o 5)]) (by decide +kernel)
/-- A delta and places together are taken, and the places not looked at. -/
theorem assertAlmostEqual_wrong6 : ¬AssertAlmostEqualL (fun a => if (dflt a.1.2.2.2.2 .none) ≠ .none then almostEqual a.1.1 a.1.2.1 a.1.2.2.1 .none (dflt a.1.2.2.2.2 .none) (dflt a.2 .none) else almostEqual a.1.1 a.1.2.1 a.1.2.2.1 (dflt a.1.2.2.2.1 .none) (dflt a.1.2.2.2.2 .none) (dflt a.2 .none)) := assertAlmostEqual_wrong (C1, .int 5, .int 9, (some (.int 1)), (some (.int 9))) none (aF) (by decide +kernel)
/-- The difference is taken without abs. -/
theorem assertAlmostEqual_wrong7 : ¬AssertAlmostEqualL (fun a => do if dflt a.1.2.2.2.2 .none ≠ .none ∧ dflt a.1.2.2.2.1 .none = .none ∧ (← truthM (← eqM a.1.2.1 a.1.2.2.1)) = false then do let d ← minusM a.1.2.1 a.1.2.2.1; if (← truthM (← cmpM "<=" d (dflt a.1.2.2.2.2 .none))) = true then return .none else deltaFail a.1.1 " != " a.1.2.1 a.1.2.2.1 (dflt a.1.2.2.2.2 .none) d (dflt a.2 .none) else almostEqual a.1.1 a.1.2.1 a.1.2.2.1 (dflt a.1.2.2.2.1 .none) (dflt a.1.2.2.2.2 .none) (dflt a.2 .none)) := assertAlmostEqual_wrong (C1, .int 1, .int 5, none, (some (.int 2))) none (aF) (by decide +kernel)
/-- A difference as large as the delta is on the other side. -/
theorem assertAlmostEqual_wrong8 : ¬AssertAlmostEqualL (fun a => do if dflt a.1.2.2.2.2 .none ≠ .none ∧ dflt a.1.2.2.2.1 .none = .none then do let d ← absM (← minusM a.1.2.1 a.1.2.2.1); if (← truthM (← cmpM "<" d (dflt a.1.2.2.2.2 .none))) = true then return .none else deltaFail a.1.1 " != " a.1.2.1 a.1.2.2.1 (dflt a.1.2.2.2.2 .none) d (dflt a.2 .none) else almostEqual a.1.1 a.1.2.1 a.1.2.2.1 (dflt a.1.2.2.2.1 .none) (dflt a.1.2.2.2.2 .none) (dflt a.2 .none)) := assertAlmostEqual_wrong (C1, .int 1, .int 5, none, (some (.int 4))) none (aF) (by decide +kernel)

/-! ### assertNotAlmostEqual -/
def AssertNotAlmostEqualL (p : (T × V × V × Option V × Option V) × Option V → M V) : Prop := Obeys (OptMsg fun a m => (fun w s y => ∀ p, Arg a.2.2.2.1 .none p → ∀ d, Arg a.2.2.2.2 .none d → NotAlmostEqualAt a.1 a.2.1 a.2.2.1 p d m w s y)) p
theorem assertNotAlmostEqual_iffs : ∀ (a : (T × V × V × Option V × Option V)) m w s y, (fun (a : (T × V × V × Option V × Option V)) m => (fun w s y => ∀ p, Arg a.2.2.2.1 .none p → ∀ d, Arg a.2.2.2.2 .none d → NotAlmostEqualAt a.1 a.2.1 a.2.2.1 p d m w s y)) a m w s y ↔ y = (fun (a : (T × V × V × Option V × Option V)) m => notAlmostEqual a.1 a.2.1 a.2.2.1 (dflt a.2.2.2.1 .none) (dflt a.2.2.2.2 .none) m) a m w s := fun _ _ _ _ _ => (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans notAlmostEqual_iff)
theorem assertNotAlmostEqual_law : AssertNotAlmostEqualL fun a => (fun (a : (T × V × V × Option V × Option V)) m => notAlmostEqual a.1 a.2.1 a.2.2.1 (dflt a.2.2.2.1 .none) (dflt a.2.2.2.2 .none) m) a.1 (dflt a.2 .none) := optMsg_law assertNotAlmostEqual_iffs
theorem assertNotAlmostEqual_wrong {p} (a m w) (d : look [] (p (a, m) w (have_ [("self.failureException", .obj 7)])) ≠ look [] ((fun (a : (T × V × V × Option V × Option V)) m => notAlmostEqual a.1 a.2.1 a.2.2.1 (dflt a.2.2.2.1 .none) (dflt a.2.2.2.2 .none) m) a (dflt m .none) w (have_ [("self.failureException", .obj 7)]))) : ¬AssertNotAlmostEqualL p := optMsg_wrong assertNotAlmostEqual_iffs a m w _ d
/-- The message of the user is not looked at. -/
theorem assertNotAlmostEqual_wrong1 : ¬AssertNotAlmostEqualL (fun a => (fun (a : (T × V × V × Option V × Option V)) m => notAlmostEqual a.1 a.2.1 a.2.2.1 (dflt a.2.2.2.1 .none) (dflt a.2.2.2.2 .none) m) a.1 .none) := assertNotAlmostEqual_wrong (C1, .int 5, .int 5, none, none) (some (.obj 9)) (aF) (by decide +kernel)
/-- Without a message there is an empty one. -/
theorem assertNotAlmostEqual_wrong2 : ¬AssertNotAlmostEqualL (fun a => (fun (a : (T × V × V × Option V × Option V)) m => notAlmostEqual a.1 a.2.1 a.2.2.1 (dflt a.2.2.2.1 .none) (dflt a.2.2.2.2 .none) m) a.1 (dflt a.2 (.str []))) := assertNotAlmostEqual_wrong (C1, .int 5, .int 5, none, none) none (aF) (by decide +kernel)
/-- The failure is not told. -/
theorem assertNotAlmostEqual_wrong3 : ¬AssertNotAlmostEqualL (fun a => quiet ((fun (a : (T × V × V × Option V × Option V)) m => notAlmostEqual a.1 a.2.1 a.2.2.1 (dflt a.2.2.2.1 .none) (dflt a.2.2.2.2 .none) m) a.1 (dflt a.2 .none))) := assertNotAlmostEqual_wrong (C1, .int 5, .int 5, none, none) none (aF) (by decide +kernel)
/-- It is the other of the two. -/
theorem assertNotAlmostEqual_wrong4 : ¬AssertNotAlmostEqualL (fun a => almostEqual a.1.1 a.1.2.1 a.1.2.2.1 (dflt a.1.2.2.2.1 .none) (dflt a.1.2.2.2.2 .none) (dflt a.2 .none)) := assertNotAlmostEqual_wrong (C1, .int 5, .int 5, none, none) none (aF) (by decide +kernel)
/-- Six places are the default. -/
theorem assertNotAlmostEqual_wrong5 : ¬AssertNotAlmostEqualL (fun a => notAlmostEqual a.1.1 a.1.2.1 a.1.2.2.1 (dflt a.1.2.2.2.1 (.int 6)) (dflt a.1.2.2.2.2 .none) (dflt a.2 .none)) := assertNotAlmostEqual_wrong (C1, .obj 1, .obj 2, none, none) none (by_ [("-", o 3), ("abs", o 4), ("round", o 5)]) (by decide +kernel)
/-- A delta and places together are taken, and the places not looked at. -/
theorem assertNotAlmostEqual_wrong6 : ¬AssertNotAlmostEqualL (fun a => if (dflt a.1.2.2.2.2 .none) ≠ .none then notAlmostEqual a.1.1 a.1.2.1 a.1.2.2.1 .none (dflt a.1.2.2.2.2 .none) (dflt a.2 .none) else notAlmostEqual a.1.1 a.1.2.1 a.1.2.2.1 (dflt a.1.2.2.2.1 .none) (dflt a.1.2.2.2.2 .none) (dflt a.2 .none)) := assertNotAlmostEqual_wrong (C1, .int 5, .int 9, (some (.int 1)), (some (.int 9))) none (aF) (by decide +kernel)
/-- The difference is taken without abs. -/
theorem assertNotAlmostEqual_wrong7 : ¬AssertNotAlmostEqualL (fun a => do if dflt a.1.2.2.2.2 .none ≠ .none ∧ dflt a.1.2.2.2.1 .none = .none then do let d ← minusM a.1.2.1 a.1.2.2.1; if (← truthM (← eqM a.1.2.1 a.1.2.2.1)) = false ∧ (← truthM (← cmpM ">" d (dflt a.1.2.2.2.2 .none))) = true then return .none else deltaFail a.1.1 " == " a.1.2.1 a.1.2.2.1 (dflt a.1.2.2.2.2 .none) d (dflt a.2 .none) else notAlmostEqual a.1.1 a.1.2.1 a.1.2.2.1 (dflt a.1.2.2.2.1 .none) (dflt a.1.2.2.2.2 .none) (dflt a.2 .none)) := assertNotAlmostEqual_wrong (C1, .int 1, .int 5, none, (some (.int 2))) none (aF) (by decide +kernel)
/-- A difference as large as the delta is on the other side. -/
theorem assertNotAlmostEqual_wrong8 : ¬AssertNotAlmostEqualL (fun a => do if dflt a.1.2.2.2.2 .none ≠ .none ∧ dflt a.1.2.2.2.1 .none = .none then do let d ← absM (← minusM a.1.2.1 a.1.2.2.1); if (← truthM (← cmpM ">=" d (dflt a.1.2.2.2.2 .none))) = true then return .none else notAlmostEqual a.1.1 a.1.2.1 a.1.2.2.1 (dflt a.1.2.2.2.1 .none) (dflt a.1.2.2.2.2 .none) (dflt a.2 .none) else notAlmostEqual a.1.1 a.1.2.1 a.1.2.2.1 (dflt a.1.2.2.2.1 .none) (dflt a.1.2.2.2.2 .none) (dflt a.2 .none)) := assertNotAlmostEqual_wrong (C1, .int 1, .int 5, none, (some (.int 4))) none (aF) (by decide +kernel)

/-! ### truncateMessage -/
def TruncateMessageL (p : (T × T × T) → M V) : Prop := Obeys (fun a => TruncateMessageAt a.1 a.2.1 a.2.2) p
theorem truncateMessage_law : TruncateMessageL fun a => truncateMessage a.1 a.2.1 a.2.2 := obeys fun _ _ _ _ => truncateMessage_iff
theorem truncateMessage_wrong {p} (a w) (d : look [] (p a w (have_ [("self.maxDiff", .int 2)])) ≠ look [] ((fun a : (T × T × T) => truncateMessage a.1 a.2.1 a.2.2) a w (have_ [("self.maxDiff", .int 2)]))) : ¬TruncateMessageL p := not_obeys (At := fun a : (T × T × T) => TruncateMessageAt a.1 a.2.1 a.2.2) (f := fun a : (T × T × T) => truncateMessage a.1 a.2.1 a.2.2) (fun _ _ _ _ => truncateMessage_iff) [] a w _ d
/-- A diff as long as maxDiff is left out. -/
theorem truncateMessage_wrong1 : ¬TruncateMessageL (fun a => do let x ← sf a.1 "maxDiff"; if x = .none then return .str (a.2.1 ++ a.2.2) else if (← truthM (← cmpM "<" (.int a.2.2.length) x)) = true then return .str (a.2.1 ++ a.2.2) else return .str (a.2.1 ++ (cs "\nDiff is " ++ (Bd.num a.2.2.length ++ cs " characters long. Set self.maxDiff to None to see it.")))) := truncateMessage_wrong (C1, cs "m", cs "ab") (aF) (by decide +kernel)
/-- The message is counted too. -/
theorem truncateMessage_wrong2 : ¬TruncateMessageL (fun a => do let x ← sf a.1 "maxDiff"; if x = .none then return .str (a.2.1 ++ a.2.2) else if (← truthM (← cmpM "<=" (.int (a.2.1 ++ a.2.2).length) x)) = true then return .str (a.2.1 ++ a.2.2) else return .str (a.2.1 ++ (cs "\nDiff is " ++ (Bd.num a.2.2.length ++ cs " characters long. Set self.maxDiff to None to see it.")))) := truncateMessage_wrong (C1, cs "m", cs "ab") (aF) (by decide +kernel)
/-- The begin of the diff is told. -/
theorem truncateMessage_wrong3 : ¬TruncateMessageL (fun a => do let x ← sf a.1 "maxDiff"; match x with | .int n => return .str (a.2.1 ++ a.2.2.take n.toNat) | _ => truncateMessage a.1 a.2.1 a.2.2) := truncateMessage_wrong (C1, cs "m", cs "abc") (aF) (by decide +kernel)
/-- The length of all is told. -/
theorem truncateMessage_wrong4 : ¬TruncateMessageL (fun a => do let x ← sf a.1 "maxDiff"; if x = .none then return .str (a.2.1 ++ a.2.2) else if (← truthM (← cmpM "<=" (.int a.2.2.length) x)) = true then return .str (a.2.1 ++ a.2.2) else return .str (a.2.1 ++ (cs "\nDiff is " ++ (Bd.num (a.2.1 ++ a.2.2).length ++ cs " characters long. Set self.maxDiff to None to see it.")))) := truncateMessage_wrong (C1, cs "m", cs "abc") (aF) (by decide +kernel)

/-! ### assertSequenceEqual -/
def AssertSequenceEqualL (p : (T × V × V × Option V) × Option V → M V) : Prop := Obeys (OptMsg fun a m => (fun w s y => ∀ t, Arg a.2.2.2 .none t → SequenceEqualAt a.1 a.2.1 a.2.2.1 t m w s y)) p
theorem assertSequenceEqual_iffs : ∀ (a : (T × V × V × Option V)) m w s y, (fun (a : (T × V × V × Option V)) m => (fun w s y => ∀ t, Arg a.2.2.2 .none t → SequenceEqualAt a.1 a.2.1 a.2.2.1 t m w s y)) a m w s y ↔ y = (fun (a : (T × V × V × Option V)) m => sequenceEqual a.1 a.2.1 a.2.2.1 (dflt a.2.2.2 .none) m) a m w s := fun _ _ _ _ _ => (one_iff fun _ => arg_iff).trans sequenceEqual_iff
theorem assertSequenceEqual_law : AssertSequenceEqualL fun a => (fun (a : (T × V × V × Option V)) m => sequenceEqual a.1 a.2.1 a.2.2.1 (dflt a.2.2.2 .none) m) a.1 (dflt a.2 .none) := optMsg_law assertSequenceEqual_iffs
theorem assertSequenceEqual_wrong {p} (a m w) (d : look [] (p (a, m) w (have_ [("self.failureException", .obj 7)])) ≠ look [] ((fun (a : (T × V × V × Option V)) m => sequenceEqual a.1 a.2.1 a.2.2.1 (dflt a.2.2.2 .none) m) a (dflt m .none) w (have_ [("self.failureException", .obj 7)]))) : ¬AssertSequenceEqualL p := optMsg_wrong assertSequenceEqual_iffs a m w _ d
/-- The message of the user is not looked at. -/
theorem assertSequenceEqual_wrong1 : ¬AssertSequenceEqualL (fun a => (fun (a : (T × V × V × Option V)) m => sequenceEqual a.1 a.2.1 a.2.2.1 (dflt a.2.2.2 .none) m) a.1 .none) := assertSequenceEqual_wrong (C1, V.list [.int 1, .int 2], V.list [.int 1, .int 3, .int 4], none) (some (.obj 9)) (sF) (by decide +kernel)
/-- Without a message there is an empty one. -/
theorem assertSequenceEqual_wrong2 : ¬AssertSequenceEqualL (fun a => (fun (a : (T × V × V × Option V)) m => sequenceEqual a.1 a.2.1 a.2.2.1 (dflt a.2.2.2 .none) m) a.1 (dflt a.2 (.str []))) := assertSequenceEqual_wrong (C1, V.list [.int 1, .int 2], V.list [.int 1, .int 3, .int 4], none) none (sF) (by decide +kernel)
/-- The failure is not told. -/
theorem assertSequenceEqual_wrong3 : ¬AssertSequenceEqualL (fun a => quiet ((fun (a : (T × V × V × Option V)) m => sequenceEqual a.1 a.2.1 a.2.2.1 (dflt a.2.2.2 .none) m) a.1 (dflt a.2 .none))) := assertSequenceEqual_wrong (C1, V.list [.int 1, .int 2], V.list [.int 1, .int 3, .int 4], none) none (sF) (by decide +kernel)
/-- A seq_type of list is the default. -/
theorem assertSequenceEqual_wrong4 : ¬AssertSequenceEqualL (fun a => sequenceEqual a.1.1 a.1.2.1 a.1.2.2.1 (dflt a.1.2.2.2 (cls "list")) (dflt a.2 .none)) := assertSequenceEqual_wrong (C1, V.list [.int 1, .int 2], V.list [.int 1, .int 3, .int 4], none) none (sF) (by decide +kernel)
/-- The types of the two are not looked at. -/
theorem assertSequenceEqual_wrong5 : ¬AssertSequenceEqualL (fun a => sequenceEqual a.1.1 a.1.2.1 a.1.2.2.1 .none (dflt a.2 .none)) := assertSequenceEqual_wrong (C1, V.list [], V.list [], some (.obj 5)) none (byR [("isinstance", no), ("safe_repr", .ok (st "r")), ("()", ax AS)] [("__name__", .ok (st "list"))]) (by decide +kernel)
/-- Two sequences with the same members but of two types are not equal. -/
theorem assertSequenceEqual_wrong6 : ¬AssertSequenceEqualL (fun a => seqMain a.1.2.1 a.1.2.2.1 (dflt a.2 .none) true (cs "sequence")) := assertSequenceEqual_wrong (C1, V.list [.int 1], V.list [.int 1], none) none (tell [no, .ok (V.list [st "x", st "y"]), o 1, o 2, .ok (st "d"), .ok (st "e"), .ok (V.list []), o 8]) (by decide +kernel)
/-- Two that are equal are good, also without a length. -/
theorem assertSequenceEqual_wrong7 : ¬AssertSequenceEqualL (fun a => do if (← truthM (← eqM a.1.2.1 a.1.2.2.1)) = true then return .none else sequenceEqual a.1.1 a.1.2.1 a.1.2.2.1 (dflt a.1.2.2.2 .none) (dflt a.2 .none)) := assertSequenceEqual_wrong (C1, .none, .none, none) none (sF) (by decide +kernel)
/-- The elements that are too many are not told. -/
theorem assertSequenceEqual_wrong8 : ¬AssertSequenceEqualL (fun a => altered (fun c => match c.args with | [.str t, d] => if c.fn = cs "self._truncateMessage" then { c with args := [.str (cs "s"), d] } else c | _ => c) (sequenceEqual a.1.1 a.1.2.1 a.1.2.2.1 (dflt a.1.2.2.2 .none) (dflt a.2 .none))) := assertSequenceEqual_wrong (C1, V.list [.int 1, .int 2], V.list [.int 1, .int 3, .int 4], none) none (sF) (by decide +kernel)
/-- A NotImplementedError of an element goes on. -/
theorem assertSequenceEqual_wrong9 : ¬AssertSequenceEqualL (fun a => seqNarrow a.1.2.1 a.1.2.2.1 (dflt a.2 .none)) := assertSequenceEqual_wrong (C1, .obj 1, .obj 2, none) none (by_ [("len", .ok (.int 1)), ("==", no), ("[]", .error NI), ("_common_shorten_repr", .ok (V.list [st "x", st "y"])), ("pprint.pformat", .ok (st "p")), ("difflib.ndiff", .ok (V.list []))]) (by decide +kernel)

/-! ### assertListEqual -/
def AssertListEqualL (p : (V × V) × Option V → M V) : Prop := Obeys (OptMsg fun a m => OfKindAt "list" a.1 a.2 m) p
theorem assertListEqual_iffs : ∀ (a : (V × V)) m w s y, (fun (a : (V × V)) m => OfKindAt "list" a.1 a.2 m) a m w s y ↔ y = (fun (a : (V × V)) m => listEqual a.1 a.2 m) a m w s := fun _ _ _ _ _ => ofKind_iff
theorem assertListEqual_law : AssertListEqualL fun a => (fun (a : (V × V)) m => listEqual a.1 a.2 m) a.1 (dflt a.2 .none) := optMsg_law assertListEqual_iffs
theorem assertListEqual_wrong {p} (a m w) (d : look [] (p (a, m) w (have_ [])) ≠ look [] ((fun (a : (V × V)) m => listEqual a.1 a.2 m) a (dflt m .none) w (have_ []))) : ¬AssertListEqualL p := optMsg_wrong assertListEqual_iffs a m w _ d
/-- The message of the user is not looked at. -/
theorem assertListEqual_wrong1 : ¬AssertListEqualL (fun a => (fun (a : (V × V)) m => listEqual a.1 a.2 m) a.1 .none) := assertListEqual_wrong (.obj 1, .obj 2) (some (.obj 9)) (by_ [("self.assertSequenceEqual", .error AS)]) (by decide +kernel)
/-- Without a message there is an empty one. -/
theorem assertListEqual_wrong2 : ¬AssertListEqualL (fun a => (fun (a : (V × V)) m => listEqual a.1 a.2 m) a.1 (dflt a.2 (.str []))) := assertListEqual_wrong (.obj 1, .obj 2) none (by_ [("self.assertSequenceEqual", .error AS)]) (by decide +kernel)
/-- The failure is not told. -/
theorem assertListEqual_wrong3 : ¬AssertListEqualL (fun a => quiet ((fun (a : (V × V)) m => listEqual a.1 a.2 m) a.1 (dflt a.2 .none))) := assertListEqual_wrong (.obj 1, .obj 2) none (by_ [("self.assertSequenceEqual", .error AS)]) (by decide +kernel)
/-- It is the other of the two. -/
theorem assertListEqual_wrong4 : ¬AssertListEqualL (fun a => ofKind "tuple" a.1.1 a.1.2 (dflt a.2 .none)) := assertListEqual_wrong (.obj 1, .obj 2) none (by_ [("self.assertSequenceEqual", .error AS)]) (by decide +kernel)
/-- There is no seq_type. -/
theorem assertListEqual_wrong5 : ¬AssertListEqualL (fun a => do let _ ← call "self.assertSequenceEqual" [a.1.1, a.1.2, dflt a.2 .none]; return .none) := assertListEqual_wrong (.obj 1, .obj 2) none (by_ [("self.assertSequenceEqual", .error AS)]) (by decide +kernel)
/-- The two are turned round. -/
theorem assertListEqual_wrong6 : ¬AssertListEqualL (fun a => listEqual a.1.2 a.1.1 (dflt a.2 .none)) := assertListEqual_wrong (.obj 1, .obj 2) none (by_ [("self.assertSequenceEqual", .error AS)]) (by decide +kernel)

/-! ### assertTupleEqual -/
def AssertTupleEqualL (p : (V × V) × Option V → M V) : Prop := Obeys (OptMsg fun a m => OfKindAt "tuple" a.1 a.2 m) p
theorem assertTupleEqual_iffs : ∀ (a : (V × V)) m w s y, (fun (a : (V × V)) m => OfKindAt "tuple" a.1 a.2 m) a m w s y ↔ y = (fun (a : (V × V)) m => tupleEqual a.1 a.2 m) a m w s := fun _ _ _ _ _ => ofKind_iff
theorem assertTupleEqual_law : AssertTupleEqualL fun a => (fun (a : (V × V)) m => tupleEqual a.1 a.2 m) a.1 (dflt a.2 .none) := optMsg_law assertTupleEqual_iffs
theorem assertTupleEqual_wrong {p} (a m w) (d : look [] (p (a, m) w (have_ [])) ≠ look [] ((fun (a : (V × V)) m => tupleEqual a.1 a.2 m) a (dflt m .none) w (have_ []))) : ¬AssertTupleEqualL p := optMsg_wrong assertTupleEqual_iffs a m w _ d
/-- The message of the user is not looked at. -/
theorem assertTupleEqual_wrong1 : ¬AssertTupleEqualL (fun a => (fun (a : (V × V)) m => tupleEqual a.1 a.2 m) a.1 .none) := assertTupleEqual_wrong (.obj 1, .obj 2) (some (.obj 9)) (by_ [("self.assertSequenceEqual", .error AS)]) (by decide +kernel)
/-- Without a message there is an empty one. -/
theorem assertTupleEqual_wrong2 : ¬AssertTupleEqualL (fun a => (fun (a : (V × V)) m => tupleEqual a.1 a.2 m) a.1 (dflt a.2 (.str []))) := assertTupleEqual_wrong (.obj 1, .obj 2) none (by_ [("self.assertSequenceEqual", .error AS)]) (by decide +kernel)
/-- The failure is not told. -/
theorem assertTupleEqual_wrong3 : ¬AssertTupleEqualL (fun a => quiet ((fun (a : (V × V)) m => tupleEqual a.1 a.2 m) a.1 (dflt a.2 .none))) := assertTupleEqual_wrong (.obj 1, .obj 2) none (by_ [("self.assertSequenceEqual", .error AS)]) (by decide +kernel)
/-- It is the other of the two. -/
theorem assertTupleEqual_wrong4 : ¬AssertTupleEqualL (fun a => ofKind "list" a.1.1 a.1.2 (dflt a.2 .none)) := assertTupleEqual_wrong (.obj 1, .obj 2) none (by_ [("self.assertSequenceEqual", .error AS)]) (by decide +kernel)
/-- There is no seq_type. -/
theorem assertTupleEqual_wrong5 : ¬AssertTupleEqualL (fun a => do let _ ← call "self.assertSequenceEqual" [a.1.1, a.1.2, dflt a.2 .none]; return .none) := assertTupleEqual_wrong (.obj 1, .obj 2) none (by_ [("self.assertSequenceEqual", .error AS)]) (by decide +kernel)
/-- The two are turned round. -/
theorem assertTupleEqual_wrong6 : ¬AssertTupleEqualL (fun a => tupleEqual a.1.2 a.1.1 (dflt a.2 .none)) := assertTupleEqual_wrong (.obj 1, .obj 2) none (by_ [("self.assertSequenceEqual", .error AS)]) (by decide +kernel)

/-! ### assertSetEqual -/
def AssertSetEqualL (p : (V × V) × Option V → M V) : Prop := Obeys (OptMsg fun a m => SetEqualAt a.1 a.2 m) p
theorem assertSetEqual_iffs : ∀ (a : (V × V)) m w s y, (fun (a : (V × V)) m => SetEqualAt a.1 a.2 m) a m w s y ↔ y = (fun (a : (V × V)) m => setEqual a.1 a.2 m) a m w s := fun _ _ _ _ _ => setEqual_iff
theorem assertSetEqual_law : AssertSetEqualL fun a => (fun (a : (V × V)) m => setEqual a.1 a.2 m) a.1 (dflt a.2 .none) := optMsg_law assertSetEqual_iffs
theorem assertSetEqual_wrong {p} (a m w) (d : look [] (p (a, m) w (have_ [])) ≠ look [] ((fun (a : (V × V)) m => setEqual a.1 a.2 m) a (dflt m .none) w (have_ []))) : ¬AssertSetEqualL p := optMsg_wrong assertSetEqual_iffs a m w _ d
/-- The message of the user is not looked at. -/
theorem assertSetEqual_wrong1 : ¬AssertSetEqualL (fun a => (fun (a : (V × V)) m => setEqual a.1 a.2 m) a.1 .none) := assertSetEqual_wrong (.obj 1, .obj 2) (some (.obj 9)) (setW [.int 1] [.int 2]) (by decide +kernel)
/-- Without a message there is an empty one. -/
theorem assertSetEqual_wrong2 : ¬AssertSetEqualL (fun a => (fun (a : (V × V)) m => setEqual a.1 a.2 m) a.1 (dflt a.2 (.str []))) := assertSetEqual_wrong (.obj 1, .obj 2) none (setW [.int 1] [.int 2]) (by decide +kernel)
/-- The failure is not told. -/
theorem assertSetEqual_wrong3 : ¬AssertSetEqualL (fun a => quiet ((fun (a : (V × V)) m => setEqual a.1 a.2 m) a.1 (dflt a.2 .none))) := assertSetEqual_wrong (.obj 1, .obj 2) none (setW [.int 1] [.int 2]) (by decide +kernel)
/-- Only what the second set has not is looked for. -/
theorem assertSetEqual_wrong4 : ¬AssertSetEqualL (fun a => do let d ← diffOf a.1.1 a.1.2 "first"; let l ← sideM d "difference1" "Items in the first set but not the second:"; if l = [] then return .none else failWith (dflt a.2 .none) (joinT (cs "\n") l)) := assertSetEqual_wrong (.obj 1, .obj 2) none (setW [] [.int 2]) (by decide +kernel)
/-- The titles are turned round. -/
theorem assertSetEqual_wrong5 : ¬AssertSetEqualL (fun a => do let d ← diffOf a.1.1 a.1.2 "first"; let e ← diffOf a.1.2 a.1.1 "second"; let l ← sideM d "difference1" "Items in the second set but not the first:"; let r ← sideM e "difference2" "Items in the first set but not the second:"; if l ++ r = [] then return .none else failWith (dflt a.2 .none) (joinT (cs "\n") (l ++ r))) := assertSetEqual_wrong (.obj 1, .obj 2) none (setW [.int 1] []) (by decide +kernel)
/-- An AttributeError goes on. -/
theorem assertSetEqual_wrong6 : ¬AssertSetEqualL (fun a => do let _ ← callV (← readP a.1.1 "difference") [a.1.2]; setEqual a.1.1 a.1.2 (dflt a.2 .none)) := assertSetEqual_wrong (.int 1, .obj 2) none (by_ [("self.fail", .error AS)]) (by decide +kernel)
/-- The two texts of the errors are one. -/
theorem assertSetEqual_wrong7 : ¬AssertSetEqualL (fun a => altered (fun c => match c.args with | [.str t] => { c with args := [.str (if t.take 5 = cs "first" then cs "invalid type when attempting set difference: " ++ t.drop 48 else t)] } | _ => c) (setEqual a.1.1 a.1.2 (dflt a.2 .none))) := assertSetEqual_wrong (.int 1, .obj 2) none (by_ [("self.fail", .error AS)]) (by decide +kernel)

/-! ### assertDictEqual -/
def AssertDictEqualL (p : (V × V) × Option V → M V) : Prop := Obeys (OptMsg fun a m => DictEqualAt a.1 a.2 m) p
theorem assertDictEqual_iffs : ∀ (a : (V × V)) m w s y, (fun (a : (V × V)) m => DictEqualAt a.1 a.2 m) a m w s y ↔ y = (fun (a : (V × V)) m => dictEqual a.1 a.2 m) a m w s := fun _ _ _ _ _ => dictEqual_iff
theorem assertDictEqual_law : AssertDictEqualL fun a => (fun (a : (V × V)) m => dictEqual a.1 a.2 m) a.1 (dflt a.2 .none) := optMsg_law assertDictEqual_iffs
theorem assertDictEqual_wrong {p} (a m w) (d : look [] (p (a, m) w (have_ [])) ≠ look [] ((fun (a : (V × V)) m => dictEqual a.1 a.2 m) a (dflt m .none) w (have_ []))) : ¬AssertDictEqualL p := optMsg_wrong assertDictEqual_iffs a m w _ d
/-- The message of the user is not looked at. -/
theorem assertDictEqual_wrong1 : ¬AssertDictEqualL (fun a => (fun (a : (V × V)) m => dictEqual a.1 a.2 m) a.1 .none) := assertDictEqual_wrong (.int 1, .int 2) (some (.obj 9)) (sF) (by decide +kernel)
/-- Without a message there is an empty one. -/
theorem assertDictEqual_wrong2 : ¬AssertDictEqualL (fun a => (fun (a : (V × V)) m => dictEqual a.1 a.2 m) a.1 (dflt a.2 (.str []))) := assertDictEqual_wrong (.int 1, .int 2) none (sF) (by decide +kernel)
/-- The failure is not told. -/
theorem assertDictEqual_wrong3 : ¬AssertDictEqualL (fun a => quiet ((fun (a : (V × V)) m => dictEqual a.1 a.2 m) a.1 (dflt a.2 .none))) := assertDictEqual_wrong (.int 1, .int 2) none (sF) (by decide +kernel)
/-- The second is not looked at. -/
theorem assertDictEqual_wrong4 : ¬AssertDictEqualL (fun a => do let _ ← call "self.assertIsInstance" [a.1.1, cls "dict", st "First argument is not a dictionary"]; if (← truthM (← neM a.1.1 a.1.2)) = true then do let t ← shortened a.1.1 a.1.2; cutFail (dflt a.2 .none) t (← prettyDiff a.1.1 a.1.2) else return .none) := assertDictEqual_wrong (.int 1, .int 2) none (sF) (by decide +kernel)
/-- There is no diff. -/
theorem assertDictEqual_wrong5 : ¬AssertDictEqualL (fun a => do let _ ← call "self.assertIsInstance" [a.1.1, cls "dict", st "First argument is not a dictionary"]; let _ ← call "self.assertIsInstance" [a.1.2, cls "dict", st "Second argument is not a dictionary"]; if (← truthM (← neM a.1.1 a.1.2)) = true then do let t ← shortened a.1.1 a.1.2; failWith (dflt a.2 .none) t else return .none) := assertDictEqual_wrong (.int 1, .int 2) none (sF) (by decide +kernel)
/-- It asks `not a == b`. -/
theorem assertDictEqual_wrong6 : ¬AssertDictEqualL (fun a => do let _ ← call "self.assertIsInstance" [a.1.1, cls "dict", st "First argument is not a dictionary"]; let _ ← call "self.assertIsInstance" [a.1.2, cls "dict", st "Second argument is not a dictionary"]; if (← truthM (← eqM a.1.1 a.1.2)) = false then do let t ← shortened a.1.1 a.1.2; cutFail (dflt a.2 .none) t (← prettyDiff a.1.1 a.1.2) else return .none) := assertDictEqual_wrong (.obj 1, .obj 2) none (sF) (by decide +kernel)

/-! ### assertCountEqual -/
def AssertCountEqualL (p : (V × V) × Option V → M V) : Prop := Obeys (OptMsg fun a m => CountEqualAt a.1 a.2 m) p
theorem assertCountEqual_iffs : ∀ (a : (V × V)) m w s y, (fun (a : (V × V)) m => CountEqualAt a.1 a.2 m) a m w s y ↔ y = (fun (a : (V × V)) m => countEqual a.1 a.2 m) a m w s := fun _ _ _ _ _ => countEqual_iff
theorem assertCountEqual_law : AssertCountEqualL fun a => (fun (a : (V × V)) m => countEqual a.1 a.2 m) a.1 (dflt a.2 .none) := optMsg_law assertCountEqual_iffs
theorem assertCountEqual_wrong {p} (a m w) (d : look [] (p (a, m) w (have_ [])) ≠ look [] ((fun (a : (V × V)) m => countEqual a.1 a.2 m) a (dflt m .none) w (have_ []))) : ¬AssertCountEqualL p := optMsg_wrong assertCountEqual_iffs a m w _ d
/-- The message of the user is not looked at. -/
theorem assertCountEqual_wrong1 : ¬AssertCountEqualL (fun a => (fun (a : (V × V)) m => countEqual a.1 a.2 m) a.1 .none) := assertCountEqual_wrong (.obj 1, .obj 2) (some (.obj 9)) (by_ [("list", o 3), ("collections.Counter", o 4), ("==", no), ("_count_diff_hashable", .ok (V.list [V.list [.int 1, .int 2, .str (cs "a")]])), ("_count_diff_all_purpose", .ok (V.list [V.list [.int 1, .int 0, .str (cs "b")]])), ("self._formatMessage", o 8), ("self.fail", .error AS)]) (by decide +kernel)
/-- Without a message there is an empty one. -/
theorem assertCountEqual_wrong2 : ¬AssertCountEqualL (fun a => (fun (a : (V × V)) m => countEqual a.1 a.2 m) a.1 (dflt a.2 (.str []))) := assertCountEqual_wrong (.obj 1, .obj 2) none (by_ [("list", o 3), ("collections.Counter", o 4), ("==", no), ("_count_diff_hashable", .ok (V.list [V.list [.int 1, .int 2, .str (cs "a")]])), ("_count_diff_all_purpose", .ok (V.list [V.list [.int 1, .int 0, .str (cs "b")]])), ("self._formatMessage", o 8), ("self.fail", .error AS)]) (by decide +kernel)
/-- The failure is not told. -/
theorem assertCountEqual_wrong3 : ¬AssertCountEqualL (fun a => quiet ((fun (a : (V × V)) m => countEqual a.1 a.2 m) a.1 (dflt a.2 .none))) := assertCountEqual_wrong (.obj 1, .obj 2) none (by_ [("list", o 3), ("collections.Counter", o 4), ("==", no), ("_count_diff_hashable", .ok (V.list [V.list [.int 1, .int 2, .str (cs "a")]])), ("_count_diff_all_purpose", .ok (V.list [V.list [.int 1, .int 0, .str (cs "b")]])), ("self._formatMessage", o 8), ("self.fail", .error AS)]) (by decide +kernel)
/-- The order counts. -/
theorem assertCountEqual_wrong4 : ¬AssertCountEqualL (fun a => do let f ← call "list" [a.1.1]; let g ← call "list" [a.1.2]; if (← truthM (← eqM f g)) = true then return .none else do countFail (dflt a.2 .none) (← call "_count_diff_hashable" [f, g])) := assertCountEqual_wrong (.obj 1, .obj 2) none (by_ [("list", o 3), ("collections.Counter", o 4), ("==", no), ("_count_diff_hashable", .ok (V.list [V.list [.int 1, .int 2, .str (cs "a")]])), ("_count_diff_all_purpose", .ok (V.list [V.list [.int 1, .int 0, .str (cs "b")]])), ("self._formatMessage", o 8), ("self.fail", .error AS)]) (by decide +kernel)
/-- Members without a hash are a TypeError. -/
theorem assertCountEqual_wrong5 : ¬AssertCountEqualL (fun a => do let f ← call "list" [a.1.1]; let g ← call "list" [a.1.2]; let _ ← call "collections.Counter" [f]; let _ ← call "collections.Counter" [g]; countEqual a.1.1 a.1.2 (dflt a.2 .none)) := assertCountEqual_wrong (.obj 1, .obj 2) none (by_ [("list", o 3), ("collections.Counter", .error TE), ("==", no), ("_count_diff_hashable", .ok (V.list [V.list [.int 1, .int 2, .str (cs "a")]])), ("_count_diff_all_purpose", .ok (V.list [V.list [.int 1, .int 0, .str (cs "b")]])), ("self._formatMessage", o 8), ("self.fail", .error AS)]) (by decide +kernel)
/-- The two numbers of a line are turned round. -/
theorem assertCountEqual_wrong6 : ¬AssertCountEqualL (fun a => do let f ← call "list" [a.1.1]; let g ← call "list" [a.1.2]; let x ← call "collections.Counter" [f]; let z ← call "collections.Counter" [g]; if (← truthM (← eqM x z)) = true then return .none else do match (← call "_count_diff_hashable" [f, g]) with | .cons (.cons m (.cons n r)) .nil => countFail (dflt a.2 .none) (V.list [.cons n (.cons m r)]) | d => countFail (dflt a.2 .none) d) := assertCountEqual_wrong (.obj 1, .obj 2) none (by_ [("list", o 3), ("collections.Counter", o 4), ("==", no), ("_count_diff_hashable", .ok (V.list [V.list [.int 1, .int 2, .str (cs "a")]])), ("_count_diff_all_purpose", .ok (V.list [V.list [.int 1, .int 0, .str (cs "b")]])), ("self._formatMessage", o 8), ("self.fail", .error AS)]) (by decide +kernel)

/-! ### assertMultiLineEqual -/
def AssertMultiLineEqualL (p : (T × T × T) × Option V → M V) : Prop := Obeys (OptMsg fun a m => MultiLineEqualAt a.1 a.2.1 a.2.2 m) p
theorem assertMultiLineEqual_iffs : ∀ (a : (T × T × T)) m w s y, (fun (a : (T × T × T)) m => MultiLineEqualAt a.1 a.2.1 a.2.2 m) a m w s y ↔ y = (fun (a : (T × T × T)) m => multiLineEqual a.1 a.2.1 a.2.2 m) a m w s := fun _ _ _ _ _ => multiLineEqual_iff
theorem assertMultiLineEqual_law : AssertMultiLineEqualL fun a => (fun (a : (T × T × T)) m => multiLineEqual a.1 a.2.1 a.2.2 m) a.1 (dflt a.2 .none) := optMsg_law assertMultiLineEqual_iffs
theorem assertMultiLineEqual_wrong {p} (a m w) (d : look [] (p (a, m) w (have_ [("self._diffThreshold", .int 5)])) ≠ look [] ((fun (a : (T × T × T)) m => multiLineEqual a.1 a.2.1 a.2.2 m) a (dflt m .none) w (have_ [("self._diffThreshold", .int 5)]))) : ¬AssertMultiLineEqualL p := optMsg_wrong assertMultiLineEqual_iffs a m w _ d
/-- The message of the user is not looked at. -/
theorem assertMultiLineEqual_wrong1 : ¬AssertMultiLineEqualL (fun a => (fun (a : (T × T × T)) m => multiLineEqual a.1 a.2.1 a.2.2 m) a.1 .none) := assertMultiLineEqual_wrong (C1, cs "a", cs "b\n") (some (.obj 9)) (sF) (by decide +kernel)
/-- Without a message there is an empty one. -/
theorem assertMultiLineEqual_wrong2 : ¬AssertMultiLineEqualL (fun a => (fun (a : (T × T × T)) m => multiLineEqual a.1 a.2.1 a.2.2 m) a.1 (dflt a.2 (.str []))) := assertMultiLineEqual_wrong (C1, cs "a", cs "b\n") none (sF) (by decide +kernel)
/-- The failure is not told. -/
theorem assertMultiLineEqual_wrong3 : ¬AssertMultiLineEqualL (fun a => quiet ((fun (a : (T × T × T)) m => multiLineEqual a.1 a.2.1 a.2.2 m) a.1 (dflt a.2 .none))) := assertMultiLineEqual_wrong (C1, cs "a", cs "b\n") none (sF) (by decide +kernel)
/-- No line feed is added. -/
theorem assertMultiLineEqual_wrong4 : ¬AssertMultiLineEqualL (fun a => do let _ ← call "self.assertIsInstance" [.str a.1.2.1, cls "str", st "First argument is not a string"]; let _ ← call "self.assertIsInstance" [.str a.1.2.2, cls "str", st "Second argument is not a string"]; if a.1.2.1 = a.1.2.2 then return .none else do let t ← shortened (.str a.1.2.1) (.str a.1.2.2); let d ← textsM (← call "difflib.ndiff" [linesV (a.1.2.1), linesV (a.1.2.2)]); cutFail (dflt a.2 .none) t (cs "\n" ++ d.flatten)) := assertMultiLineEqual_wrong (C1, cs "a", cs "b\n") none (sF) (by decide +kernel)
/-- An empty text gets a line feed too. -/
theorem assertMultiLineEqual_wrong5 : ¬AssertMultiLineEqualL (fun a => do let _ ← call "self.assertIsInstance" [.str a.1.2.1, cls "str", st "First argument is not a string"]; let _ ← call "self.assertIsInstance" [.str a.1.2.2, cls "str", st "Second argument is not a string"]; if a.1.2.1 = a.1.2.2 then return .none else do let t ← shortened (.str a.1.2.1) (.str a.1.2.2); let d ← textsM (← call "difflib.ndiff" [linesV (a.1.2.1 ++ [10]), linesV (a.1.2.2 ++ [10])]); cutFail (dflt a.2 .none) t (cs "\n" ++ d.flatten)) := assertMultiLineEqual_wrong (C1, [], cs "b") none (sF) (by decide +kernel)
/-- The threshold is not looked at. -/
theorem assertMultiLineEqual_wrong6 : ¬AssertMultiLineEqualL (fun a => do let _ ← call "self.assertIsInstance" [.str a.1.2.1, cls "str", st "First argument is not a string"]; let _ ← call "self.assertIsInstance" [.str a.1.2.2, cls "str", st "Second argument is not a string"]; if a.1.2.1 = a.1.2.2 then return .none else do let t ← shortened (.str a.1.2.1) (.str a.1.2.2); let d ← textsM (← call "difflib.ndiff" [linesV ((presplit a.1.2.1 a.1.2.2).1), linesV ((presplit a.1.2.1 a.1.2.2).2)]); cutFail (dflt a.2 .none) t (cs "\n" ++ d.flatten)) := assertMultiLineEqual_wrong (C1, cs "abcdef", cs "b") none (sF) (by decide +kernel)
/-- A text as long as the threshold is too long. -/
theorem assertMultiLineEqual_wrong7 : ¬AssertMultiLineEqualL (fun a => do let _ ← call "self.assertIsInstance" [.str a.1.2.1, cls "str", st "First argument is not a string"]; let _ ← call "self.assertIsInstance" [.str a.1.2.2, cls "str", st "Second argument is not a string"]; if a.1.2.1 = a.1.2.2 then return .none else do if a.1.2.1.length = 5 then do let _ ← call "self._baseAssertEqual" [.str a.1.2.1, .str a.1.2.2, dflt a.2 .none]; let t ← shortened (.str a.1.2.1) (.str a.1.2.2); let d ← textsM (← call "difflib.ndiff" [linesV ((presplit a.1.2.1 a.1.2.2).1), linesV ((presplit a.1.2.1 a.1.2.2).2)]); cutFail (dflt a.2 .none) t (cs "\n" ++ d.flatten) else do let t ← shortened (.str a.1.2.1) (.str a.1.2.2); let d ← textsM (← call "difflib.ndiff" [linesV ((presplit a.1.2.1 a.1.2.2).1), linesV ((presplit a.1.2.1 a.1.2.2).2)]); cutFail (dflt a.2 .none) t (cs "\n" ++ d.flatten)) := assertMultiLineEqual_wrong (C1, cs "abcde", cs "b") none (sF) (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Ut

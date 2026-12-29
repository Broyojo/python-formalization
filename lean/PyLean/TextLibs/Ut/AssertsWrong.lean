import PyLean.TextLibs.Ut.RaisesWrong
import PyLean.TextLibs.Ut.Asserts2

/-! The laws of Ut/Asserts.lean and Ut/Asserts2.lean, and wrong functions that do not have them -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- msg may be left out, and is None then. -/
def OptMsg {α : Type} (At : α → V → World → S → R V → Prop) : α × Option V → World → S → R V → Prop := fun a w s y => ∀ v, Arg a.2 .none v → At a.1 v w s y
theorem optMsg_iff {α : Type} {At : α → V → World → S → R V → Prop} {f : α → V → M V} (h : ∀ a m w s y, At a m w s y ↔ y = f a m w s) : ∀ a w s y, OptMsg At a w s y ↔ y = f a.1 (dflt a.2 .none) w s := fun a w s _ => given (f := fun v => f a.1 v w s) fun _ => h _ _ _ _ _
theorem optMsg_law {α : Type} {At : α → V → World → S → R V → Prop} {f : α → V → M V} (h : ∀ a m w s y, At a m w s y ↔ y = f a m w s) : Obeys (OptMsg At) (fun a => f a.1 (dflt a.2 .none)) := obeys (optMsg_iff h)
theorem optMsg_wrong {α : Type} {At : α → V → World → S → R V → Prop} {f : α → V → M V} (h : ∀ a m w s y, At a m w s y ↔ y = f a m w s) {p : α × Option V → M V} (a m w s) (d : look [] (p (a, m) w s) ≠ look [] (f a (dflt m .none) w s)) : ¬Obeys (OptMsg At) p :=
  not_obeys (f := fun a : α × Option V => f a.1 (dflt a.2 .none)) (optMsg_iff h) [] (a, m) w s d
/-- A world where a value is told as r and self.fail raises -/
def aF : World := by_ [("safe_repr", .ok (st "r")), ("_common_shorten_repr", .ok (V.list [st "x", st "y"])), ("self._formatMessage", o 8), ("self.fail", .error AS), ("()", ax AS), ("repr", .ok (st "q"))]
/-- A world with a function for the two values, which raises -/
def aE : World := by_ [("self._getAssertEqualityFunc", o 3), ("()", .error AS)]

/-! ### assertFalse -/
def AssertFalseL (p : (T × V) × Option V → M V) : Prop := Obeys (OptMsg fun a m => TruthLikeAt false " is not false" a.1 a.2 m) p
theorem assertFalse_iffs : ∀ (a : (T × V)) m w s y, (fun (a : (T × V)) m => TruthLikeAt false " is not false" a.1 a.2 m) a m w s y ↔ y = (fun (a : (T × V)) m => assertFalseU a.1 a.2 m) a m w s := fun _ _ _ _ _ => truthLike_iff
theorem assertFalse_law : AssertFalseL fun a => (fun (a : (T × V)) m => assertFalseU a.1 a.2 m) a.1 (dflt a.2 .none) := optMsg_law assertFalse_iffs
theorem assertFalse_wrong {p} (a m w) (d : look [] (p (a, m) w (have_ [("self.failureException", .obj 7)])) ≠ look [] ((fun (a : (T × V)) m => assertFalseU a.1 a.2 m) a (dflt m .none) w (have_ [("self.failureException", .obj 7)]))) : ¬AssertFalseL p := optMsg_wrong assertFalse_iffs a m w _ d
/-- The message of the user is not looked at. -/
theorem assertFalse_wrong1 : ¬AssertFalseL (fun a => (fun (a : (T × V)) m => assertFalseU a.1 a.2 m) a.1 .none) := assertFalse_wrong (C1, .int 5) (some (.obj 9)) (aF) (by decide +kernel)
/-- Without a message there is an empty one. -/
theorem assertFalse_wrong2 : ¬AssertFalseL (fun a => (fun (a : (T × V)) m => assertFalseU a.1 a.2 m) a.1 (dflt a.2 (.str []))) := assertFalse_wrong (C1, .int 5) none (aF) (by decide +kernel)
/-- The failure is not told. -/
theorem assertFalse_wrong3 : ¬AssertFalseL (fun a => quiet ((fun (a : (T × V)) m => assertFalseU a.1 a.2 m) a.1 (dflt a.2 .none))) := assertFalse_wrong (C1, .int 5) none (aF) (by decide +kernel)
/-- It is assertTrue. -/
theorem assertFalse_wrong4 : ¬AssertFalseL (fun a => assertTrueU a.1.1 a.1.2 (dflt a.2 .none)) := assertFalse_wrong (C1, .int 5) none (aF) (by decide +kernel)
/-- Only the bool itself is good. -/
theorem assertFalse_wrong5 : ¬AssertFalseL (fun a => if a.1.2 = .bool false then return .none else raiseWith a.1.1 (dflt a.2 .none) (cs "r is not false")) := assertFalse_wrong (C1, .none) none (aF) (by decide +kernel)
/-- self.fail is called. -/
theorem assertFalse_wrong6 : ¬AssertFalseL (fun a => do if (← truthM a.1.2) = false then return .none else failWith (dflt a.2 .none) ((← safe a.1.2) ++ cs " is not false")) := assertFalse_wrong (C1, .int 5) none (aF) (by decide +kernel)

/-! ### assertTrue -/
def AssertTrueL (p : (T × V) × Option V → M V) : Prop := Obeys (OptMsg fun a m => TruthLikeAt true " is not true" a.1 a.2 m) p
theorem assertTrue_iffs : ∀ (a : (T × V)) m w s y, (fun (a : (T × V)) m => TruthLikeAt true " is not true" a.1 a.2 m) a m w s y ↔ y = (fun (a : (T × V)) m => assertTrueU a.1 a.2 m) a m w s := fun _ _ _ _ _ => truthLike_iff
theorem assertTrue_law : AssertTrueL fun a => (fun (a : (T × V)) m => assertTrueU a.1 a.2 m) a.1 (dflt a.2 .none) := optMsg_law assertTrue_iffs
theorem assertTrue_wrong {p} (a m w) (d : look [] (p (a, m) w (have_ [("self.failureException", .obj 7)])) ≠ look [] ((fun (a : (T × V)) m => assertTrueU a.1 a.2 m) a (dflt m .none) w (have_ [("self.failureException", .obj 7)]))) : ¬AssertTrueL p := optMsg_wrong assertTrue_iffs a m w _ d
/-- The message of the user is not looked at. -/
theorem assertTrue_wrong1 : ¬AssertTrueL (fun a => (fun (a : (T × V)) m => assertTrueU a.1 a.2 m) a.1 .none) := assertTrue_wrong (C1, .str []) (some (.obj 9)) (aF) (by decide +kernel)
/-- Without a message there is an empty one. -/
theorem assertTrue_wrong2 : ¬AssertTrueL (fun a => (fun (a : (T × V)) m => assertTrueU a.1 a.2 m) a.1 (dflt a.2 (.str []))) := assertTrue_wrong (C1, .str []) none (aF) (by decide +kernel)
/-- The failure is not told. -/
theorem assertTrue_wrong3 : ¬AssertTrueL (fun a => quiet ((fun (a : (T × V)) m => assertTrueU a.1 a.2 m) a.1 (dflt a.2 .none))) := assertTrue_wrong (C1, .str []) none (aF) (by decide +kernel)
/-- It is assertFalse. -/
theorem assertTrue_wrong4 : ¬AssertTrueL (fun a => assertFalseU a.1.1 a.1.2 (dflt a.2 .none)) := assertTrue_wrong (C1, .str []) none (aF) (by decide +kernel)
/-- Only the bool itself is good. -/
theorem assertTrue_wrong5 : ¬AssertTrueL (fun a => if a.1.2 = .bool true then return .none else raiseWith a.1.1 (dflt a.2 .none) (cs "r is not true")) := assertTrue_wrong (C1, .int 5) none (aF) (by decide +kernel)
/-- self.fail is called. -/
theorem assertTrue_wrong6 : ¬AssertTrueL (fun a => do if (← truthM a.1.2) = true then return .none else failWith (dflt a.2 .none) ((← safe a.1.2) ++ cs " is not true")) := assertTrue_wrong (C1, .str []) none (aF) (by decide +kernel)

/-! ### formatMessage -/
def FormatMessageL (p : (T × V × V) → M V) : Prop := Obeys (fun a => FormatMessageAt a.1 a.2.1 a.2.2) p
theorem formatMessage_law : FormatMessageL fun a => formatMessage a.1 a.2.1 a.2.2 := obeys fun _ _ _ _ => formatMessage_iff
theorem formatMessage_wrong {p} (a w) (d : look [] (p a w (have_ [("self.longMessage", .bool true)])) ≠ look [] ((fun a : (T × V × V) => formatMessage a.1 a.2.1 a.2.2) a w (have_ [("self.longMessage", .bool true)]))) : ¬FormatMessageL p := not_obeys (At := fun a : (T × V × V) => FormatMessageAt a.1 a.2.1 a.2.2) (f := fun a : (T × V × V) => formatMessage a.1 a.2.1 a.2.2) (fun _ _ _ _ => formatMessage_iff) [] a w _ d
/-- An empty message is no message. -/
theorem formatMessage_wrong1 : ¬FormatMessageL (fun a => do if (← truthM a.2.1) = true then formatMessage a.1 a.2.1 a.2.2 else return a.2.2) := formatMessage_wrong (C1, .str [], .str (cs "s")) (aF) (by decide +kernel)
/-- The message of the user stands first. -/
theorem formatMessage_wrong2 : ¬FormatMessageL (fun a => match a.2 with | (.str u, .str t) => return .str (u ++ (cs " : " ++ t)) | _ => formatMessage a.1 a.2.1 a.2.2) := formatMessage_wrong (C1, .str (cs "u"), .str (cs "s")) (aF) (by decide +kernel)
/-- The message of the user takes the place of the other. -/
theorem formatMessage_wrong3 : ¬FormatMessageL (fun a => return if a.2.1 = .none then a.2.2 else a.2.1) := formatMessage_wrong (C1, .str (cs "u"), .str (cs "s")) (aF) (by decide +kernel)
/-- A text that cannot be made is the outcome. -/
theorem formatMessage_wrong4 : ¬FormatMessageL (fun a => do if a.2.1 = .none then formatMessage a.1 a.2.1 a.2.2 else do let t ← strM a.2.2; let u ← strM a.2.1; return .str (t ++ (cs " : " ++ u))) := formatMessage_wrong (C1, .obj 1, .str (cs "s")) (by_ [("safe_repr", .ok (st "r")), ("str", .error (builtinX "UnicodeDecodeError" ["ValueError"] []))]) (by decide +kernel)

/-! ### assertIn -/
def AssertInL (p : (V × V) × Option V → M V) : Prop := Obeys (OptMsg fun a m => InLikeAt true " not found in " a.1 a.2 m) p
theorem assertIn_iffs : ∀ (a : (V × V)) m w s y, (fun (a : (V × V)) m => InLikeAt true " not found in " a.1 a.2 m) a m w s y ↔ y = (fun (a : (V × V)) m => assertInU a.1 a.2 m) a m w s := fun _ _ _ _ _ => inLike_iff
theorem assertIn_law : AssertInL fun a => (fun (a : (V × V)) m => assertInU a.1 a.2 m) a.1 (dflt a.2 .none) := optMsg_law assertIn_iffs
theorem assertIn_wrong {p} (a m w) (d : look [] (p (a, m) w (have_ [])) ≠ look [] ((fun (a : (V × V)) m => assertInU a.1 a.2 m) a (dflt m .none) w (have_ []))) : ¬AssertInL p := optMsg_wrong assertIn_iffs a m w _ d
/-- The message of the user is not looked at. -/
theorem assertIn_wrong1 : ¬AssertInL (fun a => (fun (a : (V × V)) m => assertInU a.1 a.2 m) a.1 .none) := assertIn_wrong (.str (cs "b"), .str (cs "acc")) (some (.obj 9)) (aF) (by decide +kernel)
/-- Without a message there is an empty one. -/
theorem assertIn_wrong2 : ¬AssertInL (fun a => (fun (a : (V × V)) m => assertInU a.1 a.2 m) a.1 (dflt a.2 (.str []))) := assertIn_wrong (.str (cs "b"), .str (cs "acc")) none (aF) (by decide +kernel)
/-- The failure is not told. -/
theorem assertIn_wrong3 : ¬AssertInL (fun a => quiet ((fun (a : (V × V)) m => assertInU a.1 a.2 m) a.1 (dflt a.2 .none))) := assertIn_wrong (.str (cs "b"), .str (cs "acc")) none (aF) (by decide +kernel)
/-- It is assertNotIn. -/
theorem assertIn_wrong4 : ¬AssertInL (fun a => assertNotInU a.1.1 a.1.2 (dflt a.2 .none)) := assertIn_wrong (.str (cs "b"), .str (cs "acc")) none (aF) (by decide +kernel)
/-- The second is looked for in the first. -/
theorem assertIn_wrong5 : ¬AssertInL (fun a => assertInU a.1.2 a.1.1 (dflt a.2 .none)) := assertIn_wrong (.str (cs "a"), .str (cs "ab")) none (aF) (by decide +kernel)
/-- What is no container has no members. -/
theorem assertIn_wrong6 : ¬AssertInL (fun a => tryX (assertInU a.1.1 a.1.2 (dflt a.2 .none)) ["TypeError"] fun _ => failTwo a.1.1 a.1.2 " not found in " (dflt a.2 .none)) := assertIn_wrong (.int 1, .int 1) none (aF) (by decide +kernel)

/-! ### assertNotIn -/
def AssertNotInL (p : (V × V) × Option V → M V) : Prop := Obeys (OptMsg fun a m => InLikeAt false " unexpectedly found in " a.1 a.2 m) p
theorem assertNotIn_iffs : ∀ (a : (V × V)) m w s y, (fun (a : (V × V)) m => InLikeAt false " unexpectedly found in " a.1 a.2 m) a m w s y ↔ y = (fun (a : (V × V)) m => assertNotInU a.1 a.2 m) a m w s := fun _ _ _ _ _ => inLike_iff
theorem assertNotIn_law : AssertNotInL fun a => (fun (a : (V × V)) m => assertNotInU a.1 a.2 m) a.1 (dflt a.2 .none) := optMsg_law assertNotIn_iffs
theorem assertNotIn_wrong {p} (a m w) (d : look [] (p (a, m) w (have_ [])) ≠ look [] ((fun (a : (V × V)) m => assertNotInU a.1 a.2 m) a (dflt m .none) w (have_ []))) : ¬AssertNotInL p := optMsg_wrong assertNotIn_iffs a m w _ d
/-- The message of the user is not looked at. -/
theorem assertNotIn_wrong1 : ¬AssertNotInL (fun a => (fun (a : (V × V)) m => assertNotInU a.1 a.2 m) a.1 .none) := assertNotIn_wrong (.str (cs "a"), .str (cs "bab")) (some (.obj 9)) (aF) (by decide +kernel)
/-- Without a message there is an empty one. -/
theorem assertNotIn_wrong2 : ¬AssertNotInL (fun a => (fun (a : (V × V)) m => assertNotInU a.1 a.2 m) a.1 (dflt a.2 (.str []))) := assertNotIn_wrong (.str (cs "a"), .str (cs "bab")) none (aF) (by decide +kernel)
/-- The failure is not told. -/
theorem assertNotIn_wrong3 : ¬AssertNotInL (fun a => quiet ((fun (a : (V × V)) m => assertNotInU a.1 a.2 m) a.1 (dflt a.2 .none))) := assertNotIn_wrong (.str (cs "a"), .str (cs "bab")) none (aF) (by decide +kernel)
/-- It is assertIn. -/
theorem assertNotIn_wrong4 : ¬AssertNotInL (fun a => assertInU a.1.1 a.1.2 (dflt a.2 .none)) := assertNotIn_wrong (.str (cs "a"), .str (cs "bab")) none (aF) (by decide +kernel)
/-- The second is looked for in the first. -/
theorem assertNotIn_wrong5 : ¬AssertNotInL (fun a => assertNotInU a.1.2 a.1.1 (dflt a.2 .none)) := assertNotIn_wrong (.str (cs "a"), .str (cs "ab")) none (aF) (by decide +kernel)
/-- What is no container has no members. -/
theorem assertNotIn_wrong6 : ¬AssertNotInL (fun a => tryX (assertNotInU a.1.1 a.1.2 (dflt a.2 .none)) ["TypeError"] fun _ => failTwo a.1.1 a.1.2 " unexpectedly found in " (dflt a.2 .none)) := assertNotIn_wrong (.int 1, .int 1) none (aF) (by decide +kernel)

/-! ### assertIs -/
def AssertIsL (p : (Bool × V × V) × Option V → M V) : Prop := Obeys (OptMsg fun a m => AssertIsAt a.1 a.2.1 a.2.2 m) p
theorem assertIs_iffs : ∀ (a : (Bool × V × V)) m w s y, (fun (a : (Bool × V × V)) m => AssertIsAt a.1 a.2.1 a.2.2 m) a m w s y ↔ y = (fun (a : (Bool × V × V)) m => assertIsU a.1 a.2.1 a.2.2 m) a m w s := fun _ _ _ _ _ => assertIs_iff
theorem assertIs_law : AssertIsL fun a => (fun (a : (Bool × V × V)) m => assertIsU a.1 a.2.1 a.2.2 m) a.1 (dflt a.2 .none) := optMsg_law assertIs_iffs
theorem assertIs_wrong {p} (a m w) (d : look [] (p (a, m) w (have_ [])) ≠ look [] ((fun (a : (Bool × V × V)) m => assertIsU a.1 a.2.1 a.2.2 m) a (dflt m .none) w (have_ []))) : ¬AssertIsL p := optMsg_wrong assertIs_iffs a m w _ d
/-- The message of the user is not looked at. -/
theorem assertIs_wrong1 : ¬AssertIsL (fun a => (fun (a : (Bool × V × V)) m => assertIsU a.1 a.2.1 a.2.2 m) a.1 .none) := assertIs_wrong (false, .int 1, .int 2) (some (.obj 9)) (aF) (by decide +kernel)
/-- Without a message there is an empty one. -/
theorem assertIs_wrong2 : ¬AssertIsL (fun a => (fun (a : (Bool × V × V)) m => assertIsU a.1 a.2.1 a.2.2 m) a.1 (dflt a.2 (.str []))) := assertIs_wrong (false, .int 1, .int 2) none (aF) (by decide +kernel)
/-- The failure is not told. -/
theorem assertIs_wrong3 : ¬AssertIsL (fun a => quiet ((fun (a : (Bool × V × V)) m => assertIsU a.1 a.2.1 a.2.2 m) a.1 (dflt a.2 .none))) := assertIs_wrong (false, .int 1, .int 2) none (aF) (by decide +kernel)
/-- What is equal is the same. -/
theorem assertIs_wrong4 : ¬AssertIsL (fun a => do if (← truthM (← eqM a.1.2.1 a.1.2.2)) = true then return .none else assertIsU a.1.1 a.1.2.1 a.1.2.2 (dflt a.2 .none)) := assertIs_wrong (false, .int 1, .int 1) none (aF) (by decide +kernel)
/-- It is assertIsNot. -/
theorem assertIs_wrong5 : ¬AssertIsL (fun a => assertIsNotU a.1.1 a.1.2.1 (dflt a.2 .none)) := assertIs_wrong (false, .int 1, .int 1) none (aF) (by decide +kernel)

/-! ### assertIsNot -/
def AssertIsNotL (p : (Bool × V) × Option V → M V) : Prop := Obeys (OptMsg fun a m => AssertIsNotAt a.1 a.2 m) p
theorem assertIsNot_iffs : ∀ (a : (Bool × V)) m w s y, (fun (a : (Bool × V)) m => AssertIsNotAt a.1 a.2 m) a m w s y ↔ y = (fun (a : (Bool × V)) m => assertIsNotU a.1 a.2 m) a m w s := fun _ _ _ _ _ => assertIsNot_iff
theorem assertIsNot_law : AssertIsNotL fun a => (fun (a : (Bool × V)) m => assertIsNotU a.1 a.2 m) a.1 (dflt a.2 .none) := optMsg_law assertIsNot_iffs
theorem assertIsNot_wrong {p} (a m w) (d : look [] (p (a, m) w (have_ [])) ≠ look [] ((fun (a : (Bool × V)) m => assertIsNotU a.1 a.2 m) a (dflt m .none) w (have_ []))) : ¬AssertIsNotL p := optMsg_wrong assertIsNot_iffs a m w _ d
/-- The message of the user is not looked at. -/
theorem assertIsNot_wrong1 : ¬AssertIsNotL (fun a => (fun (a : (Bool × V)) m => assertIsNotU a.1 a.2 m) a.1 .none) := assertIsNot_wrong (true, .int 1) (some (.obj 9)) (aF) (by decide +kernel)
/-- Without a message there is an empty one. -/
theorem assertIsNot_wrong2 : ¬AssertIsNotL (fun a => (fun (a : (Bool × V)) m => assertIsNotU a.1 a.2 m) a.1 (dflt a.2 (.str []))) := assertIsNot_wrong (true, .int 1) none (aF) (by decide +kernel)
/-- The failure is not told. -/
theorem assertIsNot_wrong3 : ¬AssertIsNotL (fun a => quiet ((fun (a : (Bool × V)) m => assertIsNotU a.1 a.2 m) a.1 (dflt a.2 .none))) := assertIsNot_wrong (true, .int 1) none (aF) (by decide +kernel)
/-- It is assertIs. -/
theorem assertIsNot_wrong4 : ¬AssertIsNotL (fun a => assertIsU a.1.1 a.1.2 a.1.2 (dflt a.2 .none)) := assertIsNot_wrong (true, .int 1) none (aF) (by decide +kernel)
/-- The value is not told. -/
theorem assertIsNot_wrong5 : ¬AssertIsNotL (fun a => if a.1.1 = false then return .none else failWith (dflt a.2 .none) (cs "unexpectedly identical: ")) := assertIsNot_wrong (true, .int 1) none (aF) (by decide +kernel)

/-! ### assertIsNone -/
def AssertIsNoneL (p : V × Option V → M V) : Prop := Obeys (OptMsg fun a m => AssertIsNoneAt a m) p
theorem assertIsNone_iffs : ∀ (a : V) m w s y, (fun (a : V) m => AssertIsNoneAt a m) a m w s y ↔ y = (fun (a : V) m => assertIsNoneU a m) a m w s := fun _ _ _ _ _ => assertIsNone_iff
theorem assertIsNone_law : AssertIsNoneL fun a => (fun (a : V) m => assertIsNoneU a m) a.1 (dflt a.2 .none) := optMsg_law assertIsNone_iffs
theorem assertIsNone_wrong {p} (a m w) (d : look [] (p (a, m) w (have_ [])) ≠ look [] ((fun (a : V) m => assertIsNoneU a m) a (dflt m .none) w (have_ []))) : ¬AssertIsNoneL p := optMsg_wrong assertIsNone_iffs a m w _ d
/-- The message of the user is not looked at. -/
theorem assertIsNone_wrong1 : ¬AssertIsNoneL (fun a => (fun (a : V) m => assertIsNoneU a m) a.1 .none) := assertIsNone_wrong (.int 1) (some (.obj 9)) (aF) (by decide +kernel)
/-- Without a message there is an empty one. -/
theorem assertIsNone_wrong2 : ¬AssertIsNoneL (fun a => (fun (a : V) m => assertIsNoneU a m) a.1 (dflt a.2 (.str []))) := assertIsNone_wrong (.int 1) none (aF) (by decide +kernel)
/-- The failure is not told. -/
theorem assertIsNone_wrong3 : ¬AssertIsNoneL (fun a => quiet ((fun (a : V) m => assertIsNoneU a m) a.1 (dflt a.2 .none))) := assertIsNone_wrong (.int 1) none (aF) (by decide +kernel)
/-- What is false is None. -/
theorem assertIsNone_wrong4 : ¬AssertIsNoneL (fun a => do if (← truthM a.1) = false then return .none else assertIsNoneU a.1 (dflt a.2 .none)) := assertIsNone_wrong (.bool false) none (aF) (by decide +kernel)
/-- It is assertIsNotNone. -/
theorem assertIsNone_wrong5 : ¬AssertIsNoneL (fun a => assertIsNotNoneU a.1 (dflt a.2 .none)) := assertIsNone_wrong (.int 1) none (aF) (by decide +kernel)

/-! ### assertIsNotNone -/
def AssertIsNotNoneL (p : V × Option V → M V) : Prop := Obeys (OptMsg fun a m => AssertIsNotNoneAt a m) p
theorem assertIsNotNone_iffs : ∀ (a : V) m w s y, (fun (a : V) m => AssertIsNotNoneAt a m) a m w s y ↔ y = (fun (a : V) m => assertIsNotNoneU a m) a m w s := fun _ _ _ _ _ => assertIsNotNone_iff
theorem assertIsNotNone_law : AssertIsNotNoneL fun a => (fun (a : V) m => assertIsNotNoneU a m) a.1 (dflt a.2 .none) := optMsg_law assertIsNotNone_iffs
theorem assertIsNotNone_wrong {p} (a m w) (d : look [] (p (a, m) w (have_ [])) ≠ look [] ((fun (a : V) m => assertIsNotNoneU a m) a (dflt m .none) w (have_ []))) : ¬AssertIsNotNoneL p := optMsg_wrong assertIsNotNone_iffs a m w _ d
/-- The message of the user is not looked at. -/
theorem assertIsNotNone_wrong1 : ¬AssertIsNotNoneL (fun a => (fun (a : V) m => assertIsNotNoneU a m) a.1 .none) := assertIsNotNone_wrong .none (some (.obj 9)) (aF) (by decide +kernel)
/-- Without a message there is an empty one. -/
theorem assertIsNotNone_wrong2 : ¬AssertIsNotNoneL (fun a => (fun (a : V) m => assertIsNotNoneU a m) a.1 (dflt a.2 (.str []))) := assertIsNotNone_wrong .none none (aF) (by decide +kernel)
/-- The failure is not told. -/
theorem assertIsNotNone_wrong3 : ¬AssertIsNotNoneL (fun a => quiet ((fun (a : V) m => assertIsNotNoneU a m) a.1 (dflt a.2 .none))) := assertIsNotNone_wrong .none none (aF) (by decide +kernel)
/-- What is false is None. -/
theorem assertIsNotNone_wrong4 : ¬AssertIsNotNoneL (fun a => do if (← truthM a.1) = true then return .none else failWith (dflt a.2 .none) (cs "unexpectedly None")) := assertIsNotNone_wrong (.int 0) none (aF) (by decide +kernel)
/-- It is assertIsNone. -/
theorem assertIsNotNone_wrong5 : ¬AssertIsNotNoneL (fun a => assertIsNoneU a.1 (dflt a.2 .none)) := assertIsNotNone_wrong .none none (aF) (by decide +kernel)

/-! ### assertLess -/
def AssertLessL (p : (V × V) × Option V → M V) : Prop := Obeys (OptMsg fun a m => OrderLikeAt "<" " not less than " a.1 a.2 m) p
theorem assertLess_iffs : ∀ (a : (V × V)) m w s y, (fun (a : (V × V)) m => OrderLikeAt "<" " not less than " a.1 a.2 m) a m w s y ↔ y = (fun (a : (V × V)) m => assertLessU a.1 a.2 m) a m w s := fun _ _ _ _ _ => orderLike_iff
theorem assertLess_law : AssertLessL fun a => (fun (a : (V × V)) m => assertLessU a.1 a.2 m) a.1 (dflt a.2 .none) := optMsg_law assertLess_iffs
theorem assertLess_wrong {p} (a m w) (d : look [] (p (a, m) w (have_ [])) ≠ look [] ((fun (a : (V × V)) m => assertLessU a.1 a.2 m) a (dflt m .none) w (have_ []))) : ¬AssertLessL p := optMsg_wrong assertLess_iffs a m w _ d
/-- The message of the user is not looked at. -/
theorem assertLess_wrong1 : ¬AssertLessL (fun a => (fun (a : (V × V)) m => assertLessU a.1 a.2 m) a.1 .none) := assertLess_wrong (.int 2, .int 1) (some (.obj 9)) (aF) (by decide +kernel)
/-- Without a message there is an empty one. -/
theorem assertLess_wrong2 : ¬AssertLessL (fun a => (fun (a : (V × V)) m => assertLessU a.1 a.2 m) a.1 (dflt a.2 (.str []))) := assertLess_wrong (.int 2, .int 1) none (aF) (by decide +kernel)
/-- The failure is not told. -/
theorem assertLess_wrong3 : ¬AssertLessL (fun a => quiet ((fun (a : (V × V)) m => assertLessU a.1 a.2 m) a.1 (dflt a.2 .none))) := assertLess_wrong (.int 2, .int 1) none (aF) (by decide +kernel)
/-- It is assertLessEqual. -/
theorem assertLess_wrong4 : ¬AssertLessL (fun a => assertLessEqualU a.1.1 a.1.2 (dflt a.2 .none)) := assertLess_wrong (.int 1, .int 1) none (aF) (by decide +kernel)
/-- The two are asked the other way round, which is another question to an object. -/
theorem assertLess_wrong5 : ¬AssertLessL (fun a => do if (← truthM (← cmpM ">" a.1.2 a.1.1)) = true then return .none else failTwo a.1.1 a.1.2 " not less than " (dflt a.2 .none)) := assertLess_wrong (.obj 1, .obj 2) none (aF) (by decide +kernel)
/-- The text of the neighbour is told. -/
theorem assertLess_wrong6 : ¬AssertLessL (fun a => orderLike "<" (if " not less than " = " not less than " then " not less than or equal to " else " not less than ") a.1.1 a.1.2 (dflt a.2 .none)) := assertLess_wrong (.int 2, .int 1) none (aF) (by decide +kernel)

/-! ### assertLessEqual -/
def AssertLessEqualL (p : (V × V) × Option V → M V) : Prop := Obeys (OptMsg fun a m => OrderLikeAt "<=" " not less than or equal to " a.1 a.2 m) p
theorem assertLessEqual_iffs : ∀ (a : (V × V)) m w s y, (fun (a : (V × V)) m => OrderLikeAt "<=" " not less than or equal to " a.1 a.2 m) a m w s y ↔ y = (fun (a : (V × V)) m => assertLessEqualU a.1 a.2 m) a m w s := fun _ _ _ _ _ => orderLike_iff
theorem assertLessEqual_law : AssertLessEqualL fun a => (fun (a : (V × V)) m => assertLessEqualU a.1 a.2 m) a.1 (dflt a.2 .none) := optMsg_law assertLessEqual_iffs
theorem assertLessEqual_wrong {p} (a m w) (d : look [] (p (a, m) w (have_ [])) ≠ look [] ((fun (a : (V × V)) m => assertLessEqualU a.1 a.2 m) a (dflt m .none) w (have_ []))) : ¬AssertLessEqualL p := optMsg_wrong assertLessEqual_iffs a m w _ d
/-- The message of the user is not looked at. -/
theorem assertLessEqual_wrong1 : ¬AssertLessEqualL (fun a => (fun (a : (V × V)) m => assertLessEqualU a.1 a.2 m) a.1 .none) := assertLessEqual_wrong (.int 2, .int 1) (some (.obj 9)) (aF) (by decide +kernel)
/-- Without a message there is an empty one. -/
theorem assertLessEqual_wrong2 : ¬AssertLessEqualL (fun a => (fun (a : (V × V)) m => assertLessEqualU a.1 a.2 m) a.1 (dflt a.2 (.str []))) := assertLessEqual_wrong (.int 2, .int 1) none (aF) (by decide +kernel)
/-- The failure is not told. -/
theorem assertLessEqual_wrong3 : ¬AssertLessEqualL (fun a => quiet ((fun (a : (V × V)) m => assertLessEqualU a.1 a.2 m) a.1 (dflt a.2 .none))) := assertLessEqual_wrong (.int 2, .int 1) none (aF) (by decide +kernel)
/-- It is assertLess. -/
theorem assertLessEqual_wrong4 : ¬AssertLessEqualL (fun a => assertLessU a.1.1 a.1.2 (dflt a.2 .none)) := assertLessEqual_wrong (.int 1, .int 1) none (aF) (by decide +kernel)
/-- The two are asked the other way round, which is another question to an object. -/
theorem assertLessEqual_wrong5 : ¬AssertLessEqualL (fun a => do if (← truthM (← cmpM ">=" a.1.2 a.1.1)) = true then return .none else failTwo a.1.1 a.1.2 " not less than or equal to " (dflt a.2 .none)) := assertLessEqual_wrong (.obj 1, .obj 2) none (aF) (by decide +kernel)
/-- The text of the neighbour is told. -/
theorem assertLessEqual_wrong6 : ¬AssertLessEqualL (fun a => orderLike "<=" (if " not less than or equal to " = " not less than " then " not less than or equal to " else " not less than ") a.1.1 a.1.2 (dflt a.2 .none)) := assertLessEqual_wrong (.int 2, .int 1) none (aF) (by decide +kernel)

/-! ### assertGreater -/
def AssertGreaterL (p : (V × V) × Option V → M V) : Prop := Obeys (OptMsg fun a m => OrderLikeAt ">" " not greater than " a.1 a.2 m) p
theorem assertGreater_iffs : ∀ (a : (V × V)) m w s y, (fun (a : (V × V)) m => OrderLikeAt ">" " not greater than " a.1 a.2 m) a m w s y ↔ y = (fun (a : (V × V)) m => assertGreaterU a.1 a.2 m) a m w s := fun _ _ _ _ _ => orderLike_iff
theorem assertGreater_law : AssertGreaterL fun a => (fun (a : (V × V)) m => assertGreaterU a.1 a.2 m) a.1 (dflt a.2 .none) := optMsg_law assertGreater_iffs
theorem assertGreater_wrong {p} (a m w) (d : look [] (p (a, m) w (have_ [])) ≠ look [] ((fun (a : (V × V)) m => assertGreaterU a.1 a.2 m) a (dflt m .none) w (have_ []))) : ¬AssertGreaterL p := optMsg_wrong assertGreater_iffs a m w _ d
/-- The message of the user is not looked at. -/
theorem assertGreater_wrong1 : ¬AssertGreaterL (fun a => (fun (a : (V × V)) m => assertGreaterU a.1 a.2 m) a.1 .none) := assertGreater_wrong (.int 1, .int 2) (some (.obj 9)) (aF) (by decide +kernel)
/-- Without a message there is an empty one. -/
theorem assertGreater_wrong2 : ¬AssertGreaterL (fun a => (fun (a : (V × V)) m => assertGreaterU a.1 a.2 m) a.1 (dflt a.2 (.str []))) := assertGreater_wrong (.int 1, .int 2) none (aF) (by decide +kernel)
/-- The failure is not told. -/
theorem assertGreater_wrong3 : ¬AssertGreaterL (fun a => quiet ((fun (a : (V × V)) m => assertGreaterU a.1 a.2 m) a.1 (dflt a.2 .none))) := assertGreater_wrong (.int 1, .int 2) none (aF) (by decide +kernel)
/-- It is assertGreaterEqual. -/
theorem assertGreater_wrong4 : ¬AssertGreaterL (fun a => assertGreaterEqualU a.1.1 a.1.2 (dflt a.2 .none)) := assertGreater_wrong (.int 1, .int 1) none (aF) (by decide +kernel)
/-- The two are asked the other way round, which is another question to an object. -/
theorem assertGreater_wrong5 : ¬AssertGreaterL (fun a => do if (← truthM (← cmpM "<" a.1.2 a.1.1)) = true then return .none else failTwo a.1.1 a.1.2 " not greater than " (dflt a.2 .none)) := assertGreater_wrong (.obj 1, .obj 2) none (aF) (by decide +kernel)
/-- The text of the neighbour is told. -/
theorem assertGreater_wrong6 : ¬AssertGreaterL (fun a => orderLike ">" (if " not greater than " = " not less than " then " not less than or equal to " else " not less than ") a.1.1 a.1.2 (dflt a.2 .none)) := assertGreater_wrong (.int 1, .int 2) none (aF) (by decide +kernel)

/-! ### assertGreaterEqual -/
def AssertGreaterEqualL (p : (V × V) × Option V → M V) : Prop := Obeys (OptMsg fun a m => OrderLikeAt ">=" " not greater than or equal to " a.1 a.2 m) p
theorem assertGreaterEqual_iffs : ∀ (a : (V × V)) m w s y, (fun (a : (V × V)) m => OrderLikeAt ">=" " not greater than or equal to " a.1 a.2 m) a m w s y ↔ y = (fun (a : (V × V)) m => assertGreaterEqualU a.1 a.2 m) a m w s := fun _ _ _ _ _ => orderLike_iff
theorem assertGreaterEqual_law : AssertGreaterEqualL fun a => (fun (a : (V × V)) m => assertGreaterEqualU a.1 a.2 m) a.1 (dflt a.2 .none) := optMsg_law assertGreaterEqual_iffs
theorem assertGreaterEqual_wrong {p} (a m w) (d : look [] (p (a, m) w (have_ [])) ≠ look [] ((fun (a : (V × V)) m => assertGreaterEqualU a.1 a.2 m) a (dflt m .none) w (have_ []))) : ¬AssertGreaterEqualL p := optMsg_wrong assertGreaterEqual_iffs a m w _ d
/-- The message of the user is not looked at. -/
theorem assertGreaterEqual_wrong1 : ¬AssertGreaterEqualL (fun a => (fun (a : (V × V)) m => assertGreaterEqualU a.1 a.2 m) a.1 .none) := assertGreaterEqual_wrong (.int 1, .int 2) (some (.obj 9)) (aF) (by decide +kernel)
/-- Without a message there is an empty one. -/
theorem assertGreaterEqual_wrong2 : ¬AssertGreaterEqualL (fun a => (fun (a : (V × V)) m => assertGreaterEqualU a.1 a.2 m) a.1 (dflt a.2 (.str []))) := assertGreaterEqual_wrong (.int 1, .int 2) none (aF) (by decide +kernel)
/-- The failure is not told. -/
theorem assertGreaterEqual_wrong3 : ¬AssertGreaterEqualL (fun a => quiet ((fun (a : (V × V)) m => assertGreaterEqualU a.1 a.2 m) a.1 (dflt a.2 .none))) := assertGreaterEqual_wrong (.int 1, .int 2) none (aF) (by decide +kernel)
/-- It is assertGreater. -/
theorem assertGreaterEqual_wrong4 : ¬AssertGreaterEqualL (fun a => assertGreaterU a.1.1 a.1.2 (dflt a.2 .none)) := assertGreaterEqual_wrong (.int 1, .int 1) none (aF) (by decide +kernel)
/-- The two are asked the other way round, which is another question to an object. -/
theorem assertGreaterEqual_wrong5 : ¬AssertGreaterEqualL (fun a => do if (← truthM (← cmpM "<=" a.1.2 a.1.1)) = true then return .none else failTwo a.1.1 a.1.2 " not greater than or equal to " (dflt a.2 .none)) := assertGreaterEqual_wrong (.obj 1, .obj 2) none (aF) (by decide +kernel)
/-- The text of the neighbour is told. -/
theorem assertGreaterEqual_wrong6 : ¬AssertGreaterEqualL (fun a => orderLike ">=" (if " not greater than or equal to " = " not less than " then " not less than or equal to " else " not less than ") a.1.1 a.1.2 (dflt a.2 .none)) := assertGreaterEqual_wrong (.int 1, .int 2) none (aF) (by decide +kernel)

/-! ### getEqualityFunc -/
def GetEqualityFuncL (p : (T × V × V) → M V) : Prop := Obeys (fun a => GetEqualityFuncAt a.1 a.2.1 a.2.2) p
theorem getEqualityFunc_law : GetEqualityFuncL fun a => getEqualityFunc a.1 a.2.1 a.2.2 := obeys fun _ _ _ _ => getEqualityFunc_iff
theorem getEqualityFunc_wrong {p} (a w) (d : look [] (p a w (have_ [("self._type_equality_funcs", .dict (pairsV [(.obj 5, .str (cs "assertListEqual")), (.obj 6, .obj 4)]))])) ≠ look [] ((fun a : (T × V × V) => getEqualityFunc a.1 a.2.1 a.2.2) a w (have_ [("self._type_equality_funcs", .dict (pairsV [(.obj 5, .str (cs "assertListEqual")), (.obj 6, .obj 4)]))]))) : ¬GetEqualityFuncL p := not_obeys (At := fun a : (T × V × V) => GetEqualityFuncAt a.1 a.2.1 a.2.2) (f := fun a : (T × V × V) => getEqualityFunc a.1 a.2.1 a.2.2) (fun _ _ _ _ => getEqualityFunc_iff) [] a w _ d
/-- The type of the first is enough. -/
theorem getEqualityFunc_wrong1 : ¬GetEqualityFuncL (fun a => do let _ ← call "type" [a.2.1]; let _ ← call "type" [a.2.2]; let d ← sf a.1 "_type_equality_funcs"; let k ← call "type" [a.2.1]; match d with | .dict l => asserterOf (found (pairsOf l) k) | _ => raise badShape) := getEqualityFunc_wrong (C1, .obj 1, .obj 2) (tell [o 5, o 6, o 5, o 4]) (by decide +kernel)
/-- The name of a method is the answer. -/
theorem getEqualityFunc_wrong2 : ¬GetEqualityFuncL (fun a => do let t ← call "type" [a.2.1]; let u ← call "type" [a.2.2]; if t = u then do let d ← sf a.1 "_type_equality_funcs"; let k ← call "type" [a.2.1]; match d with | .dict l => return (if found (pairsOf l) k = .none then .meth (cs "_baseAssertEqual") else found (pairsOf l) k) | _ => raise badShape else return .meth (cs "_baseAssertEqual")) := getEqualityFunc_wrong (C1, .obj 1, .obj 2) (tell [o 5, o 5, o 5, o 4]) (by decide +kernel)
/-- A type without a function gives None. -/
theorem getEqualityFunc_wrong3 : ¬GetEqualityFuncL (fun a => do let t ← call "type" [a.2.1]; let u ← call "type" [a.2.2]; if t = u then do let d ← sf a.1 "_type_equality_funcs"; let k ← call "type" [a.2.1]; match d with | .dict l => (if found (pairsOf l) k = .none then return .none else asserterOf (found (pairsOf l) k)) | _ => raise badShape else return .meth (cs "_baseAssertEqual")) := getEqualityFunc_wrong (C1, .obj 1, .obj 2) (tell [o 7, o 7, o 7]) (by decide +kernel)

/-! ### baseAssertEqual -/
def BaseAssertEqualL (p : (T × V × V) × Option V → M V) : Prop := Obeys (OptMsg fun a m => BaseAssertEqualAt a.1 a.2.1 a.2.2 m) p
theorem baseAssertEqual_iffs : ∀ (a : (T × V × V)) m w s y, (fun (a : (T × V × V)) m => BaseAssertEqualAt a.1 a.2.1 a.2.2 m) a m w s y ↔ y = (fun (a : (T × V × V)) m => baseAssertEqual a.1 a.2.1 a.2.2 m) a m w s := fun _ _ _ _ _ => baseAssertEqual_iff
theorem baseAssertEqual_law : BaseAssertEqualL fun a => (fun (a : (T × V × V)) m => baseAssertEqual a.1 a.2.1 a.2.2 m) a.1 (dflt a.2 .none) := optMsg_law baseAssertEqual_iffs
theorem baseAssertEqual_wrong {p} (a m w) (d : look [] (p (a, m) w (have_ [("self.failureException", .obj 7)])) ≠ look [] ((fun (a : (T × V × V)) m => baseAssertEqual a.1 a.2.1 a.2.2 m) a (dflt m .none) w (have_ [("self.failureException", .obj 7)]))) : ¬BaseAssertEqualL p := optMsg_wrong baseAssertEqual_iffs a m w _ d
/-- The message of the user is not looked at. -/
theorem baseAssertEqual_wrong1 : ¬BaseAssertEqualL (fun a => (fun (a : (T × V × V)) m => baseAssertEqual a.1 a.2.1 a.2.2 m) a.1 .none) := baseAssertEqual_wrong (C1, .int 1, .int 2) (some (.obj 9)) (aF) (by decide +kernel)
/-- Without a message there is an empty one. -/
theorem baseAssertEqual_wrong2 : ¬BaseAssertEqualL (fun a => (fun (a : (T × V × V)) m => baseAssertEqual a.1 a.2.1 a.2.2 m) a.1 (dflt a.2 (.str []))) := baseAssertEqual_wrong (C1, .int 1, .int 2) none (aF) (by decide +kernel)
/-- The failure is not told. -/
theorem baseAssertEqual_wrong3 : ¬BaseAssertEqualL (fun a => quiet ((fun (a : (T × V × V)) m => baseAssertEqual a.1 a.2.1 a.2.2 m) a.1 (dflt a.2 .none))) := baseAssertEqual_wrong (C1, .int 1, .int 2) none (aF) (by decide +kernel)
/-- The two are told whole. -/
theorem baseAssertEqual_wrong4 : ¬BaseAssertEqualL (fun a => do if (← truthM (← eqM a.1.2.1 a.1.2.2)) = true then return .none else do let x ← safe a.1.2.1; let z ← safe a.1.2.2; raiseWith a.1.1 (dflt a.2 .none) (x ++ (cs " != " ++ z))) := baseAssertEqual_wrong (C1, .int 1, .int 2) none (aF) (by decide +kernel)
/-- self.fail is called. -/
theorem baseAssertEqual_wrong5 : ¬BaseAssertEqualL (fun a => do if (← truthM (← eqM a.1.2.1 a.1.2.2)) = true then return .none else do failWith (dflt a.2 .none) (← shortened a.1.2.1 a.1.2.2)) := baseAssertEqual_wrong (C1, .int 1, .int 2) none (aF) (by decide +kernel)
/-- It is assertNotEqual. -/
theorem baseAssertEqual_wrong6 : ¬BaseAssertEqualL (fun a => assertNotEqualU a.1.1 a.1.2.1 a.1.2.2 (dflt a.2 .none)) := baseAssertEqual_wrong (C1, .int 1, .int 2) none (aF) (by decide +kernel)

/-! ### assertEqual -/
def AssertEqualL (p : (V × V) × Option V → M V) : Prop := Obeys (OptMsg fun a m => AssertEqualAt a.1 a.2 m) p
theorem assertEqual_iffs : ∀ (a : (V × V)) m w s y, (fun (a : (V × V)) m => AssertEqualAt a.1 a.2 m) a m w s y ↔ y = (fun (a : (V × V)) m => assertEqualU a.1 a.2 m) a m w s := fun _ _ _ _ _ => assertEqual_iff
theorem assertEqual_law : AssertEqualL fun a => (fun (a : (V × V)) m => assertEqualU a.1 a.2 m) a.1 (dflt a.2 .none) := optMsg_law assertEqual_iffs
theorem assertEqual_wrong {p} (a m w) (d : look [] (p (a, m) w (have_ [])) ≠ look [] ((fun (a : (V × V)) m => assertEqualU a.1 a.2 m) a (dflt m .none) w (have_ []))) : ¬AssertEqualL p := optMsg_wrong assertEqual_iffs a m w _ d
/-- The message of the user is not looked at. -/
theorem assertEqual_wrong1 : ¬AssertEqualL (fun a => (fun (a : (V × V)) m => assertEqualU a.1 a.2 m) a.1 .none) := assertEqual_wrong (.int 1, .int 2) (some (.obj 9)) (aE) (by decide +kernel)
/-- Without a message there is an empty one. -/
theorem assertEqual_wrong2 : ¬AssertEqualL (fun a => (fun (a : (V × V)) m => assertEqualU a.1 a.2 m) a.1 (dflt a.2 (.str []))) := assertEqual_wrong (.int 1, .int 2) none (aE) (by decide +kernel)
/-- The failure is not told. -/
theorem assertEqual_wrong3 : ¬AssertEqualL (fun a => quiet ((fun (a : (V × V)) m => assertEqualU a.1 a.2 m) a.1 (dflt a.2 .none))) := assertEqual_wrong (.int 1, .int 2) none (aE) (by decide +kernel)
/-- The answer of the function is given. -/
theorem assertEqual_wrong4 : ¬AssertEqualL (fun a => do callV (← call "self._getAssertEqualityFunc" [a.1.1, a.1.2]) [a.1.1, a.1.2] [(cs "msg", dflt a.2 .none)]) := assertEqual_wrong (.int 1, .int 2) none (by_ [("self._getAssertEqualityFunc", o 3), ("()", o 4)]) (by decide +kernel)
/-- The message goes by its place. -/
theorem assertEqual_wrong5 : ¬AssertEqualL (fun a => do let _ ← callV (← call "self._getAssertEqualityFunc" [a.1.1, a.1.2]) [a.1.1, a.1.2, dflt a.2 .none]; return .none) := assertEqual_wrong (.int 1, .int 2) none (aE) (by decide +kernel)

/-! ### assertNotEqual -/
def AssertNotEqualL (p : (T × V × V) × Option V → M V) : Prop := Obeys (OptMsg fun a m => AssertNotEqualAt a.1 a.2.1 a.2.2 m) p
theorem assertNotEqual_iffs : ∀ (a : (T × V × V)) m w s y, (fun (a : (T × V × V)) m => AssertNotEqualAt a.1 a.2.1 a.2.2 m) a m w s y ↔ y = (fun (a : (T × V × V)) m => assertNotEqualU a.1 a.2.1 a.2.2 m) a m w s := fun _ _ _ _ _ => assertNotEqual_iff
theorem assertNotEqual_law : AssertNotEqualL fun a => (fun (a : (T × V × V)) m => assertNotEqualU a.1 a.2.1 a.2.2 m) a.1 (dflt a.2 .none) := optMsg_law assertNotEqual_iffs
theorem assertNotEqual_wrong {p} (a m w) (d : look [] (p (a, m) w (have_ [("self.failureException", .obj 7)])) ≠ look [] ((fun (a : (T × V × V)) m => assertNotEqualU a.1 a.2.1 a.2.2 m) a (dflt m .none) w (have_ [("self.failureException", .obj 7)]))) : ¬AssertNotEqualL p := optMsg_wrong assertNotEqual_iffs a m w _ d
/-- The message of the user is not looked at. -/
theorem assertNotEqual_wrong1 : ¬AssertNotEqualL (fun a => (fun (a : (T × V × V)) m => assertNotEqualU a.1 a.2.1 a.2.2 m) a.1 .none) := assertNotEqual_wrong (C1, .int 1, .int 1) (some (.obj 9)) (aF) (by decide +kernel)
/-- Without a message there is an empty one. -/
theorem assertNotEqual_wrong2 : ¬AssertNotEqualL (fun a => (fun (a : (T × V × V)) m => assertNotEqualU a.1 a.2.1 a.2.2 m) a.1 (dflt a.2 (.str []))) := assertNotEqual_wrong (C1, .int 1, .int 1) none (aF) (by decide +kernel)
/-- The failure is not told. -/
theorem assertNotEqual_wrong3 : ¬AssertNotEqualL (fun a => quiet ((fun (a : (T × V × V)) m => assertNotEqualU a.1 a.2.1 a.2.2 m) a.1 (dflt a.2 .none))) := assertNotEqual_wrong (C1, .int 1, .int 1) none (aF) (by decide +kernel)
/-- It asks `not a == b`. -/
theorem assertNotEqual_wrong4 : ¬AssertNotEqualL (fun a => do if (← truthM (← eqM a.1.2.1 a.1.2.2)) = false then return .none else assertNotEqualU a.1.1 a.1.2.1 a.1.2.2 (dflt a.2 .none)) := assertNotEqual_wrong (C1, .obj 1, .obj 1) none (by_ [("==", no), ("!=", no)]) (by decide +kernel)
/-- It is _baseAssertEqual. -/
theorem assertNotEqual_wrong5 : ¬AssertNotEqualL (fun a => baseAssertEqual a.1.1 a.1.2.1 a.1.2.2 (dflt a.2 .none)) := assertNotEqual_wrong (C1, .int 1, .int 1) none (aF) (by decide +kernel)
/-- self.fail is called. -/
theorem assertNotEqual_wrong6 : ¬AssertNotEqualL (fun a => do if (← truthM (← neM a.1.2.1 a.1.2.2)) = true then return .none else failTwo a.1.2.1 a.1.2.2 " == " (dflt a.2 .none)) := assertNotEqual_wrong (C1, .int 1, .int 1) none (aF) (by decide +kernel)

/-! ### assertIsInstance -/
def AssertIsInstanceL (p : (V × V) × Option V → M V) : Prop := Obeys (OptMsg fun a m => AssertIsInstanceAt a.1 a.2 m) p
theorem assertIsInstance_iffs : ∀ (a : (V × V)) m w s y, (fun (a : (V × V)) m => AssertIsInstanceAt a.1 a.2 m) a m w s y ↔ y = (fun (a : (V × V)) m => assertIsInstanceU a.1 a.2 m) a m w s := fun _ _ _ _ _ => assertIsInstance_iff
theorem assertIsInstance_law : AssertIsInstanceL fun a => (fun (a : (V × V)) m => assertIsInstanceU a.1 a.2 m) a.1 (dflt a.2 .none) := optMsg_law assertIsInstance_iffs
theorem assertIsInstance_wrong {p} (a m w) (d : look [] (p (a, m) w (have_ [])) ≠ look [] ((fun (a : (V × V)) m => assertIsInstanceU a.1 a.2 m) a (dflt m .none) w (have_ []))) : ¬AssertIsInstanceL p := optMsg_wrong assertIsInstance_iffs a m w _ d
/-- The message of the user is not looked at. -/
theorem assertIsInstance_wrong1 : ¬AssertIsInstanceL (fun a => (fun (a : (V × V)) m => assertIsInstanceU a.1 a.2 m) a.1 .none) := assertIsInstance_wrong (.obj 1, .obj 2) (some (.obj 9)) (by_ [("safe_repr", .ok (st "r")), ("repr", .ok (st "q")), ("isinstance", no), ("self._formatMessage", o 8), ("self.fail", .error AS)]) (by decide +kernel)
/-- Without a message there is an empty one. -/
theorem assertIsInstance_wrong2 : ¬AssertIsInstanceL (fun a => (fun (a : (V × V)) m => assertIsInstanceU a.1 a.2 m) a.1 (dflt a.2 (.str []))) := assertIsInstance_wrong (.obj 1, .obj 2) none (by_ [("safe_repr", .ok (st "r")), ("repr", .ok (st "q")), ("isinstance", no), ("self._formatMessage", o 8), ("self.fail", .error AS)]) (by decide +kernel)
/-- The failure is not told. -/
theorem assertIsInstance_wrong3 : ¬AssertIsInstanceL (fun a => quiet ((fun (a : (V × V)) m => assertIsInstanceU a.1 a.2 m) a.1 (dflt a.2 .none))) := assertIsInstance_wrong (.obj 1, .obj 2) none (by_ [("safe_repr", .ok (st "r")), ("repr", .ok (st "q")), ("isinstance", no), ("self._formatMessage", o 8), ("self.fail", .error AS)]) (by decide +kernel)
/-- It is assertNotIsInstance. -/
theorem assertIsInstance_wrong4 : ¬AssertIsInstanceL (fun a => assertNotIsInstanceU a.1.1 a.1.2 (dflt a.2 .none)) := assertIsInstance_wrong (.obj 1, V.list [.obj 2, .obj 3]) none (by_ [("safe_repr", .ok (st "r")), ("repr", .ok (st "q")), ("isinstance", no), ("self._formatMessage", o 8), ("self.fail", .error AS)]) (by decide +kernel)
/-- A tuple is told as one class. -/
theorem assertIsInstance_wrong5 : ¬AssertIsInstanceL (fun a => do if (← askM "isinstance" a.1.1 a.1.2) = true then return .none else do let x ← safeF a.1.1; let b ← reprM a.1.2; failWith (dflt a.2 .none) (x ++ (cs " is not an instance of " ++ b))) := assertIsInstance_wrong (.obj 1, V.list [.obj 2, .obj 3]) none (by_ [("safe_repr", .ok (st "r")), ("repr", .ok (st "q")), ("isinstance", no), ("self._formatMessage", o 8), ("self.fail", .error AS)]) (by decide +kernel)

/-! ### assertNotIsInstance -/
def AssertNotIsInstanceL (p : (V × V) × Option V → M V) : Prop := Obeys (OptMsg fun a m => AssertNotIsInstanceAt a.1 a.2 m) p
theorem assertNotIsInstance_iffs : ∀ (a : (V × V)) m w s y, (fun (a : (V × V)) m => AssertNotIsInstanceAt a.1 a.2 m) a m w s y ↔ y = (fun (a : (V × V)) m => assertNotIsInstanceU a.1 a.2 m) a m w s := fun _ _ _ _ _ => assertNotIsInstance_iff
theorem assertNotIsInstance_law : AssertNotIsInstanceL fun a => (fun (a : (V × V)) m => assertNotIsInstanceU a.1 a.2 m) a.1 (dflt a.2 .none) := optMsg_law assertNotIsInstance_iffs
theorem assertNotIsInstance_wrong {p} (a m w) (d : look [] (p (a, m) w (have_ [])) ≠ look [] ((fun (a : (V × V)) m => assertNotIsInstanceU a.1 a.2 m) a (dflt m .none) w (have_ []))) : ¬AssertNotIsInstanceL p := optMsg_wrong assertNotIsInstance_iffs a m w _ d
/-- The message of the user is not looked at. -/
theorem assertNotIsInstance_wrong1 : ¬AssertNotIsInstanceL (fun a => (fun (a : (V × V)) m => assertNotIsInstanceU a.1 a.2 m) a.1 .none) := assertNotIsInstance_wrong (.obj 1, .obj 2) (some (.obj 9)) (by_ [("safe_repr", .ok (st "r")), ("repr", .ok (st "q")), ("isinstance", yes), ("self._formatMessage", o 8), ("self.fail", .error AS)]) (by decide +kernel)
/-- Without a message there is an empty one. -/
theorem assertNotIsInstance_wrong2 : ¬AssertNotIsInstanceL (fun a => (fun (a : (V × V)) m => assertNotIsInstanceU a.1 a.2 m) a.1 (dflt a.2 (.str []))) := assertNotIsInstance_wrong (.obj 1, .obj 2) none (by_ [("safe_repr", .ok (st "r")), ("repr", .ok (st "q")), ("isinstance", yes), ("self._formatMessage", o 8), ("self.fail", .error AS)]) (by decide +kernel)
/-- The failure is not told. -/
theorem assertNotIsInstance_wrong3 : ¬AssertNotIsInstanceL (fun a => quiet ((fun (a : (V × V)) m => assertNotIsInstanceU a.1 a.2 m) a.1 (dflt a.2 .none))) := assertNotIsInstance_wrong (.obj 1, .obj 2) none (by_ [("safe_repr", .ok (st "r")), ("repr", .ok (st "q")), ("isinstance", yes), ("self._formatMessage", o 8), ("self.fail", .error AS)]) (by decide +kernel)
/-- It is assertIsInstance. -/
theorem assertNotIsInstance_wrong4 : ¬AssertNotIsInstanceL (fun a => assertIsInstanceU a.1.1 a.1.2 (dflt a.2 .none)) := assertNotIsInstance_wrong (.obj 1, V.list [.obj 2, .obj 3]) none (by_ [("safe_repr", .ok (st "r")), ("repr", .ok (st "q")), ("isinstance", yes), ("self._formatMessage", o 8), ("self.fail", .error AS)]) (by decide +kernel)
/-- The whole tuple is told. -/
theorem assertNotIsInstance_wrong5 : ¬AssertNotIsInstanceL (fun a => do if (← askM "isinstance" a.1.1 a.1.2) = false then return .none else do let x ← safeF a.1.1; let b ← reprM a.1.2; failWith (dflt a.2 .none) (x ++ (cs " is an instance of " ++ b))) := assertNotIsInstance_wrong (.obj 1, V.list [.obj 2, .obj 3]) none (by_ [("safe_repr", .ok (st "r")), ("repr", .ok (st "q")), ("isinstance", yes), ("self._formatMessage", o 8), ("self.fail", .error AS)]) (by decide +kernel)
/-- The last member that fits is told. -/
theorem assertNotIsInstance_wrong6 : ¬AssertNotIsInstanceL (fun a => do if (← askM "isinstance" a.1.1 a.1.2) = false then return .none else do let c ← firstWhere (askM "isinstance" a.1.1) (membersOf a.1.2).reverse a.1.2; let x ← safeF a.1.1; let b ← reprM c; failWith (dflt a.2 .none) (x ++ (cs " is an instance of " ++ b))) := assertNotIsInstance_wrong (.obj 1, V.list [.obj 2, .obj 3]) none (by_ [("safe_repr", .ok (st "r")), ("repr", .ok (st "q")), ("isinstance", yes), ("self._formatMessage", o 8), ("self.fail", .error AS)]) (by decide +kernel)

/-! ### assertIsSubclass -/
def AssertIsSubclassL (p : (V × V) × Option V → M V) : Prop := Obeys (OptMsg fun a m => AssertIsSubclassAt a.1 a.2 m) p
theorem assertIsSubclass_iffs : ∀ (a : (V × V)) m w s y, (fun (a : (V × V)) m => AssertIsSubclassAt a.1 a.2 m) a m w s y ↔ y = (fun (a : (V × V)) m => assertIsSubclassU a.1 a.2 m) a m w s := fun _ _ _ _ _ => assertIsSubclass_iff
theorem assertIsSubclass_law : AssertIsSubclassL fun a => (fun (a : (V × V)) m => assertIsSubclassU a.1 a.2 m) a.1 (dflt a.2 .none) := optMsg_law assertIsSubclass_iffs
theorem assertIsSubclass_wrong {p} (a m w) (d : look [] (p (a, m) w (have_ [])) ≠ look [] ((fun (a : (V × V)) m => assertIsSubclassU a.1 a.2 m) a (dflt m .none) w (have_ []))) : ¬AssertIsSubclassL p := optMsg_wrong assertIsSubclass_iffs a m w _ d
/-- The message of the user is not looked at. -/
theorem assertIsSubclass_wrong1 : ¬AssertIsSubclassL (fun a => (fun (a : (V × V)) m => assertIsSubclassU a.1 a.2 m) a.1 .none) := assertIsSubclass_wrong (.obj 1, .obj 2) (some (.obj 9)) (by_ [("safe_repr", .ok (st "r")), ("repr", .ok (st "q")), ("issubclass", no), ("self._formatMessage", o 8), ("self.fail", .error AS)]) (by decide +kernel)
/-- Without a message there is an empty one. -/
theorem assertIsSubclass_wrong2 : ¬AssertIsSubclassL (fun a => (fun (a : (V × V)) m => assertIsSubclassU a.1 a.2 m) a.1 (dflt a.2 (.str []))) := assertIsSubclass_wrong (.obj 1, .obj 2) none (by_ [("safe_repr", .ok (st "r")), ("repr", .ok (st "q")), ("issubclass", no), ("self._formatMessage", o 8), ("self.fail", .error AS)]) (by decide +kernel)
/-- The failure is not told. -/
theorem assertIsSubclass_wrong3 : ¬AssertIsSubclassL (fun a => quiet ((fun (a : (V × V)) m => assertIsSubclassU a.1 a.2 m) a.1 (dflt a.2 .none))) := assertIsSubclass_wrong (.obj 1, .obj 2) none (by_ [("safe_repr", .ok (st "r")), ("repr", .ok (st "q")), ("issubclass", no), ("self._formatMessage", o 8), ("self.fail", .error AS)]) (by decide +kernel)
/-- It is assertNotIsSubclass. -/
theorem assertIsSubclass_wrong4 : ¬AssertIsSubclassL (fun a => assertNotIsSubclassU a.1.1 a.1.2 (dflt a.2 .none)) := assertIsSubclass_wrong (.obj 1, V.list [.obj 2, .obj 3]) none (by_ [("safe_repr", .ok (st "r")), ("repr", .ok (st "q")), ("issubclass", no), ("self._formatMessage", o 8), ("self.fail", .error AS)]) (by decide +kernel)
/-- A tuple is told as one class. -/
theorem assertIsSubclass_wrong5 : ¬AssertIsSubclassL (fun a => do if (← askM "issubclass" a.1.1 a.1.2) = true then return .none else do let x ← reprM a.1.1; let b ← reprM a.1.2; failWith (dflt a.2 .none) (x ++ (cs " is not a subclass of " ++ b))) := assertIsSubclass_wrong (.obj 1, V.list [.obj 2, .obj 3]) none (by_ [("safe_repr", .ok (st "r")), ("repr", .ok (st "q")), ("issubclass", no), ("self._formatMessage", o 8), ("self.fail", .error AS)]) (by decide +kernel)
/-- The TypeError ends with the failure. -/
theorem assertIsSubclass_wrong6 : ¬AssertIsSubclassL (fun a => tryX (assertIsSubclassU a.1.1 a.1.2 (dflt a.2 .none)) ["TypeError"] fun _ => return .none) := assertIsSubclass_wrong (.int 1, .obj 2) none (by_ [("issubclass", .error TE), ("isinstance", no)]) (by decide +kernel)
/-- What is no class is not told. -/
theorem assertIsSubclass_wrong7 : ¬AssertIsSubclassL (fun a => do let r ← askM "issubclass" a.1.1 a.1.2; if r = true then return .none else assertIsSubclassU a.1.1 a.1.2 (dflt a.2 .none)) := assertIsSubclass_wrong (.int 1, .obj 2) none (by_ [("issubclass", .error TE), ("isinstance", no)]) (by decide +kernel)

/-! ### assertNotIsSubclass -/
def AssertNotIsSubclassL (p : (V × V) × Option V → M V) : Prop := Obeys (OptMsg fun a m => AssertNotIsSubclassAt a.1 a.2 m) p
theorem assertNotIsSubclass_iffs : ∀ (a : (V × V)) m w s y, (fun (a : (V × V)) m => AssertNotIsSubclassAt a.1 a.2 m) a m w s y ↔ y = (fun (a : (V × V)) m => assertNotIsSubclassU a.1 a.2 m) a m w s := fun _ _ _ _ _ => assertNotIsSubclass_iff
theorem assertNotIsSubclass_law : AssertNotIsSubclassL fun a => (fun (a : (V × V)) m => assertNotIsSubclassU a.1 a.2 m) a.1 (dflt a.2 .none) := optMsg_law assertNotIsSubclass_iffs
theorem assertNotIsSubclass_wrong {p} (a m w) (d : look [] (p (a, m) w (have_ [])) ≠ look [] ((fun (a : (V × V)) m => assertNotIsSubclassU a.1 a.2 m) a (dflt m .none) w (have_ []))) : ¬AssertNotIsSubclassL p := optMsg_wrong assertNotIsSubclass_iffs a m w _ d
/-- The message of the user is not looked at. -/
theorem assertNotIsSubclass_wrong1 : ¬AssertNotIsSubclassL (fun a => (fun (a : (V × V)) m => assertNotIsSubclassU a.1 a.2 m) a.1 .none) := assertNotIsSubclass_wrong (.obj 1, .obj 2) (some (.obj 9)) (by_ [("safe_repr", .ok (st "r")), ("repr", .ok (st "q")), ("issubclass", yes), ("self._formatMessage", o 8), ("self.fail", .error AS)]) (by decide +kernel)
/-- Without a message there is an empty one. -/
theorem assertNotIsSubclass_wrong2 : ¬AssertNotIsSubclassL (fun a => (fun (a : (V × V)) m => assertNotIsSubclassU a.1 a.2 m) a.1 (dflt a.2 (.str []))) := assertNotIsSubclass_wrong (.obj 1, .obj 2) none (by_ [("safe_repr", .ok (st "r")), ("repr", .ok (st "q")), ("issubclass", yes), ("self._formatMessage", o 8), ("self.fail", .error AS)]) (by decide +kernel)
/-- The failure is not told. -/
theorem assertNotIsSubclass_wrong3 : ¬AssertNotIsSubclassL (fun a => quiet ((fun (a : (V × V)) m => assertNotIsSubclassU a.1 a.2 m) a.1 (dflt a.2 .none))) := assertNotIsSubclass_wrong (.obj 1, .obj 2) none (by_ [("safe_repr", .ok (st "r")), ("repr", .ok (st "q")), ("issubclass", yes), ("self._formatMessage", o 8), ("self.fail", .error AS)]) (by decide +kernel)
/-- It is assertIsSubclass. -/
theorem assertNotIsSubclass_wrong4 : ¬AssertNotIsSubclassL (fun a => assertIsSubclassU a.1.1 a.1.2 (dflt a.2 .none)) := assertNotIsSubclass_wrong (.obj 1, V.list [.obj 2, .obj 3]) none (by_ [("safe_repr", .ok (st "r")), ("repr", .ok (st "q")), ("issubclass", yes), ("self._formatMessage", o 8), ("self.fail", .error AS)]) (by decide +kernel)
/-- The whole tuple is told. -/
theorem assertNotIsSubclass_wrong5 : ¬AssertNotIsSubclassL (fun a => do if (← askM "issubclass" a.1.1 a.1.2) = false then return .none else do let x ← reprM a.1.1; let b ← reprM a.1.2; failWith (dflt a.2 .none) (x ++ (cs " is a subclass of " ++ b))) := assertNotIsSubclass_wrong (.obj 1, V.list [.obj 2, .obj 3]) none (by_ [("safe_repr", .ok (st "r")), ("repr", .ok (st "q")), ("issubclass", yes), ("self._formatMessage", o 8), ("self.fail", .error AS)]) (by decide +kernel)
/-- The last member that fits is told. -/
theorem assertNotIsSubclass_wrong6 : ¬AssertNotIsSubclassL (fun a => do if (← askM "issubclass" a.1.1 a.1.2) = false then return .none else do let c ← firstWhere (askM "issubclass" a.1.1) (membersOf a.1.2).reverse a.1.2; let x ← reprM a.1.1; let b ← reprM c; failWith (dflt a.2 .none) (x ++ (cs " is a subclass of " ++ b))) := assertNotIsSubclass_wrong (.obj 1, V.list [.obj 2, .obj 3]) none (by_ [("safe_repr", .ok (st "r")), ("repr", .ok (st "q")), ("issubclass", yes), ("self._formatMessage", o 8), ("self.fail", .error AS)]) (by decide +kernel)
/-- The TypeError ends with the failure. -/
theorem assertNotIsSubclass_wrong7 : ¬AssertNotIsSubclassL (fun a => tryX (assertNotIsSubclassU a.1.1 a.1.2 (dflt a.2 .none)) ["TypeError"] fun _ => return .none) := assertNotIsSubclass_wrong (.int 1, .obj 2) none (by_ [("issubclass", .error TE), ("isinstance", no)]) (by decide +kernel)
/-- What is no class is not told. -/
theorem assertNotIsSubclass_wrong8 : ¬AssertNotIsSubclassL (fun a => do let r ← askM "issubclass" a.1.1 a.1.2; if r = false then return .none else assertNotIsSubclassU a.1.1 a.1.2 (dflt a.2 .none)) := assertNotIsSubclass_wrong (.int 1, .obj 2) none (by_ [("issubclass", .error TE), ("isinstance", no)]) (by decide +kernel)

/-! ### assertHasAttr -/
def AssertHasAttrL (p : (V × V) × Option V → M V) : Prop := Obeys (OptMsg fun a m => HasLikeAt true " has no attribute " a.1 a.2 m) p
theorem assertHasAttr_iffs : ∀ (a : (V × V)) m w s y, (fun (a : (V × V)) m => HasLikeAt true " has no attribute " a.1 a.2 m) a m w s y ↔ y = (fun (a : (V × V)) m => assertHasAttrU a.1 a.2 m) a m w s := fun _ _ _ _ _ => hasLike_iff
theorem assertHasAttr_law : AssertHasAttrL fun a => (fun (a : (V × V)) m => assertHasAttrU a.1 a.2 m) a.1 (dflt a.2 .none) := optMsg_law assertHasAttr_iffs
theorem assertHasAttr_wrong {p} (a m w) (d : look [] (p (a, m) w (have_ [])) ≠ look [] ((fun (a : (V × V)) m => assertHasAttrU a.1 a.2 m) a (dflt m .none) w (have_ []))) : ¬AssertHasAttrL p := optMsg_wrong assertHasAttr_iffs a m w _ d
/-- The message of the user is not looked at. -/
theorem assertHasAttr_wrong1 : ¬AssertHasAttrL (fun a => (fun (a : (V × V)) m => assertHasAttrU a.1 a.2 m) a.1 .none) := assertHasAttr_wrong (.obj 1, .str (cs "x")) (some (.obj 9)) (tell [no, no, no, o 2, .ok (st "K"), o 8, .error AS]) (by decide +kernel)
/-- Without a message there is an empty one. -/
theorem assertHasAttr_wrong2 : ¬AssertHasAttrL (fun a => (fun (a : (V × V)) m => assertHasAttrU a.1 a.2 m) a.1 (dflt a.2 (.str []))) := assertHasAttr_wrong (.obj 1, .str (cs "x")) none (tell [no, no, no, o 2, .ok (st "K"), o 8, .error AS]) (by decide +kernel)
/-- The failure is not told. -/
theorem assertHasAttr_wrong3 : ¬AssertHasAttrL (fun a => quiet ((fun (a : (V × V)) m => assertHasAttrU a.1 a.2 m) a.1 (dflt a.2 .none))) := assertHasAttr_wrong (.obj 1, .str (cs "x")) none (tell [no, no, no, o 2, .ok (st "K"), o 8, .error AS]) (by decide +kernel)
/-- It is assertNotHasAttr. -/
theorem assertHasAttr_wrong4 : ¬AssertHasAttrL (fun a => assertNotHasAttrU a.1.1 a.1.2 (dflt a.2 .none)) := assertHasAttr_wrong (.obj 1, .str (cs "x")) none (tell [no]) (by decide +kernel)
/-- A module is an object as others. -/
theorem assertHasAttr_wrong5 : ¬AssertHasAttrL (fun a => do if (← askM "hasattr" a.1.1 a.1.2) = true then return .none else do let t ← reprM (← readP (← call "type" [a.1.1]) "__name__"); failWith (dflt a.2 .none) (t ++ (cs " object" ++ (cs " has no attribute " ++ (← reprM a.1.2))))) := assertHasAttr_wrong (.obj 1, .str (cs "x")) none (tell [no, yes, .ok (st "m"), o 8, .error AS]) (by decide +kernel)
/-- A class is told as a module. -/
theorem assertHasAttr_wrong6 : ¬AssertHasAttrL (fun a => do if (← askM "hasattr" a.1.1 a.1.2) = true then return .none else do let _ ← askM "isinstance" a.1.1 (cls "ModuleType"); let _ ← askM "isinstance" a.1.1 (cls "type"); let t ← reprM (← readP a.1.1 "__name__"); failWith (dflt a.2 .none) (cs "module " ++ (t ++ (cs " has no attribute " ++ (← reprM a.1.2))))) := assertHasAttr_wrong (.obj 1, .str (cs "x")) none (tell [no, no, yes, .ok (st "m"), o 8, .error AS]) (by decide +kernel)

/-! ### assertNotHasAttr -/
def AssertNotHasAttrL (p : (V × V) × Option V → M V) : Prop := Obeys (OptMsg fun a m => HasLikeAt false " has unexpected attribute " a.1 a.2 m) p
theorem assertNotHasAttr_iffs : ∀ (a : (V × V)) m w s y, (fun (a : (V × V)) m => HasLikeAt false " has unexpected attribute " a.1 a.2 m) a m w s y ↔ y = (fun (a : (V × V)) m => assertNotHasAttrU a.1 a.2 m) a m w s := fun _ _ _ _ _ => hasLike_iff
theorem assertNotHasAttr_law : AssertNotHasAttrL fun a => (fun (a : (V × V)) m => assertNotHasAttrU a.1 a.2 m) a.1 (dflt a.2 .none) := optMsg_law assertNotHasAttr_iffs
theorem assertNotHasAttr_wrong {p} (a m w) (d : look [] (p (a, m) w (have_ [])) ≠ look [] ((fun (a : (V × V)) m => assertNotHasAttrU a.1 a.2 m) a (dflt m .none) w (have_ []))) : ¬AssertNotHasAttrL p := optMsg_wrong assertNotHasAttr_iffs a m w _ d
/-- The message of the user is not looked at. -/
theorem assertNotHasAttr_wrong1 : ¬AssertNotHasAttrL (fun a => (fun (a : (V × V)) m => assertNotHasAttrU a.1 a.2 m) a.1 .none) := assertNotHasAttr_wrong (.obj 1, .str (cs "x")) (some (.obj 9)) (tell [yes, no, no, o 2, .ok (st "K"), o 8, .error AS]) (by decide +kernel)
/-- Without a message there is an empty one. -/
theorem assertNotHasAttr_wrong2 : ¬AssertNotHasAttrL (fun a => (fun (a : (V × V)) m => assertNotHasAttrU a.1 a.2 m) a.1 (dflt a.2 (.str []))) := assertNotHasAttr_wrong (.obj 1, .str (cs "x")) none (tell [yes, no, no, o 2, .ok (st "K"), o 8, .error AS]) (by decide +kernel)
/-- The failure is not told. -/
theorem assertNotHasAttr_wrong3 : ¬AssertNotHasAttrL (fun a => quiet ((fun (a : (V × V)) m => assertNotHasAttrU a.1 a.2 m) a.1 (dflt a.2 .none))) := assertNotHasAttr_wrong (.obj 1, .str (cs "x")) none (tell [yes, no, no, o 2, .ok (st "K"), o 8, .error AS]) (by decide +kernel)
/-- It is assertHasAttr. -/
theorem assertNotHasAttr_wrong4 : ¬AssertNotHasAttrL (fun a => assertHasAttrU a.1.1 a.1.2 (dflt a.2 .none)) := assertNotHasAttr_wrong (.obj 1, .str (cs "x")) none (tell [yes]) (by decide +kernel)
/-- A module is an object as others. -/
theorem assertNotHasAttr_wrong5 : ¬AssertNotHasAttrL (fun a => do if (← askM "hasattr" a.1.1 a.1.2) = false then return .none else do let t ← reprM (← readP (← call "type" [a.1.1]) "__name__"); failWith (dflt a.2 .none) (t ++ (cs " object" ++ (cs " has unexpected attribute " ++ (← reprM a.1.2))))) := assertNotHasAttr_wrong (.obj 1, .str (cs "x")) none (tell [yes, yes, .ok (st "m"), o 8, .error AS]) (by decide +kernel)
/-- A class is told as a module. -/
theorem assertNotHasAttr_wrong6 : ¬AssertNotHasAttrL (fun a => do if (← askM "hasattr" a.1.1 a.1.2) = false then return .none else do let _ ← askM "isinstance" a.1.1 (cls "ModuleType"); let _ ← askM "isinstance" a.1.1 (cls "type"); let t ← reprM (← readP a.1.1 "__name__"); failWith (dflt a.2 .none) (cs "module " ++ (t ++ (cs " has unexpected attribute " ++ (← reprM a.1.2))))) := assertNotHasAttr_wrong (.obj 1, .str (cs "x")) none (tell [yes, no, yes, .ok (st "m"), o 8, .error AS]) (by decide +kernel)

/-! ### assertRegex -/
def AssertRegexL (p : (T × V × V) × Option V → M V) : Prop := Obeys (OptMsg fun a m => AssertRegexAt a.1 a.2.1 a.2.2 m) p
theorem assertRegex_iffs : ∀ (a : (T × V × V)) m w s y, (fun (a : (T × V × V)) m => AssertRegexAt a.1 a.2.1 a.2.2 m) a m w s y ↔ y = (fun (a : (T × V × V)) m => assertRegexU a.1 a.2.1 a.2.2 m) a m w s := fun _ _ _ _ _ => assertRegex_iff
theorem assertRegex_law : AssertRegexL fun a => (fun (a : (T × V × V)) m => assertRegexU a.1 a.2.1 a.2.2 m) a.1 (dflt a.2 .none) := optMsg_law assertRegex_iffs
theorem assertRegex_wrong {p} (a m w) (d : look [] (p (a, m) w (have_ [("self.failureException", .obj 7)])) ≠ look [] ((fun (a : (T × V × V)) m => assertRegexU a.1 a.2.1 a.2.2 m) a (dflt m .none) w (have_ [("self.failureException", .obj 7)]))) : ¬AssertRegexL p := optMsg_wrong assertRegex_iffs a m w _ d
/-- The message of the user is not looked at. -/
theorem assertRegex_wrong1 : ¬AssertRegexL (fun a => (fun (a : (T × V × V)) m => assertRegexU a.1 a.2.1 a.2.2 m) a.1 .none) := assertRegex_wrong (C1, .str (cs "abc"), .obj 1) (some (.obj 9)) (tell [no, o 2, ok, .ok (st "p"), o 8, ax AS]) (by decide +kernel)
/-- Without a message there is an empty one. -/
theorem assertRegex_wrong2 : ¬AssertRegexL (fun a => (fun (a : (T × V × V)) m => assertRegexU a.1 a.2.1 a.2.2 m) a.1 (dflt a.2 (.str []))) := assertRegex_wrong (C1, .str (cs "abc"), .obj 1) none (tell [no, o 2, ok, .ok (st "p"), o 8, ax AS]) (by decide +kernel)
/-- The failure is not told. -/
theorem assertRegex_wrong3 : ¬AssertRegexL (fun a => quiet ((fun (a : (T × V × V)) m => assertRegexU a.1 a.2.1 a.2.2 m) a.1 (dflt a.2 .none))) := assertRegex_wrong (C1, .str (cs "abc"), .obj 1) none (tell [no, o 2, ok, .ok (st "p"), o 8, ax AS]) (by decide +kernel)
/-- An empty text is compiled too. -/
theorem assertRegex_wrong4 : ¬AssertRegexL (fun a => do if (← askM "isinstance" a.1.2.2 textTypes) = true then do let r ← call "re.compile" [a.1.2.2]; if (← truthM (← callV (← readP r "search") [a.1.2.1])) = true then return .none else raise emptyRegex else assertRegexU a.1.1 a.1.2.1 a.1.2.2 (dflt a.2 .none)) := assertRegex_wrong (C1, .str (cs "abc"), .str []) none (tell [yes, o 1, o 2, o 3, yes]) (by decide +kernel)
/-- Only the begin of the text is looked at. -/
theorem assertRegex_wrong5 : ¬AssertRegexL (fun a => altered (fun c => match c.args with | [r, .str n] => if n = cs "search" then { c with args := [r, .str (cs "match")] } else c | _ => c) (assertRegexU a.1.1 a.1.2.1 a.1.2.2 (dflt a.2 .none))) := assertRegex_wrong (C1, .str (cs "abc"), .obj 1) none (tell [no, o 2, o 3, yes]) (by decide +kernel)
/-- It is assertNotRegex. -/
theorem assertRegex_wrong6 : ¬AssertRegexL (fun a => assertNotRegexU a.1.1 a.1.2.1 a.1.2.2 (dflt a.2 .none)) := assertRegex_wrong (C1, .str (cs "abc"), .obj 1) none (tell [no, o 2, ok, .ok (st "p"), o 8, ax AS]) (by decide +kernel)

/-! ### assertNotRegex -/
def AssertNotRegexL (p : (T × V × V) × Option V → M V) : Prop := Obeys (OptMsg fun a m => AssertNotRegexAt a.1 a.2.1 a.2.2 m) p
theorem assertNotRegex_iffs : ∀ (a : (T × V × V)) m w s y, (fun (a : (T × V × V)) m => AssertNotRegexAt a.1 a.2.1 a.2.2 m) a m w s y ↔ y = (fun (a : (T × V × V)) m => assertNotRegexU a.1 a.2.1 a.2.2 m) a m w s := fun _ _ _ _ _ => assertNotRegex_iff
theorem assertNotRegex_law : AssertNotRegexL fun a => (fun (a : (T × V × V)) m => assertNotRegexU a.1 a.2.1 a.2.2 m) a.1 (dflt a.2 .none) := optMsg_law assertNotRegex_iffs
theorem assertNotRegex_wrong {p} (a m w) (d : look [] (p (a, m) w (have_ [("self.failureException", .obj 7)])) ≠ look [] ((fun (a : (T × V × V)) m => assertNotRegexU a.1 a.2.1 a.2.2 m) a (dflt m .none) w (have_ [("self.failureException", .obj 7)]))) : ¬AssertNotRegexL p := optMsg_wrong assertNotRegex_iffs a m w _ d
/-- The message of the user is not looked at. -/
theorem assertNotRegex_wrong1 : ¬AssertNotRegexL (fun a => (fun (a : (T × V × V)) m => assertNotRegexU a.1 a.2.1 a.2.2 m) a.1 .none) := assertNotRegex_wrong (C1, .str (cs "abc"), .obj 1) (some (.obj 9)) (tell [no, o 2, .ok (.obj 3), yes, o 4, .ok (.int 1), o 5, .ok (.int 2), .ok (st "p"), o 8, ax AS]) (by decide +kernel)
/-- Without a message there is an empty one. -/
theorem assertNotRegex_wrong2 : ¬AssertNotRegexL (fun a => (fun (a : (T × V × V)) m => assertNotRegexU a.1 a.2.1 a.2.2 m) a.1 (dflt a.2 (.str []))) := assertNotRegex_wrong (C1, .str (cs "abc"), .obj 1) none (tell [no, o 2, .ok (.obj 3), yes, o 4, .ok (.int 1), o 5, .ok (.int 2), .ok (st "p"), o 8, ax AS]) (by decide +kernel)
/-- The failure is not told. -/
theorem assertNotRegex_wrong3 : ¬AssertNotRegexL (fun a => quiet ((fun (a : (T × V × V)) m => assertNotRegexU a.1 a.2.1 a.2.2 m) a.1 (dflt a.2 .none))) := assertNotRegex_wrong (C1, .str (cs "abc"), .obj 1) none (tell [no, o 2, .ok (.obj 3), yes, o 4, .ok (.int 1), o 5, .ok (.int 2), .ok (st "p"), o 8, ax AS]) (by decide +kernel)
/-- An empty regex is refused. -/
theorem assertNotRegex_wrong4 : ¬AssertNotRegexL (fun a => do if (← askM "isinstance" a.1.2.2 textTypes) = true ∧ a.1.2.2 = .str [] then raise emptyRegex else assertNotRegexU a.1.1 a.1.2.1 a.1.2.2 (dflt a.2 .none)) := assertNotRegex_wrong (C1, .str (cs "abc"), .str []) none (tell [yes, o 1, o 2, ok]) (by decide +kernel)
/-- The whole text is told in the place of the piece. -/
theorem assertNotRegex_wrong5 : ¬AssertNotRegexL (fun a => do let _ ← askM "isinstance" a.1.2.2 textTypes; let m ← callV (← readP a.1.2.2 "search") [a.1.2.1]; let _ ← truthM m; let i ← callV (← readP m "start"); let j ← callV (← readP m "end"); let x ← reprM (← slice a.1.2.1 i j); let p ← reprM (← readP a.1.2.2 "pattern"); let t ← reprM a.1.2.1; raiseWith a.1.1 (dflt a.2 .none) (cs "Regex matched: " ++ (t ++ (cs " matches " ++ (p ++ (cs " in " ++ t)))))) := assertNotRegex_wrong (C1, .str (cs "abc"), .obj 1) none (tell [no, o 2, .ok (.obj 3), yes, o 4, .ok (.int 1), o 5, .ok (.int 2), .ok (st "p"), o 8, ax AS]) (by decide +kernel)
/-- The piece and the pattern change places. -/
theorem assertNotRegex_wrong6 : ¬AssertNotRegexL (fun a => do let _ ← askM "isinstance" a.1.2.2 textTypes; let m ← callV (← readP a.1.2.2 "search") [a.1.2.1]; let _ ← truthM m; let i ← callV (← readP m "start"); let j ← callV (← readP m "end"); let x ← reprM (← slice a.1.2.1 i j); let p ← reprM (← readP a.1.2.2 "pattern"); let t ← reprM a.1.2.1; raiseWith a.1.1 (dflt a.2 .none) (cs "Regex matched: " ++ (p ++ (cs " matches " ++ (x ++ (cs " in " ++ t)))))) := assertNotRegex_wrong (C1, .str (cs "abc"), .obj 1) none (tell [no, o 2, .ok (.obj 3), yes, o 4, .ok (.int 1), o 5, .ok (.int 2), .ok (st "p"), o 8, ax AS]) (by decide +kernel)

/-! ### tailTypeCheck -/
def TailTypeCheckL (p : (V × V × V) → M V) : Prop := Obeys (fun a => TailTypeCheckAt a.1 a.2.1 a.2.2) p
theorem tailTypeCheck_law : TailTypeCheckL fun a => tailTypeCheck a.1 a.2.1 a.2.2 := obeys fun _ _ _ _ => tailTypeCheck_iff
theorem tailTypeCheck_wrong {p} (a w) (d : look [] (p a w (have_ [])) ≠ look [] ((fun a : (V × V × V) => tailTypeCheck a.1 a.2.1 a.2.2) a w (have_ []))) : ¬TailTypeCheckL p := not_obeys (At := fun a : (V × V × V) => TailTypeCheckAt a.1 a.2.1 a.2.2) (f := fun a : (V × V × V) => tailTypeCheck a.1 a.2.1 a.2.2) (fun _ _ _ _ => tailTypeCheck_iff) [] a w _ d
/-- Only the first of a tuple is looked at. -/
theorem tailTypeCheck_wrong1 : ¬TailTypeCheckL (fun a => tailCheck a.1 a.2.2 ((if isTuple a.2.1 = true then membersOf a.2.1 else [a.2.1]).take 1)) := tailTypeCheck_wrong (.obj 1, V.list [.int 5, .obj 2], .obj 9) (tell [no, no, yes, no, o 3, .ok (st "K"), o 8, .error AS]) (by decide +kernel)
/-- The message is dropped. -/
theorem tailTypeCheck_wrong2 : ¬TailTypeCheckL (fun a => tailTypeCheck a.1 a.2.1 .none) := tailTypeCheck_wrong (.obj 1, V.list [.int 5, .obj 2], .obj 9) (tell [no, no, yes, no, o 3, .ok (st "K"), o 8, .error AS]) (by decide +kernel)
/-- One that is no tuple is not looked at. -/
theorem tailTypeCheck_wrong3 : ¬TailTypeCheckL (fun a => tailCheck a.1 a.2.2 (membersOf a.2.1)) := tailTypeCheck_wrong (.obj 1, .obj 2, .obj 9) (tell [yes, no, o 3, .ok (st "K"), o 8, .error AS]) (by decide +kernel)
/-- Bytes are told as str. -/
theorem tailTypeCheck_wrong4 : ¬TailTypeCheckL (fun a => altered (fun c => match c.args with | [m, .str t] => { c with args := [m, .str (cs "Expected str, not " ++ t.drop 20)] } | _ => c) (tailTypeCheck a.1 a.2.1 a.2.2)) := tailTypeCheck_wrong (.obj 1, .obj 2, .obj 9) (tell [no, yes, no, o 3, .ok (st "K"), o 8, .error AS]) (by decide +kernel)

/-! ### assertStartsWith -/
def AssertStartsWithL (p : (V × V) × Option V → M V) : Prop := Obeys (OptMsg fun a m => EdgeLikeAt "startswith" " doesn't start with " " doesn't start with any of " a.1 a.2 m) p
theorem assertStartsWith_iffs : ∀ (a : (V × V)) m w s y, (fun (a : (V × V)) m => EdgeLikeAt "startswith" " doesn't start with " " doesn't start with any of " a.1 a.2 m) a m w s y ↔ y = (fun (a : (V × V)) m => assertStartsWithU a.1 a.2 m) a m w s := fun _ _ _ _ _ => edgeLike_iff (verb := "start")
theorem assertStartsWith_law : AssertStartsWithL fun a => (fun (a : (V × V)) m => assertStartsWithU a.1 a.2 m) a.1 (dflt a.2 .none) := optMsg_law assertStartsWith_iffs
theorem assertStartsWith_wrong {p} (a m w) (d : look [] (p (a, m) w (have_ [])) ≠ look [] ((fun (a : (V × V)) m => assertStartsWithU a.1 a.2 m) a (dflt m .none) w (have_ []))) : ¬AssertStartsWithL p := optMsg_wrong assertStartsWith_iffs a m w _ d
/-- The message of the user is not looked at. -/
theorem assertStartsWith_wrong1 : ¬AssertStartsWithL (fun a => (fun (a : (V × V)) m => assertStartsWithU a.1 a.2 m) a.1 .none) := assertStartsWith_wrong (.str (cs "ab"), .str (cs "c")) (some (.obj 9)) (aF) (by decide +kernel)
/-- Without a message there is an empty one. -/
theorem assertStartsWith_wrong2 : ¬AssertStartsWithL (fun a => (fun (a : (V × V)) m => assertStartsWithU a.1 a.2 m) a.1 (dflt a.2 (.str []))) := assertStartsWith_wrong (.str (cs "ab"), .str (cs "c")) none (aF) (by decide +kernel)
/-- The failure is not told. -/
theorem assertStartsWith_wrong3 : ¬AssertStartsWithL (fun a => quiet ((fun (a : (V × V)) m => assertStartsWithU a.1 a.2 m) a.1 (dflt a.2 .none))) := assertStartsWith_wrong (.str (cs "ab"), .str (cs "c")) none (aF) (by decide +kernel)
/-- It is assertNotStartsWith. -/
theorem assertStartsWith_wrong4 : ¬AssertStartsWithL (fun a => assertNotStartsWithU a.1.1 a.1.2 (dflt a.2 .none)) := assertStartsWith_wrong (.str (cs "ab"), .str (cs "c")) none (aF) (by decide +kernel)
/-- It is assertEndsWith. -/
theorem assertStartsWith_wrong5 : ¬AssertStartsWithL (fun a => assertEndsWithU a.1.1 a.1.2 (dflt a.2 .none)) := assertStartsWith_wrong (.str (cs "ab"), .str (cs "a")) none (aF) (by decide +kernel)
/-- The type of the arguments is not looked into. -/
theorem assertStartsWith_wrong6 : ¬AssertStartsWithL (fun a => do let r ← edgeM "startswith" a.1.1 a.1.2; if r = true then return .none else assertStartsWithU a.1.1 a.1.2 (dflt a.2 .none)) := assertStartsWith_wrong (.str (cs "ab"), .int 5) none (aF) (by decide +kernel)
/-- An AttributeError goes on at once. -/
theorem assertStartsWith_wrong7 : ¬AssertStartsWithL (fun a => do match ← tryE (edgeM "startswith" a.1.1 a.1.2) ["AttributeError"] with | .inl e => raise e | .inr _ => assertStartsWithU a.1.1 a.1.2 (dflt a.2 .none)) := assertStartsWith_wrong (.none, .str []) none (aF) (by decide +kernel)
/-- The object is told at full length. -/
theorem assertStartsWith_wrong8 : ¬AssertStartsWithL (fun a => altered (fun c => { c with kw := [] }) (assertStartsWithU a.1.1 a.1.2 (dflt a.2 .none))) := assertStartsWith_wrong (.str (cs "ab"), .str (cs "c")) none (aF) (by decide +kernel)
/-- A tuple is told as one text. -/
theorem assertStartsWith_wrong9 : ¬AssertStartsWithL (fun a => do let _ ← call "safe_repr" [a.1.1] [(cs "short", .bool true)]; let _ ← call "safe_repr" [a.1.2]; failWith (dflt a.2 .none) (cs "r doesn't start with r")) := assertStartsWith_wrong (.str (cs "ab"), V.list [.str (cs "x")]) none (aF) (by decide +kernel)

/-! ### assertNotStartsWith -/
def AssertNotStartsWithL (p : (V × V) × Option V → M V) : Prop := Obeys (OptMsg fun a m => NotEdgeLikeAt "startswith" " starts with " a.1 a.2 m) p
theorem assertNotStartsWith_iffs : ∀ (a : (V × V)) m w s y, (fun (a : (V × V)) m => NotEdgeLikeAt "startswith" " starts with " a.1 a.2 m) a m w s y ↔ y = (fun (a : (V × V)) m => assertNotStartsWithU a.1 a.2 m) a m w s := fun _ _ _ _ _ => notEdgeLike_iff (verb := "start")
theorem assertNotStartsWith_law : AssertNotStartsWithL fun a => (fun (a : (V × V)) m => assertNotStartsWithU a.1 a.2 m) a.1 (dflt a.2 .none) := optMsg_law assertNotStartsWith_iffs
theorem assertNotStartsWith_wrong {p} (a m w) (d : look [] (p (a, m) w (have_ [])) ≠ look [] ((fun (a : (V × V)) m => assertNotStartsWithU a.1 a.2 m) a (dflt m .none) w (have_ []))) : ¬AssertNotStartsWithL p := optMsg_wrong assertNotStartsWith_iffs a m w _ d
/-- The message of the user is not looked at. -/
theorem assertNotStartsWith_wrong1 : ¬AssertNotStartsWithL (fun a => (fun (a : (V × V)) m => assertNotStartsWithU a.1 a.2 m) a.1 .none) := assertNotStartsWith_wrong (.str (cs "ab"), .str (cs "a")) (some (.obj 9)) (aF) (by decide +kernel)
/-- Without a message there is an empty one. -/
theorem assertNotStartsWith_wrong2 : ¬AssertNotStartsWithL (fun a => (fun (a : (V × V)) m => assertNotStartsWithU a.1 a.2 m) a.1 (dflt a.2 (.str []))) := assertNotStartsWith_wrong (.str (cs "ab"), .str (cs "a")) none (aF) (by decide +kernel)
/-- The failure is not told. -/
theorem assertNotStartsWith_wrong3 : ¬AssertNotStartsWithL (fun a => quiet ((fun (a : (V × V)) m => assertNotStartsWithU a.1 a.2 m) a.1 (dflt a.2 .none))) := assertNotStartsWith_wrong (.str (cs "ab"), .str (cs "a")) none (aF) (by decide +kernel)
/-- It is assertStartsWith. -/
theorem assertNotStartsWith_wrong4 : ¬AssertNotStartsWithL (fun a => assertStartsWithU a.1.1 a.1.2 (dflt a.2 .none)) := assertNotStartsWith_wrong (.str (cs "ab"), .str (cs "a")) none (aF) (by decide +kernel)
/-- It is assertNotEndsWith. -/
theorem assertNotStartsWith_wrong5 : ¬AssertNotStartsWithL (fun a => assertNotEndsWithU a.1.1 a.1.2 (dflt a.2 .none)) := assertNotStartsWith_wrong (.str (cs "ab"), .str (cs "a")) none (aF) (by decide +kernel)
/-- The type of the arguments is not looked into. -/
theorem assertNotStartsWith_wrong6 : ¬AssertNotStartsWithL (fun a => do let r ← edgeM "startswith" a.1.1 a.1.2; if r = false then return .none else assertNotStartsWithU a.1.1 a.1.2 (dflt a.2 .none)) := assertNotStartsWith_wrong (.str (cs "ab"), .int 5) none (aF) (by decide +kernel)
/-- An AttributeError goes on at once. -/
theorem assertNotStartsWith_wrong7 : ¬AssertNotStartsWithL (fun a => do match ← tryE (edgeM "startswith" a.1.1 a.1.2) ["AttributeError"] with | .inl e => raise e | .inr _ => assertNotStartsWithU a.1.1 a.1.2 (dflt a.2 .none)) := assertNotStartsWith_wrong (.none, .str []) none (aF) (by decide +kernel)
/-- The object is told at full length. -/
theorem assertNotStartsWith_wrong8 : ¬AssertNotStartsWithL (fun a => altered (fun c => { c with kw := [] }) (assertNotStartsWithU a.1.1 a.1.2 (dflt a.2 .none))) := assertNotStartsWith_wrong (.str (cs "ab"), .str (cs "a")) none (aF) (by decide +kernel)
/-- The whole tuple is told. -/
theorem assertNotStartsWith_wrong9 : ¬AssertNotStartsWithL (fun a => do let _ ← call "safe_repr" [a.1.1] [(cs "short", .bool true)]; let _ ← call "safe_repr" [a.1.2]; failWith (dflt a.2 .none) (cs "r starts with r")) := assertNotStartsWith_wrong (.str (cs "ab"), V.list [.str (cs "x"), .str (cs "a")]) none (aF) (by decide +kernel)

/-! ### assertEndsWith -/
def AssertEndsWithL (p : (V × V) × Option V → M V) : Prop := Obeys (OptMsg fun a m => EdgeLikeAt "endswith" " doesn't end with " " doesn't end with any of " a.1 a.2 m) p
theorem assertEndsWith_iffs : ∀ (a : (V × V)) m w s y, (fun (a : (V × V)) m => EdgeLikeAt "endswith" " doesn't end with " " doesn't end with any of " a.1 a.2 m) a m w s y ↔ y = (fun (a : (V × V)) m => assertEndsWithU a.1 a.2 m) a m w s := fun _ _ _ _ _ => edgeLike_iff (verb := "end")
theorem assertEndsWith_law : AssertEndsWithL fun a => (fun (a : (V × V)) m => assertEndsWithU a.1 a.2 m) a.1 (dflt a.2 .none) := optMsg_law assertEndsWith_iffs
theorem assertEndsWith_wrong {p} (a m w) (d : look [] (p (a, m) w (have_ [])) ≠ look [] ((fun (a : (V × V)) m => assertEndsWithU a.1 a.2 m) a (dflt m .none) w (have_ []))) : ¬AssertEndsWithL p := optMsg_wrong assertEndsWith_iffs a m w _ d
/-- The message of the user is not looked at. -/
theorem assertEndsWith_wrong1 : ¬AssertEndsWithL (fun a => (fun (a : (V × V)) m => assertEndsWithU a.1 a.2 m) a.1 .none) := assertEndsWith_wrong (.str (cs "ab"), .str (cs "c")) (some (.obj 9)) (aF) (by decide +kernel)
/-- Without a message there is an empty one. -/
theorem assertEndsWith_wrong2 : ¬AssertEndsWithL (fun a => (fun (a : (V × V)) m => assertEndsWithU a.1 a.2 m) a.1 (dflt a.2 (.str []))) := assertEndsWith_wrong (.str (cs "ab"), .str (cs "c")) none (aF) (by decide +kernel)
/-- The failure is not told. -/
theorem assertEndsWith_wrong3 : ¬AssertEndsWithL (fun a => quiet ((fun (a : (V × V)) m => assertEndsWithU a.1 a.2 m) a.1 (dflt a.2 .none))) := assertEndsWith_wrong (.str (cs "ab"), .str (cs "c")) none (aF) (by decide +kernel)
/-- It is assertNotEndsWith. -/
theorem assertEndsWith_wrong4 : ¬AssertEndsWithL (fun a => assertNotEndsWithU a.1.1 a.1.2 (dflt a.2 .none)) := assertEndsWith_wrong (.str (cs "ab"), .str (cs "c")) none (aF) (by decide +kernel)
/-- It is assertStartsWith. -/
theorem assertEndsWith_wrong5 : ¬AssertEndsWithL (fun a => assertStartsWithU a.1.1 a.1.2 (dflt a.2 .none)) := assertEndsWith_wrong (.str (cs "ab"), .str (cs "b")) none (aF) (by decide +kernel)
/-- The type of the arguments is not looked into. -/
theorem assertEndsWith_wrong6 : ¬AssertEndsWithL (fun a => do let r ← edgeM "endswith" a.1.1 a.1.2; if r = true then return .none else assertEndsWithU a.1.1 a.1.2 (dflt a.2 .none)) := assertEndsWith_wrong (.str (cs "ab"), .int 5) none (aF) (by decide +kernel)
/-- An AttributeError goes on at once. -/
theorem assertEndsWith_wrong7 : ¬AssertEndsWithL (fun a => do match ← tryE (edgeM "endswith" a.1.1 a.1.2) ["AttributeError"] with | .inl e => raise e | .inr _ => assertEndsWithU a.1.1 a.1.2 (dflt a.2 .none)) := assertEndsWith_wrong (.none, .str []) none (aF) (by decide +kernel)
/-- The object is told at full length. -/
theorem assertEndsWith_wrong8 : ¬AssertEndsWithL (fun a => altered (fun c => { c with kw := [] }) (assertEndsWithU a.1.1 a.1.2 (dflt a.2 .none))) := assertEndsWith_wrong (.str (cs "ab"), .str (cs "c")) none (aF) (by decide +kernel)
/-- A tuple is told as one text. -/
theorem assertEndsWith_wrong9 : ¬AssertEndsWithL (fun a => do let _ ← call "safe_repr" [a.1.1] [(cs "short", .bool true)]; let _ ← call "safe_repr" [a.1.2]; failWith (dflt a.2 .none) (cs "r doesn't end with r")) := assertEndsWith_wrong (.str (cs "ab"), V.list [.str (cs "x")]) none (aF) (by decide +kernel)

/-! ### assertNotEndsWith -/
def AssertNotEndsWithL (p : (V × V) × Option V → M V) : Prop := Obeys (OptMsg fun a m => NotEdgeLikeAt "endswith" " ends with " a.1 a.2 m) p
theorem assertNotEndsWith_iffs : ∀ (a : (V × V)) m w s y, (fun (a : (V × V)) m => NotEdgeLikeAt "endswith" " ends with " a.1 a.2 m) a m w s y ↔ y = (fun (a : (V × V)) m => assertNotEndsWithU a.1 a.2 m) a m w s := fun _ _ _ _ _ => notEdgeLike_iff (verb := "end")
theorem assertNotEndsWith_law : AssertNotEndsWithL fun a => (fun (a : (V × V)) m => assertNotEndsWithU a.1 a.2 m) a.1 (dflt a.2 .none) := optMsg_law assertNotEndsWith_iffs
theorem assertNotEndsWith_wrong {p} (a m w) (d : look [] (p (a, m) w (have_ [])) ≠ look [] ((fun (a : (V × V)) m => assertNotEndsWithU a.1 a.2 m) a (dflt m .none) w (have_ []))) : ¬AssertNotEndsWithL p := optMsg_wrong assertNotEndsWith_iffs a m w _ d
/-- The message of the user is not looked at. -/
theorem assertNotEndsWith_wrong1 : ¬AssertNotEndsWithL (fun a => (fun (a : (V × V)) m => assertNotEndsWithU a.1 a.2 m) a.1 .none) := assertNotEndsWith_wrong (.str (cs "ab"), .str (cs "b")) (some (.obj 9)) (aF) (by decide +kernel)
/-- Without a message there is an empty one. -/
theorem assertNotEndsWith_wrong2 : ¬AssertNotEndsWithL (fun a => (fun (a : (V × V)) m => assertNotEndsWithU a.1 a.2 m) a.1 (dflt a.2 (.str []))) := assertNotEndsWith_wrong (.str (cs "ab"), .str (cs "b")) none (aF) (by decide +kernel)
/-- The failure is not told. -/
theorem assertNotEndsWith_wrong3 : ¬AssertNotEndsWithL (fun a => quiet ((fun (a : (V × V)) m => assertNotEndsWithU a.1 a.2 m) a.1 (dflt a.2 .none))) := assertNotEndsWith_wrong (.str (cs "ab"), .str (cs "b")) none (aF) (by decide +kernel)
/-- It is assertEndsWith. -/
theorem assertNotEndsWith_wrong4 : ¬AssertNotEndsWithL (fun a => assertEndsWithU a.1.1 a.1.2 (dflt a.2 .none)) := assertNotEndsWith_wrong (.str (cs "ab"), .str (cs "b")) none (aF) (by decide +kernel)
/-- It is assertNotStartsWith. -/
theorem assertNotEndsWith_wrong5 : ¬AssertNotEndsWithL (fun a => assertNotStartsWithU a.1.1 a.1.2 (dflt a.2 .none)) := assertNotEndsWith_wrong (.str (cs "ab"), .str (cs "b")) none (aF) (by decide +kernel)
/-- The type of the arguments is not looked into. -/
theorem assertNotEndsWith_wrong6 : ¬AssertNotEndsWithL (fun a => do let r ← edgeM "endswith" a.1.1 a.1.2; if r = false then return .none else assertNotEndsWithU a.1.1 a.1.2 (dflt a.2 .none)) := assertNotEndsWith_wrong (.str (cs "ab"), .int 5) none (aF) (by decide +kernel)
/-- An AttributeError goes on at once. -/
theorem assertNotEndsWith_wrong7 : ¬AssertNotEndsWithL (fun a => do match ← tryE (edgeM "endswith" a.1.1 a.1.2) ["AttributeError"] with | .inl e => raise e | .inr _ => assertNotEndsWithU a.1.1 a.1.2 (dflt a.2 .none)) := assertNotEndsWith_wrong (.none, .str []) none (aF) (by decide +kernel)
/-- The object is told at full length. -/
theorem assertNotEndsWith_wrong8 : ¬AssertNotEndsWithL (fun a => altered (fun c => { c with kw := [] }) (assertNotEndsWithU a.1.1 a.1.2 (dflt a.2 .none))) := assertNotEndsWith_wrong (.str (cs "ab"), .str (cs "b")) none (aF) (by decide +kernel)
/-- The whole tuple is told. -/
theorem assertNotEndsWith_wrong9 : ¬AssertNotEndsWithL (fun a => do let _ ← call "safe_repr" [a.1.1] [(cs "short", .bool true)]; let _ ← call "safe_repr" [a.1.2]; failWith (dflt a.2 .none) (cs "r ends with r")) := assertNotEndsWith_wrong (.str (cs "ab"), V.list [.str (cs "x"), .str (cs "b")]) none (aF) (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Ut

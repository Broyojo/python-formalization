import PyLean.TextLibs.Gw.Wrong

/-! The laws of the keys of _PasswordLineEditor for any function, and wrong functions that they refute -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Gw

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Po
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sv
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Wb
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Sc (env1 thenNone)
def MoveStartLaw (p : M V) : Prop := ∀ w s, MoveStartAt w s (p w s)
theorem moveStartLaw : MoveStartLaw moveStart := fun _ _ => moveStart_iff.2 rfl
theorem ms_wrong {p : M V} (w : World) (s : S) (dif : look nsg (p w s) ≠ look nsg (moveStart w s)) : ¬MoveStartLaw p := fun L => law_wrong (fun _ _ _ => moveStart_iff) nsg w s dif (L w s)
/-- Nothing is drawn. -/
theorem ms_wrong1 : ¬MoveStartLaw (without "self.refresh_display" moveStart) := ms_wrong (tell []) sg (by decide +kernel)
/-- The cursor stays. -/
theorem ms_wrong2 : ¬MoveStartLaw (unsaved "self.cursor_pos" moveStart) := ms_wrong (tell []) sg (by decide +kernel)
/-- The password goes too. -/
theorem ms_wrong3 : ¬MoveStartLaw (thenHold (fun _ => []) moveStart) := ms_wrong (tell []) sg (by decide +kernel)
def MoveEndLaw (p : M V) : Prop := ∀ w s, MoveEndAt w s (p w s)
theorem moveEndLaw : MoveEndLaw moveEnd := fun _ _ => moveEnd_iff.2 rfl
theorem me_wrong {p : M V} (w : World) (s : S) (dif : look nsg (p w s) ≠ look nsg (moveEnd w s)) : ¬MoveEndLaw p := fun L => law_wrong (fun _ _ _ => moveEnd_iff) nsg w s dif (L w s)
/-- Nothing is drawn. -/
theorem me_wrong1 : ¬MoveEndLaw (without "self.refresh_display" moveEnd) := me_wrong (tell []) sg (by decide +kernel)
/-- The cursor stays. -/
theorem me_wrong2 : ¬MoveEndLaw (unsaved "self.cursor_pos" moveEnd) := me_wrong (tell []) sg (by decide +kernel)
/-- On the last character -/
theorem me_wrong3 : ¬MoveEndLaw (thenKeep [("self.cursor_pos", .int 2)] moveEnd) := me_wrong (tell []) sg (by decide +kernel)
def EraseLaw (p : M V) : Prop := ∀ w s, EraseAt w s (p w s)
theorem eraseLaw : EraseLaw erase := fun _ _ => erase_iff.2 rfl
theorem er_wrong {p : M V} (w : World) (s : S) (dif : look nsg (p w s) ≠ look nsg (erase w s)) : ¬EraseLaw p := fun L => law_wrong (fun _ _ _ => erase_iff) nsg w s dif (L w s)
/-- The cursor stays. -/
theorem er_wrong1 : ¬EraseLaw (unsaved "self.cursor_pos" erase) := er_wrong (tell []) sg (by decide +kernel)
/-- The character stays. -/
theorem er_wrong2 : ¬EraseLaw (unsaved "object 0" erase) := er_wrong (tell []) sg (by decide +kernel)
/-- The character under the cursor goes. -/
theorem er_wrong3 : ¬EraseLaw (thenHold (fun l => l.eraseIdx 1) erase) := er_wrong (tell []) sg (by decide +kernel)
/-- The length before is not passed on. -/
theorem er_wrong4 : ¬EraseLaw (withArgs "self.refresh_display" (fun _ => []) erase) := er_wrong (tell []) sg (by decide +kernel)
/-- At the beginning it is an error. -/
theorem er_wrong5 : ¬EraseLaw (do let i ← cursor; if i = 0 then raise delX else erase) := er_wrong (tell []) (gpS [("self.cursor_pos", .int 0)]) (by decide +kernel)
def KillLineLaw (p : M V) : Prop := ∀ w s, KillLineAt w s (p w s)
theorem killLineLaw : KillLineLaw killLine := fun _ _ => killLine_iff.2 rfl
theorem kl_wrong {p : M V} (w : World) (s : S) (dif : look nsg (p w s) ≠ look nsg (killLine w s)) : ¬KillLineLaw p := fun L => law_wrong (fun _ _ _ => killLine_iff) nsg w s dif (L w s)
/-- The password stays. -/
theorem kl_wrong1 : ¬KillLineLaw (unsaved "object 0" killLine) := kl_wrong (tell []) sg (by decide +kernel)
/-- The cursor stays. -/
theorem kl_wrong2 : ¬KillLineLaw (unsaved "self.cursor_pos" killLine) := kl_wrong (tell []) sg (by decide +kernel)
/-- What is behind the cursor stays. -/
theorem kl_wrong3 : ¬KillLineLaw (thenHold (fun l => l.drop 1) killLine) := kl_wrong (tell []) sg (by decide +kernel)
/-- The length before is not passed on. -/
theorem kl_wrong4 : ¬KillLineLaw (withArgs "self.refresh_display" (fun _ => []) killLine) := kl_wrong (tell []) sg (by decide +kernel)
def KillForwardLaw (p : M V) : Prop := ∀ w s, KillForwardAt w s (p w s)
theorem killForwardLaw : KillForwardLaw killForward := fun _ _ => killForward_iff.2 rfl
theorem kf_wrong {p : M V} (w : World) (s : S) (dif : look nsg (p w s) ≠ look nsg (killForward w s)) : ¬KillForwardLaw p := fun L => law_wrong (fun _ _ _ => killForward_iff) nsg w s dif (L w s)
/-- The password stays. -/
theorem kf_wrong1 : ¬KillForwardLaw (unsaved "object 0" killForward) := kf_wrong (tell []) sg (by decide +kernel)
/-- All goes. -/
theorem kf_wrong2 : ¬KillForwardLaw (thenHold (fun _ => []) killForward) := kf_wrong (tell []) sg (by decide +kernel)
/-- The length before is not passed on. -/
theorem kf_wrong3 : ¬KillForwardLaw (withArgs "self.refresh_display" (fun _ => []) killForward) := kf_wrong (tell []) sg (by decide +kernel)
/-- The cursor goes to the beginning. -/
theorem kf_wrong4 : ¬KillForwardLaw (thenKeep [("self.cursor_pos", .int 0)] killForward) := kf_wrong (tell []) sg (by decide +kernel)
def EraseWordLaw (p : Nat → M V) : Prop := (∀ n w s, EraseWordAt n w s (p n w s)) ∧ Settled fun n => p n
theorem eraseWordLaw : EraseWordLaw eraseWord := ⟨fun _ _ _ => eraseWord_iff.2 rfl, eraseWord_settled⟩
theorem ew_wrong {p : Nat → M V} (w : World) (s : S) (dif : look nsg (p 9 w s) ≠ look nsg (eraseWord 9 w s)) : ¬EraseWordLaw p := fun L => law_wrong (fun _ _ _ => eraseWord_iff) nsg w s dif (L.1 9 w s)
/-- The word stays. -/
theorem ew_wrong1 : ¬EraseWordLaw (fun n => unsaved "object 0" (eraseWord n)) := ew_wrong (tell []) (gpS [("object 0", V.list [st "a", st " ", st "b", st " "]), ("self.cursor_pos", .int 4)]) (by decide +kernel)
/-- Only the blanks behind the word go. -/
theorem ew_wrong2 : ¬EraseWordLaw (fun n => thenKeep [("self.cursor_pos", .int 3)] (thenHold (fun l => l.take 3) (eraseWord n))) := ew_wrong (tell []) (gpS [("object 0", V.list [st "a", st " ", st "b", st " "]), ("self.cursor_pos", .int 4)]) (by decide +kernel)
/-- The blank in front of the word goes too. -/
theorem ew_wrong3 : ¬EraseWordLaw (fun n => thenKeep [("self.cursor_pos", .int 1)] (thenHold (fun l => l.take 1) (eraseWord n))) := ew_wrong (tell []) (gpS [("object 0", V.list [st "a", st " ", st "b", st " "]), ("self.cursor_pos", .int 4)]) (by decide +kernel)
/-- The length before is not passed on. -/
theorem ew_wrong4 : ¬EraseWordLaw (fun n => withArgs "self.refresh_display" (fun _ => []) (eraseWord n)) := ew_wrong (tell []) (gpS [("object 0", V.list [st "a", st " ", st "b", st " "]), ("self.cursor_pos", .int 4)]) (by decide +kernel)
def LiteralNextLaw (p : M V) : Prop := ∀ w s, LiteralNextAt w s (p w s)
theorem literalNextLaw : LiteralNextLaw literalNext := fun _ _ => literalNext_iff.2 rfl
theorem ln_wrong {p : M V} (w : World) (s : S) (dif : look nsg (p w s) ≠ look nsg (literalNext w s)) : ¬LiteralNextLaw p := fun L => law_wrong (fun _ _ _ => literalNext_iff) nsg w s dif (L w s)
/-- Nothing is remembered. -/
theorem ln_wrong1 : ¬LiteralNextLaw (unsaved "self.literal_next" literalNext) := ln_wrong (tell []) sg (by decide +kernel)
/-- A second time is no error. -/
theorem ln_wrong2 : ¬LiteralNextLaw (calm "AssertionError" .none literalNext) := ln_wrong (tell []) (gpS [("self.literal_next", .bool true)]) (by decide +kernel)
/-- The other flag is set. -/
theorem ln_wrong3 : ¬LiteralNextLaw (pressEof) := ln_wrong (tell []) sg (by decide +kernel)
def PressEofLaw (p : M V) : Prop := ∀ w s, PressEofAt w s (p w s)
theorem pressEofLaw : PressEofLaw pressEof := fun _ _ => pressEof_iff.2 rfl
theorem pe_wrong {p : M V} (w : World) (s : S) (dif : look nsg (p w s) ≠ look nsg (pressEof w s)) : ¬PressEofLaw p := fun L => law_wrong (fun _ _ _ => pressEof_iff) nsg w s dif (L w s)
/-- Nothing is remembered. -/
theorem pe_wrong1 : ¬PressEofLaw (unsaved "self.eof_pressed" pressEof) := pe_wrong (tell []) sg (by decide +kernel)
/-- A second time is no error. -/
theorem pe_wrong2 : ¬PressEofLaw (calm "AssertionError" .none pressEof) := pe_wrong (tell []) (gpS [("self.eof_pressed", .bool true)]) (by decide +kernel)
/-- The other flag is set. -/
theorem pe_wrong3 : ¬PressEofLaw (literalNext) := pe_wrong (tell []) sg (by decide +kernel)
def HaltLaw (p : M V) : Prop := ∀ w s, HaltAt w s (p w s)
theorem haltLaw : HaltLaw halt := fun _ _ => halt_iff.2 rfl
theorem sp_wrong {p : M V} (w : World) (s : S) (dif : look nsg (p w s) ≠ look nsg (halt w s)) : ¬HaltLaw p := fun L => law_wrong (fun _ _ _ => halt_iff) nsg w s dif (L w s)
/-- None -/
theorem sp_wrong1 : ¬HaltLaw (return .none) := sp_wrong (tell []) sg (by decide +kernel)
/-- EOFError -/
theorem sp_wrong2 : ¬HaltLaw (raise eofX) := sp_wrong (tell []) sg (by decide +kernel)
/-- The line is emptied first. -/
theorem sp_wrong3 : ¬HaltLaw (do let _ ← killLine; halt) := sp_wrong (tell []) sg (by decide +kernel)
def NopLaw (p : M V) : Prop := ∀ w s, NopAt w s (p w s)
theorem nopLaw : NopLaw nop := fun _ _ => nop_iff.2 rfl
theorem np_wrong {p : M V} (w : World) (s : S) (dif : look nsg (p w s) ≠ look nsg (nop w s)) : ¬NopLaw p := fun L => law_wrong (fun _ _ _ => nop_iff) nsg w s dif (L w s)
/-- KeyboardInterrupt -/
theorem np_wrong1 : ¬NopLaw (raise interrupt) := np_wrong (tell []) sg (by decide +kernel)
/-- True -/
theorem np_wrong2 : ¬NopLaw (return .bool true) := np_wrong (tell []) sg (by decide +kernel)
/-- The line is drawn anew. -/
theorem np_wrong3 : ¬NopLaw (do let _ ← call "self.refresh_display"; return .none) := np_wrong (tell []) sg (by decide +kernel)
def HandleLaw (p : V → M V) : Prop := ∀ (a : V), ∀ w s, Usual w s → HandleAt a w s (p a w s)
theorem handleLaw : HandleLaw handle := fun _ _ _ _ => handle_iff.2 rfl
theorem hd_wrong {p : V → M V} (a : V) (w : World) (s : S) (dif : look nsg (p a w s) ≠ look nsg (handle a w s)) (u : Usual w s := by usual) : ¬HandleLaw p := fun L => law_wrong (fun _ _ _ => handle_iff) nsg w s dif (L a w s u)
/-- The answer says that nothing was done. -/
theorem hd_wrong1 : ¬HandleLaw (fun a => turn (.bool true) (.bool false) (handle a)) := hd_wrong (.str [1]) (tell []) sg (by decide +kernel)
/-- The answer is that of the method. -/
theorem hd_wrong2 : ¬HandleLaw (fun a => thenNone (handle a)) := hd_wrong (.str [1]) (tell []) sg (by decide +kernel)
/-- The method is not called. -/
theorem hd_wrong3 : ¬HandleLaw (fun a => fun w s => match handle a w s with | (r, t) => (r, { t with log := s.log })) := hd_wrong (.str [1]) (tell []) sg (by decide +kernel)
/-- Every character is handled. -/
theorem hd_wrong4 : ¬HandleLaw (fun a => do let _ ← handle a; return .bool true) := hd_wrong (st "q") (tell []) sg (by decide +kernel)
def ReadLineLaw (p : Nat → V → M V) : Prop := ∀ (a : V), (∀ n w s, ReadLineAt n a w s (p n a w s)) ∧ Settled fun n => p n a
theorem readLineLaw : ReadLineLaw readLine := fun _ => ⟨fun _ _ _ => readLine_iff.2 rfl, readLine_settled _⟩
theorem rl_wrong {p : Nat → V → M V} (a : V) (w : World) (s : S) (dif : look nsg (p 9 a w s) ≠ look nsg (readLine 9 a w s)) : ¬ReadLineLaw p := fun L => law_wrong (fun _ _ _ => readLine_iff) nsg w s dif ((L a).1 9 w s)
/-- A line that is read is EOFError. -/
theorem rl_wrong1 : ¬ReadLineLaw (fun n a => failed "EOFError" (readLine n a)) := rl_wrong (.obj 4) (tell [okS "a", no_, no_, no_, okN, no_, okC 10, yes_]) sg (by decide +kernel)
/-- Ctrl+D ends the line the first time. -/
theorem rl_wrong2 : ¬ReadLineLaw (fun n a => seen "self.eof_pressed" (.bool true) (readLine n a)) := rl_wrong (.obj 4) (tell [okC 4, no_, yes_, yes_, okC 10, yes_]) sg (by decide +kernel)
/-- Ctrl+V is not heeded. -/
theorem rl_wrong3 : ¬ReadLineLaw (fun n a => seen "self.literal_next" (.bool false) (readLine n a)) := rl_wrong (.obj 4) (tell [okC 3, no_, okN, no_, okC 10, yes_]) (gpS [("self.literal_next", .bool true)]) (by decide +kernel)
/-- All is read at once. -/
theorem rl_wrong4 : ¬ReadLineLaw (fun n a => withArgs "read" (fun l => l.take 1) (readLine n a)) := rl_wrong (.obj 4) (tell [okS "a", no_, no_, no_, okN, no_, okC 10, yes_]) sg (by decide +kernel)
/-- The character is lost. -/
theorem rl_wrong5 : ¬ReadLineLaw (fun n a => without "self.insert_char" (readLine n a)) := rl_wrong (.obj 4) (tell [okS "a", no_, no_, no_, okN, no_, okC 10, yes_]) sg (by decide +kernel)
/-- The newline is in the password. -/
theorem rl_wrong6 : ¬ReadLineLaw (fun n a => turn (st "a b") (st "a b\n") (readLine n a)) := rl_wrong (.obj 4) (tell [okS "a", no_, no_, no_, okN, no_, okC 10, yes_]) sg (by decide +kernel)
/-- handle_move_start to handle_nop, handle and readline of _PasswordLineEditor -/
def EditorKeys : Prop := MoveStartLaw moveStart ∧ MoveEndLaw moveEnd ∧ EraseLaw erase ∧ KillLineLaw killLine ∧ KillForwardLaw killForward ∧ EraseWordLaw eraseWord ∧ LiteralNextLaw literalNext ∧ PressEofLaw pressEof ∧ HaltLaw halt ∧ NopLaw nop ∧ HandleLaw handle ∧ ReadLineLaw readLine
theorem editorKeys : EditorKeys := ⟨moveStartLaw, moveEndLaw, eraseLaw, killLineLaw, killForwardLaw, eraseWordLaw, literalNextLaw, pressEofLaw, haltLaw, nopLaw, handleLaw, readLineLaw⟩
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Gw

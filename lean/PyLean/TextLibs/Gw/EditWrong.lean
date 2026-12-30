import PyLean.TextLibs.Gw.Wrong

/-! The laws of the first methods of _PasswordLineEditor for any function, and wrong functions that they refute -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Gw

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Po
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sv
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Wb
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Sc (env1 thenNone)
def EdInitLaw (p : V → V → V → O → M V) : Prop := ∀ (a : V) (b : V) (c : V) (d : O), ∀ w s, Usual w s → EdInitAt a b c d w s (p a b c d w s)
theorem edInitLaw : EdInitLaw edInit := fun _ _ _ _ _ _ _ => edInit_iff.2 rfl
theorem ei_wrong {p : V → V → V → O → M V} (a : V) (b : V) (c : V) (d : O) (w : World) (s : S) (dif : look nsg (p a b c d w s) ≠ look nsg (edInit a b c d w s)) (u : Usual w s := by usual) : ¬EdInitLaw p := fun L => law_wrong (fun _ _ _ => edInit_iff) nsg w s dif (L a b c d w s u)
/-- The cursor begins behind the first place. -/
theorem ei_wrong1 : ¬EdInitLaw (fun a b c d => thenKeep [("self.cursor_pos", .int 1)] (edInit a b c d)) := ei_wrong (.obj 3) (st "*") (dictV posixKeys) none (tell []) sg (by decide +kernel)
/-- The first character is literal. -/
theorem ei_wrong2 : ¬EdInitLaw (fun a b c d => thenKeep [("self.literal_next", .bool true)] (edInit a b c d)) := ei_wrong (.obj 3) (st "*") (dictV posixKeys) none (tell []) sg (by decide +kernel)
/-- The prompt is lost. -/
theorem ei_wrong3 : ¬EdInitLaw (fun a b c d => edInit a b c none) := ei_wrong (.obj 3) (st "*") (dictV posixKeys) (some (st "Q")) (tell []) sg (by decide +kernel)
/-- A character that is missing is no error. -/
theorem ei_wrong4 : ¬EdInitLaw (fun a b c d => calm "KeyError" .none (edInit a b c d)) := ei_wrong (.obj 3) (st "*") (dictV []) none (tell []) sg (by decide +kernel)
/-- No method is known. -/
theorem ei_wrong5 : ¬EdInitLaw (fun a b c d => unsaved "self.dispatch" (edInit a b c d)) := ei_wrong (.obj 3) (st "*") (dictV posixKeys) none (tell []) sg (by decide +kernel)
/-- The password that was there is used again. -/
theorem ei_wrong6 : ¬EdInitLaw (fun a b c d => unsaved "self.password" (edInit a b c d)) := ei_wrong (.obj 3) (st "*") (dictV posixKeys) none (tell []) sg (by decide +kernel)
/-- Characters that are no mapping are the usual ones. -/
theorem ei_wrong7 : ¬EdInitLaw (fun a b c d => if (listOf c).isSome = true then edInit a b (dictV posixKeys) d else edInit a b c d) := ei_wrong (.obj 3) (st "*") (V.list [st "a"]) none (tell []) sg (by decide +kernel)
/-- They are an error of its own. -/
theorem ei_wrong8 : ¬EdInitLaw (fun a b c d => tryX (edInit a b c d) ["TypeError"] fun _ => raise (typeX (cs "ctrl_chars must be a mapping"))) := ei_wrong (.obj 3) (st "*") (st "abc") none (tell []) sg (by decide +kernel)
def RefreshLaw (p : O → M V) : Prop := ∀ (a : O), ∀ w s, RefreshAt a w s (p a w s)
theorem refreshLaw : RefreshLaw refresh := fun _ _ _ => refresh_iff.2 rfl
theorem rf_wrong {p : O → M V} (a : O) (w : World) (s : S) (dif : look nsg (p a w s) ≠ look nsg (refresh a w s)) : ¬RefreshLaw p := fun L => law_wrong (fun _ _ _ => refresh_iff) nsg w s dif (L a w s)
/-- The length before is not used. -/
theorem rf_wrong1 : ¬RefreshLaw (fun a => refresh none) := rf_wrong (some (.int 5)) (tell []) sg (by decide +kernel)
/-- No flush -/
theorem rf_wrong2 : ¬RefreshLaw (fun a => without "flush" (refresh a)) := rf_wrong none (tell []) sg (by decide +kernel)
/-- The cursor stays at the end. -/
theorem rf_wrong3 : ¬RefreshLaw (fun a => seen "self.cursor_pos" (.int 3) (refresh a)) := rf_wrong none (tell []) sg (by decide +kernel)
/-- The prompt is not written again. -/
theorem rf_wrong4 : ¬RefreshLaw (fun a => seen "self.prompt" (st "") (refresh a)) := rf_wrong none (tell []) sg (by decide +kernel)
/-- The password is seen. -/
theorem rf_wrong5 : ¬RefreshLaw (fun a => seen "self.echo_char" (st "a") (refresh a)) := rf_wrong none (tell []) sg (by decide +kernel)
/-- A length that is a text is its own length. -/
theorem rf_wrong6 : ¬RefreshLaw (fun a => match a with | some (.str t) => refresh (some (.int t.length)) | a => refresh a) := rf_wrong (some (st "ab")) (tell []) sg (by decide +kernel)
/-- A float is cut to an int. -/
theorem rf_wrong7 : ¬RefreshLaw (fun a => match a with | some (.dict _) => refresh (some (.int 2)) | a => refresh a) := rf_wrong (some (Dt.Ut.fltV (Binary64.F64.ofInt 2))) (tell []) sg (by decide +kernel)
/-- 2 ** 63 blanks are written, or one less than can be. -/
theorem rf_wrong8 : ¬RefreshLaw (fun a => calm "OverflowError" .none (refresh a)) := rf_wrong (some (.int (2 ^ 63))) (tell []) sg (by decide +kernel)
/-- A length that is too large is another error. -/
theorem rf_wrong9 : ¬RefreshLaw (fun a => tryX (refresh a) ["OverflowError"] fun _ => raise (builtinX "MemoryError" [])) := rf_wrong (some (.int (2 ^ 64))) (tell []) sg (by decide +kernel)
def InsertCharLaw (p : V → M V) : Prop := ∀ (a : V), ∀ w s, InsertCharAt a w s (p a w s)
theorem insertCharLaw : InsertCharLaw insertChar := fun _ _ _ => insertChar_iff.2 rfl
theorem ic_wrong {p : V → M V} (a : V) (w : World) (s : S) (dif : look nsg (p a w s) ≠ look nsg (insertChar a w s)) : ¬InsertCharLaw p := fun L => law_wrong (fun _ _ _ => insertChar_iff) nsg w s dif (L a w s)
/-- Always at the end -/
theorem ic_wrong1 : ¬InsertCharLaw (fun a => seen "self.cursor_pos" (.int 3) (insertChar a)) := ic_wrong (st "x") (tell []) sg (by decide +kernel)
/-- The cursor stays. -/
theorem ic_wrong2 : ¬InsertCharLaw (fun a => unsaved "self.cursor_pos" (insertChar a)) := ic_wrong (st "x") (tell []) sg (by decide +kernel)
/-- Nothing is drawn. -/
theorem ic_wrong3 : ¬InsertCharLaw (fun a => without "self.refresh_display" (insertChar a)) := ic_wrong (st "x") (tell []) sg (by decide +kernel)
/-- The character is lost. -/
theorem ic_wrong4 : ¬InsertCharLaw (fun a => unsaved "object 0" (insertChar a)) := ic_wrong (st "x") (tell []) sg (by decide +kernel)
/-- The character itself is written at the end. -/
theorem ic_wrong5 : ¬InsertCharLaw (fun a => seen "self.echo_char" a (insertChar a)) := ic_wrong (st "x") (tell []) (gpS [("self.cursor_pos", .int 3)]) (by decide +kernel)
def IsEolLaw (p : V → M V) : Prop := ∀ (a : V), ∀ w s, IsEolAt a w s (p a w s)
theorem isEolLaw : IsEolLaw isEol := fun _ _ _ => isEol_iff.2 rfl
theorem il_wrong {p : V → M V} (a : V) (w : World) (s : S) (dif : look nsg (p a w s) ≠ look nsg (isEol a w s)) : ¬IsEolLaw p := fun L => law_wrong (fun _ _ _ => isEol_iff) nsg w s dif (L a w s)
/-- Only the newline -/
theorem il_wrong1 : ¬IsEolLaw (fun a => eqT a "\n") := il_wrong (.str [13]) (tell []) sg (by decide +kernel)
/-- As in '\\r\\n', where the empty text is found -/
theorem il_wrong2 : ¬IsEolLaw (fun a => if a = st "" then return .bool true else isEol a) := il_wrong (st "") (tell []) sg (by decide +kernel)
/-- The other way round -/
theorem il_wrong3 : ¬IsEolLaw (fun a => do let r ← isEol a; if r = .bool true then return .bool false else return .bool true) := il_wrong (st "a") (tell []) sg (by decide +kernel)
def IsEofLaw (p : V → M V) : Prop := ∀ (a : V), ∀ w s, Usual w s → IsEofAt a w s (p a w s)
theorem isEofLaw : IsEofLaw isEof := fun _ _ _ _ => isEof_iff.2 rfl
theorem ie_wrong {p : V → M V} (a : V) (w : World) (s : S) (dif : look nsg (p a w s) ≠ look nsg (isEof a w s)) (u : Usual w s := by usual) : ¬IsEofLaw p := fun L => law_wrong (fun _ _ _ => isEof_iff) nsg w s dif (L a w s u)
/-- Always Ctrl+D -/
theorem ie_wrong1 : ¬IsEofLaw (fun a => eqV a (.str [4])) := ie_wrong (st "q") (tell []) (gpS [("self.ctrl", dictV [(st "EOF", st "q")])]) (by decide +kernel)
/-- The other way round -/
theorem ie_wrong2 : ¬IsEofLaw (fun a => do let r ← isEof a; if r = .bool true then return .bool false else return .bool true) := ie_wrong (.str [4]) (tell []) sg (by decide +kernel)
/-- A terminal without the character has no end. -/
theorem ie_wrong3 : ¬IsEofLaw (fun a => calm "KeyError" (.bool false) (isEof a)) := ie_wrong (st "a") (tell []) (gpS [("self.ctrl", dictV [])]) (by decide +kernel)
/-- The empty text is the end too. -/
theorem ie_wrong4 : ¬IsEofLaw (fun a => if a = st "" then return .bool true else isEof a) := ie_wrong (st "") (tell []) sg (by decide +kernel)
/-- Characters that are no mapping have no end. -/
theorem ie_wrong5 : ¬IsEofLaw (fun a => calm "TypeError" (.bool false) (isEof a)) := ie_wrong (st "a") (tell []) (gpS [("self.ctrl", Dt.tupleV [st "a"])]) (by decide +kernel)
/-- __init__, refresh_display, insert_char, is_eol and is_eof of _PasswordLineEditor -/
def EditorShow : Prop := EdInitLaw edInit ∧ RefreshLaw refresh ∧ InsertCharLaw insertChar ∧ IsEolLaw isEol ∧ IsEofLaw isEof
theorem editorShow : EditorShow := ⟨edInitLaw, refreshLaw, insertCharLaw, isEolLaw, isEofLaw⟩
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Gw

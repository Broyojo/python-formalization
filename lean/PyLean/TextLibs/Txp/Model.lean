import PyLean.TextLibs.Hsl.Model
import PyLean.TextLibs.Sbi.Model
import PyLean.TextLibs.Lcl.Model
import PyLean.TextLibs.Ptm.Model

/-! Lib/curses/textpad.py, CPython 3.15.2: the mirrors with their laws. The line numbers are those of this file. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

def txpAcs (n : String) : V := cls ("curses.ACS_" ++ n)
/-- `b - a - 1` -/
def txpSpan (a b : V) : L V := do let d ← lift (subM b a); lift (subM d (.int 1)) >>= fun d => return d
def TxpSpan (a b : V) (w : World) (s : S) (y : R V) : Prop := SubAt b a w s y fun d s => SubAt d (.int 1) w s y fun d s => y = (.ok (d), s)
theorem txpSpan_iff {a b w s y} : TxpSpan a b w s y ↔ Gives (txpSpan a b) w s y := by
  unfold TxpSpan txpSpan; exact step_iff (fun _ h => subAt_iff h) fun _ _ => step_iff (fun _ h => subAt_iff h) fun _ _ => gives_pure
structure TxpBox where
  win : V
  uly : V
  ulx : V
  lry : V
  lrx : V
/-- rectangle(win, uly, ulx, lry, lrx) (:6-17) -/
def txpFrame (a : TxpBox) : L V := do let f ← rd a.win "vline"; let p ← lift (plusM "+" a.uly (.int 1)); let d ← txpSpan a.uly a.lry; let _ ← app f [p, a.ulx, txpAcs "VLINE", d] []; let f ← rd a.win "hline"; let p ← lift (plusM "+" a.ulx (.int 1)); let d ← txpSpan a.ulx a.lrx; let _ ← app f [a.uly, p, txpAcs "HLINE", d] []; let f ← rd a.win "hline"; let p ← lift (plusM "+" a.ulx (.int 1)); let d ← txpSpan a.ulx a.lrx; let _ ← app f [a.lry, p, txpAcs "HLINE", d] []; let f ← rd a.win "vline"; let p ← lift (plusM "+" a.uly (.int 1)); let d ← txpSpan a.uly a.lry; let _ ← app f [p, a.lrx, txpAcs "VLINE", d] []; let _ ← me a.win "addch" [a.uly, a.ulx, txpAcs "ULCORNER"] []; let _ ← me a.win "addch" [a.uly, a.lrx, txpAcs "URCORNER"] []; let _ ← me a.win "addch" [a.lry, a.lrx, txpAcs "LRCORNER"] []; let _ ← me a.win "addch" [a.lry, a.ulx, txpAcs "LLCORNER"] []; return V.none
def TxpFrame (a : TxpBox) (w : World) (s : S) (y : R V) : Prop := ReadP a.win "vline" w s y fun f s => PlusAt "+" a.uly (.int 1) w s y fun p s => Behind (TxpSpan a.uly a.lry w s) y fun d s => Called f [p, a.ulx, txpAcs "VLINE", d] [] w s y fun _ s => ReadP a.win "hline" w s y fun f s => PlusAt "+" a.ulx (.int 1) w s y fun p s => Behind (TxpSpan a.ulx a.lrx w s) y fun d s => Called f [a.uly, p, txpAcs "HLINE", d] [] w s y fun _ s => ReadP a.win "hline" w s y fun f s => PlusAt "+" a.ulx (.int 1) w s y fun p s => Behind (TxpSpan a.ulx a.lrx w s) y fun d s => Called f [a.lry, p, txpAcs "HLINE", d] [] w s y fun _ s => ReadP a.win "vline" w s y fun f s => PlusAt "+" a.uly (.int 1) w s y fun p s => Behind (TxpSpan a.uly a.lry w s) y fun d s => Called f [p, a.lrx, txpAcs "VLINE", d] [] w s y fun _ s => MethK a.win "addch" [a.uly, a.ulx, txpAcs "ULCORNER"] [] w s y fun _ s => MethK a.win "addch" [a.uly, a.lrx, txpAcs "URCORNER"] [] w s y fun _ s => MethK a.win "addch" [a.lry, a.lrx, txpAcs "LRCORNER"] [] w s y fun _ s => MethK a.win "addch" [a.lry, a.ulx, txpAcs "LLCORNER"] [] w s y fun _ s => y = (.ok (V.none), s)
theorem txpFrame_iff {a w s y} : TxpFrame a w s y ↔ Gives (txpFrame a) w s y := by
  unfold TxpFrame txpFrame; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => plusAt_iff h) fun _ _ => behind_iff (fun _ => txpSpan_iff) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => plusAt_iff h) fun _ _ => behind_iff (fun _ => txpSpan_iff) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => plusAt_iff h) fun _ _ => behind_iff (fun _ => txpSpan_iff) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => plusAt_iff h) fun _ _ => behind_iff (fun _ => txpSpan_iff) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- Textbox.__init__(self, win, insert_mode=False) (:46-52) -/
def txpInit (o win : V) (insert : Option V) : L V := do let i := dflt insert (.bool false); let _ ← sets o "win" win; let _ ← sets o "insert_mode" i; let _ ← me o "_update_max_yx" [] []; let _ ← sets o "stripspaces" (.int 1); let _ ← sets o "lastcmd" .none; let _ ← me win "keypad" [.int 1] []; return V.none
def TxpInit (o win : V) (insert : Option V) (w : World) (s : S) (y : R V) : Prop := ∀ i, Arg insert (.bool false) i → Put o "win" win w s y fun s => Put o "insert_mode" i w s y fun s => MethK o "_update_max_yx" [] [] w s y fun _ s => Put o "stripspaces" (.int 1) w s y fun s => Put o "lastcmd" .none w s y fun s => MethK win "keypad" [.int 1] [] w s y fun _ s => y = (.ok (V.none), s)
theorem txpInit_iff {o win insert w s y} : TxpInit o win insert w s y ↔ Gives (txpInit o win insert) w s y := by
  unfold TxpInit txpInit; exact (one_iff fun _ => arg_iff).trans (step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)
/-- Textbox._update_max_yx(self) (:54-57) -/
def txpMax (o : V) : L V := do let q ← rd o "win"; let p ← me q "getmaxyx" [] []; let l ← lift (unpackS 2 p); let i ← lift (subM (l.getD 0 .none) (.int 1)); let _ ← sets o "maxy" i; let x ← lift (subM (l.getD 1 .none) (.int 1)); let _ ← sets o "maxx" x; return V.none
def TxpMax (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "win" w s y fun q s => MethK q "getmaxyx" [] [] w s y fun p s => UnpackS 2 p w s y fun l s => SubAt (l.getD 0 .none) (.int 1) w s y fun i s => Put o "maxy" i w s y fun s => SubAt (l.getD 1 .none) (.int 1) w s y fun x s => Put o "maxx" x w s y fun s => y = (.ok (V.none), s)
theorem txpMax_iff {o w s y} : TxpMax o w s y ↔ Gives (txpMax o) w s y := by
  unfold TxpMax txpMax; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => unpackS_iff h) fun _ _ => step_iff (fun _ h => subAt_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => subAt_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure
/-- n & curses.A_CHARTEXT, which is 255: the lower 8 bits -/
def txpLowBits (n : Int) : Int := n % 256
/-- n & curses.A_ATTRIBUTES, which is 0xffffff00: the 24 bits over them -/
def txpHighBits (n : Int) : Int := n % 4294967296 / 256 * 256
/-- `v & m` for an int or a bool v, where f is the & with m -/
def txpAnd (v : V) (f : Int → Int) : L Int := optL (numOf v) (fun n => (return f n)) (do if isObj v = true then fail badShape else fail (typeX (cs "unsupported operand type(s) for &: '" ++ kindName v ++ cs "' and 'int'")))
def TxpAnd (v : V) (f : Int → Int) (_ : World) (s : S) (y : R Int) : Prop := (∀ n, (numOf v) = some n → y = (.ok (f n), s)) ∧ ((numOf v) = none → (isObj v = true → y = (.error badShape, s)) ∧ (¬(isObj v = true) → y = (.error (typeX (cs "unsupported operand type(s) for &: '" ++ kindName v ++ cs "' and 'int'")), s)))
theorem txpAnd_iff {v f w s y} : TxpAnd v f w s y ↔ Gives (txpAnd v f) w s y := by
  unfold TxpAnd txpAnd; exact optL_iff (fun _ => gives_pure) (gives_if (gives_raise) (gives_raise))
/-- Textbox._decode(self, ch) (:59-62) -/
def txpDecode (o ch : V) : L V := do let n ← txpAnd ch txpLowBits; let b ← fn "bytes" [listV [.int n]] []; let f ← rd b "decode"; let q ← rd o "win"; let e ← rd q "encoding"; app f [e, st "replace"] [] >>= fun t => return t
def TxpDecode (o ch : V) (w : World) (s : S) (y : R V) : Prop := Behind (TxpAnd ch txpLowBits w s) y fun n s => On (w.ask "bytes" [listV [.int n]] s []) y fun b s => ReadP b "decode" w s y fun f s => ReadP o "win" w s y fun q s => ReadP q "encoding" w s y fun e s => Called f [e, st "replace"] [] w s y fun t s => y = (.ok (t), s)
theorem txpDecode_iff {o ch w s y} : TxpDecode o ch w s y ↔ Gives (txpDecode o ch) w s y := by
  unfold TxpDecode txpDecode; exact behind_iff (fun _ => txpAnd_iff) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure
/-- Textbox._char_at(self, *yx) (:64-68) -/
def txpChar (o : V) (yx : List V) : L V := do let q ← rd o "win"; let b ← me q "instr" (yx ++ [.int 1]) []; let f ← rd b "decode"; let q ← rd o "win"; let e ← rd q "encoding"; app f [e, st "replace"] [] >>= fun t => return t
def TxpChar (o : V) (yx : List V) (w : World) (s : S) (y : R V) : Prop := ReadP o "win" w s y fun q s => MethK q "instr" (yx ++ [.int 1]) [] w s y fun b s => ReadP b "decode" w s y fun f s => ReadP o "win" w s y fun q s => ReadP q "encoding" w s y fun e s => Called f [e, st "replace"] [] w s y fun t s => y = (.ok (t), s)
theorem txpChar_iff {o yx w s y} : TxpChar o yx w s y ↔ Gives (txpChar o yx) w s y := by
  unfold TxpChar txpChar; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure
/-- Textbox._cell_at(self, *yx) (:70-75) -/
def txpCell (o : V) (yx : List V) : L V := do let q ← rd o "win"; let b ← me q "instr" (yx ++ [.int 1]) []; let c ← lift (itemAt b 0); let q ← rd o "win"; let i ← me q "inch" yx []; let a ← txpAnd i txpHighBits; optL (numOf c) (fun n => (do if 0 ≤ n ∧ n < 256 then return .int (n + a) else fail badShape)) (fail badShape)
def TxpCell (o : V) (yx : List V) (w : World) (s : S) (y : R V) : Prop := ReadP o "win" w s y fun q s => MethK q "instr" (yx ++ [.int 1]) [] w s y fun b s => ItemAt b 0 w s y fun c s => ReadP o "win" w s y fun q s => MethK q "inch" yx [] w s y fun i s => Behind (TxpAnd i txpHighBits w s) y fun a s => (∀ n, (numOf c) = some n → (0 ≤ n ∧ n < 256 → y = (.ok (.int (n + a)), s)) ∧ (¬(0 ≤ n ∧ n < 256) → y = (.error badShape, s))) ∧ ((numOf c) = none → y = (.error badShape, s))
theorem txpCell_iff {o yx w s y} : TxpCell o yx w s y ↔ Gives (txpCell o yx) w s y := by
  unfold TxpCell txpCell; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => itemAt_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => behind_iff (fun _ => txpAnd_iff) fun _ _ => optL_iff (fun _ => gives_if (gives_pure) (gives_raise)) (gives_raise)
/-- `v.isprintable()` -/
def txpPrints (v : V) : L V := optL (hmaText v) (fun t => (return .bool (UnicodeObj.unicodeIsPrintable t))) (do if isObj v = true then me v "isprintable" [] [] >>= fun r => return r else fail (builtinX "AttributeError" [] (cs "'" ++ kindName v ++ cs "' object has no attribute 'isprintable'")))
def TxpPrints (v : V) (w : World) (s : S) (y : R V) : Prop := (∀ t, (hmaText v) = some t → y = (.ok (.bool (UnicodeObj.unicodeIsPrintable t)), s)) ∧ ((hmaText v) = none → (isObj v = true → MethK v "isprintable" [] [] w s y fun r s => y = (.ok (r), s)) ∧ (¬(isObj v = true) → y = (.error (builtinX "AttributeError" [] (cs "'" ++ kindName v ++ cs "' object has no attribute 'isprintable'")), s)))
theorem txpPrints_iff {v w s y} : TxpPrints v w s y ↔ Gives (txpPrints v) w s y := by
  unfold TxpPrints txpPrints; exact optL_iff (fun _ => gives_pure) (gives_if (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (gives_raise))
/-- Textbox._isprint(self, cell) (:77-80) -/
def txpShown (o ch : V) : L V := do let t ← me o "_decode" [ch] []; txpPrints t >>= fun r => return r
def TxpShown (o ch : V) (w : World) (s : S) (y : R V) : Prop := MethK o "_decode" [ch] [] w s y fun t s => Behind (TxpPrints t w s) y fun r s => y = (.ok (r), s)
theorem txpShown_iff {o ch w s y} : TxpShown o ch w s y ↔ Gives (txpShown o ch) w s y := by
  unfold TxpShown txpShown; exact step_iff (fun _ h => methK_iff' h) fun _ _ => behind_iff (fun _ => txpPrints_iff) fun _ _ => gives_pure
/-- Textbox._printable_key(self, ch) (:82-86) -/
def txpKey (o ch : V) : L V := do let c ← lift (loM ch (.int 255)); let b ← lift (truthM c); if b = true then do let t ← me o "_decode" [ch] []; txpPrints t >>= fun r => return r else return c
def TxpKey (o ch : V) (w : World) (s : S) (y : R V) : Prop := LoM ch (.int 255) w s y fun c s => Truth c w s y fun b s => (b = true → MethK o "_decode" [ch] [] w s y fun t s => Behind (TxpPrints t w s) y fun r s => y = (.ok (r), s)) ∧ (¬b = true → y = (.ok (c), s))
theorem txpKey_iff {o ch w s y} : TxpKey o ch w s y ↔ Gives (txpKey o ch) w s y := by
  unfold TxpKey txpKey; exact step_iff (fun _ h => loM_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => methK_iff' h) fun _ _ => behind_iff (fun _ => txpPrints_iff) fun _ _ => gives_pure) (gives_pure)
/-- The truth of `v == n` -/
def txpIs (v : V) (n : Int) : L Bool := do let b ← lift (eqZ v (.int n)); lift (truthM b) >>= fun b => return b
def TxpIs (v : V) (n : Int) (w : World) (s : S) (y : R Bool) : Prop := EqZ w y v (.int n) s fun b s => Truth b w s y fun b s => y = (.ok (b), s)
theorem txpIs_iff {v n w s y} : TxpIs v n w s y ↔ Gives (txpIs v n) w s y := by
  unfold TxpIs txpIs; exact step_iff (fun _ h => eqZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_pure
/-- One turn of the loop of _end_of_line(), where last is x (:94-99) -/
def txpBack (a : V × V) (x : V) : L (V ⊕ V) := do let c ← me a.1 "_char_at" [a.2, x] []; let b ← lift (neAny c (st " ")); let b ← lift (truthM b); if b = true then do let m ← rd a.1 "maxx"; let n ← lift (plusM "+" x (.int 1)); let b ← lift (ltZ n m); let b ← lift (truthM b); return .inr (if b = true then n else m) else do let b ← txpIs x 0; if b = true then return .inr x else do let x ← lift (subM x (.int 1)); return .inl x
def TxpBack (a : V × V) (w : World) (x : V) (s : S) (y : R (V ⊕ V)) : Prop := MethK a.1 "_char_at" [a.2, x] [] w s y fun c s => NeAny c (st " ") w s y fun b s => Truth b w s y fun b s => (b = true → ReadP a.1 "maxx" w s y fun m s => PlusAt "+" x (.int 1) w s y fun n s => LtZ n m w s y fun b s => Truth b w s y fun b s => y = (.ok (.inr (if b = true then n else m)), s)) ∧ (¬b = true → Behind (TxpIs x 0 w s) y fun b s => (b = true → y = (.ok (.inr x), s)) ∧ (¬b = true → SubAt x (.int 1) w s y fun x s => y = (.ok (.inl x), s)))
theorem txpBack_iff {a w x s y} : TxpBack a w x s y ↔ Gives (txpBack a x) w s y := by
  unfold TxpBack txpBack; exact step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => neAny_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => plusAt_iff h) fun _ _ => step_iff (fun _ h => ltZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_pure) (behind_iff (fun _ => txpIs_iff) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => subAt_iff h) fun _ _ => gives_pure))
/-- Textbox._end_of_line(self, y) (:88-100) -/
def txpEnd (a : V × V) : L V := do let _ ← me a.1 "_update_max_yx" [] []; let x ← rd a.1 "maxx"; loop (txpBack a) x >>= fun r => return r
def TxpEnd (a : V × V) (w : World) (s : S) (y : R V) : Prop := MethK a.1 "_update_max_yx" [] [] w s y fun _ s => ReadP a.1 "maxx" w s y fun x s => Behind (Runs (TxpBack a w) x s) y fun r s => y = (.ok (r), s)
theorem txpEnd_iff {a w s y} : TxpEnd a w s y ↔ Gives (txpEnd a) w s y := by
  unfold TxpEnd txpEnd; exact step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => gives_loop (At := TxpBack _ w) (step := txpBack _) fun _ _ _ => txpBack_iff) fun _ _ => gives_pure
/-- What _insert_printable_char() holds: the character, the place, the place to go back to and the cell that was there -/
structure TxpIns where
  ch : V
  y : V
  x : V
  back : Option (List V) := none
  old : Option V := none
/-- :107-108 -/
def txpOld (o : V) (q : TxpIns) : L (Option V) := do let b ← flagL o "insert_mode"; if b = true then do let c ← me o "_cell_at" [] []; return some c else return q.old
def TxpOld (o : V) (q : TxpIns) (w : World) (s : S) (y : R (Option V)) : Prop := Behind (FlagL o "insert_mode" w s) y fun b s => (b = true → MethK o "_cell_at" [] [] w s y fun c s => y = (.ok (some c), s)) ∧ (¬b = true → y = (.ok (q.old), s))
theorem txpOld_iff {o q w s y} : TxpOld o q w s y ↔ Gives (txpOld o q) w s y := by
  unfold TxpOld txpOld; exact behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (gives_pure)
/-- `y >= self.maxy and x >= self.maxx` -/
def txpCorner (o : V) (q : TxpIns) : L Bool := do let m ← rd o "maxy"; let b ← lift (geM q.y m); let b ← lift (truthM b); if b = true then do let m ← rd o "maxx"; let b ← lift (geM q.x m); lift (truthM b) >>= fun b => return b else return false
def TxpCorner (o : V) (q : TxpIns) (w : World) (s : S) (y : R Bool) : Prop := ReadP o "maxy" w s y fun m s => GeM q.y m w s y fun b s => Truth b w s y fun b s => (b = true → ReadP o "maxx" w s y fun m s => GeM q.x m w s y fun b s => Truth b w s y fun b s => y = (.ok (b), s)) ∧ (¬b = true → y = (.ok (false), s))
theorem txpCorner_iff {o q w s y} : TxpCorner o q w s y ↔ Gives (txpCorner o q) w s y := by
  unfold TxpCorner txpCorner; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => geM_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => geM_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_pure) (gives_pure)
/-- `not self.insert_mode or not self._isprint(oldch)` -/
def txpStop (o : V) (c : Option V) : L Bool := do let b ← flagL o "insert_mode"; if b = true then do let g ← rd o "_isprint"; optL c (fun k => (do let b ← app g [k] []; let b ← lift (truthM b); return !b)) (fail (builtinX "UnboundLocalError" ["NameError"] (cs "cannot access local variable 'oldch' where it is not associated with a value"))) else return true
def TxpStop (o : V) (c : Option V) (w : World) (s : S) (y : R Bool) : Prop := Behind (FlagL o "insert_mode" w s) y fun b s => (b = true → ReadP o "_isprint" w s y fun g s => (∀ k, c = some k → Called g [k] [] w s y fun b s => Truth b w s y fun b s => y = (.ok (!b), s)) ∧ (c = none → y = (.error (builtinX "UnboundLocalError" ["NameError"] (cs "cannot access local variable 'oldch' where it is not associated with a value")), s))) ∧ (¬b = true → y = (.ok (true), s))
theorem txpStop_iff {o c w s y} : TxpStop o c w s y ↔ Gives (txpStop o c) w s y := by
  unfold TxpStop txpStop; exact behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => optL_iff (fun _ => step_iff (fun _ h => called_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_pure) (gives_raise)) (gives_pure)
/-- `self.win.insch(self._decode(ch), ch & curses.A_ATTRIBUTES)` -/
def txpLast (o : V) (q : TxpIns) : L Unit := do let w1 ← rd o "win"; let f ← rd w1 "insch"; let t ← me o "_decode" [q.ch] []; let a ← txpAnd q.ch txpHighBits; let _ ← app f [t, .int a] []; return ()
def TxpLast (o : V) (q : TxpIns) (w : World) (s : S) (y : R Unit) : Prop := ReadP o "win" w s y fun w1 s => ReadP w1 "insch" w s y fun f s => MethK o "_decode" [q.ch] [] w s y fun t s => Behind (TxpAnd q.ch txpHighBits w s) y fun a s => Called f [t, .int a] [] w s y fun _ s => y = (.ok (()), s)
theorem txpLast_iff {o q w s y} : TxpLast o q w s y ↔ Gives (txpLast o q) w s y := by
  unfold TxpLast txpLast; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => behind_iff (fun _ => txpAnd_iff) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure
/-- One turn of the loop of _insert_printable_char() (:107-123) -/
def txpPut (o : V) (q : TxpIns) : L (TxpIns ⊕ Option (List V)) := do let c ← txpOld o q; let b ← txpCorner o q; if b = true then do let _ ← txpLast o q; return .inr q.back else do let w1 ← rd o "win"; let _ ← me w1 "addch" [q.ch] []; let b ← txpStop o c; if b = true then return .inr q.back else do let w1 ← rd o "win"; let p ← me w1 "getyx" [] []; let l ← lift (unpackS 2 p); return .inl ⟨c.getD .none, l.getD 0 .none, l.getD 1 .none, some (q.back.getD l), c⟩
def TxpPut (o : V) (w : World) (q : TxpIns) (s : S) (y : R (TxpIns ⊕ Option (List V))) : Prop := Behind (TxpOld o q w s) y fun c s => Behind (TxpCorner o q w s) y fun b s => (b = true → Behind (TxpLast o q w s) y fun _ s => y = (.ok (.inr q.back), s)) ∧ (¬b = true → ReadP o "win" w s y fun w1 s => MethK w1 "addch" [q.ch] [] w s y fun _ s => Behind (TxpStop o c w s) y fun b s => (b = true → y = (.ok (.inr q.back), s)) ∧ (¬b = true → ReadP o "win" w s y fun w1 s => MethK w1 "getyx" [] [] w s y fun p s => UnpackS 2 p w s y fun l s => y = (.ok (.inl ⟨c.getD .none, l.getD 0 .none, l.getD 1 .none, some (q.back.getD l), c⟩), s)))
theorem txpPut_iff {o w q s y} : TxpPut o w q s y ↔ Gives (txpPut o q) w s y := by
  unfold TxpPut txpPut; exact behind_iff (fun _ => txpOld_iff) fun _ _ => behind_iff (fun _ => txpCorner_iff) fun _ _ => gives_if (behind_iff (fun _ => txpLast_iff) fun _ _ => gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => behind_iff (fun _ => txpStop_iff) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => unpackS_iff h) fun _ _ => gives_pure))
/-- Textbox._insert_printable_char(self, ch) (:102-126) -/
def txpInsert (o ch : V) : L V := do let _ ← me o "_update_max_yx" [] []; let w1 ← rd o "win"; let p ← me w1 "getyx" [] []; let l ← lift (unpackS 2 p); let z := (⟨ch, l.getD 0 .none, l.getD 1 .none, none, none⟩ : TxpIns); let r ← loop (txpPut o) z; optL r (fun l => (do let w1 ← rd o "win"; let _ ← me w1 "move" l []; return V.none)) (return V.none)
def TxpInsert (o ch : V) (w : World) (s : S) (y : R V) : Prop := MethK o "_update_max_yx" [] [] w s y fun _ s => ReadP o "win" w s y fun w1 s => MethK w1 "getyx" [] [] w s y fun p s => UnpackS 2 p w s y fun l s => (let z := (⟨ch, l.getD 0 .none, l.getD 1 .none, none, none⟩ : TxpIns); Behind (Runs (TxpPut o w) z s) y fun r s => (∀ l, r = some l → ReadP o "win" w s y fun w1 s => MethK w1 "move" l [] w s y fun _ s => y = (.ok (V.none), s)) ∧ (r = none → y = (.ok (V.none), s)))
theorem txpInsert_iff {o ch w s y} : TxpInsert o ch w s y ↔ Gives (txpInsert o ch) w s y := by
  unfold TxpInsert txpInsert; exact step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => unpackS_iff h) fun _ _ => behind_iff (fun _ => gives_loop (At := TxpPut _ w) (step := txpPut _) fun _ _ _ => txpPut_iff) fun _ _ => optL_iff (fun _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (gives_pure)
/-- `self.win.move(y, x)` for a y and an x that are there -/
def txpMove (o i x : V) : L Unit := do let w1 ← rd o "win"; let _ ← me w1 "move" [i, x] []; return ()
def TxpMove (o i x : V) (w : World) (s : S) (y : R Unit) : Prop := ReadP o "win" w s y fun w1 s => MethK w1 "move" [i, x] [] w s y fun _ s => y = (.ok (()), s)
theorem txpMove_iff {o i x w s y} : TxpMove o i x w s y ↔ Gives (txpMove o i x) w s y := by
  unfold TxpMove txpMove; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- What do_command() holds: self, ch and the place of the cursor -/
structure TxpAt where
  self : V
  ch : V
  y : V
  x : V
/-- `self.win.n()` -/
def txpWin (o : V) (n : String) : L Unit := do let w1 ← rd o "win"; let _ ← me w1 n [] []; return ()
def TxpWin (o : V) (n : String) (w : World) (s : S) (y : R Unit) : Prop := ReadP o "win" w s y fun w1 s => MethK w1 n [] [] w s y fun _ s => y = (.ok (()), s)
theorem txpWin_iff {o n w s y} : TxpWin o n w s y ↔ Gives (txpWin o n) w s y := by
  unfold TxpWin txpWin; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- `y + 1` for d = 1, and `y - 1` for d = -1 -/
def txpUp (i : V) (d : Int) : L V := do if d = 1 then lift (plusM "+" i (.int 1)) >>= fun r => return r else lift (subM i (.int 1)) >>= fun r => return r
def TxpUp (i : V) (d : Int) (w : World) (s : S) (y : R V) : Prop := (d = 1 → PlusAt "+" i (.int 1) w s y fun r s => y = (.ok (r), s)) ∧ (¬d = 1 → SubAt i (.int 1) w s y fun r s => y = (.ok (r), s))
theorem txpUp_iff {i d w s y} : TxpUp i d w s y ↔ Gives (txpUp i d) w s y := by
  unfold TxpUp txpUp; exact gives_if (step_iff (fun _ h => plusAt_iff h) fun _ _ => gives_pure) (step_iff (fun _ h => subAt_iff h) fun _ _ => gives_pure)
/-- `self.win.move(y + d, x)` -/
def txpGo (o i : V) (d : Int) (x : V) : L Unit := do let w1 ← rd o "win"; let f ← rd w1 "move"; let q ← txpUp i d; let _ ← app f [q, x] []; return ()
def TxpGo (o i : V) (d : Int) (x : V) (w : World) (s : S) (y : R Unit) : Prop := ReadP o "win" w s y fun w1 s => ReadP w1 "move" w s y fun f s => Behind (TxpUp i d w s) y fun q s => Called f [q, x] [] w s y fun _ s => y = (.ok (()), s)
theorem txpGo_iff {o i d x w s y} : TxpGo o i d x w s y ↔ Gives (txpGo o i d x) w s y := by
  unfold TxpGo txpGo; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => txpUp_iff) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure
/-- `self.win.move(y + d, self._end_of_line(y + d))` -/
def txpGoEnd (o i : V) (d : Int) : L Unit := do let w1 ← rd o "win"; let f ← rd w1 "move"; let q ← txpUp i d; let g ← rd o "_end_of_line"; let r ← txpUp i d; let e ← app g [r] []; let _ ← app f [q, e] []; return ()
def TxpGoEnd (o i : V) (d : Int) (w : World) (s : S) (y : R Unit) : Prop := ReadP o "win" w s y fun w1 s => ReadP w1 "move" w s y fun f s => Behind (TxpUp i d w s) y fun q s => ReadP o "_end_of_line" w s y fun g s => Behind (TxpUp i d w s) y fun r s => Called g [r] [] w s y fun e s => Called f [q, e] [] w s y fun _ s => y = (.ok (()), s)
theorem txpGoEnd_iff {o i d w s y} : TxpGoEnd o i d w s y ↔ Gives (txpGoEnd o i d) w s y := by
  unfold TxpGoEnd txpGoEnd; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => txpUp_iff) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => txpUp_iff) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure
/-- `self.win.move(y, self.maxx)`, with y - 1 when up holds -/
def txpGoMax (o i : V) (up : Bool) : L Unit := do let w1 ← rd o "win"; let f ← rd w1 "move"; if up = true then do let q ← lift (subM i (.int 1)); let x ← rd o "maxx"; let _ ← app f [q, x] []; return () else do let x ← rd o "maxx"; let _ ← app f [i, x] []; return ()
def TxpGoMax (o i : V) (up : Bool) (w : World) (s : S) (y : R Unit) : Prop := ReadP o "win" w s y fun w1 s => ReadP w1 "move" w s y fun f s => (up = true → SubAt i (.int 1) w s y fun q s => ReadP o "maxx" w s y fun x s => Called f [q, x] [] w s y fun _ s => y = (.ok (()), s)) ∧ (¬up = true → ReadP o "maxx" w s y fun x s => Called f [i, x] [] w s y fun _ s => y = (.ok (()), s))
theorem txpGoMax_iff {o i up w s y} : TxpGoMax o i up w s y ↔ Gives (txpGoMax o i up) w s y := by
  unfold TxpGoMax txpGoMax; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (step_iff (fun _ h => subAt_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure)
/-- `self.win.move(y, x + d)` -/
def txpSide (o i x : V) (d : Int) : L Unit := do let w1 ← rd o "win"; let f ← rd w1 "move"; let q ← txpUp x d; let _ ← app f [i, q] []; return ()
def TxpSide (o i x : V) (d : Int) (w : World) (s : S) (y : R Unit) : Prop := ReadP o "win" w s y fun w1 s => ReadP w1 "move" w s y fun f s => Behind (TxpUp x d w s) y fun q s => Called f [i, q] [] w s y fun _ s => y = (.ok (()), s)
theorem txpSide_iff {o i x d w s y} : TxpSide o i x d w s y ↔ Gives (txpSide o i x d) w s y := by
  unfold TxpSide txpSide; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => txpUp_iff) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure
/-- :149-150, then 1 -/
def txpRub (a : TxpAt) : L V := do let b ← ptmIn a.ch (V.list [.int 8, .int 263, .int 127]); if b = true then do let _ ← txpWin a.self "delch"; return .int 1 else return .int 1
def TxpRub (a : TxpAt) (w : World) (s : S) (y : R V) : Prop := Behind (PtmIn a.ch (V.list [.int 8, .int 263, .int 127]) w s) y fun b s => (b = true → Behind (TxpWin a.self "delch" w s) y fun _ s => y = (.ok (.int 1), s)) ∧ (¬b = true → y = (.ok (.int 1), s))
theorem txpRub_iff {a w s y} : TxpRub a w s y ↔ Gives (txpRub a) w s y := by
  unfold TxpRub txpRub; exact behind_iff (fun _ => ptmIn_iff) fun _ _ => gives_if (behind_iff (fun _ => txpWin_iff) fun _ _ => gives_pure) (gives_pure)
/-- ^b, ^h and their keys (:141-150) -/
def txpLeft (a : TxpAt) : L V := do let b ← lift (gtZ a.x (.int 0)); let b ← lift (truthM b); if b = true then do let _ ← txpSide a.self a.y a.x (-1); txpRub a else do let b ← txpIs a.y 0; if b = true then txpRub a else do let b ← flagL a.self "stripspaces"; if b = true then do let _ ← txpGoEnd a.self a.y (-1); txpRub a else do let _ ← txpGoMax a.self a.y true; txpRub a
def TxpLeft (a : TxpAt) (w : World) (s : S) (y : R V) : Prop := GtZ a.x (.int 0) w s y fun b s => Truth b w s y fun b s => (b = true → Behind (TxpSide a.self a.y a.x (-1) w s) y fun _ s => TxpRub a w s y) ∧ (¬b = true → Behind (TxpIs a.y 0 w s) y fun b s => (b = true → TxpRub a w s y) ∧ (¬b = true → Behind (FlagL a.self "stripspaces" w s) y fun b s => (b = true → Behind (TxpGoEnd a.self a.y (-1) w s) y fun _ s => TxpRub a w s y) ∧ (¬b = true → Behind (TxpGoMax a.self a.y true w s) y fun _ s => TxpRub a w s y)))
theorem txpLeft_iff {a w s y} : TxpLeft a w s y ↔ Gives (txpLeft a) w s y := by
  unfold TxpLeft txpLeft; exact step_iff (fun _ h => gtZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (behind_iff (fun _ => txpSide_iff) fun _ _ => txpRub_iff) (behind_iff (fun _ => txpIs_iff) fun _ _ => gives_if (txpRub_iff) (behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (behind_iff (fun _ => txpGoEnd_iff) fun _ _ => txpRub_iff) (behind_iff (fun _ => txpGoMax_iff) fun _ _ => txpRub_iff)))
/-- ^e (:154-157) -/
def txpEol (a : TxpAt) : L V := do let b ← flagL a.self "stripspaces"; if b = true then do let w1 ← rd a.self "win"; let f ← rd w1 "move"; let e ← me a.self "_end_of_line" [a.y] []; let _ ← app f [a.y, e] []; return .int 1 else do let _ ← txpGoMax a.self a.y false; return .int 1
def TxpEol (a : TxpAt) (w : World) (s : S) (y : R V) : Prop := Behind (FlagL a.self "stripspaces" w s) y fun b s => (b = true → ReadP a.self "win" w s y fun w1 s => ReadP w1 "move" w s y fun f s => MethK a.self "_end_of_line" [a.y] [] w s y fun e s => Called f [a.y, e] [] w s y fun _ s => y = (.ok (.int 1), s)) ∧ (¬b = true → Behind (TxpGoMax a.self a.y false w s) y fun _ s => y = (.ok (.int 1), s))
theorem txpEol_iff {a w s y} : TxpEol a w s y ↔ Gives (txpEol a) w s y := by
  unfold TxpEol txpEol; exact behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure) (behind_iff (fun _ => txpGoMax_iff) fun _ _ => gives_pure)
/-- ^f (:159-164) -/
def txpRight (a : TxpAt) : L V := do let m ← rd a.self "maxx"; let b ← lift (ltZ a.x m); let b ← lift (truthM b); if b = true then do let _ ← txpSide a.self a.y a.x 1; return .int 1 else do let m ← rd a.self "maxy"; let b ← lift (eqZ a.y m); let b ← lift (truthM b); if b = true then return .int 1 else do let _ ← txpGo a.self a.y 1 (.int 0); return .int 1
def TxpRight (a : TxpAt) (w : World) (s : S) (y : R V) : Prop := ReadP a.self "maxx" w s y fun m s => LtZ a.x m w s y fun b s => Truth b w s y fun b s => (b = true → Behind (TxpSide a.self a.y a.x 1 w s) y fun _ s => y = (.ok (.int 1), s)) ∧ (¬b = true → ReadP a.self "maxy" w s y fun m s => EqZ w y a.y m s fun b s => Truth b w s y fun b s => (b = true → y = (.ok (.int 1), s)) ∧ (¬b = true → Behind (TxpGo a.self a.y 1 (.int 0) w s) y fun _ s => y = (.ok (.int 1), s)))
theorem txpRight_iff {a w s y} : TxpRight a w s y ↔ Gives (txpRight a) w s y := by
  unfold TxpRight txpRight; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => ltZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (behind_iff (fun _ => txpSide_iff) fun _ _ => gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => eqZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (behind_iff (fun _ => txpGo_iff) fun _ _ => gives_pure))
/-- ^j (:168-171) -/
def txpNext (a : TxpAt) : L V := do let m ← rd a.self "maxy"; let b ← txpIs m 0; if b = true then return .int 0 else do let m ← rd a.self "maxy"; let b ← lift (ltZ a.y m); let b ← lift (truthM b); if b = true then do let _ ← txpGo a.self a.y 1 (.int 0); return .int 1 else return .int 1
def TxpNext (a : TxpAt) (w : World) (s : S) (y : R V) : Prop := ReadP a.self "maxy" w s y fun m s => Behind (TxpIs m 0 w s) y fun b s => (b = true → y = (.ok (.int 0), s)) ∧ (¬b = true → ReadP a.self "maxy" w s y fun m s => LtZ a.y m w s y fun b s => Truth b w s y fun b s => (b = true → Behind (TxpGo a.self a.y 1 (.int 0) w s) y fun _ s => y = (.ok (.int 1), s)) ∧ (¬b = true → y = (.ok (.int 1), s)))
theorem txpNext_iff {a w s y} : TxpNext a w s y ↔ Gives (txpNext a) w s y := by
  unfold TxpNext txpNext; exact step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => txpIs_iff) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => ltZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (behind_iff (fun _ => txpGo_iff) fun _ _ => gives_pure) (gives_pure))
/-- :177-178 -/
def txpClear (a : TxpAt) : L V := do let _ ← txpMove a.self a.y a.x; let _ ← txpWin a.self "clrtoeol"; return .int 1
def TxpClear (a : TxpAt) (w : World) (s : S) (y : R V) : Prop := Behind (TxpMove a.self a.y a.x w s) y fun _ s => Behind (TxpWin a.self "clrtoeol" w s) y fun _ s => y = (.ok (.int 1), s)
theorem txpClear_iff {a w s y} : TxpClear a w s y ↔ Gives (txpClear a) w s y := by
  unfold TxpClear txpClear; exact behind_iff (fun _ => txpMove_iff) fun _ _ => behind_iff (fun _ => txpWin_iff) fun _ _ => gives_pure
/-- ^k (:173-178) -/
def txpKill (a : TxpAt) : L V := do let b ← txpIs a.x 0; if b = true then do let e ← me a.self "_end_of_line" [a.y] []; let b ← txpIs e 0; if b = true then do let _ ← txpWin a.self "deleteln"; return .int 1 else txpClear a else txpClear a
def TxpKill (a : TxpAt) (w : World) (s : S) (y : R V) : Prop := Behind (TxpIs a.x 0 w s) y fun b s => (b = true → MethK a.self "_end_of_line" [a.y] [] w s y fun e s => Behind (TxpIs e 0 w s) y fun b s => (b = true → Behind (TxpWin a.self "deleteln" w s) y fun _ s => y = (.ok (.int 1), s)) ∧ (¬b = true → TxpClear a w s y)) ∧ (¬b = true → TxpClear a w s y)
theorem txpKill_iff {a w s y} : TxpKill a w s y ↔ Gives (txpKill a) w s y := by
  unfold TxpKill txpKill; exact behind_iff (fun _ => txpIs_iff) fun _ _ => gives_if (step_iff (fun _ h => methK_iff' h) fun _ _ => behind_iff (fun _ => txpIs_iff) fun _ _ => gives_if (behind_iff (fun _ => txpWin_iff) fun _ _ => gives_pure) (txpClear_iff)) (txpClear_iff)
/-- :183-185 for d = 1 and :190-192 for d = -1 -/
def txpFar (a : TxpAt) (d : Int) : L V := do let _ ← txpGo a.self a.y d a.x; let g ← rd a.self "_end_of_line"; let q ← txpUp a.y d; let e ← app g [q] []; let b ← lift (gtZ a.x e); let b ← lift (truthM b); if b = true then do let _ ← txpGoEnd a.self a.y d; return .int 1 else return .int 1
def TxpFar (a : TxpAt) (d : Int) (w : World) (s : S) (y : R V) : Prop := Behind (TxpGo a.self a.y d a.x w s) y fun _ s => ReadP a.self "_end_of_line" w s y fun g s => Behind (TxpUp a.y d w s) y fun q s => Called g [q] [] w s y fun e s => GtZ a.x e w s y fun b s => Truth b w s y fun b s => (b = true → Behind (TxpGoEnd a.self a.y d w s) y fun _ s => y = (.ok (.int 1), s)) ∧ (¬b = true → y = (.ok (.int 1), s))
theorem txpFar_iff {a d w s y} : TxpFar a d w s y ↔ Gives (txpFar a d) w s y := by
  unfold TxpFar txpFar; exact behind_iff (fun _ => txpGo_iff) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => txpUp_iff) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => step_iff (fun _ h => gtZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (behind_iff (fun _ => txpGoEnd_iff) fun _ _ => gives_pure) (gives_pure)
/-- ^n (:182-185) -/
def txpDown (a : TxpAt) : L V := do let m ← rd a.self "maxy"; let b ← lift (ltZ a.y m); let b ← lift (truthM b); if b = true then txpFar a 1 else return .int 1
def TxpDown (a : TxpAt) (w : World) (s : S) (y : R V) : Prop := ReadP a.self "maxy" w s y fun m s => LtZ a.y m w s y fun b s => Truth b w s y fun b s => (b = true → TxpFar a 1 w s y) ∧ (¬b = true → y = (.ok (.int 1), s))
theorem txpDown_iff {a w s y} : TxpDown a w s y ↔ Gives (txpDown a) w s y := by
  unfold TxpDown txpDown; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => ltZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (txpFar_iff) (gives_pure)
/-- ^p (:189-192) -/
def txpRise (a : TxpAt) : L V := do let b ← lift (gtZ a.y (.int 0)); let b ← lift (truthM b); if b = true then txpFar a (-1) else return .int 1
def TxpRise (a : TxpAt) (w : World) (s : S) (y : R V) : Prop := GtZ a.y (.int 0) w s y fun b s => Truth b w s y fun b s => (b = true → TxpFar a (-1) w s y) ∧ (¬b = true → y = (.ok (.int 1), s))
theorem txpRise_iff {a w s y} : TxpRise a w s y ↔ Gives (txpRise a) w s y := by
  unfold TxpRise txpRise; exact step_iff (fun _ h => gtZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (txpFar_iff) (gives_pure)
/-- self.win.n(), and then 1 -/
def txpOne (o : V) (n : String) : L V := do let _ ← txpWin o n; return .int 1
def TxpOne (o : V) (n : String) (w : World) (s : S) (y : R V) : Prop := Behind (TxpWin o n w s) y fun _ s => y = (.ok (.int 1), s)
theorem txpOne_iff {o n w s y} : TxpOne o n w s y ↔ Gives (txpOne o n) w s y := by
  unfold TxpOne txpOne; exact behind_iff (fun _ => txpWin_iff) fun _ _ => gives_pure
/-- :186-193 -/
def txpLow (a : TxpAt) : L V := do let b ← txpIs a.ch 15; if b = true then txpOne a.self "insertln" else do let b ← ptmIn a.ch (V.list [.int 16, .int 259]); if b = true then txpRise a else return .int 1
def TxpLow (a : TxpAt) (w : World) (s : S) (y : R V) : Prop := Behind (TxpIs a.ch 15 w s) y fun b s => (b = true → TxpOne a.self "insertln" w s y) ∧ (¬b = true → Behind (PtmIn a.ch (V.list [.int 16, .int 259]) w s) y fun b s => (b = true → TxpRise a w s y) ∧ (¬b = true → y = (.ok (.int 1), s)))
theorem txpLow_iff {a w s y} : TxpLow a w s y ↔ Gives (txpLow a) w s y := by
  unfold TxpLow txpLow; exact behind_iff (fun _ => txpIs_iff) fun _ _ => gives_if (txpOne_iff) (behind_iff (fun _ => ptmIn_iff) fun _ _ => gives_if (txpRise_iff) (gives_pure))
/-- :165-193 -/
def txpMid (a : TxpAt) : L V := do let b ← txpIs a.ch 7; if b = true then return .int 0 else do let b ← txpIs a.ch 10; if b = true then txpNext a else do let b ← txpIs a.ch 11; if b = true then txpKill a else do let b ← txpIs a.ch 12; if b = true then txpOne a.self "refresh" else do let b ← ptmIn a.ch (V.list [.int 14, .int 258]); if b = true then txpDown a else txpLow a
def TxpMid (a : TxpAt) (w : World) (s : S) (y : R V) : Prop := Behind (TxpIs a.ch 7 w s) y fun b s => (b = true → y = (.ok (.int 0), s)) ∧ (¬b = true → Behind (TxpIs a.ch 10 w s) y fun b s => (b = true → TxpNext a w s y) ∧ (¬b = true → Behind (TxpIs a.ch 11 w s) y fun b s => (b = true → TxpKill a w s y) ∧ (¬b = true → Behind (TxpIs a.ch 12 w s) y fun b s => (b = true → TxpOne a.self "refresh" w s y) ∧ (¬b = true → Behind (PtmIn a.ch (V.list [.int 14, .int 258]) w s) y fun b s => (b = true → TxpDown a w s y) ∧ (¬b = true → TxpLow a w s y)))))
theorem txpMid_iff {a w s y} : TxpMid a w s y ↔ Gives (txpMid a) w s y := by
  unfold TxpMid txpMid; exact behind_iff (fun _ => txpIs_iff) fun _ _ => gives_if (gives_pure) (behind_iff (fun _ => txpIs_iff) fun _ _ => gives_if (txpNext_iff) (behind_iff (fun _ => txpIs_iff) fun _ _ => gives_if (txpKill_iff) (behind_iff (fun _ => txpIs_iff) fun _ _ => gives_if (txpOne_iff) (behind_iff (fun _ => ptmIn_iff) fun _ _ => gives_if (txpDown_iff) (txpLow_iff)))))
/-- :135-193 -/
def txpTop (a : TxpAt) : L V := do let b ← txpIs a.ch 1; if b = true then do let _ ← txpMove a.self a.y (.int 0); return .int 1 else do let b ← ptmIn a.ch (V.list [.int 2, .int 260, .int 8, .int 263, .int 127]); if b = true then txpLeft a else do let b ← txpIs a.ch 4; if b = true then txpOne a.self "delch" else do let b ← txpIs a.ch 5; if b = true then txpEol a else do let b ← ptmIn a.ch (V.list [.int 6, .int 261]); if b = true then txpRight a else txpMid a
def TxpTop (a : TxpAt) (w : World) (s : S) (y : R V) : Prop := Behind (TxpIs a.ch 1 w s) y fun b s => (b = true → Behind (TxpMove a.self a.y (.int 0) w s) y fun _ s => y = (.ok (.int 1), s)) ∧ (¬b = true → Behind (PtmIn a.ch (V.list [.int 2, .int 260, .int 8, .int 263, .int 127]) w s) y fun b s => (b = true → TxpLeft a w s y) ∧ (¬b = true → Behind (TxpIs a.ch 4 w s) y fun b s => (b = true → TxpOne a.self "delch" w s y) ∧ (¬b = true → Behind (TxpIs a.ch 5 w s) y fun b s => (b = true → TxpEol a w s y) ∧ (¬b = true → Behind (PtmIn a.ch (V.list [.int 6, .int 261]) w s) y fun b s => (b = true → TxpRight a w s y) ∧ (¬b = true → TxpMid a w s y)))))
theorem txpTop_iff {a w s y} : TxpTop a w s y ↔ Gives (txpTop a) w s y := by
  unfold TxpTop txpTop; exact behind_iff (fun _ => txpIs_iff) fun _ _ => gives_if (behind_iff (fun _ => txpMove_iff) fun _ _ => gives_pure) (behind_iff (fun _ => ptmIn_iff) fun _ _ => gives_if (txpLeft_iff) (behind_iff (fun _ => txpIs_iff) fun _ _ => gives_if (txpOne_iff) (behind_iff (fun _ => txpIs_iff) fun _ _ => gives_if (txpEol_iff) (behind_iff (fun _ => ptmIn_iff) fun _ _ => gives_if (txpRight_iff) (txpMid_iff)))))
/-- Textbox.do_command(self, ch) (:128-193) -/
def txpCommand (o ch : V) : L V := do let _ ← me o "_update_max_yx" [] []; let w1 ← rd o "win"; let p ← me w1 "getyx" [] []; let l ← lift (unpackS 2 p); let _ ← sets o "lastcmd" ch; let b ← askB o "_printable_key" [ch] []; if b = true then do let _ ← me o "_insert_printable_char" [ch] []; return .int 1 else do let a := (⟨o, ch, l.getD 0 .none, l.getD 1 .none⟩ : TxpAt); txpTop a
def TxpCommand (o ch : V) (w : World) (s : S) (y : R V) : Prop := MethK o "_update_max_yx" [] [] w s y fun _ s => ReadP o "win" w s y fun w1 s => MethK w1 "getyx" [] [] w s y fun p s => UnpackS 2 p w s y fun l s => Put o "lastcmd" ch w s y fun s => Behind (AskB o "_printable_key" [ch] [] w s) y fun b s => (b = true → MethK o "_insert_printable_char" [ch] [] w s y fun _ s => y = (.ok (.int 1), s)) ∧ (¬b = true → (let a := (⟨o, ch, l.getD 0 .none, l.getD 1 .none⟩ : TxpAt); TxpTop a w s y))
theorem txpCommand_iff {o ch w s y} : TxpCommand o ch w s y ↔ Gives (txpCommand o ch) w s y := by
  unfold TxpCommand txpCommand; exact step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => unpackS_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => behind_iff (fun _ => askB_iff) fun _ _ => gives_if (step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (txpTop_iff)
/-- `self.stripspaces and x > stop` -/
def txpPast (o stop x : V) : L Bool := do let b ← flagL o "stripspaces"; if b = true then do let b ← lift (gtZ x stop); lift (truthM b) >>= fun b => return b else return false
def TxpPast (o stop x : V) (w : World) (s : S) (y : R Bool) : Prop := Behind (FlagL o "stripspaces" w s) y fun b s => (b = true → GtZ x stop w s y fun b s => Truth b w s y fun b s => y = (.ok (b), s)) ∧ (¬b = true → y = (.ok (false), s))
theorem txpPast_iff {o stop x w s y} : TxpPast o stop x w s y ↔ Gives (txpPast o stop x) w s y := by
  unfold TxpPast txpPast; exact behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (step_iff (fun _ h => gtZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_pure) (gives_pure)
structure TxpRow where
  self : V
  y : V
  stop : V
  last : Int
/-- One turn of the loop over the columns from q.2 to a.last (:204-207) -/
def txpAdd (a : TxpRow) (q : V × Int) : L ((V × Int) ⊕ V) := do if a.last < q.2 then return .inr q.1 else do let b ← txpPast a.self a.stop (.int q.2); if b = true then return .inr q.1 else do let c ← me a.self "_char_at" [a.y, .int q.2] []; let r ← lift (plusM "+" q.1 c); return .inl (r, q.2 + 1)
def TxpAdd (a : TxpRow) (w : World) (q : V × Int) (s : S) (y : R ((V × Int) ⊕ V)) : Prop := (a.last < q.2 → y = (.ok (.inr q.1), s)) ∧ (¬(a.last < q.2) → Behind (TxpPast a.self a.stop (.int q.2) w s) y fun b s => (b = true → y = (.ok (.inr q.1), s)) ∧ (¬b = true → MethK a.self "_char_at" [a.y, .int q.2] [] w s y fun c s => PlusAt "+" q.1 c w s y fun r s => y = (.ok (.inl (r, q.2 + 1)), s)))
theorem txpAdd_iff {a w q s y} : TxpAdd a w q s y ↔ Gives (txpAdd a q) w s y := by
  unfold TxpAdd txpAdd; exact gives_if (gives_pure) (behind_iff (fun _ => txpPast_iff) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => plusAt_iff h) fun _ _ => gives_pure))
/-- The last member of `range(self.n + 1)`, which has none when this is below 0 -/
def txpBound (o : V) (n : String) : L Int := do let m ← rd o n; let q ← lift (plusM "+" m (.int 1)); optL (numOf q) (fun i => (return i - 1)) (do if isObj q = true then fail badShape else fail (typeX (cs "'" ++ kindName q ++ cs "' object cannot be interpreted as an integer")))
def TxpBound (o : V) (n : String) (w : World) (s : S) (y : R Int) : Prop := ReadP o n w s y fun m s => PlusAt "+" m (.int 1) w s y fun q s => (∀ i, (numOf q) = some i → y = (.ok (i - 1), s)) ∧ ((numOf q) = none → (isObj q = true → y = (.error badShape, s)) ∧ (¬(isObj q = true) → y = (.error (typeX (cs "'" ++ kindName q ++ cs "' object cannot be interpreted as an integer")), s)))
theorem txpBound_iff {o n w s y} : TxpBound o n w s y ↔ Gives (txpBound o n) w s y := by
  unfold TxpBound txpBound; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => plusAt_iff h) fun _ _ => optL_iff (fun _ => gives_pure) (gives_if (gives_raise) (gives_raise))
/-- `stop == 0 and self.stripspaces` -/
def txpBlank (o stop : V) : L Bool := do let b ← txpIs stop 0; if b = true then flagL o "stripspaces" >>= fun b => return b else return false
def TxpBlank (o stop : V) (w : World) (s : S) (y : R Bool) : Prop := Behind (TxpIs stop 0 w s) y fun b s => (b = true → Behind (FlagL o "stripspaces" w s) y fun b s => y = (.ok (b), s)) ∧ (¬b = true → y = (.ok (false), s))
theorem txpBlank_iff {o stop w s y} : TxpBlank o stop w s y ↔ Gives (txpBlank o stop) w s y := by
  unfold TxpBlank txpBlank; exact behind_iff (fun _ => txpIs_iff) fun _ _ => gives_if (behind_iff (fun _ => flagL_iff) fun _ _ => gives_pure) (gives_pure)
/-- One turn of the loop over the lines (:200-209), where i is the line and r the text so far -/
def txpLine (o i r : V) : L V := do let w1 ← rd o "win"; let _ ← me w1 "move" [i, .int 0] []; let p ← me o "_end_of_line" [i] []; let b ← txpBlank o p; if b = true then return r else do let n ← txpBound o "maxx"; let a := (⟨o, i, p, n⟩ : TxpRow); let z := ((r, 0) : V × Int); let r ← loop (txpAdd a) z; let m ← rd o "maxy"; let b ← lift (gtZ m (.int 0)); let b ← lift (truthM b); if b = true then lift (plusM "+" r (st "\n")) >>= fun r => return r else return r
def TxpLine (o i r : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "win" w s y fun w1 s => MethK w1 "move" [i, .int 0] [] w s y fun _ s => MethK o "_end_of_line" [i] [] w s y fun p s => Behind (TxpBlank o p w s) y fun b s => (b = true → y = (.ok (r), s)) ∧ (¬b = true → Behind (TxpBound o "maxx" w s) y fun n s => (let a := (⟨o, i, p, n⟩ : TxpRow); (let z := ((r, 0) : V × Int); Behind (Runs (TxpAdd a w) z s) y fun r s => ReadP o "maxy" w s y fun m s => GtZ m (.int 0) w s y fun b s => Truth b w s y fun b s => (b = true → PlusAt "+" r (st "\n") w s y fun r s => y = (.ok (r), s)) ∧ (¬b = true → y = (.ok (r), s)))))
theorem txpLine_iff {o i r w s y} : TxpLine o i r w s y ↔ Gives (txpLine o i r) w s y := by
  unfold TxpLine txpLine; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => behind_iff (fun _ => txpBlank_iff) fun _ _ => gives_if (gives_pure) (behind_iff (fun _ => txpBound_iff) fun _ _ => behind_iff (fun _ => gives_loop (At := TxpAdd _ w) (step := txpAdd _) fun _ _ _ => txpAdd_iff) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => gtZ_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => plusAt_iff h) fun _ _ => gives_pure) (gives_pure))
/-- The loop over the lines from q.2 to a.2 -/
def txpLines (a : V × Int) (q : V × Int) : L ((V × Int) ⊕ V) := do if a.2 < q.2 then return .inr q.1 else do let r ← txpLine a.1 (.int q.2) q.1; return .inl (r, q.2 + 1)
def TxpLines (a : V × Int) (w : World) (q : V × Int) (s : S) (y : R ((V × Int) ⊕ V)) : Prop := (a.2 < q.2 → y = (.ok (.inr q.1), s)) ∧ (¬(a.2 < q.2) → Behind (TxpLine a.1 (.int q.2) q.1 w s) y fun r s => y = (.ok (.inl (r, q.2 + 1)), s))
theorem txpLines_iff {a w q s y} : TxpLines a w q s y ↔ Gives (txpLines a q) w s y := by
  unfold TxpLines txpLines; exact gives_if (gives_pure) (behind_iff (fun _ => txpLine_iff) fun _ _ => gives_pure)
/-- Textbox.gather(self) (:195-210) -/
def txpGather (o : V) : L V := do let _ ← me o "_update_max_yx" [] []; let n ← txpBound o "maxy"; let a := ((o, n) : V × Int); let z := ((st "", 0) : V × Int); loop (txpLines a) z >>= fun r => return r
def TxpGather (o : V) (w : World) (s : S) (y : R V) : Prop := MethK o "_update_max_yx" [] [] w s y fun _ s => Behind (TxpBound o "maxy" w s) y fun n s => (let a := ((o, n) : V × Int); (let z := ((st "", 0) : V × Int); Behind (Runs (TxpLines a w) z s) y fun r s => y = (.ok (r), s)))
theorem txpGather_iff {o w s y} : TxpGather o w s y ↔ Gives (txpGather o) w s y := by
  unfold TxpGather txpGather; exact step_iff (fun _ h => methK_iff' h) fun _ _ => behind_iff (fun _ => txpBound_iff) fun _ _ => behind_iff (fun _ => gives_loop (At := TxpLines _ w) (step := txpLines _) fun _ _ _ => txpLines_iff) fun _ _ => gives_pure
/-- ch, or validate(ch) when validate is true -/
def txpSeen (v ch : V) : L V := do let b ← lift (truthM v); if b = true then app v [ch] [] >>= fun r => return r else return ch
def TxpSeen (v ch : V) (w : World) (s : S) (y : R V) : Prop := Truth v w s y fun b s => (b = true → Called v [ch] [] w s y fun r s => y = (.ok (r), s)) ∧ (¬b = true → y = (.ok (ch), s))
theorem txpSeen_iff {v ch w s y} : TxpSeen v ch w s y ↔ Gives (txpSeen v ch) w s y := by
  unfold TxpSeen txpSeen; exact step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (step_iff (fun _ h => called_iff h) fun _ _ => gives_pure) (gives_pure)
/-- One turn of the loop of edit(), where validate is a.2 (:215-222) -/
def txpTurn (a : V × V) (u : Unit) : L (Unit ⊕ Unit) := do let w1 ← rd a.1 "win"; let c ← me w1 "getch" [] []; let c ← txpSeen a.2 c; let b ← lift (truthM c); if b = true then do let b ← askB a.1 "do_command" [c] []; if b = true then do let w1 ← rd a.1 "win"; let _ ← me w1 "refresh" [] []; return .inl u else return .inr u else return .inl u
def TxpTurn (a : V × V) (w : World) (u : Unit) (s : S) (y : R (Unit ⊕ Unit)) : Prop := ReadP a.1 "win" w s y fun w1 s => MethK w1 "getch" [] [] w s y fun c s => Behind (TxpSeen a.2 c w s) y fun c s => Truth c w s y fun b s => (b = true → Behind (AskB a.1 "do_command" [c] [] w s) y fun b s => (b = true → ReadP a.1 "win" w s y fun w1 s => MethK w1 "refresh" [] [] w s y fun _ s => y = (.ok (.inl u), s)) ∧ (¬b = true → y = (.ok (.inr u), s))) ∧ (¬b = true → y = (.ok (.inl u), s))
theorem txpTurn_iff {a w u s y} : TxpTurn a w u s y ↔ Gives (txpTurn a u) w s y := by
  unfold TxpTurn txpTurn; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => behind_iff (fun _ => txpSeen_iff) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (behind_iff (fun _ => askB_iff) fun _ _ => gives_if (step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (gives_pure)) (gives_pure)
/-- Textbox.edit(self, validate=None) (:212-223) -/
def txpEdit (o : V) (validate : Option V) : L V := do let v := dflt validate .none; let a := ((o, v) : V × V); let _r ← loop (txpTurn a) (); me o "gather" [] [] >>= fun r => return r
def TxpEdit (o : V) (validate : Option V) (w : World) (s : S) (y : R V) : Prop := ∀ v, Arg validate .none v → (let a := ((o, v) : V × V); Behind (Runs (TxpTurn a w) () s) y fun _r s => MethK o "gather" [] [] w s y fun r s => y = (.ok (r), s))
theorem txpEdit_iff {o validate w s y} : TxpEdit o validate w s y ↔ Gives (txpEdit o validate) w s y := by
  unfold TxpEdit txpEdit; exact (one_iff fun _ => arg_iff).trans (behind_iff (fun _ => gives_loop (At := TxpTurn _ w) (step := txpTurn _) fun _ _ _ => txpTurn_iff) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure)
/-- test_editbox(stdscr) (:226-233) -/
def txpTest (scr : V) : L V := do let _ ← me scr "addstr" [.int 13, .int 20, st "Use Ctrl-G to end editing."] []; let q ← fn "curses.newwin" [.int 4, .int 9, .int 15, .int 20] []; let _ ← fn "rectangle" [scr, .int 14, .int 19, .int 19, .int 29] []; let _ ← me scr "refresh" [] []; let t ← fn "Textbox" [q] []; me t "edit" [] [] >>= fun r => return r
def TxpTest (scr : V) (w : World) (s : S) (y : R V) : Prop := MethK scr "addstr" [.int 13, .int 20, st "Use Ctrl-G to end editing."] [] w s y fun _ s => On (w.ask "curses.newwin" [.int 4, .int 9, .int 15, .int 20] s []) y fun q s => On (w.ask "rectangle" [scr, .int 14, .int 19, .int 19, .int 29] s []) y fun _ s => MethK scr "refresh" [] [] w s y fun _ s => On (w.ask "Textbox" [q] s []) y fun t s => MethK t "edit" [] [] w s y fun r s => y = (.ok (r), s)
theorem txpTest_iff {scr w s y} : TxpTest scr w s y ↔ Gives (txpTest scr) w s y := by
  unfold TxpTest txpTest; exact step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio


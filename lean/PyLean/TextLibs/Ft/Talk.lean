import PyLean.TextLibs.Ft.Base

/-! Lib/ftplib.py: the talk with the server, the commands that are one or two lines of it, and the readers of the replies (:124-137, :165-286, :536-539, :593-668, :788-876), in the frame of Pdb/Out.lean -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Po

/-- `f + v`, for a text f of the source, as the one argument of a method -/
def plus (m f : String) (v : V) : M V := do call m [← addM (st f) v]
def Plus (m f : String) (v : V) (w : World) (s : S) (y : R V) : Prop := Got (AddAt (st f) v w s) y fun t s => y = w.ask m [t] s
theorem plus_iff {m f v w s y} : Plus m f v w s y ↔ y = plus m f v w s := by unfold plus; rw [bind_run]; exact got_iff (fun _ => add_iff) fun _ _ => Iff.rfl

/-! ### getwelcome, set_debuglevel, set_pasv, sanitize (:165-192) -/
/-- `self.debugging`, or whether it is greater than n -/
def level (n : Option Int) : M V := do let d ← fa "debugging"; onSome n (fun n => cmpM .gt d (.int n)) (return d)
def Level (n : Option Int) (w : World) (s : S) (y : R V) : Prop := Fa s "debugging" y fun d => OnSome n (fun n => CmpAt .gt d (.int n) w s y) (y = (.ok d, s))
theorem level_iff {n w s y} : Level n w s y ↔ y = level n w s := by unfold level; rw [bind_run]; exact fa_iff fun _ => onSome_iff (fun _ => cmp_iff) Iff.rfl
/-- `print(label, self.sanitize(v))` when that holds -/
def sayF (n : Option Int) (label : String) (v : V) : M V := do ifV (← level n) (do let t ← call "self.sanitize" [v]; call "print" [st label, t]) (return .none)
def SayF (n : Option Int) (label : String) (v : V) (w : World) (s : S) (y : R V) : Prop := Got (Level n w s) y fun d s => IfV d w s y (fun s => On (w.ask "self.sanitize" [v] s) y fun t s => y = w.ask "print" [st label, t] s) fun s => y = (.ok .none, s)
theorem sayF_iff {n l v w s y} : SayF n l v w s y ↔ y = sayF n l v w s := by unfold sayF; rw [bind_run]; exact got_iff (fun _ => level_iff) fun _ _ => ifV_iff (fun _ => by rw [bind_run]; exact on_iff fun _ _ => Iff.rfl) fun _ => Iff.rfl
def ftpWelcome : M V := do
  ifV (← fa "debugging") (do let v ← fa "welcome"; let t ← call "self.sanitize" [v]; let _ ← call "print" [st "*welcome*", t]; fa "welcome") (fa "welcome")
/-- The welcome is read again after it was printed. -/
def FtpWelcomeAt (w : World) (s : S) (y : R V) : Prop := Fa s "debugging" y fun d => IfV d w s y
  (fun s => Fa s "welcome" y fun v => On (w.ask "self.sanitize" [v] s) y fun t s => On (w.ask "print" [st "*welcome*", t] s) y fun _ s => Fa s "welcome" y fun v => y = (.ok v, s)) fun s => Fa s "welcome" y fun v => y = (.ok v, s)
theorem fa_self {n : String} {w : World} {s} {y : R V} : Fa s n y (fun v => y = (.ok v, s)) ↔ y = fa n w s := (fa_iff (w := w) (k := fun v s => (.ok v, s)) fun _ => Iff.rfl).trans (by rw [then_id])
theorem ftpWelcome_iff {w s y} : FtpWelcomeAt w s y ↔ y = ftpWelcome w s := by
  unfold ftpWelcome; rw [bind_run]; exact fa_iff fun _ => ifV_iff (fun _ => by simp only [bind_run]; exact fa_iff fun _ => on_iff fun _ _ => on_iff fun _ _ => fa_self) fun _ => fa_self
def setTo (n : String) (v : V) : M V := do set ("self." ++ n) v; return .none
def SetTo (n : String) (v : V) (_ : World) (s : S) (y : R V) : Prop := y = (.ok .none, s.put [(cs ("self." ++ n), v)])
def endless (t : T) : T := (t.reverse.dropWhile fun c => decide (c = 13 ∨ c = 10)).reverse
/-- u is t without the CR and LF at its end. -/
def Endless (t u : T) : Prop := ∃ e, t = u ++ e ∧ (∀ c ∈ e, c = 13 ∨ c = 10) ∧ ∀ c, u.getLast? = some c → ¬(c = 13 ∨ c = 10)
theorem endless_iff {t u} : Endless t u ↔ u = endless t := by
  constructor
  · rintro ⟨e, rfl, h1, h2⟩
    unfold endless; rw [List.reverse_append, (run_split (fun c => decide (c = 13 ∨ c = 10)) (a := e.reverse) (b := u.reverse) (fun c h => decide_eq_true (h1 c (List.mem_reverse.1 h))) (fun c h => decide_eq_false (h2 c (by rw [← List.head?_reverse]; exact h)))).2, List.reverse_reverse]
  · rintro rfl
    obtain ⟨a, b, e, ha, hb⟩ := run_has (fun c => decide (c = 13 ∨ c = 10)) t.reverse
    unfold endless; rw [e, (run_split _ ha hb).2]
    exact ⟨a.reverse, by rw [← List.reverse_append, ← e, List.reverse_reverse], fun c h => of_decide_eq_true (ha c (List.mem_reverse.1 h)), fun c h => of_decide_eq_false (hb c (by rw [← List.head?_reverse, List.reverse_reverse] at h; exact h))⟩
/-- `s.rstrip('\r\n')`, for a text or an object -/
def rstripE (s : V) : M V := onSome (textOf s) (fun t => return .str (endless t)) (method "rstrip" s [st "\r\n"])
def RstripE (v : V) (w : World) (s : S) (y : R V) : Prop := OnSome (textOf v) (fun t => ∀ u, Endless t u → y = (.ok (.str u), s)) (Method "rstrip" v [st "\r\n"] [] w s y)
theorem rstripE_iff {v w s y} : RstripE v w s y ↔ y = rstripE v w s := onSome_iff (fun _ => by simp only [endless_iff, forall_eq]; exact Iff.rfl) method_iff
/-- `s[:5] + '*'*(i-5) + s[i:]`, with i the length of s without its end -/
def hidden (s : V) : M V := do
  let i ← lenM (← rstripE s)
  let a ← sliceOf s "[:5]" (List.take 5)
  let j ← minus i 5
  let a ← onSome (numOf j) (fun j => addM a (.str (List.replicate j.toNat 42))) (raise badShape)
  addM a (← cutM false s i)
def Hidden (v : V) (w : World) (s : S) (y : R V) : Prop := Got (RstripE v w s) y fun r s => Got (LenAt r w s) y fun i s => Got (SliceOf v "[:5]" (List.take 5) w s) y fun a s => Got (Minus i 5 w s) y fun j s =>
  Got (fun x => OnSome (numOf j) (fun j => AddAt a (.str (List.replicate j.toNat 42)) w s x) (x = (.error badShape, s))) y fun a s => Got (CutM false v i w s) y fun z s => AddAt a z w s y
theorem hidden_iff {v w s y} : Hidden v w s y ↔ y = hidden v w s := by
  unfold hidden; simp only [bind_run]
  exact got_iff (fun _ => rstripE_iff) fun _ _ => got_iff (fun _ => len_iff) fun _ _ => got_iff (fun _ => sliceOf_iff) fun _ _ => got_iff (fun _ => minus_iff) fun _ _ => got_iff (fun _ => onSome_iff (fun _ => add_iff) Iff.rfl) fun _ _ => got_iff (fun _ => cutM_iff) fun _ _ => add_iff
def sanitize (s : V) : M V := do
  let v ← ifV (← inSet ["pass ", "PASS "] (← sliceOf s "[:5]" (List.take 5))) (hidden s) (return s)
  return .str (← reprN 9 v)
/-- repr() of the line; behind the five characters `pass ` or `PASS ` each character has become a star, but for the CR and LF at the end. -/
def SanitizeAt (v : V) (w : World) (s : S) (y : R V) : Prop := Got (SliceOf v "[:5]" (List.take 5) w s) y fun h s => Got (InSet ["pass ", "PASS "] h w s) y fun b s => Got (fun x => IfV b w s x (Hidden v w · x) fun s => x = (.ok v, s)) y fun v s =>
  ReprN w y 9 v s fun t s => y = (.ok (.str t), s)
theorem sanitize_iff {v w s y} : SanitizeAt v w s y ↔ y = sanitize v w s := by
  unfold sanitize; simp only [bind_run]
  exact got_iff (fun _ => sliceOf_iff) fun _ _ => got_iff (fun _ => inSet_iff) fun _ _ => got_iff (fun _ => ifV_iff (fun _ => hidden_iff) fun _ => Iff.rfl) fun _ _ => reprN_iff _ _ _ _ _ fun _ _ => Iff.rfl

/-! ### putline and putcmd (:195-207) -/
def noEncoding (e : V) : X := typeX (cs "encode() argument 'encoding' must be str, not " ++ (if e = .none then cs "None" else kindOf e))
/-- `t.encode(e)` for a text t. The codecs utf-8, latin-1 and ascii, in this spelling, are said. -/
def textAs (t : T) (e : V) : M V := if e = st "utf-8" then toUtf8 t else if e = st "ascii" then toAscii t else if e = st "latin-1" then codedBy "latin-1" "ordinal not in range(256)" (· < 256) id t else
  if (textOf e).isSome = false ∧ known e = true then raise (noEncoding e) else raise badShape
def TextAs (t : T) (e : V) (s : S) (y : R V) : Prop := (e = st "utf-8" → ToUtf8 t s y) ∧ (¬e = st "utf-8" → (e = st "ascii" → ToAscii t s y) ∧ (¬e = st "ascii" → (e = st "latin-1" → CodedBy "latin-1" "ordinal not in range(256)" (· < 256) id t s y) ∧ (¬e = st "latin-1" →
  ((textOf e).isSome = false ∧ known e = true → y = (.error (noEncoding e), s)) ∧ (¬((textOf e).isSome = false ∧ known e = true) → y = (.error badShape, s)))))
theorem textAs_iff {t e w s y} : TextAs t e s y ↔ y = textAs t e w s := by unfold textAs; simp only [ite_run]; exact if_iff codedBy_iff (if_iff codedBy_iff (if_iff codedBy_iff (if_iff Iff.rfl Iff.rfl)))
/-- `line.encode(self.encoding)`: encode is looked up before the encoding is read. -/
def encodeL (line : V) : M V := onSome (textOf line) (fun t => do textAs t (← fa "encoding")) (do let f ← method ".encode" line []; callK f [← fa "encoding"] [])
def EncodeL (line : V) (w : World) (s : S) (y : R V) : Prop := OnSome (textOf line) (fun t => Fa s "encoding" y fun e => TextAs t e s y) (Got (Method ".encode" line [] [] w s) y fun f s => Fa s "encoding" y fun e => CallK f [e] [] w s y)
theorem encodeL_iff {l w s y} : EncodeL l w s y ↔ y = encodeL l w s := onSome_iff (fun _ => by rw [bind_run]; exact fa_iff fun _ => textAs_iff) (by simp only [bind_run]; exact got_iff (fun _ => method_iff) fun _ _ => fa_iff fun _ => callK_iff)
def newline : X := valueT (cs "an illegal newline character should not be contained")
def sendLine (line : V) : M V := do
  let _ ← call "sys.audit" [st "ftplib.sendcmd", cls "self", line]
  let line ← addM line (st "\r\n")
  let _ ← sayF (some 1) "*put*" line
  let f ← method ".sendall" (← fa "sock") []
  let _ ← callK f [← encodeL line] []
  return .none
def SendLine (line : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "sys.audit" [st "ftplib.sendcmd", cls "self", line] s) y fun _ s => Got (AddAt line (st "\r\n") w s) y fun line s => Got (SayF (some 1) "*put*" line w s) y fun _ s =>
  Fa s "sock" y fun k => Got (Method ".sendall" k [] [] w s) y fun f s => Got (EncodeL line w s) y fun b s => Got (CallK f [b] [] w s) y fun _ s => y = (.ok .none, s)
theorem sendLine_iff {l w s y} : SendLine l w s y ↔ y = sendLine l w s := by
  unfold sendLine; simp only [bind_run]
  exact on_iff fun _ _ => got_iff (fun _ => add_iff) fun _ _ => got_iff (fun _ => sayF_iff) fun _ _ => fa_iff fun _ => got_iff (fun _ => method_iff) fun _ _ => got_iff (fun _ => encodeL_iff) fun _ _ => got_iff (fun _ => callK_iff) fun _ _ => Iff.rfl
def ftpPut (line : V) : M V := do ifV (← hasWord "\r" line) (raise newline) (do ifV (← hasWord "\n" line) (raise newline) (sendLine line))
/-- A line with a CR or an LF is refused before anything is sent. -/
def FtpPutAt (line : V) (w : World) (s : S) (y : R V) : Prop := Got (HasWord "\r" line w s) y fun b s => IfV b w s y (fun s => y = (.error newline, s)) fun s => Got (HasWord "\n" line w s) y fun b s => IfV b w s y (fun s => y = (.error newline, s)) (SendLine line w · y)
theorem ftpPut_iff {l w s y} : FtpPutAt l w s y ↔ y = ftpPut l w s := by
  unfold ftpPut; rw [bind_run]; exact got_iff (fun _ => hasWord_iff) fun _ _ => ifV_iff (fun _ => Iff.rfl) fun _ => by rw [bind_run]; exact got_iff (fun _ => hasWord_iff) fun _ _ => ifV_iff (fun _ => Iff.rfl) fun _ => sendLine_iff
def ftpCmd (line : V) : M V := do let _ ← sayF none "*cmd*" line; let _ ← call "self.putline" [line]; return .none
def FtpCmdAt (line : V) (w : World) (s : S) (y : R V) : Prop := Got (SayF none "*cmd*" line w s) y fun _ s => On (w.ask "self.putline" [line] s) y fun _ s => y = (.ok .none, s)
theorem ftpCmd_iff {l w s y} : FtpCmdAt l w s y ↔ y = ftpCmd l w s := by unfold ftpCmd; simp only [bind_run]; exact got_iff (fun _ => sayF_iff) fun _ _ => on_iff fun _ _ => Iff.rfl

/-! ### getline, getmultiline, getresp, voidresp (:211-262) -/
/-- `f.readline(self.maxline + 1)`: what has no such method is an error before the sum. -/
def readTo (f : V) : M V := if known f = true then raise (attrX f "readline") else do
  let g ← method ".readline" f []
  callK g [← addM (← fa "maxline") (.int 1)] []
def ReadTo (f : V) (w : World) (s : S) (y : R V) : Prop := (known f = true → y = (.error (attrX f "readline"), s)) ∧ (¬known f = true → Got (Method ".readline" f [] [] w s) y fun g s => Fa s "maxline" y fun m => Got (AddAt m (.int 1) w s) y fun m s => CallK g [m] [] w s y)
theorem readTo_iff {f w s y} : ReadTo f w s y ↔ y = readTo f w s := by unfold readTo; rw [ite_run]; exact if_iff Iff.rfl (by simp only [bind_run]; exact got_iff (fun _ => method_iff) fun _ _ => fa_iff fun _ => got_iff (fun _ => add_iff) fun _ _ => callK_iff)
def noReal (place : String) (c : T) : X := typeX (cs "format argument" ++ (cs place ++ (cs ": %d requires a real number, not " ++ c)))
/-- `%d` for v, and then the exception k with its digits -/
def digitsX {α : Type} (place : String) (v : V) (k : T → X) : M α := do
  let n ← onSome (numOf v) (fun i => return V.int i) (if known v = true then raise (noReal place (kindOf v)) else tryX (call "%d" [v]) ["TypeError"] fun _ w s => raise (noReal place (wholeName v s)) w s)
  onSome (numOf n) (fun i => do let t ← reprN 9 (.int i); raise (k t)) (raise badShape)
/-- A TypeError of the object itself becomes the one of the text. -/
def DigitsX {α : Type} (place : String) (v : V) (k : T → X) (w : World) (s : S) (y : R α) : Prop :=
  Got (fun x => OnSome (numOf v) (fun i => x = (.ok (.int i), s)) ((known v = true → x = (.error (noReal place (kindOf v)), s)) ∧ (¬known v = true → Tried (fun z => z = w.ask "%d" [v] s) ["TypeError"] x (fun _ s => x = (.error (noReal place (wholeName v s)), s)) fun n s => x = (.ok n, s)))) y fun n s =>
  OnSome (numOf n) (fun i => ReprN w y 9 (.int i) s fun t s => y = (.error (k t), s)) (y = (.error badShape, s))
theorem digitsX_iff {α : Type} {p v k w s} {y : R α} : DigitsX p v k w s y ↔ y = digitsX p v k w s := by
  unfold digitsX; simp only [bind_run]
  exact got_iff (fun _ => onSome_iff (fun _ => Iff.rfl) (by rw [ite_run, try_run]; exact if_iff Iff.rfl (tried_iff (fun _ => Iff.rfl) (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl))) fun _ _ => onSome_iff (fun _ => by rw [bind_run]; exact reprN_iff _ _ _ _ _ fun _ _ => Iff.rfl) Iff.rfl
def moreThan (t : T) : X := ftpX "Error" (cs "got more than " ++ (t ++ cs " bytes"))
def noArgs : X := typeX (cs "not enough arguments for format string (got 0)")
def notAll (n : Nat) : X := typeX (cs "not all arguments converted during string formatting (required 1, got " ++ (Bd.num n ++ cs ")"))
/-- `raise Error("got more than %d bytes" % self.maxline)` -/
def tooMuch {α : Type} : M α := do
  let m ← fa "maxline"
  onSome (tupleOf m) (fun l => onSome l.head? (fun v => if l.length = 1 then digitsX " 1" v moreThan else digitsX " 1" v fun _ => notAll l.length) (raise noArgs)) (digitsX "" m moreThan)
/-- maxline is read again. A tuple gives its members to the text: one is wanted, and a second one is an error after the first is written. -/
def TooMuch {α : Type} (w : World) (s : S) (y : R α) : Prop := Fa s "maxline" y fun m => OnSome (tupleOf m)
  (fun l => OnSome l.head? (fun v => (l.length = 1 → DigitsX " 1" v moreThan w s y) ∧ (¬l.length = 1 → DigitsX " 1" v (fun _ => notAll l.length) w s y)) (y = (.error noArgs, s))) (DigitsX "" m moreThan w s y)
theorem tooMuch_iff {α : Type} {w s} {y : R α} : TooMuch w s y ↔ y = tooMuch w s := by
  unfold tooMuch; rw [bind_run]; exact fa_iff fun _ => onSome_iff (fun _ => onSome_iff (fun _ => by rw [ite_run]; exact if_iff digitsX_iff digitsX_iff) Iff.rfl) digitsX_iff
def leftOf (c : T) : X := typeX (cs "'in <string>' requires string as left operand, not " ++ c)
/-- `v in '\r\n'` -/
def inEnd (v : V) : M V := onSome (textOf v) (fun t => return .bool (decide (t <:+: [13, 10]))) (if known v = true then raise (leftOf (kindOf v)) else fun w s => if subText v s = true then (.error badShape, s) else (.error (leftOf (Dt.cut100 (objClass v s))), s))
def InEnd (v : V) (_ : World) (s : S) (y : R V) : Prop := OnSome (textOf v) (fun t => ((∃ a b, [13, 10] = a ++ (t ++ b)) → y = (.ok (.bool true), s)) ∧ (¬(∃ a b, [13, 10] = a ++ (t ++ b)) → y = (.ok (.bool false), s)))
  ((known v = true → y = (.error (leftOf (kindOf v)), s)) ∧ (¬known v = true → (subText v s = true → y = (.error badShape, s)) ∧ (¬subText v s = true → y = (.error (leftOf (Dt.cut100 (objClass v s))), s))))
theorem inEnd_iff {v w s y} : InEnd v w s y ↔ y = inEnd v w s := by
  refine onSome_iff (fun t => ?_) (by rw [ite_run]; exact if_iff Iff.rfl (if_iff Iff.rfl Iff.rfl))
  have e : (∃ a b, [13, 10] = a ++ (t ++ b)) ↔ t <:+: [13, 10] := ⟨fun ⟨a, b, h⟩ => ⟨a, b, by rw [List.append_assoc]; exact h.symm⟩, fun ⟨a, b, h⟩ => ⟨a, b, by rw [← h, List.append_assoc]⟩⟩
  show _ ↔ y = (.ok (.bool (decide (t <:+: [13, 10]))), s)
  rw [e]; by_cases h : t <:+: [13, 10] <;> simp [h]
/-- The line without CR LF, CR or LF at its end -/
def cutEol (line : V) : M V := do ifV (← eqT (← sliceOf line "[-2:]" fun l => l.drop (l.length - 2)) "\r\n") (sliceOf line "[:-2]" fun l => l.take (l.length - 2)) (do
  ifV (← inEnd (← sliceOf line "[-1:]" fun l => l.drop (l.length - 1))) (sliceOf line "[:-1]" List.dropLast) (return line))
def CutEol (line : V) (w : World) (s : S) (y : R V) : Prop := Got (SliceOf line "[-2:]" (fun l => l.drop (l.length - 2)) w s) y fun e s => Got (EqT e "\r\n" w s) y fun b s => IfV b w s y (SliceOf line "[:-2]" (fun l => l.take (l.length - 2)) w · y) fun s =>
  Got (SliceOf line "[-1:]" (fun l => l.drop (l.length - 1)) w s) y fun e s => Got (InEnd e w s) y fun b s => IfV b w s y (SliceOf line "[:-1]" List.dropLast w · y) fun s => y = (.ok line, s)
theorem cutEol_iff {l w s y} : CutEol l w s y ↔ y = cutEol l w s := by
  unfold cutEol; simp only [bind_run]
  exact got_iff (fun _ => sliceOf_iff) fun _ _ => got_iff (fun _ => eqT_iff) fun _ _ => ifV_iff (fun _ => sliceOf_iff) fun _ => by
    simp only [bind_run]; exact got_iff (fun _ => sliceOf_iff) fun _ _ => got_iff (fun _ => inEnd_iff) fun _ _ => ifV_iff (fun _ => sliceOf_iff) fun _ => Iff.rfl
def eofX : X := builtinX "EOFError" []
def ftpLine : M V := do
  let line ← readTo (← fa "file")
  let n ← lenM line
  ifV (← cmpM .gt n (← fa "maxline")) tooMuch (do let _ ← sayF (some 1) "*get*" line; ifV line (cutEol line) (raise eofX))
def FtpLineAt (w : World) (s : S) (y : R V) : Prop := Fa s "file" y fun f => Got (ReadTo f w s) y fun line s => Got (LenAt line w s) y fun n s => Fa s "maxline" y fun m => Got (CmpAt .gt n m w s) y fun b s => IfV b w s y (TooMuch w · y)
  fun s => Got (SayF (some 1) "*get*" line w s) y fun _ s => IfV line w s y (CutEol line w · y) fun s => y = (.error eofX, s)
theorem ftpLine_iff {w s y} : FtpLineAt w s y ↔ y = ftpLine w s := by
  unfold ftpLine; simp only [bind_run]
  exact fa_iff fun _ => got_iff (fun _ => readTo_iff) fun _ _ => got_iff (fun _ => len_iff) fun _ _ => fa_iff fun _ => got_iff (fun _ => cmp_iff) fun _ _ => ifV_iff (fun _ => tooMuch_iff) fun _ => by
    rw [bind_run]; exact got_iff (fun _ => sayF_iff) fun _ _ => ifV_iff (fun _ => cutEol_iff) fun _ => Iff.rfl
/-- `v[3:4]` and `v[:3]` -/
def fourth (v : V) : M V := sliceOf v "[3:4]" fun l => (l.take 4).drop 3
def Fourth (v : V) (w : World) (s : S) (y : R V) : Prop := SliceOf v "[3:4]" (fun l => (l.take 4).drop 3) w s y
def three (v : V) : M V := sliceOf v "[:3]" (List.take 3)
def Three (v : V) (w : World) (s : S) (y : R V) : Prop := SliceOf v "[:3]" (List.take 3) w s y
def moreLines (code : V) : Nat → V → M V
  | 0, _ => raise fuelX
  | n + 1, line => do
    let next ← call "self.getline"
    let line ← addM line (← addM (st "\n") next)
    ifV (← eqRaw (← three next) code) (do ifV (← neT (← fourth next) "-") (return line) (moreLines code n line)) (moreLines code n line)
/-- Each line goes behind an LF to the others; a line with the code at its front and no '-' behind it is the last. -/
def MoreLines (code : V) (w : World) (y : R V) : Nat → V → S → Prop
  | 0, _, s => y = (.error fuelX, s)
  | n + 1, line, s => On (w.ask "self.getline" [] s) y fun next s => Got (AddAt (st "\n") next w s) y fun t s => Got (AddAt line t w s) y fun line s => Got (Three next w s) y fun c s => Got (EqRaw c code w s) y fun b s => IfV b w s y
    (fun s => Got (Fourth next w s) y fun c s => Got (NeT c "-" w s) y fun b s => IfV b w s y (fun s => y = (.ok line, s)) (MoreLines code w y n line)) (MoreLines code w y n line)
theorem moreLines_iff {c w y} : ∀ n l s, MoreLines c w y n l s ↔ y = moreLines c n l w s
  | 0, _, _ => Iff.rfl
  | n + 1, l, s => by
    unfold MoreLines moreLines; simp only [bind_run]
    exact on_iff fun _ _ => got_iff (fun _ => add_iff) fun _ _ => got_iff (fun _ => add_iff) fun _ _ => got_iff (fun _ => sliceOf_iff) fun _ _ => got_iff (fun _ => eqRaw_iff) fun _ _ => ifV_iff
      (fun _ => by simp only [bind_run]; exact got_iff (fun _ => sliceOf_iff) fun _ _ => got_iff (fun _ => neT_iff) fun _ _ => ifV_iff (fun _ => Iff.rfl) fun _ => moreLines_iff n _ _) fun _ => moreLines_iff n _ _
theorem moreLines_le (c : V) : ∀ n l, Le (moreLines c n l) (moreLines c (n + 1) l)
  | 0, _ => le_none _
  | n + 1, _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_ifV (le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_ifV (le_refl _) (moreLines_le c n _)) (moreLines_le c n _)
def getMulti (n : Nat) : M V := do
  let line ← call "self.getline"
  ifV (← eqT (← fourth line) "-") (do let code ← three line; moreLines code n line) (return line)
def GetMultiAt (n : Nat) (w : World) (s : S) (y : R V) : Prop := On (w.ask "self.getline" [] s) y fun line s => Got (Fourth line w s) y fun c s => Got (EqT c "-" w s) y fun b s => IfV b w s y (fun s => Got (Three line w s) y fun code s => MoreLines code w y n line s) fun s => y = (.ok line, s)
theorem getMulti_iff {n w s y} : GetMultiAt n w s y ↔ y = getMulti n w s := by
  unfold getMulti; simp only [bind_run]; exact on_iff fun _ _ => got_iff (fun _ => sliceOf_iff) fun _ _ => got_iff (fun _ => eqT_iff) fun _ _ => ifV_iff (fun _ => by rw [bind_run]; exact got_iff (fun _ => sliceOf_iff) fun _ _ => moreLines_iff _ _ _) fun _ => Iff.rfl
theorem getMulti_settled : Settled getMulti := settled fun n => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_ifV (le_bind (le_refl _) fun _ => moreLines_le _ n _) (le_refl _)
def ftpResp : M V := do
  let resp ← call "self.getmultiline"
  let _ ← sayF none "*resp*" resp
  set "self.lastresp" (← three resp)
  let c ← sliceOf resp "[:1]" (List.take 1)
  ifV (← inSet ["1", "2", "3"] c) (return resp) (do ifV (← eqT c "4") (refuse "error_temp" resp) (do ifV (← eqT c "5") (refuse "error_perm" resp) (refuse "error_proto" resp)))
/-- The class of the error follows the first character of the answer. -/
def FtpRespAt (w : World) (s : S) (y : R V) : Prop := On (w.ask "self.getmultiline" [] s) y fun resp s => Got (SayF none "*resp*" resp w s) y fun _ s => Got (Three resp w s) y fun l s => Got (SliceOf resp "[:1]" (List.take 1) w (s.put [(cs "self.lastresp", l)])) y fun c s =>
  Got (InSet ["1", "2", "3"] c w s) y fun b s => IfV b w s y (fun s => y = (.ok resp, s)) fun s => Got (EqT c "4" w s) y fun b s => IfV b w s y (Refuse "error_temp" resp · y) fun s => Got (EqT c "5" w s) y fun b s => IfV b w s y (Refuse "error_perm" resp · y) (Refuse "error_proto" resp · y)
theorem ftpResp_iff {w s y} : FtpRespAt w s y ↔ y = ftpResp w s := by
  unfold ftpResp; simp only [bind_run, set_run, then_ok]
  exact on_iff fun _ _ => got_iff (fun _ => sayF_iff) fun _ _ => got_iff (fun _ => sliceOf_iff) fun _ _ => got_iff (fun _ => sliceOf_iff) fun _ _ => got_iff (fun _ => inSet_iff) fun _ _ => ifV_iff (fun _ => Iff.rfl) fun _ => by
    rw [bind_run]; exact got_iff (fun _ => eqT_iff) fun _ _ => ifV_iff (fun _ => refuse_iff) fun _ => by rw [bind_run]; exact got_iff (fun _ => eqT_iff) fun _ _ => ifV_iff (fun _ => refuse_iff) fun _ => refuse_iff
def voidResp : M V := do
  let resp ← call "self.getresp"
  ifV (← neT (← sliceOf resp "[:1]" (List.take 1)) "2") (refuse "error_reply" resp) (return resp)
def VoidRespAt (w : World) (s : S) (y : R V) : Prop := On (w.ask "self.getresp" [] s) y fun resp s => Got (SliceOf resp "[:1]" (List.take 1) w s) y fun c s => Got (NeT c "2" w s) y fun b s => IfV b w s y (Refuse "error_reply" resp · y) fun s => y = (.ok resp, s)
theorem voidResp_iff {w s y} : VoidRespAt w s y ↔ y = voidResp w s := by unfold voidResp; simp only [bind_run]; exact on_iff fun _ _ => got_iff (fun _ => sliceOf_iff) fun _ _ => got_iff (fun _ => neT_iff) fun _ _ => ifV_iff (fun _ => refuse_iff) fun _ => Iff.rfl

/-! ### abort, sendcmd, voidcmd (:264-286) -/
def abor : V := bytesV (cs "ABOR\r\n")
/-- `resp = self.getmultiline()`, which is an error when it does not begin with one of three codes -/
def aborted : M V := do
  let resp ← call "self.getmultiline"
  ifV (← inSet ["426", "225", "226"] (← three resp)) (return resp) (refuse "error_proto" resp)
def Aborted (w : World) (s : S) (y : R V) : Prop := On (w.ask "self.getmultiline" [] s) y fun resp s => Got (Three resp w s) y fun c s => Got (InSet ["426", "225", "226"] c w s) y fun b s => IfV b w s y (fun s => y = (.ok resp, s)) (Refuse "error_proto" resp · y)
theorem aborted_iff {w s y} : Aborted w s y ↔ y = aborted w s := by unfold aborted; simp only [bind_run]; exact on_iff fun _ _ => got_iff (fun _ => sliceOf_iff) fun _ _ => got_iff (fun _ => inSet_iff) fun _ _ => ifV_iff (fun _ => Iff.rfl) fun _ => refuse_iff
def ftpAbort : M V := do
  let _ ← sayF (some 1) "*put urgent*" abor
  let _ ← callK (← method ".sendall" (← fa "sock") []) [abor, .int 1] []
  aborted
/-- 1 is MSG_OOB: the line goes out of band. -/
def FtpAbortAt (w : World) (s : S) (y : R V) : Prop := Got (SayF (some 1) "*put urgent*" abor w s) y fun _ s => Fa s "sock" y fun k => Got (Method ".sendall" k [] [] w s) y fun f s => Got (CallK f [abor, .int 1] [] w s) y fun _ s => Aborted w s y
theorem ftpAbort_iff {w s y} : FtpAbortAt w s y ↔ y = ftpAbort w s := by unfold ftpAbort; simp only [bind_run]; exact got_iff (fun _ => sayF_iff) fun _ _ => fa_iff fun _ => got_iff (fun _ => method_iff) fun _ _ => got_iff (fun _ => callK_iff) fun _ _ => aborted_iff
def putThen (f : String) (cmd : V) : M V := do let _ ← call "self.putcmd" [cmd]; call f
def PutThen (f : String) (cmd : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "self.putcmd" [cmd] s) y fun _ s => y = w.ask f [] s
theorem putThen_iff {f l w s y} : PutThen f l w s y ↔ y = putThen f l w s := by unfold putThen; rw [bind_run]; exact on_iff fun _ _ => Iff.rfl

/-! ### The commands of one or two lines (:536-539, :593-655) -/
def rename (a b : V) : M V := do
  let resp ← plus "self.sendcmd" "RNFR " a
  ifV (← neT (← Po.nth 0 resp) "3") (refuse "error_reply" resp) (plus "self.voidcmd" "RNTO " b)
def RenameAt (a b : V) (w : World) (s : S) (y : R V) : Prop := Got (Plus "self.sendcmd" "RNFR " a w s) y fun resp s => Got (Po.Nth 0 resp w s) y fun c s => Got (NeT c "3" w s) y fun r s => IfV r w s y (Refuse "error_reply" resp · y) (Plus "self.voidcmd" "RNTO " b w · y)
theorem rename_iff {a b w s y} : RenameAt a b w s y ↔ y = rename a b w s := by unfold rename; simp only [bind_run]; exact got_iff (fun _ => plus_iff) fun _ _ => got_iff (fun _ => Po.nth_iff) fun _ _ => got_iff (fun _ => neT_iff) fun _ _ => ifV_iff (fun _ => refuse_iff) fun _ => plus_iff
def delete (a : V) : M V := do
  let resp ← plus "self.sendcmd" "DELE " a
  ifV (← inSet ["250", "200"] (← three resp)) (return resp) (refuse "error_reply" resp)
def DeleteAt (a : V) (w : World) (s : S) (y : R V) : Prop := Got (Plus "self.sendcmd" "DELE " a w s) y fun resp s => Got (Three resp w s) y fun c s => Got (InSet ["250", "200"] c w s) y fun r s => IfV r w s y (fun s => y = (.ok resp, s)) (Refuse "error_reply" resp · y)
theorem delete_iff {a w s y} : DeleteAt a w s y ↔ y = delete a w s := by unfold delete; simp only [bind_run]; exact got_iff (fun _ => plus_iff) fun _ _ => got_iff (fun _ => sliceOf_iff) fun _ _ => got_iff (fun _ => inSet_iff) fun _ _ => ifV_iff (fun _ => Iff.rfl) fun _ => refuse_iff
/-- `msg.args`: the state has it under "error.args"; else it is the text of the exception alone. -/
def argsNow (e : X) (s : S) : V := (s.attrs (cs "error.args")).getD (Dt.tupleV [.str e.text])
def cdup (d : V) : M V := tryX (call "self.voidcmd" [st "CDUP"]) ["error_perm"] fun e => do
  let a ← fun _ s => (.ok (argsNow e s), s)
  ifV (← neT (← three (← Po.nth 0 a)) "500") (raise e) (plus "self.voidcmd" "CWD " d)
def Cdup (d : V) (w : World) (s : S) (y : R V) : Prop := Tried (fun x => x = w.ask "self.voidcmd" [st "CDUP"] s) ["error_perm"] y (fun e s => Got (Po.Nth 0 (argsNow e s) w s) y fun a s => Got (Three a w s) y fun c s => Got (NeT c "500" w s) y fun r s =>
  IfV r w s y (fun s => y = (.error e, s)) (Plus "self.voidcmd" "CWD " d w · y)) fun v s => y = (.ok v, s)
theorem cdup_iff {d w s y} : Cdup d w s y ↔ y = cdup d w s := by
  unfold cdup; rw [try_run]; refine tried_iff (fun _ => Iff.rfl) (fun _ _ => ?_) fun _ _ => Iff.rfl
  simp only [bind_run, then_ok]; exact got_iff (fun _ => Po.nth_iff) fun _ _ => got_iff (fun _ => sliceOf_iff) fun _ _ => got_iff (fun _ => neT_iff) fun _ _ => ifV_iff (fun _ => Iff.rfl) fun _ => plus_iff
def cwd (d : V) : M V := do ifV (← eqT d "..") (cdup d) (do ifV (← eqT d "") (plus "self.voidcmd" "CWD " (st ".")) (plus "self.voidcmd" "CWD " d))
/-- '..' is CDUP, and CWD .. when the server does not know this (500); '' is '.'. -/
def CwdAt (d : V) (w : World) (s : S) (y : R V) : Prop := Got (EqT d ".." w s) y fun r s => IfV r w s y (Cdup d w · y) fun s => Got (EqT d "" w s) y fun r s => IfV r w s y (Plus "self.voidcmd" "CWD " (st ".") w · y) (Plus "self.voidcmd" "CWD " d w · y)
theorem cwd_iff {d w s y} : CwdAt d w s y ↔ y = cwd d w s := by unfold cwd; rw [bind_run]; exact got_iff (fun _ => eqT_iff) fun _ _ => ifV_iff (fun _ => cdup_iff) fun _ => by rw [bind_run]; exact got_iff (fun _ => eqT_iff) fun _ _ => ifV_iff (fun _ => plus_iff) fun _ => plus_iff
/-- u is t without the blanks at both ends. -/
def Trimmed (sp : Nat → Bool) (t u : T) : Prop := ∃ a b, t = a ++ (u ++ b) ∧ (∀ c ∈ a, sp c = true) ∧ (∀ c ∈ b, sp c = true) ∧ (∀ c, u.head? = some c → sp c = false) ∧ ∀ c, u.getLast? = some c → sp c = false
theorem trimmed_iff {sp t u} : Trimmed sp t u ↔ u = Po.trimmed sp t := by
  constructor
  · rintro ⟨a, b, rfl, ha, hb, h1, h2⟩
    by_cases h0 : u = []
    · subst h0; unfold Po.trimmed
      have e := (run_split sp (a := a ++ ([] ++ b)) (b := []) (fun c h => (List.mem_append.1 h).elim (ha c) (hb c)) (by simp)).2
      rw [List.append_nil] at e; rw [e]; rfl
    · exact (trim_eq ha hb h1 h2 h0).symm
  · rintro rfl
    obtain ⟨a, u, rfl, ha, hu⟩ := run_has sp t
    obtain ⟨b, v, e, hb, hv⟩ := run_has sp u.reverse
    have k : Po.trimmed sp (a ++ u) = v.reverse := by unfold Po.trimmed; rw [(run_split sp ha hu).2, e, (run_split sp hb hv).2]
    have ue : u = v.reverse ++ b.reverse := by rw [← List.reverse_append, ← e, List.reverse_reverse]
    refine ⟨a, b.reverse, by rw [k, ← ue], ha, fun c h => hb c (List.mem_reverse.1 h), fun c h => ?_, fun c h => ?_⟩
    · rw [k] at h; exact hu c (by rw [ue, List.head?_append, h]; rfl)
    · rw [k, ← List.head?_reverse, List.reverse_reverse] at h; exact hv c h
/-- `v.strip()` -/
def stripE (v : V) : M V := onSome (textOf v) (fun t => return .str (Po.trimmed blankT t)) (onSome (rawOf v) (fun t => return (if v = bytesV t then bytesV else arrayV) (Po.trimmed blankB t)) (method "strip" v []))
def StripE (v : V) (w : World) (s : S) (y : R V) : Prop := OnSome (textOf v) (fun t => ∀ u, Trimmed blankT t u → y = (.ok (.str u), s)) (OnSome (rawOf v) (fun t => ∀ u, Trimmed blankB t u → y = (.ok ((if v = bytesV t then bytesV else arrayV) u), s)) (Method "strip" v [] [] w s y))
theorem stripE_iff {v w s y} : StripE v w s y ↔ y = stripE v w s := onSome_iff (fun _ => by simp only [trimmed_iff, forall_eq]; exact Iff.rfl) (onSome_iff (fun _ => by simp only [trimmed_iff, forall_eq]; exact Iff.rfl) method_iff)
def sizeC (a : V) : M V := do
  let resp ← plus "self.sendcmd" "SIZE " a
  ifV (← eqT (← three resp) "213") (do intE (← stripE (← sliceOf resp "[3:]" (List.drop 3)))) (return .none)
def SizeAt (a : V) (w : World) (s : S) (y : R V) : Prop := Got (Plus "self.sendcmd" "SIZE " a w s) y fun resp s => Got (Three resp w s) y fun c s => Got (EqT c "213" w s) y fun r s => IfV r w s y
  (fun s => Got (SliceOf resp "[3:]" (List.drop 3) w s) y fun t s => Got (StripE t w s) y fun t s => IntE t w s y) fun s => y = (.ok .none, s)
theorem sizeC_iff {a w s y} : SizeAt a w s y ↔ y = sizeC a w s := by
  unfold sizeC; simp only [bind_run]; exact got_iff (fun _ => plus_iff) fun _ _ => got_iff (fun _ => sliceOf_iff) fun _ _ => got_iff (fun _ => eqT_iff) fun _ _ => ifV_iff (fun _ => by simp only [bind_run]; exact got_iff (fun _ => sliceOf_iff) fun _ _ => got_iff (fun _ => stripE_iff) fun _ _ => intE_iff) fun _ => Iff.rfl
def nameOf (resp : V) : M V := do ifV (← startsT "257" resp) (call "parse257" [resp]) (return st "")
def NameOf (resp : V) (w : World) (s : S) (y : R V) : Prop := Got (StartsT "257" resp w s) y fun r s => IfV r w s y (fun s => y = w.ask "parse257" [resp] s) fun s => y = (.ok (st ""), s)
theorem nameOf_iff {r w s y} : NameOf r w s y ↔ y = nameOf r w s := by unfold nameOf; rw [bind_run]; exact got_iff (fun _ => startsT_iff) fun _ _ => ifV_iff (fun _ => Iff.rfl) fun _ => Iff.rfl
def mkd (a : V) : M V := do nameOf (← plus "self.voidcmd" "MKD " a)
def MkdAt (a : V) (w : World) (s : S) (y : R V) : Prop := Got (Plus "self.voidcmd" "MKD " a w s) y fun r s => NameOf r w s y
theorem mkd_iff {a w s y} : MkdAt a w s y ↔ y = mkd a w s := by unfold mkd; rw [bind_run]; exact got_iff (fun _ => plus_iff) fun _ _ => nameOf_iff
def pwd : M V := do nameOf (← call "self.voidcmd" [st "PWD"])
def PwdAt (w : World) (s : S) (y : R V) : Prop := On (w.ask "self.voidcmd" [st "PWD"] s) y fun r s => NameOf r w s y
theorem pwd_iff {w s y} : PwdAt w s y ↔ y = pwd w s := by unfold pwd; rw [bind_run]; exact on_iff fun _ _ => nameOf_iff
def ftpQuit : M V := do let r ← call "self.voidcmd" [st "QUIT"]; let _ ← call "self.close"; return r
def FtpQuitAt (w : World) (s : S) (y : R V) : Prop := On (w.ask "self.voidcmd" [st "QUIT"] s) y fun r s => On (w.ask "self.close" [] s) y fun _ s => y = (.ok r, s)
theorem ftpQuit_iff {w s y} : FtpQuitAt w s y ↔ y = ftpQuit w s := by unfold ftpQuit; simp only [bind_run]; exact on_iff fun _ _ => on_iff fun _ _ => Iff.rfl

/-! ### close, __enter__, __exit__ (:124-137, :657-668) -/
def closeOne (n : String) : M V := do let f ← fa n; set ("self." ++ n) .none; if f = .none then return .none else method "close" f []
def CloseOne (n : String) (w : World) (s : S) (y : R V) : Prop := Fa s n y fun f => ∀ s1, s1 = s.put [(cs ("self." ++ n), .none)] → (f = .none → y = (.ok .none, s1)) ∧ (¬f = .none → Method "close" f [] [] w s1 y)
theorem closeOne_iff {n w s y} : CloseOne n w s y ↔ y = closeOne n w s := by unfold closeOne CloseOne; simp only [bind_run, set_run, then_ok, forall_eq, ite_run]; exact fa_iff fun _ => if_iff Iff.rfl method_iff
def ftpClose : M V := do let _ ← endsM (closeOne "file") (closeOne "sock"); return .none
/-- Each becomes None before it is closed; the socket is closed after an error of the file too. -/
def FtpCloseAt (w : World) (s : S) (y : R V) : Prop := Got (Ends (CloseOne "file" w s) (CloseOne "sock" w)) y fun _ s => y = (.ok .none, s)
theorem ftpClose_iff {w s y} : FtpCloseAt w s y ↔ y = ftpClose w s := by unfold ftpClose; rw [bind_run]; exact got_iff (fun _ => ends_iff (fun _ => closeOne_iff) fun _ _ => closeOne_iff) fun _ _ => Iff.rfl
def ifOpen (m : M V) : M V := do if (← fa "sock") = .none then return .none else m
def IfOpen (s : S) (y : R V) (K : S → Prop) : Prop := Fa s "sock" y fun k => (k = .none → y = (.ok .none, s)) ∧ (¬k = .none → K s)
theorem ifOpen_iff {m w s y} {K : S → Prop} (h : ∀ s, K s ↔ y = m w s) : IfOpen s y K ↔ y = ifOpen m w s := by unfold ifOpen; rw [bind_run]; exact fa_iff fun _ => by rw [ite_run]; exact if_iff Iff.rfl (h s)
def ftpExit (_args : List V) : M V := do let _ ← ifOpen (endsM (tryX (call "self.quit") ["OSError", "EOFError"] fun _ => return .none) (ifOpen (call "self.close"))); return .none
/-- An OSError or EOFError of quit is passed over; when the socket is there still, it is closed, after every exception. The arguments are not looked at. -/
def FtpExitAt (w : World) (s : S) (y : R V) : Prop := Got (fun x => IfOpen s x fun s => Ends (fun z => Tried (fun x => x = w.ask "self.quit" [] s) ["OSError", "EOFError"] z (fun _ s => z = (.ok .none, s)) fun v s => z = (.ok v, s)) (fun s z => IfOpen s z fun s => z = w.ask "self.close" [] s) x) y
  fun _ s => y = (.ok .none, s)
theorem ftpExit_iff {a w s y} : FtpExitAt w s y ↔ y = ftpExit a w s := by
  unfold ftpExit; rw [bind_run]; exact got_iff (fun _ => ifOpen_iff fun _ => ends_iff (fun _ => by rw [try_run]; exact tried_iff (fun _ => Iff.rfl) (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl) fun _ _ => ifOpen_iff fun _ => Iff.rfl) fun _ _ => Iff.rfl

/-! ### parse150, parse227, parse229, parse257, print_line (:788-876) -/
/-- An answer with another code is the argument of error_reply. -/
def withCode (code : String) (resp : V) (m : M V) : M V := do ifV (← neT (← three resp) code) (refuse "error_reply" resp) m
def WithCode (code : String) (resp : V) (w : World) (s : S) (y : R V) (K : S → Prop) : Prop := Got (Three resp w s) y fun c s => Got (NeT c code w s) y fun r s => IfV r w s y (Refuse "error_reply" resp · y) K
theorem withCode_iff {c r m w s y} {K : S → Prop} (h : ∀ s, K s ↔ y = m w s) : WithCode c r w s y K ↔ y = withCode c r m w s := by unfold withCode; simp only [bind_run]; exact got_iff (fun _ => sliceOf_iff) fun _ _ => got_iff (fun _ => neT_iff) fun _ _ => ifV_iff (fun _ => refuse_iff) h
def parse150 (resp : V) : M V := withCode "150" resp (do let t ← searched resp; onSome (sizeIn t) (fun d => intE (.str d)) (return .none))
/-- The size in the brackets, or None when there is none -/
def Parse150At (resp : V) (w : World) (s : S) (y : R V) : Prop := WithCode "150" resp w s y fun s => Searched resp w s y fun t => (∀ d, SizeIn t d → IntE (.str d) w s y) ∧ ((∀ d, ¬SizeIn t d) → y = (.ok .none, s))
theorem parse150_iff {r w s y} : Parse150At r w s y ↔ y = parse150 r w s := withCode_iff fun _ => by rw [bind_run]; exact searched_iff fun _ => found_iff (fun _ => sizeIn_iff) (fun _ => intE_iff) Iff.rfl
/-- `(host, (int(p) << 8) + int(q))` -/
def hostPort (l : List T) : M V := match l with
  | [a, b, c, d, p, q] => do
    let p ← intE (.str p)
    let q ← intE (.str q)
    both (numOf p) (numOf q) (fun p q => return Dt.tupleV [.str (a ++ 46 :: (b ++ 46 :: (c ++ 46 :: d))), .int (256 * p + q)]) (raise badShape)
  | _ => raise badShape
def HostPort (l : List T) (w : World) (s : S) (y : R V) : Prop := match l with
  | [a, b, c, d, p, q] => Got (IntE (.str p) w s) y fun p s => Got (IntE (.str q) w s) y fun q s => Both (numOf p) (numOf q) (fun p q => y = (.ok (Dt.tupleV [.str (a ++ (cs "." ++ (b ++ (cs "." ++ (c ++ (cs "." ++ d)))))), .int (256 * p + q)]), s)) (y = (.error badShape, s))
  | _ => y = (.error badShape, s)
theorem hostPort_iff {l w s y} : HostPort l w s y ↔ y = hostPort l w s := by
  unfold HostPort hostPort; split
  · simp only [bind_run]; refine got_iff (fun _ => intE_iff) fun p _ => got_iff (fun _ => intE_iff) fun q s => ?_
    refine (both_iff (fun _ _ => Iff.rfl) Iff.rfl).trans (iff_of_eq (congrArg (y = ·) ?_))
    cases numOf p <;> cases numOf q <;> rfl
  · exact Iff.rfl
def parse227 (resp : V) : M V := withCode "227" resp (do let t ← searched resp; onSome (firstAt (commas 6) t) hostPort (refuse "error_proto" resp))
/-- The first place with six numbers: four are the host, with dots, and the others the two bytes of the port, of any size. -/
def Parse227At (resp : V) (w : World) (s : S) (y : R V) : Prop := WithCode "227" resp w s y fun s => Searched resp w s y fun t => (∀ l, SixIn t l → HostPort l w s y) ∧ ((∀ l, ¬SixIn t l) → Refuse "error_proto" resp s y)
theorem parse227_iff {r w s y} : Parse227At r w s y ↔ y = parse227 r w s := withCode_iff fun _ => by rw [bind_run]; exact searched_iff fun _ => found_iff (fun _ => sixIn_iff) (fun _ => hostPort_iff) refuse_iff
def parse229 (resp peer : V) : M V := withCode "229" resp (onSome (textOf resp) (fun t => onSome (portIn t) (fun p => do let h ← Po.nth 0 peer; let p ← intE (.str p); return Dt.tupleV [h, p]) (refuse "error_proto" resp)) (raise badShape))
/-- The host is that of the peer. An object as the answer that has the code 229 is not said. -/
def Parse229At (resp peer : V) (w : World) (s : S) (y : R V) : Prop := WithCode "229" resp w s y fun s => OnSome (textOf resp) (fun t => (∀ p, PortIn t p → Got (Po.Nth 0 peer w s) y fun h s => Got (IntE (.str p) w s) y fun p s => y = (.ok (Dt.tupleV [h, p]), s)) ∧
  ((∀ p, ¬PortIn t p) → Refuse "error_proto" resp s y)) (y = (.error badShape, s))
theorem parse229_iff {r p w s y} : Parse229At r p w s y ↔ y = parse229 r p w s := withCode_iff fun _ => onSome_iff (fun _ => found_iff (fun _ => portIn_iff) (fun _ => by simp only [bind_run]; exact got_iff (fun _ => Po.nth_iff) fun _ _ => got_iff (fun _ => intE_iff) fun _ _ => Iff.rfl) refuse_iff) Iff.rfl
def parse257 (resp : V) : M V := withCode "257" resp (onSome (textOf resp) (fun t => if (t.drop 3).take 2 = cs " \"" then return .str (nameIn (t.drop 5)) else return st "") (raise badShape))
/-- The name behind `257 "`, where two quotation marks are one; '' when there is no such name. An object as the answer that has the code 257 is not said. -/
def Parse257At (resp : V) (w : World) (s : S) (y : R V) : Prop := WithCode "257" resp w s y fun s => OnSome (textOf resp) (fun t => ((t.drop 3).take 2 = cs " \"" → ∀ d, NameIn (t.drop 5) d → y = (.ok (.str d), s)) ∧ (¬(t.drop 3).take 2 = cs " \"" → y = (.ok (st ""), s))) (y = (.error badShape, s))
theorem parse257_iff {r w s y} : Parse257At r w s y ↔ y = parse257 r w s := withCode_iff fun _ => onSome_iff (fun _ => by rw [ite_run]; exact if_iff (by simp only [nameIn_iff, forall_eq]; exact Iff.rfl) Iff.rfl) Iff.rfl
def printLine (line : V) : M V := do let _ ← call "print" [line]; return .none
def PrintLineAt (line : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "print" [line] s) y fun _ s => y = (.ok .none, s)
theorem printLine_iff {l w s y} : PrintLineAt l w s y ↔ y = printLine l w s := by unfold printLine; rw [bind_run]; exact on_iff fun _ _ => Iff.rfl
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft

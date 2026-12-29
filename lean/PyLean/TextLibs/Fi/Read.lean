import PyLean.TextLibs.Fi.Init

/-! Lib/fileinput.py:300-372: FileInput._readline, with its law -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Fi

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open Tm (sliceW atM AtM at_iff isKey IsKey isKey_iff)

/-! ### Values -/
/-- `v or d` -/
def orM (v d : V) : M V := do if (← truthM v) = true then return v else return d
def OrAt {β : Type} (v d : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := Truth v w s y fun b s => (b = true → K v s) ∧ (¬b = true → K d s)
theorem orAt_iff {β : Type} {v d w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : OrAt v d w s y K ↔ y = Then (orM v d w s) k := by unfold OrAt orM; simp only [bind_run, then_then, ite_run, then_ite]; exact truth_iff fun _ _ => if_iff (h _ _) (h _ _)
/-- The bytes t in an object of the type of a, bytes or bytearray -/
def likeRaw (a : V) (t : T) : V := .dict (.cons (.meth (kindName a)) (.cons (.str t) .nil))
/-- `a + b` for a text or bytes a, or an object -/
def joinM (a b : V) : M V := textOr a
  (fun t => textOr b (fun u => return .str (t ++ u)) (if isObj b = true then call "+" [a, b] else raise (typeX (cs "can only concatenate str (not \"" ++ (kindName b ++ cs "\") to str")))))
  (match rawIn a with
    | some t => (match rawIn b with | some u => return likeRaw a (t ++ u) | none => if isObj b = true then call "+" [a, b] else raise (typeX (cs "can't concat " ++ (kindName b ++ (cs " to " ++ kindName a)))))
    | none => if isObj a = true then call "+" [a, b] else raise badShape)
def JoinAt {β : Type} (a b : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := TextOr a
  (fun t => TextOr b (fun u => K (.str (t ++ u)) s) ((isObj b = true → On (w.ask "+" [a, b] s) y K) ∧ (¬isObj b = true → y = (.error (typeX (cs "can only concatenate str (not \"" ++ (kindName b ++ cs "\") to str"))), s))))
  ((∀ t, rawIn a = some t → (∀ u, rawIn b = some u → K (likeRaw a (t ++ u)) s) ∧ (rawIn b = none → (isObj b = true → On (w.ask "+" [a, b] s) y K) ∧ (¬isObj b = true → y = (.error (typeX (cs "can't concat " ++ (kindName b ++ (cs " to " ++ kindName a)))), s)))) ∧
    (rawIn a = none → (isObj a = true → On (w.ask "+" [a, b] s) y K) ∧ (¬isObj a = true → y = (.error badShape, s))))
theorem some_cases {α : Type} {o : Option α} {A : α → Prop} {B : Prop} : ((∀ t, o = some t → A t) ∧ (o = none → B)) ↔ (match o with | some t => A t | none => B) := by
  cases o with
  | some t => exact ⟨fun l => l.1 t rfl, fun l => ⟨fun _ q => (by cases q; exact l), fun q => by cases q⟩⟩
  | none => exact ⟨fun l => l.2 rfl, fun l => ⟨fun _ q => (by cases q), fun _ => l⟩⟩
theorem join_iff {β : Type} {a b w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : JoinAt a b w s y K ↔ y = Then (joinM a b w s) k := by
  refine textOr_then (fun t => textOr_then (fun u => h _ _) (by rw [ite_run, then_ite]; exact if_iff (on_iff h) Iff.rfl)) ?_
  rw [some_cases]; cases rawIn a with
  | none => dsimp only; rw [ite_run, then_ite]; exact if_iff (on_iff h) Iff.rfl
  | some t => dsimp only; rw [some_cases]; cases rawIn b with
    | none => dsimp only; rw [ite_run, then_ite]; exact if_iff (on_iff h) Iff.rfl
    | some u => exact h _ _

/-! ### The flags for os.open (:344-346) -/
/-- m has the bits that one of the numbers l has. -/
def BitsOf (l : List Nat) (m : Nat) : Prop := ∀ b, m.testBit b = l.any fun n => n.testBit b
def bitsOf : List Nat → Nat | [] => 0 | n :: l => n ||| bitsOf l
theorem bitsOf_test {b} : ∀ {l}, (bitsOf l).testBit b = l.any fun n => n.testBit b | [] => by simp [bitsOf] | n :: l => by rw [bitsOf, Nat.testBit_or, bitsOf_test, List.any_cons]
theorem bitsOf_iff {l m} : BitsOf l m ↔ m = bitsOf l := ⟨fun h => Nat.eq_of_testBit_eq fun b => (h b).trans bitsOf_test.symm, fun h _ => h ▸ bitsOf_test⟩
def flagOf : V → Option Nat | .int i => if 0 ≤ i then some i.toNat else none | _ => none
/-- `os.O_CREAT | os.O_WRONLY | os.O_TRUNC`, and `| os.O_BINARY` where os has it; the constants of os are ints that are not negative. -/
def flagsM : M V := do
  let a ← readP (cls "os") "O_CREAT"; let b ← readP (cls "os") "O_WRONLY"; let c ← readP (cls "os") "O_TRUNC"
  let l ← (do if (← hasM (cls "os") "O_BINARY") = true then return [a, b, c, ← readP (cls "os") "O_BINARY"] else return [a, b, c] : M (List V))
  match l.mapM flagOf with | some l => return .int (bitsOf l) | none => raise badShape
def FlagsAt {β : Type} (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop :=
  let Go : List V → S → Prop := fun l s => (∀ ns, l.mapM flagOf = some ns → ∀ m : Nat, BitsOf ns m → K (.int m) s) ∧ (l.mapM flagOf = none → y = (.error badShape, s))
  ReadP (.meth (cs "os")) "O_CREAT" w s y fun a s => ReadP (.meth (cs "os")) "O_WRONLY" w s y fun b s => ReadP (.meth (cs "os")) "O_TRUNC" w s y fun c s => Has (.meth (cs "os")) "O_BINARY" w s y fun h s =>
    (h = true → ReadP (.meth (cs "os")) "O_BINARY" w s y fun d s => Go [a, b, c, d] s) ∧ (¬h = true → Go [a, b, c] s)
theorem flags_iff {β : Type} {w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : FlagsAt w s y K ↔ y = Then (flagsM w s) k := by
  have go : ∀ (l : List V) (s : S), ((∀ ns, l.mapM flagOf = some ns → ∀ m : Nat, BitsOf ns m → K (.int m) s) ∧ (l.mapM flagOf = none → y = (.error badShape, s))) ↔
      y = Then ((match l.mapM flagOf with | some l => return .int (bitsOf l) | none => raise badShape : M V) w s) k := fun l s => by
    rw [some_cases]; cases l.mapM flagOf with
    | some ns => dsimp only; rw [one_iff fun _ => bitsOf_iff]; exact h _ _
    | none => exact Iff.rfl
  unfold FlagsAt flagsM; simp only [bind_run, then_then, ite_run, then_ite, pure_run, then_ok]
  exact readP_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => has_iff fun _ _ => if_iff (readP_iff fun _ _ => go _ _) (go _ _)

/-! ### inplace (:328-356) -/
/-- `open(self.n, self.m, encoding=encoding, errors=self._errors)` -/
def openM (o : V) (n m : String) (e : V) : M V := do
  let f ← readP o n; let m ← readP o m; let r ← readP o "_errors"
  call "open" [f, m] (kws [("encoding", e), ("errors", r)])
def OpenAt {β : Type} (o : V) (n m : String) (e : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := ReadP o n w s y fun f s => ReadP o m w s y fun m s => ReadP o "_errors" w s y fun r s =>
  On (w.ask "open" [f, m] s [(cs "encoding", e), (cs "errors", r)]) y K
theorem open_iff {β : Type} {o n m e w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : OpenAt o n m e w s y K ↔ y = Then (openM o n m e w s) k := by
  unfold OpenAt openM; simp only [bind_run, then_then]; exact readP_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => on_iff h
/-- The output that has the mode of the file: os.open, os.fdopen and os.chmod, whose OSError is nothing -/
def withPerm (o e p : V) : M V := do
  let m ← flagsM; let f ← readP o "_filename"
  let d ← call "os.open" [f, m, p]
  let wm ← readP o "_write_mode"; let r ← readP o "_errors"
  let _ ← setV o "_output" (← call "os.fdopen" [d, wm] (kws [("encoding", e), ("errors", r)]))
  tryX (do let f ← readP o "_filename"; let _ ← call "os.chmod" [f, p]; return .none) ["OSError"] fun _ => return .none
def WithPerm {β : Type} (o e p : V) (w : World) (s : S) (y : R β) (K : S → Prop) : Prop := FlagsAt w s y fun m s => ReadP o "_filename" w s y fun f s => On (w.ask "os.open" [f, m, p] s) y fun d s =>
  ReadP o "_write_mode" w s y fun wm s => ReadP o "_errors" w s y fun r s => On (w.ask "os.fdopen" [d, wm] s [(cs "encoding", e), (cs "errors", r)]) y fun v s => Put o "_output" v w s y fun s =>
  Attempt (fun r : R V => ReadP o "_filename" w s r fun f s => On (w.ask "os.chmod" [f, p] s) r fun _ s => r = (.ok .none, s)) ["OSError"] y (fun _ s => K s) fun _ s => K s
theorem withPerm_iff {β : Type} {o e p w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K s ↔ y = k v s) : WithPerm o e p w s y K ↔ y = Then (withPerm o e p w s) k := by
  unfold WithPerm withPerm; simp only [bind_run, then_then, try_run, then_else]
  exact flags_iff fun _ _ => readP_iff fun _ _ => on_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => on_iff fun _ _ => put_iff fun _ _ =>
    attempt_iff (fun _ => readP_iff fun _ _ => on_iff fun _ _ => Iff.rfl) (fun _ _ => h _ _) fun _ _ => h _ _
/-- The backup, the file, the output and sys.stdout -/
def inplaceM (o e : V) : M V := do
  let f ← call "os.fspath" [← readP o "_filename"]; let b ← orM (← readP o "_backup") (st ".bak")
  let _ ← setV o "_backupfilename" (← joinM f b)
  let _ ← (tryX (do let b ← readP o "_backupfilename"; let _ ← call "os.unlink" [b]; return .none) ["OSError"] fun _ => return .none : M V)
  let f ← readP o "_filename"; let b ← readP o "_backupfilename"; let _ ← call "os.rename" [f, b]
  let _ ← setV o "_file" (← openM o "_backupfilename" "_mode" e)
  let _ ← (do match ← tryE (do let n ← meth (← readP o "_file") "fileno"; readP (← call "os.fstat" [n]) "st_mode") ["OSError"] with
    | .inl _ => setV o "_output" (← openM o "_filename" "_write_mode" e)
    | .inr p => withPerm o e p : M V)
  let _ ← setV o "_savestdout" (← readP (cls "sys") "stdout")
  setV (cls "sys") "stdout" (← readP o "_output")
def InplaceAt {β : Type} (o e : V) (w : World) (s : S) (y : R β) (K : S → Prop) : Prop :=
  let Out : S → Prop := fun s => ReadP (.meth (cs "sys")) "stdout" w s y fun v s => Put o "_savestdout" v w s y fun s => ReadP o "_output" w s y fun v s => Put (.meth (cs "sys")) "stdout" v w s y K
  let Go : S → Prop := fun s => ReadP o "_filename" w s y fun f s => ReadP o "_backupfilename" w s y fun b s => On (w.ask "os.rename" [f, b] s) y fun _ s => OpenAt o "_backupfilename" "_mode" e w s y fun v s => Put o "_file" v w s y fun s =>
    Attempt (fun r : R V => ReadP o "_file" w s r fun f s => Meth f "fileno" [] w s r fun n s => On (w.ask "os.fstat" [n] s) r fun t s => ReadP t "st_mode" w s r fun p s => r = (.ok p, s)) ["OSError"] y
      (fun _ s => OpenAt o "_filename" "_write_mode" e w s y fun v s => Put o "_output" v w s y Out) fun p s => WithPerm o e p w s y Out
  ReadP o "_filename" w s y fun f s => On (w.ask "os.fspath" [f] s) y fun f s => ReadP o "_backup" w s y fun b s => OrAt b (.str (cs ".bak")) w s y fun b s => JoinAt f b w s y fun v s => Put o "_backupfilename" v w s y fun s =>
    Attempt (fun r : R V => ReadP o "_backupfilename" w s r fun b s => On (w.ask "os.unlink" [b] s) r fun _ s => r = (.ok .none, s)) ["OSError"] y (fun _ s => Go s) fun _ s => Go s
theorem readP_last {o n w s} {y : R V} : (ReadP o n w s y fun v s => y = (.ok v, s)) ↔ y = readP o n w s := (readP_iff (k := fun v s => (.ok v, s)) fun _ _ => Iff.rfl).trans (by rw [then_pure])
theorem inplace_iff {β : Type} {o e w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K s ↔ y = k v s) : InplaceAt o e w s y K ↔ y = Then (inplaceM o e w s) k := by
  unfold InplaceAt inplaceM; simp only [bind_run, then_then, try_run, then_else, tryE_run, pure_run, then_ok]
  have out : ∀ s, (ReadP (.meth (cs "sys")) "stdout" w s y fun v s => Put o "_savestdout" v w s y fun s => ReadP o "_output" w s y fun v s => Put (.meth (cs "sys")) "stdout" v w s y K) ↔ _ :=
    fun s => readP_iff fun _ _ => put_iff fun _ _ => readP_iff fun _ _ => put_iff h
  have go : ∀ s, (ReadP o "_filename" w s y fun f s => ReadP o "_backupfilename" w s y fun b s => On (w.ask "os.rename" [f, b] s) y fun _ s => OpenAt o "_backupfilename" "_mode" e w s y fun v s => Put o "_file" v w s y fun s =>
    Attempt (fun r : R V => ReadP o "_file" w s r fun f s => Meth f "fileno" [] w s r fun n s => On (w.ask "os.fstat" [n] s) r fun t s => ReadP t "st_mode" w s r fun p s => r = (.ok p, s)) ["OSError"] y
      (fun _ s => OpenAt o "_filename" "_write_mode" e w s y fun v s => Put o "_output" v w s y fun s => ReadP (.meth (cs "sys")) "stdout" w s y fun v s => Put o "_savestdout" v w s y fun s => ReadP o "_output" w s y fun v s => Put (.meth (cs "sys")) "stdout" v w s y K)
      fun p s => WithPerm o e p w s y fun s => ReadP (.meth (cs "sys")) "stdout" w s y fun v s => Put o "_savestdout" v w s y fun s => ReadP o "_output" w s y fun v s => Put (.meth (cs "sys")) "stdout" v w s y K) ↔ _ := fun s =>
    readP_iff fun _ _ => readP_iff fun _ _ => on_iff fun _ _ => open_iff fun _ _ => put_iff fun _ _ =>
      attempt_iff (fun _ => readP_iff fun _ _ => meth_iff fun _ _ => on_iff fun _ _ => readP_last) (fun _ _ => open_iff fun _ _ => put_iff fun _ _ => out _) fun _ _ => withPerm_iff fun _ _ => out _
  exact readP_iff fun _ _ => on_iff fun _ _ => readP_iff fun _ _ => orAt_iff fun _ _ => join_iff fun _ _ => put_iff fun _ _ =>
    attempt_iff (fun _ => readP_iff fun _ _ => on_iff fun _ _ => Iff.rfl) (fun _ _ => go _) fun _ _ => go _

/-! ### The other two ways to a file (:320-326, 357-368) -/
/-- `'<stdin>'`: `getattr(sys.stdin, 'buffer', sys.stdin)` for the mode 'rb' -/
def stdinFile (o : V) : M V := do
  let _ ← setV o "_filename" (st "<stdin>")
  if (← bIn (← readP o "_mode")) = true then do
    let a ← readP (cls "sys") "stdin"; let d ← readP (cls "sys") "stdin"
    let _ ← setV o "_file" (← getOr a "buffer" d); setV o "_isstdin" (.bool true)
  else do let _ ← setV o "_file" (← readP (cls "sys") "stdin"); setV o "_isstdin" (.bool true)
def StdinFile {β : Type} (o : V) (w : World) (s : S) (y : R β) (K : S → Prop) : Prop := Put o "_filename" (.str (cs "<stdin>")) w s y fun s => ReadP o "_mode" w s y fun m s => BIn m w s y fun b s =>
  (b = true → ReadP (.meth (cs "sys")) "stdin" w s y fun a s => ReadP (.meth (cs "sys")) "stdin" w s y fun d s => GetOr a "buffer" d w s y fun f s => Put o "_file" f w s y fun s => Put o "_isstdin" (.bool true) w s y K) ∧
  (¬b = true → ReadP (.meth (cs "sys")) "stdin" w s y fun f s => Put o "_file" f w s y fun s => Put o "_isstdin" (.bool true) w s y K)
theorem stdinFile_iff {β : Type} {o w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K s ↔ y = k v s) : StdinFile o w s y K ↔ y = Then (stdinFile o w s) k := by
  unfold StdinFile stdinFile; simp only [bind_run, then_then, ite_run, then_ite]
  exact put_iff fun _ _ => readP_iff fun _ _ => bIn_iff fun _ _ => if_iff (readP_iff fun _ _ => readP_iff fun _ _ => getOr_iff fun _ _ => put_iff fun _ _ => put_iff h) (readP_iff fun _ _ => put_iff fun _ _ => put_iff h)
/-- A hook gets encoding and errors only when an encoding was given. -/
def hookFile (o e : V) : M V := do
  if (← truthM (← readP o "_openhook")) = true then do
    if (← readP o "_encoding") = .none then do
      let h ← readP o "_openhook"; let f ← readP o "_filename"; let m ← readP o "_mode"
      setV o "_file" (← callV h [f, m])
    else do
      let h ← readP o "_openhook"; let f ← readP o "_filename"; let m ← readP o "_mode"; let c ← readP o "_encoding"; let r ← readP o "_errors"
      setV o "_file" (← callV h [f, m] (kws [("encoding", c), ("errors", r)]))
  else do setV o "_file" (← openM o "_filename" "_mode" e)
def HookFile {β : Type} (o e : V) (w : World) (s : S) (y : R β) (K : S → Prop) : Prop := ReadP o "_openhook" w s y fun h s => Truth h w s y fun b s =>
  (b = true → ReadP o "_encoding" w s y fun c s =>
    (c = .none → ReadP o "_openhook" w s y fun h s => ReadP o "_filename" w s y fun f s => ReadP o "_mode" w s y fun m s => Called h [f, m] [] w s y fun v s => Put o "_file" v w s y K) ∧
    (¬c = .none → ReadP o "_openhook" w s y fun h s => ReadP o "_filename" w s y fun f s => ReadP o "_mode" w s y fun m s => ReadP o "_encoding" w s y fun c s => ReadP o "_errors" w s y fun r s =>
      Called h [f, m] [(cs "encoding", c), (cs "errors", r)] w s y fun v s => Put o "_file" v w s y K)) ∧
  (¬b = true → OpenAt o "_filename" "_mode" e w s y fun v s => Put o "_file" v w s y K)
theorem hookFile_iff {β : Type} {o e w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K s ↔ y = k v s) : HookFile o e w s y K ↔ y = Then (hookFile o e w s) k := by
  unfold HookFile hookFile; simp only [bind_run, then_then, ite_run, then_ite]
  exact readP_iff fun _ _ => truth_iff fun _ _ => if_iff (readP_iff fun _ _ => if_iff (readP_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => called_iff fun _ _ => put_iff h)
    (readP_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => called_iff fun _ _ => put_iff h)) (open_iff fun _ _ => put_iff h)

/-! ### _readline (:300-372) -/
/-- The file that is open now is read, and self._readline is its readline from here on, until nextfile() deletes that. -/
def bindLine (o : V) : M V := do let _ ← setV o "_readline" (← readP (← readP o "_file") "readline"); meth o "_readline"
def BindLine (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_file" w s y fun f s => ReadP f "readline" w s y fun r s => Put o "_readline" r w s y fun s => Meth o "_readline" [] w s y fun v s => y = (.ok v, s)
theorem bindLine_iff {o w s y} : BindLine o w s y ↔ y = bindLine o w s := by unfold BindLine bindLine; simp only [bind_run]; exact readP_iff fun _ _ => readP_iff fun _ _ => put_iff fun _ _ => meth_last
def openHow (o e : V) : M V := do
  if (← isKey (← readP o "_filename") "-") = true then stdinFile o
  else do if (← truthM (← readP o "_inplace")) = true then inplaceM o e else hookFile o e
def openNext (o e : V) : M V := do
  let _ ← openHow o e
  bindLine o
def OpenNext (o e : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_filename" w s y fun f s => IsKey f "-" w s y fun b s =>
  (b = true → StdinFile o w s y fun s => BindLine o w s y) ∧ (¬b = true → ReadP o "_inplace" w s y fun i s => Truth i w s y fun i s =>
    (i = true → InplaceAt o e w s y fun s => BindLine o w s y) ∧ (¬i = true → HookFile o e w s y fun s => BindLine o w s y))
theorem openNext_iff {o e w s y} : OpenNext o e w s y ↔ y = openNext o e w s := by
  unfold OpenNext openNext openHow; simp only [bind_run, then_then, ite_run, then_ite]
  exact readP_iff fun _ _ => isKey_iff fun _ _ => if_iff (stdinFile_iff fun _ _ => bindLine_iff) (readP_iff fun _ _ => truth_iff fun _ _ => if_iff (inplace_iff fun _ _ => bindLine_iff) (hookFile_iff fun _ _ => bindLine_iff))
def readlineM (o : V) : M V := do
  if (← truthM (← readP o "_files")) = true then do
    let _ ← setV o "_filename" (← atM (← readP o "_files") 0)
    let _ ← setV o "_files" (← Tm.getM (← readP o "_files") (sliceW (.int 1) .none .none))
    let _ ← setV o "_startlineno" (← meth o "lineno")
    let _ ← putAll o [("_filelineno", .int 0), ("_file", .none), ("_isstdin", .bool false), ("_backupfilename", .int 0)]
    if (← bIn (← readP o "_mode")) = true then openNext o .none
    else do let e ← orM (← readP o "_encoding") (st "locale"); openNext o e
  else do if (← bIn (← readP o "_mode")) = true then return bytesV [] else return st ""
def ReadlineAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_files" w s y fun l s => Truth l w s y fun b s =>
  (b = true → ReadP o "_files" w s y fun l s => AtM l 0 w s y fun f s => Put o "_filename" f w s y fun s =>
    ReadP o "_files" w s y fun l s => Tm.GetM l (V.list [.meth (cs "slice"), .int 1, .none, .none]) w s y fun l s => Put o "_files" l w s y fun s =>
    Meth o "lineno" [] w s y fun n s => Put o "_startlineno" n w s y fun s => Puts o w y (fun s =>
      ReadP o "_mode" w s y fun m s => BIn m w s y fun b s => (b = true → OpenNext o .none w s y) ∧ (¬b = true → ReadP o "_encoding" w s y fun e s => OrAt e (.str (cs "locale")) w s y fun e s => OpenNext o e w s y))
      [("_filelineno", .int 0), ("_file", .none), ("_isstdin", .bool false), ("_backupfilename", .int 0)] s) ∧
  (¬b = true → ReadP o "_mode" w s y fun m s => BIn m w s y fun b s => (b = true → y = (.ok (bytesV []), s)) ∧ (¬b = true → y = (.ok (.str []), s)))
theorem readline_iff {o w s y} : ReadlineAt o w s y ↔ y = readlineM o w s := by
  unfold ReadlineAt readlineM; simp only [bind_run, ite_run]
  exact readP_iff fun _ _ => truth_iff fun _ _ => if_iff (readP_iff fun _ _ => at_iff fun _ _ => put_iff fun _ _ => readP_iff fun _ _ => Tm.get_iff fun _ _ => put_iff fun _ _ => meth_iff fun _ _ => put_iff fun _ _ => puts_iff fun _ =>
      readP_iff fun _ _ => bIn_iff fun _ _ => if_iff openNext_iff (readP_iff fun _ _ => orAt_iff fun _ _ => openNext_iff)) (readP_iff fun _ _ => bIn_iff fun _ _ => if_iff Iff.rfl Iff.rfl)
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Fi

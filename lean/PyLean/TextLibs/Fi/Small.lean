import PyLean.TextLibs.Tm.Snap

/-! Lib/fileinput.py:78-169, 231-298, 374-396: the functions of the module and the methods of FileInput but __init__ and _readline, with their laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Fi

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open Tm (Add addM add_iff addX binM Bin bin_iff compared_last GiveAt give_iff)

/-! ### The functions of the module (:78-169); the global _state is in the state. -/
def noStateX : X := builtinX "NameError" [] (cs "name '_state' is not defined")
def stateM : M V := heldM "fileinput._state" noStateX
def StateAt {β : Type} (s : S) (y : R β) (K : V → Prop) : Prop := Held s "fileinput._state" noStateX y K
theorem state_iff {β : Type} {w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v, K v ↔ y = k v s) : StateAt s y K ↔ y = Then (stateM w s) k := held_iff h
def keepState (v : V) (s : S) : S := s.put [(cs "fileinput._state", v)]
structure InArgs where
  files : Option V := none
  inplace : Option V := none
  backup : Option V := none
  mode : Option V := none
  hook : Option V := none
  encoding : Option V := none
  errors : Option V := none
def activeX : X := builtinX "RuntimeError" [] (cs "input() already active")
def startM (a : InArgs) : M V := do
  let v ← call "FileInput" [dflt a.files .none, dflt a.inplace (.bool false), dflt a.backup (st "")] (kws [("mode", dflt a.mode (st "r")), ("openhook", dflt a.hook .none), ("encoding", dflt a.encoding .none), ("errors", dflt a.errors .none)])
  set "fileinput._state" v; return v
def inputM (a : InArgs) : M V := do
  if (← truthM (← stateM)) = true then do if (← truthM (← readP (← stateM) "_file")) = true then raise activeX else startM a
  else startM a
def InputAt (a : InArgs) (w : World) (s : S) (y : R V) : Prop := ∀ files, Arg a.files .none files → ∀ inplace, Arg a.inplace (.bool false) inplace → ∀ backup, Arg a.backup (.str []) backup → ∀ mode, Arg a.mode (.str (cs "r")) mode →
  ∀ hook, Arg a.hook .none hook → ∀ encoding, Arg a.encoding .none encoding → ∀ errors, Arg a.errors .none errors →
  let Start : S → Prop := fun s => On (w.ask "FileInput" [files, inplace, backup] s [(cs "mode", mode), (cs "openhook", hook), (cs "encoding", encoding), (cs "errors", errors)]) y fun v s => y = (.ok v, keepState v s)
  StateAt s y fun v => Truth v w s y fun b s => (b = true → StateAt s y fun v => ReadP v "_file" w s y fun f s => Truth f w s y fun b s => (b = true → y = (.error activeX, s)) ∧ (¬b = true → Start s)) ∧ (¬b = true → Start s)
theorem input_iff {a w s y} : InputAt a w s y ↔ y = inputM a w s := by
  unfold InputAt inputM
  rw [one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff, one_iff fun _ => arg_iff]
  simp only [bind_run, ite_run]
  have go : ∀ s, On (w.ask "FileInput" [dflt a.files .none, dflt a.inplace (.bool false), dflt a.backup (st "")] s (kws [("mode", dflt a.mode (st "r")), ("openhook", dflt a.hook .none), ("encoding", dflt a.encoding .none), ("errors", dflt a.errors .none)])) y (fun v s => y = (.ok v, keepState v s)) ↔ y = startM a w s := fun s => by
    unfold startM; rw [bind_run]; exact on_iff fun _ _ => Iff.rfl
  exact state_iff fun _ => truth_iff fun _ _ => if_iff (state_iff fun _ => readP_iff fun _ _ => truth_iff fun _ _ => if_iff Iff.rfl (go _)) (go _)
/-- `close()`: _state is None before the method runs. -/
def closeAll (_ : Unit) : M V := do
  let v ← stateM; set "fileinput._state" .none
  if (← truthM v) = true then do let _ ← meth v "close"; return .none else return .none
def CloseAllAt (_ : Unit) (w : World) (s : S) (y : R V) : Prop := StateAt s y fun v => Truth v w (keepState .none s) y fun b s => (b = true → Meth v "close" [] w s y fun _ s => y = (.ok .none, s)) ∧ (¬b = true → y = (.ok .none, s))
theorem closeAll_iff {a w s y} : CloseAllAt a w s y ↔ y = closeAll a w s := by
  unfold CloseAllAt closeAll; simp only [bind_run, ite_run, set_run, then_ok]; exact state_iff fun _ => truth_iff fun _ _ => if_iff (meth_iff fun _ _ => Iff.rfl) Iff.rfl
def noInputX : X := builtinX "RuntimeError" [] (cs "no active input()")
/-- The seven functions that give what the method n of _state gives -/
def via (n : String) : M V := do if (← truthM (← stateM)) = true then do meth (← stateM) n else raise noInputX
def ViaAt (n : String) (w : World) (s : S) (y : R V) : Prop := StateAt s y fun v => Truth v w s y fun b s => (b = true → StateAt s y fun v => Meth v n [] w s y fun r s => y = (.ok r, s)) ∧ (¬b = true → y = (.error noInputX, s))
theorem via_iff {n w s y} : ViaAt n w s y ↔ y = via n w s := by unfold ViaAt via; simp only [bind_run, ite_run]; exact state_iff fun _ => truth_iff fun _ _ => if_iff (state_iff fun _ => meth_last) Iff.rfl

/-! ### Small methods (:231-247, 374-396) -/
/-- `__del__` and `__exit__`, whose three arguments are not looked at -/
def viaClose (o : V) : M V := do let _ ← meth o "close"; return .none
def ViaCloseAt (o : V) (w : World) (s : S) (y : R V) : Prop := Meth o "close" [] w s y fun _ s => y = (.ok .none, s)
theorem viaClose_iff {o w s y} : ViaCloseAt o w s y ↔ y = viaClose o w s := by unfold ViaCloseAt viaClose; rw [bind_run]; exact meth_iff fun _ _ => Iff.rfl
def exitM (a : V × V × V × V) : M V := viaClose a.1
def ExitMAt (a : V × V × V × V) := ViaCloseAt a.1
/-- `__enter__` and `__iter__`: the body is constant, the object itself. -/
def itself (o : V) : M V := return o
def ItselfAt (o : V) (_ : World) (s : S) (y : R V) : Prop := y = (.ok o, s)
theorem itself_iff {o w s y} : ItselfAt o w s y ↔ y = itself o w s := Iff.rfl
def closeM (o : V) : M V := finalM (do let _ ← meth o "nextfile"; return .none) (setV o "_files" .nil)
def CloseMAt (o : V) (w : World) (s : S) (y : R V) : Prop := Final (fun r => Meth o "nextfile" [] w s r fun _ s => r = (.ok .none, s)) y fun s K => Put o "_files" .nil w s y K
theorem close_iff {o w s y} : CloseMAt o w s y ↔ y = closeM o w s :=
  final_iff (fun _ => by rw [bind_run]; exact meth_iff fun _ _ => Iff.rfl) fun _ _ => put_iff fun _ _ => Iff.rfl
def nameM (o : V) : M V := readP o "_filename"
def NameMAt (o : V) := GiveAt "_filename" o
def fileLine (o : V) : M V := readP o "_filelineno"
def FileLineAt (o : V) := GiveAt "_filelineno" o
def stdinM (o : V) : M V := readP o "_isstdin"
def StdinMAt (o : V) := GiveAt "_isstdin" o
/-- `a + b` -/
def sumM (a b : V) : M V := textOr a (fun t => textOr b (fun u => return .str (t ++ u)) (if plain b = true then raise (addX a b) else call "+" [a, b])) (binM "+" (fun i j => return .int (i + j)) a b)
def lineM (o : V) : M V := do sumM (← readP o "_startlineno") (← readP o "_filelineno")
def LineMAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_startlineno" w s y fun a s => ReadP o "_filelineno" w s y fun b s =>
  TextOr a (fun t => TextOr b (fun u => y = (.ok (.str (t ++ u)), s)) ((plain b = true → y = (.error (addX a b), s)) ∧ (¬plain b = true → On (w.ask "+" [a, b] s) y fun v s => y = (.ok v, s)))) (Bin "+" (fun i j => y = (.ok (.int (i + j)), s)) a b w s y fun v s => y = (.ok v, s))
theorem line_iff {o w s y} : LineMAt o w s y ↔ y = lineM o w s := by
  unfold LineMAt lineM; simp only [bind_run]; refine readP_iff fun a _ => readP_iff fun b s => ?_
  have h : ∀ (v : V) (s : S), y = (.ok v, s) ↔ y = (fun v s => (.ok v, s) : V → S → R V) v s := fun _ _ => Iff.rfl
  rw [← then_pure (sumM a b w s)]
  exact textOr_then (fun _ => textOr_then (fun _ => Iff.rfl) (by rw [ite_run, then_ite]; exact if_iff Iff.rfl (on_iff h))) (bin_iff h fun _ _ => Iff.rfl)
def noMinus (o : V) : M V := do
  if (← truthM (← readP o "_file")) = true then tryX (do meth (← readP o "_file") "fileno") ["ValueError"] fun _ => return .int (-1) else return .int (-1)
def NoMinusAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_file" w s y fun f s => Truth f w s y fun b s =>
  (b = true → Attempt (fun r : R V => ReadP o "_file" w s r fun f s => Meth f "fileno" [] w s r fun v s => r = (.ok v, s)) ["ValueError"] y (fun _ s => y = (.ok (.int (-1)), s)) fun v s => y = (.ok v, s)) ∧ (¬b = true → y = (.ok (.int (-1)), s))
theorem noMinus_iff {o w s y} : NoMinusAt o w s y ↔ y = noMinus o w s := by
  unfold NoMinusAt noMinus; simp only [bind_run, ite_run, try_run]
  exact readP_iff fun _ _ => truth_iff fun _ _ => if_iff (attempt_iff (fun _ => readP_iff fun _ _ => meth_last) (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl) Iff.rfl
def firstLine (o : V) : M V := do eqM (← readP o "_filelineno") (.int 1)
def FirstLineAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_filelineno" w s y fun n s => Compared n (.int 1) w s y fun v s => y = (.ok v, s)
theorem firstLine_iff {o w s y} : FirstLineAt o w s y ↔ y = firstLine o w s := by unfold FirstLineAt firstLine; rw [bind_run]; exact readP_iff fun _ _ => compared_last

/-! ### __next__ and readline (:249-257, 290-298) -/
/-- One turn of `while True`; at the end stop raises StopIteration, and else the line is given. -/
def turn (stop : Bool) (o : V) (_ : Unit) : M (Unit ⊕ V) := do
  let l ← meth o "_readline"
  if (← truthM l) = true then do let _ ← setV o "_filelineno" (← addM (← readP o "_filelineno") (.int 1)); return .inr l
  else if (← truthM (← readP o "_file")) = true then do let _ ← meth o "nextfile"; return .inl ()
  else if stop = true then raise (builtinX "StopIteration" []) else return .inr l
def TurnAt (stop : Bool) (o : V) (w : World) (_ : Unit) (s : S) (r : R (Unit ⊕ V)) : Prop := Meth o "_readline" [] w s r fun l s => Truth l w s r fun b s =>
  (b = true → ReadP o "_filelineno" w s r fun n s => Add n (.int 1) w s r fun n s => Put o "_filelineno" n w s r fun s => r = (.ok (.inr l), s)) ∧
  (¬b = true → ReadP o "_file" w s r fun f s => Truth f w s r fun b s => (b = true → Meth o "nextfile" [] w s r fun _ s => r = (.ok (.inl ()), s)) ∧
    (¬b = true → (stop = true → r = (.error (builtinX "StopIteration" []), s)) ∧ (¬stop = true → r = (.ok (.inr l), s))))
theorem turn_iff {stop o} : ∀ w a s r, TurnAt stop o w a s r ↔ r = turn stop o a w s := fun w a s r => by
  unfold TurnAt turn; simp only [bind_run, ite_run]
  exact meth_iff fun _ _ => truth_iff fun _ _ => if_iff (readP_iff fun _ _ => Tm.add_iff fun _ _ => put_iff fun _ _ => Iff.rfl) (readP_iff fun _ _ => truth_iff fun _ _ => if_iff (meth_iff fun _ _ => Iff.rfl) (if_iff Iff.rfl Iff.rfl))

/-! ### nextfile (:259-288) -/
/-- The last part (:278-288), which runs behind each exception too -/
def lastly (o : V) : M V := do
  let b ← readP o "_backupfilename"; let _ ← setV o "_backupfilename" .none
  if (← truthM b) = true then do
    if (← truthM (← readP o "_backup")) = true then do let _ ← setV o "_isstdin" (.bool false); return .none
    else do let _ ← tryX (call "os.unlink" [b]) ["OSError"] fun _ => return .none; let _ ← setV o "_isstdin" (.bool false); return .none
  else do let _ ← setV o "_isstdin" (.bool false); return .none
def Lastly {β : Type} (o : V) (w : World) (s : S) (y : R β) (K : S → Prop) : Prop :=
  let Off : S → Prop := fun s => Put o "_isstdin" (.bool false) w s y K
  ReadP o "_backupfilename" w s y fun b s => Put o "_backupfilename" .none w s y fun s => Truth b w s y fun c s =>
    (c = true → ReadP o "_backup" w s y fun k s => Truth k w s y fun k s => (k = true → Off s) ∧ (¬k = true → Or (w.ask "os.unlink" [b] s) ["OSError"] y (fun _ s => Off s) fun _ s => Off s)) ∧ (¬c = true → Off s)
theorem lastly_iff {β : Type} {o w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K s ↔ y = k v s) : Lastly o w s y K ↔ y = Then (lastly o w s) k := by
  unfold Lastly lastly; simp only [bind_run, ite_run, then_then, then_ite, try_run, then_else, pure_run, then_ok]
  exact readP_iff fun _ _ => put_iff fun _ _ => truth_iff fun _ _ => if_iff (readP_iff fun _ _ => truth_iff fun _ _ => if_iff (put_iff fun _ _ => h _ _) (or_iff (fun _ _ => put_iff fun _ _ => h _ _) fun _ _ => put_iff fun _ _ => h _ _)) (put_iff fun _ _ => h _ _)
def shutFile (o f : V) : M V := do if (← truthM f) = true then do if (← truthM (← readP o "_isstdin")) = true then return .none else do let _ ← meth f "close"; return .none else return .none
def ShutFile (o f : V) (w : World) (s : S) (y : R V) : Prop := Truth f w s y fun b s => (b = true → ReadP o "_isstdin" w s y fun i s => Truth i w s y fun i s => (i = true → y = (.ok .none, s)) ∧ (¬i = true → Meth f "close" [] w s y fun _ s => y = (.ok .none, s))) ∧ (¬b = true → y = (.ok .none, s))
theorem shutFile_iff {o f w s y} : ShutFile o f w s y ↔ y = shutFile o f w s := by
  unfold ShutFile shutFile; simp only [bind_run, ite_run]; exact truth_iff fun _ _ => if_iff (readP_iff fun _ _ => truth_iff fun _ _ => if_iff Iff.rfl (meth_iff fun _ _ => Iff.rfl)) Iff.rfl
/-- The part behind the closing of the output (:270-288) -/
def middle (o : V) : M V := do
  let f ← readP o "_file"; let _ ← setV o "_file" .none
  let _ ← tryX (call "delattr" [o, st "_readline"]) ["AttributeError"] fun _ => return .none
  finalM (shutFile o f) (lastly o)
def Middle (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_file" w s y fun f s => Put o "_file" .none w s y fun s =>
  let Go : S → Prop := fun s => Final (fun r => ShutFile o f w s r) y fun s K => Lastly o w s y K
  Or (w.ask "delattr" [o, .str (cs "_readline")] s) ["AttributeError"] y (fun _ s => Go s) fun _ s => Go s
theorem middle_iff {o w s y} : Middle o w s y ↔ y = middle o w s := by
  unfold Middle middle; simp only [bind_run, try_run, then_else, pure_run, then_ok]
  have go : ∀ f s, Final (fun r => ShutFile o f w s r) y (fun s K => Lastly o w s y K) ↔ y = finalM (shutFile o f) (lastly o) w s := fun _ _ => final_iff (fun _ => shutFile_iff) fun _ _ => lastly_iff fun _ _ => Iff.rfl
  exact readP_iff fun _ _ => put_iff fun _ _ => or_iff (fun _ _ => go _ _) fun _ _ => go _ _
def shutOut (p : V) : M V := do if (← truthM p) = true then do let _ ← meth p "close"; return .none else return .none
def ShutOut (p : V) (w : World) (s : S) (y : R V) : Prop := Truth p w s y fun b s => (b = true → Meth p "close" [] w s y fun _ s => y = (.ok .none, s)) ∧ (¬b = true → y = (.ok .none, s))
theorem shutOut_iff {p w s y} : ShutOut p w s y ↔ y = shutOut p w s := by unfold ShutOut shutOut; simp only [bind_run, ite_run]; exact truth_iff fun _ _ => if_iff (meth_iff fun _ _ => Iff.rfl) Iff.rfl
/-- The part behind the giving back of sys.stdout (:265-288) -/
def rest (o : V) : M V := do let p ← readP o "_output"; let _ ← setV o "_output" .none; finalM (shutOut p) (middle o)
def Rest (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_output" w s y fun p s => Put o "_output" .none w s y fun s =>
  ∀ r, ShutOut p w s r → ∀ m : R V, Middle o w r.2 m → (∀ e t, m = (.error e, t) → y = (.error e, t)) ∧ ∀ v t, m = (.ok v, t) → y = (r.1, t)
theorem rest_iff {o w s y} : Rest o w s y ↔ y = rest o w s := by
  unfold Rest rest; simp only [bind_run]; refine readP_iff fun _ _ => put_iff fun _ _ => ?_
  rw [one_iff fun _ => shutOut_iff, one_iff fun _ => middle_iff]; exact on_iff (k := fun _ t => (_, t)) fun _ _ => Iff.rfl
def nextfile (o : V) : M V := do
  let v ← readP o "_savestdout"; let _ ← setV o "_savestdout" .none
  if (← truthM v) = true then do let _ ← setV (cls "sys") "stdout" v; rest o else rest o
def NextfileAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_savestdout" w s y fun v s => Put o "_savestdout" .none w s y fun s => Truth v w s y fun b s =>
  (b = true → Put (.meth (cs "sys")) "stdout" v w s y fun s => Rest o w s y) ∧ (¬b = true → Rest o w s y)
theorem nextfile_iff {o w s y} : NextfileAt o w s y ↔ y = nextfile o w s := by
  unfold NextfileAt nextfile; simp only [bind_run, ite_run]; exact readP_iff fun _ _ => put_iff fun _ _ => truth_iff fun _ _ => if_iff (put_iff fun _ _ => rest_iff) rest_iff
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Fi

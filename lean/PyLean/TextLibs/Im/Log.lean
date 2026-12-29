import PyLean.TextLibs.Im.Buffer
import PyLean.TextLibs.Im.Idle

/-! Lib/imaplib.py: what IMAP4 tells and logs (:1518-1552), and the run of the program at its end (:2049-2054), in the frame of Pdb/Out.lean -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs

/-! ### _mesg (:1520-1525) -/
def errOut : M V := fun _ s => match s.attrs (cs "sys.stderr") with | some v => (.ok v, s) | none => (.error badShape, s)
def ErrOut (s : S) (y : R V) (K : V → Prop) : Prop := OnSome (s.attrs (cs "sys.stderr")) K (y = (.error badShape, s))
theorem errOut_iff {w s} {y : R V} {K : V → Prop} {k : V → S → R V} (h : ∀ v, K v ↔ y = k v s) : ErrOut s y K ↔ y = Then (errOut w s) k := by
  unfold ErrOut errOut OnSome; cases s.attrs (cs "sys.stderr") with
  | none => exact ⟨fun q => q.2 rfl, fun q => ⟨fun _ e => (by cases e), fun _ => q⟩⟩
  | some v => exact ⟨fun q => (h v).1 (q.1 v rfl), fun q => ⟨fun _ e => (by cases e; exact (h v).2 q), fun e => by cases e⟩⟩
def noMod (v : V) : X := typeX (cs "unsupported operand type(s) for %: '" ++ (kindOf v ++ cs "' and 'int'"))
/-- `r % 100`; a text or bytes would be a pattern for %, which is not said. -/
def modM (r : V) : M V := onSome (numOf r) (fun i => return .int (i % 100)) (if known r = true then (if (textOf r).isSome = true ∨ (rawOf r).isSome = true then raise badShape else raise (noMod r)) else call "%" [r, .int 100])
def ModAt (r : V) (w : World) (s : S) (y : R V) : Prop := OnSome (numOf r) (fun i => y = (.ok (.int (i % 100)), s)) ((known r = true → ((textOf r).isSome = true ∨ (rawOf r).isSome = true → y = (.error badShape, s)) ∧ (¬((textOf r).isSome = true ∨ (rawOf r).isSome = true) → y = (.error (noMod r), s))) ∧
  (¬known r = true → y = w.ask "%" [r, .int 100] s))
theorem mod_iff {r w s y} : ModAt r w s y ↔ y = modM r w s := onSome_iff (fun _ => Iff.rfl) (by rw [ite_run]; exact if_iff (by rw [ite_run]; exact if_iff Iff.rfl Iff.rfl) Iff.rfl)
/-- `(secs*100)%100`: for an int 0; an object, such as a float, is asked. What is neither, which time.localtime takes for no time, is not said. -/
def cents (secs : V) : M V := onSome (numOf secs) (fun i => return .int (i * 100 % 100)) (if known secs = true then raise badShape else do modM (← call "*" [secs, .int 100]))
def Cents (secs : V) (w : World) (s : S) (y : R V) : Prop := OnSome (numOf secs) (fun _ => y = (.ok (.int 0), s)) ((known secs = true → y = (.error badShape, s)) ∧ (¬known secs = true → On (w.ask "*" [secs, .int 100] s) y fun r s => ModAt r w s y))
theorem cents_iff {v w s y} : Cents v w s y ↔ y = cents v w s := by
  refine onSome_iff (fun i => ?_) ?_
  · show _ ↔ y = (.ok (.int (i * 100 % 100)), s); rw [Int.mul_emod_left]
  · rw [ite_run]; exact if_iff Iff.rfl (by rw [bind_run]; exact on_iff fun _ _ => mod_iff)
/-- `%02d`; an int of more than 4300 digits has no text. -/
def twoDigits (i : Int) : M T := do let _ ← strM (.int i); return pad 2 i
/-- The one line, written with f and flushed -/
def written2 (f s secs tm : V) : M V := do
  let c ← cents secs
  let a ← strN tm
  let i ← intM 2 c
  let d ← twoDigits i
  let t ← strN s
  let _ ← callK f [.str (cs "  " ++ (a ++ (46 :: (d ++ (32 :: (t ++ [10]))))))] []
  let _ ← method "flush" (← errOut) []
  return .none
def imapMesg (s secs : V) : M V := do
  let secs ← (if secs = V.none then call "time.time" else return secs : M V)
  let tm ← call "time.strftime" [st "%M:%S", ← call "time.localtime" [secs]]
  let e ← errOut
  let f ← method ".write" e []
  written2 f s secs tm
def TwoDigits {β : Type} (i : Int) (w : World) (s : S) (y : R β) (K : T → S → Prop) : Prop := Str (.int i) w s y fun _ s => ∀ t, Padded 2 i t → K t s
theorem twoDigits_iff {β : Type} {i w s} {y : R β} {K : T → S → Prop} {k : T → S → R β} (h : ∀ t s, K t s ↔ y = k t s) : TwoDigits i w s y K ↔ y = Then (twoDigits i w s) k := by
  unfold twoDigits; rw [bind_run, then_then]
  exact str_iff fun _ _ => by simp only [pad_iff (show 0 < 2 by decide), forall_eq]; exact h _ _
/-- '  M:S.hh text' and the end of the line go to sys.stderr in one piece, which is flushed; hh are the two digits of (secs * 100) % 100. write is looked up before the text is made. Without a time it is that of now. -/
def ImapMesgAt (msg secs : V) (w : World) (s : S) (y : R V) : Prop := Got (fun z => (secs = .none → z = w.ask "time.time" [] s) ∧ (¬secs = .none → z = (.ok secs, s))) y fun secs s =>
  On (w.ask "time.localtime" [secs] s) y fun l s => On (w.ask "time.strftime" [st "%M:%S", l] s) y fun tm s => ErrOut s y fun e =>
  Got (Method ".write" e [] [] w s) y fun f s => Got (Cents secs w s) y fun c s => StrN tm w s y fun a s => Got (IntAt 2 c w s) y fun i s => TwoDigits i w s y fun d s => StrN msg w s y fun t s =>
  Got (CallK f [.str (cs "  " ++ (a ++ (cs "." ++ (d ++ (cs " " ++ (t ++ cs "\n"))))))] [] w s) y fun _ s => ErrOut s y fun e => Got (Method "flush" e [] [] w s) y fun _ s => y = (.ok .none, s)
theorem imapMesg_iff {m c w s y} : ImapMesgAt m c w s y ↔ y = imapMesg m c w s := by
  unfold imapMesg; simp only [bind_run]
  refine got_iff (fun _ => by rw [ite_run]; exact if_iff Iff.rfl Iff.rfl) fun _ _ => on_iff fun _ _ => on_iff fun _ _ => errOut_iff fun e => ?_
  refine got_iff (fun _ => method_iff) fun _ _ => ?_
  unfold written2; simp only [bind_run]
  exact got_iff (fun _ => cents_iff) fun _ _ => strN_iff fun _ _ => got_iff (fun _ => int_iff) fun _ _ => twoDigits_iff fun _ _ => strN_iff fun _ _ => got_iff (fun _ => callK_iff) fun _ _ => errOut_iff fun _ => got_iff (fun _ => method_iff) fun _ _ => Iff.rfl

/-! ### _dump_ur (:1527-1532) -/
/-- Texts with a sign between two of them -/
def joined (sep : T) (l : List T) : T := List.intercalate sep l
def dumpOne (p : V) (l : List T) : M (List T) := do
  let (k, v) ← unpack2 p
  let a ← fmt k
  let b ← reprN 9 v
  return l ++ [a ++ (cs ": " ++ b)]
def DumpOne (w : World) (p : V) (l : List T) (s : S) (y : R (List T)) : Prop := Unpack2 p w s y fun k v s => Fmt k w s y fun a s => ReprN w y 9 v s fun b s => y = (.ok (l ++ [a ++ (cs ": " ++ b)]), s)
theorem dumpOne_iff {p l w s y} : DumpOne w p l s y ↔ y = dumpOne p l w s := by
  unfold dumpOne; simp only [bind_run]; exact unpack2_iff fun _ _ _ => by simp only [bind_run]; exact fmt_iff fun _ _ => reprN_iff _ _ _ _ _ fun _ _ => Iff.rfl
/-- The pairs of d.items(), one after the other: those of a dict as they are, else the answer is iterated. -/
def itemsM (d : V) : M V := onSome (pairsOf d) (fun l => return V.list (l.map fun p => Dt.tupleV [p.1, p.2])) (method "items" d [])
def imapDump (n : Nat) (d : V) : M V := ifV d (do
  let r ← itemsM d
  let l ← (match seqOf r with
    | some l => inGen (overA dumpOne l [])
    | none => if known r = true then raise (noIter r) else do let it ← call "iter" [r]; inGen (forNext it dumpOne n []) : M (List T))
  call "self._mesg" [.str (cs "untagged responses dump:" ++ joined (cs "\n\t\t") l)] >>= fun _ => return .none) (return .none)
/-- A StopIteration out of a generator is a RuntimeError. -/
def InGen {α : Type} (P : R α → Prop) (y : R α) : Prop := Tried P ["StopIteration"] y (fun _ s => y = (.error (builtinX "RuntimeError" [] (cs "generator raised StopIteration")), s)) fun a s => y = (.ok a, s)
theorem inGen_iff {α : Type} {P : R α → Prop} {m : M α} {w s y} (h : ∀ x, P x ↔ x = m w s) : InGen P y ↔ y = inGen m w s := by
  unfold inGen; rw [try_run]; exact tried_iff h (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
def DumpAll (n : Nat) (r : V) (w : World) (s : S) (y : R (List T)) : Prop := (∀ l, seqOf r = some l → InGen (fun z => OverA (DumpOne w) z l [] s) y) ∧ (seqOf r = none → (known r = true → y = (.error (noIter r), s)) ∧
  (¬known r = true → On (w.ask "iter" [r] s) y fun it s => InGen (fun z => ForNext it (DumpOne w) w n [] s z) y))
/-- Nothing for a false value; else one message with each key and the repr of its value. -/
def ImapDumpAt (n : Nat) (d : V) (w : World) (s : S) (y : R V) : Prop := IfV d w s y (fun s => Got (fun z => OnSome (pairsOf d) (fun l => z = (.ok (V.list (l.map fun p => Dt.tupleV [p.1, p.2])), s)) (Method "items" d [] [] w s z)) y fun r s =>
  Got (DumpAll n r w s) y fun l s => On (w.ask "self._mesg" [.str (cs "untagged responses dump:" ++ joined (cs "\n\t\t") l)] s) y fun _ s => y = (.ok .none, s)) fun s => y = (.ok .none, s)
theorem imapDump_iff {n d w s y} : ImapDumpAt n d w s y ↔ y = imapDump n d w s := by
  refine ifV_iff (fun _ => ?_) fun _ => Iff.rfl
  simp only [bind_run]
  refine got_iff (fun _ => onSome_iff (fun _ => Iff.rfl) method_iff) fun r s => got_iff (fun z => ?_) fun _ _ => on_iff fun _ _ => Iff.rfl
  refine (optR_iff (p := fun l => inGen (overA dumpOne l []) w s) (fun l => inGen_iff fun _ => overA_iff (body := dumpOne) (fun _ _ _ _ => dumpOne_iff) _ _ _)
    (if_iff Iff.rfl (on_iff (k := fun it s => inGen (forNext it dumpOne n []) w s) fun _ _ => inGen_iff fun _ => forNext_iff (body := dumpOne) (fun _ _ _ _ => dumpOne_iff) _ _ _ _))).trans (iff_of_eq (congrArg (z = ·) ?_))
  cases seqOf r with
  | some l => rfl
  | none => dsimp only; rw [ite_run]; rfl

theorem dumpAll_settled (d : V) : Settled fun n => imapDump n d := settled fun n => le_ifV (le_bind (le_refl _) fun r => le_bind (by
  cases seqOf r with
  | some l => exact le_refl _
  | none => exact le_ite (le_refl _) (le_bind (le_refl _) fun _ => le_try (by decide) (forNext_le _ _) fun _ => le_refl _)) fun _ => le_refl _) (le_refl _)

/-! ### _log (:1534-1539) and print_log (:1541-1552) -/
def imapLog (line : V) : M V := do
  let t ← call "time.time"
  let d ← loaded "_cmd_log"
  let _ ← putD "self._cmd_log" d (← im "_cmd_log_idx") (Dt.tupleV [line, t])
  let i ← im "_cmd_log_idx"
  set "self._cmd_log_idx" (← augM i 1)
  let i ← im "_cmd_log_idx"
  let n ← im "_cmd_log_len"
  ifV (← cmpM .ge i n) (do set "self._cmd_log_idx" (.int 0); return .none) (return .none)
/-- The line and the time stand under the index in the dict that is loaded before the index is hashed. The index goes up by one and from the length back to 0. -/
def ImapLogAt (line : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "time.time" [] s) y fun t s => Loaded "_cmd_log" s y fun d => Im s "_cmd_log_idx" y fun i => Got (PutD "self._cmd_log" d i (Dt.tupleV [line, t]) w s) y fun _ s =>
  Im s "_cmd_log_idx" y fun i => Got (AugAt i 1 w s) y fun i s => ∀ s1, s1 = s.put [(cs "self._cmd_log_idx", i)] → Im s1 "_cmd_log_idx" y fun i => Im s1 "_cmd_log_len" y fun n => Got (CmpAt .ge i n w s1) y fun g s => IfV g w s y
  (fun s => y = (.ok .none, s.put [(cs "self._cmd_log_idx", .int 0)])) fun s => y = (.ok .none, s)
theorem imapLog_iff {l w s y} : ImapLogAt l w s y ↔ y = imapLog l w s := by
  unfold imapLog ImapLogAt; simp only [bind_run, set_run, then_ok, forall_eq]
  exact on_iff fun _ _ => loaded_iff fun _ => im_iff fun _ => got_iff (fun _ => putD_iff) fun _ _ => im_iff fun _ => got_iff (fun _ => aug_iff) fun _ _ => im_iff fun _ => im_iff fun _ => got_iff (fun _ => cmp_iff) fun _ _ => ifV_iff (fun _ => Iff.rfl) fun _ => Iff.rfl
/-- `self._mesg(*self._cmd_log[i])`; a key that is not there does nothing here, as its KeyError is passed over. -/
def starMesg (k : Nat) (v : V) : M V := do call "self._mesg" (← forA v (fun x a => return a ++ [x]) k [])
def oneLine (k : Nat) (i : V) : M V := do onSome (← getK "_cmd_log" i) (starMesg k) (return .none)
def OneLine (k : Nat) (i : V) (w : World) (s : S) (y : R V) : Prop := GetK "_cmd_log" i w s y (fun v s => Got (ForA v (fun x a s z => z = (.ok (a ++ [x]), s)) k [] w s) y fun l s => y = w.ask "self._mesg" l s) fun s => y = (.ok .none, s)
theorem oneLine_iff {k i w s y} : OneLine k i w s y ↔ y = oneLine k i w s := getK_iff (p := starMesg k) (fun _ _ => by unfold starMesg; rw [bind_run]; exact got_iff (fun _ => forA_iff fun _ _ _ _ => Iff.rfl) fun _ _ => Iff.rfl) fun _ => Iff.rfl
/-- The next index and the number of lines that are left -/
def nextLine (i n : V) : M (V × V) := do
  let i ← augM i 1
  let l ← im "_cmd_log_len"
  let g ← cmpM .ge i l
  let i ← ifV g (return .int 0) (return i)
  return (i, ← lessM n (.int 1))
def NextLine {β : Type} (i n : V) (w : World) (s : S) (y : R β) (K : V → V → S → Prop) : Prop := Got (AugAt i 1 w s) y fun i s => Im s "_cmd_log_len" y fun l => Got (CmpAt .ge i l w s) y fun g s =>
  Got (fun z => IfV g w s z (fun s => z = (.ok (.int 0), s)) fun s => z = (.ok i, s)) y fun i s => Got (LessAt n (.int 1) w s) y fun n s => K i n s
theorem nextLine_iff {β : Type} {i n w s} {y : R β} {K : V → V → S → Prop} {k : V × V → S → R β} (h : ∀ i n s, K i n s ↔ y = k (i, n) s) : NextLine i n w s y K ↔ y = Then (nextLine i n w s) k := by
  unfold nextLine; simp only [bind_run, then_then]
  exact got_iff (fun _ => aug_iff) fun _ _ => im_iff fun _ => got_iff (fun _ => cmp_iff) fun _ _ => got_iff (fun _ => ifV_iff (fun _ => Iff.rfl) fun _ => Iff.rfl) fun _ _ => got_iff (fun _ => less_iff) fun _ _ => h _ _ _
def printLoop (k : Nat) : Nat → V → V → M V
  | 0, _, _ => raise fuelX
  | m + 1, i, n => ifV n (do let _ ← tryX (oneLine k i) ["BaseException"] fun _ => return .none; let p ← nextLine i n; printLoop k m p.1 p.2) (return .none)
/-- n lines from the index i on, which goes from the length back to 0. Whatever a line raises is passed over. -/
def PrintLoop (k : Nat) (w : World) (y : R V) : Nat → V → V → S → Prop
  | 0, _, _, s => y = (.error fuelX, s)
  | m + 1, i, n, s => IfV n w s y (fun s => Tried (OneLine k i w s) ["BaseException"] y (fun _ s => NextLine i n w s y (PrintLoop k w y m)) fun _ s => NextLine i n w s y (PrintLoop k w y m)) fun s => y = (.ok .none, s)
theorem printLoop_iff {k w y} : ∀ m i n s, PrintLoop k w y m i n s ↔ y = printLoop k m i n w s
  | 0, _, _, _ => Iff.rfl
  | m + 1, i, n, s => by
    unfold PrintLoop printLoop
    refine ifV_iff (fun s => ?_) fun _ => Iff.rfl
    have h : ∀ s, NextLine i n w s y (PrintLoop k w y m) ↔ y = Then (nextLine i n w s) fun p s => printLoop k m p.1 p.2 w s := fun s => nextLine_iff fun _ _ _ => printLoop_iff m _ _ _
    refine (tried_iff (fun _ => oneLine_iff) (fun _ s => h s) fun _ s => h s).trans (iff_of_eq (congrArg (y = ·) ?_))
    rw [bind_run, try_run]
    rcases oneLine k i w s with ⟨x | v, s1⟩
    · unfold Else; dsimp only; split <;> rfl
    · rfl
theorem oneLine_le (k : Nat) (i : V) : Le (oneLine k i) (oneLine (k + 1) i) := le_bind (le_refl _) fun _ => le_onSome (fun _ => le_bind (forA_le fun _ _ => le_refl _) fun _ => le_refl _) (le_refl _)
theorem printLoop_le (k : Nat) : ∀ m i n, Le (printLoop k m i n) (printLoop (k + 1) (m + 1) i n)
  | 0, _, _ => le_none _
  | m + 1, _, _ => le_ifV (le_bind (le_try (by decide) (oneLine_le _ _) fun _ => le_refl _) fun _ => le_bind (le_refl _) fun _ => printLoop_le k m _ _) (le_refl _)
def printLog (k m : Nat) : M V := do
  let c ← lenM (← im "_cmd_log")
  let c ← onSome (numOf c) (fun i => strM (.int i)) (raise badShape)
  let _ ← call "self._mesg" [.str (cs "last " ++ (c ++ cs " IMAP4 interactions:"))]
  let i ← im "_cmd_log_idx"
  let n ← im "_cmd_log_len"
  printLoop k m i n
/-- The number of lines in the log is told, then they are, from the oldest on. -/
def PrintLogAt (k m : Nat) (w : World) (s : S) (y : R V) : Prop := Im s "_cmd_log" y fun d => Got (LenAt d w s) y fun c s => OnSome (numOf c) (fun c => Str (.int c) w s y fun c s =>
  On (w.ask "self._mesg" [.str (cs "last " ++ (c ++ cs " IMAP4 interactions:"))] s) y fun _ s => Im s "_cmd_log_idx" y fun i => Im s "_cmd_log_len" y fun n => PrintLoop k w y m i n s) (y = (.error badShape, s))
theorem printLog_settled : Settled fun m => printLog m m := settled fun k => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => printLoop_le k k _ _
theorem printLog_iff {k m w s y} : PrintLogAt k m w s y ↔ y = printLog k m w s := by
  unfold printLog; simp only [bind_run]
  exact im_iff fun _ => got_iff (fun _ => len_iff) fun _ _ => onSome_then (fun _ => str_iff fun _ _ => on_iff fun _ _ => im_iff fun _ => im_iff fun _ => printLoop_iff _ _ _ _) Iff.rfl

/-! ### run (:2049-2054), of the program that the file is when it is called by itself -/
/-- `raise v`: an instance of an exception class, whose classes and text the state has, or a TypeError -/
def raised (v : V) (s : S) : X := match v with
  | .obj n => (match (s.attrs (cs "raised by " ++ Bd.num n)).bind V.members with
    | some [m, .str t] => (match (m.members).bind (·.mapM textOf) with | some l => ⟨l, t⟩ | none => typeX (cs "exceptions must derive from BaseException"))
    | _ => typeX (cs "exceptions must derive from BaseException"))
  | _ => typeX (cs "exceptions must derive from BaseException")
def isClass (v : V) : Bool := match v with | .meth _ => true | _ => false
def imapRun (n : Nat) (cmd args : V) : M V := do
  let a ← strN cmd
  let b ← strN args
  let _ ← call "M._mesg" [.str (a ++ (32 :: b))]
  let f ← call "getattr" [cls "M", cmd]
  let (typ, dat) ← unpack2 (← starCall n f args)
  let a ← strN cmd
  let t ← strN typ
  let d ← strN dat
  let _ ← call "M._mesg" [.str (a ++ (cs " => " ++ (t ++ (32 :: d))))]
  ifV (← cmpM .eq typ (st "NO")) (do let x ← firstItem dat; if isClass x = true then raise badShape else fun _ s => (.error (raised x s), s)) (return dat)
/-- The command of the client M is called with the members of args, told before and after; for the type NO the first of the data is raised. -/
def ImapRunAt (n : Nat) (cmd args : V) (w : World) (s : S) (y : R V) : Prop := StrN cmd w s y fun a s => StrN args w s y fun b s => On (w.ask "M._mesg" [.str (a ++ (cs " " ++ b))] s) y fun _ s => On (w.ask "getattr" [cls "M", cmd] s) y fun f s =>
  Got (StarCall n f args w s) y fun r s => Unpack2 r w s y fun typ dat s => StrN cmd w s y fun a s => StrN typ w s y fun t s => StrN dat w s y fun d s => On (w.ask "M._mesg" [.str (a ++ (cs " => " ++ (t ++ (cs " " ++ d))))] s) y fun _ s =>
  Got (CmpAt .eq typ (st "NO") w s) y fun g s => IfV g w s y (fun s => Got (FirstItem dat w s) y fun x s => (isClass x = true → y = (.error badShape, s)) ∧ (¬isClass x = true → y = (.error (raised x s), s))) fun s => y = (.ok dat, s)
theorem imapRun_iff {n c a w s y} : ImapRunAt n c a w s y ↔ y = imapRun n c a w s := by
  unfold imapRun; simp only [bind_run]
  refine strN_iff fun _ _ => strN_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => got_iff (fun _ => starCall_iff) fun _ _ => unpack2_iff fun _ _ _ => ?_
  simp only [bind_run]
  exact strN_iff fun _ _ => strN_iff fun _ _ => strN_iff fun _ _ => on_iff fun _ _ => got_iff (fun _ => cmp_iff) fun _ _ => ifV_iff (fun _ => by rw [bind_run]; exact got_iff (fun _ => firstItem_iff) fun _ _ => by rw [ite_run]; exact if_iff Iff.rfl Iff.rfl) fun _ => Iff.rfl
theorem imapRun_settled (c a : V) : Settled fun n => imapRun n c a := settled fun n => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind starCall_le fun _ => le_refl _
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im

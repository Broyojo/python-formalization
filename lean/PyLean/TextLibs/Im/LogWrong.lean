import PyLean.TextLibs.Im.OpenWrong

/-! The laws of Im/Log.lean (Lib/imaplib.py:1518-1552, :2049-2054) for any function, and wrong functions that they refute -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs

/-- Left out: None -/
def MesgLaw (p : V → O → M V) : Prop := ∀ m c c', Arg c .none c' → ∀ w s, ImapMesgAt m c' w s (p m c w s)
def mesgA (m : V) (c : O) : M V := imapMesg m (dflt c .none)
def RunLaw (p : Nat → V → V → M V) : Prop := Ln ImapRunAt p
def LogHere : Prop := MesgLaw mesgA ∧ Each1 ImapDumpAt imapDump ∧ L1 ImapLogAt imapLog ∧ Each0 (fun n => PrintLogAt n n) (fun n => printLog n n) ∧ RunLaw imapRun
theorem logHere : LogHere := ⟨fun _ _ _ a _ _ => by rw [arg_iff.1 a]; exact imapMesg_iff.2 rfl, ⟨fun _ _ _ _ => imapDump_iff.2 rfl, dumpAll_settled⟩, fun _ _ _ => imapLog_iff.2 rfl, ⟨fun _ _ _ => printLog_iff.2 rfl, printLog_settled⟩, fun _ _ _ _ _ => imapRun_iff.2 rfl, imapRun_settled⟩

def shownAt : S := have_ [("sys.stderr", .obj 9)]
theorem mes_wrong {p} (m c l) (d : look attrsO (p m c (tell l) shownAt) ≠ look attrsO (mesgA m c (tell l) shownAt)) : ¬MesgLaw p := fun L => law_wrong (fun _ _ _ => imapMesg_iff) attrsO _ _ d (L m c _ (arg_iff.2 rfl) _ _)
/-- Left out, the time is 0. -/
theorem mes_wrong1 : ¬MesgLaw (fun m c => mesgA m (some (dflt c (.int 0)))) := mes_wrong (st "x") none [.ok (.int 5), okN, .ok (st "00:05"), .ok (.obj 8)] (by decide +kernel)
/-- The given time is not used. -/
theorem mes_wrong2 : ¬MesgLaw (fun m _ => mesgA m none) := mes_wrong (st "x") (some (.int 7)) [.ok (.obj 2), .ok (st "00:07"), .ok (.obj 8)] (by decide +kernel)
/-- Nothing is flushed. -/
theorem mes_wrong3 : ¬MesgLaw (fun m c => without "flush" (mesgA m c)) := mes_wrong (st "x") (some (.int 7)) [.ok (.obj 2), .ok (st "00:07"), .ok (.obj 8)] (by decide +kernel)
/-- The hundredths are not filled up with a zero. -/
theorem mes_wrong4 : ¬MesgLaw (fun m c => do let r ← mesgA m c; relog "call" (fun k => { k with args := [.obj 8, st "  00:07.5 x\n"] }) (return r)) := mes_wrong (st "x") (some (.obj 1)) [.ok (.obj 2), .ok (st "00:07"), .ok (.obj 8), .ok (.int 705)] (by decide +kernel)
/-- The end of the line is left out. -/
theorem mes_wrong5 : ¬MesgLaw (fun m c => relog "call" (fun k => { k with args := k.args.map fun v => match v with | .str t => .str t.dropLast | v => v }) (mesgA m c)) := mes_wrong (st "x") (some (.int 7)) [.ok (.obj 2), .ok (st "00:07"), .ok (.obj 8)] (by decide +kernel)
/-- An error of the file is passed over. -/
theorem mes_wrong6 : ¬MesgLaw (fun m c => tryX (mesgA m c) ["ValueError"] fun _ => return .none) := mes_wrong (st "x") (some (.int 7)) [.ok (.obj 2), .ok (st "00:07"), .ok (.obj 8), boom] (by decide +kernel)
/-- The text is made before write is looked up. -/
theorem mes_wrong7 : ¬MesgLaw (fun m c => do
    let secs ← (if dflt c .none = V.none then call "time.time" else return dflt c .none : M V)
    let tm ← call "time.strftime" [st "%M:%S", ← call "time.localtime" [secs]]
    let e ← errOut
    let i ← intM 2 (← cents secs)
    let a ← strN tm
    let d ← twoDigits i
    let t ← strN m
    let f ← method ".write" e []
    let _ ← callK f [.str (cs "  " ++ (a ++ (46 :: (d ++ (32 :: (t ++ [10]))))))] []
    let _ ← method "flush" (← errOut) []
    return .none) := mes_wrong (.obj 4) (some (.int 7)) [.ok (.obj 2), .ok (st "00:07"), .ok (.obj 8)] (by decide +kernel)
theorem dum_wrong {p : Nat → V → M V} (v l) (d : look attrsO (p 9 v (tell l) e0) ≠ look attrsO (imapDump 9 v (tell l) e0)) : ¬Each1 ImapDumpAt p := fun L => no1 (At := ImapDumpAt 9) imapDump_iff v attrsO _ _ d (L.1 9)
/-- An empty dict is told too. -/
theorem dum_wrong1 : ¬Each1 ImapDumpAt (fun n d => do let r ← imapDump n d; if d = dictV [] then call "self._mesg" [st "untagged responses dump:"] >>= fun _ => return r else return r) := dum_wrong (dictV []) [] (by decide +kernel)
/-- One message for each response -/
theorem dum_wrong2 : ¬Each1 ImapDumpAt (fun n d => match pairsOf d with | some l => overA (fun p _ => imapDump n p) (l.map fun p => dictV [p]) .none | none => imapDump n d) := dum_wrong (dictV [(st "OK", .none), (st "NO", .none)]) [] (by decide +kernel)
/-- A StopIteration of a key goes on as it is. -/
theorem dum_wrong3 : ¬Each1 ImapDumpAt (fun n d => tryX (imapDump n d) ["RuntimeError"] fun _ => raise stopX) := dum_wrong (dictV [(.obj 5, .none)]) [.error stopX] (by decide +kernel)
/-- The keys are shown with repr() too. -/
theorem dum_wrong4 : ¬Each1 ImapDumpAt (fun n d => match pairsOf d with
  | some ((k, v) :: l) => (do let a ← reprN 9 k; let b ← reprN 9 v; if l = [] then call "self._mesg" [.str (cs "untagged responses dump:" ++ (cs "\n\t\t" ++ (a ++ (cs ": " ++ b))))] >>= fun _ => return .none else imapDump n d)
  | _ => imapDump n d) := dum_wrong (dictV [(st "OK", .none)]) [] (by decide +kernel)
/-- The answer of _mesg is given. -/
theorem dum_wrong5 : ¬Each1 ImapDumpAt (fun n d => do let _ ← imapDump n d; return .bool true) := dum_wrong (dictV []) [] (by decide +kernel)
def logged (i n : Int) (l : List (V × V)) : S := have_ [("self._cmd_log", dictV l), ("self._cmd_log_idx", .int i), ("self._cmd_log_len", .int n)]
theorem lgg_wrong {p : V → M V} (v l s) (d : look attrsO (p v (tell l) s) ≠ look attrsO (imapLog v (tell l) s)) : ¬L1 ImapLogAt p := no1 imapLog_iff v attrsO _ _ d
/-- The index goes up for ever. -/
theorem lgg_wrong1 : ¬L1 ImapLogAt (fun v => do let i ← im "_cmd_log_idx"; let r ← imapLog v; set "self._cmd_log_idx" (← augM i 1); return r) := lgg_wrong (st "x") [.ok (.int 5)] (logged 9 10 []) (by decide +kernel)
/-- After the last place comes the place 1. -/
theorem lgg_wrong2 : ¬L1 ImapLogAt (fun v => do let r ← imapLog v; if (← im "_cmd_log_idx") = .int 0 then set "self._cmd_log_idx" (.int 1); return r else return r) := lgg_wrong (st "x") [.ok (.int 5)] (logged 9 10 []) (by decide +kernel)
/-- The time comes before the line. -/
theorem lgg_wrong3 : ¬L1 ImapLogAt (fun v => do let i ← im "_cmd_log_idx"; let r ← imapLog v; let _ ← putK "_cmd_log" i (Dt.tupleV [.int 5, v]); return r) := lgg_wrong (st "x") [.ok (.int 5)] (logged 3 10 []) (by decide +kernel)
/-- The line is kept without a time. -/
theorem lgg_wrong4 : ¬L1 ImapLogAt (fun v => do let i ← im "_cmd_log_idx"; let r ← imapLog v; let _ ← putK "_cmd_log" i (Dt.tupleV [v, .none]); return r) := lgg_wrong (st "x") [.ok (.int 5)] (logged 3 10 []) (by decide +kernel)
/-- The dict is loaded after the hash, so that the line goes into the new one. -/
theorem lgg_wrong5 : ¬L1 ImapLogAt (fun line => do
    let t ← call "time.time"
    let i ← im "_cmd_log_idx"
    let _ ← hashAs "dict key" i
    let _ ← (fun w s => writeD "self._cmd_log" (whichD "self._cmd_log" s) (store (keyText s) i (Dt.tupleV [line, t]) ((s.attrs (cs "self._cmd_log")).bind pairsOf |>.getD [])) w s : M V)
    set "self._cmd_log_idx" (← augM i 1)
    return .none) :=
  no1 imapLog_iff (st "x") ["self._cmd_log", "the former self._cmd_log "] (swapW "hash" "self._cmd_log" []) ((logged 3 10 []).put [(cs "self._cmd_log_idx", .obj 3)]) (by decide +kernel)
def twoLines : List (V × V) := [(.int 0, Dt.tupleV [st "a", .int 5]), (.int 1, Dt.tupleV [st "b", .int 6])]
theorem pri_wrong {p : Nat → M V} (l s) (d : look attrsO (p 9 (tell l) s) ≠ look attrsO (printLog 9 9 (tell l) s)) : ¬Each0 (fun n => PrintLogAt n n) p := fun L => no0 (At := PrintLogAt 9 9) printLog_iff attrsO _ _ d (L.1 9)
/-- An error of a line ends it. -/
theorem pri_wrong1 : ¬Each0 (fun n => PrintLogAt n n) (fun n w s => match printLog n n w s with | (r, t) => (r, { t with log := t.log.take 2 })) := pri_wrong [okN, boom] (logged 0 3 twoLines) (by decide +kernel)
/-- The newest line comes first. -/
theorem pri_wrong2 : ¬Each0 (fun n => PrintLogAt n n) (fun n w s => match printLog n n w s with | (r, t) => (r, { t with log := t.log.take 1 ++ (t.log.drop 1).reverse })) := pri_wrong [] (logged 0 3 twoLines) (by decide +kernel)
/-- The first text has the places of the log and not its lines. -/
theorem pri_wrong3 : ¬Each0 (fun n => PrintLogAt n n) (fun n => do let c ← im "_cmd_log_len"; let _ ← call "self._mesg" [.str (cs "last " ++ ((← strN c) ++ cs " IMAP4 interactions:"))]; printLoop n n (← im "_cmd_log_idx") c) := pri_wrong [] (logged 0 3 twoLines) (by decide +kernel)
/-- It begins with the place 0. -/
theorem pri_wrong4 : ¬Each0 (fun n => PrintLogAt n n) (fun n => do let c ← onSome (numOf (← lenM (← im "_cmd_log"))) (fun i => strM (.int i)) (raise badShape); let _ ← call "self._mesg" [.str (cs "last " ++ (c ++ cs " IMAP4 interactions:"))]; printLoop n n (.int 0) (← im "_cmd_log_len")) := pri_wrong [] (logged 1 2 twoLines) (by decide +kernel)
/-- A place that is empty is an error. -/
theorem pri_wrong5 : ¬Each0 (fun n => PrintLogAt n n) (fun n => do let r ← printLog n n; let _ ← onSome (← getK "_cmd_log" (.int 2)) (fun v => return v) (noKey (.int 2)); return r) := pri_wrong [] (logged 0 3 twoLines) (by decide +kernel)
theorem run_wrong {p : Nat → V → V → M V} (c a l s) (d : look attrsO (p 9 c a (tell l) s) ≠ look attrsO (imapRun 9 c a (tell l) s)) : ¬RunLaw p := fun L => no2 (At := ImapRunAt 9) imapRun_iff c a attrsO _ _ d (L.1 9)
def saidN (t : String) : List A := [okN, .ok (.obj 1), .ok (Dt.tupleV [st t, V.list [.obj 7]]), .ok (st "r")]
def seven : S := have_ [("raised by 7", V.list [V.list [st "ValueError", st "Exception", st "BaseException"], st "m"])]
/-- NO is not looked at. -/
theorem run_wrong1 : ¬RunLaw (fun n c a => tryX (imapRun n c a) ["ValueError"] fun _ => return V.list [.obj 7]) := run_wrong (st "noop") (Dt.tupleV []) (saidN "NO") seven (by decide +kernel)
/-- Everything but OK is raised. -/
theorem run_wrong2 : ¬RunLaw (fun n c a => do let d ← imapRun n c a; if d = V.list [.obj 7] then (fun _ s => (.error (raised (.obj 7) s), s)) else return d) := run_wrong (st "noop") (Dt.tupleV []) (saidN "BAD") seven (by decide +kernel)
/-- The type is given too. -/
theorem run_wrong3 : ¬RunLaw (fun n c a => do let d ← imapRun n c a; return Dt.tupleV [st "OK", d]) := run_wrong (st "noop") (Dt.tupleV []) (saidN "OK") seven (by decide +kernel)
/-- The arguments are given as one. -/
theorem run_wrong4 : ¬RunLaw (fun n c a => relog "call" (fun k => { k with args := k.args.take 1 ++ [a] }) (imapRun n c a)) := run_wrong (st "noop") (Dt.tupleV [st "a", st "b"]) (saidN "OK") seven (by decide +kernel)
/-- What the server says is not told. -/
theorem run_wrong5 : ¬RunLaw (fun n c a w s => match imapRun n c a w s with | (r, t) => (r, { t with log := t.log.take 3 })) := run_wrong (st "noop") (Dt.tupleV []) (saidN "OK") seven (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im

import PyLean.TextLibs.Hsl.Model
import PyLean.TextLibs.Sbi.Model
import PyLean.TextLibs.Lcl.Model

/-! Lib/_apple_support.py, CPython 3.15.2: the mirrors with their laws. The line numbers are those of this file. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

def aslSys : V := cls "sys"
/-- init_streams(log_write, stdout_level, stderr_level) (:5-10) -/
def aslInit (a : V × V × V) : L V := do let e ← rd aslSys "stderr"; let r ← rd e "errors"; let o ← fn "SystemLog" [a.1, a.2.1] [(cs "errors", r)]; let _ ← sets aslSys "stdout" o; let e ← rd aslSys "stderr"; let r ← rd e "errors"; let o ← fn "SystemLog" [a.1, a.2.2] [(cs "errors", r)]; let _ ← sets aslSys "stderr" o; return V.none
def AslInit (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := ReadP aslSys "stderr" w s y fun e s => ReadP e "errors" w s y fun r s => On (w.ask "SystemLog" [a.1, a.2.1] s [(cs "errors", r)]) y fun o s => Put aslSys "stdout" o w s y fun s => ReadP aslSys "stderr" w s y fun e s => ReadP e "errors" w s y fun r s => On (w.ask "SystemLog" [a.1, a.2.2] s [(cs "errors", r)]) y fun o s => Put aslSys "stderr" o w s y fun s => y = (.ok (V.none), s)
theorem aslInit_iff {a w s y} : AslInit a w s y ↔ Gives (aslInit a) w s y := by
  unfold AslInit aslInit; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure
structure AslMakeBy where
  self : V
  write : V
  level : V
  kw : Names := []
/-- `k.setdefault(n, v)`: a name that is there keeps its place and its value, None too. -/
def aslDefault (k : Names) (n : String) (v : V) : Names := if k.any (fun p => p.1 = cs n) = true then k else k ++ [(cs n, v)]
/-- SystemLog.__init__(self, log_write, level, **kwargs) (:14-17) -/
def aslMake (a : AslMakeBy) : L V := do let l ← fn "LogStream" [a.write, a.level] []; let _ ← fn "super().__init__" [l] (aslDefault (aslDefault a.kw "encoding" (st "UTF-8")) "line_buffering" (.bool true)); return V.none
def AslMake (a : AslMakeBy) (w : World) (s : S) (y : R V) : Prop := On (w.ask "LogStream" [a.write, a.level] s []) y fun l s => On (w.ask "super().__init__" [l] s (aslDefault (aslDefault a.kw "encoding" (st "UTF-8")) "line_buffering" (.bool true))) y fun _ s => y = (.ok (V.none), s)
theorem aslMake_iff {a w s y} : AslMake a w s y ↔ Gives (aslMake a) w s y := by
  unfold AslMake aslMake; exact step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure
/-- SystemLog.__repr__(self) (:19-20) -/
def aslShow (o : V) : L V := do let b ← rd o "buffer"; let n ← rd b "level"; let t ← lift (fmtA n); return .str (cs "<SystemLog (level " ++ (t ++ cs ")>"))
def AslShow (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "buffer" w s y fun b s => ReadP b "level" w s y fun n s => FmtA n w s y fun t s => y = (.ok (.str (cs "<SystemLog (level " ++ (t ++ cs ")>"))), s)
theorem aslShow_iff {o w s y} : AslShow o w s y ↔ Gives (aslShow o) w s y := by
  unfold AslShow aslShow; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => fmtA_iff h) fun _ _ => gives_pure
/-- SystemLog.write(self, s) (:22-36), where v is s, and c tells the types of objects -/
def aslWrite (c : Kinds) (v : V) : L V := optL (hmaText (c.see v)) (fun t => (do let _ ← forL (V.list ((StrSearch.strSplitlines t true).map .str)) () fun _ l => (do let _ ← fn "super().write" [l] []; return () : L Unit); return .int t.length)) (fail (typeX (cs "write() argument must be str, not " ++ c.of v)))
def AslWrite (c : Kinds) (v : V) (w : World) (s : S) (y : R V) : Prop := (∀ t, (hmaText (c.see v)) = some t → For (V.list ((StrSearch.strSplitlines t true).map .str)) () (fun _ l s z' => On (w.ask "super().write" [l] s []) z' fun _ s => z' = (.ok (()), s)) w s y fun _ s => y = (.ok (.int t.length), s)) ∧ ((hmaText (c.see v)) = none → y = (.error (typeX (cs "write() argument must be str, not " ++ c.of v)), s))
theorem aslWrite_iff {c v w s y} : AslWrite c v w s y ↔ Gives (aslWrite c v) w s y := by
  unfold AslWrite aslWrite; exact optL_iff (fun _ => for_iff (fun _ _ _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) fun _ _ => gives_pure) (gives_raise)
/-- LogStream.__init__(self, log_write, level) (:40-42) -/
def aslStream (a : V × V × V) : L V := do let _ ← sets a.1 "log_write" a.2.1; let _ ← sets a.1 "level" a.2.2; return V.none
def AslStream (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := Put a.1 "log_write" a.2.1 w s y fun s => Put a.1 "level" a.2.2 w s y fun s => y = (.ok (V.none), s)
theorem aslStream_iff {a w s y} : AslStream a w s y ↔ Gives (aslStream a) w s y := by
  unfold AslStream aslStream; exact step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure
/-- LogStream.__repr__(self) (:44-45) -/
def aslName (o : V) : L V := do let n ← rd o "level"; let t ← lift (repA n); return .str (cs "<LogStream (level " ++ (t ++ cs ")>"))
def AslName (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "level" w s y fun n s => RepW w y .whole n s fun t s => y = (.ok (.str (cs "<LogStream (level " ++ (t ++ cs ")>"))), s)
theorem aslName_iff {o w s y} : AslName o w s y ↔ Gives (aslName o) w s y := by
  unfold AslName aslName; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => repW_iff h) fun _ _ => gives_pure
/-- LogStream.writable(self) (:47-48): the body is this constant -/
def aslCan (_o : V) : L V := return .bool true
def AslCan (_o : V) (_ : World) (s : S) (y : R V) : Prop := y = (.ok (.bool true), s)
theorem aslCan_iff {_o w s y} : AslCan _o w s y ↔ Gives (aslCan _o) w s y := by
  unfold AslCan aslCan; exact gives_pure
/-- `b.replace(b"\x00", b"\xc0\x80")` -/
def aslNul (t : T) : T := t.flatMap fun c => if c = 0 then [192, 128] else [c]
/-- What is in v when it is bytes, and else in bytes(memoryview(v)) (:51-57) -/
def aslBytes (c : Kinds) (v : V) : L T := do if kindName v = cs "bytes" then return (rawIn v).getD [] else optL (rawIn v) (fun t => (return t)) (do if isObj v = true then do match ← tryL (α := V) (do let m ← fn "memoryview" [v] []; fn "bytes" [m] [] >>= fun b => return b) ["TypeError"] with | .inl _e => (fail (typeX (cs "write() argument must be bytes-like, not " ++ c.of v))) | .inr b => (optL (rawIn b) (fun t => (return t)) (fail badShape)) else fail (typeX (cs "write() argument must be bytes-like, not " ++ kindName v)))
def AslBytes (c : Kinds) (v : V) (w : World) (s : S) (y : R T) : Prop := (kindName v = cs "bytes" → y = (.ok ((rawIn v).getD []), s)) ∧ (¬(kindName v = cs "bytes") → (∀ t, (rawIn v) = some t → y = (.ok (t), s)) ∧ ((rawIn v) = none → (isObj v = true → Caught (fun z' : R V => On (w.ask "memoryview" [v] s []) z' fun m s => On (w.ask "bytes" [m] s []) z' fun b s => z' = (.ok (b), s)) ["TypeError"] y (fun _e s => y = (.error (typeX (cs "write() argument must be bytes-like, not " ++ c.of v)), s)) (fun b s => (∀ t, (rawIn b) = some t → y = (.ok (t), s)) ∧ ((rawIn b) = none → y = (.error badShape, s)))) ∧ (¬(isObj v = true) → y = (.error (typeX (cs "write() argument must be bytes-like, not " ++ kindName v)), s))))
theorem aslBytes_iff {c v w s y} : AslBytes c v w s y ↔ Gives (aslBytes c v) w s y := by
  unfold AslBytes aslBytes; exact gives_if (gives_pure) (optL_iff (fun _ => gives_pure) (gives_if (caught_iff (fun _ => step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => gives_pure) (fun _ _ => gives_raise) (fun _ _ => optL_iff (fun _ => gives_pure) (gives_raise))) (gives_raise)))
/-- LogStream.write(self, b) (:50-66), where c tells the types of objects -/
def aslPut (c : Kinds) (a : V × V) : L V := do let t ← aslBytes c a.2; let _ ← whenL (decide (t ≠ [])) (do let f ← rd a.1 "log_write"; let n ← rd a.1 "level"; let _ ← app f [n, rawV "bytes" (aslNul t)] []; return ()); return .int t.length
def AslPut (c : Kinds) (a : V × V) (w : World) (s : S) (y : R V) : Prop := Behind (AslBytes c a.2 w s) y fun t s => Behind (WhenL (decide (t ≠ [])) (fun s z' => ReadP a.1 "log_write" w s z' fun f s => ReadP a.1 "level" w s z' fun n s => Called f [n, rawV "bytes" (aslNul t)] [] w s z' fun _ s => z' = (.ok (()), s)) s) y fun _ s => y = (.ok (.int t.length), s)
theorem aslPut_iff {c a w s y} : AslPut c a w s y ↔ Gives (aslPut c a) w s y := by
  unfold AslPut aslPut; exact behind_iff (fun _ => aslBytes_iff) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => called_iff h) fun _ _ => gives_pure) fun _ _ => gives_pure

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio


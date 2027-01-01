import PyLean.TextLibs.Aio.UnixWrite
import PyLean.TextLibs.Aio.SelServe

/-! Lib/asyncio/sslproto.py, CPython 3.15.2: the two functions of the module and _SSLProtocolTransport (:47-260), with the laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- _create_transport_context(server_side, server_hostname) (:47-58) -/
def ztContext (a : V × V) : L V := do let b ← lift (truthM a.1); if b = true then fail (valueE "Server side SSL needs a valid SSLContext") else do let c ← fn "ssl.create_default_context" [] []; let b ← lift (truthM a.2); let _ ← whenL (!b) (do let _ ← sets c "check_hostname" (.bool false); return ()); return c
def ZtContext (a : V × V) (w : World) (s : S) (y : R V) : Prop := Truth a.1 w s y fun b s => (b = true → y = (.error (valueE "Server side SSL needs a valid SSLContext"), s)) ∧ (¬b = true → On (w.ask "ssl.create_default_context" [] s []) y fun c s => Truth a.2 w s y fun b s => Behind (WhenL (!b) (fun s z' => Put c "check_hostname" (.bool false) w s z' fun s => z' = (.ok (()), s)) s) y fun _ s => y = (.ok (c), s))
theorem ztContext_iff {a w s y} : ZtContext a w s y ↔ Gives (ztContext a) w s y := by
  unfold ZtContext ztContext; exact step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_raise) (step_iff (fun _ h => on_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => behind_iff (fun _ => whenL_iff fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure) fun _ _ => gives_pure)
/-- The ValueError, with the repr of both (:76-77) -/
def ztRefuse (h l : V) : L V := do let t ← lift (repA h); let u ← lift (repA l); fail (builtinX "ValueError" [] (cs "high (" ++ (t ++ (cs ") must be >= low (" ++ (u ++ cs ") must be >= 0")))))
def ZtRefuse (h l : V) (w : World) (s : S) (y : R V) : Prop := RepW w y .whole h s fun t s => RepW w y .whole l s fun u s => y = (.error (builtinX "ValueError" [] (cs "high (" ++ (t ++ (cs ") must be >= low (" ++ (u ++ cs ") must be >= 0"))))), s)
theorem ztRefuse_iff {h l w s y} : ZtRefuse h l w s y ↔ Gives (ztRefuse h l) w s y := by
  unfold ZtRefuse ztRefuse; exact step_iff (fun _ h => repW_iff h) fun _ _ => step_iff (fun _ h => repW_iff h) fun _ _ => gives_raise
/-- `lo >= 0` in `if not hi >= lo >= 0: raise ...`, and the pair -/
def ztZero (h l : V) : L V := do let b ← lift (geM l (.int 0)); let b ← lift (truthM b); if b = true then return V.list [h, l] else ztRefuse h l
def ZtZero (h l : V) (w : World) (s : S) (y : R V) : Prop := GeM l (.int 0) w s y fun b s => Truth b w s y fun b s => (b = true → y = (.ok (V.list [h, l]), s)) ∧ (¬b = true → ZtRefuse h l w s y)
theorem ztZero_iff {h l w s y} : ZtZero h l w s y ↔ Gives (ztZero h l) w s y := by
  unfold ZtZero ztZero; exact step_iff (fun _ h => geM_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (ztRefuse_iff)
/-- `if not hi >= lo >= 0: raise ...`, and the pair (:75-79) -/
def ztEnd (h l : V) : L V := do let b ← lift (geM h l); let b ← lift (truthM b); if b = true then ztZero h l else ztRefuse h l
def ZtEnd (h l : V) (w : World) (s : S) (y : R V) : Prop := GeM h l w s y fun b s => Truth b w s y fun b s => (b = true → ZtZero h l w s y) ∧ (¬b = true → ZtRefuse h l w s y)
theorem ztEnd_iff {h l w s y} : ZtEnd h l w s y ↔ Gives (ztEnd h l) w s y := by
  unfold ZtEnd ztEnd; exact step_iff (fun _ h => geM_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (ztZero_iff) (ztRefuse_iff)
/-- The same for an h that is 4 * l -/
def ztFour (h l : V) : L V := do let b ← lift (geFour h l); let b ← lift (truthM b); if b = true then ztZero h l else ztRefuse h l
def ZtFour (h l : V) (w : World) (s : S) (y : R V) : Prop := GeFour h l w s y fun b s => Truth b w s y fun b s => (b = true → ZtZero h l w s y) ∧ (¬b = true → ZtRefuse h l w s y)
theorem ztFour_iff {h l w s y} : ZtFour h l w s y ↔ Gives (ztFour h l) w s y := by
  unfold ZtFour ztFour; exact step_iff (fun _ h => geFour_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (ztZero_iff) (ztRefuse_iff)
/-- `if low is None: lo = hi // 4`, and what follows (:70-79) -/
def ztLow (h l : V) : L V := do if l = .none then do let l ← lift (quarterM h); ztEnd h l else ztEnd h l
def ZtLow (h l : V) (w : World) (s : S) (y : R V) : Prop := (l = .none → Quarter h w s y fun l s => ZtEnd h l w s y) ∧ (¬l = .none → ZtEnd h l w s y)
theorem ztLow_iff {h l w s y} : ZtLow h l w s y ↔ Gives (ztLow h l) w s y := by
  unfold ZtLow ztLow; exact gives_if (step_iff (fun _ h => quarter_iff h) fun _ _ => ztEnd_iff) (ztEnd_iff)
/-- The arguments of add_flowcontrol_defaults(high, low, kb); the functions of the module give 512 or 256 for kb. -/
structure FlowBy where
  high : V
  low : V
  kb : Int
/-- add_flowcontrol_defaults(high, low, kb) (:61-79) -/
def ztFlow (a : FlowBy) : L V := do if a.high = .none then do if a.low = .none then ztLow (.int (a.kb * 1024)) a.low else do let h ← lift (fourM a.low); ztFour h a.low else ztLow a.high a.low
def ZtFlow (a : FlowBy) (w : World) (s : S) (y : R V) : Prop := (a.high = .none → (a.low = .none → ZtLow (.int (a.kb * 1024)) a.low w s y) ∧ (¬a.low = .none → Four a.low w s y fun h s => ZtFour h a.low w s y)) ∧ (¬a.high = .none → ZtLow a.high a.low w s y)
theorem ztFlow_iff {a w s y} : ZtFlow a w s y ↔ Gives (ztFlow a) w s y := by
  unfold ZtFlow ztFlow; exact gives_if (gives_if (ztLow_iff) (step_iff (fun _ h => four_iff h) fun _ _ => ztFour_iff)) (ztLow_iff)
/-! ### _SSLProtocolTransport -/
/-- __init__(loop, ssl_protocol) (:88-91) -/
def ztInit (a : V × V × V) : L V := do let _ ← sets a.1 "_loop" a.2.1; let _ ← sets a.1 "_ssl_protocol" a.2.2; let _ ← sets a.1 "_closed" (.bool false); return .none
def ZtInit (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := Put a.1 "_loop" a.2.1 w s y fun s => Put a.1 "_ssl_protocol" a.2.2 w s y fun s => Put a.1 "_closed" (.bool false) w s y fun s => y = (.ok (.none), s)
theorem ztInit_iff {a w s y} : ZtInit a w s y ↔ Gives (ztInit a) w s y := by
  unfold ZtInit ztInit; exact step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure
/-- `self._ssl_protocol.n(*l)`, and its answer -/
def ztAsk (n : String) (o : V) (l : List V) : L V := do let p ← rd o "_ssl_protocol"; me p n l [] >>= fun v => return v
def ZtAsk (n : String) (o : V) (l : List V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_ssl_protocol" w s y fun p s => MethK p n l [] w s y fun v s => y = (.ok (v), s)
theorem ztAsk_iff {n o l w s y} : ZtAsk n o l w s y ↔ Gives (ztAsk n o l) w s y := by
  unfold ZtAsk ztAsk; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- `self._ssl_protocol.n(*l)`, and None -/
def ztTell (n : String) (o : V) (l : List V) : L V := do let p ← rd o "_ssl_protocol"; let _ ← me p n l []; return .none
def ZtTell (n : String) (o : V) (l : List V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_ssl_protocol" w s y fun p s => MethK p n l [] w s y fun _ s => y = (.ok (.none), s)
theorem ztTell_iff {n o l w s y} : ZtTell n o l w s y ↔ Gives (ztTell n o l) w s y := by
  unfold ZtTell ztTell; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- `return self._ssl_protocol.n` -/
def ztField (n : String) (o : V) : L V := do let p ← rd o "_ssl_protocol"; rd p n >>= fun v => return v
def ZtField (n : String) (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_ssl_protocol" w s y fun p s => ReadP p n w s y fun v s => y = (.ok (v), s)
theorem ztField_iff {n o w s y} : ZtField n o w s y ↔ Gives (ztField n o) w s y := by
  unfold ZtField ztField; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => gives_pure
/-- get_extra_info(name, default=None) (:93-95) -/
def ztExtra (a : V × V × Option V) : L V := do let d := dflt a.2.2 .none; ztAsk "_get_extra_info" a.1 [a.2.1, d]
def ZtExtra (a : V × V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ d, Arg a.2.2 .none d → ZtAsk "_get_extra_info" a.1 [a.2.1, d] w s y
theorem ztExtra_iff {a w s y} : ZtExtra a w s y ↔ Gives (ztExtra a) w s y := by
  unfold ZtExtra ztExtra; exact (one_iff fun _ => arg_iff).trans (ztAsk_iff)
/-- set_protocol(protocol) (:97-98) -/
def ztSetProto (a : V × V) : L V := ztTell "_set_app_protocol" a.1 [a.2]
def ZtSetProto (a : V × V) (w : World) (s : S) (y : R V) : Prop := ZtTell "_set_app_protocol" a.1 [a.2] w s y
theorem ztSetProto_iff {a w s y} : ZtSetProto a w s y ↔ Gives (ztSetProto a) w s y := by
  unfold ZtSetProto ztSetProto; exact ztTell_iff
/-- is_closing() (:103-104), the value of an `or` -/
def ztClosing (o : V) : L V := do let c ← rd o "_closed"; let b ← lift (truthM c); if b = true then return c else ztAsk "_is_transport_closing" o []
def ZtClosing (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_closed" w s y fun c s => Truth c w s y fun b s => (b = true → y = (.ok (c), s)) ∧ (¬b = true → ZtAsk "_is_transport_closing" o [] w s y)
theorem ztClosing_iff {o w s y} : ZtClosing o w s y ↔ Gives (ztClosing o) w s y := by
  unfold ZtClosing ztClosing; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (gives_pure) (ztAsk_iff)
/-- close() (:106-118) -/
def ztClose (o : V) : L V := do let c ← flagL o "_closed"; if c = true then do let _ ← sets o "_ssl_protocol" .none; return .none else do let _ ← sets o "_closed" (.bool true); ztTell "_start_shutdown" o []
def ZtClose (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (FlagL o "_closed" w s) y fun c s => (c = true → Put o "_ssl_protocol" .none w s y fun s => y = (.ok (.none), s)) ∧ (¬c = true → Put o "_closed" (.bool true) w s y fun s => ZtTell "_start_shutdown" o [] w s y)
theorem ztClose_iff {o w s y} : ZtClose o w s y ↔ Gives (ztClose o) w s y := by
  unfold ZtClose ztClose; exact behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (step_iff (fun _ h => put_iff h) fun _ _ => gives_pure) (step_iff (fun _ h => put_iff h) fun _ _ => ztTell_iff)
/-- __del__(_warnings=warnings) (:120-125); the default is the module. -/
def ztDel (a : V × Option V) : L V := do let c ← flagL a.1 "_closed"; if c = true then return .none else do let _ ← sets a.1 "_closed" (.bool true); optL a.2 (fun g => (do let _ ← me g "warn" [st "unclosed transport <asyncio._SSLProtocolTransport object>", cls "ResourceWarning"] []; return .none)) (do let _ ← fn "warnings.warn" [st "unclosed transport <asyncio._SSLProtocolTransport object>", cls "ResourceWarning"] []; return .none)
def ZtDel (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := Behind (FlagL a.1 "_closed" w s) y fun c s => (c = true → y = (.ok (.none), s)) ∧ (¬c = true → Put a.1 "_closed" (.bool true) w s y fun s => (∀ g, a.2 = some g → MethK g "warn" [st "unclosed transport <asyncio._SSLProtocolTransport object>", cls "ResourceWarning"] [] w s y fun _ s => y = (.ok (.none), s)) ∧ (a.2 = none → On (w.ask "warnings.warn" [st "unclosed transport <asyncio._SSLProtocolTransport object>", cls "ResourceWarning"] s []) y fun _ s => y = (.ok (.none), s)))
theorem ztDel_iff {a w s y} : ZtDel a w s y ↔ Gives (ztDel a) w s y := by
  unfold ZtDel ztDel; exact behind_iff (fun _ => flagL_iff) fun _ _ => gives_if (gives_pure) (step_iff (fun _ h => put_iff h) fun _ _ => optL_iff (fun _ => step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure) (step_iff (fun _ h => on_iff h) fun _ _ => gives_pure))
/-- is_reading() (:127-128) -/
def ztReading (o : V) : L V := do let p ← rd o "_ssl_protocol"; let b ← flagL p "_app_reading_paused"; return .bool !b
def ZtReading (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_ssl_protocol" w s y fun p s => Behind (FlagL p "_app_reading_paused" w s) y fun b s => y = (.ok (.bool !b), s)
theorem ztReading_iff {o w s y} : ZtReading o w s y ↔ Gives (ztReading o) w s y := by
  unfold ZtReading ztReading; exact step_iff (fun _ h => readP_iff h) fun _ _ => behind_iff (fun _ => flagL_iff) fun _ _ => gives_pure
/-- pause_reading() (:130-136) -/
def ztPause (o : V) : L V := ztTell "_pause_reading" o []
def ZtPause (o : V) (w : World) (s : S) (y : R V) : Prop := ZtTell "_pause_reading" o [] w s y
theorem ztPause_iff {o w s y} : ZtPause o w s y ↔ Gives (ztPause o) w s y := by
  unfold ZtPause ztPause; exact ztTell_iff
/-- resume_reading() (:138-144) -/
def ztResume (o : V) : L V := ztTell "_resume_reading" o []
def ZtResume (o : V) (w : World) (s : S) (y : R V) : Prop := ZtTell "_resume_reading" o [] w s y
theorem ztResume_iff {o w s y} : ZtResume o w s y ↔ Gives (ztResume o) w s y := by
  unfold ZtResume ztResume; exact ztTell_iff
/-- `self._ssl_protocol.n(high, low)`, and then `self._ssl_protocol.m()`; both are None when they are left out. -/
def ztLimits (n m : String) (a : V × Option V × Option V) : L V := do let h := dflt a.2.1 .none; let l := dflt a.2.2 .none; let _ ← ztAsk n a.1 [h, l]; ztTell m a.1 []
def ZtLimits (n m : String) (a : V × Option V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ h, Arg a.2.1 .none h → ∀ l, Arg a.2.2 .none l → Behind (ZtAsk n a.1 [h, l] w s) y fun _ s => ZtTell m a.1 [] w s y
theorem ztLimits_iff {n m a w s y} : ZtLimits n m a w s y ↔ Gives (ztLimits n m a) w s y := by
  unfold ZtLimits ztLimits; exact (one_iff fun _ => arg_iff).trans ((one_iff fun _ => arg_iff).trans (behind_iff (fun _ => ztAsk_iff) fun _ _ => ztTell_iff))
/-- `(self._ssl_protocol.n, self._ssl_protocol.m)` -/
def ztPair (n m : String) (o : V) : L V := do let p ← rd o "_ssl_protocol"; let a ← rd p n; let p ← rd o "_ssl_protocol"; let b ← rd p m; return V.list [a, b]
def ZtPair (n m : String) (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_ssl_protocol" w s y fun p s => ReadP p n w s y fun a s => ReadP o "_ssl_protocol" w s y fun p s => ReadP p m w s y fun b s => y = (.ok (V.list [a, b]), s)
theorem ztPair_iff {n m o w s y} : ZtPair n m o w s y ↔ Gives (ztPair n m o) w s y := by
  unfold ZtPair ztPair; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => gives_pure
/-- get_write_buffer_size(), get_read_buffer_size() (:172-174, :202-204) -/
def ztSize (n : String) (o : V) : L V := ztAsk n o []
def ZtSize (n : String) (o : V) (w : World) (s : S) (y : R V) : Prop := ZtAsk n o [] w s y
theorem ztSize_iff {n o w s y} : ZtSize n o w s y ↔ Gives (ztSize n o) w s y := by
  unfold ZtSize ztSize; exact ztAsk_iff
/-- data, and the name of its class when it is an object -/
structure ZtDataBy where
  self : V
  data : V
  kind : T
/-- write(data) (:211-222) -/
def ztWrite (a : ZtDataBy) : L V := do let b ← askF "isinstance" [a.data,bytesLike] []; if b = true then do let b ← lift (truthM a.data); if b = true then ztTell "_write_appdata" a.self [V.list [a.data]] else return .none else fail (typeX (cs "data: expecting a bytes-like instance, got " ++ typeBy (fun _ => a.kind) a.data))
def ZtWrite (a : ZtDataBy) (w : World) (s : S) (y : R V) : Prop := Behind (AskF "isinstance" [a.data,bytesLike] [] w s) y fun b s => (b = true → Truth a.data w s y fun b s => (b = true → ZtTell "_write_appdata" a.self [V.list [a.data]] w s y) ∧ (¬b = true → y = (.ok (.none), s))) ∧ (¬b = true → y = (.error (typeX (cs "data: expecting a bytes-like instance, got " ++ typeBy (fun _ => a.kind) a.data)), s))
theorem ztWrite_iff {a w s y} : ZtWrite a w s y ↔ Gives (ztWrite a) w s y := by
  unfold ZtWrite ztWrite; exact behind_iff (fun _ => askF_iff) fun _ _ => gives_if (step_iff (fun _ h => truth_iff h) fun _ _ => gives_if (ztTell_iff) (gives_pure)) (gives_raise)
/-- writelines(list_of_data) (:224-230) -/
def ztLines (a : V × V) : L V := ztTell "_write_appdata" a.1 [a.2]
def ZtLines (a : V × V) (w : World) (s : S) (y : R V) : Prop := ZtTell "_write_appdata" a.1 [a.2] w s y
theorem ztLines_iff {a w s y} : ZtLines a w s y ↔ Gives (ztLines a) w s y := by
  unfold ZtLines ztLines; exact ztTell_iff
/-- write_eof() (:232-237), a body that only raises -/
def ztEof (_o : V) : L V := fail notImplX
def ZtEof (_o : V) (_ : World) (s : S) (y : R V) : Prop := y = (.error notImplX, s)
theorem ztEof_iff {_o w s y} : ZtEof _o w s y ↔ Gives (ztEof _o) w s y := by
  unfold ZtEof ztEof; exact gives_raise
/-- can_write_eof() (:239-241), a constant -/
def ztCanEof (_o : V) : L V := return .bool false
def ZtCanEof (_o : V) (_ : World) (s : S) (y : R V) : Prop := y = (.ok (.bool false), s)
theorem ztCanEof_iff {_o w s y} : ZtCanEof _o w s y ↔ Gives (ztCanEof _o) w s y := by
  unfold ZtCanEof ztCanEof; exact gives_pure
/-- abort() (:243-250) -/
def ztAbort (o : V) : L V := do let _ ← me o "_force_close" [.none] []; return .none
def ZtAbort (o : V) (w : World) (s : S) (y : R V) : Prop := MethK o "_force_close" [.none] [] w s y fun _ s => y = (.ok (.none), s)
theorem ztAbort_iff {o w s y} : ZtAbort o w s y ↔ Gives (ztAbort o) w s y := by
  unfold ZtAbort ztAbort; exact step_iff (fun _ h => methK_iff' h) fun _ _ => gives_pure
/-- _force_close(exc) (:252-255) -/
def ztForce (a : V × V) : L V := do let _ ← sets a.1 "_closed" (.bool true); let p ← rd a.1 "_ssl_protocol"; if p = .none then return .none else ztTell "_abort" a.1 [a.2]
def ZtForce (a : V × V) (w : World) (s : S) (y : R V) : Prop := Put a.1 "_closed" (.bool true) w s y fun s => ReadP a.1 "_ssl_protocol" w s y fun p s => (p = .none → y = (.ok (.none), s)) ∧ (¬p = .none → ZtTell "_abort" a.1 [a.2] w s y)
theorem ztForce_iff {a w s y} : ZtForce a w s y ↔ Gives (ztForce a) w s y := by
  unfold ZtForce ztForce; exact step_iff (fun _ h => put_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => gives_if (gives_pure) (ztTell_iff)
/-- _test__append_write_backlog(data) (:257-260) -/
def ztBacklog (a : V × V) : L V := do let p ← rd a.1 "_ssl_protocol"; let q ← rd p "_write_backlog"; let _ ← me q "append" [a.2] []; let p ← rd a.1 "_ssl_protocol"; let n ← rd p "_write_buffer_size"; let k ← lift (lenZ a.2); let n ← lift (plusM "+=" n (.int k)); let _ ← sets p "_write_buffer_size" n; return .none
def ZtBacklog (a : V × V) (w : World) (s : S) (y : R V) : Prop := ReadP a.1 "_ssl_protocol" w s y fun p s => ReadP p "_write_backlog" w s y fun q s => MethK q "append" [a.2] [] w s y fun _ s => ReadP a.1 "_ssl_protocol" w s y fun p s => ReadP p "_write_buffer_size" w s y fun n s => LenZ a.2 w s y fun k s => PlusAt "+=" n (.int k) w s y fun n s => Put p "_write_buffer_size" n w s y fun s => y = (.ok (.none), s)
theorem ztBacklog_iff {a w s y} : ZtBacklog a w s y ↔ Gives (ztBacklog a) w s y := by
  unfold ZtBacklog ztBacklog; exact step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => methK_iff' h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => lenZ_iff h) fun _ _ => step_iff (fun _ h => plusAt_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => gives_pure
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio


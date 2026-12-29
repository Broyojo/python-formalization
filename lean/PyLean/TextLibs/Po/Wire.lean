import PyLean.TextLibs.Po.Base

/-! Lib/poplib.py: the connection, the exchange of lines and the commands of POP3 (:98-427) and POP3_SSL (:444-462), in the frame of Pdb/Out.lean -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Po

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs

/-! ### __init__ (:98-107) and _create_socket (:109-112) -/
/-- socket._GLOBAL_DEFAULT_TIMEOUT, an object that is true -/
def anyTime : V := cls "_GLOBAL_DEFAULT_TIMEOUT"
def popInit (host port timeout : V) : M V := do
  set "self.host" host
  set "self.port" port
  set "self._tls_established" (.bool false)
  let _ ← call "sys.audit" [st "poplib.connect", cls "self", host, port]
  set "self.sock" (← call "self._create_socket" [timeout])
  set "self.file" (← method "makefile" (← pop "sock") [st "rb"])
  set "self._debugging" (.int 0)
  set "self.welcome" (← call "self._getresp")
  return .none
def PopInitAt (host port timeout : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "sys.audit" [st "poplib.connect", cls "self", host, port] (s.put [(cs "self.host", host), (cs "self.port", port), (cs "self._tls_established", .bool false)])) y fun _ s =>
  On (w.ask "self._create_socket" [timeout] s) y fun k s => ∀ s1, s1 = s.put [(cs "self.sock", k)] → Pop s1 "sock" y fun k => Got (Method "makefile" k [st "rb"] [] w s1) y fun f s =>
  On (w.ask "self._getresp" [] (s.put [(cs "self.file", f), (cs "self._debugging", .int 0)])) y fun r s => y = (.ok .none, s.put [(cs "self.welcome", r)])
theorem popInit_iff {h p t w s y} : PopInitAt h p t w s y ↔ y = popInit h p t w s := by
  unfold popInit PopInitAt; simp only [bind_run, set_run, then_ok, forall_eq, put_put, List.cons_append, List.nil_append]
  exact on_iff fun _ _ => on_iff fun _ _ => pop_iff fun _ => got_iff (fun _ => method_iff) fun _ _ => on_iff fun _ _ => Iff.rfl
def popSocket (timeout : V) : M V := do
  let _ ← goodTimeout timeout
  let h ← pop "host"
  let p ← pop "port"
  call "socket.create_connection" [Dt.tupleV [h, p], timeout]
def PopSocketAt (timeout : V) (w : World) (s : S) (y : R V) : Prop := Got (GoodTimeout timeout w s) y fun _ s => Pop s "host" y fun h => Pop s "port" y fun p => y = w.ask "socket.create_connection" [Dt.tupleV [h, p], timeout] s
theorem popSocket_iff {t w s y} : PopSocketAt t w s y ↔ y = popSocket t w s := by unfold popSocket; simp only [bind_run]; exact got_iff (fun _ => goodTimeout_iff) fun _ _ => pop_iff fun _ => pop_iff fun _ => Iff.rfl

/-! ### _putline (:114-117) and _putcmd (:122-127) -/
def putLine (line : V) : M V := do
  let _ ← loud2 "*put*" line
  let _ ← call "sys.audit" [st "poplib.putline", cls "self", line]
  let f ← method ".sendall" (← pop "sock") []
  let _ ← callK f [← addM line (bytesV [13, 10])] []
  return .none
/-- The method is looked up before the line gets its end. -/
def PutLineAt (line : V) (w : World) (s : S) (y : R V) : Prop := Got (Loud2 "*put*" line w s) y fun _ s => On (w.ask "sys.audit" [st "poplib.putline", cls "self", line] s) y fun _ s => Pop s "sock" y fun k => Got (Method ".sendall" k [] [] w s) y fun f s =>
  Got (AddAt line (bytesV [13, 10]) w s) y fun l s => Got (CallK f [l] [] w s) y fun _ s => y = (.ok .none, s)
theorem putLine_iff {l w s y} : PutLineAt l w s y ↔ y = putLine l w s := by
  unfold putLine; simp only [bind_run]; exact got_iff (fun _ => loud2_iff) fun _ _ => on_iff fun _ _ => pop_iff fun _ => got_iff (fun _ => method_iff) fun _ _ => got_iff (fun _ => add_iff) fun _ _ => got_iff (fun _ => callK_iff) fun _ _ => Iff.rfl
def badEncoding (e : V) : X := typeX (cs "bytes() argument 'encoding' must be str, not " ++ (if e = .none then cs "None" else kindOf e))
def nullX : X := valueX "embedded null character"
/-- `bytes(v, self.encoding)`, where the encoding is that of the class, UTF-8, unless self has one of its own. The encoding is looked at first: it has to be a text that has UTF-8 bytes and no NUL. A text in another encoding than 'UTF-8' is asked. -/
def coded (v : V) : M V := do
  let e ← fun _ s => (.ok ((s.attrs (cs "self.encoding")).getD (st "UTF-8")), s)
  onSome (textOf e) (fun n => do
    let _ ← toUtf8 n
    if 0 ∈ n then raise nullX else
      onSome (textOf v) (fun t => if e = st "UTF-8" then toUtf8 t else call "bytes" [v, e]) (if known v = true then raise (typeX (cs "encoding without a string argument")) else call "bytes" [v, e]))
    (if known e = true then raise (badEncoding e) else call "bytes" [v, e])
def Coded (v : V) (w : World) (s : S) (y : R V) : Prop := ∀ e, e = (s.attrs (cs "self.encoding")).getD (st "UTF-8") → OnSome (textOf e)
  (fun n => Got (ToUtf8 n s) y fun _ s => (0 ∈ n → y = (.error nullX, s)) ∧ (¬0 ∈ n → OnSome (textOf v) (fun t => (e = st "UTF-8" → ToUtf8 t s y) ∧ (¬e = st "UTF-8" → y = w.ask "bytes" [v, e] s))
    ((known v = true → y = (.error (typeX (cs "encoding without a string argument")), s)) ∧ (¬known v = true → y = w.ask "bytes" [v, e] s))))
  ((known e = true → y = (.error (badEncoding e), s)) ∧ (¬known e = true → y = w.ask "bytes" [v, e] s))
theorem coded_iff {v w s y} : Coded v w s y ↔ y = coded v w s := by
  unfold Coded coded; rw [bind_run, then_ok]; simp only [forall_eq]
  refine onSome_iff (fun _ => ?_) (by rw [ite_run]; exact if_iff Iff.rfl Iff.rfl)
  rw [bind_run]; refine got_iff (fun _ => codedBy_iff) fun _ _ => ?_
  rw [ite_run]; refine if_iff Iff.rfl ?_
  exact onSome_iff (fun _ => by rw [ite_run]; exact if_iff codedBy_iff Iff.rfl) (by rw [ite_run]; exact if_iff Iff.rfl Iff.rfl)
def putCmd (line : V) : M V := do
  let _ ← loud1 "*cmd*" line
  let b ← coded line
  let t ← octets b
  if ∃ c ∈ t, c ≤ 31 ∨ c = 127 then raise (valueX "Control characters not allowed in commands") else do
    let _ ← call "self._putline" [b]
    return .none
/-- A line with a byte up to 0x1F, or 0x7F, is refused before anything is sent. -/
def PutCmdAt (line : V) (w : World) (s : S) (y : R V) : Prop := Got (Loud1 "*cmd*" line w s) y fun _ s => Got (Coded line w s) y fun b s => Octets b w s y fun t s =>
  ((∃ c ∈ t, c ≤ 31 ∨ c = 127) → y = (.error (valueX "Control characters not allowed in commands"), s)) ∧ (¬(∃ c ∈ t, c ≤ 31 ∨ c = 127) → On (w.ask "self._putline" [b] s) y fun _ s => y = (.ok .none, s))
theorem putCmd_iff {l w s y} : PutCmdAt l w s y ↔ y = putCmd l w s := by
  unfold putCmd; simp only [bind_run]; exact got_iff (fun _ => loud1_iff) fun _ _ => got_iff (fun _ => coded_iff) fun _ _ => octets_iff fun _ _ => by rw [ite_run]; exact if_iff Iff.rfl (by rw [bind_run]; exact on_iff fun _ _ => Iff.rfl)

/-! ### _getline (:134-149), _getresp (:155-160) and _getlongresp (:165-176) -/
/-- The line without its end, CR LF, or a CR at its front and one byte at its end, or one byte, and the length that it had -/
def cutEnd (line octs : V) : M V := do
  ifV (← eqRaw (← sliceOf line "[-2:]" fun l => l.drop (l.length - 2)) (bytesV [13, 10])) (do return Dt.tupleV [← sliceOf line "[:-2]" fun l => l.take (l.length - 2), octs]) (do
    ifV (← eqRaw (← sliceOf line "[:1]" (List.take 1)) (bytesV [13])) (do return Dt.tupleV [← sliceOf line "[1:-1]" fun l => (l.drop 1).dropLast, octs]) (do return Dt.tupleV [← sliceOf line "[:-1]" List.dropLast, octs]))
def CutEnd (line octs : V) (w : World) (s : S) (y : R V) : Prop := Got (SliceOf line "[-2:]" (fun l => l.drop (l.length - 2)) w s) y fun e s => Got (EqRaw e (bytesV [13, 10]) w s) y fun r s => IfV r w s y
  (fun s => Got (SliceOf line "[:-2]" (fun l => l.take (l.length - 2)) w s) y fun u s => y = (.ok (Dt.tupleV [u, octs]), s)) fun s =>
  Got (SliceOf line "[:1]" (List.take 1) w s) y fun e s => Got (EqRaw e (bytesV [13]) w s) y fun r s => IfV r w s y
  (fun s => Got (SliceOf line "[1:-1]" (fun l => (l.drop 1).dropLast) w s) y fun u s => y = (.ok (Dt.tupleV [u, octs]), s)) fun s => Got (SliceOf line "[:-1]" List.dropLast w s) y fun u s => y = (.ok (Dt.tupleV [u, octs]), s)
theorem cutEnd_iff {l o w s y} : CutEnd l o w s y ↔ y = cutEnd l o w s := by
  unfold cutEnd; simp only [bind_run]
  exact got_iff (fun _ => sliceOf_iff) fun _ _ => got_iff (fun _ => eqRaw_iff) fun _ _ => ifV_iff (fun _ => by rw [bind_run]; exact got_iff (fun _ => sliceOf_iff) fun _ _ => Iff.rfl) fun _ => by
    simp only [bind_run]; exact got_iff (fun _ => sliceOf_iff) fun _ _ => got_iff (fun _ => eqRaw_iff) fun _ _ => ifV_iff (fun _ => by rw [bind_run]; exact got_iff (fun _ => sliceOf_iff) fun _ _ => Iff.rfl) fun _ => by rw [bind_run]; exact got_iff (fun _ => sliceOf_iff) fun _ _ => Iff.rfl
def getLineP : M V := do
  let line ← method "readline" (← pop "file") [.int 2049]
  ifV (← cmpM .gt (← lenM line) (.int 2048)) (raise (protoX (cs "line too long"))) (do
    let _ ← loud2 "*get*" line
    ifV line (do cutEnd line (← lenM line)) (raise (protoX (cs "-ERR EOF"))))
def GetLineAt (w : World) (s : S) (y : R V) : Prop := Pop s "file" y fun f => Got (Method "readline" f [.int 2049] [] w s) y fun line s => Got (LenAt line w s) y fun n s => Got (CmpAt .gt n (.int 2048) w s) y fun r s => IfV r w s y
  (fun s => y = (.error (protoX (cs "line too long")), s)) fun s => Got (Loud2 "*get*" line w s) y fun _ s => IfV line w s y (fun s => Got (LenAt line w s) y fun n s => CutEnd line n w s y) fun s => y = (.error (protoX (cs "-ERR EOF")), s)
theorem getLineP_iff {w s y} : GetLineAt w s y ↔ y = getLineP w s := by
  unfold getLineP; simp only [bind_run]
  exact pop_iff fun _ => got_iff (fun _ => method_iff) fun _ _ => got_iff (fun _ => len_iff) fun _ _ => got_iff (fun _ => cmp_iff) fun _ _ => ifV_iff (fun _ => Iff.rfl) fun _ => by
    rw [bind_run]; exact got_iff (fun _ => loud2_iff) fun _ _ => ifV_iff (fun _ => by rw [bind_run]; exact got_iff (fun _ => len_iff) fun _ _ => cutEnd_iff) fun _ => Iff.rfl
def getResp : M V := do
  let (resp, _) ← unpack2 (← call "self._getline")
  let _ ← loud2 "*resp*" resp
  ifV (← startsB [43] resp) (return resp) (refused resp)
/-- A line that does not begin with + is the argument of error_proto. -/
def GetRespAt (w : World) (s : S) (y : R V) : Prop := On (w.ask "self._getline" [] s) y fun p s => Unpack2 p w s y fun resp _ s => Got (Loud2 "*resp*" resp w s) y fun _ s => Got (StartsB [43] resp w s) y fun r s => IfV r w s y
  (fun s => y = (.ok resp, s)) fun s => y = (.error (protoX []), s.put [(cs "the refusal", resp)])
theorem getResp_iff {w s y} : GetRespAt w s y ↔ y = getResp w s := by
  unfold getResp; rw [bind_run]; refine on_iff fun _ _ => ?_
  rw [bind_run]; refine unpack2_iff fun _ _ _ => ?_
  dsimp only; simp only [bind_run]; exact got_iff (fun _ => loud2_iff) fun _ _ => got_iff (fun _ => startsB_iff) fun _ _ => ifV_iff (fun _ => Iff.rfl) fun _ => Iff.rfl
/-- A line with two dots at its front loses the first one, and counts one byte less. -/
def undot (line o : V) : M (V × V) := do ifV (← startsB [46, 46] line) (do let o ← minus o 1; let l ← sliceOf line "[1:]" (List.drop 1); return (l, o)) (return (line, o))
def Undot (line o : V) (w : World) (s : S) (y : R (V × V)) : Prop := Got (StartsB [46, 46] line w s) y fun r s => IfV r w s y (fun s => Got (Minus o 1 w s) y fun o s => Got (SliceOf line "[1:]" (List.drop 1) w s) y fun l s => y = (.ok (l, o), s)) fun s => y = (.ok (line, o), s)
theorem undot_iff {l o w s y} : Undot l o w s y ↔ y = undot l o w s := by
  unfold undot; rw [bind_run]; exact got_iff (fun _ => startsB_iff) fun _ _ => ifV_iff (fun _ => by simp only [bind_run]; exact got_iff (fun _ => minus_iff) fun _ _ => got_iff (fun _ => sliceOf_iff) fun _ _ => Iff.rfl) fun _ => Iff.rfl
def longLoop (resp : V) : Nat → V → V → List V → V → M V
  | 0, _, _, _, _ => raise fuelX
  | n + 1, line, o, l, octs => do ifV (← neRaw line [46]) (do
      let p ← undot line o
      let octs ← addM octs p.2
      let q ← unpack2 (← call "self._getline")
      longLoop resp n q.1 q.2 (l ++ [p.1]) octs) (return Dt.tupleV [resp, V.list l, octs])
/-- Up to the line that is one dot, each line goes to the list and its length to the sum. -/
def LongLoop (resp : V) (w : World) (y : R V) : Nat → V → V → List V → V → S → Prop
  | 0, _, _, _, _, s => y = (.error fuelX, s)
  | n + 1, line, o, l, octs, s => Got (NeRaw line [46] w s) y fun r s => IfV r w s y (fun s => Got (Undot line o w s) y fun p s => Got (AddAt octs p.2 w s) y fun octs s =>
      On (w.ask "self._getline" [] s) y fun q s => Unpack2 q w s y fun line o s => LongLoop resp w y n line o (l ++ [p.1]) octs s) fun s => y = (.ok (Dt.tupleV [resp, V.list l, octs]), s)
theorem longLoop_iff {r w y} : ∀ n line o l k s, LongLoop r w y n line o l k s ↔ y = longLoop r n line o l k w s
  | 0, _, _, _, _, _ => Iff.rfl
  | n + 1, line, o, l, k, s => by
    unfold LongLoop longLoop; rw [bind_run]; refine got_iff (fun _ => neRaw_iff) fun _ _ => ifV_iff (fun _ => ?_) fun _ => Iff.rfl
    simp only [bind_run]; exact got_iff (fun _ => undot_iff) fun _ _ => got_iff (fun _ => add_iff) fun _ _ => on_iff fun _ _ => unpack2_iff fun _ _ _ => longLoop_iff n _ _ _ _ _
theorem longLoop_le (r : V) : ∀ n line o l k, Le (longLoop r n line o l k) (longLoop r (n + 1) line o l k)
  | 0, _, _, _, _ => le_none _
  | n + 1, _, _, _, _ => le_bind (le_refl _) fun _ => le_ifV (le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => longLoop_le r n _ _ _ _) (le_refl _)
def getLong (n : Nat) : M V := do
  let resp ← call "self._getresp"
  let q ← unpack2 (← call "self._getline")
  longLoop resp n q.1 q.2 [] (.int 0)
def GetLongAt (n : Nat) (w : World) (s : S) (y : R V) : Prop := On (w.ask "self._getresp" [] s) y fun resp s => On (w.ask "self._getline" [] s) y fun q s => Unpack2 q w s y fun line o s => LongLoop resp w y n line o [] (.int 0) s
theorem getLong_iff {n w s y} : GetLongAt n w s y ↔ y = getLong n w s := by unfold getLong; simp only [bind_run]; exact on_iff fun _ _ => on_iff fun _ _ => unpack2_iff fun _ _ _ => longLoop_iff _ _ _ _ _ _
theorem getLong_settled : Settled getLong := settled fun n => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => longLoop_le _ n _ _ _ _

/-! ### _shortcmd, _longcmd, getwelcome, set_debuglevel (:181-200) -/
def thenAsk (f : String) (line : V) : M V := do let _ ← call "self._putcmd" [line]; call f
/-- The line is sent, and the answer is that of one more method of self. -/
def ThenAsk (f : String) (line : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "self._putcmd" [line] s) y fun _ s => y = w.ask f [] s
theorem thenAsk_iff {f l w s y} : ThenAsk f l w s y ↔ y = thenAsk f l w s := by unfold thenAsk; rw [bind_run]; exact on_iff fun _ _ => Iff.rfl
def shortCmd (line : V) : M V := thenAsk "self._getresp" line
def longCmd (line : V) : M V := thenAsk "self._getlongresp" line
def getWelcome : M V := pop "welcome"
def GetWelcomeAt (_ : World) (s : S) (y : R V) : Prop := Pop s "welcome" y fun v => y = (.ok v, s)
theorem getWelcome_iff {w s y} : GetWelcomeAt w s y ↔ y = getWelcome w s := pop_self
def setDebug (level : V) : M V := do set "self._debugging" level; return .none
def SetDebugAt (level : V) (_ : World) (s : S) (y : R V) : Prop := y = (.ok .none, s.put [(cs "self._debugging", level)])

/-! ### The commands (:205-294, :324-376) -/
/-- `self.f(lead % v)`: a tuple as v is taken apart by the %. -/
def withOne (f lead : String) (v : V) : M V := do call f [.str (cs lead ++ (← pctOne strN v))]
def WithOne (f lead : String) (v : V) (w : World) (s : S) (y : R V) : Prop := PctOne (fun v K => StrN v w s y K) v s y fun t s => y = w.ask f [.str (cs lead ++ t)] s
theorem withOne_iff {f l v w s y} : WithOne f l v w s y ↔ y = withOne f l v w s := by unfold withOne; rw [bind_run]; exact pctOne_iff (w := w) (f := strN) (F := fun v K => StrN v w s y K) (fun _ _ _ h => strN_iff h) fun _ _ => Iff.rfl
/-- `self.f(lead % (a, b))` -/
def withTwo (f lead : String) (a b : V) : M V := do let t ← strN a; let u ← strN b; call f [.str (cs lead ++ (t ++ (32 :: u)))]
def WithTwo (f lead : String) (a b : V) (w : World) (s : S) (y : R V) : Prop := StrN a w s y fun t s => StrN b w s y fun u s => y = w.ask f [.str (cs lead ++ (t ++ (cs " " ++ u)))] s
theorem withTwo_iff {f l a b w s y} : WithTwo f l a b w s y ↔ y = withTwo f l a b w s := by unfold withTwo; simp only [bind_run]; exact strN_iff fun _ _ => strN_iff fun _ _ => Iff.rfl
/-- With a number of a message one line comes, without one a list. -/
def listing (name : String) (which : V) : M V := if which = .none then call "self._longcmd" [st name] else withOne "self._shortcmd" (name ++ " ") which
def Listing (name : String) (which : V) (w : World) (s : S) (y : R V) : Prop := (which = .none → y = w.ask "self._longcmd" [st name] s) ∧ (¬which = .none → WithOne "self._shortcmd" (name ++ " ") which w s y)
theorem listing_iff {n v w s y} : Listing n v w s y ↔ y = listing n v w s := by unfold listing; rw [ite_run]; exact if_iff Iff.rfl withOne_iff
def plainShort (name : String) : M V := call "self._shortcmd" [st name]
def PlainShort (name : String) (w : World) (s : S) (y : R V) : Prop := y = w.ask "self._shortcmd" [st name] s
def twoInts (rets : V) : M V := do let a ← intV (← nth 1 rets); let b ← intV (← nth 2 rets); return Dt.tupleV [a, b]
def TwoInts (rets : V) (w : World) (s : S) (y : R V) : Prop := Got (Nth 1 rets w s) y fun a s => Got (IntV a w s) y fun a s => Got (Nth 2 rets w s) y fun b s => Got (IntV b w s) y fun b s => y = (.ok (Dt.tupleV [a, b]), s)
theorem twoInts_iff {r w s y} : TwoInts r w s y ↔ y = twoInts r w s := by unfold twoInts; simp only [bind_run]; exact got_iff (fun _ => nth_iff) fun _ _ => got_iff (fun _ => intV_iff) fun _ _ => got_iff (fun _ => nth_iff) fun _ _ => got_iff (fun _ => intV_iff) fun _ _ => Iff.rfl
def stat : M V := do
  let rets ← splitV (← call "self._shortcmd" [st "STAT"])
  let _ ← loud1 "*stat*" rets
  ifV (← cmpM .lt (← lenM rets) (.int 3)) (raise (protoX (cs "Invalid STAT response format"))) (tryX (twoInts rets) ["ValueError"] fun _ => raise (protoX (cs "Invalid STAT response data: non-numeric values")))
/-- The second and the third word of the answer as ints; fewer than three words, and words that are no numbers, are errors. -/
def StatAt (w : World) (s : S) (y : R V) : Prop := On (w.ask "self._shortcmd" [st "STAT"] s) y fun r s => Got (SplitV r w s) y fun rets s => Got (Loud1 "*stat*" rets w s) y fun _ s => Got (LenAt rets w s) y fun n s => Got (CmpAt .lt n (.int 3) w s) y fun b s => IfV b w s y
  (fun s => y = (.error (protoX (cs "Invalid STAT response format")), s)) fun s => Tried (TwoInts rets w s) ["ValueError"] y (fun _ s => y = (.error (protoX (cs "Invalid STAT response data: non-numeric values")), s)) fun v s => y = (.ok v, s)
theorem stat_iff {w s y} : StatAt w s y ↔ y = stat w s := by
  unfold stat; simp only [bind_run]
  exact on_iff fun _ _ => got_iff (fun _ => splitV_iff) fun _ _ => got_iff (fun _ => loud1_iff) fun _ _ => got_iff (fun _ => len_iff) fun _ _ => got_iff (fun _ => cmp_iff) fun _ _ => ifV_iff (fun _ => Iff.rfl) fun _ => by
    rw [try_run]; exact tried_iff (fun _ => twoInts_iff) (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
def quit : M V := do let r ← call "self._shortcmd" [st "QUIT"]; let _ ← call "self.close"; return r
/-- An error of the command leaves the connection open. -/
def QuitAt (w : World) (s : S) (y : R V) : Prop := On (w.ask "self._shortcmd" [st "QUIT"] s) y fun r s => On (w.ask "self.close" [] s) y fun _ s => y = (.ok r, s)
theorem quit_iff {w s y} : QuitAt w s y ↔ y = quit w s := by unfold quit; simp only [bind_run]; exact on_iff fun _ _ => on_iff fun _ _ => Iff.rfl

/-! ### close (:296-317) -/
def closeFileP : M V := do let f ← pop "file"; set "self.file" .none; if f = .none then return .none else method "close" f []
def CloseFileP (w : World) (s : S) (y : R V) : Prop := Pop s "file" y fun f => ∀ s1, s1 = s.put [(cs "self.file", .none)] → (f = .none → y = (.ok .none, s1)) ∧ (¬f = .none → Method "close" f [] [] w s1 y)
theorem closeFileP_iff {w s y} : CloseFileP w s y ↔ y = closeFileP w s := by unfold closeFileP CloseFileP; simp only [bind_run, set_run, then_ok, forall_eq, ite_run]; exact pop_iff fun _ => if_iff Iff.rfl method_iff
def closeSock : M V := do
  let k ← pop "sock"
  set "self.sock" .none
  if k = .none then return .none else endsM (tryX (method "shutdown" k [.int 2]) ["OSError"] notConnected) (method "close" k [])
/-- 2 is socket.SHUT_RDWR; the socket is closed in any case. -/
def CloseSock (w : World) (s : S) (y : R V) : Prop := Pop s "sock" y fun k => ∀ s1, s1 = s.put [(cs "self.sock", .none)] → (k = .none → y = (.ok .none, s1)) ∧
  (¬k = .none → Ends (fun x => Tried (Method "shutdown" k [.int 2] [] w s1) ["OSError"] x (fun e s => NotConnected e w s x) fun v s => x = (.ok v, s)) (fun s => Method "close" k [] [] w s) y)
theorem closeSock_iff {w s y} : CloseSock w s y ↔ y = closeSock w s := by
  unfold closeSock CloseSock; simp only [bind_run, set_run, then_ok, forall_eq, ite_run]
  exact pop_iff fun k => if_iff Iff.rfl (ends_iff (f := method "close" k []) (fun _ => by rw [try_run]; exact tried_iff (fun _ => method_iff) (fun _ _ => notConnected_iff) fun _ _ => Iff.rfl) fun _ _ => method_iff)
def popClose : M V := do let _ ← endsM closeFileP closeSock; return .none
/-- The file and the socket become None before they are closed. The socket is closed after an error of the file too, which goes on then unless the socket has one. -/
def PopCloseAt (w : World) (s : S) (y : R V) : Prop := Got (Ends (CloseFileP w s) (CloseSock w)) y fun _ s => y = (.ok .none, s)
theorem popClose_iff {w s y} : PopCloseAt w s y ↔ y = popClose w s := by unfold popClose; rw [bind_run]; exact got_iff (fun _ => ends_iff (fun _ => closeFileP_iff) fun _ _ => closeSock_iff) fun _ _ => Iff.rfl

/-! ### apop (:331-349) -/
def apop (user password : V) : M V := do
  let secret ← coded password
  let t ← octets (← pop "welcome")
  onSome (stampOf t) (fun g => do
    let h ← call "hashlib.md5" [← addM (bytesV g) secret]
    let d ← method "hexdigest" h []
    withTwo "self._shortcmd" "APOP " user d) (raise (protoX (cs "-ERR APOP not supported by server")))
/-- The time stamp of the welcome, its brackets included, and the password are hashed; a welcome without one is an error. -/
def ApopAt (user password : V) (w : World) (s : S) (y : R V) : Prop := Got (Coded password w s) y fun secret s => Pop s "welcome" y fun v => Octets v w s y fun t s =>
  (∀ g, Stamp t g → Got (AddAt (bytesV g) secret w s) y fun b s => On (w.ask "hashlib.md5" [b] s) y fun h s => Got (Method "hexdigest" h [] [] w s) y fun d s => WithTwo "self._shortcmd" "APOP " user d w s y) ∧
  ((∀ g, ¬Stamp t g) → y = (.error (protoX (cs "-ERR APOP not supported by server")), s))
theorem apop_iff {u p w s y} : ApopAt u p w s y ↔ y = apop u p w s := by
  unfold apop; simp only [bind_run]
  refine got_iff (fun _ => coded_iff) fun _ _ => pop_iff fun _ => octets_iff fun t s => ?_
  simp only [stamp_iff]
  refine Iff.trans (and_congr Iff.rfl ⟨fun q e => q fun i h => (by rw [e] at h; cases h), fun q h => q (by cases e : stampOf t with | none => rfl | some i => exact absurd e (h i))⟩) (onSome_iff (fun _ => ?_) Iff.rfl)
  simp only [bind_run]; exact got_iff (fun _ => add_iff) fun _ _ => on_iff fun _ _ => got_iff (fun _ => method_iff) fun _ _ => withTwo_iff

/-! ### capa (:379-405) and stls (:408-427) -/
/-- One line: its first word is the key, and the list of the others the value. -/
def capOne (line : V) (l : List (V × V)) : M (List (V × V)) := do
  let q ← splitV (← decodeA line)
  let k ← nth 0 q
  let v ← sliceOf q "[1:]" (List.drop 1)
  let _ ← hashAs "dict key" k
  fun _ s => (.ok (store (keyText s) k v l), s)
def CapOne (line : V) (l : List (V × V)) (w : World) (s : S) (y : R (List (V × V))) : Prop := Got (DecodeA line w s) y fun t s => Got (SplitV t w s) y fun q s => Got (Nth 0 q w s) y fun k s => Got (SliceOf q "[1:]" (List.drop 1) w s) y fun v s =>
  Got (HashAs "dict key" k w s) y fun _ s => ∀ r, StoreAt (keyText s) l k v r → y = (.ok r, s)
theorem capOne_iff {v l w s y} : CapOne v l w s y ↔ y = capOne v l w s := by
  unfold capOne; simp only [bind_run]
  exact got_iff (fun _ => decodeA_iff) fun _ _ => got_iff (fun _ => splitV_iff) fun _ _ => got_iff (fun _ => nth_iff) fun _ _ => got_iff (fun _ => sliceOf_iff) fun _ _ => got_iff (fun _ => hashAs_iff) fun _ _ => all_storeR
def capsM (n : Nat) : M V := do let raw ← nth 1 (← call "self._longcmd" [st "CAPA"]); let l ← forA raw capOne n []; return dictV l
def CapsM (n : Nat) (w : World) (s : S) (y : R V) : Prop := On (w.ask "self._longcmd" [st "CAPA"] s) y fun r s => Got (Nth 1 r w s) y fun raw s => Got (ForA raw (fun v l s z => CapOne v l w s z) n [] w s) y fun l s => y = (.ok (dictV l), s)
theorem capsM_iff {n w s y} : CapsM n w s y ↔ y = capsM n w s := by unfold capsM; simp only [bind_run]; exact on_iff fun _ _ => got_iff (fun _ => nth_iff) fun _ _ => got_iff (fun _ => forA_iff fun _ _ _ _ => capOne_iff) fun _ _ => Iff.rfl
def capa (n : Nat) : M V := tryX (capsM n) ["error_proto"] fun _ => raise (protoX (cs "-ERR CAPA not supported by server"))
/-- Every error_proto becomes the one error; other exceptions go on. -/
def CapaAt (n : Nat) (w : World) (s : S) (y : R V) : Prop := Tried (CapsM n w s) ["error_proto"] y (fun _ s => y = (.error (protoX (cs "-ERR CAPA not supported by server")), s)) fun v s => y = (.ok v, s)
theorem capa_iff {n w s y} : CapaAt n w s y ↔ y = capa n w s := by unfold capa; rw [try_run]; exact tried_iff (fun _ => capsM_iff) (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
theorem capa_settled : Settled capa := settled fun _ => le_try (by decide) (le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (forA_le fun _ _ => le_refl _) fun _ => le_refl _) fun _ => le_refl _
def context (ctx : V) : M V := if ctx = V.none then call "ssl._create_stdlib_context" else return ctx
def Context (ctx : V) (w : World) (s : S) (y : R V) : Prop := (ctx = .none → y = w.ask "ssl._create_stdlib_context" [] s) ∧ (¬ctx = .none → y = (.ok ctx, s))
theorem context_iff {c w s y} : Context c w s y ↔ y = context c w s := by unfold context; rw [ite_run]; exact if_iff Iff.rfl Iff.rfl
def startTls (ctx : V) : M V := do
  let resp ← call "self._shortcmd" [st "STLS"]
  let f ← method ".wrap_socket" ctx []
  let k ← pop "sock"
  let h ← pop "host"
  set "self.sock" (← callK f [k] [(cs "server_hostname", h)])
  set "self.file" (← method "makefile" (← pop "sock") [st "rb"])
  set "self._tls_established" (.bool true)
  return resp
def StartTls (ctx : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "self._shortcmd" [st "STLS"] s) y fun resp s => Got (Method ".wrap_socket" ctx [] [] w s) y fun f s => Pop s "sock" y fun k => Pop s "host" y fun h => Got (CallK f [k] [(cs "server_hostname", h)] w s) y fun k s =>
  ∀ s1, s1 = s.put [(cs "self.sock", k)] → Pop s1 "sock" y fun k => Got (Method "makefile" k [st "rb"] [] w s1) y fun f s => y = (.ok resp, s.put [(cs "self.file", f), (cs "self._tls_established", .bool true)])
theorem startTls_iff {c w s y} : StartTls c w s y ↔ y = startTls c w s := by
  unfold startTls StartTls; simp only [bind_run, set_run, then_ok, forall_eq, put_put, List.cons_append, List.nil_append]
  exact on_iff fun _ _ => got_iff (fun _ => method_iff) fun _ _ => pop_iff fun _ => pop_iff fun _ => got_iff (fun _ => callK_iff) fun _ _ => pop_iff fun _ => got_iff (fun _ => method_iff) fun _ _ => Iff.rfl
def stls (ctx : V) : M V := do
  if (← haveSsl) = true then (do
    ifV (← pop "_tls_established") (raise (protoX (cs "-ERR TLS session already established"))) (do
      ifV (← hasWord "STLS" (← call "self.capa")) (do startTls (← context ctx)) (raise (protoX (cs "-ERR STLS not supported by server"))))) else raise (protoX (cs "-ERR TLS support missing"))
/-- Three errors in this order, before STLS is sent; then the socket is that of the context for the old one and the host, with a new file. -/
def StlsAt (ctx : V) (w : World) (s : S) (y : R V) : Prop := (s.attrs (cs "HAVE_SSL") = some (.bool true) → Pop s "_tls_established" y fun e => IfV e w s y (fun s => y = (.error (protoX (cs "-ERR TLS session already established")), s))
  fun s => On (w.ask "self.capa" [] s) y fun c s => Got (HasWord "STLS" c w s) y fun r s => IfV r w s y (fun s => Got (Context ctx w s) y fun c s => StartTls c w s y) fun s => y = (.error (protoX (cs "-ERR STLS not supported by server")), s)) ∧
  (¬s.attrs (cs "HAVE_SSL") = some (.bool true) → y = (.error (protoX (cs "-ERR TLS support missing")), s))
theorem stls_iff {c w s y} : StlsAt c w s y ↔ y = stls c w s := by
  unfold stls haveSsl; rw [bind_run, then_ok, ite_run]; simp only [decide_eq_true_eq]
  refine if_iff ?_ Iff.rfl
  rw [bind_run]; refine pop_iff fun _ => ifV_iff (fun _ => Iff.rfl) fun _ => ?_
  simp only [bind_run]; exact on_iff fun _ _ => got_iff (fun _ => hasWord_iff) fun _ _ => ifV_iff (fun _ => by rw [bind_run]; exact got_iff (fun _ => context_iff) fun _ _ => startTls_iff) fun _ => Iff.rfl

/-! ### POP3_SSL (:444-462) -/
def sslPop (host port timeout ctx : V) : M V := do
  set "self.context" (← context ctx)
  let _ ← call "POP3.__init__" [cls "self", host, port, timeout]
  return .none
def SslPopAt (host port timeout ctx : V) (w : World) (s : S) (y : R V) : Prop := Got (Context ctx w s) y fun c s => On (w.ask "POP3.__init__" [cls "self", host, port, timeout] (s.put [(cs "self.context", c)])) y fun _ s => y = (.ok .none, s)
theorem sslPop_iff {h p t c w s y} : SslPopAt h p t c w s y ↔ y = sslPop h p t c w s := by unfold sslPop; simp only [bind_run, set_run, then_ok]; exact got_iff (fun _ => context_iff) fun _ _ => on_iff fun _ _ => Iff.rfl
def ownS (n : String) : M V := ownA ("self." ++ n) "POP3_SSL"
def sslPopSocket (timeout : V) : M V := do
  let k ← call "POP3._create_socket" [cls "self", timeout]
  let f ← method ".wrap_socket" (← ownS "context") []
  callK f [k] [(cs "server_hostname", ← ownS "host")]
def SslPopSocketAt (timeout : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "POP3._create_socket" [cls "self", timeout] s) y fun k s => Own s "self.context" "POP3_SSL" y fun c => Got (Method ".wrap_socket" c [] [] w s) y fun f s =>
  Own s "self.host" "POP3_SSL" y fun h => CallK f [k] [(cs "server_hostname", h)] w s y
theorem sslPopSocket_iff {t w s y} : SslPopSocketAt t w s y ↔ y = sslPopSocket t w s := by unfold sslPopSocket; simp only [bind_run]; exact on_iff fun _ _ => own_iff fun _ => got_iff (fun _ => method_iff) fun _ _ => own_iff fun _ => callK_iff
def sslStls (_ctx : Option V) : M V := raise (protoX (cs "-ERR TLS session already established"))
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Po

import PyLean.TextLibs.Im.Reads
import PyLean.TextLibs.Im.Calls
import PyLean.UnicodeObj.TextCase

/-! Lib/imaplib.py: how an IMAP4 object is made, connected and closed (:200-359, :437-464), in the frame of Pdb/Out.lean -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs

/-! ### `finally` -/
/-- `try: m finally: f`, where the answer of f is thrown away -/
def endsM (m f : M V) : M V := fun w s => match m w s with | (r, s) => Then (f w s) fun _ s => (r, s)
/-- What the first part comes to is the result, whatever it is, but for an exception of the second part. -/
def Ends (P : R V → Prop) (F : S → R V → Prop) (y : R V) : Prop := ∀ r s, P (r, s) → Got (F s) y fun _ s => y = (r, s)
theorem ends_iff {P : R V → Prop} {F : S → R V → Prop} {m f : M V} {w s} {y : R V} (h1 : ∀ x, P x ↔ x = m w s) (h2 : ∀ s x, F s x ↔ x = f w s) : Ends P F y ↔ y = endsM m f w s := by
  unfold Ends endsM; simp only [h1]
  rcases m w s with ⟨r, s1⟩
  refine Iff.trans ⟨fun q => q r s1 rfl, fun q _ _ e => by cases e; exact q⟩ ?_
  exact got_iff (h2 s1) fun _ _ => Iff.rfl

/-! ### __init__ (:200-226) and the two modes (:228-239) -/
/-- The number Debug of the module, which is 0 as long as nobody changes it -/
def debugNow (s : S) : V := (s.attrs (cs "Debug")).getD (.int 0)
def connecting : M V := tryX (call "self._connect") ["Exception"] fun e => do
  let _ ← tryX (call "self.shutdown") ["OSError"] fun _ => return .none
  raise e
def imapInit (host port timeout : V) : M V := do
  set "self.debug" (← fun _ s => (.ok (debugNow s), s))
  set "self.state" (st "LOGOUT")
  set "self.literal" .none
  set "self.tagged_commands" (.dict .nil)
  set "the dict self.tagged_commands" (cls "a new dict")
  set "self.untagged_responses" (.dict .nil)
  set "the dict self.untagged_responses" (cls "a new dict")
  set "self.continuation_response" (st "")
  set "self._idle_responses" (V.list [])
  set "self._idle_capture" (.bool false)
  set "self.is_readonly" (.bool false)
  set "self.tagnum" (.int 0)
  set "self._tls_established" (.bool false)
  let _ ← call "self._mode_ascii"
  set "self._readbuf" (V.list [])
  let _ ← call "self.open" [host, port, timeout]
  let _ ← connecting
  return .none
/-- When _connect fails with an Exception, shutdown is called, whose OSError is passed over, and the first exception goes on; another one of shutdown takes its place. -/
def Connecting (w : World) (s : S) (y : R V) : Prop := Or (w.ask "self._connect" [] s) ["Exception"] y
  (fun e s => Or (w.ask "self.shutdown" [] s) ["OSError"] y (fun _ s => y = (.error e, s)) fun _ s => y = (.error e, s)) fun v s => y = (.ok v, s)
theorem connecting_iff {w s y} : Connecting w s y ↔ y = connecting w s := by
  unfold connecting; rw [try_run]
  refine or_iff (fun e s => ?_) fun _ _ => Iff.rfl
  rw [bind_run, try_run]
  refine (or_iff (g := fun _ s => (.error e, s)) (k := fun _ s => (.error e, s)) (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl).trans (iff_of_eq (congrArg (y = ·) ?_))
  show _ = Then (Else (w.ask "self.shutdown" [] s) _ _ _) _
  rcases w.ask "self.shutdown" [] s with ⟨x | v, s1⟩
  · unfold Else; dsimp only; split <;> rfl
  · rfl
/-- Eleven attributes are set, of which tagged_commands and untagged_responses are new dicts, then _mode_ascii() is called, _readbuf is an empty list, open gets the three arguments, and _connect comes last. -/
def ImapInitAt (host port timeout : V) (w : World) (s : S) (y : R V) : Prop :=
  On (w.ask "self._mode_ascii" [] (s.put [(cs "self.debug", debugNow s), (cs "self.state", st "LOGOUT"), (cs "self.literal", .none), (cs "self.tagged_commands", dictV []), (cs "the dict self.tagged_commands", cls "a new dict"), (cs "self.untagged_responses", dictV []), (cs "the dict self.untagged_responses", cls "a new dict"), (cs "self.continuation_response", st ""),
    (cs "self._idle_responses", V.list []), (cs "self._idle_capture", .bool false), (cs "self.is_readonly", .bool false), (cs "self.tagnum", .int 0), (cs "self._tls_established", .bool false)])) y fun _ s =>
  On (w.ask "self.open" [host, port, timeout] (s.put [(cs "self._readbuf", V.list [])])) y fun _ s => Got (Connecting w s) y fun _ s => y = (.ok .none, s)
theorem imapInit_iff {h p t w s y} : ImapInitAt h p t w s y ↔ y = imapInit h p t w s := by
  unfold imapInit; simp only [bind_run, set_run, then_ok]
  exact on_iff fun _ _ => on_iff fun _ _ => got_iff (fun _ => connecting_iff) fun _ _ => Iff.rfl

def modeSet (utf8 : Bool) (enc : String) (flags : Int) : M V := do
  set "self.utf8_enabled" (.bool utf8)
  set "self._encoding" (st enc)
  set "self.Literal" (patV ".*{(?P<size>\\d+)}$" flags)
  set "self.Untagged_status" (patV "\\* (?P<data>\\d+) (?P<type>[A-Z-]+)( (?P<data2>.*))?" flags)
  return .none
def modeAscii : M V := modeSet false "ascii" 256
def modeUtf8 : M V := modeSet true "utf-8" 0
/-- 256 is re.ASCII. -/
def ModeAsciiAt (_ : World) (s : S) (y : R V) : Prop := y = (.ok .none, s.put [(cs "self.utf8_enabled", .bool false), (cs "self._encoding", st "ascii"), (cs "self.Literal", patV ".*{(?P<size>\\d+)}$" 256),
  (cs "self.Untagged_status", patV "\\* (?P<data>\\d+) (?P<type>[A-Z-]+)( (?P<data2>.*))?" 256)])
def ModeUtf8At (_ : World) (s : S) (y : R V) : Prop := y = (.ok .none, s.put [(cs "self.utf8_enabled", .bool true), (cs "self._encoding", st "utf-8"), (cs "self.Literal", patV ".*{(?P<size>\\d+)}$" 0),
  (cs "self.Untagged_status", patV "\\* (?P<data>\\d+) (?P<type>[A-Z-]+)( (?P<data2>.*))?" 0)])
theorem modeAscii_iff {w s y} : ModeAsciiAt w s y ↔ y = modeAscii w s := Iff.rfl
theorem modeUtf8_iff {w s y} : ModeUtf8At w s y ↔ y = modeUtf8 w s := Iff.rfl

/-! ### _connect (:242-285) -/
/-- What the greeting makes of the state; without PREAUTH and OK it is an error with the line, that of the last match when _get_response gave a false value. -/
def greeted : M V := do
  onSome (← getK "untagged_responses" (st "PREAUTH")) (fun _ => do set "self.state" (st "AUTH"); return .none) (do
    onSome (← getK "untagged_responses" (st "OK")) (fun _ => do set "self.state" (st "NONAUTH"); return .none) (do
      let w ← im "welcome"
      let g ← ifV w (return w) (do method ".string" (← im "mo") [])
      let t ← lastText g
      raise (errX (cs "invalid greeting: " ++ t))))
def Greeted (w : World) (s : S) (y : R V) : Prop := GetK "untagged_responses" (st "PREAUTH") w s y (fun _ s => y = (.ok .none, s.put [(cs "self.state", st "AUTH")])) fun s =>
  GetK "untagged_responses" (st "OK") w s y (fun _ s => y = (.ok .none, s.put [(cs "self.state", st "NONAUTH")])) fun s =>
  Im s "welcome" y fun r => Got (fun z => IfV r w s z (fun s => z = (.ok r, s)) fun s => Im s "mo" z fun m => Method ".string" m [] [] w s z) y fun g s =>
  LastText g w s y fun t s => y = (.error (errX (cs "invalid greeting: " ++ t)), s)
theorem greeted_iff {w s y} : Greeted w s y ↔ y = greeted w s :=
  getK_iff (fun _ _ => Iff.rfl) fun _ => getK_iff (fun _ _ => Iff.rfl) fun _ => by
    simp only [bind_run]
    exact im_iff fun _ => got_iff (fun _ => ifV_iff (fun _ => Iff.rfl) fun _ => by rw [bind_run]; exact im_iff fun _ => method_iff) fun _ _ => lastText_iff fun _ _ => Iff.rfl
def versions : List String → M V
  | [] => raise (errX (cs "server not IMAP4 compliant"))
  | t :: l => do ifV (← hasWord t (← im "capabilities")) (do set "self.PROTOCOL_VERSION" (st t); return .none) (versions l)
/-- The first of the names that is in self.capabilities is the version; none is an error. -/
def Versions (w : World) (y : R V) : List String → S → Prop
  | [], s => y = (.error (errX (cs "server not IMAP4 compliant")), s)
  | t :: l, s => Im s "capabilities" y fun c => Got (HasWord t c w s) y fun r s => IfV r w s y (fun s => y = (.ok .none, s.put [(cs "self.PROTOCOL_VERSION", st t)])) (Versions w y l)
theorem versions_iff {w y} : ∀ l s, Versions w y l s ↔ y = versions l w s
  | [], _ => Iff.rfl
  | t :: l, s => by unfold versions Versions; simp only [bind_run]; exact im_iff fun _ => got_iff (fun _ => hasWord_iff) fun _ _ => ifV_iff (fun _ => Iff.rfl) (versions_iff l)
def tagSource (t : T) : T := cs "(?P<tag>" ++ (t ++ cs "\\d+) (?P<type>[A-Z]+) (?P<data>.*)")
def imapConnect : M V := do
  let p ← int2AP (← call "random.randint" [.int 4096, .int 65535])
  onSome (rawOf p) (fun t => do
    set "self.tagpre" p
    set "self.tagre" (V.list [cls "re.compile", bytesV (tagSource t), .int 256])
    set "self._cmd_log_len" (.int 10)
    set "self._cmd_log_idx" (.int 0)
    set "self._cmd_log" (.dict .nil)
    set "the dict self._cmd_log" (cls "a new dict")
    let _ ← say 1 (do leadS "new IMAP4 connection, tag=" (← im "tagpre"))
    set "self.welcome" (← call "self._get_response")
    let _ ← greeted
    let _ ← call "self._refresh_capabilities" [] [(cs "consume", .bool true)]
    let _ ← say 3 (do let t ← reprV (← im "capabilities"); return .str (cs "CAPABILITIES: " ++ t))
    versions ["IMAP4REV1", "IMAP4"]) (raise badShape)
/-- The tag of the connection is random.randint(4096, 65535) in letters (Int2AP, which gives bytes), and the pattern of a tagged line has it in its source. The log of the last 10 commands is a new empty dict: one that was there before stays as it is. From debug 1 on the tag is told, from debug 3 on the capabilities. -/
def ImapConnectAt (w : World) (s : S) (y : R V) : Prop := On (w.ask "random.randint" [.int 4096, .int 65535] s) y fun n s => Got (Int2APAt n w s) y fun p s => OnSome (rawOf p) (fun t =>
  ∀ s1, s1 = s.put [(cs "self.tagpre", p), (cs "self.tagre", V.list [cls "re.compile", bytesV (cs "(?P<tag>" ++ (t ++ cs "\\d+) (?P<type>[A-Z]+) (?P<data>.*)")), .int 256]), (cs "self._cmd_log_len", .int 10), (cs "self._cmd_log_idx", .int 0), (cs "self._cmd_log", dictV []), (cs "the dict self._cmd_log", cls "a new dict")] →
  Got (Say 1 (fun s x => Im s "tagpre" x fun p => LeadS "new IMAP4 connection, tag=" p w s x) w s1) y fun _ s => On (w.ask "self._get_response" [] s) y fun r s =>
  Got (Greeted w (s.put [(cs "self.welcome", r)])) y fun _ s => On (w.ask "self._refresh_capabilities" [] s [(cs "consume", .bool true)]) y fun _ s =>
  Got (Say 3 (fun s x => Im s "capabilities" x fun c => ReprV w x c s fun t s => x = (.ok (.str (cs "CAPABILITIES: " ++ t)), s)) w s) y fun _ s =>
  Versions w y ["IMAP4REV1", "IMAP4"] s) (y = (.error badShape, s))
theorem imapConnect_iff {w s y} : ImapConnectAt w s y ↔ y = imapConnect w s := by
  unfold imapConnect; simp only [bind_run]
  refine on_iff fun _ _ => got_iff (fun _ => int2AP_iff) fun _ _ => onSome_iff (fun t => ?_) Iff.rfl
  simp only [bind_run, set_run, then_ok, forall_eq]
  exact got_iff (fun _ => say_iff fun _ _ => by rw [bind_run]; exact im_iff fun _ => leadS_iff) fun _ _ => on_iff fun _ _ => got_iff (fun _ => greeted_iff) fun _ _ => on_iff fun _ _ =>
    got_iff (fun _ => say_iff fun _ _ => by simp only [bind_run]; exact im_iff fun _ => reprV_iff _ _ _ _ fun _ _ => Iff.rfl) fun _ _ => versions_iff _ _

/-! ### __getattr__ (:288-292), __enter__ and __exit__ (:294-304) -/
def lowB (c : Nat) : Nat := if 65 ≤ c ∧ c ≤ 90 then c + 32 else c
/-- `t.lower()` behind the characters b, of which the nearest is the first: each character by itself, but for the capital sigma, which is ς at the end of a word and σ elsewhere (`final_sigma`, UnicodeObj/TextCase.lean). -/
def loweredBehind : T → T → T
  | _, [] => []
  | b, c :: r => (if c = 0x3A3 then [if UnicodeObj.finalSigma b r = true then 0x3C2 else 0x3C3] else UnicodeObj.toLowerFull c) ++ loweredBehind (c :: b) r
def lowered (t : T) : T := loweredBehind [] t
/-- `v.lower()` of a text, bytes, a bytearray or an object, which is asked -/
def lowerM (v : V) : M V := match textOf v with
  | some t => return .str (lowered t)
  | none => match rawOf v with
    | some t => return (if v = bytesV t then bytesV (t.map lowB) else arrayV (t.map lowB))
    | none => method "lower" v []
def LowerAt (v : V) (w : World) (s : S) (y : R V) : Prop := (∀ t, textOf v = some t → y = (.ok (.str (lowered t)), s)) ∧ (textOf v = none →
  (∀ t, rawOf v = some t → y = (.ok (if v = bytesV t then bytesV (t.map lowB) else arrayV (t.map lowB)), s)) ∧ (rawOf v = none → Method "lower" v [] [] w s y))
theorem lower_iff {v w s y} : LowerAt v w s y ↔ y = lowerM v w s := by
  refine (optR_iff (p := fun (t : T) => (.ok (.str (lowered t)), s)) (fun _ => Iff.rfl)
    (optR_iff (p := fun t => (.ok (if v = bytesV t then bytesV (t.map lowB) else arrayV (t.map lowB)), s)) (fun _ => Iff.rfl) method_iff)).trans (iff_of_eq (congrArg (y = ·) ?_))
  unfold lowerM; cases textOf v with
  | some t => rfl
  | none => dsimp only; cases rawOf v <;> rfl
def imapGetattr (attr : V) : M V := do
  onSome (← inTable attr) (fun _ => do let l ← lowerM attr; call "getattr" [cls "self", l]) (do
    let t ← pctM strN attr
    raise (builtinX "AttributeError" [] (cs "Unknown IMAP4 command: '" ++ (t ++ cs "'"))))
def ImapGetattrAt (attr : V) (w : World) (s : S) (y : R V) : Prop := Got (InTable attr w s) y fun o s => OnSome o (fun _ => Got (LowerAt attr w s) y fun l s => y = w.ask "getattr" [cls "self", l] s)
  (PctAt (fun v K => StrN v w s y K) attr s y fun t s => y = (.error (builtinX "AttributeError" [] (cs "Unknown IMAP4 command: '" ++ (t ++ cs "'"))), s))
theorem imapGetattr_iff {a w s y} : ImapGetattrAt a w s y ↔ y = imapGetattr a w s := by
  unfold imapGetattr; rw [bind_run]
  refine got_iff (fun _ => inTable_iff) fun _ s => onSome_iff (fun _ => by rw [bind_run]; exact got_iff (fun _ => lower_iff) fun _ _ => Iff.rfl) ?_
  rw [bind_run]
  exact pctM_iff (w := w) (f := strN) (F := fun v K => StrN v w s y K) (fun _ _ _ h => strN_iff h) fun _ _ => Iff.rfl
def imapEnter : M V := return cls "self"
/-- None at once in the state LOGOUT; else logout is called, whose OSError is passed over. -/
def imapExit (_args : List V) : M V := do
  ifV (← cmpM .eq (← im "state") (st "LOGOUT")) (return .none) (do let _ ← tryX (call "self.logout") ["OSError"] fun _ => return .none; return .none)
/-- One call, whose OSError is passed over, and None -/
def Quietly (r : R V) (y : R V) : Prop := Or r ["OSError"] y (fun _ s => y = (.ok .none, s)) fun _ s => y = (.ok .none, s)
theorem quietly_iff {m : M V} {w s y} : Quietly (m w s) y ↔ y = (do let _ ← tryX m ["OSError"] fun _ => return .none; return .none : M V) w s := by
  rw [bind_run, try_run]
  refine (or_iff (g := fun _ s => (.ok .none, s)) (k := fun _ s => (.ok .none, s)) (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl).trans (iff_of_eq (congrArg (y = ·) ?_))
  rcases m w s with ⟨x | v, s1⟩
  · unfold Else; dsimp only; split <;> rfl
  · rfl
def ImapExitAt (w : World) (s : S) (y : R V) : Prop := Im s "state" y fun t => Got (CmpAt .eq t (st "LOGOUT") w s) y fun r s => IfV r w s y (fun s => y = (.ok .none, s)) fun s => Quietly (w.ask "self.logout" [] s) y
theorem imapExit_iff {a w s y} : ImapExitAt w s y ↔ y = imapExit a w s := by
  unfold imapExit; simp only [bind_run]; exact im_iff fun _ => got_iff (fun _ => cmp_iff) fun _ _ => ifV_iff (fun _ => Iff.rfl) fun _ => quietly_iff (m := call "self.logout")

/-! ### _create_socket (:310-321), open (:323-335), file (:337-351) and _close_imaplib_file (:353-359) -/
def goodTimeout (timeout : V) : M V := if timeout = .none then return .none else ifV timeout (return .none) (raise (valueX "Non-blocking socket (timeout=0) is not supported"))
def createSocket (timeout : V) : M V := do
  let _ ← goodTimeout timeout
  let host ← ifV (← im "host") (im "host") (return .none)
  let a ← im "host"
  let _ ← call "sys.audit" [st "imaplib.open", cls "self", a, ← im "port"]
  let port ← im "port"
  if timeout = V.none then call "socket.create_connection" [Dt.tupleV [host, port]] else call "socket.create_connection" [Dt.tupleV [host, port], timeout]
/-- A timeout that is false and not None is an error. -/
def GoodTimeout (timeout : V) (w : World) (s : S) (y : R V) : Prop := (timeout = .none → y = (.ok .none, s)) ∧ (¬timeout = .none → IfV timeout w s y (fun s => y = (.ok .none, s)) fun s => y = (.error (valueX "Non-blocking socket (timeout=0) is not supported"), s))
theorem goodTimeout_iff {t w s y} : GoodTimeout t w s y ↔ y = goodTimeout t w s := by unfold goodTimeout; rw [ite_run]; exact if_iff Iff.rfl (ifV_iff (fun _ => Iff.rfl) fun _ => Iff.rfl)
/-- A false host is None in the address, but as it is in the audit; without a timeout create_connection gets the address alone. -/
def CreateSocketAt (timeout : V) (w : World) (s : S) (y : R V) : Prop := Got (GoodTimeout timeout w s) y fun _ s =>
  Im s "host" y fun h => Got (fun (z : R V) => IfV h w s z (fun s => Im s "host" z fun h => z = (.ok h, s)) fun s => z = (.ok .none, s)) y fun host s =>
  Im s "host" y fun a => Im s "port" y fun p => On (w.ask "sys.audit" [st "imaplib.open", cls "self", a, p] s) y fun _ s => Im s "port" y fun port =>
  (timeout = .none → y = w.ask "socket.create_connection" [Dt.tupleV [host, port]] s) ∧ (¬timeout = .none → y = w.ask "socket.create_connection" [Dt.tupleV [host, port], timeout] s)
theorem im_self {n : String} {w s} {y : R V} : Im s n y (fun v => y = (.ok v, s)) ↔ y = im n w s := (im_iff (w := w) (k := fun v s => (.ok v, s)) fun _ => Iff.rfl).trans (by rw [then_id])
theorem createSocket_iff {t w s y} : CreateSocketAt t w s y ↔ y = createSocket t w s := by
  unfold createSocket; simp only [bind_run]
  exact got_iff (fun _ => goodTimeout_iff) fun _ _ => im_iff fun _ => got_iff (fun _ => ifV_iff (fun _ => im_self) fun _ => Iff.rfl) fun _ _ =>
    im_iff fun _ => im_iff fun _ => on_iff fun _ _ => im_iff fun _ => by rw [ite_run]; exact if_iff Iff.rfl Iff.rfl
def imapOpen (host port timeout : V) : M V := do
  set "self.host" host
  set "self.port" port
  set "self.sock" (← call "self._create_socket" [timeout])
  set "self._imaplib_file" (← method "makefile" (← im "sock") [st "rb"])
  return .none
def ImapOpenAt (host port timeout : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "self._create_socket" [timeout] (s.put [(cs "self.host", host), (cs "self.port", port)])) y fun k s =>
  ∀ s1, s1 = s.put [(cs "self.sock", k)] → Im s1 "sock" y fun k => Got (Method "makefile" k [st "rb"] [] w s1) y fun f s => y = (.ok .none, s.put [(cs "self._imaplib_file", f)])
theorem imapOpen_iff {h p t w s y} : ImapOpenAt h p t w s y ↔ y = imapOpen h p t w s := by
  unfold imapOpen ImapOpenAt; simp only [bind_run, set_run, then_ok, forall_eq, put_put, List.cons_append, List.nil_append]
  exact on_iff fun _ _ => im_iff fun _ => got_iff (fun _ => method_iff) fun _ _ => Iff.rfl
def oldFile : M V := call "warnings._deprecated" [st "IMAP4.file"] [(cs "remove", Dt.tupleV [.int 3, .int 19])]
def fileGet : M V := do let _ ← oldFile; im "_imaplib_file"
def FileGetAt (w : World) (s : S) (y : R V) : Prop := On (w.ask "warnings._deprecated" [st "IMAP4.file"] s [(cs "remove", Dt.tupleV [.int 3, .int 19])]) y fun _ s => Im s "_imaplib_file" y fun f => y = (.ok f, s)
theorem fileGet_iff {w s y} : FileGetAt w s y ↔ y = fileGet w s := by unfold fileGet; rw [bind_run]; exact on_iff fun _ _ => im_self
def fileSet (value : V) : M V := do let _ ← oldFile; set "self._imaplib_file" value; return .none
def FileSetAt (value : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "warnings._deprecated" [st "IMAP4.file"] s [(cs "remove", Dt.tupleV [.int 3, .int 19])]) y fun _ s => y = (.ok .none, s.put [(cs "self._imaplib_file", value)])
theorem fileSet_iff {v w s y} : FileSetAt v w s y ↔ y = fileSet v w s := by unfold fileSet; rw [bind_run]; exact on_iff fun _ _ => Iff.rfl
def closeFile : M V := do
  let f ← im "_imaplib_file"
  if f = .none then return .none else do let _ ← tryX (method "close" f []) ["OSError"] fun _ => return .none; return .none
/-- An OSError of close is passed over; None as the file is left alone. -/
def CloseFileAt (w : World) (s : S) (y : R V) : Prop := Im s "_imaplib_file" y fun f => (f = .none → y = (.ok .none, s)) ∧ (¬f = .none → ∀ r, Method "close" f [] [] w s r → Quietly r y)
theorem closeFile_iff {w s y} : CloseFileAt w s y ↔ y = closeFile w s := by
  unfold closeFile; rw [bind_run]; refine im_iff fun f => ?_
  rw [ite_run]; simp only [method_iff, forall_eq]; exact if_iff Iff.rfl (quietly_iff (m := method "close" f []))

/-! ### send (:437-440), shutdown (:443-456) and socket (:459-464) -/
def imapSend (data : V) : M V := do
  let _ ← call "sys.audit" [st "imaplib.send", cls "self", data]
  let _ ← method "sendall" (← im "sock") [data]
  return .none
def ImapSendAt (data : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "sys.audit" [st "imaplib.send", cls "self", data] s) y fun _ s => Im s "sock" y fun k => Got (Method "sendall" k [data] [] w s) y fun _ s => y = (.ok .none, s)
theorem imapSend_iff {d w s y} : ImapSendAt d w s y ↔ y = imapSend d w s := by unfold imapSend; simp only [bind_run]; exact on_iff fun _ _ => im_iff fun _ => got_iff (fun _ => method_iff) fun _ _ => Iff.rfl
/-- An attribute of the OSError that is handled, which the state has under error.; d stands for one that is not there. -/
def ofError (n : String) (d : V) (s : S) : V := (s.attrs (cs ("error." ++ n))).getD d
/-- Is the error one of a socket that is not connected: errno 107 (ENOTCONN), or winerror 10022? Else it goes on. -/
def notConnected (e : X) : M V := do
  let n ← (fun _ s => (.ok (ofError "errno" .none s), s) : M V)
  ifV (← neC n (.int 107)) (do
    let k ← (fun _ s => (.ok (ofError "winerror" (.int 0) s), s) : M V)
    ifV (← neC k (.int 10022)) (raise e) (return .none)) (return .none)
def NotConnected (e : X) (w : World) (s : S) (y : R V) : Prop := Got (NeC (ofError "errno" .none s) (.int 107) w s) y fun b s => IfV b w s y
  (fun s => Got (NeC (ofError "winerror" (.int 0) s) (.int 10022) w s) y fun b s => IfV b w s y (fun s => y = (.error e, s)) fun s => y = (.ok .none, s)) fun s => y = (.ok .none, s)
theorem notConnected_iff {e w s y} : NotConnected e w s y ↔ y = notConnected e w s := by
  unfold notConnected; simp only [bind_run, then_ok]
  exact got_iff (fun _ => neC_iff) fun _ _ => ifV_iff (fun _ => by simp only [bind_run, then_ok]; exact got_iff (fun _ => neC_iff) fun _ _ => ifV_iff (fun _ => Iff.rfl) fun _ => Iff.rfl) fun _ => Iff.rfl
def onSock (f : String) (args : List V) : M V := do method f (← im "sock") args
def OnSock (f : String) (args : List V) (w : World) (s : S) (y : R V) : Prop := Im s "sock" y fun k => Method f k args [] w s y
theorem onSock_iff {f a w s y} : OnSock f a w s y ↔ y = onSock f a w s := by unfold onSock; rw [bind_run]; exact im_iff fun _ => method_iff
def imapShutdown : M V := do
  let _ ← call "self._close_imaplib_file"
  let _ ← endsM (tryX (onSock "shutdown" [.int 2]) ["OSError"] notConnected) (onSock "close" [])
  return .none
/-- 2 is socket.SHUT_RDWR. The socket is closed in any case, also when the error of shutdown goes on; an error of close takes the place of it. -/
def ImapShutdownAt (w : World) (s : S) (y : R V) : Prop := On (w.ask "self._close_imaplib_file" [] s) y fun _ s =>
  Got (Ends (fun x => Tried (OnSock "shutdown" [.int 2] w s) ["OSError"] x (fun e s => NotConnected e w s x) fun v s => x = (.ok v, s)) (OnSock "close" [] w)) y fun _ s => y = (.ok .none, s)
theorem imapShutdown_iff {w s y} : ImapShutdownAt w s y ↔ y = imapShutdown w s := by
  unfold imapShutdown; simp only [bind_run]
  exact on_iff fun _ s => got_iff (fun _ => ends_iff (fun _ => by rw [try_run]; exact tried_iff (fun _ => onSock_iff) (fun _ _ => notConnected_iff) fun _ _ => Iff.rfl) fun _ _ => onSock_iff) fun _ _ => Iff.rfl
def imapSocket : M V := im "sock"
def ImapSocketAt (_ : World) (s : S) (y : R V) : Prop := Im s "sock" y fun k => y = (.ok k, s)
theorem imapSocket_iff {w s y} : ImapSocketAt w s y ↔ y = imapSocket w s := im_self
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im

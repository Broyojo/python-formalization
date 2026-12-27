import PyLean.CoreLibs.HttpMod.ConnRows

/-! What closing, sending, connecting and making a connection do, step by step. Lib/http/client.py:856-1142 and 1521-1544, CPython 3.15.2. -/

namespace PyLean.CoreLibs.HttpMod

open PyLean PyLean.CoreLibs.Cli
set_option linter.unusedSectionVars false

section
variable {ω U α β : Type} (W : World ω U)

/-- What follows a call of the socket; without one, an AttributeError. -/
def SockIs (name : String) (f : U → Op ω U α) (s : CS ω U) (R : Out (Exc U) (CS ω U) β) (k : α → CS ω U → Prop) : Prop := match s.c.sock with
  | some u => Then (call (f u) s) R k
  | none => Raises R "AttributeError" (cs "'NoneType' object has no attribute '" ++ cs name ++ cs "'") s
theorem then_onSock (name : String) (f : U → Op ω U α) (s : CS ω U) (R : Out (Exc U) (CS ω U) β) (k : α → CS ω U → Prop) : Then (onSock name f s) R k ↔ SockIs name f s R k := by
  unfold SockIs onSock Raises; stepsH; cases s.c.sock <;> dsimp only <;> stepsH
def DebugCIs (t : PStr) (s : CS ω U) (R : Out (Exc U) (CS ω U) β) (k : CS ω U → Prop) : Prop := if s.c.debug > 0 then Then (call (W.print t) s) R fun _ s => k s else k s
theorem then_debugC (t : PStr) (s : CS ω U) (R : Out (Exc U) (CS ω U) β) (k : Unit → CS ω U → Prop) : Then (debugC W t s) R k ↔ DebugCIs W t s R (k ()) := by
  unfold DebugCIs debugC; stepsH
theorem then_setC (f : Conn U → Conn U) (s : CS ω U) (R : Out (Exc U) (CS ω U) β) (k : Unit → CS ω U → Prop) : Then ((setC f : C ω U Unit) s) R k ↔ k () { s with c := f s.c } := then_ok () _ R k
theorem then_hostport {σ : Type} (d : Int) (h : PStr) (p : Option Int) (s : σ) (R : Out (Exc U) σ β) (k : PStr × Int → σ → Prop) : Then (hostport d h p s) R k ↔ HostportIs d (h, p) s R k := (hostport_iff d (h, p) s R k).symm
theorem then_checkUrl {σ : Type} (t : PStr) (s : σ) (R : Out (Exc U) σ β) (k : Unit → σ → Prop) : Then (checkUrl t s) R k ↔ UrlIs t s R k := (url_iff t s R k).symm
theorem then_checkMethod {σ : Type} (t : PStr) (s : σ) (R : Out (Exc U) σ β) (k : Unit → σ → Prop) : Then (checkMethod t s) R k ↔ MethodIs t s R k := (method_iff t s R k).symm
theorem then_strip6 {σ : Type} (t : Bytes) (s : σ) (R : Out (Exc U) σ β) (k : Bytes → σ → Prop) : Then (strip6 t s) R k ↔ Strip6Is t s R k := (strip6_iff t s R k).symm
/-- `t.encode('ascii')` and `t.encode('latin-1')`. -/
def AsciiIs {σ : Type} : PStr → σ → Out (Exc U) σ β → (Bytes → σ → Prop) → Prop := EncodeIs "ascii" 128 (ordinal 128)
def Latin1Is {σ : Type} : PStr → σ → Out (Exc U) σ β → (Bytes → σ → Prop) → Prop := EncodeIs "latin-1" 256 (ordinal 256)
theorem then_ascii {σ : Type} (t : PStr) (s : σ) (R : Out (Exc U) σ β) (k : Bytes → σ → Prop) : Then ((lift (ascii t) : XM (Exc U) σ Bytes) s) R k ↔ AsciiIs t s R k := (ascii_iff t s R k).symm
theorem then_latin1 {σ : Type} (t : PStr) (s : σ) (R : Out (Exc U) σ β) (k : Bytes → σ → Prop) : Then ((lift (latin1 t) : XM (Exc U) σ Bytes) s) R k ↔ Latin1Is t s R k := (latin1_iff t s R k).symm
end
macro "stepsC" : tactic => `(tactic| try simp only [then_bind, then_ite, then_pure, then_getH, then_setH, then_raise, then_errH, then_ascii, then_latin1, then_setC, then_onSock, then_debugC, then_hostport, then_checkUrl, then_checkMethod, then_strip6, ← iter_iff])

section
variable {ω U α β : Type} (W : World ω U)

/-! ### Closing and sending -/

/-- `close`: idle at once; then the socket and the response are forgotten before each is closed, and the response is closed also if closing the socket raises, whose exception goes on. -/
def ConnCloseIs (s : CS ω U) (R : Out (Exc U) (CS ω U) β) (k : CS ω U → Prop) : Prop :=
  let after (r : Except (Exc U) Unit) (s : CS ω U) : Prop := match r with | .ok _ => k s | .error e => R = (.error e, s)
  let resp (r : Except (Exc U) Unit) (s : CS ω U) : Prop := match s.c.response with
    | some i => Then (onResp i (closeR W) { s with c := { s.c with response := none } }) R fun _ s => after r s
    | none => after r s
  let s : CS ω U := { s with c := { s.c with phase := .idle } }
  match s.c.sock with
  | some u =>
    let o := (call (W.close u) : C ω U Unit) { s with c := { s.c with sock := none } }
    resp o.1 o.2
  | none => resp (.ok ()) s
theorem connClose_iff (s : CS ω U) (R : Out (Exc U) (CS ω U) β) (k : CS ω U → Prop) : ConnCloseIs W s R k ↔ Then (connClose W s) R fun _ s => k s := by
  have resp (r : Except (Exc U) Unit) (s : CS ω U) : (match s.c.response with
      | some i => Then (onResp i (closeR W) { s with c := { s.c with response := none } }) R fun _ s => (match r with | .ok _ => k s | .error e => R = (.error e, s) : Prop)
      | none => (match r with | .ok _ => k s | .error e => R = (.error e, s) : Prop)) ↔
      Then ((do
        let s ← getH
        match s.c.response with
        | some i => do
          setC fun c => { c with response := none }
          onResp i (closeR W)
        | none => pure () : C ω U Unit) s) R fun _ s' => Then (r, s') R fun _ s => k s := by
    have fin (s : CS ω U) : (match r with | .ok _ => k s | .error e => R = (.error e, s) : Prop) ↔ Then (r, s) R fun _ s => k s := by
      cases r with
      | ok a => rw [then_ok]
      | error e => rw [then_error]
    rw [then_bind, then_getH]
    cases h : s.c.response with
    | none => dsimp only; stepsC; exact fin s
    | some i => dsimp only; stepsC; exact then_congr fun _ s => fin s
  unfold ConnCloseIs connClose; rw [then_bind, then_setC, then_finally]; dsimp only
  rcases s with ⟨⟨c1, c2, c3, c4, c5, c6, c7, sock, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22⟩, rs, x⟩
  cases sock with
  | none => exact resp (.ok ()) ⟨⟨c1, c2, c3, c4, c5, c6, c7, none, c9, c10, .idle, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22⟩, rs, x⟩
  | some u => exact resp _ _
/-- The next block of `_read_readable` and of `send`: `read(blocksize)`; a false one is the end; for a text file it is encoded as Latin-1. -/
def NextBlockIs (f : V U) (s : CS ω U) (R : Out (Exc U) (CS ω U) β) (k : Option (V U) → CS ω U → Prop) : Prop := match f with
  | .other u => Then (call (W.readBody u s.c.blocksize) s) R fun d s => Then (truthV W d s) R fun t s =>
      if t = false then k none s else if f.isText W then Then (encodeV W d s) R fun b s => k (some b) s else k (some d) s
  | _ => Raises R "AttributeError" (cs "~") s
theorem nextBlock_iff (f : V U) (s : CS ω U) (R : Out (Exc U) (CS ω U) β) (k : Option (V U) → CS ω U → Prop) : NextBlockIs W f s R k ↔ Then (nextBlock W f s) R k := by
  unfold NextBlockIs nextBlock Raises
  cases f with
  | other u =>
    dsimp only; stepsC
    refine then_congr fun d s => then_congr fun t s => ?_
    cases t <;> simp only [Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false]
  | _ => dsimp only; stepsC
/-- `for x in v: ...` -/
def EachItemIs (v : V U) (body : V U → C ω U Unit) (s : CS ω U) (R : Out (Exc U) (CS ω U) β) (k : CS ω U → Prop) : Prop :=
  Then (call (W.iter v) s) R fun it s => IterThen (call (W.next it)) body (.py "modelFuel" []) R k W.fuel s
/-- `send(data)`. Without a socket it connects, or raises NotConnected if `auto_open` is off. With a debug level the data is printed. A file is read in blocks, each after an audit event given to `sendall`, whose exceptions pass. Else one audit event and `sendall(data)`;
a TypeError of that means the items of `data`, one `sendall` for each, without more events, or if it has none a TypeError that names the type. -/
def SendIs (connect : C ω U Unit) (data : V U) (s : CS ω U) (R : Out (Exc U) (CS ω U) β) (k : CS ω U → Prop) : Prop :=
  let all (d : V U) (s : CS ω U) (k : CS ω U → Prop) : Prop := SockIs "sendall" (fun u => W.sendall u d) s R fun _ s => k s
  let go (s : CS ω U) : Prop :=
    if data.hasRead W then
      let blocks (s : CS ω U) : Prop := IterThen (nextBlock W data) (fun d => do
        call (W.auditSend d)
        onSock "sendall" fun u => W.sendall u d) (.py "modelFuel" []) R k W.fuel s
      DebugCIs W (cs "sending a readable") s R fun s => if data.isText W then DebugCIs W (cs "encoding file using iso-8859-1") s R blocks else blocks s
    else Then (call (W.auditSend data) s) R fun _ s => Tries (onSock "sendall" (fun u => W.sendall u data) s) (fun _ s => k s) fun e s =>
      if isExc W e "TypeError" then
        if data.iterable W then EachItemIs W data (fun d => onSock "sendall" fun u => W.sendall u d) s R k
        else Raises R "TypeError" (cs "data should be a bytes-like object or an iterable, got " ++ typeV W data) s
      else R = (.error e, s)
  let shown (s : CS ω U) : Prop := if s.c.debug > 0 then Then (reprV W data s) R fun t s => Then (call (W.print (cs "send: " ++ t)) s) R fun _ s => go s else go s
  if s.c.sock ≠ none then shown s else if s.c.autoOpen then Then (connect s) R fun _ s => shown s else Raises R "NotConnected" [] s
theorem send_iff (connect : C ω U Unit) (data : V U) (s : CS ω U) (R : Out (Exc U) (CS ω U) β) (k : CS ω U → Prop) : SendIs W connect data s R k ↔ Then (send W connect data s) R fun _ s => k s := by
  unfold SendIs send EachItemIs forIn Raises; stepsC
  have go (s : CS ω U) : (Tries (onSock "sendall" (fun u => W.sendall u data) s) (fun _ s => k s) fun e s =>
      if isExc W e "TypeError" then
        if data.iterable W then Then (call (W.iter data) s) R fun it s => IterThen (call (W.next it)) (fun d => onSock "sendall" fun u => W.sendall u d) (.py "modelFuel" []) R k W.fuel s
        else R = (.error (.py "TypeError" (cs "data should be a bytes-like object or an iterable, got " ++ typeV W data)), s)
      else R = (.error e, s)) ↔ Then (tryX (onSock "sendall" fun u => W.sendall u data) (fun e => if isExc W e "TypeError" then some (
      if data.iterable W then (do let it ← call (W.iter data); iterX (call (W.next it)) (fun d => onSock "sendall" fun u => W.sendall u d) (.py "modelFuel" []) W.fuel)
      else errH "TypeError" (cs "data should be a bytes-like object or an iterable, got " ++ typeV W data)) else none) s) R fun _ s => k s := by
    rw [then_try]
    refine tries_iff (fun _ _ => Iff.rfl) fun e s => ?_
    by_cases h : isExc W e "TypeError" = true
    · rw [if_pos h, if_pos h]; dsimp only; stepsC
    · rw [if_neg h, if_neg h]
  simp only [← go]
  by_cases h : s.c.sock = none
  · rw [if_neg (by simp [h]), if_pos h]
  · rw [if_pos h, if_neg h]

/-! ### Connecting -/

/-- A step for each item, with the list of their values. -/
def MapIs {σ : Type} (step : α → σ → (β → σ → Prop) → Prop) : List α → σ → (List β → σ → Prop) → Prop
  | [], s, k => k [] s
  | a :: l, s, k => step a s fun b s => MapIs step l s fun bs s => k (b :: bs) s
theorem map_iff {E σ α β γ : Type} {f : α → XM E σ β} {step : α → σ → (β → σ → Prop) → Prop} {R : Out E σ γ} (h : ∀ a s k, step a s k ↔ Then (f a s) R k) : ∀ (l : List α) (s : σ) (k : List β → σ → Prop), MapIs step l s k ↔ Then (mapX f l s) R k
  | [], s, k => by unfold MapIs mapX; rw [then_pure]
  | a :: l, s, k => by unfold MapIs mapX; rw [then_bind, h]; exact then_congr fun b s => by rw [then_bind, map_iff h l]; exact then_congr fun _ _ => (then_pure ..).symm
instance (b : Bytes) : Decidable (NameLegal b) := decidable_of_iff _ (nameLegal_iff b).symm
instance (b : Bytes) : Decidable (ValueIllegal b) := decidable_of_iff _ (valueIllegal_iff b).symm
/-- A header of a CONNECT request: the name, then `str` of the value, as Latin-1; then the checks. -/
def TunnelLineIs (q : PStr × V U) (s : CS ω U) (R : Out (Exc U) (CS ω U) β) (k : Bytes → CS ω U → Prop) : Prop :=
  Latin1Is q.1 s R fun n s => Then (strV W q.2 s) R fun t s => Latin1Is t s R fun v s =>
    if ¬ NameLegal n then Raises R "ValueError" (cs "Invalid header name " ++ brepr n) s else if ValueIllegal v then Raises R "ValueError" (cs "Invalid header value " ++ brepr v) s
    else k (n ++ cs ": " ++ v ++ [13, 10]) s
theorem tunnelLine_iff (q : PStr × V U) (s : CS ω U) (R : Out (Exc U) (CS ω U) β) (k : Bytes → CS ω U → Prop) : TunnelLineIs W q s R k ↔ Then (tunnelLine W q s) R k := by
  unfold TunnelLineIs tunnelLine Raises; stepsC; simp only [nameLegal_iff, valueIllegal_iff]
/-- What `_tunnel` does with the answer: the status line; the header lines, which stay in `_raw_proxy_headers`, and are printed as UTF-8 with a debug level; a status other than 200 closes the connection and is an OSError. -/
def AnswerIs (i : Nat) (s : CS ω U) (R : Out (Exc U) (CS ω U) β) (k : CS ω U → Prop) : Prop :=
  Then (onResp i (readStatus W) s) R fun q s =>
    let lines (l : List Bytes) (s : CS ω U) : Prop :=
      let done (s : CS ω U) : Prop := if q.2.1 = 200 then k s else ConnCloseIs W s R fun s => Raises R "OSError" (cs "Tunnel connection failed: " ++ intText q.2.1 ++ cs " " ++ stripBy isWs q.2.2) s
      let s : CS ω U := { s with c := { s.c with rawProxy := some l } }
      if s.c.debug > 0 then EachIs (fun h s k => Then (call (W.utf8 h) s) R fun t s => Then (call (W.print (cs "header: " ++ t)) s) R fun _ s => k s) l s done else done s
    match (s.rs.getD i {}).fp with
    | some u => Then ((readHeaders W u s.c.maxHeaders : C ω U _) s) R lines
    | none => Raises R "AttributeError" (cs "'NoneType' object has no attribute 'readline'") s
theorem then_connClose (s : CS ω U) (R : Out (Exc U) (CS ω U) β) (k : Unit → CS ω U → Prop) : Then (connClose W s) R k ↔ ConnCloseIs W s R (k ()) := by rw [connClose_iff]
theorem answer_iff (i : Nat) (s : CS ω U) (R : Out (Exc U) (CS ω U) β) (k : CS ω U → Prop) : AnswerIs W i s R k ↔ Then (answer W i s) R fun _ s => k s := by
  unfold AnswerIs answer; stepsC
  refine then_congr fun q s => ?_
  have lines (l : List Bytes) (s : CS ω U) : (
      let done (s : CS ω U) : Prop := if q.2.1 = 200 then k s else ConnCloseIs W s R fun s => Raises R "OSError" (cs "Tunnel connection failed: " ++ intText q.2.1 ++ cs " " ++ stripBy isWs q.2.2) s
      let s : CS ω U := { s with c := { s.c with rawProxy := some l } }
      if s.c.debug > 0 then EachIs (fun h s k => Then (call (W.utf8 h) s) R fun t s => Then (call (W.print (cs "header: " ++ t)) s) R fun _ s => k s) l s done else done s) ↔ Then ((answerLines W q l : C ω U Unit) s) R fun _ s => k s := by
    have done (s : CS ω U) : (if q.2.1 = 200 then k s else ConnCloseIs W s R fun s => Raises R "OSError" (cs "Tunnel connection failed: " ++ intText q.2.1 ++ cs " " ++ stripBy isWs q.2.2) s) ↔
        if q.2.1 ≠ 200 then ConnCloseIs W s R fun s => R = (.error (.py "OSError" (cs "Tunnel connection failed: " ++ intText q.2.1 ++ cs " " ++ stripBy isWs q.2.2)), s) else k s := by
      by_cases h : q.2.1 = 200 <;> simp [h, Raises]
    unfold answerLines; dsimp only; stepsC; simp only [then_connClose]
    refine ite_iff ((each_iff (m := fun h : Bytes => do
          let t ← call (W.utf8 h)
          call (W.print (cs "header: " ++ t))) (fun _ _ _ => (then_bind ..).symm) l _ _).trans (then_congr fun _ s => done s)) (done _)
  cases h : (s.rs.getD i {}).fp with
  | none => dsimp only; stepsC; rfl
  | some u => dsimp only; exact then_congr fun l s' => lines l s'
/-- `_tunnel()`. A host with a control character, a space or DEL is a ValueError before anything else. Then the host as IDNA, the version as ASCII, and the headers; one `send` of the whole request, a host with a ':' in brackets; a response of the class, without debug level; its answer; and the response is closed however that ends. -/
def TunnelIs (connect : C ω U Unit) (s : CS ω U) (R : Out (Exc U) (CS ω U) β) (k : CS ω U → Prop) : Prop :=
  let host := s.c.tunnelHost.getD []
  if ∃ c ∈ host, c ≤ 32 ∨ c = 127 then Raises R "ValueError" (cs "Tunnel host can't contain control characters " ++ repr host) s
  else Then (call (W.idna host) s) R fun h s' => AsciiIs s.c.vsnStr s' R fun v s' => MapIs (fun q s k => TunnelLineIs W q s R k) s.c.tunnelHeaders s' fun l s' =>
    SendIs W connect (.bytes (cs "CONNECT " ++ wrap6 h ++ cs ":" ++ intText s.c.tunnelPort ++ cs " " ++ v ++ [13, 10] ++ l.flatten ++ [13, 10])) s' R fun s =>
      Then (makeResp W 0 s) R fun i s => ∀ R1 : Out (Exc U) (CS ω U) Unit, AnswerIs W i s R1 (fun s => R1 = (.ok (), s)) →
        Then (onResp i (closeR W) R1.2) R fun _ s => Then (R1.1, s) R fun _ s => k s
theorem badUrl_iff (t : PStr) : (∃ c ∈ t, c ≤ 32 ∨ c = 127) ↔ (badUrl t).isSome = true := by unfold badUrl; simp [List.find?_isSome]
theorem tunnel_iff (connect : C ω U Unit) (s : CS ω U) (R : Out (Exc U) (CS ω U) β) (k : CS ω U → Prop) : TunnelIs W connect s R k ↔ Then (tunnel W connect s) R fun _ s => k s := by
  unfold TunnelIs tunnel Raises; stepsC; simp only [badUrl_iff]
  refine ite_iff Iff.rfl (then_congr fun h s1 => ?_)
  have cong {P Q : Bytes → CS ω U → Prop} (h : ∀ a s, P a s ↔ Q a s) : P = Q := by funext a s; exact propext (h a s)
  refine Iff.of_eq (congrArg _ (cong fun v s2 => ?_))
  rw [map_iff (fun q s k => tunnelLine_iff W q s R k)]
  refine then_congr fun l s3 => ?_
  rw [send_iff]
  refine then_congr fun _ s4 => then_congr fun i s5 => ?_
  have e (R1 : Out (Exc U) (CS ω U) Unit) : AnswerIs W i s5 R1 (fun s => R1 = (.ok (), s)) ↔ R1 = answer W i s5 := (answer_iff ..).trans (then_last ..)
  simp only [e, forall_eq]
  exact (then_finally (answer W i) (onResp i (closeR W)) s5 R fun _ s => k s).symm
/-- `HTTPConnection.connect()`: an audit event; the socket, by `create_connection` with the host, port, timeout and source address; TCP_NODELAY, where only an OSError with ENOPROTOOPT is passed over; and the tunnel, if a host is set for it. The socket stays if one of the last two raises. -/
def Connect1Is (s : CS ω U) (R : Out (Exc U) (CS ω U) β) (k : CS ω U → Prop) : Prop :=
  Then (call (W.auditConnect s.c.host s.c.port) s) R fun _ s' => Then (call (W.create s.c.host s.c.port s.c.timeout s.c.source) s') R fun u s =>
    let next (s : CS ω U) : Prop := if s.c.tunnelHost.getD [] = [] then k s else TunnelIs W (errH "modelFuel" []) s R k
    Tries ((call (W.nodelay u) : C ω U Unit) { s with c := { s.c with sock := some u } }) (fun _ s => next s) fun e s => if isExc W e "OSError" ∧ W.noProto e then next s else R = (.error e, s)
theorem connect1_iff (s : CS ω U) (R : Out (Exc U) (CS ω U) β) (k : CS ω U → Prop) : Connect1Is W s R k ↔ Then (connect1 W s) R fun _ s => k s := by
  unfold Connect1Is connect1; stepsC; simp only [then_try]
  have next (s : CS ω U) : (if s.c.tunnelHost.getD [] = [] then k s else TunnelIs W (errH "modelFuel" []) s R k) ↔ if s.c.tunnelHost.getD [] ≠ [] then Then (tunnel W (errH "modelFuel" []) s) R fun _ s => k s else k s := by
    rw [← tunnel_iff]; by_cases h : s.c.tunnelHost.getD [] = [] <;> simp [h]
  refine then_congr fun _ s' => then_congr fun u s => tries_iff (fun _ s => next s) fun e s => ?_
  by_cases h : isExc W e "OSError" = true ∧ W.noProto e = true
  · rw [if_pos h, if_pos h]; dsimp only; rw [then_pure]; exact next s
  · rw [if_neg h, if_neg h]
/-- `HTTPSConnection.connect()`: that, and then the socket is wrapped by the context for the name of the server, the host of the tunnel if there is one. If this raises, the bare socket stays. -/
def ConnectSIs (s : CS ω U) (R : Out (Exc U) (CS ω U) β) (k : CS ω U → Prop) : Prop :=
  Connect1Is W s R fun s => match s.c.context, s.c.sock with
    | some x, some u => Then (call (W.wrap x u (if s.c.tunnelHost.getD [] = [] then s.c.host else s.c.tunnelHost.getD [])) s) R fun v s => k { s with c := { s.c with sock := some v } }
    | _, _ => Raises R "AttributeError" (cs "~") s
theorem connectS_iff (s : CS ω U) (R : Out (Exc U) (CS ω U) β) (k : CS ω U → Prop) : ConnectSIs W s R k ↔ Then (connectS W s) R fun _ s => k s := by
  unfold ConnectSIs connectS Raises; rw [then_bind, connect1_iff]
  refine then_congr fun _ s => ?_
  have e : (if s.c.tunnelHost.getD [] = [] then s.c.host else s.c.tunnelHost.getD []) = if s.c.tunnelHost.getD [] ≠ [] then s.c.tunnelHost.getD [] else s.c.host := by split <;> simp_all
  rw [e, then_bind, then_getH]
  cases h : s.c.context <;> cases g : s.c.sock <;> dsimp only <;> stepsC

/-! ### Making one -/

/-- The constructor of HTTPConnection for a class with this default port: host and port by `_get_hostport`, then the check of the host; what is left is idle, without socket, response, lines and tunnel. -/
def InitCIs {σ : Type} (i : Int × Args U) (s : σ) (R : Out (Exc U) σ β) (k : Conn U → σ → Prop) : Prop :=
  HostportIs i.1 (i.2.host, i.2.port) s R fun q s => UrlIs q.1 s R fun _ s =>
    k { host := q.1, port := q.2, timeout := i.2.timeout, source := i.2.source, blocksize := i.2.blocksize, maxHeaders := i.2.maxHeaders, defaultPort := i.1
        https := false, context := none, sock := none, buffer := [], response := none, phase := .idle, method := none, tunnelHost := none, tunnelPort := 0, tunnelHeaders := [], rawProxy := none, debug := 0, autoOpen := true, vsn := 11, vsnStr := cs "HTTP/1.1" } s
theorem initC_iff {σ : Type} (i : Int × Args U) (s : σ) (R : Out (Exc U) σ β) (k : Conn U → σ → Prop) : InitCIs i s R k ↔ Then (newConn i.1 i.2 s) R k := by
  unfold InitCIs newConn; stepsC
/-- `_create_https_context(http_version)`: the default context of ssl; for version 11 the protocol 'http/1.1' is offered; and if it has `post_handshake_auth` that is not None, it is switched on. -/
def ContextIs (vsn : Int) (s : CS ω U) (R : Out (Exc U) (CS ω U) β) (k : U → CS ω U → Prop) : Prop :=
  Then (call W.context s) R fun c s =>
    let pha (s : CS ω U) : Prop := Then (call (W.hasPha c) s) R fun b s => if b = true then Then (call (W.setPha c) s) R fun _ s => k c s else k c s
    if vsn = 11 then Then (call (W.alpn c) s) R fun _ s => pha s else pha s
theorem context_iff (vsn : Int) (s : CS ω U) (R : Out (Exc U) (CS ω U) β) (k : U → CS ω U → Prop) : ContextIs W vsn s R k ↔ Then (httpsContext W vsn s) R k := by
  unfold ContextIs httpsContext; stepsC
/-- The constructor of HTTPSConnection: that of HTTPConnection with the port 443, and then the context that is given, else a new one. -/
def InitSIs (a : Args U) (s : CS ω U) (R : Out (Exc U) (CS ω U) β) (k : Conn U → CS ω U → Prop) : Prop :=
  InitCIs (443, a) s R fun c s => match a.context with
    | some x => k { c with https := true, context := some x } s
    | none => ContextIs W 11 s R fun x s => k { c with https := true, context := some x } s
theorem initS_iff (a : Args U) (s : CS ω U) (R : Out (Exc U) (CS ω U) β) (k : Conn U → CS ω U → Prop) : InitSIs W a s R k ↔ Then (newConnS W a s) R k := by
  unfold InitSIs newConnS; rw [then_bind, initC_iff]
  refine then_congr fun c s => ?_
  cases a.context with
  | none => dsimp only; stepsC; rw [context_iff]
  | some x => dsimp only; stepsC
/-- `set_tunnel(host, port, headers)`: refused with a socket. Else host and port by `_get_hostport`, and the headers; and if none of them is `Host`, in any case of letters, one is added at the end, with the host as IDNA and the port. -/
def SetTunnelIs (i : PStr × Option Int × List (PStr × V U)) (s : CS ω U) (R : Out (Exc U) (CS ω U) β) (k : Unit → CS ω U → Prop) : Prop :=
  if s.c.sock ≠ none then Raises R "RuntimeError" (cs "Can't set up tunnel for established connection") s
  else HostportIs s.c.defaultPort (i.1, i.2.1) s R fun q s =>
    let s : CS ω U := { s with c := { s.c with tunnelHost := some q.1, tunnelPort := q.2, tunnelHeaders := i.2.2 } }
    if ∃ h ∈ i.2.2, lower h.1 = cs "host" then k () s
    else Then (call (W.idna q.1) s) R fun e s => k () { s with c := { s.c with tunnelHeaders := i.2.2 ++ [(cs "Host", .str (e ++ cs ":" ++ intText q.2))] } }
theorem putKey_new {K A : Type} [DecidableEq K] (k : K) (v : A) : ∀ l : List (K × A), (∀ q ∈ l, q.1 ≠ k) → putKey k v l = l ++ [(k, v)]
  | [], _ => rfl
  | (k', v') :: l, h => by
    unfold putKey; rw [if_neg (h (k', v') (by simp)), putKey_new k v l fun q hq => h q (by simp [hq])]; rfl
theorem lower_host : lower (cs "Host") = cs "host" := by decide +kernel
theorem setTunnel_iff (i : PStr × Option Int × List (PStr × V U)) (s : CS ω U) (R : Out (Exc U) (CS ω U) β) (k : Unit → CS ω U → Prop) : SetTunnelIs W i s R k ↔ Then (setTunnel W i.1 i.2.1 i.2.2 s) R k := by
  have e : (∃ h ∈ i.2.2, lower h.1 = cs "host") ↔ (i.2.2.any fun q => lower q.1 = cs "host") = true := by simp
  unfold SetTunnelIs setTunnel Raises; stepsC
  by_cases h : i.2.2.any (fun q => lower q.1 = cs "host") = true
  · simp only [e, h, ite_true, Option.isSome_iff_ne_none]
  · have n : ∀ q ∈ i.2.2, q.1 ≠ cs "Host" := fun q hq g => h (e.1 ⟨q, hq, by rw [g]; exact lower_host⟩)
    simp only [e, h, Bool.false_eq_true, ite_false, Option.isSome_iff_ne_none, putKey_new _ _ _ n]
/-- `get_proxy_response_headers()`: None before a tunnel; else a message parsed from the lines that `_tunnel` kept. -/
def ProxyIs (_ : Unit) (s : CS ω U) (R : Out (Exc U) (CS ω U) β) (k : Option U → CS ω U → Prop) : Prop := match s.c.rawProxy with
  | none => k none s
  | some l => Then (parseLines W l s) R fun h s => k (some h) s
theorem proxy_iff (i : Unit) (s : CS ω U) (R : Out (Exc U) (CS ω U) β) (k : Option U → CS ω U → Prop) : ProxyIs W i s R k ↔ Then (proxyHeaders W s) R k := by
  unfold ProxyIs proxyHeaders; rw [then_bind, then_getH]; cases s.c.rawProxy <;> dsimp only <;> stepsC
end

end PyLean.CoreLibs.HttpMod

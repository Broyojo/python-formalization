import PyLean.CoreLibs.HttpMod.SendRows

/-! What the methods that make a request and fetch its response do, step by step. Lib/http/client.py:856-915 and 1126-1509, CPython 3.15.2. -/

namespace PyLean.CoreLibs.HttpMod

open PyLean PyLean.CoreLibs.Cli
set_option linter.unusedSectionVars false

section
variable {ω U α β : Type} (W : World ω U)

/-- `self.send(data)`, with `connect` of the class. -/
def SendCIs (data : V U) : CS ω U → Out (Exc U) (CS ω U) β → (CS ω U → Prop) → Prop := SendIs W (connect W) data
theorem sendC_congr {data : V U} {s : CS ω U} {R : Out (Exc U) (CS ω U) β} {k k' : CS ω U → Prop} (h : ∀ s, k s ↔ k' s) : SendCIs W data s R k ↔ SendCIs W data s R k' := by
  have : k = k' := funext fun s => propext (h s)
  rw [this]
theorem then_sendC (data : V U) (s : CS ω U) (R : Out (Exc U) (CS ω U) β) (k : Unit → CS ω U → Prop) : Then (sendC W data s) R k ↔ SendCIs W data s R (k ()) := by unfold SendCIs sendC; rw [send_iff]

/-! ### Headers -/

/-- The bytes of a header value: a text as Latin-1; an int in digits; what has `encode` by that, else the object itself, which must be bytes. A LF without a space or tab after it, or a CR without these or a LF, is a ValueError. -/
def HeaderValueIs (v : V U) (s : CS ω U) (R : Out (Exc U) (CS ω U) β) (k : Bytes → CS ω U → Prop) : Prop :=
  let bad (t b : Bytes) (s : CS ω U) : Prop := if ValueIllegal b then Raises R "ValueError" (cs "Invalid header value " ++ t) s else k b s
  match v with
  | .str t => Latin1Is t s R fun b s => bad (brepr b) b s
  | .int n => bad (brepr (intText n)) (intText n) s
  | .bytes b => bad (brepr b) b s
  | .none => Raises R "TypeError" (cs "expected string or bytes-like object, got 'NoneType'") s
  | .other u => if W.hasEncode u then Then (call (W.encode u "latin-1") s) R fun x s => match x with
      | .bytes b => bad (brepr b) b s
      | _ => Raises R "TypeError" (cs "~") s
    else Then (call (W.raw u) s) R fun b s => if ValueIllegal b then Then (call (W.repr u) s) R fun t s => Raises R "ValueError" (cs "Invalid header value " ++ t) s else k b s
theorem headerValue_iff (v : V U) (s : CS ω U) (R : Out (Exc U) (CS ω U) β) (k : Bytes → CS ω U → Prop) : HeaderValueIs W v s R k ↔ Then (headerValue W v s) R k := by
  unfold HeaderValueIs headerValue Raises
  cases v with
  | other u =>
    dsimp only; stepsC; simp only [valueIllegal_iff]
    by_cases h : W.hasEncode u = true
    · simp only [h, ite_true]
      refine then_congr fun x s => ?_
      cases x <;> dsimp only <;> stepsC
    · simp only [h, Bool.false_eq_true, ite_false]
  | _ => dsimp only; stepsC; try simp only [valueIllegal_iff]
/-- `putheader(name, *values)`. Only after `putrequest` and before `endheaders`. The name as ASCII, or bytes as they are, and its check; then the values, one after the other; then one line, with the values joined by CR LF and a tab. -/
def PutheaderIs (i : (PStr ⊕ Bytes) × List (V U)) (s : CS ω U) (R : Out (Exc U) (CS ω U) β) (k : Unit → CS ω U → Prop) : Prop :=
  let named (n : Bytes) (s : CS ω U) : Prop := if ¬ NameLegal n then Raises R "ValueError" (cs "Invalid header name " ++ brepr n) s
    else MapIs (fun v s k => HeaderValueIs W v s R k) i.2 s fun l s => k () { s with c := { s.c with buffer := s.c.buffer ++ [n ++ cs ": " ++ join [13, 10, 9] l] } }
  if s.c.phase ≠ .started then Raises R "CannotSendHeader" [] s
  else match i.1 with
    | .inl t => AsciiIs t s R named
    | .inr b => named b s
theorem putheader_iff (i : (PStr ⊕ Bytes) × List (V U)) (s : CS ω U) (R : Out (Exc U) (CS ω U) β) (k : Unit → CS ω U → Prop) : PutheaderIs W i s R k ↔ Then (putheader W i.1 i.2 s) R k := by
  unfold PutheaderIs putheader output Raises; stepsC
  simp only [map_iff (fun v s k => headerValue_iff W v s R k), nameLegal_iff]
  refine ite_iff Iff.rfl ?_
  cases i.1 <;> dsimp only <;> try stepsC
theorem then_putheader (n : PStr ⊕ Bytes) (l : List (V U)) (s : CS ω U) (R : Out (Exc U) (CS ω U) β) (k : Unit → CS ω U → Prop) : Then (putheader W n l s) R k ↔ PutheaderIs W (n, l) s R k := (putheader_iff W (n, l) s R k).symm

/-! ### `putrequest` -/

/-- A response of the connection whose file is gone is forgotten. -/
def forgotten (s : CS ω U) : CS ω U := match s.c.response with
  | some i => if (s.rs.getD i {}).fp = none then { s with c := { s.c with response := none } } else s
  | none => s
theorem then_forget (s : CS ω U) (R : Out (Exc U) (CS ω U) β) (k : Unit → CS ω U → Prop) : Then ((forget : C ω U Unit) s) R k ↔ k () (forgotten s) := by
  unfold forget forgotten; stepsC
  cases s.c.response with
  | none => simp
  | some i => by_cases h : (s.rs.getD i {}).fp = none <;> simp only [Option.map_some, Option.some.injEq, Option.isNone_iff_eq_none, h, ite_true, ite_false]
/-- A text as ASCII, or as IDNA if it is none. -/
def HostBytesIs (t : PStr) (s : CS ω U) (R : Out (Exc U) (CS ω U) β) (k : Bytes → CS ω U → Prop) : Prop := if ∀ c ∈ t, c < 128 then k t s else Then (call (W.idna t) s) R k
theorem then_asciiOrIdna (t : PStr) (s : CS ω U) (R : Out (Exc U) (CS ω U) β) (k : Bytes → CS ω U → Prop) : Then (asciiOrIdna W t s) R k ↔ HostBytesIs W t s R k := by
  unfold HostBytesIs asciiOrIdna; stepsC; simp only [List.all_eq_true, decide_eq_true_eq]
/-- The automatic Host header: what `urlsplit` gives as the netloc of a target that begins with 'http', without the zone of an IPv6 address. Else, or if that is empty, the host of the tunnel with its port, or that of the connection; in brackets if it has a ':'; and the port only if it is not the default one. -/
def PutHostIs (url : PStr) (s : CS ω U) (R : Out (Exc U) (CS ω U) β) (k : CS ω U → Prop) : Prop :=
  let host (v : V U) (s : CS ω U) : Prop := PutheaderIs W (.inl (cs "Host"), [v]) s R fun _ s => k s
  let own (s : CS ω U) : Prop :=
    let p := if s.c.tunnelHost.getD [] ≠ [] then (s.c.tunnelHost.getD [], s.c.tunnelPort) else (s.c.host, s.c.port)
    HostBytesIs W p.1 s R fun b s1 =>
      let port (b : Bytes) (s1 : CS ω U) : Prop := if p.2 = s.c.defaultPort then host (.bytes b) s1 else host (.str (b ++ cs ":" ++ intText p.2)) s1
      if 58 ∈ p.1 then Strip6Is (wrap6 b) s1 R port else port (wrap6 b) s1
  let net (n : PStr) (s : CS ω U) : Prop := if n ≠ [] then HostBytesIs W n s R fun b s => Strip6Is b s R fun b s => host (.bytes b) s else own s
  if (cs "http").isPrefixOf url then Then (call (W.netloc url) s) R net else net [] s
theorem putHost_iff (url : PStr) (s : CS ω U) (R : Out (Exc U) (CS ω U) β) (k : CS ω U → Prop) : PutHostIs W url s R k ↔ Then (putHost W url s) R fun _ s => k s := by
  unfold PutHostIs putHost; stepsC; simp only [then_asciiOrIdna, then_putheader]; stepsC
/-- `putrequest(method, url, skip_host, skip_accept_encoding)`. Only when idle; the state is changed before the checks. The method and the target, '/' for an empty one, are checked, and the line is made as ASCII. For HTTP/1.1 follow Host and `Accept-Encoding: identity`, unless they are to be skipped. -/
def PutrequestIs (i : PStr × PStr × Bool × Bool) (s : CS ω U) (R : Out (Exc U) (CS ω U) β) (k : Unit → CS ω U → Prop) : Prop :=
  let s0 := forgotten s
  let s := s0
  if s.c.phase ≠ .idle then Raises R "CannotSendRequest" s.c.phase.text s
  else MethodIs i.1 { s with c := { s.c with phase := .started } } R fun _ s =>
    let url := if i.2.1 = [] then cs "/" else i.2.1
    UrlIs url { s with c := { s.c with method := some i.1 } } R fun _ s =>
      EncodeRequestIs (i.1 ++ cs " " ++ url ++ cs " " ++ s0.c.vsnStr) s R fun l s =>
        let s : CS ω U := { s with c := { s.c with buffer := s.c.buffer ++ [l] } }
        let enc (s : CS ω U) : Prop := if i.2.2.2 = true then k () s else PutheaderIs W (.inl (cs "Accept-Encoding"), [.str (cs "identity")]) s R k
        if s0.c.vsn = 11 then (if i.2.2.1 = true then enc s else PutHostIs W url s R enc) else k () s
theorem putrequest_iff (i : PStr × PStr × Bool × Bool) (s : CS ω U) (R : Out (Exc U) (CS ω U) β) (k : Unit → CS ω U → Prop) : PutrequestIs W i s R k ↔ Then (putrequest W i.1 i.2.1 i.2.2.1 i.2.2.2 s) R k := by
  unfold PutrequestIs putrequest output encodeRequest EncodeRequestIs Raises; dsimp only
  have ho (url : PStr) (s : CS ω U) (k : Unit → CS ω U → Prop) : Then (putHost W url s) R k ↔ PutHostIs W url s R (k ()) := (putHost_iff W url s R (k ())).symm
  rw [then_bind, then_forget]; stepsC
  simp only [ho, then_putheader, AsciiIs]

/-! ### The body -/

/-- `len` in hexadecimal digits, CR LF, the bytes, CR LF. -/
def FrameIs (v : V U) (s : CS ω U) (R : Out (Exc U) (CS ω U) β) (k : V U → CS ω U → Prop) : Prop :=
  let out (n : Nat) (b : Bytes) (s : CS ω U) : Prop := k (.bytes (hexText n ++ [13, 10] ++ b ++ [13, 10])) s
  match v with
  | .bytes b => out b.length b s
  | .other u => Then (call (W.len u) s) R fun n s => Then (call (W.raw u) s) R fun b s => out n b s
  | .str _ => Raises R "TypeError" (cs "can't concat str to bytes") s
  | .int _ => Raises R "TypeError" (cs "object of type 'int' has no len()") s
  | .none => Raises R "TypeError" (cs "object of type 'NoneType' has no len()") s
theorem frame_iff (v : V U) (s : CS ω U) (R : Out (Exc U) (CS ω U) β) (k : V U → CS ω U → Prop) : FrameIs W v s R k ↔ Then (frame W v s) R k := by
  unfold FrameIs frame Raises; cases v <;> dsimp only <;> stepsC
/-- One item of a body: a false one is passed over; the others are sent, for HTTP/1.1 and a chunked body as one chunk. -/
def ChunkIs (chunked : Bool) (v : V U) (s : CS ω U) (R : Out (Exc U) (CS ω U) β) (k : CS ω U → Prop) : Prop :=
  Then (truthV W v s) R fun t s => if t = true then (if chunked = true ∧ s.c.vsn = 11 then FrameIs W v s R fun v s => SendCIs W v s R k else SendCIs W v s R k) else DebugCIs W (cs "Zero length chunk ignored") s R k
theorem chunk_iff (chunked : Bool) (v : V U) (s : CS ω U) (R : Out (Exc U) (CS ω U) β) (k : CS ω U → Prop) : ChunkIs W chunked v s R k ↔ Then (sendChunk W chunked v s) R fun _ s => k s := by
  unfold ChunkIs sendChunk; stepsC; simp only [frame_iff, then_sendC]
/-- `for x in ...`, by the steps of the body. -/
def LoopIs (next : C ω U (Option α)) (body : α → CS ω U → (CS ω U → Prop) → Prop) (R : Out (Exc U) (CS ω U) β) (k : CS ω U → Prop) : Nat → CS ω U → Prop
  | 0, s => Raises R "modelFuel" [] s
  | n + 1, s => Then (next s) R fun a s => (a = none → k s) ∧ ∀ x, a = some x → body x s fun s => LoopIs next body R k n s
theorem loop_iff {next : C ω U (Option α)} {m : α → C ω U Unit} {body : α → CS ω U → (CS ω U → Prop) → Prop} {R : Out (Exc U) (CS ω U) β} (h : ∀ x s k, body x s k ↔ Then (m x s) R fun _ s => k s) (k : CS ω U → Prop) :
    ∀ (n : Nat) (s : CS ω U), LoopIs next body R k n s ↔ Then (iterX next m (.py "modelFuel" []) n s) R fun _ s => k s := by
  intro n s; rw [← iter_iff]
  induction n generalizing s with
  | zero => exact Iff.rfl
  | succ n ih => unfold LoopIs IterThen; simp only [h, ih]
/-- `for chunk in self._read_readable(f)`: two texts with a debug level, and the blocks, each read when the one before has been dealt with. -/
def BlocksIs (f : V U) (body : V U → CS ω U → (CS ω U → Prop) → Prop) (s : CS ω U) (R : Out (Exc U) (CS ω U) β) (k : CS ω U → Prop) : Prop :=
  let go := LoopIs (nextBlock W f) body R k W.fuel
  DebugCIs W (cs "reading a readable") s R fun s => if f.isText W then DebugCIs W (cs "encoding file using iso-8859-1") s R go else go s
theorem blocks_iff (f : V U) {m : V U → C ω U Unit} {body : V U → CS ω U → (CS ω U → Prop) → Prop} (s : CS ω U) (R : Out (Exc U) (CS ω U) β) (h : ∀ x s k, body x s k ↔ Then (m x s) R fun _ s => k s) (k : CS ω U → Prop) : BlocksIs W f body s R k ↔ Then (forBlocks W f m s) R fun _ s => k s := by
  have e : LoopIs (nextBlock W f) body R k W.fuel = fun s => Then (iterX (nextBlock W f) m (.py "modelFuel" []) W.fuel s) R fun _ s => k s := funext fun s => propext (loop_iff h k _ s)
  unfold BlocksIs forBlocks; dsimp only; rw [e]
  simp only [then_bind, then_ite, then_pure, then_debugC]
/-- `_send_output(message_body, encode_chunked)`: the lines, forgotten first, joined by CR LF, with an empty line after them, in one `send`. Then the body, if it is not None: the blocks of a file; one item for what `memoryview` takes; else the items, or a TypeError that names the type. At the end, for HTTP/1.1 and a chunked body, the last chunk. -/
def OutputIs (body : V U) (chunked : Bool) (s : CS ω U) (R : Out (Exc U) (CS ω U) β) (k : CS ω U → Prop) : Prop :=
  SendCIs W (.bytes (join [13, 10] (s.c.buffer ++ [[], []]))) { s with c := { s.c with buffer := [] } } R fun s =>
    let last (s : CS ω U) : Prop := if chunked = true ∧ s.c.vsn = 11 then SendCIs W (.bytes (cs "0\r\n\r\n")) s R k else k s
    let chunk (v : V U) (s : CS ω U) (k : CS ω U → Prop) : Prop := ChunkIs W chunked v s R k
    if body.isNone then k s
    else if body.hasRead W then BlocksIs W body chunk s R last
    else if body.nbytes W ≠ none then chunk body s last
    else Tries (call (W.iter body) s) (fun it s => LoopIs (call (W.next it)) chunk R last W.fuel s) fun e s =>
      if isExc W e "TypeError" then Raises R "TypeError" (cs "message_body should be a bytes-like object or an iterable, got " ++ typeV W body) s else R = (.error e, s)
theorem output_iff (body : V U) (chunked : Bool) (s : CS ω U) (R : Out (Exc U) (CS ω U) β) (k : CS ω U → Prop) : OutputIs W body chunked s R k ↔ Then (sendOutput W body chunked s) R fun _ s => k s := by
  have l : (fun s : CS ω U => if chunked = true ∧ s.c.vsn = 11 then SendCIs W (.bytes (cs "0\r\n\r\n")) s R k else k s) = fun s => Then ((do
      let s ← getH
      if chunked = true ∧ s.c.vsn = 11 then sendC W (.bytes (cs "0\r\n\r\n")) else pure () : C ω U Unit) s) R fun _ s => k s := funext fun s => propext (by stepsC; simp only [then_sendC])
  unfold OutputIs sendOutput; dsimp only
  rw [then_bind, then_getH, then_bind, then_setC, then_bind, then_sendC]
  refine sendC_congr W fun s => ?_
  rw [then_ite, then_pure, then_ite, then_ite, l]; simp only [← Option.isSome_iff_ne_none]
  refine ite_iff Iff.rfl (ite_iff ?_ (ite_iff ?_ ?_))
  · rw [then_bind]; exact blocks_iff W body s R (fun x s k => chunk_iff W chunked x s R k) _
  · rw [then_bind]; exact chunk_iff ..
  · rw [then_bind, then_try]
    refine tries_iff (fun it s => ?_) fun e s => ?_
    · rw [then_bind]; exact loop_iff (fun x s k => chunk_iff W chunked x s R k) _ _ _
    by_cases h : isExc W e "TypeError" = true
    · rw [if_pos h, if_pos h]; dsimp only; unfold Raises; rw [then_errH]
    · rw [if_neg h, if_neg h]
/-- `endheaders(message_body, encode_chunked)`: only between `putrequest` and itself; the state is changed before anything is sent. -/
def EndIs (i : V U × Bool) (s : CS ω U) (R : Out (Exc U) (CS ω U) β) (k : Unit → CS ω U → Prop) : Prop :=
  if s.c.phase = .started then OutputIs W i.1 i.2 { s with c := { s.c with phase := .sent } } R (k ()) else Raises R "CannotSendHeader" [] s
theorem end_iff (i : V U × Bool) (s : CS ω U) (R : Out (Exc U) (CS ω U) β) (k : Unit → CS ω U → Prop) : EndIs W i s R k ↔ Then (endheaders W i.1 i.2 s) R k := by
  unfold EndIs endheaders Raises; stepsC; simp only [output_iff]
/-- `_get_content_length(body, method)`: for None 0 with a method that expects a body, PATCH, POST or PUT in any case of letters, else None; None for a file; the number of bytes for what `memoryview` takes; the number of characters of a str; else None. -/
def LengthIs (body : V U) (method : PStr) (r : Option Nat) : Prop :=
  (body = .none → r = if upper method = cs "PATCH" ∨ upper method = cs "POST" ∨ upper method = cs "PUT" then some 0 else none) ∧
  (body ≠ .none → (body.hasRead W = true → r = none) ∧ (body.hasRead W = false → (∀ n, body.nbytes W = some n → r = some n) ∧ (body.nbytes W = none → (∀ t, body = .str t → r = some t.length) ∧ ((∀ t, body ≠ .str t) → r = none))))
theorem length_iff (body : V U) (method : PStr) (r : Option Nat) : LengthIs W body method r ↔ r = contentLength W body method := by
  unfold LengthIs contentLength
  cases body with
  | none => simp
  | bytes b => simp [V.hasRead, V.nbytes]
  | str t => simp [V.hasRead, V.nbytes]
  | int n => simp [V.hasRead, V.nbytes]
  | other u =>
    cases h : W.hasRead u <;> cases g : W.nbytes u <;> simp [V.hasRead, V.nbytes, h, g]
/-- How `_send_request` frames the body. With a Content-Length among the headers nothing is added, and it is not chunked; with a Transfer-Encoding `encode_chunked` says whether it is; else the length is found out, and written, or if that fails for a body, `Transfer-Encoding: chunked`, and it is. -/
def FramedIs (method : PStr) (body : V U) (hs : List (PStr × V U)) (chunked : Bool) (s : CS ω U) (R : Out (Exc U) (CS ω U) β) (k : Bool → CS ω U → Prop) : Prop :=
  if ∃ q ∈ hs, lower q.1 = cs "content-length" then k false s
  else if ∃ q ∈ hs, lower q.1 = cs "transfer-encoding" then k chunked s
  else ∀ r, LengthIs W body method r → match r with
    | some n => PutheaderIs W (.inl (cs "Content-Length"), [.str (intText n)]) s R fun _ s => k false s
    | none => if body.isNone then k false s else
      let te (s : CS ω U) : Prop := PutheaderIs W (.inl (cs "Transfer-Encoding"), [.str (cs "chunked")]) s R fun _ s => k true s
      if s.c.debug > 0 then Then (percentR W body s) R fun t s => Then (call (W.print (cs "Unable to determine size of " ++ t)) s) R fun _ s => te s else te s
theorem framed_iff (method : PStr) (body : V U) (hs : List (PStr × V U)) (chunked : Bool) (s : CS ω U) (R : Out (Exc U) (CS ω U) β) (k : Bool → CS ω U → Prop) : FramedIs W method body hs chunked s R k ↔ Then (framed W method body hs chunked s) R k := by
  have g (name : String) : (∃ q ∈ hs, lower q.1 = cs name) ↔ cs name ∈ hs.map fun q => lower q.1 := by simp
  unfold FramedIs framed; dsimp only; simp only [g, length_iff, forall_eq]; rw [then_ite, then_ite, then_pure, then_pure]
  refine ite_iff Iff.rfl (ite_iff Iff.rfl ?_)
  cases contentLength W body method <;> dsimp only <;> stepsC <;> simp only [then_putheader]
/-- Then the headers, in order; a text as the body in Latin-1; and `endheaders`. -/
def DeliverIs (body : V U) (hs : List (PStr × V U)) (chunked : Bool) (s : CS ω U) (R : Out (Exc U) (CS ω U) β) (k : Unit → CS ω U → Prop) : Prop :=
  EachIs (fun q s k => PutheaderIs W (.inl q.1, [q.2]) s R fun _ s => k s) hs s fun s => match body with
    | .str t => EncodeNamedIs (t, cs "body") s R fun b s => EndIs W (.bytes b, chunked) s R k
    | b => EndIs W (b, chunked) s R k
theorem deliver_iff (body : V U) (hs : List (PStr × V U)) (chunked : Bool) (s : CS ω U) (R : Out (Exc U) (CS ω U) β) (k : Unit → CS ω U → Prop) : DeliverIs W body hs chunked s R k ↔ Then (deliver W body hs chunked s) R k := by
  unfold DeliverIs deliver
  rw [then_bind, each_iff (m := fun q : PStr × V U => putheader W (.inl q.1) [q.2]) (fun q s k => (then_putheader W _ _ s R fun _ s => k s).symm)]
  refine then_congr fun _ s => ?_
  cases body with
  | str t => dsimp only; rw [then_bind, encodeNamed_iff]; exact then_congr fun b s => end_iff W (.bytes b, chunked) s R k
  | none => exact end_iff W (.none, chunked) s R k
  | bytes b => exact end_iff W (.bytes b, chunked) s R k
  | int b => exact end_iff W (.int b, chunked) s R k
  | other b => exact end_iff W (.other b, chunked) s R k
/-- `_send_request`: `putrequest`, which leaves Host and Accept-Encoding out if they are among the headers, in any case of letters; the framing; and the rest. -/
def RequestIs (i : PStr × PStr × V U × List (PStr × V U) × Bool) (s : CS ω U) (R : Out (Exc U) (CS ω U) β) (k : Unit → CS ω U → Prop) : Prop :=
  PutrequestIs W (i.1, i.2.1, decide (∃ q ∈ i.2.2.2.1, lower q.1 = cs "host"), decide (∃ q ∈ i.2.2.2.1, lower q.1 = cs "accept-encoding")) s R fun _ s =>
    FramedIs W i.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2 s R fun c s => DeliverIs W i.2.2.1 i.2.2.2.1 c s R k
theorem request_iff (i : PStr × PStr × V U × List (PStr × V U) × Bool) (s : CS ω U) (R : Out (Exc U) (CS ω U) β) (k : Unit → CS ω U → Prop) : RequestIs W i s R k ↔ Then (sendRequest W i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2 s) R k := by
  have g (name : String) : (∃ q ∈ i.2.2.2.1, lower q.1 = cs name) ↔ cs name ∈ i.2.2.2.1.map fun q => lower q.1 := by simp
  unfold RequestIs sendRequest; simp only [g]
  rw [then_bind, putrequest_iff]
  refine then_congr fun _ s => ?_
  rw [then_bind, framed_iff]
  exact then_congr fun c s => deliver_iff ..

/-! ### `getresponse` -/

/-- A new response for the socket: `makefile` first, without a socket an AttributeError; it is told the debug level and the method. -/
def MakeRespIs (debug : Int) (s : CS ω U) (R : Out (Exc U) (CS ω U) β) (k : Nat → CS ω U → Prop) : Prop := match s.c.sock with
  | some u => Then ((newResp W u debug s.c.method : C ω U (Resp U)) s) R fun r s => k s.rs.length { s with rs := s.rs ++ [r] }
  | none => Raises R "AttributeError" (cs "'NoneType' object has no attribute 'makefile'") s
theorem makeResp_iff (debug : Int) (s : CS ω U) (R : Out (Exc U) (CS ω U) β) (k : Nat → CS ω U → Prop) : MakeRespIs W debug s R k ↔ Then (makeResp W debug s) R k := by
  unfold MakeRespIs makeResp Raises; rw [then_bind, then_getH]; cases s.c.sock <;> dsimp only <;> stepsC
/-- `getresponse()`. Only after a request, and when no response is open. The response is made and begun, with the limit on headers of the connection; a ConnectionError of that closes the connection too. Then the connection is idle; it is closed if the response says so, else it keeps the response. Every exception, also of that closing, closes the response and goes on. -/
def GetresponseIs (_ : Unit) (s : CS ω U) (R : Out (Exc U) (CS ω U) β) (k : Nat → CS ω U → Prop) : Prop :=
  let s := forgotten s
  if s.c.phase = .sent ∧ s.c.response = none then
    MakeRespIs W (max s.c.debug 0) s R fun i s1 => ∀ R1 : Out (Exc U) (CS ω U) Nat,
      Tries (onResp i (begin W s.c.maxHeaders) s1) (fun _ s =>
          let s : CS ω U := { s with c := { s.c with phase := .idle } }
          if (s.rs.getD i {}).willClose = some true then ConnCloseIs W s R1 fun s => R1 = (.ok i, s) else R1 = (.ok i, { s with c := { s.c with response := some i } }))
        (fun e s => if isExc W e "ConnectionError" then ConnCloseIs W s R1 fun s => R1 = (.error e, s) else R1 = (.error e, s)) →
      Tries R1 k fun e s => Then (onResp i (closeR W) s) R fun _ s => R = (.error e, s)
  else Raises R "ResponseNotReady" s.c.phase.text s
theorem getresponse_iff (i : Unit) (s : CS ω U) (R : Out (Exc U) (CS ω U) β) (k : Nat → CS ω U → Prop) : GetresponseIs W i s R k ↔ Then (getresponse W s) R k := by
  unfold GetresponseIs getresponse; rw [then_bind, then_forget]; dsimp only
  generalize forgotten s = s
  rw [then_bind, then_getH, then_ite]
  by_cases h : s.c.phase = .sent ∧ s.c.response = none
  · rw [if_pos h, if_neg (by simp [h.1, h.2]), then_bind, makeResp_iff]
    have e : (if s.c.debug > 0 then s.c.debug else 0) = max s.c.debug 0 := by split <;> omega
    rw [e]
    refine then_congr fun i s1 => ?_
    have key (R1 : Out (Exc U) (CS ω U) Nat) : Tries (onResp i (begin W s.c.maxHeaders) s1) (fun _ s =>
          let s : CS ω U := { s with c := { s.c with phase := .idle } }
          if (s.rs.getD i {}).willClose = some true then ConnCloseIs W s R1 fun s => R1 = (.ok i, s) else R1 = (.ok i, { s with c := { s.c with response := some i } }))
        (fun e s => if isExc W e "ConnectionError" then ConnCloseIs W s R1 fun s => R1 = (.error e, s) else R1 = (.error e, s)) ↔ R1 = (do
      tryX (onResp i (begin W s.c.maxHeaders)) fun e => if isExc W e "ConnectionError" then some (do connClose W; raise e) else none
      setC fun c => { c with phase := .idle }
      let s ← getH
      if (s.rs.getD i {}).willClose = some true then connClose W
      else setC fun c => { c with response := some i }
      pure i : C ω U Nat) s1 := by
      rw [← then_last, then_bind, then_try]
      refine tries_iff (fun _ s => ?_) fun e s => ?_
      · dsimp only; stepsC; simp only [then_connClose]
      · by_cases h : isExc W e "ConnectionError" = true
        · rw [if_pos h, if_pos h]; dsimp only; stepsC; simp only [then_connClose]
        · rw [if_neg h, if_neg h]
    simp only [key, forall_eq]
    unfold orClose; rw [then_try]
    exact tries_iff (fun _ _ => Iff.rfl) fun e s => by dsimp only; stepsC
  · rw [if_neg h, if_pos (by by_cases a : s.c.phase = .sent <;> simp_all [Option.isSome_iff_ne_none]), then_errH]; rfl
end

end PyLean.CoreLibs.HttpMod

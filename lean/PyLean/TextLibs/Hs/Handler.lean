import PyLean.TextLibs.Sl.Auth
import PyLean.UnicodeObj.SrRepr

/-! Lib/http/server.py, CPython 3.15.2: of BaseHTTPRequestHandler the loop over the requests, the head of the answer, and the texts of the log (:415-476, :531-587, :614-638, :681-708). The frame is that of Pdb/Out.lean, Ut/Base.lean and Sl/Text.lean. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Hs

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### What the functions share -/
/-- The members of http.HTTPStatus (Lib/http/__init__.py), an enum of ints: `cls "HTTPStatus.OK"` is the member OK. -/
def statuses : List (String × Int) := [("CONTINUE", 100), ("SWITCHING_PROTOCOLS", 101), ("PROCESSING", 102), ("EARLY_HINTS", 103), ("OK", 200), ("CREATED", 201), ("ACCEPTED", 202), ("NON_AUTHORITATIVE_INFORMATION", 203), ("NO_CONTENT", 204), ("RESET_CONTENT", 205), ("PARTIAL_CONTENT", 206), ("MULTI_STATUS", 207), ("ALREADY_REPORTED", 208), ("IM_USED", 226), ("MULTIPLE_CHOICES", 300), ("MOVED_PERMANENTLY", 301), ("FOUND", 302), ("SEE_OTHER", 303), ("NOT_MODIFIED", 304), ("USE_PROXY", 305), ("TEMPORARY_REDIRECT", 307), ("PERMANENT_REDIRECT", 308), ("BAD_REQUEST", 400), ("UNAUTHORIZED", 401), ("PAYMENT_REQUIRED", 402), ("FORBIDDEN", 403), ("NOT_FOUND", 404), ("METHOD_NOT_ALLOWED", 405), ("NOT_ACCEPTABLE", 406), ("PROXY_AUTHENTICATION_REQUIRED", 407), ("REQUEST_TIMEOUT", 408), ("CONFLICT", 409), ("GONE", 410), ("LENGTH_REQUIRED", 411), ("PRECONDITION_FAILED", 412), ("CONTENT_TOO_LARGE", 413), ("URI_TOO_LONG", 414), ("UNSUPPORTED_MEDIA_TYPE", 415), ("RANGE_NOT_SATISFIABLE", 416), ("EXPECTATION_FAILED", 417), ("IM_A_TEAPOT", 418), ("MISDIRECTED_REQUEST", 421), ("UNPROCESSABLE_CONTENT", 422), ("LOCKED", 423), ("FAILED_DEPENDENCY", 424), ("TOO_EARLY", 425), ("UPGRADE_REQUIRED", 426), ("PRECONDITION_REQUIRED", 428), ("TOO_MANY_REQUESTS", 429), ("REQUEST_HEADER_FIELDS_TOO_LARGE", 431), ("UNAVAILABLE_FOR_LEGAL_REASONS", 451), ("INTERNAL_SERVER_ERROR", 500), ("NOT_IMPLEMENTED", 501), ("BAD_GATEWAY", 502), ("SERVICE_UNAVAILABLE", 503), ("GATEWAY_TIMEOUT", 504), ("HTTP_VERSION_NOT_SUPPORTED", 505), ("VARIANT_ALSO_NEGOTIATES", 506), ("INSUFFICIENT_STORAGE", 507), ("LOOP_DETECTED", 508), ("NOT_EXTENDED", 510), ("NETWORK_AUTHENTICATION_REQUIRED", 511)]
def statusOf : V → Option Int | .meth n => (statuses.find? fun p => cs ("HTTPStatus." ++ p.1) = n).map (·.2) | _ => none
/-- The number in a value: of an int, a bool or a member of HTTPStatus -/
def numC (v : V) : Option Int := (statusOf v).or (numOf v)
def realX (k : Kinds) (i : Nat) (v : V) : X := typeX (cs "format argument " ++ (Bd.num i ++ (cs ": %d requires a real number, not " ++ k.fullOf v)))
/-- `%d` for the i-th argument of a format: a float loses its fraction. -/
def intText (k : Kinds) (i : Nat) (v : V) : M T := match numC v with
  | some n => numT n
  | none => match fltOf v with
    | some x => (match fltInt x with | .ok n => numT n | .error e => raise e)
    | none => raise (realX k i v)
def IntText {β : Type} (k : Kinds) (i : Nat) (v : V) (s : S) (y : R β) (K : T → Prop) : Prop := (∀ n, numC v = some n → IsNumT n s y K) ∧ (numC v = none →
  (∀ x, fltOf v = some x → ∀ r, FltInt x r → (∀ n, r = .ok n → IsNumT n s y K) ∧ ∀ e, r = .error e → y = (.error e, s)) ∧
  (fltOf v = none → y = (.error (typeX (cs "format argument " ++ (Bd.num i ++ (cs ": %d requires a real number, not " ++ k.fullOf v)))), s)))
theorem intText_iff {β : Type} {c i v w s} {y : R β} {K} {k : T → S → R β} (h : ∀ t, K t ↔ y = k t s) : IntText c i v s y K ↔ y = Then (intText c i v w s) k := by
  have num : ∀ n, IsNumT n s y K ↔ y = Then (numT n w s) k := fun n => by
    unfold IsNumT; rw [show numT n = if Long n then raise limitX else pure (Bd.num n) from rfl, ite_run, then_ite]; exact if_iff Iff.rfl (h _)
  unfold IntText intText; cases numC v with
  | some n => exact Iff.trans ⟨fun l => l.1 n rfl, fun l => ⟨fun _ q => (by cases q; exact l), fun q => by cases q⟩⟩ (num n)
  | none =>
    refine Iff.trans ⟨fun l => l.2 rfl, fun l => ⟨fun _ q => (by cases q), fun _ => l⟩⟩ ?_
    dsimp only; cases fltOf v with
    | none => exact ⟨fun l => l.2 rfl, fun l => ⟨fun _ q => (by cases q), fun _ => l⟩⟩
    | some x =>
      refine Iff.trans ⟨fun l => l.1 x rfl, fun l => ⟨fun _ q => (by cases q; exact l), fun q => by cases q⟩⟩ ?_
      rw [one_iff fun _ => fltInt_iff]; dsimp only
      cases fltInt x with
      | ok n => exact Iff.trans ⟨fun l => l.1 n rfl, fun l => ⟨fun _ q => (by cases q; exact l), fun _ q => by cases q⟩⟩ (num n)
      | error e => exact ⟨fun l => l.2 e rfl, fun l => ⟨fun _ q => (by cases q), fun _ q => by cases q; exact l⟩⟩
def latin1 (t : T) : Except X T := encodeBy "latin-1" "ordinal not in range(256)" (· < 256) id t
def latinM (t : T) : M T := fun _ s => (latin1 t, s)
/-- `t.encode('latin-1', 'strict')`: the characters under 256 are their bytes. -/
def Latin {β : Type} (t : T) (s : S) (y : R β) (K : T → Prop) : Prop := ∀ x, EncodeBy "latin-1" "ordinal not in range(256)" (· < 256) id t x → On (x, s) y fun b _ => K b
theorem latin_iff {β : Type} {t w s} {y : R β} {K} {k : T → S → R β} (h : ∀ b, K b ↔ y = k b s) : Latin t s y K ↔ y = Then (latinM t w s) k := by
  unfold Latin; rw [one_iff fun _ => encodeBy_iff]; exact x_iff h
/-- `a != b` for a text b: two plain values are compared, an object is asked. -/
def neM (a : V) (b : T) : M V := if plain a = true then pure (.bool (!sameV a (.str b))) else call "!=" [a, .str b]
/-- `self.request_version != 'HTTP/0.9'` is false. -/
def isOld (o : V) : M Bool := do let b ← truthM (← neM (← readP o "request_version") (cs "HTTP/0.9")); return !b
def IsOld {β : Type} (o : V) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := ReadP o "request_version" w s y fun v s =>
  (plain v = true → (v = .str (cs "HTTP/0.9") → K true s) ∧ (¬v = .str (cs "HTTP/0.9") → K false s)) ∧ (¬plain v = true → On (w.ask "!=" [v, .str (cs "HTTP/0.9")] s) y fun b s => Truth b w s y fun b s => K (!b) s)
theorem isOld_iff {β : Type} {o w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : IsOld o w s y K ↔ y = Then (isOld o w s) k := by
  unfold IsOld isOld neM; sl0
  refine readP_iff fun v s => ?_
  refine if_iff ?_ (on_iff fun _ _ => truth_iff fun _ _ => h _ _)
  have e : sameV v (.str (cs "HTTP/0.9")) = decide (v = .str (cs "HTTP/0.9")) := by unfold sameV; cases v <;> simp [numOf]
  have tr : ∀ b : Bool, truthM (V.bool b) w s = (.ok b, s) := fun b => rfl
  refine (if_iff (h _ _) (h _ _)).trans ?_
  rw [tr, then_ok, e]; by_cases q : v = .str (cs "HTTP/0.9")
  · rw [if_pos q, decide_eq_true q]; rfl
  · rw [if_neg q, decide_eq_false q]; rfl
/-- `if not hasattr(self, n): self.n = []` -/
def ensure (o : V) (n : String) : M V := do if (← hasM o n) = false then do let l ← newM 0 .nil; setV o n l else return .none
def Ensured {β : Type} (o : V) (n : String) (w : World) (s : S) (y : R β) (K : S → Prop) : Prop := Has o n w s y fun b s => (b = false → Put o n (newV s 0 .nil) w s y K) ∧ (¬b = false → K s)
theorem ensured_iff {β : Type} {o n w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K s ↔ y = k v s) : Ensured o n w s y K ↔ y = Then (ensure o n w s) k := by
  unfold Ensured ensure; sl0; exact has_iff fun _ _ => if_iff (put_iff h) (h _ _)
/-- The first member of v, `v[0]`: of a tuple or list, of a text its first character, of bytes a number; an object is asked. -/
def firstX (c : String) : X := builtinX "IndexError" ["LookupError"] (cs (c ++ " index out of range"))
def rawX (b : T) : X := if b = cs "bytearray" then firstX "bytearray" else builtinX "IndexError" ["LookupError"] (cs "index out of range")
def firstM (v : V) : M V := match v with
  | .str [] => raise (firstX "string")
  | .str (c :: _) => return .str [c]
  | .nil => raise (firstX "tuple")
  | .cons a _ => return a
  | .dict (.cons (.meth b) (.cons (.str []) .nil)) => raise (rawX b)
  | .dict (.cons (.meth _) (.cons (.str (c :: _)) .nil)) => return .int c
  | .dict (.dict .nil) => raise (firstX "list")
  | .dict (.dict (.cons a _)) => return a
  | v => itemGet v (.int 0)
def First {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := match v with
  | .str [] => y = (.error (builtinX "IndexError" ["LookupError"] (cs "string index out of range")), s)
  | .str (c :: _) => K (.str [c]) s
  | .nil => y = (.error (builtinX "IndexError" ["LookupError"] (cs "tuple index out of range")), s)
  | .cons a _ => K a s
  | .dict (.cons (.meth b) (.cons (.str []) .nil)) => y = (.error (rawX b), s)
  | .dict (.cons (.meth _) (.cons (.str (c :: _)) .nil)) => K (.int c) s
  | .dict (.dict .nil) => y = (.error (builtinX "IndexError" ["LookupError"] (cs "list index out of range")), s)
  | .dict (.dict (.cons a _)) => K a s
  | v => ItemGet v (.int 0) w s y K
theorem first_iff {β : Type} {v w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : First v w s y K ↔ y = Then (firstM v w s) k := by
  unfold First firstM; split <;> first | rfl | exact h _ _ | exact itemGet_iff h
macro "hs1" : tactic => `(tactic| first
  | with_reducible refine isOld_iff fun _ _ => ?_
  | with_reducible refine ensured_iff fun _ _ => ?_
  | with_reducible refine latin_iff fun _ => ?_
  | with_reducible refine intText_iff fun _ => ?_
  | with_reducible refine first_iff fun _ _ => ?_
  | with_reducible refine itemGet_iff fun _ _ => ?_
  | with_reducible refine lower_iff fun _ _ => ?_
  | with_reducible refine lenB_iff fun _ _ => ?_
  | sl1)
macro "hs" : tactic => `(tactic| ((try sl0); repeat' hs1))

/-! ### send_response_only, send_header, end_headers, flush_headers (:544-587) -/
/-- `self.n.append(v)`, where v is made behind the reading of append -/
def appendM (o : V) (n : String) (v : M V) : M V := do let p ← readP (← readP o n) "append"; callV p [← v]
abbrev CodeArgs := Kinds × V × V × Option V
/-- The phrase for a code: `self.responses[code][0]` when it is there, else '' -/
def phrase (o code : V) : M V := do
  let t ← readP o "responses"
  if (← inM code t) = true then do firstM (← itemGet (← readP o "responses") code) else return st ""
def respondOnly (a : CodeArgs) : M V := do
  let (k, o, code, msg) := a
  if (← isOld o) = false then do
    let m ← (if dflt msg .none = .none then phrase o code else return dflt msg .none : M V)
    let _ ← ensure o "_headers_buffer"
    let _ ← appendM o "_headers_buffer" (do
      let p ← strM (← readP o "protocol_version"); let c ← intText k 2 code; let m ← strM m
      return bytesV (← latinM (p ++ 32 :: (c ++ 32 :: (m ++ [13, 10])))))
    return .none
  else return .none
def Phrase {β : Type} (o code : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := ReadP o "responses" w s y fun t s => InAt code t w s y fun b s =>
  (b = true → ReadP o "responses" w s y fun t s => ItemGet t code w s y fun r s => First r w s y K) ∧ (¬b = true → K (.str (cs "")) s)
theorem phrase_iff {β : Type} {o c w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Phrase o c w s y K ↔ y = Then (phrase o c w s) k := by
  unfold Phrase phrase; sl0; exact readP_iff fun _ _ => in_iff fun _ _ => if_iff (readP_iff fun _ _ => itemGet_iff fun _ _ => first_iff h) (h _ _)
def RespondOnlyAt (a : CodeArgs) (w : World) (s : S) (y : R V) : Prop := ∀ msg, Arg a.2.2.2 .none msg → IsOld a.2.1 w s y fun b s => (b = false →
  let Go : V → S → Prop := fun m s => Ensured a.2.1 "_headers_buffer" w s y fun s => ReadP a.2.1 "_headers_buffer" w s y fun l s => ReadP l "append" w s y fun p s => ReadP a.2.1 "protocol_version" w s y fun v s => Str v w s y fun v s =>
    IntText a.1 2 a.2.2.1 s y fun c => Str m w s y fun m s => Latin (v ++ 32 :: (c ++ 32 :: (m ++ [13, 10]))) s y fun b => Called p [bytesV b] [] w s y fun _ s => y = (.ok .none, s)
  (msg = .none → Phrase a.2.1 a.2.2.1 w s y Go) ∧ (¬msg = .none → Go msg s)) ∧ (¬b = false → y = (.ok .none, s))
theorem respondOnly_iff {a w s y} : RespondOnlyAt a w s y ↔ y = respondOnly a w s := by
  unfold RespondOnlyAt respondOnly appendM; rw [one_iff fun _ => arg_iff]; sl0
  refine isOld_iff fun _ _ => if_iff (if_iff (phrase_iff fun _ _ => ?_) ?_) Iff.rfl <;> hs
abbrev HeadArgs := V × V × V × Option V
/-- What a Connection header does to close_connection; value.lower() is asked again behind a first no. -/
def connection (o value : V) : M V := do
  if (← truthM (← eqM (← lowerM value) (st "close"))) = true then setV o "close_connection" (.bool true)
  else do if (← truthM (← eqM (← lowerM value) (st "keep-alive"))) = true then setV o "close_connection" (.bool false) else return .none
def headerTail (o key value : V) : M V := do
  if (← truthM (← eqM (← lowerM key) (st "connection"))) = true then do let _ ← connection o value; return .none else return .none
def sendHeader (a : HeadArgs) : M V := do
  let (o, key, value, extra) := a
  if (← isOld o) = false then do
    let _ ← ensure o "_headers_buffer"
    let _ ← appendM o "_headers_buffer" (do let k ← strM key; let v ← strM value; return bytesV (← latinM (k ++ 58 :: 32 :: (v ++ [13, 10]))))
    let _ ← ensure o "_default_response_headers"
    if (← truthM (dflt extra (.bool false))) = false then do let _ ← appendM o "_default_response_headers" (return V.list [key, value]); headerTail o key value
    else headerTail o key value
  else headerTail o key value
def Lowered {β : Type} (v : V) (t : String) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := Lower v w s y fun l s => Compared l (.str (cs t)) w s y fun b s => Truth b w s y K
def HeaderTail (o key value : V) (w : World) (s : S) (y : R V) : Prop := Lowered key "connection" w s y fun b s => (b = true → Lowered value "close" w s y fun b s =>
    (b = true → Put o "close_connection" (.bool true) w s y fun s => y = (.ok .none, s)) ∧ (¬b = true → Lowered value "keep-alive" w s y fun b s =>
    (b = true → Put o "close_connection" (.bool false) w s y fun s => y = (.ok .none, s)) ∧ (¬b = true → y = (.ok .none, s)))) ∧ (¬b = true → y = (.ok .none, s))
theorem headerTail_iff {o k v w s y} : HeaderTail o k v w s y ↔ y = headerTail o k v w s := by unfold HeaderTail headerTail connection Lowered; hs
def SendHeaderAt (a : HeadArgs) (w : World) (s : S) (y : R V) : Prop := ∀ extra, Arg a.2.2.2 (.bool false) extra → IsOld a.1 w s y fun b s => (b = false →
  Ensured a.1 "_headers_buffer" w s y fun s => ReadP a.1 "_headers_buffer" w s y fun l s => ReadP l "append" w s y fun p s => Str a.2.1 w s y fun k s => Str a.2.2.1 w s y fun v s => Latin (k ++ 58 :: 32 :: (v ++ [13, 10])) s y fun b =>
  Called p [bytesV b] [] w s y fun _ s => Ensured a.1 "_default_response_headers" w s y fun s => Truth extra w s y fun b s =>
    (b = false → ReadP a.1 "_default_response_headers" w s y fun l s => Meth l "append" [V.list [a.2.1, a.2.2.1]] w s y fun _ s => HeaderTail a.1 a.2.1 a.2.2.1 w s y) ∧ (¬b = false → HeaderTail a.1 a.2.1 a.2.2.1 w s y)) ∧ (¬b = false → HeaderTail a.1 a.2.1 a.2.2.1 w s y)
theorem sendHeader_iff {a w s y} : SendHeaderAt a w s y ↔ y = sendHeader a w s := by
  unfold SendHeaderAt sendHeader appendM Meth; rw [one_iff fun _ => arg_iff]; hs <;> exact headerTail_iff
def endHeaders (o : V) : M V := do if (← isOld o) = false then do let _ ← meth (← readP o "_headers_buffer") "append" [bytesV [13, 10]]; let _ ← meth o "flush_headers"; return .none else return .none
def EndHeadersAt (o : V) (w : World) (s : S) (y : R V) : Prop := IsOld o w s y fun b s => (b = false → ReadP o "_headers_buffer" w s y fun l s => Meth l "append" [bytesV [13, 10]] w s y fun _ s => Meth o "flush_headers" [] w s y fun _ s => y = (.ok .none, s)) ∧ (¬b = false → y = (.ok .none, s))
theorem endHeaders_iff {o w s y} : EndHeadersAt o w s y ↔ y = endHeaders o w s := by unfold EndHeadersAt endHeaders; hs
/-- `b''.join(l)`; i counts the members before l. -/
def noBytesX (k : Kinds) (i : Nat) (v : V) : X := typeX (cs "sequence item " ++ (Bd.num i ++ (cs ": expected a bytes-like object, " ++ (cut80 (k.of v) ++ cs " found"))))
def joinB (k : Kinds) : Nat → List V → M T | _, [] => return [] | i, v :: l => match rawOf k v with | some t => do let r ← joinB k (i + 1) l; return t ++ r | none => raise (noBytesX k i v)
def JoinB {β : Type} (k : Kinds) (s : S) (y : R β) : Nat → List V → (T → Prop) → Prop
  | _, [], K => K []
  | i, v :: l, K => (∀ t, rawOf k v = some t → JoinB k s y (i + 1) l fun r => K (t ++ r)) ∧
    (rawOf k v = none → y = (.error (typeX (cs "sequence item " ++ (Bd.num i ++ (cs ": expected a bytes-like object, " ++ (cut80 (k.of v) ++ cs " found"))))), s))
theorem joinB_iff {β : Type} {c w s} {y : R β} : ∀ {l i K} {k : T → S → R β}, (∀ t, K t ↔ y = k t s) → (JoinB c s y i l K ↔ y = Then (joinB c i l w s) k)
  | [], _, _, _, h => h _
  | v :: l, i, K, k, h => by
    unfold JoinB joinB; cases rawOf c v with
    | none => exact ⟨fun l => l.2 rfl, fun l => ⟨fun _ q => (by cases q), fun _ => l⟩⟩
    | some t =>
      refine Iff.trans ⟨fun l => l.1 t rfl, fun l => ⟨fun _ q => (by cases q; exact l), fun q => by cases q⟩⟩ ?_
      dsimp only; rw [bind_run, then_then]; exact joinB_iff fun r => h _
def flushHeaders (a : Kinds × V) : M V := do
  let o := a.2
  if (← hasM o "_headers_buffer") = true then do
    let p ← readP (← readP o "wfile") "write"
    let t ← joinB a.1 0 (← iterJ (← readP o "_headers_buffer"))
    let _ ← callV p [bytesV t]; let l ← newM 0 .nil; let _ ← setV o "_headers_buffer" l
    if (← hasM o "_default_response_headers") = true then do let l ← newM 0 .nil; let _ ← setV o "_default_response_headers" l; return .none else return .none
  else do if (← hasM o "_default_response_headers") = true then do let l ← newM 0 .nil; let _ ← setV o "_default_response_headers" l; return .none else return .none
def FlushHeadersAt (a : Kinds × V) (w : World) (s : S) (y : R V) : Prop :=
  let Rest : S → Prop := fun s => Has a.2 "_default_response_headers" w s y fun b s => (b = true → Put a.2 "_default_response_headers" (newV s 0 .nil) w s y fun s => y = (.ok .none, s)) ∧ (¬b = true → y = (.ok .none, s))
  Has a.2 "_headers_buffer" w s y fun b s => (b = true → ReadP a.2 "wfile" w s y fun f s => ReadP f "write" w s y fun p s => ReadP a.2 "_headers_buffer" w s y fun l s => IterJ l w s y fun l s => JoinB a.1 s y 0 l fun t => Called p [bytesV t] [] w s y fun _ s => Put a.2 "_headers_buffer" (newV s 0 .nil) w s y Rest) ∧ (¬b = true → Rest s)
theorem flushHeaders_iff {a w s y} : FlushHeadersAt a w s y ↔ y = flushHeaders a w s := by
  unfold FlushHeadersAt flushHeaders; sl0
  refine has_iff fun _ _ => if_iff (readP_iff fun _ _ => readP_iff fun _ _ => readP_iff fun _ _ => iterJ_iff fun _ _ => joinB_iff fun _ => called_iff fun _ _ => put_iff fun _ _ => ?_) ?_
  all_goals exact has_iff fun _ _ => if_iff (put_iff fun _ _ => Iff.rfl) Iff.rfl

/-! ### send_response, handle_expect_100, version_string, date_time_string (:415-431, :531-542, :681-689) -/
def respond (a : V × V × Option V) : M V := do
  let (o, code, msg) := a
  let _ ← meth o "log_request" [code]; let _ ← meth o "send_response_only" [code, dflt msg .none]
  let p ← readP o "send_header"; let v ← meth o "version_string"; let _ ← callV p [st "Server", v]
  let p ← readP o "send_header"; let v ← meth o "date_time_string"; let _ ← callV p [st "Date", v]
  return .none
def RespondAt (a : V × V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ msg, Arg a.2.2 .none msg → Meth a.1 "log_request" [a.2.1] w s y fun _ s => Meth a.1 "send_response_only" [a.2.1, msg] w s y fun _ s =>
  ReadP a.1 "send_header" w s y fun p s => Meth a.1 "version_string" [] w s y fun v s => Called p [.str (cs "Server"), v] [] w s y fun _ s => ReadP a.1 "send_header" w s y fun p s => Meth a.1 "date_time_string" [] w s y fun v s => Called p [.str (cs "Date"), v] [] w s y fun _ s => y = (.ok .none, s)
theorem respond_iff {a w s y} : RespondAt a w s y ↔ y = respond a w s := by unfold RespondAt respond; rw [one_iff fun _ => arg_iff]; sl
def expect100 (o : V) : M V := do let _ ← meth o "send_response_only" [cls "HTTPStatus.CONTINUE"]; let _ ← meth o "end_headers"; return .bool true
def Expect100At (o : V) (w : World) (s : S) (y : R V) : Prop := Meth o "send_response_only" [.meth (cs "HTTPStatus.CONTINUE")] w s y fun _ s => Meth o "end_headers" [] w s y fun _ s => y = (.ok (.bool true), s)
theorem expect100_iff {o w s y} : Expect100At o w s y ↔ y = expect100 o w s := by unfold Expect100At expect100; sl
def versionString (o : V) : M V := do let a ← plusM (← readP o "server_version") (st " "); plusM a (← readP o "sys_version")
theorem plus_last {a b w s} {y : R V} : (Plus a b w s y fun v s => y = (.ok v, s)) ↔ y = plusM a b w s := (plus_iff (k := fun v s => (.ok v, s)) fun _ _ => Iff.rfl).trans (by rw [then_pure])
def VersionStringAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "server_version" w s y fun a s => Plus a (.str (cs " ")) w s y fun a s => ReadP o "sys_version" w s y fun b s => Plus a b w s y fun v s => y = (.ok v, s)
theorem versionString_iff {o w s y} : VersionStringAt o w s y ↔ y = versionString o w s := by unfold VersionStringAt versionString; sl0; exact readP_iff fun _ _ => plus_iff fun _ _ => readP_iff fun _ _ => plus_last
def dateString (a : V × Option V) : M V := do
  let t ← (if dflt a.2 .none = .none then call "time.time" else return dflt a.2 .none : M V)
  call "email.utils.formatdate" [t] [(cs "usegmt", .bool true)]
def DateStringAt (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ t, Arg a.2 .none t →
  let Go : V → S → Prop := fun t s => On (w.ask "email.utils.formatdate" [t] s [(cs "usegmt", .bool true)]) y fun r s => y = (.ok r, s)
  (t = .none → On (w.ask "time.time" [] s) y Go) ∧ (¬t = .none → Go t s)
theorem dateString_iff {a w s y} : DateStringAt a w s y ↔ y = dateString a w s := by
  unfold DateStringAt dateString; rw [one_iff fun _ => arg_iff]; sl0
  have go : ∀ t s, (On (w.ask "email.utils.formatdate" [t] s [(cs "usegmt", .bool true)]) y fun r s => y = (.ok r, s)) ↔ y = w.ask "email.utils.formatdate" [t] s [(cs "usegmt", .bool true)] := fun t s => (on_iff (k := fun v s => (.ok v, s)) fun _ _ => Iff.rfl).trans (by rw [then_pure])
  exact if_iff (on_iff go) (go _ _)

/-! ### log_error, log_request, log_date_time_string, address_string (:614-638, :691-708) -/
def logError (a : V × List V) : M V := do let _ ← setV a.1 "_log_is_error" (.bool true); let _ ← meth a.1 "log_message" a.2; return .none
def LogErrorAt (a : V × List V) (w : World) (s : S) (y : R V) : Prop := Put a.1 "_log_is_error" (.bool true) w s y fun s => Meth a.1 "log_message" a.2 w s y fun _ s => y = (.ok .none, s)
theorem logError_iff {a w s y} : LogErrorAt a w s y ↔ y = logError a w s := by unfold LogErrorAt logError; sl
/-- `if isinstance(code, HTTPStatus): code = code.value` -/
def plainCode (v : V) : V := match statusOf v with | some n => .int n | none => v
def logRequest (a : V × Option V × Option V) : M V := do
  let o := a.1; let code := plainCode (dflt a.2.1 (st "-")); let size := dflt a.2.2 (st "-")
  let _ ← setV o "_log_request_info" (V.list [code, size])
  let p ← readP o "log_message"; let l ← readP o "requestline"; let c ← strM code; let z ← strM size
  let _ ← callV p [st "\"%s\" %s %s", l, .str c, .str z]; return .none
def LogRequestAt (a : V × Option V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ code, Arg a.2.1 (.str (cs "-")) code → ∀ size, Arg a.2.2 (.str (cs "-")) size →
  let Go : V → Prop := fun code => Put a.1 "_log_request_info" (V.list [code, size]) w s y fun s => ReadP a.1 "log_message" w s y fun p s => ReadP a.1 "requestline" w s y fun l s => Str code w s y fun c s => Str size w s y fun z s =>
    Called p [.str (cs "\"%s\" %s %s"), l, .str c, .str z] [] w s y fun _ s => y = (.ok .none, s)
  (∀ n, statusOf code = some n → Go (.int n)) ∧ (statusOf code = none → Go code)
theorem logRequest_iff {a w s y} : LogRequestAt a w s y ↔ y = logRequest a w s := by
  unfold LogRequestAt logRequest; rw [one_iff fun _ => arg_iff, one_iff fun _ => arg_iff]; simp only [st]
  generalize dflt a.2.1 (V.str (cs "-")) = code
  cases q : statusOf code with
  | none =>
    have e : plainCode code = code := by unfold plainCode; rw [q]
    refine Iff.trans ⟨fun l => l.2 rfl, fun l => ⟨fun _ q => (by cases q), fun _ => l⟩⟩ ?_; rw [e]; sl
  | some n =>
    have e : plainCode code = .int n := by unfold plainCode; rw [q]
    refine Iff.trans ⟨fun l => l.1 n rfl, fun l => ⟨fun _ q => (by cases q; exact l), fun q => by cases q⟩⟩ ?_; rw [e]; sl
def signT (i : Int) : T := if i < 0 then [45] else []
/-- `%0nd`: the sign, zeros up to n characters in all, the digits -/
def padInt (n : Nat) (i : Int) : T := signT i ++ (List.replicate (n - (signT i ++ Bd.num i.natAbs).length) 48 ++ Bd.num i.natAbs)
/-- t is i with zeros behind the sign, no more than bring it to n characters. -/
def Padded (n : Nat) (i : Int) (t : T) : Prop := ∃ k, t = signT i ++ (List.replicate k 48 ++ Bd.num i.natAbs) ∧ n ≤ t.length ∧ (0 < k → t.length = n)
theorem padded_iff {n i t} : Padded n i t ↔ t = padInt n i := by
  unfold Padded padInt; constructor
  · rintro ⟨k, rfl, h1, h2⟩
    simp only [List.length_append, List.length_replicate] at h1 h2 ⊢
    have : k = n - ((signT i).length + (Bd.num i.natAbs).length) := by omega
    rw [← this]
  · rintro rfl; refine ⟨_, rfl, ?_, ?_⟩ <;> simp only [List.length_append, List.length_replicate] <;> omega
/-- `%3s` -/
def padText (t : T) : T := List.replicate (3 - t.length) 32 ++ t
/-- `l[i]` of a list -/
def nthM (v : V) (i : Int) : M V := match v.members with
  | some l => (let j := if i < 0 then i + l.length else i; if 0 ≤ j ∧ j < l.length then return l.getD j.toNat .none else raise (firstX "list"))
  | none => itemGet v (.int i)
def Nth {β : Type} (v : V) (i : Int) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := (∀ l, v.members = some l → ∀ j, j = (if i < 0 then i + l.length else i) → (0 ≤ j ∧ j < l.length → K (l.getD j.toNat .none) s) ∧ (¬(0 ≤ j ∧ j < l.length) → y = (.error (builtinX "IndexError" ["LookupError"] (cs "list index out of range")), s))) ∧
  (v.members = none → ItemGet v (.int i) w s y K)
theorem nth_iff {β : Type} {v i w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Nth v i w s y K ↔ y = Then (nthM v i w s) k := by
  unfold Nth nthM; cases v.members with
  | none => exact Iff.trans ⟨fun l => l.2 rfl, fun l => ⟨fun _ q => (by cases q), fun _ => l⟩⟩ (itemGet_iff h)
  | some l =>
    refine Iff.trans ⟨fun q => q.1 l rfl _ rfl, fun q => ⟨fun _ e _ e' => (by cases e; subst e'; exact q), fun e => by cases e⟩⟩ ?_
    dsimp only; rw [ite_run, then_ite]; exact if_iff (h _ _) Iff.rfl
/-- time.localtime() gives nine ints, of which the last three play no part. -/
def nine (v : V) : Option (Int × Int × Int × Int × Int × Int) := match v.members with | some [.int a, .int b, .int c, .int d, .int e, .int f, _, _, _] => some (a, b, c, d, e, f) | _ => none
def logDate (o : V) : M V := do
  let n ← call "time.time"
  match nine (← call "time.localtime" [n]) with
  | none => raise badShape
  | some (year, month, day, h, m, sec) => do
    let t ← strM (← nthM (← readP o "monthname") month)
    return .str (padInt 2 day ++ 47 :: (padText t ++ 47 :: (padInt 4 year ++ 32 :: (padInt 2 h ++ 58 :: (padInt 2 m ++ 58 :: padInt 2 sec)))))
def LogDateAt (o : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "time.time" [] s) y fun n s => On (w.ask "time.localtime" [n] s) y fun r s =>
  (∀ year month day h m sec, nine r = some (year, month, day, h, m, sec) → ReadP o "monthname" w s y fun l s => Nth l month w s y fun t s => Str t w s y fun t s =>
    ∀ d1 d2 d3 d4 d5, Padded 2 day d1 → Padded 4 year d2 → Padded 2 h d3 → Padded 2 m d4 → Padded 2 sec d5 → y = (.ok (.str (d1 ++ 47 :: (List.replicate (3 - t.length) 32 ++ t ++ 47 :: (d2 ++ 32 :: (d3 ++ 58 :: (d4 ++ 58 :: d5)))))), s)) ∧ (nine r = none → y = (.error badShape, s))
theorem logDate_iff {o w s y} : LogDateAt o w s y ↔ y = logDate o w s := by
  unfold LogDateAt logDate; sl0
  refine on_iff fun _ _ => on_iff fun r s => ?_
  cases nine r with
  | none => exact ⟨fun l => l.2 rfl, fun l => ⟨fun _ _ _ _ _ _ q => (by cases q), fun _ => l⟩⟩
  | some n =>
    obtain ⟨a, b, c, d, e, f⟩ := n
    refine Iff.trans ⟨fun l => l.1 _ _ _ _ _ _ rfl, fun l => ⟨fun _ _ _ _ _ _ q => (by cases q; exact l), fun q => by cases q⟩⟩ ?_
    sl0; refine readP_iff fun _ _ => nth_iff fun _ _ => str_iff fun _ _ => ?_
    simp only [padded_iff]
    exact ⟨fun l => l _ _ _ _ _ rfl rfl rfl rfl rfl, fun l _ _ _ _ _ h1 h2 h3 h4 h5 => by subst h1 h2 h3 h4 h5; exact l⟩
def address (o : V) : M V := do firstM (← readP o "client_address")
def AddressAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "client_address" w s y fun a s => First a w s y fun v s => y = (.ok v, s)
theorem addressString_iff {o w s y} : AddressAt o w s y ↔ y = address o w s := by
  unfold AddressAt address; sl0; exact readP_iff fun _ _ => (first_iff (k := fun v s => (.ok v, s)) fun _ _ => Iff.rfl).trans (by rw [then_pure])

/-! ### handle_one_request, handle (:433-476) -/
/-- `hasattr(o, t)` for a name t that was made, of an object o -/
def hasT (o : V) (t : T) : M Bool := tryX (do let _ ← call "getattr" [o, .str t]; return true) ["AttributeError"] fun _ => return false
def HasT {β : Type} (o : V) (t : T) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := Or (w.ask "getattr" [o, .str t] s) ["AttributeError"] y (fun _ s => K false s) fun _ s => K true s
theorem hasT_iff {β : Type} {o t w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : HasT o t w s y K ↔ y = Then (hasT o t w s) k := by
  have e : hasT o t w s = Else (w.ask "getattr" [o, .str t] s) ["AttributeError"] (fun _ s => (.ok false, s)) fun _ s => (.ok true, s) := by
    unfold hasT; rw [try_run, bind_run, ask_run]; unfold Else; rcases w.ask "getattr" [o, .str t] s with ⟨_ | _, _⟩ <;> rfl
  unfold HasT; rw [e, then_else]; exact or_iff (fun _ _ => h _ _) fun _ _ => h _ _
/-- The error for a method that is not there, with repr() of the command: of a text, of None, a bool or an int; for another value the text is not made. -/
def noMethod (o : V) : M V := do
  let p ← readP o "send_error"; let c ← readP o "command"
  let tell (r : T) : M V := do let _ ← callV p [cls "HTTPStatus.NOT_IMPLEMENTED", .str (cs "Unsupported method (" ++ (r ++ cs ")"))]; return .none
  textOr c (fun c => tell (UnicodeObj.SubRepr.reprDoc c)) (do if plain c = true then do tell (← strM c) else raise badShape)
def oneTry (o : V) : M V := do
  let l ← meth (← readP o "rfile") "readline" [.int 65537]
  let _ ← setV o "raw_requestline" l
  if 65536 < (← lenB (← readP o "raw_requestline")) then do
    let _ ← setV o "requestline" (st ""); let _ ← setV o "request_version" (st ""); let _ ← setV o "command" (st "")
    let _ ← meth o "send_error" [cls "HTTPStatus.URI_TOO_LONG"]; return .none
  else do
    if (← truthM (← readP o "raw_requestline")) = false then do let _ ← setV o "close_connection" (.bool true); return .none
    else do
      if (← truthM (← meth o "parse_request")) = false then return .none
      else do
        let m ← text (← plusM (st "do_") (← readP o "command"))
        if (← hasT o m) = false then noMethod o
        else do let f ← call "getattr" [o, .str m]; let _ ← callV f []; let _ ← meth (← readP o "wfile") "flush"; return .none
def oneRequest (o : V) : M V := tryX (oneTry o) ["TimeoutError"] fun e => do let _ ← meth o "log_error" [st "Request timed out: %r", excObj e]; let _ ← setV o "close_connection" (.bool true); return .none
def NoMethod (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "send_error" w s y fun p s => ReadP o "command" w s y fun c s =>
  let Tell : T → S → Prop := fun r s => Called p [.meth (cs "HTTPStatus.NOT_IMPLEMENTED"), .str (cs "Unsupported method (" ++ (r ++ cs ")"))] [] w s y fun _ s => y = (.ok .none, s)
  TextOr c (fun c => Tell (UnicodeObj.SubRepr.reprDoc c) s) ((plain c = true → Str c w s y Tell) ∧ (¬plain c = true → y = (.error badShape, s)))
theorem noMethod_iff {o w s y} : NoMethod o w s y ↔ y = noMethod o w s := by unfold NoMethod noMethod; sl
def OneTry (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "rfile" w s y fun f s => Meth f "readline" [.int 65537] w s y fun l s => Put o "raw_requestline" l w s y fun s => ReadP o "raw_requestline" w s y fun l s => LenB l w s y fun n s =>
  (65536 < n → Put o "requestline" (.str (cs "")) w s y fun s => Put o "request_version" (.str (cs "")) w s y fun s => Put o "command" (.str (cs "")) w s y fun s => Meth o "send_error" [.meth (cs "HTTPStatus.URI_TOO_LONG")] w s y fun _ s => y = (.ok .none, s)) ∧
  (¬65536 < n → ReadP o "raw_requestline" w s y fun l s => Truth l w s y fun b s => (b = false → Put o "close_connection" (.bool true) w s y fun s => y = (.ok .none, s)) ∧
    (¬b = false → Meth o "parse_request" [] w s y fun r s => Truth r w s y fun b s => (b = false → y = (.ok .none, s)) ∧ (¬b = false → ReadP o "command" w s y fun c s => Plus (.str (cs "do_")) c w s y fun m s => IsText m s y fun m => HasT o m w s y fun b s =>
      (b = false → NoMethod o w s y) ∧ (¬b = false → On (w.ask "getattr" [o, .str m] s) y fun f s => Called f [] [] w s y fun _ s => ReadP o "wfile" w s y fun f s => Meth f "flush" [] w s y fun _ s => y = (.ok .none, s)))))
theorem oneTry_iff {o w s y} : OneTry o w s y ↔ y = oneTry o w s := by
  unfold OneTry oneTry; sl0
  refine readP_iff fun _ _ => meth_iff fun _ _ => put_iff fun _ _ => readP_iff fun _ _ => lenB_iff fun _ _ => if_iff (by sl) (readP_iff fun _ _ => truth_iff fun _ _ => if_iff (by sl) (meth_iff fun _ _ => truth_iff fun _ _ => if_iff Iff.rfl ?_))
  exact readP_iff fun _ _ => plus_iff fun _ _ => isText_iff fun _ => hasT_iff fun _ _ => if_iff noMethod_iff (by sl)
/-- Each call of the body is in the try, also those of send_error. -/
def OneRequestAt (o : V) (w : World) (s : S) (y : R V) : Prop := Attempt (OneTry o w s) ["TimeoutError"] y (fun e s => Meth o "log_error" [.str (cs "Request timed out: %r"), excObj e] w s y fun _ s => Put o "close_connection" (.bool true) w s y fun s => y = (.ok .none, s)) fun v s => y = (.ok v, s)
theorem oneRequest_iff {o w s y} : OneRequestAt o w s y ↔ y = oneRequest o w s := by
  unfold OneRequestAt oneRequest; rw [try_run]; exact attempt_iff (fun _ => oneTry_iff) (fun _ _ => by sl) fun _ _ => Iff.rfl
/-- One turn of handle: false at the beginning -/
def handleStep (o : V) : Bool → M (Bool ⊕ V)
  | false => do let _ ← setV o "close_connection" (.bool true); let _ ← meth o "handle_one_request"; return .inl true
  | true => do if (← truthM (← readP o "close_connection")) = false then do let _ ← meth o "handle_one_request"; return .inl true else return .inr .none
def HandleAt (o : V) (w : World) (a : Bool) (s : S) (y : R (Bool ⊕ V)) : Prop := (a = false → Put o "close_connection" (.bool true) w s y fun s => Meth o "handle_one_request" [] w s y fun _ s => y = (.ok (.inl true), s)) ∧
  (a = true → ReadP o "close_connection" w s y fun c s => Truth c w s y fun b s => (b = false → Meth o "handle_one_request" [] w s y fun _ s => y = (.ok (.inl true), s)) ∧ (¬b = false → y = (.ok (.inr .none), s)))
theorem handleStep_iff {o} (w a s y) : HandleAt o w a s y ↔ y = handleStep o a w s := by
  unfold HandleAt; cases a
  · refine Iff.trans ⟨fun l => l.1 rfl, fun l => ⟨fun _ => l, fun q => by cases q⟩⟩ ?_; unfold handleStep; sl
  · refine Iff.trans ⟨fun l => l.2 rfl, fun l => ⟨fun q => (by cases q), fun _ => l⟩⟩ ?_; unfold handleStep; sl
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Hs

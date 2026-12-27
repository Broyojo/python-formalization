import PyLean.CoreLibs.HttpMod.Resp

/-!
What each function of a response does, step by step: `FIs args s R k` says that `R` is the outcome of the body from the state `s`, where `k` holds of the value
and the state that it leaves if it does not raise. Lib/http/client.py, CPython 3.15.2.
-/

namespace PyLean.CoreLibs.HttpMod

open PyLean PyLean.CoreLibs.Cli
set_option linter.unusedSectionVars false

theorem tries_iff {E σ α : Type} {r : Out E σ α} {k k' : α → σ → Prop} {h h' : E → σ → Prop} (hk : ∀ a s, k a s ↔ k' a s) (hh : ∀ e s, h e s ↔ h' e s) : Tries r k h ↔ Tries r k' h' := tries_congr hk hh

section
variable {ω U α β : Type} (W : World ω U)

/-- An exception with this class and text, in the state `s`. -/
def Raises {σ : Type} (R : Out (Exc U) σ β) (c : String) (t : PStr) (s : σ) : Prop := R = (.error (.py c t), s)
/-- What follows a call of the file; without a file, an AttributeError. -/
def FpIs (name : String) (f : U → Op ω U α) (s : RS ω U) (R : Out (Exc U) (RS ω U) β) (k : α → RS ω U → Prop) : Prop := match s.r.fp with
  | some u => Then (call (f u) s) R k
  | none => Raises R "AttributeError" (cs "'NoneType' object has no attribute '" ++ cs name ++ cs "'") s
theorem fp_iff (name : String) (f : U → Op ω U α) (s : RS ω U) (R : Out (Exc U) (RS ω U) β) (k : α → RS ω U → Prop) : FpIs name f s R k ↔ Then (onFp name f s) R k := by
  unfold FpIs onFp Raises; stepsH; cases s.r.fp <;> dsimp only <;> stepsH
/-- With a debug level above 0 the text is printed. -/
def DebugIs (t : PStr) (s : RS ω U) (R : Out (Exc U) (RS ω U) β) (k : RS ω U → Prop) : Prop := if s.r.debug > 0 then Then (call (W.print t) s) R fun _ s => k s else k s
theorem debug_iff (t : PStr) (s : RS ω U) (R : Out (Exc U) (RS ω U) β) (k : RS ω U → Prop) : DebugIs W t s R k ↔ Then (debug W t s) R fun _ s => k s := by
  unfold DebugIs debug; stepsH
theorem then_setR (f : Resp U → Resp U) (s : RS ω U) (R : Out (Exc U) (RS ω U) β) (k : Unit → RS ω U → Prop) : Then ((setR f : M ω U Unit) s) R k ↔ k () { s with r := f s.r } := then_ok () _ R k
theorem then_onFp (name : String) (f : U → Op ω U α) (s : RS ω U) (R : Out (Exc U) (RS ω U) β) (k : α → RS ω U → Prop) : Then (onFp name f s) R k ↔ FpIs name f s R k := (fp_iff ..).symm
theorem then_debug (t : PStr) (s : RS ω U) (R : Out (Exc U) (RS ω U) β) (k : Unit → RS ω U → Prop) : Then (debug W t s) R k ↔ DebugIs W t s R (k ()) := by rw [debug_iff]
theorem then_incomplete (p : Bytes) (e : Option Int) (s : RS ω U) (R : Out (Exc U) (RS ω U) β) (k : α → RS ω U → Prop) : Then ((incomplete p e : M ω U α) s) R k ↔ R = (.error (.incomplete p e), s) := then_raise _ s R k
theorem fp_congr {name : String} {f : U → Op ω U α} {s : RS ω U} {R : Out (Exc U) (RS ω U) β} {k k' : α → RS ω U → Prop} (h : ∀ a s, k a s ↔ k' a s) : FpIs name f s R k ↔ FpIs name f s R k' := by
  have : k = k' := by funext a s; exact propext (h a s)
  rw [this]
end
macro "stepsR" : tactic => `(tactic| try simp only [then_bind, then_ite, then_pure, then_getH, then_setH, then_raise, then_errH, then_lift_ok, then_lift_error, then_setR, then_onFp, then_debug, then_incomplete])

section
variable {ω U β : Type} (W : World ω U)

/-! ### Header blocks -/

/-- `LineTooLong(what)`. -/
def TooLong {σ : Type} (R : Out (Exc U) σ β) (what : String) (s : σ) : Prop := Raises R "LineTooLong" (cs "got more than " ++ intText W.maxLine ++ cs " bytes when reading " ++ cs what) s
/-- One line at a time, of at most `_MAXLINE` bytes, up to an empty one or the end: `n` more lines are allowed after those of `acc`. A line that is too long, and one line too many, raise as soon as they are read. -/
def LinesIs {σ : Type} (line : XM (Exc U) σ Bytes) (what : String) (max : Int) : Nat → List Bytes → σ → Out (Exc U) σ β → (List Bytes → σ → Prop) → Prop
  | 0, acc, s, R, k => Then (line s) R fun l s => if l.length > W.maxLine then TooLong W R (what ++ " line") s else if l = [13, 10] ∨ l = [10] ∨ l = [] then k acc s
    else Raises R "HTTPException" (cs "got more than " ++ intText max ++ cs " " ++ cs what ++ cs "s") s
  | n + 1, acc, s, R, k => Then (line s) R fun l s => if l.length > W.maxLine then TooLong W R (what ++ " line") s else if l = [13, 10] ∨ l = [10] ∨ l = [] then k acc s
    else LinesIs line what max n (acc ++ [l]) s R k
theorem blank_iff (l : Bytes) : blank l = true ↔ l = [13, 10] ∨ l = [10] ∨ l = [] := by unfold blank; simp [or_assoc]
theorem lines_iff {σ : Type} (line : XM (Exc U) σ Bytes) (what : String) (max : Int) : ∀ (n : Nat) (acc : List Bytes) (s : σ) (R : Out (Exc U) σ β) (k : List Bytes → σ → Prop),
    LinesIs W line what max n acc s R k ↔ Then (linesLoop W line what max n acc s) R k
  | 0, acc, s, R, k => by
    unfold LinesIs linesLoop tooLong TooLong Raises; simp only [blank_iff]; stepsH
  | n + 1, acc, s, R, k => by
    unfold LinesIs linesLoop tooLong TooLong Raises; simp only [blank_iff]; stepsH
    exact then_congr fun l s => ite_iff Iff.rfl (ite_iff Iff.rfl (lines_iff line what max n _ s R k))
/-- `_read_headers`: the lines without the last, empty one. Without `max_headers`, `_MAXHEADERS`; a negative number allows none, like 0. -/
def HeadersIs {σ : Type} [HasExt σ ω] (i : U × Option Int) (s : σ) (R : Out (Exc U) σ β) (k : List Bytes → σ → Prop) : Prop :=
  let max := match i.2 with | some n => n | none => W.maxHeaders
  LinesIs W (call (W.readline i.1 (W.maxLine + 1))) "header" max max.toNat [] s R k
theorem headers_iff {σ : Type} [HasExt σ ω] (i : U × Option Int) (s : σ) (R : Out (Exc U) σ β) (k : List Bytes → σ → Prop) : HeadersIs W i s R k ↔ Then (readHeaders W i.1 i.2 s) R k := by
  obtain ⟨u, _ | n⟩ := i <;> exact lines_iff W _ _ _ _ _ s R k
/-- `parse_headers`: the email parser gets the lines together, as Latin-1. -/
def ParseIs {σ : Type} [HasExt σ ω] (i : U × Option Int) (s : σ) (R : Out (Exc U) σ β) (k : U → σ → Prop) : Prop := HeadersIs W i s R fun l s => Then (call (W.parse l.flatten) s) R k
theorem parse_iff {σ : Type} [HasExt σ ω] (i : U × Option Int) (s : σ) (R : Out (Exc U) σ β) (k : U → σ → Prop) : ParseIs W i s R k ↔ Then (parseHeaders W i.1 i.2 s) R k := by
  unfold ParseIs parseHeaders; rw [then_bind, headers_iff]; exact Iff.rfl

/-! ### Closing -/

/-- `_close_conn`: the file is gone before it is closed, so also if that raises. -/
def CloseConnIs (s : RS ω U) (R : Out (Exc U) (RS ω U) β) (k : RS ω U → Prop) : Prop :=
  let gone : RS ω U := { s with r := { s.r with fp := none } }
  match s.r.fp with
  | some u => Then (call (W.close u) gone) R fun _ s => k s
  | none => Raises R "AttributeError" (cs "'NoneType' object has no attribute 'close'") gone
theorem closeConn_iff (s : RS ω U) (R : Out (Exc U) (RS ω U) β) (k : RS ω U → Prop) : CloseConnIs W s R k ↔ Then (closeConn W s) R fun _ s => k s := by
  unfold CloseConnIs closeConn Raises; stepsR; cases s.r.fp <;> dsimp only <;> stepsR
theorem then_closeConn (s : RS ω U) (R : Out (Exc U) (RS ω U) β) (k : Unit → RS ω U → Prop) : Then (closeConn W s) R k ↔ CloseConnIs W s R (k ()) := by rw [closeConn_iff]
/-- `flush`: a ValueError after `close`; else that of the file, if there is one. -/
def FlushIs (s : RS ω U) (R : Out (Exc U) (RS ω U) β) (k : RS ω U → Prop) : Prop :=
  if s.r.closed then Raises R "ValueError" (cs "I/O operation on closed file.") s else match s.r.fp with
    | some u => Then (call (W.flush u) s) R fun _ s => k s
    | none => k s
theorem flush_iff (s : RS ω U) (R : Out (Exc U) (RS ω U) β) (k : RS ω U → Prop) : FlushIs W s R k ↔ Then (flushR W s) R fun _ s => k s := by
  unfold FlushIs flushR Raises; stepsR; cases s.r.fp <;> dsimp only <;> stepsR
/-- `close`. The first time the file is flushed, and the flag is set even if that raises. Then a file that is still there is closed, also the first time and also after an exception, which passes unless the closing raises its own. -/
def CloseIs (s : RS ω U) (R : Out (Exc U) (RS ω U) β) (k : RS ω U → Prop) : Prop :=
  let flag (s : RS ω U) : RS ω U := { s with r := { s.r with closed := true } }
  let first : Except (Exc U) Unit × RS ω U := if s.r.closed then (.ok (), s) else match s.r.fp with
    | some u => ((call (W.flush u) s : Out (Exc U) (RS ω U) Unit).1, flag (call (W.flush u) s : Out (Exc U) (RS ω U) Unit).2)
    | none => (.ok (), flag s)
  let done (s : RS ω U) := match first.1 with | .ok _ => k s | .error e => R = (.error e, s)
  if first.2.r.fp.isSome then CloseConnIs W first.2 R done else done first.2
theorem close_iff (s : RS ω U) (R : Out (Exc U) (RS ω U) β) (k : RS ω U → Prop) : CloseIs W s R k ↔ Then (closeR W s) R fun _ s => k s := by
  have fin (r : Except (Exc U) Unit) (s : RS ω U) : (match r with | .ok _ => k s | .error e => R = (.error e, s)) ↔ Then ((r, s) : Out (Exc U) (RS ω U) Unit) R fun _ s => k s := by
    cases r with
    | ok a => exact (then_ok a s R fun _ s => k s).symm
    | error e => exact (then_error e s R fun _ s => k s).symm
  have tail (o : Out (Exc U) (RS ω U) Unit) : (if o.2.r.fp.isSome then CloseConnIs W o.2 R (fun s => match o.1 with | .ok _ => k s | .error e => R = (.error e, s)) else (match o.1 with | .ok _ => k o.2 | .error e => R = (.error e, o.2))) ↔
      Then ((do let s ← getH; if s.r.fp.isSome then closeConn W else pure () : M ω U Unit) o.2) R fun _ s' => Then ((o.1, s') : Out (Exc U) (RS ω U) Unit) R fun _ s => k s := by
    stepsR; simp only [fin, then_closeConn]
  unfold CloseIs closeR
  rw [then_finally, ← tail]
  have e : ((do let s ← getH; if s.r.closed then pure () else finallyX (flushR W) (setR fun r => { r with closed := true }) : M ω U Unit) s) =
      if s.r.closed then (.ok (), s) else match s.r.fp with
        | some u => ((call (W.flush u) s : Out (Exc U) (RS ω U) Unit).1, { (call (W.flush u) s : Out (Exc U) (RS ω U) Unit).2 with r := { (call (W.flush u) s : Out (Exc U) (RS ω U) Unit).2.r with closed := true } })
        | none => (.ok (), { s with r := { s.r with closed := true } }) := by
    rw [bind_run]; dsimp only [getH]
    by_cases h : s.r.closed
    · simp only [h, ite_true]; rfl
    · rw [if_neg h, if_neg h]
      unfold finallyX flushR; rw [bind_run]; dsimp only [getH]; rw [if_neg h]
      rcases s with ⟨⟨fp⟩, b, x⟩
      cases fp <;> rfl
  rw [e]

/-! ### The head -/

/-- `_read_status`. A version that does not begin with 'HTTP/' closes the file before the BadStatusLine; a status that is no number of three digits does not close it. -/
def StatusIs (s : RS ω U) (R : Out (Exc U) (RS ω U) β) (k : PStr × Int × PStr → RS ω U → Prop) : Prop :=
  FpIs "readline" (fun u => W.readline u (W.maxLine + 1)) s R fun line s =>
    if line.length > W.maxLine then TooLong W R "status line" s
    else DebugIs W (cs "reply: " ++ repr line) s R fun s =>
      if line = [] then R = (.error .remote, s)
      else
        let p := statusParts line
        if (cs "HTTP/").isPrefixOf p.1 then match intOfStr p.2.1 with
          | some n => if 100 ≤ n ∧ n ≤ 999 then k (p.1, n, p.2.2) s else R = (.error (.badStatus line), s)
          | none => R = (.error (.badStatus line), s)
        else CloseConnIs W s R fun s => R = (.error (.badStatus line), s)
theorem status_iff (s : RS ω U) (R : Out (Exc U) (RS ω U) β) (k : PStr × Int × PStr → RS ω U → Prop) : StatusIs W s R k ↔ Then (readStatus W s) R k := by
  unfold StatusIs readStatus; stepsR
  refine fp_congr fun line s => ?_
  unfold tooLong TooLong Raises; stepsR
  refine ite_iff Iff.rfl ?_
  rw [debug_iff, debug_iff]
  refine then_congr fun _ s => ?_
  refine ite_iff Iff.rfl ?_
  rcases statusParts line with ⟨v, st, r⟩
  dsimp only; rw [then_closeConn]
  by_cases h : (cs "HTTP/").isPrefixOf v
  · simp only [h, ite_true, not_true_eq_false, ite_false]
    cases intOfStr st with
    | none => dsimp only; stepsR
    | some n =>
      dsimp only; stepsR
      by_cases g : n < 100 ∨ n > 999
      · rw [if_neg (by omega), if_pos g]
      · rw [if_pos (by omega), if_neg g]
  · simp only [h, ite_false, not_false_eq_true, ite_true, Bool.false_eq_true]
/-- `_check_close`. HTTP/1.1 closes if Connection has 'close' in it, in any case of letters. Before, a Keep-Alive header that is not empty, and 'keep-alive' in Connection or in Proxy-Connection, keep it open; the headers are asked for in this order, the later ones only if they matter. -/
def CheckCloseIs (h : U) (s : RS ω U) (R : Out (Exc U) (RS ω U) β) (k : Bool → RS ω U → Prop) : Prop :=
  let has (v : Option PStr) (w : String) : Prop := ∃ t, v = some t ∧ isIn (cs w) (lower t) = true
  Then (call (W.hget h (cs "connection")) s) R fun conn s =>
    if s.r.version = some 11 then ∀ b : Bool, (b = true ↔ has conn "close") → k b s
    else Then (call (W.hget h (cs "keep-alive")) s) R fun ka s =>
      if (ka ≠ none ∧ ka ≠ some []) ∨ has conn "keep-alive" then k false s
      else Then (call (W.hget h (cs "proxy-connection")) s) R fun p s => ∀ b : Bool, (b = false ↔ has p "keep-alive") → k b s
theorem checkClose_iff (h : U) (s : RS ω U) (R : Out (Exc U) (RS ω U) β) (k : Bool → RS ω U → Prop) : CheckCloseIs W h s R k ↔ Then (checkClose W h s) R k := by
  classical
  have key (v : Option PStr) (w : String) : (∃ t, v = some t ∧ isIn (cs w) (lower t) = true) ↔ hasWord v w = true := by cases v <;> simp [hasWord]
  have all (P : Prop) (c : Bool) (h : P ↔ c = true) (k : Bool → Prop) : (∀ b : Bool, (b = true ↔ P) → k b) ↔ k c := by
    rw [h]; exact ⟨fun g => g c Iff.rfl, fun g b hb => by rwa [Bool.eq_iff_iff.2 hb]⟩
  have all' (P : Prop) (c : Bool) (h : P ↔ c = true) (k : Bool → Prop) : (∀ b : Bool, (b = false ↔ P) → k b) ↔ k (!c) := by
    rw [h]; refine ⟨fun g => g _ (by cases c <;> simp), fun g b hb => ?_⟩
    have : b = !c := by cases b <;> cases c <;> simp_all
    rwa [this]
  unfold CheckCloseIs checkClose; dsimp only; stepsR
  refine then_congr fun conn s => ?_
  refine ite_iff (all _ _ (key conn "close") fun b => k b s) ?_
  refine then_congr fun ka s => ?_
  have hka : (ka ≠ none ∧ ka ≠ some []) ↔ ka.getD [] ≠ [] := by cases ka <;> simp
  by_cases h1 : ka.getD [] ≠ []
  · rw [if_pos (.inl (hka.2 h1)), if_pos h1]
  · rw [if_neg h1]
    by_cases h2 : hasWord conn "keep-alive" = true
    · rw [if_pos (.inr ((key conn "keep-alive").2 h2)), if_pos h2]
    · rw [if_neg (by rintro (x | x); exact h1 (hka.1 x); exact h2 ((key conn "keep-alive").1 x)), if_neg h2]
      exact then_congr fun p s => all' _ _ (key p "keep-alive") fun b => k b s
/-- Heads with the status 100 are skipped, each with its headers; after `_MAXINTERIMRESPONSES` of them it is an HTTPException. `n` are left. -/
def InterimIs (max : Option Int) : Nat → RS ω U → Out (Exc U) (RS ω U) β → (PStr × Int × PStr → RS ω U → Prop) → Prop
  | 0, s, R, _ => Raises R "HTTPException" (cs "got more than " ++ intText W.maxInterim ++ cs " interim responses") s
  | n + 1, s, R, k => StatusIs W s R fun p s => if p.2.1 ≠ 100 then k p s else match s.r.fp with
    | some u => HeadersIs W (u, max) s R fun l s => DebugIs W (cs "headers: " ++ listRepr l) s R fun s => InterimIs max n s R k
    | none => Raises R "AttributeError" (cs "'NoneType' object has no attribute 'readline'") s
theorem interim_iff (max : Option Int) : ∀ (n : Nat) (s : RS ω U) (R : Out (Exc U) (RS ω U) β) (k : PStr × Int × PStr → RS ω U → Prop), InterimIs W max n s R k ↔ Then (interim W max n s) R k
  | 0, s, R, k => by unfold InterimIs interim Raises; stepsR
  | n + 1, s, R, k => by
    unfold InterimIs interim Raises; stepsR; rw [status_iff]
    refine then_congr fun p s => ite_iff Iff.rfl ?_
    cases s.r.fp with
    | none => dsimp only; stepsR
    | some u =>
      dsimp only; rw [headers_iff]
      refine then_congr fun l s => ?_
      have : (fun s => InterimIs W max n s R k) = fun s => Then (interim W max n s) R k := by funext s; exact propext (interim_iff max n s R k)
      rw [this]
/-- Something for each item in turn. -/
def EachIs {σ α : Type} (f : α → σ → (σ → Prop) → Prop) : List α → σ → (σ → Prop) → Prop
  | [], s, k => k s
  | a :: l, s, k => f a s fun s => EachIs f l s k
theorem each_iff {E σ α : Type} {f : α → σ → (σ → Prop) → Prop} {m : α → XM E σ Unit} {R : Out E σ β} (h : ∀ a s k, f a s k ↔ Then (m a s) R fun _ s => k s) :
    ∀ l s k, EachIs f l s k ↔ Then (eachX m l s) R fun _ s => k s
  | [], s, k => by unfold EachIs eachX; exact (then_pure () s R fun _ s => k s).symm
  | a :: l, s, k => by
    unfold EachIs eachX; rw [h, then_bind]
    exact then_congr fun _ s => each_iff h l s k
/-- The number of bytes of the body: 0 for 204, 304, 1xx and HEAD; else None for a chunked one; else a Content-Length that is a number and not negative; else None. -/
def BodyLength (status : Int) (method : Option PStr) (chunked : Bool) (value : Option PStr) (n : Option Int) : Prop :=
  if status = 204 ∨ status = 304 ∨ (100 ≤ status ∧ status < 200) ∨ method = some (cs "HEAD") then n = some 0
  else ∀ x, n = some x ↔ chunked = false ∧ ∃ t, value = some t ∧ t ≠ [] ∧ intOfStr t = some x ∧ 0 ≤ x
theorem bodyLength_iff (status : Int) (method : Option PStr) (chunked : Bool) (value : Option PStr) (n : Option Int) :
    BodyLength status method chunked value n ↔ n = bodyLength status method chunked value := by
  unfold BodyLength bodyLength
  by_cases h : status = 204 ∨ status = 304 ∨ (100 ≤ status ∧ status < 200) ∨ method = some (cs "HEAD")
  · rw [if_pos h, if_pos h]
  rw [if_neg h, if_neg h]
  have key (m : Option Int) (h : ∀ x, m = some x ↔ chunked = false ∧ ∃ t, value = some t ∧ t ≠ [] ∧ intOfStr t = some x ∧ 0 ≤ x) : (∀ x, n = some x ↔ chunked = false ∧ ∃ t, value = some t ∧ t ≠ [] ∧ intOfStr t = some x ∧ 0 ≤ x) ↔ n = m := by
    constructor
    · intro g; exact Option.ext fun x => (g x).trans (h x).symm
    · rintro rfl; exact h
  apply key
  intro x
  cases chunked with
  | true => simp
  | false =>
    rcases value with _ | _ | ⟨c, t⟩
    · simp
    · simp
    · simp [Option.filter_eq_some_iff]
/-- What `begin` learns from the headers: `chunked`, by a Transfer-Encoding that is 'chunked' in any case of letters; then whether the connection closes, by `_check_close`; then the length. If the end of the body cannot be known by any of them, the connection closes too. -/
def FramingIs (status : Int) (h : U) (s : RS ω U) (R : Out (Exc U) (RS ω U) β) (k : RS ω U → Prop) : Prop :=
  Then (call (W.hget h (cs "transfer-encoding")) s) R fun te s => ∀ chunked : Bool, (chunked = true ↔ ∃ t, te = some t ∧ lower t = cs "chunked") →
    CheckCloseIs W h { s with r := { s.r with chunked := some chunked, chunkLeft := none } } R fun wc s =>
      Then (call (W.hget h (cs "content-length")) { s with r := { s.r with willClose := some wc, length := none } }) R fun cl s =>
        ∀ n, BodyLength status s.r.method chunked cl n → k { s with r := { s.r with length := n, willClose := some (wc || (!chunked && n.isNone)) } }
theorem framing_iff (status : Int) (h : U) (s : RS ω U) (R : Out (Exc U) (RS ω U) β) (k : RS ω U → Prop) : FramingIs W status h s R k ↔ Then (framing W status h s) R fun _ s => k s := by
  unfold FramingIs framing; stepsR
  refine then_congr fun te s => ?_
  have key : (∃ t, te = some t ∧ lower t = cs "chunked") ↔ isChunked te = true := by cases te <;> simp [isChunked]
  generalize isChunked te = c at key ⊢
  rw [key]
  have all (P : Bool → Prop) : (∀ b : Bool, (b = true ↔ c = true) → P b) ↔ P c := ⟨fun g => g c Iff.rfl, fun g b hb => by rwa [Bool.eq_iff_iff.2 hb]⟩
  rw [all, checkClose_iff]
  refine then_congr fun wc s => then_congr fun cl s => ?_
  simp only [bodyLength_iff, forall_eq]
/-- `begin`: nothing the second time. The version, the status and the reason, without white space around it, are set before the headers are read, and stay if that raises; an unknown version is an exception before they are read. -/
def BeginIs (max : Option Int) (s : RS ω U) (R : Out (Exc U) (RS ω U) β) (k : RS ω U → Prop) : Prop :=
  if s.r.headers.isSome then k s
  else InterimIs W max W.maxInterim { s with r := { s.r with maxHeaders := max } } R fun p s =>
    let s : RS ω U := { s with r := { s.r with code := some p.2.1, status := some p.2.1, reason := some (stripBy isWs p.2.2) } }
    let rest (v : Int) : Prop :=
      let s : RS ω U := { s with r := { s.r with version := some v } }
      match s.r.fp with
      | none => Raises R "AttributeError" (cs "'NoneType' object has no attribute 'readline'") s
      | some u => ParseIs W (u, max) s R fun h s =>
        let s : RS ω U := { s with r := { s.r with headers := some h } }
        if s.r.debug > 0 then Then (call (W.hitems h) s) R fun l s => EachIs (fun q s k => Then (call (W.print (cs "header: " ++ q.1 ++ cs ": " ++ q.2)) s) R fun _ s => k s) l s fun s => FramingIs W p.2.1 h s R k
        else FramingIs W p.2.1 h s R k
    if p.1 = cs "HTTP/1.0" ∨ p.1 = cs "HTTP/0.9" then rest 10
    else if (cs "HTTP/1.").isPrefixOf p.1 then rest 11
    else Raises R "UnknownProtocol" p.1 s
theorem begin_iff (max : Option Int) (s : RS ω U) (R : Out (Exc U) (RS ω U) β) (k : RS ω U → Prop) : BeginIs W max s R k ↔ Then (begin W max s) R fun _ s => k s := by
  unfold BeginIs begin; stepsR
  refine ite_iff Iff.rfl ?_
  rw [interim_iff]
  refine then_congr fun p s => ?_
  obtain ⟨v, st, rs⟩ := p
  dsimp only; stepsR
  refine ite_iff ?_ (ite_iff ?_ Iff.rfl)
  all_goals
    cases s.r.fp with
    | none => exact (then_errH ..).symm
    | some u =>
      dsimp only; rw [parse_iff]
      refine then_congr fun h s => ?_
      refine ite_iff (then_congr fun l s => ?_) (framing_iff ..)
      exact (each_iff (m := fun q : PStr × PStr => call (W.print (cs "header: " ++ q.1 ++ cs ": " ++ q.2))) (fun _ _ _ => Iff.rfl) l s _).trans (then_congr fun _ s => framing_iff ..)
end

end PyLean.CoreLibs.HttpMod

import PyLean.CoreLibs.HttpMod.TextRows

/-! The rows of a response: that the model does exactly what the statements say, and wrong functions that do not. -/

namespace PyLean.CoreLibs.HttpMod

open PyLean PyLean.CoreLibs.Cli

/-- A statement without a value. -/
def U1 {ι σ E : Type} {α : Type} (S : ι → σ → Out E σ α → (σ → Prop) → Prop) (i : ι) (s : σ) (R : Out E σ α) (k : Unit → σ → Prop) : Prop := S i s R (k ())
section
variable {ω U σ α : Type} (W : World ω U)
/-- `_parse_header_lines(lines)`: one call of the email parser, with all lines together, as Latin-1. -/
def ParseLinesIs [HasExt σ ω] (l : List Bytes) (s : σ) (R : Out (Exc U) σ α) (k : U → σ → Prop) : Prop := Then (call (W.parse l.flatten) s) R k

/-! ### Blocks of headers, and the head -/

theorem headersE [HasExt σ ω] : ValH (HeadersIs (σ := σ) W) (fun i => readHeaders W i.1 i.2) := valH fun i s R k => headers_iff W i s R k
theorem parseLinesE [HasExt σ ω] : ValH (ParseLinesIs (σ := σ) W) (fun l => parseLines W l) := valH fun _ _ _ _ => Iff.rfl
theorem parseE [HasExt σ ω] : ValH (ParseIs (σ := σ) W) (fun i => parseHeaders W i.1 i.2) := valH fun i s R k => parse_iff W i s R k
theorem initE [HasExt σ ω] : ValH (InitRIs (σ := σ) W) (initR W) := valH (initR_iff W)
theorem statusE : ValH (fun (_ : Unit) => StatusIs W) (fun _ => readStatus W) := valH fun _ s R k => status_iff W s R k
theorem checkE : ValH (CheckCloseIs W) (checkClose W) := valH (checkClose_iff W)
theorem beginE : ValH (U1 (BeginIs W)) (begin W) := valH fun i s R k => begin_iff W i s R (k ())
theorem closeConnE : ValH (U1 fun (_ : Unit) => CloseConnIs W) (fun _ => closeConn W) := valH fun _ s R k => closeConn_iff W s R (k ())
theorem flushE : ValH (U1 fun (_ : Unit) => FlushIs W) (fun _ => flushR W) := valH fun _ s R k => flush_iff W s R (k ())
theorem closeE : ValH (U1 fun (_ : Unit) => CloseIs W) (fun _ => closeR W) := valH fun _ s R k => close_iff W s R (k ())

/-! ### Reading -/

theorem safeE : ValH (SafeIs W) (safeRead W) := valH (safe_iff W)
theorem sizeE : ValH (fun (_ : Unit) => SizeIs W) (fun _ => chunkSize W) := valH fun _ s R k => size_iff W s R k
theorem trailerE : ValH (U1 fun (_ : Unit) => TrailerIs W) (fun _ => trailer W) := valH fun _ s R k => trailer_iff W s R (k ())
theorem leftE : ValH (fun (_ : Unit) => LeftIs W) (fun _ => getChunkLeft W) := valH fun _ s R k => left_iff W s R k
theorem readChunkedE : ValH (ReadChunkedIs W) (readChunked W) := valH (readChunked_iff W)
theorem safeIntoE : ValH (fun i : Nat × Nat => SafeIntoIs W i.1 i.2) (fun i => safeInto W i.1 i.2) := valH fun i s R k => safeInto_iff W i.1 i.2 s R k
theorem intoChunkedE : ValH (fun (_ : Unit) => IntoChunkedIs W) (fun _ => intoChunked W) := valH fun _ s R k => intoChunked_iff W s R k
theorem readE : ValH (ReadIs W) (readR W) := valH (read_iff W)
theorem readintoE : ValH (fun (_ : Unit) => ReadintoIs W) (fun _ => readinto W) := valH fun _ s R k => readinto_iff W s R k
theorem read1ChunkedE : ValH (Read1ChunkedIs W) (read1Chunked W) := valH (read1Chunked_iff W)
theorem read1E : ValH (Read1Is W) (read1R W) := valH (read1_iff W)
theorem peekChunkedE : ValH (fun (_ : Unit) => PeekChunkedIs W) (fun _ => peekChunked W) := valH fun _ s R k => peekChunked_iff W s R k
theorem peekE : ValH (PeekIs W) (peekR W) := valH (peek_iff W)
theorem readlineE : ValH (ReadlineIs W) (readlineR W) := valH (readline_iff W)
theorem filenoE : ValH (FilenoIs W) (fun _ => filenoR W) := valH (fileno_iff W)
theorem getheaderE : ValH (GetheaderIs W) (fun i => getheader W i.1 i.2) := valH (getheader_iff W)
theorem getheadersE : ValH (GetheadersIs W) (fun _ => getheaders W) := valH (getheaders_iff W)
end

section
variable {α ι : Type} [DecidableEq α]
theorem noR {S : ι → RS Sm Nat → Out (Exc Nat) (RS Sm Nat) α → (α → RS Sm Nat → Prop) → Prop} {m : ι → MS α} (h : ValH S m) (i : ι) (s : RS Sm Nat) {m' : ι → MS α} (hn : obR (m' i s) ≠ obR (m i s)) : ¬ ValH S m' := noH h i s obR hn
theorem noC {S : ι → CS Sm Nat → Out (Exc Nat) (CS Sm Nat) α → (α → CS Sm Nat → Prop) → Prop} {m : ι → CC α} (h : ValH S m) (i : ι) (s : CS Sm Nat) {m' : ι → CC α} (hn : obC (m' i s) ≠ obC (m i s)) : ¬ ValH S m' := noH h i s obC hn
end

/-- The lines `a: b`, and the empty one. -/
def ab : Bytes := cs "a: b\r\n"
def nl : Bytes := [13, 10]
def ok1 : Bytes := cs "HTTP/1.1 200 OK\r\n"
/-- Wrong: no limit on the length of a line; the limit of the caller not used; the empty line kept; one header too many allowed. -/
theorem headersWrong : ¬ ValH (HeadersIs T) (fun i => (readHeaders { T with maxLine := 99 } i.1 i.2 : MS _)) ∧ ¬ ValH (HeadersIs T) (fun i => (readHeaders T i.1 none : MS _)) ∧ ¬ ValH (HeadersIs T) (fun i => (do return (← readHeaders T i.1 i.2) ++ [nl] : MS _)) ∧
    ¬ ValH (HeadersIs T) (fun i => (readHeaders T i.1 (some (i.2.getD 2 + 1)) : MS _)) :=
  ⟨noR (headersE T) (70, none) (rs0 [List.replicate 30 97]) (by decide +kernel), noR (headersE T) (70, some 0) (rs0 [ab, nl]) (by decide +kernel), noR (headersE T) (70, none) (rs0 [ab, nl]) (by decide +kernel), noR (headersE T) (70, none) (rs0 [ab, ab, ab, nl]) (by decide +kernel)⟩
/-- Wrong: only the first line; an empty line after them; one parse for each line. -/
theorem parseLinesWrong : ¬ ValH (ParseLinesIs T) (fun l => (parseLines T (l.take 1) : MS _)) ∧ ¬ ValH (ParseLinesIs T) (fun l => (parseLines T (l ++ [nl]) : MS _)) ∧ ¬ ValH (ParseLinesIs T) (fun l => (do eachX (fun b => do let _ ← parseLines T [b]) l; parseLines T [] : MS _)) :=
  ⟨noR (parseLinesE T) [ab, ab] (rs0 []) (by decide +kernel), noR (parseLinesE T) [ab] (rs0 []) (by decide +kernel), noR (parseLinesE T) [ab] (rs0 []) (by decide +kernel)⟩
/-- Wrong: the limit of the caller not used; the lines read but not parsed; the parser called even if reading raises. -/
theorem parseWrong : ¬ ValH (ParseIs T) (fun i => (parseHeaders T i.1 none : MS _)) ∧ ¬ ValH (ParseIs T) (fun i => (do let _ ← readHeaders T i.1 i.2; parseLines T [] : MS _)) ∧ ¬ ValH (ParseIs T) (fun i => (tryX (parseHeaders T i.1 i.2) fun _ => some (parseLines T []) : MS _)) :=
  ⟨noR (parseE T) (70, some 0) (rs0 [ab, nl]) (by decide +kernel), noR (parseE T) (70, none) (rs0 [ab, nl]) (by decide +kernel), noR (parseE T) (70, some 0) (rs0 [ab, nl]) (by decide +kernel)⟩
/-- Wrong: the debug level lost; the method lost; the URL kept. -/
theorem initWrong : ¬ ValH (InitRIs T) (fun i => (newResp T i.1 0 i.2.2.1 : MS _)) ∧ ¬ ValH (InitRIs T) (fun i => (newResp T i.1 i.2.1 none : MS _)) ∧ ¬ ValH (InitRIs T) (fun i => (do return { (← newResp T i.1 i.2.1 i.2.2.1) with url := i.2.2.2 } : MS _)) :=
  ⟨noR (initE T) (60, 1, none, none) (rs0 []) (by decide +kernel), noR (initE T) (60, 0, some [], none) (rs0 []) (by decide +kernel), noR (initE T) (60, 0, none, some []) (rs0 []) (by decide +kernel)⟩
/-- Wrong: the reply is not printed; no limit on the line; a bad line does not close; an empty line is a BadStatusLine; every number is a status. -/
theorem statusWrong : ¬ ValH (fun (_ : Unit) => StatusIs T) (fun _ => readStatus { T with print := fun _ e => (.ok (), e) }) ∧ ¬ ValH (fun (_ : Unit) => StatusIs T) (fun _ => readStatus { T with maxLine := 99 }) ∧
    ¬ ValH (fun (_ : Unit) => StatusIs T) (fun _ => tryX (readStatus T) fun e => some (do setR fun r => { r with fp := some 70 }; raise e)) ∧ ¬ ValH (fun (_ : Unit) => StatusIs T) (fun _ => tryX (readStatus T) fun e => if e = .remote then some (raise (.badStatus [])) else none) ∧
    ¬ ValH (fun (_ : Unit) => StatusIs T) (fun _ => tryX (readStatus T) fun e => if e = .badStatus (cs "HTTP/1.1 99 x") then some (pure (cs "HTTP/1.1", 99, [120])) else none) :=
  ⟨noR (statusE T) () (rs0 [ok1] { debug := 1 }) (by decide +kernel), noR (statusE T) () (rs0 [List.replicate 30 97]) (by decide +kernel), noR (statusE T) () (rs0 [cs "x"]) (by decide +kernel), noR (statusE T) () (rs0 []) (by decide +kernel), noR (statusE T) () (rs0 [cs "HTTP/1.1 99 x"]) (by decide +kernel)⟩
def hd (l : List (PStr × PStr)) : Sm := { heads := l }
/-- Wrong: HTTP/1.1 like the others; 'close' only as it is; Keep-Alive not looked at; always closed before 1.1. -/
theorem checkWrong : ¬ ValH (CheckCloseIs T) (fun h => do setR (fun r => { r with version := some 10 }); checkClose T h) ∧ ¬ ValH (CheckCloseIs T) (fun h => do return (← call (T.hget h (cs "connection"))) = some (cs "close")) ∧
    ¬ ValH (CheckCloseIs T) (fun h => do
      let c ← call (T.hget h (cs "connection"))
      return ! hasWord c "keep-alive") ∧ ¬ ValH (CheckCloseIs T) (fun h => do if (← getH).r.version = some 11 then checkClose T h else pure true) :=
  ⟨noR (checkE T) 50 (rs0 [] { version := some 11 }) (by decide +kernel), noR (checkE T) 50 (rs0 [] { version := some 11 } (hd [(cs "connection", cs "Close, x")])) (by decide +kernel), noR (checkE T) 50 (rs0 [] { version := some 10 } (hd [(cs "keep-alive", cs "5")])) (by decide +kernel),
   noR (checkE T) 50 (rs0 [] { version := some 10 } (hd [(cs "connection", cs "keep-alive")])) (by decide +kernel)⟩
/-- Wrong: the limit of the caller not used; no limit on interim responses; a second call begins again; the body is not framed; the reason as it is. -/
theorem beginWrong : ¬ ValH (U1 (BeginIs T)) (fun _ => begin T none) ∧ ¬ ValH (U1 (BeginIs T)) (begin { T with maxInterim := 3 }) ∧ ¬ ValH (U1 (BeginIs T)) (fun m => do setR (fun r => { r with headers := none }); begin T m) ∧
    ¬ ValH (U1 (BeginIs T)) (fun m => do begin T m; setR fun r => { r with length := none }) ∧ ¬ ValH (U1 (BeginIs T)) (fun m => do begin T m; setR fun r => { r with reason := r.reason.map (· ++ [10]) }) :=
  ⟨noR (beginE T) (some 0) (rs0 [ok1, ab, nl]) (by decide +kernel), noR (beginE T) none (rs0 [cs "HTTP/1.1 100 C", nl, cs "HTTP/1.1 100 C", nl, ok1, nl]) (by decide +kernel), noR (beginE T) none (rs0 [ok1, nl] { headers := some 50 }) (by decide +kernel),
   noR (beginE T) none (rs0 [ok1, nl] {} (hd [(cs "content-length", cs "3")])) (by decide +kernel), noR (beginE T) none (rs0 [ok1, nl]) (by decide +kernel)⟩
def failing (l : List (Nat × Nat)) : Sm := { fail := l }
/-- Wrong: the file is gone only after it is closed; it is not closed; without a file nothing happens. -/
theorem closeConnWrong : ¬ ValH (U1 fun (_ : Unit) => CloseConnIs T) (fun _ => do onFp "close" T.close; setR fun r => { r with fp := none }) ∧ ¬ ValH (U1 fun (_ : Unit) => CloseConnIs T) (fun _ => setR fun r => { r with fp := none }) ∧
    ¬ ValH (U1 fun (_ : Unit) => CloseConnIs T) (fun _ => do if (← getH).r.fp = none then pure () else closeConn T) :=
  ⟨noR (closeConnE T) () (rs0 [] {} (failing [(10, 9)])) (by decide +kernel), noR (closeConnE T) () (rs0 []) (by decide +kernel), noR (closeConnE T) () { ext := {} } (by decide +kernel)⟩
/-- Wrong: also after `close`; never; an error without a file. -/
theorem flushWrong : ¬ ValH (U1 fun (_ : Unit) => FlushIs T) (fun _ => do if (← getH).r.fp = none then pure () else onFp "flush" T.flush) ∧ ¬ ValH (U1 fun (_ : Unit) => FlushIs T) (fun _ => pure ()) ∧ ¬ ValH (U1 fun (_ : Unit) => FlushIs T) (fun _ => onFp "flush" T.flush) :=
  ⟨noR (flushE T) () (rs0 [] { closed := true }) (by decide +kernel), noR (flushE T) () (rs0 []) (by decide +kernel), noR (flushE T) () { ext := {} } (by decide +kernel)⟩
/-- Wrong: the file is not flushed; the flag is not set; an exception of the flush leaves the file open; the file is closed only the first time. -/
theorem closeWrong : ¬ ValH (U1 fun (_ : Unit) => CloseIs T) (fun _ => do setR (fun r => { r with closed := true }); closeConn T) ∧ ¬ ValH (U1 fun (_ : Unit) => CloseIs T) (fun _ => do flushR T; closeConn T) ∧
    ¬ ValH (U1 fun (_ : Unit) => CloseIs T) (fun _ => do flushR T; setR (fun r => { r with closed := true }); closeConn T) ∧ ¬ ValH (U1 fun (_ : Unit) => CloseIs T) (fun _ => do if (← getH).r.closed then pure () else closeR T) :=
  ⟨noR (closeE T) () (rs0 []) (by decide +kernel), noR (closeE T) () (rs0 []) (by decide +kernel), noR (closeE T) () (rs0 [] {} (failing [(9, 9)])) (by decide +kernel), noR (closeE T) () (rs0 [] { closed := true }) (by decide +kernel)⟩

/-- Wrong: one read for all; what is missing counted wrong; a short read is not an error; all at once. -/
theorem safeWrong : ¬ ValH (SafeIs T) (fun n => onFp "read" fun u => T.read u (some n)) ∧ ¬ ValH (SafeIs T) (fun n => tryX (safeRead T n) fun e => match e with | .incomplete p _ => some (incomplete p (some n)) | _ => none) ∧
    ¬ ValH (SafeIs T) (fun n => tryX (safeRead T n) fun e => match e with | .incomplete p _ => some (pure p) | _ => none) ∧ ¬ ValH (SafeIs T) (safeRead { T with minBuf := 99 }) :=
  ⟨noR (safeE T) 3 (rs0 [[1]]) (by decide +kernel), noR (safeE T) 3 (rs0 [[1]]) (by decide +kernel), noR (safeE T) 3 (rs0 [[1]]) (by decide +kernel), noR (safeE T) 6 (rs0 [[1, 2, 3, 4, 5, 6]]) (by decide +kernel)⟩
/-- Wrong: a decimal number; an extension is an error; an error does not close; no limit on the line. -/
theorem sizeWrong : ¬ ValH (fun (_ : Unit) => SizeIs T) (fun _ => do return (intOf 10 (← onFp "readline" fun u => T.readline u 25)).getD 0) ∧ ¬ ValH (fun (_ : Unit) => SizeIs T) (fun _ => do
      match intOf 16 (← onFp "readline" fun u => T.readline u 25) with
      | some n => pure n
      | none => errH "ValueError" []) ∧ ¬ ValH (fun (_ : Unit) => SizeIs T) (fun _ => tryX (chunkSize T) fun e => some (do setR (fun r => { r with fp := some 70 }); raise e)) ∧ ¬ ValH (fun (_ : Unit) => SizeIs T) (fun _ => chunkSize { T with maxLine := 99 }) :=
  ⟨noR (sizeE T) () (rs0 [cs "10\r\n"]) (by decide +kernel), noR (sizeE T) () (rs0 [cs "a;b=c\r\n"]) (by decide +kernel), noR (sizeE T) () (rs0 [cs "x\r\n"]) (by decide +kernel), noR (sizeE T) () (rs0 [List.replicate 30 48]) (by decide +kernel)⟩
/-- Wrong: only one line; the limit on headers not used; no limit on lines. -/
theorem trailerWrong : ¬ ValH (U1 fun (_ : Unit) => TrailerIs T) (fun _ => do let _ ← onFp "readline" fun u => T.readline u 25) ∧ ¬ ValH (U1 fun (_ : Unit) => TrailerIs T) (fun _ => do
      let m := (← getH).r.maxHeaders
      setR fun r => { r with maxHeaders := none }
      trailer T
      setR fun r => { r with maxHeaders := m }) ∧ ¬ ValH (U1 fun (_ : Unit) => TrailerIs T) (fun _ => trailer { T with maxLine := 99 }) :=
  ⟨noR (trailerE T) () (rs0 [ab, nl]) (by decide +kernel), noR (trailerE T) () (rs0 [ab, nl] { maxHeaders := some 0 }) (by decide +kernel), noR (trailerE T) () (rs0 [List.replicate 30 97, nl]) (by decide +kernel)⟩
/-- Wrong: no CRLF after a chunk; the next size in the middle of a chunk; the end of the body leaves the file open; the ValueError as it is. -/
theorem leftWrong : ¬ ValH (fun (_ : Unit) => LeftIs T) (fun _ => do
      if (← getH).r.chunkLeft = some 0 then setR fun r => { r with chunkLeft := none } else pure ()
      getChunkLeft T) ∧ ¬ ValH (fun (_ : Unit) => LeftIs T) (fun _ => do setR (fun r => { r with chunkLeft := none }); getChunkLeft T) ∧
    ¬ ValH (fun (_ : Unit) => LeftIs T) (fun _ => do let c ← getChunkLeft T; setR (fun r => { r with fp := some 70 }); pure c) ∧ ¬ ValH (fun (_ : Unit) => LeftIs T) (fun _ => do let n ← chunkSize T; setR (fun r => { r with chunkLeft := some n }); pure (some n)) :=
  ⟨noR (leftE T) () (rs0 [nl, cs "1\r\n"] { chunkLeft := some 0 }) (by decide +kernel), noR (leftE T) () (rs0 [cs "1\r\n"] { chunkLeft := some 3 }) (by decide +kernel), noR (leftE T) () (rs0 [cs "0\r\n", nl]) (by decide +kernel), noR (leftE T) () (rs0 [cs "x\r\n"]) (by decide +kernel)⟩
/-- The body `abc` in the chunks `ab` and `c`. -/
def two : List Bytes := [cs "2\r\n", cs "ab", nl, cs "1\r\n", cs "c", nl, cs "0\r\n", nl]
/-- Wrong: always all; only one chunk; the whole chunks before a short one lost; before `begin` like a body without chunks. -/
theorem readChunkedWrong : ¬ ValH (ReadChunkedIs T) (fun _ => readChunked T none) ∧ ¬ ValH (ReadChunkedIs T) (fun a => read1Chunked T (a.getD (-1))) ∧
    ¬ ValH (ReadChunkedIs T) (fun a => tryX (readChunked T a) fun e => match e with | .incomplete _ x => some (incomplete [] x) | _ => none) ∧ ¬ ValH (ReadChunkedIs T) (fun a => chunksLoop T 6 [] (a.filter (0 ≤ ·))) :=
  ⟨noR (readChunkedE T) (some 1) (rs0 two chunky) (by decide +kernel), noR (readChunkedE T) none (rs0 two chunky) (by decide +kernel), noR (readChunkedE T) none (rs0 [cs "2\r\n", cs "ab", nl, cs "3\r\n", cs "c"] chunky) (by decide +kernel), noR (readChunkedE T) none (rs0 two) (by decide +kernel)⟩
def withBuf (n : Nat) (s : RS Sm Nat) : RS Sm Nat := { s with buf := List.replicate n 0 }
/-- Wrong: a short read is no error; the whole buffer as the part; what is missing not said. -/
theorem safeIntoWrong : ¬ ValH (fun i : Nat × Nat => SafeIntoIs T i.1 i.2) (fun i => intoAt T i.1 i.2) ∧ ¬ ValH (fun i : Nat × Nat => SafeIntoIs T i.1 i.2) (fun i => tryX (safeInto T i.1 i.2) fun e => match e with | .incomplete _ x => some (do incomplete (← getH).buf x) | _ => none) ∧
    ¬ ValH (fun i : Nat × Nat => SafeIntoIs T i.1 i.2) (fun i => tryX (safeInto T i.1 i.2) fun e => match e with | .incomplete p _ => some (incomplete p none) | _ => none) :=
  ⟨noR (safeIntoE T) (1, 2) (withBuf 4 (rs0 [[1]])) (by decide +kernel), noR (safeIntoE T) (1, 2) (withBuf 4 (rs0 [[1]])) (by decide +kernel), noR (safeIntoE T) (1, 2) (withBuf 4 (rs0 [[1]])) (by decide +kernel)⟩
/-- Wrong: one chunk only; before `begin` no AssertionError; the bytes that are there not in the IncompleteRead. -/
theorem intoChunkedWrong : ¬ ValH (fun (_ : Unit) => IntoChunkedIs T) (fun _ => do let c ← getChunkLeft T; safeInto T 0 (c.getD 0).toNat) ∧ ¬ ValH (fun (_ : Unit) => IntoChunkedIs T) (fun _ => do intoLoop T 6 0 (← getH).buf.length 0) ∧
    ¬ ValH (fun (_ : Unit) => IntoChunkedIs T) (fun _ => tryX (intoChunked T) fun e => match e with | .incomplete _ x => some (incomplete [] x) | _ => none) :=
  ⟨noR (intoChunkedE T) () (withBuf 3 (rs0 two chunky)) (by decide +kernel), noR (intoChunkedE T) () (withBuf 3 (rs0 two)) (by decide +kernel), noR (intoChunkedE T) () (withBuf 3 (rs0 [cs "2\r\n", cs "ab", nl] chunky)) (by decide +kernel)⟩
/-- Wrong: beyond the length; the length not counted down; a negative number is 0; HEAD does not close; a body that ends early gives what is there. -/
theorem readWrong : ¬ ValH (ReadIs T) (fun a => do
      let l := (← getH).r.length
      setR fun r => { r with length := none }
      let d ← readR T a
      setR fun r => { r with length := l.map fun n => n - d.length }
      pure d) ∧ ¬ ValH (ReadIs T) (fun a => do
      let l := (← getH).r.length
      let d ← readR T a
      setR fun r => { r with length := l }
      pure d) ∧ ¬ ValH (ReadIs T) (fun a => readR T (a.map fun n => max n 0)) ∧ ¬ ValH (ReadIs T) (fun a => do if (← getH).r.method = some (cs "HEAD") then pure [] else readR T a) ∧
    ¬ ValH (ReadIs T) (fun a => tryX (readR T a) fun e => match e with | .incomplete p _ => some (pure p) | _ => none) :=
  ⟨noR (readE T) (some 5) (rs0 [[1, 2, 3]] { plain with length := some 2 }) (by decide +kernel), noR (readE T) (some 1) (rs0 [[1, 2, 3]] { plain with length := some 2 }) (by decide +kernel), noR (readE T) (some (-1)) (rs0 [[1]] plain) (by decide +kernel),
   noR (readE T) none (rs0 [] { plain with method := some (cs "HEAD") }) (by decide +kernel), noR (readE T) none (rs0 [[1]] { plain with length := some 2 }) (by decide +kernel)⟩
/-- Wrong: beyond the length; chunks not read as such; the end does not close. -/
theorem readintoWrong : ¬ ValH (fun (_ : Unit) => ReadintoIs T) (fun _ => do intoAt T 0 (← getH).buf.length) ∧ ¬ ValH (fun (_ : Unit) => ReadintoIs T) (fun _ => do setR (fun r => { r with chunked := some false }); readinto T) ∧
    ¬ ValH (fun (_ : Unit) => ReadintoIs T) (fun _ => do let n ← readinto T; setR (fun r => { r with fp := some 70 }); pure n) :=
  ⟨noR (readintoE T) () (withBuf 3 (rs0 [[1, 2, 3]] { plain with length := some 2 })) (by decide +kernel), noR (readintoE T) () (withBuf 3 (rs0 two chunky)) (by decide +kernel), noR (readintoE T) () (withBuf 3 (rs0 [] plain)) (by decide +kernel)⟩
/-- Wrong: beyond the chunk; the end of the file is the end of the body; the rest of the chunk not counted; 0 reads nothing at all, not even the size. -/
theorem read1ChunkedWrong : ¬ ValH (Read1ChunkedIs T) (fun n => do
      match ← getChunkLeft T with
      | none => pure []
      | some _ => onFp "read1" fun u => T.read1 u n) ∧ ¬ ValH (Read1ChunkedIs T) (fun n => tryX (read1Chunked T n) fun e => match e with | .incomplete p _ => some (pure p) | _ => none) ∧
    ¬ ValH (Read1ChunkedIs T) (fun n => do let d ← read1Chunked T n; setR (fun r => { r with chunkLeft := none }); pure d) ∧ ¬ ValH (Read1ChunkedIs T) (fun n => if n = 0 then pure [] else read1Chunked T n) :=
  ⟨noR (read1ChunkedE T) 9 (rs0 two chunky) (by decide +kernel), noR (read1ChunkedE T) 1 (rs0 [cs "2\r\n"] chunky) (by decide +kernel), noR (read1ChunkedE T) 1 (rs0 two chunky) (by decide +kernel), noR (read1ChunkedE T) 0 (rs0 two chunky) (by decide +kernel)⟩
/-- Wrong: `read`; a negative number beyond the length; HEAD closes. -/
theorem read1Wrong : ¬ ValH (Read1Is T) (fun n => readR T (some n)) ∧ ¬ ValH (Read1Is T) (fun n => do if (← getH).r.chunked = some true then read1R T n else onFp "read1" fun u => T.read1 u n) ∧ ¬ ValH (Read1Is T) (fun n => do if (← getH).r.method = some (cs "HEAD") then do closeConn T; pure [] else read1R T n) :=
  ⟨noR (read1E T) 1 (rs0 [[1]] plain) (by decide +kernel), noR (read1E T) (-1) (rs0 [[1, 2, 3]] { plain with length := some 2 }) (by decide +kernel), noR (read1E T) 1 (rs0 [] { plain with method := some (cs "HEAD") }) (by decide +kernel)⟩
/-- Wrong: beyond the chunk; an IncompleteRead passes; it reads. -/
theorem peekChunkedWrong : ¬ ValH (fun (_ : Unit) => PeekChunkedIs T) (fun _ => do let _ ← getChunkLeft T; onFp "peek" fun u => T.peek u 2) ∧ ¬ ValH (fun (_ : Unit) => PeekChunkedIs T) (fun _ => do
      match ← getChunkLeft T with
      | none => pure []
      | some c => do return upTo c (← onFp "peek" fun u => T.peek u c)) ∧ ¬ ValH (fun (_ : Unit) => PeekChunkedIs T) (fun _ => read1Chunked T (-1)) :=
  ⟨noR (peekChunkedE T) () (rs0 [cs "2\r\n", cs "abc"] chunky) (by decide +kernel), noR (peekChunkedE T) () (rs0 [cs "x\r\n"] chunky) (by decide +kernel), noR (peekChunkedE T) () (rs0 two chunky) (by decide +kernel)⟩
/-- Wrong: the framing of chunks shown; the number not given to the file; something after the end. -/
theorem peekWrong : ¬ ValH (PeekIs T) (fun n => onFp "peek" fun u => T.peek u n) ∧ ¬ ValH (PeekIs T) (fun _ => peekR T 1) ∧ ¬ ValH (PeekIs T) (fun n => do if (← getH).r.fp = none then raise .remote else peekR T n) :=
  ⟨noR (peekE T) 1 (rs0 two chunky) (by decide +kernel), noR (peekE T) 2 (rs0 [[1]] plain) (by decide +kernel), noR (peekE T) 1 { ext := {} } (by decide +kernel)⟩
/-- Wrong: the limit not used; beyond the length; chunks read by the file, with their framing. -/
theorem readlineWrong : ¬ ValH (ReadlineIs T) (fun _ => readlineR T (-1)) ∧ ¬ ValH (ReadlineIs T) (fun n => do if (← getH).r.chunked = some true then readlineR T n else onFp "readline" fun u => T.readline u n) ∧ ¬ ValH (ReadlineIs T) (fun n => onFp "readline" fun u => T.readline u n) :=
  ⟨noR (readlineE T) 1 (rs0 [[1, 2]] plain) (by decide +kernel), noR (readlineE T) (-1) (rs0 [[1, 2, 3]] { plain with length := some 2 }) (by decide +kernel), noR (readlineE T) (-1) (rs0 two chunky) (by decide +kernel)⟩
/-- Wrong: without a file -1; a number of its own; a ValueError after `close`. -/
theorem filenoWrong : ¬ ValH (FilenoIs T) (fun _ => do if (← getH).r.fp = none then pure (-1) else filenoR T) ∧ ¬ ValH (FilenoIs T) (fun _ => pure 3) ∧ ¬ ValH (FilenoIs T) (fun _ => do if (← getH).r.closed then errH "ValueError" [] else filenoR T) :=
  ⟨noR (filenoE T) () { ext := {} } (by decide +kernel), noR (filenoE T) () (rs0 []) (by decide +kernel), noR (filenoE T) () (rs0 [] { closed := true }) (by decide +kernel)⟩
/-- Wrong: the first header only; the default not used; an empty header is none; None before the headers are there. -/
theorem getheaderWrong : ¬ ValH (GetheaderIs T) (fun i => do
      match ← call (T.hget 50 i.1) with
      | some t => pure (.str t)
      | none => getheader T i.1 i.2) ∧ ¬ ValH (GetheaderIs T) (fun i => getheader T i.1 .none) ∧ ¬ ValH (GetheaderIs T) (fun i => do
      match ← getheader T i.1 i.2 with
      | .str [] => pure i.2
      | v => pure v) ∧ ¬ ValH (GetheaderIs T) (fun i => do if (← getH).r.headers = none then pure .none else getheader T i.1 i.2) :=
  ⟨noR (getheaderE T) ([97], .none) (rs0 [] plain (hd [([97], [98]), ([97], [99])])) (by decide +kernel), noR (getheaderE T) ([97], .str [100]) (rs0 [] plain) (by decide +kernel), noR (getheaderE T) ([97], .none) (rs0 [] plain (hd [([97], [])])) (by decide +kernel), noR (getheaderE T) ([97], .none) (rs0 []) (by decide +kernel)⟩
/-- Wrong: none before they are there; in reverse; only one. -/
theorem getheadersWrong : ¬ ValH (GetheadersIs T) (fun _ => do if (← getH).r.headers = none then pure [] else getheaders T) ∧ ¬ ValH (GetheadersIs T) (fun _ => do return (← getheaders T).reverse) ∧ ¬ ValH (GetheadersIs T) (fun _ => do return (← getheaders T).take 1) :=
  ⟨noR (getheadersE T) () (rs0 []) (by decide +kernel), noR (getheadersE T) () (rs0 [] plain (hd [([97], [98]), ([98], [99])])) (by decide +kernel), noR (getheadersE T) () (rs0 [] plain (hd [([97], [98]), ([98], [99])])) (by decide +kernel)⟩

end PyLean.CoreLibs.HttpMod

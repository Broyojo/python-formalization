import PyLean.CoreLibs.HttpMod.Base

/-! HTTPResponse, and the functions for a header block. Lib/http/client.py, CPython 3.15.2. -/

namespace PyLean.CoreLibs.HttpMod

open PyLean PyLean.CoreLibs.Cli

/-- An HTTPResponse. -/
structure Resp (U : Type) where
  fp : Option U := none
  debug : Int := 0
  method : Option PStr := none
  /-- `headers` and `msg`, the same object. -/
  headers : Option U := none
  /-- none is `_UNKNOWN`, for these four, and for `code` that the attribute is not there. -/
  version : Option Int := none
  status : Option Int := none
  reason : Option PStr := none
  chunked : Option Bool := none
  code : Option Int := none
  /-- `chunk_left` and `length`; none is None. Before `begin` both are `_UNKNOWN`, which `read1`, `peek`, `readline` and `_get_chunk_left` look at in CPython and not here: a limit, stated in the entries. -/
  chunkLeft : Option Int := none
  length : Option Int := none
  willClose : Option Bool := none
  maxHeaders : Option Int := none
  /-- The flag `closed` of the C base class; `url`, which urllib sets. -/
  closed : Bool := false
  url : Option PStr := none
  deriving DecidableEq, Repr, Inhabited

/-- A response, the buffer that a caller of `readinto` gave, and everything outside. -/
structure RS (ω U : Type) where
  r : Resp U := {}
  buf : Bytes := []
  ext : ω
instance {ω U : Type} : HasExt (RS ω U) ω := ⟨RS.ext, fun e s => { s with ext := e }⟩
abbrev M (ω U α : Type) := XM (Exc U) (RS ω U) α

section
variable {ω U : Type} (W : World ω U)

def setR (f : Resp U → Resp U) : M ω U Unit := setH fun s => { s with r := f s.r }
/-- `self.fp.name(...)`. -/
def onFp {α : Type} (name : String) (f : U → Op ω U α) : M ω U α := do
  let s ← getH
  match s.r.fp with
  | some u => call (f u)
  | none => errH "AttributeError" (cs "'NoneType' object has no attribute '" ++ cs name ++ cs "'")
/-- `if self.debuglevel > 0: print(text)`. -/
def debug (t : PStr) : M ω U Unit := do
  let s ← getH
  if s.r.debug > 0 then call (W.print t) else pure ()

/-! ### Header blocks -/

def tooLong {σ α : Type} (what : String) : XM (Exc U) σ α := errH "LineTooLong" (cs "got more than " ++ intText W.maxLine ++ cs " bytes when reading " ++ cs what)
def blank (l : Bytes) : Bool := l = [13, 10] || l = [10] || l = []
/-- The loop of `_read_headers`, :233-241, and of `_read_and_discard_trailer`, :584-600, with `line` for a line of the file and `what` for 'header' or 'trailer', when `k` more lines may come. -/
def linesLoop {σ : Type} (line : XM (Exc U) σ Bytes) (what : String) (max : Int) : Nat → List Bytes → XM (Exc U) σ (List Bytes)
  | 0, acc => do
    let l ← line
    if l.length > W.maxLine then tooLong W (what ++ " line")
    else if blank l then pure acc
    else errH "HTTPException" (cs "got more than " ++ intText max ++ cs " " ++ cs what ++ cs "s")
  | k + 1, acc => do
    let l ← line
    if l.length > W.maxLine then tooLong W (what ++ " line")
    else if blank l then pure acc
    else linesLoop line what max k (acc ++ [l])
/-- `_read_headers`, :224-242, on the file `u`. -/
def readHeaders {σ : Type} [HasExt σ ω] (u : U) (max : Option Int) : XM (Exc U) σ (List Bytes) :=
  linesLoop W (call (W.readline u (W.maxLine + 1))) "header" (max.getD W.maxHeaders) (max.getD W.maxHeaders).toNat []
/-- `_parse_header_lines`, :244-256. -/
def parseLines {σ : Type} [HasExt σ ω] (l : List Bytes) : XM (Exc U) σ U := call (W.parse l.flatten)
/-- `parse_headers`, :258-262. -/
def parseHeaders {σ : Type} [HasExt σ ω] (u : U) (max : Option Int) : XM (Exc U) σ U := do parseLines W (← readHeaders W u max)

/-! ### Closing -/

/-- `_close_conn`, :449-452. -/
def closeConn : M ω U Unit := do
  let s ← getH
  setR fun r => { r with fp := none }
  match s.r.fp with
  | some u => call (W.close u)
  | none => errH "AttributeError" (cs "'NoneType' object has no attribute 'close'")
/-- `flush`, :466-469, with that of the base class. -/
def flushR : M ω U Unit := do
  let s ← getH
  if s.r.closed then errH "ValueError" (cs "I/O operation on closed file.")
  else match s.r.fp with
    | some u => call (W.flush u)
    | none => pure ()
/-- `close`, :454-459, with that of the base class: `flush`, and the flag in any case, once. -/
def closeR : M ω U Unit := finallyX (do
    let s ← getH
    if s.r.closed then pure () else finallyX (flushR W) (setR fun r => { r with closed := true })) (do
    let s ← getH
    if s.r.fp.isSome then closeConn W else pure ())

/-! ### The head -/

/-- `HTTPResponse(sock, debuglevel, method, url)`, :274-303. -/
def newResp {σ : Type} [HasExt σ ω] (sock : U) (debug : Int) (method : Option PStr) : XM (Exc U) σ (Resp U) := do
  let f ← call (W.makefile sock)
  pure { fp := some f, debug := debug, method := method }
/-- The three parts of a status line, :316-324: three words, where the third is the rest of the line; or two, with an empty reason. Anything else has an empty version. -/
def statusParts (line : PStr) : PStr × PStr × PStr := match words 2 line with
  | [v, s, r] => (v, s, r)
  | _ => match words 1 line with
    | [v, s] => (v, s, [])
    | _ => ([], [], [])
/-- `_read_status`, :305-336. -/
def readStatus : M ω U (PStr × Int × PStr) := do
  let line ← onFp "readline" fun u => W.readline u (W.maxLine + 1)
  if line.length > W.maxLine then tooLong W "status line"
  else do
    debug W (cs "reply: " ++ repr line)
    if line = [] then raise .remote
    else do
      let p := statusParts line
      if ¬ (cs "HTTP/").isPrefixOf p.1 then do
        closeConn W
        raise (.badStatus line)
      else match intOfStr p.2.1 with
        | none => raise (.badStatus line)
        | some n => if n < 100 ∨ n > 999 then raise (.badStatus line) else pure (p.1, n, p.2.2)
/-- `v and w in v.lower()`. -/
def hasWord (v : Option PStr) (w : String) : Bool := match v with | some v => isIn (cs w) (lower v) | none => false
/-- `_check_close`, :420-447. -/
def checkClose (h : U) : M ω U Bool := do
  let conn ← call (W.hget h (cs "connection"))
  let s ← getH
  if s.r.version = some 11 then pure (hasWord conn "close")
  else do
    let ka ← call (W.hget h (cs "keep-alive"))
    if (ka.getD []) ≠ [] then pure false
    else if hasWord conn "keep-alive" then pure false
    else do
      let p ← call (W.hget h (cs "proxy-connection"))
      pure (!hasWord p "keep-alive")
/-- A Python list of bytes as text. -/
def listRepr (l : List Bytes) : PStr := cs "[" ++ join (cs ", ") (l.map brepr) ++ cs "]"
/-- The loop over the interim responses, :349-360, when `k` more responses may come. -/
def interim (max : Option Int) : Nat → M ω U (PStr × Int × PStr)
  | 0 => errH "HTTPException" (cs "got more than " ++ intText W.maxInterim ++ cs " interim responses")
  | k + 1 => do
    let r ← readStatus W
    if r.2.1 ≠ 100 then pure r
    else do
      let l ← (do
        let s ← getH
        match s.r.fp with
        | some u => readHeaders W u max
        | none => errH "AttributeError" (cs "'NoneType' object has no attribute 'readline'"))
      debug W (cs "headers: " ++ listRepr l)
      interim max k
/-- `for x in l: f(x)`. -/
def eachX {E σ α : Type} (f : α → XM E σ Unit) : List α → XM E σ Unit
  | [] => pure ()
  | a :: l => do f a; eachX f l
/-- The length of the body by the headers, :393-410. -/
def bodyLength (status : Int) (method : Option PStr) (chunked : Bool) (value : Option PStr) : Option Int :=
  if status = 204 ∨ status = 304 ∨ (100 ≤ status ∧ status < 200) ∨ method = some (cs "HEAD") then some 0
  else if chunked then none
  else match value with
    | none | some [] => none
    | some v => (intOfStr v).filter fun n => decide (0 ≤ n)
def isChunked (te : Option PStr) : Bool := match te with | some t => decide (lower t = cs "chunked") | none => false
/-- What `begin` learns from the headers, :380-418. -/
def framing (status : Int) (h : U) : M ω U Unit := do
  let te ← call (W.hget h (cs "transfer-encoding"))
  let chunked := isChunked te
  setR fun r => { r with chunked := some chunked, chunkLeft := none }
  let wc ← checkClose W h
  setR fun r => { r with willClose := some wc, length := none }
  let cl ← call (W.hget h (cs "content-length"))
  setR fun r => { r with length := bodyLength status r.method chunked cl, willClose := some (wc || (!chunked && (bodyLength status r.method chunked cl).isNone)) }
/-- `begin`, :338-418. -/
def begin (max : Option Int) : M ω U Unit := do
  let s ← getH
  if s.r.headers.isSome then pure ()
  else do
    setR fun r => { r with maxHeaders := max }
    let (version, status, reason) ← interim W max W.maxInterim
    setR fun r => { r with code := some status, status := some status, reason := some (stripBy isWs reason) }
    if version = cs "HTTP/1.0" ∨ version = cs "HTTP/0.9" then setR fun r => { r with version := some 10 }
    else if (cs "HTTP/1.").isPrefixOf version then setR fun r => { r with version := some 11 }
    else errH "UnknownProtocol" version
    let s ← getH
    let h ← (match s.r.fp with
      | some u => parseHeaders W u max
      | none => errH "AttributeError" (cs "'NoneType' object has no attribute 'readline'"))
    setR fun r => { r with headers := some h }
    let s ← getH
    if s.r.debug > 0 then do
      let l ← call (W.hitems h)
      eachX (fun q => call (W.print (cs "header: " ++ q.1 ++ cs ": " ++ q.2))) l
    else pure ()
    framing W status h

/-! ### The chunks -/

def incomplete {α : Type} (p : Bytes) (e : Option Int) : M ω U α := raise (.incomplete p e)
/-- What the model gives for a loop that runs longer than `fuel`: no outcome of Python. -/
def outOf {α : Type} : M ω U α := errH "modelFuel" []
/-- `_read_next_chunk_size`, :561-575. -/
def chunkSize : M ω U Int := do
  let line ← onFp "readline" fun u => W.readline u (W.maxLine + 1)
  if line.length > W.maxLine then tooLong W "chunk size"
  else
    let l := line.takeWhile (· ≠ 59)
    match intOf 16 l with
    | some n => pure n
    | none => do
      closeConn W
      errH "ValueError" (cs "invalid literal for int() with base 16: " ++ (brepr l).take 200)
/-- `_read_and_discard_trailer`, :577-600. -/
def trailer : M ω U Unit := do
  let s ← getH
  let max := s.r.maxHeaders.getD W.maxHeaders
  let _ ← linesLoop W (onFp "readline" fun u => W.readline u (W.maxLine + 1)) "trailer" max max.toNat []
  pure ()
/-- The loop of `_safe_read`, :686-695: `data` is there, `cur` bytes were asked for. -/
def safeLoop (amt : Int) : Nat → Bytes → Int → M ω U Bytes
  | 0, _, _ => outOf
  | n + 1, data, cur => do
    let delta := min cur (amt - cur)
    let d ← onFp "read" fun u => W.read u (some delta)
    let data := data ++ d
    if (data.length : Int) ≥ amt then pure data
    else if (data.length : Int) < cur + delta then incomplete data (some (amt - data.length))
    else safeLoop amt n data (cur + delta)
/-- `_safe_read`, :670-695. -/
def safeRead (amt : Int) : M ω U Bytes := do
  let cur := min amt W.minBuf
  let data ← onFp "read" fun u => W.read u (some cur)
  if (data.length : Int) ≥ amt then pure data
  else if (data.length : Int) < cur then incomplete data (some (amt - data.length))
  else safeLoop W amt W.fuel data cur
/-- `_get_chunk_left`, :602-624. -/
def getChunkLeft : M ω U (Option Int) := do
  let s ← getH
  let c := s.r.chunkLeft
  if c = none ∨ c = some 0 then do
    if c = some 0 then do let _ ← safeRead W 2; pure () else pure ()
    let n ← tryX (chunkSize W) fun e => if isExc W e "ValueError" then some (incomplete [] none) else none
    if n = 0 then do
      trailer W
      closeConn W
      setR fun r => { r with chunkLeft := none }
      pure none
    else do
      setR fun r => { r with chunkLeft := some n }
      pure (some n)
  else pure c
/-- `except IncompleteRead: raise IncompleteRead(part)`. -/
def orPart {α : Type} (part : M ω U Bytes) (m : M ω U α) : M ω U α := tryX m fun e => if isExc W e "IncompleteRead" then some (do incomplete (← part) none) else none
/-- The loop of `_read_chunked`, :632-642, with the joined `value`. -/
def chunksLoop : Nat → Bytes → Option Int → M ω U Bytes
  | 0, _, _ => outOf
  | n + 1, value, amt => do
    match ← orPart W (pure value) (getChunkLeft W) with
    | none => pure value
    | some c =>
      if ∃ a ∈ amt, a ≤ c then do
        let a := amt.getD 0
        let d ← orPart W (pure value) (safeRead W a)
        setR fun r => { r with chunkLeft := some (c - a) }
        pure (value ++ d)
      else do
        let d ← orPart W (pure value) (safeRead W c)
        setR fun r => { r with chunkLeft := some 0 }
        chunksLoop n (value ++ d) (amt.map (· - c))
/-- `assert self.chunked != _UNKNOWN`. -/
def known : M ω U Unit := do
  let s ← getH
  if s.r.chunked = none then errH "AssertionError" [] else pure ()
/-- `_read_chunked`, :626-644. -/
def readChunked (amt : Option Int) : M ω U Bytes := do
  known
  chunksLoop W W.fuel [] (amt.filter fun a => decide (0 ≤ a))

/-! ### Into a buffer -/

/-- `l[:n]`. -/
def upTo {α : Type} (n : Int) (l : List α) : List α := if 0 ≤ n then l.take n.toNat else l.take (l.length - (-n).toNat)
/-- `self.fp.readinto(b)`, where `b` is the part of the buffer from `off` on with this length. -/
def intoAt (off len : Nat) : M ω U Int := do
  let (b, n) ← onFp "readinto" fun u => W.readinto u len
  let b := b.take len
  setH fun s => { s with buf := s.buf.take off ++ b ++ s.buf.drop (off + b.length) }
  pure n
/-- `_safe_readinto`, :697-703. -/
def safeInto (off len : Nat) : M ω U Int := do
  let n ← intoAt W off len
  if n < len then do
    let s ← getH
    incomplete (upTo n ((s.buf.drop off).take len)) (some (len - n))
  else pure n
/-- The loop of `_readinto_chunked`, :651-665: the rest of the buffer has the length `len` and begins at `off`; `total` bytes are there. -/
def intoLoop : Nat → Nat → Nat → Int → M ω U Int
  | 0, _, _, _ => outOf
  | n + 1, off, len, total => do
    let part : M ω U Bytes := do let s ← getH; pure (upTo total s.buf)
    match ← orPart W part (getChunkLeft W) with
    | none => pure total
    | some c =>
      if (len : Int) ≤ c then do
        let k ← orPart W part (safeInto W off len)
        setR fun r => { r with chunkLeft := some (c - k) }
        pure (total + k)
      else do
        let k ← orPart W part (safeInto W off (if 0 ≤ c then c.toNat else len - (-c).toNat))
        setR fun r => { r with chunkLeft := some 0 }
        intoLoop n (off + min k.toNat len) (len - k.toNat) (total + k)
/-- `_readinto_chunked`, :646-668. -/
def intoChunked : M ω U Int := do
  known
  let s ← getH
  intoLoop W W.fuel 0 s.buf.length 0

/-! ### The methods that read -/

def isHead (r : Resp U) : Bool := r.method = some (cs "HEAD")
/-- After a read that gave `got` bytes: a read that asked for something and got nothing closes; else the length goes down, and 0 closes. -/
def account (asked : Bool) (got : Int) : M ω U Unit := do
  let s ← getH
  if got = 0 ∧ asked then closeConn W
  else match s.r.length with
    | none => pure ()
    | some l => do
      setR fun r => { r with length := some (l - got) }
      if l - got = 0 then closeConn W else pure ()
/-- `n`, but not beyond the length; a negative number is no bound of its own if `neg`. -/
def clip (neg : Bool) (length : Option Int) (n : Int) : Int := match length with
  | some l => if (neg ∧ n < 0) ∨ n > l then l else n
  | none => n
/-- `read`, :487-525. -/
def readR (amt : Option Int) : M ω U Bytes := do
  let s ← getH
  if s.r.fp = none then pure []
  else if isHead s.r then do closeConn W; pure []
  else if s.r.chunked ≠ some false then readChunked W amt
  else match amt.filter fun a => decide (0 ≤ a) with
    | some a => do
      let a := clip false s.r.length a
      let d ← onFp "read" fun u => W.read u (some a)
      account W (a ≠ 0) d.length
      pure d
    | none => match s.r.length with
      | none => do
        let d ← onFp "read" fun u => W.read u none
        closeConn W
        pure d
      | some l => do
        let d ← tryX (safeRead W l) fun e => if isExc W e "IncompleteRead" then some (do closeConn W; raise e) else none
        setR fun r => { r with length := some 0 }
        closeConn W
        pure d
/-- `readinto`, :527-559, for a buffer that is in the state. -/
def readinto : M ω U Int := do
  let s ← getH
  if s.r.fp = none then pure 0
  else if isHead s.r then do closeConn W; pure 0
  else if s.r.chunked ≠ some false then intoChunked W
  else do
    let len := match s.r.length with | some l => if (s.buf.length : Int) > l then (upTo l s.buf).length else s.buf.length | none => s.buf.length
    let n ← intoAt W 0 len
    account W (len ≠ 0) n
    pure n
/-- `_read1_chunked`, :750-762. -/
def read1Chunked (n : Int) : M ω U Bytes := do
  match ← getChunkLeft W with
  | none => pure []
  | some c =>
    if n = 0 then pure []
    else do
      let d ← onFp "read1" fun u => W.read1 u (if 0 ≤ n ∧ n ≤ c then n else c)
      setR fun r => { r with chunkLeft := r.chunkLeft.map (· - d.length) }
      if d = [] then incomplete [] none else pure d
/-- `read1`, :705-722. -/
def read1R (n : Int) : M ω U Bytes := do
  let s ← getH
  if s.r.fp = none ∨ isHead s.r then pure []
  else if s.r.chunked = some true then read1Chunked W n
  else do
    let n := clip true s.r.length n
    let d ← onFp "read1" fun u => W.read1 u n
    account W (n ≠ 0) d.length
    pure d
/-- `_peek_chunked`, :764-775. -/
def peekChunked : M ω U Bytes := do
  match ← tryX (getChunkLeft W) fun e => if isExc W e "IncompleteRead" then some (pure none) else none with
  | none => pure []
  | some c => do
    let d ← onFp "peek" fun u => W.peek u c
    pure (upTo c d)
/-- `peek`, :724-731. -/
def peekR (n : Int) : M ω U Bytes := do
  let s ← getH
  if s.r.fp = none ∨ isHead s.r then pure []
  else if s.r.chunked = some true then peekChunked W
  else onFp "peek" fun u => W.peek u n
/-- The number of bytes of `p` up to the first newline, at most `limit` if that is not negative. -/
def ahead (p : Bytes) (limit : Int) : Nat :=
  let p := if limit < 0 then p else p.take limit.toNat
  (p.takeWhile (· ≠ 10)).length + if 10 ∈ p then 1 else 0
/-- `io.IOBase.readline(limit)`, Modules/_io/iobase.c:569-677, by `peek` and `read` of the response. -/
def baseReadline (limit : Int) : Nat → Bytes → M ω U Bytes
  | 0, _ => outOf
  | n + 1, b => do
    if 0 ≤ limit ∧ limit ≤ b.length then pure b
    else do
      let p ← peekR W 1
      let d ← readR W (some (if p = [] then 1 else ahead p (if limit < 0 then -1 else limit - b.length)))
      if d = [] then pure b
      else if d.getLast? = some 10 then pure (b ++ d)
      else baseReadline limit n (b ++ d)
/-- `readline`, :733-748. -/
def readlineR (limit : Int) : M ω U Bytes := do
  let s ← getH
  if s.r.fp = none ∨ isHead s.r then pure []
  else if s.r.chunked = some true then baseReadline W limit W.fuel []
  else do
    let n := clip true s.r.length limit
    let d ← onFp "readline" fun u => W.readline u n
    account W (n ≠ 0) d.length
    pure d

/-! ### The rest -/

/-- `fileno`, :777-778. -/
def filenoR : M ω U Int := onFp "fileno" W.fileno
/-- What `getheader` gives, and its `default`: None, a str, a list of str, or an object that is not iterable. -/
inductive HV (U : Type) where
  | none | str (s : PStr) | strs (l : List PStr) | obj (u : U)
  deriving DecidableEq, Repr
/-- `getheader`, :780-798. -/
def getheader (name : PStr) (dflt : HV U) : M ω U (HV U) := do
  let s ← getH
  match s.r.headers with
  | none => errH "ResponseNotReady" []
  | some h => do
    let l ← call (W.hall h name)
    match l.getD [] with
    | [] => pure (match dflt with | .strs l => .str (join (cs ", ") l) | d => d)
    | l => pure (.str (join (cs ", ") l))
/-- `getheaders`, :800-804. -/
def getheaders : M ω U (List (PStr × PStr)) := do
  let s ← getH
  match s.r.headers with
  | none => errH "ResponseNotReady" []
  | some h => call (W.hitems h)
/-- `isclosed`, `info`, `getcode`, `geturl`, `readable`: :471-485, :813-853. `__iter__` gives the response itself. -/
def isclosed : M ω U Bool := do return (← getH).r.fp.isNone
def info : M ω U (Option U) := do return (← getH).r.headers
def getcode : M ω U (Option Int) := do return (← getH).r.status
def geturl : M ω U PStr := do
  match (← getH).r.url with
  | some t => pure t
  | none => errH "AttributeError" (cs "'HTTPResponse' object has no attribute 'url'")
def readable : M ω U Bool := pure true
end

end PyLean.CoreLibs.HttpMod

import PyLean.CoreLibs.HttpMod.RespRows

/-! What the methods that read do, step by step. Lib/http/client.py:487-775, CPython 3.15.2. -/

namespace PyLean.CoreLibs.HttpMod

open PyLean PyLean.CoreLibs.Cli
set_option linter.unusedSectionVars false

section
variable {ω U α β : Type} (W : World ω U)

/-- `IncompleteRead(p, e)`. -/
def Short (R : Out (Exc U) (RS ω U) β) (p : Bytes) (e : Option Int) (s : RS ω U) : Prop := R = (.error (.incomplete p e), s)
/-- The bound of a loop of the model is reached: no outcome of Python. -/
def OutOf (R : Out (Exc U) (RS ω U) β) (s : RS ω U) : Prop := Raises R "modelFuel" [] s

/-! ### `_safe_read` -/

/-- With `data` there after asking for `cur` bytes: ask for as many again, but not more than `amt` in all. Enough gives everything; less than asked for is an IncompleteRead with all of it. -/
def MoreIs (amt : Int) : Nat → Bytes → Int → RS ω U → Out (Exc U) (RS ω U) β → (Bytes → RS ω U → Prop) → Prop
  | 0, _, _, s, R, _ => OutOf R s
  | n + 1, data, cur, s, R, k =>
    let next := min (2 * cur) amt
    FpIs "read" (fun u => W.read u (some (next - cur))) s R fun d s =>
      if amt ≤ (data ++ d).length then k (data ++ d) s else if ((data ++ d).length : Int) < next then Short R (data ++ d) (some (amt - (data ++ d).length)) s else MoreIs amt n (data ++ d) next s R k
theorem more_iff (amt : Int) : ∀ (n : Nat) (data : Bytes) (cur : Int) (s : RS ω U) (R : Out (Exc U) (RS ω U) β) (k : Bytes → RS ω U → Prop), MoreIs W amt n data cur s R k ↔ Then (safeLoop W amt n data cur s) R k
  | 0, _, _, s, R, k => by unfold MoreIs safeLoop outOf; exact (then_errH ..).symm
  | n + 1, data, cur, s, R, k => by
    have e : min (2 * cur) amt = cur + min cur (amt - cur) := by omega
    have e' : cur + min cur (amt - cur) - cur = min cur (amt - cur) := by omega
    unfold MoreIs safeLoop Short; stepsR; rw [e, e']
    exact fp_congr fun d s => ite_iff Iff.rfl (ite_iff Iff.rfl (more_iff amt n _ _ s R k))
/-- `_safe_read(amt)`: at first at most `_MIN_READ_BUF_SIZE` bytes, then twice as much each time. A file that gives more than it is asked for is believed. -/
def SafeIs (amt : Int) (s : RS ω U) (R : Out (Exc U) (RS ω U) β) (k : Bytes → RS ω U → Prop) : Prop :=
  let first := min amt W.minBuf
  FpIs "read" (fun u => W.read u (some first)) s R fun d s =>
    if amt ≤ d.length then k d s else if (d.length : Int) < first then Short R d (some (amt - d.length)) s else MoreIs W amt W.fuel d first s R k
theorem safe_iff (amt : Int) (s : RS ω U) (R : Out (Exc U) (RS ω U) β) (k : Bytes → RS ω U → Prop) : SafeIs W amt s R k ↔ Then (safeRead W amt s) R k := by
  unfold SafeIs safeRead Short; stepsR
  exact fp_congr fun d s => ite_iff Iff.rfl (ite_iff Iff.rfl (more_iff ..))

/-! ### Chunks -/

/-- `_read_next_chunk_size`: a line of at most `_MAXLINE` bytes; up to a ';' it is a number to the base 16, as `int` reads it; else the file is closed, and the ValueError is that of `int`. -/
def SizeIs (s : RS ω U) (R : Out (Exc U) (RS ω U) β) (k : Int → RS ω U → Prop) : Prop :=
  FpIs "readline" (fun u => W.readline u (W.maxLine + 1)) s R fun line s =>
    if line.length > W.maxLine then TooLong W R "chunk size" s
    else
      let digits := line.takeWhile (· ≠ 59)
      match intOf 16 digits with
      | some n => k n s
      | none => CloseConnIs W s R fun s => Raises R "ValueError" (cs "invalid literal for int() with base 16: " ++ (brepr digits).take 200) s
theorem size_iff (s : RS ω U) (R : Out (Exc U) (RS ω U) β) (k : Int → RS ω U → Prop) : SizeIs W s R k ↔ Then (chunkSize W s) R k := by
  unfold SizeIs chunkSize TooLong Raises tooLong; stepsR
  refine fp_congr fun line s => ite_iff Iff.rfl ?_
  cases intOf 16 (line.takeWhile (· ≠ 59)) with
  | some n => dsimp only; stepsR
  | none => dsimp only; stepsR; rw [then_closeConn]
/-- `_read_and_discard_trailer`: like the headers, with the limit that `begin` was given, else `_MAXHEADERS`. -/
def TrailerIs (s : RS ω U) (R : Out (Exc U) (RS ω U) β) (k : RS ω U → Prop) : Prop :=
  let max := match s.r.maxHeaders with | some n => n | none => W.maxHeaders
  LinesIs W (onFp "readline" fun u => W.readline u (W.maxLine + 1)) "trailer" max max.toNat [] s R fun _ s => k s
theorem trailer_iff (s : RS ω U) (R : Out (Exc U) (RS ω U) β) (k : RS ω U → Prop) : TrailerIs W s R k ↔ Then (trailer W s) R fun _ s => k s := by
  unfold TrailerIs trailer; stepsR
  cases h : s.r.maxHeaders <;> dsimp only [Option.getD] <;> exact lines_iff ..
/-- `_get_chunk_left`. In a chunk: what is left of it. At its end the CRLF is read first, whatever it is; then the next size, and a ValueError of that becomes an IncompleteRead without bytes. The size 0 reads the trailer, closes the file and gives None. -/
def LeftIs (s : RS ω U) (R : Out (Exc U) (RS ω U) β) (k : Option Int → RS ω U → Prop) : Prop :=
  let next (s : RS ω U) : Prop := Tries (chunkSize W s) (fun n s =>
      if n = 0 then TrailerIs W s R fun s => CloseConnIs W s R fun s => k none { s with r := { s.r with chunkLeft := none } }
      else k (some n) { s with r := { s.r with chunkLeft := some n } })
    fun e s => if isExc W e "ValueError" then Short R [] none s else R = (.error e, s)
  match s.r.chunkLeft with
  | none => next s
  | some n => if n = 0 then SafeIs W 2 s R fun _ s => next s else k (some n) s
theorem left_iff (s : RS ω U) (R : Out (Exc U) (RS ω U) β) (k : Option Int → RS ω U → Prop) : LeftIs W s R k ↔ Then (getChunkLeft W s) R k := by
  have next (s : RS ω U) : Tries (chunkSize W s) (fun n s =>
      if n = 0 then TrailerIs W s R fun s => CloseConnIs W s R fun s => k none { s with r := { s.r with chunkLeft := none } }
      else k (some n) { s with r := { s.r with chunkLeft := some n } })
      (fun e s => if isExc W e "ValueError" then Short R [] none s else R = (.error e, s)) ↔
      Then (tryX (chunkSize W) (fun e => if isExc W e "ValueError" then some (incomplete [] none) else none) s) R fun n s =>
        if n = 0 then Then (trailer W s) R fun _ s => CloseConnIs W s R fun s => k none { s with r := { s.r with chunkLeft := none } }
        else k (some n) { s with r := { s.r with chunkLeft := some n } } := by
    rw [then_try]
    refine tries_iff (fun n s => ite_iff (trailer_iff ..) Iff.rfl) fun e s => ?_
    by_cases h : isExc W e "ValueError" = true
    · rw [if_pos h, if_pos h]; unfold Short; stepsR
    · rw [if_neg h, if_neg h]
  unfold LeftIs getChunkLeft; stepsR; simp only [then_closeConn]
  rcases h : s.r.chunkLeft with _ | n
  · simp only [reduceCtorEq, or_false, ite_true, ite_false]; exact next s
  · by_cases g : n = 0
    · subst g; simp only [reduceCtorEq, false_or, ite_true]; rw [safe_iff]; exact then_congr fun _ s => next s
    · have : ¬ (some n = none ∨ some n = some 0) := by simp [g]
      rw [if_neg this]; simp only [g, ite_false]
/-- A step inside `try: ... except IncompleteRead: raise IncompleteRead(part)`. -/
def InTry (part : RS ω U → Bytes) (r : Out (Exc U) (RS ω U) α) (R : Out (Exc U) (RS ω U) β) (k : α → RS ω U → Prop) : Prop :=
  Tries r k fun e s => if isExc W e "IncompleteRead" then Short R (part s) none s else R = (.error e, s)
theorem inTry_iff (p : RS ω U → Bytes) (part : M ω U Bytes) (hp : ∀ s, part s = (.ok (p s), s)) (m : M ω U α) (s : RS ω U) (R : Out (Exc U) (RS ω U) β) (k : α → RS ω U → Prop) : InTry W p (m s) R k ↔ Then (orPart W part m s) R k := by
  unfold InTry orPart; rw [then_try]
  refine tries_iff (fun _ _ => Iff.rfl) fun e s => ?_
  by_cases h : isExc W e "IncompleteRead" = true
  · rw [if_pos h, if_pos h]; dsimp only; unfold Short; rw [then_bind, hp, then_ok, then_incomplete]
  · rw [if_neg h, if_neg h]
/-- `_read_chunked`: chunk after chunk, `value` so far, until `amt` bytes are there, the rest of a chunk stays for later, or until the last chunk. An IncompleteRead anywhere becomes one with the whole chunks, without the bytes of the last, short one, and without `expected`. -/
def ChunksIs : Nat → Bytes → Option Int → RS ω U → Out (Exc U) (RS ω U) β → (Bytes → RS ω U → Prop) → Prop
  | 0, _, _, s, R, _ => OutOf R s
  | n + 1, value, amt, s, R, k =>
    InTry W (fun _ => value) (getChunkLeft W s) R fun left s => match left with
    | none => k value s
    | some c =>
      let all : Prop := InTry W (fun _ => value) (safeRead W c s) R fun d s => ChunksIs n (value ++ d) (amt.map fun a => a - c) { s with r := { s.r with chunkLeft := some 0 } } R k
      match amt with
      | none => all
      | some a => if a ≤ c then InTry W (fun _ => value) (safeRead W a s) R fun d s => k (value ++ d) { s with r := { s.r with chunkLeft := some (c - a) } } else all
theorem chunks_iff : ∀ (n : Nat) (value : Bytes) (amt : Option Int) (s : RS ω U) (R : Out (Exc U) (RS ω U) β) (k : Bytes → RS ω U → Prop), ChunksIs W n value amt s R k ↔ Then (chunksLoop W n value amt s) R k
  | 0, _, _, s, R, k => by unfold ChunksIs chunksLoop outOf; exact (then_errH ..).symm
  | n + 1, value, amt, s, R, k => by
    unfold ChunksIs chunksLoop; rw [then_bind, inTry_iff W _ (pure value) (fun _ => rfl)]
    refine then_congr fun left s => ?_
    cases left with
    | none => dsimp only; stepsR
    | some c =>
      dsimp only
      have all : InTry W (fun _ => value) (safeRead W c s) R (fun d s => ChunksIs W n (value ++ d) (amt.map fun a => a - c) { s with r := { s.r with chunkLeft := some 0 } } R k) ↔
          Then ((do let d ← orPart W (pure value) (safeRead W c); setR fun r => { r with chunkLeft := some 0 }; chunksLoop W n (value ++ d) (amt.map (· - c)) : M ω U Bytes) s) R k := by
        rw [inTry_iff W _ (pure value) (fun _ => rfl)]; stepsR
        exact then_congr fun d s => chunks_iff n _ _ _ R k
      cases amt with
      | none => simp only [Option.not_mem_none, false_and, exists_false, ite_false]; exact all
      | some a =>
        simp only [Option.mem_def, Option.some.injEq, exists_eq_left', Option.getD_some, then_ite]
        refine ite_iff ?_ all
        rw [inTry_iff W _ (pure value) (fun _ => rfl)]; stepsR
/-- `_read_chunked(amt)`: before `begin` an AssertionError; None and a negative number read all. -/
def ReadChunkedIs (amt : Option Int) (s : RS ω U) (R : Out (Exc U) (RS ω U) β) (k : Bytes → RS ω U → Prop) : Prop :=
  if s.r.chunked = none then Raises R "AssertionError" [] s
  else ChunksIs W W.fuel [] (match amt with | some a => if a < 0 then none else some a | none => none) s R k
theorem known_iff (s : RS ω U) (R : Out (Exc U) (RS ω U) β) (k : Unit → RS ω U → Prop) : Then (known s) R k ↔ if s.r.chunked = none then Raises R "AssertionError" [] s else k () s := by unfold known Raises; stepsR
theorem filter_neg (amt : Option Int) : (match amt with | some a => if a < 0 then none else some a | none => none) = amt.filter fun a => decide (0 ≤ a) := by
  cases amt with
  | none => rfl
  | some a => by_cases h : a < 0 <;> simp [h, Option.filter, Int.not_le.2, Int.not_lt.1]
theorem readChunked_iff (amt : Option Int) (s : RS ω U) (R : Out (Exc U) (RS ω U) β) (k : Bytes → RS ω U → Prop) : ReadChunkedIs W amt s R k ↔ Then (readChunked W amt s) R k := by
  unfold ReadChunkedIs readChunked; rw [then_bind, known_iff, filter_neg]
  exact ite_iff Iff.rfl (chunks_iff ..)

/-! ### Into a buffer -/

/-- `self.fp.readinto` of `len` bytes of the buffer from `off` on: what the file writes replaces them, and the rest stays. -/
def IntoIs (off len : Nat) (s : RS ω U) (R : Out (Exc U) (RS ω U) β) (k : Int → RS ω U → Prop) : Prop :=
  FpIs "readinto" (fun u => W.readinto u len) s R fun q s => k q.2 { s with buf := s.buf.take off ++ q.1.take len ++ s.buf.drop (off + (q.1.take len).length) }
theorem into_iff (off len : Nat) (s : RS ω U) (R : Out (Exc U) (RS ω U) β) (k : Int → RS ω U → Prop) : IntoIs W off len s R k ↔ Then (intoAt W off len s) R k := by
  unfold IntoIs intoAt; stepsR
/-- `_safe_readinto`: fewer bytes than the buffer has room for are an IncompleteRead with them. -/
def SafeIntoIs (off len : Nat) (s : RS ω U) (R : Out (Exc U) (RS ω U) β) (k : Int → RS ω U → Prop) : Prop :=
  IntoIs W off len s R fun n s => if n < len then Short R (upTo n ((s.buf.drop off).take len)) (some (len - n)) s else k n s
theorem safeInto_iff (off len : Nat) (s : RS ω U) (R : Out (Exc U) (RS ω U) β) (k : Int → RS ω U → Prop) : SafeIntoIs W off len s R k ↔ Then (safeInto W off len s) R k := by
  unfold SafeIntoIs safeInto Short; stepsR; rw [into_iff]
/-- `_readinto_chunked`: the same loop as `_read_chunked`, into the `len` bytes from `off` on, with `total` bytes there. -/
def IntoLoopIs : Nat → Nat → Nat → Int → RS ω U → Out (Exc U) (RS ω U) β → (Int → RS ω U → Prop) → Prop
  | 0, _, _, _, s, R, _ => OutOf R s
  | n + 1, off, len, total, s, R, k =>
    InTry W (fun s => upTo total s.buf) (getChunkLeft W s) R fun left s => match left with
    | none => k total s
    | some c =>
      if (len : Int) ≤ c then InTry W (fun s => upTo total s.buf) (safeInto W off len s) R fun m s => k (total + m) { s with r := { s.r with chunkLeft := some (c - m) } }
      else InTry W (fun s => upTo total s.buf) (safeInto W off (if 0 ≤ c then c.toNat else len - (-c).toNat) s) R fun m s =>
        IntoLoopIs n (off + min m.toNat len) (len - m.toNat) (total + m) { s with r := { s.r with chunkLeft := some 0 } } R k
theorem intoLoop_iff : ∀ (n off len : Nat) (total : Int) (s : RS ω U) (R : Out (Exc U) (RS ω U) β) (k : Int → RS ω U → Prop), IntoLoopIs W n off len total s R k ↔ Then (intoLoop W n off len total s) R k
  | 0, _, _, _, s, R, k => by unfold IntoLoopIs intoLoop outOf; exact (then_errH ..).symm
  | n + 1, off, len, total, s, R, k => by
    have part {α : Type} (m : M ω U α) (s : RS ω U) (k : α → RS ω U → Prop) := inTry_iff W (fun s => upTo total s.buf) (do let s ← getH; pure (upTo total s.buf)) (fun _ => rfl) m s R k
    unfold IntoLoopIs intoLoop; dsimp only; rw [then_bind, part]
    refine then_congr fun left s => ?_
    cases left with
    | none => dsimp only; stepsR
    | some c =>
      dsimp only; rw [then_ite, part, part]
      refine ite_iff ?_ ?_
      · stepsR
      · stepsR; exact then_congr fun m s => intoLoop_iff n _ _ _ _ R k
def IntoChunkedIs (s : RS ω U) (R : Out (Exc U) (RS ω U) β) (k : Int → RS ω U → Prop) : Prop :=
  if s.r.chunked = none then Raises R "AssertionError" [] s else IntoLoopIs W W.fuel 0 s.buf.length 0 s R k
theorem intoChunked_iff (s : RS ω U) (R : Out (Exc U) (RS ω U) β) (k : Int → RS ω U → Prop) : IntoChunkedIs W s R k ↔ Then (intoChunked W s) R k := by
  unfold IntoChunkedIs intoChunked; rw [then_bind, known_iff]; stepsR
  exact ite_iff Iff.rfl (intoLoop_iff ..)

/-! ### The methods -/

/-- After `got` bytes for a call that asked for some if `asked`: nothing for something closes the file. Else a known length goes down by them, and the file is closed when it is 0. -/
def AccountIs (asked : Prop) [Decidable asked] (got : Int) (s : RS ω U) (R : Out (Exc U) (RS ω U) β) (k : RS ω U → Prop) : Prop :=
  if got = 0 ∧ asked then CloseConnIs W s R k
  else match s.r.length with
    | none => k s
    | some l =>
      let s : RS ω U := { s with r := { s.r with length := some (l - got) } }
      if l = got then CloseConnIs W s R k else k s
theorem account_iff (asked : Prop) [Decidable asked] (b : Bool) (hb : b = true ↔ asked) (got : Int) (s : RS ω U) (R : Out (Exc U) (RS ω U) β) (k : Unit → RS ω U → Prop) : AccountIs W asked got s R (k ()) ↔ Then (account W b got s) R k := by
  unfold AccountIs account; stepsR; rw [then_closeConn]
  have e : (got = 0 ∧ asked) ↔ (got = 0 ∧ b = true) := by rw [hb]
  by_cases h : got = 0 ∧ asked
  · rw [if_pos h, if_pos (e.1 h)]
  · rw [if_neg h, if_neg (fun g => h (e.2 g))]
    cases s.r.length with
    | none => dsimp only; stepsR
    | some l =>
      dsimp only; stepsR; rw [then_closeConn]
      by_cases g : l = got
      · rw [if_pos g, if_pos (by omega)]
      · rw [if_neg g, if_neg (by omega)]
/-- `read(amt)`. b"" when the file is gone, and for HEAD, which closes. Chunks by `_read_chunked`. With a number that is not negative: one read of it, but not beyond the length; fewer bytes than the length are no error. Without: the whole length by `_safe_read`, whose IncompleteRead closes the file first,
or everything up to the end of the file; then it is closed. -/
def ReadIs (amt : Option Int) (s : RS ω U) (R : Out (Exc U) (RS ω U) β) (k : Bytes → RS ω U → Prop) : Prop :=
  if s.r.fp = none then k [] s
  else if s.r.method = some (cs "HEAD") then CloseConnIs W s R (k [])
  else if s.r.chunked ≠ some false then ReadChunkedIs W amt s R k
  else
    let part (a : Int) := FpIs "read" (fun u => W.read u (some a)) s R fun d s => AccountIs W (a ≠ 0) d.length s R (k d)
    let rest := match s.r.length with
      | none => FpIs "read" (fun u => W.read u none) s R fun d s => CloseConnIs W s R (k d)
      | some l => Tries (safeRead W l s) (fun d s => CloseConnIs W { s with r := { s.r with length := some 0 } } R (k d)) fun e s => if isExc W e "IncompleteRead" then CloseConnIs W s R fun s => R = (.error e, s) else R = (.error e, s)
    match amt with
    | none => rest
    | some a => if a < 0 then rest else part (match s.r.length with | some l => min a l | none => a)
theorem read_iff (amt : Option Int) (s : RS ω U) (R : Out (Exc U) (RS ω U) β) (k : Bytes → RS ω U → Prop) : ReadIs W amt s R k ↔ Then (readR W amt s) R k := by
  unfold ReadIs readR isHead; stepsR; rw [then_closeConn, readChunked_iff]
  refine ite_iff Iff.rfl ?_
  simp only [decide_eq_true_eq]
  refine ite_iff Iff.rfl (ite_iff Iff.rfl ?_)
  rw [← filter_neg]
  have rest : (match s.r.length with
      | none => FpIs "read" (fun u => W.read u none) s R fun d s => CloseConnIs W s R (k d)
      | some l => Tries (safeRead W l s) (fun d s => CloseConnIs W { s with r := { s.r with length := some 0 } } R (k d)) fun e s => if isExc W e "IncompleteRead" then CloseConnIs W s R fun s => R = (.error e, s) else R = (.error e, s)) ↔
      Then ((match s.r.length with
      | none => do
        let d ← onFp "read" fun u => W.read u none
        closeConn W
        pure d
      | some l => do
        let d ← tryX (safeRead W l) fun e => if isExc W e "IncompleteRead" then some (do closeConn W; raise e) else none
        setR fun r => { r with length := some 0 }
        closeConn W
        pure d : M ω U Bytes) s) R k := by
    cases s.r.length with
    | none => dsimp only; stepsR; simp only [then_closeConn]
    | some l =>
      dsimp only; stepsR; rw [then_try]; simp only [then_closeConn]
      refine tries_iff (fun _ _ => Iff.rfl) fun e s => ?_
      by_cases h : isExc W e "IncompleteRead" = true
      · rw [if_pos h, if_pos h]; dsimp only; stepsR; rw [then_closeConn]
      · rw [if_neg h, if_neg h]
  cases amt with
  | none => exact rest
  | some a =>
    dsimp only
    by_cases h : a < 0
    · rw [if_pos h, if_pos h]; exact rest
    · rw [if_neg h, if_neg h]; dsimp only; stepsR
      have e : (match s.r.length with | some l => min a l | none => a) = clip false s.r.length a := by
        unfold clip; cases s.r.length with
        | none => rfl
        | some l => simp only [Bool.false_eq_true, false_and, false_or]; split <;> omega
      rw [e]
      exact fp_congr fun d s => account_iff W _ _ (by simp) _ s R fun _ s => k d s
/-- `readinto(b)`, for the buffer in the state: like `read` with its length, for which there is no `_safe_readinto`; without chunks it is one call of the file, for at most the length. -/
def ReadintoIs (s : RS ω U) (R : Out (Exc U) (RS ω U) β) (k : Int → RS ω U → Prop) : Prop :=
  if s.r.fp = none then k 0 s
  else if s.r.method = some (cs "HEAD") then CloseConnIs W s R (k 0)
  else if s.r.chunked ≠ some false then IntoChunkedIs W s R k
  else
    let len := match s.r.length with | some l => if (s.buf.length : Int) > l then (upTo l s.buf).length else s.buf.length | none => s.buf.length
    IntoIs W 0 len s R fun n s => AccountIs W (len ≠ 0) n s R (k n)
theorem readinto_iff (s : RS ω U) (R : Out (Exc U) (RS ω U) β) (k : Int → RS ω U → Prop) : ReadintoIs W s R k ↔ Then (readinto W s) R k := by
  unfold ReadintoIs readinto isHead; stepsR; rw [then_closeConn, intoChunked_iff]
  refine ite_iff Iff.rfl ?_
  simp only [decide_eq_true_eq]
  refine ite_iff Iff.rfl (ite_iff Iff.rfl ?_)
  try dsimp only
  rw [into_iff]
  exact then_congr fun n s => account_iff W _ _ decide_eq_true_iff _ s R fun _ s => k n s
/-- `_read1_chunked(n)`: b"" after the last chunk and, once the size is known, for 0. Else one `read1`, for `n` bytes, or for the rest of the chunk if that is less or `n` is negative; nothing is an IncompleteRead. -/
def Read1ChunkedIs (n : Int) (s : RS ω U) (R : Out (Exc U) (RS ω U) β) (k : Bytes → RS ω U → Prop) : Prop :=
  LeftIs W s R fun left s => match left with
    | none => k [] s
    | some c => if n = 0 then k [] s else FpIs "read1" (fun u => W.read1 u (if n < 0 ∨ c < n then c else n)) s R fun d s =>
        let s : RS ω U := { s with r := { s.r with chunkLeft := s.r.chunkLeft.map fun c => c - d.length } }
        if d = [] then Short R [] none s else k d s
theorem read1Chunked_iff (n : Int) (s : RS ω U) (R : Out (Exc U) (RS ω U) β) (k : Bytes → RS ω U → Prop) : Read1ChunkedIs W n s R k ↔ Then (read1Chunked W n s) R k := by
  unfold Read1ChunkedIs read1Chunked; rw [then_bind, left_iff]
  refine then_congr fun left s => ?_
  cases left with
  | none => dsimp only; stepsR
  | some c =>
    dsimp only; stepsR
    refine ite_iff Iff.rfl ?_
    have e : (if n < 0 ∨ c < n then c else n) = if 0 ≤ n ∧ n ≤ c then n else c := by split <;> split <;> omega
    rw [e]; exact Iff.rfl
/-- `read1(n)`: b"" when the file is gone, and for HEAD, which does not close here. Else one `read1` of the file, for `n` or, if `n` is negative or more, for the length. -/
def Read1Is (n : Int) (s : RS ω U) (R : Out (Exc U) (RS ω U) β) (k : Bytes → RS ω U → Prop) : Prop :=
  if s.r.fp = none ∨ s.r.method = some (cs "HEAD") then k [] s
  else if s.r.chunked = some true then Read1ChunkedIs W n s R k
  else
    let n := match s.r.length with | some l => if n < 0 ∨ l < n then l else n | none => n
    FpIs "read1" (fun u => W.read1 u n) s R fun d s => AccountIs W (n ≠ 0) d.length s R (k d)
theorem clip_eq (length : Option Int) (n : Int) : clip true length n = match length with | some l => if n < 0 ∨ l < n then l else n | none => n := by
  unfold clip; cases length <;> simp [gt_iff_lt]
theorem read1_iff (n : Int) (s : RS ω U) (R : Out (Exc U) (RS ω U) β) (k : Bytes → RS ω U → Prop) : Read1Is W n s R k ↔ Then (read1R W n s) R k := by
  unfold Read1Is read1R isHead; stepsR; rw [read1Chunked_iff]
  simp only [decide_eq_true_eq]
  refine ite_iff Iff.rfl (ite_iff Iff.rfl ?_)
  try dsimp only
  rw [clip_eq]
  exact fp_congr fun d s => account_iff W _ _ (by simp) _ s R fun _ s => k d s
/-- `_peek_chunked`: b"" after the last chunk, and also if the next size cannot be read; else what the file peeks, cut to the chunk. -/
def PeekChunkedIs (s : RS ω U) (R : Out (Exc U) (RS ω U) β) (k : Bytes → RS ω U → Prop) : Prop :=
  Tries (getChunkLeft W s) (fun left s => match left with
      | none => k [] s
      | some c => FpIs "peek" (fun u => W.peek u c) s R fun d s => k (upTo c d) s)
    fun e s => if isExc W e "IncompleteRead" then k [] s else R = (.error e, s)
theorem peekChunked_iff (s : RS ω U) (R : Out (Exc U) (RS ω U) β) (k : Bytes → RS ω U → Prop) : PeekChunkedIs W s R k ↔ Then (peekChunked W s) R k := by
  unfold PeekChunkedIs peekChunked; rw [then_bind, then_try]
  refine tries_iff (fun left s => ?_) fun e s => ?_
  · cases left with
    | none => dsimp only; stepsR
    | some c => dsimp only; stepsR
  · by_cases h : isExc W e "IncompleteRead" = true
    · rw [if_pos h, if_pos h]; dsimp only; stepsR
    · rw [if_neg h, if_neg h]
/-- `peek(n)`: without chunks what the file peeks for `n`, also beyond the length. -/
def PeekIs (n : Int) (s : RS ω U) (R : Out (Exc U) (RS ω U) β) (k : Bytes → RS ω U → Prop) : Prop :=
  if s.r.fp = none ∨ s.r.method = some (cs "HEAD") then k [] s
  else if s.r.chunked = some true then PeekChunkedIs W s R k
  else FpIs "peek" (fun u => W.peek u n) s R k
theorem peek_iff (n : Int) (s : RS ω U) (R : Out (Exc U) (RS ω U) β) (k : Bytes → RS ω U → Prop) : PeekIs W n s R k ↔ Then (peekR W n s) R k := by
  unfold PeekIs peekR isHead; stepsR; rw [peekChunked_iff]
  simp only [decide_eq_true_eq]
/-- The loop of `io.IOBase.readline` over the methods of the response: `peek(1)`; `read` of what it shows up to a newline, but not more than is left of the limit, or of 1 byte if it shows nothing; until a newline, nothing, or the limit. -/
def BaseLineIs (limit : Int) : Nat → Bytes → RS ω U → Out (Exc U) (RS ω U) β → (Bytes → RS ω U → Prop) → Prop
  | 0, _, s, R, _ => OutOf R s
  | n + 1, b, s, R, k =>
    if 0 ≤ limit ∧ limit ≤ b.length then k b s
    else PeekIs W 1 s R fun p s => ReadIs W (some (if p = [] then 1 else ahead p (if limit < 0 then -1 else limit - b.length))) s R fun d s =>
      if d = [] then k b s else if d.getLast? = some 10 then k (b ++ d) s else BaseLineIs limit n (b ++ d) s R k
theorem baseLine_iff (limit : Int) : ∀ (n : Nat) (b : Bytes) (s : RS ω U) (R : Out (Exc U) (RS ω U) β) (k : Bytes → RS ω U → Prop), BaseLineIs W limit n b s R k ↔ Then (baseReadline W limit n b s) R k
  | 0, _, s, R, k => by unfold BaseLineIs baseReadline outOf; exact (then_errH ..).symm
  | n + 1, b, s, R, k => by
    unfold BaseLineIs baseReadline; stepsR
    refine ite_iff Iff.rfl ?_
    rw [peek_iff]; refine then_congr fun p s => ?_
    rw [read_iff]; exact then_congr fun d s => ite_iff Iff.rfl (ite_iff Iff.rfl (baseLine_iff limit n _ s R k))
/-- `readline(limit)`: with chunks that of the base class; else one of the file, for `limit` or, if that is negative or more, for the length. -/
def ReadlineIs (limit : Int) (s : RS ω U) (R : Out (Exc U) (RS ω U) β) (k : Bytes → RS ω U → Prop) : Prop :=
  if s.r.fp = none ∨ s.r.method = some (cs "HEAD") then k [] s
  else if s.r.chunked = some true then BaseLineIs W limit W.fuel [] s R k
  else
    let n := match s.r.length with | some l => if limit < 0 ∨ l < limit then l else limit | none => limit
    FpIs "readline" (fun u => W.readline u n) s R fun d s => AccountIs W (n ≠ 0) d.length s R (k d)
theorem readline_iff (limit : Int) (s : RS ω U) (R : Out (Exc U) (RS ω U) β) (k : Bytes → RS ω U → Prop) : ReadlineIs W limit s R k ↔ Then (readlineR W limit s) R k := by
  unfold ReadlineIs readlineR isHead; stepsR; rw [baseLine_iff]
  simp only [decide_eq_true_eq]
  refine ite_iff Iff.rfl (ite_iff Iff.rfl ?_)
  try dsimp only
  rw [clip_eq]
  exact fp_congr fun d s => account_iff W _ _ (by simp) _ s R fun _ s => k d s
end

end PyLean.CoreLibs.HttpMod

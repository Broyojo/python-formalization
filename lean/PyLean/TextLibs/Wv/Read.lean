import PyLean.TextLibs.Wv.Chunk

/-! `Wave_read` and `open`, Lib/wave.py:228-423, 693-704: the bodies, and what they do on every path. -/

namespace PyLean.TextLibs.Wv

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb

/-- What `_read_fmt_chunk` stores; `_framesize`, `_comptype` and `_compname` follow from it. -/
structure Fmt where
  format : Nat
  nch : Nat
  rate : Nat
  width : Nat
  deriving DecidableEq, Repr
/-- The attributes of a `Wave_read` made by the constructor. `riff` is the chunk that `_file` was at first: the data chunk reads through it, also when `_file` is None after `close`. -/
structure Rd where
  gone : Bool := false
  opened : Bool := false
  riff : Chunk
  data : Chunk
  fmt : Fmt
  nframes : Int
  soundpos : Int := 0
  seekNeeded : Bool := false
  deriving DecidableEq, Repr
def Rd.framesize (r : Rd) : Int := r.fmt.nch * r.fmt.width

def pcmId : B := [1, 0, 0, 0, 0, 0, 0x10, 0, 0x80, 0, 0, 0xaa, 0, 0x38, 0x9b, 0x71]
def hex2 (b : Nat) : List Char := [Nat.digitChar (b / 16), Nat.digitChar (b % 16)]
/-- `str(uuid.UUID(bytes_le=d))` for 16 bytes: the first three groups have their bytes in the other order -/
def uuidText (d : B) : String := "-".intercalate ([[3, 2, 1, 0], [5, 4], [7, 6], [8, 9], [10, 11, 12, 13, 14, 15]].map fun g => String.ofList (g.flatMap fun i => hex2 (d.getD i 0)))

section
variable {U : Type}

/-- `_read_fmt_chunk(chunk)`, :389-423, for any `chunk.read` -/
def readFmt (F : In U) : M U Fmt := do
  let d ← need F 14 (F.read 14)
  let format := num d 0 2
  if format ≠ 1 ∧ format ≠ 3 ∧ format ≠ 0xFFFE then raise (werr s!"unknown format: {format}") else
  let w ← need F 2 (F.read 2)
  if format = 0xFFFE then
    let _ ← need F 8 (F.read 8)
    let sub ← need F 16 (F.read 16)
    if sub ≠ pcmId then raise (werr (if sub.length = 16 then "unknown extended format: " ++ uuidText sub else "unknown extended format")) else rest d w
  else rest d w
where
  /-- :416-423 -/
  rest (d w : B) : M U Fmt := do
    let width := (num w 0 2 + 7) / 8
    if width = 0 then raise (werr "bad sample width") else
    if num d 2 2 = 0 then raise (werr "bad # of channels") else
    return { format := num d 0 2, nch := num d 2 2, rate := num d 4 4, width }
/-- A pass of the loop of `initfp`, :273-290, inside of the RIFF chunk `F`: the format so far goes on, or the loop ends with the data chunk, if there is one -/
def initPass (n : Nat) (F : In U) (fmt : Option Fmt) : M U (Option Fmt ⊕ (Option Fmt × Option Chunk)) := do
  let c ← tryX (do return some (← chunkInit F true false false)) fun e => if F.isEOF e = true then some (pure none) else none
  match c with
  | none => return .inr (fmt, none)
  | some c =>
    if c.name = cs "fmt " then
      let (f, c) ← within c (readFmt (Chunk.asIn F))
      let _ ← within c (chunkSkip F n)
      return .inl (some f)
    else if c.name = cs "data" then
      if fmt = none then raise (werr "data chunk before fmt chunk") else return .inr (fmt, some c)
    else
      let _ ← within c (chunkSkip F n)
      return .inl fmt
/-- `initfp(file)`, :263-292 -/
def readInit (n : Nat) (F : In U) : M U Rd := do
  let riff ← chunkInit F true false false
  if riff.name ≠ cs "RIFF" then raise (werr "file does not start with RIFF id") else
  let (r, riff) ← within riff (do
    let w ← chunkRead F 4
    if w ≠ cs "WAVE" then raise (werr "not a WAVE file") else
    whileX (initPass n (Chunk.asIn F)) n none)
  match r with
  | (some f, some c) => return { riff, data := c, fmt := f, nframes := c.size.fdiv ((f.nch : Int) * f.width) }
  | _ => raise (werr "fmt chunk and/or data chunk missing")
/-- `except: if self._i_opened_the_file: f.close(); raise`, :300-305, 461-466 -/
def orClose {α : Type} (F : Fl U) (isPath : Bool) (m : M U α) : M U α :=
  tryX m fun e => some (do if isPath = true then F.close; raise e else raise e)
/-- `Wave_read.__init__(f)`, :294-305; `isPath` is `isinstance(f, (bytes, str, os.PathLike))` -/
def readNew (n : Nat) (F : Fl U) (isPath : Bool) : M U Rd := do
  if isPath = true then F.openF "rb"
  orClose F isPath (do let r ← readInit n F.toIn; return { r with opened := isPath })
/-- `close`, :326-331 -/
def readClose (F : Fl U) : M (Rd × U) Unit := do
  set_ fun r => { r with gone := true }
  let r ← self_
  if r.opened = true then
    set_ fun r => { r with opened := false }
    low F.close
  else return ()
/-- `__del__`, :307-308, and `__exit__(*args)`, :313-314 -/
def readDel (F : Fl U) : M (Rd × U) Unit := readClose F
def readExit (F : Fl U) : M (Rd × U) Unit := readClose F
/-- `getfp`, :319-320: `_file`, the RIFF chunk or None -/
def getfp : M (Rd × U) (Option Chunk) := do let r ← self_; return if r.gone = true then none else some r.riff
/-- `rewind`, :322-324 -/
def rewind : M (Rd × U) Unit := do
  set_ fun r => { r with seekNeeded := true }
  set_ fun r => { r with soundpos := 0 }
structure Params where
  nch : Int
  width : Int
  rate : Int
  nframes : Int
  comptype : T
  compname : T
  deriving DecidableEq, Repr
/-- The methods that give one attribute, :310-311 (`__enter__`, which gives the object itself) and :333-355 -/
def readEnter : M (Rd × U) Rd := self_
def readTell : M (Rd × U) Int := do return (← self_).soundpos
def getnchannels : M (Rd × U) Int := do return (← self_).fmt.nch
def getnframes : M (Rd × U) Int := do return (← self_).nframes
def getsampwidth : M (Rd × U) Int := do return (← self_).fmt.width
def getframerate : M (Rd × U) Int := do return (← self_).fmt.rate
def getformat : M (Rd × U) Int := do return (← self_).fmt.format
def getcomptype : M (Rd × U) T := do let _ ← self_; return cs "NONE"
def getcompname : M (Rd × U) T := do let _ ← self_; return cs "not compressed"
/-- `getparams`, :357-360 -/
def getparams : M (Rd × U) Params := do
  return { nch := ← getnchannels, width := ← getsampwidth, rate := ← getframerate, nframes := ← getnframes, comptype := ← getcomptype, compname := ← getcompname }
/-- `setpos(pos)`, :362-366 -/
def setpos (pos : Int) : M (Rd × U) Unit := do
  let r ← self_
  if pos < 0 ∨ pos > r.nframes then raise (werr "position not in range") else
  set_ fun r => { r with soundpos := pos }
  set_ fun r => { r with seekNeeded := true }
/-- A method of the data chunk, which reads from the RIFF chunk, which reads from the file -/
def onData {α : Type} (m : M (Chunk × Chunk × U) α) : M (Rd × U) α := fun s =>
  let x := m (s.1.data, s.1.riff, s.2)
  (x.1, { s.1 with data := x.2.1, riff := x.2.2.1 }, x.2.2.2)
/-- `readframes(nframes)`, :368-383; `big` is `sys.byteorder == 'big'`. `_convert` is None. -/
def readframes (big : Bool) (F : In U) (nframes : Int) : M (Rd × U) B := do
  let r ← self_
  if r.seekNeeded = true then
    onData (chunkSeek (Chunk.asIn F) 0 0)
    let pos := r.soundpos * r.framesize
    if pos ≠ 0 then onData (chunkSeek (Chunk.asIn F) pos 0); fin r else fin r
  else body r
where
  fin (r : Rd) : M (Rd × U) B := do
    set_ fun r => { r with seekNeeded := false }
    body r
  body (r : Rd) : M (Rd × U) B := do
    if nframes = 0 then return [] else
    let data ← onData (chunkRead (Chunk.asIn F) (nframes * r.framesize))
    let data ← if r.fmt.width ≠ 1 ∧ big = true then lift (byteswap data r.fmt.width) else pure data
    if r.framesize = 0 then raise (.zeroDivisionError "division by zero") else
    set_ fun x => { x with soundpos := x.soundpos + (data.length : Int).fdiv r.framesize }
    return data

/-! ### What they do -/

/-- At least 14 bytes: format, channels, frame rate, and two numbers that nobody looks at; Error if the format is none of the three. Then two bytes more, the bits of a sample. For the extensible format,
8 bytes and then 16, which must be the id of PCM; Error with the id as a UUID if they are not. Fewer bytes than that are EOFError. A sample has as many bytes as its bits need, and Error if this or the
number of channels is 0. -/
def FmtSteps (F : In U) (_ : Unit) (u : U) (R : Res U Fmt) : Prop :=
  NeedThen F 14 (F.read 14) u R fun d u => ∀ f0 f1 c0 c1 r0 r1 r2 r3 z, d = f0 :: f1 :: c0 :: c1 :: r0 :: r1 :: r2 :: r3 :: z →
    let format := f0 + 256 * f1
    let last (w0 w1 : Nat) (u : U) : Prop :=
      if w0 + 256 * w1 = 0 then Err R (werr "bad sample width") u else if c0 + 256 * c1 = 0 then Err R (werr "bad # of channels") u else
        Ret R { format := format, nch := c0 + 256 * c1, rate := r0 + 2 ^ 8 * r1 + 2 ^ 16 * r2 + 2 ^ 24 * r3, width := (w0 + 256 * w1 + 7) / 8 } u
    if format ∉ [1, 3, 65534] then Err R (werr ("unknown format: " ++ toString format)) u else
      NeedThen F 2 (F.read 2) u R fun w u => ∀ w0 w1 z, w = w0 :: w1 :: z → if format = 65534 then
          NeedThen F 8 (F.read 8) u R fun _ u => NeedThen F 16 (F.read 16) u R fun id u =>
            (id = pcmId → last w0 w1 u) ∧ (id ≠ pcmId → id.length = 16 → Err R (werr ("unknown extended format: " ++ uuidText id)) u) ∧ (16 < id.length → Err R (werr "unknown extended format") u)
        else last w0 w1 u
theorem need_congr {β : Type} {F : In U} {n : Nat} {m : M U B} {u : U} {R : Res U β} {k k' : B → U → Prop} (h : ∀ d u, n ≤ d.length → (k d u ↔ k' d u)) : NeedThen F n m u R k ↔ NeedThen F n m u R k' := by
  unfold NeedThen; refine tries_congr (fun d u => ?_) fun _ _ => Iff.rfl
  split
  · next hl => exact h d u hl
  · exact Iff.rfl
theorem cons_all2 {w0 w1 : Nat} {z : B} {P : Nat → Nat → Prop} : (∀ a b z', w0 :: w1 :: z = a :: b :: z' → P a b) ↔ P w0 w1 := ⟨fun h => h _ _ _ rfl, by rintro h _ _ _ ⟨⟩; exact h⟩
theorem cons_all9 {f0 f1 c0 c1 r0 r1 r2 r3 : Nat} {z : B} {P : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Prop} :
    (∀ a b c d e f g h z', f0 :: f1 :: c0 :: c1 :: r0 :: r1 :: r2 :: r3 :: z = a :: b :: c :: d :: e :: f :: g :: h :: z' → P a b c d e f g h) ↔ P f0 f1 c0 c1 r0 r1 r2 r3 :=
  ⟨fun h => h _ _ _ _ _ _ _ _ _ rfl, by rintro h _ _ _ _ _ _ _ _ _ ⟨⟩; exact h⟩
theorem readFmt_only (F : In U) : Only (FmtSteps F) fun _ => readFmt F := by
  intro a u R; rw [then_run]; unfold FmtSteps readFmt; dsimp only
  rw [then_bind, ← need_iff]
  refine need_congr fun d u hd => ?_
  match d, hd with
  | f0 :: f1 :: c0 :: c1 :: r0 :: r1 :: r2 :: r3 :: z, _ =>
    have e1 : num (f0 :: f1 :: c0 :: c1 :: r0 :: r1 :: r2 :: r3 :: z) 0 2 = f0 + 256 * f1 := by simp [num, unle]
    have e2 : num (f0 :: f1 :: c0 :: c1 :: r0 :: r1 :: r2 :: r3 :: z) 2 2 = c0 + 256 * c1 := by simp [num, unle]
    have e3 : num (f0 :: f1 :: c0 :: c1 :: r0 :: r1 :: r2 :: r3 :: z) 4 4 = r0 + 2 ^ 8 * r1 + 2 ^ 16 * r2 + 2 ^ 24 * r3 := by simp [num, unle]; omega
    have last : ∀ w0 w1 z' u, Then (readFmt.rest (U := U) (f0 :: f1 :: c0 :: c1 :: r0 :: r1 :: r2 :: r3 :: z) (w0 :: w1 :: z') u) R (fun a s => R = (.ok a, s)) ↔
        if w0 + 256 * w1 = 0 then Err R (werr "bad sample width") u else if c0 + 256 * c1 = 0 then Err R (werr "bad # of channels") u else
          Ret R { format := f0 + 256 * f1, nch := c0 + 256 * c1, rate := r0 + 2 ^ 8 * r1 + 2 ^ 16 * r2 + 2 ^ 24 * r3, width := (w0 + 256 * w1 + 7) / 8 } u := by
      intro w0 w1 z' u
      unfold readFmt.rest
      have e4 : num (w0 :: w1 :: z') 0 2 = w0 + 256 * w1 := by simp [num, unle]
      simp only [e1, e2, e3, e4, then_ite, then_raise, then_pure]
      refine ite_congr_iff (by omega) Iff.rfl (ite_iff Iff.rfl Iff.rfl)
    rw [cons_all9 (P := fun f0 f1 c0 c1 r0 r1 r2 r3 => _)]
    simp only [e1]
    rw [then_ite]
    refine ite_congr_iff (by simp) (by rw [then_raise]; exact Iff.rfl) ?_
    rw [then_bind, ← need_iff]
    refine need_congr fun w u hw => ?_
    match w, hw with
    | w0 :: w1 :: z', _ =>
      rw [cons_all2 (P := fun w0 w1 => _), then_ite]
      refine ite_iff ?_ (last w0 w1 z' u).symm
      rw [then_bind, ← need_iff]; refine need_congr fun _ u _ => ?_
      rw [then_bind, ← need_iff]; refine need_congr fun id u hid => ?_
      rw [then_ite, last, then_raise]
      by_cases h : id = pcmId
      · have : id.length = 16 := by rw [h]; rfl
        simp [h, show pcmId.length = 16 from rfl]
      · simp only [h, ne_eq, not_false_eq_true, true_implies, false_implies, true_and, if_true]
        by_cases h16 : id.length = 16
        · simp [h16, Err]
        · simp [h16, show 16 < id.length by omega, Err]
/-- A pass inside of the RIFF chunk, for the format `fmt` so far. A chunk `fmt ` is read, what is left of it is skipped, and its format is the new one; the first chunk `data` ends the loop, with Error
if there is no format yet; every other chunk is skipped. If a header does not fit in (EOFError), the loop ends without data. -/
def PassThen {β : Type} (n : Nat) (F : In U) (fmt : Option Fmt) (u : U) (R : Res U β) (k : Option Fmt ⊕ (Option Fmt × Option Chunk) → U → Prop) : Prop :=
  Tries (chunkInit F true false false u) (fun c u =>
      let skip (c : Chunk) (u : U) (f : Option Fmt) : Prop := Within (chunkSkip F n) c u R fun _ _ u => k (.inl f) u
      (c.name = cs "fmt " → Within (readFmt (Chunk.asIn F)) c u R fun f c u => skip c u (some f)) ∧
      (c.name = cs "data" → if fmt = none then Err R (werr "data chunk before fmt chunk") u else k (.inr (fmt, some c)) u) ∧
      (c.name ≠ cs "fmt " → c.name ≠ cs "data" → skip c u fmt))
    fun e u => if F.isEOF e = true then k (.inr (fmt, none)) u else Err R e u
theorem pass_iff {β : Type} (n : Nat) (F : In U) (fmt : Option Fmt) (u : U) (R : Res U β) (k) : PassThen n F fmt u R k ↔ Then (initPass n F fmt u) R k := by
  unfold PassThen initPass
  rw [then_bind, then_try, tries_bind]
  refine tries_congr (fun c u => ?_) fun e u => ?_
  · rw [tries_pure]; dsimp only
    by_cases h1 : c.name = cs "fmt "
    · have h2 : ¬c.name = cs "data" := by rw [h1]; decide
      simp only [h1, h2, true_implies, false_implies, and_true, ne_eq, not_true, if_true]
      ways []
      simp only [if_neg (show ¬(cs "fmt " = cs "data") by decide), show ¬(cs "fmt " = cs "data") by decide, false_implies, true_and, and_true]
    · by_cases h2 : c.name = cs "data"
      · simp only [h2, show ¬(cs "data" = cs "fmt ") by decide, true_implies, false_implies, true_and, and_true, ne_eq, not_true, implies_true, if_true, if_false]
        ways []
      · simp only [h1, h2, true_implies, false_implies, true_and, ne_eq, not_false_eq_true, if_false]
        ways []
  · split <;> simp [then_pure, Err]
/-- Inside of the RIFF chunk: WAVE, and then the passes -/
def InsideSteps (n : Nat) (F : In U) (_ : Unit) (s : Chunk × U) (R : Res (Chunk × U) (Option Fmt × Option Chunk)) : Prop :=
  ReadThen F 4 s R fun w s => if w ≠ cs "WAVE" then Err R (werr "not a WAVE file") s else WhileThen R (fun f s k => PassThen n (Chunk.asIn F) f s R k) (Ret R) n none s
/-- The file starts with a chunk RIFF, whose size has its lowest byte first; Error if not. What is read then is read inside of it; see `InsideSteps`. The number of frames is the size of the data chunk by that
of a frame, rounded down. Error if there is no format or no data. -/
def InitSteps (n : Nat) (F : In U) (_ : Unit) (u : U) (R : Res U Rd) : Prop :=
  Then (chunkInit F true false false u) R fun riff u => if riff.name ≠ cs "RIFF" then Err R (werr "file does not start with RIFF id") u else
    ∀ R1, InsideSteps n F () (riff, u) R1 → match R1 with
      | (.error e, _, u) => Err R e u
      | (.ok (some f, some c), riff, u) => Ret R { gone := false, opened := false, riff := riff, data := c, fmt := f, nframes := c.size.fdiv (f.nch * f.width), soundpos := 0, seekNeeded := false } u
      | (.ok _, _, u) => Err R (werr "fmt chunk and/or data chunk missing") u
def inside (n : Nat) (F : In U) : M (Chunk × U) (Option Fmt × Option Chunk) := do
  let w ← chunkRead F 4
  if w ≠ cs "WAVE" then raise (werr "not a WAVE file") else whileX (initPass n (Chunk.asIn F)) n none
theorem inside_only (n : Nat) (F : In U) : Only (InsideSteps n F) fun _ => inside n F := by
  intro a s R; rw [then_run]; unfold InsideSteps inside
  rw [then_bind, read_iff]; refine then_congr fun w s => ?_
  rw [then_ite, then_raise]; exact ite_iff Iff.rfl (while_iff R (fun f s k => pass_iff n _ f s R k) _ n none s).symm
theorem readInit_only (n : Nat) (F : In U) : Only (InitSteps n F) fun _ => readInit n F := by
  intro a u R; rw [then_run]; unfold InitSteps readInit
  rw [then_bind]; refine then_congr fun riff u => ?_
  rw [then_ite, then_raise]; refine ite_iff Iff.rfl ?_
  rw [then_bind, within_iff]
  have key : ∀ R1, InsideSteps n F () (riff, u) R1 ↔ R1 = inside n F (riff, u) := inside_only n F () (riff, u)
  simp only [key, forall_eq]
  show _ ↔ Within (inside n F) riff u R _
  unfold Within
  rcases inside n F (riff, u) with ⟨e | ⟨f, c⟩, riff, u⟩
  · simp [Err]
  · cases f <;> cases c <;> simp [then_raise, then_pure, Err, Ret]
/-- After an exception, the file is closed if it was opened here, and the exception goes out, but one of `close` replaces it. -/
def OrClose {α β : Type} (F : Fl U) (isPath : Bool) (m : M U α) (u : U) (R : Res U β) (k : α → U → Prop) : Prop :=
  Tries (m u) k fun e u => if isPath = true then Then (F.close u) R fun _ u => Err R e u else Err R e u
theorem orClose_iff {α β : Type} (F : Fl U) (isPath : Bool) (m : M U α) (u : U) (R : Res U β) (k : α → U → Prop) : OrClose F isPath m u R k ↔ Then (orClose F isPath m u) R k := by
  unfold OrClose orClose; rw [then_try]
  refine tries_congr (fun _ _ => Iff.rfl) fun e u => ?_
  dsimp only; split <;> simp only [then_bind, then_raise, Err]
/-- A name is opened for reading bytes, and then belongs to the object; any other object is taken as a file. -/
def NewSteps (n : Nat) (F : Fl U) (isPath : Bool) (u : U) (R : Res U Rd) : Prop :=
  let start (u : U) : Prop := OrClose F isPath (readInit n F.toIn) u R fun r u => Ret R { r with opened := isPath } u
  if isPath = true then Then (F.openF "rb" u) R fun _ u => start u else start u
theorem readNew_only (n : Nat) (F : Fl U) : Only (NewSteps n F) (readNew n F) := by
  intro isPath u R; rw [then_run]; unfold NewSteps readNew; dsimp only
  have start : ∀ u, OrClose F isPath (readInit n F.toIn) u R (fun r u => Ret R { r with opened := isPath } u) ↔
      Then (orClose F isPath (do let r ← readInit n F.toIn; return { r with opened := isPath }) u) R fun a s => R = (.ok a, s) := by
    intro u; rw [← orClose_iff]; unfold OrClose
    rw [tries_bind]; exact tries_congr (fun r u => by rw [tries_pure]; exact Iff.rfl) fun _ _ => Iff.rfl
  simp only [start]
  cases isPath with
  | true => simp only [if_true, then_bind]
  | false => simp only [Bool.false_eq_true, if_false, then_bind, then_pure]
/-- `_file` becomes None. If the object has opened the file, it forgets it and then closes it; the exception of that goes out. -/
def RCloseSteps (F : Fl U) (_ : Unit) (s : Rd × U) (R : Res (Rd × U) Unit) : Prop :=
  if s.1.opened = true then Sub F.close { s.1 with gone := true, opened := false } s.2 R fun _ u => Ret R () ({ s.1 with gone := true, opened := false }, u) else Ret R () ({ s.1 with gone := true }, s.2)
theorem readClose_only (F : Fl U) : Only (RCloseSteps F) fun _ => readClose F := by
  intro a ⟨r, u⟩ R; rw [then_run]; unfold RCloseSteps readClose; ways []
/-- The attribute, or what is made of some, and nothing is changed. -/
def Gives {α : Type} (f : Rd → α) (_ : Unit) (s : Rd × U) (R : Res (Rd × U) α) : Prop := Ret R (f s.1) s
/-- The next `readframes` goes to the start of the audio. -/
def RewindSteps (_ : Unit) (s : Rd × U) (R : Res (Rd × U) Unit) : Prop := Ret R () ({ s.1 with soundpos := 0, seekNeeded := true }, s.2)
theorem rewind_only : Only (RewindSteps (U := U)) fun _ => rewind := by intro a s R; rw [then_run]; unfold RewindSteps rewind; ways []
def SetposSteps (pos : Int) (s : Rd × U) (R : Res (Rd × U) Unit) : Prop :=
  if 0 ≤ pos ∧ pos ≤ s.1.nframes then Ret R () ({ s.1 with soundpos := pos, seekNeeded := true }, s.2) else Err R (werr "position not in range") s
theorem setpos_only : Only (SetposSteps (U := U)) setpos := by
  intro pos ⟨r, u⟩ R; rw [then_run]; unfold SetposSteps setpos; ways []
  by_cases h : 0 ≤ pos ∧ pos ≤ r.nframes
  · rw [if_pos h, if_neg (by omega)]
  · rw [if_neg h, if_pos (by omega)]
/-- After `setpos` or `rewind`, the data chunk goes to its start, and from there to the position, if that is not 0. Then nothing is read for no frames. Else as many bytes are read as the frames have; on a
big-endian machine the bytes of each sample are turned around. The position goes on by the number of whole frames in what came. -/
def FramesSteps (big : Bool) (F : In U) (n : Int) (s : Rd × U) (R : Res (Rd × U) B) : Prop :=
  let r := s.1
  let go (s : Rd × U) : Prop := if n = 0 then Ret R [] s else Then (onData (chunkRead (Chunk.asIn F) (n * r.framesize)) s) R fun d s =>
    let out := if r.fmt.width ≠ 1 ∧ big = true then byteswap d r.fmt.width else .ok d
    (∀ e, out = .error e → Err R e s) ∧ ∀ o, out = .ok o → if r.framesize = 0 then Err R (.zeroDivisionError "division by zero") s else
      Ret R o ({ s.1 with soundpos := s.1.soundpos + (o.length : Int).fdiv r.framesize }, s.2)
  let ready (s : Rd × U) : Prop := go ({ s.1 with seekNeeded := false }, s.2)
  if r.seekNeeded = true then Then (onData (chunkSeek (Chunk.asIn F) 0 0) s) R fun _ s =>
    if r.soundpos * r.framesize = 0 then ready s else Then (onData (chunkSeek (Chunk.asIn F) (r.soundpos * r.framesize) 0) s) R fun _ s => ready s
  else go s
theorem readframes_only (big : Bool) (F : In U) : Only (FramesSteps big F) (readframes big F) := by
  intro n s R; rw [then_run]; unfold FramesSteps readframes; dsimp only
  have body : ∀ s', (if n = 0 then Ret R [] s' else Then (onData (chunkRead (Chunk.asIn F) (n * s.1.framesize)) s') R fun d s'' =>
      (∀ e, (if s.1.fmt.width ≠ 1 ∧ big = true then byteswap d s.1.fmt.width else .ok d) = .error e → Err R e s'') ∧ ∀ o, (if s.1.fmt.width ≠ 1 ∧ big = true then byteswap d s.1.fmt.width else .ok d) = .ok o →
        if s.1.framesize = 0 then Err R (.zeroDivisionError "division by zero") s'' else Ret R o ({ s''.1 with soundpos := s''.1.soundpos + (o.length : Int).fdiv s.1.framesize }, s''.2)) ↔
      Then (readframes.body big F n s.1 s') R fun a s => R = (.ok a, s) := by
    intro s'
    unfold readframes.body
    rw [then_ite, then_pure]; refine ite_iff Iff.rfl ?_
    rw [then_bind]; refine then_congr fun d s'' => ?_
    by_cases h : s.1.fmt.width ≠ 1 ∧ big = true
    · simp only [if_pos h]
      rw [then_bind, lift_iff]
      refine and_congr Iff.rfl (forall_congr' fun o => imp_congr Iff.rfl ?_)
      ways []
    · simp only [if_neg h]
      ways []; simp
  simp only [body]
  ways [readframes.fin]
  cases s.1.seekNeeded with
  | false => simp
  | true =>
    simp only [if_true]
    refine then_congr fun _ s' => ?_
    by_cases h : s.1.soundpos * s.1.framesize = 0
    · simp [h]
    · simp only [h, if_false, ne_eq, not_false_eq_true, if_true]
/-- The methods that give one attribute, or a text -/
def GivesOne : Prop := ∀ U : Type, Only (Gives (U := U) id) (fun _ => readEnter) ∧ Only (Gives (U := U) fun r => if r.gone = true then none else some r.riff) (fun _ => getfp) ∧
  Only (Gives (U := U) Rd.soundpos) (fun _ => readTell) ∧ Only (Gives (U := U) fun r => (r.fmt.nch : Int)) (fun _ => getnchannels) ∧ Only (Gives (U := U) Rd.nframes) (fun _ => getnframes) ∧
  Only (Gives (U := U) fun r => (r.fmt.width : Int)) (fun _ => getsampwidth) ∧ Only (Gives (U := U) fun r => (r.fmt.rate : Int)) (fun _ => getframerate) ∧
  Only (Gives (U := U) fun r => (r.fmt.format : Int)) (fun _ => getformat) ∧ Only (Gives (U := U) fun _ => cs "NONE") (fun _ => getcomptype) ∧
  Only (Gives (U := U) fun _ => cs "not compressed") (fun _ => getcompname) ∧
  Only (Gives (U := U) fun r => (⟨r.fmt.nch, r.fmt.width, r.fmt.rate, r.nframes, cs "NONE", cs "not compressed"⟩ : Params)) (fun _ => getparams)
theorem givesOne : GivesOne := fun U => by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro a s R <;> rfl
end
end PyLean.TextLibs.Wv

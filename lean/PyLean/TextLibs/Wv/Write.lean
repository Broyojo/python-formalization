import PyLean.TextLibs.Wv.Read

/-! `Wave_write` and `open`, Lib/wave.py:426-704: the bodies. -/

namespace PyLean.TextLibs.Wv

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb

/-- The attributes of a `Wave_write`. `comptype` and `compname` are none before `setcomptype`, when the object has no such attributes, and `dataPos` (`_data_length_pos`) is none before it is stored.
`formPos` (`_form_length_pos`) is none for None; it is stored before anything reads it. `gone` says that `_file` is None. -/
structure Wr where
  gone : Bool := false
  opened : Bool := false
  nch : Int := 0
  format : Int := 1
  width : Int := 0
  rate : Int := 0
  nframes : Int := 0
  written : Int := 0
  dataW : Int := 0
  dataL : Int := 0
  factPos : Option Int := none
  header : Bool := false
  comptype : Option T := none
  compname : Option T := none
  formPos : Option Int := none
  dataPos : Option Int := none
  deriving DecidableEq, Repr
def started : PyExc := werr "cannot change parameters after starting to write"
def noAttr (a : String) : PyExc := .named "AttributeError" s!"'Wave_write' object has no attribute '{a}'"
def zeroDiv : PyExc := .zeroDivisionError "division by zero"

/-! ### `struct.pack('<...', ...)` -/

inductive Fld
  | L (n : Int)
  | H (n : Int)
  | S (b : B)
def Fld.pack : Fld → Py B
  | .L n => if 0 ≤ n ∧ n < 2 ^ 32 then .ok (le 4 n.toNat) else .error (.named "error" "'L' format requires 0 <= number <= 4294967295")
  | .H n => if 0 ≤ n ∧ n < 2 ^ 16 then .ok (le 2 n.toNat) else .error (.named "error" "'H' format requires 0 <= number <= 65535")
  | .S b => .ok b
def pack : List Fld → Py B
  | [] => .ok []
  | f :: r => do let b ← f.pack; return b ++ (← pack r)

section
variable {U : Type}

/-- `initfp(file)`, :468-480 -/
def writeInit : M (Wr × U) Unit := set_ fun w =>
  { w with gone := false, nch := 0, format := 1, width := 0, rate := 0, nframes := 0, written := 0, dataW := 0, dataL := 0, factPos := none, header := false }
/-- `Wave_write.__init__(f)`, :454-466 -/
def writeNew (F : Fl U) (isPath : Bool) : M U Wr := do
  if isPath = true then F.openF "wb"
  orClose F isPath (do let (_, w) ← within { opened := isPath } writeInit; return w)
/-- `if self._datawritten: raise Error(...)` before `m` -/
def unlessStarted (m : Wr → M (Wr × U) Unit) : M (Wr × U) Unit := do
  let w ← self_
  if w.dataW ≠ 0 then raise started else m w
/-- :494-499 -/
def setnchannels (n : Int) : M (Wr × U) Unit := unlessStarted fun _ =>
  if n < 1 then raise (werr "bad # of channels") else set_ fun w => { w with nch := n }
/-- `if not self.a: raise Error(m); return self.a` -/
def getSet (f : Wr → Int) (m : String) : M (Wr × U) Int := do let w ← self_; if f w = 0 then raise (werr m) else return f w
/-- :506-514 -/
def setsampwidth (n : Int) : M (Wr × U) Unit := unlessStarted fun w =>
  let store : M (Wr × U) Unit := set_ fun w => { w with width := n }
  if w.format = 3 then if ¬(n = 4 ∨ n = 8) then raise (werr "unsupported sample width for IEEE float format") else store
  else if n < 1 ∨ n > 4 then raise (werr "bad sample width") else store
/-- :521-527; `rate` is `int(round(framerate))`, or what this raises -/
def setframerate (rate : Py Int) : M (Wr × U) Unit := unlessStarted fun _ => do
  let n ← lift rate
  if n ≤ 0 then raise (werr "bad frame rate") else set_ fun w => { w with rate := n }
/-- :534-537 -/
def setnframes (n : Int) : M (Wr × U) Unit := unlessStarted fun _ => set_ fun w => { w with nframes := n }
/-- :542-548 -/
def setcomptype (t name : T) : M (Wr × U) Unit := unlessStarted fun _ =>
  if t ≠ cs "NONE" then raise (werr "unsupported compression type") else do
  set_ fun w => { w with comptype := some t }
  set_ fun w => { w with compname := some name }
/-- :550-557 -/
def setformat (f : Int) : M (Wr × U) Unit := unlessStarted fun w =>
  if ¬(f = 3 ∨ f = 1) then raise (werr "unsupported wave format") else
  if f = 3 ∧ w.width ≠ 0 ∧ ¬(w.width = 4 ∨ w.width = 8) then raise (werr "unsupported sample width for IEEE float format") else
  set_ fun w => { w with format := f }
/-- What `setparams` gets: six items, seven, or another number of them. -/
inductive PArg
  | six (p : Params)
  | seven (p : Params) (format : Int)
  | other (n : Nat)
/-- :568-581. `rate` is an int here, for which `int(round(rate))` is itself. -/
def setparams (a : PArg) : M (Wr × U) Unit := unlessStarted fun _ => do
  let (p, f) ← lift (match a with
    | .six p => .ok (p, 1)
    | .seven p f => .ok (p, f)
    | .other n => .error (.valueError (if n < 7 then s!"not enough values to unpack (expected 7, got {n})" else s!"too many values to unpack (expected 7, got {n})")))
  setnchannels p.nch
  setformat f
  setsampwidth p.width
  setframerate (.ok p.rate)
  setnframes p.nframes
  setcomptype p.comptype p.compname
def attrOr (a : String) : Option T → M (Wr × U) T
  | some t => pure t
  | none => raise (noAttr a)
/-- :562-566 -/
def wGetcomptype : M (Wr × U) T := do attrOr "_comptype" (← self_).comptype
def wGetcompname : M (Wr × U) T := do attrOr "_compname" (← self_).compname
/-- :583-587 -/
def wGetparams : M (Wr × U) Params := do
  let w ← self_
  if w.nch = 0 ∨ w.width = 0 ∨ w.rate = 0 then raise (werr "not all parameters set") else
  let t ← attrOr "_comptype" w.comptype
  let n ← attrOr "_compname" w.compname
  return { nch := w.nch, width := w.width, rate := w.rate, nframes := w.nframes, comptype := t, compname := n }
/-- `_needs_fact_chunk`, :640-641 -/
def needsFact : M (Wr × U) Bool := do return decide ((← self_).format = 3)
/-- The first use of `self._file` in a method: it is None after `close`. Only `close` and `initfp` change it, so that later uses in the method need no check. -/
def alive (a : String) : M (Wr × U) Unit := do
  let w ← self_
  if w.gone = true then raise (.named "AttributeError" s!"'NoneType' object has no attribute '{a}'") else return ()
/-- `self._file.write(b)`: how much is written is not looked at. -/
def put (F : Fl U) (b : B) : M (Wr × U) Unit := do let _ ← low (F.write b)
/-- `self._file.write(struct.pack('<...', ...))` -/
def putF (F : Fl U) (l : List Fld) : M (Wr × U) Unit := do let b ← lift (pack l); put F b
/-- `self._file.tell()`, and None after AttributeError or OSError -/
def tellOr (F : Fl U) : M (Wr × U) (Option Int) :=
  low (tryX (do return some (← F.tell)) fun e => if F.isAttr e = true ∨ F.isOS e = true then some (pure none) else none)
/-- `a // b` -/
def quot (a b : Int) : M (Wr × U) Int := if b = 0 then raise zeroDiv else pure (a.fdiv b)
/-- `_write_header(initlength)`, :643-673 -/
def writeHeader (F : Fl U) (init : Int) : M (Wr × U) Unit := do
  let w ← self_
  if w.header = true then raise (.assertionError "") else
  alive "write"
  put F (cs "RIFF")
  if w.nframes = 0 then
    let q ← quot init (w.nch * w.width)
    set_ fun w => { w with nframes := q }
  set_ fun w => { w with dataL := w.nframes * w.nch * w.width }
  let p ← tellOr F
  set_ fun w => { w with formPos := p }
  let fact ← needsFact
  let over : Int := 36 + if fact = true then 12 else 0
  let w ← self_
  putF F [.L (over + w.dataL + w.dataL % 2), .S (cs "WAVE"), .S (cs "fmt "), .L 16, .H w.format, .H w.nch, .L w.rate, .L (w.nch * w.rate * w.width), .H (w.nch * w.width), .H (w.width * 8)]
  if fact = true then
    put F (cs "fact")
    putF F [.L 4]
    let p ← tellOr F
    set_ fun w => { w with factPos := p }
    putF F [.L (← self_).nframes]
  put F (cs "data")
  if (← self_).formPos.isSome = true then
    let p ← low F.tell
    set_ fun w => { w with dataPos := some p }
  putF F [.L (← self_).dataL]
  set_ fun w => { w with header := true }
/-- `_ensure_header_written(datasize)`, :630-638 -/
def ensureHeader (F : Fl U) (n : Int) : M (Wr × U) Unit := do
  let w ← self_
  if w.header = false then
    if w.nch = 0 then raise (werr "# channels not specified") else
    if w.width = 0 then raise (werr "sample width not specified") else
    if w.rate = 0 then raise (werr "sampling rate not specified") else
    writeHeader F n
  else return ()
/-- `_patchheader()`, :675-690 -/
def patchHeader (F : Fl U) : M (Wr × U) Unit := do
  let w ← self_
  if w.header = false then raise (.assertionError "") else
  if w.dataW = w.dataL then return () else
  alive "tell"
  let cur ← low F.tell
  let over : Int := 36 + if (← needsFact) = true then 12 else 0
  low (F.seek w.formPos 0)
  putF F [.L (over + w.dataW + w.dataW % 2)]
  match w.factPos with
  | some p => do
    low (F.seek (some p) 0)
    let q ← quot w.dataW (w.nch * w.width)
    putF F [.L q]
    end_ w cur
  | none => end_ w cur
where
  end_ (w : Wr) (cur : Int) : M (Wr × U) Unit := match w.dataPos with
    | none => raise (noAttr "_data_length_pos")
    | some p => do
      low (F.seek (some p) 0)
      putF F [.L w.dataW]
      low (F.seek (some cur) 0)
      set_ fun w => { w with dataL := w.dataW }
/-- The argument of `writeframes`: bytes or a bytearray, or another object, for which `memoryview(data).cast('B')` gives the bytes or raises -/
inductive Data (U : Type)
  | bytes (b : B)
  | other (m : M U B)
def Data.get : Data U → M U B
  | .bytes b => pure b
  | .other m => m
/-- `writeframesraw(data)`, :592-603 -/
def writeRaw (big : Bool) (F : Fl U) (data : Data U) : M (Wr × U) Unit := do
  let d ← low data.get
  ensureHeader F d.length
  let w ← self_
  let q ← quot d.length (w.width * w.nch)
  let d ← lift (if w.width ≠ 1 ∧ big = true then byteswap d w.width.toNat else .ok d)
  alive "write"
  put F d
  set_ fun w => { w with dataW := w.dataW + d.length }
  set_ fun w => { w with written := w.written + q }
/-- `writeframes(data)`, :605-608 -/
def writeframes (big : Bool) (F : Fl U) (data : Data U) : M (Wr × U) Unit := do
  writeRaw big F data
  let w ← self_
  if w.dataL ≠ w.dataW then patchHeader F else return ()
/-- `close()`, :610-624 -/
def writeClose (F : Fl U) : M (Wr × U) Unit := do
  finallyX (do
    let w ← self_
    if w.gone = false then
      let t ← low F.truth
      if t = true then
        ensureHeader F 0
        if (← self_).dataW % 2 = 1 then put F [0]
        let w ← self_
        if w.dataL ≠ w.dataW then patchHeader F
        low F.flush
      else return ()
    else return ()) (do
    set_ fun w => { w with gone := true }
    let w ← self_
    if w.opened = true then
      set_ fun w => { w with opened := false }
      low F.close
    else return ())
/-- `__del__`, :482-483, and `__exit__(*args)`, :488-489 -/
def writeDel (F : Fl U) : M (Wr × U) Unit := writeClose F
def writeExit (F : Fl U) : M (Wr × U) Unit := writeClose F
/-- `__enter__`, :485-486, and the methods that give one attribute, :539-540, 559-560, 589-590 -/
def writeEnter : M (Wr × U) Wr := self_
def wGetnframes : M (Wr × U) Int := do return (← self_).written
def wGetformat : M (Wr × U) Int := do return (← self_).format
def writeTell : M (Wr × U) Int := do return (← self_).written
/-- :501-504, 516-519, 529-532 -/
def wGetnchannels : M (Wr × U) Int := getSet Wr.nch "number of channels not set"
def wGetsampwidth : M (Wr × U) Int := getSet Wr.width "sample width not set"
def wGetframerate : M (Wr × U) Int := getSet Wr.rate "frame rate not set"
/-- `open(f, mode=None)`, :693-704. A mode is a str or another object, which is no name of a mode. -/
def waveOpen (n : Nat) (F : Fl U) (isPath : Bool) (mode : Option (Option T)) : M U (Rd ⊕ Wr) := do
  let mode ← match mode with
    | some m => pure m
    | none => do
      let h ← F.hasMode
      if h = true then F.mode else pure (some (cs "rb"))
  if mode = some (cs "r") ∨ mode = some (cs "rb") then return .inl (← readNew n F isPath) else
  if mode = some (cs "w") ∨ mode = some (cs "wb") then return .inr (← writeNew F isPath) else
  raise (werr "mode must be 'r', 'rb', 'w', or 'wb'")
end
end PyLean.TextLibs.Wv

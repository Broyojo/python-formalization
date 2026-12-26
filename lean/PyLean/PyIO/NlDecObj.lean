import PyLean.PyIO.IOProto
import PyLean.PyIO.NlLineProps

/-!
`_PyIncrementalNewlineDecoder_decode`, `Modules/_io/textio.c:328-519` (3.15.2), with any wrapped decoder.

* An object is an identity. `NW.text` says which objects are strings, and their characters, which never change.
* The wrapped decoder's `decode` is any function of the whole state, so it can raise, and it can use the
  `IncrementalNewlineDecoder` itself: `reset`, `setstate`, `__init__` or `decode` again.
* Each of the four allocations of the body can fail.
* The loops read characters by index with `rd` of `NlLine.lean`; `none` as the result is a read or a write out of
  bounds, or a loop that does not end, which the theorems exclude. `memchr` looks at the bytes of the characters.

A string has the kind that its largest character needs (`_PyUnicode_CheckConsistency`).
-/

namespace PyLean.PyIO.NlC

open PyLean

abbrev Ref := Nat

/-- `nldecoder_object`, and the rest of the interpreter. -/
structure NSt (σ : Type) where
  /-- `errors != NULL`: `__init__` has run. -/
  inited : Bool
  /-- `none` is `None`. -/
  decoder : Option Ref
  translate : Bool
  pendingcr : Bool
  seennl : NlKinds
  rest : σ
  deriving DecidableEq

/-- The four allocations: the string with the `\r` in front, the one without the last `\r`, the buffer of the translation, and
the string made from it. -/
inductive Site where
  | prefixed | held | buffer | translated
  deriving DecidableEq

structure NW (σ : Type) where
  text : Ref → Option (List Nat)
  typeName : Ref → String
  /-- `decoder.decode(input, final)` -/
  decode : Ref → Ref → Bool → NSt σ → Py Ref × NSt σ
  /-- whether an allocation succeeds -/
  alloc : Site → NSt σ → Bool

/-- The result: the object that the wrapped decoder gave (or the input), or a string that this function made. -/
inductive Out where
  | same (o : Ref)
  | made (text : List Nat)
  deriving DecidableEq, Repr

/-- The characters of a result. -/
def Out.text {σ : Type} (W : NW σ) : Out → List Nat
  | .same o => (W.text o).getD []
  | .made t => t

def uninitErr : PyExc := .valueError "IncrementalNewlineDecoder.__init__() not called"
def notStrErr (tp : String) : PyExc :=
  .typeError s!"decoder should return a string result, not '{IOProto.cut200 tp}'"

/-- `PyUnicode_KIND`. -/
def kindOf (s : List Nat) : Nat :=
  if s.all (· < 256) then 1 else if s.all (· < 65536) then 2 else 4

/-- The bytes of a character; their order does not matter here. -/
def bytesOf (kind c : Nat) : List Nat :=
  if kind = 1 then [c % 256] else if kind = 2 then [c % 256, c / 256 % 256]
  else [c % 256, c / 256 % 256, c / 65536 % 256, c / 16777216 % 256]

/-- `memchr(in_str, b, kind * len) != NULL`. -/
def memHas (s : List Nat) (b : Nat) : Bool := (s.flatMap (bytesOf (kindOf s))).contains b

def sawLf : NlKinds := ⟨false, true, false⟩
def sawCr : NlKinds := ⟨true, false, false⟩
def sawCrlf : NlKinds := ⟨false, false, true⟩
def sawAll : NlKinds := ⟨true, true, true⟩
def sawNone : NlKinds := ⟨false, false, false⟩

/-- The scan for `\n`, textio.c:416-429. -/
def lfLoop (s : List Nat) (seen : NlKinds) : Nat → Nat → Option NlKinds
  | 0, _ => none
  | n + 1, i =>
    match skipGt s 10 (s.length + 1) i with
    | none => none
    | some i =>
      match rd s i with
      | none => none
      | some c =>
        let i := i + 1
        if c = 10 then some (seen.union sawLf)
        else if i ≥ s.length then some seen
        else lfLoop s seen n i

/-- The scan without translation, textio.c:440-460. -/
def scanLoop (s : List Nat) : Nat → Nat → NlKinds → Option NlKinds
  | 0, _, _ => none
  | n + 1, i, seen =>
    match skipGt s 13 (s.length + 1) i with
    | none => none
    | some i =>
      match rd s i with
      | none => none
      | some c =>
        let i := i + 1
        match (if c = 10 then some (i, seen.union sawLf)
          else if c = 13 then
            match rd s i with
            | none => none
            | some x => if x = 10 then some (i + 1, seen.union sawCrlf) else some (i, seen.union sawCr)
          else some (i, seen)) with
        | none => none
        | some (i, seen) =>
          if i ≥ s.length then some seen
          else if seen = sawAll then some seen
          else scanLoop s n i seen

/-- `PyUnicode_WRITE(kind, translated, out++, c)` in a buffer of `cap` characters. -/
def push (cap : Nat) (out : List Nat) (c : Nat) : Option (List Nat) :=
  if out.length < cap then some (out ++ [c]) else none

/-- The translation, textio.c:480-504. The inner `while` writes a character above `\r` and reads the next one, which is what
another round does. -/
def transLoop (s : List Nat) : Nat → Nat → List Nat → NlKinds → Option (List Nat × NlKinds)
  | 0, _, _, _ => none
  | n + 1, i, out, seen =>
    match rd s i with
    | none => none
    | some c =>
      let i := i + 1
      if c > 13 then
        match push s.length out c with
        | none => none
        | some out => transLoop s n i out seen
      else if c = 10 then
        match push s.length out c with
        | none => none
        | some out => transLoop s n i out (seen.union sawLf)
      else if c = 13 then
        match rd s i with
        | none => none
        | some x =>
          match push s.length out 10 with
          | none => none
          | some out =>
            if x = 10 then transLoop s n (i + 1) out (seen.union sawCrlf) else transLoop s n i out (seen.union sawCr)
      else if i > s.length then some (out, seen)
      else
        match push s.length out c with
        | none => none
        | some out => transLoop s n i out seen

section
variable {σ : Type}

abbrev Res (σ : Type) := Option (Py Out × NSt σ)

/-- The block that records and translates, textio.c:384-514, with the text `v` in the object `o`. -/
def recordBlock (W : NW σ) (o : Out) (v : List Nat) (s : NSt σ) : Res σ :=
  let seennl := s.seennl
  let done (o : Out) (seennl : NlKinds) : Res σ := some (.ok o, { s with seennl := s.seennl.union seennl })
  if v.length = 0 then some (.ok o, s)
  else
    let onlyLf := if seennl = sawLf ∨ seennl = sawNone then !memHas v 13 else false
    if onlyLf then
      if seennl = sawNone ∧ memHas v 10 then
        if kindOf v = 1 then done o (seennl.union sawLf)
        else
          match lfLoop v seennl (v.length + 1) 0 with
          | none => none
          | some seennl => done o seennl
      else done o seennl
    else if !s.translate then
      if seennl = sawAll then done o seennl
      else
        match scanLoop v (v.length + 1) 0 seennl with
        | none => none
        | some seennl => done o seennl
    else if !W.alloc .buffer s then some (.error memoryError, s)
    else
      match transLoop v (v.length + 2) 0 [] seennl with
      | none => none
      | some (t, seennl) => if !W.alloc .translated s then some (.error memoryError, s) else done (.made t) seennl

/-- The `\r` held back, textio.c:369-382. -/
def holdBlock (W : NW σ) (final : Int) (o : Out) (u : List Nat) (s : NSt σ) : Res σ :=
  if final = 0 then
    if u.length > 0 ∧ rd u (u.length - 1) = some 13 then
      if !W.alloc .held s then some (.error memoryError, s)
      else
        let v := u.take (u.length - 1)
        recordBlock W (.made v) v { s with pendingcr := true }
    else recordBlock W o u s
  else recordBlock W o u s

/-- The body after the call of the wrapped decoder, textio.c:346-519. -/
def afterCall (W : NW σ) (final : Int) (o : Ref) (s : NSt σ) : Res σ :=
  match W.text o with
  | none => some (.error (notStrErr (W.typeName o)), s)
  | some t =>
    if s.pendingcr = true ∧ (final ≠ 0 ∨ t.length > 0) then
      if !W.alloc .prefixed s then some (.error memoryError, s)
      else holdBlock W final (.made (13 :: t)) (13 :: t) { s with pendingcr := false }
    else holdBlock W final (.same o) t s

/-- `_PyIncrementalNewlineDecoder_decode(self, input, final)`. -/
def nlDecode (W : NW σ) (input : Ref) (final : Int) (s : NSt σ) : Res σ :=
  if !s.inited then some (.error uninitErr, s)
  else
    match s.decoder with
    | none => afterCall W final input s
    | some d =>
      match W.decode d input (final != 0) s with
      | (.error e, s) => some (.error e, s)
      | (.ok o, s) => afterCall W final o s

end

end PyLean.PyIO.NlC

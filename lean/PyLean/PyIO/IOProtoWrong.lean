import PyLean.PyIO.IOProtoProps

/-!
Wrong functions that the specifications of `PyIO/IOProtoProps.lean` reject, at least three for
each function of `Modules/_io/iobase.c` they cover and for the `_pyio` twins `__enter__` and
`__iter__`. Each is refuted on a concrete object.
-/

namespace PyLean.PyIO.IOProto.Wrong

open PyLean PyLean.PyIO.IOProto

/-- An open stream; every lookup or call adds 1 to the state. -/
def w0 : World Nat Nat where
  closed s := (s + 1, .ok (.bool false))
  flag s := (s + 1, .error noFlag)
  truth s _ := (s + 1, .ok true)
  iterSlot s := (s + 1, .ok .self)
  isIter _ := true
  typeT _ := "S"
  lenHint s := (s + 1, .ok 8)
  next s _ := if s < 4 then (s + 1, .ok (.obj s)) else (s + 1, .error { e := .stopIteration, stop := true })
  size s _ := (s, .ok 2)

theorem w0_sizeOk : w0.SizeOk := by
  intro s v s' n h
  simp only [w0, Prod.mk.injEq, Except.ok.injEq] at h
  rw [← h.2]; decide

def vErr : Exn := { e := .valueError "boom" }
def aErr : Exn := { e := .named "AttributeError" "nope", attrErr := true }
/-- `dataclasses.FrozenInstanceError`, a subclass of `AttributeError`. -/
def frozen : Exn := { e := .named "FrozenInstanceError" "nope", attrErr := true }

/-! ## `iobase_is_closed`, `iobase_closed_get` -/

section flag
variable {σ α : Type}

/-- The truth of the value instead of its presence. -/
def isClosedTruth (w : World σ α) (s : σ) : σ × Except Exn Bool :=
  match w.flag s with
  | (s, .ok (.bool b)) => (s, .ok b)
  | (s, .ok _) => (s, .ok true)
  | (s, .error x) => if x.attrErr then (s, .ok false) else (s, .error x)

/-- Every exception means "not closed" (`PyObject_HasAttr`). -/
def isClosedSwallow (w : World σ α) (s : σ) : σ × Except Exn Bool :=
  match w.flag s with
  | (s, .ok _) => (s, .ok true)
  | (s, .error _) => (s, .ok false)

/-- Every exception propagates (`PyObject_GetAttr`). -/
def isClosedPropagate (w : World σ α) (s : σ) : σ × Except Exn Bool :=
  match w.flag s with
  | (s, .ok _) => (s, .ok true)
  | (s, .error x) => (s, .error x)

/-- The `closed` attribute instead of the private flag. -/
def isClosedAttr (w : World σ α) (s : σ) : σ × Except Exn Bool := C.hasAttr w.closed s

def getOf (isC : World σ α → σ → σ × Except Exn Bool) (w : World σ α) (s : σ) : σ × Except Exn (PV α) :=
  match isC w s with
  | (s, .error x) => (s, .error x)
  | (s, .ok b) => (s, .ok (.bool b))

/-- `closed < 0` not handled: `PyBool_FromLong(-1)` is `True`. -/
def getNoErr (w : World σ α) (s : σ) : σ × Except Exn (PV α) :=
  match C.isClosed w s with
  | (s, .error _) => (s, .ok (.bool true))
  | (s, .ok b) => (s, .ok (.bool b))

/-- The value itself, as `_pyio`'s property. -/
def getValue (w : World σ α) (s : σ) : σ × Except Exn (PV α) :=
  match w.flag s with
  | (s, .ok v) => (s, .ok v)
  | (s, .error x) => if x.attrErr then (s, .ok (.bool false)) else (s, .error x)

end flag

def wFalse : World Nat Nat := { w0 with flag := fun s => (s + 1, .ok (.bool false)) }
def wRaise : World Nat Nat := { w0 with flag := fun s => (s + 1, .error vErr) }

theorem not_isClosedTruth : ¬ IsClosedSpec isClosedTruth C.closedGet := fun h => by
  have := (isClosedSpec_unique h wFalse 0).1; revert this; decide
theorem not_isClosedSwallow : ¬ IsClosedSpec isClosedSwallow C.closedGet := fun h => by
  have := (isClosedSpec_unique h wRaise 0).1; revert this; decide
theorem not_isClosedPropagate : ¬ IsClosedSpec isClosedPropagate C.closedGet := fun h => by
  have := (isClosedSpec_unique h w0 0).1; revert this; decide
theorem not_isClosedAttr : ¬ IsClosedSpec isClosedAttr C.closedGet := fun h => by
  have := (isClosedSpec_unique h w0 0).1; revert this; decide
theorem not_getTruth : ¬ IsClosedSpec C.isClosed (getOf isClosedTruth) := fun h => by
  have := (isClosedSpec_unique h wFalse 0).2; revert this; decide
theorem not_getSwallow : ¬ IsClosedSpec C.isClosed (getOf isClosedSwallow) := fun h => by
  have := (isClosedSpec_unique h wRaise 0).2; revert this; decide
theorem not_getNoErr : ¬ IsClosedSpec C.isClosed getNoErr := fun h => by
  have := (isClosedSpec_unique h wRaise 0).2; revert this; decide
theorem not_getValue : ¬ IsClosedSpec C.isClosed getValue := fun h => by
  have := (isClosedSpec_unique h wFalse 0).2; revert this; decide

/-! ## `iobase_check_closed` -/

section check
variable {σ α : Type}

/-- A truth test that raises counts as open (its `-1` compared with `> 0` only). -/
def chkSwallowTruth (w : World σ α) (s : σ) : σ × Except Exn Unit :=
  match w.closed s with
  | (s, .error x) => if x.attrErr then (s, .ok ()) else (s, .error x)
  | (s, .ok v) =>
    match isTrue w s v with
    | (s, .ok true) => (s, .error closedErr)
    | (s, _) => (s, .ok ())

/-- `AttributeError` recognised by its class name only. -/
def chkExact (w : World σ α) (s : σ) : σ × Except Exn Unit :=
  match w.closed s with
  | (s, .error x) => if x.e.className = "AttributeError" then (s, .ok ()) else (s, .error x)
  | (s, .ok v) =>
    match isTrue w s v with
    | (s, .error x) => (s, .error x)
    | (s, .ok b) => (s, if b then .error closedErr else .ok ())

/-- An `AttributeError` propagates, as in `_pyio`. -/
def chkPy (w : World σ α) (s : σ) : σ × Except Exn Unit := P.checkClosed w s none

/-- `closed` read twice: once to test, once more to decide. -/
def chkTwice (w : World σ α) (s : σ) : σ × Except Exn Unit :=
  match C.checkClosed w s with
  | (s, .error x) => (s, .error x)
  | (s, .ok ()) => C.checkClosed w s

/-- Only the object `True` counts as closed. -/
def chkIsTrue (w : World σ α) (s : σ) : σ × Except Exn Unit :=
  match w.closed s with
  | (s, .error x) => if x.attrErr then (s, .ok ()) else (s, .error x)
  | (s, .ok (.bool true)) => (s, .error closedErr)
  | (s, .ok _) => (s, .ok ())

/-- An `AttributeError` of the truth test counts as open too. -/
def chkTruthAttr (w : World σ α) (s : σ) : σ × Except Exn Unit :=
  match C.checkClosed w s with
  | (s, .error x) => if x.attrErr then (s, .ok ()) else (s, .error x)
  | r => r

end check

/-- `closed` answers an object whose `__bool__` raises. -/
def wBad (x : Exn) : World Nat Nat :=
  { w0 with closed := fun s => (s + 1, .ok (.obj 7)), truth := fun s _ => (s + 1, .error x) }
/-- Looking up `closed` raises. -/
def wMiss (x : Exn) : World Nat Nat := { w0 with closed := fun s => (s + 1, .error x) }
/-- `closed` answers a true object other than `True`. -/
def wObj : World Nat Nat := { w0 with closed := fun s => (s + 1, .ok (.obj 7)) }

theorem not_chkSwallowTruth : ¬ CheckClosedSpec chkSwallowTruth C.checkClosedM P.checkClosedM := fun h => by
  have := (h Nat Nat (wBad vErr) 0).1; revert this; decide
theorem not_chkExact : ¬ CheckClosedSpec chkExact C.checkClosedM P.checkClosedM := fun h => by
  have := (h Nat Nat (wMiss frozen) 0).1; revert this; decide
theorem not_chkPy : ¬ CheckClosedSpec chkPy C.checkClosedM P.checkClosedM := fun h => by
  have := (h Nat Nat (wMiss aErr) 0).1; revert this; decide
theorem not_chkTwice : ¬ CheckClosedSpec chkTwice C.checkClosedM P.checkClosedM := fun h => by
  have := (h Nat Nat w0 0).1; revert this; decide
theorem not_chkIsTrue : ¬ CheckClosedSpec chkIsTrue C.checkClosedM P.checkClosedM := fun h => by
  have := (h Nat Nat wObj 0).1; revert this; decide
theorem not_chkTruthAttr : ¬ CheckClosedSpec chkTruthAttr C.checkClosedM P.checkClosedM := fun h => by
  have := (h Nat Nat (wBad aErr) 0).1; revert this; decide

/-! ## `__enter__`, `__iter__` in both twins -/

section enter
variable {σ α : Type}

/-- No check at all. -/
def retSelf (_ : World σ α) (s : σ) : σ × Except Exn (PV α) := (s, .ok .self)

/-- The value of `closed` returned. -/
def retClosed (w : World σ α) (s : σ) : σ × Except Exn (PV α) :=
  match C.checkClosed w s with
  | (s, .error x) => (s, .error x)
  | (s, .ok ()) => (s, .ok (.bool false))

/-- `None` returned, in `_pyio`. -/
def pNone (w : World σ α) (s : σ) : σ × Except Exn (PV α) := P.checkClosedM w s none

end enter

theorem not_enterNone : ¬ EnterIterSpec C.checkClosedM C.iter P.enter P.iter := fun h => by
  have := (h Nat Nat w0 0).1; revert this; decide
theorem not_enterUnchecked : ¬ EnterIterSpec retSelf C.iter P.enter P.iter := fun h => by
  have := (h Nat Nat wObj 0).1; revert this; decide
theorem not_enterClosed : ¬ EnterIterSpec retClosed C.iter P.enter P.iter := fun h => by
  have := (h Nat Nat w0 0).1; revert this; decide
theorem not_enterPy : ¬ EnterIterSpec P.enter C.iter P.enter P.iter := fun h => by
  have := (h Nat Nat (wMiss aErr) 0).1; revert this; decide
theorem not_iterNone : ¬ EnterIterSpec C.enter C.checkClosedM P.enter P.iter := fun h => by
  have := (h Nat Nat w0 0).2.1; revert this; decide
theorem not_iterUnchecked : ¬ EnterIterSpec C.enter retSelf P.enter P.iter := fun h => by
  have := (h Nat Nat wObj 0).2.1; revert this; decide
theorem not_iterClosed : ¬ EnterIterSpec C.enter retClosed P.enter P.iter := fun h => by
  have := (h Nat Nat w0 0).2.1; revert this; decide
theorem not_iterPy : ¬ EnterIterSpec C.enter P.iter P.enter P.iter := fun h => by
  have := (h Nat Nat (wMiss aErr) 0).2.1; revert this; decide
theorem not_enterPNone : ¬ EnterIterSpec C.enter C.iter pNone P.iter := fun h => by
  have := (h Nat Nat w0 0).2.2.1; revert this; decide
theorem not_enterPUnchecked : ¬ EnterIterSpec C.enter C.iter retSelf P.iter := fun h => by
  have := (h Nat Nat wObj 0).2.2.1; revert this; decide
theorem not_enterPC : ¬ EnterIterSpec C.enter C.iter C.enter P.iter := fun h => by
  have := (h Nat Nat (wMiss aErr) 0).2.2.1; revert this; decide
theorem not_iterPNone : ¬ EnterIterSpec C.enter C.iter P.enter pNone := fun h => by
  have := (h Nat Nat w0 0).2.2.2; revert this; decide
theorem not_iterPUnchecked : ¬ EnterIterSpec C.enter C.iter P.enter retSelf := fun h => by
  have := (h Nat Nat wObj 0).2.2.2; revert this; decide
theorem not_iterPC : ¬ EnterIterSpec C.enter C.iter P.enter C.iter := fun h => by
  have := (h Nat Nat (wMiss aErr) 0).2.2.2; revert this; decide

/-! ## `seek` -/

section seek
variable {σ α : Type}

/-- No conversion, the old entry's `seek`. -/
def seekNoConv (s : σ) (args : List (IArg σ)) : σ × Except Exn (PV α) :=
  match args with
  | [_] | [_, _] => (s, .error { e := unsupportedOp "seek" })
  | _ => C.seek s args

/-- `whence` converted first. -/
def seekWhenceFirst (s : σ) (args : List (IArg σ)) : σ × Except Exn (PV α) :=
  match args with
  | [a, b] => C.seek s [b, a]
  | _ => C.seek s args

/-- `whence` never converted. -/
def seekNoWhence (s : σ) (args : List (IArg σ)) : σ × Except Exn (PV α) :=
  match args with
  | [a, _] => C.seek s [a]
  | _ => C.seek s args

/-- `offset` as a `Py_ssize_t`. -/
def seekSsize (s : σ) (args : List (IArg σ)) : σ × Except Exn (PV α) :=
  match args with
  | [.int _ v] => (s, .error (if InSsize v then { e := unsupportedOp "seek" }
      else { e := .overflowError "Python int too large to convert to C int" }))
  | _ => C.seek s args

end seek

theorem not_seekNoConv : ¬ SeekSpec seekNoConv P.seek := fun h => by
  have := seekSpec_unique (α := Nat) h (0 : Nat) [.int "int" (2 ^ 31)]; revert this; decide
theorem not_seekWhenceFirst : ¬ SeekSpec seekWhenceFirst P.seek := fun h => by
  have := seekSpec_unique (α := Nat) h (0 : Nat)
    [.index "I" "I" fun s => (s + 1, .error vErr), .index "I" "I" fun s => (s + 5, .error aErr)]
  revert this; decide
theorem not_seekNoWhence : ¬ SeekSpec seekNoWhence P.seek := fun h => by
  have := seekSpec_unique (α := Nat) h (0 : Nat) [.int "int" 0, .int "int" (2 ^ 31)]; revert this; decide
theorem not_seekSsize : ¬ SeekSpec seekSsize P.seek := fun h => by
  have := seekSpec_unique (α := Nat) h (0 : Nat) [.int "int" (-(2 ^ 31) - 1)]; revert this; decide

/-! ## `readlines` -/

section rl
variable {σ α : Type}

/-- The last line lost, with or without a hint. -/
def rlDrop (f : Nat) (w : World σ α) (s : σ) (args : List (IArg σ)) : Option (σ × Except Exn (List (PV α))) :=
  (C.readlines f w s args).map fun (s, r) => (s, r.map List.dropLast)

/-- The hint loop with a pluggable test on `hint`, the total so far and the line's length, and a
pluggable answer to an exception of the iterator. -/
def loopW (test : Int → Int → Int → Bool) (onErr : Exn → List (PV α) → Except Exn (List (PV α)))
    (w : World σ α) (it : PV α) (hint : Int) :
    Nat → σ → Int → List (PV α) → Option (σ × Except Exn (List (PV α)))
  | 0, _, _, _ => none
  | f + 1, s, t, acc =>
    match w.next s it with
    | (s, .error x) => if x.stop then some (s, .ok acc.reverse) else some (s, onErr x acc.reverse)
    | (s, .ok line) =>
      match w.size s line with
      | (s, .error x) => some (s, .error x)
      | (s, .ok n) =>
        if test hint t n then some (s, .ok (line :: acc).reverse)
        else loopW test onErr w it hint f s (C.wrapS (t + n)) (line :: acc)

def rlW (test : Int → Int → Int → Bool) (onErr : Exn → List (PV α) → Except Exn (List (PV α)))
    (f : Nat) (w : World σ α) (s : σ) (args : List (IArg σ)) : Option (σ × Except Exn (List (PV α))) :=
  match args with
  | [.int _ h] =>
    if 0 < h then
      match C.getIter w s with
      | (s, .error x) => some (s, .error x)
      | (s, .ok it) => loopW test onErr w it h f s 0 []
    else C.readlines f w s args
  | _ => C.readlines f w s args

/-- Stops when the total reaches the hint, as `_pyio` and `BytesIO` do. -/
def rlReach (f : Nat) (w : World σ α) := rlW (fun h t n => decide (n ≥ h - t)) (fun x _ => .error x) f w

/-- `length + line_length > hint` in `Py_ssize_t`: overflows. -/
def rlOverflow (f : Nat) (w : World σ α) := rlW (fun h t n => decide (C.wrapS (t + n) > h)) (fun x _ => .error x) f w

/-- The lines read so far instead of the iterator's exception. -/
def rlPartial (f : Nat) (w : World σ α) := rlW (fun h t n => decide (n > h - t)) (fun _ l => .ok l) f w

/-- One loop for both forms: the length of every line asked even without a hint. -/
def rlOneLoop (f : Nat) (w : World σ α) (s : σ) (args : List (IArg σ)) : Option (σ × Except Exn (List (PV α))) :=
  match args with
  | [] =>
    match C.getIter w s with
    | (s, .error x) => some (s, .error x)
    | (s, .ok it) => loopW (fun _ _ _ => false) (fun x _ => .error x) w it (-1) f s 0 []
  | _ => C.readlines f w s args

/-- The hint ignored. -/
def rlNoHint (f : Nat) (w : World σ α) (s : σ) (args : List (IArg σ)) : Option (σ × Except Exn (List (PV α))) :=
  match args with
  | [.int t h] => if 0 < h then C.readlines f w s [] else C.readlines f w s [.int t h]
  | _ => C.readlines f w s args

/-- `iter(self)` before the conversion of the hint. -/
def rlLateConv (f : Nat) (w : World σ α) (s : σ) (args : List (IArg σ)) : Option (σ × Except Exn (List (PV α))) :=
  match C.getIter w s with
  | (s', .error x) => some (s', .error x)
  | _ => C.readlines f w s args

end rl

/-- An iterator that raises after three lines. -/
def wLate : World Nat Nat :=
  { w0 with next := fun s _ => if s < 4 then (s + 1, .ok (.obj s)) else (s + 1, .error vErr) }
/-- Lines whose `__len__` answers `sys.maxsize`. -/
def wHuge : World Nat Nat :=
  { w0 with size := fun s _ => (s, .ok (if s = 2 then 1 else 2 ^ 63 - 1)) }
/-- Lines without a length. -/
def wNoLen : World Nat Nat := { w0 with size := fun s _ => (s, .error vErr) }
/-- `iter(self)` raises. -/
def wNoIter : World Nat Nat := { w0 with iterSlot := fun s => (s + 1, .error vErr) }

theorem wLate_sizeOk : wLate.SizeOk := w0_sizeOk
theorem wHuge_sizeOk : wHuge.SizeOk := by
  intro s v s' n h
  simp only [wHuge, w0, Prod.mk.injEq, Except.ok.injEq] at h
  rw [← h.2]; unfold ssizeMax; split <;> omega
theorem wNoLen_sizeOk : wNoLen.SizeOk := by
  intro s v s' n h; simp [wNoLen] at h
theorem wNoIter_sizeOk : wNoIter.SizeOk := w0_sizeOk

theorem not_rlDrop : ¬ ReadlinesSpec rlDrop := fun h => by
  have := readlinesSpec_unique h w0 w0_sizeOk 9 0 []; revert this; decide
theorem not_rlReach : ¬ ReadlinesSpec rlReach := fun h => by
  have := readlinesSpec_unique h w0 w0_sizeOk 9 0 [.int "int" 2]; revert this; decide
theorem not_rlOverflow : ¬ ReadlinesSpec rlOverflow := fun h => by
  have := readlinesSpec_unique h wHuge wHuge_sizeOk 9 0 [.int "int" 5]; revert this; decide
theorem not_rlPartial : ¬ ReadlinesSpec rlPartial := fun h => by
  have := readlinesSpec_unique h wLate wLate_sizeOk 9 0 [.int "int" 50]; revert this; decide
theorem not_rlOneLoop : ¬ ReadlinesSpec rlOneLoop := fun h => by
  have := readlinesSpec_unique h wNoLen wNoLen_sizeOk 9 0 []; revert this; decide
theorem not_rlNoHint : ¬ ReadlinesSpec rlNoHint := fun h => by
  have := readlinesSpec_unique h w0 w0_sizeOk 9 0 [.int "int" 1]; revert this; decide
theorem not_rlLateConv : ¬ ReadlinesSpec rlLateConv := fun h => by
  have := readlinesSpec_unique h wNoIter wNoIter_sizeOk 9 0 [.int "int" (2 ^ 63)]; revert this; decide

end PyLean.PyIO.IOProto.Wrong

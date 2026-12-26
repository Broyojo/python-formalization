import PyLean.TypeObj.ObjProtoProps

/-!
Wrong functions that the specifications of `TypeObj/ObjProtoProps.lean` reject, at least three
for each function of `Objects/object.c` they cover. Each is refuted on a concrete object. Several
are the mirror run in a changed world: that is the body with one step left out or replaced.
-/

namespace PyLean.TypeObj.ObjProto.Wrong

open PyLean PyLean.TypeObj PyLean.TypeObj.ObjProto

abbrev W := World (List Nat) Nat
abbrev R := Ref Nat

def boom : Exn Nat := { cls := "ValueError", msg := "boom" }

/-- Objects 1 to 9 have type 101 to 109, and 102 is a subtype of 101; 50 is an exact `str`, 51 an
instance of a subclass. The state is the log of the calls. No slot is filled. -/
def w0 : W where
  signals s := (7 :: s, none)
  stack _ := none
  typeOf _ v := match v with | .obj n => .obj (100 + n) | v => v
  tpName _ _ := "T"
  typeT _ _ := "m.T"
  addr _ := 4096
  isStr v := v = .obj 50 || v = .obj 51
  isStrExact v := v = .obj 50
  isSubtype _ a b := a = b || (a = .obj 102 && b = .obj 101)
  tpRepr _ _ := none
  tpStr _ _ := none
  tpRichcompare _ _ := none
  nbBool _ _ := none
  mpLength _ _ := none
  sqLength _ _ := none
  file := "object.c"

section
variable {σ α : Type}

/-! ## `PyObject_Repr` -/

/-- The signal handlers do not run. -/
def reprNoSignals (w : World σ α) (s : σ) (v : Option (Ref α)) : Res σ α (Out α) :=
  pyObjectRepr { w with signals := fun s => (s, none) } s v

/-- No check of the C stack. -/
def reprNoStack (w : World σ α) (s : σ) (v : Option (Ref α)) : Res σ α (Out α) :=
  pyObjectRepr { w with stack := fun _ => none } s v

/-- The result is not checked. -/
def reprUnchecked (w : World σ α) (s : σ) (v : Option (Ref α)) : Res σ α (Out α) :=
  pyObjectRepr { w with isStr := fun _ => true } s v

/-- Every result is refused, the check that only `reprMustReturnStr` states. -/
def reprRefusesAll (w : World σ α) (s : σ) (v : Option (Ref α)) : Res σ α (Out α) :=
  pyObjectRepr { w with isStr := fun _ => false } s v

/-- An exception of `tp_repr` gives the default text. -/
def reprSwallow (w : World σ α) (s : σ) (v : Option (Ref α)) : Res σ α (Out α) :=
  match pyObjectRepr w s v with
  | (s, .error _) => (s, .ok (.str "<object>"))
  | r => r

/-! ## `PyObject_Str` -/

/-- The shortcut is taken for an instance of a subclass too (`PyUnicode_Check`). -/
def strAnyStr (w : World σ α) (s : σ) (v : Option (Ref α)) : Res σ α (Out α) :=
  pyObjectStr { w with isStrExact := w.isStr } s v

/-- The result is not checked. -/
def strUnchecked (w : World σ α) (s : σ) (v : Option (Ref α)) : Res σ α (Out α) :=
  pyObjectStr { w with isStr := fun _ => true } s v

/-- `PyObject_Repr` always. -/
def strIsRepr (w : World σ α) (s : σ) (v : Option (Ref α)) : Res σ α (Out α) := pyObjectRepr w s v

/-- An exception of `tp_str` makes it ask `tp_repr`. -/
def strFallback (w : World σ α) (s : σ) (v : Option (Ref α)) : Res σ α (Out α) :=
  match pyObjectStr w s v with
  | (s, .error _) => pyObjectRepr w s v
  | r => r

/-! ## `do_richcompare` -/

section
variable [DecidableEq α]

/-- The left operand always goes first. -/
def cmpLeftFirst (w : World σ α) (s : σ) (v u : Ref α) (op : CmpOp) : Res σ α (Ref α) :=
  twoQ w s v u op .left .right

/-- The right operand always goes first. -/
def cmpRightFirst (w : World σ α) (s : σ) (v u : Ref α) (op : CmpOp) : Res σ α (Ref α) :=
  twoQ w s v u op .right .left

/-- The right operand is never asked after the left one. -/
def cmpNoReflect (w : World σ α) (s : σ) (v u : Ref α) (op : CmpOp) : Res σ α (Ref α) :=
  twoQ w s v u op .left .left

/-- `checked_reverse_op` is forgotten: the right operand is asked a second time. -/
def cmpTwice (w : World σ α) (s : σ) (v u : Ref α) (op : CmpOp) : Res σ α (Ref α) :=
  match ask w v u op s .right with
  | (s, some r) => (s, r)
  | (s, none) => twoQ w s v u op .left .right

def swallowed (r : Res σ α (Ref α)) : Res σ α (Ref α) :=
  match r with
  | (s, .error _) => (s, .ok .notImpl)
  | r => r

/-- An exception counts as `NotImplemented`. -/
def cmpSwallow (w : World σ α) (s : σ) (v u : Ref α) (op : CmpOp) : Res σ α (Ref α) :=
  let slots := fun s t => (w.tpRichcompare s t).map fun f s a b o => swallowed (f s a b o)
  doRichcompare { w with tpRichcompare := slots } s v u op

/-- `==` is false by default, also for the same object. -/
def cmpDefaultFalse (w : World σ α) (s : σ) (v u : Ref α) (op : CmpOp) : Res σ α (Ref α) :=
  match doRichcompare w s v u op with
  | (s, .ok (.bool true)) => (s, .ok (.bool false))
  | r => r

/-! ## `PyObject_RichCompare`, `PyObject_RichCompareBool` -/

/-- No check of the C stack. -/
def rcNoStack (w : World σ α) (s : σ) (p : Option (Exn α)) (v u : Option (Ref α)) (op : CmpOp) :
    Res σ α (Ref α) := pyObjectRichCompare { w with stack := fun _ => none } s p v u op

/-- The exception that is set is replaced by the `SystemError`. -/
def rcReplaces (w : World σ α) (s : σ) (_ : Option (Exn α)) (v u : Option (Ref α)) (op : CmpOp) :
    Res σ α (Ref α) := pyObjectRichCompare w s none v u op

/-- One object with itself is answered without a call. -/
def rcIdentity (w : World σ α) (s : σ) (p : Option (Exn α)) (v u : Option (Ref α)) (op : CmpOp) :
    Res σ α (Ref α) :=
  if v = u ∧ op = .eq then (s, .ok (.bool true)) else pyObjectRichCompare w s p v u op

/-- `op == Py_EQ`, whatever the objects. -/
def rbConst (_ : World σ α) (s : σ) (_ : Option (Exn α)) (_ _ : Option (Ref α)) (op : CmpOp) :
    Res σ α Bool := (s, .ok (op = .eq))

/-- No shortcut for one object with itself. -/
def rbNoShortcut (w : World σ α) (s : σ) (p : Option (Exn α)) (v u : Option (Ref α)) (op : CmpOp) :
    Res σ α Bool := truthOfCompare w (pyObjectRichCompare w s p v u op)

/-- The shortcut for `<=` too. -/
def rbShortcutLe (w : World σ α) (s : σ) (p : Option (Exn α)) (v u : Option (Ref α)) (op : CmpOp) :
    Res σ α Bool :=
  if v = u ∧ op = .le then (s, .ok true) else pyObjectRichCompareBool w s p v u op

/-- An exception counts as false. -/
def rbSwallow (w : World σ α) (s : σ) (p : Option (Exn α)) (v u : Option (Ref α)) (op : CmpOp) :
    Res σ α Bool :=
  match pyObjectRichCompareBool w s p v u op with
  | (s, .error _) => (s, .ok false)
  | r => r

/-- Every result that is not `True` or `False` is true. -/
def rbAnyTrue (w : World σ α) (s : σ) (p : Option (Exn α)) (v u : Option (Ref α)) (op : CmpOp) :
    Res σ α Bool :=
  pyObjectRichCompareBool { w with nbBool := fun _ _ => none, mpLength := fun _ _ => none,
                                   sqLength := fun _ _ => none } s p v u op

end

/-! ## `PyObject_IsTrue` -/

/-- The length is asked before `nb_bool`. -/
def trueLenFirst (w : World σ α) (s : σ) (v : Ref α) : Res σ α Bool :=
  pyObjectIsTrue { w with nbBool := w.mpLength, mpLength := w.nbBool } s v

/-- `sq_length` is not looked at. -/
def trueNoSq (w : World σ α) (s : σ) (v : Ref α) : Res σ α Bool :=
  pyObjectIsTrue { w with sqLength := fun _ _ => none } s v

/-- An exception counts as true. -/
def trueSwallow (w : World σ α) (s : σ) (v : Ref α) : Res σ α Bool :=
  match pyObjectIsTrue w s v with
  | (s, .error _) => (s, .ok true)
  | r => r

/-- `None` is an object without slots. -/
def trueNone (w : World σ α) (s : σ) (v : Ref α) : Res σ α Bool :=
  match v with
  | .none => (s, .ok true)
  | v => pyObjectIsTrue w s v

/-- When `nb_bool` raises the length is asked. -/
def trueGoesOn (w : World σ α) (s : σ) (v : Ref α) : Res σ α Bool :=
  match pyObjectIsTrue w s v with
  | (s, .error _) => pyObjectIsTrue { w with nbBool := fun _ _ => none } s v
  | r => r

end

/-! ## Refutations -/

/-- A slot that logs `n` and answers `r`. -/
def slot (n : Nat) (r : Except (Exn Nat) R) : Option (List Nat → R → Res (List Nat) Nat R) :=
  some fun s _ => (n :: s, r)

def wRepr (r : Except (Exn Nat) R) : W := { w0 with tpRepr := fun _ _ => slot 1 r }
def wStr (r : Except (Exn Nat) R) : W :=
  { w0 with tpStr := fun _ _ => slot 2 r, tpRepr := fun _ _ => slot 1 (.ok (.obj 50)) }

theorem not_reprNoSignals : ¬ ReprSpec reprNoSignals := fun h => by
  have := repr_unique h w0 [] none; revert this; decide +kernel
theorem not_reprNoStack : ¬ ReprSpec reprNoStack := fun h => by
  have := repr_unique h { wRepr (.ok (.obj 50)) with stack := fun _ => some 9 } [] (some (.obj 1))
  revert this; decide +kernel
theorem not_reprUnchecked : ¬ ReprSpec reprUnchecked := fun h => by
  have := repr_unique h (wRepr (.ok (.obj 3))) [] (some (.obj 1)); revert this; decide +kernel
theorem not_reprRefusesAll : ¬ ReprSpec reprRefusesAll := fun h => by
  have := repr_unique h (wRepr (.ok (.obj 51))) [] (some (.obj 1)); revert this; decide +kernel
theorem not_reprSwallow : ¬ ReprSpec reprSwallow := fun h => by
  have := repr_unique h (wRepr (.error boom)) [] (some (.obj 1)); revert this; decide +kernel

theorem not_strAnyStr : ¬ StrSpec strAnyStr := fun h => by
  have := str_unique h (wStr (.ok (.obj 50))) [] (some (.obj 51)); revert this; decide +kernel
theorem not_strUnchecked : ¬ StrSpec strUnchecked := fun h => by
  have := str_unique h (wStr (.ok (.obj 3))) [] (some (.obj 1)); revert this; decide +kernel
theorem not_strIsRepr : ¬ StrSpec strIsRepr := fun h => by
  have := str_unique h (wStr (.ok (.obj 51))) [] (some (.obj 1)); revert this; decide +kernel
theorem not_strFallback : ¬ StrSpec strFallback := fun h => by
  have := str_unique h (wStr (.error boom)) [] (some (.obj 1)); revert this; decide +kernel

def opNum : CmpOp → Nat
  | .lt => 0 | .le => 1 | .eq => 2 | .ne => 3 | .gt => 4 | .ge => 5

/-- Every type has a `tp_richcompare` that logs the operands and the operator and answers `r`. -/
def wCmp (r : Except (Exn Nat) R) : W :=
  { w0 with tpRichcompare := fun _ _ => some fun s v u op =>
      ((match v, u with | .obj a, .obj b => 100 * a + 10 * b + opNum op | _, _ => 0) :: s, r) }

theorem not_cmpLeftFirst : ¬ DoRichcompareSpec cmpLeftFirst := fun h => by
  have := doRichcompare_unique h (wCmp (.ok (.obj 5))) [] (.obj 1) (.obj 2) .lt
  revert this; decide +kernel
theorem not_cmpRightFirst : ¬ DoRichcompareSpec cmpRightFirst := fun h => by
  have := doRichcompare_unique h (wCmp (.ok (.obj 5))) [] (.obj 1) (.obj 3) .lt
  revert this; decide +kernel
theorem not_cmpNoReflect : ¬ DoRichcompareSpec cmpNoReflect := fun h => by
  have := doRichcompare_unique h (wCmp (.ok .notImpl)) [] (.obj 1) (.obj 3) .eq
  revert this; decide +kernel
theorem not_cmpTwice : ¬ DoRichcompareSpec cmpTwice := fun h => by
  have := doRichcompare_unique h (wCmp (.ok .notImpl)) [] (.obj 1) (.obj 2) .eq
  revert this; decide +kernel
theorem not_cmpSwallow : ¬ DoRichcompareSpec cmpSwallow := fun h => by
  have := doRichcompare_unique h (wCmp (.error boom)) [] (.obj 1) (.obj 1) .eq
  revert this; decide +kernel
theorem not_cmpDefaultFalse : ¬ DoRichcompareSpec cmpDefaultFalse := fun h => by
  have := doRichcompare_unique h w0 [] (.obj 1) (.obj 1) .eq
  revert this; decide +kernel

theorem not_rcNoStack : ¬ RichCompareSpec rcNoStack := fun h => by
  have := richCompare_unique h { w0 with stack := fun _ => some 9 } [] none (some (.obj 1)) (some (.obj 1)) .eq
  revert this; decide +kernel
theorem not_rcReplaces : ¬ RichCompareSpec rcReplaces := fun h => by
  have := richCompare_unique h w0 [] (some boom) none none .eq
  revert this; decide +kernel
theorem not_rcIdentity : ¬ RichCompareSpec rcIdentity := fun h => by
  have := richCompare_unique h (wCmp (.ok (.obj 5))) [] none (some (.obj 1)) (some (.obj 1)) .eq
  revert this; decide +kernel

theorem not_rbConst : ¬ RichCompareBoolSpec rbConst := fun h => by
  have := richCompareBool_unique h w0 [] none (some (.obj 1)) (some (.obj 2)) .eq
  revert this; decide +kernel
theorem not_rbNoShortcut : ¬ RichCompareBoolSpec rbNoShortcut := fun h => by
  have := richCompareBool_unique h (wCmp (.error boom)) [] none (some (.obj 1)) (some (.obj 1)) .eq
  revert this; decide +kernel
theorem not_rbShortcutLe : ¬ RichCompareBoolSpec rbShortcutLe := fun h => by
  have := richCompareBool_unique h (wCmp (.ok (.bool false))) [] none (some (.obj 1)) (some (.obj 1)) .le
  revert this; decide +kernel
theorem not_rbSwallow : ¬ RichCompareBoolSpec rbSwallow := fun h => by
  have := richCompareBool_unique h (wCmp (.error boom)) [] none (some (.obj 1)) (some (.obj 2)) .eq
  revert this; decide +kernel
theorem not_rbAnyTrue : ¬ RichCompareBoolSpec rbAnyTrue := fun h => by
  have := richCompareBool_unique h
    { wCmp (.ok (.obj 5)) with sqLength := fun _ _ => some fun s _ => (8 :: s, .ok 0) }
    [] none (some (.obj 1)) (some (.obj 2)) .eq
  revert this; decide +kernel

/-- `nb_bool` answers `b`, `mp_length` 0. -/
def wTrue (b : Except (Exn Nat) Nat) : W :=
  { w0 with nbBool := fun _ _ => some fun s _ => (3 :: s, b),
            mpLength := fun _ _ => some fun s _ => (4 :: s, .ok 0) }

theorem not_trueLenFirst : ¬ IsTrueSpec trueLenFirst := fun h => by
  have := isTrue_unique h (wTrue (.ok 1)) [] (.obj 1); revert this; decide +kernel
theorem not_trueNoSq : ¬ IsTrueSpec trueNoSq := fun h => by
  have := isTrue_unique h { w0 with sqLength := fun _ _ => some fun s _ => (5 :: s, .ok 0) } [] (.obj 1)
  revert this; decide +kernel
theorem not_trueSwallow : ¬ IsTrueSpec trueSwallow := fun h => by
  have := isTrue_unique h (wTrue (.error boom)) [] (.obj 1); revert this; decide +kernel
theorem not_trueNone : ¬ IsTrueSpec trueNone := fun h => by
  have := isTrue_unique h w0 [] .none; revert this; decide +kernel
theorem not_trueGoesOn : ¬ IsTrueSpec trueGoesOn := fun h => by
  have := isTrue_unique h (wTrue (.error boom)) [] (.obj 1); revert this; decide +kernel

end PyLean.TypeObj.ObjProto.Wrong

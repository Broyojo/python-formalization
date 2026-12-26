import PyLean.Decimal.CCtxSet
import PyLean.Decimal.CLongConv
import PyLean.Decimal.CFmtText

/-!
Wrong functions, at least three for each rebuilt function of `Modules/_decimal/_decimal.c`.

Where the statement of an entry is a predicate on the function (`SetterSpec`, `RoundsWith`,
`RefusesSpecial`) the wrong function is shown not to satisfy it. The other statements name the model, and
their clauses fix its value at the input used here; there the theorem says that the wrong function gives
another one, so it does not satisfy them.
-/

namespace PyLean.Decimal.CWrong

open PyLean PyLean.Decimal

/-! ## A heap with two contexts -/

def c0 : CContext := { dfltCtx with status := [.inexact] }
def c1 : CContext := { dfltCtx with prec := 5, round := .floor, capitals := 0 }

/-- Contexts 0 and 1, their `SignalDict`s 0 to 3 (`traps`, `flags` of each); 4 has a `NULL` pointer. -/
def h0 : SdHeap where
  ctxs i := if i = 0 then some c0 else if i = 1 then some c1 else none
  trapsOf i := 2 * i
  flagsOf i := 2 * i + 1
  sds i := if i = 0 then some (0, .traps) else if i = 1 then some (0, .status) else
    if i = 2 then some (1, .traps) else if i = 3 then some (1, .status) else none

/-- What can be compared of a heap. -/
def look (h : SdHeap) : List (Option CContext) × List (Option (Nat × Word)) :=
  ([0, 1, 2].map h.ctxs, [0, 1, 2, 3, 4, 5].map h.sds)
def see {α : Type} (r : SdHeap × CRes α) := (r.2, look r.1)

/-! ## The numeric setters -/

/-- A setter storing whatever `take` accepts. -/
def setBy (take : Int → Bool) (store : CContext → Int → CContext) (msg : String) (c : CContext) (v : CtxArg) : Py CContext := do
  let x ← longAsSsize v
  if take x then return store c x else throw (.valueError msg)

macro "bad_setter " h:ident n:term : tactic =>
  `(tactic| (have := congrArg see (($h h0 0 c0 rfl).2.1 (.int $n) $n rfl (by decide)); revert this; decide +kernel))
macro "bad_refusal " h:ident n:term : tactic =>
  `(tactic| (have := congrArg see (($h h0 0 c0 rfl).2.2.1 (.int $n) $n rfl (by decide) (by decide) (by decide)); revert this; decide +kernel))

abbrev PrecSpec (set : CContext → CtxArg → Py CContext) := SetterSpec set (fun n => 1 ≤ n ∧ n ≤ 999999999999999999)
  (fun c n => { c with prec := n }) "valid range for prec is [1, MAX_PREC]"
abbrev EminSpec (set : CContext → CtxArg → Py CContext) := SetterSpec set (fun n => -999999999999999999 ≤ n ∧ n ≤ 0)
  (fun c n => { c with emin := n }) "valid range for Emin is [MIN_EMIN, 0]"
abbrev EmaxSpec (set : CContext → CtxArg → Py CContext) := SetterSpec set (fun n => 0 ≤ n ∧ n ≤ 999999999999999999)
  (fun c n => { c with emax := n }) "valid range for Emax is [0, MAX_EMAX]"
abbrev CapitalsSpec (set : CContext → CtxArg → Py CContext) := SetterSpec set (fun n => n = 0 ∨ n = 1)
  (fun c n => { c with capitals := n }) "valid values for capitals are 0 or 1"
abbrev ClampSpec (set : CContext → CtxArg → Py CContext) := SetterSpec set (fun n => n = 0 ∨ n = 1)
  (fun c n => { c with clamp := n }) "valid values for clamp are 0 or 1"

/-- The five predicates are what `CtxSettersExact` says of the model. -/
theorem setters_right : PrecSpec contextSetprec ∧ EminSpec contextSetemin ∧ EmaxSpec contextSetemax ∧
    CapitalsSpec contextSetcapitals ∧ ClampSpec contextSetclamp := ctxSettersExact_proven

/-- `prec = 0` accepted. -/
theorem prec_zero : ¬ PrecSpec (setBy (fun n => 0 ≤ n ∧ n ≤ mpdMaxPrec) (fun c n => { c with prec := n })
    "valid range for prec is [1, MAX_PREC]") := fun h => by bad_refusal h 0
/-- No upper limit, as `_pydecimal`. -/
theorem prec_noMax : ¬ PrecSpec (setBy (fun n => 1 ≤ n) (fun c n => { c with prec := n })
    "valid range for prec is [1, MAX_PREC]") := fun h => by bad_refusal h (10 ^ 18)
/-- The argument ignored. -/
theorem prec_ignored : ¬ PrecSpec (fun c _ => .ok c) := fun h => by bad_setter h 7

/-- A positive `Emin` accepted. -/
theorem emin_positive : ¬ EminSpec (setBy (fun n => mpdMinEmin ≤ n) (fun c n => { c with emin := n })
    "valid range for Emin is [MIN_EMIN, 0]") := fun h => by bad_refusal h 1
/-- No lower limit, as `_pydecimal`. -/
theorem emin_noMin : ¬ EminSpec (setBy (fun n => n ≤ 0) (fun c n => { c with emin := n })
    "valid range for Emin is [MIN_EMIN, 0]") := fun h => by bad_refusal h (-10 ^ 18)
/-- Stored in `Emax`. -/
theorem emin_inEmax : ¬ EminSpec (setBy (fun n => mpdMinEmin ≤ n ∧ n ≤ 0) (fun c n => { c with emax := n })
    "valid range for Emin is [MIN_EMIN, 0]") := fun h => by bad_setter h (-7)

/-- A negative `Emax` accepted. -/
theorem emax_negative : ¬ EmaxSpec (setBy (fun n => n ≤ mpdMaxEmax) (fun c n => { c with emax := n })
    "valid range for Emax is [0, MAX_EMAX]") := fun h => by bad_refusal h (-1)
/-- No upper limit. -/
theorem emax_noMax : ¬ EmaxSpec (setBy (fun n => 0 ≤ n) (fun c n => { c with emax := n })
    "valid range for Emax is [0, MAX_EMAX]") := fun h => by bad_refusal h (10 ^ 18)
/-- Stored in `Emin`. -/
theorem emax_inEmin : ¬ EmaxSpec (setBy (fun n => 0 ≤ n ∧ n ≤ mpdMaxEmax) (fun c n => { c with emin := n })
    "valid range for Emax is [0, MAX_EMAX]") := fun h => by bad_setter h 7

/-- Any int read as a truth value. -/
theorem capitals_truth : ¬ CapitalsSpec (setBy (fun _ => true) (fun c n => { c with capitals := if n = 0 then 0 else 1 })
    "valid values for capitals are 0 or 1") := fun h => by bad_refusal h 2
/-- Stored in `clamp`. -/
theorem capitals_inClamp : ¬ CapitalsSpec (setBy (fun n => n = 0 ∨ n = 1) (fun c n => { c with clamp := n })
    "valid values for capitals are 0 or 1") := fun h => by bad_setter h 0
/-- Always 1. -/
theorem capitals_one : ¬ CapitalsSpec (setBy (fun n => n = 0 ∨ n = 1) (fun c _ => { c with capitals := 1 })
    "valid values for capitals are 0 or 1") := fun h => by bad_setter h 0

/-- Cast to `int` without `BOUNDS_CHECK`: `2**32` is 0. -/
theorem clamp_cast : ¬ ClampSpec (setBy (fun n => n % 2 ^ 32 = 0 ∨ n % 2 ^ 32 = 1) (fun c n => { c with clamp := n % 2 ^ 32 })
    "valid values for clamp are 0 or 1") := fun h => by bad_refusal h (2 ^ 32)
/-- The argument ignored. -/
theorem clamp_ignored : ¬ ClampSpec (fun c _ => .ok c) := fun h => by bad_setter h 1
/-- The message of `capitals`. -/
theorem clamp_message : ¬ ClampSpec contextSetcapitals := fun h => by bad_refusal h 2

/-! ## `context_setattr` -/

/-- A `PyObject_GenericSetAttr` that knows no name. -/
def noAttr : GenericSet := fun h _ _ _ => (h, .err (.named "AttributeError" "no"))

def setattrSwap (g : GenericSet) (h : SdHeap) (cid : Nat) (name : AttrName) (v : Option SetVal) : SdHeap × CRes Unit :=
  match name with
  | .str s => contextSetattrH g h cid (.str (if s = "traps" then "flags" else if s = "flags" then "traps" else s)) v
  | n => contextSetattrH g h cid n v

/-- `del ctx.prec` reaches the setter. -/
def setattrDel (g : GenericSet) (h : SdHeap) (cid : Nat) (name : AttrName) (v : Option SetVal) : SdHeap × CRes Unit :=
  match v with
  | none => (h, .err ssizeNull)
  | v => contextSetattrH g h cid name v

/-- A list of signals is taken for `traps`, as in `Context(traps=[...])`. -/
def setattrList (g : GenericSet) (h : SdHeap) (cid : Nat) (name : AttrName) (v : Option SetVal) : SdHeap × CRes Unit :=
  match name, v with
  | .str "traps", some v => ctxSetWordAny .traps h cid v
  | n, v => contextSetattrH g h cid n v

/-- `traps` and `flags` left to the type. -/
def setattrGeneric (g : GenericSet) (h : SdHeap) (cid : Nat) (name : AttrName) (v : Option SetVal) : SdHeap × CRes Unit :=
  match v with
  | none => contextSetattrH g h cid name none
  | some v => g h cid name v

theorem setattr_swap : see (contextSetattrH noAttr h0 0 (.str "traps") (some (.sd 3))) ≠
    see (setattrSwap noAttr h0 0 (.str "traps") (some (.sd 3))) := by decide +kernel
theorem setattr_del : see (contextSetattrH noAttr h0 0 (.str "prec") none) ≠
    see (setattrDel noAttr h0 0 (.str "prec") none) := by decide +kernel
theorem setattr_list : see (contextSetattrH noAttr h0 0 (.str "traps") (some (.val (.list [.sig .inexact])))) ≠
    see (setattrList noAttr h0 0 (.str "traps") (some (.val (.list [.sig .inexact])))) := by decide +kernel
theorem setattr_generic : see (contextSetattrH noAttr h0 0 (.str "flags") (some (.sd 3))) ≠
    see (setattrGeneric noAttr h0 0 (.str "flags") (some (.sd 3))) := by decide +kernel

/-! ## `context_new` -/

abbrev NewFn := Option CContext → SdHeap → Nat → Nat → Nat → SdHeap
def newRight : NewFn := fun t h cid a b => contextNewH t h cid a b ()

/-- The template's `capitals` kept. -/
def newCapitals : NewFn := fun t h cid a b => (newRight t h cid a b).setCtx cid (t.getD dfltCtx)
/-- The flags cleared. -/
def newClear : NewFn := fun t h cid a b => (newRight t h cid a b).setCtx cid { t.getD dfltCtx with capitals := 1, status := [] }
/-- The pointers left `NULL`. -/
def newNull : NewFn := fun t h cid a b => { newRight t h cid a b with sds := h.sds }
/-- Both `SignalDict`s on the `traps` word. -/
def newOneWord : NewFn := fun t h cid a b =>
  let h' := newRight t h cid a b
  { h' with sds := upd h'.sds b (some (cid, .traps)) }

theorem new_capitals : look (newRight (some c1) h0 2 4 5) ≠ look (newCapitals (some c1) h0 2 4 5) := by decide +kernel
theorem new_clear : look (newRight (some c0) h0 2 4 5) ≠ look (newClear (some c0) h0 2 4 5) := by decide +kernel
theorem new_null : look (newRight none h0 2 4 5) ≠ look (newNull none h0 2 4 5) := by decide +kernel
theorem new_oneWord : look (newRight none h0 2 4 5) ≠ look (newOneWord none h0 2 4 5) := by decide +kernel

/-! ## `context_init_impl` -/

def initIgnore (h : SdHeap) (_ : Nat) (_ : InitArgs) : SdHeap × CRes Unit := (h, .ok ())
/-- The old context restored on failure. -/
def initUndo (h : SdHeap) (cid : Nat) (a : InitArgs) : SdHeap × CRes Unit :=
  match contextInitH h cid a with
  | (_, .err e) => (h, .err e)
  | r => r
/-- `clamp` before `prec`. -/
def initClampFirst (h : SdHeap) (cid : Nat) (a : InitArgs) : SdHeap × CRes Unit :=
  match contextInitH h cid { clamp := a.clamp } with
  | (h, .ok ()) => contextInitH h cid a
  | r => r
/-- `flags` before `traps`. -/
def initFlagsFirst (h : SdHeap) (cid : Nat) (a : InitArgs) : SdHeap × CRes Unit :=
  match contextInitH h cid { flags := a.flags } with
  | (h, .ok ()) => contextInitH h cid a
  | r => r

def badClamp : InitArgs := { prec := .val (.int 9), clamp := .val (.int 7) }
def badWords : InitArgs := { flags := .val (.int 1), traps := .val (.list [.sig .inexact]) }

theorem init_ignore : see (contextInitH h0 0 { prec := .val (.int 9) }) ≠ see (initIgnore h0 0 { prec := .val (.int 9) }) := by
  decide +kernel
theorem init_undo : see (contextInitH h0 0 badClamp) ≠ see (initUndo h0 0 badClamp) := by decide +kernel
theorem init_clampFirst : see (contextInitH h0 0 badClamp) ≠ see (initClampFirst h0 0 badClamp) := by decide +kernel
theorem init_flagsFirst : see (contextInitH h0 0 badWords) ≠ see (initFlagsFirst h0 0 badWords) := by decide +kernel

/-! ## `dict_as_flags` -/

abbrev DictFn := AnyDict Nat → Nat → Nat × Except DictFlagsErr Status

/-- A dict of `n` items whose every lookup adds 1 to the state; `at_` gives the value of a signal. -/
def dictOf (n : Nat) (at_ : Signal → Option (Py Bool)) : AnyDict Nat where
  size _ := n
  lookup sg s := (s + 1, .ok ((at_ sg).map (fun r s => (s, r))))

/-- The result as something to compare: state, kind of failure and exception, or the word. -/
def tell (r : Nat × Except DictFlagsErr Status) : Nat × Option (Bool × PyExc) × Status :=
  match r with
  | (s, .ok w) => (s, none, w)
  | (s, .error (.invalid e)) => (s, some (true, e), [])
  | (s, .error (.occurred e)) => (s, some (false, e), [])

/-- The length not tested first. -/
def dafNoLength : DictFn := fun d s => dictFlagsLoop d signalMap [] s
/-- `_signals` order. -/
def dafOrder : DictFn := fun d s => if d.size s ≠ 9 then dictAsFlagsS d s else dictFlagsLoop d signalMap.reverse [] s
/-- An absent signal is false. -/
def dafAbsent : DictFn := fun d s =>
  dictAsFlagsS { d with lookup := fun g s => match d.lookup g s with
    | (s, .ok none) => (s, .ok (some (fun s => (s, .ok false))))
    | r => r } s
/-- An exception of a truth test reported as an invalid dict. -/
def dafKind : DictFn := fun d s => match dictAsFlagsS d s with
  | (s, .error (.occurred _)) => (s, .error (.invalid (.keyError "'invalid signal dict'")))
  | r => r
/-- One bit for InvalidOperation. -/
def dafOneBit : DictFn := fun d s => match dictAsFlagsS d s with
  | (s, .ok w) => (s, .ok (w.filter (fun b => b = .invalidOperation ∨ b ∉ ieeeInvalid)))
  | r => r

def allTrue : AnyDict Nat := dictOf 9 (fun _ => some (.ok true))
def noOverflow : AnyDict Nat := dictOf 9 (fun s => if s = .overflow then none else some (.ok true))
def boomOverflow : AnyDict Nat := dictOf 9 (fun s => if s = .overflow then some (.error (.valueError "boom")) else some (.ok true))

theorem daf_noLength : tell (dictAsFlagsS (dictOf 10 (fun _ => some (.ok true))) 0) ≠
    tell (dafNoLength (dictOf 10 (fun _ => some (.ok true))) 0) := by decide +kernel
theorem daf_order : tell (dictAsFlagsS boomOverflow 0) ≠ tell (dafOrder boomOverflow 0) := by decide +kernel
theorem daf_absent : tell (dictAsFlagsS noOverflow 0) ≠ tell (dafAbsent noOverflow 0) := by decide +kernel
theorem daf_kind : tell (dictAsFlagsS boomOverflow 0) ≠ tell (dafKind boomOverflow 0) := by decide +kernel
theorem daf_oneBit : tell (dictAsFlagsS allTrue 0) ≠ tell (dafOneBit allTrue 0) := by decide +kernel

/-! ## `signaldict_getitem`, `signaldict_setitem` -/

/-- Context 0 has `MPD_Division_undefined` alone among its flags. -/
def hU : SdHeap := h0.setCtx 0 { c0 with status := [.divisionUndefined] }

/-- One bit of InvalidOperation tested. -/
def getOneBit (h : SdHeap) (sd : Nat) : SigKey → Py Bool
  | .sig .invalidOperation => (h.view sd).elim (.error invalidSd) (fun w => .ok (w.contains .invalidOperation))
  | k => sdGetitem h sd k
def getNot (h : SdHeap) (sd : Nat) (k : SigKey) : Py Bool := (sdGetitem h sd k).map not
/-- `NULL` read as no flags. -/
def getNull (h : SdHeap) (sd : Nat) (k : SigKey) : Py Bool :=
  if (h.view sd).isNone then .ok false else sdGetitem h sd k
/-- Any flag at all. -/
def getAny (h : SdHeap) (sd : Nat) (k : SigKey) : Py Bool :=
  match h.view sd with
  | some w => (exceptionAsFlag k).map (fun _ => !w.isEmpty)
  | none => .error invalidSd

theorem get_oneBit : sdGetitem hU 1 (.sig .invalidOperation) ≠ getOneBit hU 1 (.sig .invalidOperation) := by decide +kernel
theorem get_not : sdGetitem hU 1 (.sig .inexact) ≠ getNot hU 1 (.sig .inexact) := by decide +kernel
theorem get_null : sdGetitem hU 4 (.sig .inexact) ≠ getNull hU 4 (.sig .inexact) := by decide +kernel
theorem get_any : sdGetitem hU 1 (.sig .inexact) ≠ getAny hU 1 (.sig .inexact) := by decide +kernel

abbrev SetFn := SdHeap → Nat → SigKey → Option (SdHeap → SdHeap × Py Bool) → SdHeap × CRes Unit

/-- One bit of InvalidOperation written. -/
def setOneBit : SetFn := fun h sd k v => match k, v, h.sds sd with
  | .sig .invalidOperation, some t, some (cid, w) => match t h with
    | (h, .ok b) => match h.ctxs cid with
      | some c => (h.setCtx cid (w.set c (if b then orBits (w.get c) [.invalidOperation] else clearBits (w.get c) [.invalidOperation])), .ok ())
      | none => (h, .crash)
    | (h, .error e) => (h, .err e)
  | k, v, _ => sdSetitem h sd k v
/-- The word read before the truth test. -/
def setStale : SetFn := fun h sd k v => match k, v, h.sds sd with
  | .sig s, some t, some (cid, w) => match h.ctxs cid, t h with
    | some c, (h, .ok b) => (h.setCtx cid (w.set c (if b then orBits (w.get c) s.flagBits else clearBits (w.get c) s.flagBits)), .ok ())
    | _, (h, .error e) => (h, .err e)
    | none, (h, _) => (h, .crash)
  | k, v, _ => sdSetitem h sd k v
/-- `traps` written for either `SignalDict`. -/
def setTraps : SetFn := fun h sd k v => sdSetitem h (sd - sd % 2) k v
def setRaise : SetFn := fun h _ _ _ => (h, .err invalidSd)

/-- `__bool__` that sets `prec` to 99 and answers `True`. -/
def truthWrites (h : SdHeap) : SdHeap × Py Bool := (h.setCtx 0 { c0 with prec := 99 }, .ok true)
def truthIs (b : Bool) (h : SdHeap) : SdHeap × Py Bool := (h, .ok b)

theorem set_oneBit : see (sdSetitem h0 1 (.sig .invalidOperation) (some (truthIs true))) ≠
    see (setOneBit h0 1 (.sig .invalidOperation) (some (truthIs true))) := by decide +kernel
theorem set_stale : see (sdSetitem h0 1 (.sig .overflow) (some truthWrites)) ≠
    see (setStale h0 1 (.sig .overflow) (some truthWrites)) := by decide +kernel
theorem set_traps : see (sdSetitem h0 1 (.sig .inexact) (some (truthIs false))) ≠
    see (setTraps h0 1 (.sig .inexact) (some (truthIs false))) := by decide +kernel
theorem set_raise : see (sdSetitem h0 1 (.sig .inexact) (some (truthIs false))) ≠
    see (setRaise h0 1 (.sig .inexact) (some (truthIs false))) := by decide +kernel

/-! ## `signaldict_richcompare` -/

abbrev CmpFn := SdHeap → Nat → SdRhs → SdCmp → SdHeap × CRes (Option Bool)

/-- `!=` answered like `==`. -/
def cmpNe : CmpFn := fun h v w op => sdRichcompare h v w (if op = .ne then .eq else op)
/-- The failure of an invalid dict raised instead of `NotImplemented`. -/
def cmpRaise : CmpFn := fun h v w op => match w with
  | .dict d => if op = .eq ∧ d.size h ≠ 9 ∧ d.size h ≠ 0 then (h, .err (.keyError "'invalid signal dict'")) else sdRichcompare h v w op
  | w => sdRichcompare h v w op
/-- A `NULL` pointer is unequal to everything. -/
def cmpNull : CmpFn := fun h v w op => if (h.view v).isNone then (h, .ok (some (decide (op = .ne)))) else sdRichcompare h v w op
/-- `<` answered. -/
def cmpOrder : CmpFn := fun h v w op => if op = .lt then (h, .ok (some false)) else sdRichcompare h v w op

def oneItem : SdRhs := .dict { size := fun _ => 1, lookup := fun _ h => (h, .ok none) }

theorem cmp_ne : see (sdRichcompare h0 0 (.sd 1) .ne) ≠ see (cmpNe h0 0 (.sd 1) .ne) := by decide +kernel
theorem cmp_raise : see (sdRichcompare h0 0 oneItem .eq) ≠ see (cmpRaise h0 0 oneItem .eq) := by decide +kernel
theorem cmp_null : see (sdRichcompare h0 4 (.sd 1) .eq) ≠ see (cmpNull h0 4 (.sd 1) .eq) := by decide +kernel
theorem cmp_order : see (sdRichcompare h0 0 (.sd 1) .lt) ≠ see (cmpOrder h0 0 (.sd 1) .lt) := by decide +kernel

/-! ## `context_dealloc` -/

/-- The pointers kept, as before gh-146011. -/
def deallocKeep (h : SdHeap) (cid : Nat) : SdHeap := { h with ctxs := upd h.ctxs cid none }
/-- Only `traps` detached. -/
def deallocHalf (h : SdHeap) (cid : Nat) : SdHeap := { h with ctxs := upd h.ctxs cid none, sds := upd h.sds (h.trapsOf cid) none }
/-- Every `SignalDict` detached. -/
def deallocAll (h : SdHeap) (cid : Nat) : SdHeap := { h with ctxs := upd h.ctxs cid none, sds := fun _ => none }

theorem dealloc_keep : look (contextDeallocH h0 0) ≠ look (deallocKeep h0 0) := by decide +kernel
theorem dealloc_half : look (contextDeallocH h0 0) ≠ look (deallocHalf h0 0) := by decide +kernel
theorem dealloc_all : look (contextDeallocH h0 0) ≠ look (deallocAll h0 0) := by decide +kernel

/-! ## `dec_from_long` -/

/-- An `mpd_qfinalize` that marks its result. -/
def finMark : MpdOp1 := fun _ d => (d, [.rounded])

/-- The sign of a digit array lost. -/
def flSign (fin : MpdOp1) (c : CContext) (v : Int) : Dec × Status :=
  if (pyLongExport v).digits.isSome then fin c (.fin false v.natAbs 0) else decFromLong fin c v
/-- Cut to 64 bits. -/
def flCut (fin : MpdOp1) (c : CContext) (v : Int) : Dec × Status := decFromLong fin c (Int.bmod v (2 ^ 64))
/-- Not finalized on the digit route. -/
def flRaw (fin : MpdOp1) (c : CContext) (v : Int) : Dec × Status :=
  if (pyLongExport v).digits.isSome then (.fin (decide (v < 0)) v.natAbs 0, []) else decFromLong fin c v
/-- Digits read most significant first. -/
def flOrder (fin : MpdOp1) (c : CContext) (v : Int) : Dec × Status :=
  match (pyLongExport v).digits with
  | some (neg, ds) => fin c (.fin neg (limbsValue ds.reverse) 0)
  | none => decFromLong fin c v

theorem fl_sign : decFromLong finMark c0 (-2 ^ 64) ≠ flSign finMark c0 (-2 ^ 64) := by rw [decFromLong_eq]; decide +kernel
theorem fl_cut : decFromLong finMark c0 (2 ^ 64) ≠ flCut finMark c0 (2 ^ 64) := by
  simp only [flCut, decFromLong_eq]; decide +kernel
theorem fl_raw : decFromLong finMark c0 (2 ^ 64) ≠ flRaw finMark c0 (2 ^ 64) := by rw [decFromLong_eq]; decide +kernel
theorem fl_order : decFromLong finMark c0 (2 ^ 64) ≠ flOrder finMark c0 (2 ^ 64) := by rw [decFromLong_eq]; decide +kernel

/-! ## `dec_as_long` -/

abbrev AsLong := CContext → Dec → Rounding → CContext × Py Int

/-- The context's rounding mode. -/
def alMode : AsLong := fun c d _ => decAsLong c d c.round
/-- `Inexact` set. -/
def alInexact : AsLong := fun c d m => ({ c with status := [.inexact, .rounded] }, (decAsLong c d m).2)
/-- The sign of a big value lost. -/
def alSign : AsLong := fun c d m => match decAsLong c d m with
  | (c, .ok i) => (c, .ok (if i < -(2 ^ 63) then -i else i))
  | r => r
/-- The two special errors exchanged. -/
def alSwap : AsLong := fun c d m => match d with
  | .nan .. => decAsLong c (.inf false) m
  | .inf _ => decAsLong c (.nan false false 0) m
  | d => decAsLong c d m

theorem al_mode : (decAsLong c1 (.fin false 19 (-1)) .ceiling).2 ≠ (alMode c1 (.fin false 19 (-1)) .ceiling).2 := by decide +kernel
theorem al_inexact : ¬ SameCtx c1 (alInexact c1 (.fin false 19 (-1)) .down).1 := fun h => by
  have := (h.2.2.2.2.2.2.2 .inexact).1 (by decide); revert this; decide
theorem al_sign : (decAsLong c1 (.fin true 1 20) .down).2 ≠ (alSign c1 (.fin true 1 20) .down).2 := by
  simp only [alSign, decAsLong_fin]; decide +kernel
theorem al_swap : (decAsLong c1 (.inf false) .down).2 ≠ (alSwap c1 (.inf false) .down).2 := by decide +kernel

/-! ## `__floor__`, `__ceil__`, `__trunc__` -/

abbrev IntFn := CContext → Dec → CContext × Py Int
abbrev FloorSpec (f : IntFn) := RefusesSpecial f ∧ RoundsWith f (fun v K r => r * K ≤ v ∧ v < (r + 1) * K)
abbrev CeilSpec (f : IntFn) := RefusesSpecial f ∧ RoundsWith f (fun v K r => (r - 1) * K < v ∧ v ≤ r * K)
abbrev TruncSpec (f : IntFn) := RefusesSpecial f ∧
  RoundsWith f (fun v K r => (0 ≤ v → r * K ≤ v ∧ v < (r + 1) * K) ∧ (v ≤ 0 → (r - 1) * K < v ∧ v ≤ r * K))

theorem ints_right : FloorSpec cDecFloor ∧ CeilSpec cDecCeil ∧ TruncSpec cDecTrunc :=
  have h := floorCeilTruncExact_proven
  ⟨⟨h.2.1, h.2.2.2.1⟩, ⟨h.2.2.1, h.2.2.2.2.1⟩, ⟨h.1, h.2.2.2.2.2.1⟩⟩

def nearest : IntFn := fun c d => decAsLong c d .halfEven
def ofContext : IntFn := fun c d => decAsLong c d c.round
/-- Always raising. -/
def refuse : IntFn := fun c d => match d with
  | .nan .. => decAsLong c d .down
  | _ => (c, .error (.overflowError "cannot convert Infinity to integer"))

/-- The int `f` gives for `-1.7`, `1.7` or `1.2`, against the clause for a negative exponent. -/
theorem spec_at {f : IntFn} {P : Int → Int → Int → Prop} (h : RoundsWith f P) (neg : Bool) (co : Nat) (r : Int)
    (hf : (f c1 (.fin neg co (-1))).2 = .ok r) : P (if neg then -(co : Int) else co) 10 r := by
  obtain ⟨r', h1, -, -, h2⟩ := h c1 neg co (-1)
  rw [hf] at h1
  cases h1
  exact h2 (by decide)

theorem floor_trunc : ¬ FloorSpec cDecTrunc := fun h => by
  have := spec_at h.2 true 17 (-1) (by decide +kernel); revert this; decide
theorem floor_ceil : ¬ FloorSpec cDecCeil := fun h => by
  have := spec_at h.2 false 12 2 (by decide +kernel); revert this; decide
theorem floor_nearest : ¬ FloorSpec nearest := fun h => by
  have := spec_at h.2 false 17 2 (by decide +kernel); revert this; decide
theorem floor_refuse : ¬ FloorSpec refuse := fun h => by obtain ⟨r, h1, -⟩ := h.2 c1 false 1 0; cases h1

theorem ceil_trunc : ¬ CeilSpec cDecTrunc := fun h => by
  have := spec_at h.2 false 12 1 (by decide +kernel); revert this; decide
theorem ceil_floor : ¬ CeilSpec cDecFloor := fun h => by
  have := spec_at h.2 false 12 1 (by decide +kernel); revert this; decide
theorem ceil_context : ¬ CeilSpec ofContext := fun h => by
  have := spec_at h.2 false 12 1 (by decide +kernel); revert this; decide

theorem trunc_floor : ¬ TruncSpec cDecFloor := fun h => by
  have := spec_at h.2 true 17 (-2) (by decide +kernel); revert this; decide
theorem trunc_ceil : ¬ TruncSpec cDecCeil := fun h => by
  have := spec_at h.2 false 12 2 (by decide +kernel); revert this; decide
theorem trunc_nearest : ¬ TruncSpec nearest := fun h => by
  have := spec_at h.2 false 17 2 (by decide +kernel); revert this; decide

/-! ## `__round__` -/

abbrev RoundFn := CContext → Dec → Option CtxArg → CContext × Py (Dec ⊕ Int)

/-- A `mpd_qquantize` that returns its second operand and `Inexact`. -/
def qzMark : MpdOp2 := fun _ _ q => (q, [.inexact])
def roundRight : RoundFn := cDecRound qzMark

/-- What can be compared. -/
def tellR (r : CContext × Py (Dec ⊕ Int)) : CContext × Option PyExc × Option Dec × Option Int :=
  match r with
  | (c, .error e) => (c, some e, none, none)
  | (c, .ok (.inl d)) => (c, none, some d, none)
  | (c, .ok (.inr i)) => (c, none, none, some i)

def roundHalfUp : RoundFn := fun c d n => match n, decAsLong c d .halfUp with
  | none, (c, .ok i) => (c, .ok (.inr i))
  | n, _ => roundRight c d n
/-- `1E+n`. -/
def roundPlus : RoundFn := fun c d n => cDecRound (fun c d q => qzMark c d (match q with
  | .fin s co e => .fin s co (-e)
  | q => q)) c d n
/-- The conditions of `mpd_qquantize` dropped. -/
def roundDrop : RoundFn := fun c d n => cDecRound (fun c d q => ((qzMark c d q).1, [])) c d n
/-- `None` read as absent. -/
def roundNone : RoundFn := fun c d n => match n with
  | some .none => roundRight c d none
  | n => roundRight c d n

theorem round_halfUp : tellR (roundRight c1 (.fin false 25 (-1)) none) ≠ tellR (roundHalfUp c1 (.fin false 25 (-1)) none) := by
  decide +kernel
theorem round_plus : tellR (roundRight c1 (.fin false 25 (-1)) (some (.int 1))) ≠
    tellR (roundPlus c1 (.fin false 25 (-1)) (some (.int 1))) := by decide +kernel
theorem round_drop : tellR (roundRight c1 (.fin false 25 (-1)) (some (.int 1))) ≠
    tellR (roundDrop c1 (.fin false 25 (-1)) (some (.int 1))) := by decide +kernel
theorem round_none : tellR (roundRight c1 (.fin false 25 (-1)) (some .none)) ≠
    tellR (roundNone c1 (.fin false 25 (-1)) (some .none)) := by decide +kernel

/-! ## `as_integer_ratio` -/

abbrev RatioFn := CContext → Dec → CContext × Py (Int × Int)

/-- Not reduced. -/
def ratioRaw : RatioFn := fun c d => match d with
  | .fin neg co e => (c, .ok ((if neg then -(co : Int) else co) * 10 ^ e.toNat, 10 ^ (-e).toNat))
  | d => cDecRatio c d
/-- The sign on the denominator. -/
def ratioSign : RatioFn := fun c d => match cDecRatio c d with
  | (c, .ok (n, k)) => (c, .ok (if n < 0 then (-n, -k) else (n, k)))
  | r => r
/-- The texts of `int(d)`. -/
def ratioText : RatioFn := fun c d => match d with
  | .fin .. => cDecRatio c d
  | d => match decAsLong c d .down with
    | (c, .error e) => (c, .error e)
    | (c, .ok i) => (c, .ok (i, 1))

theorem ratio_raw : (cDecRatio c1 (.fin false 25 (-1))).2 ≠ (ratioRaw c1 (.fin false 25 (-1))).2 := by decide +kernel
theorem ratio_sign : (cDecRatio c1 (.fin true 25 (-1))).2 ≠ (ratioSign c1 (.fin true 25 (-1))).2 := by decide +kernel
theorem ratio_text : (cDecRatio c1 (.inf true)).2 ≠ (ratioText c1 (.inf true)).2 := by decide +kernel

/-! ## `__format__` -/

/-- The C locale; `warn` raises. -/
def wErr : FmtWorld where
  warn _ _ := .error (.named "DeprecationWarning" "Format specifier 'N' is deprecated and slated for removal in Python 3.18")
  locale := ⟨[46], [], []⟩
  dotsep s := .ok s
  cached := true
  imp := .ok ()
  charMax := 127
  pyLocale := ⟨[], [], [46]⟩
def wOk : FmtWorld := { wErr with warn := fun _ _ => .ok () }

abbrev FmtFn := FmtWorld → CContext → Dec → List Nat → FmtOverride → Py (List Nat)
def fmtRight : FmtFn := fun W => cDecFormat W mpdQformatSpec

/-- The text dropped. -/
def fmtEmpty : FmtFn := fun W c d s o => (fmtRight W c d s o).map (fun _ => [])
/-- No warning. -/
def fmtSilent : FmtFn := fun W => fmtRight { W with warn := fun _ _ => .ok () }
/-- `override` ignored. -/
def fmtNoOverride : FmtFn := fun W c d s _ => fmtRight W c d s .absent
/-- The `_` of a NUL fill left in the text. -/
def fmtUnderscore : FmtFn := fun W c d s o => fmtRight W c d (match s with
  | 0 :: r => cp '_' :: r
  | s => s) o
/-- ROUND_HALF_EVEN whatever the context. -/
def fmtHalfEven : FmtFn := fun W c => fmtRight W { c with round := .halfEven }

def spec (s : String) : List Nat := s.toList.map cp

theorem fmt_empty : fmtRight wOk c0 (.fin true 25 (-1)) [] .absent ≠ fmtEmpty wOk c0 (.fin true 25 (-1)) [] .absent := by
  decide +kernel
theorem fmt_silent : fmtRight wErr c0 (.fin false 1 0) (spec "N") .absent ≠ fmtSilent wErr c0 (.fin false 1 0) (spec "N") .absent := by
  decide +kernel
theorem fmt_noOverride : fmtRight wOk c0 (.fin false 1 0) (spec "f") .notDict ≠
    fmtNoOverride wOk c0 (.fin false 1 0) (spec "f") .notDict := by decide +kernel
theorem fmt_underscore : fmtRight wOk c0 (.fin false 1 0) (0 :: spec ">3") .absent ≠
    fmtUnderscore wOk c0 (.fin false 1 0) (0 :: spec ">3") .absent := by decide +kernel
theorem fmt_halfEven : fmtRight wOk c1 (.fin false 19 (-1)) (spec ".0f") .absent ≠
    fmtHalfEven wOk c1 (.fin false 19 (-1)) (spec ".0f") .absent := by decide +kernel

/-! ### The locale's strings -/

/-- `dotsep_as_utf8` for a Latin-1 locale: one byte `>= 128` decoded, anything longer refused. -/
def wLatin : FmtWorld := { wErr with dotsep := fun s => match s with
  | [b] => .ok [0xc0 + b / 64, 0x80 + b % 64]
  | s => .error (.valueError (if s.length = 2 then "two" else "invalid")) }

def sepSpec (dot sep : List Nat) : MpdSpec := ⟨0, none, 103, 62, 45, dot, sep, [3, 3], [32]⟩

/-- Both strings passed on as `localeconv()` gave them. -/
def sepRaw : FmtWorld → MpdSpec → Py MpdSpec := fun _ sp => .ok sp
/-- `thousands_sep` never decoded. -/
def sepDotOnly : FmtWorld → MpdSpec → Py MpdSpec := fun W sp =>
  (fmtSeparators W .absent { sp with sep := [] }).map fun r => { r with sep := sp.sep }
/-- The two answers exchanged. -/
def sepSwap : FmtWorld → MpdSpec → Py MpdSpec := fun W sp =>
  (fmtSeparators W .absent sp).map fun r => { r with dot := r.sep, sep := r.dot }
/-- `thousands_sep` decoded first. -/
def sepFirst : FmtWorld → MpdSpec → Py MpdSpec := fun W sp =>
  (fmtSeparators W .absent { sp with dot := sp.sep, sep := sp.dot }).map fun r => { r with dot := r.sep, sep := r.dot }
/-- A refusal swallowed, the string kept. -/
def sepSwallow : FmtWorld → MpdSpec → Py MpdSpec := fun W sp =>
  match fmtSeparators W .absent sp with
  | .error _ => .ok sp
  | r => r

/-- The point `0xb7` and the separator `0xa0` become the UTF-8 of U+00B7 and U+00A0. -/
theorem latin_ok (f : FmtWorld → MpdSpec → Py MpdSpec) (h : LocaleSeparators f) :
    f wLatin (sepSpec [0xb7] [0xa0]) = .ok (sepSpec [0xc2, 0xb7] [0xc2, 0xa0]) :=
  (h wLatin (sepSpec [0xb7] [0xa0])).2.2 _ _ (.inr ⟨rfl, [0xc2, 0xb7], rfl, rfl⟩) (.inr ⟨rfl, [0xc2, 0xa0], rfl, rfl⟩)
/-- Both refused: the point's error. -/
theorem latin_err (f : FmtWorld → MpdSpec → Py MpdSpec) (h : LocaleSeparators f) :
    f wLatin (sepSpec [1, 2, 3] [1, 2]) = .error (.valueError "invalid") :=
  (h wLatin (sepSpec [1, 2, 3] [1, 2])).1 _ rfl rfl

theorem sep_raw : ¬ LocaleSeparators sepRaw := fun h => absurd (latin_ok _ h) (by decide +kernel)
theorem sep_dotOnly : ¬ LocaleSeparators sepDotOnly := fun h => absurd (latin_ok _ h) (by decide +kernel)
theorem sep_swap : ¬ LocaleSeparators sepSwap := fun h => absurd (latin_ok _ h) (by decide +kernel)
theorem sep_first : ¬ LocaleSeparators sepFirst := fun h => absurd (latin_err _ h) (by decide +kernel)
theorem sep_swallow : ¬ LocaleSeparators sepSwallow := fun h => absurd (latin_err _ h) (by decide +kernel)

end PyLean.Decimal.CWrong

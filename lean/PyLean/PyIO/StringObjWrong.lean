import PyLean.PyIO.StringObjProps

/-!
Wrong bodies for the C `io.StringIO` that `StringObjCalls` and `StringIODeallocOrder` reject: at least three for each function,
most of them bodies that a review found to pass the older statements. Each is `SXY.step` with one call changed, and a short program
that shows it.
-/

namespace PyLean.PyIO

open PyLean

namespace SXY

open SX SL SLY
open IOProto (cut200)

/-! ## The precondition can be decided -/

instance (a : L) (o : XOp) : Decidable (SL.Small0 a o) := by
  cases o with
  | write s =>
    exact decidable_of_iff (a.text.length < 2 ^ 53 ∧ a.text.length + (decode a.cfg s).2.length < 2 ^ 53) (by simp [SL.Small0])
  | _ => exact decidable_of_iff (a.text.length < 2 ^ 53) (by simp [SL.Small0])

instance decHook : (a : L) → (h : List HOp) → Decidable (SL.HookFits a h)
  | a, [] => inferInstanceAs (Decidable (a.text.length < 2 ^ 53))
  | a, h :: t => by
    have := decHook (SL.stepWith (fun a _ => a) a h.toX).1 t
    exact inferInstanceAs (Decidable (SL.Small0 a h.toX ∧ SL.HookFits (SL.stepWith (fun a _ => a) a h.toX).1 t))

instance (a : L) (i : IArg) : Decidable (ArgFits a i) := by
  cases i <;> unfold ArgFits <;> infer_instance

/-- Programs whose calls of the older model take no objects. -/
def Plain : YOp → Bool
  | .base (.readline (.index _ _)) => false
  | _ => true

/-- A check that implies `SLY.Small`. -/
def smallB (l : LY) : YOp → Bool
  | .base o => Plain (.base o) && decide (SL.Small0 l.a o)
  | .seek p w => decide (l.a.text.length < 2 ^ 53) && decide (ArgFits l.a p) &&
      match w with
      | none => true
      | some w => decide (ArgFits (index l.a p).1 w)
  | .read a => decide (l.a.text.length < 2 ^ 53 ∧ ArgFits l.a a)
  | .truncate a => decide (l.a.text.length < 2 ^ 53 ∧ ArgFits l.a a ∧
      (l.a.ok = true → l.a.closed = false → (index l.a a).1.ok = true ∧ (index l.a a).1.closed = false))
  | .next h _ => decide (l.a.text.length < 2 ^ 53 ∧ SL.HookFits l.a h)
  | .setstate (.tuple _ (i0 :: i1 :: _)) => decide ((init l.a (some i0) (some i1)).1.text.length < 2 ^ 53 ∧ i0.text.length < 2 ^ 53)
  | _ => decide (l.a.text.length < 2 ^ 53)

theorem smallB_spec {l : LY} {o : YOp} (h : smallB l o = true) : SLY.Small l o := by
  cases o with
  | base o =>
    simp only [smallB, Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨h.2, fun hook r e => ?_⟩
    subst e
    exact absurd h.1 (by simp [Plain])
  | seek p w =>
    simp only [smallB, Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨h.1.1, h.1.2, fun w' e => ?_⟩
    subst e
    simpa using h.2
  | read a => simpa [smallB, SLY.Small] using h
  | truncate a =>
    simp only [smallB, decide_eq_true_eq] at h
    exact h
  | next k r => simpa [smallB, SLY.Small] using h
  | setstate s =>
    revert h
    unfold smallB SLY.Small
    split <;> simp_all
  | _ => simpa [smallB, SLY.Small] using h

def fitsB : LY → List YOp → Bool
  | _, [] => true
  | l, o :: os => smallB l o && fitsB (SLY.step l o).1 os

theorem fitsB_spec : ∀ (ops : List YOp) (l : LY), fitsB l ops = true → SLY.Fits l ops
  | [], _, _ => trivial
  | o :: os, l, h => by
    simp only [fitsB, Bool.and_eq_true] at h
    exact ⟨smallB_spec h.1, fitsB_spec os _ h.2⟩

/-- `st` is refuted by a program. -/
theorem rejected {st : Alloc → Y → YOp → Y × Py YVal} (exact : Bool) (ops : List YOp)
    (h : (fitsB (LY.new "S" exact) ops &&
      !decide (run (st noFail) noFail "S" exact ops = .ok (SLY.runOps (LY.new "S" exact) ops))) = true) : ¬Calls st := by
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
  exact fun c => h.2 (c "S" exact ops (fitsB_spec _ _ h.1))

def new (s : List Nat) : YOp := .init (some (.str s)) none
def value : YOp := .base .getvalue
/-- An object whose `__index__` writes `b`, then returns 0. -/
def writer : IArg := .index "I" "I" [.write [98]] (.val 0)
def closer : IArg := .index "I" "I" [.close] (.val 0)
def boom : IArg := .index "I" "I" [] (.raise (.valueError "boom"))

/-! ## `read` -/

/-- The flags before the size; the size taken as -1 when it has no index; no effects of `__index__`; `__index__`'s exception
replaced. -/
theorem read_wrong :
    ¬Calls (fun A y o => match o with
      | .read a => if !y.x.ok then (y, .error uninitErr) else if y.x.closed then (y, .error SC.closedErr) else step A y (.read a)
      | o => step A y o) ∧
    ¬Calls (fun A y o => match o with
      | .read (.noIndex _) => step A y (.read .none)
      | o => step A y o) ∧
    ¬Calls (fun A y o => match o with
      | .read a => (match convOpt A y.x a with
        | (_, .error e) => (y, .error e)
        | (_, .ok n) => step A y (.read (.int "int" n)))
      | o => step A y o) ∧
    ¬Calls (fun A y o => match o with
      | .read (.index _ _ _ (.raise _)) => (y, .error (.typeError "argument should be integer or None, not 'I'"))
      | o => step A y o) :=
  ⟨rejected true [.read (.noIndex "float")] (by decide +kernel), rejected true [new [97], .read (.noIndex "float")] (by decide +kernel),
    rejected true [new [97], .read writer, value] (by decide +kernel), rejected true [new [97], .read boom] (by decide +kernel)⟩

/-! ## `seek` -/

/-- The flags before the arguments; `whence` converted first; `whence` with the range of `pos`; the end of the stream taken before
`__index__` runs. -/
theorem seek_wrong :
    ¬Calls (fun A y o => match o with
      | .seek p w => if y.x.closed then (y, .error SC.closedErr) else step A y (.seek p w)
      | o => step A y o) ∧
    ¬Calls (fun A y o => match o with
      | .seek p (some w) => (match convert argCInt A y.x w with
        | (x, .error e) => ({ y with x := x }, .error e)
        | (x, .ok w) => step A { y with x := x } (.seek p (some (.int "int" w))))
      | o => step A y o) ∧
    ¬Calls (fun A y o => match o with
      | .seek p (some w) => (match convert argSsize A y.x w with
        | (x, .error e) => ({ y with x := x }, .error e)
        | (x, .ok w) => step A { y with x := x } (.seek p (some (.int "int" (if w > 2 then 3 else w)))))
      | o => step A y o) ∧
    ¬Calls (fun A y o => match o with
      | .seek p (some w) => (match convert argCInt A y.x w with
        | (x, .error e) => ({ y with x := x }, .error e)
        | (x, .ok w) => if w = 2 then ({ y with x := { x with pos := y.x.size } }, .ok (.val (.int y.x.size)))
          else step A { y with x := x } (.seek p (some (.int "int" w))))
      | o => step A y o) :=
  ⟨rejected true [new [97], .base .close, .seek (.noIndex "float") none] (by decide +kernel),
    rejected true [new [97], .seek (.noIndex "float") (some (.noIndex "str"))] (by decide +kernel),
    rejected true [new [97], .seek (.int "int" 0) (some (.int "int" (2 ^ 31)))] (by decide +kernel),
    rejected true [new [97], .seek (.int "int" 0) (some (.index "I" "I" [.seek 1, .write [98]] (.val 2)))] (by decide +kernel)⟩

/-! ## `truncate` -/

/-- A value where `__index__` raised; the effects of `__index__` undone; the size of the text read before the conversion; the
conversion before the flags. -/
theorem truncate_wrong :
    ¬Calls (fun A y o => match o with
      | .truncate (.index _ _ _ (.raise _)) => (y, .ok (.val (.int 0)))
      | o => step A y o) ∧
    ¬Calls (fun A y o => match o with
      | .truncate (.index _ _ _ (.val v)) => step A y (.truncate (.int "int" v))
      | o => step A y o) ∧
    ¬Calls (fun A y o => match o with
      | .truncate (.index a b h (.val v)) =>
        if v < y.x.size then step A y (.truncate (.index a b h (.val v)))
        else ({ y with x := runHook A y.x h }, .ok (.val (.int v)))
      | o => step A y o) ∧
    ¬Calls (fun A y o => match o with
      | .truncate a => (match convert asLong A y.x a with
        | (x, .error e) => ({ y with x := x }, .error e)
        | (x, .ok v) => step A { y with x := x } (.truncate (.int "int" v)))
      | o => step A y o) :=
  ⟨rejected true [new [97], .truncate boom] (by decide +kernel),
    rejected true [new [97], .truncate (.index "I" "I" [.seek 1, .write [98]] (.val 2)), value] (by decide +kernel),
    rejected true [new [97], .truncate (.index "I" "I" [.seek 1, .write [98]] (.val 1)), value] (by decide +kernel),
    rejected true [.truncate (.noIndex "float")] (by decide +kernel)⟩

/-! ## `write` -/

/-- The type before `CHECK_INITIALIZED`; `CHECK_CLOSED` before the type; the type name cut. -/
theorem write_wrong :
    ¬Calls (fun A y o => match o with
      | .writeObj t => (y, .error (.typeError s!"string argument expected, got '{t}'"))
      | o => step A y o) ∧
    ¬Calls (fun A y o => match o with
      | .writeObj t => if y.x.closed then (y, .error SC.closedErr) else step A y (.writeObj t)
      | o => step A y o) ∧
    ¬Calls (fun A y o => match o with
      | .writeObj t => step A y (.writeObj (cut200 t))
      | o => step A y o) :=
  ⟨rejected true [.writeObj "int"] (by decide +kernel), rejected true [new [], .base .close, .writeObj "int"] (by decide +kernel),
    rejected true [new [], .writeObj (String.ofList (List.replicate 201 'T'))] (by decide +kernel)⟩

/-! ## `__next__` -/

/-- An overriding `readline` ignored; its result not checked; `''` returned; the override used for the exact type; its effects
lost. -/
theorem next_wrong :
    ¬Calls (fun A y o => match o with
      | .next _ _ => step A y (.base .next)
      | o => step A y o) ∧
    ¬Calls (fun A y o => match o with
      | .next h (.other _) => step A y (.next h (.str [97]))
      | o => step A y o) ∧
    ¬Calls (fun A y o => match o with
      | .next _ (.str []) => (y, .ok (.val (.str [])))
      | o => step A y o) ∧
    ¬Calls (fun A y o => match o with
      | .next h r => let z := step A { y with x := { y.x with exact := false } } (.next h r)
        ({ z.1 with x := { z.1.x with exact := y.x.exact } }, z.2)
      | o => step A y o) ∧
    ¬Calls (fun A y o => match o with
      | .next _ r => step A y (.next [] r)
      | o => step A y o) :=
  ⟨rejected false [new [97], .next [] (.str [98])] (by decide +kernel), rejected false [new [97], .next [] (.other "int")] (by decide +kernel),
    rejected false [new [97], .next [] (.str [])] (by decide +kernel), rejected true [new [97], .next [] (.str [98])] (by decide +kernel),
    rejected false [new [97], .next [.write [98]] (.str [99]), value] (by decide +kernel)⟩

/-! ## `__init__` -/

/-- The value tested before `newline`; the type names not cut; a refusal that closes the stream or empties it. -/
theorem init_wrong :
    ¬Calls (fun A y o => match o with
      | .init (some (.other t)) _ => (y, .error (.typeError s!"initial_value must be str or None, not {cut200 t}"))
      | o => step A y o) ∧
    ¬Calls (fun A y o => match o with
      | .init v (some (.other t)) => if v = none then (y, .error (.typeError s!"newline must be str or None, not {t}"))
        else step A y (.init v (some (.other t)))
      | o => step A y o) ∧
    ¬Calls (fun A y o => match o with
      | .init v n => let r := step A y (.init v n)
        match r.2 with
        | .error _ => ({ r.1 with x := { r.1.x with ok := false } }, r.2)
        | .ok _ => r
      | o => step A y o) ∧
    ¬Calls (fun A y o => match o with
      | .init (some .none) n => step A y (.init (some (.str [78])) n)
      | o => step A y o) :=
  ⟨rejected true [.init (some (.other "int")) (some (.other "float"))] (by decide +kernel),
    rejected true [.init none (some (.other (String.ofList (List.replicate 201 'T'))))] (by decide +kernel),
    rejected true [new [97], .init none (some (.other "int")), value] (by decide +kernel),
    rejected true [.init (some .none) none, value] (by decide +kernel)⟩

/-! ## `readable`, `writable`, `seekable` -/

/-- One of the three questions with another body `f`. -/
def ask (which : YOp) (f : Alloc → Y → Y × Py YVal) (A : Alloc) (y : Y) (o : YOp) : Y × Py YVal :=
  if o = which then f A y else step A y o

theorem ask_wrong (q : YOp) (hq : q = .readable ∨ q = .writable ∨ q = .seekable) :
    ¬Calls (ask q fun _ y => if y.x.closed then (y, .error SC.closedErr) else (y, .ok (.val (.bool true)))) ∧
    ¬Calls (ask q fun _ y => if y.x.closed then (y, .error SC.closedErr) else if !y.x.ok then (y, .error uninitErr)
      else (y, .ok (.val (.bool true)))) ∧
    ¬Calls (ask q fun _ y => if !y.x.ok then (y, .error uninitErr) else (y, .ok (.val (.bool true)))) ∧
    ¬Calls (ask q fun _ y => if !y.x.ok then (y, .error uninitErr) else if y.x.closed then
      (y, .error (.valueError "I/O operation on closed file.")) else (y, .ok (.val (.bool true)))) ∧
    ¬Calls (ask q fun A y => ({ y with x := { y.x with pos := 0 } }, (step A y q).2)) := by
  rcases hq with rfl | rfl | rfl
  · refine ⟨rejected true [.readable] ?_, rejected true [.base .close, .readable] ?_, rejected true [new [], .base .close, .readable] ?_,
      rejected true [new [], .base .close, .readable] ?_, rejected true [new [97], .base (.seek 1 0), .readable, .base .tell] ?_⟩ <;>
      decide +kernel
  · refine ⟨rejected true [.writable] ?_, rejected true [.base .close, .writable] ?_, rejected true [new [], .base .close, .writable] ?_,
      rejected true [new [], .base .close, .writable] ?_, rejected true [new [97], .base (.seek 1 0), .writable, .base .tell] ?_⟩ <;>
      decide +kernel
  · refine ⟨rejected true [.seekable] ?_, rejected true [.base .close, .seekable] ?_, rejected true [new [], .base .close, .seekable] ?_,
      rejected true [new [], .base .close, .seekable] ?_, rejected true [new [97], .base (.seek 1 0), .seekable, .base .tell] ?_⟩ <;>
      decide +kernel

/-! ## `__getstate__` and `__setstate__` -/

/-- No initialized check; an empty dict where there is none; the dict left out; the newline left out; position 0. -/
theorem getstate_wrong :
    ¬Calls (fun A y o => match o with
      | .getstate => if y.x.closed then (y, .error SC.closedErr) else if !y.x.ok then (y, .ok (.state [] none 0 none)) else step A y .getstate
      | o => step A y o) ∧
    ¬Calls (fun A y o => match o with
      | .getstate => step A { y with dict := some (y.dict.getD ⟨0, []⟩) } .getstate
      | o => step A y o) ∧
    ¬Calls (fun A y o => match o with
      | .getstate => let r := step A { y with dict := none } .getstate
        ({ r.1 with dict := y.dict }, r.2)
      | o => step A y o) ∧
    ¬Calls (fun A y o => match o with
      | .getstate => (match step A y .getstate with
        | (y, .ok (.state t _ p d)) => (y, .ok (.state t none p d))
        | r => r)
      | o => step A y o) ∧
    ¬Calls (fun A y o => match o with
      | .getstate => (match step A y .getstate with
        | (y, .ok (.state t n _ d)) => (y, .ok (.state t n 0 d))
        | r => r)
      | o => step A y o) :=
  ⟨rejected true [.getstate] (by decide +kernel), rejected true [new [], .getstate] (by decide +kernel),
    rejected true [new [], .setattr 1 2, .getstate] (by decide +kernel), rejected true [new [], .getstate] (by decide +kernel),
    rejected true [new [97], .base (.seek 1 0), .getstate] (by decide +kernel)⟩

/-- A state: text, newline, position, dict. -/
def st4 (t : Itm) (n : Itm) (p : Int) (d : Itm) : StateArg := .tuple "tuple" [t, n, .int "int" p, d]

/-- An initialized check; exactly four items; item 1 dropped; the text translated a second time; a refused position undoing the
new text; the dict replaced instead of merged; a copy of the dict installed; a merge that fails doing nothing. -/
theorem setstate_wrong :
    ¬Calls (fun A y o => match o with
      | .setstate s => if !y.x.ok then (y, .error uninitErr) else step A y (.setstate s)
      | o => step A y o) ∧
    ¬Calls (fun A y o => match o with
      | .setstate (.tuple t (a :: b :: c :: d :: e :: r)) =>
        (y, .error (.typeError s!"{cut200 y.tp}.__setstate__ argument should be 4-tuple, got {cut200 (StateArg.tuple t (a :: b :: c :: d :: e :: r)).tp}"))
      | o => step A y o) ∧
    ¬Calls (fun A y o => match o with
      | .setstate (.tuple t (a :: _ :: r)) => step A y (.setstate (.tuple t (a :: .str [10] :: r)))
      | o => step A y o) ∧
    ¬Calls (fun A y o => match o with
      | .setstate (.tuple t (a :: b :: r)) =>
        let z := step A y (.setstate (.tuple t (a :: b :: r)))
        let w := initY A y.x (some a) (some b)
        ({ z.1 with x := { w.1 with pos := z.1.x.pos } }, z.2)
      | o => step A y o) ∧
    ¬Calls (fun A y o => match o with
      | .setstate s => (match step A y (.setstate s) with
        | (_, .error e) => (y, .error e)
        | r => r)
      | o => step A y o) ∧
    ¬Calls (fun A y o => match o with
      | .setstate (.tuple t (a :: b :: c :: .dict p d f :: r)) =>
        step A { y with dict := none } (.setstate (.tuple t (a :: b :: c :: .dict p d f :: r)))
      | o => step A y o) ∧
    ¬Calls (fun A y o => match o with
      | .setstate (.tuple t (a :: b :: c :: .dict p d f :: r)) =>
        step A y (.setstate (.tuple t (a :: b :: c :: .dict p { d with id := 0 } f :: r)))
      | o => step A y o) :=
  ⟨rejected true [.setstate (st4 (.str [97]) .none 0 .none)] (by decide +kernel),
    rejected true [.setstate (.tuple "tuple" [.none, .none, .int "int" 0, .none, .none])] (by decide +kernel),
    rejected true [.setstate (st4 .none .none 0 .none), .getstate] (by decide +kernel),
    rejected true [.setstate (st4 (.str [13, 10]) .none 0 .none), value] (by decide +kernel),
    rejected true [new [97], .setstate (st4 (.str [98]) .none (-1) .none), value] (by decide +kernel),
    rejected true [.setattr 1 2, .setstate (st4 .none .none 0 (.dict "dict" ⟨5, [(3, 4)]⟩ none)), .vars] (by decide +kernel),
    rejected true [.setstate (st4 .none .none 0 (.dict "dict" ⟨5, [(3, 4)]⟩ none)), .vars] (by decide +kernel)⟩

/-! ## `stringio_dealloc` -/

/-- The callbacks before the dict; no callbacks; the oldest first; a stop at the first exception. -/
theorem dealloc_wrong :
    ¬DeallocSpec (fun h dict wl w =>
      let r := Share.ftClearWeakrefsB wl w
      (h.dropType ((dict.map h.clearDict).getD id r.1), r.2)) ∧
    ¬DeallocSpec (fun h dict _ w => (h.dropType ((dict.map h.clearDict).getD id w), [])) ∧
    ¬DeallocSpec (fun h dict wl w => stringioDealloc h dict wl.reverse w) ∧
    ¬DeallocSpec (fun h dict wl w =>
      let r := stringioDealloc h dict wl w
      (r.1, r.2.take 1)) ∧
    ¬DeallocSpec (fun h _ wl w => stringioDealloc h none wl w) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> exact absurd h.2.1 (by decide +kernel)

end SXY

end PyLean.PyIO

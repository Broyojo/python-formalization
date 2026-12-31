import PyLean.CoreLibs.Exs.Model
import PyLean.CoreLibs.Gal.Laws

/-! What each of these functions of Python/errors.c gives, for each state and each outside (CPython 3.15.2) -/

namespace PyLean.CoreLibs.Exs

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt
open PyLean.CoreLibs.Gal (Made Rec)
open PyLean.CoreLibs.Osv (u8)

structure Fns where
  setRaised : ∀ {O S : Type}, World O S → Option O → P O S Unit
  getRaised : ∀ {O S : Type}, World O S → P O S (Option O)
  occurred : ∀ {O S : Type}, World O S → St O S → Option O
  topmost : ∀ {O S : Type}, World O S → St O S → Nat × Option O
  note : ∀ {O S : Type}, World O S → O → Option O → P O S (Option O)
  create : ∀ {O S : Type} [DecidableEq O], World O S → O → Option O → P O S (Option O)
  restore : ∀ {O S : Type} [DecidableEq O], World O S → Option O → Option O → Option O → P O S Unit
  setObject : ∀ {O S : Type} [DecidableEq O], World O S → O → Option O → P O S Unit
  clear : ∀ {O S : Type} [DecidableEq O], World O S → P O S Unit
  fetch : ∀ {O S : Type}, World O S → P O S (Option O × Option O × Option O)
  setKeyError : ∀ {O S : Type} [DecidableEq O], World O S → O → P O S Unit
  setNone : ∀ {O S : Type} [DecidableEq O], World O S → O → P O S Unit
  setString : ∀ {O S : Type} [DecidableEq O], World O S → O → List Nat → P O S Unit
  setLocale : ∀ {O S : Type} [DecidableEq O], World O S → O → List Nat → P O S Unit
  format : ∀ {O S : Type} [DecidableEq O], World O S → O → List (Pc O) → P O S (Option O)
  badArgument : ∀ {O S : Type} [DecidableEq O], World O S → P O S Int
  noMemory : ∀ {O S : Type}, World O S → P O S (Option O)
  badCallAt : ∀ {O S : Type} [DecidableEq O], World O S → List Nat → Int → P O S Unit
  badCall : ∀ {O S : Type} [DecidableEq O], World O S → P O S Unit
  given : ∀ {O S : Type} [DecidableEq O], World O S → Nat → Option O → Option O → P O S Bool
  matches' : ∀ {O S : Type} [DecidableEq O], World O S → Nat → Option O → P O S Bool
  normalize : ∀ {O S : Type} [DecidableEq O], World O S → Nat → Option O → Option O → Option O → P O S (Option O × Option O × Option O)
  excType : ∀ {O S : Type} [DecidableEq O], World O S → Option O → St O S → O
  excTb : ∀ {O S : Type} [DecidableEq O], World O S → Option O → St O S → O
  excInfo : ∀ {O S : Type} [DecidableEq O], World O S → St O S → O × Option O × O
  handled : ∀ {O S : Type} [DecidableEq O], World O S → St O S → Option O
  setHandled : ∀ {O S : Type} [DecidableEq O], World O S → Option O → P O S Unit
  setExcInfo : ∀ {O S : Type} [DecidableEq O], World O S → Option O → Option O → Option O → P O S Unit
  excTuple : ∀ {O S : Type} [DecidableEq O], World O S → Option O → P O S O
  chain1 : ∀ {O S : Type} [DecidableEq O], World O S → Option O → P O S Unit
  chain : ∀ {O S : Type} [DecidableEq O], World O S → Nat → Option O → Option O → Option O → P O S Unit
  chainItem : ∀ {O S : Type} [DecidableEq O], World O S → P O S Unit
  formatCause : ∀ {O S : Type} [DecidableEq O], World O S → O → List (Pc O) → P O S (Option O)
  formatNote : ∀ {O S : Type} [DecidableEq O], World O S → List (Pc O) → P O S Unit
def fns : Fns where
  setRaised := setRaised_
  getRaised := getRaised_
  occurred := occurred_
  topmost := topmost_
  note := note_
  create := create_
  restore := restore_
  setObject := setObject_
  clear := clear_
  fetch := fetch_
  setKeyError := setKeyError_
  setNone := setNone_
  setString := setString_
  setLocale := setLocale_
  format := format_
  badArgument := badArgument_
  noMemory := noMemory_
  badCallAt := badCallAt_
  badCall := badCall_
  given := given_
  matches' := matches_
  normalize := normalize_
  excType := excType_
  excTb := excTb_
  excInfo := excInfo_
  handled := handled_
  setHandled := setHandled_
  setExcInfo := setExcInfo_
  excTuple := excTuple_
  chain1 := chain1_
  chain := chain_
  chainItem := chainItem_
  formatCause := formatCause_
  formatNote := formatNote_

section
variable {O S α β : Type}
abbrev R (O S α : Type) := Res Empty (St O S) α
/-- A call into the outside: N when it raises, with that exception set; K when it answers. -/
def Call (r : Except O α × St O S) (N : St O S → Prop) (K : α → St O S → Prop) : Prop := match r with | (.error e, s) => N { s with cur := some e } | (.ok a, s) => K a s
/-- The state s with the exception e set, or none -/
def St.set (s : St O S) (e : Option O) : St O S := { s with cur := e }
/-- The place i in the stack of handled exceptions, with the value e: the first one that is not NULL, or the last place -/
def TopAt (s : St O S) (i : Nat) (e : Option O) : Prop := (s.top :: s.below)[i]? = some e ∧ (∀ j < i, (s.top :: s.below)[j]? = some none) ∧ (e = none → i = s.below.length)
/-- The n-th context of c: c itself for 0 -/
def up (ctx : O → Option O) (c : O) : Nat → Option O
  | 0 => some c
  | n + 1 => (up ctx c n).bind ctx
/-- How the chain of contexts that begins with c is cut before v: the first exception of it whose context is v loses it; when there is none, and the chain ends or comes back to an exception that it has passed, nothing changes. -/
def CutTo [DecidableEq O] (v c : O) (s s' : St O S) : Prop :=
  (∃ n o, up s.ctx c n = some o ∧ s.ctx o = some v ∧ (∀ m < n, up s.ctx c (m + 1) ≠ some v) ∧ s' = { s with ctx := fun a => if a = o then none else s.ctx a }) ∨
  ((∀ m, up s.ctx c (m + 1) ≠ some v) ∧ (∃ i j, i < j ∧ (up s.ctx c j = none ∨ up s.ctx c i = up s.ctx c j)) ∧ s' = s)
/-- The class t called with v: with nothing for NULL and None, with its items for a tuple, else with v alone -/
def Called (W : World O S) (t : O) (v : Option O) (s : St O S) (r : Except O O × St O S) : Prop :=
  (v = none ∨ v = some W.none → r = W.callNoArgs t s) ∧ (∀ x, v = some x → x ≠ W.none → (W.isTuple x s = true → r = W.callTuple t x s) ∧ (W.isTuple x s = false → r = W.callOne t x s))
/-- A traceback b, when there is one, is given to v, and v is set; when v does not take it, the exception of that is set. -/
def PutAt (W : World O S) (v : O) (b : Option O) (s : St O S) (y : R O S Unit) : Prop :=
  Opt b (y = (.ok (), s.set (some v))) fun b => Call (W.setTb v b s) (fun s => y = (.ok (), s)) fun _ s => y = (.ok (), s.set (some v))
section
variable (W : World O S) (Q : O × Option O → St O S → R O S Unit → Prop)
/-- _PyErr_FormatV(): Q says what _PyErr_SetObject() gives. -/
def FormatAt (exc : O) (f : List (Pc O)) (s : St O S) (y : R O S Unit) : Prop := Call (W.fmt f (s.set none)) (fun s => y = (.ok (), s)) fun t s => Q (exc, some t) s y
def CreateAt (t : O) (v : Option O) (s : St O S) (y : R O S (Option O)) : Prop := ∀ r, Called W t v s r →
  Call r (fun s => y = (.ok none, s)) fun e s => (W.isExc e s = true → y = (.ok (some e), s)) ∧
    (W.isExc e s = false → Behind (FormatAt W Q W.typeError [.t "calling ", .R t, .t (" should have returned an instance of BaseException, not " ++ W.tpName (W.typeOf e s) s)] s) y fun _ s => y = (.ok none, s))
def RestoreAt (t v b : Option O) (s : St O S) (y : R O S Unit) : Prop := Opt t (y = (.ok (), s.set none)) fun t =>
  (∀ x, v = some x → W.typeOf x s = t → PutAt W x b s y) ∧
  ((∀ x, v = some x → W.typeOf x s ≠ t) → Behind (CreateAt W Q t v s) y fun r s => Opt r (y = (.ok (), s)) fun e => PutAt W e b s y)
/-- The note for an exception that could not be made: with str() of repr(val), with <unknown> for a repr() that raises, and without args when that fails too -/
def NoteAt (exc : O) (val : Option O) (s : St O S) (y : R O S (Option O)) : Prop :=
  let last (r : Except O O × St O S) := Call r (fun s => y = (.ok none, s)) fun n s => y = (.ok (some n), s)
  let args (a : O) (s : St O S) := last (W.fmt [.t ("Normalization failed: type=" ++ W.tpName exc s ++ " args="), .S a] s)
  Call (W.repr val s) (fun s => Call (W.fmt [.t "<unknown>"] (s.set none)) (fun s => last (W.fmt [.t ("Normalization failed: type=" ++ W.tpName exc s)] (s.set none))) args) args
/-- The class, the value and the traceback of the exception that is set, which is so no more -/
def FetchAt (s : St O S) (K : Option O → Option O → Option O → St O S → Prop) : Prop := Opt s.cur (K none none none (s.set none)) fun e => K (some (W.typeOf e (s.set none))) (some e) (W.tb e (s.set none)) (s.set none)
end
section
variable [DecidableEq O] (W : World O S) (Q : O × Option O → St O S → R O S Unit → Prop)
/-- An exception v is set: it gets the exception that is handled as its context, unless that is v or there is none, and keeps its traceback. -/
def FinishAt (v : O) (s : St O S) (y : R O S Unit) : Prop :=
  let put (s : St O S) := ∀ b, (W.isExc v s = true → b = W.tb v s) → (W.isExc v s = false → b = none) → PutAt W v b s y
  ∀ i e, TopAt s i e → (e = none ∨ e = some W.none ∨ e = some v → put s) ∧
    (∀ c, e = some c → c ≠ W.none → c ≠ v → ∃ s', CutTo v c s s' ∧ put { s' with ctx := fun a => if a = v then some c else s'.ctx a })
/-- _PyErr_SetObject(exc, val), with Q for the calls of it inside -/
def SetAt (a : O × Option O) (s : St O S) (y : R O S Unit) : Prop :=
  let make (s : St O S) := Behind (CreateAt W Q a.1 a.2 (s.set none)) y fun r s => Opt r
    (Behind (NoteAt W a.1 a.2 (s.set none)) y fun n s' => Opt n (y = (.ok (), s'.set s.cur)) fun n => Opt s.cur (y = (.error (.new "CRASH" "NULL"), s')) fun e =>
      Call (W.addNote e n s') (fun s => y = (.ok (), s.set (some e))) fun _ s => y = (.ok (), s.set (some e)))
    fun v => FinishAt W v s y
  (W.isExcClass a.1 s = false → FormatAt W Q W.systemError [.t "_PyErr_SetObject: exception ", .R a.1, .t " is not a BaseException subclass"] s y) ∧
  (W.isExcClass a.1 s = true →
    (∀ v, a.2 = some v → W.isExc v s = true → Call (W.isSubclass (W.typeOf v s) a.1 s) (fun s => y = (.ok (), s)) fun b s => (b = true → FinishAt W v s y) ∧ (b = false → make s)) ∧
    ((∀ v, a.2 = some v → W.isExc v s = false) → make s))
/-- What _PyErr_SetObject(exc, val) gives, for as many calls inside as it takes -/
def SetObj (exc : O) (val : Option O) (s : St O S) (y : R O S Unit) : Prop := Rec (SetAt W) (exc, val) s y
/-- A text that is made and set as the value -/
def TextAt (exc : O) (r : Except O O × St O S) (y : R O S Unit) : Prop := Call r (fun s => y = (.ok (), s)) fun v s => SetObj W exc (some v) s y
/-- One value after the other, up to the first that matches -/
def AnyAt (T : O → St O S → R O S Bool → Prop) : List O → St O S → R O S Bool → Prop
  | [], s, y => y = (.ok false, s)
  | x :: l, s, y => Behind (T x s) y fun b s => (b = true → y = (.ok true, s)) ∧ (b = false → AnyAt T l s y)
/-- PyErr_GivenExceptionMatches(e, x) at the depth d of calls, with T for the calls inside -/
def GivenAt (T : Nat × Option O × Option O → St O S → R O S Bool → Prop) (a : Nat × Option O × Option O) (s : St O S) (y : R O S Bool) : Prop :=
  (a.2.1 = none ∨ a.2.2 = none → y = (.ok false, s)) ∧
  ∀ e x, a.2.1 = some e → a.2.2 = some x →
    (W.isTuple x s = true →
      (W.reached a.1 s = true → Behind (TextAt W W.recursionError (W.fromString (u8 "maximum recursion depth exceeded while checking exception tuple") (s.set none))) y fun _ s' =>
        y = (.ok false, (W.unraisable "Exception ignored while checking exception tuple" s').set s.cur)) ∧
      (W.reached a.1 s = false → AnyAt (fun i => T (a.1 + 1, some e, some i)) (W.items x s) s y)) ∧
    (W.isTuple x s = false → ∀ c, (W.isExc e s = true → c = W.typeOf e s) → (W.isExc e s = false → c = e) →
      (W.isExcClass c s = true ∧ W.isExcClass x s = true → y = (.ok (W.subtype c x s), s)) ∧
      (¬(W.isExcClass c s = true ∧ W.isExcClass x s = true) → ∃ b, (b = true ↔ c = x) ∧ y = (.ok b, s)))
def Given (d : Nat) (e x : Option O) (s : St O S) (y : R O S Bool) : Prop := Rec (GivenAt W) (d, e, x) s y
/-- A turn of _PyErr_NormalizeException(), number n from 0: the end with the three, or the three of the next turn, after an error -/
def NormAt (d : Nat) (a : Nat × Option O × Option O × Option O) (s : St O S) (y : R O S ((Nat × Option O × Option O × Option O) ⊕ (Option O × Option O × Option O))) : Prop :=
  let (n, exc, val, b) := a
  let done (t v : Option O) (s : St O S) := y = (.ok (.inr (t, v, b)), { s with headroom := s.headroom - 1 })
  let error (s : St O S) :=
    let next (s : St O S) := FetchAt W s fun t v b' s =>
      (n + 1 < 34 → y = (.ok (.inl (n + 1, t, v, if b' = none then b else b')), s)) ∧
      (34 ≤ n + 1 → Behind (Given W d t (some W.memoryError) s) y fun m s =>
        (m = true → y = (.error (.new "FATAL" "Cannot recover from MemoryErrors while normalizing exceptions."), s)) ∧ (m = false → y = (.error (.new "FATAL" "Cannot recover from the recursive normalization of an exception."), s)))
    (n + 1 = 32 → Behind (TextAt W W.recursionError (W.fromString (u8 "maximum recursion depth exceeded while normalizing an exception") s)) y fun _ s => next s) ∧ (n + 1 ≠ 32 → next s)
  Opt exc (done none val s) fun t => ∀ v, (val = none → v = W.none) → (∀ x, val = some x → v = x) →
    let new (s : St O S) := Behind (CreateAt W (Rec (SetAt W)) t (some v) s) y fun r s => Opt r (error s) fun e => done (some t) (some e) s
    (W.isExcClass t s = false → done (some t) (some v) s) ∧
    (W.isExcClass t s = true → (W.isExc v s = false → new s) ∧
      (W.isExc v s = true → Call (W.isSubclass (W.typeOf v s) t s) error fun b s' => (b = true → done (some (W.typeOf v s)) (some v) s') ∧ (b = false → new s')))
def NormAll (d : Nat) (exc val b : Option O) (s : St O S) (y : R O S (Option O × Option O × Option O)) : Prop :=
  Runs (NormAt W d) (0, exc, val, b) { s with headroom := s.headroom + 1 } y
/-- sys.exc_info() of a value e: three None for NULL and for None -/
def TypeIs (e : Option O) (s : St O S) (t : O) : Prop := (e = none ∨ e = some W.none → t = W.none) ∧ ∀ x, e = some x → x ≠ W.none → t = W.typeOf x s
def TbIs (e : Option O) (s : St O S) (b : O) : Prop := (e = none ∨ e = some W.none → b = W.none) ∧ ∀ x, e = some x → x ≠ W.none → (W.tb x s = none → b = W.none) ∧ ∀ t, W.tb x s = some t → b = t
/-- e becomes the context of the exception that is set, or is set itself. -/
def Chain1At (e : Option O) (s : St O S) (y : R O S Unit) : Prop := Opt e (y = (.ok (), s)) fun e =>
  Opt s.cur (y = (.ok (), s.set (some e))) fun e2 => y = (.ok (), { s with ctx := fun a => if a = e2 then some e else s.ctx a })
end
end

/-- One field for each function -/
structure Law (F : Fns) : Prop where
  setRaised : ∀ {O S : Type} (W : World O S) e s y, y = (.ok (), s.set e) ↔ Gives (F.setRaised W e) s y
  getRaised : ∀ {O S : Type} (W : World O S) s y, y = (.ok s.cur, s.set none) ↔ Gives (F.getRaised W) s y
  occurred : ∀ {O S : Type} (W : World O S) s, (s.cur = none → F.occurred W s = none) ∧ ∀ e, s.cur = some e → F.occurred W s = some (W.typeOf e s)
  topmost : ∀ {O S : Type} (W : World O S) s i e, TopAt s i e ↔ F.topmost W s = (i, e)
  note : ∀ {O S : Type} (W : World O S) exc val s y, NoteAt W exc val s y ↔ Gives (F.note W exc val) s y
  create : ∀ {O S : Type} [DecidableEq O] (W : World O S) t v s y, CreateAt W (Rec (SetAt W)) t v s y ↔ Gives (F.create W t v) s y
  restore : ∀ {O S : Type} [DecidableEq O] (W : World O S) t v b s y, RestoreAt W (Rec (SetAt W)) t v b s y ↔ Gives (F.restore W t v b) s y
  setObject : ∀ {O S : Type} [DecidableEq O] (W : World O S) exc val s y, SetObj W exc val s y ↔ Gives (F.setObject W exc val) s y
  clear : ∀ {O S : Type} [DecidableEq O] (W : World O S) s y, y = (.ok (), s.set none) ↔ Gives (F.clear W) s y
  fetch : ∀ {O S : Type} (W : World O S) s y, FetchAt W s (fun t v b s => y = (.ok (t, v, b), s)) ↔ Gives (F.fetch W) s y
  setKeyError : ∀ {O S : Type} [DecidableEq O] (W : World O S) arg s y, Call (W.callOne W.keyError arg (s.set none)) (fun s => y = (.ok (), s)) (fun e s => SetObj W (W.typeOf e s) (some e) s y) ↔ Gives (F.setKeyError W arg) s y
  setNone : ∀ {O S : Type} [DecidableEq O] (W : World O S) exc s y, SetObj W exc none s y ↔ Gives (F.setNone W exc) s y
  setString : ∀ {O S : Type} [DecidableEq O] (W : World O S) exc t s y, TextAt W exc (W.fromString t s) y ↔ Gives (F.setString W exc t) s y
  setLocale : ∀ {O S : Type} [DecidableEq O] (W : World O S) exc t s y, TextAt W exc (W.fromLocale t s) y ↔ Gives (F.setLocale W exc t) s y
  format : ∀ {O S : Type} [DecidableEq O] (W : World O S) exc f s y, Behind (TextAt W exc (W.fmt f (s.set none))) y (fun _ s => y = (.ok none, s)) ↔ Gives (F.format W exc f) s y
  badArgument : ∀ {O S : Type} [DecidableEq O] (W : World O S) s y, Behind (TextAt W W.typeError (W.fromString (u8 "bad argument type for built-in operation") s)) y (fun _ s => y = (.ok 0, s)) ↔ Gives (F.badArgument W) s y
  noMemory : ∀ {O S : Type} (W : World O S) s y, Made (W.memErr s) (fun e s => y = (.ok none, s.set (some e))) ↔ Gives (F.noMemory W) s y
  badCallAt : ∀ {O S : Type} [DecidableEq O] (W : World O S) file line s y, TextAt W W.systemError (W.fmt [.s file, .t ":", .d line, .t ": bad argument to internal function"] (s.set none)) y ↔ Gives (F.badCallAt W file line) s y
  badCall : ∀ {O S : Type} [DecidableEq O] (W : World O S) s y, TextAt W W.systemError (W.fromString (u8 "bad argument to internal function") s) y ↔ Gives (F.badCall W) s y
  given : ∀ {O S : Type} [DecidableEq O] (W : World O S) d e x s y, Given W d e x s y ↔ Gives (F.given W d e x) s y
  matches' : ∀ {O S : Type} [DecidableEq O] (W : World O S) d x s y, (s.cur = none → Given W d none x s y) ∧ (∀ e, s.cur = some e → Given W d (some (W.typeOf e s)) x s y) ↔ Gives (F.matches' W d x) s y
  normalize : ∀ {O S : Type} [DecidableEq O] (W : World O S) d exc val b s y, NormAll W d exc val b s y ↔ Gives (F.normalize W d exc val b) s y
  excType : ∀ {O S : Type} [DecidableEq O] (W : World O S) e s t, TypeIs W e s t ↔ F.excType W e s = t
  excTb : ∀ {O S : Type} [DecidableEq O] (W : World O S) e s b, TbIs W e s b ↔ F.excTb W e s = b
  excInfo : ∀ {O S : Type} [DecidableEq O] (W : World O S) s i e t b, TopAt s i e → TypeIs W e s t → TbIs W e s b → F.excInfo W s = (t, e, b)
  handled : ∀ {O S : Type} [DecidableEq O] (W : World O S) s i e, TopAt s i e → (e = some W.none → F.handled W s = none) ∧ (e ≠ some W.none → F.handled W s = e)
  setHandled : ∀ {O S : Type} [DecidableEq O] (W : World O S) e s y, ((e = some W.none → y = (.ok (), { s with top := none })) ∧ (e ≠ some W.none → y = (.ok (), { s with top := e }))) ↔ Gives (F.setHandled W e) s y
  setExcInfo : ∀ {O S : Type} [DecidableEq O] (W : World O S) t e b s y, ((e = some W.none → y = (.ok (), { s with top := none })) ∧ (e ≠ some W.none → y = (.ok (), { s with top := e }))) ↔ Gives (F.setExcInfo W t e b) s y
  excTuple : ∀ {O S : Type} [DecidableEq O] (W : World O S) e s y, (∀ t v b, TypeIs W e s t → (e = none → v = W.none) → (∀ x, e = some x → v = x) → TbIs W e s b → Made (W.newTuple [t, v, b] s) fun r s => y = (.ok r, s)) ↔ Gives (F.excTuple W e) s y
  chain1 : ∀ {O S : Type} [DecidableEq O] (W : World O S) e s y, Chain1At e s y ↔ Gives (F.chain1 W e) s y
  chain : ∀ {O S : Type} [DecidableEq O] (W : World O S) d t v b s y, Opt t (y = (.ok (), s)) (fun t =>
      (W.isExcClass t s = false → TextAt W W.systemError (W.fmt [.t "_PyErr_ChainExceptions: exception ", .R t, .t " is not a BaseException subclass"] (s.set none)) y) ∧
      (W.isExcClass t s = true → (s.cur = none → RestoreAt W (Rec (SetAt W)) (some t) v b s y) ∧
        (∀ e, s.cur = some e → Behind (NormAll W d (some t) v b s) y fun a s =>
          let last (s : St O S) := Opt s.cur (y = (.error (.new "CRASH" "NULL"), s.set none)) fun e2 => y = (.ok (), { s with ctx := fun x => if x = e2 then a.2.1 else s.ctx x })
          Opt a.2.2 (last s) fun b => Opt a.2.1 (y = (.error (.new "CRASH" "NULL"), s)) fun v => Call (W.setTb v b s) last fun _ s => last s))) ↔ Gives (F.chain W d t v b) s y
  chainItem : ∀ {O S : Type} [DecidableEq O] (W : World O S) s y, ((s.top = none ∨ s.top = some W.none → y = (.ok (), s)) ∧
      (¬(s.top = none ∨ s.top = some W.none) → Opt s.cur (y = (.error (.new "CRASH" "NULL"), s.set none)) fun e => SetObj W (W.typeOf e (s.set none)) (some e) (s.set none) y)) ↔ Gives (F.chainItem W) s y
  formatCause : ∀ {O S : Type} [DecidableEq O] (W : World O S) exc f s y, Behind (TextAt W exc (W.fmt f (s.set none))) y (fun _ s' =>
      ((s.cur = none ∨ s'.cur = none) → y = (.error (.new "CRASH" "NULL"), s'.set none)) ∧
      ∀ e e2, s.cur = some e → s'.cur = some e2 → y = (.ok none, { s' with cause := fun a => if a = e2 then some e else s'.cause a, suppress := fun a => if a = e2 then true else s'.suppress a, ctx := fun a => if a = e2 then some e else s'.ctx a })) ↔ Gives (F.formatCause W exc f) s y
  formatNote : ∀ {O S : Type} [DecidableEq O] (W : World O S) f s y, Opt s.cur (y = (.ok (), s.set none)) (fun e =>
      Call (W.fmt f (s.set none)) (fun s => Chain1At (some e) s y) fun n s => Call (W.addNote e n s) (fun s => Chain1At (some e) s y) fun _ s => y = (.ok (), s.set (some e))) ↔ Gives (F.formatNote W f) s y
end PyLean.CoreLibs.Exs

import PyLean.CoreLibs.Unr.Model

/-! What each of these functions of Python/errors.c gives, for each state and each outside (CPython 3.15.2) -/

namespace PyLean.CoreLibs.Unr

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt PyLean.CoreLibs.Exs
open PyLean.CoreLibs.Osv (u8)

structure Fns where
  initTypes : ∀ {O S : Type} [DecidableEq O], World O S → P O S (Option String)
  makeArgs : ∀ {O S : Type} [DecidableEq O], World O S → Option O → Option O → Option O → Option O → Option O → P O S (Option O)
  file : ∀ {O S : Type} [DecidableEq O], World O S → Option O → Option O → Option O → Option O → Option O → O → P O S Bool
  exc : ∀ {O S : Type} [DecidableEq O], World O S → Option O → Option O → Option O → Option O → Option O → P O S Bool
  default : ∀ {O S : Type} [DecidableEq O], World O S → O → P O S (Option O)
  unraisable : ∀ {O S : Type} [DecidableEq O], World O S → Nat → Option (List (Pc O)) → Option O → P O S Unit
  formatUnraisable : ∀ {O S : Type} [DecidableEq O], World O S → Nat → Option (List (Pc O)) → P O S Unit
  formatObj : ∀ {O S : Type} [DecidableEq O], World O S → Nat → Option O → Option (List (Pc O)) → P O S Unit
  writeUnraisable : ∀ {O S : Type} [DecidableEq O], World O S → Nat → Option O → P O S Unit
def fns : Fns where
  initTypes := initTypes_
  makeArgs := makeArgs_
  file := file_
  exc := exc_
  default := default_
  unraisable := unraisable_
  formatUnraisable := formatUnraisable_
  formatObj := formatObj_
  writeUnraisable := writeUnraisable_

section
variable {O S : Type} [DecidableEq O] (W : World O S)
/-- N for NULL and for None, K for another object -/
def Obj (x : Option O) (N : Prop) (K : O → Prop) : Prop := (x = none ∨ x = some W.none → N) ∧ ∀ v, x = some v → v ≠ W.none → K v
/-- NULL stands for None. -/
def OrNone (v : Option O) (x : O) : Prop := (v = none → x = W.none) ∧ ∀ a, v = some a → x = a
abbrev Crash {α : Type} (y : R O S α) (s : St O S) : Prop := y = (.error (.new "CRASH" "NULL"), s)
section
variable (y : R O S Bool)
/-- A write that may not fail: -1 with its exception, or K behind it -/
def Wr (r : Except O Unit × St O S) (K : St O S → Prop) : Prop := Call r (fun s => y = (.ok false, s)) fun _ s => K s
/-- What may fail: then its exception is dropped and t is written in its place. K comes behind both. -/
def Instead (f : O) (r : Except O Unit × St O S) (t : String) (K : St O S → Prop) : Prop := Call r (fun s => Wr y (W.writeStr f t (s.set none)) K) fun _ s => K s
/-- ': ' and str() of the value, the end of the line and flush() -/
def EndAt (v : Option O) (f : O) (s : St O S) : Prop :=
  let fin (s : St O S) := Wr y (W.writeStr f "\n" s) fun s => Wr y (W.flush f s) fun s => y = (.ok true, s)
  Obj W v (fin s) fun v => Wr y (W.writeStr f ": " s) fun s => Instead W y f (W.write f v true s) "<exception str() failed>" fin
/-- A str that is written as it is, and <unknown> for an error or another object -/
def NameAt (f : O) (r : Except O O × St O S) (K : St O S → Prop) (known : O → St O S → Prop) : Prop :=
  let unknown (s : St O S) := Wr y (W.writeStr f "<unknown>" (s.set none)) K
  Call r unknown fun m s => (W.isStr m s = false → unknown s) ∧ (W.isStr m s = true → known m s)
def QualAt (t : O) (v : Option O) (f : O) (s : St O S) : Prop := (W.isType t s = false → Crash y s) ∧
  (W.isType t s = true → NameAt W y f (W.qualname t s) (EndAt W y v f) fun q s => Wr y (W.write f q true s) (EndAt W y v f))
def ClassAt (t : O) (v : Option O) (f : O) (s : St O S) : Prop := NameAt W y f (W.moduleOf t s) (QualAt W y t v f) fun m s =>
  (W.eqStr m "builtins" s = true ∨ W.eqStr m "__main__" s = true → QualAt W y t v f s) ∧
  (¬(W.eqStr m "builtins" s = true ∨ W.eqStr m "__main__" s = true) → Wr y (W.write f m true s) fun s => Wr y (W.writeStr f "." s) (QualAt W y t v f))
/-- The exception printed by C: its traceback, whose failure is dropped, and the line with class and value -/
def ByC (t v b : Option O) (f : O) (s : St O S) : Prop :=
  let rest (s : St O S) := Obj W t (y = (.ok false, s)) fun t => ClassAt W y t v f s
  Obj W b (rest (s.set none)) fun b => Call (W.tbPrint b f (s.set none)) (fun s => rest (s.set none)) fun _ s => rest s
/-- The exception printed by traceback._print_exception_bltin(v, f), and by C when this does not succeed -/
def PrintAt (t v b : Option O) (f : O) (s : St O S) : Prop := Call (W.printFn s) (ByC W y t v b f) fun g s =>
  (W.callable g s = false → ByC W y t v b f s) ∧ (W.callable g s = true → Opt v (Crash y s) fun x => Call (W.call2 g x f s) (ByC W y t v b f) fun _ s => y = (.ok true, s))
/-- write_unraisable_exc_file() -/
def FileAt (t v b msg obj : Option O) (f : O) (s : St O S) : Prop :=
  let print := PrintAt W y t v b f
  Obj W obj (Obj W msg (print s) fun m => Wr y (W.write f m true s) fun s => Wr y (W.writeStr f ":\n" s) print) fun o =>
    let body (s : St O S) := Instead W y f (W.write f o false s) "<object repr() failed>" fun s => Wr y (W.writeStr f "\n" s) print
    Obj W msg (Wr y (W.writeStr f "Exception ignored in: " s) body) fun m => Wr y (W.write f m true s) fun s => Wr y (W.writeStr f ": " s) body
/-- write_unraisable_exc(): nothing without sys.stderr -/
def ExcAt (t v b msg obj : Option O) (s : St O S) : Prop := Call (W.stderr s) (fun s => y = (.ok false, s)) fun f s => Obj W f (y = (.ok true, s)) fun f => FileAt W y t v b msg obj f s
end
/-- make_unraisable_hook_args(): N for NULL -/
def ArgsAt {α : Type} (t v b msg obj : Option O) (s : St O S) (_y : R O S α) (N : St O S → Prop) (K : O → St O S → Prop) : Prop :=
  ∀ t' v' b' m' o', OrNone W t t' → OrNone W v v' → OrNone W b b' → OrNone W msg m' → OrNone W obj o' →
    Call (W.newArgs (t', v', b', m', o') s) N fun a s => (s.cur ≠ none → N s) ∧ (s.cur = none → K a s)
section
variable (y : R O S Unit)
/-- What is written by default; its failure is dropped. -/
def LastAt (t v b msg obj : Option O) (s : St O S) : Prop := Behind (fun r => ExcAt W r t v b msg obj s) y fun _ s => y = (.ok (), s.set none)
/-- The exception that is set now is reported by default, with this message and object. -/
def ErrorAt (m : String) (obj : Option O) (s : St O S) : Prop :=
  let go (msg : Option O) (s : St O S) := FetchAt W.toWorld s fun t v b s => LastAt W y t v b msg obj s
  Call (W.fromString (u8 m) s) (go none) fun m => go (some m)
def HookAt (t v b msg obj : Option O) (s : St O S) : Prop :=
  ArgsAt W t v b msg obj s y (ErrorAt W y "Exception ignored while building sys.unraisablehook arguments" obj) fun a s =>
    Call (W.hook s) (ErrorAt W y "Exception ignored in sys.unraisablehook" none) fun h s => Opt h (LastAt W y t v b msg obj s) fun h =>
      Call (W.audit h a s) (ErrorAt W y "Exception ignored in audit hook" none) fun _ s => (h = W.none → LastAt W y t v b msg obj s) ∧
        (h ≠ W.none → Call (W.callOne h a s) (ErrorAt W y "Exception ignored in sys.unraisablehook" (some h)) fun _ s => y = (.ok (), s.set none))
/-- The message, or NULL without a format and for a text that raises -/
def MsgAt (f : Option (List (Pc O))) (t v b obj : Option O) (s : St O S) : Prop := Opt f (HookAt W y t v b none obj s) fun f =>
  Call (W.fmt f s) (fun s => HookAt W y t v b none obj (s.set none)) fun m => HookAt W y t v b (some m) obj
/-- format_unraisable_v() -/
def UnrAt (d : Nat) (f : Option (List (Pc O))) (obj : Option O) (s : St O S) : Prop := FetchAt W.toWorld s fun t v b s =>
  (t = none → LastAt W y none v b none obj s) ∧
  (t ≠ none →
    let go (b : Option O) (s : St O S) := Behind (NormAll W.toWorld d t v b s) y fun r s => Obj W r.2.2 (MsgAt W y f r.1 r.2.1 r.2.2 obj s) fun b =>
      (W.isTb b s = false → MsgAt W y f r.1 r.2.1 (some b) obj s) ∧
      (W.isTb b s = true → Opt r.2.1 (Crash y s) fun v => Call (W.setTb v b s) (fun s => MsgAt W y f r.1 (some v) (some b) obj (s.set none)) fun _ s => MsgAt W y f r.1 (some v) (some b) obj s)
    Opt b (Opt (W.frameTb s) (go none s) fun g => Call (g s) (fun s => go none (s.set none)) fun b s => go (some b) s) fun b => go (some b) s)
end
end

/-- One field for each function -/
structure Law (F : Fns) : Prop where
  initTypes : ∀ {O S : Type} [DecidableEq O] (W : World O S) s y, Call (W.initArgs "UnraisableHookArgs" "UnraisableHookArgs\n\nType used to pass arguments to sys.unraisablehook."
      [("exc_type", "Exception type"), ("exc_value", "Exception value"), ("exc_traceback", "Exception traceback"), ("err_msg", "Error message"), ("object", "Object causing the exception")] 5 s)
      (fun s => y = (.ok (some "failed to initialize UnraisableHookArgs type"), s)) (fun _ s => y = (.ok none, s)) ↔ Gives (F.initTypes W) s y
  makeArgs : ∀ {O S : Type} [DecidableEq O] (W : World O S) t v b msg obj s y, ArgsAt W t v b msg obj s y (fun s => y = (.ok none, s)) (fun a s => y = (.ok (some a), s)) ↔ Gives (F.makeArgs W t v b msg obj) s y
  file : ∀ {O S : Type} [DecidableEq O] (W : World O S) t v b msg obj f s y, FileAt W y t v b msg obj f s ↔ Gives (F.file W t v b msg obj f) s y
  exc : ∀ {O S : Type} [DecidableEq O] (W : World O S) t v b msg obj s y, ExcAt W y t v b msg obj s ↔ Gives (F.exc W t v b msg obj) s y
  default : ∀ {O S : Type} [DecidableEq O] (W : World O S) a s y,
      ((W.isArgs a s = false → Behind (TextAt W.toWorld W.typeError (W.fromString (u8 "sys.unraisablehook argument type must be UnraisableHookArgs") s)) y fun _ s => y = (.ok none, s)) ∧
      (W.isArgs a s = true → ∀ t v b msg obj, W.fields a s = (t, v, b, msg, obj) → Behind (fun r => ExcAt W r (some t) (some v) (some b) (some msg) (some obj) s) y fun ok s =>
        (ok = true → y = (.ok (some W.none), s)) ∧ (ok = false → y = (.ok none, s)))) ↔ Gives (F.default W a) s y
  unraisable : ∀ {O S : Type} [DecidableEq O] (W : World O S) d f obj s y, UnrAt W y d f obj s ↔ Gives (F.unraisable W d f obj) s y
  formatUnraisable : ∀ {O S : Type} [DecidableEq O] (W : World O S) d f s y, UnrAt W y d f none s ↔ Gives (F.formatUnraisable W d f) s y
  formatObj : ∀ {O S : Type} [DecidableEq O] (W : World O S) d obj f s y, UnrAt W y d f obj s ↔ Gives (F.formatObj W d obj f) s y
  writeUnraisable : ∀ {O S : Type} [DecidableEq O] (W : World O S) d obj s y, UnrAt W y d none obj s ↔ Gives (F.writeUnraisable W d obj) s y
end PyLean.CoreLibs.Unr

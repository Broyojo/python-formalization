import PyLean.CoreLibs.Exm.Model

/-! What each of these functions of Python/errors.c gives, for each state and each outside (CPython 3.15.2) -/

namespace PyLean.CoreLibs.Exm

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt PyLean.CoreLibs.Exs
open PyLean.CoreLibs.Gal (Made)
open PyLean.CoreLibs.Osv (u8)

structure Fns where
  errnoObjs : ∀ {O S : Type} [DecidableEq O], World O S → O → Option O → Option O → P O S (Option O)
  errnoObj : ∀ {O S : Type} [DecidableEq O], World O S → O → Option O → P O S (Option O)
  errno : ∀ {O S : Type} [DecidableEq O], World O S → O → P O S (Option O)
  errnoName : ∀ {O S : Type} [DecidableEq O], World O S → O → Option (List Nat) → P O S (Option O)
  newImport : ∀ {O S : Type} [DecidableEq O], World O S → O → Option O → Option O → Option O → Option O → P O S (Option O)
  importSubFrom : ∀ {O S : Type} [DecidableEq O], World O S → O → Option O → Option O → Option O → Option O → P O S (Option O)
  importSub : ∀ {O S : Type} [DecidableEq O], World O S → O → Option O → Option O → Option O → P O S (Option O)
  importFrom : ∀ {O S : Type} [DecidableEq O], World O S → Option O → Option O → Option O → Option O → P O S (Option O)
  import' : ∀ {O S : Type} [DecidableEq O], World O S → Option O → Option O → Option O → P O S (Option O)
  notFound : ∀ {O S : Type} [DecidableEq O], World O S → Option O → P O S Int
  newExc : ∀ {O S : Type} [DecidableEq O], World O S → List Nat → Option O → Option O → P O S (Option O)
  newExcDoc : ∀ {O S : Type} [DecidableEq O], World O S → List Nat → Option (List Nat) → Option O → Option O → P O S (Option O)
def fns : Fns where
  errnoObjs := errnoObjs_
  errnoObj := errnoObj_
  errno := errno_
  errnoName := errnoName_
  newImport := newImport_
  importSubFrom := importSubFrom_
  importSub := importSub_
  importFrom := importFrom_
  import' := import_
  notFound := notFound_
  newExc := newExc_
  newExcDoc := newExcDoc_

section
variable {O S : Type} [DecidableEq O] (W : World O S)
/-- NULL is given, and the state is this one. -/
abbrev Null (y : R O S (Option O)) (s : St O S) : Prop := y = (.ok none, s)
/-- The exception e is set by PyErr_SetObject() with this class, and r is the answer. -/
def SetAs {α : Type} (cls e : O) (r : α) (s : St O S) (y : R O S α) : Prop := Behind (SetObj W.toWorld cls (some e) s) y fun _ s => y = (.ok r, s)
/-- C is set with a text of the source, and r is the answer. -/
def SetText {α : Type} (cls : O) (t : String) (r : α) (s : St O S) (y : R O S α) : Prop := Behind (TextAt W.toWorld cls (W.fromString (u8 t) s)) y fun _ s => y = (.ok r, s)
/-- PyErr_SetFromErrnoWithFilenameObjects(exc, f1, f2) -/
def ErrnoAt (exc : O) (f1 f2 : Option O) (s : St O S) (y : R O S (Option O)) : Prop :=
  let i := W.errno s
  let call (args : List O) (s : St O S) := Made (W.newTuple args s) fun a s => Call (W.callTuple exc a s) (Null y) fun v s => SetAs W (W.typeOf v s) v none s y
  let rest (s : St O S) := ∀ m, (i ≠ 0 → m = W.strerror i s) → (i = 0 → m = W.fromString (u8 "Error") s) → Call m (Null y) fun m s => Made (W.int i s) fun n s =>
    (f1 = none → call [n, m] s) ∧ (∀ f, f1 = some f → f2 = none → call [n, m, f] s) ∧ (∀ f g, f1 = some f → f2 = some g → Made (W.int 0 s) fun z s => call [n, m, f, z, g] s)
  (i = 4 → Call (W.signals s) (Null y) fun _ s => rest s) ∧ (i ≠ 4 → rest s)
/-- v or None -/
def OrNone (v : Option O) (x : O) : Prop := (v = none → x = W.none) ∧ ∀ a, v = some a → x = a
/-- new_importerror(): N when an exception is set, K for the new exception -/
def ImportAt {α : Type} (cls : O) (msg name path from_ : Option O) (s : St O S) (y : R O S α) (N : St O S → Prop) (K : O → St O S → Prop) : Prop :=
  Call (W.isSubclass cls W.importError s) N fun b s =>
    (b = false → Behind (TextAt W.toWorld W.typeError (W.fromString (u8 "expected a subclass of ImportError") s)) y fun _ s => N s) ∧
    (b = true → Opt msg (Behind (TextAt W.toWorld W.typeError (W.fromString (u8 "expected a message argument") s)) y fun _ s => N s) fun m =>
      ∀ a b c, OrNone W name a → OrNone W path b → OrNone W from_ c → Made (W.newDict s) fun d s =>
        Call (W.dictSet d "name" a s) N fun _ s => Call (W.dictSet d "path" b s) N fun _ s => Call (W.dictSet d "name_from" c s) N fun _ s => Call (W.callKw cls m d s) N K)
def SetImportAt (cls : O) (msg name path from_ : Option O) (s : St O S) (y : R O S (Option O)) : Prop :=
  ImportAt W cls msg name path from_ s y (Null y) fun e s => SetAs W (W.typeOf e s) e none s y
/-- The dict that is given, or a new one -/
def DictAt (d : Option O) (s : St O S) (K : O → St O S → Prop) : Prop := Opt d (Made (W.newDict s) K) fun d => K d s
/-- PyErr_NewException(name, base, dict) -/
def NewAt (name : List Nat) (base dict : Option O) (s : St O S) (y : R O S (Option O)) : Prop :=
  (46 ∉ name → SetText W W.systemError "PyErr_NewException: name must be module.class" none s y) ∧
  ∀ mod cls, name = mod ++ 46 :: cls → 46 ∉ cls → DictAt W dict s fun d s =>
    let make (s : St O S) := ∀ b, (base = none → b = W.exception) → (∀ x, base = some x → b = x) →
      let call (t : O) (s : St O S) := Call (W.fromString cls s) (Null y) fun n s => Call (W.newType n t d s) (Null y) fun c s => y = (.ok (some c), s)
      (W.isTuple b s = true → call b s) ∧ (W.isTuple b s = false → Made (W.newTuple [b] s) call)
    Call (W.dictHas d "__module__" s) (Null y) fun has s => (has = true → make s) ∧
      (has = false → Call (W.fromString mod s) (Null y) fun m s => Call (W.dictSet d "__module__" m s) (Null y) fun _ s => make s)
end

/-- One field for each function -/
structure Law (F : Fns) : Prop where
  errnoObjs : ∀ {O S : Type} [DecidableEq O] (W : World O S) exc f1 f2 s y, ErrnoAt W exc f1 f2 s y ↔ Gives (F.errnoObjs W exc f1 f2) s y
  errnoObj : ∀ {O S : Type} [DecidableEq O] (W : World O S) exc f s y, ErrnoAt W exc f none s y ↔ Gives (F.errnoObj W exc f) s y
  errno : ∀ {O S : Type} [DecidableEq O] (W : World O S) exc s y, ErrnoAt W exc none none s y ↔ Gives (F.errno W exc) s y
  errnoName : ∀ {O S : Type} [DecidableEq O] (W : World O S) exc f s y, Opt f (ErrnoAt W exc none none s y) (fun b => Call (W.fsDecode b s) (Null y) fun n s' => ErrnoAt W exc (some n) none (W.setErrno (W.errno s) s') y) ↔ Gives (F.errnoName W exc f) s y
  newImport : ∀ {O S : Type} [DecidableEq O] (W : World O S) cls msg name path from_ s y, ImportAt W cls msg name path from_ s y (Null y) (fun e s => y = (.ok (some e), s)) ↔ Gives (F.newImport W cls msg name path from_) s y
  importSubFrom : ∀ {O S : Type} [DecidableEq O] (W : World O S) cls msg name path from_ s y, SetImportAt W cls msg name path from_ s y ↔ Gives (F.importSubFrom W cls msg name path from_) s y
  importSub : ∀ {O S : Type} [DecidableEq O] (W : World O S) cls msg name path s y, SetImportAt W cls msg name path none s y ↔ Gives (F.importSub W cls msg name path) s y
  importFrom : ∀ {O S : Type} [DecidableEq O] (W : World O S) msg name path from_ s y, SetImportAt W W.importError msg name path from_ s y ↔ Gives (F.importFrom W msg name path from_) s y
  import' : ∀ {O S : Type} [DecidableEq O] (W : World O S) msg name path s y, SetImportAt W W.importError msg name path none s y ↔ Gives (F.import' W msg name path) s y
  notFound : ∀ {O S : Type} [DecidableEq O] (W : World O S) name s y, Opt name (SetText W W.typeError "expected a name argument" (-1) s y) (fun n =>
      Call (W.fmt [.S n, .t " module not found"] s) (fun s => y = (.ok (-1), s)) fun m s => ImportAt W W.notFound (some m) (some n) none none s y (fun s => y = (.ok (-1), s)) fun e s => SetAs W W.notFound e 0 s y) ↔ Gives (F.notFound W name) s y
  newExc : ∀ {O S : Type} [DecidableEq O] (W : World O S) name base dict s y, NewAt W name base dict s y ↔ Gives (F.newExc W name base dict) s y
  newExcDoc : ∀ {O S : Type} [DecidableEq O] (W : World O S) name doc base dict s y, DictAt W dict s (fun d s => Opt doc (NewAt W name base (some d) s y) fun t =>
      Call (W.fromString t s) (Null y) fun t s => Call (W.dictSet d "__doc__" t s) (Null y) fun _ s => NewAt W name base (some d) s y) ↔ Gives (F.newExcDoc W name doc base dict) s y
end PyLean.CoreLibs.Exm

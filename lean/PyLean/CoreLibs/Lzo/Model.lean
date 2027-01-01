/-! Lazy import objects, Objects/lazyimportobject.c:38-717, CPython 3.15.2, as it is written when NDEBUG is set. A str is the list of its code points, and two str are told apart by them; `none` is NULL. Objects that are neither a str nor a lazy import are of a type O, exceptions, dicts and modules too. -/

namespace PyLean.CoreLibs.Lzo

abbrev Str := List Nat
def u (s : String) : Str := s.toList.map Char.toNat
/-- lz_attr of a root: a str, or a tuple, the object and its length -/
inductive Attr (O : Type) | str (t : Str) | tuple (o : O) (n : Nat)
  deriving DecidableEq
/-- A lazy import object. A root has in lz_from the absolute name, in lz_attr the fromlist; a projection has in lz_from another lazy import and in lz_attr a name. Both have lz_code and lz_instr_offset; `id` stands for the address. lz_active, which changes, is in the state. -/
inductive Lz (O : Type) | root (id : Nat) (builtins : O) (name : Str) (attr : Option (Attr O)) (code : Option O) (offset : Int) | proj (id : Nat) (src : Lz O) (attr : Str) (code : Option O) (offset : Int)
  deriving DecidableEq
/-- The part of a name in front of the first '.', all of it when there is none -/
def top (n : Str) : Str := n.takeWhile (· ≠ 46)
/-- The part of a name behind the last '.' -/
def lastPart (n : Str) : Str := (top n.reverse).reverse
/-- lazy_imports without a lazy import -/
def without (i : Nat) (l : Option (List Nat)) : Option (List Nat) := l.map fun l => l.filter fun j => decide (j ≠ i)
inductive Obj (O : Type) | str (t : Str) | lazy (z : Lz O) | other (o : O)
  deriving DecidableEq
section
variable {O : Type}
def Lz.id : Lz O → Nat | .root i .. => i | .proj i .. => i
def Lz.code : Lz O → Option O | .root _ _ _ _ c _ => c | .proj _ _ _ c _ => c
def Lz.offset : Lz O → Int | .root _ _ _ _ _ f => f | .proj _ _ _ _ f => f
/-- The root at the end of lz_from: its address, lz_builtins, lz_from and lz_attr -/
def Lz.rootId : Lz O → Nat | .root i .. => i | .proj _ s .. => s.rootId
def Lz.builtins : Lz O → O | .root _ b .. => b | .proj _ s .. => s.builtins
def Lz.rootName : Lz O → Str | .root _ _ n .. => n | .proj _ s .. => s.rootName
def Lz.rootAttr : Lz O → Option (Attr O) | .root _ _ _ a .. => a | .proj _ s .. => s.rootAttr
/-- lz_attr of the projection whose lz_from is the root -/
def Lz.first : Lz O → Option Str | .root .. => none | .proj _ s a .. => some (s.first.getD a)
/-- lz_attr is not NULL and no empty tuple -/
def named : Option (Attr O) → Bool | none => false | some (.str _) => true | some (.tuple _ n) => decide (0 < n)
/-- NULL or an empty tuple -/
def noNames : Option (Attr O) → Bool | none => true | some (.tuple _ n) => decide (n = 0) | _ => false
def isTuple : Option (Attr O) → Bool | some (.tuple _ n) => decide (0 < n) | _ => false
end

/-- The answer of PyMapping_GetOptionalItem() and the like: a number below 0, 0, or 1 with the object -/
inductive Got (A : Type) | bad | missing | found (a : A)
  deriving DecidableEq
/-- The fromlist of an import: None, lz_attr of the root, or a new tuple with one name -/
inductive From (O : Type) | none_ | attr (a : Attr O) | one (t : Str)
  deriving DecidableEq
inductive Cls | typeError | attributeError | importError
  deriving DecidableEq
structure St (O S : Type) where
  /-- the exception that is set -/
  exc : Option O
  /-- lazy_imports of the thread state, a set of lazy imports, here of their addresses -/
  resolving : Option (List Nat)
  /-- lz_active of each lazy import -/
  active : Nat → Bool
  /-- interp->imports.has_lazy_submodules -/
  hasSub : Bool
  out : S
/-- A call that gives true, or false with an exception. str t: a new str with the text t is made, by PyUnicode_FromFormat() or PyUnicode_Substring(); find t: PyUnicode_FindChar() in t gives no -2; utf8 t: PyUnicode_AsUTF8(); enter t: _Py_EnterRecursiveCall(t); newSet: PySet_New(NULL); setAdd i: PySet_Add() to lazy_imports, and discard i: PySet_Discard(); tuple t: PyTuple_Pack(1, t); tail: PyUnicode_Tailmatch() gives no -1 -/
inductive Try | str (t : Str) | find (t : Str) | utf8 (t : Str) | enter (t : Str) | newSet | setAdd (i : Nat) | discard (i : Nat) | tuple (t : Str) | tail (t : Str)
  deriving DecidableEq
/-- A call that gives an object or NULL. generic: _PyObject_GenericGetAttrWithDict(z, name, NULL, 1); import_: _PyEval_ImportNameWithImport(func, globals, globals, name, fromlist, 0), with None for globals of NULL; importFrom: _PyEval_ImportFrom(from, name); importError: ImportError(msg) -/
inductive Call (O : Type) | generic (z : Lz O) (name : Obj O) | import_ (func : Obj O) (globals : Option O) (name : Str) (fromlist : From O) | importFrom (src : Obj O) (name : Str) | importError (msg : Str)
  deriving DecidableEq
/-- item: PyMapping_GetOptionalItem(d, k); dictItem: PyDict_GetItemRef(d, k); attr: PyObject_GetOptionalAttr(o, k) -/
inductive Get (O : Type) | item (d : O) (k : Str) | dictItem (d : O) (k : Str) | attr (o : Obj O) (k : Str)
  deriving DecidableEq
/-- A call that gives a number: isInitializing: _PyModuleSpec_IsInitializing(spec), of NULL too; contains: PyDict_Contains(d, k); notesContain: PySequence_Contains(notes, t); clearSub: _PyImport_ClearLazySubmodule(name, 0); discardLazy: _PyImport_DiscardLazyModule(name); replaceIf: _PyDict_ReplaceItemIf(d, k, old, new); setItem: PyObject_SetItem(d, k, v) -/
inductive Num (O : Type) | isInitializing (spec : Option (Obj O)) | contains (d : O) (k : Str) | notesContain (notes : Obj O) (t : Str) | clearSub (name : Str) | discardLazy (name : Str) | replaceIf (d : O) (k : Str) (old new : Obj O) | setItem (d : O) (k : Str) (v : Obj O)
  deriving DecidableEq
/-- error: PyErr_SetString() or PyErr_Format() with this text; cycleError: an ImportCycleError with msg and name; note: _PyException_AddNote(e, t); traceback: _PyTraceback_Add(func, file, line); setCause: PyException_SetCause(e, c); leave: _Py_LeaveRecursiveCall() -/
inductive Eff (O : Type) | error (c : Cls) (t : Str) | cycleError (msg name : Str) | note (e : O) (t : Str) | traceback (func file : Str) (line : Int) | setCause (e : O) (c : Option O) | leave
  deriving DecidableEq
/-- What an assignment to an object d does: PyDict_CheckExact(d); no mp_ass_subscript; another one -/
inductive Space | dict | readOnly | mapping
  deriving DecidableEq

structure World (O S : Type) where
  try_ : Try → St O S → Bool × St O S
  call : Call O → St O S → Option (Obj O) × St O S
  get : Get O → St O S → Got (Obj O) × St O S
  num : Num O → St O S → Int × St O S
  eff : Eff O → St O S → St O S
  /-- PyObject_GC_New(): the address of the new object -/
  new : St O S → Option Nat × St O S
  /-- `%R` of an attribute name: a str, or an object of a subclass, whose __repr__ can fail -/
  repr : Obj O → St O S → Option Str × St O S
  /-- the repr of a str itself -/
  reprStr : Str → Str
  /-- PyErr_ExceptionMatches(PyExc_Exception) for an exception that is set -/
  isException : O → Bool
  /-- cause or context is not NULL, or suppress_context is set -/
  chained : O → S → Bool
  /-- the object of this exception as an object -/
  isModule : Obj O → S → Bool
  isExactModule : Obj O → S → Bool
  /-- _PyModule_GetDict() of a module -/
  dict : Obj O → O
  /-- the text of an object of a subclass of str -/
  textOf : O → Option Str
  /-- sys.modules of the interpreter; its builtins; PyEval_GetGlobals() -/
  modules : S → Option O
  interpBuiltins : S → O
  globals : S → Option O
  /-- _PyImport_IsDefaultImportFunc() -/
  isDefault : Obj O → S → Bool
  space : O → Space
  /-- co_filename and co_name of a code object; PyCode_Addr2Line(code, 2 * offset) -/
  fileOf : O → Str
  funcOf : O → Str
  line : O → Int → Int

section
variable {O S : Type} [DecidableEq O] (W : World O S)
abbrev R (O S A : Type) := Option A × St O S
/-- PyUnicode_Check(), and the text: a str, or an object of a subclass of str -/
def strOf : Obj O → Option Str | .str t => some t | .lazy _ => none | .other o => W.textOf o
/-- A str object c, of a subclass of str too, has the text t. -/
def same (c : Obj O) (t : Str) : Bool := decide (strOf W c = some t)
/-- A str with this text, or NULL -/
def mk (t : Str) (s : St O S) : R O S Str := match W.try_ (.str t) s with | (true, s) => (some t, s) | (false, s) => (none, s)
/-- The argument fromlist of _PyLazyImport_New(): NULL or None, a str or a tuple, or any object, which can be a str of a subclass -/
inductive FromArg (O : Type) | null | attr (a : Attr O) | other (x : Obj O)
  deriving DecidableEq
/-- lz_attr for a fromlist (:45-53), or `none` for one that is refused -/
def listed : FromArg O → Option (Option (Attr O)) | .null => some none | .attr a => some (some a) | .other x => (strOf W x).map fun t => some (.str t)
/-- _PyLazyImport_New() (:38-85); name is NULL or any object; frame: its code object and the offset of its instruction. The result `none` of the outer Option is an object that is no root and no projection, which the assertions exclude. -/
def new_ (frame : Option (O × Int)) (builtins : Option O) (name : Option (Obj O)) (fromlist : FromArg O) (s : St O S) : Option (R O S (Lz O)) :=
  let c := frame.map (·.1)
  let f := (frame.map (·.2)).getD (-1)
  let made (z : Nat → Lz O) : Option (R O S (Lz O)) := match W.new s with
    | (none, s) => some (none, s)
    | (some i, s) => some (some (z i), { s with active := fun j => if j = i then false else s.active j })
  let typeErr := some (none, W.eff (.error .typeError (u "expected str or lazy_import for name")) s)
  let listErr := some (none, W.eff (.error .typeError (u "lazy_import: fromlist must be None, a string, or a tuple")) s)
  let root (n : Str) : Option (R O S (Lz O)) := match listed W fromlist, builtins with
    | none, _ => listErr
    | some _, none => none
    | some a, some b => made fun i => .root i b n a c f
  match name with
  | none => typeErr
  | some (.str n) => root n
  | some (.other o) => (match W.textOf o with | none => typeErr | some n => root n)
  | some (.lazy z) => match listed W fromlist with
    | none => listErr
    | some (some (.str a)) => if builtins = none then made fun i => .proj i z a c f else none
    | some _ => none
/-- lazy_import_get_loaded_attr() (:91-130) -/
def loaded_ (name attr : Str) (s : St O S) : R O S (Obj O) :=
  let done (a : Option (Obj O)) (s : St O S) : R O S (Obj O) := (a, if s.exc.any W.isException then { s with exc := none } else s)
  match W.modules s.out with
  | none => (none, s)
  | some ms => match W.get (.item ms name) s with
    | (.found m, s) => if W.isModule m s.out = false then done none s else match W.get (.attr m (u "__spec__")) s with
      | (.bad, s) => done none s
      | (spec, s) =>
        let i := W.num (.isInitializing (match spec with | .found x => some x | _ => none)) s
        if i.1 ≠ 0 then done none i.2 else
        if W.modules i.2.out ≠ some ms then done none i.2 else match W.get (.item ms name) i.2 with
          | (.found c, s) => if c ≠ m then done none s else match W.get (.dictItem (W.dict m) attr) s with
            | (.found (.lazy _), s) => done none s
            | (.found a, s) => done (some a) s
            | (_, s) => done none s
          | (_, s) => done none s
    | (_, s) => done none s
/-- _PyEval_LazyImportFrom() (:133-150) for a lazy import z; the result is an object, or a new lazy import -/
def lazyFrom_ (frame : Option (O × Int)) (z : Lz O) (name : Str) (s : St O S) : Option (R O S (Obj O)) :=
  let fresh (s : St O S) : Option (R O S (Obj O)) := (new_ W frame none (some (.lazy z)) (.attr (.str name)) s).map fun r => (r.1.map .lazy, r.2)
  match z with
  | .root _ _ n a _ _ => if isTuple a then (match loaded_ W n name s with
      | (some o, s) => some (some o, s)
      | (none, s) => if s.exc ≠ none then some (none, s) else fresh s) else fresh s
  | .proj .. => fresh s
/-- lazy_import_path() (:204-234) -/
def path_ : Lz O → St O S → R O S Str
  | .proj _ z a _ _, s => match W.try_ (.enter (u " while getting the name of a lazy import")) s with
    | (false, s) => (none, s)
    | (true, s) => match path_ z s with
      | (none, s) => (none, W.eff .leave s)
      | (some b, s) => mk W (b ++ u "." ++ a) (W.eff .leave s)
  | .root _ _ n a _ _, s => if named a then (some n, s) else match W.try_ (.find n) s with
    | (false, s) => (none, s)
    | (true, s) => if 46 ∈ n then mk W (top n) s else (some n, s)
/-- lazy_import_name() (:237-247) -/
def name_ (z : Lz O) (s : St O S) : R O S Str := match z with
  | .proj .. => path_ W z s
  | .root _ _ n a _ _ => if named a then mk W (n ++ u "...") s else (some n, s)
/-- lazy_import_repr() (:250-260) -/
def repr_ (z : Lz O) (s : St O S) : R O S Str := match name_ W z s with
  | (none, s) => (none, s)
  | (some n, s) => mk W (u "<lazy_import '" ++ n ++ u "'>") s
/-- lazy_import_getattro() (:184-200) -/
def getattro_ (z : Lz O) (name : Obj O) (s : St O S) : R O S (Obj O) := match W.call (.generic z name) s with
  | (some v, s) => (some v, s)
  | (none, s) => if s.exc ≠ none then (none, s) else match name_ W z s with
    | (none, s) => (none, s)
    | (some n, s) => match W.repr name s with
      | (none, s) => (none, s)
      | (some r, s) => (none, W.eff (.error .attributeError (u "cannot access attribute " ++ r ++ u " on unresolved lazy import " ++ W.reprStr n)) s)
/-- _PyLazyImport_IsResolving() (:358-365) -/
def isResolving_ (z : Lz O) (s : St O S) : Int := match s.resolving with | none => 0 | some l => if z.id ∈ l then 1 else 0
/-- _PyLazyImport_IsActive() (:615-620) -/
def isActive_ (z : Lz O) (s : St O S) : Int := if s.active z.id then 1 else 0

/-- The function _PyImport_LoadLazyImportTstate() that the functions below call -/
abbrev Load (O S : Type) := Lz O → St O S → R O S (Obj O)
/-- lazy_import_resolve_result() (:265-273) -/
def result_ (load : Load O S) (o : Option (Obj O)) (s : St O S) : R O S (Obj O) := match o with
  | some (.lazy z) => load z s
  | o => (o, s)
/-- lazy_import_replay_from() (:278-296) -/
def replay_ (load : Load O S) (mod : Obj O) : Lz O → St O S → R O S (Obj O)
  | .root .., s => (some mod, s)
  | .proj _ z a _ _, s => match W.try_ (.enter (u " while resolving a lazy import")) s with
    | (false, s) => (none, s)
    | (true, s) => match replay_ load mod z s with
      | (none, s) => (none, W.eff .leave s)
      | (some o, s) => let r := W.call (.importFrom o a) (W.eff .leave s); result_ load r.1 r.2
/-- A text in C ends at its first NUL. -/
def cstr (t : Str) : Str := t.takeWhile (· ≠ 0)
/-- "%d" -/
def dec (i : Int) : Str := u (toString i)
/-- lazy_import_add_exception_cause() (:300-355) -/
def cause_ (z : Lz O) (s : St O S) : St O S := match s.exc, z.code with
  | some e, some c => if z.offset < 0 then s else
    let done (s : St O S) : St O S := { s with exc := some e }
    match name_ W z { s with exc := none } with
    | (none, s) => done s
    | (some n, s) => match W.try_ (.utf8 (W.fileOf c)) s with
      | (false, s) => done s
      | (true, s) => match W.try_ (.utf8 (W.funcOf c)) s with
        | (false, s) => done s
        | (true, s) => if W.chained e s.out then
            let t := u "lazy import of '" ++ n ++ u "' declared in " ++ cstr (W.funcOf c) ++ u " at " ++ cstr (W.fileOf c) ++ u ":" ++ dec (W.line c z.offset)
            match mk W t s with
            | (none, s) => done s
            | (some _, s) => match W.get (.attr (.other e) (u "__notes__")) s with
              | (.bad, s) => done s
              | (.missing, s) => done (W.eff (.note e t) s)
              | (.found ns, s) => let k := W.num (.notesContain ns t) s; if k.1 = 0 then done (W.eff (.note e t) k.2) else done k.2
          else match mk W (u "lazy import of '" ++ n ++ u "' raised an exception during resolution") s with
            | (none, s) => done s
            | (some m, s) => match W.call (.importError m) s with
              | (some (.other x), s) => let s := W.eff (.traceback (cstr (W.funcOf c)) (cstr (W.fileOf c)) (W.line c z.offset)) { s with exc := some x }; done (W.eff (.setCause e s.exc) { s with exc := none })
              | (_, s) => done s
  | _, _ => s
/-- The places of '.' in a str, from the first on -/
def dots (n : Str) : List Nat := (List.range n.length).filter fun i => n[i]? = some 46
/-- The loop over the packages in front of a name (:456-476): regular and complete -/
def walk_ (n : Str) : List Nat → St O S → (Bool × Bool) × St O S
  | [], s => ((true, true), s)
  | i :: l, s => match mk W (n.take i) s with
    | (none, s) => ((true, false), s)
    | (some p, s) => match loaded_ W p (u "__name__") s with
      | (none, s) => ((true, false), s)
      | (some c, s) => match loaded_ W p (u "__path__") s with
        | (x, s) => if x = none ∨ same W c p = false then ((false, true), (W.try_ (.find n) s).2) else match W.try_ (.find n) s with
          | (false, s) => ((true, true), s)
          | (true, s) => walk_ n l s
/-- The name for a plain import: the first package, when not all of it is there (:445-493); NULL with an exception -/
def short_ (n : Str) (s : St O S) : R O S Str := match W.try_ (.find n) s with
  | (false, s) => (none, s)
  | (true, s) => if 46 ∉ n then (some n, s) else match walk_ W n (dots n) s with
    | ((regular, complete), s) => match loaded_ W n (u "__name__") s with
      | (x, s) =>
        let r := if s.exc = none ∧ regular = true ∧ (complete = false ∨ x = none) then mk W (top n) s else (some n, s)
        if r.2.exc ≠ none then (none, r.2) else r
/-- lazy_import_resolve_impl() from `done` on, with the set `resolving` or NULL (:533-561) -/
def done_ (z : Lz O) (held : Bool) (o : Option (Obj O)) (s : St O S) : R O S (Obj O) :=
  let r : R O S (Obj O) := match o with
    | none => (none, cause_ W z s)
    | some o => match path_ W z s with
      | (none, s) => (none, s)
      | (some p, s) => let d := W.num (.discardLazy p) s; if d.1 < 0 then (none, d.2) else (some o, d.2)
  let t : R O S (Obj O) := if held = false then r else match W.try_ (.discard z.id) r.2 with
    | (false, s) => (none, s)
    | (true, s) => (r.1, { s with resolving := without z.id s.resolving })
  (t.1, W.eff .leave t.2)
/-- From lazy_import_resolve_result() on (:519-531): the object, and *imported_module -/
def second_ (load : Load O S) (z : Lz O) (want : Bool) (f : Obj O) (o : Option (Obj O)) (s : St O S) : (Option (Obj O) × Option (Obj O)) × St O S := match result_ load o s with
  | (none, s) => ((none, none), s)
  | (some o, s) =>
    let m := if want = true ∧ W.isModule o s.out = true ∧ W.isDefault f s.out = true then some o else none
    if z.first = none then ((some o, m), s) else (((replay_ W load o z s).1, m), (replay_ W load o z s).2)
/-- _PyEval_ImportNameWithImport() for the whole name, and the rest -/
def again_ (load : Load O S) (z : Lz O) (want : Bool) (f : Obj O) (globals : Option O) (fl : From O) (s : St O S) : (Option (Obj O) × Option (Obj O)) × St O S :=
  second_ W load z want f (W.call (.import_ f globals z.rootName fl) s).1 (W.call (.import_ f globals z.rootName fl) s).2
/-- From the import on (:494-531) -/
def fetch_ (load : Load O S) (z : Lz O) (want : Bool) (f : Obj O) (globals : Option O) (fl : From O) (n : Str) (s : St O S) : (Option (Obj O) × Option (Obj O)) × St O S :=
  match W.call (.import_ f globals n fl) s with
  | (none, s) => second_ W load z want f none s
  | (some o, s) => if n ≠ z.rootName then
      let s := { s with active := fun j => if j = z.rootId then true else s.active j, hasSub := true }
      if W.isExactModule o s.out = false then again_ W load z want f globals fl s else
      let p := W.num (.contains (W.dict o) (u "__path__")) s
      if p.1 < 0 then second_ W load z want f none p.2 else if p.1 = 0 then again_ W load z want f globals fl p.2 else second_ W load z want f (some o) p.2
    else if W.isDefault f s.out = false then second_ W load z want f (some o) s else
      let c := W.num (.clearSub n) s
      if c.1 < 0 then second_ W load z want f none c.2 else second_ W load z want f (some o) c.2
/-- lazy_import_resolve_impl() with an error, from `done` on -/
def fails_ (z : Lz O) (held : Bool) (s : St O S) : (Option (Obj O) × Option (Obj O)) × St O S := let r := done_ W z held none s; ((r.1, none), r.2)
/-- lazy_import_resolve_impl() from PyEval_GetGlobals() on (:431-562), with the fromlist -/
def import_ (load : Load O S) (z : Lz O) (want : Bool) (fl : From O) (s : St O S) : (Option (Obj O) × Option (Obj O)) × St O S :=
  let g := W.globals s.out
  match W.get (.item z.builtins (u "__import__")) s with
  | (.bad, s) => fails_ W z true s
  | (.missing, s) => fails_ W z true (W.eff (.error .importError (u "__import__ not found")) s)
  | (.found f, s) => match (if z.first = none ∧ noNames z.rootAttr = true ∧ W.isDefault f s.out ∧ z.builtins = W.interpBuiltins s.out then short_ W z.rootName s else (some z.rootName, s)) with
    | (none, s) => fails_ W z true s
    | (some n, s) => let r := fetch_ W load z want f g fl n s; let d := done_ W z true r.1.1 r.2; ((d.1, r.1.2), d.2)
/-- lazy_import_resolve_impl() from PySet_Add() on (:414-562) -/
def run_ (load : Load O S) (z : Lz O) (want : Bool) (s : St O S) : (Option (Obj O) × Option (Obj O)) × St O S := match W.try_ (.setAdd z.id) s with
  | (false, s) => fails_ W z true s
  | (true, s) =>
    let s := { s with resolving := s.resolving.map (z.id :: ·) }
    match z.first, isTuple z.rootAttr with
    | some a, true => (match W.try_ (.tuple a) s with | (true, s) => import_ W load z want (.one a) s | (false, s) => fails_ W z true s)
    | _, _ => import_ W load z want (match z.rootAttr with | none => .none_ | some a => .attr a) s
/-- lazy_import_resolve_impl() (:368-562): the object, and what is stored in *imported_module, which is asked for by `want` -/
def resolve_ (load : Load O S) (z : Lz O) (want : Bool) (s : St O S) : (Option (Obj O) × Option (Obj O)) × St O S :=
  if isResolving_ z s ≠ 0 then (match name_ W z s with
    | (none, s) => ((none, none), s)
    | (some n, s) => match W.try_ (.str (u "cannot import name " ++ W.reprStr n ++ u " (most likely due to a circular import)")) s with
      | (false, s) => ((none, none), s)
      | (true, s) => ((none, none), W.eff (.cycleError (u "cannot import name " ++ W.reprStr n ++ u " (most likely due to a circular import)") z.rootName) s)) else
  match W.try_ (.enter (u " while resolving a lazy import")) s with
  | (false, s) => ((none, none), s)
  | (true, s) => if s.resolving = none then (match W.try_ .newSet s with
      | (false, s) => fails_ W z false s
      | (true, s) => run_ W load z want { s with resolving := some [] }) else run_ W load z want s
/-- _PyImport_LoadLazyImportTstate() (:565-568). It calls itself for a lazy import that an import gives; `deep` is what the call gives that is n + 1 calls inside the first. -/
def load_ (deep : Load O S) : Nat → Load O S
  | 0 => deep
  | n + 1 => fun z s => let r := resolve_ W (load_ deep n) z false s; (r.1.1, r.2)
/-- lazy_import_resolve() (:714-717), the method resolve(), with an argument that it does not look at -/
def method_ (load : Load O S) (z : Lz O) (_args : Option O) (s : St O S) : R O S (Obj O) := load z s
/-- The parts of a dotted name behind the first one -/
def chain_ (z : Lz O) (n : Str) : List (Nat × Nat) → St O S → R O S (Lz O)
  | [], s => (some z, s)
  | (a, b) :: l, s => match W.try_ (.find n) s with
    | (false, s) => (none, s)
    | (true, s) => match mk W ((n.take b).drop a) s with
      | (none, s) => (none, s)
      | (some t, s) => match new_ W none none (some (.lazy z)) (.attr (.str t)) s with
        | some (some z, s) => chain_ z n l s
        | some (none, s) => (none, s)
        | none => (none, s)
/-- Where the parts of a name behind its first '.' begin and end -/
def parts (n : Str) : List (Nat × Nat) := match dots n with | [] => [] | d :: l => ((d :: l).map (· + 1)).zip (l ++ [n.length])
def Lz.at : Lz O → Option O → Int → Lz O | .root i b n a _ _, c, f => .root i b n a c f | .proj i z a _ _, c, f => .proj i z a c f
/-- One round of _PyLazyImport_LoadChild() (:572-604) for the name n -/
def child1_ (load : Load O S) (b : O) (c : Option O) (f : Int) (n : Str) (s : St O S) : R O S (Obj O) :=
  let z : R O S (Lz O) := match new_ W none (some b) (some (.str n)) .null s with | some r => r | none => (none, s)
  match W.try_ (.find n) z.2 with
  | (false, s) => (none, s)
  | (true, s) => match z.1 with
    | none => (none, s)
    | some z => match chain_ W z n (parts n) s with
      | (none, s) => (none, s)
      | (some z, s) => load (z.at c f) s
/-- _PyLazyImport_LoadChild() (:572-612), for a declaration that is a root with lz_builtins b, lz_from from_, lz_code c and lz_instr_offset f -/
def child_ (load : Load O S) (b : O) (from_ : Str) (c : Option O) (f : Int) (n : Str) (s : St O S) : R O S (Obj O) :=
  match child1_ W load b c f n s with
  | (some r, s) => if W.isModule r s.out ∧ from_ ≠ n then (let p := W.num (.contains (W.dict r) (u "__path__")) s; if p.1 = 0 then child1_ W load b c f from_ p.2 else (some r, p.2)) else (some r, s)
  | r => r
/-- lazy_import_replace_child() (:626-667) -/
def replace_ (z : Lz O) (name : Str) (space : O) (child value : Obj O) (s : St O S) : Int × St O S := match z with
  | .root .. => (0, s)
  | .proj .. =>
    let n := z.rootName
    match W.try_ (.find n) s with
    | (false, s) => (-1, s)
    | (true, s) => if 46 ∉ n then (0, s) else
      let last := lastPart n
      let parent := n.take (n.length - last.length - 1)
      if last.length ≠ name.length then (0, s) else match W.try_ (.tail n) s with
        | (false, s) => (-1, s)
        | (true, s) => if last ≠ name then (0, s) else match mk W parent s with
          | (none, s) => (-1, s)
          | (some _, s) => match W.modules s.out with
            | none => (0, s)
            | some ms => match W.get (.item ms parent) s with
              | (.bad, s) => (-1, s)
              | (.missing, s) => (0, s)
              | (.found p, s) => if W.isModule p s.out ∧ W.dict p = space then W.num (.replaceIf space name child value) s else (1, s)
/-- _PyLazyImport_Reify() (:670-711) -/
def reify_ (load : Load O S) (z : Lz O) (name : Str) (space : O) (s : St O S) : R O S (Obj O) := match resolve_ W load z true s with
  | ((none, _), s) => (none, s)
  | ((some v, m), s) =>
    let ends (r : Int × St O S) : R O S (Obj O) := (if r.1 < 0 then none else some v, r.2)
    match W.space space with
    | .readOnly => (some v, s)
    | .dict => let r := W.num (.replaceIf space name (.lazy z) v) s
      (match m with | some m => if r.1 = 0 then ends (replace_ W z name space m v r.2) else ends r | none => ends r)
    | .mapping => match W.get (.item space name) s with
      | (.bad, s) => (none, s)
      | (.missing, s) => (some v, s)
      | (.found c, s) => if c = .lazy z then ends (W.num (.setItem space name v) s) else (some v, s)
end
end PyLean.CoreLibs.Lzo

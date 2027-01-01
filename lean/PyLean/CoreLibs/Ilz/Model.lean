import PyLean.CoreLibs.Flp.Model

/-! Lazy imports: what is registered when a lazy import is declared, and how a pending submodule is loaded and forgotten. Python/import.c:4157-4583 and 5583-5604, CPython 3.15.2, as it is written. Objects, exceptions too, are of a type O; `none` is NULL. -/

namespace PyLean.CoreLibs.Ilz
open PyLean.CoreLibs.Flp (T cs)

/-- What is there when a function is called -/
structure St (O S : Type) where
  /-- the exception that is set -/
  exc : Option O
  /-- interp->imports: lazy_modules, which is the set sys.lazy_modules; lazy_pending_submodules, a dict of dicts; lazy_imports_filter -/
  lazyModules : Option O
  pending : Option O
  filter : Option O
  /-- all the rest, the contents of the modules, sets and dicts too -/
  out : S

/-- The answer of PyDict_GetItemRef() and PyObject_GetOptionalAttr(): -1, 0, or 1 with the object -/
inductive Got (O : Type) | bad | missing | found (o : O)
  deriving DecidableEq
/-- A call that gives an object, with its arguments -/
inductive Call (O : Type) where
  /-- import_get_module(tstate, name); PyImport_GetModule(name) -/
  | lookup (name : O) | getModule (name : O)
  /-- import_find_and_load_with_name(tstate, name, find, notFound), entry implevel-load; _PyLazyImport_LoadChild(tstate, source, name) -/
  | findWith (name find notFound : O) | loadChild (source name : O)
  /-- PyDict_New(); PyUnicode_FromFormat("%U.%U", a, b); PyTuple_Pack(1, o) -/
  | newDict | join (a b : O) | pack (o : O)
  /-- _PyImport_GetAbsName(tstate, name, globals, level) -/
  | absName (name globals : O) (level : Int)
  /-- PyObject_Vectorcall(f, args, 3, NULL) -/
  | vector (f : O) (args : List O)
  /-- PyImport_ImportModuleLevelObject(name, globals, locals, fromlist, level), entry implevel-object -/
  | importLevel (name globals : O) (locals : Option O) (fromlist : O) (level : Int)
  /-- _PyLazyImport_New(frame, builtins, name, fromlist) (Objects/lazyimportobject.c) -/
  | newLazy (frame builtins name fromlist : O)
/-- A call that gives a number: PySet_Add(); PyDict_SetItem(); PyDict_SetDefaultRef(d, k, v, NULL); PyDict_Contains(); PyDict_Pop(d, k, NULL); _PyDict_DelItemIf(d, k, test, x); _PyModuleSpec_IsInitializing(); PyObject_IsTrue(); _PyImport_DiscardLazyModule(interp, name) -/
inductive Num (O : Type) where
  | setAdd (l o : O) | setItem (d k v : O) | setDefault (d k v : O) | contains (d k : O) | pop (d k : O) | delItemIf (d k : O) (test : O → O → Int) (x : O)
  | isInitializing (spec : O) | isTrue (o : O) | discardLazy (name : O)
/-- PyDict_GetItemRef(d, k, &v), for ensure_lazy_pending_submodules() _PyDict_GetItemRef_Unicode_LockHeld(); PyObject_GetOptionalAttr(o, k, &v) -/
inductive Get (O : Type) where
  | item (d k : O) | attr (o k : O)
inductive Cls | valueError | typeError | syntaxError
  deriving DecidableEq
/-- PyErr_SetString(class, text); PyErr_Format(class, format, o), and with the text that stands for Py_TYPE(o)->tp_name; remove_importlib_frames(tstate), entry impframes-trim -/
inductive Eff (O : Type) where
  | error (c : Cls) (t : T) | format (c : Cls) (t : T) (o : O) | formatText (c : Cls) (t name : T) | trim

/-- What is outside. Each call gets the whole state, with the exception that is set, and leaves one. -/
structure World (O S : Type) where
  nothing : O
  no : O
  /-- the str that is kept for a name, &_Py_ID(t) -/
  id : T → O
  call : Call O → St O S → Option O × St O S
  num : Num O → St O S → Int × St O S
  get : Get O → St O S → Got O × St O S
  eff : Eff O → St O S → St O S
  /-- PyUnicode_Check(); the characters of a str as numbers; the items of a tuple, `none` for another object; tp_name of the type; PyModule_GetDict() of a module -/
  isStr : O → Bool
  text : O → List Nat
  items : O → Option (List O)
  typeName : O → T
  dict : O → O
  /-- PyModule_Check(), PyModule_CheckExact(); PyDict_GET_SIZE(); _PyLazyImport_IsActive() -/
  isModule : O → S → Bool
  isExactModule : O → S → Bool
  size : O → S → Nat
  isActive : O → S → Bool
  /-- whether the type has Py_TPFLAGS_INLINE_VALUES; _PyObject_TryGetInstanceAttribute(o, k, &v): `none` for false, else v -/
  inlineValues : O → S → Bool
  inlineAttr : O → O → S → Option (Option O)
  /-- PyErr_ExceptionMatches(PyExc_Exception) for this exception -/
  isException : O → Bool
  /-- _PyEval_GetFrame(), and f_globals and f_locals of a frame -/
  frame : S → Option O
  globalsOf : O → S → Option O
  localsOf : O → S → Option O
  /-- PyUnicode_FindChar(name, '.', 0, stop, -1): `none` when it works, else, for the answer -2, the exception that is set then -/
  findFails : O → Nat → S → Option (Option O)
  /-- PyUnicode_Substring(name, start, stop): the str, or NULL with this exception -/
  sub : O → Nat → Nat → S → Except O O

/-- The last '.' of the first `stop` characters, or `none` for -1 -/
def lastDot (t : List Nat) : Nat → Option Nat
  | 0 => none
  | n + 1 => if t[n]? = some 46 then some n else lastDot t n
/-- lazy_submodule_matches() (:4373-4377) -/
def matches_ {O : Type} [DecidableEq O] (value expected : O) : Int := if value = expected then 1 else 0

section
variable {O S : Type} [DecidableEq O] (W : World O S)
/-- `loaded` for a module with this spec (:4177-4187) -/
def ready_ (spec : O) (s : St O S) : Bool := if W.inlineValues spec s.out = true then (match W.inlineAttr spec (W.id (cs "_initializing")) s.out with
  | none => false
  | some none => true
  | some (some i) => decide (i = W.no)) else false
/-- lazy_modules_add() (:4161-4199): the answer, and what is stored in *existing_mod_p, `none` for nothing; `wants` stands for a pointer that is not NULL -/
def add_ (wants : Bool) (name : O) (s : St O S) : Int × Option (Option O) × St O S :=
  let m := W.call (.lookup name) s
  if m.1 = none ∧ m.2.exc ≠ none then (-1, none, m.2) else
  let l : Option Bool × St O S := match m.1 with
    | none => (some false, m.2)
    | some mod => if mod = W.nothing then (some false, m.2) else
      if W.isModule mod m.2.out = true then
        match W.get (.item (W.dict mod) (W.id (cs "__spec__"))) m.2 with
        | (.bad, s) => (none, s)
        | (.missing, s) => (some true, s)
        | (.found spec, s) => if spec = W.nothing then (some true, s) else
          (some (ready_ W spec s), s)
      else (some true, m.2)
  match l with
  | (none, s) => (-1, none, s)
  | (some loaded, s) =>
    let stored := if wants = true then some m.1 else none
    if loaded = true then (0, stored, s) else match s.lazyModules with
      | none => (0, stored, s)
      | some l => let a := W.num (.setAdd l name) s; (a.1, stored, a.2)
/-- ensure_lazy_pending_submodules() (:4201-4221) -/
def ensure_ (pending parent : O) (s : St O S) : Option O × St O S := match W.get (.item pending parent) s with
  | (.bad, s) => (none, s)
  | (.found d, s) => (some d, s)
  | (.missing, s) => match W.call .newDict s with
    | (none, s) => (none, s)
    | (some d, s) => let n := W.num (.setItem pending parent d) s; if n.1 < 0 then (none, n.2) else (some d, n.2)
/-- The body of the loop of register_lazy_on_parent() (:4242-4271), from the '.' at dot on, for the first `stop` characters of the name; the answer is err -/
def level_ (pending name source : O) (dot stop : Nat) (s : St O S) : Int × St O S :=
  match W.sub name 0 dot s.out with
  | .error x => (-1, { s with exc := some x })
  | .ok parent => match W.sub name (dot + 1) stop s.out with
    | .error x => (-1, { s with exc := some x })
    | .ok child =>
      let d := ensure_ W pending parent s
      let c := match W.sub name 0 stop d.2.out with
        | .error x => (none, { d.2 with exc := some x })
        | .ok full => W.call (.lookup full) d.2
      let value := if c.1 ≠ none ∧ c.1 ≠ some W.nothing then W.nothing else source
      match d.1 with
      | none => (-1, c.2)
      | some subs => if c.2.exc ≠ none then (-1, c.2) else if source = W.nothing then W.num (.setDefault subs child value) c.2 else W.num (.setItem subs child value) c.2
/-- The loop; the first number bounds the turns, which are fewer than the characters and one (theorem walk_is). -/
def walk_ (pending name source : O) : Nat → Nat → St O S → Int × St O S
  | 0, _, s => (0, s)
  | n + 1, stop, s => match W.findFails name stop s.out with
    | some x => (-1, { s with exc := x })
    | none => match lastDot (W.text name) stop with
      | none => (0, s)
      | some dot => let e := level_ W pending name source dot stop s; if e.1 < 0 then (-1, e.2) else walk_ pending name source n dot e.2
/-- register_lazy_on_parent() (:4223-4273) -/
def register_ (name source : O) (s : St O S) : Int × St O S := match s.pending with
  | none => (0, s)
  | some p => walk_ W p name source ((W.text name).length + 1) (W.text name).length s
/-- register_from_lazy_on_parent() (:4275-4300) -/
def registerFrom_ (existing : Option O) (absName frm : O) (s : St O S) : Int × St O S :=
  let c : Int × St O S := match existing with
    | none => (0, s)
    | some m => if W.isModule m s.out = true then W.num (.contains (W.dict m) frm) s else (0, s)
  if c.1 ≠ 0 then (if c.1 < 0 then -1 else 0, c.2) else
  match W.call (.join absName frm) c.2 with
  | (none, s) => (-1, s)
  | (some full, s) => let a := add_ W false full s; if a.1 = 0 then register_ W full W.nothing a.2.2 else (a.1, a.2.2)

/-- PyErr_ExceptionMatches(PyExc_Exception) -/
def isExc_ (s : St O S) : Bool := match s.exc with | none => false | some e => W.isException e
/-- `__spec__` of a module, and _PyModuleSpec_IsInitializing() of it, as it stands three times (:4332-4336, 4350-4354, 4440-4442) -/
def init_ (o : O) (s : St O S) : Int × St O S := match W.get (.attr o (W.id (cs "__spec__"))) s with
  | (.bad, s) => (-1, s)
  | (.missing, s) => (0, s)
  | (.found spec, s) => W.num (.isInitializing spec) s
/-- Whether the module that import_get_module() gave is being initialized (:4331-4336, 4348-4354) -/
def busy_ (m : Option O × St O S) : Int × St O S := match m with
  | (none, s) => (if s.exc ≠ none then -1 else 0, s)
  | (some o, s) => init_ W o s
/-- _PyImport_ClearLazySubmodule(), from the dict `subs` of the parent, which has the child (:4329-4363); the answer is rc -/
def release_ (name parent child subs : O) (bind : Int) (s : St O S) : Int × St O S :=
  let l := busy_ W (W.call (.lookup name) s)
  if l.1 ≠ 0 then (if isExc_ W l.2 = true then (0, { l.2 with exc := none }) else (if l.1 < 0 then -1 else 0, l.2)) else
  let m := W.call (.lookup parent) l.2
  let i := busy_ W m
  let i := match m.1 with
    | none => i
    | some mod => if bind ≠ 0 ∧ i.1 = 0 ∧ W.isExactModule mod i.2.out = true then
        let c := W.num (.contains subs child) i.2
        if 0 < c.1 then match W.call (.lookup name) c.2 with
          | (none, s) => (0, s)
          | (some v, s) => if v = W.nothing then (0, s) else let d := W.num (.setDefault (W.dict mod) child v) s; (if d.1 < 0 then -1 else 0, d.2)
        else (0, c.2)
      else i
  if i.1 < 0 then (-1, i.2) else if i.1 ≠ 0 then W.num (.setItem subs child W.nothing) i.2 else W.num (.pop subs child) i.2
/-- _PyImport_ClearLazySubmodule() (:4302-4371) -/
def clear_ (name : O) (bind : Int) (s : St O S) : Int × St O S := match s.pending with
  | none => (0, s)
  | some p => if W.size p s.out = 0 then (0, s) else
    let stop := (W.text name).length
    match W.findFails name stop s.out with
    | some x => (-1, { s with exc := x })
    | none => match lastDot (W.text name) stop with
      | none => (0, s)
      | some dot => match W.sub name 0 dot s.out, W.sub name (dot + 1) stop s.out with
        | .error _, .error x => (-1, { s with exc := some x })
        | .error x, .ok _ => (-1, { s with exc := some x })
        | .ok _, .error x => (-1, { s with exc := some x })
        | .ok parent, .ok child => match W.get (.item p parent) s with
          | (.bad, s) => (-1, s)
          | (.missing, s) => (0, s)
          | (.found subs, s) => let c := W.num (.contains subs child) s
            if 0 < c.1 then let r := release_ W name parent child subs bind c.2; (if r.1 < 0 then -1 else 0, r.2) else (if c.1 < 0 then -1 else 0, c.2)

/-- _PyImport_TryLoadLazySubmodule(), the import of the child (:4408-4421) -/
def load_ (md source full : O) (suppress : Int) (s : St O S) : Option O × St O S :=
  let c : Bool × St O S := if source ≠ W.nothing ∧ suppress = 0 then
      (if W.isActive source s.out = true then (true, s) else let n := W.num (.contains md (W.id (cs "__getattr__"))) s; (decide (n.1 = 0), n.2))
    else (false, s)
  if c.1 = true then W.call (.loadChild source full) c.2 else
  let m := W.call (.getModule full) c.2
  if (m.1 = none ∧ m.2.exc = none) ∨ m.1 = some W.nothing then W.call (.findWith full (W.id (cs "_find_and_load_lazy_submodule")) W.nothing) m.2 else m
/-- _PyImport_TryLoadLazySubmodule(), the last two conditions (:4449-4450), from :4447 on -/
def bind_ (md attr subs mod : O) (s : St O S) : Option O × St O S :=
  let a := W.num (.setItem md attr mod) s
  if a.1 < 0 then (none, a.2) else
  let p := W.num (.pop subs attr) a.2
  if p.1 < 0 then (none, p.2) else (some mod, p.2)
/-- _PyImport_TryLoadLazySubmodule(), from the source that stands in the dict `subs` of the parent, and the full name (:4407-4450) -/
def child_ (md attr subs source full : O) (suppress : Int) (s : St O S) : Option O × St O S := match load_ W md source full suppress s with
  | (none, s) =>
    let exc := s.exc
    let l := W.call (.lookup full) { s with exc := none }
    let s := match l.1 with
      | none => l.2
      | some o => if o = W.nothing then l.2 else (W.num (.setDefault subs attr source) (W.num (.delItemIf md attr matches_ o) l.2).2).2
    (none, W.eff .trim { s with exc := exc })
  | (some mod, s) =>
    let i := if mod = W.nothing then (0, s) else init_ W mod s
    let i : Int × St O S := if i.1 < 0 ∧ isExc_ W i.2 = true then (0, { i.2 with exc := none }) else i
    if mod = W.nothing ∨ i.1 < 0 then (none, i.2) else if i.1 ≠ 0 then (some mod, i.2) else bind_ W md attr subs mod i.2
/-- _PyImport_TryLoadLazySubmodule() (:4379-4459): the module, *recheck_dict and the state -/
def tryLoad_ (module attr : O) (suppress : Int) (s : St O S) : Option O × Int × St O S :=
  let md := W.dict module
  match W.get (.item md (W.id (cs "__name__"))) s with
  | (.bad, s) => (none, 0, s)
  | (.missing, s) => (none, 0, s)
  | (.found modName, s) => if W.isStr modName = false then (none, 0, s) else match s.pending with
    | none => (none, 0, s)
    | some p => match W.get (.item p modName) s with
      | (.bad, s) => (none, 0, s)
      | (.missing, s) => (none, 0, s)
      | (.found subs, s) => match W.get (.item subs attr) s with
        | (.bad, s) => (none, 1, s)
        | (.missing, s) => (none, 1, s)
        | (.found source, s) => match W.call (.join modName attr) s with
          | (none, s) => (none, 1, s)
          | (some full, s) => let r := child_ W md attr subs source full suppress s; (r.1, 1, r.2)

/-- The loop over the fromlist in _PyImport_LazyImportModuleLevelObject() (:4559-4567) -/
def each_ (existing : Option O) (absName : O) : List O → St O S → Bool × St O S
  | [], s => (true, s)
  | x :: l, s => let c := registerFrom_ W existing absName x s; if c.1 < 0 then (false, c.2) else each_ existing absName l c.2
/-- _PyImport_LazyImportModuleLevelObject(), from _PyLazyImport_New() on (:4550-4582) -/
def new_ (frame builtins absName fromlist : O) (s : St O S) : Option O × St O S := match W.call (.newLazy frame builtins absName fromlist) s with
  | (none, s) => (none, s)
  | (some res, s) =>
    let a := add_ W true absName s
    if a.1 < 0 then (none, a.2.2) else
    let existing := a.2.1.getD none
    match W.items fromlist with
    | some (x :: l) => let e := each_ W existing absName (x :: l) a.2.2; (if e.1 = true then some res else none, e.2)
    | _ => let n := register_ W absName res a.2.2; (if n.1 < 0 then none else some res, n.2)
/-- The same, from the check of the fromlist on (:4538-4549) -/
def declare_ (frame builtins absName fromlist : O) (s : St O S) : Option O × St O S :=
  match (W.items fromlist).bind fun l => l.find? fun x => !W.isStr x with
  | some x => (none, W.eff (.formatText .typeError (cs "Item in ``from list'' must be str, not %.200s") (W.typeName x)) s)
  | none => new_ W frame builtins absName fromlist s
/-- The same, from the call of the filter on, which gets `modname` as its first argument (:4515-4536) -/
def ask_ (filter modname frame name builtins globals absName : O) (locals : Option O) (fromlist : O) (level : Int) (s : St O S) : Option O × St O S :=
  match W.call (.vector filter [modname, absName, fromlist]) s with
  | (none, s) => (none, s)
  | (some decision, s) => let t := W.num (.isTrue decision) s
    if t.1 < 0 then (none, t.2) else if t.1 = 0 then W.call (.importLevel name globals locals fromlist level) t.2 else declare_ W frame builtins absName fromlist t.2
/-- The same, from PyImport_GetLazyImportsFilter() on (:4501-4514) -/
def filtered_ (frame name builtins globals absName : O) (locals : Option O) (fromlist : O) (level : Int) (s : St O S) : Option O × St O S := match s.filter with
  | none => declare_ W frame builtins absName fromlist s
  | some filter => match W.get (.item globals (W.id (cs "__name__"))) s with
    | (.bad, s) => (none, s)
    | (.missing, s) => ask_ W filter W.nothing frame name builtins globals absName locals fromlist level s
    | (.found m, s) => ask_ W filter m frame name builtins globals absName locals fromlist level s
/-- _PyImport_LazyImportModuleLevelObject() (:4461-4583) -/
def lazyImport_ (name builtins globals : O) (locals fromlist : Option O) (level : Int) (s : St O S) : Option O × St O S :=
  if W.isStr name = false then (none, W.eff (.format .typeError (cs "module name must be a string, got %T") name) s) else
  if level < 0 then (none, W.eff (.error .valueError (cs "level must be >= 0")) s) else
  match W.call (.absName name globals level) s with
  | (none, s) => (none, s)
  | (some absName, s) =>
    let bad := (none, W.eff (.error .syntaxError (cs "'lazy import' is only allowed at module level")) s)
    match W.frame s.out with
    | none => bad
    | some frame => if W.globalsOf frame s.out ≠ W.localsOf frame s.out then bad else
      let f := match fromlist with
        | some f => if W.isStr f = true then W.call (.pack f) s else (some f, s)
        | none => (some W.nothing, s)
      match f with
      | (none, s) => (none, s)
      | (some fromlist, s) => filtered_ W frame name builtins globals absName locals fromlist level s
/-- _imp._set_lazy_attributes(modobj, name) (:5583-5604) -/
def setAttributes_ (_module _modobj name : O) (s : St O S) : Option O × St O S :=
  let d := W.num (.discardLazy name) s
  if d.1 < 0 then (none, d.2) else
  let c := clear_ W name 0 d.2
  if c.1 < 0 then (none, c.2) else (some W.nothing, c.2)
end
end PyLean.CoreLibs.Ilz

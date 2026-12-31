/-! The proxy of `frame.f_locals` in Objects/frameobject.c (:42-957), CPython 3.15.2, as it is written -/

namespace PyLean.CoreLibs.Flp

abbrev T := List Char
def cs (s : String) : T := s.toList
def num (n : Nat) : T := cs (toString n)

/-- An exception: an object of the outside, one that is made here from a class and a text, or the KeyError of _PyErr_SetKeyError(), whose argument is the key itself -/
inductive Exc (O : Type) | out (e : O) | msg (cls : String) (text : T) | key (k : O)
  deriving DecidableEq

/-- What a frame object has: the array of the fast locals, where `none` is NULL, f_extra_locals (`none` is NULL, else what the dict holds, in its order) and f_overwritten_fast_locals (`none` is NULL, else the tuple) -/
structure Fr (O : Type) where
  fast : List (Option O)
  extra : Option (List (O × O))
  saved : Option (List O)
  deriving DecidableEq
/-- The frames, what the cells hold, the objects whose repr() is under way (the list of Py_ReprEnter(), the last one first), and all the rest -/
structure St (O S : Type) where
  frames : O → Fr O
  cells : O → Option O
  reprs : List O
  out : S
abbrev Op (O S α : Type) := St O S → Except (Exc O) α × St O S

/-- What the functions ask of the outside. The first group cannot change; each call of the second one can raise and can change everything. -/
structure World (O S : Type) where
  none : O
  /-- co_localsplusnames and co_localspluskinds of the code of a frame -/
  names : O → List O
  kinds : O → List Nat
  /-- PyObject_Hash() of a name, which is a str and has one -/
  nameHash : O → Int
  isCell : O → Bool
  immortal : O → Bool
  isFrame : O → Bool
  /-- the frame of a FrameLocalsProxy, and `none` for an object of another type; PyDict_Check() -/
  proxy : O → Option O
  isDict : O → Bool
  /-- the name of the class of an object, as %T gives it -/
  typeName : O → T
  /-- Is the exception a KeyError or of a subclass? -/
  isKeyError : O → Bool
  hash : O → Op O S Int
  /-- PyObject_RichCompareBool(name, key, Py_EQ) -/
  eq : O → O → Op O S Bool
  repr : O → Op O S T
  /-- The lookup of a key in a dict that holds these items (with the hash of the key): the place of the item in the dict as it is then -/
  find : List (O × O) → O → Op O S (Option Nat)
  /-- PyMapping_Keys() and PyObject_GetItem() of an object that is no proxy -/
  keys : O → Op O S (List O)
  item : O → O → Op O S O
  /-- PyDict_Update() of a dict that holds these items with an object that is no proxy: what it holds then -/
  update : List (O × O) → O → Op O S (List (O × O))
  /-- PyObject_RichCompare() and PyObject_Repr() of a dict that holds these items -/
  compare : List (O × O) → O → Nat → Op O S O
  reprDict : List (O × O) → Op O S T

/-- What a function answers: an object that was there before, True or False, or a new object, told by what it holds. `lost`: NotImplemented, and the exception is still set. -/
inductive Ans (O : Type)
  | obj (o : O) | bool (b : Bool) | list (l : List O) | iter (l : List O) | pairs (l : List (O × O)) | dict (d : List (O × O)) | proxy (f : O) | str (t : T) | notImplemented | lost (e : Exc O)
  deriving DecidableEq
abbrev Res (O S : Type) := Except (Exc O) (Ans O) × St O S

variable {O S : Type} [DecidableEq O]

def St.on (s : St O S) (f : O) (g : Fr O → Fr O) : St O S := { s with frames := fun f' => if f' = f then g (s.frames f) else s.frames f' }
/-- The items of a dict behind PyDict_SetItem(), where the lookup has found the place r or none: an old item keeps its key and its place. -/
def dictPut (d : List (O × O)) (r : Option Nat) (k v : O) : List (O × O) := match r with
  | none => d ++ [(k, v)]
  | some j => d.modify j fun p => (p.1, v)

section
variable (W : World O S) (f : O)

/-- _PyLocals_GetKind(): CO_FAST_HIDDEN is 0x10, CO_FAST_CELL 0x40, CO_FAST_FREE 0x80. -/
def kind_ (i : Nat) : Nat := (W.kinds f).getD i 0
/-- framelocalsproxy_getval() (:42-82) -/
def getval_ (i : Nat) (s : St O S) : Option O := match (s.frames f).fast.getD i none with
  | none => none
  | some v => if (kind_ W f i = 0x80 ∨ kind_ W f i &&& 0x40 ≠ 0) ∧ W.isCell v = true then s.cells v else some v
/-- framelocalsproxy_hasval() (:84-93) -/
def hasval_ (i : Nat) (s : St O S) : Bool := match getval_ W f i s with | none => false | some _ => true

/-- The first loop of framelocalsproxy_getkeyindex() (:119-143), over the names with their places: found, and what is returned from within the loop, with the value for read -/
def same_ (key : O) (read : Bool) (s : St O S) : List (O × Nat) → Bool → Bool × Option (Nat × Option O)
  | [], found => (found, none)
  | (name, i) :: l, found =>
    if name = key then
      if read = true then match getval_ W f i s with
        | some v => (true, some (i, some v))
        | none => same_ key read s l true
      else if kind_ W f i &&& 0x10 = 0 then (true, some (i, none)) else same_ key read s l true
    else same_ key read s l found
/-- The second loop (:151-182) -/
def equal_ (key : O) (h : Int) (read : Bool) : List (O × Nat) → Op O S (Option (Nat × Option O))
  | [], s => (.ok none, s)
  | (name, i) :: l, s =>
    if W.nameHash name ≠ h then equal_ key h read l s else match W.eq name key s with
    | (.error e, s) => (.error e, s)
    | (.ok same, s) =>
      if same = true then
        if read = true then match getval_ W f i s with
          | some v => (.ok (some (i, some v)), s)
          | none => equal_ key h read l s
        else if kind_ W f i &&& 0x10 = 0 then (.ok (some (i, none)), s) else equal_ key h read l s
      else equal_ key h read l s
/-- framelocalsproxy_getkeyindex() (:95-185): an exception for -2, `none` for -1, else the index and what is put to *value_ptr -/
def getkeyindex_ (key : O) (read : Bool) (s : St O S) : Except (Exc O) (Option (Nat × Option O)) × St O S := match W.hash key s with
  | (.error e, s) => (.error e, s)
  | (.ok h, s) => match same_ W f key read s (W.names f).zipIdx false with
    | (_, some r) => (.ok (some r), s)
    | (true, none) => (.ok none, s)
    | (false, none) => equal_ W f key h read (W.names f).zipIdx s

/-- PyErr_Format(PyExc_KeyError, "local variable '%R' is not defined", key) (:215) -/
def undefined_ (key : O) (s : St O S) : Except (Exc O) O × St O S := match W.repr key s with
  | (.error e, s) => (.error e, s)
  | (.ok t, s) => (.error (.msg "KeyError" (cs "local variable '" ++ t ++ cs "' is not defined")), s)
/-- framelocalsproxy_getitem() (:187-217) -/
def getitem_ (key : O) (s : St O S) : Except (Exc O) O × St O S := match getkeyindex_ W f key true s with
  | (.error e, s) => (.error e, s)
  | (.ok (some (_, some v)), s) => (.ok v, s)
  | (.ok _, s) => match (s.frames f).extra with
    | none => undefined_ W key s
    | some d => match W.find d key s with
      | (.error e, s) => (.error e, s)
      | (.ok r, s) => match r.bind fun j => ((s.frames f).extra.getD [])[j]? with
        | some (_, v) => (.ok v, s)
        | none => undefined_ W key s

/-- add_overwritten_fast_local() (:219-244) -/
def addOverwritten_ (o : O) (s : St O S) : St O S := s.on f fun r => { r with saved := match r.saved with | none => some [o] | some l => some (l ++ [o]) }
def valueError_ : Exc O := .msg "ValueError" (cs "cannot remove local variables from FrameLocalsProxy")
/-- The part of framelocalsproxy_setitem() for a fast local (:258-294) -/
def store_ (i : Nat) (value : O) (s : St O S) : St O S :=
  let old := (s.frames f).fast.getD i none
  let cell : Option O := if kind_ W f i = 0x80 then old else if kind_ W f i &&& 0x40 ≠ 0 then old.filter W.isCell else none
  match cell with
  | some c => { s with cells := fun c' => if c' = c then some value else s.cells c' }
  | none => if some value ≠ old then
      let s := match old with | some o => if W.immortal o = false then addOverwritten_ f o s else s | none => s
      s.on f fun r => { r with fast := r.fast.set i (some value) }
    else s
/-- framelocalsproxy_setitem() (:246-321); value is NULL to delete. -/
def setitem_ (key : O) (value : Option O) (s : St O S) : Except (Exc O) Unit × St O S := match getkeyindex_ W f key false s with
  | (.error e, s) => (.error e, s)
  | (.ok (some (i, _)), s) => match value with
    | none => (.error valueError_, s)
    | some v => (.ok (), store_ W f i v s)
  | (.ok none, s) =>
    if (s.frames f).extra = none ∧ value = none then (.error (.key key), s) else
    let s := if (s.frames f).extra = none then s.on f fun r => { r with extra := some [] } else s
    match W.find ((s.frames f).extra.getD []) key s with
    | (.error e, s) => (.error e, s)
    | (.ok r, s) => match value, r with
      | none, none => (.error (.key key), s)
      | none, some j => (.ok (), s.on f fun g => { g with extra := g.extra.map (·.eraseIdx j) })
      | some v, r => (.ok (), s.on f fun g => { g with extra := g.extra.map (dictPut · r key v) })

/-- framelocalsproxy_keys() (:372-409): the loop over the fast locals, then that over the dict -/
def keysLoop_ (s : St O S) : List (O × Nat) → List O → List O
  | [], acc => acc
  | (name, i) :: l, acc => keysLoop_ s l (if hasval_ W f i s = true then acc ++ [name] else acc)
def keys_ (s : St O S) : List O :=
  let names := keysLoop_ W f s (W.names f).zipIdx []
  match (s.frames f).extra with | none => names | some d => d.foldl (fun l p => l ++ [p.1]) names
/-- framelocalsproxy_values() (:581-617) -/
def valuesLoop_ (s : St O S) : List (O × Nat) → List O → List O
  | [], acc => acc
  | (_, i) :: l, acc => valuesLoop_ s l (match getval_ W f i s with | some v => acc ++ [v] | none => acc)
def values_ (s : St O S) : List O :=
  let values := valuesLoop_ W f s (W.names f).zipIdx []
  match (s.frames f).extra with | none => values | some d => d.foldl (fun l p => l ++ [p.2]) values
/-- framelocalsproxy_items() (:619-671) -/
def itemsLoop_ (s : St O S) : List (O × Nat) → List (O × O) → List (O × O)
  | [], acc => acc
  | (name, i) :: l, acc => itemsLoop_ s l (match getval_ W f i s with | some v => acc ++ [(name, v)] | none => acc)
def items_ (s : St O S) : List (O × O) :=
  let items := itemsLoop_ W f s (W.names f).zipIdx []
  match (s.frames f).extra with | none => items | some d => d.foldl (fun l p => l ++ [(p.1, p.2)]) items
/-- framelocalsproxy_length() (:673-691) -/
def lengthLoop_ (s : St O S) : List (O × Nat) → Nat → Nat
  | [], n => n
  | (_, i) :: l, n => lengthLoop_ s l (if hasval_ W f i s = true then n + 1 else n)
def length_ (s : St O S) : Nat := lengthLoop_ W f s (W.names f).zipIdx (match (s.frames f).extra with | none => 0 | some d => 0 + d.length)
/-- framelocalsproxy_iter() (:469-481), framelocalsproxy_reversed() (:863-877) -/
def iter_ (s : St O S) : Ans O := .iter (keys_ W f s)
def reversed_ (s : St O S) : Ans O := .list (keys_ W f s).reverse
end

section
variable (W : World O S)
/-- PyMapping_Keys(o) and PyObject_GetItem(o, key), which reach the functions above for a proxy -/
def mapKeys_ (o : O) (s : St O S) : Except (Exc O) (List O) × St O S := match W.proxy o with | some g => (.ok (keys_ W g s), s) | none => W.keys o s
def mapItem_ (o key : O) (s : St O S) : Except (Exc O) O × St O S := match W.proxy o with | some g => getitem_ W g key s | none => W.item o key s
/-- framelocalsproxy_merge() (:323-370): `none` as the exception is -1 with no exception set. A list iterator does not raise, so PyErr_Occurred() (:365) finds none. -/
def mergeLoop_ (f other : O) : List O → St O S → Except (Option (Exc O)) Unit × St O S
  | [], s => (.ok (), s)
  | key :: l, s => match mapItem_ W other key s with
    | (.error e, s) => (.error (some e), s)
    | (.ok value, s) => match setitem_ W f key (some value) s with
      | (.error e, s) => (.error (some e), s)
      | (.ok (), s) => mergeLoop_ f other l s
def merge_ (f other : O) (s : St O S) : Except (Option (Exc O)) Unit × St O S :=
  if W.isDict other = false ∧ W.proxy other = none then (.error none, s) else match mapKeys_ W other s with
  | (.error e, s) => (.error (some e), s)
  | (.ok keys, s) => mergeLoop_ W f other keys s

/-- PyDict_Update(d, o) for a proxy o, by dict_merge() (Objects/dictobject.c:4277-4350): its keys, then the value of each one -/
def fill_ (g : O) : List O → List (O × O) → St O S → Except (Exc O) (List (O × O)) × St O S
  | [], d, s => (.ok d, s)
  | key :: l, d, s => match getitem_ W g key s with
    | (.error e, s) => (.error e, s)
    | (.ok value, s) => match W.find d key s with
      | (.error e, s) => (.error e, s)
      | (.ok r, s) => fill_ g l (dictPut d r key value) s
def dictUpdate_ (d : List (O × O)) (o : O) (s : St O S) : Except (Exc O) (List (O × O)) × St O S := match W.proxy o with
  | some g => fill_ W g (keys_ W g s) d s
  | none => W.update d o s

/-- framelocalsproxy_new() (:420-451); kwds: how many keywords there are, 0 for NULL too -/
def new_ (args : List O) (kwds : Nat) : Except (Exc O) (Ans O) := match args with
  | [item] =>
    if W.isFrame item = false then .error (.msg "TypeError" (cs "expect frame, not " ++ W.typeName item))
    else if kwds ≠ 0 then .error (.msg "TypeError" (cs "FrameLocalsProxy takes no keyword arguments"))
    else .ok (.proxy item)
  | args => .error (.msg "TypeError" (cs "FrameLocalsProxy expected 1 argument, got " ++ num args.length))
/-- _PyFrameLocalsProxy_New() (:946-957) -/
def proxyNew_ (frame : O) : Except (Exc O) (Ans O) := new_ W [frame] 0

/-- framelocalsproxy_richcompare() (:483-512) of a proxy of f; Py_LT, LE, EQ, NE, GT, GE are 0 to 5. -/
def richcompare_ (f rhs : O) (op : Nat) (s : St O S) : Res O S := match W.proxy rhs with
  | some g => if op = 2 then (.ok (.bool (decide (f = g))), s) else if op = 3 then (.ok (.bool (!decide (f = g))), s) else (.ok .notImplemented, s)
  | none => if W.isDict rhs = true then match fill_ W f (keys_ W f s) [] s with
      | (.error e, s) => (.error e, s)
      | (.ok d, s) => match W.compare d rhs op s with
        | (.error e, s) => (.error e, s)
        | (.ok r, s) => (.ok (.obj r), s)
    else (.ok .notImplemented, s)
/-- framelocalsproxy_repr() (:514-540) of the proxy p of f, with Py_ReprEnter() and Py_ReprLeave() -/
def repr_ (p f : O) (s : St O S) : Res O S :=
  if p ∈ s.reprs then (.ok (.str (cs "{...}")), s) else
  let s := { s with reprs := p :: s.reprs }
  let leave (s : St O S) : St O S := { s with reprs := s.reprs.erase p }
  match fill_ W f (keys_ W f s) [] s with
  | (.error e, s) => (.error e, leave s)
  | (.ok d, s) => match W.reprDict d s with
    | (.error e, s) => (.error e, leave s)
    | (.ok t, s) => (.ok (.str t), leave s)
/-- framelocalsproxy_or() (:542-565): the slot nb_or; self is the left operand, a proxy or not. -/
def or_ (self other : O) (s : St O S) : Res O S :=
  if W.isDict other = false ∧ W.proxy other = none then (.ok .notImplemented, s) else match dictUpdate_ W [] self s with
  | (.error e, s) => (.error e, s)
  | (.ok d, s) => match dictUpdate_ W d other s with
    | (.error e, s) => (.error e, s)
    | (.ok d, s) => (.ok (.dict d), s)
/-- framelocalsproxy_inplace_or() (:567-579) of the proxy p of f -/
def inplaceOr_ (p f other : O) (s : St O S) : Res O S :=
  if W.isDict other = false ∧ W.proxy other = none then (.ok .notImplemented, s) else match merge_ W f other s with
  | (.error (some e), s) => (.ok (.lost e), s)
  | (.error none, s) => (.ok .notImplemented, s)
  | (.ok (), s) => (.ok (.obj p), s)
/-- framelocalsproxy_contains() (:693-712) and framelocalsproxy___contains__() (:714-721) -/
def contains_ (f key : O) (s : St O S) : Except (Exc O) Bool × St O S := match getkeyindex_ W f key true s with
  | (.error e, s) => (.error e, s)
  | (.ok (some _), s) => (.ok true, s)
  | (.ok none, s) => match (s.frames f).extra with
    | none => (.ok false, s)
    | some d => match W.find d key s with
      | (.error e, s) => (.error e, s)
      | (.ok r, s) => (.ok r.isSome, s)
def containsMethod_ (f key : O) (s : St O S) : Res O S := match contains_ W f key s with | (.error e, s) => (.error e, s) | (.ok b, s) => (.ok (.bool b), s)
/-- framelocalsproxy_update() (:723-732) -/
def update_ (f other : O) (s : St O S) : Res O S := match merge_ W f other s with
  | (.error _, s) => (.error (.msg "TypeError" (cs "update() argument must be dict or another FrameLocalsProxy")), s)
  | (.ok (), s) => (.ok (.obj W.none), s)
/-- PyErr_ExceptionMatches(PyExc_KeyError) -/
def isKeyError_ : Exc O → Bool | .out e => W.isKeyError e | .msg c _ => c == "KeyError" | .key _ => true
/-- framelocalsproxy_get() (:734-760) -/
def get_ (f : O) (args : List O) (s : St O S) : Res O S :=
  if args.length < 1 ∨ args.length > 2 then (.error (.msg "TypeError" (cs "get expected 1 or 2 arguments")), s) else
  let key := args.getD 0 W.none
  let default := if args.length = 2 then args.getD 1 W.none else W.none
  match getitem_ W f key s with
  | (.error e, s) => if isKeyError_ W e = true then (.ok (.obj default), s) else (.error e, s)
  | (.ok v, s) => (.ok (.obj v), s)
/-- framelocalsproxy_setdefault() (:762-791) -/
def setdefault_ (f : O) (args : List O) (s : St O S) : Res O S :=
  if args.length < 1 ∨ args.length > 2 then (.error (.msg "TypeError" (cs "setdefault expected 1 or 2 arguments")), s) else
  let key := args.getD 0 W.none
  let default := if args.length = 2 then args.getD 1 W.none else W.none
  match getitem_ W f key s with
  | (.error e, s) => if isKeyError_ W e = true then match setitem_ W f key (some default) s with
      | (.error e, s) => (.error e, s)
      | (.ok (), s) => (.ok (.obj default), s)
    else (.error e, s)
  | (.ok v, s) => (.ok (.obj v), s)
/-- framelocalsproxy_pop() (:793-844), with _PyArg_CheckPositional("pop", nargs, 1, 2). PyDict_Pop() of an empty dict looks for nothing, not even for the hash (Objects/dictobject.c, PyDict_Pop). -/
def pop_ (f : O) (args : List O) (s : St O S) : Res O S :=
  if args.length < 1 then (.error (.msg "TypeError" (cs "pop expected at least 1 argument, got " ++ num args.length)), s) else
  if args.length > 2 then (.error (.msg "TypeError" (cs "pop expected at most 2 arguments, got " ++ num args.length)), s) else
  let key := args.getD 0 W.none
  let default : Option O := if args.length = 2 then args[1]? else none
  let missing (s : St O S) : Res O S := match default with | some v => (.ok (.obj v), s) | none => (.error (.key key), s)
  match getkeyindex_ W f key false s with
  | (.error e, s) => (.error e, s)
  | (.ok (some _), s) => (.error valueError_, s)
  | (.ok none, s) => match (s.frames f).extra with
    | none => missing s
    | some d => if d = [] then missing s else match W.find d key s with
      | (.error e, s) => (.error e, s)
      | (.ok r, s) => match r with
        | none => missing s
        | some j => match ((s.frames f).extra.getD [])[j]? with
          | some (_, v) => (.ok (.obj v), s.on f fun g => { g with extra := g.extra.map (·.eraseIdx j) })
          | none => missing s
/-- framelocalsproxy_copy() (:846-861) -/
def copy_ (f : O) (s : St O S) : Res O S := match fill_ W f (keys_ W f s) [] s with
  | (.error e, s) => (.error e, s)
  | (.ok d, s) => (.ok (.dict d), s)
end
end PyLean.CoreLibs.Flp

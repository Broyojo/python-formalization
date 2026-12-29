import PyLean.Pickle.CU.Ops

/-!
Modules/_pickle.c, CPython 3.15.2: the opcodes of the C unpickler that call something: APPEND, APPENDS, ADDITEMS, BUILD, REDUCE, OBJ, INST, NEWOBJ, NEWOBJ_EX, EXT1, EXT2, EXT4, and `find_class`.

What is called outside of this file is `Env`; the functions of the unpickler that an opcode calls are arguments. Attributes, methods and items are user code: each call may raise and change the state.
-/

namespace PyLean.Pickle.CU
open PyLean PyLean.Pickle.CW
variable {ω α β : Type}

structure Env (ω : Type) where
  noneObj : Nat
  /-- `PyList_CheckExact` -/
  isList : Nat → Bool
  /-- `PyList_SetSlice(list, len, len, items)` for a new list of items -/
  extendList : Nat → List Nat → ω → ω
  newList : List Nat → ω → Nat × ω
  newTuple : List Nat → ω → Nat × ω
  newInt : Int → ω → Nat × ω
  /-- `PyTuple_Check`, and the items -/
  tupleOf : Nat → Option (List Nat)
  /-- `PyObject_GetOptionalAttr`: `none` for an AttributeError -/
  getOpt : Nat → String → QU ω (Option Nat)
  getAttr : Nat → String → QU ω Nat
  /-- `PyObject_HasAttrWithError` -/
  hasAttr : Nat → String → QU ω Bool
  /-- `PyObject_CallOneArg` -/
  call1 : Nat → Nat → QU ω Nat
  /-- `PyObject_CallObject(callable, args)` -/
  callObj : Nat → Nat → QU ω Nat
  /-- `PyObject_CallMethodObjArgs`, `PyObject_CallMethodOneArg` -/
  callMethod : Nat → String → List Nat → QU ω Nat
  /-- `PySet_Check` -/
  isSet : Nat → Bool
  /-- `_PySet_Update` with a new tuple of the items -/
  setUpdate : Nat → List Nat → QU ω Unit
  /-- `PyType_Check` -/
  isType : Nat → Bool
  /-- `tp_new` of a type is not NULL. -/
  hasNew : Nat → Bool
  /-- `cls->tp_new(cls, args, kwargs)`; `none` is NULL. -/
  tpNew : Nat → Nat → Option Nat → QU ω Nat
  /-- `Py_TYPE(o)->tp_name` -/
  typeName : Nat → String
  /-- `PyDict_Check` -/
  isDict : Nat → Bool
  /-- `PyDict_Next(d, &i, ...)` on the dict as it is at that moment: key, value and the next place -/
  next : Nat → Nat → ω → Option (Nat × Nat × Nat)
  /-- `PyUnicode_CheckExact` -/
  isStr : Nat → Bool
  /-- `PyUnicode_Check` -/
  isText : Nat → Bool
  /-- `_PyUnicode_InternMortal`: an equal str -/
  intern : Nat → ω → Nat × ω
  setItem : Nat → Nat → Nat → QU ω Unit
  setAttr : Nat → Nat → Nat → QU ω Unit
  /-- `extension_cache` and `inverted_registry` of `copyreg`: `PyDict_GetItemWithError`, `PyDict_SetItem` -/
  cacheGet : Nat → QU ω (Option Nat)
  registryGet : Nat → QU ω (Option Nat)
  cacheSet : Nat → Nat → QU ω Unit

/-- The stack above the place `n` goes. -/
def cutTo (n : Nat) (u : U) : U := { u with stack := u.stack.drop (u.stack.length - n) }
/-- The items above the place `n`, the lowest first -/
def above (n : Nat) (u : U) : List Nat := (u.stack.take (u.stack.length - n)).reverse
/-- `Pdata_clear`, :475-490 -/
def clear (n : Nat) : M ω Unit := fun u s => if u.stack.length ≤ n then (.ok (), u, s) else (.ok (), cutTo n u, s)
/-- `Pdata_poptuple`, :562-583 -/
def popTuple (E : Env ω) (start : Nat) : M ω Nat := fun u s =>
  if start < u.fence then underflow u s else let x := E.newTuple (above start u) s; (.ok x.1, cutTo start u, x.2)
/-- `find_class`, :5491-5496 -/
def findClass (E : Env ω) (self module name : Nat) : M ω Nat := ask (E.callMethod self "find_class" [module, name])
/-- `instantiate`, :6187-6204 -/
def instantiate (E : Env ω) (cls args : Nat) : M ω Nat :=
  if E.tupleOf args = some [] ∧ E.isType cls then bindU (ask (E.hasAttr cls "__getinitargs__")) fun h =>
    if h = false then ask (E.callMethod cls "__new__" [cls]) else ask (E.callObj cls args)
  else ask (E.callObj cls args)
/-- `load_obj`, :6206-6233 -/
def loadObj (E : Env ω) (mark : M ω Nat) (inst : Nat → Nat → M ω Nat) : M ω Unit := bindU mark fun i u s =>
  if u.stack.length - i < 1 then underflow u s
  else bindU (popTuple E (i + 1)) (fun args => bindU pop fun cls => bindU (inst cls args) push) u s
/-- `load_inst`, :6235-6288 -/
def loadInst (E : Env ω) (ascii : Bytes → QU ω Nat) (mark rl : M ω Nat) (find inst : Nat → Nat → M ω Nat) : M ω Unit := bindU mark fun i => bindU rl fun n u s =>
  if n < 2 then badReadline u s
  else bindU (ask (ascii (u.line.take (n - 1)))) (fun m => bindU rl fun n u s =>
    if n < 2 then badReadline u s
    else bindU (ask (ascii (u.line.take (n - 1)))) (fun c => bindU (find m c) fun cls => bindU (popTuple E i) fun args => bindU (inst cls args) push) u s) u s
/-- `newobj_unpickling_error`, :6290-6297; `msg` is `%s`, `mid`, `%.200s`, `last`. -/
def newobjError (E : Env ω) (mid last : String) (kw : Bool) (arg : Nat) : M ω Unit := fun u s =>
  (.error (unp ((if kw then "NEWOBJ_EX" else "NEWOBJ") ++ mid ++ cutName (E.typeName arg) ++ last)), u, s)
/-- `load_newobj` from :6328 on -/
def newobj (E : Env ω) (err : String → String → Bool → Nat → M ω Unit) (cls args : Nat) (kwargs : Option Nat) : M ω Unit :=
  if E.isType cls = false then err " class argument must be a type, not " "" kwargs.isSome cls
  else if E.hasNew cls = false then err " class argument '" "' doesn't have __new__" kwargs.isSome cls
  else if (E.tupleOf args).isNone then err " args argument must be a tuple, not " "" kwargs.isSome args
  else match kwargs with
    | some k => if E.isDict k = false then err " kwargs argument must be a dict, not " "" true k else bindU (ask (E.tpNew cls args (some k))) push
    | none => bindU (ask (E.tpNew cls args none)) push
/-- `load_newobj`, :6299-6366 -/
def loadNewobj (E : Env ω) (err : String → String → Bool → Nat → M ω Unit) (kw : Bool) : M ω Unit :=
  if kw then bindU pop fun k => bindU pop fun a => bindU pop fun c => newobj E err c a (some k)
  else bindU pop fun a => bindU pop fun c => newobj E err c a none
/-- `load_reduce`, :7118-7139 -/
def loadReduce (E : Env ω) : M ω Unit := bindU pop fun a => bindU pop fun c => bindU (ask (E.callObj c a)) push
/-- The loops over the items for `append` and `add`, :6840-6851 and :6961-6974; the stack is cut by the caller. -/
def each (E : Env ω) (f : Nat) : List Nat → M ω Unit
  | [] => fun u s => (.ok (), u, s)
  | v :: l => bindU (ask (E.call1 f v)) fun _ => each E f l
/-- `do_append`, :6786-6857 -/
def doAppend (E : Env ω) (x : Nat) : M ω Unit := fun u s =>
  if u.stack.length < x ∨ x ≤ u.fence then underflow u s
  else
    let list := (u.stack.drop (u.stack.length - x)).headD 0
    if E.isList list then (.ok (), cutTo x u, E.extendList list (above x u) s)
    else bindU (ask (E.getOpt list "extend")) (fun g u s => match g with
      | some f => let o := E.newList (above x u) s; bindU (ask (E.call1 f o.1)) (fun _ u s => (.ok (), u, s)) (cutTo x u) o.2
      | none => bindU (ask (E.getAttr list "append")) (fun f u s => each E f (above x u) (cutTo x u) s) u s) u s
/-- `load_append`, :6859-6865 -/
def loadAppend (app : Nat → M ω Unit) : M ω Unit := fun u s => if u.stack.length - 1 ≤ u.fence then underflow u s else app (u.stack.length - 1) u s
/-- `load_appends`, :6867-6874 -/
def loadAppends (mark : M ω Nat) (app : Nat → M ω Unit) : M ω Unit := bindU mark app
/-- `load_additems`, :6926-6978 -/
def loadAdditems (E : Env ω) (mark : M ω Nat) : M ω Unit := bindU mark fun x u s =>
  if u.stack.length < x ∨ x ≤ u.fence then underflow u s
  else
    let set := (u.stack.drop (u.stack.length - x)).headD 0
    if E.isSet set then ask (E.setUpdate set (above x u)) (cutTo x u) s
    else bindU (ask (E.getAttr set "add")) (fun f u s => each E f (above x u) (cutTo x u) s) u s
/-- The loops with `PyDict_Next`, :7041-7056 and :7071-7074. User code may change the dict; so a loop may be endless, and there is a bound. -/
def walk (E : Env ω) (d : Nat) (act : Nat → Nat → M ω Unit) : Nat → Nat → M ω Unit
  | 0, _ => failU stuck
  | m + 1, i => fun u s => match E.next d i s with
    | none => (.ok (), u, s)
    | some (k, v, j) => bindU (act k v) (fun _ => walk E d act m j) u s
/-- `load_build` from :7029 on, the state dict and then the slot state -/
def buildDefault (E : Env ω) (fuel inst state : Nat) (slots : Option Nat) : M ω Unit :=
  let second : M ω Unit := match slots with
    | none => fun u s => (.ok (), u, s)
    | some d => if E.isDict d = false then failU (unp "slot state is not a dictionary") else walk E d (fun k v => ask (E.setAttr inst k v)) fuel 0
  if state = E.noneObj then second
  else if E.isDict state = false then failU (unp "state is not a dictionary")
  else bindU (ask (E.getAttr inst "__dict__")) fun dict => bindU (walk E state (fun k v u s => let x := if E.isStr k then E.intern k s else (k, s); ask (E.setItem dict x.1 v) u x.2) fuel 0) fun _ => second
/-- `load_build`, :6980-7087 -/
def loadBuild (E : Env ω) (fuel : Nat) : M ω Unit := fun u s =>
  if u.stack.length < u.fence + 2 then underflow u s
  else bindU pop (fun state => bindU top fun inst => bindU (ask (E.getOpt inst "__setstate__")) fun g => match g with
    | some f => bindU (ask (E.call1 f state)) fun _ u s => (.ok (), u, s)
    | none => match E.tupleOf state with
      | some [a, b] => buildDefault E fuel inst a (some b)
      | _ => buildDefault E fuel inst state none) u s
/-- `load_extension`, :6614-6693 -/
def loadExtension (E : Env ω) (read : Nat → M ω Bytes) (find : Nat → Nat → M ω Nat) (k : Nat) : M ω Unit := bindU (read k) fun b =>
  let code := binint k b
  if code ≤ 0 then failU (unp "EXT specifies code <= 0")
  else fun u s =>
    let c := E.newInt code s
    bindU (ask (E.cacheGet c.1)) (fun g => match g with
      | some o => push o
      | none => bindU (ask (E.registryGet c.1)) fun pair => match pair with
        | none => failU (.py (.valueError ("unregistered extension code " ++ toString code)))
        | some p => match E.tupleOf p with
          | some [m, n] =>
            if E.isText m = false ∨ E.isText n = false then failU (.py (.valueError ("_inverted_registry[" ++ toString code ++ "] isn't a 2-tuple of strings")))
            else bindU (find m n) fun o => bindU (ask (E.cacheSet c.1 o)) fun _ => push o
          | _ => failU (.py (.valueError ("_inverted_registry[" ++ toString code ++ "] isn't a 2-tuple of strings")))) u c.2

/-! ### The laws -/
def Ret (o : α) (u : U) (s : ω) (z : RU ω α) : Prop := z = (.ok o, u, s)
/-- The answer is dropped. -/
def Drop (_ : α) (u : U) (s : ω) (z : RU ω Unit) : Prop := z = (.ok (), u, s)
/-- An object is popped, if there is one above the last mark. -/
def Popped (k : Nat → U → ω → RU ω β → Prop) (u : U) (s : ω) (z : RU ω β) : Prop := (u.stack.length ≤ u.fence → Empty u s z) ∧ ∀ o r, Top u o r → k o { u with stack := r } s z
/-- What is above the place `n` goes, whatever the marks are; nothing if there is nothing. -/
def ClearLaw (f : Nat → M ω Unit) : Prop := ∀ n u s, (u.stack.length ≤ n → f n u s = (.ok (), u, s)) ∧ ∀ a r, u.stack = a ++ r → r.length = n → f n u s = (.ok (), { u with stack := r }, s)
/-- The method `find_class` of the unpickler is looked up and called with the module and the name; so an overridden one is used. -/
def FindLaw (f : Env ω → Nat → Nat → Nat → M ω Nat) : Prop := ∀ E self m n u s, AskU (E.callMethod self "find_class" [m, n]) Ret u s (f E self m n u s)
/-- Without arguments, a type that has no `__getinitargs__` is not called: `cls.__new__(cls)` makes the object. -/
def InstantiateLaw (f : Env ω → Nat → Nat → M ω Nat) : Prop := ∀ E cls args l u s, E.tupleOf args = some l →
  (l = [] → E.isType cls = true → AskU (E.hasAttr cls "__getinitargs__") (fun h u s z => (h = false → AskU (E.callMethod cls "__new__" [cls]) Ret u s z) ∧ (h = true → AskU (E.callObj cls args) Ret u s z)) u s (f E cls args u s)) ∧
  (l ≠ [] ∨ E.isType cls = false → AskU (E.callObj cls args) Ret u s (f E cls args u s))
/-- The lowest object above the mark is the class, all others are the arguments. The mark that is left is not above the one that was taken. -/
def ObjLaw (f : Env ω → M ω Nat → (Nat → Nat → M ω Nat) → M ω Unit) : Prop := ∀ E mark inst u s, Then mark (fun i u s z =>
  (u.stack.length ≤ i → Empty u s z) ∧
  ∀ a c r, u.stack = a ++ c :: r → r.length = i → u.fence ≤ i → ∀ t s', E.newTuple a.reverse s = (t, s') → Then (inst c t) Pushed { u with stack := r } s' z) u s (f E mark inst u s)
/-- The mark, the line of the module, its text, the line of the name, its text, the class, the arguments, the object, in this order -/
def InstLaw (f : Env ω → (Bytes → QU ω Nat) → M ω Nat → M ω Nat → (Nat → Nat → M ω Nat) → (Nat → Nat → M ω Nat) → M ω Unit) : Prop := ∀ E ascii mark rl find inst u s,
  Then mark (fun i => Then rl fun n u s z => (n < 2 → z = (.error truncated, u, s)) ∧ (2 ≤ n → AskU (ascii (u.line.take (n - 1))) (fun m =>
    Then rl fun n u s z => (n < 2 → z = (.error truncated, u, s)) ∧ (2 ≤ n → AskU (ascii (u.line.take (n - 1))) (fun c =>
      Then (find m c) fun cls u s z => u.fence ≤ i → ∀ a r, u.stack = a ++ r → r.length = i → ∀ t s', E.newTuple a.reverse s = (t, s') → Then (inst cls t) Pushed { u with stack := r } s' z) u s z)) u s z)) u s (f E ascii mark rl find inst u s)
/-- The name of the type is cut after 200 bytes. -/
def NewobjErrorLaw (f : Env ω → String → String → Bool → Nat → M ω Unit) : Prop := ∀ E mid last arg u s, let n := String.ofList (UnicodeObj.CodecsPy.cutUtf8 200 (E.typeName arg).toList)
  f E mid last true arg u s = (.error (.py (.named "UnpicklingError" ("NEWOBJ_EX" ++ mid ++ n ++ last))), u, s) ∧ f E mid last false arg u s = (.error (.py (.named "UnpicklingError" ("NEWOBJ" ++ mid ++ n ++ last))), u, s)
/-- The checks in their order. The second message names the type of the class, not the class. -/
def NewLawOf (E : Env ω) (err : String → String → Bool → Nat → M ω Unit) (kw : Bool) (k : Option Nat) (a c : Nat) (u : U) (s : ω) (z : RU ω Unit) : Prop :=
  (E.isType c = false → z = err " class argument must be a type, not " "" kw c u s) ∧
  (E.isType c = true → (E.hasNew c = false → z = err " class argument '" "' doesn't have __new__" kw c u s) ∧
    (E.hasNew c = true → (E.tupleOf a = none → z = err " args argument must be a tuple, not " "" kw a u s) ∧
      ∀ l, E.tupleOf a = some l → (∀ o, k = some o → E.isDict o = false → z = err " kwargs argument must be a dict, not " "" kw o u s) ∧ ((∀ o, k = some o → E.isDict o = true) → AskU (E.tpNew c a k) Pushed u s z)))
def NewobjLaw (f : Env ω → (String → String → Bool → Nat → M ω Unit) → Bool → M ω Unit) : Prop := ∀ E err u s,
  Popped (fun k => Popped fun a => Popped fun c => NewLawOf E err true (some k) a c) u s (f E err true u s) ∧ Popped (fun a => Popped fun c => NewLawOf E err false none a c) u s (f E err false u s)
/-- The arguments and then the callable are popped; they are not put back after an exception. The arguments are not checked here. -/
def ReduceLaw (f : Env ω → M ω Unit) : Prop := ∀ E u s, Popped (fun a => Popped fun c => AskU (E.callObj c a) Pushed) u s (f E u s)
/-- One call for each item, in order; the first exception ends it. -/
inductive Each (c : Nat → QU ω Nat) : List Nat → U → ω → RU ω Unit → Prop
  | done {u s} : Each c [] u s (.ok (), u, s)
  | fail {v l u s e p s'} : c v u.pub s = (.error e, p, s') → Each c (v :: l) u s (.error e, { u with pub := p }, s')
  | more {v l u s o p s' z} : c v u.pub s = (.ok o, p, s') → Each c l { u with pub := p } s' z → Each c (v :: l) u s z
/-- The object `l` below the items `a`; the items go in every case but one: the attribute that is asked for first raises. An exact list grows by them. Any other object gets them in one call of `extend` with a new list, or, if it has no `extend`, in calls of `append`. -/
def AppendLaw (f : Env ω → Nat → M ω Unit) : Prop := ∀ E x u s,
  (u.stack.length < x ∨ x ≤ u.fence → Empty u s (f E x u s)) ∧
  ∀ a l r, u.stack = a ++ l :: r → x = r.length + 1 → u.fence < x →
    (E.isList l = true → f E x u s = (.ok (), { u with stack := l :: r }, E.extendList l a.reverse s)) ∧
    (E.isList l = false → AskU (E.getOpt l "extend") (fun g u s z =>
      (∀ e, g = some e → ∀ o s', E.newList a.reverse s = (o, s') → AskU (E.call1 e o) Drop { u with stack := l :: r } s' z) ∧
      (g = none → AskU (E.getAttr l "append") (fun p u s z => Each (E.call1 p) a.reverse { u with stack := l :: r } s z) u s z)) u s (f E x u s))
def Append1Law (f : (Nat → M ω Unit) → M ω Unit) : Prop := ∀ app u s, (u.stack.length ≤ u.fence + 1 → Empty u s (f app u s)) ∧ (∀ n, u.stack.length = n + 1 → u.fence < n → f app u s = app n u s)
def AppendsLaw (f : M ω Nat → (Nat → M ω Unit) → M ω Unit) : Prop := ∀ mark app u s, Then mark (fun i u s z => z = app i u s) u s (f mark app u s)
/-- A set, or an object of a subclass, gets all items at once; any other object in calls of `add`. -/
def AdditemsLaw (f : Env ω → M ω Nat → M ω Unit) : Prop := ∀ E mark u s, Then mark (fun x u s z =>
  (u.stack.length < x ∨ x ≤ u.fence → Empty u s z) ∧
  ∀ a l r, u.stack = a ++ l :: r → x = r.length + 1 → u.fence < x →
    (E.isSet l = true → AskU (E.setUpdate l a.reverse) Drop { u with stack := l :: r } s z) ∧
    (E.isSet l = false → AskU (E.getAttr l "add") (fun p u s z => Each (E.call1 p) a.reverse { u with stack := l :: r } s z) u s z)) u s (f E mark u s)
/-- `m` items of a dict from the place `i` on, each looked up when its turn comes, and `act` for each -/
inductive Walk (E : Env ω) (d : Nat) (act : Nat → Nat → M ω Unit) : Nat → Nat → U → ω → RU ω Unit → Prop
  | done {i u s} : E.next d i s = none → Walk E d act 0 i u s (.ok (), u, s)
  | fail {i u s k v j e u' s'} : E.next d i s = some (k, v, j) → act k v u s = (.error e, u', s') → Walk E d act 0 i u s (.error e, u', s')
  | more {m i u s k v j u' s' z} : E.next d i s = some (k, v, j) → act k v u s = (.ok (), u', s') → Walk E d act m j u' s' z → Walk E d act (m + 1) i u s z
/-- The slot state: every item is set with setattr. -/
def Slots (E : Env ω) (fuel inst : Nat) (d : Option Nat) (u : U) (s : ω) (z : RU ω Unit) : Prop :=
  (d = none → z = (.ok (), u, s)) ∧
  ∀ d', d = some d' → (E.isDict d' = false → Fails (.named "UnpicklingError" "slot state is not a dictionary") u s z) ∧
    (E.isDict d' = true → ∀ m r, m < fuel → Walk E d' (fun k v => fun u s => ((E.setAttr inst k v u.pub s).1, { u with pub := (E.setAttr inst k v u.pub s).2.1 }, (E.setAttr inst k v u.pub s).2.2)) m 0 u s r → z = r)
/-- The state: every item is set in `inst.__dict__`, a key that is an exact str as the interned one. Then the slot state -/
def State (E : Env ω) (fuel inst st : Nat) (d : Option Nat) (u : U) (s : ω) (z : RU ω Unit) : Prop :=
  (st = E.noneObj → Slots E fuel inst d u s z) ∧
  (st ≠ E.noneObj → (E.isDict st = false → Fails (.named "UnpicklingError" "state is not a dictionary") u s z) ∧
    (E.isDict st = true → AskU (E.getAttr inst "__dict__") (fun dict u s z => ∀ m r, m < fuel →
      Walk E st (fun k v u s => let x := if E.isStr k = true then E.intern k s else (k, s); let y := E.setItem dict x.1 v u.pub x.2; (y.1, { u with pub := y.2.1 }, y.2.2)) m 0 u s r →
        (∀ e u' s', r = (.error e, u', s') → z = r) ∧ (∀ u' s', r = (.ok (), u', s') → Slots E fuel inst d u' s' z)) u s z))
/-- The state is popped and the object stays, in every case. `__setstate__`, if there is one, does all. -/
def BuildLaw (f : Env ω → Nat → M ω Unit) : Prop := ∀ E fuel u s,
  (u.stack.length < u.fence + 2 → Empty u s (f E fuel u s)) ∧
  ∀ st i r, u.stack = st :: i :: r → u.fence ≤ r.length → AskU (E.getOpt i "__setstate__") (fun g u s z =>
    (∀ c, g = some c → AskU (E.call1 c st) Drop u s z) ∧
    (g = none → (∀ a b, E.tupleOf st = some [a, b] → State E fuel i a (some b) u s z) ∧ ((¬∃ a b, E.tupleOf st = some [a, b]) → State E fuel i st none u s z))) { u with stack := i :: r } s (f E fuel u s)
/-- The code is an int of one or two bytes without a sign, or of four with one. The cache, then the registry; what `find_class` gave goes into the cache before it is pushed. -/
def ExtensionLaw (f : Env ω → (Nat → M ω Bytes) → (Nat → Nat → M ω Nat) → Nat → M ω Unit) : Prop := ∀ E read find k u s, Then (read k) (fun b u s z => ∀ n, b.length = k → Num b n →
  (n = 0 ∨ k = 4 ∧ 2147483648 ≤ n → Fails (.named "UnpicklingError" "EXT specifies code <= 0") u s z) ∧
  (0 < n → k ≠ 4 ∨ n < 2147483648 → ∀ c s', E.newInt n s = (c, s') → AskU (E.cacheGet c) (fun g u s z => (∀ o, g = some o → Pushed o u s z) ∧ (g = none →
    AskU (E.registryGet c) (fun p u s z => (p = none → Fails (.valueError ("unregistered extension code " ++ toString n)) u s z) ∧ ∀ q, p = some q →
      ((¬∃ m c, E.tupleOf q = some [m, c] ∧ E.isText m = true ∧ E.isText c = true) → Fails (.valueError ("_inverted_registry[" ++ toString n ++ "] isn't a 2-tuple of strings")) u s z) ∧
      ∀ m c', E.tupleOf q = some [m, c'] → E.isText m = true → E.isText c' = true → Then (find m c') (fun o u s z => AskU (E.cacheSet c o) (fun _ => Pushed o) u s z) u s z) u s z)) u s' z)) u s (f E read find k u s)

/-! ### Proofs -/
theorem ask_ret {q : QU ω α} {u : U} {s : ω} : AskU q Ret u s (ask q u s) := ⟨fun e p s' h => by simp [ask, h], fun v p s' h => by simp [ask, h, Ret]⟩
theorem ask_bind' {q : QU ω α} {g : α → M ω β} {k : α → U → ω → RU ω β → Prop} {u : U} {s} (h : ∀ v p s', k v { u with pub := p } s' (g v { u with pub := p } s')) : AskU q k u s (bindU (ask q) g u s) :=
  ⟨fun e u' s' a => by simp [bindU, ask, a], fun v u' s' a => by simpa [bindU, ask, a] using h v _ s'⟩
theorem pop_bind {g : Nat → M ω β} {k : Nat → U → ω → RU ω β → Prop} {u : U} {s : ω} (h : ∀ o u s, k o u s (g o u s)) : Popped k u s (bindU pop g u s) :=
  ⟨bind_pop_empty, fun o r t => by rw [bind_pop t]; exact h _ _ _⟩
theorem cut_app {u : U} {a r : List Nat} (h : u.stack = a ++ r) {n} (hn : r.length = n) : cutTo n u = { u with stack := r } := by simp [cutTo, h, ← hn]
theorem above_app {u : U} {a r : List Nat} (h : u.stack = a ++ r) {n} (hn : r.length = n) : above n u = a.reverse := by simp [above, h, ← hn]
theorem clear_law : ClearLaw (ω := ω) clear := fun n u s => ⟨fun h => by simp [clear, h], fun a r h hn => by
  unfold clear; split
  · next c => rw [h, List.length_append] at c; have : a = [] := List.length_eq_zero_iff.1 (by omega); subst this; cases u; simp at h; simp [h]
  · rw [cut_app h hn]⟩
theorem popTuple_app (E : Env ω) {u : U} {a r : List Nat} (h : u.stack = a ++ r) {n} (hn : r.length = n) (hf : u.fence ≤ n) {t s s'} (ht : E.newTuple a.reverse s = (t, s')) : popTuple E n u s = (.ok t, { u with stack := r }, s') := by
  simp [popTuple, Nat.not_lt.2 hf, above_app h hn, cut_app h hn, ht]
theorem find_law : FindLaw (ω := ω) findClass := fun _ _ _ _ _ _ => ask_ret
theorem instantiate_law : InstantiateLaw (ω := ω) instantiate := by
  intro E cls args l u s h
  refine ⟨fun a b => ?_, fun a => ?_⟩
  · subst a; rw [instantiate, if_pos ⟨h, b⟩]; exact ask_bind fun g u s => ⟨fun c => by subst c; exact ask_ret, fun c => by subst c; exact ask_ret⟩
  · rw [instantiate, if_neg (by rintro ⟨x, y⟩; rw [h] at x; cases x; rcases a with a | a; exact a rfl; rw [y] at a; cases a)]; exact ask_ret
theorem obj_law : ObjLaw (ω := ω) loadObj := fun E mark inst u s => then_bind fun i u s => by
  refine ⟨fun h => by rw [if_pos (by omega)]; simp [Empty, underflow, unp], fun a c r h hr hf t s' ht => ?_⟩
  have hl : u.stack.length = a.length + r.length + 1 := by rw [h]; simp; omega
  rw [if_neg (by omega)]
  have := popTuple_app E h (n := i + 1) (by simp [hr]) (by omega) ht
  simp only [bindU, this]
  have p : pop { u with stack := c :: r } s' = (.ok c, { u with stack := r }, s') := pop_top (u := { u with stack := c :: r }) ⟨rfl, by simp; omega⟩
  rw [p]; exact then_bind fun _ _ _ => push_pushed
theorem inst_law : InstLaw (ω := ω) loadInst := fun E ascii mark rl find inst u s => then_bind fun i u s => then_bind fun n u s => by
  refine ⟨fun h => by simp [h, badReadline, failU, unp, truncated], fun h => ?_⟩
  rw [if_neg (by omega)]
  refine ask_bind fun m u s => then_bind fun n u s => ⟨fun h => by simp [h, badReadline, failU, unp, truncated], fun h => ?_⟩
  rw [if_neg (by omega)]
  refine ask_bind fun c u s => then_bind fun cls u s hf a r ha hr t s' ht => ?_
  simp only [bindU, popTuple_app E ha hr hf ht]; exact then_bind fun _ _ _ => push_pushed
theorem newobjError_law : NewobjErrorLaw (ω := ω) newobjError := fun _ _ _ _ _ _ => ⟨rfl, rfl⟩
theorem newobj_of (E : Env ω) (err) (kw : Bool) (k : Option Nat) (hk : kw = k.isSome) (a c u s) : NewLawOf E err kw k a c u s (newobj E err c a k u s) := by
  subst hk
  refine ⟨fun h => by simp [newobj, h], fun h => ⟨fun h1 => by simp [newobj, h, h1], fun h1 => ⟨fun h2 => by simp [newobj, h, h1, h2], fun l h2 => ⟨fun o ho h3 => ?_, fun h3 => ?_⟩⟩⟩⟩
  · subst ho; simp [newobj, h, h1, h2, h3]
  · cases k with
    | none => simp only [newobj, h, h1, h2, Bool.true_eq_false, if_false, Option.isNone_some, Bool.false_eq_true]; exact ask_bind fun _ _ _ => push_pushed
    | some o => simp only [newobj, h, h1, h2, h3 o rfl, Bool.true_eq_false, if_false, Option.isNone_some, Bool.false_eq_true]; exact ask_bind fun _ _ _ => push_pushed
theorem newobj_law : NewobjLaw (ω := ω) loadNewobj := fun E err u s =>
  ⟨pop_bind fun k _ _ => pop_bind fun a _ _ => pop_bind fun c _ _ => newobj_of E err true (some k) rfl a c _ _, pop_bind fun a _ _ => pop_bind fun c _ _ => newobj_of E err false none rfl a c _ _⟩
theorem reduce_law : ReduceLaw (ω := ω) loadReduce := fun E u s => pop_bind fun a _ _ => pop_bind fun c _ _ => ask_bind fun _ _ _ => push_pushed
theorem each_of (E : Env ω) (f : Nat) : ∀ l u s, Each (E.call1 f) l u s (each E f l u s)
  | [], u, s => .done
  | v :: l, u, s => by
    unfold each bindU ask
    split
    · next h => split at h; next h' => cases h; exact .fail h'
    · next h => split at h; next h' => cases h; exact .more h' (each_of E f l _ _)
theorem head_app {u : U} {a : List Nat} {l r} (h : u.stack = a ++ l :: r) : (u.stack.drop (u.stack.length - (r.length + 1))).headD 0 = l := by
  have : u.stack.length - (r.length + 1) = a.length := by rw [h]; simp
  rw [this, h]; simp
theorem append_law : AppendLaw (ω := ω) doAppend := by
  intro E x u s
  refine ⟨fun h => by simp only [doAppend, h, if_true]; simp [Empty, underflow, unp], fun a l r h hx hf => ?_⟩
  subst hx
  have hl : u.stack.length = a.length + (r.length + 1) := by rw [h]; simp
  have hn : ¬(u.stack.length < r.length + 1 ∨ r.length + 1 ≤ u.fence) := by omega
  refine ⟨fun c => ?_, fun c => ?_⟩
  · simp only [doAppend, hn, if_false, head_app h, c, if_true]; rw [cut_app h (n := r.length + 1) rfl, above_app h (n := r.length + 1) rfl]
  · simp only [doAppend, hn, if_false, head_app h, c, Bool.false_eq_true]
    refine ask_bind' ?_
    intro g p s'
    refine ⟨fun e he o s2 ho => ?_, fun he => ?_⟩ <;> subst he <;> dsimp only
    · rw [above_app (u := { u with pub := p }) h (n := r.length + 1) rfl, ho, cut_app (u := { u with pub := p }) h (n := r.length + 1) rfl]; exact ask_bind fun _ _ _ => rfl
    · refine ask_bind' fun q p2 s2 => ?_
      rw [above_app (u := { u with pub := p2 }) h (n := r.length + 1) rfl, cut_app (u := { u with pub := p2 }) h (n := r.length + 1) rfl]; exact each_of _ _ _ _ _
theorem append1_law : Append1Law (ω := ω) loadAppend := fun app u s => ⟨fun h => by simp [loadAppend, show u.stack.length - 1 ≤ u.fence by omega, Empty, underflow, unp], fun n h hn => by
  simp [loadAppend, h, Nat.not_le.2 hn]⟩
theorem appends_law : AppendsLaw (ω := ω) loadAppends := fun mark app u s => then_bind fun _ _ _ => rfl
theorem additems_law : AdditemsLaw (ω := ω) loadAdditems := fun E mark u s => then_bind fun x u s => by
  refine ⟨fun h => by dsimp only; rw [if_pos h]; simp [Empty, underflow, unp], fun a l r h hx hf => ?_⟩
  subst hx
  have hl : u.stack.length = a.length + (r.length + 1) := by rw [h]; simp
  have hn : ¬(u.stack.length < r.length + 1 ∨ r.length + 1 ≤ u.fence) := by omega
  refine ⟨fun c => ?_, fun c => ?_⟩
  · simp only [hn, if_false, head_app h, c, if_true]; rw [cut_app h (n := r.length + 1) rfl, above_app h (n := r.length + 1) rfl]; exact ask_ret
  · simp only [hn, if_false, head_app h, c, Bool.false_eq_true]
    refine ask_bind' fun q p2 s2 => ?_
    rw [above_app (u := { u with pub := p2 }) h (n := r.length + 1) rfl, cut_app (u := { u with pub := p2 }) h (n := r.length + 1) rfl]; exact each_of _ _ _ _ _
theorem walk_of (E : Env ω) (d : Nat) {act act' : Nat → Nat → M ω Unit} (ha : ∀ k v u s, act' k v u s = act k v u s) {m i u s r} (h : Walk E d act' m i u s r) : ∀ fuel, m < fuel → walk E d act fuel i u s = r := by
  induction h with
  | done a => intro f hf; obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩; simp [walk, a]
  | fail a b => intro f hf; obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩; rw [ha] at b; simp [walk, a, bindU, b]
  | more a b _ ih => intro f hf; obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩; rw [ha] at b; simp only [walk, a, bindU, b]; exact ih g (by omega)
theorem slots_of (E : Env ω) (fuel inst : Nat) (d : Option Nat) (u : U) (s : ω) : Slots E fuel inst d u s ((match d with
    | none => fun u s => (.ok (), u, s)
    | some d => if E.isDict d = false then failU (unp "slot state is not a dictionary") else walk E d (fun k v => ask (E.setAttr inst k v)) fuel 0 : M ω Unit) u s) := by
  refine ⟨fun h => by subst h; rfl, fun d' h => ?_⟩
  subst h
  refine ⟨fun c => by simp [c, Fails, failU, unp], fun c m r hm w => ?_⟩
  simp only [c, Bool.true_eq_false, if_false]
  exact walk_of E d' (fun _ _ _ _ => rfl) w fuel hm
theorem state_of (E : Env ω) (fuel inst st : Nat) (d : Option Nat) (u : U) (s : ω) : State E fuel inst st d u s (buildDefault E fuel inst st d u s) := by
  unfold buildDefault
  refine ⟨fun h => by simp only [h, if_true]; exact slots_of E fuel inst d u s, fun h => ⟨fun c => by simp [h, c, Fails, failU, unp], fun c => ?_⟩⟩
  simp only [h, c, Bool.true_eq_false, if_false]
  refine ask_bind fun dict u s m r hm w => ?_
  have := walk_of E st (act := fun k v u s => let x := if E.isStr k then E.intern k s else (k, s); ask (E.setItem dict x.1 v) u x.2) (fun _ _ _ _ => rfl) w fuel hm
  refine ⟨fun e u' s' hr => ?_, fun u' s' hr => ?_⟩ <;> subst hr <;> simp only [bindU, this]
  exact slots_of E fuel inst d u' s'
theorem build_law : BuildLaw (ω := ω) loadBuild := by
  intro E fuel u s
  refine ⟨fun h => by simp [loadBuild, h, Empty, underflow, unp], fun st i r h hf => ?_⟩
  have hl : u.stack.length = r.length + 2 := by rw [h]; rfl
  simp only [loadBuild, show ¬u.stack.length < u.fence + 2 by omega, if_false]
  rw [bind_pop (r := i :: r) ⟨h, by omega⟩, bind_top (o := i) (r := r) ⟨rfl, by simp; omega⟩]
  refine ask_bind fun g u s => ⟨fun c hc => by subst hc; exact ask_bind fun _ _ _ => rfl, fun hc => ?_⟩
  subst hc
  refine ⟨fun a b hs => by simp only [hs]; exact state_of _ _ _ _ _ _ _, fun hs => ?_⟩
  rcases hq : E.tupleOf st with _ | (_ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩) <;> simp only
  case some.cons.cons.nil => exact absurd ⟨a, b, hq⟩ hs
  all_goals exact state_of _ _ _ _ _ _ _
theorem extension_law : ExtensionLaw (ω := ω) loadExtension := fun E read find k u s => then_bind fun b u s n hl hn => by
  have e := num_eq hn; subst e
  have lt := le_lt b
  refine ⟨fun h => ?_, fun h0 h c s' hc => ?_⟩
  · have : binint k b ≤ 0 := by
      unfold binint; split
      · next q => rw [hl, q.1] at lt; omega
      · next q => rcases h with h | h; omega; exact absurd h q
    simp [this, Fails, failU, unp]
  · have : binint k b = le b := by unfold binint; rw [if_neg (by rintro ⟨x, y⟩; omega)]
    simp only [this, show ¬((le b : Int) ≤ 0) by omega, if_false, hc]
    refine ask_bind fun g u s => ⟨fun o ho => by subst ho; exact push_pushed, fun ho => ?_⟩
    subst ho
    refine ask_bind fun p u s => ⟨fun hp => by subst hp; rfl, fun q hq => ?_⟩
    subst hq
    refine ⟨fun hx => ?_, fun m c' ht h1 h2 => ?_⟩
    · rcases ht : E.tupleOf q with _ | (_ | ⟨m, _ | ⟨c', _ | ⟨d, l⟩⟩⟩) <;> simp only [ht]
      case some.cons.cons.nil =>
        rw [if_pos]; rfl
        cases h1 : E.isText m <;> cases h2 : E.isText c' <;> simp
        exact hx ⟨m, c', ht, h1, h2⟩
      all_goals rfl
    · simp only [ht, h1, h2, Bool.true_eq_false, or_self, if_false]
      exact then_bind fun _ _ _ => ask_bind fun _ _ _ => push_pushed
end PyLean.Pickle.CU

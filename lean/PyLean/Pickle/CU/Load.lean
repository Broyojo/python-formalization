import PyLean.Pickle.CU.Calls

/-!
Modules/_pickle.c, CPython 3.15.2: the loop of the C unpickler over the opcodes, the methods `load`, `find_class`, `persistent_load` and `__init__` of `Unpickler`, its clear and dealloc, and `pickle.load` and `pickle.loads`.

The functions that a function calls are arguments. An omitted argument of Python is `none`.
-/

namespace PyLean.Pickle.CU
open PyLean PyLean.Pickle.CW
variable {ω α β : Type}

/-- The switch, :7238-7303, with the bytes of `enum opcode`, :63-139: which C function runs, and its third argument. `Py_True` is 1 and `Py_False` 0. -/
def table : List (Nat × String × Option Nat) := [
  (0x4e, "load_none", none), (0x4a, "load_binint", none), (0x4b, "load_binint1", none), (0x4d, "load_binint2", none), (0x49, "load_int", none), (0x4c, "load_long", none), (0x8a, "load_counted_long", some 1), (0x8b, "load_counted_long", some 4),
  (0x46, "load_float", none), (0x47, "load_binfloat", none), (0x43, "load_counted_binbytes", some 1), (0x42, "load_counted_binbytes", some 4), (0x8e, "load_counted_binbytes", some 8), (0x96, "load_counted_bytearray", none), (0x97, "load_next_buffer", none), (0x98, "load_readonly_buffer", none),
  (0x55, "load_counted_binstring", some 1), (0x54, "load_counted_binstring", some 4), (0x53, "load_string", none), (0x56, "load_unicode", none), (0x8c, "load_counted_binunicode", some 1), (0x58, "load_counted_binunicode", some 4), (0x8d, "load_counted_binunicode", some 8),
  (0x29, "load_counted_tuple", some 0), (0x85, "load_counted_tuple", some 1), (0x86, "load_counted_tuple", some 2), (0x87, "load_counted_tuple", some 3), (0x74, "load_tuple", none), (0x5d, "load_empty_list", none), (0x6c, "load_list", none), (0x7d, "load_empty_dict", none), (0x64, "load_dict", none), (0x8f, "load_empty_set", none),
  (0x90, "load_additems", none), (0x91, "load_frozenset", none), (0x6f, "load_obj", none), (0x69, "load_inst", none), (0x81, "load_newobj", some 0), (0x92, "load_newobj", some 1), (0x63, "load_global", none), (0x93, "load_stack_global", none), (0x61, "load_append", none), (0x65, "load_appends", none), (0x62, "load_build", none),
  (0x32, "load_dup", none), (0x68, "load_binget", none), (0x6a, "load_long_binget", none), (0x67, "load_get", none), (0x28, "load_mark", none), (0x71, "load_binput", none), (0x72, "load_long_binput", none), (0x70, "load_put", none), (0x94, "load_memoize", none), (0x30, "load_pop", none), (0x31, "load_pop_mark", none),
  (0x73, "load_setitem", none), (0x75, "load_setitems", none), (0x50, "load_persid", none), (0x51, "load_binpersid", none), (0x52, "load_reduce", none), (0x80, "load_proto", none), (0x95, "load_frame", none), (0x82, "load_extension", some 1), (0x83, "load_extension", some 2), (0x84, "load_extension", some 4), (0x88, "load_bool", some 1), (0x89, "load_bool", some 0)]
/-- The text for an unknown byte, :7308-7319 -/
def badKey (c : Nat) : String := if 0x20 ≤ c ∧ c ≤ 0x7e ∧ c ≠ 39 ∧ c ≠ 92 then "invalid load key, '" ++ String.singleton (Char.ofNat c) ++ "'."
  else "invalid load key, '\\x" ++ String.ofList ((if c < 16 then ['0'] else []) ++ Nat.toDigits 16 c) ++ "'."
/-- What `load` gets from outside: `run` is a C function of the table by its name; `isUnp` is `PyErr_ExceptionMatches(st->UnpicklingError)`. -/
structure LEnv (ω : Type) where
  /-- `PyObject_GetAttr(self, "persistent_load")` -/
  getPers : QU ω Nat
  isUnp : Exc → Bool
  read : Nat → M ω Bytes
  run : String → Option Nat → M ω Unit
  skip : M ω Unit
/-- The loop, :7230-7325, until STOP -/
def loop (E : LEnv ω) : Nat → M ω Unit
  | 0 => failU stuck
  | f + 1 => fun u s => match E.read 1 u s with
    | (.error e, u, s) => (.error (if E.isUnp e then .py (.named "EOFError" "Ran out of input") else e), u, s)
    | (.ok b, u, s) =>
      let c := (b.getD 0 0).toNat
      if c = 0x2e then (.ok (), u, s)
      else match table.lookup c with
        | some (n, a) => bindU (E.run n a) (fun _ => loop E f) u s
        | none => (.error (unp (badKey c)), u, s)
/-- `load`, :7206-7342. `fuel` bounds the opcodes. -/
def load (E : LEnv ω) (fuel : Nat) : M ω Nat := fun u s => match clear 0 { u with marks := [], markSet := false, fence := 0, proto := 0 } s with
  | (.error e, u, s) => (.error e, u, s)
  | (.ok _, u, s) => match E.getPers u.pub s with
    | (.error e, p, s) => (.error e, { u with pub := p, persLoad := none }, s)
    | (.ok f, p, s) => match bindU (loop E fuel) (fun _ => E.skip) { u with pub := p, persLoad := some f } s with
      | (.error e, u, s) => (.error e, { u with persLoad := none }, s)
      | (.ok _, u, s) => pop { u with persLoad := none } s
/-- `Unpickler.persistent_load`, :7358-7367 -/
def persistentLoad (_pid : Nat) : M ω Nat := failU (unp ("A load persistent id instruction was encountered, " ++ "but no persistent_load function was specified."))
def used : Exc := .py (.named "RuntimeError" "Unpickler object is already used")
/-- `Unpickler.load`, :7383-7404 -/
def loadMethod (ld : M ω Nat) (typeName : String) : M ω Nat := fun u s =>
  if u.read = none then (.error (unp ("Unpickler.__init__() was not called by " ++ typeName ++ ".__init__()")), u, s)
  else if u.running then (.error used, u, s)
  else match ld { u with running := true } s with | (r, u, s) => (r, { u with running := false }, s)

/-- What `find_class` calls outside of its body -/
structure FEnv (ω : Type) where
  /-- `PySys_Audit("pickle.find_class", "OO", module, name)` -/
  audit : Nat → Nat → QU ω Unit
  /-- `PyDict_GetItemWithError` of `_compat_pickle.NAME_MAPPING` with the pair, and of `IMPORT_MAPPING` -/
  nameMap : Nat → Nat → QU ω (Option Nat)
  importMap : Nat → QU ω (Option Nat)
  tupleOf : Nat → Option (List Nat)
  isText : Nat → Bool
  typeName : Nat → String
  importMod : Nat → QU ω Nat
  /-- `get_dotted_path` -/
  dotted : Nat → QU ω (List Nat)
  /-- `getattribute(module, path, 1)` -/
  attrPath : Nat → List Nat → QU ω Nat
  getAttr : Nat → Nat → QU ω Nat
  /-- `%R` -/
  repr : Nat → QU ω String
def rte (m : String) : Exc := .py (.named "RuntimeError" m)
/-- The names of Python 2, :7447-7497 -/
def mapNames (E : FEnv ω) (m n : Nat) : M ω (Nat × Nat) := bindU (ask (E.nameMap m n)) fun i => match i with
  | some i => match E.tupleOf i with
    | some [a, b] =>
      if E.isText a = false ∨ E.isText b = false then failU (rte ("_compat_pickle.NAME_MAPPING values should be pairs of str, not (" ++ cutName (E.typeName a) ++ ", " ++ cutName (E.typeName b) ++ ")"))
      else fun u s => (.ok (a, b), u, s)
    | _ => failU (rte ("_compat_pickle.NAME_MAPPING values should be 2-tuples, not " ++ cutName (E.typeName i)))
  | none => bindU (ask (E.importMap m)) fun i => match i with
    | some i => if E.isText i = false then failU (rte ("_compat_pickle.IMPORT_MAPPING values should be strings, not " ++ cutName (E.typeName i))) else fun u s => (.ok (i, n), u, s)
    | none => fun u s => (.ok (m, n), u, s)
/-- The import and the attribute, :7499-7531 -/
def resolve (E : FEnv ω) (m n : Nat) : M ω Nat := bindU (ask (E.importMod m)) fun md u s =>
  if 4 ≤ u.proto then bindU (ask (E.dotted n)) (fun path u s => match E.attrPath md path u.pub s with
    | (.error e, p, s) =>
      if 1 < path.length then bindU (ask (E.repr n)) (fun a => bindU (ask (E.repr m)) fun b => failU (.py (.named "AttributeError" ("Can't resolve path " ++ a ++ " on module " ++ b)))) { u with pub := p } s
      else (.error e, { u with pub := p }, s)
    | (.ok o, p, s) => (.ok o, { u with pub := p }, s)) u s
  else ask (E.getAttr md n) u s
/-- `Unpickler.find_class`, :7428-7532 -/
def findClassMethod (E : FEnv ω) (m n : Nat) : M ω Nat := bindU (ask (E.audit m n)) fun _ u s =>
  if u.proto < 3 ∧ u.fix then bindU (mapNames E m n) (fun x => resolve E x.1 x.2) u s else resolve E m n u s

/-- `Unpickler_clear`, :7562-7591. The fields for the places in the buffer, `memo_size` and `memo_len` stay. -/
def clearU (E : IO ω) (u : U) (s : ω) : U × ω :=
  let u := { dropFile u with stack := [], markSet := false, fence := 0, persLoad := none, buffers := none, pub := { u.pub with persAttr := none } }
  let r := match u.held with | some h => E.release h u.pub s | none => (u.pub, s)
  ({ u with pub := { r.1 with memo := UM.cleanup { r.1.memo with dict := none } none }, held := none, marks := [], line := [], encoding := none, errors := none }, r.2)
/-- `Unpickler_dealloc`, :7593-7602: the object is gone, what stays is the world. -/
def dealloc (clr : U → ω → U × ω) (u : U) (s : ω) : ω := (clr u s).2
/-- The arguments after the first one: `fix_imports`, `encoding`, `errors`, `buffers` -/
structure Args where
  fix : Option Bool := none
  encoding : Option String := none
  errors : Option String := none
  buffers : Option Nat := none
/-- The functions that `__init__`, `load` and `loads` call, and the order of the last two -/
structure Sets (ω : Type) where
  enc : Option String → Option String → M ω Unit
  buffers : Option Nat → M ω Unit
def Sets.both (S : Sets ω) (a : Args) : M ω Unit := bindU (S.enc (some (a.encoding.getD "ASCII")) (some (a.errors.getD "strict"))) fun _ => S.buffers a.buffers
/-- `Unpickler.__init__`, :7660-7704, with the defaults of its clinic input, :7633-7636 -/
def init (clr : U → ω → U × ω) (stream : Nat → M ω Unit) (S : Sets ω) (file : Nat) (a : Args) : M ω Unit := fun u s =>
  if u.running then (.error used, u, s)
  else
    let r := if u.read ≠ none then clr { u with running := true } s else ({ u with running := true }, s)
    match bindU (stream file) (fun _ => S.both a) r.1 r.2 with
    | (.error e, u, s) => (.error e, { u with running := false }, s)
    | (.ok _, u, s) => (.ok (), { u with fix := a.fix.getD true, stack := [], markSet := false, fence := 0, pub := { u.pub with memo := { u.pub.memo with size := 32, arr := some (List.replicate 32 none) } }, proto := 0, running := false }, s)
/-- `pickle.load`, :8187-8218 -/
def loadImpl (stream : Nat → M ω Unit) (S : Sets ω) (ld : M ω Nat) (del : U → ω → ω) (file : Nat) (a : Args) (s : ω) : Except Exc Nat × ω :=
  match bindU (stream file) (fun _ => bindU (S.both a) fun _ u s => ld { u with fix := a.fix.getD true } s) newU s with | (r, u, s) => (r, del u s)
/-- `pickle.loads`, :8248-8279 -/
def loadsImpl (input : Nat → M ω Nat) (S : Sets ω) (ld : M ω Nat) (del : U → ω → ω) (data : Nat) (a : Args) (s : ω) : Except Exc Nat × ω :=
  match bindU (input data) (fun _ => bindU (S.both a) fun _ u s => ld { u with fix := a.fix.getD true } s) newU s with | (r, u, s) => (r, del u s)

/-! ### The laws -/
/-- The opcodes as in Lib/pickle.py:107-187 and the C function of each; the letter or the number, the name and the third argument -/
def ops : List (Nat × String × Option Nat) :=
  [('(', "mark"), ('0', "pop"), ('1', "pop_mark"), ('2', "dup"), ('F', "float"), ('I', "int"), ('J', "binint"), ('K', "binint1"), ('L', "long"), ('M', "binint2"), ('N', "none"), ('P', "persid"), ('Q', "binpersid"), ('R', "reduce"), ('S', "string"), ('V', "unicode"),
   ('a', "append"), ('b', "build"), ('c', "global"), ('d', "dict"), ('}', "empty_dict"), ('e', "appends"), ('g', "get"), ('h', "binget"), ('i', "inst"), ('j', "long_binget"), ('l', "list"), (']', "empty_list"), ('o', "obj"), ('p', "put"), ('q', "binput"), ('r', "long_binput"),
   ('s', "setitem"), ('t', "tuple"), ('u', "setitems"), ('G', "binfloat")].map (fun x => (x.1.toNat, "load_" ++ x.2, none)) ++
  [('T', "binstring", 4), ('U', "binstring", 1), ('X', "binunicode", 4), (')', "tuple", 0), ('B', "binbytes", 4), ('C', "binbytes", 1)].map (fun x => (x.1.toNat, "load_counted_" ++ x.2.1, some x.2.2)) ++
  [(128, "load_proto", none), (129, "load_newobj", some 0), (130, "load_extension", some 1), (131, "load_extension", some 2), (132, "load_extension", some 4), (133, "load_counted_tuple", some 1), (134, "load_counted_tuple", some 2), (135, "load_counted_tuple", some 3), (136, "load_bool", some 1), (137, "load_bool", some 0),
   (138, "load_counted_long", some 1), (139, "load_counted_long", some 4), (140, "load_counted_binunicode", some 1), (141, "load_counted_binunicode", some 8), (142, "load_counted_binbytes", some 8), (143, "load_empty_set", none), (144, "load_additems", none), (145, "load_frozenset", none), (146, "load_newobj", some 1),
   (147, "load_stack_global", none), (148, "load_memoize", none), (149, "load_frame", none), (150, "load_counted_bytearray", none), (151, "load_next_buffer", none), (152, "load_readonly_buffer", none)]
def Fn (c : UInt8) (n : String) (a : Option Nat) : Prop := (c.toNat, n, a) ∈ ops
/-- A byte that is no opcode: the character itself if it is printable ASCII and neither a quote nor a backslash, else two hexadecimal digits -/
def KeyText (c : UInt8) (t : String) : Prop :=
  let dig (n : Nat) : Char := "0123456789abcdef".toList.getD n ' '
  let plain := 32 ≤ c.toNat ∧ c.toNat < 127 ∧ c ≠ 39 ∧ c ≠ 92
  (plain → t = "invalid load key, '" ++ String.ofList [Char.ofNat c.toNat] ++ "'.") ∧ (¬plain → t = "invalid load key, '\\x" ++ String.ofList [dig (c.toNat / 16), dig (c.toNat % 16)] ++ "'.")
/-- The opcodes one after another, `m` that succeed and then the end: STOP (46), an exception or a byte that is no opcode. -/
inductive Runs (E : LEnv ω) : Nat → U → ω → RU ω Unit → Prop
  | eof {u s e u' s'} : E.read 1 u s = (.error e, u', s') → E.isUnp e = true → Runs E 0 u s (.error (.py (.named "EOFError" "Ran out of input")), u', s')
  | raise {u s e u' s'} : E.read 1 u s = (.error e, u', s') → E.isUnp e = false → Runs E 0 u s (.error e, u', s')
  | stop {u s u' s'} : E.read 1 u s = (.ok [46], u', s') → Runs E 0 u s (.ok (), u', s')
  | bad {u s c t u' s'} : E.read 1 u s = (.ok [c], u', s') → c ≠ 46 → (∀ n a, ¬Fn c n a) → KeyText c t → Runs E 0 u s (.error (.py (.named "UnpicklingError" t)), u', s')
  | fail {u s c n a u' s' e u2 s2} : E.read 1 u s = (.ok [c], u', s') → Fn c n a → E.run n a u' s' = (.error e, u2, s2) → Runs E 0 u s (.error e, u2, s2)
  | more {m u s c n a u' s' u2 s2 z} : E.read 1 u s = (.ok [c], u', s') → Fn c n a → E.run n a u' s' = (.ok (), u2, s2) → Runs E m u2 s2 z → Runs E (m + 1) u s z
/-- `persistent_load` is looked up once, before the first opcode, and is not kept in any case. After STOP the bytes that were only peeked are read, and the top of the stack is the answer. -/
def LoadLaw (f : LEnv ω → Nat → M ω Nat) : Prop := ∀ E fuel u s,
  let u0 := { u with stack := [], marks := [], markSet := false, fence := 0, proto := 0 }
  (∀ e p s', E.getPers u.pub s = (.error e, p, s') → f E fuel u s = (.error e, { u0 with pub := p, persLoad := none }, s')) ∧
  ∀ o p s', E.getPers u.pub s = (.ok o, p, s') → ∀ m r, m < fuel → Runs E m { u0 with pub := p, persLoad := some o } s' r →
    (∀ e u1 s1, r = (.error e, u1, s1) → f E fuel u s = (.error e, { u1 with persLoad := none }, s1)) ∧
    ∀ u1 s1, r = (.ok (), u1, s1) → (∀ e u2 s2, E.skip u1 s1 = (.error e, u2, s2) → f E fuel u s = (.error e, { u2 with persLoad := none }, s2)) ∧
      ∀ u2 s2, E.skip u1 s1 = (.ok (), u2, s2) → (u2.stack.length ≤ u2.fence → Empty { u2 with persLoad := none } s2 (f E fuel u s)) ∧
        ∀ v l, Top u2 v l → f E fuel u s = (.ok v, { u2 with persLoad := none, stack := l }, s2)
/-- The body is constant: the id is not looked at and nothing changes. -/
def PersistentLoadLaw (f : Nat → M ω Nat) : Prop := ∀ pid u s, Fails (.named "UnpicklingError" "A load persistent id instruction was encountered, but no persistent_load function was specified.") u s (f pid u s)
/-- The name of the type is not cut. An unpickler that is running refuses; `running` ends also after an exception. -/
def LoadMethodLaw (f : M ω Nat → String → M ω Nat) : Prop := ∀ ld name u s,
  (u.read = none → Fails (.named "UnpicklingError" ("Unpickler.__init__() was not called by " ++ name ++ ".__init__()")) u s (f ld name u s)) ∧
  (u.read ≠ none → (u.running = true → Fails (.named "RuntimeError" "Unpickler object is already used") u s (f ld name u s)) ∧
    (u.running = false → ∀ r v s', ld { u with running := true } s = (r, v, s') → f ld name u s = (r, { v with running := false }, s')))
/-- Import of the module, then for protocol 4 and more the path with dots, else one attribute -/
def Found (E : FEnv ω) (m n : Nat) (u : U) (s : ω) (z : RU ω Nat) : Prop := AskU (E.importMod m) (fun md u s z =>
  (u.proto < 4 → AskU (E.getAttr md n) Ret u s z) ∧
  (4 ≤ u.proto → AskU (E.dotted n) (fun path u s z =>
    (∀ o p s', E.attrPath md path u.pub s = (.ok o, p, s') → z = (.ok o, { u with pub := p }, s')) ∧
    ∀ e p s', E.attrPath md path u.pub s = (.error e, p, s') → (path.length ≤ 1 → z = (.error e, { u with pub := p }, s')) ∧
      (1 < path.length → AskU (E.repr n) (fun a => AskU (E.repr m) fun b => Fails (.named "AttributeError" ("Can't resolve path " ++ a ++ " on module " ++ b))) { u with pub := p } s' z)) u s z)) u s z
/-- The audit event comes first. Below protocol 3, and with fix_imports, the old names are mapped: the pair, or else the module alone. -/
def FindClassLaw (f : FEnv ω → Nat → Nat → M ω Nat) : Prop := ∀ E m n u s, let cut (o : Nat) := String.ofList (UnicodeObj.CodecsPy.cutUtf8 200 (E.typeName o).toList)
  AskU (E.audit m n) (fun _ u s z =>
    (3 ≤ u.proto ∨ u.fix = false → Found E m n u s z) ∧
    (u.proto < 3 → u.fix = true → AskU (E.nameMap m n) (fun i u s z =>
      (∀ i', i = some i' →
        ((¬∃ a b, E.tupleOf i' = some [a, b]) → Fails (.named "RuntimeError" ("_compat_pickle.NAME_MAPPING values should be 2-tuples, not " ++ cut i')) u s z) ∧
        ∀ a b, E.tupleOf i' = some [a, b] → (E.isText a = false ∨ E.isText b = false → Fails (.named "RuntimeError" ("_compat_pickle.NAME_MAPPING values should be pairs of str, not (" ++ cut a ++ ", " ++ cut b ++ ")")) u s z) ∧
          (E.isText a = true → E.isText b = true → Found E a b u s z)) ∧
      (i = none → AskU (E.importMap m) (fun j u s z => (j = none → Found E m n u s z) ∧
        ∀ j', j = some j' → (E.isText j' = false → Fails (.named "RuntimeError" ("_compat_pickle.IMPORT_MAPPING values should be strings, not " ++ cut j')) u s z) ∧ (E.isText j' = true → Found E j' n u s z)) u s z)) u s z)) u s (f E m n u s)
/-- A held buffer is released once, after the methods of the file, the buffers and `persistent_load` have gone, and before the memo goes. What stays: the places in the buffer, `memo_size`, `memo_len`, `proto`, `fix_imports` and `running`. -/
def ClearULaw (f : IO ω → U → ω → U × ω) : Prop := ∀ E u s p s',
  (u.held = none → p = { u.pub with persAttr := none } ∧ s' = s) → (∀ h, u.held = some h → E.release h { u.pub with persAttr := none } s = (p, s')) →
  f E u s = ({ u with read := none, readinto := none, readline := none, peek := none, stack := [], markSet := false, fence := 0, persLoad := none, buffers := none, held := none, marks := [], line := [], encoding := none, errors := none
                      pub := { p with memo := { p.memo with arr := none, dict := none } } }, s')
def DeallocLaw (f : (U → ω → U × ω) → U → ω → ω) : Prop := ∀ clr u s v s', clr u s = (v, s') → f clr u s = s'
/-- The encoding and errors are set and then the buffers; `d` are the values with the defaults. An exception goes to `bad`, and what follows without one is `k`. -/
def Setting (S : Sets ω) (a : Args) (bad : Exc → U → ω → Prop) (k : U → ω → Prop) (u : U) (s : ω) : Prop := ∀ enc err,
  (a.encoding = none → enc = "ASCII") → (∀ e, a.encoding = some e → enc = e) → (a.errors = none → err = "strict") → (∀ e, a.errors = some e → err = e) →
  (∀ e u1 s1, S.enc (some enc) (some err) u s = (.error e, u1, s1) → bad e u1 s1) ∧
  ∀ u1 s1, S.enc (some enc) (some err) u s = (.ok (), u1, s1) → (∀ e u2 s2, S.buffers a.buffers u1 s1 = (.error e, u2, s2) → bad e u2 s2) ∧ ∀ u2 s2, S.buffers a.buffers u1 s1 = (.ok (), u2, s2) → k u2 s2
/-- `fix_imports` is true if it is omitted. -/
def FixIs (a : Args) (b : Bool) : Prop := (a.fix = none → b = true) ∧ ∀ x, a.fix = some x → b = x
/-- An unpickler that was initialized before is cleared first. `memo_len` and the places in the buffer are not set. -/
def InitLaw (f : (U → ω → U × ω) → (Nat → M ω Unit) → Sets ω → Nat → Args → M ω Unit) : Prop := ∀ clr stream S file a u s,
  (u.running = true → Fails (.named "RuntimeError" "Unpickler object is already used") u s (f clr stream S file a u s)) ∧
  (u.running = false → ∀ u0 s0, (u.read = none → u0 = { u with running := true } ∧ s0 = s) → (u.read ≠ none → clr { u with running := true } s = (u0, s0)) →
    let bad := fun e v s' => f clr stream S file a u s = (.error e, { v with running := false }, s')
    (∀ e v s', stream file u0 s0 = (.error e, v, s') → bad e v s') ∧
    ∀ v s', stream file u0 s0 = (.ok (), v, s') → Setting S a bad (fun v s' => ∀ b, FixIs a b →
      f clr stream S file a u s = (.ok (), { v with fix := b, stack := [], markSet := false, fence := 0, proto := 0, running := false, pub := ⟨⟨some (List.replicate 32 none), 32, v.pub.memo.len, v.pub.memo.dict⟩, v.pub.persAttr⟩ }, s')) v s')
/-- A new unpickler gets the input and the arguments, loads one object and goes, also after an exception. -/
def ModuleLaw (input : Nat → M ω α) (f : Sets ω → M ω Nat → (U → ω → ω) → Nat → Args → ω → Except Exc Nat × ω) : Prop := ∀ S ld del x a s,
  let bad := fun e v s' => f S ld del x a s = (.error e, del v s')
  (∀ e v s', input x newU s = (.error e, v, s') → bad e v s') ∧
  ∀ o v s', input x newU s = (.ok o, v, s') → Setting S a bad (fun v s' => ∀ b, FixIs a b → ∀ r w s2, ld { v with fix := b } s' = (r, w, s2) → f S ld del x a s = (r, del w s2)) v s'

/-! ### Proofs -/
theorem table_ops : ∀ c : Fin 256, c.val ≠ 46 → ∀ x, table.lookup c.val = some x ↔ (c.val, x) ∈ ops := by
  have h1 : ∀ c : Fin 256, c.val ≠ 46 → (ops.filter (·.1 = c.val)).map (·.2) = (table.lookup c.val).toList := by decide +kernel
  intro c hc x
  have := h1 c hc
  constructor
  · intro h; rw [h] at this
    have hx : x ∈ (ops.filter (·.1 = c.val)).map (·.2) := by rw [this]; simp
    obtain ⟨y, hy, e⟩ := List.mem_map.1 hx
    obtain ⟨hm, hf⟩ := List.mem_filter.1 hy
    have : y.1 = c.val := by simpa using hf
    rw [← this, ← e]; exact hm
  · intro h
    have hx : x ∈ (ops.filter (·.1 = c.val)).map (·.2) := List.mem_map.2 ⟨(c.val, x), List.mem_filter.2 ⟨h, by simp⟩, rfl⟩
    rw [this] at hx; simpa using hx
theorem badKey_text : ∀ c : Fin 256, KeyText (UInt8.ofNat c.val) (badKey c.val) := by unfold KeyText; decide +kernel
theorem keyText_eq {c : UInt8} {t} (h : KeyText c t) : t = badKey c.toNat := by
  have := badKey_text ⟨c.toNat, c.toNat_lt⟩
  simp only [UInt8.ofNat_toNat] at this
  by_cases p : 32 ≤ c.toNat ∧ c.toNat < 127 ∧ c ≠ 39 ∧ c ≠ 92
  · rw [h.1 p, this.1 p]
  · rw [h.2 p, this.2 p]
theorem ne46 {c : UInt8} (h : c ≠ 46) : c.toNat ≠ 46 := fun x => h (UInt8.toNat_inj.1 x)
theorem fn_ne {c : UInt8} {n a} (h : Fn c n a) : c ≠ 46 := by
  rintro rfl
  have : ∀ x ∈ ops, x.1 ≠ 46 := by decide +kernel
  exact this _ h rfl
theorem fn_lookup {c : UInt8} {n a} (h : Fn c n a) : table.lookup c.toNat = some (n, a) := (table_ops ⟨c.toNat, c.toNat_lt⟩ (ne46 (fn_ne h)) _).2 h
theorem loop_of {E : LEnv ω} {m u s r} (h : Runs E m u s r) : ∀ fuel, m < fuel → loop E fuel u s = r := by
  induction h with
  | eof a b => intro f hf; obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩; simp [loop, a, b]
  | raise a b => intro f hf; obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩; simp [loop, a, b]
  | stop a => intro f hf; obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩; simp [loop, a]
  | @bad u s c t u' s' a b d k =>
    intro f hf; obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    have : table.lookup c.toNat = none := by
      cases e : table.lookup c.toNat with
      | none => rfl
      | some x => exact absurd ((table_ops ⟨c.toNat, c.toNat_lt⟩ (ne46 b) x).1 e) (d x.1 x.2)
    simp [loop, a, ne46 b, this, unp, keyText_eq k]
  | @fail u s c n a' u' s' e u2 s2 a b d =>
    intro f hf; obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    simp [loop, a, ne46 (fn_ne b), fn_lookup b, bindU, d]
  | @more m u s c n a' u' s' u2 s2 z a b d _ ih =>
    intro f hf; obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    simp only [loop, a, List.getD_cons_zero, ne46 (fn_ne b), if_false, fn_lookup b, bindU, d]; exact ih g (by omega)
theorem clear_zero (u : U) (s : ω) : clear 0 u s = (.ok (), { u with stack := [] }, s) := (clear_law 0 u s).2 u.stack [] (by simp) rfl
theorem load_law : LoadLaw (ω := ω) load := by
  intro E fuel u s
  refine ⟨fun e p s' h => by simp [load, clear_zero, h], fun o p s' h m r hm w => ?_⟩
  have L := loop_of w fuel hm
  refine ⟨fun e u1 s1 hr => ?_, fun u1 s1 hr => ⟨fun e u2 s2 hs => ?_, fun u2 s2 hs => ⟨fun hl => ?_, fun v l t => ?_⟩⟩⟩ <;> subst hr
  · simp [load, clear_zero, h, bindU, L]
  · simp [load, clear_zero, h, bindU, L, hs]
  · simp only [load, clear_zero, h, bindU, L, hs]; simp [pop, hl, Empty, underflow, unp]
  · simp only [load, clear_zero, h, bindU, L, hs]; exact pop_top (u := { u2 with persLoad := none }) t
theorem persistentLoad_law : PersistentLoadLaw (ω := ω) persistentLoad := fun _ _ _ => rfl
theorem loadMethod_law : LoadMethodLaw (ω := ω) loadMethod := fun ld name u s =>
  ⟨fun h => by simp [loadMethod, h, Fails, unp], fun h => ⟨fun r => by simp [loadMethod, h, r, Fails, used], fun r x v s' e => by simp [loadMethod, h, r, e]⟩⟩
theorem found (E : FEnv ω) (m n : Nat) (u : U) (s : ω) : Found E m n u s (resolve E m n u s) := ask_bind fun md u s => by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [if_neg (by omega)]; exact ask_ret
  · rw [if_pos h]
    refine ask_bind fun path u s => ⟨fun o p s' a => by simp [a], fun e p s' a => ⟨fun l => by simp [a, Nat.not_lt.2 l], fun l => ?_⟩⟩
    simp only [a, l, if_true]
    exact ask_bind fun _ _ _ => ask_bind fun _ _ _ => rfl
theorem bind_fail {e : Exc} {g : α → M ω β} {u : U} {s : ω} : bindU (failU e) g u s = (.error e, u, s) := rfl
theorem findClass_law : FindClassLaw (ω := ω) findClassMethod := fun E m n u s => ask_bind fun _ u s => by
  refine ⟨fun h => ?_, fun h1 h2 => ?_⟩
  · rw [if_neg (by rintro ⟨a, b⟩; rcases h with h | h; omega; rw [h] at b; cases b)]; exact found E m n u s
  · rw [if_pos ⟨h1, h2⟩]
    have assoc : ∀ (g : Option Nat → M ω (Nat × Nat)) (k : Nat × Nat → M ω Nat), bindU (bindU (ask (E.nameMap m n)) g) k u s = bindU (ask (E.nameMap m n)) (fun i => bindU (g i) k) u s := by
      intro g k; unfold bindU; cases ask (E.nameMap m n) u s with | mk r t => cases r <;> rfl
    unfold mapNames; rw [assoc]
    refine ask_bind fun i u s => ⟨fun i' hi => ?_, fun hi => ?_⟩
    · subst hi
      refine ⟨fun hx => ?_, fun a b ht => ⟨fun hc => ?_, fun ha hb => ?_⟩⟩
      · rcases ht : E.tupleOf i' with _ | (_ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩) <;> simp only [ht]
        case some.cons.cons.nil => exact absurd ⟨a, b, ht⟩ hx
        all_goals rfl
      · simp only [ht, hc, if_true]; rfl
      · simp only [ht, ha, hb, Bool.true_eq_false, or_self, if_false]; exact found E a b u s
    · subst hi
      have assoc2 : ∀ (g : Option Nat → M ω (Nat × Nat)) (k : Nat × Nat → M ω Nat), bindU (bindU (ask (E.importMap m)) g) k u s = bindU (ask (E.importMap m)) (fun i => bindU (g i) k) u s := by
        intro g k; unfold bindU; cases ask (E.importMap m) u s with | mk r t => cases r <;> rfl
      dsimp only; rw [assoc2]
      refine ask_bind fun j u s => ⟨fun hj => by subst hj; exact found E m n u s, fun j' hj => ?_⟩
      subst hj
      exact ⟨fun hc => by simp only [hc, if_true]; rfl, fun hc => by simp only [hc, Bool.true_eq_false, if_false]; exact found E j' n u s⟩
theorem clearU_law : ClearULaw (ω := ω) clearU := by
  intro E u s p s' h0 h1
  cases hh : u.held with
  | none => obtain ⟨rfl, rfl⟩ := h0 hh; simp [clearU, dropFile, hh, UM.cleanup]
  | some h => have := h1 h hh; simp [clearU, dropFile, hh, UM.cleanup, this]
theorem dealloc_law : DeallocLaw (ω := ω) dealloc := fun clr u s v s' h => by simp [dealloc, h]
theorem getD_of {γ : Type} {o : Option γ} {d v : γ} (h0 : o = none → v = d) (h1 : ∀ e, o = some e → v = e) : o.getD d = v := by
  cases o with | none => exact (h0 rfl).symm | some x => exact (h1 x rfl).symm
theorem init_law : InitLaw (ω := ω) init := by
  intro clr stream S file a u s
  refine ⟨fun h => by simp [init, h, Fails, used], fun h u0 s0 n0 n1 => ?_⟩
  have hr : (if u.read ≠ none then clr { u with running := true } s else ({ u with running := true }, s)) = (u0, s0) := by
    by_cases c : u.read = none
    · obtain ⟨rfl, rfl⟩ := n0 c; simp [c]
    · simp [c, n1 c]
  refine ⟨fun e v s' hs => by simp only [init, h, Bool.false_eq_true, if_false, hr, bindU, hs], fun v s' hs enc err a1 a2 a3 a4 => ?_⟩
  have e1 := getD_of a1 a2; have e2 := getD_of a3 a4
  refine ⟨fun e u1 s1 x => by simp only [init, h, Bool.false_eq_true, if_false, hr, bindU, hs, Sets.both, e1, e2, x], fun u1 s1 x => ⟨fun e u2 s2 y => by simp only [init, h, Bool.false_eq_true, if_false, hr, bindU, hs, Sets.both, e1, e2, x, y], fun u2 s2 y b hb => ?_⟩⟩
  simp only [init, h, Bool.false_eq_true, if_false, hr, bindU, hs, Sets.both, e1, e2, x, y, getD_of hb.1 hb.2]
theorem loadImpl_law (stream : Nat → M ω Unit) : ModuleLaw stream (loadImpl stream) := by
  intro S ld del x a s
  refine ⟨fun e v s' hs => by simp only [loadImpl, bindU, hs], fun _ v s' hs enc err a1 a2 a3 a4 => ?_⟩
  have e1 := getD_of a1 a2; have e2 := getD_of a3 a4
  refine ⟨fun e u1 s1 x => by simp only [loadImpl, bindU, hs, Sets.both, e1, e2, x], fun u1 s1 x => ⟨fun e u2 s2 y => by simp only [loadImpl, bindU, hs, Sets.both, e1, e2, x, y], fun u2 s2 y b hb r w s3 hl => ?_⟩⟩
  simp only [loadImpl, bindU, hs, Sets.both, e1, e2, x, y, getD_of hb.1 hb.2, hl]
theorem loadsImpl_law (input : Nat → M ω Nat) : ModuleLaw input (loadsImpl input) := by
  intro S ld del x a s
  refine ⟨fun e v s' hs => by simp only [loadsImpl, bindU, hs], fun _ v s' hs enc err a1 a2 a3 a4 => ?_⟩
  have e1 := getD_of a1 a2; have e2 := getD_of a3 a4
  refine ⟨fun e u1 s1 x => by simp only [loadsImpl, bindU, hs, Sets.both, e1, e2, x], fun u1 s1 x => ⟨fun e u2 s2 y => by simp only [loadsImpl, bindU, hs, Sets.both, e1, e2, x, y], fun u2 s2 y b hb r w s3 hl => ?_⟩⟩
  simp only [loadsImpl, bindU, hs, Sets.both, e1, e2, x, y, getD_of hb.1 hb.2, hl]
end PyLean.Pickle.CU

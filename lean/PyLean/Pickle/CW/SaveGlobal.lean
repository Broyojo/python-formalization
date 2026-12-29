import PyLean.Pickle.CW.SaveReduce

/-!
Modules/_pickle.c, CPython 3.15.2: `save_global`, which saves a class or function by its name, and what it uses to find the module and the name.
-/

namespace PyLean.Pickle.CW
open PyLean

/-- A str, by its code points -/
abbrev Txt := List Nat
def txt (s : String) : Txt := s.toList.map Char.toNat
/-- What runs outside of the pickler: it may raise, and change the pickler's attributes and the state. -/
abbrev Q (ω α : Type) := Pub → ω → Except Exc α × Pub × ω
variable {ω : Type}
def Q.pure {α : Type} (a : α) : Q ω α := fun p s => (.ok a, p, s)
def Q.fail {α : Type} (e : Exc) : Q ω α := fun p s => (.error e, p, s)
def Q.bind {α β : Type} (q : Q ω α) (k : α → Q ω β) : Q ω β := fun p s => match q p s with
  | (.error e, p, s) => (.error e, p, s)
  | (.ok a, p, s) => k a p s

/-! ### Dotted names -/
/-- `get_dotted_path`, :2000-2003: `name.split('.')` -/
def splitPath : Txt → List Txt
  | [] => [[]]
  | c :: t => if c = 0x2e then [] :: splitPath t else match splitPath t with
    | [] => [[c]]
    | a :: l => (c :: a) :: l
/-- `join_dotted_path`, :2006-2010: `'.'.join(path)` -/
def joinPath : List Txt → Txt
  | [] => []
  | [a] => a
  | a :: b :: l => a ++ 0x2e :: joinPath (b :: l)
/-- `_Py_IsPrivateName`, Python/symtable.c:3311-3329, and `_Py_Mangle`, :3332-3391, for a name without dots -/
def mangleOne (parent name : Txt) : Txt :=
  if name.length < 3 ∨ name.take 2 ≠ [0x5f, 0x5f] ∨ name.reverse.take 2 = [0x5f, 0x5f] then name
  else match parent.dropWhile (· = 0x5f) with
    | [] => name
    | p => 0x5f :: p ++ name
/-- `mangle_dotted_path`, :2014-2034. It goes from the end, so the name before is always as it was. The answer says if a name is another one now. -/
def manglePath : List Txt → Bool × List Txt
  | [] => (false, [])
  | [a] => (false, [a])
  | a :: b :: l =>
    let r := manglePath (b :: l)
    let c := mangleOne a b
    (r.1 || c != b, a :: c :: r.2.tail)

structure GParts (ω : Type) where
  save : Nat → Step ω
  memoPut : Nat → Step ω
  /-- The text of a str; `none` for another object -/
  text : Nat → Option Txt
  /-- `tp_name` -/
  typeName : Nat → String
  /-- A str with this text -/
  str : Txt → ω → Nat × ω
  /-- `%R` and `%S` -/
  repr : Nat → String
  show' : Nat → String
  showExc : Exc → String
  /-- `PyObject_GetOptionalAttr`: `none` in place of an AttributeError -/
  opt : Nat → Txt → Q ω (Option Nat)
  /-- `PyObject_GetAttr` -/
  attr : Nat → Txt → Q ω Nat
  isAttrErr : Exc → Bool
  /-- ImportError or ValueError -/
  isImportErr : Exc → Bool
  noneObj : Nat
  sysModules : Q ω Nat
  isDict : Nat → Bool
  entries : Nat → ω → List (Option (Nat × Nat))
  iter : Nat → Q ω Nat
  next : Nat → Q ω (Option Nat)
  getItem : Nat → Nat → Q ω Nat
  imp : Nat → Q ω Nat
  /-- `whichmodule`, for the object, its name and the path -/
  which : Nat → Nat → List Txt → Q ω Nat
  /-- `copyreg._extension_registry[module, name]` and what `PyLong_AsLong` makes of it -/
  ext : Nat → Nat → Q ω (Option (Except Exc Int))
  /-- `_compat_pickle.REVERSE_NAME_MAPPING` and `REVERSE_IMPORT_MAPPING` -/
  names : Nat → Nat → Q ω (Option Nat)
  imports : Nat → Q ω (Option Nat)
  /-- The items of a tuple of two -/
  pair : Nat → Option (Nat × Nat)
  fixImports : Nat → Nat → Q ω (Nat × Nat)
  /-- `builtins.getattr` -/
  getattrObj : Nat

def cut (n : Nat) (s : String) : String := String.ofList (UnicodeObj.CodecsPy.cutUtf8 n s.toList)
/-- `check_dotted_path`, :2037-2051 -/
def checkPath (P : GParts ω) (o : Nat) (path : List Txt) : Except Exc Unit := if txt "<locals>" ∈ path then .error (pickling ("Can't pickle local object " ++ P.repr o)) else .ok ()
/-- `getattribute`, :2054-2076, with `raises` -/
def getPath (P : GParts ω) : Nat → List Txt → Q ω Nat
  | o, [] => .pure o
  | o, n :: l => (P.attr o n).bind fun x => getPath P x l
/-- The same without `raises` -/
def getPathOpt (P : GParts ω) : Nat → List Txt → Q ω (Option Nat)
  | o, [] => .pure (some o)
  | o, n :: l => (P.opt o n).bind fun x => match x with | none => .pure none | some x => getPathOpt P x l
/-- `_checkmodule`, :2079-2104: `true` for 0. -1 with an exception is the exception. -/
def checkModule (P : GParts ω) (name module o : Nat) (path : List Txt) : Q ω Bool :=
  if module = P.noneObj then .pure false
  else if P.text name = some (txt "__main__") then .pure false
  else if P.text name = some (txt "__mp_main__") then .pure false
  else (getPathOpt P module path).bind fun c => .pure (c = some o)
/-- The loops of `whichmodule`; `σ` is the place in the dict. -/
def search {σ : Type} (nxt : σ → Q ω (Option ((Nat × Nat) × σ))) (chk : Nat × Nat → Q ω Bool) : Nat → σ → Q ω (Option Nat)
  | 0, _ => .fail stuck
  | f + 1, i => (nxt i).bind fun r => match r with
    | none => .pure none
    | some (x, i) => (chk x).bind fun b => if b then .pure (some x.1) else search nxt chk f i
/-- `PyDict_Next` over a dict that is read each time as it is then -/
def dictNext (P : GParts ω) (d : Nat) : Nat → Q ω (Option ((Nat × Nat) × Nat)) := fun i p s => (.ok (nextEntry (P.entries d s) i), p, s)
/-- `PyIter_Next`, then `modules[name]` -/
def iterNext (P : GParts ω) (d it : Nat) : Unit → Q ω (Option ((Nat × Nat) × Unit)) := fun _ => (P.next it).bind fun n => match n with
  | none => .pure none
  | some n => (P.getItem d n).bind fun m => .pure (some ((n, m), ()))
/-- `whichmodule`, :2107-2243. `most` is the number of modules that the model looks at. -/
def whichModule (P : GParts ω) (most : Nat) (o name : Nat) (path : List Txt) : Q ω Nat := match checkPath P o path with
  | .error e => .fail e
  | .ok _ => (P.opt o (txt "__module__")).bind fun m =>
    let found : Q ω Nat := if m = none ∨ m = some P.noneObj then
        P.sysModules.bind fun d =>
          (if P.isDict d then search (dictNext P d) (fun x => checkModule P x.1 x.2 o path) most 0
            else (P.iter d).bind fun it => search (iterNext P d it) (fun x => checkModule P x.1 x.2 o path) most ()).bind fun r => match r with
              | some n => .pure n
              | none => fun p s => let x := P.str (txt "__main__") s; (.ok x.1, p, x.2)
      else .pure (m.getD 0)
    found.bind fun m => fun p s => match P.imp m p s with
      | (.error e, p, s) => (.error (if P.isImportErr e then pickling ("Can't pickle " ++ P.repr o ++ ": " ++ P.showExc e) else e), p, s)
      | (.ok module, p, s) => match getPath P module path p s with
        | (.error e, p, s) => (.error (if P.isAttrErr e then pickling ("Can't pickle " ++ P.repr o ++ ": it's not found as " ++ P.show' m ++ "." ++ P.show' name) else e), p, s)
        | (.ok x, p, s) => if x ≠ o then (.error (pickling ("Can't pickle " ++ P.repr o ++ ": it's not the same object as " ++ P.show' m ++ "." ++ P.show' name)), p, s) else (.ok m, p, s)
def compatErr (m : String) : Exc := .py (.named "RuntimeError" m)
/-- `fix_imports`, :3875-3934 -/
def fixImports (P : GParts ω) (m n : Nat) : Q ω (Nat × Nat) := (P.names m n).bind fun r => match r with
  | some x => match P.pair x with
    | none => .fail (compatErr ("_compat_pickle.REVERSE_NAME_MAPPING values should be 2-tuples, not " ++ cut 200 (P.typeName x)))
    | some (a, b) =>
      if P.text a = none ∨ P.text b = none then .fail (compatErr ("_compat_pickle.REVERSE_NAME_MAPPING values should be pairs of str, not (" ++ cut 200 (P.typeName a) ++ ", " ++ cut 200 (P.typeName b) ++ ")"))
      else .pure (a, b)
  | none => (P.imports m).bind fun r => match r with
    | some x => if P.text x = none then .fail (compatErr ("_compat_pickle.REVERSE_IMPORT_MAPPING values should be strings, not " ++ cut 200 (P.typeName x))) else .pure (x, n)
    | none => .pure (m, n)
/-- `PyUnicode_AsUTF8String` in protocol 3, `PyUnicode_AsASCIIString` below; `none` is a UnicodeEncodeError. -/
def encodeName (proto : Nat) (t : Txt) : Option Bytes :=
  if proto = 3 then (if t.any (fun c => 0xd800 ≤ c ∧ c ≤ 0xdfff) then none else some (String.ofList (t.map Char.ofNat)).toUTF8.toList)
  else if t.any (fun c => 128 ≤ c) then none else some (t.map Nat.toUInt8)
def putName (P : GParts ω) (what : String) (x : Nat) : Step ω := fun w s => match P.text x with
  | none => (.error (.py (.typeError "bad argument type for built-in operation")), w, s)
  | some t => match encodeName w.proto t with
    | none => bad ("can't pickle " ++ what ++ " identifier " ++ P.repr x ++ " using pickle protocol " ++ toString w.proto) w s
    | some b => seq [put b, put [0x0a]] w s
def many (n : Nat) (f : Step ω) : List (Step ω) := List.replicate n f
/-- `gen_global:` below protocol 4, :4039-4137 -/
def putGlobal (P : GParts ω) (m name : Nat) (path : List Txt) : Step ω := fun w s =>
  let old := w.proto < 2
  let mark : Step ω := fun w s => if w.proto < 2 then put [0x28] w s else (.ok (), w, s)
  let first : Step ω := seq [P.save P.getattrObj, mark]
  seq [seq (many (path.length - 1) first), put [0x63],
    fun w s =>
      let (n, s) := if 1 < path.length then P.str (path.headD []) s else (name, s)
      let go := fun (e : Nat × Nat) => seq [putName P "module" e.1, putName P "global" e.2]
      if w.proto < 3 ∧ w.fix then ask (P.fixImports m n) go w s else go (m, n) w s,
    seq (path.tail.map fun t => fun w s => let x := P.str t s; seq [P.save x.1, put [if old then 0x74 else 0x86], put [0x52]] w x.2)] w s
/-- :3999-4030 -/
def putExt (r : Except Exc Int) : Step ω := match r with
  | .error e => fail e
  | .ok c =>
    if c ≤ 0 ∨ 0x7fffffff < c then fail (.py (.named "RuntimeError" ("extension code " ++ toString c ++ " is out of range")))
    else if c ≤ 0xff then put [0x82, c.toNat.toUInt8]
    else if c ≤ 0xffff then put (0x83 :: leBytes c.toNat 2)
    else put (0x84 :: leBytes c.toNat 4)
/-- The name of the object, :3949-3959 -/
def nameOfObj (P : GParts ω) (o : Nat) : Option Nat → Q ω Nat
  | some n => .pure n
  | none => (P.opt o (txt "__qualname__")).bind fun r => match r with
    | some n => .pure n
    | none => P.attr o (txt "__name__")
/-- `save_global`, :3937-4165 -/
def saveGlobal (P : GParts ω) (o : Nat) (name : Option Nat) : Step ω := ask (nameOfObj P o name) fun n => match P.text n with
  | none => fail (.py (.typeError ("must be str, not " ++ cut 100 (P.typeName n))))
  | some t => fun w s =>
    let r := manglePath (splitPath t)
    let (n, s) := if r.1 then P.str (joinPath r.2) s else (n, s)
    ask (P.which o n r.2) (fun m =>
      let gen : Step ω := fun w s => if 4 ≤ w.proto then seq [P.save m, P.save n, put [0x93], P.memoPut o] w s else seq [putGlobal P m n r.2, P.memoPut o] w s
      fun w s => if 2 ≤ w.proto then ask (P.ext m n) (fun c => match c with
        | none => gen
        | some c => putExt c) w s else gen w s) w s
end PyLean.Pickle.CW

import PyLean.DiffCore
import PyLean.CoreLibs.Fnc.Meth

/-! Difftest of Objects/classobject.c (difftest/corelibs_method.py) -/

namespace PyLean.CoreLibs.Fnc.MethDiff

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Blt PyLean.CoreLibs.Fnc.Mt

/-- r an object of the interpreter with a name, x a stand-in that can be called, y one that cannot, with the number of its class, c this class; got an attribute that the type gives; m, im, t what was made -/
inductive V | none | b (b : Bool) | i (i : Int) | s (s : String) | r (id : String) | x (k : Nat) | y (k c : Nat) | c (k : Nat) | got (name : String) | m (f s : V) | im (f : V) | t (l : List V) | ni
  deriving BEq, Inhabited
inductive X | tape (kind : String) (n : Nat) | py (cls text : String)
inductive A | val (v : V) | raise (kind : String) (n : Nat) | err (cls text : String)
structure MS where
  log : Array Json := #[]
  tape : List A
structure MC where
  attrs : List ((V × String) × A)
  classes : List String
  types : List (String × String)
  /-- what the two types have under a name: with `__get__` or without -/
  table : List (String × Bool)
  nobuiltin : Bool

def arr (l : List Json) : Json := .arr l.toArray
partial def enc : V → Json
  | .none => arr ["n"] | .b b => arr ["b", b] | .i i => arr ["i", toString i] | .s s => arr ["s", s] | .r id => arr ["r", id] | .x k => arr ["x", k] | .y k c => arr ["y", k, c] | .c k => arr ["c", k] | .got s => arr ["got", s]
  | .m f s => arr ["m", enc f, enc s] | .im f => arr ["im", enc f] | .t l => arr ["t", arr (l.map enc)] | .ni => arr ["ni"]
partial def dec (j : Json) : Except String V := do
  let l := (← j.getArr?).toList
  match l with
  | t :: r => match (← t.getStr?), r with
    | "n", _ => return .none | "b", [b] => return .b (← b.getBool?) | "i", [i] => match (← i.getStr?).toInt? with | some i => return .i i | none => .error "int"
    | "s", [s] => return .s (← s.getStr?) | "r", [s] => return .r (← s.getStr?) | "x", [k] => return .x (← k.getNat?) | "y", [k, c] => return .y (← k.getNat?) (← c.getNat?) | "c", [k] => return .c (← k.getNat?)
    | "m", [f, s] => return .m (← dec f) (← dec s) | "im", [f] => return .im (← dec f)
    | _, _ => .error "value"
  | _ => .error "value"
def decO (j : Json) : Except String (Option V) := do if (← j.getArr?) == #[Json.str "null"] then return none else return some (← dec j)
def decA (j : Json) : Except String A := do match (← j.getArr?).toList with
  | [t, k, n] => if (← t.getStr?) = "raise" then return .raise (← k.getStr?) (← n.getNat?) else if (← t.getStr?) = "err" then return .err (← k.getStr?) (← n.getStr?) else return .val (← dec j)
  | _ => return .val (← dec j)
def answer (a : A) (s : MS) : Except X V × MS := match a with | .val v => (.ok v, s) | .raise k n => (.error (.tape k n), s) | .err k t => (.error (.py k t), s)
def isX : V → Bool | .x _ => true | _ => false
def write (f : String) (l : List Json) (s : MS) : MS := { s with log := s.log.push (arr [f, arr l]) }
def pop (f : String) (l : List Json) (s : MS) : Except X V × MS := let s := write f l s; match s.tape with | [] => (.ok .none, s) | a :: r => answer a { s with tape := r }
def attrErr : X → Bool | .tape k _ => k = "attr" ∨ k = "subattr" | .py k _ => k = "AttributeError"
def env (c : MC) : MtEnv V X MS :=
  let ga (f n : V) (s : MS) : Except X V × MS := match n with
    | .s n => let s := if isX f then write "get" [enc f, n] s else s
      match c.attrs.find? (fun p => p.1.1 == f && p.1.2 == n) with
      | some p => answer p.2 s | none => (.error (.py "AttributeError" "?"), s)
    | _ => (.error (.py "TypeError" "name"), s)
  let ty : V → String := fun v => match v with | .none => "NoneType" | .b _ => "bool" | .i _ => "int" | .s _ => "str" | .r id => (c.types.lookup id).getD "?" | .x _ => "Stand" | .y _ k => c.classes.getD k "?" | .c _ => "type" | .m _ _ => "method" | .im _ => "instancemethod" | _ => "?"
  { none := .none, true_ := .b true, false_ := .b false, notImplemented := .ni, str := .s, file := "Objects/classobject.c", isAttrErr := attrErr
    isStr := fun v => match v with | .s _ => true | .r "ssub" => true | _ => false
    strText := fun v => match v with | .s t => t | .r "ssub" => "__sub" | _ => "?"
    callable := fun v => match v with | .x _ | .c _ | .m _ _ | .im _ => true | .r id => id ≠ "ssub" && id ≠ "builtins" | _ => false
    isMethod := fun v => match v with | .m _ _ => true | _ => false, isInstance := fun v => match v with | .im _ => true | _ => false
    isType := fun v => match v with | .c _ => true | .r "int" => true | _ => false
    imFunc := fun v => match v with | .m f _ => f | _ => .none, imSelf := fun v => match v with | .m _ s => s | _ => .none, func := fun v => match v with | .im f => f | _ => .none
    newMethod := fun f o s => (.m f o, s), newInstance := fun f s => (.im f, s), tuple := fun l s => (.t l, s)
    typeOf := fun v _ => .got (ty v), className := fun v _ => match v with | .got t => t | .c k => c.classes.getD k "?" | .r "int" => "int" | _ => "?"
    address := fun _ => "@", lookup := fun _ n _ => match n with | .s n => if (c.table.lookup n).isSome then some (.got n) else none | _ => none
    hasGet := fun d _ => match d with | .got n => (c.table.lookup n).getD false | _ => false
    get := fun d m _ s => match d, m with
      | .got "__func__", .m f _ => (.ok f, s) | .got "__self__", .m _ o => (.ok o, s) | .got "__func__", .im f => (.ok f, s)
      | .got "__doc__", .m f _ => ga f (.s "__doc__") s | .got "__doc__", .im f => ga f (.s "__doc__") s
      | d, _ => (.ok d, s)
    getAttr := ga, optAttr := fun f n s => match ga f n s with | (.ok v, s) => (.ok (some v), s) | (.error e, s) => if attrErr e then (.ok none, s) else (.error e, s)
    repr := fun v s => match v with
      | .y k _ => (match pop "repr" [k] s with | (.ok (.s t), s) => (.ok t, s) | (.ok _, s) => (.ok "<y>", s) | (.error e, s) => (.error e, s))
      | .none => (.ok "None", s) | .i i => (.ok (toString i), s) | .r "int" => (.ok "<class 'int'>", s) | .c k => (.ok s!"<class {k}>", s) | _ => (.ok "?", s)
    eq := fun a b s =>
      let ask (a b : V) (s : MS) := match pop "eq" [enc a, enc b] s with | (.ok v, s) => (.ok (v == .b true), s) | (.error e, s) => (.error e, s)
      if a == b then (.ok true, s) else if isX a then ask a b s else if isX b then ask b a s else (.ok false, s)
    builtin := fun n s => if c.nobuiltin then (.error (.py "AttributeError" n), s) else (.ok (.got n), s)
    vectorcall := fun f l kw s => pop "call" [enc f, arr (l.map enc), arr (kw.map fun p => arr [p.1, enc p.2])] s
    call := fun f a kw s =>
      let l := match a with | .t l => l | _ => []
      let kw := match kw with | some (.t l) => l.map fun p => (match p with | .t [.s k, v] => arr [k, enc v] | _ => "?") | _ => []
      pop "call" [enc f, arr (l.map enc), arr kw] s }
def go (j : Json) : Except String Json := do
  let list {α : Type} (f : Json → Except String α) (j : Json) : Except String (List α) := do (← j.getArr?).toList.mapM f
  let get (k : String) : Except String Json := j.getObjVal? k
  let two {α β : Type} (f : Json → Except String α) (g : Json → Except String β) (j : Json) : Except String (α × β) := do match (← j.getArr?).toList with | [a, b] => return (← f a, ← g b) | _ => .error "pair"
  let attrs ← list (fun j => do match (← j.getArr?).toList with | [v, n, a] => return ((← dec v, ← n.getStr?), ← decA a) | _ => .error "attrs") (← get "attrs")
  let c : MC := ⟨attrs, ← list (·.getStr?) (← get "classes"), ← list (two (·.getStr?) (·.getStr?)) (← get "types"), ← list (two (·.getStr?) (·.getBool?)) (← get "table"), ← (← get "nobuiltin").getBool?⟩
  let N := env c
  let m ← dec (← get "m")
  let a ← decO (← get "a")
  let b ← decO (← get "b")
  let args ← list dec (← get "args")
  let kw ← list (two (·.getStr?) dec) (← get "kw")
  let v := a.getD .none
  let text (p : L X MS String) : L X MS V := do return .s (← p)
  let p : L X MS V ← match ← (← get "op").getStr? with
    | "Function" => pure (methodFunction_ N m) | "Self" => pure (methodSelf_ N m) | "call" => pure (methodCall_ N m args kw) | "New" => pure (methodNew_ N m a) | "reduce" => pure (reduce_ N m) | "doc" => pure (methodDoc_ N m)
    | "attr" => pure (methodAttr_ N m v) | "repr" => pure (text (methodRepr_ N m)) | "get" => pure (methodGet_ N m a b)
    | "INew" => pure (instNew_ N m) | "IFunction" => pure (instFunction_ N m) | "idoc" => pure (instDoc_ N m) | "iattr" => pure (instAttr_ N m v) | "icall" => pure (instCall_ N m (.t args) (if kw = [] then none else some (.t (kw.map fun p => .t [.s p.1, p.2]))))
    | "iget" => pure (instGet_ N m a b) | "irepr" => pure (text (instRepr_ N m)) | "inew" => pure (instNewImpl_ N m)
    | "cmp" => do
      let c ← match ← (← get "cmp").getStr? with | "lt" => pure Cmp.lt | "le" => pure .le | "eq" => pure .eq | "ne" => pure .ne | "gt" => pure .gt | "ge" => pure .ge | _ => .error "cmp"
      pure (instCompare_ N m v c)
    | _ => .error "op"
  let s : MS := { tape := ← list decA (← get "tape") }
  match p.run 5 s with
  | none => .error "steps"
  | some (r, s) =>
    let r := match r with
      | .ok v => enc v | .error (.new k t) => arr ["raise", k, t] | .error (.out (.py k t)) => arr ["raise", k, t]
      | .error (.out (.tape k n)) => arr ["raise", if k = "attr" then "AttributeError" else if k = "subattr" then "SubAttr" else "Boom", s!"#{n}"]
    return Json.mkObj [("ok", arr [r, .arr s.log])]
def handler : Handler := fun fn j => match fn with
  | "op" => some (go j)
  | _ => none
end PyLean.CoreLibs.Fnc.MethDiff

import PyLean.DiffCore
import PyLean.CoreLibs.Abq.Model

/-! Difftest of Abq, difftest/corelibs_abq.py: the answers of the stand-ins come in the order of the calls; an object is named by its label. A fact holds after so many answers. -/

namespace PyLean.CoreLibs.Abq.Diff
open Lean PyLean PyLean.Diff

structure Ans where
  obj : Option String
  num : Int
  exc : Option String
  counter : Nat
  type : Option String
  data : List (String × Data String)
structure R where
  log : List String
  rest : List Ans
  count : Nat
abbrev D := St String R

def opt (s : String) : Option String := if s = "NULL" then none else some s
def sh (o : Option String) : String := o.getD "NULL"
def showC : Cls → String | .typeError => "TypeError" | .runtimeError => "RuntimeError" | .assertionError => "AssertionError"
def showE : Option (Exc String) → String | none => "NULL" | some (.obj o) => o | some (.new c t) => showC c ++ ":" ++ t
def fields (s : D) : String :=
  " ".intercalate (toString s.counter :: sh s.dataType :: ["d0", "d1", "d2"].map fun i => let d := s.dataOf i; s!"{sh d.registry},{sh d.cache},{sh d.negative},{d.version}")
def ask (name : String) (args : List String) (s : D) : Option String × Int × D :=
  let log := s.rest.log ++ [s!"{name}({" ".intercalate args}) {showE s.exc} {fields s}"]
  match s.rest.rest with
  | [] => (none, -1, { s with rest := { s.rest with log := log } })
  | a :: l => (a.obj, a.num, ⟨a.exc.map .obj, a.counter, a.data, a.type, ⟨log, l, s.rest.count + 1⟩⟩)

def world (info : List (String × Nat)) (facts : List (String × String × Nat × String)) (items : List (String × List String)) : World String R :=
  let bit (k : Nat) (o : String) : Bool := ((info.lookup o).getD 0) / 2 ^ k % 2 = 1
  let fact (k o : String) (r : R) : String := (facts.foldl (fun v f => if f.1 = k && f.2.1 = o && f.2.2.1 ≤ r.count then some f.2.2.2 else v) none).getD ""
  let p (n : String) (a : List String) (s : D) : Option String × D := let r := ask n a s; (r.1, r.2.2)
  let n (w : String) (a : List String) (s : D) : Int × D := (ask w a s).2
  let g (w : String) (a : List String) (s : D) : Got String × D := let r := ask w a s; (if r.2.1 < 0 then .bad else match r.1 with | none => .missing | some o => .found o, r.2.2)
  let e (w : String) (o : String) (k : Nat) (s : D) : D := { s with rest := { s.rest with log := s.rest.log ++ [s!"{w}({o} {k})"] } }
  { ptrs := fun
      | .getAttr o k => p "getattr" [o, k] | .items o => p "items" [o] | .fast o => p "fast" [o, "items() returned non-iterable"]
      | .newSet o => p "newset" [sh o] | .newFrozen o => p "newfrozen" [sh o] | .ref o c => p "ref" [o, sh c] | .callback w => p "callback" [w]
      | .iter o => p "iter" [o] | .next o => p "next" [o] | .call o k a => p "call" [o, k, a] | .subclasses o => p "subclasses" [o] | .item l i => p "item" [l, toString i]
      | .alloc t => p "alloc" [t] | .pack a b c k => p "pack" [sh a, sh b, sh c, toString k] | .typeSpec m => p "typespec" [m] | .int k => p "int" [toString k] | .moduleDef => p "moduledef" []
    nums := fun
      | .contains s x => n "contains" [s, x] | .add s x => n "add" [s, x] | .discard s x => n "discard" [s, x] | .clear s => n "clear" [s] | .isAbstract o => n "isabstract" [o]
      | .isSubclass a b => n "issubclass" [a, b] | .isTrue o => n "istrue" [o] | .setAttr o k v => n "setattr" [o, k, v] | .asLong o => n "aslong" [o]
    looks := fun
      | .attr o (.inl k) => g "attr" [o, k] | .attr o (.inr k) => g "attr" [o, k] | .pop o => g "pop" [o] | .deref w => g "deref" [w]
    eff := fun
      | .flags o k => e "flags" o k | .flagsBelow o m k => e s!"flagsbelow {m}" o k
    moduleState := id
    isType := bit 0
    isTuple := bit 1
    isList := bit 2
    isExactInt := bit 3
    typeOf := fun o r => let t := fact "typeof" o r; if t = "" then "t0" else t
    size := fun o r => (fact "size" o r).toNat?.getD 0
    at_ := fun o i _ => let l := (items.lookup o).getD ["o0"]; (l[i % l.length]?).getD "o0"
    entries := fun o => (items.lookup o).getD []
    alive := fun o r => let t := fact "alive" o r; if t = "" then none else opt t
    isSubtype := fun a b r => fact "issubtype" a r = b
    collection := fun o r => (fact "collection" o r).toNat?.getD 0
    isTypeError := bit 4
    pyTrue := "True"
    pyFalse := "False"
    pyNone := "None"
    notImplemented := "NotImplemented" }

def handler : Handler := fun fn j => some do
  let arr (j : Json) := do pure (← j.getArr?).toList
  let get (k : String) := j.getObjVal? k
  let str (k : String) := do (← get k).getStr?
  let nat (j : Json) := do match (← j.getStr?).toNat? with | some n => pure n | none => throw "no number"
  let data (j : Json) := do
    let l ← (← arr j).mapM fun d => do let d ← d.getArr?; pure (⟨opt (← d[0]!.getStr?), opt (← d[1]!.getStr?), opt (← d[2]!.getStr?), ← nat d[3]!⟩ : Data String)
    pure (["d0", "d1", "d2"].zip l)
  let info ← (← arr (← get "info")).mapM fun p => do let p ← p.getArr?; pure (← p[0]!.getStr?, (← p[1]!.getInt?).toNat)
  let facts ← (← arr (← get "facts")).mapM fun p => do let p ← p.getArr?; pure (← p[0]!.getStr?, ← p[1]!.getStr?, (← p[2]!.getInt?).toNat, ← p[3]!.getStr?)
  let items ← (← arr (← get "items")).mapM fun p => do let p ← p.getArr?; pure (← p[0]!.getStr?, ← (← arr p[1]!).mapM (·.getStr?))
  let answers ← (← arr (← get "answers")).mapM fun a => do
    let a ← a.getArr?
    pure (⟨opt (← a[0]!.getStr?), ← a[1]!.getInt?, opt (← a[2]!.getStr?), ← nat a[3]!, opt (← a[4]!.getStr?), ← data a[5]!⟩ : Ans)
  let f ← (← get "fields").getArr?
  let s : D := ⟨(opt (← str "exc")).map .obj, ← nat f[0]!, ← data f[2]!, opt (← f[1]!.getStr?), ⟨[], answers, 0⟩⟩
  let W := world info facts items
  let a ← str "a"; let b ← str "b"; let i ← str "impl"
  let q : Field ← match ← (← get "field").getInt? with | 0 => pure .registry | 1 => pure .cache | _ => pure .negative
  let v ← nat (← get "v")
  let has := (← (← get "has").getInt?) ≠ 0
  let o (r : Option String × D) : String × D := (sh r.1, r.2)
  let n (r : Int × D) : String × D := (toString r.1, r.2)
  let never : String × D := ("never", s)
  let r ← match fn with
    | "state" => pure (if moduleState_ W a = "module" then "1" else "0", s)
    | "counter" => pure (toString (counter_ s), s)
    | "increment" => pure ("0", increment_ s)
    | "version" => pure (toString (version_ i s), s)
    | "setversion" => pure ("0", setVersion_ i v s)
    | "new" => pure (o (new_ W (fun _ => has) a s))
    | "impl" => pure (o (impl_ W a s))
    | "inset" => pure (n (inSet_ W i q a s))
    | "destroy" => pure (o (destroy_ W a b s))
    | "add" => pure (n (add_ W i q a s))
    | "resetregistry" => pure (o (resetRegistry_ W a s))
    | "resetcaches" => pure (o (resetCaches_ W a s))
    | "dump" => pure (o (dump_ W true a s))
    | "abstracts" => pure (((abstracts_ W 500 a s).map n).getD never)
    | "init" => pure (((init_ W 500 (fun _ => has) a s).map o).getD never)
    | "register" => pure (o (register_ W a b s))
    | "instancecheck" => pure (o (instancecheck_ W a b s))
    | "checkregistry" => pure (let r := checkRegistry_ W i a s; (s!"{r.1.1} {sh r.1.2}", r.2))
    | "subclasscheck" => pure (((subclasscheck_ W 500 a b s).map o).getD never)
    | "token" => pure (o (token_ W s))
    | "pyinit" => pure (o (pyInit_ W s))
    | "exec" => pure (n (exec_ W "module" s))
    | _ => throw s!"no function {fn}"
  let t := r.2
  pure (Json.mkObj [("ok", .arr (([r.1, showE t.exc, fields t] ++ t.rest.log).toArray.map .str))])
end PyLean.CoreLibs.Abq.Diff

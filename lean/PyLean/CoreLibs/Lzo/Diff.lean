import PyLean.DiffCore
import PyLean.UnicodeObj
import PyLean.CoreLibs.Lzo.Model

/-! Difftest of Lzo, difftest/corelibs_lzo.py. The answers of the stand-ins come in the order of the calls. An object is named by its label; "s" with numbers is a str, "z" with a number a lazy import. -/

namespace PyLean.CoreLibs.Lzo.Diff
open Lean PyLean PyLean.Diff
structure Ans where
  name : String
  obj : String
  num : Int
  exc : Option String
structure Out where
  log : List String
  rest : List Ans
  count : Nat
  replaced : Bool := false
structure Known where
  isModule : Bool := false
  exact : Bool := false
  dict : String := ""
  exception : Bool := false
  chained : Bool := false
  text : Option Str := none
  space : Space := .mapping
  file : Str := []
  func : Str := []
  first : Int := 0
abbrev D := St String Out
def opt (t : String) : Option String := if t = "NULL" then none else some t
def s' (x : Option String) : String := x.getD "NULL"
def text? (t : String) : Option Str := match t.toList with
  | ['s'] => some []
  | 's' :: c :: l => if c.isDigit then some (((String.ofList (c :: l)).splitOn ",").map fun x => x.toNat!) else none
  | _ => none
def hexed (t : Str) : String := "s" ++ ",".intercalate (t.map toString)
def attrOf (t : String) : Option (Attr String) := match text? t with
  | some x => some (.str x)
  | none => [("t0", 0), ("t1", 1), ("t2", 2), ("t3", 1), ("t4", 1)].lookup t |>.map fun n => .tuple t n
def showAttr : Option (Attr String) → String | none => "NULL" | some (.str t) => hexed t | some (.tuple o _) => o
def showZ (z : Lz String) : String := s!"z{z.id}"
def showO : Obj String → String | .str t => hexed t | .lazy z => showZ z | .other o => o
def wholeZ (act : Nat → Bool) : Lz String → String
  | .root i b n a c f => s!"({i} {b} {hexed n} {showAttr a} {s' c} {f} {if act i then 1 else 0})"
  | .proj i z a c f => s!"({i} NULL {wholeZ act z} {hexed a} {s' c} {f} {if act i then 1 else 0})"
def wholeO (s : D) : Option (Obj String) → String | none => "NULL" | some (.lazy z) => wholeZ s.active z | some o => showO o
def showFrom : From String → String | .none_ => "None" | .attr a => showAttr (some a) | .one t => "one:" ++ hexed t
def showCls : Cls → String | .typeError => "TypeError" | .attributeError => "AttributeError" | .importError => "ImportError"
def ask (name : String) (args : List String) (s : D) : Ans × D :=
  let (a, rest) : Ans × List Ans := match s.out.rest with | a :: l => (a, l) | [] => (⟨"no more answers", "NULL", 0, s.exc⟩, [])
  (a, { s with exc := a.exc, out := { s.out with log := s.out.log ++ [s!"{name}({" ".intercalate args}) {s' s.exc}"], rest := rest } })
def handler : Handler := fun fn j => some do
  let arr (j : Json) := do pure (← j.getArr?).toList
  let get (k : String) := j.getObjVal? k
  let answers ← (← arr (← get "answers")).mapM fun a => do let a ← a.getArr?; pure (⟨← a[0]!.getStr?, ← a[1]!.getStr?, ← a[2]!.getInt?, opt (← a[3]!.getStr?)⟩ : Ans)
  let infos : List (String × Known) ← (← arr (← get "infos")).mapM fun p => do
    let p ← p.getArr?
    let t (j : Json) : Option Str := j.getStr?.toOption.bind text?
    pure (← p[0]!.getStr?, { isModule := ← p[1]!.getBool?, exact := ← p[2]!.getBool?, dict := ← p[3]!.getStr?, exception := ← p[4]!.getBool?, chained := ← p[5]!.getBool?, text := t p[6]!, space := (match p[7]!.getStr? with | .ok "dict" => .dict | .ok "readOnly" => .readOnly | _ => .mapping), file := (t p[8]!).getD [], func := (t p[9]!).getD [], first := ← p[10]!.getInt? })
  let known (o : String) : Known := (infos.lookup o).getD {}
  let ofObj (o : Obj String) (f : Known → Bool) : Bool := match o with | .other o => f (known o) | _ => false
  let lazies : List (String × Lz String) ← (← arr (← get "lazy")).foldlM (fun l p => do
    let p ← p.getArr?
    let t (i : Nat) := p[i]!.getStr?
    let i := l.length
    let c := opt (← t 4)
    let f ← p[5]!.getInt?
    let src ← t 2
    let z : Lz String ← match l.lookup src, text? src, text? (← t 3) with
      | some z, _, some a => pure (.proj i z a c f)
      | none, some n, _ => pure (.root i (← t 1) n (attrOf (← t 3)) c f)
      | _, _, _ => throw "lazy"
    pure (l ++ [(← t 0, z)])) []
  let objOf (t : String) : Obj String := match lazies.lookup t, text? t with | some z, _ => .lazy z | _, some t => .str t | _, _ => .other t
  let env ← (← get "env").getArr?
  let modules := opt (← env[0]!.getStr?)
  let globals := opt (← env[1]!.getStr?)
  let standard ← env[2]!.getStr?
  let interp ← env[3]!.getStr?
  let offset ← env[5]!.getInt?
  let frame := (opt (← env[4]!.getStr?)).map fun c => (c, offset)
  let object (name : String) (args : List String) (s : D) : Option (Obj String) × D := let r := ask name args s; ((opt r.1.obj).map objOf, r.2)
  let number (name : String) (args : List String) (s : D) : Int × D := let r := ask name args s; (r.1.num, r.2)
  let truth (name : String) (args : List String) (s : D) : Bool × D := let r := ask name args s; (r.1.num ≠ 0, r.2)
  let look (name : String) (args : List String) (s : D) : Got (Obj String) × D := let r := ask name args s; (if r.1.num < 0 then .bad else match opt r.1.obj with | none => .missing | some o => .found (objOf o), r.2)
  let W : World String Out := {
    try_ := fun c s => match c with
      | .str t => truth "str" [hexed t] s
      | .find t => truth "find" [hexed t] s
      | .utf8 t => truth "utf8" [hexed t] s
      | .enter t => truth "enter" [hexed t] s
      | .newSet => truth "newset" [] s
      | .setAdd i => truth "setadd" [toString i] s
      | .discard i => truth "discard" [toString i] s
      | .tuple t => truth "tuple" [hexed t] s
      | .tail t => truth "tail" [hexed t] s
    call := fun c s => match c with
      | .generic z n => object "generic" [showZ z, showO n] s
      | .import_ f g n l => object "import" [showO f, g.getD "None", hexed n, showFrom l] s
      | .importFrom o n => object "importfrom" [showO o, hexed n] s
      | .importError m => object "importerror" [hexed m] s
    get := fun c s => match c with
      | .item d k => look "item" [d, hexed k] s
      | .dictItem d k => look "dictitem" [d, hexed k] s
      | .attr o k => look "attr" [showO o, hexed k] s
    num := fun c s => match c with
      | .isInitializing o => number "isinitializing" [(o.map showO).getD "NULL"] s
      | .contains d k => number "contains" [d, hexed k] s
      | .notesContain l t => number "notescontain" [showO l, hexed t] s
      | .clearSub n => number "clearsub" [hexed n] s
      | .discardLazy n => number "discardlazy" [hexed n] s
      | .replaceIf d k a b => number "replaceif" [d, hexed k, showO a, showO b] s
      | .setItem d k v => number "setitem" [d, hexed k, showO v] s
    eff := fun c s => match c with
      | .error c t => (ask "error" [showCls c, hexed t] s).2
      | .cycleError m n => (ask "cycle" [hexed m, hexed n] s).2
      | .note e t => (ask "note" [e, hexed t] s).2
      | .traceback a b l => (ask "traceback" [hexed a, hexed b, toString l] s).2
      | .setCause e c => (ask "setcause" [e, s' c] s).2
      | .leave => (ask "leave" [] s).2
    new := fun s => let r := ask "new" [] s; if r.1.num = 0 then (none, r.2) else (some r.2.out.count, { r.2 with out := { r.2.out with count := r.2.out.count + 1 } })
    repr := fun o s => let r := ask "repr" [showO o] s; ((opt r.1.obj).bind text?, r.2)
    reprStr := UnicodeObj.unicodeRepr
    isException := fun e => (known e).exception
    chained := fun e _ => (known e).chained
    isModule := fun o _ => ofObj o (·.isModule)
    isExactModule := fun o _ => ofObj o (·.exact)
    dict := fun o => match o with | .other o => "d:" ++ o | _ => "?"
    textOf := fun o => (known o).text
    modules := fun _ => modules
    interpBuiltins := fun _ => interp
    globals := fun _ => globals
    isDefault := fun o _ => showO o == standard
    space := fun d => (known d).space
    fileOf := fun c => (known c).file
    funcOf := fun c => (known c).func
    line := fun c i => (known c).first + 2 * i }
  let held : Option (List Nat) ← match ← get "held" with
    | .null => pure none
    | l => some <$> (← arr l).mapM fun x => x.getNat?
  let args ← (← get "args").getArr?
  let arg (i : Nat) : String := (args[i]!.getStr?).toOption.getD "NULL"
  let n ← (← get "n").getInt?
  let z ← match lazies.lookup (← (← get "z").getStr?) with | some z => pure z | none => throw "z"
  let s : D := ⟨opt (← (← get "exc").getStr?), held, fun _ => false, false, ⟨[], answers, lazies.length, false⟩⟩
  let strs (l : List String) : Except String Json := pure (Json.mkObj [("ok", .arr (l.toArray.map .str))])
  let t (i : Nat) : Str := (text? (arg i)).getD []
  let deep : Load String Out := fun _ s => (some (.other "too deep"), s)
  let load := load_ W deep 60
  if fn = "real" then
    let has ← (← get "has").getBool?
    let found ← (← get "known").getBool?
    let name ← match text? (← (← get "text").getStr?) with | some t => pure t | none => throw "text"
    let raise (e : String) (s : D) : D := { s with exc := some e }
    let V : World String Out := { W with
      try_ := fun _ s => (true, s)
      call := fun c s => match c with
        | .generic _ _ => if found then (some (.other "value"), s) else (none, s)
        | .import_ _ _ n l => let r := ask "import" [hexed n, showFrom l] s; ((opt r.1.obj).map objOf, r.2)
        | .importFrom (.other o) n => let r := ask "importfrom" [o, hexed n] s; ((opt r.1.obj).map objOf, r.2)
        | .importFrom _ n => (none, raise ("ImportError " ++ hexed (u "cannot import name " ++ UnicodeObj.unicodeRepr n ++ u " from '<unknown module name>' (unknown location)") ++ " ") s)
        | .importError _ => (none, s)
      get := fun c s => match c with | .item _ _ => (if has then .found (.other "hook") else .missing, s) | _ => (.missing, s)
      num := fun c s => match c with | .replaceIf .. => (1, { s with out := { s.out with replaced := true } }) | _ => (0, s)
      eff := fun c s => match c with
        | .error c t => raise (showCls c ++ " " ++ hexed t ++ " ") s
        | .cycleError m n => raise ("ImportCycleError " ++ hexed m ++ " " ++ hexed n) s
        | _ => s
      repr := fun o s => (match o with | .str t => some (UnicodeObj.unicodeRepr t) | _ => none, s)
      space := fun _ => .dict }
    let load := load_ V deep 60
    let strip (l : List String) : List String := l.map fun x => String.ofList (x.toList.reverse.dropWhile (· ≠ ')')).reverse
    let finish (r : Option (Obj String) × D) (out : String) (value : String) (more : List String) := strs ([out, (r.2.exc.getD value)] ++ more ++ strip r.2.out.log)
    match ← (← get "what").getStr? with
    | "repr" => let r := repr_ V z s; finish (none, r.2) ((r.1.map hexed).getD "NULL") "NULL" []
    | "getattro" => let r := getattro_ V z (.str name) s; finish r "NULL" (if r.1 = none then "NULL" else "value") []
    | "load" => let r := method_ load z none s; finish r ((r.1.map showO).getD "NULL") "NULL" []
    | _ => let r := reify_ V load z (u "x") "namespace" s; finish r ((r.1.map showO).getD "NULL") "NULL" [if r.2.out.replaced then "value" else "kept"]
  else
  let text (r : Option Str × D) : Option (String × String × D) := some ((r.1.map hexed).getD "NULL", "None", r.2)
  let obj (r : Option (Obj String) × D) : Option (String × String × D) := some (wholeO r.2 r.1, "None", r.2)
  let int (r : Int × D) : Option (String × String × D) := some ("NULL", toString r.1, r.2)
  let a0 := objOf (arg 0)
  let r : Option (String × String × D) ← match fn with
    | "new" => pure ((new_ W frame (opt (arg 0)) ((opt (arg 1)).map objOf) (if arg 2 = "NULL" ∨ arg 2 = "None" then .null else match attrOf (arg 2) with | some a => .attr a | none => .other (objOf (arg 2))) s).bind fun r => obj (r.1.map .lazy, r.2))
    | "loaded" => pure (obj (loaded_ W (t 0) (t 1) s))
    | "lazyfrom" => pure ((lazyFrom_ W frame z (t 0) s).bind obj)
    | "path" => pure (text (path_ W z s))
    | "name" => pure (text (name_ W z s))
    | "repr" => pure (text (repr_ W z s))
    | "getattro" => pure (obj (getattro_ W z a0 s))
    | "isresolving" => pure (int (isResolving_ z s, s))
    | "isactive" => let s := { s with active := fun i => decide (i = z.id ∧ n ≠ 0) }; pure (int (isActive_ z s, s))
    | "result" => pure (obj (result_ load ((opt (arg 0)).map objOf) s))
    | "replay" => pure (obj (replay_ W load a0 z s))
    | "cause" => pure (some ("NULL", "None", cause_ W z s))
    | "resolve" => pure (let r := resolve_ W load z (n ≠ 0) s; some (wholeO r.2 r.1.1, (r.1.2.map showO).getD "NULL", r.2))
    | "load" => pure (obj (load z s))
    | "method" => pure (obj (method_ load z (opt (arg 0)) s))
    | "child" => pure (obj (child_ W load z.builtins z.rootName z.code z.offset (t 0) s))
    | "replace" => pure (int (replace_ W z (t 0) (arg 1) (objOf (arg 2)) (objOf (arg 3)) s))
    | "reify" => pure (obj (reify_ W load z (t 0) (arg 1) s))
    | _ => throw s!"no function {fn}"
  match r with
  | none => strs ["outside"]
  | some (a, b, s) =>
    let set := match s.resolving with | none => "NULL" | some l => "[" ++ ", ".intercalate (((List.range (l.foldl max 0 + 1)).filter (· ∈ l)).map toString) ++ "]"
    strs (a :: b :: s' s.exc :: set :: (if s.hasSub then "1" else "0") :: (if s.active 0 then "True" else "False") :: s.out.log)
end PyLean.CoreLibs.Lzo.Diff

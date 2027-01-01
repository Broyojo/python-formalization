import PyLean.DiffCore
import PyLean.CoreLibs.Ime.Model

/-! Difftest of Ime, difftest/corelibs_ime.py -/

namespace PyLean.CoreLibs.Ime.Diff
open Lean PyLean PyLean.Diff
open PyLean.CoreLibs.Flp (T cs)
open PyLean.CoreLibs.Imf (Status)
abbrev D := St String (Array String)
/-- What the case says: the calls that fail (the name, which one, -1 for each, and the exception), the functions that give NULL without an exception, and the numbers -/
structure Told where
  fails : List (String × Int × String)
  absent : List String
  nums : List (String × Int)
def Told.call (t : Told) (name : String) (args : List String) (s : D) : Option String × D :=
  let text := s!"{name}({", ".intercalate args})"
  let n : Nat := (s.out.filter fun (x : String) => x.startsWith (name ++ "(")).size
  let s := { s with out := s.out.push (text ++ match s.exc with | some e => s!" with {e}" | none => "") }
  match t.fails.find? fun f => f.1 == name && (f.2.1 == -1 || f.2.1 == Int.ofNat n) with
  | some (_, _, e) => (none, { s with exc := some e })
  | none => (if t.absent.contains name then none else some text, s)
def Told.num (t : Told) (name : String) (args : List String) (s : D) : Int × D :=
  let n := s.exc
  match t.call name args { s with exc := none } with
  | (_, { exc := some e, out }) => (-1, ⟨some e, (out.pop).push (out.back! ++ match n with | some e => s!" with {e}" | none => "")⟩)
  | (_, { exc := none, out }) => ((t.nums.find? fun x => x.1 == name).elim 0 (·.2), ⟨n, (out.pop).push (out.back! ++ match n with | some e => s!" with {e}" | none => "")⟩)
def latin (b : Bytes) : String := String.ofList (b.map Char.ofNat)
def status (s : Status) : String := match s with | .okay => "okay" | .badName => "badName" | .notFound => "notFound" | .disabled => "disabled" | .excluded => "excluded" | .invalid => "invalid"
/-- Code objects with numbers: the constants of each have smaller ones, and what is no code object has a number from n on. -/
def codes (n : Nat) (table : Nat → List Nat) (text : Nat → List Nat) : Codes Nat where
  consts c := (table c).filter fun k => decide (k < c ∨ n ≤ k)
  isCode c := decide (c < n)
  text := text
  depth := id
  deeper c k h i := by
    have h := of_decide_eq_true (List.mem_filter.1 h).2
    have i := of_decide_eq_true i
    simp only [id]
    omega
def handler : Handler := fun fn j => some do
  let arr (j : Json) (k : String) := do pure (← (← j.getObjVal? k).getArr?).toList
  let nats (j : Json) := do (← j.getArr?).toList.mapM fun x => x.getNat?
  if fn = "magic" then return Json.mkObj [("ok", .arr #[toJson magicNumber_, toJson (latin magicTag_)])]
  if fn = "update" then
    let table ← (← arr j "consts").mapM nats
    let texts ← (← arr j "texts").mapM nats
    let n := table.length
    let C := codes n (fun c => table.getD c []) (fun o => texts.getD o [])
    -- The names have the numbers of the code objects, then comes the old one, then the new one.
    let names := if ← (← j.getObjVal? "compiled").getBool? then updateCompiled_ C (n - 1) (n + 1) id else update_ C (n - 1) n (n + 1) id
    return Json.mkObj [("ok", .arr ((List.range n).map fun c => toJson (names c == n + 1)).toArray)]
  let opt (k : String) := do match ← j.getObjVal? k with | .null => pure none | x => some <$> x.getStr?
  let text (k : String) := do match ← j.getObjVal? k with | .null => pure none | x => some <$> nats x
  let str (k : String) := do (← j.getObjVal? k).getStr?
  let fails ← (← arr j "fails").mapM fun x => do let a ← x.getArr?; pure (← a[0]!.getStr?, ← a[1]!.getInt?, ← a[2]!.getStr?)
  let nums ← (← arr j "nums").mapM fun x => do let a ← x.getArr?; pure (← a[0]!.getStr?, ← a[1]!.getInt?)
  let t : Told := ⟨fails, ← (← arr j "absent").mapM fun x => x.getStr?, nums⟩
  let st := String.ofList
  let repr ← str "repr"
  let refused ← str "refused"
  let status0 ← str "status"
  let info : Info String := ⟨← (← j.getObjVal? "package").getBool?, ← text "origname", "info"⟩
  let builtins ← opt "builtins"
  let W : World String String (Array String) := {
    nothing := "None", importlib := "importlib", interp := ← (← j.getObjVal? "interp").getBool?
    call := fun c => match c with
      | .str b => t.call "str" [latin b] | .intern b => t.call "intern" [latin b] | .decodeFs b => t.call "decodefs" [latin b] | .newList => t.call "newlist" []
      | .addModule n => t.call "addmodule" [n] | .lookup n => t.call "lookup" [n] | .getAttr o n => t.call "getattr" [o, latin n]
      | .methodOne o n a => t.call "methodone" [o, st n, a] | .methodObjs o n l => t.call "methodobjs" (o :: st n :: l) | .methodFormat o n f l => t.call "methodformat" (o :: latin n :: latin f :: l)
      | .eval c g l => t.call "eval" [c, g, l] | .unmarshal i => t.call "unmarshal" [i.rest]
    num := fun c => match c with
      | .contains d k => t.num "contains" [d, st k] | .setItem d k v => t.num "setitem" [d, st k, v.getD "NULL"] | .setItemString d k v => t.num "setitemstring" [d, latin k, v]
    eff := fun c s => match c with
      | .remove n => (t.num "remove" [n] s).2
      | .format _ x o => { (t.num "format" [st x, o] s).2 with exc := some s!"ImportError: {(st x).replace "%R" repr}" }
      | .frozenError x n => { (t.num "frozenerror" [status x, n] s).2 with exc := some refused }
    find := fun n s => (([Status.okay, .badName, .notFound, .disabled, .excluded, .invalid].find? fun x => status x == status0).getD .okay, info, (t.num "find" [n] s).2)
    dict := fun m => s!"dict({m})", builtins := fun _ => builtins, filename := fun _ _ => "co.filename" }
  let real ← (← j.getObjVal? "real").getBool?
  let s : D := ⟨← opt "pending", #[]⟩
  let done (r : String) (s : D) : Json :=
    let out := s.out.toList
    let out := if real = false then out else
      (out.filter fun x => x.startsWith "method" || x.startsWith "eval(").map (fun x => (x.splitOn " with ").headD x) ++ [if out.any (·.startsWith "remove(") then "removed" else "stays"] ++ (if r = "1" then out.filter (·.startsWith "setitemstring(") else [])
    Json.mkObj [("ok", .arr (([r, s.exc.getD "-"] ++ out).toArray.map .str))]
  let o (r : Option String × D) : Json := done (r.1.getD "NULL") r.2
  let e (r : Res String (Array String)) : Json := match r with | .val r s => done (r.getD "NULL") s | .fatal f x s => done (st f ++ ": " ++ st x) s
  let i (r : Int × D) : Json := done (toString r.1) r.2
  let x := (← text "text").getD []
  let (p, cp) := (← opt "p", ← opt "cp")
  let (path, cpath) := (← text "path", ← text "cpath")
  match fn with
    | "moduleDict" => return o (moduleDict_ W "name" s) | "exec" => return o (exec_ W "name" (p.getD "") "co" s) | "execObject" => return o (execObject_ W "name" "co" p cp s)
    | "execPaths" => return e (execPaths_ W x "co" path cpath s) | "execModule" => return e (execModule_ W x "co" s) | "execEx" => return e (execEx_ W x "co" path s)
    | "frozen" => return i (frozen_ W "name" s) | "frozenName" => return i (frozenName_ W x s)
    | "loader" => return o (loader_ W x s) | "externalLoader" => return o (externalLoader_ W x s) | "bless" => return o (bless_ W "name" s) | "moduleRepr" => return o (moduleRepr_ W "name" s)
    | _ => throw "?"
end PyLean.CoreLibs.Ime.Diff

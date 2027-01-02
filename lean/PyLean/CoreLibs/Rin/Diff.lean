import PyLean.CoreLibs.Rsc.Diff
import PyLean.CoreLibs.Rin.Model

/-! Difftest of Rin, difftest/corelibs_rin.py: as that of Rsc, with the calls that are new here. -/

namespace PyLean.CoreLibs.Rin.Diff
open Lean PyLean PyLean.Diff Rsc Rsc.Diff
def world (infos : Infos) (magic : Int) (builtin anon : String) (isstdin : Bool) (inspect : Int) : Rin.World String Out :=
  let data (o : String) : String := ((infos.lookup o).map (·.2.1)).getD ""
  let bits (o : String) : Nat := match infos.lookup o with | some i => i.2.2.toNat | none => 0
  let ptr (name : String) (args : List String) (s : D) : Option String × D := let r := Rsc.Diff.ask name args s; (opt r.1.obj, r.2)
  let num (name : String) (args : List String) (s : D) : Int × D := let r := Rsc.Diff.ask name args s; (r.1.num, r.2)
  let e' (e : Exc String) : String := showE (some e)
  { Rsc.Diff.world infos magic builtin anon with
    interactive := fun p n s => let r := num "isinteractive" [p, n] s; (r.1 ≠ 0, r.2)
    setSys := fun k v s => num "setsys" [hexed k, s' v] s
    encodingOf := fun o s => let r := Rsc.Diff.ask "encoding" [o] s; (if r.1.num < 0 then .bad else match opt r.1.obj with | none => .missing | some o => .found o, r.2)
    strOf := fun o s => ptr "str" [o] s
    parse := fun p n e p1 p2 fl a s =>
      if s.out.rest.isEmpty then (.null 11, s) else
      let r := Rsc.Diff.ask "parsei" [p, n, (e.map bytes).getD "NULL", bytes p1, bytes p2, b2 fl, a] s
      (match opt r.1.obj with | some m => .tree m (data m) | none => .null r.1.num, r.2)
    splitlines := fun o s => let r := ptr "splitlines" [o] s; (r.1.map fun t => (t.splitOn "|").drop 1, r.2)
    linenoOf := fun e s => ptr "lineno" [e' e] s
    asInt := fun o s => num "asint" [o] s
    setText := fun e l s => (num "settext" [e' e, l] s).2
    isStdin := fun _ => isstdin
    isNone := fun o => o = "None"
    pyNone := "None"
    isSyntaxError := fun o => bits o % 2 = 1
    isMemoryError := fun o => bits o / 2 % 2 = 1
    isSystemExit := fun o => bits o / 4 % 2 = 1
    inspect := fun _ => inspect
    typeName := fun o => (nums 's' (data o)).getD [] }
def handler : Handler := fun fn j => some do
  let arr (j : Json) := do pure (← j.getArr?).toList
  let get (k : String) := j.getObjVal? k
  let str (k : String) := do (← get k).getStr?
  let int (k : String) := do (← get k).getInt?
  let infos ← (← arr (← get "infos")).mapM fun p => do let p ← p.getArr?; pure (← p[0]!.getStr?, ← p[1]!.getStr?, ← p[2]!.getStr?, ← p[3]!.getInt?)
  let W := world infos (← int "magic") (← str "builtins") (← str "anon") ((← int "isstdin") ≠ 0) (← int "inspect")
  let p ← str "fp"; let n ← str "name"; let c ← int "closeit"; let fl := (← int "fl") ≠ 0
  let answers ← (← arr (← get "answers")).mapM fun a => do let a ← a.getArr?; pure (⟨← a[0]!.getStr?, ← a[1]!.getInt?, opt (← a[2]!.getStr?), (← a[3]!.getInt?).toNat, ← a[4]!.getInt?⟩ : Ans)
  let s : D := ⟨(opt (← str "exc")).map .obj, (← int "flags").toNat, ← int "count", { log := [], rest := answers }⟩
  let out {A : Type} (f : A → String) (r : Res A × D) : List String × D := (match r.1 with | .gives a => [f a, "returns"] | .ends => ["NULL", "ends"] | .crash => ["NULL", "crashes"], r.2)
  let i := out (fun n : Int => toString n)
  let o := out s'
  let never : List String × D := (["NULL", "never"], s)
  let r ← match fn with
    | "parseone" => pure (let r := parseOne_ W p n fl "arena" s; ([toString r.1.1 ++ (match r.1.2 with | some (m, x) => s!" {m} {x}" | none => ""), "returns"], r.2))
    | "one" => pure (i (one_ W p n fl s))
    | "oneobject" => pure (i (oneObject_ W p n fl s))
    | "oneflags" => pure (i (oneFlags_ W p n fl s))
    | "loop" => pure (((loop_ W p n fl s).map o).getD never)
    | "loopflags" => pure (((loopFlags_ W p n fl s).map i).getD never)
    | "any" => pure (((any_ W p (opt n) c fl s).map o).getD never)
    | "anyex" => pure (((anyEx_ W p (opt n) c fl s).map i).getD never)
    | "anyfile" => pure (((anyFile_ W p (opt n) s).map i).getD never)
    | "anyclose" => pure (((anyClose_ W p (opt n) c s).map i).getD never)
    | "anyflags" => pure (((anyFlags_ W p (opt n) fl s).map i).getD never)
    | "oneshort" => pure (i (oneShort_ W p n s))
    | "loopshort" => pure (((loopShort_ W p n s).map i).getD never)
    | _ => throw s!"no function {fn}"
  let t := r.2
  pure (Json.mkObj [("ok", .arr ((r.1 ++ [showE t.exc, toString t.flags, toString t.count] ++ t.out.log).toArray.map .str))])
end PyLean.CoreLibs.Rin.Diff

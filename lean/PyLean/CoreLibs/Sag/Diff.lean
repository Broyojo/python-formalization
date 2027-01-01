import PyLean.CoreLibs.Sqa.Told
import PyLean.CoreLibs.Sag.Model

/-! Difftest of Sag, difftest/corelibs_sag.py -/

namespace PyLean.CoreLibs.Sag.Diff
open Lean PyLean PyLean.Diff
open PyLean.CoreLibs.Flp (T cs)
open PyLean.CoreLibs.Sqa (Told told)
abbrev A := Array String
abbrev D := St String A
def text (t : Wide) : String := String.ofList (t.map Char.ofNat)
def num (t : Told) (name : String) (args : List String) (s : D) : Int × D := match t.call name args s.exc s.out with
  | (_, some e, out) => (-1, { s with exc := some e, out })
  | (_, none, out) => (t.num name, { s with out })
def obj (t : Told) (name : String) (args : List String) (s : D) : Option String × D := match t.call name args s.exc s.out with
  | (_, some e, out) => (none, { s with exc := some e, out })
  | (x, none, out) => (some x, { s with out })
/-- A call without an exception: whether it works -/
def works (t : Told) (name : String) (args : List String) (s : A) : Bool × A := let r := t.call name args none s; (r.2.1.isNone, r.2.2)
def handler : Handler := fun fn j => some do
  let int (k : String) := do (← j.getObjVal? k).getInt?
  let opt (k : String) := do match ← j.getObjVal? k with | .null => pure none | x => some <$> x.getStr?
  let wide (j : Json) : Except String Wide := do (← (← j.getArr?).toList.mapM fun x => x.getNat?) |> pure
  let list (k : String) : Except String (Option (List Wide)) := do match ← j.getObjVal? k with | .null => pure none | x => some <$> (← x.getArr?).toList.mapM wide
  let t ← told j
  let dict ← (← j.getObjVal? "dict").getBool?
  let isolated ← int "isolated"
  let noSys (s : D) : Int × D := (-1, { s with exc := some "RuntimeError: no sys module" })
  let W : World String String A := {
    runtime := fun s => (works t "runtime" [] s).2
    calloc := works t "calloc" []
    wcsdup := fun v => works t "wcsdup" [text v]
    freeValue := fun v s => (works t "free" [text v] s).2
    freeNode := fun s => (works t "free" ["an entry"] s).2
    append := fun to v s => let r := works t "append" [if to = .options then "options" else "xoptions", text v] s; (if r.1 then none else some "told: no", r.2)
    newList := fun n => obj t "newlist" [toString n]
    str := fun v => obj t "wstr" [text v]
    setItem := fun o i v s => (num t "setitem" [o, toString i, v] s).2
    setObject := fun k v s => if dict then num t "setkey" ["D", String.ofList k, v] s else noSys s
    setObjectStr := fun k v s => match obj t "intern" [String.ofList k] s with
      | (none, s) => (-1, s)
      | (some k, s) => if dict then num t "setkey" ["D", k, v] s else noSys s
    path0 := fun l s => match obj t "path0" [s!"[{"|".intercalate (l.map text)}]"] s with
      | (none, s) => (-1, none, s)
      | (some o, s) => (t.num "path0", if t.num "path0" = 0 then none else some o, s)
    getAttr := fun k s => if dict then (match obj t "getref" ["D", String.ofList k] s with
      | (none, s) => (-1, none, s)
      | (some o, s) => (t.num "getref", if t.num "getref" = 0 then none else some o, s)) else (0, none, s)
    insert := fun l i v => num t "insert" [l, toString i, v]
    isolated := fun _ => isolated }
  let s : D := ⟨← opt "pending", #[]⟩
  let entries := (← list "entries").getD []
  let kept : Kept := ⟨entries, (← list "other").getD []⟩
  let v ← wide (← j.getObjVal? "text")
  let n ← int "number"
  let argv := (← list "argv").map fun (l : List Wide) i => l.getD i []
  let texts (l : List Wide) : String := "|".intercalate (l.map text)
  let done (l : List String) (s : A) : Json := Json.mkObj [("ok", .arr ((l ++ s.toList).toArray.map .str))]
  let object (r : Option String × D) : Json := done [r.1.getD "NULL", r.2.exc.getD "-"] r.2.out
  let end_ (r : End String A) : Json := match r with
    | .done s => done ["returns", s.exc.getD "-"] s.out
    | .fatal f t s => done [String.ofList (f ++ cs ": " ++ t), s.exc.getD "-"] s.out
  match fn with
    | "alloc" => let r := alloc_ W v s.out; return done [r.1.elim "NULL" text] r.2
    | "append" => let r := append_ W entries v s.out; return done [toString r.1, texts r.2.1] r.2.2
    | "clear" => let r := clear_ W entries s.out; return done [texts r.1] r.2
    | "readWarn" => let r := readWarn_ W kept s.out; return done [r.1.getD "OK", texts r.2.1.warn, texts r.2.1.xopt] r.2.2
    | "readX" => let r := readX_ W kept s.out; return done [r.1.getD "OK", texts r.2.1.warn, texts r.2.1.xopt] r.2.2
    | "makepath" => return object (makepath_ W v n.toNat s)
    | "setPath" => return end_ (setPath_ W v s)
    | "makeArgv" => return object (makeArgv_ W n (argv.getD fun _ => []) s)
    | "setArgvEx" => return end_ (setArgvEx_ W n argv (← int "update") s)
    | "setArgv" => return end_ (setArgv_ W n argv s)
    | _ => throw "?"
end PyLean.CoreLibs.Sag.Diff

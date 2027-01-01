import PyLean.CoreLibs.Sqa.Told
import PyLean.CoreLibs.Imf.Model

/-! Difftest of Imf, difftest/corelibs_imf.py -/

namespace PyLean.CoreLibs.Imf.Diff
open Lean PyLean PyLean.Diff
open PyLean.CoreLibs.Flp (T cs)
open PyLean.CoreLibs.Sqa (Told told)
abbrev D := St String (Array String)
def obj (t : Told) (name : String) (args : List String) (s : D) : Option String × D := match t.call name args s.exc s.out with
  | (_, some e, out) => (none, { s with exc := some e, out })
  | (x, none, out) => (some x, { s with out })
def handler : Handler := fun fn j => some do
  let nul (o : Option String) : String := o.getD "NULL"
  let str (k : String) := do (← j.getObjVal? k).getStr?
  let int (k : String) := do (← j.getObjVal? k).getInt?
  let arr (k : String) := do pure (← (← j.getObjVal? k).getArr?).toList
  let bytes (x : Json) : Except String (Option (List Nat)) := match x with | .null => pure none | x => do some <$> (← x.getArr?).toList.mapM fun x => x.getNat?
  let text (x : Json) : Except String (Option T) := match x with | .null => pure none | x => do pure (some (← x.getStr?).toList)
  let entry (x : Json) : Except String Entry := do
    let a ← x.getArr?
    return ⟨(← a[0]!.getStr?).toList, ← bytes a[1]!, ← a[2]!.getInt?, (← a[3]!.getInt?) ≠ 0⟩
  let t ← told j
  let has ← (← arr "has").mapM fun x => x.getInt?
  let custom ← match ← j.getObjVal? "custom" with | .null => pure none | x => do some <$> (← x.getArr?).toList.mapM entry
  let aliases ← (← arr "aliases").mapM fun x => do let a ← x.getArr?; pure ((← a[0]!.getStr?).toList, ← text a[1]!)
  let inits ← (← arr "inits").mapM fun x => do let a ← x.getArr?; pure ((← a[0]!.getStr?).toList, ← a[1]!.getBool?)
  let utf8 ← text (← j.getObjVal? "utf8")
  let raw ← bytes (← j.getObjVal? "raw")
  let st := String.ofList
  let note (name : String) (args : List String) (s : D) : D := { s with out := (t.call name args s.exc s.out).2.2 }
  let part (d : Option (List Nat)) (n : Int) : String := toString ((d.getD []).take n.toNat)
  let W : World String (Array String) := {
    nothing := "None", true_ := "True", false_ := "False"
    call := fun c => match c with
      | .str x => obj t "str" [st x] | .newList => obj t "newlist" [] | .long n => obj t "long" [toString n] | .format f o => obj t "format" [st f, nul o]
      | .read d n => obj t "read" [part d n, toString n] | .view d n f => obj t "view" [part d n, toString n, toString f] | .pack a b c => obj t "pack" ["3", a, b, c]
    num := fun c s => match c with
      | .append l o => match obj t "append" [l, o] s with | (none, s) => (-1, s) | (_, s) => (0, s)
      | .contains l o =>
        let n := (s.out.filter fun (x : String) => x.startsWith "contains(").size
        match obj t "contains" [l, o] s with | (none, s) => (-1, s) | (_, s) => (has.getD (n % has.length) 0, s)
    eff := fun c s => match c with
      | .importError m n p => { note "importerror" [nul m, nul n, nul p] s with exc := some "ImportError: import" } | .typeError f o => { note "typeerror" [st f, nul o] s with exc := some "TypeError: type" }
      | .badArgument f a e o => { note "badargument" [st f, st a, st e, o] s with exc := some "TypeError: bad" } | .release => note "release" [] s
    utf8 := fun _ s => match utf8 with | some x => (some x, s) | none => (none, { s with exc := some "UnicodeEncodeError" })
    getBuffer := fun o s => match obj t "getbuffer" [o, "0"] s with | (none, s) => (none, s) | (_, s) => (raw, s)
    isBuffer := fun o => o = "data" && raw.isSome, isCode := fun _ => t.num "code?" = 1, equals := fun _ n => utf8 = some n, config := ← int "config"
    boot := ← (← arr "boot").mapM entry, stdlib := ← (← arr "stdlib").mapM entry, tests := ← (← arr "tests").mapM entry, custom, aliases, inittab := inits }
  let s : D := ⟨← (match ← j.getObjVal? "pending" with | .null => pure none | x => some <$> x.getStr?), ← int "override", #[]⟩
  let name ← str "name"
  let data ← str "data"
  let x := (← str "text").toList
  let n ← int "number"
  let done (r : String) (s : D) : Json := Json.mkObj [("ok", .arr (([r, s.exc.getD "-"] ++ s.out.toList).toArray.map .str))]
  let o (r : Option String × D) : Json := done (nul r.1) r.2
  let bit (b : Bool) : String := if b then "1" else "0"
  let orig (x : Option T) : String := (x.map st).getD "None"
  let find (k : Int) : Json :=
    let r := find_ W (if name = "NULL" then none else some name) (if k = 0 then none else some { size := 77 }) s
    let code := match r.1 with | .okay => "0" | .badName => "1" | .notFound => "2" | .disabled => "3" | .excluded => "4" | .invalid => "5"
    done (match r.2.1 with
      | none => s!"[{code}]"
      | some i => s!"[{code}, [{nul i.nameobj}, {if i.data.isNone then "None" else part i.data i.size}, {i.size}, {bit i.isPackage}, {bit i.isAlias}, {orig i.origname}]]") r.2.2
  let status : Status := match n with | 0 => .okay | 1 => .badName | 2 => .notFound | 3 => .disabled | 4 => .excluded | _ => .invalid
  let tables := [W.boot, W.stdlib, W.tests, custom.getD []]
  match fn with
    | "resolve" => let r := resolve_ x aliases (if n = 0 then none else some (some (cs "before"))); return done s!"[{bit r.1}, {match r.2 with | none => "before" | some a => orig a}]" s
    | "useFrozen" => return done (bit (useFrozen_ W s)) s | "names" => return o (names_ W s) | "setError" => return done "NULL" (setError_ W status (if name = "NULL" then none else some name) s)
    | "lookUp" => match lookUp_ W x s with
      | none => return done "NULL" s
      | some p =>
        -- the place of the entry: the first table in the order of the search, and the first entry with this name
        let order := if useFrozen_ W s then [0, 3, 1, 2] else [0, 3]
        let i := (order.find? fun i => (tables.getD i []).any fun q => q.name = x).getD 9
        let k := (tables.getD i []).findIdx fun q => q.name = x
        return done (if (tables.getD i [])[k]? = some p then s!"[{i}, {k}]" else "?") s
    | "find" => return find n
    | "unmarshal" => return o (unmarshal_ W { nameobj := if name = "NULL" then none else some name, data := raw, size := (raw.getD []).length } s)
    | "isBuiltin" => return done (toString (isBuiltin_ W name inits)) s
    | "findFrozen" => return o (findFrozen_ W name n s) | "getObject" => return o (getObject_ W name data s) | "isPackage" => return o (isPackage_ W name s) | "isBuiltinObj" => return o (isBuiltinObj_ W name s)
    | "isFrozen" => return o (isFrozen_ W name s) | "namesObj" => return o (namesObj_ W s)
    | _ => throw "?"
end PyLean.CoreLibs.Imf.Diff

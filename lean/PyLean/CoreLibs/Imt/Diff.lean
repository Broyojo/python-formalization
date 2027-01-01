import PyLean.DiffCore
import PyLean.CoreLibs.Imt.Model

/-! Difftest of Imt, difftest/corelibs_imt.py -/

namespace PyLean.CoreLibs.Imt.Diff
open Lean PyLean PyLean.Diff
open PyLean.CoreLibs.Flp (T cs)
/-- Places: 0 is the table of config.c, 1 the one of an extension before, 2 a new one, 3 INITTAB -/
structure Out where
  calls : List String
  exc : Option String
  strs : Int
  appends : Int
def handler : Handler := fun fn j => some do
  let entry (x : Json) : Except String (Entry Nat) := do
    let a ← x.getArr?
    let n ← a[0]!.getNat?
    let f ← a[1]!.getNat?
    pure ⟨n, if f = 0 then none else some f⟩
  let table (k : String) := do (← (← j.getObjVal? k).getArr?).toList.mapM entry
  let opt (k : String) := do match ← j.getObjVal? k with | .null => pure none | _ => some <$> table k
  let base ← table "base"
  let more ← opt "more"
  let internal ← opt "internal"
  let new ← table "new"
  let chars (x : Json) : Except String Bytes := do (← x.getArr?).toList.mapM fun x => x.getNat?
  let name ← match ← j.getObjVal? "name" with | .null => pure none | x => some <$> x.getNat?
  let look ← chars (← j.getObjVal? "look")
  let texts ← (← (← j.getObjVal? "texts").getArr?).toList.mapM chars
  let init ← (← j.getObjVal? "init").getNat?
  let fails ← (← (← j.getObjVal? "fails").getArr?).toList.mapM fun x => x.getInt?
  let place (p : Option Nat) : String := match p with | none => "NULL" | some 3 => "internal" | some _ => "copy"
  let memory := fails.getD 0 0 == 0
  let W : World Nat Nat Out Bytes := {
    realloc := fun p n s => (if memory then some 2 else none, { s with calls := s.calls ++ [s!"realloc({place p}, {n})"] })
    malloc := fun n s => (if memory then some 3 else none, { s with calls := s.calls ++ [s!"malloc(NULL, {n})"] })
    free := fun p s => { s with calls := s.calls ++ [s!"free({place p})"] }
    newList := fun s => if fails.getD 1 0 == 0 then (true, s) else (false, { s with exc := some "MemoryError: new" })
    str := fun b s => if s.strs == 0 then (none, { s with exc := some "MemoryError: str" }) else (some b, { s with strs := s.strs - 1 })
    append := fun _ s => if s.appends == 0 then (false, { s with exc := some "MemoryError: append" }) else (true, { s with appends := s.appends - 1 }) }
  let s : St Nat Nat Out := ⟨if more.isSome then 1 else 0, if more.isSome then some 1 else none, if internal.isSome then some 3 else none,
    fun p => if p = 0 then base else if p = 1 then base ++ more.getD [] else if p = 3 then internal.getD [] else [], fun a => texts.getD a [], ⟨[], none, fails.getD 2 (-1), fails.getD 3 (-1)⟩⟩
  let tab (l : List (Entry Nat)) : Json := .arr (l.map fun e => .arr #[toJson e.name, toJson (e.init.getD 0)]).toArray
  let out (r : Json) (s : St Nat Nat Out) : Json := Json.mkObj [("ok", .arr #[r, .str (s.out.exc.getD "-"), tab (s.mem s.inittab), toJson (match s.copy with | none => 0 | some c => if c = s.inittab then 1 else 2),
    (match s.internal with | none => .null | some p => tab (s.mem p)), .arr (s.out.calls.map .str).toArray])]
  let res (r : Res Int Nat Nat Out) : Json := match r with | .val a s => out (toJson a) s | .fatal f t s => out (.str (String.ofList (f ++ ": ".toList ++ t))) s
  match fn with
    | "lookup" => return out (match lookup_ s.text look (internal.getD []) with | none => .null | some n => toJson n) s
    | "extend" => return res (extend_ W new s)
    | "append" => return res (append_ W name (if init = 0 then none else some init) s)
    | "init" => let r := init_ W s; return out (toJson r.1) r.2
    | "fini" => return out .null (fini_ W s)
    | "names" => let r := getNames_ W s.text (internal.getD []) s.out; return out (match r.1 with | none => .null | some l => .arr (l.map fun b => .arr (b.map toJson).toArray).toArray) { s with out := r.2 }
    | _ => throw "?"
end PyLean.CoreLibs.Imt.Diff

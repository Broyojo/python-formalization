import PyLean.DiffCore
import PyLean.CoreLibs.Functools.CReprEff

/-! Handler for `"mod": "corelibs", "fn": "functools.reprC"`: the repr of a C partial object whose keys, values and arguments run code. See `difftest/partial_repr_diff.py`.
The world has the table of the dictionary: its entries, with holes, and how many more go into it before it is made anew (`Objects/dictobject.c:581-628, 1862-1909`). -/

namespace PyLean.CoreLibs.Functools.CReprEff.Diff

open Lean PyLean.Diff PyLean.CoreLibs.Functools.CReprEff

structure Wo where
  log : List String
  table : List (Option (String × String))
  usable : Nat
  acts : List Json
  on : Bool
  changed : Bool

/-- `insertion_resize`: the smallest table of at least three times the items -/
def size (n : Nat) : Nat := if n ≤ 8 then 8 else if n ≤ 16 then 16 else if n ≤ 32 then 32 else if n ≤ 64 then 64 else 128
def setItem (k v : String) (w : Wo) : Wo :=
  if w.table.any (fun e => (e.map (·.1)) = some k) then { w with table := w.table.map fun e => match e with | some (k', v') => some (k', if k' = k then v else v') | none => none }
  else
    let w := if w.usable = 0 then let t := w.table.filter (·.isSome); { w with table := t, usable := size (t.length * 3) * 2 / 3 - t.length } else w
    { w with table := w.table ++ [some (k, v)], usable := w.usable - 1 }
def delItem (k : String) (w : Wo) : Wo := { w with table := w.table.map fun e => if (e.map (·.1)) = some k then none else e }

/-- An object whose tag begins with = has the rest as its text and runs no code. -/
def convert (rec : Wo → String × Wo) (o : String) (w : Wo) : Except String String × Wo :=
  if o.startsWith "=" then (.ok (o.drop 1).toString, w) else
    let w := { w with log := w.log ++ [o] }
    match w.acts with
    | [] => (.ok o, w)
    | a :: l =>
      let w := { w with acts := l }
      match a with
      | .arr #[.str "raise"] => (.error o, w)
      | .arr #[.str "rec"] => let r := rec w; (.ok (o ++ r.1), r.2)
      | .arr #[.str "del", .str k] => (.ok o, delItem k w)
      | .arr #[.str "set", .str k, .str v] => (.ok o, setItem k v w)
      | .arr #[.str "state"] => (.ok o, { w with changed := true })
      | _ => (.ok o, w)
def reprCase (j : Json) : Except String Json := do
  let strs := fun k => do (← (← j.getObjVal? k).getArr?).toList.mapM (·.getStr?)
  let args ← strs "args"
  let items ← (← (← j.getObjVal? "kw").getArr?).toList.mapM fun p => do return (← (← p.getArrVal? 0).getStr?, ← (← p.getArrVal? 1).getStr?)
  let mod := (j.getObjValD "module").getStr?.toOption
  let env := fun (rec : Wo → String × Wo) => ({
    enter := fun w => if w.on then (.ok true, w) else (.ok false, { w with on := true })
    leave := fun w => { w with on := false }
    fn := fun w => if w.changed then "=g" else "f"
    args := fun w => if w.changed then [] else args
    kw := (·.changed)
    next := fun d i w => if d then none else match (w.table.drop i).findIdx? (·.isSome) with
      | none => none
      | some n => (w.table[i + n]?.join).map fun p => (p.1, p.2, i + n + 1)
    str := convert rec, repr := convert rec
    mod := fun w => (match mod with | some m => .ok m | none => .error "__module__", w)
    qual := fun w => (.ok "P", w) } : Env Wo String String Bool)
  let start : Wo := items.foldl (fun w p => setItem p.1 p.2 w) ⟨[], [], 5, ← (← j.getObjVal? "acts").getArr? >>= (pure ·.toList), false, false⟩
  let inner := fun w => match partialRepr (env fun w => ("", w)) 1 w with | some (.ok s, w) => (s, w) | some (.error e, w) => (e, w) | none => ("fuel", w)
  match partialRepr (env inner) 1000 start with
  | none => throw "fuel"
  | some (r, w) => return Json.mkObj [("ok", Json.arr #[toJson w.log, match r with | .ok s => toJson s | .error e => Json.arr #[toJson e], toJson w.on])]

end PyLean.CoreLibs.Functools.CReprEff.Diff

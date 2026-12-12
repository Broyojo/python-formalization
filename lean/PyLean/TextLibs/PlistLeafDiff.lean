import PyLean.TextLibs.PlistDiffBase
import PyLean.TextLibs.PlistLeaf

/-! Difftest cases for the leaf functions (`plx_leaf_case` in `difftest/textlibs_diff.py`):
`plist.uid`, `plist.b64e`, `plist.b64d`, `plist.esc`, `plist.dfs`, `plist.dts`, `plist.dict`. -/

namespace PyLean.TextLibs.Plist

open Lean PyLean PyLean.Diff

def natsJ' (j : Json) : Except String (List Nat) := do (← j.getArr?).toList.mapM Json.getNat?

/-- An exception given as `[class, message]`, with the message `str()` gives. -/
def excJ (j : Json) : Except String PyExc := do
  let a ← j.getArr?
  let cls ← (a.getD 0 Json.null).getStr?
  let msg ← (a.getD 1 Json.null).getStr?
  return match cls with
    | "ValueError" => .valueError msg
    | "TypeError" => .typeError msg
    | "KeyError" => .keyError ("'" ++ msg ++ "'")
    | c => .named c msg

def resJ {α : Type} (dec : Json → Except String α) (j : Json) : Except String (Py α) := do
  match j.getObjVal? "exc" with
  | .ok e => return .error (← excJ e)
  | .error _ => return .ok (← dec (← field j "ok"))

/-- `hex(i)` read back. -/
def unhex (s : String) : Except String Int := do
  let cs := s.toList
  let (neg, t) := if cs.head? = some '-' then (true, cs.drop 3) else (false, cs.drop 2)
  let v ← t.foldlM (fun (acc : Nat) c =>
    if '0' ≤ c ∧ c ≤ '9' then pure (acc * 16 + (c.toNat - 48))
    else if 'a' ≤ c ∧ c ≤ 'f' then pure (acc * 16 + (c.toNat - 87))
    else throw s!"bad hex {s}") 0
  return if neg then -(v : Int) else v

def udataJ (j : Json) : Except String UData := do
  if let .ok v := j.getObjVal? "i" then return .int (← unhex (← v.getStr?))
  if let .ok v := j.getObjVal? "b" then return .bool (← v.getBool?)
  return .obj (← getNat j "o")

def udataEnc : UData → Json
  | .int v => Json.mkObj [("i", toJson (hexInt v))]
  | .bool b => Json.mkObj [("b", toJson b)]
  | .obj o => Json.mkObj [("o", toJson o)]

structure PoolSpec where
  repr : Py String
  hash : Py Int
  eq : Py UData

def poolJ (j : Json) : Except String (List PoolSpec) := do
  (← j.getArr?).toList.mapM fun c => do
    return ⟨← resJ Json.getStr? (← field c "r"), ← resJ Json.getInt? (← field c "h"),
      ← resJ udataJ (← field c "e")⟩

def envOf (pool : List PoolSpec) : UEnv where
  repr o := (pool.getD o ⟨.error .modelFuel, .error .modelFuel, .error .modelFuel⟩).repr
  hash o := (pool.getD o ⟨.error .modelFuel, .error .modelFuel, .error .modelFuel⟩).hash
  eq a b :=
    let pick (o : Nat) := (pool.getD o ⟨.error .modelFuel, .error .modelFuel, .error .modelFuel⟩).eq
    match a, b with
    | .obj o, _ => pick o
    | _, .obj o => pick o
    | _, _ => .error .modelFuel

def b64ArgJ (j : Json) : Except String Binascii.Data := do
  if let .ok v := j.getObjVal? "y" then return .bytes (← natsJ' v)
  if let .ok v := j.getObjVal? "s" then return .str (← natsJ' v)
  return .notBuffer (← getStr j "x")

def runLeaf (fn : String) (j : Json) : Except String Json := do
  match fn with
  | "plist.uid" =>
    let E := envOf (← poolJ (← field j "pool"))
    let d ← udataJ (← field j "d")
    let cls ← getStr j "cls"
    match ← getStr j "op" with
    | "init" => return encPy udataEnc (uidInit d)
    | "repr" => return encPy toJson (uidRepr E cls d)
    | "hash" => return encPy toJson (uidHash E d)
    | "eq" =>
      let other ← match ← field j "other" with
        | .null => pure UOther.notUid
        | o => do pure (UOther.uid (← udataJ o))
      return encPy (fun r => match r with | none => toJson "NI" | some x => udataEnc x) (uidEqM E d other)
    | _ =>
      let (c, args) := uidReduce cls d
      return encPy (fun (p : String × UData) => udataEnc p.2) (uidCall c args)
  | "plist.b64e" => return encPy toJson (encodeBase64 (← b64ArgJ (← field j "s")) (← getInt j "w"))
  | "plist.b64d" => return encPy toJson (decodeBase64 (← b64ArgJ (← field j "s")))
  | "plist.esc" => return encPy toJson (escape (← natsJ' (← field j "t")))
  | "plist.dfs" =>
    return encPy (fun o => (encObj [some o] 0 []).1) (dateFromString (← natsJ' (← field j "s")) (← getBool j "aware"))
  | "plist.dts" =>
    let off ← match ← field j "o" with
      | .null => pure none
      | o => some <$> o.getInt?
    return encPy toJson (dateToString (fun us => .ok us) (← getInt j "t") off (← getBool j "aware"))
  | "plist.dict" =>
    let H ← heapJ j
    let root ← getNat j "root"
    let items := match H.getD root .none with
      | .dict its | .fdict its => its
      | _ => []
    let cfg : WCfg := ⟨← getBool j "sort", ← getBool j "skip", false, fun us => .ok us⟩
    return encPy (fun (l : List (Nat × Nat)) => toJson (l.map fun (a, b) => [a, b])) (dictItems H cfg items)
  | _ => throw s!"unknown fn {fn}"

end PyLean.TextLibs.Plist

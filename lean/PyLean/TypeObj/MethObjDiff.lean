import PyLean.DiffCore
import PyLean.TypeObj.DescrObjDiff
import PyLean.TypeObj.MethObj

/-! Difftest handler for `difftest/typeobj_meth_diff.py`: the mirrors of `TypeObj/MethObj.lean` over a scripted world. -/

namespace PyLean.TypeObj.MethObj.Diff

open Lean PyLean PyLean.Diff PyLean.TypeObj PyLean.TypeObj.ObjProto PyLean.TypeObj.DescrObj PyLean.TypeObj.DescrObj.Diff
  PyLean.TypeObj.MethObj

def idleM (σ : Type) : MWorld σ String := { idle σ with
  cfunctionT := .obj "#cf"
  methodT := .obj "#method"
  cfun := fun _ => ⟨default, none, none, none⟩
  meth := fun _ => ⟨.none, .none⟩
  isModule := fun _ _ => false }

def cmpOp : Nat → CmpOp
  | 0 => .lt | 1 => .le | 2 => .eq | 3 => .ne | 4 => .gt | _ => .ge

def encRef : Res σ String V → Json
  | (_, .ok (.bool x)) => toJson x
  | (_, .ok r) => toJson (toId r)
  | (_, .error x) => encExn x

def runCmp (j : Json) : Except String Json := do
  let parse (x : Json) : Except String (CFun String × String) := do
    match x with
    | .str _ => pure (⟨default, none, none, none⟩, "#other")
    | x => pure (⟨⟨← getStr x "name", 4, ← getNat x "fn"⟩, optRef x "self", none, none⟩, if ← getBool x "big" then "#cm" else "#cf")
  let a ← parse (← field j "a")
  let b ← parse (← field j "b")
  let side (v : V) := if v = .obj "a" then a else b
  let w : MWorld Unit String := { idleM Unit with
    typeOf := fun _ v => .obj (side v).2
    isSubtype := fun _ a b => a = b || (a = .obj "#cm" && b = .obj "#cf")
    cfun := fun v => (side v).1 }
  pure (encRef (methRichcompare w () (.obj "a") (.obj "b") (cmpOp (← getNat j "op"))))

def runMCmp (j : Json) : Except String Json := do
  let parse (x : Json) : Except String (Meth String × Bool) := do
    match x with
    | .str _ => pure (⟨.none, .none⟩, false)
    | x => pure (⟨.obj (← getStr x "func"), .obj (← getStr x "self")⟩, true)
  let a ← parse (← field j "a")
  let b ← parse (← field j "b")
  let eqs ← field j "eqs"
  let side (v : V) := if v = .obj "a" then a else b
  let eqOf (s : List String) (x y : V) : Res (List String) String V :=
    let s := s ++ [s!"eq:{toId x}:{toId y}"]
    match (eqs.getObjValAs? String (toId x)).toOption.getD "" with
    | "raise" => (s, .error { cls := "ValueError", msg := "eq" })
    | "False" => (s, .ok (.bool false))
    | "NotImplemented" => (s, .ok .notImpl)
    | r => (s, .ok (ofId r))
  let w : MWorld (List String) String := { idleM (List String) with
    typeOf := fun _ v => .obj (match toId v with
      | "a" | "b" => if (side v).2 then "#method" else "#other"
      | "f0" | "f1" => "#F" | "f2" => "#G" | "5" | "0" => "#int" | "bad" => "#Bad" | _ => "#other")
    isSubtype := fun _ a b => a = b || (a = .obj "#G" && b = .obj "#F")
    tpRichcompare := fun _ t => if t = .obj "#F" ∨ t = .obj "#G" then some fun s x y _ => eqOf s x y else none
    nbBool := fun _ t => match toId t with
      | "#int" => some fun s v => (s, .ok (if v = .obj "0" then 0 else 1))
      | "#Bad" => some fun s _ => (s ++ ["bool"], .error { cls := "KeyError", msg := "'b'" })
      | _ => none
    meth := fun v => (side v).1 }
  let r := methodRichcompareC w [] (.obj "a") (.obj "b") (cmpOp (← getNat j "op"))
  pure (.mkObj [("r", encRef r), ("log", toJson r.1)])

def num (j : Json) (k : String) : Except String Nat := do (← getStr j k).toNat?.elim (throw k) pure

def encHash : Res σ String Int → Json
  | (_, .ok h) => toJson (toString h)
  | (_, .error x) => encExn x

def runHash (j : Json) : Except String Json := do
  let a ← num j "self"
  let w : MWorld Unit String := { idleM Unit with
    addr := fun _ => a
    cfun := fun _ => ⟨⟨"f", 4, 0⟩, if a = 0 then none else some (.obj "s"), none, none⟩ }
  let fn ← num j "meth"
  pure (encHash (methHash { w with cfun := fun v => { w.cfun v with ml := ⟨"f", 4, fn⟩ } } () (.obj "x")))

def runMHash (j : Json) : Except String Json := do
  let a ← num j "self"
  let h := (← getStr j "hash").toInt?
  let w : MWorld (List String) String := { idleM (List String) with
    addr := fun _ => a
    pyHash := fun s v => (s ++ [s!"hash:{toId v}"], match h with | some h => .ok h | none => .error { cls := "ValueError", msg := "h" })
    meth := fun _ => ⟨.obj "f", .obj "s"⟩ }
  let r := methodHashC w [] (.obj "x")
  pure (.mkObj [("r", encHash r), ("log", toJson r.1)])

def runReduce (j : Json) : Except String Json := do
  let mode ← getStr j "builtins"
  let nm ← getStr j "name"
  let slf := optRef j "self"
  let look (r : Except (Exn String) (Option V)) (s : List String) : Res (List String) String (Option V) := (s ++ ["look:getattr"], r)
  let w : MWorld (List String) String := { idleM (List String) with
    cfun := fun _ => ⟨⟨nm, 4, 0⟩, slf, none, none⟩
    isModule := fun _ v => (toId v).startsWith "mod"
    lookupGetattr := fun s => match mode with
      | "normal" => (s, .ok (some (.obj "getattr")))
      | "dict" => (s, .ok (some (.obj "7")))
      | "empty" => (s, .ok none)
      | "raise" => look (.error { cls := "ValueError", msg := "bd" }) s
      | "key" => look (.ok none) s
      | "attr" => look (.error { cls := "AttributeError", msg := "other", attrErr := true }) s
      | _ => look (.ok (some (.obj "7"))) s }
  let r := methReduceC w [] (.obj "x")
  pure (.mkObj [("log", toJson r.1), ("r", match r.2 with
    | .error x => encExn x
    | .ok (.name n) => toJson n
    | .ok (.call f o n) => toJson [toId f, toId o, n])])

/-- The C functions are numbered; the size of the stack is written 1. -/
def runEnter (j : Json) : Except String Json := do
  let over ← getBool j "over"
  let fn ← getNat j "ml"
  let w : MWorld Unit String := { idleM Unit with
    stack := fun _ => if over then some 1 else none
    cfun := fun _ => ⟨⟨"f", 8, fn⟩, none, none, none⟩ }
  pure (match (cfunctionEnterCall w () (.obj "x")).2 with
    | .ok n => toJson n
    | .error x => encExn x)

/-! ## The deallocators: the state counts the references to each object and logs. -/

structure DSt where
  count : List (String × Nat)
  held : List String
  log : List String := []

def dropRef (o : V) (s : DSt) : DSt :=
  let n := ((s.count.find? (·.1 = toId o)).map (·.2)).getD 0
  let s := { s with count := (toId o, n - 1) :: s.count.filter (·.1 ≠ toId o) }
  if n = 1 then { s with log := s.log ++ [s!"del:{toId o}"] } else s

def release (o : String) (s : DSt) : DSt :=
  if s.held.contains o then dropRef (.obj o) { s with held := s.held.filter (· ≠ o) } else s

def runDealloc (fn : String) (j : Json) : Except String Json := do
  let slf := optRef j "self"
  let mod := optRef j "module"
  let cls := optRef j "cls"
  let func := optRef j "func"
  let held ← strList (← field j "held")
  let refs ← (← (← field j "refs").getArr?).toList.mapM fun r => do
    match r with
    | .null => pure (WRef.basic (σ := DSt) (α := String))
    | r =>
      let k ← getStr r "id"
      let rel ← strList (← field r "release")
      let x ← getBool r "x"
      pure (.cb fun alive s =>
        let s := { s with log := s.log ++ [s!"cb:{k}:{alive}"] }
        (rel.foldl (fun s o => release o s) s, if x then some { cls := "ValueError", msg := k } else none))
  let slots := (([slf, mod, cls, func].filterMap id).map toId) ++ held
  let s0 : DSt := { count := ["o0", "o1", "o2"].map fun o => (o, slots.count o), held := held }
  let w : MWorld DSt String := { idleM DSt with
    cfun := fun _ => ⟨⟨"f", if cls.isSome then 0x282 else 4, 0⟩, slf, mod, cls⟩
    meth := fun _ => ⟨func.getD .none, slf.getD .none⟩ }
  let (s, xs) := if fn = "mth_dealloc" then methDealloc w dropRef (.obj "x") refs s0 else methodDealloc w dropRef (.obj "x") refs s0
  pure (.mkObj [("log", toJson s.log), ("unraisable", toJson (xs.map fun x => x.cls ++ ":" ++ x.msg))])

def run (fn : String) (j : Json) : Except String Json := do
  let r ← match fn with
    | "mth_cmp" => runCmp j
    | "mth_mcmp" => runMCmp j
    | "mth_hash" => runHash j
    | "mth_mhash" => runMHash j
    | "mth_reduce" => runReduce j
    | "mth_enter" => runEnter j
    | _ => runDealloc fn j
  pure (.mkObj [("ok", r)])

end PyLean.TypeObj.MethObj.Diff

import PyLean.DiffCore
import PyLean.CoreLibs.Cll.Real

/-! Difftest of Cll, difftest/corelibs_cll.py. The output is what the callables get, with the result of each call. -/

namespace PyLean.CoreLibs.Cll.Diff

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt PyLean.CoreLibs.Cll PyLean.CoreLibs.Cll.Real

partial def dec (j : Json) : StateT St (Except String) V := do
  match ← liftM j.getArr? with
  | #[.str "null"] => return .nul
  | #[.str "none"] => return .none
  | #[.str "big"] => return .big
  | #[.str "i", n] => return .i (← liftM n.getInt?)
  | #[.str "str", .str s] => return .str s
  | #[.str "c", n] => return .c (← liftM n.getNat?)
  | #[.str "m", n] => return .m (← liftM n.getNat?)
  | #[.str "f", n] => return .f (← liftM n.getNat?)
  | #[.str "h", _] => return .h
  | #[.str "t", l] => do
    let l ← (← liftM l.getArr?).toList.mapM dec
    modifyGet (newTup l)
  | #[.str "d", l] => do
    let l ← (← liftM l.getArr?).toList.mapM fun p => do match ← liftM p.getArr? with | #[k, v] => return (← dec k, ← dec v) | _ => throw "pair"
    modifyGet (newDict l)
  | _ => throw s!"object {j.compress}"
def opt : V → Option V | .nul => Option.none | v => some v
def text : V → Option String | .str t => some t | _ => Option.none
def excText (e : Exc X) : String := match e with
  | .new c m => s!"!{c}: {m}"
  | .out e => s!"!{e.cls}: {e.msg}" ++ (match e.cause with | some (c, m) => s!" <- {c}: {m}" | Option.none => "")
def go (j : Json) : Except String Json := do
  let arrOf (k : String) : Except String (List Json) := do return (← (← j.getObjVal? k).getArr?).toList
  let pure' (j : Json) : Except String V := do return (← (dec j).run {}).1
  let cs ← (← arrOf "cs").mapM fun j => do match ← j.getArr? with
    | #[k, .bool p, v, e, .bool r] => return ({ kind := ← k.getNat?, ptr := p, val := opt (← pure' v), exc := match e with | .str e => some e | _ => Option.none, badRepr := r } : Callee)
    | _ => throw "callable"
  let mods ← (← arrOf "mods").mapM fun j => do match ← j.getArr? with
    | #[.bool n, .null] => return (n, Option.none)
    | #[.bool n, .str _] => return (n, some Option.none)
    | #[.bool n, v] => return (n, some (some (← pure' v)))
    | _ => throw "module"
  let at' ← (← arrOf "attrs").mapM pure'
  let C : Case := { cs := cs.toArray, mods := mods.toArray, inst := at'.getD 0 .nul, cls := at'.getD 1 .nul, stat := at'.getD 2 .nul }
  let W := level C 6
  let val (p : L X St V) : L X St String := do let v ← p; withS fun s => return s!"val {show' s v}"
  let ret (p : L X St (Ret V X)) : L X St String := do
    let r ← p
    withS fun s => return match r with | .val v => s!"val {show' s v}" | .null => "null" | .both v e => s!"both {show' s v} {e.cls}: {e.msg}"
  let one (o : Json) : StateT St (Except String) (L X St String) := do
    match (← liftM o.getArr?).toList with
    | [.str op, x, y, z, rest, pend] => do
      -- the exception that is set when the call begins
      let e : Option X := match pend with | .str t => some ⟨"Boom", t, Option.none⟩ | _ => Option.none
      let x ← dec x; let y ← dec y; let z ← dec z
      let rest := (← liftM rest.getArr?).toList
      let flag := rest[1]? == some (.bool true)
      let va ← (rest.filter fun j => match j with | .bool _ => false | _ => true).mapM dec
      let s ← get
      let kw := opt z
      let f := text z
      match op with
      | "noargs" => return val (fns.callNoArgs W x)
      | "one" => return val (fns.callOneArg W x y)
      | "call" => return ret (fns.call W x y kw)
      | "cfcall" => return ret (fns.cfunctionCall W x y kw)
      | "withkw" => return ret (fns.callWithKw W x (opt y) kw)
      | "new" => return val (fns.callPrepend W x .N y kw)
      | "object" => return ret (fns.callObject W x (opt y))
      | "ptrcall" => return ret (fns.vectorCall W x y kw)
      | "function" => return withS fun s => return if fns.function W x s then "True" else "False"
      | "asdict" => return val (fns.asDict W (itemsOf y s) x)
      | "fmt" => return val (fns.callFunction W e (opt x) f va)
      | "efmt" => return val (fns.evalFunction W e (opt x) f va)
      | "sfmt" => return val (fns.functionSizeT W e (opt x) f va)
      | "meth" => return val (fns.callMethod W e (opt x) (text y) f va)
      | "emeth" => return val (fns.evalMethod W e (opt x) (text y) f va)
      | "smeth" => return val (fns.methodSizeT W e (opt x) (text y) f va)
      | "ometh" => return val (fns.callMethodO W e (opt x) (opt y) f va)
      | "imeth" => return val (fns.callMethodId W e (opt x) (text y) f va)
      | "mobj" => return val (fns.methodObjArgs W e (opt x) (opt y) va)
      | "fobj" => return val (fns.functionObjArgs W e (opt x) va)
      | "check" => match opt (va.getD 0 .nul), text (va.getD 1 .nul) with
        | Option.none, some e => return throwX (.out ⟨"Boom", e, Option.none⟩)
        | Option.none, Option.none => return val (fns.check W (opt x) "place" .null)
        | some v, Option.none => return val (fns.check W (opt x) "place" (.val v))
        | some v, some e => return val (fns.check W (opt x) "place" (.both v ⟨"Boom", e, Option.none⟩))
      | _ => do
        let n ← match va with | .i n :: _ => pure n.toNat | _ => throw "number"
        let a ← modifyGet (newArr (.nul :: itemsOf y s))
        let p : Ptr := ⟨a, 1⟩
        let nf := if flag then n + 2 ^ 63 else n
        match op with
        | "vector" => return val (fns.vectorcall W x (some p) nf kw)
        | "vdict" => return val (fns.vectorDict W x (some p) nf kw)
        | "mktp" => return val (fns.makeTp W x (some p) n kw)
        | "fvec" => return ret (fns.functionVector W x (some p) nf kw)
        | "vmeth" => return val (fns.vectorMethod W x p nf kw)
        | "unpack" => return (do
          let (q, names) ← fns.unpackDict W (some p) n z
          val (make fun s => let (t, s) := newTup (vals (some q) 0 (n + (itemsOf names s).length) s) s; newTup [t, names] s))
        | _ => throw s!"operation {op}"
    | _ => throw s!"operation {o.compress}"
  let mut s : St := {}
  for o in ← arrOf "ops" do
    let name := match o.getArrVal? 0 with | .ok (.str t) => t | _ => "?"
    let (p, s') ← (one o).run s
    s := match p.run 5000 s' with
      | none => say "steps" s'
      | some (.ok t, s) => say s!"{name} -> {t}" s
      | some (.error e, s) => say s!"{name} -> {excText e}" s
  return Json.mkObj [("ok", .arr (s.log.map .str))]
def handler : Handler := fun fn j => if fn = "run" then some (go j) else none
end PyLean.CoreLibs.Cll.Diff

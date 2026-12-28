import PyLean.TextLibs.Tb.Diff
import PyLean.TextLibs.Rt.OptWrong
import PyLean.TextLibs.Rt.LogWrong
import PyLean.TextLibs.Rt.WeakWrong
import PyLean.TextLibs.Rt.FrameWrong
import PyLean.TextLibs.Rt.SameWrong
import PyLean.TextLibs.Rt.PathWrong
import PyLean.TextLibs.Rt.AddrWrong
import PyLean.TextLibs.Rt.Record2
import PyLean.TextLibs.Rt.Pickle

/-! `rtv.*` difftest cases, see difftest/textlibs_values_v.py: a body is run in the world of `Val.lean` on the values and objects of the case. -/

set_option linter.deprecated false
namespace PyLean.TextLibs.Rt

open Lean PyLean PyLean.Diff PyLean.TextLibs.Op PyLean.TextLibs.Tb PyLean.TextLibs.Tb.Tp

def jInt (j : Json) : Int := j.getInt?.toOption.getD 0
partial def ofJ (j : Json) : V :=
  match j with
  | .null => .none
  | j =>
    let f (k : String) := (j.getObjVal? k).toOption
    let l (x : Json) : List Json := jList x
    if let some x := f "b" then .bool (x == .bool true) else if let some x := f "i" then .int (jInt x) else if let some x := f "s" then .str (jT x) else
    if let some x := f "y" then .byt (jT x) else if let some x := f "t" then .tup ((l x).map ofJ) else if let some x := f "l" then .lst ((l x).map ofJ) else
    if let some x := f "d" then .dct ((l x).map fun p => (ofJ ((l p).getD 0 .null), ofJ ((l p).getD 1 .null))) else if let some x := f "o" then .obj (jInt x).toNat else
    if let some x := f "n" then (match f "a" with | some a => .clo (x.getStr?.toOption.getD "") ((l a).map ofJ) | none => .name (x.getStr?.toOption.getD "")) else
    if let some x := f "e" then .exc (x.getStr?.toOption.getD "") ((l ((f "a").getD .null)).map ofJ) else .name "?"
partial def toJ : V → Json
  | .none => .null
  | .bool b => Json.mkObj [("b", .bool b)]
  | .int n => Json.mkObj [("i", toJson n)]
  | .str t => Json.mkObj [("s", toJson t)]
  | .byt t => Json.mkObj [("y", toJson t)]
  | .tup l => Json.mkObj [("t", .arr (l.map toJ).toArray)]
  | .lst l => Json.mkObj [("l", .arr (l.map toJ).toArray)]
  | .dct l => Json.mkObj [("d", .arr (l.map fun (a, b) => Json.arr #[toJ a, toJ b]).toArray)]
  | .obj n => Json.mkObj [("o", toJson n)]
  | .exc c l => Json.mkObj [("e", toJson c), ("a", .arr (l.map toJ).toArray)]
  | .name s => Json.mkObj [("n", toJson s)]
  | .clo s l => Json.mkObj [("n", toJson s), ("a", .arr (l.map toJ).toArray)]
  | .it n => Json.mkObj [("it", toJson n)]
/-- A body of the world of Frame.lean; of an exception the class is left. -/
def byClass (m : Fr.Mt V) : Mv V := fun s => match m s with | (.ok v, s) => (.ok v, s) | (.error e, s) => (.error (.exc e.className []), s)
/-- `x` has for each line its number, the line of the file and that of the code object. -/
def lineIn (x : List V) (j : Nat) (i : Int) : T := (x.findSome? fun | .tup [.int m, .str a, .str b] => if m = i then some (if j = 0 then a else b) else none | _ => none).getD []
/-- `x` has for each file its path, mode, time and bytes. -/
def diskOf (x : List V) : Fr.Disk := fun t => x.findSome? fun | .tup [.str p, .int m, .int d, .byt b] => if p = t then some ⟨m.toNat, d, b⟩ else none | _ => none
def unitV (m : Mv Unit) : Mv V := do m; return .none
/-- The bodies, on a list of arguments; `x` is what the case says of the world. -/
def bodies (fn : String) (x : List V) (a : List V) : Option (Mv V) :=
  match fn, a with
  | "rtv.usage", [k, u] => some (unitV (setUsage W0 (k, u)))
  | "rtv.heading", [k, h] => some (titledHeading W0 (k, h))
  | "rtv.dest", [k] => some (unitV (checkDest Wd k))
  | "rtv.text", [k, t] => some (formatText Wt (k, t))
  | "rtv.init", [k, i, m, w, s] => some (unitV (helpInit (We (match x with | [.str t] => some t | _ => none)) (k, i, m, w, s)))
  | "rtv.num", [t] => some (parseNum Wn (t, .name "int"))
  | "rtv.setopt", [k, l] => some (unitV (setOptStrings Wo 999 (k, l)))
  | "rtv.strings", [k, o] => some (optionStrings Ws 999 (k, o))
  | "rtv.option", [k, o] => some (formatOption Wf 999 (k, o))
  | "rtv.internal", [k] => some (Lg.isInternal (Wi (match x with | [.str t] => t | _ => [])) k)
  | "rtv.percent", [k] => some (unitV (Lg.percentValidate Wp k))
  | "rtv.ident", [t] => some (Lf.validIdent Wp t)
  | "rtv.priority", [k, f, p] => some (Lh.encodePriority Wy (k, f, p))
  | "rtv.buffer", [k, l] =>
    let (hd, ft) : (V × V → Mv V) × (V × V → Mv V) := match x with | [a, b] => (fun _ => pure a, fun _ => pure b) | _ => (Lg.noText (vW base cmps), Lg.noText (vW base cmps))
    some (Lg.buffFormat (Wb (fun | .str t => t ++ [10] | _ => []) hd ft) 999 (k, l))
  | "rtv.excinfo", [k, l] => some (Lg.formatException (Wq (fun _ _ _ => match x with | [.str t] => t | _ => [])) (k, l))
  | "rtv.basename", [t] => some (Sh.basename (Wz id) t)
  | "rtv.destinsrc", [a, b] => some (Sh.destinsrc (Wz fun t => match x with | [.str a, .str ra, .str b, .str rb] => if t = a then ra else if t = b then rb else [] | _ => []) a b)
  | "rtv.typestr", [k] => some (byClass (excTypeStr (Fr.w1 (fun _ _ => []) fun _ _ => []) k))
  | "rtv.position", [k, i] => some (byClass (codePosition (Fr.w1 (fun _ _ => []) fun _ _ => []) k i))
  | "rtv.lines", [k] => some (byClass do setLines (Fr.w1 (fun _ => lineIn x 0) fun _ => lineIn x 1) 99 k; return .none)
  | "rtv.line", [k] => some (byClass (frameLine (Fr.w2 (fun _ => lineIn x 0) (fun _ => lineIn x 1) 99) k))
  | "rtv.emit", [k, t] => some (byClass do ctxEmit (Fr.w1 (fun _ _ => []) fun _ _ => []) 99 (Fr.putO 1) k t x.head?; return .none)
  | "rtv.docmp", [p, q] => some (byClass (Fc.doCmp (Fr.d1 (diskOf x) 0) 99999 p q))
  | "rtv.cmp", p :: q :: sh => some (byClass (Fc.cmp (Fr.d2 (diskOf x) 0 99999) p q sh.head?))
  | "rtv.suffixes", [k] => some (Pl.suffixes (u1 id) k)
  | "rtv.pattern", [k, t] => some (Pl.parsePattern (u1 id) (k, t))
  | "rtv.uri", [k] => some (Pl.pureAsUri (u2 fun _ => match x with | [.byt b] => b | _ => []) k)
  -- `raw` is the real pickle and `d` the dict that `pickle.loads` gives of it: another dict of the body has another pickle
  | "rtv.pickle", [j, k] => match x with
    | [.byt raw, d, .str m, .dct g] => some (Lh.makePickle (Wk1 (fun l => if (toJ (.dct l)).compress = (toJ d).compress then raw else []) m fun _ => g) (j, k))
    | _ => none
  | "rtv.format", [j, k] => match x with
    | [.str m, .bool u, .str t, .str b, .str e] => some (Lg.format (Wr ⟨m, u, fun _ => t, fun _ _ => b, fun _ => e⟩) (j, k))
    | _ => none
  | _, _ => none
/-- `rtw.*`: the WeakSets of the case, the one on the left, and the other operand; the items from 100 on have no weak reference. -/
def weakOp (fn : String) : Option Wk.FO :=
  let w : Nat → Bool := fun i => decide (i < 100)
  match fn with
  | "rtw.isub" => some (Wk.isub w) | "rtw.iand" => some (Wk.iandV w) | "rtw.ixor" => some (Wk.ixor w) | "rtw.le" => some (Wk.le w) | "rtw.lt" => some (Wk.lt w)
  | "rtw.ge" => some (Wk.ge w) | "rtw.gt" => some (Wk.gt w) | "rtw.eq" => some (Wk.eqV w) | "rtw.inter" => some (Wk.interV w) | "rtw.union" => some (Wk.unionV w)
  | "rtw.disjoint" => some fun n x o => do return .bool (← Wk.disjointV w n x o)
  | _ => none
def runWeak (fn : String) (j : Json) : Except String Json := do
  let some f := weakOp fn | throw s!"unknown fn {fn}"
  let sets := (jList (fld j "sets")).map jT
  let s : Wk.St := { sets := fun k => sets.getD k [], dat := id, top := sets.length }
  let o : Wk.O := match (fld j "ws") with | .null => .lst (jT (fld j "l")) | k => .ws (jInt k).toNat
  let r := f 99 (.ws (jInt (fld j "x")).toNat) o s
  let sorted (l : List Nat) := l.mergeSort (· ≤ ·)
  let now := (List.range sets.length).map fun k => sorted (Wk.members r.2 k)
  let a : List Json := match r.1 with | .ok (.bool b) => ["bool", toJson b] | .ok (.ws k) => if k < s.top then ["old", toJson k] else ["new", toJson (sorted (Wk.members r.2 k))] | .ok .notImplemented => ["notimpl"] | .ok _ => ["?"] | .error e => ["raise", toJson e.className]
  return Json.mkObj [("ok", .arr #[toJson a, toJson now])]
/-- `rta.*`: the list objects of the case and the one of each of its AddressLists; the operands are the first and the one that it names. -/
def runAddr (fn : String) (j : Json) : Except String Json := do
  let some f := (match fn with | "rta.add" => some (Em.alAddP 999 Ad.world) | "rta.sub" => some (Em.alSubP 999 Ad.world) | "rta.iadd" => some (Em.alIaddP 999 Ad.world) | "rta.isub" => some (Em.alIsubP 999 Ad.world) | _ => none) | throw s!"unknown fn {fn}"
  let lists := (jList (fld j "lists")).map jT
  let dat := jT (fld j "dat")
  let s : Ad.St := { lists := fun k => (lists.getD k []).map Ad.a1, dat := fun k => dat.getD k 0, top := 10 }
  let r := f (.al 0, .al (jInt (fld j "b")).toNat) s
  let now := (List.range lists.length).map fun k => (r.2.lists k).map fun p => p.1.headD 0
  let a : List Json := match r.1 with | .ok (.al k) => if k < s.top then ["old", toJson k] else ["new", toJson ((r.2.of k).map fun p => p.1.headD 0)] | .ok _ => ["?"] | .error _ => ["raise"]
  return Json.mkObj [("ok", .arr #[toJson a, toJson now])]
/-- The outcome, and after it the attributes that the case asks for -/
def runWith (bodies : String → List V → List V → Option (Mv V)) (fn : String) (j : Json) : Except String Json := do
  let get (k : String) : List Json := jList (fld j k)
  let hp : List (Nat × String × V) := (get "heap").map fun e => ((jInt ((jList e).getD 0 .null)).toNat, (((jList e).getD 1 .null).getStr?).toOption.getD "", ofJ ((jList e).getD 2 .null))
  let some m := bodies fn ((get "x").map ofJ) ((get "args").map ofJ) | throw s!"unknown fn {fn}"
  let r := see (m { heap := fun n a => (hp.find? fun e => e.1 == n && e.2.1 == a).map (·.2.2), top := 1000 })
  let out := match r.1 with | .ok v => Json.arr #["ok", toJ v] | .error e => Json.arr #["raise", toJ e]
  let seen := (get "see").map fun e => match r.2 (jInt ((jList e).getD 0 .null)).toNat ((((jList e).getD 1 .null).getStr?).toOption.getD "") with | some v => toJ v | none => .str "missing"
  return Json.mkObj [("ok", .arr (out :: seen).toArray)]
def runV := runWith bodies
end PyLean.TextLibs.Rt

import PyLean.Pickle.CU.OpsDiff
import PyLean.Pickle.CU.Calls

/-! The handler of `difftest/pickle_ucall_diff.py`: `load()` over the opcodes that call something. The objects of the test come from an overridden `find_class`, by their names. -/

namespace PyLean.Pickle.CU.C
open Lean PyLean PyLean.Pickle.CU.O
open PyLean.Pickle.CW hiding W

/-- A name of 241 bytes; its byte 200 is inside of a letter. -/
def longName : String := "k" ++ String.ofList (List.replicate 120 (Char.ofNat 233))
/-- What `%.Ns` writes of a name -/
def cutN (n : Nat) (s : String) : String := String.ofList (UnicodeObj.CodecsPy.cutUtf8 n s.toList)
/-- The objects of a case; the number is the place in this list. -/
def named : List (String × Ob) := [
  ("Znone", .none), ("Exx", .inst "Exx" []), ("Akk", .inst "Akk" []), ("Avv", .inst "Avv" []), ("Zno", .other), ("Zkk", .inst "Zkk" []), ("AtE", .inst "AtE" []), ("Wzz", .inst "Wzz" []), ("Ozz", .inst "Ozz" []),
  ("Dct", .inst "Dct" []), ("Hzz", .inst "Hzz" []), ("fn", .fn), ("Y0", .cls "Y0"), ("Yi", .cls "Yi"), ("Hkk", .cls "Hkk"), ("Znew", .cls "list_iterator"),
  ("Evv", .inst "Evv" []), ("Avset", .set []), ("Fzz", .frozen), ("Wnn", .inst longName []) ]
def log (l : List Json) (w : W) : W := { w with log := w.log.push (Json.arr l.toArray) }
def isSix (w : W) (o : Nat) : Bool := match get w o with | .int 6 => true | _ => false
def attrErr (w : W) (o : Nat) (n : String) : Exc := .py (.named "AttributeError" (match get w o with
  | .cls c => "type object '" ++ c ++ "' has no attribute '" ++ n ++ "'"
  | x => "'" ++ cutN 100 (tyName x) ++ "' object has no attribute '" ++ n ++ "'"))
/-- A bound method is a number: the object and which method. -/
def meth (o k : Nat) : Nat := 1000000 + 10 * o + k
/-- `getattr`: the methods of the classes of the test -/
def getA (o : Nat) (n : String) (w : W) : Except Exc Nat :=
  match get w o, n with
  | .inst "Exx" _, "extend" | .inst "Evv" _, "extend" => .ok (meth o 1)
  | .inst "Akk" _, "append" => .ok (meth o 2)
  | .inst "Avv" _, "add" => .ok (meth o 3)
  | .inst "Wzz" _, "__setstate__" => .ok (meth o 4)
  | .inst "Dct" _, "__dict__" => .ok (meth o 5)
  | .inst _ _, "__dict__" | .fn, "__dict__" | .cls _, "__dict__" => .ok (meth o 6)
  | .inst "Zkk" _, _ => .error (.user 8)
  | .inst "AtE" _, _ => .error (.py (.named "AttributeError" "mine"))
  | .list _, "extend" => .ok (meth o 1)
  | .cls "list_iterator", "__setstate__" => .ok (meth o 7)
  | _, _ => .error (attrErr w o n)
def ofDict (w : W) (o : Nat) : List (Nat × Nat) := match get w o with | .dict l => l | .inst _ l => l | _ => []
/-- Keys are equal if they are the same str, int or None, or the same object. -/
def keyEq (w : W) (a b : Nat) : Bool := a = b || match get w a, get w b with | .str x, .str y => x = y | .int x, .int y => x = y | .none, .none => true | _, _ => false
def put (w : W) (l : List (Nat × Nat)) (k v : Nat) : List (Nat × Nat) := if l.any fun e => keyEq w e.1 k then l.map fun e => if keyEq w e.1 k then (e.1, v) else e else l ++ [(k, v)]
def setOb (o : Nat) (x : Ob) (w : W) : W := { w with objs := w.objs.setIfInBounds o x }
def putIn (o k v : Nat) (w : W) : W := match get w o with
  | .dict l => setOb o (.dict (put w l k v)) w
  | .inst c l => setOb o (.inst c (put w l k v)) w
  | _ => w
/-- Equal elements of a set -/
def same (w : W) (a b : Nat) : Bool := a = b || (match get w a, get w b with | .tuple x, .tuple y => (Json.arr (x.map (showO w)).toArray).compress = (Json.arr (y.map (showO w)).toArray).compress | _, _ => keyEq w a b)
partial def hashE (w : W) (o : Nat) (what : String) : Except Exc Unit × W := match get w o with
  | .list _ | .dict _ | .set _ => (.error (D.pyE "TypeError" ("cannot use '" ++ what ++ "' as a set element (unhashable type: '" ++ tyName (get w o) ++ "')")), w)
  | .inst "Hzz" _ => (.error (.user 5), log ["hash"] w)
  | .tuple l => l.foldl (fun (r, w) x => match r with | .ok _ => hashE w x what | e => (e, w)) (.ok (), w)
  | _ => (.ok (), w)
def update (o : Nat) : List Nat → W → Except Exc Unit × W
  | [], w => (.ok (), w)
  | v :: l, w => match hashE w v (tyName (get w v)) with
    | (.error e, w) => (.error e, w)
    | (.ok _, w) => match get w o with
      | .set s => update o l (if s.any (same w v) then w else setOb o (.set (s ++ [v])) w)
      | _ => (.error stuck, w)
def itemsOf (w : W) (o : Nat) : List Nat := match get w o with | .tuple l | .list l => l | _ => []
def showL (w : W) (l : List Nat) : Json := Json.arr (l.map (showO w)).toArray
/-- `Y0(*args, **kwargs)`: `__new__`, and `__init__` if `init` -/
def make (c : String) (init : Bool) (args : List Nat) (kw : List (Nat × Nat)) (w : W) : Except Exc Nat × W :=
  let k : Json := Json.arr (kw.map fun e => Json.arr #[showO w e.1, showO w e.2]).toArray
  let w := log ["new", toJson c, showL w args, k] w
  if (args.head?.map (isSix w)).getD false then (.error (.user 4), w)
  else
    let w := if init then log ["init", showL w args, k] w else w
    let x := new (.inst c []) w
    (.ok x.1, x.2)
def callO (c a : Nat) : QU W Nat := fun p w => match get w a with
  | .tuple l => match get w c with
    | .fn =>
      let w := log ["call", showL w l] w
      if (l.head?.map (isSix w)).getD false then (.error (.user 6), p, w) else (.ok a, p, w)
    | .cls "list_iterator" => (.error (D.pyE "TypeError" "cannot create 'list_iterator' instances"), p, w)
    | .cls n => let x := make n true l [] w; (x.1, p, x.2)
    | x => (.error (D.pyE "TypeError" ("'" ++ cutN 200 (tyName x) ++ "' object is not callable")), p, w)
  | _ => (.error (D.pyE "TypeError" "argument list must be a tuple"), p, w)
def call1 (f a : Nat) : QU W Nat := fun p w =>
  let k := (f - 1000000) % 10
  let o := (f - 1000000) / 10
  if f < 1000000 then (.error stuck, p, w)
  else if k = 7 then (.error (D.pyE "TypeError" ("descriptor '__setstate__' for 'list_iterator' objects doesn't apply to a '" ++ cutN 100 (tyName (get w a)) ++ "' object")), p, w)
  else if k = 1 then
    match get w o with
    | .list l => (.ok 0, p, setOb o (.list (l ++ itemsOf w a)) w)
    | _ =>
      let w := log ["extend", showO w a] w
      if (itemsOf w a).any (isSix w) then (.error (.user 1), p, w) else (.ok 0, p, w)
  else
    let w := log [if k = 2 then "append" else if k = 3 then "add" else "setstate", showO w a] w
    if isSix w a then (.error (.user k), p, w) else (.ok 0, p, w)
def setIt (d k v : Nat) : QU W Unit := fun p w =>
  let o := (d - 1000000) / 10
  if (d - 1000000) % 10 = 5 then
    let w := log ["set", showO w k, showO w v, toJson (w.interned.contains k)] w
    if isSix w v then (.error (.user 7), p, w)
    else match get w v with
      | .dict l =>
        if w.grown < 3 then
          let x := new (.str (("grown" ++ toString w.grown).toList.map Char.toNat)) w
          let y := new (.int w.grown) x.2
          (.ok (), p, { setOb v (.dict (put y.2 l x.1 y.1)) y.2 with grown := w.grown + 1 })
        else (.ok (), p, w)
      | _ => (.ok (), p, w)
  else match get w o with
    | .cls _ => (.error (D.pyE "TypeError" "'mappingproxy' object does not support item assignment"), p, w)
    | .fn => (.ok (), p, w)
    | _ => (.ok (), p, putIn o k v w)
def nameJ (w : W) (k : Nat) : String := match get w k with | .str c => String.ofList (c.map Char.ofNat) | _ => ""
def setAt (o k v : Nat) : QU W Unit := fun p w => match get w k with
  | .str _ => match get w o with
    | .inst _ _ => (.ok (), p, putIn o k v w)
    | .cls "list_iterator" => (.error (D.pyE "TypeError" ("cannot set '" ++ nameJ w k ++ "' attribute of immutable type 'list_iterator'")), p, w)
    | .fn | .cls _ => (.ok (), p, w)
    | _ => (.error (.py (.named "AttributeError" ("'" ++ tyName (get w o) ++ "' object has no attribute '" ++ nameJ w k ++ "' and no __dict__ for setting new attributes"))), p, w)
  | x => (.error (D.pyE "TypeError" ("attribute name must be string, not '" ++ tyName x ++ "'")), p, w)

/-- What does not change while an opcode runs is taken from the world at its start. -/
def EE (w0 : W) : Env W := {
  noneObj := 0, isList := fun o => match get w0 o with | .list _ => true | _ => false
  extendList := fun o a w => setOb o (.list (itemsOf w o ++ a)) w, newList := fun l => new (.list l), newTuple := fun l => new (.tuple l), newInt := fun i => new (.int i)
  tupleOf := fun o => match get w0 o with | .tuple l => some l | _ => none
  getOpt := fun o n p w => (match getA o n w with | .ok f => .ok (some f) | .error (.py (.named "AttributeError" _)) => .ok none | .error e => .error e, p, w)
  getAttr := fun o n p w => (getA o n w, p, w)
  hasAttr := fun o n p w => match get w o, n with | .cls "Yi", "__getinitargs__" => (.ok true, p, w) | .cls "Hkk", "__getinitargs__" => (.error (.user 3), p, w) | _, _ => (.ok false, p, w)
  call1 := call1, callObj := callO
  callMethod := fun o n a p w => match n, a with
    | "find_class", [m, c] =>
      let w := log ["find", showO w m, showO w c] w
      match named.findIdx? (·.1 = nameJ w c) with
      | some i => (.ok i, p, w)
      | none => (.error (.user 9), p, w)
    | "__new__", [_] => (match get w o with
      | .cls "list_iterator" => (.error (D.pyE "TypeError" "cannot create 'list_iterator' instances"), p, w)
      | .cls c => let x := make c false [] [] w; (x.1, p, x.2)
      | _ => (.error stuck, p, w))
    | _, _ => (.error stuck, p, w)
  isSet := fun o => match get w0 o with | .set _ => true | _ => false
  setUpdate := fun o l p w => let x := update o l w; (x.1, p, x.2)
  isType := fun o => match get w0 o with | .cls _ => true | _ => false, hasNew := fun o => match get w0 o with | .cls "list_iterator" => false | _ => true
  tpNew := fun c a k p w =>
    let kw := (k.map (ofDict w)).getD []
    let bad := kw.any fun e => match get w e.1 with | .str _ => false | _ => true
    match get w c with
    | .cls n => if bad then (.error (D.pyE "TypeError" "keywords must be strings"), p, w) else let x := make n false (itemsOf w a) kw w; (x.1, p, x.2)
    | _ => (.error stuck, p, w)
  typeName := fun o => tyName (get w0 o)
  isDict := fun o => match get w0 o with | .dict _ => true | _ => false, next := fun d i w => ((ofDict w d)[i]?).map fun e => (e.1, e.2, i + 1)
  isStr := fun o => match get w0 o with | .str _ => true | _ => false, isText := fun o => match get w0 o with | .str _ => true | _ => false
  intern := fun o w => let x := new (get w o) w; (x.1, { x.2 with interned := x.1 :: x.2.interned })
  setItem := setIt, setAttr := setAt
  cacheGet := fun c p w => (.ok (w.cache.lookup (match get w c with | .int i => i.toNat | _ => 0)), p, w), registryGet := fun c p w => (.ok (w.registry.lookup (match get w c with | .int i => i.toNat | _ => 0)), p, w)
  cacheSet := fun c o p w => (.ok (), p, { w with cache := (match get w c with | .int i => i.toNat | _ => 0, o) :: w.cache }) }
def withE (f : Env W → M W Unit) : M W Unit := fun u w => f (EE w) u w
def pushN (o : Ob) : M W Unit := pushNew (new o)
/-- SETITEMS on a new dict, for the test: keys are str or int. -/
def items : M W Unit := bindU mark fun i u w =>
  let rec go : List Nat → List (Nat × Nat) → List (Nat × Nat)
    | k :: v :: l, d => go l (put w d k v)
    | _, d => d
  match u.stack.drop (u.stack.length - i) with
  | d :: r => (.ok (), { u with stack := d :: r }, setOb d (.dict (go (above i u) (ofDict w d))) w)
  | [] => underflow u w
def more (E1 : Out W) (c : UInt8) : Option (M W Unit) :=
  let inst := fun c a => (fun u w => instantiate (EE w) c a u w : M W Nat)
  let find := fun m n => (fun u w => findClass (EE w) 0 m n u w : M W Nat)
  let ext := fun k => some (withE fun E => loadExtension E rdN find k)
  let app := fun x => withE fun E => doAppend E x
  let global := bindU rl fun n => (if n < 2 then badReadline else fun u w => bindU (ask (E1.ascii (u.line.take (n - 1)))) (fun m => bindU rl fun n => (if n < 2 then badReadline else fun u w => bindU (ask (E1.ascii (u.line.take (n - 1)))) (fun c => bindU (find m c) push) u w : M W Unit)) u w : M W Unit)
  match c.toNat with
  | 0x61 => some (loadAppend app)
  | 0x65 => some (loadAppends mark app)
  | 0x90 => some (withE fun E => loadAdditems E mark)
  | 0x62 => some (withE fun E => loadBuild E 1000)
  | 0x52 => some (withE loadReduce)
  | 0x6f => some (withE fun E => loadObj E mark inst)
  | 0x69 => some (withE fun E => loadInst E E1.ascii mark rl find inst)
  | 0x81 => some (withE fun E => loadNewobj E (newobjError E) false)
  | 0x92 => some (withE fun E => loadNewobj E (newobjError E) true)
  | 0x82 => ext 1
  | 0x83 => ext 2
  | 0x84 => ext 4
  -- These are not of the tested group.
  | 0x63 => some global
  | 0x5d => some (pushN (.list []))
  | 0x7d => some (pushN (.dict []))
  | 0x8f => some (pushN (.set []))
  | 0x75 => some items
  | 0x8c => some (bindU (rdN 1) fun b => bindU (rdN (le b)) fun d => pushN (.str (d.map (·.toNat))))
  | _ => Option.none

def run (j : Json) : Except String Json := do
  let data ← D.runs (← j.getObjVal? "data")
  let mut w : W := { data, objs := (named.map (·.2)).toArray }
  for e in (← (← j.getObjVal? "registry").getArr?) do
    match e with
    | .arr #[c, k] =>
      let c ← c.getNat?
      let s (t : String) (w : W) := new (.str (t.toList.map Char.toNat)) w
      let k ← k.getStr?
      let (l, w1) := match k with
        | "bad" => let a := s "m" w; let b := new (.int 5) a.2; ([a.1, b.1], b.2)
        | "bad0" => let a := new (.int 5) w; let b := s "fn" a.2; ([a.1, b.1], b.2)
        | "one" => let a := s "m" w; ([a.1], a.2)
        | "three" => let a := s "m" w; ([a.1, a.1, a.1], a.2)
        | n => let a := s "m" w; let b := s n a.2; ([a.1, b.1], b.2)
      let x := new (if k = "list" then .list [] else .tuple l) w1
      w := { x.2 with registry := (c, x.1) :: x.2.registry }
    | _ => throw "registry"
  let mut u : U := { newU with read := some 0, readline := some 0, encoding := some "ASCII", errors := some "strict", persLoad := some 0 }
  let mut out : Array Json := #[]
  let E1 := O.E true false
  for _ in List.range (← (← j.getObjVal? "loads_n").getNat?) do
    let z := O.loop (fun c => if c = 0x4e then some (push 0) else O.step true false (more E1) c) (data.length + 1) { u with stack := [], marks := [], markSet := false, fence := 0, proto := 0 } w
    out := out.push (resO z)
    u := z.2.1
    w := z.2.2
  let cache := (w.cache.map fun e => (e.1, showO w e.2)).toArray.qsort fun a b => a.1 < b.1
  return Json.arr #[Json.arr out, Json.arr w.log, Json.arr ((List.range named.length).map (showO w)).toArray, Json.arr (cache.map fun e => Json.arr #[toJson e.1, e.2])]
end PyLean.Pickle.CU.C

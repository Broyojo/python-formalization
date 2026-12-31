import PyLean.DiffCore
import PyLean.CoreLibs.Gal.Real

/-! Difftest of Gal, difftest/corelibs_gal.py. A case has the objects that log, shared lists and tuples, and operations; the output is the log of the special methods with the answer of each operation. -/

namespace PyLean.CoreLibs.Gal.Diff

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt PyLean.CoreLibs.Gal PyLean.CoreLibs.Gal.Real

/-- An object of the case, made in this state -/
partial def dec (j : Json) : StateT St (Except String) V := do
  let bad : StateT St (Except String) V := throw s!"object {j.compress}"
  let nat (j : Json) : StateT St (Except String) Nat := liftM j.getNat?
  match ← liftM j.getArr? with
  | #[.str "none"] => return .none
  | #[.str "ell"] => return .ell
  | #[.str "i", n] => return .i (← liftM n.getInt?)
  | #[.str "str", .str s] => return .str s
  | #[.str "ty", .str s] => return .ty s
  | #[.str "o", n] => return .o (← nat n)
  | #[.str "fn", n] => return .fn (← nat n)
  | #[.str "tv", n] => return .tv (← nat n)
  | #[.str "tvt", n] => return .tvt (← nat n)
  | #[.str "ps", n] => return .ps (← nat n)
  | #[.str "unp", n] => return .unp (← nat n)
  | #[.str "L", n] => return .l (← nat n)
  | #[.str "P", n] => return .t (← nat n)
  | #[.str "a", n] => do let s ← get; let n ← nat n; return s.pool.getD (n % s.pool.size) .none
  | #[.str "last"] => do let s ← get; return s.pool.getD (s.pool.size - 1) .none
  | #[.str "t", l, .bool sub] => do
    let l ← (← liftM l.getArr?).toList.mapM dec
    modifyGet fun s => (.t s.tups.size, { s with tups := s.tups.push (l, sub) })
  | #[.str "l", l, .bool sub] => do
    let l ← (← liftM l.getArr?).toList.mapM dec
    modifyGet fun s => (.l s.lists.size, { s with lists := s.lists.push (l, sub) })
  | _ => bad
def note (t : String) (s : St) : St := { s with log := s.log.push t }
/-- typing cuts a text at 100 characters, and the text of a function has its address: such a text ends at the function here. -/
def noAddr (t : String) : String := match t.splitOn "Got " with
  | a :: l => (match ("Got ".intercalate l).splitOn "<function" with | b :: _ :: _ => a ++ "Got " ++ b ++ "<function" | _ => t)
  | [] => t
def excText (e : Exc X) : String := match e with | .new c m => s!"!{c}: {m}" | .out e => s!"!{e.cls}: {noAddr e.msg}"
def go (j : Json) : Except String Json := do
  let arrOf (k : String) : Except String (List Json) := do return (← (← j.getObjVal? k).getArr?).toList
  let tl ← arrOf "tuples"; let ll ← arrOf "lists"
  -- the shared tuples and lists have the first numbers
  let s0 : St := { tups := Array.replicate tl.length ([], false), lists := Array.replicate ll.length ([], false) }
  let fill (l : List Json) : StateT St (Except String) (Array (List V × Bool)) := do
    return (← l.mapM fun p => do match ← liftM p.getArr? with | #[l, .bool sub] => return (← (← liftM l.getArr?).toList.mapM dec, sub) | _ => throw "shared").toArray
  let (tf, s) ← (fill tl).run s0
  let (lf, s) ← (fill ll).run s
  let s := { s with tups := tf ++ s.tups.extract tl.length s.tups.size, lists := lf ++ s.lists.extract ll.length s.lists.size }
  let actOf (j : Json) : StateT St (Except String) Act := do match j with | .str "boom" => return .boom | .str "echo" => return .echo | j => return .val (← dec j)
  let objOf (j : Json) : StateT St (Except String) Obj := do
    match ← liftM j.getArr? with
    | #[at_, h, g, .bool e, .bool r, .bool c, .bool i, rt, .str st, d] =>
      let at_ ← (← liftM at_.getArr?).toList.mapM fun p => do match ← liftM p.getArr? with | #[.str n, a] => return (n, ← actOf a) | _ => throw "attribute"
      return { attrs := at_, hash := ← (match h with | .null => pure Option.none | h => some <$> liftM h.getInt?), group := ← liftM g.getNat?, eqBad := e, reprBad := r, clears := c, iter := i, ret := ← actOf rt, set := st
               dir := ← (match d with | .null => pure Option.none | d => do return some (← (← liftM d.getArr?).toList.mapM fun j => liftM j.getStr?)) }
    | _ => throw "object that logs"
  let (os, s) ← ((← arrOf "objs").mapM objOf).run s
  let W := level os.toArray false 14
  let B := level os.toArray true 14
  let keep (p : L X St V) : L X St String := do
    let v ← p
    PyLean.CoreLibs.Cvar.step fun s => match v with | .a _ => { s with pool := s.pool.push v } | .it _ => { s with cur := v } | _ => s
    withS fun s => return shown s 6 v
  let one (o : Json) : StateT St (Except String) (L X St String) := do
    let l := (← liftM o.getArr?).toList
    let vals (j : Json) : StateT St (Except String) (List V) := do (← liftM j.getArr?).toList.mapM dec
    let kws (j : Json) : StateT St (Except String) (List (String × V)) := do (← liftM j.getArr?).toList.mapM fun p => do match ← liftM p.getArr? with | #[.str n, v] => return (n, ← dec v) | _ => throw "keyword"
    match l with
    | [.str "new", .str t, a, k] => do let a ← vals a; let k ← kws k; return keep (fns.new W (.ty t) a k)
    | [.str "capi", o, a] => do let o ← dec o; let a ← dec a; return keep (fns.generic W o a)
    | [.str "repr", a] => do let a ← dec a; return fns.repr W a
    | [.str "params", a] => do let a ← dec a; return keep (fns.parameters W a)
    | [.str "item", a, x] => do let a ← dec a; let x ← dec x; return keep (fns.getitem W a x)
    | [.str "hash", a] => do let a ← dec a; return (do let h ← fns.hash W a; if h = -1 then fail "SystemError" "" else return toString h)
    | [.str "eq", a, b, .str c] => do let a ← dec a; let b ← dec b; let c ← (match c with | "eq" => pure Cmp.eq | "ne" => pure .ne | "lt" => pure .lt | "ge" => pure .ge | _ => throw "cmp"); return keep (fns.compare W a b c)
    | [.str "call", a, x, k] => do
      let a ← dec a; let x ← vals x; let k ← kws k
      let s ← get
      if (gaOf a s).vector then
        let ns ← modifyGet (mkTup (k.map (.str ·.1)))
        return keep (fns.vectorcall W a (x ++ k.map (·.2)) x.length (if k.isEmpty then Option.none else some ns))
      else
        let t ← modifyGet (mkTup x); let d ← modifyGet (mkList (k.map (.str ·.1) ++ k.map (·.2)))
        return keep (fns.call W a t (if k.isEmpty then Option.none else some d))
    | [.str "slot", a, x, k] => do
      let a ← dec a; let x ← vals x; let k ← kws k
      let t ← modifyGet (mkTup x); let d ← modifyGet (mkList (k.map (.str ·.1) ++ k.map (·.2)))
      return keep (fns.call W a t (some d))
    | [.str "attr", a, n] => do let a ← dec a; let n ← dec n; return keep (fns.getattro W a n)
    | [.str "mro", a] => do let a ← dec a; return keep (fns.mroEntries W a .none)
    | [.str "inst", a] => do let a ← dec a; return keep (fns.instancecheck W a .none)
    | [.str "sub", a] => do let a ← dec a; return keep (fns.subclasscheck W a .none)
    | [.str "red", a, .bool b] => do let a ← dec a; return keep (fns.reduce (if b then B else W) a)
    | [.str "dir", a] => do let a ← dec a; return keep (fns.dir W a)
    | [.str "star", a] => do let a ← dec a; return keep (do let i ← fns.iter W a; fns.iternext W i)
    | [.str "iter", a] => do let a ← dec a; return keep (fns.iter W a)
    | [.str "next"] => return keep (withS fun s => fns.iternext W s.cur)
    | [.str "ired", .bool b] => return keep (withS fun s => fns.iterReduce (if b then B else W) s.cur)
    | _ => throw s!"operation {o.compress}"
  let mut s := s
  for o in ← arrOf "ops" do
    let name := match o.getArrVal? 0 with | .ok (.str t) => t | _ => "?"
    let (p, s') ← (one o).run s
    s := match p.run 20000 s' with
      | none => note "steps" s'
      | some (.ok t, s) => note s!"{name} -> {t}" s
      -- how deep the C stack goes is outside: the log of an operation that ends there is dropped
      | some (.error (.out ⟨"RecursionError", m⟩), s) => note s!"{name} -> !RecursionError: {m}" { s with log := s'.log }
      | some (.error e, s) => note s!"{name} -> {excText e}" s
  return Json.mkObj [("ok", .arr (s.log.map .str))]
def handler : Handler := fun fn j => if fn = "run" then some (go j) else none
end PyLean.CoreLibs.Gal.Diff

import PyLean.DiffCore
import PyLean.CoreLibs.Sml.Real

/-! Difftest of Sml, difftest/corelibs_sml.py. A case has the objects that log and operations; the output is the log of the special methods with the answer of each operation. -/

namespace PyLean.CoreLibs.Sml.Diff

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt PyLean.CoreLibs.Sml PyLean.CoreLibs.Sml.Real

/-- An object of the case, made in this state -/
partial def dec (j : Json) : StateT St (Except String) V := do
  let s ← get
  let at_ (n : Json) (k : Nat) (f : Nat → V) : StateT St (Except String) V := do
    let i ← liftM n.getNat?
    return if k = 0 then V.none else f (i % k)
  match ← liftM j.getArr? with
  | #[.str "none"] => return .none
  | #[.str "big"] => return .big
  | #[.str "i", n] => return .i (← liftM n.getInt?)
  | #[.str "b", .bool v] => return .b v
  | #[.str "str", .str s] => return .str s
  | #[.str "o", n] => return .o (← liftM n.getNat?)
  | #[.str "cell", n] => at_ n s.cells.size .cell
  | #[.str "rev", n] => at_ n s.revs.size .rev
  | #[.str "ns", n] => at_ n s.nss.size .ns
  | #[.str "t", l] => do
    let l ← (← liftM l.getArr?).toList.mapM dec
    modifyGet fun s => (.t s.tups.size, { s with tups := s.tups.push l })
  | #[.str "l", l] => do
    let l ← pairs l
    modifyGet fun s => (.l s.lists.size, { s with lists := s.lists.push l })
  | #[.str "d", l, .bool sub] => do
    let l ← pairs l
    modifyGet fun s => (.d s.dicts.size, { s with dicts := s.dicts.push (l.foldl (fun l p => put l p.1 p.2) [], sub) })
  | _ => throw s!"object {j.compress}"
where pairs (l : Json) : StateT St (Except String) (List (V × V)) := do
  (← liftM l.getArr?).toList.mapM fun p => do match ← liftM p.getArr? with | #[k, v] => return (← dec k, ← dec v) | _ => throw "pair"
def shown (s : St) : Nat → V → String
  | 0, _ => "deep"
  | n + 1, x => match x with
    | .none => "None" | .ni => "NotImplemented" | .b v => if v then "True" else "False" | .i v => toString v | .str t => quote t | .ty t => s!"type {t}" | .o k => s!"o{k}" | .m k => s!"m{k}" | .cell k => s!"cell{k}" | .rev k => s!"rev{k}" | .ns k => s!"ns{k}"
    | .d _ => match s.nss.toList.findIdx? fun p => p.2 = x with | some k => s!"dict of ns{k}" | Option.none => "dict"
    | .t k => s!"({", ".intercalate ((s.tups.getD k []).map (shown s n))})" | .l _ => "list" | .big => "big"
def note (t : String) (s : St) : St := { s with log := s.log.push t }
def excText (e : Exc X) : String := match e with | .new c m => s!"!{c}: {m}" | .out e => s!"!{e.cls}: {e.msg}"
def go (j : Json) : Except String Json := do
  let arrOf (k : String) : Except String (List Json) := do return (← (← j.getObjVal? k).getArr?).toList
  let actOf (j : Json) : StateT St (Except String) Act := do match j with | .str c => return .exc c | j => return .val (← dec j)
  let opt {α} (f : Json → StateT St (Except String) α) (j : Json) : StateT St (Except String) (Option α) := match j with | .null => pure Option.none | j => some <$> f j
  let objOf (j : Json) : StateT St (Except String) Obj := do
    match ← liftM j.getArr? with
    | #[items, back, re, r, .bool c, g, e] =>
      return { items := ← opt (fun j => do (← liftM j.getArr?).toList.mapM actOf) items, back := ← opt actOf back, repr := ← actOf r, clears := c, group := ← liftM g.getNat?, eq := ← actOf e
               re := ← opt (fun j => do match ← liftM j.getArr? with | #[i, .bool a] => return (← liftM i.getInt?, a) | _ => throw "re") re }
    | _ => throw "object that logs"
  let (os, s) ← ((← arrOf "objs").mapM objOf).run {}
  let lens ← (← arrOf "lens").mapM fun j => match j with | .null => pure Option.none | j => some <$> j.getNat?
  let W := level os.toArray 24
  let val (p : L X St V) : L X St String := do let v ← p; withS fun s => return shown s 6 v
  let unit (p : L X St Unit) : L X St String := do p; return "done"
  let optV (p : L X St (Option V)) : L X St String := do match ← p with | some v => (withS fun s => return shown s 6 v) | Option.none => return "null"
  let one (o : Json) : StateT St (Except String) (L X St String) := do
    let l := (← liftM o.getArr?).toList
    let cmp (c : String) : StateT St (Except String) Cmp := match c with | "eq" => pure .eq | "ne" => pure .ne | "lt" => pure .lt | "le" => pure .le | "gt" => pure .gt | "ge" => pure .ge | _ => throw "cmp"
    let decs (j : Json) : StateT St (Except String) (List V) := do (← liftM j.getArr?).toList.mapM dec
    match l with
    | [.str "cell", v] => do let v ← opt dec v; return val (make fun s => (.cell s.cells.size, { s with cells := s.cells.push v }))
    | [.str "cget", c] => do let c ← dec c; return optV (fns.cellGet W c)
    | [.str "cset", c, v] => do let c ← dec c; let v ← opt dec v; return unit (fns.cellSet W c v)
    | [.str "crepr", c] => do let c ← dec c; return fns.cellRepr W c
    | [.str "ccmp", a, b, .str c] => do let a ← dec a; let b ← dec b; let c ← cmp c; return val (fns.cellRich W a b c)
    | [.str "contents", c] => do let c ← dec c; return val (fns.cellContents W c)
    | [.str "put", c, v] => do let c ← dec c; let v ← opt dec v; return unit (fns.cellPut W c v)
    | [.str "reversed", .str t, x] => do let x ← dec x; return val (fns.revNew W (.ty t) x)
    | [.str "vector", a, n, .bool off, k] => do
      let a ← decs a; let n ← liftM n.getNat?; let k ← opt (fun j => do (← liftM j.getArr?).toList.mapM fun j => liftM j.getStr?) k
      return val (fns.revVector W (.ty "reversed") a (if off then n + 2 ^ 63 else n) k)
    | [.str "next", r] => do let r ← dec r; return optV (fns.revNext W r)
    | [.str "hint", r] => do let r ← dec r; return val (fns.revLen W r)
    | [.str "rred", r] => do let r ← dec r; return val (fns.revReduce W r)
    | [.str "rset", r, x] => do let r ← dec r; let x ← dec x; return val (fns.revSet W r x)
    | [.str "len", k, n] => do let k ← liftM k.getNat?; let n ← opt (fun j => liftM j.getNat?) n; return unit (PyLean.CoreLibs.Cvar.step fun s => { s with lens := s.lens.modify k fun _ => n })
    | [.str "new", .str t, a, k] => do let a ← decs a; let k ← opt dec k; return val (do let x ← fns.nsNew W (.ty t); fns.nsInit W x a k; return x)
    | [.str "init", x, a, k] => do let x ← dec x; let a ← decs a; let k ← opt dec k; return unit (fns.nsInit W x a k)
    | [.str "nmake", k] => do let k ← opt dec k; return val (fns.nsMake W k)
    | [.str "nrepr", x] => do let x ← dec x; return fns.nsRepr W x
    | [.str "ncmp", a, b, .str c] => do let a ← dec a; let b ← dec b; let c ← cmp c; return val (fns.nsCompare W a b c)
    | [.str "nred", x] => do let x ← dec x; return val (fns.nsReduce W x)
    | [.str "repl", x, a, k] => do let x ← dec x; let a ← decs a; let k ← opt dec k; return val (fns.nsReplace W x a k)
    | [.str "nset", x, k, v] => do let x ← dec x; let k ← dec k; let v ← dec v; return unit (PyLean.CoreLibs.Cvar.step fun s => match W.dict x s with | .d n => { s with dicts := s.dicts.modify n fun p => (put p.1 k v, p.2) } | _ => s)
    | [.str "show", x] => do let x ← dec x; return withS fun s => return ", ".intercalate ((dictOf (W.dict x s) s).map fun p => s!"{shown s 6 p.1}: {shown s 6 p.2}")
    | _ => throw s!"operation {o.compress}"
  let mut s : St := { s with lens := lens.toArray }
  for o in ← arrOf "ops" do
    let name := match o.getArrVal? 0 with | .ok (.str t) => t | _ => "?"
    let (p, s') ← (one o).run s
    let before := s'.nss.size
    s := match p.run 5000 s' with
      | none => note "steps" s'
      | some (.ok t, s) => note s!"{name} -> {t}" s
      | some (.error (.out ⟨"RecursionError", _⟩), s) => note s!"{name} -> !RecursionError" { s with log := s'.log }
      | some (.error e, s) => note s!"{name} -> {excText e}" { s with nss := s.nss.extract 0 before }
  return Json.mkObj [("ok", .arr (s.log.map .str))]
def handler : Handler := fun fn j => if fn = "run" then some (go j) else none
end PyLean.CoreLibs.Sml.Diff

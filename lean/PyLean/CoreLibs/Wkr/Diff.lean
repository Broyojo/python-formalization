import PyLean.DiffCore
import PyLean.CoreLibs.Wkr.Real

/-!
Difftest of Wkr, difftest/corelibs_wkr.py. A case is a list of classes with one object each, a list of callbacks with a list of operations each, and a list of operations. The output is the log: each
call of a special method and of a callback, and each operation with its answer.
-/

namespace PyLean.CoreLibs.Wkr.Diff

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt PyLean.CoreLibs.Wkr PyLean.CoreLibs.Wkr.Real
open PyLean.CoreLibs.Cvar (step)

abbrev Prog := L X St String
def excText (e : Exc X) : String := match e with | .new c m => s!"!{c}: {m}" | .out e => s!"!{e.cls}: {e.msg}"
def sortedAt (l : List Nat) (n : Nat) : Option Nat := let l := l.mergeSort; if l.isEmpty then none else l[n % l.length]?
/-- A weak reference that has a name: by its place among those that are left -/
def theRef (j : Json) (s : St) : Except String (Option Nat) := do return sortedAt s.refs (← j.getNat?)
/-- An operand: an int, None, a str, or a weak reference -/
def dec (j : Json) (s : St) : Except String V := do
  match (← j.getArr?).toList with
  | [.str "n"] => return .none
  | [.str "i", v] => return .i (← v.getInt?)
  | [.str "s", t] => return .s (← t.getStr?)
  | [.str "k", n] => let n ← n.getNat?; return if n ∈ s.objs then .k n else .none
  | [.str "cb", n] => return .cb (← n.getNat?)
  | [.str "r", n] => return match ← theRef n s with | some n => .r n | none => .none
  | _ => .error "operand"
def keep (p : L X St V) : Prog := do
  let r ← p
  match r with
  | .r n => do step fun s => if n ∈ s.refs then s else { s with refs := n :: s.refs }
  | _ => pure ()
  return shown r
def optJ (j : Json) (s : St) : Except String (Option V) := match j with | .null => .ok none | _ => do return some (← dec j s)
def boolText (b : Bool) : String := toString b
def cmpOf (t : String) : Except String Cmp := match t with | "lt" => .ok .lt | "le" => .ok .le | "eq" => .ok .eq | "ne" => .ok .ne | "gt" => .ok .gt | "ge" => .ok .ge | _ => .error "cmp"
def unOf : List (String × Un) := [("str", .str), ("neg", .neg), ("pos", .pos), ("abs", .abs), ("invert", .invert), ("int", .int), ("float", .float), ("index", .index)]
def binOf : List (String × Bin) := [("getattr", .getattr), ("getitem", .getitem), ("add", .add), ("sub", .sub), ("mul", .mul), ("floordiv", .floorDiv), ("truediv", .trueDiv), ("mod", .mod), ("divmod", .divmod), ("lshift", .lshift), ("rshift", .rshift), ("and", .and), ("xor", .xor), ("or", .or), ("matmul", .matmul),
  ("iadd", .iadd), ("isub", .isub), ("imul", .imul), ("ifloordiv", .ifloorDiv), ("itruediv", .itrueDiv), ("imod", .imod), ("ilshift", .ilshift), ("irshift", .irshift), ("iand", .iand), ("ixor", .ixor), ("ior", .ior), ("imatmul", .imatmul)]
/-- One operation; `none` when what it needs is not there. -/
def opOf (W : World V X St) (gone : Nat → St → St) (cs : Array Cls) (j : Json) (s : St) : Except String (Option Prog) := do
  let l := (← j.getArr?).toList
  let ref (n : Json) (f : V → Bool → Except String Prog) : Except String (Option Prog) := do match ← theRef n s with
    | none => return none
    | some n => return some (← f (.r n) (isProxyTy (W.ty (.r n) s)))
  let pure1 (n : Json) (f : V → Except String Prog) : Except String (Option Prog) := do match ← theRef n s with
    | none => return none
    | some n => if isProxyTy (W.ty (.r n) s) then return none else return some (← f (.r n))
  let prox (n : Json) (f : V → Except String Prog) : Except String (Option Prog) := do match ← theRef n s with
    | none => return none
    | some n => if isProxyTy (W.ty (.r n) s) then return some (← f (.r n)) else return none
  let obj (n : Json) (f : V → Except String Prog) : Except String (Option Prog) := do let n ← n.getNat?; if n ∈ s.objs then return some (← f (.k n)) else return none
  match l with
  | [.str "mk", .str how, o, cb] => obj o fun o => do
    let cb ← optJ cb s
    return keep <| match how with
      | "ref" => do let r ← fns.new W .ref (o :: cb.toList) []; fns.refInit W r (o :: cb.toList) []; return r
      | "sub" => do let r ← fns.new W (.sub 0) (o :: cb.toList) []; fns.refInit W r (o :: cb.toList) []; return r
      | "cref" => fns.newRef W o cb
      | _ => fns.newProxy W o cb
  | [.str "new", .bool sub, args, .bool kw] => do
    let args ← (← args.getArr?).toList.mapM (dec · s)
    let k := if kw then [("callback", V.none)] else []
    return some <| keep do
      let r ← fns.new W (if sub then .sub 0 else .ref) args k
      withS fun s => match (fns.refInit W r args k).run 100 s with
        | some (.error e, _) => do
          match r with | .r n => if n ∈ s.refs then pure () else do fns.dealloc W r; step fun s => { s with wr := s.wr.pop } | _ => pure ()
          throwX e
        | _ => return r
  | [.str "bad", .str how, o] => do
    let o ← dec o s
    return some <| keep <| if how = "proxy" then fns.newProxy W o none else fns.create W .ref o none
  | [.str "callr", x, args, .bool kw] => pure1 x fun x => do
    let args ← (← args.getArr?).toList.mapM (dec · s)
    return shown <$> fns.vectorcall W x args (if kw then [("a", V.none)] else [])
  | [.str "hash", x] => pure1 x fun x => return toString <$> fns.hash W x
  | [.str "repr", x] => ref x fun x p => return if p then fns.proxyRepr W x else fns.repr W x
  | [.str "cmp", x, y, .str c] => do let y ← dec y s; let c ← cmpOf c; pure1 x fun x => return shown <$> fns.compare W x y c
  | [.str "count", o] => obj o fun o => return toString <$> fns.count W o
  | [.str "list", o] => obj o fun o => return withS fun s => return " ".intercalate ((W.list o s).map shown)
  | [.str "cbof", x] => pure1 x fun x => return withS fun s => return match (W.ref x s).cb with | some c => shown c | none => "None"
  | [.str "isdead", x] => do let x ← optJ x s; return some (boolText <$> fns.isDead W x)
  | [.str "getref", x] => do let x ← optJ x s; return some ((fun r => match r with | some o => s!"1 {shown o}" | none => "0 NULL") <$> fns.getRef W x)
  | [.str "getobj", x] => do let x ← optJ x s; return some (shown <$> fns.getObject W x)
  | [.str "nocb", o] => obj o fun o => return (fun _ => "None") <$> fns.clearNoCallbacks W o
  | [.str "clearbad", o] => do match o with
    | .null => return some ((fun _ => "None") <$> fns.clearWeakRefs W none)
    | o => obj o fun o => return (fun _ => "None") <$> fns.clearWeakRefs W (some o)
  | [.str "delref", x] => ref x fun x p => return do
    step fun s => { s with refs := s.refs.filter fun n => V.r n ≠ x }
    if p then fns.proxyDealloc W x else fns.dealloc W x
    return "None"
  | [.str "delobj", o] => obj o fun o => return do
    step fun s => match o with | .k n => gone n { s with objs := s.objs.filter (· ≠ n) } | _ => s
    return "None"
  | [.str "un", x, .str f] => prox x fun x => do match unOf.lookup f with | some u => return shown <$> fns.unary W u x | none => .error "un"
  | [.str "bin", x, y, .str f] => do let y ← dec y s; prox x fun x => do match binOf.lookup f with | some b => return shown <$> fns.binary W b x y | none => .error "bin"
  | [.str "rbin", y, x, .str f] => do let y ← dec y s; prox x fun x => do match binOf.lookup f with | some b => return shown <$> fns.binary W b y x | none => .error "bin"
  | [.str "pow", x, y, z] => do let y ← dec y s; let z ← dec z s; prox x fun x => return shown <$> fns.ternary W .pow x y (some z)
  | [.str "rpow", y, x] => do let y ← dec y s; prox x fun x => return shown <$> fns.ternary W .pow y x (some .none)
  | [.str "ipow", x, y] => do let y ← dec y s; prox x fun x => return shown <$> fns.ternary W .ipow x y (some .none)
  | [.str "call", x, a, k] => do
    let a ← (← a.getArr?).toList.mapM (·.getInt?)
    let k ← match k with | .null => pure none | k => do
      let l ← (← k.getArr?).toList.mapM fun p => do match (← p.getArr?).toList with | [n, v] => return (← n.getStr?, ← v.getInt?) | _ => (.error "kw" : Except String (String × Int))
      pure (some l)
    prox x fun x => return if W.ty x s = .callable then shown <$> fns.ternary W .call x (.tup a) (k.map .kwd) else fail "TypeError" "?"
  | [.str "met", x, .str m] => do match ← theRef x s with
    | none => return none
    | some n => if W.ty (.r n) s = .proxy then return some (shown <$> fns.method W (if m = "bytes" then .bytes else .reversed) (.r n)) else return none
  | [.str "setattr", x, n, v] => do let n ← dec n s; let v ← optJ v s; prox x fun x => return (fun _ => "None") <$> fns.setattr W x n v
  | [.str "pcmp", x, y, .str c] => do let y ← dec y s; let c ← cmpOf c; prox x fun x => return shown <$> fns.proxyCompare W x y c
  | [.str "bool", x] => prox x fun x => return boolText <$> fns.bool W x
  | [.str "in", x, y] => do let y ← dec y s; prox x fun x => return boolText <$> fns.contains W x y
  | [.str "len", x] => prox x fun x => return toString <$> fns.length W x
  | [.str "setitem", x, k, v] => do let k ← dec k s; let v ← optJ v s; prox x fun x => return (fun _ => "None") <$> fns.setitem W x k v
  | [.str "iter", x] => prox x fun x => return shown <$> fns.iter W x
  | [.str "next", x] => prox x fun x => return (fun r => match r with | some v => shown v | none => "stop") <$> fns.iternext W x
  | _ => .error s!"operation {cs.size}"
def fuel : Nat := 10000
def runOps (W : World V X St) (gone : Nat → St → St) (cs : Array Cls) (ops : List Json) (s : St) : St := ops.foldl (fun s j =>
  let name := match j with | .arr a => (match a[0]? with | some (Json.str t) => t | _ => "?") | _ => "?"
  match opOf W gone cs j s with
  | .error e => say s!"{name}? {e}" s
  | .ok none => say s!"{name} skip" s
  | .ok (some p) => match p.run fuel s with
    | none => say "steps" s
    | some (.ok t, s) => say s!"{name} -> {t}" s
    | some (.error e, s) => say s!"{name} -> {excText e}" s) s
/-- `gone` and `call` with so many levels of objects that go inside of each other -/
def level (cs : Array Cls) (cbs : Array (List Json × Bool)) : Nat → (Nat → St → St) × (Nat → V → St → Except X V × St)
  | 0 => (fun _ s => say "deep" s, fun _ _ s => (.ok .none, say "deep" s))
  | n + 1 =>
    let (gone, call) := level cs cbs n
    let W := world cs gone call
    (fun o s => match (if (cs.getD o cls0).wr then fns.clearWeakRefs W (some (.k o)) else pure ()).run fuel { s with zero := o :: s.zero } with
      | some (_, s) => s
      | none => say "steps" s,
     fun i r s =>
      let (ops, bad) := cbs.getD i ([], false)
      let s := say s!"cb{i} {shown r} {match getRef W r s with | some _ => "live" | none => "dead"}" s
      let s := runOps W gone cs ops s
      if bad then (.error ⟨"Boom", s!"cb{i}"⟩, s) else (.ok (.i 1), s))
def go (j : Json) : Except String Json := do
  let str (j : Json) (k : String) : Except String String := do (← j.getObjVal? k).getStr?
  let bool (j : Json) (k : String) : Except String Bool := do (← j.getObjVal? k).getBool?
  let int (j : Json) (k : String) : Except String Int := do (← j.getObjVal? k).getInt?
  let cs ← (← (← j.getObjVal? "classes").getArr?).mapM fun c => do
    let nm ← match (← (← c.getObjVal? "nm").getArr?).toList with
      | [.str "no"] => pure Name.no | [.str "str", t] => pure (.str (← t.getStr?)) | [.str "int"] => pure .int | [.str "raises"] => pure .raises | _ => .error "name"
    let next ← (← (← c.getObjVal? "next").getArr?).toList.mapM (·.getInt?)
    let bad ← (← (← c.getObjVal? "bad").getArr?).toList.mapM (·.getStr?)
    return Cls.mk (← bool c "wr") (← bool c "call") (← bool c "iter") (← str c "tp") (← str c "full") nm (← int c "hash") bad (← str c "last") (← bool c "truth") (← int c "len") next
  let cbs ← (← (← j.getObjVal? "cbs").getArr?).mapM fun p => do match (← p.getArr?).toList with | [o, .bool b] => return ((← o.getArr?).toList, b) | _ => .error "cb"
  let ops := (← (← j.getObjVal? "ops").getArr?).toList
  let (gone, call) := level cs cbs (cs.size + 3)
  let s := runOps (world cs gone call) gone cs ops { objs := List.range cs.size }
  return Json.mkObj [("ok", .arr (s.log.map .str))]
def handler : Handler := fun fn j => if fn = "run" then some (go j) else none
end PyLean.CoreLibs.Wkr.Diff

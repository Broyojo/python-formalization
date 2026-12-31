import PyLean.DiffCore
import PyLean.CoreLibs.Tva.Real

/-! Difftest of Tva, difftest/corelibs_tva.py. The output is the log of what the outside is asked, with the result of each operation; a value ["r", k] is the result of operation k. -/

namespace PyLean.CoreLibs.Tva.Diff

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt PyLean.CoreLibs.Tva PyLean.CoreLibs.Tva.Real

partial def dec (regs : Array V) (j : Json) : StateT St (Except String) V := do
  match ← liftM j.getArr? with
  | #[.str "none"] => return .none
  | #[.str "nd"] => return .nd
  | #[.str "big"] => return .big
  | #[.str "b", .bool v] => return .b v
  | #[.str "i", n] => return .i (← liftM n.getInt?)
  | #[.str "str", .str s] => return .str s
  | #[.str "sub", .str s] => return .sub s
  | #[.str "ty", .str s] => return .ty s
  | #[.str "o", n] => return .o (← liftM n.getNat?)
  | #[.str "r", n] => return regs.getD (← liftM n.getNat?) .none
  | #[.str "t", l] => do
    let l ← (← liftM l.getArr?).toList.mapM (dec regs)
    modifyGet (newTup l)
  | _ => throw s!"object {j.compress}"
def decOpt (regs : Array V) (j : Json) : StateT St (Except String) (Option V) := do
  if j == .null then return none else return some (← dec regs j)
def decAct (regs : Array V) (j : Json) : StateT St (Except String) Act := do
  match ← liftM j.getArr? with
  | #[.str "exc", .str c] => return .exc c
  | #[.str "val", v] => return .val (← dec regs v)
  | _ => throw "act"
def symOf : String → Cmp | "<" => .lt | "<=" => .le | "==" => .eq | "!=" => .ne | ">" => .gt | _ => .ge
/-- A new type parameter with its fields -/
def fields (x : V) (s : St) : String :=
  let m := show' 6 s ((s.mods.lookup x).getD (.str "typing"))
  let fl (a b c : Bool) := String.ofList ([a, b, c].map fun b => if b then '1' else '0')
  match x with
  | .x _ => let v := tvOf x s; s!"{show' 6 s x} {show' 6 s v.name} {fl v.co v.contra v.infer} {m}"
  | .p _ => let v := (psOf x s).2; s!"{show' 6 s x} {show' 6 s v.name} {fl v.co v.contra v.infer} {m} {show' 6 s (v.bound.getD .none)}"
  | x => show' 6 s x
def go (j : Json) : Except String Json := do
  let arrOf (k : String) : Except String (List Json) := do return (← (← j.getObjVal? k).getArr?).toList
  let mut s : St := {}
  let str? (j : Json) : Option String := match j with | .str t => some t | _ => none
  let mut objs : Array Obj := #[]
  for o in ← arrOf "objs" do
    match ← o.getArr? with
    | #[r, t, b, i, l, e] => do
      let rd (j : Json) : StateT St (Except String) Act := decAct #[] j
      let (b, s1) ← (rd b).run s; let (i, s1) ← (rd i).run s1; let (l, s1) ← (rd l).run s1; let (e, s1) ← (rd e).run s1
      s := s1
      objs := objs.push { repr := str? r, str := str? t, bool := b, index := i, len := l, eq := e }
    | _ => throw "obj"
  let mut evs : Array Ev := #[]
  for o in ← arrOf "evs" do
    match ← o.getArr? with
    | #[l, r] => do
      let (l, s1) ← ((← l.getArr?).toList.mapM (decAct #[])).run s
      s := s1; evs := evs.push ⟨l, str? r⟩
    | _ => throw "ev"
  let mut fs : List (String × Act) := []
  for o in ← arrOf "fns" do
    match ← o.getArr? with
    | #[.str n, a] => do let (a, s1) ← (decAct #[] a).run s; s := s1; fs := (n, a) :: fs
    | _ => throw "fn"
  let (md, s1) ← (decOpt #[] (← j.getObjVal? "module")).run s
  s := s1
  let C : Case := { objs := objs, evs := evs, how := ← (← j.getObjVal? "how").getNat?, fns := fs, module := md }
  let mut regs : Array V := #[]
  for o in ← arrOf "ops" do
    let W := level C 6
    let one : StateT St (Except String) (L X St V × Bool) := do
      match (← liftM o.getArr?).toList with
      | [.str "new", .str k, name, cons, b, d, co, contra, infer] => do
        let name ← dec regs name
        let cons ← (← liftM cons.getArr?).toList.mapM (dec regs)
        let b ← decOpt regs b; let d ← decOpt regs d; let co ← decOpt regs co; let contra ← decOpt regs contra; let infer ← decOpt regs infer
        return (match k with | "tv" => fns.typevarNew W name cons b d co contra infer | "ps" => fns.paramspecNew W name b d co contra infer | _ => fns.tvtNew W name b co contra infer d, true)
      | [.str "make", .str k, name, b, c, d] => do
        let name ← dec regs name
        let ev (j : Json) : Option V := match j.getNat? with | .ok n => some (.f n) | .error _ => none
        return (do
          let x ← (match k with | "tv" => fns.makeTypevar W name (ev b) (ev c) | "ps" => fns.makeParamspec W name | _ => fns.makeTvt W name : L X St V)
          PyLean.CoreLibs.Cvar.step fun s => { s with owners := ([ev b, ev c, ev d].filterMap fun e => match e with | some (.f n) => some (n, x) | _ => none) ++ s.owners }
          match ev d with | some e => fns.setDefault W x e | none => return x, true)
      | [.str "prepare", x, al, a, act] => do
        let x ← dec regs x; let al ← dec regs al; let a ← dec regs a; let act ← decAct regs act
        let C := match al with | .o n => { C with objs := C.objs.modify n fun o => { o with params := act } } | _ => C
        let W := level C 6
        return (match x with | .x _ => fns.typevarPrepare W x al a | .p _ => withS fun s => if (psOf x s).1 = .ty "typing.ParamSpec" then fns.paramspecPrepare W x al a else fns.tvtPrepare W x al a | _ => fail "LEFT OUT" "", false)
      | .str n :: rest => do
        let l ← rest.mapM (decOpt regs)
        let get (i : Nat) : V := (l.getD i .none).getD .none
        let x := get 0; let y := get 1
        let s ← (MonadState.get : StateT St (Except String) St)
        let kind : Nat := match x with | .x _ => 0 | .p _ => (if (psOf x s).1 = .ty "typing.ParamSpec" then 1 else 2) | .at _ => (if (atOf x s).1 = .ty "typing.ParamSpecArgs" then 3 else 4) | .c _ => 5 | .nd => 6 | _ => 7
        let bad : L X St V := fail "LEFT OUT" n
        let only (ks : List Nat) (p : L X St V) : L X St V := if kind ∈ ks then p else bad
        let pick (l : List (L X St V)) : L X St V := l.getD kind bad
        let p : L X St V := match n with
          | "repr" => pick [fns.typevarRepr W x, fns.paramspecRepr W x, fns.tvtRepr W x, fns.argsRepr W x, fns.kwargsRepr W x, fns.constRepr W x, fns.noDefaultRepr W x]
          | "reduce" => pick [fns.typevarReduce W x, fns.paramspecReduce W x, fns.tvtReduce W x, bad, bad, bad, fns.noDefaultReduce W x]
          | "default" => pick [fns.typevarDefault W x, fns.paramspecDefault W x, fns.tvtDefault W x]
          | "evdefault" => pick [fns.typevarEvDefault W x, fns.paramspecEvDefault W x, fns.tvtEvDefault W x]
          | "has" => pick [fns.typevarHasDefault W x, fns.paramspecHasDefault W x, fns.tvtHasDefault W x]
          | "bound" => only [0] (fns.typevarBound W x)
          | "cons" => only [0] (fns.typevarConstraints W x)
          | "evbound" => only [0] (fns.typevarEvBound W x)
          | "evcons" => only [0] (fns.typevarEvConstraints W x)
          | "mro" => pick [fns.typevarMro W x y, fns.paramspecMro W x y, fns.tvtMro W x y, fns.argsMro W x y, fns.kwargsMro W x y]
          | "subst" => pick [fns.typevarSubst W x y, fns.paramspecSubst W x y, fns.tvtSubst W x y]
          | "or" => if kind ≤ 1 || (match y with | .x _ => true | .p _ => decide ((psOf y s).1 = .ty "typing.ParamSpec") | _ => false : Bool) then fns.makeUnion W x y else bad
          | "iter" => only [2] (fns.unpackIter W x)
          | "args" => only [1] (fns.paramspecArgs W x)
          | "kwargs" => only [1] (fns.paramspecKwargs W x)
          | "mkargs" => fns.argsNew W W.argsType x
          | "mkkwargs" => fns.kwargsNew W W.kwargsType x
          | "cmp" => only [3, 4] (fns.attrCompare W x y (symOf (textOf (get 2))))
          | "call" => only [5] (fns.constCall W x (l.drop 2 |>.filterMap id) (if y = .none then [] else [(.str "k", y)]))
          | "ndnew" => fns.noDefaultNew W (l.drop 1 |>.filterMap id) (if x = .none then [] else [(.str "k", x)])
          | "pdefault" => fns.paramDefault W x
          | _ => bad
        return (p, false)
      | _ => throw s!"operation {o.compress}"
    let ((p, isNew), s') ← one.run s
    let name := match o.getArrVal? 0 with | .ok (.str t) => t | _ => "?"
    let put (t : String) (s : St) : St := { s with log := s.log.push s!"{name} -> {t}" }
    match p.run 5000 s' with
    | none => s := put "steps" s'; regs := regs.push .none
    | some (.ok v, s1) => s := put (if isNew then fields v s1 else show' 6 s1 v) s1; regs := regs.push v
    | some (.error (.new c m), s1) => s := put (if c = "LEFT OUT" then "left out" else s!"!{c}: {m}") s1; regs := regs.push .none
    | some (.error (.out e), s1) => s := put s!"!{e.cls}: {e.msg}" s1; regs := regs.push .none
  return Json.mkObj [("ok", .arr (s.log.map .str))]
def handler : Handler := fun fn j => if fn = "run" then some (go j) else none
end PyLean.CoreLibs.Tva.Diff

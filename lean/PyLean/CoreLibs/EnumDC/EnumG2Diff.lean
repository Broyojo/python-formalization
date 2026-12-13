import PyLean.CoreLibs.EnumDC.EnumMemberDiff
import PyLean.CoreLibs.EnumDC.EnumG2

/-! Differential-testing cases `enumdc.e2_*` for `EnumG2.lean` and `_dataclass_repr`. -/

namespace PyLean.CoreLibs.EnumDC

open Lean PyLean PyLean.Diff

/-- A value given to `Enum._generate_next_value_`. -/
inductive GV where
  | int (n : Int)
  /-- The `float` `p / 2`. -/
  | half (p : Int)
  | str (s : String)
  | tup (l : List Int)
  /-- An object whose `__lt__` and `__gt__` raise `cls('lt')`. -/
  | lb (cls : String)
  /-- An `object()` with no order and no `+`. -/
  | noord (k : Nat)
  /-- An object ordered by `k` against `int`, `float` and its own kind, whose `+` raises `addCls('add')` and whose
  `repr` raises `ValueError('r')` when `reprBoom`. -/
  | ab (k : Int) (addCls : String) (reprBoom : Bool)
  deriving Inhabited

def gvParent : String → List String
  | "TE" => ["TypeError"]
  | c => builtinParent c

def gvExc (cls msg : String) : PyExc :=
  .named cls (if cls == "KeyError" then s!"'{msg}'" else msg)

def halfRepr (p : Int) : String :=
  let a := p.natAbs
  (if p < 0 then "-" else "") ++ toString (a / 2) ++ (if a % 2 = 1 then ".5" else ".0")

def tupRepr (l : List Int) : String :=
  match l with
  | [x] => s!"({x},)"
  | _ => "(" ++ ", ".intercalate (l.map toString) ++ ")"

def gvRepr : GV → Py String
  | .int n => .ok (toString n)
  | .half p => .ok (halfRepr p)
  | .str s => .ok (String.ofList (strRepr s.toList))
  | .tup l => .ok (tupRepr l)
  | .lb c => .ok s!"<L {c}>"
  | .noord k => .ok s!"<N {k}>"
  | .ab k _ b => if b then .error (.valueError "r") else .ok s!"<A {k}>"

def intLexLt : List Int → List Int → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a = b then intLexLt as bs else decide (a < b)

/-- `bool(a < b)`, the reflected `b > a` included. -/
def gvLt : GV → GV → Py Bool
  | .lb c, _ => .error (gvExc c "lt")
  | _, .lb c => .error (gvExc c "lt")
  | .int a, .int b => .ok (decide (a < b))
  | .int a, .half q => .ok (decide (2 * a < q))
  | .half p, .int b => .ok (decide (p < 2 * b))
  | .half p, .half q => .ok (decide (p < q))
  | .str a, .str b => .ok (strLt a.toList b.toList)
  | .tup a, .tup b => .ok (intLexLt a b)
  | .ab k _ _, .int n => .ok (decide (k < n))
  | .ab k _ _, .half q => .ok (decide (2 * k < q))
  | .ab k _ _, .ab k' _ _ => .ok (decide (k < k'))
  | .int n, .ab k _ _ => .ok (decide (k > n))
  | .half p, .ab k _ _ => .ok (decide (2 * k > p))
  | _, _ => .error (.typeError "~'<' not supported")

def gvSucc : GV → Py GV
  | .int n => .ok (.int (n + 1))
  | .half p => .ok (.half (p + 2))
  | .ab _ c _ => .error (gvExc c "add")
  | _ => .error (.typeError "~unsupported operand type(s) for +")

def gvOps : Ops GV where
  same _ _ := false
  hash _ := .ok 0
  eq _ _ := .ok false
  lt := gvLt
  gt a b := gvLt b a
  asInt v := match v with | .int n => some n | _ => none
  ofInt n := .int n
  succ := gvSucc
  index _ := .ok 0
  bitLength _ := .ok 0
  typeName _ := "object"
  truth _ := .ok true
  repr := gvRepr
  tupleItems _ := none
  excParent := gvParent

def decGV (j : Json) : Except String GV := do
  match j with
  | .num _ => pure (.int (← j.getInt?))
  | .str s => pure (.str s)
  | _ =>
    let a ← j.getArr?
    match ← (a.getD 0 .null).getStr? with
    | "half" => pure (.half (← (a.getD 1 .null).getInt?))
    | "tup" => pure (.tup (← (← (a.getD 1 .null).getArr?).toList.mapM (·.getInt?)))
    | "lb" => pure (.lb (← (a.getD 1 .null).getStr?))
    | "noord" => pure (.noord (← (a.getD 1 .null).getNat?))
    | "ab" => pure (.ab (← (a.getD 1 .null).getInt?) (← (a.getD 2 .null).getStr?) (← (a.getD 3 .null).getBool?))
    | s => throw s!"unknown value {s}"

def gvJ : GV → Json
  | .int n => toJson n
  | v => toJson ((gvRepr v).toOption.getD "?")

/-- An `Env` over the kinds of a class `__dict__` value: `"pf"` (an `enum.property` with an `fget`), `"pn"` (one
whose `fget` is `None`), anything else (not an `enum.property`). -/
def kindEnv : Env Unit String where
  repr _ := pure []
  str _ := pure []
  truth _ := pure true
  call _ _ := pure "None"
  hash _ := pure 0
  getattr o _ := pure (if o == "pf" then "f" else "None")
  getitem _ _ := pure "None"
  isNone o := o == "None"
  asStr _ := none
  asInt _ := none
  ofStr s := String.ofList s
  tupleItems _ := none
  excParent := builtinParent

def strsJ (l : List (List Char)) : Json := toJson (l.map String.ofList)

def decStrs (j : Json) : Except String (List (List Char)) := do
  pure ((← j.getArr?).toList.filterMap fun x => (x.getStr?.toOption.map String.toList))

def runE2 (fn : String) (j : Json) : Except String Json := do
  match fn with
  | "e2_gen" =>
    let vals ← (← (← field j "vals").getArr?).toList.mapM decGV
    let start ← decGV (← field j "start")
    pure (encPy gvJ (enumGenerateG gvOps start vals))
  | "e2_dcrepr" =>
    let attrs ← decAttrs j
    let E : Env Unit DO := doEnv attrs
    let dcf : PyS Unit (List (List Char × DO)) ← match ← field j "fields" with
      | .str _ => pure (throw (.named "KeyError" "'dcf'"))
      | v => do
        let fs ← (← v.getArr?).toList.mapM fun p => do
          pure ((← (← p.getArrVal? 0).getStr?).toList, ← decDO (← p.getArrVal? 1))
        pure (pure fs)
    pure (strJ (runS (dataclassRepr E (.a (.ref 0)) dcf)))
  | "e2_dir" =>
    let mixin ← getBool j "mixin"
    let od ← decStrs (← field j "objdir")
    let inst ← decStrs (← field j "inst")
    let members ← decStrs (← field j "members")
    let mro ← (← (← field j "mro").getArr?).toList.mapM fun d => do
      (← d.getArr?).toList.mapM fun p => do
        pure ((← (← p.getArrVal? 0).getStr?).toList, ← (← p.getArrVal? 1).getStr?)
    let dv : DirView Unit String :=
      { mixin := mixin, objectDir := pure od, instDict := pure inst, memberKeys := members, mro := mro,
        isProp := fun k => pure (k == "pf" || k == "pn") }
    pure (encPy strsJ (runS (enumDir kindEnv dv)))
  | _ => throw s!"unknown fn enumdc.{fn}"

end PyLean.CoreLibs.EnumDC

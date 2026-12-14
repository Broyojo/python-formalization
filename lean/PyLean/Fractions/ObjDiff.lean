import PyLean.DiffCore
import PyLean.Fractions.Obj

/-! Differential-testing handler for the object-level `fractions` cases (`"fn": "o_*"`).

The Python side (`difftest/fractions_diff.py`, `o_gen`) builds the operands, asks every
object the model does not compute every question the source can ask (`"objs"`), and
records the class calls and operators the model leaves to the operand (`"calls"`,
`"binops"`). The runtime below answers from those tables without touching the state, so
the case checks the model's dispatch, order, and the objects it allocates. Classes:
`0 Fraction`, `1 Sub`, `2 Abs1` (abstract `aa`, `zz`), `3 Abs2` (abstract `zz`), `4 RC`
(defines `_richcmp`, returning `'rc:' + op.__name__`). -/

namespace PyLean.Fractions.Obj

open Lean PyLean PyLean.Diff PyLean.Binary64

def harness {α : Type} (msg : String) : M α := throw (.named "HarnessError" msg)

def hexDigit (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else none

def jInt (j : Json) : Option Int :=
  match j.getInt? with
  | .ok i => some i
  | .error _ => do
    let s ← (j.getObjVal? "hex").toOption >>= (·.getStr?.toOption)
    let (neg, body) := match s.toList with
      | '-' :: r => (true, r)
      | r => (false, r)
    let v ← (body.drop 2).foldlM (fun (acc : Nat) c => (hexDigit c).map (acc * 16 + ·)) 0
    return if neg then -(v : Int) else v

def jIntOut (i : Int) : Json :=
  if i.natAbs ≥ 10 ^ 1000 then
    Json.mkObj [("hex", toJson (String.ofList
      ((if i < 0 then ['-'] else []) ++ ['0', 'x'] ++ Nat.toDigits 16 i.natAbs)))]
  else toJson i

def excOf (cls msg : String) : PyExc :=
  match cls with
  | "TypeError" => .typeError msg
  | "ValueError" => .valueError msg
  | "OverflowError" => .overflowError msg
  | "ZeroDivisionError" => .zeroDivisionError msg
  | c => .named c msg

def jDec (j : Json) : Option PyLean.Decimal.Dec := do
  let a ← j.getArr?.toOption
  match (a[0]? >>= (·.getStr?.toOption)) with
  | some "inf" => return .inf ((← a[1]?).getNat?.toOption == some 1)
  | some "nan" =>
    return .nan ((← a[1]?).getNat?.toOption == some 1) (← (← a[2]?).getBool?.toOption)
      (← (← a[3]?).getNat?.toOption)
  | some "fin" =>
    return .fin ((← a[1]?).getNat?.toOption == some 1) (← (← a[2]?).getNat?.toOption)
      (← (← a[3]?).getInt?.toOption)
  | _ => none

/-- An object Python could not name travels as `{"opaque": type name}`; the harness carries it as
a tagged string. -/
def opaqueTag : List Char := "\x00opaque:".toList

def encDec : PyLean.Decimal.Dec → Json
  | .fin neg c e => Json.arr #[toJson "fin", toJson (if neg then 1 else 0), toJson c, toJson e]
  | .inf neg => Json.arr #[toJson "inf", toJson (if neg then 1 else 0)]
  | .nan neg sig p => Json.arr #[toJson "nan", toJson (if neg then 1 else 0), toJson sig, toJson p]

/-- A value that is not a new Fraction (keys, answers without allocation). -/
partial def jVal (j : Json) : Option Val :=
  match j with
  | .null => some .none
  | .str "NI" => some .notImpl
  | _ =>
    match j.getObjVal? "int", j.getObjVal? "bool", j.getObjVal? "float", j.getObjVal? "str",
        j.getObjVal? "cls", j.getObjVal? "obj", j.getObjVal? "dec", j.getObjVal? "pair",
        j.getObjVal? "frac" with
    | .ok i, _, _, _, _, _, _, _, _ => (jInt i).map .int
    | _, .ok b, _, _, _, _, _, _, _ => b.getBool?.toOption.map .bool
    | _, _, .ok f, _, _, _, _, _, _ => f.getNat?.toOption.map (.float ∘ F64.ofBits)
    | _, _, _, .ok s, _, _, _, _, _ => s.getStr?.toOption.map (.str ∘ String.toList)
    | _, _, _, _, .ok c, _, _, _, _ => c.getNat?.toOption.map .cls
    | _, _, _, _, _, .ok o, _, _, _ => o.getNat?.toOption.map .obj
    | _, _, _, _, _, _, .ok d, _, _ => (jDec d).map .dec
    | _, _, _, _, _, _, _, .ok p, _ => do
      let a ← p.getArr?.toOption
      return .pair (← jVal (← a[0]?)) (← jVal (← a[1]?))
    | _, _, _, _, _, _, _, _, .ok _ => do
      let i ← (j.getObjVal? "id").toOption >>= (·.getNat?.toOption)
      return .frac i
    | _, _, _, _, _, _, _, _, _ =>
      match j.getObjVal? "opaque" with
      | .ok (.str n) => some (.str (opaqueTag ++ n.toList))
      | _ => none

def clsNames : List String := ["Fraction", "Sub", "Abs1", "Abs2", "RC"]

def clsIndex (name : String) : Option Nat := clsNames.idxOf? name

/-- A value from Python, allocating a Fraction that the answer created. -/
def valM (j : Json) : M Val := do
  match j.getObjVal? "frac", j.getObjVal? "id" with
  | .ok f, .ok (.str "new") =>
    let some a := f.getArr?.toOption | harness "frac"
    let some c := (a[0]? >>= (·.getStr?.toOption)) >>= clsIndex | harness "frac class"
    let some n := a[1]? >>= jVal | harness "frac num"
    let some d := a[2]? >>= jVal | harness "frac den"
    let w ← get
    set { w with fracs := w.fracs ++ [({ cls := c, num := n, den := d } : FObj)] }
    return .frac w.fracs.length
  | _, _ =>
    match jVal j with
    | some v => return v
    | none => harness s!"value {j.compress}"

/-- `{"ok": v}` or `{"exc": cls, "msg": m}`, then `k` on the value. -/
def answerM {α : Type} (j : Json) (k : Json → M α) : M α := do
  match j.getObjVal? "exc", j.getObjVal? "msg" with
  | .ok (.str cls), .ok (.str msg) => throw (excOf cls msg)
  | _, _ =>
    match j.getObjVal? "ok" with
    | .ok v => k v
    | .error _ => harness s!"answer {j.compress}"

def jBool (j : Json) : M Bool :=
  match j.getBool? with
  | .ok b => return b
  | .error _ => harness "bool"

def jStr (j : Json) : M (List Char) :=
  match j.getStr? with
  | .ok s => return s.toList
  | .error _ => harness "str"

structure Case where
  objs : Array Json
  calls : Array Json
  binops : Array Json
  reprs : Array Json

def Case.obj (cs : Case) (o : Nat) (key : String) : Json :=
  ((cs.objs[o]?).getD .null).getObjValD key

def opName : Op → String
  | .lt => "lt" | .gt => "gt" | .le => "le" | .ge => "ge"

def bopName : BOp → String
  | .mul => "mul" | .pow => "pow" | .eq => "eq" | .ge => "ge" | .cmp op => opName op

/-- Look a call or operator up by its key. -/
def lookup (tbl : Array Json) (key : Json → Bool) : M Val := do
  match tbl.toList.find? (fun e => match e.getArr? with
      | .ok a => key ((a[0]?).getD Json.null)
      | .error _ => false) with
  | some e =>
    let a : Array Json := (e.getArr?.toOption).getD #[]
    answerM ((a[1]?).getD Json.null) valM
  | none => harness "no table entry"

def Case.rt (cs : Case) : Rt where
  cls c := {
    name := ((clsNames[c]?).getD "?").toList
    metaName := "ABCMeta".toList
    abstract := if c = 2 then ["aa".toList, "zz".toList] else if c = 3 then ["zz".toList] else []
    call := fun args => lookup cs.calls fun k => match k.getArr? with
      | .ok #[cj, aj] => cj.getNat?.toOption == some c &&
          (match aj.getArr? with
           | .ok xs => xs.toList.map jVal == args.map some
           | .error _ => false)
      | _ => false }
  richcmpOf w i := match w.fracs[i]? with
    | some o => if o.cls = 4 then some (fun _ op => pure (.str ("rc:" ++ opName op).toList)) else none
    | none => none
  isRational o := answerM (cs.obj o "isRational") jBool
  isIntegral o := answerM (cs.obj o "isIntegral") jBool
  floatOf o := answerM (cs.obj o "floatOf") fun v => match v with
    | .null => pure none
    | v => match v.getNat? with
      | .ok b => pure (some (F64.ofBits b))
      | .error _ => harness "floatOf"
  isDecimal o := answerM (cs.obj o "isDecimal") jBool
  isType o := answerM (cs.obj o "isType") jBool
  hasRatio o := answerM (cs.obj o "hasRatio") jBool
  ratio o := answerM (cs.obj o "ratio") fun v => do
    match v.getObjVal? "noniter", v.getObjVal? "items" with
    | .ok (.str tn), _ => pure (.error tn.toList)
    | _, .ok (.arr xs) => pure (.ok (← xs.toList.mapM valM))
    | _, _ => harness "ratio"
  numerator o := answerM (cs.obj o "numerator") valM
  denominator o := answerM (cs.obj o "denominator") valM
  typeName o := match (cs.obj o "typeName").getStr? with
    | .ok s => s.toList
    | .error _ => []
  repr v := match v with
    | .obj o => answerM (cs.obj o "repr") jStr
    | v => do
      match cs.reprs.toList.find? (fun e => match e.getArr? with
          | .ok a => jVal ((a[0]?).getD Json.null) == some v
          | .error _ => false) with
      | some e => answerM ((((e.getArr?.toOption).getD #[])[1]?).getD .null) jStr
      | none => harness "repr"
  str v := match v with
    | .obj o => answerM (cs.obj o "str") jStr
    | _ => harness "str"
  truth v := match v with
    | .obj o => answerM (cs.obj o "truth") jBool
    | _ => harness "truth"
  toInt v := match v with
    | .obj o => answerM (cs.obj o "toInt") fun j => match jInt j with
      | some i => pure i
      | none => harness "toInt"
    | _ => harness "toInt"
  unary u v := match v with
    | .obj o => answerM (cs.obj o (match u with | .neg => "neg" | .abs => "abs")) valM
    | _ => harness "unary"
  binary b x y := lookup cs.binops fun k => match k.getArr? with
    | .ok #[nj, xj, yj] => nj.getStr?.toOption == some (bopName b) && jVal xj == some x && jVal yj == some y
    | _ => false
  ctor2 _ _ := harness "ctor2"

/-- The output encoding of a value (`encv` on the Python side). `nIn` Fractions were
inputs; any later one is new. -/
def encOut (rt : Rt) (w : W) (nIn : Nat) : Nat → Val → Json
  | 0, _ => .null
  | f + 1, v => match v with
    | .none => .null
    | .notImpl => .str "NI"
    | .bool b => Json.mkObj [("bool", toJson b)]
    | .int n => Json.mkObj [("int", jIntOut n)]
    | .float x => Json.mkObj [("float", toJson x.bits)]
    | .str s =>
      if s.take opaqueTag.length == opaqueTag then
        Json.mkObj [("opaque", toJson (String.ofList (s.drop opaqueTag.length)))]
      else Json.mkObj [("str", toJson (String.ofList s))]
    | .dec d => Json.mkObj [("dec", encDec d)]
    | .pair a b => Json.mkObj [("pair", Json.arr #[encOut rt w nIn f a, encOut rt w nIn f b])]
    | .cls c => Json.mkObj [("cls", toJson c)]
    | .obj o => Json.mkObj [("obj", toJson o)]
    | .frac i => match w.fracs[i]? with
      | some o => Json.mkObj [("frac", Json.arr #[toJson (String.ofList (rt.cls o.cls).name),
          encOut rt w nIn f o.num, encOut rt w nIn f o.den]),
          ("id", if i < nIn then toJson i else toJson "new")]
      | none => .null

def runCase (fn : String) (j : Json) : Except String Json := do
  let cs : Case := {
    objs := ((j.getObjValD "objs").getArr?.toOption).getD #[]
    calls := ((j.getObjValD "calls").getArr?.toOption).getD #[]
    binops := ((j.getObjValD "binops").getArr?.toOption).getD #[]
    reprs := ((j.getObjValD "reprs").getArr?.toOption).getD #[] }
  let rt := cs.rt
  let D := if (j.getObjValD "cdec").getBool?.toOption == some true then DecTwin.c else DecTwin.py
  let c := ((j.getObjValD "cls").getNat?.toOption).getD 0
  let inputs := ((j.getObjValD "inputs").getArr?.toOption).getD #[]
  -- allocate the inputs in order
  let setup : M (List (String × Val)) := inputs.toList.mapM fun e => do
    let a : Array Json := (e.getArr?.toOption).getD #[]
    let k := (((a[0]?).getD Json.null).getStr?.toOption).getD ""
    let v := (a[1]?).getD Json.null
    match v.getObjVal? "newfrac" with
    | .ok (.arr #[cj, nj, dj]) =>
      let some cl := cj.getNat?.toOption | harness "newfrac"
      let some n := jVal nj | harness "newfrac num"
      let some d := jVal dj | harness "newfrac den"
      let w ← get
      set { w with fracs := w.fracs ++ [({ cls := cl, num := n, den := d } : FObj)] }
      return (k, .frac w.fracs.length)
    | _ => return (k, ← valM v)
  let prog : M Json := do
    let vs ← setup
    let nIn := (← get).fracs.length
    let get? (k : String) : Val := ((vs.find? (·.1 == k)).map (·.2)).getD .none
    let selfIdx : Nat := match get? "self" with
      | .frac i => i
      | _ => 0
    let x := get? "x"
    let out (r : Val) : M Json := do return encOut rt (← get) nIn 4 r
    match fn with
    | "o_from_number" => out (← fromNumber rt D c x)
    | "o_from_float" => out (← fromFloat rt c x)
    | "o_from_decimal" => out (← fromDecimal rt D c x)
    | "o_fci" => out (← fromCoprimeInts rt c (get? "n") (get? "d"))
    | "o_repr" => return toJson (String.ofList (← reprF rt selfIdx))
    | "o_bool" => out (← boolF rt selfIdx)
    | "o_reduce" => out (← reduceF selfIdx)
    | "o_copy" => out (← copyF rt selfIdx)
    | "o_deepcopy" => out (← deepcopyF rt selfIdx (.obj 99))
    | "o_pos" => out (← posF rt selfIdx)
    | "o_neg" => out (← negF rt selfIdx)
    | "o_abs" => out (← absF rt selfIdx)
    | "o_cmp" =>
      let op : Op := match (j.getObjValD "op").getStr?.toOption with
        | some "gt" => .gt | some "le" => .le | some "ge" => .ge | _ => .lt
      let f := match op with | .lt => ltF | .gt => gtF | .le => leF | .ge => geF
      out (← f rt selfIdx x)
    | "o_rpow" => out (← rpow rt selfIdx x (get? "modulo"))
    | other => harness s!"unknown fn {other}"
  match prog ⟨[], 0⟩ with
  | .ok r _ => return Json.mkObj [("ok", r)]
  | .error e _ => return Json.mkObj [("exc", toJson e.className), ("msg", toJson e.message)]

end PyLean.Fractions.Obj

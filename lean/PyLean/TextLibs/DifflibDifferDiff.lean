import PyLean.DiffCore
import PyLean.TextLibs.DifflibGenDiff
import PyLean.TextLibs.DifflibFancy

/-! `difflib.differ` difftest cases: the methods of `Differ`, `ndiff`, `restore` and `IS_LINE_JUNK` on scripted objects, and
`difflib.fancy` cases: `_fancy_replace`, `compare` and `ndiff` on `str` lines with scripted filters; see
`difftest/textlibs_diff.py`. -/

namespace PyLean.TextLibs.Difflib.DifferDiff

open Lean PyLean PyLean.Diff
open PyLean.CoreLibs.Functools.Eff (EM raise)
open GenDiff (Log ask strOf optOf exJ)

/-- A line: its text, what `str()` answers, whether it has a hash, and what `linejunk` answers; `none` raises. -/
structure DLine where
  s : Str
  str : Option Str
  h : Bool
  j : Option Bool
  deriving Inhabited

def drive (k : Nat) (g : Prog Log Str) : Json :=
  let r := g.runs k []
  let last := (r.getLast?.map (·.2)).getD []
  Json.arr #[Json.arr (r.map fun y => Json.arr #[match y.1 with
    | .ok none => Json.null
    | .ok (some t) => Json.arr (t.map toJson).toArray
    | .error e => exJ e, toJson y.2.length]).toArray, toJson last]

def arrOf (j : Json) (k : String) : Except String (List Json) := return (← (← field j k).getArr?).toList

def isStrJ (j : Json) (s : String) : Bool := match j with
  | .str t => t == s
  | _ => false

def runJunk (j : Json) : Except String Json := do
  let l ← arrOf j "line"
  let kind ← (l.headD .null).getStr?
  let x := l.getD 1 .null
  let strip : EM Log ChArg ← match kind with
    | "str" => do let t ← strOf x; pure (pure (.str (stripS t)))
    | "bytes" => pure (pure (.other "bytes"))
    | "int" => pure (raise (.named "AttributeError" "'int' object has no attribute 'strip'"))
    | _ => match x with
      | .null => pure (ask "strip" none)
      | .str ty => pure (ask "strip" (some (.other ty)))
      | t => do let t ← strOf t; pure (ask "strip" (some (.str t)))
  let p ← field j "pat"
  let pat : Option (Unit → EM Log (Option Unit)) :=
    if isStrJ p "-" || isStrJ p "none" then none
    else if p.isNull then some fun _ => ask "pat" none
    else some fun _ => ask "pat" (some (if isStrJ p "None" then none else some ()))
  let r := lineJunkM (fun _ => strip) () pat []
  return Json.arr #[match r.1 with | .ok b => toJson b | .error e => exJ e, toJson r.2]

/-- `int(which)` and `repr(which)` of a value that runs no code. -/
def plainWhich (j : Json) : Except String (Py Int × String) := do
  match j with
  | .bool b => return (.ok (if b then 1 else 0), if b then "True" else "False")
  | .str s => match s with
    | "1" | "+1" => return (.ok 1, "")
    | " 2 " => return (.ok 2, "")
    | _ => return (.error (.valueError s!"invalid literal for int() with base 10: '{s}'"), "")
  | .num n =>
    if n.exponent == 0 then return (.ok n.mantissa, toString n.mantissa)
    else return (.ok (n.mantissa / 10 ^ n.exponent), toString n)
  | _ => throw "which"

def runRestore (j : Json) : Except String (Prog Log Str) := do
  let w ← field j "which"
  let rOk ← getBool j "repr"
  let (int, repr) : EM Log Int × EM Log String ← match w with
    | .arr a => do
      let k ← (a.getD 0 .null).getStr?
      let int : EM Log Int ← match k with
        | "int" => do let i ← (a.getD 1 .null).getInt?; pure (ask "int" (some i))
        | "KeyError" => pure fun l => (.error (.keyError "'int'"), l ++ ["int"])
        | _ => pure (ask "int" none)
      pure (int, ask "repr" (if rOk then some "R" else none))
    | w => do
      let (i, r) ← plainWhich w
      pure (fun s => (i, s), pure r)
  let items ← arrOf j "items"
  let bad : List Json := []
  let delta : Prog Log (List Json) ← items.foldrM (fun x g => do
    let l := (← x.getArr?).toList
    let y : Prog Log (List Json) := if isStrJ (l.headD .null) "raise" then .fail (.valueError "next") else .yield l g
    return .act (ask "next" (some ())) fun _ => y) (.act (ask "next" (some bad)) fun _ => .done)
  let iterOk ← getBool j "iter"
  let str (x : Json) : Option Str := (strOf x).toOption
  let W : RestW Log (List Json) Str := {
    int, repr
    delta := ask "iter" (if iterOk then some delta else none)
    cut := fun l => match (l.headD .null).getStr?.toOption with
      | some "str" => pure ((str (l.getD 1 .null)).map (·.take 2))
      | some "bytes" => pure none
      | some "int" => raise (.typeError "'int' object is not subscriptable")
      | _ => match l.getD 1 .null with
        | .null => ask "cut" none
        | x => ask "cut" (some (str x))
    tail := fun l => match (l.headD .null).getStr?.toOption with
      | some "str" => pure (((str (l.getD 1 .null)).getD []).drop 2)
      | _ => match l.getD 2 .null with
        | .null => ask "tail" none
        | x => ask "tail" (str x) }
  return restoreM W

def runDiffer (j : Json) : Except String Json := do
  let ok (x : Json) : Json := encPy (fun (x : Json) => x) (.ok x)
  let f ← getStr j "f"
  let k ← getNat j "k"
  match f with
  | "junk" => return ok (← runJunk j)
  | "restore" => return ok (drive k (← runRestore j))
  | "qformat" =>
    match ← (← arrOf j "args").mapM strOf with
    | [a, b, s, t] => return ok (drive k (Prog.ofList (qformat a b s t)))
    | _ => throw "qformat"
  | _ =>
    let lines ← (← (← field j "lines").getArr?).mapM fun x => do
      return ({ s := ← strOf (← field x "s"), str := ← optOf strOf (← field x "str"), h := ← getBool x "h",
                j := ← optOf Json.getBool? (← field x "j") } : DLine)
    let line (i : Nat) : DLine := lines.getD i default
    let a ← strOf (← field j "a")
    let b ← strOf (← field j "b")
    let str : Nat → EM Log Str := fun i => ask s!"str {i}" (line i).str
    let bad ← getBool j "bad"
    let W (cj : Option (Nat → EM Log Bool)) : CmpW Log Nat := {
      ops := {
        hash i := if (line i).h then .ok 0 else .error (.valueError "hash")
        eq x y := .ok ((line x).s == (line y).s)
        same x y := x == y }
      str
      fancy := fun _ alo ahi _ blo bhi => .act (ask s!"fancy {alo} {ahi} {blo} {bhi}" (some ())) fun _ =>
        .yield (match cj with
          | none => toStr "none"
          | some g => [32, 9, 120, 10].map fun ch => match (g ch []).1 with
            | .ok true => 49
            | _ => 48) (if bad then .act (ask "fancy" (none : Option Unit)) fun _ => .done else .yield (toStr "F") .done) }
    let ljJ ← field j "lj"
    let cjJ ← field j "cj"
    let lj : Option (Option (Nat → EM Log Bool)) :=
      if ljJ.isNull then some none else if isStrJ ljJ "-" then none else some (some fun i => ask s!"junk {i}" (line i).j)
    let cj : Option (Option (Nat → EM Log Bool)) :=
      if cjJ.isNull then some none else if isStrJ cjJ "-" then none else some (some fun ch => pure (ch == 120))
    match f with
    | "compare" => return ok (drive k (compareM (W (cj.getD none)) (lj.getD none) a b))
    | "ndiff" => return ok (drive k (ndiffM W a b lj cj))
    | _ =>
      let ar ← strOf (← field j "ar")
      let br ← strOf (← field j "br")
      let (alo, ahi, blo, bhi) := (ar.getD 0 0, ar.getD 1 0, br.getD 0 0, br.getD 1 0)
      match f with
      | "dump" => return ok (drive k (dumpM str (← strOf (← field j "tag")) a alo ahi))
      | "plain" => return ok (drive k (plainM str a alo ahi b blo bhi))
      | _ => return ok (drive k (helperM str a alo ahi b blo bhi))

/-- A filter: it logs its call, raises at call `boom`, and answers whether `x` is in `yes`, the other way round at every call
whose number is a multiple of `flip`. -/
def filterOf (name : String) (key : Nat → String) (j : Json) : Except String (Nat → EM Log Bool) := do
  let yes ← strOf (← field j "yes")
  let boom ← optOf Json.getNat? (← field j "boom")
  let flip ← getNat j "flip"
  return fun x l =>
    let n := l.length
    (if boom = some n then .error (.valueError s!"{name} {n}") else .ok (yes.contains x != (flip != 0 && n % flip == 0)), l ++ [s!"{name} {key x}"])

def runFancy (j : Json) : Except String Json := do
  let k ← getNat j "k"
  let lines ← (← (← field j "lines").getArr?).mapM strOf
  let text (i : Nat) : Str := lines.getD i []
  let a ← strOf (← field j "a")
  let b ← strOf (← field j "b")
  let filt (name : String) (key : Nat → String) (x : Json) : Except String (Option (Option (Nat → EM Log Bool))) := do
    if x.isNull then return some none
    if isStrJ x "-" then return none
    return some (some (← filterOf name key x))
  let cj ← filt "char" toString (← field j "cj")
  let lj ← filt "line" toString (← field j "lj")
  let g ← match ← getStr j "f" with
    | "fancy" => do
      let r ← strOf (← field j "r")
      pure (fancyM (cj.getD none) text a (r.getD 0 0) (r.getD 1 0) b (r.getD 2 0) (r.getD 3 0))
    | "compare" => pure (compareF (cj.getD none) (lj.getD none) text a b)
    | _ => pure (ndiffF text a b lj cj)
  return encPy (fun (x : Json) => x) (.ok (drive k g))

end PyLean.TextLibs.Difflib.DifferDiff

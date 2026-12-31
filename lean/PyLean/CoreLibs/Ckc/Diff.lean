import PyLean.DiffCore
import PyLean.CoreLibs.Ckc.Model

/-! Difftest of Ckc, difftest/corelibs_ckc.py. A constant is a value, and what has no equality of its own (a NaN, a list, an object of a subclass) has a number that says which one it is. -/

namespace PyLean.CoreLibs.Ckc.Diff
open Lean PyLean PyLean.Diff
open PyLean.CoreLibs.Flp (T cs)
abbrev J := Except String
/-- An object is its text; equal texts of the same kind are equal objects. -/
abbrev O := String
/-- A frozenset: the texts of its keys, each once, in order -/
abbrev K := Key O (List String)
partial def showKey : K → String
  | .same o => s!"same {o}"
  | .typed o t => s!"typed {o} {match t with | none => "-" | some .none => "None" | some .false => "False" | some .true => "True"}"
  | .tuple l o => s!"tuple [{", ".intercalate (l.map showKey)}] {o}"
  | .fset f o => s!"frozenset [{", ".intercalate f}] {o}"
  | .slice a b c o => s!"slice [{showKey a}, {showKey b}, {showKey c}] {o}"
  | .id o => s!"id {o}"
/-- Equality of keys, for objects that are equal when they have one text; 0.0 and -0.0 have two texts and are equal. -/
partial def eqKey : K → K → Bool
  | .same a, .same b => a = b
  | .typed a t, .typed b u => a.replace "-0.0" "0.0" = b.replace "-0.0" "0.0" && decide (t = u)
  | .tuple l _, .tuple r _ => l.length = r.length && (l.zip r).all fun p => eqKey p.1 p.2
  | .fset f _, .fset g _ => f == g
  | .slice a b c _, .slice a' b' c' _ => eqKey a a' && eqKey b b' && eqKey c c'
  | .id a, .id b => a = b
  | _, _ => false
def sorted (l : List String) : List String := (l.toArray.qsort (fun a b => cs a < cs b)).toList
structure Name where
  text : String
  /-- of a str of a class of its own: its number, and the answer of __eq__ and of __hash__ -/
  own : Option (Nat × String × String)
partial def const (j : Json) : J (Const O) := do
  let a ← j.getArr?
  let k ← (← ofJ a[0]?).getStr?
  let text ← (← ofJ a[1]?).getStr?
  match k with
  | "one" => return .one text
  | "typed" => return .typed text
  | "float" => return .float text (← bits (← ofJ a[2]?))
  | "complex" => return .complex text (← bits (← ofJ a[2]?)) (← bits (← ofJ a[3]?))
  | "tuple" => return .tuple text (← (← (← ofJ a[2]?).getArr?).toList.mapM const)
  | "fset" => return .fset text (← (← (← ofJ a[2]?).getArr?).toList.mapM const)
  | "slice" => return .slice text (← const (← ofJ a[2]?)) (← const (← ofJ a[3]?)) (← const (← ofJ a[4]?))
  | _ => return .other text
where
  ofJ (o : Option Json) : J Json := match o with | some x => pure x | none => throw "short"
  bits (j : Json) : J Dbl := do match (← j.getStr?).toNat? with
    | some n => if h : n < 2 ^ 64 then return ⟨n, h⟩ else throw "bits"
    | none => throw "bits"
def int! (j : Json) (k : String) : J Int := do match (← (← j.getObjVal? k).getStr?).toInt? with | some n => return n | none => throw k
def text (j : Json) (k : String) : J String := do (← j.getObjVal? k).getStr?
def code (j : Json) : J (Code O) := do
  let us ← (← (← j.getObjVal? "units").getArr?).toList.mapM fun u => do match ← u.getArr? with | #[a, b] => return (← a.getNat?, ← b.getNat?) | _ => throw "unit"
  return { name := ← text j "name", consts := ← const (← j.getObjVal? "consts"), names := ← text j "names", localsplusnames := ← text j "locals", linetable := ← text j "linetable", exceptiontable := ← text j "exceptiontable",
           argcount := ← int! j "argcount", posonlyargcount := ← int! j "posonly", kwonlyargcount := ← int! j "kwonly", flags := ← int! j "flags", firstlineno := ← int! j "line", units := us }
/-- An object of the test that logs is "own k answer"; the hashes come with the case. An object is equal to itself without a call, and the __eq__ of the subclass is asked first. -/
def world (caches : List (Nat × Nat)) (hashes : List (O × String)) : World O (List String) String (List String) where
  frozenset ks s := (.ok (sorted (ks.map showKey)).eraseDups, s)
  eq a b s := if a = b then (.ok true, s) else
    let (a, b) := if b.startsWith "own " && !a.startsWith "own " then (b, a) else (a, b)
    if a.startsWith "own " then
      let s := s ++ [s!"eq {a} {b}"]
      match (a.splitOn " ").getD 2 "" with | "yes" => (.ok true, s) | "no" => (.ok false, s) | _ => (.error "raise E", s)
    else (.ok false, s)
  eqKey a b s := (.ok (eqKey a b), s)
  hash o s :=
    let s := if o.startsWith "own " then s ++ [s!"hash {o}"] else s
    let h := (hashes.lookup o).getD "?"
    match h.toInt? with | some n => (.ok n, s) | none => (.error h, s)
  caches op := (caches.lookup op).getD 0
def showAns (r : Except String Ans × List String) : String := s!"{match r.1 with | .error e => e | .ok .notImplemented => "NotImplemented" | .ok (.bool true) => "True" | .ok (.bool false) => "False"} {r.2}"
def go (j : Json) : J Json := do
  let a ← code (← j.getObjVal? "a")
  let b ← code (← j.getObjVal? "b")
  let caches ← (← (← j.getObjVal? "caches").getArr?).toList.mapM fun u => do match ← u.getArr? with | #[a, b] => return (← a.getNat?, ← b.getNat?) | _ => throw "caches"
  let hashes ← (← (← j.getObjVal? "hashes").getArr?).toList.mapM fun u => do match ← u.getArr? with | #[a, b] => return (← a.getStr?, ← b.getStr?) | _ => throw "hashes"
  let W := world caches hashes
  let mut out := #[]
  for op in List.range 6 do out := out.push (showAns (richcompare_ W (some a) (some b) op []))
  out := out.push (showAns (richcompare_ W (some a) (some a) 2 []))
  out := out.push (showAns (richcompare_ W (some a) none 2 []))
  for c in [a, b] do
    let r := hash_ W c []
    out := out.push s!"{match r.1 with | .ok h => toString h | .error e => e} {r.2}"
    out := out.push (match (constantKey_ W c.consts []).1 with | .ok k => showKey k | .error e => e)
  let name := cs (← text j "reprname")
  out := out.push (String.ofList (repr_ name (some (cs (← text j "file"))) (cs "ADDR") a.firstlineno))
  out := out.push (String.ofList (repr_ name none (cs "ADDR") a.firstlineno))
  return Json.mkObj [("ok", .arr (out.map .str))]
def handler : Handler := fun fn j => if fn = "run" then some (go j) else none
end PyLean.CoreLibs.Ckc.Diff

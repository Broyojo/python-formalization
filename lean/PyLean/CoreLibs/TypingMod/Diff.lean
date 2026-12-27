import PyLean.CoreLibs.TypingMod.Forms
import PyLean.CoreLibs.TypingMod.Eval
import PyLean.DiffCore

/-! Difftest of TypingMod, difftest/corelibs_typing_diff.py. An object is a list with a letter first; `env` has the tables of the outside. -/

namespace PyLean.CoreLibs.TypingMod.Diff

open Lean PyLean PyLean.Diff
open PyLean.CoreLibs.Cli (PStr cs)

abbrev D (α : Type) := Except String α
def list {α : Type} (f : Json → D α) (j : Json) : D (List α) := do (← j.getArr?).toList.mapM f
def opt {α : Type} (f : Json → D α) (j : Json) : D (Option α) := match j with | .null => return none | j => return some (← f j)
def nat (j : Json) : D Nat := j.getNat?
def bool (j : Json) : D Bool := j.getBool?
def strJ (j : Json) : D PStr := do pure (cs (← j.getStr?))
def kinds : List (String × Kind) := [("plain", .plain), ("callable", .callable), ("literal", .literal), ("concat", .concat), ("unpack", .unpack)]
partial def ob (j : Json) : D Ob := do
  match (← j.getArr?).toList with
  | [] => .error "ob"
  | t :: l => match (← t.getStr?), l with
    | "c", [n] => return .cls (← nat n)
    | "N", [] => return .none
    | "E", [] => return .ell
    | "s", [s] => return .str (← strJ s)
    | "v", [a, b] => return .val (← nat a) (← nat b)
    | "F", [s] => return .form (← s.getStr?)
    | "S", [s] => return .sga (← s.getStr?)
    | "tv", [n] => return .tv (← nat n)
    | "ps", [n] => return .ps (← nat n)
    | "tvt", [n] => return .tvt (← nat n)
    | "t", [l] => return .tup (← list ob l)
    | "l", [l] => return .lst (← list ob l)
    | "g", [k, o, a, n, i] => return .gen ((kinds.lookup (← k.getStr?)).getD .plain) (← ob o) (← list ob a) (← opt (·.getStr?) n) (← bool i)
    | "a", [o, m] => return .ann (← ob o) (← list ob m)
    | "G", [o, a, s] => return .ga (← ob o) (← list ob a) (← bool s)
    | "u", [a] => return .union (← list ob a)
    | "f", [a, m, o, i, c] => return .fwd (← strJ a) (← opt strJ m) (← opt nat o) (← bool i) (← bool c)
    | s, _ => .error ("ob " ++ s)
def arr (l : List Json) : Json := .arr l.toArray
def sJ (s : PStr) : Json := String.ofList (s.map Char.ofNat)
def oJ {α : Type} (f : α → Json) : Option α → Json
  | none => .null
  | some a => f a
partial def enc : Ob → Json
  | .cls n => arr ["c", n]
  | .none => arr ["N"]
  | .ell => arr ["E"]
  | .str s => arr ["s", sJ s]
  | .val a b => arr ["v", a, b]
  | .form s => arr ["F", s]
  | .sga s => arr ["S", s]
  | .tv n => arr ["tv", n]
  | .ps n => arr ["ps", n]
  | .tvt n => arr ["tvt", n]
  | .tup l => arr ["t", arr (l.map enc)]
  | .lst l => arr ["l", arr (l.map enc)]
  | .gen k o a n i => arr ["g", ((kinds.find? (·.2 = k)).map (·.1)).getD "", enc o, arr (a.map enc), oJ (fun (s : String) => s) n, i]
  | .ann o m => arr ["a", enc o, arr (m.map enc)]
  | .ga o a s => arr ["G", enc o, arr (a.map enc), s]
  | .union a => arr ["u", arr (a.map enc)]
  | .fwd a m o i c => arr ["f", sJ a, oJ sJ m, oJ (fun (n : Nat) => n) o, i, c]
def res {α : Type} (f : α → Json) (r : R α) : Json := match r with
  | .ok a => Json.mkObj [("ok", f a)]
  | .error e => Json.mkObj [("exc", e.1), ("msg", sJ e.2)]
def okJ (j : Json) : Json := Json.mkObj [("ok", j)]
/-- An exception is `{"err": [class, text]}`. -/
def outJ {α : Type} (f : Json → D α) (j : Json) : D (R α) := match j.getObjVal? "err" with
  | .ok e => do match (← e.getArr?).toList with | [a, b] => return .error (← a.getStr?, ← strJ b) | _ => .error "err"
  | .error _ => return .ok (← f j)
/-- `list[x]`, `dict[x]`, `tuple[x]`; `collections.abc.Callable[x]`, _collections_abc.py:473-483; no other class of the test can be subscripted. -/
def classItem (E0 : Nat → PStr) (c : Nat) (x : Ob) : R Ob :=
  if c ∈ [5, 7, 10, 26, 27, 28] then .ok (.ga (.cls c) (items x) false)
  else if c = 4 then match x with
    | .tup [.tup l, r] | .tup [.lst l, r] => .ok (.ga (.cls 4) (l ++ [r]) false)
    | .tup [a, r] => if isParamExpr a then .ok (.ga (.cls 4) [a, r] false) else tErr (cs "~")
    | _ => tErr (cs "Callable must be used as Callable[[arg, ...], result].")
  else tErr (cs "type '" ++ E0 c ++ cs "' is not subscriptable")
def envJ (j : Json) : D Env := do
  let row (j : Json) : D (List Json) := do return (← j.getArr?).toList
  let cl ← list (fun j => do match ← row j with | [a, b, c] => return (← outJ strJ a, ← strJ b, ← opt (list ob) c) | _ => .error "cls") (← field j "cls")
  let vs ← list (fun j => do match ← row j with | [v, t, a, b, c, d, h] => return ((← nat v, ← nat t), ← outJ strJ a, ← outJ strJ b, ← outJ strJ c, ← outJ strJ d, ← opt (fun j => do match ← outJ strJ j with | .error e => return e | _ => .error "hash") h) | _ => .error "val") (← field j "vals")
  let ps ← list (fun j => do match ← row j with | [a, b] => return (← strJ a, ← opt ob b) | _ => .error "par") (← field j "pars")
  let ss ← list (fun j => do match ← row j with | [a, b, c] => return (← strJ a, ← strJ b, ← outJ (fun _ => return ()) c) | _ => .error "str") (← field j "strs")
  let os ← list strJ (← field j "owners")
  let so ← list (fun j => do match ← row j with | [a, b] => return (← a.getStr?, ← ob b) | _ => .error "sga") (← field j "sgas")
  let bad : R PStr := .error ("absent", [])
  let v (a b : Nat) := vs.lookup (a, b)
  let E : Env :=
         { cRep := fun n => ((cl[n]?).map (·.1)).getD bad, cName := fun n => ((cl[n]?).map (·.2.1)).getD [], cPar := fun n => (cl[n]?).bind (·.2.2)
           vRep := fun a b => ((v a b).map (·.1)).getD bad, vStr := fun a b => ((v a b).map (·.2.1)).getD bad, vTr := fun a b => ((v a b).map (·.2.2.1)).getD bad, vCr := fun a b => ((v a b).map (·.2.2.2.1)).getD bad, hashV := fun a b => (v a b).bind (·.2.2.2.2)
           sRep := fun s => ((ss.lookup s).map (·.1)).getD (cs "?"), comp := fun s => ((ss.lookup s).map (·.2)).getD (.error ("absent", [])), pRep := fun n => ((ps[n]?).map (·.1)).getD [], dflt := fun n => (ps[n]?).bind (·.2), oRep := fun n => .ok (os.getD n [])
           sgaO := fun s => (so.lookup s).getD .none
           getitem := classItem fun n => ((cl[n]?).map (·.2.1)).getD []
           orV := fun _ _ => .error ("absent", [])
           noPar := fun n => ("AttributeError", cs "type object '" ++ (((cl[n]?).map (·.2.1)).getD []).drop 9 ++ cs "' has no attribute '__parameters__'") }
  -- `|` with a str, a number, a list, a tuple or `...`: a class, an alias of a class, None and these themselves refuse it; a union, an alias of typing, a type parameter, a form and a ForwardRef call `Union`
  return { E with orV := fun a b => match (if isVal a then b else a) with | .cls _ | .ga .. | .tup _ | .lst _ | .none | .ell | .str _ | .val .. => tErr (cs "~") | _ => unionOf E [a, b] }
def unitJ (_ : Unit) : Json := .null
def argsE (a : Args) : Json := enc a.ob
/-- `ForwardRef.evaluate` of annotationlib for a text that is a name, or one of the texts whose value has no name of the test in it. `main` is the module of the owners. -/
def outerJ (j : Json) : D Outer := do
  let ns (j : Json) : D Ns := list (fun j => do match (← j.getArr?).toList with | [a, b] => return (← strJ a, ← ob b) | _ => .error "ns") j
  let texts ← ns (← field j "texts")
  let blt ← ns (← field j "builtins")
  let main ← ns (← field j "main")
  let m ← ns (← field j "m")
  let own ← list ns (← field j "own")
  let tpsOf (o : Option Nat) : Ns := match o with | some i => own.getD i [] | none => []
  return { resolved := fun a => match a with | .fwd a .. => .ok a | _ => .error ("absent", [])
           modDict := fun n => if n = cs "m" then some m else none
           ownTps := tpsOf
           eval := fun t g l tps f o => match t with
             | .fwd a mod o' _ _ =>
               let o := o <|> o'
               let g := match g with | some g => g | none => match (mod.bind fun n => if n = cs "m" then some m else none) with | some d => d | none => if o.isSome then main else []
               let tp : Ns := match tps with | some l => l.map fun p => ((match p with | .tv 0 => cs "T" | .tv 1 => cs "S" | _ => []), p) | none => tpsOf o
               match texts.lookup a with
               | some v => .ok v
               | none => match (l.getD []).lookup a <|> tp.lookup a <|> g.lookup a <|> blt.lookup a with
                 | some v => .ok v
                 | none => if f = 3 then .ok t else .error ("NameError", cs "name '" ++ a ++ cs "' is not defined")
             | _ => .error ("absent", []) }
def ctxJ (a : Json) : D Ctx := do
  let ns (k : String) : D (Option Ns) := do opt (list fun j => do match (← j.getArr?).toList with | [a, b] => return (← strJ a, ← ob b) | _ => .error "ns") (← field a k)
  return { g := ← ns "g", l := ← ns "loc", tps := ← opt (list ob) (← field a "tps"), guard := ← list strJ (← field a "guard"), fmt := ← opt nat (← field a "fmt"), owner := ← opt nat (← field a "owner"), prefer := ← bool (← field a "prefer") }
def handler (fn : String) (j : Json) : Option (D Json) := some do
  let E ← envJ (← field j "env")
  let a ← field j "a"
  let o (k : String) : D Ob := do ob (← field a k)
  let os (k : String) : D (List Ob) := do list ob (← field a k)
  let b (k : String) : D Bool := do bool (← field a k)
  let m : D (Option PStr) := do opt strJ (← field a "module")
  let w : D (Option Nat) := do opt nat (← field a "owner")
  let lJ (l : List Ob) : Json := arr (l.map enc)
  match fn with
  | "makefwd" => return res enc (makeFwd E (← o "x") { module := ← m, owner := ← w, isArg := ← b "isarg", isCls := ← b "allow" } (← opt (fun j => do return (← opt strJ (← field j "m"), ← opt nat (← field j "o"))) (← field a "parent")))
  | "convert" => return res enc (typeConvert E (← o "x") (← m) (← b "allow") (← w))
  | "check" => return res enc (typeCheck E (← o "x") { msg := ← strJ (← field a "msg"), isArg := ← b "isarg", module := ← m, allow := ← b "allow", owner := ← w })
  | "paramexpr" => return okJ (isParamExpr (← o "x"))
  | "unflatten" => return okJ (shouldUnflatten (← o "o") (← os "l"))
  | "typerepr" => return res sJ (typeRepr E (← o "x"))
  | "repr" => return res sJ (rep E (← o "x"))
  | "collect" => return res lJ (collect E (← b "enforce") (← b "all") (← os "l"))
  | "params" => return okJ (lJ (params E (← o "x")))
  | "checkspec" => return res unitJ (checkSpec E (← outJ strJ (← field a "name")) (← os "ps") (← nat (← field a "n")))
  | "unpackargs" => return res lJ (unpackArgs (← os "l"))
  | "unpackedargs" => return res (oJ lJ) (unpackedArgs (← o "x"))
  | "flatten" => return okJ (lJ (flattenLit (← os "l")))
  | "dedup" => return res (fun r => match r with | .inl l => arr ["dict", lJ l] | .inr l => arr ["list", lJ l]) (dedup (fun a => (hashErr E a).map fun e => (e.1, cs "~")) oeq (← os "l") (← b "fb"))
  | "unpackedtvt" => return okJ (isUnpackedTvt (← o "x"))
  | "typevarlike" => return okJ (isTypeVarLike (← o "x"))
  | "tvsubst" => return res enc (typevarSubst E (← o "x"))
  | "pssubst" => return res enc (paramspecSubst E (← o "x"))
  | "psprep" => return res argsE (paramspecPrepare E (← outJ strJ (← field a "name")) (← os "ps") (← o "self") ⟨← b "islist", ← os "l"⟩)
  | "tvtprep" => return res argsE (tvtPrepare E (← outJ strJ (← field a "name")) (← os "ps") (← o "self") ⟨← b "islist", ← os "l"⟩)
  | "classgetitem" => return res enc (classGetitem E (← nat (← field a "c")) (← o "x"))
  | "getitem" => return res enc (subscript E (← o "x") (← o "i"))
  | "union" => return res enc (unionGet E (← o "x"))
  | "copywith" => return res enc (copyWith E (← o "x") (← os "l"))
  | "eq" => return okJ (peq (← o "x") (← o "y"))
  | "form" => do
    let n ← (← field a "f").getStr?
    let x ← o "x"
    if n ∈ ["NoReturn", "Never", "Self", "LiteralString", "TypeAlias"] then return res enc (notSubscriptable n x)
    else if n ∈ ["ClassVar", "Final"] then return res enc (varForm E n x)
    else if n ∈ ["TypeGuard", "TypeIs", "TypeForm"] then return res enc (oneForm E n x)
    else if n ∈ ["Required", "NotRequired", "ReadOnly"] then return res enc (keyForm E n x)
    else if n = "Unpack" then return res enc (unpackForm E n x)
    else if n = "Optional" then return res enc (optionalForm E n x)
    else if n = "Concatenate" then return res enc (concatForm E n x)
    else if n = "Literal" then return res enc (literalForm E n (items x))
    else if n = "Annotated" then return res enc (annotatedForm E (items x))
    else .error n
  | "sga" => do
    let s : Sga := { origin := ← o "o", nparams := ← (← field a "n").getInt?, name := ← (← field a "name").getStr?, inst := ← b "inst", defaults := ← os "d" }
    let x ← o "x"
    return res enc (if s.name = "Callable" then s.callGetitem E x else if s.name = "Tuple" then s.tupleGetitem E x else s.getitem E x)
  | "reduce" => return res (fun p => arr [enc p.1, enc p.2]) (reduce (← o "x"))
  | "origin" => return okJ (enc (getOrigin E (← o "x")))
  | "args" => return okJ (lJ (getArgs (← o "x")))
  | "strip" => do let x ← o "x"; return res enc (strip E (depth x + 1) x)
  | "mro" => do
    let g ← list ob (← field a "gsub")
    let l ← list (fun j => do match (← j.getArr?).toList with | [a, b] => return (← ob a, ← outJ (opt (list ob)) b) | _ => .error "entries") (← field a "entries")
    return res lJ (aliasMro E (fun x => decide (x ∈ g)) (fun x => (l.lookup x).getD (.ok none)) (← o "x") (← os "l"))
  | "liteq" => return res (fun b => b) (litEq E (← os "l") (← os "m"))
  | "evaltype" => return res enc (evalType E (← outerJ (← field j "outer")) 80 (← o "x") (← ctxJ a) (← opt (fun j => do return (← opt strJ (← field j "m"), ← opt nat (← field j "o"))) (← field a "parent")))
  | "evalfwd" => return res enc (evalFwd E (← outerJ (← field j "outer")) 80 (← o "x") (← ctxJ a))
  | "initsub" => return res lJ (initSub E { sup := ← outJ (fun _ => return ()) (← field a "sup"), orig := ← opt (list ob) (← field a "orig"), inBases := ← b "inb", named := ← b "named", typed := ← b "typed" })
  | "tpcache" => do  -- without `typed` an int is its own key, and another object is in a tuple, so 1 and True are two keys
    let xs ← list (fun j => do match (← j.getArr?).toList with | [v, t, e] => return (← nat v, ← nat t, ← opt (fun j => do match ← outJ strJ j with | .error e => return e | _ => .error "h") e) | _ => .error "x") (← field a "xs")
    let ys ← list (outJ nat) (← field a "ys")
    let ty ← b "typed"
    let st := xs.foldl (fun (st : List (R Nat) × List ((Nat × Nat × Option Er) × Nat) × Nat) x =>
      let r := tpInner (fun x => x.2.2) (fun x y => x.1 = y.1 && (if ty then x.2.1 = y.2.1 else (x.2.1 = 0) = (y.2.1 = 0) : Bool)) (fun k _ => if h : 0 < ys.length then (match ys[k % ys.length]'(Nat.mod_lt _ h) with | .ok v => .ok (v + k) | e => e) else .ok k) st.2.1 st.2.2 x
      (st.1 ++ [r.1], r.2)) ([], [], 0)
    return okJ (arr [arr (st.1.map (res fun (n : Nat) => (n : Json))), (st.2.2 : Json)])
  | "hashable" => return okJ (hashErr E (← o "x")).isNone
  | _ => .error s!"typing.{fn}"
end PyLean.CoreLibs.TypingMod.Diff

import PyLean.CoreLibs.TypingMod.Rows14
import PyLean.CoreLibs.TypingMod.Simple
import PyLean.CoreLibs.TypingMod.Hints
import PyLean.CoreLibs.TypingMod.Proto
import PyLean.CoreLibs.TypingMod.TDict
import PyLean.CoreLibs.TypingMod.NTuple
import PyLean.CoreLibs.TypingMod.Attrs
import PyLean.CoreLibs.TypingMod.Diff

/-! Difftest of the short methods and functions of TypingMod, difftest/corelibs_typing2_diff.py. -/

namespace PyLean.CoreLibs.TypingMod.Diff

open Lean PyLean PyLean.Diff
open PyLean.CoreLibs.Cli (PStr cs)

def kwJ : Json → D Kw := list fun j => do match (← j.getArr?).toList with | [a, b] => return (← strJ a, ← ob b) | _ => .error "kw"
def kwE (k : Kw) : Json := arr (k.map fun p => arr [sJ p.1, enc p.2])
/-- null, or `[caught, class, text]`. -/
def setJ : Json → D Set := opt fun j => do match (← j.getArr?).toList with | [a, b, c] => return (← a.getBool?, ← b.getStr?, ← strJ c) | _ => .error "set"
/-- The names in the order of the test, which sorts them. -/
def sortJ (l : List PStr) : Json := arr ((l.mergeSort fun a b => !(decide (b < a))).map sJ)
def unitOr (j : Json) : D (R Unit) := outJ (fun _ => return ()) j
def lJ (l : List Ob) : Json := arr (l.map enc)
/-- An outcome where an exception is `[caught, class, text]`. -/
def excJ {α : Type} (f : Json → D α) (j : Json) : D (Except Exc α) := do
  match j.getObjVal? "exc" with
  | .ok e => match (← e.getArr?).toList with | [a, b, c] => return .error (← a.getBool?, ← b.getStr?, ← strJ c) | _ => .error "exc"
  | .error _ => return .ok (← f (← field j "ok"))
def pbJ (j : Json) : D PB := do
  return { name := ← strJ (← field j "n"), dict := ← list (fun j => do match (← j.getArr?).toList with | [a, b] => return (← strJ a, ← b.getBool?) | _ => .error "dict") (← field j "d"), ann := ← excJ (list strJ) (← field j "a"), fwd := ← outJ (list strJ) (← field j "f") }
def protoD (E : D Env) (fn : String) (a : Json) : D Json := do
  let b (k : String) := do bool (← field a k)
  let mro := do list pbJ (← field a "mro")
  let rb (k : String) : D (R Bool) := do outJ bool (← field a k)
  let ru (k : String) : D (R Unit) := do unitOr (← field a k)
  let ps (k : String) : D (List PStr) := do list strJ (← field a k)
  let pc : D PC := do
    let w ← ru "wrn"
    let t ← strJ (← field a "text")
    return { isP := ← b "isP", prot := ← b "prot", runtime := ← b "runtime", inherited := ← b "inherited", nonCallable := ← ps "non", hook := ← b "hook", rep := ← outJ strJ (← field a "rep"), reck := ← rb "reck", warn := fun x => if x = t then w else .error ("text", x), ty := ← rb "ty", abc := ← rb "abc" }
  match fn with
  | "pattrs" => return res sortJ (protocolAttrs (← mro))
  | "pnoinit" => do
    let cl ← list unitOr (← field a "call")
    let c : NI := { prot := ← b "prot", init := ← nat (← field a "init"), mro := ← list (opt nat) (← field a "inits"), call := fun n _ _ => cl.getD n (.error ("absent", [])) }
    let r := noInit c [] []
    return okJ (arr [oJ (fun (n : Nat) => (n : Json)) r.1, res unitJ r.2])
  | "pcaller" => do
    let ms ← list (outJ (opt strJ)) (← field a "mod"); let fs ← list (outJ (opt strJ)) (← field a "frame")
    return res (oJ sJ) (callerF (fun n => ms.getD n (.error ("absent", []))) (fun n => fs.getD n (.error ("absent", []))) (← nat (← field a "depth")) (← strJ (← field a "dflt")))
  | "preck" => do
    let d ← nat (← field a "depth"); let r ← outJ (opt strJ) (← field a "r")
    return res (fun b => b) (reckless (fun n => if n = d then r else .error ("absent", [])) d)
  | "plazy" => do
    let r1 := lazyLoad none (← outJ ob (← field a "r1")); let r2 := lazyLoad r1.2 (← outJ ob (← field a "r2"))
    return okJ (arr [res enc r1.1, res enc r2.1])
  | "parg1" => return res unitJ (arg1 (← b "t"))
  | "pnew" => do
    let bs ← list (fun j => do
      let b (k : String) := do bool (← field j k)
      return ({ name := ← strJ (← field j "n"), module := ← strJ (← field j "m"), plain := ← b "plain", isP := ← b "isP", isG := ← b "isG", prot := ← b "prot", rep := ← outJ strJ (← field j "rep") } : Bs)) (← field a "bases")
    let s ← outJ ob (← field a "sup"); let kw ← kwJ (← field a "kw")
    return res enc (metaNew (fun n _ _ k => do pure (.tup [.str n, .tup (k.map (·.2)), ← s])) (← strJ (← field a "n")) bs [] kw)
  | "pinit" => return res (oJ sortJ) (metaInit (← ru "sup") (← b "prot") (← outJ (list strJ) (← field a "attrs")))
  | "psub" => return res (fun b => b) (subCheck (← E) (← pc) (← b "t"))
  | "pinst" => return res (fun b => b) (instCheck (← pc) (← list (fun j => do match (← j.getArr?).toList with | [x, r] => return (← strJ x, ← outJ bool r) | _ => .error "m") (← field a "members")))
  | "phook" => return res (oJ fun (b : Bool) => (b : Json)) (protoHook (← b "own") (← ps "attrs") (← b "sub") (← mro))
  | "pinitsub" => return res (fun (s : Sets) => arr [oJ (fun (b : Bool) => (b : Json)) s.prot, s.inherited, s.hook, s.init]) (protoInitSub (← ru "sup") (← b "own") (← b "base") (← b "runtime") (← b "hasHook") (← b "init"))
  | "prc" => do
    let r := runtimeCheckableR (← E) 7 (← b "generic") (← b "prot") (← outJ strJ (← field a "rep")) (← b "marked") (← list (fun j => do match (← j.getArr?).toList with | [x, r] => return (← strJ x, ← excJ bool r) | _ => .error "m") (← field a "members"))
    return okJ (arr [r.1.runtime, oJ (fun (b : Bool) => (b : Json)) r.1.inherited, oJ sortJ r.1.nonCallable, res (fun (n : Nat) => (n : Json)) r.2])
  | _ => .error s!"typing.{fn}"
def handlerB (fn : String) (j : Json) : Option (D Json) := some do
  let a ← field j "a"
  let s (k : String) := do strJ (← field a k)
  let so (k : String) := do opt strJ (← field a k)
  let b (k : String) := do bool (← field a k)
  let o (k : String) := do ob (← field a k)
  let os (k : String) := do list ob (← field a k)
  let kw (k : String) := do kwJ (← field a k)
  let sf := do let n ← s "f"; return ({ getter := ⟨← s "gn", ← so "gd", 0⟩, name := n, doc := ← so "gd" } : SF)
  let ba := do return ({ origin := ← o "o", name := ← so "name", inst := ← b "inst" } : BA)
  let call (g : Getter) (f : SF) (l : List Ob) : R Ob := .ok (.tup (.str g.name :: .str f.name :: l))
  match fn with
  | "finalinit" => return res unitJ (finalInit (← os "l") (← kw "kw"))
  | "sfinit" => do let f := sfInit ⟨← s "gn", ← so "gd", 0⟩; return okJ (arr [sJ f.name, oJ sJ f.doc])
  | "sfattr" => return res sJ (sfGetattr (← sf) (← s "a"))
  | "sfconst" => do
    let f ← sf
    match ← (← field a "w").getStr? with
    | "mro" => return res lJ (sfMro f (← os "l"))
    | "repr" => return okJ (sJ (sfRepr f))
    | "reduce" => return okJ (sJ (sfReduce f))
    | "call" => return res enc (sfCall f (← os "l") (← kw "kw"))
    | "inst" => return res (fun b => b) (sfInst f .none)
    | "sub" => return res (fun b => b) (sfSub f .none)
    | w => .error w
  | "typeform" => return res enc (typeFormCall (← sf) (← o "x"))
  | "sfitem" => do let f ← sf; let x ← o "x"; return res enc (if ← b "typed" then sfTyped call f x else sfItem call f x)
  | "anyinst" => do let r ← outJ bool (← field a "sup"); return res (fun b => b) (anyInst (← b "any") (fun _ => r) .none)
  | "anyrepr" => return res sJ (anyRepr (← b "any") (← outJ strJ (← field a "sup")))
  | "anynew" => return res (fun _ => "new") (anyNew (← b "any") (fun l => if l = [] then .ok .none else .error ("absent", [])) (← os "l") (← kw "kw"))
  | "basecall" => do
    let r ← unitOr (← field a "call"); let st ← setJ (← field a "set")
    return res enc (baseCall (← ba) (← outJ strJ (← field a "oname")) (fun l k => do r; pure (.tup (l ++ k.flatMap fun p => [.str p.1, p.2]))) (fun _ n _ => if n = cs "__orig_class__" then st else some (false, "absent", [])) (← os "l") (← kw "kw"))
  | "baseattr" => do
    let g ← outJ ob (← field a "get")
    return res enc ((if ← b "ann" then annGetattr else baseGetattr) (← ba) (← b "has") (← outJ strJ (← field a "oname")) (fun _ => g) (← s "a"))
  | "baseset" => return res unitJ (baseSetattr (fun b n _ => .error (if b then "self" else "origin", n)) (← s "a") .none)
  | "basedir" => return okJ (sortJ (baseDir (← list strJ (← field a "s")) (← list strJ (← field a "d"))))
  | "baseinst" => return res (fun b => b) (baseInst (baseSub (← ba)) id .none)
  | "sa" => do
    let x := saInit (← o "o") ⟨← s "cn", ← s "cm", ← s "cq"⟩ (← (← field a "n").getInt?) (← b "inst") (← so "name") (← os "d")
    return okJ (arr [enc x.base.origin, oJ sJ x.base.name, x.base.inst, x.nparams, arr (x.defaults.map enc), sJ x.doc, sJ (saRepr x), oJ sJ (saReduce x)])
  | "sasub" => do
    let r ← outJ bool (← field a "r")
    let og ← o "o"; let c ← o "c"
    let k ← (← field a "k").getStr?
    let x : SA := saInit og ⟨[], [], []⟩ 1 true none []
    return res (fun b => b) (saSub (fun p q => if p = c ∧ q = og then r else .error ("absent", [])) x (if k = "special" then .special c else if k = "alias" then .alias else .other c))
  | "cast" => return res enc (castF (← o "t") (← o "x"))
  | "asserttype" => return res enc (assertType (← o "x") (← o "t"))
  | "reveal" => do let r := revealType (← s "q") (← o "x"); return okJ (arr [sJ r.1, enc r.2])
  | "never" => return res enc (assertNever (← outJ strJ (← field a "r")))
  | "odummy" => return res enc (overloadDummy (← os "l") (← kw "kw"))
  | "mark" => do
    let st ← setJ (← field a "set"); let w ← (← field a "w").getStr?
    let f := if w = "final" then finalF else if w = "override" then overrideF else disjointF
    return res enc (f (fun n v => if v = .val 1 1 ∧ n = cs ("__" ++ (if w = "disjoint_base" then "disjoint_base" else w) ++ "__") then st else some (false, "absent", [])) (← o "x"))
  | "isproto" => return okJ (enc (isProtocol (← b "t") (← o "flag") (← b "truth") (← b "p")))
  | "members" => return res sortJ (protocolMembers (← b "p") (← outJ strJ (← field a "rep")) (← outJ (list strJ) (← field a "attrs")))
  | "transform" => do
    let l ← os "l"; let k ← kw "kw"; let g (i : Nat) := l.getD i .none
    let e ← unitOr (← field a "set")
    let show' (d : List (PStr × (Ob ⊕ Kw))) : PStr := cs (arr (d.map fun p => arr [sJ p.1, match p.2 with | .inl x => enc x | .inr k => kwE k])).compress
    return (match transform (g 0) (g 1) (g 2) (g 3) (g 4) k (fun n d => some ("dict", n ++ show' d)) .none, e with
      | .error (_, d), .ok _ => okJ (sJ d)
      | _, _ => res enc (transform (g 0) (g 1) (g 2) (g 3) (g 4) k (fun _ _ => match e with | .error e => some e | _ => none) .none))
  | "istd" => do let r ← outJ bool (← field a "r"); return res (fun b => b) (isTypedDict (fun _ n => if n = cs "_TypedDictMeta" then r else .error ("absent", [])) .none)
  | "pickle" => do let r := (if ← b "kwargs" then pickleKwargs else pickleArgs) (← o "x"); return okJ (arr [sJ r.1, lJ r.2])
  | "warn" => do let r := warnNoTps (← s "n") (← s "q"); return okJ (arr [sJ r.1, r.2.1, r.2.2])
  | "overload" => do
    let fj (j : Json) : D Fn := do match (← j.getArr?).toList with | [i, m, q, l] => return ⟨← nat i, ← opt strJ m, ← opt strJ q, ← opt nat l⟩ | _ => .error "fn"
    let fs ← list fj (← field a "fs"); let qs ← list fj (← field a "qs")
    let (g, backs) := fs.foldl (fun (g, l) f => let r := overload g f; (r.1, l ++ [match r.2 with | .dummy => ("dummy" : Json) | _ => Json.null])) (([], []) : Reg × List Json)
    let g := if ← b "clear" then clearOverloads g else g
    let nJ (n : Nat) : Json := n
    return okJ (arr [arr (g.map fun p => arr [sJ p.1, arr (p.2.map fun q => arr [sJ q.1, arr (q.2.map fun l => arr [nJ l.1, nJ l.2])])]), arr (qs.map fun f => res (fun l => arr (l.map nJ)) (getOverloads g f)), arr backs])
  | "newtype" => do
    let n := ntInit (cs "typing") (← s "caller") (← s "n") (← o "x")
    return okJ (arr [sJ n.qual, sJ n.name, enc n.super, sJ n.module, sJ (ntRepr n), sJ (ntReduce n), res enc (ntSubclass n (← s "sub") (← s "q"))])
  | "stub" => do let r := runStub (← (← field a "n").getStr?) (← kw "self") (← os "l"); return okJ (arr [kwE r.1, res enc r.2])
  | "stubs" => return okJ (arr (stubs.map fun (s : String) => (s : Json)))
  | "scope" => do let r := addParams (← b "cls") (← kw "ps") (← kw "g", ← kw "d"); return okJ (arr [kwE r.1, kwE r.2])
  | "uga" => do
    let w ← unitOr (← field a "warn")
    let w : Warn := fun n v => if n = cs "_UnionGenericAlias" ∧ v = (3, 17) then w else .error ("absent", [])
    match ← (← field a "w").getStr? with
    | "inst" => do let r ← outJ bool (← field a "r"); return res (fun b => b) (ugaInst w (fun _ => r) .none)
    | "sub" => do let r ← outJ bool (← field a "r"); return res (fun b => b) (ugaSub w (fun _ => r) .none)
    | "eq" => return res (oJ fun (b : Bool) => (b : Json)) (ugaEq w (← b "s") (← b "u"))
    | "new" => do let E ← envJ (← field j "env"); return res enc (ugaNew w (fun x => unionOf E (items x)) (← o "x"))
    | w => .error w
  | "geneq" => do
    let x ← o "x"; let y ← o "y"
    return okJ (oJ (fun (b : Bool) => (b : Json)) (if h : isGen x = true then genEq ⟨x, h⟩ y else none))
  | "anneq" => do
    let y ← o "y"
    return okJ (oJ (fun (b : Bool) => (b : Json)) (match ← o "x" with | .ann a m => annEq ⟨.ann a m, a, m, rfl⟩ y | _ => none))
  | "iter" => do let E ← envJ (← field j "env"); return res lJ (iterA E (← o "x"))
  | "lithash" => do let E ← envJ (← field j "env"); return res (fun _ => Json.null) (litHash E (fun _ => 0) (← os "l"))
  | "chints" | "fhints" => do
    let E ← envJ (← field j "env"); let O ← outerJ (← field a "outer")
    let ns (j : Json) (k : String) : D Ns := do kwJ (← field j k)
    let ons (k : String) : D (Option Ns) := do opt kwJ (← field a k)
    let q : Opt := { g := ← ons "g", l := ← ons "l", extras := ← b "extras", fmt := 0, owner := some 4 }
    let fmt ← opt nat (← field a "fmt")
    if fn = "chints" then
      let mro ← list (fun j => do return ({ ann := ← outJ kwJ (← field j "ann"), glob := ← ns j "glob", vars := ← ns j "vars", tps := ← ns j "tps" } : Base)) (← field a "mro")
      return res kwE (typeHints E O 80 (← b "nc") q fmt (.inl mro))
    else
      let chain ← list (fun j => do match (← j.getArr?).toList with | [i, g] => return (← nat i, ← kwJ g) | _ => .error "chain") (← field a "chain")
      return res kwE (typeHints E O 80 (← b "nc") q fmt <| .inr { ann := ← outJ kwJ (← field a "ann"), isModule := ← b "mod", known := ← b "known", repr := ← outJ strJ (← field a "rep"), glob := ← ns a "glob", chain := chain, tps := ← ns a "tps" })
  | "ntc" => do
    let rec nt (n : Nat) (j : Json) : D Nt := match n with
      | 0 => .error "nt"
      | n + 1 => do
        let k ← (← field j "k").getStr?
        let kind ← if k = "fn" then pure NKind.fn else if k = "cls" then pure .cls else if k = "meth" then do pure (.meth (← nat (← field j "f"))) else pure .other
        return .mk (← nat (← field j "i")) kind (← opt strJ (← field j "q")) (← strJ (← field j "n")) (← opt strJ (← field j "m")) (← setJ (← field j "set")) (← opt (fun j => do match ← unitOr j with | .error e => pure e | .ok _ => .error "read") (← field j "read")) (← list (nt n) (← field j "l"))
    let r := noTypeCheckR (← nt 9 (← field a "t"))
    let plain ← list nat (← field a "plain")
    let f (l : List (Nat × PStr × Ob)) : Json := arr (l.map fun p => arr [(p.1 : Json), sJ p.2.1, enc p.2.2])
    return okJ (arr [f (r.1.filter (·.1 ∉ plain)), f ((r.1.filter (·.1 ∈ plain)).mergeSort (·.1 ≤ ·.1)), res (fun (i : Nat) => (i : Json)) r.2])
  | "tdnew" => do
    let E ← envJ (← field j "env")
    let ps (j : Json) (k : String) : D (List PStr) := do list strJ (← field j k)
    let bs ← list (fun j => do
      let b (k : String) := do bool (← field j k)
      let r ← ps j "req"; let p ← ps j "opt"; let q ← ps j "ro"; let m ← ps j "mu"
      return ({ isTD := ← b "isTD", isG := ← b "isG", gen := ← b "gen", id := ← ob (← field j "id"), keys := { req := r.contains, opt := p.contains, ro := q.contains, mu := m.contains }, annotate := ← opt (fun j => do let l ← list (outJ kwJ) j; pure fun k => l.getD k (.error ("absent", []))) (← field j "ann") } : TB)) (← field a "bases")
    let md ← so "module"
    let own : Own ← match ← nat (← field a "own") with
      | 0 => do pure (Own.dict (← kwJ (← field a "types")) (← outJ kwJ (← field a "texts")))
      | 1 => do let l ← list (outJ kwJ) (← field a "outs"); pure (Own.fn fun k => l.getD k (.error ("absent", [])))
      | _ => pure Own.none
    let i : TDin := { bases := bs, closed := ← o "closed", closedRep := ← outJ strJ (← field a "crep"), extra := ← opt ob (← field a "extra"), total := ← o "total", totalB := ← outJ bool (← field a "totalb"), orig := ← opt ob (← field a "orig"), made := ← unitOr (← field a "made"), own := own, module := md, owner := some 4 }
    let names ← ps a "names"
    let fs ← list nat (← field a "fs")
    let sel (f : PStr → Bool) : Json := arr ((names.filter f).map sJ)
    return res (fun (d : TD) => arr [lJ d.bases, enc d.orig, enc d.total, enc d.closed, oJ enc d.extra, sel d.keys.req, sel d.keys.opt, sel d.keys.ro, sel d.keys.mu, arr (fs.map fun f => match d.annotate with | some a => res kwE (a f) | none => .null)]) (typedDict E i)
  | "tdquals" => do let E ← envJ (← field j "env"); let r := qualsR E (← o "x"); return okJ (arr [arr (r.1.map fun (s : String) => (s : Json)), oJ (fun (e : Er) => arr [e.1, sJ e.2]) r.2])
  | "ntcall" | "ntnew" | "ntmro" | "ntmake" | "nteager" => do
    let E ← envJ (← field j "env")
    let mkE ← unitOr (← field a "mk")
    let mk : Mk Json := fun n f d m => match mkE with
      | .error e => .error e
      | .ok _ => .ok (arr [sJ n, arr (f.map sJ), lJ d, oJ sJ m])
    let tx (k : String) := do outJ kwJ (← field a k)
    let ann (r : Annot) : Json := arr ([1, 3, 4, 2].map fun f => res kwE (r f))
    if fn = "ntcall" then
      let t ← tx "texts"
      let fs ← kw "pairs"; let stop ← opt (fun j => do match ← unitOr j with | .error e => pure e | .ok _ => .error "stop") (← field a "stop")
      return res (fun r => arr [r.1.1, ann r.1.2.1, ann r.1.2.2, lJ r.2]) (namedTuple E mk (.form "NamedTuple") (fun _ => t) (← outJ (opt strJ) (← field a "caller")) (← s "n") (fs, stop))
    else if fn = "ntmro" then return res (fun l => (l.length : Json)) (ntMro (.cls 0) (.cls 1) (← list (fun j => do pure (Ob.cls (← nat j))) (← field a "bases")))
    else if fn = "ntmake" then return res (fun r => r.1) (makeNm mk (← s "n") (← list strJ (← field a "fields")) (fun _ => .ok []) (← so "module") (← os "defaults"))
    else if fn = "nteager" then return res ann (eager E (← kw "types") (← tx "texts"))
    else
      let bs ← list (fun j => do let n ← nat j; pure (if n = 0 then NB.nt else if n = 1 then .generic else .other)) (← field a "bases")
      let own : Own ← match ← nat (← field a "own") with
        | 0 => do pure (Own.dict (← kw "types") (← tx "texts"))
        | 1 => do let l ← list (outJ kwJ) (← field a "outs"); pure (Own.fn fun k => l.getD k (.error ("absent", [])))
        | _ => pure Own.none
      let ns ← list (fun j => do match (← j.getArr?).toList with | [k, v, n] => do pure ({ key := ← strJ k, val := ← ob v, tname := ← strJ (← field n "t"), setName := ← (do
        let e := do match ← unitOr (← field n "r") with | .error e => pure (some e) | .ok _ => pure none
        match ← nat (← field n "k") with | 0 => pure Look.absent | 1 => pure (match ← e with | some e => Look.fails e | none => .absent) | _ => pure (.call (← e))) } : Item) | _ => .error "item") (← field a "ns")
      let init ← unitOr (← field a "init")
      let nb : NB → Json := fun b => match b with | .nt => (0 : Nat) | .generic => (1 : Nat) | .other => (2 : Nat) | .tup => (3 : Nat)
      return res (fun (m : Made Json) => match m with
        | .noted e n => arr ["noted", e.1, sJ e.2, sJ n]
        | .cls r => arr [r.cls.1, ann r.cls.2.1, ann r.cls.2.2, arr (r.bases.map nb), oJ (fun c => match c with | .of (n : String) => (n : Json)) r.getitem, kwE r.assigned, arr (r.named.map fun p => arr [enc p.1, decide (p.2.1.compress = r.cls.1.compress), sJ p.2.2]), r.inited]) (ntNew E mk (fun _ => init) (← s "n") bs (← b "cell") (← outJ (opt strJ) (← field a "module")) own ns)
  | "lazy" | "byte" => do
    let w ← unitOr (← field a "wrn")
    let dep : Dep → Json := fun d => match d with | .warn t => arr [sJ t] | .deprecated n m x y => arr [sJ n, oJ sJ m, x, y]
    let want ← field a "want"
    let warn : Dep → R Unit := fun d => if (dep d).compress = want.compress then w else .error ("warning", cs (dep d).compress)
    if fn = "byte" then return res (fun b => b) (byteCheck warn (← s "m") (← s "n") (← outJ bool (← field a "sup")))
    else
      let r ← s "rep"
      let r := getattrG (fun _ => r) warn [] (← s "n")
      return res (fun (l : Lazy) => arr [arr (r.2.map fun p => sJ p.1), decide (r.2.map (·.2) = [l]), match l with
        | .forwardRef => arr ["ForwardRef"] | .collect => arr ["collect"] | .byteString => arr ["ByteString"]
        | .alias m c n k d => arr [sJ m, sJ c, n, oJ sJ k, d]]) r.1
  | "tdsub" => return res (fun b => b) (tdSub .none .none)
  | "tdcall" => do
    let r := typedDictCall .none (fun (_ : Unit) b f m => (.ok (b.length, f, m) : R (Nat × Ns × Option PStr))) () (← outJ kwJ (← field a "fields")) (← outJ (opt strJ) (← field a "caller"))
    let e ← outJ (fun _ => return ()) (← field a "new")
    let r : R ((Nat × Ns × Option PStr) × List Ob) := match e, r with | .error e, .ok _ => .error e | _, r => r
    return res (fun p => arr [(p.1.1 : Json), kwE p.1.2.1, oJ sJ p.1.2.2]) r
  | "attrbase" => return okJ (kwE (baseAttrs (← o "x") (← b "inst") (← so "name")))
  | "attrgen" => return res kwE (genAttrs (← envJ (← field j "env")) (← o "x") (← o "y") (← b "inst") (← so "name") (← outJ ob (← field a "mod")))
  | "attrann" => return res kwE (annAttrs (← envJ (← field j "env")) (← o "x") (← os "l") (← outJ ob (← field a "mod")))
  | "newor" => do
    let E ← envJ (← field j "env")
    match ← o "x" with
    | .val i t => do let y ← o "y"; let r ← b "right"; return res enc (if r then NewT.ror E ⟨i, t⟩ y else NewT.or E ⟨i, t⟩ y)
    | _ => .error "newor"
  | "pairs" => return okJ (arr ((valueAndType (← os "l")).map fun p => arr [enc p.1, match p.2 with
      | .none => arr ["none"] | .ell => arr ["ell"] | .str => arr ["str"] | .tup => arr ["tup"] | .lst => arr ["lst"] | .ann => arr ["ann"] | .ga => arr ["ga"] | .union => arr ["union"] | .fwd => arr ["fwd"] | .form => arr ["form"]
      | .tv => arr ["tv"] | .ps => arr ["ps"] | .tvt => arr ["tvt"] | .sga => arr ["sga"] | .mcls _ => arr ["mcls"] | .val t => arr ["val", t] | .gen k => arr ["gen", ((kinds.find? (·.2 = k)).map (·.1)).getD ""]]))
  | "tpdeco" => do
    let ops ← list (fun j => do match (← j.getArr?).toList with | [w, f, t] => return (← w.getStr?, ← nat f, ← t.getBool?) | _ => .error "op") (← field a "ops")
    let r := ops.foldl (fun (r : List Deco × Caches) (w, f, t) => let x := if w = "f" then tpCache (some f) t r.2 else if w = "d" then tpCache none t r.2 else decorate t f (tpCache none t r.2).2; (r.1 ++ [x.1], x.2)) (([], ⟨[], []⟩) : List Deco × Caches)
    let nJ (n : Nat) : Json := n
    return okJ (arr [arr (r.1.map fun d => match d with | .inner f w => arr ["inner", nJ f, nJ w] | .decorator t => arr ["dec", t]), arr (r.2.caches.map fun p => arr [nJ p.1, nJ p.2.func, p.2.typed]), arr (r.2.cleanups.map fun c => arr [nJ c.func, c.typed])])
  | _ => protoD (do envJ (← field j "env")) fn a
end PyLean.CoreLibs.TypingMod.Diff

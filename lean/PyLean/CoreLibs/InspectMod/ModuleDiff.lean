import PyLean.CoreLibs.InspectMod.ObjDiff
import PyLean.CoreLibs.InspectMod.Main
import PyLean.CoreLibs.InspectMod.Classify

/-! Difftest of Module.lean, Details.lean and Main.lean, difftest/corelibs_inspect_module_diff.py. The objects are numbers: 0 is None, from 10 on objects that write down what they are asked, from 2000 on strs, from 5000 on ints. -/

namespace PyLean.CoreLibs.InspectMod.ModDiff

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli PyLean.CoreLibs.Cli.Argparse PyLean.CoreLibs.InspectMod.Cmd

structure MO where
  cls : String
  attrs : List (String × Nat)
structure MSt where
  log : List String := []
  byfile : List (PStr × Nat) := []
  names : List (Nat × Nat) := []
structure Cfg where
  objs : List (Nat × MO)
  texts : List (Nat × PStr)
  mods : List (Nat × Nat)
  cache : List PStr
  exist : List PStr
  lines : List PStr
  fails : List String
  base : Bool
  argv : List PStr
  imports : List (PStr × Nat)
abbrev MM (α : Type) := M MSt Nat α
variable (c : Cfg)
def say {α : Type} (s : String) (a : MM α) : MM α := fun e =>
  let e := { e with log := s :: e.log }
  if s ∈ c.fails then (.error (.user 9000), e) else a e
def tx (u : Nat) : Option PStr := c.texts.lookup u
def noAttr {α : Type} : MM α := err "AttributeError" []
def getM (o : Nat) (n : String) : MM Nat := match c.objs.lookup o with
  | some b => say c s!"get {o} {n}" (match b.attrs.lookup n with | some v => pure v | none => noAttr)
  | none => noAttr
def tyName (u : Nat) : String := if u = 0 then "NoneType" else if u ≥ 5000 then "int" else if u ≥ 2000 then "str" else "X"
def upd {α β : Type} [BEq α] (k : α) (v : β) (l : List (α × β)) : List (α × β) := if l.any (·.1 == k) then l.map fun p => if p.1 == k then (k, v) else p else l ++ [(k, v)]
def worldW (module : Nat → PStr → MM Nat) : G MSt Nat :=
  let F0 : F MSt Nat := {
    none := 0, typeObj := 1, objectObj := 2, void := 3, empty := 4, mark := 5, typeOf := fun _ => 1, callable := fun _ => false, flag := fun _ _ => pure false, set := fun _ _ _ => pure (), unPartial := pure, unPartialmethod := pure, isABCMeta := fun _ => pure false
    values := fun _ => pure [], iter := fun _ => pure [], frame := pure 0, exception := pure 0, call := fun _ _ => pure 0
    truth := fun u => if (c.objs.lookup u).isSome then say c s!"bool {u}" (pure true) else pure (u ≠ 0 ∧ tx c u ≠ some [])
    isinst := fun u k => pure (match c.objs.lookup u with | some b => b.cls = clsText k | none => false)
    get := getM c
    repr := fun u => if u = 0 then pure (cs "None") else match tx c u with | some t => pure (Argparse.repr t) | none => say c s!"repr {u}" (pure (cs s!"<{u}>"))
    getO := fun o m => match tx c m with | some t => getM c o (ofP t) | none => err "TypeError" (cs s!"attribute name must be string, not '{tyName m}'")
    isAttr := isAttrErr
    modGet := fun m => pure ((c.mods.lookup m).getD 0)
    isMain := fun u => pure (tx c u = some (cs "__main__"))
    isModule := fun u => pure (tx c u = some (cs "<module>"))
    typeName := fun u => cs (tyName u)
    text := fun u => (tx c u).getD []
    root := fun p => ((p.reverse.dropWhile (· ≠ 46)).drop 1).reverse
    bytecode := [cs ".pyc"]
    source0 := cs ".py"
    extension := [cs ".so"]
    inCache := fun p => say c s!"cache {ofP p}" (pure (p ∈ c.cache))
    exist := fun p => say c s!"exists {ofP p}" (pure (p ∈ c.exist))
    module := module
    normal := fun p => say c s!"abs {ofP p}" (pure (47 :: p))
    check := fun p => say c s!"check {ofP p}" (pure ())
    getlines := fun p d => say c (s!"lines {ofP p}" ++ (match d with | none => "" | some d => s!" {d}")) (pure c.lines)
    codeLines := fun o => say c s!"codelines {o}" (pure [])
    first := fun o => say c s!"first {o}" (match (c.objs.lookup o).bind (·.attrs.lookup "__firstlineno__") with | some v => pure ((v : Int) - 5001) | none => err "KeyError" [])
    less := fun o => pure ((o : Int) - 5001)
    isTK := fun e => match e with | .py "TypeError" _ | .py "KeyError" _ => true | _ => false
    isOT := fun e => match e with | .py "TypeError" _ | .py "OSError" _ => true | _ => false
    block := fun l => say c s!"block {l.length}" (pure (l.take 2))
    space := isWs }
  { F0 with
    inFile := fun p s => (.ok (s.byfile.any (·.1 = p)), s)
    byFile := fun p s => (.ok ((s.byfile.lookup p).getD 0), s)
    setFile := fun p v s => (.ok (), { s with byfile := upd p v s.byfile })
    sameFile := fun f m s => (.ok (f = (s.names.lookup m).getD 0), s)
    setName := fun m f s => (.ok (), { s with names := upd m f s.names })
    modules := pure c.mods
    mainMod := match c.mods.find? (fun p => tx c p.1 = some (cs "__main__")) with | some p => pure p.2 | none => err "KeyError" (cs "'__main__'")
    builtins := match c.mods.find? (fun p => tx c p.1 = some (cs "builtins")) with | some p => pure p.2 | none => err "KeyError" (cs "'builtins'")
    realpath := fun p => say c s!"real {ofP p}" (pure (cs "/r" ++ p))
    isTF := fun e => match e with | .py "TypeError" _ | .py "FileNotFoundError" _ => true | _ => false
    isException := fun e => match e with | .py _ _ => true | .user _ => !c.base
    isBuiltin := fun u => pure (tx c u = some (cs "sys"))
    str := fun u => if u = 0 then pure (cs "None") else match tx c u with | some t => pure t | none => say c s!"str {u}" (pure (cs s!"[{u}]")) }
def worldG : Nat → G MSt Nat
  | 0 => worldW c fun _ _ => err "modelFuel" []
  | n + 1 => worldW c fun o p => getmodule (worldG n) (o, some p)
def worldH : H MSt Nat := { worldG c 6 with
  importM := fun p => say c s!"import {ofP p}" (match c.imports.lookup p with | some o => pure o | none => err "ImportError" (cs "no " ++ p))
  getP := fun o p => getM c o (ofP p)
  excName := fun e => match e with | .py k _ => cs k | .user _ => cs (if c.base then "OwnB" else "Own")
  excText := fun e => match e with | .py _ m => pure m | .user _ => pure (cs "own")
  reconfigure := say c "reconfigure" (pure ())
  out := fun t => say c s!"out {ofP t}" (pure ())
  errOut := fun t => say c s!"err {ofP t}" (pure ())
  exitWith := fun v => match v with | .str t => .py "SystemExit" t | _ => .py "SystemExit" [] }
def cliC : CliSys (Exc Nat) MSt Nat Nat where
  str := fun _ => 0
  argv := pure ([] :: c.argv)
  attr := fun _ => pure 0
  setStdout := fun _ => pure ()
  get := fun _ _ => pure 0
  meth := fun _ _ => pure 0
  call := fun _ _ => pure ()
  truth := fun _ => pure true
  openRb := fun _ => pure 0
  enter := fun _ => pure ()
  exit := fun _ => pure ()
  print := fun _ => pure ()
  text := fun _ => pure []
  decimal := fun _ => pure []
  excText := fun _ => pure []
  excArg := fun _ _ => pure 0
  isA := fun _ _ => false
  sysExit := fun n => .py "SystemExit" (cs (toString n))
  noArgv0 := .py "IndexError" []
  out := .py "modelFuel" []
  out_isA := fun _ => rfl
  toInt := fun _ => none
  toFloat := fun _ => none
  digit := fun d => 48 ≤ d && d ≤ 57
  closest := fun _ _ => none
  newParser := pure ()
  argv1 := pure c.argv
  printHelp := fun _ => say c "help" (pure ())
  printError := fun _ m => say c s!"error {ofP m}" (pure ())
  formatHelp := fun _ => pure []
def runM {α : Type} (st : MSt) (m : MM α) (f : α → Json) : Json :=
  let r := m st
  Json.mkObj [("ok", Json.mkObj [("r", match r.1 with | .ok a => f a | .error (.py k t) => Json.mkObj [("exc", k), ("msg", enc t)] | .error (.user u) => Json.mkObj [("user", (u : Nat))]), ("log", .arr (r.2.log.reverse.map Json.str).toArray),
    ("byfile", .arr (r.2.byfile.map fun p => .arr #[enc p.1, (p.2 : Nat)]).toArray), ("names", .arr (r.2.names.map fun p => .arr #[(p.1 : Nat), (p.2 : Nat)]).toArray)])]
def dvJ (v : DV Nat) : Json := match v with | .obj u => (match tx c u with | some t => enc t | none => (u : Nat)) | .str s => enc s | .int n => .arr #["i", n]
/-- For classify_class_attrs: the class is 10, its metaclass 20; `dicts` are the dicts. -/
def worldK (mro metas dirs : List Nat) (dicts : List (Nat × List (PStr × Nat))) : K MSt Nat :=
  let W := worldW c fun _ _ => pure 0
  let cl (l : List String) (u : Nat) : MM Bool := pure (match c.objs.lookup u with | some b => b.cls ∈ l | none => false)
  { W with
    typeOf := fun u => if u = 10 then 20 else u + 1000000
    iter := fun u => pure (if u = 90 then mro else if u = 91 then metas else [])
    qual := fun _ => pure [], getN := fun o n => getM c o (ofP n), isProp := cl ["property"], isCached := cl [], isDyn := cl ["dyn"], qualEq := fun _ _ _ => pure false, inO := fun _ _ => pure false, itemO := fun _ _ => pure 0
    inN := fun d n => say c s!"in {d} {ofP n}" (pure (((dicts.lookup d).getD []).any (·.1 = n)))
    itemN := fun d n => say c s!"item {d} {ofP n}" (pure ((((dicts.lookup d).getD []).lookup n).getD 0))
    ownDoc := fun _ => pure 0, eqS := fun _ _ => pure false, isType := fun _ => false
    dir := fun u => say c s!"dir {u}" (pure (dirs.map fun n => (tx c n).getD []))
    items := fun d => say c s!"items {d}" (pure ((dicts.lookup d).getD []))
    isStat := cl ["staticmethod", "builtin"], isClsm := cl ["classmethod", "classmethodDescr"]
    ask := fun f _ n => say c s!"ask {f} {ofP n}" (getM c f ("call " ++ ofP n))
    isExc := fun e => match e with | .py _ _ => true | .user _ => !c.base }
def akJ (k : AK) : String := match k with | .classm => "class method" | .static => "static method" | .property => "property" | .method => "method" | .data => "data"
def handler (fn : String) (j : Json) : Option (Except String Json) :=
  if ¬ fn.startsWith "mod:" then none else some do
    let pr {α β : Type} (f : Json → Except String α) (g : Json → Except String β) (j : Json) : Except String (α × β) := do match (← j.getArr?).toList with | [a, b] => return (← f a, ← g b) | _ => .error "pair"
    let L {α : Type} (k : String) (f : Json → Except String α) : Except String (List α) := do decL f (← field j k)
    let c : Cfg := { objs := ← L "objs" (pr (·.getNat?) fun o => do return ⟨← getStr o "cls", ← decAttrs (← field o "attrs")⟩), texts := ← L "texts" (pr (·.getNat?) dec), mods := ← L "mods" (pr (·.getNat?) (·.getNat?)), cache := ← strsOf j "cache", exist := ← strsOf j "exist"
                     lines := ← strsOf j "lines", fails := ← L "fails" (·.getStr?), base := ← getBool j "base", argv := ← strsOf j "argv", imports := ← L "imports" (pr dec (·.getNat?)) }
    let st : MSt := { byfile := ← L "byfile" (pr dec (·.getNat?)), names := ← L "names" (pr (·.getNat?) (·.getNat?)) }
    let W := worldH c
    let o ← getNat j "obj"
    match fn with
    | "mod:getmodule" => return runM st (getmodule W.toG (o, ← (do match ← field j "file" with | .null => return none | f => return some (← dec f) : Except String (Option PStr)))) fun n => (n : Nat)
    | "mod:details" => return runM st (getDetails W.toG (← getNat j "module", ← dec (← field j "nominal"), o)) fun d => .arr (d.map fun p => .arr #[enc p.1, dvJ c p.2]).toArray
    | "mod:classify" =>
      let W := worldK c (← L "mro" (·.getNat?)) (← L "metas" (·.getNat?)) (← L "dir" (·.getNat?)) (← L "dicts" (pr (·.getNat?) (decL (pr dec (·.getNat?)))))
      return runM st (classify W 10) fun l => .arr (l.map fun a => .arr #[enc a.name, akJ a.kind, (a.home : Nat), (a.obj : Nat)]).toArray
    | "mod:render" =>
      let d ← L "details" (pr dec fun v => match v with | .arr #[_, n] => return .int (← n.getInt?) | .num _ => return .obj (← v.getNat?) | _ => return DV.str (← dec v))
      return runM st (render W.toG (fun n => cs (toString n)) d) enc
    | _ => return runM st (mainO W (cliC c) (fun n => cs (toString n)) 7 ()) fun _ => .null
end PyLean.CoreLibs.InspectMod.ModDiff

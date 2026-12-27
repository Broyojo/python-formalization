import PyLean.CoreLibs.DisMod.Rows4
import PyLean.CoreLibs.InspectMod.ObjDiff

/-! Difftest of DisMod, difftest/corelibs_dis_diff.py. The objects are numbers; `objs` has what each of them answers. -/

namespace PyLean.CoreLibs.DisMod.Diff

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli PyLean.CoreLibs.InspectMod

abbrev D (α : Type) := Except String α
def opt {α : Type} (f : Json → D α) (j : Json) : D (Option α) := match j with | .null => return none | j => return some (← f j)
def pr {α β : Type} (f : Json → D α) (g : Json → D β) (j : Json) : D (α × β) := do match (← j.getArr?).toList with | [a, b] => return (← f a, ← g b) | _ => .error "pair"
def L {α : Type} (f : Json → D α) (j : Json) (k : String) : D (List α) := do decL f (← field j k)
def strJ (j : Json) : D PStr := InspectMod.dec j
def nat (j : Json) : D Nat := j.getNat?
def int (j : Json) : D Int := j.getInt?
def boolJ (j : Json) : D Bool := j.getBool?
/-- An exception is `{"err": [class, text]}`. -/
def res {α : Type} (f : Json → D α) (j : Json) : D (R α) := match j.getObjVal? "err" with
  | .ok e => do let (a, b) ← pr (·.getStr?) (·.getStr?) e; return .error (a, b)
  | .error _ => return .ok (← f j)
def posJ (j : Json) : D Pos := do match ← decL (opt int) j with | [a, b, c, d] => return ⟨a, b, c, d⟩ | _ => .error "pos"
def triple (j : Json) : D (Nat × Nat × Option Int) := do match (← j.getArr?).toList with | [a, b, c] => return (← nat a, ← nat b, ← opt int c) | _ => .error "triple"
def codeJ (j : Json) : D (Code Nat) := do
  let s (k : String) : D PStr := do strJ (← field j k)
  return { name := ← s "name", filename := ← s "filename", argcount := ← getInt j "argcount", posonly := ← getInt j "posonly", kwonly := ← getInt j "kwonly", nlocals := ← getInt j "nlocals", stacksize := ← getInt j "stacksize", flags := ← getInt j "flags"
           consts := ← L nat j "consts", names := ← L strJ j "names", varnames := ← L strJ j "varnames", freevars := ← L strJ j "freevars", cellvars := ← L strJ j "cellvars", locals := ← L strJ j "locals"
           code := ← L nat j "code", adaptive := ← L nat j "adaptive", exctable := ← L nat j "exctable", lines := ← L triple j "lines", poss := ← L posJ j "poss", firstline := ← getInt j "firstline", exec := ← L (pr nat (res (opt (pr int int)))) j "exec" }
def noCode : Code Nat := ⟨[], [], 0, 0, 0, 0, 0, 0, [], [], [], [], [], [], [], [], [], [], [], 0, []⟩
structure Ob where
  rep : R PStr
  attrs : List (String × R Nat)
  code : Code Nat
  str : Bool
  bytes : Option (List Nat)
  ty : PStr
  dict : R (List (PStr × Nat))
  haveC : Bool
  none : Bool
def obJ (j : Json) : D Ob := do
  return { rep := ← res strJ (← field j "repr"), attrs := ← L (pr (·.getStr?) (res nat)) j "attrs", code := (← opt codeJ (← field j "code")).getD noCode, str := ← getBool j "str", bytes := ← opt (decL nat) (← field j "bytes"), ty := ← strJ (← field j "ty")
           dict := ← res (decL (pr strJ nat)) (← field j "dict"), haveC := ← getBool j "have", none := ← getBool j "none" }
def noOb : Ob := ⟨.ok [], [], noCode, false, none, [], .ok [], false, false⟩
def world (o : Array Ob) (comp : List ((Nat × PStr × String) × R Nat)) : W Nat :=
  let at' (u : Nat) := (o[u]?).getD noOb
  { rep := fun u => (at' u).rep
    has := fun u n => match (at' u).attrs.lookup n with | none => .ok false | some (.error e) => .error e | some _ => .ok true
    get := fun u n => ((at' u).attrs.lookup n).getD (.error ("no", ""))
    code := fun u => (at' u).code, isStr := fun u => (at' u).str, isBytes := fun u => (at' u).bytes, tyName := fun u => (at' u).ty, dict := fun u => (at' u).dict, haveCode := fun u => (at' u).haveC, isNone := fun u => (at' u).none
    compile := fun u n m => (comp.lookup (u, n, m)).getD (.error ("nocompile", "")) }
def optsJ (j : Json) : D Opts := do match ← decL boolJ j with | [a, b, c, d] => return ⟨a, b, c, d⟩ | _ => .error "opts"
def entryJ (j : Json) : D Entry := do match (← j.getArr?).toList with | [a, b, c, d, e] => return ⟨← nat a, ← nat b, ← nat c, ← nat d, ← boolJ e⟩ | _ => .error "entry"
def cacheJ (j : Json) : D (PStr × Nat × List Nat) := do match (← j.getArr?).toList with | [a, b, c] => return (← strJ a, ← nat b, ← decL nat c) | _ => .error "cache"
def instrJ (j : Json) : D (Instr Nat) := do
  return { opname := ← strJ (← field j "opname"), opcode := ← getInt j "opcode", arg := ← opt int (← field j "arg"), argval := .none, argrepr := ← strJ (← field j "argrepr"), offset := ← getInt j "offset", start := ← getInt j "start", startsLine := ← getBool j "starts", line := ← opt int (← field j "line")
           label := ← opt int (← field j "label"), positions := ← opt posJ (← field j "positions"), cache := ← opt (decL cacheJ) (← field j "cache") }
def resolverJ (j : Json) : D (Res Nat) := do
  return { consts := ← opt (decL nat) (← field j "consts"), names := ← opt (decL strJ) (← field j "names"), vars := ← opt (decL strJ) (← field j "vars"), labels := ← L (pr int int) j "labels" }
def fmtJ (j : Json) : D Fmt := do return ⟨← getNat j "lineW", ← getNat j "offW", ← getNat j "labW", ← getBool j "caches", ← getBool j "positions"⟩
def gcJ (j : Json) : D (GC Nat) := do
  return { code := ← L nat j "code", starts := ← opt (decL (pr nat (opt int))) (← field j "starts"), off := ← getInt j "off", poss := ← L posJ j "poss", orig := ← L nat j "orig", res := ← opt resolverJ (← field j "res") }
def tbJ (j : Json) : D (Tb Nat) := do match ← decL (pr nat int) j with | a :: l => return (a, l) | [] => .error "tb"

def arr (l : List Json) : Json := .arr l.toArray
def oI (o : Option Int) : Json := match o with | none => .null | some n => n
def nats (l : List Nat) : Json := arr (l.map fun (n : Nat) => n)
def errJ (e : String × String) : Json := arr [e.1, e.2]
def ofE {α : Type} (f : α → Json) (r : R α) : Json := match r with | .ok a => Json.mkObj [("ok", f a)] | .error e => Json.mkObj [("exc", e.1), ("msg", e.2)]
def okJ (j : Json) : Json := Json.mkObj [("ok", j)]
def valJ : Val Nat → Json
  | .none => .null | .unknown => arr ["U"] | .int n => arr ["i", n] | .str s => enc s | .pair a b => arr ["p", valJ a, valJ b] | .const u => arr ["c", (u : Nat)] | .common n => arr ["k", (n : Nat)] | .conv n => arr ["v", (n : Nat)]
def posE (p : Pos) : Json := arr [oI p.line, oI p.endLine, oI p.col, oI p.endCol]
def instrE' (i : Instr Nat) : Json := arr [enc i.opname, i.opcode, oI i.arg, valJ i.argval, enc i.argrepr, i.offset, i.start, i.startsLine, oI i.line, oI i.label, match i.positions with | some p => posE p | none => .null,
  match i.cache with | some l => arr (l.map fun c => arr [enc c.1, (c.2.1 : Nat), nats c.2.2]) | none => .null]
def exJ (e : Option (String × String)) : Json := match e with | some e => errJ e | none => .null
def genE' {α : Type} (f : α → Json) (g : Gen α) : Json := arr [arr (g.1.map f), exJ g.2]
def textE (t : Text) : Json := okJ (arr [enc (t.1.flatMap (· ++ [10])), exJ t.2])
def entE (e : Entry) : Json := arr [(e.start : Nat), (e.stop : Nat), (e.target : Nat), (e.depth : Nat), e.lasti]
def argE (p : Val Nat × PStr) : Json := arr [valJ p.1, enc p.2]
def cliEnv : Argparse.Env Nat := ⟨fun _ => none, fun _ => none, fun d => 48 ≤ d && d ≤ 57, fun _ _ => none⟩
def handler (fn : String) (j : Json) : Option (Except String Json) := some do
  let o := (← L obJ j "objs").toArray
  let comp ← L (fun j => do match (← j.getArr?).toList with | [a, b, c, d] => return ((← nat a, ← strJ b, ← c.getStr?), ← res nat d) | _ => .error "comp") j "comp"
  let Q := world o comp
  let a ← field j "a"
  let n (k : String) := getInt a k
  let bytes (k : String) := L nat a k
  let x := (getNat a "x").toOption.getD 0
  let cd := Q.code x
  let S : D (Sys Nat) := do return { lastExc := ← opt (fun j => do if j == .bool false then return none else return some (← tbJ j)) (← field a "lastexc"), lastTraceback := ← opt (fun j => do if j == .bool false then return none else return some (← tbJ j)) (← field a "lasttb") }
  match fn with
  | "deopt" => return ofE (fun (n : Int) => n) (deoptop (← n "op"))
  | "cachesize" => return okJ (cacheSize (← strJ (← field a "name")))
  | "back" => return ofE (fun (b : Bool) => b) (backward (← n "op"))
  | "target" | "offsetfrom" => return ofE oI (jumpTarget (← n "op") (← opt int (← field a "arg")) (← n "off"))
  | "varint" => return okJ (match parseVarint (← bytes "l") with | some (v, l) => arr [(v : Nat), nats l] | none => .null)
  | "table" => return okJ (arr ((parseTable (← bytes "l")).map entE))
  | "flags" => return okJ (enc (prettyFlags (← n "f")))
  | "constvalue" => return ofE valJ (constValue (← n "op", ← n "arg", ← opt (decL nat) (← field a "consts")))
  | "constinfo" => return ofE argE (constInfo Q.rep (← n "op", ← n "arg", ← opt (decL nat) (← field a "consts")))
  | "nameinfo" => return ofE argE (nameInfo ((← opt (decL strJ) (← field a "names")).map fun l => pyIdx "tuple" l) (← n "arg"))
  | "arg" => return ofE argE (resolve Q.rep (← resolverJ (← field a "res")) (← n "op", ← opt int (← field a "arg"), ← n "off"))
  | "unpack" => return okJ (genE' (fun u => arr [(u.offset : Nat), (u.start : Nat), (u.op : Nat), oI u.arg]) (unpack (← bytes "l")))
  | "labels" => return ofE (fun l => arr (l.map fun (n : Int) => n)) (labels (← bytes "l"))
  | "starts" => return okJ (arr ((lineStarts (← L triple a "lines")).map fun p => arr [(p.1 : Nat), oI p.2]))
  | "labelsmap" => do
    let es ← L entryJ a "es"
    return ofE (fun r => arr [arr (r.1.map fun p => arr [p.1, p.2]), arr (r.2.map fun e => arr [arr [e.1.1, e.1.2.1, e.1.2.2], entE e.2])]) (makeLabels (← bytes "l", es))
  | "getlabel" => do
    let c ← resolverJ (← field a "res")
    if h : (c.labels.map (·.1)).Nodup then return okJ (oI (getLabel (⟨c, h⟩, ← n "off"))) else .error "dict"
  | "linew" => return okJ (linenoWidth (← opt (decL (opt int)) (← field a "l")))
  | "posw" => return okJ (positionsWidth (← L posJ a "l"))
  | "line" => return textE (printLine (← fmtJ (← field a "fmt")) (← instrJ (← field a "i")) (← getBool a "cur"), none)
  | "instr" => return textE (printInstr (← fmtJ (← field a "fmt")) (← instrJ (← field a "i")) (← getBool a "cur"), none)
  | "str" => return okJ (enc (instrStr (← instrJ (← field a "i"))))
  | "fields" => do
    let i ← instrJ (← field a "i")
    return okJ (arr [ofE instrE' (make i), oI i.arg, ofE (fun (n : Int) => n) i.baseOpcode, ofE enc i.baseOpname, (i.offset + 2 : Int), ofE (fun (n : Int) => n) (endOffset i), ofE oI i.jumpTarget, i.label.isSome])
  | "ptable" => return textE (printTable (← L (pr (fun j => do match ← decL int j with | [a, b, c] => return (a, b, c) | _ => .error "t") entryJ) a "es"), none)
  | "gen" => return okJ (genE' instrE' (genInstrs Q.rep (← gcJ (← field a "g"))))
  | "disbytes" => return textE (disBytes Q.rep (← gcJ (← field a "g"), ← n "lasti", ← L (pr (fun j => do match ← decL int j with | [a, b, c] => return (a, b, c) | _ => .error "t") entryJ) a "es", ← opt fmtJ (← field a "fmt")))
  | "tryc" => return ofE (fun (n : Nat) => n) (tryCompile Q (x, ← strJ (← field a "name")))
  | "getcode" => return ofE (fun (n : Nat) => n) (getCode Q x)
  | "info" => return ofE enc (codeInfoOf Q x)
  | "finfo" => return ofE enc (codeInfo Q.rep cd)
  | "show" => return textE (showCode Q x)
  | "array" => return ofE nats (codeArray (cd, ← getBool a "adaptive"))
  | "getinstrs" => return ofE (genE' instrE') (getInstrs Q (x, ← opt int (← field a "first"), ← getBool a "adaptive"))
  | "disassemble" => return textE (disassemble Q (x, ← n "lasti", ← optsJ (← field a "opts")))
  | "rec" => return textE (disRec Q (← optsJ (← field a "opts")) 60 x (← opt int (← field a "depth")))
  | "disstr" => return textE (disStr Q (← optsJ (← field a "opts")) 60 (x, ← opt int (← field a "depth")))
  | "distb" => return textE (distb Q (← S) (← opt tbJ (← field a "tb"), ← optsJ (← field a "opts")))
  | "dis" => return textE (dis Q (← S) (← optsJ (← field a "opts")) 60 x (← opt int (← field a "depth")))
  | "stores" => return okJ (genE' enc (storeNames (cd.names, cd.code)))
  | "imports" => return okJ (genE' (fun p => arr [enc p.1, valJ p.2.1, valJ p.2.2]) (imports (cd.consts, cd.names, cd.code)))
  | "bytecode" | "fromtb" => do
    let b : R (PStr × BC Nat) ← (if fn = "bytecode" then do pure ((bcInit Q (x, ← opt int (← field a "first"), ← opt int (← field a "cur"), ← optsJ (← field a "opts"))).map fun b => (cs "Bytecode", b)) else do pure (fromTb (bytecodeCls Q (← strJ (← field a "cls"))) (← tbJ (← field a "tb"), ← getBool a "caches", ← getBool a "adaptive")) : D (R (PStr × BC Nat)))
    return ofE (fun (k, b) => arr [(b.co : Nat), b.firstLine, b.lineOff, arr (b.starts.map fun p => arr [(p.1 : Nat), oI p.2]), (b.orig : Nat), oI b.cur, arr (b.entries.map entE), arr [b.opts.caches, b.opts.adaptive, b.opts.offsets, b.opts.positions],
      ofE (genE' instrE') (bcIter Q b), ofE enc (bcRepr Q (k, b)), ofE enc (bcInfo Q b), ofE enc (bcDis Q b)]) b
  | "main" => do
    let files ← L (pr (opt strJ) (res nat)) a "files"
    return okJ (match main Q cliEnv (← S) (fun p => (files.lookup p).getD (.error ("OSError", "nofile"))) 60 (← L strJ a "argv") with | .help => arr ["help"] | .usage m => arr ["usage", enc m] | .text t => arr [enc (t.1.flatMap (· ++ [10])), exJ t.2])
  | _ => .error s!"dis.{fn}"
end PyLean.CoreLibs.DisMod.Diff

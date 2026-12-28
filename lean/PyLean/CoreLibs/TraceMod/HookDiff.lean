import PyLean.CoreLibs.PstatsMod.LoadDiff
import PyLean.CoreLibs.TraceMod.Cmd

/-! `trace2.*` cases, see difftest/corelibs_trace_files.py. -/

namespace PyLean.CoreLibs.TraceMod
open Lean PyLean.Diff PyLean.CoreLibs.PstatsMod

/-- What happened, what the next steps raise, and the answers of the next `bool()` -/
structure Wd where
  log : Array Json := #[]
  script : List (Option Nat) := []
  bools : List Bool := []
def Wd.op (e : Array Json) (w : Wd) : Option Exc × Wd :=
  let w := { w with log := w.log.push (.arr e) }
  match w.script with
  | some n :: s => (some (.ext n), { w with script := s })
  | none :: s => (none, { w with script := s })
  | [] => (none, w)
def Wd.val {α : Type} (e : Array Json) (v : α) (w : Wd) : R α × Wd := match w.op e with | (some e, w) => (.error e, w) | (none, w) => (.ok v, w)
def Wd.bool (e : Array Json) (w : Wd) : R Bool × Wd := match w.op e with
  | (some e, w) => (.error e, w)
  | (none, w) => match w.bools with | b :: l => (.ok b, { w with bools := l }) | [] => (.ok true, w)
def jwd (j : Json) : J Wd := do return ⟨#[], ← (← jl (← field j "script")).mapM (jopt (·.getNat?)), ← (← jl (← field j "bools")).mapM (·.getBool?)⟩
def job (j : Json) : J Ob := do match j with
  | .null => return .none
  | .arr #[k, v] => if k == "t" then return .txt (← jt v) else return .obj (← v.getNat?)
  | n => return .num (← n.getInt?)
def pob : Ob → Json | .none => .null | .num n => toJson n | .txt t => .arr #["t", pt t] | .obj n => .arr #["o", toJson n]
def jdict {A B : Type} (f : Json → J A) (g : Json → J B) (j : Json) : J (Dict A B) := do (← jl j).mapM fun p => do return (← f (← p.getArrVal? 0), ← g (← p.getArrVal? 1))
def pdict {A B : Type} (f : A → Json) (g : B → Json) (d : Dict A B) : Json := .arr (d.map fun p => .arr #[f p.1, g p.2]).toArray
def jint (j : Json) : J Int := j.getInt?
def pint (n : Int) : Json := toJson n
def jkey (p : Json) : J Key := do return (← jt (← p.getArrVal? 0), ← (← p.getArrVal? 1).getInt?)
def pkey (k : Key) : Json := .arr #[pt k.1, toJson k.2]
def jfn (p : Json) : J Fn := do return ⟨← jt (← p.getArrVal? 0), ← jopt jt (← p.getArrVal? 1), ← jt (← p.getArrVal? 2)⟩
def pfn (f : Fn) : Json := .arr #[pt f.file, (match f.mod with | some m => pt m | none => .null), pt f.name]
def jpair (p : Json) : J (Fn × Fn) := do return (← jfn (← p.getArrVal? 0), ← jfn (← p.getArrVal? 1))
def ppair (p : Fn × Fn) : Json := .arr #[pfn p.1, pfn p.2]
def jitem (j : Json) : J Item := do match j with
  | .arr #[k, v] => if k == "t" then return .txt (← jt v) else if k == "e" then return .bad (← jtold v) else return .bytes
  | _ => throw "item"
def jarg (j : Json) : J Arg := do match j with
  | .null => return .none
  | .arr #[t, l, s] => return .iter (← match t with | .bool b => pure (.ok b) | n => do pure (.error (.ext (← n.getNat?)))) (← (← jl l).mapM jitem) (← jopt (fun n => do return .ext (← n.getNat?)) s)
  | _ => throw "arg"
def pig (s : Ignore) : Json := .arr #[.arr ((sortKey (fun t : Txt => [t]) s.mods).map pt).toArray, .arr (s.dirs.map pt).toArray, pdict pt pint s.known]
def pcov {A B C : Type} (f : A → Json) (g : B → Json) (h : C → Json) (s : Cov A B C) : Json :=
  .arr #[pdict f pint s.res.counts, pdict g pint s.res.called, pdict h pint s.res.callers, pdict f pint s.counter, pob s.infile, pob s.outfile, .bool s.given, .bool s.givenCalled, .bool s.givenCallers]
def jloaded {A B C : Type} (f : Json → J A) (g : Json → J B) (h : Json → J C) (j : Json) : J (Loaded A B C) := do match ← jl j with
  | [a, b, c] => return .three (← jopt (jdict f jint) a) (← jopt (jdict g jint) b) (← jopt (jdict h jint) c)
  | [n] => return .items (← n.getNat?)
  | [c, t] => return .bad (← jtold (.arr #[c, t]))
  | _ => throw "loaded"
def isOSn : Exc → Bool | .ext n => 10 ≤ n && n < 20 | _ => false
def boom (n : Nat) : Txt := tx "boom" ++ digits n
def strOf (e : Exc) (w : Wd) : R Txt × Wd := match e with | .ext n => w.val #["str", toJson n] (boom n) | .raised _ t => (.ok t, w) | .typeError t => (.ok t, w) | _ => (.ok [], w)
/-- Texts with their `repr` -/
def reprs (d : Dict Txt Txt) (t : Txt) : Txt := (d.get t).getD (tx "?")
def jhost {A B C : Type} (l : Loaded A B C) (rs : Dict Txt Txt) (clock : Num) : Host A B C Wd where
  truth n w := w.bool #["bool", toJson n]
  repr o w := match o with | .txt t => (.ok (reprs rs t), w) | .obj n => w.val #["repr", toJson n] (tx "<obj>") | .num n => (decR n, w) | .none => (.ok (tx "None"), w)
  clock w := w.val #["clock"] clock
  opens o w := w.val #["open", pob o, "rb"] 1
  load _ w := w.val #["load"] l
  close _ w := w.op #["close"]
  isA e k := match e, k with | .ext n, .os => 10 ≤ n && n < 20 | .ext n, .eof => n = 20 | .ext n, .value => n = 21 | .raised c _, .value => c = tx "ValueError" | _, _ => false
  str := strOf
  stderr t w := w.op #["err", pt t]
def jgfile (j : Json) : J GFile := do match j with
  | .null => return .none | .arr #[_, v] => return .txt (← jt v) | n => return .num (← n.getInt?)
def jframe (j : Json) : J Frame := do return ⟨← getNat j "code", ← jt (← field j "file"), ← jt (← field j "name"), ← getInt j "line", ← jgfile (← field j "gfile")⟩
def jig (j : Json) : J Ignore := do return ⟨← (← jl (← j.getArrVal? 0)).mapM jt, ← (← jl (← j.getArrVal? 1)).mapM jt, ← jdict jt jint (← j.getArrVal? 2)⟩
def jouter (j : Json) : J (Outer Wd) := do
  let things ← (← jl (← field j "things")).mapM fun t => do return (← (← t.getArrVal? 0).getNat?, ← (← t.getArrVal? 1).getStr?, ← (← jl (← t.getArrVal? 2)).mapM (·.getNat?))
  let find (n : Nat) := (things.find? fun t => t.1 = n).getD (n, "o", [])
  let clock ← jnum (← field j "clock")
  let text ← jt (← field j "text")
  return {
    referrers := fun n w => w.val #["refs", toJson n] (find n).2.2, isFunc := fun n => (find n).2.1 == "f", isDict := fun n => (find n).2.1 == "d"
    hasBases := fun n w => if (find n).2.1 == "o" then w.bool #["bases", toJson n] else (.ok false, w)
    nameOf := fun n w => w.val #["name", toJson n] (tx "C" ++ digits n), write := fun t w => w.op #["out", pt t], clock := fun w => w.val #["clock"] clock
    getline := fun f n w => w.val #["getline", pt f, toJson n] text, truth := fun n w => w.bool #["bool", toJson n] }
def jcache (j : Json) : J Cache := jdict (·.getNat?) (jopt jt) j
def pcache (c : Cache) : Json := pdict (fun n : Nat => toJson n) (fun o => match o with | some t => pt t | none => .null) c
def jtracer (j : Json) : J Tracer := do
  let loc ← jopt (·.getStr?) (← field j "loc")
  return { infile := ← job (← field j "infile"), outfile := ← job (← field j "outfile"), ignore := ← jig (← field j "ignore"), counts := ← jdict jkey jint (← field j "counts"), donothing := 0
           trace := ← job (← field j "trace"), called := ← jdict jfn jint (← field j "called"), callers := ← jdict jpair jint (← field j "callers"), start := ← jopt jnum (← field j "start")
           global := none, loc := loc.map fun _ => .trace }
def ploc : Option Local → Json | none => .null | some .traceAndCount => "localtrace_trace_and_count" | some .trace => "localtrace_trace" | some .count => "localtrace_count"
def jtok (j : Json) : J Tok := do return ⟨← (← j.getArrVal? 0).getNat?, ← (← j.getArrVal? 1).getInt?, ← (← j.getArrVal? 2).getInt?⟩
def penc : Option Txt → Json | none => .null | some t => pt t
partial def jconst2 (j : Json) : J Const := do match j with
  | .null => return .other
  | j => return .code (← (← jl (← j.getArrVal? 0)).mapM (jopt jint)) (← (← jl (← j.getArrVal? 1)).mapM jconst2)
def jfiles (j : Json) : J (Files Wd) := do
  let toks ← (← jl (← field j "tokens")).mapM jtok
  let stop ← jopt (fun n => do return Exc.ext (← n.getNat?)) (← field j "stop")
  let rs ← jdict jt jt (← field j "reprs")
  let text ← jt (← field j "text")
  let enc ← jt (← field j "enc")
  let code ← match ← jconst2 (← field j "code") with | .code l c => pure (l, c) | .other => pure ([], [])
  return {
    opens := fun n e w => w.val #["open", pt n, penc e] 1, source := fun n w => w.val #["source", pt n] 2, create := fun n e w => w.val #["create", pt n, penc e] 3
    tokens := fun _ w => ((toks, stop), { w with log := w.log.push (.arr #["tokens"]) }), read := fun _ w => w.val #["read"] text, encoding := fun _ => enc
    write := fun _ t w => w.op #["write", pt t], close := fun _ w => w.op #["close"], compile := fun p n w => w.val #["compile", pt p, pt n] code
    isOS := isOSn, str := strOf, repr := reprs rs, stderr := fun t w => w.op #["err", pt t] }
def plines (d : Lines) : Json := pdict (fun o : Option Int => match o with | none => .null | some n => toJson n) pint d
def jdisk (j : Json) : J (Disk Wd) := do
  let path ← (← jl (← field j "path")).mapM jitem
  let extra ← (← jl (← field j "extra")).mapM (·.getInt?)
  return {
    out := fun t w => w.op #["out", pt t], err := fun t w => w.op #["err", pt t], truth := fun n w => w.bool #["bool", toJson n], isfile := fun n w => w.bool #["isfile", pt n]
    abspath := fun n w => w.val #["abspath", pt n] (if starts [47] n then n else tx "/cwd/" ++ n), makedirs := fun n b w => w.val #["makedirs", pt n, .bool b] (), path := fun _ => path
    lnotab := fun n w => w.val #["lnotab", pt n] [(some (n.length : Int), 1)], getlines := fun n w => w.val #["getlines", pt n] [n, tx "x"]
    openRead := fun n w => w.val #["openRead", pt n] 1, detect := fun _ w => w.val #["detect"] (tx "utf-9"), close := fun _ w => w.op #["close"]
    writeFile := fun p s l h e w => w.val #["file", pt p, .arr (s.map pt).toArray, plines l, pdict pint pint h, pt e] ((h.length : Int), (extra.getD (p.length % (extra.length + 1)) (h.length : Int)))
    openWrite := fun o w => w.val #["openWrite", pob o] 4, dump := fun _ s w => w.val #["dump", pdict pkey pint s.counts, pdict pfn pint s.called, pdict ppair pint s.callers] ()
    isOS := isOSn, str := strOf }
def pgval : GVal → Json | .none => .null | .txt t => .arr #["t", pt t] | .obj n => .arr #["o", toJson n]
def ptexts (l : List Txt) : Json := .arr (l.map pt).toArray
def jshell (argv : List Txt) : ArgMod.Cmd.Shell Wd Exc where
  toInt _ := none
  digit c := 48 ≤ c && c ≤ 57
  closest _ _ := none
  newParser w := (.ok (), w)
  argv w := (.ok argv, w)
  printError _ m w := w.val #["error", pt m] ()
  printHelp _ w := w.val #["help"] ()
  printText t w := w.val #["text", pt t] ()
def jprog (j : Json) : J (Prog Wd) := do
  let vars ← jdict jt jt (← field j "vars")
  let user ← jdict jt jt (← field j "user")
  let lib ← jt (← field j "lib")
  let exec ← jt (← field j "exec")
  let zero ← jt (← field j "zero")
  let file ← jt (← field j "filename")
  let parent ← jt (← field j "parent")
  let quiet (e : Array Json) (w : Wd) : Wd := { w with log := w.log.push (.arr e) }
  return {
    refuse := fun _ w => (.ext 0, w), getPath := fun n w => w.val #["path", pt n] (if n = tx "stdlib" then lib else exec)
    expandvars := fun t w => w.val #["vars", pt t] ((vars.get t).getD t), expanduser := fun t w => w.val #["user", pt t] ((user.get t).getD t)
    coverage := fun f w => w.val #["coverage", pt f, pt f] 1
    tracer := fun t w => w.val #["tracer", .bool t.count, .bool t.trace, .bool t.countfuncs, .bool t.countcallers, ptexts t.ignoremods, ptexts t.ignoredirs, penc t.file, penc t.file, .bool t.timing] 2
    results := fun t w => w.val #["results", toJson t] 3, runctx := fun t c g w => w.val #["runctx", toJson t, toJson c, pdict pt pgval g] ()
    write := fun r m s d w => w.val #["write", toJson r, .bool m, .bool s, penc d] (), details := fun n w => w.val #["details", pt n] ⟨7, file, parent, 8, 9⟩
    setArgv := fun l w => quiet #["argv", ptexts l] w, setPath0 := fun d w => w.val #["path0", pt d] (), argv0 := fun w => w.val #["argv0"] zero
    openCode := fun n w => w.val #["open_code", pt n] 4, read := fun _ w => w.val #["read"] 5, close := fun _ w => w.op #["close"], compile := fun _ n w => w.val #["compile", pt n] 6
    isOS := isOSn, isExit := fun e => match e with | .ext 6 => true | _ => false, str := strOf }
def runFiles (fn : String) (j : Json) : J Json := do
  let g := field j
  let ok (l : List Json) : J Json := return Json.mkObj [("ok", .arr l.toArray)]
  let unit : Unit → Json := fun _ => .null
  let w : Wd ← match j.getObjVal? "script" with | .ok _ => jwd j | .error _ => pure {}
  match fn with
  | "modname" =>
    let a : PyLean.TextLibs.Path.PathArg ← match ← jl (← g "path") with
      | [k, v] => do
        if k == "s" then pure (.val ⟨false, ← jt v⟩) else if k == "b" then pure (.val ⟨true, ← jt v⟩) else if k == "p" then pure (.fsp "P" (.ok (some ⟨false, ← jt v⟩)) "")
        else pure (.other (← v.getStr?))
      | _ => throw "path"
    match modname a with
    | .ok v => ok [.arr #["ok", .arr #[.bool v.isb, pt v.s]]]
    | .error (.typeError m) => ok [.arr #["TypeError", pt (tx m)]]
    | .error _ => throw "exception"
  | "full" => ok [pres pt (fullmodname (← jt (← g "name")) (← (← jl (← g "path")).mapM jitem))]
  | "ignoreinit" => ok [pres pig (ignoreInit (← jarg (← g "mods")) (← jarg (← g "dirs")))]
  | "covinit" =>
    let W := jhost (← jloaded jt jt jt (← g "loaded")) (← jdict jt jt (← g "reprs")) (.i 0)
    let d := jopt (jdict jt jint)
    let r := covInit W (← d (← g "counts")) (← d (← g "called")) (← job (← g "infile")) (← d (← g "callers")) (← job (← g "outfile")) w
    ok [pres (pcov pt pt pt) r.1, .arr r.2.log]
  | "results" =>
    let t ← jtracer (← g "tracer")
    let W := jhost (← jloaded jkey jfn jpair (← g "loaded")) (← jdict jt jt (← g "reprs")) (.i 0)
    let r := results W t w
    ok [pres (pcov pkey pfn ppair) r.1, pdict pkey pint r.2.1.counts, pdict pfn pint r.2.1.called, pdict ppair pint r.2.1.callers, .arr r.2.2.log]
  | "init" =>
    let W : Host Txt Txt Txt Wd := jhost (.items 0) [] (← jnum (← g "clock"))
    let has (k : String) := (j.getObjVal? k).toOption
    let ob (k : String) (d : Ob) : J Ob := match has k with | some v => job v | none => pure d
    let ar (k : String) (d : Arg) : J Arg := match has k with | some v => jarg v | none => pure d
    let z : TArgs := {}
    let a : TArgs := ⟨← ob "count" z.count, ← ob "trace" z.trace, ← ob "countfuncs" z.countfuncs, ← ob "countcallers" z.countcallers, ← ar "ignoremods" z.ignoremods, ← ar "ignoredirs" z.ignoredirs,
      ← ob "infile" z.infile, ← ob "outfile" z.outfile, ← ob "timing" z.timing⟩
    let r := traceInit W a w
    let gl : Option Global → Json | none => .null | some .lt => "globaltrace_lt" | some .countfuncs => "globaltrace_countfuncs" | some .trackcallers => "globaltrace_trackcallers"
    ok [pres (fun t : Tracer => .arr #[pob t.infile, pob t.outfile, pig t.ignore, pdict pkey pint t.counts, toJson t.donothing, pob t.trace, pdict pfn pint t.called, pdict ppair pint t.callers,
      (match t.start with | none => .null | some n => pnum n), gl t.global, ploc t.loc]) r.1, .arr r.2.log]
  | "function" => let r := functionOf (← jouter j) (← jframe (← g "frame")) (← jcache (← g "cache")) w; ok [pres pfn r.1, pcache r.2.1, .arr r.2.2.log]
  | "track" => let r := trackcallers (← jouter j) (← jframe (← g "frame")) (← jopt jframe (← g "back")) (← jt (← g "why")) (← jdict jpair jint (← g "callers")) (← jcache (← g "cache")) w
               ok [pres unit r.1, pdict ppair pint r.2.1, pcache r.2.2.1, .arr r.2.2.2.log]
  | "countfuncs" => let r := countfuncs (← jouter j) (← jframe (← g "frame")) (← jt (← g "why")) (← jdict jfn jint (← g "called")) (← jcache (← g "cache")) w
                    ok [pres unit r.1, pdict pfn pint r.2.1, pcache r.2.2.1, .arr r.2.2.2.log]
  | "hook" =>
    let f : LtFn := match ← getStr j "which" with | "globaltrace_lt" => globalLt | "localtrace_trace" => localTrace | _ => localTraceCount
    let r := f (← jouter j) (← jtracer (← g "tracer")) (← jframe (← g "frame")) (← jt (← g "why")) w
    ok [pres (fun o => match o with | none => .null | some _ => "loc") r.1, pig r.2.1.ignore, pdict pkey pint r.2.1.counts, .arr r.2.2.log]
  | "strings" => let r := findStrings (← jfiles j) (← jt (← g "name")) (← jopt jt (← g "encoding")) w; ok [pres (pdict pint pint) r.1, .arr r.2.log]
  | "exec" => let r := executable (← jfiles j) (← jt (← g "name")) w; ok [pres plines r.1, .arr r.2.log]
  | "file" =>
    let r := writeFile (← jfiles j) (← jt (← g "name")) (← (← jl (← g "lines")).mapM jt) (← jdict (jopt jint) jint (← g "lnotab")) (← jdict jint jint (← g "hit")) (← jopt jt (← g "encoding")) w
    ok [pres (fun p : Int × Int => .arr #[toJson p.1, toJson p.2]) r.1, .arr r.2.log]
  | "main" => let r := TraceArgs.main (jshell (← (← jl (← g "args")).mapM jt)) (← jprog j) w; ok [pres unit r.1, .arr r.2.log]
  | "write" =>
    let has (k : String) := (j.getObjVal? k).toOption
    let ob (k : String) (d : Ob) : J Ob := match has k with | some v => job v | none => pure d
    let z : WArgs := {}
    let cd ← match has "coverdir" with | some v => jopt jt v | none => pure z.coverdir
    let a : WArgs := ⟨← ob "show_missing" z.missing, ← ob "summary" z.summary, cd, ← ob "ignore_missing_files" z.ignoreMissing⟩
    let s : Results Key Fn (Fn × Fn) := ⟨← jdict jkey jint (← g "counts"), ← jdict jfn jint (← g "called"), ← jdict jpair jint (← g "callers")⟩
    let r := writeResults (← jdisk j) s (← job (← g "outfile")) a w
    ok [pres unit r.1, .arr r.2.log]
  | _ => throw fn
end PyLean.CoreLibs.TraceMod

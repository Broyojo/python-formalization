import PyLean.CoreLibs.Operator.NameCut
import PyLean.DiffCore
import PyLean.ImportSys.Runpy
import PyLean.ImportSys.PyCompile

/-!
Differential-testing handler for `difftest/importsys_runpy.py`: `runpy`, `pkgutil` and
`py_compile` (`ImportSys/Runpy.lean`, `Pkgutil.lean`, `ResolveName.lean`, `PyCompile.lean`).
The case's world holds the tables the Python fakes follow; `mkOps` answers every callback from
the same tables and logs the calls the fakes log. Objects of the world are `.ref n`; harness
modules are `.mod k` (dicts `0 .. nh-1`); a stream opened by `io.open_code` is `.ref (3000 +
sid)`, the text file of `open` is `.ref 0`.
-/

namespace PyLean.ImportSys.Run.Diff

open Lean PyLean.ImportSys PyLean.ImportSys.Run

structure World where
  j : Json
  attrs : List ((Nat × String) × Json)
  calls : List (Nat × List Json)
  truthy : List (Nat × Json)
  iters : List (Nat × List Json)
  kinds : List (Nat × String)
  code : List (Nat × List Json)
  tuples : List (Nat × List Json)
  fs : List (String × Json)
  imp : List (String × Json)
  impmod : List (String × Json)
  files : List (String × Json)
  tree : List (String × Json)
  zc : List (String × List String)
  sfx : List String
  exe : String
  nh : Nat

structure DU where
  log : Array Json := #[]
  cnt : List (Nat × Nat) := []
  streams : List (List Nat × Nat) := []
  lines : List Json := []
  warns : Array String := #[]
  kept : List ModInfo := []

def arr (j : Json) (k : String) : List Json :=
  match j.getObjVal? k with
  | .ok (.arr a) => a.toList
  | _ => []

def gk (j : Json) (k : String) : Json := (j.getObjVal? k).toOption.getD .null

def at_ (j : Json) (i : Nat) : Json :=
  match j with
  | .arr a => a.getD i .null
  | _ => .null

def jstr (j : Json) : String := (j.getStr?).toOption.getD ""
def jnat (j : Json) : Nat := (j.getNat?).toOption.getD 0
def jlist (j : Json) : List Json := match j with | .arr a => a.toList | _ => []

def strPairs (j : Json) (k : String) : List (String × Json) :=
  (arr j k).map fun e => (jstr (at_ e 0), at_ e 1)

def natPairs (j : Json) (k : String) : List (Nat × Json) :=
  (arr j k).map fun e => (jnat (at_ e 0), at_ e 1)

def parseWorld (w : Json) : World where
  j := w
  attrs := (arr w "attrs").map fun e => ((jnat (at_ e 0), jstr (at_ e 1)), at_ e 2)
  calls := (natPairs w "calls").map fun (i, l) => (i, jlist l)
  truthy := natPairs w "truthy"
  iters := (natPairs w "iters").map fun (i, l) => (i, jlist l)
  kinds := (natPairs w "kinds").map fun (i, k) => (i, jstr k)
  code := (natPairs w "code").map fun (i, l) => (i, jlist l)
  tuples := (natPairs w "tuples").map fun (i, l) => (i, jlist l)
  fs := strPairs w "fs"
  imp := strPairs w "imp"
  impmod := strPairs w "impmod"
  files := strPairs w "files"
  tree := strPairs w "tree"
  zc := (strPairs w "zc").map fun (a, l) => (a, (jlist l).map jstr)
  sfx := (arr w "sfx").map jstr
  exe := jstr (gk w "executable")
  nh := (arr w "hmods").length

/-! ### Values -/

def mkExc (r : Json) : PExc :=
  let cls := jstr (at_ r 0)
  let arg := jstr (at_ r 1)
  let msg := if cls = "KeyError" then pyRepr arg else arg
  let name := if cls = "ImportError" || cls = "ModuleNotFoundError" then (at_ r 2).getStr?.toOption
    else none
  { mro := mroOf cls, msg, name }

/-- A world value (never a raise). -/
def pv (j : Json) : Obj :=
  match j with
  | .null => .none
  | .bool b => .bool b
  | .str s => .str s
  | .num _ => .int ((j.getInt?).toOption.getD 0)
  | _ =>
    match j.getObjVal? "o" with
    | .ok n => .ref (jnat n)
    | .error _ => .mod (jnat (gk j "md"))

def isRaise (j : Json) : Bool := (j.getObjVal? "r").toOption.isSome

/-- A scripted result: a value, or `{"r": ...}` raised. -/
def dv (j : Json) : RM DU Obj :=
  if isRaise j then raise (mkExc (gk j "r")) else pure (pv j)

partial def eo (W : World) (s : St DU) : Obj → Json
  | .none => .null
  | .str x => toJson x
  | .int n => toJson n
  | .bool b => toJson b
  | .ref i => if i ≥ 1000 then toJson "?" else Json.mkObj [("o", toJson i)]
  | .mod d =>
    if d < W.nh then Json.mkObj [("md", toJson d)]
    else Json.mkObj [("nm", match lk "__name__" (dictGet d s) with
      | some v => eo W s v | none => .null)]
  | .dict d => Json.mkObj [("d", Json.arr ((dictGet d s).map fun (k, v) =>
      Json.arr #[toJson k, eo W s v]).toArray)]

def encE (e : PExc) : Json :=
  Json.mkObj [("exc", Json.arr #[toJson e.cls, toJson e.msg,
    match e.name with | some n => toJson n | none => .null,
    match e.cause with | some c => toJson c | none => .null])]

/-! ### The callbacks -/

def pushLog (s : St DU) (j : Json) : St DU := { s with u := { s.u with log := s.u.log.push j } }

def logJ (j : Json) : RM DU Unit := modS fun s => { s with u := { s.u with log := s.u.log.push j } }

def nextRes (i : Nat) (rs : List Json) : RM DU Json := fun s =>
  let n := (s.u.cnt.lookup i).getD 0
  let cnt := (i, n + 1) :: s.u.cnt.filter (·.1 != i)
  ({ s with u := { s.u with cnt } }, .ok (rs.getD (min n (rs.length - 1)) .null))

def jo (W : World) (s : St DU) (o : Obj) : Json := eo W s o

def notFound (n : String) : Json :=
  Json.mkObj [("r", Json.arr #[toJson "ModuleNotFoundError", toJson s!"No module named {pyRepr n}",
    toJson n])]

/-- `__import__` / `import_module` table entry: effects on `sys.modules`, then the result. -/
def impEntry (j : Json) : RM DU Obj := do
  match j.getObjVal? "set" with
  | .ok sets =>
    for e in jlist sets do
      modSet (jstr (at_ e 0)) (pv (at_ e 1))
    dv (gk j "then")
  | .error _ => dv j

def attrErr (tp n : String) : PExc := mkE "AttributeError" s!"'{tp}' object has no attribute '{n}'"

def fsTree (W : World) (p : String) : Option Json := W.tree.lookup p

def treeKind (j : Json) : String :=
  match j with
  | .str k => k
  | _ => "dir"

def dropTo (n : Nat) (l : List Nat) : List Nat := l.drop n

def stdinSplit (s : String) : List String :=
  let parts := splitStr '\n' s
  let n := parts.length
  ((List.range n).zip parts).filterMap fun (i, p) =>
    if i + 1 < n then some (p ++ "\n") else if p.isEmpty then none else some p

def cfsStr (p : String) (opt : OptArg) : String :=
  let d := rpartition0' p
  let b := rpartition2' p
  let stem := let st := rpartition0 b; if st.isEmpty then b else st
  let tag := match opt with
    | .int n => s!".opt-{n}"
    | _ => ""
  (if d.isEmpty then "" else d ++ "/") ++ "__pycache__/" ++ stem ++ ".cpython-315" ++ tag ++ ".pyc"
where
  rpartition0' (s : String) : String :=
    match rfindChar '/' s.toList with
    | some i => String.ofList (s.toList.take i)
    | none => ""
  rpartition2' (s : String) : String :=
    match rfindChar '/' s.toList with
    | some i => String.ofList (s.toList.drop (i + 1))
    | none => s

def truncNum (j : Json) : Int :=
  match j with
  | .num n => n.mantissa.tdiv (10 ^ n.exponent)
  | _ => 0

def bytesJ (l : List Nat) : Json := Json.arr (l.map toJson).toArray

/-- `exec(code, g)`: the code's actions. -/
def execActs (W : World) (g : Nat) : List Json → RM DU Unit
  | [] => pure ()
  | a :: rest => do
    let op := jstr (at_ a 0)
    match op with
    | "set" => dictUpdate g [(jstr (at_ a 1), pv (at_ a 2))]
    | "raise" => raise (mkExc (at_ a 1))
    | "argv0" => setArgv0 (pv (at_ a 1))
    | "argvclear" => modS fun s => { s with argv := [] }
    | "getargv0" => do let v ← argv0; dictUpdate g [(jstr (at_ a 1), v)]
    | "moddel" => modS fun s => { s with modules := delK (jstr (at_ a 1)) s.modules }
    | "modset" => modSet (jstr (at_ a 1)) (pv (at_ a 2))
    | "getmod" => do
      let v ← modGet (jstr (at_ a 2))
      dictUpdate g [(jstr (at_ a 1), v.getD (.str "absent"))]
    | "pathclear" => modS fun s => { s with path := [] }
    | _ => pure ()
    execActs W g rest

def mkOps (W : World) (a : Json) : Ops DU where
  getAttr o n := fun s =>
    match o with
    | .ref i =>
      let kind := W.kinds.lookup i
      let s := if kind.isNone then pushLog s (Json.arr #[toJson "getattr", toJson i, toJson n]) else s
      match W.attrs.lookup (i, n) with
      | some j => dv j s
      | none =>
        match kind, n with
        | some "ff", "path" => (s, .ok (.str "/nowhere"))
        | some "zip", "archive" => (s, .ok (.str "/z.zip"))
        | some "zip", "prefix" => (s, .ok (.str ""))
        | some "ff", _ => (s, .error (attrErr "FF" n))
        | some "zip", _ => (s, .error (attrErr "Z" n))
        | _, _ => (s, .error (attrErr "FO" n))
    | .mod d =>
      match lk n (dictGet d s) with
      | some v => (s, .ok v)
      | none =>
        let nm := match lk "__name__" (dictGet d s) with | some (.str x) => x | _ => "?"
        (s, .error (mkE "AttributeError" s!"module '{nm}' has no attribute '{n}'"))
    | o => (s, .error (attrErr o.tpName n))
  call f args := fun s =>
    match f with
    | .ref i =>
      let s := pushLog s (Json.arr #[toJson "call", toJson i, Json.arr (args.map (eo W s)).toArray])
      match W.calls.lookup i with
      | some rs => (do let j ← nextRes i rs; dv j) s
      | none => (s, .error (mkE "TypeError" "'FO' object is not callable"))
    | o => (s, .error (mkE "TypeError" s!"'{o.tpName}' object is not callable"))
  truthy o := fun s =>
    match o with
    | .ref i =>
      if (W.kinds.lookup i).isSome then (s, .ok true)
      else
        let s := pushLog s (Json.arr #[toJson "bool", toJson i])
        match W.truthy.lookup i with
        | some (.bool b) => (s, .ok b)
        | some j => (do let _ ← dv j; pure true) s
        | none => (s, .ok true)
    | _ => (s, .ok true)
  item o n := fun s =>
    match o with
    | .ref 0 =>
      let s := pushLog s (Json.arr #[toJson "next", toJson 0, toJson n])
      match s.u.lines[n]? with
      | some j => (s, .ok (some (pv j)))
      | none => (s, .ok none)
    | .ref i =>
      match W.iters.lookup i with
      | none => (s, .error (mkE "TypeError" "'FO' object is not iterable"))
      | some items =>
        let s := pushLog s (Json.arr #[toJson "next", toJson i, toJson n])
        match items[n]? with
        | some j => (do let v ← dv j; pure (some v)) s
        | none => (s, .ok none)
    | o => (s, .error (mkE "TypeError" s!"'{o.tpName}' object is not iterable"))
  unpack2 o := fun s =>
    match o with
    | .ref i =>
      match W.tuples.lookup i with
      | some [x, y] => (s, .ok (pv x, pv y))
      | some l =>
        if l.length > 2 then
          (s, .error (mkE "ValueError" s!"too many values to unpack (expected 2, got {l.length})"))
        else (s, .error (mkE "ValueError" s!"not enough values to unpack (expected 2, got {l.length})"))
      | none => (s, .error (mkE "TypeError" "cannot unpack non-iterable FO object"))
    | o => (s, .error (mkE "TypeError" s!"cannot unpack non-iterable {o.tpName} object"))
  import_ n := do
    logJ (Json.arr #[toJson "import", toJson n])
    let _ ← impEntry ((W.imp.lookup n).getD (notFound n))
    pure ()
  importModule n := do
    logJ (Json.arr #[toJson "import_module", toJson n])
    impEntry ((W.impmod.lookup n).getD (notFound n))
  findSpec n := do
    logJ (Json.arr #[toJson "find_spec", toJson n])
    dv ((W.fs.lookup n).getD .null)
  warn m := modS fun s => { s with u := { s.u with warns := s.u.warns.push m } }
  exec code g := fun s =>
    match code with
    | .ref i =>
      let s := pushLog s (Json.arr #[toJson "exec", toJson i, eo W s (.dict g)])
      execActs W g ((W.code.lookup i).getD []) s
    | _ => (s, .error (mkE "TypeError" "exec() arg 1 must be a string, bytes or code object"))
  dictOf o := match o with
    | .ref i => if (W.kinds.lookup i).isNone then fun s =>
        (pushLog s (Json.arr #[toJson "getattr", toJson i, toJson "__dict__"]), .error (attrErr "FO" "__dict__"))
      else raise (attrErr o.tpName "__dict__")
    | _ => raise (attrErr o.tpName "__dict__")
  executable := W.exe
  fsdecode o := match o with
    | .str p => pure p
    | o => raise (mkE "TypeError" s!"expected str, bytes or os.PathLike object, not {NameCut.cut200 (NameCut.short o.tpName)}")
  abspath p := do
    logJ (Json.arr #[toJson "abspath", toJson p])
    pure ("/abs/" ++ p)
  openCode p := do
    logJ (Json.arr #[toJson "open_code", toJson p])
    match W.files.lookup p with
    | some (.arr b) => fun s =>
      let sid := s.u.streams.length
      ({ s with u := { s.u with streams := s.u.streams ++ [(b.toList.map jnat, 0)] } },
        .ok (.ref (3000 + sid)))
    | _ => raise (mkE "FileNotFoundError" s!"no file {p}")
  read f n := fun s =>
    match f with
    | .ref k =>
      let sid := k - 3000
      let s := pushLog s (Json.arr #[toJson "read", toJson sid, match n with | some x => toJson x | none => .null])
      match s.u.streams[sid]? with
      | some (d, pos) =>
        let rest := d.drop pos
        let b := match n with | some x => rest.take x | none => rest
        ({ s with u := { s.u with streams := s.u.streams.set sid (d, pos + b.length) } }, .ok b)
      | none => (s, .ok [])
    | _ => (s, .ok [])
  close f := match f with
    | .ref 0 => logJ (Json.arr #[toJson "fclose"])
    | .ref k => logJ (Json.arr #[toJson "close", toJson (k - 3000)])
    | _ => pure ()
  marshalLoad f := do
    match f with
    | .ref k => logJ (Json.arr #[toJson "mload", toJson (k - 3000)])
    | _ => pure ()
    dv (gk W.j "mload")
  compile src fname module := do
    logJ (Json.arr #[toJson "compile", bytesJ src, toJson fname, toJson "exec", toJson module])
    dv (gk W.j "compile")
  kindOf o := match o with
    | .ref i => match W.kinds.lookup i with
      | some "ff" => .fileFinder
      | some "zip" => .zip
      | _ => .other
    | _ => .other
  zipKeys arch := match W.zc.lookup arch with
    | some l => pure l
    | none => raise (keyErr arch)
  suffixes := W.sfx
  isdir p := do
    logJ (Json.arr #[toJson "isdir", toJson p])
    pure (match fsTree W p with | some j => treeKind j != "file" && treeKind j != "link" | none => false)
  isfile p := do
    logJ (Json.arr #[toJson "isfile", toJson p])
    pure (match fsTree W p with | some j => treeKind j == "file" | none => false)
  islink p := do
    logJ (Json.arr #[toJson "islink", toJson p])
    pure (match fsTree W p with | some j => treeKind j == "link" | none => false)
  pexists p := do
    logJ (Json.arr #[toJson "exists", toJson p])
    pure (fsTree W p).isSome
  listdir p := do
    logJ (Json.arr #[toJson "listdir", toJson p])
    match fsTree W p with
    | none => raise (mkE "FileNotFoundError" s!"no dir {p}")
    | some (.str "unreadable") => raise (mkE "PermissionError" s!"denied {p}")
    | some (.str _) => raise (mkE "NotADirectoryError" s!"not a dir {p}")
    | some j => pure ((jlist j).map jstr)
  bootLoad spec := fun s =>
    let s := pushLog s (Json.arr #[toJson "load", eo W s spec])
    dv (gk W.j "load") s
  openText p := do
    logJ (Json.arr #[toJson "open", toJson p])
    match W.files.lookup p with
    | some (.arr l) => fun s => ({ s with u := { s.u with lines := l.toList } }, .ok (.ref 0))
    | some j => if isRaise j then raise (mkExc (gk j "r")) else raise (mkE "OSError" s!"cannot open {p}")
    | none => raise (mkE "OSError" s!"cannot open {p}")
  getenv _ := pure ((gk W.j "env").getStr?.toOption)
  cacheFromSource p opt := do
    logJ (Json.arr #[toJson "cfs", toJson p, match opt with
      | .absent => toJson "absent" | .int n => toJson n | .empty => toJson ""])
    pure (cfsStr p opt)
  makedirs d := do
    logJ (Json.arr #[toJson "makedirs", toJson d])
    let _ ← dv (gk W.j "makedirs")
    pure ()
  getData p := do
    logJ (Json.arr #[toJson "get_data", toJson p])
    let j := gk W.j "data"
    if isRaise j then raise (mkExc (gk j "r")) else pure ((jlist j).map jnat)
  sourceToCode data path opt := do
    logJ (Json.arr #[toJson "source_to_code", bytesJ data, toJson path, toJson opt])
    let j := gk W.j "stc"
    match j with
    | .str c => pure (.str c)
    | _ =>
      let r := gk j "r"
      if jstr (at_ r 0) = "SyntaxError" then
        raise { mro := syntaxErrorMro, msg := if jstr (at_ r 1) = "bad" then path else "<string>" }
      else raise (mkExc r)
  formatExcOnly e := pure (jstr (gk (gk W.j "sxfmt") e.msg))
  pathStats p := do
    logJ (Json.arr #[toJson "path_stats", toJson p])
    let st := gk W.j "stats"
    pure (truncNum (at_ st 0), (at_ st 1).getInt?.toOption.getD 0)
  sourceHash data := do
    logJ (Json.arr #[toJson "source_hash", bytesJ data])
    pure ((arr W.j "hash").map jnat)
  dumps code := match code with
    | .str c => pure ((jlist (gk (gk W.j "dumps") c)).map jnat)
    | _ => pure []
  calcMode p := do
    logJ (Json.arr #[toJson "calc_mode", toJson p])
    pure (jnat (gk W.j "mode"))
  writeAtomic p data m := do
    logJ (Json.arr #[toJson "write", toJson p, bytesJ data, toJson m])
    let _ ← dv (gk W.j "write")
    pure ()
  parseArgs := pure ((gk a "quiet").getBool?.toOption.getD false, (arr a "names").map jstr)
  stdinLines := pure (stdinSplit (jstr (gk a "stdin")))
  cacheTag := pure (pv (gk a "tag"))

/-! ### Runner -/

def runpyFns : List String := ["rgmd", "rrunmod", "rasmain", "rmainmd", "rruncode", "rrmc",
  "rtemp", "rargv", "rpath", "rcode", "pimp", "piters", "pimods", "pwalk", "pdata", "pext", "pres",
  "pread", "ccomp", "cmain", "cmode"]

def POOL : List String := ["a", "a.b", "a.b.c", "__main__", "a.__main__", "a.b.__main__", "q", "q.r",
  "<run_path>", "x", "x.__main__", "p", "pre.p", "pre.q", "pre.a", "p.p", "pre.p.p", "rn", "m"]

def initSt (W : World) : St DU :=
  let w := W.j
  { modules := (strPairs w "mods").map fun (k, v) => (k, pv v)
    argv := (arr w "argv").map pv
    path := (arr w "path").map pv
    hooks := (arr w "hooks").map pv
    metaPath := (arr w "meta").map pv
    pic := (strPairs w "pic").map fun (k, v) => (k, pv v)
    dicts := (arr w "hmods").map fun e =>
      [("__name__", .str (jstr (at_ e 1))), ("__doc__", .none), ("__package__", .none),
        ("__loader__", .none), ("__spec__", .none)] ++
        (jlist (at_ e 2)).map fun kv => (jstr (at_ kv 0), pv (at_ kv 1))
    fresh := 1000
    u := {} }

def outcome (W : World) (r : St DU × Except PExc Json) (full : Bool) : Json :=
  let (s, v) := r
  let res := match v with
    | .ok j => Json.mkObj [("ok", j)]
    | .error e => encE e
  let base := [("res", res), ("log", Json.arr s.u.log), ("err", toJson s.stderr)]
  if !full then Json.mkObj base
  else Json.mkObj (base ++ [
    ("warns", toJson s.u.warns.toList),
    ("mods", Json.arr (POOL.map fun k => Json.arr #[toJson k,
      match lk k s.modules with | some v => eo W s v | none => toJson "absent"]).toArray),
    ("argv", Json.arr (s.argv.map (eo W s)).toArray),
    ("path", Json.arr (s.path.map (eo W s)).toArray),
    ("pic", Json.arr (s.pic.map fun (k, v) => Json.arr #[toJson k, eo W s v]).toArray)])

def getIg (a : Json) : Option (List (String × Obj)) :=
  match a.getObjVal? "ig" with
  | .ok (.arr l) => some (l.toList.map fun kv => (jstr (at_ kv 0), pv (at_ kv 1)))
  | _ => none

def pathArg (j : Json) : PathArg :=
  match j with
  | .null => .none
  | .str s => .str s
  | _ => match j.getObjVal? "l" with
    | .ok l => .list ((jlist l).map pv)
    | .error _ => .obj (pv j)

def mapR {α β : Type} (f : St DU → α → β) (x : RM DU α) : RM DU β := fun s =>
  match x s with
  | (s1, .ok a) => (s1, .ok (f s1 a))
  | (s1, .error e) => (s1, .error e)

def stopE : PExc := { mro := ["<stop>"], msg := "" }

def fuel : Nat := 200

def runCase (fn : String) (case : Json) : Except String Json := do
  let W := parseWorld (gk case "w")
  let a := gk case "a"
  let O := mkOps W a
  let s0 := initSt W
  let enc (s : St DU) (o : Obj) := eo W s o
  let det (s : St DU) (d : Details) := Json.arr #[toJson d.name, enc s d.spec, enc s d.code]
  let errMro := if (gk a "err").getBool?.toOption.getD false then runpyErrorMro else importErrorMro
  let r : RM DU Json := match fn with
    | "rgmd" => mapR det (gmd O errMro (jstr (gk a "name")))
    | "rmainmd" => mapR det (getMainModuleDetails O errMro)
    | "rrunmod" => mapR (fun s g => enc s (.dict g)) (runModule O (jstr (gk a "name")) (getIg a)
        (pv (gk a "rn")) ((gk a "alter").getBool?.toOption.getD false))
    | "rasmain" => mapR (fun s g => enc s (.dict g)) (runModuleAsMain O (jstr (gk a "name"))
        ((gk a "alter").getBool?.toOption.getD false))
    | "rruncode" => mapR (fun s g => Json.arr #[toJson (g == 0), enc s (.dict g)])
        (runCode O (pv (gk a "code")) 0 (getIg a) (pv (gk a "mn")) (pv (gk a "spec"))
          (pv (gk a "pkg")) (pv (gk a "script")))
    | "rrmc" => mapR (fun s g => enc s (.dict g))
        (runModuleCode O (pv (gk a "code")) (getIg a) (pv (gk a "mn")) (pv (gk a "spec"))
          (pv (gk a "pkg")) (pv (gk a "script")))
    | "rtemp" => do
      let t ← tempInit (pv (gk a "mn"))
      let rec go (t : TempMod) (out : List Json) : List Json → RM DU (List Json)
        | [] => pure out
        | op :: ops => do
          let t ← match jstr op with
            | "enter" => tempEnter t
            | "exit" => tempExit t
            | _ => do modS (fun s => { s with modules := delK t.modName s.modules }); pure t
          let st ← getS
          go t (out ++ [Json.arr (t.saved.map (enc st)).toArray]) ops
      let st ← getS
      let out ← go t [enc st t.module] (arr a "ops")
      pure (Json.arr out.toArray)
    | "rargv" => do
      let m ← argvInit (pv (gk a "v"))
      let rec go2 (m : Argv0) (out : List Json) : List Json → RM DU (List Json)
        | [] => pure out
        | op :: ops => do
          let m ← match jstr op with
            | "enter" => argvEnter m
            | "exit" => argvExit m
            | _ => do modS (fun s => { s with argv := [] }); pure m
          let st ← getS
          go2 m (out ++ [Json.arr #[enc st m.value, toJson (m.saved == m.sentinel)]]) ops
      let out ← go2 m [] (arr a "ops")
      pure (Json.arr out.toArray)
    | "rpath" => mapR (fun s g => enc s (.dict g)) (runPath O fuel (pv (gk a "path")) (getIg a)
        ((gk a "rn").getStr?.toOption))
    | "rcode" => mapR enc (getCodeFromFile O (jstr (gk a "fname")) (jstr (gk a "module")))
    | "pread" => mapR enc (do let f ← O.openCode (jstr (gk a "fname")); readCode O f)
    | "pimp" => mapR enc (getImporter O fuel (pv (gk a "item")))
    | "piters" => mapR (fun s l => Json.arr (l.map (enc s)).toArray)
        (iterImporters O fuel (jstr (gk a "name")) (fun acc i => pure (acc ++ [i])) [])
    | "pimods" => mapR (fun s l => Json.arr (l.map fun (i : ModInfo) =>
          Json.arr #[enc s i.finder, toJson i.name, enc s i.ispkg]).toArray)
        (iterModules O fuel (pathArg (gk a "path")) (jstr (gk a "prefix"))
          (fun acc i => pure (acc ++ [i])) [])
    | "pwalk" =>
      let body : List ModInfo → ModInfo → RM DU (List ModInfo) := fun acc i =>
        if acc.length + 1 ≥ 40 then fun s => ({ s with u := { s.u with kept := acc ++ [i] } },
          .error stopE)
        else pure (acc ++ [i])
      fun s =>
        let walkR := walk O fuel (pv (gk a "onerror")) body 64 (pathArg (gk a "path"))
          (jstr (gk a "prefix")) [] s
        let r : St DU × Except PExc (List ModInfo) := match walkR with
          | (s1, .error e) =>
            if e == stopE then (s1, .ok s1.u.kept)  -- the consumer's `break` after 40 items
            else (s1, .error e)
          | x => x
        mapR (fun s l => Json.arr (l.map fun (i : ModInfo) =>
          Json.arr #[enc s i.finder, toJson i.name, enc s i.ispkg]).toArray) (fun _ => r) s
    | "pdata" => mapR enc (getData O (jstr (gk a "pkg")) (jstr (gk a "res")))
    | "pext" => mapR (fun s r => match r with
        | .same o => Json.arr #[toJson "same", enc s o]
        | .list l => Json.arr #[toJson "new", Json.mkObj [("l", Json.arr (l.map (enc s)).toArray)]])
        (extendPath O fuel (pathArg (gk a "path")) (jstr (gk a "name")))
    | "pres" => mapR enc (resolveName O sreR ((gk a "strict").getBool?.toOption.getD false)
        (jstr (gk a "name")))
    | "ccomp" =>
      let im : IMode := match gk a "imode" with
        | .null => .none
        | .num _ => match (gk a "imode").getInt?.toOption with
          | some 1 => .ts | some 2 => .checked | some 3 => .unchecked | _ => .other
        | _ => .other
      mapR (fun _ r => match r with | some c => toJson c | none => .null)
        (pyCompile O (jstr (gk a "file")) ((gk a "cfile").getStr?.toOption)
          ((gk a "dfile").getStr?.toOption) ((gk a "doraise").getBool?.toOption.getD false)
          ((gk a "optimize").getInt?.toOption.getD (-1)) im ((gk a "quiet").getInt?.toOption.getD 0))
    | "cmode" => mapR (fun _ m => toJson (if m = IMode.checked then 2 else 1)) (defaultMode O)
    | "cmain" => mapR (fun _ _ => .null) (pyCompileMain O)
    | _ => raise (mkE "<unknown fn>" fn)
  let full := !["ccomp", "cmode", "cmain"].contains fn
  return Json.mkObj [("ok", outcome W (r s0) full)]

end PyLean.ImportSys.Run.Diff

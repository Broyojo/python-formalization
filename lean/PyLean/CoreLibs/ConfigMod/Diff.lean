import PyLean.DiffCore
import PyLean.CoreLibs.ConfigMod.Access

/-! Difftest of Lib/configparser.py, difftest/corelibs_configparser_diff.py. A str is a list of code points. -/

namespace PyLean.CoreLibs.ConfigMod.Tape

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli PyLean.CoreLibs.ConfigMod

/-- An object of another type: what it is, and its number. -/
structure U where
  kind : String
  id : Nat
  deriving DecidableEq, Repr
/-- An iterator: over pairs, over objects, or over the items of a proxy. -/
inductive It where | pairs (l : List (Obj U × Obj U)) | objs (l : List (Obj U)) | keys (name : Obj U) (l : List PStr)
structure Ext where
  files : List (Nat × List PStr) := []
  maps : List (Nat × List (Obj U × Obj U)) := []
  lists : List (Nat × List (Obj U)) := []
  opens : List (Obj U × List PStr) := []
  iters : List It := []
  written : PStr := []
  log : List String := []
  count : Nat := 0
  fails : List (Nat × String) := []

abbrev S := St Ext U
abbrev O (α : Type) := Op Ext U α
def excOf (c : String) : PyExc := match c with
  | "ValueError" => .valueError "x"
  | "TypeError" => .typeError "x"
  | "StopIteration" => .named "StopIteration" "x"
  | c => .named c "x"
def cfgOf (c : String) : Exc U := match c with
  | "NoSectionError" => .cfg (((errInit .noSection (.str (cs "No section: 'x'"))).attr "section" (.str (cs "x"))).withArgs [.str (cs "x")])
  | "DuplicateSectionError" => .cfg ((((errInit .dupSection (.str (cs "Section 'x' already exists"))).attr "section" (.str (cs "x"))).attr "source" .none).attr
      "lineno" .none |>.withArgs [.str (cs "x"), .none, .none])
  | "KeyError" => .key (.str (cs "x"))
  | c => .py (excOf c)
def op {α : Type} (name : String) (f : Ext → Except (Exc U) α × Ext) : O α := fun s =>
  let e := { s.ext with log := name :: s.ext.log, count := s.ext.count + 1 }
  match e.fails.lookup e.count with
  | some c => (.error (cfgOf c), e)
  | none => f e
/-- `next(it)`: a StopIteration is the end. -/
def nextOp {α : Type} (name : String) (f : Ext → Except (Exc U) (Option α) × Ext) : O (Option α) := fun s => match op name f s with
  | (.error (.py (.named "StopIteration" _)), e) => (.ok none, e)
  | r => r
def quiet {α : Type} (f : Ext → Except (Exc U) α × Ext) : O α := fun s => f s.ext
def ty (m : String) : Exc U := .py (.typeError m)
def at_ (e : Exc U) {α : Type} : Except (Exc U) α := .error e
def uName (u : U) : String := match u.kind with | "o" => "Other" | "map" => "Map" | "names" => "list" | "bytes" => "bytes" | "path" => "Path" | "conv" => "Conv" | _ => "method"
def attrErr (t a : String) : Exc U := .py (.named "AttributeError" s!"'{t}' object has no attribute '{a}'")
def isPy (c : String) (e : PyExc) : Bool :=
  if e = .modelFuel then false else
  e.className = c || (c = "OSError" && e.className ∈ ["FileNotFoundError", "PermissionError"]) || (c = "ValueError" && e.className = "UnicodeDecodeError")
def show_ : Obj U → String
  | .none => "None" | .bool b => if b then "True" else "False" | .int n => toString n | .str s => toString s | .unnamed => "U" | .list l => toString l
  | .getter _ => "getter" | .proxy _ => "proxy" | .other u => s!"{u.kind}{u.id}"
def tyName : Obj U → String
  | .none => "NoneType" | .bool _ => "bool" | .int _ => "int" | .str _ => "str" | .unnamed => "_UnnamedSection" | .list _ => "list"
  | .getter _ => "partial" | .proxy _ => "SectionProxy" | .other u => uName u
def pushIter (it : It) (e : Ext) : Except (Exc U) Nat × Ext := (.ok e.iters.length, { e with iters := e.iters ++ [it] })
def base (cls xf : String) : World Ext U Nat Nat where
  repr u := if u.kind = "bytes" then quiet fun e => (.ok (cs s!"b'b{u.id}'"), e) else op s!"repr {u.kind}{u.id}" fun e => (.ok (cs s!"<R{u.id}>"), e)
  str u := if u.kind = "bytes" then quiet fun e => (.ok (cs s!"b'b{u.id}'"), e) else op s!"str {u.kind}{u.id}" fun e => (.ok (cs s!"S{u.id}\r\nZ"), e)
  fmt2 u := op s!"fmt {u.kind}{u.id}" fun e => (.ok (cs s!"F{u.id}"), e)
  dec u := quiet fun e => (.error (ty s!"format argument 2: %d requires a real number, not {uName u}"), e)
  truth u := op s!"bool {u.kind}{u.id}" fun e => (.ok (u.id % 2 = 1), e)
  typeName := uName
  typeText u := if u.kind = "bytes" then "<class 'bytes'>" else s!"<class '__main__.{uName u}'>"
  contains u _ := quiet fun e => (.error (ty s!"argument of type '{uName u}' is not a container or iterable"), e)
  join _ := none
  xform o := op s!"xform {show_ o}" fun e => (match o with
    | .str s => .ok (match xf with | "lower" => lower s | "same" => s | "cut" => s.take 1 | _ => s.filter (· ≠ 97))
    | o => .error (attrErr (tyName o) "lower"), e)
  line f := nextOp "line" fun e => match (e.files.lookup f).getD [] with
    | [] => (.ok none, e)
    | l :: ls => (.ok (some l), { e with files := put f ls e.files })
  fileName f := op "name" fun e => (if f % 2 = 0 then .ok (.str (cs s!"file{f}")) else .error (.py (.named "AttributeError" "name")), e)
  write _ s := op "write" fun e => (.ok (), { e with written := e.written ++ s })
  open_ n enc := op s!"open {show_ n} {show_ enc}" fun e => match e.opens.lookup n with
    | some ls => (.ok (100 + e.files.length), { e with files := (100 + e.files.length, ls) :: e.files })
    | none => (.error (.py (.named "FileNotFoundError" "x")), e)
  exit _ := op "exit" fun e => (.ok (), e)
  textEncoding o := quiet fun e => (.ok (if o = .none then .str (cs "locale") else o), e)
  fspath u := op s!"fspath {u.id}" fun e => (.ok (.str (cs s!"path{u.id}")), e)
  isBytes u := u.kind = "bytes"
  isPath u := u.kind = "path"
  iter o := quiet fun e => match o with
    | .other ⟨"names", i⟩ => pushIter (.objs ((e.lists.lookup i).getD [])) e
    | o => (.error (ty s!"'{tyName o}' object is not iterable"), e)
  items o := fun s => match o with
    | .other ⟨"map", i⟩ => op s!"items {i}" (fun e => pushIter (.pairs ((e.maps.lookup i).getD [])) e) s
    | .none => (.error (attrErr "NoneType" "items"), s.ext)
    | .int _ => (.error (attrErr "int" "items"), s.ext)
    | .str _ => (.error (attrErr "str" "items"), s.ext)
    | .other u => (.error (attrErr (uName u) "items"), s.ext)
    | o => (.error (attrErr (tyName o) "items"), s.ext)
  next i := nextOp "next" fun e => match e.iters[i]? with
    | some (.objs (o :: l)) => (.ok (some o), { e with iters := e.iters.set i (.objs l) })
    | _ => (.ok none, e)
  nextPair i := nextOp "pair" fun e => match e.iters[i]? with
    | some (.pairs (p :: l)) => (.ok (some p), { e with iters := e.iters.set i (.pairs l) })
    | _ => (.ok none, e)
  beforeGet s o v _ := op s!"get {show_ s} {show_ o} {show_ v}" fun e => (.ok (.str (cs "G")), e)
  beforeSet s o v := op s!"set {show_ s} {show_ o} {show_ v}" fun e => (.ok (match v with | .str t => .str (t ++ cs "%") | v => v), e)
  beforeRead s o v := op s!"read {show_ s} {show_ o} {show_ v}" fun e => (.ok (match v with | .str t => .str (t ++ cs "~") | v => v), e)
  beforeWrite s o v := op s!"write {show_ s} {show_ o} {show_ v}" fun e => (.ok (match v with | .str t => .str (cs "\n" ++ t) | v => v), e)
  call f v := match f with
    | .other u => op s!"call {show_ f} {show_ v}" fun e => (.ok (.other ⟨"o", u.id⟩), e)
    | o => quiet fun e => (.error (ty s!"'{tyName o}' object is not callable"), e)
  int v := op s!"call conv70 {show_ v}" fun e => (.ok (.other ⟨"o", 70⟩), e)
  float v := op s!"call conv71 {show_ v}" fun e => (.ok (.other ⟨"o", 71⟩), e)
  className := cls
  classAttr n := if n = cs "getint" then some (.other ⟨"meth", 0⟩) else if n = cs "getfloat" then some (.other ⟨"meth", 1⟩) else if n = cs "getboolean" then some (.other ⟨"meth", 2⟩) else none
  dir := quiet fun e => (.ok ([cs "BOOLEAN_STATES", cs "get", cs "getboolean", cs "getfloat", cs "getint", cs "getoff", cs "items"]), e)
  callable n := quiet fun e => (.ok (n ≠ cs "getoff"), e)
  isPy := isPy
  fuel_isPy c := by simp [isPy]
def N : Nat := 400
/-- The items of a proxy are asked for one by one. -/
def world (cls xf : String) (C : Conf U) : World Ext U Nat Nat :=
  let W := base cls xf
  { W with
    items := fun o s => match o with
      | .proxy i => match (s.proxies.find? (·.2.id = i)) with
        | some (_, p) => match proxyIter W C p.name s with
          | (.ok l, s) => pushIter (.keys p.name l) s.ext
          | (.error x, s) => (.error x, s.ext)
        | none => (.error (attrErr "?" "gone"), s.ext)
      | o => W.items o s
    nextPair := fun i s => match s.ext.iters[i]? with
      | some (.keys name (k :: l)) =>
        let s := { s with ext := { s.ext with iters := s.ext.iters.set i (.keys name l) } }
        match proxyGetItem W C (get W C N) name (.str k) s with
        | (.ok v, s) => (.ok (some (.str k, v)), s.ext)
        | (.error (.py (.named "StopIteration" _)), s) => (.error (.py (.named "RuntimeError" "generator raised StopIteration")), s.ext)
        | (.error x, s) => (.error x, s.ext)
      | some (.keys _ []) => (.ok none, s.ext)
      | _ => W.nextPair i s }

/-! ### JSON -/

def nats (j : Json) : Except String PStr := fromJson? j
def arr (j : Json) : Except String (List Json) := do return (← j.getArr?).toList
def objJ : Obj U → Json
  | .none => .null | .bool b => .bool b | .int n => toJson n | .str s => Json.mkObj [("s", toJson s)] | .unnamed => "U" | .list l => Json.mkObj [("l", toJson l)]
  | .getter c => Json.mkObj [("g", objJ c)] | .proxy i => Json.mkObj [("p", toJson i)] | .other u => Json.mkObj [("o", toJson u.kind), ("i", toJson u.id)]
partial def decObj (j : Json) : Except String (Obj U) := match j with
  | .null => .ok .none
  | .bool b => .ok (.bool b)
  | .num _ => do return .int (← fromJson? j)
  | .str _ => .ok .unnamed
  | j => match j.getObjVal? "s", j.getObjVal? "l", j.getObjVal? "p" with
    | .ok s, _, _ => do return .str (← nats s)
    | _, .ok l, _ => do return .list (← fromJson? l)
    | _, _, .ok i => do return .proxy (← fromJson? i)
    | _, _, _ => do return .other ⟨← fromJson? (← field j "o"), ← fromJson? (← field j "i")⟩
def pairJ (a b : Json) : Json := .arr #[a, b]
def dictJ (d : Dict U) : Json := .arr (d.map fun p => pairJ (toJson p.1) (objJ p.2)).toArray
def errJ (e : Err U) : Json := .arr #[toJson e.cls.name, objJ e.message, .arr (e.args.map objJ).toArray, .arr (e.attrs.map fun p => pairJ p.1 (objJ p.2)).toArray,
  .arr (e.errors.map fun p => pairJ (objJ p.1) (objJ p.2)).toArray]
def excJ : Exc U → Json | .cfg e => errJ e | .key o => .arr #["KeyError", objJ o] | .py (.keyError _) => .arr #["KeyError", ""] | .py e => .arr #[e.className, toJson (cs e.message)]
def outJ {α : Type} (f : α → Json) : Except (Exc U) α → Json | .ok a => pairJ "ok" (f a) | .error e => pairJ "exc" (excJ e)
def interpJ : Interp → Json | .plain => "plain" | .basic => "basic" | .extended => "extended" | .user => "user"
def stJ (s : S) : Json := .arr #[.arr (s.sections.map fun p => pairJ (objJ p.1) (dictJ p.2)).toArray, dictJ s.defaults,
  .arr (s.proxies.map fun p => Json.arr #[objJ p.1, toJson p.2.id, objJ p.2.name, dictJ p.2.getters]).toArray, dictJ s.convs, dictJ s.attrs, interpJ s.interp,
  toJson s.ext.log.reverse, toJson s.ext.written]
def unitJ (_ : Unit) : Json := .null

/-! ### Programs -/

structure Cls where
  isConfig : Bool
  C : Conf U
  W : World Ext U Nat Nat
def Cls.set (c : Cls) := if c.isConfig then cpSet c.W c.C else ConfigMod.set c.W c.C
def Cls.add (c : Cls) := if c.isConfig then cpAddSection c.W c.C else ConfigMod.addSection c.W c.C
def Cls.dict1 (c : Cls) := readDict1 c.W c.C c.add c.set N
def Cls.get (c : Cls) := ConfigMod.get c.W c.C N
def Cls.rd (c : Cls) := fun f o => read c.W c.C (nextLine c.W) f o N
/-- What an attribute `get...` does. -/
def Cls.impl (c : Cls) : Obj U → Obj U → Obj U → Bool → Obj U → Option (Obj U) → M Ext U (Obj U)
  | .getter v => fun s o raw vars fb => getConv c.W c.get s o (fun x => run (c.W.call v x)) raw vars fb
  | .other ⟨_, 2⟩ => getBoolean c.W c.C c.get
  | .other ⟨_, 0⟩ => getInt c.W c.get
  | .other ⟨_, _⟩ => getFloat c.W c.get
  | _ => c.get
def opt? (j : Json) : Except String (Option (Obj U)) := match j with
  | .arr #[x] => do return some (← decObj x)
  | _ => .ok none
def listJ (l : List (Obj U)) : Json := .arr (l.map objJ).toArray
def namesJ (l : List PStr) : Json := toJson l
def step (c : Cls) (name : String) (a : List Json) : Except String (S → Json × S) := do
  let W := c.W; let C := c.C
  let o (i : Nat) : Except String (Obj U) := decObj (a.getD i .null)
  let b (i : Nat) : Except String Bool := fromJson? (a.getD i .null)
  let n (i : Nat) : Except String Nat := fromJson? (a.getD i .null)
  let go {α : Type} (f : α → Json) (m : M Ext U α) : Except String (S → Json × S) := .ok fun s => let (r, s) := m s; (outJ f r, s)
  let pr (p : Obj U × Proxy U) : Json := pairJ (objJ p.1) (toJson p.2.id)
  match name with
  | "read_file" => do go unitJ (readFile W c.rd (run (W.fileName (← n 0))) (← n 0) (← o 1))
  | "read_string" => do go unitJ (readString W c.C (← nats (a.getD 0 .null)) (← o 1))
  | "read" => do go listJ (readFiles W c.rd N (← o 0) (← o 1))
  | "read_dict" => do go unitJ (readDict W C c.add c.set N (← o 0) (← o 1))
  | "sections" => go listJ sections
  | "add_section" => do go unitJ (c.add (← o 0))
  | "has_section" => do go Json.bool (hasSection (← o 0))
  | "options" => do go namesJ (options W (← o 0))
  | "get" => do go objJ (c.get (← o 0) (← o 1) (← b 2) (← o 3) (← opt? (a.getD 4 .null)))
  | "getattr" => do
    let g ← nats (a.getD 5 .null); let sec ← o 0; let op ← o 1; let raw ← b 2; let vars ← o 3; let fb ← opt? (a.getD 4 .null)
    go objJ (do let f ← getAttr W g; c.impl f sec op raw vars fb)
  | "items" => do
    let sec ← opt? (a.getD 0 .null)
    let raw ← b 1; let vars ← o 2
    .ok fun s => match items W C N sec raw vars s with
      | (.ok .view, s) => let (r, s) := viewList C s; (outJ (fun l => .arr (l.map pr).toArray) r, s)
      | (r, s) => (outJ (fun | .view => .null | .list d => dictJ d) r, s)
  | "popitem" => go pr (popItem C)
  | "has_option" => do go Json.bool (hasOption W C (← o 0) (← o 1))
  | "set" => do go unitJ (c.set (← o 0) (← o 1) (← o 2))
  | "remove_option" => do go Json.bool (removeOption W C (← o 0) (← o 1))
  | "remove_section" => do go Json.bool (removeSection (← o 0))
  | "getitem" => do go (fun p => toJson p.id) (getItem C (← o 0))
  | "setitem" => do go unitJ (setItem C c.dict1 (← o 0) (← o 1))
  | "setself" => do
    let k ← o 0; let v ← o 1
    go unitJ (do let p ← getItem C v; setItem C c.dict1 k (.proxy p.id))
  | "delitem" => do go unitJ (delItem C (← o 0))
  | "contains" => do go Json.bool (containsKey C (← o 0))
  | "len" => go (toJson ·) length
  | "iter" => go listJ (iterKeys C)
  | "write" => do go unitJ (write W C 0 (← b 0))
  | "convget" => do go objJ (convGet (← o 0))
  | "convset" => do go unitJ (convSet W C (← o 0) (← o 1))
  | "convdel" => do go unitJ (convDel C (← o 0))
  | "conviter" => go namesJ convKeys
  | "convlen" => go (toJson ·) convLen
  | "p_repr" => do let k ← o 0; go (fun s : PStr => toJson s) (do let p ← getItem C k; proxyRepr W p.name)
  | "p_getitem" => do let k ← o 0; let x ← o 1; go objJ (do let p ← getItem C k; proxyGetItem W C c.get p.name x)
  | "p_setitem" => do let k ← o 0; let x ← o 1; let v ← o 2; go unitJ (do let p ← getItem C k; proxySetItem W C c.set p.name x v)
  | "p_delitem" => do let k ← o 0; let x ← o 1; go unitJ (do let p ← getItem C k; proxyDelItem W C p.name x)
  | "p_contains" => do let k ← o 0; let x ← o 1; go Json.bool (do let p ← getItem C k; proxyContains W C p.name x)
  | "p_len" => do let k ← o 0; go (toJson ·) (do let p ← getItem C k; proxyLen W C p.name)
  | "p_iter" => do let k ← o 0; go namesJ (do let p ← getItem C k; proxyIter W C p.name)
  | "p_get" => do
    let k ← o 0; let x ← o 1; let raw ← b 2; let vars ← o 3; let fb ← o 4
    match a.getD 5 .null with
    | .null => go objJ (do let p ← getItem C k; proxyGet c.get none p.name x fb raw vars)
    | g => do
      let g ← nats g
      go objJ (do
        let p ← getItem C k
        match p.getters.lookup g with
        | some f => proxyGet c.get (some (c.impl f)) p.name x fb raw vars
        | none => fail "AttributeError" ("'SectionProxy' object has no attribute '" ++ ofStr g ++ "'"))
  | _ => .error s!"op {name}"

def decInterp (j : Json) : Except String (InterpArg U) := match j with
  | "unset" => .ok .unset | "none" => .ok .none | "plain" => .ok (.inst .plain) | "basic" => .ok (.inst .basic) | "extended" => .ok (.inst .extended) | "user" => .ok (.inst .user)
  | j => do return .other (← decObj j)
def decPairs (j : Json) : Except String (List (Obj U × Obj U)) := do (← arr j).mapM fun p => do
  match ← arr p with | [a, b] => return (← decObj a, ← decObj b) | _ => .error "pair"
def table {α : Type} (f : Json → Except String α) (j : Json) : Except String (List (Nat × α)) := do
  let l ← (← arr j).mapM f; return (List.range l.length).zip l
def decExt (j : Json) : Except String Ext := do
  let lines (j : Json) : Except String (List PStr) := fromJson? j
  let fails ← (← arr (← field j "fails")).mapM fun p => do match ← arr p with | [n, c] => return (← fromJson? n, ← fromJson? c) | _ => .error "fail"
  return { files := ← table lines (← field j "files"), maps := ← table decPairs (← field j "maps"), fails,
           lists := ← table (fun j => do (← arr j).mapM decObj) (← field j "lists"),
           opens := ← (← arr (← field j "opens")).mapM fun p => do match ← arr p with | [n, l] => return (← decObj n, ← lines l) | _ => .error "open" }
def program (j : Json) : Except String Json := do
  let a ← field j "args"
  let b (k : String) : Except String Bool := do fromJson? (← field a k)
  let ls (k : String) : Except String (List PStr) := do fromJson? (← field a k)
  let args : Args U := {
    delims := ← ls "delimiters", allowNoValue := ← b "allow_no_value", comments := ← ls "comment_prefixes", inline := ← ls "inline_comment_prefixes", strict := ← b "strict",
    emptyLines := ← b "empty_lines_in_values", dflt := ← decObj (← field a "default_section"), interp := ← decInterp (← field a "interpolation"),
    converters := match ← field a "converters" with | .null => none | c => (decPairs c).toOption, defaults := ← decObj (← field a "defaults"), allowUnnamed := ← b "allow_unnamed_section" }
  let isConfig ← fromJson? (← field j "config")
  let C := args.conf
  let c : Cls := ⟨isConfig, C, world (if isConfig then "Config" else "Raw") (← fromJson? (← field j "xform")) C⟩
  let s : S := { ext := ← decExt j }
  let rd (C : Conf U) (d : Obj U) : M Ext U Unit := let c := { c with C }; if isConfig then cpReadDefaults C c.dict1 d else readDefaults c.W N d
  let (r, s) := init c.W (if isConfig then .basic else .plain) rd args s
  let mut out := [pairJ (outJ (fun _ => Json.null) r) (stJ s)]
  let mut s := s
  match r with
  | .error _ => pure ()
  | .ok _ =>
    for o in ← arr (← field j "ops") do
      let name :: a ← arr o | throw "op"
      let f ← step c (← fromJson? name) a
      let (r, s') := f s
      s := s'
      out := pairJ r (stJ s) :: out
  return Json.mkObj [("ok", .arr out.reverse.toArray)]
/-- The exceptions. -/
def errors (j : Json) : Except String Json := do
  let W := base "Raw" "lower"
  let s : S := { ext := ← decExt j }
  let a ← (← arr (← field j "args")).mapM decObj
  let name : String ← fromJson? (← field j "name")
  let g (i : Nat) := a.getD i .none
  let rec more : List Json → Err U → S → List Json → Except String Json
    | [], _, _, out => .ok (Json.mkObj [("ok", .arr out.reverse.toArray)])
    | o :: os, e, s, out => do
      match ← arr o with
      | [n, l] => do
        let (r, (e, s)) := appendErr W (← decObj n) (← decObj l) (e, s)
        more os e s (.arr #[outJ unitJ r, errJ e, toJson s.ext.log.reverse] :: out)
      | [es] => do
        let es ← (← arr es).mapM fun x => do return ({ cls := .parsing, message := .none, args := [], errors := ← decPairs x } : Err U)
        let (r, (e, s)) := combine W nextErr (es.length + 1) es (msgOf e) (e, s)
        more os e s (.arr #[outJ unitJ r, errJ e, toJson s.ext.log.reverse] :: out)
      | [es, _, _] => do
        let es ← (← arr es).mapM fun x => do return ({ cls := .parsing, message := .str (cs "M"), args := [], errors := ← decPairs x } : Err U)
        let (r, s) := raiseAll W nextErr (es.length + 1) es s
        more os e s (.arr #[outJ unitJ r, errJ e, toJson s.ext.log.reverse] :: out)
      | _ => .error "more"
  let m : M Ext U (Err U) := match name with
    | "NoSectionError" => noSectionError W (g 0)
    | "DuplicateSectionError" => dupSectionError W (g 0) (g 1) (g 2)
    | "DuplicateOptionError" => dupOptionError W (g 0) (g 1) (g 2) (g 3)
    | "NoOptionError" => noOptionError W (g 0) (g 1)
    | "InterpolationError" => pure (interpolationError .interpolation (g 0) (g 1) (g 2))
    | "InterpolationMissingOptionError" => missingOptionError W (g 0) (g 1) (g 2) (g 3)
    | "InterpolationDepthError" => depthError W (g 0) (g 1) (g 2)
    | "MissingSectionHeaderError" => missingHeaderError W (g 0) (g 1) (g 2)
    | "MultilineContinuationError" => multilineError W (g 0) (g 1) (g 2)
    | "UnnamedSectionDisabledError" => pure unnamedDisabledError
    | "InvalidWriteError" => pure (invalidWriteError (g 0))
    | "Error" => pure (errInit .error (g 0))
    | _ => parsingError W (g 0) (if a.length = 3 then some (g 1, g 2) else none)
  match m s with
  | (.error x, s) => return Json.mkObj [("ok", .arr #[.arr #[pairJ "exc" (excJ x), toJson s.ext.log.reverse]])]
  | (.ok e, s) => more (← arr (← field j "more")) e s [.arr #[errJ e, toJson s.ext.log.reverse]]

def handler : Handler := fun fn j =>
  let ok (j : Json) : Json := Json.mkObj [("ok", j)]
  match fn with
  | "program" => some (program j)
  | "errors" => some (errors j)
  | "sect" => some do return ok (toJson (sectMatch (← nats (← field j "s"))))
  | "opt" => some do
    let r := optMatch (← fromJson? (← field j "delims")) (← fromJson? (← field j "nv")) (← nats (← field j "s"))
    return ok (match r with | none => .null | some (a, b, c) => .arr #[toJson a, toJson b, toJson c])
  | "key" => some do
    let ext : Bool ← fromJson? (← field j "ext")
    let r := (if ext then extendedKey else basicKey).matchEnd (← nats (← field j "s"))
    return ok (match r with | none => .null | some (g, t) => .arr #[toJson ((g.lookup "1").getD []), toJson t])
  | "keysub" => some do
    let ext : Bool ← fromJson? (← field j "ext")
    return ok (toJson ((if ext then extendedKey else basicKey).sub (dropPairs (if ext then 36 else 37) (← nats (← field j "s")))))
  | "comment" => some do
    let l := wrapLine (commentStrip (← fromJson? (← field j "full")) (← fromJson? (← field j "inline"))) (← nats (← field j "s"))
    return ok (.arr #[toJson l.val, toJson l.clean, toJson l.hasComments])
  | "strip" => some do return ok (toJson (commentStrip (← fromJson? (← field j "full")) (← fromJson? (← field j "inline")) (← nats (← field j "s"))))
  | "getter" => some do return ok (toJson (getterMatch (← nats (← field j "s"))))
  | _ => none
end PyLean.CoreLibs.ConfigMod.Tape

import PyLean.CoreLibs.Blt.Run
import PyLean.CoreLibs.Blt.EnvDiff

/-! Difftest of Blt/Run, difftest/corelibs_builtins3.py. The outside runs the few sources of the test, and has dictionaries, cells, tuples, classes and stand-ins. -/

namespace PyLean.CoreLibs.Blt.RunDiff

open Lean PyLean PyLean.Diff
open PyLean.CoreLibs.Blt.EnvDiff (D X arr te err utf8Of list isAttr encX)

/-- ref is an object of the state, cls the class of an ordinary value, meth the method __prepare__ of a class, node and codeV what compile() makes -/
inductive V | none | b (v : Bool) | i (v : Int) | s (v : String) | x (n : Nat) | p (n : Nat) (name : String) | ref (k : Nat) | type | cls (name : String) (stand : Bool) | meth | node (dump : String) | codeV (flags : Nat) (file : String) (run : Bool) (val : V)
  deriving DecidableEq, Inhabited
structure Dct where
  bu : Bool
  x : Option Int
  v : Option V := Option.none
  orig : Option V := Option.none
  deriving Inhabited
inductive Obj | dict (d : Dct) | frozen (d : Dct) | mapp (d : Dct) | src (kind text : String) | code (text : String) (eval : Bool) | free (n : Nat) | cell (v : Option V) | tuple (l : List V) (sub : Bool) | lst (l : List V) | tree (text : String) (mode : String) | klass (name : String) | func (isDef : Bool) | made (name : String) (bases : V) (orig : Option V) | ldict (kind : String)
  deriving Inhabited
abbrev Ans := V ⊕ (String × Nat)
structure St where
  objs : Array Obj
  /-- the first of these are of the case, the others are made by the functions -/
  before : Nat
  tape : List Ans
  log : Array Json := #[]
  loc : V := .none
  glob : V := .none
  future : Bool := false

def Dct.keys (d : Dct) : List String := (if d.bu then ["__builtins__"] else []) ++ (if d.orig.isSome then ["__orig_bases__"] else []) ++ (if d.v.isSome then ["v"] else []) ++ (if d.x.isSome then ["x"] else [])
partial def enc (s : St) : V → Json
  | .none => arr ["n"] | .b v => arr ["b", v] | .i v => arr ["i", toString v] | .s v => arr ["s", v] | .x n => arr ["x", n] | .p n t => arr ["p", n, t] | .type => arr ["type"]
  | .cls n _ => arr ["cls", n] | .meth => arr ["meth"] | .node d => arr ["ast", d] | .codeV f n r v => arr ["code", toString f, n, if r then enc s v else .null]
  | .ref k => if k < s.before then arr ["r", k] else match s.objs[k]! with
    | .dict d => arr ["d", arr (d.keys.map fun (k : String) => (k : Json))]
    | .tuple l _ => arr ["t", arr (l.map (enc s))]
    | .made n b o => arr ["made", n, arr (match b with | .ref j => (match s.objs[j]! with | .tuple l _ => l.map (enc s) | _ => []) | _ => []), match o with | none => .null | some o => enc s o]
    | _ => "?"
def pop (f : String) (args : List V) (s : St) (dflt : Ans := .inl .none) (names : List String := []) : Except X V × St :=
  let s := { s with log := s.log.push (arr [f, arr (args.map (enc s)), arr (names.map (fun (x : String) => (x : Json)))]) }
  let (t, s) := match s.tape with | [] => (dflt, s) | t :: r => (t, { s with tape := r })
  match t with | .inl v => (.ok v, s) | .inr (k, n) => (.error (.tape k n), s)
def andThen (r : Except X α × St) (k : α → St → Except X β × St) : Except X β × St := match r with | (.ok a, s) => k a s | (.error e, s) => (.error e, s)
def unit (r : Except X V × St) : Except X Unit × St := match r with | (.ok _, s) => (.ok (), s) | (.error e, s) => (.error e, s)
def push (o : Obj) (s : St) : V × St := (.ref s.objs.size, { s with objs := s.objs.push o })
def objOf (v : V) (s : St) : Option Obj := match v with | .ref k => s.objs[k]? | _ => none
def tname (s : St) (v : V) : String := match v with
  | .none => "NoneType" | .b _ => "bool" | .i _ => "int" | .s _ => "str" | .x _ => "Stand" | .p _ n => n | .type => "type" | .cls _ _ => "type" | .meth => "builtin_function_or_method" | .node _ => "AST" | .codeV _ _ _ _ => "code"
  | .ref k => match s.objs[k]! with
    | .dict _ => "dict" | .frozen _ => "frozendict" | .mapp _ => "Map" | .src k _ => (match k with | "sub" => "StrSub" | "view" => "memoryview" | k => k) | .code _ _ => "code" | .free _ => "code" | .cell _ => "cell" | .tuple _ sub => if sub then "TupSub" else "tuple" | .lst _ => "list" | .tree _ _ => "Module" | .klass _ => "type" | .func _ => "function" | .made _ _ _ => "type" | .ldict _ => "dict"
def dctOf (v : V) (s : St) : Option Dct := match objOf v s with | some (.dict d) => some d | some (.frozen d) => some d | some (.mapp d) => some d | _ => none
def noItem (s : St) (v : V) : Except X α := te s!"'{tname s v}' object does not support item assignment"
def setD (v : V) (f : Dct → Dct) (s : St) : Except X Unit × St := match v with
  | .ref k => match s.objs[k]! with
    | .dict d => (.ok (), { s with objs := s.objs.set! k (.dict (f d)) })
    | .mapp d => (.ok (), { s with objs := s.objs.set! k (.mapp (f d)) })
    | .lst _ => (te "list indices must be integers or slices, not str", s)
    | _ => (noItem s v, s)
  | _ => (noItem s v, s)

/-! ### The sources -/
inductive Prog | num | name | assign | indent | empty | walrus | debug | ann | txt (t : String) | sig
def annText : String := "def f(a: 1+2): pass\nx = len(str(f.__annotations__['a']))"
def parse (t : String) : Prog := match t with
  | "1+2" => .num | "x" => .name | "x=5" => .assign | "" => .empty | "(x:=1)" => .walrus | "__debug__" => .debug | "(int) -> str" => .sig
  | t => if t = annText then .ann else if t.startsWith "#" then .txt (String.ofList (t.toList.filter fun c => 127 < c.toNat)) else .indent
def bad (m : String) (file : String) (line : Nat) (cls : String := "SyntaxError") : Except X α := err cls s!"{m} ({file}, line {line})"
/-- What the parser says for a start and a feature version -/
def check (p : Prog) (st : Start) (file : String) (version : Int) : Except X Unit := match p, st with
  | .indent, _ => bad "unexpected indent" file 1 "IndentationError"
  | .sig, .funcType => .ok ()
  | .sig, _ => bad "invalid syntax" file 1
  | .empty, .file => .ok ()
  | .empty, _ => bad "invalid syntax" file 0
  | .txt _, .funcType => bad "invalid syntax" file 2
  | _, .funcType => bad "invalid syntax" file 1
  | .assign, .eval => bad "invalid syntax" file 1
  | .ann, .eval => bad "invalid syntax" file 1
  | .walrus, _ => if version < 8 then bad "Assignment expressions are only supported in Python 3.8 and greater" file 1 else .ok ()
  | _, _ => .ok ()
def decode (l : List Nat) (f : Flags) : String :=
  let t := (String.fromUTF8? ⟨(l.map UInt8.ofNat).toArray⟩).getD "?"
  if t.startsWith "#" && f &&& 0x800 == 0 then String.ofList (l.map Char.ofNat) else t
def runProg (p : Prog) (eval : Bool) (g l : V) (future : Bool) (s : St) : Except X V × St :=
  let ans (v : V) : Except X V × St := (.ok (if eval then v else .none), s)
  let store (n : Int) (v : V) := andThen (setD l (fun d => { d with x := some n }) s) fun _ s => (.ok (if eval then v else .none), s)
  match p with
  | .num => ans (.i 3) | .debug => ans (.b true) | .txt t => if eval then ans (.s t) else andThen (setD l id s) fun _ s => (.ok .none, s)  -- it is the text __doc__ of the module
  | .name => match l with
    | .s _ => (te "string indices must be integers, not 'str'", s)
    | _ => match (dctOf l s).bind Dct.x with | some n => ans (.i n) | none => match (dctOf g s).bind Dct.x with | some n => ans (.i n) | none => (err "NameError" "name 'x' is not defined", s)
  | .assign => store 5 .none | .walrus => store 1 (.i 1) | .ann => store (if future then 5 else 1) .none
  | _ => ans .none
def isFuture (f : Flags) : Bool := f &&& 0x1000000 != 0
/-- `gone`: without the text `__doc__` of the module -/
def dump (p : Prog) (st : Start) (fold : Option Int) (gone : Bool := false) : String :=
  let dbg := match fold with | none => "Name(id='__debug__')" | some o => s!"Constant(value={if o ≤ 0 then "True" else "False"})"
  let e := match p with | .num => "BinOp(left=Constant(value=1), op=Add(), right=Constant(value=2))" | .name => "Name(id='x')" | .walrus => "NamedExpr(target=Name(id='x', ctx=Store()), value=Constant(value=1))" | .txt t => s!"Constant(value={EnvDiff.reprStr t})" | .debug => dbg | _ => "?"
  let body := if gone then "body=[Pass()]" else match p with | .assign => "body=[Assign(targets=[Name(id='x', ctx=Store())], value=Constant(value=5))]" | .empty => "" | _ => s!"body=[Expr(value={e})]"
  match st with | .file => s!"Module({body})" | .single => s!"Interactive({body})" | .eval => s!"Expression(body={e})" | .funcType => "FunctionType(argtypes=[Name(id='int')], returns=Name(id='str'))"
def codeOf (p : Prog) (st : Start) (file : V) (f : Flags) (o : Int) : V :=
  .codeV (f &&& futureMask).toNat (match file with | .s t => t | _ => "?") (st == .eval) (match p with | .num => .i 3 | .name => .i 1 | .walrus => .i 1 | .txt t => .s t | .debug => .b (o ≤ 0) | _ => .none)
def fileText : V → String | .s t => t | _ => "?"
def startOf : String → Start | "exec" => .file | "eval" => .eval | "single" => .single | _ => .funcType
def nodeName : Start → String | .file => "Module" | .eval => "Expression" | .single => "Interactive" | .funcType => "FunctionType"

def classOf (s : St) : V → V | .x _ => .cls "Stand" true | .ref k => (match s.objs[k]! with | .klass _ => .type | .made _ _ _ => .type | o => .cls (tname { s with objs := #[o] } (.ref 0)) false) | v => .cls (tname s v) false
def isClass (s : St) (v : V) : Bool := match v with | .type => true | .cls _ _ => true | .ref k => (match s.objs[k]! with | .klass _ => true | .made _ _ _ => true | _ => false) | _ => false
def noArgs (n : String) : Except X α := te s!"{cut200 n}() takes no arguments"
def call (f : V) (args : List V) (kw : List (String × V)) (s : St) : Except X V × St := match f with
  | .x _ => pop "call" (f :: args ++ kw.map (·.2)) s (names := kw.map (·.1))
  | .meth => let (d, s) := push (.dict ⟨false, none, none, none⟩) s; (.ok d, s)
  | .cls n stand => (if stand then te (match kw with | (k, _) :: _ => s!"Stand.__init__() got an unexpected keyword argument '{k}'" | [] => s!"Stand.__init__() takes 2 positional arguments but {args.length + 1} were given") else noArgs n, s)
  | .type => match args with
    | [.s n, b, ns] => match kw with
      | _ :: _ => (te s!"{n}.__init_subclass__() takes no keyword arguments", s)
      | [] => match dctOf ns s with
        | some d => let (r, s) := push (.made n b d.orig) s; (.ok r, s)
        | none => (te s!"type.__new__() argument 3 must be dict, not {tname s ns}", s)
    | _ => (te "TYPE", s)
  | .ref k => match s.objs[k]! with
    | .klass n => (noArgs n, s)
    | _ => (te s!"'{cut200 (tname s f)}' object is not callable", s)
  | _ => (te s!"'{cut200 (tname s f)}' object is not callable", s)
def repr (v : V) (s : St) : Except X V × St := match v with
  | .none => (.ok (.s "None"), s) | .b v => (.ok (.s (if v then "True" else "False")), s) | .i v => (.ok (.s (toString v)), s) | .s v => (.ok (.s (EnvDiff.reprStr v)), s)
  | .x _ => (match pop "repr" [v] s with | (.ok (.s t), s) => (.ok (.s t), s) | (.ok _, s) => (.ok (.s "R"), s) | r => r)
  | .ref k => match s.objs[k]! with | .klass n => (.ok (.s s!"<class '__main__.{n}'>"), s) | .made n _ _ => (.ok (.s s!"<class '{n}'>"), s) | _ => (.ok (.s "?"), s)
  | _ => (.ok (.s "?"), s)
/-- The kinds of the objects of the case do not change, so the tests for a type look at the first state. -/
def world (s0 : St) : RunEnv V X St :=
  let kind (v : V) : Option Obj := objOf v s0
  { none := .none
    ofBool := .b
    ofInt := .i
    ofStr := fun l => .s (String.ofList (l.map Char.ofNat))
    tname := fun v s => tname s v
    chars := fun v => match v with
      | .s t => .str (t.toList.map Char.toNat)
      | v => match kind v with | some (.src k t) => (match k with | "str" => .str (t.toList.map Char.toNat) | "sub" => .str (t.toList.map Char.toNat) | "bytes" => .bytes (utf8Of t) | "bytearray" => .bytearray (utf8Of t) | _ => .other) | _ => .other
    absolute := fun v s => (.ok v, s), ascii := fun v s => (.ok v, s), repr := repr, toBase := fun v _ s => (.ok v, s), format := fun v _ s => (.ok v, s), divmod := fun v _ s => (.ok v, s), power := fun v _ _ s => (.ok v, s)
    hash := fun _ s => (.ok 0, s), size := fun _ s => (.ok 0, s), isInstance := fun _ _ s => (.ok true, s), isSubclass := fun _ _ s => (.ok true, s), callable := fun _ => true, address := fun _ => 0
    setAttr := fun _ _ _ s => (.ok (), s), delAttr := fun _ _ s => (.ok (), s), getAttr := fun v _ s => (.ok v, s)
    optAttr := fun v n s => match v with
      | .x _ => (match pop "getattr" [v, n] s (.inr ("attr", 0)) with | (.ok v, s) => (.ok (some v), s) | (.error e, s) => if isAttr e then (.ok none, s) else (.error e, s))
      | v => if isClass s v && n == .s "__prepare__" then (.ok (some .meth), s) else (.ok none, s)
    dictName := .s "__dict__"
    audit := fun e v s => unit (pop ("audit " ++ e) [v] s)
    index := fun _ s => (.ok 0, s), special := fun _ _ _ s => (.ok none, s), dir := fun _ s => (.ok .none, s)
    frame := fun _ => true
    globals := fun s => (.ok s.glob, s)
    locals := fun s => (.ok s.loc, s)
    mainGlobals := fun s => (te "NO FRAME IN THE TEST", s)
    sys := fun _ s => (.ok .none, s), call := call, writeStr := fun _ _ s => (.ok (), s), writeObj := fun _ _ s => (.ok (), s), flush := fun _ s => (.ok (), s)
    isMapping := fun v => match v with | .s _ => true | .x _ => true | .ref k => (if k < s0.before then (match s0.objs[k]! with | .dict _ => true | .frozen _ => true | .mapp _ => true | .src _ _ => true | .tuple _ _ => true | .lst _ => true | .ldict _ => true | _ => false) else true) | _ => false
    isAnyDict := fun v => match kind v with | some (.dict _) => true | some (.frozen _) => true | some (.ldict _) => true | _ => false
    isDict := fun v => match kind v with | some (.dict _) => true | some (.ldict _) => true | _ => false
    isCode := fun v => match kind v with | some (.code _ _) => true | some (.free _) => true | _ => false
    isType := fun v => match v with | .ref k => if k < s0.before then isClass s0 v else true | v => isClass s0 v
    isFunction := fun v => match kind v with | some (.func _) => true | _ => false
    isCell := fun v => match kind v with | some (.cell _) => true | _ => false
    isModule := fun v => v == .cls "module" false
    isTuple := fun v => match kind v with | some (.tuple _ _) => true | _ => false
    fullName := fun v s => tname s v
    ensureBuiltins := fun g s => match dctOf g s with
      | some d => if d.bu then (.ok (), s) else (match objOf g s with | some (.frozen _) => (te "cannot assign __builtins__ to frozendict globals", s) | _ => setD g (fun d => { d with bu := true }) s)
      | none => (.ok (), s)
    numFree := fun v => match kind v with | some (.free n) => n | _ => 0
    exactTuple := fun v => match kind v with | some (.tuple l false) => some l | _ => none
    evalCode := fun c g l s => match objOf c s with | some (.code t e) => runProg (parse t) e g l false s | _ => (te "NO CODE", s)
    evalCodeEx := fun _ _ _ _ s => (.ok (.i 77), s)
    runString := fun t st g l f s => let p := parse (decode t (f.getD 0)); match check p st "<string>" 15 with | .error e => (.error e, s) | .ok _ => runProg p (st = .eval) g l (isFuture (f.getD 0)) s
    frameFlags := fun s => some (if s.future then 0x1000000 else 0)
    utf8b := fun v s => match objOf v s with | some (.src _ t) => (.ok (utf8Of t), s) | _ => (match v with | .s t => (.ok (utf8Of t), s) | _ => (te "NO STR", s))
    buffer := fun v s => match objOf v s with | some (.src _ t) => (.ok (utf8Of t), s) | _ => (te "a bytes-like object is required", s)
    isAst := fun v s => match objOf v s with | some (.tree _ _) => (.ok true, s) | _ => (.ok false, s)
    toMod := fun v st s => match objOf v s with | some (.tree _ m) => if startOf m = st then (.ok v, s) else (te s!"expected {nodeName st} node, got {nodeName (startOf m)}", s) | _ => (te "NO TREE", s)
    validate := fun _ s => (.ok (), s)
    preprocess := fun v _ _ _ o only _ s => match v, objOf v s with | .ref k, some (.tree t m) => (.ok (), if only then s else { s with objs := s.objs.set! k (.tree t (m ++ (if o ≤ 0 then "+" else "-"))) }) | _, _ => (te "NO TREE", s)
    ofMod := fun v s => match objOf v s with
      | some (.tree t m) => let c := m.toList.getLast?; let fold := if c = some '+' then some 0 else if c = some '-' then some 1 else none; (.ok (.node (dump (parse t) (startOf (if fold.isSome then String.ofList m.toList.dropLast else m)) fold)), s)
      | _ => (te "NO TREE", s)
    compileMod := fun v file f _ o _ s => match objOf v s with | some (.tree t m) => (.ok (codeOf (parse t) (startOf m) file f o), s) | _ => (te "NO TREE", s)
    compileString := fun t file st f version o _ s =>
      let p := parse (decode t f)
      match check p st (fileText file) version with
      | .error e => (.error e, s)
      | .ok _ => (.ok (if f &&& 0x400 ≠ 0 then .node (dump p st (if f &&& 0x8000 ≠ 0 then some o else none) (o == 2 && st == Start.file && (match p with | .txt _ => true | _ => false))) else codeOf p st file f o), s)
    getBuiltins := fun g s => match g, objOf g s with
      | .ref k, some (.ldict "dict") => (.ok (some (.x (100 + k))), s)
      | .ref _, some (.ldict "module") => (.ok (some (.cls "module" false)), { s with loc := g })
      | _, some (.dict d) => (.ok (if d.bu then some (.x 99) else none), s)
      | _, _ => (.ok none, s)
    moduleDict := fun _ s => match s.loc with | .ref k => .x (100 + k) | _ => .none
    lazyImport := fun name b g _ from_ level s => match name with
      | .s _ =>
        if level < 0 then (err "ValueError" "level must be >= 0", s) else if 0 < level then (err "ImportError" "attempted relative import with no known parent package", s) else
        let (fr, s) := match from_ with | some (.s t) => push (.tuple [.s t] false) s | some v => (v, s) | none => (.none, s)
        let k := match g with | .ref k => k | _ => 0
        andThen (pop "filter" [.s s!"m{k}", name, fr] s) fun _ s =>
          let s := { s with log := s.log.push (arr ["call", arr [enc s b, enc s name, arr ["d", arr ["__builtins__", "r_"]], arr ["d", arr ["__builtins__", "r_"]], enc s fr, arr ["i", "0"]], arr []]) }
          match s.tape with | .inl v :: _ => (.ok v, s) | .inr (k, n) :: _ => (.error (.tape k n), s) | [] => (.ok .none, s)
      | v => (te s!"module name must be a string, got {tname s v}", s)
    mroEntries := .s "__mro_entries__"
    prepareName := .s "__prepare__"
    members := fun v s => match objOf v s with | some (.tuple l _) => (.ok l, s) | _ => (te "NO TUPLE", s)
    mkTuple := fun l s => match s.objs.findIdx? (fun o => match o with | .tuple [] false => l.isEmpty | _ => false) with
      | some k => (.ref k, s)  -- there is one empty tuple
      | none => push (.tuple l false) s
    mkDict := fun s => push (.dict ⟨false, none, none, none⟩) s
    typeType := .type
    typeOf := fun v s => classOf s v
    calcMeta := fun m b s => match objOf b s with
      | some (.tuple l _) => if l.all fun v => classOf s v == m then (.ok m, s) else (te "metaclass conflict: the metaclass of a derived class must be a (non-strict) subclass of the metaclasses of all its bases", s)
      | _ => (te "NO TUPLE", s)
    runBody := fun f ns s => match objOf f s with
      | some (.func true) => pop "body" [] s
      | _ => match ns with
        | .x _ => andThen (pop "hit" [] s) fun v s => andThen (pop "setitem" [ns, .s "v", v] s) fun _ s => (.ok .none, s)
        | _ => match objOf ns s with
          | some (.dict _) => andThen (pop "hit" [] s) fun v s => andThen (setD ns (fun d => { d with v := some v }) s) fun _ s => (.ok .none, s)
          | _ => (te (match ns with | .s _ => "string indices must be integers, not 'str'" | v => s!"{tname s v} indices must be integers or slices, not str"), s)
    setOrigBases := fun ns o s => match ns with
      | .x _ => unit (pop "setitem" [ns, .s "__orig_bases__", o] s)
      | _ => setD ns (fun d => { d with orig := some o }) s
    cellGet := fun c s => match objOf c s with | some (.cell v) => v | _ => none }

/-! ### The start of the module -/
/-- The object that a name has, as the name of the C object: that is what the test compares -/
def handlerInit (j : Json) : D Json := do
  let name ← getStr j "name"
  let c ← getStr j "c"
  let level ← (← field j "level").getInt?
  if name = "all" then return arr ((builtinNames true).map fun p => (p.1 : Json))
  return match (builtinNames (level == 0)).lookup name with
    | some (.type t) => arr ["type", t == c]
    | some .none => arr ["obj", "None"] | some .ellipsis => arr ["obj", "Ellipsis"] | some .notImplemented => arr ["obj", "NotImplemented"]
    | some (.bool b) => if name = "__debug__" then arr ["debug", b] else arr ["obj", if b then "True" else "False"]
    | none => "?"

partial def valJ (j : Json) : D V := do
  match (← j.getArr?).toList with
  | [] => .error "val"
  | t :: l => match (← t.getStr?), l with
    | "n", [] => return .none
    | "type", [] => return .type
    | "b", [v] => return .b (← v.getBool?)
    | "i", [v] => match (← v.getStr?).toInt? with | some i => return .i i | none => .error "int"
    | "s", [v] => return .s (← v.getStr?)
    | "x", [v] => return .x (← v.getNat?)
    | "r", [v] => return .ref (← v.getNat?)
    | "p", [v, n] => return .p (← v.getNat?) (← n.getStr?)
    | s, _ => .error ("val " ++ s)
def ansJ (j : Json) : D Ans := do match (← j.getArr?).toList with | [t, k, n] => if (← t.getStr?) = "raise" then return .inr (← k.getStr?, ← n.getNat?) else return .inl (← valJ j) | _ => return .inl (← valJ j)
def intJ (j : Json) : D (Option Int) := if j.isNull then return none else return some (← j.getInt?)
def objJ (j : Json) : D Obj := do
  match (← j.getArr?).toList with
  | t :: l => match (← t.getStr?), l with
    | "dict", [b, x] => return .dict ⟨← b.getBool?, ← intJ x, none, none⟩
    | "frozen", [b, x] => return .frozen ⟨← b.getBool?, ← intJ x, none, none⟩
    | "map", [x] => return .mapp ⟨false, ← intJ x, none, none⟩
    | "src", [k, t] => return .src (← k.getStr?) (← t.getStr?)
    | "code", [t, m] => return .code (← t.getStr?) ((← m.getStr?) = "eval")
    | "free", [n] => return .free (← n.getNat?)
    | "cell", [v] => if v.isNull then return .cell none else return .cell (some (← valJ v))
    | "tuple", [l] => return .tuple (← list valJ l) false
    | "tupsub", [l] => return .tuple (← list valJ l) true
    | "list", [l] => return .lst (← list valJ l)
    | "ast", [t, m] => return .tree (← t.getStr?) (← m.getStr?)
    | "class", [n] => return .klass (← n.getStr?)
    | "func", [k] => return .func ((← k.getStr?) = "def")
    | "ldict", [k] => return .ldict (← k.getStr?)
    | s, _ => .error ("obj " ++ s)
  | [] => .error "obj"
def handler : Handler := fun fn j => some do
  if fn = "init" then return Json.mkObj [("ok", ← handlerInit j)]
  let args ← list valJ (← field j "args")
  let kw ← list (fun p => do match (← p.getArr?).toList with | [k, v] => return (← k.getStr?, ← valJ v) | _ => .error "pair") (← field j "kw")
  let scope ← list valJ (← field j "scope")
  let objs ← list objJ (← field j "objs")
  let s : St := { objs := objs.toArray, before := objs.length, tape := ← list ansJ (← field j "tape"), loc := scope[1]!, glob := scope[0]!, future := ← (← field j "future").getBool? }
  let W := world s
  let int (k : String) : Option Int := match kw.lookup k with | some (.i n) => some n | _ => none
  let p : L X St V ← match fn, args with
    | "eval", x :: r => pure (eval_ W x r.head? (r[1]?.or (kw.lookup "locals")))
    | "exec", x :: r => pure (exec_ W x r.head? (r[1]?.or (kw.lookup "locals")) (kw.lookup "closure"))
    | "compile", [x, f, .s m] => pure (compile_ W { source := x, filename := f, mode := m, flags := (int "flags").map (BitVec.ofInt 32), dontInherit := (kw.lookup "dont_inherit").map (· == .b true), optimize := int "optimize", modname := kw.lookup "module", feature := int "_feature_version" })
    | "__build_class__", l => pure (buildClass_ W l kw)
    | "__lazy_import__", [x] => pure (lazyImport_ W x (kw.lookup "globals") (kw.lookup "locals") (kw.lookup "fromlist") (int "level"))
    | f, _ => .error ("fn " ++ f)
  let (r, s) := match p.run 100 s with | none => (("STEPS" : Json), s) | some (.ok v, s) => (enc s v, s) | some (.error e, s) => (encX e, s)
  let opt (v : Option V) : Json := match v with | none => .null | some v => enc s v
  let after := (s.objs.toList.take objs.length).filterMap fun o => match o with
    | .dict d => some d | .frozen d => some d | .mapp d => some d | _ => none
  return Json.mkObj [("ok", arr [r, arr s.log.toList, arr (after.map fun d => arr [d.bu, (match d.x with | none => .null | some n => toJson n), opt d.v, opt d.orig])])]
end PyLean.CoreLibs.Blt.RunDiff

import PyLean.CoreLibs.Fnc.Wrap
import PyLean.CoreLibs.Fnc.Func
import PyLean.CoreLibs.Blt.EnvDiff

/-! Difftest of Fnc, difftest/corelibs_function.py. The outside has one classmethod or staticmethod c, objects of the interpreter whose attributes come with the case, and stand-ins whose methods are written to a log and give what is next on a tape. -/

namespace PyLean.CoreLibs.Fnc.Diff

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Blt
open PyLean.CoreLibs.Blt.EnvDiff (D X arr te err list isAttr encX)

def rs := EnvDiff.reprStr

/-- x a stand-in; o an object of the interpreter with this name; c the object of the case; bm a bound method; kw a dict with str keys; fn a function of the case, nd a dict that was made, cp a new tuple with the items of a tuple of the interpreter -/
inductive V | none | b (v : Bool) | i (v : Int) | s (v : String) | x (n : Nat) | o (t : String) | c | bm (f s : V) | kw (l : List (String × Int)) | fn (n : Nat) | nd (n : Nat) | cp (t : String)
  deriving Inhabited, DecidableEq
inductive T | val (v : V) | raise (kind : String) (n : Nat) | err (cls msg : String) | act (v : V)
structure Real where
  repr : String
  type : String
  callable : Bool
  attrs : List (String × T)
structure St where
  tape : List T
  log : Array Json := #[]
  func : Option V := none
  dict : List (String × V) := []
  type : String := ""
  /-- the object is there, so that a stand-in can call its `__init__` again (but not within itself, which could go on for ever) -/
  made : Bool := false
structure Case where
  attrs : List (Nat × List (String × T))
  reals : List (String × Real)

def enc : V → Json
  | .none => arr ["n"] | .b v => arr ["b", v] | .i v => arr ["i", toString v] | .s v => arr ["s", v] | .x n => arr ["x", n] | .o t => arr ["o", t] | .c => arr ["c"]
  | .bm f s => arr ["bm", enc f, enc s] | .kw l => arr ["kw", arr (l.map fun p => arr [p.1, toString p.2])] | .fn n => arr ["fn", n] | .nd n => arr ["nd", n] | .cp t => arr ["cp", t]
def write (f : String) (args : List Json) (s : St) : St := { s with log := s.log.push (arr [f, arr args]) }
def map' (f : α → β) (r : Except X α × St) : Except X β × St := match r with | (.ok a, s) => (.ok (f a), s) | (.error e, s) => (.error e, s)
def done (r : Option (Res X St α)) (s0 : St) : Except X α × St := match r with | none => (te "STEPS", s0) | some (.ok v, s) => (.ok v, s) | some (.error (.out e), s) => (.error e, s) | some (.error (.new k t), s) => (err k t, s)
def truth : V → Bool | .none => false | .b v => v | .i v => v ≠ 0 | .s v => v ≠ "" | .kw l => l ≠ [] | _ => true
def setKey (l : List (String × V)) (k : String) (v : V) : List (String × V) := if (l.lookup k).isSome then l.map fun p => if p.1 = k then (k, v) else p else l ++ [(k, v)]
def isCm (t : String) : Bool := t = "CSub" || t = "classmethod" || t = "ClassMethod"
def tname (c : Case) (s : St) : V → String
  | .none => "NoneType" | .b _ => "bool" | .i _ => "int" | .s _ => "str" | .x _ => "Stand" | .c => s.type | .bm _ _ => "method" | .kw _ => "dict" | .o t => (c.reals.lookup t).elim "?" (·.type) | .fn _ => "function" | .nd _ => "dict" | .cp _ => "tuple"
def wr (c : Case) : Nat → WrEnv V X St
  | 0 => { none := .none, ofBool := .b, isAttrErr := isAttr, isKeyErr := fun _ => false, func := fun _ s => s.func, setFunc := fun _ f s => { s with func := some f }, classmethodT := .o "classmethod", staticmethodT := .o "staticmethod",
           alloc := fun _ s => (.c, s), dictLen := fun _ _ => 0, optAttr := fun _ _ s => (te "DEPTH", s), getAttr := fun _ _ s => (te "DEPTH", s), setAttr := fun _ _ _ s => (te "DEPTH", s), isTrue := fun _ s => (te "DEPTH", s), repr := fun _ s => (te "DEPTH", s),
           call := fun _ _ _ s => (te "DEPTH", s), callable := fun _ => true, typeOf := fun _ _ => .none, method := fun f x s => (.bm f x, s), dict := fun _ s => (te "DEPTH", s), dictGet := fun _ _ s => (te "DEPTH", s), dictSet := fun _ _ _ s => (te "DEPTH", s), dictDel := fun _ _ s => (te "DEPTH", s) }
  | n + 1 =>
    let N := wr c n
    let act (t : T) (s : St) : Except X V × St := match t with
      | .val v => (.ok v, s) | .raise k n => (.error (.tape k n), s) | .err k m => (err k m, s)
      | .act v => if s.made then (fun r => (r.1, { r.2 with made := true })) <| map' (fun _ => v) <| (fun s => done ((if isCm s.type then cmInit_ N .c [v] none else smInit_ N .c [v] none).run 50 s) s) { s with made := false } else (.ok v, s)
    let pop (f : String) (args : List Json) (s : St) : Except X V × St :=
      let s := write f args s
      match s.tape with | [] => (.ok .none, s) | t :: r => act t { s with tape := r }
    let getA (o : V) (a : String) (s : St) : Except X V × St := match o with
      | .x k => let s := write "attr" [enc o, a] s
        (match (c.attrs.lookup k).bind (·.lookup a) with | none => (err "AttributeError" a, s) | some t => act t s)
      | .c => (.ok .c, s)  -- its `__dict__`
      | .o t => (match (c.reals.lookup t).bind (fun r => r.attrs.lookup a) with | some t => act t s | none => (te "attribute?", s))
      | _ => (te "attribute?", s)
    { none := .none, ofBool := .b, isAttrErr := isAttr
      isKeyErr := fun e => match e with | .py k _ => k = "KeyError" | _ => false
      func := fun _ s => s.func
      setFunc := fun _ f s => { s with func := some f }
      classmethodT := .o "classmethod", staticmethodT := .o "staticmethod"
      alloc := fun t s => (.c, { s with type := (match t with | .o t => t | _ => "?"), func := none, dict := [] })
      dictLen := fun k _ => match k with | .kw l => l.length | _ => 0
      getAttr := getA
      optAttr := fun o a s => match getA o a s with | (.ok v, s) => (.ok (some v), s) | (.error e, s) => if isAttr e then (.ok none, s) else (.error e, s)
      setAttr := fun _ a v s =>
        if s.type = "CSub" ∨ s.type = "SSub" then (match pop "setattr" [a, enc v] s with | (.ok _, s) => (.ok (), { s with dict := setKey s.dict a v }) | (.error e, s) => (.error e, s))
        else (.ok (), { s with dict := setKey s.dict a v })
      isTrue := fun v s => match v with | .x _ => map' truth (pop "bool" [enc v] s) | v => (.ok (truth v), s)
      repr := fun v s => match v with
        | .x _ => map' (fun r => match r with | .s t => t | _ => "?") (pop "repr" [enc v] s)
        | .o t => (.ok ((c.reals.lookup t).elim "?" (·.repr)), s)
        | _ => (.ok "?", s)
      call := fun f l k s => match f with
        | .x _ => pop "call" ([enc f, arr (l.map enc)] ++ [enc (k.getD (.kw []))]) s
        | .o "pick" => (.ok (l.headD .none), s)
        | .o t => (match c.reals.lookup t with | some r => (te s!"'{r.type}' object is not callable", s) | none => (te "?", s))
        | _ => (te "?", s)
      callable := fun f => match f with | .o t => (c.reals.lookup t).elim false (·.callable) | .x _ => true | _ => false
      typeOf := fun x s => .o (tname c s x)
      method := fun f x s => (.bm f x, s)
      dict := fun _ s => (.ok .c, s)
      dictGet := fun _ a s => (.ok (s.dict.lookup a), s)
      dictSet := fun _ a v s => (.ok (), { s with dict := setKey s.dict a v })
      dictDel := fun _ a s => if (s.dict.lookup a).isSome then (.ok (), { s with dict := s.dict.filter (·.1 ≠ a) }) else (err "KeyError" (rs a), s) }
def update (_ : V) (v : Option V) (s : St) : Except X Unit × St := match v with
  | none => (.ok (), s) | some (.kw l) => (.ok (), { s with dict := l.foldl (fun d p => setKey d p.1 (.i p.2)) s.dict }) | some v => (te s!"'{(match v with | .none => "NoneType" | _ => "int")}' object is not iterable", s)

/-! ### The cases -/
def valJ (j : Json) : D V := do
  match (← j.getArr?).toList with
  | [] => .error "val"
  | t :: l => match (← t.getStr?), l with
    | "n", [] => return .none
    | "c", [] => return .c
    | "b", [v] => return .b (← v.getBool?)
    | "i", [v] => match (← v.getStr?).toInt? with | some i => return .i i | none => .error "int"
    | "s", [v] => return .s (← v.getStr?)
    | "x", [v] => return .x (← v.getNat?)
    | "o", [v] => return .o (← v.getStr?)
    | "kw", [v] => return .kw (← list (fun p => do match (← p.getArr?).toList with | [k, v] => (match (← v.getStr?).toInt? with | some i => return (← k.getStr?, i) | none => .error "int") | _ => .error "pair") v)
    | "fn", [v] => return .fn (← v.getNat?)
    | t, _ => .error ("val " ++ t)
def optJ (j : Json) : D (Option V) := do if (← j.getArr?)[0]! == ("null" : Json) then return none else return some (← valJ j)
def tapeJ (j : Json) : D T := do
  match (← j.getArr?).toList with
  | t :: l => (match (← t.getStr?), l with
    | "raise", [k, n] => return .raise (← k.getStr?) (← n.getNat?) | "err", [k, m] => return .err (← k.getStr?) (← m.getStr?) | "do", [v] => return .act (← valJ v) | _, _ => return .val (← valJ j))
  | _ => .error "tape"
def attrsJ (j : Json) : D (List (String × T)) := list (fun q => do match (← q.getArr?).toList with | [k, v] => return (← k.getStr?, ← tapeJ v) | _ => .error "attr") j
def caseJ (j : Json) : D Case := do
  let attrs ← list (fun p => do match (← p.getArr?).toList with | [n, l] => return (← n.getNat?, ← attrsJ l) | _ => .error "attrs") (← field j "attrs")
  let reals ← list (fun p => do match (← p.getArr?).toList with | [n, r, t, c, l] => return (← n.getStr?, ({ repr := ← r.getStr?, type := ← t.getStr?, callable := ← c.getBool?, attrs := ← attrsJ l } : Real)) | _ => .error "reals") (← field j "reals")
  return ⟨attrs, reals⟩
def res (out : α → Json) (r : Except X α × St) : Json × St := match r with | (.ok v, s) => (out v, s) | (.error e, s) => (encX (.out e), s)
def goWr (j : Json) : D Json := do
  let c ← caseJ j
  let mut s : St := { tape := ← list tapeJ (← field j "tape") }
  let N := wr c 6
  let twin := (← getStr j "cls") = "StaticMethod" || (← getStr j "cls") = "ClassMethod"
  let mut out : List Json := []
  let u := fun (_ : Unit) => enc .none
  let str := fun (t : String) => arr ["s", t]
  for o in (← (← field j "ops").getArr?) do
    let l ← o.getArr?
    let a (i : Nat) : D (Option V) := match l[i]? with | some v => optJ v | none => return none
    let v (i : Nat) : D V := return (← a i).getD .none
    let vs (i : Nat) : D (List V) := match l[i]? with | some v => list valJ v | none => return []
    let r {α : Type} (out : α → Json) (m : L X St α) : Json × St := res out (done (m.run 50 s) s)
    let cm := isCm (← getStr j "cls")
    let (x, s') ← match ← l[0]!.getStr? with
      | "new" => let t ← v 1; let l ← vs 2; let k ← a 3; pure (let (x, s) := r enc (if cm then cmNew_ N t l k else smNew_ N t l k); (x, { s with made := x == enc .c }))
      | "capi" => let f ← v 1; pure (let (x, s) := r enc (if cm then cmMake_ N f else smMake_ N f); (x, { s with made := x == enc .c }))
      | "init" => let l ← vs 1; let k ← a 2; pure (r u (if twin then pyInit N update .c (l.headD .none) else if cm then cmInit_ N .c l k else smInit_ N .c l k))
      | "abstract" => pure (r enc (abstract_ N .c))
      | "ann" => pure (r enc (if twin then pyAnnotations N .c else getAnnotations_ N .c)) | "annotate" => pure (r enc (getAnnotate_ N .c))
      | "setann" => let x ← a 1; pure (r u (if cm then cmSetAnnotations_ N .c x else smSetAnnotations_ N .c x))
      | "setannotate" => let x ← a 1; pure (r u (if cm then cmSetAnnotate_ N .c x else smSetAnnotate_ N .c x))
      | "repr" => pure (r str (if cm then cmRepr_ N .c else smRepr_ N .c))
      | "get" => let x ← a 1; let t ← a 2; pure (r enc (if twin then (if cm then pyClassGet N .c (x.getD .none) (t.getD .none) else pyStaticGet N .c) else if cm then cmGet_ N .c x t else smGet_ N .c x t))
      | "call" => let l ← vs 1; let k ← a 2; pure (r enc (if twin then pyCall N .c l k else smCall_ N .c l k))
      | "func" => pure (r enc (if cm then cmFunc_ N .c else smFunc_ N .c))
      | t => .error ("op " ++ t)
    s := s'
    out := out ++ [x]
    if (← l[0]!.getStr?) = "alloc" || !s.made && !twin then break
  return Json.mkObj [("ok", arr [arr out, .arr s.log, if s.made || twin then arr [match s.func with | some f => enc f | none => arr ["null"], arr (s.dict.map fun p => arr [p.1, enc p.2])] else arr []])]

/-! ### Functions -/
/-- What an object of the interpreter with a name is -/
structure Fact where
  kinds : List String
  items : List V
  text : String
  type : String
  full : String
  nfree : Nat
  flags : Nat
  codeName : V
  codeQualname : V
  first : Option V
  module : Option V
  builtins : V
inductive FT | val (v : V) | raise (kind : String) (n : Nat) | act (name : String) (v : V)
structure FS where
  tape : List FT
  log : Array Json := #[]
  fns : List (Nat × Fn.FFields V) := []
  dicts : List (List (V × V)) := []
  watchers : List (Option V) := List.replicate 8 none
  active : Nat := 0
structure FC where
  facts : List (String × Fact)
  stateless : List (List String × Option (String × String))
  error : Bool
open PyLean.CoreLibs.Fnc.Fn

def fwrite (f : String) (args : List Json) (s : FS) : FS := { s with log := s.log.push (arr [f, arr args]) }
def fdone (r : Option (Res X FS α)) (s0 : FS) : Except X α × FS := match r with | none => (te "STEPS", s0) | some (.ok v, s) => (.ok v, s) | some (.error (.out e), s) => (.error e, s) | some (.error (.new k t), s) => (err k t, s)
def fmap' (f : α → β) (r : Except X α × FS) : Except X β × FS := match r with | (.ok a, s) => (.ok (f a), s) | (.error e, s) => (.error e, s)
def excJ : X → Json | .tape k n => arr [if k = "attr" then "AttributeError" else if k = "subattr" then "SubAttr" else "Boom", s!"#{n}"] | .py c m => arr [c, m]
def noFields : FFields V := ⟨.none, .none, .none, .none, .none, .none, none, none, none, none, none, none, none, none⟩
def upd (f : V) (g : FFields V → FFields V) (s : FS) : FS := { s with fns := s.fns.map fun p => if V.fn p.1 = f then (p.1, g p.2) else p }
def fnOut (c : FC) : FnEnv V X FS :=
  let fact (v : V) : Option Fact := match v with | .o t => c.facts.lookup t | .cp t => c.facts.lookup t | _ => none
  let is (k : String) (v : V) : Bool := (fact v).elim false (·.kinds.contains k)
  let act (t : FT) (s : FS) : Except X V × FS := match t with
    | .val v => (.ok v, s) | .raise k n => (.error (.tape k n), s)
    | .act "ann" v => (.ok .none, upd (.fn 1) (fun F => { F with annotations := some v, annotate := none }) s)
    | .act "name" v => (.ok .none, upd (.fn 1) (fun F => { F with name := v }) s)
    | .act _ v => (.ok .none, upd (.fn 1) (fun F => { F with doc := some v }) s)
  let pop (f : String) (args : List Json) (s : FS) : Except X V × FS :=
    let s := fwrite f args s
    match s.tape with | [] => (.ok .none, s) | t :: r => act t { s with tape := r }
  { none := .none, one := .i 1, emptyTuple := .o "t0", standard := .s "standard", file := "Objects/funcobject.c"
    isFunction := fun v => match v with | .fn _ => true | _ => false
    isStr := fun v => match v with | .s _ => true | v => is "str" v
    isTuple := fun v => is "tuple" v, isTupleExact := fun v => is "exact" v
    isDict := fun v => match v with | .nd _ => true | v => is "dict" v
    isCode := is "code", isCell := is "cell"
    callable := fun v => match v with | .x _ => true | .fn _ => true | v => is "callable" v
    items := fun v => (fact v).elim [] (·.items)
    dictLen := fun v s => match v with | .nd n => (s.dicts.getD (n - 1) []).length | v => (fact v).elim 0 (·.items.length)
    strText := fun v => match v with | .s t => t | v => (fact v).elim "?" (·.text)
    typeName := fun v _ => match v with | .none => "NoneType" | .b _ => "bool" | .i _ => "int" | .s _ => "str" | .x _ => "Stand" | .fn _ => "function" | .nd _ => "dict" | v => (fact v).elim "?" (·.type)
    fullName := fun v _ => match v with | .none => "NoneType" | .b _ => "bool" | .i _ => "int" | .s _ => "str" | .x _ => "stands.Stand" | .fn _ => "function" | .nd _ => "dict" | v => (fact v).elim "?" (·.full)
    address := fun v => match v with | .fn n => s!"@{n}" | _ => "?"
    nfree := fun v => (fact v).elim 0 (·.nfree), flags := fun v => (fact v).elim 0 (·.flags)
    codeName := fun v => (fact v).elim .none (·.codeName), codeQualname := fun v => (fact v).elim .none (·.codeQualname), firstConst := fun v => (fact v).bind (·.first)
    fields := fun f s => match f with | .fn n => (s.fns.lookup n).getD noFields | _ => noFields
    put := fun f F s => upd f (fun _ => F) s
    alloc := fun F s => (.fn (s.fns.length + 1), { s with fns := s.fns ++ [(s.fns.length + 1, F)] })
    newDict := fun s => (.nd (s.dicts.length + 1), { s with dicts := s.dicts ++ [[]] })
    watcher := fun i s => (s.watchers[i]?).join
    setWatcher := fun i w s => { s with watchers := s.watchers.set i w }
    active := (·.active), setActive := fun a s => { s with active := a }
    watch := fun cb ev f d s => fmap' (fun _ => ()) (pop "watch" [enc cb, ev.number, enc f, match d with | some d => enc d | none => arr ["null"]] s)
    unraisable := fun e t s => fwrite "unraisable" [t, excJ e] s
    audit := fun ev o n v s => fmap' (fun _ => ()) (pop "audit" [ev, arr ([enc o] ++ (n.toList.map fun (n : String) => arr ["s", n]) ++ v.toList.map enc)] s)
    warn := fun k t s => if c.error then (err k t, s) else (.ok (), fwrite "warn" [k, t] s)
    call := fun f l s => match f with | .x _ => pop "call" [enc f, arr (l.map enc)] s | _ => (.ok (.i 1), s) -- int and pick give an int for the 1
    repr := fun v s => (.ok ((fact v).elim "?" (·.text)), s)
    dictSet := fun d k v s => match d, k with
      | .nd n, .s _ => (.ok (), { s with dicts := s.dicts.mapIdx fun i l => if i + 1 = n then (if (l.lookup k).isSome then l.map fun p => if p.1 = k then (k, v) else p else l ++ [(k, v)]) else l })
      | _, k => (te s!"cannot use '{(fact k).elim "?" (·.type)}' as a dict key (unhashable type: '{(fact k).elim "?" (·.type)}')", s)
    moduleName := fun g s => (.ok ((fact g).bind (·.module)), s)
    loadBuiltins := fun g s => (.ok ((fact g).elim .none (·.builtins)), s)
    codeStateless := fun co g b s => match c.stateless.lookup ([co, g, b].map fun v => match v with | .o t => t | _ => "?") with | some none => (.ok (), s) | some (some (k, m)) => (err k m, s) | none => (te "stateless?", s) }
def factJ (j : Json) : D (String × Fact) := do
  let strs ← list (·.getStr?) (← field j "kinds")
  let nfree ← (← field j "nfree").getNat?
  let flags ← (← field j "flags").getNat?
  let module ← optJ (← field j "module")
  return (← getStr j "id", {
    kinds := strs, items := ← list valJ (← field j "items"), text := ← getStr j "text", type := ← getStr j "type", full := ← getStr j "full", nfree := nfree, flags := flags,
    codeName := ← valJ (← field j "name"), codeQualname := ← valJ (← field j "qualname"), first := ← optJ (← field j "first"), module := module, builtins := ← valJ (← field j "builtins") })
def ftJ (j : Json) : D FT := do match (← j.getArr?).toList with
  | [t, k, n] => match (← t.getStr?) with | "raise" => return .raise (← k.getStr?) (← n.getNat?) | "do" => return .act (← k.getStr?) (← valJ n) | _ => .error "tape"
  | _ => return .val (← valJ j)
def optE : Option V → Json | some v => enc v | none => arr ["null"]
def fieldsE (F : FFields V) : Json := arr ([F.globals, F.builtins, F.code, F.name, F.qualname, F.vectorcall].map enc ++ [F.defaults, F.kwdefaults, F.closure, F.doc, F.module, F.annotations, F.annotate, F.typeparams].map optE)
def fieldsJ (j : Json) : D (FFields V) := do
  let l ← list optJ j
  let v (i : Nat) : V := (l.getD i none).getD .none
  let o (i : Nat) : Option V := l.getD i none
  return ⟨v 0, v 1, v 2, v 3, v 4, v 5, o 6, o 7, o 8, o 9, o 10, o 11, o 12, o 13⟩
def goFn (j : Json) : D Json := do
  let facts ← list factJ (← field j "facts")
  let stateless ← list (fun q => do match (← q.getArr?).toList with | [k, .null] => return (← list (·.getStr?) k, none) | [k, m] => (do let l ← list (·.getStr?) m; return (← list (·.getStr?) k, some (l.getD 0 "", l.getD 1 ""))) | _ => .error "stateless") (← field j "stateless")
  let c : FC := ⟨facts, stateless, ← (← field j "error").getBool?⟩
  let fns ← list fieldsJ (← field j "fns")
  let watchers ← list optJ (← field j "watchers")
  let mut s : FS := { tape := ← list ftJ (← field j "tape"), fns := fns.mapIdx fun i F => (i + 1, F), watchers := watchers, active := (List.range 8).foldl (fun a i => if (watchers.getD i none).isSome then a + 2 ^ i else a) 0 }
  let N := fnOut c
  let mut out : List Json := []
  let u := fun (_ : Unit) => enc .none
  let str := fun (t : String) => arr ["s", t]
  for o in (← (← field j "ops").getArr?) do
    let l ← o.getArr?
    let a (i : Nat) : D (Option V) := match l[i]? with | some v => optJ v | none => return none
    let v (i : Nat) : D V := return (← a i).getD .none
    let r {α : Type} (out : α → Json) (m : L X FS α) : Json × FS := match fdone (m.run 50 s) s with | (.ok v, s) => (out v, s) | (.error e, s') => (encX (.out e), { s' with dicts := s'.dicts.take s.dicts.length }) -- a dict of a call that failed is gone
    let f ← v 1
    let d ← a 2
    let w := d.getD .none
    let (x, s') ← match ← l[0]!.getStr? with
      | "GetCode" => pure (r optE (getCode_ N f)) | "GetGlobals" => pure (r optE (getGlobals_ N f)) | "GetModule" => pure (r optE (getModule_ N f)) | "GetDefaults" => pure (r optE (getDefaults_ N f))
      | "GetKwDefaults" => pure (r optE (getKwDefaults_ N f)) | "GetClosure" => pure (r optE (getClosure_ N f)) | "GetAnnotations" => pure (r enc (Fn.getAnnotations_ N f))
      | "SetDefaults" => pure (r u (setDefaults_ N f d)) | "SetKwDefaults" => pure (r u (setKwDefaults_ N f d)) | "SetClosure" => pure (r u (setClosure_ N f w)) | "SetAnnotations" => pure (r u (setAnnotations_ N f d))
      | "SetVectorcall" => pure (r u (setVectorcall_ N f w))
      | "get" => (match w with
        | .s "__code__" => pure (r enc (fgetCode_ N f)) | .s "__name__" => pure (r enc (fgetName_ N f)) | .s "__qualname__" => pure (r enc (fgetQualname_ N f)) | .s "__doc__" => pure (r enc (fgetDoc_ N f)) | .s "__module__" => pure (r enc (fgetModule_ N f))
        | .s "__defaults__" => pure (r enc (fgetDefaults_ N f)) | .s "__kwdefaults__" => pure (r enc (fgetKwdefaults_ N f)) | .s "__annotate__" => pure (r enc (Fn.getAnnotate_ N f)) | .s "__annotations__" => pure (r enc (fgetAnnotations_ N f))
        | .s "__type_params__" => pure (r enc (getTypeParams_ N f)) | _ => .error "get")
      | "set" => let x ← a 3; (match w with
        | .s "__code__" => pure (r u (fsetCode_ N f x)) | .s "__name__" => pure (r u (fsetName_ N f x)) | .s "__qualname__" => pure (r u (fsetQualname_ N f x)) | .s "__doc__" => pure (r u (fsetDoc_ N f x)) | .s "__module__" => pure (r u (fsetModule_ N f x))
        | .s "__defaults__" => pure (r u (fsetDefaults_ N f x)) | .s "__kwdefaults__" => pure (r u (fsetKwdefaults_ N f x)) | .s "__annotate__" => pure (r u (setAnnotate_ N f x)) | .s "__annotations__" => pure (r u (fsetAnnotations_ N f x))
        | .s "__type_params__" => pure (r u (setTypeParams_ N f x)) | _ => .error "set")
      | "repr" => pure (r str (Fn.repr_ N f))
      | "add" => pure (r (fun (n : Nat) => arr ["i", toString n]) (addWatcher_ N f)) | "clear" => (match f with | .i i => pure (r u (clearWatcher_ N i)) | _ => .error "clear")
      | "New" => pure (r enc (new_ N f w)) | "NewWithQualName" => let q ← a 3; pure (r enc (newWithQualName_ N f w q))
      | "eval" =>
        let d ← a 3; let k ← a 4; let cl ← a 5
        let d := match d with | some (.o t) => if ((facts.lookup t).elim [] (·.items)) = [] then some (.o "t0") else some (V.cp t) | _ => some (.o "t0")
        pure (r enc (do let b ← op (N.loadBuiltins w); fromConstructor_ N ⟨w, b, N.codeName f, N.codeName f, f, d, k, cl⟩))
      | "new" => let n1 ← a 3; let n2 ← a 4; let n3 ← a 5; let n4 ← a 6; pure (r enc (newImpl_ N f w n1 n2 n3 n4))
      | "stateless" => pure (r u (verifyStateless_ N f))
      | t => .error ("op " ++ t)
    s := s'
    out := out ++ [x]
  return Json.mkObj [("ok", arr [arr out, .arr s.log, arr (s.fns.map fun p => fieldsE p.2), arr (s.dicts.map fun l => arr (l.map fun p => arr [enc p.1, enc p.2])), arr (s.watchers.map optE)])]
def handler : Handler := fun fn j => match fn with
  | "wr" => some (goWr j)
  | "fn" => some (goFn j)
  | "def" => some do
    let t ← getStr j "n"
    let s : FS := { tape := [], fns := [(1, noFields)] }
    match fdone ((setFunctionTypeParams_ (fnOut ⟨[], [], false⟩) (.fn 1) (.o t)).run 9 s) s with
    | (.ok v, s) => return Json.mkObj [("ok", arr [enc v, match (s.fns.lookup 1).bind (·.typeparams) with | some (.o "tp1") => arr ["A"] | some (.o "tp2") => arr ["A", "B"] | some (.o "tp3") => arr ["B", "A", "C"] | _ => arr []])]
    | _ => .error "def"
  | _ => none
end PyLean.CoreLibs.Fnc.Diff

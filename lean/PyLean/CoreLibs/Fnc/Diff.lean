import PyLean.CoreLibs.Fnc.Wrap
import PyLean.CoreLibs.Blt.EnvDiff

/-! Difftest of Fnc, difftest/corelibs_function.py. The outside has one classmethod or staticmethod c, objects of the interpreter whose attributes come with the case, and stand-ins whose methods are written to a log and give what is next on a tape. -/

namespace PyLean.CoreLibs.Fnc.Diff

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Blt
open PyLean.CoreLibs.Blt.EnvDiff (D X arr te err list isAttr encX)

def rs := EnvDiff.reprStr

/-- x a stand-in; o an object of the interpreter with this name; c the object of the case; bm a bound method; kw a dict with str keys -/
inductive V | none | b (v : Bool) | i (v : Int) | s (v : String) | x (n : Nat) | o (t : String) | c | bm (f s : V) | kw (l : List (String × Int))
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
  | .bm f s => arr ["bm", enc f, enc s] | .kw l => arr ["kw", arr (l.map fun p => arr [p.1, toString p.2])]
def write (f : String) (args : List Json) (s : St) : St := { s with log := s.log.push (arr [f, arr args]) }
def map' (f : α → β) (r : Except X α × St) : Except X β × St := match r with | (.ok a, s) => (.ok (f a), s) | (.error e, s) => (.error e, s)
def done (r : Option (Res X St α)) (s0 : St) : Except X α × St := match r with | none => (te "STEPS", s0) | some (.ok v, s) => (.ok v, s) | some (.error (.out e), s) => (.error e, s) | some (.error (.new k t), s) => (err k t, s)
def truth : V → Bool | .none => false | .b v => v | .i v => v ≠ 0 | .s v => v ≠ "" | .kw l => l ≠ [] | _ => true
def setKey (l : List (String × V)) (k : String) (v : V) : List (String × V) := if (l.lookup k).isSome then l.map fun p => if p.1 = k then (k, v) else p else l ++ [(k, v)]
def isCm (t : String) : Bool := t = "CSub" || t = "classmethod" || t = "ClassMethod"
def tname (c : Case) (s : St) : V → String
  | .none => "NoneType" | .b _ => "bool" | .i _ => "int" | .s _ => "str" | .x _ => "Stand" | .c => s.type | .bm _ _ => "method" | .kw _ => "dict" | .o t => (c.reals.lookup t).elim "?" (·.type)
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
def handler : Handler := fun fn j => match fn with
  | "wr" => some (goWr j)
  | _ => none
end PyLean.CoreLibs.Fnc.Diff

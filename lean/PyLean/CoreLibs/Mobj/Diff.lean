import PyLean.CoreLibs.Mobj.Obj
import PyLean.CoreLibs.Blt.EnvDiff

/-! Difftest of Mobj, difftest/corelibs_modules.py. The outside has the dictionary and the spec of the case, lazy imports, and stand-ins that take what they give from a tape. -/

namespace PyLean.CoreLibs.Mobj.Diff

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Blt
open PyLean.CoreLibs.Blt.EnvDiff (D X arr te err list isAttr encX)

/-- m is the module, md its dictionary, other a second dictionary, made a module that a function makes with its dictionary fresh, and new a new dictionary -/
inductive V | none | b (v : Bool) | i (v : Int) | s (v : String) | l (v : List String) | x (n : Nat) | spec | lazy (n : Nat) | m | md | other | made | fresh | new | set (v : List String)
  deriving DecidableEq, Inhabited
inductive T | val (v : V) | raise (kind : String) (n : Nat) | again (name : String)
structure St where
  dict : List (String × V)
  tape : List T
  other : List (String × V) := []
  fresh : List (String × V) := []
  /-- the lazy imports that are being resolved -/
  busy : List Nat := []
  log : Array Json := #[]
structure Case where
  cls : String
  spec : List (String × T)
  std : Option V
  p0 : Option String
  safe : Bool := false
  cwd : Option String := Option.none

def enc : V → Json
  | .none => arr ["n"] | .b v => arr ["b", v] | .i v => arr ["i", toString v] | .s v => arr ["s", v] | .l v => arr ["l", arr (v.map fun (t : String) => (t : Json))] | .x n => arr ["x", n] | .spec => arr ["spec"] | .lazy n => arr ["lazy", n]
  | .m => "m" | .md => "md" | .other => "other" | .made => "made" | .fresh => "fresh" | .new => "new" | .set _ => "set"
def optJ : Option V → Json | none => arr ["null"] | some v => enc v
def tname : V → String | .none => "NoneType" | .b _ => "bool" | .i _ => "int" | .s _ => "str" | .l _ => "list" | .x _ => "Stand" | .spec => "Spec" | .m => "module" | .md => "dict" | .other => "dict" | .lazy _ => "lazy_import" | _ => "?"
def give : T → Except X V | .val v => .ok v | .raise k n => .error (.tape k n) | .again _ => te "AGAIN"
def nats (t : String) : List Nat := t.toList.map Char.toNat
def name : V → String | .s t => t | _ => "?"
def put (d : List (String × V)) (k : String) (v : V) : List (String × V) := if (d.lookup k).isSome then d.map fun p => if p.1 = k then (k, v) else p else d ++ [(k, v)]
def map (f : α → β) (r : Except X α × St) : Except X β × St := match r with | (.ok a, s) => (.ok (f a), s) | (.error e, s) => (.error e, s)

def dictOf (d : V) (s : St) : List (String × V) := match d with | .md => s.dict | .other => s.other | .fresh => s.fresh | _ => []
def edit (d : V) (f : List (String × V) → List (String × V)) (s : St) : St := match d with | .md => { s with dict := f s.dict } | .other => { s with other := f s.other } | .fresh => { s with fresh := f s.fresh } | _ => s
def isDictV (v : V) : Bool := match v with | .md => true | .other => true | .fresh => true | .new => true | _ => false

/-- `n` bounds how deep a function that is called asks for the attribute again; the tape of a case has at most three such entries. -/
def world (c : Case) (n : Nat) : OEnv V X St :=
  let write (f : String) (args : List V) (s : St) : St := { s with log := s.log.push (arr [f, arr (args.map enc)]) }
  let next (dflt : T) (s : St) : T × St := match s.tape with | [] => (dflt, s) | t :: r => (t, { s with tape := r })
  let rec turn (again : String → St → Except X (Option V) × St) (dflt : T) : Nat → St → Except X V × St
    | 0, s => (te "TURNS", s)
    | k + 1, s => match next dflt s with
      | (.again a, s) => (match again a s with
        | (.ok r, s) => turn again dflt k { s with log := s.log.push (arr ["again", arr [optJ r]]) }
        | (.error e, s) => (.error e, s))
      | (t, s) => (give t, s)
  let again (a : String) (s : St) : Except X (Option V) × St := match n with
    | 0 => (te "DEPTH", s)
    | n + 1 => match (getattro_ (world c n).toMEnv .m (.s a) true).run 100 s with
      | none => (te "STEPS", s)
      | some (.ok r, s) => (.ok r, s)
      | some (.error (.out e), s) => (.error e, s)
      | some (.error (.new k t), s) => (err k t, s)
  let pop (f : String) (args : List V) (s : St) (dflt : T := .val .none) : Except X V × St := turn again dflt 9 (write f args s)
  -- an import may give a lazy import again
  let rec resolve : Nat → V → St → Except X V × St
    | 0, _, s => (te "TURNS", s)
    | n + 1, v, s => match v with
      | .lazy k => if s.busy.contains k then (err "ImportCycleError" s!"cannot import name 'lazy{k}' (most likely due to a circular import)", s) else
        let (r, s) := pop "import" [.s s!"lazy{k}"] { s with busy := k :: s.busy }
        let (r, s) := match r with | .ok r => resolve n r s | r => (r, s)
        (r, { s with busy := s.busy.erase k })
      | v => (.ok v, s)
  let isTrueV := fun v => v == V.b true
  let generic (a : V) (s : St) : Except X V × St :=
    if a = .s "__dict__" then (if c.cls = "dict" then pop "dict" [] s (.val .md) else (.ok .md, s)) else
    if c.cls = "prop" ∧ a = .s "foo" then pop "prop" [] s
    else match s.dict.lookup (name a) with
      | some v => (.ok v, s)
      | none => if c.cls = "attr" ∧ a = .s "foo" then (.ok (.i 5), s) else (err "AttributeError" "?", s)
  { id := .s
    chars := fun v => match v with | .s t => some (nats t) | _ => none
    isAttrErr := isAttr
    dictOf := fun m => if m = .made then .fresh else .md
    exact := fun _ => c.cls = "module"
    generic := fun _ a s => generic a s
    genericOpt := fun _ a s => match generic a s with | (.ok v, s) => (.ok (some v), s) | (.error e, s) => if isAttr e then (.ok none, s) else (.error e, s)
    lazySub := fun _ _ _ s => (.ok (none, s.dict.lookup "__name__" == some (.s "pkgm")), s)
    typeLookup := fun _ a _ => if a = .s "foo" then (if c.cls = "prop" then some (.x 0) else if c.cls = "attr" then some (.i 5) else none) else none
    hasGet := fun v => v == .x 0
    getItem := fun d k s => (.ok ((dictOf d s).lookup (name k)), s)
    isLazy := fun v => match v with | .lazy _ => true | _ => false
    resolving := fun v s => match v with | .lazy k => s.busy.contains k | _ => false
    reify := fun v a d s => match resolve 9 v s with
      | (.ok r, s) => (.ok r, edit d (fun l => if l.lookup (name a) = some v then put l (name a) r else l) s)
      | r => r
    call := fun f l s => match f with | .x _ => pop "call" (f :: l) s | f => (te s!"'{tname f}' object is not callable", s)
    optAttr := fun o a s => match o with
      | .spec =>
        let s := write "spec" [a] s
        (match (c.spec.lookup (name a)).map give with
        | none => (.ok none, s) | some (.ok v) => (.ok (some v), s) | some (.error e) => if isAttr e then (.ok none, s) else (.error e, s))
      | _ => (.ok none, s)
    isTrue := fun v s => match v with
      | .x _ => map isTrueV (pop "bool" [v] s (.val (.b true)))
      | .none => (.ok false, s) | .b v => (.ok v, s) | .i v => (.ok (v ≠ 0), s) | .s v => (.ok (v ≠ ""), s) | _ => (.ok true, s)
    contains := fun v a s => match v with
      | .l t => (.ok (t.contains (name a)), s)
      | .set t => (.ok (t.contains (name a)), s)
      | .x _ => map isTrueV (pop "contains" [v, a] s (.val (.b true)))
      | v => (te s!"argument of type '{tname v}' is not a container or iterable", s)
    safePath := c.safe
    sysPath0 := c.p0.map nats
    cwd := fun _ => c.cwd.map nats
    sysAttr := fun _ s => (.ok c.std, s)
    isAnySet := fun v => match v with | .set _ => true | _ => false
    none := .none, one := .i 1, moduleType := .none
    isModule := fun v => v == .m
    isDict := isDictV
    exactStr := fun v => match v with | .s _ => true | _ => false
    callable := fun v => match v with | .x _ => true | _ => false
    fullName := fun v _ => match v with | .x _ => "__main__.Stand" | v => tname v
    setItem := fun d k v s => (.ok (), edit d (fun l => put l (name k) v) s)
    pop := fun d k s => (.ok ((dictOf d s).lookup (name k)).isSome, edit d (fun l => l.filter fun p => p.1 ≠ name k) s)
    keys := fun d s => (.ok (.l ((dictOf d s).map (·.1))), s)
    mkDict := fun s => (.new, s)
    getAttr := fun m a s => match n with
      | 0 => (te "DEPTH", s)
      | n + 1 => match (getattr_ (world c n).toMEnv m a).run 100 s with
        | some (.ok (some r), s) => (.ok r, s)
        | some (.error (.out e), s) => (.error e, s)
        | some (.error (.new k t), s) => (err k t, s)
        | _ => (te "STEPS", s)
    setAttr := fun _ k v s => (.ok (), edit .md (fun l => put l (name k) v) s)
    alloc := fun _ s => (.made, s)
    setName := fun _ _ s => s
    moduleRepr := fun m s => pop "repr" [m] s
    fromC := fun t s => match String.fromUTF8? ⟨((t.takeWhile (· ≠ 0)).map UInt8.ofNat).toArray⟩ with | some t => (.ok (.s t), s) | none => (err "UnicodeDecodeError" "'utf-8' codec can't decode byte 0xff in position 0: invalid start byte", s)
    utf8 := fun v s => (.ok (((name v).toUTF8.toList.map UInt8.toNat).takeWhile (· ≠ 0)), s) }

def valJ (j : Json) : D V := do
  match (← j.getArr?).toList with
  | [] => .error "val"
  | t :: l => match (← t.getStr?), l with
    | "n", [] => return .none
    | "b", [v] => return .b (← v.getBool?)
    | "i", [v] => match (← v.getStr?).toInt? with | some i => return .i i | none => .error "int"
    | "s", [v] => return .s (← v.getStr?)
    | "l", [v] => return .l (← list (·.getStr?) v)
    | "x", [v] => return .x (← v.getNat?)
    | "spec", [] => return .spec
    | "dict", [v] => return if (← v.getStr?) = "md" then .md else .other
    | "lazy", [v] => return .lazy (← v.getNat?)
    | s, _ => .error ("val " ++ s)
def tapeJ (j : Json) : D T := do
  match (← j.getArr?).toList with
  | [t, k, n] => if (← t.getStr?) = "raise" then return .raise (← k.getStr?) (← n.getNat?) else return .val (← valJ j)
  | [t, a] => if (← t.getStr?) = "again" then return .again (← a.getStr?) else return .val (← valJ j)
  | _ => return .val (← valJ j)
def pairsJ (f : Json → D α) (j : Json) : D (List (String × α)) := list (fun p => do match (← p.getArr?).toList with | [k, v] => return (← k.getStr?, ← f v) | _ => .error "pair") j
def pairs (l : List (String × V)) : Json := arr (l.map fun p => arr [p.1, enc p.2])
def ending (out : α → St → Json) (r : Option (Res X St α)) (s0 : St) : Json :=
  let (r, s) := match r with | none => (("STEPS" : Json), s0) | some (.ok v, s) => (out v s, s) | some (.error e, s) => (encX e, s)
  Json.mkObj [("ok", arr [r, arr s.log.toList, pairs s.dict, pairs s.other])]
def handler : Handler := fun fn j => some do
  if fn = "where" then
    let c : Case := { cls := "module", spec := [("has_location", .val (.b true)), ("origin", .val (.s (← getStr j "origin")))], std := some (.set ["json"]), p0 := some "", safe := ← (← field j "safe").getBool?, cwd := some (← getStr j "cwd") }
    return Json.mkObj [("ok", match (getattr_ (world c 0).toMEnv .m (.s "foo")).run 100 { dict := [("__name__", .s "json"), ("__spec__", .spec)], tape := [] } with | some (.error (.new _ t), _) => (t : Json) | _ => "?")]
  let s : St := { dict := ← pairsJ valJ (← field j "dict"), tape := ← list tapeJ (← field j "tape") }
  let std ← field j "std"
  let std ← (if std.isNull then return none else do match (← std.getArr?).toList with | [k, l] => (do let l ← list (·.getStr?) l; return some (if (← k.getStr?) = "list" then .l l else .set l)) | _ => .error "std")
  let c : Case := { cls := ← getStr j "class", spec := ← pairsJ tapeJ (← field j "spec"), std := std, p0 := some (← getStr j "p0") }
  let N := world c 5
  if fn ≠ "attribute" then
    let s := { s with other := ← pairsJ valJ (← field j "other") }
    let args ← (← field j "args").getArr?
    let bytes : Option (List Nat) := match args[0]? with | some a => (match (do let l ← a.getArr?; list (·.getNat?) l[1]! : D (List Nat)) with | .ok l => some l | _ => none) | none => none
    let a : List V := args.toList.filterMap fun a => (valJ a).toOption
    let m := a.head?.getD .m
    let o (p : L X St V) : Json := ending (fun v s => if v = .made then arr ["module", pairs s.fresh] else enc v) (p.run 100 s) s
    let u (p : L X St Unit) : Json := ending (fun _ _ => enc .none) (p.run 100 s) s
    let t (p : L X St (List Nat)) : Json := ending (fun l _ => arr ["y", arr (l.map fun (n : Nat) => (n : Json))]) (p.run 100 s) s
    return ← match fn with
      | "init" => pure (u (modInit_ N .m m a[1]?))
      | "NewObject" => pure (o (newObject_ N m))
      | "New" => pure (o (new_ N (bytes.getD [])))
      | "SetDocString" => pure (u (setDoc_ N .m (bytes.getD [])))
      | "GetDict" => pure (o (getDict_ N m))
      | "GetNameObject" => pure (o (nameObject_ N m))
      | "GetName" => pure (t (getName_ N m))
      | "GetFilenameObject" => pure (o (fileObject_ N m))
      | "GetFilename" => pure (t (getFile_ N m))
      | "repr" => pure (o (repr_ N .m))
      | "dir" => pure (o (dir_ N .m))
      | "get_annotate" => pure (o (getAnnotate_ N .m))
      | "set_annotate" => pure (u (setAnnotate_ N .m a.head?))
      | "get_annotations" => pure (o (getAnnotations_ N .m))
      | "set_annotations" => pure (u (setAnnotations_ N .m a.head?))
      | f => .error ("fn " ++ f)
  let N := N.toMEnv
  let a ← getStr j "name"
  return ending (fun v _ => optJ v) ((if ← (← field j "suppress").getBool? then getattro_ N .m (.s a) true else getattr_ N .m (.s a)).run 100 s) s
end PyLean.CoreLibs.Mobj.Diff

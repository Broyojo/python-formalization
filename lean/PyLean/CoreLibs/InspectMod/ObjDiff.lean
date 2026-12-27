import PyLean.CoreLibs.InspectMod.Diff
import PyLean.CoreLibs.InspectMod.Frames
import PyLean.CoreLibs.InspectMod.Derive
import PyLean.CoreLibs.InspectMod.Text
import PyLean.CoreLibs.InspectMod.Static
import PyLean.CoreLibs.InspectMod.Members
import PyLean.CoreLibs.InspectMod.Block
import PyLean.CoreLibs.InspectMod.Closure
import PyLean.CoreLibs.InspectMod.Fmt
import PyLean.CoreLibs.InspectMod.Tree
import PyLean.UnicodeObj.TextCase

/-! Difftest of the functions that ask an object, difftest/corelibs_inspect_obj_diff.py. The objects are numbers: 0 to 5 are None, `type`, `object`, a default, the empty tuple and the coroutine mark; from 10 on objects
that write down what they are asked; 500 more is the type of an object; from 2000 on a str. -/

namespace PyLean.CoreLibs.InspectMod

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli

structure Ob where
  id : Nat
  cls : String
  attrs : List (String × Nat)
  tattrs : List (String × Nat)
  items : List Nat
  flags : List String
  truth : Bool
  callable : Bool
  abc : Bool
def Flag.str : Flag → String | .generator => "generator" | .coroutine => "coroutine" | .asyncGenerator => "asyncGenerator" | .iterableCoroutine => "iterableCoroutine" | .isAbstract => "isAbstract"
def clsText : Cls → String
  | .module => "module" | .type => "type" | .method => "method" | .function => "function" | .asyncGen => "asyncGen" | .generator => "generator" | .coroutine => "coroutine" | .traceback => "traceback" | .frame => "frame"
  | .code => "code" | .builtin => "builtin" | .methodWrapper => "methodWrapper" | .member => "member" | .getset => "getset" | .awaitable => "awaitable" | .singledispatchGet => "singledispatchGet"
  | .classmethodDescr => "classmethodDescr" | .wrapperDescr => "wrapperDescr" | .str => "str" | .tuple => "tuple" | .dict => "dict" | .genericAlias => "genericAlias" | .forwardRef => "forwardRef"
abbrev OM (α : Type) := M Tape.St Nat α
def note (s : String) : OM Unit := fun e => (.ok (), { e with log := s :: e.log })
def attrErr {α : Type} : OM α := err "AttributeError" []
/-- A question that may be in the list of those that raise. -/
def askO {α : Type} (name : String) (u : Nat) (more : String) (a : OM α) : OM α := do Tape.ask name u more (); a
section
variable (g : List Ob)
def find (u : Nat) : Option Ob := g.find? (·.id = u)
def valueOf (l : List (String × Nat)) (n : String) : OM Nat := match l.lookup n with | none => attrErr | some 9000 => raise (.user 9000) | some 9001 => err "ValueError" (cs "x") | some v => pure v
def getU (u : Nat) (n : String) : OM Nat := match find g u with
  | some o => do note s!"get {u} {n}"; valueOf o.attrs n
  | none => match (if u ≥ 500 then find g (u - 500) else none) with
    | some o => do note s!"tget {u - 500} {n}"; valueOf o.tattrs n
    | none => attrErr
def classIs (test : String → Bool) (u : Nat) : OM Bool := match find g u with
  | none => pure (test (if u ≥ 2000 then "str" else if u = 1 ∨ u = 2 then "type" else if u = 4 then "tuple" else if u = 6 then "wrapperDescr" else if u = 7 then "builtin" else ""))
  | some o => if o.abc ∧ test "type" then pure true else do
    note s!"get {u} __class__"
    if o.cls = "none" then pure false else if o.cls = "own" then raise (.user 9000)
    else if o.cls = "attr" then do let _ ← tryX (valueOf o.attrs "__class__") fun e => match e with | .py "AttributeError" _ => some (pure 0) | _ => none; pure false
    else pure (test o.cls)
def loopM (test : Nat → OM (Option Nat)) : Nat → Nat → OM Nat
  | 0, _ => err "modelFuel" []
  | n + 1, u => do match ← test u with | none => pure u | some v => loopM test n v
def unPart : Nat → OM Nat := loopM (fun u => do if ← classIs g (· = "partial") u then some <$> getU g u "func" else pure none) 99
def catchA (m : OM Nat) (d : Nat) : OM Nat := tryX m fun e => match e with | .py "AttributeError" _ => some (pure d) | _ => none
def unPartM (u : Nat) : OM Nat := do
  if u = 0 then pure 0 else
    loopM (fun u => do
      let v ← loopM (fun u => do let p ← catchA (getU g u "__partialmethod__") 0; if ← classIs g (· = "partialmethod") p then some <$> getU g u "__partialmethod__" else pure none) 99 u
      let v ← loopM (fun u => do if ← classIs g (· = "partialmethod") u then some <$> getU g u "func" else pure none) 99 v
      let v ← unPart g v
      pure (if v = u then none else some v)) 99 u
def IT : I Tape.St Nat where
  none := 0
  typeObj := 1
  objectObj := 2
  void := 3
  empty := 4
  mark := 5
  isinst u c := if c = .awaitable then classIs g (fun s => s = "awaitable" ∨ s = "coroutine") u else classIs g (· = clsText c) u
  typeOf u := u + 500
  get := getU g
  isAttr e := match e with | .py "AttributeError" _ => true | _ => false
  flag u f := askO "and" u (" " ++ f.str) (pure (match find g u with | some o => o.flags.contains f.str | none => false))
  truth u := match find g u with | some o => askO "bool" u "" (pure o.truth) | none => pure (u ≠ 0 ∧ u ≠ 4)
  callable u := match find g u with | some o => o.callable | none => u = 1 ∨ u = 2
  repr u := askO "repr" u "" (pure (cs s!"<{u}>"))
  set u n v := askO "set" u s!" {n} {v}" (pure ())
  unPartial := unPart g
  unPartialmethod := unPartM g
  isABCMeta u := pure (match find g (u - 500) with | some o => o.abc | none => false)
  values u := askO "items" u "" (pure (match find g u with | some o => o.items | none => []))
  iter u := if u = 4 then pure [] else askO "iter" u "" (pure (match find g u with | some o => o.items | none => []))
  getO u n := if n ≥ 2000 then getU g u s!"s{n}" else err "TypeError" (cs "attribute name must be string, not 'T'")
  frame := do note "frame"; pure 10
  exception := do note "exception"; pure 10
  call f a := match find g f with
    | some o => if o.callable then askO "call" f s!" {a}" (valueOf o.attrs "ret") else err "TypeError" (cs "'T' object is not callable")
    | none => err "TypeError" (cs "not callable")
end
/-- The strs with dots. -/
def dotted : List (Nat × List String) := [(3001, ["s2001", "s2000"]), (3002, ["s2001", "<locals>", "s2000"]), (3003, ["s2001", "s2002", "s2000"]), (3004, ["x", "s2000"]), (3005, ["s2001", "s2001"])]
def textOf (n : Nat) : String := match dotted.lookup n with | some l => ".".intercalate l | none => s!"s{n}"
def ofP (n : PStr) : String := String.ofList (n.map Char.ofNat)
def keyOf (x : Nat) : PStr := cs s!"s{2000 + x % 5}"
/-- `keys` are the names in a dict, `names` what `dir` gives, `mods` the modules. -/
def DT (g : List Ob) (keys names : List (Nat × List Nat)) (mods : List (Nat × Nat)) : D Tape.St Nat :=
  let I := IT g
  let isIn (d : Nat) (n : String) : OM Bool := if (find g d).isSome then askO "in" d s!" {n}" (pure (((keys.lookup d).getD []).any fun k => s!"s{k}" = n ∨ k = 1 ∧ n = "__new__" ∨ k = 2 ∧ n = "__init__")) else err "TypeError" (cs "argument of type 'NoneType' is not a container or iterable")
  let item (d : Nat) (n : String) : OM Nat := askO "item" d s!" {n}" (match find g d with | some o => valueOf o.attrs "item" | none => attrErr)
  { I with
    get := fun u n => if n = "__class__" then (match find g u with
        | some o => do note s!"get {u} __class__"; if o.cls = "none" then attrErr else if o.cls = "own" then raise (.user 9000) else if o.cls = "attr" then valueOf o.attrs n else pure 1
        | none => pure 1) else if u = 1 ∧ n = "__mro__" then pure 4 else getU g u n
    modGet := fun m => do note s!"modget {m}"; pure ((mods.lookup m).getD 0)
    iter := fun u => if u = 4 ∨ (find g u).isSome then I.iter u else err "TypeError" (cs (if u = 0 then "'NoneType' object is not iterable" else "'type' object is not iterable"))
    qual := fun q => pure (((dotted.lookup q).getD ["x"]).dropLast.map cs)
    getN := fun u n => getU g u (ofP n)
    isProp := classIs g (· = "property")
    isCached := classIs g (· = "cached")
    isDyn := classIs g (· = "dyn")
    qualEq := fun a b c => pure (textOf a ++ "." ++ textOf b = textOf c)
    inO := fun d n => isIn d (textOf n)
    itemO := fun d n => item d (textOf n)
    inN := fun d n => isIn d (ofP n)
    itemN := fun d n => item d (ofP n)
    ownDoc := fun u => askO "owndoc" u "" (match find g u with | some o => valueOf o.attrs "own" | none => attrErr)
    eqS := fun a b => pure (a = b)
    isType := fun e => match e with | .py "TypeError" _ => true | _ => false
    text := fun u => cs s!"{u}"
    dir := fun u => askO "dir" u "" (pure (((names.lookup u).getD []).map fun n => cs s!"s{n}"))
    items := fun u => if (find g u).isNone then attrErr else do pure ((← I.values u).map fun x => (keyOf x, x)) }
def decAttrs (j : Json) : Except String (List (String × Nat)) := decL (fun j => do match (← j.getArr?).toList with | [a, b] => return (← a.getStr?, ← b.getNat?) | _ => .error "attrs") j
def decOb (j : Json) : Except String Ob := do
  return ⟨← getNat j "id", ← getStr j "cls", ← decAttrs (← field j "attrs"), ← decAttrs (← field j "tattrs"), ← decL (·.getNat?) (← field j "items"), ← decL (·.getStr?) (← field j "flags"), ← getBool j "truth", ← getBool j "callable", ← getBool j "abc"⟩
def docHandler (fn : String) (j : Json) : Option (Except String Json) := do
  if fn.splitOn ":" |>.head? |> fun x => x ∉ [some "findclass", some "finddoc", some "owndoc", some "getdoc", some "members", some "membersstatic"] then none else
  some do
    let g ← decL decOb (← field j "objs")
    let pairs {β : Type} (k : String) (f : Json → Except String β) : Except String (List (Nat × β)) := do decL (fun j => do match (← j.getArr?).toList with | [a, b] => return (← a.getNat?, ← f b) | _ => .error "pair") (← field j k)
    let W := DT g (← pairs "keys" (decL (·.getNat?))) (← pairs "names" (decL (·.getNat?))) (← pairs "mods" (·.getNat?))
    let st ← decSt j
    let out (r : Json) : Except String Json := .ok (Json.mkObj [("ok", r)])
    let n : Nat → Json := fun (n : Nat) => n
    let t : Option PStr → Json := fun o => match o with | none => .null | some s => enc s
    let m : List (PStr × Nat) → Json := fun l => .arr (l.map fun x => .arr #[enc x.1, n x.2]).toArray
    let p := if fn.endsWith "p" then 11 else 0
    match fn.splitOn ":" with
    | ["findclass"] => out (run st (findclass W 10) n)
    | ["finddoc", b] => out (run st (finddoc W (10, b = "1")) n)
    | ["owndoc"] => out (run st (getowndoc W 10) n)
    | ["getdoc", b] => out (run st (getdoc W (10, b.startsWith "1", b.endsWith "1")) t)
    | ["members", _] => out (run st (getmembers W (10, p)) m)
    | _ => out (run st (membersOf W (fun o a => askO "static" o s!" {ofP a}" (match find g o with | some b => valueOf b.attrs (ofP a) | none => attrErr)) (10, p)) m)
def encStrs (l : List PStr) : Json := .arr (l.map enc).toArray
def encOS (o : Option PStr) : Json := match o with | none => .null | some s => enc s
def files : List (Nat × String) := [(3010, "a.pyc"), (3011, "b.so"), (3012, "<x>"), (3013, "c.fwork"), (3014, ""), (3015, "d.py"), (3016, "<y>.fwork"), (3017, "<z"), (3020, "__main__"), (3021, "<module>")]
def fileOf (u : Nat) : PStr := cs ((files.lookup u).getD (textOf u))
def isWs (c : Nat) : Bool := UnicodeObj.unicodeIsSpace [c]
def strsOf (j : Json) (k : String) : Except String (List PStr) := do decL dec (← field j k)
def srcHandler (fn : String) (j : Json) : Option (Except String Json) := do
  let some kind := (fn.splitOn ":").head? | none
  if kind ≠ "src" then none else some do
    let g ← decL decOb (← field j "objs")
    let pairs (k : String) : Except String (List (Nat × Nat)) := do decL (fun j => do match (← j.getArr?).toList with | [a, b] => return (← a.getNat?, ← b.getNat?) | _ => .error "pair") (← field j k)
    let W := DT g [] [] (← pairs "mods")
    let cache ← strsOf j "cache"; let exist ← strsOf j "exist"; let modu ← getNat j "module"; let l1 ← strsOf j "lines"; let l2 ← strsOf j "lines2"
    let say {α : Type} (n : String) (o : Nat) (p : String) (a : α) : OM α := Tape.ask n o p a
    let S : F Tape.St Nat := { W.toI with
      truth := fun u => if u = 3014 then pure false else W.truth u
      get := W.get
      modGet := W.modGet
      isMain := fun u => pure (u = 3020)
      isModule := fun u => pure (u = 3021)
      typeName := fun u => cs (if u = 0 then "NoneType" else if u < 5 then "type" else if u ≥ 2000 then "str" else "T")
      text := fileOf
      root := fun p => ((p.reverse.dropWhile (· ≠ 46)).drop 1).reverse
      bytecode := [cs ".pyc"]
      source0 := cs ".py"
      extension := [cs ".cpython.so", cs ".so"]
      inCache := fun p => say "cache" 0 s!" {ofP p}" (p ∈ cache)
      exist := fun p => say "exists" 0 s!" {ofP p}" (p ∈ exist)
      module := fun o p => say "module" o s!" {ofP p}" modu
      normal := fun p => say "abs" 0 s!" {ofP p}" (47 :: p)
      check := fun p => say "check" 0 s!" {ofP p}" ()
      getlines := fun p d => say "getlines" 0 (s!" {ofP p}" ++ (match d with | none => "" | some d => s!" {d}")) l1
      codeLines := fun c => say "codelines" c "" l2
      first := fun o => askO "first" o "" (match (find g o).bind fun b => b.attrs.lookup "first" with
        | none => err "KeyError" [] | some 9000 => raise (.user 9000) | some 9001 => err "ValueError" (cs "x") | some 9002 => err "TypeError" [] | some v => pure ((v : Int) - 11))
      less := fun o => askO "sub" o "" (if (find g o).isSome then pure ((o : Int) - 11) else err "TypeError" (cs "sub"))
      isTK := fun e => match e with | .py "TypeError" _ | .py "KeyError" _ => true | _ => false
      isOT := fun e => match e with | .py "TypeError" _ | .py "OSError" _ => true | _ => false
      block := fun l => say "block" 0 s!" {l.length}" (l.take 2)
      space := isWs }
    let st ← decSt j
    let out (r : Json) : Except String Json := .ok (Json.mkObj [("ok", r)])
    let ln : List PStr × Int → Json := fun r => .arr #[encStrs r.1, r.2]
    match fn.splitOn ":" with
    | [_, "file"] => out (run st (getfile S 10) fun (n : Nat) => n)
    | [_, "sourcefile"] => out (run st (getsourcefile S 10) encOS)
    | [_, "absfile"] => out (run st (getabsfile S (10, none)) enc)
    | [_, "absfile1"] => out (run st (getabsfile S (10, some (cs "q"))) enc)
    | [_, "find"] => out (run st (findsource S 10) ln)
    | [_, "lines"] => out (run st (getsourcelines S 7 10) ln)
    | [_, "source"] => out (run st (getsource S 7 10) enc)
    | _ => out (run st (getcomments S 10) encOS)
def attrsOf (g : List Ob) (u : Nat) : List (String × Nat) := match find g u with | some o => o.attrs | none => match (if u ≥ 500 then find g (u - 500) else none) with | some o => o.tattrs | none => []
def QT (g : List Ob) (keys : List (Nat × List Nat)) (skip : Bool) : Q Tape.St Nat :=
  let W := DT g keys [] []
  let say (n : String) (o : Nat) (p a : String) : OM Nat := askO n o p (valueOf (attrsOf g o) a)
  let orSelf (n : String) (o : Nat) (a : String) : OM Nat := askO n o "" (match (attrsOf g o).lookup a with | none => pure o | some _ => valueOf (attrsOf g o) a)
  let flag (n : String) (o : Nat) (f : String) : OM Bool := askO n o "" (match find g o with | some o => pure (o.flags.contains f) | none => attrErr)
  { W with
    repr := fun u => if u = 0 then pure (cs "None") else W.repr u
    -- `type` itself, where it is in an mro
    get := fun o n => if o = 1 then (if n = "__dict__" then pure 1000001 else if n = "__text_signature__" then pure 0 else attrErr) else W.get o n
    inN := fun d n => if d = 1000001 then pure (n = cs "__new__" ∨ n = cs "__init__") else W.inN d n
    skip := skip
    static := fun o n => tryX (say "static" o s!" {n}" n) fun e => match e with | .py "AttributeError" _ => some (pure 0) | _ => none
    unwrapB := fun o => orSelf "unwrapB" o "uwB"
    unwrapM := fun o => orSelf "unwrapM" o "uwM"
    unwrap0 := fun o => orSelf "unwrap0" o "uw0"
    isSig := classIs g (· = "signature")
    isPm := classIs g (· = "partialmethod")
    isPartial := classIs g (· = "partial")
    bound := fun o => say "bound" o "" "bd"
    partial_ := fun o p => say "partial" o s!" {p}" "pt"
    partialNone := fun o p => say "partialNone" o s!" {p}" "pt"
    fromFunction := fun o => say "fromfunction" o "" "ff"
    fromBuiltin := fun o => say "frombuiltin" o "" "ff"
    fromStr := fun o t => say "fromstr" o s!" {t}" "ff"
    ofObject := askO "ofobject" 0 "" (pure 10)
    params := fun o => askO "params" o "" (match find g o with | some o => pure o.items | none => attrErr)
    isVar := fun o => flag "kind" o "asyncGenerator"
    hasPlace := fun o => flag "args" o "generator"
    posOnly := fun o => say "posonly" o "" "po"
    withParams := fun o l => say "with" o s!" {l}" "po"
    objInit := 6
    objNew := 7 }
def sigHandler (fn : String) (j : Json) : Option (Except String Json) := do
  let some kind := (fn.splitOn ":").head? | none
  if kind ≠ "sig" then none else some do
    let g ← decL decOb (← field j "objs")
    let keys ← decL (fun j => do match (← j.getArr?).toList with | [a, b] => return (← a.getNat?, ← decL (·.getNat?) b) | _ => .error "pair") (← field j "keys")
    let W := QT g keys (← getBool j "skip")
    let follow ← getBool j "follow"
    let st ← decSt j
    let r := match fn.splitOn ":" with
      | [_, "builtin"] => fromBuiltin W 10 st
      | [_, "user", n] => userMethod W follow (10, n) st
      | _ => sigOf W follow 40 10 st
    match r.1 with
    | .error (.py "modelFuel" _) => return Json.mkObj [("ok", Json.mkObj [("r", "loop"), ("log", .arr #[])])]
    | _ => return Json.mkObj [("ok", run st (fun _ => r) fun (n : Nat) => n)]
def fmtHandler (fn : String) (j : Json) : Option (Except String Json) := do
  let some kind := (fn.splitOn ":").head? | none
  if kind ≠ "fmt" then none else some do
    let g ← decL decOb (← field j "objs")
    let I := IT g
    let txt : Nat → PStr := fun u => if u = 2010 then cs "typing" else if u = 2011 then cs "builtins" else fileOf u
    let W : A Tape.St Nat := { I with
      repr := fun u => askO "repr" u "" (pure (cs (((find g u).bind fun o => o.attrs.lookup "rep").elim s!"<{u}>" fun k => if k % 3 = 0 then "typing.List[typing.x.typing.y]" else if k % 3 = 1 then "xtyping.a typing.typing.b,.typing.c" else "é_typing.\u00a0typing.")))
      isTyping := fun u => pure (u = 2010)
      isBase := fun u b => pure (u = 2011 ∨ u = b)
      dotted := fun a b => pure (txt a ++ cs "." ++ txt b)
      str := fun u => askO "str" u "" (pure (cs s!"[{u}]"))
      word := fun c => c = 46 ∨ c = 95 ∨ UnicodeObj.unicodeIsAlnum [c] }
    let st ← decSt j
    let q ← getBool j "quote"
    let out : Txt Nat → Json := fun t => match t with | .obj o => .arr #["o", o] | .str s => .arr #["s", enc s]
    let r := match fn.splitOn ":" with
      | [_, "rel"] => run st (do (← relativeTo W 11) 10) out
      | _ => run st (formatannotation W (10, 2012, q)) out
    return Json.mkObj [("ok", r)]
partial def treeJson : Tree Nat → Json
  | .entry c b => .arr #[c, nums b]
  | .sub l => Json.mkObj [("l", .arr (l.map treeJson).toArray)]
def decTok (j : Json) : Except String Tok := do
  match (← j.getArr?).toList with
  | [k, t, r, c, e] => do
    let kind ← match ← k.getStr? with | "INDENT" => pure Tk.indent | "DEDENT" => pure .dedent | "COMMENT" => pure .comment | "NL" => pure .nl | "NEWLINE" => pure .newline | _ => pure .other
    return ⟨kind, ← dec t, ← r.getNat?, ← c.getNat?, ← e.getNat?⟩
  | _ => .error "tok"
def allCls : List Cls := [.module, .type, .method, .member, .getset, .function, .asyncGen, .generator, .coroutine, .traceback, .frame, .code, .builtin, .methodWrapper]
def objHandler (fn : String) (j : Json) : Option (Except String Json) := do
  let some gr := (match (do let l ← decL decOb (← field j "objs"); return l : Except String _) with | .ok g => some g | .error _ => none) | none
  let W := IT gr
  let b : Bool → Json := fun b => b
  let n : Nat → Json := fun (n : Nat) => n
  let d : Option Nat → Json := fun o => match o with | none => "{}" | some v => v
  let go {α : Type} (m : OM α) (f : α → Json) : Option (Except String Json) := some do return Json.mkObj [("ok", run (← decSt j) m f)]
  let rec_ (inner : Bool) (u : Nat) : OM (Nat × Nat) := do
    Tape.ask "info" u "" ()
    if inner then do let f ← getU gr u "tb_frame"; pure (f, u) else pure (u, u)
  let recs : List (Nat × Nat) → Json := fun l => .arr (l.map fun x => nums [x.1, x.2]).toArray
  match fn.splitOn ":" with
  | ["isA", c] => match allCls.find? (clsText · = c) with | some c => go (isA W c 10) b | none => none
  | ["package"] => go (isPackage W 10) b
  | ["methoddescr"] => go (isMethodDescr W 10) b
  | ["datadescr"] => go (isDataDescr W 10) b
  | ["routine"] => go (isRoutine W 10) b
  | ["awaitable"] => go (isAwaitable W 10) b
  | ["sigbuiltin"] => go (sigIsBuiltin W 10) b
  | ["functionlike"] => go (sigIsFunctionlike W 10) b
  | ["codeflag", f] => go (hasCodeFlag W 99 (10, if f = "generator" then .generator else if f = "coroutine" then .coroutine else .iterableCoroutine)) b
  | ["genfunction"] => go (isGenFunction W 99 10) b
  | ["asyncgenfunction"] => go (isAsyncGenFunction W 99 10) b
  | ["mark"] => go (hasMark W 99 10) b
  | ["corofunction"] => go (isCoroFunction W 99 10) b
  | ["markcoro"] => go (markCoro W 10) n
  | ["abstract"] => go (isAbstract W 10) b
  | ["attr", a] => go (attr W a 10) n
  | ["genlocals"] => go (genLocals W .generator " is not a Python generator" "gi_frame" 10) d
  | ["agenlocals"] => go (genLocals W .asyncGen " is not a Python async generator" "ag_frame" 10) d
  | ["corolocals"] => go (coroLocals W 10) d
  | ["descrget"] => go (descrGet W (10, 11)) n
  | ["unwrap"] => go (unwrap W 7 (10, none)) n
  | ["unwrapstop"] => go (unwrap W 7 (10, some 11)) n
  | ["outer"] => go (frames W (rec_ false) "f_back" 99 10) recs
  | ["inner"] => go (frames W (rec_ true) "tb_next" 99 10) recs
  | ["stack"] => go (stack W (frames W (rec_ false) "f_back" 99)) recs
  | ["trace"] => go (trace { W with exception := do note "exception"; pure (if gr.length = 1 then 0 else 10) } (frames W (rec_ true) "tb_next" 99)) recs
  | _ => none

/-! ### Typed cases -/

def optInt (j : Json) : Except String (Option Int) := match j with | .null => return none | j => return some (← j.getInt?)
def decPos (j : Json) : Except String Pos := do match ← decL optInt j with | [a, b, c, d] => return (a, b, c, d) | _ => .error "pos"
def encI (o : Option Int) : Json := match o with | none => .null | some n => n
def encPos (p : Pos) : Json := .arr #[encI p.1, encI p.2.1, encI p.2.2.1, encI p.2.2.2]
/-- 1 is a traceback, 2 its frame or the frame, 3 the code. -/
def FT (isTb isFrame : Bool) (lasti : Int) (tbLine fLine : Option Int) (ps : List Pos) (src : List PStr) (bad : String) : FQ Tape.St Nat where
  isTb o := pure (isTb ∧ o = 1)
  isFrame _ := pure isFrame
  tbFrame o := Tape.ask "tb_frame" o "" 2
  tbLasti o := Tape.ask "tb_lasti" o "" lasti
  tbLineno o := Tape.ask "tb_lineno" o "" tbLine
  fLineno o := Tape.ask "f_lineno" o "" fLine
  fLasti o := Tape.ask "f_lasti" o "" lasti
  fCode o := Tape.ask "f_code" o "" 3
  coName o := Tape.ask "co_name" o "" (cs "g")
  coPositions o := Tape.ask "co_positions" o "" ps
  repr o := Tape.ask "repr" o "" (cs s!"<{o}>")
  fileOf o := Tape.ask "file" o "" (cs "F")
  source o := do Tape.ask "source" o "" (); if bad = "os" then err "OSError" [] else if bad = "own" then raise (.user 5) else pure src
  isOSError e := match e with | .py "OSError" _ => true | _ => false
def exc1 : Except (Exc Nat) Unit → Json | .ok _ => .null | .error e => encExc e
/-- One class or object of the graph: its type, its mro, its dict, and that of the instance. -/
structure Nd where
  id : Nat
  ty : Nat
  mro : List Nat
  dict : List (PStr × Nat)
  inst : InstD Nat
def decNd (j : Json) : Except String Nd := do
  let inst ← match ← field j "inst" with | .null => pure InstD.none | .str s => pure (InstD.other (cs s)) | .obj _ => do pure (InstD.fail (.py "TypeError" (← dec (← field (← field j "inst") "fail")))) | l => do let l ← decKw l; pure (InstD.dict fun n => l.lookup n)
  return ⟨← getNat j "id", ← getNat j "ty", ← decL (·.getNat?) (← field j "mro"), ← decKw (← field j "dict"), inst⟩
def statOf (g : List Nd) (own mem : List (List Nat)) : Stat Nat where
  typeOf o := match g.find? (·.id = o) with | some n => n.ty | none => 0
  mro o := match g.find? (·.id = o) with | some n => n.mro | none => []
  dict o a := match g.find? (·.id = o) with | some n => n.dict.lookup a | none => none
  inst o := match g.find? (·.id = o) with | some n => n.inst | none => .none
  type_ := 0
  own c d := [c, d] ∈ own
  isMember d := [d] ∈ mem
def typedHandler (fn : String) (j : Json) : Option (Except String Json) :=
  let ok (m : Except String Json) : Option (Except String Json) := some do return Json.mkObj [("ok", ← m)]
  let strs (k : String) : Except String (List PStr) := do decL dec (← field j k)
  match fn with
  | "frameinfo" => ok do
    let Q := FT (← getBool j "tb") (← getBool j "frame") (← (← field j "lasti").getInt?) (← optInt (← field j "tbline")) (← optInt (← field j "fline")) (← decL decPos (← field j "ps")) (← strs "src") (← getStr j "bad")
    return run (← decSt j) (frameInfo Q (if ← getBool j "tb" then 1 else 2, ← (← field j "ctx").getInt?)) fun r => .arr #[enc r.filename, encI r.lineno, enc r.function, match r.context with | none => .null | some l => encStrs l, encI r.index, encPos r.positions]
  | "getargs" => ok do
    return encR (fun g : Got => .arr #[encStrs g.1, encOS g.2.1, encOS g.2.2]) (getArgs ⟨← strs "names", ← getNat j "n", ← getNat j "m", ← getBool j "va", ← getBool j "vk"⟩ : Except (Exc Nat) Got)
  | "missing" => ok do return exc1 (missingArgs (cs "f") (← strs "names") (← getBool j "pos") (← strs "have"))
  | "toomany" => ok do return exc1 (tooManyArgs ⟨cs "f", ← getNat j "n", ← strs "kwo", ← getBool j "va", ← getNat j "d", ← getNat j "given", ← strs "have"⟩)
  | "getblock" => ok do
    let e : End := match ← getStr j "end" with | "done" => .done | "indentation" => .indentation | "unmatched" => .unmatched | m => .other (cs m)
    match getblock (← strs "s") (← decL decTok (← field j "toks")) e with
      | .ok l => return encStrs l
      | .error m => return Json.mkObj [("exc", "passes"), ("msg", enc m)]
  | "tree" => ok do
    let keys ← decL (decL dec) (← field j "keys"); let bases ← decL (decL (·.getNat?)) (← field j "bases")
    let W : Cl Nat := ⟨fun c => keys.getD c [], fun c => bases.getD c []⟩
    match getclasstree W 30 (← decL (·.getNat?) (← field j "classes")) (← getBool j "unique") with
    | some l => return .arr (l.map treeJson).toArray
    | none => return "fuel"
  | "closure" => ok do
    let pairs := fun n => do decL (fun j => do match (← j.getArr?).toList with | [a, b] => return ((← dec a), (← b.getNat?)) | _ => .error "pair") (← field j n)
    let ops ← decL (fun j => do match (← j.getArr?).toList with | [a, b] => let o ← a.getNat?; return (if o = 0 then Op.attr else if o = 1 then .glob else .other, ← dec b) | _ => .error "pair") (← field j "code")
    let cl ← (← field j "cells").getArr?
    let cl := cl.toList.map fun j => j.getNat?.toOption
    let free ← decL dec (← field j "free")
    let ns ← pairs "ns"
    let f : Clo Nat := ⟨free, if free = [] then none else some cl, ops, ← pairs "globals"⟩
    let enc2 := fun (l : List (PStr × Nat)) => Json.arr ((byName l).map fun x => Json.arr #[enc x.1, x.2]).toArray
    match closureOf (← pairs "std") (fun _ => ns) f with
    | .ok c => return .arr #[enc2 c.nonlocals, enc2 c.globals, enc2 c.builtins, encStrs ((byName (c.unbound.map fun n => (n, 0))).map (·.1))]
    | .error (.py e m) => return .arr #[e, enc m]
    | .error _ => return "user"
  | "argvalues" => ok do
    let names ← decL (·.getNat?) (← field j "names")
    let I := IT []
    let locals ← decL (·.getNat?) (← field j "locals")
    let say (n : String) (o : Nat) (p : String) : OM PStr := Tape.ask n o "" (cs s!"{p}{o}")
    let f : FA Tape.St Nat := ⟨fun n => say "arg" n "a", fun n => say "varargs" n "*", fun n => say "varkw" n "**", fun n => say "value" n "=", fun n => do let _ ← Tape.ask "item" n "" (); if n ∈ locals then pure (n + 50) else err "KeyError" []⟩
    return run (← decSt j) (formatargvalues { I with truth := fun u => pure (u ≠ 0), isTyping := fun _ => pure false, isBase := fun _ _ => pure false, dotted := fun _ _ => pure [], str := fun _ => pure [], word := fun _ => false } f (names, ← getNat j "va", ← getNat j "vk")) enc
  | "cleandoc" => ok do return enc (cleandoc (← dec (← field j "s")))
  | "indentsize" => ok do return (indentsize (fun c => UnicodeObj.unicodeIsSpace [c]) (← dec (← field j "s")) : Nat)
  | "modname" => ok do return encOS (getmodulename (← strs "sufs") (← dec (← field j "s")))
  | "static" => ok do
    let E := statOf (← decL decNd (← field j "nodes")) (← decL (decL (·.getNat?)) (← field j "own")) (← decL (decL (·.getNat?)) (← field j "mem"))
    let o ← getNat j "o"; let a ← dec (← field j "a")
    let on : Option Nat → Json := encO
    return .arr #[encR (fun (n : Nat) => (n : Json)) (getattrStatic E o a (← optNat (← field j "d"))), on (checkClass E (← getNat j "c") a), on (shadowed E (← getNat j "c")), if ← getBool j "chk" then encR on (checkInstance E o a) else .null]
  | "derive" => ok do
    let ps ← decPs j "ps"
    let ret ← optNat (← field j "ret")
    let args ← decL (·.getNat?) (← field j "args")
    let kw ← decKw (← field j "kw")
    let encS (r : Except (Exc Nat) (Sig Nat)) : Json := encR (fun s => .arr #[.arr (s.params.map fun p => encSlots p.slots).toArray, encO s.ret]) r
    let f := fromFunction (funOf ps ret []) false
    let g := fullOf ⟨ps, ret⟩
    return .arr #[encS f, encS (fromFunction (funOf ps ret [cs "zz"]) true),
      .arr #[encStrs g.args, encOS g.varargs, encOS g.varkw, nums g.defaults, encStrs g.kwonly, encKw g.kwdefaults, encKw g.anns],
      encS (boundMethod ⟨ps, ret⟩), encS (getPartial 9 (cs "P") ⟨ps, ret⟩ args kw []), encS (getPartial 9 (cs "P") ⟨ps, ret⟩ args kw [11])]
  | "callargs" => ok do
    let on : Option PStr → Option PStr := id
    let oj (k : String) : Except String (Option PStr) := do match ← field j k with | .null => return none | v => return some (← dec v)
    let s : Spec Nat := { args := ← strs "a", varargs := on (← oj "va"), varkw := ← oj "vk", defaults := ← decL (·.getNat?) (← field j "d"), kwonly := ← strs "kwo", kwdefaults := ← decKw (← field j "kwd") }
    return encR encArgs (callArgs (cs "f") s (← decL (·.getNat?) (← field j "args")) (← decKw (← field j "kw")))
  | _ => none
end PyLean.CoreLibs.InspectMod

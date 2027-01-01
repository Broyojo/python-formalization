import PyLean.DiffCore
import PyLean.CoreLibs.Ilz.Small

/-! Difftest of Ilz, difftest/corelibs_ilz.py: with calls that do what the case says, and with the world of Ilz/Small.lean -/

namespace PyLean.CoreLibs.Ilz.Diff
open Lean PyLean PyLean.Diff
open PyLean.CoreLibs.Flp (T cs)
def nats (j : Json) : Except String (List Nat) := do (← j.getArr?).toList.mapM fun x => x.getNat?
def arr (j : Json) (k : String) : Except String (List Json) := do pure (← (← j.getObjVal? k).getArr?).toList

/-- A str with its characters, a tuple, or another object with a label -/
inductive O | str (t : List Nat) | tup (l : List (List Nat ⊕ String)) | obj (l : String)
  deriving DecidableEq
def O.label : O → String
  | .str t => s!"s{t}"
  | .tup l => "(" ++ " ".intercalate (l.map fun x => match x with | .inl t => s!"s{t}" | .inr t => t) ++ ")"
  | .obj l => l
abbrev TD := St O (Array String)
/-- What the case says: the calls that fail (name, which one, exception), the answers of the calls with an object, in order (`none` for NULL without an exception), the numbers, in order, and what a call changes: one of the fields. The calls without a note fail by their arguments. -/
structure Told where
  fails : List (String × Nat × O)
  objs : List (String × List (Option O))
  nums : List (String × List Int)
  sets : List (String × Nat × String × Option O)
  findFails : List (Nat × Option O)
  subFails : List (Nat × Nat × O)
def count (s : TD) (name : String) : Nat := (s.out.filter fun (x : String) => x.startsWith (name ++ "(")).size
def pend (s : TD) : String := match s.exc with | some e => s!" with {e.label}" | none => ""
def Told.note (t : Told) (name : String) (args : List String) (s : TD) : Nat × TD :=
  let n := count s name
  let s : TD := { s with out := s.out.push (s!"{name}({", ".intercalate args})" ++ pend s) }
  (n, t.sets.foldl (fun (s : TD) x => if x.1 == name && x.2.1 == n then (match x.2.2 with | ("lazy", v) => { s with lazyModules := v } | ("pending", v) => { s with pending := v } | (_, v) => { s with filter := v }) else s) s)
def Told.call (t : Told) (name : String) (args : List String) (s : TD) (own : Option O := none) : Option O × TD :=
  let (n, s) := t.note name args s
  match t.fails.find? fun f => f.1 == name && f.2.1 == n with
  | some (_, _, e) => (none, { s with exc := some e })
  | none => match own with
    | some o => (some o, s)
    | none => match t.objs.find? fun x => x.1 == name with
      | some (_, l) => (l.getD (n % (max l.length 1)) none, s)
      | none => (some (.obj s!"{name}{n}"), s)
def Told.num (t : Told) (name : String) (args : List String) (s : TD) : Int × TD :=
  let (n, s) := t.note name args s
  match t.fails.find? fun f => f.1 == name && f.2.1 == n with
  | some (_, _, e) => (-1, { s with exc := some e })
  | none => match t.nums.find? fun x => x.1 == name with
    | some (_, l) => (l.getD (n % (max l.length 1)) 0, s)
    | none => (0, s)
def Told.get (t : Told) (name : String) (args : List String) (s : TD) : Got O × TD :=
  let n := count s name
  let bad := t.fails.any fun f => f.1 == name && f.2.1 == n
  match t.call name args s with
  | (some o, s) => (.found o, s)
  | (none, s) => (if bad then .bad else .missing, s)
def obj (x : Json) : Except String (Option O) := match x with
  | .null => pure none
  | .str s => pure (some (.obj s))
  | .arr _ => do pure (some (.str (← nats x)))
  | x => do pure (some (.tup (← (← arr x "t").mapM fun y => match y with | .str s => pure (.inr s) | y => .inl <$> nats y)))
def text : O → List Nat | .str t => t | _ => []
def told (fn : String) (j : Json) : Except String Json := do
  let ob (k : String) := do obj (← j.getObjVal? k)
  let need (k : String) := do match ← ob k with | some o => pure o | none => throw k
  let needs (x : Json) := do match ← obj x with | some o => pure o | none => throw "null"
  let fails ← (← arr j "fails").mapM fun x => do let a ← x.getArr?; pure (← a[0]!.getStr?, ← a[1]!.getNat?, ← needs a[2]!)
  let objs ← (← arr j "objs").mapM fun x => do let a ← x.getArr?; pure (← a[0]!.getStr?, ← (← a[1]!.getArr?).toList.mapM obj)
  let nums ← (← arr j "nums").mapM fun x => do let a ← x.getArr?; pure (← a[0]!.getStr?, ← (← a[1]!.getArr?).toList.mapM fun x => x.getInt?)
  let sets ← (← arr j "sets").mapM fun x => do let a ← x.getArr?; pure (← a[0]!.getStr?, ← a[1]!.getNat?, ← a[2]!.getStr?, ← obj a[3]!)
  let ff ← (← arr j "findFails").mapM fun x => do let a ← x.getArr?; pure (← a[0]!.getNat?, ← obj a[1]!)
  let sf ← (← arr j "subFails").mapM fun x => do let a ← x.getArr?; pure (← a[0]!.getNat?, ← a[1]!.getNat?, ← needs a[2]!)
  let t : Told := ⟨fails, objs, nums, sets, ff, sf⟩
  let fr ← j.getObjVal? "frame"
  let st := String.ofList
  let starts (o : O) (l : List String) : Bool := l.any fun p => o.label.startsWith p
  let inline ← (← arr j "inline").mapM fun x => do let a ← x.getArr?; let v ← obj a[2]!; pure (← a[0]!.getStr?, if (← a[1]!.getInt?) = 0 then none else some v)
  let active ← (← arr j "active").mapM fun x => x.getStr?
  let absn ← ob "abs"
  let globals ← match fr with | .null => pure none | x => obj (← x.getArr?)[0]!
  let locals ← match fr with | .null => pure none | x => obj (← x.getArr?)[1]!
  let cls (c : Cls) : String := match c with | .valueError => "ValueError" | .typeError => "TypeError" | .syntaxError => "SyntaxError"
  let W : World O (Array String) := {
    nothing := .obj "None", no := .obj "False", id := fun t => .str (t.map Char.toNat)
    call := fun c s => match c with
      | .lookup n => t.call "lookup" [n.label] s
      | .getModule n => t.call "getmodule" [n.label] s
      | .findWith a b c => t.call "findwith" [a.label, b.label, c.label] s
      | .loadChild a b => t.call "loadchild" [a.label, b.label] s
      | .newDict => t.call "newdict" [] s
      | .join a b => t.call "join" [a.label, b.label] s (some (.str (text a ++ 46 :: text b)))
      | .pack a => t.call "pack" [a.label] s (some (.tup [.inl (text a)]))
      | .absName n g l => t.call "absname" [n.label, g.label, toString l] s absn
      | .vector f l => t.call "vector" ((f :: l).map O.label) s
      | .importLevel n g l f i => t.call "importlevel" [n.label, g.label, (l.map O.label).getD "NULL", f.label, toString i] s
      | .newLazy f b n l => t.call "newlazy" [if f = .obj "frame" then "1" else "0", b.label, n.label, l.label] s
    num := fun c s => match c with
      | .setAdd a b => t.num "setadd" [a.label, b.label] s
      | .setItem a b c => t.num "setitem" [a.label, b.label, c.label] s
      | .setDefault a b c => t.num "setdefault" [a.label, b.label, c.label] s
      | .contains a b => t.num "contains" [a.label, b.label] s
      | .pop a b => t.num "pop" [a.label, b.label] s
      | .delItemIf a b test x => t.num "delitemif" [a.label, b.label, toString (test x x), toString (test (.obj "NULL") x), x.label] s
      | .isInitializing a => t.num "isinitializing" [a.label] s
      | .isTrue a => t.num "istrue" [a.label] s
      | .discardLazy a => t.num "discard" [a.label] s
    get := fun c s => match c with
      | .item a b => t.get "item" [a.label, b.label] s
      | .attr a b => t.get "attr" [a.label, b.label] s
    eff := fun c s => match c with
      | .error c x => let e := cls c ++ ": " ++ st x; { (t.num "error" [e] s).2 with exc := some (.obj e) }
      | .format c x o => let e := cls c ++ ": " ++ st x; { (t.num "format" [e, o.label] s).2 with exc := some (.obj e) }
      | .formatText c x n => let e := cls c ++ ": " ++ st x; { (t.num "format" [e, st n] s).2 with exc := some (.obj e) }
      | .trim => (t.num "trim" [] s).2
    isStr := fun o => match o with | .str _ => true | _ => false
    text := text
    items := fun o => match o with | .tup l => some (l.map fun x => match x with | .inl t => .str t | .inr t => .obj t) | _ => none
    typeName := fun o => if o = .obj "None" then cs "NoneType" else (o.label.takeWhile (· != '#')).toString.toList
    dict := fun o => .obj s!"dict({o.label})"
    isModule := fun o _ => starts o ["mod", "sub"]
    isExactModule := fun o _ => starts o ["mod"]
    size := fun o _ => if starts o ["empty"] then 0 else 1
    isActive := fun o _ => active.contains o.label
    inlineValues := fun o _ => starts o ["spec"]
    inlineAttr := fun o _ _ => (inline.find? fun x => x.1 == o.label).bind (·.2)
    isException := fun o => !starts o ["KeyboardInterrupt"]
    frame := fun _ => match fr with | .null => none | _ => some (.obj "frame")
    globalsOf := fun _ _ => globals
    localsOf := fun _ _ => locals
    findFails := fun _ n _ => (t.findFails.find? fun x => x.1 == n).map (·.2)
    sub := fun o a b _ => match t.subFails.find? fun x => x.1 == a && x.2.1 == b with | some x => .error x.2.2 | none => .ok (.str (((text o).take b).drop a)) }
  let s : TD := { exc := ← ob "pending", lazyModules := ← ob "lazyModules", pending := ← ob "table", filter := ← ob "filter", out := #[] }
  let lab (o : Option O) := (o.map O.label).getD "NULL"
  let done (r : String) (s : TD) : Json := Json.mkObj [("ok", .arr (([r, (s.exc.map O.label).getD "-", s!"{lab s.lazyModules} {lab s.pending} {lab s.filter}"] ++ s.out.toList).toArray.map .str))]
  let n ← (← j.getObjVal? "n").getInt?
  match fn with
  | "add" => let r := add_ W (n != 0) (← need "a") s; return done s!"{r.1} {match r.2.1 with | none => "-" | some o => lab o}" r.2.2
  | "ensure" => let r := ensure_ W (← need "a") (← need "b") s; return done (lab r.1) r.2
  | "register" => let r := register_ W (← need "a") (← need "b") s; return done s!"{r.1}" r.2
  | "from" => let r := registerFrom_ W (← ob "a") (← need "b") (← need "c") s; return done s!"{r.1}" r.2
  | "clear" => let r := clear_ W (← need "a") n s; return done s!"{r.1}" r.2
  | "try" => let r := tryLoad_ W (← need "a") (← need "b") n s; return done s!"{lab r.1} {r.2.1}" r.2.2
  | "lazy" => let r := lazyImport_ W (← need "a") (← need "b") (← need "c") (← ob "d") (← ob "e") n s; return done (lab r.1) r.2
  | "set" => let r := setAttributes_ W (← need "a") (← need "b") (← need "c") s; return done (lab r.1) r.2
  | _ => throw "?"

open Small in
def small (x : Json) : Except String Obj := do
  let a ← x.getArr?
  let n := do a[1]!.getNat?
  match ← a[0]!.getStr? with
  | "none" => pure .none | "no" => pure .no | "yes" => pure .yes
  | "str" => .str <$> nats a[1]!
  | "dict" => .dict <$> n | "mod" => .mod <$> n | "sub" => .submod <$> n
  | "other" => pure (.other (← n) (← nats a[2]!))
  | "spec" => match a[1]! with | .null => pure (.spec none) | b => (.spec ∘ some) <$> b.getBool?
  | "tuple" => .tuple <$> (← a[1]!.getArr?).toList.mapM fun y => do let b ← y.getArr?; if (← b[0]!.getStr?) == "str" then .inl <$> nats b[1]! else .inr <$> nats b[1]!
  | "lazy" => pure (.lazy false (← nats a[1]!) (← (← a[2]!.getArr?).toList.mapM nats))
  | "err" => pure (.err (← nats a[1]!) (← nats a[2]!))
  | _ => throw "obj"
def str (l : List Nat) : String := String.ofList (l.map Char.ofNat)
open Small in
def see : Obj → String
  | .none => "None" | .no => "False" | .yes => "True" | .set => "set" | .str t => s!"s{t}" | .dict n => s!"dict {n}" | .mod n => s!"mod {n}" | .submod n => s!"mod {n}"
  | .other n _ => s!"other {n}" | .spec _ => "spec" | .frame _ => "frame"
  | .tuple l => "(" ++ " ".intercalate (l.map fun x => match x with | .inl t => s!"s{t}" | .inr t => str t) ++ ")"
  | .lazy _ n f => s!"lazy s{n} {f.map fun x => s!"s{x}"}"
  | .err c t => if c = nm (cs "ModuleNotFoundError") then str c else str c ++ ": " ++ str t
open Small in
/-- The functions in the world of Ilz/Small.lean -/
def real (fn : String) (j : Json) : Except String Json := do
  let dict (x : Json) : Except String Dict := do (← x.getArr?).toList.mapM fun y => do let b ← y.getArr?; pure (← nats b[0]!, ← small b[1]!)
  let heap ← (← arr j "heap").mapM fun x => do let a ← x.getArr?; pure (← a[0]!.getNat?, ← dict a[1]!)
  let ob (k : String) := do match ← j.getObjVal? k with | .null => pure none | x => some <$> small x
  let need (k : String) := do match ← ob k with | some o => pure o | none => throw k
  let filter ← ob "filter"
  let s : StD := ⟨none, some .set, some (.dict 0), filter.map fun _ => .other 0 [], ⟨fun n => ((heap.find? fun x => x.1 == n).map (·.2)).getD [], ← (← j.getObjVal? "next").getNat?, ← dict (← j.getObjVal? "modules"),
    ← (← arr j "lazySet").mapM nats, ← dict (← j.getObjVal? "finds"), some (← (← j.getObjVal? "top").getBool?), filter.getD .none, .inl (← nats (← j.getObjVal? "abs")), []⟩⟩
  let n ← (← j.getObjVal? "n").getInt?
  let r : Option Obj × StD ← match fn with
    | "rlazy" => pure (lazyImport_ Small.D (← need "a") .none (.dict 1) none (← ob "b") n s)
    | "rset" => pure (setAttributes_ Small.D .none .none (← need "a") s)
    | "rclear" => pure (let r := clear_ Small.D (← need "a") 1 s; (some .none, r.2))
    | "rtry" => pure (let r := tryLoad_ Small.D (← need "a") (← need "b") 0 s; (r.1, r.2.2))
    | _ => throw "?"
  let u := r.2
  let log := u.out.log.map fun l => s!"filter {" ".intercalate (l.map see)}"
  let head := [(r.1.map see).getD "NULL", (u.exc.map see).getD "-"]
  if r.1 = some (.other 1 []) then return Json.mkObj [("ok", .arr (("imported" :: (log.take 1)).toArray.map .str))]
  let names ← (← arr j "names").mapM nats
  let parents := names.filterMap fun p => (look (u.out.heap 0) p).map fun d => (p, d)
  let table := parents.flatMap fun (p, d) => s!"parent s{p}" :: names.filterMap fun c => (look (u.out.heap (num d)) c).map fun v => s!"pending s{p} s{c} {see v}"
  let mods := names.filterMap fun n => (look u.out.modules n).map fun v => s!"module s{n} {see v}"
  let bound := heap.flatMap fun (n, _) => if n < 100 then [] else names.filterMap fun c => (look (u.out.heap n) c).map fun v => s!"bound {n} s{c} {see v}"
  let set := names.filterMap fun n => if n ∈ u.out.lazySet then some s!"lazy s{n}" else none
  return Json.mkObj [("ok", .arr ((head ++ log ++ table ++ mods ++ bound ++ set).toArray.map .str))]
def handler : Handler := fun fn j => if fn.startsWith "r" && fn != "register" then some (real fn j) else some (told fn j)
end PyLean.CoreLibs.Ilz.Diff

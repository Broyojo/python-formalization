import PyLean.DiffCore
import PyLean.TextLibs.EtC.Module

/-! The difftest of `Module.lean` and of the memory that `feed` reads (`etcm.*`, difftest/textlibs_etree_c_mod.py) -/

namespace PyLean.TextLibs.EtC.More
open PyLean Lean

def nat (j : Json) : Nat := j.getNat?.toOption.getD 0
def arr (j : Json) : List Json := match j with | .arr a => a.toList | _ => []
def get (j : Json) (k : String) : Json := (j.getObjVal? k).toOption.getD .null
def str (j : Json) : String := j.getStr?.toOption.getD ""

/-! ### `feed` over a memory that the handlers change -/
instance {ω α : Type} : Inhabited (M ω α) := ⟨err fuelOut⟩
deriving instance Inhabited for S
deriving instance Inhabited for IO
deriving instance Inhabited for BIO
deriving instance Inhabited for XIO
deriving instance Inhabited for PW
deriving instance Inhabited for PIO
/-- The memory; what expat has of a token that is not complete; the calls that were made, the writes that belong to them, and the call that raises -/
structure Big where
  mem : List Nat := []
  rest : List Nat := []
  log : Array String := #[]
  calls : Nat := 0
  writes : List (Nat × Nat × List Nat) := []
  raises : Option Nat := none
  mutable : Bool := false
  own : Bool := false
  deriving Inhabited
def name (l : List Nat) : String := String.ofList (l.map Char.ofNat)
/-- One call of a method of the target -/
def event (t : String) (b : Big) (e : Option Exc) : Big × Option Exc := match e with
  | some e => (b, some e)
  | none =>
    let mem := if b.mutable then (b.writes.filter (·.1 == b.calls)).foldl (fun m (_, at_, l) => m.take at_ ++ l ++ m.drop (at_ + l.length)) b.mem else b.mem
    ({ b with mem := mem, log := b.log.push t, calls := b.calls + 1 }, if b.raises = some b.calls then some (.user b.calls) else none)
/-- A small expat: `<x>`, `</x>`, `<x/>`, and text -/
partial def tokens (b : Big) (l : List Nat) (e : Option Exc) : Big × Option Exc := match l.dropWhile (· ≠ 60) with
  | [] => ({ b with rest := [] }, e)
  | t => if !t.contains 62 then ({ b with rest := t }, e) else
    let k := t.takeWhile (· ≠ 62)
    let (b, e) := if k.getD 1 0 = 47 then event ("/" ++ name (k.drop 2)) b e
      else if k.getLast? = some 47 then
        let n := name ((k.drop 1).dropLast)
        let (b, e) := event n b e
        event ("/" ++ n) b e
      else event (name (k.drop 1)) b e
    tokens b (t.drop (k.length + 1)) e
def bigIO (isStr : Bool) : PIO Big := { (default : PIO Big) with
  isStr := fun _ => isStr
  utf8 := fun _ s => (.ok s.w.w.mem, s)
  tell := fun _ _ s => s
  buffer := fun _ s => (.ok s.w.w.mem.length, s)
  memory := fun _ s => s.w.w.mem
  release := fun _ s => if s.w.w.own then { s with w := { s.w with w := { s.w.w with log := s.w.w.log.push "release" } } } else s
  parse := fun _ data _ s =>
    let (b, e) := tokens s.w.w (s.w.w.rest ++ data) none
    let s := { s with w := { s.w with w := b } }
    match e with | some e => (.error e, s) | none => (.ok true, s) }
def runBig (j : Json) : Json :=
  let doc := (arr (get j "doc")).flatMap fun
    | .str t => t.toList.map Char.toNat
    | n => List.replicate (nat n) 32
  let kind := str (get j "kind")
  let b : Big := { mem := doc, writes := (arr (get j "writes")).map fun w => (nat (w.getArrVal? 0 |>.toOption.getD .null), nat (w.getArrVal? 1 |>.toOption.getD .null), (str (w.getArrVal? 2 |>.toOption.getD .null)).toList.map Char.toNat)
                   raises := (get j "raises").getNat?.toOption, mutable := kind ≠ "bytes" ∧ kind ≠ "str", own := kind = "own" }
  let s : SP Big := { (default : SP Big) with w := ⟨fun _ => some { noXP with parser := some 1, target := some 2 }, b⟩ }
  match parserFeed (bigIO (kind = "str")) 1 3 s with
  | (.ok _, s) => .arr #["ok", toJson s.w.w.log]
  | (.error (.user n), s) => .arr #[toJson n, toJson s.w.w.log]
  | (.error _, s) => .arr #["?", toJson s.w.w.log]

/-! ### `module_exec` -/
abbrev Dict := List (String × Obj)
def putD (d : Dict) (k : String) (v : Obj) : Dict := if d.any (·.1 == k) then d.map fun p => if p.1 == k then (k, v) else p else d ++ [(k, v)]
def notFound (n : String) : Exc := .py (.named "ModuleNotFoundError" s!"import of {n} halted; None in sys.modules")
instance : Inhabited (MW Dict) := ⟨⟨fun _ => none, fun _ => 0, 1, []⟩⟩
def execIO (j : Json) : GIO Dict :=
  let look (kind n attr : String) (x : Obj) : M (MW Dict) Obj := match kind with
    | "none" => err (notFound n)
    | "noattr" => err (.py (.named "AttributeError" s!"module '{n}' has no attribute '{attr}'"))
    | "raise" => err (.user 7)
    | _ => pure x
  let c := get j "capi"
  let v := (arr (get c "version")).map nat
  { theDef := 50, mro := fun _ => [], isHeap := fun _ => true, moduleOf := fun _ => some 5
    newType := fun _ n s b => if b.isSome || n != s.name then err fuelOut else pure (match s with | .elementIter => 11 | .treeBuilder => 12 | .element => 13 | .xmlParser => 14)
    importAttr := fun n a => look (str (get j n)) n a (if n = "copy" then 21 else 23)
    importModule := fun n => look (str (get j "path")) n "" 22
    pointer := fun _ _ => match str (get j "pyexpat") with
      | "int" => err (.py (.valueError "PyCapsule_GetPointer called with invalid PyCapsule object"))
      | "name" => err (.py (.valueError "PyCapsule_GetPointer called with incorrect name"))
      | _ => pure ⟨(str (get c "magic")).toList.map Char.toNat, nat (get c "size"), (v.getD 0 0, v.getD 1 0, v.getD 2 0)⟩
    intern := fun _ => pure 30
    exc := fun n => if n = "SyntaxError" then 40 else 41
    newException := fun n b d => if n = "xml.etree.ElementTree.ParseError" ∧ b = some 40 ∧ d = none then pure 24 else pure 25
    ready := fun _ => pure ()
    typeName := fun x => if x = 11 then "_element_iterator" else if x = 12 then "TreeBuilder" else if x = 13 then "Element" else "XMLParser"
    setItem := fun _ n x s => (.ok (), { s with w := { s.w with w := putD s.w.w n x } })
    sizeofCapi := nat (get j "sizeof")
    version := (2, 9, 0) }
def excJ : Exc → Json
  | .py e => .arr #[toJson e.className, toJson e.message]
  | .user n => .arr #["Boom", toJson (toString n)]
def runExec (j : Json) : Json :=
  let E := execIO j
  match pyInit E { (default : S (MW Dict)) with w := ⟨fun _ => none, fun _ => 0, 1, []⟩ } with
  | (.error _, _) => .null
  | (.ok (d, x), s) =>
    -- the import makes the module and runs the slot
    let s := { s with w := { s.w with mods := fun y => if y = 5 then some ⟨d, some newState⟩ else none, w := x.methods.map fun n => (n, 1) } }
    let (r, s) := x.slots.foldl (fun (r, s) f => match r, f with | .ok _, .exec f => f 5 s | r, _ => (r, s)) ((.ok (), s) : Except Exc Unit × SM Dict)
    let e := match r with | .ok _ => Json.null | .error e => excJ e
    let st := mst s 5
    .arr #[toJson x.name, e, toJson (s.w.w.map (·.1)), if r.isOk then .arr #[toJson (st.deepcopy == some 21), toJson (st.elementPath == some 22), toJson (st.parseError == some 24 && st.parseError == s.w.w.lookup "ParseError"), true, true] else .null,
      toJson [st.parseError.isSome, st.deepcopy.isSome, st.elementPath.isSome, st.commentFactory.isSome, st.piFactory.isSome, st.sText.isSome, st.sTail.isSome, st.sAppend.isSome, st.sFind.isSome, st.sFindtext.isSome, st.sFindall.isSome, st.sIterfind.isSome, st.sDoctype.isSome,
        st.element.isSome, st.elementIter.isSome, st.treeBuilder.isSome, st.xmlParser.isSome, st.capsule.isSome, st.capi.isSome]]

/-! ### The states of several modules. The module `i` is `100 + i`, its Element and its TreeBuilder are `200 + i` and `300 + i`, the class `k` of the case is `400 + k`. -/
def stateIO (j : Json) : GIO Unit :=
  let cs := arr (get j "classes")
  { theDef := 50
    mro := fun c => if 400 ≤ c then (arr (cs.getD (c - 400) .null)).map nat else [c, 1]
    isHeap := fun c => c ≠ 1
    moduleOf := fun c => if 200 ≤ c ∧ c < 400 then some (100 + c % 100) else none
    newType := fun _ _ _ _ => err fuelOut, importAttr := fun _ _ => err fuelOut, importModule := fun _ => err fuelOut, pointer := fun _ _ => err fuelOut, intern := fun _ => err fuelOut
    exc := fun _ => 0, newException := fun _ _ _ => err fuelOut, ready := fun _ => err fuelOut, typeName := fun _ => "", setItem := fun _ _ _ => err fuelOut, sizeofCapi := 0, version := (0, 0, 0) }
def runState (j : Json) : Json := Id.run do
  let E := stateIO j
  let mut s : SM Unit := { el := fun _ => none, it := fun _ => none, tb := fun _ => none, next := 0, reprs := [], w := ⟨fun x => if 100 ≤ x ∧ x < 200 then some ⟨50, some newState⟩ else none, fun _ => 0, 1, ()⟩ }
  let mut out : Array Json := #[]
  for o in arr (get j "ops") do
    match o with
    | .arr #[.str "set", i, v] => match stateOf (100 + nat i) s with
      | some m => do
        out := out.push (toJson ((mst s m).commentFactory))
        s := setM s m fun t => { t with commentFactory := some (nat v) }
      | none => out := out.push "NULL"
    | .arr #[.str "build", c, _] => match stateByType E (nat c) s with
      | some m => out := out.push (toJson ((mst s m).commentFactory))
      | none => out := out.push "NULL"
    | .arr #[.str "make", d, _] => match stateByCls E (nat d) s with
      | some m => out := out.push (toJson m)
      | none => out := out.push "NULL"
    | _ => pure ()
  return .arr out

/-! ### The end of an element: the references of each object are counted. -/
structure Rc where
  count : Obj → Nat
  dicts : Obj → Option (List Obj)
  /-- The callbacks of weak references, the newest first -/
  weak : Obj → List Nat
  log : Array Json
def dio : Nat → DIO Rc
  | 0 => ⟨fun _ s => s, fun _ s => s, fun _ s => s, fun _ => 0⟩
  | n + 1 =>
    { untrack := fun _ s => s
      clearWeakRefs := fun x s => { s with w := { s.w with log := (s.w.weak x).foldl (fun l k => l.push (.arr #["cb", toJson k, true])) s.w.log } }
      decref := fun x s =>
        let c := s.w.count x - 1
        let s := { s with w := { s.w with count := fun y => if y = x then c else s.w.count y } }
        if c ≠ 0 then s else match s.w.dicts x with
          | some l => l.foldl (fun s v => (dio n).decref v s) s
          | none => if (s.el x).isSome then elementDealloc (dio n) x s else { s with w := { s.w with log := s.w.log.push (toJson x) } }
      typeOf := fun _ => 0 }
def runEnd (j : Json) : Json :=
  let els := (arr (get j "els")).zipIdx
  let o (e : Json) (k : String) : Option Obj := (get e k).getNat?.toOption
  let el (e : Json) : DElem := { tag := o e "tag", text := (o e "text").map (⟨·, false⟩), tail := (o e "tail").map (⟨·, false⟩)
                                 extra := if get e "attrib" == .null ∧ arr (get e "kids") = [] then none else some (if get e "attrib" == .null then none else some (2000 + nat (get e "id")), (arr (get e "kids")).map nat), weak := !(arr (get e "weak")).isEmpty }
  let refs : List Obj := els.flatMap fun (e, _) => (o e "tag").toList ++ (o e "text").toList ++ (o e "tail").toList ++ (if get e "attrib" == .null then [] else (2000 + nat (get e "id")) :: (arr (get e "attrib")).map nat) ++ (arr (get e "kids")).map nat
  let held := (arr (get j "held")).map nat
  let find (x : Obj) : Option Json := (els.map (·.1)).find? fun e => nat (get e "id") == x
  let s : DS Rc := { el := fun x => (find x).map el
                     w := { count := fun x => if x = 0 then 1000000 else refs.count x + held.count x + if x = 1000 then 1 else 0
                            dicts := fun x => if 2000 ≤ x then (find (x - 2000)).map fun e => (arr (get e "attrib")).map nat else none
                            weak := fun x => ((find x).map fun e => (arr (get e "weak")).map nat).getD [] |>.reverse, log := #[] } }
  .arr ((dio 200).decref 1000 s).w.log
def run (fn : String) (j : Json) : Except String Json := do
  let r ← match fn with
    | "etcm.big" => pure (runBig j)
    | "etcm.exec" => pure (runExec j)
    | "etcm.state" => pure (runState j)
    | "etcm.end" => pure (runEnd j)
    | _ => throw s!"unknown {fn}"
  return Json.mkObj [("ok", r)]
end PyLean.TextLibs.EtC.More

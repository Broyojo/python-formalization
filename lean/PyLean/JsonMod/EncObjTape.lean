import PyLean.DiffCore
import PyLean.JsonMod.EncObj

/-!
A concrete world for `EncObj.lean`: every call of user code writes a line to a log and takes from a tape some changes of the
containers to make, and an outcome. difftest/json_enc_eff.py runs Lib/json/encoder.py on objects with the same scripts and
compares outcomes, notes and log; `EncObjWrong.lean` runs wrong functions in it.
-/

namespace PyLean.JsonMod.EncObj.Tape

open PyLean
open PyLean.CoreLibs.Functools.Eff (Ref EM raise)

/-- The objects `.ref (10 + i)`. The last four are made while the code runs. -/
inductive Kind where
  | int (n : Int)
  | flt (text : String)
  /-- A `float` subclass of value 1.5 with scripted `__ne__`, `__eq__` and `__repr__`. -/
  | sflt
  /-- A `str` subclass, with a scripted `__repr__`. -/
  | strsub (s : String)
  | list (l : List Obj)
  | tuple (l : List Obj)
  | dict (l : List (Obj × Obj))
  /-- Subclasses with scripted `__bool__`, `__iter__` and `items`; `sdict` has what `items()` gives, and no items as a dict. -/
  | slist (l : List Obj)
  | sdict (l : List Obj)
  /-- Every method is scripted, but it has no `__iter__`. -/
  | plain
  /-- With a scripted `__class__` property, whose value has a scripted `__name__`. -/
  | cprop
  | cls (r : Ref)
  /-- An iterable with a scripted `__iter__` and `__next__`. -/
  | sit (l : List Obj)
  | view (d : Ref)
  | iter (l : List Obj)
  | iterL (r : Ref) (i : Nat)
  | iterD (d : Ref) (i n : Nat)
  | siter (r : Ref) (l : List Obj)
  deriving DecidableEq, Repr

inductive Cmd where
  | append (r : Ref) (o : Obj)
  | setitem (r : Ref) (k : String) (o : Obj)
  deriving DecidableEq, Repr

inductive Res where
  | dflt
  | obj (o : Obj)
  | exc (e : PyExc)
  deriving DecidableEq, Repr

structure Out where
  cmds : List Cmd
  res : Res
  deriving DecidableEq, Repr

structure TS where
  tape : List Out
  log : List String
  objs : List Kind
  attrs : List (String × Obj)
  notes : List (PyExc × String)
  deriving DecidableEq, Repr

def TS.kind (s : TS) (r : Ref) : Kind := if r < 10 then .cls r else s.objs.getD (r - 10) .plain

def name : Obj → String
  | .str s => "'" ++ s ++ "'"
  | .ref 0 => "None" | .ref 1 => "True" | .ref 2 => "False" | .ref 3 => "inf" | .ref 4 => "-inf"
  | .ref r => toString r

def setKey (k : Obj) (v : Obj) : List (Obj × Obj) → List (Obj × Obj)
  | [] => [(k, v)]
  | (k', v') :: l => if k' = k then (k, v) :: l else (k', v') :: setKey k v l

def runCmd (s : TS) : Cmd → TS
  | .append r o => match s.kind r with
    | .list l => { s with objs := s.objs.set (r - 10) (.list (l ++ [o])) }
    | _ => s
  | .setitem r k o => match s.kind r with
    | .dict l => { s with objs := s.objs.set (r - 10) (.dict (setKey (.str k) o l)) }
    | _ => s

/-- A call of user code; `none` is the default outcome. -/
def call (line : String) : EM TS (Option Obj) := fun s =>
  let s := { s with log := line :: s.log }
  match s.tape with
  | [] => (.ok none, s)
  | o :: t =>
    let s := o.cmds.foldl runCmd { s with tape := t }
    match o.res with
    | .dflt => (.ok none, s)
    | .obj o => (.ok (some o), s)
    | .exc e => (.error e, s)

/-- One step of a scripted iterator that still has `l`: the object and what is left, or the end, which a `StopIteration` is too. -/
def step (r : Ref) (l : List Obj) : EM TS (Option (Obj × List Obj)) := fun s =>
  match call s!"next {r}" s with
  | (.error .stopIteration, s) => (.ok none, s)
  | (.error e, s) => (.error e, s)
  | (.ok (some x), s) => (.ok (some (x, l)), s)
  | (.ok none, s) => match l with
    | [] => (.ok none, s)
    | x :: l => (.ok (some (x, l)), s)

def drain (r : Ref) : Nat → List Obj → List Obj → EM TS (List Obj)
  | 0, _, _ => raise .modelFuel
  | fuel + 1, l, acc => do
    match ← step r l with
    | some (x, l) => drain r fuel l (acc ++ [x])
    | none => pure acc

def alloc (k : Kind) : EM TS Obj := fun s => (.ok (.ref (10 + s.objs.length)), { s with objs := s.objs ++ [k] })

def boolObj (b : Bool) : Obj := if b then true' else false'

/-- The truth of what a scripted method gave, of which only `bool`s are taken. -/
def asBool (d : Bool) : Option Obj → Bool
  | some o => if o = true' then true else if o = false' then false else d
  | none => d

def kindOf (r : Ref) : EM TS Kind := fun s => (.ok (s.kind r), s)

def truth (r : Ref) : EM TS Bool := do
  if r = 0 ∨ r = 2 then pure false
  else if r < 10 then pure true
  else match ← kindOf r with
  | .int n => pure (decide (n ≠ 0))
  | .strsub s => pure (decide (s ≠ ""))
  | .list l | .tuple l => pure (!l.isEmpty)
  | .dict l => pure (!l.isEmpty)
  | .slist l => do let o ← call s!"bool {r}"; pure (asBool (!l.isEmpty) o)
  | .sdict l => do let o ← call s!"bool {r}"; pure (asBool (!l.isEmpty) o)
  | .plain => do let o ← call s!"bool {r}"; pure (asBool true o)
  | _ => pure true

def isinst (r : Ref) (c : Cls) : EM TS Bool := do
  if r = 1 ∨ r = 2 then pure (decide (c = .int))
  else if r = 3 ∨ r = 4 then pure (decide (c = .float))
  else if r = 0 then pure false
  else match ← kindOf r with
  | .int _ => pure (decide (c = .int))
  | .flt _ | .sflt => pure (decide (c = .float))
  | .strsub _ => pure (decide (c = .str))
  | .list _ | .tuple _ | .slist _ => pure (decide (c = .seq))
  | .dict _ | .sdict _ => pure (decide (c = .map))
  | .cprop => do
    let _ ← call s!"class {r}"
    if c = .seq ∨ c = .map then
      let _ ← call s!"class {r}"
    pure false
  | _ => pure false

def kindName : Kind → String
  | .int _ => "int" | .flt _ => "float" | .sflt => "SFloat" | .strsub _ => "SStr" | .list _ => "list" | .tuple _ => "tuple"
  | .dict _ => "dict" | .slist _ => "SList" | .sdict _ => "SDict" | .plain => "Plain" | .cprop => "CProp" | .sit _ => "SIter"
  | .cls _ => "Cls" | _ => "iterator"

/-- The world of these objects; the names of types do not depend on the state. -/
def typeName (kinds : List Kind) : Obj → String
  | .str _ => "str"
  | .ref 0 => "NoneType" | .ref 1 => "bool" | .ref 2 => "bool" | .ref 3 => "float" | .ref 4 => "float"
  | .ref r => kindName (kinds.getD (r - 10) .plain)

def escape (ascii : Bool) (s : String) : String :=
  "\"" ++ String.join (s.toList.map fun c =>
    if c = '"' then "\\\"" else if c = '\n' then "\\n" else if c = 'é' ∧ ascii then "\\u00e9" else c.toString) ++ "\""

def textOf (s : TS) : Obj → String
  | .str t => t
  | .ref r => match s.kind r with | .strsub t => t | _ => ""

/-- Pairs as new tuples, in a new list. -/
def allocPairs : List (Obj × Obj) → EM TS (List Obj)
  | [] => pure []
  | (k, v) :: l => do
    let p ← alloc (.tuple [k, v])
    let ps ← allocPairs l
    pure (p :: ps)

def pairOf (s : TS) : Obj → Option (String × Obj)
  | .ref p => match s.kind p with | .tuple [.str k, v] => some (k, v) | _ => none
  | _ => none

/-- `sorted` of pairs whose keys are all different and plain strings; any other list is refused. -/
def sortPairs (l : List (Option (String × Obj))) : Py (List (Obj × Obj)) :=
  let ps := l.filterMap id
  if ps.length = l.length ∧ (ps.map (·.1)).Nodup then
    .ok ((ps.mergeSort fun a b => decide (a.1 < b.1) || decide (a.1 = b.1)).map fun p => (.str p.1, p.2))
  else .error (.typeError "unsortable")

def isText (s : TS) : Obj → Bool
  | .str _ => true
  | .ref r => match s.kind r with | .strsub _ | .plain => true | _ => false

/-- What a scripted method gives where a text is needed: a `str`, a `str` subclass or a `plain`, else the default. -/
def asText (d : Obj) (o : Option Obj) : EM TS Obj := fun s =>
  match o with
  | some o => (.ok (if isText s o then o else d), s)
  | none => (.ok d, s)

/-- The same for `+` and `*`, which may give `None` too. -/
def asTextN (d : Obj) (o : Option Obj) : EM TS Obj := if o = some none' then pure none' else asText d o

def world (kinds : List Kind) (hasC : Bool) : World TS where
  truth := truth
  isinst := isinst
  getattr o n := do
    if o = .ref 9 then
      match ← call s!"get {n}" with
      | some o => fun s =>
        let fits := if n = "item_separator" ∨ n = "key_separator" then isText s o
          else if n = "indent" then
            let old := (s.attrs.lookup n).getD none'
            (isText s o || o = none') && (isText s old || old = none')
          else n ≠ "check_circular" && n ≠ "default"
        (.ok (if fits then o else (s.attrs.lookup n).getD none'), s)
      | none => fun s => (.ok ((s.attrs.lookup n).getD none'), s)
    else match o, n with
      | .str _, "__class__" => pure (.str "str")
      | .ref r, "__class__" => match ← kindOf r with
        | .cprop => do
          let _ ← call s!"class {r}"
          alloc (.cls r)
        | _ => pure (.str (typeName kinds o))
      | .ref r, "__name__" => match ← kindOf r with
        | .cls r => do
          match ← call s!"name {r}" with
          | some (.str t) => pure (.str t)
          | _ => pure (.str "N")
        | _ => pure (.str (typeName kinds o))
      | o, _ => pure o
  setattr _ n v := do
    let _ ← call s!"set {n} {name v}"
    fun s => (.ok (), { s with attrs := (n, v) :: s.attrs.filter (·.1 ≠ n) })
  format o := match o with
    | .str s => pure s
    | .ref r => pure (toString r)
  repr o := match o with
    | .str s => pure ("'" ++ s ++ "'")
    | .ref r => do
      match r with
      | 3 => pure "inf" | 4 => pure "-inf"
      | r => match ← kindOf r with
        | .flt t => pure t
        | _ => do
          match ← call s!"repr {r}" with
          | some (.str t) => pure t
          | _ => pure s!"<{r}>"
  typeName := typeName kinds
  tpName := typeName kinds
  add a b := do
    let user (o : Obj) : EM TS Bool := match o with
      | .str _ => pure false
      | .ref r => do match ← kindOf r with | .plain => pure true | _ => pure false
    if ← user a then
      let r ← call s!"add {name a} {name b}"
      asTextN (.str "+") r
    else if ← user b then
      let r ← call s!"radd {name b} {name a}"
      asTextN (.str "+") r
    else if a = none' then
      raise (.typeError s!"unsupported operand type(s) for +: 'NoneType' and '{typeName kinds b}'")
    else if b = none' then raise (.typeError "can only concatenate str (not \"NoneType\") to str")
    else fun s => (.ok (.str (textOf s a ++ textOf s b)), s)
  times r n := do
    match ← kindOf r with
    | .strsub t => pure (.str (repeatStr t n))
    | _ => do
      let o ← call s!"mul {r} {n}"
      asTextN (.str "*") o
  spaces o := do
    let bad : EM TS Obj := raise (.typeError s!"can't multiply sequence by non-int of type '{typeName kinds o}'")
    match o with
    | .str _ => bad
    | .ref 1 => pure (.str " ")
    | .ref 2 => pure (.str "")
    | .ref r => if r < 10 then bad else match ← kindOf r with
      | .int n =>
        if n < 2 ^ 63 then pure (.str (repeatStr " " n.toNat))
        else raise (.overflowError "cannot fit 'int' into an index-sized integer")
      | _ => bad
  ne a _ := match a with
    | .str _ => pure false'
    | .ref r => do
      if r < 10 then pure false'
      else match ← kindOf r with
      | .flt t => pure (boolObj (decide (t = "nan")))
      | _ => do let o ← call s!"ne {r}"; pure (o.getD false')
  eq a b := match a with
    | .str _ => pure false'
    | .ref r => do
      if r < 10 then pure (boolObj (decide (a = b)))
      else match ← kindOf r with
      | .flt t => pure (boolObj (decide (t = name b)))
      | _ => do let o ← call s!"eq {r} {name b}"; pure (o.getD false')
  call _ o := do
    let r ← call s!"default {name o}"
    pure (r.getD (.str "d"))
  encodeStr a o := fun s => (.ok (.str (escape a (textOf s o))), s)
  intRepr o := match o with
    | .str _ => pure o
    | .ref r => do match ← kindOf r with | .int n => pure (.str (toString n)) | _ => pure o
  floatRepr o := match o with
    | .str _ => pure o
    | .ref r => do match ← kindOf r with | .flt t => pure (.str t) | _ => pure (.str "1.5")
  iterable o := match o with
    | .str _ => true
    | .ref r => if r < 10 then false else match kinds[r - 10]? with
      | some (.int _) | some (.flt _) | some .sflt | some .plain | some .cprop => false
      | _ => true
  iter o := match o with
    | .str s => alloc (.iter (s.toList.map fun c => .str c.toString))
    | .ref r => do
      match ← kindOf r with
      | .list _ => alloc (.iterL r 0)
      | .tuple l => alloc (.iter l)
      | .dict l => alloc (.iter (l.map (·.1)))
      | .strsub t => alloc (.iter (t.toList.map fun c => .str c.toString))
      | .view d => fun s => match s.kind d with
        | .dict l => alloc (.iterD d 0 l.length) s
        | _ => (.ok o, s)
      | .slist l | .sit l => do
        let _ ← call s!"iter {r}"
        alloc (.siter r l)
      | .sdict _ => alloc (.iter [])
      | _ => raise (.typeError s!"'{typeName kinds o}' object is not iterable")
  next o := match o with
    | .str _ => pure none
    | .ref r => do
      let put (k : Kind) : EM TS Unit := fun s => (.ok (), { s with objs := s.objs.set (r - 10) k })
      match ← kindOf r with
      | .iter [] => pure none
      | .iter (x :: l) => do put (.iter l); pure (some x)
      | .iterL q i => fun s => match s.kind q with
        | .list l => match l[i]? with
          | some x => (do put (.iterL q (i + 1)); pure (some x) : EM TS (Option Obj)) s
          | none => (.ok none, s)
        | _ => (.ok none, s)
      | .iterD d i n => fun s => match s.kind d with
        | .dict l =>
          if l.length ≠ n then (.error (.named "RuntimeError" "dictionary changed size during iteration"), s)
          else match l[i]? with
            | some (k, v) => (do put (.iterD d (i + 1) n); let p ← alloc (.tuple [k, v]); pure (some p) : EM TS (Option Obj)) s
            | none => (.ok none, s)
        | _ => (.ok none, s)
      | .siter q l => do
        match ← step q l with
        | some (x, l) => do put (.siter q l); pure (some x)
        | none => pure none
      | _ => pure none
  size o s := match o with
    | .str _ => none
    | .ref r => match s.kind r with
      | .list l | .tuple l => some l.length
      | .dict l => some l.length
      | _ => none
  items o := match o with
    | .str _ => pure o
    | .ref r => do
      match ← kindOf r with
      | .sdict l => do
        let _ ← call s!"items {r}"
        alloc (.list l)
      | _ => alloc (.view r)
  sorted o := fun s =>
    let l : List (Option (String × Obj)) := match o with
      | .str _ => [none]
      | .ref r => match s.kind r with
        | .view d => match s.kind d with
          | .dict l => l.map fun p => match p.1 with | .str k => some (k, p.2) | _ => none
          | _ => []
        | .list l => l.map (pairOf s)
        | _ => [none]
    match sortPairs l with
    | .error e => (.error e, s)
    | .ok l => (do let ps ← allocPairs l; alloc (.list ps) : EM TS Obj) s
  listOf o := match o with
    | .str s => pure (s.toList.map fun c => .str c.toString)
    | .ref r => do
      match ← kindOf r with
      | .dict l => pure (l.map (·.1))
      | .sdict _ => pure []
      | .sit l => do
        let _ ← call s!"iter {r}"
        drain r 100 l []
      | .siter q l => drain q 100 l []
      | .strsub t => pure (t.toList.map fun c => .str c.toString)
      | _ => raise (.typeError s!"'{typeName kinds o}' object is not iterable")
  exact o := match o with
    | .str _ => false
    | .ref r => if r < 10 then false else match kinds[r - 10]? with
      | some (.list _) | some (.tuple _) => true
      | _ => false
  itemsOf o s := match o with
    | .str _ => []
    | .ref r => match s.kind r with | .list l | .tuple l => l | _ => []
  isStr r := if r < 10 then false else match kinds[r - 10]? with | some (.strsub _) => true | _ => false
  concat l := .str (String.join (l.map fun o => match o with
    | .str t => t
    | .ref r => match kinds[r - 10]? with | some (.strsub t) => t | _ => ""))
  iterencode _ o := do
    let r ← call s!"iterencode {name o}"
    pure (r.getD (.str "ab"))
  hasC := hasC
  makeC a := do
    let _ ← call s!"makeC {a.circular} {name a.default} {a.ascii} {name a.indent} {name a.keySep} {name a.itemSep} {name a.sortKeys} {name a.skipkeys} {name a.allowNan}"
    pure none'
  callC _ o := do
    let r ← call s!"callC {name o}"
    pure (r.getD (.str "c"))
  emit o := do
    let _ ← call s!"yield {name o}"
  getNote e := do
    match e with
    | .named "NoteErr" m => do
      let _ ← call s!"getnote {m}"
      pure none'
    | _ => pure none'
  callNote e _ t := do
    match e with
    | .named "NoteErr" m => do
      let _ ← call s!"note {m} {t}"
    | _ => fun s => (.ok (), { s with notes := s.notes ++ [(e, t)] })
  isExit e := decide (e = .named "GeneratorExit" "")
  isStop e := decide (e = .stopIteration)
  isTypeErr e := match e with | .typeError _ => true | _ => false

/-- Scripted callables, as `_make_iterencode` takes them. -/
def scripted (W : World TS) (a : CArgs) : Args TS where
  circular := a.circular
  default := W.call a.default
  encoder o := do
    let r ← call s!"encoder {name o}"
    asText (.str s!"<{name o}>") r
  indent := a.indent
  floatstr o := do
    let r ← call s!"floatstr {name o}"
    asText (.str "F") r
  keySep := a.keySep
  itemSep := a.itemSep
  sortKeys := a.sortKeys
  skipkeys := a.skipkeys

/-! ### Difftest -/

open Lean PyLean.Diff

def decObj (j : Json) : Except String Obj :=
  match j with
  | .str s => .ok (.str s)
  | j => Obj.ref <$> j.getNat?

def decPair (j : Json) : Except String (Obj × Obj) := do
  let a ← j.getArr?
  return (← decObj (a.getD 0 .null), ← decObj (a.getD 1 .null))

def decKind (j : Json) : Except String Kind := do
  let a ← j.getArr?
  let x := a.getD 1 .null
  let objs : Except String (List Obj) := do (← x.getArr?).toList.mapM decObj
  let pairs : Except String (List (Obj × Obj)) := do (← x.getArr?).toList.mapM decPair
  match ← (a.getD 0 .null).getStr? with
  | "int" => .int <$> x.getInt?
  | "flt" => .flt <$> x.getStr?
  | "sflt" => return .sflt
  | "strsub" => .strsub <$> x.getStr?
  | "list" => .list <$> objs
  | "tuple" => .tuple <$> objs
  | "dict" => .dict <$> pairs
  | "slist" => .slist <$> objs
  | "sdict" => .sdict <$> objs
  | "plain" => return .plain
  | "cprop" => return .cprop
  | "sit" => .sit <$> objs
  | k => throw s!"unknown kind {k}"

def excOf (c m : String) : PyExc :=
  match c with
  | "ValueError" => .valueError m
  | "TypeError" => .typeError m
  | "StopIteration" => .stopIteration
  | "GeneratorExit" => .named "GeneratorExit" ""
  | c => .named c m

def decOut (j : Json) : Except String Out := do
  let a ← j.getArr?
  let cmds ← (← (a.getD 0 .null).getArr?).toList.mapM fun c => do
    let c ← c.getArr?
    let r ← (c.getD 1 .null).getNat?
    match ← (c.getD 0 .null).getStr? with
    | "append" => return Cmd.append r (← decObj (c.getD 2 .null))
    | _ => return Cmd.setitem r (← (c.getD 2 .null).getStr?) (← decObj (c.getD 3 .null))
  let r ← (a.getD 1 .null).getArr?
  let v := r.getD 1 .null
  let res ← match ← (r.getD 0 .null).getStr? with
    | "d" => pure Res.dflt
    | "o" => Res.obj <$> decObj v
    | c => do pure (.exc (excOf c (← v.getStr?)))
  return ⟨cmds, res⟩

/-- The class and message of an exception, and the notes it got. -/
def encRes {α : Type} (enc : α → Json) (r : Py α × TS) : Json :=
  match r.1 with
  | .ok a => Json.mkObj [("ok", enc a)]
  | .error e => Json.mkObj [("exc", e.className), ("msg", e.message),
      ("notes", toJson ((r.2.notes.filter (·.1 = e)).map (·.2)))]

def runEff (j : Json) : Except String Json := do
  let kinds ← (← (← field j "objs").getArr?).toList.mapM decKind
  let tape ← (← (← field j "tape").getArr?).toList.mapM decOut
  let hasC ← (← field j "hasC").getBool?
  let a ← (← (← field j "args").getArr?).toList.mapM decObj
  let x (i : Nat) : Obj := a.getD i none'
  let names := ["skipkeys", "ensure_ascii", "check_circular", "allow_nan", "sort_keys", "indent", "item_separator", "key_separator",
    "default"]
  let W := world kinds hasC
  let s : TS := ⟨tape, [], kinds, (names.zip a), []⟩
  let nm (o : Obj) : Json := toJson (name o)
  let fuel := 400
  let (out, s) ← match ← (← field j "op").getStr? with
    | "init" =>
      let o : Opts := ⟨x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7⟩
      let r := initE W (.ref 9) o { s with attrs := [] }
      pure (encRes (fun _ => .null) r, r.2)
    | "default" => let r := defaultE W (x 9) s; pure (encRes nm r, r.2)
    | "encode" => let r := encodeE W (.ref 9) (x 9) s; pure (encRes nm r, r.2)
    | "iter" =>
      let r := iterencodeE W (.ref 9) (x 9) (x 10) s
      match r with
      | (.ok (.gen g _ o), s) =>
        let r := makeE W (g.args W) fuel o 0 s
        pure (Json.arr #["gen", encRes (fun _ => .null) r], r.2)
      | (.ok (.obj o), s) => pure (Json.arr #["obj", nm o], s)
      | (.error e, s) => pure (encRes nm (.error e, s), s)
    | "make" =>
      let g : CArgs := ⟨x 2 = true', x 8, true, x 5, x 7, x 6, x 4, x 0, none'⟩
      let r := makeE W (scripted W g) fuel (x 9) (← (← field j "level").getNat?) s
      pure (encRes (fun _ => .null) r, r.2)
    | o => throw s!"unknown op {o}"
  let attrs := names.map fun n => toJson (((s.attrs.lookup n).map name).getD "-")
  return Json.mkObj [("ok", Json.arr #[out, toJson s.log.reverse, toJson attrs])]

end PyLean.JsonMod.EncObj.Tape

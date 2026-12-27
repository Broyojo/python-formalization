import PyLean.DiffCore
import PyLean.CoreLibs.Reprlib.Tape
import PyLean.CoreLibs.Reprlib.Recur

/-! Difftest of Lib/reprlib.py, difftest/corelibs_reprlib_diff.py. An object is an int, a str or `{"o": k}`. -/

namespace PyLean.CoreLibs.Reprlib

open Lean PyLean PyLean.Diff
open PyLean.CoreLibs.Functools.Eff (EM Then raise)
open Tape (At O Val Ev St showS)

def limNames : List (String × Lim) := [("maxlevel", .level), ("maxtuple", .tuple), ("maxlist", .list), ("maxarray", .array), ("maxdict", .dict),
  ("maxset", .set), ("maxfrozenset", .frozenset), ("maxdeque", .deque), ("maxstring", .string), ("maxlong", .long), ("maxother", .other)]

def decInt (j : Json) : Except String Int := match j with
  | .str s => match s.toInt? with | some n => .ok n | none => .error "int"
  | j => fromJson? j

def decAt (j : Json) : Except String At :=
  match j with
  | .str s => .ok (.str (str s))
  | .obj _ => match j.getObjVal? "o" with
    | .ok k => return .ref (← fromJson? k)
    | .error _ => return .int (← decInt (← j.getObjVal? "i"))
  | _ => return .int (← fromJson? j)

def decVal (j : Json) : Except String Val :=
  match j with
  | .null => .ok .none
  | .bool b => .ok (.err b)
  | .arr l => return .lst (← l.toList.mapM decAt)
  | _ => do match ← decAt j with | .ref k => return .at k | .int n => return .int n | .str s => return .str s

def decEv (j : Json) : Except String Ev := do
  let v ← decVal (← field j "v")
  match j.getObjVal? "set" with
  | .ok (.arr #[.str n, v']) => return ⟨some ((limNames.lookup n).getD .level, ← fromJson? v'), v⟩
  | _ => return ⟨none, v⟩

def outcome {α : Type} (sh : α → Json) : Py α → Json
  | .ok a => sh a
  | .error e => Json.mkObj [("exc", e.className), ("msg", e.message)]

/-! `recursive_repr`: a tree of calls of three decorated functions. The objects are numbers and texts. -/

structure Node where
  fn : Nat
  obj : Nat
  thread : Nat
  raises : Bool
  catches : Bool
  kids : List Node
  deriving Inhabited

partial def decNode (j : Json) : Except String Node := do
  return ⟨← fromJson? (← field j "fn"), ← fromJson? (← field j "obj"), ← fromJson? (← field j "thread"), ← fromJson? (← field j "raises"),
    ← fromJson? (← field j "catches"), ← (← (← field j "kids").getArr?).toList.mapM decNode⟩

inductive Thing where | obj (n : Nat) | text (s : String) | user (n : Nat)
abbrev RObj := Recur.Obj Thing
def name : RObj → String
  | .ext (.obj n) => toString n | .ext (.text s) => s | .ext (.user _) => "user" | .none => "None" | .empty => "()" | .fn n => s!"fn{n}"

/-- The current thread, the log and the nodes being run. -/
structure RS where
  thread : Nat
  log : List String
  todo : List Node
abbrev RM := EM (RS × Recur.Heap Thing)

/-- The addresses of the three wrappers. -/
def wrapperAt (fn : Nat) : RObj := .fn (2 * fn + 1)

/-- The body of a user function, with calls at most `n` deep. -/
def withUser (call : RObj → RObj → RM RObj) : Recur.Ops RS Thing where
  ident := RS.thread
  id := fun | .ext (.obj n) => n | _ => 0
  attr := fun _ n d s => (.ok (d.getD (.ext (.text n))), s)
  setattr := fun _ _ _ s => (.ok (), s)
  call := call

def ops : Nat → Recur.Ops RS Thing
  | 0 => withUser fun _ _ => raise .modelFuel
  | n + 1 => withUser fun user self (s, h) => Id.run do
    let d := s.todo.headD default
    let me := match user with | .ext (.user k) => k | _ => 99
    let mut st := ({ s with log := s!"in {me}:{name self}@{s.thread}" :: s.log }, h)
    let mut out := s!"{me}:{name self}("
    for k in d.kids do
      let (r, s', h') := Recur.call (ops n) (wrapperAt k.fn) (.ext (.obj k.obj)) ({ st.1 with thread := k.thread, todo := k :: st.1.todo }, st.2)
      st := ({ s' with thread := st.1.thread, todo := st.1.todo }, h')
      match r with
      | .ok r => out := out ++ name r ++ ","
      | .error e => if d.catches then out := out ++ "E," else return (.error e, st)
    if d.raises then return (.error (.valueError (name self)), st)
    return (.ok (.ext (.text (out ++ ")"))), st)

/-- Three decorations, then a call. -/
def runRecursive (d : Node) : Py RObj × RS × Recur.Heap Thing :=
  let O := ops 40
  let deco (k : Nat) : RM Unit := do
    let f ← Recur.make (.ext (.text s!"fill{k}"))
    let _ ← Recur.call O f (.ext (.user k))
    pure ()
  (do deco 0; deco 1; deco 2; Recur.call O (wrapperAt d.fn) (.ext (.obj d.obj))) (⟨d.thread, [], [d]⟩, ⟨[], []⟩)

/-- The setters of a function object, on the text of the value. -/
def setter (name : String) (v : String) : EM (List String) Unit := fun s =>
  let isStr := v.startsWith "'"
  if (name = "__name__" ∨ name = "__qualname__") ∧ ¬ isStr then (.error (.typeError (name ++ " must be set to a string object")), s)
  else if name = "__annotate__" ∧ v ≠ "None" then (.error (.typeError "__annotate__ must be callable or None"), s)
  else if name = "__type_params__" ∧ v ≠ "()" then (.error (.typeError "__type_params__ must be set to a tuple"), s)
  else (.ok (), (name ++ "=" ++ v) :: s)

def handler (fn : String) (j : Json) : Option (Except String Json) := some do
  let text (s : Str) : Json := toJson (showS s)
  if fn = "recursive" then
    let d ← decNode (← field j "node")
    let (r, s, h) := runRecursive d
    return Json.mkObj [("ok", .arr #[outcome (fun o => toJson (name o)) r, toJson s.log.reverse, toJson (h.sets.map List.length)])]
  if fn = "init" then
    let kw ← (← (← field j "kw").getArr?).toList.mapM fun p => do
      let l ← p.getArr?
      return ((← fromJson? l[0]! : String), (← fromJson? l[1]! : String))
    let bad : String ← fromJson? (← field j "bad")
    let lit : Lit → String | .int n => toString n | .str s => "'" ++ s ++ "'" | .none => "None"
    let set (n v : String) : EM (List String) Unit := fun s =>
      let s := (n ++ "=" ++ v) :: s
      if n = bad then (.error (.valueError n), s) else (.ok (), s)
    let (r, log) := init lit set (fun n => kw.lookup n) []
    return Json.mkObj [("ok", .arr #[outcome (fun _ => .null) r, toJson log.reverse])]
  if fn = "decorate" then
    let at' ← (← (← field j "attrs").getArr?).toList.mapM fun p => do
      let l ← p.getArr?
      return ((← fromJson? l[0]! : String), (← fromJson? l[1]! : String))
    let O : Recur.Ops (List String) String := {
      ident := fun _ => 0, id := fun _ => 0, call := fun _ _ => raise .modelFuel
      attr := fun _ n d s => match at'.lookup n, d with
        | some "error", _ => (.error (.valueError n), s)
        | some v, _ => (.ok (.ext v), s)
        | none, some d => (.ok d, s)
        | none, none => (.error (.named "AttributeError" n), s)
      setattr := fun _ n v (s, h) =>
        let v := match v with | .ext v => v | .none => "None" | .empty => "()" | .fn _ => "?"
        let (r, s) := setter n v s
        (r, s, h) }
    let (r, log, h) := (do let f ← Recur.make (.ext "'fill'"); let w ← Recur.call O f (.ext "user"); pure (f, w)) ([], ⟨[], []⟩)
    return Json.mkObj [("ok", .arr #[outcome (fun p => .arr #[toJson log.reverse, toJson (decide (p.1 = .fn 0 ∧ p.2 = .fn 1)), toJson (h.sets.map List.length)]) r])]
  let lims ← (← (← field j "lims").getArr?).toList.mapM fun x => (fromJson? x : Except String Int)
  let table := (limNames.map Prod.snd).zip lims
  let ind : Indent ← match ← field j "indent" with
    | .null => pure .none
    | .str s => pure (.str (str s))
    | .obj o => return ← (do let t : String ← fromJson? (← (Json.obj o).getObjVal? "t"); go fn j table (.other (str t)))
    | x => do pure (.int (← fromJson? x))
  go fn j table ind
where
  go (fn : String) (j : Json) (table : List (Lim × Int)) (ind : Indent) : Except String Json := do
    let tape ← (← (← field j "tape").getArr?).toList.mapM decEv
    let fill : String ← fromJson? (← field j "fill")
    let logs ← (← (← field j "log10").getArr?).toList.mapM fun p => do
      let l ← p.getArr?
      return ((← decInt l[0]!).natAbs, (← fromJson? l[1]! : Int))
    let st : St := { lims := fun l => (table.lookup l).getD 0, fill := str fill, indent := ind, max := ← fromJson? (← field j "max")
                     log10 := logs, tape := tape, log := [], its := [] }
    let level : Int ← fromJson? (← field j "level")
    let x : O := .at (← decAt (← field j "x"))
    let W := Tape.close (Tape.world 12)
    let text (s : Str) : Json := toJson (showS s)
    let fin {α : Type} (sh : α → Json) (m : EM St α) : Except String Json :=
      let (r, s) := m st
      .ok (Json.mkObj [("ok", .arr #[outcome sh r, toJson s.log.reverse])])
    match fn with
    | "repr" => fin text (reprM W x)
    | "repr1" => fin text (repr1M W x level)
    | "_possibly_sorted" => fin (fun o => toJson o.name) (possiblySorted W x)
    | "repr_instance" => fin text (instanceM W x level)
    | "_join" =>
      let l ← (← (← field j "pieces").getArr?).toList.mapM fun x => (fromJson? x : Except String String)
      fin text (joinM W (l.map str) level)
    | "_repr_iterable" => fin text (iterableM W x level (str "<") (str ">") (st.lims .list) (str (← fromJson? (← field j "trail"))))
    | _ => fin text (Tape.callE W (.own (fn.drop 5).toString) x level)

end PyLean.CoreLibs.Reprlib

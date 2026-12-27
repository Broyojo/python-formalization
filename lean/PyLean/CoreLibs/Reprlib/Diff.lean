import PyLean.DiffCore
import PyLean.CoreLibs.Reprlib.Tape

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

/-! `recursive_repr`: a tree of calls. -/

structure Node where
  obj : Nat
  thread : Nat
  raises : Bool
  catches : Bool
  kids : List Node

partial def decNode (j : Json) : Except String Node := do
  return ⟨← fromJson? (← field j "obj"), ← fromJson? (← field j "thread"), ← fromJson? (← field j "raises"), ← fromJson? (← field j "catches"),
    ← (← (← field j "kids").getArr?).toList.mapM decNode⟩

/-- The state: the current thread and the log. -/
abbrev RS := Nat × List String
mutual
def runNode : Nat → Node → EM (RS × Keys) String
  | 0, _ => raise .modelFuel
  | n + 1, d => fun ((t, log), ks) =>
    let (r, (_, log), ks) := wrapper Prod.fst id "fill" (fun _ => body n d) d.obj ((d.thread, log), ks)
    (r, (t, log), ks)
def body : Nat → Node → EM (RS × Keys) String
  | 0, _ => raise .modelFuel
  | n + 1, d => fun ((t, log), ks) => Id.run do
    let mut s := ((t, s!"in {d.obj}@{t}" :: log), ks)
    let mut out := s!"{d.obj}("
    for k in d.kids do
      match runNode n k s with
      | (.ok r, s') => s := s'; out := out ++ r ++ ","
      | (.error e, s') => s := s'; if d.catches then out := out ++ "E," else return (.error e, s)
    if d.raises then return (.error (.valueError s!"{d.obj}"), s)
    return (.ok (out ++ ")"), s)
end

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
    let (r, (_, log), ks) := runNode 40 d ((0, []), [])
    return Json.mkObj [("ok", .arr #[outcome toJson r, toJson log.reverse, toJson ks.length])]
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
    let attr (n : String) (d : Option String) : EM (List String) String := fun s => match at'.lookup n, d with
      | some "error", _ => (.error (.valueError n), s)
      | some v, _ => (.ok v, s)
      | none, some d => (.ok d, s)
      | none, none => (.error (.named "AttributeError" n), s)
    let (r, log) := decorate attr setter "None" "()" "user" []
    return Json.mkObj [("ok", .arr #[outcome (fun _ => toJson log.reverse) r])]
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

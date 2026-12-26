import PyLean.PyIO.NlDecProof
import PyLean.DiffCore

/-!
A concrete world for the newline decoder: the wrapped decoder follows a script. Used by the difftest `pyio_nlobj_diff.py` and
for the wrong functions of `NlWrong.lean`. The second half has the cases of `_PyIO_find_line_ending` and `find_control_char`.
-/

namespace PyLean.PyIO.NlC

open PyLean

/-- What the wrapped decoder does to the `IncrementalNewlineDecoder` that calls it. -/
inductive Eff where
  | reset
  | setstate (flag : Bool)
  | init (dec translate : Bool)
  | decode (input : Ref) (final : Int)
  deriving DecidableEq

/-- One call: its effects, and the object it returns or `None` for a `ValueError`. -/
structure Turn where
  effs : List Eff := []
  out : Option Ref := none
  deriving DecidableEq

abbrev TT := List Turn × List (Ref × Bool)

inductive TObj where
  | text (s : List Nat)
  | other (typeName : String)

/-- The world for the script in the state; `nested` is what a call of `decode` out of the wrapped decoder does. The log has the
arguments of each call. -/
def base (objs : List TObj) (failed : List Site) (nested : Ref → Int → NSt TT → NSt TT) : NW TT where
  text o := match objs[o]? with | some (.text s) => some s | _ => none
  typeName o := match objs[o]? with | some (.other t) => t | _ => "str"
  alloc x _ := !failed.contains x
  decode _ input final s :=
    match s.rest with
    | ([], log) => (.error (.valueError "end"), { s with rest := ([], log ++ [(input, final)]) })
    | (t :: ts, log) =>
      let s := t.effs.foldl (fun s e => match e with
        | .reset => if s.inited then { s with pendingcr := false, seennl := sawNone } else s
        | .setstate f => if s.inited then { s with pendingcr := f } else s
        | .init d tr => { s with inited := true, decoder := if d then some 0 else none, translate := tr, pendingcr := false, seennl := sawNone }
        | .decode i f => nested i f s) { s with rest := (ts, log ++ [(input, final)]) }
      (match t.out with | some o => .ok o | none => .error (.valueError "v"), s)

/-- The world with nested calls down to a depth. -/
def world (objs : List TObj) (failed : List Site := []) : Nat → NW TT
  | 0 => base objs failed fun _ _ s => s
  | n + 1 => base objs failed fun i f s =>
    match nlDecode (world objs failed n) i f s with
    | some (_, s) => s
    | none => s

open Lean PyLean.Diff

def natL (j : Json) : Except String (List Nat) := do (← j.getArr?).toList.mapM Json.getNat?

def eff (j : Json) : Except String Eff := do
  let a ← j.getArr?
  let b (i : Nat) := (a.getD i Json.null).getBool?
  match ← (a.getD 0 Json.null).getStr? with
  | "reset" => pure .reset
  | "setstate" => pure (.setstate (← b 1))
  | "init" => pure (.init (← b 1) (← b 2))
  | "decode" => pure (.decode (← (a.getD 1 Json.null).getNat?) (← (a.getD 2 Json.null).getInt?))
  | e => throw s!"unknown effect {e}"

def turn (j : Json) : Except String Turn := do
  let o ← field j "out"
  pure ⟨← (← (← field j "effs").getArr?).toList.mapM eff, ← if o.isNull then pure none else some <$> o.getNat?⟩

def kindsJ (k : NlKinds) : Json := toJson [k.cr, k.lf, k.crlf]

def runDec (j : Json) : Except String Json := do
  let objs ← (← (← field j "objs").getArr?).toList.mapM fun o => match o.getStr? with
    | .ok t => pure (TObj.other t)
    | .error _ => TObj.text <$> natL o
  let script ← (← (← field j "script").getArr?).toList.mapM turn
  let W := world objs [] 9
  let mut s : NSt TT := ⟨← getBool j "inited", if ← getBool j "dec" then some 0 else none, ← getBool j "translate", false, sawNone, (script, [])⟩
  let mut out : Array Json := #[]
  for op in (← (← field j "ops").getArr?) do
    match nlDecode W (← getNat op "input") (← getInt op "final") s with
    | none => throw "out of bounds"
    | some (r, s') =>
      s := s'
      let r : Json := match r with
        | .error e => toJson [e.className, e.message]
        | .ok o => Json.arr #[toJson (o.text W), if (o.text W).length ≤ 1 then Json.null else toJson (match o with | .same _ => true | _ => false)]
      out := out.push (Json.arr #[r, if s.inited then toJson s.pendingcr else Json.null, if s.inited then kindsJ s.seennl else Json.null])
  return Json.mkObj [("ok", Json.arr #[Json.arr out, Json.arr (s.rest.2.map fun p => Json.arr #[toJson p.1, toJson p.2]).toArray])]

def runLine (j : Json) : Except String Json := do
  let s ← natL (← field j "s")
  let kind ← getNat j "kind"
  match ← getStr j "op" with
  | "ctl" =>
    match findControlChar kind s (← getNat j "i") (← getNat j "ch") with
    | none => throw "out of bounds"
    | some r => return Json.mkObj [("ok", match r with | some p => toJson p | none => Json.null)]
  | _ =>
    match findLineEnding (← getBool j "translated") (← getBool j "universal") (← natL (← field j "nl")) kind s (← getInt j "consumed") with
    | none => throw "out of bounds"
    | some r => return Json.mkObj [("ok", toJson [r.ret, r.consumed])]

end PyLean.PyIO.NlC

import PyLean.DiffCore
import PyLean.CoreLibs.SecretsLib.Model

/-! Difftest of Lib/secrets.py, difftest/corelibs_secrets_diff.py. A scripted object is `{"s": n}`. -/

namespace PyLean.CoreLibs.SecretsLib

open Lean PyLean PyLean.Diff
open PyLean.CoreLibs.Functools.Eff (EM)

/-- The bytes still to come, the answers of the objects, and the log, newest first. -/
structure Tape where
  bytes : List (Option (List Nat))
  answers : List (Option Nat)
  log : List String

def nameOf : Arg Nat → String | .none => "None" | .int n => toString n | .obj k => s!"S{k}"

def Tape.answer (what : String) (s : Tape) : Py Nat × Tape :=
  let s := { s with log := what :: s.log }
  match s.answers with
  | [] => (.ok 0, s)
  | a :: l => ((match a with | some n => .ok n | none => .error (.valueError "S")), { s with answers := l })

def world : SWorld Tape Nat where
  urandom n s :=
    let s := { s with log := s!"urandom {nameOf n}" :: s.log }
    match s.bytes with
    | [] => (.ok [], s)
    | b :: l => ((match b with | some b => .ok b | none => .error (.valueError "S")), { s with bytes := l })
  le0 o s := match s.answer s!"S{o}<=0" with | (.ok n, s) => (.ok (n % 2 = 1), s) | (.error e, s) => (.error e, s)
  below o s := match s.answer s!"below S{o}" with | (.ok n, s) => (.ok (.obj n), s) | (.error e, s) => (.error e, s)

def handler (fn : String) (j : Json) : Option (Except String Json) :=
  let run {α : Type} (sh : α → Json) (m : Arg Nat → EM Tape α) : Option (Except String Json) := some do
    let a ← match ← field j "arg" with
      | .null => pure .none
      | .obj o => return ← (do let k ← fromJson? (← (Json.obj o).getObjVal? "s"); go sh m (.obj k))
      | x => return ← (do go sh m (.int (← fromJson? x)))
    go sh m a
  match fn with
  | "randbelow" => run (fun a => toJson (nameOf a)) (randbelow world 200)
  | "token_bytes" => run toJson (tokenBytes world)
  | "token_hex" => run toJson (tokenHex world)
  | "token_urlsafe" => run toJson (tokenUrlsafe world)
  | _ => none
where
  go {α : Type} (sh : α → Json) (m : Arg Nat → EM Tape α) (a : Arg Nat) : Except String Json := do
    let bytes ← (← (← field j "bytes").getArr?).toList.mapM fun x => match x with | .null => .ok none | x => (fromJson? x).map some
    let ans ← (← (← field j "answers").getArr?).toList.mapM fun x => match x with | .null => .ok none | x => (fromJson? x).map some
    let (r, s) := m a ⟨bytes, ans, []⟩
    let out := match r with
      | .ok x => sh x
      | .error e => Json.mkObj [("exc", e.className), ("msg", e.message)]
    return Json.mkObj [("ok", .arr #[out, toJson s.log.reverse])]

end PyLean.CoreLibs.SecretsLib

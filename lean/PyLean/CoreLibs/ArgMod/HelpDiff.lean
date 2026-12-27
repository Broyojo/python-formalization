import PyLean.CoreLibs.ArgMod.Diff
import PyLean.CoreLibs.ArgMod.Help
import PyLean.StrSearch.Model

/-! The cases `help` of difftest/corelibs_argparse_diff.py. -/

namespace PyLean.CoreLibs.ArgMod.Tape

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli PyLean.CoreLibs.ArgMod
open PyLean.CoreLibs.ArgMod.Help (Env Fmt R FM)

def resOf {α : Type} (g : Json → Except String α) (j : Json) : Except String (R U α) := match j.getObjVal? "exc" with
  | .ok e => do let (c, t) ← pair Json.getStr? nats e; return .error (.py c t)
  | _ => do return .ok (← g j)
def textOf : Val U → PStr
  | .none => cs "None" | .bool b => cs (if b then "True" else "False") | .int n => intText n | .str s => s | .other u => cs s!"T{u.id}" | .list _ => cs "~"
/-- `text % params` for `%%` and `%(key)s` with a width. -/
def modOf (params : List (PStr × Val U)) : Nat → PStr → R U PStr
  | 0, s => .ok s
  | _, [] => .ok []
  | n + 1, 37 :: 37 :: s => do .ok (37 :: (← modOf params n s))
  | n + 1, 37 :: 40 :: s => do
    let k := s.takeWhile (· ≠ 41)
    match params.lookup k with
    | none => .error (.py "KeyError" k)
    | some (.other ⟨"ty", 3⟩) => .error (.py "RuntimeError" (cs "str"))
    | some v => do
      let r := s.drop (k.length + 1)
      let left := decide (r.head? = some 45)
      let r := if left then r.drop 1 else r
      let w := r.takeWhile fun c => decide (48 ≤ c ∧ c ≤ 57)
      let t := textOf v
      let pad : PStr := List.replicate ((digits w).getD 0 - t.length) 32
      if (r.drop w.length).head? ≠ some 115 then .error (.py "ValueError" (cs "~"))
      else do .ok ((if left then t ++ pad else pad ++ t) ++ (← modOf params n (r.drop (w.length + 1))))
  | _ + 1, 37 :: _ => .error (.py "ValueError" (cs "~"))
  | n + 1, c :: s => do .ok (c :: (← modOf params n s))
def noColor : Nat → PStr → PStr
  | 0, s => s
  | _, [] => []
  | n + 1, 27 :: 91 :: s => noColor n ((s.dropWhile fun c => decide (48 ≤ c ∧ c ≤ 57)).drop 1)
  | n + 1, c :: s => c :: noColor n s
def helpRun (j : Json) : Except String Json := do
  let acts ← (← arr (← f j "acts")).mapM actOf
  let act (j : Json) : Except String (Act U) := do match acts[← j.getNat?]? with | some a => pure a | none => throw "act"
  let below ← (← arr (← f j "below")).mapM (optJ fun l => do (← arr l).mapM act)
  let vars ← (← arr (← f j "vars")).mapM fun l => do (← arr l).mapM (pair nats ofJ)
  let i ← f j "init"
  let get (k : String) : Except String Int := do (← f i k).getInt?
  let codes ← (← arr (← f j "codes")).mapM nats
  let c (n : Nat) : PStr := codes.getD n []
  let mix ← nats (← f j "mix")
  let wraps ← (← arr (← f j "wrap")).mapM fun l => do match ← arr l with
    | [a, b, r] => pure ((← nats a, ← b.getInt?), ← resOf (fun j => do (← arr j).mapM nats) r)
    | _ => throw "wrap"
  let fills ← (← arr (← f j "fill")).mapM fun l => do match ← arr l with
    | [a, b, d, r] => pure ((← nats a, ← b.getInt?, ← nats d), ← resOf nats r)
    | _ => throw "fill"
  let w := Help.widths (← get "inc") (← get "max") (← optJ Json.getInt? (← f i "width")) (← get "columns")
  let F : Fmt := {
    prog := ← nats (← f i "prog")
    inc := ← get "inc", maxHelp := w.1, width := w.2
    t := ⟨c 0, c 1, c 2, c 3, c 4, c 5, c 6, c 7, c 8, c 9, c 10, c 11, c 12, c 13, c 14⟩
    style := ⟨0 ∈ mix, 1 ∈ mix, 2 ∈ mix, 3 ∈ mix⟩ }
  let nameOf (v : Val U) : Option (Val U) := match v with | .other ⟨"ty", 0⟩ => some (.str (cs "int")) | .other ⟨"ty", 1⟩ => some (.str (cs "%s")) | _ => none
  let E : Env U := {
    wrap := fun s w => ((wraps.lookup (s, w)).getD (.error (.py "NoWrap" s)))
    fill := fun s w i => ((fills.lookup (s, w, i)).getD (.error (.py "NoFill" s)))
    mod := fun s p => modOf p (s.length + 1) s
    lines := fun s k => PyLean.StrSearch.strSplitlines s k
    upper := fun s => s.map fun c => if 97 ≤ c ∧ c ≤ 122 then c - 32 else c
    decolor := fun s => if c 14 = [] then s else noColor s.length s
    str := fun v => match v with | .other ⟨"ty", 3⟩ => .error (.py "RuntimeError" (cs "str")) | v => .ok (textOf v)
    elems := fun u => match u with
      | ⟨"box", 0⟩ => .ok [.str (cs "x"), .int 1, .other ⟨"ty", 2⟩]
      | ⟨"box", 1⟩ => .ok []
      | ⟨"box", 2⟩ => .ok [.int 1, .other ⟨"ty", 3⟩]
      | _ => .error (.py "RuntimeError" (cs "box"))
    name := nameOf
    typeName := fun a => match a.type with
      | none => .error (.py "AttributeError" (cs "'NoneType' object has no attribute '__name__'"))
      | some u => match nameOf (.other u) with | some (.str s) => .ok s | _ => .error (.py "AttributeError" (cs "'Ty2' object has no attribute '__name__'"))
    vars := fun a => vars.getD a.id []
    subs := fun a => (below[a.id]?.getD none) }
  let step (o : Json) : Except String (FM U Unit) := do
    match ← arr o with
    | [.str "start", h] => return Help.startSection F (← optJ nats h)
    | [.str "end"] => return Help.endSection F
    | [.str "text", t] => return Help.addText (← optJ nats t)
    | [.str "act", a] => return Help.addArgument E F (← act a)
    | [.str "usage", u, l, g, p] => do
      let gs ← (← arr g).mapM (pair Json.getBool? fun l => do (← arr l).mapM act)
      return Help.addUsage (← optJ nats u) (← (← arr l).mapM act) (gs.map fun q => ⟨q.1, q.2⟩) (← optJ nats p)
    | _ => throw "op"
  let ops ← (← arr (← f j "ops")).mapM step
  let r := (ops.foldl (fun (m : FM U Unit) o => do m; o) (pure ())) {}
  let t := match r.1 with | .ok _ => Help.formatHelp E F r.2 | .error e => .error e
  return Json.mkObj [("r", match t with | .ok t => Json.mkObj [("ok", toJson t)] | .error (.py c m) => Json.mkObj [("exc", toJson [c, if m.head? = some 126 then "~" else show_ m])] | .error e => Json.mkObj [("exc", excJ e)]),
    ("widths", toJson [w.1, w.2]), ("ind", toJson r.2.ind), ("level", toJson r.2.level), ("most", toJson r.2.most)]
/-- The constructor, `_set_color`, `_theme` and `_decolor`. -/
def themeRun (j : Json) : Except String Json := do
  let c ← f j "c"
  let int (k : String) : Except String Int := do (← f c k).getInt?
  let can ← (← f c "can").getBool?
  let steps ← (← arr (← f c "steps")).mapM arr
  let r := Help.init (op "term" (ok (70 : Int))) (← int "inc") (← int "max") (← optJ Json.getInt? (← f c "width")) { ext := ← extOf j }
  let ask (v : Val U) : O Bool := op s!"can {match v with | .other u => s!"{u.kind}{u.id}" | _ => "None"}" (ok can)
  let done (res : Json) (s : Help.Color Ext U) : Json := Json.mkObj [("r", res), ("extra", .null), ("log", toJson s.ext.log.reverse)]
  match r with
  | (.error e, s) => return done (Json.mkObj [("exc", excJ e)]) s
  | (.ok ((m, w), t), s) =>
    let mut s := s
    let mut l : Array Json := #[toJson m, toJson w, toJson t.ind, toJson t.level, toJson t.most, .bool (t.cur = some 0 ∧ (t.secs.map (·.parent)) = [none])]
    for x in steps do
      match x with
      | [_, b, v] =>
        let file : Val U := match ← optJ Json.getNat? v with | none => .none | some i => .other ⟨"f", i⟩
        s := (Help.setColor (← b.getBool?) file s).2
        l := l.push "set"
      | _ =>
        let q := Help.themeOf ask (op "theme" (ok ())) s
        s := q.2
        l := l.push (match q.1 with | .ok b => .bool b | .error e => excJ e)
    return done (Json.mkObj [("ok", .arr l)]) s
end PyLean.CoreLibs.ArgMod.Tape
namespace PyLean.CoreLibs.ArgMod
open Lean PyLean.Diff in
def handler : Handler := fun fn j => match fn with
  | "parse" => some (Tape.ofE (Tape.parseRun j))
  | "small" => some (Tape.ofE (match (j.getObjVal? "c").bind (·.getObjVal? "kind") with | .ok (.str "theme") => Tape.themeRun j | _ => Tape.smallRun j))
  | "build" => some (Tape.ofE (Tape.buildRun j))
  | "help" => some (Tape.ofE (Tape.helpRun j))
  | _ => none
end PyLean.CoreLibs.ArgMod

import PyLean.TextLibs.Sm.List
import PyLean.TextLibs.Ha.Diff

/-! Handler for the cases `mpshlist.run` of difftest/textlibs_mpshlist.py: one call of ShareableList(), and a list of calls of the methods of the list that it gives. After each call come its outcome and the bytes of the block. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Sm

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Dom (ix)
open PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Ha (gi gv gx)

def key (j : Json) (k : String) : Except String (Option Json) := match j.getObjVal? k with | .ok v => pure (some v) | _ => pure none
def gval (j : Json) : Except String Val := do return ⟨← gv (← j.getObjVal? "v"), ← (← key j "sub").mapM fun s => cs <$> s.getStr?⟩
def gseq (j : Json) : Except String Seq := match j with
  | .null => pure .none
  | j => match j.getObjVal? "single" with
    | .ok t => do return .single (← fromJson? t) (cs (← (← j.getObjVal? "name").getStr?))
    | _ => do return .many (← Ha.gl gval (← j.getObjVal? "l")) (← fromJson? (← j.getObjVal? "once")) (← (← key j "fin").mapM gx)
def gpos (j : Json) : Except String Pos := match j with
  | .str k => pure (.other (cs k)) | .arr #[.bool low, .str k] => pure (.flt low (cs k)) | j => .num <$> gi j
def jx (e : X) : Json := toJson [toJson "exc", jt (e.mro.headD []), jt e.text]
def jr {α : Type} (f : α → Json) : Except X α → Json | .ok a => toJson [toJson "ok", f a] | .error e => jx e
def jb (b : Option Bytes) : Json := match b with | some b => toJson b | none => .null
def unit : Unit → Json := fun _ => .null
def call1 (l : SL) (j : Json) : Except String (Json × SL) := do
  let a := fun n => ix j n
  match ← (← a 0).getStr? with
  | "get" => return (jr jv (getItem l (← gpos (← a 1))), l)
  | "set" => let (r, l) := setItem l (← gpos (← a 1)) (← gval (← a 2)); return (jr unit r, l)
  | "len" => return (jr toJson (lenL l.shm.buf), l)
  | "repr" => return (jr jt (reprL (cs (← (← a 1).getStr?)) l), l)
  | "format" => return (jr jt (formatL l), l)
  | "count" => return (jr toJson (countL l (← gv (← a 1))), l)
  | "index" => return (jr toJson (indexL l (← gv (← a 1))), l)
  | "getfmt" => return (jr jt (getFmt l (← gi (← a 1))), l)
  | "getback" => let v ← gv (← a 2); return (jr jv (getBack l (← gi (← a 1)) >>= fun c => backTo c v), l)
  | "setfmt" => let (r, l) := setFmt l (← gi (← a 1)) (cs (← (← a 2).getStr?)) (← gval (← a 3)); return (jr unit r, l)
  | "code" => return (toJson (codeOf (← gval (← a 1))), l)
  | "infos" => return (toJson [jt (sizeInfo l), jt (fmtInfo l), jt (codeInfo l), toJson (dataStart l), toJson (fmtsAt l), toJson (codesAt l)], l)
  | "again" => let red := reduceL (cs (← (← a 1).getStr?)) l
               let (r, q) := red.call fun _ n => if n.isNone then .ok l.shm else .error badShape
               return (toJson [jr (fun m => toJson [toJson m.len, toJson m.offs]) r, toJson (q.map fun p => [jv p.1, toJson p.2]), toJson (red.args.map jv), jt red.cls], l)
  | "close" => return (.null, { l with shm.buf := none })
  | s => throw s!"no function {s}"
def calls : SL → List Json → List Json → Except String (List Json)
  | _, [], out => return out.reverse
  | l, j :: r, out => do let (a, l) ← call1 l j; calls l r (jb l.shm.buf :: a :: out)
/-- What SharedMemory() gives: an exception, or the name and the bytes; a new block has "more" bytes behind the size that is asked for. -/
def gopen (j : Json) : Except String Open := match j.getObjVal? "exc" with
  | .ok e => do let e ← gx e; return fun _ _ => .error e
  | _ => do
    let name ← gv (← j.getObjVal? "name"); let more ← gi (← j.getObjVal? "more"); let b ← Ha.gl gi (← j.getObjVal? "bytes")
    return fun _ n => .ok ⟨name, some (match n with | some n => List.replicate (n + more.toNat) 0 | none => b.map Int.toNat)⟩
def run (j : Json) : Except String Json := do
  let mk ← gopen (← j.getObjVal? "open")
  let (r, q) := slInit mk (← gseq (← j.getObjVal? "seq")) (← (← key j "name").mapM gv)
  let asked := toJson (q.map fun p => [jv p.1, toJson p.2])
  match r with
  | .error e => return Json.mkObj [("ok", toJson [jx e, asked])]
  | .ok l => return Json.mkObj [("ok", toJson ([toJson [toJson l.len, toJson l.offs, jv l.shm.name], asked, jb l.shm.buf] ++ (← calls l (← Ha.gl pure (← j.getObjVal? "calls")) [])))]

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Sm

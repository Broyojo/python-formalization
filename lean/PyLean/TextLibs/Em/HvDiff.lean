import PyLean.TextLibs.EmailDiff
import PyLean.TextLibs.Em.HvMsg
import PyLean.TextLibs.Em.HvAddr
import PyLean.TextLibs.Em.HvQuo
import PyLean.TextLibs.Em.HvDisp
import PyLean.TextLibs.Em.HvParam

/-! `emh.*` difftest cases, see difftest/textlibs_email_hv.py -/

namespace PyLean.TextLibs.Email

open Lean PyLean PyLean.Diff

def kvJ : KV → Json
  | .defs l => Json.arr (l.map defectJ).toArray
  | .tree t => tokJ t
  | .text s => strJ s
  | .num (some a) => avJ a
  | .pairs d => Json.arr (d.map fun x => Json.arr #[strJ x.1, strJ x.2]).toArray
  | _ => Json.null
def kwJ (k : Kw) : Json := Json.mkObj [("ok", Json.arr #[Json.arr (k.1.map fun x => Json.arr #[toJson x.1, kvJ x.2]).toArray, match k.2 with | some e => excJ e | none => Json.null])]
def optS (j : Json) : Except String (Option Str) := do if j == .null then return none else return some (← natsJ j)
def optJ : Option Str → Json | some s => strJ s | none => Json.null
def aexcJ : AExc → Json
  | .value m => Json.arr #[toJson "ValueError", strJ m]
  | .type m => Json.arr #[toJson "TypeError", strJ m]
  | .parser e => excJ e
  | .defect d => defectJ d
/-- `["val" | "ws" | "ewws", text]` or a list `["L", kids]` -/
def swTree : Nat → Json → Except String Tok
  | 0, _ => throw "deep"
  | n + 1, j => do
    let a := ← j.getArr?
    let x := a.getD 1 .null
    match ← (a.getD 0 .null).getStr? with
    | "val" => return .term .val (← natsJ x) "t" []
    | "ws" => return .term .ws (← natsJ x) "t" []
    | "ewws" => return .term .ewws (← natsJ x) "t" []
    | _ => return .node .plain "token-list" (← (← x.getArr?).toList.mapM (swTree n)) [] []
def cfOkB (k : Tok) : Bool := k.ty != "cfws" || (match k with | .node .cfws _ _ _ _ => true | _ => false)
/-- The precondition of DispLaw, which must hold for what the parsers make -/
def elOkB (k : Tok) : Bool := cfOkB k && k.kids.all cfOkB && (k.ty == "cfws" || !k.isList || (match k with
  | .node .cfws .. | .node .comment .. | .node .bareQuotedString .. | .node .localPart .. | .node .addrSpec .. | .node .displayName .. => false
  | _ => true))
def resJ : EPy Str → Json | .ok s => strJ s | .error e => Json.arr #[excJ e]
def runHv (fn : String) (j : Json) : Except String Json := do
  let cfg ← cfgJ j
  let v ← natsJ (← field j "v")
  let n := 8 * v.length + 64
  let d0 := (← (← (← field j "d0").getArr?).toList.mapM natsJ).map fun m => (⟨"HeaderDefect", m⟩ : Defect)
  match fn with
  | "emh.addr" =>
    let a := ← (← field j "args").getArr?
    match addrInit cfg n (← optS (a.getD 0 .null)) (← optS (a.getD 1 .null)) (← optS (a.getD 2 .null)) (← optS (a.getD 3 .null)) with
    | .ok (x, y, z) => return Json.mkObj [("ok", Json.arr #[optJ x, optJ y, optJ z])]
    | .error e => return Json.mkObj [("ok", Json.arr #[aexcJ e])]
  | "emh.sw" => match swFws (← swTree 50 (← field j "tree")) with
    | .ok (.is b) => return Json.mkObj [("ok", toJson b)]
    | .ok (.empty t) => return Json.mkObj [("ok", Json.arr #[toJson "self", strJ t.str])]
    | .error e => return Json.mkObj [("ok", excJ e)]
  | "emh.dn" =>
    let h := ← (← field j "how").getArr?
    let nameAddr := h.getD 0 .null == toJson true
    let clear := h.getD 1 .null == toJson true
    let cut ← (h.getD 2 .null).getNat?
    match (if nameAddr then getNameAddr cfg n v else getDisplayName cfg n v) with
    | .error e => return Json.mkObj [("ok", excJ e)]
    | .ok (t, _) => match (if nameAddr then t.kids.headD default else t) with
      | .node .displayName ty ks ds a =>
        let x := Tok.node .displayName ty (ks.drop cut) (if clear then [] else ds) a
        return Json.mkObj [("ok", Json.arr #[resJ (displayName x), resJ x.value, toJson (ks.all elOkB)])]
      | _ => return Json.mkObj [("ok", Json.null)]
  | "emh.vp" => match addrValueParser cfg n v with
    | .ok t => return Json.mkObj [("ok", tokJ t)]
    | .error e => return Json.mkObj [("ok", Json.arr #[excJ e])]
  | "emh.mv" => return kwJ (mvParse cfg n v d0)
  | "emh.un" => return kwJ (unstrParse cfg n v d0)
  | "emh.cte" => return kwJ (cteParse cfg n v d0)
  | "emh.ct" => return kwJ (paramParse parseContentTypeHeader cfg n v d0)
  | "emh.cd" => return kwJ (paramParse parseContentDispositionHeader cfg n v d0)
  | "emh.mid" => return kwJ (midParse cfg n v d0)
  | "emh.ref" => return kwJ (refParse cfg n v d0)
  | _ => throw "unknown"
end PyLean.TextLibs.Email

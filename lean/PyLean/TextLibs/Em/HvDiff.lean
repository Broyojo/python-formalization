import PyLean.TextLibs.EmailDiff
import PyLean.TextLibs.Em.HvMsg
import PyLean.TextLibs.Em.HvAddr
import PyLean.TextLibs.Em.HvQuo
import PyLean.TextLibs.Em.HvDisp
import PyLean.TextLibs.Em.HvParam
import PyLean.TextLibs.Em.HvAddrHd
import PyLean.TextLibs.Em.HvDate
import PyLean.TextLibs.Em.DecHead
import PyLean.TextLibs.Em.HdrEnc
import PyLean.TextLibs.Em.CompatFold
import PyLean.TextLibs.Em.SetCs
import PyLean.TextLibs.Em.ParseFeed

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
def ahJ : Ah.AKV → Json
  | .kv x => kvJ x
  | .groups l => Json.arr (l.map fun g => Json.arr #[optJ g.name, Json.arr (g.addrs.map fun a => Json.arr #[strJ a.name, strJ a.user, strJ a.domain]).toArray]).toArray
def ahAddr (j : Json) : Except String Ah.Addr := do
  let a ← j.getArr?
  return ⟨← natsJ (a.getD 0 .null), ← natsJ (a.getD 1 .null), ← natsJ (a.getD 2 .null)⟩
/-- `["addr", a]` or `["group", name, addresses]` -/
def ahItem (j : Json) : Except String Ah.Item := do
  let a ← j.getArr?
  if a.getD 0 .null == toJson "addr" then return .addr (← ahAddr (a.getD 1 .null)) else
  return .group ⟨← optS (a.getD 1 .null), ← (← (a.getD 2 .null).getArr?).toList.mapM ahAddr⟩
def dtJ (t : Dh.Dt) : Json := Json.arr #[toJson t.y, toJson t.mo, toJson t.d, toJson t.h, toJson t.mi, toJson t.s, match t.off with | some o => toJson o | none => Json.null]
def dhJ : Dh.DKV → Json
  | .kv x => kvJ x
  | .dt t => dtJ t
/-- decode_header: the pairs, a str as `["s", text]`; `codec` holds what `_encode` gave for a text and a charset -/
def dhPairs (j : Json) : Except String Json := do
  let l ← (← (← field j "codec").getArr?).toList.mapM fun x => do
    let a ← x.getArr?
    let k := (← natsJ (a.getD 0 .null), ← natsJ (a.getD 1 .null))
    let o := a.getD 2 .null
    match o with
    | .str m => pure (k, (Except.error (PyExc.valueError m) : Except PyExc (List Nat)))
    | o => pure (k, .ok (← natsJ o))
  let codec := fun s c => ((l.find? (·.1 = (s, c))).map (·.2)).getD (.error (.valueError "no codec"))
  let a ← match field j "chunks" with
    | .ok (.arr cs) => return ← (do
        let cs ← cs.toList.mapM fun x => do let a ← x.getArr?; pure ((← natsJ (a.getD 0 .null)), (← natsJ (a.getD 1 .null)))
        pure (out (Em.Dec.decodeHeader codec (.header cs))))
    | _ => pure (Em.Dec.Arg.text (← natsJ (← field j "v")))
  return out (Em.Dec.decodeHeader codec a)
where
  out : Except Em.Dec.Err (List (Em.Dec.Word × Option Str)) → Json
    | .ok l => Json.mkObj [("ok", Json.arr (l.map fun q => Json.arr #[(match q.1 with | .str t => Json.arr #[toJson "s", strJ t] | .bytes (some d) => Json.arr #[toJson "b", strJ d] | .bytes none => Json.null), optJ q.2]).toArray)]
    | .error (.parse m) => Json.mkObj [("ok", Json.arr #[toJson "HeaderParseError", toJson m])]
    | .error (.other (.valueError m)) => Json.mkObj [("ok", toJson m)]
    | .error _ => Json.mkObj [("ok", toJson "other")]
/-- Header.encode; `enc` holds what `_encode` gave for a text and a codec -/
def csetsJ (j : Json) : Except String (List Em.Enc.Chunk) := do
  let tab ← (← (← field j "enc").getArr?).toList.mapM fun x => do
    let a ← x.getArr?
    pure ((← natsJ (a.getD 0 .null), ← natsJ (a.getD 1 .null)), a.getD 2 .null)
  let get := fun (cs t : Str) => ((tab.find? (·.1 = (t, cs))).map (·.2)).getD .null
  let look := fun (cs t : Str) => match natsJ (get cs t) with | .ok b => b | .error _ => [999]
  let bad := fun (cs t : Str) => match get cs t with | .str m => some (PyExc.valueError m) | _ => none
  let cs ← (← (← field j "chunks").getArr?).toList.mapM fun x => do
    let a ← x.getArr?
    let n ← natsJ (a.getD 1 .null)
    let o ← natsJ (a.getD 2 .null)
    let c ← natsJ (a.getD 3 .null)
    pure (← natsJ (a.getD 0 .null), (⟨n, o, c, (a.getD 4 .null).getNat?.toOption, bad c, look c, look o⟩ : Em.Enc.Cset))
  return cs
def heJ (j : Json) : Except String Json := do
  let cs ← csetsJ j
  let r := Em.Enc.headerEncode ⟨cs, ← (← field j "hl").getNat?, ← (← field j "own").getInt?, ← natsJ (← field j "ws"), ← natsJ (← field j "splits"), (← field j "max").getInt?.toOption, ← natsJ (← field j "sep")⟩
  let l := Json.arr (r.1.map fun q => Json.arr #[strJ q.1, strJ q.2.name]).toArray
  return Json.mkObj [("ok", Json.arr #[l, match r.2 with | .ok v => strJ v | .error (.embedded v) => Json.arr #[toJson "embedded", strJ v] | .error (.codec (.valueError m)) => toJson m | .error _ => Json.null])]
/-- Compat32._fold -/
def cfJ (j : Json) : Except String Json := do
  let v ← match field j "chunks" with
    | .ok _ => pure (Em.Cf.Value.header ⟨← csetsJ j, ← (← field j "hl").getNat?, ← (← field j "own").getInt?, ← natsJ (← field j "ws")⟩)
    | _ => pure (Em.Cf.Value.text (← natsJ (← field j "v")))
  let r := Em.Cf.compatFold ⟨← natsJ (← field j "name"), v, (← field j "sanitize") == toJson true, (← field j "max").getInt?.toOption, ← natsJ (← field j "sep")⟩
  let l := match r.1 with | some l => Json.arr (l.map fun q => Json.arr #[strJ q.1, strJ q.2.name]).toArray | none => Json.null
  let x := match r.2 with
    | .ok v => strJ v
    | .error (.embedded v) => Json.arr #[toJson "embedded", strJ v]
    | .error (.codec (.valueError m)) => toJson m
    | .error (.codec e) => Json.arr #[toJson e.className, toJson e.message]
  return Json.mkObj [("ok", Json.arr #[l, x])]
/-- Message.set_charset; `prm` is what get_params gives for the Content-Type, `enc` what the payload gives in the output charset -/
def scV (j : Json) : Except String CoreLibs.ValMod.V := match j with
  | .null => return .none
  | .arr a => do
    if a.size = 3 ∧ (a.getD 0 .null matches .arr _ | .null) then return .tup [← scO (a.getD 0 .null), ← scO (a.getD 1 .null), ← scO (a.getD 2 .null)] else return .str (← natsJ j)
  | _ => throw "value"
where scO (j : Json) : Except String CoreLibs.ValMod.V := do if j == .null then return .none else return .str (← natsJ j)
def scJ (j : Json) : Except String Json := do
  let pairs := fun (k : String) => do (← (← field j k).getArr?).toList.mapM fun x => do let a ← x.getArr?; pure (← natsJ (a.getD 0 .null), a.getD 1 .null)
  let hs ← (← pairs "heads").mapM fun q => do pure (q.1, ← natsJ q.2)
  let prm ← (← pairs "prm").mapM fun q => do pure (q.1, ← scV q.2)
  let pay ← match ← field j "pay" with | .null => pure Em.Sc.Pay.none | .arr a => pure (Em.Sc.Pay.text (← natsJ (.arr a))) | x => pure (Em.Sc.Pay.parts (← x.getNat?))
  let arg ← match ← field j "cs" with
    | .null => pure none
    | .str m => pure (some (Except.error (PyExc.named "CharsetError" m)))
    | x => do
      let a ← x.getArr?
      let r ← match a.getD 3 .null with
        | .arr b => if b.size = 2 ∧ (b.getD 0 .null matches .str _) then pure (Except.error (PyExc.named (← (b.getD 0 .null).getStr?) (← (b.getD 1 .null).getStr?))) else pure (Except.ok (← natsJ (.arr b)))
        | _ => pure (.ok [])
      pure (some (.ok (⟨← natsJ (a.getD 0 .null), ← natsJ (a.getD 1 .null), (a.getD 2 .null).getNat?.toOption, fun _ => r⟩ : Em.Sc.Ch)))
  let r := Em.Sc.setCharset ⟨fun _ => [], fun _ => [], fun _ => [], fun _ _ => prm, fun _ => [], fun _ => none⟩ ⟨hs, pay, none⟩ arg
  let e := match r.1 with
    | .ok _ => Json.null
    | .error (.py e) => Json.arr #[toJson e.className, toJson e.message]
    | .error (.params (.exc n l)) => Json.arr #[toJson n, Json.arr (l.map fun v => match v with | .str t => strJ t | _ => Json.null).toArray]
    | .error (.params _) => toJson "params"
  let p := match r.2.pay with | .none => Json.null | .text t => strJ t | .parts n => toJson n
  return Json.mkObj [("ok", Json.arr #[e, Json.arr (r.2.heads.map fun h => Json.arr #[strJ h.1, strJ h.2]).toArray, p, match r.2.charset with | some c => strJ c.inp | none => Json.null])]
/-- FeedParser on the lines of a text; `info` says what the message asks of its headers -/
def pgEv : Em.Hd.Ev → Json
  | .raw n v => Json.arr #[toJson "raw", strJ n, strJ v] | .defect c l => Json.arr #[toJson "defect", toJson c, strJ l]
  | .unix l => Json.arr #[toJson "unix", strJ l] | .unread _ => Json.null
partial def pgMsg : Em.Pg.Msg → Json
  | .mk evs dig _ ds t ps p q =>
    let o := fun (x : Option (List Nat)) => match x with | none => Json.null | some t => strJ t
    let raws := evs.filter fun e => match e with | .raw .. => true | _ => false
    let unix := evs.filter fun e => match e with | .unix .. => true | _ => false
    let dfs := evs.filterMap fun e => match e with | .defect c _ => some (toJson c) | _ => none
    let d2 := ds.map fun d => toJson (match d with | .missingSeparator => "MissingHeaderBodySeparatorDefect" | .noBoundary => "NoBoundaryInMultipartDefect" | .badCte => "InvalidMultipartContentTransferEncodingDefect" | .noStart => "StartBoundaryNotFoundDefect" | .noClose => "CloseBoundaryNotFoundDefect")
    let (d0, d2) := if ds.head? = some .missingSeparator then (d2.take 1, d2.drop 1) else ([], d2)
    Json.arr #[Json.arr (raws.map pgEv).toArray, Json.arr (unix.map pgEv).toArray, toJson dig, Json.arr (d0 ++ dfs ++ d2).toArray, if ps.isEmpty then o t else Json.arr (ps.map pgMsg).toArray, o p, o q]
def pgJ (j : Json) : Except String Json := do
  let lines ← (← (← field j "lines").getArr?).toList.mapM fun f => do (← f.getArr?).toList.mapM natsJ
  let tab ← (← (← field j "info").getArr?).toList.mapM fun x => do
    let a ← x.getArr?
    let k : Em.Pg.Kind := match a.getD 1 .null with | .str "d" => .delivery | .str "m" => .message | .str "x" => .multi | _ => .other
    let b ← match a.getD 3 .null with | .null => pure none | b => do pure (some (← natsJ b))
    pure ((a.getD 0 .null).compress, (⟨k, a.getD 2 .null == Json.bool true, b, a.getD 4 .null == Json.bool true⟩ : Em.Pg.Info))
  let I := fun dig (evs : List Em.Hd.Ev) =>
    let key := (Json.arr #[toJson dig, Json.arr ((evs.filter fun e => match e with | .raw .. => true | _ => false).map pgEv).toArray]).compress
    ((tab.find? (·.1 == key)).map (·.2)).getD ⟨.other, false, none, false⟩
  match Em.Pg.feedParse I ((← field j "only") == Json.bool true) lines with | some m => return Json.mkObj [("ok", pgMsg m)] | none => return toJson "none"
def runHv (fn : String) (j : Json) : Except String Json := do
  let cfg ← cfgJ j
  let v ← natsJ (← field j "v")
  let n := 8 * v.length + 64
  let d0 := (← (← (← field j "d0").getArr?).toList.mapM natsJ).map fun m => (⟨"HeaderDefect", m⟩ : Defect)
  match fn with
  | "emh.dh" => dhPairs j
  | "emh.he" => heJ j
  | "emh.cf" => cfJ j
  | "emh.sc" => scJ j
  | "emh.pg" => pgJ j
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
  | "emh.ah" =>
    let h ← (← field j "how").getStr?
    let l ← (← (← field j "items").getArr?).toList.mapM ahItem
    let a ← match h, l with | "text", _ => pure (Ah.AVal.text v) | "one", [i] => pure (Ah.AVal.one i) | "many", l => pure (Ah.AVal.many l) | _, _ => throw "how"
    let k := Ah.ahParse cfg (n + 40 * l.length + 200) a d0
    return Json.mkObj [("ok", Json.arr #[Json.arr (k.1.map fun x => Json.arr #[toJson x.1, ahJ x.2]).toArray, match k.2 with | some e => aexcJ e | none => Json.null])]
  | "emh.date" =>
    let a := field j "date"
    let v ← match a with
      | .ok (.arr l) =>
        let i (k : Nat) : Except String Int := (l.getD k .null).getInt?
        let t : Dh.Dt := ⟨← i 0, ← i 1, ← i 2, ← i 3, ← i 4, ← i 5, (i 6).toOption⟩
        if t.Ok then pure (Dh.DVal.dt t) else throw "no datetime"
      | .ok (.str _) => pure Dh.DVal.none
      | _ => pure (Dh.DVal.text v)
    let k := Dh.dhParse cfg (n + 400) v d0
    return Json.mkObj [("ok", Json.arr #[Json.arr (k.1.map fun x => Json.arr #[toJson x.1, dhJ x.2]).toArray, match k.2 with | some e => excJ e | none => Json.null])]
  | "emh.mid" => return kwJ (midParse cfg n v d0)
  | "emh.ref" => return kwJ (refParse cfg n v d0)
  | _ => throw "unknown"
end PyLean.TextLibs.Email

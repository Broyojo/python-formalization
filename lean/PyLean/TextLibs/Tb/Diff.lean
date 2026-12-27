import PyLean.DiffCore
import PyLean.TextLibs.HtmlDiff
import PyLean.TextLibs.Tb.Calls
import PyLean.TextLibs.Tb.Lev
import PyLean.TextLibs.Tb.FramesLaw
import PyLean.TextLibs.Tb.Suggest
import PyLean.TextLibs.Tb.Syntax
import PyLean.TextLibs.Tb.Init
import PyLean.TextLibs.Tb.TypoLaw
import PyLean.TextLibs.Tb.Tape

/-! `tb.*` difftest cases, see difftest/textlibs_traceback.py: a body with its arguments, in the world of Tape.lean. The answer is the outcome and the log. -/

namespace PyLean.TextLibs.Tb

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli Tp
open PyLean.TextLibs.Html (nats decRaise)

def jInts (j : Json) : List Int := ((j.getArr?.toOption.getD #[]).toList.map fun x => x.getInt?.toOption.getD 0)
def jList (j : Json) : List Json := (j.getArr?.toOption.getD #[]).toList
def fld (j : Json) (k : String) : Json := (j.getObjVal? k).toOption.getD .null
def jT (j : Json) : T := (jInts j).map Int.toNat
def jItem (j : Json) : Item where
  raise := match j.getObjVal? "raise" with | .ok e => some ((decRaise e).toOption.getD .modelFuel) | _ => none
  o := jInts (fld j "o")
  c := (j.getObjVal? "c").toOption.map jInts
  x := (j.getObjVal? "x").toOption.map jInts
  m := (j.getObjVal? "m").toOption.map jInts
  b := (fld j "b").getBool?.toOption.getD false
  i := (fld j "i").getInt?.toOption.getD 0
  t := jT (fld j "t")
  stop := (fld j "stop").getBool?.toOption.getD false
def outJ {α : Type} (enc : α → Json) (r : Out PyExc St α) : Json :=
  toJson [match r.1 with | .ok a => enc a | .error e => toJson [e.className, e.message], toJson (r.2.log.map fun p => toJson [toJson p.1, toJson p.2])]

/-- What the difftest does with a value that a generator gives. -/
def yl (v : V) : M St Unit := do let _ ← op "yield" [v]

/-- What `unicodedata` says of the characters of a case, and the graphemes of its line. -/
def jUni (j : Json) : Uni :=
  let l := (jList (fld j "uni")).map fun p => (p.getArr?.toOption.getD #[]).toList
  let at_ (c k : Nat) : Json := ((l.find? fun p => (p.getD 0 .null).getNat?.toOption = some c).getD []).getD k .null
  { combining := fun c => (at_ c 1).getBool?.toOption.getD false, category := fun c => (at_ c 2).getStr?.toOption.getD "", width := fun c => (at_ c 3).getStr?.toOption.getD "",
    graphemes := fun t => if t = jT (fld j "line") then (jList (fld j "graphemes")).map jT else [] }
def jVal (j : Json) : Val :=
  let py {α : Type} (k : String) (f : Json → α) : Py α := match (fld j k).getObjVal? "raise" with | .ok e => .error ((decRaise e).toOption.getD .modelFuel) | _ => .ok (f (fld j k))
  { truth := py "truth" fun x => x.getBool?.toOption.getD false, text := py "text" jT }
def jOpt {α : Type} (f : Json → α) (j : Json) : Option α := match j with | .null => none | j => some (f j)
def jOff (j : Json) : OffV := match j with | .null => .none | .str _ => .other | j => .int (j.getInt?.toOption.getD 0)
def jText (j : Json) : TextV := match j with | .null => .other | j => .str (jT j)
def jSyn (j : Json) : SynErr :=
  { filename := jOpt jVal (fld j "filename"), lineno := jOpt jT (fld j "lineno"), endLineno := jOpt jT (fld j "end_lineno"), text := jText (fld j "text"), offset := jOff (fld j "offset"),
    endOffset := jOff (fld j "end_offset"), msg := jVal (fld j "msg") }

def jSpan (j : Json) : Span := match jInts j with | [a, b, c, d] => ⟨a, b, c, d⟩ | _ => ⟨0, 0, 0, 0⟩
def jExpr (j : Json) : ExprK := match (fld j "k").getStr?.toOption.getD "" with
  | "binop" => .binop (jSpan (fld j "a")) (jSpan (fld j "b"))
  | "subscript" => .subscript (jSpan (fld j "a"))
  | "call" => .call (jSpan (fld j "a")) ((fld j "named").getBool?.toOption.getD false)
  | _ => .other
def jStmt (j : Json) : Stmt :=
  let e := jExpr (fld j "e"); let w := jSpan (fld j "at")
  match (fld j "s").getStr?.toOption.getD "" with
  | "expr" => .expr e w | "ret" => .ret e w | "assign" => .assign ((jList (fld j "targets")).map fun b => b.getBool?.toOption.getD false) e w | _ => .other
def jParse (j : Json) : Parse := fun _ => match j.getObjVal? "raise" with | .ok e => .error ((decRaise e).toOption.getD .modelFuel) | _ => .ok ((jList j).map jStmt)
/-- A table from texts to what a parameter gives for them. -/
def look (j : Json) (t : T) : Json := (((jList j).map jList).find? fun p => jT (p.getD 0 .null) = t).elim .null (·.getD 1 .null)
def jFrame (j : Json) : FrameV :=
  let i (k : String) := (fld j k).getInt?.toOption
  { filename := jT (fld j "filename"), name := jT (fld j "name"), lineno := i "lineno", endLineno := i "end_lineno", colno := i "colno", endColno := i "end_colno",
    original := jT (fld j "original"), dedented := jOpt jT (fld j "dedented"), line := jT (fld j "line"),
    locals_ := (jList (fld j "locals")).map fun p => let l := (jList p).map jT; (l.getD 0 [], l.getD 1 []) }
/-- An outcome of a parameter: `{"raise": ...}` or a value. -/
def jPy {α : Type} (f : Json → α) (j : Json) : Py α := match j.getObjVal? "raise" with | .ok e => .error ((decRaise e).toOption.getD .modelFuel) | _ => .ok (f j)
def jTok (j : Json) : Tok :=
  let l := jList j; let i (k : Nat) := ((l.getD k .null).getInt?.toOption).getD 0
  ⟨((l.getD 0 .null).getBool?.toOption).getD false, jT (l.getD 1 .null), i 2, (i 3).toNat, i 4, (i 5).toNat, jT (l.getD 6 .null)⟩
def jTools (j : Json) : Tools :=
  { keywords := (jList (fld j "keywords")).map jT, suggest := match fld j "suggest" with | .null => none | t => some fun x => jPy (jOpt jT) (look t x),
    close := fun x => jPy (fun l => (jList l).map jT) (look (fld j "close") x), read := fun x => jOpt jT (look (fld j "files") x), compile := fun x => jPy (fun _ => ()) (look (fld j "compile") x),
    tokens := fun x => let t := look (fld j "tokens") x; ((jList (fld t "l")).map jTok, match t.getObjVal? "raise" with | .ok e => (decRaise e).toOption | _ => none) }
def jTypo (j : Json) : TypoIn :=
  { isSyntax := (fld j "is").getBool?.toOption.getD false, msg := jT (fld j "msg"),
    info := jOpt (fun m => let l := jList m; (((l.getD 0 .null).getInt?.toOption).getD 0, ((l.getD 1 .null).getInt?.toOption).getD 0, jOpt jT (l.getD 2 .null))) (fld j "info"),
    lineno := (fld j "lineno").getInt?.toOption, filename := jOpt jT (fld j "filename"), text := jOpt jT (fld j "text") }
def jAnchors (j : Json) : Option Anchors := match j with | .null => none | j => match jInts j with | [a, b, c, d] => some ⟨a, b, c, d⟩ | _ => none
def cls {α : Type} [ToJson α] (r : Py α) : Json := match r with | .ok x => toJson x | .error e => toJson e.className

private def ok (j : Json) : Json := Json.mkObj [("ok", j)]

def run (fn : String) (j : Json) : Except String Json := do
  let s : St := { tape := (jList (fld j "tape")).map jItem }
  let args := jList (fld j "args")
  let o (i : Nat) : Opt V := match args.getD i .null with | .null => none | x => some (jInts x)
  let v (i : Nat) : V := (o i).getD []
  let oV (m : M St V) := ok (outJ (fun v => toJson v) (m s))
  let oU (m : M St Unit) := ok (outJ (fun _ => Json.null) (m s))
  let n := s.tape.length + 2
  let stand : Stand V → Json := fun | .self => "self" | .text t => toJson t | .other o => toJson [o]
  match (fn.drop 3).toString with
  | "stand" => return ok (toJson [stand (standGetattr (v 0)), stand (standGetitem (v 0)), stand (standFormat (v 0)), stand (standStr (O := V)), stand (standAdd (v 0)), toJson sentinelRepr])
  | "getTheme" => return oV (safeGetTheme tW [9, 6] (o 0) (o 1))
  | "canColorize" => return oV (safeCanColorize tW (o 0))
  | "printList" => return oU (printList tW n (v 0) (o 1))
  | "formatList" => return oV (formatList tW (v 0))
  | "printTb" => return oU (printTb tW (v 0) (o 1) (o 2))
  | "formatTb" => return oV (formatTb tW (v 0) (o 1))
  | "extractTb" => return oV (extractTb tW (v 0) (o 1))
  | "parse" => return ok (outJ (fun p => toJson [p.1, p.2]) (parseValueTb tW (v 0) (v 1) (v 2) s))
  | "printException" => return oU (printException tW (v 0) (o 1) (o 2) (o 3) (o 4) (o 5) (o 6))
  | "bltin" => return oV (printExceptionBltin tW (v 0) (o 1))
  | "formatException" => return oV (formatException tW (v 0) (o 1) (o 2) (o 3) (o 5) (o 6))
  | "formatOnly" => return oV (formatExceptionOnly tW (v 0) (o 1) (o 2) (o 3))
  | "safeString" => return oV (safeString tW [9, 1] (v 0) (jT (fld j "what")) (o 1))
  | "finalLine" => return ok (outJ (fun t : T => toJson t) (formatFinalExcLine tW (v 0) (v 1) (o 2) (o 3) s))
  | "printExc" => return oU (printExc tW (o 0) (o 1) (o 2) (v 3))
  | "formatExc" => return oV (formatExc tW (o 0) (o 1))
  | "printLast" => return oU (printLast tW (o 0) (o 1) (o 2))
  | "printStack" => return oU (printStack tW (o 0) (o 1) (o 2))
  | "formatStack" => return oV (formatStack tW (o 0) (o 1))
  | "extractStack" => return oV (extractStack tW (o 0) (o 1))
  | "clear" => return oU (clearFrames tW n (v 0))
  | "fromException" => return oV (fromException tW (v 0) (v 1) ((jList (fld j "rest")).map jInts) (v 2))
  | "print" => return oU (tePrint tW n (v 0) (o 1) (o 2) (o 3))
  | "frameInit" => return oU (frameInit tW n (v 0) { filename := v 1, lineno := v 2, name := v 3, lookupLine := o 4, locals := o 5, line := o 6, endLineno := o 7, colno := o 8, endColno := o 9, code := o 10 })
  | "frameEq" => return oV (frameEq tW (v 0) (v 1))
  | "frameGetitem" => return oV (frameGetitem tW (v 0) (v 1))
  | "frameIter" => return oV (frameIter tW (v 0))
  | "frameRepr" => return ok (outJ (fun t : T => toJson t) (frameRepr tW (v 0) s))
  | "frameLen" => return ok (toJson (frameLen (v 0)))
  | "setLines" => return oU (setLines tW n (v 0))
  | "originalLines" => return oV (originalLines tW (v 0))
  | "dedentedLines" => return oV (dedentedLines tW (v 0))
  | "line" => return oV (frameLine tW (v 0))
  | "walkStack" => return oU (do let f ← walkStack tW (v 0); yl [4, 77]; walkStackGen tW n yl f)
  | "walkTb" => return oU (walkTb tW n yl (v 0))
  | "walkFull" => return oU (walkFull tW n yl (v 0))
  | "position" => return oV (codePosition tW (v 0) (v 1))
  | "extract" => return oU (do let _ ← extract tW (v 0) (v 1) (o 2) (o 3) (o 4); extendedGen tW n yl (v 1))
  | "extractExt" => return oV (extractExt tW n (v 0) (v 1) (o 2) (o 3) (o 4))
  | "fromList" => return oV (fromList tW n (v 0))
  | "stackFormat" => return oV (stackFormat tW n (v 0) (o 1))
  | "ctxInit" => return oU (ctxInit tW (v 0))
  | "ctxIndent" => return oV (ctxIndent tW (v 0))
  | "emit" => return oU (ctxEmit tW n yl (v 0) (v 1) (o 2))
  | "note" => return oU (formatNote tW n yl (v 0) (v 1) (v 2))
  | "excType" => return oV (excType tW (v 0))
  | "excTypeStr" => return oV (excTypeStr tW (v 0))
  | "loadLines" => return oU (loadLines tW n (v 0))
  | "teEq" => return oV (teEq tW (v 0) (v 1))
  | "teStr" => return oV (teStr tW (v 0))
  | "isLazy" => return oV (do return tW.bool (← isLazy tW (v 0) (v 1)))
  | "nested" => return oV (checkNested tW n (v 0) (v 1) (v 2))
  | "hint" => return oV (crossHint tW (v 0) (((v 1).drop 1).map Int.toNat))
  | "safeDir" => return oV (safeDir tW n (v 0))
  | "compute" => return oV (computeSuggestion tW n (v 0) (v 1) (v 2))
  | "findExt" => return oV (findIncompatible tW n (v 0))
  | "onlyGen" => return oU (formatOnlyGen tW n yl (v 0) (o 1) (o 2) ((v 3).getD 1 0).toNat)
  | "formatGen" => return oU (formatGen tW n yl (v 0) (o 1) (o 2) (o 3))
  | "init" => return oU (teInit tW [9, 5] n { stk := v 0, ty := v 1, value := v 2, tb := v 3, limit := o 4, lookup := o 5, capture := o 6, compact := o 7, width := o 8, depth := o 9, save := o 10, seen := o 11 })
  | "anchors" => return ok (cls ((extractAnchors (jParse (fld j "parse")) (jT (fld j "seg"))).map (Option.map fun a => [a.leftLine, a.leftCol, a.rightLine, a.rightCol])))
  | "show" => return ok (cls (shouldShow (jParse (fld j "parse")) ((fld j "start").getInt?.toOption.getD 0) ((fld j "stop").getInt?.toOption.getD 0) ((jList (fld j "all")).map jT) (jAnchors (fld j "anchors"))))
  | "frameText" =>
    let theme (k : String) : FTheme := let th := (jList (fld j k)).map jT; ⟨th.getD 0 [], th.getD 1 [], th.getD 2 [], th.getD 3 [], th.getD 4 [], th.getD 5 []⟩
    let u := { jUni j with graphemes := fun t => (jList (look (fld j "graph") t)).map jT }
    return ok (cls (frameText u (fun t => jParse (look (fld j "table") t) t) (fun b => theme (if b = true then "theme" else "plain"))
      ((fld j "color").getBool?.toOption.getD false) (jFrame j)))
  | "typos" => return ok (cls ((findTypos (jTools j) (jTypo j)).map (Option.map fun f => toJson [toJson f.text, toJson f.offset, toJson f.endOffset, toJson f.lineno, toJson f.endLineno, toJson f.msg])))
  | "byte" => return ok (match byteOffset (jT (fld j "line")) (fld j "offset").getInt?.toOption with | .ok n => toJson n | .error e => toJson e.className)
  | "width" =>
    let u := jUni j; let l := jT (fld j "line")
    return ok (toJson [toJson (strWidth u (l.headD 0)), toJson (wlen u l), toJson (displayWidth u l none), toJson (displayWidth u l (some ((fld j "offset").getInt?.toOption.getD 0))),
      toJson ((zipWidth u l ((jList (fld j "carets")).map jT)).map fun p => [p.1, p.2])])
  | "syntax" =>
    let th := (jList (fld j "theme")).map jT
    let typos : SynErr → Option PyExc × SynErr := match fld j "typos" with
      | .null => fun e => (none, e)
      | t => fun _ => (match t.getObjVal? "raise" with | .ok e => some ((decRaise e).toOption.getD .modelFuel) | _ => none, jSyn t)
    let r := formatSyntax (jUni j) ⟨th.getD 0 [], th.getD 1 [], th.getD 2 [], th.getD 3 [], th.getD 4 [], th.getD 5 []⟩ ((fld j "color").getBool?.toOption.getD false) typos (jT (fld j "stype")) (jSyn j, [])
    return ok (toJson [toJson r.2.2, match r.1 with | .ok _ => .null | .error e => toJson e.className])
  | "repeat" => return ok (toJson (rest tW (fun f => f) (fun f => f) (fun f => f) (fun f => str (f.map Int.toNat)) ([0], [0], [0]) 0 (jList (fld j "frames") |>.map fun k => jInts (toJson [toJson (4 : Nat), k]))))
  | "limit" =>
    let l := List.range ((fld j "n").getNat?.toOption.getD 0)
    let t := (fld j "tb").getInt?.toOption
    let first (t : Option Int) := match t with | some t => l.take t.toNat | none => l
    return ok (toJson (match fld j "limit" with
      | .null => first t
      | .str _ => match t with
        | some t => if t.toNat ≤ l.length then l.drop (l.length - t.toNat) else l.drop (l.length - (t.toNat - l.length))
        | none => l
      | n => let n := n.getInt?.toOption.getD 0; if 0 ≤ n then l.take n.toNat else l.drop (l.length - (-n).toNat)))
  | "lev" =>
    let low := (jList (fld j "lower")).map fun p => match jList p with | [a, b] => ((jInts (toJson [a])).headD 0 |>.toNat, jT b) | _ => (0, [])
    let lower := fun c => ((low.find? (·.1 = c)).map (·.2)).getD [c]
    let a := jT (fld j "a"); let b := jT (fld j "b")
    return ok (toJson [levenshtein lower a b ((fld j "max").getInt?.toOption.getD 0), subCost lower (a.headD 0) (b.headD 0), if a.length ≤ 6 ∧ b.length ≤ 6 then E lower a b else 0])
  | f => throw s!"unknown fn tb.{f}"
end PyLean.TextLibs.Tb

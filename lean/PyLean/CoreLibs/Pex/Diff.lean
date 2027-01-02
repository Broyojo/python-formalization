import PyLean.DiffCore
import PyLean.CoreLibs.Pex.Model

/-! Difftest of Pex, difftest/corelibs_pex.py. In a case of the first kind the answers of the stand-ins come in the order of the calls, and an object is named by its label; "s" with numbers is a text. In a case of the kind `real` the files collect what is written. -/

namespace PyLean.CoreLibs.Pex.Diff
open Lean PyLean PyLean.Diff
structure Ans where
  obj : String
  num : Int
  exc : Option String
structure Out where
  log : List String
  rest : List Ans
  /-- the tracebacks that are set in this case -/
  tbs : List (String × String) := []
  written : Str := []
  lost : Nat := 0
  writes : Nat := 0
structure Known where
  isExc : Bool := false
  isTb : Bool := false
  is : List Bool := []
  typ : String := ""
  name : Str := []
  tb : Option String := none
  cause : Option String := none
  context : Option String := none
  suppress : Bool := false
  callable : Bool := false
  int : Option Int := none
  text : Option Str := none
abbrev D := St String Out
def opt (t : String) : Option String := if t = "NULL" then none else some t
def s' (x : Option String) : String := x.getD "NULL"
def text? (t : String) : Option Str := match t.toList with
  | ['s'] => some []
  | 's' :: c :: l => if c.isDigit then some (((String.ofList (c :: l)).splitOn ",").map fun x => x.toNat!) else none
  | _ => none
def hexed (t : Str) : String := "s" ++ ",".intercalate (t.map toString)
def showV : Val String → String | .text t => hexed t | .obj o => o
def tell (name : String) (args : List String) (s : Out) : Out := { s with log := s.log ++ [s!"{name}({" ".intercalate args})"] }
def ask (name : String) (args : List String) (s : D) : Ans × D :=
  let (a, rest) : Ans × List Ans := match s.out.rest with | a :: l => (a, l) | [] => (⟨"NULL", 0, some "no more answers"⟩, [])
  (a, { s with exc := a.exc, out := { tell name (args ++ [s' s.exc]) s.out with rest := rest } })
def handler : Handler := fun fn j => some do
  let arr (j : Json) := do pure (← j.getArr?).toList
  let get (k : String) := j.getObjVal? k
  let str (k : String) := do (← get k).getStr?
  let infos : List (String × Known) ← (← arr (← get "infos")).mapM fun p => do
    let p ← p.getArr?
    let b (i : Nat) : Bool := p[i]!.getBool?.toOption.getD false
    let t (i : Nat) : Option String := p[i]!.getStr?.toOption
    pure (← p[0]!.getStr?, { isExc := b 1, isTb := b 2, is := [b 3, b 4, b 5, b 6], typ := (t 7).getD "", name := ((t 8).bind text?).getD [], tb := t 9, cause := t 10, context := t 11, suppress := b 12, callable := b 13, int := (t 14).bind String.toInt?, text := (t 15).bind text? })
  let known (o : String) : Known := (infos.lookup o).getD {}
  let inspect := (← (← get "inspect").getInt?) ≠ 0
  let truth (name : String) (args : List String) (s : D) : Bool × D := let r := ask name args s; (r.1.num ≠ 0, r.2)
  let object (name : String) (args : List String) (s : D) : Option String × D := let r := ask name args s; (opt r.1.obj, r.2)
  let look (name : String) (args : List String) (s : D) : Got String × D := let r := ask name args s; (if r.1.num < 0 then .bad else match opt r.1.obj with | none => .missing | some o => .found o, r.2)
  let W : World String Out := {
    try_ := fun c s => match c with
      | .writeString t f => truth "writestring" [hexed t, f] s
      | .write v f => truth "write" [showV v, f] s
      | .print v => truth "print" [v] s
      | .setSys k v => truth "setsys" [hexed k, v] s
      | .audit a b c d => truth "audit" [a, b, c, d] s
      | .flush f => truth "flush" [f] s
      | .traceback t h f => truth "traceback" [t, hexed h, f] s
      | .enter t => truth "enter" [hexed t] s
      | .newSet => truth "newset" [] s
      | .idOf v => truth "idof" [v] s
      | .add v => truth "add" [v] s
      | .contains v => truth "contains" [v] s
    call := fun c s => match c with
      | .attr o k => object "attr" [o, hexed k] s
      | .hook h a b c => object "hook" [h, a, b, c] s
      | .one f v => object "one" [f, v] s
      | .import_ m n => object "import" [hexed m, hexed n] s
      | .qualname t => object "qualname" [t] s
      | .str o => object "str" [o] s
    look := fun c s => match c with
      | .sys k => look "sys" [hexed k] s
      | .attr o k => look "optattr" [o, hexed k] s
    eff := fun c s => match c with
      | .flushStdout => tell "fflush" ["stdout"] s
      | .flushStderr => tell "fflush" ["stderr"] s
      | .cstderr t => tell "cstderr" [hexed t] s
      | .sysStderr t => tell "sysstderr" [hexed t] s
      | .dump v => tell "dump" [s' v] s
      | .setTraceback v t => { tell "settraceback" [v, t] s with tbs := (v, t) :: s.tbs }
      | .unraisable e t => tell "unraisable" [s' e, hexed t] s
      | .leave => tell "leave" [] s
    strOf := fun v s => let r := ask "strof" [showV v] s; ((opt r.1.obj).map fun o => ((text? o).getD ((known o).text.getD [])), r.2)
    none_ := "None"
    intOf := fun o => (known o).int
    textOf := fun o => (known o).text
    isExc := fun o => (known o).isExc
    isTb := fun o => (known o).isTb
    isA := fun c o => (known o).is.getD (match c with | .keyboardInterrupt => 0 | .systemExit => 1 | .runtimeError => 2 | .memoryError => 3) false
    typeOf := fun o _ => (known o).typ
    nameOf := fun o _ => (known o).name
    callable := fun o _ => (known o).callable
    tb := fun o s => (s.tbs.lookup o).or (known o).tb
    cause := fun o _ => (known o).cause
    context := fun o _ => (known o).context
    suppress := fun o _ => (known o).suppress
    inspect := fun _ => inspect }
  let args ← (← get "args").getArr?
  let arg (i : Nat) : String := (args[i]!.getStr?).toOption.getD "NULL"
  let n ← (← get "n").getInt?
  let strs (l : List String) : Except String Json := pure (Json.mkObj [("ok", .arr (l.toArray.map .str))])
  let deep : Rec String Out := fun _ _ s => (-5, s)
  if fn = "real" then
    -- the texts that the objects have; no text is a str() or an attribute that raises
    let words : List (String × Option String) ← (← arr (← get "texts")).mapM fun p => do let p ← p.getArr?; pure (← p[0]!.getStr?, p[1]!.getStr?.toOption)
    let texts : List (String × Option Str) := words.map fun p => (p.1, p.2.bind text?)
    let text (k : String) : Option Str := (texts.lookup k).getD none
    let failAt ← (← get "failat").getNat?
    let stderr_ ← str "stderr"
    let hook ← str "hook"
    let tbmod ← str "tbmod"
    let put (t : Str) (s : D) : Bool × D :=
      let s := { s with out := { s.out with writes := s.out.writes + 1 } }
      if failAt ≠ 0 ∧ failAt < s.out.writes then (false, { s with exc := some "write" }) else (true, { s with out := { s.out with written := s.out.written ++ t } })
    let named (k : String) : Option Str := text? k
    let V : World String Out := { W with
      textOf := fun o => match named o with | some t => some t | none => (known o).text
      try_ := fun c s => match c with
        | .writeString t _ => put t s
        | .write (.text t) _ => put t s
        | .write (.obj o) _ => put ((named o).getD []) s
        | .traceback t _ _ => put ((text ("tb " ++ t)).getD []) s
        | .setSys k v => (true, { s with out := tell "setsys" [hexed k, v] s.out })
        | .flush f => (true, { s with out := tell "flush" [f] s.out })
        | _ => (true, s)
      call := fun c s => match c with
        | .attr o k => if words.lookup s!"{o}.{String.ofList (k.map Char.ofNat)}" = some (some "None") then (some "None", s) else (match text s!"{o}.{String.ofList (k.map Char.ofNat)}" with | some t => (some (hexed t), s) | none => (none, { s with exc := some "attr" }))
        | .hook h a b c => let s := { s with out := tell "hook" ["hook", a, b, c] s.out }; if hook = "fails" then (none, { s with exc := some "raised" }) else (some "None", s)
        | .one f v => let s := { s with out := tell "one" [f, v] s.out }; if tbmod = "fails" then (none, { s with exc := some "fails" }) else (some "None", s)
        | .import_ _ _ => if tbmod = "none" then (none, { s with exc := some "import" }) else (some tbmod, s)
        | .qualname t => (some (hexed ((text (t ++ ".qualname")).getD [])), s)
        | .str o => (match text (o ++ ".str") with | some t => (some (hexed t), s) | none => (none, { s with exc := some "str" }))
      look := fun c s => match c with
        | .sys k => (match (if k = u "stderr" then stderr_ else hook) with | "missing" => .missing | o => .found o, s)
        | .attr o _ => (if (words.lookup (o ++ ".filename")).isSome then .found "yes" else .missing, s)
      eff := fun c s => match c with
        | .sysStderr t => if stderr_ = "file" then { s with writes := s.writes + 1, written := s.written ++ (if failAt ≠ 0 ∧ failAt ≤ s.writes then [] else t) } else s
        | .cstderr _ => { s with lost := s.lost + 1 }
        | .setTraceback v t => { s with tbs := (v, t) :: s.tbs }
        | _ => s
      strOf := fun v s => match v with | .text t => (some t, s) | .obj o => (some ((named o).getD []), s)
      callable := fun o _ => o ≠ "object" }
    let s : D := ⟨none, none, false, { log := [], rest := [] }⟩
    let rec_ := run_ V deep 60
    let e := arg 0
    let s := match ← str "what" with
      | "display" => pyDisplay_ V rec_ none e (opt (arg 1)) s
      | "displayexc" => pyDisplayExc_ V rec_ e s
      | "print" => (pyPrint_ V rec_ { s with exc := some e }).2
      | _ => (pyPrintEx_ V rec_ n { s with exc := some e }).2
    strs ([hexed s.out.written, toString s.out.lost, s' s.exc] ++ s.out.log)
  else
  let answers ← (← arr (← get "answers")).mapM fun a => do let a ← a.getArr?; pure (⟨← a[0]!.getStr?, ← a[1]!.getInt?, opt (← a[2]!.getStr?)⟩ : Ans)
  let seen : Option (List String) ← match ← get "seen" with
    | .null => pure none
    | l => some <$> (← arr l).mapM fun x => x.getStr?
  let s : D := ⟨opt (← str "exc"), seen, false, { log := [], rest := answers }⟩
  let rec_ := run_ W deep 60
  let a := arg 0; let b := arg 1; let c := arg 2; let d := arg 3
  let two (r : (Int × Option Int) × D) : String × String × String × D := (toString r.1.1, (r.1.2.map toString).getD "None", "returns", r.2)
  let int (r : Int × D) : String × String × String × D := (toString r.1, "None", "returns", r.2)
  let void (s : D) : String × String × String × D := ("0", "None", "returns", s)
  let ends (r : End × D) : String × String × String × D := match r.1 with
    | .returns => ("0", "None", "returns", r.2)
    | .exits n => ((n.map toString).getD "?", "None", "exits", r.2)
    | .null => ("0", "None", "null", r.2)
  let r : String × String × String × D ← match fn with
    | "parse" => pure (two (parse_ W a s))
    | "handle" => pure (two (handle_ W s))
    | "exit" => pure (ends (exit_ W s))
    | "invalid" => pure (int (invalid_ W a b s))
    | "traceback" => pure (int (traceback_ W a b s))
    | "fileline" => pure (int (fileLine_ W a b s))
    | "message" => pure (int (message_ W a c b s))
    | "print" => pure (int (print_ W a b s))
    | "chained" => pure (int (chained_ W rec_ a b ((text? c).getD []) ((text? d).getD []) s))
    | "seen" => pure (let r := seen_ W b s; int (if r.1 then 1 else 0, r.2))
    | "causecontext" => pure (int (causeContext_ W rec_ a b s))
    | "recursive" => pure (int (rec_ a b s))
    | "display" => pure (void (display_ W rec_ a (opt c) b (opt d) s))
    | "pydisplay" => pure (void (pyDisplay_ W rec_ (opt c) b (opt d) s))
    | "displayexc" => pure (void (displayExc_ W rec_ a b s))
    | "pydisplayexc" => pure (void (pyDisplayExc_ W rec_ b s))
    | "printex" => pure (ends (printEx_ W rec_ n s))
    | "pyprintex" => pure (ends (pyPrintEx_ W rec_ n s))
    | "print1" => pure (ends (print1_ W rec_ s))
    | "pyprint" => pure (ends (pyPrint_ W rec_ s))
    | _ => throw s!"no function {fn}"
  let t := r.2.2.2
  let sorted := (t.seen.map fun l => ((l.eraseDups.toArray.qsort (· < ·)).toList)).map (" ".intercalate ·)
  strs ([r.1, r.2.1, r.2.2.1, s' t.exc, if t.interrupted then "1" else "0", s' sorted] ++ t.out.log)
end PyLean.CoreLibs.Pex.Diff

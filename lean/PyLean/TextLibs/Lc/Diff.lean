import PyLean.TextLibs.Wv.Diff
import PyLean.TextLibs.Lc.Body

/-! `lc.*` difftest cases, see difftest/textlibs_locale.py. Each step outside is written to a log and takes its outcome from a tape; the values that are formatted are their `repr`. -/

namespace PyLean.TextLibs.Lc

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli PyLean.TextLibs.Tb
open PyLean.TextLibs.Html (decRaise)
open PyLean.TextLibs.Wv (outE nul mp inJ ot lift)

/-- What a step gives -/
inductive Ans
  | err (e : PyExc)
  | t (x : T)
  | b (x : Bool)
  | d (x : Dict)
  | p (x : Pair)
  | n
structure St where
  tape : List Ans := []
  log : List (String × List T × List Int) := []
def ask {α : Type} (name : String) (a : List T) (i : List Int) (f : Ans → Option α) : M St α := fun s =>
  let s' : St := { tape := s.tape.tail, log := s.log ++ [(name, a, i)] }
  match s.tape.head? with
  | some (.err e) => (.error e, s')
  | some x => match f x with | some a => (.ok a, s') | none => (.error .modelFuel, s')
  | none => (.error .modelFuel, s')
def aT : Ans → Option T | .t x => some x | _ => none
def aB : Ans → Option Bool | .b x => some x | _ => none
def aO : Ans → Option (Option T) | .t x => some (some x) | .n => some none | _ => none
def aU : Ans → Option Unit | .n => some () | _ => none
def itemT : Item → T | .none => cs "None" | .str t => 34 :: t | .other c => cs c
def low (s : T) : T := s.map fun c => if 65 ≤ c ∧ c ≤ 90 then c + 32 else c
structure Tabs where
  over : Dict := []
  max : Int := 127
  alias : List (T × T) := []
  encAlias : List (T × T) := []
  locEnc : List (T × T) := []
def tW (t : Tabs) : World St T where
  conv := ask "conv" [] [] fun | .d x => some x | _ => none
  over := return t.over
  charMax := t.max
  mod p a := match a with | .one v => ask "mod" [p, v] [1] aT | .many l => ask "mod" (p :: l) [2] aT
  fill p l := ask "fill" (p :: l) [] aT
  neg v := ask "neg" [v] [] aB
  fixed v n := ask "fixed" [v] [n] aT
  int s := ask "int" [s] [] aT
  float s := ask "float" [s] [] aT
  print l := ask "print" (l.map fun | .inl t => 34 :: t | .inr v => v) [] aU
  n9 := cs "123456789"
  pi := cs "3.14"
  gt a b := ask "gt" [a, b] [] aT
  lt a b := ask "lt" [a, b] [] aT
  sub a b := ask "sub" [a, b] [] aT
  lower := low
  alias k := t.alias.lookup k
  encAlias k := t.encAlias.lookup k
  locEnc k := t.locEnc.lookup k
  normEnc e := ask "normenc" [e] [] aT
  setl c l := match l with
    | .none => ask "setl" [] [c] aT
    | .str x => ask "setl" [x] [c] aT
    | _ => ask "setl()" [] [c] aT
  sysDefault := ask "sys" [] [] fun | .p x => some x | _ => none
  isMissing e := ["ImportError", "ModuleNotFoundError", "AttributeError"].contains e.className
  isError e := e.className = "Error"
  env v := ask "env" [v] [] aO
  ctype := 0
  all := 6
  warnDefault := ask "warnflag" [] [] aB
  warn := ask "warn" [] [] aU
  utf8Mode := ask "utf8" [] [] aB
  getencoding := ask "getencoding" [] [] aT

def jCV (j : Json) : CV := match j.getObjVal? "s" with
  | .ok x => .s (jT x)
  | _ => match j.getObjVal? "i" with
    | .ok x => .i (inJ x)
    | _ => .l ((jList (fld j "l")).map inJ)
def jDict (j : Json) : Dict := (jList j).map fun p => (jT ((jList p).getD 0 .null), jCV ((jList p).getD 1 .null))
def jTab (j : Json) : List (T × T) := (jList j).map fun p => (jT ((jList p).getD 0 .null), jT ((jList p).getD 1 .null))
def optT : Json → Option T | .null => none | j => some (jT j)
def jAns (j : Json) : Ans :=
  let g (k : String) := (j.getObjVal? k).toOption
  match g "raise", g "t", g "b", g "d", g "p" with
  | some e, _, _, _, _ => .err ((decRaise e).toOption.getD .modelFuel)
  | _, some x, _, _, _ => .t (jT x)
  | _, _, some x, _, _ => .b (x.getBool?.toOption.getD false)
  | _, _, _, some x, _ => .d (jDict x)
  | _, _, _, _, some x => .p (optT ((jList x).getD 0 .null), optT ((jList x).getD 1 .null))
  | _, _, _, _, _ => .n
def cvJ : CV → Json | .s t => Json.mkObj [("s", toJson t)] | .i n => Json.mkObj [("i", toJson n)] | .l g => Json.mkObj [("l", toJson g)]
def pairJ (p : Pair) : Json := toJson [ot p.1, ot p.2]
def jItem (j : Json) : Item := match j with | .null => .none | .num _ => .other "int" | j => .str (jT j)
def jLoc (j : Json) : Loc := match j with
  | .null => .none
  | .num _ => .other
  | j => match j.getObjVal? "s" with | .ok x => .str (jT x) | _ => .seq ((jList (fld j "l")).map jItem)
def run (fn : String) (j : Json) : Except String Json := do
  let W := tW { over := jDict (fld j "over"), alias := jTab (fld j "alias"), encAlias := jTab (fld j "enc"), locEnc := jTab (fld j "loc") }
  let a := jList (fld j "args")
  let t (i : Nat) : T := jT (a.getD i .null)
  let b (i : Nat) : Bool := (a.getD i .null).getBool?.toOption.getD false
  let i (k : Nat) : Int := inJ (a.getD k .null)
  let n := 400
  let s : St := { tape := (jList (fld j "tape")).map jAns }
  let done (m : M St Json) : Except String Json :=
    let r := m s
    return Json.mkObj [("ok", toJson [outE id r.1, toJson (r.2.log.map fun x => toJson [toJson x.1, toJson x.2.1, toJson x.2.2])])]
  let tx (m : M St T) := done (mp (fun x => toJson x) m)
  let ts (k : Nat) := (jList (a.getD k .null)).map jT
  match (fn.drop 3).toString with
  | "strcoll" => tx (strcoll W (t 0) (t 1))
  | "strxfrm" => tx (strxfrm (t 0))
  | "conv" => done (mp (fun d => toJson ((d.mergeSort fun p q => decide (p.1 ≤ q.1)).map fun p => toJson [toJson p.1, cvJ p.2])) (localeconv W))
  | "intervals" =>
    let rec go : Nat → Gen → List Json
      | 0, _ => []
      | k + 1, g => match g.next 127 with
        | .ok (some (x, g)) => toJson x :: go k g
        | .ok none => [toJson "end"]
        | .error e => [toJson [e.className, e.message]]
    return Json.mkObj [("ok", toJson (go 12 (.run ((jList (a.getD 0 .null)).map inJ) none)))]
  | "group" => done (mp (fun x => toJson [toJson x.1, toJson x.2]) (group W n (t 0) (b 1)))
  | "strip" => tx (lift (stripPadding (t 0) (i 1)))
  | "format" => tx (format W n (t 0) (t 1) (b 2) (b 3) (ts 4))
  | "localize_" => tx (localize_ W n (t 0) (b 1) (b 2))
  | "localize" => tx (localize W n (t 0) (b 1) (b 2))
  | "string" => tx (formatString W n (t 0) (match i 4 with | 0 => .map (t 1) | 1 => .tup (ts 1) | _ => .one (t 1)) (b 2) (b 3))
  | "currency" => tx (currency W n (t 0) (b 1) (b 2) (b 3))
  | "str" => tx (str W n (t 0))
  | "delocalize" => tx (delocalize W (t 0))
  | "atof" => tx (atof W (t 0) W.float)
  | "atoi" => tx (atoi W (t 0))
  | "test" => done (nul (test W n))
  | "repl" => tx (replaceEncoding W (t 0) (t 1))
  | "append" => tx (appendModifier W (t 0) (t 1))
  | "normalize" => tx (normalize W (t 0))
  | "parse" => done (mp pairJ (parse W (t 0)))
  | "build" => done (mp (fun x => match x with | .none => Json.null | .str t => toJson t | .other c => toJson (cs c)) (lift (build (jLoc (a.getD 0 .null)))))
  | "default" => done (mp pairJ (getdefault W (ts 0)))
  | "default_" => done (mp pairJ (getdefault_ W (ts 0)))
  | "getlocale" => done (mp pairJ (getlocale W (i 0)))
  | "setlocale" => tx (setlocale W (i 0) (jLoc (a.getD 1 .null)))
  | "preferred" => tx (getpreferred W (b 0))
  | "print" => done (nul (printLocale W ((jList (a.getD 0 .null)).map fun p => (jT ((jList p).getD 0 .null), inJ ((jList p).getD 1 .null))) (["LC_ALL", "LC_CTYPE", "LANG", "LANGUAGE"].map cs)))
  | f => throw s!"unknown fn lc.{f}"
end PyLean.TextLibs.Lc

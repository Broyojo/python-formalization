import PyLean.DiffCore
import PyLean.CoreLibs.InspectMod.Sig
import PyLean.CoreLibs.InspectMod.Kwargs

/-! Difftest of the signature objects of Lib/inspect.py, difftest/corelibs_inspect_diff.py. The objects of the caller are numbers: below 1000 an object of the harness that writes down what it is asked, from 1000 an int or a
list, from 2000 a str. -/

namespace PyLean.CoreLibs.InspectMod

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli

def enc (s : PStr) : Json := String.ofList (s.map Char.ofNat)
def dec (j : Json) : Except String PStr := do (← j.getStr?).toList.mapM fun c => pure c.toNat

namespace Tape
structure St where
  log : List String := []
  fails : List (String × Nat) := []
abbrev O (α : Type) := M St Nat α
/-- One question to an object. -/
def ask {α : Type} (name : String) (u : Nat) (more : String) (a : α) : O α := fun e =>
  let e := { e with log := s!"{name} {u}{more}" :: e.log }
  if (name, u) ∈ e.fails then (.error (.user u), e) else (.ok a, e)
def text (u : Nat) : PStr := if u ≥ 2000 then cs s!"s{u}" else if u = 1006 then cs "[]" else if u ≥ 1000 then cs s!"{u - 1000}" else cs s!"<{u}>"
def reprU (u : Nat) : O PStr := if u ≥ 2000 then pure (repr (text u)) else if u ≥ 1000 then pure (text u) else ask "repr" u "" (text u)
def eq1 (a : Nat) (b : Option Nat) : O (Res Nat) :=
  ask "eq" a (match b with | none => " empty" | some b => s!" {b}") (if a = 7 then .bool true else if a = 8 then .obj 8 else if a = 6 then .notImpl else .bool (some a = b))
def eqU : Option Nat → Option Nat → O (Res Nat)
  | none, none => pure (.bool true)
  | none, some b => do let r ← eq1 b none; pure (if r = .notImpl then .bool false else r)
  | some a, none => do let r ← eq1 a none; pure (if r = .notImpl then .bool false else r)
  | some a, some b => do
    let r ← eq1 a (some b)
    if r ≠ .notImpl then pure r else
      let r ← eq1 b (some a)
      pure (if r = .notImpl then .bool (a = b) else r)
def truthU (u : Nat) : O Bool := ask "bool" u "" (u ≠ 8)
def sameU (a b : Nat) : O Bool := if a = b then pure true else do truthOf (← eqU (some a) (some b))
where truthOf : Res Nat → O Bool | .bool b => pure b | .obj u => truthU u | .notImpl => pure false
def sameL : List Nat → List Nat → O Bool
  | a :: l, b :: m => do if ← sameU a b then sameL l m else pure false
  | [], [] => pure true
  | _, _ => pure false
def sameD (d : List (PStr × Nat)) : List (PStr × Nat) → O Bool
  | [] => pure true
  | (n, a) :: l => match d.lookup n with
    | none => pure false
    | some b => do if ← sameU a b then sameD d l else pure false
def mapO {α β : Type} (f : α → O β) : List α → O (List β) | [] => pure [] | a :: l => do let b ← f a; let r ← mapO f l; pure (b :: r)
def W : World St Nat where
  toKind u := match u with
    | 1000 => pure .posOnly | 1001 => pure .posKw | 1002 => pure .varPos | 1003 => pure .kwOnly | 1004 => pure .varKw
    | 1007 => err "RuntimeError" (cs "h")
    | _ => err "ValueError" (cs "x")
  isValueError e := match e with | .py "ValueError" _ => true | _ => false
  repr := reprU
  reprArg a := match a with
    | .one u => reprU u
    | .tup l => do let r ← mapO reprU l; pure (cs "(" ++ join (cs ", ") r ++ (if l.length = 1 then cs "," else []) ++ cs ")")
    | .dict d => do let r ← mapO (fun x => do let r ← reprU x.2; pure (InspectMod.repr x.1 ++ cs ": " ++ r)) d; pure (cs "{" ++ join (cs ", ") r ++ cs "}")
  typeName u := cs (if u ≥ 2000 then "str" else if u = 1006 then "list" else if u ≥ 1000 then "int" else "O")
  eq := eqU
  truth := truthU
  same a b := match a, b with
    | .one a, .one b => sameU a b
    | .tup a, .tup b => sameL a b
    | .dict a, .dict b => if a.length = b.length then sameD b a else pure false
    | _, _ => pure false
  hash u := if u ≥ 1000 then pure 0 else ask "hash" u "" 0
  strHash _ := 0
  emptyHash := 0
  tupHash _ := 0
  setHash _ := 0
  fmtAnn q u := if u ≥ 2000 ∧ q = false then pure (text u) else reprU u
end Tape
open Tape

def optNat (j : Json) : Except String (Option Nat) := match j with | .null => return none | j => return some (← j.getNat?)
def kindOf : Nat → Kind | 0 => .posOnly | 1 => .posKw | 2 => .varPos | 3 => .kwOnly | _ => .varKw
def decP (j : Json) : Except String (Param Nat) := do
  return { id := ← getNat j "id", name := ← dec (← field j "n"), kind := kindOf (← getNat j "k"), dflt := ← optNat (← field j "d"), ann := ← optNat (← field j "a") }
def decL {α : Type} (f : Json → Except String α) (j : Json) : Except String (List α) := do (← j.getArr?).toList.mapM f
def decPs (j : Json) (k : String) : Except String (List (Param Nat)) := do decL decP (← field j k)
def decSig (j : Json) (k : String) : Except String (Sig Nat) := do let j ← field j k; return ⟨← decPs j "ps", ← optNat (← field j "ret")⟩
def decKw (j : Json) : Except String (List (PStr × Nat)) := decL (fun j => do
  match (← j.getArr?).toList with | [a, b] => return (← dec a, ← b.getNat?) | _ => .error "kw") j
/-- A key that may be missing. -/
def opt {α : Type} (j : Json) (k : String) (f : Json → Except String α) : Except String (Option α) := match j.getObjVal? k with | .ok v => some <$> f v | .error _ => return none
def decArg (j : Json) : Except String (Arg Nat) := do
  match j.getObjVal? "t", j.getObjVal? "d" with
  | .ok l, _ => return .tup (← decL (·.getNat?) l)
  | _, .ok d => return .dict (← decKw d)
  | _, _ => return .one (← j.getNat?)
def decArgs (j : Json) : Except String (Args Nat) := decL (fun j => do
  match (← j.getArr?).toList with | [a, b] => return (← dec a, ← decArg b) | _ => .error "args") j
def nums (l : List Nat) : Json := .arr (l.map fun (n : Nat) => (n : Json)).toArray
def encKw (l : List (PStr × Nat)) : Json := .arr (l.map fun x => .arr #[enc x.1, x.2]).toArray
def encArg : Arg Nat → Json | .one u => u | .tup l => Json.mkObj [("t", nums l)] | .dict d => Json.mkObj [("d", encKw d)]
def encArgs (l : Args Nat) : Json := .arr (l.map fun x => .arr #[enc x.1, encArg x.2]).toArray
def encO (o : Option Nat) : Json := match o with | none => .null | some n => n
def encSlot {α : Type} (f : α → Json) : Option α → Json | none => "unset" | some a => f a
def encKind (k : Kind) : Json := (k.num : Json)
def encSlots (p : Slots Nat) : Json := .arr #[encSlot enc p.name, encSlot encKind p.kind, encSlot encO p.dflt, encSlot encO p.ann]
def encPs (l : List (Param Nat)) : Json := .arr (l.map fun p => .arr #[enc p.name, (p.id : Json)]).toArray
def encRes : Res Nat → Json | .bool b => b | .notImpl => "NotImplemented" | .obj u => u
def encExc : Exc Nat → Json | .py c m => Json.mkObj [("exc", c), ("msg", enc m)] | .user u => Json.mkObj [("user", (u : Json))]
def encR {α : Type} (f : α → Json) : Except (Exc Nat) α → Json | .ok a => f a | .error e => encExc e
def logOf (s : St) : Json := .arr (s.log.reverse.map Json.str).toArray
def run {α : Type} (st : St) (m : O α) (f : α → Json) : Json := let r := m st; Json.mkObj [("r", encR f r.1), ("log", logOf r.2)]
def decName (j : Json) : Except String (NameV Nat) := match j with | .null => return .empty | .str _ => return .str (← dec j) | j => return .other (← j.getNat?)
def decKindV (j : Json) : Except String (KindV Nat) := do match j with | .str s => return .mem (kindOf s.toNat!) | j => return .other (← j.getNat?)
def decSlots (j : Json) : Except String (Slots Nat) := do
  return ⟨← opt j "n" dec, (← opt j "k" (·.getNat?)).map kindOf, ← opt j "d" optNat, ← opt j "a" optNat⟩
def decSt (j : Json) : Except String St := do
  return { fails := ← decL (fun j => do match (← j.getArr?).toList with | [a, b] => return (← a.getStr?, ← b.getNat?) | _ => .error "fails") (← field j "fails") }
def text1 : Except PStr (Args Nat) → Json | .ok a => encArgs a | .error m => Json.mkObj [("exc", "TypeError"), ("msg", enc m)]
def unit : Unit → Json := fun _ => .null

def handler (fn : String) (j : Json) : Option (Except String Json) :=
  let ok (m : Except String Json) : Option (Except String Json) := some do return Json.mkObj [("ok", ← m)]
  match fn with
  | "pinit" => ok do
    let r := pInit W (← decName (← field j "n"), ← decKindV (← field j "k"), ← optNat (← field j "d"), ← optNat (← field j "a")) ({}, ← decSt j)
    return .arr #[encR unit r.1, encSlots r.2.1, logOf r.2.2]
  | "preplace" => ok do
    return run (← decSt j) (pReplace W (← decSlots (← field j "p"), ← opt j "n" decName, ← opt j "k" decKindV, ← opt j "a" optNat, ← opt j "d" optNat)) encSlots
  | "pget" => ok do
    let p ← decSlots (← field j "p"); let s ← decSt j
    return .arr #[run s (pName p) enc, run s (pDefault p) encO, run s (pAnnotation p) encO, run s (pKind p) encKind,
      run s (pReduce p) fun r => .arr #[enc r.1.1, encKind r.1.2, .arr (r.2.map fun x => .arr #[enc x.1, encO x.2]).toArray]]
  | "pset" => ok do
    let d ← decL (fun j => do match (← j.getArr?).toList with | [a, b] => return (← dec a, ← optNat b) | _ => .error "d") (← field j "state")
    let r := pSetstate d (← decSlots (← field j "p"), ← decSt j)
    return .arr #[encR unit r.1, encSlots r.2.1]
  | "pfmt" => ok do
    let p ← decSlots (← field j "p"); let s ← decSt j
    return .arr #[run s (pFormat W (p, true)) enc, run s (pFormat W (p, false)) enc, run s (pStr W p) enc, run s (pRepr W (p, cs "P")) enc, run s (pHash W p) fun _ => .null]
  | "peq" => ok do
    let q ← match ← field j "q" with | .str "self" => pure Other.self | .null => pure Other.foreign | q => pure (Other.of (← decSlots q))
    return run (← decSt j) (pEq W (← decSlots (← field j "p"), q)) encRes
  | "sinit" => ok do
    let stop ← getBool j "stop"
    let l ← match ← field j "ps" with | .null => pure none | _ => pure (some (⟨← decPs j "ps", if stop then some (.user 5) else none⟩ : Items Nat))
    let r := sInit (l, ← optNat (← field j "ret"), ← getBool j "v") {}
    return .arr #[encR unit r.1, encSlot encPs r.2.params, encSlot encO r.2.ret]
  | "sreplace" => ok do
    let g ← decSig j "s"
    let ps ← opt j "ps" fun x => match x with | .null => return none | x => return some (⟨← decL decP x, none⟩ : Items Nat)
    let r := sReplace (⟨some g.params, some g.ret⟩, ps, ← opt j "ret" optNat) ()
    return encR (fun s => .arr #[encSlot encPs s.params, encSlot encO s.ret]) r.1
  | "seq" => ok do
    let q ← match ← field j "t" with | .str "self" => pure Other.self | .null => pure Other.foreign | _ => pure (Other.of (← decSig j "t"))
    return run (← decSt j) (sEq W (← decSig j "s", q)) encRes
  | "sfmt" => ok do
    let g ← decSig j "s"; let s ← decSt j
    let w ← match ← field j "w" with | .null => pure none | w => pure (some (← w.getInt?))
    return .arr #[run s (sFormat W (g, w, ← getBool j "q")) enc, run s (sStr W g) enc, run s (sRepr W (g, cs "S")) enc, run s (sHash W g) fun _ => .null]
  | "bind" => ok do
    let ps ← decPs j "ps"; let as ← decL (·.getNat?) (← field j "args"); let kw ← decKw (← field j "kw")
    let part ← getBool j "part"
    let r := bind part ps as kw
    let more := match r with
      | .error _ => .null
      | .ok a => .arr #[nums (argsOf a ps), encArgs (kwargsAll a ps false []), encArgs (withDefaults a ps), nums (argsOf (withDefaults a ps) ps), encArgs (kwargsAll (withDefaults a ps) ps false [])]
    return .arr #[text1 r, more, match call false ps as kw with | none => .null | some l => encArgs (values l)]
  | "ba" => ok do
    let ps ← decPs j "ps"; let a ← decArgs (← field j "ar")
    return .arr #[nums (argsOf a ps), encArgs (kwargsAll a ps false []), encArgs (withDefaults a ps), run (← decSt j) (bRepr W (a, cs "B")) enc]
  | "beq" => ok do
    let q ← match ← field j "t" with | .str "self" => pure Other.self | .null => pure Other.foreign | _ => pure (Other.of (← decSig j "t", ← decArgs (← field j "br")))
    return run (← decSt j) (bEq W ((← decSig j "s", ← decArgs (← field j "ar")), q)) encRes
  | _ => none
end PyLean.CoreLibs.InspectMod

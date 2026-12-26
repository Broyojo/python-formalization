import PyLean.DiffCore
import PyLean.TextLibs.RePrefixDiff

/-! `re.psr`, `re.ptpl`, `re.unit`, `re.width` and `re.sp` difftest cases: `Lib/re/_parser.py` with every
attribute of an exception, the warnings, the dump and the state left behind. -/

namespace PyLean.TextLibs.Re.Psr

open Lean PyLean PyLean.Diff PyLean.TextLibs.Re

def cps (j : Json) : Except String Str := do (← j.getArr?).toList.mapM Json.getNat?

def decSrc (j : Json) : Except String Src := do
  let s ← cps (← field j "s")
  match ← getStr j "k" with
  | "str" => return .str s
  | "other" => return .other s
  | _ => return .bytes s

def opt (f : Json → Except String α) : Json → Except String (Option α)
  | .null => pure none
  | v => some <$> f v

def pair (f : Json → Except String α) (g : Json → Except String β) (j : Json) : Except String (α × β) := do
  let a ← j.getArr?
  return (← f (a.getD 0 .null), ← g (a.getD 1 .null))

def arrOf (f : Json → Except String α) (j : Json) : Except String (List α) := do
  (← j.getArr?).toList.mapM f

def decGS (j : Json) : Except String GS := do
  return { flags := ← getNat j "flags"
           groupdict := ← arrOf (pair cps Json.getNat?) (← field j "gd")
           groupwidths := ← arrOf (opt (pair Json.getNat? Json.getNat?)) (← field j "gw")
           lookbehindgroups := ← opt Json.getNat? (← field j "lb")
           grouprefpos := ← arrOf (pair Json.getNat? Json.getInt?) (← field j "grp") }

def encOpt (f : α → Json) : Option α → Json
  | none => .null
  | some x => f x

def encGS (g : GS) : Json := Json.mkObj [
  ("flags", toJson g.flags),
  ("gd", Json.arr (g.groupdict.map fun x => Json.arr #[toJson x.1, toJson x.2]).toArray),
  ("gw", Json.arr (g.groupwidths.map (encOpt fun x => Json.arr #[toJson x.1, toJson x.2])).toArray),
  ("lb", encOpt toJson g.lookbehindgroups),
  ("grp", Json.arr (g.grouprefpos.map fun x => Json.arr #[toJson x.1, toJson x.2]).toArray)]

def encExc (e : Exc) : Json :=
  let plain (c : String) (m : Str) := Json.mkObj [("e", toJson c), ("msg", toJson m)]
  match e with
  | .pat msg p pos =>
    Json.mkObj [("e", "PatternError"), ("msg", toJson msg), ("pattern", toJson p.isSome), ("pos", encOpt toJson pos),
      ("line", match p, pos with
        | some p, some pos => Json.arr #[toJson (linenoOf p.cps pos), toJson (colnoOf p.cps pos)]
        | _, _ => .null),
      ("tail", match p, pos with
        | some p, some pos => toJson (patternMessage "" p.cps pos)
        | _, _ => .str "")]
  | .value m => plain "ValueError" m
  | .overflow m => plain "OverflowError" m
  | .type_ m => plain "TypeError" m
  | .index m => plain "IndexError" m
  | .key m => plain "KeyError" m
  | .warning c m => plain (textOf c) m
  | .assertion m => plain "AssertionError" m
  | .fuel => plain "FUEL" []

def encR (f : α → Json) : Except Exc α → Json
  | .ok a => f a
  | .error e => encExc e

def decEnv (j : Json) : Except String Env := do
  let names ← arrOf (pair cps pure) (← field j "names")
  let werr ← getBool j "werr"
  let maxd ← getNat j "maxd"
  let table ← names.mapM fun (n, r) => do
    match r with
    | .str "value" => return (n, (.error (.value []) : Except Exc Str))
    | .str _ => return (n, .error (.key []))
    | v => return (n, .ok (← cps v))
  return { maxDigits := maxd, lookup := fun n => (table.lookup n).getD (.error (.key [])),
           warn := fun m _ => if werr then .error (.warning (lit "FutureWarning") m) else .ok () }

def encTk (t : Tk) : Json :=
  Json.arr #[toJson t.index, encOpt toJson t.next, toJson t.pos, toJson t.tell]

partial def decSub (j : Json) : Except String WSub := do
  let w ← opt (pair Json.getNat? Json.getNat?) (← field j "w")
  let item (j : Json) : Except String WItem := do
    let a ← j.getArr?
    let at_ (i : Nat) := a.getD i .null
    match ← (at_ 0).getStr? with
    | "br" => return .branch (← arrOf decSub (at_ 1))
    | "atom" => return .atomic (← decSub (at_ 1))
    | "sub" => return .subpattern (← decSub (at_ 1))
    | "rep" => return .repeat_ (← (at_ 2).getNat?) (← (at_ 3).getNat?) (← decSub (at_ 4))
    | "unit" => return .unit
    | "gref" => return .groupref (← (at_ 1).getNat?)
    | "gex" => return .gex (← decSub (at_ 1)) (← opt decSub (at_ 2))
    | "succ" => return .success
    | _ => return .other
  return .mk w (← arrOf item (← field j "d"))

def encW (w : Nat × Nat) : Json := Json.arr #[toJson w.1, toJson w.2]

/-- One call of a `re.unit` case. -/
def unitOp (E : Env) (encL : List Node → Json) (encN : Node → Json) (a : Array Json) :
    Except String (M St Json) := do
  let at_ (i : Nat) := a.getD i .null
  let setOf : String → Nat → Bool
    | "hex" => isHex | "oct" => isOct | "dig" => isDigit | _ => fun c => c = 97 || c = 92
  let ok (m : M St Unit) : M St Json := do m; pure (toJson true)
  match ← (at_ 0).getStr? with
  | "seek" => let i ← (at_ 1).getNat?; return ok (tkM (seek i))
  | "next" => return ok (tkM next_)
  | "get" => return do pure (encOpt toJson (← sget))
  | "match" => let c ← (at_ 1).getNat?; return do pure (toJson (← smatch c))
  | "while" => let n ← (at_ 1).getNat?; let s ← (at_ 2).getStr?; return do pure (toJson (← tkM (getwhile (setOf s) n [])))
  | "until" => let c ← (at_ 1).getNat?; let n ← cps (at_ 2); return do pure (toJson (← tkM (getuntil c n)))
  | "error" => let m ← cps (at_ 1); let o ← (at_ 2).getInt?; return tkM (err m o)
  | "cgn" => let m ← cps (at_ 1); let o ← (at_ 2).getInt?; return ok (tkM (checkgroupname m o))
  | "cesc" => return do
      match ← sget with
      | some (92 :: c :: _) => pure (encN (← tkM (classEscape E [92, c])))
      | _ => pure .null
  | "esc" => return do
      match ← sget with
      | some (92 :: c :: _) => pure (encN (← (do tkM (escape_ E [92, c] (← M.get).gs))))
      | _ => pure .null
  | "flags" => return do
      match ← sget with
      | some c => if (flagOf c).isSome ∨ c = [45] then pure (encOpt encW (← parseFlags c)) else pure .null
      | none => pure .null
  | "open" => let n ← opt cps (at_ 1); return do pure (toJson (← gsM (opengroup n)))
  | "close" => let g ← (at_ 1).getNat?; let p ← decNodes (at_ 2); return ok (gsM (closegroup g p))
  | "check" => let g ← (at_ 1).getNat?; return do pure (toJson (checkgroup (← M.get).gs g))
  | "clb" => let g ← (at_ 1).getNat?; return ok (do tkM (checklookbehindgroup (← M.get).gs g))
  | "uniq" => let l ← arrOf Json.getNat? (at_ 1); return pure (toJson (uniq l))
  | "fix" => let b ← (at_ 1).getBool?; let f ← (at_ 2).getNat?; return do pure (toJson (← M.lift (fixFlags b f)))
  | _ => let _ := encL; throw "op"

def run (encL : List Node → Json) (fn : String) (j : Json) : Except String Json := do
  let ok (x : Json) := Json.mkObj [("ok", x)]
  let encN (n : Node) : Json := match encL [n] with
    | .arr a => a.getD 0 .null
    | j => j
  match fn with
  | "re.psr" =>
    let E ← decEnv j
    let (r, log) := parse E (← decSrc (← field j "src")) (← getNat j "flags") (← opt decGS (← field j "state"))
    return ok (Json.mkObj [
      ("res", encR (fun r => Json.mkObj [("p", encL r.p), ("gs", encGS r.gs), ("printed", toJson r.printed),
        ("width", encR encW (treeWidth r.gs.groupwidths r.p))]) r),
      ("log", Json.arr (log.map fun x => Json.arr #[toJson x.1, toJson x.2]).toArray)])
  | "re.ptpl" =>
    let E ← decEnv j
    let gi ← arrOf (pair cps Json.getNat?) (← field j "gi")
    return ok (encR (fun r => Json.arr (r.map fun
      | .text (.str s) => Json.mkObj [("str", toJson s)]
      | .text s => Json.mkObj [("bytes", toJson s.cps)]
      | .group g => Json.mkObj [("g", toJson g)]).toArray)
      (parseTemplate E (← decSrc (← field j "src")) (← getNat j "groups") gi))
  | "re.unit" =>
    let E ← decEnv j
    let gs ← decGS (← field j "state")
    match Tk.new (← decSrc (← field j "src")) with
    | .error e => return ok (encExc e)
    | .ok tk =>
      let mut s : St := { tk, gs }
      let mut out : Array Json := #[encTk tk]
      for op in ← (← field j "ops").getArr? do
        let (r, s') := (← unitOp E encL encN (← op.getArr?)) s
        s := s'
        out := out.push (Json.arr #[encR id r, encTk s.tk, encGS s.gs])
      return ok (.arr out)
  | "re.width" =>
    let gw ← arrOf (opt (pair Json.getNat? Json.getNat?)) (← field j "gw")
    let (r, .mk c _) := getwidthM gw (← decSub (← field j "sub"))
    return ok (Json.arr #[encR encW r, encOpt encW c])
  | "re.sp" =>
    let mut heap : Heap Nat := ← arrOf (arrOf Json.getNat?) (← field j "lists")
    let mut objs : Array SPObj := #[]
    let mut out : Array Json := #[]
    for op in ← (← field j "ops").getArr? do
      let a ← op.getArr?
      let at_ (i : Nat) := a.getD i .null
      match ← (at_ 0).getStr? with
      | "new" =>
        match spInit (← (at_ 1).getNat?) (← opt Json.getNat? (at_ 2)) heap with
        | (.ok o, h) => objs := objs.push o; heap := h
        | (.error e, _) => out := out.push (encExc e)
      | "app" =>
        let some o := objs[(← (at_ 1).getNat?)]? | pure ()
        let x ← (at_ 2).getNat?
        heap := heap.modify o.data (· ++ [x])
      | k =>
        let some o := objs[(← (at_ 1).getNat?)]? | pure ()
        let ix ← if k == "slice" then pure (Idx.slice (← opt Json.getInt? (at_ 2)) (← opt Json.getInt? (at_ 3)))
          else do pure (Idx.int (← (at_ 2).getInt?))
        match spGetitem o ix heap with
        | (.ok (.inl p), h) => objs := objs.push p; heap := h
        | (.ok (.inr x), _) => out := out.push (toJson x)
        | (.error e, _) => out := out.push (encExc e)
    return ok (Json.arr #[.arr out, Json.arr (objs.map fun o =>
      Json.arr #[toJson o.state, toJson (heap.getD o.data []), encOpt encW o.width])])
  | _ => throw s!"unknown fn {fn}"

end PyLean.TextLibs.Re.Psr

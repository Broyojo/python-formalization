import PyLean.DiffCore
import PyLean.DictSet.OdRun

/-! The cases of difftest/dictset_odict_rest.py: a program of operations on several ods (OdRun.lean). It answers with the outcome
and the log of each operation, and with all ods at the end. -/

namespace PyLean.DictSet.OdObj.Run

open Lean PyLean PyLean.JsonMod PyLean.Diff
open PyLean.JsonMod.DecObj (JM Exn Out raise)

partial def enc : Ob → Json
  | .key n => Json.arr #["k", toJson n]
  | .val n => toJson n
  | .str s => Json.arr #["s", s]
  | .none => .null
  | .notImpl => "NI"
  | .bool b => Json.arr #["b", b]
  | .err n => Json.arr #["err", toJson n]
  | .kerr o => Json.arr #["KeyError", enc o]
  | .ctx a b => Json.arr #["ctx", enc a, enc b]
  | .od _ => "od"
  | .cls c => Json.arr #["cls", toJson c]
  | .sq n => Json.arr #["sq", toJson n]
  | .lst a => Json.arr #["l", Json.arr (a.toList.toArray.map enc)]
  | .nil => Json.arr #["t", Json.arr #[]]
  | .cons a b => Json.arr #["t", Json.arr ((a :: b.toList).toArray.map enc)]
  | .it _ => "it"
  | .iterFn => "iter"
  | _ => "?"

def encExn : Exn Ob → Json
  | .obj o => Json.arr #["raise", enc o]
  | .py (.named n m) => Json.arr #["raise", n, m]
  | .py (.typeError m) => Json.arr #["raise", "TypeError", m]
  | .py (.keyError m) => Json.arr #["raise", "KeyError", m]
  | _ => "fuel"

structure Ctx where
  H : OW S Ob Nat Nat
  base : Nat
  head : Nat
  /-- The ods and dicts that the program can name. -/
  names : Array Nat

def nth (a : Array Nat) (i : Nat) : Nat := a[i % a.size]?.getD 0

/-- An operand. -/
def operand (c : Ctx) (j : Json) : Except String Ob := do
  let a ← j.getArr?
  let n ← a[1]!.getNat?
  match ← a[0]!.getStr? with
  | "k" => return .key n
  | "od" => return .od (nth c.names n)
  | "sq" => return .sq n
  | "mp" => return .mp n
  | "im" => return .im n
  | "val" => return .val n
  | s => throw s!"operand {s}"

def cmpOf : String → Except String CmpOp
  | "eq" => pure .eq | "ne" => pure .ne | "lt" => pure .lt | "le" => pure .le | "gt" => pure .gt | "ge" => pure .ge
  | s => throw s!"cmp {s}"

/-- What an operation leaves for the program: nothing, an od that gets a name, or the iterator that is used from now on. -/
inductive Left | plain | named | iter

/-- One operation: the computation and what to do with its value. -/
def opOf (c : Ctx) (cur : Nat) (s : S) (j : Json) : Except String (M Ob × Left) := do
  let a ← j.getArr?
  let H := c.H
  let ods := c.names.filter fun i => (odAt i s).cls ≠ 9
  let nat (k : Nat) := a[k]!.getNat?
  let self : Except String Nat := do return nth ods (← nat 1)
  let W (i : Nat) := odW i 0 c.base c.head
  let unit (m : M Unit) : M Ob := do m; return .none
  match ← a[0]!.getStr? with
  | "set" => return (unit (assSubP (W (← self)) steps (.key (← nat 2)) (some (← operand c a[3]!))), .plain)
  | "del" => return (unit (assSubP (W (← self)) steps (.key (← nat 2)) .none), .plain)
  | "setdefault" => return (setdefaultP H steps (.od (← self)) (.key (← nat 2)) (.val (← nat 3)), .plain)
  | "pop" =>
    let d ← match a[3]! with | .null => pure .none | j => (some ∘ Ob.val) <$> j.getNat?
    return (popP (W (← self)) steps (.key (← nat 2)) d, .plain)
  | "popitem" =>
    let last ← a[2]!.getBool?
    let W := W (← self)
    return (do let (k, v) ← popitemP (full W.toNodeW steps) last; return .cons k (.cons v .nil), .plain)
  | "clear" => return (clearP H steps (.od (← self)), .plain)
  | "copy" => return (copyP H steps (.od (← self)), .named)
  | "move" => return (moveP H steps (.od (← self)) (.key (← nat 2)) (← a[3]!.getBool?), .plain)
  | "sizeof" => return (do return .val (← sizeofP (W (← match self with | .ok i => pure i | .error _ => raise .fuel))), .plain)
  | "reduce" => return (reduceP H (.od (← self)), .iter)
  | "repr" => let i ← self; return (do return .str (← reprP H (.od i)), .plain)
  | "cmp" => return (richcompareP H steps (.od (← self)) (← operand c a[2]!) (← cmpOf (← a[3]!.getStr?)), .plain)
  | "or" => return (orP H steps (.od (← self)) (← operand c a[2]!), .named)
  | "ror" => return (orP H steps (← operand c a[2]!) (.od (← self)), .named)
  | "ior" => return (do let _ ← iorP H steps (.od (← match self with | .ok i => pure i | .error _ => raise .fuel)) (← match operand c a[2]! with
      | .ok o => pure o | .error _ => raise .fuel); return .none, .plain)
  | "update" | "init" =>
    let i ← self
    let args ← (← a[2]!.getArr?).toList.mapM (operand c)
    let kw ← (← a[3]!.getArr?).toList.mapM fun p => do
      return Ob.cons (.str (← (← p.getArrVal? 0).getStr?)) (.cons (.val (← (← p.getArrVal? 1).getNat?)) .nil)
    let kw := if kw.isEmpty || (odAt i s).cls ≠ 2 then Option.none else some (.kw (.ofList kw))
    if (← a[0]!.getStr?) = "update" then return (updateP H steps (.od i) args kw, .plain)
    return (unit (initP H steps (.od i) args kw), .plain)
  | "fromkeys" => return (fromKeysP H steps (.cls (← nat 1)) (← operand c a[2]!) (.val (← nat 3)), .named)
  | "iter" =>
    let i ← self
    let rev ← a[3]!.getBool?
    let what ← nat 2
    return (if what = 3 then do ofNew (some (← if rev then odictReversedP H (.od i) else odictIterP H (.od i))) else (do
      let v ← match what with | 0 => keysNewP H (.od i) | 1 => valuesNewP H (.od i) | _ => itemsNewP H (.od i)
      viewIt H (match v.dict with | .od i => i | _ => 0) (match v.type with | "odict_keys" => 0 | "odict_values" => 1 | _ => 2) rev), .iter)
  | "next" => return (do match ← H.next (.it cur) with | some x => return x | .none => return .str "end", .plain)
  | "itreduce" =>
    let x := itAt cur s
    match x.seq with
    | some _ => return (pure (.str "skip"), .plain)
    | .none => return (iterReduceP { H with od := fun _ => odW x.od cur c.base c.head } steps (.od x.od) x.kind, .plain)
  | s => throw s!"op {s}"

/-- The keys of the nodes, forwards or backwards. -/
def walk (f : OdF Ob Nat Nat) (rev : Bool) : Nat → Option Nat → List Ob
  | 0, _ => [.str "loop"]
  | _, .none => []
  | n + 1, some x => f.key x :: walk f rev n (if rev then f.prev x else f.next x)

/-- Does the list have the keys of the dict? -/
def inStep (o : OdSt) : Bool :=
  let keys := walk o.f false 200 o.f.first
  let ents := (o.d.ents.filterMap fun x => x).map (·.1)
  keys.length = ents.length && keys.all ents.contains

def dump (c : Ctx) (s : S) (i : Nat) : Json :=
  let o := odAt i s
  let items := Json.arr ((o.d.ents.filterMap fun x => x).toArray.map fun (k, _, v) => Json.arr #[enc k, enc v])
  if o.cls = 9 || !inStep o then Json.arr #[toJson o.cls, items] else
  let l (rev : Bool) := Json.arr ((walk o.f rev 200 (if rev then o.f.last else o.f.first)).toArray.map enc)
  let size := match sizeofP (odW i 0 c.base c.head) s with | (.ok n, _) => n | _ => 0
  Json.arr #[toJson o.cls, items, l false, l true, toJson size]

def runRest (j : Json) : Except String Json := do
  let nats (j : Json) : Except String (List Nat) := do return (← (← j.getArr?).mapM (·.getNat?)).toList
  let base ← (← field j "base").getNat?
  let head ← (← field j "head").getNat?
  let H := world base head 8
  let mut c : Ctx := ⟨H, base, head, #[]⟩
  let seqs ← (← (← field j "seqs").getArr?).toList.mapM fun l => do (← l.getArr?).toList.mapM (operand c)
  let mut s : S := { hash := ← nats (← field j "hash"), cls := ← nats (← field j "cls"), seqs, muted := true }
  for o in ← (← field j "ods").getArr? do
    let k ← (← o.getArrVal? 0).getNat?
    let n := s.ods.length
    s := (newDict k s).2
    for p in ← (← o.getArrVal? 1).getArr? do
      let key ← (← p.getArrVal? 0).getNat?
      let v ← (← p.getArrVal? 1).getNat?
      s := ((if k = 9 then (do let h ← keysE.hash (.key key); dictSetD n (.key key) (.val v) h : M Unit)
        else setItemP (odW n 0 base head) steps (.key key) (.val v)) s).2
    c := { c with names := c.names.push n }
  let acts ← (← (← field j "acts").getArr?).mapM (·.getBool?)
  s := { s with muted := false, acts := acts.toList }
  let mut cur : Nat := 100000
  let mut res : Array Json := #[]
  for op in ← (← field j "ops").getArr? do
    let before := s.log.length
    let (m, left) ← opOf c cur s op
    let (r, s') := m s
    s := s'
    let out : Json ← match r, left with
      | .ok (.od i), .named =>
        c := { c with names := c.names.push i }
        pure (Json.str "new")
      | .ok (.it n), .iter =>
        cur := n
        pure (Json.str "it")
      | .ok (.cons ty (.cons args (.cons st (.cons no (.cons (.it n) .nil))))), .iter =>
        cur := n
        pure (Json.arr #[enc ty, enc args, enc st, enc no])
      | .ok o, _ => pure (enc o)
      | .error e, _ => pure (encExn e)
    res := res.push (Json.arr #[out, Json.arr ((s.log.drop before).toArray.map fun (w, a, b) => Json.arr #[w, enc a, enc b])])
    if let .error (.obj e) := r then
      if let .kerr _ := e then continue
      -- `list(od)` makes a table that is out of date anew
      for i in c.names do
        let f := (odAt i s).f
        if let some n := f.first then
          s := { ((getIndexP (odW i 0 base head).toNodeW steps (f.key n) (f.hash n)) { s with muted := true }).2 with muted := false }
      if c.names.any fun i => (odAt i s).cls ≠ 9 && !inStep (odAt i s) then break
  return Json.mkObj [("ok", Json.arr #[Json.arr res, Json.arr (c.names.map (dump c s))])]

end PyLean.DictSet.OdObj.Run

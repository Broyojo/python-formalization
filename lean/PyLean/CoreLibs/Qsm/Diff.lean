import PyLean.DiffCore
import PyLean.CoreLibs.Qsm.Model

/-! Difftest of Qsm, difftest/corelibs_qsm.py: calls in a row on one queue. The answers of each stand-in come from a list of its own; those that can run other code have calls of their own, which are made before the answer. -/

namespace PyLean.CoreLibs.Qsm.Diff
open Lean PyLean PyLean.Diff

/-- A call from outside: put(x), get_nowait() or tp_clear() -/
inductive Sub | put (x : String) | get | clear
structure Ans where
  obj : Option String := none
  num : Int := 0
  exc : Option String := none
  subs : List Sub := []
structure R where
  log : List String
  tapes : List (String × List Ans)
  times : List (String × Except String Int)
  arrays : Nat
  states : List (Option String × Option String)
abbrev D := St String R

def sh (o : Option String) : String := o.getD "NULL"
def showE : Option (Exc String) → String
  | none => "NULL" | some (.obj o) => o | some .memory => "MemoryError: " | some (.value t) => "ValueError: " ++ t | some (.none_ c) => sh c ++ ": "
def fields (s : D) : String := s!"{if s.waiting then 1 else 0} {s.buf.put} {s.buf.get} {s.buf.cap} {s.buf.num} {sh s.weak}"
def note (t : String) (r : R) : R := { r with log := r.log ++ [t] }
def pop (k : String) (dflt : Ans) (r : R) : Ans × R :=
  match r.tapes.lookup k with
  | some (a :: l) => (a, { r with tapes := r.tapes.map fun p => if p.1 = k then (k, l) else p })
  | _ => (dflt, r)
def stateNo (s : String) : Nat := if s = "S1" then 1 else 0
def setState (i : Nat) (f : Option String × Option String → Option String × Option String) (r : R) : R := { r with states := r.states.mapIdx fun k p => if k = i then f p else p }

/-- A world that answers: `inner` makes the calls of an answer -/
def world (inner : List Sub → D → D) : World String R :=
  let full (name key : String) (args : List String) (dflt : Ans) (s : D) : Ans × D :=
    let s := { s with rest := note s!"{name}({" ".intercalate args}) {showE s.exc} {fields s}" s.rest }
    let (a, r) := pop key dflt s.rest
    let s := { s with rest := r }
    let e := s.exc
    let s := { inner a.subs s with exc := e }
    (a, match a.exc with | some e => { s with exc := some (.obj e) } | none => s)
  let small (name key : String) (args : List String) (dflt : Ans) (r : R) : Ans × R := pop key dflt (note s!"{name}({" ".intercalate args})" r)
  let eff (name : String) (o : String) (s : D) : D := (full name "eff" [o] {} s).2
  { calloc := fun n k r => match small "calloc" "calloc" [toString n, toString k] { num := 1 } r with
      | (a, r) => if a.num = 0 then (none, r) else (some s!"m{r.arrays}", { r with arrays := r.arrays + 1 })
    free := fun p r => note s!"free({sh p})" r
    eff := fun
      | .untrack o => eff "untrack" o | .decref o => eff "decref" o | .clearWeak o => eff "clearweak" o | .tpFree _ o => eff "tpfree" o
    alloc := fun _ n s => match full "alloc" "alloc" [toString n] { num := 1 } s with
      | (a, s) => if a.num = 0 then (none, s) else (some "self", { s with waiting := false, buf := Buf.zero, weak := some "None" })
    typeOf := fun _ => "T"
    stateOf := fun m => if m = "M1" then "S1" else "S0"
    moduleOf := fun c => if c = "C1" then "M1" else "M0"
    emptyOf := fun s r => (r.states.getD (stateNo s) (none, none)).1
    setEmpty := fun s v => setState (stateNo s) fun p => (v, p.2)
    setType := fun s v => setState (stateNo s) fun p => (p.1, v)
    isNone := fun o => o = "None"
    fromSeconds := fun o k s =>
      let s := (full "fromseconds" "none" [o, toString k] {} s).2
      match s.rest.times.lookup o with
      | some (.ok v) => (some v, s)
      | some (.error e) => (none, { s with exc := some (.obj e) })
      | none => (none, { s with exc := some (.obj "no time") })
    deadlineInit := fun t r => match small "deadlineinit" "init" [toString t] { num := 1000 } r with | (a, r) => (a.num, r)
    deadlineGet := fun t r => match small "deadlineget" "get" [toString t] { num := 7 } r with | (a, r) => (a.num, r)
    park := fun e ns d s => match full "park" "park" [if e then "1" else "0", toString ns, if d then "1" else "0"] { num := -2 } s with
      | (a, s) => ((if a.num = 0 then .ok else if a.num = -1 then .again else if a.num = -2 then .timeout else .intr, a.obj), s)
    unpark := fun r => match small "unpark" "unpark" [] {} r with | (a, r) => ((a.obj, a.num ≠ 0), r)
    store := fun p x r => note s!"store({p} {x})" r
    pending := fun s => match full "pending" "pending" [] {} s with | (a, s) => (a.num, s)
    newExc := fun n d b k s => match full "newexc" "newexc" [n, d, sh b, sh k] { obj := some "X" } s with | (a, s) => (a.obj, s)
    addObject := fun m n o s => match full "addobject" "addobject" [m, n, o] {} s with | (a, s) => (a.num, s)
    fromSpec := fun m b s => match full "fromspec" "fromspec" [m, sh b] { obj := some "Y" } s with | (a, s) => (a.obj, s)
    addType := fun m t s => match full "addtype" "addtype" [m, t] {} s with | (a, s) => (a.num, s)
    defInit := fun s => match full "definit" "definit" [] { obj := some "D" } s with | (a, s) => (a.obj, s) }

def told (t : String) (s : D) : D := { s with rest := note s!"{t} {showE s.exc} {fields s}" s.rest }
def showB : Bool → String | true => "None" | false => "NULL"
/-- The calls of an answer, in a world of this depth; deeper ones are not made -/
def subs : Nat → List Sub → D → D
  | 0, _, s => s
  | n + 1, l, s => l.foldl (fun s c =>
      let W := world (subs n)
      let s := { s with exc := none }
      match c with
      | .put x => match put_ W x 1 "None" s with | (ok, s) => told s!"- put {showB ok}" s
      | .get => match getNowait_ W 99 "None" "C0" s with | some (x, s) => told s!"- get {sh x}" s | none => told "no end" s
      | .clear => match clear_ W s with | (r, s) => told s!"- clear {r}" s) s

def one (fn : String) (n : Int) (x y : String) (s : D) : D :=
  let W := world (subs 2)
  let s := { s with exc := none }
  let num (v : Int) (s : D) : D := told s!"{fn} {v}" s
  let ob (v : Option String) (s : D) : D := told s!"{fn} {sh v}" s
  let some_ (r : Option (Option String × D)) : D := match r with | some (v, s) => ob v s | none => told "no end" s
  match fn with
  | "state" => num (if state_ W x = (if x = "M1" then "S1" else "S0") then 1 else 0) s
  | "init" => let r := init_ W s; num r.1 r.2
  | "at" => ob (at_ n.toNat s) s
  | "fini" => num 0 (fini_ W s)
  | "resize" => let r := resize_ W n.toNat s; num r.1 r.2
  | "bufget" => let r := bufGet_ W s; ob r.1 r.2
  | "bufput" => let r := bufPut_ W x s; num r.1 r.2
  | "len" => num (len_ s) s
  | "isempty" => num (if isEmpty_ s then 1 else 0) s
  | "clear" => let r := clear_ W s; num r.1 r.2
  | "dealloc" => num 0 (dealloc_ W "self" s)
  | "new" => let r := new_ W "T" s; ob r.1 r.2
  | "handoff" => let r := handoff_ W x (if y = "NULL" then none else some y) (n ≠ 0) s; num (if r.1 then 1 else 0) r.2
  | "put" => let r := put_ W x n y s; told s!"{fn} {showB r.1}" r.2
  | "putnowait" => let r := putNowait_ W "None" x s; told s!"{fn} {showB r.1}" r.2
  | "emptyerror" => let r := emptyError_ W x s; ob r.1 r.2
  | "get" => some_ (get_ W 99 x n y s)
  | "getnowait" => some_ (getNowait_ W 99 "None" x s)
  | "empty" => num (empty_ s) s
  | "qsize" => num (qsize_ s) s
  | "sizeof" => num (sizeof_ s) s
  | "exec" => let r := exec_ W x s; num r.1 r.2
  | "pyinit" => let r := pyInit_ W s; ob r.1 r.2
  | _ => told "unknown" s

def handler : Handler := fun fn j => if fn ≠ "run" then none else some do
  let str (j : Json) (k : String) := do (← j.getObjVal? k).getStr?
  let opt (j : Json) (k : String) : Except String (Option String) := do let t ← str j k; pure (if t = "NULL" then none else some t)
  let arr (j : Json) (k : String) := do pure (← (← j.getObjVal? k).getArr?).toList
  let tapes ← (← arr j "tapes").mapM fun p => do
    let p ← p.getArr?
    let l ← (← p[1]!.getArr?).toList.mapM fun a => do
      let subs ← (← arr a "subs").mapM fun t => do let t ← t.getStr?; pure (if t = "get" then Sub.get else if t = "clear" then .clear else .put t)
      let e ← str a "exc"
      pure ({ obj := ← opt a "obj", num := ← (← a.getObjVal? "num").getInt?, exc := if e = "" then none else some e, subs := subs } : Ans)
    pure (← p[0]!.getStr?, l)
  let times ← (← arr j "times").mapM fun p => do
    let p ← p.getArr?
    pure (← p[0]!.getStr?, match p[1]!.getInt? with | .ok v => Except.ok v | .error _ => .error (p[1]!.getStr?.toOption.getD ""))
  let mut s : D := ⟨none, false, Buf.zero, none, ⟨[], tapes, times, 0, [(some "E0", none), (some "E1", none)]⟩⟩
  for c in ← arr j "calls" do
    let f ← str c "f"; let n ← (← c.getObjVal? "n").getInt?; let x ← str c "x"; let y ← str c "y"
    -- what an assertion of the file asks for
    if f = "bufget" ∧ s.buf.num = 0 ∨ f = "resize" ∧ max 8 n.toNat < s.buf.num ∨ f = "at" ∧ s.buf.num ≤ n.toNat then continue
    let full := f = "resize" ∧ max 8 n.toNat = s.buf.num
    if f = "fill" then
      for _ in List.range n.toNat do s := { (put_ (world (subs 2)) x 1 "None" s).2 with exc := none }
      s := told "fill" s
    else if f = "set" then s := { s with waiting := n ≠ 0, weak := if y = "NULL" then none else some y }
    else s := one f n x y s
    s := { s with rest := note s!"[{" ".intercalate (s.buf.items.map sh)}]" s.rest }
    -- the next place is behind the array: no caller asks for this
    if full then break
  let st := s.rest.states.map fun p => sh p.1 ++ " " ++ sh p.2
  pure (Json.mkObj [("ok", .arr ((s.rest.log ++ st).map Json.str).toArray)])

end PyLean.CoreLibs.Qsm.Diff

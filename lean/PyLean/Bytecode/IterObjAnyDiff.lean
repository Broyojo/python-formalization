import Lean.Data.Json
import PyLean.DiffCore
import PyLean.Bytecode.IterObjAny

/-! Difftest handlers for `difftest/bytecode_iterany_diff.py`: the models of `IterObjAny.lean` over
scripted worlds. A callback runs the next script: it logs its call, may use the iterator it is
called from again through the model itself, and answers or raises. -/

namespace PyLean.Bytecode.IterObj.Any.Diff

open Lean PyLean PyLean.Diff PyLean.Bytecode.IterObj PyLean.Bytecode.IterObj.Any

structure X where
  cls : String
  msg : String
  value : Json := .null

def errs : Errs X where
  isIndexError e := e.cls = "IndexError" || e.cls = "MyIE"
  isStopIteration e := e.cls = "StopIteration" || e.cls = "MySI"
  new c m := { cls := c, msg := m }

structure St where
  log : List String := []
  a : List Json := []
  b : List Json := []

def St.ev (s : St) (e : String) : St := { s with log := s.log ++ [e] }

def optArr (j : Json) (k : String) : List Json :=
  match j.getObjVal? k with | .ok (.arr a) => a.toList | _ => []

def intOf (j : Json) : Int := ((j.getStr?.toOption).bind (·.toInt?)).getD 0

def showJ : Json → String
  | .str s => s
  | j => j.compress

/-- The effects of a script on the iterator: `next(it)` and `it.__setstate__(v)`. -/
def play {ι : Type} (next : ι × St → (ι × St) × Nx Json X) (set : Int → ι → ι) (sc : Json) (st : ι × St) : ι × St :=
  (optArr sc "eff").foldl (fun st e =>
    match e.getArrVal? 0 with
    | .ok (.str "next") =>
      match next st with
      | ((it, s), .item v) => (it, s.ev s!"n:{showJ v}")
      | ((it, s), .stop) => (it, s.ev "n!StopIteration")
      | ((it, s), .raise x) => (it, s.ev s!"n!{x.cls}")
    | _ => (set (intOf ((e.getArrVal? 1).toOption.getD .null)) st.1, st.2)) st

def ans (sc : Json) (msg : String) : Except X Json :=
  match sc.getObjVal? "x" with
  | .ok (.str c) => .error { cls := c, msg }
  | _ => .ok ((sc.getObjVal? "r").toOption.getD .null)

def encX (x : X) : Json := toJson ["exc", x.cls, x.msg]
def okJ (v : Json) : Json := .arr #["ok", v]
def encNx : Nx Json X → Json
  | .item v => okJ v
  | .stop => "NULL"
  | .raise x => encX x

/-! ## `iter(seq)` -/

def setIx (v : Int) (it : SeqIt Json) : SeqIt Json :=
  let r := (iterSetstate ⟨it.seq.isSome, it.index⟩ (.long v)).1
  { it with index := r.index }

/-- `PySequence_GetItem` of a class without `__len__`: `__getitem__(i)`. The fuel bounds the depth
of the re-entry. -/
def seqWorld (seqs : List String) : Nat → SeqWorld St Json X
  | 0 => { errs with seqCheck := fun _ => true, oom := fun _ => none, file := ""
                     getItem := fun _ _ st => (st, .error { cls := "model", msg := "fuel" }) }
  | n + 1 => { errs with
      seqCheck := fun a => seqs.contains (showJ a)
      oom := fun _ => none
      file := "Objects/iterobject.c"
      getItem := fun _ i (it, s) =>
        let s := s.ev s!"get:{i}"
        let (sc, rest) := match s.a with
          | [] => (Json.mkObj [("x", "IndexError")], [])
          | sc :: r => (sc, r)
        let st := play (seqNext (seqWorld seqs n)) setIx sc (it, { s with a := rest })
        match ans sc "s" with
        | .error x =>
          if (errs.isIndexError x || errs.isStopIteration x) && st.1.seq.isNone then
            (st, .error { cls := "ValueError", msg := "guard" })
          else (st, .error x)
        | r => (st, r) }

def runSeq (j : Json) : Except String Json := do
  let W := seqWorld ["S"] 50
  let s0 : St := { a := optArr j "scripts" }
  match seqIterNew W s0 "S" with
  | (_, .error x) => pure (encX x)
  | (s, .ok it) =>
    let sh (it : SeqIt Json) : Json := if it.seq.isSome then toJson it.index else .null
    let mut st := (it, s)
    let mut out := #[sh it]
    for op in optArr j "ops" do
      match op.getArrVal? 0 with
      | .ok (.str "next") =>
        let (st', r) := seqNext W st
        st := st'
        out := out.push (.arr #[encNx r, sh st.1])
      | _ =>
        st := (setIx (intOf ((op.getArrVal? 1).toOption.getD .null)) st.1, st.2)
        out := out.push (.arr #[okJ .null, sh st.1])
    pure (.mkObj [("out", .arr out), ("log", toJson st.2.log)])

/-! ## `iter(callable, sentinel)` -/

/-- `PyObject_IsTrue` of what the `__eq__` of the script answers; `NotImplemented` leaves it to the
other operand, an `int`, and then to identity. -/
def truth : Json → Bool
  | .bool b => b
  | .str "two" => true
  | _ => false

def callWorld : Nat → CallWorld St Json X
  | 0 => { errs with oom := fun _ => none
                     call := fun _ st => (st, .error { cls := "model", msg := "fuel" })
                     eq := fun _ _ st => (st, .error { cls := "model", msg := "fuel" })
                     lookupIter := fun st => (st, .ok none) }
  | n + 1 =>
    let next := callNext (callWorld n)
    { errs with
      oom := fun _ => none
      call := fun _ (it, s) =>
        let (sc, rest) := match s.a with
          | [] => (Json.mkObj [("x", "StopIteration")], [])
          | sc :: r => (sc, r)
        let st := play next (fun _ it => it) sc (it, { s.ev "call" with a := rest })
        (st, ans sc "c")
      eq := fun a b (it, s) =>
        if a == b then ((it, s), .ok true)
        else
          let (sc, rest) := match s.b with
            | [] => (Json.mkObj [("r", false)], [])
            | sc :: r => (sc, r)
          let st := play next (fun _ it => it) sc (it, { s.ev s!"eq:{showJ b}" with b := rest })
          (st, (ans sc "q").map truth)
      lookupIter := fun st => (st, .ok (some "iter")) }

def runCall (j : Json) : Except String Json := do
  let W := callWorld 50
  let s0 : St := { a := optArr j "calls", b := optArr j "eqs" }
  match callIterNew W s0 "f" "sent" with
  | (_, .error x) => pure (encX x)
  | (s, .ok it) =>
    let mut st := (it, s)
    let mut out := #[]
    for op in optArr j "ops" do
      let r ← match op.getArrVal? 0 with
        | .ok (.str "next") => do
          let (st', r) := callNext W st
          st := st'
          pure (encNx r)
        | _ => do
          let m ← (← op.getArrVal? 1).getStr?
          let sc ← op.getArrVal? 2
          let W' := { W with lookupIter := fun (st : CallIt Json × St) =>
            match m with
            | "normal" => (st, .ok (some "iter"))
            | "dict" => (st, .ok (some (toJson 7)))
            | "empty" => (st, .ok none)
            | _ =>
              let st := play (callNext W) (fun _ it => it) sc (st.1, st.2.ev "look:iter")
              match ans sc "iter" with
              | .error x => if x.cls = "KeyError" then (st, .ok none) else (st, .error x)
              | .ok v => (st, .ok (some v)) }
          let (st', r) := callReduce W' st
          st := st'
          pure (match r with
            | .error x => encX x
            | .ok (.live f c s) => if c == "f" && s == "sent" then okJ (.arr #[f, true]) else "wrong pair"
            | .ok (.done f) => okJ (.arr #[f, false]))
      out := out.push (.arr #[r, toJson (st.1.callable.isSome && st.1.sentinel.isSome)])
    pure (.mkObj [("out", .arr out), ("log", toJson st.2.log)])

/-! ## `anext(aiter, default)` -/

/-- Objects: `w` the wrapped awaitable, the iterators it can answer with, and any value. -/
inductive O where
  | w
  | wrapper
  | it
  | list
  | fresh
  | other (coro iter : Bool) (name : String)
  | val (j : Json)

structure ASt where
  log : List String := []
  aw : List Json
  its : List Json
  lst : List Json
  /-- steps taken by the coroutine, generator or `asend` object -/
  pos : Nat := 0

def slots (j : Json) (k : String) : CoroSlots ASt O X where
  awaitableIter _ s := (s, .error { cls := "model", msg := "awaitableIter" })
  hasIternext o := match o with | .w => k ≠ "coro" | .other _ i _ => i | _ => true
  amAwait _ s := (s, .ok .wrapper)
  iterCheck o := match o with | .other _ i _ => i | .val _ => false | _ => true
  fqName o := match o with | .w => "pf.O.Aw" | .other _ _ n => n | _ => "?"
  tpName _ := match k with
    | "gen" => "generator"
    | k => (((j.getObjVal? "names").toOption.bind fun n => (n.getObjValAs? String k).toOption)).getD k
  typeError m := { cls := "TypeError", msg := m }
  getattr o _ s := (s, .ok o)
  callable _ := true
  call o _ s := (s, .ok o)
  tupleItems _ := none
  isStopAsync e := e.cls = "StopAsyncIteration" || e.cls = "MySA"
  stopIteration v := { cls := "StopIteration", msg := "", value := match v with | .val v => v | _ => "?" }
  isCoro o := match o with | .w => k = "coro" | .other c _ _ => c | _ => false
  isCoroGen o := match o with | .w => k = "cogen" | _ => false
  awaitSlot o := match o, k with
    | .w, "aw" => some fun s =>
      let (m, rest) := match s.aw with | [] => ("it", []) | m :: r => (showJ m, r)
      let s := { s with aw := rest, log := s.log ++ ["await"] }
      match m with
      | "it" => (s, .ok .it)
      | "list" => (s, .ok .list)
      | "fresh" => (s, .ok .fresh)
      | "int" => (s, .ok (.other false false "int"))
      | "none" => (s, .ok (.other false false "NoneType"))
      | "iterable" => (s, .ok (.other false false "pf.Q.Iterable"))
      | "coro" | "cogen" => (s, .ok (.other true (m = "cogen") m))
      | c => (s, .error { cls := c, msg := "a", value := "a" })
    | .w, "asend" => some fun s => (s, .ok .w)
    | _, _ => none

def anextWorld (j : Json) (k : String) : AwWorld ASt O X :=
  let items := optArr j "items"
  { (slots j k).env with
    oom := fun _ => none
    iternext := fun o s =>
      match o with
      | .it =>
        let (sc, rest) := match s.its with
          | [] => (Json.mkObj [("x", "StopIteration")], [])
          | sc :: r => (sc, r)
        let s := { s with its := rest, log := s.log ++ ["step"] }
        match ans sc "i" with
        | .ok v => (s, .item (.val v))
        | .error x => (s, .raise { x with value := "i" })
      | .list => match s.lst with
        | [] => (s, .stop)
        | v :: r => ({ s with lst := r }, .item (.val v))
      | .fresh => (s, .item (.val (toJson 7)))
      | _ =>
        let p := s.pos
        let s := { s with pos := p + 1 }
        if k = "asend" then
          if p > 0 then (s, .raise { cls := "RuntimeError", msg := "cannot reuse already awaited __anext__()/asend()" })
          else match items with
            | [] => (s, .raise { cls := "StopAsyncIteration", msg := "" })
            | v :: _ => (s, .raise { cls := "StopIteration", msg := "", value := v })
        else match items[p]? with
          | some v => (s, .item (.val v))
          | none =>
            if p > items.length then
              if k = "coro" then (s, .raise { cls := "RuntimeError", msg := "cannot reuse already awaited coroutine" })
              else (s, .stop)
            else match optArr j "end" with
              | [.str "x", .str c] => (s, .raise { cls := c, msg := "e" })
              | [_, .null] => (s, .stop)
              | [_, v] => (s, .raise { cls := "StopIteration", msg := "", value := v })
              | _ => (s, .stop) }

def runAnext (j : Json) : Except String Json := do
  let k ← getStr j "w"
  let dflt ← getStr j "dflt"
  let W := anextWorld j k
  let s0 : ASt := { aw := optArr j "aw", its := optArr j "its", lst := optArr j "items" }
  match anextNew W s0 .w (.val (.str "default")) with
  | (_, .error x) => pure (encX x)
  | (s, .ok obj) =>
    let mut s := s
    let mut out := #[]
    for _ in List.range (← getNat j "n") do
      let (s', r) := anextNext W obj s
      s := s'
      out := out.push (match r with
        | .item (.val v) => okJ v
        | .item _ => "?"
        | .stop => "NULL"
        | .raise x =>
          if x.cls = "StopIteration" && x.value == "default" then
            if dflt = "None" then .arr #["exc", "StopIteration", .null] else "default"
          else if x.cls = "StopIteration" || x.cls = "MySI" then .arr #["exc", toJson x.cls, x.value]
          else encX x)
    pure (.mkObj [("out", .arr out), ("log", toJson s.log)])

def runNew (j : Json) : Except String Json := do
  let a ← getStr j "a"
  let b ← getStr j "b"
  let seqs ← (← (← field j "seqs").getArr?).toList.mapM (·.getStr?)
  let r ← match ← getStr j "kind" with
    | "seq" => pure (match (seqIterNew (seqWorld seqs 1) {} (.str a)).2 with
        | .error x => encX x
        | .ok it => .arr #[it.seq.getD .null, toJson it.index])
    | "call" => pure (match (callIterNew (callWorld 1) {} (.str a) (.str b)).2 with
        | .error x => encX x
        | .ok it => .arr #[it.callable.getD .null, it.sentinel.getD .null])
    | _ => pure (match (anextNew (anextWorld j "aw") { aw := [], its := [], lst := [] } (.val a) (.val b)).2 with
        | .error x => encX x
        | .ok ⟨.val x, .val y⟩ => .arr #[x, y]
        | .ok _ => "?")
  pure (.mkObj [("r", r), ("log", toJson ([] : List String))])

def run? (fn : String) (j : Json) : Option (Except String Json) :=
  let ok := Option.some ∘ Except.map fun r => Json.mkObj [("ok", r)]
  match fn with
  | "itany_seq" => ok (runSeq j)
  | "itany_new" => ok (runNew j)
  | "itany_call" => ok (runCall j)
  | "itany_anext" => ok (runAnext j)
  | _ => none

end PyLean.Bytecode.IterObj.Any.Diff

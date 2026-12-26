import Lean.Data.Json
import PyLean.DiffCore
import PyLean.Bytecode.IterObjMethods
import PyLean.Bytecode.IterObjAnyDiff

/-!
Difftest handlers for `difftest/bytecode_iterobj_diff.py`: concrete instances of `SeqEnv`
and `AwEnv` for the scenario objects the script builds, run through the models of
`IterObjMethods.lean`.

* `fn = "seqiter_m"`: a script of `next`/`__length_hint__`/`__setstate__`/`__reduce__` on
  `iter(seq)`, with a `__len__` that may raise, lie or re-enter the iterator and a builtins
  mapping that may lack or rebind `iter` or move the iterator.
* `fn = "anext_m"`: one `send`/`throw`/`close` on `anext(aiter, 'D')` and the Python-level
  calls it made, in order.

The environments model what the script's objects do (and `slot_sq_length`,
`PyMapping_GetOptionalItem` on a dict subclass, the `coroutine_wrapper` methods of a
just-created coroutine); the functions under test are the models themselves.
-/

namespace PyLean.Bytecode.IterObj

open Lean PyLean PyLean.Diff

/-! ## `seqiter_m` -/

/-- Objects of the sequence scenario. -/
inductive SObj where
  | seq
  | builtinIter
  | int (n : Int)
  | str (s : String)

def SObj.enc : SObj → Json
  | .seq => toJson "seq"
  | .builtinIter => toJson "iter"
  | .int n => toJson n
  | .str s => toJson s

/-- `Seq.__getitem__` of the script. -/
def scriptGet (script : Array Int) (i : Int) : Py Int :=
  if i < 0 then .error (.indexError "out") else
  match (script[i.toNat]?).getD (-1) with
  | -1 => .error (.indexError "out")
  | -2 => .error .stopIteration
  | -3 => .error (.valueError "v")
  | a => .ok a

/-- `for _ in it: pass`: `tp_iternext` until `NULL`. -/
def exhaust (script : Array Int) : Nat → SeqIter → SeqIter × Py Unit
  | 0, it => (it, .error .modelFuel)
  | n + 1, it =>
    match iterIternext (scriptGet script) it with
    | (it', .ok (some _)) => exhaust script n it'
    | (it', .ok none) => (it', .ok ())
    | (it', .error e) => (it', .error e)

/-- `slot_sq_length` on what `__len__` returned, `Objects/typeobject.c:10720-10745`. -/
def slotLen (v : Int) : Py Nat :=
  if v < 0 then .error (.valueError "__len__() should return >= 0")
  else if ssizeMax < v then .error (.overflowError "cannot fit 'int' into an index-sized integer")
  else .ok v.toNat

/-- The `__setstate__` argument the script passes. -/
def longArgOf (k : String) (v : Int) : LongArg :=
  match k with
  | "i" | "isub" => .long v
  | "b" => .long (if v = 0 then 0 else 1)
  | _ => .other

def seqEnvOf (script : Array Int) (lenMode : String) (lenArg : Int) (bmode : String) :
    SeqEnv Unit SObj where
  hasLen := fun _ => lenMode != "none"
  size := fun _ st =>
    let fuel := script.size + 2
    match lenMode with
    | "honest" => (st, .ok script.size)
    | "lie" => (st, slotLen lenArg)
    | "bool" => (st, .ok 1)
    | "raise" => (st, .error (.valueError "len"))
    | "str" => (st, .error (.typeError "'str' object cannot be interpreted as an integer"))
    | "float" => (st, .error (.typeError "'float' object cannot be interpreted as an integer"))
    | "set" =>
      match iterSetstate st.1 (.long lenArg) with
      | (it', .ok ()) => ((it', st.2), .ok script.size)
      | (it', .error e) => ((it', st.2), .error e)
    | "exhaust" =>
      match exhaust script fuel st.1 with
      | (it', .ok ()) => ((it', st.2), .ok script.size)
      | (it', .error e) => ((it', st.2), .error e)
    | _ =>
      match iterIternext (scriptGet script) st.1 with
      | (it', .ok (some _)) => ((it', st.2), .ok script.size)
      | (it', .ok none) => ((it', st.2), .error .stopIteration)
      | (it', .error e) => ((it', st.2), .error e)
  lookupIter := fun st =>
    match bmode with
    | "normal" => (st, .ok (some .builtinIter))
    | "dict42" => (st, .ok (some (.int 42)))
    | "empty" => (st, .ok none)
    | "sub_raise" => (st, .error (.valueError "bd"))
    | "sub_key" => (st, .ok none)
    | "sub_exhaust" =>
      match exhaust script (script.size + 2) st.1 with
      | (it', .ok ()) => ((it', st.2), .ok (some (.str "I")))
      | (it', .error e) => ((it', st.2), .error e)
    | _ =>
      match iterSetstate st.1 (.long 1) with
      | (it', .ok ()) => ((it', st.2), .ok (some (.str "I")))
      | (it', .error e) => ((it', st.2), .error e)

def excJ (e : PyExc) : Json := Json.arr #[toJson "exc", toJson e.className, toJson e.message]

def parseInt (s : String) : Except String Int :=
  match s.toInt? with
  | some i => pure i
  | none => throw s!"bad int {s}"

def runSeqiterM (j : Json) : Except String Json := do
  let script ← (← field j "script").getArr?
  let script ← script.mapM (·.getInt?)
  let len ← (← field j "len").getArr?
  let lenMode ← (len[0]?.getD Json.null).getStr?
  let lenArg ← parseInt (← (len[1]?.getD Json.null).getStr?)
  let bmode ← getStr j "builtins"
  let E := seqEnvOf script lenMode lenArg bmode
  let ops ← (← field j "ops").getArr?
  let mut st : SeqSt Unit := (seqIterNew, ())
  let mut out : Array Json := #[]
  for o in ops do
    let op ← (o.getArrVal? 0 >>= (·.getStr?))
    let a ← o.getArrVal? 1
    let ak ← (a.getArrVal? 0 >>= (·.getStr?))
    let av ← parseInt (← (a.getArrVal? 1 >>= (·.getStr?)))
    match op with
    | "next" =>
      let (it', r) := iterIternext (scriptGet script) st.1
      st := (it', st.2)
      out := out.push (match r with
        | .ok (some v) => Json.arr #[toJson "ok", toJson v]
        | .ok none => excJ .stopIteration
        | .error e => excJ e)
    | "hint" =>
      let (st', r) := iterLen E .seq st
      st := st'
      out := out.push (match r with
        | .ok (.num n) => Json.arr #[toJson "ok", toJson n]
        | .ok .notImplemented => Json.arr #[toJson "ok", toJson "NotImplemented"]
        | .error e => excJ e)
    | "set" =>
      let (it', r) := iterSetstate st.1 (longArgOf ak av)
      st := (it', st.2)
      out := out.push (match r with
        | .ok () => Json.arr #[toJson "ok", Json.null]
        | .error e => excJ e)
    | _ =>
      let (st', r) := iterReduce E .seq st
      st := st'
      out := out.push (match r with
        | .ok (.live f s i) => Json.arr #[toJson "red", f.enc, s.enc, toJson i]
        | .ok (.done f) => Json.arr #[toJson "red", f.enc, Json.null, Json.null]
        | .error e => excJ e)
  pure (Json.mkObj [("ok", Json.arr out)])

/-! ## `anext_m` -/

/-- Objects of the `anext` scenario: plain values as the script encodes them, `5` as
returned by `__anext__`, the `Aw` awaitable, its `It` iterator, a native coroutine and its
`coroutine_wrapper`, a bound method, and the non-callable `5` stored as a method. -/
inductive AObj where
  | val (j : Json)
  | int5
  | aw
  | it
  | coro
  | wrapper
  | meth (owner m : String)
  | five

structure AExc where
  cls : String
  msg : String
  value : Option Json

def AObj.enc : AObj → Json
  | .val j => j
  | _ => toJson "<obj>"

def strOfJ (j : Json) : String :=
  match j.getStr? with
  | .ok s => s
  | .error _ => j.compress

def aerr (cls msg : String) : AExc := ⟨cls, msg, none⟩

def awEnvOf (itModes : String → String) (awMode coroMode : String) :
    AwEnv (Array String) AObj AExc where
  awaitableIter := fun o s =>
    match o with
    | .int5 => (s, .error (aerr "TypeError" "'int' object can't be awaited"))
    | .aw =>
      let s := s.push "await"
      match awMode with
      | "it" => (s, .ok .it)
      | "raise" => (s, .error (aerr "ValueError" "aw"))
      | "sai" => (s, .error (aerr "StopAsyncIteration" "aw"))
      | "nonit" => (s, .error (aerr "TypeError" "Aw.__await__() must return an iterator, not int"))
      | _ => (s, .error (aerr "TypeError" "Aw.__await__() must return an iterator, not coroutine"))
    | o => (s, .ok o)
  hasIternext := fun o => match o with | .coro => false | _ => true
  amAwait := fun o s => match o with
    | .coro => (s, .ok .wrapper)
    | _ => (s, .error (aerr "model" "am_await"))
  iterCheck := fun o => match o with | .wrapper => true | _ => false
  fqName := fun _ => "?"
  tpName := fun o => match o with | .five => "int" | _ => "?"
  typeError := fun m => aerr "TypeError" m
  getattr := fun o m s =>
    match o with
    | .it =>
      match itModes m with
      | "missing" => (s, .error (aerr "AttributeError" s!"'It' object has no attribute '{m}'"))
      | "nocall" => (s, .ok .five)
      | _ => (s, .ok (.meth "It" m))
    | .wrapper => (s, .ok (.meth "wrapper" m))
    | _ => (s, .error (aerr "model" "getattr"))
  callable := fun o => match o with | .five => false | _ => true
  call := fun f xs s =>
    match f with
    | .meth "It" m =>
      let s := s.push s!"{m}:{xs.length}"
      match itModes m with
      | "ret" => (s, .ok (.val (Json.mkObj [("t", Json.arr #[toJson "r", toJson m,
          Json.mkObj [("t", Json.arr (xs.map AObj.enc).toArray)]])])))
      | "valerr" => (s, .error (aerr "ValueError" m))
      | "sai" => (s, .error (aerr "StopAsyncIteration" m))
      | _ => (s, .error ⟨"StopIteration", m, some (toJson m)⟩)
    | .meth "wrapper" m =>
      let body : Except AExc AObj :=
        match coroMode with
        | "coro_ret" => .error ⟨"StopIteration", "cv", some (toJson "cv")⟩
        | "coro_sai" => .error (aerr "StopAsyncIteration" "")
        | _ => .error (aerr "ValueError" "c")
      match m with
      | "send" =>
        match xs with
        | [.val Json.null] => (s, body)
        | [_] => (s, .error (aerr "TypeError" "can't send non-None value to a just-started coroutine"))
        | _ => (s, .error (aerr "TypeError"
            s!"coroutine_wrapper.send() takes exactly one argument ({xs.length} given)"))
      | "throw" =>
        match xs with
        | [] => (s, .error (aerr "TypeError" "throw expected at least 1 argument, got 0"))
        | _ :: .val v :: _ =>
          (s, .error (aerr "ValueError" ((v.getObjValAs? String "inst").toOption.getD "")))
        | _ => (s, .error (aerr "ValueError" ""))
      | _ => (s, .ok (.val Json.null))
    | _ => (s, .error (aerr "model" "call"))
  tupleItems := fun o =>
    match o with
    | .val j =>
      match (j.getObjVal? "t").toOption <|> (j.getObjVal? "ts").toOption with
      | some (.arr xs) => some (xs.toList.map AObj.val)
      | _ => none
    | _ => none
  isStopAsync := fun e => e.cls == "StopAsyncIteration"
  stopIteration := fun v => ⟨"StopIteration", strOfJ v.enc, some v.enc⟩

def runAnextM (j : Json) : Except String Json := do
  let kind ← getStr j "wrapped"
  let itj ← field j "it"
  let modeOf (m : String) : String := ((itj.getObjValAs? String m).toOption).getD "missing"
  let meth ← getStr j "meth"
  let args ← (← field j "args").getArr?
  let wrapped : AObj :=
    if kind == "int" then .int5
    else if kind.startsWith "coro_" then .coro
    else .aw
  let E := awEnvOf modeOf kind kind
  let obj : AnextObj AObj := ⟨wrapped, .val (toJson "D")⟩
  let (log, r) := match meth with
    | "send" => anextSend E obj (.val (args[0]?.getD Json.null)) #[]
    | "throw" => anextThrow E obj (.val (Json.mkObj [("t", Json.arr args)])) #[]
    | _ => anextClose E obj #[]
  let res := match r with
    | .ok v => Json.arr #[toJson "ok", v.enc]
    | .error e => Json.arr #[toJson "exc", toJson e.cls, toJson e.msg, e.value.getD Json.null]
  pure (Json.mkObj [("ok", Json.mkObj [("res", res), ("log", toJson log)])])

def runMethods? (fn : String) (j : Json) : Option (Except String Json) :=
  match fn with
  | "seqiter_m" => some (runSeqiterM j)
  | "anext_m" => some (runAnextM j)
  | _ => Any.Diff.run? fn j

end PyLean.Bytecode.IterObj

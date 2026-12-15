import PyLean.DiffCore
import PyLean.TextLibs.ShlexObj

/-! `shlex.*` difftest cases; see `difftest/textlibs_diff.py`. -/

namespace PyLean.TextLibs.Shlex

open Lean PyLean PyLean.Diff

def nats (j : Json) : Except String (List Nat) := do
  (← j.getArr?).toList.mapM Json.getNat?

def strOpt (j : Json) (k : String) (d : List Nat) : Except String (List Nat) :=
  match j.getObjVal? k with
  | .ok v => nats v
  | .error _ => pure d

def strOf (s : List Nat) : String := String.mk (s.map Char.ofNat)

def excOf (j : Json) : Except String PyExc := do
  let a ← j.getArr?
  let cls ← (a.getD 0 Json.null).getStr?
  let msg ← (a.getD 1 Json.null).getStr?
  return match cls with
    | "ValueError" => .valueError msg
    | "TypeError" => .typeError msg
    | "OverflowError" => .overflowError msg
    | c => .named c msg

/-- A stream: `{"s": [...], "fail": k, "close": true, "name": [...], "strerr": true}`. -/
def srcJ (j : Json) : Except String Src := do
  let s ← nats (← field j "s")
  let failAt : Option (Nat × PyExc) := match j.getObjVal? "fail" with
    | .ok v => (v.getNat?.toOption).map (·, .valueError "boom")
    | .error _ => none
  let closeErr : Option PyExc := match j.getObjVal? "close" with
    | .ok (.bool true) => some (.valueError "closefail")
    | _ => none
  let strv : Py (List Nat) ← match j.getObjVal? "strerr" with
    | .ok (.bool true) => pure (Except.error (PyExc.valueError "streamstrfail"))
    | _ => match j.getObjVal? "name" with
      | .ok v => do let s ← nats v; pure (Except.ok s)
      | .error _ => pure (Except.ok (toCps "<ShlexStream>"))
  return { data := s, failAt, closeErr, strv, sio := false }

/-- An `infile`: `null`, a `str`, or `{"obj": [...]}` / `{"objerr": true}`. -/
def infJ (j : Json) : Except String Inf :=
  match j with
  | .null => pure .none
  | .arr _ => do return .str (← nats j)
  | _ => match j.getObjVal? "obj" with
    | .ok v => do return .obj (.ok (← nats v))
    | .error _ => pure (.obj (.error (.valueError "strfail")))

/-- A `lineno`. -/
def lnJ (j : Json) : Except String LArg :=
  match j with
  | .null => pure .none
  | .num _ => do return .int (← j.getInt?)
  | .bool b => pure (.int (if b then 1 else 0))
  | _ => do
    match j.getObjVal? "p10" with
    | .ok v =>
      let k ← v.getNat?
      let neg := match j.getObjVal? "neg" with | .ok (.bool true) => true | _ => false
      return .int (if neg then -((10 : Int) ^ k) else (10 : Int) ^ k)
    | .error _ =>
    let tn ← getStr j "tn"
    match j.getObjVal? "iv" with
    | .ok v => return .num tn (.ok (← v.getInt?))
    | .error _ => match j.getObjVal? "ivp10" with
    | .ok v => return .num tn (.ok ((10 : Int) ^ (← v.getNat?)))
    | .error _ => match j.getObjVal? "iverr" with
      | .ok v => return .num tn (.error (← excOf v))
      | .error _ => return .other tn

/-- A `debug`: `{"int": v}`, `{"half": h}` (the float `h / 2`), `{"str": [...]}` or `{"none": true}`. -/
def dbgJ (j : Json) : Except String Dbg := do
  match j.getObjVal? "int" with
  | .ok v => return Dbg.ofInt (← v.getInt?)
  | .error _ => match j.getObjVal? "half" with
    | .ok v => return Dbg.ofHalf (← v.getInt?)
    | .error _ => match j.getObjVal? "str" with
      | .ok v => return Dbg.noCmp "str" !(← nats v).isEmpty
      | .error _ => return Dbg.noCmp "NoneType" false

/-- A non-negative `lineno` to set: an int or `{"p10": k}`. -/
def natJ (j : Json) : Except String Nat :=
  match j.getObjVal? "p10" with
  | .ok v => do return 10 ^ (← v.getNat?)
  | .error _ => j.getNat?

def tokJ (t : Option (List Nat)) : Json := match t with | some x => toJson x | none => Json.null

def infEnc : Inf → Json
  | .none => Json.null
  | .str s => toJson s
  | .obj _ => Json.str "obj"

/-- `lineno` as `[lineno % 1000003, lineno.bit_length()]`, so that a huge one fits in JSON. -/
def lnEnc (n : Nat) : Json := toJson [n % 1000003, if n = 0 then 0 else Nat.log2 n + 1]

def stateJ (o : Obj) : Json :=
  Json.arr #[infEnc o.infile, lnEnc o.l.lineno, tokJ (o.l.state.map (fun c => [c])), toJson o.l.token,
    toJson o.filestack.length, toJson o.l.pushback]

/-- The state reported at the end of a case: `stateJ`, `_pushback_chars` (when there are
punctuation characters) and what is left to read in `instream`. -/
def finalJ (o : Obj) : Json :=
  Json.arr #[stateJ o, if o.c.punct.isEmpty then Json.null else toJson o.l.chars,
    if o.l.src.sio && o.l.src.closed then Json.str "closed" else toJson o.l.src.data]

/-- What was printed, as one text. -/
def outJ (o : Obj) : Json := toJson (o.l.out.flatMap (· ++ [10]))

/-- The hook of a case. -/
def hookJ (mode : String) (files : List (List Nat × List Nat)) : Hook :=
  match mode with
  | "none" => fun o _ => (o, .ok none)
  | "raise" => fun o _ => (o, .error (.valueError "hookfail"))
  | "inc" => fun o t =>
    (o, if t == some (toCps "inc") then .ok (some (.str (toCps "inc"), .str (toCps "p q"))) else .ok none)
  | _ => sourcehook (fun nm => match files.lookup nm with
    | some c => .ok { data := c }
    | none => .error (.named "FileNotFoundError" ("nofile " ++ strOf nm)))

def errJ (e : PyExc) : Json := Json.mkObj [("exc", toJson e.className), ("msg", toJson e.message)]

/-- Run the ops of a `shlex.obj` case, stopping at the first exception; the object at the end. -/
def runOps (H : Hook) (n : Nat) : List Json → Obj → Except String (List Json × Obj)
  | [], o => pure ([], o)
  | op :: rest, o => do
    let a ← op.getArr?
    let k ← (a.getD 0 Json.null).getStr?
    let arg (i : Nat) := a.getD i Json.null
    let step (r : Obj × Py Json) : Except String (List Json × Obj) :=
      match r with
      | (o', .error e) => pure ([errJ e], o')
      | (o', .ok v) => do
        let (js, o'') ← runOps H n rest o'
        return (Json.mkObj [("ok", v)] :: js, o'')
    match k with
    | "get" => step (match getTok H n o with | (o', r) => (o', r.map tokJ))
    | "next" => step (match nextTok H n o with | (o', r) => (o', r.map tokJ))
    | "push" => step (match pushToken o (← nats (arg 1)) with | (o', r) => (o', r.map fun _ => Json.null))
    | "psrc" =>
      let sj := arg 1
      let ns : StreamArg ← match sj.getObjVal? "str" with
        | .ok v => pure (.str (← nats v))
        | .error _ => pure (.stream (← srcJ sj))
      step (match pushSource o ns (← infJ (arg 2)) with | (o', r) => (o', r.map fun _ => Json.null))
    | "pop" => step (match popSource o with | (o', r) => (o', r.map fun _ => Json.null))
    | "hook" =>
      let t : Option (List Nat) ← match arg 1 with
        | .null => pure none
        | v => pure (some (← nats v))
      step (match H o t with
        | (o', r) => (o', r.map fun r => match r with
          | some (.str nm, .stream s) => Json.arr #[toJson nm, toJson s.data]
          | some (.str nm, .str c) => Json.arr #[toJson nm, toJson c]
          | _ => Json.null))
    | "lead" => step (o, (errorLeader 4300 o (← infJ (arg 1)) (← lnJ (arg 2))).map toJson)
    | "print" => step (match printTokens H n (n + 2) o with | (o', r) => (o', r.map fun _ => Json.null))
    | "state" => step (o, .ok (stateJ o))
    | "dbg" => step ({ o with c := { o.c with debug := ← dbgJ (arg 1) } }, .ok Json.null)
    | "setln" => step ({ o with l := { o.l with lineno := ← natJ (arg 1) } }, .ok Json.null)
    | _ => throw s!"unknown op {k}"

/-- An item of `join`: a `str`, or an object with a `__bool__` that returns or raises. -/
def qargJ (j : Json) : Except String QArg :=
  match j with
  | .arr _ => do return .str (← nats j)
  | _ => match j.getObjVal? "raise" with
    | .ok _ => pure (.other "Obj" (.error (.valueError "boom")))
    | .error _ => do return .other "Obj" (.ok (← getBool j "truth"))

def run (fn : String) (j : Json) : Except String Json := do
  match fn with
  | "shlex.split" =>
    let a : Option StreamArg ← match j.getObjVal? "s" with
      | .ok .null => pure none
      | .ok v => pure (some (.str (← nats v)))
      | .error _ => pure (some (.stream (← srcJ (← field j "stream"))))
    return encPy (fun (r : List (Option (List Nat))) => toJson (r.map tokJ)) (split a (← getBool j "comments") (← getBool j "posix"))
  | "shlex.obj" =>
    let ij ← field j "init"
    let inst : InArg ← match (← getStr ij "in") with
      | "none" => pure .none
      | "str" => pure (.str (← nats (← field ij "s")))
      | _ => pure (.stream (← srcJ ij))
    let pc : PArg ← match (← field ij "punct") with
      | .bool b => pure (.bool b)
      | .null => pure .none
      | v => pure (.str (← nats v))
    let stdin ← nats (← field j "stdin")
    let files ← (← (← field j "files").getArr?).toList.mapM fun f => do
      let p ← f.getArr?
      return (← nats (p.getD 0 Json.null), ← nats (p.getD 1 Json.null))
    let o := init { data := stdin } inst (← infJ (← field ij "infile")) (← getBool ij "posix") pc
    let src : Option (List Nat) ← match (← field j "source") with
      | .null => pure none
      | v => pure (some (← nats v))
    let d ← match j.getObjVal? "debug" with
      | .ok v => dbgJ v
      | .error _ => pure (Dbg.ofInt 0)
    let c0 := o.c
    let c : Cfg := { c0 with
      whitespaceSplit := ← getBool j "wsplit"
      commenters := ← strOpt j "commenters" c0.commenters
      quotes := ← strOpt j "quotes" c0.quotes
      escape := ← strOpt j "escape" c0.escape
      debug := d }
    let o := { o with source := src, c }
    let n := (← getNat j "size") * 3 + 40
    let ops ← (← field j "ops").getArr?
    let (rs, o) ← runOps (hookJ (← getStr j "hook") files) n ops.toList o
    return Json.mkObj [("ok", Json.mkObj [("ops", Json.arr rs.toArray), ("final", finalJ o), ("stdout", outJ o)])]
  | "shlex.lex" =>
    let s ← nats (← field j "s")
    let posix ← getBool j "posix"
    let punct ← strOpt j "punct" []
    let failAt : Option (Nat × PyExc) := match j.getObjVal? "fail" with
      | .ok v => (v.getNat?.toOption).map (·, .valueError "boom")
      | .error _ => none
    let o0 := init {data := []} (.stream { data := s, failAt, sio := false }) .none posix (if punct.isEmpty then .bool false else .str punct)
    let c0 := o0.c
    let c : Cfg := { c0 with
      whitespaceSplit := ← getBool j "wsplit"
      commenters := ← strOpt j "commenters" c0.commenters
      quotes := ← strOpt j "quotes" c0.quotes
      escape := ← strOpt j "escape" c0.escape }
    let n := s.length * 3 + 16
    return encPy (fun (r : List (Option (List Nat))) => toJson r)
      (listAll (fun o _ => (o, .ok none)) n (n + 2) { o0 with c })
  | "shlex.quote" =>
    let a : QArg ← match j.getObjVal? "s" with
      | .ok v => pure (.str (← nats v))
      | .error _ =>
        let t ← match j.getObjVal? "raise" with
          | .ok _ => pure (.error (.valueError "boom") : Py Bool)
          | .error _ => pure (.ok (← getBool j "truth"))
        pure (.other "Obj" t)
    return encPy (fun (r : List Nat) => toJson r) (quote a)
  | "shlex.join" =>
    let items ← (← (← field j "args").getArr?).toList.mapM qargJ
    let stop : Option PyExc := match j.getObjVal? "stop" with
      | .ok (.bool true) => some (.valueError "iterfail")
      | _ => none
    return encPy (fun (r : List Nat) => toJson r) (join items stop)
  | _ => throw s!"unknown fn {fn}"

end PyLean.TextLibs.Shlex

import PyLean.Bytecode.CellObjDiff
import PyLean.DiffCore
import PyLean.Bytecode.StopIterErr
import PyLean.Bytecode.Specialize
import PyLean.Bytecode.FrameSet
import PyLean.Bytecode.IterObjDiff
import PyLean.Bytecode.GenObj.Diff
import PyLean.Bytecode.EnumObjDiff

/-!
Differential-testing handler for `bytecode` cases (`"mod": "bytecode"`).

* `fn = "run"`: `codes` is every code object of a compiled module (flat, nested
  code constants by index), `main` the module code. The model runs it from a fresh
  heap and reports what `print` wrote and the uncaught exception, if any.
* `fn = "names"`: `setup`, then `exec(inner, NS_G, NS_L)` with the setup's namespaces, then
  `post` (`runNames`).
* `fn = "table"`: decode a raw `co_exceptiontable` and look up an offset.
* `fn = "effect"`: `numPopped`/`numPushed` for an opcode number and an oparg.
-/

namespace PyLean.Bytecode

open Lean PyLean PyLean.Diff PyLean.Bytecode.Proto

/-- A constant from the dump, built on the heap at load time. -/
def loadConst : Nat → Json → RM Val
  | 0, _ => fault "constant too deep"
  | n + 1, j => do
    let tag := (j.getArrVal? 0).toOption.bind (·.getStr?.toOption) |>.getD ""
    let arg := (j.getArrVal? 1).toOption.getD .null
    match tag with
    | "n" => pure .none
    | "e" => pure .ellipsis
    | "t" => pure (.bool true)
    | "F" => pure (.bool false)
    | "i" =>
      match arg.getStr?.toOption.bind String.toInt? with
      | some i => pure (.int i)
      | none => fault "bad int constant"
    | "f" =>
      match arg.getStr?.toOption.bind String.toNat? with
      | some b => pure (.float (UInt64.ofNat b))
      | none => fault "bad float constant"
    | "s" => pure (.str (arg.getStr?.toOption.getD ""))
    | "b" =>
      match arg.getArr? with
      | .ok xs => pure (.bytes (xs.toList.map fun x => UInt8.ofNat (x.getNat?.toOption.getD 0)))
      | .error _ => fault "bad bytes constant"
    | "c" => pure (.code (arg.getNat?.toOption.getD 0 + 2))
    | "S" =>
      match arg.getArr? with
      | .ok #[a, b, c] => do
        alloc (.slice (← loadConst n a) (← loadConst n b) (← loadConst n c))
      | _ => fault "bad slice constant"
    | "T" =>
      match arg.getArr? with
      | .ok xs => mkTuple (← xs.toList.mapM (loadConst n))
      | .error _ => fault "bad tuple constant"
    | "Z" =>
      match arg.getArr? with
      | .ok xs =>
        let vs ← xs.toList.mapM (loadConst n)
        -- frozenset constants hold ints and strs in practice
        alloc (.set true (vs.toArray.map fun v =>
          (match v with
           | .int i => hashInt i
           | .str s => hashStr s
           | _ => 0, v)))
      | .error _ => fault "bad frozenset constant"
    | _ => fault "bad constant tag"

def natArr (j : Json) (k : String) : Except String (Array Nat) := do
  let a ← (← field j k).getArr?
  a.mapM (·.getNat?)

def strArr (j : Json) (k : String) : Except String (Array String) := do
  let a ← (← field j k).getArr?
  a.mapM (·.getStr?)

/-- `co_code` as instructions, one per code unit. -/
def decodeInstrs (raw : Array Nat) : Except String (Array Instr) := do
  let mut out : Array Instr := #[]
  let mut i := 0
  while i + 1 < raw.size do
    match Op.ofNat? raw[i]! with
    | some o => out := out.push { op := o, arg := raw[i + 1]! }
    | none => throw s!"unknown opcode {raw[i]!}"
    i := i + 2
  pure out

/-- A code object from the dump, constants not yet loaded. -/
def loadCode (j : Json) : Except String (Code × Array Json) := do
  let consts ← (← field j "consts").getArr?
  let c : Code := {
    name := ← getStr j "name"
    qualname := ← getStr j "qualname"
    flags := ← getNat j "flags"
    argcount := ← getNat j "argcount"
    posonlyargcount := ← getNat j "posonly"
    kwonlyargcount := ← getNat j "kwonly"
    nlocalsplus := ← getNat j "nlocalsplus"
    ncellvars := ← getNat j "ncellvars"
    nfreevars := ← getNat j "nfreevars"
    stacksize := ← getNat j "stacksize"
    names := ← strArr j "names"
    localsplusnames := ← strArr j "localsplus"
    instrs := ← decodeInstrs (← natArr j "code")
    exceptiontable := ← natArr j "exctable"
    version := (← getNat j "index") + 1 }
  pure (c, consts)

/-- `_Py_INTERPRETER_TRAMPOLINE_INSTRUCTIONS`, `Python/ceval.c:1047-1056`. -/
def trampolineCode : Code :=
  { name := "<trampoline>", instrs := #[
      { op := .NOP, arg := 0 }, { op := .INTERPRETER_EXIT, arg := 0 },
      { op := .NOP, arg := 0 }, { op := .INTERPRETER_EXIT, arg := 0 },
      { op := .RESUME, arg := 8 }, { op := .CACHE, arg := 0 }] }

/-- `_Py_InitCleanup`, `Python/specialize.c:3085-3109`. -/
def initCleanupCode : Code :=
  { name := "__init__", flags := coOptimized, stacksize := 2, instrs := #[
      { op := .EXIT_INIT_CHECK, arg := 0 }, { op := .RETURN_VALUE, arg := 0 },
      { op := .RESUME, arg := 0 }, { op := .CACHE, arg := 0 }] }

/-- Builtin functions visible in `builtins` in the model. -/
def builtinFunctions : List String :=
  ["print", "len", "repr", "iter", "next", "abs", "min", "max", "sum", "sorted", "any", "all",
   "isinstance", "issubclass", "getattr", "setattr", "delattr", "hasattr", "callable", "hash",
   "ord", "chr", "divmod", "pow", "__build_class__", "format", "id"]

def builtinTypes : List String :=
  ["int", "float", "str", "bool", "list", "tuple", "set", "frozenset", "dict", "frozendict", "range", "slice",
   "object", "type", "super", "property", "staticmethod", "classmethod", "enumerate", "zip", "map",
   "filter", "reversed", "bytes"]

def builtinExceptions : List String :=
  ["BaseException", "Exception", "ArithmeticError", "AssertionError", "AttributeError",
   "BaseExceptionGroup", "BufferError", "EOFError", "ExceptionGroup", "FloatingPointError",
   "GeneratorExit", "ImportError", "IndexError", "KeyError", "KeyboardInterrupt", "LookupError",
   "MemoryError", "ModuleNotFoundError", "ImportCycleError", "_IncompleteInputError", "NameError", "NotImplementedError", "OSError",
   "OverflowError", "RecursionError", "ReferenceError", "RuntimeError", "StopAsyncIteration",
   "StopIteration", "SyntaxError", "SystemError", "SystemExit", "TimeoutError", "TypeError",
   "UnboundLocalError", "UnicodeError", "ValueError", "Warning", "UserWarning",
   "DeprecationWarning", "RuntimeWarning", "ZeroDivisionError"]

/-- The `builtins` dict. -/
def initBuiltins : RM Val := do
  let d ← mkDict
  for n in builtinFunctions do dictSetStr d n (.builtin n)
  for n in builtinTypes ++ builtinExceptions do dictSetStr d n (.cls n)
  dictSetStr d "None" .none
  dictSetStr d "True" (.bool true)
  dictSetStr d "False" (.bool false)
  dictSetStr d "NotImplemented" .notImpl
  dictSetStr d "Ellipsis" .ellipsis
  -- the builtins module's `__name__`: a class body run by `exec` with globals lacking `__name__`
  -- finds it here (`__module__ = __name__` through LOAD_NAME)
  dictSetStr d "__name__" (.str "builtins")
  pure d

/-- `PyEval_EvalCode`, `Python/ceval.c:674-704`, on a fresh interpreter. -/
def runMainWith (ev : Frame → Option Val → RM Val) (P : Program) (main : Nat) : RM Val := do
  let builtins ← initBuiltins
  let globals ← mkDict
  dictSetStr globals "__name__" (.str "__main__")
  dictSetStr globals "__builtins__" builtins
  let co ← getCodeR P main
  let f ← alloc (.func { code := main, globals := globals, builtins := builtins,
                         name := co.name, qualname := co.name })
  evalVector P (builtinOM P) { evalFrame := ev } f globals [] []

def runMain (fuel : Nat) (P : Program) (main : Nat) : RM Val :=
  runMainWith (evalFrame P (builtinOM P) fuel) P main

/-- Note what the specializer would do at the instruction about to execute. -/
def recordProfile (P : Program) (s : St) : St :=
  let c := s.regs.frame.code
  let ip := s.regs.next
  match P[c]? with
  | none => s
  | some co =>
    let filled := match s.regs.rt.profile[c]? with
      | some row => (row[ip]?.join).isSome
      | none => true
    let afterExtended := ip != 0 && (co.instrs[ip - 1]?.map (·.op)) == some .EXTENDED_ARG
    if filled || afterExtended then s
    else
      match co.instrs[ip]? with
      | none => s
      | some i =>
        match suggest P co i (co.instrs[ip + Uop.instrSize i.op]?) s.regs.frame s.stack s.regs.rt with
        | .ok (some i') _ =>
          let rt := s.regs.rt
          let row := (rt.profile.getD c #[]).setIfInBounds ip (some i')
          { s with regs := { s.regs with rt := { rt with profile := rt.profile.setIfInBounds c row } } }
        | _ => s

/-- `runLoop` of `P` with `recordProfile` before each instruction, asking about the
instruction of `P0` (the unspecialized program) at that position. -/
def runLoopP (P0 P : Program) (om : ObjModel) : Nat → St → EStateM.Result Err Rt Val
  | 0, s => .error .fuel s.regs.rt
  | n + 1, s =>
    let s := recordProfile P0 s
    let ctx : Ctx := { evalFrame := evalWith P (runLoopP P0 P om n) }
    match afterInstr P (stepInstr P om ctx s 6 0) with
    | .cont s' => runLoopP P0 P om n s'
    | .ret v rt => .ok v rt
    | .raised v rt => .error (.exc v) rt
    | .stop e rt => .error e rt

/-- Rewrite each instruction the profile has an answer for. -/
def applyProfile (P : Program) (prof : Array (Array (Option Instr))) : Program :=
  (P.zipIdx).map fun (co, c) =>
    match prof[c]? with
    | none => co
    | some row =>
      { co with instrs := (co.instrs.zipIdx).map fun (i, ip) =>
          match row[ip]? with
          | some (some i') => i'
          | _ => i }

/-- `str(exc)`, or a description for a non-Python stop. -/
def describe (fuel : Nat) (P : Program) (v : Val) : RM (String × String) := do
  let om := builtinOM P
  let ctx : Ctx := { evalFrame := evalFrame P om fuel }
  let t ← tpName v
  match ← om.str ctx v with
  | .str s => pure (t, s)
  | _ => pure (t, "")

/-- Run a dumped module; with `quick`, profile a first run and report the run of
the specialized program. The runtime's allocator oracle `keysReuse` is `false` (no freed keys object's
address is given to a later one); with `keys_reuse_alt` the program is also run with it `true`, and
when that run ends normally with another outcome, that outcome is reported as `alt`: CPython's
answer may be either, as its allocator decides (`keysAddrReused`). -/
def runProgram (j : Json) (quick : Bool) : Except String Json := do
  let codes ← (← field j "codes").getArr?
  let main ← getNat j "main"
  let fuel := (getNat j "fuel" |>.toOption).getD 3000000
  let parsed ← codes.mapM loadCode
  -- constants go on the heap first
  let loadAll : RM (Array Code) := parsed.mapM fun (c, cs) => do
    let vals ← cs.mapM (loadConst 16)
    pure { c with consts := vals }
  match loadAll {} with
  | .error (.fault m) _ => throw s!"load: {m}"
  | .error _ _ => throw "load failed"
  | .ok cs rt =>
    let P : Program := #[trampolineCode, initCleanupCode] ++ cs
    let rt := match (getNat j "reclimit" |>.toOption) with
      | some n => { rt with pyRecursionRemaining := n, recursionLimit := n }
      | none => rt
    let runWith (rt : Rt) : Except String Json := do
      -- The caches hold heap objects (a method's function, a getter) at the addresses the
      -- profiled run gave them. A specialized run can allocate differently from a generic one, so
      -- the program is profiled a second time, running the once-specialized program, and the
      -- caches of that run are the ones used: their addresses are those of a specialized run.
      let profileOf (Pk : Program) : Program :=
        let rt1 := { rt with profile := P.map fun c => Array.replicate c.instrs.size none }
        match runMainWith (evalWith Pk (runLoopP P Pk (builtinOM Pk) fuel)) Pk (main + 2) rt1 with
        | .ok _ r | .error (.exc _) r => applyProfile P r.profile
        | .error _ _ => Pk
      let P' := if quick then profileOf (profileOf P) else P
      let out (rt : Rt) (e : Json) : Json :=
        Json.mkObj [("out", toJson (String.join rt.out.toList)), ("exc", e)]
      match runMain fuel P' (main + 2) rt with
      | .ok _ rt => pure (out rt .null)
      | .error (.exc v) rt =>
        match describe fuel P' v rt with
        | .ok (t, m) rt' => pure (out rt' (Json.arr #[toJson t, toJson m]))
        | .error _ _ => throw "cannot describe the exception"
      | .error (.fault m) _ => throw s!"fault: {m}"
      | .error .fuel _ => throw "fuel"
      | .error _ _ => throw "stray control flow"
    let base ← runWith rt
    let alt := ((j.getObjValAs? Bool "keys_reuse_alt").toOption.getD false)
    let other : Option Json :=
      if alt then
        match runWith { rt with keysReuse := fun _ _ => true } with
        | .ok r => if r == base then none else some r
        | .error _ => none
      else none
    match other with
    | some r => pure (Json.mkObj [("ok", base), ("alt", r)])
    | none => pure (Json.mkObj [("ok", base)])

/-- `fn = "names"`: run the module `setup`; then `exec(inner, NS_G, NS_L)` as `PyEval_EvalCode`
does (`Python/ceval.c:674-704`), with `NS_G` and `NS_L` from the setup's globals (`NS_G` defaults to
those globals, `NS_L` to `NS_G`) and the builtins `NS_G['__builtins__']` (`_PyEval_BuiltinsFromGlobals`,
any mapping, as `exec` allows), an exception from it written as a `!exc` line; then the module code
`post` in the setup's globals. Exercises namespaces that are not exact dicts: a locals mapping that
raises or mutates, a dict subclass as globals, a custom builtins mapping. With `frozen`, `NS_G`
(an exact dict) is replaced by `frozendict(NS_G)`, a copy with the same entries in the same order,
before `NS_L` defaults to it. -/
def runNamesIn (fuel : Nat) (P : Program) (setup inner post : Nat) (frozen : Bool := false) : RM Unit := do
  let om := builtinOM P
  let ctx : Ctx := { evalFrame := evalFrame P om fuel }
  let builtins ← initBuiltins
  let globals ← mkDict
  dictSetStr globals "__name__" (.str "__main__")
  dictSetStr globals "__builtins__" builtins
  let runCode (c : Nat) (g b l : Val) : RM Val := do
    let co ← getCodeR P c
    let f ← alloc (.func { code := c, globals := g, builtins := b, name := co.name, qualname := co.name })
    evalVector P om ctx f l [] []
  let _ ← runCode setup globals builtins globals
  let ng := (← dictGetStr globals "NS_G").getD globals
  let ng ← if frozen then do alloc (.frozenDict (← getDict ng)) else pure ng
  let nl := (← dictGetStr globals "NS_L").getD ng
  let nb := (← (Uop.dictCheckGetStr ng "__builtins__" : RM _)).getD builtins
  tryExc (do let _ ← runCode inner ng nb nl) fun v => do
    let (t, m) ← describe fuel P v
    write s!"!exc {t} {m}\n"
  let _ ← runCode post globals builtins globals

def runNames (j : Json) : Except String Json := do
  let codes ← (← field j "codes").getArr?
  let setup ← getNat j "setup"
  let inner ← getNat j "inner"
  let post ← getNat j "post"
  let fuel := (getNat j "fuel" |>.toOption).getD 3000000
  let frozen := ((j.getObjValAs? Bool "frozen").toOption).getD false
  let parsed ← codes.mapM loadCode
  let loadAll : RM (Array Code) := parsed.mapM fun (c, cs) => do
    let vals ← cs.mapM (loadConst 16)
    pure { c with consts := vals }
  match loadAll {} with
  | .error (.fault m) _ => throw s!"load: {m}"
  | .error _ _ => throw "load failed"
  | .ok cs rt =>
    let P : Program := #[trampolineCode, initCleanupCode] ++ cs
    let out (rt : Rt) (e : Json) : Json :=
      Json.mkObj [("ok", Json.mkObj [("out", toJson (String.join rt.out.toList)), ("exc", e)])]
    match runNamesIn fuel P (setup + 2) (inner + 2) (post + 2) frozen rt with
    | .ok _ rt => pure (out rt .null)
    | .error (.exc v) rt =>
      match describe fuel P v rt with
      | .ok (t, m) rt' => pure (out rt' (Json.arr #[toJson t, toJson m]))
      | .error _ _ => throw "cannot describe the exception"
    | .error (.fault m) _ => throw s!"fault: {m}"
    | .error .fuel _ => throw "fuel"
    | .error _ _ => throw "stray control flow"

/-- `fn = "frame_jump"`: `frame_lineno_set_impl` on a dumped function. -/
def runFrameJump (j : Json) : Except String Json := do
  let code ← (← field j "code").getArr?
  let units ← code.mapM fun u => do
    let op ← (u.getArrVal? 0 >>= (·.getNat?))
    let arg ← (u.getArrVal? 1 >>= (·.getNat?))
    match Op.ofNat? op with
    | some o => pure ({ op := o, arg := arg } : FrameObj.Unit')
    | none => throw s!"unknown opcode {op}"
  let table ← natArr j "table"
  let lines ← (← field j "lines").getArr?
  let lines ← lines.mapM (·.getInt?)
  let first ← getInt j "first"
  let value ← getInt j "value"
  let lasti ← getNat j "lasti"
  match FrameObj.linenoDecide units table lines first value lasti with
  | .error m => pure (Json.mkObj [("ok", Json.arr #[toJson "err", toJson m])])
  | .ok addr _ => pure (Json.mkObj [("ok", Json.arr #[toJson "ok", toJson addr])])

def frameUnits (j : Json) : Except String (Array FrameObj.Unit') := do
  (← (← field j "code").getArr?).mapM fun u => do
    let op ← (u.getArrVal? 0 >>= (·.getNat?))
    let arg ← (u.getArrVal? 1 >>= (·.getNat?))
    match Op.ofNat? op with
    | some o => pure ({ op := o, arg := arg } : FrameObj.Unit')
    | none => throw s!"unknown opcode {op}"

def strList (j : Json) (k : String) : Except String (List String) := do
  (← (← field j k).getArr?).toList.mapM (·.getStr?)

/-- `fn = "frame_set"`: `frame_lineno_set_impl` on a dumped frame, whose objects are the names the
harness gives them. -/
def runFrameSet (j : Json) : Except String Json := do
  let slot (s : String) : Option String := if s = "unbound" then none else some s
  let show_ (o : Option String) : Json := toJson (o.getD "unbound")
  let c : FrameObj.CodeInfo := { code := ← frameUnits j, exctable := ← natArr j "table",
                                 linetable := ← natArr j "linetable", firstLine := ← getInt j "first" }
  let after := (← strList j "after").map slot
  let excval ← getStr j "excval"
  let s : FrameObj.SetState (List String) String :=
    { locals := (← strList j "locals").map slot, stack := (← strList j "stack").map slot
      excValue := if excval = "NULL" then none else some excval
      suspended := ← getBool j "suspended", lasti := ← getNat j "lasti", lineno := 1, instr := ← getNat j "lasti", rest := [] }
  let mode ← getStr j "mode"
  let w : FrameObj.SetWorld (List String) String String :=
    { pyNone := "None", linesNull := false, stacksFail := none
      warn := fun t s =>
        let s := { s with rest := s.rest ++ [t] }
        if mode = "error" then (s, some t) else ({ s with locals := after }, none) }
  let v : FrameObj.LinenoArg ← match ← field j "value" with
    | .str t => match t.toInt? with
      | some n => pure (.int n)
      | none => throw "value"
    | _ => pure .other
  let (s, x) := FrameObj.setLineno w c (← getInt j "ev") s v
  let exc : Json := match x with
    | none => .null
    | some (.err cls msg) => toJson [cls, msg]
    | some (.raised t) => toJson ["RuntimeWarning", t]
    | some .silent => toJson "silent"
  pure (Json.mkObj [("ok", Json.mkObj [("exc", exc), ("warn", toJson s.rest), ("lasti", toJson s.instr),
    ("locals", .arr (s.locals.map show_).toArray), ("stack", .arr (s.stack.map show_).toArray),
    ("excval", toJson (s.excValue.getD "NULL")), ("zeroed", toJson (x.isSome || s.lineno = 0))])])

/-- `fn = "frame_lines"`: `marklines` on a line table. -/
def runFrameLines (j : Json) : Except String Json := do
  pure (Json.mkObj [("ok", toJson (FrameObj.marklines (← natArr j "linetable") (← getInt j "first") (← getNat j "len")))])

/-- `fn = "frame_mark"`: the hypotheses of `MarkStacksSpec` on a real code object. -/
def runFrameMark (j : Json) : Except String Json := do
  let code ← frameUnits j
  let table ← natArr j "table"
  pure (Json.mkObj [("ok", toJson [FrameObj.wellFormedB code table,
    FrameObj.coherentB code table (FrameObj.markStacks code table)])])

/-- `fn = "iter_seq"`: a script of `next`/`__length_hint__`/`__setstate__`/`__reduce__`
on `iter(seq)` or `reversed(seq)`. -/
def runIterSeq (j : Json) : Except String Json := do
  let script ← (← field j "script").getArr?
  let script ← script.mapM (·.getInt?)
  let ops ← (← field j "ops").getArr?
  let rev ← getBool j "rev"
  let getitem (i : Int) : Py Int :=
    if i < 0 then .error (.indexError "out") else
    match (script[i.toNat]?).getD (-1) with
    | -1 => .error (.indexError "out")
    | -2 => .error .stopIteration
    | -3 => .error (.valueError "v")
    | a => .ok a
  let enc : Py (Option Int) → Json
    | .ok (some v) => toJson v
    | .ok none => toJson "stop"
    | .error e => toJson e.className
  let size : Py Int := .ok script.size
  let mut it : IterObj.SeqIter := IterObj.seqIterNew
  let mut ro : IterObj.Rev := IterObj.revNew script.size
  let mut out : Array Json := #[]
  for o in ops do
    let op ← (o.getArrVal? 0 >>= (·.getStr?))
    let arg ← (o.getArrVal? 1 >>= (·.getInt?))
    match op, rev with
    | "next", false =>
      let (it', r) := IterObj.iterIternext getitem it
      it := it'
      out := out.push (enc r)
    | "next", true =>
      let (ro', r) := IterObj.revNext getitem ro
      ro := ro'
      out := out.push (enc r)
    | "hint", false =>
      out := out.push (match (IterObj.iterLen (IterObj.listEnv Int) script.toList (it, ())).2 with
        | .ok (.num v) => toJson v
        | _ => Json.null)
    | "hint", true =>
      out := out.push (match IterObj.revLen size ro with
        | .ok v => toJson v
        | .error e => toJson e.className)
    | "set", false =>
      let (it', r) := IterObj.iterSetstate it (.long arg)
      it := it'
      out := out.push (match r with
        | .ok () => toJson "set"
        | .error e => toJson e.className)
    | "set", true =>
      match IterObj.revSetstate size ro arg with
      | .ok r => ro := r
      | .error _ => pure ()
      out := out.push (toJson "set")
    | _, false =>
      let bi : IterObj.SeqEnv Unit Int :=
        { hasLen := fun _ => true, size := fun _ st => (st, .ok script.size),
          lookupIter := fun st => (st, .ok (some 0)) }
      out := out.push (match (IterObj.iterReduce bi 0 (it, ())).2 with
        | .ok (.live _ _ v) => toJson v
        | _ => Json.null)
    | _, true =>
      out := out.push (match IterObj.revReduce ro with
        | some v => toJson v
        | none => Json.null)
  pure (Json.mkObj [("ok", Json.arr out)])

/-- `fn = "enum_counts"`: indices of `enumerate(start)` and the pickled count. -/
def runEnum (j : Json) : Except String Json := do
  let start ← match (← getStr j "start").toInt? with
    | some i => pure i
    | none => throw "start"
  let n ← getNat j "n"
  let e0 := IterObj.enumNew start
  let idx := IterObj.enumIndices n e0
  let en := (List.range n).foldl (fun e _ => (IterObj.enumNext e).1) e0
  pure (Json.mkObj [("ok", Json.arr #[Json.arr (idx.map (fun i => toJson (toString i))).toArray,
    toJson (toString (IterObj.enumReduce en))])])

/-- `fn = "cell_cmp"`: the six comparisons of two cells of ints. -/
def runCell (j : Json) : Except String Json := do
  let get (k : String) : Except String (Option Int) := getOptInt j k
  let a ← get "a"
  let b ← get "b"
  let cmp (x y : Int) (op : Nat) : Py Bool := .ok (match op with
    | 0 => decide (x < y) | 1 => decide (x ≤ y) | 2 => decide (x = y)
    | 3 => decide (x ≠ y) | 4 => decide (x > y) | _ => decide (x ≥ y))
  let rs := (List.range 6).map fun op =>
    match IterObj.cellCompare cmp id a b op with
    | .ok r => toJson r
    | .error _ => Json.null
  pure (Json.mkObj [("ok", Json.arr rs.toArray)])

/-- `fn = "stop_err"`: `stopiteration_error` for an instance of a class with this MRO, its `__cause__` and `__context__` set or
not, in code with these flags. The result is `null` for the exception itself; the last two values are its own links after it. -/
def runStopErr (j : Json) : Except String Json := do
  let mro ← (← (← field j "mro").getArr?).toList.mapM (·.getStr?)
  let link (k : String) (v : Val) : Except String Val := do if ← getBool j k then return v else return .null
  let e : ExcData := { args := .ref 1, cause := ← link "cause" (.ref 3), context := ← link "context" (.ref 4) }
  let rt : Rt := { heap := #[.cls { name := "E", mro := .ref 0 :: mro.map .cls }, .tuple #[],
    .inst { cls := .ref 0, exc := some e }, .tuple #[], .tuple #[]] }
  let show_ (v : Val) : Json := match v with
    | .null => Json.null
    | .ref 2 => toJson "exc"
    | .ref 3 => toJson "cause"
    | .ref 4 => toJson "context"
    | _ => toJson "?"
  match Proto.stopIterationError #[{ flags := ← getNat j "flags" }] {} (.ref 2) rt with
  | .error _ _ => throw "fault"
  | .ok r rt =>
    let new ← match r with
      | .ref 2 => pure Json.null
      | .ref n => match (rt.heap[n]? : Option Obj) with
        | some (.inst { cls := .cls c, exc := some d, .. }) => match d.args with
          | .ref t => match (rt.heap[t]? : Option Obj) with
            | some (.tuple #[.str m]) => pure (Json.arr #[toJson c, toJson m, show_ d.cause, show_ d.context, toJson d.suppressContext])
            | _ => throw "bad args"
          | _ => throw "bad args"
        | _ => throw "no exception"
      | _ => throw "no object"
    match (rt.heap[2]? : Option Obj) with
    | some (.inst { exc := some d, .. }) => pure (Json.mkObj [("ok", Json.arr #[new, show_ d.cause, show_ d.context])])
    | _ => throw "exception lost"

def run (fn : String) (j : Json) : Except String Json :=
  match fn with
  | "stop_err" => runStopErr j
  | "frame_jump" => runFrameJump j
  | "frame_set" => runFrameSet j
  | "frame_lines" => runFrameLines j
  | "frame_mark" => runFrameMark j
  | "iter_seq" => runIterSeq j
  | "enum_counts" => runEnum j
  | "cell_cmp" => runCell j
  | "cell_new" => CellObj.runNew j
  | "run" => runProgram j false
  | "quick" => runProgram j true
  | "names" => runNames j
  | "table" => do
    let t ← natArr j "table"
    let i ← getNat j "index"
    match getExceptionHandler t i with
    | some (h, l, la) => pure (Json.mkObj [("ok", Json.arr #[toJson h, toJson l, toJson la])])
    | none => pure (Json.mkObj [("ok", Json.null)])
  | "effect" => do
    let o ← getNat j "opcode"
    let a ← getNat j "oparg"
    match Op.ofNat? o with
    | some op => pure (Json.mkObj [("ok", Json.arr #[toJson (numPopped op a), toJson (numPushed op a),
        toJson (Op.deopt op).toNat, toJson (Uop.instrSize op)])])
    | none => throw "unknown opcode"
  | _ =>
    match IterObj.runMethods? fn j with
    | some r => r
    | none =>
    match GenObj.run? fn j with
    | some r => r
    | none =>
    match IterObj.EnumAny.Diff.run? fn j with
    | some r => r
    | none => throw s!"unknown fn {fn}"

def handler : Handler := fun fn j => some (run fn j)

end PyLean.Bytecode

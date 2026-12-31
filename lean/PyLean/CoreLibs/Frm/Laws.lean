import PyLean.CoreLibs.Frm.Model

/-! What the functions of the frame object give (Objects/frameobject.c, CPython 3.15.2). Each law is an equation for every world, frame and state. -/

namespace PyLean.CoreLibs.Frm
open PyLean.CoreLibs.Flp (Exc T cs num)

variable {O S : Type} [DecidableEq O]

/-- The result of a call of the outside that can raise, and what is done with its answer -/
def after {α β : Type} (r : Except (Exc O) α × St O S) (k : α → St O S → Except (Exc O) β × St O S) : Except (Exc O) β × St O S := match r with
  | (.error e, s) => (.error e, s)
  | (.ok a, s) => k a s
def fail {α : Type} (cls text : String) (s : St O S) : Except (Exc O) α × St O S := (.error (.msg cls (cs text)), s)

section
variable (W : World O S)
/-- The value of the variable i, as the proxy of f_locals shows it -/
def value (r : IFr O) (i : Nat) (s : St O S) : Option O := (r.fast.getD i none).bind fun o => if ((W.kinds r.code).getD i 0 = 128 ∨ ((W.kinds r.code).getD i 0).testBit 6 = true) ∧ W.isCell o = true then s.cells o else some o
/-- A hidden variable of the frame has a value. -/
def Hiding (r : IFr O) (s : St O S) : Prop := ∃ i, i < (W.names r.code).length ∧ ((W.kinds r.code).getD i 0).testBit 4 = true ∧ value W r i s ≠ none
/-- f_locals is a proxy for the code of a function, and for other code while a hidden variable has a value. -/
def Proxied (r : IFr O) (s : St O S) : Prop := W.optimized r.code = true ∨ Hiding W r s
/-- y is what frame.f_locals gives: a new proxy, or the dict of the frame, which is made when there is none. -/
def Locals (o : O) (s : St O S) (y : Except (Exc O) (Loc O) × St O S) : Prop := (Proxied W (s.of o) s → y = (.ok (.proxy o), s)) ∧
  (¬Proxied W (s.of o) s → (∀ d, (s.of o).locals = some d → y = (.ok (.obj d), s)) ∧
    ((s.of o).locals = none → y = after (W.newDict s) fun d s' => (.ok (.obj d), s'.onFrame (s.objs o).frame fun r => { r with locals := some d })))
/-- The line of the instruction, and what f_lineno and repr() show: a number that was set and is not 0 or -1 comes first. -/
def lineOf (o : O) (s : St O S) : Int := W.line (s.of o).code (2 * (s.of o).lasti)
def shownLine (o : O) (s : St O S) : Int := if 0 < (s.objs o).lineno then (s.objs o).lineno else if (s.objs o).lineno = -1 ∧ lineOf W o s < 0 then -1 else lineOf W o s
/-- For -1 the line is kept in f_lineno, a negative one as 0. -/
def keptLine (o : O) (s : St O S) : St O S := if (s.objs o).lineno = -1 then s.onObj o fun r => { r with lineno := max 0 (lineOf W o s) } else s
/-- A frame that is not shown to Python: one of the interpreter, or one that is no generator's and has not come to its first traceable instruction -/
def Unshown (f : O) (s : St O S) : Prop := 3 ≤ (s.ifr f).owner ∨ ((s.ifr f).owner ≠ 1 ∧ (s.ifr f).lasti < W.firstTraceable (s.ifr f).code)
/-- The frame object of an interpreter frame: the one that it has, or a new one -/
def objectOf (f : O) (s : St O S) : Except (Exc O) O × St O S := match (s.ifr f).obj with | some o => (.ok o, s) | none => W.makeObject f s
/-- b is what frame.f_back is made of: f_back, else the frame object of the first previous frame that is shown, else nothing. -/
def Back {α : Type} (o : O) (s : St O S) (y : Except (Exc O) α × St O S) (K : Option O → α) : Prop :=
  (∀ b, (s.objs o).back = some b → y = (.ok (K (some b)), s)) ∧
  ((s.objs o).back = none → ((∀ f ∈ W.prevs (s.objs o).frame, Unshown W f s) → y = (.ok (K none), s)) ∧
    ∀ l1 f l2, W.prevs (s.objs o).frame = l1 ++ f :: l2 → (∀ g ∈ l1, Unshown W g s) → ¬Unshown W f s → y = after (objectOf W f s) fun b s => (.ok (K (some b)), s))
/-- The frame has not run its first instruction, COPY_FREE_VARS, and so its free variables are not in their places. -/
def Uncopied (r : IFr O) (c : List O) : Prop := r.closure = some c ∧ r.lasti < 0 ∧ W.copyFree r.code = true
/-- s' is s with the cells of the closure c in the last places. -/
def Copied (f : O) (c : List O) (s s' : St O S) : Prop :=
  ∃ l, s' = s.onFrame f (fun r => { r with fast := l, lasti := 0 }) ∧ l.length = (s.ifr f).fast.length ∧
    let r := s.ifr f; let a := (W.names r.code).length - W.nfree r.code
    ∀ j, j < r.fast.length → (a ≤ j → j - a < min (W.nfree r.code) c.length → l[j]? = some c[j - a]?) ∧ (¬(a ≤ j ∧ j - a < min (W.nfree r.code) c.length) → l[j]? = r.fast[j]?)
/-- What PyFrame_GetVar() finds in the place i: nothing for a free variable of code that is not optimized and behind stackpointer -/
def found (r : IFr O) (i : Nat) (s : St O S) : Option O :=
  let k := (W.kinds r.code).getD i 0
  if k.testBit 7 = true ∧ W.optimized r.code = false then none
  else if ∃ n, r.sp = some n ∧ n ≤ i then none
  else (r.fast.getD i none).bind fun o => if k.testBit 7 = true ∨ (k.testBit 6 = true ∧ W.isCell o = true) then s.cells o else some o
/-- The first variable whose name has the text of the name that is asked for, or a NameError -/
def Named (o name : O) (s : St O S) (y : Except (Exc O) O × St O S) : Prop :=
  let r := s.of o
  let none_ := y = after (W.repr name s) fun t s => (.error (.msg "NameError" (cs "variable " ++ t ++ cs " does not exist")), s)
  ((∀ n ∈ W.names r.code, W.text n ≠ W.text name) → none_) ∧
  ∀ i n, (W.names r.code)[i]? = some n → W.text n = W.text name → (∀ j m, j < i → (W.names r.code)[j]? = some m → W.text m ≠ W.text name) → (found W r i s = none → none_) ∧ ∀ v, found W r i s = some v → y = (.ok v, s)
end

structure Fns where
  hasHidden : ∀ {O S : Type} [DecidableEq O], World O S → O → St O S → Bool
  localsGet : ∀ {O S : Type} [DecidableEq O], World O S → O → St O S → Except (Exc O) (Loc O) × St O S
  cLocals : ∀ {O S : Type} [DecidableEq O], World O S → O → St O S → Except (Exc O) (Loc O) × St O S
  getLocals : ∀ {O S : Type} [DecidableEq O], World O S → O → St O S → Except (Exc O) (Loc O) × St O S
  lineNumber : ∀ {O S : Type} [DecidableEq O], World O S → O → St O S → Int × St O S
  linenoGet : ∀ {O S : Type} [DecidableEq O], World O S → O → St O S → Option Int × St O S
  lastiGet : ∀ {O S : Type} [DecidableEq O], O → St O S → Int
  getLasti : ∀ {O S : Type} [DecidableEq O], O → St O S → Int
  globalsGet : ∀ {O S : Type} [DecidableEq O], World O S → O → St O S → O
  cGlobals : ∀ {O S : Type} [DecidableEq O], World O S → O → St O S → O
  builtinsGet : ∀ {O S : Type} [DecidableEq O], World O S → O → St O S → O
  cBuiltins : ∀ {O S : Type} [DecidableEq O], World O S → O → St O S → O
  getCode : ∀ {O S : Type} [DecidableEq O], O → St O S → O
  codeGet : ∀ {O S : Type} [DecidableEq O], World O S → O → St O S → Except (Exc O) O × St O S
  generatorGet : ∀ {O S : Type} [DecidableEq O], World O S → O → St O S → O
  cGenerator : ∀ {O S : Type} [DecidableEq O], World O S → O → St O S → O
  getBack : ∀ {O S : Type} [DecidableEq O], World O S → O → St O S → Except (Exc O) (Option O) × St O S
  backGet : ∀ {O S : Type} [DecidableEq O], World O S → O → St O S → Except (Exc O) O × St O S
  isEntry : ∀ {O S : Type} [DecidableEq O], World O S → O → St O S → Bool
  traceGet : ∀ {O S : Type} [DecidableEq O], World O S → O → St O S → O
  traceSet : ∀ {O S : Type} [DecidableEq O], World O S → O → Option O → St O S → Except (Exc O) Unit × St O S
  opcodesGet : ∀ {O S : Type} [DecidableEq O], World O S → O → St O S → O
  opcodesSet : ∀ {O S : Type} [DecidableEq O], World O S → O → O → St O S → Except (Exc O) Unit × St O S
  isSuspended : ∀ {O S : Type} [DecidableEq O], O → St O S → Bool
  tpClear : ∀ {O S : Type} [DecidableEq O], O → St O S → St O S
  clear : ∀ {O S : Type} [DecidableEq O], World O S → O → St O S → Except (Exc O) O × St O S
  sizeof : ∀ {O S : Type} [DecidableEq O], World O S → O → St O S → Int
  repr : ∀ {O S : Type} [DecidableEq O], World O S → O → St O S → Except (Exc O) T × St O S
  newNoTrack : ∀ {O S : Type} [DecidableEq O], World O S → O → O → Nat × FObj O
  initFrame : ∀ {O S : Type} [DecidableEq O], World O S → O → O → O → Option O → IFr O
  new : ∀ {O S : Type} [DecidableEq O], World O S → O → O → Option O → O → St O S → Except (Exc O) (FObj O × IFr O) × St O S
  initVars : ∀ {O S : Type} [DecidableEq O], World O S → O → St O S → St O S
  getVar : ∀ {O S : Type} [DecidableEq O], World O S → O → Nat → St O S → Option (Option O)
  getVarNamed : ∀ {O S : Type} [DecidableEq O], World O S → O → O → St O S → Except (Exc O) O × St O S
  getVarString : ∀ {O S : Type} [DecidableEq O], World O S → O → List Nat → St O S → Except (Exc O) O × St O S
  fastToLocalsWithError : ∀ {O S : Type}, O → St O S → Int × St O S
  fastToLocals : ∀ {O S : Type}, O → St O S → Unit × St O S
  localsToFast : ∀ {O S : Type}, O → Int → St O S → Unit × St O S
  explain : Int → Option String
def fns : Fns where
  hasHidden W := hasHidden_ W
  localsGet W := localsGet_ W
  cLocals W := cLocals_ W
  getLocals W := getLocals_ W
  lineNumber W := lineNumber_ W
  linenoGet W := linenoGet_ W
  lastiGet o s := lastiGet_ o s
  getLasti o s := getLasti_ o s
  globalsGet W := globalsGet_ W
  cGlobals W := cGlobals_ W
  builtinsGet W := builtinsGet_ W
  cBuiltins W := cBuiltins_ W
  getCode o s := getCode_ o s
  codeGet W := codeGet_ W
  generatorGet W := generatorGet_ W
  cGenerator W := cGenerator_ W
  getBack W := getBack_ W
  backGet W := backGet_ W
  isEntry W := isEntry_ W
  traceGet W := traceGet_ W
  traceSet W := traceSet_ W
  opcodesGet W := opcodesGet_ W
  opcodesSet W := opcodesSet_ W
  isSuspended o s := isSuspended_ o s
  tpClear o s := tpClear_ o s
  clear W := clear_ W
  sizeof W := sizeof_ W
  repr W := repr_ W
  newNoTrack W := newNoTrack_ W
  initFrame W := initFrame_ W
  new W := new_ W
  initVars W := initVars_ W
  getVar W := getVar_ W
  getVarNamed W := getVarNamed_ W
  getVarString W := getVarString_ W
  fastToLocalsWithError o s := fastToLocalsWithError_ o s
  fastToLocals o s := fastToLocals_ o s
  localsToFast o c s := localsToFast_ o c s
  explain := explain_

structure Law (F : Fns) : Prop where
  hasHidden : ∀ {O S : Type} [DecidableEq O] (W : World O S) f s, F.hasHidden W f s = true ↔ Hiding W (s.ifr f) s
  localsGet : ∀ {O S : Type} [DecidableEq O] (W : World O S) o s, Locals W o s (F.localsGet W o s)
  cLocals : ∀ {O S : Type} [DecidableEq O] (W : World O S) o s, Locals W o s (F.cLocals W o s)
  getLocals : ∀ {O S : Type} [DecidableEq O] (W : World O S) f s, (Proxied W (s.ifr f) s → F.getLocals W f s = after (objectOf W f s) fun o s => (.ok (.proxy o), s)) ∧
    (¬Proxied W (s.ifr f) s → (∀ d, (s.ifr f).locals = some d → F.getLocals W f s = (.ok (.obj d), s)) ∧
      ((s.ifr f).locals = none → F.getLocals W f s = after (W.newDict s) fun d s' => (.ok (.obj d), s'.onFrame f fun r => { r with locals := some d })))
  lineNumber : ∀ {O S : Type} [DecidableEq O] (W : World O S) o s, F.lineNumber W o s = (shownLine W o s, keptLine W o s)
  linenoGet : ∀ {O S : Type} [DecidableEq O] (W : World O S) o s, F.linenoGet W o s = (if 0 ≤ shownLine W o s then some (shownLine W o s) else none, keptLine W o s)
  lastiGet : ∀ {O S : Type} [DecidableEq O] (o : O) (s : St O S), ((s.of o).lasti < 0 → F.lastiGet o s = -1) ∧ (0 ≤ (s.of o).lasti → F.lastiGet o s = 2 * (s.of o).lasti)
  getLasti : ∀ {O S : Type} [DecidableEq O] (o : O) (s : St O S), ((s.of o).lasti < 0 → F.getLasti o s = -1) ∧ (0 ≤ (s.of o).lasti → F.getLasti o s = 2 * (s.of o).lasti)
  globalsGet : ∀ {O S : Type} [DecidableEq O] (W : World O S) o s, F.globalsGet W o s = (s.of o).globals.getD W.none
  cGlobals : ∀ {O S : Type} [DecidableEq O] (W : World O S) o s, F.cGlobals W o s = (s.of o).globals.getD W.none
  builtinsGet : ∀ {O S : Type} [DecidableEq O] (W : World O S) o s, F.builtinsGet W o s = (s.of o).builtins.getD W.none
  cBuiltins : ∀ {O S : Type} [DecidableEq O] (W : World O S) o s, F.cBuiltins W o s = (s.of o).builtins.getD W.none
  getCode : ∀ {O S : Type} [DecidableEq O] (o : O) (s : St O S), F.getCode o s = (s.of o).code
  codeGet : ∀ {O S : Type} [DecidableEq O] (W : World O S) o s, F.codeGet W o s = after (W.audit o s) fun _ s => (.ok (s.of o).code, s)
  generatorGet : ∀ {O S : Type} [DecidableEq O] (W : World O S) o s, ((s.of o).owner = 1 → F.generatorGet W o s = (s.of o).gen) ∧ ((s.of o).owner ≠ 1 → F.generatorGet W o s = W.none)
  cGenerator : ∀ {O S : Type} [DecidableEq O] (W : World O S) o s, ((s.of o).owner = 1 → F.cGenerator W o s = (s.of o).gen) ∧ ((s.of o).owner ≠ 1 → F.cGenerator W o s = W.none)
  getBack : ∀ {O S : Type} [DecidableEq O] (W : World O S) o s, Back W o s (F.getBack W o s) id
  backGet : ∀ {O S : Type} [DecidableEq O] (W : World O S) o s, Back W o s (F.backGet W o s) fun b => b.getD W.none
  isEntry : ∀ {O S : Type} [DecidableEq O] (W : World O S) o s, F.isEntry W o s = true ↔ ∃ f, (W.prevs (s.objs o).frame)[0]? = some f ∧ (s.ifr f).owner = 3
  traceGet : ∀ {O S : Type} [DecidableEq O] (W : World O S) o s, F.traceGet W o s = (s.objs o).trace.getD W.none
  traceSet : ∀ {O S : Type} [DecidableEq O] (W : World O S) o v s,
    (v = none ∨ v = some W.none → F.traceSet W o v s = (.ok (), s.onObj o fun r => { r with trace := none })) ∧
    ∀ t, v = some t → t ≠ W.none → ((s.objs o).trace = some t → F.traceSet W o v s = (.ok (), s)) ∧
      ((s.objs o).trace ≠ some t → let s' := s.onObj o fun r => { r with trace := some t }
        ((s.objs o).opcodes = false → F.traceSet W o v s = (.ok (), s')) ∧ ((s.objs o).opcodes = true → F.traceSet W o v s = W.opcodeTrace o true s'))
  opcodesGet : ∀ {O S : Type} [DecidableEq O] (W : World O S) o s, ((s.objs o).opcodes = true → F.opcodesGet W o s = W.true) ∧ ((s.objs o).opcodes = false → F.opcodesGet W o s = W.false)
  opcodesSet : ∀ {O S : Type} [DecidableEq O] (W : World O S) o v s, W.true ≠ W.false → (v ≠ W.true → v ≠ W.false → F.opcodesSet W o v s = fail "TypeError" "attribute value type must be bool" s) ∧
    (v = W.false → F.opcodesSet W o v s = W.opcodeTrace o false (s.onObj o fun r => { r with opcodes := false })) ∧
    (v = W.true → let s' := s.onObj o fun r => { r with opcodes := true }
      ((s.objs o).trace = none → F.opcodesSet W o v s = (.ok (), s')) ∧ ((s.objs o).trace ≠ none → F.opcodesSet W o v s = W.opcodeTrace o true s'))
  isSuspended : ∀ {O S : Type} [DecidableEq O] (o : O) (s : St O S), F.isSuspended o s = true ↔ (s.of o).owner = 1 ∧ ((s.of o).gstate = 1 ∨ (s.of o).gstate = 2 ∨ (s.of o).gstate = 3)
  tpClear : ∀ {O S : Type} [DecidableEq O] (o : O) (s : St O S), ∃ l, F.tpClear o s = (s.onObj o fun r => { frame := r.frame, back := r.back, trace := none, lines := r.lines, opcodes := r.opcodes, lineno := r.lineno, extra := none, cache := none, saved := none }).onFrame (s.objs o).frame (fun r => { r with fast := l, sp := some 0, locals := none }) ∧
    l.length = (s.of o).fast.length ∧ ∀ j, j < l.length → (j < (s.of o).sp.getD 0 → l[j]? = some none) ∧ ((s.of o).sp.getD 0 ≤ j → l[j]? = (s.of o).fast[j]?)
  clear : ∀ {O S : Type} [DecidableEq O] (W : World O S) o s,
    ((s.of o).owner = 0 ∨ ((s.of o).owner = 1 ∧ (s.of o).gstate = 4) → F.clear W o s = fail "RuntimeError" "cannot clear an executing frame" s) ∧
    ((s.of o).owner = 1 → ((s.of o).gstate = 1 ∨ (s.of o).gstate = 2 ∨ (s.of o).gstate = 3 → F.clear W o s = fail "RuntimeError" "cannot clear an suspended frame" s) ∧
      ((s.of o).gstate = 0 → F.clear W o s = after (W.clearGen (s.of o).gen s) fun _ s => (.ok W.none, s)) ∧ ((s.of o).gstate = 5 → F.clear W o s = (.ok W.none, s))) ∧
    ((s.of o).owner ≠ 0 → (s.of o).owner ≠ 1 → F.clear W o s = (.ok W.none, F.tpClear o s))
  sizeof : ∀ {O S : Type} [DecidableEq O] (W : World O S) o s, F.sizeof W o s = 72 + 8 * (W.framesize (s.of o).code : Int)
  repr : ∀ {O S : Type} [DecidableEq O] (W : World O S) o s, F.repr W o s = after (W.repr (W.filename (s.of o).code) (keptLine W o s)) fun a s1 => after (W.str (W.cname (s.of o).code) s1) fun b s2 =>
    (.ok (cs "<frame at " ++ W.address o ++ cs ", file " ++ a ++ cs ", line " ++ int (shownLine W o s) ++ cs ", code " ++ b ++ cs ">"), s2)
  newNoTrack : ∀ {O S : Type} [DecidableEq O] (W : World O S) code data, F.newNoTrack W code data = ((W.names code).length + W.stacksize code, ⟨data, none, none, true, false, 0, none, none, none⟩)
  initFrame : ∀ {O S : Type} [DecidableEq O] (W : World O S) code g b l, F.initFrame W code g b l = ⟨0, code, some g, some b, l, List.replicate (W.names code).length none, some (W.names code).length, 0, some [], none, W.none, 0⟩
  new : ∀ {O S : Type} [DecidableEq O] (W : World O S) code g l data s, F.new W code g l data s = after (W.builtinsOf g s) fun b s =>
    (.ok (⟨data, none, none, true, false, 0, none, none, none⟩, ⟨2, code, some g, some b, l, List.replicate (W.names code).length none, some (W.names code).length, W.firstTraceable code + 1, some [], none, W.none, 0⟩), s)
  initVars : ∀ {O S : Type} [DecidableEq O] (W : World O S) f s, ((∀ c, ¬Uncopied W (s.ifr f) c) → F.initVars W f s = s) ∧ ∀ c, Uncopied W (s.ifr f) c → Copied W f c s (F.initVars W f s)
  getVar : ∀ {O S : Type} [DecidableEq O] (W : World O S) f i s, (F.getVar W f i s = none ↔ ((W.kinds (s.ifr f).code).getD i 0).testBit 7 = true ∧ W.optimized (s.ifr f).code = false) ∧ ∀ v, F.getVar W f i s = some v → v = found W (s.ifr f) i s
  getVarNamed : ∀ {O S : Type} [DecidableEq O] (W : World O S) o name s, (W.isStr name = false → F.getVarNamed W o name s = (.error (.msg "TypeError" (cs "name must be str, not " ++ W.typeName name)), s)) ∧
    (W.isStr name = true → Named W o name (F.initVars W (s.objs o).frame s) (F.getVarNamed W o name s))
  getVarString : ∀ {O S : Type} [DecidableEq O] (W : World O S) o b s, F.getVarString W o b s = after (W.decode b s) fun n s => F.getVarNamed W o n s
  fastToLocalsWithError : ∀ {O S : Type} (o : O) (s : St O S), F.fastToLocalsWithError o s = (0, s)
  fastToLocals : ∀ {O S : Type} (o : O) (s : St O S), F.fastToLocals o s = ((), s)
  localsToFast : ∀ {O S : Type} (o : O) (c : Int) (s : St O S), F.localsToFast o c s = ((), s)
  explain : ∀ to, F.explain (-1) = some "stack is too deep to analyze" ∧ F.explain (-2) = some "can't jump into an exception handler, or code may be unreachable" ∧
    (0 < to → (to % 8 = 2 → F.explain to = some "can't jump into an 'except' block as there's no exception") ∧ (to % 8 = 5 → F.explain to = some "can't jump into a re-raising block as there's no location") ∧
      (to % 8 = 3 ∨ to % 8 = 4 → F.explain to = some "incompatible stacks") ∧ (to % 8 = 1 → F.explain to = some "can't jump into the body of a for loop"))
end PyLean.CoreLibs.Frm

import PyLean.Bytecode.Ceval

/-!
The `f_lineno` setter of `Objects/frameobject.c`, CPython 3.15.2: the stack-kind
analysis `mark_stacks` (lines 1315-1531), `compatible_stack`, the line table search
and `frame_lineno_set_impl` (lines 1651-1843). All line numbers are in that file.
A stack is an `int64_t` with three bits per entry; the model keeps it as `Int` and
applies C's narrowing where the source narrows.
-/

namespace PyLean.Bytecode.FrameObj

open PyLean.Bytecode

/-- `enum kind`, lines 1175-1181. -/
def Iterator : Nat := 1
def Except : Nat := 2
def Object : Nat := 3
def Null : Nat := 4
def Lasti : Nat := 5

def UNINITIALIZED : Int := -2
def OVERFLOWED : Int := -1
def EMPTY_STACK : Int := 0
/-- `WILL_OVERFLOW`, line 1203: `1ULL << ((21 - 1) * 3)`. -/
def WILL_OVERFLOW : Nat := 2 ^ 60

/-- `compatible_kind`, lines 1183-1195. -/
def compatibleKind (from_ to : Nat) : Bool :=
  if to == 0 then false
  else if to == Object then from_ != Null
  else if to == Null then true
  else from_ == to

/-- `(uint64_t)stack`. -/
def asU64 (s : Int) : Nat := (s % (2 : Int) ^ 64).toNat

/-- `push_value`, lines 1207-1216. A negative stack is huge as a `uint64_t`. -/
def pushValue (stack : Int) (kind : Nat) : Int :=
  if WILL_OVERFLOW ≤ asU64 stack then OVERFLOWED else stack * 8 + kind

/-- `pop_value`, lines 1218-1222: an arithmetic shift. -/
def popValue (stack : Int) : Int := Int.fdiv stack 8

/-- `top_of_stack`, lines 1226-1230. -/
def topOfStack (stack : Int) : Nat := (Int.fmod stack 8).toNat

/-- `peek`, lines 1232-1237. -/
def peek (stack : Int) (n : Nat) : Nat := (Int.fmod (Int.fdiv stack ((2 : Int) ^ (3 * (n - 1)))) 8).toNat

/-- `stack_swap`, lines 1239-1249. The result type of the C function is `Kind`, an
enum with unsigned underlying type on the compilers CPython supports, so the
`int64_t` it computes is narrowed to 32 bits on the way out. -/
def stackSwap (stack : Int) (n : Nat) : Int :=
  let toSwap := peek stack n
  let top := topOfStack stack
  let shift := 3 * (n - 1)
  let w : Int := (2 : Int) ^ shift
  -- `(stack & ~(MASK << shift)) | (top << shift)`
  let replacedLow := stack - (peek stack n : Int) * w + (top : Int) * w
  -- `(replaced_low & ~MASK) | to_swap`
  let replacedTop := replacedLow - (Int.fmod replacedLow 8) + toSwap
  Int.fmod replacedTop ((2 : Int) ^ 32)

/-- The same operation in 64 bits, as the callers intend. -/
def stackSwap64 (stack : Int) (n : Nat) : Int :=
  let toSwap := peek stack n
  let top := topOfStack stack
  let shift := 3 * (n - 1)
  let w : Int := (2 : Int) ^ shift
  let replacedLow := stack - (peek stack n : Int) * w + (top : Int) * w
  replacedLow - (Int.fmod replacedLow 8) + toSwap

/-- `pop_to_level`, lines 1251-1262, fuelled by the 21 entries of a stack. -/
def popToLevel (stack : Int) (level : Nat) : Int :=
  if level == 0 then EMPTY_STACK
  else
    let levelMax : Int := 7 * (2 : Int) ^ (3 * (level - 1))
    let rec go : Nat → Int → Int
      | 0, s => s
      | k + 1, s => if s > levelMax then go k (popValue s) else s
    go 64 stack

/-- A `co_code` unit, already de-specialized. -/
structure Unit' where
  op : Op
  arg : Nat
  deriving Inhabited

/-- `PyCompile_OpcodeStackEffect`: `pushed - popped`, `Python/flowgraph.c`. -/
def stackEffect (o : Op) (a : Nat) : Int := (numPushed o a : Int) - numPopped o a

/-- `delta` applied by the `default:` case, lines 1483-1496. -/
def applyDelta (s : Int) (delta : Int) : Int :=
  if delta < 0 then (List.range delta.natAbs).foldl (fun st _ => popValue st) s
  else (List.range delta.toNat).foldl (fun st _ => pushValue st Object) s

abbrev Stacks := Array Int

def setS (a : Stacks) (i : Nat) (v : Int) : Stacks := a.setIfInBounds i v

/-- The `switch (opcode)` of `mark_stacks`, lines 1356-1497: the new `stacks` and
whether `todo` was set. `i` is the instruction, `nextI` the one after it. -/
def markOne (o : Op) (oparg i nextI : Nat) (s : Int) (st : Stacks) : Stacks × Bool :=
  let cont (ns : Int) := (setS st nextI ns, false)
  match o with
  | .POP_JUMP_IF_FALSE | .POP_JUMP_IF_TRUE | .POP_JUMP_IF_NONE | .POP_JUMP_IF_NOT_NONE =>
    let j := nextI + oparg
    let ns := popValue s
    (setS (setS st j ns) nextI ns, false)
  | .SEND =>
    let j := oparg + i + 1 + 1
    (setS (setS st j s) nextI s, false)
  | .JUMP_FORWARD => (setS st (oparg + i + 1) s, false)
  | .JUMP_BACKWARD | .JUMP_BACKWARD_NO_INTERRUPT =>
    let j := nextI - oparg
    (setS st j s, st.getD j UNINITIALIZED == UNINITIALIZED && j < i)
  | .GET_ITER => cont (pushValue (pushValue (popValue s) Iterator) Iterator)
  | .GET_AITER => cont (pushValue (popValue s) Iterator)
  | .FOR_ITER =>
    let target := pushValue s Object
    (setS (setS st nextI target) (oparg + 1 + 1 + i) target, false)
  | .END_ASYNC_FOR => cont (popValue (popValue s))
  | .PUSH_EXC_INFO => cont (pushValue s Except)
  | .POP_EXCEPT => cont (popValue s)
  | .RETURN_VALUE | .RAISE_VARARGS | .RERAISE => (st, false)
  | .PUSH_NULL => cont (pushValue s Null)
  | .LOAD_GLOBAL =>
    let ns := pushValue s Object
    cont (if oparg &&& 1 != 0 then pushValue ns Null else ns)
  | .LOAD_ATTR =>
    if oparg &&& 1 != 0 then cont (pushValue (pushValue (popValue s) Object) Null) else cont s
  | .SWAP => cont (stackSwap s oparg)
  | .COPY => cont (pushValue s (peek s oparg))
  | o => cont (applyDelta s (stackEffect o oparg))

/-- The `while (opcode == EXTENDED_ARG)` loop, lines 1343-1349, from unit `j` with the argument
read so far: the unit of the opcode itself, the argument of the prefixes, and the stacks, where
each unit after a prefix gets the stack `s` of the instruction. -/
def extLoop (code : Array Unit') (s : Int) : Nat → Nat → Nat → Stacks → Nat × Nat × Stacks
  | 0, j, a, st => (j, a, st)
  | k + 1, j, a, st =>
    match code[j]? with
    | some u =>
      if u.op == .EXTENDED_ARG then extLoop code s k (j + 1) ((a <<< 8) ||| u.arg) (setS st (j + 1) s)
      else (j, a, st)
    | none => (j, a, st)

/-- The scan of the instructions, lines 1336-1499. -/
def scanCode (code : Array Unit') (len : Nat) : Nat → Nat → Stacks → Bool → Stacks × Bool
  | 0, _, st, todo => (st, todo)
  | fuel + 1, i, st, todo =>
    if i < len then
      let s := st.getD i UNINITIALIZED
      let r := extLoop code s code.size i 0 st
      let u := code.getD r.1 default
      let oparg := (r.2.1 <<< 8) ||| u.arg
      let nextI := r.1 + u.op.caches + 1
      if s == UNINITIALIZED then scanCode code len fuel nextI r.2.2 todo
      else
        let m := markOne u.op oparg r.1 nextI s r.2.2
        scanCode code len fuel nextI m.1 (todo || m.2)
    else (st, todo)

/-- The scan of the exception table, lines 1500-1527. -/
def scanTable (t : Array Nat) : Nat → Nat → Stacks → Bool → Stacks × Bool
  | 0, _, st, todo => (st, todo)
  | fuel + 1, p, st, todo =>
    if p < t.size then
      let (startOffset, p) := parseVarint t p
      let (_, p) := parseVarint t p
      let (handler, p) := parseVarint t p
      let (dl, p) := parseVarint t p
      let level := dl >>> 1
      let lasti := dl &&& 1 != 0
      let s0 := st.getD startOffset UNINITIALIZED
      if s0 != UNINITIALIZED && st.getD handler UNINITIALIZED == UNINITIALIZED then
        let target := popToLevel s0 level
        let target := if lasti then pushValue target Lasti else target
        let target := pushValue target Except
        scanTable t fuel p (setS st handler target) true
      else scanTable t fuel p st todo
    else (st, todo)

/-- `mark_stacks`, lines 1315-1531. -/
def markStacks (code : Array Unit') (table : Array Nat) : Stacks :=
  let len := code.size
  let init : Stacks := (Array.replicate (len + 1) UNINITIALIZED).setIfInBounds 0 EMPTY_STACK
  let rec go : Nat → Stacks → Stacks
    | 0, st => st
    | n + 1, st =>
      let (st, t1) := scanCode code len (len + 1) 0 st false
      let (st, t2) := scanTable table table.size 0 st t1
      if t2 then go n st else st
  go (len + 2) init

/-- `compatible_stack`, lines 1533-1552. -/
def compatibleStack (fromS toS : Int) : Bool :=
  if fromS < 0 || toS < 0 then false
  else
    let rec down : Nat → Int → Int
      | 0, f => f
      | k + 1, f => if f > toS then down k (popValue f) else f
    let rec walk : Nat → Int → Int → Bool
      | 0, _, t => t == 0
      | k + 1, f, t =>
        if f != 0 then
          if !compatibleKind (topOfStack f) (topOfStack t) then false
          else walk k (popValue f) (popValue t)
        else t == 0
    walk 40 (down 64 fromS) toS

/-- `explain_incompatible_stack`, lines 1554-1578. -/
def explainIncompatible (toS : Int) : String :=
  if toS == OVERFLOWED then "stack is too deep to analyze"
  else if toS == UNINITIALIZED then
    "can't jump into an exception handler, or code may be unreachable"
  else
    match topOfStack toS with
    | 2 => "can't jump into an 'except' block as there's no exception"
    | 5 => "can't jump into a re-raising block as there's no location"
    | 3 | 4 => "incompatible stacks"
    | _ => "can't jump into the body of a for loop"

/-- `INT_MAX`. -/
def INT_MAX : Int := 2147483647

/-- `first_line_not_before`, lines 1606-1619; `lines` holds `-1` where no line starts. The
search starts from `INT_MAX`, so a line `INT_MAX` is never found. -/
def firstLineNotBefore (lines : Array Int) (line : Int) : Int :=
  let result := lines.foldl (fun result l => if l < result ∧ l ≥ line then l else result) INT_MAX
  if result = INT_MAX then -1 else result

/-- What `frame_lineno_set_impl` decides, lines 1713-1795, on a line event. -/
inductive Jump where
  /-- `ValueError` with this message. -/
  | error (msg : String)
  /-- `instr_ptr = best_addr`, after popping down to `best_stack`. -/
  | ok (addr : Nat) (bestStack : Int)
  deriving Repr, DecidableEq

/-- The variables of the loop over the units, lines 1761-1765. -/
structure Choice where
  best : Int := OVERFLOWED
  addr : Nat := 0
  err : Int := -1
  msg : String := "cannot find bytecode for specified line"

/-- The body of the loop, lines 1767-1788, for unit `i`. -/
def chooseStep (stacks : Stacks) (lines : Array Int) (newLine startStack : Int) (c : Choice) (i : Nat) : Choice :=
  if lines.getD i (-1) = newLine then
    let target := stacks.getD i UNINITIALIZED
    if compatibleStack startStack target then
      if target > c.best then { c with best := target, addr := i, err := 0 } else { c with err := 0 }
    else if c.err < 0 then
      if startStack = OVERFLOWED then { c with msg := "stack to deep to analyze" }
      else if startStack = UNINITIALIZED then { c with msg := "can't jump from unreachable code" }
      else { c with msg := explainIncompatible target, err := 1 }
    else c
  else c

/-- Lines 1761-1795: the target unit and its stack, or the message of the `ValueError`. -/
def chooseTarget (stacks : Stacks) (lines : Array Int) (newLine startStack : Int) : Jump :=
  let c := (List.range lines.size).foldl (chooseStep stacks lines newLine startStack) {}
  if c.err ≠ 0 then .error c.msg else .ok c.addr c.best

/-- Lines 1731-1795: `value` is the requested line, `lasti` the current instruction. -/
def linenoDecide (code : Array Unit') (table : Array Nat) (lines : Array Int)
    (firstLine value : Int) (lasti : Nat) : Jump :=
  if value < firstLine then .error s!"line {value} comes before the current code block"
  else
    let newLine := firstLineNotBefore lines value
    if newLine < 0 then .error s!"line {value} comes after the current code block"
    else
      let stacks := markStacks code table
      chooseTarget stacks lines newLine (stacks.getD lasti UNINITIALIZED)

end PyLean.Bytecode.FrameObj

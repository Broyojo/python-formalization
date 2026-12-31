import PyLean.CoreLibs.Hamt.ObjProofs

/-!
Python/context.c, CPython 3.15.2: Context, ContextVar and Token of contextvars, as it is written.

The mapping under a context is a hamt, and its functions are those of the model of Python/hamt.c (CoreLibs/Hamt). The build has a GIL, so `Py_GIL_DISABLED` is not
defined: the critical sections are empty and the cache of a variable is there.
-/

namespace PyLean.CoreLibs.Cvar

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt

variable {O E S α β : Type}

/-- PyContext: ctx_vars (NULL behind _context_alloc() and tp_clear() only), ctx_prev and ctx_entered -/
structure Ctx (O : Type) where
  vars : Option O
  prev : Option O
  entered : Bool
  deriving DecidableEq
/-- PyContextVar: var_name, var_default, the cache with the identifier of a thread and the number of its switches, and var_hash -/
structure Var (O : Type) where
  name : O
  dflt : Option O
  cached : Option O
  tsid : Nat
  tsver : Nat
  hash : Int
  deriving DecidableEq
/-- PyContextToken: tok_ctx, tok_var, tok_oldval, tok_used -/
structure Tok (O : Type) where
  ctx : O
  var : O
  old : Option O
  used : Bool
  deriving DecidableEq
/-- What the file uses of the thread state that runs: id, context, context_ver -/
structure Thread (O : Type) where
  id : Nat
  context : Option O
  ver : Nat
  deriving DecidableEq

/-- The hamts, the fields of the three kinds of objects, and what the functions of the file ask the rest of the interpreter for -/
structure World (O E S : Type) where
  H : Hamt.World O E S
  /-- PyContext_CheckExact(), PyContextVar_CheckExact(), PyContextToken_CheckExact(); the three types have no subclasses. -/
  isCtx : O → S → Bool
  isVar : O → S → Bool
  isTok : O → S → Bool
  ctx : O → S → Ctx O
  putCtx : O → Ctx O → S → S
  newCtx : Ctx O → S → O × S
  var : O → S → Var O
  putVar : O → Var O → S → S
  /-- PyObject_GC_New(PyContextVar): the address, and the object at this address when its fields are filled -/
  memVar : S → Nat × S
  newVar : Nat → Var O → S → O × S
  tok : O → S → Tok O
  putTok : O → Tok O → S → S
  newTok : Tok O → S → O × S
  ts : S → Thread O
  putTs : Thread O → S → S
  /-- context_watchers[i] and active_context_watchers -/
  watcher : Nat → S → Option O
  putWatcher : Nat → Option O → S → S
  bits : S → Nat
  putBits : Nat → S → S
  /-- a watcher called with an event and an object, `cb(event, ctx) < 0` with its exception; PyErr_FormatUnraisable() for this exception, with its format and the object for %R -/
  callback : O → Nat → O → Op E S Unit
  unraisable : E → String → O → S → S
  /-- the singleton Token.MISSING -/
  missing : O
  /-- PyUnicode_Check(), PyObject_Repr(), the address of an object, and Py_HashPointer() of an address -/
  isStr : O → S → Bool
  repr : O → Op E S String
  addr : O → Nat
  hashPtr : Nat → Int
  /-- PyUnicode_FromString() of the bytes before the NUL -/
  fromUtf8 : List UInt8 → Op E S O
  /-- _Py_CalculateSuggestions(): the name that is meant, if there is one -/
  suggest : List String → String → Option String
  /-- a call with arguments by place and by name -/
  call : O → List O → List (String × O) → Op E S O
  /-- a reference to an object is given back; when it was the last one, what `__del__` does -/
  drop : O → S → S
  /-- the dict of the type Token, and PyDict_SetItemString() -/
  tokenDict : O
  setItem : O → String → O → Op E S Unit

def tcheck (b : O → S → Bool) (o : O) (msg : String) : L E S Unit := withS fun s => if b o s = true then return () else fail "TypeError" msg
/-- `%p`: 0x and the digits to the base 16 -/
def ptrText (n : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)
def step (f : S → S) : L E S Unit := make fun s => ((), f s)
def never : L E S α := lift Hamt.never

variable [DecidableEq O]
/-- context_get_vars() (:70-79) and context_get_current_vars() (:82-89) -/
def getVars_ (W : World O E S) (c : O) : L E S O := withS fun s => match (W.ctx c s).vars with | some v => return v | none => never
/-- context_set_vars() (:94-102) -/
def setVars_ (W : World O E S) (c new : O) : L E S Unit := withS fun s => do
  let old := (W.ctx c s).vars
  step fun s => W.putCtx c { W.ctx c s with vars := some new } s
  match old with | some o => step (W.drop o) | none => return ()
/-- _PyContext_NewHamtForTests() (:106-109) -/
def newHamt_ (W : World O E S) : L E S O := new_ W.H
/-- _context_alloc() (:469-485) -/
def alloc_ (W : World O E S) : L E S O := make (W.newCtx ⟨none, none, false⟩)
/-- context_new_empty() (:489-504) and PyContext_New() (:113-116) -/
def newEmpty_ (W : World O E S) : L E S O := do
  let c ← alloc_ W
  let v ← new_ W.H
  step fun s => W.putCtx c { W.ctx c s with vars := some v } s
  return c
/-- context_new_from_vars() (:508-519) -/
def newFromVars_ (W : World O E S) (v : O) : L E S O := do
  let c ← alloc_ W
  step fun s => W.putCtx c { W.ctx c s with vars := some v } s
  return c
/-- context_get() (:523-536) -/
def current_ (W : World O E S) : L E S O := withS fun s => match (W.ts s).context with
  | some c => return c
  | none => do let c ← newEmpty_ W; step fun s => W.putTs { W.ts s with context := some c } s; return c
/-- PyContext_Copy() (:120-128), and _contextvars_Context_copy_impl() (:776-783), which has no check -/
def copyOf_ (W : World O E S) (c : O) : L E S O := do let v ← getVars_ W c; newFromVars_ W v
def copy_ (W : World O E S) (c : O) : L E S O := do tcheck W.isCtx c "an instance of Context was expected"; copyOf_ W c
/-- PyContext_CopyCurrent() (:132-140) -/
def copyCurrent_ (W : World O E S) : L E S O := do let c ← current_ W; copyOf_ W c

/-- context_event_name() (:143-151); Py_CONTEXT_SWITCHED is 1. -/
def eventName_ (event : Nat) : String := if event = 1 then "Py_CONTEXT_SWITCHED" else "?"
/-- The loop of notify_context_watchers() (:166-181); bits is a uint8_t, so there are at most 8 turns. -/
def notifyLoop (W : World O E S) (event : Nat) (x : O) : Nat → Nat → Nat → L E S Unit
  | 0, _, _ => return ()
  | n + 1, bits, i =>
    if bits = 0 then return ()
    else if bits % 2 = 1 then withS fun s => match W.watcher i s with
      | none => notifyLoop W event x n (bits / 2) (i + 1)
      | some cb => do
        match ← try_ (W.callback cb event x) with
        | .ok _ => notifyLoop W event x n (bits / 2) (i + 1)
        | .error e => do step (W.unraisable e s!"Exception ignored in {eventName_ event} watcher callback for %R" x); notifyLoop W event x n (bits / 2) (i + 1)
    else notifyLoop W event x n (bits / 2) (i + 1)
/-- notify_context_watchers() (:154-182) -/
def notify_ (W : World O E S) (event : Nat) (ctx : Option O) : L E S Unit := withS fun s => notifyLoop W event (ctx.getD W.H.none) 8 (W.bits s) 0
/-- PyContext_AddWatcher() (:186-201) -/
def addWatcher_ (W : World O E S) (cb : O) : L E S Nat := withS fun s => go s (List.range 8)
where go (s : S) : List Nat → L E S Nat
  | [] => fail "RuntimeError" "no more context watcher IDs available"
  | i :: l => match W.watcher i s with
    | none => do step (W.putWatcher i (some cb)); step fun s => W.putBits (W.bits s ||| 1 <<< i) s; return i
    | some _ => go s l
/-- PyContext_ClearWatcher() (:205-220) -/
def clearWatcher_ (W : World O E S) (id : Int) : L E S Unit := withS fun s =>
  if id < 0 ∨ id ≥ 8 then fail "ValueError" s!"Invalid context watcher ID {id}"
  else match W.watcher id.toNat s with
    | none => fail "ValueError" s!"No context watcher set for ID {id}"
    | some _ => do step (W.putWatcher id.toNat none); step fun s => W.putBits (W.bits s &&& (255 - 1 <<< id.toNat)) s
/-- context_switched() (:224-230); context_ver is a uint64_t. -/
def switched_ (W : World O E S) : L E S Unit := do
  step fun s => W.putTs { W.ts s with ver := ((W.ts s).ver + 1) % 2 ^ 64 } s
  withS fun s => notify_ W 1 (W.ts s).context

/-- _PyContext_Enter() (:234-255) and PyContext_Enter() (:259-264) -/
def enter_ (W : World O E S) (o : O) : L E S Unit := do
  tcheck W.isCtx o "an instance of Context was expected"
  withS fun s => do
    let already := (W.ctx o s).entered
    step fun s => W.putCtx o { W.ctx o s with entered := true } s
    if already = true then do let r ← op (W.repr o); fail "RuntimeError" s!"cannot enter context: {r} is already entered"
    else do
      step fun s => W.putCtx o { W.ctx o s with prev := (W.ts s).context } s
      step fun s => W.putTs { W.ts s with context := some o } s
      switched_ W
/-- _PyContext_Exit() (:268-294) and PyContext_Exit() (:297-302) -/
def exit_ (W : World O E S) (o : O) : L E S Unit := do
  tcheck W.isCtx o "an instance of Context was expected"
  withS fun s =>
    if ¬(W.ctx o s).entered = true then do let r ← op (W.repr o); fail "RuntimeError" s!"cannot exit context: {r} has not been entered"
    else if (W.ts s).context ≠ some o then fail "RuntimeError" "cannot exit context: thread state references a different context object"
    else do
      step fun s => W.putTs { W.ts s with context := (W.ctx o s).prev } s
      step fun s => W.putCtx o { W.ctx o s with prev := none } s
      step fun s => W.putCtx o { W.ctx o s with entered := false } s
      switched_ W

/-- PyContextVar_Get() (:319-382): `none` for NULL in *val -/
def varGet_ (W : World O E S) (v : O) (dflt : Option O) : L E S (Option O) := do
  tcheck W.isVar v "an instance of ContextVar was expected"
  withS fun s =>
    let notFound : S → Option O := fun s => match dflt with | some d => some d | none => (W.var v s).dflt
    match (W.ts s).context with
    | none => return notFound s
    | some c =>
      if (W.var v s).cached ≠ none ∧ (W.var v s).tsid = (W.ts s).id ∧ (W.var v s).tsver = (W.ts s).ver then return (W.var v s).cached
      else do
        let vars ← getVars_ W c
        match ← find_ W.H vars v with
        | some x => do step fun s => W.putVar v { W.var v s with cached := some x, tsid := (W.ts s).id, tsver := (W.ts s).ver } s; return some x
        | none => withS fun s => return notFound s
/-- contextvar_set() (:857-883) -/
def setVar_ (W : World O E S) (v x : O) : L E S Unit := do
  step fun s => W.putVar v { W.var v s with cached := none } s
  let c ← current_ W
  let vars ← getVars_ W c
  let new ← assoc_ W.H vars v x
  step fun s => W.putVar v { W.var v s with cached := some x, tsid := (W.ts s).id, tsver := (W.ts s).ver } s
  setVars_ W c new
/-- contextvar_del() (:886-911) -/
def delVar_ (W : World O E S) (v : O) : L E S Unit := do
  step fun s => W.putVar v { W.var v s with cached := none } s
  let c ← current_ W
  let vars ← getVars_ W c
  let new ← without_ W.H vars v
  if vars = new then raiseObj W.H "LookupError" v else setVars_ W c new
/-- token_new() (:1369-1386) -/
def newTok_ (W : World O E S) (c v : O) (old : Option O) : L E S O := make (W.newTok ⟨c, v, old, false⟩)
/-- PyContextVar_Set() (:386-416) and _contextvars_ContextVar_set_impl() (:1132-1136) -/
def varSet_ (W : World O E S) (v x : O) : L E S O := do
  tcheck W.isVar v "an instance of ContextVar was expected"
  let c ← current_ W
  let vars ← getVars_ W c
  let old ← find_ W.H vars v
  let t ← newTok_ W c v old
  setVar_ W v x
  return t
/-- PyContextVar_Reset() (:420-454) -/
def varReset_ (W : World O E S) (v t : O) : L E S Unit := do
  tcheck W.isVar v "an instance of ContextVar was expected"
  tcheck W.isTok t "an instance of Token was expected"
  withS fun s =>
    if (W.tok t s).used = true then do let r ← op (W.repr t); fail "RuntimeError" s!"{r} has already been used once"
    else if v ≠ (W.tok t s).var then do let r ← op (W.repr t); fail "ValueError" s!"{r} was created by a different ContextVar"
    else do
      let c ← current_ W
      withS fun s =>
        if c ≠ (W.tok t s).ctx then do let r ← op (W.repr t); fail "ValueError" s!"{r} was created in a different Context"
        else do
          step fun s => W.putTok t { W.tok t s with used := true } s
          withS fun s => match (W.tok t s).old with
            | none => delVar_ W v
            | some x => setVar_ W v x

/-! ### Context -/
/-- context_check_key_type() (:539-548) -/
def checkKey_ (W : World O E S) (k : O) : L E S Unit := withS fun s =>
  if W.isVar k s = true then return () else do let r ← op (W.repr k); fail "TypeError" s!"a ContextVar key was expected, got {r}"
/-- context_tp_new() (:551-559) -/
def ctxNew_ (W : World O E S) (args : List O) (kwds : List (String × O)) : L E S O :=
  if args.length ≠ 0 ∨ kwds.length ≠ 0 then fail "TypeError" "Context() does not accept any arguments" else newEmpty_ W
/-- context_tp_clear() (:562-568) -/
def ctxClear_ (W : World O E S) (c : O) : L E S Unit := do
  withS fun s => do
    let prev := (W.ctx c s).prev
    step fun s => W.putCtx c { W.ctx c s with prev := none } s
    match prev with | some p => step (W.drop p) | none => return ()
  withS fun s => do
    let vars := (W.ctx c s).vars
    step fun s => W.putCtx c { W.ctx c s with vars := none } s
    match vars with | some p => step (W.drop p) | none => return ()
/-- context_tp_dealloc() (:580-590) -/
def ctxDealloc_ (W : World O E S) (c : O) : L E S Unit := do
  withS fun s => if W.H.weak c s = true then step (W.H.clearWeak c) else return ()
  ctxClear_ W c
  step (W.H.free c)
/-- context_tp_iter() (:593-600), _contextvars_Context_items_impl(), _keys_impl(), _values_impl() (:725-732, :742-749, :759-766) -/
def ctxIter_ (W : World O E S) (kind : Hamt.Kind) (c : O) : L E S O := do let v ← getVars_ W c; baseiterNew_ W.H kind v
/-- context_tp_richcompare() (:603-630) -/
def ctxCompare_ (W : World O E S) (v w : O) (c : Cmp) : L E S O := withS fun s =>
  if ¬W.isCtx v s = true ∨ ¬W.isCtx w s = true ∨ (c ≠ .eq ∧ c ≠ .ne) then return W.H.notImpl
  else do
    let a ← getVars_ W v
    let b ← getVars_ W w
    let res ← eq_ W.H a b
    return W.H.ofBool (if c = .ne then !res else res)
/-- context_tp_len() (:633-640) -/
def ctxLen_ (W : World O E S) (c : O) : L E S Int := do let v ← getVars_ W c; len_ W.H v
/-- context_tp_subscript() (:643-662) -/
def ctxItem_ (W : World O E S) (c k : O) : L E S O := do
  checkKey_ W k
  let v ← getVars_ W c
  match ← find_ W.H v k with | none => raiseObj W.H "KeyError" k | some x => return x
/-- context_tp_contains() (:665-676) -/
def ctxHas_ (W : World O E S) (c k : O) : L E S Bool := do
  checkKey_ W k
  let v ← getVars_ W c
  let r ← find_ W.H v k
  return r.isSome
/-- _contextvars_Context_get_impl() (:693-713), with the default that its method has -/
def ctxGet_ (W : World O E S) (c : O) (args : List O) : L E S O := do
  checkArgs "get" args.length 1 2
  match args with
  | k :: rest => do
    checkKey_ W k
    let v ← getVars_ W c
    match ← find_ W.H v k with | none => return rest.headD W.H.none | some x => return x
  | [] => never
/-- context_run() (:787-811) -/
def run_ (W : World O E S) (c : O) (args : List O) (kw : List (String × O)) : L E S O := match args with
  | [] => fail "TypeError" "run() missing 1 required positional argument"
  | f :: rest => do
    enter_ W c
    let r ← try_ (W.call f rest kw)
    exit_ W c
    match r with | .ok x => return x | .error e => throwX (.out e)

/-! ### ContextVar -/
/-- contextvar_generate_hash() (:914-939) -/
def varHash_ (W : World O E S) (addr : Nat) (name : O) : L E S Int := do
  let h ← op (W.H.hash name)
  let res := (BitVec.ofInt 64 (W.hashPtr addr) ^^^ BitVec.ofInt 64 h).toInt
  return if res = -1 then -2 else res
/-- contextvar_new() (:942-976) -/
def newVar_ (W : World O E S) (name : O) (dflt : Option O) : L E S O := do
  tcheck W.isStr name "context variable name must be a str"
  let a ← make W.memVar
  let h ← varHash_ W a name
  make (W.newVar a ⟨name, dflt, none, 0, 0, h⟩)
/-- PyContextVar_New() (:306-315) -/
def varNew_ (W : World O E S) (name : List UInt8) (dflt : Option O) : L E S O := do let n ← op (W.fromUtf8 name); newVar_ W n dflt
/-- PyArg_ParseTupleAndKeywords() with "O|$O:ContextVar" and the names "" and "default" (Python/getargs.c:1673-1988) -/
def parseVar_ (W : World O E S) (args : List O) (kwds : List (String × O)) : L E S (O × Option O) :=
  if args.length + kwds.length > 2 then fail "TypeError" (if args.length = 0 then s!"ContextVar() takes at most 2 keyword arguments ({args.length + kwds.length} given)" else s!"ContextVar() takes at most 2 arguments ({args.length + kwds.length} given)")
  else match args with
    | [] => fail "TypeError" "ContextVar() takes exactly 1 positional argument (0 given)"
    | [name] => match kwds with
      | [] => return (name, none)
      | (k, d) :: _ => if k = "default" then return (name, some d) else fail "TypeError" (match W.suggest ["default"] k with
        | some g => s!"ContextVar() got an unexpected keyword argument '{k}'. Did you mean '{g}'?"
        | none => s!"ContextVar() got an unexpected keyword argument '{k}'")
    | l => fail "TypeError" s!"ContextVar() takes at most 1 positional argument ({l.length} given)"
/-- contextvar_tp_new() (:989-1002) -/
def varTpNew_ (W : World O E S) (args : List O) (kwds : List (String × O)) : L E S O := do let r ← parseVar_ W args kwds; newVar_ W r.1 r.2
/-- contextvar_tp_hash() (:1036-1040) -/
def varTpHash_ (W : World O E S) (v : O) : L E S Int := withS fun s => return (W.var v s).hash
/-- contextvar_tp_repr() (:1043-1080) -/
def varRepr_ (W : World O E S) (v : O) : L E S String := withS fun s => do
  let n ← op (W.repr (W.var v s).name)
  let t := "<ContextVar name=" ++ n
  withS fun s => match (W.var v s).dflt with
    | some d => do let r ← op (W.repr d); return t ++ " default=" ++ r ++ " at " ++ ptrText (W.addr v) ++ ">"
    | none => return t ++ " at " ++ ptrText (W.addr v) ++ ">"
/-- _contextvars_ContextVar_get_impl() (:1100-1114) -/
def pyGet_ (W : World O E S) (v : O) (args : List O) : L E S O := do
  checkArgs "get" args.length 0 1
  match ← varGet_ W v args.head? with | none => raiseObj W.H "LookupError" v | some x => return x
/-- _contextvars_ContextVar_reset_impl() (:1150-1164) -/
def pyReset_ (W : World O E S) (v t : O) : L E S O := withS fun s =>
  if ¬W.isTok t s = true then do let r ← op (W.repr t); fail "TypeError" s!"expected an instance of Token, got {r}"
  else do varReset_ W v t; return W.H.none

/-! ### Token -/
/-- token_tp_new() (:1215-1220) -/
def tokNew_ (_W : World O E S) (_type : O) (_args : List O) (_kwds : List (String × O)) : L E S O := fail "RuntimeError" "Tokens can only be created by ContextVars"
/-- token_tp_repr() (:1251-1280) -/
def tokRepr_ (W : World O E S) (t : O) : L E S String := withS fun s => do
  let a := "<Token" ++ if (W.tok t s).used = true then " used" else ""
  let r ← op (W.repr (W.tok t s).var)
  return a ++ " var=" ++ r ++ " at " ++ ptrText (W.addr t) ++ ">"
/-- token_get_var() (:1283-1287), get_token_missing() (:1422-1425), token_get_old_value() (:1290-1298), token_enter_impl() (:1313-1317) -/
def tokVar_ (W : World O E S) (t : O) : L E S O := withS fun s => return (W.tok t s).var
def getMissing_ (W : World O E S) : L E S O := return W.missing
def tokOld_ (W : World O E S) (t : O) : L E S O := withS fun s => match (W.tok t s).old with | none => getMissing_ W | some x => return x
def tokEnter_ (_W : World O E S) (t : O) : L E S O := return t
/-- token_exit_impl() (:1331-1340) -/
def tokExit_ (W : World O E S) (t _type _val _tb : O) : L E S O := withS fun s => do varReset_ W (W.tok t s).var t; return W.H.none
/-- context_token_missing_tp_repr() (:1393-1396) -/
def missingRepr_ (_W : World O E S) (_self : O) : L E S String := return "<Token.MISSING>"
/-- _PyContext_Init() (:1432-1445): the text of the PyStatus, `none` for _PyStatus_OK() -/
def init_ (W : World O E S) : L E S (Option String) := do
  match ← try_ (W.setItem W.tokenDict "MISSING" W.missing) with
  | .error _ => return some "can't init context types"
  | .ok _ => return none
end PyLean.CoreLibs.Cvar

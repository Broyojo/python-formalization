import PyLean.CoreLibs.Cvar.Model

/-! What each function of Python/context.c gives, step by step, for each state and each outside (CPython 3.15.2) -/

namespace PyLean.CoreLibs.Cvar

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt

/-- The functions of the file. The two of a pair that behave the same (`enter` is PyContext_Enter(), `enterTs` is _PyContext_Enter()) have a field each. -/
structure Fns where
  getVars : ∀ {O E S : Type}, World O E S → O → L E S O
  curVars : ∀ {O E S : Type}, World O E S → O → L E S O
  setVars : ∀ {O E S : Type}, World O E S → O → O → L E S Unit
  newHamt : ∀ {O E S : Type}, World O E S → L E S O
  new : ∀ {O E S : Type}, World O E S → L E S O
  copy : ∀ {O E S : Type}, World O E S → O → L E S O
  copyCurrent : ∀ {O E S : Type}, World O E S → L E S O
  eventName : Nat → String
  notify : ∀ {O E S : Type}, World O E S → Nat → Option O → L E S Unit
  addWatcher : ∀ {O E S : Type}, World O E S → O → L E S Nat
  clearWatcher : ∀ {O E S : Type}, World O E S → Int → L E S Unit
  switched : ∀ {O E S : Type}, World O E S → L E S Unit
  enterTs : ∀ {O E S : Type}, World O E S → O → L E S Unit
  enter : ∀ {O E S : Type}, World O E S → O → L E S Unit
  exitTs : ∀ {O E S : Type} [DecidableEq O], World O E S → O → L E S Unit
  exit : ∀ {O E S : Type} [DecidableEq O], World O E S → O → L E S Unit
  varNew : ∀ {O E S : Type}, World O E S → List UInt8 → Option O → L E S O
  varGet : ∀ {O E S : Type} [DecidableEq O], World O E S → O → Option O → L E S (Option O)
  varSet : ∀ {O E S : Type} [DecidableEq O], World O E S → O → O → L E S O
  varReset : ∀ {O E S : Type} [DecidableEq O], World O E S → O → O → L E S Unit
  alloc : ∀ {O E S : Type}, World O E S → L E S O
  newEmpty : ∀ {O E S : Type}, World O E S → L E S O
  newFromVars : ∀ {O E S : Type}, World O E S → O → L E S O
  current : ∀ {O E S : Type}, World O E S → L E S O
  checkKey : ∀ {O E S : Type}, World O E S → O → L E S Unit
  ctxNew : ∀ {O E S : Type}, World O E S → List O → List (String × O) → L E S O
  ctxClear : ∀ {O E S : Type}, World O E S → O → L E S Unit
  ctxDealloc : ∀ {O E S : Type}, World O E S → O → L E S Unit
  ctxIter : ∀ {O E S : Type}, World O E S → O → L E S O
  ctxCompare : ∀ {O E S : Type} [DecidableEq O], World O E S → O → O → Cmp → L E S O
  ctxLen : ∀ {O E S : Type}, World O E S → O → L E S Int
  ctxItem : ∀ {O E S : Type} [DecidableEq O], World O E S → O → O → L E S O
  ctxHas : ∀ {O E S : Type} [DecidableEq O], World O E S → O → O → L E S Bool
  ctxGet : ∀ {O E S : Type} [DecidableEq O], World O E S → O → List O → L E S O
  ctxItems : ∀ {O E S : Type}, World O E S → O → L E S O
  ctxKeys : ∀ {O E S : Type}, World O E S → O → L E S O
  ctxValues : ∀ {O E S : Type}, World O E S → O → L E S O
  ctxCopy : ∀ {O E S : Type}, World O E S → O → L E S O
  run : ∀ {O E S : Type} [DecidableEq O], World O E S → O → List O → List (String × O) → L E S O
  setVar : ∀ {O E S : Type} [DecidableEq O], World O E S → O → O → L E S Unit
  delVar : ∀ {O E S : Type} [DecidableEq O], World O E S → O → L E S Unit
  varHash : ∀ {O E S : Type}, World O E S → Nat → O → L E S Int
  newVar : ∀ {O E S : Type}, World O E S → O → Option O → L E S O
  varTpNew : ∀ {O E S : Type}, World O E S → List O → List (String × O) → L E S O
  varTpHash : ∀ {O E S : Type}, World O E S → O → L E S Int
  varRepr : ∀ {O E S : Type}, World O E S → O → L E S String
  pyGet : ∀ {O E S : Type} [DecidableEq O], World O E S → O → List O → L E S O
  pySet : ∀ {O E S : Type} [DecidableEq O], World O E S → O → O → L E S O
  pyReset : ∀ {O E S : Type} [DecidableEq O], World O E S → O → O → L E S O
  tokNew : ∀ {O E S : Type}, World O E S → O → List O → List (String × O) → L E S O
  tokRepr : ∀ {O E S : Type}, World O E S → O → L E S String
  tokVar : ∀ {O E S : Type}, World O E S → O → L E S O
  tokOld : ∀ {O E S : Type}, World O E S → O → L E S O
  tokEnter : ∀ {O E S : Type}, World O E S → O → L E S O
  tokExit : ∀ {O E S : Type} [DecidableEq O], World O E S → O → O → O → O → L E S O
  newTok : ∀ {O E S : Type}, World O E S → O → O → Option O → L E S O
  missingRepr : ∀ {O E S : Type}, World O E S → O → L E S String
  getMissing : ∀ {O E S : Type}, World O E S → L E S O
  init : ∀ {O E S : Type}, World O E S → L E S (Option String)
def fns : Fns where
  getVars := getVars_
  curVars := getVars_
  setVars := setVars_
  newHamt := newHamt_
  new := newEmpty_
  copy := copy_
  copyCurrent := copyCurrent_
  eventName := eventName_
  notify := notify_
  addWatcher := addWatcher_
  clearWatcher := clearWatcher_
  switched := switched_
  enterTs := enter_
  enter := enter_
  exitTs := fun W => exit_ W
  exit := fun W => exit_ W
  varNew := varNew_
  varGet := fun W => varGet_ W
  varSet := fun W => varSet_ W
  varReset := fun W => varReset_ W
  alloc := alloc_
  newEmpty := newEmpty_
  newFromVars := newFromVars_
  current := current_
  checkKey := checkKey_
  ctxNew := ctxNew_
  ctxClear := ctxClear_
  ctxDealloc := ctxDealloc_
  ctxIter := fun W => ctxIter_ W .keys
  ctxCompare := fun W => ctxCompare_ W
  ctxLen := ctxLen_
  ctxItem := fun W => ctxItem_ W
  ctxHas := fun W => ctxHas_ W
  ctxGet := fun W => ctxGet_ W
  ctxItems := fun W => ctxIter_ W .items
  ctxKeys := fun W => ctxIter_ W .keys
  ctxValues := fun W => ctxIter_ W .values
  ctxCopy := copyOf_
  run := fun W => run_ W
  setVar := fun W => setVar_ W
  delVar := fun W => delVar_ W
  varHash := varHash_
  newVar := newVar_
  varTpNew := varTpNew_
  varTpHash := varTpHash_
  varRepr := varRepr_
  pyGet := fun W => pyGet_ W
  pySet := fun W => varSet_ W
  pyReset := fun W => pyReset_ W
  tokNew := tokNew_
  tokRepr := tokRepr_
  tokVar := tokVar_
  tokOld := tokOld_
  tokEnter := tokEnter_
  tokExit := fun W => tokExit_ W
  newTok := newTok_
  missingRepr := missingRepr_
  getMissing := getMissing_
  init := init_

/-! ### The parts that several functions share: s is the state before, y the result of the whole function, and K what holds behind the part. -/
section
variable {O E S β : Type}
/-- The mark for a context without its mapping, which only tp_clear() makes -/
def NotReached (s : S) (y : Res E S β) : Prop := y = (.error (.new "NOT REACHED" ""), s)
def CheckAt (b : O → S → Bool) (o : O) (msg : String) (s : S) (y : Res E S β) (K : Prop) : Prop := (b o s = true → K) ∧ (b o s = false → y = (.error (.new "TypeError" msg), s))
/-- The text of an error with the repr of an object, whose own exception comes out in its place -/
def ReprError (W : World O E S) (o : O) (cls before behind : String) (s : S) (y : Res E S β) : Prop := Ask (W.repr o s) y fun r s => y = (.error (.new cls (before ++ r ++ behind)), s)
def VarsAt (W : World O E S) (c : O) (s : S) (y : Res E S β) (K : O → Prop) : Prop := Opt (W.ctx c s).vars (NotReached s y) K
/-- The new mapping is in its place before the old one is given back. -/
def SetVarsAt (W : World O E S) (c new : O) (s : S) (K : S → Prop) : Prop :=
  Opt (W.ctx c s).vars (K (W.putCtx c { W.ctx c s with vars := some new } s)) fun old => K (W.drop old (W.putCtx c { W.ctx c s with vars := some new } s))
/-- A new context, not entered, with no previous one, with the mapping v -/
def NewAt (W : World O E S) (v : O) (s : S) (K : O → S → Prop) : Prop := ∀ c s1, W.newCtx ⟨none, none, false⟩ s = (c, s1) → K c (W.putCtx c { W.ctx c s1 with vars := some v } s1)
/-- The context of the thread; when it has none, a new empty one, which becomes its context -/
def CurAt (W : World O E S) (s : S) (K : O → S → Prop) : Prop := Opt (W.ts s).context (NewAt W W.H.empty s fun c s => K c (W.putTs { W.ts s with context := some c } s)) fun c => K c s
/-- The watchers with these numbers in turn: one that is not there any more is left out, and an exception of one is told as unraisable and does not stop the others. -/
def NotifyAt (W : World O E S) (event : Nat) (name : String) (x : O) : List Nat → S → (S → Prop) → Prop
  | [], s, K => K s
  | i :: l, s, K => Opt (W.watcher i s) (NotifyAt W event name x l s K) fun cb =>
    Try (W.callback cb event x s) (fun e s => NotifyAt W event name x l (W.unraisable e ("Exception ignored in " ++ name ++ " watcher callback for %R") x s) K) fun _ s => NotifyAt W event name x l s K
def numbers (bits : Nat) : List Nat := (List.range 8).filter fun i => bits.testBit i
/-- The number of switches grows by one, then the watchers that are active at this time get the context that the thread now has, or None. -/
def SwitchAt (W : World O E S) (s : S) (K : S → Prop) : Prop := ∀ s1, s1 = W.putTs { W.ts s with ver := ((W.ts s).ver + 1) % 2 ^ 64 } s →
  NotifyAt W 1 "Py_CONTEXT_SWITCHED" ((W.ts s1).context.getD W.H.none) (numbers (W.bits s1)) s1 K
def EnterAt (W : World O E S) (o : O) (s : S) (y : Res E S β) (K : S → Prop) : Prop := CheckAt W.isCtx o "an instance of Context was expected" s y <| ∀ s1, s1 = W.putCtx o { W.ctx o s with entered := true } s →
  ((W.ctx o s).entered = true → ReprError W o "RuntimeError" "cannot enter context: " " is already entered" s1 y) ∧
  ((W.ctx o s).entered = false → ∀ s2, s2 = W.putCtx o { W.ctx o s1 with prev := (W.ts s1).context } s1 → SwitchAt W (W.putTs { W.ts s2 with context := some o } s2) K)
def ExitAt (W : World O E S) (o : O) (s : S) (y : Res E S β) (K : S → Prop) : Prop := CheckAt W.isCtx o "an instance of Context was expected" s y <|
  ((W.ctx o s).entered = false → ReprError W o "RuntimeError" "cannot exit context: " " has not been entered" s y) ∧
  ((W.ctx o s).entered = true → ((W.ts s).context ≠ some o → y = (.error (.new "RuntimeError" "cannot exit context: thread state references a different context object"), s)) ∧
    ((W.ts s).context = some o → ∀ s1 s2, s1 = W.putTs { W.ts s with context := (W.ctx o s).prev } s → s2 = W.putCtx o { W.ctx o s1 with prev := none } s1 → SwitchAt W (W.putCtx o { W.ctx o s2 with entered := false } s2) K))
def KeyAt (W : World O E S) (k : O) (s : S) (y : Res E S β) (K : Prop) : Prop := (W.isVar k s = true → K) ∧ (W.isVar k s = false → ReprError W k "TypeError" "a ContextVar key was expected, got " "" s y)
variable [DecidableEq O]
/-- The cache is emptied, the pair is stored in the mapping of the current context, the new value goes into the cache with the thread and the number of its switches, then the mapping is exchanged. -/
def SetAt (W : World O E S) (v x : O) (s : S) (y : Res E S β) (K : S → Prop) : Prop := CurAt W (W.putVar v { W.var v s with cached := none } s) fun c s => VarsAt W c s y fun vars =>
  Behind (AssocX W.H vars v x s) y fun new s => SetVarsAt W c new (W.putVar v { W.var v s with cached := some x, tsid := (W.ts s).id, tsver := (W.ts s).ver } s) K
/-- The cache is emptied and the pair is taken away; LookupError with the variable when it was not there. -/
def DelAt (W : World O E S) (v : O) (s : S) (y : Res E S β) (K : S → Prop) : Prop := CurAt W (W.putVar v { W.var v s with cached := none } s) fun c s => VarsAt W c s y fun vars =>
  Behind (WithoutX W.H vars v s) y fun new s => (vars = new → y = (.error (.out (W.H.setObject "LookupError" v s).1), (W.H.setObject "LookupError" v s).2)) ∧ (vars ≠ new → SetVarsAt W c new s K)
/-- The checks in this order: the types, a token that was used, one of another variable, one of another context. The token counts as used before the value is put back. -/
def ResetAt (W : World O E S) (v t : O) (s : S) (y : Res E S β) (K : S → Prop) : Prop := CheckAt W.isVar v "an instance of ContextVar was expected" s y <| CheckAt W.isTok t "an instance of Token was expected" s y <|
  ((W.tok t s).used = true → ReprError W t "RuntimeError" "" " has already been used once" s y) ∧ ((W.tok t s).used = false →
    (v ≠ (W.tok t s).var → ReprError W t "ValueError" "" " was created by a different ContextVar" s y) ∧ (v = (W.tok t s).var → CurAt W s fun c s =>
      (c ≠ (W.tok t s).ctx → ReprError W t "ValueError" "" " was created in a different Context" s y) ∧ (c = (W.tok t s).ctx → ∀ s1, s1 = W.putTok t { W.tok t s with used := true } s →
        Opt (W.tok t s1).old (DelAt W v s1 y K) fun x => SetAt W v x s1 y K)))
def SetTokAt (W : World O E S) (v x : O) (s : S) (y : Res E S O) : Prop := CheckAt W.isVar v "an instance of ContextVar was expected" s y <| CurAt W s fun c s => VarsAt W c s y fun vars =>
  Behind (FindX W.H vars v s) y fun old s => ∀ t s1, W.newTok ⟨c, v, old, false⟩ s = (t, s1) → SetAt W v x s1 y fun s => y = (.ok t, s)
/-- The value: without a context there is none in it; the cache counts when it is of this thread and of this number of switches; else the mapping is asked, and what it has goes into the cache.
Without a value: d, the argument; when it is left out, the default of the variable; when it has none, NULL. -/
def GetAt (W : World O E S) (v : O) (d : Option O) (s : S) (y : Res E S β) (K : Option O → S → Prop) : Prop := CheckAt W.isVar v "an instance of ContextVar was expected" s y <|
  Opt (W.ts s).context (Opt d (K (W.var v s).dflt s) fun d => K (some d) s) fun c =>
    ((∃ x, (W.var v s).cached = some x ∧ (W.var v s).tsid = (W.ts s).id ∧ (W.var v s).tsver = (W.ts s).ver ∧ K (some x) s) ∨
     (¬((W.var v s).cached ≠ none ∧ (W.var v s).tsid = (W.ts s).id ∧ (W.var v s).tsver = (W.ts s).ver) ∧ VarsAt W c s y fun vars => Behind (FindX W.H vars v s) y fun r s =>
      Opt r (Opt d (K (W.var v s).dflt s) fun d => K (some d) s) fun x => K (some x) (W.putVar v { W.var v s with cached := some x, tsid := (W.ts s).id, tsver := (W.ts s).ver } s)))
end
section
variable {O E S β : Type}
/-- A field that is emptied before the object in it is given back -/
def ClearAt (W : World O E S) (o : Option O) (s : S) (K : S → Prop) : Prop := Opt o (K s) fun o => K (W.drop o s)
def ClearsAt (W : World O E S) (c : O) (s : S) (K : S → Prop) : Prop := ClearAt W (W.ctx c s).prev (W.putCtx c { W.ctx c s with prev := none } s) fun s => ClearAt W (W.ctx c s).vars (W.putCtx c { W.ctx c s with vars := none } s) K
def HashVarAt (W : World O E S) (a : Nat) (name : O) (s : S) (y : Res E S β) (K : Int → S → Prop) : Prop := Ask (W.H.hash name s) y fun h s => ∀ r : Int, -2 ^ 63 ≤ r → r < 2 ^ 63 → r ≠ -1 →
  ((∀ i, i < 64 → ibit r i = (ibit (W.hashPtr a) i ^^ ibit h i)) ∨ (r = -2 ∧ ∀ i, i < 64 → ibit (W.hashPtr a) i ≠ ibit h i)) → K r s
def NewVarAt (W : World O E S) (name : O) (d : Option O) (s : S) (y : Res E S O) : Prop := CheckAt W.isStr name "context variable name must be a str" s y <| ∀ a s1, W.memVar s = (a, s1) →
  HashVarAt W a name s1 y fun h s => y = (.ok (W.newVar a ⟨name, d, none, 0, 0, h⟩ s).1, (W.newVar a ⟨name, d, none, 0, 0, h⟩ s).2)
def Iter (W : World O E S) (kind : Hamt.Kind) (c : O) (s : S) (y : Res E S O) : Prop := VarsAt W c s y fun v => NewIterX W.H kind v s y
end

/-- One field for each function. PyContext_Copy() and the method copy(), the two of enter and exit, and so on, have a field each. -/
structure Law (F : Fns) : Prop where
  getVars : ∀ {O E S : Type} (W : World O E S) c s y, VarsAt W c s y (fun v => y = (.ok v, s)) ↔ Gives (F.getVars W c) s y
  curVars : ∀ {O E S : Type} (W : World O E S) c s y, VarsAt W c s y (fun v => y = (.ok v, s)) ↔ Gives (F.curVars W c) s y
  setVars : ∀ {O E S : Type} (W : World O E S) c v s y, SetVarsAt W c v s (fun s => y = (.ok (), s)) ↔ Gives (F.setVars W c v) s y
  newHamt : ∀ {O E S : Type} (W : World O E S) s y, y = (.ok W.H.empty, s) ↔ Gives (F.newHamt W) s y
  new : ∀ {O E S : Type} (W : World O E S) s y, NewAt W W.H.empty s (fun c s => y = (.ok c, s)) ↔ Gives (F.new W) s y
  copy : ∀ {O E S : Type} (W : World O E S) c s y, CheckAt W.isCtx c "an instance of Context was expected" s y (VarsAt W c s y fun v => NewAt W v s fun c s => y = (.ok c, s)) ↔ Gives (F.copy W c) s y
  copyCurrent : ∀ {O E S : Type} (W : World O E S) s y, (CurAt W s fun c s => VarsAt W c s y fun v => NewAt W v s fun c s => y = (.ok c, s)) ↔ Gives (F.copyCurrent W) s y
  eventName : F.eventName 1 = "Py_CONTEXT_SWITCHED" ∧ ∀ n, n ≠ 1 → F.eventName n = "?"
  notify : ∀ {O E S : Type} (W : World O E S) event name x s y, ((event = 1 → name = "Py_CONTEXT_SWITCHED") ∧ (event ≠ 1 → name = "?")) →
    (NotifyAt W event name (x.getD W.H.none) (numbers (W.bits s)) s (fun s => y = (.ok (), s)) ↔ Gives (F.notify W event x) s y)
  /-- The first free number, or RuntimeError when all 8 are taken -/
  addWatcher : ∀ {O E S : Type} (W : World O E S) cb s y, ((∀ i, i < 8 → W.watcher i s = none → (∀ j, j < i → W.watcher j s ≠ none) → ∀ s1, s1 = W.putWatcher i (some cb) s → y = (.ok i, W.putBits (W.bits s1 ||| 2 ^ i) s1)) ∧
    ((∀ j, j < 8 → W.watcher j s ≠ none) → y = (.error (.new "RuntimeError" "no more context watcher IDs available"), s))) ↔ Gives (F.addWatcher W cb) s y
  clearWatcher : ∀ {O E S : Type} (W : World O E S) (id : Int) s y, ((id < 0 ∨ 8 ≤ id → y = (.error (.new "ValueError" s!"Invalid context watcher ID {id}"), s)) ∧
    ∀ i : Nat, id = i → i < 8 → (W.watcher i s = none → y = (.error (.new "ValueError" s!"No context watcher set for ID {id}"), s)) ∧
      ∀ cb, W.watcher i s = some cb → ∀ s1 b, s1 = W.putWatcher i none s → (∀ j, b.testBit j = ((W.bits s1).testBit j && decide (j < 8 ∧ j ≠ i))) → y = (.ok (), W.putBits b s1)) ↔ Gives (F.clearWatcher W id) s y
  switched : ∀ {O E S : Type} (W : World O E S) s y, SwitchAt W s (fun s => y = (.ok (), s)) ↔ Gives (F.switched W) s y
  enterTs : ∀ {O E S : Type} (W : World O E S) c s y, EnterAt W c s y (fun s => y = (.ok (), s)) ↔ Gives (F.enterTs W c) s y
  enter : ∀ {O E S : Type} (W : World O E S) c s y, EnterAt W c s y (fun s => y = (.ok (), s)) ↔ Gives (F.enter W c) s y
  exitTs : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) c s y, ExitAt W c s y (fun s => y = (.ok (), s)) ↔ Gives (F.exitTs W c) s y
  exit : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) c s y, ExitAt W c s y (fun s => y = (.ok (), s)) ↔ Gives (F.exit W c) s y
  varNew : ∀ {O E S : Type} (W : World O E S) name d s y, (Ask (W.fromUtf8 name s) y fun n s => NewVarAt W n d s y) ↔ Gives (F.varNew W name d) s y
  varGet : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) v d s y, GetAt W v d s y (fun r s => y = (.ok r, s)) ↔ Gives (F.varGet W v d) s y
  varSet : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) v x s y, SetTokAt W v x s y ↔ Gives (F.varSet W v x) s y
  varReset : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) v t s y, ResetAt W v t s y (fun s => y = (.ok (), s)) ↔ Gives (F.varReset W v t) s y
  /-- NULL for the mapping and for the previous context, and not entered -/
  alloc : ∀ {O E S : Type} (W : World O E S) s y, y = (.ok (W.newCtx ⟨none, none, false⟩ s).1, (W.newCtx ⟨none, none, false⟩ s).2) ↔ Gives (F.alloc W) s y
  newEmpty : ∀ {O E S : Type} (W : World O E S) s y, NewAt W W.H.empty s (fun c s => y = (.ok c, s)) ↔ Gives (F.newEmpty W) s y
  newFromVars : ∀ {O E S : Type} (W : World O E S) v s y, NewAt W v s (fun c s => y = (.ok c, s)) ↔ Gives (F.newFromVars W v) s y
  current : ∀ {O E S : Type} (W : World O E S) s y, CurAt W s (fun c s => y = (.ok c, s)) ↔ Gives (F.current W) s y
  checkKey : ∀ {O E S : Type} (W : World O E S) k s y, KeyAt W k s y (y = (.ok (), s)) ↔ Gives (F.checkKey W k) s y
  ctxNew : ∀ {O E S : Type} (W : World O E S) a k s y, ((a = [] → k = [] → NewAt W W.H.empty s fun c s => y = (.ok c, s)) ∧ (a ≠ [] ∨ k ≠ [] → y = (.error (.new "TypeError" "Context() does not accept any arguments"), s))) ↔ Gives (F.ctxNew W a k) s y
  /-- First the previous context, then the mapping -/
  ctxClear : ∀ {O E S : Type} (W : World O E S) c s y, ClearsAt W c s (fun s => y = (.ok (), s)) ↔ Gives (F.ctxClear W c) s y
  /-- The weak references are told first, and the memory is freed last. -/
  ctxDealloc : ∀ {O E S : Type} (W : World O E S) c s y, ((W.H.weak c s = true → ClearsAt W c (W.H.clearWeak c s) fun s => y = (.ok (), W.H.free c s)) ∧ (W.H.weak c s = false → ClearsAt W c s fun s => y = (.ok (), W.H.free c s))) ↔ Gives (F.ctxDealloc W c) s y
  ctxIter : ∀ {O E S : Type} (W : World O E S) c s y, Iter W .keys c s y ↔ Gives (F.ctxIter W c) s y
  ctxCompare : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) v w c s y, ((W.isCtx v s = true ∧ W.isCtx w s = true ∧ (c = .eq ∨ c = .ne) → VarsAt W v s y fun a => VarsAt W w s y fun b => Behind (Gives (eq_ W.H a b) s) y fun r s =>
      (c = .eq → y = (.ok (W.H.ofBool r), s)) ∧ (c = .ne → y = (.ok (W.H.ofBool (!r)), s))) ∧
    (¬(W.isCtx v s = true ∧ W.isCtx w s = true ∧ (c = .eq ∨ c = .ne)) → y = (.ok W.H.notImpl, s))) ↔ Gives (F.ctxCompare W v w c) s y
  ctxLen : ∀ {O E S : Type} (W : World O E S) c s y, VarsAt W c s y (fun v => y = (.ok (W.H.tree v s).2, s)) ↔ Gives (F.ctxLen W c) s y
  ctxItem : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) c k s y, KeyAt W k s y (VarsAt W c s y fun v => Behind (FindX W.H v k s) y fun r s =>
    Opt r (y = (.error (.out (W.H.setObject "KeyError" k s).1), (W.H.setObject "KeyError" k s).2)) fun x => y = (.ok x, s)) ↔ Gives (F.ctxItem W c k) s y
  ctxHas : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) c k s y, KeyAt W k s y (VarsAt W c s y fun v => Behind (FindX W.H v k s) y fun r s => Opt r (y = (.ok false, s)) fun _ => y = (.ok true, s)) ↔ Gives (F.ctxHas W c k) s y
  /-- None is the default. -/
  ctxGet : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) c a s y, ((a = [] → y = (.error (.new "TypeError" "get expected at least 1 argument, got 0"), s)) ∧
    (∀ k, a = [k] → KeyAt W k s y (VarsAt W c s y fun v => Behind (FindX W.H v k s) y fun r s => Opt r (y = (.ok W.H.none, s)) fun x => y = (.ok x, s))) ∧
    (∀ k d, a = [k, d] → KeyAt W k s y (VarsAt W c s y fun v => Behind (FindX W.H v k s) y fun r s => Opt r (y = (.ok d, s)) fun x => y = (.ok x, s))) ∧
    (2 < a.length → y = (.error (.new "TypeError" s!"get expected at most 2 arguments, got {a.length}"), s))) ↔ Gives (F.ctxGet W c a) s y
  ctxItems : ∀ {O E S : Type} (W : World O E S) c s y, Iter W .items c s y ↔ Gives (F.ctxItems W c) s y
  ctxKeys : ∀ {O E S : Type} (W : World O E S) c s y, Iter W .keys c s y ↔ Gives (F.ctxKeys W c) s y
  ctxValues : ∀ {O E S : Type} (W : World O E S) c s y, Iter W .values c s y ↔ Gives (F.ctxValues W c) s y
  ctxCopy : ∀ {O E S : Type} (W : World O E S) c s y, (VarsAt W c s y fun v => NewAt W v s fun c s => y = (.ok c, s)) ↔ Gives (F.ctxCopy W c) s y
  /-- The context is left also when the call raises; an exception of the exit comes out in the place of the answer or of the exception of the call. -/
  run : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) c a kw s y, ((a = [] → y = (.error (.new "TypeError" "run() missing 1 required positional argument"), s)) ∧
    ∀ f rest, a = f :: rest → EnterAt W c s y fun s => Try (W.call f rest kw s) (fun e s => ExitAt W c s y fun s => y = (.error (.out e), s)) fun x s => ExitAt W c s y fun s => y = (.ok x, s)) ↔ Gives (F.run W c a kw) s y
  setVar : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) v x s y, SetAt W v x s y (fun s => y = (.ok (), s)) ↔ Gives (F.setVar W v x) s y
  delVar : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) v s y, DelAt W v s y (fun s => y = (.ok (), s)) ↔ Gives (F.delVar W v) s y
  varHash : ∀ {O E S : Type} (W : World O E S) a name s y, HashVarAt W a name s y (fun h s => y = (.ok h, s)) ↔ Gives (F.varHash W a name) s y
  newVar : ∀ {O E S : Type} (W : World O E S) name d s y, NewVarAt W name d s y ↔ Gives (F.newVar W name d) s y
  varTpNew : ∀ {O E S : Type} (W : World O E S) a kw s y, ((2 < a.length + kw.length → a ≠ [] → y = (.error (.new "TypeError" s!"ContextVar() takes at most 2 arguments ({a.length + kw.length} given)"), s)) ∧
    (2 < kw.length → a = [] → y = (.error (.new "TypeError" s!"ContextVar() takes at most 2 keyword arguments ({kw.length} given)"), s)) ∧
    (kw.length ≤ 2 → a = [] → y = (.error (.new "TypeError" "ContextVar() takes exactly 1 positional argument (0 given)"), s)) ∧
    (∀ n d, a = [n, d] → kw = [] → y = (.error (.new "TypeError" "ContextVar() takes at most 1 positional argument (2 given)"), s)) ∧
    (∀ n, a = [n] → kw = [] → NewVarAt W n none s y) ∧ (∀ n d, a = [n] → kw = [("default", d)] → NewVarAt W n (some d) s y) ∧
    ∀ n k d, a = [n] → kw = [(k, d)] → k ≠ "default" → Opt (W.suggest ["default"] k) (y = (.error (.new "TypeError" s!"ContextVar() got an unexpected keyword argument '{k}'"), s)) fun g =>
      y = (.error (.new "TypeError" s!"ContextVar() got an unexpected keyword argument '{k}'. Did you mean '{g}'?"), s)) ↔ Gives (F.varTpNew W a kw) s y
  varTpHash : ∀ {O E S : Type} (W : World O E S) v s y, y = (.ok (W.var v s).hash, s) ↔ Gives (F.varTpHash W v) s y
  varRepr : ∀ {O E S : Type} (W : World O E S) v s y, (Ask (W.repr (W.var v s).name s) y fun n s => Opt (W.var v s).dflt (y = (.ok s!"<ContextVar name={n} at {ptrText (W.addr v)}>", s)) fun d =>
    Ask (W.repr d s) y fun r s => y = (.ok s!"<ContextVar name={n} default={r} at {ptrText (W.addr v)}>", s)) ↔ Gives (F.varRepr W v) s y
  pyGet : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) v a s y, ((a.length ≤ 1 → GetAt W v a[0]? s y fun r s => Opt r (y = (.error (.out (W.H.setObject "LookupError" v s).1), (W.H.setObject "LookupError" v s).2)) fun x => y = (.ok x, s)) ∧
    (1 < a.length → y = (.error (.new "TypeError" s!"get expected at most 1 argument, got {a.length}"), s))) ↔ Gives (F.pyGet W v a) s y
  pySet : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) v x s y, SetTokAt W v x s y ↔ Gives (F.pySet W v x) s y
  /-- The method checks the type of the token itself, with another text. -/
  pyReset : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) v t s y, ((W.isTok t s = false → ReprError W t "TypeError" "expected an instance of Token, got " "" s y) ∧ (W.isTok t s = true → ResetAt W v t s y fun s => y = (.ok W.H.none, s))) ↔ Gives (F.pyReset W v t) s y
  tokNew : ∀ {O E S : Type} (W : World O E S) t a kw s y, y = (.error (.new "RuntimeError" "Tokens can only be created by ContextVars"), s) ↔ Gives (F.tokNew W t a kw) s y
  tokRepr : ∀ {O E S : Type} (W : World O E S) t s y, (Ask (W.repr (W.tok t s).var s) y fun r s' => ((W.tok t s).used = true → y = (.ok s!"<Token used var={r} at {ptrText (W.addr t)}>", s')) ∧ ((W.tok t s).used = false → y = (.ok s!"<Token var={r} at {ptrText (W.addr t)}>", s'))) ↔ Gives (F.tokRepr W t) s y
  tokVar : ∀ {O E S : Type} (W : World O E S) t s y, y = (.ok (W.tok t s).var, s) ↔ Gives (F.tokVar W t) s y
  tokOld : ∀ {O E S : Type} (W : World O E S) t s y, Opt (W.tok t s).old (y = (.ok W.missing, s)) (fun x => y = (.ok x, s)) ↔ Gives (F.tokOld W t) s y
  tokEnter : ∀ {O E S : Type} (W : World O E S) t s y, y = (.ok t, s) ↔ Gives (F.tokEnter W t) s y
  /-- It looks at none of its three arguments, and its answer None lets an exception go on. -/
  tokExit : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) t a b c s y, ResetAt W (W.tok t s).var t s y (fun s => y = (.ok W.H.none, s)) ↔ Gives (F.tokExit W t a b c) s y
  newTok : ∀ {O E S : Type} (W : World O E S) c v old s y, y = (.ok (W.newTok ⟨c, v, old, false⟩ s).1, (W.newTok ⟨c, v, old, false⟩ s).2) ↔ Gives (F.newTok W c v old) s y
  missingRepr : ∀ {O E S : Type} (W : World O E S) o s y, y = (.ok "<Token.MISSING>", s) ↔ Gives (F.missingRepr W o) s y
  getMissing : ∀ {O E S : Type} (W : World O E S) s y, y = (.ok W.missing, s) ↔ Gives (F.getMissing W) s y
  init : ∀ {O E S : Type} (W : World O E S) s y, Try (W.setItem W.tokenDict "MISSING" W.missing s) (fun _ s => y = (.ok (some "can't init context types"), s)) (fun _ s => y = (.ok none, s)) ↔ Gives (F.init W) s y
end PyLean.CoreLibs.Cvar

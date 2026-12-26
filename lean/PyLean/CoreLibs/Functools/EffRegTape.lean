import PyLean.CoreLibs.Functools.EffTape
import PyLean.CoreLibs.Functools.EffFindProps

/-!
A concrete world for `register` and `dispatch` of `singledispatch` (`EffRegister.lean`), whose user code can call `register`
and `dispatch` of the same function, and the refutation that a registration made during a `dispatch` counts for the next one.

An object is a number: `0` is `object`, `1` to `19` are classes, `50 + k` a union, `60` is `list[int]`, `70 + k` an object
that may be annotated, `80` a forward reference, `85` and `86` the strings `x` and `return`, `90` to `93` objects that are no
class, `99` `None`, from `100` on implementations. `1000 * j + o` is an attribute of `o`, or what comes of it.
-/

namespace PyLean.CoreLibs.Functools.Eff.Tape

open PyLean PyLean.CoreLibs.Functools PyLean.CoreLibs.Functools.Eff

/-- A world where every operation is missing. -/
def blank (σ : Type) : EWorld σ where
  getattr _ _ := raise .modelFuel
  setattr _ _ _ := raise .modelFuel
  call _ _ _ := raise .modelFuel
  isinst _ _ := raise .modelFuel
  truth _ := raise .modelFuel
  cmp _ _ _ := raise .modelFuel
  repr _ := raise .modelFuel
  format _ := raise .modelFuel
  setitem _ _ _ := raise .modelFuel
  item _ _ := raise .modelFuel
  binop _ _ _ := raise .modelFuel
  sliceFrom _ _ := raise .modelFuel
  mergeDicts _ _ := raise .modelFuel
  len _ := raise .modelFuel
  iter _ := raise .modelFuel
  next _ := raise .modelFuel
  unpack2 _ := raise .modelFuel
  unpack4 _ := raise .modelFuel
  issub _ _ := raise .modelFuel
  callable _ _ := false
  typeOf _ _ := 0
  new m s := (match m with | .registerWith c => 20000 + c | _ => 0, s)
  isAttr := tape.isAttr
  isType := tape.isType
  none := 99
  int := tape.int
  str := tape.str
  bool := tape.bool
  glob := tape.glob
  objectAttr := tape.objectAttr
  names := tape.names
  intOf := tape.intOf
  attr_named := tape.attr_named
  type_type := tape.type_type
  assigned_names := tape.assigned_names
  updated_names := tape.updated_names
  int_of := tape.int_of

def noAttr {α σ : Type} (m : String) : EM σ α := raise (.named "AttributeError" m)

/-! ### The world of the difftest -/

structure DS where
  vars : SDVars
  tok : Nat
  /-- For each operation its outcome and the hook that runs first. -/
  tape : List (Nat × Nat)
  log : List String

inductive Hook where
  | register (cls func : Ref)
  | dispatch (cls : Ref)
  | bump

/-- An object that is taken as an annotated function. -/
structure Annotated where
  /-- `missing`, `none`, `raise` or `ok`. -/
  annotate : String
  /-- `none` when `get_type_hints` raises. -/
  hints : Option (List (Ref × Ref))

/-- The tables of a case. -/
structure Table where
  bases : List (List Nat)
  mro : List (List Nat)
  subs : List (List Nat)
  unions : List (List Nat)
  funcs : List Annotated
  hooks : List Hook

def isClass (o : Ref) : Bool := decide (o < 20)

/-- An operation that runs user code: it writes a line, runs its hook, and has the next outcome. -/
def scripted (run : Nat → EM DS Unit) (line : String) (outs : List String) : EM DS String := do
  let (o, h) ← (fun t => (.ok (t.tape.headD (0, 0)), { t with tape := t.tape.drop 1, log := line :: t.log }) : EM DS (Nat × Nat))
  run h
  match outs.getD (o % outs.length) "" with
  | "!A" => noAttr "a"
  | "!V" => raise (.valueError "v")
  | "!K" => raise (.keyError "'k'")
  | "!S" => raise .stopIteration
  | x => pure x

/-- `type(o).__name__` for the objects that are no class. -/
def oddName : Ref → String
  | 90 => "int" | 91 => "set" | 92 => "Obj" | 93 => "KeyObj" | _ => "Obj"

def sdGetattr (T : Table) (run : Nat → EM DS Unit) (o : Ref) (a : String) : EM DS Ref := do
  if isClass o then
    if a = "__abstractmethods__" then
      if o = 0 then noAttr "a" else
      let _ ← scripted run s!"abc {o}" ["!A", "ok", "ok", "!A", "ok", "!V"]
      pure 0
    else if a = "__mro__" then
      if o ≠ 0 then let _ ← scripted run s!"mro {o}" ["ok", "ok", "ok", "ok", "ok", "ok", "ok", "!V", "!A"]
      pure (1000 + o)
    else if a = "__bases__" then
      if o ≠ 0 then let _ ← scripted run s!"bases {o}" ["ok", "ok", "ok", "ok", "ok", "ok", "ok", "!V"]
      pure (2000 + o)
    else if a = "__subclasses__" then pure (3000 + o)
    else noAttr s!"type object 'C{o}' has no attribute '{a}'"
  else if a = "__args__" ∧ 50 ≤ o ∧ o < 60 then pure (5000 + o)
  else if a = "items" ∧ 6000 ≤ o then pure (o + 1000)
  else if a = "__annotate__" ∧ 70 ≤ o ∧ o < 80 then
    match (T.funcs[o - 70]?).map Annotated.annotate with
    | some "none" => pure 99
    | some "ok" => pure 98
    | some "raise" => raise (.valueError "v")
    | _ => noAttr "a"
  else noAttr s!"'{oddName o}' object has no attribute '{a}'"

/-- What `o.__class__` is for a class `o`: a metaclass can say anything. -/
def classOf (run : Nat → EM DS Unit) (o : Ref) : EM DS String :=
  tryE (scripted run s!"class {o}" ["M", "M", "M", "M", "M", "GA", "UN", "!V", "!A", "!S"]) tape.isAttr (pure "")

def sdRepr (run : Nat → EM DS Unit) (o : Ref) : EM DS String := do
  if o = 0 then pure "<class 'object'>"
  else if isClass o then
    let _ ← scripted run s!"repr {o}" ["ok", "ok", "ok", "!V"]
    pure s!"<C{o}>"
  else if o = 85 then pure "'x'" else if o = 86 then pure "'return'" else pure s!"<r{o}>"

def sdWorld (T : Table) (run : Nat → EM DS Unit) : SWorld DS where
  toEWorld := { blank DS with
    getattr := sdGetattr T run
    isinst := fun o K => match K with
      | .cls => pure (isClass o)
      | .unionType => if isClass o ∧ o ≠ 0 then do pure (decide ((← classOf run o) = "UN"))
          else pure (decide (50 ≤ o ∧ o < 60))
      | .genericAlias => if isClass o ∧ o ≠ 0 then do pure (decide ((← classOf run o) = "GA")) else pure false
      | .forwardRef => pure (decide (o = 80))
      | _ => pure false
    call := fun f args _ =>
      if f = tape.glob "get_type_hints" then
        let fn := args.headD 0
        match (T.funcs[fn - 70]?).bind Annotated.hints with
        | none => raise (.valueError "h")
        | some _ => pure (6000 + fn)
      else if 7000 ≤ f then pure (f + 1000)
      else do
        let _ ← scripted run s!"subs {f - 3000}" ["ok", "ok", "ok", "ok", "!V"]
        pure (f + 1000)
    iter := fun o => pure (o + 1000)
    next := fun o => pure (match (T.funcs[o - 9070]?).bind Annotated.hints with
      | some (_ :: _) => some (o + 1000)
      | _ => none)
    unpack2 := fun o => pure (match (T.funcs[o - 10070]?).bind Annotated.hints with
      | some (p :: _) => p
      | _ => (0, 0))
    repr := sdRepr run
    format := sdRepr run }
  issubclass a b :=
    if b = 0 then pure true else do
      pure (decide ((← scripted run s!"sub {a} {b}" ["F", "T", "T", "F", "T", "F", "!V", "!K", "!S"]) = "T"))
  seq o := pure (match o / 1000 with
    | 1 => T.mro.getD (o - 1000) []
    | 2 => T.bases.getD (o - 2000) []
    | 4 => T.subs.getD (o - 4000) []
    | _ => T.unions.getD (o - 5050) [])
  weakKey o :=
    if o = 90 then raise (.typeError "cannot create weak reference to 'int' object")
    else if o = 91 then
      raise (.typeError "cannot use 'weakref.ReferenceType' as a dict key (unhashable type: 'set')")
    else if o = 93 then raise (.keyError "'k'")
    else pure ()
  abcToken s := s.tok
  vars s := s.vars
  setVars v s := { s with vars := v }
  isKey e := decide (e.className = "KeyError")
  vars_set _ _ := rfl
  key_key _ := by simp [PyExc.className]

def sdFuel : Nat := 40

def runHook (T : Table) (W : SWorld DS) (h : Nat) : EM DS Unit :=
  if h = 0 then pure () else
  match T.hooks[h - 1]? with
  | none => pure ()
  | some (.register c f) => do let _ ← registerE W c f; pure ()
  | some (.dispatch c) => do let _ ← dispatchE W sdFuel c; pure ()
  | some .bump => fun s => (.ok (), { s with tok := s.tok + 1 })

/-- User code of the world `n + 1` runs in the world `n`; hooks nest `n` deep. -/
def sdDeep (T : Table) : Nat → SWorld DS
  | 0 => sdWorld T (fun _ => pure ())
  | n + 1 => sdWorld T (runHook T (sdDeep T n))

/-! ### A registration during a `dispatch` -/

/-- The dispatch cache only saves work: after `dispatch(cls)`, the next `dispatch(cls)` gives what it would give with an empty
cache, in every world whose `issubclass` answers are a fixed relation. In particular an implementation registered by then,
`register` being what empties the cache, is found when it is the best one. False: user code that runs in `_find_impl`, such as a
`__subclasshook__` that registers the class it is asked about, can call `register`; that empties the cache, and then
`dispatch_cache[cls] = impl`, Lib/functools.py:934, stores the implementation found without it. -/
def DispatchCacheTransparent : Prop :=
  ∀ (σ : Type) (W : SWorld σ) (n : Nat) (cls i : Ref) (rel : Ref → Ref → Bool) (s s' : σ),
    (∀ a b s, ∃ s1, W.issubclass a b s = (.ok (rel a b), s1)) →
    dispatchE W n cls s = (.ok i, s') →
    (dispatchE W n cls s').1 = (dispatchE W n cls (W.setVars { W.vars s' with cache := [] } s')).1

/-- `object` 0, an ABC 1, its subclass 2, and 3, a class that is a virtual subclass of both. -/
def lazyRel (a b : Ref) : Bool := decide (a = b ∨ b = 0 ∨ (a = 2 ∧ b = 1) ∨ (a = 3 ∧ (b = 1 ∨ b = 2)))

def lazyMro : Ref → List Ref
  | 0 => [0] | 2 => [2, 1, 0] | c => [c, 0]

/-- The classes, with `sub` for `issubclass`. -/
def lazyWorld (sub : Ref → Ref → EM SDVars Bool) : SWorld SDVars where
  toEWorld := { blank SDVars with
    getattr := fun o a =>
      if a = "__mro__" ∧ o < 4 then pure (1000 + o) else if a = "__bases__" then pure (2000 + o)
      else if a = "__subclasses__" then pure (3000 + o)
      else if a = "__abstractmethods__" ∧ (o = 1 ∨ o = 2) then pure 98
      else noAttr "a"
    isinst := fun o K => pure (decide (K = .cls ∧ o < 4))
    call := fun f _ _ => pure (f + 1000)
    repr := fun _ => pure "r"
    format := fun _ => pure "f" }
  issubclass := sub
  seq o := pure (match o / 1000 with
    | 1 => lazyMro (o - 1000)
    | 2 => (lazyMro (o - 2000)).drop 1 |>.take 1
    | _ => if o = 4001 then [2] else [])
  weakKey o := if o < 4 then pure () else raise (.typeError "w")
  abcToken _ := 0
  vars s := s
  setVars v _ := v
  isKey e := decide (e.className = "KeyError")
  vars_set _ _ := rfl
  key_key _ := by simp [PyExc.className]

/-- `issubclass(3, 2)` runs the `__subclasshook__` of 2, which registers the implementation 102 for 2. -/
def lazyW : SWorld SDVars := lazyWorld fun a b => do
  if a = 3 ∧ b = 2 then let _ ← registerE (lazyWorld fun a b => pure (lazyRel a b)) 2 102
  pure (lazyRel a b)

/-- `object` and 1 are registered. -/
def lazyVars : SDVars := ⟨[(0, 100), (1, 101)], [], some 0⟩

theorem lazy_sub (a b : Ref) (s : SDVars) : ∃ s1, lazyW.issubclass a b s = (.ok (lazyRel a b), s1) := by
  by_cases h : a = 3 ∧ b = 2
  · obtain ⟨rfl, rfl⟩ := h
    have : ∀ v : SDVars, ∃ v', registerE (lazyWorld fun a b => pure (lazyRel a b)) 2 102 v = (.ok 102, v') := by
      intro v
      rcases v with ⟨r, c, _ | t⟩
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    obtain ⟨v', h⟩ := this s
    refine ⟨v', ?_⟩
    show ((do let _ ← registerE (lazyWorld fun a b => pure (lazyRel a b)) 2 102; pure (lazyRel 3 2)) : EM SDVars Bool) s = _
    rw [bind_run, h]; rfl
  · refine ⟨s, ?_⟩
    show ((do if a = 3 ∧ b = 2 then let _ ← registerE (lazyWorld fun a b => pure (lazyRel a b)) 2 102
              pure (lazyRel a b)) : EM SDVars Bool) s = _
    simp only [if_neg h]; rfl

theorem lazy_first : dispatchE lazyW 5 3 lazyVars = (.ok 101, ⟨[(0, 100), (1, 101), (2, 102)], [(3, 101)], some 0⟩) := by
  decide +kernel

theorem lazy_fresh : (dispatchE lazyW 5 3 ⟨[(0, 100), (1, 101), (2, 102)], [], some 0⟩).1 = .ok 102 := by
  decide +kernel

theorem dispatchCacheTransparent_refuted : ¬DispatchCacheTransparent := by
  intro h
  have h1 := h SDVars lazyW 5 3 101 lazyRel lazyVars _ lazy_sub lazy_first
  have h2 := h1.trans lazy_fresh
  exact absurd h2 (by decide +kernel)

end PyLean.CoreLibs.Functools.Eff.Tape

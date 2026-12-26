import PyLean.CoreLibs.Operator.AbcObjTape

/-!
Wrong functions that the statements of `AbcObjSpec.lean` reject, at least three for each row of Lib/abc.py, most of them
ones that an earlier statement let through. The uniqueness theorems show that nothing but the mirror satisfies a statement,
so running the two in the world of `AbcObjTape.lean` is enough.
-/

namespace PyLean.CoreLibs.Operator.AbcObj.Tape

open PyLean PyLean.CoreLibs.Functools.Eff
open PyLean.CoreLibs.Functools.Eff.Tape (label)

abbrev O (s : String) : Ref := label s

/-- A state with this tape, `I0` with these sets, and the counter 1. -/
def t0 (tape : List String) (d : Data := { version := 1 }) (list : List String := []) (parent : List (String × String) := [])
    (flags : List (Ref × Nat) := []) (tp : List (String × String) := []) : St TS :=
  ({ tape := tape.map fun x => (x, []), list := list, parent := parent, tp := tp },
   { data := [(O "I0", d)], counter := 1, flags := flags })

section
variable {σ : Type}

theorem wrongNew :
    -- the keywords dropped; the class not given to `_abc_init`; an exception of `_abc_init` swallowed; what `_abc_init`
    -- returns returned
    ¬NewIs (fun {_} W A m n b ns _ => metaNew W A m n b ns []) ∧
    ¬NewIs (fun {_} W _ m n b ns kw => W.superNew m n b ns kw) ∧
    ¬NewIs (fun {_} W A m n b ns kw => do
      let cls ← W.superNew m n b ns kw
      let _ ← tryE (A.init cls) (fun _ => true) (pure cls)
      pure cls) ∧
    ¬NewIs (fun {_} W A m n b ns kw => do
      let cls ← W.superNew m n b ns kw
      A.init cls) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (new_unique h tape (cFns tape 9) (O "meta") (O "s:N") (O "o1") (O "o2") [("a", O "o3")] (t0 ["o1", "!V"])) (by decide +kernel)
  · exact absurd (new_unique h tape (cFns tape 9) (O "meta") (O "s:N") (O "o1") (O "o2") [] (t0 ["o1", "!V"])) (by decide +kernel)
  · exact absurd (new_unique h tape (cFns tape 9) (O "meta") (O "s:N") (O "o1") (O "o2") [] (t0 ["o1", "!V"])) (by decide +kernel)
  · exact absurd (new_unique h tape (cFns tape 9) (O "meta") (O "s:N") (O "o1") (O "o2") []
      (t0 ["K1", "w", "seq:", "tuple:", "ok", "ok"])) (by decide +kernel)

/-- The tape of a class with one abstract item and a base that lists `b`. -/
def scan : List String := ["w", "seq:pair:s:a,o1", "True", "tuple:K0", "o2", "o3", "s:b", "o1", "True", "stop", "ok", "ok"]

theorem wrongInit :
    -- the negative cache trusted from the start; the bases not looked at; both flags let through; an exception of a test in
    -- the bases swallowed; `__abc_tpflags__` not taken
    ¬InitIs (fun {_} W n c => do
      computeAbstract W n c
      let data ← look fun s => (W.newData s).1
      change fun s => ((W.newData s).2.1, (W.newData s).2.2.upd data {})
      W.setattr c (W.str "_abc_impl") data
      ifType W c (takeTpflags W c)
      pure W.none) ∧
    ¬InitIs (fun {_} W _ c => do
      let abstracts ← W.newSet true
      let ns ← W.getattr c (W.str "__dict__")
      let items ← W.mappingItems ns
      ownLoop W abstracts items
      W.setattr c (W.str "__abstractmethods__") abstracts
      let data ← newAbcData W
      W.setattr c (W.str "_abc_impl") data
      ifType W c (takeTpflags W c)
      pure W.none) ∧
    ¬InitIs (fun {_} W n c => tryE (cInit W n c) (fun e => e = tpflagsBoth) (pure W.none)) ∧
    ¬InitIs (fun {_} W n c => tryE (cInit W n c) (fun e => e = .valueError "v") (pure W.none)) ∧
    ¬InitIs (fun {_} W n c => do
      computeAbstract W n c
      let data ← newAbcData W
      W.setattr c (W.str "_abc_impl") data
      pure W.none) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (init_unique h tape 9 (O "K1") (t0 scan)) (by decide +kernel)
  · exact absurd (init_unique h tape 9 (O "K1") (t0 scan)) (by decide +kernel)
  · exact absurd (init_unique h tape 9 (O "K1") (t0 scan (tp := [("K1", "n:96")]))) (by decide +kernel)
  · exact absurd (init_unique h tape 9 (O "K1") (t0 (scan.take 8 ++ ["!V"]))) (by decide +kernel)
  · exact absurd (init_unique h tape 9 (O "K1") (t0 scan (tp := [("K1", "n:32")]))) (by decide +kernel)

/-- `_abc_register` after the two questions. -/
def record (W : AWorld σ) (n : Nat) (self c : Ref) (k : AM σ Unit) : AM σ Ref := do
  let impl ← getImpl W self
  addToWeakSet W impl .registry c
  k
  copyFlags W n self c
  pure c

theorem wrongRegister :
    -- the cycle tested first; no test for a cycle; the counter not moved; the flags not copied; an exception of the first
    -- question taken for a no; `self` returned
    ¬RegisterIs (fun {_} W n self c => do
      let t ← look fun s => W.isType c s
      if t = false then raise (.typeError "Can only register classes") else do
        if ← W.issub self c then raise cycleErr else do
          if ← W.issub c self then pure c else record W n self c bumpCounter) ∧
    ¬RegisterIs (fun {_} W n self c => do
      let t ← look fun s => W.isType c s
      if t = false then raise (.typeError "Can only register classes") else do
        if ← W.issub c self then pure c else record W n self c bumpCounter) ∧
    ¬RegisterIs (fun {_} W n self c => do
      if ← W.issub c self then pure c else do
        if ← W.issub self c then raise cycleErr else record W n self c (pure ())) ∧
    ¬RegisterIs (fun {_} W _ self c => do
      if ← W.issub c self then pure c else do
        if ← W.issub self c then raise cycleErr else do
          let impl ← getImpl W self
          addToWeakSet W impl .registry c
          bumpCounter
          pure c) ∧
    ¬RegisterIs (fun {_} W n self c => do
      if ← tryE (W.issub c self) (fun _ => true) (pure false) then pure c else do
        if ← W.issub self c then raise cycleErr else record W n self c bumpCounter) ∧
    ¬RegisterIs (fun {_} W n self c => do
      let _ ← abcRegister W n self c
      pure self) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (register_unique h tape 9 (O "K1") (O "K2") (t0 ["True", "True"])) (by decide +kernel)
  · exact absurd (register_unique h tape 9 (O "K1") (O "K2") (t0 ["False", "True"])) (by decide +kernel)
  · exact absurd (register_unique h tape 9 (O "K1") (O "K2") (t0 ["False", "False", "I0"])) (by decide +kernel)
  · exact absurd (register_unique h tape 9 (O "K1") (O "K2") (t0 ["False", "False", "I0"] (flags := [(O "K1", 32)]))) (by decide +kernel)
  · exact absurd (register_unique h tape 9 (O "K1") (O "K2") (t0 ["!V", "False", "I0"])) (by decide +kernel)
  · exact absurd (register_unique h tape 9 (O "K1") (O "K2") (t0 ["True"])) (by decide +kernel)

theorem wrongInstancecheck :
    -- an exception of the first check swallowed and the type checked; the truth of the first answer returned; only
    -- `__class__` checked; an old negative cache believed
    ¬InstancecheckIs (fun {_} W self x => tryE (abcInstancecheck W self x) (fun e => e = .valueError "v") (do
      let t ← look fun s => W.typeOf x s
      callMethod W self "__subclasscheck__" [t])) ∧
    ¬InstancecheckIs (fun {_} W self x => do
      let r ← abcInstancecheck W self x
      let b ← W.truth r
      pure (W.bool b)) ∧
    ¬InstancecheckIs (fun {_} W self x => do
      let impl ← getImpl W self
      let c ← W.getattr x (W.str "__class__")
      if ← inWeakSet W impl .cache c then pure (W.bool true) else callMethod W self "__subclasscheck__" [c]) ∧
    ¬InstancecheckIs (fun {_} W self x => do
      let impl ← getImpl W self
      let c ← W.getattr x (W.str "__class__")
      if ← inWeakSet W impl .cache c then pure (W.bool true) else do
        if ← inWeakSet W impl .negative c then pure (W.bool false) else callMethod W self "__subclasscheck__" [c]) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (instancecheck_unique h tape (O "K1") (O "x2") (t0 ["I0", "K3", "o1", "!V", "o1", "True"])) (by decide +kernel)
  · exact absurd (instancecheck_unique h tape (O "K1") (O "x2") (t0 ["I0", "K3", "o1", "o2", "True", "True"])) (by decide +kernel)
  · exact absurd (instancecheck_unique h tape (O "K1") (O "x2") (t0 ["I0", "K3", "o1", "False", "o1", "True"])) (by decide +kernel)
  · exact absurd (instancecheck_unique h tape (O "K1") (O "x2")
      (t0 ["I0", "K2", "o1", "True"] { negative := some [O "K2"], version := 0 })) (by decide +kernel)

/-- `abcSubclasscheck` with other steps after the hook; `NotImplemented` is the only answer of the hook that goes on. -/
def subWith (W : AWorld σ) (self c : Ref) (rest : Ref → AM σ Bool) : AM σ Bool := do
  let impl ← getImpl W self
  if ← inWeakSet W impl .cache c then pure true else do
    let stale ← look fun s => decide ((s.2.dataOf impl).version < s.2.counter)
    if stale then change fun s => refresh s impl s.2.counter else pure ()
    if ← inWeakSet W impl .negative c then pure false else do
      let _ ← callMethod W self "__subclasshook__" [c]
      rest impl

/-- Steps 5 and 6 with a chosen way through the registry and the subclasses. -/
def steps (W : AWorld σ) (self c : Ref) (reg : Ref → AM σ Bool) (subs : Ref → Ref → AM σ Bool) (impl : Ref) : AM σ Bool := do
  if ← reg impl then pure true else do
    let l ← callMethod W self "__subclasses__" []
    if ← subs impl l then pure true else do
      addToWeakSet W impl .negative c
      pure false

def cand (n : Nat) (reg : {σ : Type} → AWorld σ → Ref → Ref → AM σ Bool) (k : Nat) :
    {σ : Type} → AWorld σ → Nat → Ref → Ref → AM σ Bool := fun {_} W _ self c =>
  subWith W self c (steps W self c (reg W c) fun impl l => if k = 0 then subclassesLoop W impl c l n 0 else do
    match ← look fun s => W.listItem l 0 s with
    | none => pure false
    | some x => W.issub c x)

theorem wrongSubclasscheck :
    -- only the first registered class asked; only the first subclass asked; a class in the registry put in the cache; an
    -- exception of a registered class taken for a no; `None` of the hook taken for `NotImplemented`; the old negative cache
    -- not emptied; always false
    ¬SubclasscheckIs (cand 9 (fun W c impl => do
      let l ← look fun s => W.order (s.2.members impl .registry) s
      registryLoop W impl c (l.take 1)) 0) ∧
    ¬SubclasscheckIs (cand 9 (fun W c impl => checkRegistry W impl c) 1) ∧
    ¬SubclasscheckIs (cand 9 (fun W c impl => do
      if ← checkRegistry W impl c then do
        addToWeakSet W impl .cache c
        pure true
      else pure false) 0) ∧
    ¬SubclasscheckIs (cand 9 (fun W c impl => tryE (checkRegistry W impl c) (fun _ => true) (pure false)) 0) ∧
    ¬SubclasscheckIs (cand 9 (fun W c impl => checkRegistry W impl c) 0) ∧
    ¬SubclasscheckIs (fun {_} W n self c => do
      let impl ← getImpl W self
      if ← inWeakSet W impl .cache c then pure true else do
        if ← inWeakSet W impl .negative c then pure false else afterCaches W n impl self c) ∧
    ¬SubclasscheckIs (fun {_} _ _ _ _ => pure false) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (subclasscheck_unique h tape 9 (O "K0") (O "K1") (t0 ["I0", "o1", "NotImplemented", "False", "True"]
      { registry := some [O "K2", O "K3"], version := 1 })) (by decide +kernel)
  · exact absurd (subclasscheck_unique h tape 9 (O "K0") (O "K1") (t0 ["I0", "o1", "NotImplemented", "o1", "L0", "False", "True"]
      { version := 1 } ["K2", "K3"])) (by decide +kernel)
  · exact absurd (subclasscheck_unique h tape 9 (O "K0") (O "K1") (t0 ["I0", "o1", "NotImplemented"]
      { registry := some [O "K1"], version := 1 })) (by decide +kernel)
  · exact absurd (subclasscheck_unique h tape 9 (O "K0") (O "K1") (t0 ["I0", "o1", "NotImplemented", "!V", "o1", "L0"]
      { registry := some [O "K2"], version := 1 })) (by decide +kernel)
  · exact absurd (subclasscheck_unique h tape 9 (O "K0") (O "K1") (t0 ["I0", "o1", "None", "o1", "L0"])) (by decide +kernel)
  · exact absurd (subclasscheck_unique h tape 9 (O "K0") (O "K1") (t0 ["I0", "o1", "True"]
      { negative := some [O "K1"], version := 0 })) (by decide +kernel)
  · exact absurd (subclasscheck_unique h tape 9 (O "K0") (O "K1") (t0 ["I0", "o1", "True"])) (by decide +kernel)

/-- A tape for `_dump_registry` with an outcome for each step. -/
def dumpTape : List String := ["s:m", "s:q", "None", "None", "I0", "None", "None", "None", "None"]

theorem wrongDump :
    -- `file` not given to `print`; the caches the other way round; the counter read before the first line; an
    -- exception of `print` swallowed
    ¬DumpIs (fun {_} W A cls _ => dumpRegistry W A cls W.none) ∧
    ¬DumpIs (fun {_} W A cls file => dumpRegistry { W with unpack4 := fun d => do
      let d ← W.unpack4 d
      pure (d.1, d.2.2.1, d.2.1, d.2.2.2) } A cls file) ∧
    ¬DumpIs (fun {_} W A cls file => do
      let t ← A.cacheToken
      dumpRegistry W { A with cacheToken := pure t } cls file) ∧
    ¬DumpIs (fun {_} W A cls file => tryE (dumpRegistry W A cls file) (fun e => e = .valueError "v") (pure W.none)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (dump_unique h tape (cFns tape 9) (O "K0") (O "o1") (t0 dumpTape)) (by decide +kernel)
  · exact absurd (dump_unique h tape (cFns tape 9) (O "K0") (O "o1") (t0 dumpTape { cache := some [O "K1"], version := 1 })) (by decide +kernel)
  · exact absurd (dump_unique h tape { cFns tape 9 with cacheToken := ref (step "token") } (O "K0") (O "o1") (t0 ["s:m", "!A"])) (by decide +kernel)
  · exact absurd (dump_unique h tape (cFns tape 9) (O "K0") (O "o1") (t0 ["s:m", "s:q", "!V"])) (by decide +kernel)

theorem wrongGetDump :
    -- the caches the other way round; an empty dump; the counter instead of the version
    ¬GetDumpIs (fun {_} W self => do
      let impl ← getImpl W self
      fun s => W.newDump (s.2.members impl .registry) (s.2.members impl .negative) (s.2.members impl .cache) (s.2.dataOf impl).version s) ∧
    ¬GetDumpIs (fun {_} W _ => W.newDump [] [] [] 0) ∧
    ¬GetDumpIs (fun {_} W self => do
      let impl ← getImpl W self
      fun s => W.newDump (s.2.members impl .registry) (s.2.members impl .cache) (s.2.members impl .negative) s.2.counter s) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (getDump_unique h tape (O "K0") (t0 ["I0"] { cache := some [O "K1"], version := 1 })) (by decide +kernel)
  · exact absurd (getDump_unique h tape (O "K0") (t0 ["I0"])) (by decide +kernel)
  · exact absurd (getDump_unique h tape (O "K0") (t0 ["I0"] {})) (by decide +kernel)

/-- `update_abstractmethods` of a class with a base that lists `a`, and an item `b` of its own. -/
def updTape : List String := ["o1", "o2", "o3", "K1", "o2", "o4", "s:a", "o1", "True", "stop", "stop", "o2", "o3", "o1", "o4",
  "pair:s:b,o2", "True", "stop", "ok"]

theorem wrongUpdate :
    -- an `AttributeError` goes out, also for a class that is no ABC; the new set returned; the class's own items not looked at; an exception
    -- of a test swallowed and a part of the names stored; the store left out
    ¬UpdateIs (fun {_} W n cls => updateAbstractmethods { W with isAttrErr := fun _ => false } n cls) ∧
    ¬UpdateIs (fun {_} W n cls => do
      let _ ← updateAbstractmethods W n cls
      pure W.none) ∧
    ¬UpdateIs (fun {_} W n cls => updateAbstractmethods { W with unpack2 := fun i => do
      let p ← W.unpack2 i
      pure (p.1, W.none) } n cls) ∧
    ¬UpdateIs (fun {_} W n cls => updateAbstractmethods { W with truth := fun o => tryE (W.truth o) (fun _ => true) (pure false) } n cls) ∧
    ¬UpdateIs (fun {_} W n cls => updateAbstractmethods { W with setattr := fun _ _ _ => pure () } n cls) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (update_unique h tape 9 (O "K0") (t0 ["!A"])) (by decide +kernel)
  · exact absurd (update_unique h tape 9 (O "K0") (t0 ["!A"])) (by decide +kernel)
  · exact absurd (update_unique h tape 9 (O "K0") (t0 updTape)) (by decide +kernel)
  · exact absurd (update_unique h tape 9 (O "K0") (t0 (updTape.take 8 ++ ["o3", "!V"]))) (by decide +kernel)
  · exact absurd (update_unique h tape 9 (O "K0") (t0 updTape)) (by decide +kernel)

end

end PyLean.CoreLibs.Operator.AbcObj.Tape

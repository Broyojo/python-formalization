import PyLean.CoreLibs.Fnc.Func

/-! Functions that a person could write in the place of those of Fnc/Func.lean, and that the laws refuse -/

namespace PyLean.CoreLibs.Fnc.Fn

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Mobj

/-- The fields of the function 1 and of the new one 7, the watchers, and a log -/
structure FSt where
  one : FFields Nat
  seven : FFields Nat
  watchers : List (Option Nat)
  active : Nat
  log : List (String × List Nat)
  deriving DecidableEq
def recF (f : String) (l : List Nat) (r : Except Nat α) : Op Nat FSt α := fun s => (if 90 ∈ l then .error 5 else r, { s with log := s.log ++ [(f, l)] })
/-- 0 is None; 10 to 19 are str, 20 to 29 tuples, 30 to 39 cells, 40 to 49 dicts, 50 to 59 code objects, 60 to 69 can be called; 91 as a watcher raises, and 90 anywhere. -/
def smallF : FnEnv Nat Nat FSt where
  none := 0
  one := 6
  emptyTuple := 20
  standard := 69
  file := "f.c"
  isFunction := fun x => x = 1 ∨ x = 7
  isStr := fun x => 10 ≤ x ∧ x < 20
  isTuple := fun x => 20 ≤ x ∧ x < 30
  isTupleExact := fun x => 20 ≤ x ∧ x < 29
  isDict := fun x => 40 ≤ x ∧ x < 50
  isCode := fun x => 50 ≤ x ∧ x < 60
  isCell := fun x => 30 ≤ x ∧ x < 40
  callable := fun x => 60 ≤ x ∧ x < 70
  items := fun x => if x = 21 then [30] else if x = 22 then [30, 31] else if x = 23 then [30, 5] else if x = 24 then [11, 40, 12, 41] else []
  dictLen := fun d _ => if d = 40 then 0 else 1
  strText := fun x => s!"s{x}"
  typeName := fun x _ => s!"T{x}"
  fullName := fun x _ => s!"m.T{x}"
  address := fun x => s!"0x{x}"
  nfree := fun c => if c = 51 then 1 else if c = 55 then 2 else 0
  flags := fun c => if c = 52 then 0x20 else if c = 53 ∨ c = 54 then 0x4000000 else 0
  codeName := fun _ => 11
  codeQualname := fun _ => 12
  firstConst := fun c => if c = 54 then some 5 else some 13
  fields := fun f s => if f = 7 then s.seven else s.one
  put := fun f F s => if f = 7 then { s with seven := F } else { s with one := F }
  alloc := fun F s => (7, { s with seven := F, log := s.log ++ [("alloc", [])] })
  newDict := fun s => (48, { s with log := s.log ++ [("dict", [])] })
  watcher := fun i s => (s.watchers[i]?).join
  setWatcher := fun i w s => { s with watchers := s.watchers.set i w }
  active := fun s => s.active
  setActive := fun a s => { s with active := a }
  watch := fun cb ev f d => recF "watch" ([cb, ev.number, f] ++ d.toList) (if cb = 91 then .error 7 else .ok ())
  unraisable := fun e t s => { s with log := s.log ++ [(t, [e])] }
  audit := fun e o n v => recF (e ++ " " ++ n.getD "") (o :: v.toList) (.ok ())
  warn := fun c _ => recF c [] (.ok ())
  call := fun f l => recF "call" (f :: l) (.ok (if f = 60 then 45 else 5))
  repr := fun x => recF "repr" [x] (.ok s!"r{x}")
  dictSet := fun d k v => recF "set" [d, k, v] (.ok ())
  moduleName := fun g => recF "module" [g] (.ok (some 14))
  loadBuiltins := fun g => recF "builtins" [g] (.ok 42)
  codeStateless := fun c g b => recF "code" [c, g, b] (.error 8)
theorem smallF_sound : Sound smallF := ⟨fun f F s => by simp only [smallF]; by_cases h : f = 7 <;> simp [h], fun _ => rfl⟩
def f0 : FFields Nat := ⟨40, 42, 50, 16, 17, 69, none, none, none, some 13, some 14, none, none, none⟩
def g0 : FSt := ⟨f0, f0, List.replicate 8 none, 0, []⟩
def gw : FSt := { g0 with watchers := [some 70, none, some 71, none, none, none, none, none], active := 5 }
def ge : FSt := { g0 with watchers := [some 91, none, some 71, none, none, none, none, none], active := 5 }
def gfull : FSt := { g0 with watchers := List.replicate 8 (some 70), active := 255 }
/-- `__annotate__`; stored annotations; no doc and no module, and globals that are no dict; defaults; a closure; keyword defaults -/
def gan (x : Nat) : FSt := { g0 with one := { f0 with annotate := some x } }
def gat (x : Nat) : FSt := { g0 with one := { f0 with annotations := some x } }
def gnull : FSt := { g0 with one := { f0 with doc := none, module := none, globals := 5, typeparams := some 22 } }
def gd (x : Nat) : FSt := { g0 with one := { f0 with defaults := some x } }
def gcl : FSt := { g0 with one := { f0 with closure := some 21 } }
def gkw : FSt := { g0 with one := { f0 with kwdefaults := some 41 } }
def con : Constr Nat := ⟨40, 43, 11, 12, 50, some 21, some 41, some 22⟩

/-- Another prefix -/
theorem eventName_wrong1 : ¬FnLaw { fnFns with eventName := fun _ ev => return match ev with | .create => "PyFunction_EVENT_CREATE" | _ => "PyFunction_EVENT_MODIFY" } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 1 0 none none none none none .modifyCode 0 con).eventName) 12 (by decide +kernel) ((q _ _ _ smallF g0 1 0 none none none none none .modifyCode 0 con).eventName)
/-- Two exchanged -/
theorem eventName_wrong2 : ¬FnLaw { fnFns with eventName := fun N ev => eventName_ N (if ev = .modifyDefaults then .modifyKwdefaults else ev) } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 1 0 none none none none none .modifyDefaults 0 con).eventName) 12 (by decide +kernel) ((q _ _ _ smallF g0 1 0 none none none none none .modifyDefaults 0 con).eventName)
/-- The event of the deletion -/
theorem eventName_wrong3 : ¬FnLaw { fnFns with eventName := fun N _ => eventName_ N .destroy } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 1 0 none none none none none .modifyCode 0 con).eventName) 12 (by decide +kernel) ((q _ _ _ smallF g0 1 0 none none none none none .modifyCode 0 con).eventName)
/-- Only the first watcher -/
theorem notify_wrong1 : ¬FnLaw { fnFns with notify := fun N ev f d => withS fun s => notifyGo N ev f d 1 (N.active s) 0 } := by
  exact fun q => no_law (s := gw) ((fnLaws _ _ _ smallF gw 1 0 (some 52) none none none none .modifyCode 0 con).notify) 12 (by decide +kernel) ((q _ _ _ smallF gw 1 0 (some 52) none none none none .modifyCode 0 con).notify)
/-- An exception of a watcher stops the event. -/
theorem notify_wrong2 : ¬FnLaw { fnFns with notify := fun N ev f d => withS fun s => notifyGo { N with unraisable := fun _ _ s => N.setActive 0 (N.setWatcher 2 none s) } ev f d 8 (N.active s) 0 } := by
  exact fun q => no_law (s := ge) ((fnLaws _ _ _ smallF ge 1 0 (some 52) none none none none .modifyCode 0 con).notify) 12 (by decide +kernel) ((q _ _ _ smallF ge 1 0 (some 52) none none none none .modifyCode 0 con).notify)
/-- The new value is dropped. -/
theorem notify_wrong3 : ¬FnLaw { fnFns with notify := fun N ev f _ => notify_ N ev f none } := by
  exact fun q => no_law (s := gw) ((fnLaws _ _ _ smallF gw 1 0 (some 52) none none none none .modifyCode 0 con).notify) 12 (by decide +kernel) ((q _ _ _ smallF gw 1 0 (some 52) none none none none .modifyCode 0 con).notify)
/-- The exception is not reported. -/
theorem notify_wrong4 : ¬FnLaw { fnFns with notify := fun N ev f d => notify_ { N with unraisable := fun _ _ s => s } ev f d } := by
  exact fun q => no_law (s := ge) ((fnLaws _ _ _ smallF ge 1 0 (some 52) none none none none .modifyCode 0 con).notify) 12 (by decide +kernel) ((q _ _ _ smallF ge 1 0 (some 52) none none none none .modifyCode 0 con).notify)
/-- Nobody is told. -/
theorem handle_wrong1 : ¬FnLaw { fnFns with handle := fun _ _ _ _ => return () } := by
  exact fun q => no_law (s := gw) ((fnLaws _ _ _ smallF gw 1 0 (some 52) none none none none .modifyCode 0 con).handle) 12 (by decide +kernel) ((q _ _ _ smallF gw 1 0 (some 52) none none none none .modifyCode 0 con).handle)
/-- Another event -/
theorem handle_wrong2 : ¬FnLaw { fnFns with handle := fun N _ f d => handle_ N .modifyCode f d } := by
  exact fun q => no_law (s := gw) ((fnLaws _ _ _ smallF gw 1 0 none none none none none .create 0 con).handle) 12 (by decide +kernel) ((q _ _ _ smallF gw 1 0 none none none none none .create 0 con).handle)
/-- The new value is dropped. -/
theorem handle_wrong3 : ¬FnLaw { fnFns with handle := fun N ev f _ => handle_ N ev f none } := by
  exact fun q => no_law (s := gw) ((fnLaws _ _ _ smallF gw 1 0 (some 52) none none none none .modifyCode 0 con).handle) 12 (by decide +kernel) ((q _ _ _ smallF gw 1 0 (some 52) none none none none .modifyCode 0 con).handle)
/-- Always the place 0 -/
theorem addWatcher_wrong1 : ¬FnLaw { fnFns with addWatcher := fun N cb => make fun s => (0, N.setActive (N.active s ||| 1) (N.setWatcher 0 (some cb) s)) } := by
  exact fun q => no_law (s := gw) ((fnLaws _ _ _ smallF gw 70 0 none none none none none .modifyCode 0 con).addWatcher) 12 (by decide +kernel) ((q _ _ _ smallF gw 70 0 none none none none none .modifyCode 0 con).addWatcher)
/-- The bit is forgotten. -/
theorem addWatcher_wrong2 : ¬FnLaw { fnFns with addWatcher := fun N cb => addWatcher_ { N with setActive := fun _ s => s } cb } := by
  exact fun q => no_law (s := gw) ((fnLaws _ _ _ smallF gw 70 0 none none none none none .modifyCode 0 con).addWatcher) 12 (by decide +kernel) ((q _ _ _ smallF gw 70 0 none none none none none .modifyCode 0 con).addWatcher)
/-- One place more -/
theorem addWatcher_wrong3 : ¬FnLaw { fnFns with addWatcher := fun N cb => withS fun s => if (List.range 8).all (fun i => (N.watcher i s).isSome) = true then return 8 else addWatcher_ N cb } := by
  exact fun q => no_law (s := gfull) ((fnLaws _ _ _ smallF gfull 70 0 none none none none none .modifyCode 0 con).addWatcher) 12 (by decide +kernel) ((q _ _ _ smallF gfull 70 0 none none none none none .modifyCode 0 con).addWatcher)
/-- A negative number counts from the end. -/
theorem clearWatcher_wrong1 : ¬FnLaw { fnFns with clearWatcher := fun N i => clearWatcher_ N (if i < 0 then i + 8 else i) } := by
  exact fun q => no_law (s := gw) ((fnLaws _ _ _ smallF gw 1 0 none none none none none .modifyCode (-8) con).clearWatcher) 12 (by decide +kernel) ((q _ _ _ smallF gw 1 0 none none none none none .modifyCode (-8) con).clearWatcher)
/-- An empty place is no error. -/
theorem clearWatcher_wrong2 : ¬FnLaw { fnFns with clearWatcher := fun N i => withS fun s => if N.watcher i.toNat s = none then return () else clearWatcher_ N i } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 1 0 none none none none none .modifyCode 3 con).clearWatcher) 12 (by decide +kernel) ((q _ _ _ smallF g0 1 0 none none none none none .modifyCode 3 con).clearWatcher)
/-- The bit stays. -/
theorem clearWatcher_wrong3 : ¬FnLaw { fnFns with clearWatcher := fun N i => clearWatcher_ { N with setActive := fun _ s => s } i } := by
  exact fun q => no_law (s := gw) ((fnLaws _ _ _ smallF gw 1 0 none none none none none .modifyCode 0 con).clearWatcher) 12 (by decide +kernel) ((q _ _ _ smallF gw 1 0 none none none none none .modifyCode 0 con).clearWatcher)
/-- The defaults are dropped. -/
theorem fromConstructor_wrong1 : ¬FnLaw { fnFns with fromConstructor := fun N c => fromConstructor_ N { c with defaults := none } } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 1 0 none none none none none .modifyCode 0 con).fromConstructor) 12 (by decide +kernel) ((q _ _ _ smallF g0 1 0 none none none none none .modifyCode 0 con).fromConstructor)
/-- No event -/
theorem fromConstructor_wrong2 : ¬FnLaw { fnFns with fromConstructor := fun N c => fromConstructor_ { N with active := fun _ => 0 } c } := by
  exact fun q => no_law (s := gw) ((fnLaws _ _ _ smallF gw 1 0 none none none none none .modifyCode 0 con).fromConstructor) 12 (by decide +kernel) ((q _ _ _ smallF gw 1 0 none none none none none .modifyCode 0 con).fromConstructor)
/-- The builtins of the globals -/
theorem fromConstructor_wrong3 : ¬FnLaw { fnFns with fromConstructor := fun N c => do let b ← op (N.loadBuiltins c.globals); fromConstructor_ N { c with builtins := b } } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 1 0 none none none none none .modifyCode 0 con).fromConstructor) 12 (by decide +kernel) ((q _ _ _ smallF g0 1 0 none none none none none .modifyCode 0 con).fromConstructor)
/-- The name for the qualified name -/
theorem newWithQualName_wrong1 : ¬FnLaw { fnFns with newWithQualName := fun N c g q => newWithQualName_ N c g (some (q.getD (N.codeName c))) } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 50 40 none none none none none .modifyCode 0 con).newWithQualName) 12 (by decide +kernel) ((q _ _ _ smallF g0 50 40 none none none none none .modifyCode 0 con).newWithQualName)
/-- The first constant without the flag -/
theorem newWithQualName_wrong2 : ¬FnLaw { fnFns with newWithQualName := fun N c g q => newWithQualName_ { N with flags := fun _ => 0x4000000 } c g q } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 50 40 none none none none none .modifyCode 0 con).newWithQualName) 12 (by decide +kernel) ((q _ _ _ smallF g0 50 40 none none none none none .modifyCode 0 con).newWithQualName)
/-- A doc that is no str -/
theorem newWithQualName_wrong3 : ¬FnLaw { fnFns with newWithQualName := fun N c g q => newWithQualName_ { N with isStr := fun _ => true } c g q } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 54 40 none none none none none .modifyCode 0 con).newWithQualName) 12 (by decide +kernel) ((q _ _ _ smallF g0 54 40 none none none none none .modifyCode 0 con).newWithQualName)
/-- The qualified name is dropped. -/
theorem newWithQualName_wrong4 : ¬FnLaw { fnFns with newWithQualName := fun N c g _ => newWithQualName_ N c g none } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 50 40 (some 15) none none none none .modifyCode 0 con).newWithQualName) 12 (by decide +kernel) ((q _ _ _ smallF g0 50 40 (some 15) none none none none .modifyCode 0 con).newWithQualName)
/-- The name for the qualified name -/
theorem new_wrong1 : ¬FnLaw { fnFns with new := fun N c g => newWithQualName_ N c g (some (N.codeName c)) } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 50 40 none none none none none .modifyCode 0 con).new) 12 (by decide +kernel) ((q _ _ _ smallF g0 50 40 none none none none none .modifyCode 0 con).new)
/-- No `__module__` -/
theorem new_wrong2 : ¬FnLaw { fnFns with new := fun N c g => new_ { N with moduleName := fun g s => (.ok none, (N.moduleName g s).2) } c g } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 50 40 none none none none none .modifyCode 0 con).new) 12 (by decide +kernel) ((q _ _ _ smallF g0 50 40 none none none none none .modifyCode 0 con).new)
/-- No event -/
theorem new_wrong3 : ¬FnLaw { fnFns with new := fun N c g => new_ { N with active := fun _ => 0 } c g } := by
  exact fun q => no_law (s := gw) ((fnLaws _ _ _ smallF gw 50 40 none none none none none .modifyCode 0 con).new) 12 (by decide +kernel) ((q _ _ _ smallF gw 50 40 none none none none none .modifyCode 0 con).new)
/-- Another field -/
theorem getCode_wrong1 : ¬FnLaw { fnFns with getCode := fun N f => if N.isFunction f = false then badCall_ N 385 else withS fun s => return some (N.fields f s).globals } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 1 0 none none none none none .modifyCode 0 con).getCode) 12 (by decide +kernel) ((q _ _ _ smallF g0 1 0 none none none none none .modifyCode 0 con).getCode)
/-- Another field -/
theorem getGlobals_wrong1 : ¬FnLaw { fnFns with getGlobals := fun N f => if N.isFunction f = false then badCall_ N 395 else withS fun s => return some (N.fields f s).builtins } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 1 0 none none none none none .modifyCode 0 con).getGlobals) 12 (by decide +kernel) ((q _ _ _ smallF g0 1 0 none none none none none .modifyCode 0 con).getGlobals)
/-- Another field -/
theorem getModule_wrong1 : ¬FnLaw { fnFns with getModule := fun N f => if N.isFunction f = false then badCall_ N 405 else withS fun s => return (N.fields f s).doc } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 1 0 none none none none none .modifyCode 0 con).getModule) 12 (by decide +kernel) ((q _ _ _ smallF g0 1 0 none none none none none .modifyCode 0 con).getModule)
/-- Another field -/
theorem getDefaults_wrong1 : ¬FnLaw { fnFns with getDefaults := fun N f => if N.isFunction f = false then badCall_ N 415 else withS fun s => return (N.fields f s).kwdefaults } := by
  exact fun q => no_law (s := (gd 21)) ((fnLaws _ _ _ smallF (gd 21) 1 0 none none none none none .modifyCode 0 con).getDefaults) 12 (by decide +kernel) ((q _ _ _ smallF (gd 21) 1 0 none none none none none .modifyCode 0 con).getDefaults)
/-- Another field -/
theorem getKwDefaults_wrong1 : ¬FnLaw { fnFns with getKwDefaults := fun N f => if N.isFunction f = false then badCall_ N 464 else withS fun s => return (N.fields f s).defaults } := by
  exact fun q => no_law (s := gkw) ((fnLaws _ _ _ smallF gkw 1 0 none none none none none .modifyCode 0 con).getKwDefaults) 12 (by decide +kernel) ((q _ _ _ smallF gkw 1 0 none none none none none .modifyCode 0 con).getKwDefaults)
/-- Another field -/
theorem getClosure_wrong1 : ¬FnLaw { fnFns with getClosure := fun N f => if N.isFunction f = false then badCall_ N 503 else withS fun s => return (N.fields f s).defaults } := by
  exact fun q => no_law (s := gcl) ((fnLaws _ _ _ smallF gcl 1 0 none none none none none .modifyCode 0 con).getClosure) 12 (by decide +kernel) ((q _ _ _ smallF gcl 1 0 none none none none none .modifyCode 0 con).getClosure)
/-- NULL without an exception for another object -/
theorem getCode_wrong2 : ¬FnLaw { fnFns with getCode := fun N f => if N.isFunction f = false then return none else getCode_ N f } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 5 0 none none none none none .modifyCode 0 con).getCode) 12 (by decide +kernel) ((q _ _ _ smallF g0 5 0 none none none none none .modifyCode 0 con).getCode)
/-- No check -/
theorem getCode_wrong3 : ¬FnLaw { fnFns with getCode := fun N f => getCode_ { N with isFunction := fun _ => true } f } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 5 0 none none none none none .modifyCode 0 con).getCode) 12 (by decide +kernel) ((q _ _ _ smallF g0 5 0 none none none none none .modifyCode 0 con).getCode)
/-- NULL without an exception for another object -/
theorem getGlobals_wrong2 : ¬FnLaw { fnFns with getGlobals := fun N f => if N.isFunction f = false then return none else getGlobals_ N f } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 5 0 none none none none none .modifyCode 0 con).getGlobals) 12 (by decide +kernel) ((q _ _ _ smallF g0 5 0 none none none none none .modifyCode 0 con).getGlobals)
/-- No check -/
theorem getGlobals_wrong3 : ¬FnLaw { fnFns with getGlobals := fun N f => getGlobals_ { N with isFunction := fun _ => true } f } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 5 0 none none none none none .modifyCode 0 con).getGlobals) 12 (by decide +kernel) ((q _ _ _ smallF g0 5 0 none none none none none .modifyCode 0 con).getGlobals)
/-- NULL without an exception for another object -/
theorem getModule_wrong2 : ¬FnLaw { fnFns with getModule := fun N f => if N.isFunction f = false then return none else getModule_ N f } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 5 0 none none none none none .modifyCode 0 con).getModule) 12 (by decide +kernel) ((q _ _ _ smallF g0 5 0 none none none none none .modifyCode 0 con).getModule)
/-- No check -/
theorem getModule_wrong3 : ¬FnLaw { fnFns with getModule := fun N f => getModule_ { N with isFunction := fun _ => true } f } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 5 0 none none none none none .modifyCode 0 con).getModule) 12 (by decide +kernel) ((q _ _ _ smallF g0 5 0 none none none none none .modifyCode 0 con).getModule)
/-- NULL without an exception for another object -/
theorem getDefaults_wrong2 : ¬FnLaw { fnFns with getDefaults := fun N f => if N.isFunction f = false then return none else getDefaults_ N f } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 5 0 none none none none none .modifyCode 0 con).getDefaults) 12 (by decide +kernel) ((q _ _ _ smallF g0 5 0 none none none none none .modifyCode 0 con).getDefaults)
/-- No check -/
theorem getDefaults_wrong3 : ¬FnLaw { fnFns with getDefaults := fun N f => getDefaults_ { N with isFunction := fun _ => true } f } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 5 0 none none none none none .modifyCode 0 con).getDefaults) 12 (by decide +kernel) ((q _ _ _ smallF g0 5 0 none none none none none .modifyCode 0 con).getDefaults)
/-- NULL without an exception for another object -/
theorem getKwDefaults_wrong2 : ¬FnLaw { fnFns with getKwDefaults := fun N f => if N.isFunction f = false then return none else getKwDefaults_ N f } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 5 0 none none none none none .modifyCode 0 con).getKwDefaults) 12 (by decide +kernel) ((q _ _ _ smallF g0 5 0 none none none none none .modifyCode 0 con).getKwDefaults)
/-- No check -/
theorem getKwDefaults_wrong3 : ¬FnLaw { fnFns with getKwDefaults := fun N f => getKwDefaults_ { N with isFunction := fun _ => true } f } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 5 0 none none none none none .modifyCode 0 con).getKwDefaults) 12 (by decide +kernel) ((q _ _ _ smallF g0 5 0 none none none none none .modifyCode 0 con).getKwDefaults)
/-- NULL without an exception for another object -/
theorem getClosure_wrong2 : ¬FnLaw { fnFns with getClosure := fun N f => if N.isFunction f = false then return none else getClosure_ N f } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 5 0 none none none none none .modifyCode 0 con).getClosure) 12 (by decide +kernel) ((q _ _ _ smallF g0 5 0 none none none none none .modifyCode 0 con).getClosure)
/-- No check -/
theorem getClosure_wrong3 : ¬FnLaw { fnFns with getClosure := fun N f => getClosure_ { N with isFunction := fun _ => true } f } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 5 0 none none none none none .modifyCode 0 con).getClosure) 12 (by decide +kernel) ((q _ _ _ smallF g0 5 0 none none none none none .modifyCode 0 con).getClosure)
/-- NULL is None. -/
theorem setDefaults_wrong1 : ¬FnLaw { fnFns with setDefaults := fun N _ f d => setDefaults_ N f (some (d.getD N.none)) } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 1 0 none none none none none .modifyCode 0 con).setDefaults) 12 (by decide +kernel) ((q _ _ _ smallF g0 1 0 none none none none none .modifyCode 0 con).setDefaults)
/-- None is stored. -/
theorem setDefaults_wrong2 : ¬FnLaw { fnFns with setDefaults := fun N _ f d => if d = some N.none then fail "SystemError" "None" else setDefaults_ N f d } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 1 0 (some 0) none none none none .modifyCode 0 con).setDefaults) 12 (by decide +kernel) ((q _ _ _ smallF g0 1 0 (some 0) none none none none .modifyCode 0 con).setDefaults)
/-- No event -/
theorem setDefaults_wrong3 : ¬FnLaw { fnFns with setDefaults := fun N _ f d => setDefaults_ { N with active := fun _ => 0 } f d } := by
  exact fun q => no_law (s := gw) ((fnLaws _ _ _ smallF gw 1 0 (some 21) none none none none .modifyCode 0 con).setDefaults) 12 (by decide +kernel) ((q _ _ _ smallF gw 1 0 (some 21) none none none none .modifyCode 0 con).setDefaults)
/-- NULL is None. -/
theorem setKwDefaults_wrong1 : ¬FnLaw { fnFns with setKwDefaults := fun N _ f d => setKwDefaults_ N f (some (d.getD N.none)) } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 1 0 none none none none none .modifyCode 0 con).setKwDefaults) 12 (by decide +kernel) ((q _ _ _ smallF g0 1 0 none none none none none .modifyCode 0 con).setKwDefaults)
/-- None is stored. -/
theorem setKwDefaults_wrong2 : ¬FnLaw { fnFns with setKwDefaults := fun N _ f d => if d = some N.none then fail "SystemError" "None" else setKwDefaults_ N f d } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 1 0 (some 0) none none none none .modifyCode 0 con).setKwDefaults) 12 (by decide +kernel) ((q _ _ _ smallF g0 1 0 (some 0) none none none none .modifyCode 0 con).setKwDefaults)
/-- No event -/
theorem setKwDefaults_wrong3 : ¬FnLaw { fnFns with setKwDefaults := fun N _ f d => setKwDefaults_ { N with active := fun _ => 0 } f d } := by
  exact fun q => no_law (s := gw) ((fnLaws _ _ _ smallF gw 1 0 (some 41) none none none none .modifyCode 0 con).setKwDefaults) 12 (by decide +kernel) ((q _ _ _ smallF gw 1 0 (some 41) none none none none .modifyCode 0 con).setKwDefaults)
/-- None is an error. -/
theorem setClosure_wrong1 : ¬FnLaw { fnFns with setClosure := fun N _ f c => if c = N.none then fail "SystemError" "None" else setClosure_ N f c } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 1 0 none none none none none .modifyCode 0 con).setClosure) 12 (by decide +kernel) ((q _ _ _ smallF g0 1 0 none none none none none .modifyCode 0 con).setClosure)
/-- No type in the text -/
theorem setClosure_wrong2 : ¬FnLaw { fnFns with setClosure := fun N _ f c => setClosure_ { N with typeName := fun _ _ => "object" } f c } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 1 5 none none none none none .modifyCode 0 con).setClosure) 12 (by decide +kernel) ((q _ _ _ smallF g0 1 5 none none none none none .modifyCode 0 con).setClosure)
/-- Any object -/
theorem setClosure_wrong3 : ¬FnLaw { fnFns with setClosure := fun N _ f c => setClosure_ { N with isTuple := fun _ => true } f c } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 1 5 none none none none none .modifyCode 0 con).setClosure) 12 (by decide +kernel) ((q _ _ _ smallF g0 1 5 none none none none none .modifyCode 0 con).setClosure)
/-- Nothing happens. -/
theorem setVectorcall_wrong1 : ¬FnLaw { fnFns with setVectorcall := fun _ _ _ => return () } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 1 70 none none none none none .modifyCode 0 con).setVectorcall) 12 (by decide +kernel) ((q _ _ _ smallF g0 1 70 none none none none none .modifyCode 0 con).setVectorcall)
/-- The code -/
theorem setVectorcall_wrong2 : ¬FnLaw { fnFns with setVectorcall := fun N f v => store_ N f fun F => { F with code := v } } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 1 70 none none none none none .modifyCode 0 con).setVectorcall) 12 (by decide +kernel) ((q _ _ _ smallF g0 1 70 none none none none none .modifyCode 0 con).setVectorcall)
/-- The standard one -/
theorem setVectorcall_wrong3 : ¬FnLaw { fnFns with setVectorcall := fun N f _ => setVectorcall_ N f N.standard } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 1 70 none none none none none .modifyCode 0 con).setVectorcall) 12 (by decide +kernel) ((q _ _ _ smallF g0 1 70 none none none none none .modifyCode 0 con).setVectorcall)
/-- The answer is not stored. -/
theorem annotationDict_wrong1 : ¬FnLaw { fnFns with annotationDict := fun N f => annotationDict_ { N with put := fun _ _ s => s } f } := by
  exact fun q => no_law (s := (gan 60)) ((fnLaws _ _ _ smallF (gan 60) 1 0 none none none none none .modifyCode 0 con).annotationDict) 12 (by decide +kernel) ((q _ _ _ smallF (gan 60) 1 0 none none none none none .modifyCode 0 con).annotationDict)
/-- The answer is not checked. -/
theorem annotationDict_wrong2 : ¬FnLaw { fnFns with annotationDict := fun N f => annotationDict_ { N with isDict := fun _ => true } f } := by
  exact fun q => no_law (s := (gan 61)) ((fnLaws _ _ _ smallF (gan 61) 1 0 none none none none none .modifyCode 0 con).annotationDict) 12 (by decide +kernel) ((q _ _ _ smallF (gan 61) 1 0 none none none none none .modifyCode 0 con).annotationDict)
/-- The tuple itself -/
theorem annotationDict_wrong3 : ¬FnLaw { fnFns with annotationDict := fun N f => annotationDict_ { N with isTupleExact := fun _ => false } f } := by
  exact fun q => no_law (s := (gat 24)) ((fnLaws _ _ _ smallF (gat 24) 1 0 none none none none none .modifyCode 0 con).annotationDict) 12 (by decide +kernel) ((q _ _ _ smallF (gat 24) 1 0 none none none none none .modifyCode 0 con).annotationDict)
/-- `__annotate__` without an argument -/
theorem annotationDict_wrong4 : ¬FnLaw { fnFns with annotationDict := fun N f => annotationDict_ { N with call := fun f _ => N.call f [] } f } := by
  exact fun q => no_law (s := (gan 60)) ((fnLaws _ _ _ smallF (gan 60) 1 0 none none none none none .modifyCode 0 con).annotationDict) 12 (by decide +kernel) ((q _ _ _ smallF (gan 60) 1 0 none none none none none .modifyCode 0 con).annotationDict)
/-- A new dict when there are none -/
theorem getAnnotations_wrong1 : ¬FnLaw { fnFns with getAnnotations := fun N f => if N.isFunction f = false then badCall_ N 589 else fgetAnnotations_ N f } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 1 0 none none none none none .modifyCode 0 con).getAnnotations) 12 (by decide +kernel) ((q _ _ _ smallF g0 1 0 none none none none none .modifyCode 0 con).getAnnotations)
/-- No check -/
theorem getAnnotations_wrong2 : ¬FnLaw { fnFns with getAnnotations := fun N f => annotationDict_ N f } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 5 0 none none none none none .modifyCode 0 con).getAnnotations) 12 (by decide +kernel) ((q _ _ _ smallF g0 5 0 none none none none none .modifyCode 0 con).getAnnotations)
/-- `__annotate__` is not asked. -/
theorem getAnnotations_wrong3 : ¬FnLaw { fnFns with getAnnotations := fun N f => getAnnotations_ { N with callable := fun _ => false } f } := by
  exact fun q => no_law (s := (gan 60)) ((fnLaws _ _ _ smallF (gan 60) 1 0 none none none none none .modifyCode 0 con).getAnnotations) 12 (by decide +kernel) ((q _ _ _ smallF (gan 60) 1 0 none none none none none .modifyCode 0 con).getAnnotations)
/-- `__annotate__` stays. -/
theorem setAnnotations_wrong1 : ¬FnLaw { fnFns with setAnnotations := fun N _ f d => if N.isFunction f = false then badCall_ N 599 else if ¬(d = some N.none ∨ given N.isDict d = true) then fail "SystemError" "non-dict annotations" else store_ N f fun F => { F with annotations := noNone N d } } := by
  exact fun q => no_law (s := (gan 60)) ((fnLaws _ _ _ smallF (gan 60) 1 0 (some 41) none none none none .modifyCode 0 con).setAnnotations) 12 (by decide +kernel) ((q _ _ _ smallF (gan 60) 1 0 (some 41) none none none none .modifyCode 0 con).setAnnotations)
/-- NULL is None. -/
theorem setAnnotations_wrong2 : ¬FnLaw { fnFns with setAnnotations := fun N _ f d => setAnnotations_ N f (some (d.getD N.none)) } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 1 0 none none none none none .modifyCode 0 con).setAnnotations) 12 (by decide +kernel) ((q _ _ _ smallF g0 1 0 none none none none none .modifyCode 0 con).setAnnotations)
/-- Another exception -/
theorem setAnnotations_wrong3 : ¬FnLaw { fnFns with setAnnotations := fun N _ f d => fsetAnnotations_ N f d } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 1 0 (some 5) none none none none .modifyCode 0 con).setAnnotations) 12 (by decide +kernel) ((q _ _ _ smallF g0 1 0 (some 5) none none none none .modifyCode 0 con).setAnnotations)
/-- No audit event -/
theorem fgetCode_wrong1 : ¬FnLaw { fnFns with fgetCode := fun N f => withS fun s => return (N.fields f s).code } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 1 0 none none none none none .modifyCode 0 con).fgetCode) 12 (by decide +kernel) ((q _ _ _ smallF g0 1 0 none none none none none .modifyCode 0 con).fgetCode)
/-- Another name in the event -/
theorem fgetCode_wrong2 : ¬FnLaw { fnFns with fgetCode := fun N f => fgetCode_ { N with audit := fun e o _ v => N.audit e o (some "func_code") v } f } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 1 0 none none none none none .modifyCode 0 con).fgetCode) 12 (by decide +kernel) ((q _ _ _ smallF g0 1 0 none none none none none .modifyCode 0 con).fgetCode)
/-- The exception of the event is dropped. -/
theorem fgetCode_wrong3 : ¬FnLaw { fnFns with fgetCode := fun N f => fgetCode_ { N with audit := fun e o n v s => (.ok (), (N.audit e o n v s).2) } f } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 90 0 none none none none none .modifyCode 0 con).fgetCode) 12 (by decide +kernel) ((q _ _ _ smallF g0 90 0 none none none none none .modifyCode 0 con).fgetCode)
/-- No check of the free variables -/
theorem fsetCode_wrong1 : ¬FnLaw { fnFns with fsetCode := fun N f d => fsetCode_ { N with nfree := fun _ => 0 } f d } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 1 0 (some 51) none none none none .modifyCode 0 con).fsetCode) 12 (by decide +kernel) ((q _ _ _ smallF g0 1 0 (some 51) none none none none .modifyCode 0 con).fsetCode)
/-- No warning -/
theorem fsetCode_wrong2 : ¬FnLaw { fnFns with fsetCode := fun N f d => fsetCode_ { N with warn := fun _ _ s => (.ok (), s) } f d } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 1 0 (some 52) none none none none .modifyCode 0 con).fsetCode) 12 (by decide +kernel) ((q _ _ _ smallF g0 1 0 (some 52) none none none none .modifyCode 0 con).fsetCode)
/-- No audit event -/
theorem fsetCode_wrong3 : ¬FnLaw { fnFns with fsetCode := fun N f d => fsetCode_ { N with audit := fun _ _ _ _ s => (.ok (), s) } f d } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 1 0 (some 50) none none none none .modifyCode 0 con).fsetCode) 12 (by decide +kernel) ((q _ _ _ smallF g0 1 0 (some 50) none none none none .modifyCode 0 con).fsetCode)
/-- A deletion does nothing. -/
theorem fsetCode_wrong5 : ¬FnLaw { fnFns with fsetCode := fun N f d => if d.isNone = true then return () else fsetCode_ N f d } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 1 0 none none none none none .modifyCode 0 con).fsetCode) 12 (by decide +kernel) ((q _ _ _ smallF g0 1 0 none none none none none .modifyCode 0 con).fsetCode)
/-- No event for the watchers -/
theorem fsetCode_wrong6 : ¬FnLaw { fnFns with fsetCode := fun N f d => fsetCode_ { N with active := fun _ => 0 } f d } := by
  exact fun q => no_law (s := gw) ((fnLaws _ _ _ smallF gw 1 0 (some 50) none none none none .modifyCode 0 con).fsetCode) 12 (by decide +kernel) ((q _ _ _ smallF gw 1 0 (some 50) none none none none .modifyCode 0 con).fsetCode)
/-- Each flag counts. -/
theorem fsetCode_wrong7 : ¬FnLaw { fnFns with fsetCode := fun N f d => fsetCode_ { N with flags := fun c => if N.flags c = 0 then 0 else 0x20 } f d } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 1 0 (some 53) none none none none .modifyCode 0 con).fsetCode) 12 (by decide +kernel) ((q _ _ _ smallF g0 1 0 (some 53) none none none none .modifyCode 0 con).fsetCode)
/-- The other name -/
theorem fgetName_wrong1 : ¬FnLaw { fnFns with fgetName := fun N f => withS fun s => return (N.fields f s).qualname } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 1 0 none none none none none .modifyCode 0 con).fgetName) 12 (by decide +kernel) ((q _ _ _ smallF g0 1 0 none none none none none .modifyCode 0 con).fgetName)
/-- The name of the code -/
theorem fgetName_wrong2 : ¬FnLaw { fnFns with fgetName := fun N f => withS fun s => return N.codeName (N.fields f s).code } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 1 0 none none none none none .modifyCode 0 con).fgetName) 12 (by decide +kernel) ((q _ _ _ smallF g0 1 0 none none none none none .modifyCode 0 con).fgetName)
/-- A deletion does nothing. -/
theorem fsetName_wrong1 : ¬FnLaw { fnFns with fsetName := fun N f d => if d.isNone = true then return () else fsetName_ N f d } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 1 0 none none none none none .modifyCode 0 con).fsetName) 12 (by decide +kernel) ((q _ _ _ smallF g0 1 0 none none none none none .modifyCode 0 con).fsetName)
/-- Any object -/
theorem fsetName_wrong2 : ¬FnLaw { fnFns with fsetName := fun N f d => fsetName_ { N with isStr := fun _ => true } f d } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 1 0 (some 5) none none none none .modifyCode 0 con).fsetName) 12 (by decide +kernel) ((q _ _ _ smallF g0 1 0 (some 5) none none none none .modifyCode 0 con).fsetName)
/-- The other name -/
theorem fgetQualname_wrong1 : ¬FnLaw { fnFns with fgetQualname := fun N f => withS fun s => return (N.fields f s).name } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 1 0 none none none none none .modifyCode 0 con).fgetQualname) 12 (by decide +kernel) ((q _ _ _ smallF g0 1 0 none none none none none .modifyCode 0 con).fgetQualname)
/-- The name of the code -/
theorem fgetQualname_wrong2 : ¬FnLaw { fnFns with fgetQualname := fun N f => withS fun s => return N.codeQualname (N.fields f s).code } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 1 0 none none none none none .modifyCode 0 con).fgetQualname) 12 (by decide +kernel) ((q _ _ _ smallF g0 1 0 none none none none none .modifyCode 0 con).fgetQualname)
/-- A deletion does nothing. -/
theorem fsetQualname_wrong1 : ¬FnLaw { fnFns with fsetQualname := fun N f d => if d.isNone = true then return () else fsetQualname_ N f d } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 1 0 none none none none none .modifyCode 0 con).fsetQualname) 12 (by decide +kernel) ((q _ _ _ smallF g0 1 0 none none none none none .modifyCode 0 con).fsetQualname)
/-- Any object -/
theorem fsetQualname_wrong2 : ¬FnLaw { fnFns with fsetQualname := fun N f d => fsetQualname_ { N with isStr := fun _ => true } f d } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 1 0 (some 5) none none none none .modifyCode 0 con).fsetQualname) 12 (by decide +kernel) ((q _ _ _ smallF g0 1 0 (some 5) none none none none .modifyCode 0 con).fsetQualname)
/-- The watchers are told. -/
theorem fsetName_wrong3 : ¬FnLaw { fnFns with fsetName := fun N f d => do let _ ← handle_ N .modifyQualname f d; fsetName_ N f d } := by
  exact fun q => no_law (s := gw) ((fnLaws _ _ _ smallF gw 1 0 (some 15) none none none none .modifyCode 0 con).fsetName) 12 (by decide +kernel) ((q _ _ _ smallF gw 1 0 (some 15) none none none none .modifyCode 0 con).fsetName)
/-- The watchers are not told. -/
theorem fsetQualname_wrong3 : ¬FnLaw { fnFns with fsetQualname := fun N f d => fsetQualname_ { N with active := fun _ => 0 } f d } := by
  exact fun q => no_law (s := gw) ((fnLaws _ _ _ smallF gw 1 0 (some 15) none none none none .modifyCode 0 con).fsetQualname) 12 (by decide +kernel) ((q _ _ _ smallF gw 1 0 (some 15) none none none none .modifyCode 0 con).fsetQualname)
/-- AttributeError without one -/
theorem fgetDoc_wrong1 : ¬FnLaw { fnFns with fgetDoc := fun N f => withS fun s => match (N.fields f s).doc with | none => fail "AttributeError" "__doc__" | some d => return d } := by
  exact fun q => no_law (s := gnull) ((fnLaws _ _ _ smallF gnull 1 0 none none none none none .modifyCode 0 con).fgetDoc) 12 (by decide +kernel) ((q _ _ _ smallF gnull 1 0 none none none none none .modifyCode 0 con).fgetDoc)
/-- The other one -/
theorem fgetDoc_wrong2 : ¬FnLaw { fnFns with fgetDoc := fun N f => withS fun s => return (N.fields f s).module.getD N.none } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 1 0 none none none none none .modifyCode 0 con).fgetDoc) 12 (by decide +kernel) ((q _ _ _ smallF g0 1 0 none none none none none .modifyCode 0 con).fgetDoc)
/-- A str is needed. -/
theorem fsetDoc_wrong1 : ¬FnLaw { fnFns with fsetDoc := fun N f d => if given N.isStr d = true then fsetDoc_ N f d else fail "TypeError" "str" } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 1 0 (some 5) none none none none .modifyCode 0 con).fsetDoc) 12 (by decide +kernel) ((q _ _ _ smallF g0 1 0 (some 5) none none none none .modifyCode 0 con).fsetDoc)
/-- A deletion is an error. -/
theorem fsetDoc_wrong2 : ¬FnLaw { fnFns with fsetDoc := fun N f d => if d.isNone = true then fail "TypeError" "deleted" else fsetDoc_ N f d } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 1 0 none none none none none .modifyCode 0 con).fsetDoc) 12 (by decide +kernel) ((q _ _ _ smallF g0 1 0 none none none none none .modifyCode 0 con).fsetDoc)
/-- AttributeError without one -/
theorem fgetModule_wrong1 : ¬FnLaw { fnFns with fgetModule := fun N f => withS fun s => match (N.fields f s).module with | none => fail "AttributeError" "__module__" | some d => return d } := by
  exact fun q => no_law (s := gnull) ((fnLaws _ _ _ smallF gnull 1 0 none none none none none .modifyCode 0 con).fgetModule) 12 (by decide +kernel) ((q _ _ _ smallF gnull 1 0 none none none none none .modifyCode 0 con).fgetModule)
/-- The other one -/
theorem fgetModule_wrong2 : ¬FnLaw { fnFns with fgetModule := fun N f => withS fun s => return (N.fields f s).doc.getD N.none } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 1 0 none none none none none .modifyCode 0 con).fgetModule) 12 (by decide +kernel) ((q _ _ _ smallF g0 1 0 none none none none none .modifyCode 0 con).fgetModule)
/-- A str is needed. -/
theorem fsetModule_wrong1 : ¬FnLaw { fnFns with fsetModule := fun N f d => if given N.isStr d = true then fsetModule_ N f d else fail "TypeError" "str" } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 1 0 (some 5) none none none none .modifyCode 0 con).fsetModule) 12 (by decide +kernel) ((q _ _ _ smallF g0 1 0 (some 5) none none none none .modifyCode 0 con).fsetModule)
/-- A deletion is an error. -/
theorem fsetModule_wrong2 : ¬FnLaw { fnFns with fsetModule := fun N f d => if d.isNone = true then fail "TypeError" "deleted" else fsetModule_ N f d } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 1 0 none none none none none .modifyCode 0 con).fsetModule) 12 (by decide +kernel) ((q _ _ _ smallF g0 1 0 none none none none none .modifyCode 0 con).fsetModule)
/-- No audit event -/
theorem fgetDefaults_wrong1 : ¬FnLaw { fnFns with fgetDefaults := fun N f => withS fun s => return (N.fields f s).defaults.getD N.none } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 1 0 none none none none none .modifyCode 0 con).fgetDefaults) 12 (by decide +kernel) ((q _ _ _ smallF g0 1 0 none none none none none .modifyCode 0 con).fgetDefaults)
/-- An empty one for None -/
theorem fgetDefaults_wrong2 : ¬FnLaw { fnFns with fgetDefaults := fun N f => fgetDefaults_ { N with none := N.emptyTuple } f } := by
  exact fun q => no_law (s := gnull) ((fnLaws _ _ _ smallF gnull 1 0 none none none none none .modifyCode 0 con).fgetDefaults) 12 (by decide +kernel) ((q _ _ _ smallF gnull 1 0 none none none none none .modifyCode 0 con).fgetDefaults)
/-- A deletion is an event of setting. -/
theorem fsetDefaults_wrong1 : ¬FnLaw { fnFns with fsetDefaults := fun N _ f d => fsetDefaults_ { N with audit := fun _ o n v => N.audit "object.__setattr__" o n v } f d } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 1 0 none none none none none .modifyCode 0 con).fsetDefaults) 12 (by decide +kernel) ((q _ _ _ smallF g0 1 0 none none none none none .modifyCode 0 con).fsetDefaults)
/-- Any object -/
theorem fsetDefaults_wrong2 : ¬FnLaw { fnFns with fsetDefaults := fun N _ f d => fsetDefaults_ { N with isTuple := fun _ => true, isDict := fun _ => true } f d } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 1 0 (some 5) none none none none .modifyCode 0 con).fsetDefaults) 12 (by decide +kernel) ((q _ _ _ smallF g0 1 0 (some 5) none none none none .modifyCode 0 con).fsetDefaults)
/-- The watchers are not told. -/
theorem fsetDefaults_wrong3 : ¬FnLaw { fnFns with fsetDefaults := fun N _ f d => fsetDefaults_ { N with active := fun _ => 0 } f d } := by
  exact fun q => no_law (s := gw) ((fnLaws _ _ _ smallF gw 1 0 (some 21) none none none none .modifyCode 0 con).fsetDefaults) 12 (by decide +kernel) ((q _ _ _ smallF gw 1 0 (some 21) none none none none .modifyCode 0 con).fsetDefaults)
/-- None is refused. -/
theorem fsetDefaults_wrong4 : ¬FnLaw { fnFns with fsetDefaults := fun N _ f d => if d = some N.none then fail "TypeError" "__defaults__" else fsetDefaults_ N f d } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 1 0 (some 0) none none none none .modifyCode 0 con).fsetDefaults) 12 (by decide +kernel) ((q _ _ _ smallF g0 1 0 (some 0) none none none none .modifyCode 0 con).fsetDefaults)
/-- No audit event -/
theorem fgetKwdefaults_wrong1 : ¬FnLaw { fnFns with fgetKwdefaults := fun N f => withS fun s => return (N.fields f s).kwdefaults.getD N.none } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 1 0 none none none none none .modifyCode 0 con).fgetKwdefaults) 12 (by decide +kernel) ((q _ _ _ smallF g0 1 0 none none none none none .modifyCode 0 con).fgetKwdefaults)
/-- An empty one for None -/
theorem fgetKwdefaults_wrong2 : ¬FnLaw { fnFns with fgetKwdefaults := fun N f => fgetKwdefaults_ { N with none := N.emptyTuple } f } := by
  exact fun q => no_law (s := gnull) ((fnLaws _ _ _ smallF gnull 1 0 none none none none none .modifyCode 0 con).fgetKwdefaults) 12 (by decide +kernel) ((q _ _ _ smallF gnull 1 0 none none none none none .modifyCode 0 con).fgetKwdefaults)
/-- A deletion is an event of setting. -/
theorem fsetKwdefaults_wrong1 : ¬FnLaw { fnFns with fsetKwdefaults := fun N _ f d => fsetKwdefaults_ { N with audit := fun _ o n v => N.audit "object.__setattr__" o n v } f d } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 1 0 none none none none none .modifyCode 0 con).fsetKwdefaults) 12 (by decide +kernel) ((q _ _ _ smallF g0 1 0 none none none none none .modifyCode 0 con).fsetKwdefaults)
/-- Any object -/
theorem fsetKwdefaults_wrong2 : ¬FnLaw { fnFns with fsetKwdefaults := fun N _ f d => fsetKwdefaults_ { N with isTuple := fun _ => true, isDict := fun _ => true } f d } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 1 0 (some 5) none none none none .modifyCode 0 con).fsetKwdefaults) 12 (by decide +kernel) ((q _ _ _ smallF g0 1 0 (some 5) none none none none .modifyCode 0 con).fsetKwdefaults)
/-- The watchers are not told. -/
theorem fsetKwdefaults_wrong3 : ¬FnLaw { fnFns with fsetKwdefaults := fun N _ f d => fsetKwdefaults_ { N with active := fun _ => 0 } f d } := by
  exact fun q => no_law (s := gw) ((fnLaws _ _ _ smallF gw 1 0 (some 41) none none none none .modifyCode 0 con).fsetKwdefaults) 12 (by decide +kernel) ((q _ _ _ smallF gw 1 0 (some 41) none none none none .modifyCode 0 con).fsetKwdefaults)
/-- None is refused. -/
theorem fsetKwdefaults_wrong4 : ¬FnLaw { fnFns with fsetKwdefaults := fun N _ f d => if d = some N.none then fail "TypeError" "__kwdefaults__" else fsetKwdefaults_ N f d } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 1 0 (some 0) none none none none .modifyCode 0 con).fsetKwdefaults) 12 (by decide +kernel) ((q _ _ _ smallF g0 1 0 (some 0) none none none none .modifyCode 0 con).fsetKwdefaults)
/-- The annotations -/
theorem getAnnotate_wrong1 : ¬FnLaw { fnFns with getAnnotate := fun N f => withS fun s => return (N.fields f s).annotations.getD N.none } := by
  exact fun q => no_law (s := (gan 60)) ((fnLaws _ _ _ smallF (gan 60) 1 0 none none none none none .modifyCode 0 con).getAnnotate) 12 (by decide +kernel) ((q _ _ _ smallF (gan 60) 1 0 none none none none none .modifyCode 0 con).getAnnotate)
/-- AttributeError without one -/
theorem getAnnotate_wrong2 : ¬FnLaw { fnFns with getAnnotate := fun N f => withS fun s => match (N.fields f s).annotate with | none => fail "AttributeError" "__annotate__" | some d => return d } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 1 0 none none none none none .modifyCode 0 con).getAnnotate) 12 (by decide +kernel) ((q _ _ _ smallF g0 1 0 none none none none none .modifyCode 0 con).getAnnotate)
/-- Only what can be called -/
theorem getAnnotate_wrong3 : ¬FnLaw { fnFns with getAnnotate := fun N f => withS fun s => return if ((N.fields f s).annotate.elim false N.callable) = true then (N.fields f s).annotate.getD N.none else N.one } := by
  exact fun q => no_law (s := (gan 0)) ((fnLaws _ _ _ smallF (gan 0) 1 0 none none none none none .modifyCode 0 con).getAnnotate) 12 (by decide +kernel) ((q _ _ _ smallF (gan 0) 1 0 none none none none none .modifyCode 0 con).getAnnotate)
/-- A deletion is None. -/
theorem setAnnotate_wrong1 : ¬FnLaw { fnFns with setAnnotate := fun N _ f d => setAnnotate_ N f (some (d.getD N.none)) } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 1 0 none none none none none .modifyCode 0 con).setAnnotate) 12 (by decide +kernel) ((q _ _ _ smallF g0 1 0 none none none none none .modifyCode 0 con).setAnnotate)
/-- The annotations stay. -/
theorem setAnnotate_wrong2 : ¬FnLaw { fnFns with setAnnotate := fun N _ f d => match d with | none => fail "TypeError" "__annotate__ cannot be deleted" | some v => store_ N f fun F => { F with annotate := some v } } := by
  exact fun q => no_law (s := (gat 41)) ((fnLaws _ _ _ smallF (gat 41) 1 0 (some 60) none none none none .modifyCode 0 con).setAnnotate) 12 (by decide +kernel) ((q _ _ _ smallF (gat 41) 1 0 (some 60) none none none none .modifyCode 0 con).setAnnotate)
/-- None takes the annotations away too. -/
theorem setAnnotate_wrong3 : ¬FnLaw { fnFns with setAnnotate := fun N _ f d => if d = some N.none then store_ N f fun F => { F with annotate := d, annotations := none } else setAnnotate_ N f d } := by
  exact fun q => no_law (s := (gat 41)) ((fnLaws _ _ _ smallF (gat 41) 1 0 (some 0) none none none none .modifyCode 0 con).setAnnotate) 12 (by decide +kernel) ((q _ _ _ smallF (gat 41) 1 0 (some 0) none none none none .modifyCode 0 con).setAnnotate)
/-- Any object -/
theorem setAnnotate_wrong4 : ¬FnLaw { fnFns with setAnnotate := fun N _ f d => setAnnotate_ { N with callable := fun _ => true } f d } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 1 0 (some 5) none none none none .modifyCode 0 con).setAnnotate) 12 (by decide +kernel) ((q _ _ _ smallF g0 1 0 (some 5) none none none none .modifyCode 0 con).setAnnotate)
/-- None without annotations -/
theorem fgetAnnotations_wrong1 : ¬FnLaw { fnFns with fgetAnnotations := annotationDict_ } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 1 0 none none none none none .modifyCode 0 con).fgetAnnotations smallF_sound) 12 (by decide +kernel) ((q _ _ _ smallF g0 1 0 none none none none none .modifyCode 0 con).fgetAnnotations smallF_sound)
/-- The answer of `__annotate__` is not stored. -/
theorem fgetAnnotations_wrong2 : ¬FnLaw { fnFns with fgetAnnotations := fun N f => fgetAnnotations_ { N with put := fun _ _ s => s } f } := by
  exact fun q => no_law (s := (gan 60)) ((fnLaws _ _ _ smallF (gan 60) 1 0 none none none none none .modifyCode 0 con).fgetAnnotations smallF_sound) 12 (by decide +kernel) ((q _ _ _ smallF (gan 60) 1 0 none none none none none .modifyCode 0 con).fgetAnnotations smallF_sound)
/-- `__annotate__` is not asked. -/
theorem fgetAnnotations_wrong3 : ¬FnLaw { fnFns with fgetAnnotations := fun N f => fgetAnnotations_ { N with callable := fun _ => false } f } := by
  exact fun q => no_law (s := (gan 60)) ((fnLaws _ _ _ smallF (gan 60) 1 0 none none none none none .modifyCode 0 con).fgetAnnotations smallF_sound) 12 (by decide +kernel) ((q _ _ _ smallF (gan 60) 1 0 none none none none none .modifyCode 0 con).fgetAnnotations smallF_sound)
/-- `__annotate__` stays. -/
theorem fsetAnnotations_wrong1 : ¬FnLaw { fnFns with fsetAnnotations := fun N _ f d => if ¬(noNone N d = none ∨ given N.isDict d = true) then fail "TypeError" "__annotations__ must be set to a dict object" else store_ N f fun F => { F with annotations := noNone N d } } := by
  exact fun q => no_law (s := (gan 60)) ((fnLaws _ _ _ smallF (gan 60) 1 0 (some 41) none none none none .modifyCode 0 con).fsetAnnotations) 12 (by decide +kernel) ((q _ _ _ smallF (gan 60) 1 0 (some 41) none none none none .modifyCode 0 con).fsetAnnotations)
/-- A deletion is an error. -/
theorem fsetAnnotations_wrong2 : ¬FnLaw { fnFns with fsetAnnotations := fun N _ f d => if d.isNone = true then fail "TypeError" "deleted" else fsetAnnotations_ N f d } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 1 0 none none none none none .modifyCode 0 con).fsetAnnotations) 12 (by decide +kernel) ((q _ _ _ smallF g0 1 0 none none none none none .modifyCode 0 con).fsetAnnotations)
/-- Any object -/
theorem fsetAnnotations_wrong3 : ¬FnLaw { fnFns with fsetAnnotations := fun N _ f d => fsetAnnotations_ { N with isDict := fun _ => true } f d } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 1 0 (some 5) none none none none .modifyCode 0 con).fsetAnnotations) 12 (by decide +kernel) ((q _ _ _ smallF g0 1 0 (some 5) none none none none .modifyCode 0 con).fsetAnnotations)
/-- None without any -/
theorem getTypeParams_wrong1 : ¬FnLaw { fnFns with getTypeParams := fun N f => withS fun s => return (N.fields f s).typeparams.getD N.none } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 1 0 none none none none none .modifyCode 0 con).getTypeParams) 12 (by decide +kernel) ((q _ _ _ smallF g0 1 0 none none none none none .modifyCode 0 con).getTypeParams)
/-- Always empty -/
theorem getTypeParams_wrong2 : ¬FnLaw { fnFns with getTypeParams := fun N _ => return N.emptyTuple } := by
  exact fun q => no_law (s := gnull) ((fnLaws _ _ _ smallF gnull 1 0 none none none none none .modifyCode 0 con).getTypeParams) 12 (by decide +kernel) ((q _ _ _ smallF gnull 1 0 none none none none none .modifyCode 0 con).getTypeParams)
/-- A deletion does nothing. -/
theorem setTypeParams_wrong1 : ¬FnLaw { fnFns with setTypeParams := fun N f d => if d.isNone = true then return () else setTypeParams_ N f d } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 1 0 none none none none none .modifyCode 0 con).setTypeParams) 12 (by decide +kernel) ((q _ _ _ smallF g0 1 0 none none none none none .modifyCode 0 con).setTypeParams)
/-- What is no tuple takes them away. -/
theorem setTypeParams_wrong2 : ¬FnLaw { fnFns with setTypeParams := fun N f d => if d.isSome = true ∧ given N.isTuple d = false then store_ N f fun F => { F with typeparams := none } else setTypeParams_ N f d } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 1 0 (some 0) none none none none .modifyCode 0 con).setTypeParams) 12 (by decide +kernel) ((q _ _ _ smallF g0 1 0 (some 0) none none none none .modifyCode 0 con).setTypeParams)
/-- The defaults -/
theorem setTypeParams_wrong3 : ¬FnLaw { fnFns with setTypeParams := fun N f d => store_ N f fun F => { F with defaults := d } } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 1 0 (some 21) none none none none .modifyCode 0 con).setTypeParams) 12 (by decide +kernel) ((q _ _ _ smallF g0 1 0 (some 21) none none none none .modifyCode 0 con).setTypeParams)
/-- None as answer -/
theorem setFunctionTypeParams_wrong1 : ¬FnLaw { fnFns with setFunctionTypeParams := fun N f t => do let _ ← store_ N f fun F => { F with typeparams := some t }; return N.none } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 1 21 none none none none none .modifyCode 0 con).setFunctionTypeParams) 12 (by decide +kernel) ((q _ _ _ smallF g0 1 21 none none none none none .modifyCode 0 con).setFunctionTypeParams)
/-- Nothing is stored. -/
theorem setFunctionTypeParams_wrong2 : ¬FnLaw { fnFns with setFunctionTypeParams := fun _ f _ => return f } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 1 21 none none none none none .modifyCode 0 con).setFunctionTypeParams) 12 (by decide +kernel) ((q _ _ _ smallF g0 1 21 none none none none none .modifyCode 0 con).setFunctionTypeParams)
/-- An empty tuple is none. -/
theorem setFunctionTypeParams_wrong3 : ¬FnLaw { fnFns with setFunctionTypeParams := fun N f t => if (N.items t).isEmpty = true then return f else setFunctionTypeParams_ N f t } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 1 20 none none none none none .modifyCode 0 con).setFunctionTypeParams) 12 (by decide +kernel) ((q _ _ _ smallF g0 1 20 none none none none none .modifyCode 0 con).setFunctionTypeParams)
/-- `__name__` -/
theorem repr_wrong1 : ¬FnLaw { fnFns with repr := fun N f => withS fun s => return s!"<function {N.strText (N.fields f s).name} at {N.address f}>" } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 1 0 none none none none none .modifyCode 0 con).repr) 12 (by decide +kernel) ((q _ _ _ smallF g0 1 0 none none none none none .modifyCode 0 con).repr)
/-- No address -/
theorem repr_wrong2 : ¬FnLaw { fnFns with repr := fun N f => withS fun s => return s!"<function {N.strText (N.fields f s).qualname}>" } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 1 0 none none none none none .modifyCode 0 con).repr) 12 (by decide +kernel) ((q _ _ _ smallF g0 1 0 none none none none none .modifyCode 0 con).repr)
/-- The address of the code -/
theorem repr_wrong3 : ¬FnLaw { fnFns with repr := fun N f => withS fun s => return s!"<function {N.strText (N.fields f s).qualname} at {N.address (N.fields f s).code}>" } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 1 0 none none none none none .modifyCode 0 con).repr) 12 (by decide +kernel) ((q _ _ _ smallF g0 1 0 none none none none none .modifyCode 0 con).repr)
/-- The name is dropped. -/
theorem newImpl_wrong1 : ¬FnLaw { fnFns with newImpl := fun N _ c g _ n2 n3 n4 => newImpl_ N c g none n2 n3 n4 } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 50 40 none (some 15) none none none .modifyCode 0 con).newImpl) 12 (by decide +kernel) ((q _ _ _ smallF g0 50 40 none (some 15) none none none .modifyCode 0 con).newImpl)
/-- The name is the qualified name too. -/
theorem newImpl_wrong2 : ¬FnLaw { fnFns with newImpl := fun N _ c g n1 n2 n3 n4 => do let f ← newImpl_ N c g n1 n2 n3 n4; let _ ← store_ N f fun F => { F with qualname := F.name }; return f } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 50 40 none (some 15) none none none .modifyCode 0 con).newImpl) 12 (by decide +kernel) ((q _ _ _ smallF g0 50 40 none (some 15) none none none .modifyCode 0 con).newImpl)
/-- The closure is not counted. -/
theorem newImpl_wrong3 : ¬FnLaw { fnFns with newImpl := fun N _ c g n1 n2 n3 n4 => newImpl_ { N with nfree := fun _ => (n3.elim 0 fun t => (N.items t).length) } c g n1 n2 n3 n4 } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 50 40 none none none (some 21) none .modifyCode 0 con).newImpl) 12 (by decide +kernel) ((q _ _ _ smallF g0 50 40 none none none (some 21) none .modifyCode 0 con).newImpl)
/-- The cells are not checked. -/
theorem newImpl_wrong4 : ¬FnLaw { fnFns with newImpl := fun N _ c g n1 n2 n3 n4 => newImpl_ { N with isCell := fun _ => true } c g n1 n2 n3 n4 } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 55 40 none none none (some 23) none .modifyCode 0 con).newImpl) 12 (by decide +kernel) ((q _ _ _ smallF g0 55 40 none none none (some 23) none .modifyCode 0 con).newImpl)
/-- The defaults are not checked. -/
theorem newImpl_wrong5 : ¬FnLaw { fnFns with newImpl := fun N _ c g n1 n2 n3 n4 => newImpl_ { N with isTuple := fun _ => true } c g n1 n2 n3 n4 } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 50 40 none none (some 5) none none .modifyCode 0 con).newImpl) 12 (by decide +kernel) ((q _ _ _ smallF g0 50 40 none none (some 5) none none .modifyCode 0 con).newImpl)
/-- No audit event -/
theorem newImpl_wrong6 : ¬FnLaw { fnFns with newImpl := fun N _ c g n1 n2 n3 n4 => newImpl_ { N with audit := fun _ _ _ _ s => (.ok (), s) } c g n1 n2 n3 n4 } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 50 40 none none none none none .modifyCode 0 con).newImpl) 12 (by decide +kernel) ((q _ _ _ smallF g0 50 40 none none none none none .modifyCode 0 con).newImpl)
/-- The keyword defaults are dropped. -/
theorem newImpl_wrong7 : ¬FnLaw { fnFns with newImpl := fun N _ c g n1 n2 n3 _ => newImpl_ N c g n1 n2 n3 none } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 50 40 none none none none (some 41) .modifyCode 0 con).newImpl) 12 (by decide +kernel) ((q _ _ _ smallF g0 50 40 none none none none (some 41) .modifyCode 0 con).newImpl)
/-- The defaults are dropped. -/
theorem newImpl_wrong8 : ¬FnLaw { fnFns with newImpl := fun N _ c g n1 _ n3 n4 => newImpl_ N c g n1 none n3 n4 } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 50 40 none none (some 21) none none .modifyCode 0 con).newImpl) 12 (by decide +kernel) ((q _ _ _ smallF g0 50 40 none none (some 21) none none .modifyCode 0 con).newImpl)
/-- One text for a missing closure -/
theorem newImpl_wrong9 : ¬FnLaw { fnFns with newImpl := fun N _ c g n1 n2 n3 n4 => if n3.isNone = true ∧ N.nfree c ≠ 0 then fail "TypeError" "arg 5 (closure) must be None or tuple" else newImpl_ N c g n1 n2 n3 n4 } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 51 40 none none none none none .modifyCode 0 con).newImpl) 12 (by decide +kernel) ((q _ _ _ smallF g0 51 40 none none none none none .modifyCode 0 con).newImpl)
/-- No type in the text -/
theorem newImpl_wrong10 : ¬FnLaw { fnFns with newImpl := fun N _ c g n1 n2 n3 n4 => newImpl_ { N with typeName := fun _ _ => "object" } c g n1 n2 n3 n4 } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 55 40 none none none (some 23) none .modifyCode 0 con).newImpl) 12 (by decide +kernel) ((q _ _ _ smallF g0 55 40 none none none (some 23) none .modifyCode 0 con).newImpl)
/-- The globals are not checked. -/
theorem verifyStateless_wrong1 : ¬FnLaw { fnFns with verifyStateless := fun N f => verifyStateless_ { N with isDict := fun _ => true } f } := by
  exact fun q => no_law (s := gnull) ((fnLaws _ _ _ smallF gnull 1 0 none none none none none .modifyCode 0 con).verifyStateless) 12 (by decide +kernel) ((q _ _ _ smallF gnull 1 0 none none none none none .modifyCode 0 con).verifyStateless)
/-- Empty defaults are refused. -/
theorem verifyStateless_wrong2 : ¬FnLaw { fnFns with verifyStateless := fun N f => withS fun s => if (N.fields f s).defaults ≠ none then fail "ValueError" "defaults not supported" else verifyStateless_ N f } := by
  exact fun q => no_law (s := (gd 20)) ((fnLaws _ _ _ smallF (gd 20) 1 0 none none none none none .modifyCode 0 con).verifyStateless) 12 (by decide +kernel) ((q _ _ _ smallF (gd 20) 1 0 none none none none none .modifyCode 0 con).verifyStateless)
/-- The closure is not checked. -/
theorem verifyStateless_wrong3 : ¬FnLaw { fnFns with verifyStateless := fun N f => withS fun s => if ((N.fields f s).closure.elim 0 fun t => (N.items t).length) > 0 then return () else verifyStateless_ N f } := by
  exact fun q => no_law (s := gcl) ((fnLaws _ _ _ smallF gcl 1 0 none none none none none .modifyCode 0 con).verifyStateless) 12 (by decide +kernel) ((q _ _ _ smallF gcl 1 0 none none none none none .modifyCode 0 con).verifyStateless)
/-- The code is not checked. -/
theorem verifyStateless_wrong4 : ¬FnLaw { fnFns with verifyStateless := fun N f => verifyStateless_ { N with codeStateless := fun _ _ _ s => (.ok (), s) } f } := by
  exact fun q => no_law (s := g0) ((fnLaws _ _ _ smallF g0 1 0 none none none none none .modifyCode 0 con).verifyStateless) 12 (by decide +kernel) ((q _ _ _ smallF g0 1 0 none none none none none .modifyCode 0 con).verifyStateless)
/-- The keyword defaults are not checked. -/
theorem verifyStateless_wrong5 : ¬FnLaw { fnFns with verifyStateless := fun N f => verifyStateless_ { N with dictLen := fun _ _ => 0 } f } := by
  exact fun q => no_law (s := gkw) ((fnLaws _ _ _ smallF gkw 1 0 none none none none none .modifyCode 0 con).verifyStateless) 12 (by decide +kernel) ((q _ _ _ smallF gkw 1 0 none none none none none .modifyCode 0 con).verifyStateless)
/-- The defaults are not checked. -/
theorem verifyStateless_wrong6 : ¬FnLaw { fnFns with verifyStateless := fun N f => withS fun s => if ((N.fields f s).defaults.elim 0 fun t => (N.items t).length) > 0 then return () else verifyStateless_ N f } := by
  exact fun q => no_law (s := (gd 21)) ((fnLaws _ _ _ smallF (gd 21) 1 0 none none none none none .modifyCode 0 con).verifyStateless) 12 (by decide +kernel) ((q _ _ _ smallF (gd 21) 1 0 none none none none none .modifyCode 0 con).verifyStateless)
end PyLean.CoreLibs.Fnc.Fn

import PyLean.CoreLibs.Tst.Model

/-! What the functions for the start and the end of threads, for their names and for the module _thread do. -/

namespace PyLean.CoreLibs.Tst
open Thn (Mem)
open PyLean.Binary64 (F64)
variable {S : Type}

/-- Calls one after the other whose answers are not looked at -/
def does (W : World S) (l : List Call) (m : Mem S) : Mem S := l.foldl (fun m c => (W.int c m).2) m
def raised (W : World S) (cls text : String) : Mem S → Mem S := does W [.handle (.raise cls text)]
/-- func, args and, if there are any, kwargs -/
def parts (f a k : Obj) : List Obj := if k = 0 then [f, a] else [f, a, k]
def more (m : Mem S) : Mem S := { m with h := { m.h with refs := m.h.refs + 1 } }
/-- The boot state goes away with its reference to the handle, and with the ones to the objects unless the GIL is not held -/
def BootGone (W : World S) (b : Boot) (me : Nat) (dec : Int) (m : Mem S) : Mem S :=
  does W [.freeBoot] (Thn.Dropped W.thn me (if dec = 0 then m else does W ((parts b.func b.args b.kwargs).map .decref) m))
/-- The last steps of a thread: nobody has to wait for it at the shutdown, and it tells that it exits -/
def Leaves (W : World S) (me : Nat) (m : Mem S) : Mem S :=
  Thn.Dropped W.thn me (Thn.exits W.thn (Thn.listed W.thn (fun m => { m with shutdown := Thn.unlisted me m.shutdown }) m))
/-- The function of the thread is called, and an exception of it is reported but for SystemExit -/
def Called (W : World S) (b : Boot) (m : Mem S) : Mem S :=
  let a := W.int (.call b.func b.args b.kwargs) m
  let c := W.int (.matches "SystemExit") a.2
  if a.1 ≠ 0 then does W [.decref a.1.toNat] a.2
  else if c.1 ≠ 0 then does W [.clear] c.2
  else does W [.unraisable "Exception ignored in thread started by %R" b.func] c.2
def Ran (W : World S) (b : Boot) (me : Nat) (m : Mem S) : Mem S :=
  let e := W.int (.mustExit b.ts) (more (does W [.waitReady] m))
  if e.1 ≠ 0 then Leaves W me (BootGone W b me 0 e.2)
  else Leaves W me (does W [.count (-1), .clearThread b.ts, .deleteCurrent b.ts] (BootGone W b me 1 (Called W b (does W [.bind b.ts, .acquire b.ts, .count 1] e.2))))
def Forced (W : World S) (m : Mem S) : Int × Mem S := (0, Thn.marked W.thn 4 (Thn.exits W.thn m))
/-- A start that failed: the handle is done, unless another thread has seen to that -/
def Failed (W : World S) (m : Mem S) : Int × Mem S := (-1, (Thn.Once W.thn (Forced W) m).2)
def StartSays (W : World S) (f a k : Obj) (daemon : Int) (me : Nat) (m : Mem S) : Int × Mem S :=
  let l := Thn.held W.thn m
  let p := W.int .mallocBoot (Thn.freed W.thn { l with h := { l.h with state := 2 } })
  let t := W.int (.newThread (if daemon = 0 then 3 else 6)) p.2
  let e := W.int .occurred (does W [.freeBoot] t.2)
  let b : Boot := ⟨t.1.toNat, f, a, k⟩
  let r := W.start b (more (does W ((parts f a k).map .incref) t.2))
  let n := Thn.held W.thn r.2
  if l.h.state ≠ 1 then (-1, raised W "RuntimeError" "thread already started" (Thn.freed W.thn l))
  else if p.1 = 0 then Failed W (does W [.handle .noMemory] p.2)
  else if t.1 = 0 then Failed W (if e.1 = 0 then does W [.handle .noMemory] e.2 else e.2)
  else if r.1.1 ≠ 0 then Failed W (raised W "RuntimeError" "can't start new thread" (BootGone W b me 1 (does W [.clearThread b.ts, .deleteThread b.ts] r.2)))
  else (0, does W [.ready] (Thn.freed W.thn { n with h := { n.h with ident := r.1.2.1, os := r.1.2.2, hasOs := true, state := 3 } }))
/-- The handle is not in the list for the shutdown when it is put there -/
def Fresh (W : World S) (daemon : Int) (me : Nat) (m : Mem S) : Prop :=
  daemon = 0 → me ∉ (W.int (.handle .headLock) (W.int .interpFinalizing m).2).2.shutdown
def DoStart (W : World S) (f a k : Obj) (daemon : Int) (me : Nat) (m : Mem S) : Int × Mem S :=
  let z := W.int .interpFinalizing m
  let put := Thn.listed W.thn fun m => { m with shutdown := m.shutdown ++ [me] }
  let out := Thn.listed W.thn fun m => { m with shutdown := Thn.unlisted me m.shutdown }
  let r := StartSays W f a k daemon me (if daemon = 0 then put z.2 else z.2)
  if (W.flags m).testBit 10 = false then (-1, raised W "RuntimeError" "thread is not supported for isolated subinterpreters" m)
  else if z.1 ≠ 0 then (-1, raised W "PythonFinalizationError" "can't create new thread at interpreter shutdown" z.2)
  else if 0 ≤ r.1 then (0, r.2)
  else (-1, if daemon = 0 then out r.2 else r.2)
def StartNewSays (W : World S) (module : Obj) (l : List Obj) (me : Nat) (m : Mem S) : Int × Mem S :=
  let m := does W [.moduleState module] m
  if l.length < 2 then (0, raised W "TypeError" s!"start_new_thread expected at least 2 arguments, got {l.length}" m)
  else if 3 < l.length then (0, raised W "TypeError" s!"start_new_thread expected at most 3 arguments, got {l.length}" m)
  else
    let f := l.getD 0 0
    let a := l.getD 1 0
    let k := l.getD 2 0
    let c := W.int (.callable f) m
    let t := W.int (.isTuple a) c.2
    let d := if k = 0 then (1, t.2) else W.int (.isDict k) t.2
    let u := W.int (.audit "_thread.start_new_thread" "OOO" [f, a, if k = 0 then 1 else k]) d.2
    let n := Thn.New W.thn me u.2
    let s := DoStart W f a k 1 me n.2
    if c.1 = 0 then (0, raised W "TypeError" "first arg must be callable" c.2)
    else if t.1 = 0 then (0, raised W "TypeError" "2nd arg must be a tuple" t.2)
    else if d.1 = 0 then (0, raised W "TypeError" "optional 3rd arg must be a dictionary" d.2)
    else if u.1 < 0 then (0, u.2)
    else if n.1 = false then (0, n.2)
    else if s.1 < 0 then (0, Thn.Dropped W.thn me s.2)
    else W.int (.handle (.ofNat (Thn.held W.thn s.2).h.ident)) (Thn.Dropped W.thn me (Thn.freed W.thn (Thn.held W.thn s.2)))
/-- A new _ThreadHandle, or 0 -/
def NewObject (W : World S) (me : Nat) (m : Mem S) : Int × Mem S :=
  let a := Thn.New W.thn me m
  let b := W.int (.handle .alloc) a.2
  if a.1 = false then (0, a.2) else if b.1 = 0 then (0, Thn.Dropped W.thn me b.2) else b
/-- What start_joinable_thread() does before the start: the function, the handle, the flag and an empty tuple, or nothing after an exception -/
def Prepared (W : World S) (module : Obj) (me : Nat) (m : Mem S) : Option (Obj × Obj × Int × Obj) × Mem S :=
  match W.parse (does W [.moduleState module] m) with
  | (none, m) => (none, m)
  | (some (f, o, d), m) =>
    let o := o.getD 1
    let d := d.getD 1
    let c := W.int (.callable f) m
    let t := if o = 1 then (1, c.2) else W.int (.isHandle o) c.2
    let u := W.int (.audit "_thread.start_joinable_thread" "OiO" [f, d, o]) t.2
    let n : Int × Mem S := if o = 1 then NewObject W me u.2 else (o, does W [.incref o] u.2)
    let e := W.int .emptyTuple n.2
    if c.1 = 0 then (none, raised W "TypeError" "thread function must be callable" c.2)
    else if t.1 = 0 then (none, raised W "TypeError" "'handle' must be a _ThreadHandle" t.2)
    else if u.1 < 0 then (none, u.2)
    else if o = 1 ∧ n.1 = 0 then (none, n.2)
    else if e.1 = 0 then (none, e.2)
    else (some (f, n.1.toNat, d, e.1.toNat), e.2)
def JoinableSays (W : World S) (module : Obj) (me : Nat) (m : Mem S) : Int × Mem S :=
  match Prepared W module me m with
  | (none, m) => (0, m)
  | (some (f, o, d, e), m) =>
    let s := DoStart W f e 0 d me m
    if s.1 < 0 then (0, does W [.decref e, .decref o] s.2) else (o, does W [.decref e] s.2)
def JoinableFresh (W : World S) (module : Obj) (me : Nat) (m : Mem S) : Prop :=
  match Prepared W module me m with
  | (none, _) => True
  | (some (_, _, d, _), m) => Fresh W d me m
def MakeSays (W : World S) (module o : Obj) (me : Nat) (m : Mem S) : Int × Mem S :=
  let t := W.int (.isInt o) (does W [.moduleState module] m)
  let n := W.int (.asULL o) t.2
  let e := W.int .occurred n.2
  let a := NewObject W me e.2
  let l := Thn.held W.thn a.2
  if t.1 = 0 then (0, raised W "TypeError" "ident must be an integer" t.2)
  else if e.1 ≠ 0 then (0, e.2)
  else if a.1 = 0 then (0, a.2)
  else (a.1, Thn.freed W.thn { l with h := { l.h with ident := n.1.toNat, state := 3 } })
def SetNameSays (W : World S) (o : Obj) (m : Mem S) : Int × Mem S :=
  match W.encode o (W.encoding m) "replace" m with
  | (none, m) => (0, m)
  | (some (e, b), m) =>
    let long := 15 < b.length
    let c : Int × Mem S := if long then W.int (.newBytes (b.take 15)) m else (e, m)
    let k := if long then does W [.decref e] c.2 else c.2
    let r := W.int (.setName ((b.take 15).takeWhile (· ≠ 0))) k
    let d := does W [.decref c.1.toNat] r.2
    if long ∧ c.1 = 0 then (0, k) else if r.1 = 0 then (1, d) else W.int (.fromErrno r.1) d

/-- The first handle of the list that is not the one of this thread, with a reference; the handles behind it are not asked for. The mutex of the runtime is held all the time. -/
def Other (W : World S) (mine : Int) (m : Mem S) : Option Nat × Mem S :=
  let m := (W.int (.handle .headLock) m).2
  let r := m.shutdown.foldl (fun (r : Option Nat × Mem S) i =>
    let a := W.int (.identOf i) r.2
    if r.1.isSome then r else if a.1 = mine then (none, a.2) else (some i, (W.int (.increfOf i) a.2).2)) (none, m)
  (r.1, (W.int (.handle .headUnlock) r.2).2)
/-- The waits end with this answer: None, 1, when there is no other handle any more, or 0 for the exception of a wait. -/
inductive Drained (W : World S) (mine : Int) : Mem S → Int × Mem S → Prop
  | over {m n} : Other W mine m = (none, n) → Drained W mine m (1, n)
  | broken {m i n} : Other W mine m = (some i, n) → (W.int (.joinOf i (-1)) n).1 < 0 → Drained W mine m (0, (W.int (.decrefOf i) (W.int (.joinOf i (-1)) n).2).2)
  | again {m i n q} : Other W mine m = (some i, n) → 0 ≤ (W.int (.joinOf i (-1)) n).1 → Drained W mine (W.int (.decrefOf i) (W.int (.joinOf i (-1)) n).2).2 q → Drained W mine m q

/-- Steps until one of them fails -/
def Goes (l : List (Mem (St S) → Bool × Mem (St S))) (m : Mem (St S)) : Int × Mem (St S) :=
  l.foldl (fun r f => if r.1 < 0 then r else (if (f r.2).1 then 0 else -1, (f r.2).2)) (0, m)
def tells (W : World (St S)) (c : Types → Call) (m : Mem (St S)) : Bool × Mem (St S) :=
  let r := W.int (c m.rest.t) m
  (decide (0 ≤ r.1), r.2)
/-- A type is made and stored, also when it is NULL -/
def keeps (W : World (St S)) (c : Call) (put : Types → Obj → Types) (m : Mem (St S)) : Bool × Mem (St S) :=
  let r := W.int c m
  (decide (r.1 ≠ 0), { r.2 with rest := { r.2.rest with t := put r.2.rest.t r.1.toNat } })
def ExecSays (W : World (St S)) (module : Obj) (m : Mem (St S)) : Int × Mem (St S) :=
  let d := W.int (.getDict module) (does W [.moduleState module] m)
  let D := d.1.toNat
  Goes [
    keeps W (.typeFromSpec "_thread._ThreadHandle") ({ · with threadHandle := · }),
    tells W fun t => .dictSet D "_ThreadHandle" t.threadHandle,
    keeps W (.typeFromModule module "_thread.lock") ({ · with lock := · }),
    tells W fun t => .addType module t.lock,
    tells W fun t => .dictSet D "LockType" t.lock,
    keeps W (.typeFromModule module "_thread.RLock") ({ · with rlock := · }),
    tells W fun t => .addType module t.rlock,
    keeps W (.typeFromSpec "_thread._localdummy") ({ · with localDummy := · }),
    keeps W (.typeFromModule module "_thread._local") ({ · with local_ := · }),
    tells W fun t => .addType module t.local_,
    tells W fun _ => .dictSet D "error" 3,
    keeps W (.newStruct "_thread._ExceptHookArgs") ({ · with excepthook := · }),
    tells W fun t => .addType module t.excepthook,
    (fun m => let f := W.int (.float (F64.ofInt 9223372036)) m; tells W (fun _ => .add module "TIMEOUT_MAX" f.1.toNat) f.2),
    (fun m => (true, { m with shutdown := [] })),
    tells W fun _ => .addInt module "_NAME_MAXLEN" 15] (does W [.initThread] d.2)
/-- A type of the state is NULL before its reference is given back. -/
def drops (W : World (St S)) (get : Types → Obj) (zero : Types → Types) (m : Mem (St S)) : Mem (St S) :=
  if get m.rest.t = 0 then m else does W [.decref (get m.rest.t)] { m with rest := { m.rest with t := zero m.rest.t } }
def ClearSays (W : World (St S)) (module : Obj) (m : Mem (St S)) : Mem (St S) :=
  Thn.listed W.thn (fun m => { m with shutdown := [] }) <|
  drops W Types.threadHandle ({ · with threadHandle := 0 }) <|
  drops W Types.localDummy ({ · with localDummy := 0 }) <|
  drops W Types.local_ ({ · with local_ := 0 }) <|
  drops W Types.rlock ({ · with rlock := 0 }) <|
  drops W Types.lock ({ · with lock := 0 }) <|
  drops W Types.excepthook ({ · with excepthook := 0 }) <|
  does W [.moduleState module] m

structure Fns (S : Type) where
  bootFree : World S → Boot → Nat → Int → Mem S → Mem S
  run : World S → Boot → Nat → Mem S → Mem S
  force : World S → Mem S → Int × Mem S
  start : World S → Obj → Obj → Obj → Int → Nat → Mem S → Int × Mem S
  doStart : World S → Obj → Obj → Obj → Int → Nat → Mem S → Int × Mem S
  startNew : World S → Obj → List Obj → Nat → Mem S → Int × Mem S
  joinable : World S → Obj → Nat → Mem S → Int × Mem S
  make : World S → Obj → Obj → Nat → Mem S → Int × Mem S
  getName : World S → Mem S → Int × Mem S
  setName : World S → Obj → Mem S → Int × Mem S
  shutdown : World S → Nat → Obj → Mem S → Option (Int × Mem S)
  exec : World (St S) → Obj → Mem (St S) → Int × Mem (St S)
  clear : World (St S) → Obj → Mem (St S) → Int × Mem (St S)
  free : World (St S) → Obj → Mem (St S) → Mem (St S)
  init : World S → Mem S → Int × Mem S
def fns : Fns S := ⟨Tst.bootFree, threadRun, forceDone, handleStart, Tst.doStart, Tst.startNew, startJoinable, makeHandle, Tst.getName, Tst.setName, Tst.shutdown, Tst.exec, Tst.clear, Tst.free, Tst.init⟩

structure Law (F : Fns S) : Prop where
  bootFree : ∀ W b me d m, F.bootFree W b me d m = BootGone W b me d m
  run : ∀ W b me m, F.run W b me m = Ran W b me m
  force : ∀ W m, F.force W m = Forced W m
  start : ∀ W f a k d me m, F.start W f a k d me m = StartSays W f a k d me m
  doStart : ∀ W f a k d me m, Fresh W d me m → F.doStart W f a k d me m = DoStart W f a k d me m
  startNew : ∀ W mod l me m, F.startNew W mod l me m = StartNewSays W mod l me m
  joinable : ∀ W mod me m, JoinableFresh W mod me m → F.joinable W mod me m = JoinableSays W mod me m
  make : ∀ W mod o me m, F.make W mod o me m = MakeSays W mod o me m
  getName : ∀ W m, F.getName W m =
    let a := W.getName m
    W.int (if a.1.1 = 0 then .decodeFs a.1.2 else .fromErrno a.1.1) a.2
  setName : ∀ W o m, F.setName W o m = SetNameSays W o m
  shutdown : ∀ W mod m r, (∃ n, F.shutdown W n mod m = some r) ↔
    Drained W (W.int (.handle .myIdent) m).1 (does W [.moduleState mod] (W.int (.handle .myIdent) m).2) r
  exec : ∀ W mod m, F.exec W mod m = ExecSays W mod m
  clear : ∀ W mod m, F.clear W mod m = (0, ClearSays W mod m)
  free : ∀ W mod m, F.free W mod m = ClearSays W mod m
  init : ∀ W m, F.init W m = W.int (.moduleDef "_thread") m

end PyLean.CoreLibs.Tst

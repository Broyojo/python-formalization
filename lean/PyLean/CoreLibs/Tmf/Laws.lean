import PyLean.CoreLibs.Tmf.Model

/-! What the small functions of _thread do. -/

namespace PyLean.CoreLibs.Tmf
variable {S : Type}

/-- Steps that are done one after the other until one answers below 0 -/
def steps : List (S → Int × S) → S → Int × S
  | [], s => (0, s)
  | f :: fs, s => if (f s).1 < 0 then (-1, (f s).2) else steps fs (f s).2
def nameless (W : World S) (file : Obj) (s : S) : Int × S :=
  let a := W.obj .myIdent s
  let b := W.obj (.format a.1) a.2
  if b.1 = 0 then W.int (.writeText "<failed to get thread name>" file) (W.act .clear b.2) else W.int (.writeStr b.1 file) b.2
def named (W : World S) (file thread : Obj) (s : S) : Int × S :=
  let a := W.find (.optionalAttr thread "name") s
  if thread = 1 then nameless W file s
  else if a.1.1 < 0 then (-1, a.2)
  else if a.1.2 = 0 then nameless W file a.2
  else W.int (.writeStr a.1.2 file) a.2
def Report (W : World S) (file type value tb thread : Obj) : S → Int × S :=
  steps [W.int (.writeText "Exception in thread " file), named W file thread, W.int (.writeText ":\n" file),
    fun s => (0, W.act (.display file type value tb) s), W.int (.flush file)]
/-- The file of the report: NULL for an exception, None for no report -/
def target (W : World S) (thread : Obj) (s : S) : Obj × S :=
  let a := W.find .stderr s
  if a.1.1 < 0 then (0, a.2)
  else if 1 < a.1.2 then (a.1.2, a.2)
  else if thread = 1 then (1, a.2)
  else W.obj (.attr thread "_stderr") a.2

structure Fns (S : Type) where
  state : World S → Obj → S → Obj × S
  byCls : World S → Obj → S → Obj × S
  daemon : World S → S → Bool × S
  exit : World S → S → Obj × S
  interrupt : World S → S → Obj × S
  lock : World S → Obj → S → Obj × S
  ident : World S → S → Obj × S
  native : World S → S → Obj × S
  count : World S → S → Obj × S
  stack : World S → S → Obj × S
  isMain : World S → S → Bool × S
  mainIdent : World S → S → Obj × S
  file : World S → Obj → Obj → Obj → Obj → Obj → S → Int × S
  hook : World S → Bool → Obj → Obj → Obj → Obj → S → Obj × S
def fns : Fns S := ⟨getState, getStateByCls, daemonAllowed, exitThread, interruptMain, allocateLock, getIdent, getNativeId, countThreads, stackSize, Tmf.isMain, Tmf.mainIdent, hookFile, excepthook⟩

structure Law (F : Fns S) : Prop where
  state : ∀ W m s, F.state W m s = W.obj (.moduleState m) s
  byCls : ∀ W c s, F.byCls W c s =
    let a := W.obj (.moduleOf c) s
    if a.1 = 0 then a else W.obj (.moduleState a.1) a.2
  /-- Bit 11 of the flags -/
  daemon : ∀ W s, F.daemon W s = ((W.flags s).testBit 11, s)
  exit : ∀ W s, F.exit W s = (0, W.act (.raiseNone "SystemExit") s)
  interrupt : ∀ W s, F.interrupt W s =
    let a := W.parse (.parse "|i:signum") s
    let b := W.int (.interrupt (match a.1 with | some (some n) => n | _ => 2)) a.2
    if a.1 = none then (0, a.2)
    else if b.1 = 0 then (1, b.2) else (0, W.act (.raise "ValueError" "signal number out of range") b.2)
  lock : ∀ W m s, F.lock W m s = W.obj (.newLock (W.obj (.moduleState m) s).1) (W.obj (.moduleState m) s).2
  ident : ∀ W s, F.ident W s =
    let a := W.obj .myIdent s
    if a.1 = 2 ^ 64 - 1 then (0, W.act (.raise "RuntimeError" "no current thread ident") a.2) else W.obj (.ofNat a.1) a.2
  native : ∀ W s, F.native W s = W.obj (.ofNat (W.obj .nativeId s).1) (W.obj .nativeId s).2
  count : ∀ W s, F.count W s = W.obj (.ofInt (W.count s)) s
  stack : ∀ W s, F.stack W s =
    let a := W.parse (.parse "|n:stack_size") s
    let n := match a.1 with | some (some n) => n | _ => 0
    let b := W.int .getStack a.2
    let c := W.int (.setStack n) b.2
    if a.1 = none then (0, a.2)
    else if n < 53248 ∧ n ≠ 0 then (0, W.act (.raise "ValueError" "size must be at least 53248 bytes") a.2)
    else if c.1 = -1 then (0, W.act (.raise "ValueError" s!"size not valid: {n} bytes") c.2)
    else if c.1 = -2 then (0, W.act (.raise "RuntimeError" "setting stack size not supported") c.2)
    else W.obj (.ofInt b.1) c.2
  isMain : ∀ W s, F.isMain W s = (W.main s, s)
  mainIdent : ∀ W s, F.mainIdent W s = W.obj (.ofNat (W.mainThread s)) s
  file : ∀ W f t v b th s, F.file W f t v b th s = Report W f t v b th s
  hook : ∀ W right t v b th s, F.hook W right t v b th s =
    let a := target W th s
    let r := Report W a.1 t v b th a.2
    if right = false then (0, W.act (.raise "TypeError" "_thread.excepthook argument type must be ExceptHookArgs") s)
    else if t = 2 then (1, s)
    else if a.1 ≤ 1 then a
    else (if r.1 < 0 then 0 else 1, r.2)

end PyLean.CoreLibs.Tmf

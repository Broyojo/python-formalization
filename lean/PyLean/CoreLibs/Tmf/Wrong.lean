import PyLean.CoreLibs.Tmf.Proofs

/-! Wrong functions that the laws of the small functions of _thread refute. -/

namespace PyLean.CoreLibs.Tmf
set_option maxRecDepth 20000

/-- A world that writes down the calls. The argument of a call, the answers and the interpreter are given; without an answer an int is 0, an object 50 and an attribute 60. -/
abbrev L := List Call
def w (arg : Option (Option Int)) (ints : Call → Int) (objs : Call → Obj) (finds : Call → Int × Obj) (flags : Nat := 2048) : World L where
  int c s := (ints c, c :: s)
  obj c s := (objs c, c :: s)
  parse c s := (arg, c :: s)
  find c s := (finds c, c :: s)
  act c s := c :: s
  flags _ := flags
  count _ := 3
  main _ := true
  mainThread _ := 70
def i0 : Call → Int := fun _ => 0
def o0 : Call → Obj := fun _ => 50
def f0 : Call → Int × Obj := fun _ => (1, 60)
def W0 := w (some none) i0 o0 f0
def WA (n : Int) := w (some (some n)) i0 o0 f0
def WN := w none i0 o0 f0
/-- Each int is this one, or each object, or what is looked for -/
def WI (n : Int) := w (some none) (fun _ => n) o0 f0
def WO (n : Obj) := w (some none) i0 (fun _ => n) f0
def WF (r : Int) (n : Obj) := w (some none) i0 o0 fun _ => (r, n)
/-- sys.stderr is this, and the attribute _stderr that -/
def WE (r : Int) (n m : Obj) := w (some none) i0 (fun c => match c with | .attr .. => m | _ => 50) fun c => match c with | .stderr => (r, n) | _ => (1, 60)
def noFlush := w (some none) (fun c => match c with | .flush _ => -1 | _ => 0) o0 f0
def flagged (n : Nat) := w (some none) i0 o0 f0 n
abbrev F0 : Fns L := fns

theorem state_wrong1 : ¬ Law { F0 with state := fun _ m s => (m, s) } := fun q => absurd (q.state W0 9 []) (by decide +kernel)
theorem state_wrong2 : ¬ Law { F0 with state := fun W m s => W.obj (.moduleOf m) s } := fun q => absurd (q.state W0 9 []) (by decide +kernel)
theorem state_wrong3 : ¬ Law { F0 with state := fun W _ s => W.obj (.moduleState 1) s } := fun q => absurd (q.state W0 9 []) (by decide +kernel)
theorem byCls_wrong1 : ¬ Law { F0 with byCls := fun W c s => getState W c s } := fun q => absurd (q.byCls W0 9 []) (by decide +kernel)
theorem byCls_wrong2 : ¬ Law { F0 with byCls := fun W c s => W.obj (.moduleOf c) s } := fun q => absurd (q.byCls W0 9 []) (by decide +kernel)
theorem byCls_wrong3 : ¬ Law { F0 with byCls := fun W c s => getState W (W.obj (.moduleOf c) s).1 (W.obj (.moduleOf c) s).2 } := fun q => absurd (q.byCls (WO 0) 9 []) (by decide +kernel)
theorem daemon_wrong1 : ¬ Law { F0 with daemon := fun _ s => (true, s) } := fun q => absurd (q.daemon (flagged 1024) []) (by decide +kernel)
theorem daemon_wrong2 : ¬ Law { F0 with daemon := fun W s => (W.flags s ≠ 0, s) } := fun q => absurd (q.daemon (flagged 1024) []) (by decide +kernel)
theorem daemon_wrong3 : ¬ Law { F0 with daemon := fun W s => (W.flags s = 2048, s) } := fun q => absurd (q.daemon (flagged 6144) []) (by decide +kernel)
theorem daemon_wrong4 : ¬ Law { F0 with daemon := fun W s => (W.flags s ≥ 2048, s) } := fun q => absurd (q.daemon (flagged 4096) []) (by decide +kernel)
theorem exit_wrong1 : ¬ Law { F0 with exit := fun _ s => (1, s) } := fun q => absurd (q.exit W0 []) (by decide +kernel)
theorem exit_wrong2 : ¬ Law { F0 with exit := fun W s => (0, W.act (.raise "SystemExit" "") s) } := fun q => absurd (q.exit W0 []) (by decide +kernel)
theorem exit_wrong3 : ¬ Law { F0 with exit := fun W s => (1, W.act (.raiseNone "SystemExit") s) } := fun q => absurd (q.exit W0 []) (by decide +kernel)
theorem interrupt_wrong1 : ¬ Law { F0 with interrupt := fun W s => interruptMain { W with parse := fun c s => (some none, (W.parse c s).2) } s } := fun q => absurd (q.interrupt (WA 15) []) (by decide +kernel)
theorem interrupt_wrong2 : ¬ Law { F0 with interrupt := fun W s => interruptMain { W with parse := fun c s => ((W.parse c s).1.map fun o => some (o.getD 15), (W.parse c s).2) } s } := fun q => absurd (q.interrupt W0 []) (by decide +kernel)
theorem interrupt_wrong3 : ¬ Law { F0 with interrupt := fun W s => (1, (interruptMain W s).2) } := fun q => absurd (q.interrupt (WI (-1)) []) (by decide +kernel)
theorem interrupt_wrong4 : ¬ Law { F0 with interrupt := fun W s => interruptMain { W with parse := fun c s => (some ((W.parse c s).1.getD none), (W.parse c s).2) } s } := fun q => absurd (q.interrupt WN []) (by decide +kernel)
theorem interrupt_wrong5 : ¬ Law { F0 with interrupt := fun W s => interruptMain { W with act := fun _ s => s } s } := fun q => absurd (q.interrupt (WI 1) []) (by decide +kernel)
theorem lock_wrong1 : ¬ Law { F0 with lock := fun W m s => W.obj (.newLock m) s } := fun q => absurd (q.lock W0 9 []) (by decide +kernel)
theorem lock_wrong2 : ¬ Law { F0 with lock := fun W m s => (1, (allocateLock W m s).2) } := fun q => absurd (q.lock W0 9 []) (by decide +kernel)
theorem lock_wrong3 : ¬ Law { F0 with lock := fun W m s => W.obj (.newLock m) (W.obj (.moduleState m) s).2 } := fun q => absurd (q.lock W0 9 []) (by decide +kernel)
theorem ident_wrong1 : ¬ Law { F0 with ident := fun W s => W.obj (.ofNat (W.obj .myIdent s).1) (W.obj .myIdent s).2 } := fun q => absurd (q.ident (WO (2 ^ 64 - 1)) []) (by decide +kernel)
theorem ident_wrong2 : ¬ Law { F0 with ident := fun W s => W.obj .myIdent s } := fun q => absurd (q.ident W0 []) (by decide +kernel)
theorem ident_wrong3 : ¬ Law { F0 with ident := fun W s => if (W.obj .myIdent s).1 = 0 then (0, s) else getIdent W s } := fun q => absurd (q.ident (WO 0) []) (by decide +kernel)
theorem ident_wrong4 : ¬ Law { F0 with ident := fun W s => getNativeId W s } := fun q => absurd (q.ident W0 []) (by decide +kernel)
theorem native_wrong1 : ¬ Law { F0 with native := fun W s => getIdent W s } := fun q => absurd (q.native W0 []) (by decide +kernel)
theorem native_wrong2 : ¬ Law { F0 with native := fun W s => W.obj .nativeId s } := fun q => absurd (q.native W0 []) (by decide +kernel)
theorem native_wrong3 : ¬ Law { F0 with native := fun W s => W.obj (.ofNat 1) (W.obj .nativeId s).2 } := fun q => absurd (q.native W0 []) (by decide +kernel)
theorem count_wrong1 : ¬ Law { F0 with count := fun W s => W.obj (.ofInt (W.count s + 1)) s } := fun q => absurd (q.count W0 []) (by decide +kernel)
theorem count_wrong2 : ¬ Law { F0 with count := fun W s => W.obj (.ofInt 0) s } := fun q => absurd (q.count W0 []) (by decide +kernel)
theorem count_wrong3 : ¬ Law { F0 with count := fun W s => ((W.count s).toNat, s) } := fun q => absurd (q.count W0 []) (by decide +kernel)
theorem stack_wrong1 : ¬ Law { F0 with stack := fun W s => W.obj (.ofInt (W.int .getStack s).1) (W.int .getStack s).2 } := fun q => absurd (q.stack W0 []) (by decide +kernel)
theorem stack_wrong2 : ¬ Law { F0 with stack := fun W s => stackSize { W with int := fun c s => match c with | .getStack => (1, (W.int c s).2) | c => W.int c s } s } := fun q => absurd (q.stack W0 []) (by decide +kernel)
theorem stack_wrong3 : ¬ Law { F0 with stack := fun W s => stackSize { W with parse := fun c s => ((W.parse c s).1.map fun _ => none, (W.parse c s).2) } s } := fun q => absurd (q.stack (WA 53248) []) (by decide +kernel)
theorem stack_wrong4 : ¬ Law { F0 with stack := fun W s => stackSize { W with parse := fun c s => ((W.parse c s).1.map fun o => o.map fun n => if n = 5 then 60000 else n, (W.parse c s).2) } s } := fun q => absurd (q.stack (WA 5) []) (by decide +kernel)
theorem stack_wrong5 : ¬ Law { F0 with stack := fun W s => stackSize { W with int := fun c s => (if (W.int c s).1 < 0 then 0 else (W.int c s).1, (W.int c s).2) } s } := fun q => absurd (q.stack (WI (-1)) []) (by decide +kernel)
theorem stack_wrong6 : ¬ Law { F0 with stack := fun W s => stackSize { W with int := fun c s => (if (W.int c s).1 = -2 then -1 else (W.int c s).1, (W.int c s).2) } s } := fun q => absurd (q.stack (WI (-2)) []) (by decide +kernel)
theorem isMain_wrong1 : ¬ Law { F0 with isMain := fun _ s => (false, s) } := fun q => absurd (q.isMain W0 []) (by decide +kernel)
theorem isMain_wrong2 : ¬ Law { F0 with isMain := fun W s => (!W.main s, s) } := fun q => absurd (q.isMain W0 []) (by decide +kernel)
theorem isMain_wrong3 : ¬ Law { F0 with isMain := fun _ s => (true, s) } := fun q => absurd (q.isMain { W0 with main := fun _ => false } []) (by decide +kernel)
theorem mainIdent_wrong1 : ¬ Law { F0 with mainIdent := fun W s => W.obj .myIdent s } := fun q => absurd (q.mainIdent W0 []) (by decide +kernel)
theorem mainIdent_wrong2 : ¬ Law { F0 with mainIdent := fun W s => (W.mainThread s, s) } := fun q => absurd (q.mainIdent W0 []) (by decide +kernel)
theorem mainIdent_wrong3 : ¬ Law { F0 with mainIdent := fun W s => W.obj (.ofNat 0) s } := fun q => absurd (q.mainIdent W0 []) (by decide +kernel)
theorem file_wrong1 : ¬ Law { F0 with file := fun W f t v b _ s => hookFile W f t v b 1 s } := fun q => absurd (q.file W0 5 6 7 8 9 []) (by decide +kernel)
theorem file_wrong2 : ¬ Law { F0 with file := fun W f t v b th s => hookFile W f t v b (if th = 1 then 9 else th) s } := fun q => absurd (q.file W0 5 6 7 8 1 []) (by decide +kernel)
theorem file_wrong3 : ¬ Law { F0 with file := fun W f t v b th s => (0, (hookFile W f t v b th s).2) } := fun q => absurd (q.file noFlush 5 6 7 8 9 []) (by decide +kernel)
theorem file_wrong4 : ¬ Law { F0 with file := fun W f t v b th s => hookFile W f v t b th s } := fun q => absurd (q.file W0 5 6 7 8 9 []) (by decide +kernel)
theorem file_wrong5 : ¬ Law { F0 with file := fun W f t v b th s => hookFile { W with find := fun c s => ((1, 60), (W.find c s).2) } f t v b th s } := fun q => absurd (q.file (WF 0 0) 5 6 7 8 9 []) (by decide +kernel)
theorem file_wrong6 : ¬ Law { F0 with file := fun W f t v b th s => hookFile { W with act := fun c s => match c with | .clear => s | c => W.act c s } f t v b th s } := fun q => absurd (q.file (WO 0) 5 6 7 8 1 []) (by decide +kernel)
theorem file_wrong7 : ¬ Law { F0 with file := fun W f t v b th s => hookFile { W with find := fun c s => ((0, 0), (W.find c s).2) } f t v b th s } := fun q => absurd (q.file (WF (-1) 0) 5 6 7 8 9 []) (by decide +kernel)
theorem hook_wrong1 : ¬ Law { F0 with hook := fun W _ t v b th s => excepthook W true t v b th s } := fun q => absurd (q.hook (W0) false 6 7 8 9 []) (by decide +kernel)
theorem hook_wrong2 : ¬ Law { F0 with hook := fun W r t v b th s => excepthook W r (if t = 2 then 3 else t) v b th s } := fun q => absurd (q.hook (W0) true 2 7 8 9 []) (by decide +kernel)
theorem hook_wrong3 : ¬ Law { F0 with hook := fun W r t v b _ s => excepthook W r t v b 1 s } := fun q => absurd (q.hook (WE 1 1 70) true 6 7 8 9 []) (by decide +kernel)
theorem hook_wrong4 : ¬ Law { F0 with hook := fun W r t v b th s => excepthook { W with find := fun c s => if c = .stderr then ((0, 0), (W.find c s).2) else W.find c s } r t v b th s } := fun q => absurd (q.hook (WE (-1) 0 70) true 6 7 8 9 []) (by decide +kernel)
theorem hook_wrong5 : ¬ Law { F0 with hook := fun W r t v b th s => (1, (excepthook W r t v b th s).2) } := fun q => absurd (q.hook (noFlush) true 6 7 8 9 []) (by decide +kernel)
theorem hook_wrong6 : ¬ Law { F0 with hook := fun W r t v b th s => (1, (excepthook W r t v b th s).2) } := fun q => absurd (q.hook (WE 0 0 0) true 6 7 8 9 []) (by decide +kernel)
theorem hook_wrong7 : ¬ Law { F0 with hook := fun W r t v b th s => if r ∧ t ≠ 2 ∧ (W.find .stderr s).1.2 = 1 then (1, (W.find .stderr s).2) else excepthook W r t v b th s } := fun q => absurd (q.hook (WE 1 1 70) true 6 7 8 9 []) (by decide +kernel)
theorem hook_wrong8 : ¬ Law { F0 with hook := fun W r t v b th s => excepthook { W with find := fun c s => if c = .stderr then ((1, 70), (W.find c s).2) else W.find c s } r t v b th s } := fun q => absurd (q.hook (WE 0 0 1) true 6 7 8 9 []) (by decide +kernel)

end PyLean.CoreLibs.Tmf

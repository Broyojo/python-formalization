import PyLean.CoreLibs.Pex.Model

/-! What the functions of Python/pythonrun.c:601-1233 do (CPython 3.15.2). `r` is always the answer with the state that is left. `s.clear` is s without the exception that was set; `does W e s` is s after the effect e; `quiet` takes a call whose failure is cleared. -/

namespace PyLean.CoreLibs.Pex

section
variable {O S : Type}
/-- After a call that works or fails -/
def Ok (c : Bool × St O S) (fails next : St O S → Prop) : Prop := (c.1 = false → fails c.2) ∧ (c.1 = true → next c.2)
/-- After a call that gives something or NULL -/
def Then {A : Type} (c : Option A × St O S) (fails : St O S → Prop) (next : A → St O S → Prop) : Prop := (c.1 = none → fails c.2) ∧ ∀ a, c.1 = some a → next a c.2
/-- After a look for something -/
def Look (c : Got O × St O S) (fails missing : St O S → Prop) (next : O → St O S → Prop) : Prop := (c.1 = .bad → fails c.2) ∧ (c.1 = .missing → missing c.2) ∧ ∀ a, c.1 = .found a → next a c.2
/-- After a function that gives a number below 0 for a failure -/
def After (c : Int × St O S) (fails next : St O S → Prop) : Prop := (c.1 < 0 → fails c.2) ∧ (0 ≤ c.1 → next c.2)
/-- Calls one after the other; the first one that fails ends this with -1 and its exception, and after the last one the answer is 0. -/
def Steps (W : World O S) (r : Int × St O S) : List (Try O) → St O S → Prop
  | [], s => r = (0, s)
  | t :: l, s => Ok (W.try_ t s) (fun s => r = (-1, s)) (Steps W r l)
end

structure Fns where
  parse : ∀ {O S : Type} [DecidableEq O], World O S → O → St O S → (Int × Option Int) × St O S
  handle : ∀ {O S : Type} [DecidableEq O], World O S → St O S → (Int × Option Int) × St O S
  exit : ∀ {O S : Type} [DecidableEq O], World O S → St O S → End × St O S
  invalid : ∀ {O S : Type} [DecidableEq O], World O S → O → O → St O S → Int × St O S
  traceback : ∀ {O S : Type} [DecidableEq O], World O S → O → O → St O S → Int × St O S
  fileLine : ∀ {O S : Type} [DecidableEq O], World O S → O → O → St O S → Int × St O S
  message : ∀ {O S : Type} [DecidableEq O], World O S → O → O → O → St O S → Int × St O S
  print : ∀ {O S : Type} [DecidableEq O], World O S → O → O → St O S → Int × St O S
  chained : ∀ {O S : Type} [DecidableEq O], World O S → Rec O S → O → O → Str → Str → St O S → Int × St O S
  seen : ∀ {O S : Type} [DecidableEq O], World O S → O → St O S → Bool × St O S
  causeContext : ∀ {O S : Type} [DecidableEq O], World O S → Rec O S → O → O → St O S → Int × St O S
  recursive : ∀ {O S : Type} [DecidableEq O], World O S → Rec O S → O → O → St O S → Int × St O S
  run : ∀ {O S : Type} [DecidableEq O], World O S → Rec O S → Nat → Rec O S
  display : ∀ {O S : Type} [DecidableEq O], World O S → Rec O S → O → Option O → O → Option O → St O S → St O S
  pyDisplay : ∀ {O S : Type} [DecidableEq O], World O S → Rec O S → Option O → O → Option O → St O S → St O S
  displayExc : ∀ {O S : Type} [DecidableEq O], World O S → Rec O S → O → O → St O S → St O S
  pyDisplayExc : ∀ {O S : Type} [DecidableEq O], World O S → Rec O S → O → St O S → St O S
  printEx : ∀ {O S : Type} [DecidableEq O], World O S → Rec O S → Int → St O S → End × St O S
  pyPrintEx : ∀ {O S : Type} [DecidableEq O], World O S → Rec O S → Int → St O S → End × St O S
  print1 : ∀ {O S : Type} [DecidableEq O], World O S → Rec O S → St O S → End × St O S
  pyPrint : ∀ {O S : Type} [DecidableEq O], World O S → Rec O S → St O S → End × St O S
def fns : Fns := ⟨parse_, handle_, exit_, invalid_, traceback_, fileLine_, message_, print_, chained_, seen_, causeContext_, recursive_, run_, display_, pyDisplay_, displayExc_, pyDisplayExc_, printEx_, pyPrintEx_, print1_, pyPrint_⟩

section
variable {O S : Type} [DecidableEq O] (F : Fns) (W : World O S)
/-- parse_exit_code(): an int gives its last 32 bits as a number with a sign, and -1 when it has no 64 bits; None gives 0. An exception that is set when the number is -1 is cleared, as if it came from the conversion. -/
def ParseSays (code : O) (s : St O S) (r : (Int × Option Int) × St O S) : Prop :=
  (∀ i, W.intOf code = some i → (i < -2 ^ 63 ∨ 2 ^ 63 ≤ i → r = ((1, some (-1)), s.clear)) ∧
    ∀ k c : Int, i = 2 ^ 32 * k + c → -2 ^ 31 ≤ c → c < 2 ^ 31 → -2 ^ 63 ≤ i → i < 2 ^ 63 → (c = -1 ∧ s.exc ≠ none → r = ((1, some (-1)), s.clear)) ∧ (c ≠ -1 ∨ s.exc = none → r = ((1, some c), s))) ∧
  (W.intOf code = none → (code = W.none_ → r = ((1, some 0), s)) ∧ (code ≠ W.none_ → r = ((0, none), s)))
/-- The end for a code that is no number: v goes to sys.stderr, or to the stderr of C when sys.stderr is missing or None, then "\n", and the exit code is 1. No failure is told. -/
def ShowSays (v : O) (s : St O S) (r : (Int × Option Int) × St O S) : Prop :=
  let ends (s : St O S) : Prop := r = ((1, some 1), does W (.sysStderr (u "\n")) s)
  let toC (s : St O S) : Prop := Ok (W.try_ (.print v) s) (fun s => ends (does W .flushStderr s.clear)) fun s => ends (does W .flushStderr s)
  Look (W.look (.sys (u "stderr")) s) (fun s => ends s.clear) toC fun f s =>
    (f = W.none_ → toC s) ∧ (f ≠ W.none_ → Ok (W.try_ (.write (.obj v) f) s) (fun s => ends s.clear) ends)
/-- _Py_HandleSystemExitAndKeyboardInterrupt(): what is no SystemExit stays set. -/
def HandleSays (s : St O S) (r : (Int × Option Int) × St O S) : Prop :=
  (s.exc = none → r = ((0, none), s)) ∧ ∀ e, s.exc = some e →
    (W.isA .keyboardInterrupt e = true → r = ((0, none), { s with interrupted := true })) ∧ (W.isA .keyboardInterrupt e = false →
      (W.inspect s.out = true ∨ W.isA .systemExit e = false → r = ((0, none), s)) ∧ (W.inspect s.out = false ∧ W.isA .systemExit e = true →
        Then (W.call (.attr e (u "code")) (does W .flushStdout s).clear) (fun s => ShowSays W e s.clear r) fun c s =>
          ((F.parse W c s).1.1 ≠ 0 → r = F.parse W c s) ∧ ((F.parse W c s).1.1 = 0 → ShowSays W c (F.parse W c s).2 r)))
/-- The name of the class is read after the first write. -/
def InvalidSays (f v : O) (s : St O S) (r : Int × St O S) : Prop := Ok (W.try_ (.writeString (u "TypeError: print_exception(): Exception expected for value, ") f) s) (fun s => r = (-1, s)) fun s =>
  Steps W r [.writeString (W.nameOf v s.out) f, .writeString (u " found\n") f] s
def FileLineSays (f v : O) (s : St O S) (r : Int × St O S) : Prop :=
  let fails (s : St O S) : Prop := r = (-1, s)
  Look (W.look (.attr v (u "print_file_and_line")) s) (fun s => r = (0, s.clear)) (fun s => r = (0, s)) fun _ s => Then (W.call (.attr v (u "filename")) s) fails fun n s =>
    let writes (x : Val O) : Prop := Then (W.strOf x s) fails fun t s => Steps W r [.write (.text (u "  File \"" ++ t ++ u "\", line 0\n")) f] s
    (n = W.none_ → writes (.text (u "<string>"))) ∧ (n ≠ W.none_ → writes (.obj n))
/-- print_exception_message(): the module with a '.', unless it is builtins or `__main__`; the name of the class; ": " and str() of the exception, unless this is empty. A name that is no str, or whose look fails, is "<unknown>". -/
def MessageSays (f typ v : O) (s : St O S) (r : Int × St O S) : Prop :=
  let fails (s : St O S) : Prop := r = (-1, s)
  let text (s : St O S) : Prop := (v = W.none_ → r = (0, s)) ∧ (v ≠ W.none_ → Then (W.call (.str v) s) (fun s => Steps W r [.writeString (u ": <exception str() failed>") f] s.clear) fun x s =>
    (W.textOf x = some [] → Steps W r [.write (.obj x) f] s) ∧ (W.textOf x ≠ some [] → Steps W r [.writeString (u ": ") f, .write (.obj x) f] s))
  let name (s : St O S) : Prop :=
    let unknown (s : St O S) : Prop := Ok (W.try_ (.writeString (u "<unknown>") f) s.clear) fails text
    Then (W.call (.qualname typ) s) unknown fun q s => (W.textOf q = none → unknown s) ∧ (W.textOf q ≠ none → Ok (W.try_ (.write (.obj q) f) s) fails text)
  let unknown (s : St O S) : Prop := Ok (W.try_ (.writeString (u "<unknown>.") f) s.clear) fails name
  (W.isA .memoryError v = true → fails s) ∧ (W.isA .memoryError v = false → Then (W.call (.attr typ (u "__module__")) s) unknown fun m s =>
    (W.textOf m = none → unknown s) ∧ ∀ t, W.textOf m = some t → (t = u "builtins" ∨ t = u "__main__" → name s) ∧
      (t ≠ u "builtins" → t ≠ u "__main__" → Ok (W.try_ (.write (.obj m) f) s) fails fun s => Ok (W.try_ (.writeString (u ".") f) s) fails name))
def PrintSays (f v : O) (s : St O S) (r : Int × St O S) : Prop :=
  let fails (s : St O S) : Prop := r = (-1, s)
  (W.isExc v = false → r = F.invalid W f v s) ∧ (W.isExc v = true → After (F.traceback W f v (does W .flushStdout s)) fails fun s =>
    let typ := W.typeOf v s.out
    After (F.fileLine W f v s) fails fun s => After (F.message W f typ v s) fails fun s => Steps W r [.writeString (u "\n") f] s)
def ChainedSays (rec : Rec O S) (f v : O) (message : Str) (s : St O S) (r : Int × St O S) : Prop :=
  Ok (W.try_ (.enter (u " in print_chained")) s) (fun s => r = (-1, s)) fun s => After (rec f v s) (fun s => r = (-1, does W .leave s)) fun s =>
    Steps W r [.writeString (u "\n") f, .writeString message f, .writeString (u "\n") f] (does W .leave s)
/-- print_exception_seen_lookup(): a failure counts as seen. -/
def SeenSays (v : O) (s : St O S) (r : Bool × St O S) : Prop := Ok (W.try_ (.idOf v) s) (fun s => r = (true, s.clear)) fun s => Ok (W.try_ (.contains v) s) (fun s => r = (true, s.clear)) fun s =>
  ((∃ l, s.seen = some l ∧ v ∈ l) → r = (true, s)) ∧ ((∀ l, s.seen = some l → v ∉ l) → r = (false, s))
/-- print_exception_cause_and_context(): the cause, or else the context if it is not suppressed, in front of the exception. Without a place in the set for v nothing is printed in front. -/
def ChainSays (rec : Rec O S) (f v : O) (s : St O S) (r : Int × St O S) : Prop := Ok (W.try_ (.idOf v) s) (fun s => r = (0, s.clear)) fun s => Ok (W.try_ (.add v) s) (fun s => r = (0, s.clear)) fun s' =>
  ∀ s, s = { s' with seen := s'.seen.map (v :: ·) } →
    let front (c : O) (message tag : Str) : Prop := ((F.seen W c s).1 = true → r = (0, (F.seen W c s).2)) ∧ ((F.seen W c s).1 = false → r = F.chained W rec f c message tag (F.seen W c s).2)
    (W.isExc v = false → r = (0, s)) ∧ (W.isExc v = true →
      (∀ c, W.cause v s.out = some c → front c (u "The above exception was the direct cause of the following exception:\n") (u "cause")) ∧
      (W.cause v s.out = none → (W.suppress v s.out = true ∨ W.context v s.out = none → r = (0, s)) ∧
        ∀ c, W.suppress v s.out = false → W.context v s.out = some c → front c (u "During handling of the above exception, another exception occurred:\n") (u "context")))
def RecursiveSays (rec : Rec O S) (f v : O) (s : St O S) (r : Int × St O S) : Prop :=
  let fails (s : St O S) : Prop := r = (-1, does W .leave s)
  Ok (W.try_ (.enter (u " in print_exception_recursive")) s) (fun s => r = (-1, s)) fun s =>
    let self (s : St O S) : Prop := After (F.print W f v s) fails fun s => r = (0, does W .leave s)
    (s.seen = none → self s) ∧ (s.seen ≠ none → After (F.causeContext W rec f v s) fails self)
/-- The printing in C: a set for the exceptions that are printed, or NULL when it cannot be made; when a write fails, what PyObject_Dump() gives on the stderr of C; at the end f.flush(). -/
def FallbackSays (rec : Rec O S) (f v : O) (s r : St O S) : Prop :=
  let old := s.seen
  let flush (s : St O S) : Prop := Ok (W.try_ (.flush f) { s with seen := old }) (fun s => r = s.clear) fun s => r = s
  let prints (s : St O S) : Prop := After (rec f v s) (fun s => flush (does W (.cstderr (u "lost sys.stderr\n")) (does W (.dump (some v)) s.clear))) flush
  Ok (W.try_ .newSet s.clear) (fun s => prints { s.clear with seen := none }) fun s => prints { s with seen := some [] }
def DisplaySays (rec : Rec O S) (f v : O) (tb : Option O) (s r : St O S) : Prop :=
  let fallback (s : St O S) : Prop := FallbackSays W rec f v s r
  let prints (s : St O S) : Prop := Then (W.call (.import_ (u "traceback") (u "_print_exception_bltin")) s) fallback fun p s =>
    (W.callable p s.out = false → fallback s) ∧ (W.callable p s.out = true → Then (W.call (.one p v) s) fallback fun _ s => r = s)
  (∀ t, tb = some t → W.isExc v = true → W.isTb t = true → W.tb v s.out = none → prints (does W (.setTraceback v t) s)) ∧
  ((∀ t, tb = some t → W.isExc v = true → W.isTb t = true → W.tb v s.out ≠ none) → prints s)
def PyDisplaySays (rec : Rec O S) (v : O) (tb : Option O) (s r : St O S) : Prop :=
  let lost (s : St O S) : St O S := does W (.cstderr (u "lost sys.stderr\n")) (does W (.dump (some v)) s)
  Look (W.look (.sys (u "stderr")) s) (fun s => r = does W (.dump s.exc) (lost s.clear)) (fun s => r = lost s) fun f s =>
    (f = W.none_ → r = s) ∧ (f ≠ W.none_ → r = F.display W rec f none v tb s)
/-- The call of sys.excepthook, or what is printed without one. An exception of the hook is printed, and then the one that it was called for; a SystemExit of the hook ends the process. -/
def HookSays (rec : Rec O S) (hook : Option O) (typ e tb : O) (r : End × St O S) (s : St O S) : Prop :=
  (hook = none → r = (.returns, F.pyDisplayExc W rec e (does W (.sysStderr (u "sys.excepthook is missing\n")) s))) ∧
  ∀ h, hook = some h → Then (W.call (.hook h typ e tb) s) (fun s => ((F.exit W s).1 ≠ .returns → r = F.exit W s) ∧ ((F.exit W s).1 = .returns → ((F.exit W s).2.exc = none → r = (.null, (F.exit W s).2)) ∧
    ∀ e2, (F.exit W s).2.exc = some e2 → let s := F.pyDisplayExc W rec e2 (does W (.sysStderr (u "Error in sys.excepthook:\n")) (does W .flushStdout (F.exit W s).2.clear))
      r = (.returns, F.pyDisplayExc W rec e (does W (.sysStderr (u "\nOriginal exception was:\n")) s)))) fun _ s => r = (.returns, s)
def PrintExSays (rec : Rec O S) (setLast : Int) (s : St O S) (r : End × St O S) : Prop :=
  let x := F.exit W s
  (x.1 ≠ .returns → r = x) ∧ (x.1 = .returns → (x.2.exc = none → r = (.returns, x.2)) ∧ ∀ e, x.2.exc = some e → ∀ typ tb, typ = W.typeOf e x.2.out → (W.tb e x.2.out = none → tb = W.none_) → (∀ t, W.tb e x.2.out = some t → tb = t) →
    let audited (hook : Option O) (name : O) (s : St O S) : Prop := Ok (W.try_ (.audit name typ e tb) s) (fun s => ((∃ x, s.exc = some x ∧ W.isA .runtimeError x = true) → r = (.returns, s.clear)) ∧
      ((∀ x, s.exc = some x → W.isA .runtimeError x = false) → HookSays F W rec hook typ e tb r (does W (.unraisable s.exc (u "Exception ignored in audit hook")) s.clear))) (fun s => HookSays F W rec hook typ e tb r s)
    let look (s : St O S) : Prop := Look (W.look (.sys (u "excepthook")) s) (fun s => audited none W.none_ s.clear) (audited none W.none_) fun h => audited (some h) h
    (setLast = 0 → look x.2.clear) ∧ (setLast ≠ 0 →
      let s1 := quiet (W.try_ (.setSys (u "last_exc") e) x.2.clear)
      let s2 := quiet (W.try_ (.setSys (u "last_type") typ) s1)
      let s3 := quiet (W.try_ (.setSys (u "last_value") e) s2)
      look (quiet (W.try_ (.setSys (u "last_traceback") tb) s3))))
end

structure Law (F : Fns) : Prop where
  parse : ∀ {O S : Type} [DecidableEq O] (W : World O S) code s, ParseSays W code s (F.parse W code s)
  handle : ∀ {O S : Type} [DecidableEq O] (W : World O S) s, HandleSays F W s (F.handle W s)
  /-- handle_system_exit(): Py_Exit() with the exit code, or nothing -/
  exit : ∀ {O S : Type} [DecidableEq O] (W : World O S) s, ((F.handle W s).1.1 ≠ 0 → F.exit W s = (.exits (F.handle W s).1.2, (F.handle W s).2)) ∧ ((F.handle W s).1.1 = 0 → F.exit W s = (.returns, (F.handle W s).2))
  /-- "TypeError: print_exception(): Exception expected for value, int found" for a value that is no exception -/
  invalid : ∀ {O S : Type} [DecidableEq O] (W : World O S) f v s, InvalidSays W f v s (F.invalid W f v s)
  traceback : ∀ {O S : Type} [DecidableEq O] (W : World O S) f v s, (W.tb v s.out = none ∨ W.tb v s.out = some W.none_ → F.traceback W f v s = (0, s)) ∧
    ∀ t, W.tb v s.out = some t → t ≠ W.none_ → Steps W (F.traceback W f v s) [.traceback t (u "Traceback (most recent call last):\n") f] s
  fileLine : ∀ {O S : Type} [DecidableEq O] (W : World O S) f v s, FileLineSays W f v s (F.fileLine W f v s)
  message : ∀ {O S : Type} [DecidableEq O] (W : World O S) f typ v s, MessageSays W f typ v s (F.message W f typ v s)
  print : ∀ {O S : Type} [DecidableEq O] (W : World O S) f v s, PrintSays F W f v s (F.print W f v s)
  chained : ∀ {O S : Type} [DecidableEq O] (W : World O S) rec f v message tag s, ChainedSays W rec f v message s (F.chained W rec f v message tag s)
  seen : ∀ {O S : Type} [DecidableEq O] (W : World O S) v s, SeenSays W v s (F.seen W v s)
  causeContext : ∀ {O S : Type} [DecidableEq O] (W : World O S) rec f v s, ChainSays F W rec f v s (F.causeContext W rec f v s)
  recursive : ∀ {O S : Type} [DecidableEq O] (W : World O S) rec f v s, RecursiveSays F W rec f v s (F.recursive W rec f v s)
  /-- print_exception_recursive() calls itself: n bounds how deep, and `deep` is any answer behind this bound. -/
  run : ∀ {O S : Type} [DecidableEq O] (W : World O S) deep, F.run W deep 0 = deep ∧ ∀ n, F.run W deep (n + 1) = F.recursive W (F.run W deep n)
  display : ∀ {O S : Type} [DecidableEq O] (W : World O S) rec f unused v tb s, DisplaySays W rec f v tb s (F.display W rec f unused v tb s)
  pyDisplay : ∀ {O S : Type} [DecidableEq O] (W : World O S) rec unused v tb s, PyDisplaySays F W rec v tb s (F.pyDisplay W rec unused v tb s)
  displayExc : ∀ {O S : Type} [DecidableEq O] (W : World O S) rec f v s, F.displayExc W rec f v s = F.display W rec f none v none s
  pyDisplayExc : ∀ {O S : Type} [DecidableEq O] (W : World O S) rec v s, F.pyDisplayExc W rec v s = F.pyDisplay W rec none v none s
  printEx : ∀ {O S : Type} [DecidableEq O] (W : World O S) rec setLast s, PrintExSays F W rec setLast s (F.printEx W rec setLast s)
  pyPrintEx : ∀ {O S : Type} [DecidableEq O] (W : World O S) rec setLast s, F.pyPrintEx W rec setLast s = F.printEx W rec setLast s
  print1 : ∀ {O S : Type} [DecidableEq O] (W : World O S) rec s, F.print1 W rec s = F.printEx W rec 1 s
  pyPrint : ∀ {O S : Type} [DecidableEq O] (W : World O S) rec s, F.pyPrint W rec s = F.pyPrintEx W rec 1 s
end PyLean.CoreLibs.Pex

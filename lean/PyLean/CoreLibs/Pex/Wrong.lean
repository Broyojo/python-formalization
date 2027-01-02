import PyLean.CoreLibs.Pex.Proofs

/-! A small world for the laws of Pex, exceptions that are printed in it, and functions that the laws refute. Objects are numbers: 0 is None, 1 a file, 2 a hook, 3 a traceback, 4 the function of the module traceback; 10 to 19, 98 and 99 are exceptions; 20 to 24 are texts, 30 to 33 ints; the class of x is 100 + x. The state has all calls in their order. Most wrong functions are the right one in a world that is changed: a text is another one, a call is not made, two fields are exchanged. -/

namespace PyLean.CoreLibs.Pex

inductive Say | tried (c : Try Nat) | called (c : Call Nat) | looked (c : Get Nat) | did (e : Eff Nat)
  deriving DecidableEq
abbrev Log := List Say
def answer : Call Nat → Option Nat
  | .attr _ k => if k = u "code" then some 23 else if k = u "filename" then some 0 else some 20
  | .hook .. => none
  | .one .. => none
  | .import_ .. => some 4
  | .qualname t => if t = 111 then some 25 else some 24
  | .str x => if x = 11 then some 22 else some 23
/-- bad: the calls that fail, with the exception 99; a call that gives NULL has the exception 98 -/
def W0 (bad : Try Nat → Bool := fun _ => false) (ans : Call Nat → Option Nat := answer) : World Nat Log where
  try_ c s := if bad c then (false, { s with exc := some 99, out := s.out ++ [.tried c] }) else (true, { s with out := s.out ++ [.tried c] })
  call c s := (ans c, { s with exc := if ans c = none then some 98 else s.exc, out := s.out ++ [.called c] })
  look c s := ((match c with | .sys k => if k = u "stderr" then .found 1 else .found 2 | .attr o _ => if o = 18 then .found 1 else .missing), { s with out := s.out ++ [.looked c] })
  eff e s := s ++ [.did e]
  strOf v s := (match v with | .text t => some t | .obj _ => some (u "f.py"), s)
  none_ := 0
  intOf o := [(30, 3), (31, -5), (32, 2 ^ 63), (33, 2 ^ 32 + 7)].lookup o
  textOf o := [(20, u "mod"), (21, u "builtins"), (22, []), (23, u "boom"), (24, u "Error"), (25, u "First")].lookup o
  isExc o := (10 ≤ o && o < 20) || o = 98 || o = 99
  isTb o := o = 3
  isA c o := match c with | .systemExit => o = 12 | .keyboardInterrupt => o = 13 | .memoryError => o = 14 | .runtimeError => o = 17
  typeOf o _ := 100 + o
  nameOf _ _ := u "int"
  callable o _ := o = 4
  tb o _ := if o = 10 then some 3 else none
  cause o _ := if o = 15 then some 11 else none
  context o _ := if o = 10 ∨ o = 16 then some 11 else if o = 15 then some 10 else none
  suppress o _ := o = 16
  inspect _ := false
def st (exc : Option Nat := none) (seen : Option (List Nat) := none) : St Nat Log := ⟨exc, seen, false, []⟩
/-- No call answers for printing: the recursion ends with a failure -/
def deep : Rec Nat Log := fun _ _ s => (-1, s)
def one : Rec Nat Log := fun _ v s => (0, { s with out := s.out ++ [.called (.str v)] })
def less : Rec Nat Log := fun _ _ s => (-1, s)
def fails (t : String) : Try Nat → Bool | .writeString x _ => x = u t | _ => false
def isAudit : Try Nat → Bool | .audit .. => true | _ => false
def noPrinter (c : Call Nat) : Option Nat := match c with | .import_ .. => none | c => answer c
def noCode (c : Call Nat) : Option Nat := match c with | .attr .. => none | c => answer c
def noStr (c : Call Nat) : Option Nat := match c with | .str .. => none | c => answer c
def builtin (c : Call Nat) : Option Nat := match c with | .attr .. => some 21 | c => answer c
def codeIs (n : Nat) (c : Call Nat) : Option Nat := match c with | .attr .. => some n | c => answer c

/-! Changes of a world -/
section
variable {O S : Type} (W : World O S)
/-- Another text or order of arguments -/
def sub (g : Try O → Try O) : World O S := { W with try_ := fun c => W.try_ (g c) }
/-- These calls are not made -/
def skip (p : Try O → Bool) : World O S := { W with try_ := fun c s => if p c then (true, s) else W.try_ c s }
def mute (p : Eff O → Bool) : World O S := { W with eff := fun e s => if p e then s else W.eff e s }
def retext (g : Str → Str) : Try O → Try O
  | .writeString t f => .writeString (g t) f
  | .write (.text t) f => .write (.text (g t)) f
  | .traceback t h f => .traceback t (g h) f
  | c => c
def isText (t : String) : Try O → Bool | .writeString x _ => x = u t | _ => false
def isLeave : Eff O → Bool | .leave => true | _ => false
def isFlush : Eff O → Bool | .flushStdout => true | _ => false
def isSys : Eff O → Bool | .sysStderr _ => true | _ => false
def isLost : Eff O → Bool | .cstderr _ => true | _ => false
def isAuditing : Try O → Bool | .audit .. => true | _ => false
end

/-! ### Exceptions that are printed -/
def text (l : Log) : String := String.ofList ((l.flatMap fun
  | .tried (.writeString t _) => t
  | .tried (.write (.text t) _) => t
  | .tried (.write (.obj o) _) => ((W0).textOf o).getD []
  | .tried (.traceback _ h _) => h ++ u "  (the lines)\n"
  | .did (.sysStderr t) => t
  | .did (.cstderr t) => t
  | _ => []).map Char.ofNat)
def W1 : World Nat Log := W0 (ans := noPrinter)
/-- Without the module traceback, the C code prints an exception 10 with a traceback, during whose handling it came after the exception 11, whose str() is empty; the exception 15 with the cause 11 has its other text, and its context is not printed; 16 has a context that is suppressed. SystemExit ends the process: with a text it is 1, with None 0, with 3 it is 3, and with 2^32 + 7 it is 7. A hook that fails gives the two exceptions. -/
theorem printing :
    text (displayExc_ W1 (run_ W1 deep 5) 1 10 (st)).out = "mod.First\n\nDuring handling of the above exception, another exception occurred:\n\nTraceback (most recent call last):\n  (the lines)\nmod.Error: boom\n" ∧
    text (displayExc_ W1 (run_ W1 deep 5) 1 15 (st)).out = "mod.First\n\nThe above exception was the direct cause of the following exception:\n\nmod.Error: boom\n" ∧
    text (displayExc_ W1 (run_ W1 deep 5) 1 16 (st)).out = "mod.Error: boom\n" ∧
    text (displayExc_ W1 (run_ W1 deep 5) 1 18 (st)).out = "  File \"<string>\", line 0\nmod.Error: boom\n" ∧
    (pyPrint_ (W0) deep (st (some 12))).1 = .exits (some 1) ∧ text (pyPrint_ (W0) deep (st (some 12))).2.out = "boom\n" ∧
    (pyPrint_ (W0 (ans := codeIs 0)) deep (st (some 12))).1 = .exits (some 0) ∧
    (pyPrint_ (W0 (ans := codeIs 30)) deep (st (some 12))).1 = .exits (some 3) ∧
    (pyPrint_ (W0 (ans := codeIs 33)) deep (st (some 12))).1 = .exits (some 7) ∧
    text (pyPrint_ W1 (run_ W1 deep 5) (st (some 19))).2.out = "Error in sys.excepthook:\nmod.Error: boom\n\nOriginal exception was:\nmod.Error: boom\n" := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-! ### parse_exit_code(): the last 32 bits without a sign; an exception stays after a large number; None is no code -/
theorem parse_wrong1 : ¬Law { fns with parse := fun W c s => match W.intOf c with | some i => ((1, some (i % 2 ^ 32)), s) | none => parse_ W c s } := fun q => absurd (parse_det q (W0) 31 (st)) (by decide +kernel)
theorem parse_wrong2 : ¬Law { fns with parse := fun W c s => ((parse_ W c s).1, s) } := fun q => absurd (parse_det q (W0) 32 (st (some 10))) (by decide +kernel)
theorem parse_wrong3 : ¬Law { fns with parse := fun W c s => if c = W.none_ then ((0, none), s) else parse_ W c s } := fun q => absurd (parse_det q (W0) 0 (st)) (by decide +kernel)
/-! ### _Py_HandleSystemExitAndKeyboardInterrupt(): -i is not looked at; KeyboardInterrupt is not noted; a code that raises counts as None; no newline; with -i KeyboardInterrupt is not noted -/
theorem handle_wrong1 : ¬Law { fns with handle := fun W s => handle_ { W with inspect := fun _ => false } s } := fun q => absurd (handle_det q { W0 with inspect := fun _ => true } (st (some 12))) (by decide +kernel)
theorem handle_wrong2 : ¬Law { fns with handle := fun W s => ((handle_ W s).1, { (handle_ W s).2 with interrupted := s.interrupted }) } := fun q => absurd (handle_det q (W0) (st (some 13))) (by decide +kernel)
theorem handle_wrong3 : ¬Law { fns with handle := fun W s => handle_ { W with call := fun c s => match W.call c s with | (none, s) => (some W.none_, s.clear) | r => r } s } := fun q => absurd (handle_det q (W0 (ans := noCode)) (st (some 12))) (by decide +kernel)
theorem handle_wrong4 : ¬Law { fns with handle := fun W s => handle_ (mute W isSys) s } := fun q => absurd (handle_det q (W0) (st (some 12))) (by decide +kernel)
theorem handle_wrong5 : ¬Law { fns with handle := fun W s => if W.inspect s.out then ((0, none), s) else handle_ W s } := fun q => absurd (handle_det q { W0 with inspect := fun _ => true } (st (some 13))) (by decide +kernel)
/-! ### handle_system_exit(): it always comes back; the code is always 1; it always ends the process -/
theorem exit_wrong1 : ¬Law { fns with exit := fun W s => (.returns, (handle_ W s).2) } := fun q => absurd (exit_det q (W0) (st (some 12))) (by decide +kernel)
theorem exit_wrong2 : ¬Law { fns with exit := fun W s => if (handle_ W s).1.1 ≠ 0 then (.exits (some 1), (handle_ W s).2) else exit_ W s } := fun q => absurd (exit_det q (W0 (ans := codeIs 30)) (st (some 12))) (by decide +kernel)
theorem exit_wrong3 : ¬Law { fns with exit := fun W s => (.exits (handle_ W s).1.2, (handle_ W s).2) } := fun q => absurd (exit_det q (W0) (st (some 10))) (by decide +kernel)
/-! ### print_exception_invalid_type(): no newline; no name; a failure is not told -/
theorem invalid_wrong1 : ¬Law { fns with invalid := fun W f v s => invalid_ (sub W (retext fun t => if t = u " found\n" then u " found" else t)) f v s } := fun q => absurd (invalid_det q (W0) 1 30 (st)) (by decide +kernel)
theorem invalid_wrong2 : ¬Law { fns with invalid := fun W f v s => invalid_ { W with nameOf := fun _ _ => u "object" } f v s } := fun q => absurd (invalid_det q (W0) 1 30 (st)) (by decide +kernel)
theorem invalid_wrong3 : ¬Law { fns with invalid := fun W f v s => (0, (invalid_ W f v s).2) } := fun q => absurd (invalid_det q (W0 (fails " found\n")) 1 30 (st)) (by decide +kernel)
/-! ### print_exception_traceback(): no header; a failure is not told; no traceback is a failure -/
theorem traceback_wrong1 : ¬Law { fns with traceback := fun W f v s => traceback_ (sub W (retext fun _ => [])) f v s } := fun q => absurd (traceback_det q (W0) 1 10 (st)) (by decide +kernel)
theorem traceback_wrong2 : ¬Law { fns with traceback := fun W f v s => (0, (traceback_ W f v s).2) } := fun q => absurd (traceback_det q (W0 fun _ => true) 1 10 (st)) (by decide +kernel)
theorem traceback_wrong3 : ¬Law { fns with traceback := fun W f v s => if W.tb v s.out = none then (-1, s) else traceback_ W f v s } := fun q => absurd (traceback_det q (W0) 1 11 (st)) (by decide +kernel)
/-! ### print_exception_file_and_line(): None as the name is printed; no newline; a name that raises is passed over; it is not asked whether the exception wants this -/
theorem fileLine_wrong1 : ¬Law { fns with fileLine := fun W f v s => fileLine_ { W with none_ := v } f v s } := fun q => absurd (fileLine_det q (W0) 1 18 (st)) (by decide +kernel)
theorem fileLine_wrong2 : ¬Law { fns with fileLine := fun W f v s => fileLine_ (sub W (retext List.dropLast)) f v s } := fun q => absurd (fileLine_det q (W0) 1 18 (st)) (by decide +kernel)
theorem fileLine_wrong3 : ¬Law { fns with fileLine := fun W f v s => if (fileLine_ W f v s).1 < 0 then (0, (fileLine_ W f v s).2.clear) else fileLine_ W f v s } := fun q => absurd (fileLine_det q (W0 (ans := noCode)) 1 18 (st)) (by decide +kernel)
theorem fileLine_wrong4 : ¬Law { fns with fileLine := fun W f v s => fileLine_ { W with look := fun c s => (.found v, (W.look c s).2) } f v s } := fun q => absurd (fileLine_det q (W0) 1 10 (st)) (by decide +kernel)
/-! ### print_exception_message(): MemoryError is printed too; an empty text has ": "; "builtins." is written; another text for a str() that fails; the class of the value and not the given one -/
theorem message_wrong1 : ¬Law { fns with message := fun W f t v s => message_ { W with isA := fun _ _ => false } f t v s } := fun q => absurd (message_det q (W0) 1 114 14 (st)) (by decide +kernel)
theorem message_wrong2 : ¬Law { fns with message := fun W f t v s => message_ { W with textOf := fun o => (W.textOf o).map fun t => if t = [] then [32] else t } f t v s } := fun q => absurd (message_det q (W0) 1 111 11 (st)) (by decide +kernel)
theorem message_wrong3 : ¬Law { fns with message := fun W f t v s => message_ { W with textOf := fun o => (W.textOf o).map fun t => if t = u "builtins" then [32] else t } f t v s } := fun q => absurd (message_det q (W0 (ans := builtin)) 1 110 10 (st)) (by decide +kernel)
theorem message_wrong4 : ¬Law { fns with message := fun W f t v s => message_ (sub W (retext fun t => if t = u ": <exception str() failed>" then u ": <unprintable>" else t)) f t v s } := fun q => absurd (message_det q (W0 (ans := noStr)) 1 110 10 (st)) (by decide +kernel)
theorem message_wrong5 : ¬Law { fns with message := fun W f _ v s => message_ W f (W.typeOf v s.out) v s } := fun q => absurd (message_det q (W0) 1 111 10 (st)) (by decide +kernel)
/-! ### print_exception(): no newline at the end; stdout of C is not flushed; a value of any type is taken for an exception; the message before the traceback -/
theorem print_wrong1 : ¬Law { fns with print := fun W f v s => print_ (skip W (isText "\n")) f v s } := fun q => absurd (print_det q (W0) 1 10 (st)) (by decide +kernel)
theorem print_wrong2 : ¬Law { fns with print := fun W f v s => print_ (mute W isFlush) f v s } := fun q => absurd (print_det q (W0) 1 10 (st)) (by decide +kernel)
theorem print_wrong3 : ¬Law { fns with print := fun W f v s => print_ { W with isExc := fun _ => true } f v s } := fun q => absurd (print_det q (W0) 1 30 (st)) (by decide +kernel)
theorem print_wrong4 : ¬Law { fns with print := fun W f v s => if W.isExc v = false then invalid_ W f v s else
    let c := message_ W f (W.typeOf v s.out) v (does W .flushStdout s)
    let a := traceback_ W f v c.2
    let b := fileLine_ W f v a.2
    ((W.try_ (.writeString (u "\n") f) b.2).1.toNat - 1, (W.try_ (.writeString (u "\n") f) b.2).2) } := fun q => absurd (print_det q (W0) 1 10 (st)) (by decide +kernel)
/-! ### print_chained(): tag is written and not the message; the count of calls is not given back; a failure inside is passed over; no empty lines -/
theorem chained_wrong1 : ¬Law { fns with chained := fun W r f v m t s => chained_ W r f v t m s } := fun q => absurd (chained_det q (W0) one 1 10 (u "a") (u "b") (st)) (by decide +kernel)
theorem chained_wrong2 : ¬Law { fns with chained := fun W r f v m t s => chained_ (mute W isLeave) r f v m t s } := fun q => absurd (chained_det q (W0) one 1 10 (u "a") (u "b") (st)) (by decide +kernel)
theorem chained_wrong3 : ¬Law { fns with chained := fun W r f v m t s => chained_ W (fun f v s => (0, (r f v s).2)) f v m t s } := fun q => absurd (chained_det q (W0) less 1 10 (u "a") (u "b") (st)) (by decide +kernel)
theorem chained_wrong4 : ¬Law { fns with chained := fun W r f v m t s => chained_ (skip W (isText "\n")) r f v m t s } := fun q => absurd (chained_det q (W0) one 1 10 (u "a") (u "b") (st)) (by decide +kernel)
/-! ### print_exception_seen_lookup(): a failure means not seen; its exception stays; never seen -/
theorem seen_wrong1 : ¬Law { fns with seen := fun W v s => if (W.try_ (.idOf v) s).1 then seen_ W v s else (false, (seen_ W v s).2) } := fun q => absurd (seen_det q (W0 fun _ => true) 10 (st none (some []))) (by decide +kernel)
theorem seen_wrong2 : ¬Law { fns with seen := fun W v s => if (W.try_ (.idOf v) s).1 then seen_ W v s else (true, (W.try_ (.idOf v) s).2) } := fun q => absurd (seen_det q (W0 fun _ => true) 10 (st none (some []))) (by decide +kernel)
theorem seen_wrong3 : ¬Law { fns with seen := fun W v s => (false, (seen_ W v s).2) } := fun q => absurd (seen_det q (W0) 10 (st none (some [10]))) (by decide +kernel)
/-! ### print_exception_cause_and_context(): the two fields exchanged; __suppress_context__ is not looked at; the value is not put into the set; a cause that was seen is printed again -/
theorem causeContext_wrong1 : ¬Law { fns with causeContext := fun W r f v s => causeContext_ { W with cause := W.context, context := W.cause } r f v s } := fun q => absurd (causeContext_det q (W0) one 1 15 (st none (some []))) (by decide +kernel)
theorem causeContext_wrong2 : ¬Law { fns with causeContext := fun W r f v s => causeContext_ { W with suppress := fun _ _ => false } r f v s } := fun q => absurd (causeContext_det q (W0) one 1 16 (st none (some []))) (by decide +kernel)
theorem causeContext_wrong3 : ¬Law { fns with causeContext := fun W r f v s => ((causeContext_ W r f v s).1, { (causeContext_ W r f v s).2 with seen := s.seen }) } := fun q => absurd (causeContext_det q (W0) one 1 10 (st none (some []))) (by decide +kernel)
theorem causeContext_wrong4 : ¬Law { fns with causeContext := fun W r f v s => causeContext_ W r f v { s with seen := some [] } } := fun q => absurd (causeContext_det q (W0) one 1 15 (st none (some [11]))) (by decide +kernel)
/-! ### print_exception_recursive(): the chain is left out; the count of calls is not given back; a failure is not told; the exception before its chain -/
theorem recursive_wrong1 : ¬Law { fns with recursive := fun W _ f v s => recursive_ W (fun _ _ s => (0, s)) f v s } := fun q => absurd (recursive_det q (W0) one 1 10 (st none (some []))) (by decide +kernel)
theorem recursive_wrong2 : ¬Law { fns with recursive := fun W r f v s => recursive_ (mute W isLeave) r f v s } := fun q => absurd (recursive_det q (W0) one 1 10 (st none (some []))) (by decide +kernel)
theorem recursive_wrong3 : ¬Law { fns with recursive := fun W r f v s => (0, (recursive_ W r f v s).2) } := fun q => absurd (recursive_det q (W0 (fails "\n")) one 1 11 (st none (some []))) (by decide +kernel)
theorem recursive_wrong4 : ¬Law { fns with recursive := fun W r f v s => match W.try_ (.enter (u " in print_exception_recursive")) s with
    | (false, s) => (-1, s)
    | (true, s) => let b := print_ W f v s; let a := causeContext_ W r f v b.2; (if a.1 < 0 then -1 else 0, does W .leave a.2) } := fun q => absurd (recursive_det q (W0) one 1 10 (st none (some []))) (by decide +kernel)
/-! ### print_exception_recursive() with the calls of itself: never more than one; no chain -/
theorem run_wrong1 : ¬Law { fns with run := fun W d n => match n with | 0 => d | _ + 1 => recursive_ W d } := fun q => absurd (run_det q (W0) deep 3 1 10 (st none (some []))) (by decide +kernel)
theorem run_wrong2 : ¬Law { fns with run := fun W d n => match n with | 0 => d | _ + 1 => print_ W } := fun q => absurd (run_det q (W0) deep 3 1 10 (st none (some []))) (by decide +kernel)
/-! ### _PyErr_Display(): the traceback of the argument is lost; it replaces one that is there; the module traceback is not asked; "lost sys.stderr" is not told; the set stays -/
theorem display_wrong1 : ¬Law { fns with display := fun W r f x v _ s => display_ W r f x v none s } := fun q => absurd (display_det q (W0) one 1 none 11 (some 3) (st)) (by decide +kernel)
theorem display_wrong2 : ¬Law { fns with display := fun W r f x v t s => display_ { W with tb := fun _ _ => none } r f x v t s } := fun q => absurd (display_det q (W0) one 1 none 10 (some 3) (st)) (by decide +kernel)
theorem display_wrong3 : ¬Law { fns with display := fun W r f _ v _ s => fallback_ W r f v s } := fun q => absurd (display_det q (W0) one 1 none 10 none (st)) (by decide +kernel)
theorem display_wrong4 : ¬Law { fns with display := fun W r f x v t s => display_ (mute W isLost) r f x v t s } := fun q => absurd (display_det q (W0) less 1 none 10 none (st)) (by decide +kernel)
theorem display_wrong5 : ¬Law { fns with display := fun W r f x v t s => { display_ W r f x v t s with seen := some [] } } := fun q => absurd (display_det q (W0) one 1 none 10 none (st)) (by decide +kernel)
/-! ### PyErr_Display(): None as sys.stderr counts as missing; a missing one is not told; the traceback of the argument is lost -/
theorem pyDisplay_wrong1 : ¬Law { fns with pyDisplay := fun W r x v t s => pyDisplay_ { W with look := fun c s => match W.look c s with | (.found f, s) => (if f = W.none_ then .missing else .found f, s) | r => r } r x v t s } := fun q => absurd (pyDisplay_det q { W0 with look := fun _ s => (.found 0, s) } one none 10 none (st)) (by decide +kernel)
theorem pyDisplay_wrong2 : ¬Law { fns with pyDisplay := fun W r x v t s => pyDisplay_ { W with look := fun c s => match W.look c s with | (.missing, s) => (.found W.none_, s) | r => r } r x v t s } := fun q => absurd (pyDisplay_det q { W0 with look := fun _ s => (.missing, s) } one none 10 none (st)) (by decide +kernel)
theorem pyDisplay_wrong3 : ¬Law { fns with pyDisplay := fun W r x v _ s => pyDisplay_ W r x v none s } := fun q => absurd (pyDisplay_det q (W0) one none 11 (some 3) (st)) (by decide +kernel)
/-! ### _PyErr_DisplayException(): the file and the value exchanged; the module traceback is not asked; nothing -/
theorem displayExc_wrong1 : ¬Law { fns with displayExc := fun W r f v s => displayExc_ W r v f s } := fun q => absurd (displayExc_det q (W0) one 1 10 (st)) (by decide +kernel)
theorem displayExc_wrong2 : ¬Law { fns with displayExc := fun W r f v s => fallback_ W r f v s } := fun q => absurd (displayExc_det q (W0) one 1 10 (st)) (by decide +kernel)
theorem displayExc_wrong3 : ¬Law { fns with displayExc := fun _ _ _ _ s => s } := fun q => absurd (displayExc_det q (W0) one 1 10 (st)) (by decide +kernel)
/-! ### PyErr_DisplayException(): sys.stderr is not asked for; twice; nothing -/
theorem pyDisplayExc_wrong1 : ¬Law { fns with pyDisplayExc := fun W r v s => displayExc_ W r W.none_ v s } := fun q => absurd (pyDisplayExc_det q (W0) one 10 (st)) (by decide +kernel)
theorem pyDisplayExc_wrong2 : ¬Law { fns with pyDisplayExc := fun W r v s => pyDisplayExc_ W r v (pyDisplayExc_ W r v s) } := fun q => absurd (pyDisplayExc_det q (W0) one 10 (st)) (by decide +kernel)
theorem pyDisplayExc_wrong3 : ¬Law { fns with pyDisplayExc := fun _ _ _ s => s } := fun q => absurd (pyDisplayExc_det q (W0) one 10 (st)) (by decide +kernel)
/-! ### _PyErr_PrintEx(): sys.last_exc is never set; it is always set; the audit event is left out; SystemExit is printed; the texts around the two exceptions are left out -/
theorem printEx_wrong1 : ¬Law { fns with printEx := fun W r _ s => printEx_ W r 0 s } := fun q => absurd (printEx_det q (W0) one 1 (st (some 10))) (by decide +kernel)
theorem printEx_wrong2 : ¬Law { fns with printEx := fun W r _ s => printEx_ W r 1 s } := fun q => absurd (printEx_det q (W0) one 0 (st (some 10))) (by decide +kernel)
theorem printEx_wrong3 : ¬Law { fns with printEx := fun W r n s => printEx_ (skip W isAuditing) r n s } := fun q => absurd (printEx_det q (W0) one 1 (st (some 10))) (by decide +kernel)
theorem printEx_wrong4 : ¬Law { fns with printEx := fun W r n s => printEx_ { W with isA := fun c o => c ≠ .systemExit && W.isA c o } r n s } := fun q => absurd (printEx_det q (W0) one 1 (st (some 12))) (by decide +kernel)
theorem printEx_wrong5 : ¬Law { fns with printEx := fun W r n s => printEx_ (mute W isSys) r n s } := fun q => absurd (printEx_det q (W0) one 1 (st (some 10))) (by decide +kernel)
/-! ### PyErr_PrintEx(): always as with 1; always as with 0; nothing -/
theorem pyPrintEx_wrong1 : ¬Law { fns with pyPrintEx := fun W r _ s => printEx_ W r 1 s } := fun q => absurd (pyPrintEx_det q (W0) one 0 (st (some 10))) (by decide +kernel)
theorem pyPrintEx_wrong2 : ¬Law { fns with pyPrintEx := fun W r _ s => printEx_ W r 0 s } := fun q => absurd (pyPrintEx_det q (W0) one 1 (st (some 10))) (by decide +kernel)
theorem pyPrintEx_wrong3 : ¬Law { fns with pyPrintEx := fun _ _ _ s => (.returns, s) } := fun q => absurd (pyPrintEx_det q (W0) one 1 (st (some 10))) (by decide +kernel)
/-! ### _PyErr_Print() and PyErr_Print(): as with 0; SystemExit does not end the process; nothing -/
theorem print1_wrong1 : ¬Law { fns with print1 := fun W r s => printEx_ W r 0 s } := fun q => absurd (print1_det q (W0) one (st (some 10))) (by decide +kernel)
theorem print1_wrong2 : ¬Law { fns with print1 := fun W r s => (.returns, (printEx_ W r 1 s).2) } := fun q => absurd (print1_det q (W0) one (st (some 12))) (by decide +kernel)
theorem print1_wrong3 : ¬Law { fns with print1 := fun _ _ s => (.returns, s) } := fun q => absurd (print1_det q (W0) one (st (some 10))) (by decide +kernel)
theorem pyPrint_wrong1 : ¬Law { fns with pyPrint := fun W r s => printEx_ W r 0 s } := fun q => absurd (pyPrint_det q (W0) one (st (some 10))) (by decide +kernel)
theorem pyPrint_wrong2 : ¬Law { fns with pyPrint := fun W r s => (.returns, (printEx_ W r 1 s).2) } := fun q => absurd (pyPrint_det q (W0) one (st (some 12))) (by decide +kernel)
theorem pyPrint_wrong3 : ¬Law { fns with pyPrint := fun _ _ s => (.returns, s) } := fun q => absurd (pyPrint_det q (W0) one (st (some 10))) (by decide +kernel)

/-! ### A property that does not hold: the line has the number of the exception -/
/-- v wants the line with its file, and its filename and its lineno, a number n, can be had; the str() of the filename works, and so does the write of a line with the number n. Then print_exception_file_and_line() works. The write of a line with another number may fail here, so this says that the number written is n. -/
def LineTold : Prop := ∀ {O S : Type} [DecidableEq O] (W : World O S) (f v : O) (n : Nat) (s : St O S),
  (∀ s, ∃ x, (W.look (.attr v (u "print_file_and_line")) s).1 = .found x) → (∀ s, (W.call (.attr v (u "filename")) s).1 ≠ none) →
  (∀ s, ∃ x, (W.call (.attr v (u "lineno")) s).1 = some x ∧ W.intOf x = some (n : Int)) → (∀ x s, (W.strOf x s).1 ≠ none) →
  (∀ t s, (W.try_ (.write (.text (u "  File \"" ++ t ++ u "\", line " ++ u (toString n) ++ u "\n")) f) s).1 = true) → (fileLine_ W f v s).1 = 0
/-- Only a line that ends with the number 3 can be written -/
def not3 : Try Nat → Bool | .write (.text t) _ => (t.drop (t.length - 2)) != u "3\n" | _ => false
theorem lineTold_refuted : ¬LineTold := fun h => absurd (h (W0 not3 (codeIs 30)) 1 18 3 (st)
  (fun _ => ⟨1, rfl⟩) (fun _ => by simp [W0, codeIs]) (fun _ => ⟨30, rfl, rfl⟩) (fun x _ => by cases x <;> simp [W0])
  (fun t s => by
    have e : not3 (.write (.text (u "  File \"" ++ t ++ u "\", line " ++ u (toString 3) ++ u "\n")) 1) = false := by
      have a : u (toString 3) ++ u "\n" = u "3\n" := by decide
      simp only [not3, List.append_assoc, a]
      simp only [← List.append_assoc]
      generalize u "  File \"" ++ t ++ u "\", line " = l
      have b : (u "3\n").length = 2 := by decide
      rw [List.length_append, b, Nat.add_sub_cancel, List.drop_left]; decide
    have h : ∀ c, not3 c = false → ((W0 not3 (codeIs 30)).try_ c s).1 = true := fun c h => by simp [W0, h]
    exact h _ e)) (by decide +kernel)
end PyLean.CoreLibs.Pex

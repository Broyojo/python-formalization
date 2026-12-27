import PyLean.CoreLibs.EmailRest.RTape
import PyLean.CoreLibs.SubprocMod.Base

/-! The world of EmailRest/RTape.lean with the exceptions of these modules. The difftests run the bodies in it, and the wrong functions are told apart in it. -/

namespace PyLean.CoreLibs.SubprocMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.EmailRest (rW)

/-- The classes right above -/
def aboveP (c : String) : List String := match c with
  | "CalledProcessError" | "TimeoutExpired" => ["SubprocessError"]
  | "ConnectionError" | "ChildProcessError" | "ProcessLookupError" | "InterruptedError" | "PermissionError" | "FileNotFoundError" | "TimeoutError" => ["OSError"]
  | "BrokenPipeError" | "ConnectionResetError" => ["ConnectionError"]
  | "KeyError" | "IndexError" => ["LookupError"]
  | "UnicodeDecodeError" | "UnicodeEncodeError" => ["UnicodeError"]
  | "UnicodeError" => ["ValueError"]
  | "NotImplementedError" => ["RuntimeError"]
  | "ModuleNotFoundError" => ["ImportError"]
  | "UnboundLocalError" => ["NameError"]
  | "Exception" | "KeyboardInterrupt" | "GeneratorExit" | "SystemExit" => ["BaseException"]
  | "BaseException" => []
  | _ => ["Exception"]
def upP : Nat → String → String → Bool
  | 0, _, _ => false
  | n + 1, c, d => c == d || (aboveP d).any (upP n c)
def isExcP (c : String) : V → Bool
  | .pr (.at _ t) _ => upP 8 c (String.ofList (t.map Char.ofNat))
  | _ => false
def pW : World St V := { rW with
  isExc := isExcP
  call := fun n a => match n, a with
    | "-_", [.int a] => return .int (-a)
    | "_ += _", [.int a, .int b] => return .int (a + b)
    | "_ -= _", [.int a, .int b] => return .int (a - b)
    | n, a => rW.call n a }
/-- The names and values of a `**kwargs` -/
def kwIn (v : V) : List (String × V) := (pairs v).map fun p => (match p.1 with | .at 2 t => String.ofList (t.map Char.ofNat) | _ => "", p.2)
end PyLean.CoreLibs.SubprocMod

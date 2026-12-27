import PyLean.TextLibs.Em.QuoBody
import PyLean.TextLibs.Em.B64
import PyLean.TextLibs.Em.Str

/-! The world in which quoprimime and base64mime run on texts: the builtins and the functions of the module are the real ones. -/

namespace PyLean.TextLibs.Em

open PyLean PyLean.JsonMod PyLean.JsonMod.Any PyLean.TextLibs.Gp PyLean.TextLibs.Ck
open PyLean.JsonMod.DecObj (JM Exn Out raise lift)

/-- `re.sub('=[a-fA-F0-9]{2}', _unquote_match, t)`: every match from the left becomes the character with this code. -/
def subQ : PStr → PStr
  | 61 :: a :: b :: t => match hexD a, hexD b with
    | some x, some y => (16 * x + y) :: subQ t
    | _, _ => 61 :: subQ (a :: b :: t)
  | c :: t => c :: subQ t
  | [] => []

def quoCall (f : V) (args : List V) : JM St V V :=
  match f, args with
  | .glob "quote", [c] => quoteP emR0 c
  | .glob "unquote", [t] => unquoteP emR0 t
  | .glob "re.sub", [_, _, .str t, _] => pure (.str (subQ t))
  | _, _ => emBuiltin f args

def emQ : XWorld St V := { em with call := quoCall }

end PyLean.TextLibs.Em

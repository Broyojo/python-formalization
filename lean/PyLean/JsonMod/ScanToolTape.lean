import PyLean.JsonMod.AnyTape
import PyLean.JsonMod.ScanLaw
import PyLean.JsonMod.ToolMain

/-! The tape worlds of ScanObj.lean and ToolMain.lean: a scripted stream logs each operation and takes its outcome from the tape. -/

namespace PyLean.JsonMod.Any

open PyLean PyLean.JsonMod
open PyLean.JsonMod.DecObj (JM Exn Out raise lift)

def scanTape (lim : Nat) : ScanWorld St V where
  toOWorld := tape lim
  -- `re.Pattern.match(string, pos)`: `pos` is converted first
  number t i := do
    let i ← indexOf s!"'{i.typeName}' object cannot be interpreted as an integer" i
    if tooBig i then raise (.py (.overflowError "Python int too large to convert to C ssize_t")) else
    match t with
    | .str t => pure (numberAt t i)
    | .bytes _ => typeErr "cannot use a string pattern on a bytes-like object"
    | t => typeErr s!"expected string or bytes-like object, got '{t.typeName}'"

def toUnit (m : JM St V V) : JM St V Unit := do let _ ← m

def toolTape (lim : Nat) (fl : PStr → EVal) : ToolWorld St V where
  toOWorld := tape lim
  stdin := .ext 1
  stdout := .ext 2
  openFile p w := step "open" [.str p, .bool w]
  read f := do match ← step "read" [f] with
    | .str t => pure t
    | _ => outside
  readlines f := do match ← step "readlines" [f] with
    | .list l => l.items.mapM fun | .str t => pure t | _ => outside
    | _ => outside
  close f := toUnit (step "close" [f])
  enter f := toUnit (step "enter" [f])
  exit f := toUnit (step "exit" [f])
  write f t := toUnit (step "write" [f, .str t])
  canColorize f := do tapeTruth (← step "can_colorize" [f])
  theme f := step "theme" [f]
  fl := fl
  isValue o := match o with | .ext n => 50 ≤ n | _ => false

end PyLean.JsonMod.Any

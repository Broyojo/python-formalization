import PyLean.TextLibs.Tb.FormatSpec

/-!
Body of `TracebackException.__init__`, Lib/traceback.py:1133-1319. The objects for causes, contexts and members of groups are made by steps, with `_seen`.
-/

namespace PyLean.TextLibs.Tb

open PyLean PyLean.CoreLibs.Cli

section
variable {U O α : Type} (W : World U O)

/-- A part of an f-string: a text, `{o}`, `{o!a}`, `{o!r}`. -/
inductive Piece (O : Type)
  | lit (t : T)
  | obj (o : O)
  | asc (o : O)
  | rep (o : O)
def piece : Piece O → M U T
  | .lit t => pure t
  | .obj o => W.text o
  | .asc o => do W.text (← W.call "ascii(_)" [o])
  | .rep o => do W.text (← W.call "repr(_)" [o])
def fstr (l : List (Piece O)) : M U T := eachX (fun a p => do return a ++ (← piece W p)) l []
/-- `self._str += f"..."` -/
def addStr (stk : O) (l : List (Piece O)) : M U Unit := do
  let a ← W.attr "_str" stk
  let t ← fstr W l
  W.setattr "_str" stk (← W.call "_ += _" [a, W.str t])
/-- `exc_type and issubclass(exc_type, C)` -/
def isSub (ty : O) (c : String) : M U Bool := do
  let t ← W.truth ty
  if t = true then W.test s!"issubclass(_, {c})" [ty] else pure false
/-- `... and getattr(exc_value, a, None) is not None` -/
def isSubWith (ty e : O) (c a : String) : M U Bool := do
  let t ← isSub W ty c
  if t = true then do pure (!(W.isNone (← W.call s!"getattr(_, '{a}', None)" [e]))) else pure false
/-- The two forms of a suggestion: with the name in ASCII behind it if it is not ASCII itself. -/
def suggest (stk x : O) (plain other : List (Piece O)) : M U Unit := do
  let a ← W.truth (← W.call "_.isascii()" [x])
  if a = true then addStr W stk plain else addStr W stk other
/-- `x = getattr(e, a, None); self.n = x if x is None else str(x)` for a line number, :1176-1179 -/
def lineText (stk e : O) (a : String) : M U Unit := do
  let n ← W.attr a e
  let t ← if W.isNone n = true then pure W.none else W.call "str(_)" [n]
  W.setattr a stk t
def copyAttr (stk e : O) (a : String) : M U Unit := do W.setattr a stk (← W.attr a e)
/-- :1174-1185 -/
def initSyntax (stk e : O) : M U Unit := do
  copyAttr W stk e "filename"
  lineText W stk e "lineno"
  lineText W stk e "end_lineno"
  eachX (fun _ a => copyAttr W stk e a) ["text", "offset", "end_offset", "msg"] ()
  W.setattr "_is_syntax_error" stk (W.bool true)
  W.setattr "_exc_metadata" stk (← W.call "getattr(_, '_metadata', None)" [e])
def lit (s : String) : Piece O := .lit (cs s)
def meant (x : O) : List (Piece O) := [lit ". Did you mean: '", .obj x, lit "'?"]
def meant' (x : O) : List (Piece O) := [lit ". Did you mean: '", .obj x, lit "' (", .asc x, lit ")?"]
/-- `suggestion = _compute_suggestion_error(exc_value, exc_traceback, wrong_name)` and what is made of it; the suggestion. -/
def initSuggest (stk e tb wrong : O) (plain other : O → List (Piece O)) : M U O := do
  let x ← W.call "_compute_suggestion_error(_, _, _)" [e, tb, wrong]
  let t ← W.truth x
  if t = true then suggest W stk x (plain x) (other x)
  return x
/-- :1188-1194 -/
def initImport (stk e tb : O) : M U Unit := do
  let wrong ← W.call "getattr(_, 'name_from', None)" [e]
  let _ ← initSuggest W stk e tb wrong meant meant'
/-- :1196-1215 -/
def initModule (stk e tb : O) : M U Unit := do
  let name ← W.call "getattr(_, 'name', None)" [e]
  let std ← W.test "_ in _" [name, ← W.call "sys.stdlib_module_names" []]
  if std = true then
    let d ← fstr W [lit "Standard library module ", .rep name, lit " was not found"]
    W.setattr "_str" stk (← W.call "_MISSING_STDLIB_MODULE_MESSAGES.get(_, _)" [name, W.str d])
  else
    let ns ← W.truth (← W.call "sys.flags.no_site" [])
    if ns = true then addStr W stk [lit ". Site initialization is disabled, did you forget to add the site-packages directory to sys.path or to enable your virtual environment?"]
    else
      let abi ← W.call "_find_incompatible_extension_module(_)" [name]
      let t ← W.truth abi
      if t = true then addStr W stk [lit ". Although a module with this name was found for a different Python version (", .obj abi, lit ")."]
      else
        let x ← W.call "_compute_suggestion_error(_, _, _)" [e, tb, name]
        let t ← W.truth x
        if t = true then addStr W stk (meant x)
/-- :1218-1232 -/
def initAttribute (stk e tb : O) : M U Unit := do
  let wrong ← W.call "getattr(_, 'name', None)" [e]
  let has ← W.test "hasattr(_, 'obj')" [e]
  let hint ← if has = true then do W.call "_get_cross_language_hint(_, _)" [← W.attr "obj" e, wrong] else pure W.none
  let t ← W.truth hint
  if t = true then addStr W stk [lit ". ", .obj hint]
  else
    let _ ← initSuggest W stk e tb wrong (fun x => [lit ". Did you mean '.", .obj x, lit "' instead of '.", .obj wrong, lit "'?"])
      fun x => [lit ". Did you mean '.", .obj x, lit "' (", .asc x, lit ") instead of '.", .obj wrong, lit "' (", .asc wrong, lit ")?"]
/-- :1235-1246 -/
def initName (stk e tb : O) : M U Unit := do
  let wrong ← W.call "getattr(_, 'name', None)" [e]
  let x ← initSuggest W stk e tb wrong meant meant'
  let std ← if W.isNone wrong = true then pure false else do W.test "_ in _" [wrong, ← W.call "sys.stdlib_module_names" []]
  if std = true then
    let t ← W.truth x
    if t = true then addStr W stk [lit " Or did you forget to import '", .obj wrong, lit "'?"]
    else addStr W stk [lit ". Did you forget to import '", .obj wrong, lit "'?"]
/-- :1173-1246 -/
def initKind (stk ty e tb : O) : M U Unit := do
  let b ← isSub W ty "SyntaxError"
  if b = true then initSyntax W stk e else
  let b ← isSubWith W ty e "ImportError" "name_from"
  if b = true then initImport W stk e tb else
  let b ← isSub W ty "ModuleNotFoundError"
  if b = true then initModule W stk e tb else
  let b ← isSubWith W ty e "AttributeError" "name"
  if b = true then initAttribute W stk e tb else
  let b ← isSubWith W ty e "NameError" "name"
  if b = true then initName W stk e tb else pure ()

structure InitArgs (O : Type) where
  stk : O
  ty : O
  value : O
  tb : O
  limit : Opt O := none
  lookup : Opt O := none
  capture : Opt O := none
  compact : Opt O := none
  width : Opt O := none
  depth : Opt O := none
  save : Opt O := none
  seen : Opt O := none
def InitArgs.limit_ (a : InitArgs O) : O := a.limit.getD W.none
def InitArgs.lookup_ (a : InitArgs O) : O := a.lookup.getD (W.bool true)
def InitArgs.capture_ (a : InitArgs O) : O := a.capture.getD (W.bool false)
def InitArgs.width_ (a : InitArgs O) : O := a.width.getD (W.int 15)
def InitArgs.depth_ (a : InitArgs O) : O := a.depth.getD (W.int 10)

/-- `TracebackException(type(x), x, x.__traceback__, limit=limit, ..., _seen=_seen)`, where `ty` is `type(x)`, `x'` the object for `x` and `t` its traceback -/
def make (a : InitArgs O) (seen ty x t : O) : M U O :=
  W.call "TracebackException(_, _, _, limit=_, lookup_lines=_, capture_locals=_, max_group_width=_, max_group_depth=_, _seen=_)" [ty, x, t, a.limit_ W, a.lookup_ W, a.capture_ W, a.width_ W, a.depth_ W, seen]
/-- The object for `e.name`, or None: if `e` or the attribute is None, `need` is false, or the id was seen before. -/
def link (a : InitArgs O) (seen e : O) (name : String) (need : Bool) : M U O := do
  if W.isNone e = true then return W.none
  else
    let x ← W.attr name e
    if W.isNone x = true ∨ need = false then return W.none
    else
      let old ← W.test "_ in _" [← W.call "id(_)" [← W.attr name e], seen]
      if old = true then return W.none
      else
        let ty := W.typ (← W.attr name e)
        let x ← W.attr name e
        let t ← W.attr "__traceback__" (← W.attr name e)
        make W a seen ty x t
/-- `need_context`, :1273-1278 -/
def needContext (a : InitArgs O) (e cause : O) : M U Bool := do
  let c ← W.truth (a.compact.getD (W.bool false))
  if c = false then return true
  else if W.isNone cause = true ∧ W.isNone e = false then return !(← W.truth (← W.attr "__suppress_context__" e)) else return false
/-- `if x: queue.append((te.name, e.name))` -/
def push (te e x : O) (name : String) (q : List (O × O)) : M U (List (O × O)) := do
  let t ← W.truth x
  if t = true then return q ++ [(← W.attr name te, ← W.attr name e)] else return q
/-- A pass of the loop, :1257-1319, for the pair taken from the end of the queue; the new end. -/
def linkPass (n : Nat) (a : InitArgs O) (seen te e : O) (q : List (O × O)) : M U (List (O × O)) := do
  let cause ← link W a seen e "__cause__" true
  let need ← needContext W a e cause
  let context ← link W a seen e "__context__" need
  let group ← if W.isNone e = true then pure false else W.test "isinstance(_, BaseExceptionGroup)" [e]
  let l ← if group = true then mapX W n (← W.attr "exceptions" e) fun x => do make W a seen (W.typ x) x (← W.attr "__traceback__" x) else pure []
  W.setattr "__cause__" te cause
  W.setattr "__context__" te context
  W.setattr "exceptions" te (if group = true then W.lst l else W.none)
  let q ← push W te e cause "__cause__" q
  let q ← push W te e context "__context__" q
  if l.isEmpty = true then return q
  else
    let z ← W.call "zip(_, _)" [← W.attr "exceptions" te, ← W.attr "exceptions" e]
    let it ← W.call "iter(_)" [z]
    forX W (fun q x => do return q ++ [← W.pair x]) it n q
/-- `te, e = queue.pop(); ...` -/
def linkStep (n : Nat) (a : InitArgs O) (seen : O) (q : List (O × O)) : M U (List (O × O) ⊕ Unit) := match q.reverse with
  | [] => return .inr ()
  | (te, e) :: r => do return .inl (← linkPass W n a seen te e r.reverse)
/-- `while queue: ...` -/
def linkAll (n : Nat) (a : InitArgs O) (seen : O) : M U Unit := whileX (linkStep W n a seen) n [(a.stk, a.value)]
/-- The notes, or a list with a text that says that they could not be had, :1158-1162; `repr` is the builtin. -/
def initNotes (repr stk e : O) : M U Unit :=
  tryX (do W.setattr "__notes__" stk (← W.call "getattr(_, '__notes__', None)" [e])) fun x => if W.isExc "Exception" x = true then some (do
    let t ← W.text (← W.call "_safe_string(e, _, _)" [W.str (cs "__notes__"), repr])
    W.setattr "__notes__" stk (W.lst [W.str (cs "Ignored error getting __notes__: " ++ t)])) else none
/-- `TracebackException.__init__`, :1133-1319 -/
def teInit (repr : O) (n : Nat) (a : InitArgs O) : M U Unit := do
  let recursive := !W.isNone (a.seen.getD W.none)
  let seen ← if recursive = true then pure (a.seen.getD W.none) else W.call "set()" []
  let _ ← W.call "_.add(_)" [seen, ← W.call "id(_)" [a.value]]
  W.setattr "max_group_width" a.stk (a.width_ W)
  W.setattr "max_group_depth" a.stk (a.depth_ W)
  let g ← W.call "_walk_tb_with_full_positions(_)" [a.tb]
  W.setattr "stack" a.stk (← W.call "StackSummary._extract_from_extended_frame_gen(_, limit=_, lookup_lines=_, capture_locals=_)" [g, a.limit_ W, a.lookup_ W, a.capture_ W])
  let save ← W.truth (a.save.getD (W.bool true))
  W.setattr "_exc_type" a.stk (if save = true then a.ty else W.none)
  W.setattr "_str" a.stk (← W.call "_safe_string(_, _)" [a.value, W.str (cs "exception")])
  initNotes W repr a.stk a.value
  W.setattr "_is_syntax_error" a.stk (W.bool false)
  W.setattr "_have_exc_type" a.stk (W.bool !(W.isNone a.ty))
  let q ← if W.isNone a.ty = true then pure W.none else W.attr "__qualname__" a.ty
  W.setattr "exc_type_qualname" a.stk q
  let m ← if W.isNone a.ty = true then pure W.none else W.attr "__module__" a.ty
  W.setattr "exc_type_module" a.stk m
  initKind W a.stk a.ty a.value a.tb
  let look ← W.truth (a.lookup_ W)
  if look = true then let _ ← W.call "_._load_lines()" [a.stk]
  let sup ← if W.isNone a.value = true then pure (W.bool false) else W.attr "__suppress_context__" a.value
  W.setattr "__suppress_context__" a.stk sup
  if recursive = false then linkAll W n a seen
end
end PyLean.TextLibs.Tb

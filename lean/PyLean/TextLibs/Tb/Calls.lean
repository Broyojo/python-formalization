import PyLean.TextLibs.Tb.World

/-!
Bodies of Lib/traceback.py: the stand-in for a theme, the functions of the module that print and format, `_parse_value_tb`, `_safe_string`,
`_format_final_exc_line`, `TracebackException.from_exception` and `print`. An argument with a default is an `Option`: `none` is one that is not given.
-/

namespace PyLean.TextLibs.Tb

open PyLean PyLean.CoreLibs.Cli

/-! ### `_ShutdownTheme` and `_Sentinel` -/

/-- What the methods of the stand-in give: itself, a text, or the other operand. -/
inductive Stand (O : Type) where
  | self
  | text (t : T)
  | other (o : O)
section
variable {O : Type}
/-- `__getattr__`, :38; `__getitem__`, :39; `__format__`, :40; `__str__`, :41; `__add__` and `__radd__`, :42-43 -/
def standGetattr (_ : O) : Stand O := .self
def standGetitem (_ : O) : Stand O := .text []
def standFormat (_ : O) : Stand O := .text []
def standStr : Stand O := .text []
def standAdd (o : O) : Stand O := .other o
/-- `_Sentinel.__repr__`, :140-141 -/
def sentinelRepr : T := cs "<implicit>"
end

section
variable {U O : Type} (W : World U O)

/-- `_safe_get_theme(*, force_color=False, force_no_color=False)`, :49-55; `stand` is the global `_shutdown_theme`. -/
def safeGetTheme (stand : O) (fc fnc : Opt O) : M U O :=
  tryX (W.call "_colorize.get_theme(force_color=_, force_no_color=_)" [fc.getD (W.bool false), fnc.getD (W.bool false)])
    fun e => if W.isExc "ImportError" e = true then some (pure stand) else none
/-- `_safe_can_colorize(*, file=None)`, :58-62 -/
def safeCanColorize (file : Opt O) : M U O :=
  tryX (W.call "_colorize.can_colorize(file=_)" [file.getD W.none]) fun e => if W.isExc "ImportError" e = true then some (pure (W.bool false)) else none

/-! ### Printing and formatting lists and tracebacks -/

/-- `print(item, file=file, end="")` for each item of what `it` gives. -/
def printAll (n : Nat) (o file : O) : M U Unit := do
  let it ← W.call "iter(_)" [o]
  forX W (fun _ x => do let _ ← W.call "print(_, file=_, end=_)" [x, file, W.str []]; pure ()) it n ()
/-- `print_list(extracted_list, file=None)`, :70-76 -/
def printList (n : Nat) (l : O) (file : Opt O) : M U Unit := do
  let file := file.getD W.none
  let file ← if W.isNone file = true then W.call "sys.stderr" [] else pure file
  let x ← W.call "StackSummary.from_list(_)" [l]
  let x ← W.call "_.format()" [x]
  printAll W n x file
/-- `format_list(extracted_list)`, :78-90 -/
def formatList (l : O) : M U O := do
  let x ← W.call "StackSummary.from_list(_)" [l]
  W.call "_.format()" [x]
/-- `print_tb(tb, limit=None, file=None)`, :96-104 -/
def printTb (tb : O) (limit file : Opt O) : M U Unit := do
  let x ← W.call "extract_tb(_, limit=_)" [tb, limit.getD W.none]
  let _ ← W.call "print_list(_, file=_)" [x, file.getD W.none]
/-- `format_tb(tb, limit=None)`, :106-108 -/
def formatTb (tb : O) (limit : Opt O) : M U O := do
  let x ← W.call "extract_tb(_, limit=_)" [tb, limit.getD W.none]
  W.call "_.format()" [x]
/-- `extract_tb(tb, limit=None)`, :110-124 -/
def extractTb (tb : O) (limit : Opt O) : M U O := do
  let g ← W.call "_walk_tb_with_full_positions(_)" [tb]
  W.call "StackSummary._extract_from_extended_frame_gen(_, limit=_)" [g, limit.getD W.none]

/-! ### Printing and formatting exceptions -/

/-- `_parse_value_tb(exc, value, tb)`, :145-157 -/
def parseValueTb (exc value tb : O) : M U (O × O) := do
  if W.same value W.sentinel != W.same tb W.sentinel then raise (.valueError "Both or neither of value and tb must be given")
  else if (W.same value tb && W.same tb W.sentinel) = true then
    if W.isNone exc = false then
      if (← W.test "isinstance(_, BaseException)" [exc]) = true then return (exc, ← W.attr "__traceback__" exc)
      else
        let n ← W.text (← W.attr "__name__" (W.typ exc))
        raise (.typeError s!"Exception expected for value, {String.ofList (n.map Char.ofNat)} found")
    else return (W.none, W.none)
  else return (value, tb)
/-- `print_exception(exc, /, value=_sentinel, tb=_sentinel, limit=None, file=None, chain=True, **kwargs)`, :160-175; of `kwargs` only `colorize` is read. -/
def printException (exc : O) (value tb limit file chain colorize : Opt O) : M U Unit := do
  let p ← W.pair (← W.call "_parse_value_tb(_, _, _)" [exc, value.getD W.sentinel, tb.getD W.sentinel])
  let te ← W.call "TracebackException(_, _, _, limit=_, compact=_)" [W.typ p.1, p.1, p.2, limit.getD W.none, W.bool true]
  let _ ← W.call "_.print(file=_, chain=_, colorize=_)" [te, file.getD W.none, chain.getD (W.bool true), colorize.getD (W.bool false)]
/-- `_print_exception_bltin(exc, file=None, /)`, :181-185 -/
def printExceptionBltin (exc : O) (file : Opt O) : M U O := do
  let file := file.getD W.none
  let file ← if W.isNone file = true then
      if W.isNone (← W.call "sys.stderr" []) = false then W.call "sys.stderr" [] else W.call "sys.__stderr__" []
    else pure file
  let c ← W.call "_safe_can_colorize(file=_)" [file]
  W.call "print_exception(_, limit=_, file=_, colorize=_)" [exc, W.builtinLimit, file, c]
/-- `format_exception(exc, /, value=_sentinel, tb=_sentinel, limit=None, chain=True, **kwargs)`, :188-201 -/
def formatException (exc : O) (value tb limit chain colorize : Opt O) : M U O := do
  let p ← W.pair (← W.call "_parse_value_tb(_, _, _)" [exc, value.getD W.sentinel, tb.getD W.sentinel])
  let te ← W.call "TracebackException(_, _, _, limit=_, compact=_)" [W.typ p.1, p.1, p.2, limit.getD W.none, W.bool true]
  let g ← W.call "_.format(chain=_, colorize=_)" [te, chain.getD (W.bool true), colorize.getD (W.bool false)]
  W.call "list(_)" [g]
/-- `format_exception_only(exc, /, value=_sentinel, *, show_group=False, **kwargs)`, :204-223 -/
def formatExceptionOnly (exc : O) (value showGroup colorize : Opt O) : M U O := do
  let value := value.getD W.sentinel
  let value := if W.same value W.sentinel = true then exc else value
  let te ← W.call "TracebackException(_, _, _, compact=_)" [W.typ value, value, W.none, W.bool true]
  let g ← W.call "_.format_exception_only(show_group=_, colorize=_)" [te, showGroup.getD (W.bool false), colorize.getD (W.bool false)]
  W.call "list(_)" [g]
/-- `_safe_string(value, what, func=str)`, :242-246, for a text `what`; `str` is the default of `func`. -/
def safeString (str value : O) (what : T) (func : Opt O) : M U O :=
  let func := func.getD str
  tryX (W.call "_(_)" [func, value]) fun _ => some do
    let n ← W.text (← W.attr "__name__" func)
    return W.str (cs "<" ++ what ++ cs " " ++ n ++ cs "() failed>")
/-- `{theme.name}` -/
def color (theme : O) (n : String) : M U T := do W.text (← W.attr n theme)
/-- `theme = _safe_get_theme(force_color=True).traceback` or `_safe_get_theme(force_no_color=True).traceback` -/
def themeFor (colorize : O) : M U O := do
  if (← W.truth colorize) = true then W.attr "traceback" (← W.call "_safe_get_theme(force_color=_)" [W.bool true])
  else W.attr "traceback" (← W.call "_safe_get_theme(force_no_color=_)" [W.bool true])
/-- `_format_final_exc_line(etype, value, *, insert_final_newline=True, colorize=False)`, :228-239 -/
def formatFinalExcLine (etype value : O) (newline colorize : Opt O) : M U T := do
  let v ← W.call "_safe_string(_, _)" [value, W.str (cs "exception")]
  let e := if (← W.truth (newline.getD (W.bool true))) = true then [10] else []
  let th ← themeFor W (colorize.getD (W.bool false))
  let bare ← if W.isNone value = true then pure true else do pure (!(← W.truth v))
  if bare = true then return (← color W th "type") ++ (← W.text etype) ++ (← color W th "reset") ++ e
  else return (← color W th "type") ++ (← W.text etype) ++ (← color W th "reset") ++ cs ": " ++ (← color W th "message") ++ (← W.text v) ++ (← color W th "reset") ++ e
/-- `print_exc(limit=None, file=None, chain=True, **kwargs)`, :250-252; `kw` is the dict `kwargs`. -/
def printExc (limit file chain : Opt O) (kw : O) : M U Unit := do
  let e ← W.call "sys.exception()" []
  let _ ← W.call "print_exception(_, limit=_, file=_, chain=_, **_)" [e, limit.getD W.none, file.getD W.none, chain.getD (W.bool true), kw]
/-- `format_exc(limit=None, chain=True)`, :254-256 -/
def formatExc (limit chain : Opt O) : M U O := do
  let e ← W.call "sys.exception()" []
  let l ← W.call "format_exception(_, limit=_, chain=_)" [e, limit.getD W.none, chain.getD (W.bool true)]
  W.call "''.join(_)" [l]
/-- `print_last(limit=None, file=None, chain=True)`, :258-267 -/
def printLast (limit file chain : Opt O) : M U Unit := do
  let gone ← if (← W.test "hasattr(sys, 'last_exc')" []) = false then do pure (!(← W.test "hasattr(sys, 'last_type')" [])) else pure false
  if gone = true then raise (.valueError "no last exception")
  else
    if (← W.test "hasattr(sys, 'last_exc')" []) = true then
      let e ← W.call "sys.last_exc" []
      let _ ← W.call "print_exception(_, limit=_, file=_, chain=_)" [e, limit.getD W.none, file.getD W.none, chain.getD (W.bool true)]
    else
      let t ← W.call "sys.last_type" []
      let v ← W.call "sys.last_value" []
      let b ← W.call "sys.last_traceback" []
      let _ ← W.call "print_exception(_, _, _, limit=_, file=_, chain=_)" [t, v, b, limit.getD W.none, file.getD W.none, chain.getD (W.bool true)]

/-! ### Stacks -/

/-- `if f is None: f = sys._getframe().f_back` -/
def frameOr (f : O) : M U O := do
  if W.isNone f = true then W.attr "f_back" (← W.call "sys._getframe()" []) else pure f
/-- `print_stack(f=None, limit=None, file=None)`, :274-283 -/
def printStack (f limit file : Opt O) : M U Unit := do
  let f ← frameOr W (f.getD W.none)
  let x ← W.call "extract_stack(_, limit=_)" [f, limit.getD W.none]
  let _ ← W.call "print_list(_, file=_)" [x, file.getD W.none]
/-- `format_stack(f=None, limit=None)`, :286-290 -/
def formatStack (f limit : Opt O) : M U O := do
  let f ← frameOr W (f.getD W.none)
  let x ← W.call "extract_stack(_, limit=_)" [f, limit.getD W.none]
  W.call "format_list(_)" [x]
/-- `extract_stack(f=None, limit=None)`, :293-305 -/
def extractStack (f limit : Opt O) : M U O := do
  let f ← frameOr W (f.getD W.none)
  let g ← W.call "walk_stack(_)" [f]
  let x ← W.call "StackSummary.extract(_, limit=_)" [g, limit.getD W.none]
  let _ ← W.call "_.reverse()" [x]
  return x
/-- `clear_frames(tb)`, :308-316, for at most `n` entries -/
def clearFrames (n : Nat) (tb : O) : M U Unit := whileX (fun tb => do
  if W.isNone tb = true then return .inr ()
  else
    tryX (do let _ ← W.call "_.clear()" [← W.attr "tb_frame" tb]) fun e => if W.isExc "RuntimeError" e = true then some (pure ()) else none
    return .inl (← W.attr "tb_next" tb)) n tb
/-- `TracebackException.from_exception(cls, exc, *args, **kwargs)`, :1322-1324 -/
def fromException (cls exc : O) (args : List O) (kw : O) : M U O := do
  let tb ← W.attr "__traceback__" exc
  W.call "_(_, _, _, *_, **_)" ([cls, W.typ exc, exc, tb] ++ args ++ [kw])
/-- `TracebackException.print(self, *, file=None, chain=True, **kwargs)`, :1719-1725 -/
def tePrint (n : Nat) (self : O) (file chain colorize : Opt O) : M U Unit := do
  let file := file.getD W.none
  let file ← if W.isNone file = true then W.call "sys.stderr" [] else pure file
  let g ← W.call "_.format(chain=_, colorize=_)" [self, chain.getD (W.bool true), colorize.getD (W.bool false)]
  printAll W n g file
end
end PyLean.TextLibs.Tb

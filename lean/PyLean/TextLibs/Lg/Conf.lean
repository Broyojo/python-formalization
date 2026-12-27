import PyLean.TextLibs.Lg.Base

/-! Lib/logging/__init__.py:2017-2254, 2322-2369, CPython 3.15.2: `basicConfig` and the functions of the module -/

namespace PyLean.TextLibs.Lg

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Op (fmt join oneOf over)
open PyLean.CoreLibs.Cli (raise tryX cs)

section
variable {U O : Type} (W : World U O)

/-- `kwargs.pop(name, default)` -/
def pop (kw : O) (n : String) (d : O) : M U O O := W.call "_.pop(_, _)" [kw, W.s n, d]
/-- `name in kwargs` -/
def given (kw : O) (n : String) : M U O Bool := W.test "_ in _" [W.s n, kw]
/-- `len(root.handlers) == 0` -/
def bare : M U O Bool := do return (← W.num "len(_)" [← W.attr "handlers" (W.glob "root")]) == 0
/-- Lib/logging/__init__.py:2104-2106 -/
def dropAll (n : Nat) : M U O Unit := do
  over W n (← W.call "_[:]" [← W.attr "handlers" (W.glob "root")]) () fun _ x => do
    do_ W "_.removeHandler(_)" [W.glob "root", x]
    do_ W "_.close()" [x]
/-- Lib/logging/__init__.py:2109-2116 -/
def clash (kw handlers : O) : M U O Unit := do
  if W.isNone handlers = true then
    if (← andM (given W kw "stream") (given W kw "filename")) = true then fail W "ValueError" (cs "'stream' and 'filename' should not be specified together")
  else if (← orM (given W kw "stream") (given W kw "filename")) = true then fail W "ValueError" (cs "'stream' or 'filename' should not be specified together with 'handlers'")
/-- Lib/logging/__init__.py:2118-2129: the one handler that is made here -/
def makeHandler (kw encoding errors : O) : M U O O := do
  let filename ← pop W kw "filename" W.none
  let mode ← pop W kw "filemode" (W.s "a")
  if (← W.truth filename) = true then
    if (← W.test "_ in _" [W.s "b", mode]) = true then W.call "FileHandler(_, _, encoding=_, errors=_)" [filename, mode, encoding, W.none]
    else W.call "FileHandler(_, _, encoding=_, errors=_)" [filename, mode, ← W.call "io.text_encoding(_)" [encoding], errors]
  else W.call "StreamHandler(_)" [← pop W kw "stream" W.none]
/-- Lib/logging/__init__.py:2131-2143 -/
def makeFormatter (kw : O) : M U O O := do
  let f ← pop W kw "formatter" W.none
  if W.isNone f = true then
    let dfs ← pop W kw "datefmt" W.none
    let style ← pop W kw "style" (W.s "%")
    if (← W.test "_ in _" [style, W.glob "_STYLES"]) = false then
      failF W "ValueError" "Style must be one of: %s" (← join W "," (← W.call "_.keys()" [W.glob "_STYLES"]))
    else
      let fs ← pop W kw "format" (← W.call "_[_]" [← W.call "_[_]" [W.glob "_STYLES", style], W.int 1])
      W.call "Formatter(_, _, _)" [fs, dfs, style]
  else
    if (← given W kw "datefmt") = true then fail W "ValueError" (cs "'datefmt' should not be specified together with 'formatter'")
    else if (← given W kw "format") = true then fail W "ValueError" (cs "'format' should not be specified together with 'formatter'")
    else if (← given W kw "style") = true then fail W "ValueError" (cs "'style' should not be specified together with 'formatter'")
    else return f
/-- Lib/logging/__init__.py:2145-2147 -/
def hang (f x : O) : M U O Unit := do
  if W.isNone (← W.attr "formatter" x) = true then do_ W "_.setFormatter(_)" [x, f]
  do_ W "_.addHandler(_)" [W.glob "root", x]
/-- Lib/logging/__init__.py:2108-2153, for a root logger without handlers -/
def configure (n : Nat) (kw encoding errors : O) : M U O Unit := do
  let handlers ← pop W kw "handlers" W.none
  clash W kw handlers
  if W.isNone handlers = true then
    let x ← makeHandler W kw encoding errors
    hang W (← makeFormatter W kw) x
  else
    let f ← makeFormatter W kw
    over W n handlers () fun _ x => hang W f x
  let level ← pop W kw "level" W.none
  if W.isNone level = false then do_ W "_.setLevel(_)" [W.glob "root", level]
  if (← W.truth kw) = true then failF W "ValueError" "Unrecognised argument(s): %s" (← join W ", " (← W.call "_.keys()" [kw]))
/-- Lib/logging/__init__.py:2017-2153. `kw` is the dict of the keyword arguments. -/
def basicConfig (n : Nat) : O → M U O Unit := fun kw => locked W do
  let force ← pop W kw "force" (W.bool false)
  let encoding ← pop W kw "encoding" W.none
  let errors ← pop W kw "errors" (W.s "backslashreplace")
  if (← W.truth force) = true then dropAll W n
  if (← bare W) = true then configure W n kw encoding errors
/-- Lib/logging/__init__.py:2160-2168 -/
def getLogger : Option O → M U O O := fun name => do
  let name := name.getD W.none
  let c ← orM (do return !(← W.truth name)) (andM (W.test "isinstance(_, str)" [name]) (do W.test "_ == _" [name, ← W.attr "name" (W.glob "root")]))
  if c = true then return W.glob "root" else W.call "_.getLogger(_)" [← now W "Logger.manager", name]
/-- `if len(root.handlers) == 0: basicConfig()` and then `root.n(msg, *args, **kwargs)`: Lib/logging/__init__.py:2170-2178, 2186-2194, 2204-2212, 2219-2227, 2229-2237 -/
def rootLog (n : String) : O × O × O → M U O Unit := fun (msg, args, kw) => do
  if (← bare W) = true then do_ W "basicConfig()" []
  do_ W n [W.glob "root", msg, args, kw]
/-- `n(msg, *args, **kwargs)`: Lib/logging/__init__.py:2180-2184 -/
def modFatal : O × O × O → M U O Unit := fun (msg, args, kw) => do_ W "critical(_, *_, **_)" [msg, args, kw]
/-- Lib/logging/__init__.py:2196-2202 -/
def modException : O × O × O × Option O → M U O Unit := fun (msg, args, kw, e) => do_ W "error(_, *_, exc_info=_, **_)" [msg, args, e.getD (W.bool true), kw]
/-- Lib/logging/__init__.py:2214-2217 -/
def modWarn : O × O × O → M U O Unit := fun (msg, args, kw) => do
  do_ W "_.warn(_, _, _)" [W.glob "warnings", W.s "The 'warn' function is deprecated, use 'warning' instead", W.glob "DeprecationWarning", W.int 2]
  do_ W "warning(_, *_, **_)" [msg, args, kw]
/-- Lib/logging/__init__.py:2239-2247 -/
def modLog : O × O × O × O → M U O Unit := fun (level, msg, args, kw) => do
  if (← bare W) = true then do_ W "basicConfig()" []
  do_ W "_.log(_, _, *_, **_)" [W.glob "root", level, msg, args, kw]
/-- Lib/logging/__init__.py:2249-2254 -/
def disable : Option O → M U O Unit := fun level => do
  W.setattr "disable" (← W.attr "manager" (W.glob "root")) (level.getD (W.int 50))
  do_ W "_._clear_cache()" [← W.attr "manager" (W.glob "root")]
structure WarnArgs (O : Type) where
  message : O
  category : O
  filename : O
  lineno : O
  file : Option O
  line : Option O
/-- Lib/logging/__init__.py:2322-2340 -/
def showWarning : WarnArgs O → M U O Unit := fun a => do
  let file := a.file.getD W.none
  let line := a.line.getD W.none
  if W.isNone file = false then
    if W.isNone (← now W "_warnings_showwarning") = false then
      do_ W "_(_, _, _, _, _, _)" [← now W "_warnings_showwarning", a.message, a.category, a.filename, a.lineno, file, line]
  else
    let t ← W.call "_.formatwarning(_, _, _, _, _)" [W.glob "warnings", a.message, a.category, a.filename, a.lineno, line]
    let l ← W.call "getLogger(_)" [W.s "py.warnings"]
    if (← W.truth (← W.attr "handlers" l)) = false then do_ W "_.addHandler(_)" [l, ← W.call "NullHandler()" []]
    do_ W "_.warning(_)" [l, ← W.call "str(_)" [t]]
/-- Lib/logging/__init__.py:2342-2356 -/
def captureWarnings : O → M U O Unit := fun capture => do
  if (← W.truth capture) = true then
    if W.isNone (← now W "_warnings_showwarning") = true then
      do_ W "_warnings_showwarning = _" [← W.attr "showwarning" (W.glob "warnings")]
      W.setattr "showwarning" (W.glob "warnings") (W.glob "_showwarning")
  else if W.isNone (← now W "_warnings_showwarning") = false then
    W.setattr "showwarning" (W.glob "warnings") (← now W "_warnings_showwarning")
    do_ W "_warnings_showwarning = _" [W.none]
/-- Lib/logging/__init__.py:2359-2369. The dict is made here with these two texts. -/
def moduleGetattr : O → M U O O := fun name => do
  if (← oneOf W name ["__version__", "__date__"]) = true then
    do_ W "from warnings import _deprecated" []
    do_ W "_deprecated(_, remove=_)" [name, W.tup [W.int 3, W.int 20]]
    W.call "{_: _, _: _}[_]" [W.s "__version__", W.s "0.5.1.2", W.s "__date__", W.s "07 February 2010", name]
  else fail W "AttributeError" (cs "module 'logging' has no attribute " ++ (← W.repr name))
end
end PyLean.TextLibs.Lg

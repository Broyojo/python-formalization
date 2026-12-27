import PyLean.TextLibs.Lg.Base

/-!
Lib/logging/config.py:54-499, CPython 3.15.2: fileConfig and its helpers, the containers that convert, and BaseConfigurator. The world is that of Lg/Base.lean. A list or a dict that a function makes and changes is an object of the outside too (`[]`, `{}`), and what is done with it
are steps; so is each question `x in y`. `raise v from e` sets `__cause__` of the new exception and raises it. `logging.root`, `logging._lock`, `logging._handlers` and `logging._handlerList` are read when the source does so.
-/

namespace PyLean.TextLibs.Lf

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Lg (now onAll failF)
open PyLean.TextLibs.Op (fmt over)
open PyLean.CoreLibs.Cli (raise tryX finallyX cs)

section
variable {U O : Type} (W : World U O)

/-- `l[x]` -/
def idx (l x : O) : M U O O := W.call "_[_]" [l, x]
/-- `x in l` -/
def isIn (x l : O) : M U O Bool := W.test "_ in _" [x, l]
/-- `raise C(m) from e` -/
def raiseFrom {α : Type} (c : String) (m e : O) : M U O α := do
  W.setattr "__cause__" (W.exc c [m]) e
  raise (W.exc c [m])
/-- `raise C(t % x) from e` -/
def failFrom {α : Type} (c t : String) (x e : O) : M U O α := do raiseFrom W c (← fmt W t x) e
/-- `list(map(str.strip, l))` without the list -/
def splitKeys (l : O) : M U O O := do W.call "_strip_spaces(_)" [← W.call "_.split(_)" [l, W.s ","]]

/-! ### fileConfig -/

/-- Lib/logging/config.py:74-82 -/
def newParser (fname defaults encoding : O) : M U O O :=
  tryX (do
      let cp ← W.call "configparser.ConfigParser(_)" [defaults]
      if (← W.test "hasattr(_, 'readline')" [fname]) = true then do_ W "_.read_file(_)" [cp, fname]
      else do
        let e ← W.call "io.text_encoding(_)" [encoding]
        do_ W "_.read(_, encoding=_)" [cp, fname, e]
      return cp)
    (on W "configparser.ParsingError" fun e => do
      let a ← W.text fname
      let b ← W.text e
      fail W "RuntimeError" (a ++ cs " is invalid: " ++ b))
/-- Lib/logging/config.py:71-82 -/
def readConfig (fname defaults encoding : O) : M U O O := do
  if (← W.test "isinstance(_, configparser.RawConfigParser)" [fname]) = true then return fname else newParser W fname defaults encoding
structure FileArgs (O : Type) where
  fname : O
  defaults : Option O
  disable : Option O
  encoding : Option O
/-- Lib/logging/config.py:54-92 -/
def fileConfig : FileArgs O → M U O Unit := fun a => do
  do_ W "import configparser" []
  if (← W.test "isinstance(_, str)" [a.fname]) = true then
    if (← asks W "os.path.exists(_)" [a.fname]) = false then
      fail W "FileNotFoundError" ((← W.text a.fname) ++ cs " doesn't exist")
    else if (← asks W "os.path.getsize(_)" [a.fname]) = false then
      fail W "RuntimeError" ((← W.text a.fname) ++ cs " is an empty file")
  let cp ← readConfig W a.fname (a.defaults.getD W.none) (a.encoding.getD W.none)
  let formatters ← W.call "_create_formatters(_)" [cp]
  withX W (← now W "logging._lock") fun _ => do
    do_ W "_clearExistingHandlers()" []
    let handlers ← W.call "_install_handlers(_, _)" [cp, formatters]
    do_ W "_install_loggers(_, _, _)" [cp, handlers, a.disable.getD (W.bool true)]
/-- `getattr(found, n)`, and after an AttributeError of it an import by `imp` and the same again -/
def attrOrImport (imp : O → M U O Unit) (found used n : O) : M U O O :=
  tryX (W.call "getattr(_, _)" [found, n]) (on W "AttributeError" fun _ => do
    imp used
    W.call "getattr(_, _)" [found, n])
/-- Lib/logging/config.py:95-107 -/
def resolveName (n : Nat) : O → M U O O := fun name => do
  let name ← W.call "_.split(_)" [name, W.s "."]
  let used ← W.call "_.pop(_)" [name, W.int 0]
  let found ← W.call "__import__(_)" [used]
  let r ← over W n name (used, found) fun (used, found) n => do
    let used ← W.call "_ + _" [← W.call "_ + _" [used, W.s "."], n]
    return (used, ← attrOrImport W (fun u => do_ W "__import__(_)" [u]) found used n)
  return r.2
/-- Lib/logging/config.py:109-110 -/
def stripSpaces : O → M U O O := fun l => W.call "map(_, _)" [W.glob "str.strip", l]
/-- `cp.get(section, name, raw=True, fallback=f)` -/
def option (cp sect : O) (n : String) (f : O) : M U O O := W.call "_.get(_, _, raw=_, fallback=_)" [cp, sect, W.s n, W.bool true, f]
/-- `eval(x, vars(logging))` -/
def evalIn (x : O) : M U O O := do W.call "eval(_, _)" [x, ← W.call "vars(_)" [W.glob "logging"]]
/-- One pass of the loop, Lib/logging/config.py:120-137 -/
def oneFormatter (cp formatters form : O) : M U O Unit := do
  let sect ← fmt W "formatter_%s" form
  let fs ← option W cp sect "format" W.none
  let dfs ← option W cp sect "datefmt" W.none
  let stl ← option W cp sect "style" (W.s "%")
  let defaults ← option W cp sect "defaults" W.none
  let cn ← W.call "_.get(_)" [← idx W cp sect, W.s "class"]
  let c ← if (← W.truth cn) = true then W.call "_resolve(_)" [cn] else pure (W.glob "logging.Formatter")
  let f ← if W.isNone defaults = false then do
      let d ← evalIn W defaults
      W.call "_(_, _, _, defaults=_)" [c, fs, dfs, stl, d]
    else W.call "_(_, _, _)" [c, fs, dfs, stl]
  do_ W "_[_] = _" [formatters, form, f]
/-- Lib/logging/config.py:112-138 -/
def createFormatters (n : Nat) : O → M U O O := fun cp => do
  let l ← idx W (← idx W cp (W.s "formatters")) (W.s "keys")
  if (← W.num "len(_)" [l]) = 0 then W.call "{}" [] else
  let l ← splitKeys W l
  let formatters ← W.call "{}" []
  over W n l () fun _ form => oneFormatter W cp formatters form
  return formatters
/-- One pass of the loop, Lib/logging/config.py:150-173 -/
def oneHandler (cp formatters handlers fixups hand : O) : M U O Unit := do
  let sect ← idx W cp (← fmt W "handler_%s" hand)
  let klass ← idx W sect (W.s "class")
  let f ← W.call "_.get(_, _)" [sect, W.s "formatter", W.s ""]
  let klass ← tryX (evalIn W klass) (onAny W ["AttributeError", "NameError"] fun _ => W.call "_resolve(_)" [klass])
  let args ← evalIn W (← W.call "_.get(_, _)" [sect, W.s "args", W.s "()"])
  let kwargs ← evalIn W (← W.call "_.get(_, _)" [sect, W.s "kwargs", W.s "{}"])
  let h ← W.call "_(*_, **_)" [klass, args, kwargs]
  W.setattr "name" h hand
  if (← isIn W (W.s "level") sect) = true then do_ W "_.setLevel(_)" [h, ← idx W sect (W.s "level")]
  if (← W.num "len(_)" [f]) ≠ 0 then do_ W "_.setFormatter(_)" [h, ← idx W formatters f]
  if (← W.test "issubclass(_, logging.handlers.MemoryHandler)" [klass]) = true then
    let t ← W.call "_.get(_, _)" [sect, W.s "target", W.s ""]
    if (← W.num "len(_)" [t]) ≠ 0 then do_ W "_.append(_)" [fixups, W.tup [h, t]]
  do_ W "_[_] = _" [handlers, hand, h]
/-- Lib/logging/config.py:141-177 -/
def installHandlers (n : Nat) : O × O → M U O O := fun (cp, formatters) => do
  let l ← idx W (← idx W cp (W.s "handlers")) (W.s "keys")
  if (← W.num "len(_)" [l]) = 0 then W.call "{}" [] else
  let l ← splitKeys W l
  let handlers ← W.call "{}" []
  let fixups ← W.call "[]" []
  over W n l () fun _ hand => oneHandler W cp formatters handlers fixups hand
  over W n fixups () fun _ x => do
    let (h, t) ← W.pair x
    do_ W "_.setTarget(_)" [h, ← idx W handlers t]
  return handlers
/-- Lib/logging/config.py:179-199 -/
def existingLoggers (n : Nat) : O × O × O → M U O Unit := fun (existing, children, disable) => do
  let root ← now W "logging.root"
  over W n existing () fun _ log => do
    let logger ← idx W (← W.attr "loggerDict" (← W.attr "manager" root)) log
    if (← isIn W log children) = true then
      if (← W.test "isinstance(_, logging.PlaceHolder)" [logger]) = false then
        do_ W "_.setLevel(_)" [logger, W.int 0]
        W.setattr "handlers" logger (← W.call "[]" [])
        W.setattr "propagate" logger (W.bool true)
    else W.setattr "disabled" logger disable
/-- The names of all loggers and placeholders, sorted -/
def loggerNames (root : O) : M U O O := do
  let l ← W.call "list(_)" [← W.call "_.keys()" [← W.attr "loggerDict" (← W.attr "manager" root)]]
  do_ W "_.sort()" [l]
  return l
/-- `for h in logger.handlers[:]: logger.removeHandler(h)` -/
def dropHandlers (n : Nat) (logger : O) : M U O Unit := do
  over W n (← W.call "_[:]" [← W.attr "handlers" logger]) () fun _ h => do_ W "_.removeHandler(_)" [logger, h]
/-- Lib/logging/config.py:248-257 and 648-657: the names after `name` that go on with a dot are put into `children`, and `name` is taken out. -/
def takeOut (n : Nat) (existing children name : O) : M U O Unit := do
  if (← isIn W name existing) = true then
    let i ← W.call "_ + _" [← W.call "_.index(_)" [existing, name], W.int 1]
    let pre ← W.call "_ + _" [name, W.s "."]
    let k ← W.num "len(_)" [pre]
    let m ← W.num "len(_)" [existing]
    whileX W (fun i => do
      if (← W.test "_ < _" [i, W.int m]) = false then return .inr () else
      if (← W.test "_ == _" [← W.call "_[:_]" [← idx W existing i, W.int k], pre]) = true then do_ W "_.append(_)" [children, ← idx W existing i]
      return .inl (← W.call "_ += _" [i, W.int 1])) n i
    do_ W "_.remove(_)" [existing, name]
/-- Lib/logging/config.py:217-222 and 265-270 -/
def giveHandlers (n : Nat) (sect logger handlers : O) : M U O Unit := do
  let l ← idx W sect (W.s "handlers")
  if (← W.num "len(_)" [l]) ≠ 0 then
    let l ← splitKeys W l
    over W n l () fun _ hand => do do_ W "_.addHandler(_)" [logger, ← idx W handlers hand]
/-- `if "level" in section: logger.setLevel(section["level"])` -/
def giveLevel (sect logger : O) : M U O Unit := do
  if (← isIn W (W.s "level") sect) = true then
    let l ← idx W sect (W.s "level")
    do_ W "_.setLevel(_)" [logger, l]
/-- One pass of the loop, Lib/logging/config.py:243-270 -/
def oneLogger (n : Nat) (cp handlers existing children log : O) : M U O Unit := do
  let sect ← idx W cp (← fmt W "logger_%s" log)
  let qn ← idx W sect (W.s "qualname")
  let propagate ← W.call "_.getint(_, fallback=_)" [sect, W.s "propagate", W.int 1]
  let logger ← W.call "logging.getLogger(_)" [qn]
  takeOut W n existing children qn
  giveLevel W sect logger
  dropHandlers W n logger
  W.setattr "propagate" logger propagate
  W.setattr "disabled" logger (W.int 0)
  giveHandlers W n sect logger handlers
/-- Lib/logging/config.py:201-285 -/
def installLoggers (n : Nat) : O × O × O → M U O Unit := fun (cp, handlers, disable) => do
  let l ← idx W (← idx W cp (W.s "loggers")) (W.s "keys")
  let l ← W.call "list(_)" [← splitKeys W l]
  do_ W "_.remove(_)" [l, W.s "root"]
  let sect ← idx W cp (W.s "logger_root")
  let root ← now W "logging.root"
  giveLevel W sect root
  dropHandlers W n root
  giveHandlers W n sect root handlers
  let existing ← loggerNames W root
  let children ← W.call "[]" []
  over W n l () fun _ log => oneLogger W n cp handlers existing children log
  do_ W "_handle_existing_loggers(_, _, _)" [existing, children, disable]
/-- Lib/logging/config.py:288-292 -/
def clearHandlers : Unit → M U O Unit := fun _ => do
  do_ W "_.clear()" [← now W "logging._handlers"]
  do_ W "logging.shutdown(_)" [← W.call "_[:]" [← now W "logging._handlerList"]]
  do_ W "del _[:]" [← now W "logging._handlerList"]
/-- Lib/logging/config.py:298-302 -/
def validIdent : O → M U O O := fun x => do
  if (← asks W "IDENTIFIER.match(_)" [x]) = false then failF W "ValueError" "Not a valid Python identifier: %r" x else
  return W.bool true

/-! ### The containers that convert -/

/-- `type(x) in (ConvertingDict, ConvertingList, ConvertingTuple)` -/
def isOurs (x : O) : M U O Bool := W.test "type(_) in (ConvertingDict, ConvertingList, ConvertingTuple)" [x]
/-- Lib/logging/config.py:308-318 -/
def convertKey : O × O × O × Option O → M U O O := fun (self, key, value, replace) => do
  let r ← W.call "_.convert(_)" [← W.attr "configurator" self, value]
  if W.same value r = false then
    if (← W.truth (replace.getD (W.bool true))) = true then do_ W "_[_] = _" [self, key, r]
    if (← isOurs W r) = true then
      W.setattr "parent" r self
      W.setattr "key" r key
  return r
/-- Lib/logging/config.py:320-326 -/
def convertIn : O × O → M U O O := fun (self, value) => do
  let r ← W.call "_.convert(_)" [← W.attr "configurator" self, value]
  if W.same value r = false then
    if (← isOurs W r) = true then W.setattr "parent" r self
  return r
/-- Lib/logging/config.py:341-343 and 355-357, `t` the text of the call of the class above -/
def itemOf (t : String) : O × O → M U O O := fun (self, key) => do W.call "_.convert_with_key(_, _)" [self, key, ← W.call t [self, key]]
/-- Lib/logging/config.py:345-347 -/
def dictGet : O × O × Option O → M U O O := fun (self, key, d) => do W.call "_.convert_with_key(_, _)" [self, key, ← W.call "dict.get(_, _, _)" [self, key, d.getD W.none]]
/-- Lib/logging/config.py:349-351 -/
def dictPop : O × O × Option O → M U O O := fun (self, key, d) => do
  let v ← W.call "dict.pop(_, _, _)" [self, key, d.getD W.none]
  W.call "_.convert_with_key(_, _, replace=_)" [self, key, v, W.bool false]
/-- Lib/logging/config.py:359-361 -/
def listPop : O × Option O → M U O O := fun (self, i) => do W.call "_.convert(_)" [self, ← W.call "list.pop(_, _)" [self, i.getD (W.int (-1))]]
/-- Lib/logging/config.py:365-368 -/
def tupleItem : O × O → M U O O := fun (self, key) => do
  let v ← W.call "tuple.__getitem__(_, _)" [self, key]
  W.call "_.convert_with_key(_, _, replace=_)" [self, key, v, W.bool false]

/-! ### BaseConfigurator -/

/-- Lib/logging/config.py:390-392 -/
def confInit : O × O → M U O Unit := fun (self, config) => do
  W.setattr "config" self (← W.call "ConvertingDict(_)" [config])
  W.setattr "configurator" (← W.attr "config" self) self
/-- Lib/logging/config.py:394-413 -/
def resolve (n : Nat) : O × O → M U O O := fun (self, x) => do
  let name ← W.call "_.split(_)" [x, W.s "."]
  let used ← W.call "_.pop(_)" [name, W.int 0]
  tryX (do
      let found ← W.call "_.importer(_)" [self, used]
      let r ← over W n name (used, found) fun (used, found) frag => do
        let used ← W.call "_ += _" [used, ← W.call "_ + _" [W.s ".", frag]]
        return (used, ← attrOrImport W (fun u => do_ W "_.importer(_)" [self, u]) found used frag)
      return r.2)
    (on W "ImportError" fun e => do
      let a ← W.repr x
      let b ← W.text e
      raiseFrom W "ValueError" (W.str (cs "Cannot resolve " ++ a ++ cs ": " ++ b)) e)
/-- Lib/logging/config.py:415-417 -/
def extConvert : O × O → M U O O := fun (self, v) => W.call "_.resolve(_)" [self, v]
/-- `m.groups()[0]` -/
def group (m : O) : M U O O := do idx W (← W.call "_.groups()" [m]) (W.int 0)
/-- `rest[m.end():]` -/
def after_ (rest m : O) : M U O O := do W.call "_[_:]" [rest, ← W.call "_.end()" [m]]
/-- Lib/logging/config.py:436-444: the item of `d` by what is in the brackets -/
def bracket (self d m : O) : M U O O := do
  let i ← group W m
  if (← asks W "_.match(_)" [← W.attr "DIGIT_PATTERN" self, i]) = false then idx W d i
  else tryX (do idx W d (← W.call "int(_)" [i])) (on W "TypeError" fun _ => idx W d i)
/-- One pass of the loop, Lib/logging/config.py:429-449, with the item so far and the rest of the text -/
def cfgPass (self value : O) : O × O → M U O ((O × O) ⊕ O) := fun (d, rest) => do
  if (← W.truth rest) = false then return .inr d else
  let m ← W.call "_.match(_)" [← W.attr "DOT_PATTERN" self, rest]
  let (d, m) ← if (← W.truth m) = true then do pure (← idx W d (← group W m), m) else do
    let m ← W.call "_.match(_)" [← W.attr "INDEX_PATTERN" self, rest]
    if (← W.truth m) = true then do pure (← bracket W self d m, m) else pure (d, m)
  if (← W.truth m) = true then return .inl (d, ← after_ W rest m) else
  let a ← W.repr value
  let b ← W.repr rest
  fail W "ValueError" (cs "Unable to convert " ++ a ++ cs " at " ++ b)
/-- Lib/logging/config.py:419-451 -/
def cfgConvert (n : Nat) : O × O → M U O O := fun (self, value) => do
  let m ← W.call "_.match(_)" [← W.attr "WORD_PATTERN" self, value]
  if W.isNone m = true then failF W "ValueError" "Unable to convert %r" value else
  let rest ← after_ W value m
  let c ← W.attr "config" self
  let d ← idx W c (← group W m)
  whileX W (cfgPass W self value) n (d, rest)
/-- `not isinstance(value, Converting<C>) and isinstance(value, <c>)` -/
def isPlain (v : O) (C c : String) : M U O Bool := do
  if (← W.test C [v]) = true then return false else W.test c [v]
/-- The same for a tuple, which must not have `_fields` -/
def isPlainTuple (v : O) : M U O Bool := do
  if (← isPlain W v "isinstance(_, ConvertingTuple)" "isinstance(_, tuple)") = true then do
    let b ← W.test "hasattr(_, '_fields')" [v]
    return !b
  else return false
/-- A new container of ours with the same content -/
def wrap (self v : O) (C : String) : M U O O := do
  let v ← W.call C [v]
  W.setattr "configurator" v self
  return v
/-- Lib/logging/config.py:453-479 -/
def convert : O × O → M U O O := fun (self, v) => do
  if (← isPlain W v "isinstance(_, ConvertingDict)" "isinstance(_, dict)") = true then wrap W self v "ConvertingDict(_)"
  else if (← isPlain W v "isinstance(_, ConvertingList)" "isinstance(_, list)") = true then wrap W self v "ConvertingList(_)"
  else if (← isPlainTuple W v) = true then wrap W self v "ConvertingTuple(_)"
  else if (← W.test "isinstance(_, str)" [v]) = true then
    let m ← W.call "_.match(_)" [← W.attr "CONVERT_PATTERN" self, v]
    if (← W.truth m) = true then
      let d ← W.call "_.groupdict()" [m]
      let p ← idx W d (W.s "prefix")
      let c ← W.call "_.get(_, _)" [← W.attr "value_converters" self, p, W.none]
      if (← W.truth c) = true then
        let x ← idx W d (W.s "suffix")
        W.call "_(_)" [← W.call "getattr(_, _)" [self, c], x]
      else return v
    else return v
  else return v
/-- `{k: config[k] for k in config if (k != '.' and valid_ident(k))}` -/
def identKeys (n : Nat) (config : O) : M U O O := do
  let d ← W.call "{}" []
  over W n config () fun _ k => do
    if (← W.test "_ != _" [k, W.s "."]) = true then
      if (← asks W "valid_ident(_)" [k]) = true then do_ W "_[_] = _" [d, k, ← idx W config k]
  return d
/-- `props = config.pop('.', None)`, and its items are set as attributes of `x`. -/
def giveProps (n : Nat) (config x : O) : M U O Unit := do
  let p ← W.call "_.pop(_, _)" [config, W.s ".", W.none]
  if (← W.truth p) = true then
    over W n (← W.call "_.items()" [p]) () fun _ y => do
      let (k, v) ← W.pair y
      do_ W "setattr(_, _, _)" [x, k, v]
/-- Lib/logging/config.py:481-493 -/
def custom (n : Nat) : O × O → M U O O := fun (self, config) => do
  let c ← W.call "_.pop(_)" [config, W.s "()"]
  let c ← if (← W.test "callable(_)" [c]) = false then W.call "_.resolve(_)" [self, c] else pure c
  let x ← W.call "_(**_)" [c, ← identKeys W n config]
  giveProps W n config x
  return x
/-- Lib/logging/config.py:495-499 -/
def asTuple : O × O → M U O O := fun (_, v) => do if (← W.test "isinstance(_, list)" [v]) = true then W.call "tuple(_)" [v] else return v
end
end PyLean.TextLibs.Lf

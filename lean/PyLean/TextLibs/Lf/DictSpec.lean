import PyLean.TextLibs.Lf.Dict
import PyLean.TextLibs.Lf.FileSpec

/-! What DictConfigurator, dictConfig, listen and stopListening of Lib/logging/config.py do: every step in its order, and the outcome. Each statement holds for only one function. -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.TextLibs.Lf

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Lg (now nowIs onAll tries_onAll failF while_is Now NowIs)
open PyLean.TextLibs.Op (fmt join RaiseF Over over_is)
open PyLean.CoreLibs.Cli (raise tryX finallyX Tries cs tries_congr)

section
variable {U O : Type} (W : World U O)

/-- True for a `queue.Queue` or `queue.SimpleQueue`, and for a Queue of multiprocessing, which is imported only for the others. Else True exactly if both `put_nowait` and `get` of the object can be called (an attribute that is missing counts as None); `get` is not asked for after a no. -/
def QueueLikeIs (x : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after b := W.test "isinstance(_, (queue.Queue, queue.SimpleQueue))" [x]; if b = true then gives (W.bool true) else
  then! W.call "from multiprocessing.queues import Queue" []; after b := W.test "isinstance(_, Queue)" [x]; if b = true then gives (W.bool true) else
  after f := W.call "getattr(_, 'put_nowait', None)" [x]; after b := W.test "callable(_)" [f]; if b = false then gives (W.bool false) else
  after f := W.call "getattr(_, 'get', None)" [x]; after b := W.test "callable(_)" [f]; gives (W.bool b)
theorem queueLike_only : Only (fun a s R => QueueLikeIs W a s (Ret R) (Err R)) (queueLike W) := by same_f QueueLikeIs queueLike []

/-! ### configure -/

/-- An Exception becomes a ValueError with the text `t % x`, and is its cause; any other exception goes on. -/
abbrev Bad (h : O → U → Prop) (t : String) (x : O) : O → U → Prop := Exc W "Exception" (fun e s => FailFrom W h "ValueError" t x e s) h
theorem orBad_is {α : Type} {h : O → U → Prop} {m : M U O α} {t : String} {x : O} {s : U} {k : α → U → Prop} : Tries (orBad W m t x s) k h ↔ Tries (m s) k (Bad W h t x) := by
  unfold orBad; push [failFrom_is, FailFrom, RaiseFrom]
/-- The entry `n` of the config, or `d` -/
abbrev Part (h : O → U → Prop) (config : O) (n : String) (d : O) (s : U) (k : O → U → Prop) : Prop := Go h (W.call "_.get(_, _)" [config, W.s n, d]) s k
theorem part_is {h : O → U → Prop} {c : O} {n : String} {d : O} {s : U} {k : O → U → Prop} : Tries (part W c n d s) k h ↔ Part W h c n d s k := Iff.rfl
/-- For an existing handler: only its level, checked by `logging._checkLevel`, is set, if the entry `level` is true. An Exception of that is a ValueError with the name. -/
def NewLevelIs (h : O → U → Prop) (hs name : O) (s : U) (k : Unit → U → Prop) : Prop :=
  let h := Bad W h "Unable to configure handler %r" name
  after d := W.call "logging._handlers" []; Idx W h d name s fun x s => Idx W h hs name s fun c s => Part W h c "level" W.none s fun l s =>
  after b := W.truth l; if b = true then (after n := W.call "logging._checkLevel(_)" [l]; then! W.call "_.setLevel(_)" [x, n]; gives ()) else gives ()
theorem newLevel_is {h : O → U → Prop} {hs name : O} {s : U} {k : Unit → U → Prop} : Tries (newLevel W hs name s) k h ↔ NewLevelIs W h hs name s k := by unfold newLevel NewLevelIs; rw [orBad_is]; push [now, idx_is, part_is]
/-- A true entry `root` is given to `f`; an Exception of that is a ValueError. -/
def RootPartIs (h : O → U → Prop) (config : O) (f : O → M U O Unit) (s : U) (k : Unit → U → Prop) : Prop :=
  Part W h config "root" W.none s fun r s => after b := W.truth r; if b = true then Go (Exc W "Exception" (fun e s => RaiseFrom W h "ValueError" (W.s "Unable to configure root logger") e s) h) (f r) s k else gives ()
theorem rootPart_is {h : O → U → Prop} {c : O} {f : O → M U O Unit} {s : U} {k : Unit → U → Prop} : Tries (rootPart W c f s) k h ↔ RootPartIs W h c f s k := by push_f rootPart RootPartIs [part_is]
/-- The incremental configuration. For each name in `handlers`: a ValueError if there is no handler with that name, else its new level. For each name in `loggers`: `configure_logger` with its entry and True; an Exception of it is a ValueError with the name. Then `configure_root` with True for a true `root`.
Formatters and filters are not looked at, and nothing is cleared. -/
def IncrementalIs (h : O → U → Prop) (n : Nat) (self config empty : O) (s : U) (k : Unit → U → Prop) : Prop :=
  Part W h config "handlers" empty s fun hs s => Over W h n hs () (fun _ name s k => after d := W.call "logging._handlers" []; IsIn W h name d s fun b s =>
    if b = false then RaiseF W h "ValueError" "No handler found with name %r" name s else NewLevelIs W h hs name s k) s fun _ s =>
  Part W h config "loggers" empty s fun ls s => Over W h n ls () (fun _ name s k => let h := Bad W h "Unable to configure logger %r" name
    Idx W h ls name s fun c s => then! W.call "_.configure_logger(_, _, _)" [self, name, c, W.bool true]; gives ()) s fun _ s =>
  RootPartIs W h config (fun r => do_ W "_.configure_root(_, _)" [self, r, W.bool true]) s k
theorem incremental_is {h : O → U → Prop} {n : Nat} {self c e : O} {s : U} {k : Unit → U → Prop} : Tries (incremental W n self c e s) k h ↔ IncrementalIs W h n self c e s k := by
  push_f incremental IncrementalIs [part_is, newLevel_is, orBad_is, Bad, rootPart_is]
/-- Each item of the entry `p`, in its order, is replaced by what the method makes of it; an Exception of that is a ValueError with the name. -/
def MakeEachIs (h : O → U → Prop) (n : Nat) (self config empty : O) (p f t : String) (s : U) (k : Unit → U → Prop) : Prop :=
  Part W h config p empty s fun l s => Over W h n l () (fun _ name s k => let h := Bad W h t name
    Idx W h l name s fun c s => after x := W.call f [self, c]; then! W.call "_[_] = _" [l, name, x]; gives ()) s k
theorem makeEach_is {h : O → U → Prop} {n : Nat} {self c e : O} {p f t : String} {s : U} {k : Unit → U → Prop} : Tries (makeEach W n self c e p f t s) k h ↔ MakeEachIs W h n self c e p f t s k := by
  push_f makeEach MakeEachIs [part_is, orBad_is, Bad]
/-- The handler that `configure_handler` makes of the entry gets the name and replaces the entry. -/
def MakeHandlerIs (h : O → U → Prop) (self hs name : O) (s : U) (k : Unit → U → Prop) : Prop :=
  Idx W h hs name s fun c s => after x := W.call "_.configure_handler(_)" [self, c]; put "name" x name; then! W.call "_[_] = _" [hs, name, x]; gives ()
theorem makeHandler_is {h : O → U → Prop} {self hs name : O} {s : U} {k : Unit → U → Prop} : Tries (makeHandler W self hs name s) k h ↔ MakeHandlerIs W h self hs name s k := by push_f makeHandler MakeHandlerIs []
/-- The handlers in the order of their sorted names. An Exception with ` not configured yet` in the text of its cause puts the name at the end of a list for later; any other is a ValueError with the name. Then the names of that list, once each in its order; now each Exception is a ValueError. -/
def MakeHandlersIs (h : O → U → Prop) (n : Nat) (self config empty : O) (s : U) (k : Unit → U → Prop) : Prop :=
  Part W h config "handlers" empty s fun hs s => after late := W.call "[]" []; after l := W.call "sorted(_)" [hs];
  Over W h n l () (fun _ name s k => MakeHandlerIs W (Exc W "Exception" (fun e s => after c := W.attr "__cause__" e; after t := W.text c; after b := W.test "_ in _" [W.s " not configured yet", W.str t];
    if b = true then (then! W.call "_.append(_)" [late, name]; gives ()) else FailFrom W h "ValueError" "Unable to configure handler %r" name e s) h) self hs name s k) s fun _ s =>
  Over W h n late () (fun _ name s k => MakeHandlerIs W (Bad W h "Unable to configure handler %r" name) self hs name s k) s k
theorem makeHandlers_is {h : O → U → Prop} {n : Nat} {self c e : O} {s : U} {k : Unit → U → Prop} : Tries (makeHandlers W n self c e s) k h ↔ MakeHandlersIs W h n self c e s k := by
  push_f makeHandlers MakeHandlersIs [part_is, orBad_is, Bad, makeHandler_is]
/-- The full configuration. `disable_existing_loggers` (True if missing) is taken out of the config and the existing handlers are cleared. Then the formatters, the filters and the handlers are made, in this order, so that each can use those before. The sorted names of the loggers that exist are taken; for each name
in `loggers`, in its order, it is taken out of them, its children are noted, and `configure_logger` gets the entry (an Exception is a ValueError with the name). `_handle_existing_loggers` gets the rest, the children and the flag. Last comes `configure_root` for a true `root`. -/
def FullIs (h : O → U → Prop) (n : Nat) (self config empty : O) (s : U) (k : Unit → U → Prop) : Prop :=
  after disable := W.call "_.pop(_, _)" [config, W.s "disable_existing_loggers", W.bool true]; then! W.call "_clearExistingHandlers()" [];
  MakeEachIs W h n self config empty "formatters" "_.configure_formatter(_)" "Unable to configure formatter %r" s fun _ s => MakeEachIs W h n self config empty "filters" "_.configure_filter(_)" "Unable to configure filter %r" s fun _ s =>
  MakeHandlersIs W h n self config empty s fun _ s => after root := W.call "logging.root" []; LoggerNamesIs W h root s fun ex s => after ch := W.call "[]" []; Part W h config "loggers" empty s fun ls s =>
  Over W h n ls () (fun _ name s k => TakeOutIs W h n ex ch name s fun _ s => let h := Bad W h "Unable to configure logger %r" name
    Idx W h ls name s fun c s => then! W.call "_.configure_logger(_, _)" [self, name, c]; gives ()) s fun _ s =>
  then! W.call "_handle_existing_loggers(_, _, _)" [ex, ch, disable]; RootPartIs W h config (fun r => do_ W "_.configure_root(_)" [self, r]) s k
theorem full_is {h : O → U → Prop} {n : Nat} {self c e : O} {s : U} {k : Unit → U → Prop} : Tries (full W n self c e s) k h ↔ FullIs W h n self c e s k := by
  push_f full FullIs [part_is, orBad_is, Bad, makeEach_is, makeHandlers_is, loggerNames_is, takeOut_is, rootPart_is]
/-- A config without `version`, or with one that is not 1, is a ValueError before anything is changed. `incremental` (False if missing) is taken out of the config. Under `logging._lock` the incremental configuration is done if it is true, else the full one. An exception leaves everything that was done before it. -/
def ConfigureIs (n : Nat) (self : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  after c := W.attr "config" self; IsIn W h (W.s "version") c s fun b s => if b = false then raises "ValueError" (cs "dictionary doesn't specify a version") else
  Idx W h c (W.s "version") s fun v s => after b := W.test "_ != _" [v, W.int 1]; if b = true then Idx W h c (W.s "version") s fun v s => RaiseF W h "ValueError" "Unsupported version: %s" v s else
  after inc := W.call "_.pop(_, _)" [c, W.s "incremental", W.bool false]; after e := W.call "{}" []; after l := W.call "logging._lock" [];
  Within W h l s k fun _ s k h => after b := W.truth inc; if b = true then IncrementalIs W h n self c e s k else FullIs W h n self c e s k
theorem configure_only (n : Nat) : Only (fun a s R => ConfigureIs W n a s (Ret R) (Err R)) (configure W n) := by same_f ConfigureIs configure [incremental_is, full_is]

/-! ### The parts of a configuration -/

/-- `format`, `datefmt`, `style` (`%` if missing), `class` and `defaults` of the config. The class, `logging.Formatter` or what `_resolve` gives for a true `class`, is called with the first three, with `validate` as the fourth only if the config has it, and with the keyword `defaults` only if that is not None. -/
def PlainFormatterIs (h : O → U → Prop) (config : O) (s : U) (k : O → U → Prop) : Prop :=
  Part W h config "format" W.none s fun f s => Part W h config "datefmt" W.none s fun d s => Part W h config "style" (W.s "%") s fun y s => Part W h config "class" W.none s fun cn s => Part W h config "defaults" W.none s fun df s =>
  let make (c : O) (s : U) : Prop := after kw := W.call "{}" [];
    let last (s : U) : Prop := IsIn W h (W.s "validate") config s fun b s => if b = true then Idx W h config (W.s "validate") s fun v s => Go h (W.call "_(_, _, _, _, **_)" [c, f, d, y, v, kw]) s k else Go h (W.call "_(_, _, _, **_)" [c, f, d, y, kw]) s k
    if W.isNone df = false then (then! W.call "_[_] = _" [kw, W.s "defaults", df]; last s) else last s
  after b := W.truth cn; if b = false then make (W.glob "logging.Formatter") s else Go h (W.call "_resolve(_)" [cn]) s make
theorem plainFormatter_is {h : O → U → Prop} {c : O} {s : U} {k : O → U → Prop} : Tries (plainFormatter W c s) k h ↔ PlainFormatterIs W h c s k := by push_f plainFormatter PlainFormatterIs [part_is]
/-- With `()`: `configure_custom`. After a TypeError of it with `'format'` in its text, `format` of the config is moved to `fmt`, the factory is put back under `()`, and `configure_custom` is called once more; any other exception goes on. Without `()`: the class. -/
def ConfFormatterIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, config) := a
  IsIn W h (W.s "()") config s fun b s => if b = true then Idx W h config (W.s "()") s fun fac s =>
    Go (Exc W "TypeError" (fun e s => after t := W.text e; after b := W.test "_ in _" [W.s "'format'", W.str t]; if b = false then h e s else
      after f := W.call "_.pop(_)" [config, W.s "format"]; then! W.call "_[_] = _" [config, W.s "fmt", f]; then! W.call "_[_] = _" [config, W.s "()", fac]; Go h (W.call "_.configure_custom(_)" [self, config]) s k) h)
      (W.call "_.configure_custom(_)" [self, config]) s k
  else PlainFormatterIs W h config s k
theorem confFormatter_only : Only (fun a s R => ConfFormatterIs W a s (Ret R) (Err R)) (confFormatter W) := by same_f ConfFormatterIs confFormatter [plainFormatter_is]
/-- With `()`: `configure_custom`; else a `logging.Filter` with the entry `name`, the empty text if it is missing -/
def ConfFilterIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  IsIn W h (W.s "()") a.2 s fun b s => if b = true then Go h (W.call "_.configure_custom(_)" [a.1, a.2]) s k else Part W h a.2 "name" (W.s "") s fun n s => Go h (W.call "logging.Filter(_)" [n]) s k
theorem confFilter_only : Only (fun a s R => ConfFilterIs W a s (Ret R) (Err R)) (confFilter W) := by same_f ConfFilterIs confFilter [part_is]
/-- `self.config[n][x]` -/
abbrev Named (h : O → U → Prop) (self : O) (n : String) (x : O) (s : U) (k : O → U → Prop) : Prop := after c := W.attr "config" self; Idx W h c (W.s n) s fun d s => Idx W h d x s k
theorem named_is {h : O → U → Prop} {self : O} {n : String} {x : O} {s : U} {k : O → U → Prop} : Tries (named W self n x s) k h ↔ Named W h self n x s k := by unfold named; push [idx_is]
/-- For each filter, in order: itself, if it or its attribute `filter` can be called; else what the configuration has under that name in `filters`. It is given to `addFilter`. An Exception of any of this is a ValueError with the filter. -/
def AddFiltersIs (n : Nat) (a : O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, x, fs) := a
  Over W h n fs () (fun _ f s k => let h := Bad W h "Unable to add filter %r" f
    let add (y : O) (s : U) : Prop := then! W.call "_.addFilter(_)" [x, y]; gives ()
    let pick (b : Bool) (s : U) : Prop := if b = true then add f s else Named W h self "filters" f s add
    after b := W.test "callable(_)" [f]; if b = true then pick true s else after g := W.call "getattr(_, 'filter', None)" [f]; Go h (W.test "callable(_)" [g]) s pick) s k
theorem addFilters_only (n : Nat) : Only (fun a s R => AddFiltersIs W n a s (Ret R) (Err R)) (addFilters W n) := by same_f AddFiltersIs addFilters [orBad_is, Bad, named_is, Named]
/-- The queue is `queue` of the keywords, or a new `queue.Queue` without a limit; `respect_handler_level` (False), `listener` (QueueListener) and `handlers` (none) are taken out of the keywords. The listener is made with the queue, the handlers and `respect_handler_level`; then the handler with the queue and the keywords
that are left, and it gets the listener as `listener`. The listener is not started. -/
def QueueHandlerIs (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let (_, klass, kw) := a
  let make (q : O) (s : U) : Prop :=
    after r := W.call "_.pop(_, _)" [kw, W.s "respect_handler_level", W.bool false]; after lk := W.call "_.pop(_, _)" [kw, W.s "listener", W.glob "logging.handlers.QueueListener"];
    after e := W.call "[]" []; after hs := W.call "_.pop(_, _)" [kw, W.s "handlers", e]; after l := W.call "_(_, *_, respect_handler_level=_)" [lk, q, hs, r]; after x := W.call "_(_, **_)" [klass, q, kw]; put "listener" x l; gives x
  IsIn W h (W.s "queue") kw s fun b s => if b = true then Go h (W.call "_.pop(_)" [kw, W.s "queue"]) s make else Go h (W.call "queue.Queue()" []) s make
theorem queueHandler_only : Only (fun a s R => QueueHandlerIs W a s (Ret R) (Err R)) (queueHandler W) := by same_f QueueHandlerIs queueHandler []
/-- A name of the function that has no value yet -/
abbrev Unbound (h : O → U → Prop) (n : String) (s : U) : Prop := raises "UnboundLocalError" (cs ("cannot access local variable '" ++ n ++ "' where it is not associated with a value"))
theorem unbound_is {α : Type} {h : O → U → Prop} {n : String} {s : U} {k : α → U → Prop} : Tries (unbound W n s) k h ↔ Unbound W h n s := by unfold unbound; push []
theorem badType_is {α : Type} {h : O → U → Prop} {t : String} {x : O} {s : U} {k : α → U → Prop} : Tries (badType W t x s) k h ↔ RaiseF W h "TypeError" t x s := by unfold badType failF; push [fmt, RaiseF]
/-- For a MemoryHandler: `flushLevel` is replaced by its number. A `target` is replaced by the handler with that name. If that is not made yet, the config gets all its first entries back and there is a TypeError `target not configured yet`; that, and each other Exception of this part, is the cause of a ValueError with the name.
If `config['target']` itself raises an Exception, the outcome is an UnboundLocalError. -/
def MemoryPartIs (h : O → U → Prop) (self config copy : O) (s : U) (k : Unit → U → Prop) : Prop :=
  let target (s : U) : Prop := IsIn W h (W.s "target") config s fun b s => if b = true then Idx W (Exc W "Exception" (fun _ s => Unbound W h "tn" s) h) config (W.s "target") s fun tn s =>
      let h := Bad W h "Unable to set target handler %r" tn
      Named W h self "handlers" tn s fun th s => after b := W.test "isinstance(_, logging.Handler)" [th]; if b = false then (then! W.call "_.update(_)" [config, copy]; raises "TypeError" (cs "target not configured yet")) else
      then! W.call "_[_] = _" [config, W.s "target", th]; gives ()
    else gives ()
  IsIn W h (W.s "flushLevel") config s fun b s => if b = true then Idx W h config (W.s "flushLevel") s fun l s => (after l := W.call "logging._checkLevel(_)" [l]; then! W.call "_[_] = _" [config, W.s "flushLevel", l]; target s) else target s
theorem memoryPart_is {h : O → U → Prop} {self c y : O} {s : U} {k : Unit → U → Prop} : Tries (memoryPart W self c y s) k h ↔ MemoryPartIs W h self c y s k := by push_f memoryPart MemoryPartIs [orBad_is, Bad, named_is, Named, unbound_is, Unbound]
/-- The entry `queue`: a str is resolved, must be callable, and what its call without arguments gives is the queue; a dict must have `()`, and a copy of it goes to `configure_custom`; anything else must be like a queue and stays. Each no is a TypeError with the entry. -/
def QueuePartIs (h : O → U → Prop) (self config : O) (s : U) (k : Unit → U → Prop) : Prop :=
  IsIn W h (W.s "queue") config s fun b s => if b = true then Idx W h config (W.s "queue") s fun q s =>
    let bad (s : U) : Prop := RaiseF W h "TypeError" "Invalid queue specifier %r" q s
    let keep (x : O) (s : U) : Prop := then! W.call "_[_] = _" [config, W.s "queue", x]; gives ()
    after b := W.test "isinstance(_, str)" [q]; if b = true then (after f := W.call "_.resolve(_)" [self, q]; after b := W.test "callable(_)" [f]; if b = false then bad s else Go h (W.call "_()" [f]) s keep) else
    after b := W.test "isinstance(_, dict)" [q]; if b = true then IsIn W h (W.s "()") q s fun b s => (if b = false then bad s else after d := W.call "dict(_)" [q]; Go h (W.call "_.configure_custom(_)" [self, d]) s keep) else
    ask b := "_is_queue_like_object(_)" [q]; if b = false then bad s else gives ()
  else gives ()
theorem queuePart_is {h : O → U → Prop} {self c : O} {s : U} {k : Unit → U → Prop} : Tries (queuePart W self c s) k h ↔ QueuePartIs W h self c s k := by push_f queuePart QueuePartIs [badType_is]
/-- The entry `listener`: a class must be a subclass of QueueListener and stays. A str is resolved, and if that gives a class it must be such a subclass; a dict must have `()`, and a copy of it goes to `configure_custom`; anything else is refused. What came of the str or dict must be callable, and is the new entry. Each no is a TypeError with the entry. -/
def ListenerPartIs (h : O → U → Prop) (self config : O) (s : U) (k : Unit → U → Prop) : Prop :=
  IsIn W h (W.s "listener") config s fun b s => if b = true then Idx W h config (W.s "listener") s fun l s =>
    let bad (s : U) : Prop := RaiseF W h "TypeError" "Invalid listener specifier %r" l s
    let keep (x : O) (s : U) : Prop := after b := W.test "callable(_)" [x]; if b = false then bad s else (then! W.call "_[_] = _" [config, W.s "listener", x]; gives ())
    after b := W.test "isinstance(_, type)" [l]; if b = true then (after b := W.test "issubclass(_, logging.handlers.QueueListener)" [l]; if b = false then bad s else gives ()) else
    after b := W.test "isinstance(_, str)" [l]; if b = true then
      (after x := W.call "_.resolve(_)" [self, l]; after b := W.test "isinstance(_, type)" [x]; if b = true then (after b := W.test "issubclass(_, logging.handlers.QueueListener)" [x]; if b = false then bad s else keep x s) else keep x s) else
    after b := W.test "isinstance(_, dict)" [l]; if b = true then IsIn W h (W.s "()") l s fun b s => (if b = false then bad s else after d := W.call "dict(_)" [l]; Go h (W.call "_.configure_custom(_)" [self, d]) s keep) else bad s
  else gives ()
theorem listenerPart_is {h : O → U → Prop} {self c : O} {s : U} {k : Unit → U → Prop} : Tries (listenerPart W self c s) k h ↔ ListenerPartIs W h self c s k := by push_f listenerPart ListenerPartIs [listenerOf, badListener, badType_is]
/-- An Exception becomes a ValueError with the last name that the loop has got; before the first one that name has no value. -/
abbrev BadHandler (h : O → U → Prop) (hn : Option O) : O → U → Prop := Exc W "Exception" (fun e s => match hn with
  | none => Unbound W h "hn" s
  | some hn => FailFrom W h "ValueError" "Unable to set required handler %r" hn e s) h
theorem orBadHandler_is {α : Type} {h : O → U → Prop} {hn : Option O} {m : M U O α} {s : U} {k : α → U → Prop} : Tries (orBadHandler W hn m s) k h ↔ Tries (m s) k (BadHandler W h hn) := by
  unfold orBadHandler; cases hn <;> push [failFrom_is, unbound_is, FailFrom, RaiseFrom]
/-- The entry `handlers` is replaced by the list of the handlers with these names, in this order. If one is not made yet, the config gets all its first entries back and there is a TypeError with `is not configured yet`; that, and each other Exception of the loop, is the cause of a ValueError with the name that the loop has reached.
If there is an Exception before the first name (the entry cannot be walked), the outcome is an UnboundLocalError. -/
def HandlersPartIs (h : O → U → Prop) (n : Nat) (self config copy : O) (s : U) (k : Unit → U → Prop) : Prop :=
  IsIn W h (W.s "handlers") config s fun b s => if b = true then after hl := W.call "[]" [];
    Idx W (BadHandler W h none) config (W.s "handlers") s fun l s => Go (BadHandler W h none) (W.call "iter(_)" [l]) s fun it s =>
    While W h (fun hn s k => Go (BadHandler W h hn) (W.next it) s fun x s => match x with
      | none => k (.inr ()) s
      | some hn => let h := BadHandler W h (some hn)
        Named W h self "handlers" hn s fun x s => after b := W.test "isinstance(_, logging.Handler)" [x]; if b = false then (then! W.call "_.update(_)" [config, copy]; RaiseF W h "TypeError" "Required handler %r is not configured yet" hn s) else
        then! W.call "_.append(_)" [hl, x]; k (.inl (some hn)) s) n none s fun _ s => then! W.call "_[_] = _" [config, W.s "handlers", hl]; gives ()
  else gives ()
theorem handlersPart_is {h : O → U → Prop} {n : Nat} {self c y : O} {s : U} {k : Unit → U → Prop} : Tries (handlersPart W n self c y s) k h ↔ HandlersPartIs W h n self c y s k := by
  unfold handlersPart HandlersPartIs
  push [isIn_is, orBadHandler_is, idx_is]
  repeat' first | rfl | exact Iff.rfl | nx | split
  refine (while_iff (fun hn s k => ?_) _ _ _ _).symm
  push [orBadHandler_is]
  nx
  split <;> push [orBadHandler_is, named_is, badType_is, RaiseF]
/-- The option of the config becomes what `as_tuple` of the object gives for it. -/
def TuplePartIs (h : O → U → Prop) (self config : O) (o : String) (s : U) (k : Unit → U → Prop) : Prop := Idx W h config (W.s o) s fun v s => after t := W.call "_.as_tuple(_)" [self, v]; then! W.call "_[_] = _" [config, W.s o, t]; gives ()
theorem tuplePart_is {h : O → U → Prop} {self c : O} {o : String} {s : U} {k : Unit → U → Prop} : Tries (tuplePart W self c o s) k h ↔ TuplePartIs W h self c o s k := by push_f tuplePart TuplePartIs []
/-- `class` is taken out of the config: a callable, or what `resolve` gives. What is done with the config depends on the class: a MemoryHandler; a QueueHandler (the queue, the listener, the handlers, in this order); an SMTPHandler with `mailhost` or a SysLogHandler with `address`, which may be a list that stands for a tuple.
The result is the class, but for a QueueHandler, asked again, it is `_configure_queue_handler` of the object with the class. -/
def ClassPartIs (h : O → U → Prop) (n : Nat) (self config copy : O) (s : U) (k : O → U → Prop) : Prop :=
  let made (c : O) (s : U) : Prop :=
    let last (s : U) : Prop := after b := W.test "issubclass(_, logging.handlers.QueueHandler)" [c]; if b = true then (after f := W.attr "_configure_queue_handler" self; Go h (W.call "functools.partial(_, _)" [f, c]) s k) else gives c
    let syslog (s : U) : Prop := after b := W.test "issubclass(_, logging.handlers.SysLogHandler)" [c]; if b = true then IsIn W h (W.s "address") config s fun b s => (if b = true then TuplePartIs W h self config "address" s fun _ s => last s else last s) else last s
    after b := W.test "issubclass(_, logging.handlers.MemoryHandler)" [c]; if b = true then MemoryPartIs W h self config copy s fun _ s => last s else
    after b := W.test "issubclass(_, logging.handlers.QueueHandler)" [c]; if b = true then QueuePartIs W h self config s fun _ s => ListenerPartIs W h self config s fun _ s => HandlersPartIs W h n self config copy s fun _ s => last s else
    after b := W.test "issubclass(_, logging.handlers.SMTPHandler)" [c]; if b = true then IsIn W h (W.s "mailhost") config s fun b s => (if b = true then TuplePartIs W h self config "mailhost" s fun _ s => last s else syslog s) else syslog s
  after cn := W.call "_.pop(_)" [config, W.s "class"]; after b := W.test "callable(_)" [cn]; if b = true then made cn s else Go h (W.call "_.resolve(_)" [self, cn]) s made
theorem classPart_is {h : O → U → Prop} {n : Nat} {self c y : O} {s : U} {k : O → U → Prop} : Tries (classPart W n self c y s) k h ↔ ClassPartIs W h n self c y s k := by
  push_f classPart ClassPartIs [memoryPart_is, queuePart_is, listenerPart_is, handlersPart_is, tuplePart_is]
/-- The factory is called with the keywords. After a TypeError with `'stream'` in its text `stream` of the keywords is moved to `strm`, the factory is called once more, and then there is a DeprecationWarning with the fixed text; any other exception goes on. -/
def MakeItIs (h : O → U → Prop) (factory kw : O) (s : U) (k : O → U → Prop) : Prop :=
  Go (Exc W "TypeError" (fun e s => after t := W.text e; after b := W.test "_ in _" [W.s "'stream'", W.str t]; if b = false then h e s else
    after x := W.call "_.pop(_)" [kw, W.s "stream"]; then! W.call "_[_] = _" [kw, W.s "strm", x]; after r := W.call "_(**_)" [factory, kw]; then! W.call "import warnings" [];
    then! W.call "warnings.warn(_, _, stacklevel=_)" [W.s "Support for custom logging handlers with the 'strm' argument is deprecated and scheduled for removal in Python 3.16. Define handlers with the 'stream' argument instead.", W.glob "DeprecationWarning", W.int 2]; gives r) h)
    (W.call "_(**_)" [factory, kw]) s k
theorem makeIt_is {h : O → U → Prop} {f kw : O} {s : U} {k : O → U → Prop} : Tries (makeIt W f kw s) k h ↔ MakeItIs W h f kw s k := by push_f makeIt MakeItIs []
/-- The new handler gets the formatter, if that is true, the level (if not None, checked), the filters (if true, by `add_filters`) and the attributes in `.`, in this order. It is the result. -/
def FinishIs (h : O → U → Prop) (n : Nat) (self config f level filters r : O) (s : U) (k : O → U → Prop) : Prop :=
  let props (s : U) : Prop := GivePropsIs W h n config r s fun _ s => gives r
  let filt (s : U) : Prop := after b := W.truth filters; if b = true then (then! W.call "_.add_filters(_, _)" [self, r, filters]; props s) else props s
  let lev (s : U) : Prop := if W.isNone level = false then (after l := W.call "logging._checkLevel(_)" [level]; then! W.call "_.setLevel(_)" [r, l]; filt s) else filt s
  after b := W.truth f; if b = true then (then! W.call "_.setFormatter(_)" [r, f]; lev s) else lev s
theorem finish_is {h : O → U → Prop} {n : Nat} {a c f l y r : O} {s : U} {k : O → U → Prop} : Tries (finish W n a c f l y r s) k h ↔ FinishIs W h n a c f l y r s k := by push_f finish FinishIs [giveProps_is]
/-- With `()`: that is taken out of the config, and is callable, or `resolve` gives what is used. Without it: what comes of `class`. -/
def FactoryOfIs (h : O → U → Prop) (n : Nat) (self config copy : O) (s : U) (k : O → U → Prop) : Prop :=
  IsIn W h (W.s "()") config s fun b s => if b = true then (after c := W.call "_.pop(_)" [config, W.s "()"]; after b := W.test "callable(_)" [c]; if b = false then Go h (W.call "_.resolve(_)" [self, c]) s k else gives c) else ClassPartIs W h n self config copy s k
theorem factoryOf_is {h : O → U → Prop} {n : Nat} {a c y : O} {s : U} {k : O → U → Prop} : Tries (factoryOf W n a c y s) k h ↔ FactoryOfIs W h n a c y s k := by push_f factoryOf FactoryOfIs [classPart_is]
/-- A copy of the config is kept. `formatter`, `level` and `filters` are taken out; a true formatter name is looked up in the configuration (an Exception is a ValueError with the name). The factory, `()` or what comes of `class`, is called with the other items but `.` as keywords.
What it gives gets the formatter, the level, the filters and the attributes in `.`. -/
def ConfHandlerIs (n : Nat) (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, config) := a
  let rest (copy f : O) (s : U) : Prop :=
    after level := W.call "_.pop(_, _)" [config, W.s "level", W.none]; after filters := W.call "_.pop(_, _)" [config, W.s "filters", W.none];
    FactoryOfIs W h n self config copy s fun c s => IdentKeysIs W h n config s fun kw s => MakeItIs W h c kw s fun r s => FinishIs W h n self config f level filters r s k
  after copy := W.call "dict(_)" [config]; after f := W.call "_.pop(_, _)" [config, W.s "formatter", W.none]; after b := W.truth f;
  if b = true then Named W (Bad W h "Unable to set formatter %r" f) self "formatters" f s (rest copy) else rest copy f s
theorem confHandler_only (n : Nat) : Only (fun a s R => ConfHandlerIs W n a s (Ret R) (Err R)) (confHandler W n) := by
  same_f ConfHandlerIs confHandler [orBad_is, Bad, named_is, Named, factoryOf_is, identKeys_is, makeIt_is, finish_is]
/-- For each name, in order, the handler that the configuration has under it goes to `addHandler`; an Exception of either is a ValueError with the name. -/
def AddHandlersIs (n : Nat) (a : O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  Over W h n a.2.2 () (fun _ y s k => let h := Bad W h "Unable to add handler %r" y
    Named W h a.1 "handlers" y s fun x s => then! W.call "_.addHandler(_)" [a.2.1, x]; gives ()) s k
theorem addHandlers_only (n : Nat) : Only (fun a s R => AddHandlersIs W n a s (Ret R) (Err R)) (addHandlers W n) := by same_f AddHandlersIs addHandlers [orBad_is, Bad, named_is, Named]
/-- The level, checked by `logging._checkLevel`, if the entry is not None. With a true `incremental` (False if it is left out) nothing else. Else all handlers are removed, also if the config names none; the handlers of a true `handlers` are added and then the filters of a true `filters`. Old filters stay. -/
def CommonConfigIs (n : Nat) (a : O × O × O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, x, config, inc) := a
  let rest (s : U) : Prop := after b := W.truth (inc.getD (W.bool false)); if b = false then
      DropHandlersIs W h n x s fun _ s =>
      let filt (s : U) : Prop := Part W h config "filters" W.none s fun f s => after b := W.truth f; if b = true then (then! W.call "_.add_filters(_, _)" [self, x, f]; gives ()) else gives ()
      Part W h config "handlers" W.none s fun hs s => after b := W.truth hs; if b = true then (then! W.call "_.add_handlers(_, _)" [self, x, hs]; filt s) else filt s
    else gives ()
  Part W h config "level" W.none s fun l s => if W.isNone l = false then (after l := W.call "logging._checkLevel(_)" [l]; then! W.call "_.setLevel(_)" [x, l]; rest s) else rest s
theorem commonConfig_only (n : Nat) : Only (fun a s R => CommonConfigIs W n a s (Ret R) (Err R)) (commonConfig W n) := by same_f CommonConfigIs commonConfig [part_is, dropHandlers_is]
/-- The logger with the name, made if there is none, goes through `common_logger_config` with the config and `incremental` (False if it is left out). Then `disabled` is False, also in an incremental configuration, and `propagate` is the entry of the config if that is not None. -/
def ConfLoggerIs (a : O × O × O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, name, config, inc) := a
  after x := W.call "logging.getLogger(_)" [name]; then! W.call "_.common_logger_config(_, _, _)" [self, x, config, inc.getD (W.bool false)]; put "disabled" x (W.bool false);
  Part W h config "propagate" W.none s fun p s => if W.isNone p = false then Go h (W.setattr "propagate" x p) s k else gives ()
theorem confLogger_only : Only (fun a s R => ConfLoggerIs W a s (Ret R) (Err R)) (confLogger W) := by same_f ConfLoggerIs confLogger [part_is]
/-- The root logger goes through `common_logger_config` with the config and `incremental` (False if it is left out); its `disabled` and `propagate` are not touched. -/
def ConfRootIs (a : O × O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  after x := W.call "logging.getLogger()" []; then! W.call "_.common_logger_config(_, _, _)" [a.1, x, a.2.1, a.2.2.getD (W.bool false)]; gives ()
theorem confRoot_only : Only (fun a s R => ConfRootIs W a s (Ret R) (Err R)) (confRoot W) := by same_f ConfRootIs confRoot []
/-- `configure` of what `dictConfigClass`, read now, gives for the config; its value is not given on. -/
def DictConfigIs (config : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := after c := W.call "dictConfigClass" []; after x := W.call "_(_)" [c, config]; then! W.call "_.configure()" [x]; gives ()
theorem dictConfig_only : Only (fun a s R => DictConfigIs W a s (Ret R) (Err R)) (dictConfig W) := by same_f DictConfigIs dictConfig []

/-! ### listen -/

/-- A new `Server` thread, not started, with the receiver class, the handler class, the port (9030 if none is given) and `verify` (None) -/
def ListenIs (a : Option O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  Go h (W.call "Server(_, _, _, _)" [W.glob "ConfigSocketReceiver", W.glob "ConfigStreamHandler", a.1.getD (W.int 9030), a.2.getD W.none]) s k
theorem listen_only : Only (fun a s R => ListenIs W a s (Ret R) (Err R)) (listen W) := by same_f ListenIs listen []
/-- The text as JSON, which must be a dict (else an AssertionError), goes to `dictConfig`. After any Exception of that, one of `dictConfig` too, the text goes to `fileConfig` as a file; an Exception of that is printed. -/
def UseConfigIs (h : O → U → Prop) (chunk : O) (s : U) (k : Unit → U → Prop) : Prop :=
  let ini := Exc W "Exception" (fun _ s => after f := W.call "io.StringIO(_)" [chunk]; Go (Exc W "Exception" (fun _ s => then! W.call "traceback.print_exc()" []; gives ()) h) (W.call "fileConfig(_)" [f]) s fun _ s => gives ()) h
  Go ini (W.call "import json" []) s fun _ s => Go ini (W.call "json.loads(_)" [chunk]) s fun d s => Go ini (W.test "isinstance(_, dict)" [d]) s fun b s => if b = false then ini (W.exc "AssertionError" []) s else Go ini (W.call "dictConfig(_)" [d]) s fun _ s => gives ()
theorem useConfig_is {h : O → U → Prop} {c : O} {s : U} {k : Unit → U → Prop} : Tries (useConfig W c s) k h ↔ UseConfigIs W h c s k := by push_f useConfig UseConfigIs []
/-- As long as there are fewer bytes than the size, the connection is asked for the missing ones, and what comes is put at the end. A connection that is closed gives no bytes, and is asked again. -/
def RecvAllIs (h : O → U → Prop) (n : Nat) (conn size chunk : O) (s : U) (k : O → U → Prop) : Prop :=
  While W h (fun c s k => after m := W.num "len(_)" [c]; after b := W.test "_ < _" [W.int m, size]; if b = false then k (.inr c) s else
    after m := W.num "len(_)" [c]; after d := W.call "_ - _" [size, W.int m]; after x := W.call "_.recv(_)" [conn, d]; after y := W.call "_ + _" [c, x]; k (.inl y) s) n chunk s k
theorem recvAll_is {h : O → U → Prop} {n : Nat} {c z x : O} {s : U} {k : O → U → Prop} : Tries (recvAll W n c z x s) k h ↔ RecvAllIs W h n c z x s k := by push_f recvAll RecvAllIs []
/-- An attribute of the server -/
abbrev OfServer (h : O → U → Prop) (self : O) (n : String) (s : U) (k : O → U → Prop) : Prop := after v := W.attr "server" self; Go h (W.attr n v) s k
theorem ofServer_is {h : O → U → Prop} {self : O} {n : String} {s : U} {k : O → U → Prop} : Tries (ofServer W self n s) k h ↔ OfServer W h self n s k := by unfold ofServer; push []
/-- `verify` of the server, if it is not None, gives the bytes or others, or None, and then nothing is configured. The bytes are decoded as UTF-8 (an error of that goes on) and used. In the end `set` of a true `ready` of the server. -/
def TakeChunkIs (h : O → U → Prop) (self chunk : O) (s : U) (k : Unit → U → Prop) : Prop :=
  let last (s : U) : Prop := OfServer W h self "ready" s fun r s => after b := W.truth r; if b = true then OfServer W h self "ready" s fun r s => (then! W.call "_.set()" [r]; gives ()) else gives ()
  let use (c : O) (s : U) : Prop := if W.isNone c = false then (after t := W.call "_.decode(_)" [c, W.s "utf-8"]; UseConfigIs W h t s fun _ s => last s) else last s
  OfServer W h self "verify" s fun v s => if W.isNone v = false then OfServer W h self "verify" s fun v s => Go h (W.call "_(_)" [v, chunk]) s use else use chunk s
theorem takeChunk_is {h : O → U → Prop} {self c : O} {s : U} {k : Unit → U → Prop} : Tries (takeChunk W self c s) k h ↔ TakeChunkIs W h self c s k := by push_f takeChunk TakeChunkIs [useConfig_is, ofServer_is, OfServer]
/-- Four bytes, the size as `>L`; with fewer nothing happens. Then so many bytes, and what is done with them. An OSError of any of it with `errno` RESET_ERROR ends it without a word; one with another number goes on. -/
def ServeOneIs (n : Nat) (self : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let h := Exc W "OSError" (fun e s => after c := W.attr "errno" e; after b := W.test "_ != _" [c, W.glob "RESET_ERROR"]; if b = true then h e s else gives ()) h
  after conn := W.attr "connection" self; after c := W.call "_.recv(_)" [conn, W.int 4]; after m := W.num "len(_)" [c]; if m = 4 then
    after t := W.call "struct.unpack(_, _)" [W.s ">L", c]; Idx W h t (W.int 0) s fun z s => after cn := W.attr "connection" self; after c := W.call "_.recv(_)" [cn, z]; RecvAllIs W h n conn z c s fun c s => TakeChunkIs W h self c s k
  else gives ()
theorem serveOne_only (n : Nat) : Only (fun a s R => ServeOneIs W n a s (Ret R) (Err R)) (serveOne W n) := by same_f ServeOneIs serveOne [recvAll_is, takeChunk_is]
/-- Whether one of the items begins with `socket.AF_INET`; items after the first such one are not asked for. -/
def AnyInetIs (h : O → U → Prop) (n : Nat) (infos : O) (s : U) (k : Bool → U → Prop) : Prop :=
  after it := W.call "iter(_)" [infos]; While W h (fun (_ : Unit) s k => Go h (W.next it) s fun x s => match x with
    | none => k (.inr false) s
    | some x => Idx W h x (W.int 0) s fun f s => after b := W.test "_ == _" [f, W.glob "socket.AF_INET"]; if b = true then k (.inr true) s else k (.inl ()) s) n () s k
theorem anyInet_is {h : O → U → Prop} {n : Nat} {l : O} {s : U} {k : Bool → U → Prop} : Tries (anyInet W n l s) k h ↔ AnyInetIs W h n l s k := by
  unfold anyInet AnyInetIs
  push []
  nx
  refine (while_iff (fun _ s k => ?_) _ _ _ _).symm
  push []
  nx
  split <;> push [idx_is]
/-- The addresses of the host (`localhost`) and port (9030) for a stream; an OSError of that is as if nothing was asked. If none of them is of AF_INET, the family of the first is set as `address_family`. What ThreadingTCPServer does at its start gets the pair and the handler. `abort` is set to 0 under `logging._lock`;
`timeout` is 1; `ready` and `verify` are the arguments, None if left out. -/
def RecvInitIs (n : Nat) (a : O × RecvArgs O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, a) := a
  let host := a.host.getD (W.s "localhost")
  let port := a.port.getD (W.int 9030)
  let rest (s : U) : Prop :=
    then! W.call "ThreadingTCPServer.__init__(_, _, _)" [self, W.tup [host, port], a.handler.getD W.none]; after l := W.call "logging._lock" []; Within W h l s (fun (_ : Unit) s =>
      put "timeout" self (W.int 1); put "ready" self (a.ready.getD W.none); put "verify" self (a.verify.getD W.none); gives ()) fun _ s k h => Go h (W.setattr "abort" self (W.int 0)) s k
  Go (Exc W "OSError" (fun _ s => rest s) h) (W.call "socket.getaddrinfo(_, _, type=_)" [host, port, W.glob "socket.SOCK_STREAM"]) s fun infos s =>
  AnyInetIs W h n infos s fun b s => if b = false then Idx W h infos (W.int 0) s fun x s => Idx W h x (W.int 0) s fun f s => (put "address_family" self f; rest s) else rest s
theorem recvInit_only (n : Nat) : Only (fun a s R => RecvInitIs W n a s (Ret R) (Err R)) (recvInit W n) := by same_f RecvInitIs recvInit [anyInet_is]
/-- Until `abort` is true: `select` waits for the socket at most `timeout`; if it can be read, one request is handled; then `abort` is read under `logging._lock`. The first pass does not look at `abort`. At the end the server is closed; after an exception it is not. -/
def ServeIs (n : Nat) (self : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  then! W.call "import select" []; While W h (fun ab s k => after b := W.truth ab; if b = true then k (.inr ()) s else
    after x := W.attr "socket" self; after fd := W.call "_.fileno()" [x]; after t := W.attr "timeout" self; after r := W.call "select.select(_, _, _, _)" [W.lst [fd], W.lst [], W.lst [], t]; after q := W.triple r; after b := W.truth q.1;
    let next (s : U) : Prop := after l := W.call "logging._lock" []; Within W h l s (fun x s => k (.inl x) s) fun _ s k h => Go h (W.attr "abort" self) s k
    if b = true then (then! W.call "_.handle_request()" [self]; next s) else next s) n (W.int 0) s fun _ s => then! W.call "_.server_close()" [self]; gives ()
theorem serve_only (n : Nat) : Only (fun a s R => ServeIs W n a s (Ret R) (Err R)) (serve W n) := by same_f ServeIs serve []
/-- What a thread does at its start; then the receiver class, the handler class, the port and `verify` are kept, and `ready` is a new event. -/
def ThreadInitIs (a : O × O × O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, rcvr, hdlr, port, verify) := a
  then! W.call "super().__init__()" [self]; put "rcvr" self rcvr; put "hdlr" self hdlr; put "port" self port; put "verify" self verify; after e := W.call "threading.Event()" []; put "ready" self e; gives ()
theorem threadInit_only : Only (fun a s R => ThreadInitIs W a s (Ret R) (Err R)) (threadInit W) := by same_f ThreadInitIs threadInit []
/-- The server is made from the attributes of the thread; after any exception of that `ready` is set, so that nobody waits for ever, and the exception goes on. The port 0 is replaced by the one that the server has got. `ready` is set; the server becomes `_listener` under `logging._lock`; and it serves until it is stopped.
So `ready` is set before `_listener` is: a `stopListening` between the two finds no server. -/
def ThreadRunIs (self : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let bad (e : O) (s : U) : Prop := after r := W.attr "ready" self; then! W.call "_.set()" [r]; h e s
  Go bad (W.attr "rcvr" self) s fun r s => Go bad (W.attr "port" self) s fun p s => Go bad (W.attr "hdlr" self) s fun y s => Go bad (W.attr "ready" self) s fun e s => Go bad (W.attr "verify" self) s fun v s =>
  Go bad (W.call "_(port=_, handler=_, ready=_, verify=_)" [r, p, y, e, v]) s fun x s =>
  let rest (s : U) : Prop := after r := W.attr "ready" self; then! W.call "_.set()" [r]; after l := W.call "logging._lock" [];
    Within W h l s (fun (_ : Unit) s => then! W.call "_.serve_until_stopped()" [x]; gives ()) fun _ s k h => then! W.call "_listener = _" [x]; gives ()
  after p := W.attr "port" self; after b := W.test "_ == _" [p, W.int 0]; if b = true then (after d := W.attr "server_address" x; Idx W h d (W.int 1) s fun p s => put "port" self p; rest s) else rest s
theorem threadRun_only : Only (fun a s R => ThreadRunIs W a s (Ret R) (Err R)) (threadRun W) := by same_f ThreadRunIs threadRun []
/-- Under `logging._lock`: if there is a true `_listener`, its `abort` is 1 and `_listener` is None. It does not wait for the server to end; without a listener nothing happens. -/
def StopListeningIs (_ : Unit) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  after l := W.call "logging._lock" []; Within W h l s k fun _ s k h => after x := W.call "_listener" []; after b := W.truth x; if b = true then (after x := W.call "_listener" []; put "abort" x (W.int 1); then! W.call "_listener = None" []; gives ()) else gives ()
theorem stopListening_only : Only (fun a s R => StopListeningIs W a s (Ret R) (Err R)) (stopListening W) := by same_f StopListeningIs stopListening []
end
end PyLean.TextLibs.Lf

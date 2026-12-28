import PyLean.CoreLibs.PstatsMod.Print

/-! Lib/pstats.py: `Stats(...)`, `init`, `load_stats`, `add` with items of all kinds, `dump_stats`, `SampledStats(...)`, `stats_factory`, and `ProfileBrowser`; the files, the profile objects and the streams are any world `ω`. -/

namespace PyLean.CoreLibs.PstatsMod
open PyLean.Binary64

/-- An item of a dict of profile data: a function with its entry, the marker `('__sampled__',)`, or anything else; the exception is the one that `get_top_level_stats` meets at it. -/
inductive RawItem where
  | entry (f : Func) (e : Entry) | marker (e : Exc) | bad (e : Exc)
  deriving DecidableEq, Repr
abbrev Raw := List RawItem
def RawItem.isMarker : RawItem → Bool | .marker _ => true | _ => false

/-- What happens outside: each call has a result or an exception, and may change the world. -/
structure World (ω : Type) where
  /-- `write` of a stream; stream 0 is `sys.stdout` -/
  write : Nat → Stream ω
  /-- `open(name, 'rb')`, or `'wb'` -/
  opens : Txt → Bool → ω → R Nat × ω
  load : Nat → ω → R Raw × ω
  dump : Nat → Stats → ω → R Unit × ω
  close : Nat → ω → Option Exc × ω
  /-- `time.ctime(os.stat(name).st_mtime)`, none if one of them raises -/
  stamp : Txt → ω → Option Txt × ω
  /-- a profile object: `create_stats()`, reading `stats`, `stats = {}` -/
  create : Nat → ω → Option Exc × ω
  getStats : Nat → ω → R Raw × ω
  clear : Nat → ω → Option Exc × ω
  /-- `repr` of a text, of any other object, and of the class Stats or SampledStats -/
  repr : Txt → Txt
  reprObj : Nat → Txt
  reprCls : Bool → Txt
  /-- about an exception: is it an OSError, is it an Exception, `str`, the name of its class, `str(args[1])` -/
  isOS : Exc → Bool
  isExc : Exc → Bool
  str : Exc → Txt
  cls : Exc → Txt
  arg1 : Exc → Option Txt
  /-- `line.split()`, `int(t)` and `float(t)`, none for a ValueError -/
  split : Txt → List Txt
  toInt : Txt → Option Int
  toFloat : Txt → Option F64

section
variable {ω : Type} (W : World ω)

/-- `with open(name, mode) as f: op(f)` -/
def withFile {α : Type} (t : Txt) (wb : Bool) (op : Nat → ω → R α × ω) (w : ω) : R α × ω :=
  match W.opens t wb w with
  | (.error e, w) => (.error e, w)
  | (.ok f, w) =>
    let r := op f w
    match W.close f r.2 with
    | (none, w) => (r.1, w)
    | (some e, w) => (.error e, w)

/-- What `Stats` can be given: None, a text, an object with `create_stats`, or any other object -/
inductive Arg where
  | none | file (t : Txt) | profile (id : Nat) | other (id : Nat)
  deriving DecidableEq, Repr
def noStats (sampled : Bool) (r : Txt) : Exc := .typeError (tx "Cannot create or construct a " ++ W.reprCls sampled ++ tx " object from " ++ r)
/-- The class (is it SampledStats), `stats` and `files` -/
abbrev Loaded := Bool × Raw × List Txt
/-- `load_stats`, :136-161, on an object in any state: the three attributes afterwards, also if it raises -/
def loadStats (s : Loaded) (a : Arg) (w : ω) : R Unit × (Loaded × ω) :=
  match a with
  | .none => (.ok (), ((s.1, [], s.2.2), w))
  | .file t =>
    match withFile W t false W.load w with
    | (.error e, w) => (.error e, (s, w))
    | (.ok raw, w) =>
      let sampled := if raw.any RawItem.isMarker then true else s.1
      let stats := if raw.any RawItem.isMarker then raw.filter fun i => !i.isMarker else raw
      let d := W.stamp t w
      let arg := match d.1 with | some s => s ++ tx "    " ++ t | none => t
      (if stats.isEmpty then .error (noStats W sampled (W.repr arg)) else .ok (), ((sampled, stats, [arg]), d.2))
  | .profile p =>
    match W.create p w with
    | (some e, w) => (.error e, (s, w))
    | (none, w) => match W.getStats p w with
      | (.error e, w) => (.error e, (s, w))
      | (.ok raw, w) => match W.clear p w with
        | (some e, w) => (.error e, ((s.1, raw, s.2.2), w))
        | (none, w) => (.ok (), ((s.1, raw, s.2.2), w))
  | .other i => (if s.2.1.isEmpty then .error (noStats W s.1 (W.reprObj i)) else .ok (), (s, w))
/-- The entries up to the first item that is none, and its exception -/
def entries' : Raw → Stats × Option Exc
  | [] => ([], none)
  | .entry f e :: l => let r := entries' l; ((f, e) :: r.1, r.2)
  | .marker e :: _ | .bad e :: _ => ([], some e)
/-- `init` after `load_stats`, :129-134; `st` is the object's stream, `ty` its `sort_type`, which `init` does not touch. An entry whose name cannot be made ends the loop before a bad item behind it. -/
def finish (st : Nat) (ty : Option Txt) (r : Loaded) (w : ω) : R Obj × ω :=
  let e := entries' r.2.1
  let failed (x : Exc) : R Obj × ω :=
    match wrs (W.write st) (piece [tx "Invalid timing data " ++ r.2.2.getLast?.getD []]) ({}, w) with
    | (.ok _, w) => (.error x, w.2)
    | (.error x, w) => (.error x, w.2)
  match topLevelStats { sampled := r.1, stats := e.1, files := r.2.2, sortType := ty } with
  | (_, .error x) => failed x
  | (o, .ok _) => match e.2 with
    | none => (.ok o, w)
    | some x => failed x
/-- `init`, :117-134, on an object in any state: only its class and `sort_type` are still there. -/
def init (sampled : Bool) (ty : Option Txt) (st : Nat) (a : Arg) (w : ω) : R Obj × ω :=
  match loadStats W (sampled, [], []) a w with
  | (.error e, (_, w)) => (.error e, w)
  | (.ok _, (r, w)) => finish W st ty r w
/-- An item of `add`: a Stats or SampledStats object, or anything else -/
inductive Item where
  | arg (a : Arg) | stats (o : Obj) (id : Nat)
  deriving DecidableEq, Repr
def Item.asArg : Item → Arg | .arg a => a | .stats _ i => .other i
/-- The loop of `add` over the reversed items, :176-196; `none` is the object itself, as it is when its turn comes. -/
def addLoop' : Obj → List (Option Item) → ω → R Unit × (Obj × ω)
  | o, [], w => (.ok (), (o, w))
  | o, i :: l, w =>
    let i' : R Obj × ω := match i with
      | none => (.ok o, w)
      | some (.stats p id) => if p.sampled = o.sampled then (.ok p, w) else init W false none 0 (.other id) w
      | some (.arg a) => init W false none 0 a w
    match i' with
    | (.error e, w) => (.error e, (o, w))
    | (.ok p, w) => match addOne o p with
      | (o, .error e) => (.error e, (o, w))
      | (o, .ok _) => addLoop' o l w
/-- `add`, :173-197 -/
def addItems (o : Obj) (l : List (Option Item)) (w : ω) : R Unit × (Obj × ω) := addLoop' W o l.reverse w
/-- `dump_stats`, :199-202 -/
def dumpStats (o : Obj) (t : Txt) (w : ω) : R Unit × ω := withFile W t true (fun f => W.dump f o.stats) w
/-- `stream or sys.stdout` -/
def streamOf (s : Option (Nat × Bool)) : Nat := match s with | some (s, true) => s | _ => 0
/-- `Stats(*args, stream=...)`, :107-115: the object and its stream; `stream` is given with its truth. -/
def newStats (sampled : Bool) (args : List Item) (stream : Option (Nat × Bool)) (w : ω) : R (Obj × Nat) × ω :=
  let st := streamOf stream
  let (a, l) := match args with | [] => (Arg.none, []) | a :: l => (a.asArg, l)
  match init W sampled none st a w with
  | (.error e, w) => (.error e, w)
  | (.ok o, w) => match addItems W o (l.map some) w with
    | (.error e, (_, w)) => (.error e, w)
    | (.ok _, (o, w)) => (.ok (o, st), w)
/-- `SampledStats(*args, stream=...)`, :529-546 -/
def newSampled (args : List Item) (stream : Option (Nat × Bool)) (w : ω) : R (Obj × Nat) × ω :=
  match newStats W true args stream w with
  | (.ok (o, s), w) => (.ok ({ o with sortArg := sortSampled }, s), w)
  | r => r
/-- `stats_factory`, :656-663, with a StatsLoaderShim, :647-654, whose `create_stats` does nothing -/
def factory (raw : Raw) (w : ω) : R Obj × ω :=
  if raw.any RawItem.isMarker then
    match finish W 0 none (true, raw.filter (fun i => !i.isMarker), []) w with
    | (.ok o, w) => (.ok { o with sortArg := sortSampled }, w)
    | r => r
  else finish W 0 none (false, raw, []) w

/-! ### ProfileBrowser -/

structure Browser where
  prompt : Txt := tx "% "
  stats : Option Obj := none
  deriving DecidableEq, Repr
/-- A command: its result is None or an int. -/
abbrev B (ω : Type) := Browser × ω → R (Option Int) × (Browser × ω)
/-- `print` of these lines, one call each, and then `return r` -/
def say (lines : List (List Txt)) (r : Option Int) : B ω := fun s =>
  match wrs (W.write 0) (lines.flatMap fun a => piece a) ({}, s.2) with
  | (.ok _, w) => (.ok r, (s.1, w.2))
  | (.error e, w) => (.error e, (s.1, w.2))
def noObject : List (List Txt) := [[tx "No statistics object is loaded."]]
inductive Report where
  | stats | callees | callers
  deriving DecidableEq, Repr
def Report.run (X : Outside) : Report → List Sel → P ω Unit
  | .stats => printStats (W.write 0) X | .callees => printCallees (W.write 0) X | .callers => printCallers (W.write 0) X
/-- The loop of `generic`, :684-699: the arguments, and the messages on the way -/
def terms : List Txt → List Sel × List (List Txt)
  | [] => ([], [])
  | t :: l =>
    let r := terms l
    match W.toInt t with
    | some n => (.int false n :: r.1, r.2)
    | none => match W.toFloat t with
      | some x => if F64.gt x F64.one || F64.lt x (F64.zero false) then (r.1, [tx "Fraction argument must be in [0, 1]"] :: r.2) else (.float x :: r.1, r.2)
      | none => (.text t :: r.1, r.2)
/-- `generic`, :681-704 -/
def generic (X : Outside) (fn : Report) (line : Txt) : B ω := fun s =>
  let r := terms W (W.split line)
  match say W r.2 none s with
  | (.error e, s) => (.error e, s)
  | (.ok _, s) => match s.1.stats with
    | some o => match fn.run W X r.1 (o, s.2) with
      | (.ok _, (o, w)) => (.ok (some 0), ({ s.1 with stats := some o }, w))
      | (.error e, (o, w)) => (.error e, ({ s.1 with stats := some o }, w))
    | none => say W noObject (some 0) s
def genericLines : List (List Txt) := [[tx "Arguments may be:"], [tx "* An integer maximum number of entries to print."], [tx "* A decimal fractional number between 0 and 1, controlling"],
  [tx "  what fraction of selected entries to print."], [tx "* A regular expression; only entries with function names"], [tx "  that match it are printed."]]
/-- `generic_help`, :705-711 -/
def genericHelp : B ω := say W genericLines none
/-- `do_add`, :713-721 -/
def doAdd (line : Txt) : B ω := fun s =>
  match s.1.stats with
  | some o => match addItems W o [some (.arg (.file line))] s.2 with
    | (.ok _, (o, w)) => (.ok (some 0), ({ s.1 with stats := some o }, w))
    | (.error e, (o, w)) =>
      let s := ({ s.1 with stats := some o }, w)
      if W.isOS e then say W [[tx "Failed to load statistics for " ++ line ++ tx ": " ++ W.str e]] (some 0) s else (.error e, s)
  | none => say W noObject (some 0) s
/-- `do_read` with a line, :749-766 -/
def readFile (line : Txt) : B ω := fun s =>
  let r : R Obj × ω := match withFile W line false W.load s.2 with
    | (.error e, w) => (.error e, w)
    | (.ok raw, w) => factory W raw w
  match r with
  | (.ok o, w) =>
    let d := W.stamp line w
    let arg := match d.1 with | some t => t ++ tx "    " ++ line | none => line
    (.ok (some 0), ({ prompt := line ++ tx "% ", stats := some { o with files := [arg] } }, d.2))
  | (.error e, w) =>
    if W.isOS e then match W.arg1 e with
      | some t => say W [[t]] none (s.1, w)
      | none => (.error (.indexError (tx "tuple index out of range")), (s.1, w))
    else if W.isExc e then say W [[W.cls e ++ tx ":", W.str e]] none (s.1, w)
    else (.error e, (s.1, w))
/-- `do_read`, :748-772 -/
def doRead (line : Txt) : B ω := fun s =>
  if line ≠ [] then readFile W line s
  else if s.1.prompt.length > 2 then
    match readFile W (s.1.prompt.take (s.1.prompt.length - 2)) s with
    | (.ok _, s) => (.ok (some 0), s)
    | r => r
  else say W [[tx "No statistics object is current -- cannot reload."]] (some 0) s
/-- `ProfileBrowser(profile)`, :673-679 -/
def newBrowser (profile : Option Txt) (w : ω) : R Browser × ω :=
  match profile with
  | none => (.ok {}, w)
  | some p => match doRead W p ({}, w) with
    | (.ok _, s) => (.ok s.1, s.2)
    | (.error e, s) => (.error e, s.2)
/-- `do_reverse`, :777-782 -/
def doReverse (_line : Txt) : B ω := fun s => match s.1.stats with
  | some o => (.ok (some 0), ({ s.1 with stats := some (reverseOrder o) }, s.2))
  | none => say W noObject (some 0) s
/-- `do_strip`, :810-814 -/
def doStrip (_line : Txt) : B ω := fun s => match s.1.stats with
  | some o => match stripDirs o with
    | (o, .ok _) => (.ok none, ({ s.1 with stats := some o }, s.2))
    | (o, .error e) => (.error e, ({ s.1 with stats := some o }, s.2))
  | none => say W noObject none s
/-- `do_sort`, :786-797 -/
def doSort (line : Txt) : B ω := fun s => match s.1.stats with
  | none => say W noObject none s
  | some o =>
    let o := sortArgDefs sortDefault o
    if line ≠ [] ∧ (W.split line).all (fun x => decide (x ∈ o.sortArg.keys)) = true then
      match sortStats sortDefault o ((W.split line).map .text) with
      | (o, .ok _) => (.ok (some 0), ({ s.1 with stats := some o }, s.2))
      | (o, .error e) => (.error e, ({ s.1 with stats := some o }, s.2))
    else say W ([tx "Valid sort keys (unique prefixes are accepted):"] :: sortDefault.map fun p => [p.1 ++ tx " -- " ++ p.2.2]) (some 0) ({ s.1 with stats := some o }, s.2)
/-- `complete_sort`, :801-802 -/
def completeSort (text : Txt) : List Txt := sortDefault.keys.filter fun a => text.isPrefixOf a
/-- `postcmd`, :821-824 -/
def postcmd {α : Type} (truth : α → Bool) (stop : α) (_line : Txt) : Option α := if truth stop then some stop else none
def doEOF (_line : Txt) : B ω := say W [[[]]] (some 1)
def doQuit (_line : Txt) : B ω := fun s => (.ok (some 1), s)
def helpLines : String → Option (List String)
  | "add" => some ["Add profile info from given file to current statistics object."]
  | "EOF" => some ["Leave the profile browser."]
  | "quit" => some ["Leave the profile browser."]
  | "read" => some ["Read in profile data from a specified file.", "Without argument, reload the current file."]
  | "reverse" => some ["Reverse the sort order of the profiling report."]
  | "sort" => some ["Sort profile data according to specified keys.", "(Typing `sort' without arguments lists valid keys.)"]
  | "strip" => some ["Strip leading path information from filenames in the report."]
  | "help" => some ["Show help for a given command."]
  | _ => none
/-- `help_add`, `help_EOF`, `help_quit`, `help_read`, `help_reverse`, `help_sort`, `help_strip`, `help_help` -/
def help (name : String) : B ω := say W (((helpLines name).getD []).map fun t => [tx t]) none
def reportText : Report → String
  | .stats => "Print statistics from the current stat object." | .callees => "Print callees statistics from the current stat object." | .callers => "Print callers statistics from the current stat object."
/-- `help_callees`, :727-729, `help_callers`, :733-735, `help_stats`, :806-808: a line, and then `generic_help` -/
def helpReport (r : Report) : B ω := fun s =>
  match say W [[tx (reportText r)]] none s with
  | (.ok _, s) => genericHelp W s
  | r => r
end
end PyLean.CoreLibs.PstatsMod

/-! ### Small constructors -/

namespace PyLean.CoreLibs.PstatsMod
/-- A member of SortKey: its text, which is also `_value_`, and `_all_values` -/
structure Member where
  value : Txt
  all : List Txt
  deriving DecidableEq, Repr
/-- `SortKey.__new__(cls, *values)`, :47-54, with `cls._value2member_map_` before and after -/
def sortKeyNew (values : List Txt) (map : Dict Txt Member) : R Member × Dict Txt Member :=
  match values with
  | [] => (.error (.indexError (tx "tuple index out of range")), map)
  | v :: l => (.ok ⟨v, v :: l⟩, l.foldl (fun m o => m.set o ⟨v, v :: l⟩) map)
end PyLean.CoreLibs.PstatsMod

import PyLean.CoreLibs.ConfigMod.Interp

/-! Access, change and writing in Lib/configparser.py, CPython 3.15.2, :656-742, :823-1061, :1198-1426. -/

namespace PyLean.CoreLibs.ConfigMod

open PyLean PyLean.CoreLibs.Cli

section
variable {ω U F I : Type} [DecidableEq U] (W : World ω U F I) (C : Conf U)

/-- `not section or section == self.default_section`. -/
def isDefault (sec : Obj U) : M ω U Bool := do
  if ← truth W sec then return decide (sec = C.dflt) else return true
/-- The dict that `set` and `remove_option` change, :954-960 and :1007-1013. -/
def sectDict (sec : Obj U) : M ω U (Loc U) := do
  if ← isDefault W C sec then return .dflt
  else if ((← peek).sections.lookup sec).isSome then return .sect sec
  else cfg (noSectionError W sec)

/-- `sections`, :705-708. -/
def sections : M ω U (List (Obj U)) := do return (← peek).sections.map (·.1)
/-- `RawConfigParser.add_section`, :710-726. -/
def addSection (sec : Obj U) : M ω U Unit := do
  if sec = C.dflt then do let r ← reprM W sec; fail "ValueError" (ofStr (cs "Invalid section name: " ++ r))
  else if sec = .unnamed ∧ ¬ C.ready then notYet W
  else if sec = .unnamed ∧ ¬ C.allowUnnamed then raise (.cfg unnamedDisabledError)
  else if ((← peek).sections.lookup sec).isSome then cfg (dupSectionError W sec .none .none)
  else do
    setSection sec []
    let p ← newProxy W sec
    setProxy sec p
/-- `has_section`, :728-733. -/
def hasSection (sec : Obj U) : M ω U Bool := do return ((← peek).sections.lookup sec).isSome
/-- `options`, :735-742. -/
def options (sec : Obj U) : M ω U (List PStr) := do
  let s ← peek
  match s.sections.lookup sec with
  | none => cfg (noSectionError W sec)
  | some d => return (update d s.defaults).map (·.1)
/-- `vardict` of `_unify_values`, :1216-1221: the items of an iterator. -/
def varItems (it : I) : Nat → Dict U → M ω U (Dict U)
  | 0, _ => fuel
  | n + 1, d => do
    match ← run (W.nextPair it) with
    | none => return d
    | some (k, v) => do
      let v ← (if v ≠ .none then do let t ← strM W v; return .str t else return v)
      let k ← run (W.xform k)
      varItems it n (put k v d)
/-- `_unify_values`, :1204-1222: the dicts of the ChainMap. -/
def unifyValues (n : Nat) (sec vars : Obj U) : M ω U (List (Dict U)) := do
  let s ← peek
  let sd ← (match s.sections.lookup sec with
    | some d => return d
    | none => if sec ≠ C.dflt then cfg (noSectionError W sec) else return [])
  let vd ← (if ← truth W vars then do let it ← run (W.items vars); varItems W it n [] else return [])
  return [vd, sd, s.defaults]
/-- `RawConfigParser.get`, :823-858; `before` is `self._interpolation.before_get(self, ...)`, and a `fallback` that is not given is none. -/
def getWith (before : Obj U → Obj U → Obj U → List (Dict U) → M ω U (Obj U)) (n : Nat) (sec opt : Obj U) (raw : Bool) (vars : Obj U)
    (fallback : Option (Obj U)) : M ω U (Obj U) := do
  let r ← tryX (do let d ← unifyValues W C n sec vars; return some d)
    fun e => if isA W "NoSectionError" e ∧ fallback.isSome then some (pure none) else none
  match r with
  | none => return fallback.getD .none
  | some d => do
    let o ← run (W.xform opt)
    match getKey d o with
    | none => match fallback with
      | none => cfg (noOptionError W (.str o) sec)
      | some f => return f
    | some v => if raw ∨ v = .none then return v else before sec (.str o) v d
/-- `parser.get(sec, opt, raw=True)`, with a fallback or without. -/
def getRaw (n : Nat) (sec opt : Obj U) (fallback : Option (Obj U)) : M ω U (Obj U) := getWith W C (fun _ _ _ _ => fuel) n sec opt true .none fallback
/-- `d` of `items`, and the keys, :902-912. -/
def itemDict (n : Nat) (sec vars : Obj U) : M ω U (Dict U × List PStr) := do
  let s ← peek
  let d ← (match s.sections.lookup sec with
    | some e => return update s.defaults e
    | none => if sec ≠ C.dflt then cfg (noSectionError W sec) else return s.defaults)
  let keys := d.map (·.1)
  if ← truth W vars then do
    let it ← run (W.items vars)
    let rec go : Nat → Dict U → M ω U (Dict U)
      | 0, _ => fuel
      | n + 1, d => do
        match ← run (W.nextPair it) with
        | none => return d
        | some (k, v) => do let k ← run (W.xform k); go n (put k v d)
    let d ← go n d
    return (d, keys)
  else return (d, keys)
/-- `[(option, value_getter(option)) for option in orig_keys]`, :913-917. -/
def itemValues (before : Obj U → Obj U → Obj U → List (Dict U) → M ω U (Obj U)) (sec : Obj U) (raw : Bool) (d : Dict U) : List PStr → M ω U (Dict U)
  | [] => return []
  | k :: ks => do
    let v ← (match d.lookup k with
      | none => keyError (.str k)
      | some v => if raw then return v else before sec (.str k) v [d])
    let l ← itemValues before sec raw d ks
    return (k, v) :: l
/-- `items` for a section, :902-917. -/
def itemsWith (before : Obj U → Obj U → Obj U → List (Dict U) → M ω U (Obj U)) (n : Nat) (sec : Obj U) (raw : Bool) (vars : Obj U) : M ω U (Dict U) := do
  let (d, keys) ← itemDict W C n sec vars
  itemValues before sec raw d keys
/-- `dict(parser.items(sec, raw=True))`. -/
def itemsRaw (n : Nat) (sec : Obj U) : M ω U (Dict U) := do
  let l ← itemsWith W C (fun _ _ _ _ => fuel) n sec true .none
  return update [] l
/-- `self._interpolation.before_get(self, ...)` for a parser whose `get` and `items` are those of this class. -/
def interpolate (n : Nat) : Obj U → Obj U → Obj U → List (Dict U) → M ω U (Obj U) :=
  beforeGet W (fun s o v => getRaw W C n s o (some v)) (fun s o => getRaw W C n s o none) (itemsRaw W C n)
def get (n : Nat) (sec opt : Obj U) (raw : Bool) (vars : Obj U) (fallback : Option (Obj U)) : M ω U (Obj U) :=
  getWith W C (interpolate W C n) n sec opt raw vars fallback
/-- What `items` gives: the list of a section, or a new `ItemsView` of the parser, which has nothing in it but the parser. -/
inductive Items (U : Type) where | list (d : Dict U) | view
  deriving DecidableEq, Repr
/-- `items`, :889-917. Without a section it is `Mapping.items()`, Lib/_collections_abc.py:811-813. -/
def items (n : Nat) (sec : Option (Obj U)) (raw : Bool) (vars : Obj U) : M ω U (Items U) :=
  match sec with
  | none => return .view
  | some sec => do let l ← itemsWith W C (interpolate W C n) n sec raw vars; return .list l
/-- `_get`, :860-861, for a method `get`. -/
def getConverted (get : Obj U → Obj U → Bool → Obj U → Option (Obj U) → M ω U (Obj U)) (sec : Obj U) (conv : Obj U → M ω U (Obj U)) (opt : Obj U)
    (raw : Bool) (vars : Obj U) : M ω U (Obj U) := do
  let v ← get sec opt raw vars none
  conv v
/-- `_get_conv`, :863-871. -/
def getConv (get : Obj U → Obj U → Bool → Obj U → Option (Obj U) → M ω U (Obj U)) (sec opt : Obj U) (conv : Obj U → M ω U (Obj U)) (raw : Bool)
    (vars : Obj U) (fallback : Option (Obj U)) : M ω U (Obj U) :=
  tryX (getConverted get sec conv opt raw vars) fun e =>
    if isA W "NoSectionError" e ∨ isA W "NoOptionError" e then fallback.map pure else none
/-- `s.lower()`. -/
def lower (s : PStr) : PStr := (UnicodeObj.doLower s).res
/-- `RawConfigParser.optionxform`, :932-933. -/
def optionxform : Obj U → M ω U (Obj U)
  | .str s => return .str (lower s)
  | o => noAttr W o "lower"
/-- `_convert_to_boolean`, :1224-1229. -/
def convertToBoolean : Obj U → M ω U (Obj U)
  | .str s => match C.booleans.lookup (lower s) with
    | some b => return b
    | none => fail "ValueError" (ofStr (cs "Not a boolean: " ++ s))
  | o => noAttr W o "lower"
/-- `getint`, :874-877; `getfloat`, :879-882; `getboolean`, :884-887. -/
def getInt (get : Obj U → Obj U → Bool → Obj U → Option (Obj U) → M ω U (Obj U)) (sec opt : Obj U) (raw : Bool) (vars : Obj U)
    (fallback : Option (Obj U)) : M ω U (Obj U) := getConv W get sec opt (fun v => run (W.int v)) raw vars fallback
def getFloat (get : Obj U → Obj U → Bool → Obj U → Option (Obj U) → M ω U (Obj U)) (sec opt : Obj U) (raw : Bool) (vars : Obj U)
    (fallback : Option (Obj U)) : M ω U (Obj U) := getConv W get sec opt (fun v => run (W.float v)) raw vars fallback
def getBoolean (get : Obj U → Obj U → Bool → Obj U → Option (Obj U) → M ω U (Obj U)) (sec opt : Obj U) (raw : Bool) (vars : Obj U)
    (fallback : Option (Obj U)) : M ω U (Obj U) := getConv W get sec opt (convertToBoolean W C) raw vars fallback

/-- `has_option`, :935-947. -/
def hasOption (sec opt : Obj U) : M ω U Bool := do
  if ← isDefault W C sec then do
    let o ← run (W.xform opt)
    return ((← peek).defaults.lookup o).isSome
  else match (← peek).sections.lookup sec with
    | none => return false
    | some _ => do
      let o ← run (W.xform opt)
      let s ← peek
      return ((dictAt (.sect sec) s).lookup o).isSome || (s.defaults.lookup o).isSome
/-- `RawConfigParser.set`, :949-961. -/
def set (sec opt value : Obj U) : M ω U Unit := do
  let v ← (if ← truth W value then beforeSet W sec opt value else return value)
  let l ← sectDict W C sec
  let o ← run (W.xform opt)
  setAt l o v
/-- `remove_option`, :1005-1018. -/
def removeOption (sec opt : Obj U) : M ω U Bool := do
  let l ← sectDict W C sec
  let o ← run (W.xform opt)
  let s ← peek
  let existed := ((dictAt l s).lookup o).isSome
  if existed then do
    change fun s => match l with
      | .dflt => { s with defaults := del o s.defaults }
      | .sect k => { s with sections := put k (del o (dictAt l s)) s.sections }
    return existed
  else return existed
/-- `remove_section`, :1020-1026. Every section has a proxy. -/
def removeSection (sec : Obj U) : M ω U Bool := do
  let existed ← hasSection sec
  if existed then do
    change fun s => { s with sections := del sec s.sections, proxies := del sec s.proxies }
    return existed
  else return existed
/-- `__getitem__`, :1028-1031. -/
def getItem (key : Obj U) : M ω U (Proxy U) := do
  let s ← peek
  if key ≠ C.dflt ∧ (s.sections.lookup key).isNone then keyError key
  else match s.proxies.lookup key with
    | some p => return p
    | none => keyError key
/-- `__contains__`, :1053-1054. -/
def containsKey (key : Obj U) : M ω U Bool := do if key = C.dflt then return true else hasSection key
/-- `__delitem__`, :1046-1051. -/
def delItem (key : Obj U) : M ω U Unit := do
  if key = C.dflt then fail "ValueError" "Cannot remove the default section."
  else if ¬ (← hasSection key) then keyError key
  else do let _ ← removeSection key
/-- `popitem`, :919-930. -/
def popItem : M ω U (Obj U × Proxy U) := do
  let l ← sections
  match l with
  | [] => raise (.py (.keyError ""))
  | key :: _ => do
    let value ← getItem C key
    delItem C key
    return (key, value)
/-- `__len__`, :1056-1057, and `__iter__`, :1059-1061. -/
def length : M ω U Nat := do return (← peek).sections.length + 1
def iterKeys : M ω U (List (Obj U)) := do return C.dflt :: (← peek).sections.map (·.1)
/-- What iterating the view of `items()` gives, if the parser is as it is now, Lib/_collections_abc.py:882-884: `(key, parser[key])` for each key of the parser. -/
def viewPairs : List (Obj U) → M ω U (List (Obj U × Proxy U))
  | [] => return []
  | k :: ks => do let p ← getItem C k; let l ← viewPairs ks; return (k, p) :: l
def viewList : M ω U (List (Obj U × Proxy U)) := do let ks ← iterKeys C; viewPairs C ks
/-- `__setitem__`, :1033-1044, for the method `read_dict` applied to `{key: value}`. -/
def setItem (readDict1 : Obj U → Obj U → M ω U Unit) (key value : Obj U) : M ω U Unit := do
  let same ← (if ← containsKey C key then do let p ← getItem C key; return decide (value = .proxy p.id) else return false)
  if same then return ()
  else do
    let s ← peek
    (if key = C.dflt then change fun s => { s with defaults := [] }
      else if (s.sections.lookup key).isSome then setSection key [] else return () : M ω U Unit)
    readDict1 key value

/-- `_validate_value_types`, :1242-1261. -/
def validateTypes (sec opt value : Obj U) : M ω U Unit := do
  (match sec with
    | .unnamed => if ¬ C.ready then notYet W else if ¬ C.allowUnnamed then raise (.cfg unnamedDisabledError) else return ()
    | .str _ => return ()
    | _ => fail "TypeError" "section names must be strings or UNNAMED_SECTION" : M ω U Unit)
  (match opt with
    | .str _ => return ()
    | _ => fail "TypeError" "option keys must be strings" : M ω U Unit)
  let t ← (if ¬ C.allowNoValue then return true else truth W value)
  if t then (match value with
    | .str _ => return ()
    | _ => fail "TypeError" "option values must be strings")
  else return ()
/-- `ConfigParser.set`, :1273-1277, and `ConfigParser.add_section`, :1279-1284. -/
def cpSet (sec opt value : Obj U) : M ω U Unit := do
  validateTypes W C (.str []) opt value
  set W C sec opt value
def cpAddSection (sec : Obj U) : M ω U Unit := do
  validateTypes W C sec (.str []) (.str [])
  addSection W C sec
/-- `RawConfigParser._read_defaults`, :1198-1202. -/
def readDefaults (n : Nat) (defaults : Obj U) : M ω U Unit := do
  let it ← run (W.items defaults)
  let rec go : Nat → M ω U Unit
    | 0 => fuel
    | n + 1 => do
      match ← run (W.nextPair it) with
      | none => return ()
      | some (k, v) => do let k ← run (W.xform k); setAt .dflt k v; go n
  go n
/-- `ConfigParser._read_defaults`, :1286-1297, for the method `read_dict` applied to `{default_section: defaults}`. -/
def cpReadDefaults (readDict1 : Obj U → Obj U → M ω U Unit) (defaults : Obj U) : M ω U Unit := do
  let hold := (← peek).interp
  finallyX (do change fun s => { s with interp := .plain }; readDict1 C.dflt defaults) (change fun s => { s with interp := hold })

/-! ### `ConverterMapping`, :1370-1426 -/

/-- The loop of `__init__`, :1383-1387. -/
def findGetters : List PStr → List (PStr × Obj U) → M ω U (List (PStr × Obj U))
  | [], d => return d
  | g :: gs, d => match getterMatch g with
    | none => findGetters gs d
    | some name => do
      if ← run (W.callable g) then findGetters gs (put name .none d) else findGetters gs d
/-- `ConverterMapping.__init__`, :1380-1387. -/
def convInit : M ω U Unit := do
  let names ← run W.dir
  let d ← findGetters W names []
  change fun s => { s with convs := d }
/-- `ConverterMapping.__getitem__`, :1389-1390. -/
def convGet (key : Obj U) : M ω U (Obj U) := do
  match key with
  | .str k => match (← peek).convs.lookup k with
    | some v => return v
    | none => keyError key
  | _ => keyError key
/-- `for proxy in self._parser.values(): f(proxy)`: the proxies of the keys, one after the other. -/
def eachProxy (f : Proxy U → Proxy U) : List (Obj U) → M ω U Unit
  | [] => return ()
  | k :: ks => do
    let p ← getItem C k
    setProxy k (f p)
    eachProxy f ks
/-- `ConverterMapping.__setitem__`, :1392-1406. -/
def convSet (key value : Obj U) : M ω U Unit := do
  match key with
  | .str k =>
    if k = [] then fail "ValueError" "Incompatible key: cannot use \"\" as a name"
    else do
      change fun s => { s with convs := put k value s.convs, attrs := put (cs "get" ++ k) (.getter value) s.attrs }
      let keys ← iterKeys C
      eachProxy C (fun p => { p with getters := put (cs "get" ++ k) (.getter value) p.getters }) keys
  | o => do let t ← strM W o; fail "ValueError" (ofStr (cs "Incompatible key: " ++ t ++ cs (" (type: " ++ typeText W o ++ ")")))
/-- `ConverterMapping.__delitem__`, :1408-1420. -/
def convDel (key : Obj U) : M ω U Unit := do
  match key with
  | .str (c :: k) =>
    if ((← peek).convs.lookup (c :: k)).isSome then do
      change fun s => { s with convs := del (c :: k) s.convs, attrs := del (cs "get" ++ c :: k) s.attrs }
      let keys ← iterKeys C
      eachProxy C (fun p => { p with getters := del (cs "get" ++ c :: k) p.getters }) keys
    else keyError key
  | _ => keyError key
/-- `__iter__` and `__len__`, :1422-1426. -/
def convKeys : M ω U (List PStr) := do return (← peek).convs.map (·.1)
def convLen : M ω U Nat := do return (← peek).convs.length

/-! ### `SectionProxy`, :1300-1367 -/

/-- `__repr__`, :1312-1313. -/
def proxyRepr (name : Obj U) : M ω U PStr := do let t ← strM W name; return cs "<Section: " ++ t ++ cs ">"
/-- `__getitem__`, :1315-1318, for the method `get` of the parser. -/
def proxyGetItem (get : Obj U → Obj U → Bool → Obj U → Option (Obj U) → M ω U (Obj U)) (name key : Obj U) : M ω U (Obj U) := do
  if ¬ (← hasOption W C name key) then keyError key else get name key false .none none
/-- `__setitem__`, :1320-1322, for the method `set` of the parser. -/
def proxySetItem (set : Obj U → Obj U → Obj U → M ω U Unit) (name key value : Obj U) : M ω U Unit := do
  validateTypes W C (.str []) key value
  set name key value
/-- `__delitem__`, :1324-1327. -/
def proxyDelItem (name key : Obj U) : M ω U Unit := do
  if ← hasOption W C name key then do
    if ← removeOption W C name key then return () else keyError key
  else keyError key
/-- `__contains__`, :1329-1330. -/
def proxyContains (name key : Obj U) : M ω U Bool := hasOption W C name key
/-- What `_options` gives: a new list, or the dict `_defaults` itself, :1338-1342. -/
inductive Opts where | list (l : List PStr) | defaults
  deriving DecidableEq, Repr
def proxyOptions (name : Obj U) : M ω U Opts := do
  if name ≠ C.dflt then do let l ← options W name; return .list l else return .defaults
def Opts.names (o : Opts) (s : St ω U) : List PStr := match o with | .list l => l | .defaults => s.defaults.map (·.1)
/-- `__len__` and `__iter__`, :1332-1336. -/
def proxyLen (name : Obj U) : M ω U Nat := do let o ← proxyOptions W C name; return (o.names (← peek)).length
def proxyIter (name : Obj U) : M ω U (List PStr) := do let o ← proxyOptions W C name; return o.names (← peek)
/-- `get`, :1354-1367, for the method `get` of the parser, and the function given as `_impl`. -/
def proxyGet (get : Obj U → Obj U → Bool → Obj U → Option (Obj U) → M ω U (Obj U))
    (impl : Option (Obj U → Obj U → Bool → Obj U → Option (Obj U) → M ω U (Obj U))) (name opt fallback : Obj U) (raw : Bool) (vars : Obj U) : M ω U (Obj U) :=
  (match impl with | none => get | some f => f) name opt raw vars (some fallback)

/-! ### `__init__`, :656-700 -/

/-- The value given for `interpolation`. -/
inductive InterpArg (U : Type) where | unset | none | inst (i : Interp) | other (o : Obj U)
  deriving DecidableEq, Repr
structure Args (U : Type) where
  delims : List PStr := [cs "=", cs ":"]
  allowNoValue : Bool := false
  comments : List PStr := [cs "#", cs ";"]
  inline : List PStr := []
  strict : Bool := true
  emptyLines : Bool := true
  dflt : Obj U := .str (cs "DEFAULT")
  interp : InterpArg U := .unset
  converters : Option (List (Obj U × Obj U)) := .none
  defaults : Obj U := .none
  allowUnnamed : Bool := false
/-- The attributes and expressions, :670-685 and :700, for the expressions of the class. -/
def Args.conf (a : Args U) : Conf U where
  delims := a.delims
  strip := commentStrip a.comments a.inline
  strict := a.strict
  allowNoValue := a.allowNoValue
  emptyLines := a.emptyLines
  dflt := a.dflt
  allowUnnamed := a.allowUnnamed
  sect := sectMatch
  opt := optMatch a.delims a.allowNoValue
/-- `self._converters.update(converters)`, for a dict. -/
def convUpdate : List (Obj U × Obj U) → M ω U Unit
  | [] => return ()
  | (k, v) :: l => do convSet W C k v; convUpdate l
/-- `RawConfigParser.__init__`, for the class attribute `_DEFAULT_INTERPOLATION` and the method `_read_defaults`. -/
def init (dfltInterp : Interp) (readDefaults : Conf U → Obj U → M ω U Unit) (a : Args U) : M ω U (Conf U) := do
  let C := a.conf
  change fun s => { s with sections := [], defaults := [], proxies := [], convs := [], attrs := [] }
  convInit W
  let p ← newProxy W a.dflt
  setProxy a.dflt p
  (match a.interp with
    | .unset => change fun s => { s with interp := dfltInterp }
    | .none => change fun s => { s with interp := .plain }
    | .inst i => change fun s => { s with interp := i }
    | .other o => fail "TypeError" ("interpolation= must be None or an instance of Interpolation; got an object of type " ++ typeText W o) : M ω U Unit)
  (match a.converters with | some l => convUpdate W C l | none => return () : M ω U Unit)
  if ← truth W a.defaults then do readDefaults { C with ready := false } a.defaults; return C else return C

/-! ### `write`, :963-1003 and :1231-1240 -/

/-- `d in s`. -/
def isIn (d : PStr) : PStr → Bool
  | [] => d.isEmpty
  | c :: s => d.isPrefixOf (c :: s) || isIn d s
/-- `_validate_key_contents`, :1231-1240. -/
def validateKey (key : PStr) : M ω U Unit :=
  if (C.sect key).isSome then raise (.cfg (invalidWriteError (.str (cs "Cannot write key " ++ key ++ cs "; begins with section pattern"))))
  else match C.delims.find? (isIn · key) with
    | some d => raise (.cfg (invalidWriteError (.str (cs "Cannot write key " ++ key ++ cs "; contains delimiter " ++ d))))
    | none => return ()
/-- `s.replace('\r\n', '\n').replace('\r', '\n')`, then `.replace('\n', '\n\t')`, :998-999. -/
def unixLines : PStr → PStr
  | 13 :: 10 :: s => 10 :: unixLines s
  | c :: s => (if c = 13 then 10 else c) :: unixLines s
  | [] => []
def indented (s : PStr) : PStr := (unixLines s).flatMap fun c => if c = 10 then [10, 9] else [c]
/-- The loop of `_write_section`, :992-1002. -/
def writeOptions (fp : F) (sec : Obj U) (delim : PStr) : Dict U → M ω U Unit
  | [] => return ()
  | (key, value) :: rest => do
    validateKey C key
    let v ← beforeWrite W sec (.str key) value
    let t ← (if v ≠ .none ∨ ¬ C.allowNoValue then do let t ← strM W v; return delim ++ indented t else return [])
    run (W.write fp (key ++ t ++ [10]))
    writeOptions fp sec delim rest
/-- `_write_section`, :988-1003. -/
def writeSection (fp : F) (sec : Obj U) (items : Dict U) (delim : PStr) (unnamed : Bool) : M ω U Unit := do
  (if ¬ unnamed then do let t ← strM W sec; run (W.write fp (cs "[" ++ t ++ cs "]\n")) else return () : M ω U Unit)
  writeOptions W C fp sec delim items
  run (W.write fp [10])
/-- The loop of `write`, :982-986. -/
def writeSections (fp : F) (delim : PStr) : List (Obj U × Dict U) → M ω U Unit
  | [] => return ()
  | (k, d) :: rest => do
    (if k = .unnamed then return () else writeSection W C fp k d delim false : M ω U Unit)
    writeSections fp delim rest
/-- `write`, :963-986. -/
def write (fp : F) (space : Bool) : M ω U Unit := do
  match C.delims with
  | [] => fail "IndexError" "tuple index out of range"
  | d :: _ => do
    let d := if space then cs " " ++ d ++ cs " " else d
    let s ← peek
    (if s.defaults ≠ [] then writeSection W C fp C.dflt s.defaults d false else return () : M ω U Unit)
    (match s.sections.lookup .unnamed with
      | some (p :: ps) => writeSection W C fp .unnamed (p :: ps) d true
      | _ => return () : M ω U Unit)
    writeSections W C fp d s.sections
end
end PyLean.CoreLibs.ConfigMod

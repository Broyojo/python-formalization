import PyLean.CoreLibs.ConfigMod.Read

/-! The interpolations of Lib/configparser.py, CPython 3.15.2, :398-559. -/

namespace PyLean.CoreLibs.ConfigMod

open PyLean PyLean.CoreLibs.Cli

section
variable {ω U F I : Type} [DecidableEq U] (W : World ω U F I)

/-- `map[k]` for a dict, or a ChainMap of these dicts. -/
def getKey : List (Dict U) → PStr → Option (Obj U)
  | [], _ => none
  | d :: ds, k => match d.lookup k with
    | some v => some v
    | none => getKey ds k
/-- `''.join(L)`. -/
def joinAll : Nat → List (Obj U) → M ω U PStr
  | _, [] => return []
  | i, .str s :: l => do let t ← joinAll (i + 1) l; return s ++ t
  | i, o :: _ => fail "TypeError" ("sequence item " ++ toString i ++ ": expected str instance, " ++ typeName W o ++ " found")
/-- `c in v`, for a character. -/
def contains (c : Nat) : Obj U → M ω U Bool
  | .str s => return decide (c ∈ s)
  | .list l => return decide ([c] ∈ l)
  | .other u => run (W.contains u [c])
  | o => fail "TypeError" ("argument of type '" ++ typeName W o ++ "' is not a container or iterable")
def syntaxError {α : Type} (opt sec : Obj U) (msg : PStr) : M ω U α := raise (.cfg (interpolationError .syntax opt sec (.str msg)))
/-- The rest from its first `c` on, and the text before it if there is any, :450-456. -/
def cutAt (c : Nat) (s : PStr) : PStr × PStr := (s.takeWhile (· != c), s.dropWhile (· != c))
def addText (acc : List (Obj U)) (s : PStr) : List (Obj U) := if s = [] then acc else acc ++ [.str s]
/-- `_interpolate_some` for a value that is no str, after :446-448: `while rest:` ends at once, or `rest.find` does not exist. -/
def notStr (acc : List (Obj U)) (v : Obj U) : M ω U (List (Obj U)) := do
  if ← truth W v then noAttr W v "find" else return acc

/-! ### `BasicInterpolation` -/

/-- The loop of `_interpolate_some`, :449-483. `rec` is the call for the value of a variable. -/
def basicLoop (rec : Obj U → List (Obj U) → M ω U (List (Obj U))) (opt sec rawval : Obj U) (map : List (Dict U)) :
    Nat → PStr → List (Obj U) → M ω U (List (Obj U))
  | 0, _, _ => fuel
  | n + 1, rest, acc =>
    if rest = [] then return acc
    else match cutAt 37 rest with
      | (before, []) => return acc ++ [.str before]
      | (before, r) => do
        let acc := addText acc before
        match r.drop 1 with
        | 37 :: t => basicLoop rec opt sec rawval map n t (acc ++ [.str [37]])
        | 40 :: _ => match basicKey.matchEnd r with
          | none => syntaxError opt sec (cs "bad interpolation variable reference " ++ UnicodeObj.unicodeRepr r)
          | some (g, t) => do
            let var ← run (W.xform (.str ((g.lookup "1").getD [])))
            match getKey map var with
            | none => cfg (missingOptionError W opt sec rawval (.str var))
            | some v => do
              let acc ← (if ← contains W 37 v then rec v acc else return acc ++ [v])
              basicLoop rec opt sec rawval map n t acc
        | _ => syntaxError opt sec (cs "'%' must be followed by '%' or '(', found: " ++ UnicodeObj.unicodeRepr r)
/-- `BasicInterpolation._interpolate_some`, :444-483, with `k` more levels: the depth is `11 - k`. `getRaw s o v` is
`parser.get(s, o, raw=True, fallback=v)`. -/
def basicSome (getRaw : Obj U → Obj U → Obj U → M ω U (Obj U)) (opt sec : Obj U) (map : List (Dict U)) :
    Nat → Obj U → List (Obj U) → M ω U (List (Obj U))
  | 0, rest, _ => do
    let rawval ← getRaw sec opt rest
    cfg (depthError W opt sec rawval)
  | k + 1, rest, acc => do
    let rawval ← getRaw sec opt rest
    match rest with
    | .str s => basicLoop W (basicSome getRaw opt sec map k) opt sec rawval map (s.length + 1) s acc
    | v => notStr W acc v

/-! ### `ExtendedInterpolation` -/

/-- `s.split(':')`. -/
def splitColon (s : PStr) : List PStr := s.splitOn 58
/-- The value and the section and option it is from, :530-546. -/
def pathValue (getRaw2 : Obj U → Obj U → M ω U (Obj U)) (opt sec rawval : Obj U) (map : List (Dict U)) (path : List PStr) (rest : PStr) :
    M ω U (Obj U × Obj U × Obj U) :=
  tryX (match path with
      | [p] => do
        let o ← run (W.xform (.str p))
        match getKey map o with
        | some v => return (v, sec, .str o)
        | none => keyError (.str o)
      | [p, q] => do
        let o ← run (W.xform (.str q))
        let v ← getRaw2 (.str p) (.str o)
        return (v, .str p, .str o)
      | _ => syntaxError opt sec (cs "More than one ':' found: " ++ UnicodeObj.unicodeRepr rest))
    fun e => if isA W "KeyError" e ∨ isA W "NoSectionError" e ∨ isA W "NoOptionError" e then
        some (cfg (missingOptionError W opt sec rawval (.str (List.intercalate [58] path))))
      else none
/-- The loop of `_interpolate_some`, :510-559. `rec` is the call for a value with its section and option and the dict of its section. -/
def extendedLoop (rec : Obj U → Obj U → List (Dict U) → Obj U → List (Obj U) → M ω U (List (Obj U)))
    (getRaw2 : Obj U → Obj U → M ω U (Obj U)) (itemsRaw : Obj U → M ω U (Dict U)) (opt sec rawval : Obj U) (map : List (Dict U)) :
    Nat → PStr → List (Obj U) → M ω U (List (Obj U))
  | 0, _, _ => fuel
  | n + 1, rest, acc =>
    if rest = [] then return acc
    else match cutAt 36 rest with
      | (before, []) => return acc ++ [.str before]
      | (before, r) => do
        let acc := addText acc before
        match r.drop 1 with
        | 36 :: t => extendedLoop rec getRaw2 itemsRaw opt sec rawval map n t (acc ++ [.str [36]])
        | 123 :: _ => match extendedKey.matchEnd r with
          | none => syntaxError opt sec (cs "bad interpolation variable reference " ++ UnicodeObj.unicodeRepr r)
          | some (g, t) => do
            let (v, sect, o) ← pathValue W getRaw2 opt sec rawval map (splitColon ((g.lookup "1").getD [])) t
            if v = .none then extendedLoop rec getRaw2 itemsRaw opt sec rawval map n t acc
            else do
              let acc ← (if ← contains W 36 v then do
                  let d ← itemsRaw sect
                  rec o sect [d] v acc
                else return acc ++ [v])
              extendedLoop rec getRaw2 itemsRaw opt sec rawval map n t acc
        | _ => syntaxError opt sec (cs "'$' must be followed by '$' or '{', found: " ++ UnicodeObj.unicodeRepr r)
/-- `ExtendedInterpolation._interpolate_some`, :505-559. `getRaw2 s o` is `parser.get(s, o, raw=True)`, `itemsRaw s` is
`dict(parser.items(s, raw=True))`. -/
def extendedSome (getRaw : Obj U → Obj U → Obj U → M ω U (Obj U)) (getRaw2 : Obj U → Obj U → M ω U (Obj U)) (itemsRaw : Obj U → M ω U (Dict U)) :
    Nat → Obj U → Obj U → List (Dict U) → Obj U → List (Obj U) → M ω U (List (Obj U))
  | 0, opt, sec, _, rest, _ => do
    let rawval ← getRaw sec opt rest
    cfg (depthError W opt sec rawval)
  | k + 1, opt, sec, map, rest, acc => do
    let rawval ← getRaw sec opt rest
    match rest with
    | .str s => extendedLoop W (extendedSome getRaw getRaw2 itemsRaw k) getRaw2 itemsRaw opt sec rawval map (s.length + 1) s acc
    | v => notStr W acc v

/-! ### The methods -/

/-- `BasicInterpolation.before_get`, :431-434, and `ExtendedInterpolation.before_get`, :492-495. -/
def basicGet (getRaw : Obj U → Obj U → Obj U → M ω U (Obj U)) (sec opt v : Obj U) (map : List (Dict U)) : M ω U (Obj U) := do
  let l ← basicSome W getRaw opt sec map maxDepth v []
  let s ← joinAll W 0 l
  return .str s
def extendedGet (getRaw : Obj U → Obj U → Obj U → M ω U (Obj U)) (getRaw2 : Obj U → Obj U → M ω U (Obj U)) (itemsRaw : Obj U → M ω U (Dict U))
    (sec opt v : Obj U) (map : List (Dict U)) : M ω U (Obj U) := do
  let l ← extendedSome W getRaw getRaw2 itemsRaw maxDepth opt sec map v []
  let s ← joinAll W 0 l
  return .str s
/-- `s.replace(cc, '')` for a character `c`. -/
def dropPairs (c : Nat) : PStr → PStr
  | a :: b :: s => if a = c ∧ b = c then dropPairs c s else a :: dropPairs c (b :: s)
  | s => s
/-- `BasicInterpolation.before_set`, :436-442, and `ExtendedInterpolation.before_set`, :497-503, for a str. -/
def checkSyntax (c : Nat) (key : Rx) (v : PStr) : M ω U (Obj U) :=
  let tmp := key.sub (dropPairs c v)
  if c ∈ tmp then
    fail "ValueError" (ofStr (cs "invalid interpolation syntax in " ++ UnicodeObj.unicodeRepr v ++ cs " at position " ++ intText (cutAt c tmp).1.length))
  else return .str v
def basicSet : Obj U → M ω U (Obj U)
  | .str v => checkSyntax 37 basicKey v
  | v => noAttr W v "replace"
def extendedSet : Obj U → M ω U (Obj U)
  | .str v => checkSyntax 36 extendedKey v
  | v => noAttr W v "replace"
/-- `self._interpolation.before_get(self, section, option, value, defaults)`. -/
def beforeGet (getRaw : Obj U → Obj U → Obj U → M ω U (Obj U)) (getRaw2 : Obj U → Obj U → M ω U (Obj U)) (itemsRaw : Obj U → M ω U (Dict U))
    (sec opt v : Obj U) (map : List (Dict U)) : M ω U (Obj U) := do
  match (← peek).interp with
  | .plain => return v
  | .basic => basicGet W getRaw sec opt v map
  | .extended => extendedGet W getRaw getRaw2 itemsRaw sec opt v map
  | .user => run (W.beforeGet sec opt v map)
/-- `self._interpolation.before_set(self, section, option, value)`. -/
def beforeSet (sec opt v : Obj U) : M ω U (Obj U) := do
  match (← peek).interp with
  | .plain => return v
  | .basic => basicSet W v
  | .extended => extendedSet W v
  | .user => run (W.beforeSet sec opt v)
/-- `self._interpolation.before_write(self, section, option, value)`: :410-411 for the classes of the module. -/
def beforeWrite (sec opt v : Obj U) : M ω U (Obj U) := do
  match (← peek).interp with
  | .user => run (W.beforeWrite sec opt v)
  | _ => return v
end
end PyLean.CoreLibs.ConfigMod

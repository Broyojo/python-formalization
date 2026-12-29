import PyLean.TextLibs.Dt.Parse
import PyLean.StrSearch.Model

/-! Lib/doctest.py: DocTestFinder (:839-1198). `o.n` and `getattr(o, n, d)` are the call getattr with two or three arguments; the functions of inspect, isinstance for a class that is not str, id, type and the methods of self are calls too. -/

namespace PyLean.TextLibs.Pdb.Out.Dt

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

def cls (n : String) : V := .meth (cs n)
def readA (o : V) (n : String) : M V := call "getattr" [o, st n]
/-- `f(..) or g(..) or ...` as a condition: the calls are made up to the first true answer. -/
def anyM : List (String × List V) → M Bool
  | [] => return false
  | c :: l => do if (← call c.1 c.2).truth = true then return true else anyM l
/-- `for a, b in items:` -/
def eachM (body : V → V → M V) : List V → M V
  | [] => return .none
  | x :: l => do
    let (a, b) ← pair x
    let _ ← body a b
    eachM body l

/-- `__init__` (:848-868); the parser that is there when none is given was made once, with the function. -/
def finderInit (verbose parser recurse excludeEmpty : V) : M V := do
  puts [(cs "self._parser", parser), (cs "self._verbose", verbose), (cs "self._recurse", recurse), (cs "self._exclude_empty", excludeEmpty)]
  return .none
def finderInitA (verbose parser recurse excludeEmpty : Option V) : M V := finderInit (dflt verbose (.bool false)) (dflt parser (cls "parser")) (dflt recurse (.bool true)) (dflt excludeEmpty (.bool true))

/-! ### find (:870-970) -/
/-- :924-948 -/
def sourceLines (obj module : V) : M V := do
  let file ← tryX (do return some (← call "inspect.getsourcefile" [obj])) ["TypeError", "OSError"] fun _ => return none
  match file with
  | none => return .none
  | some file => do
    let file ← (if file.truth = true then return file else do
      let file ← call "inspect.getfile" [obj]
      let t ← text file
      match t with
      | [] => raise (builtinX "IndexError" ["LookupError"] (cs "string index out of range"))
      | c :: _ => if c :: t.drop (t.length - 2) = cs "<]>" then return file else return .none)
    if file = .none then return .none else
    let lines ← (if module ≠ .none then do call "linecache.getlines" [file, ← readA module "__dict__"] else call "linecache.getlines" [file])
    if lines.truth = true then return lines else return .none
/-- :950-960; two dicts with text keys are put together here, and for another object update, in and the assignment are calls. -/
def globsOf (module globs extraglobs : V) : M V := do
  let g ← (if globs = .none then (if module = .none then return .dict .nil else do call "copy" [← readA module "__dict__"]) else call "copy" [globs])
  match namesOf g, (if extraglobs = .none then some [] else namesOf extraglobs) with
  | some a, some b =>
    let d := (a ++ b).foldl (fun d x => setOption d x.1 x.2) []
    return dictV (if cs "__name__" ∈ d.map (·.1) then d else d ++ [(cs "__name__", st "__main__")])
  | _, _ => do
    if extraglobs ≠ .none then let _ ← call "update" [g, extraglobs]
    if (← call "in" [st "__name__", g]).truth = true then return g
    let _ ← call "setitem" [g, st "__name__", st "__main__"]
    return g
/-- The list tests is the attribute "tests" of the state, which the call of _find may change; sort is a call that may change it too. -/
def finderFind (obj name module globs extraglobs : V) : M V := do
  let name ← (if name = .none then do
    let name ← call "getattr" [obj, st "__name__", .none]
    if name = .none then
      let t ← reprM (← call "type" [obj])
      raise (valueX (cs "DocTestFinder.find: name must be given when obj.__name__ doesn't exist: " ++ t))
    else return name
    else return name)
  let module ← (if module = .bool false then return .none else if module = .none then call "inspect.getmodule" [obj] else return module)
  let lines ← sourceLines obj module
  let globs ← globsOf module globs extraglobs
  set "tests" .nil
  let _ ← call "self._find" [cls "tests", obj, name, module, lines, globs, .dict .nil]
  let _ ← call "sort" [cls "tests"]
  getA (cs "tests") "DocTestFinder"
def finderFindA (obj : V) (name module globs extraglobs : Option V) : M V := finderFind obj (dflt name .none) (dflt module .none) (dflt globs .none) (dflt extraglobs .none)

/-! ### _from_module, _is_routine (:972-1010) -/
def sameName (module o : V) : M V := do eqM (← readA module "__name__") (← readA o "__module__")
def fromModule (module object : V) : M V := do
  if module = .none then return .bool true else
  if (← call "inspect.getmodule" [object]) ≠ .none then return .bool (decide (module = (← call "inspect.getmodule" [object]))) else
  if (← call "inspect.isfunction" [object]).truth = true then return .bool (decide ((← readA module "__dict__") = (← readA object "__globals__"))) else
  if (← anyM [("inspect.ismethoddescriptor", [object]), ("inspect.ismethodwrapper", [object])]) = true then
    if (← call "hasattr" [object, st "__objclass__"]).truth = true then
      let m ← readA (← readA object "__objclass__") "__module__"
      eqM (← readA module "__name__") m
    else if (← call "hasattr" [object, st "__module__"]).truth = true then
      let m ← readA object "__module__"
      eqM (← readA module "__name__") m
    else return .bool true
  else
  if (← call "inspect.isclass" [object]).truth = true then sameName module object else
  if (← call "hasattr" [object, st "__module__"]).truth = true then sameName module object else
  if (← call "isinstance" [object, cls "property"]).truth = true then return .bool true else
  raise (valueX (cs "object must be a class or function"))
def isRoutine (obj : V) : M V := do
  let r ← tryX (call "inspect.unwrap" [obj]) ["ValueError"] fun _ => return obj
  call "inspect.isroutine" [r]

/-! ### _find (:1012-1071) -/
def dotted3 (name : V) (mid : String) (valname : V) : M V := do return .str ((← strM name) ++ cs mid ++ (← strM valname))
def goOn (val valname module lines globs : V) : M V := call "self._find" [cls "tests", val, valname, module, lines, globs, cls "seen"]
/-- `inspect.x(obj) and self._recurse` -/
def nested (kind : String) (obj : V) : M Bool := do if (← call kind [obj]).truth = true then return (← getA (cs "self._recurse") "DocTestFinder").truth else return false
/-- The three bodies of the loops of _find; they are asked for a key and a value of a dict. -/
def moduleMember (name module lines globs valname val : V) : M V := do
  let valname ← dotted3 name "." valname
  if (← anyM [("self._is_routine", [val]), ("inspect.isclass", [val])]) = true then
    if (← call "self._from_module" [module, val]).truth = true then goOn val valname module lines globs else return .none
  else return .none
def testMember (name module lines globs valname val : V) : M V := do
  if isStr valname = false then raise (valueX (cs "DocTestFinder.find: __test__ keys must be strings: " ++ (← reprM (← call "type" [valname])))) else
  if (← anyM [("inspect.isroutine", [val]), ("inspect.isclass", [val]), ("inspect.ismodule", [val])]) = false ∧ isStr val = false then
    raise (valueX (cs "DocTestFinder.find: __test__ values must be strings, functions, methods, classes, or modules: " ++ (← reprM (← call "type" [val]))))
  else goOn val (← dotted3 name ".__test__." valname) module lines globs
def classMember (name module lines globs valname val : V) : M V := do
  let val ← (if (← call "isinstance" [val, V.list [cls "staticmethod", cls "classmethod"]]).truth = true then readA val "__func__" else return val)
  if (← anyM [("inspect.isroutine", [val]), ("inspect.isclass", [val]), ("isinstance", [val, cls "property"])]) = true then
    if (← call "self._from_module" [module, val]).truth = true then goOn val (← dotted3 name "." valname) module lines globs else return .none
  else return .none
/-- :1058-1071 -/
def classPart (obj name module lines globs : V) : M V := do
  if (← nested "inspect.isclass" obj) = true then
    let l ← listM (← call "items" [← readA obj "__dict__"])
    eachM (classMember name module lines globs) l
  else return .none
/-- :1041-1056 -/
def testPart (obj name module lines globs : V) : M V := do
  if (← nested "inspect.ismodule" obj) = true then
    let l ← listM (← call "items" [← call "getattr" [obj, st "__test__", .dict .nil]])
    let _ ← eachM (testMember name module lines globs) l
    classPart obj name module lines globs
  else classPart obj name module lines globs
/-- :1030-1039 -/
def modulePart (obj name module lines globs : V) : M V := do
  if (← nested "inspect.ismodule" obj) = true then
    let l ← listM (← call "items" [← readA obj "__dict__"])
    let _ ← eachM (moduleMember name module lines globs) l
    testPart obj name module lines globs
  else testPart obj name module lines globs
/-- :1020-1028 -/
def ownPart (obj name module lines globs : V) : M V := do
  let i ← call "id" [obj]
  let seen ← listM (← getA (cs "seen") "DocTestFinder")
  if i ∈ seen then return .none else
  let i ← call "id" [obj]
  let seen ← listM (← getA (cs "seen") "DocTestFinder")
  set "seen" (V.list (if i ∈ seen then seen else seen ++ [i]))
  let test ← call "self._get_test" [obj, name, module, globs, lines]
  if test ≠ .none then
    let tests ← listM (← getA (cs "tests") "DocTestFinder")
    set "tests" (V.list (tests ++ [test]))
    modulePart obj name module lines globs
  else modulePart obj name module lines globs
/-- The lists tests and seen (the keys of the dict) are attributes of the state. -/
def finderStep (obj name module lines globs : V) : M V := do
  if (← getA (cs "self._verbose") "DocTestFinder").truth = true then
    let _ ← call "print" [.str (cs "Finding tests in " ++ (← strM name))]
    ownPart obj name module lines globs
  else ownPart obj name module lines globs

/-! ### _get_test (:1073-1109) -/
def docOf (obj : V) : M T := match obj with
  | .str t => return t
  | obj => tryX (do
      if (← readA obj "__doc__") = .none then return [] else strM (← readA obj "__doc__")) ["TypeError", "AttributeError"] fun _ => return []
def getTest (obj name module globs lines : V) : M V := do
  let doc ← docOf obj
  let lineno ← call "self._find_lineno" [obj, lines]
  if (← getA (cs "self._exclude_empty") "DocTestFinder").truth = true ∧ doc = [] then return .none else
  let filename ← (if module = .none then return V.none else do
    let f ← call "getattr" [module, st "__file__", .none]
    let t ← text (← (if f.truth = true then return f else readA module "__name__"))
    return .str (if cs ".pyc" <:+ t then t.dropLast else t))
  call "get_doctest" [← getA (cs "self._parser") "DocTestFinder", .str doc, globs, name, filename, lineno]

/-! ### _find_lineno (:1111-1198) -/
def wordC (c : Nat) : Bool := UnicodeObj.isAlnum c || c == 95
/-- `\b` between two places -/
def edge (a b : Option Nat) : Bool := (a.map wordC).getD false != (b.map wordC).getD false
/-- `\s*NAME\b`; before is the character in front. -/
def nameAt (name : T) (before : Option Nat) : T → Bool
  | [] => name == [] && edge before none
  | c :: r => (name.isPrefixOf (c :: r) && edge ((name.getLast?).or before) ((c :: r).drop name.length).head?) || (UnicodeObj.isSpace c && nameAt name (some c) r)
/-- `^\s*class\s*NAME\b` -/
def classLine (name line : T) : Bool :=
  let r := line.dropWhile UnicodeObj.isSpace
  (cs "class").isPrefixOf r && nameAt name (some 115) (r.drop 5)
/-- `\s*\w*("|')` -/
def quoteHere (t : T) : Bool := match (t.dropWhile UnicodeObj.isSpace).dropWhile wordC with | c :: _ => c == 34 || c == 39 | [] => false
def afterColon : T → Bool
  | [] => false
  | c :: r => if c = 10 then false else (c == 58 && quoteHere r) || afterColon r
/-- `(^|.*:)\s*\w*("|')` -/
def quoteLine (t : T) : Bool := quoteHere t || afterColon t
/-- `l[i]` -/
def item (l : List T) (i : Int) : Option T := if 0 ≤ i then l[i.toNat]? else if 0 ≤ i + l.length then l[(i + l.length).toNat]? else none
/-- `for lineno in range(i, len(l)): if pat.match(l[lineno]): return lineno`; n is the length of the range. -/
def quoteFrom (l : List T) : Nat → Int → M (Option Int)
  | 0, _ => return none
  | n + 1, i => match item l i with
    | none => raise (builtinX "IndexError" ["LookupError"] (cs (if i < -2 ^ 63 then "cannot fit 'int' into an index-sized integer" else "list index out of range")))
    | some t => if quoteLine t = true then return some i else quoteFrom l n (i + 1)
def isBlankLine (t : T) : Bool := t.all UnicodeObj.isSpace
/-- The first line behind the first that is not white space only (:1177-1182) -/
def startOf (lines : List T) : Option Nat := (List.range lines.length).find? fun i => decide (1 ≤ i) && !isBlankLine (lines[i]?.getD [])
/-- The lines from n on, but for the last, stand in l from k on (:1185-1194). -/
def standsAt (l lines : List T) (n k : Nat) : Bool := l[k]? == lines[n]? && (List.range lines.length).all fun i => !(decide (n < i) && decide (i + 1 < lines.length)) || l[k + (i - n)]? == lines[i]?
/-- :1175-1195 -/
def textLine (t : T) (l : List T) : Option Int :=
  let lines := StrSearch.strSplitlines t true
  match startOf lines with
  | none => none
  | some n => ((List.range l.length).find? (standsAt l lines n)).map fun (k : Nat) => (k : Int) - (n : Int)
def follow (kind : String) (args : List V) (n : String) (obj : V) : M V := do if (← call kind (obj :: args)).truth = true then readA obj n else return obj
def textPart (obj : V) (lines : Option (List T)) : V := match obj, lines with
  | .str t, some l => (match textLine t l with | some k => .int k | none => .none)
  | _, _ => .none
/-- :1163-1198 -/
def lastPart (obj : V) (lines : Option (List T)) : Option Int → M V
  | none => return textPart obj lines
  | some n => match lines with
    | none => return .int (n + 1)
    | some l => do match ← quoteFrom l (l.length - n).toNat n with
      | some k => return .int k
      | none => return textPart obj lines
/-- :1153-1156 -/
def framePart (obj : V) (lines : Option (List T)) (lineno : Option Int) : M V := do
  let obj ← follow "inspect.istraceback" [] "tb_frame" obj
  let obj ← follow "inspect.isframe" [] "f_code" obj
  if (← call "inspect.iscode" [obj]).truth = true then do
    let n ← number (← readA obj "co_firstlineno")
    lastPart obj lines (some (n - 1))
  else lastPart obj lines lineno
/-- :1138-1152 -/
def codePart (obj : V) (lines : Option (List T)) (lineno : Option Int) : M V := do
  let obj ← follow "inspect.ismethod" [] "__func__" obj
  let obj ← follow "isinstance" [cls "property"] "fget" obj
  let obj ← follow "isinstance" [cls "cached_property"] "func" obj
  if (← call "inspect.isroutine" [obj]).truth = true then
    if (← call "getattr" [obj, st "__doc__", .none]).truth = true then do
      let obj ← call "inspect.unwrap" [obj]
      match ← tryX (do let c ← readA obj "__code__"; return some c) ["AttributeError"] fun _ => return none with
      | some c => framePart c lines lineno
      | none => return .none
    else framePart obj lines lineno
  else framePart obj lines lineno
/-- lines is source_lines: None, or a list of texts. -/
def findLineno (obj : V) (lines : Option (List T)) : M V := do
  let doc ← call "getattr" [obj, st "__doc__", .none]
  let m ← call "inspect.ismodule" [obj]
  let lineno : Option Int := if m.truth = true ∧ doc ≠ .none then some 0 else none
  if (← call "inspect.isclass" [obj]).truth = true ∧ doc ≠ .none then match lines with
    | none => return .none
    | some l => do
      let name ← text (← call "getattr" [obj, st "__name__", st "-"])
      codePart obj (some l) (match l.findIdx? (classLine name) with | some i => some (i : Int) | none => lineno)
  else codePart obj lines lineno
end PyLean.TextLibs.Pdb.Out.Dt

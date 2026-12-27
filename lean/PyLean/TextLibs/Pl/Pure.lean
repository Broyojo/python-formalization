import PyLean.TextLibs.Pl.Base

/-! Lib/pathlib/__init__.py:52-588, `_PathParents` and `PurePath`: the bodies -/

namespace PyLean.TextLibs.Pl

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (raise tryX cs)

section
variable {U O : Type} (W : World U O)

/-- Lib/pathlib/__init__.py:57-61 -/
def parentsInit : O × O → M U O Unit := fun (self, path) => do
  W.setattr "_path" self path
  W.setattr "_drv" self (← W.attr "drive" path)
  W.setattr "_root" self (← W.attr "root" path)
  W.setattr "_tail" self (← W.attr "_tail" path)
/-- Lib/pathlib/__init__.py:63-64 -/
def parentsLen : O → M U O Int := fun self => do W.num "len(_)" [← W.attr "_tail" self]
/-- Lib/pathlib/__init__.py:66-75 -/
def parentsItem : O × O → M U O O := fun (self, idx) => do
  if (← W.test "isinstance(_, slice)" [idx]) = true then
    let n ← W.num "len(_)" [self]
    let r ← W.triple (← W.call "_.indices(_)" [idx, W.int n])
    let l ← eachX (fun l i => do return l ++ [← W.call "_[_]" [self, i]]) (← W.items (← W.call "range(_, _, _)" [r.1, r.2.1, r.2.2])) []
    return W.tup l
  else
    let high ← W.test "_ >= _" [idx, W.int (← W.num "len(_)" [self])]
    let out ← if high = true then pure true else W.test "_ < _" [idx, W.int (-(← W.num "len(_)" [self]))]
    if out = true then raise (W.exc "IndexError" [idx]) else
      let idx ← if (← W.test "_ < _" [idx, W.int 0]) = true then W.call "_ += _" [idx, W.int (← W.num "len(_)" [self])] else pure idx
      let path ← W.attr "_path" self
      let drv ← W.attr "_drv" self
      let root ← W.attr "_root" self
      let tail ← W.attr "_tail" self
      let i ← W.call "_ - _" [← W.call "-_" [idx], W.int 1]
      W.call "_._from_parsed_parts(_, _, _)" [path, drv, root, ← W.call "_[:_]" [tail, i]]
/-- Lib/pathlib/__init__.py:77-78 -/
def parentsRepr : O → M U O O := fun self => do
  let n ← W.text (← W.attr "__name__" (← W.call "type(_)" [← W.attr "_path" self]))
  return W.str (cs "<" ++ n ++ cs ".parents>")

/-- Lib/pathlib/__init__.py:128-136 -/
def pureNew : O → M U O O := fun cls => do
  if W.same cls (W.glob "PurePath") = true then
    if (← W.test "os.name == 'nt'" []) = true then W.call "object.__new__(_)" [W.glob "PureWindowsPath"] else W.call "object.__new__(_)" [W.glob "PurePosixPath"]
  else W.call "object.__new__(_)" [cls]
/-- Lib/pathlib/__init__.py:141-157 -/
def initArg (self : O) (paths : List O) (arg : O) : M U O (List O) := do
  if (← W.test "isinstance(_, PurePath)" [arg]) = true then
    let p ← W.attr "parser" arg
    if W.same p (← W.attr "parser" self) = false then return paths ++ [← W.call "_.as_posix()" [arg]]
    else return paths ++ (← W.items (← W.attr "_raw_paths" arg))
  else
    let path ← tryX (W.call "os.fspath(_)" [arg]) (on W "TypeError" fun _ => return arg)
    if (← W.test "isinstance(_, str)" [path]) = false then
      let n ← W.repr (← W.attr "__name__" (← W.call "type(_)" [path]))
      fail W "TypeError" (cs "argument should be a str or an os.PathLike object where __fspath__ returns a str, not " ++ n)
    else return paths ++ [path]
/-- Lib/pathlib/__init__.py:138-158 -/
def pureInit : O × List O → M U O Unit := fun (self, args) => do
  let paths ← eachX (initArg W self) args []
  W.setattr "_raw_paths" self (W.lst paths)
/-- Lib/pathlib/__init__.py:160-165 -/
def withSegments : O × List O → M U O O := fun (self, segs) => do W.callKw (← W.call "type(_)" [self]) segs []
/-- Lib/pathlib/__init__.py:167-173 -/
def joinpath : O × List O → M U O O := fun (self, segs) => W.call "_.with_segments(*_)" (self :: self :: segs)
/-- Lib/pathlib/__init__.py:175-179 -/
def truediv : O × O → M U O O := fun (self, key) => tryX (W.call "_.with_segments(_, _)" [self, self, key]) (on W "TypeError" fun _ => return W.glob "NotImplemented")
/-- Lib/pathlib/__init__.py:181-185 -/
def rtruediv : O × O → M U O O := fun (self, key) => tryX (W.call "_.with_segments(_, _)" [self, key, self]) (on W "TypeError" fun _ => return W.glob "NotImplemented")
/-- Lib/pathlib/__init__.py:187-188 -/
def reduce : O → M U O O := fun self => do
  let c ← W.attr "__class__" self
  return W.tup [c, W.tup (← W.items (← W.attr "_raw_paths" self))]
/-- Lib/pathlib/__init__.py:190-191 -/
def pureRepr : O → M U O O := fun self => do
  let n ← W.attr "__name__" (← W.attr "__class__" self)
  let p ← W.call "_.as_posix()" [self]
  let n ← W.text n
  let p ← W.repr p
  return W.str (n ++ cs "(" ++ p ++ cs ")")
/-- Lib/pathlib/__init__.py:193-196 -/
def pureBytes : O → M U O O := fun self => W.call "os.fsencode(_)" [self]
/-- `try: return self.name; except AttributeError: self.name = make(); return self.name` -/
def cached (name : String) (make : M U O O) (self : O) : M U O O := tryX (W.attr name self) (on W "AttributeError" fun _ => do
  W.setattr name self (← make)
  W.attr name self)
/-- Lib/pathlib/__init__.py:199-208 -/
def strNormcase : O → M U O O := fun self => cached W "_str_normcase_cached" (do
  if W.same (← W.attr "parser" self) (W.glob "posixpath") = true then W.call "str(_)" [self] else W.call "_.lower()" [← W.call "str(_)" [self]]) self
/-- Lib/pathlib/__init__.py:210-215 -/
def pureHash : O → M U O O := fun self => cached W "_hash" (do W.call "hash(_)" [← W.attr "_str_normcase" self]) self
/-- Lib/pathlib/__init__.py:217-220 -/
def pureEq : O × O → M U O O := fun (self, other) => do
  if (← W.test "isinstance(_, PurePath)" [other]) = false then return W.glob "NotImplemented" else
  let a ← W.attr "_str_normcase" self
  let r ← W.call "_ == _" [a, ← W.attr "_str_normcase" other]
  if (← W.truth r) = false then return r else
  let p ← W.attr "parser" self
  return W.bool (W.same p (← W.attr "parser" other))
/-- Lib/pathlib/__init__.py:223-229 -/
def partsNormcase : O → M U O O := fun self => cached W "_parts_normcase_cached" (do
  let t ← W.attr "_str_normcase" self
  W.call "_.split(_)" [t, ← W.attr "sep" (← W.attr "parser" self)]) self
/-- Lib/pathlib/__init__.py:231-234, 236-239, 241-244, 246-249 -/
def order (cmp : String) : O × O → M U O O := fun (self, other) => do
  if (← W.test "isinstance(_, PurePath)" [other]) = false then return W.glob "NotImplemented" else
  let p ← W.attr "parser" self
  if W.same p (← W.attr "parser" other) = false then return W.glob "NotImplemented" else
  let a ← W.attr "_parts_normcase" self
  W.call cmp [a, ← W.attr "_parts_normcase" other]
/-- Lib/pathlib/__init__.py:251-259 -/
def pureStr : O → M U O O := fun self => cached W "_str" (do
  let d ← W.attr "drive" self
  let r ← W.attr "root" self
  let t ← W.call "_._format_parsed_parts(_, _, _)" [self, d, r, ← W.attr "_tail" self]
  if (← W.truth t) = true then return t else return W.s ".") self
/-- Lib/pathlib/__init__.py:265-270 -/
def formatParts : O × O × O × O → M U O O := fun (cls, drv, root, tail) => do
  let abs ← if (← W.truth drv) = true then pure true else W.truth root
  if abs = true then
    let a ← W.call "_ + _" [drv, root]
    W.call "_ + _" [a, ← W.call "_.join(_)" [← W.attr "sep" (← W.attr "parser" cls), tail]]
  else
    let drive ← if (← W.truth tail) = true then do
        let p ← W.attr "parser" cls
        W.truth (← W.call "_[_]" [← W.call "_.splitdrive(_)" [p, ← W.call "_[_]" [tail, W.int 0]], W.int 0])
      else pure false
    let tail ← if drive = true then W.call "_ + _" [W.lst [W.s "."], tail] else pure tail
    W.call "_.join(_)" [← W.attr "sep" (← W.attr "parser" cls), tail]
/-- Lib/pathlib/__init__.py:272-277 -/
def fromParts : O × O × O × O → M U O O := fun (self, drv, root, tail) => do
  let path ← W.call "_._from_parsed_string(_)" [self, ← W.call "_._format_parsed_parts(_, _, _)" [self, drv, root, tail]]
  W.setattr "_drv" path drv
  W.setattr "_root" path root
  W.setattr "_tail_cached" path tail
  return path
/-- Lib/pathlib/__init__.py:279-282 -/
def fromString : O × O → M U O O := fun (self, t) => do
  let path ← W.call "_.with_segments(_)" [self, t]
  W.setattr "_str" path (if (← W.truth t) = true then t else W.s ".")
  return path
/-- `[x for x in rel.split(sep) if x and x != '.']` -/
def segments (rel sep : O) : M U O (List O) := do
  eachX (fun l x => do
    let keep ← if (← W.truth x) = true then W.test "_ != _" [x, W.s "."] else pure false
    return if keep = true then l ++ [x] else l) (← W.items (← W.call "_.split(_)" [rel, sep])) []
/-- Lib/pathlib/__init__.py:293-300 -/
def uncRoot (drv root sep : O) : M U O O := do
  let bare ← if (← W.truth root) = true then pure false else
    if (← asks W "_.startswith(_)" [drv, sep]) = true then pure (!(← asks W "_.endswith(_)" [drv, sep])) else pure false
  if bare = false then return root else
  let parts ← W.call "_.split(_)" [drv, sep]
  let share ← if (← W.num "len(_)" [parts]) = 4 then pure (!(← W.test "_ in _" [← W.call "_[_]" [parts, W.int 2], W.s "?."])) else pure false
  if share = true then return sep else
  if (← W.num "len(_)" [parts]) = 6 then return sep else return root
/-- Lib/pathlib/__init__.py:285-301 -/
def parsePath : O × O → M U O O := fun (cls, path) => do
  if (← W.truth path) = false then return W.tup [W.s "", W.s "", W.lst []] else
  let sep ← W.attr "sep" (← W.attr "parser" cls)
  let altsep ← W.attr "altsep" (← W.attr "parser" cls)
  let path ← if (← W.truth altsep) = true then W.call "_.replace(_, _)" [path, altsep, sep] else pure path
  let r ← W.triple (← W.call "_.splitroot(_)" [← W.attr "parser" cls, path])
  let root ← uncRoot W r.1 r.2.1 sep
  return W.tup [r.1, root, W.lst (← segments W r.2.2 sep)]
/-- Lib/pathlib/__init__.py:304-326 -/
def parsePattern : O × O → M U O O := fun (cls, pattern) => do
  let r ← W.triple (← W.call "_.splitroot(_)" [← W.attr "parser" cls, pattern])
  let abs ← if (← W.truth r.2.1) = true then pure true else W.truth r.1
  if abs = true then fail W "NotImplementedError" (cs "Non-relative patterns are unsupported") else
  let sep ← W.attr "sep" (← W.attr "parser" cls)
  let altsep ← W.attr "altsep" (← W.attr "parser" cls)
  let rel ← if (← W.truth altsep) = true then W.call "_.replace(_, _)" [r.2.2, altsep, sep] else pure r.2.2
  let parts ← segments W rel sep
  if parts.isEmpty = true then fail W "ValueError" (cs "Unacceptable pattern: " ++ (← W.repr (← W.call "str(_)" [pattern]))) else
  if (← asks W "_.endswith(_)" [rel, sep]) = true then return W.lst (parts ++ [W.s ""]) else return W.lst parts
/-- Lib/pathlib/__init__.py:328-331 -/
def asPosix : O → M U O O := fun self => do
  let t ← W.call "str(_)" [self]
  W.call "_.replace(_, _)" [t, ← W.attr "sep" (← W.attr "parser" self), W.s "/"]
/-- Lib/pathlib/__init__.py:334-342 -/
def rawPath : O → M U O O := fun self => do
  let paths ← W.attr "_raw_paths" self
  if (← W.num "len(_)" [paths]) = 1 then W.call "_[_]" [paths, W.int 0] else
  if (← W.truth paths) = true then
    let p ← W.attr "parser" self
    W.call "_.join(*_)" (p :: (← W.items paths))
  else return W.s ""
/-- Lib/pathlib/__init__.py:345-351, 354-360, 363-368 -/
def parsed (name : String) : O → M U O O := fun self => tryX (W.attr name self) (on W "AttributeError" fun _ => do
  let r ← W.triple (← W.call "_._parse_path(_)" [self, ← W.attr "_raw_path" self])
  W.setattr "_drv" self r.1
  W.setattr "_root" self r.2.1
  W.setattr "_tail_cached" self r.2.2
  W.attr name self)
/-- Lib/pathlib/__init__.py:371-373 -/
def anchor : O → M U O O := fun self => do
  let d ← W.attr "drive" self
  W.call "_ + _" [d, ← W.attr "root" self]
/-- Lib/pathlib/__init__.py:376-382 -/
def parts : O → M U O O := fun self => do
  let abs ← if (← W.truth (← W.attr "drive" self)) = true then pure true else W.truth (← W.attr "root" self)
  if abs = true then
    let d ← W.attr "drive" self
    let a ← W.call "_ + _" [d, ← W.attr "root" self]
    return W.tup (a :: (← W.items (← W.attr "_tail" self)))
  else return W.tup (← W.items (← W.attr "_tail" self))
/-- Lib/pathlib/__init__.py:385-392 -/
def parent : O → M U O O := fun self => do
  let drv ← W.attr "drive" self
  let root ← W.attr "root" self
  let tail ← W.attr "_tail" self
  if (← W.truth tail) = false then return self else
  W.call "_._from_parsed_parts(_, _, _)" [self, drv, root, ← W.call "_[:_]" [tail, W.int (-1)]]
/-- Lib/pathlib/__init__.py:395-399 -/
def parents : O → M U O O := fun self => W.call "_PathParents(_)" [self]
/-- Lib/pathlib/__init__.py:402-407 -/
def name : O → M U O O := fun self => do
  let tail ← W.attr "_tail" self
  if (← W.truth tail) = false then return W.s "" else W.call "_[_]" [tail, W.int (-1)]
/-- Lib/pathlib/__init__.py:412, the condition -/
def badName (p name : O) : M U O Bool := do
  if (← W.truth name) = false then return true else
  if (← W.test "_ in _" [← W.attr "sep" p, name]) = true then return true else
  let alt ← if (← W.truth (← W.attr "altsep" p)) = true then do W.test "_ in _" [← W.attr "altsep" p, name] else pure false
  if alt = true then return true else W.test "_ == _" [name, W.s "."]
/-- Lib/pathlib/__init__.py:409-418 -/
def withName : O × O → M U O O := fun (self, name) => do
  if (← badName W (← W.attr "parser" self) name) = true then fail W "ValueError" (cs "Invalid name " ++ (← W.repr name)) else
  let tail ← W.call "_.copy()" [← W.attr "_tail" self]
  if (← W.truth tail) = false then fail W "ValueError" ((← W.repr self) ++ cs " has an empty name") else
  do_ W "_[_] = _" [tail, W.int (-1), name]
  let d ← W.attr "drive" self
  let r ← W.attr "root" self
  W.call "_._from_parsed_parts(_, _, _)" [self, d, r, tail]
/-- Lib/pathlib/__init__.py:420-429 -/
def withStem : O × O → M U O O := fun (self, stem) => do
  let suffix ← W.attr "suffix" self
  if (← W.truth suffix) = false then W.call "_.with_name(_)" [self, stem] else
  if (← W.truth stem) = false then fail W "ValueError" ((← W.repr self) ++ cs " has a non-empty suffix") else
  W.call "_.with_name(_)" [self, ← W.call "_ + _" [stem, suffix]]
/-- Lib/pathlib/__init__.py:431-443 -/
def withSuffix : O × O → M U O O := fun (self, suffix) => do
  let stem ← W.attr "stem" self
  if (← W.truth stem) = false then fail W "ValueError" ((← W.repr self) ++ cs " has an empty name") else
  let bad ← if (← W.truth suffix) = true then pure (!(← asks W "_.startswith(_)" [suffix, W.s "."])) else pure false
  if bad = true then fail W "ValueError" (cs "Invalid suffix " ++ (← W.repr suffix)) else
  W.call "_.with_name(_)" [self, ← W.call "_ + _" [stem, suffix]]
/-- Lib/pathlib/__init__.py:446-455 -/
def stem : O → M U O O := fun self => do
  let name ← W.attr "name" self
  let i ← W.num "_.rfind(_)" [name, W.s "."]
  if i ≠ -1 then
    let stem ← W.call "_[:_]" [name, W.int i]
    if (← asks W "_.lstrip(_)" [stem, W.s "."]) = true then return stem else return name
  else return name
/-- Lib/pathlib/__init__.py:458-468 -/
def suffix : O → M U O O := fun self => do
  let name ← W.call "_.lstrip(_)" [← W.attr "name" self, W.s "."]
  let i ← W.num "_.rfind(_)" [name, W.s "."]
  if i ≠ -1 then W.call "_[_:]" [name, W.int i] else return W.s ""
/-- Lib/pathlib/__init__.py:471-477 -/
def suffixes : O → M U O O := fun self => do
  let l ← W.call "_.split(_)" [← W.call "_.lstrip(_)" [← W.attr "name" self, W.s "."], W.s "."]
  return W.lst (← eachX (fun l e => do return l ++ [← W.call "_ + _" [W.s ".", e]]) (← W.items (← W.call "_[_:]" [l, W.int 1])) [])
/-- `if not hasattr(other, 'with_segments'): other = self.with_segments(other)` -/
def asPath (self other : O) : M U O O := do
  if (← W.test "hasattr(_, 'with_segments')" [other]) = false then W.call "_.with_segments(_)" [self, other] else return other
/-- Lib/pathlib/__init__.py:490-500: the path at which the loop breaks, with the parts so far -/
def commonStep (self other up : O) (it : O) (parts : List O) : M U O (List O ⊕ (O × List O)) := do
  match ← W.next it with
  | none =>
    let a ← W.repr (← W.call "str(_)" [self])
    let b ← W.repr (← W.call "str(_)" [other])
    fail W "ValueError" (a ++ cs " and " ++ b ++ cs " have different anchors")
  | some path =>
    let found ← if (← W.test "_ == _" [path, self]) = true then pure true else do W.test "_ in _" [path, ← W.attr "parents" self]
    if found = true then return .inr (path, parts) else
    if (← W.truth up) = false then
      let a ← W.repr (← W.call "str(_)" [self])
      let b ← W.repr (← W.call "str(_)" [other])
      fail W "ValueError" (a ++ cs " is not in the subpath of " ++ b)
    else if (← W.test "_ == _" [← W.attr "name" path, W.s ".."]) = true then
      fail W "ValueError" (cs "'..' segment in " ++ (← W.repr (← W.call "str(_)" [other])) ++ cs " cannot be walked")
    else return .inl (parts ++ [W.s ".."])
/-- Lib/pathlib/__init__.py:479-502 -/
def relativeTo (n : Nat) : O × O × Option O → M U O O := fun (self, other, up) => do
  let other ← asPath W self other
  let it ← W.call "chain(_, _)" [W.lst [other], ← W.attr "parents" other]
  let r ← whileX W (commonStep W self other (up.getD (W.bool false)) it) n []
  let t ← W.attr "_tail" self
  let m ← W.num "len(_)" [← W.attr "_tail" r.1]
  let l ← W.items (← W.call "_[_:]" [t, W.int m])
  W.call "_._from_parsed_parts(_, _, _)" [self, W.s "", W.s "", W.lst (r.2 ++ l)]
/-- Lib/pathlib/__init__.py:504-509 -/
def isRelativeTo : O × O → M U O O := fun (self, other) => do
  let other ← asPath W self other
  let r ← W.call "_ == _" [other, self]
  if (← W.truth r) = true then return r else return W.bool (← W.test "_ in _" [other, ← W.attr "parents" self])
/-- Lib/pathlib/__init__.py:511-520 -/
def isAbsolute : O → M U O O := fun self => do
  if W.same (← W.attr "parser" self) (W.glob "posixpath") = true then
    let r ← seekX (fun (_ : Unit) p => do if (← asks W "_.startswith(_)" [p, W.s "/"]) = true then return .inr () else return .inl ()) (← W.items (← W.attr "_raw_paths" self)) ()
    return W.bool r.isSome
  else W.call "_.isabs(_)" [← W.attr "parser" self, self]
/-- Lib/pathlib/__init__.py:532, the condition -/
def isLetter (drive : O) : M U O Bool := do
  if (← W.num "len(_)" [drive]) = 2 then W.test "_ == _" [← W.call "_[_]" [drive, W.int 1], W.s ":"] else return false
/-- Lib/pathlib/__init__.py:531-543: the prefix and the path -/
def uriParts (self drive : O) : M U O (O × O) := do
  if (← isLetter W drive) = true then
    let prefix_ ← W.call "_ + _" [W.s "file:///", drive]
    return (prefix_, ← W.call "_[_:]" [← W.call "_.as_posix()" [self], W.int 2])
  else if (← W.truth drive) = true then return (W.s "file:", ← W.call "_.as_posix()" [self])
  else return (W.s "file://", ← W.call "str(_)" [self])
/-- Lib/pathlib/__init__.py:522-545 -/
def pureAsUri : O → M U O O := fun self => do
  do_ W "import warnings" []
  do_ W "warnings._deprecated(_, _, remove=_)" [W.s "pathlib.PurePath.as_uri", W.s "pathlib.PurePath.as_uri() is deprecated and scheduled for removal in Python 3.19. Use pathlib.Path.as_uri().", W.tup [W.int 3, W.int 19]]
  if (← asks W "_.is_absolute()" [self]) = false then fail W "ValueError" (cs "relative path can't be expressed as a file URI") else
  let r ← uriParts W self (← W.attr "drive" self)
  do_ W "from urllib.parse import quote_from_bytes" []
  W.call "_ + _" [r.1, ← W.call "quote_from_bytes(_)" [← W.call "os.fsencode(_)" [r.2]]]
/-- `case_sensitive`, or for None whether the parser is posixpath -/
def caseOf (self c : O) : M U O O := do
  if W.isNone c = true then return W.bool (W.same (← W.attr "parser" self) (W.glob "posixpath")) else return c
/-- `str(p) if p.parts else ''` -/
def textOrEmpty (p : O) : M U O O := do if (← W.truth (← W.attr "parts" p)) = true then W.call "str(_)" [p] else return W.s ""
/-- Lib/pathlib/__init__.py:547-562 -/
def fullMatch : O × O × Option O → M U O O := fun (self, pattern, c) => do
  let pattern ← asPath W self pattern
  let c ← caseOf W self (c.getD W.none)
  let path ← textOrEmpty W self
  let pattern ← textOrEmpty W pattern
  let g ← W.call "_StringGlobber(_, _, recursive=_)" [← W.attr "sep" (← W.attr "parser" self), c, W.bool true]
  let r ← W.call "_(_)" [← W.call "_.compile(_)" [g, pattern], path]
  return W.bool !(W.isNone r)
/-- Lib/pathlib/__init__.py:564-588 -/
def pureMatch : O × O × Option O → M U O O := fun (self, pattern, c) => do
  let pattern ← asPath W self pattern
  let c ← caseOf W self (c.getD W.none)
  let a ← W.items (← W.call "_[::-1]" [← W.attr "parts" self])
  let b ← W.items (← W.call "_[::-1]" [← W.attr "parts" pattern])
  if b.isEmpty = true then fail W "ValueError" (cs "empty pattern") else
  if a.length < b.length then return W.bool false else
  let more ← if a.length > b.length then W.truth (← W.attr "anchor" pattern) else pure false
  if more = true then return W.bool false else
  let g ← W.call "_StringGlobber(_, _)" [← W.attr "sep" (← W.attr "parser" self), c]
  let r ← seekX (fun (_ : Unit) x => do
    let r ← W.call "_(_)" [← W.call "_.compile(_)" [g, x.2], x.1]
    if W.isNone r = true then return .inr () else return .inl ()) (a.zip b) ()
  return W.bool r.isNone
end
end PyLean.TextLibs.Pl

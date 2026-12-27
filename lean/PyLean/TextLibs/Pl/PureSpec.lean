import PyLean.TextLibs.Pl.Pure

/-! What `_PathParents` and `PurePath` of Lib/pathlib/__init__.py:52-588 do: every step in its order, and the outcome. Each statement holds for only one function. -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.TextLibs.Pl

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (raise tryX Tries cs tries_congr)

section
variable {U O : Type} (W : World U O)

/-- The object keeps the path, then its `drive`, `root` and `_tail`, each read and stored before the next. -/
def ParentsInitIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  then! W.setattr "_path" a.1 a.2;
  after d := W.attr "drive" a.2; then! W.setattr "_drv" a.1 d;
  after r := W.attr "root" a.2; then! W.setattr "_root" a.1 r;
  after t := W.attr "_tail" a.2; then! W.setattr "_tail" a.1 t; gives ()
theorem parentsInit_only : Only (fun a s R => ParentsInitIs W a s (Ret R) (Err R)) (parentsInit W) := by same_steps ParentsInitIs parentsInit []
/-- The number of names in the kept `_tail` -/
def ParentsLenIs (a : O) (s : U) (k : Int → U → Prop) (h : O → U → Prop) : Prop := after t := W.attr "_tail" a; Go h (W.num "len(_)" [t]) s k
theorem parentsLen_only : Only (fun a s R => ParentsLenIs W a s (Ret R) (Err R)) (parentsLen W) := by same_steps ParentsLenIs parentsLen []
/-- For a slice the tuple of the items at the indices that `slice.indices` gives for the length. Else IndexError with the index if it is `>= len` or `< -len`; a negative index gets the length added, and the item is the
path of the same drive and root with the first `len - index - 1` names, by the slice `[:-index - 1]` of the tail. -/
def ParentsItemIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, i) := a
  let item (i : O) (s : U) : Prop :=
    after p := W.attr "_path" self; after d := W.attr "_drv" self; after r := W.attr "_root" self; after t := W.attr "_tail" self;
    after m := W.call "-_" [i]; after m := W.call "_ - _" [m, W.int 1]; after t := W.call "_[:_]" [t, m]; Go h (W.call "_._from_parsed_parts(_, _, _)" [p, d, r, t]) s k
  let inside (s : U) : Prop := after b := W.test "_ < _" [i, W.int 0]; if b = true then (after n := W.num "len(_)" [self]; after i := W.call "_ += _" [i, W.int n]; item i s) else item i s
  after b := W.test "isinstance(_, slice)" [i];
  if b = true then
    after n := W.num "len(_)" [self]; after r := W.call "_.indices(_)" [i, W.int n]; after r := W.triple r; after l := W.call "range(_, _, _)" [r.1, r.2.1, r.2.2]; after l := W.items l;
    Each (fun l i s k => after x := W.call "_[_]" [self, i]; gives (l ++ [x])) l [] s fun l s => gives (W.tup l)
  else
    after n := W.num "len(_)" [self]; after high := W.test "_ >= _" [i, W.int n]; if high = true then h (W.exc "IndexError" [i]) s else
    after n := W.num "len(_)" [self]; after low := W.test "_ < _" [i, W.int (-n)]; if low = true then h (W.exc "IndexError" [i]) s else inside s
theorem parentsItem_only : Only (fun a s R => ParentsItemIs W a s (Ret R) (Err R)) (parentsItem W) := by
  same_steps ParentsItemIs parentsItem []; nx; split
  · nx; nx; nx; nx; nx; each []
  · rfl
/-- `<`, the name of the type of the kept path and `.parents>` -/
def ParentsReprIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after p := W.attr "_path" a; after c := W.call "type(_)" [p]; after n := W.attr "__name__" c; after n := W.text n; gives (W.str (cs "<" ++ n ++ cs ".parents>"))
theorem parentsRepr_only : Only (fun a s R => ParentsReprIs W a s (Ret R) (Err R)) (parentsRepr W) := by same_steps ParentsReprIs parentsRepr []

/-- A new object of the class; for PurePath itself of PureWindowsPath where `os.name` is 'nt', else of PurePosixPath. The other arguments are not looked at. -/
def PureNewIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  if W.same a (W.glob "PurePath") = true then after nt := W.test "os.name == 'nt'" []; Go h (W.call "object.__new__(_)" [W.glob (if nt = true then "PureWindowsPath" else "PurePosixPath")]) s k
  else Go h (W.call "object.__new__(_)" [a]) s k
theorem pureNew_only : Only (fun a s R => PureNewIs W a s (Ret R) (Err R)) (pureNew W) := by
  same_steps PureNewIs pureNew []; split
  · nx; split <;> rfl
  · rfl
/-- What one argument adds to the list: a PurePath with the parser of the new path all its raw paths, one with another parser its `as_posix()`; else the value of `os.fspath`, or the argument itself where that raises
TypeError, if it is a str, and TypeError with the name of its type if not. -/
def InitArgIs (self : O) (l : List O) (x : O) (s : U) (k : List O → U → Prop) (h : O → U → Prop) : Prop :=
  let plain (p : O) (s : U) : Prop := after b := W.test "isinstance(_, str)" [p]; if b = false then
      after c := W.call "type(_)" [p]; after n := W.attr "__name__" c; after n := W.repr n; raises "TypeError" (cs "argument should be a str or an os.PathLike object where __fspath__ returns a str, not " ++ n)
    else gives (l ++ [p])
  after b := W.test "isinstance(_, PurePath)" [x];
  if b = true then
    after p := W.attr "parser" x; after q := W.attr "parser" self;
    if W.same p q = false then after t := W.call "_.as_posix()" [x]; gives (l ++ [t]) else after r := W.attr "_raw_paths" x; after r := W.items r; gives (l ++ r)
  else after p := W.call "os.fspath(_)" [x] except "TypeError" as _e => plain x s; plain p s
theorem initArg_is {self : O} {l : List O} {x : O} {s : U} {k : List O → U → Prop} {h : O → U → Prop} : InitArgIs W self l x s k h ↔ Tries (initArg W self l x s) k h := by
  unfold InitArgIs initArg; push []
/-- `_raw_paths` is set to the list of what the arguments give, in their order. -/
def PureInitIs (a : O × List O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  Each (fun l x s k => InitArgIs W a.1 l x s k h) a.2 [] s fun l s => Go h (W.setattr "_raw_paths" a.1 (W.lst l)) s k
theorem pureInit_only : Only (fun a s R => PureInitIs W a s (Ret R) (Err R)) (pureInit W) := by
  same_steps PureInitIs pureInit []; apply each_iff; intro _ _ _ _; exact initArg_is W
/-- The type of the path, called with the segments -/
def WithSegmentsIs (a : O × List O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := after c := W.call "type(_)" [a.1]; Go h (W.callKw c a.2 []) s k
theorem withSegments_only : Only (fun a s R => WithSegmentsIs W a s (Ret R) (Err R)) (withSegments W) := by same_steps WithSegmentsIs withSegments []
/-- `with_segments` of the path with the path itself first and then the segments -/
def JoinpathIs (a : O × List O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := Go h (W.call "_.with_segments(*_)" (a.1 :: a.1 :: a.2)) s k
theorem joinpath_only : Only (fun a s R => JoinpathIs W a s (Ret R) (Err R)) (joinpath W) := by same_steps JoinpathIs joinpath []
/-- `with_segments` of the path with these two; a TypeError of it is NotImplemented, any other exception goes on. -/
def DivIs (self a b : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := Go (Exc W "TypeError" (fun _ s => k (W.glob "NotImplemented") s) h) (W.call "_.with_segments(_, _)" [self, a, b]) s k
theorem truediv_only : Only (fun a s R => DivIs W a.1 a.1 a.2 s (Ret R) (Err R)) (truediv W) := by same_steps DivIs truediv []
theorem rtruediv_only : Only (fun a s R => DivIs W a.1 a.2 a.1 s (Ret R) (Err R)) (rtruediv W) := by same_steps DivIs rtruediv []
/-- The pair of the class and the tuple of the raw paths -/
def ReduceIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := after c := W.attr "__class__" a; after r := W.attr "_raw_paths" a; after r := W.items r; gives (W.tup [c, W.tup r])
theorem reduce_only : Only (fun a s R => ReduceIs W a s (Ret R) (Err R)) (reduce W) := by same_steps ReduceIs reduce []
/-- The name of the class and, in brackets, the repr of `as_posix()` -/
def PureReprIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after c := W.attr "__class__" a; after n := W.attr "__name__" c; after p := W.call "_.as_posix()" [a]; after n := W.text n; after p := W.repr p; gives (W.str (n ++ cs "(" ++ p ++ cs ")"))
theorem pureRepr_only : Only (fun a s R => PureReprIs W a s (Ret R) (Err R)) (pureRepr W) := by same_steps PureReprIs pureRepr []
/-- `os.fsencode` of the path -/
def PureBytesIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := Go h (W.call "os.fsencode(_)" [a]) s k
theorem pureBytes_only : Only (fun a s R => PureBytesIs W a s (Ret R) (Err R)) (pureBytes W) := by same_steps PureBytesIs pureBytes []
/-- The kept value of the slot. If the slot is empty (AttributeError), the value is made, kept there, and read from there. -/
def CachedIs (name : String) (make : U → (O → U → Prop) → Prop) (self : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  Go (Exc W "AttributeError" (fun _ s => make s fun v s => then! W.setattr name self v; Go h (W.attr name self) s k) h) (W.attr name self) s k
theorem cached_is {name : String} {m : M U O O} {make : U → (O → U → Prop) → Prop} {self : O} {s : U} {k : O → U → Prop} {h : O → U → Prop} (H : ∀ s k, make s k ↔ Tries (m s) k h) :
    Tries (cached W name m self s) k h ↔ CachedIs W name make self s k h := by
  unfold cached CachedIs; push [H]
/-- Kept in `_str_normcase_cached`: `str()` of the path, and in lower case if the parser is not posixpath -/
def StrNormcaseIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := CachedIs W "_str_normcase_cached" (fun s k =>
  after p := W.attr "parser" a; after t := W.call "str(_)" [a]; if W.same p (W.glob "posixpath") = true then gives t else Go h (W.call "_.lower()" [t]) s k) a s k h
theorem strNormcase_only : Only (fun a s R => StrNormcaseIs W a s (Ret R) (Err R)) (strNormcase W) := by
  intro a s R; rw [run_iff]; unfold StrNormcaseIs strNormcase; symm; apply cached_is; intro s k; push []; nx; split <;> rfl
/-- Kept in `_hash`: the hash of `_str_normcase` -/
def PureHashIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := CachedIs W "_hash" (fun s k => after t := W.attr "_str_normcase" a; Go h (W.call "hash(_)" [t]) s k) a s k h
theorem pureHash_only : Only (fun a s R => PureHashIs W a s (Ret R) (Err R)) (pureHash W) := by
  intro a s R; rw [run_iff]; unfold PureHashIs pureHash; symm; apply cached_is; intro s k; push []
/-- NotImplemented for what is no PurePath. Else the comparison of the two `_str_normcase`; if that is true, whether the two parsers are the same object. -/
def PureEqIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after b := W.test "isinstance(_, PurePath)" [a.2]; if b = false then gives (W.glob "NotImplemented") else
  after x := W.attr "_str_normcase" a.1; after y := W.attr "_str_normcase" a.2; after r := W.call "_ == _" [x, y]; after b := W.truth r; if b = false then gives r else
  after p := W.attr "parser" a.1; after q := W.attr "parser" a.2; gives (W.bool (W.same p q))
theorem pureEq_only : Only (fun a s R => PureEqIs W a s (Ret R) (Err R)) (pureEq W) := by same_steps PureEqIs pureEq []
/-- Kept in `_parts_normcase_cached`: `_str_normcase`, split at the separator of the parser -/
def PartsNormcaseIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := CachedIs W "_parts_normcase_cached" (fun s k =>
  after t := W.attr "_str_normcase" a; after p := W.attr "parser" a; after sep := W.attr "sep" p; Go h (W.call "_.split(_)" [t, sep]) s k) a s k h
theorem partsNormcase_only : Only (fun a s R => PartsNormcaseIs W a s (Ret R) (Err R)) (partsNormcase W) := by
  intro a s R; rw [run_iff]; unfold PartsNormcaseIs partsNormcase; symm; apply cached_is; intro s k; push []
/-- NotImplemented for what is no PurePath, and for one with another parser; else this comparison of the two `_parts_normcase` -/
def OrderIs (cmp : String) (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after b := W.test "isinstance(_, PurePath)" [a.2]; if b = false then gives (W.glob "NotImplemented") else
  after p := W.attr "parser" a.1; after q := W.attr "parser" a.2; if W.same p q = false then gives (W.glob "NotImplemented") else
  after x := W.attr "_parts_normcase" a.1; after y := W.attr "_parts_normcase" a.2; Go h (W.call cmp [x, y]) s k
theorem order_only (cmp : String) : Only (fun a s R => OrderIs W cmp a s (Ret R) (Err R)) (order W cmp) := by same_steps OrderIs order []
/-- Kept in `_str`: `_format_parsed_parts` of the drive, the root and the tail, or '.' if that is empty -/
def PureStrIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := CachedIs W "_str" (fun s k =>
  after d := W.attr "drive" a; after r := W.attr "root" a; after t := W.attr "_tail" a; after t := W.call "_._format_parsed_parts(_, _, _)" [a, d, r, t]; after b := W.truth t; gives (if b = true then t else W.s ".")) a s k h
theorem pureStr_only : Only (fun a s R => PureStrIs W a s (Ret R) (Err R)) (pureStr W) := by
  intro a s R; rw [run_iff]; unfold PureStrIs pureStr; symm; apply cached_is; intro s k; push []; nx; nx; nx; nx; nx; split <;> rfl
/-- With a drive or a root both and then the tail joined by the separator. Without them the joined tail, with '.' as its first name if the first name of the tail has a drive by `splitdrive`. -/
def FormatPartsIs (a : O × O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let (cls, drv, root, tail) := a
  let join (t : O) (s : U) (k : O → U → Prop) : Prop := after p := W.attr "parser" cls; after sep := W.attr "sep" p; Go h (W.call "_.join(_)" [sep, t]) s k
  let full (s : U) : Prop := after x := W.call "_ + _" [drv, root]; join tail s fun t s => Go h (W.call "_ + _" [x, t]) s k
  after b := W.truth drv; if b = true then full s else after b := W.truth root; if b = true then full s else
  after b := W.truth tail; if b = false then join tail s k else
  after p := W.attr "parser" cls; after n := W.call "_[_]" [tail, W.int 0]; after r := W.call "_.splitdrive(_)" [p, n]; after d := W.call "_[_]" [r, W.int 0]; after b := W.truth d;
  if b = true then after t := W.call "_ + _" [W.lst [W.s "."], tail]; join t s k else join tail s k
theorem formatParts_only : Only (fun a s R => FormatPartsIs W a s (Ret R) (Err R)) (formatParts W) := by
  same_steps FormatPartsIs formatParts []; nx; split
  · rfl
  · nx; split
    · rfl
    · nx; rename_i b _; cases b <;> simp only [ite_true, ite_false, Bool.false_eq_true, Bool.true_eq_false, tries_pure]
/-- The path that `_from_parsed_string` makes of the formatted parts, with the three slots set to the given parts -/
def FromPartsIs (a : O × O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, d, r, t) := a
  after x := W.call "_._format_parsed_parts(_, _, _)" [self, d, r, t]; after p := W.call "_._from_parsed_string(_)" [self, x];
  then! W.setattr "_drv" p d; then! W.setattr "_root" p r; then! W.setattr "_tail_cached" p t; gives p
theorem fromParts_only : Only (fun a s R => FromPartsIs W a s (Ret R) (Err R)) (fromParts W) := by same_steps FromPartsIs fromParts []
/-- `with_segments` of the text, with `_str` set to the text, or to '.' for the empty one -/
def FromStringIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after p := W.call "_.with_segments(_)" [a.1, a.2]; after b := W.truth a.2; then! W.setattr "_str" p (if b = true then a.2 else W.s "."); gives p
theorem fromString_only : Only (fun a s R => FromStringIs W a s (Ret R) (Err R)) (fromString W) := by same_steps FromStringIs fromString []
/-- The names between the separators, without those that are empty or '.' -/
def SegmentsIs (rel sep : O) (s : U) (k : List O → U → Prop) (h : O → U → Prop) : Prop :=
  after l := W.call "_.split(_)" [rel, sep]; after l := W.items l;
  Each (fun l x s k => after b := W.truth x; if b = true then after b := W.test "_ != _" [x, W.s "."]; gives (if b = true then l ++ [x] else l) else gives l) l [] s k
theorem segments_is {r p : O} {s : U} {k : List O → U → Prop} {h : O → U → Prop} : Tries (segments W r p s) k h ↔ SegmentsIs W r p s k h := by
  unfold segments SegmentsIs; push []; nx; nx; symm; each [ite_false, Bool.false_eq_true]
/-- The root that `splitroot` gave. Without a root, and with a drive that starts with the separator and does not end with it, the root is the separator if the drive has four parts between separators and the third is not
in '?.' (`//server/share`), or six parts (`//?/unc/server/share`). -/
def UncRootIs (drv root sep : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after b := W.truth root; if b = true then gives root else
  ask b := "_.startswith(_)" [drv, sep]; if b = false then gives root else
  ask b := "_.endswith(_)" [drv, sep]; if b = true then gives root else
  after l := W.call "_.split(_)" [drv, sep];
  let six (s : U) : Prop := after n := W.num "len(_)" [l]; if n = 6 then gives sep else gives root
  after n := W.num "len(_)" [l]; if n = 4 then (after x := W.call "_[_]" [l, W.int 2]; after b := W.test "_ in _" [x, W.s "?."]; if b = false then gives sep else six s) else six s
theorem uncRoot_is {a b c : O} {s : U} {k : O → U → Prop} {h : O → U → Prop} : Tries (uncRoot W a b c s) k h ↔ UncRootIs W a b c s k h := by
  unfold uncRoot UncRootIs; push [ite_true, ite_false, Bool.false_eq_true, Bool.true_eq_false]; nx; split
  · rfl
  · nx; nx; rename_i b _; cases b
    · simp only [ite_true, ite_false, Bool.false_eq_true, tries_pure]
    · simp only [ite_true, Bool.true_eq_false, ite_false, tries_bind, tries_pure]
      nx; nx; rename_i b _; cases b
      · simp only [Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, ite_false]; nx; nx; split
        · nx; nx; rename_i b _; cases b <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false, ite_false, ite_true]
        · rfl
      · simp only [Bool.not_true, ite_true]
/-- ('', '', []) for an empty text. Else the other separator of the parser, if it has one, is replaced; `splitroot` gives the drive, the root and the rest; the names are those of the rest that are not empty and not '.'. The
root of a UNC drive is added. -/
def ParsePathIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let (cls, path) := a
  after b := W.truth path; if b = false then gives (W.tup [W.s "", W.s "", W.lst []]) else
  after p := W.attr "parser" cls; after sep := W.attr "sep" p; after p := W.attr "parser" cls; after alt := W.attr "altsep" p;
  let go (path : O) (s : U) : Prop :=
    after p := W.attr "parser" cls; after r := W.call "_.splitroot(_)" [p, path]; after r := W.triple r;
    UncRootIs W r.1 r.2.1 sep s (fun root s => SegmentsIs W r.2.2 sep s (fun l s => gives (W.tup [r.1, root, W.lst l])) h) h
  after b := W.truth alt; if b = true then after path := W.call "_.replace(_, _)" [path, alt, sep]; go path s else go path s
theorem parsePath_only : Only (fun a s R => ParsePathIs W a s (Ret R) (Err R)) (parsePath W) := by same_steps ParsePathIs parsePath [uncRoot_is, segments_is]
/-- NotImplementedError if `splitroot` gives a root or a drive. Else the names of the rest as for a path; ValueError without any; and an empty text after them if the rest ends with the separator. -/
def ParsePatternIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let (cls, pattern) := a
  after p := W.attr "parser" cls; after r := W.call "_.splitroot(_)" [p, pattern]; after r := W.triple r;
  let no (s : U) : Prop := raises "NotImplementedError" (cs "Non-relative patterns are unsupported")
  after b := W.truth r.2.1; if b = true then no s else after b := W.truth r.1; if b = true then no s else
  after p := W.attr "parser" cls; after sep := W.attr "sep" p; after p := W.attr "parser" cls; after alt := W.attr "altsep" p;
  let go (rel : O) (s : U) : Prop := SegmentsIs W rel sep s (fun l s =>
    if l.isEmpty = true then after t := W.call "str(_)" [pattern]; after t := W.repr t; raises "ValueError" (cs "Unacceptable pattern: " ++ t) else
    ask b := "_.endswith(_)" [rel, sep]; if b = true then gives (W.lst (l ++ [W.s ""])) else gives (W.lst l)) h
  after b := W.truth alt; if b = true then after rel := W.call "_.replace(_, _)" [r.2.2, alt, sep]; go rel s else go r.2.2 s
theorem parsePattern_only : Only (fun a s R => ParsePatternIs W a s (Ret R) (Err R)) (parsePattern W) := by same_steps ParsePatternIs parsePattern [segments_is]
/-- `str()` of the path with the separator of the parser replaced by '/' -/
def AsPosixIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := after t := W.call "str(_)" [a]; after p := W.attr "parser" a; after sep := W.attr "sep" p; Go h (W.call "_.replace(_, _)" [t, sep, W.s "/"]) s k
theorem asPosix_only : Only (fun a s R => AsPosixIs W a s (Ret R) (Err R)) (asPosix W) := by same_steps AsPosixIs asPosix []
/-- The only raw path itself; more than one joined by the parser; '' for none -/
def RawPathIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after l := W.attr "_raw_paths" a; after n := W.num "len(_)" [l]; if n = 1 then Go h (W.call "_[_]" [l, W.int 0]) s k else
  after b := W.truth l; if b = true then after p := W.attr "parser" a; after x := W.items l; Go h (W.call "_.join(*_)" (p :: x)) s k else gives (W.s "")
theorem rawPath_only : Only (fun a s R => RawPathIs W a s (Ret R) (Err R)) (rawPath W) := by same_steps RawPathIs rawPath []
/-- The kept value of the slot. If it is empty (AttributeError), `_parse_path` of `_raw_path` gives the values of all three slots `_drv`, `_root` and `_tail_cached`, and this one is read again. -/
def ParsedIs (name : String) (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  Go (Exc W "AttributeError" (fun _ s => after x := W.attr "_raw_path" a; after r := W.call "_._parse_path(_)" [a, x]; after r := W.triple r;
    then! W.setattr "_drv" a r.1; then! W.setattr "_root" a r.2.1; then! W.setattr "_tail_cached" a r.2.2; Go h (W.attr name a) s k) h) (W.attr name a) s k
theorem parsed_only (name : String) : Only (fun a s R => ParsedIs W name a s (Ret R) (Err R)) (parsed W name) := by same_steps ParsedIs parsed []
/-- The drive and the root in one text -/
def AnchorIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := after d := W.attr "drive" a; after r := W.attr "root" a; Go h (W.call "_ + _" [d, r]) s k
theorem anchor_only : Only (fun a s R => AnchorIs W a s (Ret R) (Err R)) (anchor W) := by same_steps AnchorIs anchor []
/-- The tuple of the names of the tail, after the drive and the root as one item if there is one of them -/
def PartsIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let names (l : List O) (s : U) : Prop := after t := W.attr "_tail" a; after t := W.items t; gives (W.tup (l ++ t))
  let full (s : U) : Prop := AnchorIs W a s (fun x s => names [x] s) h
  after d := W.attr "drive" a; after b := W.truth d; if b = true then full s else after r := W.attr "root" a; after b := W.truth r; if b = true then full s else names [] s
theorem parts_only : Only (fun a s R => PartsIs W a s (Ret R) (Err R)) (parts W) := by same_steps PartsIs parts [AnchorIs, List.nil_append, List.singleton_append]
/-- The path itself if the tail is empty; else that of the same drive and root and the tail without its last name -/
def ParentIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after d := W.attr "drive" a; after r := W.attr "root" a; after t := W.attr "_tail" a; after b := W.truth t; if b = false then gives a else
  after t := W.call "_[:_]" [t, W.int (-1)]; Go h (W.call "_._from_parsed_parts(_, _, _)" [a, d, r, t]) s k
theorem parent_only : Only (fun a s R => ParentIs W a s (Ret R) (Err R)) (parent W) := by same_steps ParentIs parent []
/-- A new `_PathParents` of the path -/
def ParentsIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := Go h (W.call "_PathParents(_)" [a]) s k
theorem parents_only : Only (fun a s R => ParentsIs W a s (Ret R) (Err R)) (parents W) := by same_steps ParentsIs parents []
/-- The last name of the tail, or '' -/
def NameIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := after t := W.attr "_tail" a; after b := W.truth t; if b = false then gives (W.s "") else Go h (W.call "_[_]" [t, W.int (-1)]) s k
theorem name_only : Only (fun a s R => NameIs W a s (Ret R) (Err R)) (name W) := by same_steps NameIs name []
/-- ValueError for a name that is empty, has one of the separators of the parser in it, or is '.'; then ValueError if the path has no name. Else the path of the same drive and root, with this name in place of the last one
in a copy of the tail. -/
def WithNameIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, name) := a
  let bad (s : U) : Prop := after t := W.repr name; raises "ValueError" (cs "Invalid name " ++ t)
  let good (s : U) : Prop := after t := W.attr "_tail" self; after t := W.call "_.copy()" [t]; after b := W.truth t; if b = false then after r := W.repr self; raises "ValueError" (r ++ cs " has an empty name") else
    then! W.call "_[_] = _" [t, W.int (-1), name]; after d := W.attr "drive" self; after r := W.attr "root" self; Go h (W.call "_._from_parsed_parts(_, _, _)" [self, d, r, t]) s k
  let dot (s : U) : Prop := after b := W.test "_ == _" [name, W.s "."]; if b = true then bad s else good s
  after p := W.attr "parser" self;
  after b := W.truth name; if b = false then bad s else
  after x := W.attr "sep" p; after b := W.test "_ in _" [x, name]; if b = true then bad s else
  after x := W.attr "altsep" p; after b := W.truth x; if b = false then dot s else after x := W.attr "altsep" p; after b := W.test "_ in _" [x, name]; if b = true then bad s else dot s
theorem withName_only : Only (fun a s R => WithNameIs W a s (Ret R) (Err R)) (withName W) := by
  same_steps WithNameIs withName [badName]; nx; nx; split
  · rfl
  · nx; nx; split
    · rfl
    · nx; nx; rename_i b _; cases b <;> simp only [ite_true, ite_false, Bool.false_eq_true, Bool.true_eq_false, tries_pure, tries_bind]
/-- `with_name` of the stem and the suffix of the path; ValueError if there is a suffix and the stem is empty -/
def WithStemIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after x := W.attr "suffix" a.1; after b := W.truth x; if b = false then Go h (W.call "_.with_name(_)" [a.1, a.2]) s k else
  after b := W.truth a.2; if b = false then after r := W.repr a.1; raises "ValueError" (r ++ cs " has a non-empty suffix") else
  after n := W.call "_ + _" [a.2, x]; Go h (W.call "_.with_name(_)" [a.1, n]) s k
theorem withStem_only : Only (fun a s R => WithStemIs W a s (Ret R) (Err R)) (withStem W) := by same_steps WithStemIs withStem []
/-- ValueError if the stem of the path is empty, then for a suffix that is not empty and does not start with '.'; else `with_name` of the stem and the suffix -/
def WithSuffixIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after x := W.attr "stem" a.1; after b := W.truth x; if b = false then after r := W.repr a.1; raises "ValueError" (r ++ cs " has an empty name") else
  let good (s : U) : Prop := after n := W.call "_ + _" [x, a.2]; Go h (W.call "_.with_name(_)" [a.1, n]) s k
  after b := W.truth a.2; if b = false then good s else
  ask b := "_.startswith(_)" [a.2, W.s "."]; if b = false then after r := W.repr a.2; raises "ValueError" (cs "Invalid suffix " ++ r) else good s
theorem withSuffix_only : Only (fun a s R => WithSuffixIs W a s (Ret R) (Err R)) (withSuffix W) := by
  same_steps WithSuffixIs withSuffix []; nx; nx; split
  · rfl
  · nx; rename_i b _; cases b
    · simp only [ite_true, ite_false, Bool.false_eq_true, tries_pure]
    · simp only [ite_true, ite_false, Bool.true_eq_false, tries_pure, tries_bind]; nx; nx; rename_i b _; cases b <;> simp only [Bool.not_false, Bool.not_true, ite_true, ite_false, Bool.false_eq_true, Bool.true_eq_false]
/-- The name up to its last '.', if there is one and something that is not a dot is before it; else the whole name -/
def StemIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after n := W.attr "name" a; after i := W.num "_.rfind(_)" [n, W.s "."]; if i = -1 then gives n else
  after x := W.call "_[:_]" [n, W.int i]; ask b := "_.lstrip(_)" [x, W.s "."]; gives (if b = true then x else n)
theorem stem_only : Only (fun a s R => StemIs W a s (Ret R) (Err R)) (stem W) := by
  same_steps StemIs stem [ne_eq, ite_not]; nx; nx; split
  · rfl
  · nx; nx; nx; split <;> rfl
/-- Of the name without the dots at its beginning: all from the last '.' on, or '' if there is none -/
def SuffixIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after n := W.attr "name" a; after n := W.call "_.lstrip(_)" [n, W.s "."]; after i := W.num "_.rfind(_)" [n, W.s "."]; if i = -1 then gives (W.s "") else Go h (W.call "_[_:]" [n, W.int i]) s k
theorem suffix_only : Only (fun a s R => SuffixIs W a s (Ret R) (Err R)) (suffix W) := by same_steps SuffixIs suffix [ne_eq, ite_not]
/-- Of the name without the dots at its beginning, split at '.': each part but the first, with '.' before it -/
def SuffixesIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after n := W.attr "name" a; after n := W.call "_.lstrip(_)" [n, W.s "."]; after l := W.call "_.split(_)" [n, W.s "."]; after l := W.call "_[_:]" [l, W.int 1]; after l := W.items l;
  Each (fun l e s k => after x := W.call "_ + _" [W.s ".", e]; gives (l ++ [x])) l [] s fun l s => gives (W.lst l)
theorem suffixes_only : Only (fun a s R => SuffixesIs W a s (Ret R) (Err R)) (suffixes W) := by same_steps SuffixesIs suffixes []; nx; nx; nx; nx; nx; each []
/-- The other path itself if it has `with_segments`; else `with_segments` of it -/
def AsPathIs (self other : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after b := W.test "hasattr(_, 'with_segments')" [other]; if b = true then gives other else Go h (W.call "_.with_segments(_)" [self, other]) s k
theorem asPath_is {a b : O} {s : U} {k : O → U → Prop} {h : O → U → Prop} : Tries (asPath W a b s) k h ↔ AsPathIs W a b s k h := by
  unfold asPath AsPathIs; push []; nx; rename_i b _; cases b <;> simp only [ite_true, ite_false, Bool.false_eq_true, Bool.true_eq_false]
/-- One path of the other path and its parents: if it is the path itself or one of its parents, the search ends here. Else ValueError, unless `walk_up` is true and the name of this path is not '..', and one more '..' is
needed. ValueError for different anchors if there is no more path. -/
def CommonIs (self other up it : O) (l : List O) (s : U) (k : List O ⊕ (O × List O) → U → Prop) (h : O → U → Prop) : Prop :=
  let shown (p : O) (s : U) (k : T → U → Prop) : Prop := after t := W.call "str(_)" [p]; Go h (W.repr t) s k
  after x := W.next it; match x with
  | none => shown self s fun a s => shown other s fun b s => raises "ValueError" (a ++ cs " and " ++ b ++ cs " have different anchors")
  | some p =>
    after b := W.test "_ == _" [p, self]; if b = true then gives (.inr (p, l)) else
    after q := W.attr "parents" self; after b := W.test "_ in _" [p, q]; if b = true then gives (.inr (p, l)) else
    after b := W.truth up; if b = false then shown self s fun a s => shown other s fun b s => raises "ValueError" (a ++ cs " is not in the subpath of " ++ b) else
    after n := W.attr "name" p; after b := W.test "_ == _" [n, W.s ".."];
    if b = true then shown other s fun b s => raises "ValueError" (cs "'..' segment in " ++ b ++ cs " cannot be walked") else gives (.inl (l ++ [W.s ".."]))
theorem common_is {a b c d : O} {l : List O} {s : U} {k : List O ⊕ (O × List O) → U → Prop} {h : O → U → Prop} : CommonIs W a b c d l s k h ↔ Tries (commonStep W a b c d l s) k h := by
  unfold CommonIs commonStep; push []; nx; split
  · push []
  · push [ite_true, ite_false, Bool.false_eq_true]
/-- The other path and its parents are gone through until one is the path or one of its parents; the result is relative: a '..' for each path before that one, and then the names of the path after as many as the found one
has. -/
def RelativeToIs (n : Nat) (a : O × O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, other, up) := a
  AsPathIs W self other s (fun other s => after q := W.attr "parents" other; after it := W.call "chain(_, _)" [W.lst [other], q];
    While W h (fun l s k => CommonIs W self other (up.getD (W.bool false)) it l s k h) n [] s fun r s =>
    after t := W.attr "_tail" self; after u := W.attr "_tail" r.1; after m := W.num "len(_)" [u]; after l := W.call "_[_:]" [t, W.int m]; after l := W.items l;
    Go h (W.call "_._from_parsed_parts(_, _, _)" [self, W.s "", W.s "", W.lst (r.2 ++ l)]) s k) h
theorem relativeTo_only (n : Nat) : Only (fun a s R => RelativeToIs W n a s (Ret R) (Err R)) (relativeTo W n) := by
  have F (a b c d : O) (h : O → U → Prop) (k : O × List O → U → Prop) (s : U) := while_iff (W := W) (h := h) (fun l s k => common_is W (a := a) (b := b) (c := c) (d := d) (l := l) (s := s) (k := k)) n [] s k
  intro ⟨a, b, c⟩ s R; rw [run_iff]; unfold RelativeToIs relativeTo; push [asPath_is, ← F]
/-- Whether the other path is equal to the path, by the value of `==` if that is true, or one of its parents -/
def IsRelativeToIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  AsPathIs W a.1 a.2 s (fun other s => after r := W.call "_ == _" [other, a.1]; after b := W.truth r; if b = true then gives r else after q := W.attr "parents" a.1; after b := W.test "_ in _" [other, q]; gives (W.bool b)) h
theorem isRelativeTo_only : Only (fun a s R => IsRelativeToIs W a s (Ret R) (Err R)) (isRelativeTo W) := by same_steps IsRelativeToIs isRelativeTo [asPath_is]
/-- With posixpath as the parser: whether one of the raw paths starts with '/'; else what `isabs` of the parser gives -/
def IsAbsoluteIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after p := W.attr "parser" a; if W.same p (W.glob "posixpath") = true then
    after l := W.attr "_raw_paths" a; after l := W.items l;
    Seek (fun (_ : Unit) p s k => ask b := "_.startswith(_)" [p, W.s "/"]; gives (if b = true then .inr () else .inl ())) l () s fun r s => gives (W.bool r.isSome)
  else after p := W.attr "parser" a; Go h (W.call "_.isabs(_)" [p, a]) s k
theorem isAbsolute_only : Only (fun a s R => IsAbsoluteIs W a s (Ret R) (Err R)) (isAbsolute W) := by
  same_steps IsAbsoluteIs isAbsolute []; nx; split
  · nx; nx; apply seek_iff; intro _ _ _ _; push []; nx; nx; split <;> rfl
  · rfl
/-- The warning of the deprecation; ValueError for a path that is not absolute; then, for a drive of two characters with ':' as the second, 'file:///' and the drive before `as_posix()` without its first two characters;
for another drive 'file:' before `as_posix()`; without a drive 'file://' before `str()`; what is not the prefix is encoded by `os.fsencode` and quoted. -/
def PureAsUriIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  then! W.call "import warnings" [];
  then! W.call "warnings._deprecated(_, _, remove=_)" [W.s "pathlib.PurePath.as_uri", W.s "pathlib.PurePath.as_uri() is deprecated and scheduled for removal in Python 3.19. Use pathlib.Path.as_uri().", W.tup [W.int 3, W.int 19]];
  ask b := "_.is_absolute()" [a]; if b = false then raises "ValueError" (cs "relative path can't be expressed as a file URI") else
  let quoted (pre x : O) (s : U) : Prop := then! W.call "from urllib.parse import quote_from_bytes" []; after x := W.call "os.fsencode(_)" [x]; after x := W.call "quote_from_bytes(_)" [x]; Go h (W.call "_ + _" [pre, x]) s k
  after d := W.attr "drive" a;
  let other (s : U) : Prop := after b := W.truth d; if b = true then after x := W.call "_.as_posix()" [a]; quoted (W.s "file:") x s else after x := W.call "str(_)" [a]; quoted (W.s "file://") x s
  after n := W.num "len(_)" [d]; if n = 2 then after c := W.call "_[_]" [d, W.int 1]; after b := W.test "_ == _" [c, W.s ":"];
    if b = true then after pre := W.call "_ + _" [W.s "file:///", d]; after x := W.call "_.as_posix()" [a]; after x := W.call "_[_:]" [x, W.int 2]; quoted pre x s else other s
  else other s
theorem pureAsUri_only : Only (fun a s R => PureAsUriIs W a s (Ret R) (Err R)) (pureAsUri W) := by same_steps PureAsUriIs pureAsUri [uriParts, isLetter]
/-- The given choice; for None whether the parser is posixpath -/
def CaseIs (self c : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := if W.isNone c = true then after p := W.attr "parser" self; gives (W.bool (W.same p (W.glob "posixpath"))) else gives c
theorem case_is {a b : O} {s : U} {k : O → U → Prop} {h : O → U → Prop} : Tries (caseOf W a b s) k h ↔ CaseIs W a b s k h := by unfold caseOf CaseIs; push []
/-- `str()` of the path, but '' if it has no parts -/
def TextOrEmptyIs (p : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := after l := W.attr "parts" p; after b := W.truth l; if b = true then Go h (W.call "str(_)" [p]) s k else gives (W.s "")
theorem textOrEmpty_is {a : O} {s : U} {k : O → U → Prop} {h : O → U → Prop} : Tries (textOrEmpty W a s) k h ↔ TextOrEmptyIs W a s k h := by unfold textOrEmpty TextOrEmptyIs; push []
/-- Whether the recursive pattern that `_StringGlobber` compiles matches the text of the path, that is, gives something that is not None; a path or pattern without parts counts as ''. The case matters if that is asked for, and
for None if the parser is posixpath. -/
def FullMatchIs (a : O × O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, pattern, c) := a
  AsPathIs W self pattern s (fun pattern s => CaseIs W self (c.getD W.none) s (fun c s => TextOrEmptyIs W self s (fun path s => TextOrEmptyIs W pattern s (fun pat s =>
    after p := W.attr "parser" self; after sep := W.attr "sep" p; after g := W.call "_StringGlobber(_, _, recursive=_)" [sep, c, W.bool true]; after m := W.call "_.compile(_)" [g, pat];
    after r := W.call "_(_)" [m, path]; gives (W.bool !(W.isNone r))) h) h) h) h
theorem fullMatch_only : Only (fun a s R => FullMatchIs W a s (Ret R) (Err R)) (fullMatch W) := by same_steps FullMatchIs fullMatch [asPath_is, case_is, textOrEmpty_is]
/-- The parts of both from the last one on. ValueError for a pattern without parts. False if the path has fewer parts, or has more and the pattern has an anchor. Else whether each part of the pattern matches the part of the
path at its place; the first that does not ends the search. -/
def PureMatchIs (a : O × O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let (self, pattern, c) := a
  let reversed (p : O) (s : U) (k : List O → U → Prop) : Prop := after l := W.attr "parts" p; after l := W.call "_[::-1]" [l]; Go h (W.items l) s k
  AsPathIs W self pattern s (fun pattern s => CaseIs W self (c.getD W.none) s (fun c s => reversed self s fun a s => reversed pattern s fun b s =>
    if b.isEmpty = true then raises "ValueError" (cs "empty pattern") else if a.length < b.length then gives (W.bool false) else
    let go (s : U) : Prop := after p := W.attr "parser" self; after sep := W.attr "sep" p; after g := W.call "_StringGlobber(_, _)" [sep, c];
      Seek (fun (_ : Unit) x s k => after m := W.call "_.compile(_)" [g, x.2]; after r := W.call "_(_)" [m, x.1]; gives (if W.isNone r = true then .inr () else .inl ())) (a.zip b) () s fun r s => gives (W.bool r.isNone)
    if a.length > b.length then after x := W.attr "anchor" pattern; after b := W.truth x; if b = true then gives (W.bool false) else go s else go s) h) h
theorem pureMatch_only : Only (fun a s R => PureMatchIs W a s (Ret R) (Err R)) (pureMatch W) := by
  have F (g : O) (h : O → U → Prop) (k : Option Unit → U → Prop) (l : List (O × O)) (s : U) := seek_iff (h := h) (body := fun (_ : Unit) (x : O × O) => (do
    let r ← W.call "_(_)" [← W.call "_.compile(_)" [g, x.2], x.1]
    if W.isNone r = true then return .inr () else return .inl () : M U O (Unit ⊕ Unit)))
    (step := fun _ x s k => after m := W.call "_.compile(_)" [g, x.2]; after r := W.call "_(_)" [m, x.1]; gives (if W.isNone r = true then .inr () else .inl ()))
    (fun _ _ _ _ => by push []; nx; nx; split <;> rfl) l () s k
  same_steps PureMatchIs pureMatch [asPath_is, case_is, ← F]
end
end PyLean.TextLibs.Pl

import PyLean.TextLibs.Pl.Entries
import PyLean.TextLibs.Pl.ObjFinal

/-! Registry entries of Lib/pathlib/__init__.py: what the bodies compute when each runs the bodies that it calls. -/

/-! The laws for the mirrored bodies, each without a parameter -/

namespace PyLean.TextLibs.Pl.Obj
open PyLean PyLean.TextLibs.Sh PyLean.TextLibs.Pl
def OfRuns : Prop := Runs {}
theorem ofRuns_proven : OfRuns := runs_proven
def OfLawRoundB : Prop := LawRoundB pureStr driveB rootB tailB parent withName withStem withSuffix relativeTo
theorem ofLawRoundB_proven : OfLawRoundB := lawRoundB_proven
def OfLawNameB : Prop := LawNameB name parent withName pureEq
theorem ofLawNameB_proven : OfLawNameB := lawNameB_proven
def OfLawJoinB : Prop := LawJoinB joinpath truediv rtruediv rootB tailB
theorem ofLawJoinB_proven : OfLawJoinB := lawJoinB_proven
def OfLawParentB : Prop := LawParentB parent name truediv pureEq
theorem ofLawParentB_proven : OfLawParentB := lawParentB_proven
def OfLawPartsB : Prop := LawPartsB parts pureEq
theorem ofLawPartsB_proven : OfLawPartsB := lawPartsB_proven
def OfLawSuffixB : Prop := LawSuffixB name stem suffix parent withSuffix pureEq
theorem ofLawSuffixB_proven : OfLawSuffixB := lawSuffixB_proven
def OfLawOrderB : Prop := LawOrderB pureEq (fun c W => order W c) pureHash pureStr
theorem ofLawOrderB_proven : OfLawOrderB := lawOrderB_proven
def OfLawRelativeB : Prop := LawRelativeB relativeTo isRelativeTo
theorem ofLawRelativeB_proven : OfLawRelativeB := lawRelativeB_proven
def OfLawWalkB : Prop := LawWalkB relativeTo isRelativeTo truediv pureEq
theorem ofLawWalkB_proven : OfLawWalkB := lawWalkB_proven
def OfLawUriB : Prop := LawUriB asUri fromUri
theorem ofLawUriB_proven : OfLawUriB := lawUriB_proven
end PyLean.TextLibs.Pl.Obj

namespace PyLean.TextLibs
open PyLean PyLean.Registry

def plObj : String := "The bodies of Pl/Pure.lean and Outer.lean run in the outside of Pl/Obj.lean, 12 or more levels deep: a step that is a function, method or property of this file runs the body of it; os.path is the models of PathModel.lean; the slots of a path are fields that are missing until they are set. The operations of texts, lists and tuples, type names and isinstance are Lean definitions of that outside, not proved from CPython. Open: str.lower, hash and repr of a text, as functions, and whether os.name is 'nt'. Limits: only PurePosixPath and PureWindowsPath themselves, no subclass that overrides a method; a list is a value, except the copy that with_name changes, as the file changes no list after it has stored it; the arguments are those named in the statement. "
def plObjEntries : List Entry := [
  { id := "pl-run", pyFile := "Lib/pathlib/__init__.py", pyFns := ["PurePath.__new__", "PurePath.__init__", "PurePath.with_segments", "PurePath.joinpath", "PurePath.__truediv__", "PurePath.__rtruediv__", "PurePath._raw_path", "PurePath.drive", "PurePath.root", "PurePath._tail", "PurePath.__str__", "PurePath.as_posix", "PurePath.__repr__", "PurePath._str_normcase", "PurePath.__hash__", "PurePath._parts_normcase", "PurePath.__eq__", "PurePath.__lt__", "PurePath.__le__", "PurePath.__gt__", "PurePath.__ge__", "PurePath.parts", "PurePath.anchor", "PurePath.name", "PurePath.stem", "PurePath.suffix", "PurePath.parent", "PurePath.parents", "PurePath._from_parsed_parts", "PurePath._from_parsed_string", "PurePath._format_parsed_parts", "PurePath._parse_path", "PurePath.with_name", "PurePath.with_stem", "PurePath.with_suffix", "PurePath.relative_to", "PurePath.is_relative_to", "PurePath.is_absolute", "_PathParents.__init__", "_PathParents.__getitem__"]
    statement := "For a path of either flavour that was made from any list of texts, whatever of its slots is set already: each of the functions named below gives the value that Pl/Text.lean says of its drive, root and names, or raises ValueError with the text stated here, and every path that is there keeps its value. A new path has the texts of the arguments; joinpath and p / x those of p and then those of x, and x / p for a text x has x first. The text, as_posix, repr, the key of comparison (the text, on Windows through str.lower), the hash (that of the key) and the list of the key split at the separator. == is that of the flavour and the key; <, <=, > and >= are those of the lists, and NotImplemented for the other flavour. parts, anchor, name, stem, suffix and parent; with_name, with_stem and with_suffix with all their errors; is_relative_to and relative_to, with walk_up too, for a text or a path of the same flavour, with the three texts of ValueError; is_absolute on POSIX: whether there is a root. No result of their own is stated for __new__, __init__, _parse_path, _format_parsed_parts, _from_parsed_parts, _from_parsed_string, parents, _PathParents.__init__ and _PathParents.__getitem__: their bodies run inside those of the functions above."
    source := "Lib/pathlib/__init__.py:57-61, 66-75, 128-185, 190-191, 199-220, 223-259, 265-282, 285-301, 328-331, 334-342, 345-351, 354-360, 363-368, 371-373, 376-382, 385-392, 395-399, 402-443, 446-455, 458-468, 479-520", status := .proven
    prop := ``Pl.Obj.OfRuns, thm := some ``Pl.Obj.ofRuns_proven
    notes := plObj ++ "Wrong functions: runs_wrong1 (the text without the root), runs_wrong2 (the text of the path for _raw_path), runs_wrong3 (p / x with x first), runs_wrong4 (no lower), runs_wrong5 (the name as the stem), runs_wrong6 (walk_up is not looked at), runs_wrong7 (== of the texts); more, for the steps, at the entries of the functions. __init__ is stated for texts, paths of the same flavour and paths of the other one; an argument of another type is in pl-make. relative_to has fuel for its loop, and all that is enough gives this result. Direct tests: law pl-run of difftest/textlibs_laws.py, and the cases pl.text." },
  { id := "pl-body-round", pyFile := "Lib/pathlib/__init__.py", pyFns := ["PurePath.__str__", "PurePath.drive", "PurePath.root", "PurePath._tail", "PurePath.parent", "PurePath.with_name", "PurePath.with_stem", "PurePath.with_suffix", "PurePath.relative_to"]
    statement := "In both flavours, for a path and for each path that parent, with_name, with_stem, with_suffix or relative_to (with and without walk_up) gives: the path of its text, type(p)(str(p)), has the same text, drive, root and names. These functions store the drive, the root and the names without reading a text, and this says that the slots agree with the text."
    source := "invariant: str(p) names p; Lib/pathlib/__init__.py:251-259, 345-351, 354-360, 363-368, 385-392, 409-443, 479-502", status := .proven
    prop := ``Pl.Obj.OfLawRoundB, thm := some ``Pl.Obj.ofLawRoundB_proven
    notes := plObj ++ "Wrong bodies: roundB_wrong1 (the names only as the text), roundB_wrong2 (with_name without a check of the name), roundB_wrong3 (the drive as a part of the root). Direct tests: laws pl-text and pl-walk." },
  { id := "pl-body-name", pyFile := "Lib/pathlib/__init__.py", pyFns := ["PurePath.name", "PurePath.parent", "PurePath.with_name", "PurePath.__eq__"]
    statement := "In both flavours: with_name(t) works just for a path with a name and a t that is not empty, not '.' and has no separator in it (on Windows no '/' either), else it raises ValueError; then the name is t and the parent == that of the path."
    source := "Doc/library/pathlib.rst (PurePath.with_name); Lib/pathlib/__init__.py:217-220, 385-392, 402-418", status := .proven
    prop := ``Pl.Obj.OfLawNameB, thm := some ``Pl.Obj.ofLawNameB_proven
    notes := plObj ++ "Wrong bodies: nameB_wrong1 (no check), nameB_wrong2 (with_stem), nameB_wrong3 (one separator only on Windows), nameB_wrong4 (a path without a name). Direct test: law pl-text." },
  { id := "pl-body-join", pyFile := "Lib/pathlib/__init__.py", pyFns := ["PurePath.joinpath", "PurePath.__truediv__", "PurePath.__rtruediv__", "PurePath.root", "PurePath._tail"]
    statement := "For all POSIX paths p and q: p.joinpath(q), p / q and q.__rtruediv__(p) have the root and the names of q, if q has a root, else the root of p and the names of p and then those of q."
    source := "Doc/library/pathlib.rst (PurePath, 'If a segment is an absolute path, all previous segments are ignored'); Lib/pathlib/__init__.py:167-185, 354-360, 363-368", status := .proven
    prop := ``Pl.Obj.OfLawJoinB, thm := some ``Pl.Obj.ofLawJoinB_proven
    notes := plObj ++ "Wrong bodies: joinB_wrong1 (the names of both, always), joinB_wrong2 (__rtruediv__ in the order of __truediv__), joinB_wrong3 (the path twice). For Windows, where a drive or a root alone counts, only pl-run states it. Direct test: law pl-join." },
  { id := "pl-body-parent", pyFile := "Lib/pathlib/__init__.py", pyFns := ["PurePath.parent", "PurePath.name", "PurePath.__truediv__", "PurePath.__eq__"]
    statement := "For every POSIX path with a name: name has no slash in it, and p.parent / p.name == p is True."
    source := "Doc/library/pathlib.rst (PurePath.parent, PurePath.name); Lib/pathlib/__init__.py:175-179, 217-220, 385-392, 402-407", status := .proven
    prop := ``Pl.Obj.OfLawParentB, thm := some ``Pl.Obj.ofLawParentB_proven
    notes := plObj ++ "Wrong bodies: parentB_wrong1 (the path itself as the parent), parentB_wrong2 (the stem as the name), parentB_wrong3 (the other order), parentB_wrong4 (== as identity). For Windows it is false: pl-windows-parent. Direct test: law pl-posix." },
  { id := "pl-body-parts", pyFile := "Lib/pathlib/__init__.py", pyFns := ["PurePath.parts", "PurePath.__eq__"]
    statement := "For all POSIX paths p and q: p.parts and q.parts are the same just if p == q."
    source := "Doc/library/pathlib.rst (PurePath.parts); Lib/pathlib/__init__.py:217-220, 376-382", status := .proven
    prop := ``Pl.Obj.OfLawPartsB, thm := some ``Pl.Obj.ofLawPartsB_proven
    notes := plObj ++ "Wrong bodies: partsB_wrong1 (no root), partsB_wrong2 (root and name), partsB_wrong3 (the texts from which the path was made). For Windows it is false: pl-windows-parts. Direct test: law pl-posix." },
  { id := "pl-body-suffix", pyFile := "Lib/pathlib/__init__.py", pyFns := ["PurePath.name", "PurePath.stem", "PurePath.suffix", "PurePath.with_suffix", "PurePath.parent"]
    statement := "In both flavours p.stem + p.suffix is p.name. For a POSIX path whose stem has a character that is no dot and a text b without dots and slashes: p.with_suffix('.' + b) works, its suffix is '.' + b, its stem that of p, and its parent == that of p."
    source := "Doc/library/pathlib.rst (PurePath.with_suffix); Lib/pathlib/__init__.py:385-392, 402-407, 431-443, 446-455, 458-468", status := .proven
    prop := ``Pl.Obj.OfLawSuffixB, thm := some ``Pl.Obj.ofLawSuffixB_proven
    notes := plObj ++ "Wrong bodies: suffixB_wrong1 (after the old one), suffixB_wrong2 (with_name), suffixB_wrong3 (a suffix without the dot). The assumption on the stem is needed: pl-suffix-dots. Direct test: law pl-posix." },
  { id := "pl-body-order", pyFile := "Lib/pathlib/__init__.py", pyFns := ["PurePath.__eq__", "PurePath.__lt__", "PurePath.__le__", "PurePath.__gt__", "PurePath.__ge__", "PurePath.__hash__", "PurePath._str_normcase", "PurePath._parts_normcase"]
    statement := "For all paths p, q and r of one flavour, Windows too: just one of p < q, p == q and q < p is True; p > q is q < p, p <= q is p < q or p == q, p >= q is q < p or p == q; p == q just if their texts are the same, on Windows after str.lower; equal paths have the same hash; p < q and q < r give p < r."
    source := "invariant: a total order that agrees with ==; Doc/library/pathlib.rst (General properties: paths of the same flavour are comparable and orderable); Lib/pathlib/__init__.py:199-220, 223-249", status := .proven
    prop := ``Pl.Obj.OfLawOrderB, thm := some ``Pl.Obj.ofLawOrderB_proven
    notes := plObj ++ "str.lower is any function of texts, and hash any function too. Wrong bodies: orderB_wrong1 (== of the texts on Windows), orderB_wrong2 (the hash of the text on Windows), orderB_wrong3 (the order of the names only). Direct test: law pl-order, both flavours." },
  { id := "pl-body-relative", pyFile := "Lib/pathlib/__init__.py", pyFns := ["PurePath.relative_to", "PurePath.is_relative_to"]
    statement := "For two paths of one flavour, Windows too: p.relative_to(q) works just if p.is_relative_to(q) is True, else it raises ValueError."
    source := "invariant: the two methods agree; Lib/pathlib/__init__.py:479-509", status := .proven
    prop := ``Pl.Obj.OfLawRelativeB, thm := some ``Pl.Obj.ofLawRelativeB_proven
    notes := plObj ++ "Wrong bodies: relativeB_wrong1 (the text of q begins that of p), relativeB_wrong2 (walk_up is on), relativeB_wrong3 (not to itself). Direct test: law pl-relative, both flavours, for texts and paths." },
  { id := "pl-body-walk", pyFile := "Lib/pathlib/__init__.py", pyFns := ["PurePath.relative_to", "PurePath.is_relative_to", "PurePath.__truediv__", "PurePath.__eq__"]
    statement := "For all POSIX paths p and q. p.is_relative_to(q) is True just if both have the same root and the names of p begin with those of q; then q / p.relative_to(q) == p is True. p.relative_to(q, walk_up=True) works just if both have the same root and no '..' is among the names of q after those that p and q have in common at their start, else it raises ValueError; then q / p.relative_to(q, walk_up=True) has the root of p, and its names are those of p once each '..' takes away the name before it, in both."
    source := "Doc/library/pathlib.rst (PurePath.relative_to); Lib/pathlib/__init__.py:175-179, 217-220, 479-509", status := .proven
    prop := ``Pl.Obj.OfLawWalkB, thm := some ``Pl.Obj.ofLawWalkB_proven
    notes := plObj ++ "Wrong bodies: walkB_wrong1 (one '..' too few), walkB_wrong2 (a '..' in q counts as a name), walkB_wrong3 (walk_up is not looked at). For Windows q / p.relative_to(q) == p is not stated: it needs that str.lower acts on each name alone. Direct test: law pl-walk, also with os.path.normpath." },
  { id := "pl-body-uri", pyFile := "Lib/pathlib/__init__.py", pyFns := ["Path.as_uri", "Path.from_uri", "PurePath.is_absolute", "PurePath.__eq__"]
    statement := "On POSIX with UTF-8 as the file system encoding: Path.from_uri(p.as_uri()) == p is True for each path p with a root and without surrogates in its text; for a path without a root as_uri raises ValueError with this text. No question about the name of this computer is asked."
    source := "Doc/library/pathlib.rst (Path.from_uri, Path.as_uri); Lib/pathlib/__init__.py:217-220, 511-520, 1465-1470, 1473-1483; Lib/urllib/request.py:1673-1745", status := .proven
    prop := ``Pl.Obj.OfLawUriB, thm := some ``Pl.Obj.ofLawUriB_proven
    notes := plObj ++ "pathname2url and url2pathname are toUrl and ofUrl of Pl/ObjUri.lean, their POSIX branches over the models of urlsplit, quote and unquote of Lib/urllib/parse.py; NFKC, ip_address and gethostname are any functions. Not in it: a name with undecodable bytes (surrogates), which the direct test does have, and Windows. Wrong bodies: uriB_wrong1 (nothing is quoted), uriB_wrong2 (nothing is unquoted), uriB_wrong3 (no check for a root). Direct test: law pl-uri." }
]
end PyLean.TextLibs

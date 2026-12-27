import PyLean.Registry
import PyLean.TextLibs.Zp.Wrong

/-! Registry entries of Lib/zipfile/_path/__init__.py. -/

namespace PyLean.TextLibs

open PyLean PyLean.Registry PyLean.CoreLibs.Cli PyLean.TextLibs.Tb PyLean.TextLibs.Zf
namespace Zp
def Names : Prop := AncestrySpec ancestry ∧ ParentsSpec parents ∧ DifferenceSpec difference ∧ ImpliedSpec implied
theorem names_all : Names := ⟨ancestry_proven, parents_proven, difference_proven, implied_proven⟩
def States : Prop := ∀ (U O : Type) (W : PW U O), Only (StateInitSteps W) (fun a => stateInit W a.1 a.2) ∧ GetStateSpec (U := U) (O := O) getState ∧ Only (SetStateSteps W) (setState W)
theorem states_all : States := fun _ _ W => ⟨stateInit_only W, getState_proven, setState_only W⟩
def Dirs : Prop := ∀ (U O : Type) (W : PW U O), NamesSpec (U := U) (O := O) cNames fNamesProp fNames ∧ SetSpec (U := U) (O := O) cSet fSetProp fSet ∧ Only (ResolveSteps (U := U) (O := O)) resolveDir ∧ Only (GetInfoSteps (U := U) (O := O)) getInfo ∧
  Only (MakeSteps W) (fun a => make W a.1 a.2) ∧ Only (fun (_ : Unit) => InjectSteps W) fun _ => inject W
theorem dirs_all : Dirs := fun _ _ W => ⟨names_proven, set_proven, resolve_only, getInfo_only, make_only W, inject_only W⟩
def Paths : Prop := ∀ (U O : Type) (W : PW U O), Only (InitSteps W) (fun a => initP W a.1 a.2) ∧ EqSpec eqP ∧ HashSpec W (hashP W) ∧ StrSpec (U := U) (O := O) strP ∧ ReprSpec W (reprP W) ∧ NextSpec (next W) ∧ IsChildSpec isChild ∧ IsDirSpec isDir ∧
  Only (IsFileSteps (U := U) (O := O)) isFile ∧ Only (ExistsSteps (U := U) (O := O)) exists_ ∧ Only (LinkSteps (U := U) (O := O)) isSymlink
theorem paths_all : Paths := fun _ _ W => ⟨init_only W, eq_proven, hash_proven W, str_proven, repr_proven W, next_proven W, isChild_proven, isDir_proven, isFile_only, exists_only, link_only⟩
def Opens : Prop := ∀ (U O : Type) (W : PW U O), Only (ExtractSteps W) (fun a => extract W a.1 a.2) ∧ Only (OpenSteps W) (fun a => openP W a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) ∧ Only (WithSteps W) (withRead W) ∧
  Only (ReadTextSteps W) (fun a => readText W a.1 a.2.1 a.2.2) ∧ Only (ReadBytesSteps W) (readBytes W)
theorem opens_all : Opens := fun _ _ W => ⟨extract_only W, open_only W, with_only W, readText_only W, readBytes_only W⟩
def Libs : Prop := ∀ (U O : Type) (W : PW U O), Only (FilenameSteps W) (filenameP W) ∧ Only (BaseSteps W) (base W) ∧ AttrsSpec W (nameP W) (suffixP W) (suffixesP W) (stemP W) ∧ Only (MatchSteps W) (fun a => matchP W a.1 a.2) ∧
  Only (GlobSteps W) (fun a => glob W a.1 a.2) ∧ RglobSpec W (rglob W) ∧ Only (RelSteps W) fun a => relativeTo W a.1 a.2.1 a.2.2.1 a.2.2.2
theorem libs_all : Libs := fun _ _ W => ⟨filename_only W, base_only W, attrs_proven W, match_only W, glob_only W, rglob_proven W, rel_only W⟩
def Walks : Prop := ∀ (U O : Type) (W : PW U O), IterdirSpec (iterdir W) ∧ Only JoinSteps (fun a => joinpath W a.1 a.2) ∧ Only (ParentSteps W) (parent W)
theorem walks_all : Walks := fun _ _ W => ⟨iterdir_proven W, join_only W, parent_only W⟩
def Tree : Prop := ∀ (U O : Type) (W : PW U O), ExistsLaw (U := U) (O := O) exists_ ∧ IterdirLaw (iterdir W) ∧ JoinLaw (joinpath W) isDir (parent W)
theorem tree_all : Tree := fun _ _ W => ⟨exists_law, iterdir_law W, join_law W⟩
def RootAll : Prop := ∀ U O : Type, RootExists (U := U) (O := O) exists_
theorem root_not : ¬RootAll := fun h => rootExists_not (h Lg T)
def PickleAll : Prop := ∀ U O : Type, PickleLaw (U := U) (O := O) stateInit getState setState
theorem pickleAll_not : ¬PickleAll := fun h => pickle_not (h Lg T)
end Zp

def zpScope : String := "TextLibs/Zp mirrors the bodies on the archive with all attributes that they use. Steps outside give any value of their type or any exception and may change everything outside. Difftest: difftest/textlibs_zippath.py. Wrong functions are in Wrong.lean. "

def zpEntries : List Entry := [
  { id := "zp-names", pyFile := "Lib/zipfile/_path/__init__.py", pyFns := ["_parents", "_ancestry", "_difference", "CompleteDirs._implied_dirs"]
    statement := "_ancestry takes the slashes from the end of a path; if nothing is left, it gives nothing, else that text and then the ancestry of its posixpath.dirname. _parents is that without the first. _difference gives the items of the first that are not in the second, in their order, and repeated ones too. _implied_dirs(names) has exactly the parents of the names, each with a slash behind it, that are no names themselves; each once, in the order in which they come first, name by name and the nearest parent first."
    source := "Lib/zipfile/_path/__init__.py:26-81, 113-116", status := .proven
    prop := ``Zp.Names, thm := some ``Zp.names_all
    notes := zpScope ++ "Texts are str. Generators are given as the lists that they yield. dirname is mirrored from Lib/posixpath.py:177-185, posixpath.split and join too (difftest). Wrong functions: ancestry_wrong, parents_wrong, difference_wrong, implied_wrong." },
  { id := "zp-state", pyFile := "Lib/zipfile/_path/__init__.py", pyFns := ["InitializedState.__init__", "InitializedState.__getstate__", "InitializedState.__setstate__"]
    statement := "__init__ keeps the arguments and keywords in _saved___init__, then gives them to ZipFile.__init__; they stay kept if that raises. __getstate__ gives them and changes nothing; without them it is an AttributeError with the name of the class. __setstate__ only calls ZipFile.__init__ with the arguments, and keeps nothing."
    source := "Lib/zipfile/_path/__init__.py:84-98", status := .proven
    prop := ``Zp.States, thm := some ``Zp.states_all
    notes := zpScope ++ "The decorator is mirrored from Lib/zipfile/_path/_functools.py:6-20. ZipFile.__init__ is a step that may change the object in any way; the class is CompleteDirs or FastLookup, so super() is ZipFile. A state that is no pair is outside. Wrong functions: stateInit_wrong, getState_wrong, setState_wrong." },
  { id := "zp-dirs", pyFile := "Lib/zipfile/_path/__init__.py", pyFns := ["CompleteDirs.namelist", "CompleteDirs._name_set", "CompleteDirs.resolve_dir", "CompleteDirs.getinfo", "CompleteDirs.make", "CompleteDirs.inject", "FastLookup.namelist", "FastLookup._namelist", "FastLookup._name_set", "FastLookup._name_set_prop"]
    statement := "CompleteDirs.namelist gives the filenames of filelist with the implied directories behind them, anew each time; FastLookup gives the list in _namelist, which it makes the first time in that way and keeps. _name_set is the set of what namelist of the object's class gives; FastLookup keeps it in _name_set_prop. resolve_dir gives the name with a slash if that is in the set and the name is not, else the name. getinfo gives the entry of the name in NameToInfo; without one, for a name that ends in a slash and is in the set, a new ZipInfo of that name, else a KeyError with the repr of the name. make gives a CompleteDirs back as it is; another archive is given back itself with its class changed, to CompleteDirs if its mode has no r, else to the class asked for; anything else is the argument for a new object of that class. inject writes each implied directory, in order, with no bytes, and gives the archive."
    source := "Lib/zipfile/_path/__init__.py:113-194", status := .proven
    prop := ``Zp.Dirs, thm := some ``Zp.dirs_all
    notes := zpScope ++ "A set is a list with each name once, compared as a set. ZipFile.namelist and getinfo are mirrored (rows of Lib/zipfile/__init__.py); writestr and ZipFile.__init__ are steps that may change the archive. ZipInfo cuts a name at a NUL; the names here have none, as each entry was made by it. Of the new ZipInfo the name and external_attr 0 are in the model, the other fields are tested. Subclasses that override a method are outside. The lists that FastLookup keeps are not made again if the archive changes. Wrong functions: cNames_wrong, fNames_wrong, cSet_wrong, fSet_wrong, resolve_wrong, getInfo_wrong, make_wrong, inject_wrong." },
  { id := "zp-path", pyFile := "Lib/zipfile/_path/__init__.py", pyFns := ["Path.__init__", "Path.__eq__", "Path.__hash__", "Path.__str__", "Path.__repr__", "Path._next", "Path._is_child", "Path.is_dir", "Path.is_file", "Path.exists", "Path.is_symlink"]
    statement := "__init__ sets root to FastLookup.make(root) and at to the text. __eq__ is NotImplemented for another class, else True exactly for the same archive object and the same at; __hash__ is the hash of the pair of these. __str__ is the name of the archive, ':zipfile:' without one, joined with at unless that is empty. __repr__ has the class, and the reprs of the archive's name, or None, and of at. _next is a path of the same class on the same archive. _is_child: the dirname of the other's at without the slashes at its end is this at without them. is_dir: at is empty or ends in a slash. exists: at is in the set of names. is_file: exists, and not is_dir. is_symlink: the bits 28 to 31 of external_attr of getinfo(at) are 10; without an entry it is the KeyError."
    source := "Lib/zipfile/_path/__init__.py:207-335, 389-402, 413-419, 436-441", status := .proven
    prop := ``Zp.Paths, thm := some ``Zp.paths_all
    notes := zpScope ++ "The archive of the state is self.root, by identity; its name is a str or None. A subclass of Path has the __init__ of Path. hash of a pair is a step. external_attr is not negative and below 2**48. That is_symlink raises for a missing entry is known: gh-152762. Wrong functions: init_wrong, eq_wrong, hash_wrong, str_wrong, repr_wrong, next_wrong, isChild_wrong, isDir_wrong, isFile_wrong, exists_wrong, link_wrong." },
  { id := "zp-open", pyFile := "Lib/zipfile/_path/__init__.py", pyFns := ["_extract_text_encoding", "Path.open", "Path.read_text", "Path.read_bytes"]
    statement := "_extract_text_encoding: the encoding is the first argument or the keyword, both are a TypeError, none is None; io.text_encoding gets it with the stack level 3, on a PyPy before 7.3.19 the level 4; the other arguments come back as they are. open: a directory is an IsADirectoryError, an empty mode an IndexError; if the mode begins with r, a path that does not exist is a FileNotFoundError, both with the path. The archive opens at with the first letter of the mode and pwd. With a b in the mode the stream is given, but any argument or keyword is a ValueError, after the member was opened. Else a TextIOWrapper gets the stream, the encoding, and all other arguments and keywords. read_text finds the encoding, opens with the mode r, it and all other arguments, of which pwd is the password and mode a TypeError, reads all, and closes the stream, also after an exception; read_bytes the same with the mode rb and no arguments."
    source := "Lib/zipfile/_path/__init__.py:197-204, 337-355, 380-387", status := .proven
    prop := ``Zp.Opens, thm := some ``Zp.opens_all
    notes := zpScope ++ "The archive's open, the stream and io are steps. __exit__ gives a false value. Keywords are a list of pairs with each name once, as in Python; one named self is outside. The ValueError for wb with an encoding leaves the member that was opened: when its stream is closed by its finalizer, the archive has an empty member (seen on CPython, not in the model). Wrong functions: extract_wrong, open_wrong, readText_wrong, readBytes_wrong, with_wrong." },
  { id := "zp-lib", pyFile := "Lib/zipfile/_path/__init__.py", pyFns := ["Path._base", "Path.name", "Path.suffix", "Path.suffixes", "Path.stem", "Path.filename", "Path.match", "Path.glob", "Path.rglob", "Path.relative_to"]
    statement := "filename is pathlib.Path of the archive's name, joined with at. _base is PurePosixPath(at), for the root filename; name, suffix, suffixes and stem are its attributes of these names. match is PurePosixPath(at).match(pattern). glob: an empty pattern is a ValueError; else re.escape(at) and the translation of the pattern for the separator / are joined and compiled, and each name of namelist() that matches in full gives a path of the same class, in order. rglob is glob with '**/' in front. relative_to is posixpath.relpath of the text of the path and that of other.joinpath(*extra)."
    source := "Lib/zipfile/_path/__init__.py:357-378, 410-411, 421-434", status := .proven
    prop := ``Zp.Libs, thm := some ``Zp.libs_all
    notes := zpScope ++ "pathlib, re and posixpath.relpath are steps with any answer. The Translator is one too: it is modelled for Lib/zipfile/_path/glob.py in TextLibs/Zg, but not joined to this body. The answer of glob is taken to its end before anything else happens. other is a Path, in the same archive or in another one. Wrong functions: filename_wrong, base_wrong, attrs_wrong, match_wrong, glob_wrong, rglob_wrong, rel_wrong." },
  { id := "zp-walk", pyFile := "Lib/zipfile/_path/__init__.py", pyFns := ["Path.iterdir", "Path.joinpath", "Path.parent"]
    statement := "iterdir: a path that is no directory is a ValueError; else each name of namelist() that _is_child takes gives a path of the same class, in order. joinpath joins at and the texts with posixpath.join, and resolve_dir may put a slash behind. parent of the root is the parent of filename, an object of pathlib; else the path of the dirname of at without the slashes at its end, with a slash behind it unless it is empty."
    source := "Lib/zipfile/_path/__init__.py:404-408, 443-456", status := .proven
    prop := ``Zp.Walks, thm := some ``Zp.walks_all
    notes := zpScope ++ "The answer of iterdir is taken to its end before the archive changes; namelist() is asked once, at the call. / is the same function as joinpath (constant alias, tested). Wrong functions: iterdir_wrong, join_wrong, parent_wrong." },
  { id := "zp-law-tree", pyFile := "Lib/zipfile/_path/__init__.py", pyFns := ["Path.exists", "Path.is_dir", "Path.iterdir", "Path.joinpath", "Path.parent", "CompleteDirs._implied_dirs"]
    statement := "Let the names of an archive have only parts that are not empty; they describe a tree: its directories are the root, each begin of a name, and the names that end in a slash, its files the other names. A path other than the root that ends in a slash exists exactly if it is a directory of the tree, one that does not if it is a file. iterdir of a directory text gives exactly the directories and the files one level below, and each once if no name is there twice. joinpath of a directory text with parts gives the directory if the tree has one there and no file, else the file's path, and is_dir says which; the parent of that is the directory that holds it."
    source := "Lib/zipfile/_path/__init__.py:26-81, 113-133, 389-408, 443-456", status := .proven
    prop := ``Zp.Tree, thm := some ``Zp.tree_all
    notes := zpScope ++ "Hypotheses: each part of a name is not empty and has no slash, so no name begins with a slash or has two together; '.' and '..' are parts like others. The archive is a CompleteDirs or FastLookup, as Path makes it, and what a FastLookup has kept is what these names give. Paths and parts that are asked for are clean too; they need not be there. The laws are about the mirrored bodies themselves. Test: zp-tree in difftest/textlibs_laws.py. Wrong functions: existsLaw_wrong, iterdirLaw_wrong, joinLaw_wrong." },
  { id := "zp-root-exists", pyFile := "Lib/zipfile/_path/__init__.py", pyFns := ["Path.exists"]
    statement := "The root, for which is_dir is True, exists in every archive. False: exists() asks if the empty text is a name."
    source := "Lib/zipfile/_path/__init__.py:395-402", status := .refuted, bug := some "textlibs-zip-path-root-exists"
    prop := ``Zp.RootAll, thm := some ``Zp.root_not
    notes := zpScope ++ "Hypotheses as in zp-law-tree." },
  { id := "zp-pickle", pyFile := "Lib/zipfile/_path/__init__.py", pyFns := ["InitializedState.__setstate__"]
    statement := "What __getstate__ gives for an archive that __init__ made, __getstate__ also gives for the object that __setstate__ makes from it. False: that one has no _saved___init__."
    source := "Lib/zipfile/_path/__init__.py:90-98", status := .refuted, bug := some "textlibs-zip-path-pickle-once"
    prop := ``Zp.PickleAll, thm := some ``Zp.pickleAll_not
    notes := zpScope ++ "Assumed: ZipFile.__init__ does not touch _saved___init__." } ]
end PyLean.TextLibs

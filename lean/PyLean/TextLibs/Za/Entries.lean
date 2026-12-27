import PyLean.Registry
import PyLean.TextLibs.Za.Wrong

/-! Registry entries of Lib/zipapp.py. -/

namespace PyLean.TextLibs

open PyLean PyLean.Registry PyLean.CoreLibs.Cli PyLean.TextLibs.Tb
namespace Za
def Copies : Prop := ∀ (U A F : Type) (W : World U A F), (∀ (α : Type) (b : F → M U α), Only (MaybeSteps W b) fun a => maybeOpen W a.1 a.2 b) ∧ (Only (PrefixSteps W) fun a => writePrefix W a.1 a.2) ∧
  (Only (CopySteps W) fun a => copyArchive W a.1 a.2.1 a.2.2) ∧ Only (GetSteps W) (getInterpreter W)
theorem copies_proven : Copies := fun _ _ _ W => ⟨fun _ b => maybe_only W b, prefix_only W, copy_only W, get_only W⟩
def Creates : Prop := ∀ (U A F : Type) (W : World U A F), MainPySpec W (mainPy W) ∧ PutSpec W (put W) ∧ ∀ filter, Only (CreateSteps W filter) fun a => createArchive W a.1 a.2.1 a.2.2.1 a.2.2.2.1 filter a.2.2.2.2
theorem creates_proven : Creates := fun _ _ _ W => ⟨mainPy_proven W, put_proven W, create_only W⟩
def Mains : Prop := ∀ (U A F : Type) (W : World U A F), Only (MainSteps W) fun _ => main W
theorem mains_proven : Mains := fun _ _ _ W => main_only W
end Za

def zaScope : String := "TextLibs/Za/Body.lean mirrors the file. Opening, reading, writing and closing files, shutil.copyfileobj, os.stat and chmod, the methods of paths, hasattr, zipfile, the codec of the first line and argparse are steps: each gives any value of its type or any exception and may change everything outside. The statement has every step in its order and holds for only one function; the wrong functions are refuted in Za/Wrong.lean. Difftest: difftest/textlibs_zipapp.py. "

def zaEntries : List Entry := [
  { id := "za-copy", pyFile := "Lib/zipapp.py", pyFns := ["_maybe_open", "_write_file_prefix", "_copy_archive", "get_interpreter"]
    statement := "with _maybe_open(archive, mode) opens a text or path-like archive and closes it after the body, also after an exception, where an exception of closing is the outcome; another object is used as the file and stays open. _write_file_prefix writes nothing for None and '', else in one write '#!', the encoded interpreter and a line end. _copy_archive reads 2 bytes of the source, and the line to its end if they are '#!'; then it opens the target, writes the first line, then the 2 bytes if they were not '#!', else b'', and copies the rest; at the end, with an interpreter and a target that is a path, the mode of the target gets the bit 0o100. get_interpreter gives None if the first 2 bytes are not '#!', else the rest of the line without the bytes 9 to 13 and 32 at its ends, decoded."
    source := "Lib/zipapp.py:38-73, 175-178", status := .proven
    prop := ``Za.Copies, thm := some ``Za.copies_proven
    notes := zaScope ++ "The context manager is a function of the body of its with statement. Wrong functions: maybe_wrong, prefix_wrong, copy_wrong, get_wrong." },
  { id := "za-first-line", pyFile := "Lib/zipapp.py", pyFns := ["_write_file_prefix", "_copy_archive", "get_interpreter"]
    statement := "For files in memory and an interpreter that is not empty and has no line end: the copy is '#!', the interpreter, a line end, and the archive without its first line, if that started with '#!'; without an interpreter the copy is only that rest. The copy without its first line is that rest again, and get_interpreter of the copy gives the interpreter without blanks at its ends."
    source := "Lib/zipapp.py:46-73, 175-178", status := .proven
    prop := ``Za.FirstLine, thm := some ``Za.first_line
    notes := zaScope ++ "Reads give all the bytes that are asked for, and the interpreter is encoded as it is. An archive whose first line has no end has no rest." },
  { id := "za-create", pyFile := "Lib/zipapp.py", pyFns := ["create_archive"]
    statement := "A source with read and readline, or a path to a file, goes to _copy_archive with target and interpreter; filter, main and compressed are not looked at. Else ZipAppError 'Source does not exist', 'Cannot specify entry point if the source has __main__.py' or 'Archive has no entry point', in this order; then main must be module:function, cut at the first colon, both identifiers with dots between them, or ZipAppError 'Invalid entry point: ' and main. The target is source with .pyz for None, itself if it has write, else a path. The files under source, sorted, are asked for before the target is opened, each with its path from the source, and those the filter refuses are left out; a target equal to one of them is ZipAppError. Then the target is opened, gets the first line, and a zip file, deflated if compressed, with the files under their paths with slashes and the generated __main__.py last; the zip file and an opened target are closed in any case. At the end, with an interpreter and a target without write, its mode gets the bit 0o100."
    source := "Lib/zipapp.py:76-172", status := .proven
    prop := ``Za.Creates, thm := some ``Za.creates_proven
    notes := zaScope ++ "sorted(source.rglob('*')) is one step, and isidentifier any function of a text. The dict of files is a list of pairs with the update stated by PutSpec; a target that cannot be hashed is out of scope. Wrong functions: create_wrong, mainPy_wrong." },
  { id := "za-main", pyFile := "Lib/zipapp.py", pyFns := ["main"]
    statement := "main declares --output, --python, --main, --compress, --info and source with their help texts and parses the arguments. With --info it raises SystemExit 'Can only get info for an archive file' if source is no file, else prints 'Interpreter: ' and what get_interpreter gives, '<none>' for None and '', and exits with 0. Else, if source is a file, it raises SystemExit 'In-place editing of archives is not supported' without an output or with one that exists and is the same file, and 'Cannot change the main function when copying' with a main that is not empty. Then it calls create_archive with source, output, interpreter, main and compressed, without a filter."
    source := "Lib/zipapp.py:181-227", status := .proven
    prop := ``Za.Mains, thm := some ``Za.mains_proven
    notes := zaScope ++ "ArgumentParser(), the six add_argument calls with all that is passed to them, and parse_args are one step. Wrong functions: main_wrong." }
]
end PyLean.TextLibs

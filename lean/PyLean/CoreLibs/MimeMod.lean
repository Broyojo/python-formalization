import PyLean.Registry
import PyLean.CoreLibs.MimeMod.Rows
import PyLean.CoreLibs.MimeMod.Laws
import PyLean.CoreLibs.MimeMod.Tables
import PyLean.CoreLibs.MimeMod.Args

/-! Registry for Lib/mimetypes.py, CPython 3.15.2. -/

namespace PyLean.CoreLibs.MimeMod

open PyLean.Registry

private def scope : String :=
  "Exact, and no other function has this outcome. The calls into os, urllib.parse, warnings, open and the files are any functions of the state: they may change every object and every global of the module, and raise; the first exception ends the call. Scope limits: types, extensions and paths are str, strict is a bool; the tables are dicts of str, and the methods those of MimeTypes; a dict of an object is changed, not replaced; no Windows registry; filenames, files and knownfiles are lists or tuples of str, and knownfiles is not changed in place while init(None) goes through it; the passes of the suffix loop and the lines of a file are bounded by a parameter. difftest/corelibs_mimetypes_diff.py runs scripted ones, which log every call."
private def module_ : String := "First, if _db is None, init(), whose exceptions pass; then on the object that _db is by then: "

def entries : List Entry := [
  { id := "mimetypes-add-type", pyFile := "Lib/mimetypes.py"
    pyFns := ["MimeTypes.add_type"]
    statement := "An extension that is not empty and does not begin with a dot gives the DeprecationWarning 'Using undotted extensions is deprecated and will raise a ValueError in Python 3.16', which may raise. Then, if the type is not empty: the extension has the type in the table for strict, in place of an older one, and is put at the end of the list of the type there, if it is not in it. The other tables stay as they are. Four wrong functions are refuted (no warning; the other table; an empty type kept; the extension taken from the list of its old type)."
    source := "Lib/mimetypes.py:89-118", status := .proven
    prop := ``AddTypeRow, thm := some ``addTypeRow_proven, notes := scope },
  { id := "mimetypes-add-law", pyFile := "Lib/mimetypes.py"
    pyFns := ["MimeTypes.add_type"]
    statement := "For every object: after add_type the extension has the type and is in the list of the type; every other extension keeps its type; no list loses an extension; and if each extension was in the list of its type before, it is so again. An object without entries is so, and then every object that add_type has made."
    source := "Lib/mimetypes.py:113-118", status := .proven
    prop := ``AddLaw, thm := some ``addLaw_proven, notes := "" },
  { id := "mimetypes-guess-law", pyFile := "Lib/mimetypes.py"
    pyFns := ["MimeTypes._guess_file_type", "MimeTypes.guess_all_extensions"]
    statement := "For an object in which each extension is in the list of its type (mimetypes-add-law), and a type in lower case: if the type was guessed for an extension, guess_all_extensions of the type, with the same strict, has this extension in lower case."
    source := "Lib/mimetypes.py:198-227", status := .proven
    prop := ``GuessLaw, thm := some ``guessLaw_proven, notes := "The look-up is that of :198-208. Types that are not in lower case cannot be found: gh-83622." },
  { id := "mimetypes-extensions-law", pyFile := "Lib/mimetypes.py"
    pyFns := []
    statement := "The converse, which the docs state: every extension that guess_all_extensions gives for a type is mapped to this type by guess_type. False: after add_type('text/plain', '.txt') and add_type('a/b', '.txt') the extensions of text/plain have '.txt', whose type is a/b."
    source := "Lib/mimetypes.py:115-118,222", status := .refuted, bug := some "corelibs-mimetypes-stale-extension"
    prop := ``ExtensionsLaw, thm := some ``extensionsLaw_refuted, notes := "bugs/corelibs-mimetypes-stale-extension.yaml, a duplicate of gh-164133" },
  { id := "mimetypes-guess-path", pyFile := "Lib/mimetypes.py"
    pyFns := ["MimeTypes._guess_file_type"]
    statement := "The path is split. As long as the extension in lower case is in suffix_map, its text there takes the place of the extension, and the path is split again. If the extension, as it is, is in encodings_map, that is the encoding, and the rest is split once more. The type is that of the extension in lower case: the standard one, else, if strict is false, the other one, else None. Five wrong functions are refuted (the encoding in lower case; no last split; always strict; the path in lower case; no suffix_map)."
    source := "Lib/mimetypes.py:188-208", status := .proven
    prop := ``GuessPathRow, thm := some ``guessPathRow_proven, notes := "The number of passes of the loop is bounded by a parameter: a suffix_map like {'.a': '.a'} never ends. " ++ scope },
  { id := "mimetypes-guess-file-type", pyFile := "Lib/mimetypes.py"
    pyFns := ["MimeTypes.guess_file_type"]
    statement := "os.fsdecode of the path, without the drive of os.path.splitdrive, then _guess_file_type with os.path.splitext. Three wrong functions are refuted (the drive kept; posixpath.splitext; os.fspath)."
    source := "Lib/mimetypes.py:176-186", status := .proven
    prop := ``GuessFileRow, thm := some ``guessFileRow_proven, notes := scope },
  { id := "mimetypes-guess-type", pyFile := "Lib/mimetypes.py"
    pyFns := ["MimeTypes.guess_type"]
    statement := "os.fspath, then urlparse. Without a scheme, or with one of one letter, a drive, the outcome of guess_file_type for the whole text. For `data`: (None, None) without a comma; else the type is what is before the first comma, up to the first semicolon there; text/plain if this has a `=` or no `/`; the encoding is None. For another scheme _guess_file_type of the path of the URL with posixpath.splitext. Four wrong functions are refuted (a drive as a scheme; data: as a file; the whole URL as the path; never a URL)."
    source := "Lib/mimetypes.py:120-174", status := .proven
    prop := ``GuessTypeRow, thm := some ``guessTypeRow_proven, notes := scope },
  { id := "mimetypes-guess-all-extensions", pyFile := "Lib/mimetypes.py"
    pyFns := ["MimeTypes.guess_all_extensions"]
    statement := "For the type in lower case: the standard extensions in the order in which they were added; if strict is false, then the others that are not among them, each once. Nothing changes. Three wrong functions are refuted (the type as it is; always strict; one twice)."
    source := "Lib/mimetypes.py:210-227", status := .proven
    prop := ``GuessAllRow, thm := some ``guessAllRow_proven, notes := scope },
  { id := "mimetypes-guess-extension", pyFile := "Lib/mimetypes.py"
    pyFns := ["MimeTypes.guess_extension"]
    statement := "The first of guess_all_extensions, None if there is none. Three wrong functions are refuted (the last; always strict; an exception for none)."
    source := "Lib/mimetypes.py:229-245", status := .proven
    prop := ``GuessExtRow, thm := some ``guessExtRow_proven, notes := scope },
  { id := "mimetypes-readfp", pyFile := "Lib/mimetypes.py"
    pyFns := ["MimeTypes.readfp"]
    statement := "readline() again and again, up to an empty line, the end. Of each line the words up to the first that begins with `#`: the first is a type, and add_type is called for it with each of the others, a dot before it, in order. Exceptions pass; what was added stays. Four wrong functions are refuted (a comment only at the beginning; no dot; the end at a blank line; always strict)."
    source := "Lib/mimetypes.py:258-276", status := .proven
    prop := ``ReadfpRow, thm := some ``readfpRow_proven, notes := "str.split is a parameter whose words are not empty; the number of lines is bounded by a parameter. " ++ scope },
  { id := "mimetypes-read", pyFile := "Lib/mimetypes.py"
    pyFns := ["MimeTypes.read"]
    statement := "The file is opened, readfp called, and the file closed, also after an exception, an exception of the closing taking its place. Exceptions pass. Four wrong functions are refuted (not closed after an exception; never closed; always strict; an OSError caught)."
    source := "Lib/mimetypes.py:247-256", status := .proven
    prop := ``ReadRow, thm := some ``readRow_proven, notes := "The arguments of open, UTF-8 with surrogateescape, are checked by the difftest. " ++ scope },
  { id := "mimetypes-init-object", pyFile := "Lib/mimetypes.py"
    pyFns := ["MimeTypes.__init__"]
    statement := "init() if the module is not inited. Then copies of the default suffix and encoding tables; add_type for each default type, then for each common one, as not strict; then read for each file name with strict. Four wrong functions are refuted (no init(); the files always strict; no files; knownfiles read too)."
    source := "Lib/mimetypes.py:75-87", status := .proven
    prop := ``ConstructRow, thm := some ``constructRow_proven, notes := scope },
  { id := "mimetypes-init", pyFile := "Lib/mimetypes.py"
    pyFns := ["init"]
    statement := "inited becomes True first. With files, and an object in _db, the files are read into this object. Else a new object is made, and knownfiles, as they are after that, and then the files, are read into it. Only files that os.path.isfile finds are read, in order. Then the four names are bound to the dicts of the object, and _db to the object; after an exception neither is. Five wrong functions are refuted (None as no files; always a new object; every file read; the names not bound; _db lost after an exception)."
    source := "Lib/mimetypes.py:413-441", status := .proven
    prop := ``InitRow, thm := some ``initRow_proven, notes := "Another limit: knownfiles is not changed in place while init(None) goes through it. " ++ scope },
  { id := "mimetypes-module-guess-type", pyFile := "Lib/mimetypes.py"
    pyFns := ["guess_type"]
    statement := module_ ++ "the outcome of its guess_type(url, strict). Four wrong functions are refuted (init() always; init() by `inited`; always strict; guess_file_type)."
    source := "Lib/mimetypes.py:330-350", status := .proven
    prop := ``MGuessTypeRow, thm := some ``mGuessTypeRow_proven, notes := scope },
  { id := "mimetypes-module-guess-file-type", pyFile := "Lib/mimetypes.py"
    pyFns := ["guess_file_type"]
    statement := module_ ++ "the outcome of its guess_file_type(path, strict=strict). Four wrong functions are refuted (init() always; init() by `inited`; always strict; guess_type)."
    source := "Lib/mimetypes.py:353-360", status := .proven
    prop := ``MGuessFileRow, thm := some ``mGuessFileRow_proven, notes := scope },
  { id := "mimetypes-module-guess-all-extensions", pyFile := "Lib/mimetypes.py"
    pyFns := ["guess_all_extensions"]
    statement := module_ ++ "the outcome of its guess_all_extensions(type, strict). Three wrong functions are refuted (init() always; init() by `inited`; always strict)."
    source := "Lib/mimetypes.py:363-378", status := .proven
    prop := ``MGuessAllRow, thm := some ``mGuessAllRow_proven, notes := scope },
  { id := "mimetypes-module-guess-extension", pyFile := "Lib/mimetypes.py"
    pyFns := ["guess_extension"]
    statement := module_ ++ "the outcome of its guess_extension(type, strict). Three wrong functions are refuted (init() always; init() by `inited`; always strict)."
    source := "Lib/mimetypes.py:380-394", status := .proven
    prop := ``MGuessExtRow, thm := some ``mGuessExtRow_proven, notes := scope },
  { id := "mimetypes-module-add-type", pyFile := "Lib/mimetypes.py"
    pyFns := ["add_type"]
    statement := module_ ++ "the outcome of its add_type(type, ext, strict). Three wrong functions are refuted (init() always; never; always strict)."
    source := "Lib/mimetypes.py:396-410", status := .proven
    prop := ``MAddTypeRow, thm := some ``mAddTypeRow_proven, notes := scope },
  { id := "mimetypes-read-mime-types", pyFile := "Lib/mimetypes.py"
    pyFns := ["read_mime_types"]
    statement := "None for an OSError of opening the file. Else a new object is made, with init() if the module is not inited, and readfp reads the file into it as strict; the result is its table of standard types, the same dict; the file is closed in every case. Other exceptions pass, also an OSError of the reading. Four wrong functions are refuted (every exception of the opening caught; an OSError of the reading caught; the object in _db; the file left open)."
    source := "Lib/mimetypes.py:444-452", status := .proven
    prop := ``ReadMimeTypesRow, thm := some ``readMimeTypesRow_proven, notes := "The result is given as the number of the object whose types_map[True] it is. The arguments of open, UTF-8, are checked by the difftest. " ++ scope },
  { id := "mimetypes-main", pyFile := "Lib/mimetypes.py"
    pyFns := ["_main"]
    statement := "For the options that _parse_args gives, a line for each type, in order. With --extension the guess_extension of it, or 'error: unknown type ' and the type if there is none or it is empty. Else, for its guess_type, 'type: ', the type, ' encoding: ' and the encoding or None; 'error: media type unknown for ' and the text if there is no type or it is empty. strict is the opposite of --lenient. Exceptions pass. Three wrong functions are refuted (lenient as strict; the other question; the first type only)."
    source := "Lib/mimetypes.py:740-760", status := .proven
    prop := ``MainRow, thm := some ``mainRow_proven, notes := "_parse_args is a parameter; mimetypes-parse-args says what it does. " ++ scope },
  { id := "mimetypes-default-types", pyFile := "Lib/mimetypes.py"
    pyFns := ["_default_mime_types"]
    statement := "Four new dicts are made, with the items of the four displays in their order, and each is bound to two global names: suffix_map and _suffix_map_default, encodings_map and _encodings_map_default, types_map and _types_map_default, common_types and _common_types_default. No other dict changes, and nothing else. Exact, and no other function has this outcome. Four wrong functions are refuted (copies for the names without _default; the old dicts filled again; standard and common types exchanged; only the names with _default set)."
    source := "Lib/mimetypes.py:455-713", status := .proven
    prop := ``DefaultRow, thm := some ``defaultRow_proven, notes := "A dict is a number that stands for its items in the state; the four tables are those of the source, compared with the interpreter by difftest/corelibs_cliargs_diff.py, which also sees which names share a dict." },
  { id := "mimetypes-tables-law", pyFile := "Lib/mimetypes.py"
    pyFns := ["_default_mime_types"]
    statement := "In the default tables every key is a dot and at least one other character, without a further dot or a slash, in lower case but for .Z. No key comes twice, in one table or in two, but for .gz, which is an encoding and has the type application/gzip. Every type is a type and a subtype in lower case, without parameters. Every suffix stands for the extension of a standard type followed by the extension of an encoding."
    source := "Lib/mimetypes.py:461-713", status := .proven
    prop := ``TablesLaw, thm := some ``tablesLaw_proven, notes := "What the rest of the module needs of the tables: a key with an upper-case letter would never be found by the types, and a suffix without its two parts would give no guess." },
  { id := "mimetypes-known-law", pyFile := "Lib/mimetypes.py"
    pyFns := ["_default_mime_types", "MimeTypes._guess_file_type"]
    statement := "For an object with the default tables and a path that splits into a base and an extension whose lower case is in them: _guess_file_type gives the type of the table, for one of the common types only if strict is false, and no encoding. If the path has the extension of an encoding after such an extension, the type and that encoding. An extension that is itself an encoding, as .gz is, is not one of the first case."
    source := "Lib/mimetypes.py:188-208 and 461-713", status := .proven
    prop := ``KnownLaw, thm := some ``knownLaw_proven, notes := "splitext is any function that gives these parts without an effect; str.lower any function. The passes of the suffix loop are bounded by a parameter that is at least 1." },
  { id := "mimetypes-parse-args", pyFile := "Lib/mimetypes.py"
    pyFns := ["_parse_args"]
    statement := "The parser with -e/--extension and -l/--lenient, which are False unless given, and at least one `type`, gets the arguments, sys.argv[1:] for None. For -h the help is printed and SystemExit(0) raised, for wrong arguments the usage and the message are printed and SystemExit(2) raised; else the outcome is the namespace and the help text, which is made after the parsing. Exceptions of these calls pass. Exact, and no other function has this outcome. Five wrong functions are refuted (the options exchanged; lenient from the start; no type allowed; the help text made first; sys.argv for an empty list)."
    source := "Lib/mimetypes.py:719-737", status := .proven
    prop := ``Cli.ParseArgsRow, thm := some ``Cli.parseArgsRow_proven, notes := "parse_args is the model of Lib/argparse.py in Cli/Argparse.lean, with nargs='+' for the positional (MimeMod/Args.lean); its loop always ends (parsePlus_total). Its limits: prefix -, no @file arguments, no subparsers, nothing deprecated; gettext gives the English messages; int(), float(), the digits of \\d and the suggestion of difflib are parameters. The texts of the usage and the help are made by operations of the world. difftest/corelibs_cliargs_diff.py records runs of the real argparse, and compares the parser." },
  { id := "mimetypes-parse-args-law", pyFile := "Lib/mimetypes.py"
    pyFns := ["_parse_args"]
    statement := "After any of the options -e and -l and then `--`, every further argument is a type, whatever it looks like, if there is at least one. Without `--` the same holds if none of them begins with a dash, but for the dash alone. Without any type the error is 'the following arguments are required: type'."
    source := "Lib/mimetypes.py:719-737", status := .proven
    prop := ``Cli.NamespaceLaw, thm := some ``Cli.namespaceLaw_proven, notes := "For the options in the order -e, -l, each at most once." }]
end PyLean.CoreLibs.MimeMod

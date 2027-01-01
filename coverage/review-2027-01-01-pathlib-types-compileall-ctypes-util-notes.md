# revVB: pathlib/types.py, compileall.py, ctypes/util.py (59 rows: 56 FAITHFUL, 3 HOLLOW)

## HOLLOW
- _JoinablePath.anchor (:114), _JoinablePath.parts (:187), entry pathtypes-parts. Input: every path. The notes say "The parser is read of p before S(p) is asked, but in parent after it". In anchor and parts `_explode_path(vfspath(self), self.parser.split)` asks vfspath first (run with a logging subclass: vfspath, parser). The Lean law (ptyAll) is right.
  Mend: "... in name, suffix, stem, suffixes and parents; in anchor, parts and parent after it". (suffix, stem and suffixes read name, not S(p).) Text only.
- _JoinablePath.relative_to (:237), entry pathtypes-relative. Input: P('/a/b').relative_to(PurePosixPath('/a')), P a subclass of _JoinablePath. CPython: TypeError 'can only concatenate tuple (not "_PathParents") to tuple', with and without walk_up. ptyTuple gives NOT THE SHAPE. PurePath is registered as a _JoinablePath (:474), and its parents is a documented sequence, so this is a usual argument.
  Mend: for an other.parents that is no tuple, the TypeError with the name of its type (a list gives the same text with "list"); a parts of p that is no tuple may stay outside. This is a judgement on the scope rule: the entry names the limit and the TypeError.

## Notes, not HOLLOW
- walk(): a path that is itself a tuple (a subclass of _ReadablePath and tuple) is yielded as it is (:348). The entry does not name it.
- copy_into(): ptyOverDiv gives a TypeError for two numbers, where 4 / 2 works; a name that is an int is outside by its documentation, but the model does not say NOT THE SHAPE.
- compile_file(): a stripdir equal to fullname is the TypeError "join() missing 1 required positional argument: 'a'". The law leaves it to os.path.join() without arguments; a sentence would help.
- main(): a blank line in the -i file adds the name '' (listing '' fails, exit status stays 0). Right in the law, not said.
- `__exit__()` that gives something true is excluded by all three frames; right for files, pools and Popen.
- top_down as an object of the outside: named and exotic, allowed. read(16), the length hint of keys() and an object's `//` do not touch these 59 rows.

## Exclusions of ctypes/util.py (16): all hold
The conditions at :8, :136, :174, :183, :265, :306 and :340 are what the notes say. On Linux (3.15.2) none of _get_build_version, find_msvcrt, _get_module_filename, _get_module_handles, _is_wasm, _num_version, _findLib_crle exists; dllist is that of _ctypes, and find_library and _get_soname are the modelled bodies (:439, :284).

## Possible CPython bugs
- compile_dir('src/', ddir='/X') (also `-d /X src/`): the trailing slash makes the last part of stripdir empty, so no file matches; co_filename is '/X/src/a.py', and '/X/a.py' for 'src'. With an absolute dir ddir is lost altogether (os.path.join drops it). A message "The stripdir path ... is not a valid prefix" is printed unless quiet >= 2. Run on 3.15.2; the code is unchanged on today's main (read, not run). Searches "compileall ddir", "compileall stripdir", "compile_dir ddir": only gh-82896 and gh-83950 (closed, another defect).
- compile_file(f, optimize=[], force=True): UnboundLocalError for 'ok'. The author's sentence is true, also that it gives True without force. The same lines are on main.
- _JoinablePath.relative_to(PurePath): the TypeError above; private API; same lines on main.
- Main has a new header check in compile_file (16 bytes, PEP 552), so the 12-byte rule holds for 3.15 only.

## Run on 3.15.2
with_suffix/with_name/with_stem texts, relative_to texts, eager iter() of scandir, constant bodies, compile_file with [], bytes, duplicates and quiet 0/1/2, _walk_dir, main with --hardlink-dupes and -i, the Linux functions with 'c', b'c', None and ''.

## Not checked
No build, audit or difftest was run. Proof terms were not checked: the definitions, laws and English were read, and the shared helpers (loop, For, MethK, repr, comparison tables) only sampled. Wrong-function files were not read one by one. The pool path of compile_dir, the walk with a live consumer, and the nt/darwin/aix branches of test() were read, not run.

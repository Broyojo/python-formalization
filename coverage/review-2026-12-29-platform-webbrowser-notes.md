# Review BM: Lib/platform.py (30 rows), Lib/webbrowser.py (27 rows), branch next20land

## HOLLOW
- platform-syscmd-ver, platform-main: Xs.inM (Xs/Handler.lean:231) gives NOT THE SHAPE for a dict, bytes, a bytearray or a float on the right of `in`; not named. Sysv.lean:46 already has the text for a float.
- webbrowser-unix (_invoke): intE (Ft/Base.lean:116) gives NOT THE SHAPE for a text with a character from 128 on; not named here, but named in the platform entries.
- webbrowser-standard: PROGRAMFILES(x86) is looked up by its exact name; os.environ on Windows folds case (Lib/os.py:804-808). Shown with os._Environ and str.upper as encodekey, not on Windows.

## Sentences to add or mend
- webbrowser-x-browsers: "konqueror (when kfm is not looked for)" is wrong. Say: "kfm, or konqueror when kfm is not there, both before epiphany". The law is right.
- platform-uname: "When none of the five is true" is wrong for the AttributeError case: there sys.platform is true and the other sources are asked all the same (seen on 3.15.2). Say: "When os.uname is missing or none of its values is true".
- webbrowser-unix: "Limit: no digits or letters beyond ASCII in an autoraise that is a text."
- webbrowser-standard: "Limit: os.environ has its names as the source writes them; Windows has them in capitals."
- webbrowser-x-browsers: "the split of an object gives a list or tuple of texts", which only hostFrame has. os.getenv gives a text, so I did not count it.
- platform-syscmd-ver, platform-main: "what stands on the right of in is no dict, no bytes object and no float", if it is not modelled.
- platform-machine-win32: list() would ask an object for a length hint, as platform-ios-ver says.
- platform-wmi-query: a key that is an instance of a subclass of str is compared by its text.

## The limits of the authors
- _tryorder, _browsers, texts of sys.platform and os.environ, capital sigma: in webFrame. ASCII for int(): in the platform entries that use int(). raise_opts: in webbrowser-unix.
- None of them leaves out a common case, except the names of os.environ on Windows.

## Run on 3.15.2 (stand-ins only)
- slices and indices of uname_result; _make and ios_ver with wrong numbers of members and things that cannot be iterated; _syscmd_ver and _main with a dict, bytes, a float; _invoke with 14 values of autoraise; __getattr__; libc_ver on 19 byte texts and 4 chunk sizes; uname without os.uname.
- The two long scripts of MacOSXOSAScript.open were compared with the source by a program: equal.
- A run of register_X_browsers stopped at a stand-in that I had made too small; that row rests on reading.

## Not checked line by line
- The proofs of the _iff lemmas and the build; no Lean and no difftest was run. My wrong functions were judged by reading the laws, not refuted in Lean.
- Helpers of other modules: unicodeRepr, utf8Decode, cutUtf8, keyEq, cmpM, joinS, the copy of the state in withM.
- HostWrong.lean and WebWrong.lean: the laws, and the comments of the wrong functions; not each instance.
- The difftests were read for reach: _invoke gets only ASCII texts for autoraise, _syscmd_ver and _main get no dict or bytes, and the environ is a plain dict with PROGRAMFILES(x86). So none can show the four rows above.

## Patterns
- Each law is an iff with its mirror: a wrong function passes only where the mirror is wrong or gives NOT THE SHAPE. A scan for raise badShape in shared helpers (inM, intE) against the entries that use them finds these rows.
- The limits stand in two shared frames; a limit of a helper has to be in the frame of each module that uses it.

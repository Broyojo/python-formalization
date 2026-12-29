# Notes, review revAI (75 rows)

## Sentences to add or to correct in the English
- pydoc-topics (Helper.list): "A text that the memory does not hold is left out; a count of blanks outside Py_ssize_t is an OverflowError, and which of its two texts comes is an input." Now neither is said. HOLLOW for the first.
- pydoc-topics (Helper.listmodules): limit the names of a scan to texts and None, or state the TypeError for a true int or bool. HOLLOW.
- pydoc-topics: the difftest of listmodules does not find this; its scans should give 5 and True as names, which the entry admits.
- pydoc-cli: "is only tested" for the new list of _get_revised_path and for sys.path staying the same list has to become a conjunct. Both rows HOLLOW.
- pydoc-helper (_introdoc): the English says that textwrap.dedent gets the text, and the notes call dedent a call of the outside. The proposition has no such call: it states the final text. Correct the English.
- unicodeobj-codec-utf32-encode-std-handlers: "for any other number, where the text is big-endian" is wrong for negative numbers such as -5, whose text is little-endian. The proposition is right.
- _PyUnicode_EncodeUTF32: the TypeError for an object that is no str is only in the entries of the callers (utf32EncodeArg). Name one of them in the row or state it.

## Limits that were asked about
- Equal huge ints as one object (pydoc-render), the text of a KeyError (pydoc-topics) and the HTML methods that give texts (pydoc-url) are all in the entries. None leaves out a common case.

## Checked against 3.15.2 (three short scripts, nothing left there)
- utf_16/utf_32 encoders for six byte orders and seven handlers, ex decoders, escape decoders, charmap, charmap_build, encode with None.
- Error texts of % for bad titles, 80 // 0, the widths of HTMLDoc.section, the text of _introdoc (only without PYTHON_BASIC_REPL), listmodules with odd names, apropos with odd names and descriptions, the port in ServerThread.ready, quit on a server that is None or an int, the TypeError of _url_handler.

## Patterns
- A value that is tested, sliced and then asked for a method: the first operation decides the error. Only listmodules had it wrong; apropos and the search page have the right text.
- The state has values and no identity, so .copy() and slice assignment cannot be seen. The same gap will be in each function that changes a list in place.
- The memory limit is written for pydoc-html-parts and the codecs, and is missing for list.

## Security
- The style sheet branch of _url_handler joins the request to a directory without a check of where the file is; the entry says that nothing is said of what a request may reach.

## Not checked line by line
- The proofs (.proven is taken from the registry), and no Lean, build or difftest was run.
- Most bodies of the wrong functions: headings and laws only. The long help text of cli and the text of the navigation bar were compared by eye.
- difftest/textlibs_pydoc.py: only the generators of about ten operations were read. Those run the real functions; no input there is computed with the source's own expression.

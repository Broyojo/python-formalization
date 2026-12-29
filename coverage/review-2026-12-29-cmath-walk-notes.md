# Review revAM: cmath (21), os (9), pydoc (4): 32 FAITHFUL, 2 HOLLOW (walk, popen)

## Limits that the English lacks
- os-popen (HOLLOW, popen): "a mode of a subclass of tuple, such as a namedtuple, is not covered" (or ask isinstance(mode, tuple)).
- os-walk (HOLLOW, walk): "a path is no tuple and of no subclass of tuple: what + or fspath gives is not asked for it". The words "a path is a text or an object" let a namedtuple in.
- os-walk (fwalk): "nothing but _fwalk and fwalk changes the stack". The sweep takes as many members as there were at its begin; a close that puts a member on the stack (reached by gi_frame.f_locals, run) is swept too by CPython. Not held against the row: the statement lets the caller change only the lists that it got.
- os-walk: "isinstance(top, bytes) gives True or False" for fwalk. The entry says "isbytes is a bool and the stack has members of the three kinds, as fwalk makes them", which covers _fwalk; for fwalk the sentence is only implied, and the law takes the truth of the answer once, while the source asks it for each entry. The real isinstance gives a bool.
- os-walk: follow_symlinks and dir_fd of fwalk are keyword-only; not said.
- pydoc-topics (listmodules, listkeywords and the like): self.list gets the keys of a dict (a view), told here as a list.
- pydoc-topics (list): a very large number of columns is a loop without a practical end in CPython.

## The four rows that count already
- _wrap_close.close: still right. (), (1,), bytes, a list, a dict, a text and None as code give the TypeError of << with these type names (run).
- TextDoc.formattree: still right. A StopIteration of classname for a base is the RuntimeError (run); one for the class itself goes on.
- TextDoc.docclass: still right by reading. map ends the bases at a StopIteration; the generator of the built-in subclasses makes it a RuntimeError; mro, tags and the list comprehension let it go on.
- _url_handler: still right by reading. Only html.escape for the lines of an error stands in a generator; format_exception_only is asked outside of it.

## Checked
- cmath: all 11 tables, 49 cells each, by a script against the source; the rules of CmathLaw.lean written again in Python against 528 real calls with a part that is not finite (signs of zeros included, NaN only as NaN): no difference. log with bases, the errors and the constants were run.
- The formulas for finite z were compared with the source by eye, term by term, thresholds included.
- os and pydoc: about 60 calls on 3.15.2 for the mended defects and for subclasses.
- difftest: the arguments of the C library calls come from the model; no input is computed in Python with an expression of the source.

## Patterns
- An object stands for each value that is no None, bool, int, text, list, tuple or dict. Each isinstance and each % in a body has to be asked for it, or the subclass has to be out. The last review found this for str and int; it is left for tuple.

## Not checked line by line
- the proofs (iff lemmas); .proven is taken from the registry
- _Py_c_quot, which log uses and which has its own entry; the clinic file
- of the changes in docclass only the hunks, not the whole law; the wrong functions by headings
- junctions and the Windows branches from the source only
- the finite formulas were not run against a copy of the model

# Review of getargs.c (31), errors.c (4), traceback.c (2), branch next34land: 34 FAITHFUL, 3 HOLLOW

All three HOLLOW rows are false English. I found no wrong mirror, no false Lean law, and no wrong function that a law admits.

## HOLLOW
1. convertsimple (getargs-unit), two sentences.
   a. "b, h and i take an int by PyLong_AsLong() and refuse a number outside with an OverflowError: '... greater than maximum'".
      Input: "i:f" with 2**63, 2**100, -2**100, "b:f" with 2**64. Run: OverflowError 'Python int too large to convert to C long'.
      Mend: "a number that a C long cannot hold is refused by PyLong_AsLong() with its own text; one that it holds, but not the type, ...".
   b. "A failure writes no message when it has set an exception."
      Input: "y*" or "s*" with 5, "s" with '\ud800', "es" that cannot be encoded. C calls converterr() with the exception set
      (getbuffer: :1017, CONV_UNICODE), and the law says so (Wrong ... "bytes-like object"). The user does not see it: seterror() returns.
      Mend: "a message that is written beside an exception is not used by seterror(); some failures write none".
2. converttuple, convertitem (getargs-tuple): "When a call has raised, no message is written." Same mistake.
   Input: "(ii)" with a sequence whose __len__() raises (:580-586 writes '... of length 2, not -1'); the entry says this itself just before.
   For convertitem also "y*" with 5. Mend as in 1b, and say that the caller sees the exception of __len__() (run: KeyError).
   Borderline: only msgbuf differs. If text that nobody reads does not count, these two are FAITHFUL; convertsimple stays HOLLOW for 1a.

## Notes on FAITHFUL rows
- getargs-tuple: N is not defined, and differs: the warning has %T ('collections.UserList'), the message tp_name ('UserList').
- getargs-unit: the texts of O! ('must be CLASS, not N'), w*, C and es with a NUL are only in the law.
- getbuffer/convertbuffer: that errmsg is written beside the exception is only in the law.
- PyArg_VaParse: va_copy() keeps the caller's va_list where it was; not said.
- vgetargs1, new style, args NULL: the law gives 0, C reads NULL. No entry point passes it; name it in the frame.
- display_source_line: for a damaged file ('# coding: utf-8\n# \xff\n') the answer is 0 and nothing is shown for every line, since
  TextIOWrapper() runs with an exception set. "TextIOWrapper() raises" covers it; errors-syntax-text says it plainly, this entry does not.
- Citations within functions in Gta/Model.lean are 3 to 20 lines off: y begins at :1011 (not 991), s/z :1042 (1030), e :1123 (1115), O :1311
  (1303), c :953 (938), C :976 (964), the loops of converttuple() :513 and :607 (514, 610), of vgetargs1_impl() :389 (380). Ranges of whole functions are right.

## Limits of the author
- More than 8 clean-ups by nested tuples: named, C is undefined there, no ordinary format does it. Allowed.
- Memory failure: modelled, read against C, right. Allowed. _PyArg_UnpackStack(): one call of unpack_stack(). Allowed.

## Bug record getargs-type-name-cut
- True: run on 3.15.2 (49 'a' and 'é': UnicodeDecodeError; 48: TypeError). Main of today has the same lines (source read, not run).
- Status should be `new`: there is no issue, and main does not fix it. 14 more searches found no duplicate. Related, to be named:
  gh-55042 (its discussion says that a cut at N bytes can split a UTF-8 character; closed without this fix).
- Too wide: "the message, cut at 256 and the whole at 511" cannot happen; a message has at most about 115 bytes, the whole under 400.
- The recorded searches seem right, but quote-free words matter: a query passed as one argument finds nothing.

## Possible other CPython bugs
- Doc/c-api/arg.rst:441-443 says that the target of the failing unit is left untouched. "y" with a bytearray sets it to NULL (run),
  and B, H, I, k, K write before a warning that is an error (source). Documentation only; not searched for duplicates.
- One lead looks like memory safety: a format whose nested tuples need more than 8 clean-ups writes behind the list. Not developed.
- main: _PyArg_ParseStack() is gone and 'n' uses PyNumber_AsSsize_t(); the rest of :60-1415 is unchanged.

## Not checked
lake, lean, Audit, difftests; the proofs (statements read, Deep.lean skimmed). Long lines of Wrong.lean were cut. The D, f, C, O!, w* units with
Python objects were read, not run. Free-threaded, Windows, 32-bit. Main was not run. No row that already counts was reviewed.
My b.py hung once on pc (a fifo); I killed that process by PID and removed its directory in ~ by exact path.

# Rows that name only refuted entries: 14 KEEP, 86 WITHDRAW

Method: read the entries, the Lean propositions and part of the CPython source. No Lean and no CPython was run.
A wrong function named in verdicts.tsv is an argument from the statements, not a machine-checked one.
The body of the CPython function was opened for about 20 rows; for the others the model and the entries were read.

## Patterns
1. "Never crashes", "never hangs", "raises nothing", "no uninitialised byte" (bufferedio.c, dictobject.c,
   email parsers). The refutation is met by a function that always crashes, hangs or raises.
2. Twin agreement refuted by one program (all 23 _asynciomodule.c rows). The proven asynciofut entries
   speak of the Python twin only. C needs its own statements, or agreement outside the refuted case.
3. Specialised opcode against the generic one with the recursion budget spent (bytecodes.c). The statements
   look only at whether the step completes, so a step that does nothing passes. Needed: frame, stack, exits.
4. A helper used opaquely (_path_join, _path_split, readintoLoop, _bufferedreader_fill_buffer). Proven
   entries hold it on both sides or pass its answer on, so any helper satisfies them.
5. A wrapper whose callee is settled (dict_setdefault_impl, PyDict_SetDefault, PyDict_SetDefaultRef,
   _codecs__normalize_encoding_impl). One statement each about the wrapper would be enough.
6. Example runs only (get_section, get_parameter, get_msg_id, parse_message_ids, display_name).

## Why rows were kept
- An exact proven statement exists and the row did not name it: unicodeobj-jrs-split-exact,
  sequences-array-iter-extend-exact, textlibs-re-sre-validate, textlibs-email-addr-spec, pyio-buffered-read.
- Agreement with a separately written twin outside the refuted case: bytesio readline and readlines,
  scanner_call, parse_tz_str. This relies on AGENTS.md section 3 (a).
- importsys-res-simple proves the constant body of TraversableReader.files for every state.

## Least sure
- KEEP: setiter_iternext (state after the RuntimeError not stated), get_local_part (quoted and obsolete
  forms by example runs), readlines_impl, scanner_call, parse_tz_str (the last three rest on a twin).
- WITHDRAW: get_dtext, b2a_qp, set_iter, super_descr_get, from_file. Proven entries do speak of these five, but
  leave a wrong function; their reason says "apart from <id>" after the fixed opening words.

## About the data
- Column 5 of refuted-only.tsv is nearly always empty, but several functions are named by proven entries
  (get_addr_spec, get_local_part, _validate_charset, from_file, unicode_split_impl). The search behind it
  seems to miss them; the prefixes "C " and `op "..."` in pyFns are one possible cause, not checked.
- All 100 rows have a FAITHFUL review, mostly because "the counterexample runs it". That shows the
  refutation covers the function, not that anything settles what the function does.
- Rows that name one refuted entry and one thin proven entry were outside this list and may have the same gap.

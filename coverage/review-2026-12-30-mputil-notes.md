# revBW: 47 rows, 47 FAITHFUL, 0 HOLLOW

## Sentences to add (no row is HOLLOW for them)
- mputil-temp-dir, mputil-descriptors: "The assert statements of _get_base_temp_dir and close_all_fds_except are not there under -O." (modulefinder-import says this for its own)
- mputil-temp-dir: "An address that is an instance of a subclass of bytes is outside." The law gives the TypeError for an object; isinstance(address, bytes) is true in CPython, which answers True for B(b"\\0a") (run).
- mputil-finalize, mputil-after-fork, mputil-descriptors: "That an exception is being handled (sys.exception()) while sub_debug(), info() or os.close() is called in a handler is not in the law." Only print_exc() of _run_finalizers has it.
- mputil-temp-dir, mputil-descriptors: _SUN_PATH_MAX, _SUN_PATH_LEN_RESERVED and MAXFD are named as inputs; add that the module code that computes them (:138-179, :525-528) is not modelled.

## The difftest
- with_defaults (textlibs_mputil.py) names the defaults of Finalize.__call__ and _exit_function by their position, so a changed default would not be seen. The laws have the right ones (checked by identity on 3.15.2). One assert on __defaults__ would close this.
- An OrderedDict or defaultdict as kwargs of Finalize is not generated; by the frame it counts as its dict. OrderedDict(a=1) was run and is passed on as a=1.
- IntEnum, a subclass of str and a named tuple are turned into their values before the model sees them (muFrame says so). In socket and wsgiref they are objects read through Kinds. Both are accepted; the second tells more functions apart.

## Patterns
- The laws are a relational writing of the body; the parts that are computed (order of keys, of descriptors, of names; suffixes; cuts) are fixed by relations of their own.
- NOT THE SHAPE in Mu, Mf/Report, and the mended definitions: each place that I found reachable is named in its entry.

## Run on 3.15.2 (two short scripts over stdin, no temporary directory, no fork)
- texts of Finalize.__init__, __call__, __repr__; order of _run_finalizers; is_abstract_socket_namespace; identities of the defaults; dir() of None, int, bool, str against the table of Mf/Load.lean (equal); UnicodeEncodeError of four codecs; TypeErrors of maxfds; PATH_INFO of a str subclass; report, any_missing_maybe, find_all_submodules, ensure_fromlist(None), replace_paths_in_code on small real tables.
- Not run: descriptors, _close_stdin, spawnv_passfds, _exit_function, _cleanup_tests, get_logger, test(), sendfile, read_environ as a whole, error_output.

## Not checked line by line
- the proofs (..._iff) and the evaluation of the wrong functions; build, audit and the 100% of the difftests are the gate's and the author's.
- helpers taken as before: Repr, Str, PlusAt, Attempt, Or, Final, Each, LoopFrom, EqC, flat, UnpackTwo, Sorted, cutR, splitC, codeX, F64; generators of textlibs_site.py.
- in socket, wsgiref and modulefinder-import only the mended definitions, their callers in the row's statement and their wrong functions; the other parts of these rows stand on the earlier review.

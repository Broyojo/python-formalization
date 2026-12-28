# English that is wrong (the propositions are right)
- profile-handlers: "an empty stack is an IndexError, the bottom frame a ValueError". Both are TypeErrors ("'NoneType' object is not subscriptable", "cannot unpack non-iterable NoneType object"), in the model and on 3.15.2.
- profile-object, set_cmd: "without any it is an IndexError". It is a TypeError. simulate_cmd_complete without a frame (TypeError) is not mentioned.
- profile-calibrate: "for m = -1 it is a ZeroDivisionError". calibrate(-1) is ValueError('internal error: total calls = 1'), as f itself is called once. The proposition gives ZeroDivisionError only for m = -1 with a count of 0, which no real run has: say so.
- profile-calibrate: "with the bias 0" while it runs is not in the proposition (the model shows that it has no effect).
- trace-runs, cprofile-main, cprofile-methods (__exit__): claims about globaltrace, "its very dict" and "not dropped" that no proposition has; rows are HOLLOW.

# Limits to add
- profile-object, profile-runs, profile-utils, cprofile-utils, cprofile-runs, cprofile-methods, trace-runs: "A command is a text; a code object, which the main functions pass for a script, is not considered."
- profile-stats, profile-handlers: "Counts and lines have at most 4300 digits." (or model the ValueError). pstats has no such limit either.
- profile-object: "The kind of clock stands for timer, get_time and dispatcher together." Better: a conjunct on `dispatcher`, which only Diff.lean uses.
- profile-dispatch: "An IndexError has the text for tuples; for a list timer it is 'list index out of range'."
- profile-utils, cprofile-utils, cprofile-runs: "The profiler class is a parameter; that it is Profile, and that the answer is None, is asserted by the test."
- trace-update: "The dicts of self are changed in place; that they are the same objects is not said."
- trace-count: "f_lineno is an int; arg is not looked at."
- cprofile-main, cprofile-main-wrong: all seven wrong functions are refuted with the flag of profile.py; none is shown for cProfile's own body.

# Checks on the real 3.15.2
- calibrate with timers of a pair, a triple, one item, a list and a float works and has the statement's form; the difftest leaves tuples out, the statement has them, and it is right by the source.
- A timer that changes the length of its tuple: a pair first, then three items: the first two are added; one item: IndexError. The statement has both; only the recorded `real` cases keep one length, the scripted ones vary it (1 %).
- The conservation law holds for negative times, so for a clock that goes back too. It is for int times and per event only; that is written.
- trace_dispatch_*: each conjunct fails for the neighbour's body.

# Lead (ordinary bug, for the owner)
- `python -m profile -s name x.py` (also nfl): TypeError "'<' not supported between instances of 'code' and 'str'", as the command's code object is a function name in the stats. cProfile has no such entry. Not triaged beyond two searches.

# Patterns
- An outside step gets a Bool or a number where the source passes a function or arguments: setprofile, settrace, func(*args, **kw).
- "return self" is Unit and left to the test; for __enter__ and __exit__ the answer is half of the function.
- Identity: snapshot_stats' copy, main's module dict.

# Not checked line by line
- Proof scripts; the pstats definitions behind print_stats (reviewed by another); handlers of Diff.lean only skimmed; Binary64 taken as given; no difftest and no Lean run.

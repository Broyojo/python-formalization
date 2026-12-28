# Limits that the English lacks
- lsprof-timer: "that while the timer runs ..." is said of the timer, but Quiet is said of any profiler with active != 0; that the timer runs in such a state is in no proposition (call_timer is HOLLOW for it). The text 'Exception ignored while calling _lsprof timer REPR' is asserted by the test only.
- lsprof-callbacks: "the other arguments are not looked at" has no counterpart: code offset, exception and retval are not parameters. Add: "That the other arguments are not looked at is read from the source; the test passes fixed values."
- lsprof-callbacks, lsprof-enter: "The exception that is set when a call starts is put back (:371-402); this is not modelled."
- lsprof-builtins: "Every object that is not a builtin stays as it is (lsprof-callbacks)."
- lsprof-builtins: "Whether binding a descriptor raises or gives no builtin is part of the input."
- lsprof-getstats: "The types _lsprof.profiler_entry and profiler_subentry and the names of their fields are not in the statement." The test compares positions only. The sentence on the order stands in the notes; put it into the statement, as Rows gives the order of the first call, which CPython does not have.
- lsprof-switches: "sys.monitoring does not call the profiler" (World.mon and World.monitoring change only the outside; the limits name only repr and __get__). After a failed enable the callbacks registered so far stay in sys.monitoring: said by the steps only.
- lsprof-switches: "An explicit timer=None is an object like others": say what follows: every reading reports TypeError "'NoneType' object is not callable" and gives time 0 (seen on 3.15.2).
- profile-stats: "self.stats is a new dict" is not in the propositions; a snapshot that empties the old outer dict in place passes. Say it in Held (address of stats), or take the word out. "print_stats and dump_stats return None is asserted by the test" is written for cProfile only.
- cprofile-main, profile-main: "The code of a SystemExit is compared as text": sys.exit('2') passes.
- profile-runs, cprofile-methods: the limit on commands is written now; for cProfile the command goes unread to exec, so Txt loses nothing.
# The 6 excluded rows
- freeSubEntry, freeEntry, profiler_traverse, _lsprof_traverse, _lsprof_clear, _lsprof_free: only memory, references and GC, excluded by the written policy. freeEntry can drop the last reference to a code object, whose weakref callback is Python-visible; the policy covers it.
- Lead, not developed: that callback runs in clearEntries before the tree is emptied and without activeTimers, so it could call the profiler then.
# Is "row order not compared" hiding behaviour?
- No for _lsprof: the order is that of addresses and nothing promises it. It decides which of two functions with one label survives in cProfile; cprofile-snapshot says "the last one" for any order of getstats, which is right.
# Checks on 3.15.2
- A timer that calls _pystart_callback, disable, clear and __init__: ignored and three RuntimeErrors. _pythrow_callback starts a call. Code objects stay themselves. print_stats with a count of 10**4400: ValueError. repr of a line of 10**4300: ValueError. Two create_stats give two dicts.
# Not checked line by line
- Proof scripts; all wrong functions of _lsprof (definitions read in part); the pstats definitions behind print_stats (only that counts go through decR); Binary64; Diff.lean of profile; no Lean run and no difftest.
# Patterns
- A guard that is set around an outside call is invisible if the outside is typed so that it cannot use the guard.
- Two functions with one body share a model and the second one has no conjunct.

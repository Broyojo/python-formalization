# rev38C: Lib/_pyrepl/commands.py, 33 rows: 30 FAITHFUL, 3 HOLLOW

HOLLOW
- self_insert.do, insert_nl.do: r.get_arg() = -2**63-1 or -10**30 (Reader.arg is an unbounded int; M-- and 19 digits reach it).
  CPython: OverflowError, nothing inserted. Law (pcCount, pcRepeat): r.insert([]) / r.insert(''). insert_nl's sentence says
  "the empty text for a number below 1". The named limit speaks only of results too long for the memory; these are empty.
  Mend: an OverflowError branch in pcCount for ints outside Py_ssize_t, or a named limit for them. Seen texts:
  list * n: always "cannot fit 'int' into an index-sized integer"; "\n" * n: that text for -10**30, but "Python int too large to
  convert to C ssize_t" for -2**63-1, 2**63 and 10**30. I did not look for the reason; the mender has to.
- yank.do: law right, sentence "the last text that was killed" false. kill_word 'ab', kill_word 'cd', yank, yank_pop, left, yank:
  the last yank inserts 'ab'. Mend: say "the last member of r.kill_ring" only.

Notes, not HOLLOW
- interrupt.do: with Python's default SIGINT handler os.kill() itself raises KeyboardInterrupt (seen), so "All but ctrl_c give None"
  holds only when no step raises. The frame says so in general; a sentence here would help.
- perform_bracketed_paste.do: "the text without any ESC [201~" means one pass of replace(): ESC [20 + ESC [201~ + 1~ leaves
  ESC [201~ in the inserted text (seen). pcDrop has this right.
- accept.do shares the one conjunct of Command.do, backward_kill_word.do that of unix_word_rubout.do. Identical bodies, so credited,
  but AGENTS.md asks for a conjunct for each; the docstring of pcDo does not cite :457-458.
- is_kill, is_yank: the answer is that of issubclass(), a question to the outside; which classes are kill commands is not stated.
- Positive counts above 2**63 are an OverflowError too; taken as covered by the limit on memory.
- The generator never gives a count outside -1..3, so the difftest cannot see the OverflowError.
- No claimed law leans on an open row: kill_range is only a call with its arguments, and the entry says so.
- The real Reader fits the law: buffer is a list of str, arg None or int, kill_ring a list of lists, event a list of str,
  suspend() does not swallow.

CPython: no bug claimed. Today's main differs from 3.15.2 in this file (error() became debug() at the buffer ends, other texts in
invalid_key and invalid_command), so these sentences hold for 3.15.2 only.

Checked on 3.15.2 (pc): Reader with a stand-in console, all 33 rows but Command.__init__, Command.do and accept.do by themselves.
Not checked: lake build, the axiom audit, the difftest, a real terminal, real signals other than SIGINT, Windows and macOS.

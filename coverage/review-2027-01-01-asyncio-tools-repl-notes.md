# HOLLOW (1)
- tools.py:152 build_async_tree (aiotools-show). Input: `build_async_tree(result, cor_emoji=None)` or `task_emoji=None`.
  CPython 3.15.2 gives '└── None x' and '└── None root' (run on pc). ShowArgs.taskEmoji/corEmoji are `Option T`, where none is
  "left out", so an explicit None (or 0) cannot be written. No limit names this, and whFrame says that None is covered.
  Narrow: everything else in the law holds. Mend: take V and format() it, or one sentence: "the two emojis are texts; another
  object, None too, is outside" (None is on the list that is always inside, so the first way is better).

# Judgement asked for: _find_cycles
- The Lean law has a third clause (`search`): dfs satisfies the source's recursion on white keys of the graph, and the answer is
  the fold over the keys. By induction on the white keys this leaves one answer for a given order. Nothing wrong passes.
- The English says "is not stated" of this: it understates the law. Better: "for a given order it is what the search of the
  source finds". No false sentence about CPython.

# Notes, no defect
- print calls in _print_cycle_exception are logged without sys.exception(), though display_awaited_by_tasks_tree calls it in an
  except clause; the frame says the handled exception is in the log. tvHelp has a parameter for this, tvTell has not.
- _task_graph and _build_tree give defaultdicts; the English says "a dict". The frame names it only in part.
- RecursionError: the limit is named and allowed. In 3.15.2 render() uses one Python call per node, frames of coroutines
  included, so the default limit of 1000 is reached by a chain of some hundreds of tasks; the whFrame sentence "some ten
  thousands of levels" does not fit here.
- runcode: when callback() meets a SystemExit, or types.FunctionType() fails, the future never gets an answer and result() does
  not come back. The entry says that the future is told nothing, not that runcode then waits for ever.
- retries=-1: _get_awaited_by_tasks gives None (stated); build_task_table(None) is then outside (named: "a list").

# Possible CPython bugs (main read on GitHub, nothing written there)
- `python -m asyncio ps PID --retries -1` ends in TypeError "'NoneType' object is not iterable" (function called by hand on
  3.15.2 with a stand-in for get_all_awaited_by; same code on main). Low value: argparse does not check the number.
- By reading only, not run: a SystemExit in the PYTHONSTARTUP file leaves REPLThread.run, and return_code stays 0, so the code
  of sys.exit(3) is lost. __main__.py on main is the same.
- RecursionError for deep trees and chains: main has loops in the place of the recursion in _find_cycles and render, so known.

# Not checked
- No build, audit or difftest was run; the proofs were read for their statements, not step by step.
- Helper laws (Gives, On, Caught, Runs, FmtA, For, WithO's world) were read at their definitions, not reviewed anew.
- No process was attached to; no REPL was started. Wrong*.lean was skimmed. Duplicates on the CPython tracker were not searched.

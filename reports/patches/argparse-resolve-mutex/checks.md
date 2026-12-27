# Checks for the argparse resolve fix

Date: 2026-12-27. Bug record: `bugs/corelibs-argparse-resolve-mutex.yaml`.

## Recommendation: do not file this one now

The effect is one misleading error message in a rare setup. In the case of the record (the replaced option is the only one
in a required group) the fix does not help, see below.

## The fix, and why not the one from the record

3 lines in `_handle_conflict_resolve()`: also remove the action from the mutually exclusive group that has it.

- **The record suggests `action.container = self` in `MutuallyExclusiveGroup._add_action()`. That is wrong.** The group
  then calls `parser._remove_action()`, which only changes `parser._actions`. The action stays in the "options" group, and
  the help shows the old option without its name, as in `  a  h3`. In a random run, 1,457 of 13,256 parsers had a wrong help.
- `.container` is read only in `_handle_conflict_resolve()`. This fix does not change it.
- Groups in argument groups: `_mutually_exclusive_groups` is one list shared by the parser and its argument groups.
- Parents: actions are added again to new groups of the child, so conflicts there are found in the child's list. The
  parent's own group keeps the action, as the parent's `_actions` does.
- Two conflicts in a row: the second finds only the newer action, and an action is removed once.
- An action that keeps an option string stays in its group, as before.

## The case of the record

`-x` is the only option of a required group and is replaced from outside. Before: "... is required: x". After:
"... is required: " with no name, for every command line. An empty required group has always given that. So the record's
expected result (`-x` is accepted) is not reached, and the message is arguably worse. Ignoring empty required groups would
be a change in behavior of its own; gh-71139 treated an empty group as a mistake in the program.

## Old and new module on random parsers

28,248 parsers in 2 runs (6 option names, one or two per action; mutually exclusive groups in the parser and in argument
groups; 0 to 2 parents), 3,933 of them with a removed action in a group. Usage, help and 12 command lines each.

| Compared | Same | Different |
|---|---|---|
| usage, help | all | 0 |
| parse: "required" message with fewer names | | 3,140 |
| parse: "required" message with no names left | | 5,957 |
| parse: everything else | 329,879 | 0 |

No command line changed between accepted and refused. With the fix no group had an action that is not in the parser.

## Duplicate search (python/cpython, `--include-prs`, open and closed, unquoted words)

argparse resolve mutually exclusive; argparse conflict_handler resolve; argparse conflict_handler group; argparse
_handle_conflict_resolve; argparse _remove_action; argparse _group_actions; argparse mutex conflict; argparse resolve
parents; argparse override option mutually exclusive parent; argparse duplicate option resolve required; argparse required
mutually exclusive group empty; argparse empty mutually exclusive group; argparse mutually exclusive required message
removed. **No duplicate found.** Read: gh-63661 (closed: `remove_argument()` rejected), gh-90216 (closed: nesting of
groups), gh-71139 and gh-77596 (closed: empty groups), gh-162972 (open: usage of groups of positionals).

## Tests

Linux x86_64, existing main build c76d734c1d (3.16.0a2+dev). Nothing was built: a copy of `Lib/test` and the patched
modules were put first on `PYTHONPATH`, with `PYTHON_FROZEN_MODULES=off`, and the imported paths were checked.

- The issue example gives the same misleading message on 3.14.4, 3.15.2 ("one of the arguments foo --bar is required")
  and main. `issue.md` shows the text of main. With the fix only `--bar` is named.
- `test_resolve_mutually_exclusive_group` fails without the fix (both subtests) and passes with it.
- This fix alone: `-m test test_argparse test_sys`: SUCCESS, 2,083 run, 9 skipped.
- All four fixes of this batch together: `-m test test_argparse test_sys`: SUCCESS, 2,085 run, 9 skipped.
  `-m test test_traceback test_code_module`: SUCCESS, 460 run, 1 skipped.
- `git apply --check` is clean on ef1fce0 (`vendor/cpython-main`) and on the files of main of today (70b1dbcd5e).

The directory on the test machine was deleted; no processes were left running.

## Questions a reviewer might ask

- *Why not use `MutuallyExclusiveGroup._remove_action()`?* It removes the action from the parser as well, but not from
  the argument group. It is still never called; it could be removed separately.
- *Is it worth it?* Hard to argue for: see the top.

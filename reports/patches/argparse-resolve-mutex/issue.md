<!-- title: argparse: conflict_handler='resolve' leaves a removed option in its mutually exclusive group -->
### Bug report

```python
import argparse

parser = argparse.ArgumentParser(prog="prog", conflict_handler="resolve")
group = parser.add_mutually_exclusive_group(required=True)
group.add_argument("--foo")
group.add_argument("--bar")
parser.add_argument("--foo", help="replaces the first --foo")
parser.parse_args(["--foo", "1"])
```

```
usage: prog [-h] --bar BAR [--foo FOO]
prog: error: one of the following arguments is required: foo, --bar
```

The first `--foo` was replaced and is no longer in the parser, but the error still names it, although `--foo` was given. The usage line is right. Expected:

```
prog: error: one of the following arguments is required: --bar
```

When "resolve" takes the last option string from an action, it removes the action from the parser and from its argument group, but not from its mutually exclusive group. `MutuallyExclusiveGroup._remove_action()` would do that, but nothing calls it, because `action.container` is the argument group.

As far as I can tell, only this message is affected.

### CPython versions tested on:

3.14, 3.15, CPython main branch

### Operating systems tested on:

Linux

---
Found while building a Lean 4 model of CPython (https://broyojo.com/python-formalization/). AI tools (Claude) helped investigate the findings and prepare this report. The examples were rerun on CPython 3.15.2 and main. Record: [corelibs-argparse-resolve-mutex](https://github.com/Broyojo/python-formalization/blob/main/bugs/corelibs-argparse-resolve-mutex.yaml)

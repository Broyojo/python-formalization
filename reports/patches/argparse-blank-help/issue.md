<!-- title: argparse: help='%(default)s' with a blank default breaks --help -->
### Bug report

```python
import argparse

def show(default):
    parser = argparse.ArgumentParser(prog="prog", add_help=False)
    parser.add_argument("--prefix", default=default, help="%(default)s")
    parser.add_argument("--name", help="the name")
    parser.print_help()

show("")
show(" ")
```

Run it with colors off, for example with `NO_COLOR=1` or with the output in a pipe. For the empty default, two options are printed on one line:

```
usage: prog [--prefix PREFIX] [--name NAME]

options:
  --prefix PREFIX    --name NAME      the name
```

For the default `" "`, it raises an exception:

```
  File ".../argparse.py", line 620, in _format_action
    parts.append('%*s%s\n' % (indent_first, '', help_lines[0]))
                                                ~~~~~~~~~~^^^
IndexError: list index out of range
```

Expected in both cases, and what you get for `help=" "`:

```
options:
  --prefix PREFIX  
  --name NAME      the name
```

gh-68632 fixed the same errors for a help text that is blank as written. `_format_action()` checks that before it expands `%(default)s`, and not again after it.

A help text with nothing else in it is unusual, so this should be rare.

### CPython versions tested on:

3.14, 3.15, CPython main branch

### Operating systems tested on:

Linux

---
Found while building a Lean 4 model of CPython (https://broyojo.com/python-formalization/). AI tools (Claude) helped investigate the findings and prepare this report. The examples were rerun on CPython 3.15.2 and main. Record: [corelibs-argparse-blank-help](https://github.com/Broyojo/python-formalization/blob/main/bugs/corelibs-argparse-blank-help.yaml)

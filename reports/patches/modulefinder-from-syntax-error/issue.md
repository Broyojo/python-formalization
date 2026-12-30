<!-- title: modulefinder: `from package import module` raises SyntaxError if the module has a syntax error -->
### Bug report

`ModuleFinder.run_script()` reports a module that has a syntax error as missing when it is imported with `import p.bad` (gh-61598), but raises `SyntaxError` for `from p import bad`:

```python
import modulefinder, os, tempfile

d = tempfile.mkdtemp()
os.mkdir(f'{d}/p')
open(f'{d}/p/__init__.py', 'w').close()
with open(f'{d}/p/bad.py', 'w') as f:
    f.write('x = = 1\n')

for source in 'import p.bad', 'from p import bad':
    with open(f'{d}/script.py', 'w') as f:
        f.write(source)
    finder = modulefinder.ModuleFinder(path=[d])
    finder.run_script(f'{d}/script.py')
    print(source, '->', finder.any_missing())
```

```
import p.bad -> ['p.bad']
Traceback (most recent call last):
  ...
SyntaxError: invalid syntax (bad.py, line 1)
```

`_safe_import_hook()` catches `ImportError` and `SyntaxError` for the module, but only `ImportError` for the names in the `from` list.

### CPython versions tested on:

3.14, 3.15, CPython main branch

### Operating systems tested on:

Linux

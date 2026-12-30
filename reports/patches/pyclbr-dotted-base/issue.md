<!-- title: pyclbr omits a base class written as `module.Class` if the module was not read -->
### Bug report

```python
import os, pyclbr, tempfile

d = tempfile.mkdtemp()
with open(os.path.join(d, 'shapes.py'), 'w') as f:
    f.write('''
import collections.abc
class A(Unknown): pass
class B(collections.abc.Mapping): pass
''')
for name, c in pyclbr.readmodule('shapes', [d]).items():
    print(name, c.super)
```

prints

```
A ['Unknown']
B []
```

[The documentation](https://docs.python.org/3/library/pyclbr.html#pyclbr.Class.super) says that base classes "which are not discoverable by `readmodule_ex()` are listed as a string with the class name". This is done for `A`, but `B` looks like a class without bases. The class browser of IDLE shows it so too.

`_ModuleBrowser.visit_ClassDef()` looks for `Mapping` in the module `abc`. If no module of that name was read, nothing is added to the list.

### CPython versions tested on:

3.14, 3.15, CPython main branch

### Operating systems tested on:

Linux

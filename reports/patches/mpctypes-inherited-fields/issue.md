<!-- title: multiprocessing.Value(): the wrapper of a ctypes structure lacks the fields of its base structure -->
### Bug report

```python
import ctypes
from multiprocessing import Value

class A(ctypes.Structure):
    _fields_ = [('a', ctypes.c_int)]

class B(A):
    _fields_ = [('b', ctypes.c_int)]

v = Value(B, 1, 2)
v.a = 7
v.b = 8
print(v.a, v.get_obj().a)
print(v.b, v.get_obj().b)
print(Value(B, 1, 2).a)
```

prints

```
7 1
8 8
AttributeError: 'SynchronizedB' object has no attribute 'a'
```

The assignment `v.a = 7` does not reach the shared memory, so other processes never see it. It only sets an attribute on the wrapper.

`synchronized()` makes a property for each field in `cls._fields_`. For a structure that extends another one, `_fields_` has only the fields that the subclass adds.

### CPython versions tested on:

3.14, 3.15, CPython main branch

### Operating systems tested on:

Linux

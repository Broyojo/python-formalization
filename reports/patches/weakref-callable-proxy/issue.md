<!-- title: bytes() and reversed() ignore the object's methods on a weakref.proxy of a callable -->
### Bug report

```python
import weakref

class A:
    def __bytes__(self):
        return b'abc'
    def __iter__(self):
        return iter([1, 2])
    def __reversed__(self):
        return iter('cba')

class B(A):
    def __call__(self):
        pass

a, b = A(), B()
print(bytes(weakref.proxy(a)), list(reversed(weakref.proxy(a))))
print(bytes(weakref.proxy(b)))
print(list(reversed(weakref.proxy(b))))
```

prints

```
b'abc' ['c', 'b', 'a']
b'\x01\x02'
TypeError: 'weakref.CallableProxyType' object is not reversible
```

A proxy of a callable object is a `CallableProxyType`. That type has no `__bytes__` and `__reversed__`, which `ProxyType` has, so `bytes()` silently gives a different result and `reversed()` fails.

`__reversed__` was added to `ProxyType` in gh-84703.

### CPython versions tested on:

3.14, 3.15, CPython main branch

### Operating systems tested on:

Linux

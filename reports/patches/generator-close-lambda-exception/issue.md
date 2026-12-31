<!-- title: generator.close() of a lambda with "yield from" gives SystemError if the subiterator's close() raises -->
### Bug report

```python
class Iter:
    def __iter__(self):
        return self
    def __next__(self):
        return 1
    def close(self):
        raise ValueError('close failed')

gen = (lambda it: (yield from it))(Iter())
next(gen)
gen.close()
```

The `ValueError` should come out of `gen.close()`, as it did in 3.12, and as it still does if the generator is written with `def`. Since 3.13:

```
SystemError: <method 'close' of 'generator' objects> returned a result with an exception set
```

`gen_close()` closes the subiterator, which fails, and then takes the shortcut for a generator suspended at exception depth 1. That returns `None` without looking at the error. With `def` the depth is at least 2, because the whole body is wrapped in a handler for `StopIteration`. A lambda doesn't have that handler.

Depending on the code around it, the `SystemError` can also show up later, in a call that has nothing to do with the generator.

### CPython versions tested on:

3.12, 3.13, 3.14, 3.15, CPython main branch

### Operating systems tested on:

Linux

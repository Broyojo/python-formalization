# Checks for the callable proxy fix

Date: 2026-12-31. Found while modelling `Objects/weakrefobject.c` (bugs/corelibs-callableproxy-no-reversed.yaml). `fix.diff` is against main 6cb085117b.

## Tests

- **The fix is not compiled and the new test has not been run with it.** It needs a build of CPython, which we do not make on the shared machine. Build
  a checkout and run `./python -m test test_weakref` before filing.
- `fix.diff` applies cleanly to main of the day (`patch --dry-run`).
- The output in issue.md is real: Linux x86_64, 3.14.4, 3.15.2 and a main build of 2026-10-29.

## To know

- `dir(proxy)` goes to the object, so it does not change. `CallableProxyType.__dict__` gets the two methods.
- Not part of this: gh-63558 (open), `reversed()` of a proxy of a sequence without `__reversed__`.

## Duplicate search (python/cpython, `--include-prs`, open and closed, unquoted words)

CallableProxyType; weakref proxy reversed; callable proxy __reversed__; weakref proxy __bytes__; _PyWeakref_CallableProxyType tp_methods; proxy_methods
weakref; CallableProxyType object is not reversible. **No duplicate found.** Related: gh-84703 (closed) and its GH-19946, which changed `ProxyType` only.

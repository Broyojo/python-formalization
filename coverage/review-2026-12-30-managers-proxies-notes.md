# Review of Lib/multiprocessing/managers.py, lines 54-111 of rows24.tsv

58 rows: 58 FAITHFUL, 0 HOLLOW.

## Limits that were narrowed during the work
- format() (str, repr too) of an object that gives no text: in csFrame under NOT THE SHAPE. Outside is right: Python raises TypeError there, and no documented object does it.
- No `__len__` for list(), tuple(), f(*x): in csFrame. For these rows it touches only `*state` of `_SharedMemoryTracker.__setstate__`.
- `**` of a mapping that is no dict: csFrame names the case with keys(); an object WITHOUT keys() (a TypeError in Python) is not named. No row of this half uses it: their **kwargs are the function's own. It belongs to lines 1-53.
- Keyword `self`: in csFrame. Right for SharedMemoryServer.__init__ and SharedMemoryManager.__init__ (TypeError before the body). SharedMemoryServer.create takes self positional-only, and there the keyword is in the model and tested.

## Missing sentences (notes, no HOLLOW)
- `segment_names[:]` in _SharedMemoryTracker.unlink is always a question to the outside, also for None, an int or a text, where utFrame names only bytes, float, tuple, list, dict. That the slice of a real list has the same members is therefore not in the law, only that the slice is asked and its members are used. The test uses only objects there.
- The TypeError of `with` on a value that is no context manager (SharedMemory, ShareableList) is in the law, but the test never makes _Client give such a value. Run by hand for None, 5, 'a', True: the text is right. A float, tuple or list goes to the outside.
- ValueProxy.value = property(get, set) is tested, but the English of mpproxy-methods does not name it (that of Value does).
- mpshared-manager does not say in English that sms is not closed when dispatch() fails. The law has it: only unlink is in the log.

## Checked by script on 3.15.2 (stand-ins only)
- wait_for with timeout left out, None, 0, 0.0, -1, 5, 2.5, True, False, nan, inf, -inf, +-10**400, 'a', (1,), [1], b'a'.
- `*state` with None, int, float, bool, str, bytes, tuple, list, dict, set, iterator.
- Value.__repr__: the parts are read and made texts in turn (the compiler turns the % into an f-string), and 10**5000 is a ValueError.
- NamespaceProxy with '', '_a', 'é', None, 5, (), ('_',), [], b'_', {}.
- SharedMemory and ShareableList: order of the calls, the handled exception in unlink(), the exception given to __exit__().
- SharedMemoryServer.create with shared_memory_context, typeid and self among the keywords.

## Possible CPython bugs
- In-place operators drop a NotImplemented of the server, so by reading `set_proxy |= 5` changes nothing and raises nothing in 3.15.2 (not run), already mended on main (it gives NotImplemented on).
- _BaseSetProxy is registered as MutableMapping, not MutableSet (managers.py:1227): isinstance(set_proxy, MutableMapping) is True on 3.15.2. Already mended on main. Module level, no row.
- SharedMemoryManager.get_server is gone on main; BaseManager.get_server uses self._Server there. No bug, but the row has no function on main.
- SharedMemory() and ShareableList() unlink but do not close the new block when track_segment fails; the same on main. The mapping stays until the object is collected. Weak; two quick issue searches found no report.

## Not checked
- No build, audit or difftest was run; that the wrong functions are refuted is taken from the .lean text.
- Helpers of older modules (Cp, Mq, Sk, Wh, Ut) were read only where these laws use them. The float arithmetic of Binary64 was not read again.
- Lines 1-53 were not judged. No row that already counts as modelled was found wrong, but none was looked at on purpose.

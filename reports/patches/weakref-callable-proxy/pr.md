# gh-XXXXXX: Support bytes() and reversed() on a weakref.proxy of a callable object

`CallableProxyType` had no `tp_methods`, so it lacked the `__bytes__` and `__reversed__` methods that `ProxyType` has. It now uses the same table.

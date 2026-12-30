# gh-XXXXXX: Support inherited fields in the synchronized wrapper of a ctypes structure

`multiprocessing.sharedctypes.synchronized()` now also makes properties for the fields of the base structures. Before, reading such a field raised `AttributeError`, and assigning to it did not change the shared memory.

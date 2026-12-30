# gh-XXXXXX: Raise IndexError in ShareableList for an index below -len(list)

A negative index that is still negative after the length was added is now refused, in `__getitem__()` and `__setitem__()`. Some of these indexes read or overwrote the internal data of the list.

# gh-XXXXXX: Fix sys.setswitchinterval() for infinite and too large values

The value was converted to `unsigned long` without a range check, so `sys.setswitchinterval(float("inf"))` could set the interval to 0. Values that are too large now give the longest interval, and NaN raises `ValueError`.

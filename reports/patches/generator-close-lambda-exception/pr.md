# gh-XXXXXX: Propagate the subiterator's exception in close() of a lambda generator

`gen_close()` has a shortcut that clears the frame without running it if the generator is suspended at exception depth 1. It returned None even if closing the subiterator had just failed, with the exception still set. The shortcut is now only used if there was no error.

In a function defined with `def`, `yield from` is always at depth 2 or more, so only lambdas were affected.

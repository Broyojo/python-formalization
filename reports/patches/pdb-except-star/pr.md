# gh-XXXXXX: Fix pdb in frames that are left by an unmatched except*

`f_lineno` is None in such a frame, and `next`, `until` and `list` raised `TypeError`. `Bdb.stop_here()` and `until` now treat it as a line before the first one, and `list` starts from the line where the exception was raised, or from the first line of the function.

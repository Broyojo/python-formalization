# gh-XXXXXX: Fix the parent of loggers created before a logger named "r"

If `r.x` exists and `r` is created, `Manager._fixupChildren()` leaves the root logger as the parent of `r.x`, because the name `root` starts with `r`. The same happens for `ro` and `roo`. The root logger is now always replaced as the parent.

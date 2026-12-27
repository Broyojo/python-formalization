# gh-XXXXXX: Fix midnight rollover of TimedRotatingFileHandler in Europe/Dublin

`computeRollover()` and `doRollover()` corrected for a clock change by one hour, in the direction given by `tm_isdst`. This is wrong for Europe/Dublin and Africa/Casablanca, where `tm_isdst` is 1 in winter or during Ramadan and the clock is then behind, and for zones where the change is not one hour. They now use the difference of `tm_gmtoff`.

Nothing changes for zones with the usual daylight saving time.

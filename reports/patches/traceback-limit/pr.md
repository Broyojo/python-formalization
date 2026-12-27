# gh-XXXXXX: Fix lost traceback frames if sys.tracebacklimit exceeds their number

For an uncaught exception, `traceback.py` keeps the last `limit` frames with `frame_gen[len(frame_gen) - limit:]`. If the limit is greater than the number of frames, the start is negative and frames are lost. It is now at least 0.

`test_sys_tracebacklimit` has 3 frames and tried the limits 3 and 10, which work. Added 4 and 5.

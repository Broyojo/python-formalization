# gh-XXXXXX: Show again in faulthandler that a stack has more than 100 frames

Write `  ...` after the 100th frame if there are more, as Python 3.12 did. The "plus N frames" message that replaced it could not be reached. Counting the remaining frames would mean walking the whole stack in a signal handler, so I restored the old line.

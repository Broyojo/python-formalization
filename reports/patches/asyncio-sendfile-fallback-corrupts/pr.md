# gh-160321: Fix loop.sendfile() sending wrong data when the peer is slow

The fallback reads every block into the same `bytearray` and passes a view of it to `transport.write()`. The selector transport keeps the view, and `drain()` only waits above the high-water mark, so the next block overwrites data that is still queued. This now writes a copy of each block.

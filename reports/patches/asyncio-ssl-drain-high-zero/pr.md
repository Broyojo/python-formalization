# gh-XXXXXX: Fix drain() hanging over TLS with set_write_buffer_limits(high=0)

`SSLProtocol._control_app_writing()` paused writing for an empty buffer when the high-water mark is 0, and nothing resumed it. It now uses `>` like the other transports.

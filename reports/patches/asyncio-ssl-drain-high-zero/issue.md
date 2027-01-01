<!-- title: asyncio: drain() hangs over TLS after set_write_buffer_limits(high=0) -->
### Bug report

With `set_write_buffer_limits(high=0)` on a TLS transport, `await writer.drain()` can hang although the write buffer is empty:

```python
import asyncio, ssl

def context(side):
    c = ssl.SSLContext(side)
    c.check_hostname = False
    c.verify_mode = ssl.CERT_NONE
    c.maximum_version = ssl.TLSVersion.TLSv1_2
    c.set_ciphers("aNULL:@SECLEVEL=0")  # no certificate needed
    return c

async def serve(reader, writer):  # reads everything, sends nothing
    await reader.read()
    writer.close()

async def main():
    server = await asyncio.start_server(
        serve, "127.0.0.1", 0, ssl=context(ssl.PROTOCOL_TLS_SERVER))
    port = server.sockets[0].getsockname()[1]
    reader, writer = await asyncio.open_connection(
        "127.0.0.1", port, ssl=context(ssl.PROTOCOL_TLS_CLIENT))
    writer.transport.set_write_buffer_limits(high=0)
    for i in range(4):
        writer.write(b"x")
        try:
            await asyncio.wait_for(writer.drain(), 1)
            print(i, "ok")
        except TimeoutError:
            print(i, "hangs, buffer size:", writer.transport.get_write_buffer_size())
    writer.transport.abort()
    server.close()

asyncio.run(main())
```

Every second `drain()` hangs, with a buffer size of 0. Without `ssl=` it always returns.

`SSLProtocol._control_app_writing()` pauses if `size >= high`, which is true for an empty buffer when `high` is 0. Nothing is left to write, so nothing resumes it. The plain transports use `size > high`, and the docs say that `high=0` causes `pause_writing()` to be called "whenever the buffer becomes non-empty".

3.10 is not affected.

### CPython versions tested on:

3.12, 3.13, 3.14, 3.15, CPython main branch

### Operating systems tested on:

Linux

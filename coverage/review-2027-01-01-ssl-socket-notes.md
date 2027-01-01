# Lib/ssl.py, SSLSocket: 46 rows, 44 FAITHFUL, 2 HOLLOW

## HOLLOW
- sendfile (:1319, tls-data). Input: _sslobj.uses_ktls_for_send() is true, _sslobj has sendfile, and _sendfile_zerocopy raises
  _GiveupOnSSLSendfile (each file without a usable fileno(), e.g. io.BytesIO). `return self._sendfile_use_send(...)` at :1338 is inside the except clause;
  a subclass that prints sys.exception() there prints _GiveupOnSSLSendfile('x') on 3.15.2. Sock.lean: xsKernel/XsKernel drop the exception (`.inl _e`)
  and xsByHand calls with no `handling e`; tlsSockFrame says that such a call has it in the log.
  Mend: give xsByHand the keyword list, `handling e` from xsKernel and [] from the two other calls; say it in the statement; add a wrong function without it.
  By reading, difftest/textlibs_tls.py should see this (the World of textlibs_cpprocess.py:44 adds sys.exception()), but such cases are rare
  (the give-up needs a raise, which `bad` makes seldom); raise the rate of GAVE_UP for tosSendFile.
- getpeercert (:1187, tls-socket). Input: ctx.wrap_socket(socket.socket(), server_hostname='h').getpeercert(): OSError 107, not AttributeError.
  The law is right. Mend: "The two chain methods are an AttributeError when _sslobj is None; so is getpeercert() after _check_connected() has passed
  (after unwrap() or shutdown()); before a connection it is the OSError of getpeername()."

## Missing limits and small things (not HOLLOW)
- tlsSockFrame: "An instance of SSLObject or SSLSocket has an object of _ssl as its _sslobj" is not so for a socket without a connection; add "or None".
- accept() says "new tuple", but a list passes too (one constructor; whFrame names this).
- _create: what getsockopt() and the constants give is for Linux (named).
- Citations inside Sock.lean are off by one or two lines: xsDone :1454-1458 (is :1455-1459), xsDial and xsReal's try :1447-1458 (is :1449-1459).
- tls-connect: "is raised. Then o.settimeout(T)": better "Otherwise o.settimeout(T)", as nothing follows the SSLError but close().

## Possible CPython bugs (also in today's main; nothing was filed)
- recvfrom_into(buffer) without nbytes and without _sslobj gives None on to socket.recvfrom_into: TypeError "'NoneType' object cannot be interpreted
  as an integer"; socket.socket takes the short call.
- recv_into(bytearray(0)) without _sslobj asks for 1024 bytes: ValueError 'buffer too small for requested bytes', where socket.socket gives 0.
  Two searches with gh found no issue for either.

## Not checked
- No build, no Lean, no difftest. The KTLS path ran with stand-ins only. No real handshake, no certificate chain with members.
- The proofs were not read beyond the shape of the _iff theorems; the shared helpers (EqZ, UnpackS, PlusAt, For) were read only as far as used.
- _check_sslobject_params and the SSLObject rows belong to the other reviewer.

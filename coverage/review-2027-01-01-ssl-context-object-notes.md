# Review of 69 rows of Lib/ssl.py (names 3, lookup 5, certs 4, context 9, default 2, props 16, object 30)

66 FAITHFUL, 3 HOLLOW. No mirror was found wrong: the three are an English sentence and two argument kinds that are left out.

## HOLLOW
1. SSLContext.set_npn_protocols (489). Input: SSLContext(PROTOCOL_TLS_CLIENT).set_npn_protocols(['h2']).
   CPython 3.15.2: the warning, then AttributeError "'SSLContext' object has no attribute '_set_npn_protocols'". _ssl.c has no such method.
   The statement says "... and self._set_npn_protocols(B). None." The law is right (reading the attribute may raise).
   Mend: one sentence, that _SSLContext of 3.15.2 has no such method, so a good list ends in this AttributeError, and None comes only for a class that adds it.
2. PEM_cert_to_DER_cert (1552). Input: b'-----BEGIN CERTIFICATE-----...' (a file opened with 'rb').
   CPython: TypeError 'startswith first arg must be bytes or a tuple of bytes, not str'; bytearray the same; None: AttributeError "'NoneType' object has no attribute 'startswith'".
   Mend: take any value, with the two refusals in front of the law for a str.
3. cert_time_to_seconds (1512). Inputs: b'Jan  5 09:34:43 2018 GMT' and None.
   CPython: ValueError 'time data b\'Jan ...\' does not match format "%b %d %H:%M:%S %Y GMT"'; None and ints: TypeError "'NoneType' object is not subscriptable"; a list: AttributeError for title.
   Mend: as in 2.
   For 2 and 3 the limit "for a str" is written, but AGENTS.md does not let wrong types be left out. If the project takes a written limit here, both are FAITHFUL.

## Missing sentences (notes only)
- _dnsname_match and _ipaddress_match are also typed over str. They stay FAITHFUL, since they are private and nothing in Lib calls them. A host of None is an AttributeError, bytes as dn a TypeError.
- _create_unverified_context(check_hostname=True) with the default cert_reqs always ends in ValueError 'Cannot set verify_mode to CERT_NONE when check_hostname is enabled.' (from _ssl). Worth a sentence.
- get_protocol_name: a set and a slice with a list in it are objects here, so the law gives '<unknown>' where CPython raises the TypeError that the English promises; Decimal(2) and Fraction(2) give 'PROTOCOL_TLS'. Exotic.
- cert_time_to_seconds: 'Feb 30' is taken and gives 2 March, and 'gmt' is taken too; the entry leaves both to strptime().
- Comment lines that are off by one to three: Ctx.lean xdCas (:728-735, is 730-736), xdMode (:770-775, is 771-778), xdOwn (:777-780, is 780-783), xdWhich (:758-767, is 761-769). The entries' own citations are right.

## Limits named by the author
oid only str, trust no tuple/list/dict, `_ssl` lookups and strptime() give tuples, names of OpenSSL 3: all allowed. _ssl.c gives True or a frozenset for trust.

## CPython
- set_npn_protocols is known: gh-90225, open. Lib/ssl.py and _ssl.c of today's main are the same in this.
- main has ech_config in _check_sslobject_params, wrap_socket and wrap_bio, and _encode_alpn_protocol_list(); it matters only when the version is moved.
- Nothing new was found, and no lead on a name or certificate that is wrongly accepted.

## Run on 3.15.2 (small scripts, no connection)
The name, address, date, PEM, hostname, ALPN and protocol functions on odd arguments; minimum_version and the mask 4261412863; purposes; an SSLObject before its handshake.

## Easy bodies (38)
10 of tls-props, 24 of tls-object, the 3 of _ASN1Object, get_protocol_name.

## Not checked
- No build, no difftest: that the theorems are proven is the author's word.
- The Windows store functions were compared with the source only. get_server_certificate was run only for its unpacking errors.
- SSLKEYLOGFILE, -E and get_default_verify_paths with the environment set were read, not run.
- WrongText.lean was read, WrongCtx.lean in part, WrongObj.lean hardly. The shared helpers (RepW, StrA, FmtA, IterZ, lower, title) were read in part and otherwise taken as reviewed.

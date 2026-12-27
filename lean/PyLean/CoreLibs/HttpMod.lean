import PyLean.Registry
import PyLean.CoreLibs.HttpMod.Rows
import PyLean.CoreLibs.HttpMod.Bugs

/-! Lib/http/client.py. -/

namespace PyLean.CoreLibs.HttpMod

open PyLean.Registry

/-- What the entries take for granted. -/
def limits : String := "The socket, its file, ssl, the email parser, urlsplit, the idna codec, audit hooks, print and the objects of the user are any functions of a state outside: they may raise, give too little, and answer differently each time. Limits: they do not change the response or the connection, and a file or socket is true; the file gives bytes, and readinto an int; ports and Content-Length are ints of at most 4300 digits, header names are str, or bytes in putheader; loops that the source does not bound have a bound in the model, beyond which nothing is said; __cause__ and __context__, a retry for InterruptedError in io.IOBase.readline, and the finalizer are not modelled; methods and class attributes are not overridden by a class of the user, but auto_open, debuglevel, _http_vsn and its text are fields. What an object of the user is (whether it has read or encode, is a text file, a tuple or iterable, and the size of its buffer) is fixed, and asking for it does not raise; an int is not a bool, and an int as a header value has at most 4300 digits. The buffer of readinto has items of one byte: for others the source compares numbers of items with numbers of bytes (:542-545, :656). read1, peek, readline and _get_chunk_left, with _read1_chunked and _peek_chunked, are meant after begin: before it chunk_left and length are the text 'UNKNOWN', which mostly ends in a TypeError, where the model reads the file. "
def entries : List PyLean.Registry.Entry := [
  { id := "http-read-headers", pyFile := "Lib/http/client.py"
    pyFns := ["_read_headers"]
    statement := "Lines of at most _MAXLINE bytes are read up to an empty one or the end of the file, and given without the last, empty one. A longer line is a LineTooLong and one line more than max_headers, or _MAXHEADERS without it, an HTTPException, both as soon as they are read; a negative limit allows none, like 0. No other function has this outcome for every state of the object and every outside. At least three wrong ones are refuted for each: no limit on the length of a line; the limit of the caller not used; the empty line kept; one header too many allowed."
    source := "Lib/http/client.py:224-242", status := .proven
    prop := ``ReadHeadersRow, thm := some ``readHeadersRow_proven, notes := limits },
  { id := "http-parse-headers", pyFile := "Lib/http/client.py"
    pyFns := ["_parse_header_lines", "parse_headers"]
    statement := "_parse_header_lines gives the lines together, as Latin-1, to the email parser, in one call. parse_headers does that with the lines of _read_headers, whose exceptions pass. No other function has these outcomes for every state of the object and every outside. At least three wrong ones are refuted for each: only the first line; an empty line after them; one parse for each line. the limit of the caller not used; the lines read but not parsed; the parser called even if reading raises."
    source := "Lib/http/client.py:244-256 and 258-262", status := .proven
    prop := ``ParseHeadersRow, thm := some ``parseHeadersRow_proven, notes := limits },
  { id := "http-response-init", pyFile := "Lib/http/client.py"
    pyFns := ["HTTPResponse.__init__"]
    statement := "The file is sock.makefile('rb'), the only call; the debug level, the method and what is unknown are set; url is not looked at, and no attribute of that name is made. No other function has this outcome for every state of the object and every outside. At least three wrong ones are refuted for each: the debug level lost; the method lost; the URL kept."
    source := "Lib/http/client.py:274-303", status := .proven
    prop := ``ResponseInitRow, thm := some ``responseInitRow_proven, notes := limits },
  { id := "http-read-status", pyFile := "Lib/http/client.py"
    pyFns := ["HTTPResponse._read_status"]
    statement := "One line of at most _MAXLINE bytes. A longer one is a LineTooLong, none a RemoteDisconnected. With a debug level it is printed. Its words are the version, the status and the reason, the last two empty if they are missing. A version that does not begin with 'HTTP/' closes the file and is a BadStatusLine; a status that is no number from 100 to 999 is a BadStatusLine, and the file stays open. No other function has this outcome for every state of the object and every outside. At least three wrong ones are refuted for each: the reply is not printed; no limit on the line; a bad line does not close; an empty line is a BadStatusLine; every number is a status."
    source := "Lib/http/client.py:305-336", status := .proven
    prop := ``ReadStatusRow, thm := some ``readStatusRow_proven, notes := limits },
  { id := "http-check-close", pyFile := "Lib/http/client.py"
    pyFns := ["HTTPResponse._check_close"]
    statement := "HTTP/1.1 closes if and only if Connection has 'close' in it, in any case of letters. Before, a Keep-Alive header that is not empty, and 'keep-alive' in Connection or in Proxy-Connection, keep it open. The headers are asked for in this order, the later ones only if they matter. No other function has this outcome for every state of the object and every outside. At least three wrong ones are refuted for each: HTTP/1.1 like the others; 'close' only as it is; Keep-Alive not looked at; always closed before 1.1."
    source := "Lib/http/client.py:420-447", status := .proven
    prop := ``CheckCloseRow, thm := some ``checkCloseRow_proven, notes := limits },
  { id := "http-begin", pyFile := "Lib/http/client.py"
    pyFns := ["HTTPResponse.begin"]
    statement := "Nothing the second time. Heads with the status 100 are skipped, each with its headers; after _MAXINTERIMRESPONSES of them it is an HTTPException, and no more is read. The version, the status and the reason, without white space around it, are set before the headers are read, and stay if that raises; an unknown version is an UnknownProtocol before they are read. Then the headers, with the limit of the caller, which are printed with a debug level; chunked, by a Transfer-Encoding that is 'chunked' in any case of letters; will_close by _check_close; the length by Content-Length, unless it is chunked, no number or negative; 0 for 204, 304, 1xx and HEAD; and the connection closes too if nothing tells the end of the body. No other function has this outcome for every state of the object and every outside. At least three wrong ones are refuted for each: the limit of the caller not used; no limit on interim responses; a second call begins again; the body is not framed; the reason as it is."
    source := "Lib/http/client.py:338-418", status := .proven
    prop := ``BeginRow, thm := some ``beginRow_proven, notes := limits },
  { id := "http-close-file", pyFile := "Lib/http/client.py"
    pyFns := ["HTTPResponse._close_conn", "HTTPResponse.flush", "HTTPResponse.close"]
    statement := "_close_conn: the file is gone before it is closed, so also if that raises. flush: a ValueError after close; else that of the file, if there is one. close: the first time the file is flushed, and the flag is set even if that raises; then a file that is still there is closed, also after an exception, which passes unless the closing raises its own. No other function has these outcomes for every state of the object and every outside. At least three wrong ones are refuted for each: the file is gone only after it is closed; it is not closed; without a file nothing happens. also after close; never; an error without a file. the file is not flushed; the flag is not set; an exception of the flush leaves the file open; the file is closed only the first time."
    source := "Lib/http/client.py:449-452, 466-469 and 454-459", status := .proven
    prop := ``CloseFileRow, thm := some ``closeFileRow_proven, notes := limits },
  { id := "http-safe-read", pyFile := "Lib/http/client.py"
    pyFns := ["HTTPResponse._safe_read", "HTTPResponse._safe_readinto"]
    statement := "_safe_read(amt) asks for at most _MIN_READ_BUF_SIZE bytes, then for as many again as are there, but not more than amt in all. Enough gives everything; as soon as a read gives less than it was asked for, an IncompleteRead with all that came and the number that is missing. _safe_readinto is one readinto, and fewer bytes than there is room for are an IncompleteRead with them. No other function has these outcomes for every state of the object and every outside. At least three wrong ones are refuted for each: one read for all; what is missing counted wrong; a short read is not an error; all at once. a short read is no error; the whole buffer as the part; what is missing not said."
    source := "Lib/http/client.py:670-695 and 697-703", status := .proven
    prop := ``SafeReadRow, thm := some ``safeReadRow_proven, notes := limits },
  { id := "http-chunk-size", pyFile := "Lib/http/client.py"
    pyFns := ["HTTPResponse._read_next_chunk_size", "HTTPResponse._read_and_discard_trailer", "HTTPResponse._get_chunk_left"]
    statement := "_read_next_chunk_size: a line of at most _MAXLINE bytes, which up to a ';' is a number to the base 16, as int reads it; else the file is closed, and the ValueError is that of int. _read_and_discard_trailer: lines up to an empty one or the end, with the limits of the headers and the number that begin was given, else _MAXHEADERS. _get_chunk_left: in a chunk what is left of it; at its end two bytes are read first, whatever they are, then the next size, whose ValueError becomes an IncompleteRead without bytes; the size 0 reads the trailer, closes the file and gives None. No other function has these outcomes for every state of the object and every outside. At least three wrong ones are refuted for each: a decimal number; an extension is an error; an error does not close; no limit on the line. only one line; the limit on headers not used; no limit on lines. no CRLF after a chunk; the next size in the middle of a chunk; the end of the body leaves the file open; the ValueError as it is."
    source := "Lib/http/client.py:561-575, 577-600 and 602-624", status := .proven
    prop := ``ChunkSizeRow, thm := some ``chunkSizeRow_proven, notes := "In the text of the ValueError for a line of more than 200 bytes, int quotes the first 200 only, so its quotation marks may differ from those of the model; _get_chunk_left always replaces that text. " ++ "The number is read as int reads it (:570), so a sign, '0x' and '_' are accepted in a size, which the grammar does not have. " ++ limits },
  { id := "http-read-chunked", pyFile := "Lib/http/client.py"
    pyFns := ["HTTPResponse._read_chunked", "HTTPResponse._readinto_chunked"]
    statement := "Before begin an AssertionError. _read_chunked(amt): chunk after chunk until amt bytes are there, where the rest of a chunk stays for later, or to the last chunk for None and a negative number. _readinto_chunked: the same loop into the buffer, by _safe_readinto. An IncompleteRead anywhere becomes one with the whole chunks so far, without the bytes of the last, short one, and without expected. No other function has these outcomes for every state of the object and every outside. At least three wrong ones are refuted for each: always all; only one chunk; the whole chunks before a short one lost; before begin like a body without chunks. one chunk only; before begin no AssertionError; the bytes that are there not in the IncompleteRead."
    source := "Lib/http/client.py:626-644 and 646-668", status := .proven
    prop := ``ReadChunkedRow, thm := some ``readChunkedRow_proven, notes := limits },
  { id := "http-read", pyFile := "Lib/http/client.py"
    pyFns := ["HTTPResponse.read"]
    statement := "b'' when the file is gone, and for HEAD, which closes. Chunks by _read_chunked. With a number that is not negative: one read of it, but not beyond the length; fewer bytes than the length are no error; nothing for something closes, and so does a length that is used up. Without: the whole length by _safe_read, whose IncompleteRead closes the file and goes on, or everything up to the end of the file; then the length is 0 and the file is closed. No other function has this outcome for every state of the object and every outside. At least three wrong ones are refuted for each: beyond the length; the length not counted down; a negative number is 0; HEAD does not close; a body that ends early gives what is there."
    source := "Lib/http/client.py:487-525", status := .proven
    prop := ``ReadRow, thm := some ``readRow_proven, notes := limits },
  { id := "http-readinto", pyFile := "Lib/http/client.py"
    pyFns := ["HTTPResponse.readinto"]
    statement := "0 when the file is gone, and for HEAD, which closes. Chunks by _readinto_chunked. Else one readinto of the file for the buffer, cut to the length; nothing for something closes, and so does a length that is used up. No other function has this outcome for every state of the object and every outside. At least three wrong ones are refuted for each: beyond the length; chunks not read as such; the end does not close."
    source := "Lib/http/client.py:527-559", status := .proven
    prop := ``ReadintoRow, thm := some ``readintoRow_proven, notes := limits },
  { id := "http-read1", pyFile := "Lib/http/client.py"
    pyFns := ["HTTPResponse.read1", "HTTPResponse._read1_chunked"]
    statement := "read1(n): b'' when the file is gone, and for HEAD, which does not close here. Else one read1 of the file, for n or, if n is negative or more, for the length. With chunks: b'' after the last chunk and, once the size is known, for 0; else one read1, for n bytes, or for the rest of the chunk if that is less or n is negative; nothing is an IncompleteRead. No other function has these outcomes for every state of the object and every outside. At least three wrong ones are refuted for each: read; a negative number beyond the length; HEAD closes. beyond the chunk; the end of the file is the end of the body; the rest of the chunk not counted; 0 reads nothing at all, not even the size."
    source := "Lib/http/client.py:705-722 and 750-762", status := .proven
    prop := ``Read1Row, thm := some ``read1Row_proven, notes := limits },
  { id := "http-peek", pyFile := "Lib/http/client.py"
    pyFns := ["HTTPResponse.peek", "HTTPResponse._peek_chunked"]
    statement := "peek(n): b'' when the file is gone and for HEAD; without chunks what the file peeks for n, also beyond the length. With chunks: b'' after the last one, and also if the next size cannot be read; else what the file peeks, cut to the chunk. No other function has these outcomes for every state of the object and every outside. At least three wrong ones are refuted for each: the framing of chunks shown; the number not given to the file; something after the end. beyond the chunk; an IncompleteRead passes; it reads."
    source := "Lib/http/client.py:724-731 and 764-775", status := .proven
    prop := ``PeekRow, thm := some ``peekRow_proven, notes := limits },
  { id := "http-readline", pyFile := "Lib/http/client.py"
    pyFns := ["HTTPResponse.readline"]
    statement := "b'' when the file is gone and for HEAD. Without chunks one readline of the file, for limit or, if that is negative or more, for the length. With chunks the loop of io.IOBase.readline over the methods of the response: peek(1); read of what it shows up to a newline, but not more than is left of the limit, or of 1 byte if it shows nothing; until a newline, nothing, or the limit. No other function has this outcome for every state of the object and every outside. At least three wrong ones are refuted for each: the limit not used; beyond the length; chunks read by the file, with their framing."
    source := "Lib/http/client.py:733-748", status := .proven
    prop := ``ReadlineRow, thm := some ``readlineRow_proven, notes := limits },
  { id := "http-fileno-getheader", pyFile := "Lib/http/client.py"
    pyFns := ["HTTPResponse.fileno", "HTTPResponse.getheader", "HTTPResponse.getheaders"]
    statement := "fileno: that of the file, or an AttributeError without one. getheader(name, default): before the headers are there a ResponseNotReady; the values of all headers of this name, with ', ' between them, also a single empty one; without one the default, where an iterable of str that is no str is joined in the same way. getheaders: the pairs of the message in order, or a ResponseNotReady. No other function has these outcomes for every state of the object and every outside. At least three wrong ones are refuted for each: without a file -1; a number of its own; a ValueError after close. the first header only; the default not used; an empty header is none; None before the headers are there. none before they are there; in reverse; only one."
    source := "Lib/http/client.py:777-778, 780-798 and 800-804", status := .proven
    prop := ``FilenoGetheaderRow, thm := some ``filenoGetheaderRow_proven, notes := "A default that is an iterable with items other than str is not modelled. " ++ limits },
  { id := "http-encode", pyFile := "Lib/http/client.py"
    pyFns := ["_encode"]
    statement := "The text as Latin-1. Else a UnicodeEncodeError at the first run of characters beyond it, whose reason names the data, with capitals, and the first 20 characters of the repr of what cannot be encoded, and says what to do. No other function has this outcome for every state of the object and every outside. At least three wrong ones are refuted for each: the name not used; the message of encode; what does not fit left out."
    source := "Lib/http/client.py:173-185", status := .proven
    prop := ``EncodeRow, thm := some ``encodeRow_proven, notes := limits },
  { id := "http-ipv6", pyFile := "Lib/http/client.py"
    pyFns := ["_strip_ipv6_iface", "HTTPConnection._wrap_ipv6"]
    statement := "_strip_ipv6_iface(b): without '%' the same bytes; else what is before the first '%', with a ']', and if that does not begin with '[' an AssertionError whose argument is that text. _wrap_ipv6(ip): brackets around bytes with a ':' that do not begin with '['; else the same bytes. No other function has these outcomes for every state of the object and every outside. At least three wrong ones are refuted for each: the zone stays; the ']' is not put back; no assertion. always; twice; never."
    source := "Lib/http/client.py:187-193 and 1000-1003", status := .proven
    prop := ``Ipv6Row, thm := some ``ipv6Row_proven, notes := "The AssertionError of putrequest for a '%' in a host without brackets is known upstream, gh-158182. " ++ limits },
  { id := "http-hostport", pyFile := "Lib/http/client.py"
    pyFns := ["HTTPConnection._get_hostport"]
    statement := "A port that is given is taken, and the host is not looked at for one. Else, if a ':' comes after the last ']', the text after the last ':' is the port, as int reads it: nothing is the default port, and what is no number an InvalidURL with that text. Else the default port. In every case brackets around the host go. No other function has this outcome for every state of the object and every outside. At least three wrong ones are refuted for each: the port not looked for; a ':' in the brackets; another default port; a port in the host although one is given."
    source := "Lib/http/client.py:977-995", status := .proven
    prop := ``HostportRow, thm := some ``hostportRow_proven, notes := limits },
  { id := "http-validate", pyFile := "Lib/http/client.py"
    pyFns := ["HTTPConnection._validate_method", "HTTPConnection._validate_path", "HTTPConnection._validate_host"]
    statement := "_validate_method raises a ValueError for the first character up to U+001F; a space, DEL and what is not ASCII pass. _validate_path and _validate_host, whose bodies are the same, raise an InvalidURL for the first character up to the space, and for DEL. The message has the text and that character. Else nothing. No other function has these outcomes for every state of the object and every outside. At least three wrong ones are refuted for each: a space is bad; nothing is; only CR and LF are. the check of a method; no check of DEL; the last bad character in the text."
    source := "Lib/http/client.py:1329-1336, 1338-1344 and 1346-1352", status := .proven
    prop := ``ValidateRow, thm := some ``validateRow_proven, notes := limits },
  { id := "http-encode-request", pyFile := "Lib/http/client.py"
    pyFns := ["HTTPConnection._encode_request"]
    statement := "The text as ASCII, or the UnicodeEncodeError of that. No other function has this outcome for every state of the object and every outside. At least three wrong ones are refuted for each: Latin-1; what is not ASCII left out; no check."
    source := "Lib/http/client.py:1325-1327", status := .proven
    prop := ``EncodeRequestRow, thm := some ``encodeRequestRow_proven, notes := limits },
  { id := "http-conn-close", pyFile := "Lib/http/client.py"
    pyFns := ["HTTPConnection.close"]
    statement := "Idle at once; then the socket and the response are forgotten before each is closed, and the response is closed also if closing the socket raises, whose exception goes on. The lines in the buffer stay. No other function has this outcome for every state of the object and every outside. At least three wrong ones are refuted for each: the response is not closed; nor the socket; an exception of the socket leaves the response open; the state stays."
    source := "Lib/http/client.py:1075-1087", status := .proven
    prop := ``ConnCloseRow, thm := some ``connCloseRow_proven, notes := "As the buffer is not emptied (:1075-1087), the lines of a request that was begun and not ended go out before those of the next one. " ++ limits },
  { id := "http-send", pyFile := "Lib/http/client.py"
    pyFns := ["HTTPConnection.send"]
    statement := "Without a socket it connects, or raises NotConnected if auto_open is off. With a debug level the data is printed. What has read is read in blocks of blocksize, a text as Latin-1, each after an audit event given to sendall, whose exceptions pass. Else one audit event and sendall(data); a TypeError of that means the items of data, one sendall for each, without more events, or if it has none a TypeError that names the type. No other function has this outcome for every state of the object and every outside. At least three wrong ones are refuted for each: a closed connection is always NotConnected; a file is sent as it is; a TypeError passes; every exception means the items."
    source := "Lib/http/client.py:1089-1124", status := .proven
    prop := ``SendRow, thm := some ``sendRow_proven, notes := limits },
  { id := "http-tunnel", pyFile := "Lib/http/client.py"
    pyFns := ["HTTPConnection._tunnel"]
    statement := "A host with a control character, a space or DEL is a ValueError before anything else. Then the host as IDNA, the version as ASCII, and the headers, whose names and values are checked; one send of the whole request, a host with a ':' in brackets; a response of the class, without debug level; its status line and its header lines, which stay for get_proxy_response_headers and are printed as UTF-8 with a debug level; a status other than 200 closes the connection and is an OSError; and the response is closed however that ends. No other function has this outcome for every state of the object and every outside. At least three wrong ones are refuted for each: the headers not sent; any status will do; the response stays open; the lines are not kept; bad hosts pass."
    source := "Lib/http/client.py:1005-1044", status := .proven
    prop := ``TunnelRow, thm := some ``tunnelRow_proven, notes := limits },
  { id := "http-connect", pyFile := "Lib/http/client.py"
    pyFns := ["HTTPConnection.connect", "HTTPSConnection.connect"]
    statement := "HTTPConnection: an audit event; the socket, by create_connection with the host, port, timeout and source address; TCP_NODELAY, where only an OSError with ENOPROTOOPT is passed over; and the tunnel, if a host is set for it. The socket stays if one of the last two raises. HTTPSConnection: that, and then the socket is wrapped by the context for the name of the server, the host of the tunnel if there is one; if this raises, the bare socket stays. No other function has these outcomes for every state of the object and every outside. At least three wrong ones are refuted for each: every exception of TCP_NODELAY passes; none does; no tunnel; no audit event. the socket is not wrapped; always for the host of the connection; wrapped before the tunnel."
    source := "Lib/http/client.py:1060-1073 and 1533-1544", status := .proven
    prop := ``ConnectRow, thm := some ``connectRow_proven, notes := limits },
  { id := "http-conn-init", pyFile := "Lib/http/client.py"
    pyFns := ["HTTPConnection.__init__", "_create_https_context", "HTTPSConnection.__init__"]
    statement := "HTTPConnection: host and port by _get_hostport, then the check of the host; what is left is idle, without socket, response, lines and tunnel. _create_https_context(http_version): the default context of ssl; for version 11 the protocol 'http/1.1' is offered; and if its post_handshake_auth is not None, it is switched on. HTTPSConnection: that of HTTPConnection with the port 443, and then the context that is given, else a new one. No other function has these outcomes for every state of the object and every outside. At least three wrong ones are refuted for each: the port 80 for every class; the host not checked; the limit on headers lost. the protocol always offered; never; post_handshake_auth not looked at. always a new context; no context; the port 80."
    source := "Lib/http/client.py:917-939, 856-866 and 1521-1531", status := .proven
    prop := ``ConnInitRow, thm := some ``connInitRow_proven, notes := limits },
  { id := "http-set-tunnel", pyFile := "Lib/http/client.py"
    pyFns := ["HTTPConnection.set_tunnel", "HTTPConnection.get_proxy_response_headers"]
    statement := "set_tunnel: a RuntimeError with a socket. Else host and port by _get_hostport, and the headers; and if none of them is Host, in any case of letters, one is added at the end, with the host as IDNA, ':' and the port. get_proxy_response_headers: None before a tunnel; else a message parsed from the lines that _tunnel kept. No other function has these outcomes for every state of the object and every outside. At least three wrong ones are refuted for each: allowed with a socket; a Host although there is one in other letters; no Host; the headers lost. a message without lines before a tunnel; None always; the first line only."
    source := "Lib/http/client.py:941-975 and 1046-1058", status := .proven
    prop := ``SetTunnelRow, thm := some ``setTunnelRow_proven, notes := limits },
  { id := "http-putheader", pyFile := "Lib/http/client.py"
    pyFns := ["HTTPConnection.putheader"]
    statement := "Only between putrequest and endheaders, else a CannotSendHeader. The name as ASCII, or bytes as they are, and a ValueError if it is empty, begins with white space or has a ':', CR or LF; then the values, one after the other: a text as Latin-1, an int in digits, what has encode by that, else the object itself, which must be bytes; a LF without a space or tab after it, or a CR without these or a LF, is a ValueError. Then one line, with the values joined by CR LF and a tab. No other function has this outcome for every state of the object and every outside. At least three wrong ones are refuted for each: in every state; the name not checked; only the first value; the values joined by a comma; a value with a line feed passes."
    source := "Lib/http/client.py:1354-1380", status := .proven
    prop := ``PutheaderRow, thm := some ``putheaderRow_proven, notes := limits },
  { id := "http-putrequest", pyFile := "Lib/http/client.py"
    pyFns := ["HTTPConnection.putrequest"]
    statement := "A response whose file is gone is forgotten. Only when idle, else a CannotSendRequest with the state; the state is changed before the checks. The method and the target, '/' for an empty one, are checked, and the line is made as ASCII. For HTTP/1.1 follow, unless they are to be skipped, Host and 'Accept-Encoding: identity'. Host is the netloc of a target that begins with 'http', without the zone of an IPv6 address; else the host of the tunnel with its port, or that of the connection, in brackets if it has a ':', and the port only if it is not the default one. No other function has this outcome for every state of the object and every outside. At least three wrong ones are refuted for each: in every state; Host always, or never; no Accept-Encoding; an empty target stays empty; a closed response still counts."
    source := "Lib/http/client.py:1198-1323", status := .proven
    prop := ``PutrequestRow, thm := some ``putrequestRow_proven, notes := limits },
  { id := "http-send-output", pyFile := "Lib/http/client.py"
    pyFns := ["HTTPConnection._read_readable", "HTTPConnection._send_output"]
    statement := "_read_readable: two texts with a debug level, and the blocks of read(blocksize) up to a false one, a text as Latin-1, each read when the one before has been dealt with. _send_output: the lines, forgotten first, joined by CR LF, with an empty line after them, in one send. Then the body, if it is not None: the blocks of what has read; one item for what memoryview takes; else the items, or a TypeError that names the type. A false item is passed over; for HTTP/1.1 and a chunked body each is one chunk, with len of the item in hexadecimal digits, and at the end comes the last chunk. No other function has these outcomes for every state of the object and every outside. At least three wrong ones are refuted for each: one block; a text file as it is; all blocks before the first body. the lines stay; no last chunk; never chunked; the body in one send with the head."
    source := "Lib/http/client.py:1133-1142 and 1144-1196", status := .proven
    prop := ``SendOutputRow, thm := some ``sendOutputRow_proven, notes := limits },
  { id := "http-endheaders", pyFile := "Lib/http/client.py"
    pyFns := ["HTTPConnection.endheaders"]
    statement := "Only between putrequest and itself, else a CannotSendHeader; the state is changed before anything is sent; then _send_output. No other function has this outcome for every state of the object and every outside. At least three wrong ones are refuted for each: in every state; the state changed only after the body is sent; the body not sent."
    source := "Lib/http/client.py:1382-1393", status := .proven
    prop := ``EndheadersRow, thm := some ``endheadersRow_proven, notes := limits },
  { id := "http-content-length", pyFile := "Lib/http/client.py"
    pyFns := ["HTTPConnection._get_content_length"]
    statement := "For None 0 with PATCH, POST or PUT, in any case of letters, else None; None for what has read; the number of bytes for what memoryview takes; the number of characters of a str; else None. No other function has this outcome for every state of the object and every outside. At least three wrong ones are refuted for each: 0 for every method; the length of a file is 0; len of a buffer; None for a text."
    source := "Lib/http/client.py:886-915", status := .proven
    prop := ``ContentLengthRow, thm := some ``contentLengthRow_proven, notes := limits },
  { id := "http-request", pyFile := "Lib/http/client.py"
    pyFns := ["HTTPConnection.request", "HTTPConnection._send_request"]
    statement := "The same for both. putrequest, which leaves Host and Accept-Encoding out if they are among the headers, in any case of letters. The framing: with a Content-Length among the headers nothing is added, and it is not chunked; with a Transfer-Encoding encode_chunked says whether it is; else the length is found out and written, or if that fails for a body, 'Transfer-Encoding: chunked', and it is, with a text for a debug level. Then the headers, in order; a str as the body in Latin-1, by _encode; and endheaders. No other function has these outcomes for every state of the object and every outside. At least three wrong ones are refuted for each: Host twice; no framing of the body; the headers not sent; always chunked; a text as it is."
    source := "Lib/http/client.py:1395-1398 and 1400-1444", status := .proven
    prop := ``RequestRow, thm := some ``requestRow_proven, notes := "The text for the debug level is made by %, which raises for a tuple that is not of one item, as http-debug-tuple-body says. " ++ limits },
  { id := "http-getresponse", pyFile := "Lib/http/client.py"
    pyFns := ["HTTPConnection.getresponse"]
    statement := "A response whose file is gone is forgotten. Only after a request, and when no response is open, else a ResponseNotReady with the state. The response is made and begun, with the limit on headers of the connection; a ConnectionError of that closes the connection too. Then the connection is idle; it is closed if the response says so, else it keeps the response. Every exception, also of that closing, closes the response and goes on. No other function has this outcome for every state of the object and every outside. At least three wrong ones are refuted for each: in every state; the connection is never closed; always closed; the limit on headers lost; the response stays open after an exception; every exception closes the connection."
    source := "Lib/http/client.py:1446-1509", status := .proven
    prop := ``GetresponseRow, thm := some ``getresponseRow_proven, notes := limits },
  { id := "http-fields", pyFile := "Lib/http/client.py"
    pyFns := ["HTTPResponse.isclosed", "HTTPResponse.info", "HTTPResponse.getcode", "HTTPResponse.geturl", "HTTPResponse.readable", "HTTPResponse.__iter__", "HTTPConnection.set_debuglevel", "HTTPConnection._output", "HTTPConnection._is_textIO"]
    statement := "Constant bodies and bodies that read or set one field, for every state. isclosed: whether the file is gone, not the flag of close. info, getcode, geturl: the headers, the status, and the attribute url, which only urllib sets, else an AttributeError. readable: True. __iter__: the response itself. None of them changes the state or calls anything. set_debuglevel sets this field and nothing else. _output puts one more line at the end of the buffer and sends nothing. _is_textIO: isinstance of io.TextIOBase, which no None, bytes, str or int is. A wrong function is refuted for each."
    source := "Lib/http/client.py:477-485, 813-834, 848-853, 836-846, 471-473, 808-809, 997-998, 1126-1131 and 880-883", status := .proven
    prop := ``FieldsRow, thm := some ``fieldsRow_proven, notes := limits },
  { id := "http-exceptions", pyFile := "Lib/http/client.py"
    pyFns := ["UnknownProtocol.__init__", "IncompleteRead.__init__", "IncompleteRead.__repr__", "BadStatusLine.__init__", "LineTooLong.__init__", "RemoteDisconnected.__init__"]
    statement := "What the constructors set, for all arguments that are None, a str, bytes or an int. UnknownProtocol: the version as args and as the attribute version. IncompleteRead: only partial in args, both as attributes; its repr has the number of bytes, and what is missing if expected is not None, also for 0. LineTooLong: the text with _MAXLINE and the kind of line. BadStatusLine: a line that is false is replaced by its repr; it is args and the attribute line. RemoteDisconnected: line is \"''\", and args are those that OSError keeps. A wrong function is refuted for each."
    source := "Lib/http/client.py:1560-1562, 1571-1574, 1575-1581, 1597-1601, 1604-1606 and 1609-1611", status := .proven
    prop := ``ExcsRow, thm := some ``excsRow_proven, notes := "RemoteDisconnected with keyword arguments, a TypeError of OSError, is not modelled. " ++ limits },
  { id := "http-matching-headers", pyFile := "Lib/http/client.py"
    pyFns := ["HTTPMessage.getallmatchingheaders"]
    statement := "Of the lines of keys(), those that begin with the name and a ':', in any case of letters, each with the lines after it that begin with white space, in order. As keys() of a message has names without a ':', the list is empty unless a name has one; the module does not call this function. Wrong functions are refuted."
    source := "Lib/http/client.py:201-222", status := .proven
    prop := ``MatchingsRow, thm := some ``matchingsRow_proven, notes := limits },
  { id := "http-chunked-law", pyFile := "Lib/http/client.py"
    pyFns := ["HTTPResponse.read", "HTTPResponse.read1", "HTTPResponse.readinto", "HTTPResponse.readline", "HTTPResponse.peek", "HTTPResponse._get_chunk_left", "HTTPResponse._read_next_chunk_size", "HTTPResponse._read_and_discard_trailer", "HTTPResponse._read_chunked", "HTTPResponse._readinto_chunked", "HTTPResponse._read1_chunked", "HTTPResponse._peek_chunked", "HTTPResponse._safe_read", "HTTPResponse._safe_readinto"]
    statement := "The bytes of a chunked body do not depend on how it is cut, nor on how it is read. The body is given by a grammar that has all bodies of RFC 9112, section 7.1, with lines within the limits, and more: sizes with extensions, chunks, the chunk of size 0 and a trailer. The file is any one that keeps what io.BufferedReader promises. After any calls of read, read1, readinto, readline and peek, with any numbers, and a last read(), the caller has the body; the file is closed, and nothing after the body has been read. No call gives less than one byte before the end of the body, unless it asks for none. A file in memory with any bytes, and a socket that keeps what it is sent, are shown to have all that is asked of them."
    source := "Lib/http/client.py:487-525, 705-722, 527-559, 733-748, 724-731, 602-624, 561-575, 577-600, 626-644, 646-668, 750-762, 764-775, 670-695 and 697-703", status := .proven
    prop := ``ChunkedReads, thm := some ``chunkedReads_proven, notes := "The grammar is stated apart from the code but for the size, which is read by the same int to the base 16, so signs, '0x' and '_' are in it; any two bytes may follow a chunk, and a line may end in a line feed alone. The response is after begin, at the start of its body, and not for HEAD, whose body is empty. " ++ "Limits: a caller is a list of calls that does not look at the bytes between them; _MAXLINE is at least 2 and _MIN_READ_BUF_SIZE above 0. " ++ limits },
  { id := "http-length-law", pyFile := "Lib/http/client.py"
    pyFns := ["HTTPResponse.read", "HTTPResponse.read1", "HTTPResponse.readinto", "HTTPResponse.readline", "HTTPResponse._safe_read"]
    statement := "A body with a length is never read beyond it. After any calls of read(n) with n not negative, read1, readinto and readline, what they gave is the beginning of the stream, not more than the length, and only that has left the stream; if the file is closed by then, it is all that there is of the body. A last read() completes the body, or raises an IncompleteRead with exactly the bytes that there were after those calls and the number that is missing; and it closes the file. A file in memory with any bytes, and a socket that keeps what it is sent, are shown to have all that is asked of them."
    source := "Lib/http/client.py:487-525, 705-722, 527-559, 733-748 and 670-695", status := .proven
    prop := ``LengthReads, thm := some ``lengthReads_proven, notes := "The response is after begin, and not for HEAD; read(None), read(-1) and peek are not among the calls before the last. " ++ limits },
  { id := "http-writes-law", pyFile := "Lib/http/client.py"
    pyFns := ["HTTPConnection._send_output", "HTTPConnection.send"]
    statement := "For a chunked body that is an iterable of bytes, on an open connection of HTTP/1.1 without a debug level, _send_output writes the lines, each with its CR LF, an empty line, and a body from which every reader that follows the grammar of RFC 9112 gets the items one after the other; the empty ones are left out. An HTTPResponse is such a reader, by http-chunked-law. A file in memory with any bytes, and a socket that keeps what it is sent, are shown to have all that is asked of them."
    source := "Lib/http/client.py:1144-1196 and 1089-1124", status := .proven
    prop := ``WritesChunks, thm := some ``writesChunks_proven, notes := limits },
  { id := "http-head-law", pyFile := "Lib/http/client.py"
    pyFns := ["HTTPConnection.putrequest", "HTTPConnection.putheader"]
    statement := "After a putrequest on a connection with an empty buffer, and any calls of putheader, all of them successes, if the text of the version has no line feed: the first line is 'method target version' and has no line feed; every other line begins with a character of a name, not with white space, and has a space or tab after each line feed in it."
    source := "Lib/http/client.py:1198-1323 and 1354-1380", status := .proven
    prop := ``HeadLaw, thm := some ``headLaw, notes := limits },
  { id := "http-unique-head-law", pyFile := "Lib/http/client.py"
    pyFns := []
    statement := "The lines of such a head, each with a CR LF, an empty line and a body can be read in one way only: if two heads and bodies give the same bytes, they have the same lines and the same body."
    source := "Lib/http/client.py:1144-1196", status := .proven
    prop := ``UniqueLaw, thm := some ``uniqueLaw, notes := "A lemma about the format; it is not about one function. " },
  { id := "http-order-law", pyFile := "Lib/http/client.py"
    pyFns := ["HTTPConnection.putrequest", "HTTPConnection.putheader", "HTTPConnection.endheaders", "HTTPConnection.getresponse", "HTTPConnection.close"]
    statement := "The states allow exactly the documented order: putrequest, any number of putheader, endheaders, getresponse, and again; close at any time. A success is possible only where that order allows the call, and leads to the state after it. Everywhere else the call raises CannotSendRequest or ResponseNotReady with the state, or CannotSendHeader, without a call to the outside, and leaves the connection as it is, but that a response whose file is gone is forgotten. getresponse with a response that is still open is refused too."
    source := "Lib/http/client.py:1198-1323, 1354-1380, 1382-1393, 1446-1509 and 1075-1087", status := .proven
    prop := ``OrderLaw, thm := some ``orderLaw, notes := limits },
  { id := "http-chunk-size-len", pyFile := "Lib/http/client.py"
    pyFns := ["HTTPConnection._send_output"]
    statement := "The size line of a chunk is the number of its bytes, for every item that memoryview takes. False: it is len(chunk), so array.array('H', [1, 2, 3]) as a body in chunks is 6 bytes with the size 3."
    source := "Lib/http/client.py:1188-1191", status := .refuted
    prop := ``ChunkSizeIsBytes, thm := some ``chunkSizeIsBytes_refuted, bug := some "corelibs-http-chunk-size-len", notes := limits },
  { id := "http-short-chunk-partial", pyFile := "Lib/http/client.py"
    pyFns := ["HTTPResponse._read_chunked"]
    statement := "If the connection ends inside a chunk, the IncompleteRead of read() has the bytes of that chunk, as it has them for a body with a length. False: they were read, and are lost."
    source := "Lib/http/client.py:626-644", status := .refuted
    prop := ``ShortChunkKept, thm := some ``shortChunkKept_refuted, bug := some "corelibs-http-short-chunk-partial", notes := limits },
  { id := "http-debug-tuple-body", pyFile := "Lib/http/client.py"
    pyFns := ["HTTPConnection._send_request"]
    statement := "A debug level changes only what is printed. False: with one, a request whose body is a tuple is a TypeError of the operator %, as the text for the debug level is made by % with the body itself."
    source := "Lib/http/client.py:1427-1430", status := .refuted
    prop := ``DebugOnlyPrints, thm := some ``debugOnlyPrints_refuted, bug := some "corelibs-http-debug-tuple-body", notes := limits },
  { id := "http-tunnel-ipv6-host", pyFile := "Lib/http/client.py"
    pyFns := ["HTTPConnection.set_tunnel"]
    statement := "The Host header that set_tunnel adds has an IPv6 address in brackets, as the CONNECT line and the Host header of putrequest have it. False: set_tunnel('::1', 443) gives 'Host: ::1:443'."
    source := "Lib/http/client.py:972-975", status := .refuted
    prop := ``TunnelHostBrackets, thm := some ``tunnelHostBrackets_refuted, bug := some "corelibs-http-tunnel-ipv6-host", notes := limits }
]

end PyLean.CoreLibs.HttpMod

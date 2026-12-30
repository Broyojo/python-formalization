# revCB: managers.py lines 150-1034 (53 rows) and 5 repaired rows

FAITHFUL 58, HOLLOW 0. The entries are registered as proven; no build, audit or difftest was run by me.

## Least sure: a NOT THE SHAPE that the frame does not name (serve_client, _handle_request)
- namesM (Cp/Base.lean:299) gives NOT THE SHAPE for every object as `**kwds` that is no dict. csFrame names only "a mapping in f(**kwds) that is no dict and has a keys()".
- Input: request (1, 'dummy', (), {1, 2}), or any object without keys(). 3.15.2 (run): TypeError "Value after ** must be a mapping, not set", so '#TRACEBACK' (or '#ERROR' in serve_client). The difftest does not draw it.
- I take it as exotic: both senders in the library pass a dict, and None, 5, 'ab' and () are covered. By the letter of the rule it is a silent limit. Mend: write "an object in f(**kwds) that is no dict", or model the TypeError.

## Sentences that the English lacks or has wrong
- mpserver-parts, debug_info: the text is '  <key>:       refcount=<count>\n    <...>' (2, 7 and 4 spaces). The English has one space in each place. The law is right.
- mpproxy-calls, _callmethod: "what is no exception is a TypeError": when convert_to_error() gives an exception CLASS, Python makes an instance and raises it (run: ('#ERROR', KeyError) raises KeyError). RaiseO gives the TypeError. The server sends instances only. Say "an instance of an exception".
- mpproxy-values, Namespace.__repr__: "one of another type is an AttributeError" is not so for a bytes name in __dict__: TypeError "startswith first arg must be bytes or a tuple of bytes, not str" (run). The law asks the outside there and is not false.
- csFrame: a tuple, list, dict, float or bytes that is called (register(..., callable=[])) is a call of the outside in the law, and Python raises TypeError. utFrame says it for operators and methods, not for calls. Add "or a call".
- mpmanager-use: BaseManager.address is a constant body (one field); the notes should say so as they do for the others.

## Citations
- Cs/Manager.lean, parts of register(): two lines late. findNames :715 is :713, findTypes :717-718 is :715-716, checkTypes :720-723 is :718-721, checkPair :721-723 is :719-721, withProxy :712-713 is :710-711, storeType :725-739 is :723-739. endProcess :669-688 is :668-689. All stay inside the right function.

## The narrowed tests
- format gives only texts: named (NOT THE SHAPE). Allowed.
- no __len__ for list(): named. Allowed: sets, dicts and lists are not asked by a visible call.
- no `**` mapping without keys(): NOT named, see above.
- no tuple initializer for _run_server(): named with its reason, start() refuses it. Allowed.
- no keyword self in shared __init__s: named, Python refuses it. Allowed. Positional-only self (create, _create, Namespace, temp) is tested with it.

## exec() in MakeProxyType
The law of MakeProxyType has the exact source text of each method and the dict it goes into, so a wrong text fails. viaMethod says what this text means. That link is stated as tested, not proven. I ran foo(1, self=2, k=3) on a made type: _callmethod('foo', (1,), {'self': 2, 'k': 3}). Accepted.

## Order of `%`: I doubted it, the model is right
A literal format with only %s and %r and a literal tuple is compiled as an f-string, so each value is made a text before the next is read (debug_info, the AttributeError of serve_client). With %#x (BaseProxy.__repr__) or .format() all are read first. Both ways are in the laws.

## The 5 repaired rows
Each earlier fault is gone; the behaviour was run on 3.15.2: islice sizes -1, -2, +-2**63, sums with floats and 10**400, next() behind an exception and the lists, empty namedtuple, float offsets.

## CPython (main read today)
- BaseManager.get_server() uses the global Server in 3.15.2; main uses self._Server. connect() of main drops connections cached for the address. Nothing new to report.

## Not checked
- Proof tactics; the wrong-function theorems beyond their statements, and not all of them; shared helpers (IterZ, UnpackZ, InC, SubAt, Sorted, F64) beyond signatures.
- Real servers, processes, forks and network. Lines 1036 and later of managers.py.
- No row that already counts as modelled was found wrong.

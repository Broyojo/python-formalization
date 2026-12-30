# revBK: Lib/socket.py, 44 rows (38 FAITHFUL, 6 HOLLOW)

Limits that the English lacks
- socket-make (getaddrinfo): "The entries of _socket.getaddrinfo() are read all at once, before the first is converted." socket-connect says it, socket-make does not; the real function gives a list, so no common case is lost.
- socket-pairs (getfqdn): "The aliases of an object that is no list are read all at once after insert()."
- socket-make (send_fds): "That the message is a tuple and not a list is said only in words."
- socket-state (detach, family, type) and socket-io (seekable): "The call of super() is known by its name only; self is not among its arguments."
- socket-sendfile: "giveup_exc_type gives an exception"; now another answer is NOT THE SHAPE without a word in the entry.
- socket-connect: "the default object of timeout" is only the case that the argument is left out; http.client, smtplib and ftplib pass it.

The three limits of the authors
- getaddrinfo read all at once: in socket-connect, missing in socket-make. No common case is lost.
- Platform constants as parameters: in the common text of all entries, with the further parameters in the notes of socket-pairs and socket-connect.
- Clearing of exceptions only in words: in the notes of socket-connect.

Patterns
- An operator of an object gets a name of its own for += but not for -= (decref).
- Int plus float has no OverflowError (PlusBy with F64.ofInt); both send loops share it. MoreOne and LessOne add only 1 and are not touched by it.
- Error texts of + for tuple, list and bytes are missing (moreX); in socket-sendfile such an offset is a stated limit, in socket-files nothing is said of _io_refs.
- %i and the hash of a tuple are decided by the model where CPython asks the members or the object.
- The difftest has no __index__, no __isub__, no nested tuple in a mode, no long class name from read(), no huge answer of send(), and never passes the default timeout as an argument (left out only). All six defects are outside its generators.

Checked against 3.15.2 with stand-in objects: every difference in the six HOLLOW rows.

Not checked line by line: the proofs (*_iff) and the wrong functions beyond their names and claims; helpers of earlier modules (World, On, Attempt, With, InAt, KeyEq, IterX, fltInt, trim) were read as definitions, not compared with C again; the seeds and the 100% of the difftest were not run; the audit was not run.

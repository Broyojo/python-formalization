# rev36B: _sitebuiltins, _threading_local, codeop, hashlib, http, encodings (51 rows: 50 FAITHFUL, 1 HOLLOW)

## HOLLOW: Lib/_threading_local.py:42 _localimpl.create_dict (threading-local-impl)
LclCreate has ref(self, local_deleted) and ref(thread, thread_deleted) with the two functions as bare names. LclLocalGone and
LclThreadGone hold for ANY reference and ANY key. No conjunct says that local_deleted holds the second reference and self.key,
and thread_deleted the first reference and idt. So these pass: `def thread_deleted(_, idt=key)`, `def local_deleted(_, key=idt)`,
and wrthread and wrlocal exchanged in the two bodies.
Input that shows it: a thread that used a local ends. On 3.15.2 impl.dicts goes from 2 entries to 1; with idt=key it would stay 2 (reasoned, not run).
The notes say that the functions stand for themselves by name, but not that what they hold is unproven. The English is right.
The difftest asserts the name of the free variable, but puts the default (key, idt) in by itself, so it does not see this either.
Mend: give ref() the function with what it holds, e.g. [local_deleted, key] and [thread_deleted, idt], and one law that runs
create_dict() and then each function with the answers of the two ref() calls; wrong functions: the values exchanged.
This is the strict reading (coverage/review-2026-12-29-mock-patch-notes.md lists a like gap among sentences to add). The mirror itself is right.

## The questions of the task
- punycode: mended. m.write(b"bcher-kva"): AttributeError; seek(0), seek(2), seek(5): ('bücher', 9); seek(6), seek(9): AttributeError.
  The decoder leaves the position where it is. Same as the law.
- final: of the ten coder rows, only an argument that the law does not use was added, with a wrong function for each form.
- search_function: lengths 3 to 8, None, a list, members that cannot be called, seven members with None: as the law says. The bug
  record reproduces; main has the same two lines (Lib/encodings/__init__.py:133-134, read today).
- codeop: the last compile does not get the flags; the law says so, and ONLY_AST gives a code object on 3.15.2.
- _Printer has no prompt loop with keys in 3.15.2: __call__ hands the text to a pager. Nothing is missing.
- HTTPStatus and HTTPMethod: the tables are data, and the entry says that they are not in the laws.

## Sentences to add or change (no verdict changed)
- charset-base64-codec: "an array or a memoryview counts its items, which may be wider than a byte" does not fit base64: wider
  items are a TypeError of encodebytes() and decodebytes() ("expected single byte elements, not 'H' from array"), before len().
  It speaks of base64_encode and base64_decode, which are not among my rows.
- encodings-search-function and hashlib-constructors: the dicts are asked and not computed. The frames say it. A corollary for a
  plain dict (get_builtin_constructor('sha256') is _sha2.sha256; a second search gives the same object) would be stronger.
- hashlib-new: a set as the name is no TypeError of `in` (a set is looked up as a frozenset) but one of _hashlib.new(); not said.
- codeop frame: "Flags are ints, or objects": None is a TypeError in _compile(), and the law has it; say so.

## CPython
No new bug claimed. codeop on main hands incomplete_input on in the last call, so that function has changed there; not looked into.

## Not checked
No build, audit or difftest. Shared steps (ReadP, MethK, Called, Caught, For, WithO, LenZ, ItemAt) and proofs taken as given.
The unchanged parts of the laws of punycode, uu and the other coders were not derived again. python -O was not run.
The pager, pydoc.help() and a failing _pyrepl import were only read.

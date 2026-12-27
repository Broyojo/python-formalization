# Checks for the linecache decoding fix

Date: 2026-12-27. Bug record: `bugs/corelibs-linecache-getline-raises.yaml`.

## What was found beyond the record

- The `LookupError` comes from `line.decode(encoding)` in `tokenize.detect_encoding()`, not from `TextIOWrapper` as
  the record says.
- The loader path (`module_globals` or `lazycache()`) caught only `ImportError` and `OSError`. There even an unknown
  codec (`SyntaxError`) or a plain `UnicodeDecodeError` gets out. This is the more realistic case: with a Latin-1
  module in a zip file, `traceback.print_exc()` and `format_exc()` raise. The traceback for an *uncaught* exception is
  still printed, without the source line. The record does not mention this yet.
- `_read_from_archive()` (new in gh-157146) has the same gap for `hex` and `undefined`.

Of the codecs in `Lib/encodings`, base64, hex, quopri, rot13, uu and zlib give `LookupError`, `undefined` gives
`UnicodeError`; every other one gives a line or `''`.

## Why linecache and not tokenize

- The promise "never raise" is linecache's. The last fix of this kind, gh-92336 (PR 94410, backported to 3.10 and
  3.11), widened the same `except` line; gh-122170 (PR 122176, backported) added `ValueError` around `os.stat()`.
- A change in tokenize would not help when a loader's `get_source()` raises, so linecache needs a change anyway.
- For tokenize: its docstring promises `SyntaxError` for "an invalid charset", `compile()` gives `SyntaxError` for
  these files, and gh-48271 and gh-59195 went that way. It would also help `trace`, `pdb`, `tabnanny` and IDLE. But it
  changes what a public function raises. It could be a separate issue.

## Duplicate search (python/cpython, `--include-prs`, open and closed, unquoted words)

| Query | Relevant results |
|---|---|
| linecache LookupError / linecache UnicodeError | none (#47712, #142778 unrelated) |
| linecache SyntaxError | #94436 (open: remember failed files) |
| linecache UnicodeDecodeError | #92336, #46026, #55935 (closed), #94436 |
| linecache encoding / linecache coding cookie | #55935, #54544 (closed) |
| linecache getline exception | #122170, #68026 (closed, other exceptions) |
| updatecache | #157146, #122170, #46026, #94436 |
| not a text encoding source / tokenize open LookupError | none |
| traceback LookupError encoding | none |
| detect_encoding | #59195, #48271 (closed), #67486 (open, text readline) |
| tokenize non-text codec cookie | none |
| zipimport get_source encoding / zipimporter get_source UnicodeDecodeError | none |
| zipimport latin-1 source / zipimport coding cookie | none |
| linecache zipimport / linecache zip encoding | #157146 (closed) |
| linecache get_source loader exception / linecache lazycache | #76978, #122071 (open, other problems) |
| traceback zip UnicodeDecodeError | #153679 (closed, file names) |

**No duplicate found.** Open PR 164290 (gh-76978) removes the `else:` branch right after the first `except` changed
here. Whichever is merged second will need a small conflict resolved.

## Tests

Linux x86_64, existing main build c76d734c1d (2026-12-05, 3.16.0a2+dev). Nothing was built: a copy of `Lib` with the
patched files was put first on `PYTHONPATH`. `linecache` is a frozen module, so `PYTHON_FROZEN_MODULES=off` is needed
for the patched file to be used; in a normal checkout run `make` before testing by hand.

- Both issue examples fail as described on 3.14.4, 3.15.2 and main. With the fix the first prints `''`, the
  second the traceback with its source line.
- New tests on the unpatched `linecache.py`: `NonTextEncoding` and `UndefinedEncoding` (2 each),
  `test_loader_undecodable_source` (all 4 subtests), `test_encoding_declaration` (extended) and
  `test_non_text_encoding` all fail. With the fix all pass.
- With this fix and the singledispatch one together: `-m test test_functools test_linecache test_traceback
  test_tokenize`: SUCCESS, 980 run, 2 skipped (973 before).
- test_zipimport, test_warnings, test_pdb, test_doctest: pass. test_inspect has the same 3 failures with and without
  the fix (`TestModuleCLI.test_details_option_*`), so they come from the test setup or the build.
- `git apply --check` is clean on ef1fce0 (`vendor/cpython-main`) and on main of today (70b1dbcd5e).

The directory on the test machine was deleted; no processes were left running.

## Questions a reviewer might ask

- *Should `zipimporter.get_source()` honour the coding cookie?* Probably, with `decode_source()` as other loaders do.
  That is a separate bug; other loaders can fail to decode as well, so linecache should cope anyway.
- *Does `LookupError` hide bugs?* It includes `KeyError` and `IndexError`, so such errors inside a loader's
  `get_source()` are now silent. Loaders should raise `ImportError`, and the docs promise no exception.
- *Why not `except Exception`?* It would also hide unrelated errors. A loader that raises, say, `AttributeError` still
  gets through, so "never" is still not literally true.
- *One issue or two?* Both cases break the same promise in the same function. They can be split if asked.
- *Backport?* 3.14 and 3.15 are affected; they have `_read_from_archive()` since PRs 159213 and 157269. The 3.14.4
  tested here predates that.

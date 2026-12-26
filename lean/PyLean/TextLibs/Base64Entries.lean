import PyLean.Registry
import PyLean.TextLibs.Base64MainWrong
import PyLean.TextLibs.Base64Files
import PyLean.TextLibs.Base64Wrong
import PyLean.TextLibs.Base64Diff

/-! The registry entries of `Lib/base64.py` for its bodies (Base64Spec.lean) and their exact results (Base64Laws.lean,
Base64Files.lean). -/

namespace PyLean.TextLibs

open PyLean.Registry
open PyLean.TextLibs.Base64

/-- What the statements leave out. -/
def base64Limits : String := "Limits: __release_buffer__ is not modelled, import warnings does not fail, type(x).__name__ is a str, and a decoder's alphabet of a subclass of bytes (which only the __radd__ of altchars can give) hashes and compares as its bytes, so a __hash__ or __eq__ of its own, run by the dict of get_reverse_table (Modules/binascii.c:663-706), is outside."

def base64Tests : String := "Difftest base64.eff (B64Eff in difftest/textlibs_diff.py): the functions on scripted objects whose operations log, raise and change other arguments, comparing outcome, log and memory."

def base64Entries : List Entry := [
  { id := "textlibs-base64-bytes-from-decode-data-body", pyFile := "Lib/base64.py", pyFns := ["_bytes_from_decode_data"]
    statement := "_bytes_from_decode_data, whole body, for every argument and every world: each step in the order of the source, its exception being the outcome, up to the result."
    source := "Lib/base64.py:32-44", status := .proven
    prop := ``BytesFromDecodeBody, thm := some ``bytesFromDecodeBody_proven
    notes := "Mirror and statement in Base64Eff.lean and Base64Spec.lean; bytesFromDecode_unique: no other function satisfies the statement. Wrong functions rejected: wrongBytesFromDecode in Base64Wrong.lean. " ++ base64Limits ++ " " ++ base64Tests },
  { id := "textlibs-base64-bytes-from-decode-data-law", pyFile := "Lib/base64.py", pyFns := ["_bytes_from_decode_data"]
    statement := "_bytes_from_decode_data: bytes and an ASCII str give their bytes; a non-ASCII str is ValueError('string argument should contain only ASCII characters'); a bytearray is returned itself and any other buffer copied by tobytes; only a TypeError of the conversion is replaced, by 'argument should be a bytes-like object or ASCII string, not ' and the repr of the class name, and every other exception passes."
    source := "Lib/base64.py:32-44; docs: base64", status := .proven
    prop := ``BytesFromDecodeLaw, thm := some ``bytesFromDecodeLaw_proven
    notes := "Closed forms checked against python3 3.15.2 on random arguments." },
  { id := "textlibs-base64-b64encode-body", pyFile := "Lib/base64.py", pyFns := ["b64encode"]
    statement := "b64encode, whole body, for every argument and every world: each step in the order of the source, its exception being the outcome, up to the result."
    source := "Lib/base64.py:49-67", status := .proven
    prop := ``B64encodeBody, thm := some ``b64encodeBody_proven
    notes := "Mirror and statement in Base64Eff.lean and Base64Spec.lean; b64encode_unique: no other function satisfies the statement. Wrong functions rejected: wrongB64encode in Base64Wrong.lean. " ++ base64Limits ++ " " ++ base64Tests },
  { id := "textlibs-base64-b64encode-law", pyFile := "Lib/base64.py", pyFns := ["b64encode"]
    statement := "b64encode: for every object with a buffer, padded and wrapcol: the base64 in the alphabet with altchars as its last two, padding dropped unless padded, cut into lines of wrapcol rounded down to 4 (at least 4); ValueError below 0, OverflowError from 2**64; altchars of another length is ValueError('invalid altchars: ' + repr) before the data is looked at, a str of length 2 and an int are the TypeErrors of + and len; a str or non-buffer s is TypeError."
    source := "Lib/base64.py:49-67; docs: base64", status := .proven
    prop := ``B64encodeLaw, thm := some ``b64encodeLaw_proven
    notes := "Options are values of exact built-in types; buffer bytes are below 256 (ByteData); any other argument is in the -body entry. Closed forms checked against python3 3.15.2 on random arguments." },
  { id := "textlibs-base64-b64decode-body", pyFile := "Lib/base64.py", pyFns := ["b64decode"]
    statement := "b64decode, whole body, for every argument and every world: each step in the order of the source, its exception being the outcome, up to the result."
    source := "Lib/base64.py:70-132", status := .proven
    prop := ``B64decodeBody, thm := some ``b64decodeBody_proven
    notes := "Mirror and statement in Base64Eff.lean and Base64Spec.lean; b64decode_unique: no other function satisfies the statement. Wrong functions rejected: wrongB64decode in Base64Wrong.lean. " ++ base64Limits ++ " " ++ base64Tests },
  { id := "textlibs-base64-b64decode-law", pyFile := "Lib/base64.py", pyFns := ["b64decode"]
    statement := "b64decode: for bytes and ASCII str s and altchars and every validate, padded, ignorechars, canonical: exactly the result or error of the specification of a2b_base64; validate is True by default exactly when ignorechars is given; with ignorechars the alphabet ends in altchars, without they are translated and '+' or '/' outside altchars still counts, with the DeprecationWarning or FutureWarning (text, stacklevel 2) after a successful decode, whose exception replaces the result; altchars of a wrong length, non-ASCII str and non-buffers are refused with their texts."
    source := "Lib/base64.py:70-132; docs: base64", status := .proven
    prop := ``B64decodeLaw, thm := some ``b64decodeLaw_proven
    notes := "Options are values of exact built-in types; buffer bytes are below 256 (ByteData); any other argument is in the -body entry. Closed forms checked against python3 3.15.2 on random arguments." },
  { id := "textlibs-base64-standard-b64encode-body", pyFile := "Lib/base64.py", pyFns := ["standard_b64encode"]
    statement := "standard_b64encode, whole body, for every argument and every world: each step in the order of the source, its exception being the outcome, up to the result."
    source := "Lib/base64.py:135-140", status := .proven
    prop := ``StandardB64encodeBody, thm := some ``standardB64encodeBody_proven
    notes := "Mirror and statement in Base64Eff.lean and Base64Spec.lean; standardB64encode_unique: no other function satisfies the statement. Wrong functions rejected: wrongStandardB64encode in Base64Wrong.lean. " ++ base64Limits ++ " " ++ base64Tests },
  { id := "textlibs-base64-standard-b64encode-law", pyFile := "Lib/base64.py", pyFns := ["standard_b64encode"]
    statement := "standard_b64encode: for every object with a buffer the output is b2a_base64(s, newline=False); a str or non-buffer is TypeError."
    source := "Lib/base64.py:135-140; docs: base64", status := .proven
    prop := ``StandardB64encodeLaw, thm := some ``standardB64encodeLaw_proven
    notes := "Options are values of exact built-in types; buffer bytes are below 256 (ByteData); any other argument is in the -body entry. Closed forms checked against python3 3.15.2 on random arguments." },
  { id := "textlibs-base64-standard-b64decode-body", pyFile := "Lib/base64.py", pyFns := ["standard_b64decode"]
    statement := "standard_b64decode, whole body, for every argument and every world: each step in the order of the source, its exception being the outcome, up to the result."
    source := "Lib/base64.py:142-150", status := .proven
    prop := ``StandardB64decodeBody, thm := some ``standardB64decodeBody_proven
    notes := "Mirror and statement in Base64Eff.lean and Base64Spec.lean; standardB64decode_unique: no other function satisfies the statement. Wrong functions rejected: wrongStandardB64decode in Base64Wrong.lean. " ++ base64Limits ++ " " ++ base64Tests },
  { id := "textlibs-base64-standard-b64decode-law", pyFile := "Lib/base64.py", pyFns := ["standard_b64decode"]
    statement := "standard_b64decode: for bytes and ASCII str: the result or error of the specification of a2b_base64 with strict_mode=False, padded=True; a non-ASCII str is ValueError, a non-buffer TypeError."
    source := "Lib/base64.py:142-150; docs: base64", status := .proven
    prop := ``StandardB64decodeLaw, thm := some ``standardB64decodeLaw_proven
    notes := "Options are values of exact built-in types; buffer bytes are below 256 (ByteData); any other argument is in the -body entry. Closed forms checked against python3 3.15.2 on random arguments." },
  { id := "textlibs-base64-urlsafe-b64encode-body", pyFile := "Lib/base64.py", pyFns := ["urlsafe_b64encode"]
    statement := "urlsafe_b64encode, whole body, for every argument and every world: each step in the order of the source, its exception being the outcome, up to the result."
    source := "Lib/base64.py:155-165", status := .proven
    prop := ``UrlsafeB64encodeBody, thm := some ``urlsafeB64encodeBody_proven
    notes := "Mirror and statement in Base64Eff.lean and Base64Spec.lean; urlsafeB64encode_unique: no other function satisfies the statement. Wrong functions rejected: wrongUrlsafeB64encode in Base64Wrong.lean. " ++ base64Limits ++ " " ++ base64Tests },
  { id := "textlibs-base64-urlsafe-b64encode-law", pyFile := "Lib/base64.py", pyFns := ["urlsafe_b64encode"]
    statement := "urlsafe_b64encode: for every object with a buffer and both values of padded: the base64 in the URL-safe alphabet, padding dropped unless padded, with no '+' and no '/' in it; a str or non-buffer is TypeError."
    source := "Lib/base64.py:155-165; docs: base64", status := .proven
    prop := ``UrlsafeB64encodeLaw, thm := some ``urlsafeB64encodeLaw_proven
    notes := "Options are values of exact built-in types; buffer bytes are below 256 (ByteData); any other argument is in the -body entry. Closed forms checked against python3 3.15.2 on random arguments." },
  { id := "textlibs-base64-urlsafe-b64decode-body", pyFile := "Lib/base64.py", pyFns := ["urlsafe_b64decode"]
    statement := "urlsafe_b64decode, whole body, for every argument and every world: each step in the order of the source, its exception being the outcome, up to the result."
    source := "Lib/base64.py:167-193", status := .proven
    prop := ``UrlsafeB64decodeBody, thm := some ``urlsafeB64decodeBody_proven
    notes := "Mirror and statement in Base64Eff.lean and Base64Spec.lean; urlsafeB64decode_unique: no other function satisfies the statement. Wrong functions rejected: wrongUrlsafeB64decode in Base64Wrong.lean. " ++ base64Limits ++ " " ++ base64Tests },
  { id := "textlibs-base64-urlsafe-b64decode-law", pyFile := "Lib/base64.py", pyFns := ["urlsafe_b64decode"]
    statement := "urlsafe_b64decode: for bytes and ASCII str and every padded (default False): '-' and '_' translated, then the result or error of the specification of a2b_base64; '+' and '/' still count, with the FutureWarning (text, stacklevel 2) after a successful decode, whose exception replaces the result; a non-ASCII str is ValueError, a non-buffer TypeError."
    source := "Lib/base64.py:167-193; docs: base64", status := .proven
    prop := ``UrlsafeB64decodeLaw, thm := some ``urlsafeB64decodeLaw_proven
    notes := "Options are values of exact built-in types; buffer bytes are below 256 (ByteData); any other argument is in the -body entry. Closed forms checked against python3 3.15.2 on random arguments." },
  { id := "textlibs-base64-b32encode-body", pyFile := "Lib/base64.py", pyFns := ["b32encode"]
    statement := "b32encode, whole body, for every argument and every world: each step in the order of the source, its exception being the outcome, up to the result."
    source := "Lib/base64.py:231-232", status := .proven
    prop := ``B32encodeBody, thm := some ``b32encodeBody_proven
    notes := "Mirror and statement in Base64Eff.lean and Base64Spec.lean; b32encode_unique: no other function satisfies the statement. Wrong functions rejected: wrongB32encode in Base64Wrong.lean. " ++ base64Limits ++ " " ++ base64Tests },
  { id := "textlibs-base64-b32encode-law", pyFile := "Lib/base64.py", pyFns := ["b32encode"]
    statement := "b32encode: for every object with a buffer, padded and wrapcol: the base32, padding dropped unless padded, in lines of wrapcol rounded down to 8 (at least 8); ValueError below 0, OverflowError from 2**64; a str or non-buffer is TypeError."
    source := "Lib/base64.py:231-232; docs: base64", status := .proven
    prop := ``B32encodeLaw, thm := some ``b32encodeLaw_proven
    notes := "Options are values of exact built-in types; buffer bytes are below 256 (ByteData); any other argument is in the -body entry. Closed forms checked against python3 3.15.2 on random arguments." },
  { id := "textlibs-base64-b32hexencode-body", pyFile := "Lib/base64.py", pyFns := ["b32hexencode"]
    statement := "b32hexencode, whole body, for every argument and every world: each step in the order of the source, its exception being the outcome, up to the result."
    source := "Lib/base64.py:251-253", status := .proven
    prop := ``B32hexencodeBody, thm := some ``b32hexencodeBody_proven
    notes := "Mirror and statement in Base64Eff.lean and Base64Spec.lean; b32hexencode_unique: no other function satisfies the statement. Wrong functions rejected: wrongB32hexencode in Base64Wrong.lean. " ++ base64Limits ++ " " ++ base64Tests },
  { id := "textlibs-base64-b32hexencode-law", pyFile := "Lib/base64.py", pyFns := ["b32hexencode"]
    statement := "b32hexencode: as b32encode, in the extended hex alphabet."
    source := "Lib/base64.py:251-253; docs: base64", status := .proven
    prop := ``B32hexencodeLaw, thm := some ``b32hexencodeLaw_proven
    notes := "Options are values of exact built-in types; buffer bytes are below 256 (ByteData); any other argument is in the -body entry. Closed forms checked against python3 3.15.2 on random arguments." },
  { id := "textlibs-base64-b32decode-body", pyFile := "Lib/base64.py", pyFns := ["b32decode"]
    statement := "b32decode, whole body, for every argument and every world: each step in the order of the source, its exception being the outcome, up to the result."
    source := "Lib/base64.py:235-247", status := .proven
    prop := ``B32decodeBody, thm := some ``b32decodeBody_proven
    notes := "Mirror and statement in Base64Eff.lean and Base64Spec.lean; b32decode_unique: no other function satisfies the statement. Wrong functions rejected: wrongB32decode in Base64Wrong.lean. " ++ base64Limits ++ " " ++ base64Tests },
  { id := "textlibs-base64-b32decode-law", pyFile := "Lib/base64.py", pyFns := ["b32decode"]
    statement := "b32decode: for bytes and ASCII str s and map01 and every option: 0 reads as O and 1 as map01 (with or without casefold), then the case is folded only with casefold, then exactly the result or error of the specification of a2b_base32; map01 of another length than 1 is ValueError; s is converted before map01; the refusals of both with their texts."
    source := "Lib/base64.py:235-247; docs: base64", status := .proven
    prop := ``B32decodeLaw, thm := some ``b32decodeLaw_proven
    notes := "Options are values of exact built-in types; buffer bytes are below 256 (ByteData); any other argument is in the -body entry. Closed forms checked against python3 3.15.2 on random arguments." },
  { id := "textlibs-base64-b32hexdecode-body", pyFile := "Lib/base64.py", pyFns := ["b32hexdecode"]
    statement := "b32hexdecode, whole body, for every argument and every world: each step in the order of the source, its exception being the outcome, up to the result."
    source := "Lib/base64.py:256-264", status := .proven
    prop := ``B32hexdecodeBody, thm := some ``b32hexdecodeBody_proven
    notes := "Mirror and statement in Base64Eff.lean and Base64Spec.lean; b32hexdecode_unique: no other function satisfies the statement. Wrong functions rejected: wrongB32hexdecode in Base64Wrong.lean. " ++ base64Limits ++ " " ++ base64Tests },
  { id := "textlibs-base64-b32hexdecode-law", pyFile := "Lib/base64.py", pyFns := ["b32hexdecode"]
    statement := "b32hexdecode: for bytes and ASCII str and every option: the case folded only with casefold, then exactly the result or error of the specification of a2b_base32 in the extended hex alphabet; the refusals of the data with their texts."
    source := "Lib/base64.py:256-264; docs: base64", status := .proven
    prop := ``B32hexdecodeLaw, thm := some ``b32hexdecodeLaw_proven
    notes := "Options are values of exact built-in types; buffer bytes are below 256 (ByteData); any other argument is in the -body entry. Closed forms checked against python3 3.15.2 on random arguments." },
  { id := "textlibs-base64-b16encode-body", pyFile := "Lib/base64.py", pyFns := ["b16encode"]
    statement := "b16encode, whole body, for every argument and every world: each step in the order of the source, its exception being the outcome, up to the result."
    source := "Lib/base64.py:272-284", status := .proven
    prop := ``B16encodeBody, thm := some ``b16encodeBody_proven
    notes := "Mirror and statement in Base64Eff.lean and Base64Spec.lean; b16encode_unique: no other function satisfies the statement. Wrong functions rejected: wrongB16encode in Base64Wrong.lean. " ++ base64Limits ++ " " ++ base64Tests },
  { id := "textlibs-base64-b16encode-law", pyFile := "Lib/base64.py", pyFns := ["b16encode"]
    statement := "b16encode: for every object with a buffer and every wrapcol: upper-case hex; lines of wrapcol // 2 bytes counted from the left, 1 counting as 2; ValueError('Negative wrapcol') before the data is looked at; OverflowError when wrapcol // 2 is above 2**63; a str or non-buffer is TypeError."
    source := "Lib/base64.py:272-284; docs: base64", status := .proven
    prop := ``B16encodeLaw, thm := some ``b16encodeLaw_proven
    notes := "Options are values of exact built-in types; buffer bytes are below 256 (ByteData); any other argument is in the -body entry. Closed forms checked against python3 3.15.2 on random arguments." },
  { id := "textlibs-base64-b16decode-body", pyFile := "Lib/base64.py", pyFns := ["b16decode"]
    statement := "b16decode, whole body, for every argument and every world: each step in the order of the source, its exception being the outcome, up to the result."
    source := "Lib/base64.py:287-308", status := .proven
    prop := ``B16decodeBody, thm := some ``b16decodeBody_proven
    notes := "Mirror and statement in Base64Eff.lean and Base64Spec.lean; b16decode_unique: no other function satisfies the statement. Wrong functions rejected: wrongB16decode in Base64Wrong.lean. " ++ base64Limits ++ " " ++ base64Tests },
  { id := "textlibs-base64-b16decode-law", pyFile := "Lib/base64.py", pyFns := ["b16decode"]
    statement := "b16decode: for bytes and ASCII str: with casefold both cases are digits; without, a lower-case digit is binascii.Error('Non-base16 digit found'), or dropped when it is in ignorechars; other bytes of ignorechars are dropped, then 'Non-hexadecimal digit found', then 'Odd number of hexadecimal digits', else the bytes of the pairs; the refusals of the data and of ignorechars with their texts."
    source := "Lib/base64.py:287-308; docs: base64", status := .proven
    prop := ``B16decodeLaw, thm := some ``b16decodeLaw_proven
    notes := "Options are values of exact built-in types; buffer bytes are below 256 (ByteData); any other argument is in the -body entry. Closed forms checked against python3 3.15.2 on random arguments." },
  { id := "textlibs-base64-a85encode-body", pyFile := "Lib/base64.py", pyFns := ["a85encode"]
    statement := "a85encode, whole body, for every argument and every world: each step in the order of the source, its exception being the outcome, up to the result."
    source := "Lib/base64.py:313-334", status := .proven
    prop := ``A85encodeBody, thm := some ``a85encodeBody_proven
    notes := "Mirror and statement in Base64Eff.lean and Base64Spec.lean; a85encode_unique: no other function satisfies the statement. Wrong functions rejected: wrongA85encode in Base64Wrong.lean. " ++ base64Limits ++ " " ++ base64Tests },
  { id := "textlibs-base64-a85encode-law", pyFile := "Lib/base64.py", pyFns := ["a85encode"]
    statement := "a85encode: for every object with a buffer, foldspaces, wrapcol, pad and adobe: the output of the specification a85encode with each option in its place; ValueError below 0, OverflowError from 2**64; a str or non-buffer is TypeError."
    source := "Lib/base64.py:313-334; docs: base64", status := .proven
    prop := ``A85encodeLaw, thm := some ``a85encodeLaw_proven
    notes := "Options are values of exact built-in types; buffer bytes are below 256 (ByteData); any other argument is in the -body entry. Closed forms checked against python3 3.15.2 on random arguments." },
  { id := "textlibs-base64-a85decode-body", pyFile := "Lib/base64.py", pyFns := ["a85decode"]
    statement := "a85decode, whole body, for every argument and every world: each step in the order of the source, its exception being the outcome, up to the result."
    source := "Lib/base64.py:336-359", status := .proven
    prop := ``A85decodeBody, thm := some ``a85decodeBody_proven
    notes := "Mirror and statement in Base64Eff.lean and Base64Spec.lean; a85decode_unique: no other function satisfies the statement. Wrong functions rejected: wrongA85decode in Base64Wrong.lean. " ++ base64Limits ++ " " ++ base64Tests },
  { id := "textlibs-base64-a85decode-law", pyFile := "Lib/base64.py", pyFns := ["a85decode"]
    statement := "a85decode: for bytes and ASCII str and every foldspaces, adobe, ignorechars (default space, tab, newline, return, vertical tab) and canonical: exactly the result or error of the specification of a2b_ascii85; the refusals of the data with their texts."
    source := "Lib/base64.py:336-359; docs: base64", status := .proven
    prop := ``A85decodeLaw, thm := some ``a85decodeLaw_proven
    notes := "Options are values of exact built-in types; buffer bytes are below 256 (ByteData); any other argument is in the -body entry. Closed forms checked against python3 3.15.2 on random arguments." },
  { id := "textlibs-base64-b85encode-body", pyFile := "Lib/base64.py", pyFns := ["b85encode"]
    statement := "b85encode, whole body, for every argument and every world: each step in the order of the source, its exception being the outcome, up to the result."
    source := "Lib/base64.py:361-372", status := .proven
    prop := ``B85encodeBody, thm := some ``b85encodeBody_proven
    notes := "Mirror and statement in Base64Eff.lean and Base64Spec.lean; b85encode_unique: no other function satisfies the statement. Wrong functions rejected: wrongB85encode in Base64Wrong.lean. " ++ base64Limits ++ " " ++ base64Tests },
  { id := "textlibs-base64-b85encode-law", pyFile := "Lib/base64.py", pyFns := ["b85encode"]
    statement := "b85encode: for every object with a buffer, pad and wrapcol: the base85 of the data, zero-padded to 4 bytes with pad, in lines of wrapcol rounded down to 5 (at least 5); ValueError below 0, OverflowError from 2**64; a str or non-buffer is TypeError."
    source := "Lib/base64.py:361-372; docs: base64", status := .proven
    prop := ``B85encodeLaw, thm := some ``b85encodeLaw_proven
    notes := "Options are values of exact built-in types; buffer bytes are below 256 (ByteData); any other argument is in the -body entry. Closed forms checked against python3 3.15.2 on random arguments." },
  { id := "textlibs-base64-b85decode-body", pyFile := "Lib/base64.py", pyFns := ["b85decode"]
    statement := "b85decode, whole body, for every argument and every world: each step in the order of the source, its exception being the outcome, up to the result."
    source := "Lib/base64.py:374-382", status := .proven
    prop := ``B85decodeBody, thm := some ``b85decodeBody_proven
    notes := "Mirror and statement in Base64Eff.lean and Base64Spec.lean; b85decode_unique: no other function satisfies the statement. Wrong functions rejected: wrongB85decode in Base64Wrong.lean. " ++ base64Limits ++ " " ++ base64Tests },
  { id := "textlibs-base64-b85decode-law", pyFile := "Lib/base64.py", pyFns := ["b85decode"]
    statement := "b85decode: for bytes and ASCII str and every ignorechars and canonical: exactly the result or error (with its position) of the specification of a2b_base85; the refusals of the data with their texts."
    source := "Lib/base64.py:374-382; docs: base64", status := .proven
    prop := ``B85decodeLaw, thm := some ``b85decodeLaw_proven
    notes := "Options are values of exact built-in types; buffer bytes are below 256 (ByteData); any other argument is in the -body entry. Closed forms checked against python3 3.15.2 on random arguments." },
  { id := "textlibs-base64-z85encode-body", pyFile := "Lib/base64.py", pyFns := ["z85encode"]
    statement := "z85encode, whole body, for every argument and every world: each step in the order of the source, its exception being the outcome, up to the result."
    source := "Lib/base64.py:384-396", status := .proven
    prop := ``Z85encodeBody, thm := some ``z85encodeBody_proven
    notes := "Mirror and statement in Base64Eff.lean and Base64Spec.lean; z85encode_unique: no other function satisfies the statement. Wrong functions rejected: wrongZ85encode in Base64Wrong.lean. " ++ base64Limits ++ " " ++ base64Tests },
  { id := "textlibs-base64-z85encode-law", pyFile := "Lib/base64.py", pyFns := ["z85encode"]
    statement := "z85encode: as b85encode, in the Z85 alphabet."
    source := "Lib/base64.py:384-396; docs: base64", status := .proven
    prop := ``Z85encodeLaw, thm := some ``z85encodeLaw_proven
    notes := "Options are values of exact built-in types; buffer bytes are below 256 (ByteData); any other argument is in the -body entry. Closed forms checked against python3 3.15.2 on random arguments." },
  { id := "textlibs-base64-z85decode-body", pyFile := "Lib/base64.py", pyFns := ["z85decode"]
    statement := "z85decode, whole body, for every argument and every world: each step in the order of the source, its exception being the outcome, up to the result."
    source := "Lib/base64.py:398-406", status := .proven
    prop := ``Z85decodeBody, thm := some ``z85decodeBody_proven
    notes := "Mirror and statement in Base64Eff.lean and Base64Spec.lean; z85decode_unique: no other function satisfies the statement. Wrong functions rejected: wrongZ85decode in Base64Wrong.lean. " ++ base64Limits ++ " " ++ base64Tests },
  { id := "textlibs-base64-z85decode-law", pyFile := "Lib/base64.py", pyFns := ["z85decode"]
    statement := "z85decode: as b85decode, in the Z85 alphabet."
    source := "Lib/base64.py:398-406; docs: base64", status := .proven
    prop := ``Z85decodeLaw, thm := some ``z85decodeLaw_proven
    notes := "Options are values of exact built-in types; buffer bytes are below 256 (ByteData); any other argument is in the -body entry. Closed forms checked against python3 3.15.2 on random arguments." },
  { id := "textlibs-base64-encode-body", pyFile := "Lib/base64.py", pyFns := ["encode"]
    statement := "encode, whole body, for every argument and every world: each step in the order of the source, its exception being the outcome, up to the result."
    source := "Lib/base64.py:415-421", status := .proven
    prop := ``EncodeBody, thm := some ``encodeBody_proven
    notes := "Mirror and statement in Base64Eff.lean and Base64Spec.lean; encode_unique: no other function satisfies the statement. Wrong functions rejected: wrongEncode in Base64Wrong.lean. fuel bounds the passes of a loop; running out is modelFuel, never an outcome of Python, and textlibs-base64-encode-law says that a finite file ends within its length. " ++ base64Limits ++ " " ++ base64Tests },
  { id := "textlibs-base64-encode-law", pyFile := "Lib/base64.py", pyFns := ["encode"]
    statement := "encode: for every file whose reads give at least one and at most the asked number of bytes: one write for each 57 bytes, its base64 and a newline, in order, whatever the read sizes; the first failing write ends it, with the bytes after that line unread; a failing read ends it, with an unfinished line lost."
    source := "Lib/base64.py:415-421; docs: base64", status := .proven
    prop := ``EncodeFileLaw, thm := some ``encodeFileLaw_proven
    notes := "The hypotheses are what a file promises (Reads, Writes); fileW in Base64Wrong.lean is a world that meets them. Closed forms checked against python3 3.15.2 on random arguments." },
  { id := "textlibs-base64-decode-body", pyFile := "Lib/base64.py", pyFns := ["decode"]
    statement := "decode, whole body, for every argument and every world: each step in the order of the source, its exception being the outcome, up to the result."
    source := "Lib/base64.py:424-428", status := .proven
    prop := ``DecodeBody, thm := some ``decodeBody_proven
    notes := "Mirror and statement in Base64Eff.lean and Base64Spec.lean; decode_unique: no other function satisfies the statement. Wrong functions rejected: wrongDecode in Base64Wrong.lean. fuel bounds the passes of a loop; running out is modelFuel, never an outcome of Python, and textlibs-base64-decode-law says that a finite file ends within its length. " ++ base64Limits ++ " " ++ base64Tests },
  { id := "textlibs-base64-decode-law", pyFile := "Lib/base64.py", pyFns := ["decode"]
    statement := "decode: for every list of lines: one write for each line, what a2b_base64 gives for it, in order, up to the first empty line, failing readline, failing conversion (not written) or failing write."
    source := "Lib/base64.py:424-428; docs: base64", status := .proven
    prop := ``DecodeFileLaw, thm := some ``decodeFileLaw_proven
    notes := "The hypotheses are what a file promises (ReadsLines, Writes); fileW in Base64Wrong.lean is a world that meets them. Closed forms checked against python3 3.15.2 on random arguments." },
  { id := "textlibs-base64-input-type-check-body", pyFile := "Lib/base64.py", pyFns := ["_input_type_check"]
    statement := "_input_type_check, whole body, for every argument and every world: each step in the order of the source, its exception being the outcome, up to the result."
    source := "Lib/base64.py:430-443", status := .proven
    prop := ``InputTypeCheckBody, thm := some ``inputTypeCheckBody_proven
    notes := "Mirror and statement in Base64Eff.lean and Base64Spec.lean; inputTypeCheck_unique: no other function satisfies the statement. Wrong functions rejected: wrongInputTypeCheck in Base64Wrong.lean. " ++ base64Limits ++ " " ++ base64Tests },
  { id := "textlibs-base64-input-type-check-law", pyFile := "Lib/base64.py", pyFns := ["_input_type_check"]
    statement := "_input_type_check: a TypeError of memoryview becomes 'expected bytes-like object, not <class>' and any other exception passes; then a format other than c, b, B is 'expected single byte elements, not <repr> from <class>'; then ndim other than 1 is 'expected 1-D data, not <n>-D data from <class>'."
    source := "Lib/base64.py:430-443; docs: base64", status := .proven
    prop := ``InputTypeCheckLaw, thm := some ``inputTypeCheckLaw_proven
    notes := "Closed forms checked against python3 3.15.2 on random arguments." },
  { id := "textlibs-base64-encodebytes-body", pyFile := "Lib/base64.py", pyFns := ["encodebytes"]
    statement := "encodebytes, whole body, for every argument and every world: each step in the order of the source, its exception being the outcome, up to the result."
    source := "Lib/base64.py:446-453", status := .proven
    prop := ``EncodebytesBody, thm := some ``encodebytesBody_proven
    notes := "Mirror and statement in Base64Eff.lean and Base64Spec.lean; encodebytes_unique: no other function satisfies the statement. Wrong functions rejected: wrongEncodebytes in Base64Wrong.lean. " ++ base64Limits ++ " " ++ base64Tests },
  { id := "textlibs-base64-encodebytes-law", pyFile := "Lib/base64.py", pyFns := ["encodebytes"]
    statement := "encodebytes: for data that passes the check: the base64 of each 57 bytes with a newline after every line, b'' for empty data; the exceptions of _input_type_check otherwise, so a str is TypeError('expected bytes-like object, not str')."
    source := "Lib/base64.py:446-453; docs: base64", status := .proven
    prop := ``EncodebytesLaw, thm := some ``encodebytesLaw_proven
    notes := "Options are values of exact built-in types; buffer bytes are below 256 (ByteData); any other argument is in the -body entry. Closed forms checked against python3 3.15.2 on random arguments." },
  { id := "textlibs-base64-decodebytes-body", pyFile := "Lib/base64.py", pyFns := ["decodebytes"]
    statement := "decodebytes, whole body, for every argument and every world: each step in the order of the source, its exception being the outcome, up to the result."
    source := "Lib/base64.py:456-459", status := .proven
    prop := ``DecodebytesBody, thm := some ``decodebytesBody_proven
    notes := "Mirror and statement in Base64Eff.lean and Base64Spec.lean; decodebytes_unique: no other function satisfies the statement. Wrong functions rejected: wrongDecodebytes in Base64Wrong.lean. " ++ base64Limits ++ " " ++ base64Tests },
  { id := "textlibs-base64-decodebytes-law", pyFile := "Lib/base64.py", pyFns := ["decodebytes"]
    statement := "decodebytes: for data that passes the check: the result or error of the specification of a2b_base64 with default options; the exceptions of _input_type_check otherwise, so a str is TypeError('expected bytes-like object, not str')."
    source := "Lib/base64.py:456-459; docs: base64", status := .proven
    prop := ``DecodebytesLaw, thm := some ``decodebytesLaw_proven
    notes := "Options are values of exact built-in types; buffer bytes are below 256 (ByteData); any other argument is in the -body entry. Closed forms checked against python3 3.15.2 on random arguments." },
  { id := "textlibs-base64-main-body", pyFile := "Lib/base64.py", pyFns := ["main"]
    statement := "main(), whole body, for every world: sys.argv[0] is read for the usage (IndexError when sys.argv is empty), then the options of sys.argv[1:] by getopt 'hdeu'; an error sets sys.stdout = sys.stderr, prints the message and the usage and is SystemExit(2); any -h prints the usage and returns; otherwise the last of -e, -d and -u decides, encode without any. A first argument other than '-' is opened 'rb' and closed whatever happens; else stdin is used, read to its end into a BytesIO first when it is a terminal. encode or decode runs on it and sys.stdout.buffer. An exception of any step is the outcome."
    source := "Lib/base64.py:463-494; Lib/getopt.py:49-92, :155-180, :204-228", status := .proven
    prop := ``Base64Main.MainLaw, thm := some ``Base64Main.mainLaw_proven
    notes := "encode and decode are the bodies of textlibs-base64-encode-body and -decode-body. getopt is a mirror with its own law in the statement (GetoptIs: the letters of all words before the rest, or the error of the first wrong word). No other function satisfies the statement. Limits: the imports do not fail, gettext gives the English messages, sys.argv is a list of str, print of the GetoptError prints its message, __exit__ of the file is false. Difftest difftest/climain_diff.py replays recorded runs in which any operation may raise. " },
  { id := "textlibs-base64-main-wrong", pyFile := "Lib/base64.py", pyFns := ["main"]
    statement := "Not main: the usage error on stdout, exit code 1, the first of -e/-d/-u deciding, -u unknown, a file closed only after a success, a terminal read line by line."
    source := "Lib/base64.py:463-494", status := .proven
    prop := ``Base64Main.MainWrong, thm := some ``Base64Main.mainWrong_proven
    notes := "Each is refuted on one command line." }
]

end PyLean.TextLibs

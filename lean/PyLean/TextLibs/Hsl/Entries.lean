import PyLean.TextLibs.Hsl.WrongHsl
import PyLean.TextLibs.Cp.Entries
import PyLean.TextLibs.Hsl.WrongHsl1
import PyLean.TextLibs.Hsl.WrongHsl2

/-! Lib/hashlib.py: the entries -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli
def HashlibConstructors : Prop := Law HslBuiltin hslBuiltin ∧ Law HslOpen hslOpen
theorem hashlibConstructors : HashlibConstructors := ⟨law hslBuiltin_iff, law hslOpen_iff⟩
def HashlibNew : Prop := Law HslNew hslNew ∧ Law HslHashNew hslHashNew
theorem hashlibNew : HashlibNew := ⟨law hslNew_iff, law hslHashNew_iff⟩
def HashlibFileDigest : Prop := Law HslFile hslFile
theorem hashlibFileDigest : HashlibFileDigest := law hslFile_iff

def hslFrame : String := " Limits that all entries of this file share: the cache of the constructors, the modules _sha1, _md5, _sha2, _sha3, _blake2 and _hashlib, the constructors and hash objects, files, bytearray() and memoryview() are objects and functions of the outside. So these laws say which constructor is asked for, and nothing of a digest. hashlib.py deletes __py_new, __hash_new and __get_openssl_constructor at its end; hashlib.new is __hash_new, or __py_new when there is no _hashlib. What a body reads of them, sets on them or calls on them is asked, in this order, with its arguments, and the answers may be anything and may be exceptions of any kind. An exception of any step goes on, and what would come after it is not done, unless the entry says otherwise. An exception is known by its class names and its text. Where a parameter is left out, the law has the default. `None.` at the end of a sentence says what the function gives. "
def hslTried : String := " Difftest: difftest/textlibs_sitecodehash.py: the real function runs with stand-ins for all these that write down each question and give or raise something made at random. The model gets the same answers and must make the same calls, give the same outcome and leave the same attributes."
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
namespace PyLean.TextLibs
open PyLean.Registry Pdb.Out.Dt.Ut Pdb.Out.Dt.Ut.Sl.Sk Pdb.Out.Dt.Ut.Sl.Sk.Wh Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

def hslEntries : List Entry := [
  { id := "hashlib-constructors", pyFile := "Lib/hashlib.py", pyFns := ["__get_builtin_constructor", "__get_openssl_constructor"]
    statement := "__get_builtin_constructor(name): a TypeError \"new() argument 'name' must be str, not KIND\" for a name that is no str. Else what the cache has for name, when this is not None. Else the module of name is imported and its constructors are put into the cache: _sha1 for SHA1 and sha1, _md5 for MD5 and md5, _sha2 with sha224 and sha256 for these two in small or great letters, and with sha384 and sha512 for these two, _blake2 with blake2b and blake2s, _sha3 with the four sha3_ names, and with shake_128 and shake_256. Each one is put under its name, and before this under the name in great letters for the SHA1, MD5 and SHA2 ones. An ImportError of this is dropped, and another exception goes on; for an unknown name nothing is imported. Then the cache is asked once more, and None is a ValueError 'unsupported hash algorithm NAME'. __get_openssl_constructor(name) for a str: __get_builtin_constructor(name) for blake2b and blake2s. Else f = _hashlib.openssl_NAME, which is called once as f(usedforsecurity=False), and f is the answer; when one of these is an AttributeError or a ValueError, __get_builtin_constructor(name), while this exception is handled."
    source := "Lib/hashlib.py:82-159", status := .proven, prop := ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.HashlibConstructors, thm := some ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.hashlibConstructors
    notes := "Hsl/Model.lean. The assert of __get_openssl_constructor() for a name that is no str is not in the law: only the file itself calls this function, with its own names. Wrong functions refuted (Hsl/WrongHsl1.lean): hslBuiltin_wrong1 to 8, hslOpen_wrong1 to 5." ++ utFrame ++ whFrame ++ hslFrame ++ hslTried },
  { id := "hashlib-new", pyFile := "Lib/hashlib.py", pyFns := ["__py_new", "__hash_new"]
    statement := "__py_new(name, *args, **kwargs): __get_builtin_constructor(name)(*args, **kwargs). __hash_new(name, *args, **kwargs): the same for blake2b and blake2s. Else _hashlib.new(name, *args, **kwargs), and when this is a ValueError, __get_builtin_constructor(name)(*args, **kwargs) while this exception is handled; an exception of another kind, such as a TypeError, goes on. A name that is a list, a dict or a bytearray is a TypeError \"cannot use 'KIND' as a set element (unhashable type: 'KIND')\". A set is none of these: `in` looks for it as a frozenset and does not find it, and it goes to _hashlib.new(), which refuses it."
    source := "Lib/hashlib.py:162-186", status := .proven, prop := ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.HashlibNew, thm := some ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.hashlibNew
    notes := "Hsl/Model.lean. A tuple with an unhashable member as the name, and a name with a __hash__ or __eq__ of its own, are not covered. Wrong functions refuted (Hsl/WrongHsl1.lean): hslNew_wrong1 to 4, hslHashNew_wrong1 to 6." ++ utFrame ++ whFrame ++ hslFrame ++ hslTried },
  { id := "hashlib-file-digest", pyFile := "Lib/hashlib.py", pyFns := ["file_digest"]
    statement := "file_digest(fileobj, digest, /, *, _bufsize=2**18): h = new(digest) for a str, and digest() for all else. When fileobj has getbuffer, h.update(fileobj.getbuffer()), and h is the answer. Else, unless it has readinto and readable and readable() is true, a ValueError \"'REPR' is not a file-like object in binary reading mode.\" with repr(fileobj). Else buf = bytearray(_bufsize) and view = memoryview(buf), which are made once; again and again size = fileobj.readinto(buf): None is a BlockingIOError 'I/O operation would block.', a size that is == 0 ends the loop, and for another one h.update(view[:size]). The answer is h. h is made before the file is looked at."
    source := "Lib/hashlib.py:216-261", status := .proven, prop := ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.HashlibFileDigest, thm := some ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.hashlibFileDigest
    notes := "Hsl/Model.lean. A file that never gives 0 makes this run for ever; the law gives no outcome then. An attribute is missing when reading it is an AttributeError. A size that is an object with an == of its own is asked. Wrong functions refuted (Hsl/WrongHsl1.lean, Hsl/WrongHsl2.lean): hslFile_wrong1 to 7." ++ utFrame ++ whFrame ++ hslFrame ++ hslTried }
]
end PyLean.TextLibs

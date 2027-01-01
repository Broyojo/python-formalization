import PyLean.Registry
import PyLean.CoreLibs.Syw.Laws

/-! Text for sys.stdout and sys.stderr from C code (Python/sysmodule.c, CPython 3.15.2): the registry entries. -/

namespace PyLean.CoreLibs.Syw
open PyLean.Registry

/-- The laws, of the functions as they are written -/
def Holding : Prop := Law fns
theorem holding : Holding := law

def src : String := "Python/sysmodule.c"
def limits : String := " Frame of the entries syswrite-*: the lookup in sys (PySys_GetAttr(), sysattr-get), the method write() of the file, the making of a str, the formatting and fputs() are outside; each call gets its arguments, the exception that is set when it is made, and the state that the one before it left, and can run other code. What write() returns is not looked at. fputs() stops at the first NUL of a text, and its own errors are not seen. Reference counts are not told."
def test : String := " Difftest: difftest/corelibs_syw.py with corelibs_sya_shim.c calls the functions with files of the test that note each write() and raise now and then, with None or nothing as the file, with texts around 1000 bytes, which are cut inside a character too, bytes that are no UTF-8, NUL and lone surrogates in a message, objects whose str() raises, and with an exception that is set before. It compares what each file and each stream of C got and the exception afterwards. An error of PyOS_vsnprintf() and a lack of memory are not reached."
def det : String := " The laws leave one answer (theorems NAME_det), and by them wrong functions are refuted in a small world (theorems NAME_wrong1 and so on): "

def entries : List Entry := [
  { id := "syswrite-file", pyFile := src, pyFns := ["sys_pyfile_write_unicode", "sys_pyfile_write"]
    statement := "sys_pyfile_write_unicode(unicode, file) calls file.write(unicode) and returns 0; when this raises, also because the file has no write(), it returns -1 with the exception set. When file is NULL it returns -1, sets no exception itself and calls nothing. sys_pyfile_write(text, file) does the same with a str made of the bytes of text, which are read as UTF-8: when they are none, it returns -1 with the UnicodeDecodeError and write() is not called; for a NULL file the bytes are not looked at." ++ limits
    source := "Python/sysmodule.c:4579-4612", status := .proven, prop := ``Holding, thm := some ``holding
    notes := "Syw/Laws.lean (pyWriteUnicode, pyWrite): a law for each function." ++ det ++ "pyWriteUnicode 3 (0 for a NULL file, no exception is set, the file is written in the place of the text), pyWrite 3 (0 for a NULL file, the UnicodeDecodeError is lost, the text is cut)." ++ test },
  { id := "syswrite-printf", pyFile := src, pyFns := ["sys_write", "PySys_WriteStdout", "PySys_WriteStderr"]
    statement := "PySys_WriteStdout(format, ...) and PySys_WriteStderr(format, ...) are sys_write() for sys.stdout and the stream stdout of C, and for sys.stderr and stderr. sys_write() formats the text as printf() does, and keeps its first 1000 bytes, and of these what is in front of a NUL. This text goes to the write() of the attribute of sys as one str; when sys has no such attribute, when it is None or write() raises, or when the bytes are no UTF-8, as after a cut inside a character, they go to the stream of C. When the whole text had more than 1000 bytes, '... truncated' follows in a second write() in the same way, to the same file, which is looked up once. No exception comes out, KeyboardInterrupt neither; one that was set before the call is set after it, and is not set in between. No exception is set either when write() is called for '... truncated': that of a first write() that failed is dropped before, so a file that works again gets this second text, and the stream of C does not." ++ limits ++ " NO ANSWER when PyOS_vsnprintf() reports an error: what its buffer has then is not laid down; that '... truncated' follows then too is read in the source and not stated."
    source := "Python/sysmodule.c:4614-4684", status := .proven, prop := ``Holding, thm := some ``holding
    notes := "Syw/Laws.lean (Found, Goes, sysWrite, writeStdout, writeStderr): a law for each function. Theorem write_use is an ordinary call; in write_use2 the first write() fails and the second does not. World.attr, str, write, format and utf8 get the exception that is set." ++ det ++ "sysWrite 5 (the exception of the first write() is not dropped, 999 bytes, no '... truncated', the exception of before is lost, nothing goes to the stream of C), writeStdout 3 and writeStderr 3 (the other function, the other stream of C, nothing is written)." ++ test },
  { id := "syswrite-format", pyFile := src, pyFns := ["sys_format", "PySys_FormatStdout", "PySys_FormatStderr"]
    statement := "PySys_FormatStdout(format, ...) and PySys_FormatStderr(format, ...) are sys_format() for sys.stdout and the stream stdout of C, and for sys.stderr and stderr. sys_format() makes a str as PyUnicode_FromFormatV() does; when this raises, nothing is written and the exception is dropped. The whole str, which is not cut, goes to the write() of the attribute of sys; when sys has no such attribute, when it is None or write() raises, its UTF-8 goes to the stream of C, up to the first NUL, and nothing when it has no UTF-8, as with a lone surrogate. No exception comes out; one that was set before the call is set after it, and is not set in between." ++ limits
    source := "Python/sysmodule.c:4686-4727", status := .proven, prop := ``Holding, thm := some ``holding
    notes := "Syw/Laws.lean (Sent, sysFormat, formatStdout, formatStderr): a law for each function." ++ det ++ "sysFormat 3 (the exception of the formatting comes out, 1000 bytes for the stream of C, nothing goes there), formatStdout 3 and formatStderr 3 (the other function, the other stream of C, nothing is written)." ++ test }]
end PyLean.CoreLibs.Syw

import PyLean.TextLibs.Asl.WrongAsl
import PyLean.TextLibs.Cp.Entries
import PyLean.TextLibs.Asl.WrongAsl1
import PyLean.TextLibs.Asl.WrongAsl2

/-! Lib/_apple_support.py: the entries -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli
def AppleLogInitStreams : Prop := Law AslInit aslInit
theorem appleLogInitStreams : AppleLogInitStreams := law aslInit_iff
def AppleLogSystemLog : Prop := Law AslMake aslMake ∧ Law AslShow aslShow ∧ (∀ c, Law (AslWrite c) (aslWrite c))
theorem appleLogSystemLog : AppleLogSystemLog := ⟨law aslMake_iff, law aslShow_iff, fun _ => law aslWrite_iff⟩
def AppleLogLogStream : Prop := Law AslStream aslStream ∧ Law AslName aslName ∧ Law AslCan aslCan ∧ (∀ c, Law (AslPut c) (aslPut c))
theorem appleLogLogStream : AppleLogLogStream := ⟨law aslStream_iff, law aslName_iff, law aslCan_iff, fun _ => law aslPut_iff⟩

def aslFrame : String := " Limits that all entries of this file share: self, sys, the function log_write, the class and the function that one body of the file calls and another one defines (SystemLog(), LogStream()), what super() gives, and memoryview() and bytes() of an object are objects and functions of the outside. What a body reads of them, sets on them or calls on them is asked, in this order, with its arguments, and the answers may be anything and may be exceptions of any kind. So these laws do not say what io.TextIOWrapper does with a line, nor what the system log does with a message. An exception of any step goes on, and what would come after it is not done, unless the entry says otherwise. An exception is known by its class names and its text; `from None` is said in words only. `None.` at the end of a sentence says what the function gives. "
def aslTried : String := " Difftest: difftest/textlibs_applelog.py: the real function runs with stand-ins for all these that write down each question and give or raise something made at random. The model gets the same answers and must make the same calls, give the same outcome and leave the same attributes."
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
namespace PyLean.TextLibs
open PyLean.Registry Pdb.Out.Dt.Ut Pdb.Out.Dt.Ut.Sl.Sk Pdb.Out.Dt.Ut.Sl.Sk.Wh Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

def aslEntries : List Entry := [
  { id := "applelog-init-streams", pyFile := "Lib/_apple_support.py", pyFns := ["init_streams"]
    statement := "init_streams(log_write, stdout_level, stderr_level): sys.stdout = SystemLog(log_write, stdout_level, errors=sys.stderr.errors), and then sys.stderr = SystemLog(log_write, stderr_level, errors=sys.stderr.errors). Both take the errors of sys.stderr, which is read again for the second one. When the second SystemLog() fails, sys.stdout is replaced already. None."
    source := "Lib/_apple_support.py:5-10", status := .proven, prop := ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.AppleLogInitStreams, thm := some ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.appleLogInitStreams
    notes := "Asl/Model.lean. Wrong functions refuted (Asl/WrongAsl1.lean): aslInit_wrong1 to 4." ++ utFrame ++ whFrame ++ aslFrame ++ aslTried },
  { id := "applelog-system-log", pyFile := "Lib/_apple_support.py", pyFns := ["SystemLog.__init__", "SystemLog.__repr__", "SystemLog.write"]
    statement := "SystemLog.__init__(self, log_write, level, **kwargs): stream = LogStream(log_write, level), and then super().__init__(stream, **kwargs), where encoding='UTF-8' and line_buffering=True are put behind the keywords that were given, each unless it was given; one that was given stays as it is, also when it is None. None. SystemLog.__repr__(self): \"<SystemLog (level L)>\" where L is self.buffer.level as an f-string shows it, so 'a' stands there without quotes. SystemLog.write(self, s): for a str s, also one of a subclass, whose own methods are not used, super().write(line) is called for each line of s, which keeps what ends it, and the answer is len(s), whatever super().write() gives. The lines are those of str.splitlines(): they end with \"\\n\", \"\\r\", \"\\r\\n\", \"\\v\", \"\\f\", \"\\x1c\", \"\\x1d\", \"\\x1e\", \"\\x85\", \"\\u2028\" or \"\\u2029\". For '' nothing is written, and the answer is 0. For any other s a TypeError \"write() argument must be str, not KIND\", where KIND is the name of its type, which is not cut. When a line fails, the ones before it are written."
    source := "Lib/_apple_support.py:13-36", status := .proven, prop := ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.AppleLogSystemLog, thm := some ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.appleLogSystemLog
    notes := "Asl/Model.lean. c tells for an object the name of its type, and for one of a subclass of str the text in it. SystemLog.write() does not use self but for super(). Wrong functions refuted (Asl/WrongAsl1.lean): aslMake_wrong1 to 4, aslShow_wrong1 to 3, aslWrite_wrong1 to 7." ++ utFrame ++ whFrame ++ aslFrame ++ aslTried },
  { id := "applelog-log-stream", pyFile := "Lib/_apple_support.py", pyFns := ["LogStream.__init__", "LogStream.__repr__", "LogStream.writable", "LogStream.write"]
    statement := "LogStream.__init__(self, log_write, level): self.log_write = log_write, self.level = level. None. LogStream.__repr__(self): \"<LogStream (level L)>\" where L is repr(self.level). LogStream.writable(self): True; the body is this constant, and self is not looked at. LogStream.write(self, b): a bytes object is taken as it is, and for any other b it is bytes(memoryview(b)); a TypeError of one of these two becomes a TypeError \"write() argument must be bytes-like, not KIND\" from None, where KIND is the name of the type of b, which is not cut; any other exception goes on. Unless there are no bytes, self.log_write(self.level, data) is called once, where data has b\"\\xc0\\x80\" for each NUL byte. The answer is the number of the bytes before this, whatever log_write() gives; for no bytes nothing is called, and it is 0."
    source := "Lib/_apple_support.py:39-66", status := .proven, prop := ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.AppleLogLogStream, thm := some ``Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio.appleLogLogStream
    notes := "Asl/Model.lean. c tells for an object the name of its type. An object that exports a buffer is an object here, and its memoryview() and bytes() are asked; a subclass of bytes is such an object too. A bytearray is read in the law itself. Wrong functions refuted (Asl/WrongAsl1.lean, Asl/WrongAsl2.lean): aslStream_wrong1 to 3, aslName_wrong1 to 3, aslCan_wrong1 to 3, aslPut_wrong1 to 8." ++ utFrame ++ whFrame ++ aslFrame ++ aslTried }
]
end PyLean.TextLibs

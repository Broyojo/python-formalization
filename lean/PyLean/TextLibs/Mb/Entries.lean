import PyLean.Registry
import PyLean.TextLibs.Mb.FileWrong
import PyLean.TextLibs.Mb.PartLaw
import PyLean.TextLibs.Mb.MsgWrong
import PyLean.TextLibs.Mb.BoxWrong

/-! Registry entries of Lib/mailbox.py: the message classes, the proxies and the functions for files. -/

namespace PyLean.TextLibs.Mb
open PyLean.TextLibs.Tb (T)

def ProxyP : Prop := (ProxyInitSpec fun W a => proxyInit W a.1 a.2.1 a.2.2) ∧ (PartialInitSpec fun W a => partialInit W a.1 a.2.1 a.2.2.1 a.2.2.2) ∧ (ReadSpec fun W a => readBy W a.1 a.2) ∧ (LineSpec fun W _ => iterLine W) ∧ (LinesSpec fun W a => readlines W a.1 a.2 []) ∧
  (TellSpec fun _ _ => tell) ∧ (SeekSpec fun W a => seek W a.1 a.2) ∧ (CloseSpec fun W _ => close W)
theorem proxyP_proven : ProxyP := ⟨proxyInit_spec, partialInit_spec, read_spec, line_spec, lines_spec, tell_spec, seek_spec, close_spec⟩
def PassP : Prop := PassSpec passOn ∧ ClosedSpec closed ∧ WithSpec enter exit
theorem passP_proven : PassP := ⟨pass_spec, closed_spec, with_spec⟩
def FilesP : Prop := CarefulSpec createCarefully ∧ TemporarySpec createTemporary ∧ FlushSpec syncFlush ∧ ScloseSpec syncClose ∧ UnlockSpec unlockFile ∧ LockSpec fun W a => lockFile W a.1 a.2
theorem filesP_proven : FilesP := ⟨careful_spec, temporary_spec, flush_spec, sclose_spec, unlock_spec, lock_spec⟩
def PartP : Prop := PartLaw (fun W => readBy W) tell (fun W => seek W) fun W n hint => readlines W n hint []
theorem partP_proven : PartP := part_law
def HintP : Prop := HintLaw
theorem hintP_refuted : ¬HintP := hint_refuted
def MdP : Prop := MdGetSpec mdFlags ∧ MdFlagsSpec mdSet mdAdd mdRemove ∧ SubdirSpec setSubdir ∧ InfoSpec setInfo ∧ DateSpec setDate
theorem mdP_proven : MdP := ⟨mdGet_spec, mdFlags_spec, subdir_spec, info_spec, date_spec⟩
def GetP : Prop := GetSpec getters ∧ GetVisibleSpec fun W _ => getVisible W
theorem getP_proven : GetP := ⟨get_spec, getVisible_spec⟩
def MboxP : Prop := MbGetSpec mbFlags ∧ MbFlagsSpec mbSet mbAdd mbRemove ∧ FromSpec fun W a => setFrom W a.1 a.2
theorem mboxP_proven : MboxP := ⟨mbGet_spec, mbFlags_spec, from_spec⟩
def ListP : Prop := W.Seqs addSeq removeSeq setSeqs ∧ W.Labels addLabel removeLabel setLabels
theorem listP_proven : ListP := ⟨seqs_spec, labels_spec⟩
def VisibleP : Prop := (VisibleSpec fun W _ => updateVisible W) ∧ SetVisibleSpec setVisible
theorem visibleP_proven : VisibleP := ⟨visible_spec, setVisible_spec⟩
def ExplainP : Prop := (ExplainSpec fun W a => explain W a.1 a.2) ∧ Told
theorem explainP_proven : ExplainP := ⟨explain_spec, told_visible⟩
def MakeP : Prop := (MakeSpec fun W a => make W a.1 a.2) ∧ BecomeSpec become
theorem makeP_proven : MakeP := ⟨make_spec, become_spec⟩
def Convert : Prop := ConvLaw make
theorem convert_proven : Convert := conv_law
def ConvertAll : Prop := ConvAll make
theorem convertAll_refuted : ¬ConvertAll := W.convAll_refuted
def BoxP : Prop := BoxSpec {}
theorem boxP_proven : BoxP := box_spec
def AbstractP : Prop := AbstractSpec {}
theorem abstractP_proven : AbstractP := abstract_spec
end PyLean.TextLibs.Mb

open PyLean PyLean.Registry
namespace PyLean.TextLibs
private def mbFileScope : String := "Scope: the file below is a step for each of its methods, which may do anything to the world, give any answer or raise; it does not change the proxy. Offsets, sizes and whence are ints (or None where the body asks for it), names of files are str. "
private def mbMsgScope : String := "Scope: a message has the headers and the \"From \" line of email.message.Message with the policy compat32, and all its other attributes as one value that is copied; copy.deepcopy gives an equal value and does not raise; no attribute is changed from outside. Names of headers are compared by str.lower, which is any function in the statement; a value with surrogates is an email.header.Header when it is read. Flags and names are str; items of sequences and labels are str or other objects that can be hashed and are equal only to themselves. The parser of email, the clock, float, strptime and timegm are steps with any answer or exception. Difftest: difftest/textlibs_mbmsg.py. "
private def mbBoxScope : String := "Scope: each method is stated with the methods of self that its body calls as steps, not as the bodies of the class Mailbox, because subclasses replace them; what holds for such a step holds for the mirrored body too. Iterators, files, factories and messages are objects whose methods are steps, which may give any answer or raise. That an iterator which is left is closed is not in the model; the loops have a bound there. Difftest: difftest/textlibs_mbbox.py. "
def mbEntries : List Entry := [
  { id := "mb-box-abstract", pyFile := "Lib/mailbox.py", pyFns := ["Mailbox.add", "Mailbox.remove", "Mailbox.__setitem__", "Mailbox.get_message", "Mailbox.get_bytes", "Mailbox.get_file", "Mailbox.iterkeys", "Mailbox.__contains__", "Mailbox.__len__", "Mailbox.flush", "Mailbox.lock", "Mailbox.unlock", "Mailbox.close"]
    statement := "Each raises NotImplementedError 'Method must be implemented by subclass' for any arguments, which are not looked at, and nothing changes."
    source := "Lib/mailbox.py:49-55, 67-69, 86-88, 97-107, 142-148, 188-202", status := .proven
    prop := ``Mb.AbstractP, thm := some ``Mb.abstractP_proven
    notes := "The bodies are constant. The statement has a conjunct for each of the 13; the arguments of each are one value of any type. difftest/textlibs_mbbox.py calls each of them by its name. Wrong functions: abstract_wrong, one for each (Mb/BoxWrong.lean)." },
  { id := "mb-box", pyFile := "Lib/mailbox.py", pyFns := ["Mailbox.__init__", "Mailbox.__enter__", "Mailbox.__exit__", "Mailbox.__delitem__", "Mailbox.discard", "Mailbox.get", "Mailbox.__getitem__", "Mailbox.get_string", "Mailbox.keys", "Mailbox.itervalues", "Mailbox.__iter__", "Mailbox.values", "Mailbox.iteritems", "Mailbox.items", "Mailbox.clear", "Mailbox.pop", "Mailbox.popitem", "Mailbox.update"]
    statement := "__init__: _path is abspath of expanduser of the path, _factory the factory; create is not looked at. __enter__: lock(), and then the mailbox itself is given; __exit__: close() and None. del: remove(key). discard: remove(key), and a KeyError of it is dropped. get: self[key], for a KeyError the default. self[key]: get_message(key) without a factory or with one that is false; else the factory gets get_file(key), which is closed after it, also after an exception, whose place one of close takes. get_string: as_string of message_from_bytes of get_bytes(key). keys, values, items: the list of all that iterkeys(), itervalues(), iteritems() give. iteritems, one step: iterkeys() at the first; then the next keys until self[key] is no KeyError, and that key with its message; itervalues the message alone; __iter__ is itervalues(). clear: keys(), and discard for each. pop: self[key], for a KeyError of that the default and nothing more; else discard(key), and the message. popitem: the first key of iterkeys() with pop(key), or KeyError 'No messages in mailbox'. update: the pairs of iteritems() of the argument if it has that, else of its items(), else of itself; self[key] = message for each, and after all KeyError 'No message with key(s)' if one was a KeyError. Any other exception goes on at once."
    source := "Lib/mailbox.py:37-47, 57-65, 71-84, 90-95, 109-140, 150-186", status := .proven
    prop := ``Mb.BoxP, thm := some ``Mb.boxP_proven
    notes := mbBoxScope ++ "The items that update gets are pairs; one that cannot be taken apart is an exception of the step. The mailbox itself is a number here, its identity, and None is 0. A generator that has ended or raised stays ended; that is of Python and not in the model. Wrong functions: boxInit_wrong, boxWith_wrong, boxDel_wrong, boxGet_wrong, boxString_wrong, boxLists_wrong, boxIter_wrong, boxTake_wrong, boxUpdate_wrong (Mb/BoxWrong.lean)." },
  { id := "mb-dump", pyFile := "Lib/mailbox.py", pyFns := ["Mailbox._dump_message", "Mailbox._string_to_bytes"]
    statement := "_string_to_bytes: the bytes of an ASCII text, else ValueError 'String input must be ASCII-only; use bytes or a Message instead'. _dump_message writes to the target. An email message: what BytesGenerator(buffer, mangle_from_, 0).flatten puts into a buffer. A StringIO: a DeprecationWarning, and then its text as a str. A str is made bytes by _string_to_bytes; in these and in bytes, with mangle_from_, each '\\nFrom ' becomes '\\n>From ' (not a 'From ' at the very start). In all these \\n is replaced by linesep, it is one write, and with _append_newline a second write of linesep if they do not end with it. An object with read: if it has buffer, a DeprecationWarning, and then that; its lines by readline until an empty one, where \\r\\n and \\r at the end become \\n, with mangle_from_ a line that starts with 'From ' gets a '>', \\n is replaced by linesep, and each is one write; with _append_newline a write of linesep if there was a line and the last does not end with it. Else TypeError 'Invalid message type: <type>'."
    source := "Lib/mailbox.py:204-212, 217-269", status := .proven
    prop := ``Mb.BoxP, thm := some ``Mb.boxP_proven
    notes := mbBoxScope ++ "Which kind of object the message is, is given with it. linesep is any bytes in the statement; it is b'\\n' in CPython on this system, and the test also puts b'\\r\\n' in its place in the module. The category and the stacklevel 3 of the warnings are only tested. Wrong functions: boxBytes_wrong, boxDump_wrong, boxLines_wrong (Mb/BoxWrong.lean)." },
  { id := "mb-proxy", pyFile := "Lib/mailbox.py", pyFns := ["_ProxyFile.__init__", "_ProxyFile.read", "_ProxyFile.read1", "_ProxyFile.readline", "_ProxyFile.readlines", "_ProxyFile.__iter__", "_ProxyFile.tell", "_ProxyFile.seek", "_ProxyFile.close", "_ProxyFile._read", "_PartialFile.__init__", "_PartialFile.tell", "_PartialFile.seek", "_PartialFile._read", "_PartialFile.close"]
    statement := "__init__ of _ProxyFile keeps the file and the position, which tell of the file gives for None; that of _PartialFile the same with start as position, and keeps start and stop as given. read, read1, readline: the method is looked up on the file first. A _PartialFile with no more than 0 bytes from its position to stop then gives b'' without another step, and else takes for a size of None, below 0 or above what is left just that. For a _ProxyFile None is -1. The file is moved to the position, the method is called with the size, and the position is what tell gives then; the bytes are what the method gave. __iter__: the next line of readline; an empty one ends it. readlines: these lines, until the end or until their length is at least the hint, so at least one if there is one. tell: the position, for a _PartialFile less start. seek: with whence 1 the file is first moved to the position; for a _PartialFile whence 0 and 2 set the position to start and stop, where it stays after an exception, and go on as whence 1; then the file is moved by the offset with the whence, and the position is what tell gives. close: nothing without the file; a _PartialFile drops it and does not close it; a _ProxyFile closes it if it has a close, and drops it also after an exception. After close the other methods are an AttributeError. An exception of the file goes on and leaves the position."
    source := "Lib/mailbox.py:2009-2072, 2105-2138", status := .proven
    prop := ``Mb.ProxyP, thm := some ``Mb.proxyP_proven
    notes := mbFileScope ++ "The loop of readlines has a bound in the model. The TypeErrors of a _PartialFile whose start or stop is None are in the statement (Mb/FileSpec.lean). Difftest: difftest/textlibs_mbfile.py. Wrong functions: proxyInit_wrong, partialInit_wrong, read_wrong, line_wrong, lines_wrong, tell_wrong, seek_wrong, close_wrong (Mb/FileWrong.lean)." },
  { id := "mb-proxy-pass", pyFile := "Lib/mailbox.py", pyFns := ["_ProxyFile.__enter__", "_ProxyFile.__exit__", "_ProxyFile.readable", "_ProxyFile.writable", "_ProxyFile.seekable", "_ProxyFile.flush", "_ProxyFile.closed"]
    statement := "readable, writable, seekable and flush give what the method of the same name of the file gives, or its exception; without the file it is an AttributeError. closed: True without the file; False for a file that has no attribute closed; else that attribute. __enter__ gives the object itself and does nothing; __exit__ is close(), whatever its arguments are, and gives None, so that an exception goes on."
    source := "Lib/mailbox.py:2074-2099", status := .proven
    prop := ``Mb.PassP, thm := some ``Mb.passP_proven
    notes := mbFileScope ++ "Difftest: difftest/textlibs_mbfile.py. Wrong functions: pass_wrong, closed_wrong, with_wrong (Mb/FileWrong.lean)." },
  { id := "mb-partial", pyFile := "Lib/mailbox.py", pyFns := ["_PartialFile._read", "_PartialFile.tell", "_PartialFile.seek", "_ProxyFile.readlines", "_ProxyFile.read", "_ProxyFile.read1", "_ProxyFile.readline"]
    statement := "A _PartialFile of the bytes a to e of a file answers read, read1, readline, tell, seek and readlines as a BytesIO of these bytes would, and stands at the same place after it, wherever the file itself was moved in between."
    source := "Lib/mailbox.py:2017-2038, 2111-2132", status := .proven
    prop := ``Mb.PartP, thm := some ``Mb.partP_proven
    notes := "The BytesIO of the statement is written in Lean (cut, moved, bioLines in Mb/PartLaw.lean), and the test compares with the real one. Hypotheses: a ≤ e ≤ length; the file is one in memory whose bytes do not change and whose steps raise only for a wrong place; a seek goes to no place before the start, and whence is 0, 1 or 2; the hint of readlines is None or positive (without that it is false, see mb-readlines-hint); with a bound of the loop that is too small both sides are the error of the bound. Direct test: textlibs_laws.py --law mb-partial. Wrong functions: partLaw_wrong (Mb/PartLaw.lean)." },
  { id := "mb-readlines-hint", pyFile := "Lib/mailbox.py", pyFns := ["_ProxyFile.readlines"]
    statement := "The same of readlines for every hint. False: with a hint of 0 or less it gives one line, and a BytesIO gives all."
    source := "Lib/mailbox.py:2029-2038", status := .refuted, bug := some "textlibs-mailbox-readlines-hint"
    prop := ``Mb.HintP, thm := some ``Mb.hintP_refuted
    notes := "bugs/textlibs-mailbox-readlines-hint.yaml" },
  { id := "mb-files", pyFile := "Lib/mailbox.py", pyFns := ["_lock_file", "_unlock_file", "_create_carefully", "_create_temporary", "_sync_flush", "_sync_close"]
    statement := "Which steps each function makes, in which order and with which arguments, and what follows an exception of each. _create_carefully: open(path, 'xb+'). _create_temporary: the same with <path>.<int of the time>.<host>.<pid>, asked for in this order. _sync_flush: flush, and fsync of the fileno if os has fsync; _sync_close: this and close. _unlock_file: with fcntl lockf with LOCK_UN; then <name>.lock is removed if it exists, whoever has made it. _lock_file: with fcntl lockf without waiting, where an OSError with EAGAIN, EACCES or EROFS is ExternalClashError; then, with dotlock, _create_temporary for <name>.lock and close of it, where an OSError with EACCES or EROFS ends the function well; that file is linked to <name>.lock and unlinked, or, after an AttributeError or PermissionError of the link, renamed to it; a FileExistsError of these removes it and is ExternalClashError. After any exception that goes out lockf with LOCK_UN is called if there is fcntl, also if the lock was not had, and <name>.lock is removed if it was made; an exception of these two takes the place of the first."
    source := "Lib/mailbox.py:2141-2209", status := .proven
    prop := ``Mb.FilesP, thm := some ``Mb.filesP_proven
    notes := mbFileScope ++ "Every call of os, fcntl, time and socket is a step; errno and the name of a file are read without one. What other processes do between the steps is in the answers of the steps, and nothing is claimed about it. Difftest: difftest/textlibs_mbfile.py. Wrong functions: careful_wrong, temporary_wrong, flush_wrong, sclose_wrong, unlock_wrong, lock_wrong (Mb/FileWrong.lean)." },
  { id := "mb-maildir-message", pyFile := "Lib/mailbox.py", pyFns := ["MaildirMessage.set_subdir", "MaildirMessage.get_flags", "MaildirMessage.set_flags", "MaildirMessage.add_flag", "MaildirMessage.remove_flag", "MaildirMessage.set_date", "MaildirMessage.set_info"]
    statement := "get_flags: what follows '2,' in the info, else ''. set_flags: the info is '2,' and the characters sorted by code point, each as often as it is given. add_flag: '2,' and the flags that are there or given, each once, sorted. remove_flag: nothing if there are no flags; else those that are there and not given, each once, sorted. set_subdir: 'new' or 'cur', else ValueError with the text. set_info: a str, else TypeError with its type. set_date: what float gives; a ValueError of it is TypeError \"can't convert to float: <date>\", other exceptions go on. Nothing else changes, and nothing changes after an exception."
    source := "Lib/mailbox.py:1625-1650, 1656-1661, 1667-1672", status := .proven
    prop := ``Mb.MdP, thm := some ``Mb.mdP_proven
    notes := mbMsgScope ++ "Wrong functions: mdGet_wrong, mdFlags_wrong, subdir_wrong, info_wrong, date_wrong (Mb/MsgWrong.lean)." },
  { id := "mb-getters", pyFile := "Lib/mailbox.py", pyFns := ["MaildirMessage.get_subdir", "MaildirMessage.get_info", "MaildirMessage.get_date", "_mboxMMDFMessage.get_from", "MHMessage.get_sequences", "BabylMessage.get_labels", "BabylMessage.get_visible"]
    statement := "Each gives its attribute for any message, asks nothing and changes nothing: _subdir, _info, _date, _from; the lists _sequences and _labels as new lists with the same items. get_visible is Message(self._visible): a new object, a plain Message with the same headers, From line and other attributes as _visible; nothing changes."
    source := "Lib/mailbox.py:1621-1623, 1652-1654, 1663-1665, 1732-1734, 1845-1847, 1918-1920, 1941-1943", status := .proven
    prop := ``Mb.GetP, thm := some ``Mb.getP_proven
    notes := mbMsgScope ++ "The bodies but the last return one field. That the lists are new objects is only tested (textlibs_mbmsg.py). The identity of the new Message is the answer of a step, which stands for the call and may raise; what the call does then is Message.__init__ of mb-make. Wrong functions: get_wrong, one for each, and getVisible_wrong (Mb/MsgWrong.lean)." },
  { id := "mb-mbox-message", pyFile := "Lib/mailbox.py", pyFns := ["_mboxMMDFMessage.set_from", "_mboxMMDFMessage.get_flags", "_mboxMMDFMessage.set_flags", "_mboxMMDFMessage.add_flag", "_mboxMMDFMessage.remove_flag"]
    statement := "get_flags: the text of the first header Status and that of the first X-Status after it, '' for one that is not there; if one of them is a Header, the TypeError of +. set_flags: Status gets those of R, O that are given, in this order, then X-Status those of D, F, A and all others once, sorted; the first header of a name gets the value in its place under its old name, and only if there is none (a KeyError) it is added at the end; an exception of the second leaves the first done. add_flag: set_flags of the flags that are there or given. remove_flag: nothing for a message with neither header, else set_flags of those that are there and not given. set_from: the text; with a time a space and asctime of it, for True of gmtime() now."
    source := "Lib/mailbox.py:1736-1777", status := .proven
    prop := ``Mb.MboxP, thm := some ``Mb.mboxP_proven
    notes := mbMsgScope ++ "A time is None, True or a value for asctime. Wrong functions: mbGet_wrong, mbFlags_wrong, from_wrong (Mb/MsgWrong.lean)." },
  { id := "mb-lists", pyFile := "Lib/mailbox.py", pyFns := ["MHMessage.set_sequences", "MHMessage.add_sequence", "MHMessage.remove_sequence", "BabylMessage.set_labels", "BabylMessage.add_label", "BabylMessage.remove_label"]
    statement := "set: the list of the items that the argument gives, or its exception, and then nothing changes. add: a str goes to the end if it is not there; something else is a TypeError with its type. remove: the first item that is equal goes; nothing if there is none. Nothing else changes."
    source := "Lib/mailbox.py:1849-1866, 1922-1939", status := .proven
    prop := ``Mb.ListP, thm := some ``Mb.listP_proven
    notes := mbMsgScope ++ "The argument of set is a list of items or an exception, the outcome of list(argument). Wrong functions: seqs_wrong, labels_wrong (Mb/MsgWrong.lean)." },
  { id := "mb-visible", pyFile := "Lib/mailbox.py", pyFns := ["BabylMessage.set_visible", "BabylMessage.update_visible"]
    statement := "set_visible: a Message is made of the value (see mb-make), and if that raises nothing changes. update_visible: for each name of the visible headers, in the order at the start and as often as it is there: if the message has a header of the name, the first visible one of the name gets the value of the first one of the message; else all visible ones of the name go. Then each of Date, From, Reply-To, To, CC, Subject that the message has and the visible headers do not have is added at the end. An exception (a KeyError or a name that is refused) goes on, and what was done stays."
    source := "Lib/mailbox.py:1945-1958", status := .proven
    prop := ``Mb.VisibleP, thm := some ``Mb.visibleP_proven
    notes := mbMsgScope ++ "Wrong functions: visible_wrong, setVisible_wrong (Mb/MsgWrong.lean)." },
  { id := "mb-explain", pyFile := "Lib/mailbox.py", pyFns := ["Message._explain_to", "MaildirMessage._explain_to", "_mboxMMDFMessage._explain_to", "MHMessage._explain_to", "BabylMessage._explain_to"]
    statement := "For each class of the teller and of the told message, which methods of the told one are called, in which order and under which condition (maildirActs, mboxActs, mhActs, babylActs in Mb/ToSpec.lean list them), and the first exception ends it. After a Maildir message an mbox one gets the line 'MAILER-DAEMON' with gmtime of the date. An mbox message takes the headers status and x-status from the told one, unless that is one too; a Maildir message then gets the date of the last five words of the line, by strptime with the format '%a %b %d %H:%M:%S %Y' and timegm, and a ValueError or OverflowError of these or of set_date is dropped. A Babyl message gives its visible headers to another one, by set_visible of get_visible. A plain Message tells nothing and is told nothing. For an object that is no Message it is a TypeError, with its type but for Message itself."
    source := "Lib/mailbox.py:1601-1606, 1674-1715, 1779-1828, 1868-1904, 1960-1999", status := .proven
    prop := ``Mb.ExplainP, thm := some ``Mb.explainP_proven
    notes := mbMsgScope ++ "A MaildirMessage without a date, which __init__ never leaves, is not in the statement (the error of the bound). Wrong functions: explainPlain_wrong, explainMaildir_wrong, explainMbox_wrong, explainMh_wrong, explainBabyl_wrong (Mb/MsgWrong.lean)." },
  { id := "mb-make", pyFile := "Lib/mailbox.py", pyFns := ["Message.__init__", "Message._become_message", "MaildirMessage.__init__", "_mboxMMDFMessage.__init__", "MHMessage.__init__", "BabylMessage.__init__"]
    statement := "First what the class sets: MaildirMessage 'new', '' and the time; _mboxMMDFMessage the line 'MAILER-DAEMON' with the time now, and then, for a message whose unixfrom starts with 'From ', the text after that; MHMessage no sequences; BabylMessage no labels and an empty visible Message. Then Message.__init__: of an email message all attributes but those of the class of the source, and if it is a Message of this module it explains itself to the new one; bytes go to message_from_bytes, a str to message_from_string, a TextIOWrapper to message_from_file; None is an empty message; any other object is asked whether it has read, and goes to message_from_binary_file if it has; else TypeError 'Invalid message type: <type>'."
    source := "Lib/mailbox.py:1575-1599, 1614-1619, 1723-1730, 1840-1843, 1912-1916", status := .proven
    prop := ``Mb.MakeP, thm := some ``Mb.makeP_proven
    notes := mbMsgScope ++ "The type of the source is given with it: a message, bytes, str, TextIOWrapper, None or another; the difftest makes a real one of each, and a step answers hasattr. MMDFMessage and mboxMessage have no body of their own. Wrong functions: make_wrong, become_wrong (Mb/MsgWrong.lean)." },
  { id := "mb-convert", pyFile := "Lib/mailbox.py", pyFns := ["Message.__init__", "MaildirMessage._explain_to", "_mboxMMDFMessage._explain_to", "MHMessage._explain_to", "BabylMessage._explain_to"]
    statement := "A message that is made of a message of any class of the module without an exception says the same about each flag that both formats have. The flags: seen (S; R; no 'unseen'), answered (R; A; 'replied'; 'answered'), flagged (F; F; 'flagged'), deleted (T; D; 'deleted'), passed (P; 'forwarded' or 'resent'), old (cur; O)."
    source := "Lib/mailbox.py:1575-1606, 1674-1715, 1779-1828, 1868-1904, 1960-1999", status := .proven
    prop := ``Mb.Convert, thm := some ``Mb.convert_proven
    notes := "Hypotheses: if the new message is an mbox or MMDF one and the old one is not, that has no header Status or X-Status (without this it is false, see mb-convert-all); lower gives different texts for the names Status and X-Status; a name of a header that is refused is not refused with a KeyError. The mirrored bodies are the functions of the law. Direct test: textlibs_laws.py --law mb-convert. Wrong functions: convLaw_wrong (Mb/MsgWrong.lean)." },
  { id := "mb-convert-all", pyFile := "Lib/mailbox.py", pyFns := ["MaildirMessage._explain_to"]
    statement := "The same without the hypothesis on the headers. False: a Maildir message that is not seen and has a header 'Status: R' gives an mbox message with the flag R."
    source := "Lib/mailbox.py:1575-1580, 1674-1692, 1770-1772", status := .refuted, bug := some "textlibs-mailbox-status-header"
    prop := ``Mb.ConvertAll, thm := some ``Mb.convertAll_refuted
    notes := "bugs/textlibs-mailbox-status-header.yaml. MHMessage and BabylMessage have the same defect, which the reproducer shows." }]
end PyLean.TextLibs

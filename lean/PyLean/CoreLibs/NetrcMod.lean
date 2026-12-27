import PyLean.Registry
import PyLean.CoreLibs.NetrcMod.Entries

/-! Lib/netrc.py. -/

namespace PyLean.CoreLibs.NetrcMod

open PyLean.Registry

def scope : String := "The file, os, pwd and open are any functions of the state, which may raise and change anything. A loop of the model ends after n passes, for a parameter n; that outcome is none of Python. "
def entries : List PyLean.Registry.Entry := [
  { id := "netrc-error", pyFile := "Lib/netrc.py"
    pyFns := ["NetrcParseError.__init__", "NetrcParseError.__str__"]
    statement := "NetrcParseError(msg, filename, lineno) has these three attributes, None for a file or a line that is not given, and args is (msg,). Its str is 'MSG (FILE, line LINE)' with the str() of the attributes as they are then, made in this order; an exception of one passes. Exact, and no other function has these outcomes. Refuted for the constructor: all three in args; file and line exchanged; empty args."
    source := "Lib/netrc.py:25-32", status := .proven
    prop := ``ErrorRow, thm := some ``errorRow_proven, notes := "Attributes are values of any type." },
  { id := "netrc-lexer", pyFile := "Lib/netrc.py"
    pyFns := ["_netrclex.__init__", "_netrclex._read_char", "_netrclex.get_token", "_netrclex.push_token"]
    statement := "A new lexer is at line 1 with nothing pushed back. _read_char gives read(1), and counts a newline. get_token gives the first token that was pushed back, without reading; else it skips newline, tab, return and space, and gives None at the end of the text, the characters up to the next quote after a quote, or those up to white space or the end. A backslash is dropped and the character after it belongs to the token, whatever it is; at the end of the text it stands for nothing. The end of the text ends a quoted token too, without an error. The character that ends a token is read and lost. push_token puts a token at the end of the queue: two that are pushed come back in their order. Exact for any file, whose read may raise at any point, and no other function has these outcomes."
    source := "Lib/netrc.py:36-77", status := .proven
    prop := ``LexerRow, thm := some ``lexerRow_proven, notes := scope ++ "read(1) gives one character or the empty str, as a text file does." },
  { id := "netrc-lexer-law", pyFile := "Lib/netrc.py"
    pyFns := ["_netrclex._read_char", "_netrclex.get_token"]
    statement := "For a file that gives a text, get_token gives the first token of the text and leaves the rest, both by a recursion on the text alone, and the line number has grown by the number of newlines between. It ends for every text."
    source := "Lib/netrc.py:42-74", status := .proven
    prop := ``LexLaw, thm := some ``lexLaw_proven, notes := "For a text shorter than the bound of the loops. readToken is compared with CPython on its own by the difftest." },
  { id := "netrc-plain-value", pyFile := "Lib/netrc.py"
    pyFns := ["_netrclex.get_token"]
    statement := "A value written as it is between a space and a newline is the next token of the text, and nothing after the newline is read, exactly if it is not empty, has no newline, tab, return, space or backslash, and does not begin with a quote. Whatever follows."
    source := "Lib/netrc.py:48-74", status := .proven
    prop := ``ValueLaw, thm := some ``valueLaw_proven, notes := "This says which values need quotes or backslashes in a file. By netrc-lexer-law it is about get_token." },
  { id := "netrc-system", pyFile := "Lib/netrc.py"
    pyFns := ["_can_security_check", "_getpwuid", "netrc._security_check"]
    statement := "The check is possible if os.name is 'posix' and os has getuid, asked in this order. The name of a user is what pwd gives, and 'uid N' if the import or the lookup raises an ImportError or a LookupError; other exceptions pass. The security check asks for fileno, fstat and getuid: another owner than the user is a NetrcParseError with both names, the owner's looked up first; else any permission of the group or of others is one, with the text of the source; neither has a file or a line. Exact, and no other function has these outcomes."
    source := "Lib/netrc.py:10-20 and 164-177", status := .proven
    prop := ``SystemRow, thm := some ``systemRow_proven, notes := scope ++ "User numbers and modes are ints. The mode test is st_mode & 0o77, the value of S_IRWXG | S_IRWXO." },
  { id := "netrc-parse", pyFile := "Lib/netrc.py"
    pyFns := ["netrc._parse", "_netrclex.push_token"]
    statement := "_parse, token by token. Outside of an entry: `machine` with a name and `default` begin an entry; `macdef` with a name begins a macro, whose lines are read up to an empty one; a token that begins with # is dropped, and the rest of its line too if it is # alone and no newline was read since the token before; any other token is an error. In an entry: login or user, account and password take the next token, the empty str at the end; a token with # is dropped with the rest of its line, unless a newline was read since the token before; the end and the words machine, default and macdef store the tuple and are read again outside; any other token is an error. The errors have the file, the line that the lexer has counted, and the token's repr; a name that is missing or empty is one, and so is the end of the text in a macro. hosts holds an empty dict for an entry until it is stored. Then, if the check is possible and the file is the default one, the first entry with a login other than 'anonymous' has the security check made, once. Exact for all of this, with exceptions of the file passing at any point, and no other function has this outcome."
    source := "Lib/netrc.py:94-162", status := .proven
    prop := ``ParseRow, thm := some ``parseRow_proven, notes := scope ++ "The line number counts what the lexer has read, not what readline has: after a macro or a comment the numbers in errors are too small, as in the source." },
  { id := "netrc-init", pyFile := "Lib/netrc.py"
    pyFns := ["netrc.__init__"]
    statement := "Without a file the name is .netrc in expanduser('~'), and the entries are to be checked. hosts and macros are new empty dicts. The file is opened as UTF-8, parsed and closed, whatever the outcome of the parsing; an exception of the closing replaces it. After a UnicodeDecodeError from any of these steps the same is done once with the encoding 'locale', into the dicts as the first pass has left them. Exact, and no other function has this outcome."
    source := "Lib/netrc.py:81-92", status := .proven
    prop := ``InitRow, thm := some ``initRow_proven, notes := scope ++ "__enter__ of a file gives the file and __exit__ a false value." },
  { id := "netrc-authenticators", pyFile := "Lib/netrc.py"
    pyFns := ["netrc.authenticators"]
    statement := "authenticators(host) is the entry of the host; if there is none, that of 'default'; if there is none either, None. Exact, and no other function has this outcome."
    source := "Lib/netrc.py:179-186", status := .proven
    prop := ``AuthRow, thm := some ``authRow_proven, notes := "The host is a str; an object with a hash or an == of its own is out of scope." },
  { id := "netrc-repr", pyFile := "Lib/netrc.py"
    pyFns := ["netrc.__repr__"]
    statement := "The repr has for each entry, in the order of the dict, the lines `machine HOST`, a tab and `login L`, a tab and `account A` only if the account is not empty, a tab and `password P`; then for each macro `macdef NAME`, its lines, and an empty line. All values stand there as they are. An unfinished entry, an empty dict, is KeyError(0). Exact, and no other function has this outcome."
    source := "Lib/netrc.py:188-202", status := .proven
    prop := ``ReprRow, thm := some ``reprRow_proven, notes := "For values that are strs, as the parser makes them; the name of a macro may be None." },
  { id := "netrc-round-trip", pyFile := "Lib/netrc.py"
    pyFns := ["netrc.__repr__", "netrc._parse"]
    statement := "What __repr__ writes is read back by _parse as the same hosts and macros, in the same order, if every host, login, password, account that is not empty, and name of a macro is a value that needs no quotes (netrc-plain-value), and every line of a macro ends at its only newline and is not empty before it. The parsing ends without an error."
    source := "Lib/netrc.py:94-162 and 188-202", status := .proven
    prop := ``RoundTripLaw, thm := some ``roundTripLaw_proven, notes := "The names are different, as in any dict. For a file that is not the default one, on any system where the question for getuid does nothing else. For other values see the refuted netrc-repr-read-back." },
  { id := "netrc-repr-read-back", pyFile := "Lib/netrc.py"
    pyFns := ["netrc.__repr__"]
    statement := "For every text that is parsed without an error, the repr of the object is a text that gives the same entries."
    source := "Doc/library/netrc.rst:83-86, Lib/netrc.py:188-202", status := .refuted
    prop := ``ReprReadBack, thm := some ``reprReadBack_refuted, bug := some "corelibs-netrc-repr-not-readable", notes := "An entry without a login gives a text that is not read back. Known upstream." },
  { id := "netrc-comment-skipped", pyFile := "Lib/netrc.py"
    pyFns := ["netrc._parse"]
    statement := "A comment line in front of a text that is parsed without an error changes no entry."
    source := "Lib/netrc.py:102-105 and 139-142", status := .refuted
    prop := ``CommentSkipped, thm := some ``commentSkipped_refuted, bug := some "corelibs-netrc-comment-words", notes := "`#my hosts` outside of an entry is an error, and inside of one it is not. Known upstream." }]
end PyLean.CoreLibs.NetrcMod

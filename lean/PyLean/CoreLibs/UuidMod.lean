import PyLean.Registry
import PyLean.CoreLibs.UuidMod.GenEntries
import PyLean.CoreLibs.UuidMod.HexDigits

/-! Lib/uuid.py. -/

namespace PyLean.CoreLibs.UuidMod

open PyLean.Registry

def entries : List PyLean.Registry.Entry := [
  { id := "uuid-init", pyFile := "Lib/uuid.py"
    pyFns := ["UUID.__init__"]
    statement := "UUID(...) for any arguments. Not exactly one of hex, bytes, bytes_le, fields and int is a TypeError. A str loses every 'urn:', then every 'uuid:', then the braces at its ends, then the dashes; if 32 characters are left, int(_, 16) reads them. bytes and bytes_le need the length 16, and then to be bytes, else an AssertionError with the repr; the first 4, the next 2 and the next 2 bytes of bytes_le are each reversed. fields needs 6 ints, and the first that does not fit its 32, 16, 16, 8, 8 or 48 bits is named. After this the int has to be in 0 .. 2**128-1, then the version in 1 .. 8, which replaces the bits 76-79 and sets the bits 63-62 to 10, all others staying. All errors with their texts. No other function has these outcomes."
    source := "Lib/uuid.py:178-265", status := .proven
    prop := ``InitRow, thm := some ``initRow_proven, notes := "The arguments are a str, bytes or another object with its len() and repr(), a sequence of ints, ints and a SafeUUID; other types are out of scope. Without -O, as the AssertionErrors are those of assert. The ValueError of int() is compared by the difftest." },
  { id := "uuid-hex-law", pyFile := "Lib/uuid.py"
    pyFns := ["UUID.__init__"]
    statement := "Which strs are taken: exactly those of which 32 characters are left without 'urn:', 'uuid:', the braces at the ends and the dashes, and these are a literal to base 16 of int(), that is white space, a sign, 0x and digits with single underscores between, all but the digits optional, in decimal digits of any script, whose value is not negative; the UUID has that value. Any other number of characters is the ValueError 'badly formed hexadecimal UUID string', 32 that are no literal are the ValueError of int() with the repr of what is left, cut after 200 characters, and a negative value is out of range."
    source := "Lib/uuid.py:215-220 and 253-254", status := .proven
    prop := ``HexLaw, thm := some ``hexLaw_proven, notes := "The literal is described by the grammar of LongObj, not by the code. As the dashes are taken away before, the sign can only be +, and the case of a negative value does not occur." },
  { id := "uuid-round-trip", pyFile := "Lib/uuid.py"
    pyFns := ["UUID.__init__", "UUID.__str__", "UUID.hex", "UUID.urn", "UUID.bytes", "UUID.bytes_le", "UUID.fields"]
    statement := "For every UUID u, UUID(str(u)), UUID(u.hex), UUID(u.urn), UUID('{' + str(u) + '}'), UUID(bytes=u.bytes), UUID(bytes_le=u.bytes_le), UUID(fields=u.fields) and UUID(int=u.int) all give u."
    source := "Lib/uuid.py:178-265 and 331-404", status := .proven
    prop := ``RoundTrip, thm := some ``roundTrip_proven, notes := "With is_safe=u.is_safe, which none of the texts has." },
  { id := "uuid-from-int", pyFile := "Lib/uuid.py"
    pyFns := ["UUID._from_int"]
    statement := "_from_int(n) for 0 <= n < 2**128 is what UUID(int=n) is, with is_safe unknown; any other int is an AssertionError with its repr."
    source := "Lib/uuid.py:268-274", status := .proven
    prop := ``FromIntRow, thm := some ``fromIntRow_proven, notes := "Without -O. The repr is that of an int of at most 4300 digits; for a longer one repr() raises a ValueError in place of the AssertionError, which is not modelled." },
  { id := "uuid-state", pyFile := "Lib/uuid.py"
    pyFns := ["UUID.__getstate__", "UUID.__setstate__"]
    statement := "The state has the int, and is_safe with its value 0 or -1 only if it is not unknown. The state of a UUID gives its int and is_safe back. A state without an int is KeyError('int') and sets nothing; without is_safe it is unknown; a value that is none of 0, -1 and None is a ValueError, after the int has been set."
    source := "Lib/uuid.py:276-289", status := .proven
    prop := ``StateRow, thm := some ``stateRow_proven, notes := "The int of a state is any int; values of is_safe are ints or None. The text of the ValueError is for an int of at most 4300 digits, the limit of repr()." },
  { id := "uuid-compare", pyFile := "Lib/uuid.py"
    pyFns := ["UUID.__eq__", "UUID.__lt__", "UUID.__gt__", "UUID.__le__", "UUID.__ge__", "UUID.__hash__", "UUID.__setattr__"]
    statement := "Against another UUID each comparison is the one of the ints, whatever is_safe is; against anything else it is NotImplemented. The hash is that of the int, int modulo 2**61-1 for one that is not negative, so equal UUIDs have equal hashes. Setting any attribute is a TypeError."
    source := "Lib/uuid.py:291-320 and 328-329", status := .proven
    prop := ``CompareRow, thm := some ``compareRow_proven, notes := "The slots hold ints." },
  { id := "uuid-text", pyFile := "Lib/uuid.py"
    pyFns := ["UUID.bytes", "UUID.bytes_le", "UUID.hex", "UUID.__str__", "UUID.urn", "UUID.__repr__"]
    statement := "For the 16 bytes b0 .. bf of the int, most significant first: bytes are these; bytes_le are b3 b2 b1 b0 b5 b4 b7 b6 b8 .. bf; hex is two lower case digits for each; str has dashes after 4, 6, 8 and 10 bytes; urn has 'urn:uuid:' before it; repr is the class name, and the str in quotes in parentheses. For an int out of range, which __setstate__ can set, each is the OverflowError of to_bytes."
    source := "Lib/uuid.py:325-326, 331-343 and 399-404", status := .proven
    prop := ``TextRow, thm := some ``textRow_proven, notes := "The class name is any str." },
  { id := "uuid-fields", pyFile := "Lib/uuid.py"
    pyFns := ["UUID.fields", "UUID.time_low", "UUID.time_mid", "UUID.time_hi_version", "UUID.clock_seq_hi_variant", "UUID.clock_seq_low", "UUID.clock_seq", "UUID.node"]
    statement := "For any int: time_low is the bits 96 and up, time_mid 80-95, time_hi_version 64-79, clock_seq_hi_variant 56-63, clock_seq_low 48-55, node 0-47, clock_seq 48-61; fields is the tuple of the first six. No other functions have these values."
    source := "Lib/uuid.py:346-368 and 390-396", status := .proven
    prop := ``FieldsRow, thm := some ``fieldsRow_proven, notes := "The bits of an int are written with // and %." },
  { id := "uuid-variant", pyFile := "Lib/uuid.py"
    pyFns := ["UUID.variant", "UUID.version"]
    statement := "The variant is that of NCS if the bit 63 is 0, of the RFC if the bits 63-62 are 10, of Microsoft if 63-61 are 110, and the future one if they are 111. The version is the bits 76-79 for the variant of the RFC, and None for the others."
    source := "Lib/uuid.py:407-421", status := .proven
    prop := ``VariantRow, thm := some ``variantRow_proven, notes := "For any int. The texts of the variants are compared by the difftest." },
  { id := "uuid-time", pyFile := "Lib/uuid.py"
    pyFns := ["UUID.time"]
    statement := "For version 6, time is the first 48 bits and then the 12 bits after the version; for version 7 the first 48 bits; for every other UUID, whatever its version and variant, the 12 bits after the version, then time_mid, then time_low."
    source := "Lib/uuid.py:371-387", status := .proven
    prop := ``TimeRow, thm := some ``timeRow_proven, notes := "The last case for an int of 128 bits, which is what the constructors give." },
  { id := "uuid-time-law", pyFile := "Lib/uuid.py"
    pyFns := ["UUID.time"]
    statement := "time gives back what the layouts of RFC 9562 put in: for a UUID of version 1 or 6 the timestamp modulo 2**60, for version 7 the milliseconds modulo 2**48, whatever the clock sequence, the node, the counter and the random bits are."
    source := "Lib/uuid.py:371-387", status := .proven
    prop := ``TimeLaw, thm := some ``timeLaw_proven, notes := "The layouts are lists of fields and widths, written from the RFC. By uuid-clock and uuid-seven the functions give these layouts." },
  { id := "uuid-random", pyFile := "Lib/uuid.py"
    pyFns := ["uuid4", "uuid8"]
    statement := "uuid4 asks for 16 random bytes; the result is the layout of RFC 9562, 5.4: their first 48 bits, 4, the 12 bits from 52 on, binary 10, the last 62 bits. uuid8 asks for random numbers of 48, 12 and 62 bits for a, b and c, in this order and only for those that are None; the result is a, 8, b, binary 10, c, each cut to its width, for ints of any size and sign. An exception of a call passes, and nothing after it is asked for. No other functions have these outcomes."
    source := "Lib/uuid.py:775-780 and 909-932", status := .proven
    prop := ``RandomRow, thm := some ``randomRow_proven, notes := "The clock, the random numbers, the hash functions and the functions of _uuid are any functions of the state, which may raise and change the variables of the module. os.urandom(n) gives n bytes." },
  { id := "uuid-hash", pyFile := "Lib/uuid.py"
    pyFns := ["uuid3", "uuid5"]
    statement := "A name that is a str is encoded as UTF-8 first. MD5 for uuid3 and SHA-1 for uuid5 is called once, with the 16 bytes of the namespace and then the name; the first 16 bytes of the digest get the version 3 or 5 and the variant, their other 122 bits stay. An exception of the encoding or of the hash passes. No other functions have these outcomes."
    source := "Lib/uuid.py:764-773 and 782-791", status := .proven
    prop := ``HashRow, thm := some ``hashRow_proven, notes := "The clock, the random numbers, the hash functions and the functions of _uuid are any functions of the state, which may raise and change the variables of the module. MD5 gives 16 bytes and SHA-1 20. The name is a str or bytes. The import of hashlib is counted with the call." },
  { id := "uuid-clock", pyFile := "Lib/uuid.py"
    pyFns := ["uuid1", "uuid6"]
    statement := "The timestamp is the clock in 100 ns since 1582-10-15, or the last one of this function plus one if it is not greater. It is stored before anything else is asked for, and stays stored if that raises. Then 14 random bits if there is no clock_seq, then getnode() if there is no node. uuid6 is the layout of RFC 9562, 5.6, uuid1 that of 5.1, with the timestamp cut to 60, the clock sequence to 14 and, for uuid6, the node to 48 bits; in uuid1 a node out of range is the ValueError of field 6. uuid1 without arguments, where _generate_time_safe exists, is the UUID of its 16 bytes as they are, with is_safe from its second value, unknown for a value that SafeUUID does not have. No other functions have these outcomes."
    source := "Lib/uuid.py:726-762 and 796-830", status := .proven
    prop := ``ClockRow, thm := some ``clockRow_proven, notes := "The clock, the random numbers, the hash functions and the functions of _uuid are any functions of the state, which may raise and change the variables of the module. The node and the clock sequence are ints." },
  { id := "uuid-seven", pyFile := "Lib/uuid.py"
    pyFns := ["uuid7", "_uuid7_get_counter_and_tail"]
    statement := "A millisecond later than the last one, or the first, gets a new counter of 41 random bits, and 32 more for the tail, from one call for 10 bytes. In the same millisecond the counter grows by one, with 4 new bytes for the tail; if the clock went back, the millisecond is the last one plus one, and the counter grows too. A counter that would need 43 bits gives one more millisecond and a new counter. The result is the layout of RFC 9562, 5.7: 48 bits of the milliseconds, 7, the upper 12 bits of the counter, binary 10, its lower 30, the tail. Both variables are set at the end only, so an exception leaves them. No other functions have these outcomes."
    source := "Lib/uuid.py:836-906", status := .proven
    prop := ``Uuid7Row, thm := some ``uuid7Row_proven, notes := "The clock, the random numbers, the hash functions and the functions of _uuid are any functions of the state, which may raise and change the variables of the module. os.urandom(n) gives n bytes." },
  { id := "uuid-version-law", pyFile := "Lib/uuid.py"
    pyFns := ["uuid1", "uuid3", "uuid4", "uuid5", "uuid6", "uuid7", "uuid8"]
    statement := "Whatever the clock, the random numbers, the hashes and the arguments are, a UUID that uuidN returns is an int of 128 bits whose variant is that of the RFC and whose version is N, with is_safe unknown. The one exception is uuid1 without arguments where _generate_time_safe exists."
    source := "Lib/uuid.py:726-932", status := .proven
    prop := ``VersionLaw, thm := some ``versionLaw_proven, notes := "For that exception the bytes of the platform are taken as they are, see uuid-clock." },
  { id := "uuid-order-law", pyFile := "Lib/uuid.py"
    pyFns := ["uuid6", "uuid7"]
    statement := "A later uuid7 is greater than an earlier one, and a later uuid6 than an earlier one, for every clock, also one that stands still or goes back, and all random numbers, nodes and clock sequences, as long as the module's variables are as the earlier call left them, the first timestamp is not negative and the last one has not left its 48 or 60 bits. It holds for the ints and for <."
    source := "Lib/uuid.py:796-906", status := .proven
    prop := ``OrderLaw, thm := some ``orderLaw_proven, notes := "For a clock and an os.urandom that do not touch these variables, in one process without threads. The variable of the last counter of uuid7 is not negative, as it is from the start and after every call. A UUID of version 6 stands for its layout; by uuid-clock uuid6 gives it." },
  { id := "uuid-getnode", pyFile := "Lib/uuid.py"
    pyFns := ["getnode", "_random_getnode", "_unix_getnode", "_windll_getnode"]
    statement := "getnode gives _node if it is set, without a call. Else it asks the getters in turn: _unix_getnode on posix or _windll_getnode on nt, those of the platform, and the random one; any exception, None, and a number that does not fit into 48 bits lead to the next, and every value is stored in _node, also one that is refused; after the last an AssertionError has it in its text. _unix_getnode and _windll_getnode call their function only if it exists and the node is stable, and give the last 6 of its 16 bytes; else None. The random node is 6 random bytes with the bit 40 set. No other functions have these outcomes."
    source := "Lib/uuid.py:645-672 and 702-721", status := .proven
    prop := ``NodeRow, thm := some ``nodeRow_proven, notes := "The clock, the random numbers, the hash functions and the functions of _uuid are any functions of the state, which may raise and change the variables of the module. The getters of the platform are a list of any functions; which they are, :681-698, is not modelled. Without -O, and for a last value of at most 4300 digits, the limit of the text in the AssertionError." },
  { id := "uuid-node-law", pyFile := "Lib/uuid.py"
    pyFns := ["getnode"]
    statement := "With _node unset, a number that getnode returns has at most 48 bits and is stored, and every later call returns it without asking anything. If os.urandom gives its bytes, getnode returns a number, whatever the other getters do."
    source := "Lib/uuid.py:702-721", status := .proven
    prop := ``NodeLaw, thm := some ``nodeLaw_proven, notes := "As long as nothing else sets _node." },
  { id := "uuid-command", pyFile := "Lib/uuid.py"
    pyFns := ["_get_command_stdout"]
    statement := "The command is looked for in the directories of PATH, os.defpath without one, then /sbin and /usr/sbin; None if it is not there. It is run with the arguments, without them if they are a single empty str, and with the environment as it is then, with LC_ALL=C. The result is all of its output, None for a false process. An OSError or SubprocessError of any of these steps gives None, any other exception passes, and nothing is done after either. No other function has these outcomes."
    source := "Lib/uuid.py:424-452", status := .proven
    prop := ``StdoutRow, thm := some ``stdoutRow_proven, notes := "The environment, shutil.which, Popen, communicate and the functions of socket and os are any functions of the state, which may raise. The two reads of the environment may differ. The output stands for a BytesIO of it." },
  { id := "uuid-universal", pyFile := "Lib/uuid.py"
    pyFns := ["_is_universal"]
    statement := "True exactly if the bit 41 of the int is clear, for any int."
    source := "Lib/uuid.py:470-471", status := .proven
    prop := ``UniversalRow, thm := some ``universalRow_proven, notes := "For an address of six bytes this is the second lowest bit of the first byte, uuid-mac-law." },
  { id := "uuid-find", pyFile := "Lib/uuid.py"
    pyFns := ["_find_mac_near_keyword", "_find_mac_under_heading"]
    statement := "Both run the command once with the argument, and give None without output. Near a keyword: for every word of a line in lower case that is a keyword, the word at the given index from it counts, without the delimiters, if it is there and is a number to base 16 for int(). Under a heading: the heading has to be a word of the first line, and in the later lines the word at its position counts if _parse_mac takes it. Of the numbers that count, in the order of the output, the result is the first with the bit 41 clear, or without one the first at all, or None. No other functions have these outcomes."
    source := "Lib/uuid.py:474-506 and 537-570", status := .proven
    prop := ``FindRow, thm := some ``findRow_proven, notes := "The environment, shutil.which, Popen, communicate and the functions of socket and os are any functions of the state, which may raise. The index function gives an int and does not raise. A negative index counts from the end. A ValueError of int() is the only one that it has." },
  { id := "uuid-parse-mac", pyFile := "Lib/uuid.py"
    pyFns := ["_parse_mac"]
    statement := "A word is an address exactly if the delimiter splits it into six parts of two characters each, or of one or two where leading zeros are left out, and the parts, short ones with a zero before them, are together a number to base 16 for int(); this number is the result, else None."
    source := "Lib/uuid.py:509-534", status := .proven
    prop := ``MacRow, thm := some ``macRow_proven, notes := "The delimiter is one byte, and it and the flag are parameters. int() is the model of LongObj; the difftest has words with signs and underscores." },
  { id := "uuid-mac-law", pyFile := "Lib/uuid.py"
    pyFns := ["_parse_mac", "_is_universal"]
    statement := "The text of any six bytes, two lower case digits for each and ':' or '.' between them, is read back as their number; where leading zeros are left out, also the text that leaves them out. The number is universal exactly if the second lowest bit of the first byte is 0."
    source := "Lib/uuid.py:470-471 and 509-534", status := .proven
    prop := ``MacLaw, thm := some ``macLaw_proven, notes := "Stated from the texts of addresses, not from the code." },
  { id := "uuid-getters", pyFile := "Lib/uuid.py"
    pyFns := ["_ifconfig_getnode", "_ip_getnode", "_arp_getnode", "_lanscan_getnode", "_netstat_getnode"]
    statement := "ifconfig is run with no argument, -a and -av, up to the first address that is not 0, and the word after hwaddr, ether, address: or lladdr counts; ip link once, with the word after link/ether; both give None instead of 0. arp needs gethostbyname, and an OSError while the address of the host is asked for is None; then arp -an is run up to three times: the last word of a line with the address, the word after the address, the second word after the address in parentheses. lanscan -ai gives the first word of a line with lan0, and netstat -ian what is under Address, as they are. No other functions have these outcomes."
    source := "Lib/uuid.py:575-629", status := .proven
    prop := ``GetnodeRow, thm := some ``getnodeRow_proven, notes := "The environment, shutil.which, Popen, communicate and the functions of socket and os are any functions of the state, which may raise. The search is that of uuid-find." },
  { id := "uuid-main", pyFile := "Lib/uuid.py"
    pyFns := ["main"]
    statement := "The options are read from sys.argv[1:] by argparse; -h ends with 0 and an error with 2. For uuid3 and uuid5 a namespace or a name that is missing or empty is an error with the text of the source; a namespace is one of @dns, @url, @oid and @x500, or else what UUID() takes, and its ValueError is an error with its text and the repr of the argument. Then count times the function is called, with namespace and name for uuid3 and uuid5 and without arguments for the others, and the result is printed at once; a count below 1 prints nothing. An exception of a call or of print passes. No other function has these outcomes."
    source := "Lib/uuid.py:935-997", status := .proven
    prop := ``MainRow, thm := some ``mainRow_proven, notes := "parse_args is the model of Cli/Argparse.lean, whose limits hold here; the difftest compares the parser with the real one. Its limits: prefix -, no @file arguments, no subparsers, nothing deprecated; gettext gives the English messages; int(), float(), the digits of \\d and the suggestion of difflib are parameters. The texts of the help and of the usage are operations. The functions and print are arbitrary calls." },
  { id := "uuid-namespaces", pyFile := "Lib/uuid.py"
    pyFns := ["main"]
    statement := "@dns, @url, @oid and @x500 stand for the namespace UUIDs that RFC 9562, 6.6 publishes: UUID() makes the same of their texts 6ba7b810, 6ba7b811, 6ba7b812 and 6ba7b814, each -9dad-11d1-80b4-00c04fd430c8, and all are of version 1."
    source := "Lib/uuid.py:947-952 and 1002-1005", status := .proven
    prop := ``NamespaceTable, thm := some ``namespaceTable_proven, notes := "So -n @dns and -n with its text do the same." },
  { id := "uuid-hex-digits", pyFile := "Lib/uuid.py"
    pyFns := ["UUID.__init__"]
    statement := "A str that UUID takes consists of hexadecimal digits once the prefix, the braces and the dashes are taken away. Refuted: '1_345678-1234-5678-1234-567812345678' has 31 digits and an underscore."
    source := "Doc/library/uuid.rst:47, Lib/uuid.py:218-220", status := .refuted
    prop := ``HexDigitsOnly, thm := some ``hexDigitsOnly_refuted, bug := some "corelibs-uuid-hex-not-digits", notes := "Known as gh-125651. main has a UUID in C that refuses this text." }]
end PyLean.CoreLibs.UuidMod

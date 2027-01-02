import PyLean.Registry
import PyLean.TextLibs.Pl.GlobEntries
import PyLean.TextLibs.Diff
import PyLean.TextLibs.Dt.Entries
import PyLean.TextLibs.Pyd.Entries
import PyLean.TextLibs.Pyd.EntriesB
import PyLean.TextLibs.Os.Entries
import PyLean.TextLibs.Xr.Entries
import PyLean.TextLibs.Xs.Entries
import PyLean.TextLibs.Im.Entries
import PyLean.TextLibs.Po.Entries
import PyLean.TextLibs.Ft.Entries
import PyLean.TextLibs.Sv.Entries
import PyLean.TextLibs.Sx.Entries
import PyLean.TextLibs.Pm.Entries
import PyLean.TextLibs.Sc.Entries
import PyLean.TextLibs.Gw.Entries
import PyLean.TextLibs.Tn.Entries
import PyLean.TextLibs.Bw.Entries
import PyLean.TextLibs.Mp.Entries
import PyLean.TextLibs.Dom.Entries
import PyLean.TextLibs.Dom.MendEntries
import PyLean.TextLibs.Dom.BuilderEntries
import PyLean.TextLibs.Dom.PullEntries
import PyLean.TextLibs.BinasciiSpecEntries
import PyLean.TextLibs.Lg.Entries
import PyLean.TextLibs.Lh.Entries
import PyLean.TextLibs.Lf.Entries
import PyLean.TextLibs.StructPack2
import PyLean.TextLibs.StructDealloc
import PyLean.TextLibs.BinasciiEq3
import PyLean.TextLibs.BinasciiA85
import PyLean.TextLibs.BinasciiB32c
import PyLean.TextLibs.BinasciiB32d
import PyLean.TextLibs.BinasciiA85b
import PyLean.TextLibs.BinasciiB85g
import PyLean.TextLibs.BinasciiB85h
import PyLean.TextLibs.BinasciiA85c
import PyLean.TextLibs.BinasciiCrc
import PyLean.TextLibs.Base64Entries
import PyLean.TextLibs.CsvRoundTrip
import PyLean.TextLibs.ReProps
import PyLean.TextLibs.ReParserWrong
import PyLean.TextLibs.ReTplEntries
import PyLean.TextLibs.ReMisc
import PyLean.TextLibs.ReSreRuns
import PyLean.TextLibs.ReSreValidate
import PyLean.TextLibs.ReSreRepr
import PyLean.TextLibs.ReSreCat
import PyLean.TextLibs.ReSreMatchWrong
import PyLean.TextLibs.PathProps
import PyLean.TextLibs.PathNtReserved
import PyLean.TextLibs.PathNtVars
import PyLean.TextLibs.PathNtUser
import PyLean.TextLibs.PathNtRel
import PyLean.TextLibs.PathPxSplit
import PyLean.TextLibs.PathPxUser
import PyLean.TextLibs.PathPxExt
import PyLean.TextLibs.PathNtJoin
import PyLean.TextLibs.PathPxJoin
import PyLean.TextLibs.PathPxReal
import PyLean.TextLibs.ShlexProps
import PyLean.TextLibs.ShlexObjProps
import PyLean.TextLibs.ShlexStep
import PyLean.TextLibs.TextwrapProps
import PyLean.TextLibs.TextwrapSplit
import PyLean.TextLibs.TextwrapMunge
import PyLean.TextLibs.TextwrapDedent
import PyLean.TextLibs.TextwrapWrap
import PyLean.TextLibs.TextwrapShorten
import PyLean.TextLibs.TextwrapSplitExact
import PyLean.TextLibs.TextwrapChunksExact
import PyLean.TextLibs.TextwrapBind
import PyLean.TextLibs.TextwrapCall
import PyLean.TextLibs.QuopriProps
import PyLean.TextLibs.QuopriEntries
import PyLean.TextLibs.ReCompilerEntries
import PyLean.TextLibs.HtmlProps
import PyLean.TextLibs.HtmlObjWrong
import PyLean.TextLibs.DifflibHunks
import PyLean.TextLibs.DifflibHtmlProps
import PyLean.TextLibs.DifflibBytesProps
import PyLean.TextLibs.DifflibFlags
import PyLean.TextLibs.DifflibSplit
import PyLean.TextLibs.DifflibTable
import PyLean.TextLibs.DifflibCloseProps
import PyLean.TextLibs.DifflibEntries
import PyLean.TextLibs.CsvSniffProps
import PyLean.TextLibs.CsvHasHeaderProps
import PyLean.TextLibs.CsvObjEntries
import PyLean.TextLibs.CsvDiaEntries
import PyLean.TextLibs.EtreeProps
import PyLean.TextLibs.EtreePathProps
import PyLean.TextLibs.EtreeXPathProps
import PyLean.TextLibs.EtreeCompileSpec
import PyLean.TextLibs.EtreeCacheRows
import PyLean.TextLibs.EtreeWriters
import PyLean.TextLibs.EtreeAttrib
import PyLean.TextLibs.EtreeRemove
import PyLean.TextLibs.EtreeCopy
import PyLean.TextLibs.ZoneinfoBefore
import PyLean.TextLibs.SimpleQueueGet
import PyLean.TextLibs.UrlQuery
import PyLean.TextLibs.UrlBrackets
import PyLean.TextLibs.UrlTwins
import PyLean.TextLibs.UrlLegacy
import PyLean.TextLibs.UrlSpecBytes
import PyLean.TextLibs.UrlFinishQuery
import PyLean.TextLibs.UrlFinishJoinPrim
import PyLean.TextLibs.TomlErr
import PyLean.TextLibs.TomlStr
import PyLean.TextLibs.TomlKey
import PyLean.TextLibs.TomlNum
import PyLean.TextLibs.TomlDate
import PyLean.TextLibs.TomlTable
import PyLean.TextLibs.TomlLoad
import PyLean.TextLibs.TomlArr
import PyLean.TextLibs.TomlDoc
import PyLean.TextLibs.TomlMulti
import PyLean.TextLibs.TomlPending
import PyLean.TextLibs.EmailQuote
import PyLean.TextLibs.TomlScen
import PyLean.TextLibs.TomlLoads
import PyLean.TextLibs.TomlInline
import PyLean.TextLibs.EmailEw2
import PyLean.TextLibs.EmailTokens
import PyLean.TextLibs.EmailDomain
import PyLean.TextLibs.EmailAddrRest
import PyLean.TextLibs.EmailAngle2
import PyLean.TextLibs.EmailMailbox
import PyLean.TextLibs.EmailMbList2
import PyLean.TextLibs.EmailValue
import PyLean.TextLibs.EmailFoldProps
import PyLean.TextLibs.EmailFoldSpec
import PyLean.TextLibs.EmailFoldWith
import PyLean.TextLibs.EmailFoldMime
import PyLean.TextLibs.EmailPhrase3
import PyLean.TextLibs.EmailMimeSpec
import PyLean.TextLibs.EmailParamsSpec
import PyLean.TextLibs.EmailParamsGen
import PyLean.TextLibs.EmailAddrList
import PyLean.TextLibs.EmailAccessGen
import PyLean.TextLibs.EmailObsStop
import PyLean.TextLibs.ReEngineFast
import PyLean.TextLibs.ReModuleTpl
import PyLean.TextLibs.ReAnyEntries
import PyLean.TextLibs.Gp.Entries
import PyLean.TextLibs.Ck.Entries
import PyLean.TextLibs.Zg.Entries
import PyLean.TextLibs.Em.UtilEntries
import PyLean.TextLibs.Hp.Entries
import PyLean.TextLibs.Pp.Entries
import PyLean.TextLibs.Tb.Entries
import PyLean.TextLibs.Fc.Entries
import PyLean.TextLibs.Wv.Entries
import PyLean.TextLibs.Lc.Entries
import PyLean.TextLibs.Cm.Entries
import PyLean.TextLibs.Za.Entries
import PyLean.TextLibs.Zf.Entries
import PyLean.TextLibs.Zm.Entries
import PyLean.TextLibs.Gz.Entries
import PyLean.TextLibs.Zp.Entries
import PyLean.TextLibs.Ta.Entries
import PyLean.TextLibs.Tar.Entries
import PyLean.TextLibs.Mb.Entries
import PyLean.TextLibs.Sh.Entries
import PyLean.TextLibs.Pl.Entries
import PyLean.TextLibs.Pl.ObjEntries
import PyLean.TextLibs.Op.Entries
import PyLean.TextLibs.Tf.Entries
import PyLean.TextLibs.Ws.Entries
import PyLean.TextLibs.Rt.Entries
import PyLean.TextLibs.Rt.Entries2
import PyLean.TextLibs.Rt.Entries3
import PyLean.TextLibs.Rt.Entries4
import PyLean.TextLibs.Rt.Entries5
import PyLean.TextLibs.Em.HvEntries
import PyLean.TextLibs.ReCompilerTopProps
import PyLean.TextLibs.ReDisProps
import PyLean.TextLibs.ReCompileEmitProps
import PyLean.TextLibs.ReCharsetPrefixProps
import PyLean.TextLibs.RePrefixLaw
import PyLean.TextLibs.PlistDate
import PyLean.TextLibs.PlistXmlWriteProps
import PyLean.TextLibs.PlistLeafProps2
import PyLean.TextLibs.PlistXmlReadRefute
import PyLean.TextLibs.PlistDispatch
import PyLean.TextLibs.PlistFileIO
import PyLean.TextLibs.PlistDictTypeSpec
import PyLean.TextLibs.PlistReadObjG
import PyLean.TextLibs.FnmatchRefute
import PyLean.TextLibs.GlobRefute
import PyLean.TextLibs.GlobRec
import PyLean.TextLibs.GlobSelProps
import PyLean.TextLibs.GlobSelRun
import PyLean.TextLibs.StringModTplThm
import PyLean.TextLibs.StringModCap
import PyLean.TextLibs.StringModFmtThm
import PyLean.TextLibs.StringModTplGen
import PyLean.TextLibs.StringModFmtGen
import PyLean.TextLibs.StringModFmtField
import PyLean.TextLibs.Et.Entries
import PyLean.TextLibs.MendEntries
import PyLean.TextLibs.Dom.ExpatEntries
import PyLean.TextLibs.Bd.Entries
import PyLean.TextLibs.Pdb.Entries
import PyLean.TextLibs.EtC.Entries
import PyLean.TextLibs.Ut.Entries
import PyLean.TextLibs.Ut.UtilEntries
import PyLean.TextLibs.Ut.RestEntries
import PyLean.TextLibs.Ut.RunnerEntries
import PyLean.TextLibs.Ut.KallEntries
import PyLean.TextLibs.Ut.SetupEntries
import PyLean.TextLibs.Ut.ChecksEntries
import PyLean.TextLibs.Ut.CallsEntries
import PyLean.TextLibs.Ut.AwaitsEntries
import PyLean.TextLibs.Ut.MockEntries
import PyLean.TextLibs.Ut.AsyncEntries
import PyLean.TextLibs.Ut.MainEntries
import PyLean.TextLibs.Ut.DictPatchEntries
import PyLean.TextLibs.Ut.MagicEntries
import PyLean.TextLibs.Ut.ThreadingEntries
import PyLean.TextLibs.Ut.NcEntries
import PyLean.TextLibs.Ut.PatchEntries
import PyLean.TextLibs.Ut.AutoEntries
import PyLean.TextLibs.Ut.OpenEntries
import PyLean.TextLibs.Sl.Entries
import PyLean.TextLibs.Hs.Entries
import PyLean.TextLibs.Tm.Entries
import PyLean.TextLibs.Fi.Entries
import PyLean.TextLibs.Sk.Entries
import PyLean.TextLibs.Wh.Entries
import PyLean.TextLibs.Wh.ModEntries
import PyLean.TextLibs.Wh.StartEntries
import PyLean.TextLibs.Mf.Entries
import PyLean.TextLibs.Mu.Entries
import PyLean.TextLibs.Mq.Entries
import PyLean.TextLibs.Mp.WorkEntries
import PyLean.TextLibs.Mgr.Entries
import PyLean.TextLibs.Cp.Entries
import PyLean.TextLibs.Cn.Entries
import PyLean.TextLibs.Cs.Entries
import PyLean.TextLibs.Cn.SockEntries
import PyLean.TextLibs.Sy.Entries
import PyLean.TextLibs.Cx.Entries
import PyLean.TextLibs.Pr.Entries
import PyLean.TextLibs.Du.Entries
import PyLean.TextLibs.Ha.Entries
import PyLean.TextLibs.Sm.Entries
import PyLean.TextLibs.Ct.Entries
import PyLean.TextLibs.Aio.TransEntries
import PyLean.TextLibs.Aio.EventsEntries
import PyLean.TextLibs.Aio.StreamsEntries
import PyLean.TextLibs.Rs.Entries
import PyLean.TextLibs.Rd.Entries
import PyLean.TextLibs.Pf.Entries
import PyLean.TextLibs.Sn.Entries
import PyLean.TextLibs.Fk.Entries
import PyLean.TextLibs.Aio.ScopesEntries
import PyLean.TextLibs.Aio.BaseEntries
import PyLean.TextLibs.Aio.ServeEntries
import PyLean.TextLibs.Aio.ConnEntries
import PyLean.TextLibs.Aio.DialEntries
import PyLean.TextLibs.Aio.StagEntries
import PyLean.TextLibs.Aio.TrSockEntries
import PyLean.TextLibs.Aio.SubprocEntries
import PyLean.TextLibs.Aio.BaseSubEntries
import PyLean.TextLibs.Aio.SelectEntries
import PyLean.TextLibs.Aio.WireEntries
import PyLean.TextLibs.Aio.UnixEntries
import PyLean.TextLibs.Aio.SslEntries
import PyLean.TextLibs.Aio.ReplEntries
import PyLean.TextLibs.Aio.ToolsEntries
import PyLean.TextLibs.Aio.ProEntries
import PyLean.TextLibs.Tls.SockEntries
import PyLean.TextLibs.Cma.Entries
import PyLean.TextLibs.Pty.Entries
import PyLean.TextLibs.Ctu.Entries
import PyLean.TextLibs.Lzb.ZstdEntries
import PyLean.TextLibs.Bom.Wide32Entries
import PyLean.TextLibs.Pun.Entries
import PyLean.TextLibs.Spr.Entries
import PyLean.TextLibs.Idn.Entries
import PyLean.TextLibs.Hma.Entries
import PyLean.TextLibs.Cod.Entries
import PyLean.TextLibs.Cpr.Entries
import PyLean.TextLibs.Sgn.Entries
import PyLean.TextLibs.Asc.Entries
import PyLean.TextLibs.Aio.SmallEntries
import PyLean.TextLibs.Aio.GraphEntries
import PyLean.TextLibs.Chs.TableEntries
import PyLean.TextLibs.Chs.PlainEntries
import PyLean.TextLibs.Chs.CoderEntries
import PyLean.TextLibs.Chs.Wrong
import PyLean.TextLibs.Chs.WrongPlain
import PyLean.TextLibs.Chs.WrongCoders
import PyLean.TextLibs.Uuc.Entries
import PyLean.TextLibs.Uuc.Norm
import PyLean.TextLibs.Esf.Entries
import PyLean.TextLibs.Ctp.Entries
import PyLean.TextLibs.Pos.Entries
import PyLean.TextLibs.Tmt.Entries
import PyLean.TextLibs.Sbi.Entries
import PyLean.TextLibs.Cop.Entries
import PyLean.TextLibs.Hst.Entries
import PyLean.TextLibs.Hsl.Entries
import PyLean.TextLibs.Lcl.Entries
import PyLean.TextLibs.Asl.Entries
import PyLean.TextLibs.Ptm.Entries
import PyLean.TextLibs.Pya.Entries
import PyLean.TextLibs.Rlc.Entries
import PyLean.TextLibs.Clz.Entries
import PyLean.TextLibs.Txp.Entries
import PyLean.TextLibs.Scm.Entries
import PyLean.TextLibs.Cip.Entries
import PyLean.TextLibs.Fip.Entries
import PyLean.TextLibs.Cii.Entries
import PyLean.TextLibs.Ciq.Entries
import PyLean.TextLibs.Tmm.Entries
import PyLean.TextLibs.Pyk.EntriesKey
import PyLean.TextLibs.Pyk.EntriesInp
import PyLean.TextLibs.Pyk.EntriesTrc
import PyLean.TextLibs.Pyk.EntriesUtl
import PyLean.TextLibs.Pyk.EntriesCnt
import PyLean.TextLibs.Pyc.Entries

/-!
Text and binary formats, CPython 3.15.2. `Modules/_struct.c` is modelled in
`TextLibs/StructModel.lean`, on the x86-64 LP64 little-endian build the difftest runs on,
with floats as exact bit patterns (`TextLibs/Bits.lean`). `lu_short`, `lu_longlong`,
`lp_longlong` and similar routines are replaced by native ones at start-up on this build,
so only the proofs reach them, not the difftest.

`Modules/binascii.c` and `Lib/base64.py` are in `TextLibs/BinasciiModel.lean` and
`TextLibs/BinasciiRest.lean`. `Modules/_csv.c` and
`Lib/csv.py` are in `TextLibs/CsvModel.lean`, over fallible and re-entrant objects; `Sniffer.sniff` is in
`TextLibs/CsvSniff.lean` and `Sniffer.has_header` in `TextLibs/CsvHasHeader.lean`. The bodies of `Lib/csv.py` over any objects are in
`TextLibs/CsvObj.lean`, and the two guessers of `Sniffer` in `TextLibs/CsvGuess.lean`.
`Lib/re/_parser.py` is in `TextLibs/ReParserTok.lean`, `ReParserEsc.lean` and `ReParse.lean`.
`Lib/urllib/parse.py` is in `TextLibs/UrlModel.lean`, with `unicodedata.normalize` and
`ipaddress.ip_address` as parameters.
`Lib/tomllib/_parser.py` and `Lib/tomllib/_re.py` are in `TextLibs/TomlModel.lean`, with
`parse_float`, `MAX_KEY_PARTS`, `sys.get_int_max_str_digits()`, `cached_tz`'s cache and the frames
left below the recursion limit as parameters.
The binary side of `Lib/plistlib.py` (reader, writer, `load`/`loads`/`dump`/`dumps` dispatch) is in
`TextLibs/PlistModel.lean` and `TextLibs/PlistWrite.lean`, with the frames left as a parameter,
`dict_type=dict`, and the XML parser and writer as parameters.
The XML reader `_PlistParser` is in `TextLibs/PlistXmlRead.lean`, with expat's event stream,
`dict_type()`, `int()` and `float()` as parameters.
-/

namespace PyLean.TextLibs

open PyLean.Registry
open PyLean.TextLibs.Struct
open PyLean.TextLibs.Binascii
open PyLean.TextLibs.Csv
open PyLean.TextLibs.Re
open PyLean.TextLibs.Path
open PyLean.TextLibs.Textwrap
open PyLean.TextLibs.Shlex
open PyLean.TextLibs.Quopri
open PyLean.TextLibs.Html
open PyLean.TextLibs.Difflib
open PyLean.TextLibs.Url
open PyLean.TextLibs.Toml

/-- The integer routines `IntCodesRoundTrip` drives through `runPack` and `runUnpack`. -/
def structIntFns : List String :=
  ["get_pylong", "get_long", "get_ulong", "get_longlong", "get_ulonglong", "get_ssize_t",
   "get_size_t",
   "nu_byte", "nu_ubyte", "nu_short", "nu_ushort", "nu_int", "nu_uint", "nu_long", "nu_ulong",
   "nu_ssize_t", "nu_size_t", "nu_longlong", "nu_ulonglong", "nu_void_p",
   "np_byte", "np_ubyte", "np_short", "np_ushort", "np_int", "np_uint", "np_long", "np_ulong",
   "np_ssize_t", "np_size_t", "np_longlong", "np_ulonglong", "np_void_p",
   "bu_short", "bu_int", "bu_uint", "bu_longlong", "bu_ulonglong",
   "bp_int", "bp_uint", "bp_longlong", "bp_ulonglong",
   "lu_short", "lu_int", "lu_uint", "lu_longlong", "lu_ulonglong",
   "lp_int", "lp_uint", "lp_longlong", "lp_ulonglong"]

/-- The binary parser's `__init__` and `_read_object`, the binary writer's `__init__` and
`_write_object` (`PlistReadObj.lean`, `PlistBinFileSpec.lean`). -/
def plistBinaryEntries : List Entry := [
  { id := "textlibs-plist-read-object", pyFile := "Lib/plistlib.py"
    pyFns := ["_BinaryPlistParser._read_object"]
    statement := "_read_object(ref) with r frames and the parser's _dict_type any callable D (fallible, with a world it may change), for any behaviour of the recursive call: RecursionError without a frame; IndexError('list index out of range') for ref outside self._objects; the cached object (slots, world and file untouched) when the slot is filled; else the offset is sought (OverflowError past PY_SSIZE_T_MAX), the token byte read (IndexError('index out of range') at the end of the file), and every token handled exactly: 0x00/0x08/0x09/0x0f, the int widths (signed from 8 bytes), 0x22/0x23 (struct.error for a short read), 0x33 (NaN: ValueError('cannot convert float NaN to integer'), infinity: OverflowError('cannot convert float infinity to integer'); else the microseconds u = round-half-even(trunc(f)*10**6 + fl(10**6*(f - trunc(f)))) with fl the rounding to a double, OverflowError('days=...; must have magnitude <= 999999999') or ('date value out of range') outside datetime's range, else datetime(2001,1,1) + u microseconds, with tzinfo=UTC exactly when the parser's _aware_datime is true), 0x40/0x50/0x60 through _get_size and _read (ASCII and UTF-16BE decoding), the UID widths, arrays (the list stored in the slot first, each element read in order, the slot holding the prefix), no leaf calling dict_type or changing its world; dicts: _get_size, both ref lists, then self._dict_type() exactly once with the frames left (its exception propagates, outside the try), the object it returned stored in the slot before any element is read, then per (key ref, value ref) pair in order the value read, the key read, result[key] = value on that object, a TypeError of the loop (from a read or from __setitem__) turned into InvalidFileException; InvalidFileException for every other token; a successful call leaves an object in the slot it read and keeps every object already read in its slot. With dict_type=dict (dict() a new empty dict, dict.__setitem__ refusing an unhashable key with TypeError), mapping each dict to its items, _read_object is readObj and parse is parseR, so every readObj statement (ReadObjectSpecDict) holds of it."
    source := "Lib/plistlib.py:547-644 (dict :629-639, cache :553-555, :634, :643), :483-485, :487-510; Modules/_datetimemodule.c (timedelta(seconds=f): accum and the leftover rounding)", status := .proven
    prop := ``Plist.ReadObjectSpec, thm := some ``Plist.readObjectSpec_proven
    notes := "PlistReadObjG.lean: ReadTokenAllG states every token of readTokenG (PlistDictType.lean, the reader with the parser's dict_type D: DictType sigma) for any D and any rd, the dict token through readTokenG_dict (dictStepG fold after D.new, slot set to .map h first); readObjG_closed and readObjG_slot (exact: filled slots keep the same object) for any D; dictD is dict_type=dict (new appends an empty dict, setitem is readObj's unhashable check then dictSet on the projected slots) and readObjG_dict proves Except.map projS (readObjG dictD ...) = readObj ... (projS g) for every state with made, distinct handles (DInv), by a simulation (DSim: same exception or projS-related results, DFrame: no slot or earlier dict changed), and parseG_dict that parseG with dictD and an empty world is parseR; ReadObjectSpec bundles these with ReadObjectSpecDict, the readObj statement below (PlistReadObj.lean). Difftest plist.bp now includes pl_dict_file (small tables of dicts whose key/value refs hit dicts, themselves, lists, strings, ints, an unknown token, a ref past the table, or a ref list past the end of the file, with a counting/raising dict_type factory and LogDict): io kinds 17000/17000 on seeds 11-13 (bp 2481/2481, 2542/2542, 2493/2493; load 4342/4342, 4206/4206, 4250/4250; PLIST_KINDS=io, TZ=UTC). Wrong dict branches rejected on 3.15.2 (mutated plistlib.py copies on PYTHONPATH in a subprocess with a timeout, 6000 io cases seed 11, unmutated copy bp 921/921): result = {} ignoring dict_type (bp 769/921), dict_type() called again per item (895/921), key read before value (919/921), key read then result[key] = None before the value is read (891/921), self._objects[ref] stored only after the loop (880/921, cycles recurse), stored before dict_type() (880/921), dict_type() before the ref lists (918/921), dict_type() inside the try (913/921). Earlier: PlistReadObj.lean (ReadTokenAll over any rd for the recursive call; readObj_slot by induction) with PlistDateRead.lean (date_read: deltaFromSeconds then epochPlus, the C accum model of timedelta(seconds=f), equals the closed form secondsToUs/epochPlusUs for every finite double; Sterbenz for the exact steps). The double rounding of 10**6*frac(f) is CPython's: the closed form matched timedelta(seconds=f) on all 357066 sampled doubles on 3.15.2, while exact rounding of f*10**6 differs on 1018 of them (0.0054025 gives 5402 us, not 5403); 1900-01-01 00:00:00.000001 reads back exactly, 2300-01-01 00:00:00.000001 as .000002. Difftest plist.loads and plist.bp (random 0x33 doubles incl. halfway cases, the datetime range edges, NaN/inf; aware or not; the parser made directly with and without aware_datetime): the whole plist area 17000/17000 on seeds 21-23, bp 2569/2569, 2496/2496, 2511/2511 on seeds 11-13. Wrong functions rejected on 3.15.2 (mutated plistlib.py copies in a subprocess, on 208 doubles): 0x33 truncated to whole seconds, rounded to whole seconds, timedelta(microseconds=f*1e6), exact rounding of Fraction(f)*10**6, an unknown token read as None." }
,
  { id := "textlibs-plist-write-object", pyFile := "Lib/plistlib.py"
    pyFns := ["_BinaryPlistWriter._write_object"]
    statement := "_write_object(value) with r frames, on any file with write and tell: RecursionError with fewer than two frames and KeyError for a value _flatten never recorded, both before any file call; else fp.tell() first (its value stored as the object's offset), then the branch's fp.write calls in order, the first that raises ending the call; per kind the exact calls (frames, bytes): None 00, False 08, True 09; int: -2**63..-1 one write of 0x13 and the 8-byte two's complement inside try/except struct.error (:787-791): if that fp.write raises struct.error it becomes OverflowError(value), any other exception of it propagates; below -2**63 OverflowError(value) before any write; 0..2**8-1 0x10 b, ..2**16-1 0x11, ..2**32-1 0x12, ..2**63-1 0x13, ..2**64-1 0x14 and 16 bytes, else OverflowError(value); float 0x23 and its 8 bytes; datetime 0x33 and the double nearest u/10**6 for u its microseconds from 2001-01-01: naive with aware_datetime false as is, aware with aware_datetime false TypeError(\"can't subtract offset-naive and offset-aware datetimes\"), aware with aware_datetime true u minus its offset (OverflowError('date value out of range') outside datetime's range), naive with aware_datetime true converted through the local time zone (astimezone; its exception propagates); bytes/bytearray the _write_size header (a write one frame deeper) then the data; str all-ASCII the 0x5 header (inside the try of :821-827) then the bytes; if that header fp.write raises UnicodeEncodeError the except runs from the state the raising write left: the 0x6 header with the length, then the UTF-16BE bytes (the call can succeed), and any other exception of the header write, and every exception of the data write, propagates; any surrogate a UnicodeEncodeError before any write; else the 0x6 header with the UTF-16 code-unit count then the UTF-16BE bytes, nothing caught; UID ValueError('UIDs must be positive') below 0, the 0x80/0x81/0x83/0x87 widths, OverflowError('UID(d)') from 2**64; list/tuple the 0xA header and the element refs in refSize bytes; dict/frozendict _dict_items (its TypeError), 'keys must be strings' unless skipkeys drops the non-str keys, then the 0xD header, the key refs and the value refs as two writes; any other type TypeError(value)."
    source := "Lib/plistlib.py:774-869 (try blocks :787-791, :821-827), :758-772, :752-756", status := .proven
    prop := ``Plist.WriteObjectFull, thm := some ``Plist.writeObjectFull_proven
    notes := "PlistBinFile.lean writeObjectF over a WFile (write, tell, and writeFail: the file's state after a write raised, read only by the except of :825-827): getrefnum, tell, then writeBranchF, which mirrors the two try blocks call by call (writeNegIntF :787-791, catching struct.error from struct.pack and from fp.write itself; writeStrF :821-829, whose try covers value.encode('ascii') and _write_size(0x50, ...) with its fp.write, so a UnicodeEncodeError from the file goes to the utf-16be branch) and makes every other branch's objChunks writes in order (each computes what can raise before its first write). PlistBinFileSpec.lean WriteBranchSpec (per kind of value and per exception class of the file's write: struct.error, UnicodeEncodeError, anything else), WriteObjectCallsSpec, ObjChunksSpec; PlistWriteObjSpec.lean WriteObjectSpec (the bytes on writeObjectR). Hypotheses: the containers' elements are in the tables and their refnums fit refSize (what write establishes: _flatten and _count_to_size(len(self._objlist))). Scope limits: tell returns a non-negative int; datetimes as microseconds and an optional UTC offset; localToUtc is the machine's local-time conversion; an exception class is known by name (struct.error is `error`), so a user subclass of struct.error or UnicodeEncodeError is not represented. Smoke-tested on 3.15.2 with a user file whose write raises struct.error, UnicodeEncodeError or ValueError at each call, recording the call first or not: -5 with struct.error at its write gives OverflowError('-5'), 'abc' with UnicodeEncodeError at its 0x5 header write (recorded) succeeds with writes [b'S', b'c', b'\\x00a\\x00b\\x00c'], unrecorded it raises again at the 0x6 header write; everything else propagates. Difftest plist.bw and plist.dump (difftest/textlibs_diff.py PlbFile: write raising ValueError, struct.error or UnicodeEncodeError at a chosen call, recording it first or not; a quarter of bw cases a list of a negative int and a str with the failure in the first calls; TZ=UTC, PLIST_KINDS=io, 17000 cases a seed): bw 5140/5140, 5109/5109, 5066/5066 and dump 5061/5061, 5122/5122, 5100/5100 on seeds 11-13. Wrong functions rejected on 3.15.2 (mutated plistlib.py copies on PYTHONPATH in a subprocess with a timeout, the same difftest, 6000 cases seed 11; unmutated copy 6000/6000): the negative int's fp.write moved out of the try (the reviewed model; bw 1818/1832), the str header write moved out of the try (the reviewed model; bw 1824/1832), except Exception for except struct.error (bw 1795/1832), except ValueError for except UnicodeEncodeError (bw 1831/1832). Earlier ones: a date written with token 0x23, date microseconds dropped (int(f)), a naive date with aware_datetime taken as UTC, a naive date raising when aware_datetime, the bytes size header and payload in one write." }
,
  { id := "textlibs-plist-bp-init", pyFile := "Lib/plistlib.py"
    pyFns := ["_BinaryPlistParser.__init__"]
    statement := "_BinaryPlistParser(dict_type, aware_datetime) is one Python frame (RecursionError without one) and sets _dict_type to dict_type, for any object, and _aware_datime (sic) to aware_datetime, False when left out; load(fp, fmt=FMT_BINARY, dict_type=d, aware_datetime=a) on any file makes the parser through that __init__ and calls parse(fp) with the two fields it stored (RecursionError below two frames); _read_object reads every nested object with the same _dict_type; a dict token, for any dict_type (any callable, any behaviour, over any state of the world it may change) and any behaviour of the recursive call, calls the stored dict_type exactly once, after reading the two ref lists and before reading any element, makes what it returned the token's object, then for each (key ref, value ref) pair in order reads the value, then the key, then calls result[key] = value on that same object, a TypeError of the loop becoming InvalidFileException() and an exception of dict_type() itself propagating unchanged; concretely, for every dict_type, load of the 49 bytes dumps({'a': {}}, fmt=FMT_BINARY) with r+7 frames calls dict_type() for the outer dict (r+4 frames left), then for the inner dict (r+3), then outer['a'] = inner once (r+4), and returns [outer, 'a', inner] with the outer object at the root and the world after those three calls, each call's exception going to parse (through the outer dict's try for the second and third); and _aware_datime is what _read_object's 0x33 token reads, whatever dict_type is: on a BytesIO holding a binary plist whose one object is 0x33 with any 8 bytes that convert to a datetime (us microseconds from 2001-01-01), load returns that datetime, tzinfo=UTC exactly when aware_datetime is true, dict_type never called."
    source := "Lib/plistlib.py:483-485, :912-913, :629-639, :587-595, :508-509", status := .proven
    prop := ``Plist.BinParserInitSpec, thm := some ``Plist.binParserInitSpec_proven
    notes := "PlistBinFile.lean binParserInitR (BinParser D: the dict_type field of any type D, stored as given); PlistDictType.lean the binary reader with any dict_type: DictType sigma (new: dict_type() with its frames, fallible, returning a handle for the object it made; setitem: result[key] = value with the handle, the heap and the two slots, fallible), readTokenG/readObjG/dictLoopG/parseBodyG/parseG mirroring PlistModel.lean's readToken/readObj/parseR except the dict branch (:629-639: _get_size, both ref lists, dict_type(), the slot set to that object, then per pair rd value, rd key, setitem; except TypeError -> InvalidFileException), parseG taking the parser p that __init__ made and reading p.dictType and p.awareDatime; PlistFileIO.lean loadF passes dict_type to __init__ and the two stored fields to parse (:912-913). PlistDictTypeSpec.lean BinParserInitSpec: loadF_binary, readObjG_succ, readTokenG_dict (any D, any rd), loadF_nested (every D on dumps({'a': {}}): the exact three calls, their frames and arguments, and every exception path), parseBodyG_oneDate. Scope limits: dict_type() and __setitem__ do not change the objects already read nor call back into the parser; the world's state after an exception is not returned; aware_datetime is a bool. The _read_object row (PlistReadObjG.lean) states readObjG for any D and proves readObjG with dictD equals readObj (readObjG_dict, parseG_dict). Difftest plist.bp (_BinaryPlistParser(dt) or (dt, aware) made directly, then parse(BytesIO(data)) under a frame limit, against parseG with PlistFileDiff.lean harnessD; 60% of cases a custom dict_type: dict, collections.OrderedDict, list, or LogDict (a dict subclass whose Python __setitem__ counts calls, raises TypeError/KeyError/ValueError('si') at a chosen call, else logs ['set', len(self)]), either the type itself or a Python factory that counts calls, raises TypeError/KeyError/ValueError('dt') at a chosen call, else logs ['new', k] and returns the type's instance; half of those on dumps of a random nest of dicts and lists; the result encoded with each mapping's type, plus the log) and plist.load (load(..., dict_type=dict, OrderedDict, list or a function), both parsers' parse patched to return the stored aware field and the name of the stored _dict_type): bp 2507/2507, 2557/2557, 2561/2561 and load 4251/4251, 4257/4257, 4227/4227 on seeds 11-13 (17000 cases a seed, PLIST_KINDS=io, TZ=UTC; all io cases 17000/17000 each), whole plist area 17000/17000 on seed 21. Wrong functions rejected on 3.15.2 (mutated plistlib.py copies on PYTHONPATH in a subprocess with a timeout, 6000 cases seed 11; unmutated copy 6000/6000): self._dict_type = dict regardless of the argument (bp 747/900, load 1385/1520), dict_type called twice per dict token (bp 853/900), dict_type ignored for nested dicts ({} unless ref is the top object; bp 817/900). Earlier ones: aware_datetime dropped, negated, default True. Smoke on 3.15.2: dumps({'a': {}}, fmt=FMT_BINARY) is the 49 bytes of nestedDictPlist; load of it with a logging factory under 7 frames logs new, new, set and returns {'a': {}}, under 6 raises RecursionError after the first new; a factory raising TypeError at the top dict gives TypeError, at the nested dict InvalidFileException; KeyError from either propagates; ValueError becomes InvalidFileException; dict_type=list gives [] for an empty dict and InvalidFileException otherwise." }
,
  { id := "textlibs-plist-bw-init", pyFile := "Lib/plistlib.py"
    pyFns := ["_BinaryPlistWriter.__init__"]
    statement := "_BinaryPlistWriter(fp, sort_keys, skipkeys, aware_datetime) is one Python frame (RecursionError without one) and sets _fp, _sort_keys, _skipkeys, _aware_datetime to the arguments, aware_datetime False when left out; write's configuration is exactly those flags (_dict_items(value, self._sort_keys, self._skipkeys), if self._aware_datetime)."
    source := "Lib/plistlib.py:662-666, :736, :809, :854", status := .proven
    prop := ``Plist.BinWriterInitSpec, thm := some ``Plist.binWriterInitSpec_proven
    notes := "PlistBinFile.lean binWriterInitR and BinWriter.cfg; dump uses them (dumpF). Difftest plist.bw: _BinaryPlistWriter(f, sort, skip) or with aware made directly, then write(root) on the recording file: 5061/5061, 5182/5182, 5107/5107 on seeds 11-13. Wrong functions rejected on 3.15.2 (mutated plistlib.py copies in a subprocess): sort_keys and skipkeys swapped, default aware_datetime=True, skipkeys ignored." }
]

/-- The `Lib/ntpath.py` entries of the Linux build, kept out of `entries`'s literal, which is at Lean's
recursion depth. -/
def ntpathEntries : List Entry := [
  { id := "textlibs-path-nt-get-bothseps", pyFile := "Lib/ntpath.py"
    pyFns := ["_get_bothseps"]
    statement := "_get_bothseps(path) is b'\\/' exactly when path is a bytes and '\\/' for every other object (str, os.PathLike whose __fspath__ is not called, anything else)."
    source := "Lib/ntpath.py:34-38", status := .proven
    prop := ``Path.NtBothsepsSpec, thm := some ``Path.ntBothsepsSpec_proven
    notes := "Platform scope: what `import ntpath` runs on the Linux build of 3.15.2: `nt` and `_winapi` are absent, so splitroot, normpath, normcase and abspath are the Python fallbacks (Lib/ntpath.py:174-216, :477-511, :69-77, :519-528), os.environ is the posix one (bytes data, keys encoded and values decoded with UTF-8 and surrogateescape), os.getcwd()/os.getcwdb() fallible, and ismount runs with _getvolumepathname = None. Difftest (difftest/textlibs_diff.py, path area, ntpath cases with patched os.environ/os.environb/os.getcwd/os.getcwdb and str, bytes, os.PathLike and non-path arguments): whole textlibs mix 17000/17000 on seeds 1, 2, 3. PathNtModel.lean bothseps; PathNtSplit.lean. Difftest path.nbothseps 47/47 (seed 1). Wrong functions rejected on 3.15.2 (mutated ntpath.py copies in a subprocess with a timeout): b'\\' for bytes, '/' for str, the isinstance test negated." },
  { id := "textlibs-path-nt-isabs", pyFile := "Lib/ntpath.py"
    pyFns := ["isabs"]
    statement := "ntpath.isabs(s): the error of os.fspath, else, for the str or bytes it returns, true exactly when its first three characters with / made \\ have ':\\' at index 1 or start with two backslashes."
    source := "Lib/ntpath.py:80-95", status := .proven
    prop := ``Path.NtIsabsSpec, thm := some ``Path.ntIsabsSpec_proven
    notes := "Platform scope: what `import ntpath` runs on the Linux build of 3.15.2: `nt` and `_winapi` are absent, so splitroot, normpath, normcase and abspath are the Python fallbacks (Lib/ntpath.py:174-216, :477-511, :69-77, :519-528), os.environ is the posix one (bytes data, keys encoded and values decoded with UTF-8 and surrogateescape), os.getcwd()/os.getcwdb() fallible, and ismount runs with _getvolumepathname = None. Difftest (difftest/textlibs_diff.py, path area, ntpath cases with patched os.environ/os.environb/os.getcwd/os.getcwdb and str, bytes, os.PathLike and non-path arguments): whole textlibs mix 17000/17000 on seeds 1, 2, 3. PathModel.lean isabsN (mirrors the 3.15.2 body), PathNtSplit.lean ntAbs. Difftest path.nisabs 90/90 (seed 1). Wrong functions rejected on 3.15.2: no replace(altsep, sep) (isabs('c:/x') False), startswith(colon_sep) without the index 1, s[:2], 'and' for 'or'." },
  { id := "textlibs-path-nt-split", pyFile := "Lib/ntpath.py"
    pyFns := ["split"]
    statement := "ntpath.split(p): the error of os.fspath, else a pair of the same kind: the drive and root of splitroot, then the rest up to its last \\ or / with trailing separators stripped; and the text after that last separator."
    source := "Lib/ntpath.py:224-237", status := .proven
    prop := ``Path.NtSplitSpec, thm := some ``Path.ntSplitSpec_proven
    notes := "Platform scope: what `import ntpath` runs on the Linux build of 3.15.2: `nt` and `_winapi` are absent, so splitroot, normpath, normcase and abspath are the Python fallbacks (Lib/ntpath.py:174-216, :477-511, :69-77, :519-528), os.environ is the posix one (bytes data, keys encoded and values decoded with UTF-8 and surrogateescape), os.getcwd()/os.getcwdb() fallible, and ismount runs with _getvolumepathname = None. Difftest (difftest/textlibs_diff.py, path area, ntpath cases with patched os.environ/os.environb/os.getcwd/os.getcwdb and str, bytes, os.PathLike and non-path arguments): whole textlibs mix 17000/17000 on seeds 1, 2, 3. PathNtModel.lean splitNt/splitScan; PathNtSplit.lean split_shape (the while loop by induction). Difftest path.nsplit 111/111 (seed 1). Wrong functions rejected on 3.15.2: head not rstripped (split('c:\\a\\b') gives 'c:\\a\\'), 'while i > 1' (split('ab')), the root dropped." },
  { id := "textlibs-path-nt-basename", pyFile := "Lib/ntpath.py"
    pyFns := ["basename"]
    statement := "ntpath.basename(p): the error of os.fspath, else the tail of split, of the same kind, in primitive terms (everything after the last separator past the drive and root)."
    source := "Lib/ntpath.py:256-258", status := .proven
    prop := ``Path.NtBasenameSpec, thm := some ``Path.ntBasenameSpec_proven
    notes := "Platform scope: what `import ntpath` runs on the Linux build of 3.15.2: `nt` and `_winapi` are absent, so splitroot, normpath, normcase and abspath are the Python fallbacks (Lib/ntpath.py:174-216, :477-511, :69-77, :519-528), os.environ is the posix one (bytes data, keys encoded and values decoded with UTF-8 and surrogateescape), os.getcwd()/os.getcwdb() fallible, and ismount runs with _getvolumepathname = None. Difftest (difftest/textlibs_diff.py, path area, ntpath cases with patched os.environ/os.environb/os.getcwd/os.getcwdb and str, bytes, os.PathLike and non-path arguments): whole textlibs mix 17000/17000 on seeds 1, 2, 3. PathNtSplit.lean, from NtSplitSpec. Difftest path.nbasename 33/33 (seed 1). Wrong functions rejected on 3.15.2: split(p)[0], trailing separators stripped first (basename('a/b/') 'b'), splitroot(p)[2]." },
  { id := "textlibs-path-nt-dirname", pyFile := "Lib/ntpath.py"
    pyFns := ["dirname"]
    statement := "ntpath.dirname(p): the error of os.fspath, else the head of split, of the same kind, in primitive terms (drive, root, then the rest up to the last separator without trailing separators)."
    source := "Lib/ntpath.py:263-265", status := .proven
    prop := ``Path.NtDirnameSpec, thm := some ``Path.ntDirnameSpec_proven
    notes := "Platform scope: what `import ntpath` runs on the Linux build of 3.15.2: `nt` and `_winapi` are absent, so splitroot, normpath, normcase and abspath are the Python fallbacks (Lib/ntpath.py:174-216, :477-511, :69-77, :519-528), os.environ is the posix one (bytes data, keys encoded and values decoded with UTF-8 and surrogateescape), os.getcwd()/os.getcwdb() fallible, and ismount runs with _getvolumepathname = None. Difftest (difftest/textlibs_diff.py, path area, ntpath cases with patched os.environ/os.environb/os.getcwd/os.getcwdb and str, bytes, os.PathLike and non-path arguments): whole textlibs mix 17000/17000 on seeds 1, 2, 3. PathNtSplit.lean, from NtSplitSpec. Difftest path.ndirname 48/48 (seed 1). Wrong functions rejected on 3.15.2: split(p)[1], the root dropped (dirname('c:\\x') 'c:'), the head rstripped of separators once more." },
  { id := "textlibs-path-nt-ismount", pyFile := "Lib/ntpath.py"
    pyFns := ["ismount"]
    statement := "ntpath.ismount(path) on Linux: the error of os.fspath, or of abspath (os.getcwd()/os.getcwdb() for a relative path); else, for what abspath returns, true when its drive starts with a separator (UNC or device) and nothing follows the drive and root, or when it has a root and nothing follows; false otherwise (no volume query)."
    source := "Lib/ntpath.py:278-299", status := .proven
    prop := ``Path.NtIsmountSpec, thm := some ``Path.ntIsmountSpec_proven
    notes := "Platform scope: what `import ntpath` runs on the Linux build of 3.15.2: `nt` and `_winapi` are absent, so splitroot, normpath, normcase and abspath are the Python fallbacks (Lib/ntpath.py:174-216, :477-511, :69-77, :519-528), os.environ is the posix one (bytes data, keys encoded and values decoded with UTF-8 and surrogateescape), os.getcwd()/os.getcwdb() fallible, and ismount runs with _getvolumepathname = None. Difftest (difftest/textlibs_diff.py, path area, ntpath cases with patched os.environ/os.environb/os.getcwd/os.getcwdb and str, bytes, os.PathLike and non-path arguments): whole textlibs mix 17000/17000 on seeds 1, 2, 3. PathNtModel.lean ismountNt, abspathNt (fallback :519-528, NtAbspathLinux in PathNtReserved.lean). Difftest path.nismount 87/87 (seed 1). Wrong functions rejected on 3.15.2: the UNC branch dropped (ismount('\\\\srv\\sh') False), 'if root' without 'not rest', abspath skipped (ismount('c:\\x\\..')), True when there is no volume query (ismount('c:'))." },
  { id := "textlibs-path-nt-isreservedname", pyFile := "Lib/ntpath.py"
    pyFns := ["_isreservedname"]
    statement := "_isreservedname(name) for every str: ending in '.' or ' ' it is reserved unless it is '.' or '..'; else reserved if it has a character of _reserved_chars (controls, \" * : < > ? | / \\); else reserved exactly when the part before the first '.', right-stripped of spaces and upper-cased (str.upper, whose error passes on), is CON, PRN, AUX, NUL, CONIN$, CONOUT$, or COM/LPT followed by 1-9, superscript 1, 2 or 3."
    source := "Lib/ntpath.py:320-333, :302-311", status := .proven
    prop := ``Path.NtIsreservednameSpec, thm := some ``Path.ntIsreservednameSpec_proven
    notes := "Platform scope: what `import ntpath` runs on the Linux build of 3.15.2: `nt` and `_winapi` are absent, so splitroot, normpath, normcase and abspath are the Python fallbacks (Lib/ntpath.py:174-216, :477-511, :69-77, :519-528), os.environ is the posix one (bytes data, keys encoded and values decoded with UTF-8 and surrogateescape), os.getcwd()/os.getcwdb() fallible, and ismount runs with _getvolumepathname = None. Difftest (difftest/textlibs_diff.py, path area, ntpath cases with patched os.environ/os.environb/os.getcwd/os.getcwdb and str, bytes, os.PathLike and non-path arguments): whole textlibs mix 17000/17000 on seeds 1, 2, 3. PathNtModel.lean isreservednameNt (the frozensets by enumeration, reservedNames_eq by decide). Difftest path.nisreservedname 50/50 (seed 1). Wrong functions rejected on 3.15.2: True for '.' and '..', the character check dropped ('a:b'), no rstrip(' ') ('nul .txt'), no upper()." },
  { id := "textlibs-path-nt-isreserved", pyFile := "Lib/ntpath.py"
    pyFns := ["isreserved"]
    statement := "ntpath.isreserved(path): the error of os.fspath (inside splitroot); else the rest after the drive and root, os.fsdecode'd (error passed on), / made \\, split at \\, checked by _isreservedname from the last component: true at the first reserved one, false if none, and the error of the first check that raises before that."
    source := "Lib/ntpath.py:313-318", status := .proven
    prop := ``Path.NtIsreservedSpec, thm := some ``Path.ntIsreservedSpec_proven
    notes := "Platform scope: what `import ntpath` runs on the Linux build of 3.15.2: `nt` and `_winapi` are absent, so splitroot, normpath, normcase and abspath are the Python fallbacks (Lib/ntpath.py:174-216, :477-511, :69-77, :519-528), os.environ is the posix one (bytes data, keys encoded and values decoded with UTF-8 and surrogateescape), os.getcwd()/os.getcwdb() fallible, and ismount runs with _getvolumepathname = None. Difftest (difftest/textlibs_diff.py, path area, ntpath cases with patched os.environ/os.environb/os.getcwd/os.getcwdb and str, bytes, os.PathLike and non-path arguments): whole textlibs mix 17000/17000 on seeds 1, 2, 3. PathNtModel.lean isreservedNt/anyReserved (any over reversed, short-circuiting); PathNtReserved.lean. Difftest path.nisreserved 94/94 (seed 1). Wrong functions rejected on 3.15.2: only the last component (isreserved('a/nul/b') False), no replace(altsep, sep) ('a/b' True), the drive not split off ('c:\\x\\y' True)." },
  { id := "textlibs-path-nt-expanduser", pyFile := "Lib/ntpath.py"
    pyFns := ["expanduser"]
    statement := "ntpath.expanduser(path) on Linux: the error of os.fspath; the path itself unless it starts with ~; else the user name runs to the first \\ or /; the home is %USERPROFILE%, or (if %HOMEPATH% is set) join(%HOMEDRIVE% or '', %HOMEPATH%), or the path is returned; for ~name different from %USERNAME% (None if unset) the home becomes join(dirname(home), name) when %USERNAME% is basename(home), else the path is returned; the result is the home (os.fsencode'd for bytes, error passed on) followed by the rest of the path."
    source := "Lib/ntpath.py:345-389", status := .proven
    prop := ``Path.NtExpanduserSpec, thm := some ``Path.ntExpanduserSpec_proven
    notes := "Platform scope: what `import ntpath` runs on the Linux build of 3.15.2: `nt` and `_winapi` are absent, so splitroot, normpath, normcase and abspath are the Python fallbacks (Lib/ntpath.py:174-216, :477-511, :69-77, :519-528), os.environ is the posix one (bytes data, keys encoded and values decoded with UTF-8 and surrogateescape), os.getcwd()/os.getcwdb() fallible, and ismount runs with _getvolumepathname = None. Difftest (difftest/textlibs_diff.py, path area, ntpath cases with patched os.environ/os.environb/os.getcwd/os.getcwdb and str, bytes, os.PathLike and non-path arguments): whole textlibs mix 17000/17000 on seeds 1, 2, 3. PathNtModel.lean expanduserNt/userhomeNt/userGuessNt over NtOs (environment as bytes); PathNtUser.lean (NtUserhomeSpec, NtUserGuessSpec composed). Difftest path.nexpanduser 96/96 (seed 1). Wrong functions rejected on 3.15.2: 'HOMEDRIVE' tested for 'HOMEPATH' (expanduser('~/x') with only HOMEPATH), the guess made whatever %USERNAME% is, only \\ ending the user name, no os.fsencode for bytes (TypeError)." },
  { id := "textlibs-path-nt-expandvars", pyFile := "Lib/ntpath.py"
    pyFns := ["expandvars"]
    statement := "ntpath.expandvars(path) on Linux: the error of os.fspath; the path when it has neither $ nor %; else sub(repl, path) with _varpattern scanned from the left: a quoted '...' (or an unterminated ' to the end) copied, %% gives %, %name% the value or the reference unchanged, an unterminated % copied, $$ gives $, $name ([-\\w]+, ASCII) and ${name} the value or the reference unchanged, an unterminated ${ copied; lookups use os.environb for bytes and os.environ for str (key encoded, value decoded with UTF-8 and surrogateescape), only KeyError leaving the reference, any other error raised, the first from the left winning."
    source := "Lib/ntpath.py:409-467", status := .proven
    prop := ``Path.NtExpandvarsSpec, thm := some ``Path.ntExpandvarsSpec_proven
    notes := "Platform scope: what `import ntpath` runs on the Linux build of 3.15.2: `nt` and `_winapi` are absent, so splitroot, normpath, normcase and abspath are the Python fallbacks (Lib/ntpath.py:174-216, :477-511, :69-77, :519-528), os.environ is the posix one (bytes data, keys encoded and values decoded with UTF-8 and surrogateescape), os.getcwd()/os.getcwdb() fallible, and ismount runs with _getvolumepathname = None. Difftest (difftest/textlibs_diff.py, path area, ntpath cases with patched os.environ/os.environb/os.getcwd/os.getcwdb and str, bytes, os.PathLike and non-path arguments): whole textlibs mix 17000/17000 on seeds 1, 2, 3. PathNtModel.lean varTok/varScan (the regex alternatives in order), varLookup; PathNtVars.lean NtVarScanSpec (13 clauses) composed. A lone surrogate other than U+DC80-U+DCFF in a name (expandvars('%\\ud800%')) raises UnicodeEncodeError from os.environ rather than leaving the reference (posixpath does the same); stated, not filed. Difftest path.nexpandvars 127/127 (seed 1). Wrong functions rejected on 3.15.2: '%%' kept as '%%', the unterminated-brace check dropped ('${AA' expands A), the name for an unset variable ('$Z' gives 'Z'), \\w+ for [-\\w]+ ('$B-C')." },
  { id := "textlibs-path-nt-relpath", pyFile := "Lib/ntpath.py"
    pyFns := ["relpath"]
    statement := "ntpath.relpath(path, start) on Linux: the error of os.fspath(path); ValueError('no path specified') for an empty path; the error of os.fspath(start) (start defaulting to '.' of the path's kind); then, an exception of the kinds caught at :805 becoming TypeError(\"Can't mix strings and bytes in path components\") when path and start differ in kind: the error of abspath(start), then abspath(path), of normcase of the start's then the path's drive, ValueError('path is on mount %r, start on mount %r') when those differ, the TypeError of splitting a non-empty rest of the other kind; else with k the number of leading components (rest split at \\, none for an empty rest) equal under normcase (the error of normcase on the pair stopping it), '..' per remaining start component then the remaining path components joined with \\, or '.' if none."
    source := "Lib/ntpath.py:763-807", status := .proven
    prop := ``Path.NtRelpathSpec, thm := some ``Path.ntRelpathSpec_proven
    notes := "Platform scope: what `import ntpath` runs on the Linux build of 3.15.2: `nt` and `_winapi` are absent, so splitroot, normpath, normcase and abspath are the Python fallbacks (Lib/ntpath.py:174-216, :477-511, :69-77, :519-528), os.environ is the posix one (bytes data, keys encoded and values decoded with UTF-8 and surrogateescape), os.getcwd()/os.getcwdb() fallible, and ismount runs with _getvolumepathname = None. Difftest (difftest/textlibs_diff.py, path area, ntpath cases with patched os.environ/os.environb/os.getcwd/os.getcwdb and str, bytes, os.PathLike and non-path arguments): whole textlibs mix 17000/17000 on seeds 1, 2, 3. PathNtModel.lean relpathNt/relBody/relCount/relParts; PathNtRel.lean relCount_spec (the for loop by induction). normcase is the fallback :69-77 (normcaseNt), abspath the fallback (NtAbspathLinux). Difftest path.nrelpath 157/157 (seed 1). Wrong functions rejected on 3.15.2: no '.' for an empty result (relpath('a', 'a') ''), components compared without normcase, start defaulting to sep, _check_arg_types dropped (bytes path, str start gives ValueError)." },
  { id := "textlibs-path-nt-commonpath", pyFile := "Lib/ntpath.py"
    pyFns := ["commonpath"]
    statement := "ntpath.commonpath(paths): the error of iterating or of os.fspath on an item, in order; ValueError for none; else each path with / made \\ and lower-cased is split by splitroot in order, a path of the other kind than the first giving TypeError(\"Can't mix strings and bytes in path components\") and a lowering error passed on through the except at :866; ValueError when the lowered drives differ, then when the roots differ ('absolute and relative' if the first path has a drive, else 'rooted and not-rooted'); else the first path's drive and root (case kept) and its components (empty and '.' dropped), as many as the smallest and largest component lists by list order share, joined with \\."
    source := "Lib/ntpath.py:820-868", status := .proven
    prop := ``Path.NtCommonpathSpec, thm := some ``Path.ntCommonpathSpec_proven
    notes := "Platform scope: what `import ntpath` runs on the Linux build of 3.15.2: `nt` and `_winapi` are absent, so splitroot, normpath, normcase and abspath are the Python fallbacks (Lib/ntpath.py:174-216, :477-511, :69-77, :519-528), os.environ is the posix one (bytes data, keys encoded and values decoded with UTF-8 and surrogateescape), os.getcwd()/os.getcwdb() fallible, and ismount runs with _getvolumepathname = None. Difftest (difftest/textlibs_diff.py, path area, ntpath cases with patched os.environ/os.environb/os.getcwd/os.getcwdb and str, bytes, os.PathLike and non-path arguments): whole textlibs mix 17000/17000 on seeds 1, 2, 3. PathNtModel.lean commonpathNt/commonBody/lowerSplit/commonCatch/cutLoop over PIter (a fallible iterable); PathNtCommon.lean cutLoop_spec (the for/else by induction). Difftest path.ncommonpath 126/126 (seed 1). Wrong functions rejected on 3.15.2: s1 = split_paths[0] for min (commonpath(['a\\b\\c', 'a\\b']) 'a\\b\\c'), no lower() ('c:\\a\\b', 'C:/A/c' differ in drive), the else clause dropped, 'if root' for 'if drive'." }
]

/-- The XML reader (`_PlistParser`) and `load`/`dump` entries of `Lib/plistlib.py`, kept out of
`entries`'s literal, which is at Lean's recursion depth. -/
def pxScope : String := "Platform scope: Lib/posixpath.py as `import posixpath` runs it on the Linux build of 3.15.2: normpath is the C posix._path_normpath (bytes decoded and re-encoded with UTF-8 and surrogateescape), os.environ/os.environb a pinned mapping (keys encoded and values decoded with UTF-8 and surrogateescape), os.getcwd()/os.getcwdb() fallible, os.lstat/os.readlink abstract fallible calls behind CPython's path_converter (TypeError naming the function, __fspath__ errors, UnicodeEncodeError of surrogateescape, ValueError for an embedded NUL, OSError subclass by errno with the converted filename), pwd.getpwuid/getpwnam pinned databases (pwd is importable on Linux, so the ImportError branches are dead; the vxworks branch is dead on Linux). str, bytes, os.PathLike (fallible __fspath__) and non-path arguments. Difftest (difftest/textlibs_diff.py, path area, posixpath cases with patched os.environ, os.environb, os.getcwd, os.getcwdb, os.lstat, os.readlink, os.getuid, pwd.getpwuid, pwd.getpwnam drawn from per-case tables, including symlink trees): whole textlibs mix 17000/17000 on seeds 1, 2, 3."

def posixpathEntries : List Entry := [
  { id := "textlibs-path-px-get-sep", pyFile := "Lib/posixpath.py"
    pyFns := ["_get_sep"]
    statement := "posixpath._get_sep(path) is b'/' exactly when path is a bytes and '/' for every other object (str, os.PathLike whose __fspath__ is not called, anything else)."
    source := "Lib/posixpath.py:43-47", status := .proven
    prop := ``Path.PxGetSepSpec, thm := some ``Path.pxGetSepSpec_proven
    notes := pxScope ++ " PathModel.lean getSepP; PathPxSplit.lean. Difftest path.pgetsep 41/41 (seed 1). Wrong functions rejected on 3.15.2 (mutated posixpath.py copies in a subprocess with a timeout): '/' for bytes (isabs(b'/x') raises), isinstance(path, str), '\\\\' for str." },
  { id := "textlibs-path-px-normcase", pyFile := "Lib/posixpath.py"
    pyFns := ["normcase"]
    statement := "posixpath.normcase(s) is os.fspath(s): a str or bytes unchanged, the result of __fspath__ (or its error, or the TypeError for a bad result), and the TypeError for any other object."
    source := "Lib/posixpath.py:54-56", status := .proven
    prop := ``Path.PxNormcaseSpec, thm := some ``Path.pxNormcaseSpec_proven
    notes := pxScope ++ " PathPxModel.lean normcaseP (mirrors the 3.15.2 body); PathPxSplit.lean. Difftest path.pnormcase 30/30 (seed 1). Wrong functions rejected on 3.15.2: return s (no fspath), .lower(), str(...) of bytes." },
  { id := "textlibs-path-px-isabs", pyFile := "Lib/posixpath.py"
    pyFns := ["isabs"]
    statement := "posixpath.isabs(s): the error of os.fspath, else whether the str or bytes it returns starts with '/' (b'/')."
    source := "Lib/posixpath.py:62-66", status := .proven
    prop := ``Path.PxIsabsSpec, thm := some ``Path.pxIsabsSpec_proven
    notes := pxScope ++ " PathModel.lean isabsP (getSepP, startsWithL; mirrors the 3.15.2 body); PathPxSplit.lean. Difftest path.pisabs 80/80 (seed 1). Wrong functions rejected on 3.15.2: startswith(sep*2), no os.fspath (PathLike raises), s[:1] == '/' (bytes False)." },
  { id := "textlibs-path-px-splitdrive", pyFile := "Lib/posixpath.py"
    pyFns := ["splitdrive"]
    statement := "posixpath.splitdrive(p): the error of os.fspath, else the pair (empty of the same kind, the str or bytes itself)."
    source := "Lib/posixpath.py:132-136", status := .proven
    prop := ``Path.PxSplitdriveSpec, thm := some ``Path.pxSplitdriveSpec_proven
    notes := pxScope ++ " PathPxModel.lean splitdriveP (mirrors the 3.15.2 body); PathPxSplit.lean. Difftest path.psplitdrive 22/22 (seed 1). Wrong functions rejected on 3.15.2: '' for bytes, (p[:1], p[1:]), no os.fspath." },
  { id := "textlibs-path-px-basename", pyFile := "Lib/posixpath.py"
    pyFns := ["basename"]
    statement := "posixpath.basename(p): the error of os.fspath, else, of the same kind, the text after the last '/' (all of it when there is none): the suffix with no '/' that leaves a prefix empty or ending in '/'."
    source := "Lib/posixpath.py:167-172", status := .proven
    prop := ``Path.PxBasenameSpec, thm := some ``Path.pxBasenameSpec_proven
    notes := pxScope ++ " PathModel.lean basenameP (mirrors the 3.15.2 body with _get_sep); PathPxSplit.lean PxTailShape. Difftest path.pbasename 65/65 (seed 1). Wrong functions rejected on 3.15.2: find for rfind, rfind without + 1, p[i:] or p." },
  { id := "textlibs-path-px-dirname", pyFile := "Lib/posixpath.py"
    pyFns := ["dirname"]
    statement := "posixpath.dirname(p): the error of os.fspath, else, of the same kind, the text up to and including the last '/', with trailing '/'s stripped unless it is all '/'s (empty when there is no '/')."
    source := "Lib/posixpath.py:177-185", status := .proven
    prop := ``Path.PxDirnameSpec, thm := some ``Path.pxDirnameSpec_proven
    notes := pxScope ++ " PathModel.lean dirnameP (mirrors the 3.15.2 body with _get_sep); PathPxSplit.lean PxHeadShape. Difftest path.pdirname 61/61 (seed 1). Wrong functions rejected on 3.15.2: 'if head:' (dirname('//') ''), head[:-1] for rstrip, rfind without + 1." },
  { id := "textlibs-path-px-split", pyFile := "Lib/posixpath.py"
    pyFns := ["split"]
    statement := "posixpath.split(p) for a str, a bytes or an object of any type, whose __fspath__ may do anything: the error of os.fspath (what __fspath__ raises, or its TypeError with the class names cut to 200 bytes), else two values of the kind, str or bytes, of what it gives: the text after the last '/' as tail, and as head the text up to and including that '/', with trailing '/'s stripped unless it is all '/'s. __fspath__ is called once. A str or bytes is taken to behave as its text: instances of subclasses that override something the body uses (rfind, slicing, len, !=, rstrip) are outside the statement."
    source := "Lib/posixpath.py:101-110; docs: os.path.split", status := .proven
    prop := ``Path.PxSplitAny, thm := some ``Path.pxSplitAny_proven
    notes := "PathPxExt.lean splitJ: fspathJ of PathPxJoin.lean, then the body of PathModel.lean splitP; PxHeadShape and PxTailShape as for dirname and basename. Path.split_unique: only this function satisfies the statement. Refuted there: the head keeps its trailing slashes, a head of slashes stripped to nothing, one slash taken off, str parts for bytes, an exception of __fspath__ turned into TypeError, __fspath__ called twice. Difftest textlibs_pathobj_diff.py." },
  { id := "textlibs-path-px-splitext", pyFile := "Lib/posixpath.py"
    pyFns := ["splitext"]
    statement := "posixpath.splitext(p) for a str, a bytes or an object of any type, whose __fspath__ may do anything: the error of os.fspath, else (root, ext) of the kind, str or bytes, of what it gives, with root + ext the whole path: ext is the last component (what follows the last '/') from its last '.' on, if something other than a dot comes before that in the component, and empty otherwise, so leading dots do not count. __fspath__ is called once. A str or bytes is taken to behave as its text: instances of subclasses that override something the body uses (rfind, slicing) are outside the statement."
    source := "Lib/posixpath.py:118-126, Lib/genericpath.py:167-188; docs: os.path.splitext", status := .proven
    prop := ``Path.PxSplitextAny, thm := some ``Path.pxSplitextAny_proven
    notes := "PathPxExt.lean splitextJ: fspathJ of PathPxJoin.lean, then the body of PathModel.lean splitextP and splitextL (genericpath._splitext). Path.splitext_unique: only this function satisfies the statement. Refuted there: always (p, ''), leading dots counted, the first dot of the name, '.' as separator, the ntpath separators, an exception of __fspath__ turned into TypeError, __fspath__ called twice. Difftest textlibs_pathobj_diff.py." },
  { id := "textlibs-path-px-join", pyFile := "Lib/posixpath.py"
    pyFns := ["join"]
    statement := "posixpath.join(a, *p), for every argument list of str, bytes and objects of any type. os.fspath reads a and then each of p in order, once, up to the first that fails or is of the other kind (str, bytes) than a, and none after it. An error of os.fspath(a) is the result. If all are of one kind, so is the result: from the left, an absolute part, or any part after an empty path, replaces the path, and otherwise it follows it, after a '/' unless the path ends in one. An exception of a part that is not a TypeError, AttributeError or BytesWarning is passed on. For one of these three, or the TypeError of a part of the other kind, the arguments as they were given (the first after os.fspath) are looked at in order, those never read too: isinstance(s, str), then, if that is false, isinstance(s, bytes), then the class name, each of which a __class__ property can answer or make raise. The first that is neither gives TypeError(\"join() argument must be str, bytes, or os.PathLike object, not 'T'\"), T being that name, for an os.PathLike too; if there are both str and bytes, TypeError(\"Can't mix strings and bytes in path components\"); if all are of one kind (as with Mock(spec=str)), the first exception is raised after all. An absolute part discards all before it, and an empty last part gives a path ending in '/', if not empty. A str or bytes is taken to behave as its text: instances of subclasses that override something the body uses (__bool__, __len__, startswith, endswith, +, __class__) are outside the statement."
    source := "Lib/posixpath.py:73-93, Lib/genericpath.py:190-201; docs: os.path.join", status := .proven
    prop := ``Path.PxJoinAny, thm := some ``Path.pxJoinAny_proven
    notes := "PathPxJoin.lean joinJ: __fspath__ and what _check_arg_types asks are arbitrary functions of the state that may raise. The bare raise (:92) is reached when isinstance finds arguments of one kind only. Path.join_unique: only this function satisfies the statement. Refuted there: only two parts joined, an absolute part appended, a '/' after an empty path, all arguments read, the exception of the loop raised unchecked, every exception leading to the check, the mix reported before a wrong type, isinstance taken for the type. That T can name an os.PathLike is the defect of bugs/textlibs-path-join-pathlike-error.yaml. joinP (PathModel.lean) stays the stateless model that glob, shlex and zoneinfo use. Difftest textlibs_pathobj_diff.py." },
  { id := "textlibs-path-px-expanduser", pyFile := "Lib/posixpath.py"
    pyFns := ["expanduser"]
    statement := "posixpath.expanduser(path): the error of os.fspath; the path unless it starts with ~; for ~ alone (up to the first /) $HOME, else the current uid's pw_dir, else the path unchanged; for ~user, user (fsdecoded for bytes) passed to pwd.getpwnam, whose UnicodeEncodeError and ValueError('embedded null byte') are raised, the path unchanged when there is no such user; the home (fsencoded for bytes) stripped of trailing '/', then the rest, or '/' when that is empty."
    source := "Lib/posixpath.py:230-281", status := .proven
    prop := ``Path.PxExpanduserSpec, thm := some ``Path.pxExpanduserSpec_proven
    notes := pxScope ++ " PathPxModel.lean expanduserPx/getpwnam (Modules/pwdmodule.c:226-301); PathPxUser.lean. Run on 3.15.2: expanduser('~a\\x00b/x') raises ValueError('embedded null byte') and expanduser('~\\ud800/x') UnicodeEncodeError, both stated as exact behaviour (not filed: the docstring's 'do nothing' is about unknown users). Difftest path.pexpanduser 59/59 (seed 1). Wrong functions rejected on 3.15.2: 'if i == 0' (~/x unchanged), no rstrip(sep) ('/home/u//x'), no 'or sep' (HOME='/' gives ''), HOME ignored." },
  { id := "textlibs-path-px-expandvars", pyFile := "Lib/posixpath.py"
    pyFns := ["expandvars"]
    statement := "posixpath.expandvars(path): the error of os.fspath; the path itself when it has no $; else the re.ASCII scan of \\$(\\w+|\\{[^}]*\\}?) from the left, $name and ${name} replaced by os.environb[name] (bytes) or os.environ[name] (str, whose encoding error is raised), left as written when unset, an unterminated ${... copied, a lone $ copied."
    source := "Lib/posixpath.py:292-334", status := .proven
    prop := ``Path.PxExpandvarsSpec, thm := some ``Path.pxExpandvarsSpec_proven
    notes := pxScope ++ " PathPxModel.lean expandvarsPx/varScanP (the nested repl, :318-332, included); PathPxUser.lean PxVarScanSpec clause by clause. Difftest path.pexpandvars 49/49 (seed 1). Wrong functions rejected on 3.15.2: no endswith(end) check ('${FOOx' gives 'bar'), KeyError returning name, path[:0] when there is no $." },
  { id := "textlibs-path-px-abspath", pyFile := "Lib/posixpath.py"
    pyFns := ["abspath"]
    statement := "posixpath.abspath(path): the error of os.fspath; for a path not starting with '/', the error of os.getcwdb()/os.getcwd() or the path joined to it; then normpath (posix._path_normpath: bytes via fsdecode/fsencode)."
    source := "Lib/posixpath.py:374-383", status := .proven
    prop := ``Path.PxAbspathSpec, thm := some ``Path.pxAbspathSpec_proven
    notes := pxScope ++ " PathPxModel.lean abspathPx/normpathPx (Modules/posixmodule.c path_t make_wide nonstrict); PathPxRel.lean (join via joinLaw_proven). Difftest path.pabspath 50/50 (seed 1). Wrong functions rejected on 3.15.2: no normpath, getcwd() for bytes (TypeError), join('/', path)." },
  { id := "textlibs-path-px-relpath", pyFile := "Lib/posixpath.py"
    pyFns := ["relpath"]
    statement := "posixpath.relpath(path, start=None): the error of os.fspath(path); ValueError('no path specified') for an empty path; then start ('.' of path's kind) through os.fspath; the abspaths stripped of leading '/' and split at '/', the common prefix length i (genericpath._commonprefix of the two lists, lexicographic), then '..' for each start part past i and the path parts past i, joined with '/', or '.'; a TypeError/AttributeError inside goes through _check_arg_types('relpath', ...) and is re-raised."
    source := "Lib/posixpath.py:518-553", status := .proven
    prop := ``Path.PxRelpathSpec, thm := some ``Path.pxRelpathSpec_proven
    notes := pxScope ++ " PathPxModel.lean relpathPx/relBodyP/commonprefix2 (mirrors the 3.15.2 body); PathPxRel.lean commonprefix2_len (the min/max cut is the longest common prefix). Difftest path.prelpath 56/56 (seed 1). Wrong functions rejected on 3.15.2: i = 0, no '..' parts, '' for curdir, no empty-path check." },
  { id := "textlibs-path-px-commonpath", pyFile := "Lib/posixpath.py"
    pyFns := ["commonpath"]
    statement := "posixpath.commonpath(paths): os.fspath of each in order (first error raised); ValueError for none; the split at '/', ValueError(\"Can't mix absolute and relative paths\") when some but not all start with '/'; the components without '' and '.', the common prefix of the least and greatest lists; '/' (if absolute) and the components joined with '/'; TypeError/AttributeError through _check_arg_types('commonpath', ...) and re-raised."
    source := "Lib/posixpath.py:561-597", status := .proven
    prop := ``Path.PxCommonpathSpec, thm := some ``Path.pxCommonpathSpec_proven
    notes := pxScope ++ " PathPxModel.lean commonpathPx/commonBodyP; PathPxRel.lean. Difftest path.pcommonpath 58/58 (seed 1). Wrong functions rejected on 3.15.2: c == s2[i], s1 = split_paths[0], always the '/' prefix, '' for no paths." },
  { id := "textlibs-path-px-realpath", pyFile := "Lib/posixpath.py"
    pyFns := ["realpath"]
    statement := "posixpath.realpath(filename, *, strict) over any file system: the error of os.fspath, of bool(strict), of getcwd; the dispatch of ALLOW_MISSING/ALL_BUT_LAST/true/false to the ignored errors; the loop from the parts of the path stripped of trailing '/' with path '/' or the working directory, each pass in primitive terms (None markers, '' and '.', '..' with rindex, newpath, lstat, ENOTDIR in strict mode before the last part or with a trailing '/', the seen dict and ELOOP, readlink and the pushed target parts, the except clause with the ALL_BUT_LAST re-raise); plus three small file systems (a self-loop, missing parts under ALL_BUT_LAST/ALLOW_MISSING/strict, a trailing / after a file)."
    source := "Lib/posixpath.py:389-513", status := .proven
    prop := ``Path.PxRealpathFull, thm := some ``Path.pxRealpathFull_proven
    notes := pxScope ++ " Scope: maxlinks is None in 3.15.2, so :468-475 are dead; os.lstat/os.readlink on an abstract file system (any answers per path, including errors), seen keyed by path; the loop has fuel (PxOs.fuel, modelFuel never a Python outcome; PxRpLoopRun proves more fuel never changes a result). PathPxModel.lean rpBody/rpTry/rpLoop (one pass per rpBody, mirrors the 3.15.2 body, including the trailing_sep ENOTDIR check of :462-465 and the ALL_BUT_LAST re-raise of :490-491, and bytes.rindex's 'subsection not found'); PathPxReal.lean. Difftest path.prealpath 134/134 (seed 1), over random symlink trees with loops, absolute and relative targets, missing parts and errno tables. Wrong functions rejected on 3.15.2 on a temp tree with symlinks: OSError ignored under ALLOW_MISSING (ELOOP lost), ALL_BUT_LAST re-raising at the last part, no seen[newpath] = None (hangs), no 'or sep' after '..', no trailing_sep in the ENOTDIR test, no reset to '/' for an absolute target." },
  { id := "textlibs-path-px-ismount", pyFile := "Lib/posixpath.py"
    pyFns := ["ismount"]
    statement := "posixpath.ismount(path): os.lstat(path) through path_converter, whose OSError or ValueError gives False and any other error is raised; a symlink is not a mount point; else the lstat of path joined with '..' (or, on its OSError, of realpath of it, whose error is raised, with an OSError there giving False); the result is st_dev differing or st_ino equal."
    source := "Lib/posixpath.py:191-218", status := .proven
    prop := ``Path.PxIsmountSpec, thm := some ``Path.pxIsmountSpec_proven
    notes := pxScope ++ " PathPxModel.lean ismountPx (stat.S_ISLNK as the S_IFMT bits); PathPxReal.lean, with realpath as the reviewed callee (PxRealpathSpec). Difftest path.pismount 62/62 (seed 1). Wrong functions rejected on 3.15.2: except OSError only (ismount('a\\x00b') raises), no symlink test (a link to /proc/self is then a mount point), no st_ino test (ismount('/') False)." }
]

def plistReaderEntries : List Entry := [
  { id := "textlibs-plist-load", pyFile := "Lib/plistlib.py"
    pyFns := ["load"]
    statement := "load(fp, fmt=fmt, dict_type=d, aware_datetime=aware) on any file object fp with read and seek (each able to raise, each a call with the frames left in load): fmt=None calls fp.read(32) first and then fp.seek(0) on the state the read left (their exceptions propagate), then picks the XML parser when _is_fmt_xml(header) holds, else the binary one when _is_fmt_binary(header) holds, else raises InvalidFileException('Invalid file'); FMT_XML and FMT_BINARY call no file method before the parser; any other hashable fmt is KeyError(fmt), an unhashable one the frozendict's TypeError(\"cannot use '<type>' as a frozendict key (<hash error>)\") or its hash's other exception, both before any file call; the chosen parser's parse(fp) is called with the frames left in load, the dict_type and aware_datetime the parser stored (d and aware), and the file in the state seek(0) left (fmt=None) or as given (RecursionError when fewer than two frames reach a parser or detector). On a BytesIO at position 0 with the modelled binary parser for dict_type=dict this is loadR, the load of the round-trip and totality theorems."
    source := "Lib/plistlib.py:894-913; Objects/dictobject.c:2442-2460", status := .proven
    prop := ``Plist.LoadFull, thm := some ``Plist.loadFull_proven
    notes := "PlistFileIO.lean: loadF over an RFile (read/seek with frames, fallible), the parsers a parameter (parse(fp) of _PlistParser/_BinaryPlistParser, modelled on a BytesIO in PlistModel.lean and PlistXmlRead.lean). Scope limits: read returns bytes; the loadR equation is for dict_type=dict (parseR), the binary parser with any dict_type being parseG (PlistDictType.lean, entry textlibs-plist-bp-init); an fmt equal to a format by its own __eq__/__hash__ is not represented. Difftest plist.load (difftest/textlibs_diff.py PllFile: logged read/seek over a buffer at a random start position, a read or seek raising OSError at a chosen call, both parsers' parse patched to log the file position, the parser's aware field and the name of its stored dict_type, load given dict_type=dict, OrderedDict, list or a function; random frame limits): 4251/4251, 4257/4257, 4227/4227 on seeds 11-13 (17000 cases each, PLIST_KINDS=io), and the whole plist area 17000/17000 on seed 21 (before dict_type was passed through: 4272/4272, 4277/4277, 4305/4305, and seeds 21-23). The difftest warms the ascii/utf-8/utf-16 codecs first: the first lookup of a codec runs Python code, which raised RecursionError once under a 3-frame limit (seed 13). Wrong functions rejected on 3.15.2 (mutated plistlib.py copies in a subprocess; a logged BytesIO and a pipe-like file whose seek raises): no fp.seek(0) (the XML document then fails and the pipe no longer raises UnsupportedOperation), the header read from position 0 (seek(0) before read(32): the call log differs), the header sniffed when fmt is given too (the call log differs), ValueError for InvalidFileException. Also (entry textlibs-plist-bp-init) self._dict_type = dict regardless of the argument (load 1385/1520). Earlier ones: 'if not fmt' for 'is None', _FORMATS.get(fmt, FMT_BINARY)." }
,
  { id := "textlibs-plist-dump", pyFile := "Lib/plistlib.py"
    pyFns := ["dump"]
    statement := "dump(value, fp, fmt=fmt, ...) on any file object fp with write and tell (each able to raise, each a call with its frames): None and any other hashable non-format raise ValueError('Unsupported format: %r' % (fmt,)), an unhashable fmt the frozendict's TypeError (or its hash's other exception), all before any file call; FMT_XML: fp receives exactly the fp.write calls of _PlistWriter(fp, ...) (the PLISTHEADER) and of its write(value), in order, the first that raises ending dump with its exception; FMT_BINARY: _BinaryPlistWriter(fp, sort_keys, skipkeys, aware_datetime) and its write(value) with the same flags: _flatten (before any file call), fp.write(b'bplist00'), _write_object for each object in order (fp.tell() then its writes), _getrefnum(value), fp.tell() = t, fp.write of the offsets (each in _count_to_size(t) big-endian bytes; struct.error \"'B'/'H'/'L'/'Q' format requires 0 <= number <= ...\" when one does not fit), fp.write of the 32-byte trailer (six zero bytes, the offset size, the ref size, then the object count, the top object and t as 8 bytes each; the 'Q' struct.error when one does not fit); every call's exception propagates."
    source := "Lib/plistlib.py:929-939, :343-358, :668-711; Objects/dictobject.c:2442-2460", status := .proven
    prop := ``Plist.DumpFull, thm := some ``Plist.dumpFull_proven
    notes := "PlistFileIO.lean: dumpF over a WFile (PlistBinFile.lean), the XML writer as the event list of PlistXmlWrite.lean replayed on the file, the binary writer binaryWriteF/writeAllF/writeObjectF with tell's values as the offsets. Scope limits: tell returns a non-negative int; write does not change the value being written; an fmt equal to a format by its own __eq__/__hash__ is not represented. Difftest plist.dump and plist.bw (PlbFile: a Python write recording each call and raising ValueError at a chosen call, and a tell returning a base in 0..2**64 plus the length written and raising OSError at a chosen call; random frame limits; TZ=UTC): dump 5098/5098, 5045/5045, 5077/5077 and bw 5061/5061, 5182/5182, 5107/5107 on seeds 11-13, the whole plist area 17000/17000 on seeds 21-23. Wrong functions rejected on 3.15.2 (mutated plistlib.py copies in a subprocess, a recording file at base 0 and 100): writing into its own BytesIO then one fp.write (the call count differs, and at base 100 the offsets), an unknown fmt falling back to XML, sort_keys and skipkeys swapped. Earlier ones: '%s' for '%r', `fmt not in (FMT_XML, FMT_BINARY)`." }
,
  { id := "textlibs-plist-xr-init", pyFile := "Lib/plistlib.py"
    pyFns := ["_PlistParser.__init__"]
    statement := "__init__(dict_type, aware_datetime) leaves stack = [], current_key = None, root = None and the two arguments (one frame); so a fresh parser fed no events returns None and its first value becomes the root."
    source := "Lib/plistlib.py:194-199", status := .proven
    prop := ``Plist.XInitSpec, thm := some ``Plist.xInitSpec_proven
    notes := "Model PlistXmlRead.lean (expat as its event stream and ending, dict_type() as a parameter of the instance, int()/float() as parameters; scope limit: dict_type's call pushes no frame and a dict subclass does not override __setitem__); difftest plist.xr records expat's events for random, malformed and entity-declaring documents and compares _PlistParser(dt, aware).parse under a frame limit (dict, OrderedDict, list, object, a raising partial). Wrong functions rejected on 3.15.2 (mutated plistlib.py under the plist.xr difftest): current_key = '' (the first value then indexes an empty stack), root = '' (an empty document returns ''), aware_datetime dropped." }
,
  { id := "textlibs-plist-xr-parse", pyFile := "Lib/plistlib.py"
    pyFns := ["_PlistParser.parse"]
    statement := "parse(fileobj) sends each event expat delivers, in order, to the handler set for it (start, end, character data, entity declaration), with the frames left in parse; the first exception is raised; otherwise ParseFile's own ExpatError if any; otherwise self.root."
    source := "Lib/plistlib.py:201-208", status := .proven
    prop := ``Plist.XParseSpec, thm := some ``Plist.xParseSpec_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated plistlib.py under the plist.xr difftest): no EntityDeclHandler, Parse(data, False) for ParseFile (no final-chunk errors), {} returned for a None root." }
,
  { id := "textlibs-plist-xr-entity-decl", pyFile := "Lib/plistlib.py"
    pyFns := ["_PlistParser.handle_entity_decl"]
    statement := "handle_entity_decl(...) raises InvalidFileException('XML entity declarations are not supported in plist files') for every declaration (RecursionError with fewer than two frames: the exception's __init__ is a Python frame)."
    source := "Lib/plistlib.py:210-214, :468-469", status := .proven
    prop := ``Plist.XEntityDeclSpec, thm := some ``Plist.xEntityDeclSpec_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated plistlib.py under the plist.xr difftest): returning (declaration accepted), ValueError for InvalidFileException, a changed message." }
,
  { id := "textlibs-plist-xr-begin-element", pyFile := "Lib/plistlib.py"
    pyFns := ["_PlistParser.handle_begin_element"]
    statement := "handle_begin_element(element, attrs) sets self.data = [] and then calls begin_dict for 'dict', begin_array for 'array' and nothing else for any other name."
    source := "Lib/plistlib.py:216-220", status := .proven
    prop := ``Plist.XBeginElementSpec, thm := some ``Plist.xBeginElementSpec_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated plistlib.py under the plist.xr difftest): data not reset (text accumulates across elements), begin_array skipped, data reset to [' ']." }
,
  { id := "textlibs-plist-xr-end-element", pyFile := "Lib/plistlib.py"
    pyFns := ["_PlistParser.handle_end_element"]
    statement := "handle_end_element(element) calls end_<element> for exactly dict, key, array, true, false, integer, real, string, data, date, and nothing for any other name."
    source := "Lib/plistlib.py:222-225", status := .proven
    prop := ``Plist.XEndElementSpec, thm := some ``Plist.xEndElementSpec_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated plistlib.py under the plist.xr difftest): 'real' sent to end_integer, end_true skipped, unknown elements sent to end_true." }
,
  { id := "textlibs-plist-xr-data", pyFile := "Lib/plistlib.py"
    pyFns := ["_PlistParser.handle_data"]
    statement := "handle_data(data) appends the text to self.data (AttributeError before the first start tag made it)."
    source := "Lib/plistlib.py:227-228", status := .proven
    prop := ``Plist.XDataSpec, thm := some ``Plist.xDataSpec_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated plistlib.py under the plist.xr difftest): data.strip() appended, only the last chunk kept, chunks prepended." }
,
  { id := "textlibs-plist-xr-add-object", pyFile := "Lib/plistlib.py"
    pyFns := ["_PlistParser.add_object"]
    statement := "add_object(value): with current_key not None (the empty key included) the top of the stack (IndexError when empty) must be a dict, else ValueError('unexpected element at line N'), and gets d[key] = value (an equal key keeps its place), current_key reset to None; with no key, an empty stack makes the value the root (replacing an earlier one), else the top must be a list, which gets it appended, else the same ValueError."
    source := "Lib/plistlib.py:230-244", status := .proven
    prop := ``Plist.XAddObjectSpec, thm := some ``Plist.xAddObjectSpec_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated plistlib.py under the plist.xr difftest): truthiness for 'is not None', current_key not reset, a second root refused, the line number off by one." }
,
  { id := "textlibs-plist-xr-get-data", pyFile := "Lib/plistlib.py"
    pyFns := ["_PlistParser.get_data"]
    statement := "get_data() returns ''.join(self.data) and resets self.data to [] (AttributeError when absent)."
    source := "Lib/plistlib.py:246-249", status := .proven
    prop := ``Plist.XGetDataSpec, thm := some ``Plist.xGetDataSpec_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated plistlib.py under the plist.xr difftest): ' '.join, the result stripped, the chunks reversed." }
,
  { id := "textlibs-plist-xr-begin-dict", pyFile := "Lib/plistlib.py"
    pyFns := ["_PlistParser.begin_dict"]
    statement := "begin_dict(attrs) calls self._dict_type() (its exception first), puts the new object at the next address, add_object of it (its exception), then pushes it."
    source := "Lib/plistlib.py:253-256", status := .proven
    prop := ``Plist.XBeginDictSpec, thm := some ``Plist.xBeginDictSpec_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated plistlib.py under the plist.xr difftest): pushed before add_object, {} for dict_type(), not pushed." }
,
  { id := "textlibs-plist-xr-end-dict", pyFile := "Lib/plistlib.py"
    pyFns := ["_PlistParser.end_dict"]
    statement := "end_dict(): a current_key that is a non-empty str raises ValueError(\"missing value for key '<key>' at line N\"); None or the empty key passes, and stack.pop() drops the top (IndexError when empty) without checking it is a dict."
    source := "Lib/plistlib.py:258-262", status := .proven
    prop := ``Plist.XEndDictSpec, thm := some ``Plist.xEndDictSpec_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated plistlib.py under the plist.xr difftest): 'is not None' for truthiness (the empty key refused), no pop, the key without quotes." }
,
  { id := "textlibs-plist-xr-end-key", pyFile := "Lib/plistlib.py"
    pyFns := ["_PlistParser.end_key"]
    statement := "end_key(): a truthy current_key raises ValueError('unexpected key at line N'); otherwise stack[-1] (IndexError on an empty stack) must be a dict, else the same ValueError; then current_key = ''.join(self.data) and self.data = []."
    source := "Lib/plistlib.py:264-268, :246-249", status := .proven
    prop := ``Plist.XEndKeySpec, thm := some ``Plist.xEndKeySpec_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated plistlib.py under the plist.xr difftest): the current_key test dropped, an empty-stack check added (gh-152960's ValueError), the key stripped." }
,
  { id := "textlibs-plist-xr-begin-array", pyFile := "Lib/plistlib.py"
    pyFns := ["_PlistParser.begin_array"]
    statement := "begin_array(attrs) puts a new empty list at the next address, add_object of it (its exception), then pushes it."
    source := "Lib/plistlib.py:270-273", status := .proven
    prop := ``Plist.XBeginArraySpec, thm := some ``Plist.xBeginArraySpec_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated plistlib.py under the plist.xr difftest): pushed before add_object, not pushed, dict_type() for the list." }
,
  { id := "textlibs-plist-xr-end-array", pyFile := "Lib/plistlib.py"
    pyFns := ["_PlistParser.end_array"]
    statement := "end_array() is stack.pop() (IndexError when empty), with no check of the top."
    source := "Lib/plistlib.py:275-276", status := .proven
    prop := ``Plist.XEndArraySpec, thm := some ``Plist.xEndArraySpec_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated plistlib.py under the plist.xr difftest): pop(0), clearing the stack, no pop." }
,
  { id := "textlibs-plist-xr-end-bool", pyFile := "Lib/plistlib.py"
    pyFns := ["_PlistParser.end_true", "_PlistParser.end_false"]
    statement := "end_true() is add_object(True) and end_false() add_object(False), whatever text the element held."
    source := "Lib/plistlib.py:278-279", status := .proven
    prop := ``Plist.XEndBoolSpec, thm := some ``Plist.xEndBoolSpec_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated plistlib.py under the plist.xr difftest): end_true: 1 for True, not get_data(), False; end_false: 0, bool(get_data()), None." }
,
  { id := "textlibs-plist-xr-end-integer", pyFile := "Lib/plistlib.py"
    pyFns := ["_PlistParser.end_integer"]
    statement := "end_integer() takes the text (''.join(self.data), data reset) and passes exactly it to int(raw, 16) when it starts with '0x' or '0X', else to int(raw); int's exception, or add_object of the int."
    source := "Lib/plistlib.py:284-289, :246-249", status := .proven
    prop := ``Plist.XEndIntegerSpec, thm := some ``Plist.xEndIntegerSpec_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated plistlib.py under the plist.xr difftest): only '0x' tested, int(raw, 0) for the hex branch, int(raw, 0) for the decimal one." }
,
  { id := "textlibs-plist-xr-end-real", pyFile := "Lib/plistlib.py"
    pyFns := ["_PlistParser.end_real"]
    statement := "end_real() passes exactly the text to float(); its exception, or add_object of the float."
    source := "Lib/plistlib.py:291-292, :246-249", status := .proven
    prop := ``Plist.XEndRealSpec, thm := some ``Plist.xEndRealSpec_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated plistlib.py under the plist.xr difftest): '' read as '0', 'nan' replaced, the float truncated to an int." }
,
  { id := "textlibs-plist-xr-end-string", pyFile := "Lib/plistlib.py"
    pyFns := ["_PlistParser.end_string"]
    statement := "end_string() is add_object of the text itself."
    source := "Lib/plistlib.py:294-295, :246-249", status := .proven
    prop := ``Plist.XEndStringSpec, thm := some ``Plist.xEndStringSpec_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated plistlib.py under the plist.xr difftest): the text stripped, encoded to bytes, '' read as None." }
,
  { id := "textlibs-plist-xr-end-data", pyFile := "Lib/plistlib.py"
    pyFns := ["_PlistParser.end_data"]
    statement := "end_data() is add_object(_decode_base64(text)): the text UTF-8 encoded (its UnicodeEncodeError), then binascii.a2b_base64 with every option at its default (its binascii.Error); _decode_base64 is one frame."
    source := "Lib/plistlib.py:297-298, :127-132", status := .proven
    prop := ``Plist.XEndDataSpec, thm := some ``Plist.xEndDataSpec_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated plistlib.py under the plist.xr difftest): strict_mode=True, the text's bytes unchanged, '=' removed first." }
,
  { id := "textlibs-plist-xr-end-date", pyFile := "Lib/plistlib.py"
    pyFns := ["_PlistParser.end_date"]
    statement := "end_date() is add_object(_date_from_string(text, aware_datetime=self._aware_datetime)) (one frame; its exception)."
    source := "Lib/plistlib.py:300-302, :140-151", status := .proven
    prop := ``Plist.XEndDateSpec, thm := some ``Plist.xEndDateSpec_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated plistlib.py under the plist.xr difftest): aware_datetime=False, its negation, the text cut to 10 characters." }
,
  { id := "textlibs-plist-xr-empty-key", pyFile := "Lib/plistlib.py"
    pyFns := ["_PlistParser.end_dict", "_PlistParser.end_key", "_PlistParser.add_object"]
    statement := "A dict whose last key has no value is refused whatever the key's text: parsing <plist><dict><key>K</key></dict></plist> raises for every K."
    source := "Lib/plistlib.py:259-261 (end_dict refuses a key without a value), :231 vs :259, :265", status := .refuted
    prop := ``Plist.XmlMissingValueRefused, thm := some ``Plist.xmlMissingValueRefused_refuted
    bug := some "textlibs-plist-xml-empty-key"
    notes := "With K = 'b' CPython raises ValueError(\"missing value for key 'b' at line 1\"); with the empty key the model returns {} (xmlEmptyKey_accepted), as 3.15.2 and main do. The leftover current_key = '' then misplaces the next value: <dict><key>a</key><dict><key></key></dict><string>v</string></dict> loads as {'a': {}, '': 'v'} (measured; the bug's reproducer). end_dict and end_key test the truthiness of current_key, add_object tests is not None." }
]

/-- The rest of `urllib.parse`: whole-body entries for `_coerce_args`, `_encode_result`, `port`,
`geturl`, `urljoin`, `parse_qsl`, `parse_qs`, `unquote_plus`, the 3.15 result methods,
`_Quoter.__repr__`, `_to_bytes` and `unwrap`. -/
def urllibFinishEntries : List Entry := [
  { id := "textlibs-urllib-coerce-whole", pyFile := "Lib/urllib/parse.py"
    pyFns := ["_coerce_args", "_decode_args", "_noop"]
    statement := "_coerce_args for every argument list (None, str, bytes, bytearray): a true str next to a true non-str raises TypeError('Cannot mix str and non-str arguments') before any decoding; otherwise the kind is that of the first true argument, or with none true of the first non-None one (so urlsplit(b'') gives a bytes result, urlunsplit((b'', '', '', '', '')) is b'' and urlunsplit(('', b'', '', '', '')) is ''); a str kind (or all None) returns the arguments with _noop; a bytes kind decodes each true one as ASCII (UnicodeDecodeError on a byte from 128), turns other non-None ones into '' and keeps None, with _encode_result."
    source := "Lib/urllib/parse.py:113-141; docs ('Attempting to mix str data with bytes or bytearray in a single function call will raise TypeError, while attempting to pass in non-ASCII byte values will trigger UnicodeDecodeError')", status := .proven
    prop := ``Url.CoerceWhole, thm := some ``Url.coerceWhole_proven
    notes := "Kills the review's wrong functions: no mixing check, and the second loop (:134-138) skipped (urlsplit(b'') read as str). Mutated parse.py copies rejected on 3.15.2: the mixing check removed, the second loop always choosing str, decoding as latin-1." },
  { id := "textlibs-urllib-encode-result", pyFile := "Lib/urllib/parse.py"
    pyFns := ["_encode_result", "urlunsplit", "urlunparse", "_ResultMixinStr.encode"]
    statement := "Every use of _encode_result: urlsplit/urlparse of ASCII bytes give the str result with each field encoded (BytesTwin, ParseBytesTwin), and urlunsplit/urlunparse of None and ASCII bytes/bytearray components, for every keep_empty and _keep_empty, give the bytes of what the decoded str components give and the same errors, a byte from 128 raising UnicodeDecodeError (UnsplitBytesTwin); urlunsplit((b'http', b'h', b'/p', b'', b'')) is b'http://h/p', with keep_empty=True b'http://h/p?#', and urlunparse((b'http', b'h', b'/p', b'x', None, bytearray(b'f'))) is b'http://h/p;x#f'."
    source := "the bytes path against the str path; docs 'Parsing ASCII Encoded Bytes' ('the return value will also always be bytes')", status := .proven
    prop := ``Url.EncodeResultWhole, thm := some ``Url.encodeResultWhole_proven
    notes := "Kills the review's wrong function (urlunsplit/urlunparse returning the str unencoded, :654/:681). Mutated parse.py copies rejected on 3.15.2: returning obj, encoding only non-str objects, encoding only str objects." },
  { id := "textlibs-urllib-port-whole", pyFile := "Lib/urllib/parse.py"
    pyFns := ["_NetlocResultMixinBase.port", "_NetlocResultMixinStr._hostinfo", "_NetlocResultMixinBytes._hostinfo"]
    statement := "port for every str or bytes result and every netloc: None without port text (no ':' after the host or ']', or an empty one); a port of ASCII digits 0-9 is int(port) (with int's 4300-digit ValueError) and then must be in 0-65535, else ValueError('Port out of range 0-65535'); any other port text raises ValueError('Port could not be cast to integer value as ...'); so '//h:abc' and '//h:\\u0661' raise the cast error, '//h:' has None, '//h:0' is 0, '//u:1@h:080' is 80, '//[::1]:65536' raises the range error, b'//h:65535' is 65535."
    source := "Lib/urllib/parse.py:197-207; docs of urlsplit ('Reading the port attribute will raise a ValueError if an invalid port is specified in the URL')", status := .proven
    prop := ``Url.PortWhole, thm := some ``Url.portWhole_proven
    notes := "The port text is (hostinfoS netloc).2, pinned by NetlocAttrSpec; bytes results through NetlocTwin. Kills the review's wrong function (None for a non-digit port). Mutated parse.py copies rejected on 3.15.2: returning None instead of the cast error, dropping isascii(), a 65536 bound." },
  { id := "textlibs-urllib-geturl-whole", pyFile := "Lib/urllib/parse.py"
    pyFns := ["_SplitResultBase.geturl", "_ParseResultBase.geturl"]
    statement := "geturl() of every SplitResult/ParseResult (str fields, None allowed) and every _keep_empty (unset, False, True) is urlunsplit/urlunparse(self) with keep_empty unspecified: _keep_empty true joins every non-None component, otherwise false components are dropped first (an empty netloc kept only for a uses_netloc scheme with an empty or '/' path); params are ';'-appended when not None after that; a None path raises TypeError, or reads 'None' when params are appended; ASCII Bytes results give the bytes of the str result, a byte from 128 raises UnicodeDecodeError. Runs: urlsplit('http://h/p?').geturl() == 'http://h/p', with missing_as_none=True 'http://h/p?', SplitResult('http', '', 'p', None, None).geturl() == 'http:p', ParseResult(None, None, None, 'x', None, None).geturl() == 'None;x'."
    source := "docs of geturl ('empty components may be dropped'), urlunsplit and missing_as_none", status := .proven
    prop := ``Url.GeturlWhole, thm := some ``Url.geturlWhole_proven
    notes := "Composes UnsplitSpec (normalized vs keep_empty) and UnsplitBytesTwin. Kills the review's wrong function (geturl passing keep_empty=True, which raises on default results). Mutated parse.py copies rejected on 3.15.2: keep_empty=True, keep_empty=False, dropping the fragment (and for ParseResult, dropping params)." },
  { id := "textlibs-urllib-urljoin-whole", pyFile := "Lib/urllib/parse.py"
    pyFns := ["urljoin"]
    statement := "urljoin for every pair of arguments (None, str, bytes, bytearray), every allow_fragments and every NFKC/ipaddress oracle: for two non-empty strs the result's components in primitive terms per branch, and the path as base_parts (the base's last segment dropped unless empty) + path.split('/') with the empty interior segments filtered (not for an absolute path), the '..'/'.' stack, '' appended after a final '.'/'..', and '/' for an empty join; a false base gives url, then a false url gives base; a true str with a true non-str raises Cannot mix; non-ASCII bytes raise UnicodeDecodeError; two strs give joinPure (the url's scheme defaulting to the base's; a different scheme or one not in uses_relative gives url; a netloc with no scheme or a uses_netloc scheme rebuilds the url; an empty path takes the base's path, its query when the url has none, its fragment when the url has neither; otherwise the RFC 3986 dot-segment resolution) once the base's and then the url's netloc pass _urlsplit's checks; ASCII bytes give the bytes of the str result; no resolved path has a '.' or '..' segment; RFC 3986 5.4.1/5.4.2 examples resolve as the RFC says, 'http:g' as 'http://a/b/c/g'; 'g//h' against http://a/b/c/d gives http://a/b/c/g/h, '?y' against http://h/p?q#f gives http://h/p?y, '..' against http://a/b gives http://a/."
    source := "Lib/urllib/parse.py:697-766; docstring; RFC 3986 sections 5.2 and 5.4", status := .proven
    prop := ``Url.UrljoinFull, thm := some ``Url.urljoinFull_proven
    notes := "UrljoinFull adds UrljoinPrim: for two non-empty strs, each branch's components named in primitive terms (scheme defaulting to the base's; the url as given; the url's netloc/path/query/fragment; the base's netloc, path, query when the url has none and fragment only when it has neither), and the merged path as a declarative split on '/' (SlashSplit), the filter of the empty segments strictly between the first and last (List.filter), a stack spec for '..'/'.' (StackSpec, pop ignored on empty) and the trailing '' and '/' rules, over every split list and stack satisfying them (both shown to exist). Witnesses run on 3.15.2 (including urljoin('http://h/a/b#f', '#') == 'http://h/a/b#' and '//h/a/b' + '//g/x' == '//g/x'). Mutated parse.py copies rejected on 3.15.2 (subprocess, timeout): no filter of empty segments (the review's; 'g//h' gives .../g//h), the base fragment taken whenever the url has none (the review's; '?y' against http://h/p?q#f keeps #f), the filter over all segments ('g/' loses its slash), no `or '/'` ('..' against http://a/b gives http://a), the base's last segment kept, the filter on absolute paths too ('/g//h'); earlier: no pop for '..', the netloc branch only with a scheme, the base query taken always, no trailing '/' after a final '..'." },
  { id := "textlibs-urllib-parse-qsl-whole", pyFile := "Lib/urllib/parse.py"
    pyFns := ["parse_qsl"]
    statement := "parse_qsl for every query and every option, with warnings.warn a fallible effect: any object other than None/str/bytes/bytearray is, after the separator check, its buffer's bytes as a bytes query; a TypeError from memoryview (its own refusal naming tp_name, or __buffer__'s) gives bool(qs)'s error, the TypeError re-raised for a true qs, and for a false qs one warnings.warn('Accepting <__name__> objects with false value in urllib.parse.parse_qsl() is deprecated as of 3.14', DeprecationWarning, stacklevel=_stacklevel + 1) (default _stacklevel 1) then [] or the warning's error; other exceptions propagate. For None, str, bytes, bytearray: a separator that is not a non-empty str or bytes raises ValueError('Separator must be of type string or bytes.') first; None gives []; a str query takes str(separator, 'ascii') (UnicodeDecodeError even for an empty query) and unquote_plus(s, encoding, errors); a bytes-like one bytes(separator, 'ascii') (UnicodeEncodeError) and the %XX scan of the '+'-replaced bytes; then '' gives [], more than max_num_fields fields raise ValueError('Max number of fields exceeded'), and the result is fieldSem of each field of qs.split(separator) in order (an empty field skipped unless strict_parsing; no '=' under strict_parsing raises ValueError('bad query field: %r'); name before the first '=', value after it; a blank value dropped unless keep_blank_values; name then value unquoted), concatenated; with a one-character separator the fields are the list that joins back to qs with no separator in a field."
    source := "Lib/urllib/parse.py:902-981; Objects/memoryobject.c:821-823; docstring and docs of parse_qsl (changed in 3.14)", status := .proven
    prop := ``Url.ParseQslAll, thm := some ``Url.parseQslAll_proven
    notes := "ParseQslAll adds ParseQslObj (model parseQslX): any other qs, given by type __name__, tp_name, its buffer (bytes, the exception __buffer__ raises, or none) and a fallible bool(qs), with warnings.warn a fallible callback taking the category, message and stacklevel. Kills the review's wrong functions: the separator check, strict errors (including empty fields: 'a=1&&b=2' under strict_parsing raises bad query field: ''), max_num_fields, blank dropping and None input are each run. Mutated parse.py copies rejected on 3.15.2 (subprocess, timeout): no except branch (the review's; parse_qsl(0) raises TypeError), PendingDeprecationWarning (the review's wrong category), a shortened message (the review's), stacklevel=_stacklevel, [] for true objects too; earlier: empty fields skipped under strict, max_num_fields off by one, blanks always kept, bytearray separators accepted. Scope: exception classes by identity (a TypeError subclass from __buffer__ is out of scope)." },
  { id := "textlibs-urllib-parse-qs-whole", pyFile := "Lib/urllib/parse.py"
    pyFns := ["parse_qs"]
    statement := "parse_qs for every query object, option and warnings.warn effect is parse_qsl with _stacklevel=2 (so a false object's DeprecationWarning gets stacklevel=3, naming parse_qs's caller) (its errors included) grouped into a dict whose keys are the distinct names in first-seen order, each with all its values in order; parse_qs('a=1&b=2&a=3') == {'a': ['1', '3'], 'b': ['2']}."
    source := "Lib/urllib/parse.py:859-899; docs ('The dictionary keys are the unique query variable names and the values are lists of values for each name')", status := .proven
    prop := ``Url.ParseQsAll, thm := some ``Url.parseQsAll_proven
    notes := "ParseQsAll adds ParseQsObj: parse_qs over every qs object and every warnings.warn is parseQslX with _stacklevel=2 grouped, so a false non-buffer object warns with stacklevel 3 (pinned for every warn callback, and by a run whose warn succeeds only at stacklevel 3). Mutated parse.py copies rejected on 3.15.2: _stacklevel=1 (the review's), _stacklevel=3; earlier: keeping only the last value, prepending values, sorted keys." },
  { id := "textlibs-urllib-unquote-plus-whole", pyFile := "Lib/urllib/parse.py"
    pyFns := ["unquote_plus"]
    statement := "unquote_plus for every str and every encoding/errors (None meaning utf-8/replace) is unquote after '+' -> ' ': ASCII text without '%' comes back '+'-replaced, with '%' it is the decoding (encoding, errors) of the %XX scan; a non-ASCII character is kept and splits the work, the part before first; bytes raise TypeError, None AttributeError; '%ff+' raises UnicodeDecodeError with errors='strict', gives ' ' with 'ignore' and '\\ufffd ' by default, 'é+%41' gives 'é A', '%e9+' in latin-1 'é '."
    source := "Lib/urllib/parse.py:983-990; docstring ('Like unquote(), but also replace plus signs by spaces')", status := .proven
    prop := ``Url.UnquotePlusWhole, thm := some ``Url.unquotePlusWhole_proven
    notes := "Composes UnquoteSpec. Kills the review's wrong function (ignoring errors). Mutated parse.py copies rejected on 3.15.2: errors not passed, no '+' replacement, encoding not passed." },
  { id := "textlibs-urllib-replace", pyFile := "Lib/urllib/parse.py"
    pyFns := ["_ResultBase.__replace__", "_ResultBase._replace"]
    statement := "For every result with fields of any type (2, 5 or 6 fields), every _keep_empty (any object or unset) and every keyword dict: _replace(**kw) and __replace__(**kw) give a result of the same class whose field i is kw[name_i] when given and the old field otherwise, with _keep_empty copied (unset stays unset), when every keyword is a field name, and raise TypeError('Got unexpected field names: ...') otherwise; urlsplit('http://h/p?', missing_as_none=True)._replace(path='/q').geturl() == 'http://h/q?', copy.replace of a default result gives 'http://h/q'."
    source := "Lib/urllib/parse.py:286-300, Lib/collections/__init__.py:454-467,504; docs of namedtuple._replace and copy.replace", status := .proven
    prop := ``Url.ReplaceAll, thm := some ``Url.replaceAll_proven
    notes := "Mutated parse.py copies rejected on 3.15.2: _replace not copying _keep_empty, __replace__ setting it False, _replace dropping unknown keywords." },
  { id := "textlibs-urllib-getstate", pyFile := "Lib/urllib/parse.py"
    pyFns := ["_ResultBase.__getstate__"]
    statement := "__getstate__ for every _keep_empty (any object or unset) and every outcome of v == False: unset raises TypeError(\"'NoneType' object is not subscriptable\"); a comparison raising LookupError gives (None, {'_keep_empty': v}), any other exception propagates; true gives None; false gives (None, {'_keep_empty': v}); for bools False gives None, True (None, {'_keep_empty': True})."
    source := "Lib/urllib/parse.py:308-317; Objects/typeobject.c:7979-8101 (object.__getstate__)", status := .proven
    prop := ``Url.GetstateWhole, thm := some ``Url.getstateWhole_proven
    notes := "Mutated parse.py copies rejected on 3.15.2: an `if state is None` guard, never deleting the default, catching every exception. The unset case is the defect textlibs-urllib-getstate-unset." },
  { id := "textlibs-urllib-getstate-never-raises", pyFile := "Lib/urllib/parse.py"
    pyFns := ["_ResultBase.__getstate__"]
    statement := "Every result of the public classes can be pickled: __getstate__ never raises for a bool or unset _keep_empty."
    source := "pickle support of namedtuple instances; the method's own except clause", status := .refuted
    prop := ``Url.GetstateNeverRaises, thm := some ``Url.getstateNeverRaises_refuted
    bug := some "textlibs-urllib-getstate-unset"
    notes := "A directly built SplitResult, or a default urlsplit() result after one pickle round trip, raises TypeError. Duplicate of gh-160761 (open). Reproduces on main." },
  { id := "textlibs-urllib-quoter-repr", pyFile := "Lib/urllib/parse.py"
    pyFns := ["_Quoter.__repr__", "_Quoter.__missing__"]
    statement := "repr(quoter) for every cache of any key and value types and every fallible repr of keys and values: '<Quoter {' + ', '.join(repr(k) + ': ' + repr(v)) in insertion order + '}>', the first failing repr (key 1, value 1, key 2, ...) propagating; _Quoter(b'/') after looking up 97, 32, 97 holds 97: 'a', 32: '%20' once each, repr \"<Quoter {97: 'a', 32: '%20'}>\"; an empty one '<Quoter {}>'."
    source := "Lib/urllib/parse.py:1011-1018; Objects/dictobject.c:3641-3724 (dict_repr)", status := .proven
    prop := ``Url.QuoterReprWhole, thm := some ``Url.quoterReprWhole_proven
    notes := "Mutated parse.py copies rejected on 3.15.2: sorted items, repr of safe, the values only." },
  { id := "textlibs-urllib-to-bytes", pyFile := "Lib/urllib/parse.py"
    pyFns := ["_to_bytes"]
    statement := "_to_bytes for every argument of any type: an ASCII str is returned as it is, a str with a character from 128 raises UnicodeError('URL ' + repr(url) + ' contains non-ASCII characters'), any other object is returned unchanged."
    source := "Lib/urllib/parse.py:1209-1220; docstring", status := .proven
    prop := ``Url.ToBytesWhole, thm := some ``Url.toBytesWhole_proven
    notes := "Mutated parse.py copies rejected on 3.15.2: the UnicodeEncodeError leaking, encoding with 'ignore', str() of non-str arguments." },
  { id := "textlibs-urllib-unwrap", pyFile := "Lib/urllib/parse.py"
    pyFns := ["unwrap"]
    statement := "unwrap for every object takes str(url) (its error propagating); for every str it is t1 = s.strip(), t2 = t1[1:-1].strip() when t1 starts with '<' and ends with '>' else t1, then t2[4:].strip() when t2 starts with 'URL:' else t2, every strip removing all Unicode whitespace (unwrap('\\x1c<x>') == 'x', unwrap('\\u3000URL:x') == 'x', U+200B kept); for every s without whitespace at either end, unwrap('<URL:' + s + '>') == s, unwrap('<' + s + '>') == s when s does not start with 'URL:', and unwrap(s) == s when s is not wrapped; runs: '  <URL: scheme://h/p >\\t' -> 'scheme://h/p', 'URL:  x' -> 'x', '<>' -> '', '<' and '>' unchanged, 'url:x' unchanged, '<URL:<x>>' -> '<x>', '< URL:x>' -> 'x'."
    source := "Lib/urllib/parse.py:1223-1233; docstring ('The string is returned unchanged if it's not a wrapped URL')", status := .proven
    prop := ``Url.UnwrapWhole, thm := some ``Url.unwrapWhole_proven
    notes := "UnwrapStrip states the whole body over every str with str.strip() declarative (StripOf: a whitespace run removed at each end, the result not starting or ending with whitespace) over the 29 code points str.isspace() accepts, written out (pyWhitespace, checked against every code point on 3.15.2, and proved equal to Py_UNICODE_ISSPACE of the model). Mutated parse.py copies rejected on 3.15.2 (subprocess, timeout): ASCII-only strip (the review's; unwrap('\\x1c<x>') stays), lstrip only, no strip inside the brackets, case-insensitive 'URL:'; earlier: no strip after 'URL:'." }
]

/-- More `difflib` entries, kept apart so that the literal of `entries` stays within the recursion depth. -/
def difflibHtmlEntries : List Entry := [
  { id := "textlibs-difflib-convert-flags", pyFile := "Lib/difflib.py", pyFns := ["HtmlDiff._convert_flags"]
    statement := "_convert_flags for every flag list, context and int or float numlines: AttributeError without _prefix; the one-row Empty File / No Differences Found result for no flags; else the first change start whose anchor max([0, s - numlines]) is refused (float index > 0, past the end, past sys.maxsize) raises, otherwise next_id holds at each index the anchor of the last change landing there and next_href the top link at the last change start, the f link at 0 when the first flag is not true, the link to change k+1 at start k."
    source := "Lib/difflib.py:1948-1993", status := .proven
    prop := ``ConvertFlagsBody, thm := some ``convertFlagsBody_proven
    notes := "Witnesses cfW_two, cfW_overlap, cfW_float, cfW_neg, cfW_none (each run on 3.15.2) reject a loop that never resets in_change, the n link formatted before the increment, an inverted first-flag test, int(numlines), keeping the first anchor at an index, and a clamped anchor index." },
  { id := "textlibs-difflib-split-line", pyFile := "Lib/difflib.py", pyFns := ["HtmlDiff._split_line"]
    statement := "_split_line for every line number, text and int/None wrapcolumn: the scan takes the fewest marker tokens (\\0 with its mark char, \\1, visible chars) whose visible chars reach max, its wrap point their length and the mark open after them, a reached trailing \\0 the IndexError; the call is the recursion on that split point (falsy line number or fitting text appended as is, else text[:i] (+\\1 when a mark is open) then the rest ('\\0'+mark in front) under '>'; no progress ends in RecursionError after the first entry); the model's fuel never runs out."
    source := "Lib/difflib.py:1807-1860", status := .proven
    prop := ``SplitLineBody, thm := some ``splitLineBody_proven
    notes := "Witnesses slW_plain, slW_marks, slW_close, slW_nulfit, slW_trail, slW_norep (each run on 3.15.2) reject not skipping the mark character, dropping the NUL allowance of the fit test, not placing markers, n <= max, not resetting the mark at \\1, and keeping the line number. Scope: an int or None wrapcolumn; at the recursion limit only the first appended entry is kept." },
  { id := "textlibs-difflib-mdiff", pyFile := "Lib/difflib.py", pyFns := ["_mdiff"]
    statement := "_mdiff for every pair of line lists, every context (None, int, float) and absent or raising linejunk/charjunk: what ndiff yields is a sequence of units (a lone '  '/'- '/'+ ' line, '- ' '? ' '+ ' ['? '], '- ' '+ ' '? '), and the generator yields mdiffOf of them: _line_iterator's lines one step per unit (_make_line's \\0+ \\0- \\0^ \\1 markup from the '? ' spans and the per-side line numbers, num_blanks_pending/num_blanks_to_yield and the ('', '\\n') blanks, the 4-line look-ahead padded with 'X'), paired k-th from with k-th to by _line_pair_iterator; all pairs for None; else the TypeError/OverflowError/MemoryError of [None]*(context+1), the ZeroDivisionError/IndexError at the first pair for context+1 <= 0, or exactly the pairs within context of a changed pair with None, None, None before each run not at the start nor after the last pair yielded; an ndiff exception after everything yielded before it"
    source := "Lib/difflib.py:1361-1628", status := .proven
    prop := ``MdiffBody, thm := some ``mdiffBody_proven
    notes := "Witnesses mdW_sep, mdW_blank, mdW_mark, mdW_window (each run on 3.15.2, and against copies of difflib.py with _mdiff changed) reject no context separator, num_blanks_to_yield = num_blanks_pending in the '- ' branch, an unmarked line numbered one low, every intraline span marked \\0^, and context-2 lines after a change. Scope: context+1 = 2**60-1 exhausts memory on CPython (the model gives the window); notes on exceptions are not modelled." },
  { id := "textlibs-difflib-make-table", pyFile := "Lib/difflib.py", pyFns := ["HtmlDiff.make_table"]
    statement := "make_table for every HtmlDiff state, _default_prefix, line lists, descriptions, context and int or float numlines: the str-limit ValueError of _make_prefix first; else the prefix pair and the class attribute + 1 are kept whatever follows, then _tab_newline_replace (its error), _mdiff with context_lines = numlines only when context (as MdiffBody pins it: mdiffOf of the ndiff output), _line_wrapper only for a truthy wrapcolumn, _collect_lines, _convert_flags (their errors), the rows (a separator row before each None flag past index 0, else the fmt row; IndexError on short lists), the header row when either description is non-empty, the table template with prefix[1], and the \\0+ \\0- \\0^ \\1 \\t replace chain, in that order"
    source := "Lib/difflib.py:1995-2072", status := .proven
    prop := ``MakeTableBody, thm := some ``makeTableBody_proven
    notes := "Composes the models of _make_prefix, _tab_newline_replace, _mdiff (through MdiffBody, so the _mdiff part is the declarative mdiffOf), _line_wrapper, _collect_lines and _convert_flags. Witnesses mtW_noDiff, mtW_sep, mtW_wc0, mtW_todesc, mtW_prefixFirst, mtW_tab (each run on 3.15.2; ignoring context, a separator at index 0 and no tab replace also run as mutated difflib.py copies) reject ignoring context, a separator at index 0, swapped add/sub spans, wrapcolumn is not None, a header needing both descriptions, prefixing after the tab pass, no tab replace, prefix[0]. Scope: float numlines with context raises the TypeError of [None]*float; ctx past 2**60-1 is the deterministic MemoryError of list_repeat." },
  { id := "textlibs-difflib-make-file", pyFile := "Lib/difflib.py", pyFns := ["HtmlDiff.make_file"]
    statement := "make_file for every state, every charset name and every codec the registry gives for it (encoder and decoder callbacks that may raise or return anything): make_table first (its state change and error kept); then the name's lone surrogates (UnicodeEncodeError) and NUL (ValueError); the lookup (unknown encoding / not a text encoding LookupError, or the search function's error); the encoder on the document and 'xmlcharrefreplace' (its error, the 2-tuple TypeError, bytes, a bytearray with its RuntimeWarning, the instead-of-bytes TypeError); b'' gives '' with no decoder call; else the decoder on the bytes (its error, the 2-tuple TypeError, the instead-of-str TypeError), whose str is the result"
    source := "Lib/difflib.py:1757-1782", status := .proven
    prop := ``MakeFileBody, thm := some ``makeFileBody_proven
    notes := "Codec path from Objects/unicodeobject.c:3467-3517,3570-3657,3828-3925 and Python/codecs.c:399-480,510-609. Witnesses mfW_codec, mfW_empty, mfW_decErr, mfW_bytearray, mfW_nul, mfW_lookup (each run on 3.15.2 with codecs from a search function, and against copies of difflib.py with make_file changed) reject substituting character references without the codec, skipping the decode, the strict handler, always calling the decoder, and looking the codec up before make_table. Scope: release mode (no -X dev checks), callbacks that leave the registry alone, exception notes dropped." },
  { id := "textlibs-difflib-get-close-matches", pyFile := "Lib/difflib.py", pyFns := ["get_close_matches"]
    statement := "get_close_matches for every element type (fallible __hash__/__eq__), possibility objects (fallible ==, <, >), int n, float or int cutoff and list.sort: n <= 0 raises ValueError('n must be > 0: <repr>'), then an out-of-range cutoff ValueError, then set_seq2(word) errors, then each possibility in order scored as on a fresh matcher (real_quick, quick, ratio, each only when the previous passed; the reused matcher's caches and the x is self.a shortcut are unobservable), and the (ratio, x) list goes through the reviewed heapq.nlargest model with tuple comparison"
    source := "Lib/difflib.py:667-715", status := .proven
    prop := ``GetCloseMatchesBody, thm := some ``getCloseMatchesBody_proven
    notes := "Type invariants: the same object (is) has the same elements, and '' has none. Witnesses clW_ge, clW_tie, clW_n0, clW_cut0, clW_doc, clW_quick, clW_real, clW_max, clW_stable (each run on 3.15.2) reject ratio > cutoff, if n < 0, 0.0 < cutoff, no real_quick test, no quick test, no _nlargest, sorted() for n == 1, a ratio-only key, and a reversed ascending sort in heapq. Scope: possibilities is a list; n an int; cutoff a float or an int." }
]

def globScope : String := "Scope: Lib/glob.py as it runs on Linux 3.15.2 (os.path is posixpath, os.sep '/', no altsep; AT_FDCWD -100). A str is its code points, a bytes its byte values (below 256). The file system is static during a call and is a structure of callbacks (GOs): lstat/stat/open/close/scandir/fdscandir answer a value or an errno, a scandir stream is its entries (d_name bytes and what DirEntry.is_dir() answers or raises) then how readdir ended; os.fsencode/fsdecode are the reviewed posixpath models (UTF-8, surrogateescape), the path converter mirrors path_converter (NUL check, fsencode errors). Generators are runs (the items in order, then the exception or the return): with a static file system the run is what list() or a for loop sees; laziness shows only through iglob's eager first item, which is modelled. re.compile (cp) and the compiled match (mt) are callbacks that can raise; _compile_pattern's lru_cache is not observable. sys.audit calls are recorded with their arguments in order (the hooks' view), and a hook is a callback of the event and arguments that can raise; recursive reaches sys.audit as a bool. Asserts are enabled. The recursion depth of _rlistdir is bounded by fuel (CPython raises RecursionError, not modelled). pathname is a str or bytes, dir_fd None or an int, flags truth values; root_dir any os.fspath argument. Difftest (difftest/textlibs_diff.py, GlobArea): fresh copies of glob.py and genericpath.py on fake os/sys/re over random trees with hidden names, unreadable and vanishing directories, failing is_dir, close and readdir errors, surrogate and NUL names, bytes and str, dir_fd tables (AT_FDCWD, bad and huge fds) and root_dir, patterns derived from the tree; every function of the module run directly. Wrong functions: mutated glob.py copies, each in a subprocess with a timeout, on a battery over a real temp tree under ~/pf/tmp (files, hidden files and directories, a symlinked directory, a broken link, a link out of a subdirectory), str and bytes, root_dir and dir_fd, recursive and include_hidden: 61 mutants, every row at least 3 rejected; the 2 survivors are equivalent on Linux (escape's empty drive, `basename or dirname` in _join)."

def globEntriesBase : List Entry := [
  { id := "textlibs-glob-has-magic", pyFile := "Lib/glob.py", pyFns := ["has_magic"]
    statement := "has_magic(s) for every str or bytes s is whether it holds '*', '?' or '[' (each kind searched by its own pattern); a bytes-like object that is not bytes raises TypeError('cannot use a string pattern on a bytes-like object'), any other object TypeError(\"expected string or bytes-like object, got '<cls>'\")."
    source := "Lib/glob.py:242-250", status := .proven
    prop := ``Glob.HasMagicSpec, thm := some ``Glob.hasMagicSpec_proven
    notes := globScope ++ " GlobPure.lean: magicSearch_isSome, any_isMagic (the search over the list). Wrong functions rejected on 3.15.2: 'is None', the str pattern on bytes, '([*?])'." },
  { id := "textlibs-glob-ishidden", pyFile := "Lib/glob.py", pyFns := ["_ishidden"]
    statement := "_ishidden(path) for every str or bytes path is whether its first item is the dot ('.' for a str, 46 for a bytes; the other form never equals it); an empty one raises IndexError('string index out of range') for a str, IndexError('index out of range') for a bytes."
    source := "Lib/glob.py:252-253", status := .proven
    prop := ``Glob.IshiddenSpec, thm := some ``Glob.ishiddenSpec_proven
    notes := globScope ++ " Wrong functions rejected on 3.15.2: path[0] == '.', path[:1] (no IndexError), path[-1]." },
  { id := "textlibs-glob-isrecursive", pyFile := "Lib/glob.py", pyFns := ["_isrecursive"]
    statement := "_isrecursive(pattern) is whether a str is '**' or a bytes is b'**'; a bytes-like object that is not bytes, and any other object without its own __eq__, is False."
    source := "Lib/glob.py:255-259", status := .proven
    prop := ``Glob.IsrecursiveSpec, thm := some ``Glob.isrecursiveSpec_proven
    notes := globScope ++ " Wrong functions rejected on 3.15.2: b'**' in pattern, startswith('**'), '**' in pattern." },
  { id := "textlibs-glob-escape", pyFile := "Lib/glob.py", pyFns := ["escape"]
    statement := "escape(pathname): os.fspath's error, else the same kind with every '*', '?' and '[' replaced by '[*]', '[?]', '[[]' (the posix drive is empty), and fnmatch reads the result back as one literal token per character of the input."
    source := "Lib/glob.py:261-271 (docstring: 'Escape all special characters')", status := .proven
    prop := ``Glob.EscapeSpec, thm := some ``Glob.escapeSpec_proven
    notes := globScope ++ " GlobPure.lean: magicSub_eq (the re.sub as a flatMap), tokens_esc (composes the reviewed Fnmatch.tokens). Wrong functions rejected on 3.15.2: backslash escaping, no bracket for bytes, the first two characters as drive." },
  { id := "textlibs-glob-translate", pyFile := "Lib/glob.py", pyFns := ["translate"]
    statement := "translate(pat, recursive, include_hidden, seps) for every str pat, flags and list of str seps (a false seps meaning '/'): seps whose escaped join makes an empty class raise PatternError('unterminated character set at position 0'); else '(?s:' + the parts of re.split(any_sep, pat), each '*' one segment (with any_sep unless last), with recursive each '**' any number of segments (nothing before another '**') or, last, any last segments, any other part a '(?!\\.)' when hidden names are excluded and it starts with '*' or '?', then fnmatch._translate's parts with not_sep* and not_sep, then any_sep unless last, + ')\\z'; a bytes or bytes-like pat raises TypeError('cannot use a string pattern on a bytes-like object'), any other object TypeError(\"expected string or bytes-like object, got '<cls>'\")."
    source := "Lib/glob.py:279-331", status := .proven
    prop := ``Glob.TranslateSpec, thm := some ``Glob.translateSpec_proven
    notes := globScope ++ " GlobPure.lean tLoop_spec (induction on the parts), the re.split shapes (a class, a literal, the empty class), composing the reviewed Fnmatch.translatePartsSpec_proven. GlobRefute.lean runs: '**' recursive, 'a/**/**/b', '.a/*b', seps ['XY'], seps ('','') (each checked on 3.15.2). Wrong functions rejected on 3.15.2: no '(?!\\.)', every '**' appended, '*' always with its separator, '(?:.*sep)?', '\\Z', a class for one separator." },
  { id := "textlibs-glob-bracket-negation", pyFile := "Lib/glob.py", pyFns := ["translate"]
    statement := "glob.translate never turns a one-segment bracket that does not start with '!' ([seq], not [!seq]) into any-character or a negated set: for every seq without ']' and '/', not starting with '!', and all flags, translate('[' + seq + ']') is neither '(?s:.)\\z' nor a regex starting '(?s:[^'."
    source := "Doc/library/fnmatch.rst:33-35 and Lib/fnmatch.py:29-30 ('[seq] matches any character in seq'; glob uses fnmatch's rules); Lib/test/test_fnmatch.py:155-163 (a reversed range matches nothing and the rest of the set stays)", status := .refuted
    prop := ``Glob.GlobBracketNotNegated, thm := some ``Glob.globBracketNotNegated_refuted
    bug := some "textlibs-fnmatch-range-removal-exposes-negation"
    notes := "GlobRefute.lean: glob.translate('[b-a!]') is '(?s:.)\\z' (glob_translate_bang_any) and glob.translate('[b-a!x]') '(?s:[^x])\\z' (glob_translate_bang_neg), by decide +kernel on the mirror of the 3.15.2 body, both run on 3.15.2: the fnmatch defect reached through glob.translate's call of fnmatch._translate (:327); under (?s: the result also matches '/'. glob.glob('[b-a!x]') in a directory holding 'c', 'x' and '!' returns ['!', 'c'] on 3.15.2. Same defect as the fnmatch record (a note there), not a separate report." },
  { id := "textlibs-glob-compile-pattern", pyFile := "Lib/glob.py", pyFns := ["_compile_pattern"]
    statement := "_compile_pattern(pat, seps, case_sensitive, recursive) for every str pat is re.compile(translate(pat, recursive=recursive, include_hidden=True, seps=seps), IGNORECASE exactly when not case_sensitive) and its result or error; bad seps raise translate's PatternError before re.compile is called."
    source := "Lib/glob.py:335-340", status := .proven
    prop := ``Glob.CompileSpec, thm := some ``Glob.compileSpec_proven
    notes := globScope ++ " Composes TranslateSpec. Wrong functions rejected on 3.15.2: the flags swapped, include_hidden=False, recursive=False." },
  { id := "textlibs-glob-join", pyFile := "Lib/glob.py", pyFns := ["_join"]
    statement := "_join(dirname, basename): an empty dirname gives basename, an empty basename dirname; else a str and a bytes raise posixpath.join's TypeError, and two of a kind give basename if it starts with '/', else dirname + basename if dirname ends with '/', else dirname + '/' + basename."
    source := "Lib/glob.py:236-240", status := .proven
    prop := ``Glob.JoinGSpec, thm := some ``Glob.joinGSpec_proven
    notes := globScope ++ " Composes the reviewed Path.joinLaw_proven. Wrong functions rejected on 3.15.2: dirname dropped when only it is non-empty, the arguments of os.path.join swapped, dirname + '/' + basename." },
  { id := "textlibs-glob-lexists", pyFile := "Lib/glob.py", pyFns := ["_lexists"]
    statement := "_lexists(pathname, dir_fd) for every file system: a path conversion error (NUL, UnicodeEncodeError) is False when it is an OSError or ValueError and raised otherwise; then without dir_fd whether lstat(2) answers, with a dir_fd above or below the C int range the converter's OverflowError, else whether fstatat(dir_fd, path, AT_SYMLINK_NOFOLLOW) answers (plain lstat for AT_FDCWD); never an OSError."
    source := "Lib/glob.py:214-223; Lib/genericpath.py lexists; Modules/posixmodule.c path_converter, _fd_converter, dir_fd_converter", status := .proven
    prop := ``Glob.LexistsSpec, thm := some ``Glob.lexistsSpec_proven
    notes := globScope ++ " GlobWalk.lean (ConvSpec, dirFdConv_*). Wrong functions rejected on 3.15.2: stat for lstat (a broken link), os.path.exists, ValueError not caught (a NUL path)." },
  { id := "textlibs-glob-isdir", pyFile := "Lib/glob.py", pyFns := ["_isdir"]
    statement := "_isdir(pathname, dir_fd): as _lexists, with stat(2) following links and S_ISDIR of the mode it answers; never an OSError."
    source := "Lib/glob.py:225-234; Lib/genericpath.py isdir", status := .proven
    prop := ``Glob.IsdirSpec, thm := some ``Glob.isdirSpec_proven
    notes := globScope ++ " GlobWalk.lean. Wrong functions rejected on 3.15.2: os.path.exists, lstat for stat (a symlinked directory), always True." },
  { id := "textlibs-glob-iterdir", pyFile := "Lib/glob.py", pyFns := ["_iterdir"]
    statement := "_iterdir(dirname, dir_fd, dironly): without dir_fd scandir of dirname (or '.'/b'.'), names of its kind; with dir_fd and no dirname scandir(dir_fd) (str names encoded for a bytes dirname; an fd out of range raises OverflowError); with both, os.open(dirname, dir_fd=dir_fd), scandir of that fd, then os.close of it (an OSError from close replaces the exception in flight). It yields the names of the entries kept (all, or with dironly those whose is_dir() is True; an OSError from is_dir or from fsencode skips the entry), in stream order; every OSError (open, scandir, readdir, close) ends the run quietly and no other conversion error is caught, so the run never ends in an OSError."
    source := "Lib/glob.py:164-196", status := .proven
    prop := ``Glob.IterdirSpec, thm := some ``Glob.iterdirSpec_proven
    notes := globScope ++ " GlobWalk.lean EntLoopSpec (entLoop_good by induction), catchOS_noOS. Wrong functions rejected on 3.15.2: is_dir(follow_symlinks=False), no fsencode, '.' for dir_fd, only FileNotFoundError caught." },
  { id := "textlibs-glob-listdir", pyFile := "Lib/glob.py", pyFns := ["_listdir"]
    statement := "_listdir(dirname, dir_fd, dironly) is the list of _iterdir's items in order, or the non-OSError it ends in; for a readable directory with good entries (no dir_fd), the names of the kept entries."
    source := "Lib/glob.py:198-200", status := .proven
    prop := ``Glob.ListdirSpec, thm := some ``Glob.listdirSpec_proven
    notes := globScope ++ " Composes IterdirSpec. Wrong functions rejected on 3.15.2: the first name dropped, reversed, dironly ignored." },
  { id := "textlibs-glob-rlistdir", pyFile := "Lib/glob.py", pyFns := ["_rlistdir"]
    statement := "_rlistdir(dirname, dir_fd, dironly, include_hidden): _listdir's exception is raised first; with non-empty names, for each name kept (include_hidden, or not starting with '.') in order it yields the name, then _join(name, y) for every y of _rlistdir on _join(dirname, name) (the name itself for an empty dirname); hidden names are neither yielded nor descended into; without include_hidden an empty name raises IndexError at its turn; the run never ends in an OSError."
    source := "Lib/glob.py:203-211", status := .proven
    prop := ``Glob.RlistdirSpec, thm := some ``Glob.rlistdirSpec_proven
    notes := globScope ++ " GlobRec.lean (forL_filter, forL_err, rlistdir_noOS by induction on the fuel). Recursion depth: fuel stands for the interpreter's recursion limit (RecursionError not modelled). Wrong functions rejected on 3.15.2: hidden names kept, the name alone as the next directory, y yielded without its prefix." },
  { id := "textlibs-glob-glob0", pyFile := "Lib/glob.py", pyFns := ["_glob0"]
    statement := "_glob0(dirname, basename, dir_fd, dironly, include_hidden), whatever dironly and include_hidden: a non-empty basename gives [basename] when _lexists(_join(dirname, basename), dir_fd), else [] (_join's error first); an empty one [basename] when _isdir(dirname, dir_fd), else []; without dir_fd, exactly whether lstat(2) / stat(2) answers (a directory); never an OSError."
    source := "Lib/glob.py:141-150", status := .proven
    prop := ``Glob.Glob0Spec, thm := some ``Glob.glob0Spec_proven
    notes := globScope ++ " GlobLevel.lean, composing LexistsSpec, IsdirSpec, JoinGSpec. Wrong functions rejected on 3.15.2: the joined path returned, _isdir for a basename, _lexists for an empty basename." },
  { id := "textlibs-glob-glob1", pyFile := "Lib/glob.py", pyFns := ["_glob1"]
    statement := "_glob1(dirname, pattern, dir_fd, dironly, include_hidden): _listdir's exception, then (without include_hidden) _ishidden(pattern)'s IndexError for an empty pattern, then re.compile of fnmatch's translation of the pattern (its error); then the names (all of them when include_hidden or the pattern starts with '.', else those not starting with '.') matched in order: the matching names in order, the first exception of match raised, and an empty name raises IndexError at its turn when hidden names are filtered."
    source := "Lib/glob.py:135-139", status := .proven
    prop := ``Glob.Glob1Spec, thm := some ``Glob.glob1Spec_proven
    notes := globScope ++ " GlobLevel.lean (hiddenFilter_ok, hiddenFilter_err by induction), composing ListdirSpec and the reviewed Fnmatch.filterSpec_proven. Wrong functions rejected on 3.15.2: hidden names filtered for a hidden pattern, only '..' filtered, case-folded matching." },
  { id := "textlibs-glob-glob2", pyFile := "Lib/glob.py", pyFns := ["_glob2"]
    statement := "_glob2(dirname, pattern, dir_fd, dironly, include_hidden): a pattern other than '**'/b'**' fails the assert; else pattern[:0] first when dirname is empty or _isdir(dirname, dir_fd) (its exception raised), then the whole run of _rlistdir(dirname, ...); never ends in an OSError."
    source := "Lib/glob.py:155-160", status := .proven
    prop := ``Glob.Glob2Spec, thm := some ``Glob.glob2Spec_proven
    notes := globScope ++ " GlobRec.lean, composing IsdirSpec and RlistdirSpec. Wrong functions rejected on 3.15.2: no _isdir check, '' always yielded, no assert." },
  { id := "textlibs-glob-iglob-inner", pyFile := "Lib/glob.py", pyFns := ["_iglob"]
    statement := "_iglob(pathname, root_dir, dir_fd, recursive, dironly, include_hidden), with os.path.split(pathname) == (dn, bn): without '*', '?' or '[' the assert on dironly, then pathname when _lexists(_join(root_dir, pathname)) (non-empty bn) or _isdir(_join(root_dir, dn)) (empty bn); with magic and no dn, _glob2 in root_dir for recursive '**', else _glob1; else for each d of (_iglob(dn, ..., dironly=True) when dn has magic and differs from pathname, else [dn]) and each name of glob_in_dir(_join(root_dir, d), bn) (_glob2 for recursive '**', _glob1 for other magic, _glob0 without), os.path.join(d, name); exceptions end the run where raised."
    source := "Lib/glob.py:90-129", status := .proven
    prop := ``Glob.IglobRSpec, thm := some ``Glob.iglobRSpec_proven
    notes := globScope ++ " GlobRec.lean iglobR_unfold (well-founded recursion on the length of pathname: os.path.split's head is shorter when it differs, splitP_dir_lt), composing HasMagicSpec, IsrecursiveSpec, Glob0/1/2Spec. Wrong functions rejected on 3.15.2: dn never globbed, the bare name yielded, '**' recursive without recursive=True, _lexists for a trailing '/'." },
  { id := "textlibs-glob-iglob", pyFile := "Lib/glob.py", pyFns := ["iglob"]
    statement := "iglob(pathname, root_dir, dir_fd, recursive, include_hidden): when called (before the generator exists), the audit call sys.audit('glob.glob', pathname, recursive), the only one if a hook raises (the call raises it); then sys.audit('glob.glob/2', pathname, recursive, root_dir, dir_fd) with root_dir and dir_fd as passed (a hook's exception raised); after exactly these two calls, os.fspath(root_dir) (its error; pathname[:0] without), then the run of _iglob(pathname, root, dir_fd, recursive, False); for an empty pathname or, with recursive, one starting '**', the first item is taken at once: its exception is raised by iglob itself, and an empty first item is dropped."
    source := "Lib/glob.py:46-88", status := .proven
    prop := ``Glob.IglobSpec, thm := some ``Glob.iglobSpec_proven
    notes := globScope ++ " GlobRec.lean iglob_eq. The audit calls are the model's trace (AudCall: event and arguments in order); the difftest compares the trace and whether the call raised (glob.iglob_aud, hooks raising on either event). Wrong functions rejected on 3.15.2: the empty first item kept, no skip for an empty pathname, str(root_dir) for os.fspath; for the audit calls (a recording hook, and hooks raising on each event): root_dir and dir_fd swapped in 'glob.glob/2', the 'glob.glob/2' call dropped, 'glob.glob' made twice, both calls moved into a generator after the iterator is returned (the hook's exception at the first next(), not at the call)." },
  { id := "textlibs-glob-glob", pyFile := "Lib/glob.py", pyFns := ["glob"]
    statement := "glob(pathname, ...) is list(iglob(pathname, ...)) with the same arguments: iglob's audit calls, then iglob's exception, else the run's items in order, or the exception the run ends in."
    source := "Lib/glob.py:16-44", status := .proven
    prop := ``Glob.GlobSpec, thm := some ``Glob.globSpec_proven
    notes := globScope ++ " GlobRec.lean, composing IglobSpec. Wrong functions rejected on 3.15.2: include_hidden not passed, sorted(set(...)), dir_fd not passed." }
]

def globSelScope : String := "Scope: the pathlib selector machinery of Lib/glob.py (_GlobberBase, _StringGlobber), 3.15.2 on Linux. A globber is its four attributes (GFields) and the operations its methods reach through self (GOps): lexists, scandir (the call, which can raise, then the (entry, name, path) triples the iteration gives and how it ends), concat_path, stringify_path, DirEntry.is_dir with or without follow_symlinks, re.compile and the bound match(s[, pos]) as callbacks that can raise, over any path type P and entry type E; a selector is the closure selector() returns (Sel P: calling it can raise, as select_special and select_literal call concat_path first, else a generator described by its run). The file system and callbacks are functions of their arguments during a walk, so a generator is its run (a consumer that stops early sees a prefix). self.recursive is a false object, a true object, or _no_recurse_symlinks; flags count by their truth values; sep is a str, altsep None or a str, parts are strs, taken reversed (head = parts[-1]; selector consumes the whole list). The methods are _GlobberBase's (no subclass overrides selector or *_selector). The stack loop of select_recursive is bounded by fuel steps (Python's is unbounded: a symlink cycle with recurse_symlinks=True never ends). _StringGlobber: SOs gives lstat and opendir/readdir answers by path bytes, entries with what is_dir() and is_dir(follow_symlinks=False) answer; os.path.lexists is the reviewed lexistsG, concat_path is str +, stringify_path the path. GlobSelRun.lean: six concrete runs (Path.glob('*/x'), '**' with and without recurse_symlinks, '**/', a broken link, a missing name) by decide +kernel, each checked on 3.15.2's glob.py with a fake os answering the same calls in the same order. Difftest (difftest/textlibs_diff.py, GlobArea glob.select / glob.gcompile / glob.sscandir): a fresh copy of glob.py whose os is a fake (scandir by path bytes with and without a trailing '/', DirEntry names and paths as join_path_filename builds them, is_dir both ways, failing opendir, readdir and is_dir, lstat for lexists) and whose re.compile is a fake (a fixed function of the regex and IGNORECASE; match a fixed function of (regex, string, pos) that can raise); _StringGlobber(sep, case_sensitive, case_pedantic, recursive in False/True/_no_recurse_symlinks).selector(parts[::-1])(root, exists) run for random parts ('*', '**', '?', literals, '', '.', '..', brackets, non-ASCII, surrogates), str and bytes roots, other separators; compile(pat, altsep); scandir directly: whole textlibs mix 17000/17000 on seeds 1, 2, 3. Wrong functions: mutated glob.py copies, each in a subprocess with a timeout, driven through pathlib (Path.glob/rglob with recurse_symlinks and case_sensitive, PurePosixPath/PureWindowsPath full_match and match), direct selector calls with str and bytes roots and exists, compile with altsep, and _StringGlobber.scandir, over a real temp tree under ~/pf/tmp (files, a hidden file, nested directories, a symlinked directory, a broken link, an unreadable directory (0o111) and an unsearchable one (0o600))."

def globSelEntries : List Entry := [
  { id := "textlibs-glob-globber-init", pyFile := "Lib/glob.py", pyFns := ["_GlobberBase.__init__"]
    statement := "_GlobberBase.__init__(sep, case_sensitive, case_pedantic=False, recursive=False) stores the four arguments as sep, case_sensitive, case_pedantic, recursive (defaults False, False); so the default globber (as Path.match makes it) sends '**' to wildcard_selector (no recursion) and a non-special part without '*', '?', '[' to literal_selector, while case_pedantic=True sends such a part to wildcard_selector and recursive decides '**'."
    source := "Lib/glob.py:347-351", status := .proven
    prop := ``Glob.InitSpec, thm := some ``Glob.initSpec_proven
    notes := globSelScope ++ " GlobSelProps.lean, composing SelectorSpec. Wrong functions rejected on 3.15.2: default recursive=True (selector(['**']) recursing on a default globber), case_sensitive stored from case_pedantic (Path.glob/full_match case results), case_pedantic always False (Path.glob('noread/x', case_sensitive=True) found by lexists instead of a failing scandir), sep fixed to '/' (the sep attribute of a backslash globber)." },
  { id := "textlibs-glob-globber-compile", pyFile := "Lib/glob.py", pyFns := ["_GlobberBase.compile"]
    statement := "compile(pat, altsep) for every globber and str pat: re.compile gets exactly translate(pat, recursive=bool(self.recursive), include_hidden=True, seps=seps) (in the reviewed segsL form) with seps the tuple (sep, altsep) for a true altsep and the characters of sep otherwise, and re.IGNORECASE exactly when case_sensitive is false; its result or exception is compile's; nothing fails before re.compile (the separators are never the empty class)."
    source := "Lib/glob.py:381-383", status := .proven
    prop := ``Glob.GCompileSpec, thm := some ``Glob.gCompileSpec_proven
    notes := globSelScope ++ " Composes the reviewed CompileSpec/TranslateSpec (gSeps_good: the separators are never all empty). Wrong functions rejected on 3.15.2: altsep ignored, the case flag inverted, self.recursive not passed (compile('a/**')('a/b/c') on a non-recursive globber), seps always the tuple (sep, altsep) (re.escape(None))." },
  { id := "textlibs-glob-globber-selector", pyFile := "Lib/glob.py", pyFns := ["_GlobberBase.selector"]
    statement := "selector(parts) for every globber and parts: no parts gives select_exists; otherwise parts[-1] is popped and '**' with a true self.recursive goes to recursive_selector, else '', '.', '..' to special_selector, else (when not case_pedantic) a part without '*', '?', '[' to literal_selector, else wildcard_selector, called with the part and the remaining parts."
    source := "Lib/glob.py:385-400", status := .proven
    prop := ``Glob.SelectorSpec, thm := some ``Glob.selectorSpec_proven
    notes := globSelScope ++ " GlobSelProps.lean selector_cons (the model's length guard on self.selector is never false: each method passes a suffix, *_congr). Wrong functions rejected on 3.15.2: '**' recursive without self.recursive, case_pedantic ignored, no select_exists for an empty list (paths yielded unchecked), '.' sent to literal_selector (selector(['.']) on a pedantic globber with exists)." },
  { id := "textlibs-glob-globber-special-selector", pyFile := "Lib/glob.py", pyFns := ["_GlobberBase.special_selector"]
    statement := "special_selector(part, parts) for every self.selector, part and parts: self.selector(parts)'s exception is raised; else the closure, called with (path, exists), calls concat_path(path, part + sep) (part alone when no parts remain), raising its exception, and returns select_next(new path, exists) with exists passed through."
    source := "Lib/glob.py:402-412", status := .proven
    prop := ``Glob.SpecialSelSpec, thm := some ``Glob.specialSelSpec_proven
    notes := globSelScope ++ " Wrong functions rejected on 3.15.2: no sep appended (Path.glob('../R/a')), exists=True passed (Path('R/missing').glob('**/')), exists=False passed (Path.glob('*/..') through the unsearchable directory), concat_path's arguments swapped." },
  { id := "textlibs-glob-globber-literal-selector", pyFile := "Lib/glob.py", pyFns := ["_GlobberBase.literal_selector"]
    statement := "literal_selector(part, parts) for every self.selector, part and parts: the longest run of following parts without '*', '?', '[' (including '.' and '..') is consumed and joined onto part, each after sep, and sep is appended when parts remain; self.selector(rest)'s exception is raised; else the closure, called with (path, exists), calls concat_path(path, joined), raising its exception, and returns select_next(new path, exists=False) whatever exists was."
    source := "Lib/glob.py:414-431", status := .proven
    prop := ``Glob.LiteralSelSpec, thm := some ``Glob.literalSelSpec_proven
    notes := globSelScope ++ " GlobSelProps.lean litLoop_eq (the loop as takeWhile/dropWhile). Wrong functions rejected on 3.15.2: exists passed through (Path.glob('*/x') yielding unchecked paths), no trailing sep (Path.glob('c/**/x')), parts joined without sep. The mutant that stops joining at '..' survives the battery and is equivalent (special_selector then builds the same path); LiteralSelSpec still pins the consumed parts." },
  { id := "textlibs-glob-globber-wildcard-selector", pyFile := "Lib/glob.py", pyFns := ["_GlobberBase.wildcard_selector"]
    statement := "wildcard_selector(part, parts) for every globber, self.selector, part and parts: match is None for '*', else self.compile(part) (its exception first); only when parts remain self.selector(parts) is called (its exception next); the closure is a generator: scandir(path) raising OSError yields nothing, another exception ends it; for each (entry, name, entry_path) in order: match(name) (its exception ends the run, a non-match skips); without remaining parts entry_path is yielded; with them entry.is_dir() (no arguments) raising OSError or false skips, another exception ends the run, then concat_path(entry_path, sep) and everything select_next(that, exists=True) gives; the iteration's own exception ends the run last."
    source := "Lib/glob.py:433-461", status := .proven
    prop := ``Glob.WildcardSelSpec, thm := some ``Glob.wildcardSelSpec_proven
    notes := globSelScope ++ " Wrong functions rejected on 3.15.2: is_dir(follow_symlinks=False) (Path.glob('*/x') through the symlinked directory), no sep before select_next, entry_name yielded for entry_path, dir_only always False, exists=False passed to select_next (Path.glob('*/..') through the unsearchable directory)." },
  { id := "textlibs-glob-globber-recursive-selector", pyFile := "Lib/glob.py", pyFns := ["_GlobberBase.recursive_selector"]
    statement := "recursive_selector(part, parts) (3.15.2 body) for every globber, self.selector, part and parts: following '**' parts are dropped; follow_symlinks is self.recursive is not _no_recurse_symlinks, and with it the following parts up to the first '', '.', '..' are joined onto part after sep; match is None for '**' else self.compile(part) (its exception first); dir_only is whether parts remain; self.selector(parts)'s exception next. The closure: stringify_path(path), match(path_str, len(path_str)), select_next(path, exists) on a match, then a stack loop from [path]: pop the top, scandir it (OSError skips it), for each entry is_dir(follow_symlinks=follow_symlinks) (OSError = false), for a directory or without dir_only stringify_path(entry_path), concat_path(entry_path, sep) under dir_only, match(entry_path_str, match_pos), select_next(path, exists=True) or the path yielded on a match, a directory's path pushed; every other exception ends the run where raised."
    source := "Lib/glob.py:463-524", status := .proven
    prop := ``Glob.RecursiveSelSpec, thm := some ``Glob.recursiveSelSpec_proven
    notes := globSelScope ++ " GlobSelProps.lean dropStars_eq, recLoop_eq, recursiveSel_eq; the stack loop and the entries loop are stated by their equations (recStack, recEnts), like the reviewed per-level rlistdir statement. Wrong functions rejected on 3.15.2: always following symlinks (Path.glob('**') with the symlinked directory), no descent (stack.append dropped), the start path not selected, str() for stringify_path (the 3.14.7 body: a bytes root then matches \"b'...'\" instead of raising TypeError), repeated '**' kept (duplicates), match_pos 0, stack.pop(0) (breadth-first order)." },
  { id := "textlibs-glob-globber-select-exists", pyFile := "Lib/glob.py", pyFns := ["_GlobberBase.select_exists"]
    statement := "select_exists(path, exists) for every lexists: a generator yielding path without calling lexists when exists is true; otherwise lexists(path)'s exception ends it and path is yielded exactly when lexists is true; for _StringGlobber lexists is os.path.lexists: whether lstat(2) of the path's bytes answers, a NUL or an unencodable str counting as false (other conversion errors raised)."
    source := "Lib/glob.py:526-534; Lib/glob.py:540", status := .proven
    prop := ``Glob.SelectExistsSpec, thm := some ``Glob.selectExistsSpec_proven
    notes := globSelScope ++ " Composes the reviewed LexistsSpec. Wrong functions rejected on 3.15.2: os.path.exists for lexists (Path.glob('broken')), nothing yielded after lexists, exists inverted." },
  { id := "textlibs-glob-stringglobber-scandir", pyFile := "Lib/glob.py", pyFns := ["_StringGlobber.scandir"]
    statement := "_StringGlobber.scandir(path) for every file system and str or bytes path: os.scandir's path conversion error is raised; a failing opendir raises its OSError; list(scandir_it) makes every entry in order, so an entry construction error or a failed readdir raises from the call itself; else the generator gives (entry, entry.name, entry.path) for each entry in order and cannot raise, name being the d_name (decoded for a str path) and path the path's bytes, '/' unless empty or already ending in '/', then the name (decoded for a str path)."
    source := "Lib/glob.py:544-549; Modules/posixmodule.c:16811-16841 (join_path_filename), :16843-16904 (DirEntry_from_posix_info), :17258-17361 (os_scandir_impl)", status := .proven
    prop := ``Glob.StrScandirSpec, thm := some ``Glob.strScandirSpec_proven
    notes := globSelScope ++ " GlobSelProps.lean mapM_ok/mapM_err (induction). Wrong functions rejected on 3.15.2: entry.path for the name, entry.name for the path, the entries reversed, the first entry dropped." }
]

def globEntries : List Entry := globEntriesBase ++ globSelEntries

def fnScope : String := "Scope: Lib/fnmatch.py as it runs on Linux 3.15.2 (os.path is posixpath, so os.path.normcase is posixpath.normcase = os.fspath, reviewed PxNormcaseSpec; filter/filterfalse are stated for either value of `os.path is posixpath` and any normcase). A str is its code points; a bytes its byte values (below 256, type invariant). re.compile (cp) and the bound Pattern.match (mt) are callbacks: cp gets exactly the translated pattern (str, or bytes for a bytes pattern), mt can raise and its result counts as matched or None. functools.lru_cache only returns an earlier result for an equal argument of the same type, so it is not observable; its hash() comes first (an unhashable pattern raises there). translate's pattern is a str, a bytes or an object without __len__; other sequences (a tuple of strs, which _translate duck-types) are out of scope. FnmatchModel.lean mirrors the 3.15.2 bodies line by line (indices, str.find, slices, the chunk list mutated in place, fuel loops); FnmatchSpec.lean is the structural description over lists (tokens, chunkSplit, mergeR as a right fold, splitStars, globRe). Difftest (difftest/textlibs_diff.py, FnmatchArea: edge-heavy globs of brackets, ranges, '!', ']', '\\\\', '-', '^', '&&', '~~', '||', '*' runs; translate on str, bytes and other objects; _translate with other star/question_mark; _join_translated_parts on random parts and increasing indices; fnmatchcase, fnmatch, filter, filterfalse with fnmatch's re replaced by a fake whose compile and match are fixed functions of their arguments, PathLike names and patterns with raising or bad __fspath__, iterators that raise at the end, a non-iterable): whole textlibs mix 17000/17000 on seeds 1, 2, 3 (fnmatch cases about 750 per seed), and TEXTLIBS_ONLY=fnmatch 6000/6000 on seed 1. Wrong functions: mutated fnmatch.py copies, each in a subprocess with a timeout, run on 6000 FnmatchArea cases and 36 real-re fnmatchcase checks, all rejected (scratch harness)."

def fnmatchEntries : List Entry := [
  { id := "textlibs-fnmatch-translate", pyFile := "Lib/fnmatch.py", pyFns := ["translate"]
    statement := "translate(pat) for every str pat is exactly globRe pat: '(?s:' + the first star-free segment + '(?>.*?' seg ')' for each later segment but the last + '.*' and the last segment + ')\\z', each token's part being '.' for '?', re.escape of a literal character (an unclosed '[' is '\\['), and for a closed bracket its stuff with '\\' doubled (no '-'), or chunked at the hyphens past the first character (and past a range's end), empty ranges removed right to left, '\\' and '-' escaped, joined by '-'; then '(?!)' if empty, '.' if '!', else &~| escaped, a leading '!' made '^' and a leading '^' or '[' escaped. b'' gives '(?s:)\\z', another bytes the TypeError of re.escape on an int, an object without __len__ the TypeError of len()."
    source := "Lib/fnmatch.py:95-102 (docstring: 'Translate a shell PATTERN to a regular expression'), :109-209", status := .proven
    prop := ``Fnmatch.TranslateSpec, thm := some ``Fnmatch.translateSpec_proven
    notes := fnScope ++ " FnmatchTranslate.lean translateStr_spec composes TranslatePartsSpec, JoinSpec and split_decomp (the parts split at the star tokens). Wrong functions rejected on 3.15.2: '\\Z' for '\\z', no '!' to '^', '-' left unescaped in chunks." },
  { id := "textlibs-fnmatch-translate-parts", pyFile := "Lib/fnmatch.py", pyFns := ["_translate"]
    statement := "_translate(pat, star, question_mark) for every str pat and every star and question_mark returns (the parts of tokens(pat) in order, the indices of its star tokens): a run of '*' is one star token (part star), '?' gives question_mark, '[' with a ']' after an optional '!' and an optional ']' gives the bracket part of the text before that ']' (hyphenStuff: chunkLoop, lastChunk and the in-place merge loop compute chunkSplit, fixLast and mergeR), an unclosed '[' gives '\\[', any other character re.escape of it; never an exception (no IndexError from chunks[k-1][-1], chunks[k][0] or chunks[-1], no AssertionError) and no fuel exhaustion."
    source := "Lib/fnmatch.py:109-183", status := .proven
    prop := ``Fnmatch.TranslatePartsSpec, thm := some ``Fnmatch.translatePartsSpec_proven
    notes := fnScope ++ " FnmatchTranslate.lean tLoop_spec (induction on fuel; skipStars_spec, scanClose_spec, bracket_none, bracket_some); FnmatchChunks.lean chunkLoop_spec, mergeLoop_inv (the list after step k is chunks[:k] ++ mergeR(chunks[k:]); every chunk past the first is non-empty and every inner one has two characters, MidOk, so the string indexing never fails), hyphenStuff_spec. Wrong functions rejected on 3.15.2: no '*' run compression, k = i+1 after '!', '>=' in the merge test, '[' for an unclosed bracket." },
  { id := "textlibs-fnmatch-join", pyFile := "Lib/fnmatch.py", pyFns := ["_join_translated_parts"]
    statement := "_join_translated_parts(parts, star_indices) for every first segment and list of (star part, segment) pairs, with the stars' indices: no star gives '(?s:' + the parts + ')\\z'; otherwise '(?s:' + the first segment + '(?>.*?' + segment + ')' for each star but the last + '.*' + the last segment + ')\\z', whatever the star parts hold."
    source := "Lib/fnmatch.py:186-209", status := .proven
    prop := ``Fnmatch.JoinSpec, thm := some ``Fnmatch.joinSpec_proven
    notes := fnScope ++ " Indices that _translate cannot produce (decreasing, out of range, negative) are out of scope; the difftest also runs random increasing indices. FnmatchTranslate.lean joinFold (induction on the pairs). Wrong functions rejected on 3.15.2: '(?:.*?' for the atomic group, '.*?' for the final '.*', parts[:j+1] for the head." },
  { id := "textlibs-fnmatch-compile-pattern", pyFile := "Lib/fnmatch.py", pyFns := ["_compile_pattern"]
    statement := "_compile_pattern(pat): for a str, re.compile(globRe pat) and its result (or error); for a bytes, re.compile(bytes(globRe of its ISO-8859-1 decoding)) (each character below 256, so the encoding never fails); an unhashable object raises TypeError(\"unhashable type: '<cls>'\") in the cache before translate; another object without __len__ raises the TypeError of len()."
    source := "Lib/fnmatch.py:42-50", status := .proven
    prop := ``Fnmatch.CompileSpec, thm := some ``Fnmatch.compileSpec_proven
    notes := fnScope ++ " FnmatchApi.lean; FnmatchLatin.lean lt_globRe (every part's characters come from the pattern or are ASCII). Wrong functions rejected on 3.15.2: UTF-8 for the re-encoding, ASCII decoding with replacement, isinstance(pat, bytearray) for bytes." },
  { id := "textlibs-fnmatch-fnmatchcase", pyFile := "Lib/fnmatch.py", pyFns := ["fnmatchcase"]
    statement := "fnmatchcase(name, pat) is whether match(name) on re.compile(translate(pat)) matched (str or bytes pattern as given, no normcase of either argument), with the errors in order: the cache's hash, translate (len), re.compile, match."
    source := "Lib/fnmatch.py:85-92 (docstring: matches including case, no case-normalization)", status := .proven
    prop := ``Fnmatch.FnmatchcaseSpec, thm := some ``Fnmatch.fnmatchcaseSpec_proven
    notes := fnScope ++ " FnmatchApi.lean, composing CompileSpec. Wrong functions rejected on 3.15.2: 'is None', normcase of the pattern, normcase of the name." },
  { id := "textlibs-fnmatch-fnmatch", pyFile := "Lib/fnmatch.py", pyFns := ["fnmatch"]
    statement := "fnmatch(name, pat) on Linux: os.fspath(name)'s error, else os.fspath(pat)'s, else whether match(the normalized name) on re.compile(translate(the normalized pattern)) matched (a bytes pattern compiled from bytes), re.compile's and match's errors passing through."
    source := "Lib/fnmatch.py:22-39 (docstring: both case-normalized if the OS requires it, then fnmatchcase)", status := .proven
    prop := ``Fnmatch.FnmatchSpec, thm := some ``Fnmatch.fnmatchSpec_proven
    notes := fnScope ++ " FnmatchApi.lean. Wrong functions rejected on 3.15.2: the pattern normalized first (error order), the name not normalized (a PathLike name reaches match), the name normalized into the pattern." },
  { id := "textlibs-fnmatch-filter", pyFile := "Lib/fnmatch.py", pyFns := ["filter"]
    statement := "filter(names, pat) for either value of `os.path is posixpath` and any normcase: normcase(pat)'s error, re.compile(translate)'s, iter(names)'s TypeError; then the names whose test (match(name) on posix, match(normcase(name)) otherwise) is true, in order, when every test succeeds, followed by the iterator's own error if it raises at the end; else the first failing test's error."
    source := "Lib/fnmatch.py:53-67 (docstring: the elements of NAMES that match PAT)", status := .proven
    prop := ``Fnmatch.FilterSpec, thm := some ``Fnmatch.filterSpec_proven
    notes := fnScope ++ " FnmatchApi.lean keepLoop_all, keepLoop_err (induction on the names). Wrong functions rejected on 3.15.2: 'if not match(name)', result.insert(0, name), the normcase loop on posix (a PathLike name matched by its path)." },
  { id := "textlibs-fnmatch-filterfalse", pyFile := "Lib/fnmatch.py", pyFns := ["filterfalse"]
    statement := "filterfalse(names, pat) as filter, keeping the names whose test is false: on posix list(itertools.filterfalse(match, names)) (iter(names) when filterfalse is built), otherwise the loop testing match(normcase(name)) is None."
    source := "Lib/fnmatch.py:70-82 (docstring: the elements of NAMES that do not match PAT)", status := .proven
    prop := ``Fnmatch.FilterfalseSpec, thm := some ``Fnmatch.filterfalseSpec_proven
    notes := fnScope ++ " FnmatchApi.lean. Wrong functions rejected on 3.15.2: builtins filter for itertools.filterfalse, no normcase of the pattern, the normcase loop on posix." },
  { id := "textlibs-fnmatch-bracket-negation", pyFile := "Lib/fnmatch.py",
    pyFns := ["translate", "_translate", "_join_translated_parts"]
    statement := "A bracket that does not start with '!' ([seq], not [!seq]) is never translated to a negated set: translate('[' + seq + ']'), for every seq without ']' not starting with '!', is neither '(?s:.)\\z' nor a regex starting '(?s:[^'."
    source := "Lib/fnmatch.py:29-30 and Doc/library/fnmatch.rst:33-35 ('[seq] matches any character in seq'); Lib/test/test_fnmatch.py:155-163 (a reversed range matches nothing and the rest of the set stays)", status := .refuted
    prop := ``Fnmatch.BracketNotNegated, thm := some ``Fnmatch.bracketNotNegated_refuted
    bug := some "textlibs-fnmatch-range-removal-exposes-negation"
    notes := "FnmatchRefute.lean: translate('[b-a!]') is '(?s:.)\\z' (translate_bang_any) and translate('[b-a!x]') '(?s:[^x])\\z' (translate_bang_neg), both by decide +kernel on the mirror of the 3.15.2 body and both run on 3.15.2 and main: removing the leading empty range b-a leaves '!' first, and :169/:175-176 read it as negation. fnmatchcase('c', '[b-a!x]') is True and fnmatchcase('x', '[b-a!x]') False on both." }
]

def shlexObjEntries : List Entry := [
  { id := "textlibs-shlex-join-round-trip", pyFile := "Lib/shlex.py"
    pyFns := ["shlex.read_token", "shlex.__next__", "split", "join", "quote"]
    statement := "shlex.split(shlex.join(args)) == args, for every list of strings."
    source := "docs: shlex.join", status := .proven
    prop := ``JoinRoundTrip, thm := some ``joinRoundTrip_proven
    notes := "Walks the state machine over what quote writes: safe words, quoted text, the five-character form of a quote, and empty strings." },
  { id := "textlibs-shlex-quote-type", pyFile := "Lib/shlex.py", pyFns := ["quote"]
    statement := "quote raises TypeError for anything but a string."
    source := "the check at Lib/shlex.py:326", status := .refuted
    prop := ``QuoteRejectsNonStr, thm := some ``quoteRejectsNonStr_refuted
    bug := some "textlibs-shlex-quote-false-objects" },
  { id := "textlibs-shlex-stream-failure", pyFile := "Lib/shlex.py", pyFns := ["shlex.read_token"]
    statement := "A stream that raises stops the lexer with that exception."
    source := "invariant: failures pass through", status := .proven
    prop := ``StreamFailurePasses, thm := some ``streamFailurePasses_proven },
  { id := "textlibs-shlex-open-quote", pyFile := "Lib/shlex.py", pyFns := ["shlex.read_token"]
    statement := "An open quote at the end of the text raises ValueError, whatever was read."
    source := "Lib/shlex.py:183-189", status := .proven
    prop := ``OpenQuoteRaises, thm := some ``openQuoteRaises_proven },
  { id := "textlibs-shlex-read-token", pyFile := "Lib/shlex.py", pyFns := ["shlex.read_token"]
    statement := "read_token takes nextchar from _pushback_chars or read(1) (its error raised with the lexer unchanged), counts a newline, prints the debug>=3 trace, then runs one turn of its loop per state (None, ' ', quotes, escape, 'a'/'c', other) exactly as the source orders its tests, with each debug>=2 print, breaking with the token (None when empty and unquoted in POSIX mode; token cleared, then the debug>1 raw-token print) or continuing, and raising 'No closing quotation' / 'No escaped character' at EOF with the partial token, state and line left on the lexer."
    source := "Lib/shlex.py:131-275", status := .proven
    prop := ``ReadTokenObjSpec, thm := some ``readTokenObjSpec_proven
    notes := "ShlexStep.lean (DbgSpec, FinishSpec, StepSpec, DispSpec: every branch for any continuation, the lexer state returned on every path) and ShlexObjProps.lean witnesses run on 3.15.2. debug is any object (Dbg: >=, > and truth, each may raise); print succeeds (scope). Wrong functions rejected on 3.15.2 (seed 5, 3000 cases): token cleared before 'No closing quotation' (2938/3000), '>= 2' for '> 1' at the raw-token print (2978), trace at >= 4 (2974), token not cleared at the end (2261)." },
  { id := "textlibs-shlex-init", pyFile := "Lib/shlex.py", pyFns := ["shlex.__init__"]
    statement := "shlex() sets instream (StringIO of a str, the stream, or sys.stdin with infile None), eof, every setting, and word characters exactly: ASCII word characters, Latin-1 letters in POSIX mode, ~-./*?= with punctuation characters, minus the punctuation characters."
    source := "Lib/shlex.py:17-64", status := .proven
    prop := ``ShlexInitSpec, thm := some ``shlexInitSpec_proven
    notes := "ShlexObj.lean init; ShlexObjProps.lean. Wrong functions rejected on 3.15.2 (mutated shlex.py copies, difftest shlex area, seed 5, 3000 cases): infile kept when instream is None (2974/3000), True giving '();<>|' (2996), wordchars not filtered (2982), eof '' in POSIX mode (hangs)." },
  { id := "textlibs-shlex-push-token", pyFile := "Lib/shlex.py", pyFns := ["shlex.push_token"]
    statement := "push_token(t) tests debug >= 1 first (its error raised with nothing pushed), prints 'shlex: pushing token ' + repr(t) when true, then puts t at the front of pushback; with nothing printed, get_token then returns t and leaves the lexer as before the push."
    source := "Lib/shlex.py:70-74", status := .proven
    prop := ``PushTokenSpec, thm := some ``pushTokenSpec_proven
    notes := "debug is any object (Dbg). Wrong functions rejected on 3.15.2 (mutated shlex.py copies, difftest shlex area, seed 5, 3000 cases): never printing (2961/3000), 'popping' for 'pushing' (2961), threshold >= 2 (2991); earlier: append for appendleft, pushed twice, reversed token." },
  { id := "textlibs-shlex-push-source", pyFile := "Lib/shlex.py", pyFns := ["shlex.push_source"]
    statement := "push_source stacks (infile, instream, lineno), reads the new stream from line 1 and keeps everything else; then if debug: prints 'shlex: pushing to file ' + str(newfile) when newfile is not None, else 'shlex: pushing to stream ' + str(newstream), errors raised after the push; with debug false, pop_source then restores the lexer with state ' '."
    source := "Lib/shlex.py:76-88", status := .proven
    prop := ``PushSourceSpec, thm := some ``pushSourceSpec_proven
    notes := "str() of a StringIO is <_io.StringIO object> (the address is not modelled; the difftest writes it so). Wrong functions rejected on 3.15.2 (seed 5, 3000 cases): never printing (2930/3000), 'if newfile' for 'is not None' (2983, newfile ''); earlier: filestack.append, None newfile keeping infile, no StringIO for a str, state reset." },
  { id := "textlibs-shlex-pop-source", pyFile := "Lib/shlex.py", pyFns := ["shlex.pop_source"]
    statement := "pop_source raises close()'s error first, then IndexError on an empty stack, and otherwise restores the top (infile, instream, lineno); then if debug: prints 'shlex: popping to %s, line %d' of the restored stream and line (str()'s error or %d's digit-limit ValueError raised after the pop, state not reset), then sets state ' '."
    source := "Lib/shlex.py:90-97", status := .proven
    prop := ``PopSourceSpec, thm := some ``popSourceSpec_proven
    notes := "close() of a StringIO makes its later reads raise (Src.sio, Src.closed), so an empty stack leaves a closed stream. Wrong functions rejected on 3.15.2 (seed 5, 3000 cases): never printing (2981/3000), state reset before the print (2999, lineno 10**4300 raising after the pop); earlier: close() after popleft(), state kept, pop() for popleft()." },
  { id := "textlibs-shlex-get-token", pyFile := "Lib/shlex.py", pyFns := ["shlex.get_token"]
    statement := "get_token pops a pushed-back token first (then debug >= 1 prints 'shlex: popping token ' + repr); otherwise read_token's token, after inclusions through sourcehook and push_source while it equals source, and after pop_source while it equals eof with files stacked, then debug >= 1 prints 'shlex: token=' + repr(raw) (the token=EOF branch is unreachable); every error carries the object as it was."
    source := "Lib/shlex.py:99-129", status := .proven
    prop := ``GetTokenSpec, thm := some ``getTokenSpec_proven
    notes := "Scope: a hook does not re-enter the lexer. Wrong functions rejected on 3.15.2 (seed 5, 3000 cases): 'token=EOF' printed for every token (2886/3000), no 'popping token' print (2974), 'if' for 'while raw == self.eof' (2993; also the eofParenObj witness: POSIX, eof '(', two stacked sources, '('( gives None with the stack empty); earlier: spec ignored, pushback.pop(), read_token() after pop_source." },
  { id := "textlibs-shlex-quote", pyFile := "Lib/shlex.py", pyFns := ["quote"]
    statement := "quote gives '' for a false object (before the type check), TypeError for a true non-str, '' for '', the string itself when every character is in safe_chars (ASCII letters, digits, %+,-./:=@_), and otherwise the string in single quotes with each ' written '\"'\"'."
    source := "Lib/shlex.py:320-338", status := .proven
    prop := ``Shlex.QuoteSpec, thm := some ``Shlex.quoteSpec_proven
    notes := "safe_chars is stated as the source's literal list (safeChars). Wrong functions rejected on 3.15.2 (seed 5, 3000 cases): always quoting (2972/3000), Unicode letters as safe (2992), \\' for the replacement (2909)." },
  { id := "textlibs-shlex-join", pyFile := "Lib/shlex.py", pyFns := ["join"]
    statement := "join quotes each item of the iterable in order (quote's first error raised, then the iteration's), and joins the results with one space; for strings, split(join(args)) == args."
    source := "Lib/shlex.py:315-317", status := .proven
    prop := ``JoinSpec, thm := some ``joinSpec_proven
    notes := "The iterable is fallible (items, then a stop error); str.join lists the generator first. Wrong functions rejected on 3.15.2 (seed 5, 3000 cases): '\\n'.join (2885/3000); always-quoting and Unicode-safe quote fail through QuoteSpec." },
  { id := "textlibs-shlex-sourcehook", pyFile := "Lib/shlex.py", pyFns := ["shlex.sourcehook"]
    statement := "sourcehook drops the first and last characters of a name starting with a double quote, joins a relative name to the directory of a str infile, opens it, and returns the name and stream; None and '' raise as newfile[0] does."
    source := "docs: shlex.sourcehook", status := .proven
    prop := ``SourcehookSpec, thm := some ``sourcehookSpec_proven
    notes := "Composes the reviewed PxIsabsSpec, PxDirnameSpec and JoinLaw; open is opn. Wrong functions rejected on 3.15.2: newfile[1:] (2984/3000), join to infile (2990), startswith('\"') (2975), truthy infile (2991). Dropping the isabs test is equivalent (posixpath.join keeps an absolute second part)." },
  { id := "textlibs-shlex-error-leader", pyFile := "Lib/shlex.py", pyFns := ["shlex.error_leader"]
    statement := "error_leader formats '\"%s\", line %d: ' of the given or the lexer's infile and lineno, with str()'s error first, then %d's TypeError, int()'s error or the int-to-str limit."
    source := "docs: shlex.error_leader", status := .proven
    prop := ``ErrorLeaderSpec, thm := some ``errorLeaderSpec_proven
    notes := "A lineno that is not an int is given by what int() does (LArg.num); the int-to-str limit comes through the reviewed StrIntExact. Wrong functions rejected on 3.15.2: 'if not infile' (2974/3000), %s for lineno (2857), 'if not lineno' (2988)." },
  { id := "textlibs-shlex-next", pyFile := "Lib/shlex.py", pyFns := ["shlex.__next__"]
    statement := "__next__ raises get_token's error, StopIteration at a token equal to eof, and returns any other token."
    source := "Lib/shlex.py:298-302", status := .proven
    prop := ``ShlexNextSpec, thm := some ``shlexNextSpec_proven
    notes := "Wrong functions rejected on 3.15.2: 'token is None' (hangs in non-POSIX mode), 'not token' (2942/3000), 'token or None' (2942)." },
  { id := "textlibs-shlex-split", pyFile := "Lib/shlex.py", pyFns := ["split"]
    statement := "split(None) raises ValueError; otherwise split is list() of shlex(s, posix=posix) with whitespace_split on and commenters '' unless comments."
    source := "docs: shlex.split", status := .proven
    prop := ``ShlexSplitSpec, thm := some ``shlexSplitSpec_proven
    notes := "Wrong functions rejected on 3.15.2: no whitespace_split (2677/3000), comments flag negated (2916), posix forced (2900)." },
  { id := "textlibs-shlex-print-tokens", pyFile := "Lib/shlex.py", pyFns := ["_print_tokens"]
    statement := "_print_tokens prints 'Token: ' + repr(tok) for each token until get_token raises or returns a false token (None, or '' even mid-text in POSIX mode)."
    source := "Lib/shlex.py:341-343", status := .proven
    prop := ``PrintTokensSpec, thm := some ``printTokensSpec_proven
    notes := "print to sys.stdout assumed to succeed. Wrong functions rejected on 3.15.2: loop until eof (2992/3000), str for repr (2879), 'Token:' without the space (2879)." }
]

/-- Scope of the textwrap model (TextwrapFull.lean): attributes have their documented types; flags are
truth values, and `break_on_hyphens` also records `is True`; an unknown keyword's TypeError drops the
"Did you mean" suggestion. -/
def twScope : String :=
  "Scope: attributes of their documented types (flags as truth values; break_on_hyphens also records 'is True'); the 'Did you mean' suffix of unknown-keyword TypeErrors is not modelled. Difftest (difftest/textlibs_diff.py, textwrap area: TextWrapper methods with every keyword, module wrap/fill/shorten, dedent with str and failing objects, indent with fallible predicates): whole textlibs mix 17000/17000 on seeds 1, 2, 3."

/-- The call binding of the module functions (TextwrapCall.lean). -/
def twCall : String :=
  " Binding: bindArgs mirrors initialize_locals, too_many_positional, missing_arguments and format_missing (Python/ceval.c:1513-1613, 1616-1671, 1738-1984) for positional-or-keyword parameters, stated for every signature as BindArgs (bindArgs_proven), which the per-function statement instantiates. A text= keyword is Kw.other \"text\" with its value given separately (one value per name suffices: a second keyword of a name is refused before its value is used); a width= keyword is Kw.width. The 'Did you mean' suffix of an unexpected keyword is not rendered (~). Binding orders CPython 3.15.2 does not use, each refuted by a call run on 3.15.2 and an example in TextwrapCall.lean: the body before binding (shorten('a b', 5, text='x', max_lines=2)); the positional count before the keyword loop (dedent(' a', 1, text=1), wrap('a', 3, 4, text='x')); missing arguments before the keyword loop (dedent(foo=1)); all duplicates before any unknown keyword (indent('a', '> ', bogus=1, prefix='x')); **kwargs keywords counted as binding (shorten('a b', foo=1) is missing width). Difftest: textwrap.mod now calls wrap/fill/shorten(*pos, **kws) with text and width by keyword, missing, repeated or extra; dedent and indent cases carry a binding; whole textlibs mix 17000/17000 on seeds 91, 1, 2, 3; textwrap only 20000/20000 on seed 5."

/-- The `TextWrapper` methods and module functions of `Lib/textwrap.py` beyond `_wrap_chunks`, kept out of
`entries`'s literal. -/
def textwrapEntries : List Entry := [
  { id := "textlibs-textwrap-init-binds", pyFile := "Lib/textwrap.py", pyFns := ["TextWrapper.__init__"]
    statement := "TextWrapper(*pos, **kws) binds pos to width, initial_indent, subsequent_indent, expand_tabs, replace_whitespace, fix_sentence_endings, break_long_words, drop_whitespace, break_on_hyphens, tabsize in that order, max_lines and placeholder only by keyword; the first bad keyword in order is 'got multiple values' (self, or a parameter already bound) or 'unexpected keyword', then more than ten positional arguments is 'takes from 1 to 11 positional arguments but N were given' (keyword-only count included); else each attribute is its positional argument, keyword or default."
    source := "Lib/textwrap.py:112-137", status := .proven
    prop := ``InitBinds, thm := some ``initBinds_proven
    notes := twScope ++ " Binding mirrors initialize_locals and too_many_positional (Python/ceval.c:1616-1671, 1738-1984). Hypothesis: width/tabsize positional arguments are int and the indents str (documented types; PosTyped); flags may be any int, str or object. Wrong functions rejected on 3.15.2 (mutated textwrap.py copies, textwrap difftest 20000 cases): indents swapped in the signature (8768/9014), '*' dropped (8751/9014), default tabsize 4, default placeholder '...'." },
  { id := "textlibs-textwrap-init-stores", pyFile := "Lib/textwrap.py", pyFns := ["TextWrapper.__init__"]
    statement := "TextWrapper(**kws) (kws a dict, so names distinct): the first key naming no parameter decides, self being 'TextWrapper.__init__() got multiple values for argument 'self'' and any other name 'got an unexpected keyword argument'; with none, each of the twelve attributes is its keyword or its default."
    source := "Lib/textwrap.py:112-137", status := .proven
    prop := ``TwInitStores, thm := some ``twInitStores_proven
    notes := twScope ++ " construct = bindInit [] (TextwrapFull.lean), the same binding as InitBinds (keyword loop of Python/ceval.c:1803-1903, reached through slot_tp_init, Objects/typeobject.c:11280-11294, with self bound); TextwrapBind.lean. Kw.other cannot carry one of the twelve parameter names (proof field h : name ∉ twKwNames), so each keyword has one encoding. Hypothesis: distinct names (the ** dict invariant; a repeated name is refused at the call site before __init__). Run on 3.15.2: TextWrapper(self=1), TextWrapper(width=5, self=1) 'got multiple values for argument 'self''; TextWrapper(foo=1, self=1) 'unexpected keyword argument 'foo''. Wrong functions rejected: the previous construct (self as 'unexpected'), tabsize stored as 8, drop_whitespace negated, default placeholder ' ...', bool(break_on_hyphens) stored. Difftest textwrap.init (TextWrapper(*pos, **kws) with self=, unknown keys, keywords rebinding a positional, more than ten positionals; attributes compared): whole textlibs mix 17000/17000 on seeds 91, 1, 2." },
  { id := "textlibs-textwrap-munge", pyFile := "Lib/textwrap.py", pyFns := ["TextWrapper._munge_whitespace"]
    statement := "_munge_whitespace is str.expandtabs(tabsize) (with its C int and length OverflowErrors) when expand_tabs, then each of \\t\\n\\x0b\\x0c\\r and space made a space when replace_whitespace."
    source := "Lib/textwrap.py:143-154", status := .proven
    prop := ``MungeExact, thm := some ``mungeExact_proven
    notes := twScope ++ " expandtabs mirrors Objects/unicodeobject.c:11609-11682 (two passes). Wrong functions rejected on 3.15.2: expandtabs() without tabsize, translate before expandtabs, the replace_whitespace test negated, \\x0b left out of the table." },
  { id := "textlibs-textwrap-split", pyFile := "Lib/textwrap.py", pyFns := ["TextWrapper._split"]
    statement := "_split chunks spell the text, are non-empty and all or no whitespace, never two whitespace runs in a row; with break_on_hyphens not True they alternate, with it True non-whitespace is cut only next to a hyphen, and always after the hyphen of a letters-hyphen-letters compound."
    source := "Lib/textwrap.py:157-177", status := .proven
    prop := ``SplitChunks, thm := some ``splitChunks_proven
    notes := twScope ++ " The two regexes (wordsep_re, wordsep_simple_re, :77-104) are modelled as tokenizers (TextwrapFull.lean tokH/tokS); the difftest and exhaustive checks of all short strings over an edge alphabet (3.3M strings) agree with re. Wrong functions rejected on 3.15.2: truth value instead of 'is True', empty chunks kept, wordsep_simple_re always." },
  { id := "textlibs-textwrap-fix-sentences", pyFile := "Lib/textwrap.py", pyFns := ["TextWrapper._fix_sentence_endings"]
    statement := "_fix_sentence_endings turns chunk i into two spaces exactly when it is one space and chunk i-1 ends a sentence by sentence_end_re; nothing else changes."
    source := "Lib/textwrap.py:179-195", status := .proven
    prop := ``FixSentences, thm := some ``fixSentences_proven
    notes := twScope ++ " Wrong functions rejected on 3.15.2: no patsearch test, loop to len-2, [A-Za-z] in sentence_end_re, i += 3 after a fix." },
  { id := "textlibs-textwrap-split-chunks", pyFile := "Lib/textwrap.py", pyFns := ["TextWrapper._split_chunks", "TextWrapper._munge_whitespace", "TextWrapper._split"]
    statement := "_split_chunks is _split of the munged text, or the error of _munge_whitespace; with replace_whitespace its whitespace chunks are spaces."
    source := "Lib/textwrap.py:341-343", status := .proven
    prop := ``SplitChunksWhole, thm := some ``splitChunksWhole_proven
    notes := twScope ++ " Composed from MungeExact and SplitChunks. Wrong functions rejected on 3.15.2: no munging, list(text), _split(text.strip())." },
  { id := "textlibs-textwrap-wrap-whole", pyFile := "Lib/textwrap.py", pyFns := ["TextWrapper.wrap", "TextWrapper._split_chunks", "TextWrapper._fix_sentence_endings", "TextWrapper._wrap_chunks"]
    statement := "TextWrapper.wrap is _wrap_chunks of the (sentence-fixed) chunks, after munge errors; with indents at most width it returns lines that keep the munged text, obey max_lines and, with break_long_words and indents under width, fit."
    source := "Lib/textwrap.py:347-359", status := .proven
    prop := ``WrapWhole, thm := some ``wrapWhole_proven
    notes := twScope ++ " Composed from the _wrap_chunks theorems (textlibs-textwrap-succeeds, -errors, -keeps-text, -max-lines, -width-narrow). Wrong functions rejected on 3.15.2: fix test negated, _split instead of _split_chunks, chunks reversed." },
  { id := "textlibs-textwrap-fill-lines", pyFile := "Lib/textwrap.py", pyFns := ["TextWrapper.fill", "TextWrapper.wrap"]
    statement := "TextWrapper.fill is '\\n'.join of wrap, with its errors; with replace_whitespace and no newline in the indents or placeholder, no line holds a newline."
    source := "Lib/textwrap.py:361-368", status := .proven
    prop := ``FillLines, thm := some ``fillLines_proven
    notes := twScope ++ " The newline clause rests on wrapChunks_good: lines use only characters of the chunks, indents and placeholder. Wrong functions rejected on 3.15.2: ' '.join, a trailing newline, the first line only." },
  { id := "textlibs-textwrap-mod-wrap-fill", pyFile := "Lib/textwrap.py", pyFns := ["wrap", "fill", "TextWrapper.__init__", "TextWrapper.wrap", "TextWrapper.fill"]
    statement := "textwrap.wrap/fill(text, *wpos, **kws): the first keyword that is text or a second width is 'got multiple values', then more than two positional arguments is 'takes from 1 to 2', else the result is TextWrapper(width=W, **rest).wrap/fill(text) with W the positional width, the keyword or 70 and rest the other keywords in order; with no arguments the default wrapper of width 70; with only a width > 0 the lines fit, hold no newline and keep all non-whitespace text in order, or the text is too long after tab expansion."
    source := "Lib/textwrap.py:373-396", status := .proven
    prop := ``ModWrapFill, thm := some ``modWrapFill_proven
    notes := twScope ++ " Binding mirrors initialize_locals (Python/ceval.c:1738-1984); TextWrapper's own binding is textlibs-textwrap-init-binds. Wrong functions rejected on 3.15.2: width not passed, fill as ' '.join(wrap), kwargs dropped, wrap default width 80 (mutated copy: textwrap.mod 3034/3056), fill default width 80 (3036/3056)." },
  { id := "textlibs-textwrap-shorten", pyFile := "Lib/textwrap.py", pyFns := ["shorten", "TextWrapper.__init__", "TextWrapper.fill"]
    statement := "the body of shorten (the **kwargs dict has distinct keys, no width) is fill with max_lines=1 of ' '.join(text.strip().split()), after a max_lines key collides and TextWrapper.__init__ binds the keys (self is 'got multiple values', another unknown key 'unexpected keyword'); with no keywords: width <= 0 or < 5 is the ValueError, else the result fits in width, is the collapsed text when that fits, and otherwise keeps its words or ends with '[...]'."
    source := "Lib/textwrap.py:398-411", status := .proven
    prop := ``ShortenWhole, thm := some ``shortenWhole_proven
    notes := twScope ++ " str.strip/str.split are the StrSearch models; isspace there and in textwrap agree (isSpace_eq_uniSpace). Hypotheses: the collapsed text has at most PY_SSIZE_T_MAX characters (str invariant); kws is the **kwargs dict, so its names are distinct and none is width (bound by shorten's own signature, textlibs-textwrap-call-shorten). Wrong functions rejected on 3.15.2: no collapsing, max_lines=2, split(' '), placeholder '...'; TextWrapper(**kwargs) bound by unknown name only (shorten('a b', 5, self=1) is 'got multiple values for argument self')." },
  { id := "textlibs-textwrap-dedent", pyFile := "Lib/textwrap.py", pyFns := ["dedent"]
    statement := "dedent of a str cuts every line by the longest space/tab margin common to its non-blank lines and empties whitespace-only lines; an object whose split raises an exception with AttributeError or TypeError in its class's MRO (subclasses included) gives the 'expected str object' TypeError, any other exception passes through."
    source := "Lib/textwrap.py:416-444", status := .proven
    prop := ``DedentExact, thm := some ``dedentExact_proven
    notes := twScope ++ " Arguments are str or an object whose split('\\n') raises an exception given with its class's MRO (DArg); the except clause is PyErr_GivenExceptionMatches by MRO (Python/errors.c:338-366, Objects/typeobject.c:2944-2960). Wrong functions rejected on 3.15.2: except TypeError only (dedent(None)), an exact-class except (TypeError/AttributeError subclasses; textwrap.dedent 2010/2035), spaces only in the margin, blank lines kept, the margin loop without the l2 comparison." },
  { id := "textlibs-textwrap-split-exact", pyFile := "Lib/textwrap.py", pyFns := ["TextWrapper._split"]
    statement := "_split's chunks spell the text, are non-empty, and a cut falls between u and v (text = u ++ v) exactly where wordsep_re (break_on_hyphens is True) or wordsep_simple_re puts one: every whitespace edge, both sides of an em-dash run (two or more hyphens after word punctuation and before a word character), after a hyphen with two letters or letter-hyphen-letter before it and letter, optional hyphen, letter after it, and before a hyphen run that is an em-dash."
    source := "Lib/textwrap.py:157-177", status := .proven
    prop := ``SplitExact, thm := some ``splitExact_proven
    notes := twScope ++ " Regexes at Lib/textwrap.py:74-104 (tokH/tokS in TextwrapFull.lean); the cut predicates BndH/BndS are in TextwrapSplitExact.lean. The end-of-word alternative (:88-89) never changes the result (a mutated copy without it agrees on 20000 cases), so it has no separate clause. Wrong functions rejected on 3.15.2 (mutated copies): the em-dash split alternative removed (textwrap.tw 8430/9014), the em-dash word alternative removed (8411/9014); 'ab--cd' as one chunk fails the clause at u = 'ab'." },
  { id := "textlibs-textwrap-handle-long-exact", pyFile := "Lib/textwrap.py", pyFns := ["TextWrapper._handle_long_word"]
    statement := "_handle_long_word for every reversed_chunks, line, cur_len and width: with break_long_words and space_left > 0 the last chunk is cut at space_left, or with break_on_hyphens and a chunk longer than that just after the last hyphen before space_left when non-hyphens precede it, the piece appended to the line; else an empty line takes the whole chunk and a non-empty one is left alone; an empty reversed_chunks raises IndexError at [-1] or at pop()."
    source := "Lib/textwrap.py:197-230", status := .proven
    prop := ``HandleLongExact, thm := some ``handleLongExact_proven
    notes := twScope ++ " Mutating lists modelled as the returned pair (handleLongPy). Direct difftest of _handle_long_word (textwrap.hlw). Wrong functions rejected on 3.15.2 (mutated copies): always cut at space_left (textwrap.hlw 1000/1007, chunks 2841/2937), cut after any hyphen (hlw 1003/1007)." },
  { id := "textlibs-textwrap-wrap-chunks-exact", pyFile := "Lib/textwrap.py", pyFns := ["TextWrapper._wrap_chunks", "TextWrapper._handle_long_word"]
    statement := "_wrap_chunks step by step for every input: its two ValueErrors in order; each loop round drops a leading whitespace chunk only when lines exist, takes the chunks that fit, calls _handle_long_word for an over-long chunk, drops trailing whitespace; a line is kept and indented exactly as the source says; with max_lines reached, the placeholder goes on the current line after dropping chunks until it fits, else onto the previous line when it fits within width, else a new line of the stripped placeholder."
    source := "Lib/textwrap.py:238-339", status := .proven
    prop := ``WrapChunksExact, thm := some ``wrapChunksExact_proven
    notes := twScope ++ " WrapChecks, LoopStep, LineExact, HandleLongExact, PlaceExact in TextwrapChunksExact.lean. Wrong functions rejected on 3.15.2 (mutated copies): 'and lines' dropped at :284 (textwrap.chunks 2725/2937), always a bare placeholder line (the 'if lines' branch at :330-335 removed; chunks 2922/2937)." },
  { id := "textlibs-textwrap-indent", pyFile := "Lib/textwrap.py", pyFns := ["indent"]
    statement := "indent prefixes each line of text.splitlines(True) that is not all whitespace, or, with a predicate, each line it selects, calling it once per line in order and propagating its first exception with no later call."
    source := "Lib/textwrap.py:447-469", status := .proven
    prop := ``IndentExact, thm := some ``indentExact_proven
    notes := twScope ++ " The predicate is a fallible function of the line index and line returning the truth value of its result, so a raising __bool__ is one of its errors. Wrong functions rejected on 3.15.2: strip(' ') for isspace, split('\\n'), 'is True' on the predicate result, predicate(line.rstrip())." },
  { id := "textlibs-textwrap-call-shorten", pyFile := "Lib/textwrap.py", pyFns := ["shorten"]
    statement := "shorten(*pos, **kws) binds its call first, as initialize_locals does: the first keyword in order that rebinds text or width is 'shorten() got multiple values for argument', then more than two positional arguments is 'takes 2 positional arguments but N were given', then a missing text and/or width is 'missing N required positional argument(s)'; only then the body (textlibs-textwrap-shorten) runs, with text and width as bound and the other keywords as **kwargs in order."
    source := "Lib/textwrap.py:398-411", status := .proven
    prop := ``ShortenCall, thm := some ``shortenCall_proven
    notes := twScope ++ twCall ++ " Found by the seed-91 difftest: shorten(text, w, text=1, max_lines=..) is the binding's 'got multiple values for argument text', not the max_lines collision of the body." },
  { id := "textlibs-textwrap-call-wrap-fill", pyFile := "Lib/textwrap.py", pyFns := ["wrap", "fill"]
    statement := "wrap/fill(*pos, **kws) bind the call first: the first keyword that rebinds text or width is 'got multiple values', then more than two positional arguments is 'takes from 1 to 2', then a missing text; else TextWrapper(width=W, **rest).wrap/fill(T) with T and W as bound (W 70 by default) and rest the other keywords in order. With text positional the result is exactly modWrap/modFill (textlibs-textwrap-mod-wrap-fill)."
    source := "Lib/textwrap.py:373-396", status := .proven
    prop := ``WrapFillCall, thm := some ``wrapFillCall_proven
    notes := twScope ++ twCall },
  { id := "textlibs-textwrap-call-dedent", pyFile := "Lib/textwrap.py", pyFns := ["dedent"]
    statement := "dedent(*pos, **kws) binds the call first: the first keyword in order is 'got multiple values' when it is text and text is bound, 'unexpected keyword argument' when it is another name; then more than one positional argument is 'takes 1 positional argument but N were given', then a missing text; else the body (textlibs-textwrap-dedent) on the bound argument."
    source := "Lib/textwrap.py:416-444", status := .proven
    prop := ``DedentCall, thm := some ``dedentCall_proven
    notes := twScope ++ twCall },
  { id := "textlibs-textwrap-call-indent", pyFile := "Lib/textwrap.py", pyFns := ["indent"]
    statement := "indent(*pos, **kws) binds the call first: the first keyword in order that rebinds text, prefix or predicate is 'got multiple values', one naming no parameter 'unexpected keyword argument'; then more than three positional arguments is 'takes from 2 to 3', then a missing text and/or prefix; else the body (textlibs-textwrap-indent) with each argument bound by position or keyword and predicate None by default."
    source := "Lib/textwrap.py:447-469", status := .proven
    prop := ``IndentCall, thm := some ``indentCall_proven
    notes := twScope ++ twCall }
]

def strDiff : String :=
  "Difftest (difftest/textlibs_diff.py, string area: capwords on str and duck-typed split, default Template and subclasses with matches from the real re, fallible mappings, ChainMap keywords, raising __str__, _compile_pattern / __get__ / __init_subclass__ with a recording re.compile, Formatter with overridden methods and a fallible parse, parse() iterated by hand (fparselazy), format(*pos, **kw) with and without a format string; Template subclasses with custom delimiter, idpattern, braceidpattern, flags and pattern, including patterns lacking a group or with an extra one, and an _invalid that returns): whole textlibs mix 17000/17000 on seeds 1, 2, 3; string only 20000/20000 on seed 7."

def strTplScope : String :=
  "Scope: the Template methods are stated for every class state (TCls: any delimiter, idpattern, braceidpattern, flags; the compiled pattern the class holds after creation), the compiled pattern seen through its matches in order (Pat: span, whole text, and group(name) for the four names, each answer fallible, so a pattern lacking a group raises IndexError('no such group') where the body asks for it); the default class is also stated against the documented $-syntax (piecesD). Mapping values are any type with a fallible str(); the mapping a fallible __getitem__. " ++ strDiff

def strFmtScope : String :=
  "Scope: every method is stated for an arbitrary self (each method overridable) and arbitrary fallible builtins (str, repr, ascii, format, getattr, __getitem__); callbacks are functions of their arguments; parse results are 4-tuples of str/None as documented; used_args is kept as its distinct keys in insertion order. " ++ strDiff

/-- `Lib/string/__init__.py` (capwords, Template, Formatter). -/
def stringModEntries : List Entry := [
  { id := "textlibs-string-capwords", pyFile := "Lib/string/__init__.py", pyFns := ["capwords"]
    statement := "capwords(s, sep) for every str s and sep (None or str): '' as sep raises ValueError('empty separator'); otherwise the words of s.split(sep) are each str.capitalize'd in order and joined by sep, or by one space for None, the join raising OverflowError past PY_SSIZE_T_MAX; for any other object, its split(sep) is called (its exception propagates), a non-str item raises the descriptor TypeError of str.capitalize, and the items are joined the same way."
    source := "Lib/string/__init__.py:37-48", status := .proven
    prop := ``StringMod.CapwordsSpec, thm := some ``StringMod.capwordsSpec_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated copies of string/__init__.py, string area, 4000 cases): str.title (capwords 298/467), split(sep or ' ') (375/467), '' as joiner (444/467), item.capitalize() instead of str.capitalize (453/467). " ++ "Composes the reviewed str.split (StrSearch.strSplit), str.capitalize (CaseDocSpec) and _PyUnicode_JoinArray (JoinSpec, JoinErrors). " ++ strDiff },
  { id := "textlibs-string-template-get", pyFile := "Lib/string/__init__.py", pyFns := ["_TemplatePattern.__get__"]
    statement := "_TemplatePattern.__get__(instance, cls) for every cls._compile_pattern: cls None gives the descriptor and calls nothing; else what cls._compile_pattern() returns or raises, with its class effect; with the default _compile_pattern the compiled pattern is cached, so a later call returns it without re.compile or any change."
    source := "Lib/string/__init__.py:57-60", status := .proven
    prop := ``StringMod.TpGetSpec, thm := some ``StringMod.tpGetSpec_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated copies of string/__init__.py, string area, 4000 cases): 'instance is None' for 'cls is None' (tget 28/153), no None check (125/153), Template._compile_pattern for cls._compile_pattern (28/153). " ++ strTplScope },
  { id := "textlibs-string-init-subclass", pyFile := "Lib/string/__init__.py", pyFns := ["Template.__init_subclass__"]
    statement := "Template.__init_subclass__ for every super().__init_subclass__() and cls._compile_pattern: the super call first (its exception propagates, nothing compiled), then cls._compile_pattern() (its exception propagates, its class effect stays), returning None; with the default _compile_pattern a subclass without its own pattern ends with a compiled pattern and flags not None."
    source := "Lib/string/__init__.py:78-80", status := .proven
    prop := ``StringMod.InitSubclassSpec, thm := some ``StringMod.initSubclassSpec_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated copies of string/__init__.py, string area, 4000 cases): no super call (tinitsub 112/133), no _compile_pattern (43/133), compile before super (117/133). " ++ strTplScope },
  { id := "textlibs-string-compile-pattern", pyFile := "Lib/string/__init__.py", pyFns := ["Template._compile_pattern"]
    statement := "_compile_pattern for every class state and re.compile: an re.Pattern in the class's own __dict__ is returned with nothing called or changed; otherwise flags becomes re.IGNORECASE if None, then re.compile gets the own pattern object, or for the descriptor the verbose text built from re.escape(delimiter), idpattern and braceidpattern or idpattern, with flags | re.VERBOSE; success caches and returns the result; an exception propagates with flags already set."
    source := "Lib/string/__init__.py:83-109", status := .proven
    prop := ``StringMod.CompilePatternSpec, thm := some ``StringMod.compilePatternSpec_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated copies of string/__init__.py, string area, 4000 cases): flags not stored (tcompile 115/153), bid = idpattern (140/153), no re.escape (114/153), no caching (61/153), isinstance(re.Pattern) check dropped (113/153). " ++ strTplScope },
  { id := "textlibs-string-compile-default", pyFile := "Lib/string/__init__.py", pyFns := ["Template._compile_pattern"]
    statement := "For the default Template class, _compile_pattern calls re.compile with exactly the 3.15.2 pattern text and flags 66 (IGNORECASE | VERBOSE) and leaves the class with that pattern and flags re.IGNORECASE."
    source := "Lib/string/__init__.py:63-109", status := .proven
    prop := ``StringMod.CompileDefault, thm := some ``StringMod.compileDefault_proven
    notes := "Pattern text and flags (98 with the re.UNICODE bit re adds for str patterns; 66 as passed) checked on 3.15.2. " ++ strTplScope },
  { id := "textlibs-string-invalid", pyFile := "Lib/string/__init__.py", pyFns := ["Template._invalid"]
    statement := "_invalid(mo) for every template and match whose invalid group starts at i ≤ len(template): ValueError('Invalid placeholder in string: line L, col C') with (L, C) = (1, 1) for an empty prefix, else the number of str.splitlines line breaks before i plus one, and i minus the end of the last break (CRLF one break; \\v, \\f, \\x1c-\\x1e, \\x85, \\u2028, \\u2029 breaks), with eight runs checked on 3.15.2."
    source := "Lib/string/__init__.py:116-126", status := .proven
    prop := ``StringMod.InvalidSpec, thm := some ``StringMod.invalidSpec_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated copies of string/__init__.py, string area, 4000 cases): colno + 1 (tsub 419/571), lines by split('\\n') (555/571), lineno by count('\\n') (555/571). " ++ "lineColSpec is defined from the line-break ends (breakEnds), independent of the splitlines model; invalidLC_spec proves the mirror equal to it. " ++ strTplScope },
  { id := "textlibs-string-lookup", pyFile := "Lib/string/__init__.py", pyFns := ["Template.substitute", "Template.safe_substitute"]
    statement := "The mapping substitute and safe_substitute look names up in: with no positional mapping, the keyword dict (a missing name raises KeyError(name)); with a mapping and no keywords, the mapping's own __getitem__; with both, ChainMap(kws, mapping): keywords first, then the mapping, whose KeyError becomes KeyError(name) while any other exception propagates."
    source := "Lib/string/__init__.py:128-133", status := .proven
    prop := ``StringMod.LookupSpec, thm := some ``StringMod.lookupSpec_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated copies of string/__init__.py, string area, 4000 cases): ChainMap(mapping, kws) (tsub 570/571). " ++ strTplScope },
  { id := "textlibs-string-substitute", pyFile := "Lib/string/__init__.py", pyFns := ["Template.substitute", "Template.__init__"]
    statement := "Template(t).substitute(mapping, **kws) for every class state (any delimiter, idpattern, braceidpattern, flags, compiled pattern), every scan of that pattern, every self._invalid, mapping, keywords and t: the scan's exception for a refused t; else convert on each match in order (first exception wins): named = group('named') if a non-empty str, else group('braced') (each answer, IndexError included, propagating); a name gives str(lookup(name)); else group('escaped') not None gives the class's delimiter; else group('invalid') not None calls self._invalid(mo), whose return falls through to ValueError('Unrecognized named group in pattern', pattern), also raised when all four groups are None; the result is the text between matches with each match replaced. For the default class: the documented $-syntax reading (invalid '$' giving ValueError('Invalid placeholder in string: line L, col C')). Runs on 3.15.2: delimiter '%', a pattern whose match has all four groups None, idpattern '[a-z]*' ('' dropped by or), _invalid returning None."
    source := "Lib/string/__init__.py:111-146", status := .proven
    prop := ``StringMod.SubstituteExact, thm := some ``StringMod.substituteExact_proven
    notes := "SubstituteSpec (StringModTplGen.lean): subConvertSpec spells convert out over the group answers; subText is pattern.sub's result in closed form (List.mapM of convert, then the gaps); subWith_mapM proves the sub loop equal to it. The class delimiter, the scan and _invalid are arbitrary, so '$' for self.delimiter, the Unrecognized raise dropped, `is not None` for `or`, or _invalid's return not falling through each fail the statement, and TemplateClassInstances pins each on a 3.15.2 run. Mutated copies of string/__init__.py on 3.15.2 (string area, 6000 cases, seed 11): '$' for self.delimiter (tsub 877/882), the Unrecognized raise replaced by return '' (845/890), `is not None` for `or` (862/882), return self._invalid(mo) (851/882). Earlier, on 3.15.2 (mutated copies, string area, 4000 cases): ChainMap(mapping, kws) (tsub 570/571), braced before named (569/571), '$' for self.delimiter (568/571); for __init__: str(template) (541/571), template.strip() (471/571), last character dropped (325/571). " ++ "The documented $-syntax is piecesD (StringModTplProps), independent of the pattern scan scanD; subWith_scanD proves the sub loop equals the concatenation over it. " ++ strTplScope },
  { id := "textlibs-string-safe-substitute", pyFile := "Lib/string/__init__.py", pyFns := ["Template.safe_substitute", "Template.__init__"]
    statement := "Template(t).safe_substitute(mapping, **kws) for every class state, scan, mapping, keywords and t: as substitute, except that a KeyError from the lookup or from str() gives mo.group() (other exceptions propagate), an invalid match gives mo.group() with no _invalid call, and all four groups None raise ValueError('Unrecognized named group in pattern', pattern); the escaped group gives the class's delimiter. For the default class: the documented $-syntax reading. Runs on 3.15.2: delimiter '%', all groups None."
    source := "Lib/string/__init__.py:111-168", status := .proven
    prop := ``StringMod.SafeSubstituteExact, thm := some ``StringMod.safeSubstituteExact_proven
    notes := "SafeSubstituteSpec (StringModTplGen.lean) with safeConvertSpec and subText; '$' for self.delimiter, the Unrecognized raise dropped, or `is not None` for `or` fail it. Mutated copies of string/__init__.py on 3.15.2 (string area, 6000 cases, seed 11): '$' for self.delimiter (tsafe 864/871), the Unrecognized raise replaced by return mo.group() (850/872), `is not None` for `or` (846/871). Earlier, on 3.15.2 (mutated copies, string area, 4000 cases): except Exception (tsafe 582/585), invalid '$' to '' (388/585), str() outside the try (584/585). " ++ strTplScope },
  { id := "textlibs-string-is-valid", pyFile := "Lib/string/__init__.py", pyFns := ["Template.is_valid"]
    statement := "Template(t).is_valid() for every class state, scan and t, step by step: the scan's exception; else per match in order, group('invalid') not None returns False at once; else group('named'), group('braced'), group('escaped') in that order (and stops at the first not None), all None raising ValueError('Unrecognized named group in pattern', pattern); every group exception propagating; True after the last match. For the default class: True exactly when the documented $-syntax has no invalid '$'."
    source := "Lib/string/__init__.py:170-181", status := .proven
    prop := ``StringMod.IsValidExact, thm := some ``StringMod.isValidExact_proven
    notes := "IsValidSpec (StringModTplGen.lean). Mutated copies of string/__init__.py on 3.15.2 (string area, 6000 cases, seed 11): the Unrecognized raise replaced by pass (tvalid 413/416), the all-None test made before the invalid test (386/394). Earlier, Wrong functions rejected on 3.15.2 (mutated copies of string/__init__.py, string area, 4000 cases): continue on invalid (tvalid 204/307), unrecognized-group check dropped (305/307), braced test dropped (276/307). " ++ strTplScope },
  { id := "textlibs-string-get-identifiers", pyFile := "Lib/string/__init__.py", pyFns := ["Template.get_identifiers"]
    statement := "Template(t).get_identifiers() for every class state, scan and t, step by step: the scan's exception; else from ids = [] per match in order, named = group('named') if a non-empty str else group('braced'); a name not in ids is appended, one already there skipped; with no name, group('invalid') then group('escaped'), both None raising ValueError('Unrecognized named group in pattern', pattern), else skipped; every group exception propagating; ids after the last match. For the default class: the $name/${name} identifiers in order of first appearance, each once."
    source := "Lib/string/__init__.py:183-197", status := .proven
    prop := ``StringMod.GetIdentifiersExact, thm := some ``StringMod.getIdentifiersExact_proven
    notes := "GetIdentifiersSpec (StringModTplGen.lean). Mutated copies of string/__init__.py on 3.15.2 (string area, 6000 cases, seed 11): the elif raise replaced by pass (tids 409/414), `is not None` for `or` (400/406). Earlier, Wrong functions rejected on 3.15.2 (mutated copies of string/__init__.py, string area, 4000 cases): no dedup (tids 246/249), sorted (240/249), named only (194/249). " ++ strTplScope },
  { id := "textlibs-string-format-field", pyFile := "Lib/string/__init__.py", pyFns := ["Formatter.format_field"]
    statement := "Formatter().format('{0:' + spec + '}', v), for every builtins structure (format an arbitrary fallible function), argument and spec without braces, is format(args[0], spec), or the exception of reading args[0] or of format; in a subclass overriding format_field, the override is what runs, on the same object and spec."
    source := "Lib/string/__init__.py:281-282; string docs: format_field simply calls the global format() built-in, provided so that subclasses can override it", status := .proven
    prop := ``StringMod.FormatFieldSpec, thm := some ``StringMod.formatFieldSpec_proven
    notes := "The theorem runs the whole default Formatter (parse of the field, renumbering, get_field, the spec's own _vformat, check_unused_args) down to this body. Run on 3.15.2: Formatter().format('{0:>5}', 42) == format(42, '>5'), '{0:x}' of 255 is 'ff'; an overriding format_field gets (42, '>5'). Wrong bodies rejected (each differs for some B, and on 3.15.2): str(value) ('{0:x}' of 255), format(value, '') ('{0:>5}'), format(str(value), spec) ('{0:x}' raises). Difftest string.fvformat/fformat with and without the ff override, whose B.format is the PyObject_Format model. " ++ strFmtScope },
  { id := "textlibs-string-format", pyFile := "Lib/string/__init__.py", pyFns := ["Formatter.format"]
    statement := "Formatter.format(*pos, **kw) for every self and builtins: no positional argument raises TypeError(\"Formatter.format() missing 1 required positional argument: 'format_string'\") with nothing called (also with a format_string keyword: the parameter is positional-only); else one self.vformat(pos[0], tuple(pos[1:]), dict(kw)), every keyword (format_string included) in kwargs, its result or exception the call's; with Formatter's own vformat that is VformatExact's _vformat then check_unused_args."
    source := "Lib/string/__init__.py:209-210", status := .proven
    prop := ``StringMod.FormatSpec, thm := some ``StringMod.formatSpec_proven
    notes := "fFormatCall binds the call against the signature (positional-only format_string, *args, **kwargs). Runs on 3.15.2: format() and format(format_string='x') raise the TypeError; format('{format_string}', format_string='y') is 'y'. Difftest string.fformat calls f.format(*pos, **kw) with pos the format string and args, or args alone (nofs), and keywords that include format_string. Mutated copies of string/__init__.py on 3.15.2 (string area, 6000 cases, seed 11): format_string not positional-only (fformat 179/275), args and kwargs swapped (94/275), kwargs dropped (260/275). " ++ strFmtScope },
  { id := "textlibs-string-vformat", pyFile := "Lib/string/__init__.py", pyFns := ["Formatter.vformat"]
    statement := "Formatter.vformat for every self and input: one self._vformat(format_string, args, kwargs, set(), 2) with auto index 0 (its exception propagates), then one self.check_unused_args with the set it filled and the same args and kwargs (its exception propagates, its value dropped); returns the text."
    source := "Lib/string/__init__.py:212-216", status := .proven
    prop := ``StringMod.VformatExact, thm := some ``StringMod.vformatExact_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated copies of string/__init__.py, string area, 4000 cases): depth 1 (fvformat 446/457), check_unused_args not called (425/457), called with set() (443/457). " ++ strFmtScope },
  { id := "textlibs-string-vformat-loop", pyFile := "Lib/string/__init__.py", pyFns := ["Formatter._vformat"]
    statement := "Formatter._vformat for every self and input, step by step: below depth 0 ValueError('Max string recursion exceeded') with no parse; else one self.parse call, whose items are consumed in order: literal text appended; for a field, the first part of formatter_field_name_split (an int for Unicode decimal digits, ValueError past PY_SSIZE_T_MAX), the numbering ValueErrors and str(index) prefix, self.get_field, the key added to used_args, self.convert_field, self._vformat of the spec at depth-1, self.format_field, each exception at once; the iteration's own exception after the last item; else the joined text."
    source := "Lib/string/__init__.py:218-270", status := .proven
    prop := ``StringMod.VformatIExact, thm := some ``StringMod.vformatIExact_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated copies of string/__init__.py, string area, 4000 cases): auto index += 2 (fvformat 439/457), 'is not False' for truthiness (302/457), depth not decremented (436/457), literal dropped before a field (447/457), field_name added to used_args (454/457). " ++ "firstKey is stated over toDecimalDigit and the decimal value; fnsFirst_spec proves the formatter_field_name_split first part equal to it (firstKey_instances checked on 3.15.2). " ++ strFmtScope },
  { id := "textlibs-string-get-value", pyFile := "Lib/string/__init__.py", pyFns := ["Formatter.get_value"]
    statement := "Formatter.get_value(key, args, kwargs) for every input: an int key is args[key], a str key kwargs[key], through the objects' own __getitem__ (IndexError('tuple index out of range'), KeyError(key) and any other exception propagating)."
    source := "Lib/string/__init__.py:272-276", status := .proven
    prop := ``StringMod.GetValueSpec, thm := some ``StringMod.getValueSpec_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated copies of string/__init__.py, string area, 4000 cases): '' past the end of args (fgetfield 193/234), kwargs.get (177/234), args[-key-1] (195/234). " ++ strFmtScope },
  { id := "textlibs-string-convert-field", pyFile := "Lib/string/__init__.py", pyFns := ["Formatter.convert_field"]
    statement := "Formatter.convert_field(value, conversion) for every value and conversion: None returns value; 's', 'r', 'a' return str(value), repr(value), ascii(value) (their exception propagates); any other str raises ValueError('Unknown conversion specifier ' + conversion) with the raw text."
    source := "Lib/string/__init__.py:284-294", status := .proven
    prop := ``StringMod.ConvertFieldSpec, thm := some ``StringMod.convertFieldSpec_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated copies of string/__init__.py, string area, 4000 cases): 's' gives repr (fconv 227/237), unknown returns the value (106/237), {0!r} in the message (106/237). " ++ strFmtScope },
  { id := "textlibs-string-parse", pyFile := "Lib/string/__init__.py", pyFns := ["Formatter.parse"]
    statement := "Formatter.parse(format_string): None or a non-str raises TypeError('expected str, got <type>') at the call; for a str, a lazy iterator whose run is the unique ParseIter run: each next is MarkupIterator_next on what is left, yielding its item (formatteriter_next), or ending with StopIteration or its exception, so every item before a parse error is yielded first ('{0.x}{' yields ('', '0.x', '', None) then raises ValueError(\"Single '{' encountered in format string\"), run on 3.15.2); every item is (literal, None, None, None) or (literal, name, spec, conversion) with conversion None or one character; list() of it is the whole formatter_parser run."
    source := "Lib/string/__init__.py:296-305", status := .proven
    prop := ``StringMod.ParseLazySpec, thm := some ``StringMod.parseLazySpec_proven
    notes := "StringModFmtGen.lean: markupNext_len (each step consumes input, through parseField_len, fieldNameScan_len, specScan_len) gives parserRun_iter; parseIter_unique. An eager list() (an error run with no items) is not the ParseIter run of '{0.x}{'. Difftest string.fparselazy iterates parse() by hand and compares the items and the stopping exception. Mutated copies of string/__init__.py on 3.15.2 (string area, 6000 cases, seed 11): list(_string.formatter_parser(format_string)) (fparselazy 132/315, fvformat 529/582). Earlier, Wrong functions rejected on 3.15.2 (mutated copies of string/__init__.py, string area, 4000 cases): eager list() (fvformat 422/457), str(format_string) (fparse 245/251), empty items filtered (fvformat 422/457). " ++ "The parser itself is the unicode_format.h model (markupNext, formatterParser), difftested by unicodeobj fmt_parser. " ++ strFmtScope },
  { id := "textlibs-string-get-field", pyFile := "Lib/string/__init__.py", pyFns := ["Formatter.get_field"]
    statement := "Formatter.get_field(field_name, args, kwargs) for every self, builtins and input: the first part (firstKey: '' when empty, an int for Unicode decimal digits, ValueError('Too many decimal digits in format string') past PY_SSIZE_T_MAX even before other characters, else the str) before any call; one self.get_value(first, args, kwargs); then for each (is_attr, i) the rest's iterator yields (its unique NameIter run: (True, name) for .name, (False, n) for [digits], (False, key) for [key]), obj = getattr(obj, i) if is_attr else obj[i], in order, the first exception ending the call; then the iterator's own exception if it ended with one ('0.a.' raises getattr's AttributeError, '0.real.' ValueError('Empty attribute in format string') after getattr, run on 3.15.2); else (obj, first)."
    source := "Lib/string/__init__.py:307-323", status := .proven
    prop := ``StringMod.GetFieldWalkSpec, thm := some ``StringMod.getFieldWalkSpec_proven
    notes := "GetFieldWalkSpec (StringModFmtGen.lean) states the loop as a List.foldlM of getattr/[] over the iterator's steps, not through walkRest; walkRest_iter proves the mirror equal (fieldNameNext_len: each step consumes input). Swapping getattr and [] fails it ('[0].real' walks [(False, 0), (True, 'real')]). Mutated copies of string/__init__.py on 3.15.2 (string area, 6000 cases, seed 11): is_attr inverted (fgetfield 192/289, fvformat 486/582). Earlier, Wrong functions rejected on 3.15.2 (mutated copies of string/__init__.py, string area, 4000 cases): is_attr inverted (fgetfield 163/234), returns field_name (202/234), get_value(str(first)) (80/234). " ++ "The iterator steps are the unicode_format.h model (fieldNameNext), difftested by unicodeobj fmt_fieldsplit. " ++ strFmtScope }
]

def reModEntries : List Entry := [
  { id := "textlibs-re-mod-prefixmatch", pyFile := "Lib/re/__init__.py", pyFns := ["prefixmatch"]
    statement := "prefixmatch(pattern, string, flags=0) binds its arguments as CPython does (unexpected, multiple, too many, missing, in that order), leaves the caches unchanged on a binding error, and otherwise is _compile(pattern, flags) (flags the int 0 when not passed) followed by the method prefixmatch with exactly string, the method's outcome returned with the cache state _compile left."
    source := "Lib/re/__init__.py:163-166", status := .proven
    prop := ``Mod.PrefixmatchLaw, thm := some ``Mod.prefixmatchLaw_proven
    notes := "ReModuleFns.lean OneShotSpec over oneShot (ReModule.lean); bindArgs mirrors Python/ceval.c:1738-1984 (BindLaw, ReModuleBind.lean), compileM mirrors :332-374 (CompileLaw, ReModuleCompile.lean). re.match is the same object (:169), so its errors name prefixmatch(). Scope: the SRE engine is out of scope; the Pattern method is a callback call(o, name, args) that may raise, and _compiler.compile a fallible callback Env.cc. Patterns are compared by identity (PObj id); a flags object carries its identity, hash, truth and & result, and its __eq__ is the fallible callback Env.feq. Difftest re.mod (difftest/textlibs_diff.py ReMod: re.Pattern and re._compiler.compile replaced by recording fakes, _MAXCACHE/_MAXCACHE2 set to 0-512, flags objects with raising __eq__/__hash__ and colliding hashes, warnings ignored, errors, a raising showwarning that reports category and file, or one that calls re.purge()): whole textlibs mix 17000/17000 on seeds 1, 2, 3. Wrong functions rejected on 3.15.2 (mutated copies of Lib/re first on PYTHONPATH in a subprocess with a timeout, difftest TEXTLIBS_ONLY=re RE_MOD=1 seed 11; unmutated copy all agree): the method search (1268/1500), flags dropped to 0 (1289/1500), default flags=2 (1391/1500), an extra *args parameter (1447/1500)." },
  { id := "textlibs-re-mod-fullmatch", pyFile := "Lib/re/__init__.py", pyFns := ["fullmatch"]
    statement := "fullmatch(pattern, string, flags=0) binds its arguments as CPython does (unexpected, multiple, too many, missing, in that order), leaves the caches unchanged on a binding error, and otherwise is _compile(pattern, flags) (flags the int 0 when not passed) followed by the method fullmatch with exactly string, the method's outcome returned with the cache state _compile left."
    source := "Lib/re/__init__.py:171-174", status := .proven
    prop := ``Mod.FullmatchLaw, thm := some ``Mod.fullmatchLaw_proven
    notes := "ReModuleFns.lean OneShotSpec over oneShot (ReModule.lean); bindArgs mirrors Python/ceval.c:1738-1984 (BindLaw, ReModuleBind.lean), compileM mirrors :332-374 (CompileLaw, ReModuleCompile.lean). Scope: the SRE engine is out of scope; the Pattern method is a callback call(o, name, args) that may raise, and _compiler.compile a fallible callback Env.cc. Patterns are compared by identity (PObj id); a flags object carries its identity, hash, truth and & result, and its __eq__ is the fallible callback Env.feq. Difftest re.mod (difftest/textlibs_diff.py ReMod: re.Pattern and re._compiler.compile replaced by recording fakes, _MAXCACHE/_MAXCACHE2 set to 0-512, flags objects with raising __eq__/__hash__ and colliding hashes, warnings ignored, errors, a raising showwarning that reports category and file, or one that calls re.purge()): whole textlibs mix 17000/17000 on seeds 1, 2, 3. Wrong functions rejected on 3.15.2 (mutated copies of Lib/re first on PYTHONPATH in a subprocess with a timeout, difftest TEXTLIBS_ONLY=re RE_MOD=1 seed 11; unmutated copy all agree): the method search (1419/1500), flags dropped to 0 (1416/1500), default flags=2 (1469/1500), an extra *args parameter (1486/1500)." },
  { id := "textlibs-re-mod-search", pyFile := "Lib/re/__init__.py", pyFns := ["search"]
    statement := "search(pattern, string, flags=0) binds its arguments as CPython does (unexpected, multiple, too many, missing, in that order), leaves the caches unchanged on a binding error, and otherwise is _compile(pattern, flags) (flags the int 0 when not passed) followed by the method search with exactly string, the method's outcome returned with the cache state _compile left."
    source := "Lib/re/__init__.py:176-179", status := .proven
    prop := ``Mod.SearchLaw, thm := some ``Mod.searchLaw_proven
    notes := "ReModuleFns.lean OneShotSpec over oneShot (ReModule.lean); bindArgs mirrors Python/ceval.c:1738-1984 (BindLaw, ReModuleBind.lean), compileM mirrors :332-374 (CompileLaw, ReModuleCompile.lean). Scope: the SRE engine is out of scope; the Pattern method is a callback call(o, name, args) that may raise, and _compiler.compile a fallible callback Env.cc. Patterns are compared by identity (PObj id); a flags object carries its identity, hash, truth and & result, and its __eq__ is the fallible callback Env.feq. Difftest re.mod (difftest/textlibs_diff.py ReMod: re.Pattern and re._compiler.compile replaced by recording fakes, _MAXCACHE/_MAXCACHE2 set to 0-512, flags objects with raising __eq__/__hash__ and colliding hashes, warnings ignored, errors, a raising showwarning that reports category and file, or one that calls re.purge()): whole textlibs mix 17000/17000 on seeds 1, 2, 3. Wrong functions rejected on 3.15.2 (mutated copies of Lib/re first on PYTHONPATH in a subprocess with a timeout, difftest TEXTLIBS_ONLY=re RE_MOD=1 seed 11; unmutated copy all agree): the method prefixmatch (1423/1500), flags dropped to 0 (1428/1500), default flags=2 (1479/1500), an extra *args parameter (1484/1500)." },
  { id := "textlibs-re-mod-findall", pyFile := "Lib/re/__init__.py", pyFns := ["findall"]
    statement := "findall(pattern, string, flags=0) binds its arguments as CPython does (unexpected, multiple, too many, missing, in that order), leaves the caches unchanged on a binding error, and otherwise is _compile(pattern, flags) (flags the int 0 when not passed) followed by the method findall with exactly string, the method's outcome returned with the cache state _compile left."
    source := "Lib/re/__init__.py:272-280", status := .proven
    prop := ``Mod.FindallLaw, thm := some ``Mod.findallLaw_proven
    notes := "ReModuleFns.lean OneShotSpec over oneShot (ReModule.lean); bindArgs mirrors Python/ceval.c:1738-1984 (BindLaw, ReModuleBind.lean), compileM mirrors :332-374 (CompileLaw, ReModuleCompile.lean). Scope: the SRE engine is out of scope; the Pattern method is a callback call(o, name, args) that may raise, and _compiler.compile a fallible callback Env.cc. Patterns are compared by identity (PObj id); a flags object carries its identity, hash, truth and & result, and its __eq__ is the fallible callback Env.feq. Difftest re.mod (difftest/textlibs_diff.py ReMod: re.Pattern and re._compiler.compile replaced by recording fakes, _MAXCACHE/_MAXCACHE2 set to 0-512, flags objects with raising __eq__/__hash__ and colliding hashes, warnings ignored, errors, a raising showwarning that reports category and file, or one that calls re.purge()): whole textlibs mix 17000/17000 on seeds 1, 2, 3. Wrong functions rejected on 3.15.2 (mutated copies of Lib/re first on PYTHONPATH in a subprocess with a timeout, difftest TEXTLIBS_ONLY=re RE_MOD=1 seed 11; unmutated copy all agree): the method search (1424/1500), flags dropped to 0 (1435/1500), default flags=2 (1466/1500), an extra *args parameter (1483/1500)." },
  { id := "textlibs-re-mod-finditer", pyFile := "Lib/re/__init__.py", pyFns := ["finditer"]
    statement := "finditer(pattern, string, flags=0) binds its arguments as CPython does (unexpected, multiple, too many, missing, in that order), leaves the caches unchanged on a binding error, and otherwise is _compile(pattern, flags) (flags the int 0 when not passed) followed by the method finditer with exactly string, the method's outcome returned with the cache state _compile left."
    source := "Lib/re/__init__.py:282-287", status := .proven
    prop := ``Mod.FinditerLaw, thm := some ``Mod.finditerLaw_proven
    notes := "ReModuleFns.lean OneShotSpec over oneShot (ReModule.lean); bindArgs mirrors Python/ceval.c:1738-1984 (BindLaw, ReModuleBind.lean), compileM mirrors :332-374 (CompileLaw, ReModuleCompile.lean). Scope: the SRE engine is out of scope; the Pattern method is a callback call(o, name, args) that may raise, and _compiler.compile a fallible callback Env.cc. Patterns are compared by identity (PObj id); a flags object carries its identity, hash, truth and & result, and its __eq__ is the fallible callback Env.feq. Difftest re.mod (difftest/textlibs_diff.py ReMod: re.Pattern and re._compiler.compile replaced by recording fakes, _MAXCACHE/_MAXCACHE2 set to 0-512, flags objects with raising __eq__/__hash__ and colliding hashes, warnings ignored, errors, a raising showwarning that reports category and file, or one that calls re.purge()): whole textlibs mix 17000/17000 on seeds 1, 2, 3. Wrong functions rejected on 3.15.2 (mutated copies of Lib/re first on PYTHONPATH in a subprocess with a timeout, difftest TEXTLIBS_ONLY=re RE_MOD=1 seed 11; unmutated copy all agree): the method search (1412/1500), flags dropped to 0 (1430/1500), default flags=2 (1458/1500), an extra *args parameter (1484/1500)." },
  { id := "textlibs-re-mod-sub", pyFile := "Lib/re/__init__.py", pyFns := ["sub"]
    statement := "sub(pattern, repl, string, *args, count=_zero_sentinel, flags=_zero_sentinel) binds as CPython does; with extra positional arguments a passed keyword count is a TypeError, the first extra is count, a second is flags (a passed keyword flags is a TypeError), a third is the 'takes from 3 to 5' TypeError, then exactly one call warnings.warn(\"'count' is passed as positional argument\", DeprecationWarning, stacklevel=2) runs, which may raise and may change the module state; a value counts as passed unless it is _zero_sentinel itself. Then _compile(pattern, flags), flags the int 0 for _zero_sentinel, and the method sub with exactly (repl, string, count) from the state _compile left, the method free to change the state (Pattern.sub calls re._compile_template). Every TypeError before the warning leaves the caches unchanged."
    source := "Lib/re/__init__.py:185-210", status := .proven
    prop := ``Mod.SubLaw, thm := some ``Mod.subLaw_proven
    notes := "ReModuleFns.lean ShuffleLaw (shuffle, the *args block) and SubSpec over subLike; warn is a callback for warnings.warn that receives (message, category, stacklevel) and may raise and change the module state, and call (Pattern.sub/subn) may change the state too. Concrete: with the warnings filter 'always' and a showwarning that raises, the warning names DeprecationWarning and points at the caller's file (stacklevel 2) on 3.15.2. Scope: the SRE engine is out of scope; the Pattern method is a callback call(o, name, args) that may raise, and _compiler.compile a fallible callback Env.cc. Patterns are compared by identity (PObj id); a flags object carries its identity, hash, truth and & result, and its __eq__ is the fallible callback Env.feq. Difftest re.mod (difftest/textlibs_diff.py ReMod: re.Pattern and re._compiler.compile replaced by recording fakes, _MAXCACHE/_MAXCACHE2 set to 0-512, flags objects with raising __eq__/__hash__ and colliding hashes, warnings ignored, errors, a raising showwarning that reports category and file, or one that calls re.purge()): whole textlibs mix 17000/17000 on seeds 1, 2, 3. Wrong functions rejected on 3.15.2 (mutated copies of Lib/re first on PYTHONPATH in a subprocess with a timeout, difftest TEXTLIBS_ONLY=re RE_MOD=1 seed 11; unmutated copy all agree): PendingDeprecationWarning for DeprecationWarning (1397/1500, all three functions mutated together), stacklevel=1 (1451/1500), repl and string swapped in the call (1826/2000), the multiple-values check for flags removed (1991/2000), 4 + len(args) in the takes-from message (1986/2000), another warning text (1928/2000), != for is not (1993/2000)." },
  { id := "textlibs-re-mod-subn", pyFile := "Lib/re/__init__.py", pyFns := ["subn"]
    statement := "subn(pattern, repl, string, *args, count=_zero_sentinel, flags=_zero_sentinel) binds as CPython does; with extra positional arguments a passed keyword count is a TypeError, the first extra is count, a second is flags (a passed keyword flags is a TypeError), a third is the 'takes from 3 to 5' TypeError, then exactly one call warnings.warn(\"'count' is passed as positional argument\", DeprecationWarning, stacklevel=2) runs, which may raise and may change the module state; a value counts as passed unless it is _zero_sentinel itself. Then _compile(pattern, flags), flags the int 0 for _zero_sentinel, and the method subn with exactly (repl, string, count) from the state _compile left, the method free to change the state (Pattern.subn calls re._compile_template). Every TypeError before the warning leaves the caches unchanged."
    source := "Lib/re/__init__.py:213-240", status := .proven
    prop := ``Mod.SubnLaw, thm := some ``Mod.subnLaw_proven
    notes := "ReModuleFns.lean ShuffleLaw (shuffle, the *args block) and SubSpec over subLike; warn is a callback for warnings.warn that receives (message, category, stacklevel) and may raise and change the module state, and call (Pattern.sub/subn) may change the state too. Concrete: with the warnings filter 'always' and a showwarning that raises, the warning names DeprecationWarning and points at the caller's file (stacklevel 2) on 3.15.2. Scope: the SRE engine is out of scope; the Pattern method is a callback call(o, name, args) that may raise, and _compiler.compile a fallible callback Env.cc. Patterns are compared by identity (PObj id); a flags object carries its identity, hash, truth and & result, and its __eq__ is the fallible callback Env.feq. Difftest re.mod (difftest/textlibs_diff.py ReMod: re.Pattern and re._compiler.compile replaced by recording fakes, _MAXCACHE/_MAXCACHE2 set to 0-512, flags objects with raising __eq__/__hash__ and colliding hashes, warnings ignored, errors, a raising showwarning that reports category and file, or one that calls re.purge()): whole textlibs mix 17000/17000 on seeds 1, 2, 3. Wrong functions rejected on 3.15.2 (mutated copies of Lib/re first on PYTHONPATH in a subprocess with a timeout, difftest TEXTLIBS_ONLY=re RE_MOD=1 seed 11; unmutated copy all agree): PendingDeprecationWarning for DeprecationWarning (1397/1500, all three functions mutated together), stacklevel=1 (1451/1500), repl and string swapped in the call (1899/2000), the multiple-values check for flags removed (1994/2000), 4 + len(args) in the takes-from message (1995/2000), another warning text (1963/2000), != for is not (1996/2000)." },
  { id := "textlibs-re-mod-split", pyFile := "Lib/re/__init__.py", pyFns := ["split"]
    statement := "split(pattern, string, *args, maxsplit=_zero_sentinel, flags=_zero_sentinel) binds as CPython does; with extra positional arguments a passed keyword maxsplit is a TypeError, the first extra is maxsplit, a second is flags (a passed keyword flags is a TypeError), a third is the 'takes from 2 to 4' TypeError, then exactly one call warnings.warn(\"'maxsplit' is passed as positional argument\", DeprecationWarning, stacklevel=2) runs, which may raise and may change the module state; a value counts as passed unless it is _zero_sentinel itself. Then _compile(pattern, flags), flags the int 0 for _zero_sentinel, and the method split with exactly (string, maxsplit). Every TypeError before the warning leaves the caches unchanged."
    source := "Lib/re/__init__.py:243-269", status := .proven
    prop := ``Mod.SplitLaw, thm := some ``Mod.splitLaw_proven
    notes := "ReModuleFns.lean ShuffleLaw (shuffle, the *args block) and SplitLaw over split; warn is a callback for warnings.warn that receives (message, category, stacklevel) and may raise and change the module state. Concrete: with the warnings filter 'always' and a showwarning that raises, the warning names DeprecationWarning and points at the caller's file (stacklevel 2) on 3.15.2. Scope: the SRE engine is out of scope; the Pattern method is a callback call(o, name, args) that may raise, and _compiler.compile a fallible callback Env.cc. Patterns are compared by identity (PObj id); a flags object carries its identity, hash, truth and & result, and its __eq__ is the fallible callback Env.feq. Difftest re.mod (difftest/textlibs_diff.py ReMod: re.Pattern and re._compiler.compile replaced by recording fakes, _MAXCACHE/_MAXCACHE2 set to 0-512, flags objects with raising __eq__/__hash__ and colliding hashes, warnings ignored, errors, a raising showwarning that reports category and file, or one that calls re.purge()): whole textlibs mix 17000/17000 on seeds 1, 2, 3. Wrong functions rejected on 3.15.2 (mutated copies of Lib/re first on PYTHONPATH in a subprocess with a timeout, difftest TEXTLIBS_ONLY=re RE_MOD=1 seed 11; unmutated copy all agree): PendingDeprecationWarning for DeprecationWarning (1397/1500, all three functions mutated together), stacklevel=1 (1451/1500), maxsplit dropped to 0 in the call (1911/2000), the multiple-values check for flags removed (1996/2000), 3 + len(args) in the takes-from message (1993/2000), another warning text (1962/2000), != for is not (1998/2000)." },
  { id := "textlibs-re-mod-compile", pyFile := "Lib/re/__init__.py", pyFns := ["compile"]
    statement := "compile(pattern, flags=0) binds as CPython does, leaving the caches unchanged on a binding error, and otherwise is exactly _compile(pattern, flags) with flags the int 0 when not passed, whose every path CompileLaw states."
    source := "Lib/re/__init__.py:289-291", status := .proven
    prop := ``Mod.CompileFnLaw, thm := some ``Mod.compileFnLaw_proven
    notes := "ReModuleFns.lean over compileF. Scope: the SRE engine is out of scope; the Pattern method is a callback call(o, name, args) that may raise, and _compiler.compile a fallible callback Env.cc. Patterns are compared by identity (PObj id); a flags object carries its identity, hash, truth and & result, and its __eq__ is the fallible callback Env.feq. Difftest re.mod (difftest/textlibs_diff.py ReMod: re.Pattern and re._compiler.compile replaced by recording fakes, _MAXCACHE/_MAXCACHE2 set to 0-512, flags objects with raising __eq__/__hash__ and colliding hashes, warnings ignored, errors, a raising showwarning that reports category and file, or one that calls re.purge()): whole textlibs mix 17000/17000 on seeds 1, 2, 3. Wrong functions rejected on 3.15.2 (mutated copies of Lib/re first on PYTHONPATH in a subprocess with a timeout, difftest TEXTLIBS_ONLY=re RE_MOD=1 seed 11; unmutated copy all agree): an extra *args parameter (1902/2000), default flags=2 (1885/2000), flags or 0 (1941/2000)." },
  { id := "textlibs-re-mod-compile-cache", pyFile := "Lib/re/__init__.py", pyFns := ["_compile"]
    statement := "_compile(pattern, flags) with its two caches as CPython's dict hash tables, for any cache state: a RegexFlag becomes its value; _cache2[key] hashes the key tuple (type(pattern), pattern, flags) item by item (a TypeError becomes the dict's 'cannot use 'tuple' as a dict key') and scans the slots of the probe sequence of the hash (slot hash & mask, then (slot*5 + (hash >> 5n) + 1) & mask) in order: an empty slot is a miss, a DKIX_DUMMY is passed, an entry with the same stored hash is compared (classes by identity, patterns by characters, flags by identity, int by value, else the flags' fallible __eq__); a hit returns with nothing changed, a raising comparison propagates unless it is a KeyError (except KeyError); then _cache.pop(key, None) (no hash when empty; its exception propagates; a hit's slot becomes DKIX_DUMMY and it is re-stored); on a miss a compiled pattern with true flags is ValueError and without is returned, a non-string is TypeError, otherwise _compiler.compile (its exception propagates), DEBUG returns uncached; at _MAXCACHE (_MAXCACHE2) the eviction del d[next(iter(d))] looks up the oldest key by its stored hash along the probe sequence, comparing every earlier entry of that hash (StopIteration, RuntimeError, KeyError caught; any other exception propagates; an earlier entry comparing equal is the one deleted); _cache[key] = p and _cache2[key] = p insert into the first DKIX_EMPTY or DKIX_DUMMY slot of the probe sequence (Py_EMPTY_KEYS: a new 8-slot table), resizing to calculate_log2_keysize(3*used) first when dk_usable is 0, which rebuilds the slots from the live entries in dict order."
    source := "Lib/re/__init__.py:332-374", status := .proven
    prop := ``Mod.CompileCacheLaw, thm := some ``Mod.compileCacheLaw_proven
    notes := "ReModuleCompile.lean: LookLaw (ppos, probeLook as scanIx over probeSlots, scanIx_spec: the result is r iff some position stops with r and every earlier slot is passed; findSlot as List.find? on the probe sequence; keyEq, flagsEq, cmpGeneric, cmpDel), TableLaw (insert_to_emptydict, insert_combined_dict with find_empty_slot reusing DKIX_DUMMY, dictresize/build_indices_generic, lookdict_index, delitem_common), DictOpsLaw (keyHash, getD, popD, setD, evict), StoreLaw and CompileLaw over compileM (ReModule.lean, Tab). Sources Objects/dictobject.c 3.15.2 (do_lookup :1081-1123, compare_generic :1181-1207, find_empty_slot :1845-1859 with is_unusable_slot :1832-1840, insert_combined_dict :1867-1909, dictresize :2155-2305, delitem_common :2882-2923). Comparisons are values, so how often a flags __eq__/__hash__ runs, and one that mutates the caches (DKIX_KEY_CHANGED restart), are out of scope; the tuple hash is cached (ob_hash), so the eviction's hash runs no code. Witnesses run on 3.15.2 (class F(int) with __hash__ 12345): reviewer_scenario_witness (re._MAXCACHE2 = 3; A, P, B, X, C, then K with B.__eq__(K) raising and C.__eq__(K) true returns C's pattern, _cache2 order B, X, C; the insertion-order scan of the earlier model raises RuntimeError on the same table; the 256-entry version with 254 pads also returns C on 3.15.2); eviction_compare_witness (re._MAXCACHE2 = 2; after A, B, C, compiling D: C.__eq__(B) raising ValueError propagates with _cache holding D and _cache2 B, C; true deletes C, leaving B, D; RuntimeError is swallowed, leaving B, C, D); compile_eq_raises_witness (ReModuleTpl.lean). Scope: the SRE engine is out of scope; the Pattern method is a callback call(o, name, args) that may raise, and _compiler.compile a fallible callback Env.cc. Patterns are compared by identity (PObj id); a flags object carries its identity, hash, truth and & result, and its __eq__ is the fallible callback Env.feq. Difftest re.mod (difftest/textlibs_diff.py ReMod: re.Pattern and re._compiler.compile replaced by recording fakes, _MAXCACHE/_MAXCACHE2 set to 0-512, the real hash of every key tuple computed in the same process and passed to the model, same-hash eviction cases (3-6 flags objects of one hash, small caches, __eq__ raising RuntimeError, KeyError or ValueError or comparing equal), warnings ignored, errors, a raising showwarning, or one that calls re.purge()): whole textlibs mix 17000/17000 on seeds 11, 12, 13; TEXTLIBS_ONLY=re RE_MOD=1 20000/20000 on seeds 1, 2, 3, 6. Wrong functions rejected: insertion-order lookup (reviewer_scenario_witness); find_empty_slot taking only DKIX_EMPTY (TableLaw and both witnesses fail to build; difftest RE_MOD=1 seed 1 14971/15011 re.mod); an eviction that drops the oldest without comparing (eviction_compare_witness); except Exception for except KeyError (earlier mutation run, 1294/1500). The earlier entry textlibs-re-compile-law (no caches) no longer lists _compile." },
  { id := "textlibs-re-mod-purge", pyFile := "Lib/re/__init__.py", pyFns := ["purge"]
    statement := "purge() empties _cache and _cache2 and clears _compile_template's lru cache (entries, hits and misses) and changes nothing else; a keyword argument is 'purge() got an unexpected keyword argument', a positional one 'purge() takes 0 positional arguments but N was/were given', each leaving every cache as it was."
    source := "Lib/re/__init__.py:293-297", status := .proven
    prop := ``Mod.PurgeLaw, thm := some ``Mod.purgeLaw_proven
    notes := "ReModuleFns.lean over purge; cache_clear is Modules/_functoolsmodule.c:1796-1812. Difftest re.mod and re.tpl (purge between template calls, then cache_info). Wrong functions rejected on 3.15.2 (mutated copies of Lib/re first on PYTHONPATH in a subprocess with a timeout, difftest TEXTLIBS_ONLY=re RE_MOD=1 seed 11; unmutated copy all agree): _cache.clear() removed (1918/2000), _cache2.clear() removed (1918/2000), cache_clear() removed (1897/2000)." },
  { id := "textlibs-re-mod-escape", pyFile := "Lib/re/__init__.py", pyFns := ["escape"]
    statement := "escape(pattern) binds as CPython does; a str gets a backslash before each of ()[]{}?*+-|^$\\.&~#, space, \\t, \\n, \\r, \\v, \\f and nothing else changes; a bytes-like object is decoded as latin-1, escaped the same way and encoded back to bytes; anything else is the TypeError 'decoding to str: need a bytes-like object, C found'."
    source := "Lib/re/__init__.py:305-315", status := .proven
    prop := ``Mod.EscapeLaw, thm := some ``Mod.escapeLaw_proven
    notes := "ReModuleFns.lean over escapeF/escapeBody; the str result equals Re.escape used by the rest of the model. Bytes-like objects are lists of byte values (< 256, the type invariant). The TypeError of str(pattern, 'latin1') is PyUnicode_FromEncodedObject, Objects/unicodeobject.c:3467-3517 (message :3501). Difftest re.mod (str, str subclass, bytes, bytes subclass, bytearray, memoryview, int, list). Wrong functions rejected on 3.15.2 (mutated copies of Lib/re first on PYTHONPATH in a subprocess with a timeout, difftest TEXTLIBS_ONLY=re RE_MOD=1 seed 11; unmutated copy all agree): ~ not escaped (1990/2000), \\v not escaped (1990/2000), bytes decoded as UTF-8 (1993/2000), bytearray taken as str (1991/2000)." },
  { id := "textlibs-re-mod-compile-template", pyFile := "Lib/re/__init__.py", pyFns := ["_compile_template"]
    statement := "_compile_template(pattern, repl), for any lru cache state that holds its invariant: an unhashable repl is 'unhashable type' with nothing changed; a cached key returns the same template object, moved to most recent, one more hit; otherwise one more miss and the body _sre.template(pattern, _parser.parse_template(repl, pattern)) (str parsed as text, bytes as latin-1, anything else the Tokenizer TypeError, an even-length list 'invalid template'), whose exception is not cached and whose new template is stored most recent, the oldest going at 512."
    source := "Lib/re/__init__.py:376-379", status := .proven
    prop := ``Mod.TemplateLaw, thm := some ``Mod.templateLaw_proven
    notes := "ReModuleTpl.lean over compileTemplate, which runs the reviewed lru model callC (CoreLibs/Functools/Lru) with maxsize 512; key Modules/_functoolsmodule.c:1237-1295. Scope: the pattern is a compiled pattern (Pat) and repl a str, bytes, an unhashable or another hashable object; templates by identity. Difftest re.tpl (8 patterns, purge, _pickle, cache_info at the end). Wrong functions rejected on 3.15.2 (mutated copies of Lib/re first on PYTHONPATH in a subprocess with a timeout, difftest TEXTLIBS_ONLY=re RE_MOD=1 seed 11; unmutated copy all agree): maxsize 2 (1945/2000), maxsize 0 (1660/2000), an even-length template list (1668/2000), typed=True (1499/1500, seed 11, 1500 cases: a str subclass replacement then an equal str is a hit only untyped). typed=False is observable: template_untyped_witness (ReModuleTpl.lean) is re._compile_template(p, S(r'\\0')) then re._compile_template(p, r'\\0') giving hits=1, misses=1 and the same object on 3.15.2; the difftest re.tpl draws str-subclass replacements." },
  { id := "textlibs-re-mod-pickle", pyFile := "Lib/re/__init__.py", pyFns := ["_pickle"]
    statement := "_pickle(p) reads p.pattern, then p.flags, and returns (_compile, (pattern, flags)); a compiled pattern gives its source and flags, another object fails with AttributeError on pattern."
    source := "Lib/re/__init__.py:385-386", status := .proven
    prop := ``Mod.PickleLaw, thm := some ``Mod.pickleLaw_proven
    notes := "ReModuleFns.lean over pickle with a fallible attribute getter; the attributes are pattern_members, Modules/_sre/sre.c:3194-3203. Difftest re.tpl (8 patterns and an int). Wrong functions rejected on 3.15.2 (mutated copies of Lib/re first on PYTHONPATH in a subprocess with a timeout, difftest TEXTLIBS_ONLY=re RE_MOD=1 seed 11; unmutated copy all agree): compile for _compile (1845/2000), flags 0 (1872/2000), flags read first (1971/2000)." },
  { id := "textlibs-re-compiler-isstring", pyFile := "Lib/re/_compiler.py", pyFns := ["isstring"]
    statement := "isstring(obj) is true exactly for str and bytes instances, subclasses included, and so _compile refuses every hashable argument that is neither a string nor a compiled pattern with 'first argument must be string or compiled pattern', changing no cache."
    source := "Lib/re/_compiler.py:587-588", status := .proven
    prop := ``Mod.IsstringLaw, thm := some ``Mod.isstringLaw_proven
    notes := "ReModuleTpl.lean; isstring in ReModule.lean over MArg (str and bytes with their class, a compiled pattern, another object). Difftest re.mod (str and bytes subclasses, memoryview, int, objects). Wrong functions rejected on 3.15.2 (mutated copies of Lib/re first on PYTHONPATH in a subprocess with a timeout, difftest TEXTLIBS_ONLY=re RE_MOD=1 seed 11; unmutated copy all agree): int accepted (1693/2000), memoryview accepted (1925/2000), type(obj) in (str, bytes) (1523/2000)." },
  { id := "textlibs-re-compiler-hex-code", pyFile := "Lib/re/_compiler.py", pyFns := ["_hex_code"]
    statement := "_hex_code(code) is '[', then each word formatted '%#0*x' with width _sre.CODESIZE*2+2 = 10 (sign, 0x, zero padding to 10 characters, lowercase hex digits of the absolute value), separated by ', ', then ']'."
    source := "Lib/re/_compiler.py:605-606", status := .proven
    prop := ``PyLean.TextLibs.Re.Compiler.HexCodeLaw, thm := some ``PyLean.TextLibs.Re.Compiler.hexCodeLaw_proven
    notes := "ReCompilerTop.lean hexCode/fmtX; CODESIZE is sizeof(Py_UCS4) (Modules/_sre/sre.c:3442, sre.h:18); %-formatting per Objects/unicode_format.c:193-315 and :820-969. Pinned by the instance _hex_code([0, 255, 2**32-1, 2**40, -1, -255]) and _hex_code([]), both run on 3.15.2; a wrong width, upper-case digits, no 0x, or padding before the sign fails it. Scope: words are ints (dis passes _code's list)." },
  { id := "textlibs-re-compiler-code", pyFile := "Lib/re/_compiler.py", pyFns := ["_code"]
    statement := "_code(p, flags) computes p.state.flags | flags (Python int |, negatives included), runs _compile_info then _compile with those flags, each exception propagating in that order, and returns what _compile_info appended, then what _compile appended, then SUCCESS (1); with the models of the callees it is the codeOf that compilePat uses."
    source := "Lib/re/_compiler.py:590-603", status := .proven
    prop := ``PyLean.TextLibs.Re.Compiler.CodeLaw, thm := some ``PyLean.TextLibs.Re.Compiler.codeLaw_proven
    notes := "ReCompilerTop.lean codeG over any _compile_info/_compile (fallible); intOr is Python's | on ints (intOr_debugBit_witness, values run on 3.15.2). Difftest re.code runs the real _compiler._code(sre_parse.parse(src, flags), flags) against codeOf, which CodeLaw's third conjunct equates with codeG. Rejects: plain flags instead of p.state.flags | flags, _compile before _compile_info, a missing or misplaced SUCCESS. _compile_info and _compile have their own rows; _compile's per-opcode emission is still todo." },
  { id := "textlibs-re-compiler-compile", pyFile := "Lib/re/_compiler.py", pyFns := ["compile"]
    statement := "_compiler.compile(p, flags) parses a str or bytes p (subclasses included) with flags and keeps it as pattern, else uses p as parsed with pattern None; runs _code(p, flags); under flags & SRE_FLAG_DEBUG prints a newline then runs dis(code); builds indexgroup as p.state.groups Nones with each groupdict name at its index (IndexError propagating); and returns exactly _sre.compile(pattern, flags | p.state.flags, code, p.state.groups - 1, groupdict, tuple(indexgroup)); every callee may raise or change state and its exception propagates in this order."
    source := "Lib/re/_compiler.py:757-782", status := .proven
    prop := ``PyLean.TextLibs.Re.Compiler.CompilerCompileLaw, thm := some ``PyLean.TextLibs.Re.Compiler.compilerCompileLaw_proven
    notes := "ReCompilerTop.lean compileG/afterParse over CompEnv (parse, _code, print, dis, _sre.compile as stateful fallible callbacks); FillLaw states the indexgroup loop (list_ass_subscript, Objects/listobject.c:3753-3765, 1159-1179). compile_debug_witness replays a recording run on 3.15.2 (_code, dis and _sre.compile replaced): call order parse, _code(p, 192), print, dis, and the exact _sre.compile arguments with flags 224 and 34. Rejects: dis without DEBUG, flags without p.state.flags, groups instead of groups-1, indexgroup by enumeration order. Scope: flags an int; p.state attributes read as values." },
  { id := "textlibs-re-compiler-dis", pyFile := "Lib/re/_compiler.py", pyFns := ["dis"]
    statement := "For every list of ints, dis(code) writes exactly what disRun gives and raises its exception: print_ adds to to labels before testing start in labels (':' else '.'), right-aligns the offset in len(str(len(code)-1)) columns, indents 2*(level-1) spaces, writes the arguments one by one with a space before each, so an int of more than 4300 digits leaves the line written up to that space; print_2 indents offset_width + 2*level; each opcode value reads its words (IndexError, 'cannot fit' IndexError, unpacking ValueError, chr ValueError, to_bytes OverflowError when missing or out of range), prints its arguments, to target and nested dis_ range, and continues at the next offset; OPCODES[op] wraps negative op; SUBPATTERN raises ValueError('SUBPATTERN')."
    source := "Lib/re/_compiler.py:608-754", status := .proven
    prop := ``PyLean.TextLibs.Re.Compiler.DisLaw, thm := some ``PyLean.TextLibs.Re.Compiler.disLaw_proven
    notes := "ReDis.lean disRun: a mirror over ExceptT PyExc (StateM DisSt) with the closure state (labels as a list, the nonlocal level, the text written), print's per-argument writes (Python/bltinmodule.c:2360-2385), list indexing and slicing (Objects/listobject.c:696-701, 741-762, 3712-3723; Objects/sliceobject.c:265-300), unpacking (Python/ceval.c:2385-2425), chr, to_bytes(4, 'little'), bin, %#02x (fmtX), repr of str (UnicodeObj.unicodeRepr) and _hex_code (hexCode). ReDisProps.lean DisLaw: PrintLaw/Print2Law state the text written against an independent argsOut; StepLaw gives one loop pass for every opcode value; LoopLaw the dis_ frame, the while, BRANCH and BIGCHARSET loops and dis itself; opIdx_lookup pins OPCODES[op]; names_prefix shows the asserts never fire. dis_witness_code/dis_witness_bad replay 3.15.2 runs (stdout captured): four _code lists, a self-naming and a backward to, partial line at the 4300-digit limit, BIGCHARSET bytes, empty list. Difftest re.dis (RE_DIS=1: _code of generated patterns, mutated and random lists; runs writing over 20000 characters not emitted) 3 seeds x 17000, 100%. Wrong functions rejected on 3.15.2 (mutated copies of Lib/re/_compiler.py under another module name in a subprocess with a timeout, 3000 RE_DIS cases, seed 7; unmutated copy 3000/3000): ':' tested before labels.add(to) (2957/3000), the line built before writing (2984/3000), offset_width = len(str(len(code))) (2945/3000), print_2 indented by 2*(level-1) (2098/3000). Scope: words are ints (a _NamedIntConstant only where dis prints it as its value), sys.byteorder little, CODESIZE 4, default int_max_str_digits, stdout writes succeed, asserts on; loops on fuel (dis can loop for ever on a negative skip)." },
  { id := "textlibs-re-compile-emit", pyFile := "Lib/re/_compiler.py", pyFns := ["_compile"]
    statement := "_compile(code, pattern, flags), run as the code-mutating loop it is (emit, skip placeholders, code[skip] = len(code) - skip, the BRANCH tail list), leaves code followed by exactly the words of fragSeq for every tree, flags, starting code and fallible getwidth callback: each opcode's words in source branch order (literal/IN case folding with _casefix, REPEAT vs REPEAT_ONE/MIN_REPEAT_ONE/POSSESSIVE_REPEAT_ONE by _simple, MARKs, ATOMIC_GROUP, ASSERT/ASSERT_NOT with the lookbehind width, AT and CATEGORY maps, GROUPREF variants, GROUPREF_EXISTS) with every skip the length of what it skips; and on an exception (getwidth's, 'looks too much behind', 'look-behind requires fixed-width pattern', KeyError from CH_LOCALE/CH_UNICODE, 'internal: unsupported operand type NAME') code followed by the words written before it, placeholders still 0."
    source := "Lib/re/_compiler.py:39-219", status := .proven
    prop := ``PyLean.TextLibs.Re.CompileLaw, thm := some ``PyLean.TextLibs.Re.compileLaw_proven
    notes := "ReCompileEmit.lean cmpSeq/cmpNode/cmpAlts mirror :39-219 over CNode (every node _compile dispatches on, including SUCCESS, a top-level CATEGORY and unsupported opcodes); emitLiteral :59-86 and emitIn :87-104 append to code. compile_witness pins six runs of _compiler._compile on 3.15.2, three of them raising with their partial code. Difftest re.comp (TEXTLIBS_ONLY=re RE_COMP=1, seeds 1-3 x 17000, 100%) runs the real _compile(code, data, flags) on parsed trees with SUCCESS/CATEGORY/unsupported nodes spliced in, random code prefixes and flags, comparing the whole code list and the exception, raised or not. Wrong functions rejected on 3.15.2 (mutated copies of _compiler.py loaded as another module in a subprocess with a timeout; the unmutated copy agrees everywhere): REPEAT_ONE skip patched before SUCCESS (ab*), lookbehind checks swapped ((?<=(?:a{65536}){65536,65537})), width checked before emit(op) (partial code of (?<=a|bc)), GROUPREF_EXISTS skipyes without +1 ((a)(?(1)b|cd)), BRANCH tails patched before FAILURE (a|b|cd), CATEGORY mapped by UNICODE before LOCALE. Scope: opcodes are the named constants (distinct values, so `in` and `is` agree); literal values are code points or bytes; group numbers at least 1." },
  { id := "textlibs-re-charset-prefix-law", pyFile := "Lib/re/_compiler.py", pyFns := ["_get_charset_prefix", "_get_iscased"]
    statement := "For every parse tree and every flags value, _get_charset_prefix(pattern, flags) returns exactly cpSpec: None for empty data; a leading SUBPATTERN entered with _combine_flags(flags, add, del) and None if those flags have IGNORECASE and LOCALE; then, with iscased from the flags reached (_get_iscased: None without IGNORECASE, unicode_iscased under UNICODE, else ascii_iscased), LITERAL av gives None if av is cased else exactly [(LITERAL, av)]; BRANCH gives exactly every alternative's first LITERAL in order, or None if an alternative is empty, starts with another opcode, or with a cased LITERAL; IN gives the set itself unless under IGNORECASE an item is a cased literal, a range ending past 0xffff, or a range holding a cased code point (None); any other head gives None."
    source := "Lib/re/_compiler.py:481-523, :442-448", status := .proven
    prop := ``PyLean.TextLibs.Re.CharsetPrefixLaw, thm := some ``PyLean.TextLibs.Re.charsetPrefixLaw_proven
    notes := "RePrefixLaw.lean: charsetPrefix/charsetPrefixNode/branchPrefix/inCased (ReCompile.lean) equal cpSpec = leadOf (the while True of :482-491) then headSpec (:493-523), written with List.mapM over the alternatives, List.range' for range(lo, hi+1), and _get_iscased spelled out as casedAt (so a wrong getIscased, including one returning a function instead of None without IGNORECASE, breaks the IN case). No hypotheses. charsetPrefix_witness pins 15 runs of _compiler._get_charset_prefix on 3.15.2 (decide +kernel). Difftest re.pfx (TEXTLIBS_ONLY=re RE_PFX=1) compares the real function's exact result on parsed and hand-built trees under all flag combinations. Wrong functions rejected on 3.15.2 (mutated copies of _compiler.py imported as another module, subprocess with timeout; the unmutated copy agrees everywhere): None for every LITERAL head ('ab'), LITERAL head with an extra (LITERAL, 0) ('ab'), None for every BRANCH ('ab|cd|ef'), None for every IN under IGNORECASE ('(?ai)[1-3\\d]'), no 0xffff cap ('(?i)[\\U00010000-\\U00010002]'), group flags not combined (b'(?iL:1)'); each differs from cpSpec on the witness named." },
  { id := "textlibs-re-charset-prefix-sound", pyFile := "Lib/re/_compiler.py", pyFns := []
    statement := "When no leading group switches between ASCII, LOCALE and UNICODE, the set _get_charset_prefix returns is a sound search filter: wherever the declarative semantics matches, the first character is in it as _compile_info compiles it (and SRE(charset) on those words accepts it); and the set is returned as is for a leading IN without IGNORECASE, None for a range past U+FFFF under IGNORECASE, None for a leading group with IGNORECASE|LOCALE, and a group is looked through with its combined flags."
    source := "an optimization preserves the search it replaces; Lib/re/_compiler.py:481-523, :543-549, :584", status := .proven
    prop := ``PyLean.TextLibs.Re.CharsetPrefixSound, thm := some ``PyLean.TextLibs.Re.charsetPrefixSound_proven
    notes := "ReCompile.lean charsetPrefix/charsetPrefixNode/branchPrefix/inCased mirror :481-523, now structural (the old 64-step fuel returned None for deep nesting). It was uncredited before because no entry listed it: it was only called from compileInfoW, whose entry covers _compile_info, and no theorem said anything about its result. Soundness unfolds every branch: the SUBPATTERN loop, LITERAL (_get_iscased), BRANCH heads, IN with the iscased scan of literals and ranges. Hypotheses: the :539 guard (no IGNORECASE|LOCALE), sameType (without it the claim is refuted, textlibs-re-charset-prefix-type-flags), NegHead for the engine part. Wrong functions rejected on 3.15.2 by _code output (mutated copies as above): no IGNORECASE|LOCALE stop in groups ((?iL:1) on bytes), no 0xffff cap ((?i:[\\U00010000-\\U00010002])), branch heads not checked for case ((?i)ab|cd), always None (1|2), groups read with the outer flags ((?iL:1)); the last and the first fail the group conjuncts, the cap the range conjunct, always None the IN conjunct, the case check soundness. Credits no row: soundness holds for a function returning None everywhere; textlibs-re-charset-prefix-law pins the result." },
  { id := "textlibs-re-charset-prefix-type-flags", pyFile := "Lib/re/_compiler.py", pyFns := ["_get_charset_prefix"]
    statement := "Without the same-type hypothesis: wherever the semantics matches, the first character is in the INFO charset _get_charset_prefix gives."
    source := "an optimization preserves the search it replaces", status := .refuted
    prop := ``PyLean.TextLibs.Re.CharsetPrefixSoundAll, thm := some ``PyLean.TextLibs.Re.charsetPrefixSoundAll_refuted
    bug := some "textlibs-re-charset-prefix-type-flags"
    notes := "(?u:\\w) under re.ASCII on 'é': the group's \\w is Unicode, the INFO block's ASCII, so re.search returns None where re.match matches. Duplicate of the open python/cpython#158374. The counterexample runs _get_charset_prefix's SUBPATTERN loop and IN branch." }
]

def elementPathEntries : List Entry := [
  { id := "textlibs-elementpath-tokenizer-exact", pyFile := "Lib/xml/etree/ElementPath.py"
    pyFns := ["xpath_tokenizer"]
    statement := "For every pattern and namespaces map, xpath_tokenizer yields the matches of xpath_tokenizer_re in order, each 'prefix:tag' expanded to '{uri}tag' and each plain tag not after '@' given the '' namespace, and raises SyntaxError('prefix ... not found in prefix map') for an unknown prefix or a missing map, after yielding the earlier tokens."
    source := "mirror of ElementPath.py:74-95", status := .proven
    prop := ``Etree.XpathTokenizerExact, thm := some ``Etree.xpathTokenizer_proven
    notes := "Wrong functions rejected on 3.15.2 (mutated module in a subprocess): default namespace applied to attributes ('*[@k]' with {'': 'd'}), rsplit instead of split on ':' ('p:a:b'), no KeyError for namespaces=None, parsing_attribute never set." },
  { id := "textlibs-elementpath-get-parent-map-exact", pyFile := "Lib/xml/etree/ElementPath.py"
    pyFns := ["get_parent_map"]
    statement := "get_parent_map returns context.parent_map unchanged when set; otherwise it stores and returns the map sending each element to the last element of root.iter() that lists it as a child (by identity)."
    source := "mirror of ElementPath.py:98-105", status := .proven
    prop := ``Etree.GetParentMapExact, thm := some ``Etree.getParentMap_proven
    notes := "Wrong functions rejected: first parent wins for a shared child (setdefault), a preset map ignored, only the root's children mapped." },
  { id := "textlibs-elementpath-is-wildcard-exact", pyFile := "Lib/xml/etree/ElementPath.py"
    pyFns := ["_is_wildcard_tag", "_prepare_tag"]
    statement := "_is_wildcard_tag(tag) holds exactly when tag starts with '{*}' or ends with '}*'; _prepare_tag raises RuntimeError('internal parser error, got ...') exactly when it does not."
    source := "mirror of ElementPath.py:108-150", status := .proven
    prop := ``Etree.PrepareTagExact, thm := some ``Etree.prepareTag_proven
    notes := "Wrong functions rejected: ends with '*' ('a*' then raises RuntimeError), starts with '{' ('{ns}a'), 'and' instead of 'or' ('{*}a')." },
  { id := "textlibs-elementpath-prepare-tag-exact", pyFile := "Lib/xml/etree/ElementPath.py"
    pyFns := ["_prepare_tag", "_is_wildcard_tag"]
    statement := "For a wildcard tag, _prepare_tag's selector yields the input elements whose tag satisfies wildSpec ('{*}*': str tags; '{}*': str tags not starting with '{', IndexError on ''; '{*}x': tag 'x' or ending in '}x'; '{ns}*': str tags starting with '{ns}'), in order, stopping at the first exception."
    source := "mirror of ElementPath.py:112-150", status := .proven
    prop := ``Etree.PrepareTagExact, thm := some ``Etree.prepareTag_proven
    notes := "Wrong functions rejected: '{*}*' yielding comments, startswith('{') instead of el_tag[0] (no IndexError on ''), '{*}x' without the exact-tag case, '{ns}*' prefix cut one character short." },
  { id := "textlibs-elementpath-prepare-child-exact", pyFile := "Lib/xml/etree/ElementPath.py"
    pyFns := ["prepare_child", "_prepare_tag", "_is_wildcard_tag"]
    statement := "A tag step yields, for each input element in order, its children whose tag equals the tag with a leading '{}' removed, or for a wildcard the children satisfying wildSpec; duplicates kept, the input's exception re-raised."
    source := "mirror of ElementPath.py:153-170", status := .proven
    prop := ``Etree.PrepareChildExact, thm := some ``Etree.prepareChild_proven
    notes := "Wrong functions rejected: no '{}' strip ('{}a' finds nothing), wildcard applied to the inputs instead of their children, only the first match per parent." },
  { id := "textlibs-elementpath-prepare-star-exact", pyFile := "Lib/xml/etree/ElementPath.py"
    pyFns := ["prepare_star"]
    statement := "'*' yields every child of every input element in order (comments and duplicates included), then re-raises the input's exception."
    source := "mirror of ElementPath.py:172-176", status := .proven
    prop := ``Etree.PrepareStarExact, thm := some ``Etree.prepareStar_proven
    notes := "Wrong functions rejected: yield the input itself, only the first child, all descendants." },
  { id := "textlibs-elementpath-prepare-self-exact", pyFile := "Lib/xml/etree/ElementPath.py"
    pyFns := ["prepare_self"]
    statement := "'.' yields its input sequence unchanged (order, duplicates and exception)."
    source := "mirror of ElementPath.py:178-181", status := .proven
    prop := ``Etree.PrepareSelfExact, thm := some ``Etree.prepareSelf_proven
    notes := "Wrong functions rejected: deduplicate by identity (shared child via './/x/.'), first only, reversed." },
  { id := "textlibs-elementpath-prepare-descendant-exact", pyFile := "Lib/xml/etree/ElementPath.py"
    pyFns := ["prepare_descendant", "_prepare_tag", "_is_wildcard_tag"]
    statement := "'//' reads the next token: None at the end of the path, SyntaxError('invalid descendant') for a non-tag token, else a step yielding for each input element its proper descendants in iter() order that match the tag ('*' all, a wildcard by wildSpec, '{}' stripped), for acyclic trees."
    source := "mirror of ElementPath.py:183-212; acyclicity is a type invariant of element trees", status := .proven
    prop := ``Etree.PrepareDescendantExact, thm := some ``Etree.prepareDescendant_proven
    notes := "Wrong functions rejected: the element itself included ('.//a' on <a><a/></a>), '*' treated as a tag, no '{}' strip, a non-tag token accepted." },
  { id := "textlibs-elementpath-prepare-parent-exact", pyFile := "Lib/xml/etree/ElementPath.py"
    pyFns := ["prepare_parent", "get_parent_map"]
    statement := "'..' yields, in input order, the parent (the last in root.iter() order) of each input element that has one under the context root, each parent once by identity, then re-raises; the context then holds the root's parent map."
    source := "mirror of ElementPath.py:214-225", status := .proven
    prop := ``Etree.PrepareParentExact, thm := some ``Etree.prepareParent_proven
    notes := "Wrong functions rejected: no deduplication ('b/..' with two b), the root as its own parent, the grandparent." },
  { id := "textlibs-elementpath-prepare-predicate-exact", pyFile := "Lib/xml/etree/ElementPath.py"
    pyFns := ["prepare_predicate", "get_parent_map"]
    statement := "For every token stream: with no ']' left it returns None (or the tokenizer's exception propagates); otherwise, for the signature and predicate prepare_predicate collects, each form is stated directly (predFormSpec, not the model's selectors): [@a], [@a='v'], [@a!='v'], [tag], [tag='v'], [tag!='v'], [.='v'], [.!='v'], [n] as l[n-1] of parent.findall(tag) with n < 1 raising 'XPath position >= 1 expected', [last()] as the last of that list, [last()-k] with k parsed by int() ('unsupported expression' on failure, 'XPath offset from last() must be negative' when last()-k is >= 0), other functions 'unsupported function', the rest 'invalid predicate'; the compiled step keeps exactly the elements whose test is true, in order, stopping at the first exception, on consistent trees."
    source := "mirror of ElementPath.py:227-344; spec from the source's branch conditions; the nested findall/iterfind/itertext calls are parameters", status := .proven
    prop := ``Etree.PreparePredicateExact2, thm := some ``Etree.preparePredicate_proven2
    notes := "Wrong functions rejected on 3.15.2 (mutated ElementPath.py): [n] off by one, last()-0 accepted, the two position messages swapped, [@a!='v'] keeping elements without the attribute, [tag!='v'] checking only the first child." },
  { id := "textlibs-elementpath-iterfind-exact", pyFile := "Lib/xml/etree/ElementPath.py"
    pyFns := ["iterfind"]
    statement := "For a coherent cache and a namespaces map with distinct keys: absolute paths raise; otherwise the token loop is CompileSpec (each operator applied to the next token, a '/' token skipped, the stream's end (also right after '/') ending the loop, the tokenizer's exception propagating; the 'invalid path' handler is unreachable), whatever the cache holds; _cache is unchanged on a hit, cleared when over 100 entries on a miss and then given the entry only when the loop finishes. The generator, consumed by any consumer from any later coherent cache, yields what the step-by-step run over [elem] with a fresh _SelectorContext yields up to where the consumer stops, and leaves _cache updated by the compiles of the nested calls made up to there, in order."
    source := "mirror of ElementPath.py:367-406; nested ElementPath calls thread _cache (EtreeCache); distinct keys is a dict invariant", status := .proven
    prop := ``Etree.IterfindExact2, thm := some ``Etree.iterfind_proven2
    notes := "Wrong functions rejected on 3.15.2: a loop not skipping '/', only the last selector applied, clear at >= 100, a compiled selector not stored, nested compiles not reaching _cache." },
  { id := "textlibs-elementpath-find-exact", pyFile := "Lib/xml/etree/ElementPath.py"
    pyFns := ["find"]
    statement := "find returns the first element the run yields even when the run would raise afterwards, None when it yields nothing and ends, the run's exception when it raises first, the compile exception, TypeError for a path with no tokens; _cache ends as the call's own compile leaves it, then updated by exactly the nested compiles made before the first element is yielded, in order."
    source := "mirror of ElementPath.py:411-412 over the cache-threading generator", status := .proven
    prop := ``Etree.FindExact2, thm := some ``Etree.find_proven2
    notes := "Wrong functions rejected on 3.15.2: eager findall()[0], the last match, consuming the whole run (extra nested compiles in _cache), nested compiles missing from _cache." },
  { id := "textlibs-elementpath-findall-exact", pyFile := "Lib/xml/etree/ElementPath.py"
    pyFns := ["findall"]
    statement := "findall returns every element the run yields, in order with duplicates by identity, or raises what the run raises after any number of yields, the compile exception, or TypeError for a path with no tokens; _cache ends updated by the call's own compile and then by every nested compile of the whole run, in order (a nested insert after a clear included)."
    source := "mirror of ElementPath.py:417-418 over the cache-threading generator", status := .proven
    prop := ``Etree.FindallExact2, thm := some ``Etree.findall_proven2
    notes := "Wrong functions rejected on 3.15.2: swallow a late exception and return the prefix, deduplicate, nested compiles missing from _cache, clear at >= 100." },
  { id := "textlibs-elementpath-findtext-exact", pyFile := "Lib/xml/etree/ElementPath.py"
    pyFns := ["findtext"]
    statement := "findtext returns the first yielded element's text, '' when that text is None (not default), and default when the run yields nothing and ends; exceptions and _cache as in find (only the nested compiles made before the first element)."
    source := "mirror of ElementPath.py:423-430 over the cache-threading generator", status := .proven
    prop := ``Etree.FindtextExact2, thm := some ``Etree.findtext_proven2
    notes := "Wrong functions rejected on 3.15.2: default for text None, `text or default`, '' when nothing matches, nested compiles missing from _cache." },
  { id := "textlibs-elementpath-position-comment", pyFile := "Lib/xml/etree/ElementPath.py"
    pyFns := ["prepare_predicate", "iterfind", "findall"]
    statement := "On every acyclic, consistent tree, findall('*[1]') does not raise, for C elements and for the Python twin's."
    source := "docs: XPath support '[position] Selects all elements that are located at the given position'", status := .refuted
    prop := ``Etree.PositionNoRaise, thm := some ``Etree.positionNoRaise_refuted
    bug := some "textlibs-elementpath-position-comment"
    notes := "A Comment child: prepare_predicate passes its function tag to parent.findall (:336), and iterfind slices it (:369): TypeError." }
]

def binasciiExactEntries : List Entry := [
  { id := "textlibs-binascii-base64-exact", pyFile := "Modules/binascii.c", pyFns := ["binascii_a2b_base64_impl"]
    statement := "a2b_base64(s, strict_mode=, padded=, alphabet=, ignorechars=, canonical=) is spec64 for every byte string and every option with a 64-byte alphabet: the skipped bytes taken out, then (with '=' ignored) the first byte that is neither data nor pad refused, else the data decoded with the pads after the last one; or (strict, '=' not ignored) data, pads, next byte read with each strict message; and the Invalid (n) / Incorrect padding / Non-zero padding bits end checks."
    source := "Modules/binascii.c:750-942; docs of a2b_base64 (strict_mode, padded, ignorechars, canonical)", status := .proven
    prop := ``B64Exact, thm := some ``b64Exact_proven
    notes := "spec64 (TextLibs/BinasciiB64e.lean) is written without the loop: filter, takeWhile/dropWhile, find?. 120k random 3.15.2 cases (both alphabets, every strict/padded/ignorechars/canonical, pads and junk interleaved) agree with a Python transcription of it. Wrong bodies rejected on 3.15.2 by decide witnesses: pads reset at an ignored byte (b'AA=\\n=' -> b'\\x00'), an ignored byte refused inside a group (b'A\\nA=='), Excess data / Discontinuous swapped (b'AA==A', b'AA=A'), Padding not allowed / Only base64 swapped." },
  { id := "textlibs-binascii-base32-exact", pyFile := "Modules/binascii.c", pyFns := ["binascii_a2b_base32_impl"]
    statement := "a2b_base32(s, padded=, alphabet=, ignorechars=, canonical=) is spec32 for every byte string and every option with a 32-byte alphabet: the skipped bytes taken out, then (with '=' in ignorechars) the first byte that is neither data nor pad refused, else the data decoded with the pads counted since the last whole group of eight; or data, pads, next byte read with each message; and the Invalid (n) / Incorrect padding / Non-zero padding bits end checks."
    source := "Modules/binascii.c:1657-1858; docs of a2b_base32 (padded, ignorechars, canonical)", status := .proven
    prop := ``B32Exact, thm := some ``b32Exact_proven
    notes := "spec32 (TextLibs/BinasciiB32d.lean) is written without the loop. 120k random 3.15.2 cases agree with a Python transcription of it. The pad count with '=' ignored is the defect textlibs-binascii-base32-ignored-pad-counts, pinned as it is. Wrong bodies rejected on 3.15.2 by decide witnesses: pads reset or refusal at an ignored byte (b'AA==n====', b'AnAAAAAA=' with ignorechars=b'n'), Excess data / Discontinuous swapped, Padding not allowed / Only base32 swapped, the count reset after each data character (b'AAAA=AAA') or never (b'AAAA====AAAAAAAA')." },
  { id := "textlibs-binascii-ascii85-exact", pyFile := "Modules/binascii.c", pyFns := ["binascii_a2b_ascii85_impl"]
    statement := "a2b_ascii85(s, foldspaces=, adobe=, ignorechars=, canonical=) is specA85 for every byte string and every option: with adobe, b'~>' required at the end and a leading b'<~' dropped; the ignorechars bytes that are not digits or folds taken out; then by groups: z (y with foldspaces) is four zero (space) bytes, five digits a word refused at 2**32 ('Ascii85 overflow') and, with canonical, at 0 ('use z'); a fold or other byte after fewer than five digits refused with its message; the last group of m digits padded with u, refused on overflow, at m = 1 (Incomplete) and with canonical on non-encoder digits (Non-zero padding bits), giving m - 1 bytes."
    source := "Modules/binascii.c:1071-1255; docs of a2b_ascii85 (foldspaces, adobe, ignorechars, canonical)", status := .proven
    prop := ``A85Exact, thm := some ``a85Exact_proven
    notes := "specA85 (TextLibs/BinasciiA85b.lean) reads the input by groups with takeWhile, not a byte at a time; the proof goes through a85_filter (exact, no message has a position). Wrong bodies rejected on 3.15.2 by decide witnesses: the frame kept (b'<~z!!~>'), no all-zero check under canonical (b'!!!!!'), a fold accepted inside a group (b'!!z'), a one-digit group accepted (b'!'), overflow unchecked (b'uuuuu'), the padding-bits check missing (b'!#'), y folded without foldspaces." },
  { id := "textlibs-binascii-base85-exact", pyFile := "Modules/binascii.c", pyFns := ["binascii_a2b_base85_impl"]
    statement := "a2b_base85(s, alphabet=, ignorechars=, canonical=) is specB85 for every byte string and every option, messages and their positions included: the alphabet type and length checks; then the digits with their raw indices and the first byte that is neither a digit nor ignored; by groups of five digits, 'bad Base85 character at position i' (i that byte's raw index) when it comes before the group's fifth digit, else 'Base85 overflow in hunk starting at byte j' for a group of value 2**32 or more, j the raw index of its fifth digit rounded down to a multiple of 5; after the last whole group, the bad byte if any, else the last group of m < 5 digits padded with 84, its overflow at (len(s) + 4 - m) // 5 * 5, Incomplete at m = 1, Non-zero padding bits with canonical, m - 1 bytes."
    source := "Modules/binascii.c:1404-1534; docs of a2b_base85 (alphabet, ignorechars, canonical)", status := .proven
    prop := ``B85Exact, thm := some ``b85Exact_proven
    notes := "specB85 (TextLibs/BinasciiB85h.lean) is written on the list of digits with their raw indices (dIdx) and the first bad byte (badAt), five digits at a time, not a byte at a time. Every position is the raw index, ignored bytes counted, as the C computes data->len - ascii_len (:1466, :1477); for the overflow that is the index of the fifth digit, a padding digit past the end for the last group, // 5 * 5, so with ignored bytes it need not be where the hunk starts (b' ~~~~~' says 5); cosmetic, not recorded. Wrong bodies rejected on 3.15.2 and main by decide witnesses: the bad position off by one from 2 up (b'00\"' says 2, b'0\\n0\\n\"' with ignorechars=b'\\n' says 4), the overflow of a padded last group at 0 (b'|N\\n' with ignorechars=b'\\n' says 5), a bad byte inside an overflowing group reported after it (b'~~~~\"~' says position 4) or one after it reported first (b'~~~~~\"' overflows at 0)." },
  { id := "textlibs-binascii-b2a-ascii85-exact", pyFile := "Modules/binascii.c", pyFns := ["binascii_b2a_ascii85_impl", "wraplines"]
    statement := "b2a_ascii85(d, foldspaces=, wrapcol=, pad=, adobe=) is, for every byte string and every option, ValueError('Cannot convert negative int') for wrapcol < 0, OverflowError('Python int too large for C size_t') for wrapcol >= 2**64, and otherwise exactly the bytes of the pure-Python base64.a85encode of 3.14.7 (Lib/base64.py@3.14.7:299-365): big-endian words, z for a zero word, y for four spaces with foldspaces, chars2[w // 614125] + chars2[w // 85 % 7225] + chars[w % 85] otherwise, the last cut word as !!!!! instead of z and cut by the padding unless pad; '<~' in front with adobe; wrapcol-long chunks (wrapcol at least 2 with adobe) with an empty chunk added when '~>' does not fit on the last line, joined by newlines; '~>' at the end with adobe."
    source := "Modules/binascii.c:1276-1386, 462-481; Lib/base64.py@3.14.7:299-365; docs of b2a_ascii85", status := .proven
    prop := ``A85EncExact, thm := some ``a85EncExact_proven
    notes := "TextLibs/BinasciiA85c.lean. The C is wraplines over the framed output and a swap of the last newline; the Python spec is chunks with an empty one appended: adobe_end shows the two agree for every width >= 2 by cases on the last line's length (L + 2 <= w, L = w - 1 swapped, L = w). 200k random 3.15.2 cases of b2a_ascii85 agree with the 3.14.7 a85encode source. Wrong bodies rejected on 3.15.2 and main by decide witnesses: no '~>' swap (b'abcd' adobe wrapcol=8 is b'<~@:E_W\\n~>'), wrapcol 1 kept under adobe (b'' is b'<~\\n~>'), y without foldspaces or z for a cut zero word without pad (b'    ', b'\\x00'), pad not writing five digits (b'a'), y for a cut word (b'   ' foldspaces pad is b'+<Vd,')." },
  { id := "textlibs-binascii-base85-filter", pyFile := "Modules/binascii.c", pyFns := ["binascii_a2b_base85_impl"]
    statement := "a2b_base85(s, alphabet=a, ignorechars=g, canonical=k) gives the bytes of a2b_base85 on s with the ignored bytes (non-alphabet bytes in g) removed and no ignorechars, or the same error, up to the position named in a 'bad Base85 character' or 'Base85 overflow' message; for every byte string and every option."
    source := "Modules/binascii.c:1404-1534; docs of a2b_base85 (ignorechars)", status := .proven
    prop := ``B85FilterLaw, thm := some ``b85FilterLaw_proven
    notes := "TextLibs/BinasciiB85g.lean; keeps the error kind, which b85_filter (toOption) did not. Ignored bytes inside a group, in the last group and after it. Wrong bodies rejected on 3.15.2 by decide witnesses: a group restarted at an ignored byte (b'0\\n0' is b'\\x00'), chunk_len counting a trailing ignored byte (b'000\\n' is two bytes), positions taken from the filtered input (b' ~~~~~' says byte 5, b'\\n\"' says position 1). The overflow position is (raw index of the fifth digit) // 5 * 5, so with ignored bytes it need not be where the hunk starts (b' ~~~~~' says 5; the hunk starts at 1); cosmetic, not recorded as a bug." }
] ++ base64Entries ++ quopriEntries

/-- `Modules/_sre/sre.c`: the Python-facing layer over an engine oracle (ReSre*.lean). -/
def sreEntries : List Entry := [
  { id := "textlibs-re-sre-getstring", pyFile := "Modules/_sre/sre.c", pyFns := ["getstring"]
    statement := "getstring reads a str in its own layout (the narrowest of 1, 2, 4 bytes holding every code point) and any object whose PyBUF_SIMPLE buffer request works as bytes with charsize 1, holding the export; a NULL buffer is ValueError('Buffer is NULL'); anything else is TypeError naming the type cut to 200 characters."
    source := "Modules/_sre/sre.c:502-537", status := .proven
    prop := ``PyLean.TextLibs.Re.Sre.GetstringSpec, thm := some ``PyLean.TextLibs.Re.Sre.getstring_proven
    notes := "ReSre.lean getstring; SObj.badbuf is a memoryview whose PyBUF_SIMPLE request fails. Difftest re.sre (difftest/textlibs_diff.py ReSre, TEXTLIBS_ONLY=re RE_SRE=1): 17000/17000 on seeds 1, 2, 3. Wrong functions rejected on 3.15.2 (difftest/textlibs_re_sre_probe.py, 104/104 agree; check names in parentheses): bytearray refused (gs-bytearray-accepted), a non-contiguous view accepted (gs-noncontig-refused), the type name not cut (gs-trunc200), charsize 1 for every str (gs-charsize)." },
  { id := "textlibs-re-sre-state-init", pyFile := "Modules/_sre/sre.c", pyFns := ["state_init"]
    statement := "state_init takes getstring's error first, then refuses a bytes-like subject for a str pattern and a str subject for a bytes pattern (isbytes -1, a None pattern, takes both), then clamps pos and endpos each into [0, len] without reordering them; the search starts at pos with match_all off and every mark unset."
    source := "Modules/_sre/sre.c:540-616", status := .proven
    prop := ``PyLean.TextLibs.Re.Sre.StateInitSpec, thm := some ``PyLean.TextLibs.Re.Sre.stateInit_proven
    notes := "ReSre.lean stateInit/clamp. Difftest re.sre (difftest/textlibs_diff.py ReSre, TEXTLIBS_ONLY=re RE_SRE=1): 17000/17000 on seeds 1, 2, 3. Wrong functions rejected on 3.15.2 (difftest/textlibs_re_sre_probe.py, 104/104 agree; check names in parentheses): no clamping (si-clamp-neg), endpos < pos swapped (si-no-swap), the type checks dropped (si-str-on-bytes, si-bytes-on-str), the subject read before pos/endpos are converted (si-order)." },
  { id := "textlibs-re-sre-getslice", pyFile := "Modules/_sre/sre.c", pyFns := ["getslice"]
    statement := "getslice on 0 <= a <= b <= len gives the characters a..b, the subject itself exactly when it is an exact str or bytes and the range is all of it, else a new exact str or bytes; bytes with b < a is SystemError (negative size), str with 0 <= b < a a new empty str."
    source := "Modules/_sre/sre.c:637-651", status := .proven
    prop := ``PyLean.TextLibs.Re.Sre.GetsliceSpec, thm := some ``PyLean.TextLibs.Re.Sre.getslice_proven
    notes := "ReSre.lean getslice with PyBytes_FromStringAndSize and PyUnicode_Substring. Identity is the Ident tag, not = on values. Difftest re.sre (difftest/textlibs_diff.py ReSre, TEXTLIBS_ONLY=re RE_SRE=1): 17000/17000 on seeds 1, 2, 3. Wrong functions rejected on 3.15.2 (difftest/textlibs_re_sre_probe.py, 104/104 agree; check names in parentheses): always a copy (gsl-identity, gsl-bytes-identity), the subject itself for a str subclass (gsl-subclass-copy), off-by-one end (sp-groups)." },
  { id := "textlibs-re-sre-state-getslice", pyFile := "Modules/_sre/sre.c", pyFns := ["state_getslice"]
    statement := "state_getslice treats group index as unset when 2(index-1) is at or past lastmark or either mark is unset, giving the empty slice when empty is set and None otherwise; a set group whose start is past its end is SystemError; otherwise getslice of its two marks."
    source := "Modules/_sre/sre.c:654-681", status := .proven
    prop := ``PyLean.TextLibs.Re.Sre.StateGetsliceSpec, thm := some ``PyLean.TextLibs.Re.Sre.stateGetslice_proven
    notes := "ReSre.lean stateGetslice. Difftest re.sre (difftest/textlibs_diff.py ReSre, TEXTLIBS_ONLY=re RE_SRE=1): 17000/17000 on seeds 1, 2, 3. Wrong functions rejected on 3.15.2 (difftest/textlibs_re_sre_probe.py, 104/104 agree; check names in parentheses): None for an unset group in findall (gsl-findall-unset-empty), '' for an unset group in split (gsl-split-unset-none), the group read without the lastmark test (sc-lastindex-reset reads lastindex of a reset state)." },
  { id := "textlibs-re-sre-pattern-error", pyFile := "Modules/_sre/sre.c", pyFns := ["pattern_error"]
    statement := "pattern_error maps status -3 to RecursionError, -9 to MemoryError, -10 to no exception (SystemError from the NULL return), and every other status to RuntimeError('internal error in regular expression engine')."
    source := "Modules/_sre/sre.c:684-707", status := .proven
    prop := ``PyLean.TextLibs.Re.Sre.PatternErrorSpec, thm := some ``PyLean.TextLibs.Re.Sre.patternError_proven
    notes := "ReSre.lean patternError. Not reachable from Python with the real engine except -9 under memory exhaustion; the statement pins all four cases. Wrong functions: RuntimeError for every status (fails -3), -3 and -9 swapped (fails both), an exception set for -10 (fails -10)." },
  { id := "textlibs-re-sre-new-match", pyFile := "Modules/_sre/sre.c", pyFns := ["pattern_new_match"]
    statement := "pattern_new_match on a positive status makes a match object whose span 0 is (start, ptr), whose pos/endpos are the state's, whose lastindex is the engine's, and whose group i is its two marks when set and (-1, -1) when not, with SystemError for a set group whose start is past its end; status 0 is None and a negative status pattern_error's exception."
    source := "Modules/_sre/sre.c:2726-2798", status := .proven
    prop := ``PyLean.TextLibs.Re.Sre.NewMatchSpec, thm := some ``PyLean.TextLibs.Re.Sre.newMatch_proven
    notes := "ReSre.lean newMatch/groupMarks; groupMarks mirrors the group loop :2764-2778 (wrong-span SystemError :2770-2776, else (-1, -1) :2777-2778). Difftest re.sre (difftest/textlibs_diff.py ReSre, TEXTLIBS_ONLY=re RE_SRE=1): 17000/17000 on seeds 8, 9, 10. Wrong functions rejected on 3.15.2 (difftest/textlibs_re_sre_probe.py, 104/104 agree; check names in parentheses): 0 instead of -1 for an unset group (nm-group-unset), lastindex of the last group rather than the engine's (nm-lastindex), unclamped pos/endpos (nm-pos)." },
  { id := "textlibs-re-sre-match-like", pyFile := "Modules/_sre/sre.c", pyFns := ["_sre_SRE_Pattern_prefixmatch_impl", "_sre_SRE_Pattern_fullmatch_impl", "_sre_SRE_Pattern_search_impl"]
    statement := "Pattern.prefixmatch (match), fullmatch and search convert pos then endpos (clinic Py_ssize_t: __index__, then the ssize_t range) before reading the subject, then make one engine call (a search only for search, match_all only for fullmatch) from ptr = start = pos clamped, with the clamped endpos; an engine exception propagates and a status goes to pattern_new_match."
    source := "Modules/_sre/sre.c:782-811, :827-857, :875-903", status := .proven
    prop := ``PyLean.TextLibs.Re.Sre.MatchLikeSpec, thm := some ``PyLean.TextLibs.Re.Sre.matchLike_proven
    notes := "ReSre.lean matchLike; the 3.15 rename match -> prefixmatch (match is the same method, sre.c:3165-3170) is mirrored. Difftest re.sre (difftest/textlibs_diff.py ReSre, TEXTLIBS_ONLY=re RE_SRE=1): 17000/17000 on seeds 1, 2, 3. Scope: the engine (sre_lib.h) is an oracle Eng quantified over; allocation failures are out of the model. Wrong functions rejected on 3.15.2 (difftest/textlibs_re_sre_probe.py, 104/104 agree; check names in parentheses): prefixmatch as search (ml-prefix-anchored), fullmatch without match_all (ml-full), search anchored (ml-search), endpos converted first (ml-pos-first)." },
  { id := "textlibs-re-sre-scanner", pyFile := "Modules/_sre/sre.c", pyFns := ["_sre_SRE_Pattern_scanner_impl", "pattern_scanner", "_sre_SRE_Pattern_finditer_impl"]
    statement := "Pattern.scanner and Pattern.finditer convert pos then endpos and read the subject as search does, then hold a scanner on the state_init state starting at pos clamped, not executing, keeping the subject's buffer export; next() on finditer's iterator is Scanner.search, None ends it for good (StopIteration without another engine call), an exception does not end it."
    source := "Modules/_sre/sre.c:1018-1041, :1055-1063, :2957-2983", status := .proven
    prop := ``PyLean.TextLibs.Re.Sre.FinditerSpec, thm := some ``PyLean.TextLibs.Re.Sre.finditer_proven
    notes := "ReSre.lean scanner/finditer/finditerNext; the iterator is PyCallIter_New(search, None) (Objects/iterobject.c). Difftest re.sre (difftest/textlibs_diff.py ReSre, TEXTLIBS_ONLY=re RE_SRE=1): 17000/17000 on seeds 1, 2, 3. Wrong functions rejected on 3.15.2 (difftest/textlibs_re_sre_probe.py, 104/104 agree; check names in parentheses): start at 0 instead of pos (fi-scanner-pos), the export released at creation (sc-holds-buffer), endpos converted first (fi-pos-err), iteration not stopped at None (fi-stop)." },
  { id := "textlibs-re-sre-scanner-step", pyFile := "Modules/_sre/sre.c", pyFns := ["_sre_SRE_Scanner_prefixmatch_impl", "_sre_SRE_Scanner_search_impl", "scanner_begin", "scanner_end", "state_reset"]
    statement := "Scanner.prefixmatch (match) and search refuse a call while one runs (ValueError, scanner left as it is), return None without an engine call once exhausted, else run the engine from start on the state reset (lastmark, lastindex -1, no repeat; marks kept); status 0 exhausts the scanner, any other moves start to ptr and sets must_advance after an empty match; the executing flag is cleared after every call past the guard."
    source := "Modules/_sre/sre.c:2834-2855, :2866-2904, :2916-2954, :488-499", status := .proven
    prop := ``PyLean.TextLibs.Re.Sre.ScannerStepSpec, thm := some ``PyLean.TextLibs.Re.Sre.scannerStep_proven
    notes := "ReSre.lean scanStep/scannerBegin/scannerEnd/stateReset; ScanStepSpec states the engine's input field by field (ptr and start at the scanner's start, lastmark and lastindex -1, no repeat, no data stack, marks kept), so a stateReset that forgets any of them fails it, and StateResetSpec adds that every group reads unset in the reset state (state_getslice: '' or None; pattern_new_match: (-1, -1)); the loops' Hits uses the same written-out state (ReSreRuns.lean searchIn, reset_eq); the 3.15 rename match -> prefixmatch is mirrored. Difftest re.sre (difftest/textlibs_diff.py ReSre, TEXTLIBS_ONLY=re RE_SRE=1): 17000/17000 on seeds 8, 9, 10. Scope: the engine (sre_lib.h) is an oracle Eng quantified over; allocation failures are out of the model. Wrong functions rejected on 3.15.2 (difftest/textlibs_re_sre_probe.py, 104/104 agree; check names in parentheses): no advance after a match (sc-step2), no must_advance after an empty match (sc-empty-advance), not exhausted after None (sc-exhaust), lastindex not reset (sc-lastindex-reset), lastmark not reset (sc-lastmark-reset, fa-reset-lastmark), match as search (sc-match-anchored)." },
  { id := "textlibs-re-sre-template", pyFile := "Modules/_sre/sre.c", pyFns := ["_sre_template_impl"]
    statement := "_sre.template refuses an even-length or empty list with TypeError('invalid template'); otherwise, when every group index is an int in [0, sys.maxsize], it keeps the first literal and one (index, literal) item per pair, an empty str or bytes literal (subclasses included, not bytearray) dropped, with chunks 1 + 2n less the dropped; else the first pair in order with a bad index decides the error: a non-int (even one with __index__) is TypeError('an integer is required'), an int outside Py_ssize_t is OverflowError, a negative int in range is TypeError('invalid template')."
    source := "Modules/_sre/sre.c:1725-1774", status := .proven
    prop := ``PyLean.TextLibs.Re.Sre.TemplateImplSpec, thm := some ``PyLean.TextLibs.Re.Sre.templateImpl_proven
    notes := "ReSre.lean templateImpl/templateItems (the loop :1744-1766, PyLong_AsSsize_t :1745-1750, the sign test :1751-1754)/emptyLit; ReSreProps.lean templateItems_app_err/templateImpl_at. Difftest re.sre (difftest/textlibs_diff.py ReSre, TEXTLIBS_ONLY=re RE_SRE=1): 17000/17000 on seeds 8, 9, 10. Wrong functions rejected on 3.15.2 (difftest/textlibs_re_sre_probe.py, 128/128 agree; check names in parentheses): even length accepted (tpl-even), negative index accepted (tpl-neg), non-int index as OverflowError (tpl-nonint), __index__ honoured (tpl-index-obj), the last bad pair deciding instead of the first (tpl-first-bad-neg, tpl-first-bad-obj), wraparound of 2**63 (tpl-big), -2**63-1 as invalid template (tpl-big-neg), -2**63 as OverflowError (tpl-min)." },
  { id := "textlibs-re-sre-compile-template", pyFile := "Modules/_sre/sre.c", pyFns := ["compile_template"]
    statement := "compile_template calls re._compile_template(pattern, repl); on TypeError only, a str subclass is retried as an exact str and any other buffer exporter that is not exactly bytes as bytes(repl), whose own failure propagates; other exceptions propagate; a result that is not a template is RuntimeError naming its type."
    source := "Modules/_sre/sre.c:1169-1223", status := .proven
    prop := ``PyLean.TextLibs.Re.Sre.CompileTemplateSpec, thm := some ``PyLean.TextLibs.Re.Sre.compileTemplate_proven
    notes := "ReSre.lean compileTemplate; re._compile_template is a fallible parameter ct (the harness runs the real Lib/re parse_template model). Difftest re.sre (difftest/textlibs_diff.py ReSre, TEXTLIBS_ONLY=re RE_SRE=1): 17000/17000 on seeds 1, 2, 3. Wrong functions rejected on 3.15.2 (difftest/textlibs_re_sre_probe.py, 104/104 agree; check names in parentheses): no retry for a str subclass (ct-str-subclass), no retry for bytearray (ct-bytearray-retry), a retry for a non-buffer (ct-int), the PyBytes_FromObject error swallowed (ct-released)." },
  { id := "textlibs-re-sre-expand", pyFile := "Modules/_sre/sre.c", pyFns := ["expand_template", "_sre_SRE_Match_expand_impl"]
    statement := "expand_template returns the literal object of a template without group references; an index at or past the number of groups is IndexError('no such group'); on a str match with a str template the result is the literal followed, per reference, by the group's text (nothing for a group that did not take part) and the next literal. Match.expand compiles the template first, whose error comes first."
    source := "Modules/_sre/sre.c:3022-3085, :2390-2401", status := .proven
    prop := ``PyLean.TextLibs.Re.Sre.ExpandSpec, thm := some ``PyLean.TextLibs.Re.Sre.expand_proven
    notes := "ReSre.lean expandTemplate/matchExpand, with unicodeJoin; expandItems mirrors the item loop :3046-3065 (index check :3048-3051, group slice :3052-3059, literal :3061-3064). MarksOK (unset or 0 <= start <= end) is what pattern_new_match makes. Difftest re.sre (difftest/textlibs_diff.py ReSre, TEXTLIBS_ONLY=re RE_SRE=1): 17000/17000 on seeds 8, 9, 10. Wrong functions rejected on 3.15.2 (difftest/textlibs_re_sre_probe.py, 104/104 agree; check names in parentheses): 'None' text for an unset group (ex-unset-empty), references joined in the wrong order (ex-order), group 0 for a template without references (ex-literal), bytes templates refused (ex-bytes)." },
  { id := "textlibs-re-sre-findall", pyFile := "Modules/_sre/sre.c", pyFns := ["_sre_SRE_Pattern_findall_impl"]
    statement := "Pattern.findall converts pos then endpos, reads the subject, and returns [] without an engine call when pos clamped is past endpos clamped; for the matches the engine finds while start <= endpos, each search from the reset state at start and the next from the end of the last (must_advance after an empty match), the list is exactly one item per match in order: the whole match string[start:end] with no group, group 1's text with one group, the tuple of all groups' texts with more, an unset group '' or b''; the first item error, then an engine exception or negative status (through pattern_error) of the search that would come next, propagates."
    source := "Modules/_sre/sre.c:916-1000", status := .proven
    prop := ``PyLean.TextLibs.Re.Sre.FindallFullSpec, thm := some ``PyLean.TextLibs.Re.Sre.findallFull_proven
    notes := "ReSre.lean findall/findallLoop/findItem (switch :954-981); ReSreRuns.lean: Hits is the oracle's sequence of successful searches, each from searchIn (the state_reset state written out field by field, ptr = start) and the next from nextFrom (must_advance = ptr == start, start = ptr); Forward (a match in [start, endpos], past start under must_advance) is the only assumption on the oracle and bounds the matches by 2*endpos+1 (hits_length), so the fuel 2*len+4 never runs out. Scope: the engine (sre_lib.h) is an oracle Eng quantified over; allocation failures are out of the model. FindallFullSpec = FindallSpec (argument order, first search) and FindallRunSpec (every match, groupText). Difftest re.sre (difftest/textlibs_diff.py ReSre, TEXTLIBS_ONLY=re RE_SRE=1): 17000/17000 on seeds 8, 9, 10. Wrong functions rejected on 3.15.2 (difftest/textlibs_re_sre_probe.py, 128/128 agree; check names in parentheses): the segment before each match instead of the match (fa-whole-match gives ['x', 'y']), the whole match for a one-group pattern (fa-group1-not-whole), stopping after one match (fa-all-matches), no must_advance after an empty match (fa-empty-advance loops or repeats ''), no state_reset of lastmark (fa-reset-lastmark), None for an unset group (fa-unset-empty), engine called when pos > endpos (fa-pos-gt-end), a 1-tuple for one group (fa-shape1), tuples for no group (fa-shape0)." },
  { id := "textlibs-re-sre-split", pyFile := "Modules/_sre/sre.c", pyFns := ["_sre_SRE_Pattern_split_impl"]
    statement := "Pattern.split converts maxsplit before reading the subject; a negative maxsplit splits nothing and, like a first search that finds nothing, gives the one-item list of the whole subject (the subject itself for an exact str or bytes); for the matches the engine finds while maxsplit is 0 or fewer than maxsplit were made, each search from the reset state and the next from the end of the last (must_advance after an empty match), the list is, per match in order, the segment from the end of the previous match (0 for the first) to its start, then its groups (None when unset), and last the rest from the end of the last match to endpos, even when empty; slice errors, then an engine exception or negative status of the next search, propagate."
    source := "Modules/_sre/sre.c:1075-1166", status := .proven
    prop := ``PyLean.TextLibs.Re.Sre.SplitFullSpec, thm := some ``PyLean.TextLibs.Re.Sre.splitFull_proven
    notes := "ReSre.lean split/splitLoop; ReSreRuns.lean: Hits is the oracle's sequence of successful searches, each from searchIn (the state_reset state written out field by field, ptr = start) and the next from nextFrom (must_advance = ptr == start, start = ptr); Forward (a match in [start, endpos], past start under must_advance) is the only assumption on the oracle and bounds the matches by 2*endpos+1 (hits_length), so the fuel 2*len+4 never runs out. Scope: the engine (sre_lib.h) is an oracle Eng quantified over; allocation failures are out of the model. SplitFullSpec = SplitSpec (argument order, first search, negative maxsplit) and SplitRunSpec (every match, splitPieces/endOf). Difftest re.sre (difftest/textlibs_diff.py ReSre, TEXTLIBS_ONLY=re RE_SRE=1): 17000/17000 on seeds 8, 9, 10. Wrong functions rejected on 3.15.2 (difftest/textlibs_re_sre_probe.py, 128/128 agree; check names in parentheses): the matched text instead of the segment before it (sp-segment gives ['-', '-', 'c']), stopping after one match (sp-segment, sp-maxsplit2), group items dropped or only for the first match (sp-groups-each, sp-groups), no must_advance (sp-empty-advance), the tail dropped when empty (sp-tail-empty), negative maxsplit as unlimited (sp-neg), maxsplit ignored (sp-max), a copy of the subject (sp-identity), the subject read first (sp-maxsplit-first)." },
  { id := "textlibs-re-sre-sub", pyFile := "Modules/_sre/sre.c", pyFns := ["pattern_subx", "_sre_SRE_Pattern_sub_impl", "_sre_SRE_Pattern_subn_impl"]
    statement := "Pattern.sub/subn convert count, then make the filter (a callable as is; a str or buffer without a backslash used as is; otherwise re._compile_template, a template without references being its literal), then read the subject; for the matches the engine finds while count is 0 or fewer than count were made, each search from the reset state and the next from the end of the last (must_advance after an empty match), the result joins (with the empty slice as joiner, the joiner itself when nothing is left) per match in order the non-empty segment from the end of the previous match to its start and the replacement (the literal repl itself, the template expanded on the pattern_new_match match object, or the k-th callable call's result on it, None adding nothing), then the non-empty rest after the last match; subn pairs it with the number of matches, sub returns it alone; piece errors, then an engine exception or negative status of the next search, propagate; nothing replaced gives an exact str or bytes subject itself."
    source := "Modules/_sre/sre.c:1228-1420, :1436-1443, :1459-1467", status := .proven
    prop := ``PyLean.TextLibs.Re.Sre.SubFullSpec, thm := some ``PyLean.TextLibs.Re.Sre.subFull_proven
    notes := "ReSre.lean subx/subFilter (:1249-1288)/subLoop/subPre (:1324-1335)/subItem (:1337-1356)/subxFinish (:1372-1407); ReSreRuns.lean: Hits is the oracle's sequence of successful searches, each from searchIn (the state_reset state written out field by field, ptr = start) and the next from nextFrom (must_advance = ptr == start, start = ptr); Forward (a match in [start, endpos], past start under must_advance) is the only assumption on the oracle and bounds the matches by 2*endpos+1 (hits_length), so the fuel 2*len+4 never runs out. Scope: the engine (sre_lib.h) is an oracle Eng quantified over; allocation failures are out of the model. SubFullSpec = SubSpec (argument order, filter choice, first search, nothing replaced) and SubRunSpec (every match through subPieces, subPre/subItem stated case by case, the join written out, subn's count = number of matches). Difftest re.sre (difftest/textlibs_diff.py ReSre, TEXTLIBS_ONLY=re RE_SRE=1): 17000/17000 on seeds 8, 9, 10. Wrong functions rejected on 3.15.2 (difftest/textlibs_re_sre_probe.py, 128/128 agree; check names in parentheses): the matched text instead of the replacement or the segments dropped (sub-segments gives 'abcbd' or 'XX'), stopping after one match (sub-segments gives ('aXcbd', 1)), the subject returned unchanged with n counted (sub-segments), the template expanded on the first match only (sub-template-each), the callable given the wrong match (sub-callable-each), no must_advance (sub-empty-advance), bytes joined as str (sub-bytes), negative count as unlimited (sub-neg), count ignored (sub-count), a copy when nothing matches (sub-identity), callable exception swallowed (sub-callable-raise), subject read before the filter (sub-filter-before-subject), a backslash-free repl compiled (sub-literal-nocompile), None from the callable as 'None' (sub-none-callable)." },
  { id := "textlibs-re-sre-hash", pyFile := "Modules/_sre/sre.c", pyFns := ["pattern_hash"]
    statement := "hash(Pattern) propagates hash(pattern)'s exception, else is the 64-bit XOR of that hash, the hash of the code bytes, flags, isbytes and the code size, -1 mapped to -2; so patterns with equal flags, kind and code and equal pattern hashes hash alike."
    source := "Modules/_sre/sre.c:3089-3111", status := .proven
    prop := ``PyLean.TextLibs.Re.Sre.PatternHashSpec, thm := some ``PyLean.TextLibs.Re.Sre.patternHash_proven
    notes := "ReSreObj.lean patternHash with Py_HashBuffer as a parameter (difftest passes hash(bytes(code)) from Python). Difftest re.sre (difftest/textlibs_diff.py ReSre, TEXTLIBS_ONLY=re RE_SRE=1): 17000/17000 on seeds 1, 2, 3. Wrong functions rejected on 3.15.2 (difftest/textlibs_re_sre_probe.py, 104/104 agree; check names in parentheses): flags left out (h-flags), the pattern's error swallowed (h-unhashable), -1 kept (contradicts the never -1 clause)." },
  { id := "textlibs-re-sre-richcompare", pyFile := "Modules/_sre/sre.c", pyFns := ["pattern_richcompare"]
    statement := "Pattern comparison implements only == and != between pattern objects (NotImplemented otherwise); the same object is equal without looking at its pattern; otherwise equal means same flags, kind and code and then pattern == pattern (which may raise), and != is the negation."
    source := "Modules/_sre/sre.c:3114-3160", status := .proven
    prop := ``PyLean.TextLibs.Re.Sre.RichcompareSpec, thm := some ``PyLean.TextLibs.Re.Sre.patternRichcompare_proven
    notes := "ReSreObj.lean patternRichcompare; pattern == pattern is a fallible parameter. Difftest re.sre (difftest/textlibs_diff.py ReSre, TEXTLIBS_ONLY=re RE_SRE=1): 17000/17000 on seeds 1, 2, 3. Wrong functions rejected on 3.15.2 (difftest/textlibs_re_sre_probe.py, 104/104 agree; check names in parentheses): flags ignored (rc-ne), < implemented (rc-lt), pattern compared before identity (rc-identity-first), the pattern's exception swallowed (rc-raises), pattern compared before the flags (rc-code-first)." },
  { id := "textlibs-re-sre-compile", pyFile := "Modules/_sre/sre.c", pyFns := ["_sre_compile_impl", "pattern_groupindex"]
    statement := "_sre.compile checks flags (C int), code (list), groups (Py_ssize_t), groupindex (dict), indexgroup (tuple) in that order, then the code words in order (negative, past unsigned long, past 32 bits, non-int each with its own error), then the pattern (None gives isbytes -1, else getstring), then the validator; it keeps groupindex only when not empty and indexgroup only with it, so Pattern.groupindex is a live read-only view of that dict or a new empty dict."
    source := "Modules/_sre/sre.c:1627-1710, :1604-1610", status := .proven
    prop := ``PyLean.TextLibs.Re.Sre.CompileSpec, thm := some ``PyLean.TextLibs.Re.Sre.compile_proven
    notes := "ReSreObj.lean sreCompile/codeWord/patternGroupindex; the validator is ReApi.lean validate (proven in textlibs-re-sre-validate). Difftest re.sre (difftest/textlibs_diff.py ReSre, TEXTLIBS_ONLY=re RE_SRE=1): 17000/17000 on seeds 1, 2, 3. Wrong functions rejected on 3.15.2 (difftest/textlibs_re_sre_probe.py, 104/104 agree; check names in parentheses): flags checked after code (c-flags-first), negative word wrapped (c-neg), 32-bit truncation (c-32), unsigned-long overflow as size limit (c-64), pattern read before the code (c-pattern-after-code), a copy of groupindex (gi-live), a shared empty dict (gi-empty-new)." },
  { id := "textlibs-re-sre-pattern-repr", pyFile := "Modules/_sre/sre.c", pyFns := ["pattern_repr"]
    statement := "repr of a pattern object, for every pattern object and every outcome of repr(pattern): an error of repr(pattern) is the result; otherwise 're.compile(' + the first 200 characters of repr(pattern) + (', ' + items joined by '|', when there are items) + ')', where the items are the names of the set flags among re.IGNORECASE..re.ASCII in table order, then the bits outside 0x1fe in hex; the flags are taken as unsigned 32 bits, less re.UNICODE for a str pattern whose flags hold UNICODE and neither LOCALE nor ASCII."
    source := "Modules/_sre/sre.c:1520-1598", status := .proven
    prop := ``PyLean.TextLibs.Re.Sre.PatternReprExact, thm := some ``PyLean.TextLibs.Re.Sre.patternReprExact_proven
    notes := "ReSreObj.lean patternRepr (u32 for the int flags that %x and &= ~ read, :1540; the UNICODE omission :1542-1546; flagItems the loop :1552-1565 with its clearing :1563; the hex item :1566-1576; join and %.200R :1578-1593). ReSreRepr.lean flagItems_eq: the clearing loop is a filter plus one mask (fold_gen, by induction), so the spec has no loop. Scope: repr(pattern) is an input (reprOf in the difftest); the allocation failures (:1549, :1555, :1559, :1568, :1572, :1582, :1586) are out of the model. Difftest re.sre op reprf (RE_SRE=1 RE_SRE_OP=getitem,reprf: _sre.compile(obj, flags, [SUCCESS], 0, {}, ()) with random flag bits including 1, 512, 2**30, 2**31, negative flags, patterns of 0-260 characters) and op repr: 17000/17000 on seeds 1, 2, 3. Wrong functions rejected on 3.15.2 (difftest/textlibs_re_sre_probe.py, 176/176): UNICODE always shown (r-str-unicode), UNICODE dropped for bytes or None too (r-bytes-unicode, r-none-unicode) or with ASCII set (r-str-unicode-ascii), items in bit order of the argument or sorted by name (r-order), hex of all the flags instead of the rest (r-rest, r-neg), signed hex (r-min), no 200 cut (r-trunc)." },
  { id := "textlibs-re-sre-match-getitem", pyFile := "Modules/_sre/sre.c", pyFns := ["match_getitem"]
    statement := "m[key], for every match object and key: the group the key names when it exists (0 <= i < groups+1, no negative indexing), as match_getslice_by_index gives it (None for a group that did not take part); IndexError('no such group') when the key names no group or one out of range, however large the int; the key's own error otherwise (its __index__ raising, an unhashable key or a raising __hash__ only when the pattern has named groups, OverflowError for a name bound to an int outside Py_ssize_t). Hypothesis (type invariant): at most PY_SSIZE_T_MAX groups."
    source := "Modules/_sre/sre.c:2439-2444, match_getslice :2368-2378, match_getindex :2333-2366, PyNumber_AsSsize_t Objects/abstract.c:1467-1515", status := .proven
    prop := ``PyLean.TextLibs.Re.Sre.MatchGetitemExact, thm := some ``PyLean.TextLibs.Re.Sre.matchGetitemExact_proven
    notes := "ReSreObj.lean GKey, numberAsSsizeClip (the NULL-err clipping :1495-1503), matchGetindexO (PyIndex_Check :2342-2343, the groupindex lookup :2348-2353, the check and the pending error :2355-2361), matchGetitem; getsliceByIndex is match_getslice_by_index (:2302-2331). ReSreRepr.lean keyGroup states the key's meaning without the clip, MatchGetitemExact. Scope: a non-int groupindex value (:2350) and a key whose __eq__ raises during the lookup are out of the model; GKey.index (.noIndex _) is not an index key (PyIndex_Check false) and the difftest never sends it. Difftest re.sre op getitem (ints 0..4, -1, -2, 2**31, +-2**63, 2**64, +-10**30, bool, __index__ returning, raising or returning a float, names present and absent, [], a raising __hash__, 1.5; patterns with and without named groups): 17000/17000 on seeds 1, 2, 3 (with reprf). Wrong functions rejected on 3.15.2 (textlibs_re_sre_probe.py): OverflowError for a huge int (g-huge, g-hugeneg), Python-style negative indexing (g-neg), '' for an unset group (g-unset), bool by name (g-bool), TypeError for an unhashable key without named groups (g-unh-plain) or IndexError with them (g-unh-named), the __index__ error swallowed (g-index-raises), the name's OverflowError clipped (g-name-overflow), float accepted (g-float)." },
  { id := "textlibs-re-sre-category", pyFile := "Modules/_sre/sre.c", pyFns := ["sre_category"]
    statement := "sre_category, for every category code, every unsigned int character and every locale: codes 0, 2, ..., 16 accept exactly the ASCII digits; space and \\t to \\r; ASCII letters, digits and _; \\n; the characters below 256 for which the locale's isalnum is not 0, and _; the Unicode decimal digits; the 29 Unicode white space characters; the Unicode alphanumerics and _; the 10 Unicode line boundaries. Each odd code accepts exactly the others, and any other code accepts nothing. In the C locale the function is the one the engine model runs."
    source := "Modules/_sre/sre.c:183-228, the macros :135-142, :152-153, :167-171, sre_isalnum :61-67, Modules/_sre/sre_constants.h:70-87", status := .proven
    prop := ``PyLean.TextLibs.Re.Sre.CategoryExact, thm := some ``PyLean.TextLibs.Re.Sre.categoryExact_proven
    notes := "ReSreCat.lean sreCategoryL, with isalnum/tolower/toupper of the current LC_CTYPE as a parameter (CLoc: any functions from int to int; on macOS the wctype.h ones after btowc). The decimal digits and alphanumerics are those of the unicodectype.c model (UnicodeObj.toDecimalDigit, isAlnum). Difftest re.sre ops live and cat (difftest/textlibs_diff.py, ReSre.gen_live and gen_cat; TEXTLIBS_ONLY=re RE_SRE=1 RE_SRE_OP=live,cat): 24000/24000 on seeds 1 and 2 (12 characters for each of the 18 codes, LC_CTYPE C, C.UTF-8 and a localedef ISO-8859-1 locale, its ctype.h tables read with ctypes). category_unique: nothing else satisfies the statement. Wrong functions rejected in Lean (wrongCategory): true for every even code, the ASCII digits for the Unicode category, an unknown code that accepts, the locale ignored." },
  { id := "textlibs-re-sre-char-loc-ignore", pyFile := "Modules/_sre/sre.c", pyFns := ["char_loc_ignore"]
    statement := "char_loc_ignore, for every locale and any two characters: they match exactly when they are the same, or the character is below 256 and the locale's tolower or toupper of it is the pattern character. In the C locale two different characters match exactly when they are the two cases of one ASCII letter, and the function is the one the engine model runs."
    source := "Modules/_sre/sre.c:230-236, sre_lower_locale and sre_upper_locale :155-163, sre_tolower and sre_toupper :69-83", status := .proven
    prop := ``PyLean.TextLibs.Re.Sre.CharLocIgnoreExact, thm := some ``PyLean.TextLibs.Re.Sre.charLocIgnoreExact_proven
    notes := "ReSreCat.lean charLocIgnoreL over the same CLoc parameter, no hypothesis on the locale. Difftest re.sre ops live and cat (difftest/textlibs_diff.py, ReSre.gen_live and gen_cat; TEXTLIBS_ONLY=re RE_SRE=1 RE_SRE_OP=live,cat): 24000/24000 on seeds 1 and 2 (LITERAL_LOC_IGNORE with any pattern character, the same three locales). Wrong functions rejected in Lean (wrongCharLocIgnore): everything matches, a digit does not match itself, only the lower case tried, the locale not asked above 127." },
  { id := "textlibs-re-sre-ascii-case", pyFile := "Modules/_sre/sre.c", pyFns := ["_sre_ascii_iscased_impl", "_sre_ascii_tolower_impl"]
    statement := "_sre.ascii_iscased(x) and _sre.ascii_tolower(x), for every argument: an exception of the conversion to an int (__index__ raising, missing or returning no int) goes out; an integer outside the C int range is OverflowError; any other integer, negative ones included, is cased exactly when it is the code of an ASCII letter, and maps to itself, or to 32 more for A to Z."
    source := "Modules/_sre/sre.c:433-439, :465-470, sre_lower_ascii :144-147, PyLong_AsInt in Modules/_sre/clinic/sre.c.h", status := .proven
    prop := ``PyLean.TextLibs.Re.Sre.AsciiCaseExact, thm := some ``PyLean.TextLibs.Re.Sre.asciiCaseExact_proven
    notes := "ReSreCat.lean asciiIscasedImpl and asciiTolowerImpl with the casts int to unsigned int and back, asciiIscasedF and asciiTolowerF with the clinic conversion (intArg). Difftest re.sre op uni (functions aic and ail): 20000/20000 on seed 3 with RE_SRE=1. Wrong functions rejected in Lean (wrongAsciiIscased, wrongAsciiTolower): -1 raises, -1 is cased, only the low byte looked at, a large int wraps; 0 for 200, -1 returned unsigned, an error of __index__ swallowed." },
  { id := "textlibs-re-sre-match-index", pyFile := "Modules/_sre/sre.c", pyFns := ["match_getindex", "match_getslice_by_index", "match_getslice"]
    statement := "Which group an argument names, and the group's slice. No argument (NULL): group 0. An object with __index__ is converted once and names the group of that number, however large; any other object is looked up in groupindex when the pattern has one, where an int value names the group (OverflowError outside Py_ssize_t) and no value, or one that is no int, names none. A number that is no group and an object that names none are IndexError('no such group'); what __index__ or the lookup raises goes out unchanged. The slice is the default object itself when the subject is None or the group did not take part; otherwise the subject is read again: characters start to end, cut to its present length, the subject itself when it is an exact str or bytes and the slice is all of it, a new str or bytes otherwise, the buffer released after it; a subject without a buffer now is TypeError, a view without memory ValueError. match_getslice is the first and then the second with the caller's default."
    source := "Modules/_sre/sre.c:2333-2366, :2301-2331, :2368-2378, getstring :502-537, getslice :637-651, PyNumber_AsSsize_t Objects/abstract.c:1467-1515", status := .proven
    prop := ``PyLean.TextLibs.Re.Sre.Live.MatchIndexBody, thm := some ``PyLean.TextLibs.Re.Sre.Live.matchIndexBody_proven
    notes := "ReSreMatch.lean getindexE (indexNumE the conversion), getsliceByIndexE, getsliceE. Scope: the matching engine is not modelled in this entry: a match object is its stored marks (type invariant MarksOK: group 0 exists, a group is (-1, -1) or 0 <= start <= end, at most PY_SSIZE_T_MAX groups), its subject and its pattern's groupindex. Every other step (__index__, a dict lookup with the key's hash and comparisons, the buffer request and its release) is any function of a state, so it may raise anything, shorten or release the subject, or answer differently next time. Allocation failures are out of the model. Difftest re.sre ops live and cat (difftest/textlibs_diff.py, ReSre.gen_live and gen_cat; TEXTLIBS_ONLY=re RE_SRE=1 RE_SRE_OP=live,cat): 24000/24000 on seeds 1 and 2: scripted arguments (ints to 10**30, __index__ and __hash__ that raise, shorten the bytearray, release the memoryview or add a name, unhashable keys, floats), groupindex dicts with int and float keys and values that are no int or out of range, a subject with a Python __buffer__ that raises or shrinks; the outcome and the log of every call are compared. getindex_unique, slice_unique, getslice_unique: nothing else satisfies the statements. Wrong functions rejected in Lean (ReSreMatchWrong.lean): NULL refused, negative numbers from the end, names not looked up, the error of __index__ replaced, OverflowError for a huge int; the default ignored, '' for an unset group, the subject not read again, the buffer kept, always a copy; a bad group giving the default, the subject read before __index__ ran." },
  { id := "textlibs-re-sre-match-groups", pyFile := "Modules/_sre/sre.c", pyFns := ["match_group", "_sre_SRE_Match_groups_impl", "_sre_SRE_Match_groupdict_impl"]
    statement := "m.group() is the whole match, m.group(a) the group a names, m.group(a, b, ...) a tuple of one item for each argument in order, None for a group that did not take part. m.groups(default) is the tuple of the groups 1, 2, ..., one item for each group of the pattern. m.groupdict(default) is {} without named groups; otherwise it walks the live groupindex and stores, for each key in that order, the item of the group that the key names (as group(key) finds it). In both the default object stands for a group that did not take part. In all three the first step that raises ends the call with its exception and nothing later runs. For an ordinary match: groupdict has exactly the names of groupindex in its order, each with its group's slice or the default."
    source := "Modules/_sre/sre.c:2403-2437, :2455-2477, :2489-2525", status := .proven
    prop := ``PyLean.TextLibs.Re.Sre.Live.MatchGroupsBody, thm := some ``PyLean.TextLibs.Re.Sre.Live.matchGroupsBody_proven
    notes := "ReSreMatch.lean groupE, groupsE, groupdictE; MatchPlain is the reading of the documentation for a subject that stays as it is and a groupindex of distinct names (plain_w0 shows its hypotheses hold of a world). Scope: the matching engine is not modelled in this entry: a match object is its stored marks (type invariant MarksOK: group 0 exists, a group is (-1, -1) or 0 <= start <= end, at most PY_SSIZE_T_MAX groups), its subject and its pattern's groupindex. Every other step (__index__, a dict lookup with the key's hash and comparisons, the buffer request and its release) is any function of a state, so it may raise anything, shorten or release the subject, or answer differently next time. Allocation failures are out of the model. The loop over the live groupindex has fuel; a walk that never ends is left open. Difftest re.sre ops live and cat (difftest/textlibs_diff.py, ReSre.gen_live and gen_cat; TEXTLIBS_ONLY=re RE_SRE=1 RE_SRE_OP=live,cat): 24000/24000 on seeds 1 and 2. group_unique, groups_unique, groupdict_unique: nothing else satisfies the statements. Wrong functions rejected in Lean (ReSreMatchWrong.lean): only the first item, group() refused, a 1-tuple for one argument, None for a bad group in a longer call, arguments taken from the last; the default ignored, group 0 included, a last None left out, an extra item; the order reversed, unset groups left out, an extra key, a bad number skipped." },
  { id := "textlibs-re-sre-match-span", pyFile := "Modules/_sre/sre.c", pyFns := ["_sre_SRE_Match_start_impl", "_sre_SRE_Match_end_impl", "_sre_SRE_Match_span_impl"]
    statement := "m.start(g), m.end(g) and m.span(g) are the start mark, the end mark and the pair of the two of the group that g names (group 0 without an argument), so -1, -1 and (-1, -1) for a group that did not take part; g is converted or looked up once, and every failure of that (IndexError for no such group, its own exception otherwise) goes out. The subject is not read."
    source := "Modules/_sre/sre.c:2536-2548, :2559-2571, :2599-2611, _pair :2573-2587", status := .proven
    prop := ``PyLean.TextLibs.Re.Sre.Live.MatchSpanBody, thm := some ``PyLean.TextLibs.Re.Sre.Live.matchSpanBody_proven
    notes := "ReSreMatch.lean startE, endE, spanE over getindexE, which textlibs-re-sre-match-index states. Scope: the matching engine is not modelled in this entry: a match object is its stored marks (type invariant MarksOK: group 0 exists, a group is (-1, -1) or 0 <= start <= end, at most PY_SSIZE_T_MAX groups), its subject and its pattern's groupindex. Every other step (__index__, a dict lookup with the key's hash and comparisons, the buffer request and its release) is any function of a state, so it may raise anything, shorten or release the subject, or answer differently next time. Allocation failures are out of the model. Difftest re.sre ops live and cat (difftest/textlibs_diff.py, ReSre.gen_live and gen_cat; TEXTLIBS_ONLY=re RE_SRE=1 RE_SRE_OP=live,cat): 24000/24000 on seeds 1 and 2. start_unique, end_unique, span_unique: nothing else satisfies the statements. Wrong functions rejected in Lean (ReSreMatchWrong.lean): 0 for an unset group, the end for the start, a missing argument refused, -1 for a bad group; end always 0, cut to the present subject, the length of the slice; span always (0, 0), swapped, (0, 0) for an unset group, the argument converted twice." },
  { id := "textlibs-re-sre-validate", pyFile := "Modules/_sre/sre.c", pyFns := ["_validate_charset", "_validate_inner", "_validate_outer", "_validate"]
    statement := "For every code list of 32-bit words shorter than 2**32 and every groups value, _sre.compile's validator accepts exactly the code of the grammar OuterOK: 0 <= groups <= SRE_MAXGROUPS, a last word SUCCESS, and before it a sequence of ops (Seq) in which every skip stays inside its enclosing block, MARK < 2*groups, GROUPREF < groups, AT and CATEGORY arguments in range, IN sets end with FAILURE, repeat and assert bodies end with their closing op, min <= max, branch alternatives end with JUMPs to one common target, INFO flags are 0, PREFIX, PREFIX|LITERAL or CHARSET with a prefix and overlap table (entries < prefix length) or a set ending exactly at the skip target, and only a GROUPREF_EXISTS then-part ends with a JUMP; and every other code raises RuntimeError('invalid SRE code'), unless it is OobReach: the outer checks pass and the validator's walk (Reach, defined on the grammar: past whole valid ops, into a branch alternative, repeat, atomic, assert or GROUPREF_EXISTS body once the checks C makes before descending have passed) reaches, every earlier check passing, an IN op (IN, IN_IGNORE, IN_UNI_IGNORE, IN_LOC_IGNORE) whose skip is below 2, or an INFO op with a skip below 6, flags PREFIX or PREFIX|LITERAL, no failing overlap entry inside the array and an overlap table running past its end (the two reads in which the C validator itself leaves the array; no claim there)."
    source := "Modules/_sre/sre.c:1843-2265 (the validator; GET_OP/GET_ARG/GET_SKIP_ADJ :1815-1840; the out-of-array reads code[skip-2] :2008 and the overlap loop :2052-2055 after newcode :2022 and the checks :2045, :2049), the comment :1776-1798", status := .proven
    prop := ``PyLean.TextLibs.Re.Validate.ValidateExact, thm := some ``PyLean.TextLibs.Re.Validate.validateExact_proven
    notes := "ReApi.lean vCharset (_validate_charset :1843-1926, its switch by csKind), vInner/vLoop (_validate_inner :1930-2243, the while :1942-2239, its switch by opKind), vBranch (the for(;;) :2076-2096), vInfo/vPrefix/vOverlap (INFO :2013-2071), vBlocks (:1881-1884, little-endian bytes), vSkip (GET_SKIP_ADJ with SRE_CODE skip-adj and (uintptr_t)(end-code)), word32 for every code += skip-k and for offset = arg*8 (:1886), vOuter (:2246-2252), validate (:2255-2265). ReSreValidate.lean: soundness (sound, fuel induction), completeness (complete), fuel adequacy (loop_nf), vOuter_ok_iff; OobReach (Item, Reach, BrReach, BadAt) is reachability on the grammar, independent of the mirror: Reach c g lo hi p e holds for the first op of a block (here), after an Item (the premises of a Seq constructor, so every check of that op passed), and into a body (branch alternative via BrReach.body/next with Br.alt's premises, REPEAT_ONE, REPEAT, ATOMIC_GROUP, ASSERT, GROUPREF_EXISTS then and else parts) with exactly the checks C makes before descending (GET_SKIP bounds, min <= max, group < groups, GET_SKIP_ADJ(1), then-part valid and ending with a JUMP); BadAt is (a) IN with p+1 < e and skip < 2 (:2008) or (b) INFO with p+6 < e, skip < 6, flags 1 or 3, every in-array overlap entry < plen and the table past the array (:2022, :2045, :2049, :2052-2055). loop_reach/info_no/prefix_no (with no_vOverlap_fail)/cs_no/vOuter_oob prove the mirror's oob needs OobReach; inOneCode_oob ([IN 1, SUCCESS]) shows it is reached. ValidatorSpec v: (v accepts iff OuterOK) and (not OuterOK, not OobReach -> RuntimeError('invalid SRE code')); ValidateExact = ValidatorSpec validate. Wrong validators rejected in Lean: crashOnInShape_rejected (crashes wherever an IN-kind word is followed by a word < 2, the validator the position-blind predicate let through; input [MARK 0, LITERAL 35, SUCCESS] with 0 groups, rejected at the MARK check :1951-1953, not OobReach by reach_mark), crashOnMark_rejected (crashes on MARK >= 2*groups, input [MARK 0, SUCCESS] with 0 groups), crashOnInvalid_rejected (crashes on every rejected code), raiseOnValid_rejected (raises for the valid [SUCCESS]), acceptShortIn_rejected (accepts [IN 3, LITERAL 97, FAILURE, SUCCESS], whose skip is too short for its set and reads nothing outside the array). Scope: little-endian table bytes; 64-bit SRE_MAXREPEAT/SRE_MAXGROUPS (sre.h:19-20). Difftest re.validate (difftest/textlibs_diff.py, TEXTLIBS_ONLY=re RE_SRE=1 RE_VALIDATE=1: re._compiler code with 0-3 mutations, insertions, deletions, truncation, groups varied; only OobReach code filtered, by a Python walk of the validator computing the same predicate, oob_reach): 17000/17000 on seeds 19, 20, 21. Wrong functions rejected on 3.15.2 (difftest/textlibs_re_sre_probe.py, 181/181 agree; check names in parentheses): always fail (v-ok, v-in-ok, v-branch-ok, v-success-only), MARK checked against groups instead of 2*groups (v-mark-2g) or not at all (v-mark), a crash instead of RuntimeError (v-mark-raise, v-mark-lit35), GROUPREF unchecked (v-groupref), IN without its FAILURE check (v-in-failure), a too-short IN skip accepted (v-in-short), an INFO prefix with a short skip read inside the array accepted (v-info-short-inarray), a top-level JUMP accepted (v-jump-end), branch targets not compared (v-branch-target), REPEAT and POSSESSIVE_REPEAT closers swapped (v-repeat-success, v-possessive-until), min > max accepted (v-min-max), any INFO flags (v-info-flags), the block count checked in 64 bits (v-big-wrap), negative or too many groups (v-groups-neg, v-groups-over), no final SUCCESS (v-no-success, v-empty); a ValueError or another message fails the second conjunct." },
  { id := "textlibs-re-sre-bigcharset-wrap", pyFile := "Modules/_sre/sre.c", pyFns := ["_validate_charset"]
    statement := "Every BIGCHARSET that _validate_charset accepts is followed, after its 64-word table, by the blocks of 8 words its block count promises (the engine, sre_lib.h:151-167, reads block b at set[b*8..] and skips count*8 words)."
    source := "Modules/_sre/sre.c:1875-1890 (comment :1880, offset = arg * (256/SRE_CODE_BITS) :1886 in SRE_CODE offset :1848)", status := .refuted
    prop := ``PyLean.TextLibs.Re.Validate.BigcharsetFits, thm := some ``PyLean.TextLibs.Re.Validate.bigcharsetFits_refuted
    bug := some "textlibs-re-bigcharset-count-wrap"
    notes := "ReSreValidate.lean: bigWrapSet ([BIGCHARSET, 2**29] and a 64-word zero table, no block) is accepted by vCharset because 2**29 * 8 is 0 as an SRE_CODE; bigWrapCode_accepted and bigWrapCode_one_rejected show the whole code accepted by validate with count 2**29 and rejected with count 1, as the reproducer prints on 3.15.2 and main (probe v-big-wrap, v-big-one). Not reachable through re: the compiler emits at most 256 blocks." },
  { id := "textlibs-re-sre-last", pyFile := "Modules/_sre/sre.c", pyFns := ["match_lastindex_get", "match_lastgroup_get"]
    statement := "Match.lastindex is the engine's index when it is >= 0, else None; Match.lastgroup is the indexgroup item of that index when the pattern has an indexgroup and the index is inside it, else None."
    source := "Modules/_sre/sre.c:2675-2696", status := .proven
    prop := ``PyLean.TextLibs.Re.Sre.LastSpec, thm := some ``PyLean.TextLibs.Re.Sre.last_proven
    notes := "ReSreObj.lean matchLastindex/matchLastgroup. Difftest re.sre (difftest/textlibs_diff.py ReSre, TEXTLIBS_ONLY=re RE_SRE=1): 17000/17000 on seeds 1, 2, 3. Wrong functions rejected on 3.15.2 (difftest/textlibs_re_sre_probe.py, 104/104 agree; check names in parentheses): 0 for no group (li-none), the name of the last named group rather than of lastindex (lg-unnamed), a name for an unnamed pattern (lg-none), None for a named one (lg-name)." },
  { id := "textlibs-re-sre-regs", pyFile := "Modules/_sre/sre.c", pyFns := ["match_regs_get", "match_regs", "_pair"]
    statement := "Match.regs is the tuple of all group spans, item i being _pair(mark[2i], mark[2i+1]) = (start, end) of group i; for a match pattern_new_match made, item 0 is the match's (start, end) and item i+1 is group i+1's two marks when set and (-1, -1) when not; the first access makes the tuple and caches it, every later access returns that same object."
    source := "Modules/_sre/sre.c:2699-2706, :2614-2636, :2574-2587", status := .proven
    prop := ``PyLean.TextLibs.Re.Sre.RegsSpec, thm := some ``PyLean.TextLibs.Re.Sre.regs_proven
    notes := "ReSreObj.lean pair (_pair, :2574-2587: two PyLong_FromSsize_t, _PyTuple_FromPairSteal; its only branches allocation failures) / matchRegs (match_regs, :2614-2636) / matchRegsGet; ReSreProps.lean newMatch_marks ties the marks to pattern_new_match. Difftest re.sre (difftest/textlibs_diff.py ReSre, TEXTLIBS_ONLY=re RE_SRE=1): 17000/17000 on seeds 8, 9, 10. Wrong functions rejected on 3.15.2 (difftest/textlibs_re_sre_probe.py, 104/104 agree; check names in parentheses): a new tuple per access (regs-cached), unset group as (0, 0) (regs-content), pair reversed (pair-span, regs-pair-order), group 0 left out or a set group as (-1, -1) (regs-group0)." },
  { id := "textlibs-re-sre-match-repr", pyFile := "Modules/_sre/sre.c", pyFns := ["match_repr"]
    statement := "repr(Match) is '<re.Match object; span=(a, b), match=R>' with (a, b) the span of group 0 and R the repr of the matched text cut to 50 characters, str and bytes alike."
    source := "Modules/_sre/sre.c:2709-2722", status := .proven
    prop := ``PyLean.TextLibs.Re.Sre.MatchReprSpec, thm := some ``PyLean.TextLibs.Re.Sre.matchRepr_proven
    notes := "ReSreObj.lean matchRepr; re.Match is tp_name (Py_TYPE(self)->tp_name). Difftest re.sre (difftest/textlibs_diff.py ReSre, TEXTLIBS_ONLY=re RE_SRE=1): 17000/17000 on seeds 1, 2, 3. Wrong functions rejected on 3.15.2 (difftest/textlibs_re_sre_probe.py, 104/104 agree; check names in parentheses): no cut (mr), the bytes repr as str (mr-bytes), the span of the last group (mr-span)." },
  { id := "textlibs-re-sre-unicode-case", pyFile := "Modules/_sre/sre.c", pyFns := ["_sre_unicode_iscased_impl", "_sre_unicode_tolower_impl", "sre_lower_unicode", "sre_upper_unicode"]
    statement := "_sre.unicode_tolower and unicode_iscased take a C int (PyLong_AsInt: __index__, OverflowError outside the range); on ASCII they agree with ascii_tolower and ascii_iscased; a value that is not a code point (negative or at least 0x110000) is returned unchanged and not cased; for a code point, tolower is _PyUnicode_ToLowercase."
    source := "Modules/_sre/sre.c:450-455, :481-485, :173-181", status := .proven
    prop := ``PyLean.TextLibs.Re.Sre.UnicodeCaseSpec, thm := some ``PyLean.TextLibs.Re.Sre.unicodeCase_proven
    notes := "ReSreObj.lean over UnicodeObj/Ctype.lean (the unicodectype tables; record 0 for >= 0x110000). ASCII agreement and record 0 by decide +kernel. Difftest re.sre (difftest/textlibs_diff.py ReSre, TEXTLIBS_ONLY=re RE_SRE=1): 17000/17000 on seeds 1, 2, 3. Wrong functions rejected on 3.15.2 (difftest/textlibs_re_sre_probe.py, 104/104 agree; check names in parentheses): raise for a non-code point (u-neg, u-big), ASCII-only lowering (u-nonascii), cased only for ASCII letters (u-iscased-dotless), unbounded int (u-range)." }
]

def structDeallocEntries : List Entry := [
  { id := "textlibs-struct-s-dealloc", pyFile := "Modules/_struct.c", pyFns := ["s_dealloc"]
    statement := "s_dealloc, whole body, for every world, type-release hook and weak reference list of an exact Struct: the callbacks of the weak references to the Struct all run first, each on a reference already dead, in list order (newest first), in the world the previous one left, their exceptions reported to sys.unraisablehook in order without stopping the rest; freeing s_codes and dropping s_format (an exact str) run nothing; only then is the type released."
    source := "Modules/_struct.c:2024-2036, :1805-1829 (set_format), :1792; Objects/weakrefobject.c:1016-1117 (PyObject_ClearWeakRefs); Include/internal/pycore_weakref.h:46-52", status := .proven
    prop := ``SDealloc, thm := some ``sDealloc_proven
    notes := "TextLibs/StructDealloc.lean sDealloc (SWRef/clearWeakRefsS, a local copy of the AWRef pattern of array_dealloc). Scope: an exact Struct (a subclass goes through subtype_dealloc, which first runs __del__ and clears the instance dict); Py_DECREF(tp) is a hook (finalization scope limit); PyMem_Free(s_codes) and tp_free release memory no object refers to; a dying weak reference skipped by _Py_TryIncref and the MemoryError of PyTuple_New are out. Wrong functions that fail the witnesses: the type released before the callbacks ([68, 99, 98, 97]), callbacks oldest first ([97, 98, 99, 68]), a loop stopping at the first raising callback ([99, 68]), callbacks run on a live reference (0 logged). Smoke-tested on 3.15.2 (same on main and 3.14): del Struct('i') with callbacks a (raises), basic, b, c (raises) created in that order runs c, b, a, all on dead references, reporting TypeError('c') then ValueError('a'). Difftest struct.dealloc kind s (difftest/textlibs_diff.py: weak references basic, logging or raising, in creation order)." },
  { id := "textlibs-struct-unpackiter-dealloc", pyFile := "Modules/_struct.c", pyFns := ["unpackiter_dealloc"]
    statement := "unpackiter_dealloc, whole body, for every world, hooks, so and held buffer: the Struct is dropped first (when so is not NULL, possibly running its s_dealloc), then PyBuffer_Release: nothing for a NULL buffer; for a C exporter its release slot then the drop of the object; for a __buffer__ class's wrapper not yet released, the memoryview's release, then obj.__release_buffer__(mv) exactly when mv does not export obj itself and the class defines __release_buffer__, its exception never propagating but reported once to sys.unraisablehook as 'Exception ignored in __release_buffer__ of <tp_name>', then the memoryview and the object dropped; the type is released last."
    source := "Modules/_struct.c:2189-2199, :2239-2243, :2303-2313; Objects/abstract.c:817-829 (PyBuffer_Release); Objects/typeobject.c:11364-11399 (bufferwrapper_dealloc, bufferwrapper_releasebuf), :11419-11461 (slot_bf_getbuffer), :11516-11572 (releasebuffer_call_python)", status := .proven
    prop := ``UnpackiterDealloc, thm := some ``unpackiterDealloc_proven
    notes := "TextLibs/StructDealloc.lean unpackiterDealloc, bufferRelease (HeldBuf: NULL, C exporter, _buffer_wrapper), wrapperReleasebuf, callPython. releasebuffer_call_python stashes the exception already set and restores it (:11522, :11571), so __release_buffer__ runs with none set and cannot raise out of the void slot: its exception goes to sys.unraisablehook. Scope: Py_XDECREF(so), Py_CLEAR(bw->mv), Py_CLEAR(bw->obj), the drop of a C exporter and Py_DECREF(tp) are hooks (finalization scope limit); the witness instantiates the Struct drop with sDealloc for the last reference; what a C exporter's bf_releasebuffer does is a hook; when mv exports obj itself (a buffer subclass returning super().__buffer__), __release_buffer__ runs later from the memoryview's release, inside the dropMv hook (smoke-tested on 3.15.2 with a bytearray subclass: __release_buffer__, then __del__). Wrong functions that fail the witnesses: the buffer released before the Struct is dropped ([10, 11, 12, 13, 1, 68]); the exception of __release_buffer__ dropped silently, or reported with the bf_releasebuffer message; __release_buffer__ called without the slot or when mv exports obj; the object dropped before __release_buffer__ runs; the release run for a released wrapper. Smoke-tested on 3.15.2 (same on main and 3.14): del it for Struct('h').iter_unpack(B(b'abcd')) with the Struct otherwise unreferenced runs the Struct's weakref callback, then B.__release_buffer__(mv) with mv.tobytes() == b'abcd', then B.__del__; a raising __release_buffer__ is reported as 'Exception ignored in __release_buffer__ of B'; in the length-mismatch path of iter_unpack it runs inside the dealloc and struct.error still propagates; an exhausted iterator released at exhaustion and del runs nothing. Difftest struct.dealloc kind it (bytes, a bytes subclass with __del__, __buffer__ classes with a logging or raising __release_buffer__ or none, a raising __buffer__; live, advanced, exhausted, length mismatch; the Struct kept or not, with weak references): seeds 361, 362 x 17000 (struct only) at 100%, dealloc 1553/1553 and 1480/1480." }
]

/-- `Lib/re/_parser.py`: the entries of `ReParserTokProps`, `ReWidthProps`, `ReParserEscProps`, `ReParseLaws`,
`ReTemplateProps`. -/
def reParserEntries : List Entry := [
  { id := "textlibs-re-parser-state-init", pyFile := "Lib/re/_parser.py", pyFns := ["State.__init__"]
    statement := "A new State has flags 0, one open group (group 0), no names, no lookbehind and no conditional group numbers; from it the first group opened is 1 whatever its name, no group can be referred to, group 0 included, and the lookbehind check passes every number."
    source := "Lib/re/_parser.py:77-82", status := .proven
    prop := ``PyLean.TextLibs.Re.Psr.StateInitLaw, thm := some ``PyLean.TextLibs.Re.Psr.stateInitLaw_proven
    notes := "Wrong functions refuted in ReParserWrong.lean: a name on record, lookbehindgroups = 0, group 0 closed, a grouprefpos entry." },
  { id := "textlibs-re-parser-opengroup", pyFile := "Lib/re/_parser.py", pyFns := ["State.opengroup"]
    statement := "For every state and name: the new group is open and gets the next number, its name is recorded, and every other field, width and name is as before; past MAXGROUPS it is PatternError 'too many groups', and for a name in use 'redefinition of group name NAME as group G; was group O', both without pattern or position, with the group appended and the names unchanged."
    source := "Lib/re/_parser.py:86-97", status := .proven
    prop := ``PyLean.TextLibs.Re.Psr.OpengroupLaw, thm := some ``PyLean.TextLibs.Re.Psr.opengroupLaw_proven
    notes := "Wrong functions refuted in ReParserWrong.lean: rebinding the name, the number after the append, dropping the names, always raising." },
  { id := "textlibs-re-parser-closegroup", pyFile := "Lib/re/_parser.py", pyFns := ["State.closegroup"]
    statement := "For every state, group number and pattern: groupwidths[gid] becomes p.getwidth() computed before the store, and nothing else changes; an exception of getwidth stores nothing; a number past the last group is IndexError."
    source := "Lib/re/_parser.py:98-99", status := .proven
    prop := ``PyLean.TextLibs.Re.Psr.ClosegroupLaw, thm := some ``PyLean.TextLibs.Re.Psr.closegroupLaw_proven
    notes := "Wrong functions refuted in ReParserWrong.lean: storing (0, 0), the reversed pair, closing every group. gid is a Nat: _parse passes opengroup's result." },
  { id := "textlibs-re-parser-checkgroup", pyFile := "Lib/re/_parser.py", pyFns := ["State.checkgroup"]
    statement := "For every state and number: true exactly when the group exists and has a width; false for an open group and for every number past the last."
    source := "Lib/re/_parser.py:100-101", status := .proven
    prop := ``PyLean.TextLibs.Re.Psr.CheckgroupLaw, thm := some ``PyLean.TextLibs.Re.Psr.checkgroupLaw_proven
    notes := "Wrong functions refuted in ReParserWrong.lean: no bound test, only the last group, every existing group." },
  { id := "textlibs-re-parser-checklookbehindgroup", pyFile := "Lib/re/_parser.py", pyFns := ["State.checklookbehindgroup"]
    statement := "Outside a lookbehind it passes every number; inside one, a group that is open or missing is 'cannot refer to an open group', tested first, a closed group opened in this lookbehind is 'cannot refer to group defined in the same lookbehind subpattern', both at the tokenizer's position, and an earlier closed group passes. Nothing changes."
    source := "Lib/re/_parser.py:103-109", status := .proven
    prop := ``PyLean.TextLibs.Re.Psr.LookbehindLaw, thm := some ``PyLean.TextLibs.Re.Psr.lookbehindLaw_proven
    notes := "Wrong functions refuted in ReParserWrong.lean: the two tests swapped, no number test, testing outside a lookbehind." },
  { id := "textlibs-re-parser-subpattern-init", pyFile := "Lib/re/_parser.py", pyFns := ["SubPattern.__init__"]
    statement := "The pattern holds the state it is given and no cached width; without data it gets a new empty list that no other pattern holds, so an append to it changes no earlier list; with data it holds that very list."
    source := "Lib/re/_parser.py:113-118", status := .proven
    prop := ``PyLean.TextLibs.Re.Psr.SubInitLaw, thm := some ``PyLean.TextLibs.Re.Psr.subInitLaw_proven
    notes := "Wrong functions refuted in ReParserWrong.lean: one shared default list, a cached (0, 0), a copy of the list. Lists are addresses in a heap, so sharing is stated by address, not by value." },
  { id := "textlibs-re-parser-subpattern-getitem", pyFile := "Lib/re/_parser.py", pyFns := ["SubPattern.__getitem__"]
    statement := "A slice gives a new SubPattern with the same state, no cached width and a new list with the items from a up to b (negative bounds from the end, both cut to the length); an int gives the item, from the end when negative, or IndexError; p[-1:] is the last item alone, or nothing."
    source := "Lib/re/_parser.py:168-171", status := .proven
    prop := ``PyLean.TextLibs.Re.Psr.SubGetitemLaw, thm := some ``PyLean.TextLibs.Re.Psr.subGetitemLaw_proven
    notes := "Wrong functions refuted in ReParserWrong.lean: a view of the same list, keeping the cached width, refusing negative indices. Scope: slices without a step; the parser uses only [-1:] (Lib/re/_parser.py:682)." },
  { id := "textlibs-re-parser-dump", pyFile := "Lib/re/_parser.py", pyFns := ["SubPattern.dump"]
    statement := "For every parsed tree and level, what re.DEBUG prints: one line per item at two spaces a level with the op and its plain arguments, contents one level deeper, an OR line between alternatives, an ELSE line only for a second branch that is not empty."
    source := "Lib/re/_parser.py:120-161", status := .proven
    prop := ``PyLean.TextLibs.Re.Psr.DumpLaw, thm := some ``PyLean.TextLibs.Re.Psr.dumpLaw_proven
    notes := "Wrong functions refuted in ReParserWrong.lean: level ignored, the first branch printed again under ELSE, only the first alternative, only the last item. Scope: trees the parser builds; stdout does not fail." },
  { id := "textlibs-re-parser-getwidth", pyFile := "Lib/re/_parser.py", pyFns := ["SubPattern.getwidth"]
    statement := "For every tree, group widths and cached widths: a cached width is returned; otherwise the sum over the items up to SUCCESS of each item's width, cut at MAXWIDTH, which is then cached; TypeError for a reference to an open group, caching nothing; on a tree whose references are to closed groups it is the closed form the compiler model uses, and that has lo <= hi <= MAXWIDTH."
    source := "Lib/re/_parser.py:178-228", status := .proven
    prop := ``PyLean.TextLibs.Re.Psr.GetwidthLaw, thm := some ``PyLean.TextLibs.Re.Psr.getwidthLaw_proven
    notes := "Wrong functions refuted in ReParserWrong.lean: (0, 0) always, counting items after SUCCESS, not reading the cache, not writing it. Scope: the widths that the calls on inner patterns cache are not in the state left; they equal what a new call computes while groupwidths is the same. lo <= hi is for trees where every repeat has min <= max and every BRANCH an alternative, and for groupwidths with lo <= hi, as the parser builds them." },
  { id := "textlibs-re-parser-tokenizer-init", pyFile := "Lib/re/_parser.py", pyFns := ["Tokenizer.__init__"]
    statement := "A str is its own text; a bytes-like object is decoded one byte to one code point with istext false; anything else is TypeError; the tokenizer stands at position 0; a lone backslash as the whole text is 'bad escape (end of pattern)'."
    source := "Lib/re/_parser.py:231-239", status := .proven
    prop := ``PyLean.TextLibs.Re.Psr.InitLaw, thm := some ``PyLean.TextLibs.Re.Psr.initLaw_proven
    notes := "Wrong functions refuted in ReParserWrong.lean: istext always true, a lone backslash accepted, bytes above 127 dropped, any object accepted. Scope: bytes-like is bytes or bytearray; for a memoryview PatternError itself fails on pattern.count, which re.compile never reaches (_compiler.isstring)." },
  { id := "textlibs-re-parser-tokenizer-next", pyFile := "Lib/re/_parser.py", pyFns := ["Tokenizer.__next"]
    statement := "For every text and index: the token at the index (one character, or a backslash with the next character), the index moved to its end; None at the end of the text, the index unmoved; a backslash with nothing after it is 'bad escape (end of pattern)' at len - 1, and nothing changes."
    source := "Lib/re/_parser.py:240-255", status := .proven
    prop := ``PyLean.TextLibs.Re.Psr.NextLaw, thm := some ``PyLean.TextLibs.Re.Psr.nextLaw_proven
    notes := "Wrong functions refuted in ReParserWrong.lean: a one-character backslash token, a lone backslash accepted, the index moved at the end." },
  { id := "textlibs-re-parser-tokenizer-match", pyFile := "Lib/re/_parser.py", pyFns := ["Tokenizer.match"]
    statement := "True and one character on exactly when that character is the token here; False and no change otherwise; a lone backslash after the match raises."
    source := "Lib/re/_parser.py:256-260", status := .proven
    prop := ``PyLean.TextLibs.Re.Psr.MatchLaw, thm := some ``PyLean.TextLibs.Re.Psr.matchLaw_proven
    notes := "Wrong functions refuted in ReParserWrong.lean: always False, not moving on, moving on without a match." },
  { id := "textlibs-re-parser-tokenizer-get", pyFile := "Lib/re/_parser.py", pyFns := ["Tokenizer.get"]
    statement := "The token here, an escape with its backslash, None at the end of the text; the tokenizer then stands at the token's end; when a lone backslash follows it raises instead and stays."
    source := "Lib/re/_parser.py:261-264", status := .proven
    prop := ``PyLean.TextLibs.Re.Psr.GetLaw, thm := some ``PyLean.TextLibs.Re.Psr.getLaw_proven
    notes := "Wrong functions refuted in ReParserWrong.lean: the next token, an escape without its backslash, '' at the end." },
  { id := "textlibs-re-parser-tokenizer-getwhile", pyFile := "Lib/re/_parser.py", pyFns := ["Tokenizer.getwhile"]
    statement := "The longest run of at most n characters of the set from here on, with the tokenizer right after it; a lone backslash right after a run raises."
    source := "Lib/re/_parser.py:265-273", status := .proven
    prop := ``PyLean.TextLibs.Re.Psr.GetwhileLaw, thm := some ``PyLean.TextLibs.Re.Psr.getwhileLaw_proven
    notes := "Wrong functions refuted in ReParserWrong.lean: always empty, n + 1, at most one, nothing read. The charsets of the parser hold no backslash; the model never matches an escape token against one." },
  { id := "textlibs-re-parser-tokenizer-getuntil", pyFile := "Lib/re/_parser.py", pyFns := ["Tokenizer.getuntil"]
    statement := "For every terminator but the backslash: the text up to the first terminator that is not escaped, and the tokenizer after it; 'missing NAME' for an empty text; 'missing T, unterminated name' at the start when there is none; 'bad escape (end of pattern)' for a lone backslash before the terminator or right after it."
    source := "Lib/re/_parser.py:274-289", status := .proven
    prop := ``PyLean.TextLibs.Re.Psr.GetuntilLaw, thm := some ``PyLean.TextLibs.Re.Psr.getuntilLaw_proven
    notes := "Wrong functions refuted in ReParserWrong.lean: an empty name accepted, the end as a terminator, the terminator kept, the terminator not read. The parser's terminators are '>', ')' and '}'." },
  { id := "textlibs-re-parser-tokenizer-tell", pyFile := "Lib/re/_parser.py", pyFns := ["Tokenizer.tell", "Tokenizer.pos"]
    statement := "A tokenizer that stands at i answers i, at a character, at an escape and at the end of the text; the constructor leaves it at 0, __next at the end of the last token, seek at its argument."
    source := "Lib/re/_parser.py:290-294", status := .proven
    prop := ``PyLean.TextLibs.Re.Psr.TellLaw, thm := some ``PyLean.TextLibs.Re.Psr.tellLaw_proven
    notes := "Wrong functions refuted in ReParserWrong.lean: for each of the two: index - 1, index, 0 at the end." },
  { id := "textlibs-re-parser-tokenizer-seek", pyFile := "Lib/re/_parser.py", pyFns := ["Tokenizer.seek"]
    statement := "Whatever the tokenizer was, it stands at the index given, with the token read there, or raises for a lone backslash there."
    source := "Lib/re/_parser.py:295-297", status := .proven
    prop := ``PyLean.TextLibs.Re.Psr.SeekLaw, thm := some ``PyLean.TextLibs.Re.Psr.seekLaw_proven
    notes := "Wrong functions refuted in ReParserWrong.lean: next left as it was, no token read, relative to the index. Scope: an index of at least 0; the parser passes a tell()." },
  { id := "textlibs-re-parser-tokenizer-error", pyFile := "Lib/re/_parser.py", pyFns := ["Tokenizer.error"]
    statement := "A PatternError with the pattern object and the position offset before the tokenizer's; the message as it is for a str, and for bytes with every character past ASCII written as \\xNN, \\uNNNN or \\UNNNNNNNN, so ASCII only and unchanged when it was ASCII."
    source := "Lib/re/_parser.py:299-302", status := .proven
    prop := ``PyLean.TextLibs.Re.Psr.ErrorLaw, thm := some ``PyLean.TextLibs.Re.Psr.errorLaw_proven
    notes := "Wrong functions refuted in ReParserWrong.lean: no escaping for bytes, the offset added, the position of the index." },
  { id := "textlibs-re-parser-checkgroupname", pyFile := "Lib/re/_parser.py", pyFns := ["Tokenizer.checkgroupname"]
    statement := "For every name: a bytes pattern refuses a name with a character past ASCII, showing ascii(name); otherwise exactly the identifiers pass, non-ASCII ones in a str included, and any other name is refused showing repr(name); the position is len(name) + offset before the tokenizer's."
    source := "Lib/re/_parser.py:304-310", status := .proven
    prop := ``PyLean.TextLibs.Re.Psr.CheckNameLaw, thm := some ``PyLean.TextLibs.Re.Psr.checkNameLaw_proven
    notes := "Wrong functions refuted in ReParserWrong.lean: non-ASCII accepted in bytes, ASCII only in str, the offset dropped, every name accepted. Identifiers are XID_Start or _ then XID_Continue, with the 3.15.2 Unicode tables." },
  { id := "textlibs-re-parser-class-escape", pyFile := "Lib/re/_parser.py", pyFns := ["_class_escape"]
    statement := "For every escape, str or bytes text and position: the exact code, where reading goes on, and every exception with its text and position: characters, classes, \\x, \\u, \\U, \\N{name}, octal, and 'bad escape' for \\8, \\9 and unknown letters."
    source := "Lib/re/_parser.py:312-370", status := .proven
    prop := ``PyLean.TextLibs.Re.Psr.ClassEscapeLaw, thm := some ``PyLean.TextLibs.Re.Psr.classEscapeLaw_proven
    notes := "Wrong functions refuted in ReParserWrong.lean: the character always, \\b as outside a set, unknown letters accepted, \\u read in bytes. unicodedata.lookup is a parameter that may raise; the difftest passes it the real results." },
  { id := "textlibs-re-parser-escape", pyFile := "Lib/re/_parser.py", pyFns := ["_escape"]
    statement := "For every escape, str or bytes text, position and state: the exact code, where reading goes on, and every exception with its text and position: classes, places, characters, \\x, \\u, \\U, \\N{name}, \\0 octal, three-digit octal, and one- or two-digit group references with the missing, open and lookbehind errors."
    source := "Lib/re/_parser.py:372-447", status := .proven
    prop := ``PyLean.TextLibs.Re.Psr.EscapeLaw, thm := some ``PyLean.TextLibs.Re.Psr.escapeLaw_proven
    notes := "Wrong functions refuted in ReParserWrong.lean: as in a set, a missing group accepted, three octal digits read as a group, an open group accepted. unicodedata.lookup is a parameter that may raise." },
  { id := "textlibs-re-parser-uniq", pyFile := "Lib/re/_parser.py", pyFns := ["_uniq"]
    statement := "Exactly the items that no equal item comes before, in their order: the same items, none twice, a list without repeats unchanged."
    source := "Lib/re/_parser.py:449-450", status := .proven
    prop := ``PyLean.TextLibs.Re.Psr.UniqLaw, thm := some ``PyLean.TextLibs.Re.Psr.uniqLaw_proven
    notes := "Wrong functions refuted in ReParserWrong.lean: the list as it is, the last of equal items kept, reverse order. For hashable items whose == is an equivalence that matches their hash, stated as lawful equality; the parser's items are tuples of constants and ints." },
  { id := "textlibs-re-parser-parse-flags", pyFile := "Lib/re/_parser.py", pyFns := ["_parse_flags"]
    statement := "For every str or bytes text, position and first letter _parse calls it with: the exact flags turned on and off, where reading goes on, state.flags with the global flags added and otherwise unchanged, and every exception with its text and position."
    source := "Lib/re/_parser.py:886-944", status := .proven
    prop := ``PyLean.TextLibs.Re.Psr.ParseFlagsLaw, thm := some ``PyLean.TextLibs.Re.Psr.parseFlagsLaw_proven
    notes := "Wrong functions refuted in ReParserWrong.lean: (0, 0) for every group, global flags not added to state.flags, flags after '-' turned on, L accepted in a str. The two global-flag errors (:916-917, :940-941) are in the model and proven unreachable, since DEBUG has no letter." },
  { id := "textlibs-re-parser-fix-flags", pyFile := "Lib/re/_parser.py", pyFns := ["fix_flags"]
    statement := "Every outcome for str and bytes and every flag set, with the exact ValueError texts and the order of the tests."
    source := "Lib/re/_parser.py:946-960", status := .proven
    prop := ``PyLean.TextLibs.Re.Psr.FixFlagsLaw, thm := some ``PyLean.TextLibs.Re.Psr.fixFlagsLaw_proven
    notes := "Wrong functions refuted in ReParserWrong.lean: ASCII with UNICODE accepted, UNICODE added to ASCII, every flag accepted for bytes." },
  { id := "textlibs-re-parser-parse-seq", pyFile := "Lib/re/_parser.py", pyFns := ["_parse"]
    statement := "For every str or bytes text, position, state, verbose flag, nesting level and items read before: the exact step of the loop at that position (end, | and ); verbose whitespace and comments; escapes; characters; sets with their ranges and FutureWarnings; quantifiers with their limits; ., ^ and $; every group form, lookaround, conditional, comment and inline flags), with the text and position of each exception; reading never goes back, no other functions take these steps, the result does not depend on the model's fuel, and plain groups are replaced by their contents."
    source := "Lib/re/_parser.py:511-884", status := .proven
    prop := ``PyLean.TextLibs.Re.Psr.ParseSeqLaw, thm := some ``PyLean.TextLibs.Re.Psr.parseSeqLaw_proven
    notes := "Wrong functions refuted in ReParserWrong.lean: verbose mode ignored, group numbers dropped, * read as +, 'nothing to repeat' never raised, an error position one off, no warning. The two AssertionErrors are never reached and are not in the model: :679 needs a character of REPEAT_CHARS other than ? * + {, and :874 a character of SPECIAL_CHARS that no branch before it takes. Scope: CPython's recursion limit (RecursionError on some hundreds of nested groups) is not modelled; unicodedata.lookup and the warning filter are parameters." },
  { id := "textlibs-re-parser-parse-sub", pyFile := "Lib/re/_parser.py", pyFns := ["_parse_sub"]
    statement := "For every text, position, state, verbose flag and nesting level: the alternatives are what _parse reads, one after each |, only the first at the top level with first=True, and verbose read again from the state there; one alternative is returned as it is; of several, the longest common beginning comes first, then a set of the rests in order without repeats when each is one character or one set that is not negated, else a BRANCH. No other functions take these steps, and the result does not depend on the model's fuel."
    source := "Lib/re/_parser.py:452-509", status := .proven
    prop := ``PyLean.TextLibs.Re.Psr.ParseSubLaw, thm := some ``PyLean.TextLibs.Re.Psr.parseSubLaw_proven
    notes := "Wrong functions refuted in ReParserWrong.lean: no common beginning taken out, never a set, a negated set accepted, only the first alternative, verbose not read again. Scope: the recursion limit, as for textlibs-re-parser-parse-seq." },
  { id := "textlibs-re-parser-parse", pyFile := "Lib/re/_parser.py", pyFns := ["parse"]
    statement := "For every str or bytes pattern, flags and state: _parse_sub from position 0 in the state given (or a new one) with its flags set; then, in this order, fix_flags on the flags now in the state, 'unbalanced parenthesis' where reading stopped, and 'invalid group reference N' at the first conditional whose group does not exist; the tree, the state, the warnings, and the dump printed under re.DEBUG. The model never runs out of fuel, whatever the pattern."
    source := "Lib/re/_parser.py:962-987", status := .proven
    prop := ``PyLean.TextLibs.Re.Psr.ParseLaw, thm := some ``PyLean.TextLibs.Re.Psr.parseLaw_proven
    notes := "Wrong functions refuted in ReParserWrong.lean: 'unbalanced parenthesis' never raised, conditional numbers not checked, flags ignored, nothing printed under DEBUG, fix_flags as for a str on bytes, the state ignored. The last clause assumes only that the two callbacks (unicodedata.lookup, the warning filter) do not return the model's own fuel error. Scope: the recursion limit, as for textlibs-re-parser-parse-seq." },
  { id := "textlibs-re-parser-template", pyFile := "Lib/re/_parser.py", pyFns := ["parse_template"]
    statement := "For every str or bytes template, number of groups and groupindex: the exact pieces, read from the left (characters; \\g<...> by number or name; \\0 with up to two octal digits; groups of one or two digits; three octal digits up to 0o377; the one-character escapes; 'bad escape' for another ASCII letter; the backslash kept otherwise), the text between groups joined, and each exception with its text and position, the first from the left. Every text is a str for a str template, and for a bytes one a bytes object with the same numbers, all below 256, so encode('latin-1') never raises."
    source := "Lib/re/_parser.py:989-1065", status := .proven
    prop := ``PyLean.TextLibs.Re.Psr.TemplateLaw, thm := some ``PyLean.TextLibs.Re.Psr.templateLaw_proven
    notes := "Wrong functions refuted in ReParserWrong.lean: always [], no test of the group number, three octal digits read as a group, a bad escape kept, str texts for a bytes template, bytes texts for a str one, UTF-8 in the place of latin-1, only the last text encoded. templateLawBy_unique: no other function has the law. The one hypothesis is that the items of a bytes-like object are below 256." }
]

/-- The second half of the chain at the end of `entries`, which is too deep for Lean in one piece. -/
def laterEntries : List Entry :=
  gpEntries ++ ckEntries ++ zgEntries ++ emEntries ++ emHvEntries ++ emAddrEntries ++ emUtilEntries ++ hpEntries ++ ppEntries ++ domBuilderEntries ++ domPullEntries ++ reTplEntries ++ plGlobEntries ++ xbEntries ++ bdEntries ++ pdbEntries ++ dtEntries ++ pydEntries ++ EtC.etcEntries ++ utEntries ++ pydEntriesB ++ osEntries ++ utUtilEntries ++ utRestEntries ++ xrEntries ++ utRunnerEntries ++ utMainEntries ++ utAsyncEntries ++ utMockEntries ++ utKallEntries ++ xrWireEntries ++ xsEntries ++ utSetupEntries ++ utChecksEntries ++ utCallsEntries ++ utAwaitsEntries ++ utDictPatchEntries ++ utMagicEntries ++ utThreadingEntries ++ imEntries ++ utNcEntries ++ utPatchEntries ++ utAutoEntries ++ utOpenEntries ++ slEntries ++ hsEntries ++ poEntries ++ ftEntries ++ svEntries ++ tmEntries ++ fiEntries ++ sxEntries ++ pmEntries ++ skEntries ++ whEntries
/-- The third part, for the same reason; it stands at the end of the chain of `entries`, and new lists go to the end of this one. -/
def lastEntries : List Entry :=
  aioScopesEntries ++ aioSmallEntries ++ aioGraphEntries ++ aioBaseEntries ++ aioServeEntries ++ aioConnEntries ++ aioDialEntries ++ aioStagEntries ++ aioTrSockEntries ++ aioSubprocEntries ++ aioBaseSubEntries ++ aioSelectEntries ++ aioWireEntries ++ aioUnixEntries ++ aioSslEntries ++ aioReplEntries ++ aioToolsEntries ++ aioProEntries ++ tlsEntries ++ tlsSockEntries ++ dbmDumbEntries ++ dbmLiteEntries ++ dbmWhichEntries ++ cmaEntries ++ ptyEntries ++ ctuEntries ++ lzStreamsEntries ++ lzLzmaEntries ++ lzBzEntries ++ lzZfileEntries ++ lzZinitEntries ++ bom8Entries ++ bom16Entries ++ bom32Entries ++ zcoZEntries ++ zcoBEntries ++ punEntries ++ sprEntries ++ idnEntries ++ hmaEntries ++ codEntries ++ cprEntries ++ sgnEntries ++ ascEntries ++ aslEntries ++ ptmEntries ++ pyaEntries ++ rlcEntries ++ clzEntries ++ txpEntries ++ scmEntries ++ cipEntries ++ fipEntries ++ ciiEntries ++ ciqEntries ++ tmmEntries ++ pkKeyEntries ++ pkInpEntries ++ pkTrcEntries ++ pkUtlEntries ++ pkCntEntries ++ pycEntries

def entries : List Entry := [
  { id := "textlibs-struct-int-round-trip", pyFile := "Modules/_struct.c", pyFns := structIntFns
    statement := "For every integer entry of every format table, including the little-endian table before init_endian_tables runs, and every value in that entry's range, pack succeeds, gives exactly size bytes, and unpack returns the value."
    source := "docs: the format table's standard sizes and ranges", status := .proven
    prop := ``IntCodesRoundTrip, thm := some ``intCodesRoundTrip_proven
    notes := "Goes through the runPack/runUnpack dispatch, including the C sign extension. P reads back unsigned, so it is stated on 0..2**64-1; its negative range does not round trip, by design of nu_void_p." },
  { id := "textlibs-struct-endian-tables", pyFile := "Modules/_struct.c", pyFns := ["init_endian_tables"]
    statement := "init_endian_tables gives every entry of the little-endian table the pack and unpack routines of the native entry with the same format when the sizes match, except ?: so b, B, c, h, H, i, I, q, Q, e, f, d, F, D, Zf and Zd become native, ? keeps bp_bool/bu_bool, and the 4-byte l and L keep lp_*/lu_*."
    source := "Modules/_struct.c:1519-1557", status := .proven
    prop := ``EndianTableSwap, thm := some ``endianTableSwap_proven
    notes := "Stated as a rule over every entry (swapRule), plus the swapped pairs spelled out. Skipping q is observable: see textlibs-struct-std-longlong-twins." },
  { id := "textlibs-struct-std-int-range", pyFile := "Modules/_struct.c"
    pyFns := ["bp_int", "bp_uint", "bp_longlong", "bp_ulonglong", "lp_int", "lp_uint", "lp_longlong", "lp_ulonglong",
      "_range_error", "get_pylong", "get_long", "get_ulong"]
    statement := "In every standard table, the bp_*/lp_* integer routines write the two's-complement bytes of every int inside their range in the table's order and raise struct.error('<c> format requires lo <= number <= hi') outside it; an OverflowError from __index__ is that error for bp_int, bp_uint, lp_int and lp_uint and passes through unchanged for the long long routines; any other exception from __index__ passes through."
    source := "Modules/_struct.c:998-1099, 1324-1425", status := .proven
    prop := ``StdIntPack, thm := some ``stdIntPack_proven
    notes := "Includes the little-endian table before init_endian_tables, whose lp_* routines only proofs reach. Checked on 3.15.2 for >h >H >i >I >l >L <l <L =l =L >q >Q !q at every range boundary +-2." },
  { id := "textlibs-struct-std-longlong-twins", pyFile := "Modules/_struct.c"
    pyFns := ["np_longlong", "bp_longlong"]
    statement := "'<q' and '>q' pack every value to mirrored bytes or raise the same exception."
    source := "docs: the byte-order character only changes byte order, size and alignment", status := .refuted
    prop := ``StdLonglongTwins, thm := some ``stdLonglongTwins_refuted
    bug := some "textlibs-struct-std-longlong-index-overflow"
    notes := "An __index__ raising OverflowError: '<q' (np_longlong after the swap) gives struct.error, '>q' (bp_longlong) the OverflowError. Same for Q. Reproduces on main." },
  { id := "textlibs-struct-align", pyFile := "Modules/_struct.c", pyFns := ["align"]
    statement := "For every size <= PY_SSIZE_T_MAX and non-zero alignment, align returns the next multiple of the alignment, or fails only when that multiple would pass PY_SSIZE_T_MAX."
    source := "comment at Modules/_struct.c:1616", status := .proven
    prop := ``AlignNextMultiple, thm := some ``alignNextMultiple_proven },
  { id := "textlibs-struct-bool-nonzero", pyFile := "Modules/_struct.c", pyFns := ["nu_bool", "bu_bool"]
    statement := "The ? code reads every non-zero byte as True, in native and in standard mode."
    source := "docs: format characters, note on ?", status := .proven
    prop := ``BoolAnyNonzero, thm := some ``boolAnyNonzero_proven },
  { id := "textlibs-struct-s-pads", pyFile := "Modules/_struct.c", pyFns := ["s_pack_internal"]
    statement := "An s field of size n holds the first n bytes of the value, padded with NUL bytes."
    source := "docs: the s format character", status := .proven
    prop := ``PackSPads, thm := some ``packSPads_proven },
  { id := "textlibs-struct-unpack-length", pyFile := "Modules/_struct.c", pyFns := ["Struct_unpack_impl", "unpack_impl"]
    statement := "unpack raises struct.error with the source's message for every buffer whose length is not the struct size."
    source := "docstring: the buffer's size in bytes must be Struct.size", status := .proven
    prop := ``UnpackWrongLength, thm := some ``unpackWrongLength_proven },
  { id := "textlibs-struct-iter-zero-size", pyFile := "Modules/_struct.c", pyFns := ["Struct_iter_unpack_impl", "iter_unpack_impl"]
    statement := "iter_unpack raises struct.error for a zero-sized struct, for every buffer."
    source := "invariant: the loop would not advance; Modules/_struct.c:2293", status := .proven
    prop := ``IterUnpackZeroSize, thm := some ``iterUnpackZeroSize_proven },
  { id := "textlibs-struct-pack-count", pyFile := "Modules/_struct.c", pyFns := ["Struct_pack_impl"]
    statement := "pack raises struct.error with the source's message for every wrong argument count, before converting any argument."
    source := "docs: the values must match the format exactly", status := .proven
    prop := ``PackWrongCount, thm := some ``packWrongCount_proven },
  { id := "textlibs-struct-le-complex-float-overflow", pyFile := "Modules/_struct.c"
    pyFns := ["np_float_complex", "bp_float_complex", "Struct_pack_impl", "pack_impl"]
    statement := "<F and >F accept the same values: byte order changes the bytes, not whether a value can be packed."
    source := "invariant: f, <f and >f all raise OverflowError", status := .refuted
    prop := ``StdComplexOrderAgree, thm := some ``stdComplexOrderAgree_refuted
    bug := some "textlibs-struct-le-complex-float-overflow"
    notes := "Duplicate of python/cpython#156865, fixed on main by #156868; 3.15.2 still has it." },
  { id := "textlibs-struct-bytes-format-nonascii-error", pyFile := "Modules/_struct.c"
    pyFns := ["cache_struct_converter", "set_format", "pack_impl"]
    statement := "pack(fmt, ...) and Struct(fmt).pack(...) give the same result for every hashable format object."
    source := "docs: module functions are equivalent to the Struct methods", status := .proven
    prop := ``ModuleMatchesStruct, thm := some ``moduleMatchesStruct_proven
    notes := "A str key is encoded and bytes decoded with surrogateescape in both routes, so they agree." },
  { id := "textlibs-struct-void-p-index-overflow", pyFile := "Modules/_struct.c", pyFns := ["np_void_p", "s_pack_internal"]
    statement := "An __index__ object packs with P exactly like the equal int: same bytes or same error."
    source := "invariant: every other integer code", status := .refuted
    prop := ``PIndexLikeInt, thm := some ``pIndexLikeInt_refuted
    bug := some "textlibs-struct-void-p-index-overflow"
    notes := "Reproduces on main too. Trivial on its own." },
  { id := "textlibs-struct-pack-into-0p-outside-field", pyFile := "Modules/_struct.c"
    pyFns := ["Struct_pack_into_impl", "s_pack_internal", "pack_into_impl"]
    statement := "pack_into changes no byte outside the calcsize(format) bytes at offset."
    source := "invariant", status := .proven
    prop := ``PackIntoStaysInside, thm := some ``packIntoStaysInside_proven
    notes := "From runPack_width (every pack routine writes its entry's size, every table checked) and prepareS_laid (every code's repeats end by s_size). 3.14's 0p count byte past the field is gone in 3.15." },
  { id := "textlibs-struct-sp-count", pyFile := "Modules/_struct.c"
    pyFns := ["prepare_s"]
    statement := "For every prefix, s and p, and every count that fits in Py_ssize_t, Struct(prefix + count + code) has one code at offset 0 whose size is the whole count, repeated once, and s_size is the count."
    source := "Modules/_struct.c:1683-1690, 1761-1766", status := .proven
    prop := ``SPCount, thm := some ``spCount_proven
    notes := "Symbolic in the digit string. Checked on 3.15.2 for counts up to 65536." },
  { id := "textlibs-struct-whitespace-skip", pyFile := "Modules/_struct.c"
    pyFns := ["prepare_s"]
    statement := "For every prefix and every list of items (a digit run, then a whole format of the prefix's table), inserting runs of Py_ISSPACE characters (space, \\t, \\n, \\r, \\v, \\f) after the prefix and after each item changes no code, offset, s_size, s_len or refusal of prepare_s."
    source := "Modules/_struct.c:1672-1674, 1747-1749", status := .proven
    prop := ``WhitespaceSkip, thm := some ``whitespaceSkip_proven
    notes := "Both passes, proven item by item for any counts (overflow refusals included). Checked on 3.15.2 on 120000 random formats over all six prefixes and all valid codes including Zf/Zd; whitespace inside an item or before the prefix is a bad char and is outside the hypothesis." },
  { id := "textlibs-struct-pack-values", pyFile := "Modules/_struct.c"
    pyFns := ["Struct_pack_impl"]
    statement := "With the right number of arguments, Struct.pack is s_pack_internal over s_size zero bytes, and returns that buffer."
    source := "Modules/_struct.c:2446-2458", status := .proven
    prop := ``PackValues, thm := some ``packValues_proven
    notes := "With PackItems this pins the bytes pack returns." },
  { id := "textlibs-struct-pack-into-matches-pack", pyFile := "Modules/_struct.c"
    pyFns := ["Struct_pack_into_impl", "s_pack_internal"]
    statement := "For arguments that are not the target buffer, a successful pack_into(fmt, buf, o, *v) leaves at buf[o:o+size] exactly what pack(fmt, *v) returns."
    source := "invariant: pack_into is pack written into a buffer", status := .proven
    prop := ``PackIntoMatchesPack, thm := some ``packIntoMatchesPack_proven
    notes := "A simulation: both runs clear the field first and agree on it at every step. Checked on 3.15.2 on 5000 random formats and offsets." },
  { id := "textlibs-struct-pack-length", pyFile := "Modules/_struct.c"
    pyFns := ["Struct_pack_impl", "s_pack_internal"]
    statement := "pack on a struct of an accepted format returns exactly s_size bytes whenever it succeeds."
    source := "Modules/_struct.c:2431-2458", status := .proven
    prop := ``PackLength, thm := some ``packLength_proven },
  { id := "textlibs-struct-pack-into-laws", pyFile := "Modules/_struct.c"
    pyFns := ["Struct_pack_into_impl"]
    statement := "pack_into refuses a negative offset leaving less than size bytes, one before the buffer, and a buffer too short, with the source's messages; a negative offset counts from the end; a success keeps the buffer's length, the bytes before the offset and every byte from offset + size on."
    source := "Modules/_struct.c:2479-2537", status := .proven
    prop := ``PackIntoLaws, thm := some ``packIntoLaws_proven
    notes := "The impl reads the Struct as the buffer and offset conversions left it (structPackIntoA, bufStruct, offStruct)." },
  { id := "textlibs-struct-pack-p-field", pyFile := "Modules/_struct.c"
    pyFns := ["s_pack_internal"]
    statement := "A p field of size n holds min(len, n-1, 255) in its first byte and the first min(len, n-1) bytes of the value, NUL padded; a zero-sized field writes nothing."
    source := "Modules/_struct.c:2370-2400", status := .proven
    prop := ``PackPField, thm := some ``packPField_proven
    notes := "Checked on 3.15.2 for field sizes 0..300 and value lengths 0..300." },
  { id := "textlibs-struct-pack-items", pyFile := "Modules/_struct.c"
    pyFns := ["s_pack_internal"]
    statement := "s_pack_internal clears the struct's s_size bytes and then packs every item in order, each code repeat times at offset + j * size, consuming one argument per item and reading it only when its item is packed."
    source := "Modules/_struct.c:2331-2415", status := .proven
    prop := ``PackItems, thm := some ``packItems_proven
    notes := "With PairOffsets, which pins the offsets prepare_s gives the codes." },
  { id := "textlibs-struct-pack-into-alias", pyFile := "Modules/_struct.c"
    pyFns := ["s_pack_internal", "Struct_pack_into_impl"]
    statement := "pack_into(fmt, ba, 0, ba) writes what pack_into(fmt, ba, 0, bytes(ba)) writes."
    source := "invariant: an argument has the value it has at the call", status := .refuted
    prop := ``PackIntoAliasCopy, thm := some ``packIntoAliasCopy_refuted
    bug := some "textlibs-struct-pack-into-alias"
    notes := "Duplicate of python/cpython#158761 (closed, not planned): the argument is read after the memset at 2340." },
  { id := "textlibs-struct-sizeof-pairs", pyFile := "Modules/_struct.c"
    pyFns := ["Struct___sizeof___impl"]
    statement := "For every two-item format of every table, Struct(fmt).__sizeof__() is 96 + 32 * (number of items that are not x)."
    source := "Modules/_struct.c:2546-2553", status := .proven
    prop := ``SizeofPairs, thm := some ``sizeofPairs_proven
    notes := "Checked against CPython for the same formats." },
  { id := "textlibs-struct-half-round-trip", pyFile := "Modules/_struct.c"
    pyFns := ["unpack_halffloat", "pack_halffloat"]
    statement := "For every 16-bit pattern that is not a NaN, PyFloat_Pack2 of the double PyFloat_Unpack2 returns gives back the same pattern."
    source := "invariant: a half float is exactly a double", status := .proven
    prop := ``HalfRoundTrip, thm := some ``halfRoundTrip_proven
    notes := "Symbolic over the fields: normal, subnormal (by top bit), zero and infinity. CPython agrees on all 65536 patterns." },
  { id := "textlibs-struct-float-round-trip", pyFile := "Modules/_struct.c"
    pyFns := ["unpack_float"]
    statement := "For every 32-bit pattern that is not a NaN, PyFloat_Pack4 of the double PyFloat_Unpack4 returns gives back the same pattern."
    source := "invariant: a single is exactly a double", status := .proven
    prop := ``FloatRoundTrip, thm := some ``floatRoundTrip_proven
    notes := "Symbolic over the fields, subnormal singles by top bit. CPython agrees on 320k sampled patterns, every exponent and the fraction edges included." },
  { id := "textlibs-struct-half-unpack", pyFile := "Modules/_struct.c"
    pyFns := ["unpack_halffloat", "nu_halffloat", "bu_halffloat", "lu_halffloat"]
    statement := "unpack_halffloat returns, for every 16-bit pattern, the double with the half's sign, exponent and fraction: normal halves rebias by 1008 and shift the fraction 42 bits, subnormals become normal doubles, zeros and infinities stay, and a NaN keeps its whole payload; every e entry reads its bytes in its table's order."
    source := "Objects/floatobject.c:2090-2143", status := .proven
    prop := ``HalfUnpackExact, thm := some ``halfUnpackExact_proven
    notes := "Checked against CPython on all 65536 patterns in all three byte orders." },
  { id := "textlibs-struct-half-overflow", pyFile := "Modules/_struct.c"
    pyFns := ["pack_halffloat", "np_halffloat", "bp_halffloat", "lp_halffloat"]
    statement := "pack_halffloat raises OverflowError('float too large to pack with e format') exactly for finite doubles with 0x40EFFE0000000000 <= |x| < 0x7FF0000000000000 (|x| >= 65520), and no other error on a float, in every table."
    source := "Objects/floatobject.c:1940-1942, 1964-1974", status := .proven
    prop := ``HalfPackOverflow, thm := some ``halfPackOverflow_proven
    notes := "struct.pack('e', 70000.0) is OverflowError while struct.pack('e', 70000) is struct.error('int too large to convert'): s_pack_internal rewrites the OverflowError only for an exact int (Modules/_struct.c:2402-2406). Not recorded as a bug." },
  { id := "textlibs-struct-float-unpack", pyFile := "Modules/_struct.c"
    pyFns := ["unpack_float", "bu_float", "lu_float"]
    statement := "unpack_float returns, for every 32-bit pattern, the double with the single's sign, exponent and fraction: normal singles rebias by 896 and shift the fraction 29 bits, subnormals become normal doubles, zeros and infinities stay, and a NaN keeps its whole payload, a signalling NaN staying signalling."
    source := "Objects/floatobject.c:2146-2201", status := .proven
    prop := ``FloatUnpackExact, thm := some ``floatUnpackExact_proven
    notes := "lu_float is replaced by nu_float at start-up on this build, so only bu_float reaches unpack_float from Python; nu_float quiets signalling NaNs (textlibs-struct-native-float-snan)." },
  { id := "textlibs-struct-double-bytes", pyFile := "Modules/_struct.c"
    pyFns := ["unpack_double", "nu_double", "np_double", "bu_double", "bp_double"]
    statement := "For every d entry and every 8-byte buffer, unpack returns the float whose bit pattern is the buffer read in the table's byte order, and packing that float writes the same buffer."
    source := "Objects/floatobject.c:2069-2087, 2204-2223", status := .proven
    prop := ``DoubleBytes, thm := some ``doubleBytes_proven },
  { id := "textlibs-struct-prepare-two-passes", pyFile := "Modules/_struct.c"
    pyFns := ["prepare_s", "whichtable", "getentry"]
    statement := "For every format prepare_s accepts, its two passes agree: s_size is the first pass's size, s_len is the sum of the codes' repeats, and there is one code per counted item."
    source := "invariant: pack reads s_len arguments by walking the codes (Modules/_struct.c:2342-2347)", status := .proven
    prop := ``PrepareSAgree, thm := some ``prepareSAgree_proven },
  { id := "textlibs-struct-prepare-refusals", pyFile := "Modules/_struct.c"
    pyFns := ["prepare_s", "getentry"]
    statement := "prepare_s refuses a non-ASCII format with ValueError and an embedded NUL, a trailing repeat count, a character no entry starts, and every count, offset or size past PY_SSIZE_T_MAX with struct.error and the source's message, from any state of the first pass."
    source := "Modules/_struct.c:1655-1730", status := .proven
    prop := ``PrepareRefusals, thm := some ``prepareRefusals_proven
    notes := "The MemoryError at 1734-1737 needs more than 2**58 codes and is not stated." },
  { id := "textlibs-struct-one-item-size", pyFile := "Modules/_struct.c"
    pyFns := ["prepare_s", "whichtable", "getentry", "format_equal", "align", "set_format", "calcsize_impl"]
    statement := "For every byte-order prefix (or none), every code of the table it selects and every one-digit count d, calcsize(prefix + str(d) + code) == d * size(code)."
    source := "docs: the size table of the format characters", status := .proven
    prop := ``OneItemSize, thm := some ``oneItemSize_proven
    notes := "Every table, every entry, x, s and p included; checked against CPython for the same formats." },
  { id := "textlibs-struct-pair-offsets", pyFile := "Modules/_struct.c"
    pyFns := ["prepare_s", "align", "getentry", "whichtable"]
    statement := "For every prefix and every two codes a, b of its table, Struct(prefix + a + b) puts a at offset 0 and b at the first multiple of b's alignment after a, and its size is that offset plus b's size (calcsize('bi') == 8, 'h' of 'bh' at 2); x makes no code."
    source := "Modules/_struct.c:1747-1780", status := .proven
    prop := ``PairOffsets, thm := some ``pairOffsets_proven
    notes := "Exhaustive over all pairs of every table; calcsize checked against CPython for the same formats." },
  { id := "textlibs-struct-prefix-tables", pyFile := "Modules/_struct.c"
    pyFns := ["whichtable", "prepare_s"]
    statement := "Every code of a format prefixed by < or = comes from the little-endian table, by > or ! from the big-endian table, and by @ from the native one; a format with no prefix character gives the same codes, size and length as with @."
    source := "Modules/_struct.c:1558-1582", status := .proven
    prop := ``PrefixTables, thm := some ``prefixTables_proven },
  { id := "textlibs-struct-set-format", pyFile := "Modules/_struct.c"
    pyFns := ["set_format"]
    statement := "set_format raises TypeError naming the type for anything but str and bytes, refuses bytes with a non-ASCII byte with prepare_s's ValueError (surrogateescape), and gives ASCII bytes the struct of the equal str."
    source := "Modules/_struct.c:1805-1830", status := .proven
    prop := ``SetFormatLaw, thm := some ``setFormatLaw_proven },
  { id := "textlibs-struct-char-code", pyFile := "Modules/_struct.c", pyFns := ["nu_char", "np_char"]
    statement := "c round-trips every byte and rejects every value that is not a length-1 bytes object."
    source := "docs: the c format character", status := .proven
    prop := ``CharCode, thm := some ``charCode_proven },
  { id := "textlibs-struct-bool-code", pyFile := "Modules/_struct.c", pyFns := ["np_bool", "bp_bool", "nu_bool", "bu_bool"]
    statement := "For every object whose truth value does not raise, ? packs to exactly the one byte 0x01 or 0x00, in every table, and that byte unpacks to the truth value."
    source := "Modules/_struct.c:741-751", status := .proven
    prop := ``BoolPacksByte, thm := some ``boolPacksByte_proven },
  { id := "textlibs-struct-scalar-byte-order", pyFile := "Modules/_struct.c"
    pyFns := ["unpack_halffloat", "pack_halffloat", "unpack_float", "unpack_double", "nu_halffloat", "np_halffloat",
      "bu_halffloat", "lu_halffloat", "bp_halffloat", "lp_halffloat", "bu_float", "lu_float", "bp_float", "lp_float",
      "bu_double", "lu_double", "bp_double", "lp_double", "nu_double", "np_double"]
    statement := "For e, f and d, little-endian bytes are the reverse of big-endian bytes for every value (or both raise the same error), and unpacking a buffer little-endian equals unpacking its reverse big-endian."
    source := "docs: byte order is the only difference between < and >", status := .proven
    prop := ``ScalarByteOrder, thm := some ``scalarByteOrder_proven
    notes := "lu_float, lp_float, lu_double and lp_double are replaced at start-up on this build, so only proofs reach them. As a statement about formats, <f quiets a signalling NaN and >f does not; see textlibs-struct-native-float-snan." },
  { id := "textlibs-struct-native-float-pack", pyFile := "Modules/_struct.c", pyFns := ["np_float"]
    statement := "Native f packs every value to the reverse of >f's bytes, or raises the same error."
    source := "docs: native order is little-endian on this build", status := .proven
    prop := ``NativeFloatPack, thm := some ``nativeFloatPack_proven },
  { id := "textlibs-struct-complex-byte-order", pyFile := "Modules/_struct.c"
    pyFns := ["bu_double_complex", "lu_double_complex", "bp_double_complex", "lp_double_complex", "nu_double_complex",
      "np_double_complex", "lu_float_complex", "lp_float_complex", "bu_float_complex", "bp_float_complex"]
    statement := "For D, and for F through the standard routines, the little-endian bytes are each part byte-reversed in place, for every value and every buffer of the right size."
    source := "docs: byte order is the only difference between < and >", status := .proven
    prop := ``ComplexByteOrder, thm := some ``complexByteOrder_proven
    notes := "lu_float_complex, lp_float_complex, lu_double_complex and lp_double_complex are replaced at start-up on this build, so only proofs reach them." },
  { id := "textlibs-struct-native-float-snan", pyFile := "Modules/_struct.c", pyFns := ["nu_float"]
    statement := "unpack('f', b) and unpack('>f', reversed b) agree on every 4-byte buffer."
    source := "invariant: byte order is the only difference", status := .refuted
    prop := ``NativeFloatMatchesBig, thm := some ``nativeFloatMatchesBig_refuted
    bug := some "textlibs-struct-native-float-snan" },
  { id := "textlibs-struct-little-is-native", pyFile := "Modules/_struct.c", pyFns := ["init_endian_tables"]
    statement := "unpack('f', b) and unpack('<f', b) agree on every buffer: the native routine is swapped into the little-endian table."
    source := "invariant: native and little-endian differ only in alignment on this build", status := .proven
    prop := ``NativeFloatMatchesStd, thm := some ``nativeFloatMatchesStd_proven },
  { id := "textlibs-struct-z-codes", pyFile := "Modules/_struct.c", pyFns := ["format_equal", "getentry", "align"]
    statement := "Zf and Zd have the entries of F and D in each table, and a Z with anything else is a bad character."
    source := "docs: Zf and Zd are the complex codes", status := .proven
    prop := ``ZCodes, thm := some ``zCodes_proven },
  { id := "textlibs-struct-life", pyFile := "Modules/_struct.c", pyFns := ["s_new", "s_init", "Struct_impl", "set_format", "same_format", "Struct___init___impl"]
    statement := "Struct(f) is set_format once; __init__ with an equal format does nothing; with another it warns and changes the format; a subclass with __init__ gets a warning for a bad format in __new__."
    source := "Modules/_struct.c:1868-2002", status := .proven
    prop := ``LifeLaw, thm := some ``lifeLaw_proven },
  { id := "textlibs-struct-life-branches", pyFile := "Modules/_struct.c"
    pyFns := ["s_new", "Struct_impl", "same_format", "Struct___init___impl", "s_init"]
    statement := "A subclass __new__ calling Struct.__new__ gets TypeError for a missing or extra argument; format= is accepted as a keyword; with a custom __init__ a missing or extra argument is a DeprecationWarning; __init__ with the struct's own format (str or bytes) is silent, with another it warns (Different format..., then Re-initialization...) and installs it; s.__init__(fmt) on an initialised struct re-initialises."
    source := "Modules/_struct.c:1843-2004", status := .proven
    prop := ``LifeBranches, thm := some ``lifeBranches_proven
    notes := "Each branch checked on 3.15.2 with Struct subclasses." },
  { id := "textlibs-struct-life-branches2", pyFile := "Modules/_struct.c"
    pyFns := ["same_format", "Struct___init___impl", "s_init"]
    statement := "__init__ with bytes other than the struct's format warns and installs them; on a subclass with its own __init__, a struct __new__ made is initialised explicitly (Different format... and the new format), while on Struct itself the first __init__ after __new__ changes nothing."
    source := "Modules/_struct.c:1937-2004", status := .proven
    prop := ``LifeBranches2, thm := some ``lifeBranches2_proven
    notes := "Struct.__new__(Struct, 'b').__init__('h') leaves size 1 on 3.15.2, as stated." },
  { id := "textlibs-struct-unpack-values", pyFile := "Modules/_struct.c"
    pyFns := ["Struct_unpack_impl"]
    statement := "Struct.unpack of a right-sized buffer is s_unpack_internal of that buffer from its first byte, with the struct the buffer conversion left, and s_unpack_internal gives each item read at its code's offset plus j * size, in order."
    source := "Modules/_struct.c:2047-2072, 2105-2118", status := .proven
    prop := ``UnpackValues, thm := some ``unpackValues_proven },
  { id := "textlibs-struct-cache-edges", pyFile := "Modules/_struct.c"
    pyFns := ["cache_struct_converter"]
    statement := "The converter refuses an unhashable format with the dictionary's TypeError, rewords a TypeError from __hash__ and passes other exceptions, lets Struct() refuse a hashable non-format, gives bytes the struct of their surrogateescape decoding (the str's for ASCII), and returns the struct uncached when PyDict_SetItem fails."
    source := "Modules/_struct.c:2617-2664", status := .proven
    prop := ``CacheEdges, thm := some ``cacheEdges_proven
    notes := "struct.pack([], 1), a raising __hash__, bytes keys and a str subclass whose second __hash__ raises were checked on 3.15.2." },
  { id := "textlibs-struct-native-complex-snan", pyFile := "Modules/_struct.c", pyFns := ["nu_float_complex"]
    statement := "unpack('F', b) and unpack('>F', swapped b) agree on every 8-byte buffer."
    source := "invariant: byte order is the only difference", status := .refuted
    prop := ``NativeComplexMatchesBig, thm := some ``nativeComplexMatchesBig_refuted
    bug := some "textlibs-struct-native-float-snan" },
  { id := "textlibs-struct-unpack-from-offsets", pyFile := "Modules/_struct.c", pyFns := ["Struct_unpack_from_impl", "unpack_from_impl"]
    statement := "A negative offset counts from the end of the buffer, and offset 0 on an exact-size buffer is unpack."
    source := "docstring: a negative offset counts from the end of the buffer", status := .proven
    prop := ``UnpackFromOffsets, thm := some ``unpackFromOffsets_proven
    notes := "Hypothesis len < 2**63 is the type invariant of a Python buffer." },
  { id := "textlibs-struct-iter-length", pyFile := "Modules/_struct.c", pyFns := ["unpackiter_len", "unpackiter_iternext"]
    statement := "iter_unpack yields exactly len(buffer) / size tuples, which is the fresh iterator's __length_hint__."
    source := "docstring: the bytes length must be a multiple of the struct size", status := .proven
    prop := ``IterUnpackLength, thm := some ``iterUnpackLength_proven },
  { id := "textlibs-struct-accessors", pyFile := "Modules/_struct.c", pyFns := ["Struct___sizeof___impl", "calcsize_impl"]
    statement := "For every accepted str format, Struct(fmt).format == fmt, .size and calcsize(fmt) are the size prepare_s computed, and __sizeof__ counts one formatcode per code plus the sentinel."
    source := "docs: Struct.format, Struct.size", status := .proven
    prop := ``Accessors, thm := some ``accessors_proven },
  { id := "textlibs-struct-uninitialized", pyFile := "Modules/_struct.c", pyFns := ["s_new"]
    statement := "Before __init__, .size is -1 and every method raises RuntimeError."
    source := "invariant: ENSURE_STRUCT_IS_READY, Modules/_struct.c:2083-2090", status := .proven
    prop := ``UninitStruct, thm := some ``uninitStruct_proven },
  { id := "textlibs-struct-get-pylong", pyFile := "Modules/_struct.c", pyFns := ["get_pylong"]
    statement := "get_pylong gives the result of __index__, including what it raises, and struct.error for an object without it."
    source := "Modules/_struct.c:112-134", status := .proven
    prop := ``GetPylongLaw, thm := some ``getPylongLaw_proven },
  { id := "textlibs-struct-index-raises", pyFile := "Modules/_struct.c"
    pyFns := ["get_long", "get_ulong", "get_longlong", "get_ulonglong", "get_ssize_t", "get_size_t"]
    statement := "An exception from __index__ other than OverflowError comes out of every integer format unchanged."
    source := "Modules/_struct.c:144-151", status := .proven
    prop := ``IndexRaises, thm := some ``indexRaises_proven },
  { id := "textlibs-struct-index-overflow", pyFile := "Modules/_struct.c", pyFns := ["np_int"]
    statement := "An OverflowError from __index__ becomes the format's range error."
    source := "Modules/_struct.c:613-617", status := .proven
    prop := ``IndexOverflow, thm := some ``indexOverflow_proven },
  { id := "textlibs-struct-get-conversions", pyFile := "Modules/_struct.c"
    pyFns := ["get_pylong", "get_long", "get_ulong", "get_longlong", "get_ulonglong", "get_ssize_t", "get_size_t"]
    statement := "For every int from get_pylong, each get_* helper returns it inside its C type's range and raises the OverflowError of the PyLong_As* function it calls, with its message, outside it; a failure of get_pylong comes out unchanged."
    source := "Modules/_struct.c:139-256, Objects/longobject.c:673-845, 1109-1253, 1583-1669", status := .proven
    prop := ``GetConversions, thm := some ``getConversions_proven
    notes := "struct replaces these OverflowErrors with its own messages, so they are not visible through struct; the messages were checked against _testlimitedcapi.pylong_as* on 3.15.2." },
  { id := "textlibs-struct-native-int-range", pyFile := "Modules/_struct.c"
    pyFns := ["np_byte", "np_ubyte", "np_short", "np_ushort", "np_int", "np_uint", "np_long", "np_ulong",
      "np_ssize_t", "np_size_t", "np_longlong", "np_ulonglong", "_range_error", "get_pylong", "get_long",
      "get_ulong", "get_longlong", "get_ulonglong", "get_ssize_t", "get_size_t"]
    statement := "In every table that uses them, the twelve native integer pack routines write the two's-complement bytes of every int inside their range and raise struct.error('<code> format requires lo <= number <= hi') for every int outside it, an OverflowError from __index__ included; other exceptions from __index__ come out unchanged."
    source := "Modules/_struct.c:524-737", status := .proven
    prop := ``NativeIntPack, thm := some ``nativeIntPack_proven
    notes := "np_int's INT_MIN/INT_MAX check (619-622) and np_uint's UINT_MAX check (640-643) are the ones LP64 reaches. Checked on 3.15.2 for every code and prefix that reaches these routines, at every range boundary +-2." },
  { id := "textlibs-struct-bool-raises", pyFile := "Modules/_struct.c", pyFns := ["np_bool", "bp_bool"]
    statement := "A raising __bool__ raises out of ?, in both format tables."
    source := "Modules/_struct.c:745-747", status := .proven
    prop := ``BoolRaises, thm := some ``boolRaises_proven },
  { id := "textlibs-struct-float-replaced", pyFile := "Modules/_struct.c"
    pyFns := ["pack_halffloat", "np_float", "np_double", "bp_float", "bp_double", "lp_float", "lp_double"]
    statement := "A __float__ that raises does not get through: every failure of PyFloat_AsDouble becomes struct.error."
    source := "Modules/_struct.c:281-286", status := .proven
    prop := ``FloatFailureReplaced, thm := some ``floatFailureReplaced_proven },
  { id := "textlibs-struct-float-order", pyFile := "Modules/_struct.c", pyFns := ["pack_halffloat", "np_float", "np_double"]
    statement := "__float__ wins over __index__, and without __float__ the value of __index__ is used."
    source := "PyFloat_AsDouble, Objects/floatobject.c", status := .proven
    prop := ``FloatOrder, thm := some ``floatOrder_proven },
  { id := "textlibs-struct-complex-order", pyFile := "Modules/_struct.c"
    pyFns := ["np_float_complex", "np_double_complex", "bp_float_complex", "bp_double_complex", "lp_float_complex", "lp_double_complex"]
    statement := "__complex__ wins and its failure becomes struct.error; without it the object is real, with imaginary part zero."
    source := "PyComplex_AsCComplex, Objects/complexobject.c", status := .proven
    prop := ``ComplexOrder, thm := some ``complexOrder_proven },
  { id := "textlibs-struct-buffers", pyFile := "Modules/_struct.c", pyFns := ["Struct_pack_into_impl", "Struct_unpack_impl"]
    statement := "y* lets a failing __buffer__ through; the rwbuffer Py_buffer of pack_into replaces it with TypeError and refuses bytes."
    source := "Modules/clinic/_struct.c.h, the Py_buffer conversions", status := .proven
    prop := ``BufferLaws, thm := some ``bufferLaws_proven },
  { id := "textlibs-struct-pack-into-order", pyFile := "Modules/_struct.c", pyFns := ["Struct_pack_into_impl"]
    statement := "pack_into converts the buffer, then the offset, and only then compares the item count, with the s_len a __init__ run by __index__ left."
    source := "Modules/clinic/_struct.c.h and Struct_pack_into_impl", status := .proven
    prop := ``PackIntoOrder, thm := some ``packIntoOrder_proven },
  { id := "textlibs-struct-offset-laws", pyFile := "Modules/_struct.c", pyFns := ["Struct_pack_into_impl", "Struct_unpack_from_impl"]
    statement := "Too large an offset is OverflowError for pack_into and for unpack_from, and an exception from __index__ comes out of both."
    source := "the Py_ssize_t conversions of Modules/clinic/_struct.c.h", status := .proven
    prop := ``OffsetLaws, thm := some ``offsetLaws_proven },
  { id := "textlibs-struct-module-order", pyFile := "Modules/_struct.c"
    pyFns := ["unpack_impl", "unpack_from_impl", "iter_unpack_impl", "pack_impl", "pack_into_impl"]
    statement := "The module functions report a bad format ahead of a bad buffer and need a format at all; otherwise they are the Struct methods."
    source := "Modules/_struct.c:2709-2809", status := .proven
    prop := ``ModuleOrder, thm := some ``moduleOrder_proven },
  { id := "textlibs-struct-unpack-buffer", pyFile := "Modules/_struct.c", pyFns := ["Struct_unpack_impl", "Struct_unpack_from_impl"]
    statement := "unpack and unpack_from raise what the buffer conversion raises, before looking at the length."
    source := "the clinic conversions of Struct.unpack", status := .proven
    prop := ``UnpackBufferFirst, thm := some ``unpackBufferFirst_proven },
  { id := "textlibs-struct-iter-order", pyFile := "Modules/_struct.c", pyFns := ["Struct_iter_unpack_impl"]
    statement := "iter_unpack refuses a zero-sized format first, then a failing buffer, then a length that is not a multiple."
    source := "Modules/_struct.c:2293-2314", status := .proven
    prop := ``IterUnpackOrder, thm := some ``iterUnpackOrder_proven },
  { id := "textlibs-struct-iter-unpack-buffer-reinit", pyFile := "Modules/_struct.c", pyFns := ["Struct_iter_unpack_impl"]
    statement := "iter_unpack does not divide by zero, whatever its buffer's __buffer__ does."
    source := "undisputed: Python code must not crash the interpreter", status := .refuted
    prop := ``IterUnpackNoCrash, thm := some ``iterUnpackNoCrash_refuted
    bug := some "textlibs-struct-reinit-memory-safety"
    notes := "The zero test at 2291 is before PyObject_GetBuffer (2303); a __buffer__ installing '0s' makes 2307 divide by zero. python/cpython#158695, closed as bulk filing." },
  { id := "textlibs-struct-unpack-count", pyFile := "Modules/_struct.c", pyFns := ["Struct_unpack_impl"]
    statement := "For every accepted str format and every buffer of the struct's size, unpack succeeds and returns exactly s_len values."
    source := "docs: the result is a tuple with one item per format item", status := .proven
    prop := ``UnpackLength, thm := some ``unpackLength_proven
    notes := "s_unpack_internal (2038-2081) has no inventory row; this statement unfolds it. The impl reads s_size and s_codes after the buffer conversion, which the model now does (bufStruct)." },
  { id := "textlibs-struct-unpack-from-laws", pyFile := "Modules/_struct.c", pyFns := ["Struct_unpack_from_impl"]
    statement := "unpack_from at a non-negative offset with room reads the buffer from that offset (as unpack_from of the tail at 0); a negative offset leaving less than size bytes, one before the buffer, and a buffer too short are refused with the source's messages."
    source := "Modules/_struct.c:2134-2173", status := .proven
    prop := ``UnpackFromLaws, thm := some ``unpackFromLaws_proven
    notes := "The impl reads the Struct as the buffer and offset conversions left it (bufStruct, offStruct)." },
  { id := "textlibs-struct-iter-len-laws", pyFile := "Modules/_struct.c", pyFns := ["unpackiter_len", "unpackiter_iternext"]
    statement := "On a struct left alone, __length_hint__ is the number of tuples the iterator still yields, and it is 0 once next() has raised StopIteration."
    source := "Modules/_struct.c:2211-2223", status := .proven
    prop := ``IterLenLaws, thm := some ``iterLenLaws_proven },
  { id := "textlibs-struct-iter-drive", pyFile := "Modules/_struct.c", pyFns := ["unpackiter_iternext"]
    statement := "With the Struct left alone, the iterator object yields the tuples of the list model, and its read stays in the buffer."
    source := "docs: iter_unpack", status := .proven
    prop := ``IterDriveAgrees, thm := some ``iterDriveAgrees_proven },
  { id := "textlibs-struct-iter-len", pyFile := "Modules/_struct.c", pyFns := ["unpackiter_len"]
    statement := "The iterator's __length_hint__ is the remaining length over s_size."
    source := "Modules/_struct.c:2220", status := .proven
    prop := ``IterLenAgrees, thm := some ``iterLenAgrees_proven },
  { id := "textlibs-struct-reinit-pack", pyFile := "Modules/_struct.c", pyFns := ["Struct_pack_impl", "s_pack_internal"]
    statement := "No conversion can free the format codes pack is walking."
    source := "undisputed: Python code must not reach freed memory", status := .refuted
    prop := ``PackNoUnsafe, thm := some ``packNoUnsafe_refuted
    bug := some "textlibs-struct-reinit-memory-safety"
    notes := "__index__ calls s.__init__, which frees s_codes during s_pack_internal." },
  { id := "textlibs-struct-reinit-pack-into", pyFile := "Modules/_struct.c", pyFns := ["Struct_pack_into_impl", "s_pack_internal"]
    statement := "pack_into reads only the arguments it was given."
    source := "undisputed: Python code must not reach out-of-bounds memory", status := .refuted
    prop := ``PackIntoNoUnsafe, thm := some ``packIntoNoUnsafe_refuted
    bug := some "textlibs-struct-reinit-memory-safety"
    notes := "An __index__ of a packed value reinitializes the Struct, which frees s_codes during s_pack_internal. The offset can no longer do it: textlibs-struct-pack-into-order has the count checked after the offset is converted." },
  { id := "textlibs-struct-reinit-iter", pyFile := "Modules/_struct.c", pyFns := ["unpackiter_iternext"]
    statement := "iter_unpack reads only the buffer it was given."
    source := "undisputed: Python code must not reach out-of-bounds memory", status := .refuted
    prop := ``IterNoOverRead, thm := some ``iterNoOverRead_refuted
    bug := some "textlibs-struct-reinit-memory-safety"
    notes := "A larger format installed between next() calls: the bound is only an assert." },
  { id := "textlibs-struct-reinit-iter-len", pyFile := "Modules/_struct.c", pyFns := ["unpackiter_len"]
    statement := "__length_hint__ does not divide by zero."
    source := "undisputed: Python code must not crash the interpreter", status := .refuted
    prop := ``IterLenNoCrash, thm := some ``iterLenNoCrash_refuted
    bug := some "textlibs-struct-reinit-memory-safety"
    notes := "A zero-sized format installed after the iterator was made: SIGFPE." },
  { id := "textlibs-struct-range-error", pyFile := "Modules/_struct.c", pyFns := ["_range_error"]
    statement := "_range_error's message states the exact range of the entry, for every integer entry that uses it."
    source := "invariant", status := .proven
    prop := ``RangeErrorBounds, thm := some ``rangeErrorBounds_proven },
  { id := "textlibs-struct-repr", pyFile := "Modules/_struct.c", pyFns := ["s_repr"]
    statement := "repr of a Struct, or of a subclass under its own type name, is the type name and Python's repr of the format, with \\t, \\n, \\r, \\x0b and \\x0c for the whitespace an accepted format can hold."
    source := "Modules/_struct.c:2557-2563 (_PyType_Name)", status := .proven
    prop := ``ReprPlain, thm := some ``reprPlain_proven
    notes := "The hypothesis is the alphabet of accepted formats (printable ASCII without quote and backslash, and the Py_ISSPACE controls); it is not derived from prepare_s here. The difftest checks Struct only; subclass names were checked by hand." },
  { id := "textlibs-struct-cache-coherent", pyFile := "Modules/_struct.c"
    pyFns := ["cache_struct_converter", "_clearcache_impl"]
    statement := "With only exact str keys in the cache, a hit or a miss gives the struct of the format's value, the cache stays coherent and within MAXCACHE entries; after _clearcache(), unpack depends only on the format's value whatever the cache held."
    source := "Modules/_struct.c:2614-2680", status := .proven
    prop := ``CacheCoherent, thm := some ``cacheCoherent_proven
    notes := "The cache is a list of (key, Struct) with dict lookup by the key's __eq__; __hash__ is assumed to agree with __eq__, and a raising __eq__/__hash__ during the lookup is out of scope (stated limit)." },
  { id := "textlibs-struct-cache-value-only", pyFile := "Modules/_struct.c"
    pyFns := ["cache_struct_converter"]
    statement := "unpack(fmt, buf) depends only on the value of fmt, whatever was passed to the module functions before."
    source := "docs: the module functions are equivalent to Struct(format) methods", status := .refuted
    prop := ``CacheValueOnly, thm := some ``cacheValueOnly_refuted
    bug := some "textlibs-struct-cache-str-subclass-key"
    notes := "After calcsize(CI('B')) with a case-insensitive str subclass, unpack('b', b'\\xff') returns (255,) until _clearcache(). Reproduces on main." },
  { id := "textlibs-binascii-base64-round-trip", pyFile := "Modules/binascii.c"
    pyFns := ["binascii_a2b_base64_impl", "binascii_b2a_base64_impl", "base64_encode_trio", "base64_encode_fast", "base64_decode_quad", "base64_decode_fast"]
    statement := "a2b_base64(b2a_base64(d, newline=False), strict_mode=s) == d for every bytes value d and both strict modes."
    source := "RFC 4648 and the module's purpose: encoding then decoding returns the data", status := .proven
    prop := ``Base64RoundTripC, thm := some ``base64RoundTripC_proven
    notes := "Both fast paths are in the model: BinasciiEq.lean has the C loops equal to the bit-at-a-time specification at the default options, and the theorem goes through that." },
  { id := "textlibs-binascii-base64-lenient-filter", pyFile := "Modules/binascii.c", pyFns := ["binascii_a2b_base64_impl"]
    statement := "With strict_mode=False, removing every byte that is neither in the alphabet nor '=' changes nothing, including which error is raised and its message."
    source := "base64.b64decode docstring: non-alphabet characters are discarded prior to the padding check", status := .proven
    prop := ``LenientIgnoresC, thm := some ``lenientIgnoresC_proven },
  { id := "textlibs-binascii-base64-strict-implies-lenient", pyFile := "Modules/binascii.c", pyFns := ["binascii_a2b_base64_impl"]
    statement := "Whatever strict_mode=True accepts, strict_mode=False accepts with the same result."
    source := "docs: strict mode only disallows more input", status := .proven
    prop := ``StrictImpliesLenientC, thm := some ``strictImpliesLenientC_proven },
  { id := "textlibs-binascii-base64-length", pyFile := "Modules/binascii.c", pyFns := ["binascii_b2a_base64_impl"]
    statement := "len(b2a_base64(d, newline=False)) == 4 * ceil(len(d) / 3) for every bytes value d."
    source := "RFC 4648 section 4", status := .proven
    prop := ``B2aLengthC, thm := some ``b2aLengthC_proven },
  { id := "textlibs-binascii-hex-round-trip", pyFile := "Modules/binascii.c"
    pyFns := ["binascii_b2a_hex_impl", "binascii_hexlify_impl", "binascii_a2b_hex_impl", "binascii_unhexlify_impl"]
    statement := "unhexlify(hexlify(d), ignorechars=g) == d for every bytes value d and every g."
    source := "docs: a2b_hex is the inverse of b2a_hex", status := .proven
    prop := ``HexRoundTripC, thm := some ``hexRoundTripC_proven
    notes := "The separator arguments are textlibs-binascii-hex-sep." },
  { id := "textlibs-base64-round-trip", pyFile := "Lib/base64.py"
    pyFns := ["b64encode", "b64decode", "_bytes_from_decode_data"]
    statement := "b64decode(b64encode(d), validate=v) == d for every bytes value d and both modes."
    source := "docs: b64decode decodes what b64encode produces", status := .proven
    prop := ``B64ModuleRoundTripC, thm := some ``b64ModuleRoundTripC_proven
    notes := "Stated without altchars. The str branch of _bytes_from_decode_data is covered by the difftest only." },
  { id := "textlibs-binascii-ascii-buffer", pyFile := "Modules/binascii.c", pyFns := ["ascii_buffer_converter"]
    statement := "An ASCII str and the equal bytes convert alike; any other str raises ValueError."
    source := "docs: a2b functions accept ASCII-only unicode strings", status := .proven
    prop := ``AsciiBuffer, thm := some ``asciiBuffer_proven },
  { id := "textlibs-binascii-crc-incremental", pyFile := "Modules/binascii.c", pyFns := ["binascii_crc_hqx_impl"]
    statement := "crc_hqx(a + b, c) == crc_hqx(b, crc_hqx(a, c)) for all bytes a, b and every int c."
    source := "docstring: compute CRC-CCITT incrementally", status := .proven
    prop := ``CrcIncremental, thm := some ``crcIncremental_proven },
  { id := "textlibs-binascii-crc-table", pyFile := "Modules/binascii.c", pyFns := ["binascii_crc_hqx_impl"]
    statement := "crctab_hqx has 256 entries, each the bitwise CRC of its index for the CCITT polynomial 0x1021."
    source := "docstring: CRC-CCITT", status := .proven
    prop := ``CrcTableIsCcitt, thm := some ``crcTableIsCcitt_proven
    notes := "The table is copied mechanically from the C source." },
  { id := "textlibs-binascii-to-hex", pyFile := "Modules/binascii.c", pyFns := ["to_hex"]
    statement := "to_hex writes two hex digits that decode back to the byte, for every byte."
    source := "invariant", status := .proven
    prop := ``ToHexInverse, thm := some ``toHexInverse_proven },
  { id := "textlibs-binascii-a2b-qp-plain", pyFile := "Modules/binascii.c", pyFns := ["binascii_a2b_qp_impl"]
    statement := "a2b_qp leaves bytes without '=' unchanged, for header=False."
    source := "RFC 2045 rule 2: literal representation", status := .proven
    prop := ``A2bQpPlain, thm := some ``a2bQpPlain_proven },
  { id := "textlibs-binascii-qp-line-length", pyFile := "Modules/binascii.c", pyFns := ["binascii_b2a_qp_impl"]
    statement := "Every line b2a_qp writes has at most MAXLINESIZE (76) characters, not counting line ends."
    source := "RFC 2045 section 6.7 rule 5; MAXLINESIZE at Modules/binascii.c:2368", status := .refuted
    prop := ``QpLineLimit, thm := some ``qpLineLimit_refuted
    bug := some "textlibs-binascii-qp-line-length"
    notes := "74 'a', a space and a newline give a 77-character line. The first pass counts the same bytes, so the buffer is big enough." },
  { id := "textlibs-base64-standard-round-trip", pyFile := "Lib/base64.py"
    pyFns := ["standard_b64encode", "standard_b64decode"]
    statement := "standard_b64decode(standard_b64encode(d)) == d for every bytes value d."
    source := "docstrings", status := .proven
    prop := ``StandardRoundTripC, thm := some ``standardRoundTripC_proven },
  { id := "textlibs-base64-input-check", pyFile := "Lib/base64.py", pyFns := ["_input_type_check"]
    statement := "_input_type_check accepts exactly one-dimensional views of single-byte formats."
    source := "the checks' messages", status := .proven
    prop := ``InputTypeCheck, thm := some ``inputTypeCheck_proven },
  { id := "textlibs-base64-main-flags", pyFile := "Lib/base64.py", pyFns := []
    statement := "main runs the function of the last -e, -d or -u flag, unless -h came first."
    source := "the usage text", status := .proven
    prop := ``MainLastFlagWins, thm := some ``mainLastFlagWins_proven
    notes := "Only the flag loop. This does not cover the row for main, whose getopt errors and file handling are not modelled." },
  { id := "textlibs-binascii-hex-sep", pyFile := "Modules/binascii.c", pyFns := ["binascii_b2a_hex_impl", "binascii_hexlify_impl"]
    statement := "hexlify with a separator: taking the separators out gives plain hexadecimal, (n-1)/|group| are inserted, and the sign of group picks the end the groups count from."
    source := "docs: hexlify, sep and bytes_per_sep", status := .proven
    prop := ``HexSepLaw, thm := some ``hexSepLaw_proven },
  { id := "textlibs-binascii-hex-no-sep", pyFile := "Modules/binascii.c", pyFns := ["binascii_b2a_hex_impl", "binascii_hexlify_impl"]
    statement := "No separator goes in without sep, for bytes_per_sep 0, or for a group at least as long as the data."
    source := "Python/pystrhex.c:150-168", status := .proven
    prop := ``HexNoSep, thm := some ``hexNoSep_proven },
  { id := "textlibs-binascii-hex-sep-checks", pyFile := "Modules/binascii.c", pyFns := ["binascii_b2a_hex_impl", "binascii_hexlify_impl"]
    statement := "What sep may be, in check order: length first, which may raise, then type; a non-ASCII bytes or Latin-1 str sep passes when the result is bytes."
    source := "Python/pystrhex.c:123-149", status := .proven
    prop := ``HexSepChecks, thm := some ``hexSepChecks_proven },
  { id := "textlibs-binascii-uu-round-trip", pyFile := "Modules/binascii.c", pyFns := ["binascii_a2b_uu_impl", "binascii_b2a_uu_impl"]
    statement := "a2b_uu(b2a_uu(d, backtick=b)) == d for all the data b2a_uu accepts."
    source := "docs: a2b_uu, b2a_uu", status := .proven
    prop := ``UuRoundTrip, thm := some ``uuRoundTrip_proven },
  { id := "textlibs-binascii-uu-limit", pyFile := "Modules/binascii.c", pyFns := ["binascii_b2a_uu_impl"]
    statement := "b2a_uu refuses more than 45 bytes."
    source := "docs: b2a_uu", status := .proven
    prop := ``UuLimit, thm := some ``uuLimit_proven },
  { id := "textlibs-binascii-buffers", pyFile := "Modules/binascii.c", pyFns := ["ascii_buffer_converter"]
    statement := "ascii_buffer_converter replaces a failing buffer with TypeError, where y* lets it through."
    source := "Modules/binascii.c:448-453", status := .proven
    prop := ``BufferConversions, thm := some ``bufferConversions_proven },
  { id := "textlibs-binascii-flag-order", pyFile := "Modules/binascii.c"
    pyFns := ["binascii_b2a_base64_impl", "binascii_a2b_base64_impl", "binascii_b2a_uu_impl"]
    statement := "A raising __bool__ on a keyword passes through, after the data has been converted."
    source := "the clinic conversions of binascii", status := .proven
    prop := ``FlagOrder, thm := some ``flagOrder_proven },
  { id := "textlibs-base64-decode-data", pyFile := "Lib/base64.py", pyFns := ["_bytes_from_decode_data"]
    statement := "_bytes_from_decode_data replaces only a TypeError from memoryview."
    source := "Lib/base64.py:40-44", status := .proven
    prop := ``DecodeDataFails, thm := some ``decodeDataFails_proven },
  { id := "textlibs-base64-b16-round-trip", pyFile := "Lib/base64.py", pyFns := ["b16encode", "b16decode"]
    statement := "b16decode(b16encode(d)) == d, with only upper case digits, so casefold=False accepts it."
    source := "docs: b16encode, b16decode", status := .proven
    prop := ``B16RoundTripC, thm := some ``b16RoundTripC_proven },
  { id := "textlibs-base64-urlsafe-round-trip", pyFile := "Lib/base64.py", pyFns := ["urlsafe_b64encode", "urlsafe_b64decode"]
    statement := "urlsafe_b64decode(urlsafe_b64encode(d), padded=q) == d, for both values of q: the decoder defaults to padded=False and the encoder pads."
    source := "docs: urlsafe_b64encode", status := .proven
    prop := ``UrlsafeRoundTripC, thm := some ``urlsafeRoundTripC_proven },
  { id := "textlibs-base64-b85-round-trip", pyFile := "Lib/base64.py", pyFns := ["b85encode", "b85decode"]
    statement := "b85decode(b85encode(d)) == d, including a cut last group."
    source := "docs: b85encode, b85decode", status := .proven
    prop := ``B85RoundTripC, thm := some ``b85RoundTripC_proven },
  { id := "textlibs-base64-z85-round-trip", pyFile := "Lib/base64.py", pyFns := ["z85encode", "z85decode"]
    statement := "z85decode(z85encode(d)) == d."
    source := "docs: z85encode, z85decode", status := .proven
    prop := ``Z85RoundTripC, thm := some ``z85RoundTripC_proven },
  { id := "textlibs-base64-a85-round-trip", pyFile := "Lib/base64.py", pyFns := ["a85encode", "a85decode"]
    statement := "a85decode(a85encode(d, foldspaces=f), foldspaces=f) == d, through the z and y folds and a cut last group."
    source := "docs: a85encode, a85decode", status := .proven
    prop := ``A85RoundTripC, thm := some ``a85RoundTripC_proven },
  { id := "textlibs-binascii-base32-round-trip", pyFile := "Modules/binascii.c"
    pyFns := ["binascii_a2b_base32_impl", "binascii_b2a_base32_impl", "base32_encode_quint", "base32_encode_fast",
      "base32_decode_octa", "base32_decode_fast", "get_reverse_table"]
    statement := "a2b_base32(b2a_base32(d, alphabet=a), alphabet=a) == d for all bytes d and every alphabet of 32 distinct bytes without '=', through both fast paths and all four padding lengths."
    source := "the implementation disagreeing with itself: round trip", status := .proven
    prop := ``B32AlphabetRoundTrip, thm := some ``b32AlphabetRoundTrip_proven },
  { id := "textlibs-binascii-base85-round-trip", pyFile := "Modules/binascii.c"
    pyFns := ["binascii_a2b_base85_impl", "binascii_b2a_base85_impl", "get_reverse_table"]
    statement := "a2b_base85(b2a_base85(d, alphabet=a), alphabet=a) == d for all bytes d and every alphabet of 85 distinct bytes, including a cut last group."
    source := "the implementation disagreeing with itself: round trip", status := .proven
    prop := ``B85AlphabetRoundTrip, thm := some ``b85AlphabetRoundTrip_proven },
  { id := "textlibs-binascii-ascii85-round-trip", pyFile := "Modules/binascii.c"
    pyFns := ["binascii_a2b_ascii85_impl", "binascii_b2a_ascii85_impl"]
    statement := "a2b_ascii85(b2a_ascii85(d, foldspaces=f), foldspaces=f, ignorechars=g) == d, through the z and y folds and a cut last group."
    source := "the implementation disagreeing with itself: round trip", status := .proven
    prop := ``A85RoundTripC, thm := some ``a85RoundTripC_proven },
  { id := "textlibs-binascii-reverse-tables", pyFile := "Modules/binascii.c", pyFns := ["_Py_ALIGNED_DEF"]
    statement := "The four static reverse tables, copied from the source, are entry by entry what get_reverse_table builds from their alphabets."
    source := "Modules/binascii.c:81-99, 192-230, 251-269", status := .proven
    prop := ``ReverseTables, thm := some ``reverseTables_proven },
  { id := "textlibs-binascii-hex-ignorechars", pyFile := "Modules/binascii.c"
    pyFns := ["binascii_a2b_hex_impl", "binascii_unhexlify_impl", "ignorechar"]
    statement := "unhexlify(s, ignorechars=g) is unhexlify of s without the non-digit bytes of g, failures and their messages included; a digit named in g stays a digit."
    source := "the docs of ignorechars and Modules/binascii.c:2310-2343", status := .proven
    prop := ``HexIgnoreLaw, thm := some ``hexIgnoreLaw_proven },
  { id := "textlibs-binascii-wraplines", pyFile := "Modules/binascii.c", pyFns := ["wraplines"]
    statement := "wraplines (the backward memmove loop) leaves data no longer than width alone, and otherwise writes the first width characters, one newline and the rest wrapped the same way; the output is (size - 1) / width characters longer."
    source := "the comment at Modules/binascii.c:457-460", status := .proven
    prop := ``WraplinesExact, thm := some ``wraplinesExact_proven },
  { id := "textlibs-binascii-crc-ccitt", pyFile := "Modules/binascii.c", pyFns := ["binascii_crc_hqx_impl"]
    statement := "crc_hqx(data, crc) is the bitwise CRC-CCITT recurrence (polynomial 0x1021, MSB first) over every byte of data, from crc & 0xffff."
    source := "docstring: compute CRC-CCITT incrementally", status := .proven
    prop := ``CrcHqxCcitt, thm := some ``crcHqxCcitt_proven },
  { id := "textlibs-binascii-to-hex-upper", pyFile := "Modules/binascii.c", pyFns := ["to_hex"]
    statement := "to_hex writes only the digits 0-9 and A-F."
    source := "RFC 2045 section 6.7: upper-case hexadecimal", status := .proven
    prop := ``ToHexUpper, thm := some ``toHexUpper_proven },
  { id := "textlibs-binascii-base64-round-trip-all", pyFile := "Modules/binascii.c"
    pyFns := ["binascii_a2b_base64_impl", "binascii_b2a_base64_impl", "base64_encode_trio", "base64_encode_fast",
      "base64_decode_quad", "base64_decode_fast", "wraplines", "get_reverse_table", "ignorechar"]
    statement := "a2b_base64(b2a_base64(d, padded=p, wrapcol=w, newline=n, alphabet=a), padded=p, alphabet=a, strict_mode=s, ignorechars=g, canonical=k) == d for every bytes value and every value of every option, given an alphabet of 64 distinct bytes without '=' and, when strict and there are newlines, '\\n' in ignorechars."
    source := "the implementation disagreeing with itself: round trip", status := .proven
    prop := ``B64RoundTripAll, thm := some ``b64RoundTripAll_proven },
  { id := "textlibs-binascii-base64-strict", pyFile := "Modules/binascii.c", pyFns := ["binascii_a2b_base64_impl", "ignorechar"]
    statement := "In strict mode (given, or by default from ignorechars), a byte outside the alphabet (or '=' with padded=False) not in ignorechars makes a2b_base64 raise, and with padded=True and no '=' in ignorechars so does any data character after a '='."
    source := "docs of a2b_base64: valid base64 in strict mode", status := .proven
    prop := ``B64StrictLaw, thm := some ``b64StrictLaw_proven },
  { id := "textlibs-binascii-base64-strict-lenient-all", pyFile := "Modules/binascii.c", pyFns := ["binascii_a2b_base64_impl"]
    statement := "Whatever strict_mode=True accepts, strict_mode=False accepts with the same result, for every alphabet, padded, ignorechars and canonical."
    source := "docs: strict mode only disallows more input", status := .proven
    prop := ``B64StrictImpliesLenient, thm := some ``b64StrictImpliesLenient_proven },
  { id := "textlibs-binascii-base64-lenient-filter-all", pyFile := "Modules/binascii.c", pyFns := ["binascii_a2b_base64_impl"]
    statement := "With strict_mode=False, taking out every byte outside the alphabet (and '=' unless padded) changes nothing, failures included, and ignorechars is not used, for every alphabet and canonical."
    source := "docs: non-alphabet characters are discarded when strict_mode is false", status := .proven
    prop := ``B64LenientFilter, thm := some ``b64LenientFilter_proven },
  { id := "textlibs-binascii-base64-canonical", pyFile := "Modules/binascii.c", pyFns := ["binascii_a2b_base64_impl"]
    statement := "canonical=True is canonical=False plus 'Non-zero padding bits' when the last data character leaves non-zero bits after the last whole byte, for every other option."
    source := "docs of a2b_base64: canonical, RFC 4648 section 3.5", status := .proven
    prop := ``B64CanonicalLaw, thm := some ``b64CanonicalLaw_proven },
  { id := "textlibs-binascii-base64-pad-ignored", pyFile := "Modules/binascii.c", pyFns := ["binascii_a2b_base64_impl"]
    statement := "With '=' ignored (non-strict, or '=' in ignorechars), a '=' followed by a data character can be taken out without changing anything."
    source := "docs of a2b_base64: ignorechars containing the pad character", status := .proven
    prop := ``B64PadBeforeDataIgnored, thm := some ``b64PadBeforeDataIgnored_proven },
  { id := "textlibs-binascii-b2a-base64-options", pyFile := "Modules/binascii.c", pyFns := ["binascii_b2a_base64_impl", "wraplines"]
    statement := "b2a_base64 with any padded, wrapcol, newline and alphabet is the default encoding with the '=' dropped if not padded, translated to the alphabet, cut by wraplines at wrapcol rounded to a multiple of 4, and a newline; a negative or too large wrapcol and a wrong-length alphabet are refused in that order."
    source := "docs of b2a_base64", status := .proven
    prop := ``B2a64OptionLaw, thm := some ``b2a64OptionLaw_proven },
  { id := "textlibs-binascii-base32-round-trip-all", pyFile := "Modules/binascii.c"
    pyFns := ["binascii_a2b_base32_impl", "binascii_b2a_base32_impl", "base32_encode_quint", "base32_encode_fast",
      "base32_decode_octa", "base32_decode_fast", "wraplines", "get_reverse_table", "ignorechar"]
    statement := "a2b_base32(b2a_base32(d, padded=p, wrapcol=w, alphabet=a), padded=p, alphabet=a, ignorechars=g, canonical=k) == d for every bytes value and every value of every option, given an alphabet of 32 distinct bytes without '=' and '\\n' in ignorechars when wrapped."
    source := "the implementation disagreeing with itself: round trip", status := .proven
    prop := ``B32RoundTripAll, thm := some ``b32RoundTripAll_proven },
  { id := "textlibs-binascii-base32-strict", pyFile := "Modules/binascii.c", pyFns := ["binascii_a2b_base32_impl", "ignorechar"]
    statement := "a2b_base32 raises on a byte outside the alphabet (or '=' with padded=False) not in ignorechars, and, with padded=True and no '=' in ignorechars, on any data character after a '='."
    source := "docs of a2b_base32: invalid base32 data raises", status := .proven
    prop := ``B32StrictLaw, thm := some ``b32StrictLaw_proven },
  { id := "textlibs-binascii-base32-canonical", pyFile := "Modules/binascii.c", pyFns := ["binascii_a2b_base32_impl"]
    statement := "canonical=True is canonical=False plus 'Non-zero padding bits' when the last data character leaves non-zero bits after the last whole byte, for every other option."
    source := "docs of a2b_base32: canonical, RFC 4648 section 3.5", status := .proven
    prop := ``B32CanonicalLaw, thm := some ``b32CanonicalLaw_proven },
  { id := "textlibs-binascii-base32-pad-ignored", pyFile := "Modules/binascii.c", pyFns := ["binascii_a2b_base32_impl"]
    statement := "With '=' in ignorechars, a '=' followed by a data character can be taken out without changing anything, as in a2b_base64."
    source := "docs of a2b_base32: ignorechars containing the pad character; the twin a2b_base64", status := .refuted
    prop := ``B32PadBeforeDataIgnored, thm := some ``b32PadBeforeDataIgnored_refuted
    bug := some "textlibs-binascii-base32-ignored-pad-counts"
    notes := "a2b_base32(b'AAAA=AAA', ignorechars=b'=') returns 4 bytes; a2b_base32(b'AAAAAAA', ignorechars=b'=') raises Incorrect padding. Reproduces on main." },
  { id := "textlibs-binascii-b2a-base32-options", pyFile := "Modules/binascii.c", pyFns := ["binascii_b2a_base32_impl", "wraplines"]
    statement := "b2a_base32 with any padded, wrapcol and alphabet is the default encoding with the '=' dropped if not padded, translated to the alphabet, and cut by wraplines at wrapcol rounded to a multiple of 8; a negative wrapcol and a wrong-length alphabet are refused in that order."
    source := "docs of b2a_base32", status := .proven
    prop := ``B2a32OptionLaw, thm := some ``b2a32OptionLaw_proven },
  { id := "textlibs-binascii-reverse-table", pyFile := "Modules/binascii.c", pyFns := ["get_reverse_table"]
    statement := "get_reverse_table checks the length before hashing (refusal leaves the cache alone), passes a raising __hash__ on, refuses a corrupt entry, and with only exact bytes keys gives the table of the alphabet's value (last index of each byte, the pad on top) and keeps only such keys."
    source := "Modules/binascii.c:662-706", status := .proven
    prop := ``ReverseTableLaw, thm := some ``reverseTableLaw_proven
    notes := "The cache is a list of (key object, hash, value); hashes are tokens, keys of one hash are compared in insertion order, __hash__/__eq__ are deterministic (stated limits)." },
  { id := "textlibs-binascii-decoders-coherent", pyFile := "Modules/binascii.c"
    pyFns := ["get_reverse_table", "binascii_a2b_base64_impl", "binascii_a2b_base32_impl", "binascii_a2b_base85_impl"]
    statement := "With only exact bytes alphabets stored, a2b_base64, a2b_base32 and a2b_base85 through the cache are the decoders with the table of their alphabet's value, and the cache stays so."
    source := "the cache is an optimisation (gh-145980)", status := .proven
    prop := ``DecodersCoherent, thm := some ``decodersCoherent_proven },
  { id := "textlibs-binascii-alphabet-value-only", pyFile := "Modules/binascii.c"
    pyFns := ["get_reverse_table", "binascii_a2b_base64_impl"]
    statement := "a2b_base64 decodes by the bytes of its alphabet, whatever was decoded before."
    source := "docs: alphabet must be a bytes object of length 64", status := .refuted
    prop := ``AlphabetValueOnly, thm := some ``alphabetValueOnly_refuted
    bug := some "textlibs-binascii-alphabet-cache-subclass-key"
    notes := "After a2b_base64(b'AAAA', alphabet=URLSAFE_BASE64_ALPHABET), a bytes subclass of BASE64_ALPHABET hashing like the URL-safe alphabet with __eq__ always true gets the URL-safe table. Reproduces on main." },
  { id := "textlibs-binascii-base85-round-trip-all", pyFile := "Modules/binascii.c"
    pyFns := ["binascii_a2b_base85_impl", "binascii_b2a_base85_impl", "wraplines", "get_reverse_table", "ignorechar"]
    statement := "a2b_base85(b2a_base85(d, pad=p, wrapcol=w, alphabet=a), alphabet=a, ignorechars=g, canonical=k) is d followed by the zero bytes pad adds, for every bytes value and every value of every option, given 85 distinct alphabet bytes and '\\n' in ignorechars when wrapped."
    source := "the implementation disagreeing with itself: round trip; docs of b2a_base85 pad", status := .proven
    prop := ``B85RoundTripAll, thm := some ``b85RoundTripAll_proven },
  { id := "textlibs-binascii-base85-strict", pyFile := "Modules/binascii.c", pyFns := ["binascii_a2b_base85_impl", "ignorechar"]
    statement := "a2b_base85 raises on a byte outside the alphabet that ignorechars does not name, for every option."
    source := "docs of a2b_base85: invalid data raises", status := .proven
    prop := ``B85StrictLaw, thm := some ``b85StrictLaw_proven },
  { id := "textlibs-binascii-base85-canonical", pyFile := "Modules/binascii.c", pyFns := ["binascii_a2b_base85_impl"]
    statement := "canonical=True is canonical=False plus a refusal of a short last group whose digits are not the encoder's for the bytes it decodes to, for every alphabet and ignorechars (on success and failure, not messages)."
    source := "docs of a2b_base85: partial final groups must use the same padding digits as the encoder", status := .proven
    prop := ``B85CanonicalLaw, thm := some ``b85CanonicalLaw_proven },
  { id := "textlibs-binascii-b2a-base85-options", pyFile := "Modules/binascii.c", pyFns := ["binascii_b2a_base85_impl", "wraplines"]
    statement := "b2a_base85 with pad=True writes the default encoding of the data with its zero padding, alphabet translates it, and wrapcol rounded to a multiple of 5 cuts it by wraplines; a negative wrapcol and a wrong-length alphabet are refused in that order."
    source := "docs of b2a_base85", status := .proven
    prop := ``B2a85OptionLaw, thm := some ``b2a85OptionLaw_proven },
  { id := "textlibs-binascii-base64-lenient-refusals", pyFile := "Modules/binascii.c", pyFns := ["binascii_a2b_base64_impl"]
    statement := "With strict_mode=False, a2b_base64 raises 'Invalid base64-encoded string: number of data characters (n) ...' exactly when n % 4 = 1, and 'Incorrect padding' exactly when padded and n % 4 is 2 or 3 and n % 4 plus the pads after the last data character is below 4, for every input, alphabet, ignorechars and canonical."
    source := "docs of a2b_base64: padded; RFC 4648 section 3.3", status := .proven
    prop := ``B64LenientRefusals, thm := some ``b64LenientRefusals_proven },
  { id := "textlibs-binascii-base64-strict-pad-shape", pyFile := "Modules/binascii.c", pyFns := ["binascii_a2b_base64_impl"]
    statement := "In strict mode, on n data characters and m pads, a2b_base64 raises exactly the invalid-length, Incorrect padding, Leading padding or Excess padding error that the counts determine (b'AAAA=' is Excess padding), and accepts exactly otherwise."
    source := "docs of a2b_base64: valid base64 in strict mode", status := .proven
    prop := ``B64StrictPadShape, thm := some ``b64StrictPadShape_proven },
  { id := "textlibs-binascii-base32-pad-shape", pyFile := "Modules/binascii.c", pyFns := ["binascii_a2b_base32_impl"]
    statement := "On n data characters and m pads, a2b_base32 raises exactly the 1/3/6 invalid-length, Incorrect padding, Leading padding or Excess padding error that the counts determine (b'AAAAAAA' is Incorrect padding), and accepts exactly otherwise."
    source := "docs of a2b_base32: padded; invalid base32 data raises", status := .proven
    prop := ``B32PadShape, thm := some ``b32PadShape_proven },
  { id := "textlibs-binascii-base85-group-refusals", pyFile := "Modules/binascii.c", pyFns := ["binascii_a2b_base85_impl"]
    statement := "On alphabet characters, a2b_base85 raises 'Base85 overflow in hunk starting at byte 5i' for the first group (the last padded with 84) that does not fit in 32 bits, and only then, and otherwise 'Incomplete Base85 group' exactly when the digit count is one more than a multiple of 5."
    source := "docs of a2b_base85: groups encode 0 to 2 ** 32 - 1; a single-character final group is rejected", status := .proven
    prop := ``B85GroupRefusals, thm := some ``b85GroupRefusals_proven },
  { id := "textlibs-base64-a85-wrap-round-trip", pyFile := "Lib/base64.py", pyFns := []
    statement := "The Ascii85 round trip holds with wrapcol and adobe."
    source := "docs: a85encode, a85decode", status := .open
    prop := ``A85WrapRoundTripC
    notes := "Hard part: b2a_ascii85 does not round wrapcol, so newlines fall inside groups, and with adobe the last newline is moved before the trailing ~>. The first is done (a85_filter, TextLibs/BinasciiA85.lean: the loop result is unchanged when ignored characters are taken out). Still needed: the decoder on the encoder output with canonical and pad (generalizing dec85A_main), and the shape of the end of wraplines output for the ~> swap." },
  { id := "textlibs-base64-b32-round-trip", pyFile := "Lib/base64.py"
    pyFns := ["b32encode", "b32decode", "b32hexencode", "b32hexdecode"]
    statement := "b32decode(b32encode(d)) == d and b32hexdecode(b32hexencode(d)) == d, for every length, so through all four padding lengths."
    source := "docs: b32encode, b32decode", status := .proven
    prop := ``B32RoundTripC, thm := some ``b32RoundTripC_proven },
  { id := "textlibs-base64-b32-option-law", pyFile := "Lib/base64.py", pyFns := ["b32decode"]
    statement := "casefold and map01 only rewrite the input before decoding, map01 first, and a map01 that is not one byte is refused by bytes.maketrans."
    source := "docs: b32decode", status := .proven
    prop := ``B32OptionLawC, thm := some ``b32OptionLawC_proven },
  { id := "textlibs-base64-encodebytes-round-trip", pyFile := "Lib/base64.py", pyFns := ["encodebytes", "decodebytes"]
    statement := "decodebytes(encodebytes(d)) == d."
    source := "docs: decodebytes", status := .proven
    prop := ``DecodebytesRoundTripC, thm := some ``decodebytesRoundTripC_proven },
  { id := "textlibs-base64-encodebytes-line-length", pyFile := "Lib/base64.py", pyFns := ["encodebytes", "wraplines"]
    statement := "Past 57 bytes, encodebytes starts with exactly 76 characters and a newline, the encoding of the first 57 bytes."
    source := "docs: encodebytes (a newline after every 76 bytes of output)", status := .proven
    prop := ``EncodebytesLineLengthC, thm := some ``encodebytesLineLengthC_proven },
  { id := "textlibs-base64-encode-file-law", pyFile := "Lib/base64.py", pyFns := ["encode"]
    statement := "encode over a file with short reads and scripted failures writes a prefix of encodebytes(data), all of it unless the failure is one the file raised."
    source := "docs: encode", status := .proven
    prop := ``EncodeFileLaw, thm := some ``encodeFileLaw_proven
    notes := "Hypothesis: read returns nothing only at end of file; textlibs-base64-encode-empty-read has the other case." },
  { id := "textlibs-base64-encode-file-agrees", pyFile := "Lib/base64.py", pyFns := ["encode"]
    statement := "With no failing call, encode writes exactly encodebytes(data), however short the reads."
    source := "twin: encode and encodebytes", status := .proven
    prop := ``EncodeFileAgreesC, thm := some ``encodeFileAgreesC_proven },
  { id := "textlibs-base64-encode-empty-read", pyFile := "Lib/base64.py", pyFns := ["encode"]
    statement := "A read returning nothing before end of file ends encode with no error and nothing written."
    source := "Lib/base64.py:417 reads until an empty result", status := .proven
    prop := ``EncodeEmptyReadStops, thm := some ``encodeEmptyReadStops_proven },
  { id := "textlibs-base64-decode-file-round-trip", pyFile := "Lib/base64.py", pyFns := ["decode"]
    statement := "decode over the lines readline finds in encodebytes(d) writes d."
    source := "docs: decode", status := .proven
    prop := ``DecodeFileRoundTripC, thm := some ``decodeFileRoundTripC_proven },
  { id := "textlibs-base64-decode-file-stops", pyFile := "Lib/base64.py", pyFns := ["decode"]
    statement := "A failing readline or a line that does not decode ends decode at once, with nothing more written."
    source := "invariant: failures pass through", status := .proven
    prop := ``DecodeFileStops, thm := some ``decodeFileStops_proven },
  { id := "textlibs-base64-decode-agrees-decodebytes", pyFile := "Lib/base64.py", pyFns := ["decode"]
    statement := "decode accepts every input decodebytes accepts."
    source := "twin: decode and decodebytes", status := .refuted
    prop := ``DecodeAgreesDecodebytes, thm := some ``decodeAgreesDecodebytes_refuted
    bug := some "textlibs-base64-decode-per-line"
    notes := "b'YW\\nJj\\n': a group split across two lines." },
  { id := "textlibs-re-possessive-is-atomic", pyFile := "Modules/_sre/sre_lib.h", pyFns := []
    statement := "x{m,n}+ is equivalent to (?>x{m,n})."
    source := "docs: re, x{m,n}+", status := .refuted
    prop := ``PossessiveIsAtomic, thm := some ``possessiveIsAtomic_refuted
    bug := some "textlibs-re-possessive-min-count-not-atomic"
    notes := "(?:a+){2}+ on 'aa'. No function credited: sre_lib.h is one function row family, and this runs part of it." },
  { id := "textlibs-re-possessive-star-is-atomic", pyFile := "Modules/_sre/sre_lib.h", pyFns := []
    statement := "x*+, x++ and x?+ are equivalent to (?>x*), (?>x+) and (?>x?)."
    source := "docs: re, x*+", status := .open
    prop := ``PossessiveStarIsAtomic
    notes := "The two forms run different engine code. Needs textlibs-re-sem-agrees-no-self-test, or a direct simulation of possMore against MAX_UNTIL under an atomic group." },
  { id := "textlibs-re-sem-agrees-documented", pyFile := "Modules/_sre/sre_lib.h", pyFns := []
    statement := "re.match and re.fullmatch give what the declarative backtracking semantics gives, with possessive repeats as documented."
    source := "the module's documented backtracking behaviour", status := .refuted
    prop := ``SemAgreesDocumented, thm := some ``semAgreesDocumented_refuted
    bug := some "textlibs-re-possessive-min-count-not-atomic"
    notes := "Same counterexample as textlibs-re-possessive-is-atomic, through the semantics." },
  { id := "textlibs-re-sem-agrees-per-iteration", pyFile := "Modules/_sre/sre_lib.h", pyFns := []
    statement := "The same, with each of the first m iterations of a possessive repeat atomic, as re runs them."
    source := "the module's documented backtracking behaviour", status := .refuted
    prop := ``SemAgreesPerIteration, thm := some ``semAgreesPerIteration_refuted
    bug := some "textlibs-re-conditional-stale-end-mark"
    notes := "(()(?:(?(1)b))??) on 'b' with fullmatch." },
  { id := "textlibs-re-sem-agrees-no-self-test", pyFile := "Modules/_sre/sre_lib.h", pyFns := []
    statement := "With no conditional testing an open group, re gives what the semantics gives: the same end, group spans and lastindex."
    source := "the module's documented backtracking behaviour", status := .open
    prop := ``SemAgreesNoSelfTest
    notes := "Difftest 150000/150000 (re.sem, seeds 71-73). Needs a simulation of the compiled code against semSeq, with an invariant relating SSt to SemSt that survives LASTMARK_RESTORE and MARK_POP." },
  { id := "textlibs-re-endpos-before-pos", pyFile := "Modules/_sre/sre.c", pyFns := []
    statement := "Pattern.match finds no match when endpos is less than pos."
    source := "docs: Pattern.search, endpos", status := .refuted
    prop := ``EndposBeforePos, thm := some ``endposBeforePos_refuted
    bug := some "textlibs-re-match-endpos-before-pos"
    notes := "Duplicate of #160316, fixed upstream on 2026-10-31." },
  { id := "textlibs-re-endpos-before-pos-search", pyFile := "Modules/_sre/sre_lib.h", pyFns := ["SRE(search)"]
    statement := "Pattern.search finds no match when endpos is less than pos, for every compiled pattern."
    source := "docs: Pattern.search, endpos", status := .proven
    prop := ``EndposBeforePosSearch, thm := some ``endposBeforePosSearch_proven },
  { id := "textlibs-re-backref-matches-literal", pyFile := "Modules/_sre/sre_lib.h", pyFns := []
    statement := "Under IGNORECASE, (x)\\1 matches wherever x followed by x as literals matches."
    source := "twin: backreference and literal", status := .refuted
    prop := ``BackrefMatchesLiteral, thm := some ``backrefMatchesLiteral_refuted
    bug := some "textlibs-re-backref-extra-cases"
    notes := "Duplicate of #156513 (open)." },
  { id := "textlibs-re-bitmap-law", pyFile := "Lib/re/_compiler.py", pyFns := ["_mk_bitmap"]
    statement := "Bit i of the words _mk_bitmap makes, read as SRE(charset) reads CHARSET, is bit i of the charmap."
    source := "the engine reads back what the compiler packs", status := .proven
    prop := ``BitmapLaw, thm := some ``bitmapLaw_proven },
  { id := "textlibs-re-bytes-to-codes-law", pyFile := "Lib/re/_compiler.py", pyFns := ["_bytes_to_codes"]
    statement := "Byte i of the words _bytes_to_codes makes, read as SRE(charset) reads the block map of BIGCHARSET, is byte i."
    source := "the engine reads back what the compiler packs", status := .proven
    prop := ``BytesToCodesLaw, thm := some ``bytesToCodesLaw_proven },
  { id := "textlibs-re-overlap-table-law", pyFile := "Lib/re/_compiler.py", pyFns := ["_generate_overlap_table"]
    statement := "Entry i of the overlap table is the length of the longest proper border of prefix[:i+1], for every prefix."
    source := "the KMP failure function the search relies on", status := .proven
    prop := ``OverlapTableLaw, thm := some ``overlapTableLaw_proven },
  { id := "textlibs-re-simple-width", pyFile := "Lib/re/_compiler.py", pyFns := ["_simple"]
    statement := "A pattern _simple accepts has width exactly 1."
    source := "REPEAT_ONE steps back one character at a time", status := .proven
    prop := ``SimpleWidth, thm := some ``simpleWidth_proven },
  { id := "textlibs-re-search-prefix-law", pyFile := "Modules/_sre/sre_lib.h", pyFns := []
    statement := "The KMP scan of SRE(search) finds what trying each start finds: the same match in the same state, or nothing, for every prefix of two or more characters and every text."
    source := "an optimization preserves the search it replaces", status := .proven
    prop := ``SearchPrefixLaw, thm := some ``searchPrefixLaw_proven
    notes := "Assumes the INFO block's shape (textlibs-re-compiled-prefix-block shows _compile_info writes it) and that SRE(match) never sets must_advance, which it only reads." },
  { id := "textlibs-re-compiled-prefix-block", pyFile := "Lib/re/_compiler.py", pyFns := ["_compile_info"]
    statement := "With a literal prefix of two or more characters, _compile_info writes the prefix and then its overlap table where SRE(search) reads them."
    source := "the engine reads back what the compiler writes", status := .proven
    prop := ``CompiledPrefixBlock, thm := some ``compiledPrefixBlock_proven },
  { id := "textlibs-re-literal-prefix-law", pyFile := "Lib/re/_compiler.py", pyFns := ["_get_literal_prefix", "_get_iscased"]
    statement := "For every parse tree and every flags value, _get_literal_prefix(pattern, flags) returns exactly lpSeq: LITERALs are appended until one is cased under flags (stop, got_all False); a SUBPATTERN whose combined flags have IGNORECASE and LOCALE stops the loop, else its own prefix (under the combined flags) is appended, the first group met with prefix_skip still None sets it to the prefix length before it if capturing, else to that length plus the inner prefix_skip if there is one, and an inner got_all False stops the loop; any other opcode stops the loop; reaching the end gives got_all True."
    source := "Lib/re/_compiler.py:450-479, :442-448", status := .proven
    prop := ``PyLean.TextLibs.Re.LiteralPrefixLaw, thm := some ``PyLean.TextLibs.Re.literalPrefixLaw_proven
    notes := "RePrefixLaw.lean: literalPrefix (ReCompile.lean, the loop with the prefix/prefix_skip accumulators of :452-454, fuel treeSize p + 1 as compileInfoW passes it, or any more) from [] and None equals lpSeq/lpNode, a recursion without accumulators (prefix_skip counted from the start of each subtree, Option.or for the first group that sets it), with _get_iscased spelled out as casedAt. Proven for any prefix/prefix_skip state (lp_gen). No hypotheses beyond the model's fuel bound. literalPrefix_witness pins 15 runs of _compiler._get_literal_prefix on 3.15.2 (decide +kernel). Difftest re.pfx compares the exact triple. Wrong functions rejected on 3.15.2 (mutated copies as for textlibs-re-charset-prefix-law): always ([], None, False) ('ab'), cased LITERAL not checked ('(?i)ab'), inner prefix_skip dropped ('(?i:(1a))'), inner got_all ignored ('(?:(?a:\\w))'), prefix_skip overwritten by a later group ('(a)(b)')." },
  { id := "textlibs-re-literal-prefix-sound", pyFile := "Lib/re/_compiler.py", pyFns := []
    statement := "The declarative semantics matches only where the text starts with the literal prefix, through nested groups and flag changes."
    source := "an optimization preserves the search it replaces", status := .proven
    prop := ``LiteralPrefixSound, thm := some ``literalPrefixSound_proven
    notes := "Excludes IGNORECASE|LOCALE, where _compile_info writes no prefix. Credits no row: an always-empty prefix is sound; textlibs-re-literal-prefix-law pins the result." },
  { id := "textlibs-re-charset-preserved", pyFile := "Lib/re/_compiler.py", pyFns := ["_optimize_charset", "_compile_charset"]
    statement := "SRE(charset) on the compiled set answers what the unoptimized set says, for every set and character, through the literal, range, bitmap and BIGCHARSET forms and the [\\s\\S] shortcuts."
    source := "an optimization preserves the set it replaces", status := .proven
    prop := ``CharsetPreserved, thm := some ``charsetPreserved_proven
    notes := "Without IGNORECASE; textlibs-re-charset-preserved-ignorecase has the other case. NEGATE first is the parser's invariant." },
  { id := "textlibs-re-charset-preserved-ignorecase", pyFile := "Lib/re/_compiler.py", pyFns := []
    statement := "The same under IGNORECASE, with the character lower-cased when the set is cased."
    source := "an optimization preserves the set it replaces", status := .open
    prop := ``CharsetPreservedIgnorecase
    notes := "Difftest agrees (re.sem), and categories in cased sets agree on all code points. Needs the fix-table steps of literalPass and rangeMark proved like the case-free ones." },
  { id := "textlibs-re-findall-is-finditer", pyFile := "Modules/_sre/sre.c"
    pyFns := []
    statement := "findall is finditer with each match read as the whole match, the group, or the tuple of groups, with '' for a group that did not take part. For every pattern."
    source := "twin: findall and finditer", status := .proven
    prop := ``FindallIsFinditer, thm := some ``findallIsFinditer_proven
    notes := "Relative law: it assumes scanLoop succeeds, and scanLoop itself is stated nowhere, so a scanLoop that always fails passes. No row is credited until textlibs-re-sem-agrees-no-self-test settles it." },
  { id := "textlibs-re-split-is-finditer", pyFile := "Modules/_sre/sre.c", pyFns := []
    statement := "split cuts at the spans finditer finds and keeps the groups, including for patterns that match the empty string."
    source := "twin: split and finditer", status := .proven
    prop := ``SplitIsFinditer, thm := some ``splitIsFinditer_proven
    notes := "maxsplit 0; a positive maxsplit stops the same loop early. Relative law: it assumes scanLoop succeeds, and scanLoop itself is stated nowhere, so a scanLoop that always fails passes. No row is credited until textlibs-re-sem-agrees-no-self-test settles it." },
  { id := "textlibs-re-sub-is-finditer", pyFile := "Modules/_sre/sre.c", pyFns := []
    statement := "sub with a string repl rebuilds the subject from what finditer finds, with a literal or an expanded template at each match; a template that fails fails the call."
    source := "twin: sub and finditer", status := .proven
    prop := ``SubIsFinditer, thm := some ``subIsFinditer_proven
    notes := "count 0. textlibs-re-sub-call-is-finditer has the callable path. Relative law: it assumes scanLoop succeeds, and scanLoop itself is stated nowhere, so a scanLoop that always fails passes. No row is credited until textlibs-re-sem-agrees-no-self-test settles it." },
  { id := "textlibs-re-sub-call-is-finditer", pyFile := "Modules/_sre/sre.c", pyFns := []
    statement := "A callable repl is called once per match in order, for any callable: a call that raises ends sub with that exception and no later call runs, and a result of the wrong type surfaces only at the join."
    source := "docs: re.sub with a function", status := .proven
    prop := ``SubCallIsFinditer, thm := some ``subCallIsFinditer_proven
    notes := "Relative law: it assumes scanLoop succeeds, and scanLoop itself is stated nowhere, so a scanLoop that always fails passes. No row is credited until textlibs-re-sem-agrees-no-self-test settles it." },
  { id := "textlibs-re-group-index-range", pyFile := "Modules/_sre/sre.c", pyFns := ["match_getindex"]
    statement := "An integer group index is valid exactly when it is in range, however large; the failure is IndexError."
    source := "docs: Match.group", status := .proven
    prop := ``GroupIndexRange, thm := some ``groupIndexRange_proven },
  { id := "textlibs-re-match-methods-agree", pyFile := "Modules/_sre/sre.c"
    pyFns := ["match_getslice", "match_getslice_by_index", "match_group", "_sre_SRE_Match_start_impl", "_sre_SRE_Match_end_impl", "_sre_SRE_Match_span_impl", "match_regs", "_sre_SRE_Match_groups_impl"]
    statement := "span, start, end, regs, group and groups say the same thing about a group and fail the same way, for every index object."
    source := "twin: the Match methods", status := .proven
    prop := ``MatchMethodsAgree, thm := some ``matchMethodsAgree_proven },
  { id := "textlibs-re-groupdict-agrees", pyFile := "Modules/_sre/sre.c", pyFns := ["_sre_SRE_Match_groupdict_impl"]
    statement := "groupdict()[name] is group(name)."
    source := "docs: Match.groupdict", status := .proven
    prop := ``GroupdictAgrees, thm := some ``groupdictAgrees_proven },
  { id := "textlibs-re-scanner-agrees-compile", pyFile := "Lib/re/__init__.py", pyFns := ["Scanner.__init__", "Scanner.scan"]
    statement := "What a phrase matches under re.compile is a token of re.Scanner."
    source := "twin: Scanner and compile", status := .refuted
    prop := ``ScannerAgreesCompile, thm := some ``scannerAgreesCompile_refuted
    bug := some "textlibs-re-scanner-drops-flags"
    notes := "\\w+ on 'é'. The counterexample runs Scanner.__init__ and the first step of Scanner.scan." },
  { id := "textlibs-csv-sniff-usable", pyFile := "Lib/csv.py", pyFns := ["Sniffer.sniff", "Sniffer._guess_delimiter"]
    statement := "What sniff returns has a delimiter different from its quotechar, so that reader accepts it."
    source := "docs: Sniffer.sniff returns a Dialect subclass", status := .refuted
    prop := ``SniffUsable, thm := some ``sniffUsable_refuted
    bug := some "textlibs-csv-sniffer-unusable-dialect"
    notes := "sniff('\\\"'). Fixed on main by a rewrite of Sniffer." },
  { id := "textlibs-csv-sniff-respects-delimiters", pyFile := "Lib/csv.py"
    pyFns := []
    statement := "sniff(sample, delimiters) returns a delimiter from delimiters, through both guessers and the preferred fallback."
    source := "docs: Sniffer.sniff", status := .proven
    prop := ``SniffRespectsDelimiters, thm := some ``sniffRespectsDelimiters_proven },
  { id := "textlibs-re-combine-flags", pyFile := "Lib/re/_compiler.py", pyFns := ["_combine_flags"]
    statement := "Every bit of _combine_flags: del_flags clears, add_flags sets, and a type flag in add_flags first clears the old type flags."
    source := "docs: re, inline flag groups", status := .proven
    prop := ``CombineFlagsLaw, thm := some ``combineFlagsLaw_proven },
  { id := "textlibs-re-ascii-case", pyFile := "Modules/_sre/sre.c"
    pyFns := ["sre_lower_ascii", "_sre_ascii_iscased_impl", "_sre_ascii_tolower_impl"]
    statement := "A code point is ASCII-cased exactly when a case mapping moves it, and the mappings undo each other."
    source := "twin: iscased and the case mappings", status := .proven
    prop := ``AsciiCaseLaw, thm := some ``asciiCaseLaw_proven },
  { id := "textlibs-re-char-loc-ignore", pyFile := "Modules/_sre/sre.c", pyFns := ["char_loc_ignore"]
    statement := "In the C locale, a letter of either case matches itself and its other case, and nothing else."
    source := "docs: re.LOCALE with IGNORECASE", status := .proven
    prop := ``CharLocIgnoreLaw, thm := some ``charLocIgnoreLaw_proven
    notes := "C locale only. Other locales are out of the model, as the file's header says." },
  { id := "textlibs-re-category-negation", pyFile := "Modules/_sre/sre.c", pyFns := ["sre_category"]
    statement := "Under any flags, a category and its negation answer opposite ways for every character."
    source := "the [\\s\\S] shortcut of _optimize_charset relies on it", status := .proven
    prop := ``CategoryNegation, thm := some ``categoryNegation_proven },
  { id := "textlibs-re-compile-law", pyFile := "Lib/re/__init__.py", pyFns := []
    statement := "_compile: a compiled pattern with flags is ValueError, one without goes through, anything but a string or a pattern is TypeError, and a string compiles under its own kind."
    source := "docs: re.compile", status := .proven
    prop := ``ReCompileLaw, thm := some ``reCompileLaw_proven
    notes := "Retired as coverage of _compile (pyFns empty): it states _compile without its caches, which is not that body; textlibs-re-mod-compile-cache covers the row. An unhashable pattern raises at the cache lookup first, which the model's `other` does not separate." },
  { id := "textlibs-re-escape-round-trip", pyFile := "Lib/re/__init__.py", pyFns := []
    statement := "re.escape(s) parses to the literal characters of s, with or without VERBOSE."
    source := "docs: re.escape", status := .open
    prop := ``EscapeRoundTrip
    notes := "100000 random strings and every code point below U+0300 agree on CPython. Needs parseSub walked over the escape branch of the tokenizer." },
  { id := "textlibs-path-p-splitext", pyFile := "Lib/posixpath.py", pyFns := ["splitext"]
    statement := "root + ext == p, an extension starts with a dot, and it holds no separator."
    source := "docs: os.path.splitext", status := .proven
    prop := ``SplitextLaw, thm := some ``splitextLaw_proven
    notes := "Stated on genericpath._splitext, which both splitext functions call." },
  { id := "textlibs-path-n-splitext", pyFile := "Lib/ntpath.py", pyFns := ["splitext"]
    statement := "ntpath.splitext(p) for a str, a bytes or an object of any type, whose __fspath__ may do anything: the error of os.fspath, else (root, ext) of the kind, str or bytes, of what it gives, with root + ext the whole path: ext is the last component (what follows the last '\\' or '/') from its last '.' on, if something other than a dot comes before that in the component, and empty otherwise, so leading dots do not count. __fspath__ is called once. A str or bytes is taken to behave as its text: instances of subclasses that override something the body uses (rfind, slicing) are outside the statement."
    source := "Lib/ntpath.py:245-250, Lib/genericpath.py:167-188; docs: os.path.splitext", status := .proven
    prop := ``Path.NtSplitextAny, thm := some ``Path.ntSplitextAny_proven
    notes := "PathNtExt.lean splitextNJ. Path.splitextNt_unique: only this function satisfies the statement. Refuted there: always (p, ''), posixpath.splitext, '/' as no separator, the first dot, leading dots counted, an exception of __fspath__ turned into TypeError. Difftest textlibs_pathobj_diff.py." },
  { id := "textlibs-path-p-split", pyFile := "Lib/posixpath.py", pyFns := ["split"]
    statement := "The tail of split has no slash, and the path is the head, some slashes, and the tail."
    source := "docs: os.path.split", status := .proven
    prop := ``PosixSplitLaw, thm := some ``posixSplitLaw_proven },
  { id := "textlibs-path-p-join", pyFile := "Lib/posixpath.py", pyFns := ["join"]
    statement := "join of two values of a kind: an absolute second part replaces the first, and otherwise one slash goes between them unless the first ends in one."
    source := "docs: os.path.join", status := .proven
    prop := ``JoinLaw, thm := some ``joinLaw_proven },
  { id := "textlibs-path-p-join-mix", pyFile := "Lib/posixpath.py", pyFns := ["join"]
    statement := "Mixing str and bytes through an os.PathLike gives the same error as without one."
    source := "twin: join with and without PathLike", status := .refuted
    prop := ``JoinMixMessage, thm := some ``joinMixMessage_refuted
    bug := some "textlibs-path-join-pathlike-error" },
  { id := "textlibs-path-p-join-fspath-error", pyFile := "Lib/posixpath.py", pyFns := ["join"]
    statement := "An exception from __fspath__ reaches the caller of join."
    source := "invariant: exceptions are not rewritten", status := .refuted
    prop := ``JoinKeepsFspathError, thm := some ``joinKeepsFspathError_refuted
    bug := some "textlibs-path-join-pathlike-error" },
  { id := "textlibs-path-p-join-other-errors", pyFile := "Lib/posixpath.py", pyFns := ["join"]
    statement := "Exceptions from __fspath__ other than TypeError and AttributeError reach the caller, and later arguments are not read."
    source := "Lib/posixpath.py:85", status := .proven
    prop := ``JoinPassesOtherErrors, thm := some ``joinPassesOtherErrors_proven },
  { id := "textlibs-path-p-normpath-twin", pyFile := "Lib/posixpath.py", pyFns := []
    statement := "C _Py_normpath_and_size and the Python fallback of posixpath.normpath agree on every path."
    source := "twin: C and Python", status := .open
    prop := ``PosixNormpathTwin
    notes := "Both are modelled and agree with CPython on every difftest case. Needs an invariant relating the C output buffer to the fallback's component list." },
  { id := "textlibs-path-p-normpath-idempotent", pyFile := "Lib/posixpath.py", pyFns := []
    statement := "posixpath.normpath is idempotent."
    source := "invariant", status := .open
    prop := ``PosixNormpathIdempotent
    notes := "Needs splitOn and intercalate shown inverse on the normal form." },
  { id := "textlibs-path-n-splitroot", pyFile := "Lib/ntpath.py", pyFns := []
    statement := "The three parts of splitroot are the path, the root is at most one separator, and a drive letter, a lone separator and neither are told apart."
    source := "docs: os.path.splitroot", status := .proven
    prop := ``NtSplitrootLaw, thm := some ``ntSplitrootLaw_proven },
  { id := "textlibs-path-n-splitdrive", pyFile := "Lib/ntpath.py", pyFns := ["splitdrive"]
    statement := "ntpath.splitdrive(p) for a str, a bytes or an object of any type, whose __fspath__ may do anything: the error of os.fspath, else (drive, rest) of the kind, str or bytes, of what it gives, with drive + rest the whole path. '\\' stands for either slash: for a path that begins with two of them the drive goes up to, and not including, the second slash after them (\\\\server\\share, \\\\.\\device) or after the prefix \\\\?\\UNC\\ in any case, and is the whole path when there is no such slash; for one that begins with one slash it is empty; for a character that is no slash and a colon it is these two; otherwise it is empty. __fspath__ is called once. A str or bytes is taken to behave as its text: instances of subclasses that override something the body uses (replace, slicing, ==, upper, find, +) are outside the statement."
    source := "Lib/ntpath.py:146-168, :174-216; docs: os.path.splitdrive", status := .proven
    prop := ``Path.NtSplitdriveAny, thm := some ``Path.ntSplitdriveAny_proven
    notes := "PathNtExt.lean splitdriveJ, with splitrootN of PathModel.lean; splitroot is the pure-Python one (Lib/ntpath.py:174-216), used where there is no nt module. Path.splitdrive_unique: only this function satisfies the statement. Refuted there: no drive ever, no UNC drives, \\\\?\\UNC\\ unknown, the root lost, the root in the drive, str parts for bytes, an exception of __fspath__ turned into TypeError, __fspath__ called twice. Difftest textlibs_pathobj_diff.py." },
  { id := "textlibs-path-n-join", pyFile := "Lib/ntpath.py", pyFns := ["join"]
    statement := "ntpath.join(path, *paths), for every argument list of str, bytes and objects of any type. os.fspath reads path and then each of paths in order, once, up to the first that fails, and none after it; an error of os.fspath(path) is the result. Each part is split into drive, root and tail (as in textlibs-path-n-splitdrive) and merged from the left: with a root it replaces root and path, and the drive if it has one or there was none; with a drive that is not the current one up to case (str.lower) and no root it replaces everything; otherwise its tail follows the path, after a '\\' unless the path is empty or ends in a slash, and its drive, in its case, is the one kept. The result is drive, root and path, with a '\\' between a drive that ends in no colon or slash and a path without a root. Parts of one kind give a path of that kind and no error. Parts of both kinds are not always refused: the TypeError comes only from an operation on both, exactly as stated. After a TypeError, AttributeError or BytesWarning the arguments as they were given (the first after os.fspath) are looked at in order, those never read too: isinstance(s, str), then, if that is false, isinstance(s, bytes), then the class name, each of which a __class__ property can answer or make raise. The first that is neither gives TypeError(\"join() argument must be str, bytes, or os.PathLike object, not 'T'\"), T being that name, for an os.PathLike too; if there are both str and bytes, TypeError(\"Can't mix strings and bytes in path components\"); if all are of one kind (as with Mock(spec=str)), the first exception is raised after all. Any other exception of a part is passed on. A str or bytes is taken to behave as its text: instances of subclasses that override something the body uses (those of splitdrive, __bool__, [-1], !=, lower, +, __class__) are outside the statement. The interpreter runs without -b."
    source := "Lib/ntpath.py:99-140, :174-216, Lib/genericpath.py:190-201; docs: os.path.join", status := .proven
    prop := ``Path.NtJoinAny, thm := some ``Path.ntJoinAny_proven
    notes := "PathNtJoin.lean joinNJ; splitroot is the pure-Python one (Lib/ntpath.py:174-216), used where there is no nt module. str.lower is unicodeLower. Path.joinNt_unique: only this function satisfies the statement. Refuted there: the last part as the result, two parts joined, posixpath.join, no '\\' after a UNC drive, one after a drive letter, the first drive kept in its case, every mix refused, every exception leading to the check, isinstance taken for the type. joinN (PathModel.lean) stays the stateless model of the callers. Difftest textlibs_pathobj_diff.py." },
  { id := "textlibs-path-n-join-refuses-mix", pyFile := "Lib/ntpath.py", pyFns := ["join"]
    statement := "ntpath.join of a str and a bytes raises an exception."
    source := "Doc/library/os.path.rst:31-33 (\"All of these functions accept either only bytes or only string objects as their parameters\"); posixpath.join", status := .refuted
    prop := ``Path.NtJoinRefusesMix, thm := some ``Path.ntJoinRefusesMix_refuted
    bug := some "textlibs-path-ntpath-join-mixed-kinds"
    notes := "join('a', b'/b') is b'/b': an absolute part, or one with another drive, replaces what is before it, with no operation on both kinds. PathNtJoin.lean." },
  { id := "textlibs-path-n-join-absolute", pyFile := "Lib/ntpath.py", pyFns := ["join"]
    statement := "ntpath.join with a second part that has a drive and a root gives that part, whatever came first."
    source := "docs: os.path.join", status := .proven
    prop := ``NtJoinAbsolute, thm := some ``ntJoinAbsolute_proven },
  { id := "textlibs-path-n-normpath-relative", pyFile := "Lib/ntpath.py", pyFns := []
    statement := "ntpath.normpath keeps a path with no drive and no root that way."
    source := "docs: os.path.normpath", status := .refuted
    prop := ``NtNormpathKeepsRelative, thm := some ``ntNormpathKeepsRelative_refuted
    bug := some "textlibs-path-ntpath-normpath-drive"
    notes := "Duplicate of #100162 (open). normpath is in a try/except row the fallback sits in; no row credited." },
  { id := "textlibs-csv-round-trip", pyFile := "Modules/_csv.c"
    pyFns := ["join_reset", "join_append_data", "join_append", "join_append_lineterminator", "csv_writerow_lock_held",
      "csv_writerow", "parse_add_char", "parse_process_char"]
    statement := "For every accepted dialect with QUOTE_MINIMAL or QUOTE_ALL, reading back the text writerow wrote gives the row."
    source := "the module's purpose: reader reads what writer wrote", status := .refuted
    prop := ``CsvRoundTrip, thm := some ``csvRoundTrip_refuted
    bug := some "textlibs-csv-skipinitialspace-round-trip"
    notes := "skipinitialspace=True, field ' a'. The counterexample runs the plain-character path of join_append_data and the START_FIELD, IN_FIELD and EAT_CRNL states of parse_process_char." },
  { id := "textlibs-csv-round-trip-no-skip", pyFile := "Modules/_csv.c"
    pyFns := ["join_append_data", "join_append", "join_append_lineterminator", "csv_writerow_lock_held", "csv_writerow",
      "parse_save_field", "parse_add_char", "parse_process_char", "parse_reset", "Reader_iternext_lock_held",
      "Reader_iternext"]
    statement := "With skipinitialspace off, QUOTE_MINIMAL or QUOTE_ALL, a newline line terminator and fields within the limit, reading back what writerow wrote gives the row."
    source := "the module's purpose: reader reads what writer wrote; docs: the reader recognises only \\r and \\n", status := .proven
    prop := ``CsvRoundTripNoSkip, thm := some ``csvRoundTripNoSkip_proven
    notes := "Runs through the unquoted, escaped and quoted states of the reader and the escape and doublequote logic of the writer. Each excluded case is on record: textlibs-csv-round-trip for skipinitialspace, textlibs-csv-num-fields for 2^31 fields." },
  { id := "textlibs-csv-round-trip-any-terminator", pyFile := "Modules/_csv.c"
    pyFns := ["parse_process_char", "join_append_lineterminator"]
    statement := "The round trip holds for any line terminator."
    source := "the assumption of textlibs-csv-round-trip-no-skip", status := .refuted
    prop := ``CsvRoundTripAnyTerminator, thm := some ``csvRoundTripAnyTerminator_refuted
    bug := some "textlibs-csv-round-trip-documented-limits"
    notes := "lineterminator='x': the reader takes the terminator as field text. Documented, so this records the assumption and is not for filing." },
  { id := "textlibs-csv-round-trip-over-limit", pyFile := "Modules/_csv.c", pyFns := ["parse_add_char"]
    statement := "The round trip holds for fields over the field size limit."
    source := "the assumption of textlibs-csv-round-trip-no-skip", status := .refuted
    prop := ``CsvRoundTripOverLimit, thm := some ``csvRoundTripOverLimit_refuted
    bug := some "textlibs-csv-round-trip-documented-limits"
    notes := "The writer has no limit and the reader raises csv.Error. Documented, so this records the assumption and is not for filing." },
  { id := "textlibs-csv-round-trip-any-quoting", pyFile := "Modules/_csv.c", pyFns := []
    statement := "The round trip holds for every quoting style."
    source := "the assumption of textlibs-csv-round-trip-no-skip", status := .open
    prop := ``CsvRoundTripAnyQuoting
    notes := "Held for all six styles in 300000 random dialects and rows on CPython. The proof covers QUOTE_MINIMAL and QUOTE_ALL; the others need the float and None paths of parse_save_field shown not to fire on what the writer quotes." },
  { id := "textlibs-csv-round-trip-not-code-points", pyFile := "Modules/_csv.c", pyFns := []
    statement := "The round trip holds for values that are not code points."
    source := "the assumption of textlibs-csv-round-trip-no-skip", status := .open
    prop := ``CsvRoundTripNotCodePoints
    notes := "False in the model at the EOL and NOT_SET sentinels, which no str can hold: the assumption is the type invariant of str. There is no Python reproducer, so it is recorded here rather than refuted." },
  { id := "textlibs-csv-writerow-resets", pyFile := "Modules/_csv.c", pyFns := ["join_reset"]
    statement := "Whatever a failed row left in the record buffer, the next writerow starts clean."
    source := "Modules/_csv.c:1346", status := .proven
    prop := ``WriterowResets, thm := some ``writerowResets_proven },
  { id := "textlibs-csv-set-char", pyFile := "Modules/_csv.c", pyFns := ["_set_char"]
    statement := "_set_char accepts exactly a missing argument, as the default, or a str or str subclass of length one."
    source := "the checks' messages", status := .proven
    prop := ``SetCharLaw, thm := some ``setCharLaw_proven },
  { id := "textlibs-csv-set-char-or-none", pyFile := "Modules/_csv.c", pyFns := ["_set_char_or_none"]
    statement := "_set_char_or_none accepts exactly what _set_char does, and None as NOT_SET."
    source := "the checks' messages", status := .proven
    prop := ``SetCharOrNoneLaw, thm := some ``setCharOrNoneLaw_proven },
  { id := "textlibs-csv-set-str", pyFile := "Modules/_csv.c", pyFns := ["_set_str"]
    statement := "_set_str accepts exactly a missing argument, as the default, or a str or str subclass."
    source := "the checks' messages", status := .proven
    prop := ``SetStrLaw, thm := some ``setStrLaw_proven },
  { id := "textlibs-csv-set-int", pyFile := "Modules/_csv.c", pyFns := ["_set_int"]
    statement := "_set_int accepts exactly a missing argument, as the default, or an exact int that fits a C int; a bool is refused, and an int out of range is OverflowError."
    source := "the checks' messages", status := .proven
    prop := ``SetIntLaw, thm := some ``setIntLaw_proven },
  { id := "textlibs-csv-dialect-valid", pyFile := "Modules/_csv.c"
    pyFns := ["dialect_check_quoting", "dialect_check_char", "dialect_check_chars"]
    statement := "Every accepted dialect has a known quoting style, a quote character unless quoting is off, no newline or line terminator character as a special character, no space as escape or quote character under skipinitialspace, and pairwise different special characters."
    source := "docs: dialect parameters; the checks' messages", status := .proven
    prop := ``DialectValid, thm := some ``dialectValid_proven },
  { id := "textlibs-csv-dialect-stores", pyFile := "Modules/_csv.c", pyFns := ["_set_bool"]
    statement := "An accepted dialect stores each converted argument, or the default for a missing one; boolean attributes are the argument's truth value."
    source := "docs: dialect parameters", status := .proven
    prop := ``DialectStores, thm := some ``dialectStores_proven },
  { id := "textlibs-csv-dialect-bool-raises", pyFile := "Modules/_csv.c", pyFns := ["_set_bool"]
    statement := "A raising __bool__ on a boolean parameter raises out of the dialect, in conversion order."
    source := "Modules/_csv.c:223-225", status := .proven
    prop := ``DialectBoolRaises, thm := some ``dialectBoolRaises_proven },
  { id := "textlibs-csv-dialect-rebuild", pyFile := "Modules/_csv.c"
    pyFns := ["get_char_or_None", "Dialect_get_lineterminator", "Dialect_get_delimiter", "Dialect_get_escapechar",
      "Dialect_get_quotechar", "Dialect_get_quoting"]
    statement := "Rebuilding a dialect from the attributes its getters return gives the same settings."
    source := "docs: Dialect attributes; DIALECT_GETATTR", status := .proven
    prop := ``DialectRebuild, thm := some ``dialectRebuild_proven },
  { id := "textlibs-csv-dialect-reuse", pyFile := "Modules/_csv.c", pyFns := ["dialect_new", "_call_dialect"]
    statement := "A Dialect passed with no overrides, by value or by registered name, is the same object back; any other object gives a new dialect."
    source := "comment at Modules/_csv.c:475", status := .proven
    prop := ``DialectReuse, thm := some ``dialectReuse_proven
    notes := "Identity is a constructor of DRes, not equality of contents." },
  { id := "textlibs-csv-getattr-cleared", pyFile := "Modules/_csv.c", pyFns := ["dialect_new"]
    statement := "An AttributeError from a dialect attribute is cleared, so an object without the attributes gives the default dialect; any other exception comes out of dialect_new."
    source := "DIALECT_GETATTR, Modules/_csv.c", status := .proven
    prop := ``GetattrCleared, thm := some ``getattrCleared_proven },
  { id := "textlibs-csv-dialect-keywords", pyFile := "Modules/_csv.c", pyFns := ["dialect_new"]
    statement := "A keyword beats the attribute, and with one present an object is not reused, even a Dialect: the new one is built from the keywords and the old object's attributes."
    source := "DIALECT_GETATTR and the reuse test, Modules/_csv.c", status := .proven
    prop := ``DialectKeywords, thm := some ``dialectKeywords_proven },
  { id := "textlibs-csv-dialect-arg-errors", pyFile := "Modules/_csv.c", pyFns := ["dialect_new"]
    statement := "PyArg_ParseTupleAndKeywords fails first, for too many arguments and for a keyword that names no parameter."
    source := "Modules/_csv.c:449-460", status := .proven
    prop := ``DialectArgErrors, thm := some ``dialectArgErrors_proven },
  { id := "textlibs-csv-dialect-unknown-name", pyFile := "Modules/_csv.c", pyFns := ["dialect_new", "get_dialect_from_registry"]
    statement := "A name that is not registered is csv.Error, whatever keywords come with it."
    source := "docs: csv.Error", status := .proven
    prop := ``DialectUnknownName, thm := some ``dialectUnknownName_proven },
  { id := "textlibs-csv-dialect-new-valid", pyFile := "Modules/_csv.c", pyFns := ["dialect_new"]
    statement := "What dialect_new builds, by any route, came through dialectBuild for some options, so textlibs-csv-dialect-valid applies to it, and its lineterminator object is the one of those options. Which options these are is textlibs-csv-dialect-new-any."
    source := "Modules/_csv.c:527-560", status := .proven
    prop := ``DialectNewValid, thm := some ``dialectNewValid_proven },
  { id := "textlibs-csv-subclass-attrs", pyFile := "Modules/_csv.c", pyFns := ["dialect_new"]
    statement := "An attribute of a Dialect subclass shadows the C field for DIALECT_GETATTR; one that raises AttributeError is cleared."
    source := "DIALECT_GETATTR, Modules/_csv.c", status := .proven
    prop := ``SubclassAttrs, thm := some ``subclassAttrs_proven },
  { id := "textlibs-csv-lineterminator-stored", pyFile := "Modules/_csv.c", pyFns := ["Dialect_get_lineterminator"]
    statement := "The getter returns the object in the slot, which is the argument itself, so a str subclass stays one; an empty slot gives NULL."
    source := "Modules/_csv.c:182-187", status := .proven
    prop := ``LineterminatorStored, thm := some ``lineterminatorStored_proven
    notes := "Identity is the constructor LtRes.stored, not equality of contents." },
  { id := "textlibs-csv-lineterminator-not-null", pyFile := "Modules/_csv.c", pyFns := ["Dialect_get_lineterminator"]
    statement := "The lineterminator getter never returns NULL with no exception set."
    source := "invariant: the C API result rule", status := .refuted
    prop := ``LineterminatorNotNull, thm := some ``lineterminatorNotNull_refuted
    bug := some "textlibs-csv-lineterminator-null"
    notes := "A half-built instance, reached from a subclass __del__ when dialect_new fails." },
  { id := "textlibs-csv-call-dialect", pyFile := "Modules/_csv.c", pyFns := ["_call_dialect"]
    statement := "type_call runs tp_init on what dialect_new returned: a reused subclass instance runs its own __init__, which can raise; keywords make a new instance, which skips it; no instance and no keywords give the default."
    source := "Objects/typeobject.c:2522-2524", status := .proven
    prop := ``CallDialectLaw, thm := some ``callDialectLaw_proven
    notes := "The first clause is the behaviour of bugs/textlibs-csv-dialect-subclass-reinit.yaml, stated rather than refuted." },
  { id := "textlibs-csv-reuse-never-fails", pyFile := "Modules/_csv.c", pyFns := ["_call_dialect"]
    statement := "_call_dialect on a reusable instance hands it back and cannot fail."
    source := "the \"Can we reuse this instance?\" branch of dialect_new", status := .refuted
    prop := ``ReuseNeverFails, thm := some ``reuseNeverFails_refuted
    bug := some "textlibs-csv-dialect-subclass-reinit" },
  { id := "textlibs-csv-no-pickle", pyFile := "Modules/_csv.c", pyFns := ["Dialect_reduce"]
    statement := "Dialect_reduce, which is __reduce__ and __reduce_ex__, always raises TypeError(\"cannot pickle '...' instances\") with the name of the instance's own class: the part of tp_name after its last dot, cut to the longest prefix of whole characters with at most 100 bytes of UTF-8. A class that defines the method itself gives what that method gives."
    source := "Modules/_csv.c:583-587; Objects/typeobject.c:1543-1554; Objects/unicodeobject.c:2623-2661 (%.100s)", status := .proven
    prop := ``DialectNoPickle, thm := some ``dialectNoPickle_proven
    notes := "The arguments are ignored. reduceIs_unique: no other function satisfies it. Wrong functions refuted: the whole name whatever its length, the module kept, 100 characters instead of 100 bytes." },
  { id := "textlibs-csv-register-sees-callbacks", pyFile := "Modules/_csv.c", pyFns := ["csv_register_dialect"]
    statement := "PyDict_SetItem at :1635 works on the registry as callbacks left it, not as it was at :1632, for any callbacks; a failed _call_dialect keeps their effects and adds nothing."
    source := "Modules/_csv.c:1632-1635", status := .proven
    prop := ``RegisterSeesCallbacks, thm := some ``registerSeesCallbacks_proven },
  { id := "textlibs-csv-subclass-key", pyFile := "Modules/_csv.c", pyFns := ["csv_register_dialect", "_csv_list_dialects_impl"]
    statement := "A str subclass stays the key with its own __hash__ and __eq__: list_dialects returns the object, and a key that compares unequal is listed and not found by its text."
    source := "PyDict_SetItem", status := .proven
    prop := ``SubclassKeyKept, thm := some ``subclassKeyKept_proven },
  { id := "textlibs-csv-list-dialects", pyFile := "Modules/_csv.c", pyFns := ["_csv_list_dialects_impl"]
    statement := "list_dialects is the keys in dict order: a new name comes last, a name set again keeps its place, and a removed name is gone."
    source := "docs: list_dialects", status := .proven
    prop := ``ListDialectsLaw, thm := some ``listDialectsLaw_proven },
  { id := "textlibs-csv-reader-resets", pyFile := "Modules/_csv.c", pyFns := ["parse_reset"]
    statement := "parse_reset clears fields, the NULL of the re-entrancy crash, the state, the field and unquoted_field, so the next __next__ cannot depend on what the last one left."
    source := "Modules/_csv.c:913-922", status := .proven
    prop := ``ReaderResets, thm := some ``readerResets_proven },
  { id := "textlibs-csv-registry", pyFile := "Modules/_csv.c", pyFns := ["csv_register_dialect"]
    statement := "A registered dialect can be read back by name, and it is the object _call_dialect made."
    source := "docs: register_dialect, get_dialect", status := .proven
    prop := ``RegistryLaw, thm := some ``registryLaw_proven },
  { id := "textlibs-csv-register-checks", pyFile := "Modules/_csv.c", pyFns := ["csv_register_dialect"]
    statement := "register_dialect refuses a non-string name before looking at the dialect, and a failing __hash__ leaves the dialect unregistered."
    source := "Modules/_csv.c:1627-1638", status := .proven
    prop := ``RegisterNameChecks, thm := some ``registerNameChecks_proven },
  { id := "textlibs-csv-get-dialect", pyFile := "Modules/_csv.c"
    pyFns := ["get_dialect_from_registry", "_csv_get_dialect_impl"]
    statement := "get_dialect for every name object: failures of __hash__ and __eq__, no match, and an equal key."
    source := "docs: get_dialect; Modules/_csv.c:166-168", status := .proven
    prop := ``GetDialectLaw, thm := some ``getDialectLaw_proven },
  { id := "textlibs-csv-unregister", pyFile := "Modules/_csv.c", pyFns := ["_csv_unregister_dialect_impl", "_csv_list_dialects_impl"]
    statement := "unregister_dialect does not hash on an empty registry; otherwise a raising __hash__ raises, an unknown name is csv.Error, and a removed name leaves list_dialects."
    source := "docs: unregister_dialect", status := .proven
    prop := ``UnregisterLaw, thm := some ``unregisterLaw_proven },
  { id := "textlibs-csv-field-limit", pyFile := "Modules/_csv.c", pyFns := ["_csv_field_size_limit_impl"]
    statement := "field_size_limit for every argument: the old limit for no argument or an int that fits, OverflowError for one that does not, TypeError for anything else, bool included."
    source := "docs: field_size_limit", status := .proven
    prop := ``FieldLimit, thm := some ``fieldLimit_proven },
  { id := "textlibs-csv-add-char-limit", pyFile := "Modules/_csv.c", pyFns := ["parse_add_char"]
    statement := "parse_add_char raises exactly at the field limit, and otherwise appends one character."
    source := "docs: field_size_limit", status := .proven
    prop := ``AddCharLimit, thm := some ``addCharLimit_proven },
  { id := "textlibs-csv-save-field", pyFile := "Modules/_csv.c", pyFns := ["parse_save_field"]
    statement := "What parse_save_field stores, for every quoting, field and reader. An unquoted empty field is None with QUOTE_NOTNULL or QUOTE_STRINGS. An unquoted field that is not empty is float(field) with QUOTE_NONNUMERIC or QUOTE_STRINGS; when that raises, the exception is the outcome and the reader, its field buffer included, is as before. Every other field is the str it is: any quoted field, any field with QUOTE_MINIMAL, QUOTE_ALL and QUOTE_NONE, '' with QUOTE_NONNUMERIC and a field that is not empty with QUOTE_NOTNULL. After a store the field buffer is empty."
    source := "Modules/_csv.c:658-694; docs: QUOTE_NONNUMERIC, QUOTE_NOTNULL, QUOTE_STRINGS", status := .proven
    prop := ``SaveFieldLaw, thm := some ``saveFieldLaw_proven
    notes := "float() is PyFloat_FromString. A reader without a field list (self->fields is NULL, :688) is in the statement as the crash that textlibs-csv-reader-no-crash refutes. The statement leaves one function (saveField_unique). Limit: MemoryError. Wrong functions refuted: None for an empty field with QUOTE_NONNUMERIC, float() with QUOTE_NOTNULL, a field that is no number stored as a str, the buffer emptied before the conversion." },
  { id := "textlibs-csv-eat-crnl", pyFile := "Modules/_csv.c", pyFns := ["parse_process_char"]
    statement := "After a newline ends a record, a further newline is ignored, the end of the line finishes the record, and any other character raises csv.Error."
    source := "the error message at Modules/_csv.c:901-903", status := .proven
    prop := ``EatCrnl, thm := some ``eatCrnl_proven },
  { id := "textlibs-csv-iter-raises", pyFile := "Modules/_csv.c"
    pyFns := ["Reader_iternext_lock_held", "Reader_iternext", "parse_reset"]
    statement := "An exception from the input iterator passes through, and the next __next__ starts a fresh record from the next line."
    source := "Modules/_csv.c:942-957", status := .proven
    prop := ``IterRaisePasses, thm := some ``iterRaisePasses_proven },
  { id := "textlibs-csv-eof", pyFile := "Modules/_csv.c", pyFns := ["Reader_iternext_lock_held"]
    statement := "End of input: StopIteration with nothing open, csv.Error in strict mode with a field or quote open, and the open field as a row otherwise."
    source := "docs: strict", status := .proven
    prop := ``EofLaw, thm := some ``eofLaw_proven },
  { id := "textlibs-csv-not-str-line", pyFile := "Modules/_csv.c", pyFns := ["Reader_iternext_lock_held"]
    statement := "An item that is not a string raises csv.Error naming its type, without counting a line. The name is cut after the last whole character within 200 bytes of UTF-8."
    source := "the error message at Modules/_csv.c:959-963", status := .proven
    prop := ``NotStrLine, thm := some ``notStrLine_proven },
  { id := "textlibs-csv-parse-failure", pyFile := "Modules/_csv.c", pyFns := ["Reader_iternext_lock_held"]
    statement := "A parse failure raises and keeps the state C left, with the line counted."
    source := "Modules/_csv.c:974-984", status := .proven
    prop := ``ParseFailureKeeps, thm := some ``parseFailureKeeps_proven },
  { id := "textlibs-csv-already-advanced", pyFile := "Modules/_csv.c", pyFns := ["Reader_iternext_lock_held"]
    statement := "If the input iterator advances the reader through a whole row and then returns a line, the outer call raises csv.Error."
    source := "the guard at Modules/_csv.c:968-973", status := .proven
    prop := ``AlreadyAdvanced, thm := some ``alreadyAdvanced_proven },
  { id := "textlibs-csv-reader-no-crash", pyFile := "Modules/_csv.c"
    pyFns := ["Reader_iternext_lock_held", "Reader_iternext", "parse_reset", "parse_save_field"]
    statement := "No input iterator crashes the reader."
    source := "undisputed: Python code must not crash the interpreter", status := .refuted
    prop := ``ReaderNoCrash, thm := some ``readerNoCrash_refuted
    bug := some "textlibs-csv-reader-reentrant-null-fields"
    notes := "The iterator re-enters the reader, which ends the input with a quoted field open, and then ends the outer call too. Duplicate of python/cpython#157379." },
  { id := "textlibs-csv-crash-needs-quote", pyFile := "Modules/_csv.c", pyFns := ["Reader_iternext_lock_held"]
    statement := "With fields NULL, the end of input is safe unless a quoted field is open."
    source := "narrowing of textlibs-csv-reader-no-crash", status := .proven
    prop := ``CrashNeedsOpenQuote, thm := some ``crashNeedsOpenQuote_proven },
  { id := "textlibs-csv-limit-live", pyFile := "Modules/_csv.c", pyFns := ["_csv_field_size_limit_impl", "parse_add_char"]
    statement := "field_size_limit called from the input iterator applies to the line it returns."
    source := "Modules/_csv.c:716", status := .proven
    prop := ``LimitIsLive, thm := some ``limitIsLive_proven },
  { id := "textlibs-csv-writer-iter-fails", pyFile := "Modules/_csv.c", pyFns := ["csv_writerow_lock_held", "csv_writerow", "csv_writerows"]
    statement := "writerow turns a TypeError from iter() into csv.Error and passes other exceptions; writerows passes all of them; the writer is untouched. The csv.Error names the type, cut after the last whole character within 200 bytes of UTF-8."
    source := "Modules/_csv.c:1334-1342, 1459-1462", status := .proven
    prop := ``WriterIterFails, thm := some ``writerIterFails_proven },
  { id := "textlibs-csv-write-result", pyFile := "Modules/_csv.c", pyFns := ["csv_writerow_lock_held", "csv_writerow", "join_append_lineterminator"]
    statement := "write is called once with the record and its terminator, and writerow returns what it returned or raises what it raised."
    source := "docs: writerow returns the return value of the call to write", status := .proven
    prop := ``WriteResult, thm := some ``writeResult_proven },
  { id := "textlibs-csv-field-raises", pyFile := "Modules/_csv.c", pyFns := ["csv_writerow_lock_held"]
    statement := "A row iterator that raises ends writerow with that exception, with no call to write."
    source := "Modules/_csv.c:1395-1397", status := .proven
    prop := ``FieldRaises, thm := some ``fieldRaises_proven },
  { id := "textlibs-csv-str-raises", pyFile := "Modules/_csv.c", pyFns := ["csv_writerow_lock_held"]
    statement := "A field whose str() raises ends writerow with that exception."
    source := "Modules/_csv.c:1381-1386", status := .proven
    prop := ``StrRaises, thm := some ``strRaises_proven },
  { id := "textlibs-csv-writerows-stop", pyFile := "Modules/_csv.c", pyFns := ["csv_writerows"]
    statement := "writerows stops at the first row that fails, with that exception."
    source := "Modules/_csv.c:1464-1469", status := .proven
    prop := ``WritesStopAtFailure, thm := some ``writesStopAtFailure_proven },
  { id := "textlibs-csv-writerows-result", pyFile := "Modules/_csv.c", pyFns := ["csv_writerows"]
    statement := "writerows returns None, whatever write returned."
    source := "Modules/_csv.c:1476", status := .proven
    prop := ``WriterowsResult, thm := some ``writerowsResult_proven },
  { id := "textlibs-csv-num-fields", pyFile := "Modules/_csv.c", pyFns := ["join_append"]
    statement := "Once a field has been appended, the field count stays positive, so every later field gets its delimiter."
    source := "undisputed: a row's fields are separated by delimiters", status := .refuted
    prop := ``NumFieldsPositive, thm := some ``numFieldsPositive_refuted
    bug := some "textlibs-csv-num-fields-int-overflow"
    notes := "num_fields is a C int. At INT_MAX the next field wraps it, and no delimiter is written for the next 2^31 fields." },
  { id := "textlibs-csv-join-delimiter", pyFile := "Modules/_csv.c", pyFns := ["join_append"]
    statement := "Below INT_MAX the field count is exact, and a field after the first starts with one delimiter."
    source := "narrowing of textlibs-csv-num-fields", status := .proven
    prop := ``JoinDelimiter, thm := some ``joinDelimiter_proven },
  { id := "textlibs-csv-reader-order", pyFile := "Modules/_csv.c", pyFns := ["csv_reader", "_call_dialect"]
    statement := "csv.reader fails in order: iter() of the input, then the dialect; a new reader starts on the input's iterator."
    source := "docs: csv.reader", status := .proven
    prop := ``CsvReaderOrder, thm := some ``csvReaderOrder_proven },
  { id := "textlibs-csv-writer-order", pyFile := "Modules/_csv.c", pyFns := ["csv_writer"]
    statement := "csv.writer needs a callable write attribute; AttributeError and a non-callable are the same TypeError, other exceptions pass through, and both come before the dialect."
    source := "docs: csv.writer", status := .proven
    prop := ``CsvWriterOrder, thm := some ``csvWriterOrder_proven },
  { id := "textlibs-csv-dialect-validate", pyFile := "Lib/csv.py", pyFns := ["Dialect._validate"]
    statement := "csv.Dialect accepts what _csv.Dialect accepts, reporting TypeError as csv.Error and passing other exceptions."
    source := "Lib/csv.py:109-114", status := .proven
    prop := ``DialectValidate, thm := some ``dialectValidate_proven },
  { id := "textlibs-csv-dictwriter-order", pyFile := "Lib/csv.py", pyFns := []
    statement := "DictWriter yields the fields in fieldnames order, with restval for missing keys."
    source := "docs: DictWriter", status := .proven
    prop := ``DictToListOrder, thm := some ``dictToListOrder_proven },
  { id := "textlibs-csv-dictwriter-extra", pyFile := "Lib/csv.py", pyFns := []
    statement := "With extrasaction='raise', a key outside fieldnames raises ValueError and nothing reaches the writer."
    source := "docs: DictWriter", status := .proven
    prop := ``DictExtraRaises, thm := some ``dictExtraRaises_proven },
  { id := "textlibs-csv-dictwriter-row", pyFile := "Lib/csv.py", pyFns := []
    statement := "A dict that passes the check is written as the row of its values."
    source := "docs: DictWriter", status := .proven
    prop := ``DictWriterowIsRow, thm := some ``dictWriterowIsRow_proven },
  { id := "textlibs-csv-dictwriter-writerows", pyFile := "Lib/csv.py", pyFns := []
    statement := "DictWriter.writerows raises at the first dict with an extra key, in its place: the dicts before it are written and later ones are not looked at."
    source := "Lib/csv.py:225-226: map is lazy", status := .proven
    prop := ``MapStepsStop, thm := some ``mapStepsStop_proven },
  { id := "textlibs-csv-writeheader", pyFile := "Lib/csv.py", pyFns := []
    statement := "writeheader writes the field names as one row, repeated names included."
    source := "docs: writeheader", status := .proven
    prop := ``WriteheaderLaw, thm := some ``writeheaderLaw_proven },
  { id := "textlibs-csv-extrasaction", pyFile := "Lib/csv.py", pyFns := []
    statement := "extrasaction is case-insensitive, and only raise and ignore are accepted."
    source := "Lib/csv.py:203-206", status := .proven
    prop := ``ExtrasactionLaw, thm := some ``extrasactionLaw_proven },
  { id := "textlibs-csv-dictrow", pyFile := "Lib/csv.py", pyFns := []
    statement := "With distinct names, a row of the same length is their dict, and a longer one keeps the extras under restkey."
    source := "docs: DictReader", status := .proven
    prop := ``DictRowLaw, thm := some ``dictRowLaw_proven },
  { id := "textlibs-csv-dictreader-header", pyFile := "Lib/csv.py", pyFns := []
    statement := "With no field names given, the first row becomes the names and the dict of the second comes out."
    source := "docs: DictReader", status := .proven
    prop := ``DictReaderHeader, thm := some ``dictReaderHeader_proven },
  { id := "textlibs-csv-dictreader-blank", pyFile := "Lib/csv.py", pyFns := []
    statement := "Blank rows do not reach the caller, and a failure while skipping them passes through."
    source := "Lib/csv.py:178-182", status := .proven
    prop := ``DictReaderSkipsBlank, thm := some ``dictReaderSkipsBlank_proven },
  { id := "textlibs-csv-dictreader-init", pyFile := "Lib/csv.py", pyFns := []
    statement := "DictReader passes its dialect and keywords to csv.reader, and every failure of csv.reader comes out of the constructor."
    source := "Lib/csv.py:150", status := .proven
    prop := ``DictReaderInit, thm := some ``dictReaderInit_proven },
  { id := "textlibs-csv-has-header", pyFile := "Lib/csv.py", pyFns := ["Sniffer.has_header"]
    statement := "For every str sample, every result of self.sniff, registry and field_size_limit: has_header raises what sniff and reader raise, StopIteration for no rows, TypeError for a None cell in a column still in play, and otherwise returns whether the columns whose first 21 full-width data rows agree on one type (complex, or a length) vote for the header row by more than half."
    source := "docs: Sniffer.has_header; Lib/csv.py:466-527", status := .proven
    prop := ``HasHeaderSpec, thm := some ``hasHeader_spec
    notes := "self.sniff is a method, so its result is a parameter (hasHeaderSniff plugs in the sniff model for the difftest). complex() of a cell is complex_from_str (LongObj/ComplexParse.lean) with the exact binary64 strtod and the Unicode database as a parameter. Sample is a str: StringIO(None) and non-str samples are out of scope. Instances hh_* pin the 21-row window, the tie, the None column type, length votes, column dropping, the None-cell TypeError and StopIteration, each checked on 3.15.2." },
  { id := "textlibs-re-digit-limit-parse", pyFile := "Lib/re/_parser.py"
    pyFns := ["_parse", "parse"]
    statement := "For every allowed sys.set_int_max_str_digits value, a str pattern parsed with no flags reports a bad pattern as PatternError or OverflowError, and never leaks ValueError."
    source := "docs: re.compile raises PatternError; Lib/re/_parser.py:668, :672", status := .refuted
    prop := ``ParseNoValueError, thm := some ``parseNoValueError_refuted
    bug := some "textlibs-re-int-digit-limit"
    notes := "Counterexample at the lowest allowed limit, 640, with 641 digits, because the kernel cannot evaluate the parser on 4301. The YAML reproducer shows the default limit on CPython. The parser model agrees with CPython on whole trees, widths and exact error messages." },
  { id := "textlibs-re-digit-limit-template", pyFile := "Lib/re/_parser.py", pyFns := ["parse_template"]
    statement := "For every allowed sys.set_int_max_str_digits value, a replacement template reports a bad group reference as PatternError, and never leaks ValueError."
    source := "docs: re.sub", status := .refuted
    prop := ``TemplateNoValueError, thm := some ``templateNoValueError_refuted
    bug := some "textlibs-re-int-digit-limit" },
  { id := "textlibs-re-message", pyFile := "Lib/re/_constants.py", pyFns := ["PatternError.__init__"]
    statement := "A pattern without a newline gets the plain position suffix, with no line or column."
    source := "Lib/re/_constants.py:41-50", status := .proven
    prop := ``MessagePlain, thm := some ``messagePlain_proven },
  { id := "textlibs-textwrap-terminates", pyFile := "Lib/textwrap.py", pyFns := ["TextWrapper._wrap_chunks", "TextWrapper._handle_long_word"]
    statement := "For a positive width, _wrap_chunks returns."
    source := "invariant: no hang", status := .refuted
    prop := ``WrapTerminates, thm := some ``wrapTerminates_refuted
    bug := some "textlibs-textwrap-indent-hang" },
  { id := "textlibs-textwrap-succeeds", pyFile := "Lib/textwrap.py", pyFns := ["TextWrapper._wrap_chunks", "TextWrapper._handle_long_word"]
    statement := "With indents of at most width, _wrap_chunks returns exactly when its two checks pass."
    source := "narrows textlibs-textwrap-terminates", status := .proven
    prop := ``WrapSucceeds, thm := some ``wrapSucceeds_proven },
  { id := "textlibs-textwrap-errors", pyFile := "Lib/textwrap.py", pyFns := ["TextWrapper._wrap_chunks"]
    statement := "The width check comes first and the placeholder check second, each with its message."
    source := "Lib/textwrap.py:252-260", status := .proven
    prop := ``WrapErrors, thm := some ``wrapErrors_proven },
  { id := "textlibs-textwrap-width", pyFile := "Lib/textwrap.py", pyFns := ["TextWrapper._wrap_chunks"]
    statement := "With break_long_words on, every line is at most width."
    source := "docstring of TextWrapper.wrap", status := .refuted
    prop := ``WrapWidthLaw, thm := some ``wrapWidthLaw_refuted
    bug := some "textlibs-textwrap-indent-over-width" },
  { id := "textlibs-textwrap-width-narrow", pyFile := "Lib/textwrap.py", pyFns := ["TextWrapper._wrap_chunks", "TextWrapper._handle_long_word"]
    statement := "With break_long_words on and indents shorter than width, every line is at most width, including with max_lines."
    source := "narrows textlibs-textwrap-width", status := .proven
    prop := ``WrapWidthNarrow, thm := some ``wrapWidthNarrow_proven },
  { id := "textlibs-textwrap-keeps-text", pyFile := "Lib/textwrap.py", pyFns := ["TextWrapper._wrap_chunks", "TextWrapper._handle_long_word"]
    statement := "Without max_lines the lines hold all the text of the chunks, or all but its whitespace under drop_whitespace."
    source := "docstring of _wrap_chunks", status := .proven
    prop := ``WrapKeepsText, thm := some ``wrapKeepsText_proven },
  { id := "textlibs-textwrap-max-lines", pyFile := "Lib/textwrap.py", pyFns := ["TextWrapper._wrap_chunks"]
    statement := "With max_lines there are at most max(max_lines, 1) lines, and text that was cut leaves the stripped placeholder at the end."
    source := "docs: TextWrapper.max_lines", status := .proven
    prop := ``WrapMaxLines, thm := some ``wrapMaxLines_proven },
  { id := "textlibs-textwrap-no-break", pyFile := "Lib/textwrap.py", pyFns := ["TextWrapper._wrap_chunks", "TextWrapper._handle_long_word"]
    statement := "With break_long_words off, the lines are runs of the chunks, and only a single chunk exceeds width."
    source := "docstring of _wrap_chunks", status := .proven
    prop := ``WrapNoBreak, thm := some ``wrapNoBreak_proven },
  { id := "textlibs-textwrap-greedy", pyFile := "Lib/textwrap.py", pyFns := ["TextWrapper._wrap_chunks", "TextWrapper._handle_long_word"]
    statement := "With break_long_words and drop_whitespace off, each line ends only because the next chunk would not fit."
    source := "docstring of _wrap_chunks", status := .proven
    prop := ``WrapGreedy, thm := some ``wrapGreedy_proven
    notes := "Both switches are off so that the partition is exact; the same lines of code run with them on." },
  { id := "textlibs-textwrap-fitting-text", pyFile := "Lib/textwrap.py", pyFns := ["TextWrapper._wrap_chunks"]
    statement := "Text that fits in width passes, whatever the placeholder."
    source := "docs: shorten", status := .refuted
    prop := ``FittingTextPasses, thm := some ``fittingTextPasses_refuted
    bug := some "textlibs-textwrap-placeholder-check-first" },
  { id := "textlibs-binascii-qp-round-trip", pyFile := "Modules/binascii.c", pyFns := ["binascii_a2b_qp_impl", "binascii_b2a_qp_impl"]
    statement := "a2b_qp(b2a_qp(d)) == d for all bytes and both of quotetabs and header, given istext=False or no CRLF in d."
    source := "the implementation disagreeing with itself: round trip", status := .proven
    prop := ``QpRoundTripNarrow, thm := some ``qpRoundTripNarrow_proven },
  { id := "textlibs-binascii-qp-round-trip-broad", pyFile := "Modules/binascii.c", pyFns := ["binascii_a2b_qp_impl", "binascii_b2a_qp_impl"]
    statement := "a2b_qp(b2a_qp(d)) == d for all bytes."
    source := "the implementation disagreeing with itself: round trip", status := .refuted
    prop := ``QpRoundTrip, thm := some ``qpRoundTrip_refuted
    bug := some "textlibs-quopri-mixed-line-ends" },
  { id := "textlibs-quopri-file-round-trip", pyFile := "Lib/quopri.py", pyFns := ["encode", "decode", "encodestring", "decodestring"]
    statement := "encode then decode on files gives one write each and the data back, for all bytes and flags, with no CRLF in the data."
    source := "the implementation disagreeing with itself: round trip", status := .proven
    prop := ``FileRoundTrip, thm := some ``fileRoundTrip_proven },
  { id := "textlibs-quopri-file-failures", pyFile := "Lib/quopri.py", pyFns := ["encode", "decode"]
    statement := "A read that raises passes through with nothing written; a write that raises passes through after that write."
    source := "invariant", status := .proven
    prop := ``FileFailures, thm := some ``fileFailures_proven },
  { id := "textlibs-quopri-quote-set-twin", pyFile := "Lib/quopri.py", pyFns := ["needsquoting"]
    statement := "In the middle of a line, needsquoting and b2a_qp quote the same bytes."
    source := "the implementation disagreeing with itself: C and Python twins", status := .proven
    prop := ``QuoteSetTwin, thm := some ``quoteSetTwin_proven },
  { id := "textlibs-quopri-quote-decodes", pyFile := "Lib/quopri.py", pyFns := ["quote", "ishex", "unhex"]
    statement := "The pure-Python decoder undoes quote, for every byte."
    source := "the implementation disagreeing with itself: round trip", status := .proven
    prop := ``QuoteDecodes, thm := some ``quoteDecodes_proven },
  { id := "textlibs-quopri-encode-twin", pyFile := "Lib/quopri.py", pyFns := ["encode", "encodestring", "needsquoting", "quote"]
    statement := "The two bodies of encodestring agree."
    source := "the implementation disagreeing with itself: C and Python twins", status := .refuted
    prop := ``EncodeTwin, thm := some ``encodeTwin_refuted
    bug := some "textlibs-quopri-twins-disagree" },
  { id := "textlibs-quopri-decode-twin", pyFile := "Lib/quopri.py", pyFns := ["decode", "decodestring"]
    statement := "The two bodies of decodestring agree."
    source := "the implementation disagreeing with itself: C and Python twins", status := .refuted
    prop := ``DecodeTwin, thm := some ``decodeTwin_refuted
    bug := some "textlibs-quopri-twins-disagree" },
  { id := "textlibs-quopri-py-round-trip", pyFile := "Lib/quopri.py", pyFns := ["encode", "decode", "quote"]
    statement := "The pure-Python body round-trips."
    source := "the implementation disagreeing with itself: round trip", status := .refuted
    prop := ``PyRoundTrip, thm := some ``pyRoundTrip_refuted
    bug := some "textlibs-quopri-py-soft-break-escape" },
  { id := "textlibs-html-escape-any", pyFile := "Lib/html/__init__.py", pyFns := ["escape"]
    statement := "html.escape(s, quote), for every s and quote. For a str, bool(quote) is asked once (an omitted quote is true) and its exception passed on; the result is s with & replaced by &amp;, < by &lt;, > by &gt; and, when quote is true, \" by &quot; and ' by &#x27;, and every other character unchanged. For any other object, s.replace is called for &, < and >, each time on the result of the call before, then bool(quote) is asked, and if it is true replace is called for \" and '; the last result is returned, and the first exception ends it. So bytes gives TypeError(\"a bytes-like object is required, not 'str'\"), and an instance of a builtin type T without replace, unless it is a class, a module or an object that hands the lookup on to another (list[int], a bound method, weakref.proxy), whose texts differ, AttributeError(\"'T' object has no attribute 'replace'\"), and quote is not looked at."
    source := "Lib/html/__init__.py:12-25, docstring of escape", status := .proven
    prop := ``EscapeAny, thm := some ``escapeAny_proven
    notes := "HtmlObj.lean escapeO: replace and bool are arbitrary functions of the state that may raise. escape_unique: only this function satisfies the statement. Refuted in HtmlObjWrong.lean: &#39; for the apostrophe, every character as a reference, the quotes replaced whatever quote says, & replaced last, an exception of bool(quote) swallowed, quote looked at first, an omitted quote taken as false. An instance of a str subclass is one of the other objects. Difftest textlibs_htmlobj_diff.py." },
  { id := "textlibs-html-replace-charref-any", pyFile := "Lib/html/__init__.py", pyFns := ["_replace_charref"]
    statement := "_replace_charref(m), when m.group(1) raises or gives a str g, for any dictionary in the place of html5. An exception of group is passed on, and '' or '#' gives IndexError('string index out of range'). A name (no # first) gives the text of g in the dictionary, else that of its longest proper prefix of two or more characters that is there and the rest of g, else & and g. After #x or #X the number is int(rest, 16), after # it is int(rest), without the ;s at the end, and an exception of int is passed on. The text for a number is U+FFFD for 0, for a surrogate and above 0x10FFFF; the windows-1252 character for 0x80 to 0x9F (the control itself for 81, 8D, 8F, 90, 9D); nothing for 1-8, 0xB, 0xE-0x1F, 0x7F, 0xFDD0-0xFDEF and the numbers that end in FFFE or FFFF; else the character; ValueError('chr() arg not in range(0x110000)') if it is negative. For the references that unescape finds (one or more ASCII digits, at most one ;) int is computed: with a limit L of sys.set_int_max_str_digits that is not 0 (the default is 4300), more than L decimal digits, leading zeros included, give the ValueError 'Exceeds the limit (L digits) for integer string conversion: value has N digits; use sys.set_int_max_str_digits() to increase the limit', and hexadecimal ones have no limit."
    source := "Lib/html/__init__.py:91-115 with the tables :30-88; docs: the HTML 5 rules", status := .proven
    prop := ``CharrefAny, thm := some ``charrefAny_proven
    notes := "HtmlObj.lean replaceCharrefO. For text that is not all digits, which unescape never passes, int is a parameter. charref_unique: only this function satisfies the statement. Refuted in HtmlObjWrong.lean: U+FFFD for every number above 127, no table for 0x80-0x9F, noncharacters kept, surrogates kept, the ValueError of int caught, the shortest prefix, the text after the prefix lost. Not modelled: a group that is no str (a pattern of str never gives one here). Difftest textlibs_htmlobj_diff.py, with other tables and limits." },
  { id := "textlibs-html-unescape-any", pyFile := "Lib/html/__init__.py", pyFns := ["unescape"]
    statement := "html.unescape(s), for every s and any dictionary in the place of html5. A str without & is returned itself. Any other str is cut from left to right, in exactly one way, into references and single characters: a reference is & and then # with ASCII digits, or #x or #X with hexadecimal digits, or 1 to 32 characters other than tab, line feed, form feed, space, <, &, # and ;, each time as many as there are, and then one ; if it follows. The result is the text with every reference replaced by what _replace_charref gives for it, nothing being read twice, and the exception is that of the first reference that has one. For any other object '&' in s is asked first: its exception is passed on, a false answer returns s itself, and after a true one an instance of str is read as above, an object with a buffer is TypeError('cannot use a string pattern on a bytes-like object'), and one of another class T TypeError(\"expected string or bytes-like object, got 'T'\"), with the first 200 bytes of the name."
    source := "Lib/html/__init__.py:118-132, docstring of unescape; Modules/_sre/sre.c:501-537, :564-568", status := .proven
    prop := ``UnescapeAny, thm := some ``unescapeAny_proven
    notes := "HtmlObj.lean unescapeO. The pattern is stated by RefAt and the cut by Cut (HtmlObjProps.lean), both independent of the scan of the model. unescape_unique: only this function satisfies the statement. Refuted in HtmlObjWrong.lean: only the five references of escape, the result read again, only the first reference, a ; required, an exception that leaves the text, the type checked before the test for &, an empty text for an object without &. Difftest textlibs_htmlobj_diff.py, with other tables and limits." },
  { id := "textlibs-html-round-trip", pyFile := "Lib/html/__init__.py", pyFns := ["escape", "unescape", "_replace_charref"]
    statement := "unescape(escape(s, quote)) == s for every str s and every bool quote, on the real entity table."
    source := "the implementation disagreeing with itself: round trip", status := .proven
    prop := ``UnescapeEscape, thm := some ``unescapeEscape_proven },
  { id := "textlibs-html-fast-path", pyFile := "Lib/html/__init__.py", pyFns := ["unescape"]
    statement := "For a str, the test for '&' before the regex agrees with the regex."
    source := "the implementation disagreeing with itself: fast and slow path", status := .proven
    prop := ``UnescapeFastPath, thm := some ``unescapeFastPath_proven },
  { id := "textlibs-html-escape-safe", pyFile := "Lib/html/__init__.py", pyFns := ["escape"]
    statement := "For a str s and a bool quote, the output of escape holds no < or >, and with quote no quotes."
    source := "docstring of escape", status := .proven
    prop := ``EscapeSafe, thm := some ``escapeSafe_proven },
  { id := "textlibs-html-total", pyFile := "Lib/html/__init__.py", pyFns := ["unescape", "_replace_charref"]
    statement := "unescape never raises on a str."
    source := "invariant: no internal error leaking", status := .refuted
    prop := ``UnescapeTotal, thm := some ``unescapeTotal_refuted
    bug := some "textlibs-html-unescape-digit-limit" },
  { id := "textlibs-html-total-narrow", pyFile := "Lib/html/__init__.py", pyFns := ["unescape", "_replace_charref"]
    statement := "With no run of more than 4300 decimal digits (the default limit of sys.set_int_max_str_digits), unescape of a str does not raise."
    source := "narrows textlibs-html-total", status := .proven
    prop := ``UnescapeTotalNarrow, thm := some ``unescapeTotalNarrow_proven },
  { id := "textlibs-html-numeric-twin", pyFile := "Lib/html/__init__.py", pyFns := ["_replace_charref"]
    statement := "A decimal and a hexadecimal reference with the same value give the same result."
    source := "the implementation disagreeing with itself", status := .refuted
    prop := ``NumericTwin, thm := some ``numericTwin_refuted
    bug := some "textlibs-html-unescape-digit-limit" },
  { id := "textlibs-html-numeric-twin-narrow", pyFile := "Lib/html/__init__.py", pyFns := ["_replace_charref"]
    statement := "With at most 4300 decimal digits (the default limit of sys.set_int_max_str_digits), decimal and hexadecimal references of one value agree."
    source := "narrows textlibs-html-numeric-twin", status := .proven
    prop := ``NumericTwinNarrow, thm := some ``numericTwinNarrow_proven },
  { id := "textlibs-html-numeric-valid", pyFile := "Lib/html/__init__.py", pyFns := []
    statement := "What _replace_charref writes for a number (:99-105) is nothing or one scalar value, never a surrogate, for every number that is not negative."
    source := "docs: the HTML 5 rules", status := .proven
    prop := ``NumericValid, thm := some ``numericValid_proven },
  { id := "textlibs-html-named-longest", pyFile := "Lib/html/__init__.py", pyFns := ["_replace_charref"]
    statement := "A named reference is the whole name, else the longest proper prefix of two or more characters in the table, else unchanged."
    source := "comment at Lib/html/__init__.py:110", status := .proven
    prop := ``NamedLongest, thm := some ``namedLongest_proven },
  { id := "textlibs-difflib-find-longest", pyFile := "Lib/difflib.py", pyFns := ["SequenceMatcher.find_longest_match", "SequenceMatcher.__chain_b"]
    statement := "For any lawful elements, with no junk and nothing popular, the result is a longest match in the box under __eq__, the earliest in a of those, the earliest in b of those, for every box in range."
    source := "docstring of find_longest_match", status := .proven
    prop := ``FindLongestDocO, thm := some ``findLongestDocO_proven },
  { id := "textlibs-difflib-blocks", pyFile := "Lib/difflib.py", pyFns := ["SequenceMatcher.get_matching_blocks", "SequenceMatcher.find_longest_match", "SequenceMatcher.__chain_b"]
    statement := "For any lawful elements and any isjunk, the blocks are real matches under __eq__, in order in both sequences, do not touch, and end with the sentinel."
    source := "docstring of get_matching_blocks", status := .proven
    prop := ``BlocksLawO, thm := some ``blocksLawO_proven },
  { id := "textlibs-difflib-opcodes", pyFile := "Lib/difflib.py", pyFns := ["SequenceMatcher.get_opcodes"]
    statement := "For any lawful elements and any isjunk, the opcodes run from 0 to the ends of both sequences with no gap, and each tag means what it says."
    source := "docstring of get_opcodes", status := .proven
    prop := ``OpcodesLawO, thm := some ``opcodesLawO_proven },
  { id := "textlibs-difflib-grouped", pyFile := "Lib/difflib.py", pyFns := ["SequenceMatcher.get_grouped_opcodes"]
    statement := "On a new matcher over lawful elements, every change is in a group, in order, and no equal in a group exceeds 2n."
    source := "docstring of get_grouped_opcodes", status := .proven
    prop := ``GroupedLawO, thm := some ``groupedLawO_proven },
  { id := "textlibs-difflib-grouped-cache", pyFile := "Lib/difflib.py", pyFns := ["SequenceMatcher.get_grouped_opcodes", "SequenceMatcher.get_opcodes"]
    statement := "get_grouped_opcodes does not change what get_opcodes returns."
    source := "docstring of get_opcodes", status := .refuted
    prop := ``GroupedKeepsOpcodes, thm := some ``groupedKeepsOpcodes_refuted
    bug := some "textlibs-difflib-grouped-opcodes-mutates-cache" },
  { id := "textlibs-difflib-ratio-bound", pyFile := "Lib/difflib.py", pyFns := ["SequenceMatcher.ratio", "SequenceMatcher.real_quick_ratio"]
    statement := "For lawful elements, the matches of ratio number at most the shorter length, which real_quick_ratio uses."
    source := "docstring of real_quick_ratio", status := .proven
    prop := ``RatioBoundO, thm := some ``ratioBoundO_proven
    notes := "Counts of matches, not the float, which the difftest compares." },
  { id := "textlibs-difflib-quick-bound", pyFile := "Lib/difflib.py", pyFns := ["SequenceMatcher.quick_ratio"]
    statement := "For lawful elements, the matches of quick_ratio are at least those of ratio."
    source := "docstring of quick_ratio", status := .proven
    prop := ``QuickBoundO, thm := some ``quickBoundO_proven
    notes := "Counts of matches, not the float, which the difftest compares." },
  { id := "textlibs-difflib-set-seqs", pyFile := "Lib/difflib.py", pyFns := ["SequenceMatcher.__init__", "SequenceMatcher.set_seqs", "SequenceMatcher.set_seq1", "SequenceMatcher.set_seq2"]
    statement := "For any elements at all, set_seqs with new objects leaves what __init__ would on those sequences, or raises what it would."
    source := "the implementation disagreeing with itself", status := .proven
    prop := ``SetSeqsFreshO, thm := some ``setSeqsFreshO_proven },
  { id := "textlibs-difflib-chain-hash-fail", pyFile := "Lib/difflib.py", pyFns := ["SequenceMatcher.__chain_b", "SequenceMatcher.set_seq2"]
    statement := "When __hash__ of an element of b raises after lawful elements, the exception comes out, an exact TypeError as \"cannot use 'T' as a dict key (...)\", and b is set, the caches cleared, bjunk and bpopular the old ones, and b2j has exactly the indices before it."
    source := "Lib/difflib.py:278-283: b2j is assigned before its loop", status := .proven
    prop := ``ChainHashFail, thm := some ``chainHashFail_proven },
  { id := "textlibs-difflib-longest-eq-fail", pyFile := "Lib/difflib.py", pyFns := ["SequenceMatcher.find_longest_match"]
    statement := "What == raises in the first extension loop comes out of find_longest_match."
    source := "invariant: failures pass through", status := .proven
    prop := ``LongestEqFail, thm := some ``longestEqFail_proven },
  { id := "textlibs-difflib-longest-hash-fail", pyFile := "Lib/difflib.py", pyFns := ["SequenceMatcher.find_longest_match"]
    statement := "The first element of the box in a whose __hash__ raises decides the exception of find_longest_match, whatever follows it, an exact TypeError as \"cannot use 'T' as a dict key (...)\"."
    source := "invariant: failures pass through, in order", status := .proven
    prop := ``LongestHashFail, thm := some ``longestHashFail_proven },
  { id := "textlibs-difflib-get-opcodes-empty-cache", pyFile := "Lib/difflib.py", pyFns := ["SequenceMatcher.get_opcodes"]
    statement := "A second get_opcodes after one that raised raises the same exception."
    source := "the docstring of get_opcodes, and get_matching_blocks, which does", status := .refuted
    prop := ``OpcodesFailAgain, thm := some ``opcodesFailAgain_refuted
    bug := some "textlibs-difflib-get-opcodes-empty-cache"
    notes := "self.opcodes = answer = [] runs ahead of get_matching_blocks, so the second call returns []." },
  { id := "textlibs-difflib-restore", pyFile := "Lib/difflib.py"
    pyFns := ["restore", "ndiff", "Differ.compare", "Differ._dump", "Differ._plain_replace", "Differ._fancy_replace", "Differ._fancy_helper", "Differ._qformat"]
    statement := "restore(ndiff(a, b), 1) == a and restore(ndiff(a, b), 2) == b, for all lists of str and any linejunk and charjunk, when ndiff runs to its end."
    source := "docstring of restore", status := .proven
    prop := ``RestoreRoundTrip, thm := some ``restoreRoundTrip_proven
    notes := "Holds whatever synch pair _fancy_replace picks, so the ratios and the cutoff are checked by the difftest, on exact doubles, not by this theorem." },
  { id := "textlibs-difflib-detects", pyFile := "Lib/difflib.py", pyFns := ["unified_diff", "context_diff"]
    statement := "unified_diff and context_diff yield something for any two different lists of str, for every n."
    source := "docstrings of unified_diff and context_diff", status := .proven
    prop := ``DiffDetects, thm := some ``diffDetects_proven },
  { id := "textlibs-difflib-same-lines", pyFile := "Lib/difflib.py", pyFns := ["unified_diff"]
    statement := "unified_diff yields nothing for two equal lists of str, popular lines included."
    source := "docstring of unified_diff", status := .proven
    prop := ``SameLinesNoDiff, thm := some ``sameLinesNoDiff_proven
    notes := "Every box on the diagonal keeps to it, popular lines or not; see DifflibPlain.lean." },
  { id := "textlibs-difflib-twins-refuse", pyFile := "Lib/difflib.py", pyFns := ["unified_diff", "context_diff", "_check_types"]
    statement := "unified_diff raises whenever context_diff raises."
    source := "the comment in _check_types, and the twin", status := .refuted
    prop := ``DiffTwinsRefuse, thm := some ``diffTwinsRefuse_refuted
    bug := some "textlibs-difflib-unified-diff-nonstr-lines"
    notes := "A bytes line after a str first line. The f-strings of 3.15 format it, and '- ' + line raises." },
  { id := "textlibs-difflib-is-line-junk", pyFile := "Lib/difflib.py", pyFns := ["IS_LINE_JUNK"]
    statement := "IS_LINE_JUNK(line) with no pat holds exactly when, white space aside, the line is empty or a single '#'."
    source := "docstring of IS_LINE_JUNK", status := .proven
    prop := ``IsLineJunkDoc, thm := some ``isLineJunkDoc_proven },
  { id := "textlibs-difflib-hunk-sides", pyFile := "Lib/difflib.py", pyFns := ["unified_diff"]
    statement := "Each hunk of unified_diff, for any two lists of str and any n: its context and removed lines are a[i1:i2], and its context and added lines b[j1:j2], from the first and last opcodes of the group."
    source := "docstring of unified_diff: a diff is a patch", status := .proven
    prop := ``HunkSides, thm := some ``hunkSides_proven
    notes := "With textlibs-difflib-grouped, no change is left out of a hunk. The range text of the @@ line is checked by the difftest." },
  { id := "textlibs-difflib-context-sides", pyFile := "Lib/difflib.py", pyFns := ["context_diff"]
    statement := "The two sides of a hunk of context_diff, without their prefixes, are the slices of a and b the group covers."
    source := "docstring of context_diff", status := .proven
    prop := ``ContextSides, thm := some ``contextSides_proven },
  { id := "textlibs-difflib-calculate-ratio", pyFile := "Lib/difflib.py", pyFns := ["_calculate_ratio"]
    statement := "_calculate_ratio(matches, length), for all ints: 1.0 for length 0, else float(2*matches)/float(length) rounded as binary64 (OverflowError past the float range); exactly the rounded 2*m/l for small ints, and the ratio of the Nat model where it is finite."
    source := "Lib/difflib.py:40-43", status := .proven
    prop := ``CalcRatioBody, thm := some ``calcRatioBody_proven },
  { id := "textlibs-difflib-is-character-junk", pyFile := "Lib/difflib.py", pyFns := ["IS_CHARACTER_JUNK"]
    statement := "IS_CHARACTER_JUNK(ch, ws) is `ch in ws`: substring test for str ws, TypeError naming a non-str ch's type (cut to 100 UTF-8 bytes, %.100s, a straddling character dropped), any other container's own __contains__; with the default ws exactly '', ' ', '\\t' and ' \\t' are junk."
    source := "Lib/difflib.py:1067-1083; Objects/unicodeobject.c:11306-11308, 2623-2661", status := .proven
    prop := ``IsCharJunkBody, thm := some ``isCharJunkBody_proven },
  { id := "textlibs-difflib-keep-original-ws", pyFile := "Lib/difflib.py", pyFns := ["_keep_original_ws"]
    statement := "_keep_original_ws(s, tag_s) has the shorter length and at each index the char of s where the tag is ' ' and that char isspace(), else the tag."
    source := "Lib/difflib.py:718-723", status := .proven
    prop := ``KeepWsBody, thm := some ``keepWsBody_proven },
  { id := "textlibs-difflib-format-range-unified", pyFile := "Lib/difflib.py", pyFns := ["_format_range_unified"]
    statement := "_format_range_unified(start, stop) for all ints: str(start+1) for length 1, 'start,0' for length 0, else 'start+1,length', with the int-str limit; equal to the hunk model's text on naturals."
    source := "Lib/difflib.py:1090-1099", status := .proven
    prop := ``FmtRangeUBody, thm := some ``fmtRangeUBody_proven },
  { id := "textlibs-difflib-format-range-context", pyFile := "Lib/difflib.py", pyFns := ["_format_range_context"]
    statement := "_format_range_context(start, stop) for all ints: str(start) for length 0, str(start+1) for length <= 1 (negative included), else 'start+1,stop', with the int-str limit; equal to the hunk model's text on naturals."
    source := "Lib/difflib.py:1183-1192", status := .proven
    prop := ``FmtRangeCBody, thm := some ``fmtRangeCBody_proven },
  { id := "textlibs-difflib-diff-bytes", pyFile := "Lib/difflib.py", pyFns := ["diff_bytes"]
    statement := "diff_bytes over arbitrary objects and any dfunc: decode(x) calls x.decode for anything but exact bytes/bytearray (returned as is, whatever it is), turns an AttributeError (subclasses too) into the TypeError with type name and repr (or repr's exception) and passes other exceptions on; list(map(decode, a)) ends quietly at a StopIteration; a, b, then the five named arguments in order, then dfunc; each yielded line is line.encode(...) as it comes (str.encode in primitives, any object's own encode, AttributeError for bytes); PEP 479 turns a StopIteration leaving the generator into RuntimeError; bytes round-trip."
    source := "Lib/difflib.py:1294-1322", status := .proven
    prop := ``DiffBytesBody, thm := some ``diffBytesBody_proven
    notes := "Witnesses dbW_decode_duck, dbW_decode_other, dbW_decode_sub, dbW_encode_duck, dbW_stop_truncates, dbW_stop_named (each run on 3.15.2) reject an isinstance test before decode, except Exception, an isinstance(line, str) test before encode, and a list comprehension for list(map(...)). Scope: callbacks have no effects other callbacks can see; __cause__/__context__ not modelled." },
  { id := "textlibs-difflib-make-prefix", pyFile := "Lib/difflib.py", pyFns := ["HtmlDiff._make_prefix"]
    statement := "_make_prefix sets _prefix to ['from<n>_', 'to<n>_'] for the class counter n and increments it, or raises the int-str ValueError with nothing changed."
    source := "Lib/difflib.py:1937-1946", status := .proven
    prop := ``MakePrefixBody, thm := some ``makePrefixBody_proven },
  { id := "textlibs-difflib-format-line", pyFile := "Lib/difflib.py", pyFns := ["HtmlDiff._format_line"]
    statement := "_format_line(side, flag, linenum, text) for every input: the escaped (&, >, <, space in one pass) right-stripped text cell, class diff_changed when the flag is true, an anchor from _prefix[side] for an int linenum (IndexError for a side outside -2..1, AttributeError before _prefix, the int-str limit), none for a str or None linenum."
    source := "Lib/difflib.py:1911-1935", status := .proven
    prop := ``FormatLineBody, thm := some ``formatLineBody_proven },
  { id := "textlibs-difflib-tab-newline-replace", pyFile := "Lib/difflib.py", pyFns := ["HtmlDiff._tab_newline_replace"]
    statement := "_tab_newline_replace maps each line by one pass that fills a tab with tabs to the next tab stop, turns spaces and NULs into spaces, resets the column at \\n and \\r, then strips trailing newlines; a non-int or non-C-int tabsize raises at the first line only, the TypeError naming the type cut to 200 UTF-8 bytes (%.200s)."
    source := "Lib/difflib.py:1784-1805", status := .proven
    prop := ``TabReplaceBody, thm := some ``tabReplaceBody_proven },
  { id := "textlibs-difflib-collect-lines", pyFile := "Lib/difflib.py", pyFns := ["HtmlDiff._collect_lines"]
    statement := "_collect_lines on any run of triples: the concatenation of each triple's cells (side 0 then 1) and flag, None for both when fromdata is None, the from cell then None when only todata is None; other _format_line errors and the iterator's end it."
    source := "Lib/difflib.py:1890-1909", status := .proven
    prop := ``CollectLinesBody, thm := some ``collectLinesBody_proven },
  { id := "textlibs-difflib-line-wrapper", pyFile := "Lib/difflib.py", pyFns := ["HtmlDiff._line_wrapper"]
    statement := "_line_wrapper passes flag-None triples through, splits both sides (from first) and yields max(len) pairs padded with ('', ' ') with the flag, TypeError for a None side with a flag; outputs before a failing triple are yielded."
    source := "Lib/difflib.py:1862-1888", status := .proven
    prop := ``LineWrapperBody, thm := some ``lineWrapperBody_proven
    notes := "_split_line itself is characterised by textlibs-difflib-split-line." },
  { id := "textlibs-etree-slice-store-list", pyFile := "Modules/_elementtree.c"
    pyFns := ["element_ass_subscr"]
    statement := "e[s] = xs, for a list or tuple xs of Elements and every slice with int/None parts, leaves the children l[s] = xs leaves in a list and raises what it raises."
    source := "the implementation disagreeing with itself (the pure-Python twin stores through list)", status := .refuted
    prop := ``Etree.SetSliceCIsList, thm := some ``Etree.setSliceCIsList_refuted
    bug := some "textlibs-etree-slice-backward-dup"
    notes := "e[5:2] = [X] on a0..a6 gives a0 a1 a2 a2 a3 X a5 a6: a2 sits in two slots with one reference, a4 is dropped." },
  { id := "textlibs-etree-slice-store-forward", pyFile := "Modules/_elementtree.c"
    pyFns := ["element_ass_subscr"]
    statement := "The same holds for every slice that is not a backward step-1 slice: the resize, the shift loops, the replace loop and the extended-slice size check agree with list_ass_subscript."
    source := "narrows textlibs-etree-slice-store-list", status := .proven
    prop := ``Etree.SetSliceCForwardIsList, thm := some ``Etree.setSliceCForwardIsList_proven },
  { id := "textlibs-etree-slice-del", pyFile := "Modules/_elementtree.c"
    pyFns := ["element_ass_subscr", "Element.__delitem__"]
    statement := "del e[s] leaves the same children and raises the same exception in the C accelerator and the Python twin, for every slice with int/None parts, step 1 included."
    source := "the implementation disagreeing with itself (C and Python twins)", status := .proven
    prop := ``Etree.DelSliceCIsList, thm := some ``Etree.delSliceCIsList_proven
    notes := "C runs the extended-slice compaction loop for step 1 as well; with step 1 every num_moved is 0." },
  { id := "textlibs-etree-item-twins", pyFile := "Modules/_elementtree.c"
    pyFns := ["element_subscr", "element_getitem", "element_ass_subscr", "element_setitem",
      "Element.__getitem__", "Element.__setitem__", "Element.__delitem__"]
    statement := "e[i], del e[i] and e[i] = x for an Element x give the same value or children and the same exception class in both twins, for every int i."
    source := "the implementation disagreeing with itself (C and Python twins)", status := .proven
    prop := ``Etree.ItemTwins, thm := some ``Etree.itemTwins_proven
    notes := "Messages differ: C says 'child index out of range', the twin 'list index out of range'." },
  { id := "textlibs-etree-item-store-order", pyFile := "Lib/xml/etree/ElementTree.py"
    pyFns := ["Element.__setitem__", "Element._assert_is_element", "element_ass_subscr", "element_setitem"]
    statement := "e[i] = x raises the same exception class in both twins for every int i and every object x."
    source := "the implementation disagreeing with itself (C and Python twins)", status := .refuted
    prop := ``Etree.ItemStoreTwins, thm := some ``Etree.itemStoreTwins_refuted
    bug := some "textlibs-etree-py-twin-setitem"
    notes := "C checks the index before the type, the twin the type before the index." },
  { id := "textlibs-etree-slice-read-twins", pyFile := "Modules/_elementtree.c"
    pyFns := ["element_subscr", "Element.__getitem__"]
    statement := "e[s] gives the same children or the same exception in both twins for every slice with int/None parts."
    source := "the implementation disagreeing with itself (C and Python twins)", status := .proven
    prop := ``Etree.GetSliceTwins, thm := some ``Etree.getSliceTwins_proven },
  { id := "textlibs-etree-slice-store-twins", pyFile := "Lib/xml/etree/ElementTree.py"
    pyFns := ["Element.__setitem__", "element_ass_subscr"]
    statement := "e[s] = value leaves the same children in both twins for every slice and every iterable value."
    source := "the implementation disagreeing with itself (C and Python twins)", status := .refuted
    prop := ``Etree.SetSliceTwins, thm := some ``Etree.setSliceTwins_refuted
    bug := some "textlibs-etree-py-twin-setitem"
    notes := "The twin's type-check loop exhausts a generator before list.__setitem__ iterates it again, so nothing is inserted." },
  { id := "textlibs-etree-slice-store-twins-seq", pyFile := "Lib/xml/etree/ElementTree.py"
    pyFns := ["Element.__setitem__", "element_ass_subscr"]
    statement := "For a list or tuple of Elements and a slice that is not a backward step-1 slice, both twins leave the same children and raise the same exception."
    source := "narrows textlibs-etree-slice-store-twins", status := .proven
    prop := ``Etree.SetSliceTwinsSeq, thm := some ``Etree.setSliceTwinsSeq_proven },
  { id := "textlibs-elementpath-no-keyerror", pyFile := "Lib/xml/etree/ElementPath.py"
    pyFns := ["iterfind", "xpath_tokenizer"]
    statement := "For every str path and namespaces dict, iterfind returns an iterator or raises SyntaxError."
    source := "invariant: no internal error leaking; ElementPath rejects other invalid paths with SyntaxError", status := .refuted
    prop := ``Etree.ElementPathNoKeyError, thm := some ``Etree.elementPathNoKeyError_refuted
    bug := some "textlibs-etree-elementpath-errors"
    notes := "findall(')') raises KeyError: ')' from the ops table; so does any step starting with (, ), (), ::, :, @, =, != or a quoted string." },
  { id := "textlibs-elementpath-no-none-step", pyFile := "Lib/xml/etree/ElementPath.py"
    pyFns := ["iterfind", "xpath_tokenizer", "prepare_child", "prepare_predicate"]
    statement := "No path leaves None in the compiled selector list."
    source := "invariant: no internal error leaking", status := .refuted
    prop := ``Etree.ElementPathNoNoneStep, thm := some ``Etree.elementPathNoNoneStep_refuted
    bug := some "textlibs-etree-elementpath-errors"
    notes := "a[ : prepare_predicate returns None at :236 and iterfind calls it, TypeError: 'NoneType' object is not callable; the broken selector list is cached." },
  { id := "textlibs-elementpath-iterable", pyFile := "Lib/xml/etree/ElementPath.py"
    pyFns := ["iterfind"]
    statement := "iterfind returns an iterator for every path it does not reject."
    source := "docs: Element.iterfind 'Returns an iterable yielding all matching elements in document order'", status := .refuted
    prop := ``Etree.ElementPathIterable, thm := some ``Etree.elementPathIterable_refuted
    bug := some "textlibs-etree-elementpath-errors"
    notes := "iterfind is a plain function; its bare return at :387 gives None for a path with no tokens ('', '!')." },
  { id := "textlibs-elementpath-plain-tag-twins", pyFile := "Lib/xml/etree/ElementPath.py"
    pyFns := ["iterfind", "xpath_tokenizer", "prepare_child", "_is_wildcard_tag", "find", "findall", "findtext"]
    statement := "For every tree and every nonempty tag name of characters other than whitespace and /[]()@!=.*:{}'\", findall, find and findtext without namespaces give the same result through the C fast path and through ElementPath."
    source := "the implementation disagreeing with itself (C fast path against ElementPath)", status := .proven
    prop := ``Etree.PlainTagTwins, thm := some ``Etree.plainTagTwins_proven },
  { id := "textlibs-etree-find-fast-path", pyFile := "Modules/_elementtree.c"
    pyFns := ["checkpath", "_elementtree_Element_find_impl", "_elementtree_Element_findtext_impl",
      "_elementtree_Element_findall_impl"]
    statement := "The same theorem, from the C side: checkpath is false on such names and the fast path's children scan equals the compiled child step."
    source := "the implementation disagreeing with itself (C fast path against ElementPath)", status := .proven
    prop := ``Etree.PlainTagTwins, thm := some ``Etree.plainTagTwins_proven
    notes := "Outside plain names the two routes differ: 'a:b', 'a b' and '(a)' match a literal tag in C and raise or match nothing in ElementPath." },
  { id := "textlibs-etree-writers-twins", pyFile := "Modules/_elementtree.c"
    pyFns := ["_elementtree_Element_append_impl", "_elementtree_Element_extend_impl",
      "_elementtree_Element_insert_impl", "element_add_subelement"]
    statement := "For Element arguments, append and insert leave the same children and raise the same exception in C and in the Python twin for every int index, and extend of a list or tuple leaves the same children and raises the same exception class."
    source := "the implementation disagreeing with itself (C and Python twins)", status := .proven
    prop := ``Etree.WritersTwins, thm := some ``Etree.writersTwins_proven
    notes := "insert's clamp and shift loop are proven equal to list.insert's ins1Pos and insAt." },
  { id := "textlibs-etree-writers-twins-py", pyFile := "Lib/xml/etree/ElementTree.py"
    pyFns := ["Element.append", "Element.extend", "Element.insert"]
    statement := "The same theorem, credited to the Python twin's methods."
    source := "the implementation disagreeing with itself (C and Python twins)", status := .proven
    prop := ``Etree.WritersTwins, thm := some ``Etree.writersTwins_proven },
  { id := "textlibs-etree-writers-refuse", pyFile := "Lib/xml/etree/ElementTree.py"
    pyFns := ["Element.append", "Element.insert", "Element._assert_is_element"]
    statement := "append(x) and insert(i, x) with x not an Element raise TypeError and leave the children unchanged, in both twins, for every index that fits Py_ssize_t; the messages are Clinic's and _assert_is_element's."
    source := "_assert_is_element, ElementTree.py:248-252; Clinic's subclass_of check on Element.append/insert", status := .proven
    prop := ``Etree.WritersRefuse, thm := some ``Etree.writersRefuse_proven
    notes := "Smoke-tested on 3.15.2: append(5), insert(0, 5), insert(-7, 'x'), append(Element) in both twins." },
  { id := "textlibs-etree-extend-iter-twins", pyFile := "Modules/_elementtree.c"
    pyFns := ["_elementtree_Element_extend_impl", "Element.extend"]
    statement := "extend leaves the same children in both twins for every iterable."
    source := "the implementation disagreeing with itself (C and Python twins)", status := .refuted
    prop := ``Etree.ExtendTwins, thm := some ``Etree.extendTwins_refuted
    bug := some "textlibs-etree-py-twin-setitem"
    notes := "An iterator that yields two Elements and raises: C materialises it first and appends nothing, the twin has appended both." },
  { id := "textlibs-etree-attrib-no-bad-call", pyFile := "Modules/_elementtree.c"
    pyFns := ["_elementtree_Element_get_impl", "_elementtree_Element_set_impl", "_elementtree_Element_keys_impl",
      "_elementtree_Element_items_impl", "element_get_attrib"]
    statement := "While the attrib slot holds NULL, a dict or a frozendict, Element.get, set, keys and items never raise SystemError."
    source := "invariant: no internal error leaking", status := .proven
    prop := ``Etree.NoBadCall, thm := some ``Etree.noBadCall_proven },
  { id := "textlibs-etree-attrib-invariant", pyFile := "Modules/_elementtree.c"
    pyFns := ["element_attrib_setter", "element_attrib_getter"]
    statement := "Element(tag, attrib), the attrib setter and getter, and set keep the attrib slot NULL, a dict or a frozendict."
    source := "invariant: 3.15's setter and Element() refuse other objects", status := .proven
    prop := ``Etree.AttribInvariant, thm := some ``Etree.attribInvariant_proven
    notes := "element_init is not credited: its keyword-attribute path (get_attrib_from_keywords) is not modelled." },
  { id := "textlibs-etree-copy-shallow", pyFile := "Modules/_elementtree.c"
    pyFns := ["_elementtree_Element___copy___impl", "Element.__copy__", "Element.makeelement"]
    statement := "copy.copy of an element, in either twin, has the original's tag, text, tail and children (the same elements, in order) and shows the original's attributes; the Python twin's copy keeps the class."
    source := "copy module docs: a shallow copy; ElementTree.py:189-194; _elementtree.c:763-797", status := .proven
    prop := ``Etree.CopyShallow, thm := some ``Etree.copyShallow_proven
    notes := "Smoke-tested on 3.15.2: 5k elements per twin, subclasses included. That the C copy shares the attrib dict and drops the class is refuted separately (textlibs-etree-copy-shares-attrib)." },
  { id := "textlibs-etree-fast-path-sound", pyFile := "Modules/_elementtree.c"
    pyFns := ["checkpath", "_elementtree_Element_findall_impl"]
    statement := "Whenever checkpath finds no XPath character, the C fast path of findall gives what ElementPath (the Python twin) gives."
    source := "the implementation disagreeing with itself (C fast path against the twin)", status := .refuted
    prop := ``Etree.FastPathSound, thm := some ``Etree.fastPathSound_refuted
    bug := some "textlibs-etree-elementpath-errors"
    notes := "Counterexample findall('a(b)'): C finds the child, Python raises KeyError. Tags are str in the model; checkpath's bytes and other-type branches are not modelled." },
  { id := "textlibs-etree-attrib-dict", pyFile := "Modules/_elementtree.c"
    pyFns := ["element_get_attrib", "_elementtree_Element_get_impl", "_elementtree_Element_set_impl",
      "_elementtree_Element_keys_impl", "_elementtree_Element_items_impl", "element_attrib_getter",
      "element_attrib_setter"]
    statement := "For str keys and values on an element whose attrib is NULL, a dict or a frozendict: after a successful set(k, v), get(k) is v, get of another key is unchanged, and keys()/items() list the attributes with k set to v in insertion order; set succeeds unless the attrib is a frozendict, where it raises TypeError and changes nothing; the attrib getter returns the stored object and a second call returns the same; items() lists what the getter returns; the setter stores exactly the dict or frozendict it is given."
    source := "docs: Element.get/set/keys/items and attrib; dict semantics", status := .proven
    prop := ``Etree.AttribDict, thm := some ``Etree.attribDict_proven
    notes := "Smoke-tested on 3.15.2 with 20k random elements, frozendict attribs included. Keys are str: a key whose __hash__ or __eq__ raises is out of scope." },
  { id := "textlibs-etree-setstate-attrib", pyFile := "Modules/_elementtree.c"
    pyFns := ["_elementtree_Element___setstate___impl", "element_setstate_from_Python",
      "element_setstate_from_attributes"]
    statement := "Element.__setstate__ keeps the attrib slot NULL, a dict or a frozendict."
    source := "invariant: the setter and Element() enforce it", status := .refuted
    prop := ``Etree.SetstateKeepsAttrib, thm := some ``Etree.setstateKeepsAttrib_refuted
    bug := some "textlibs-etree-setstate-attrib-systemerror" },
  { id := "textlibs-etree-setstate-entry", pyFile := "Modules/_elementtree.c"
    pyFns := ["_elementtree_Element___setstate___impl"]
    statement := "Element.__setstate__ of anything but an exact dict raises TypeError and leaves the element unchanged; a dict holding only tag and attrib stores that attrib."
    source := "_elementtree.c:1176-1188; the pickle protocol", status := .proven
    prop := ``Etree.SetstateEntry, thm := some ``Etree.setstateEntry_proven },
  { id := "textlibs-etree-remove-twins", pyFile := "Modules/_elementtree.c"
    pyFns := ["_elementtree_Element_remove_impl"]
    statement := "For every child __eq__, however it raises or changes the children in place, Element.remove of an Element leaves the same children and raises the same exception class in C and in the Python twin (list.remove)."
    source := "the implementation disagreeing with itself (C and Python twins)", status := .proven
    prop := ``Etree.RemoveTwins, thm := some ``Etree.removeTwins_proven
    notes := "C's post-loop check (extra NULL or i >= length) does what list_ass_slice's clipping does in list.remove. clear() inside __eq__ is out of scope: the twin rebinds _children." },
  { id := "textlibs-etree-remove-twins-py", pyFile := "Lib/xml/etree/ElementTree.py"
    pyFns := ["Element.remove"]
    statement := "The same theorem, credited to the Python twin's remove, which turns every ValueError (one raised by __eq__ included) into ValueError('x not in self')."
    source := "the implementation disagreeing with itself (C and Python twins)", status := .proven
    prop := ``Etree.RemoveTwins, thm := some ``Etree.removeTwins_proven },
  { id := "textlibs-etree-remove-twins-all", pyFile := "Lib/xml/etree/ElementTree.py"
    pyFns := ["Element.remove", "_elementtree_Element_remove_impl"]
    statement := "Element.remove leaves the same children in both twins for every argument, Element or not."
    source := "the implementation disagreeing with itself (C and Python twins)", status := .refuted
    prop := ``Etree.RemoveTwinsAll, thm := some ``Etree.removeTwinsAll_refuted
    bug := some "textlibs-etree-py-twin-setitem"
    notes := "e.remove(5) with a child whose __eq__ is true: C's Clinic refuses 5, the twin's list.remove removes the child before its iselement check runs." },
  { id := "textlibs-etree-copy-independent", pyFile := "Modules/_elementtree.c"
    pyFns := ["_elementtree_Element___copy___impl", "create_new_element"]
    statement := "Setting an attribute on copy.copy(e) leaves e's attributes unchanged."
    source := "the implementation disagreeing with itself (the Python twin's __copy__ makes a new dict)", status := .refuted
    prop := ``Etree.CopyIndependentC, thm := some ``Etree.copyIndependentC_refuted
    bug := some "textlibs-etree-copy-shares-attrib" },
  { id := "textlibs-etree-copy-class", pyFile := "Modules/_elementtree.c"
    pyFns := ["_elementtree_Element___copy___impl", "create_new_element"]
    statement := "copy.copy(e) has e's class."
    source := "the implementation disagreeing with itself (the Python twin uses self.__class__)", status := .refuted
    prop := ``Etree.CopyKeepsClassC, thm := some ``Etree.copyKeepsClassC_refuted
    bug := some "textlibs-etree-copy-shares-attrib" },
  { id := "textlibs-etree-copy-independent-py", pyFile := "Lib/xml/etree/ElementTree.py"
    pyFns := ["Element.__copy__", "Element.makeelement"]
    statement := "In the twin, setting an attribute on copy.copy(e) leaves e's attributes unchanged, and the copy has e's class."
    source := "docs: copy.copy makes a new object", status := .proven
    prop := ``Etree.CopyIndependentPy, thm := some ``Etree.copyIndependentPy_proven
    notes := "The class half is CopyKeepsClassPy, proven by rfl from makeelement's self.__class__." },
  { id := "textlibs-zoneinfo-before-twins", pyFile := "Lib/zoneinfo/_zoneinfo.py", pyFns := []
    statement := "For every TZif type table and transition list (indices validated), C and Python pick the same local-time type before the first transition."
    source := "the implementation disagreeing with itself (C and Python twins)", status := .refuted
    prop := ``Zoneinfo.BeforeTwins, thm := some ``Zoneinfo.beforeTwins_refuted
    bug := some "textlibs-zoneinfo-before-first-transition"
    notes := "Models only the ttinfo_before block of ZoneInfo._load_file and its C twin in load_data (Modules/_zoneinfo.c:1170-1182); credits no row." },
  { id := "textlibs-zoneinfo-before-twins-narrow", pyFile := "Lib/zoneinfo/_zoneinfo.py", pyFns := []
    statement := "They agree when some type is not DST or the first transition names type 0."
    source := "narrows textlibs-zoneinfo-before-twins", status := .proven
    prop := ``Zoneinfo.BeforeTwinsNarrow, thm := some ``Zoneinfo.beforeTwinsNarrow_proven },
  { id := "textlibs-simplequeue-get-twins", pyFile := "Modules/_queuemodule.c", pyFns := []
    statement := "On a non-empty SimpleQueue, whenever the Python twin's get returns the waiting item, so does C's."
    source := "the implementation disagreeing with itself (C and Python twins)", status := .refuted
    prop := ``SQ.GetTwins, thm := some ``SQ.getTwins_refuted
    bug := some "textlibs-simplequeue-get-timeout"
    notes := "Models the non-empty path only (no waiting), so it credits no row." },
  { id := "textlibs-simplequeue-get-tiny-negative", pyFile := "Modules/_queuemodule.c", pyFns := []
    statement := "On a non-empty SimpleQueue, C and the twin give the same result for every finite blocking timeout."
    source := "the implementation disagreeing with itself (C and Python twins)", status := .refuted
    prop := ``SQ.GetTwinsTinyNegative, thm := some ``SQ.getTwinsTinyNegative_refuted
    bug := some "textlibs-simplequeue-get-timeout" },
  { id := "textlibs-simplequeue-get-finite", pyFile := "Modules/_queuemodule.c", pyFns := []
    statement := "They agree for None and for finite timeouts within PyTime_t that are non-negative or at most -1 ns."
    source := "narrows textlibs-simplequeue-get-tiny-negative", status := .refuted
    prop := ``SQ.GetTwinsFinite, thm := some ``SQ.getTwinsFinite_refuted
    bug := some "textlibs-simplequeue-get-timeout-double"
    notes := "C converts a non-int timeout through a double (Python/pytime.c:625-647, 674-684): Fraction(2**63 - 1, 10**9) has exact nanoseconds PyTime_MAX, but the double product is 2^63, so C raises OverflowError where the twin returns the item. The model rounded the exact rational before; it now uses PyLean.Binary64. textlibs-simplequeue-get-int is the part that holds." },
  { id := "textlibs-simplequeue-get-int", pyFile := "Modules/_queuemodule.c", pyFns := []
    statement := "On a non-empty SimpleQueue, C and the twin agree for None and for every int timeout whose nanoseconds fit PyTime_t."
    source := "narrows textlibs-simplequeue-get-finite", status := .proven
    prop := ``SQ.GetTwinsInt, thm := some ``SQ.getTwinsInt_proven
    notes := "Models the non-empty path only (no waiting), so it credits no row." },
  { id := "textlibs-urllib-quote-from-bytes-paths", pyFile := "Lib/urllib/parse.py"
    pyFns := ["quote_from_bytes", "_byte_quoter_factory", "_Quoter.__init__", "_Quoter.__missing__"]
    statement := "For every bytes or bytearray and every str or bytes safe, quote_from_bytes's three paths (all bytes safe: bs.decode(); below 200,000 bytes; chunks of isqrt(len)) all return each byte as itself when it is always safe or in safe's ASCII part, and as %XX otherwise; any other first argument raises TypeError."
    source := "the implementation disagreeing with itself (fast, plain and chunked paths); quote's docstring", status := .proven
    prop := ``Url.QuoteFromBytesPaths, thm := some ``Url.quoteFromBytesPaths_proven
    notes := "_byte_quoter_factory's lru_cache and the _Quoter dict only memoize __missing__, so quoteByte stands for _Quoter(safe).__getitem__." },
  { id := "textlibs-urllib-quote-bytes-round-trip", pyFile := "Lib/urllib/parse.py"
    pyFns := ["quote_from_bytes", "unquote_to_bytes", "_unquote_impl"]
    statement := "unquote_to_bytes(quote_from_bytes(b, safe)) == b for every bytes b and every safe without '%'."
    source := "round trip; docstrings of quote_from_bytes and unquote_to_bytes", status := .proven
    prop := ``Url.QuoteBytesRoundTrip, thm := some ``Url.quoteBytesRoundTrip_proven
    notes := "unquote_to_bytes gets a str, so it runs the UTF-8 encode and the split on b'%'; _unquote_impl is shown equal to a left-to-right scan (joinBits_split)." },
  { id := "textlibs-urllib-quote-round-trip", pyFile := "Lib/urllib/parse.py"
    pyFns := ["quote", "unquote", "_generate_unquoted_parts", "_unquote_impl"]
    statement := "For every str the encoding (None, utf-8, ascii, latin-1) can write, every str or bytes safe and all error handlers, quote %-escapes exactly the bytes of s.encode(encoding) that are neither always safe nor in safe, and when safe has no '%', unquote(quote(s, safe, encoding, errors), encoding, errors2) == s."
    source := "round trip; docstrings of quote and unquote", status := .proven
    prop := ``Url.QuoteStrRoundTrip, thm := some ``Url.quoteStrRoundTrip_proven
    notes := "Uses the UTF-8, ASCII and Latin-1 codecs of PyLean.UnicodeObj; namereplace is out of scope for ascii/latin-1." },
  { id := "textlibs-urllib-quote-plus-round-trip", pyFile := "Lib/urllib/parse.py"
    pyFns := ["quote_plus", "unquote_plus"]
    statement := "For every str the encoding can write, every safe and all error handlers, quote_plus is quote(s, safe) without spaces and quote(s, safe + ' ') with spaces turned to '+', and when safe has neither '%' nor '+', unquote_plus(quote_plus(s, ...), encoding, errors2) == s."
    source := "round trip; docstrings of quote_plus and unquote_plus", status := .proven
    prop := ``Url.QuotePlusRoundTrip, thm := some ``Url.quotePlusRoundTrip_proven },
  { id := "textlibs-urllib-qsl-round-trip", pyFile := "Lib/urllib/parse.py"
    pyFns := ["urlencode", "parse_qsl"]
    statement := "parse_qsl(urlencode(pairs), keep_blank_values=True) == pairs for every list of str pairs without surrogates (as 2-tuples or as a mapping), and for every list of bytes pairs read back from urlencode(pairs).encode('ascii')."
    source := "round trip; docs of urlencode and parse_qsl", status := .proven
    prop := ``Url.QslRoundTrip, thm := some ``Url.qslRoundTrip_proven },
  { id := "textlibs-urllib-split-round-trip", pyFile := "Lib/urllib/parse.py"
    pyFns := ["urlsplit", "_urlsplit", "_splitnetloc", "urlunsplit", "_urlunsplit", "_SplitResultBase.geturl",
      "_coerce_args", "_noop"]
    statement := "For every str URL accepted by urlsplit(url, missing_as_none=True), urlunsplit of the result (keep_empty unspecified or true) and geturl() give back the URL with leading C0/space stripped, tab/CR/LF removed and the scheme lower-cased; the scheme is None only when the URL does not start with an RFC 3986 scheme and ':'; the netloc has no '/', '?', '#', the path no '?', '#', the query no '#'."
    source := "docs of urlunsplit (keep_empty 'allows rebuilding a URL that was parsed with option missing_as_none=True') and urlsplit", status := .proven
    prop := ``Url.SplitRoundTrip, thm := some ``Url.splitRoundTrip_proven
    notes := "allow_fragments=True; the general statement is refuted by textlibs-urllib-split-round-trip-all. unicodedata.normalize and ipaddress.ip_address are quantified oracles." },
  { id := "textlibs-urllib-split-round-trip-all", pyFile := "Lib/urllib/parse.py"
    pyFns := ["urlsplit", "_urlsplit", "_splitnetloc", "urlunsplit", "_urlunsplit", "_SplitResultBase.geturl"]
    statement := "The round trip of textlibs-urllib-split-round-trip holds for every value of allow_fragments."
    source := "docs of urlunsplit (keep_empty) and SplitResult.geturl", status := .refuted
    prop := ``Url.SplitRoundTripAll, thm := some ``Url.splitRoundTripAll_refuted
    bug := some "textlibs-urllib-nofrag-slash"
    notes := "urlsplit('http://h#x', allow_fragments=False) has path '#x' after the netloc, and _urlunsplit inserts '/'." },
  { id := "textlibs-urllib-parse-round-trip", pyFile := "Lib/urllib/parse.py"
    pyFns := ["urlparse", "_urlparse", "_splitparams", "urlunparse", "_ParseResultBase.geturl"]
    statement := "For every str URL accepted by urlparse(url, missing_as_none=True), urlunparse of the result and geturl() give back the URL normalized as for urlsplit, and urlparse's fields are urlsplit's with the path split into path and params."
    source := "docs of urlunparse (keep_empty) and urlparse ('similar to urlsplit(), but additionally splits the path component on path and params')", status := .proven
    prop := ``Url.ParseRoundTrip, thm := some ``Url.parseRoundTrip_proven },
  { id := "textlibs-urllib-defrag-round-trip", pyFile := "Lib/urllib/parse.py"
    pyFns := ["urldefrag", "_DefragResultBase.geturl"]
    statement := "For every str URL accepted by urldefrag(url, missing_as_none=True): without '#' it returns (url, None) and geturl() is url; with '#' the url part has no '#', the fragment is a string, and geturl() is the URL normalized as for urlsplit."
    source := "docs of urldefrag and geturl()", status := .proven
    prop := ``Url.DefragRoundTrip, thm := some ``Url.defragRoundTrip_proven },
  { id := "textlibs-urllib-bracketed-host", pyFile := "Lib/urllib/parse.py"
    pyFns := ["_check_bracketed_netloc", "_check_bracketed_host", "_NetlocResultMixinStr._hostinfo"]
    statement := "Whenever urlsplit (any allow_fragments, any missing_as_none) accepts a str URL whose netloc contains '[', the hostname _hostinfo reads from it passes _check_bracketed_host: an IPv6 address (per ip_address) or an IPvFuture literal."
    source := "the implementation disagreeing with itself: comment at Lib/urllib/parse.py:528-529, the check must mirror _hostinfo", status := .proven
    prop := ``Url.BracketedHostValid, thm := some ``Url.bracketedHostValid_proven },
  { id := "textlibs-urllib-userinfo-brackets", pyFile := "Lib/urllib/parse.py"
    pyFns := ["_check_bracketed_netloc", "_check_bracketed_host"]
    statement := "urlsplit accepts every URL whose ASCII netloc has matched '[' ']' only in the userinfo, before the last '@'."
    source := "comment at Lib/urllib/parse.py:528-529; python/cpython#105704 and #77523", status := .refuted
    prop := ``Url.BracketsOnlyInUserinfo, thm := some ``Url.bracketsOnlyInUserinfo_refuted
    bug := some "textlibs-urllib-userinfo-brackets"
    notes := "Duplicate of the open #77523; refuted with the oracle ip_address('example.com') raising, as CPython does." },
  { id := "textlibs-urllib-netloc-twin", pyFile := "Lib/urllib/parse.py"
    pyFns := ["_NetlocResultMixinBytes._userinfo", "_NetlocResultMixinBytes._hostinfo", "_NetlocResultMixinStr._userinfo",
      "_NetlocResultMixinStr._hostinfo", "_NetlocResultMixinBase.username", "_NetlocResultMixinBase.password",
      "_NetlocResultMixinBase.hostname"]
    statement := "For every netloc that is a bytes value (code points below 256) or None, the bytes result classes (splitting bytes with b'@', b':', b'[', b']') give the same username, password and port as the str classes, and for an ASCII netloc the same hostname (bytes.lower() against str.lower())."
    source := "the implementation disagreeing with itself: the twin mixins at Lib/urllib/parse.py:212-277", status := .proven
    prop := ``Url.NetlocTwin, thm := some ``Url.netlocTwin_proven
    notes := "The bytes mixin is modelled on List UInt8 with its own partition/rpartition (UrlModel.bpart, brpart); the twin needs the injectivity of the byte conversion." },
  { id := "textlibs-urllib-netloc-attrs", pyFile := "Lib/urllib/parse.py"
    pyFns := ["_NetlocResultMixinStr._userinfo", "_NetlocResultMixinStr._hostinfo", "_NetlocResultMixinBase.username",
      "_NetlocResultMixinBase.password", "_NetlocResultMixinBase.hostname"]
    statement := "For every str result and netloc: username/password come from the text before the last '@' (cut at its first ':', None without '@' or ':'); _hostinfo reads the text after the last '@' (host before the first ':', or between the first '[' and the next ']', port after the ':' that follows, empty port None); hostname is None for an empty host and otherwise lower-cases the part before the first '%' and keeps the zone."
    source := "docs of urlsplit (username, password, hostname attributes; the zone comment at Lib/urllib/parse.py:191-192); RFC 3986 section 3.2", status := .proven
    prop := ``Url.NetlocAttrSpec, thm := some ``Url.netlocAttrSpec_proven },
  { id := "textlibs-urllib-port", pyFile := "Lib/urllib/parse.py"
    pyFns := ["_NetlocResultMixinBase.port"]
    statement := "For every str or bytes result (a bytes netloc below 256): a port is in 0-65535, every error is ValueError, a netloc host:digits (no '@', '[', ':' in the host, at most 4300 ASCII digits) gives int(digits) or the range error, and a netloc without '@', '[', ':' has no port."
    source := "docs of urlsplit ('Port number as integer, if present'; invalid port raises ValueError)", status := .proven
    prop := ``Url.PortSpec, thm := some ``Url.portSpec_proven },
  { id := "textlibs-urllib-bytes-twin", pyFile := "Lib/urllib/parse.py"
    pyFns := ["_decode_args", "_encode_result", "_ResultMixinStr.encode", "_ResultMixinBytes.decode"]
    statement := "For every ASCII bytes URL, every allow_fragments and missing_as_none, urlsplit(b) == urlsplit(b.decode()).encode('ascii') (errors included, _keep_empty kept), and urlsplit(b).decode('ascii') == urlsplit(b.decode())."
    source := "the implementation disagreeing with itself (bytes path against str path); docs 'Parsing ASCII Encoded Bytes'", status := .proven
    prop := ``Url.BytesTwin, thm := some ``Url.bytesTwin_proven },
  { id := "textlibs-urllib-nfkc-check", pyFile := "Lib/urllib/parse.py"
    pyFns := ["_checknetloc"]
    statement := "For every URL whose netloc has no brackets and every NFKC oracle, urlsplit accepts it exactly when the netloc is ASCII, or its NFKC form without '@:#?' is unchanged or contains none of '/?#@:'."
    source := "docs of urlsplit (characters that decompose under NFKC into / ? # @ : raise ValueError)", status := .proven
    prop := ``Url.NfkcCheck, thm := some ``Url.nfkcCheck_proven
    notes := "unicodedata.normalize('NFKC', _) is the quantified oracle nfkc." },
  { id := "textlibs-urllib-legacy-split", pyFile := "Lib/urllib/parse.py"
    pyFns := ["_splituser", "_splitpasswd", "_splitquery", "_splittag", "_splitvalue", "_splitattr", "_splitport",
      "_splitnport"]
    statement := "For every str, _splituser/_splitquery/_splittag cut at the last '@'/'?'/'#', _splitpasswd/_splitvalue at the first ':'/'=', _splitattr at every ';', losing nothing; _splitport cuts at the last ':' exactly when only ASCII digits follow (None for none) and otherwise returns (host, None); _splitnport returns (host, defport) without ':' or with an empty port, (host, int(port)) for ASCII digits (ValueError beyond the 4300-digit int limit), and (host, None) otherwise."
    source := "docstrings of the helpers (e.g. splituser('user[:passwd]@host[:port]') --> 'user[:passwd]', 'host[:port]'; _splitnport's three return rules); docs of the int/str digit limit", status := .proven
    prop := ``Url.LegacySplit, thm := some ``Url.legacySplit_proven },
  { id := "textlibs-urllib-type-host-split", pyFile := "Lib/urllib/parse.py"
    pyFns := ["_splittype", "_splithost"]
    statement := "For every str: _splittype returns the lower-cased text before the first ':' when it is non-empty and has no '/', and (None, url) otherwise; _splithost returns, for a URL starting '//', the text up to the next '/', '#' or '?' and the rest (with '/' put before a rest starting '#' or '?'), and (None, url) otherwise."
    source := "docstrings (splittype('type:opaquestring') --> 'type', 'opaquestring'; splithost('//host[:port]/path') --> 'host[:port]', '/path') and the regular expressions at Lib/urllib/parse.py:1248, :1269", status := .proven
    prop := ``Url.TypeHostSplit, thm := some ``Url.typeHostSplit_proven },
  { id := "textlibs-urllib-quote-spec", pyFile := "Lib/urllib/parse.py"
    pyFns := ["quote", "quote_plus", "quote_from_bytes", "_Quoter.__init__", "_Quoter.__missing__", "_byte_quoter_factory"]
    statement := "For every bytes/bytearray and str-or-bytes safe, quote_from_bytes (all three paths), quote and quote_plus write a byte as itself when it is one of the 66 always-safe characters or in safe's ASCII part, and otherwise as '%' and two upper-case hex digits; quote_plus on bytes adds b' ' to safe and turns spaces into '+'; quote on bytes refuses encoding, then errors, with TypeError; on a non-empty str, a character the encoding cannot write raises UnicodeEncodeError under errors None/'strict', and errors='ignore' drops it for ascii/latin-1."
    source := "docstrings of quote, quote_plus, quote_from_bytes; RFC 3986 section 2.1 (uppercase hex digits)", status := .proven
    prop := ``Url.QuoteSpec, thm := some ``Url.quoteSpec_proven
    notes := "_ALWAYS_SAFE and the hex digits are written out as literals (UrlSpecQuote.alwaysSafeSet, hexUpper); _byte_quoter_factory's lru_cache and the _Quoter dict only memoize __missing__." },
  { id := "textlibs-urllib-unquote-spec", pyFile := "Lib/urllib/parse.py"
    pyFns := ["unquote", "unquote_to_bytes", "_unquote_impl", "_generate_unquoted_parts"]
    statement := "For every input, %XX escapes are read left to right (a '%' without two hex digits kept literally); unquote on an ASCII str is the input without '%' and otherwise the scanned bytes decoded with encoding/errors; a non-ASCII character is kept between the unquoted text on its two sides; unquote on bytes decodes the scanned bytes and refuses encoding=None; unquote_to_bytes scans bytes and the UTF-8 of a str, raises UnicodeEncodeError on a lone surrogate, AttributeError on None, and TypeError on a bytearray with '%'."
    source := "docstrings of unquote and unquote_to_bytes; docs of unquote; the comment at Lib/urllib/parse.py:796-797", status := .proven
    prop := ``Url.UnquoteSpec, thm := some ``Url.unquoteSpec_proven },
  { id := "textlibs-urllib-brackets", pyFile := "Lib/urllib/parse.py"
    pyFns := ["_check_bracketed_netloc", "_check_bracketed_host"]
    statement := "_check_bracketed_host accepts exactly an IPvFuture literal per the regex of :548 (starting v/V) or an IPv6 address per ip_address (otherwise), and raises 'IPvFuture address is invalid', 'An IPv4 address cannot be in brackets' or ip_address's error; _check_bracketed_netloc accepts exactly a host part after the last '@' that starts with '[' when it has one, has only a ':' port after the ']', and holds an accepted host, and raises 'Invalid IPv6 URL' for data before '[' or between ']' and ':'."
    source := "comments at Lib/urllib/parse.py:528-529, :544-545 (RFC 3986 IP-literal); docs of urlsplit (invalid IPv6/IPvFuture brackets raise ValueError)", status := .proven
    prop := ``Url.BracketSpec, thm := some ``Url.bracketSpec_proven
    notes := "ipaddress.ip_address is the quantified oracle ipk." },
  { id := "textlibs-urllib-splitparams", pyFile := "Lib/urllib/parse.py"
    pyFns := ["_splitparams"]
    statement := "For every path and both values of missing_as_none, _splitparams cuts at the first ';' after the last '/' (None or '' without one), at the first ';' when there is no '/', and returns url[:-1], url with neither."
    source := "docs of urlparse (parameters of the last path element); RFC 2396 section 3.3", status := .proven
    prop := ``Url.SplitparamsSpec, thm := some ``Url.splitparamsSpec_proven },
  { id := "textlibs-urllib-split-spec", pyFile := "Lib/urllib/parse.py"
    pyFns := ["urlsplit", "_urlsplit", "urlparse", "_urlparse", "urldefrag"]
    statement := "For every str URL, scheme default (None or str), allow_fragments and missing_as_none: urlsplit, urlparse and (for a URL with '#') urldefrag succeed exactly when the netloc is accepted (no netloc, or both brackets or neither, an accepted bracketed host, not the NFKC rejection) and then return their documented fields (scheme lower-cased or the stripped default, params split for uses_params schemes, '' for missing parts unless missing_as_none); one kind of bracket raises 'Invalid IPv6 URL' and every other refusal is the failing check's ValueError; urldefrag returns (url, None or '') without '#'."
    source := "docs of urlsplit (ValueError for invalid brackets and NFKC netlocs; scheme default; missing_as_none), urlparse and urldefrag", status := .proven
    prop := ``Url.UrlsplitSpec, thm := some ``Url.urlsplitSpec_proven
    notes := "unicodedata.normalize and ipaddress.ip_address are quantified oracles; the bracket and NFKC checks are pinned by textlibs-urllib-brackets and textlibs-urllib-nfkc-check." },
  { id := "textlibs-urllib-unsplit-spec", pyFile := "Lib/urllib/parse.py"
    pyFns := ["urlunsplit", "urlunparse", "_urlunsplit"]
    statement := "For every str components and every keep_empty and _keep_empty: keep_empty=True on a missing_as_none=False result raises 'Cannot distinguish ...'; a true keep_empty joins every non-None component, a false one first drops false components (keeping '' as netloc for uses_netloc schemes with an empty or '/'-path); _urlunsplit writes 'scheme:', '//netloc' with '/' before a relative path, '//' before a '//'-path without netloc, '?query', '#fragment', and urlsplit reads '////p' back as netloc '' and path '//p'."
    source := "docstrings of urlunsplit and urlunparse; docs of keep_empty; RFC 3986 section 3.3", status := .proven
    prop := ``Url.UnsplitSpec, thm := some ``Url.unsplitSpec_proven },
  { id := "textlibs-urllib-defrag-geturl", pyFile := "Lib/urllib/parse.py"
    pyFns := ["_DefragResultBase.geturl"]
    statement := "For every DefragResult or DefragResultBytes and every _keep_empty, geturl() is url + '#' + fragment when the fragment is non-empty, or empty and not None with _keep_empty true, and url otherwise."
    source := "docs of DefragResult.geturl() and urldefrag", status := .proven
    prop := ``Url.DefragGeturlSpec, thm := some ``Url.defragGeturlSpec_proven },
  { id := "textlibs-urllib-coerce", pyFile := "Lib/urllib/parse.py"
    pyFns := ["_coerce_args", "_decode_args"]
    statement := "For every argument list, _coerce_args raises TypeError('Cannot mix str and non-str arguments') when a true str and a true non-str are present; otherwise returns str arguments unchanged, or decodes bytes arguments with ASCII (UnicodeDecodeError for a byte from 128); through urlsplit, non-ASCII bytes raise UnicodeDecodeError and a str URL with a bytes scheme raises the TypeError."
    source := "docs ('Attempting to mix str data with bytes or bytearray ... will raise TypeError, while ... non-ASCII byte values will trigger UnicodeDecodeError')", status := .proven
    prop := ``Url.CoerceSpec, thm := some ``Url.coerceSpec_proven },
  { id := "textlibs-urllib-result-codec", pyFile := "Lib/urllib/parse.py"
    pyFns := ["_ResultMixinStr.encode", "_ResultMixinBytes.decode"]
    statement := "For every result and codec (utf-8, ascii, latin-1): when the codec can write every field, encode (any handler) encodes each non-None field and copies _keep_empty, and decode with the same codec (any handler) gives the result back; encode(errors='strict') raises UnicodeEncodeError on a character the codec cannot write; decode('ascii') raises UnicodeDecodeError on a byte from 128."
    source := "docs of the result objects' encode() and decode(); round trip", status := .proven
    prop := ``Url.ResCodecSpec, thm := some ``Url.resCodecSpec_proven },
  { id := "textlibs-urllib-qsl-spec", pyFile := "Lib/urllib/parse.py"
    pyFns := ["parse_qsl"]
    statement := "For every query and option of parse_qsl: a separator that is not a non-empty str or bytes raises ValueError; None gives []; max_num_fields below the field count raises 'Max number of fields exceeded' and otherwise changes nothing; with a one-character separator fields compose (a + sep + b), and one field gives the unquoted name/value around its first '=' (dropped when the value is empty without keep_blank_values), or without '=' raises ValueError under strict_parsing, gives (field, '') under keep_blank_values, and is dropped otherwise."
    source := "docstring of parse_qsl (keep_blank_values, strict_parsing, max_num_fields, separator)", status := .proven
    prop := ``Url.QslSpec, thm := some ``Url.qslSpec_proven },
  { id := "textlibs-urllib-urlencode-spec", pyFile := "Lib/urllib/parse.py"
    pyFns := ["urlencode"]
    statement := "For every query and option of urlencode: an object without len and a sequence whose first element is not a tuple raise TypeError('not a valid non-string sequence or mapping object'); a mapping encodes as its items; keys and values go through quote_via (quote_plus or quote), bytes without encoding/errors, other objects as str(v); without doseq pairs give quote_via(k) + '=' + quote_via(v) joined by '&'; with doseq the result is that of the pairs expanded one per element (a key whose value is an empty sequence is still quoted, and its error raised)."
    source := "docstring of urlencode (doseq; 'encoding and errors only if a component is a str')", status := .proven
    prop := ``Url.UrlencodeSpec, thm := some ``Url.urlencodeSpec_proven },
  { id := "textlibs-urllib-parse-bytes-twin", pyFile := "Lib/urllib/parse.py"
    pyFns := ["urlparse", "urldefrag"]
    statement := "For every ASCII bytes URL, every allow_fragments and missing_as_none, urlparse and urldefrag on it give what they give on the decoded str as a bytes result (same fields, _keep_empty kept), errors included."
    source := "the implementation disagreeing with itself (bytes path against str path); docs 'Parsing ASCII Encoded Bytes'", status := .proven
    prop := ``Url.ParseBytesTwin, thm := some ``Url.parseBytesTwin_proven },
  { id := "textlibs-toml-decode-error-coords", pyFile := "Lib/tomllib/_parser.py"
    pyFns := ["TOMLDecodeError.__init__"]
    statement := "TOMLDecodeError(msg, doc, pos) with str msg and doc and int pos: for 0 <= pos <= len(doc), lineno and colno are the 1-based line and column of pos (counted from the last newline before pos) and str(e) is 'msg (at line L, column C)' or 'msg (at end of document)' when pos == len(doc); for every int pos it does not raise; any other call warns (DeprecationWarning, raised when warnings are errors) and passes the non-default arguments in order to ValueError.__init__."
    source := "docs of TOMLDecodeError (lineno: 'The line corresponding to pos', colno: 'The column corresponding to pos'; free-form arguments deprecated)", status := .proven
    prop := ``Toml.TdeCoords, thm := some ``Toml.tdeCoords_proven },
  { id := "textlibs-toml-basic-str", pyFile := "Lib/tomllib/_parser.py"
    pyFns := ["parse_value", "parse_one_line_basic_str", "parse_basic_str", "parse_basic_str_escape",
      "parse_hex_char", "is_unicode_scalar_value"]
    statement := "For every list of characters each written as itself (not '\"', '\\' or a control character other than tab) or with any escape TOML 1.1 allows for it (\\b \\t \\n \\f \\r \\e \\\" \\\\, \\xHH below 256, \\uHHHH and \\UHHHHHHHH for Unicode scalar values, either case), parse_value on the quoted text, with at least six frames left below it, returns that str and the position after the closing quote; a \\u or \\U escape of a surrogate or of a value above U+10FFFF raises TOMLDecodeError 'Escaped character is not a Unicode scalar value'; a raw control character other than tab raises 'Illegal character'."
    source := "docs ('parsing TOML 1.1.0'); TOML 1.1 spec, String", status := .proven
    prop := ``Toml.BasicStrRoundTrip, thm := some ``Toml.basicStrRoundTrip_proven },
  { id := "textlibs-toml-literal-str", pyFile := "Lib/tomllib/_parser.py"
    pyFns := ["parse_value", "parse_literal_str", "skip_until"]
    statement := "For every str without \"'\" and without control characters other than tab, parse_value on its single-quoted form (with at least three frames left below it) returns it unchanged; a control character other than tab before the closing quote raises TOMLDecodeError 'Found invalid character' at that character; with no closing quote it raises 'Expected \"'\"' at the end of the document."
    source := "docs ('parsing TOML 1.1.0'); TOML 1.1 spec, literal strings", status := .proven
    prop := ``Toml.LiteralStrSpec, thm := some ``Toml.literalStrSpec_proven }
,
  { id := "textlibs-toml-keys", pyFile := "Lib/tomllib/_parser.py"
    pyFns := ["parse_key", "parse_key_part", "skip_chars", "parse_one_line_basic_str", "parse_literal_str"]
    statement := "For every dotted key whose parts are each bare (non-empty, A-Za-z0-9_-), literal or basic (any escapes), with spaces or tabs around the dots and after it, and followed by text that does not continue it, parse_key returns the tuple of parts and the position after the trailing whitespace when the key has at most MAX_KEY_PARTS parts or only one, and raises RecursionError 'TOML key has more than the allowed N parts' otherwise."
    source := "docs ('parsing TOML 1.1.0'); TOML 1.1 spec, Keys; comment at _parser.py:32-36 on MAX_KEY_PARTS", status := .proven
    prop := ``Toml.KeySpec, thm := some ``Toml.keySpec_proven
    notes := "A one-part key is never checked against MAX_KEY_PARTS (the check is in the loop), so MAX_KEY_PARTS = 0 still accepts 'a = 1'." }
,
  { id := "textlibs-toml-numbers", pyFile := "Lib/tomllib/_parser.py"
    pyFns := ["parse_value", "make_safe_parse_float", "match_to_number"]
    statement := "For every number token TOML 1.1 allows (decimal integer without leading zero, 0x/0o/0b integer with leading zeros and either case, float with fraction and/or exponent, inf/nan with optional sign; single underscores between digits), followed by nothing, whitespace, a newline, ',', ']', '}' or '#', parse_value, with the frames match_to_number and parse_float need left below it, returns the position after it and: a decimal integer's signed value, or int()'s ValueError when it has more digits (not counting underscores) than sys.get_int_max_str_digits() allows; a prefixed integer's value with no limit; for floats, what parse_float returns when called with exactly the token's text, its exception, or ValueError 'parse_float must not return dicts or lists' when it returns a dict or list and is not float."
    source := "docs of load/loads (parse_float 'will be called with the string of every TOML float'; 'must not return a dict or a list, else a ValueError is raised'; Integers: int max str digits); TOML 1.1 spec, Integer and Float", status := .proven
    prop := ``Toml.NumberSpec, thm := some ``Toml.numberSpec_proven
    notes := "RE_NUMBER, RE_DATETIME and RE_LOCALTIME are hand-written matchers; the theorem shows the date patterns never match a number token. parse_float is modelled as a function of its argument." }
,
  { id := "textlibs-toml-datetimes", pyFile := "Lib/tomllib/_re.py"
    pyFns := ["match_to_datetime", "cached_tz", "match_to_localtime"]
    statement := "For every YYYY-MM-DD (month 01-12, day 01-31), optionally followed by T, t or a space, HH:MM with optional :SS and optional fraction, and an optional Z/z or +-HH:MM offset, followed by what may end a value, parse_value (with at least two frames left below it) returns datetime.date, or datetime.datetime with seconds defaulting to 0, microseconds the first six fraction digits (truncated, zero-padded) and tzinfo None, UTC or the signed offset, when the date exists (year >= 1, day within the month), and raises TOMLDecodeError 'Invalid date or datetime' at the token otherwise; every HH:MM[:SS[.frac]] local time gives the corresponding datetime.time."
    source := "docs conversion table (offset/local date-time, local date, local time); TOML 1.1 spec, Offset Date-Time ('additional precision must be truncated, not rounded'), seconds optional in 1.1", status := .proven
    prop := ``Toml.DatetimeSpec, thm := some ``Toml.datetimeSpec_proven
    notes := "Also exercises parse_value's date branches. datetime.date/datetime/time and timezone are modelled by their range checks; lru_cache of cached_tz only memoizes, and timezone(timedelta(0)) is timezone.utc, so an offset is a number of minutes." }
,
  { id := "textlibs-toml-table-rules", pyFile := "Lib/tomllib/_parser.py"
    pyFns := ["loads", "create_dict_rule", "create_list_rule", "Flags.__init__", "Flags.set", "Flags.is_",
      "Flags.unset_all", "NestedDict.__init__", "NestedDict.get_or_create_nest", "NestedDict.append_nest_to_list",
      "Output.__init__"]
    statement := "For every dotted header key K (bare, literal or basic parts, at most MAX_KEY_PARTS - 1 of them), bare key x and at least ten frames left when loads is called: loads('[K]\\n[K]') raises TOMLDecodeError 'Cannot declare K twice'; loads('[[K]]\\n[[K]]') gives K = [{}, {}]; loads('[K]\\n[[K]]') raises 'Cannot overwrite a value'; loads('[[K]]\\n[K]') raises 'Cannot declare K twice'; loads('[K.x]\\n[K]') gives K = {x = {}}; loads('[[K]]\\n[K.x]\\n[[K]]\\n[K.x]') gives K = [{x = {}}, {x = {}}]; each error at the position after the second key."
    source := "docs ('parsing TOML 1.1.0'); TOML 1.1 spec, Table ('you cannot define a table more than once', super-tables after sub-tables are valid) and Array of Tables", status := .proven
    prop := ``Toml.TableRules, thm := some ``Toml.tableRules_proven
    notes := "The last document needs unset_all (the old element's flags are dropped) and get_or_create_nest's walk into the last element of a list. Pending flags, recursive flags and the errors of the rules are in the entries below." }
,
  { id := "textlibs-toml-load", pyFile := "Lib/tomllib/_parser.py"
    pyFns := ["load"]
    statement := "For every text of Unicode scalar values, load() of a binary file holding its UTF-8 encoding equals loads() of the text called one frame deeper (and raises RecursionError with no frame left); bytes that are not valid UTF-8 raise the decoder's UnicodeDecodeError; a file opened in text mode (read() returns str) and an AttributeError from a decode() method both raise TypeError 'File must be opened in binary mode, ...'; an exception from fp.read() propagates."
    source := "docs of load ('The first argument should be a readable and binary file object'); load against loads", status := .proven
    prop := ``Toml.LoadSpec, thm := some ``Toml.loadSpec_proven
    notes := "Uses the UTF-8 decoder of PyLean.UnicodeObj and its round trip (utf8RoundTrip_proven)." }
,
  { id := "textlibs-toml-arrays-inline-tables", pyFile := "Lib/tomllib/_parser.py"
    pyFns := ["parse_array", "parse_inline_table", "skip_comment", "skip_comments_and_array_ws",
      "parse_key_value_pair", "parse_value"]
    statement := "For every value built from basic strings and booleans by arrays and inline tables (distinct one-part keys, bare, literal or basic; spaces or tabs around '='), with any whitespace, newlines and comments after '[' or '{', around each ',' and before ']' or '}', and an optional trailing comma, parse_value (with the fuel loads gives it) returns the nested lists and dicts in order and the position after the value, when at least 3 * depth + 10 frames are left below it (each array level takes two frames, each inline table three)."
    source := "docs ('parsing TOML 1.1.0'; What's New: newlines and trailing commas in inline tables); TOML 1.1 spec, Array and Inline Table", status := .proven
    prop := ``Toml.ArrayTableSpec, thm := some ``Toml.arrayTableSpec_proven
    notes := "skip_comments_and_array_ws is shown to skip exactly a run of whitespace, newlines and comments (skipCaw_fill); inline tables run Flags.is_, Flags.set and get_or_create_nest(access_lists=False) on their local state." }
,
  { id := "textlibs-toml-document", pyFile := "Lib/tomllib/_parser.py"
    pyFns := ["loads", "key_value_rule", "parse_key_value_pair"]
    statement := "For every document of 'key = value' lines joined by newlines (one-part keys written bare, literal or basic, all distinct; spaces or tabs around '='; values built from basic strings and booleans by arrays and inline tables, with comments and newlines inside them), loads, called with at least four frames left and 3 * depth + 14 for every value, returns the dict of the pairs in insertion order."
    source := "docs ('parsing TOML 1.1.0'; Tables/dicts: 'loads dictionary entries in the order they appear'); TOML 1.1 spec, Key/Value Pair", status := .proven
    prop := ``Toml.DocRoundTrip, thm := some ``Toml.docRoundTrip_proven }
,
  { id := "textlibs-toml-multiline-basic", pyFile := "Lib/tomllib/_parser.py"
    pyFns := ["parse_multiline_str", "parse_basic_str_escape_multiline", "parse_basic_str", "parse_basic_str_escape"]
    statement := "For every list of pieces of a multi-line basic string (characters written raw, newlines included, or with any escape basic strings allow; line-ending backslashes, which drop the newline and the whitespace after them; one or two raw quotes followed by another piece), optionally preceded by a newline right after the opening triple quote (trimmed) and followed by up to two quotes before the closing triple quote (kept), parse_value, with at least six frames left below it, returns the text and the position after the closing quotes."
    source := "docs ('parsing TOML 1.1.0'); TOML 1.1 spec, multi-line basic strings ('A newline immediately following the opening delimiter will be trimmed', line ending backslash, 1 or 2 quotes next to the delimiters)", status := .proven
    prop := ``Toml.MultilineBasicSpec, thm := some ``Toml.multilineBasicSpec_proven
    notes := "The literal branch of parse_multiline_str (triple apostrophes) is textlibs-toml-multiline-literal." }
,
  { id := "textlibs-toml-dotted-then-header", pyFile := "Lib/tomllib/_parser.py"
    pyFns := ["Flags.add_pending", "Flags.finalize_pending", "key_value_rule"]
    statement := "For every dotted key K (bare, literal or basic parts, at most MAX_KEY_PARTS - 1 of them), bare key x and at least twelve frames left, loads('K.x=true\\n[K]') raises TOMLDecodeError 'Cannot declare K twice' at the position after the header's key: the tables a dotted key defines are recorded as pending and become explicit at the next header."
    source := "TOML 1.1 spec, Table ('Since tables cannot be defined more than once, redefining such tables using a [table] header is not allowed'); comment at _parser.py:427-429", status := .proven
    prop := ``Toml.DottedThenHeader, thm := some ``Toml.dottedThenHeader_proven }
,
  -- Lib/email/_header_value_parser.py: TextLibs/EmailBase.lean (tree, str, value),
  -- EmailLex.lean, EmailAddr.lean, EmailMime.lean, EmailHeaders.lean (the get_*/parse_*
  -- parsers, with _ew.decode as a parameter); properties in EmailUnstruct.lean, EmailRefute.lean.
  { id := "textlibs-email-unstructured", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["get_unstructured", "get_fws", "TokenList.__str__", "TokenList.value",
      "WhiteSpaceTerminal.value", "ValueTerminal.value"]
    statement := "For every header value, get_unstructured returns (never raises, never loops: at most one iteration per character) whatever _ew.decode returns, if it raises only ValueError or KeyError; and when _ew.decode rejects every encoded word, str() of the result is the value and .value is the value with each run of whitespace that starts with a space or tab (plus the str.isspace characters after it) replaced by one space."
    source := "module docstring (:35-49: whitespace tokens have value ' ', str() does not collapse whitespace runs); comment at :1182-1187 (the =? split must not loop); invariant: no exception", status := .proven
    prop := ``PyLean.TextLibs.Email.UnstructuredSpec, thm := some ``PyLean.TextLibs.Email.unstructuredSpec_proven
    notes := "_ew.decode (Lib/email/_encoded_words.py) is a parameter. The termination part needs the regex rfc2047_matcher (hand-written as rfcSearch): a word starting with =? that it matches has a ?= after the =?, so get_encoded_word did not raise its plain HeaderParseError there. Encoded words that decode are not covered by the str/value part." }
,
  { id := "textlibs-email-msgid-no-fold-literal-space", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["parse_message_id", "get_msg_id", "get_no_fold_literal", "_get_ptext_to_endchars"]
    statement := "For every header value, parse_message_id returns a token list and raises nothing (it turns the HeaderParseError of get_msg_id into a defect)."
    source := "Lib/email/headerregistry.py:169-174 ('The parser should not, insofar as practical, raise any errors'); :2182-2189", status := .refuted
    prop := ``PyLean.TextLibs.Email.MessageIdNoRaise, thm := some ``PyLean.TextLibs.Email.messageIdNoRaise_refuted
    bug := some "textlibs-email-msgid-no-fold-literal-space"
    notes := "'<a@[ x]>': get_no_fold_literal calls get_dtext on ' x]>', and _get_ptext_to_endchars reads the unbound pos for a value starting with a space (messageId_unbound). The gh-134152 fix covered only the empty value." }
,
  { id := "textlibs-email-msgids-no-fold-literal-space", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["parse_message_ids"]
    statement := "For every header value, parse_message_ids returns a token list and raises nothing (it turns the HeaderParseError of get_msg_id into a defect and keeps the rest as an InvalidMessageID)."
    source := "Lib/email/headerregistry.py:169-174; :2213-2221", status := .refuted
    prop := ``PyLean.TextLibs.Email.MessageIdsNoRaise, thm := some ``PyLean.TextLibs.Email.messageIdsNoRaise_refuted
    bug := some "textlibs-email-msgid-no-fold-literal-space"
    notes := "The same '<a@[ x]>' raises UnboundLocalError from parse_message_ids (References, In-Reply-To)." }
,
  { id := "textlibs-email-param-extended-marker-at-end", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["parse_content_type_header", "parse_mime_parameters", "get_parameter"]
    statement := "For every header value, parse_content_type_header returns a token list and raises nothing (parse_mime_parameters keeps an unparsable parameter as an invalid one)."
    source := "Lib/email/headerregistry.py:169-174; :2650-2671", status := .refuted
    prop := ``PyLean.TextLibs.Email.ContentHeadersNoRaise, thm := some ``PyLean.TextLibs.Email.contentHeadersNoRaise_refuted
    bug := some "textlibs-email-param-extended-marker-at-end"
    notes := "'text/plain; a*' raises IndexError at :2525 (contentType_star). Duplicate of python/cpython#151857 (open)." }
,
  { id := "textlibs-email-disposition-extended-marker-at-end", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["parse_content_disposition_header"]
    statement := "For every header value, parse_content_disposition_header returns a token list and raises nothing."
    source := "Lib/email/headerregistry.py:169-174; :2785-2786 (parameters go to parse_mime_parameters)", status := .refuted
    prop := ``PyLean.TextLibs.Email.ContentDispositionNoRaise, thm := some ``PyLean.TextLibs.Email.contentDispositionNoRaise_refuted
    bug := some "textlibs-email-param-extended-marker-at-end"
    notes := "'attachment; filename*' raises IndexError at :2525 (contentDisposition_star). Duplicate of python/cpython#151857 (open)." }
,
  { id := "textlibs-email-section-nondecimal-digit", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["get_section"]
    statement := "For every value, get_section returns a Section or raises HeaderParseError, the only exception get_parameter catches around it."
    source := "invariant: the caller's try/except at :2513-2518", status := .refuted
    prop := ``PyLean.TextLibs.Email.SectionOnlyHpe, thm := some ``PyLean.TextLibs.Email.sectionOnlyHpe_refuted
    bug := some "textlibs-email-section-nondecimal-digit"
    notes := "'*²': isdigit() accepts '²' and int() rejects it (section_superscript; contentType_superscript shows the ValueError leaving parse_content_type_header). int() is modelled for str.isdigit strings with the max-str-digits limit (pyInt). Duplicate of python/cpython#87112 (open)." }
,
  { id := "textlibs-email-mime-version-nondecimal-digit", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["parse_mime_version"]
    statement := "For every header value, parse_mime_version returns a MIMEVersion token list and raises nothing (non-numbers become defects)."
    source := "Lib/email/headerregistry.py:169-174; the defect branches at :2253-2256, :2284-2287", status := .refuted
    prop := ``PyLean.TextLibs.Email.MimeVersionNoRaise, thm := some ``PyLean.TextLibs.Email.mimeVersionNoRaise_refuted
    bug := some "textlibs-email-mime-version-nondecimal-digit"
    notes := "'²' raises ValueError from int() (mimeVersion_superscript). Duplicate of python/cpython#158708 (closed in a batch, not on the merits)." }
,
  { id := "textlibs-email-display-name-only-cfws", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["DisplayName.display_name"]
    statement := "For every value get_display_name parses, display_name of the resulting DisplayName is a string (raises nothing)."
    source := "Lib/email/headerregistry.py:169-174 and :343-347 (address headers read display_name of every group and mailbox)", status := .refuted
    prop := ``PyLean.TextLibs.Email.DisplayNameTotal, thm := some ``PyLean.TextLibs.Email.displayNameTotal_refuted
    bug := some "textlibs-email-display-name-only-cfws"
    notes := "'(c)': the phrase is one CFWS token; display_name pops it and reads res[-1] of an empty list (displayName_comment). Duplicate of python/cpython#151857 (open)." }
,
  { id := "textlibs-email-display-name-value-only-cfws", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["DisplayName.value"]
    statement := "For every value get_display_name parses, value of the resulting DisplayName is a string (raises nothing)."
    source := "Lib/email/headerregistry.py:169-174; DisplayName.value :604-624", status := .refuted
    prop := ``PyLean.TextLibs.Email.DisplayNameValueTotal, thm := some ``PyLean.TextLibs.Email.displayNameValueTotal_refuted
    bug := some "textlibs-email-display-name-only-cfws"
    notes := "'(c)': the phrase has a defect, so value takes the quoting branch and calls display_name, which raises IndexError." }
,
  { id := "textlibs-email-quoted-string-reparse", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["get_quoted_string", "get_bare_quoted_string", "BareQuotedString.__str__", "quote_string",
      "make_quoted_pairs"]
    statement := "For every value get_quoted_string parses (and every _ew.decode that raises only ValueError/KeyError), parsing str() of the result again gives a whole quoted string with the same value."
    source := "module docstring :46-49 (str() is 'a canonical representation of the RFC-compliant form ... including minimal use of quoted pair quoting')", status := .refuted
    prop := ``PyLean.TextLibs.Email.QuotedStringCanonical, thm := some ``PyLean.TextLibs.Email.quotedStringCanonical_refuted
    bug := some "textlibs-email-quoted-string-reparse"
    notes := "'\"\\\\=?utf-8?q?a?=\"' has value '=?utf-8?q?a?=' (the quoted pair hides the encoded word); str() drops the backslash and the reparse decodes it to 'a' (quotedString_reparse), with _ew.decode answering as CPython's does on that word." }
,
  { id := "textlibs-email-quoting-round-trip", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["make_quoted_pairs", "make_parenthesis_pairs", "quote_string", "get_bare_quoted_string",
      "get_qcontent", "_get_ptext_to_endchars", "get_comment", "get_qp_ctext", "get_fws",
      "BareQuotedString.__str__", "BareQuotedString.value", "Comment.__str__", "Comment.quote",
      "Comment.content"]
    statement := "For every text s and rest r: get_bare_quoted_string(quote_string(s) + r) returns r and a bare quoted string whose value is s and whose str() is quote_string(s), when _ew.decode rejects every encoded word; get_comment('(' + make_parenthesis_pairs(s) + ')' + r) returns r and a comment whose content is s and whose str() is '(' + make_parenthesis_pairs(s) + ')'. Fuel above len(s) + 1 suffices."
    source := "docstrings of make_quoted_pairs and make_parenthesis_pairs (:100-108), _get_ptext_to_endchars (:1037-1043: quoted pairs are unquoted), get_bare_quoted_string (:1244-1250: whitespace preserved); module docstring :51-52 (Comment.content)", status := .proven
    prop := ``PyLean.TextLibs.Email.QuotingRoundTrip, thm := some ``PyLean.TextLibs.Email.quotingRoundTrip_proven
    notes := "s is any text, whitespace included (runs of spaces become fws tokens, the rest qcontent/ctext runs). With an encoded word that decodes, the quoted-string half fails: textlibs-email-quoted-string-reparse." }
,
  { id := "textlibs-email-ptext-had-qp", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["_get_ptext_to_endchars"]
    statement := "Whenever _get_ptext_to_endchars returns fewer characters than it consumed (it dropped the backslash of a quoted pair), its had_qp flag is True."
    source := "docstring :1037-1043 ('a flag that is True iff there were any quoted printables decoded')", status := .refuted
    prop := ``PyLean.TextLibs.Email.PtextQpFlag, thm := some ``PyLean.TextLibs.Email.ptextQpFlag_refuted
    bug := some "textlibs-email-ptext-had-qp"
    notes := "'a\\b' gives ('ab', '', False) (ptext_qp_unset)." },
  { id := "textlibs-toml-nesting", pyFile := "Lib/tomllib/_parser.py"
    pyFns := ["parse_value", "parse_array", "skip_comments_and_array_ws", "parse_key_value_pair", "key_value_rule", "loads"]
    statement := "For every bare key x and every m, loads('x = ' + '[' * (m + 1) + ']' * (m + 1)), called with fr frames left (sys.getrecursionlimit() minus the frames on the stack), returns {x: m + 1 nested empty lists} exactly when 2m + 7 <= fr, and raises RecursionError('maximum recursion depth exceeded') otherwise: each array level takes two frames (parse_value, parse_array)."
    source := "docs of tomllib, 'Nesting limit' ('the nesting level is mainly limited by Python's recursion limit'); the recursion check of _Py_EnterRecursivePy", status := .proven
    prop := ``Toml.NestingDepthLimit, thm := some ``Toml.nestingDepthLimit_proven
    notes := "The model counts every Python frame (need in TomlModel.lean); the difftest sets the recursion limit per case and checks deep documents near the threshold. Call sites are taken as specialized (CALL_ALLOC_AND_ENTER_INIT)." },
  { id := "textlibs-toml-nesting-unbounded", pyFile := "Lib/tomllib/_parser.py"
    pyFns := ["parse_value", "parse_array"]
    statement := "With at least sixteen frames left (enough for every flat document of this shape), loads('x = ' + '[' * (m + 1) + ']' * (m + 1)) returns the nested lists for every m."
    source := "the unbounded reading of ArrayTableSpec, which the docs rule out", status := .refuted
    prop := ``Toml.NestingUnbounded, thm := some ``Toml.nestingUnbounded_refuted
    bug := some "textlibs-toml-nesting-recursion-limit"
    notes := "Documented limitation, not for filing: seventeen nested arrays with sixteen frames left raise RecursionError." },
  { id := "textlibs-toml-escape-errors", pyFile := "Lib/tomllib/_parser.py"
    pyFns := ["parse_basic_str_escape", "parse_hex_char", "skip_chars"]
    statement := "In both modes, '\\' followed by a character that is not an escape letter (nor, multi-line, a space, tab or newline) raises TOMLDecodeError 'Unescaped '\\' in a string' at pos + 2; '\\x', '\\u', '\\U' not followed by 2, 4, 8 hex digits raise 'Invalid hex value' at pos + 2; multi-line, '\\' then spaces or tabs then a character other than a newline raises 'Unescaped '\\' in a string' at that character, and spaces or tabs up to the end of the document end the escape there with nothing; a '\\' that is the last character raises 'Unescaped '\\' in a string' at pos + 2, one past the end."
    source := "TOML 1.1 spec, String ('All other escape sequences ... TOML should produce an error'; line ending backslash)", status := .proven
    prop := ``Toml.EscapeErrors, thm := some ``Toml.escapeErrors_proven },
  { id := "textlibs-toml-key-errors", pyFile := "Lib/tomllib/_parser.py"
    pyFns := ["parse_key_part", "parse_key_value_pair", "parse_key"]
    statement := "parse_key_part at the end of the document or at a character that cannot start a key raises TOMLDecodeError 'Invalid initial character for a key part' there; parse_key_value_pair on any dotted key KeySpec reads (at most MAX_KEY_PARTS parts) whose trailing whitespace is followed by anything but '=' (the end of the document included) raises 'Expected '=' after a key in a key/value pair' there, with at least eight frames left."
    source := "TOML 1.1 spec, Keys and Key/Value Pair", status := .proven
    prop := ``Toml.KeyErrors, thm := some ``Toml.keyErrors_proven },
  { id := "textlibs-toml-invalid-value", pyFile := "Lib/tomllib/_parser.py"
    pyFns := ["parse_value"]
    statement := "parse_value at the end of the document, or at a character that starts no value (not a digit, '\"', ''', '[', '{', '+', '-', 'i' or 'n'; 't' and 'f' when not followed by the rest of true or false), raises TOMLDecodeError 'Invalid value' there, with at least one frame left."
    source := "TOML 1.1 spec, Key/Value Pair ('Unspecified values are invalid')", status := .proven
    prop := ``Toml.InvalidValue, thm := some ``Toml.invalidValue_proven },
  { id := "textlibs-toml-unterminated-string", pyFile := "Lib/tomllib/_parser.py"
    pyFns := ["parse_basic_str", "parse_one_line_basic_str", "parse_value"]
    statement := "'\"' followed by characters and escapes TOML 1.1 allows up to the end of the document raises TOMLDecodeError 'Unterminated string' at the end, with at least six frames left below parse_value."
    source := "TOML 1.1 spec, String", status := .proven
    prop := ``Toml.UnterminatedString, thm := some ``Toml.unterminatedString_proven },
  { id := "textlibs-toml-pending-dotted", pyFile := "Lib/tomllib/_parser.py"
    pyFns := ["Flags.add_pending", "key_value_rule", "Flags.is_", "NestedDict.get_or_create_nest", "loads"]
    statement := "For all bare keys a, b != c and booleans X, Y, and at least sixteen frames left: loads('a.b=X\\na.c=Y') gives {a: {b: X, c: Y}} (the table a is only marked pending; marking it at once would make the second line raise 'Cannot redefine namespace')."
    source := "TOML 1.1 spec, Keys ('Dotted keys create and define a table for each key part before the last one'); comment at _parser.py:427-429", status := .proven
    prop := ``Toml.PendingDotted, thm := some ``Toml.pendingDotted_proven },
  { id := "textlibs-toml-unset-all-scope", pyFile := "Lib/tomllib/_parser.py"
    pyFns := ["Flags.unset_all", "create_list_rule", "create_dict_rule", "Flags.is_", "Flags.set", "NestedDict.append_nest_to_list"]
    statement := "For all bare keys a != b and at least ten frames left, loads('[a]\\n[[b]]\\n[a]') raises TOMLDecodeError 'Cannot declare ('a',) twice' after the last a: starting the array b drops only the flags under b."
    source := "TOML 1.1 spec, Table ('you cannot define a table more than once')", status := .proven
    prop := ``Toml.UnsetAllScope, thm := some ``Toml.unsetAllScope_proven },
  { id := "textlibs-toml-nested-aot", pyFile := "Lib/tomllib/_parser.py"
    pyFns := ["NestedDict.append_nest_to_list", "NestedDict.get_or_create_nest", "create_list_rule"]
    statement := "For all bare keys a, b and at least ten frames left, loads('[[a]]\\n[[a.b]]') gives {a: [{b: [{}]}]}: the sub-array goes into the last element of a."
    source := "TOML 1.1 spec, Array of Tables ('Any reference to an array of tables points to the most recently defined table element of the array')", status := .proven
    prop := ``Toml.NestedArrayTables, thm := some ``Toml.nestedArrayTables_proven },
  { id := "textlibs-toml-frozen", pyFile := "Lib/tomllib/_parser.py"
    pyFns := ["Flags.set", "Flags.is_", "create_dict_rule", "create_list_rule", "key_value_rule"]
    statement := "For all bare keys a, b, boolean X and at least eighteen frames left: loads('a={}\\n[a.b]') raises 'Cannot declare ('a', 'b') twice' (a's recursive FROZEN flag answers for a.b); loads('a=[]\\n[[a]]') raises 'Cannot mutate immutable namespace ('a',)'; loads('a={}\\na.b=X') raises 'Cannot mutate immutable namespace ('a',)'; each after the second key (after X for the last)."
    source := "TOML 1.1 spec, Inline Table ('fully self-contained'; 'Keys and sub-tables cannot be added outside the braces') and Array", status := .proven
    prop := ``Toml.FrozenRules, thm := some ``Toml.frozenRules_proven },
  { id := "textlibs-toml-overwrite", pyFile := "Lib/tomllib/_parser.py"
    pyFns := ["NestedDict.get_or_create_nest", "create_dict_rule", "key_value_rule"]
    statement := "For all bare keys a, b, booleans X, Y and at least sixteen frames left: loads('a=X\\n[a.b]') and loads('a=X\\n[a]') raise TOMLDecodeError 'Cannot overwrite a value' after the header's key (get_or_create_nest's KeyError: no table behind a); loads('a=X\\na=Y') raises it after Y."
    source := "TOML 1.1 spec, Keys ('Defining a key multiple times is invalid') and Table", status := .proven
    prop := ``Toml.OverwriteRules, thm := some ``Toml.overwriteRules_proven },
  { id := "textlibs-toml-header-relative", pyFile := "Lib/tomllib/_parser.py"
    pyFns := ["key_value_rule", "loads"]
    statement := "For all bare keys t, k, boolean X and at least sixteen frames left, loads('[t]\\nk=X') gives {t: {k: X}}."
    source := "TOML 1.1 spec, Table ('Under that, and until the next table or EOF are the key/values of that table')", status := .proven
    prop := ``Toml.HeaderRelative, thm := some ``Toml.headerRelative_proven },
  { id := "textlibs-toml-redefine-namespace", pyFile := "Lib/tomllib/_parser.py"
    pyFns := ["key_value_rule", "Flags.is_"]
    statement := "For all bare keys a, b, c, boolean X and at least sixteen frames left, loads('[a.b]\\n[a]\\nb.c=X') raises TOMLDecodeError 'Cannot redefine namespace ('a', 'b')' after X."
    source := "TOML 1.1 spec, Table ('using dotted keys to redefine tables already defined in [table] form is not allowed')", status := .proven
    prop := ``Toml.RedefineNamespace, thm := some ``Toml.redefineNamespace_proven },
  { id := "textlibs-toml-header-unclosed", pyFile := "Lib/tomllib/_parser.py"
    pyFns := ["create_dict_rule", "create_list_rule"]
    statement := "For every dotted key K (bare, literal or basic parts, at most MAX_KEY_PARTS) followed by text that does not continue it, and at least ten frames left: loads('[' + K + rest) raises 'Expected ']' at the end of a table declaration' after K when rest does not start with ']'; loads('[[' + K + rest) raises 'Expected ']]' at the end of an array declaration' after K when rest does not start with ']]'."
    source := "TOML 1.1 spec, Table and Array of Tables (header syntax)", status := .proven
    prop := ``Toml.HeaderUnclosed, thm := some ``Toml.headerUnclosed_proven },
  { id := "textlibs-toml-finalize-clears", pyFile := "Lib/tomllib/_parser.py"
    pyFns := ["Flags.finalize_pending", "Flags.add_pending", "Flags.unset_all", "create_list_rule", "create_dict_rule",
      "NestedDict.get_or_create_nest"]
    statement := "For all bare keys t, a, b, boolean X and at least sixteen frames left, loads('[[t]]\\na.b=X\\n[[t]]\\n[t.a]') gives {t: [{a: {b: X}}, {a: {}}]}: the second [[t]] turns the pending t.a into a flag, clears the pending set and drops the flags under t (without the clear, [t.a] would raise 'Cannot declare')."
    source := "TOML 1.1 spec, Array of Tables (each [[t]] starts a new table)", status := .proven
    prop := ``Toml.FinalizeClears, thm := some ``Toml.finalizeClears_proven },
  { id := "textlibs-toml-finalize-not-recursive", pyFile := "Lib/tomllib/_parser.py"
    pyFns := ["Flags.finalize_pending", "Flags.set", "Flags.is_", "create_dict_rule", "key_value_rule",
      "NestedDict.get_or_create_nest"]
    statement := "For all bare keys a, b, c, d, x with x != a, c != d, boolean X and at least sixteen frames left, loads('a.b.c=X\\n[x]\\n[a.b.d]') gives {a: {b: {c: X, d: {}}}, x: {}}: finalize_pending marks a and a.b one by one (recursive=False); marked recursively, [a.b.d] would raise 'Cannot declare'."
    source := "TOML 1.1 spec, Table (a dotted key defines its tables; an undefined sub-table may still be declared)", status := .proven
    prop := ``Toml.FinalizeNotRecursive, thm := some ``Toml.finalizeNotRecursive_proven },
  { id := "textlibs-toml-kv-rule-more", pyFile := "Lib/tomllib/_parser.py"
    pyFns := ["key_value_rule", "NestedDict.get_or_create_nest", "Flags.set", "Flags.is_"]
    statement := "For all bare keys t, a, b, booleans X, Y and at least eighteen frames left: loads('a=X\\na.b=Y') raises 'Cannot overwrite a value' after Y (get_or_create_nest's KeyError caught in key_value_rule); loads('[t]\\na={}\\na.b=Y') raises 'Cannot mutate immutable namespace ('t', 'a')' after Y (FROZEN set and checked on header + key)."
    source := "TOML 1.1 spec, Keys ('Defining a key multiple times is invalid') and Inline Table ('Keys and sub-tables cannot be added outside the braces')", status := .proven
    prop := ``Toml.KvRuleMore, thm := some ``Toml.kvRuleMore_proven },
  { id := "textlibs-toml-top-level-comments", pyFile := "Lib/tomllib/_parser.py"
    pyFns := ["loads", "skip_comment", "skip_until", "create_dict_rule", "parse_key_part"]
    statement := "After any run of blank and comment lines, with at least ten frames left (3 * depth + 14 per value): a key = value line, spaces or tabs and a comment running to the end gives the one-entry dict; a header [K], spaces or tabs and such a comment gives {K: {}}; a '[' that is the last character raises 'Invalid initial character for a key part' one past it."
    source := "TOML 1.1 spec, Comment ('Comments may be placed after a key/value pair'); _parser.py:192-195", status := .proven
    prop := ``Toml.TopLevelComments, thm := some ``Toml.topLevelComments_proven },
  { id := "textlibs-toml-multiline-basic-errors", pyFile := "Lib/tomllib/_parser.py"
    pyFns := ["parse_basic_str", "parse_multiline_str", "parse_value"]
    statement := "With at least six frames left: '\"\"\"', an optional newline, characters, then a control character other than tab and newline raises 'Illegal character' there; '\"\"\"', an optional newline and characters up to the end of the document raise 'Unterminated string' at the end."
    source := "TOML 1.1 spec, String (multi-line basic strings: control characters other than tab, line feed and carriage return must be escaped)", status := .proven
    prop := ``Toml.MultilineBasicErrors, thm := some ``Toml.multilineBasicErrors_proven },
  { id := "textlibs-toml-inline-dotted", pyFile := "Lib/tomllib/_parser.py"
    pyFns := ["parse_inline_table", "NestedDict.get_or_create_nest", "Flags.is_", "Flags.set"]
    statement := "For all bare keys a, b != c, values v, w of ArrayTableSpec and fillers around ',' and before '}', with 3 * depth + 16 frames left: {a.b=v, a.c=w} gives {a: {b: v, c: w}} and the position after '}'."
    source := "TOML 1.1 spec, Inline Table (dotted keys inside braces)", status := .proven
    prop := ``Toml.InlineDotted, thm := some ``Toml.inlineDotted_proven },
  { id := "textlibs-toml-escape-eof-pos", pyFile := "Lib/tomllib/_parser.py"
    pyFns := ["parse_basic_str_escape", "parse_basic_str", "loads"]
    statement := "Every TOMLDecodeError(msg, doc, pos) that loads raises has pos <= len(doc) (doc after CRLF normalisation)."
    source := "docs of TOMLDecodeError ('pos: The index of doc where parsing failed')", status := .refuted
    prop := ``Toml.DecodeErrorPosInDoc, thm := some ``Toml.decodeErrorPosInDoc_refuted
    bug := some "textlibs-toml-escape-eof-pos"
    notes := "'a = \"\\' (length 6) raises at pos 7. Duplicate of python/cpython#158566 and hukkin/tomli#312, both open." }
,
  { id := "textlibs-toml-loads-input", pyFile := "Lib/tomllib/_parser.py"
    pyFns := ["loads"]
    statement := "For every text without CR and every choice of which newlines are written as CRLF, loads gives exactly what it gives on the LF text (same dict or same error at the same position); a CR not followed by a newline is kept, so loads('\\r' + t) raises 'Invalid statement' at 0 (at least four frames left); an argument whose replace raises AttributeError or TypeError raises TypeError('Expected str object, not '<qualname>'') (at least one frame left)."
    source := "TOML 1.1 spec ('Newline means LF (0x0A) or CRLF (0x0D 0x0A)'); comment at _parser.py:154-155; docs of loads", status := .proven
    prop := ``Toml.LoadsInput, thm := some ``Toml.loadsInput_proven },
  { id := "textlibs-toml-comments", pyFile := "Lib/tomllib/_parser.py"
    pyFns := ["skip_comment", "skip_until"]
    statement := "skip_comment at '#' followed by characters allowed in comments returns the position of the newline that ends them, or the end of the document when none does (skip_until with error_on_eof=False); a control character other than tab before the newline or the end raises TOMLDecodeError 'Found invalid character' there; at anything but '#' it returns its argument."
    source := "TOML 1.1 spec, Comment ('Control characters other than tab ... are not permitted in comments')", status := .proven
    prop := ``Toml.CommentRules, thm := some ``Toml.commentRules_proven },
  { id := "textlibs-toml-top-level", pyFile := "Lib/tomllib/_parser.py"
    pyFns := ["loads", "skip_comment", "key_value_rule"]
    statement := "For every run L of blank and comment lines, with at least four frames left and 3 * depth + 14 per value: loads(L + D) for a DocRoundTrip document D gives D's dict (comment-only documents give {}); L, spaces or tabs, then a character that starts no statement raises 'Invalid statement' there; L, one key = value line, spaces or tabs, then a character other than a newline, '#', CR or '\"' raises 'Expected newline or end of document after a statement' there."
    source := "TOML 1.1 spec ('A hash symbol marks the rest of the line as a comment'; 'There must be a newline (or EOF) after a key/value pair')", status := .proven
    prop := ``Toml.TopLevel, thm := some ``Toml.topLevel_proven },
  { id := "textlibs-toml-unclosed-array", pyFile := "Lib/tomllib/_parser.py"
    pyFns := ["parse_array", "parse_value", "skip_comments_and_array_ws"]
    statement := "'[', filler, a value of ArrayTableSpec, filler, then anything but ']', ',' or '\"' (the end of the document included) raises TOMLDecodeError 'Unclosed array' there, with 3 * depth + 13 frames left below parse_value."
    source := "TOML 1.1 spec, Array", status := .proven
    prop := ``Toml.UnclosedArray, thm := some ``Toml.unclosedArray_proven },
  { id := "textlibs-toml-inline-table-rules", pyFile := "Lib/tomllib/_parser.py"
    pyFns := ["parse_inline_table", "parse_key_value_pair", "Flags.is_", "Flags.set", "NestedDict.get_or_create_nest"]
    statement := "With fillers around each ',' and entries K=v: for one-part keys k, k' with the same value and v not a table or array, {k=v, k'=w} raises 'Duplicate inline table key 'k'' after w; for a bare x, {k=v, k.x=w} raises 'Cannot overwrite a value' after w when v is not a table or array and 'Cannot mutate immutable namespace (k, x)' when it is; {k=v followed by anything but '}' or ',' raises 'Unclosed inline table' there."
    source := "TOML 1.1 spec, Inline Table ('fully self-contained'; keys may be dotted; a key may not be defined twice)", status := .proven
    prop := ``Toml.InlineTableRules, thm := some ``Toml.inlineTableRules_proven
    notes := "access_lists=False is not observable here: every list in an inline table is a value, which is frozen before a dotted key can reach it." },
  { id := "textlibs-toml-multiline-literal", pyFile := "Lib/tomllib/_parser.py"
    pyFns := ["parse_multiline_str", "parse_value", "skip_until"]
    statement := "With at least three frames left: for every text without ''' that does not end with ' (one or two ' inside are kept) and has no control characters other than tab and newline, an optional newline after the opening ''' (trimmed) and one or two ''' before the closing ''' (kept), parse_value returns the text and the position after the quotes; without a closing ''' it raises 'Expected \"'''\"' at the end of the document; a control character other than tab or newline before the closing quotes raises 'Found invalid character' there."
    source := "TOML 1.1 spec, String (multi-line literal strings; 1 or 2 single quotes next to the delimiters)", status := .proven
    prop := ``Toml.MultilineLiteralSpec, thm := some ``Toml.multilineLiteralSpec_proven }
,
  { id := "textlibs-email-dtext-qp-defect", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["get_dtext"]
    statement := "Whenever get_dtext returns a token whose text is shorter than the text it consumed (a quoted pair was unquoted), the token carries an ObsoleteHeaderDefect."
    source := "get_dtext docstring :1582-1591 ('If there were quoted-printables, an ObsoleteHeaderDefect is added to the returned token's defect list')", status := .refuted
    prop := ``PyLean.TextLibs.Email.DtextQpDefect, thm := some ``PyLean.TextLibs.Email.dtextQpDefect_refuted
    bug := some "textlibs-email-ptext-had-qp"
    notes := "'a\\b': get_dtext returns ValueTerminal('ab', 'ptext') with no defect (dtext_qp), because had_qp is only set for an escaped backslash." }
,
  { id := "textlibs-email-comment-spec", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["get_comment", "get_qp_ctext", "Comment.__str__", "Comment.quote", "Comment.content",
      "make_parenthesis_pairs", "_get_ptext_to_endchars", "get_fws"]
    statement := "With r frames left (py_recursion_remaining), for every canonical comment body b (text escaped with make_parenthesis_pairs, with nested comments in canonical form, depth levels of nesting) and rest, when 2 * depth + 6 <= r: get_comment('(' + b + ')' + rest) returns rest and a comment whose str() is '(' + b + ')', whose content is b with its top-level text unescaped, and whose elements are WhiteSpaceTerminals or nested comments, and str() and content called with r frames return when the C stack left to them (cs, in levels of their chain, platform-dependent) is also at least 2 * depth + 6; a comment the value ends inside gets 'end of header inside comment' and its ')' in str() (with 6 frames and 6 levels of C stack); a non-empty value not starting with '(' raises HeaderParseError(\"expected '(' but found '<value>'\") (with 1 frame); when the frames suffice but the C stack does not, str() and content raise RecursionError."
    source := "get_comment docstring :1287-1291 (ccontent = ctext / quoted-pair / comment; nested comments handled here); get_qp_ctext docstring :1197-1206 (a WhiteSpaceTerminal); Comment.content (module docstring :51-52); :1292-1294, :1305-1308; Python/ceval_macros.h:426-429 (one frame per Python call)", status := .proven
    prop := ``PyLean.TextLibs.Email.CommentSpec, thm := some ``PyLean.TextLibs.Email.commentSpec_proven
    notes := "The recursion limit is modelled for these functions (EmailFrames.lean: commentN, commentStrN, contentN, the deepest chain of Python calls, checked exactly against CPython by the emailfr difftest). get_comment needs one frame per level, str() and content two; the bound 2 * depth + 6 is sufficient, and the unbounded reading is refuted (textlibs-email-nested-comment-recursion). str() and content also pass PyObject_Str's C stack check at every level (Objects/object.c:824), which sys.setrecursionlimit does not lift: on 3.15.2 with the limit at 10**6, str() of a comment nested 30000 deep raises RecursionError('Stack overflow (used 8160 kB) while getting the str of an object') and content RecursionError('Stack overflow (used 8160 kB)'), while 10000 deep returns and get_comment parses 100000 deep (Python-to-Python calls use no C stack). The earlier statement, without cs, was false about CPython there; the C stack capacity is now the parameter cs (EmailFrames.needC; the message is platform-dependent and kept as its prefix)." }
,
  { id := "textlibs-email-nested-comment-recursion", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["get_comment", "Comment.__str__", "Comment.quote"]
    statement := "Given the frames any comment without nesting needs (six), get_comment returns for every nesting depth of a canonical comment, and so does str() of the comment it returns."
    source := "Doc/library/email.parser.rst:62-68 (non-compliant input is reported through defects); Lib/email/headerregistry.py:169-174", status := .refuted
    prop := ``PyLean.TextLibs.Email.CommentNestingUnbounded, thm := some ``PyLean.TextLibs.Email.commentNestingUnbounded_refuted
    bug := some "textlibs-email-nested-comment-recursion"
    notes := "'(' * 7 + ')' * 7 with 8 frames: get_comment parses (it needs 8), str() raises RecursionError (it needs 13); with 7 frames get_comment raises (comment_depth7). At the default limit this is depth about 500 for str() and 1000 for get_comment, as the bug record measures." }
,
  { id := "textlibs-email-unstructured-encoded-words", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["get_unstructured", "get_encoded_word", "EWWhiteSpaceTerminal.__str__", "TokenList.__str__"]
    statement := "For every list of encoded words =?tok?= that _ew.decode decodes (no ?= inside tok) separated by runs of whitespace, get_unstructured returns a token list with no defects whose elements are the EncodedWords with an EWWhiteSpaceTerminal between each two, and whose str() is the decoded texts run together."
    source := "RFC 2047 section 6.2 ('linear-white-space that separates a pair of adjacent encoded-words is ignored'); :1168-1180", status := .proven
    prop := ``PyLean.TextLibs.Email.UnstructuredEncodedWords, thm := some ``PyLean.TextLibs.Email.unstructuredEncodedWords_proven
    notes := "_ew.decode is any function that accepts these words; the decoded texts are arbitrary. Pins get_encoded_word's split at the closing ?= and the rest it returns, the EncodedWord token, and the EWWhiteSpaceTerminal replacement of :1175-1178." }
,
  { id := "textlibs-email-encoded-word-spec", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["get_encoded_word"]
    statement := "For every word =?cs?e?txt?= (no ? in cs or txt, e not ? or =, txt starting with an =XX escape or not with =) followed by any rest y, get_encoded_word hands _ew.decode exactly the word (re-splitting when the first ?= is the ? before an =XX escape) and returns y; when the word decodes, the EncodedWord's str() is the decoded text and its defects are 'whitespace inside encoded word' (when the token holds two words), decode's defects, and 'missing trailing whitespace after encoded-word' (when y does not start with a space or tab); when decode raises ValueError/KeyError it raises _InvalidEwError(\"encoded word format invalid: '<value>'\"); another exception propagates. A value not starting with =?, or starting with =? with no ?= after it, raises HeaderParseError('expected encoded word but found <value>') (:1085-1091)."
    source := "RFC 2047 section 2 (encoded-word syntax); :1080-1127 (the =XX re-split :1093-1099 and its comment, the defects :1100-1102, :1112, :1124-1126)", status := .proven
    prop := ``PyLean.TextLibs.Email.EncodedWordSpec, thm := some ``PyLean.TextLibs.Email.encodedWordSpec_proven
    notes := "Every Q-encoded word whose text starts with an escape takes the re-split, e.g. '=?utf-8?q?=C3=A9?='." }
,
  { id := "textlibs-email-unstructured-word-then-ew", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["get_unstructured"]
    statement := "For every word p (no space or tab, no =?) followed by an encoded word =?cs?e?txt?= that _ew.decode decodes (e in qQbB; no ?, space, tab or newline in cs and txt), get_unstructured gives str() = p + decoded text and, with no whitespace between them, elements ValueTerminal, EncodedWord and the defect 'missing whitespace before encoded word'; with whitespace sep between them, str() = p + sep + decoded text, elements ValueTerminal, WhiteSpaceTerminal, EncodedWord and no defect."
    source := ":1168-1180 (missing whitespace defect and have_ws; the EWWhiteSpaceTerminal only after an encoded word), :1182-1189 (split at =? inside a word)", status := .proven
    prop := ``PyLean.TextLibs.Email.UnstructuredWordThenEw, thm := some ``PyLean.TextLibs.Email.unstructuredWordThenEw_proven
    notes := "With UnstructuredEncodedWords this pins both branches of the unstructured[-2] == 'encoded-word' test." }
,
  { id := "textlibs-email-validate-xtext", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["_validate_xtext"]
    statement := "For every terminal (any class, text s, token type, existing defects), _validate_xtext keeps the class, text, type and existing defects and appends: a NonPrintableDefect listing the characters of s in [\\x00-\\x20\\x7F] in order exactly when there is one, then an UndecodableBytesDefect('Non-ASCII characters found in header token') exactly when s holds a lone surrogate; nothing else."
    source := "docstring :1027 ('If input token contains ASCII non-printables, register a defect'); :1029-1034; Lib/email/errors.py:97-106 (NonPrintableDefect.__str__)", status := .proven
    prop := ``PyLean.TextLibs.Email.XtextSpec, thm := some ``PyLean.TextLibs.Email.xtextSpec_proven
    notes := "A lone surrogate is what utils._has_surrogates detects (s.encode() fails only on surrogates). Checked on 3.15.2 through the four run getters (random smoke test) and the email difftest." }
,
  { id := "textlibs-email-run-atext", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["get_atext", "_validate_xtext"]
    statement := "For every non-empty text m of characters outside ATOM_ENDS (:87) and every rest r that is empty or starts with a character of that set, get_atext(m + r) returns r and ValueTerminal(m, 'atext') with exactly the _validate_xtext defects of m (XtextDefects); every value that is empty or starts with a character of the set raises HeaderParseError with the source's message. Every value is one of the two."
    source := "docstring :1229-1233; :1234-1242 (_non_atom_end_matcher, :1016-1017)", status := .proven
    prop := ``PyLean.TextLibs.Email.AtextSpec, thm := some ``PyLean.TextLibs.Email.atextSpec_proven }
,
  { id := "textlibs-email-run-ttext", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["get_ttext", "_validate_xtext"]
    statement := "For every non-empty text m of characters outside TOKEN_ENDS (:92) and every rest r that is empty or starts with a character of that set, get_ttext(m + r) returns r and ValueTerminal(m, 'ttext') with exactly the _validate_xtext defects of m (XtextDefects); every value that is empty or starts with a character of the set raises HeaderParseError with the source's message. Every value is one of the two."
    source := "docstring :2319-2326; :2327-2335 (_non_token_end_matcher, :1019-1020)", status := .proven
    prop := ``PyLean.TextLibs.Email.TtextSpec, thm := some ``PyLean.TextLibs.Email.ttextSpec_proven }
,
  { id := "textlibs-email-run-attrtext", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["get_attrtext", "_validate_xtext"]
    statement := "For every non-empty text m of characters outside ATTRIBUTE_ENDS (:94; the message uses {!r}) and every rest r that is empty or starts with a character of that set, get_attrtext(m + r) returns r and ValueTerminal(m, 'attrtext') with exactly the _validate_xtext defects of m (XtextDefects); every value that is empty or starts with a character of the set raises HeaderParseError with the source's message. Every value is one of the two."
    source := "docstring :2361-2368; :2369-2377 (_non_attribute_end_matcher, :1021-1022)", status := .proven
    prop := ``PyLean.TextLibs.Email.AttrtextSpec, thm := some ``PyLean.TextLibs.Email.attrtextSpec_proven }
,
  { id := "textlibs-email-run-extended-attrtext", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["get_extended_attrtext", "_validate_xtext"]
    statement := "For every non-empty text m of characters outside EXTENDED_ATTRIBUTE_ENDS (:95, ATTRIBUTE_ENDS without %; the message uses {!r}) and every rest r that is empty or starts with a character of that set, get_extended_attrtext(m + r) returns r and ValueTerminal(m, 'extended-attrtext') with exactly the _validate_xtext defects of m (XtextDefects); every value that is empty or starts with a character of the set raises HeaderParseError with the source's message. Every value is one of the two."
    source := "docstring :2403-2408; :2409-2418 (_non_extended_attribute_end_matcher, :1023-1024)", status := .proven
    prop := ``PyLean.TextLibs.Email.ExtAttrtextSpec, thm := some ``PyLean.TextLibs.Email.extAttrtextSpec_proven }
,
  { id := "textlibs-email-dot-atom-text", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["get_dot_atom_text", "get_atext", "_validate_xtext"]
    statement := "For all atext runs w, x1..xk (non-empty, no ATOM_ENDS character) and rest r: when r is empty or starts with an ATOM_ENDS character other than '.', get_dot_atom_text('w.x1...xk' + r) returns r and a DotAtomText of the atext terminals (with their _validate_xtext defects) with DOT between each two; when the runs are followed by '.' and then nothing or an ATOM_ENDS character, it raises \"expected atom at end of dot-atom-text but found '.<rest>'\"; a value that is empty or starts with an ATOM_ENDS character raises \"expected atom at a start of dot-atom-text but found '<value>'\". Every value is one of the three; fuel above the number of runs suffices."
    source := "docstring :1370-1372 (dot-text = 1*atext *('.' 1*atext)); :1373-1386", status := .proven
    prop := ``PyLean.TextLibs.Email.DotAtomTextSpec, thm := some ``PyLean.TextLibs.Email.dotAtomTextSpec_proven
    notes := "Pins the loop's maximal munch, the '.' step (:1380-1382), the final 'dot_atom_text[-1] is DOT' check and both messages; '..' and a trailing '.' take the end-of-text error." }
,
  { id := "textlibs-email-cfws", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["get_cfws", "get_fws"]
    statement := "For every non-empty list of CFWS pieces (whitespace runs: a space or tab then str.isspace characters, no two in a row; comments '(' + make_parenthesis_pairs(s) + ')' for any text s) and every rest r that may follow (empty, or no CFWS leader and, after a whitespace run, no str.isspace character), get_cfws(text + r) returns r and a CFWSList with one element per piece (WhiteSpaceTerminal(run, 'fws'), or a comment whose str() is the piece and whose content is s) whose str() is the text; a value not starting with a space, tab or '(' gives an empty CFWSList and the whole value. Fuel above the length of the text suffices."
    source := "docstring :1312-1314 (CFWS = (1*([FWS] comment) [FWS]) / FWS); :1315-1322", status := .proven
    prop := ``PyLean.TextLibs.Email.CfwsSpec, thm := some ``PyLean.TextLibs.Email.cfwsSpec_proven
    notes := "Comments are flat here (any text, escaped): get_cfws's own branches are the whitespace run and the comment; nested comments and their recursion limit are get_comment's (textlibs-email-comment-spec, textlibs-email-nested-comment-recursion)." }
,
  { id := "textlibs-email-token", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["get_token", "get_ttext", "get_cfws"]
    statement := "For every optional CFWS before (no pieces and no CFWS leader next, or pieces get_cfws takes whole), every run m of characters outside TOKEN_ENDS, every optional CFWS after and rest r (with no CFWS after, r empty or starting with a character of the set), get_token(pre + m + post + r) returns r and a Token of [pre's CFWSList,] the run's ValueTerminal with its _validate_xtext defects [, post's CFWSList], whose str() is pre + m + post; after the optional CFWS, an empty value raises get_ttext's HeaderParseError and a value starting with a character of the set raises \"expected token but found '<value>'\". Fuel above the length of the text suffices."
    source := "docstring :2338-2345 (token = [CFWS] 1*ttext [CFWS]); :2346-2358", status := .proven
    prop := ``PyLean.TextLibs.Email.TokenSpec, thm := some ``PyLean.TextLibs.Email.tokenSpec_proven }
,
  { id := "textlibs-email-attribute", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["get_attribute", "get_attrtext", "get_cfws"]
    statement := "For every optional CFWS before (no pieces and no CFWS leader next, or pieces get_cfws takes whole), every run m of characters outside ATTRIBUTE_ENDS, every optional CFWS after and rest r (with no CFWS after, r empty or starting with a character of the set), get_attribute(pre + m + post + r) returns r and a Attribute of [pre's CFWSList,] the run's ValueTerminal with its _validate_xtext defects [, post's CFWSList], whose str() is pre + m + post; after the optional CFWS, an empty value raises get_attrtext's HeaderParseError and a value starting with a character of the set raises \"expected token but found '<value>'\". Fuel above the length of the text suffices."
    source := "docstring :2380-2387; :2388-2400", status := .proven
    prop := ``PyLean.TextLibs.Email.AttributeSpec, thm := some ``PyLean.TextLibs.Email.attributeSpec_proven }
,
  { id := "textlibs-email-extended-attribute", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["get_extended_attribute", "get_extended_attrtext", "get_cfws"]
    statement := "For every optional CFWS before (no pieces and no CFWS leader next, or pieces get_cfws takes whole), every run m of characters outside EXTENDED_ATTRIBUTE_ENDS, every optional CFWS after and rest r (with no CFWS after, r empty or starting with a character of the set), get_extended_attribute(pre + m + post + r) returns r and a Attribute of [pre's CFWSList,] the run's ValueTerminal with its _validate_xtext defects [, post's CFWSList], whose str() is pre + m + post; after the optional CFWS, an empty value raises get_extended_attrtext's HeaderParseError and a value starting with a character of the set raises \"expected token but found '<value>'\". Fuel above the length of the text suffices."
    source := "docstring :2421-2426; :2427-2440", status := .proven
    prop := ``PyLean.TextLibs.Email.ExtAttributeSpec, thm := some ``PyLean.TextLibs.Email.extAttributeSpec_proven }
,
  { id := "textlibs-email-atom", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["get_atom", "get_atext", "get_cfws"]
    statement := "For every _ew.decode, optional CFWS before and after and rest r: an atext run m that does not start with =? (or does, and get_encoded_word raises HeaderParseError on the value) gives r and the Atom of [pre's CFWSList,] ValueTerminal(m, 'atext') with its _validate_xtext defects [, post's CFWSList]; a value starting with =? on which get_encoded_word returns (t, post + r) gives r and the Atom of [pre's CFWSList,] t [, post's CFWSList]; another exception of get_encoded_word propagates; after the optional CFWS an empty value raises \"expected atext but found ''\" and a value starting with an ATOM_ENDS character raises \"expected atom but found '<value>'\". Fuel above the length of the CFWS text suffices."
    source := "docstring :1343-1346 (atom = [CFWS] 1*atext [CFWS]; an atom could be an rfc2047 encoded word); :1347-1367", status := .proven
    prop := ``PyLean.TextLibs.Email.AtomSpec, thm := some ``PyLean.TextLibs.Email.atomSpec_proven
    notes := "get_encoded_word is a callee here, its result taken as given (its own spec: textlibs-email-encoded-word-spec); every branch of :1354-1362 is pinned: the =? test, the HeaderParseError fallback to get_atext (an invalid or non-encoded word), and the propagation of anything else." }
,
  { id := "textlibs-email-local-part-rest", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["get_local_part"]
    statement := "For every value and every _ew.decode that raises only what get_encoded_word catches, the remainder get_local_part returns is a suffix of the value (it is the unparsed remainder of the input)."
    source := "module comment :1000-1005 ('returns ... a token representing the construct plus the unparsed remainder of the input string')", status := .refuted
    prop := ``PyLean.TextLibs.Email.LocalPartRest, thm := some ``PyLean.TextLibs.Email.localPartRest_refuted
    bug := some "textlibs-email-local-part-decoded-reparse"
    notes := "'=?utf-8?q?a=40evil.com?=x': get_dot_atom decodes the encoded word to 'a@evil.com', 'x' is not in PHRASE_ENDS, so :1518-1519 re-parse str(local_part) + value = 'a@evil.comx' and return the remainder '@evil.comx' (localPart_decoded_rest), with _ew.decode answering as CPython does. Duplicate of python/cpython#152519 (open)." }
,
  { id := "textlibs-email-addr-spec-rest", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["get_addr_spec"]
    statement := "For every value and every _ew.decode that raises only what get_encoded_word catches, the remainder get_addr_spec returns is a suffix of the value."
    source := "module comment :1000-1005", status := .refuted
    prop := ``PyLean.TextLibs.Email.AddrSpecRest, thm := some ``PyLean.TextLibs.Email.addrSpecRest_refuted
    bug := some "textlibs-email-local-part-decoded-reparse"
    notes := "'=?utf-8?q?a=40evil.com=3E?=x' gives the addr-spec a@evil.com and the remainder '>x' (addrSpec_decoded_rest); '=?utf-8?q?a=40evil.com?=x' gives the addr-spec 'a@evil.comx', a domain that is not in the header (addrSpec_decoded_domain)." }
,
  { id := "textlibs-email-dot-atom", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["get_dot_atom", "get_dot_atom_text", "get_cfws"]
    statement := "For every _ew.decode, optional CFWS before and after and rest r: atext runs w.x1...xk (not starting with =?, or get_encoded_word raises HeaderParseError on the value) followed by the CFWS and r (with no CFWS after, r empty or an ATOM_ENDS character other than '.') give r and the DotAtom of [pre's CFWSList,] the DotAtomText of the runs [, post's CFWSList]; the runs followed by '.' and then nothing or an ATOM_ENDS character raise \"expected atom at end of dot-atom-text but found '.<rest>'\"; a value starting with =? on which get_encoded_word returns (t, post + r) gives r and the DotAtom of [pre's CFWSList,] t [, post's CFWSList]; another exception of get_encoded_word propagates; the empty value raises IndexError; after the optional CFWS, nothing or an ATOM_ENDS character raises \"expected atom at a start of dot-atom-text but found '<rest>'\". Fuel above the number of runs and the CFWS length suffices."
    source := "docstring :1389-1392 (dot-atom = [CFWS] dot-atom-text [CFWS]; an encoded word in its place); :1394-1411", status := .proven
    prop := ``PyLean.TextLibs.Email.DotAtomSpec, thm := some ``PyLean.TextLibs.Email.dotAtomSpec_proven
    notes := "EmailWords.lean. Every branch of :1395-1410 is pinned: value[0] (IndexError on ''), the CFWS leader, the =? test, the HeaderParseError fallback to get_dot_atom_text, propagation of other exceptions, the trailing CFWS. get_encoded_word is a callee taken as given (textlibs-email-encoded-word-spec)." }
,
  { id := "textlibs-email-word", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["get_word", "get_atom", "get_quoted_string", "get_cfws"]
    statement := "For every _ew.decode, optional CFWS before and after and rest r: the empty value raises IndexError; CFWS and nothing raises \"Expected 'atom' or 'quoted-string' but found nothing.\"; after the optional CFWS a special other than '\"' raises \"Expected 'atom' or 'quoted-string' but found '<rest>'\"; an atext run (or an encoded word get_encoded_word parses) gives r and the Atom of [pre's CFWSList,] the atext terminal (with its _validate_xtext defects) or encoded word [, post's CFWSList], and another exception of get_encoded_word propagates; quote_string(s) for any text s, with no encoded word that decodes, gives r and the QuotedString of [pre's CFWSList,] a bare quoted string whose str() is quote_string(s) and whose value is s [, post's CFWSList]."
    source := "docstring :1414-1428 (word = atom / quoted-string; leading CFWS spliced into the sub-token; HeaderParseError before the next special); :1429-1445", status := .proven
    prop := ``PyLean.TextLibs.Email.WordSpec, thm := some ``PyLean.TextLibs.Email.wordSpec_proven
    notes := "EmailWords.lean. The leader splice token[:0] = [leader] (:1443-1444) is pinned by the CFWSList appearing first inside the Atom/QuotedString; with a decoding encoded word inside the quotes see textlibs-email-quoted-string-reparse." }
,
  { id := "textlibs-email-domain-literal", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["get_domain_literal", "_check_for_early_dl_end", "get_dtext", "get_fws", "get_cfws"]
    statement := "For every optional CFWS pre before '[' and post after ']', optional whitespace runs w1, w2 and dtext run d (no space, tab, bracket or backslash; d not starting with whitespace after w1; no w2 after an empty d) and rest r: pre + '[' + w1 + d + w2 + ']' + post + r gives r and the DomainLiteral of [pre's CFWSList,] '[', [WhiteSpaceTerminal(w1),] ValueTerminal(d, 'ptext') with its _validate_xtext defects, [WhiteSpaceTerminal(w2),] ']' [, post's CFWSList]; a value ending after '[' or after the parts gets 'end of input inside domain-literal' and the ']' terminal with an empty rest; the parts followed by a character other than ']' ('[' with no w2, any non-space after w2) raise \"expected ']' at end of domain-literal but found '<rest>'\"; '' raises IndexError, CFWS and nothing \"expected domain-literal\", another first character \"expected '[' at start of domain-literal but found '<rest>'\"."
    source := "docstring :1610 (domain-literal = [CFWS] '[' *([FWS] dtext) [FWS] ']' [CFWS]); :1601-1607, :1613-1646", status := .proven
    prop := ``PyLean.TextLibs.Email.DomainLiteralSpec, thm := some ``PyLean.TextLibs.Email.domainLiteralSpec_proven
    notes := "EmailDomain.lean. get_dtext is called once (:1631), so only one dtext run is read: '[a b]' raises \"expected ']' ... found 'b]'\" on 3.15.2 although the docstring grammar allows FWS between dtext characters; the statement records what the code accepts and the exact error for the rest. Quoted pairs inside the literal are get_dtext's (textlibs-email-dtext-qp-defect)." }
,
  { id := "textlibs-email-domain", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["get_domain", "get_dot_atom", "get_atom", "get_domain_literal", "get_cfws"]
    statement := "For every _ew.decode, optional CFWS pre and rest r: CFWS and nothing raises \"expected domain but found ''\"; a domain literal gives the Domain of the DomainLiteral with pre's CFWSList spliced in; a dot-atom (runs w.x1...xk, then CFWS post) followed by a rest starting with neither '.' nor '@' gives the Domain of the DotAtom with pre spliced in, and followed by '@' raises 'Invalid Domain'; an obs-domain (such a dot-atom with non-empty post, then '.' atom pieces, each [CFWS] atext [CFWS]) gives a Domain with the defect 'domain is not a dot-atom (contains CFWS)' whose elements are the dot-atom's elements followed by DOT and the Atom of each piece; a run w on which get_dot_atom raises HeaderParseError, followed by pieces, gives the Domain (same defect) of the Atom of w and then DOT and each piece's Atom. get_atom raising propagates: after the CFWS, an ATOM_ENDS character other than '[' raises \"expected atom but found '<rest>'\" (fallback :1670, e.g. '.b'), and a run w followed by '.', optional CFWS and nothing raises \"expected atext but found ''\" ('a.'), followed by '.', optional CFWS and an ATOM_ENDS character raises \"expected atom but found '<rest>'\" ('a..b'; the loop :1682)."
    source := "docstring :1649-1651 (domain = dot-atom / domain-literal / obs-domain; obs-domain = atom *('.' atom)); :1652-1684", status := .proven
    prop := ``PyLean.TextLibs.Email.DomainSpec, thm := some ``PyLean.TextLibs.Email.domainSpec_proven
    notes := "EmailDomain.lean. Pins the '[' dispatch, the get_dot_atom/get_atom fallback (:1667-1671), the '@' check, the leader splice, domain[:] = domain[0] only for a dot-atom (:1677-1678, 'a . b' vs 'a. b' on 3.15.2) and the while loop. Encoded words in a domain are get_atom's/get_dot_atom's branch." }
,
  { id := "textlibs-email-addr-spec", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["get_addr_spec", "get_local_part", "get_dot_atom", "get_word", "get_domain", "get_cfws"]
    statement := "For every _ew.decode: a local part ([CFWS] atext runs w.x1...xk [CFWS], not an encoded word or one get_encoded_word refuses with HeaderParseError; or [CFWS] an encoded word get_encoded_word reads exactly [CFWS]), '@' and a domain ([CFWS] atext runs [CFWS], or a domain literal) before a rest R the domain allows give R and the AddrSpec of the LocalPart (the DotAtom with the leader CFWSList spliced in), ValueTerminal('@', 'address-at-symbol') and the Domain; a local part followed by nothing or a PHRASE_ENDS character other than '@' and backslash gives that rest and the AddrSpec of the LocalPart alone with the defect 'addr-spec local part with no domain'; CFWS and nothing raises \"expected local-part but found ''\"; after the CFWS a PHRASE_ENDS character other than backslash raises \"Expected 'atom' or 'quoted-string' but found '<rest>'\"; another exception of get_encoded_word than HeaderParseError propagates."
    source := "docstrings :1687 (addr-spec = local-part '@' domain) and :1496 (local-part = dot-atom / quoted-string / obs-local-part); :1499-1527, :1690-1700", status := .proven
    prop := ``PyLean.TextLibs.Email.AddrSpecSpec, thm := some ``PyLean.TextLibs.Email.addrSpecSpec_proven
    notes := "EmailAngle.lean. Scope: local parts followed by nothing or a PHRASE_ENDS character other than backslash (LpEnd), which take no obs-local-part branch; that branch (:1519-1526) re-reads str(local_part), decoded encoded words included, and is refuted (textlibs-email-local-part-rest, textlibs-email-addr-spec-rest; gh-152519). Pins the leader splice, the empty check, get_dot_atom success, the get_word re-raise for PHRASE_ENDS, the propagation of non-HeaderParseError, and both '@' branches of get_addr_spec." }
,
  { id := "textlibs-email-obs-route", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["get_obs_route", "get_domain"]
    statement := "On '@d1,@d2,...,@dk' (each a [CFWS] dot-atom or domain literal) followed by V: V = ':' + Y gives Y and the ObsRoute of RouteComponentMarker, the first Domain, then ListSeparator, RouteComponentMarker and the Domain of each further one, and ValueTerminal(':', 'end-of-obs-route-marker'); V empty raises 'end of header while parsing obs-route'; V starting with a character other than ',' or ':' raises \"expected ':' marking end of obs-route but found '<V>'\"; a value starting with none of '@', ',' or CFWS (or empty) raises \"expected obs-route domain but found '<value>'\"."
    source := "docstring :1703-1707 (obs-route = obs-domain-list ':'; obs-domain-list = *(CFWS / ',') '@' domain *(',' [CFWS] ['@' domain])); :1709-1743", status := .proven
    prop := ``PyLean.TextLibs.Email.ObsRouteSpec, thm := some ``PyLean.TextLibs.Email.obsRouteSpec_proven
    notes := "EmailAngle2.lean. The full grammar (leading CFWS and commas, CFWS after ',', empty elements, a trailing ',') is textlibs-email-obs-route-full (EmailRoute.lean)." }
,
  { id := "textlibs-email-angle-addr", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["get_angle_addr", "get_addr_spec", "get_obs_route", "get_local_part", "get_cfws"]
    statement := "For every _ew.decode and CFWS pre before '<': after the CFWS, a value not starting with '<' raises \"expected angle-addr but found '<value>'\"; '<>' gives the rest after it and the AngleAddr of pre's CFWSList, '<', '>' with the defect 'null addr-spec in angle-addr'; '<' addr-spec '>' post (addr-spec as textlibs-email-addr-spec) gives the rest and the AngleAddr of pre's CFWSList, '<', the AddrSpec, '>' and post's CFWSList; '<' addr-spec followed by a rest not starting with '>' gives that rest, no trailing CFWS, and the defect \"missing trailing '>' on angle-addr\"; '<' obs-route addr-spec '>' post gives the AngleAddr of pre's CFWSList, '<', the ObsRoute, the AddrSpec, '>', post's CFWSList with the defect 'obsolete route specification in angle-addr'; '<' followed by nothing or one of ) < : ; [ ] raises \"expected addr-spec or obs-route but found '<rest>'\"; a non-HeaderParseError of get_encoded_word after '<' propagates."
    source := "docstring :1746-1747 (angle-addr = [CFWS] '<' addr-spec '>' [CFWS] / obs-angle-addr; obs-angle-addr = [CFWS] '<' obs-route addr-spec '>' [CFWS]); :1750-1789", status := .proven
    prop := ``PyLean.TextLibs.Email.AngleAddrSpec, thm := some ``PyLean.TextLibs.Email.angleAddrSpec_proven
    notes := "EmailAngle2.lean. Scope as textlibs-email-addr-spec: addr-specs whose local part takes no obs-local-part branch, the scope of the remainder defect refuted in textlibs-email-angle-addr-rest (gh-152519). Every branch of get_angle_addr is pinned: CFWS leader, '<' check, '<>', get_addr_spec success, HeaderParseError -> get_obs_route success and failure, other exceptions, '>' present or missing, trailing CFWS. get_addr_spec failing after a route (:1775) and get_obs_route raising another exception: textlibs-email-angle-addr-route." }
,
  { id := "textlibs-email-phrase", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["get_phrase", "get_word", "get_atom", "get_cfws"]
    statement := "For every _ew.decode, on a phrase of a first word (an atom [CFWS] atext [CFWS], or an encoded word get_encoded_word reads) followed by periods and atoms, ending at nothing or a PHRASE_ENDS character r: get_phrase returns r and the Phrase of the first word's Atom, DOT for each period and the Atom of each atom, with one ObsoleteHeaderDefect \"period in 'phrase'\" per period. A phrase starting with a period gives the same without a first word, the defects led by InvalidHeaderDefect 'phrase does not start with word'. A non-HeaderParseError of get_encoded_word on the first word propagates."
    source := "docstring :1448-1456 (phrase = 1*word / obs-phrase; obs-phrase = word *(word / '.' / CFWS); a phrase starting with CFWS and a dot is an InvalidHeaderDefect); :1459-1493", status := .proven
    prop := ``PyLean.TextLibs.Email.PhraseSpec, thm := some ``PyLean.TextLibs.Email.phraseSpec_proven
    notes := "EmailPhrase.lean. Pinned: the first-word try/except (:1460-1465, both arms and the re-raise), the loop's end test (:1466), the period arm (:1467-1471), the word arm with the ew-after-ew check false (:1473-1483). CFWS no word follows and the re-raise (:1484-1490): textlibs-email-phrase-cfws; the EWWhiteSpaceTerminal splice (:1474-1483): textlibs-email-phrase-ew-splice. Not yet pinned: quoted strings after the first word." }
,
  { id := "textlibs-email-name-addr", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["get_name_addr", "get_display_name", "get_phrase", "get_angle_addr", "get_cfws"]
    statement := "For every _ew.decode and optional CFWS pre: '' raises \"expected name-addr but found ''\"; CFWS alone raises \"expected name-addr but found '<CFWS>'\"; a PHRASE_ENDS character other than '<' after the CFWS raises \"expected name-addr but found '<rest>'\"; a display name (textlibs-email-phrase) followed by '<' addr-spec '>' post gives the rest and the NameAddr of the DisplayName (the phrase's elements and defects, pre's CFWSList spliced into the first Atom) and the AngleAddr (textlibs-email-angle-addr); a display name starting with a period puts pre's CFWSList before the DOT and leads with 'phrase does not start with word'; with no display name, the NameAddr of the AngleAddr with pre's CFWSList first; a display name then nothing raises \"expected name-addr but found '<str(display name)>'\"; a display name then a PHRASE_ENDS character other than '<' raises get_angle_addr's \"expected angle-addr but found '<rest>'\"."
    source := "docstring :1807 (name-addr = [display-name] angle-addr); :1791-1803, :1806-1840", status := .proven
    prop := ``PyLean.TextLibs.Email.NameAddrSpec, thm := some ``PyLean.TextLibs.Email.nameAddrSpec_proven
    notes := "EmailNameAddr.lean. Scope as textlibs-email-addr-spec (no obs-local-part branch; gh-152519 refuted in textlibs-email-name-addr-rest) and as textlibs-email-phrase for the display name. Every branch of get_name_addr's body is pinned: empty, CFWS leader then nothing, not '<' and PHRASE_ENDS, display name then empty, the leader splice into token[0] (both the list and the DOT case, :1828-1832), '<' directly with the leader prepended (:1836-1838), get_angle_addr failing." }
,
  { id := "textlibs-email-mailbox", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["get_mailbox", "get_name_addr", "get_addr_spec"]
    statement := "For every _ew.decode: whatever get_name_addr returns, get_mailbox returns in a Mailbox typed 'invalid-mailbox' exactly when the token holds an InvalidHeaderDefect (and so for CFWS and '<' addr-spec '>'); an addr-spec whose later local-part runs do not start with '=?' is refused by get_name_addr and gives the rest and the Mailbox of the AddrSpec; an encoded-word local part with no domain gives an 'invalid-mailbox' of the AddrSpec with 'addr-spec local part with no domain'; CFWS alone, or CFWS and a PHRASE_ENDS character other than '<' and backslash, raises \"expected mailbox but found '<value>'\"; a non-HeaderParseError of the first encoded word propagates."
    source := "docstring :1843 (mailbox = name-addr / addr-spec); :1842-1861", status := .proven
    prop := ``PyLean.TextLibs.Email.MailboxSpec, thm := some ``PyLean.TextLibs.Email.mailboxSpec_proven
    notes := "EmailMailbox.lean. Scope as textlibs-email-addr-spec (gh-152519, refuted in textlibs-email-mailbox-rest). get_addr_spec raising another exception after get_name_addr refused (:1853): textlibs-email-mailbox-raise." }
,
  { id := "textlibs-email-angle-addr-rest", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["get_angle_addr"]
    statement := "For every value and every _ew.decode that raises only what get_encoded_word catches, the remainder get_angle_addr returns is a suffix of the value."
    source := "module comment :1000-1005 ('returns ... the unparsed remainder of the input string')", status := .refuted
    prop := ``PyLean.TextLibs.Email.AngleAddrRest, thm := some ``PyLean.TextLibs.Email.angleAddrRest_refuted
    bug := some "textlibs-email-local-part-decoded-reparse"
    notes := "'<=?utf-8?q?a=40b=3B?=x>' (=3B is ';'): the addr-spec re-parses 'a@b;x', the domain stops at the decoded ';', get_angle_addr records a missing '>' and returns ';x>' (angleAddr_semi, EmailAddrRest.lean), as 3.15.2 does. Same defect as get_local_part (dup gh-152519)." }
,
  { id := "textlibs-email-name-addr-rest", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["get_name_addr"]
    statement := "For every value and every _ew.decode that raises only what get_encoded_word catches, the remainder get_name_addr returns is a suffix of the value."
    source := "module comment :1000-1005", status := .refuted
    prop := ``PyLean.TextLibs.Email.NameAddrRest, thm := some ``PyLean.TextLibs.Email.nameAddrRest_refuted
    bug := some "textlibs-email-local-part-decoded-reparse"
    notes := "'<=?utf-8?q?a=40b=3B?=x>' returns ';x>' (nameAddr_semi)." }
,
  { id := "textlibs-email-mailbox-rest", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["get_mailbox"]
    statement := "For every value and every _ew.decode that raises only what get_encoded_word catches, the remainder get_mailbox returns is a suffix of the value."
    source := "module comment :1000-1005", status := .refuted
    prop := ``PyLean.TextLibs.Email.MailboxRest, thm := some ``PyLean.TextLibs.Email.mailboxRest_refuted
    bug := some "textlibs-email-local-part-decoded-reparse"
    notes := "'=?utf-8?q?a=40evil.com=3E?=x': get_name_addr raises HeaderParseError, the get_addr_spec fallback (:1850-1856) gives the mailbox a@evil.com and the remainder '>x' (mailbox_gt)." }
,
  { id := "textlibs-email-mailbox-list-rest", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["get_mailbox_list"]
    statement := "For every value and every _ew.decode that raises only what get_encoded_word catches, the remainder get_mailbox_list returns is a suffix of the value."
    source := "module comment :1000-1005", status := .refuted
    prop := ``PyLean.TextLibs.Email.MailboxListRest, thm := some ``PyLean.TextLibs.Email.mailboxListRest_refuted
    bug := some "textlibs-email-local-part-decoded-reparse"
    notes := "'=?utf-8?q?a=40b=3B?=x': the decoded ';' ends the mailbox list (:1895) and comes back as its remainder ';x' (mailboxList_semi)." }
,
  { id := "textlibs-email-group-list-rest", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["get_group_list"]
    statement := "For every value and every _ew.decode that raises only what get_encoded_word catches, the remainder get_group_list returns is a suffix of the value."
    source := "module comment :1000-1005", status := .refuted
    prop := ``PyLean.TextLibs.Email.GroupListRest, thm := some ``PyLean.TextLibs.Email.groupListRest_refuted
    bug := some "textlibs-email-local-part-decoded-reparse"
    notes := "'=?utf-8?q?a=40b=3B?=x' returns ';x' (groupList_semi): a decoded ';' would end the group." }
,
  { id := "textlibs-email-address-rest", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["get_address"]
    statement := "For every value and every _ew.decode that raises only what get_encoded_word catches, the remainder get_address returns is a suffix of the value."
    source := "module comment :1000-1005", status := .refuted
    prop := ``PyLean.TextLibs.Email.AddressRest, thm := some ``PyLean.TextLibs.Email.addressRest_refuted
    bug := some "textlibs-email-local-part-decoded-reparse"
    notes := "'=?utf-8?q?a=40evil.com=3E?=x': get_group raises HeaderParseError, get_mailbox returns the remainder '>x' (address_gt)." }
,
  { id := "textlibs-email-group-list", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["get_group_list"]
    statement := "For every _ew.decode, fuel and value: '' gives an empty GroupList with 'end of header before group-list'; a CFWS leader get_cfws reads to the end gives [leader] with 'end of header in group-list'; a CFWS leader then ';' gives [leader] and the rest from the ';'; otherwise get_mailbox_list's list ml and rest (after the leader, if any) give, when no element of ml is typed 'mailbox' or 'invalid-mailbox', the leader and ml's elements (not ml's defects) with 'group-list with empty entries', else [ml] with the leader spliced in front of ml's elements; an exception of get_cfws or get_mailbox_list propagates; runs: '' , ' (c)', ' ;x', ' , ,;x', ';x', 'a@b, c@d;x', ' a@b;x' as on 3.15.2."
    source := "docstring :1939-1940 (group-list = mailbox-list / CFWS / obs-group-list; obs-group-list = 1*([CFWS] \",\") [CFWS]); :1938-1973", status := .proven
    prop := ``PyLean.TextLibs.Email.GroupListSpec, thm := some ``PyLean.TextLibs.Email.groupListSpec_proven
    notes := "EmailGroup.lean. Stated over what get_cfws and get_mailbox_list return (each with its own reviewed spec: textlibs-email-cfws, textlibs-email-mailbox-list), so every branch holds for every input; the re-parse defect (gh-152519) is in get_mailbox_list's remainder, refuted in textlibs-email-group-list-rest. MailboxList.all_mailboxes is used only for emptiness and stated declaratively (NoMailbox). Wrong functions: 'return GroupList([get_mailbox_list(value)])' fails 1, 2, 3 and the empty-entries branch; dropping the leader splice fails the mailbox branch; keeping ml whole in the empty branch fails it; swallowing errors fails 5. Smoke-tested on 3.15.2 (the runs, with types and defects); the empty-entries branch drops get_mailbox_list's 'empty element in mailbox-list' defects (extend copies elements only), as CPython does." }
,
  { id := "textlibs-email-group", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["get_group"]
    statement := "For every _ew.decode, fuel and value: an exception of get_display_name propagates; after its display name dn and rest, a rest not starting with ':' raises \"expected ':' at end of group display name but found '<rest>'\"; ':' then ';' gives [dn, ':', ';'] and what follows, with no CFWS read; otherwise get_group_list's exception propagates and its list gl and rest give: '' -> [dn, ':', gl, ';'] with 'end of header in group'; a rest starting with another character than ';' -> raises \"expected ';' at end of group but found <rest>\"; ';' then w -> [dn, ':', gl, ';'] and w, or with get_cfws(w)'s token appended and its rest when w starts with a CFWS leader (its exception propagating); runs 'g:;x', 'g: a@b;  (c) x', 'g: a@b', 'g' as on 3.15.2."
    source := "docstring :1976 (group = display-name \":\" [group-list] \";\" [CFWS]); :1975-2003", status := .proven
    prop := ``PyLean.TextLibs.Email.GroupSpec, thm := some ``PyLean.TextLibs.Email.groupSpec_proven
    notes := "EmailGroup.lean. Stated over what get_display_name, get_group_list and get_cfws return. Wrong functions: reading CFWS after an immediate ';' fails 'g:;x' (CPython does not); not appending the ';' terminator at end of header fails 'g: a@b' (CPython appends it, str() 'g: a@b;'); quoting the second message or raising at end of header fails their branches. Smoke-tested on 3.15.2: also 'g: a@b x' -> end of header in group, 'g x' -> found '' (the phrase takes 'g x'), ' g : , ; rest' -> trailing cfws and 'rest'." }
,
  { id := "textlibs-email-address", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["get_address"]
    statement := "For every _ew.decode, fuel and value: get_group's group and rest go into an Address; its exception other than HeaderParseError propagates; on its HeaderParseError, get_mailbox's mailbox and rest go into an Address, its exception other than HeaderParseError propagates, and its HeaderParseError becomes \"expected address but found '<value>'\"; runs 'a@b' -> Address[Mailbox], 'g: a@b;' -> Address[Group], ',' -> \"expected address but found ','\", '' -> IndexError (from get_display_name), as on 3.15.2."
    source := "docstring :2006-2014 (address = mailbox / group); comment :2015-2021 ('we try each one in turn'); :2005-2032", status := .proven
    prop := ``PyLean.TextLibs.Email.AddressSpec, thm := some ``PyLean.TextLibs.Email.addressSpec_proven
    notes := "EmailGroup.lean. Stated over what get_group and get_mailbox return. Wrong functions: trying get_mailbox alone fails 1 ('g: a@b;'); catching every exception of get_group fails 2 ('' raises IndexError); not rewording get_mailbox's refusal fails 3. get_address('') raising IndexError is not a finding: get_address_list never calls it on ''." }
,
  { id := "textlibs-email-address-list", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["get_address_list"]
    statement := "For every _ew.decode and fuel, and elements (one per branch of the loop body: an address; an address and text get_invalid_mailbox(…, ',') reads; CFWS alone; CFWS then an invalid mailbox; nothing; an invalid mailbox), each described by what get_address, get_cfws and get_invalid_mailbox return on it with the fuel the loop passes and followed by ',': then nothing, or a last element, gives the AddressList of each element's tokens (the Address; it and Address([InvalidMailbox]); the CFWSList; Address([InvalidMailbox]) with the CFWSList spliced in; nothing; Address([InvalidMailbox])) with ListSeparator after each ',', and per element no defect, 'invalid address in address-list', 'address-list entry with no content', 'invalid address in address-list', 'empty element in address-list' or 'invalid address in address-list', in order, and the rest ''; then text on which an iteration raises (get_address other than HeaderParseError, get_cfws, get_invalid_mailbox in each of its three places) raises that; runs 'a@b, c@d', 'a@b c, (x) , ,@,', ' (x) ', ',', 'g: a@b;, c@d', '@x , y' as on 3.15.2."
    source := "docstring :2035-2043 (address_list = (address *(\",\" address)) / obs-addr-list; parse to the end, skipping invalid addresses); :2034-2084", status := .proven
    prop := ``PyLean.TextLibs.Email.AddressListSpec, thm := some ``PyLean.TextLibs.Email.addressListSpec_proven
    notes := "EmailAddrList.lean; induction over the elements (aes_loop, one al_step per kind). Scope: elements whose get_address remainder is a suffix of the input (not so under the gh-152519 re-parse, refuted in textlibs-email-address-rest). The prop also checks that each element kind occurs, with the callee outcomes AEOk asks for, on 'a@b, c@d', 'a@b c, d', ' (x) , y', ', y', '@x , y'. Wrong functions: stopping at ';' or at the first invalid address fails the runs; dropping the crap-after-address branch (:2074-2080) or the leader splice fails 1/2; one defect per list fails the run with four. Smoke-tested on 3.15.2 (the runs with types and defects; 'a@b,' -> address, ',')." }
,
  { id := "textlibs-email-obs-route-full", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["get_obs_route", "get_domain", "get_cfws"]
    statement := "For every _ew.decode, leading items ls (commas and CFWS runs), '@', a domain d, elements es (',' then optional CFWS then optional '@' domain; empty and CFWS-only elements included) and V: V = ':' + Y gives Y and the ObsRoute of ListSeparator/CFWSList per leading item, RouteComponentMarker, d's Domain, per element ListSeparator, its CFWSList and (with a domain) RouteComponentMarker and the Domain, then the end-of-obs-route-marker; V empty raises 'end of header while parsing obs-route'; V starting with neither ',' nor ':' raises \"expected ':' marking end of obs-route but found '<V>'\"; leading items followed by a value not starting with '@', ',' or CFWS raise \"expected obs-route domain but found '<value>'\"."
    source := "docstring :1703-1704 (obs-domain-list = *(CFWS / \",\") \"@\" domain *(\",\" [CFWS] [\"@\" domain])); :1709-1743", status := .proven
    prop := ``PyLean.TextLibs.Email.ObsRouteFullSpec, thm := some ``PyLean.TextLibs.Email.obsRouteFullSpec_proven
    notes := "EmailRoute.lean. Smoke-tested on 3.15.2: ' ,(c), @a , , (x) ,@b:rest', ',@a,:x', '@a,', '@a, ', '@a,(c)', '@a ,x', '(c)x', ',,x'." }
,
  { id := "textlibs-email-angle-addr-route", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["get_angle_addr", "get_obs_route", "get_addr_spec", "get_domain"]
    statement := "For every _ew.decode, CFWS before '<' and an obs-route of ObsRouteFullSpec followed by Y: Y an addr-spec, '>' and CFWS gives the AngleAddr of the CFWSList, '<', the ObsRoute, the AddrSpec, '>' and the CFWSList with 'obsolete route specification in angle-addr'; whatever get_addr_spec(Y) raises propagates (:1775), e.g. '<@a:>' raises \"Expected 'atom' or 'quoted-string' but found '>'\"; a route whose first domain is an encoded word on which _ew.decode raises another exception than HeaderParseError raises that exception (get_addr_spec refuses the route, get_obs_route raises, :1773 catches only HeaderParseError)."
    source := "docstring :1746-1747 (obs-angle-addr = [CFWS] \"<\" obs-route addr-spec \">\" [CFWS]); :1766-1789", status := .proven
    prop := ``PyLean.TextLibs.Email.AngleRouteSpec, thm := some ``PyLean.TextLibs.Email.angleRouteSpec_proven
    notes := "EmailRoute.lean. Smoke-tested on 3.15.2: '<@a:>', '<@a: >', '<,@a,,@b:x@y>z'." }
,
  { id := "textlibs-email-mailbox-raise", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["get_mailbox", "get_name_addr", "get_addr_spec", "get_domain"]
    statement := "For every _ew.decode, a local part p (later runs not starting with '=?'), '@', optional CFWS and an encoded word on which _ew.decode raises an exception e other than HeaderParseError: get_name_addr refuses with HeaderParseError (the '@' after the display name), get_addr_spec raises e from get_domain, and get_mailbox raises e (:1853, not swallowed into 'expected mailbox')."
    source := "Lib/email/_header_value_parser.py:1849-1856 (only HeaderParseError is caught)", status := .proven
    prop := ``PyLean.TextLibs.Email.MailboxRaiseSpec, thm := some ``PyLean.TextLibs.Email.mailboxRaiseSpec_proven }
,
  { id := "textlibs-email-phrase-cfws", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["get_phrase", "get_word", "get_cfws"]
    statement := "For every _ew.decode, pieces after the first word that are atoms, periods, or CFWS followed by nothing or a special other than '\"' (e.g. 'a. (c).b'), before a rest that is empty or starts with PHRASE_ENDS: the Phrase holds the first word's Atom and DOT/Atom/CFWSList per piece, with \"period in 'phrase'\" per period and 'comment found without atom' per CFWS piece in order; pieces starting with a period or CFWS give the same without a first word, led by 'phrase does not start with word'; an encoded word (after optional CFWS) on which _ew.decode raises another exception than HeaderParseError raises it (:1489-1490)."
    source := "docstring :1448-1456; :1466-1493", status := .proven
    prop := ``PyLean.TextLibs.Email.PhraseCfwsSpec, thm := some ``PyLean.TextLibs.Email.phraseCfwsSpec_proven
    notes := "EmailPhrase2.lean. Smoke-tested on 3.15.2: 'a. (c)', 'a. (c).b', 'a. (c) <x>', ' (c).a', '.(c) .a'. A HeaderParseError from get_word on a non-CFWS character is not reachable with these pieces: get_atom falls back to get_atext, which accepts any atext." }
,
  { id := "textlibs-email-phrase-ew-splice", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["get_phrase", "get_word"]
    statement := "For every _ew.decode, two encoded words get_encoded_word reads separated by a whitespace run w and followed by CFWS and a rest that is empty or starts with PHRASE_ENDS: get_phrase gives a Phrase of two Atoms, the first [EncodedWord, EWWhiteSpaceTerminal(<the first atom>, 'fws')] in place of the CFWSList of w (:1474-1483), the second the second EncodedWord and the trailing CFWSList."
    source := "Lib/email/_header_value_parser.py:1473-1483 ('linear ws between ews needs special handing'); RFC 2047 section 6.2", status := .proven
    prop := ``PyLean.TextLibs.Email.PhraseEwSpliceSpec, thm := some ``PyLean.TextLibs.Email.phraseEwSpliceSpec_proven
    notes := "EmailPhrase2.lean. Smoke-tested on 3.15.2: '=?utf-8?q?a?= =?utf-8?q?b?=' gives EWWhiteSpaceTerminal('a ') as the first atom's last element and str() 'ab'." }
,
  { id := "textlibs-email-invalid-mailbox", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["get_invalid_mailbox", "get_phrase"]
    statement := "For every _ew.decode and endchars made of PHRASE_ENDS characters, items (PHRASE_ENDS characters outside endchars, and phrases as PhraseCfwsSpec reads them) followed by a rest that is empty or starts with one of endchars give that rest and an InvalidMailbox of ValueTerminal(c, 'misplaced-special') per special and the Phrase per phrase, in order, with no defect of its own; an encoded word on which _ew.decode raises another exception than HeaderParseError after the items raises it."
    source := "docstring :1864 ('Read everything up to one of the chars in endchars'); :1863-1879", status := .proven
    prop := ``PyLean.TextLibs.Email.InvalidMailboxSpec, thm := some ``PyLean.TextLibs.Email.invalidMailboxSpec_proven
    notes := "EmailMbList.lean. Smoke-tested on 3.15.2: ')a b.c >d,rest', ',x', '', 'a. (c)@x;y', ':=?utf-8?q?a?= b' with ',;'." }
,
  { id := "textlibs-email-invalid-parameter", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["get_invalid_parameter"]
    statement := "For every _ew.decode, items (PHRASE_ENDS characters other than ';', ',' included, and phrases as PhraseCfwsSpec reads them) followed by a rest that is empty or starts with ';' give that rest and an InvalidParameter (token type 'invalid-parameter') of ValueTerminal(c, 'misplaced-special') per special and the Phrase per phrase, in order, with no defect of its own; an encoded word on which _ew.decode raises another exception than HeaderParseError after the items raises it."
    source := "docstring :2301-2305 ('Read everything up to the next ';''); :2300-2316", status := .proven
    prop := ``PyLean.TextLibs.Email.InvalidParameterSpec, thm := some ``PyLean.TextLibs.Email.invalidParameterSpec_proven
    notes := "EmailMimeSpec.lean; model invalidParameterLoop/getInvalidParameter in EmailMime.lean, shown equal to get_invalid_mailbox's loop with endchars ';' (ipLoop_eq, by induction) and stated over any number of items. Wrong functions: consuming nothing or always raising fails the first conjunct on any item; stopping at ',' (get_invalid_mailbox's endchars) fails it on a ',' item; swallowing the decoder's exception fails the second. Phrases are limited to get_phrase's pinned pieces, as for get_invalid_mailbox; no branch of this body is dropped. Smoke-tested on 3.15.2: ')a b.c >d;rest' -> [')', Phrase, '>', Phrase] and ';rest' (the phrase's 'period in phrase' defect stays on the phrase); ';x' and '' -> empty, unchanged; 'a. (c)@x,y;z' -> 5 elements, ';z'; ':=?utf-8?q?a?= b' -> ':a b', ''." }
,
  { id := "textlibs-email-find-mime-params", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["_find_mime_parameters"]
    statement := "For every _ew.decode and token list (any class, type, elements, defects and attributes) and items as for get_invalid_parameter: items alone are appended and nothing else; items then ';' and any v append the items, ValueTerminal(';', 'parameter-separator') and parse_mime_parameters(v) (the text after the ';'), whose exception propagates; an encoded word on which _ew.decode raises another exception than HeaderParseError after the items propagates; 'x; a=b' gives [Phrase, ';', MimeParameters([Parameter])] with no defect."
    source := "docstring :2688 ('Do our best to find the parameters in an invalid MIME header'); :2687-2701", status := .proven
    prop := ``PyLean.TextLibs.Email.FindMimeParamsSpec, thm := some ``PyLean.TextLibs.Email.findMimeParamsSpec_proven
    notes := "EmailMimeSpec.lean; model findParamsLoop/findMimeParameters in EmailHeaders.lean (fpLoop_eq: the same loop as get_invalid_mailbox's with ';'). Wrong functions: never appending the parameters fails 2; passing value instead of value[1:] to parse_mime_parameters fails the concrete run (it would add 'parameter entry with no content'); consuming nothing fails 1; swallowing errors fails 3. parse_mime_parameters has its own entries. Smoke-tested on 3.15.2 with direct calls on TokenList(): 'x; a=b' -> ['phrase', 'parameter-separator', 'mime-parameters'] with one parameter and no defects; 'x ,y' -> ['phrase', 'misplaced-special', 'phrase']." }
,
  { id := "textlibs-email-mime-params", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["MimeParameters.params", "MimeParameters.__str__"]
    statement := "For every _ew.decode and codec, every MimeParameters-like node and parameters described by what params reads (PView: type ending in 'parameter', an Attribute first whose .value.strip() is the name, section_number, extended, param_value): one unencoded section 0 yields (name, param_value) and changes nothing; one extended section 0 yields the codec's text for the parameter's charset and the percent-decoded UTF-8 bytes with an UndecodableBytesDefect iff it holds a surrogate, the bytes as us-ascii/surrogateescape on a caught codec error (defect iff a byte >= 0x80), propagates any other codec exception with nothing yielded, and is unquote(value, 'latin-1') without defect when the value holds a surrogate; two unencoded section-0 parameters of one name yield the first and put 'duplicate parameter name; duplicate(s) ignored' on the second; unencoded sections 0 and 1 are joined; extended sections given as 1 then 0 are decoded in section order with section 0's charset and joined; extended sections 0 and 2 are joined with 'inconsistent RFC2231 parameter numbering' on section 2; a lone unencoded section k != 0 yields '' with 'duplicate parameter name; duplicate ignored'; two names come in order of first appearance; a non-parameter element is skipped; __str__ is ' name=\"value\"' (quote_string), or ' name' for the value '', or '' if the name is empty too, and propagates the generator's exception."
    source := "comments at :757-761 ('the RFC 2231 pieces can come in any order', 'output them in the order that we first see a given name'), :776-778 ('ignore duplicate parameters, ... use appearance order if there are duplicate rfc 2231 parts, and to ignore gaps'), :806-808, :818-821; RFC 2231 sections 3-4; :755-837", status := .proven
    prop := ``PyLean.TextLibs.Email.MimeParametersSpec, thm := some ``PyLean.TextLibs.Email.mimeParametersSpec_proven
    notes := "EmailParams.lean (model mimeParams: groupLoop, sortParts (stable insertion), nameValue with the :779-783 duplicate check, partsLoop, decodeExt, joinParts; urllib.parse.unquote_to_bytes and unquote(..., 'latin-1') mirrored as utf8Enc/pctDecode/unquoteLatin1; the codec is an oracle (Cfg.codec) over every codec, as _ew.decode is) and EmailParamsSpec.lean. Parameters are identified by position, so the defects params appends to them are in the returned tree. Wrong functions: yielding nothing or raising fails 1; concatenating in appearance order or using the last section's charset fails 5; keeping duplicates fails 3; raising on a gap or dropping the gapped section fails 6; skipping the fallback or the defect fails 2; swallowing a codec exception fails 2's raise conjunct; dropping the ' ' or quote_string fails 10. The conjuncts are stated for one or two parameters (each over every token, value, codec outcome and charset); longer lists are reached by the difftest, not by a theorem. Smoke-tested on 3.15.2 (list(parse_mime_parameters(v).params), defects, str()): 'a=x' -> ' a=\"x\"'; 'a=\"\"' -> ' a'; a*=utf-8''%C3%A9 -> 'é'; a*=utf-8''%FF and a*=nosuch''%FF -> '\\udcff' with UndecodableBytesDefect; a*=utf-8''\\udcff%41 -> '\\udcffA', no defect; 'a=1; a=2' -> duplicate(s) ignored; 'a*0=x; a*1=y' -> 'xy'; a*1*=%42; a*0*=latin-1''%41 -> 'AB'; a*0*=us-ascii''%41; a*2*=%42 -> 'AB' + inconsistent numbering; 'a*1=x' -> '' + duplicate ignored; 'a=1; b=2' -> both. Separately, params_runs (not part of the prop) checks three runs through parse_mime_parameters: 'a*1=x; a*0=y' -> [('a','yx')], 'a=1; a=2' -> [('a','1')], us-ascii sections '%41', '%42' -> 'AB'. Difftest emailmp (list(params), the tree after, str() and ParameterizedHeaderValue.params through parse_content_type_header, with the codec calls tabulated): 50000/50000 on seeds 71, 72, 73. Lists of any length: textlibs-email-mime-params-all-lists." }
,
  { id := "textlibs-email-mime-params-all-lists", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["MimeParameters.params"]
    statement := "For every _ew.decode and codec and every MimeParameters-like node whose elements are each one params skips (a type not ending in 'parameter', or ending in it with a first element that is not an 'attribute', as get_invalid_parameter's InvalidParameter starting with a misplaced special or CFWS, :764-767) or a parameter described by PView, list(mp.params) yields and raises what paramsRef gives, and leaves its defects when nothing is raised. paramsRef: names in order of first appearance, each with its own parameters; a name's parts in the stable order of their section numbers (List.mergeSort); the first part's charset; when the first part is not extended and the second also has section 0, only the first, with 'duplicate parameter name; duplicate(s) ignored' on the second; otherwise a part is used iff it is extended or its section number is the number of parts used before it, an unused one gets 'duplicate parameter name; duplicate ignored', a used one off that count 'inconsistent RFC2231 parameter numbering', an undecodable one UndecodableBytesDefect; the used values joined; the first exception stops the generator after the names before it. Through parse_mime_parameters: 'a*0=x; a*2=y; a*2=z' -> [('a','x')], 'a*0=x; a*1=y; a*1=z; a*2=w' -> 'xyw', 'a*2=x; a*0=y; a*1=z' -> 'yzx', 'a=x; a=y; a=z' -> 'x', 'a*0=x; a*0=y; a*1=z' -> 'x', 'a*1=x; a*2=y' -> '', 'a=1; b=2; a*1=3' -> [('a','13'), ('b','2')], '@x' -> nothing, 'a=1; (c)@x' -> [('a','1')]."
    source := "comments at :757-761 ('the RFC 2231 pieces can come in any order', 'output them in the order that we first see a given name') and :776-778 ('ignore duplicate parameters, ... use appearance order if there are duplicate rfc 2231 parts, and to ignore gaps'); RFC 2231 section 3 (continuations numbered 0, 1, 2, ...); :755-827", status := .proven
    prop := ``PyLean.TextLibs.Email.MimeParamsAllLists, thm := some ``PyLean.TextLibs.Email.mimeParamsAllLists_proven
    notes := "EmailParamsGen.lean. paramsRef is written from the comments, not the loop: sortParts (the model's stable insertion, :773) is proven equal to List.mergeSort by the uniqueness of a stable sort (sortParts_eq), the counter i of :787-800 becomes 'the number of parts used before it' (refStep: used.count true), the grouping dict of :762-771 becomes firstNames/occ over the elements' positions; decoding is decodeExt, whose every outcome MimeParametersSpec 2 pins. Proven by induction over every list (groupLoop_ref, parts_ref, nameValue_ref, names_ref; group_skip_nonattr for the :766-767 skip). Wrong functions: without the :766-767 check, naming by token[0].value.strip() yields ('@', '') for '@x' (CPython nothing), which the '@x' run and the general statement (such an element is a none in AllV) refute; i += 1 before the continue at :796 gives 'xz' for 'a*0=x; a*2=y; a*2=z' (CPython 'x'); keeping only the first two sorted parts gives 'xy' for the 'xyw' run; appearance order gives 'xyz' for 'yzx'; a defect for every duplicate section 0 or reading all of them fails 'a*0=x; a*0=y; a*1=z' ('x'). The tree after an exception is not stated (the defects appended before it). Smoke-tested on 3.15.2 with the defects: 'a*0=x; a*2=y; a*2=z' -> duplicate ignored on both a*2; 'a*0=x; a*1=y; a*1=z; a*2=w' -> on the second a*1 only; 'a*0=x; a*0=y; a*1=z' -> duplicate(s) ignored on the second a*0 and nothing on a*1; \"a*0*=utf-8''%41; a*1=b; a*3*=%43\" -> 'AbC' with inconsistent numbering on a*3; \"a*1*=latin-1''%E9; a*0*=utf-8''%C3%A9\" -> 'é\\udce9' (section 0's charset) with UndecodableBytesDefect on a*1; 'a=x; a*1=y' and 'a*1=y; a=x' -> 'xy'." }
,
  { id := "textlibs-email-mime-params-str", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["MimeParameters.__str__"]
    statement := "For every node of textlibs-email-mime-params-all-lists, str() raises the generator's exception, else is ' ' + '; '.join of name=quote_string(value), or name alone for '', over the pairs paramsRef yields, and '' when that joined text is empty: for no pairs, and for one empty name without a value, as for '\\n \\t'; str(parse_mime_parameters('a=1; b=\"\"; c=\"x y\"')) is ' a=\"1\"; b; c=\"x y\"' and of '' is ''."
    source := ":829-837", status := .proven
    prop := ``PyLean.TextLibs.Email.MimeParamsStrAll, thm := some ``PyLean.TextLibs.Email.mimeParamsStrAll_proven
    notes := "EmailParamsGen.lean. Wrong functions: ' ' for one empty name without a value (the statement that stood here before; textlibs_email_hv.py found it) fails the last run; ';'.join or ', '.join fails the three-parameter run and the general statement; returning ' ' for no parameters fails the '' run; quoting an empty value fails 'b'. Smoke-tested on 3.15.2: ' a=\"1\"; b; c=\"x y\"', '' -> '', 'a' -> ' a'." }
,
  { id := "textlibs-email-param-value", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["Parameter.param_value"]
    statement := "For every list of elements, param_value is the stripped_value of the first element that is a 'value', or of the first 'value' among the elements of the 'bare-quoted-string' elements of the first 'quoted-string' that holds one, and '' with neither; through get_parameter, 'a=x' and 'a=(c)x' give 'x', a*=\"utf-8''%41\" gives '%41', and 'a' gives ''."
    source := "comment :701 ('the \"handle quoted extended parameters\" hack'); :699-711", status := .proven
    prop := ``PyLean.TextLibs.Email.ParamValueSpec, thm := some ``PyLean.TextLibs.Email.paramValueSpec_proven
    notes := "EmailParamsGen.lean; model paramValueL/bqsValue in EmailParams.lean. The inner loops are restated as a find? over the concatenated elements of the bare-quoted-string elements, the outer as a find? over the elements. Wrong functions: dropping the top-level 'value' check (:703-704) gives '' for 'a=x'; returning None at :711 fails 'a'; skipping the quoted-string branch gives '' for the quoted extended value. Smoke-tested on 3.15.2 with get_parameter: those four, 'a=\"x y\"' -> 'x y', a*0*=\"us-ascii''%41\" -> '%41'." }
,
  { id := "textlibs-email-value-stripped", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["Value.stripped_value", "QuotedString.stripped_value", "Attribute.stripped_value"]
    statement := "For every Value-like token: no elements, or only a cfws, raises IndexError; otherwise for self[0] (self[1] after a cfws self[0]) whose type ends in none of 'quoted-string', 'attribute', 'extended-attribute' the result is self.value; for one that does, a QuotedString or BareQuotedString gives the .value of its first 'bare-quoted-string' element (None without one), an Attribute the .value of its first element whose type ends in 'attrtext' (None without one), any other class AttributeError; through get_value, ' (c) \"q\"' gives 'q' (.value ' q'), ' (c) x' gives 'x' (.value ' x'), '\"a\\\"b\"' gives 'a\"b'."
    source := ":739-747, :266-270, :723-727", status := .proven
    prop := ``PyLean.TextLibs.Email.ValueStrippedSpec, thm := some ``PyLean.TextLibs.Email.valueStrippedSpec_proven
    notes := "EmailParamsGen.lean; model valueStripped/leafStripped in EmailParams.lean. Wrong functions: 'token = self[0]; return self.value' gives ' q' and ' x'; dropping the cfws skip makes a cfws-first value return its .value; returning the bare quoted string's str() would keep the quotes. Smoke-tested on 3.15.2 with get_value: those three, '\"x y\"' -> 'x y', 'abc' -> 'abc', 'x (c)' -> 'x' (.value 'x ')." }
,
  { id := "textlibs-email-header-params", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["ParameterizedHeaderValue.params"]
    statement := "For every header value, params is the params of its last 'mime-parameters' element, whatever precedes it, and nothing when it has none; through parse_content_type_header, 'text/plain; a=1; b=2' gives [('a','1'), ('b','2')], 'text/plain' nothing, 'text/plain; a*0=x; a*2=y; a*2=z' [('a','x')]."
    source := ":846-851", status := .proven
    prop := ``PyLean.TextLibs.Email.HeaderParamsSpec, thm := some ``PyLean.TextLibs.Email.headerParamsSpec_proven
    notes := "EmailParamsGen.lean; model headerParams in EmailParams.lean. Wrong functions: the first mime-parameters element instead of the last fails the general statement; returning nothing always fails the runs. Smoke-tested on 3.15.2 (the three runs)." }
,
  { id := "textlibs-email-params-empty-quoted-extended", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["MimeParameters.params", "Parameter.param_value", "Value.stripped_value"]
    statement := "For every _ew.decode and every codec raising only what :817 catches, list(mp.params) of what parse_mime_parameters returns raises nothing."
    source := "Lib/email/headerregistry.py:169-174 ('The parser should not, insofar as practical, raise any errors. Defects should be added to the list instead.')", status := .refuted
    prop := ``PyLean.TextLibs.Email.MimeParamsNoRaise, thm := some ``PyLean.TextLibs.Email.mimeParamsNoRaise_refuted
    bug := some "textlibs-email-params-empty-quoted-extended"
    notes := "EmailParamsSpec.lean. Counterexample a*=\"''\": get_parameter appends an empty Value (:2614-2624), params asks param_value (:801), which hands it to Value.stripped_value, whose self[0] (:741) raises IndexError; msg['Content-Type'] raises the same under policy.default. Reproduced on 3.15.2 and main; bug textlibs-email-params-empty-quoted-extended (duplicate of gh-151857, instance 3)." }
,
  { id := "textlibs-email-params-codec-decode-error", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["MimeParameters.params"]
    statement := "For every _ew.decode and every codec, list(mp.params) of what parse_mime_parameters returns raises nothing: an undecodable extended value becomes a defect (:817-824)."
    source := "the fallback and comment at :817-824; Lib/email/headerregistry.py:169-174", status := .refuted
    prop := ``PyLean.TextLibs.Email.MimeParamsCodecNoRaise, thm := some ``PyLean.TextLibs.Email.mimeParamsCodecNoRaise_refuted
    bug := some "textlibs-email-params-codec-decode-error"
    notes := "EmailParamsSpec.lean. Counterexample a*=utf-16''a with the codec answering what CPython's utf-16 does on b'a' (UnicodeDecodeError 'truncated data': surrogateescape repairs only bytes >= 0x80, and :817 catches only LookupError and UnicodeEncodeError). Also utf-7, utf-32, unicode_escape, iso-2022-jp, and idna/punycode (UnicodeError: no surrogateescape). Reproduced on 3.15.2 and main; bug textlibs-email-params-codec-decode-error (duplicate of gh-132794)." }
,
  { id := "textlibs-email-cte", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["parse_content_transfer_encoding_header"]
    statement := "For every _ew.decode and value: '' gives a ContentTransferEncoding with only HeaderMissingRequiredValue('Missing content transfer encoding'); when get_token reads a token and leaves items (PHRASE_ENDS characters, ';' included, and phrases), the token comes first, cte = token.value.strip().lower(), and each item follows with one InvalidHeaderDefect('Extra text after content transfer encoding'); when get_token raises HeaderParseError the defect 'Expected content transfer encoding but found {value!r}' comes first, cte stays unset, and each item of the whole value follows with its defect; any other exception of get_token propagates; 'base64 x;y' gives [token, Phrase, ';', Phrase], three defects and cte 'base64'."
    source := "docstring :2790 ('mechanism'); :2789-2818", status := .proven
    prop := ``PyLean.TextLibs.Email.CteSpec, thm := some ``PyLean.TextLibs.Email.cteSpec_proven
    notes := "EmailMimeSpec.lean; model cteLoop/parseCteHeader in EmailHeaders.lean, the loop stated over any number of items (cteLoopG, by induction). Wrong functions: always raising or dropping the extra text fails 2 and 3; one defect for all extra text, or none, fails 2 (one per item); stopping at ';' fails the run; catching every exception of get_token fails 4; setting cte when get_token failed fails 3. Smoke-tested on 3.15.2: '' -> the missing-value defect; 'base64' and ' 7bit (c)' -> cte 'base64'/'7bit', no defect; 'base64 x;y' -> 3 'Extra text' defects; '\"x\"' and '@x' -> 'Expected content transfer encoding but found ...' then one 'Extra text' defect per item, cte the class default '7bit'; 'base64 =?utf-8?q?a?=' -> str 'base64 a', one defect." }
,
  { id := "textlibs-email-mailbox-list", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["get_mailbox_list", "get_mailbox", "get_invalid_mailbox", "get_cfws"]
    statement := "For every _ew.decode, elements each followed by ',', an optional last element and a rest that is empty or starts with ';', each element an addr-spec mailbox (optionally followed by more text before the next ',' or ';'), nothing before a ',', CFWS alone, or optional CFWS and a PHRASE_ENDS character other than ',;<\\' with more items: get_mailbox_list gives the rest and the MailboxList of, per element, the Mailbox (typed 'invalid-mailbox' and extended by the InvalidMailbox's elements when text follows it), nothing, the CFWSList, or the InvalidMailbox with the CFWSList spliced in, ListSeparator after each ',', and per element no defect, 'invalid mailbox in mailbox-list', 'empty element in mailbox-list' (twice: no element and CFWS alone) or 'invalid mailbox in mailbox-list', in order; after such elements, an exception other than HeaderParseError from get_mailbox propagates."
    source := "docstring :1882-1890 (mailbox-list = (mailbox *(\",\" mailbox)) / obs-mbox-list; the list ends only at the end or at ';'; invalid mailboxes become InvalidMailbox tokens and parsing continues); :1893-1935", status := .proven
    prop := ``PyLean.TextLibs.Email.MailboxListSpec, thm := some ``PyLean.TextLibs.Email.mailboxListSpec_proven
    notes := "EmailMbList2.lean. Scope as textlibs-email-addr-spec for the mailboxes (no obs-local-part branch; gh-152519 refuted in textlibs-email-mailbox-list-rest); name-addr mailboxes are not among the elements here. Smoke-tested on 3.15.2: 'a@b, c@d', 'a@b c, (x) , ,@,', ' >x , a@b;rest', 'a@b,', 'a@b, (c)', ',a@b', 'a@b >, @c ,d@e'." }
,
  { id := "textlibs-email-value", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["get_value", "get_quoted_string", "get_extended_attribute", "get_cfws"]
    statement := "For every _ew.decode, optional CFWS before and after and rest r: '' raises \"Expected value but found end of string\"; CFWS and nothing raises \"Expected value but found only <the CFWS text>\"; quote_string(s) for any text s (no encoded word that decodes) gives r and the Value of the QuotedString of [pre's CFWSList,] a bare quoted string whose str() is quote_string(s) and whose value is s [, post's CFWSList]; a run m outside EXTENDED_ATTRIBUTE_ENDS gives r and the Value of the Attribute of [pre's CFWSList,] ValueTerminal(m, 'extended-attrtext') with its _validate_xtext defects [, post's CFWSList]; after the optional CFWS a character of EXTENDED_ATTRIBUTE_ENDS other than '\"' raises \"expected token but found '<rest>'\"."
    source := "docstring :2473 (value = quoted-string / attribute); :2476-2492", status := .proven
    prop := ``PyLean.TextLibs.Email.ValueSpec, thm := some ``PyLean.TextLibs.Email.valueSpec_proven
    notes := "EmailValue.lean. Pins both empty-value messages (the second formats str() of the CFWSList), the '\"' dispatch, the extended-attribute branch and the leader splice token[:0] = [leader]." }
,
  { id := "textlibs-email-fold-bare-lf", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["_refold_parse_tree", "_refold_with_ew", "_refold_without_ew", "TokenList.fold"]
    statement := "For every address-header value with no CR and no LF that get_address_list reads whole, every _ew.decode raising nothing get_encoded_word does not catch, every header name without CR or LF and every policy whose linesep is LF or CRLF, the header BaseHeader.fold builds folds to text in which every CR and LF is part of a linesep."
    source := "Lib/email/headerregistry.py:236-238 (fold returns an ASCII-only string 'possibly containing linesep characters, and ending with a linesep character'); Doc/library/email.policy.rst:230-238 (verify_generated_headers refuses headers 'parsed as multiple headers'); Lib/email/policy.py:141-144 (no CR or LF in a stored value)", status := .refuted
    prop := ``PyLean.TextLibs.Email.FoldNoBareNewline, thm := some ``PyLean.TextLibs.Email.foldNoBareNewline_refuted
    bug := some "textlibs-email-fold-bare-lf"
    notes := "EmailFold.lean (model), EmailFoldProps.lean. 'To: a@=?utf-8?q?b=0A?=' under SMTP folds to 'To: a@b\\n\\r\\n' (fold_bareLf): the mailbox is folded on its own because its AddrSpec may not be an encoded word, _refold_without_ew writes the decoded 'b\\n', and the single-line test is 'policy.linesep not in encoded_part' (:2958). The generator's verify_generated_headers check misses an LF right before the final linesep. Reproduced on 3.15.2 and main, also for the header copied from a parsed message and for a value ending in '\\n'. Scope of the whole-header fold model: trees without a mime-parameters node (MimeParameters.__str__ renders MimeParameters.params, not modelled); _fold_mime_parameters itself is modelled over the pairs params yields." }
,
  { id := "textlibs-email-fold-missing-fws", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["_refold_with_ew", "_steal_trailing_WSP_if_exists", "_fold_as_ew", "_refold_parse_tree", "TokenList.fold"]
    statement := "For every address-header value with no CR and no LF that get_address_list reads whole, every such _ew.decode and header name and every policy whose linesep is LF or CRLF, every line break of the folded header but the last is followed by a space or tab."
    source := "Lib/email/headerregistry.py:226-238 (fold 'according to RFC5322 rules'); RFC 5322 2.2.3; the XXX comment at :2963", status := .refuted
    prop := ``PyLean.TextLibs.Email.FoldContinuationFws, thm := some ``PyLean.TextLibs.Email.foldContinuationFws_refuted
    bug := some "textlibs-email-fold-missing-fws"
    notes := "EmailFoldProps.lean. 'x@' + 'y'*66 + ',Bøb <a@b>' under the default policy folds to '...,\\n=?utf-8?q?B=C3=B8b?= <a@b>\\n' (fold_noFws): the name-addr is folded on its own (_fold_as_ew encodes 'Bøb'), does not fit on the current line, and _steal_trailing_WSP_if_exists finds no whitespace after the ',' so the new line starts without any (:2961-2965). as_string() raises HeaderWriteError. Reproduced on 3.15.2 and main. TokenList.fold (:177-178) is the part.fold(policy=policy) of :2957 (foldCut): checked on 3.15.2 that with TokenList.fold replaced by str(self) + linesep for the name-addr (the header still refolded) the output is 'To:\\n x@yyy...,Bøb <a@b>\\n', which has FWS after every break, so the counterexample depends on the delegation to _refold_parse_tree and the encoded word it writes." }
,
  { id := "textlibs-email-fold-empty-comment", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["TokenList.startswith_fws", "_refold_with_ew"]
    statement := "For every address-header value with no CR and no LF that get_address_list reads whole and every such _ew.decode, folding the header does not raise IndexError."
    source := "Lib/email/headerregistry.py:226-238 (fold returns the folded header); invariant: no internal error", status := .refuted
    prop := ``PyLean.TextLibs.Email.FoldNoIndexError, thm := some ``PyLean.TextLibs.Email.foldNoIndexError_refuted
    bug := some "textlibs-email-fold-empty-comment"
    notes := "EmailFoldProps.lean. 'Reply-To: ' + 'W'*76 + '(' (fold_emptyComment): TokenList.startswith_fws indexes an empty Comment (:157-158). Duplicate of python/cpython#159621 (open, PR #159622)." }
,
  { id := "textlibs-email-fold-steal", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["_steal_trailing_WSP_if_exists"]
    statement := "For every list of lines: when the last line ends in a space or tab c, _steal_trailing_WSP_if_exists returns c and removes it from that line, dropping the line when nothing is left of it; when there are no lines, the last line is empty or ends in anything else, it returns '' and leaves the lines alone."
    source := "the function's name; the gh-142006 comment at :2841-2843; :2836-2844", status := .proven
    prop := ``PyLean.TextLibs.Email.StealSpec, thm := some ``PyLean.TextLibs.Email.stealSpec_proven
    notes := "EmailFoldSpec.lean. Both sides quantified over all lists: lambda lines: '' fails the first conjunct, a version without the gh-142006 pop fails it on a last line of one space, and one that strips more than one character or any non-WSP fails the second. Smoke-tested on 3.15.2: [] , [''], ['a '] -> ['a'], [' '] -> [], ['x', '\\t'] -> ['x'], ['a,'] unchanged." }
,
  { id := "textlibs-email-fold-without", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["_refold_without_ew"]
    statement := "With lines not empty: a list of ValueTerminals (not list separators) whose texts encode in the policy's encoding or which carry an UndecodableBytesDefect is folded greedily (a word that fits is appended; one that does not starts a new line with the whitespace stolen from the end of the current line, or, with none to steal, is appended anyway); a part that does not encode under utf8=False and has no such defect raises the HeaderWriteError 'Non-ASCII <token_type> '<part>' is invalid under current policy setting (utf8=False)'; under utf8=True its UnicodeEncodeError is re-raised; a token list that does not fit and is no major syntactic break or does not fit on a line of its own is replaced by its elements; one that fits on a new line after stolen whitespace goes there; a major syntactic break that does not fit but fits on a line of its own, with no blank to steal, goes on a new line when it starts with folding white space (or part.startswith_fws(), :2888), and startswith_fws's IndexError propagates; such a token list that does not start with folding white space falls through to the unpack (:2891-2895) and is replaced by its elements; a terminal that does not fit goes on a new line after the stolen blank, or by itself when it starts with folding white space, and is appended to the current line only when neither holds (:2885-2890, :2896-2902, startswith_fws at :2898); every part that fits on the current line, of any kind (token list, WhiteSpaceTerminal, ValueTerminal), whose text encodes or which carries an UndecodableBytesDefect, is appended to it as str(part) and the loop goes on (:2879-2881)."
    source := "comments at :2868-2869, :2882-2884, :2892, :2896, :2901; :2858-2903", status := .proven
    prop := ``PyLean.TextLibs.Email.RefoldWithoutSpec, thm := some ``PyLean.TextLibs.Email.refoldWithoutSpec_proven
    notes := "EmailFoldSpec.lean. Conjunct 8 states the fits-and-append arm (:2879-2881) for every part kind: writing a fitting token list or WhiteSpaceTerminal on a new line (' ' + tstr), or unpacking it, fails it (checked on 3.15.2 with direct calls after ['xy'] at 78: AddrSpec('a@b') -> ['xya@b'], WS(' ') -> ['xy '], QuotedString('\"q r\"') -> ['xy\"q r\"'], TokenList([]) -> ['xy']; AddrSpec('a@b') after 'x'*75 -> one line of 78). Every arm of the loop: fits-and-append, own-line, unpack and give-up (the own-line and give-up arms agree on a terminal, so greedyW and conjunct 7 state both), the UndecodableBytesDefect pass, the utf8 re-raise and the HeaderWriteError. Conjuncts 6 and 7 put `or part.startswith_fws()` (:2888, :2898) on both sides: a version testing only `if newline:` unpacks a leading-FWS token list (fails 6) and appends a leading-FWS terminal to the current line (fails 7). An append-everything function fails the first conjunct on any word that does not fit after a space; one that never unpacks fails the fourth. The ValueTerminal list is what _refold_with_ew hands it for a quoted string (:3028-3033). Smoke-tested on 3.15.2 with direct calls: ['aaa ', 'bbbb'] at maxlen 5 -> ['aaa', ' bbbb'], ['aaa,', 'bbbb'] -> ['aaa,bbbb'], a non-ASCII part under utf8=False -> HeaderWriteError; [TokenList([WS('  '), VT('bb')])] after ['aaaaa'] at maxlen 7 -> ['aaaaa', '  bb'] (the `if newline:`-only version writes ['aaaaa ', ' bb']); [WS('   ')] after ['aaaaa'] at maxlen 3 -> ['aaaaa', '   '] (that version: ['aaaaa   ']). Conjunct 6's third part pins the false side of startswith_fws for a token list: [TokenList([VT('bb'), WS(' '), VT('cc')])] after ['aaaaa'] at maxlen 7 -> ['aaaaabb', ' cc'] on 3.15.2 (unpacked), where a version putting it on a new line without leading FWS writes ['aaaaa', 'bb cc']. Difftest: emailfold._refold_tree calls _refold_without_ew and _refold_with_ew directly on a parse tree's elements after other lines (this fall-through, part.fold's exceptions, _fold_as_ew's UnicodeEncodeError and empty RFC 2231 sections all reached; 50000/50000 on seeds 61, 62, 63)." }
,
  { id := "textlibs-email-fold-empty-ew", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["_fold_as_ew", "_refold_with_ew", "_refold_parse_tree", "TokenList.fold"]
    statement := "For every unstructured header value and header name with no CR, LF or '?', every _ew.decode raising nothing get_encoded_word does not catch and every policy, no encoded word in the folded header has empty encoded text ('?q??=' or '?b??=')."
    source := "RFC 2047 section 2 (encoded-text = 1*<printable ASCII other than '?' or SPACE>); Lib/email/headerregistry.py:233-234 (non-ASCII text is 'CTE encoded using charset utf-8')", status := .refuted
    prop := ``PyLean.TextLibs.Email.FoldEwNonEmpty, thm := some ``PyLean.TextLibs.Email.foldEwNonEmpty_refuted
    bug := some "textlibs-email-fold-empty-ew"
    notes := "EmailFoldSpec.lean. 'Subject: ' + 'a'*51 + ' é b' under the default policy folds to '... =?utf-8?q??=\\n =?utf-8?q?=C3=A9?= b\\n' (fold_emptyEw): _refold_with_ew sends the non-ASCII terminal to _fold_as_ew (charset utf-8, :2936-2947, :2977-2995), whose shrink loop (:3128-3133) cuts 'é' to '' and writes _ew.encode('') (:3134), then splits to a new line (:3137-3139). Wrong-function checks on 3.15.2: with TokenList.fold = str(self) + linesep, or encoding 'utf-8' regardless of policy.utf8 (:2850), nothing is encoded and no empty word appears; a _fold_as_ew without the shrink loop or writing to_encode unencoded writes no empty word. Duplicate of python/cpython#136052 (open, PR #136099). Reproduced on 3.15.2 and main." }
,
  { id := "textlibs-email-fold-bare-lf-utf8", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["_refold_parse_tree", "_refold_without_ew"]
    statement := "As textlibs-email-fold-bare-lf (every CR and LF of a folded address header is part of a linesep), refuted under utf8=True and max_line_length None."
    source := "Lib/email/headerregistry.py:236-238; Doc/library/email.policy.rst:230-238; Lib/email/policy.py:141-144", status := .refuted
    prop := ``PyLean.TextLibs.Email.FoldNoBareNewline, thm := some ``PyLean.TextLibs.Email.foldNoBareNewline_refuted'
    bug := some "textlibs-email-fold-bare-lf"
    notes := "EmailFoldSpec.lean. 'To: é@=?utf-8?q?b=0A?=' under SMTPUTF8.clone(max_line_length=None) folds to 'To: é@b\\n\\r\\n' (fold_bareLf_utf8None). This counterexample pins _refold_parse_tree's two choices (:2849-2850), checked on 3.15.2 by replacing them: with encoding 'us-ascii' regardless of policy.utf8, _refold_without_ew re-raises UnicodeEncodeError for 'é' (:2870-2872); with maxlen = max_line_length or 0, _fold_as_ew raises 'max_line_length is too small to fit an encoded word'. Neither variant refutes at this input. It runs _refold_without_ew's encode check on the utf-8 side." }
,
  { id := "textlibs-email-fold-as-ew", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["_fold_as_ew"]
    statement := "For all inputs with lines not empty: (1) with last_ew = k and combining allowed, str(get_unstructured(lines[-1][k:] + to_encode)) is written as encoded words from column k; (2) after an encoded word, the blanks ending the last line move into the text to encode, one ' ' staying when there were any; (3) a leading blank stays unencoded, after a new line (with the stolen blank) when the last line is exactly maxlen long; (4) otherwise to_encode is encoded as it is. In 1-4 a trailing blank is written unencoded after the words, the chrome check passed, and the words are consecutive pieces of the text whose concatenation is the text, each _ew.encode(piece), each the longest prefix of at most text_space characters whose encoded word fits the room left on its line, the first on the current line (or a new line ' ' or the stolen blank when there is no room beyond the chrome), every later one on a new line ' '; last_ew is returned only when combining is allowed. (5) to_encode[0] and to_encode[-1] raise IndexError on an empty text, and a maxlen with no room for the chrome and one character raises HeaderParseError('max_line_length is too small to fit an encoded word'). With combining, get_unstructured's exception propagates and an empty decoded text raises IndexError. (6) For every run, combining or not, whose text (the decoded old word plus to_encode when combining, else to_encode) has a non-blank character: with no room for the chrome and one character it raises that HeaderParseError; with no surrogate and room for the chrome and 13 more columns it returns. (7) For every such run whose text holds a character _ew.encode cannot write (a surrogate under us-ascii or utf-8, one outside U+DC80-U+DCFF under unknown-8bit), with that room, the UnicodeEncodeError ''utf-8' codec can't encode ...: surrogates not allowed' of _ew.encode (:3126, :3132) propagates. (8) 'ü' after 'Subject: =?utf-8?q?=C3=A9?=' with last_ew 9 and combining gives ['Subject: =?utf-8?q?=C3=A9=C3=BC?='] and 9."
    source := "the docstring :3066-3074 (combine, encode, 'split to_encode as necessary so that the encoded segments fit within maxlen', return value); comments at :3081-3084, :3091-3092, :3101, :3108-3109; RFC 2047 section 5 (white space between encoded words is ignored)", status := .proven
    prop := ``PyLean.TextLibs.Email.FoldAsEwSpec, thm := some ``PyLean.TextLibs.Email.foldAsEwSpec_proven
    notes := "EmailFoldEw.lean (foldAsEw split into foldAsEwPlain, the :3080-3101 arms, and foldAsEwTail, :3103-3141, in EmailFold.lean; same behaviour). LoopOut/Words/Picks describe the chunk loop without running it (ewLoop_spec, by induction over the loop), including the shrink loop's maximality. Wrong functions: writing to_encode unencoded fails 4 (the words are _ew.encode of the pieces); never combining fails 1 (the words must start at column k and encode the decoded old word plus the new text); always starting a new line fails 4 (the first word goes on the current line when it has room beyond the chrome); fun _ => error fails 6; a version that raises whenever it would combine fails conjunct 6 on its combining side (whose premises the concrete run 7 meets) and 7; one that ignores get_unstructured's errors fails the propagation conjunct; no HeaderParseError check fails 5; a loop without the shrink loop or taking one character at a time fails the maximality in Picks; dropping the trailing-blank split fails AfterPrelude; a version that hangs on a surrogate or raises anything else (or takes the encode error for 'does not fit' and shrinks) fails 7, whose premises 'x\ud800' after 'Subject: ' at 78 meets. The first piece may be empty (gh-136052, textlibs-email-fold-empty-ew); conjunct 6 needs maxlen >= chrome + 20 because with less a character after ' ' may not fit and CPython loops forever (gh-107862). Smoke-tested on 3.15.2 with direct calls: ('', ['a']) and (' ', ['a']) -> IndexError; (' ', ['a'], last_word_is_ew) -> (['a '], 1); ('é', ['a'], maxlen 12 and 13) -> HeaderParseError; ('é x ', ['a b  '], last_word_is_ew) -> (['a b =?utf-8?q?__=C3=A9_x?= '], 4); (' é x', ['a'*78], 78) -> (['a'*78, ' =?utf-8?q?=C3=A9_x?='], 1); (' é x', ['a'*77+' '], 78) -> (['a'*77, '  =?utf-8?q?=C3=A9_x?='], 2); ('ü', ['Subject: =?utf-8?q?=C3=A9?='], last_ew 9, combine) -> (['Subject: =?utf-8?q?=C3=A9=C3=BC?='], 9), without combine -> ([... '=?utf-8?q?=C3=A9?==?utf-8?q?=C3=BC?='], None); 'é'*40 split into two b-encoded words; 'x\ud800' (utf-8), 'x\ud800' (unknown-8bit) and 'y'*100 + '\ud800' at 30 -> UnicodeEncodeError 'utf-8' codec can't encode character '\ud800' in position 1 (6): surrogates not allowed, 'x\udcff' (unknown-8bit) -> 9; 'Subject: a \ud800 b' under policy.default: as_string() raises that UnicodeEncodeError. Difftest: the emailfold slice now calls _fold_as_ew directly (every prelude arm, full lines, combining, HPE, surrogates, the gh-107862 hang)." }
,
  { id := "textlibs-email-refold-with", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["_refold_with_ew"]
    statement := "For every policy, part, list of parts, state, and non-empty lines: a mime-parameters part is handed to _fold_mime_parameters(part, lines, maxlen, encoding) before anything else is looked at, then last_word_is_ew is False and nothing else changes; a plain part that fits is appended; inside a block a part that does not encode is appended as text and want_encoding stays set; a terminal that does not encode goes to _fold_as_ew with charset utf-8 (or unknown-8bit with an UndecodableBytesDefect), combining only as the charset rule allows; a terminal that may be encoded, whose text encodes but which wants encoding (CR or LF; a special in a ptext or vtext-holding part; want_encoding carried from a blocked part), goes to _fold_as_ew with charset = the policy's encoding (ValueTerminal('a\\nb', 'vtext') and ValueTerminal('a\\rb', 'atext') after 'To: x' give 'To: x=?utf-8?q?a=0Ab?=' and 'To: x=?utf-8?q?a=0Db?='); a token list that must be encoded but holds a part that may not be, and is a major syntactic break, is written whole from part.fold when that is one line (on a new line after the stolen blank when it does not fit), else unpacked, and an exception part.fold raises propagates (:2957); one holding no such part is unpacked; a major syntactic break that does not fit but fits alone goes on a new line after the stolen blank, or by itself when there is none to steal and it starts with folding white space (startswith_fws's IndexError propagating); a terminal with no room anywhere is written as encoded words in the policy's encoding; a bare quoted string with no room is folded greedily as '\"', the make_quoted_pairs(str(p)) of its parts, '\"'; a comment with no room is replaced by '(', its parts (ptext through make_parenthesis_pairs) and ')'; a token list that may not be encoded is unpacked with wrapping blocked until its end marker; a terminal that may not be encoded (or inside a block) with no room goes on a new line after the stolen blank, or by itself when it starts with folding white space, and is appended to the current line only when neither holds; a terminal that may not be encoded (a ListSeparator) reached with want_encoding set (from its own text or carried out of an ended block) and wrapping not blocked sets last_ew = None and want_encoding = False and is written as text (:2998-3003), appended when it fits, else on a new line after the stolen blank, by itself when it starts with folding white space, or appended anyway (:3054-3061); [AddrSpec([VT('a@b','ptext'), WS(' '), VT('c','atext')]), ListSeparator, VT('b','atext')] after 'To: x' at max_line_length 8 gives ['To: xa@b', ' c,b']."
    source := "the docstring :2907 ('folded according to RFC rules') and the comment at :2924 ('Mime parameter folding (using RFC2231) is extra special') and the comments at :2931, :2934, :2957-2971, :2973, :2978-2979, :2999-3000, :3010-3012, :3023, :3026-3028, :3049-3050, :3054, :3059; :2906-3063", status := .proven
    prop := ``PyLean.TextLibs.Email.RefoldWithSpec, thm := some ``PyLean.TextLibs.Email.refoldWithSpec_proven
    notes := "EmailFoldWith.lean. Each conjunct is one branch over all inputs of its kind. Conjunct 3b is the encodable-but-wanted terminal (:2929-2938, :2977-2997): appending a CR/LF terminal as text fails it, and so does its two-run instance (checked on 3.15.2 with direct _refold_with_ew calls after ['To: x'] under us-ascii and utf-8: VT('a\\nb','vtext') -> 'To: x=?utf-8?q?a=0Ab?=', VT('a\\rb','atext') -> '...=0Db?=', VT('a(b','ptext') -> '...a=28b?=', VT('a(b','atext') -> 'To: xa(b' (a special in atext wants nothing), WS(' \\n') -> 'To: x =?utf-8?q?=0A?='). No route other than the :2958 single-line test lets a CR/LF terminal through unencoded on this path: 80,000 random To, Cc, From, Message-ID, Content-Type and Subject values holding encoded words that decode to CR/LF (in domains, quoted strings, comments, long words), folded under default and SMTP at max_line_length None/20/40/78 on 3.15.2, wrote 466 bare CR/LF folds, and every one disappeared once :2958 tests NLSET.isdisjoint(encoded_part) (textlibs-email-fold-bare-lf). Conjunct 0 is the mime-parameters dispatch (:2923-2927) with _fold_mime_parameters mirrored (foldMimeParams, textlibs-email-fold-mime) over the pairs MimeParameters.params yields (Cfg.params, not modelled): skipping the dispatch, passing another maxlen or encoding, or keeping last_word_is_ew fails it. Conjuncts 6 and 11 put `or part.startswith_fws()` (:3016, :3056) and the give-up arm's new-line side on both sides: a version that always does lines[-1] += tstr at :3054-3061 fails 11 on any terminal with a blank to steal (checked on 3.15.2: [ListSeparator] after ['aaaa '] at maxlen 5 -> ['aaaa', ' ,']; a blocked AngleAddr([WS('   ')]) after ['aaaaa'] at maxlen 3 -> ['aaaaa', '   ']), and an `if newline:`-only own-line arm fails 6 (TokenList([WS('  '), VT('bb')]) after ['aaaaa'] at maxlen 7 -> ['aaaaa', '  bb']). Wrong functions: never encoding fails 3 and 7; encoding inside a block fails 2; folding a token list with a non-encodable part piece by piece fails 4; catching part.fold's exception and unpacking fails 4b (checked on 3.15.2 by patching :2957 into try/except: 'To: <(é) a@b>' under policy.default raises HeaderWriteError 'Non-ASCII addr-spec ...' from the mailbox's part.fold, the patched version writes 'To: <=?utf-8?q?=C3=A9?= a@b>'; 'To: Bøb <a@b>' at max_line_length 10 and 12 raises HeaderParseError from part.fold; the difftest's emailfold._refold_tree cases reach this propagation); a quoted-string arm that raises on a token list (the pre-review mirror) or uses raw whitespace fails 8, whose parts are any Tok and whose text is str(p); a comment arm without parentheses (pre-gh-143935) or without escaping fails 9; no block for a non-encodable token list fails 10; dropping the stolen-blank new line fails 6. Smoke-tested on 3.15.2 through BaseHeader.fold: 'Subject: ' + 'x'*100 -> two encoded words (7); 'To: \"q q ... q\" <a@b>' (40 q's) -> the quoted string folded at a blank inside the quotes (8); 'To: a@b (cc ...)' keeps the comment's parentheses inside the blocked mailbox (10) while 'To: Bob (cc ...) <a@b>' writes them as encoded words (9, refuted in textlibs-email-fold-comment-parens-ew); 'To: x@yyy...,Bøb <a@b>' writes the name-addr whole on a new line (4). Conjunct 12 is the else of :2998-3003 (a terminal that may not be encoded, want_encoding set, not blocked), stated for every such terminal, line and state on its fits and no-room sides with the reset state (last_ew None, want_encoding False), plus one run where want_encoding is carried out of a block onto the ListSeparator: a version that drops the reset (want_encoding stays set, so the next part 'b' goes to _fold_as_ew) or wraps the separator with _fold_as_ew fails 12 and the run. Checked on 3.15.2 with a direct _refold_with_ew call under us-ascii: that part list after ['To: x'] gives ['To: xa@b', ' c,b'] at max_line_length 8 and 9, ['To: xa@b c,b'] at 20 (the addr-spec fits, so no block and no want)." },
  { id := "textlibs-email-fold-mime", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["_fold_mime_parameters"]
    statement := "For every list of parameters part.params yields (and the exception it may then raise), non-empty lines, maxlen and encoding: with none left the lines are unchanged or the generator's exception propagates; each parameter first gets a ';' on the current line unless lines[-1].rstrip() ends with one; its tstr is name=\"value\" (quote_string) when the value encodes in the encoding, else name*=charset''<urllib.parse.quote(value, safe='')> with charset unknown-8bit (surrogateescape) when the value holds surrogates and utf-8 otherwise; tstr goes after ' ' on the current line when len(line) + len(tstr) + 1 < maxlen, else on a new line ' ' + tstr when len(tstr) + 2 <= maxlen, else the value is split into RFC 2231 sections ' name*k*=' (charset'' on the first), each the longest prefix of at most maxchars characters whose quoted form is at most maxchars = maxlen - chrome_len - 2 long, ';' after all but the last, maxlen becoming 78 (for the rest of the call) when it leaves fewer than 4 columns beyond the chrome; the next parameter continues from there; a quote that raises (a surrogate surrogateescape cannot write) propagates. The sections arm terminates and raises nothing whenever every section leaves room for 12 quoted characters (chrome + 14 <= 78, and <= maxlen unless the first section falls back to 78), with the value split into those sections; [('a', 'v'*100)] after 'Content-Type: text/plain' at 78 gives ' a*0*=us-ascii''' + 61 v's + ';' and ' a*1*=' + 39 v's."
    source := "the docstring :3144-3151 ('format them according to the RFC rules, including using RFC2231 encoding if the value cannot be expressed in encoding and/or the parameter+value is too long to fit within maxlen'); comments at :3153-3156, :3159-3163, :3190-3191, :3197-3200; RFC 2231 sections 3-4; :3143-3216", status := .proven
    prop := ``PyLean.TextLibs.Email.MimeParamsSpec, thm := some ``PyLean.TextLibs.Email.mimeParamsSpec_proven
    notes := "EmailFoldMime.lean; model foldMimeParams/mpOne/mpSemi/mpTstr/mpSections/mpSplit/pctQuote in EmailFold.lean. MimeParameters.params is not modelled: Cfg.params gives the pairs the generator yields and the exception it raises after them, which is exactly what the for loop sees. urllib.parse.quote is mirrored for safe='' (pctQuote: '' for '', else the UTF-8 bytes, surrogateescape when asked, through _Quoter's always-safe set and %XX). Secs/SplitPick describe the sections loop without running it (mpSections_spec, mpSplit_spec by induction), including the inner loop's maximality and the maxlen fallback. Wrong functions: never adding ';' or adding it after a ';' plus blank fails 2 (semi uses str.rstrip(), Unicode white space); writing name=value for a non-encodable value or a wrong charset fails 2 (TstrOf); always starting a new line fails 2's first arm; one character per section fails the maximality in SplitPick; sections longer than maxchars fail SplitPick; resetting maxlen per parameter fails the m' threading; swallowing the generator's or quote's exception fails 1 or 3. Smoke-tested on 3.15.2 with direct calls: [('a','b')] after 'Content-Type: text/plain' -> '...; a=\"b\"'; [('a','b c'),('x','é')] after '...;' -> '...; a=\"b c\"; x*=utf-8''%C3%A9'; [('a','v'*100)] -> two sections us-ascii''; [('a','\\ud800')] -> UnicodeEncodeError 'utf-8' codec can't encode character '\\ud800' in position 0: surrogates not allowed; [('a','\\udcff'*30)] at 30 -> unknown-8bit'' sections of %FF; [('a','x'*40)] at maxlen 8 -> maxlen 78, one section; 'x;\u2003' gets no second ';'; [('a','v'*100)] after 'Content-Type: text/plain' at 78 -> lines of 25, 78 and 45 characters (61 and 39 v's), the concrete run of conjunct 6. Termination (conjunct 5) is scoped by SecRoom: every section has room for one quoted character (12 columns, an astral character's %XX%XX%XX%XX). Outside it CPython can loop forever, in two ways on record: the long-name hang (textlibs-email-fold-mime-long-name) and a section with room for fewer quoted characters than its first character (textlibs-email-fold-mime-no-room); a version that raises or hangs whenever sections are needed fails 5 and 6. Sampled on 3.15.2: 9876 random calls meeting SecRoom (names up to 62, maxlen 1-120, values of ASCII, specials, é, 日, 😀, \udcff) all returned, 8412 of them through sections. Difftest: the emailfold slice calls _fold_mime_parameters directly (raising generators, surrogates, maxlen 1 to sys.maxsize, gh-138223 hangs) and _refold_with_ew on get_unstructured parts around a parse_mime_parameters node with its params tabulated." }
,
  { id := "textlibs-email-fold-mime-long-name", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["_fold_mime_parameters"]
    statement := "For every list of parameters whose generator raises nothing and whose values hold no surrogate, every non-empty list of lines, maxlen and encoding, _fold_mime_parameters returns."
    source := "invariant: folding a header returns; the comment at :3197-3200 (the fallback to 78 is there because otherwise 'we'd be stuck')", status := .refuted
    prop := ``PyLean.TextLibs.Email.MimeParamsReturns, thm := some ``PyLean.TextLibs.Email.mimeParamsReturns_refuted
    bug := some "textlibs-email-fold-mime-long-name"
    notes := "EmailFoldMime.lean. [('n'*80, 'v')] after ['x'] at maxlen 78 (mimeParams_longName, for every fuel): name=\"v\" fits on no line, the first section's chrome is 80 + 1 + 3 + 10 = 94, maxlen falls back to 78, maxchars = 78 - 94 - 2 < 0, and the while True loop (:3203-3209) never ends. Checked on 3.15.2 and main: the direct call and EmailMessage with Content-Type 'text/plain; ' + 'n'*80 + '=v' then as_string() still run after 3 s. Duplicate of python/cpython#138223 (open, PRs gh-138226/7/31)." }
,
  { id := "textlibs-email-fold-mime-no-room", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["_fold_mime_parameters"]
    statement := "For every list of parameters whose generator raises nothing, whose names have at most 62 characters (so the long-name hang of gh-138223 is out at 78 columns) and whose values hold no surrogate, every non-empty list of lines and encoding, _fold_mime_parameters at maxlen 78 returns."
    source := "invariant: folding a header returns; the comment at :3197-3200 (the fallback to 78 is there because otherwise 'we'd be stuck')", status := .refuted
    prop := ``PyLean.TextLibs.Email.MimeParamsReturns78, thm := some ``PyLean.TextLibs.Email.mimeParamsReturns78_refuted
    bug := some "textlibs-email-fold-mime-no-room"
    notes := "EmailFoldMime.lean. [('n'*62, '\\U0001F600')] after ['x'] at 78 under us-ascii (mimeParams_emoji, for every fuel): tstr is 83 characters, so the value goes into sections; every section's chrome is at least 62 + 3 = 65 columns, leaving at most 11 for the quoted piece, but '\\U0001F600' quotes to %F0%9F%98%80 (12), so each piece is '' and the value never shrinks (:3202-3216); once the section number has 12 digits the inner loop hangs as in gh-138223. Checked on 3.15.2 and main: the direct call and EmailMessage with Content-Type 'text/plain; ' + 'n'*62 + the RFC 2231 value *=utf-8''%F0%9F%98%80, then as_string() still run after 2 s; also [('a', '\\U0001F600')] at maxlen 16. Duplicate of python/cpython#138223: the open PR gh-138231 (writing one character when none fits) fixes this case too, but the check gh-138223's report and the PR title describe (a name too long) does not, and the cause is the per-character room, not the name." }
,
  { id := "textlibs-email-fold-comment-parens-ew", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["_refold_with_ew", "_fold_as_ew"]
    statement := "For every address-header value and header name with no CR, LF or '?', every _ew.decode raising nothing get_encoded_word does not catch and every policy, every encoded word in the folded header is followed by a blank, a line break, a special or the end."
    source := "RFC 2047 section 5 (3) (an encoded word in a phrase must be separated from adjacent words, text or specials by linear-white-space; this asks less); RFC 5322 section 3.2.2 and RFC 2047 section 5 (2) (a comment keeps its literal parentheses); Lib/email/headerregistry.py:226-238 (fold 'according to RFC5322 rules')", status := .refuted
    prop := ``PyLean.TextLibs.Email.FoldEwSeparated, thm := some ``PyLean.TextLibs.Email.foldEwSeparated_refuted
    bug := some "textlibs-email-fold-comment-parens-ew"
    notes := "EmailFoldWith.lean. 'To: B (cc cc cc cc cc cc cc cc) <a@b>' under policy.default.clone(max_line_length=25) folds to 'To: B =?utf-8?q?=28?=cc\\n cc cc cc cc cc cc cc\\n =?utf-8?q?=29?= <a@b>\\n' (fold_commentDn, checked on 3.15.2): the comment arm (:3036-3042) wraps the parts in '(' and ')' ptext terminals, which want encoding because they are specials (:2931-2932), and _fold_as_ew encodes each; 'cc' is appended right after the first. Read back, the display name becomes 'B (cc ... cc)' with the defect 'missing trailing whitespace after encoded-word'. The counterexample needs the comment arm: without it (the comment written whole or unpacked without parentheses) no encoded word is written. Not a duplicate; related to gh-162125 (non-ASCII comments lose their parentheses on the want_encoding unpack path). Reproduced on 3.15.2 and main with the default policy ('Bob (' + 'cc '*30 + ') <a@b>')." }
,
  { id := "textlibs-email-phrase-splice-cases", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["get_phrase"]
    statement := "For every _ew.decode: two encoded words separated by any non-empty CFWS give a Phrase of two Atoms whose first atom's CFWSList is replaced by EWWhiteSpaceTerminal(<first atom>, 'fws') exactly when the CFWS holds no comment; a plain atom (not starting with '=?') with CFWS after it, then an encoded word, gives two Atoms with nothing spliced; with _ew.decode rejecting everything, an atom with optional CFWS and then a quoted string of any text s gives the Atom and the QuotedString, whose bare quoted string has value s; two encoded words with nothing between them give two Atoms, the first holding the encoded word alone, with nothing spliced; in each case the rest is the empty or PHRASE_ENDS-led rest."
    source := "docstring :1448-1449 (phrase = 1*word / obs-phrase); comment at :1482 ('linear ws between ews needs special handing'); :1466-1483", status := .proven
    prop := ``PyLean.TextLibs.Email.PhraseSpliceCases, thm := some ``PyLean.TextLibs.Email.phraseSpliceCases_proven
    notes := "EmailPhrase3.lean. Pins every conjunct of the splice condition (:1475-1481) on its refusing side: the comments check (CFWS with a comment between two encoded words), phrase[-1][-2] not an encoded word (an atom before the encoded word), and token[0] not an encoded word (a quoted string after the first word). The fourth conjunct puts len(phrase[-1]) > 1 (:1478) on its refusing side: two encoded words with nothing between them leave the first Atom as [EncodedWord] alone, and the phrase is the two atoms with no splice; a get_phrase without that conjunct raises IndexError at phrase[-1][-2]. Smoke-tested on 3.15.2: '=?utf-8?q?a?= (c) =?utf-8?q?b?=' keeps the CFWSList, '=?utf-8?q?a?= =?utf-8?q?b?=' splices, 'x =?utf-8?q?b?=' keeps the CFWSList, 'x \"a b\"' gives [Atom, QuotedString], '=?utf-8?q?a?==?utf-8?q?b?=' gives [Atom([EncodedWord]), Atom([EncodedWord])]." }
,
  { id := "textlibs-plist-loads-binary-invalid-only", pyFile := "Lib/plistlib.py"
    pyFns := ["loads", "load", "_BinaryPlistParser.parse", "_BinaryPlistParser._read_object",
      "_BinaryPlistParser._get_size", "_BinaryPlistParser._read", "_BinaryPlistParser._read_ints",
      "_BinaryPlistParser._read_refs", "InvalidFileException.__init__"]
    statement := "With len(data) + 8 frames left, loads(data) with fmt=FMT_BINARY (or fmt=None when data does not look like XML) returns or raises InvalidFileException('Invalid file'), for every bytes object data: whatever its trailer, offset sizes, reference sizes (0 or more than 8 included), offsets past the end, counts, tokens and references (cyclic ones included), every struct.error, IndexError, OverflowError, ValueError (UnicodeDecodeError included) and unhashable-key TypeError inside is turned into InvalidFileException, and no RecursionError escapes."
    source := "Doc/library/plistlib.rst ('The parser raises InvalidFileException when the file cannot be parsed'); :508-510 (except by class), :635-639", status := .proven
    prop := ``Plist.LoadsBinaryInvalidOnly, thm := some ``Plist.loadsBinaryInvalidOnly_proven
    notes := "The frame bound is what the object cache buys: a container is stored in self._objects before its elements are read (:619, :634), so nested calls visit each slot at most once and the depth is at most the number of objects. Without it the statement is refuted (textlibs-plist-loads-nesting-depth). The except clause is modelled by class membership (excMro), so UnicodeDecodeError and InvalidFileException are caught as ValueErrors and RecursionError is not. dict_type is dict (scope limit)." }
,
  { id := "textlibs-plist-loads-nesting-depth", pyFile := "Lib/plistlib.py"
    pyFns := ["_BinaryPlistParser._read_object", "_BinaryPlistParser.parse"]
    statement := "With 16 frames left (more than any binary plist without nested containers needs), loads(data, fmt=FMT_BINARY) returns or raises InvalidFileException for every data."
    source := "the unbounded reading of LoadsBinaryInvalidOnly, which test_deep_nesting rules out", status := .refuted
    prop := ``Plist.LoadsBinaryAnyDepth, thm := some ``Plist.loadsBinaryAnyDepth_refuted
    bug := some "textlibs-plist-deep-nesting-recursion"
    notes := "Documented limitation, not for filing: eleven nested one-element arrays around a string raise RecursionError with 16 frames (they need 17). Lib/test/test_plistlib.py:1070-1082 accepts RecursionError." }
,
  { id := "textlibs-plist-binary-round-trip", pyFile := "Lib/plistlib.py"
    pyFns := ["dumps", "dump", "loads", "load", "_BinaryPlistWriter.write", "_BinaryPlistWriter._flatten",
      "_BinaryPlistWriter._getrefnum", "_BinaryPlistWriter._write_size", "_BinaryPlistWriter._write_object",
      "_BinaryPlistParser.parse", "_BinaryPlistParser._read_object", "_BinaryPlistParser._get_size",
      "_BinaryPlistParser._read", "_BinaryPlistParser._read_ints", "_BinaryPlistParser._read_refs"]
    statement := "For every object graph (shared and cyclic lists, tuples, dicts and frozendicts; None, bools, ints, floats, strs, bytes, bytearrays, UIDs; no datetimes) that dumps(value, fmt=FMT_BINARY, sort_keys=..., skipkeys=...) writes to b (shorter than 2**63 bytes), loads(b) with len(b) + 8 frames returns a graph related to the value: the roots are related, and related objects match: equal ints (the whole -2**63..2**64-1 range the writer accepts), bools, strs (ASCII and UTF-16, astral characters included), bytes, UID data and None, floats with the same bits or equal (==), a list for each list or tuple with related elements, and a dict for each dict or frozendict with exactly the str-keyed items the writer keeps, in the order it writes them, keys and values related; and identity is kept: two related containers (or other objects tracked by id()) are the same loaded object exactly when they are the same written object, so shared lists come back shared, equal but distinct lists distinct, and a self-containing list contains itself."
    source := "Doc/library/plistlib.rst (load reads what dump writes; supported value types); invariant: round trip", status := .proven
    prop := ``Plist.BinaryRoundTrip, thm := some ``Plist.binaryRoundTrip_proven
    notes := "Proved by composing the writer (_flatten numbers every reachable object, the tables map objects back to their number, _write_object writes canonical bytes: PlistWriteInv, PlistWriteObj, PlistLayout) with the reader on any canonical table (PlistReadAll, readObj_tab, with the object cache keeping cycles and sharing). Dict keys are the dict's type invariant (pairwise different strs). Exact float bits are refuted (textlibs-plist-binary-float-bits, the 0.0/-0.0 sharing); datetimes are refuted (textlibs-plist-binary-datetime). The XML writer and parser are parameters. Scope limit: no subclasses of the builtin types (PlistWrite.lean). That the writer succeeds is WriteSucceeds." }
,
  { id := "textlibs-plist-binary-float-bits", pyFile := "Lib/plistlib.py"
    pyFns := ["_BinaryPlistWriter._flatten", "_BinaryPlistWriter._getrefnum"]
    statement := "The binary round trip keeps the bits of every float: loads(dumps([x, y], fmt=FMT_BINARY)) is a list of two floats with the bits of x and y."
    source := "invariant: the binary format stores IEEE doubles exactly; the XML twin keeps -0.0", status := .refuted
    prop := ``Plist.BinaryFloatBits, thm := some ``Plist.binaryFloatBits_refuted
    bug := some "textlibs-plist-binary-negative-zero"
    notes := "[0.0, -0.0]: _flatten finds (float, -0.0) equal to the (float, 0.0) already in _objtable, so both elements refer to one object and loads gives [0.0, 0.0]. BinaryRoundTrip proves the narrowed form (same bits or equal)." }
,
  { id := "textlibs-plist-binary-datetime", pyFile := "Lib/plistlib.py"
    pyFns := ["_BinaryPlistWriter._write_object", "_BinaryPlistParser._read_object"]
    statement := "Every naive datetime in datetime.min..datetime.max written alone with dumps(fmt=FMT_BINARY) is read back by loads as the same datetime."
    source := "Doc/library/plistlib.rst (datetime.datetime is a supported value); invariant: round trip", status := .refuted
    prop := ``Plist.BinaryDateRoundTrip, thm := some ``Plist.binaryDateRoundTrip_refuted
    bug := some "textlibs-plist-binary-datetime-max"
    notes := "datetime.max: total_seconds() rounds to 252423993600.0, and datetime(2001, 1, 1) + timedelta(seconds=f) overflows, so loads raises InvalidFileException. The reader's timedelta(seconds=float) is modelled exactly (accum, the leftover rounding, microseconds_to_delta_ex) and checked by the difftest." }
,
  { id := "textlibs-plist-count-to-size", pyFile := "Lib/plistlib.py"
    pyFns := ["_count_to_size"]
    statement := "For every count below 2**64, _count_to_size(count) is 1, 2, 4 or 8 and is the smallest of them whose bytes hold count."
    source := "invariant: the reference and offset sizes of the binary format (:683-687, :700-701)", status := .proven
    prop := ``Plist.CountToSizeMinimal, thm := some ``Plist.countToSizeMinimal_proven }
,
  { id := "textlibs-plist-invalid-file-exception", pyFile := "Lib/plistlib.py"
    pyFns := ["InvalidFileException.__init__"]
    statement := "InvalidFileException(message) has str(e) == message, class InvalidFileException, is a ValueError and is caught by parse's except; raise InvalidFileException() uses the default message 'Invalid file' and raises an exception of class InvalidFileException whose message is 'Invalid file', which is a ValueError (so parse's own except clause catches it) and an Exception; with no frame left the instantiation raises RecursionError instead."
    source := "Lib/plistlib.py:467-469; Doc/library/plistlib.rst (InvalidFileException)", status := .proven
    prop := ``Plist.InvalidFileSpec, thm := some ``Plist.invalidFileSpec_proven }
,
  { id := "textlibs-plist-read", pyFile := "Lib/plistlib.py"
    pyFns := ["_BinaryPlistParser._read"]
    statement := "For every buffer, position and size, _read(size) returns the next size bytes when that many are left and raises InvalidFileException otherwise, whatever the chunking by _MIN_READ_BUF_SIZE."
    source := "Lib/plistlib.py:522-532 (the short-read check :526-527)", status := .proven
    prop := ``Plist.ReadSpec, thm := some ``Plist.readSpec_proven }
,
  { id := "textlibs-plist-read-ints", pyFile := "Lib/plistlib.py"
    pyFns := ["_BinaryPlistParser._read_ints"]
    statement := "For every n and size, _read_ints(n, size) splits the next size * n bytes into n big-endian integers of size bytes, for every size other than 0 (struct for 1, 2, 4, 8; int.from_bytes for 3, 5-7 and above 8); size 0 and a short read raise InvalidFileException."
    source := "Lib/plistlib.py:534-542", status := .proven
    prop := ``Plist.ReadIntsSpec, thm := some ``Plist.readIntsSpec_proven }
,
  { id := "textlibs-plist-get-size", pyFile := "Lib/plistlib.py"
    pyFns := ["_BinaryPlistParser._get_size"]
    statement := "_get_size(tokenL) returns tokenL unless it is 0xF; for 0xF it raises IndexError at the end of the file, otherwise keeps the low two bits of the marker byte (& 0x3, whatever its high bits) and reads a big-endian size of 1, 2, 4 or 8 bytes, raising struct.error('unpack requires a buffer of N bytes') when fewer are left."
    source := "Lib/plistlib.py:512-520", status := .proven
    prop := ``Plist.GetSizeSpec, thm := some ``Plist.getSizeSpec_proven }
,
  { id := "textlibs-plist-read-token", pyFile := "Lib/plistlib.py"
    pyFns := ["_BinaryPlistParser._read_object"]
    statement := "After the token byte, _read_object gives None, False, True and b'' for 0x00, 0x08, 0x09, 0x0f; for 0x1L the int of the next 1 << L bytes (signed from L = 3, silently fewer at the end of the file); for 0x22 the float32 through PyFloat_Unpack4 and for 0x23 the float64, with struct.error when short; for 0x33 datetime(2001, 1, 1) + timedelta(seconds=f) of the double f; for 0x8L UID of the next 1 + L bytes; and InvalidFileException for every token outside these and the sized 0x4, 0x5, 0x6, 0xA, 0xD families."
    source := "Lib/plistlib.py:560-613, :640-641", status := .proven
    prop := ``Plist.ReadTokenSpec, thm := some ``Plist.readTokenSpec_proven }
,
  { id := "textlibs-plist-load-dispatch", pyFile := "Lib/plistlib.py"
    pyFns := ["load", "loads"]
    statement := "With fmt=None, load raises InvalidFileException for every header that is neither XML nor bplist00 and hands every XML header to the XML parser; for any other hashable object not equal to a format _FORMATS[fmt] raises KeyError(fmt) (an fmt made equal to a format by its own __eq__/__hash__ is a stated scope limit), and for an unhashable one the frozendict lookup's TypeError(\"cannot use '<type>' as a frozendict key (<hash error>)\"); fmt=FMT_XML always goes to the XML parser and fmt=FMT_BINARY to the binary parser."
    source := "Lib/plistlib.py:898-913", status := .proven
    prop := ``Plist.LoadDispatchSpec, thm := some ``Plist.loadDispatchSpec_proven }
,
  { id := "textlibs-plist-loads-str", pyFile := "Lib/plistlib.py"
    pyFns := ["loads"]
    statement := "loads(s) for a str s raises TypeError('value must be bytes-like object when fmt is FMT_BINARY') with fmt=FMT_BINARY, and otherwise loads the UTF-8 encoding of s, propagating the UnicodeEncodeError of a lone surrogate."
    source := "Lib/plistlib.py:920-926; Doc/library/plistlib.rst (data can be a string when fmt equals FMT_XML)", status := .proven
    prop := ``Plist.LoadsStrSpec, thm := some ``Plist.loadsStrSpec_proven }
,
  { id := "textlibs-plist-write-succeeds", pyFile := "Lib/plistlib.py"
    pyFns := ["dumps", "dump", "_BinaryPlistWriter.write", "_BinaryPlistWriter._flatten",
      "_BinaryPlistWriter._getrefnum", "_BinaryPlistWriter._write_size", "_BinaryPlistWriter._write_object"]
    statement := "With len(heap) + 8 frames, dumps(value, fmt=FMT_BINARY) returns bytes for every object graph (sharing and cycles included) of None, bools, ints in -2**63..2**64-1, floats, strs without lone surrogates, bytes, bytearrays, UIDs with data in 0..2**64-1, naive datetimes (with aware_datetime=False), lists, tuples, and dicts and frozendicts whose keys are all strs (or with skipkeys), whatever sort_keys."
    source := "Doc/library/plistlib.rst (supported value types; TypeError and OverflowError are the documented failures)", status := .proven
    prop := ``Plist.WriteSucceeds, thm := some ``Plist.writeSucceeds_proven
    notes := "The frame bound comes from _flatten recursing only into objects it has not numbered (notSeen decreases). Together with BinaryRoundTrip this pins that _flatten numbers every element, dict keys and values included. Aware datetimes and naive ones with aware_datetime=True (local time) are not covered; subclasses of the builtin types are a scope limit." }
,
  { id := "textlibs-plist-write-errors", pyFile := "Lib/plistlib.py"
    pyFns := ["dumps", "dump", "_BinaryPlistWriter._write_object", "_BinaryPlistWriter.write"]
    statement := "dumps(w, fmt=FMT_BINARY) raises OverflowError(str(w)) for every int outside -2**63..2**64-1, ValueError('UIDs must be positive') for a UID with negative data and OverflowError('UID(d)') for data >= 2**64, TypeError(str(w)) for an unsupported object, UnicodeEncodeError for every str with a lone surrogate, TypeError(\"can't subtract offset-naive and offset-aware datetimes\") for an aware datetime without aware_datetime, and OverflowError('date value out of range') when an aware datetime's UTC time leaves the datetime range; dumps(value, fmt=f) raises ValueError('Unsupported format: %r') for fmt None or any other hashable object not equal to a format (an fmt made equal to FMT_XML by its own __eq__/__hash__ is a stated scope limit), and for an unhashable fmt the frozendict lookup's TypeError(\"cannot use '<type>' as a frozendict key (<hash error>)\") (another exception from __hash__ propagates); a dict root with a non-str key and skipkeys=False raises TypeError('keys must be strings') whatever sort_keys (:174-176 and :738-741); an aware datetime with aware_datetime=True (UTC offset 0, or a UTC time in range) is written as token 0x33 and the 8 bytes of the double nearest its UTC time in seconds since 2001-01-01, microseconds included; fmt=FMT_XML always goes to the XML writer; and a naive datetime alone is written as token 0x33 and the 8 bytes of the double nearest (value - datetime(2001, 1, 1)) in seconds, with the exact offset table and trailer."
    source := "Doc/library/plistlib.rst (TypeError for unsupported types, OverflowError for unrepresentable ints); Lib/plistlib.py:788-791, :803, :808-815, :826, :832-843, :869, :934-935, :174-176, :738-741; Objects/dictobject.c:2442-2460", status := .proven
    prop := ``Plist.WriteErrors, thm := some ``Plist.writeErrors_proven }
,
  { id := "textlibs-plist-date-whole-seconds", pyFile := "Lib/plistlib.py"
    pyFns := ["_BinaryPlistWriter._write_object", "_BinaryPlistParser._read_object"]
    statement := "Every whole-second datetime in datetime.min..datetime.max survives the binary format: the float _write_object writes for it, read back by _read_object as datetime(2001, 1, 1) + timedelta(seconds=f), is the same instant: the naive wall time with aware_datetime=False, and the UTC time with aware_datetime=True for an aware datetime with a whole-second fixed offset whose UTC time is in range."
    source := "Doc/library/plistlib.rst (datetime.datetime is supported; aware_datetime converts to UTC); Lib/plistlib.py:587-595, :808-815", status := .proven
    prop := ``Plist.DateWholeSeconds, thm := some ``Plist.dateWholeSeconds_proven
    notes := "Uses the exact model of timedelta(seconds=float) (accum, leftover rounding, microseconds_to_delta_ex) and the binary64 model. Datetimes with microseconds are not all kept: textlibs-plist-binary-datetime refutes the general round trip at datetime.max (InvalidFileException), and far from 2001 microseconds are lost. ReadTokenSpec ties token 0x33 to this computation." }
,
  { id := "textlibs-plist-uid-init", pyFile := "Lib/plistlib.py"
    pyFns := ["UID.__init__"]
    statement := "UID(data) accepts exactly the ints 0 <= data < 2**64 (bools included) and stores the object itself; otherwise, in the order of its checks, TypeError('data must be an int') for a non-int, ValueError('UIDs cannot be >= 2**64') for data >= 2**64, ValueError('UIDs must be positive') for data < 0."
    source := "Lib/plistlib.py:81-88", status := .proven
    prop := ``Plist.UidInitSpec, thm := some ``Plist.uidInitSpec_proven
    notes := "Scope limit: an int subclass overriding the comparisons is not modelled (its __ge__/__lt__ would run). Wrong functions rejected on 3.15.2 (mutated plistlib.py under the difftest): '>' for '>=', '<=' for '<', storing int(data), type(data) is not int." }
,
  { id := "textlibs-plist-uid-repr", pyFile := "Lib/plistlib.py"
    pyFns := ["UID.__repr__"]
    statement := "repr(u) is the class's __name__, '(', repr(u.data), ')': the decimal digits of an int data (the int/str-limit ValueError past 4300 digits), True/False for a bool, and any other object's own repr() or its exception."
    source := "Lib/plistlib.py:93-94", status := .proven
    prop := ``Plist.UidReprSpec, thm := some ``Plist.uidReprSpec_proven
    notes := "u.data is a plain attribute and may hold any object after construction; the difftest reassigns it. Wrong functions rejected on 3.15.2: str(data) for repr(data), the constant 'UID' for the class name, '<' '>' for the parentheses." }
,
  { id := "textlibs-plist-uid-reduce", pyFile := "Lib/plistlib.py"
    pyFns := ["UID.__reduce__", "UID.__init__"]
    statement := "u.__reduce__() is (type(u), (u.data,)) with the data object itself, so copy.copy and pickle rebuild an instance of the same class holding the same data whenever it passes UID.__init__, and raise __init__'s exception for a data reassigned out of range."
    source := "Lib/plistlib.py:96-97, :81-88", status := .proven
    prop := ``Plist.UidReduceSpec, thm := some ``Plist.uidReduceSpec_proven
    notes := "Checked through copy.copy on 3.15.2. Wrong functions rejected: UID for self.__class__, int(self.data), an empty argument tuple." }
,
  { id := "textlibs-plist-uid-eq", pyFile := "Lib/plistlib.py"
    pyFns := ["UID.__eq__"]
    statement := "u.__eq__(other) returns NotImplemented for anything that is not a UID instance, and otherwise self.data == other.data with self.data on the left: True/False by value for ints and bools, else whatever the objects' == returns or raises."
    source := "Lib/plistlib.py:99-102", status := .proven
    prop := ``Plist.UidEqSpec, thm := some ``Plist.uidEqSpec_proven
    notes := "Wrong functions rejected on 3.15.2: False for NotImplemented, other.data == self.data, type(other) is not type(self)." }
,
  { id := "textlibs-plist-uid-hash", pyFile := "Lib/plistlib.py"
    pyFns := ["UID.__hash__", "UID.__eq__"]
    statement := "u.__hash__() is hash(u.data): n % (2**61 - 1) for an int n >= 0 (every data __init__ accepts), minus the hash of |n| for a negative int (-1 becoming -2), 0/1 for bools, and another object's own hash() or its exception; UIDs whose int data compare equal hash equal."
    source := "Lib/plistlib.py:104-105; Objects/longobject.c long_hash", status := .proven
    prop := ``Plist.UidHashSpec, thm := some ``Plist.uidHashSpec_proven
    notes := "Wrong functions rejected on 3.15.2: hash((data,)), hash(data) ^ 1, hash(id(self))." }
,
  { id := "textlibs-plist-encode-base64", pyFile := "Lib/plistlib.py"
    pyFns := ["_encode_base64", "_decode_base64"]
    statement := "_encode_base64(s, maxlinelength) is padded standard base64 of a bytes s with no final newline, cut into lines of maxlinelength rounded down to a multiple of 4 (at least 4; no cut for 0); it raises TypeError for a str or non-buffer s, the buffer's own exception, ValueError('Cannot convert negative int') for a negative width and OverflowError for one >= 2**64; what it returns decodes back to s through _decode_base64 at every width."
    source := "Lib/plistlib.py:124-125, :127-132; Modules/binascii.c binascii_b2a_base64_impl", status := .proven
    prop := ``Plist.EncodeBase64Spec, thm := some ``Plist.encodeBase64Spec_proven
    notes := "Mirrors the 3.15.2 body (wrapcol=, newline=False) through the 3.15.2 binascii model (B2a64OptionLaw, B64RoundTripAll). Not called by plistlib itself in 3.15.2 (write_bytes calls binascii directly). Wrong functions rejected on 3.15.2: newline=True, wrapcol=76, no wrapcol." }
,
  { id := "textlibs-plist-decode-base64", pyFile := "Lib/plistlib.py"
    pyFns := ["_decode_base64"]
    statement := "_decode_base64(s) is the lenient standard base64 decoder (bytes outside the alphabet skipped) on the bytes of s, a str being UTF-8 encoded first: a str's non-ASCII characters are skipped, a lone surrogate raises str.encode's UnicodeEncodeError, and a non-buffer raises TypeError('argument should be bytes, buffer or ASCII string, not ...')."
    source := "Lib/plistlib.py:127-132; Modules/binascii.c binascii_a2b_base64_impl", status := .proven
    prop := ``Plist.DecodeBase64Spec, thm := some ``Plist.decodeBase64Spec_proven
    notes := "Wrong functions rejected on 3.15.2: latin-1 for utf-8, a2b_base64 on the str itself, strict_mode=True for bytes." }
,
  { id := "textlibs-plist-escape", pyFile := "Lib/plistlib.py"
    pyFns := ["_escape"]
    statement := "_escape(text) raises ValueError(\"strings can't contain control characters; use bytes instead\") for a text holding a C0 control other than tab, LF and CR, and otherwise returns the text with CRLF and lone CR made LF and every &, <, > escaped exactly once (&amp; &lt; &gt;)."
    source := "Lib/plistlib.py:119-122, :181-191", status := .proven
    prop := ``Plist.EscapeSpec, thm := some ``Plist.escapeSpec_proven
    notes := "The five str.replace calls are modelled as left-to-right non-overlapping replacement and proven equal to one pass (normNl, escChar). Wrong functions rejected on 3.15.2: no CR replacement, &#38; for &amp;, \\x0b allowed, CRLF made two LFs." }
,
  { id := "textlibs-plist-date-from-string", pyFile := "Lib/plistlib.py"
    pyFns := ["_date_from_string"]
    statement := "_date_from_string(s, aware) for a str s starting with YYYY[-MM[-DD[THH[:MM[:SS]]]]]Z (ASCII digits; anything may follow the Z) is datetime(*fields) (tzinfo=UTC when aware): TypeError for a missing month or day, then the constructor's range ValueErrors in order (year, month, day, hour, minute, second), else that datetime; every other str raises AttributeError(\"'NoneType' object has no attribute 'groupdict'\")."
    source := "Lib/plistlib.py:137, :140-151; Modules/_datetimemodule.c:659-680, :686-711, :1210-1240", status := .proven
    prop := ``Plist.DateFromStringSpec, thm := some ``Plist.dateFromStringSpec_proven
    notes := "The regex is modelled greedily: its groups are nested, optional and start with -, T or :, so no shorter choice can be followed by Z where the greedy one is not. Wrong functions rejected on 3.15.2: the aware branch inverted, an optional Z; search for match is rejected by the statement's second conjunct (instance 'x2020-01-01Z'), and by the difftest once leading junk is generated." }
,
  { id := "textlibs-plist-date-to-string", pyFile := "Lib/plistlib.py"
    pyFns := ["_date_to_string"]
    statement := "_date_to_string(d, False) is YYYY-MM-DDTHH:MM:SSZ of d's own wall-clock fields, zero-padded, microseconds dropped and any offset ignored; with aware_datetime=True it is that text of d.astimezone(UTC): a fixed non-zero offset subtracted (OverflowError('date value out of range') outside datetime's range), a zero offset unchanged, a naive d through the local-time conversion (its exception passing through)."
    source := "Lib/plistlib.py:154-160; Modules/_datetimemodule.c datetime_astimezone", status := .proven
    prop := ``Plist.DateToStringSpec, thm := some ``Plist.dateToStringSpec_proven
    notes := "The local-time conversion of a naive datetime is a parameter (the difftest runs with TZ=UTC away from datetime.min/max, where local_to_seconds' one-day probes raise). Scope limit: fixed-offset tzinfo. Wrong functions rejected on 3.15.2: '%d' for the year, no astimezone, minute for second." }
,
  { id := "textlibs-plist-dict-items", pyFile := "Lib/plistlib.py"
    pyFns := ["_dict_items"]
    statement := "_dict_items(d, sort_keys, skipkeys) returns d's items as they are when sort_keys is false; with sort_keys and not skipkeys it raises TypeError('keys must be strings') for any non-str key; otherwise it returns the items whose key is a str, in strictly increasing code-point order of the keys (a permutation of them, values never compared)."
    source := "Lib/plistlib.py:162-178", status := .proven
    prop := ``Plist.DictItemsSpec, thm := some ``Plist.dictItemsSpec_proven
    notes := "New in 3.15; mirrors the 3.15.2 body. Keys pairwise different is the dict's type invariant. Scope limit: str keys are exact strs. Wrong functions rejected on 3.15.2: reverse order, sorting by reversed key, filtering without sort_keys, skipping instead of raising." }
,
  { id := "textlibs-plist-is-fmt-xml", pyFile := "Lib/plistlib.py"
    pyFns := ["_is_fmt_xml"]
    statement := "_is_fmt_xml(header) is true exactly when the header starts with <?xml or <plist, as ASCII, after a UTF-8 BOM, in UTF-16-BE after FE FF, or in UTF-16-LE after FF FE."
    source := "Lib/plistlib.py:434-460", status := .proven
    prop := ``Plist.IsFmtXmlSpec, thm := some ``Plist.isFmtXmlSpec_proven
    notes := "Wrong functions rejected on 3.15.2: only <?xml, UTF-16-BE after the LE BOM, a prefix shortened by one byte." }
,
  { id := "textlibs-plist-is-fmt-binary", pyFile := "Lib/plistlib.py"
    pyFns := ["_is_fmt_binary"]
    statement := "_is_fmt_binary(header) is true exactly when the header starts with b'bplist00' (never for fewer than 8 bytes)."
    source := "Lib/plistlib.py:872-873", status := .proven
    prop := ``Plist.IsFmtBinarySpec, thm := some ``Plist.isFmtBinarySpec_proven
    notes := "Wrong functions rejected on 3.15.2: header[:6] == b'bplist', header == b'bplist00', header[1:9]." }
,
  { id := "textlibs-plist-xml-writeln", pyFile := "Lib/plistlib.py"
    pyFns := ["_DumbXMLWriter.writeln"]
    statement := "writeln(line) makes exactly the file.write calls: b'\\n' alone for an empty str or bytes; otherwise (a str strictly UTF-8 encoded first, a lone surrogate raising before any write) self._indent_level * self.indent, the line's bytes, b'\\n'; RecursionError with no frame left; the writer's fields unchanged."
    source := "Lib/plistlib.py:331-340", status := .proven
    prop := ``Plist.WritelnSpec, thm := some ``Plist.writelnSpec_proven
    notes := "The writer's file.write calls are a trace (frames left, exact str or bytes object) applied to any file by replay, so a raising file.write is covered at every call (difftest: PlxFile raising at call k). Scope limit: a writer whose method raised is not used again (dump discards it), so fields after an exception are not stated. Wrong functions rejected on 3.15.2: writing b'\\n' alone for every line, surrogatepass encoding, indent and line in one write." }
,
  { id := "textlibs-plist-xml-begin-element", pyFile := "Lib/plistlib.py"
    pyFns := ["_DumbXMLWriter.begin_element"]
    statement := "begin_element(e) writes '<e>' (UTF-8) at the current level, then pushes e on self.stack and raises self._indent_level by one; a lone surrogate in e raises before any write; RecursionError when writeln cannot run."
    source := "Lib/plistlib.py:312-315, :331-340", status := .proven
    prop := ``Plist.BeginElementSpec, thm := some ``Plist.beginElementSpec_proven
    notes := "Wrong functions rejected on 3.15.2: level raised before the write, pushing element.lower(), '<%s >'." }
,
  { id := "textlibs-plist-xml-end-element", pyFile := "Lib/plistlib.py"
    pyFns := ["_DumbXMLWriter.end_element"]
    statement := "end_element(e) with assertions on raises AssertionError when self._indent_level <= 0, IndexError('pop from empty list') on an empty stack, AssertionError when the popped top differs from e (popped already); under -O nothing is checked or popped; then the level drops by one and '</e>' is written at the new level."
    source := "Lib/plistlib.py:317-321, :331-340", status := .proven
    prop := ``Plist.EndElementSpec, thm := some ``Plist.endElementSpec_proven
    notes := "The -O case is proven but the difftest runs with assertions on. Wrong functions rejected on 3.15.2: '>= 0', peeking instead of popping, writing before lowering the level." }
,
  { id := "textlibs-plist-xml-simple-element", pyFile := "Lib/plistlib.py"
    pyFns := ["_DumbXMLWriter.simple_element", "_escape"]
    statement := "simple_element(e, value) writes '<e>' + _escape(value) + '</e>' for a value that is not None (_escape's ValueError for control characters raised before any write) and '<e/>' for None, UTF-8 encoded, at the current level; the fields do not change."
    source := "Lib/plistlib.py:323-329, :181-191, :331-340", status := .proven
    prop := ``Plist.SimpleElementSpec, thm := some ``Plist.simpleElementSpec_proven
    notes := "_escape is pinned by textlibs-plist-escape. Wrong functions rejected on 3.15.2: escaping only '<', 'if value:' for 'is not None', '<e></e>' for None." }
,
  { id := "textlibs-plist-xml-dumb-init", pyFile := "Lib/plistlib.py"
    pyFns := ["_DumbXMLWriter.__init__"]
    statement := "_DumbXMLWriter.__init__(file, indent_level, indent) writes nothing and leaves level = indent_level, stack = [], indent = indent (a str or bytes), which every later write uses."
    source := "Lib/plistlib.py:306-310", status := .proven
    prop := ``Plist.DumbInitSpec, thm := some ``Plist.dumbInitSpec_proven
    notes := "Wrong functions rejected on 3.15.2: level + 1, a non-empty initial stack, indent fixed to b'\\t'." }
,
  { id := "textlibs-plist-xml-writer-init", pyFile := "Lib/plistlib.py"
    pyFns := ["_PlistWriter.__init__"]
    statement := "_PlistWriter.__init__(file, indent_level, indent, writeHeader, ...) makes the one call file.write(PLISTHEADER) (the exact XML declaration and DOCTYPE bytes) when writeHeader is true and none otherwise, then calls _DumbXMLWriter.__init__, leaving level = indent_level, stack = [], the indent."
    source := "Lib/plistlib.py:113-116, :344-353", status := .proven
    prop := ``Plist.PlistWriterInitSpec, thm := some ``Plist.plistWriterInitSpec_proven
    notes := "sort_keys, skipkeys and aware_datetime are the WCfg the write_* entries take. Scope limit: the frames of the instantiation itself are the interpreter's (the difftest builds the writer outside its frame limit). Wrong functions rejected on 3.15.2: header always written, indent_level ignored, header without its final newline." }
,
  { id := "textlibs-plist-xml-write", pyFile := "Lib/plistlib.py"
    pyFns := ["_PlistWriter.write"]
    statement := "_PlistWriter.write(value) writes '<plist version=\"1.0\">' at the current level, then everything write_value(value) writes, then, unless write_value raised (its exception ending the call), '</plist>' at the level write_value left."
    source := "Lib/plistlib.py:355-358", status := .proven
    prop := ``Plist.WriteSpec, thm := some ``Plist.writeSpec_proven
    notes := "Wrong functions rejected on 3.15.2: '</plist >', the value indented one more level, '</plist>' written in a finally." }
,
  { id := "textlibs-plist-xml-write-value", pyFile := "Lib/plistlib.py"
    pyFns := ["_PlistWriter.write_value", "_date_to_string"]
    statement := "write_value(value) dispatches in source order: str -> <string>, True/False -> <true/>/<false/>, int in [-2**63, 2**64) -> <integer>%d</integer> else OverflowError(value) before writing, float -> <real>repr</real>, dict/frozendict -> write_dict, bytes/bytearray -> write_bytes, datetime -> <date>_date_to_string(value, aware_datetime)</date> (its exception first), tuple/list -> write_array; anything else TypeError('unsupported type: <class ...>'); containers call write_value back with the frames left."
    source := "Lib/plistlib.py:360-393, :154-160", status := .proven
    prop := ``Plist.WriteValueSpec, thm := some ``Plist.writeValueSpec_proven
    notes := "Mirrors the 3.15.2 body (frozendict). repr(float) is the exact float_repr model. Scope limit: exact builtin types (WObj); naive datetimes with aware_datetime go through the local-time parameter. Wrong functions rejected on 3.15.2: upper bound 2**63, a 12-digit real, tuples refused, True as <integer>1</integer>." }
,
  { id := "textlibs-plist-xml-write-bytes", pyFile := "Lib/plistlib.py"
    pyFns := ["_PlistWriter.write_bytes"]
    statement := "write_bytes(data) writes <data> at level L, each non-empty line of the padded base64 of data wrapped every max(16, 76 - len((indent*L).expandtabs())) // 4 * 4 characters at level L, then end_element('data') (AssertionError under assertions when L + 1 <= 0) and </data> at level L; under -O the pushed 'data' stays on the stack."
    source := "Lib/plistlib.py:395-405; Modules/binascii.c binascii_b2a_base64_impl", status := .proven
    prop := ``Plist.WriteBytesSpec, thm := some ``Plist.writeBytesSpec_proven
    notes := "Mirrors the 3.15.2 body (b2a_base64 wrapcol=, no textwrap); the base64 text is the binascii model's, through EncodeBase64Spec. bytes values < 256 is the type invariant. Wrong functions rejected on 3.15.2: minimum 20, no expandtabs, the level not dropped." }
,
  { id := "textlibs-plist-xml-write-dict", pyFile := "Lib/plistlib.py"
    pyFns := ["_PlistWriter.write_dict", "_dict_items"]
    statement := "write_dict(d) writes <dict/> for an empty dict; otherwise <dict>, then _dict_items(d, sort_keys, skipkeys) (its TypeError after <dict>), then per item in that order: a non-str key skipped under skipkeys, else TypeError('keys must be strings'); a str key as <key>escaped</key> followed by write_value(value), for any behaviour of write_value; the first exception stops it; then end_element('dict')."
    source := "Lib/plistlib.py:407-421, :162-178", status := .proven
    prop := ``Plist.WriteDictSpec, thm := some ``Plist.writeDictSpec_proven
    notes := "Mirrors the 3.15.2 body (_dict_items, frozendict). write_value is a parameter, so a raising or re-entrant write_value is covered. Wrong functions rejected on 3.15.2: value before key, str(key) for non-str keys, always sorting." }
,
  { id := "textlibs-plist-xml-write-array", pyFile := "Lib/plistlib.py"
    pyFns := ["_PlistWriter.write_array"]
    statement := "write_array(a) writes <array/> for an empty list or tuple; otherwise <array>, then write_value of each item in order (any behaviour; the first exception stops it), then end_element('array') from the fields left."
    source := "Lib/plistlib.py:423-431", status := .proven
    prop := ``Plist.WriteArraySpec, thm := some ``Plist.writeArraySpec_proven
    notes := "Wrong functions rejected on 3.15.2: reversed order, <array/> for one item, <array></array> for empty." }

,
  { id := "textlibs-email-terminal-copy", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["Terminal.__new__", "Terminal.__getnewargs__"]
    statement := "For every terminal class, text and type, Terminal(text, type) is that text and type with no defects; for every WhiteSpaceTerminal or ValueTerminal (any text, type, defects) copy.copy and pickling give back the class, text, type and defects; for an EWWhiteSpaceTerminal the copy keeps class, type and defects but its text is '' (its __str__, which __getnewargs__ passes to __new__)."
    source := ":911-915, :947-948, :977-978; Lib/copyreg.py __newobj__, Lib/copy.py _reconstruct", status := .proven
    prop := ``PyLean.TextLibs.Email.TerminalCopySpec, thm := some ``PyLean.TextLibs.Email.terminalCopySpec_proven
    notes := "EmailAccess.lean (termNew, termGetnewargs, termCopy), EmailAccessSpec.lean. Wrong functions: __getnewargs__ giving (token_type, str(self)) swaps text and type; giving str.__str__(self) keeps ' ' for an EW whitespace terminal (3.15.2 copies it to '', and ew == copy.copy(ew) is False). Scope: a non-str value (str() of it) and instance attributes beyond token_type/defects are not modelled. Smoke-tested on 3.15.2 (copy.copy, pickle, deepcopy of ValueTerminal and EWWhiteSpaceTerminal); the emailacc difftest copies every terminal of every parsed tree." }
,
  { id := "textlibs-email-terminal-startswith-fws", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["WhiteSpaceTerminal.startswith_fws"]
    statement := "For every text, type and defects: ValueTerminal.startswith_fws() is False (even for ' '); a WhiteSpaceTerminal or EWWhiteSpaceTerminal with an empty text returns itself (the empty str), otherwise whether its first character is a space or tab (its text, not its __str__); the truth value is the folder's Tok.startsFws."
    source := ":957-958, :967-968; callers :2888, :2898, :3016, :3056", status := .proven
    prop := ``PyLean.TextLibs.Email.TerminalStartsFwsSpec, thm := some ``PyLean.TextLibs.Email.terminalStartsFwsSpec_proven
    notes := "EmailAccess.lean termStartsFws (Sum Tok Bool: the object itself or a bool), EmailAccessSpec.lean. Wrong functions: returning False for the empty text (Python returns the falsy str), reading __str__ (EW whitespace would answer ''), a ValueTerminal checking its text. Smoke-tested on 3.15.2: WhiteSpaceTerminal('', 'fws') -> WhiteSpaceTerminal(''), ValueTerminal(' ', 'x') -> False, '\\t' -> True." }
,
  { id := "textlibs-email-all-defects", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["TokenList.all_defects", "Terminal.all_defects"]
    statement := "For every tree, all_defects is the defects of every token in preorder (each token's own list in order); TokenList(xs) of every class has its own empty defects and the elements xs, so its all_defects are the elements' only; get_address_list('x y')[0].all_defects is [addr-spec local part with no domain, local-part is not dot-atom..., missing '.' between words]."
    source := ":138-140, :154-155, :924-925; module docstring :56-58 (a terminal's defects are its all_defects)", status := .proven
    prop := ``PyLean.TextLibs.Email.AllDefectsSpec, thm := some ``PyLean.TextLibs.Email.allDefectsSpec_proven
    notes := "EmailBase.lean Tok.allDefects/mkL, EmailAccessSpec.lean (allDefects_sub by mutual induction against Tok.sub). Wrong functions: leaving out self.defects, or children before self, fails the preorder statement and the run; an __init__ copying a source list's defects fails mkL. Scope: object identity (sum(..., self.defects) returns self.defects itself for an empty list) is not modelled. Smoke-tested on 3.15.2; emailacc difftest compares all_defects at every token." }
,
  { id := "textlibs-email-contains-token-type", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["TokenList.contains_token_type", "Terminal.contains_token_type"]
    statement := "For every tree and list of type names, contains_token_type is True iff some token of the tree (itself included) has one of the types (a TokenList of type None has none); for one type it equals the folder's Tok.hasTy; runs: get_domain_literal('[1.2.3.4]') contains 'ptext', not 'atext', and one of ('domain-literal','x'); get_address_list('a@b') contains 'mailbox', not 'group'."
    source := ":169-175 (new in 3.15), :944-945; caller :2930", status := .proven
    prop := ``PyLean.TextLibs.Email.ContainsTySpec, thm := some ``PyLean.TextLibs.Email.containsTySpec_proven
    notes := "EmailAccess.lean Tok.containsTy, EmailAccessSpec.lean (mutual induction). Wrong functions: checking only the elements (not self), only the first level, or treating None as 'None' fail the general statement. Smoke-tested on 3.15.2; emailacc difftest asks 12 queries at every token." }
,
  { id := "textlibs-email-comments", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["TokenList.comments", "Comment.comments", "Terminal.comments"]
    statement := "For every tree whose CFWS lists hold only terminals and Comments (as get_cfws builds them), comments is the content of each outermost comment in order; for every element list a CFWSList reads content of its 'comment' elements only, a Comment answers [its content], a terminal []; get_cfws(' (a(b)c) (d) x') -> ['a(b)c', 'd'], get_phrase('a (x) b (y)') -> ['x', 'y']."
    source := ":163-167, :211-212, :303-309, :941-942", status := .proven
    prop := ``PyLean.TextLibs.Email.CommentsSpec, thm := some ``PyLean.TextLibs.Email.commentsSpec_proven
    notes := "EmailAccess.lean Tok.comments/wsComments/contentOf (QuotedString.content for a 'comment'-typed QuotedString, AttributeError for other classes), EmailAccessSpec.lean (comments_outer by mutual induction). Wrong functions: listing nested comments separately, or a CFWSList recursing, fails the general statement and the first run. Recursion depth on deep nesting is modelled only for Comment.__str__/content (EmailFrames.lean). Smoke-tested on 3.15.2; emailacc difftest at every token." }
,
  { id := "textlibs-email-quoted-content", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["QuotedString.content", "QuotedString.quoted_value"]
    statement := "For every quoted string of the grammar's shape ([CFWS] bare-quoted-string [CFWS]), content is the bare quoted string's text and quoted_value quote_string of it with each CFWS as one space; without a bare quoted string content is None; LocalPart.value is self[0].quoted_value for a 'quoted-string' first element and self[0].value otherwise (IndexError when empty); runs: ' \"a\\\"b\" (c)' -> content 'a\"b', quoted_value ' \"a\\\"b\" '; local parts '\"a\\\"b\"' and '\"a b\"' keep their quotes in value."
    source := ":250-264, :633-637; docstring :1281-1283", status := .proven
    prop := ``PyLean.TextLibs.Email.QuotedStringSpec, thm := some ``PyLean.TextLibs.Email.quotedStringSpec_proven
    notes := "EmailAccess.lean contentOf/quotedValue/localPartValue, EmailAccessSpec.lean. Wrong functions: quoted_value using .value of the bare string drops the quotes; content returning str() keeps them; LocalPart.value always .value drops the quoting of a quoted local part. Smoke-tested on 3.15.2; emailacc difftest (content, quoted_value, value at every token)." }
,
  { id := "textlibs-email-tokenlist-init", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["TokenList.__init__"]
    statement := "For every element type, class and arguments, TokenList(*args, **kw): any keyword raises TypeError('list() takes no keyword arguments') first; two or more positional arguments TypeError('list expected at most 1 argument, got <n>'); none gives an empty list; for one iterable, what iter() raises, else what the length hint raises, else the items the iterator yields in order until it stops, or the first exception a next() raises (later items never asked); the new instance's defects is empty; for an exact list xs this is the parser's mkL c xs of every class."
    source := ":138-140; Objects/clinic/listobject.c.h:411-434; Objects/listobject.c:3544-3565, :1478-1531, :1301-1359", status := .proven
    prop := ``PyLean.TextLibs.Email.TokenListInitSpec, thm := some ``PyLean.TextLibs.Email.tokenListInitSpec_proven
    notes := "EmailAccess.lean PyIterable/drainSteps/listExtend/tokenListInit (an iterable over an abstract element type: iter(), the length hint, then fallible next() steps), EmailAccessGen.lean. Wrong functions: keeping only the first item, reversing, or swallowing the iterator's exception fail the item conjuncts; checking the count before the keywords fails the keyword conjunct (TokenList(1, 2, x=1)); copying the source's defects fails the mkL conjunct. Scope: object identity (each instance's own defects list) and a list that is its own iterable (only through an explicit second __init__ call) are not modelled. Smoke-tested on 3.15.2 (TokenList(1, 2), TokenList(x=1), TokenList(1, 2, x=1), TokenList(1), a generator raising ValueError after one item, __len__ raising ValueError, __iter__ raising KeyError); the emailacc difftest builds a TokenList from a generator over each root's elements that raises at a chosen position." }
,
  { id := "textlibs-email-repr", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["TokenList.__repr__", "Terminal.__repr__"]
    statement := "For every tree: a token list's repr is '<Class>(' + list.__repr__(self) + ')', '<Class>([])' when empty and its elements' reprs joined by ', ' in brackets otherwise; a terminal of every class is '<Class>(' + str.__repr__(its text) + ')', with str.__repr__'s quoting and escaping, of its text and not its __str__; runs: TokenList() -> 'TokenList([])', TokenList([TokenList(), ValueTerminal('a', 'x')]), ValueTerminal(\"it's\\n\", 'x') -> ValueTerminal(\"it's\\n\"), EWWhiteSpaceTerminal(' ', 'fws') -> EWWhiteSpaceTerminal(' '), get_cfws(' (a)')."
    source := ":145-147, :917-918; Objects/listobject.c:602-668 (list_repr)", status := .proven
    prop := ``PyLean.TextLibs.Email.ReprSpec, thm := some ``PyLean.TextLibs.Email.reprSpec_proven
    notes := "EmailBase.lean Tok.repr/reprs, UnicodeObj unicodeRepr (str.__repr__), EmailAccessGen.lean (reprs_eq: reprs is list.__repr__'s ', ' join). Wrong functions: 'Cls()' for an empty list fails the general conjunct and the TokenList([]) run; \"{}('{}')\".format without repr escaping fails the it's\\n run; using __str__ gives EWWhiteSpaceTerminal(''). Scope: a list containing itself ('[...]') cannot be a Tok. Smoke-tested on 3.15.2; emailacc difftest compares repr of every token." }
,
  { id := "textlibs-email-ppstr", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["TokenList.ppstr", "TokenList.pprint", "Terminal.pprint"]
    statement := "For every tree and every indent: each line of _pp(indent) is the indent followed by the line of _pp(''); ppstr(indent) is those lines joined by '\\n'; TokenList.pprint(indent) writes that and a newline; Terminal.pprint() writes '<Class>/<token_type>' and a newline for every class, text and defects; runs: get_dot_atom('a')[0].ppstr('  '), its pprint('>'), EWWhiteSpaceTerminal(' ', 'fws').pprint()."
    source := ":180-184, :920-921", status := .proven
    prop := ``PyLean.TextLibs.Email.PpIndentSpec, thm := some ``PyLean.TextLibs.Email.ppIndentSpec_proven
    notes := "EmailAccess.lean Tok.pp/ppstr/pprintOut, EmailAccessGen.lean (pp_append by mutual induction). Wrong functions: ppstr or pprint ignoring the indent (self._pp('')) fails the general conjuncts and the '  ' and '>' runs; Terminal.pprint printing 'ValueTerminal/' for every class fails the general conjunct. Scope: Terminal.pprint(indent) raises TypeError (it takes no indent), not modelled. Smoke-tested on 3.15.2; emailacc difftest compares ppstr(indent) and pprint(indent) of every root at a random indent, and pprint() of every terminal." }
,
  { id := "textlibs-email-addresses-msgids", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["AddressList.addresses", "MessageIDList.message_ids"]
    statement := "For every element list, a list is addresses (resp. message_ids) iff it is a sublist of the elements (order kept), holds only elements of type 'address' (resp. 'msg-id'), and has as many as there are; runs: get_address_list('a@b, c@d, x y') -> 'a@b', ' c@d', ' x y'; parse_message_ids('<a@b> <c@d>') -> '<a@b> ', '<c@d>'."
    source := ":316-317, :894-895", status := .proven
    prop := ``PyLean.TextLibs.Email.AddrMsgIdsSpec, thm := some ``PyLean.TextLibs.Email.addrMsgIdsSpec_proven
    notes := "EmailAccess.lean addressesOf/messageIdsOf, EmailAccessGen.lean (filter_iff). Wrong functions: reversing fails the sublist condition and the runs, dropping or duplicating one fails the count. Smoke-tested on 3.15.2; emailacc difftest compares both, as reprs in order, at every token." }
,
  { id := "textlibs-email-ws-comments", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["WhiteSpaceTokenList.comments"]
    statement := "For every element list, a CFWSList's comments are the content of each element whose token_type is 'comment', in order (others skipped; AttributeError for a 'comment' element without content), where the inherited TokenList.comments asks every element; runs: CFWSList([CFWSList([Comment(['x'])])]).comments is [] but TokenList(...) gives ['x']; CFWSList([ValueTerminal('x', 'comment')]).comments raises AttributeError but TokenList(...) gives []."
    source := ":163-167, :211-212", status := .proven
    prop := ``PyLean.TextLibs.Email.WsCommentsSpec, thm := some ``PyLean.TextLibs.Email.wsCommentsSpec_proven
    notes := "EmailAccess.lean wsComments/contentOf, EmailAccessGen.lean (wsComments_eq). Wrong function: inheriting TokenList.comments fails the general conjunct and both pairs of runs. On the trees get_cfws builds (terminals and Comments only) the two agree (CommentsSpec in textlibs-email-comments). Smoke-tested on 3.15.2; emailacc difftest at every token." }
,
  { id := "textlibs-email-addr-spec-value", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["AddrSpec.value"]
    statement := "For every element list and fuel: with one or two elements AddrSpec.value is self[0].value unchanged (with one, exactly Tok.value of it); with three or more self[0].value.rstrip() + self[1].value + self[2].value.lstrip(); empty raises IndexError; runs: get_addr_spec('a (c)') -> 'a ', get_addr_spec('a (c) @ (d) b') -> 'a@b'."
    source := ":556-559", status := .proven
    prop := ``PyLean.TextLibs.Email.AddrSpecValueSpec, thm := some ``PyLean.TextLibs.Email.addrSpecValueSpec_proven
    notes := "EmailBase.lean valueF (AddrSpec branch), EmailAccessGen.lean. Wrong functions: stripping on the short path fails the general conjunct and the 'a (c)' run; not stripping around '@' fails the 'a (c) @ (d) b' run. Smoke-tested on 3.15.2; emailacc difftest at every token." }
,
  { id := "textlibs-email-local-part-value", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["LocalPart.value"]
    statement := "For every local part whose first element is a QuotedString of the grammar's shape ([CFWS] bare-quoted-string [CFWS]), whatever it holds and whatever follows, value is quote_string of the content with each CFWS as one space, and Tok.value's LocalPart branch gives the same at every fuel; a 'quoted-string' first element of class QuotedString or BareQuotedString gives its quoted_value whatever it holds, of another class raises AttributeError (quoted_value); any other first element gives its .value; an empty local part raises IndexError, through LocalPart.value and through Tok.value's LocalPart branch at every fuel; runs: ' \"a b\" (c)' -> ' \"a b\" ', '(c) \"a\" ' -> ' \"a\" ', '\"a\"' -> '\"a\"'."
    source := ":633-637, :257-264; docstring :1281-1283", status := .proven
    prop := ``PyLean.TextLibs.Email.LocalPartValueSpec, thm := some ``PyLean.TextLibs.Email.localPartValueSpec_proven
    notes := "EmailAccess.lean localPartValue/quotedValue, EmailBase.lean valueF (LocalPart branch), EmailAccessGen.lean (fold_qs). Wrong functions: quote_string(self[0].content) drops the CFWS spaces and fails the general conjunct and the first two runs; self[0].value drops the quotes; `self[0].value if self else ''` fails the empty conjunct (LocalPart().value raises IndexError('list index out of range') on 3.15.2). Smoke-tested on 3.15.2; emailacc difftest at every token." }
,
  { id := "textlibs-email-pp", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["TokenList._pp", "Terminal._pp"]
    statement := "For every tree and indent, _pp gives one line per terminal and two per token list, each starting with the indent; exact text through the runs: ppstr of get_obs_local_part('a..b') (nested indents, the Defects suffix with the defect's repr), of get_unstructured('a\\x01b') (a terminal's [NonPrintableDefect(['\\x01'])]), pprint of ValueTerminal('a','atext') ('ValueTerminal/atext\\n') and of get_dot_atom('a'), repr of get_dot_atom('a.b')."
    source := ":145-147, :180-201, :917-934; Lib/email/errors.py:40-43, :100-106 (defect repr)", status := .proven
    prop := ``PyLean.TextLibs.Email.PpSpec, thm := some ``PyLean.TextLibs.Email.ppSpec_proven
    notes := "EmailAccess.lean Tok.pp/ppstr/pprintOut/defectRepr, EmailBase.lean Tok.repr; EmailAccessSpec.lean. Wrong functions: indenting children by a fixed amount, printing Terminal.pprint like _pp, str() instead of repr of the text fail the runs; the line count pins one open and one close line per list. Scope: the '!! invalid element' line (:190-192) needs a non-token element, which a Tok cannot hold and the parser never appends. Smoke-tested on 3.15.2; emailacc difftest compares repr and pprint output of every parsed root and _pp of every terminal." }
,
  { id := "textlibs-email-mailboxes", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["AddressList.mailboxes", "AddressList.all_mailboxes", "Address.mailboxes",
      "Address.all_mailboxes", "MailboxList.mailboxes", "MailboxList.all_mailboxes", "GroupList.mailboxes",
      "GroupList.all_mailboxes", "Group.mailboxes", "Group.all_mailboxes"]
    statement := "For every tree, mailboxes is all_mailboxes without the elements of type 'invalid-mailbox', every element of all_mailboxes is of type 'mailbox' or 'invalid-mailbox', and one raises iff the other does; an address list's are those of its 'address' elements; addresses are its 'address' elements; runs: get_address_list('a@b, x y, g: c@d, bad, e@f;, h@i') mailboxes a@b, c@d, e@f, h@i, all_mailboxes adding the invalid '\"x y\"' and 'bad' in place, 4 addresses; get_group('g:;') none."
    source := ":316-400; headerregistry.py:338-345 (groups built from all_mailboxes)", status := .proven
    prop := ``PyLean.TextLibs.Email.MailboxesSpec, thm := some ``PyLean.TextLibs.Email.mailboxesSpec_proven
    notes := "EmailAccess.lean Tok.mbs (class dispatch, IndexError and AttributeError paths), EmailAccessAddr.lean (mbs_rel by mutual induction). Wrong functions: Address.mailboxes keeping an invalid mailbox, MailboxList.all_mailboxes dropping them, GroupList/Group ignoring their guards: each fails the relation or the runs. Smoke-tested on 3.15.2; emailacc difftest at every token." }
,
  { id := "textlibs-email-display-names", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["Address.display_name", "Group.display_name", "NameAddr.display_name", "Mailbox.display_name"]
    statement := "For every element list: an address answers its group's display name and None for anything else first; a group its first element's; a name-addr None with one element, else its first element's; a mailbox its name-addr's, None for a bare addr-spec; an invalid mailbox None; an empty address, group, name-addr or mailbox raises IndexError; runs: the addresses of 'a@b, x y, g: c@d, bad, e@f;, h@i' -> None, None, 'g', None; 'Foo Bar <@r1,@r2:a.b@[1.2.3.4]>' -> 'Foo Bar'; 'a@b' -> None; group 'g:;' -> 'g'."
    source := ":335-337, :403-404, :412-415, :483-485, :510-511", status := .proven
    prop := ``PyLean.TextLibs.Email.DisplayNameSpec, thm := some ``PyLean.TextLibs.Email.displayNameSpec_proven
    notes := "EmailAccess.lean Tok.dispName (DisplayName.display_name is the reviewed displayName), EmailAccessAddr.lean. Wrong functions: NameAddr answering self[0] for one element (the angle-addr has no display_name: AttributeError), Mailbox not checking for a name-addr, Address answering a mailbox's. Smoke-tested on 3.15.2; emailacc difftest." }
,
  { id := "textlibs-email-mailbox-parts", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["NameAddr.local_part", "NameAddr.domain", "NameAddr.route", "NameAddr.addr_spec", "AngleAddr.local_part",
      "AngleAddr.domain", "AngleAddr.route", "AngleAddr.addr_spec", "ObsRoute.domains", "Mailbox.local_part",
      "Mailbox.domain", "Mailbox.route", "Mailbox.addr_spec"]
    statement := "For every element list: a name-addr answers its last element's local_part, domain, route, addr_spec (IndexError when empty); an angle-addr the first 'addr-spec' element's local part and domain (None without), the first 'obs-route' element's domains as route (None without), and as addr_spec that element's when its local part is truthy, else quote_string(local_part) + addr_spec, '<>' without one; a mailbox its first element's (route only of a name-addr); an invalid mailbox None for all; an obs-route's domains the domain of each 'domain' element; runs: 'Foo Bar <@r1,@r2:a.b@[1.2.3.4]>' -> ('a.b', '[1.2.3.4]', ['r1','r2'], 'a.b@[1.2.3.4]'), 'a@b' -> ('a', 'b', None, 'a@b'), '<\"\"@x>' -> local part '' and addr_spec '\"\"@x', get_angle_addr('<>') -> (None, None, None, '<>')."
    source := ":418-431, :440-466, :474-475, :488-502, :515", status := .proven
    prop := ``PyLean.TextLibs.Email.MailboxPartsSpec, thm := some ``PyLean.TextLibs.Email.mailboxPartsSpec_proven
    notes := "EmailAccess.lean Tok.localPart/domain/route/addrSpec, domainsOf, EmailAccessAddr.lean (list lemmas lpLast_eq ... asAngle_eq). Wrong functions: AngleAddr.addr_spec without the empty-local-part quoting gives '@x' for '<\"\"@x>'; Mailbox.route answering a bare addr-spec's (AttributeError) or NameAddr using self[0]. Smoke-tested on 3.15.2; emailacc difftest." }
,
  { id := "textlibs-email-addr-spec-parts", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["AddrSpec.local_part", "AddrSpec.domain", "AddrSpec.addr_spec", "Domain.domain",
      "DomainLiteral.domain", "DomainLiteral.ip"]
    statement := "For every element list: an addr-spec's local part is its first element's (IndexError when empty), its domain None with fewer than three elements else the last's; its value self[0].value.rstrip() + self[1].value + self[2].value.lstrip() with three or more (any fuel); addr_spec raises TypeError for a None local part, else quotes the local part iff it holds a DOT_ATOM_ENDS character and adds '@' + domain unless None; Domain/DomainLiteral.domain is TokenList.value without whitespace (so never holds any); ip the value of the first 'ptext' element; runs through get_addr_spec ('\"a b\"@x', '\"a.b\"@x', 'a', 'a (c) @ (d) b'), get_domain(' a . b (c)') and get_domain_literal('[ 1.2.3.4 ]')."
    source := ":522-523, :546-570, :669-676", status := .proven
    prop := ``PyLean.TextLibs.Email.AddrSpecPartsSpec, thm := some ``PyLean.TextLibs.Email.addrSpecPartsSpec_proven
    notes := "EmailAccess.lean addrSpecAS/Tok.domain/domainIp, EmailBase.lean valueF (AddrSpec branch), EmailAccessAddr.lean. Wrong functions: always quoting gives '\"a.b\"@x' for '\"a.b\"@x' (CPython 'a.b@x'); not stripping around '@' gives 'a @ b' for 'a (c) @ (d) b'. The quoting rule's gaps are refuted in textlibs-email-addr-spec-round-trip. Smoke-tested on 3.15.2; emailacc difftest." }
,
  { id := "textlibs-email-addr-spec-round-trip", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["AddrSpec.addr_spec", "AddrSpec.local_part", "AddrSpec.domain", "LocalPart.local_part", "Domain.domain"]
    statement := "For every value whose addr-spec get_addr_spec parses without defects (no encoded word decoded), get_addr_spec(addr_spec) parses all of it without defects to the same local part and domain."
    source := "Doc/library/email.headerregistry.rst Address.addr_spec ('correctly quoted for use as a bare address specification'); RFC 5322 3.4.1 (local-part = dot-atom / quoted-string)", status := .refuted
    prop := ``PyLean.TextLibs.Email.AddrSpecRoundTrip, thm := some ``PyLean.TextLibs.Email.addrSpecRoundTrip_refuted
    bug := some "textlibs-email-addr-spec-unquoted-local-part"
    notes := "EmailAccessAddr.lean. '\"\"@x' gives '@x', which get_addr_spec rejects (addrSpec_empty_lp); '\".\"@x' gives '.@x' and '\"a..b\"@x' 'a..b@x', which parse with defects (addrSpec_dot_lp, addrSpec_dots_lp): :564 quotes only on DOT_ATOM_ENDS characters, not for an empty local part or one whose dots do not separate atoms. Duplicate of python/cpython#82413 (open, empty local part) and #158706 (closed not planned, leading dots in headerregistry.Address)." }
,
  { id := "textlibs-email-local-part", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["LocalPart.local_part"]
    statement := "For every local part whose first element is a token list: its top-level CFWS elements never matter; the loop raises nothing whatever the elements (last[-1] is read only after a non-empty token list), so local_part raises only what .value of a kept element raises; when, apart from CFWS, the elements are token-list words separated by 'dot' terminals, each word loses one leading CFWS element (TokenList(tok[1:])) then one trailing CFWS element (res[-1] = TokenList(last[:-1])) and the result is the value of the words and dots in order; for every loop state, an element that is neither CFWS nor a dot is kept, losing its leading CFWS element only when the previous kept element is a dot (:652), and becomes last; when, apart from CFWS, no element is a dot, only the first element loses a leading CFWS element and the last token list one trailing CFWS element; empty raises IndexError, a terminal first element TypeError; runs: ' a (c) . (d) b (e) ' -> 'a.b', 'a..b' -> 'a..b', 'a.(c)b' and '\"a\" . b' -> 'a.b', '\"a b\"' -> 'a b', 'x y' -> 'x y', 'a\\\\b.c' -> 'a\\\\b.c', '\"a\\\"b\"' -> 'a\"b', '\\\\ y' -> '\\\\ y', '\\\\ y z' -> '\\\\ y z', '\\\\(c)y' -> '\\\\ y', '\\\\a (c)' -> '\\\\a'."
    source := ":640-660 (comment :642 'Strip whitespace from front, back, and around dots'); RFC 5322 3.4.1", status := .proven
    prop := ``PyLean.TextLibs.Email.LocalPartSpec, thm := some ``PyLean.TextLibs.Email.localPartSpec_proven
    notes := "EmailAccess.lean lpLoop/localPartLP, EmailAccessGen.lean (lpLoop_filter; lpLoop_total by induction with the invariant last_is_tl -> last is a list; lpLoop_dotted by induction over the dot-separated words). Wrong functions: dropping 'last_is_tl and' (:648) raises AttributeError at the second dot of 'a..b' and fails the totality conjunct; not stripping a word's leading CFWS after a dot, or its trailing CFWS before one, fails the dotted conjunct; stripping the CFWS between words without a dot gives 'xy' for 'x y'; dropping `last.token_type == 'dot' and` (:652) strips a word's leading CFWS after any element and fails the step and dotless conjuncts and the '\\\\ y' run (it gives '\\\\y'); lpLoop_nondot, lpLoop_plain and localPartLP_plain in EmailAccessGen.lean. Scope: the words of the dotted conjunct are token lists (a misplaced backslash terminal is covered by totality and the runs). Smoke-tested on 3.15.2; emailacc difftest at every LocalPart." }
,
  { id := "textlibs-email-section-number", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["Parameter.section_number"]
    statement := "For every parameter: 0 when not sectioned whatever its elements; when sectioned, IndexError with fewer than two elements, the second element's number attribute when set (equal to the sectionNumber params reads), None for a Section without one; get_parameter('a*2=x') -> 2, 'a=x' and 'a*0*=x' -> 0."
    source := ":694-697", status := .proven
    prop := ``PyLean.TextLibs.Email.SectionNumberSpec, thm := some ``PyLean.TextLibs.Email.sectionNumberSpec_proven
    notes := "EmailAccess.lean sectionNumberE (instance attribute or class default for both reads; AttributeError for a second element of another class), EmailAccessAddr.lean. Wrong functions: reading self[0] gives the attribute's (no number), ignoring sectioned indexes unsectioned parameters. Smoke-tested on 3.15.2; emailacc difftest at every Parameter." }
,
  { id := "textlibs-email-msgid-fold", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["MsgID.fold"]
    statement := "For every MsgID, MessageID or InvalidMessageID and line separator, fold is str() + linesep, never folded; message_ids are the 'msg-id' elements; runs: parse_message_id('<a@b> (' + 'x '*50 + ')') folds to its 108-character str() and '\\n' (TokenList.fold breaks it), parse_message_ids('<a@b> junk <c@d>').message_ids is ['<a@b> ']."
    source := ":878-880 ('message-id tokens may not be folded'), :894-895", status := .proven
    prop := ``PyLean.TextLibs.Email.MsgIdSpec, thm := some ``PyLean.TextLibs.Email.msgIdSpec_proven
    notes := "EmailAccess.lean msgIdFold/messageIdsOf, EmailAccessAddr.lean. Wrong function: inheriting TokenList.fold gives two lines on 3.15.2 for the run. Smoke-tested on 3.15.2; emailacc difftest folds every MsgID." }
,
  { id := "textlibs-email-obs-local-part", pyFile := "Lib/email/_header_value_parser.py"
    pyFns := ["get_obs_local_part"]
    statement := "For every _ew.decode and value, what get_obs_local_part returns is a non-empty ObsLocalPart of type 'obs-local-part' without defects and 'invalid-obs-local-part' with some; when the loop takes nothing it raises \"expected obs-local-part but found '<rest>'\"; for every value its defects are the loop's, then \"Invalid leading '.' in local part\" exactly when the first element is a dot or CFWS followed by a dot, then \"Invalid trailing '.' in local part\" exactly when the last element is a dot or CFWS preceded by a dot (the loop never adds either); runs pin the loop defects and the edges: 'a.b' none, 'a..b' and 'a. .b' repeated '.', '.a' and ' .a' leading '.', 'a.' trailing '.', 'a b' missing '.', '\\\\a' misplaced backslash then missing '.', 'a. ', 'a.(c)' and 'a .' trailing '.', '(c).a' leading '.'; for every _ew.decode and value \"invalid repeated '.'\" occurs once per dot whose previous non-CFWS element is a dot (a word or a misplaced backslash clears it, CFWS does not) and never otherwise; runs 'a.b.c', 'a. b. c', 'a.b.c.d' none, 'a.b..c', 'a..b.c', 'a.(c).b' one, '\\\\.a.b' and 'a.\\\\.b' only the backslash defect; for every _ew.decode and value \"missing '.' between words\" occurs once per word or CFWS element whose previous element exists and is not a dot (after a word, CFWS or a misplaced backslash) and never otherwise; runs 'a.b c', 'a (c) b', '\\\"a\\\"b' one, 'a b c' and 'a.b c.d e' two, '\\\\(c)' and 'a.\\\\b' the backslash defect then one, 'a.b.c', 'a.(c)b', '(c)a', 'a (c).b' none, 'a.(c)' only the trailing '.'. For every _ew.decode, fuel and value: a result (o, r) is a run of the loop whose elements are exactly o's, in order, each a '.', a misplaced backslash, what get_word consumed, or (after get_word's HeaderParseError at a CFWS_LEADER) what get_cfws consumed from the value the previous one left, and r is the value the last left, empty or starting with a PHRASE_ENDS character other than backslash (the loop stops at the first such character no sub-getter consumed and returns that suffix); conversely every non-empty such run is the result; a value that is empty or starts with such a character raises \"expected obs-local-part but found '<value>'\"; a run ending in a sub-getter exception the loop does not catch (get_word raising other than HeaderParseError or at a non-CFWS_LEADER, or get_cfws raising) raises it; and every exception is one of those two. Runs on 3.15.2: 'a@b' gives [atom a] and '@b', 'a.b<c>' '<c>', 'a, b' ', b', 'a ,b' [atom 'a '] ',b', '\"a@b\"@c' [quoted-string] '@c', '(a,b)c@d' [atom '(a,b)c'] '@d', '\\\\@x' '@x', 'a.b;c', 'a:b', 'a]b', 'a)b', 'a b@c', 'a.(x)@y', 'a.@b', '\\\\' with remainder '', '@' and '' raise the empty message; with an _ew.decode raising RuntimeError, '=?a?q?b?=' and 'a.=?a?q?b?=' raise it and 'a@=?a?q?b?=' gives [atom a] and '@=?a?q?b?='. For every _ew.decode and value, the whole defect list of a result is fixed by its elements, in order: per element, a dot adds \"invalid repeated '.'\" when last_non_ws_was_dot, a misplaced backslash always adds the misplaced-backslash defect, a word or CFWS adds \"missing '.' between words\" when a previous element exists and is not a dot; then the leading and the trailing edge defect; so the misplaced-backslash defect occurs exactly once per misplaced backslash. Runs on 3.15.2 (B a backslash): 'BBa' gives B, B, missing '.'; 'BB' B, B; 'B B' B, missing '.', B; 'BaBbB' B, missing, B, missing, B; '.BB.' B, B, leading, trailing; '..B..' repeated, B, repeated, leading, trailing; '(c)B.(d).B' B, repeated, B."
    source := ":1529-1579 (docstring obs-local-part = word *(\".\" word))", status := .proven
    prop := ``PyLean.TextLibs.Email.ObsLocalPartFull, thm := some ``PyLean.TextLibs.Email.obsLocalPartFull_proven
    notes := "EmailLex.lean obsLocalLoop/getObsLocalPart (difftested in the email area), EmailAccessAddr.lean (obsLoop_shape by induction on the loop), EmailAccessGen.lean (obsLoop_defects: the loop adds only its three defects; olpFinish_eq; obsLoop_rd by induction on the loop, with getWord_ty/getCfws_ty for the element types). Wrong functions: dropping the CFWS alternative of the trailing check (:1572-1574) fails ObsLocalEdgeSpec on 'a. ' (3.15.2 flags it); resetting last_non_ws_was_dot on CFWS fails 'a. .b' and ObsLocalRepeatSpec; dropping its reset after get_word (:1556) flags 'a.b.c' and fails ObsLocalRepeatSpec; dropping the reset after a misplaced backslash (:1549) fails it on 'a.\\\\.b'; checking \"missing '.'\" only when len(obs_local_part) == 1 fails ObsLocalMissingSpec on 'a.b c' (obsLoop_md by induction on the loop), flagging after a dot fails 'a.b.c', not flagging after a misplaced backslash fails 'a.\\\\b', skipping the check before CFWS fails '\\\\(c)'; testing only obs_local_part[0] for a leading dot fails ' .a'; setting the type without defects fails the general statement. EmailObsStop.lean (ObsLocalStopSpec: olpLoop_ok/olpLoop_run/olpLoop_fail/olpLoop_err by induction on the loop and its runs). Wrong functions for the stop: `while value:` (dropping the PHRASE_ENDS test of :1534) raises from get_word on '@b' for 'a@b', which no OlpFail allows and the run refutes; returning '' as the remainder fails the run statement and 'a@b'; stopping at a backslash fails '\\\\@x'; raising at a CFWS_LEADER instead of calling get_cfws fails the converse. EmailObsStop.lean ObsLocalDefectsSpec (obsLoop_ds by induction on the loop: o.ds = olpDs false false o.kids ++ edge defects; olpDs_count_bs: the misplaced-backslash count equals the misplaced-special elements). Wrong functions: flagging only the first misplaced backslash gives 'BBa' one such defect (3.15.2 two), failing the sequence, the count and the run; moving the defect before the missing-'.' check or after the edges fails the order. Smoke-tested on 3.15.2." }
] ++ mendEntries ++ binasciiTextEntries ++ tbEntries ++ fcEntries ++ wvEntries ++ lcEntries ++ cmEntries ++ zaEntries ++ zfEntries ++ zmEntries ++ gzEntries ++ zpEntries ++ taEntries ++ tafEntries ++ mbEntries ++ shEntries ++ plEntries ++ plObjEntries ++ optEntries ++ lgEntries ++ lhEntries ++ lfEntries ++ etEntries ++ tfEntries ++ wsEntries ++ rtEntries ++ rtEntries2 ++ rtEntries3 ++ rtEntries4 ++ rtEntries5 ++ domEntries ++ domMendEntries ++ csvObjEntries ++ csvDiaEntries ++ plistReaderEntries ++ ntpathEntries ++ posixpathEntries ++ plistBinaryEntries ++ difflibHtmlEntries ++ difflibEntries ++ urllibFinishEntries ++ fnmatchEntries ++ globEntries ++ shlexObjEntries ++ textwrapEntries ++ stringModEntries ++ reModEntries ++ sreEntries ++ elementPathEntries ++ binasciiExactEntries ++ structDeallocEntries ++ reParserEntries ++ reCompilerEntries ++ reAnyEntries ++ laterEntries ++ wmEntries ++ scEntries ++ gwEntries ++ startEntries ++ mfEntries ++ tnEntries ++ bwEntries ++ mpEntries ++ muEntries ++ mqEntries ++ mpWorkEntries ++ mpMgrEntries ++ cpEntries ++ cnEntries ++ csEntries ++ mpSockEntries ++ syEntries ++ cxEntries ++ prEntries ++ duEntries ++ haEntries ++ smEntries ++ ctEntries ++ aioTransEntries ++ aioEventsEntries ++ aioStreamsEntries ++ rsEntries ++ rdEntries ++ pfEntries ++ snEntries ++ fkEntries ++ lastEntries ++ chsTableEntries ++ chsPlainEntries ++ chsCoderEntries ++ uucEntries ++ encNormEntries ++ esfEntries ++ ctpEntries ++ posEntries ++ tmtEntries ++ sbiEntries ++ copEntries ++ hstEntries ++ hslEntries ++ lclEntries

end PyLean.TextLibs

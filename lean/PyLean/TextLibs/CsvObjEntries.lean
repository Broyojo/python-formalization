import PyLean.Registry
import PyLean.TextLibs.CsvObjWrong
import PyLean.TextLibs.CsvObjLaws
import PyLean.TextLibs.CsvGuessWrong

/-! Registry entries of Lib/csv.py: the bodies over any objects (CsvObj*.lean) and the two guessers of `Sniffer` (CsvGuess*.lean). -/

namespace PyLean.TextLibs

open PyLean.Registry
open PyLean.TextLibs.Csv PyLean.TextLibs.Csv.Obj

namespace Csv

def DialectInitBody : Prop := DialectInitIs Obj.dialectInit
theorem dialectInitBody_proven : DialectInitBody := dialectInit_is
def ReaderInitBody : Prop := ReaderInitIs Obj.readerInit
theorem readerInitBody_proven : ReaderInitBody := readerInit_is
def FieldnamesBody : Prop := FieldnamesIs Obj.readerFieldnames
theorem fieldnamesBody_proven : FieldnamesBody := readerFieldnames_is
def ReaderNextBody : Prop := ReaderNextIs Obj.readerNext
theorem readerNextBody_proven : ReaderNextBody := readerNext_is
def WriterInitBody : Prop := WriterInitIs Obj.writerInit
theorem writerInitBody_proven : WriterInitBody := writerInit_is
def WriteheaderBody : Prop := WriteheaderIs Obj.writeheader
theorem writeheaderBody_proven : WriteheaderBody := writeheader_is
def DictToListBody : Prop := DictToListIs Obj.dictToList ∧ GenStepIs Obj.genStep
theorem dictToListBody_proven : DictToListBody := ⟨dictToList_is, genStep_is⟩
def WriterowBody : Prop := WriterowIs Obj.writerow
theorem writerowBody_proven : WriterowBody := writerow_is
def WriterowsBody : Prop := WriterowsIs Obj.writerows
theorem writerowsBody_proven : WriterowsBody := writerows_is
def SniffBody : Prop := SnifferIs Obj.sniffer
theorem sniffBody_proven : SniffBody := sniffer_is
def GuessQuoteBody : Prop := GuessQuoteIs guessQuoteAndDelimiter
theorem guessQuoteBody_proven : GuessQuoteBody := guessQuote_is
def GuessDelimiterBody : Prop := GuessDelimIs guessDelim
theorem guessDelimiterBody_proven : GuessDelimiterBody := guessDelim_is

/-- What the dict of a row is, and what `dict()` of pairs is. -/
def DictReaderRows : Prop := Real.DictReaderLaw ∧ ∀ (K : Type) (O : Real.KOps K), O.Equiv → Real.AssignIs O
theorem dictReaderRows_proven : DictReaderRows := ⟨Real.dictReaderLaw_proven, fun _ _ h => Real.assign_is h⟩

def DictWriterRows : Prop := Real.DictWriterowLaw ∧ Real.DictWriterowsLaw ∧ Real.DictWriteheaderLaw
theorem dictWriterRows_proven : DictWriterRows :=
  ⟨Real.dictWriterowLaw_proven, Real.dictWriterowsLaw_proven, Real.dictWriteheaderLaw_proven⟩

end Csv

def csvObjScope : String := "CsvObj.lean, CsvObjSpec.lean, CsvObjWrong.lean. Every object, self included, is a value of any type, and every operation on one (attribute read and store, call, iter, next, comparison, truth, len, slice, item store, repr) is any function of the state: it can raise any exception, change anything, and answer differently the next time. The statement leaves one function (the _unique theorem). Difftest csv.obj runs the function on scripted objects that log and raise."

def csvRowScope : String := "CsvObjWorld.lean, CsvObjLaws.lean. Names, cells and keys are of any type, with a hash, repr and str that can raise. Limits: fieldnames is a list or None, an __eq__ of a key does not raise and is an equivalence where equal keys are spoken of, self is an exact DictReader or DictWriter; the -any entries have none of these. Difftest csv.dicts runs several calls on one object."

def csvObjEntries : List Entry := [
  { id := "textlibs-csv-dialect-init-any", pyFile := "Lib/csv.py", pyFns := ["Dialect.__init__"]
    statement := "Dialect.__init__(self): when self.__class__ != Dialect is true, self._valid = True is stored first, and stays when the rest raises; for Dialect itself nothing is stored. Then self._validate() is called, the override of a subclass included; its exception is the outcome and its result is dropped."
    source := "Lib/csv.py:104-107", status := .proven
    prop := ``Csv.DialectInitBody, thm := some ``Csv.dialectInitBody_proven
    notes := csvObjScope ++ " Wrong functions refuted: _valid never stored, stored for Dialect too, stored after _validate." },
  { id := "textlibs-csv-dictreader-init-any", pyFile := "Lib/csv.py", pyFns := ["DictReader.__init__"]
    statement := "DictReader.__init__: fieldnames None stays without a call of iter; fieldnames with iter(fieldnames) is fieldnames becomes list(fieldnames); any other is kept, the same object. Then _fieldnames, restkey and restval are stored, reader(f, dialect, *args, **kwds) is called, and reader, dialect and line_num = 0 are stored. The first exception is the outcome and earlier stores stay. Left out, fieldnames, restkey and restval are None and dialect is 'excel'."
    source := "Lib/csv.py:143-152; docs: DictReader", status := .proven
    prop := ``Csv.ReaderInitBody, thm := some ``Csv.readerInitBody_proven
    notes := csvObjScope ++ " Wrong functions refuted: fieldnames dropped, an iterator kept, *args not handed on, restval '' by default." },
  { id := "textlibs-csv-dictreader-fieldnames-any", pyFile := "Lib/csv.py", pyFns := ["DictReader.fieldnames"]
    statement := "DictReader.fieldnames: with _fieldnames not None nothing is read. Otherwise next(self.reader) is stored in it; StopIteration is swallowed and leaves it None; any other exception is the outcome with line_num not updated. Then line_num = reader.line_num, and _fieldnames, that object, is returned."
    source := "Lib/csv.py:157-165; docs: DictReader", status := .proven
    prop := ``Csv.FieldnamesBody, thm := some ``Csv.fieldnamesBody_proven
    notes := csvObjScope ++ " Wrong functions refuted: StopIteration not caught, line_num updated only after a read, every exception swallowed." },
  { id := "textlibs-csv-dictreader-next-any", pyFile := "Lib/csv.py", pyFns := ["DictReader.__next__"]
    statement := "DictReader.__next__: with line_num == 0 self.fieldnames is read first. Then next(self.reader), whose exception, StopIteration included, is the outcome; line_num is stored once, before blank rows are skipped; while row == [] another row is read. The dict is dict(zip(self.fieldnames, row)); a longer row stores row[len(fieldnames):] under self.restkey, a shorter one self.restval, read each time, under each name of self.fieldnames[len(row):], in order. Each step's exception is the outcome."
    source := "Lib/csv.py:171-191; docs: DictReader", status := .proven
    prop := ``Csv.ReaderNextBody, thm := some ``Csv.readerNextBody_proven
    notes := csvObjScope ++ " The two loops have fuel; textlibs-csv-dictreader-rows shows that enough exists for a finite reader. Wrong functions refuted: names not read first, blank rows kept, line_num stored after them, no restkey or restval." },
  { id := "textlibs-csv-dictreader-rows", pyFile := "Lib/csv.py", pyFns := ["DictReader.fieldnames", "DictReader.__next__"]
    statement := "next() of a DictReader over any rows and exceptions of the reader: without names the first row is the names, a blank one too; the next row that is not blank gives a dict of the pairs name and cell, then the cells left over as a list under restkey, or restval for each name left over. In that dict an equal name or restkey keeps its first place and first object and has the last value; the first unhashable one raises. No names at all is TypeError(\"'NoneType' object is not iterable\"). Names, line_num and the rows left are given on every path."
    source := "docs: DictReader; Lib/csv.py:157-191", status := .proven
    prop := ``Csv.DictReaderRows, thm := some ``Csv.dictReaderRows_proven
    notes := csvRowScope },
  { id := "textlibs-csv-dictwriter-init-any", pyFile := "Lib/csv.py", pyFns := ["DictWriter.__init__"]
    statement := "DictWriter.__init__: fieldnames as in DictReader; fieldnames and restval are stored; extrasaction.lower() is called, and a result that is neither 'raise' nor 'ignore' is ValueError(\"extrasaction (%s) must be 'raise' or 'ignore'\") with that result, no writer made; otherwise it is stored, then writer(f, dialect, *args, **kwds) is called and stored. The first exception is the outcome and earlier stores stay. Left out, restval is '', extrasaction 'raise' and dialect 'excel'."
    source := "Lib/csv.py:197-208; docs: DictWriter", status := .proven
    prop := ``Csv.WriterInitBody, thm := some ``Csv.writerInitBody_proven
    notes := csvObjScope ++ " Wrong functions refuted: no lower(), any action accepted, the action tested before anything is stored." },
  { id := "textlibs-csv-dictwriter-writeheader-any", pyFile := "Lib/csv.py", pyFns := ["DictWriter.writeheader"]
    statement := "DictWriter.writeheader is self.writerow(dict(zip(self.fieldnames, self.fieldnames))): fieldnames is read twice, self.writerow, the override of a subclass included, is looked up after the dict is made, and its result is returned. The first exception is the outcome."
    source := "Lib/csv.py:210-212; docs: writeheader", status := .proven
    prop := ``Csv.WriteheaderBody, thm := some ``Csv.writeheaderBody_proven
    notes := csvObjScope ++ " Wrong functions refuted: the writer called directly, fieldnames read once, the result dropped." },
  { id := "textlibs-csv-dictwriter-dict-to-list-any", pyFile := "Lib/csv.py", pyFns := ["DictWriter._dict_to_list"]
    statement := "DictWriter._dict_to_list: only when self.extrasaction == 'raise', rowdict.keys() - self.fieldnames is computed, and if it is true the outcome is ValueError('dict contains fields not in fieldnames: ' + ', '.join(...)) of the repr() of each item in its order. Otherwise iter(self.fieldnames) runs and a generator is returned with no value of rowdict read. Each next() of it takes one name and calls rowdict.get(name, self.restval), both read then; a StopIteration of these is a RuntimeError. Each exception is the outcome."
    source := "Lib/csv.py:214-220; docs: DictWriter", status := .proven
    prop := ``Csv.DictToListBody, thm := some ``Csv.dictToListBody_proven
    notes := csvObjScope ++ " Wrong functions refuted: keys never tested, tested for 'ignore' too, a message without the fields; for the generator: no restval, StopIteration of get as the end, restval read before get." },
  { id := "textlibs-csv-dictwriter-writerow-any", pyFile := "Lib/csv.py", pyFns := ["DictWriter.writerow"]
    statement := "DictWriter.writerow(rowdict) is self.writer.writerow(self._dict_to_list(rowdict)): the method of the writer is looked up first; an exception of _dict_to_list is the outcome and the writer is not called; otherwise the outcome is that of the writer, which gets the generator unread."
    source := "Lib/csv.py:222-223; docs: writerow", status := .proven
    prop := ``Csv.WriterowBody, thm := some ``Csv.writerowBody_proven
    notes := csvObjScope ++ " Wrong functions refuted: the dict written as it is, a failing dict skipped, the result dropped." },
  { id := "textlibs-csv-dictwriter-writerows-any", pyFile := "Lib/csv.py", pyFns := ["DictWriter.writerows"]
    statement := "DictWriter.writerows(rowdicts) is self.writer.writerows(map(self._dict_to_list, rowdicts)): an exception of map, for rowdicts that is not iterable, is the outcome and the writer is not called; no dict is looked at before the writer asks for its row; the outcome is that of the writer."
    source := "Lib/csv.py:225-226; docs: writerows", status := .proven
    prop := ``Csv.WriterowsBody, thm := some ``Csv.writerowsBody_proven
    notes := csvObjScope ++ " Wrong functions refuted: a list of all rows made first, the dicts written as they are, nothing written." },
  { id := "textlibs-csv-dictwriter-rows", pyFile := "Lib/csv.py", pyFns := ["DictWriter.writeheader", "DictWriter._dict_to_list", "DictWriter.writerow", "DictWriter.writerows"]
    statement := "What a DictWriter writes. writerow: with 'raise' an unhashable name raises, then keys equal to no name are the ValueError that lists their repr()s; otherwise one row, for each name in order the value of an equal key or restval, unless a lookup or a str() raises, and then nothing. writerows: the rows of the dicts up to the first exception, those before it written and later dicts not asked for. writeheader: an unhashable name raises; else one row with, for each name, the last name equal to it. The statement is limited to a writer that never refuses a row, fieldnames that are a list or None, and keys whose __eq__ never raises."
    source := "docs: DictWriter; Lib/csv.py:210-226; Modules/_csv.c:1326-1477", status := .proven
    prop := ``Csv.DictWriterRows, thm := some ``Csv.dictWriterRows_proven
    notes := csvRowScope ++ " A StopIteration of _dict_to_list or of the dicts ends writerows quietly, as in CPython." },
  { id := "textlibs-csv-sniff-any", pyFile := "Lib/csv.py", pyFns := ["Sniffer.sniff"]
    statement := "Sniffer.sniff: sample.replace('\\r\\n', '\\n').replace('\\r', '\\n') is called on the object given; self._guess_quote_and_delimiter(sample, delimiters) decides when its delimiter is true; only for a false one self._guess_delimiter, with the same arguments, gives the delimiter and skipinitialspace; if that is false too, Error('Could not determine delimiter'). The result is a new subclass of Dialect, not an instance, with _name 'sniffed', lineterminator '\\r\\n', quoting QUOTE_MINIMAL, the doublequote and delimiter found, quotechar or '\"', and skipinitialspace. Each step's exception is the outcome; delimiters left out is None."
    source := "Lib/csv.py:241-273; docs: Sniffer.sniff", status := .proven
    prop := ``Csv.SniffBody, thm := some ``Csv.sniffBody_proven
    notes := csvObjScope ++ " Both guessers are self. methods, so any override is covered; their own results are textlibs-csv-guess-quote and textlibs-csv-guess-delimiter. Wrong functions refuted: always the error, _guess_delimiter only, no normalisation, delimiters not handed on." },
  { id := "textlibs-csv-guess-quote", pyFile := "Lib/csv.py", pyFns := ["Sniffer._guess_quote_and_delimiter"]
    statement := "_guess_quote_and_delimiter: the four patterns are tried in order and the first that finds anything decides; when none does, ('', False, None, 0). The quotechar is the most frequent quote of its matches and the delimiter the most frequent one allowed by delimiters, each the first seen among several. skipinitialspace is whether the delimiter was found as often as a space was, over all matches. Without an allowed delimiter the result is (quote, False, '', 0). doublequote is whether a whole field, a match of the last pattern, holds two quotes in a row."
    source := "Lib/csv.py:276-358", status := .proven
    prop := ``Csv.GuessQuoteBody, thm := some ``Csv.guessQuoteBody_proven
    notes := "CsvGuess.lean, CsvGuessLaws.lean, CsvGuessWrong.lean. Regular expressions stay a specification: what findall and finditer give for a pattern is a parameter, any function that may raise; the patterns themselves are spelled out in quotePatterns and fieldPattern. The difftest csv.guess plugs in the model of re. Limits: the sample is a str, delimiters a str or None, a delim group holds one character and group 1 takes part in each match, as these patterns make sure. guessQuote_unique: no other function satisfies it. Wrong functions refuted: nothing found, doublequote never seen, skipinitialspace False, the first match decides, delimiters ignored." },
  { id := "textlibs-csv-guess-delimiter", pyFile := "Lib/csv.py", pyFns := ["Sniffer._guess_delimiter"]
    statement := "_guess_delimiter: over the lines that are not empty, in chunks of 10. An ASCII character allowed by delimiters is a candidate for the first n lines at a level C when for some f > 0 it is found exactly f times on m of them, with 2m > n and (2m - n)/n >= C. The first chunk count, and for it the first level from 1.0 down to 0.91, with a candidate decides: the first item of self.preferred that is a candidate, else the candidate with the largest ((f, 2m - n), character). skipinitialspace is whether on the first line it is found as often as it is with a space after it. No candidate at all: ('', 0)."
    source := "docstring; Lib/csv.py:361-463", status := .proven
    prop := ``Csv.GuessDelimiterBody, thm := some ``Csv.guessDelimiterBody_proven
    notes := "CsvGuess.lean, CsvGuessDelim.lean, CsvGuessWrong.lean. The mirror keeps the tables, the modes and the loops of the source; the statement has none of them. The levels are the ten doubles that repeated subtraction of 0.01 gives, and the quotient is rounded to a double (divGe). Limits: the sample is a str, delimiters a str or None, self.preferred a list of str. guessDelim_unique: no other function satisfies it. Difftest csv.guess, with several self.preferred. Wrong functions refuted: never a delimiter, preferred ignored, the last preferred one, delimiters ignored, only the first line." }
]

end PyLean.TextLibs

import PyLean.Registry
import PyLean.CoreLibs.GettextMod.PluralRows
import PyLean.CoreLibs.GettextMod.Refute
import PyLean.CoreLibs.GettextMod.Rows
import PyLean.CoreLibs.GettextMod.MoRows
import PyLean.CoreLibs.GettextMod.LocaleRows

/-! Registry for Lib/gettext.py, CPython 3.15.2. -/

namespace PyLean.CoreLibs.GettextMod

open PyLean.Registry

private def objects : String :=
  "Every operation on an object is any function of the state: it may change everything and raise; the first exception that is not caught ends the call. Exact, and no other function has this outcome. Scope limits: the classes and module globals are not replaced in between by names (`_as_int2` is the function of the module); exception classes by `isinstance`; RecursionError and MemoryError. difftest/corelibs_gettext_diff.py runs scripted objects, which log every operation and may raise."
private def plural : String :=
  "`\\w` is any class of characters that is letters, digits and the underscore for ASCII. difftest/corelibs_gettext_diff.py: random texts, and random C expressions with their values."

def entries : List Entry := [
  { id := "gettext-tokenize", pyFile := "Lib/gettext.py"
    pyFns := ["_tokenize"]
    statement := "For every text: spaces and tabs are skipped; a whole word of ASCII digits is a number, the whole word `n` is the variable; ( ) - * / % + ? : > >= < <= ! != == && || are symbols, the longer one if there is a choice; the end gives ''. All else is ValueError 'invalid token in plural form: ' with the whole word, or with the one character, raised when that token is asked for, after the ones before it were given. Exact, and no other function has these tokens. Four wrong functions are refuted (a newline as a space; the end instead of the error; no word boundary after a number; `>` and `=` apart)."
    source := "Lib/gettext.py:71-96", status := .proven
    prop := ``TokenizeRow, thm := some ``tokenizeRow_proven, notes := "The tokens are a list whose last element is '' or the invalid one. The first call makes the pattern and keeps it, which cannot be seen. " ++ plural },
  { id := "gettext-error", pyFile := "Lib/gettext.py"
    pyFns := ["_error"]
    statement := "ValueError 'unexpected end of plural form' for '', else ValueError 'unexpected token in plural form: ' with the token. Exact. Three wrong functions are refuted (each text for all tokens; the text for an invalid token)."
    source := "Lib/gettext.py:99-103", status := .proven
    prop := ``ErrorRow, thm := some ``errorRow_proven, notes := plural },
  { id := "gettext-parse-plural", pyFile := "Lib/gettext.py"
    pyFns := ["_parse"]
    statement := "For every priority that is passed (-1, 0, 2 to 7) and all tokens that _tokenize can give: if they begin with an expression of the C grammar of that level, taken as far as it goes (`? :` to the right; || && equality comparison + - * / % to the left, in this order; `!` and brackets), the result is its Python text, the token after it and the rest. Else they get stuck at one token, and the exception is the one for it: an invalid token, 'unexpected token' or 'unexpected end' where an operand or the `:` is wanted, 'unbalanced parenthesis' where a `)` is. No tokens have two of these outcomes. RecursionError only if there are not more calls allowed than tokens. By the grammar of Python the text is the same expression, with the same grouping: a comparison beside a comparison, `not` and a condition after `?` get brackets. Exact. Five wrong functions are refuted (chained comparisons; operators to the right; `not` or the condition without brackets; a bracket not checked)."
    source := "Lib/gettext.py:106-169", status := .proven
    prop := ``ParseRow, thm := some ``parseRow_proven, notes := "`Gram` is the grammar of C on tokens, `Stuck` the places where it fails, `Reads` the grammar of Python on texts. The number of nested calls that is allowed is a parameter. Scope limit: no number has more digits than sys.get_int_max_str_digits(), 4300 if it is not changed; above that int() raises ValueError, and _parse says 'unexpected token'. " ++ plural },
  { id := "gettext-c2py", pyFile := "Lib/gettext.py"
    pyFns := ["c2py"]
    statement := "ValueError 'plural form expression is too long' above 1000 characters. Else, for the tokens of the text: the exception of _parse; for a token after the expression 'unexpected token'; 'plural form expression is too complex' if more than 20 brackets are open somewhere in the Python text, or for a RecursionError of _parse or exec; another exception of exec passes. Else a function: its argument, if it is not an int, goes through _as_int; then the expression is evaluated by the rules of Python, from left to right, `or`, `and` and the condition evaluating only what they need; then int() of the value. Exact, both. Four wrong versions of c2py (a RecursionError that passes; the rest of the text ignored; any depth; any length) and three of the function (_as_int left out, or its first half; no int()) are refuted."
    source := "Lib/gettext.py:199-232", status := .proven
    prop := ``C2pyRow, thm := some ``c2pyRow_proven, notes := "`exec` is a parameter that gives an exception for a text or none. How often `__bool__` of an object runs is not said: CPython does not ask again for a truth that it knows. Scope limit: `__bool__` gives a bool, does not raise and has no effect. Scope limit: no number has more digits than sys.get_int_max_str_digits(), 4300 if it is not changed; above that int() raises ValueError, and _parse says 'unexpected token'. " ++ plural },
  { id := "gettext-cvalue-law", pyFile := "Lib/gettext.py"
    pyFns := ["c2py"]
    statement := "For every plural expression in which || and && give a number only between truth values, and every n for which no step leaves the unsigned 64-bit numbers: the function that c2py makes gives the value that C gives, and ZeroDivisionError exactly where C divides by zero."
    source := "Lib/gettext.py:62-69,199-232", status := .proven
    prop := ``CValueLaw, thm := some ``cValueLaw_proven, notes := "The value in C is stated by a separate evaluation on unsigned long int of 64 bits (Ex.c), as GNU gettext does it. The two hypotheses are needed: see gettext-c2py-is-c, and `n-1` for 0, which is -1 here and 2**64-1 in C." },
  { id := "gettext-c2py-is-c", pyFile := "Lib/gettext.py"
    pyFns := []
    statement := "The same without the condition on || and &&: false. c2py('n||5')(0) is 5, and C has 1."
    source := "Lib/gettext.py:116,153-155", status := .refuted, bug := some "corelibs-gettext-c2py-logical-value"
    prop := ``C2pyIsC, thm := some ``c2pyIsC_refuted, notes := "bugs/corelibs-gettext-c2py-logical-value.yaml" },
  { id := "gettext-as-int2", pyFile := "Lib/gettext.py"
    pyFns := ["_as_int2"]
    statement := "operator.index(n). For a TypeError of it, n itself after a DeprecationWarning 'Plural value must be an integer, got <class name>' whose stack level points at the first caller that is not in the gettext module (2, and one more for each frame of the module before it; the outermost frame does not count). Other exceptions pass, also those of the warning. Four wrong functions are refuted (the TypeError passes; no warning; every exception caught; another level)."
    source := "Lib/gettext.py:180-196", status := .proven
    prop := ``AsInt2Row, thm := some ``asInt2Row_proven, notes := objects },
  { id := "gettext-as-int", pyFile := "Lib/gettext.py"
    pyFns := ["_as_int"]
    statement := "round(n) first: its TypeError becomes TypeError 'Plural value must be an integer, got <class name>', other exceptions pass, its value is not used; then _as_int2(n). Three wrong functions are refuted (no round; its TypeError passes; every exception becomes a TypeError)."
    source := "Lib/gettext.py:172-178", status := .proven
    prop := ``AsIntRow, thm := some ``asIntRow_proven, notes := objects },
  { id := "gettext-expand-lang", pyFile := "Lib/gettext.py"
    pyFns := ["_expand_lang"]
    statement := "locale.normalize(loc), whose exceptions pass, is language[_territory][.codeset][@modifier]: the modifier from the first '@', the codeset from the first '.' before it, the territory from the first '_' before that. The list has every way to leave out parts, the whole first and the language last; the modifier is kept longest, then the territory. Exact. Four wrong functions are refuted (the shortest first; only the ends; no modifier; no codeset)."
    source := "Lib/gettext.py:235-274", status := .proven
    prop := ``Locale.ExpandRow, thm := some ``Locale.expandRow_proven, notes := "The result of locale.normalize is any str. difftest/corelibs_gettext_diff.py: random texts." },
  { id := "gettext-expand-law", pyFile := "Lib/gettext.py"
    pyFns := ["_expand_lang"]
    statement := "For every normalized locale the first of the list is the locale itself, and the last is what is before the first '@', '.' or '_'."
    source := "Lib/gettext.py:235-274", status := .proven
    prop := ``Locale.ExpandLaw, thm := some ``Locale.expandLaw_proven, notes := "" },
  { id := "gettext-null-init", pyFile := "Lib/gettext.py"
    pyFns := ["NullTranslations.__init__"]
    statement := "_info = {}, _charset = None, _fallback = None, in this order; then self._parse(fp) if fp is not None. None. Three wrong functions are refuted (never parsed; parsed before too; parsed for None)."
    source := "Lib/gettext.py:278-283", status := .proven
    prop := ``NullInitRow, thm := some ``nullInitRow_proven, notes := objects },
  { id := "gettext-null-add-fallback", pyFile := "Lib/gettext.py"
    pyFns := ["NullTranslations.add_fallback"]
    statement := "If self._fallback is true, its add_fallback(fallback), so the new one goes to the end of the chain; else self._fallback = fallback. None. Three wrong functions are refuted (replaced; put in front; lost)."
    source := "Lib/gettext.py:288-292", status := .proven
    prop := ``NullAddRow, thm := some ``nullAddRow_proven, notes := objects },
  { id := "gettext-null-gettext", pyFile := "Lib/gettext.py"
    pyFns := ["NullTranslations.gettext"]
    statement := "If self._fallback is true, the outcome of its gettext(message); else the message itself. Four wrong functions are refuted (no fallback; the attribute read once; any fallback that is not None; None)."
    source := "Lib/gettext.py:294-297", status := .proven
    prop := ``NullGettextRow, thm := some ``nullGettextRow_proven, notes := objects },
  { id := "gettext-null-ngettext", pyFile := "Lib/gettext.py"
    pyFns := ["NullTranslations.ngettext"]
    statement := "If self._fallback is true, the outcome of its ngettext(msgid1, msgid2, n), with n as it was given; else, for _as_int2(n), msgid1 if it is 1 and msgid2 if not. Four wrong functions are refuted (the forms exchanged; n not made an int; made one before the fallback; no fallback)."
    source := "Lib/gettext.py:299-306", status := .proven
    prop := ``NullNgettextRow, thm := some ``nullNgettextRow_proven, notes := objects },
  { id := "gettext-null-pgettext", pyFile := "Lib/gettext.py"
    pyFns := ["NullTranslations.pgettext"]
    statement := "If self._fallback is true, the outcome of its pgettext(context, message); else the message itself. Five wrong functions are refuted (no fallback; gettext of it; any fallback that is not None; the arguments exchanged; the context)."
    source := "Lib/gettext.py:308-311", status := .proven
    prop := ``NullPgettextRow, thm := some ``nullPgettextRow_proven, notes := objects },
  { id := "gettext-null-npgettext", pyFile := "Lib/gettext.py"
    pyFns := ["NullTranslations.npgettext"]
    statement := "If self._fallback is true, the outcome of its npgettext(context, msgid1, msgid2, n); else as ngettext without a fallback. Four wrong functions are refuted (the context lost; the forms exchanged; n not made an int; no fallback)."
    source := "Lib/gettext.py:313-320", status := .proven
    prop := ``NullNpgettextRow, thm := some ``nullNpgettextRow_proven, notes := objects },
  { id := "gettext-null-install", pyFile := "Lib/gettext.py"
    pyFns := ["NullTranslations.install"]
    statement := "self.gettext becomes the builtin _. Then, unless names is None, for each of gettext, ngettext, npgettext and pgettext that is in set(names), in some order: the attribute of self becomes the builtin of that name; other names are ignored. None. Three wrong functions are refuted (names ignored; every name taken; all four)."
    source := "Lib/gettext.py:328-334", status := .proven
    prop := ``NullInstallRow, thm := some ``nullInstallRow_proven, notes := "The order in which the set is iterated is any order. " ++ objects },
  { id := "gettext-get-versions", pyFile := "Lib/gettext.py"
    pyFns := ["GNUTranslations._get_versions"]
    statement := "For every version number: the pair (major, minor) with version = major * 65536 + minor and minor below 65536. Exact. Three wrong functions are refuted (the other order; the minor not cut; bytes)."
    source := "Lib/gettext.py:349-351", status := .proven
    prop := ``Mo.GetVersionsRow, thm := some ``Mo.getVersionsRow_proven, notes := "Scope limit: ints from 0 up; the caller passes an unsigned 32-bit number." },
  { id := "gettext-parse-mo", pyFile := "Lib/gettext.py"
    pyFns := ["GNUTranslations._parse"]
    statement := "For any bytes that fp.read() gives, and any exception of it: the catalog is emptied and self.plural set first: a function that for any object n computes n != 1, by the operator of the object, and gives int of the result; so for an int 0 if it is 1, else 1. struct.error for fewer than 4 or 20 bytes; the first four give the byte order, else OSError 'Bad magic number'; a major version above 1 is OSError 'Bad version number N'. Then the messages in the order of the tables: a table entry that is cut off is a struct.error; a text that does not end before the last byte is OSError 'File is corrupt'. For an empty message the translation is the metadata, line by line, decoded as UTF-8: `key: value` with the key in lower case, both stripped, a line without a colon goes on with the value before; markers and blank lines are skipped; content-type gives the charset, plural-forms the rule by c2py; the IndexErrors of a missing 'charset=', ';' or 'plural=', and the exceptions of c2py, pass. Then, in the charset known by now, else ASCII: the message and its translation, or for `id NUL id2` the forms (id, 0), (id, 1), ...; more NULs are a ValueError. What was stored before an exception stays. Exact, and no other function has this outcome. Ten wrong functions are refuted (the charset ignored; a text up to the end of the file; one byte order; the old catalog kept; the metadata skipped; nothing kept after an exception; the default rule int(n > 1), 0, or n != 1 without int; no default rule)."
    source := "Lib/gettext.py:336-440", status := .proven
    prop := ``Mo.GnuParseRow, thm := some ``Mo.gnuParseRow_proven, notes := "The codecs, str.strip, str.lower and c2py are parameters that may raise but have no effect; the operator != and int, for the rule, are any functions of the state. Scope limits: reading fp.name (:358) does not raise; _info is a dict and _charset None or a str, as __init__ leaves them; LE_MAGIC, BE_MAGIC, VERSIONS and _get_versions are not overridden; the file name in the OSErrors is not in the text; fp.read() gives bytes. difftest/corelibs_gettext_diff.py: well-formed files in both byte orders, and the same with bytes changed or cut off; the rule that is left is called with ints, None, a str and scripted objects." },
  { id := "gettext-mo-format-law", pyFile := "Lib/gettext.py"
    pyFns := ["GNUTranslations._parse"]
    statement := "For every file laid out as the format says (in either byte order, version 0.x or 1.x, the texts anywhere in the file, also overlapping, each ending before the last byte): _parse empties the catalog, sets the default rule, handles the messages with their translations in the order of the tables, and does nothing else; the byte order, the version and the places make no difference."
    source := "Lib/gettext.py:353-440", status := .proven
    prop := ``Mo.FormatLaw, thm := some ``Mo.formatLaw_proven, notes := "The hypothesis `File` is the description of the format in the GNU gettext manual, on bytes; Mo.build_file shows files of both byte orders that satisfy it." },
  { id := "gettext-mo-catalog-law", pyFile := "Lib/gettext.py"
    pyFns := ["GNUTranslations._parse"]
    statement := "For every file of the format without metadata and plural forms whose texts are ASCII: the catalog of a new object is exactly the messages with their translations, for a message that comes twice with the last one; the charset and the info stay as they were, and the rule is the default one."
    source := "Lib/gettext.py:353-440", status := .proven
    prop := ``Mo.CatalogLaw, thm := some ``Mo.catalogLaw_proven, notes := "" },
  { id := "gettext-gnu-gettext", pyFile := "Lib/gettext.py"
    pyFns := ["GNUTranslations.gettext"]
    statement := "What the catalog has for the message; if nothing, what it has for (message, self.plural(1)); if nothing, the outcome of gettext of a true fallback; without one the message. The later steps are not taken if an earlier one finds something. Four wrong functions are refuted (the catalog not asked; no plural form; the fallback first; None)."
    source := "Lib/gettext.py:442-451", status := .proven
    prop := ``GnuGettextRow, thm := some ``gnuGettextRow_proven, notes := objects },
  { id := "gettext-gnu-ngettext", pyFile := "Lib/gettext.py"
    pyFns := ["GNUTranslations.ngettext"]
    statement := "The item (msgid1, self.plural(n)) of the catalog. For a KeyError, of the catalog or of plural: the outcome of ngettext of a true fallback; without one msgid1 if n == 1, else msgid2, n being taken as it is, without _as_int2. Other exceptions pass. Four wrong functions are refuted (msgid2 as the key; every exception a miss; n made an int; no fallback)."
    source := "Lib/gettext.py:453-463", status := .proven
    prop := ``GnuNgettextRow, thm := some ``gnuNgettextRow_proven, notes := objects },
  { id := "gettext-gnu-pgettext", pyFile := "Lib/gettext.py"
    pyFns := ["GNUTranslations.pgettext"]
    statement := "As gettext with the key self.CONTEXT % (context, message); a true fallback gets the context and the message, and without one the message is the result. Four wrong functions are refuted (the context ignored; the two exchanged; the fallback gets the key; the key as the result)."
    source := "Lib/gettext.py:465-475", status := .proven
    prop := ``GnuPgettextRow, thm := some ``gnuPgettextRow_proven, notes := objects },
  { id := "gettext-gnu-npgettext", pyFile := "Lib/gettext.py"
    pyFns := ["GNUTranslations.npgettext"]
    statement := "As ngettext with the key self.CONTEXT % (context, msgid1); a true fallback gets npgettext(context, msgid1, msgid2, n). Four wrong functions are refuted (the context ignored; every exception a miss; n made an int; no fallback)."
    source := "Lib/gettext.py:477-488", status := .proven
    prop := ``GnuNpgettextRow, thm := some ``gnuNpgettextRow_proven, notes := objects },
  { id := "gettext-find", pyFile := "Lib/gettext.py"
    pyFns := ["find"]
    statement := "None as localedir is the default directory. The languages are those of a list, or the characters of a str. None as languages is the first of LANGUAGE, LC_ALL, LC_MESSAGES and LANG that is not empty, split at colons, the ones after it not being read, with 'C' at the end unless it is there. All languages are expanded first, each result kept where it first comes. Then `all` is tested, and for each up to the first 'C': the path of the .mo file is built and looked for; if it is there and `all` is true it is added to the list, else it is the result. At the end the list, or None. Exceptions pass. Exact. Six wrong functions are refuted (a str as one language; 'C' skipped; all variables read; None as the directory; the modifier dropped; a language tried twice)."
    source := "Lib/gettext.py:492-525", status := .proven
    prop := ``Locale.FindRow, thm := some ``Locale.findRow_proven, notes := "`all` may change its truth between the calls: then None.append is an AttributeError. The environment, os.path and locale.normalize are any functions of the state that may raise. Scope limit: languages is None, a list, as documented, or a str; another iterable that only gives its items is as the list of them. difftest/corelibs_gettext_diff.py replaces os and locale by scripted ones." },
  { id := "gettext-translation", pyFile := "Lib/gettext.py"
    pyFns := ["translation"]
    statement := "None as class_ is GNUTranslations. find(domain, localedir, languages, all=True) is called with the arguments as they were given. If it gives no files: NullTranslations() if fallback is true, else FileNotFoundError. Else for each file: the object that the cache has for the class and the absolute path, if it is not None; else the file is opened and class_(fp) called, its result put in the cache unless something is there by now, which is taken then, and the file is closed, also after an exception, an exception of the closing taking its place. Of each object a copy, which is the result as long as the result is None; once it is not, the copies are given to its add_fallback, in order. So if class_ or copy gives None for the first file, the object of the next is the result. Exceptions pass. Exact, and no other function has this outcome. Ten wrong functions are refuted (nothing kept; no copy; the first file only; NullTranslations always; the cache not asked; the directory, the languages, or the domain not passed to find; all=False; None of the first file kept as the result)."
    source := "Lib/gettext.py:532-563", status := .proven
    prop := ``Locale.TranslationRow, thm := some ``Locale.translationRow_proven, notes := "The class, copy, the cache and the global `find`, an operation of the four arguments, are any functions of the state. `find` gives a list: that the function of the module does so for a true `all` is gettext-find-all-law. The text of the FileNotFoundError embeds the domain. Scope limits: __enter__ of the open file gives the file, and its __exit__ closes it. difftest/corelibs_gettext_diff.py replaces them by scripted ones." },
  { id := "gettext-translation-cache-law", pyFile := "Lib/gettext.py"
    pyFns := ["translation"]
    statement := "A file whose object is in the cache is not opened: its absolute path is taken and the object copied, nothing else. And after a file was read, if closing it leaves the cache alone, the cache has the object that was used."
    source := "Lib/gettext.py:546-558", status := .proven
    prop := ``Locale.CacheLaw, thm := some ``Locale.cacheLaw_proven, notes := "" },
  { id := "gettext-find-all-law", pyFile := "Lib/gettext.py"
    pyFns := ["find"]
    statement := "If `all` is always true, find gives a list whenever it does not raise; if `all` is always false, None or one path."
    source := "Lib/gettext.py:492-525", status := .proven
    prop := ``Locale.FindAllLaw, thm := some ``Locale.findAllLaw_proven, notes := "" },
  { id := "gettext-install", pyFile := "Lib/gettext.py"
    pyFns := ["install"]
    statement := "translation(domain, localedir, fallback=True), then its install(names); None. Three wrong functions are refuted (no fallback; the names lost; the directory lost)."
    source := "Lib/gettext.py:566-568", status := .proven
    prop := ``InstallRow, thm := some ``installRow_proven, notes := objects },
  { id := "gettext-textdomain", pyFile := "Lib/gettext.py"
    pyFns := ["textdomain"]
    statement := "The current domain, after it is set to the argument if that is not None. Three wrong functions are refuted (never set; the domain before; None set too)."
    source := "Lib/gettext.py:577-581", status := .proven
    prop := ``TextdomainRow, thm := some ``textdomainRow_proven, notes := objects },
  { id := "gettext-bindtextdomain", pyFile := "Lib/gettext.py"
    pyFns := ["bindtextdomain"]
    statement := "The directory bound to the domain, else the default one, after it is bound to localedir if that is not None. Three wrong functions are refuted (never bound; None bound too; None instead of the default)."
    source := "Lib/gettext.py:584-588", status := .proven
    prop := ``BindRow, thm := some ``bindRow_proven, notes := objects },
  { id := "gettext-dgettext", pyFile := "Lib/gettext.py"
    pyFns := ["dgettext"]
    statement := "gettext(message) of the translation of the domain in the directory bound to it, None if none is. For an OSError of finding the translation the message itself; an OSError of its gettext passes, and so do other exceptions. Three wrong functions are refuted (the bound directory not used; every exception caught; the method inside the try)."
    source := "Lib/gettext.py:591-596", status := .proven
    prop := ``DgettextRow, thm := some ``dgettextRow_proven, notes := objects },
  { id := "gettext-dngettext", pyFile := "Lib/gettext.py"
    pyFns := ["dngettext"]
    statement := "ngettext(msgid1, msgid2, n) of the translation, found as in dgettext. For an OSError of finding it: for _as_int2(n), msgid1 if it is 1, else msgid2. Three wrong functions are refuted (the forms exchanged; n not made an int; the method inside the try)."
    source := "Lib/gettext.py:599-608", status := .proven
    prop := ``DngettextRow, thm := some ``dngettextRow_proven, notes := objects },
  { id := "gettext-dpgettext", pyFile := "Lib/gettext.py"
    pyFns := ["dpgettext"]
    statement := "pgettext(context, message) of the translation, found as in dgettext; the message for an OSError of finding it. Four wrong functions are refuted (the context lost; the context as the result; every exception caught; the method inside the try)."
    source := "Lib/gettext.py:611-616", status := .proven
    prop := ``DpgettextRow, thm := some ``dpgettextRow_proven, notes := objects },
  { id := "gettext-dnpgettext", pyFile := "Lib/gettext.py"
    pyFns := ["dnpgettext"]
    statement := "npgettext(context, msgid1, msgid2, n) of the translation, found as in dgettext; for an OSError of finding it as dngettext. Four wrong functions are refuted (the context lost; the forms exchanged; n not made an int; the method inside the try)."
    source := "Lib/gettext.py:619-628", status := .proven
    prop := ``DnpgettextRow, thm := some ``dnpgettextRow_proven, notes := objects },
  { id := "gettext-gettext", pyFile := "Lib/gettext.py"
    pyFns := ["gettext"]
    statement := "The outcome of dgettext for the current domain, as it is at the call. Three wrong functions are refuted (another domain; the message always; the arguments exchanged)."
    source := "Lib/gettext.py:591-596,631-632", status := .proven
    prop := ``GettextRow, thm := some ``gettextRow_proven, notes := objects },
  { id := "gettext-ngettext", pyFile := "Lib/gettext.py"
    pyFns := ["ngettext"]
    statement := "The outcome of dngettext for the current domain, a warning having the stack level of one more frame. Three wrong functions are refuted (the forms exchanged; another domain; no translation)."
    source := "Lib/gettext.py:599-608,635-636", status := .proven
    prop := ``NgettextRow, thm := some ``ngettextRow_proven, notes := objects },
  { id := "gettext-pgettext", pyFile := "Lib/gettext.py"
    pyFns := ["pgettext"]
    statement := "The outcome of dpgettext for the current domain. Three wrong functions are refuted (the context lost; another domain; the arguments exchanged)."
    source := "Lib/gettext.py:611-616,639-640", status := .proven
    prop := ``PgettextRow, thm := some ``pgettextRow_proven, notes := objects },
  { id := "gettext-npgettext", pyFile := "Lib/gettext.py"
    pyFns := ["npgettext"]
    statement := "The outcome of dnpgettext for the current domain, a warning having the stack level of one more frame. Three wrong functions are refuted (the context lost; the forms exchanged; another domain)."
    source := "Lib/gettext.py:619-628,643-644", status := .proven
    prop := ``NpgettextRow, thm := some ``npgettextRow_proven, notes := objects }]

end PyLean.CoreLibs.GettextMod

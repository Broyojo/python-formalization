import PyLean.Registry
import PyLean.TextLibs.Lc.Wrong

/-! Registry entries of Lib/locale.py, and three statements that are false. -/

namespace PyLean.TextLibs

open PyLean PyLean.Registry PyLean.CoreLibs.Cli PyLean.TextLibs.Tb
namespace Lc
def Coll : Prop := ∀ (U V : Type) (W : World U V), (Only (CollSteps W) fun a => strcoll W a.1 a.2) ∧ Only (XfrmSteps (U := U)) (strxfrm (V := V)) ∧ Only (ConvSteps W) fun _ => localeconv W
theorem coll_proven : Coll := fun _ _ W => ⟨strcoll_only W, strxfrm_only, localeconv_only W⟩
def Groups : Prop := (∀ max, max ≠ 0 → IntervalsSpec max (Gen.next max)) ∧ GroupSpec groupStr ∧ StripSpec stripPadding ∧ SplitSpec split ∧ ∀ (U V : Type) (W : World U V) (n : Nat),
  (Only (GroupSteps W n) fun a => group W n a.1 a.2) ∧ (Only (LocSteps W n) fun a => localize_ W n a.1 a.2.1 a.2.2) ∧ Only (LocSteps W n) fun a => localize W n a.1 a.2.1 a.2.2
theorem groups_proven : Groups := ⟨intervals_proven, group_proven, strip_proven, split_proven, fun _ _ W n => ⟨group_only W n, localize__only W n, localize__only W n⟩⟩
def Formats : Prop := ScanSpec pieces ∧ ∀ (U V : Type) (W : World U V) (n : Nat), (Only (FormatSteps W n) fun a => format W n a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) ∧
  (Only (StringSteps W n) fun a => formatString W n a.1 a.2.1 a.2.2.1 a.2.2.2) ∧ Only (StrSteps W n) (str W n)
theorem formats_proven : Formats := ⟨scan_proven, fun _ _ W n => ⟨format_only W n, formatString_only W n, str_only W n⟩⟩
def Money : Prop := ∀ (U V : Type) (W : World U V) (n : Nat), Only (CurrencySteps W n) fun a => currency W n a.1 a.2.1 a.2.2.1 a.2.2.2
theorem money_proven : Money := fun _ _ W n => currency_only W n
def Back : Prop := ∀ (U V : Type) (W : World U V), Only (DelocSteps W) (delocalize W) ∧ (Only (AtofSteps W) fun a => atof W a.1 a.2) ∧ Only (AtoiSteps W) (atoi W) ∧ ∀ n, Only (TestSteps W n) fun _ => test W n
theorem back_proven : Back := fun _ _ W => ⟨delocalize_only W, atof_only W, atoi_only W, fun n => test_only W n⟩
def Names : Prop := ∀ (U V : Type) (W : World U V), (Only (ReplSteps W) fun a => replaceEncoding W a.1 a.2) ∧ (Only (AppendSteps W) fun a => appendModifier W a.1 a.2) ∧ PartsSpec W (parts W) ∧ Only (NormSteps W) (normalize W)
theorem names_proven : Names := fun _ _ W => ⟨replace_only W, append_only W, parts_proven W, normalize_only W⟩
def Pairs : Prop := BuildSpec build ∧ ∀ (U V : Type) (W : World U V), Only (ParseSteps W) (parse W) ∧ Only (DefaultSteps W) (getdefault_ W) ∧ Only (DefaultSteps W) (getdefault W) ∧ Only (GetlocaleSteps W) (getlocale W) ∧
  Only (SetlocaleSteps W) fun a => setlocale W a.1 a.2
theorem pairs_proven : Pairs := ⟨build_proven, fun _ _ W => ⟨parse_only W, default_only W, default_only W, getlocale_only W, setlocale_only W⟩⟩
def Outs : Prop := ∀ (U V : Type) (W : World U V), Only (PrefSteps W) (getpreferred W) ∧ ∀ vars, Only (PrintSteps W vars) fun names => printLocale W names vars
theorem outs_proven : Outs := fun _ _ W => ⟨preferred_only W, print_only W⟩

/-- `format_string` with one `%f` and grouping gives the text of `%` as it is if that has no digit and no dot -/
def PadKept : Prop := ∀ (U V : Type) (W : World U V) (n : Nat) (t : T) (s : U) (r : T) (s' : U), 46 ∉ t → (∀ c ∈ t, ¬(48 ≤ c ∧ c ≤ 57)) → localize_ W n t true false s = (.ok r, s') → r = t
theorem padKept_refuted : ¬PadKept := fun h => absurd (h _ _ w1 20 (cs "       inf") [] (cs "inf") [("conv", [])] (by decide) (by decide) (by decide +kernel)) (by decide)
/-- A tuple with a value that no directive takes is an error, as it is for `%` -/
def AllTaken : Prop := ∀ (U V : Type) (W : World U V) (n : Nat) (v w : V) (s : U), ∃ e, (formatString W n (cs "%d") (.tup [v, w]) false false s).1 = .error e
theorem allTaken_refuted : ¬AllTaken := fun h => by
  obtain ⟨e, h⟩ := h _ _ w1 20 (cs "1") (cs "2") []
  have : (formatString w1 20 (cs "%d") (.tup [cs "1", cs "2"]) false false []).1.toOption.isSome = true := by decide +kernel
  rw [h] at this; cases this
/-- `localize` of a dot and digits raises nothing if the dict has its keys -/
def FractionOnly : Prop := ∀ (U V : Type) (W : World U V) (s : U) (d : Dict) (ts dd ds : T) (g : List Int) (n : Nat), localeconv W s = (.ok d, s) → d.str "thousands_sep" = .ok ts → d.str "decimal_point" = .ok dd →
  d.ints "grouping" = .ok g → ds ≠ [] → (∀ c ∈ ds, 48 ≤ c ∧ c ≤ 57) → ∃ r, (localize W n (46 :: ds) true false s).1 = .ok r
def wq : World Unit T where
  conv := return d0
  over := return []
  charMax := 127
  mod := fun _ _ => return []
  fill := fun _ _ => return []
  neg := fun _ => return false
  fixed := fun _ _ => return []
  int := pure
  float := pure
  print := fun _ => return ()
  n9 := []
  pi := []
  gt := fun a _ => return a
  lt := fun a _ => return a
  sub := fun a _ => return a
  lower := id
  alias := fun _ => none
  encAlias := fun _ => none
  locEnc := fun _ => none
  normEnc := pure
  setl := fun _ _ => return []
  sysDefault := return (none, none)
  isMissing := fun _ => false
  isError := fun _ => false
  env := fun _ => return none
  ctype := 0
  all := 6
  warnDefault := return false
  warn := return ()
  utf8Mode := return false
  getencoding := return []
theorem fractionOnly_refuted : ¬FractionOnly := fun h => by
  obtain ⟨r, h⟩ := h _ _ wq () d0 (cs ".") (cs ",") (cs "5") [3, 0] 20 rfl (by decide) (by decide) (by decide) (by decide) (by decide)
  have : (localize wq 20 (46 :: cs "5") true false ()).1.toOption.isSome = false := by decide +kernel
  rw [h] at this; cases this
end Lc

def lcScope : String := "TextLibs/Lc/Body.lean mirrors the file. The C functions (setlocale, localeconv, _getdefaultlocale), %, abs, int, float, comparison, encodings.normalize_encoding, os.environ and print are steps: each gives any value of its type or any exception and may change everything outside. localeconv gives any dict of texts, ints and int lists; a value of another type in it is out of scope. The alias tables and str.lower are any functions. The loop of _group has a bound n on its passes, and more passes are modelFuel; an n over the length of the text is enough if no interval is negative. Each statement has every call in its order and holds for only one function; the wrong functions are refuted in Lc/Wrong.lean. Difftest: difftest/textlibs_locale.py. "

def lcEntries : List Entry := [
  { id := "lc-strcoll", pyFile := "Lib/locale.py", pyFns := ["_strcoll", "_strxfrm", "localeconv"]
    statement := "_strcoll asks for a > b, then for a < b, and gives the difference. _strxfrm gives its argument and does nothing else. localeconv calls _localeconv once, then looks at _override_localeconv, and gives the dict, with the items of that put over it if it is not empty."
    source := "Lib/locale.py:32-42, 108-112", status := .proven
    prop := ``Lc.Coll, thm := some ``Lc.coll_proven
    notes := lcScope ++ "The body of _strxfrm is constant. _strcoll and _strxfrm are used only if _locale has none. Lemma lookup_update says what a key has after the update. Wrong functions: strcoll_wrong, strxfrm_wrong, localeconv_wrong." },
  { id := "lc-group", pyFile := "Lib/locale.py", pyFns := ["_grouping_intervals", "_group", "_strip_padding", "_localize", "localize"]
    statement := "_grouping_intervals gives the items before the first 0 or CHAR_MAX as they are; then nothing more at CHAR_MAX or at the end; at a 0 the last one again without end, and ValueError 'invalid grouping' if there is none. _group asks for the dict, the separator, then the grouping (KeyError if missing): (s, 0) for an empty grouping, IndexError for an empty text; else s is left + groups + spaces from the end, and the outcome is the same with the separator between the groups, whose digits are therefore those of s; the groups have, from the last, the sizes of the intervals, only the first may be smaller, all that is left is one group when the intervals end, and left does not end with a digit; the number is len(sep) * (number of groups - 1), so minus len(sep) without a group. _strip_padding takes amount spaces, first from the front, then from the end, all if amount is negative, and raises IndexError for a text of fewer spaces. _localize and localize group what is before the first dot, put the decimal point, asked for with a second call of localeconv, for each dot, and take away as many spaces as the number of _group says if it is not 0; without grouping and dot nothing is asked for."
    source := "Lib/locale.py:121-177, 191-209, 322-324", status := .proven
    prop := ``Lc.Groups, thm := some ``Lc.groups_proven
    notes := lcScope ++ "The statements about texts are IntervalsSpec, StripSpec and SplitSpec (Lc/Pure.lean) and GroupSpec (Lc/Group.lean); GroupSpec needs a bound n over the length of the text, intervals that are not negative, and for the split into groups a first interval other than 0. Wrong functions: intervals_wrong, group_wrong, strip_wrong, groupSteps_wrong, localize_wrong." },
  { id := "lc-format", pyFile := "Lib/locale.py", pyFns := ["_format", "format_string", "str"]
    statement := "_format gives percent % value, or % with the tuple of value and the additional ones, and passes that through _localize if percent ends with one of eEfFgGdiu; IndexError for an empty percent, after %. str is _format('%.12g', val). format_string reads f from left to right, where each directive has the shortest key in brackets, then modifiers and one letter: with a mapping each directive is formatted with the whole mapping, else a value that is no tuple is a tuple of one, and each directive takes one value and one more for each * in its modifiers, IndexError if none is left; '%%' takes none and gives '%'. Then f with '%s' for each directive is filled with these texts by one more %. Values that are left over are not looked at."
    source := "Lib/locale.py:181-188, 211-253, 302-304", status := .proven
    prop := ``Lc.Formats, thm := some ``Lc.formats_proven
    notes := lcScope ++ "The pattern of _percent_re is mirrored as a scanner and stated as the relation Scan (Lc/Group.lean). A slice of the tuple that is too short for the stars gives fewer values to %, which decides. Wrong functions: format_wrong, str_wrong, scan_wrong, formatString_wrong." },
  { id := "lc-currency", pyFile := "Lib/locale.py", pyFns := ["currency"]
    statement := "currency calls localeconv, takes int_frac_digits or frac_digits, and raises ValueError if that is 127; formats abs(val) with so many digits and passes it through _localize with the monetary keys. With symbol, int_curr_symbol or currency_symbol goes before the number if p_cs_precedes, or n_cs_precedes for a negative val, is not 0, else behind it, there without the last space of an international one; a space is between if the key sep_by_space is not 0. Then the sign: round brackets for the position 0, before all for 1, behind all for 2, right before the number for 3, right behind the number for 4, else before all. val < 0 is asked for before each key that depends on it. KeyError for a key that is missing, in this order."
    source := "Lib/locale.py:255-300", status := .proven
    prop := ``Lc.Money, thm := some ``Lc.money_proven
    notes := lcScope ++ "The marks < and > around the number are taken out at the end, and for 3 and 4 the sign goes to each of them, also if they stand in the symbol, as in the source. The helper functions trimmed and signed of the model are used in the statement. Wrong functions: currency_wrong." },
  { id := "lc-delocalize", pyFile := "Lib/locale.py", pyFns := ["delocalize", "atof", "atoi", "_test"]
    statement := "delocalize calls localeconv once, takes out every thousands_sep if that is not empty, and then makes a dot of every decimal_point if that is not empty; KeyError for a key that is missing. atof gives func of that text, atoi int of it. _test sets LC_ALL to '', prints 123456789 with '%d' and grouping and atoi of the text, then str(3.14) and atof of the text."
    source := "Lib/locale.py:306-320, 326-341", status := .proven
    prop := ``Lc.Back, thm := some ``Lc.back_proven
    notes := lcScope ++ "Wrong functions: delocalize_wrong, atof_wrong, atoi_wrong, test_wrong." },
  { id := "lc-undo", pyFile := "Lib/locale.py", pyFns := ["delocalize", "localize"]
    statement := "Let the text be a, or a.b, where a ends with a digit and may start with a sign, neither part ends with a space nor contains the separator or the decimal point, and a does not start with a space. Let localeconv give one dict without a change outside, with one character for the separator and another one, no space, for the decimal point, and a grouping that does not start with 0 and has no negative item. Then localize with grouping gives a cut into groups joined by the separator, then the decimal point and b, and delocalize gives the first text back."
    source := "Lib/locale.py:191-209, 306-324", status := .proven
    prop := ``Lc.UndoLaw, thm := some ``Lc.undo_law
    notes := lcScope ++ "Only for one character each; without the condition that the two differ it is false. Smoke-tested on 3.15.2." },
  { id := "lc-normalize", pyFile := "Lib/locale.py", pyFns := ["_replace_encoding", "_append_modifier", "normalize"]
    statement := "_replace_encoding puts behind the code, up to its first dot, a dot and the encoding: normalize_encoding of it, its codec alias, then the name in locale_encoding_alias of the lower-cased one, or of that without - and _, or itself. _append_modifier puts @modifier behind; for euro, .ISO8859-15@euro behind a code without a dot, nothing for .UTF-8, and ISO8859-1 becomes ISO8859-15 first. normalize takes the name in small letters with . for :, cuts it into language, encoding and modifier, and gives the first hit in locale_alias of: all three, with the encoding without - and _; language and encoding, with the modifier put behind, or as it is if it has the same modifier; then, only if there is an encoding, language and modifier with the encoding put in; the language alone with both put in, or with its own modifier if that is the same; else the name as it was given."
    source := "Lib/locale.py:352-469", status := .proven
    prop := ``Lc.Names, thm := some ``Lc.names_proven
    notes := lcScope ++ "The tables locale_alias, locale_encoding_alias and encodings.aliases are not in the model; the difftest uses the real ones. Wrong functions: replace_wrong, append_wrong, normalize_wrong." },
  { id := "lc-normalize-law", pyFile := "Lib/locale.py", pyFns := ["normalize"]
    statement := "Two names that are the same in small letters with . for : have the same outcome, or each gives itself. If the key made of a name has a value in the table, and the key made of that value has the same value, then normalize gives the value for the name and for the value: it is idempotent there."
    source := "Lib/locale.py:388-469", status := .proven
    prop := ``Lc.NormLaw, thm := some ``Lc.norm_law
    notes := lcScope ++ "normalize is not idempotent for all names: on 3.15.2 'c.latin1' gives 'C.ISO8859-1' and that gives 'en_US.ISO8859-1'; 364 of the 367 different values of the table are fixed." },
  { id := "lc-names", pyFile := "Lib/locale.py", pyFns := ["_parse_localename", "_build_localename", "_getdefaultlocale", "getdefaultlocale", "getlocale", "setlocale"]
    statement := "_parse_localename normalizes, sets the modifier aside, and gives (language, encoding) at the first dot, up to a second one, with the modifier behind the language if it is not empty; without a dot ISO8859-15 for @euro, (None, None) for C, (None, 'UTF-8') for UTF-8, else ValueError with the name as given. _build_localename wants two items, None as the language is C: the language as it is for the encoding None, else language.encoding with the modifier of the language moved behind it; TypeError for all else. _getdefaultlocale and getdefaultlocale give the pair of _locale if ImportError and AttributeError do not come, else parse the first variable of envvars that is not empty, of LANGUAGE only what is before the first colon, or 'C'. getlocale asks _setlocale(category) and parses that, but raises TypeError for LC_ALL if a ; is in it. setlocale passes None, a text and an empty sequence on as they are, else normalize(_build_localename(locale)); AttributeError if that is no text."
    source := "Lib/locale.py:471-624", status := .proven
    prop := ``Lc.Pairs, thm := some ``Lc.pairs_proven
    notes := lcScope ++ "The locale argument is None, a text, a sequence of None, texts and other objects, or another object that is true and cannot be unpacked. Wrong functions: parse_wrong, build_wrong, default_wrong, getlocale_wrong, setlocale_wrong." },
  { id := "lc-print", pyFile := "Lib/locale.py", pyFns := ["getpreferredencoding", "_print_locale"]
    statement := "getpreferredencoding warns if sys.flags.warn_default_encoding is set; gives 'utf-8' in UTF-8 mode, and getencoding() without do_setlocale; else asks for the locale of LC_CTYPE, sets it to '', where Error is nothing, gives getencoding(), and sets the old one again after that in any case; an exception of this last call is the outcome. _print_locale takes the names that start with LC_ without LC_ALL (KeyError if that is missing), prints the default locale, the locale of each category, then sets LC_ALL to '' and prints each again, or three lines after any exception; None and '' are printed as (undefined)."
    source := "Lib/locale.py:651-675, 1946-1989", status := .proven
    prop := ``Lc.Outs, thm := some ``Lc.outs_proven
    notes := lcScope ++ "getpreferredencoding is the one for platforms with CODESET; the names that _print_locale takes from globals() are an argument. Wrong functions: preferred_wrong, print_wrong." },
  { id := "lc-padding", pyFile := "Lib/locale.py", pyFns := ["_localize"]
    statement := "With grouping, a formatted text without digits and dots comes out as it is."
    source := "Lib/locale.py:162-177, 191-209; Doc/library/locale.rst, format_string: 'Processes formatting specifiers as in format % val'", status := .refuted
    prop := ``Lc.PadKept, thm := some ``Lc.padKept_refuted, bug := some "locale-inf-padding"
    notes := "False: '       inf' gives 'inf'. Without groups the number of _group is negative, and _strip_padding takes all spaces." },
  { id := "lc-extra-values", pyFile := "Lib/locale.py", pyFns := ["format_string"]
    statement := "format_string('%d', (v, w)) raises, as '%d' % (v, w) does."
    source := "Lib/locale.py:237-253", status := .refuted
    prop := ``Lc.AllTaken, thm := some ``Lc.allTaken_refuted, bug := some "locale-format-string-extra-values"
    notes := "False: the second value is not looked at." },
  { id := "lc-fraction-only", pyFile := "Lib/locale.py", pyFns := ["localize"]
    statement := "localize with grouping raises nothing for a dot and digits if the dict has its keys."
    source := "Lib/locale.py:143, 191-209, 322-324", status := .refuted
    prop := ``Lc.FractionOnly, thm := some ``Lc.fractionOnly_refuted, bug := some "locale-localize-no-int-part"
    notes := "False: '.5' raises IndexError, because _group reads s[-1] of the empty text before the dot." }
]
end PyLean.TextLibs

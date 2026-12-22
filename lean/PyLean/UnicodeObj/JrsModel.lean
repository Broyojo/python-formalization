import PyLean.UnicodeObj.RepTab
import PyLean.UnicodeObj.ObjectJoin
import PyLean.UnicodeObj.CompareApi
import PyLean.UnicodeObj.ObjectWriterProps

/-!
`str.replace` and the `split` family of Objects/unicodeobject.c (CPython 3.15.2):
`replace` (:10576-10853) with `unicode_adjust_maxchar` (:2391-2432), `PyUnicode_Replace`
(:12614-12624), `unicode_replace_impl` (:12642-12648) and its clinic wrapper
(Objects/clinic/unicodeobject.c.h:934-1006); `split` (:10335-10424), `rsplit` (:10427-10516),
`PyUnicode_Split` (:12868-12874), `unicode_split_impl` (:12901-12913), `PyUnicode_RSplit`
(:13063-13069), `unicode_rsplit_impl` (:13081-13093) and their clinic wrappers
(clinic/unicodeobject.c.h:1264-1331, :1390-1457); `PyUnicode_Splitlines` (:10300-10332),
`unicode_splitlines_impl` (:13108-13112) and its clinic wrapper (clinic/unicodeobject.c.h:1474-1526);
with the loops of Objects/stringlib/split.h (:54-389), whose `STRINGLIB_NEW` (asciilib.h:20,
ucs1lib.h:20, ucs2lib.h:20, ucs4lib.h:20) is `_PyUnicode_FromASCII` (:2138-2154),
`_PyUnicode_FromUCS1` (:2172-2192), `_PyUnicode_FromUCS2` (:2195-2218) or `_PyUnicode_FromUCS4`
(:2221-2267).

A `str` argument is its identity, its type name (`"str"` for an exact `str`) and its code points;
the type invariant `_PyUnicode_CheckConsistency` makes its kind the canonical kind of its code
points. Code points are values: `unicode_askind` widening (:2461-2503) keeps them. The search and
copy loops are those of `StrSearch` (`findL`, `splitChar`, `splitLoop`, `rsplitCharLoop`,
`rsplitLoop`, `replaceInplace`, `replaceLoop`, `interleave`, `stringlibCount`, `stringlibFind`,
`findChar`) and `replace1charInplace` of `ConcatFill`. `PyObject_Malloc` for a `str` succeeds or
fails as the oracle `mallocOk` says (`newObj`); in the `split` family, allocation failure of the
list or of a piece (`PyList_New`, `PyList_Append`, `STRINGLIB_NEW`) is not modelled.
-/

namespace PyLean.UnicodeObj.Jrs

open PyLean PyLean.UnicodeObj PyLean.UnicodeObj.CatFill PyLean.UnicodeObj.RepTab
  PyLean.UnicodeObj.CmpApi

/-- A method argument: a `str` (identity, type name, code points), `None`, or an object of
another type, by `tp_name`. -/
inductive MArg where
  | str (id : Nat) (tp : String) (s : Str)
  | none
  | other (tp : String)

/-- `%.Ns` of a type name (whole UTF-8 characters within `n` bytes). -/
def tpCut (n : Nat) (tp : String) : String := String.ofList (truncUtf8 n tp.toList)

/-- `_PyArg_BadArgument(fname, displayname, "str", arg)`, Python/getargs.c:662-670. -/
def badArgument (fname displayname : String) (a : MArg) : PyExc :=
  .typeError s!"{tpCut 200 fname}() {tpCut 200 displayname} must be str, not {
    match a with
    | .none => "None"
    | .other tp => tpCut 50 tp
    | .str _ tp _ => tpCut 50 tp}"

/-! ## `replace` -/

/-- `unicode_adjust_maxchar(&u)`, :2391-2432, of a new object of kind `k` holding `u`: the kind
the result ends in. `STRINGLIB(find_max_char)` (stringlib/find_max_char.h) returns the class
bound of the largest code point (127, 255, 65535 or 0x10ffff), `capNeed (maxCharOf u)`. -/
def adjustMaxchar (k : Kind) (u : Str) (mallocOk : Bool) : Py Kind :=
  if k = .ascii then .ok k                                              -- :2401-2402
  else
    let mx := capNeed (maxCharOf u)                                     -- :2408, :2414, :2420
    if k.width = 1 ∧ mx ≥ 128 then .ok k                                -- :2406-2411
    else if k.width = 2 ∧ mx ≥ 256 then .ok k                           -- :2412-2417
    else if k.width = 4 ∧ mx ≥ 0x10000 then .ok k                       -- :2418-2423
    else newObj u.length mx mallocOk                                    -- :2427-2431

def replaceOverflow : PyExc := .overflowError "replace string is too long"

/-- `replace(self, str1, str2, maxcount)`, :10576-10853. `self` is `sid`/`stp`/`s`, `str1` is
`id1`/`s1`, `str2` is `id2`/`s2`. -/
def replaceU (sid : Nat) (stp : String) (s : Str) (id1 : Nat) (s1 : Str) (id2 : Nat) (s2 : Str)
    (maxcount : Int) (mallocOk : Bool) : Py TRes := do
  let nothing := resultUnchanged sid stp s mallocOk                     -- :10829-10840
  let slen := s.length
  let len1 := s1.length
  let len2 := s2.length
  if slen < len1 then return ← nothing                                  -- :10594-10595
  let maxcount := if maxcount < 0 then ssizeMax else maxcount           -- :10597-10598
  if maxcount = 0 then return ← nothing                                 -- :10599-10600
  if id1 = id2 then return ← nothing                                    -- :10602-10603
  let maxchar := maxCharValue s                                         -- :10605
  let maxchar1 := maxCharValue s1                                       -- :10606
  if maxchar < maxchar1 then return ← nothing                           -- :10607-10609
  let maxchar2 := maxCharValue s2                                       -- :10610
  let mayshrink := decide (maxchar2 < maxchar1 ∧ maxchar = maxchar1)    -- :10613
  let maxchar := max maxchar maxchar2                                   -- :10614
  -- :10810-10814: `unicode_adjust_maxchar` when the result may be narrower
  let finish (k : Kind) (u : Str) : Py TRes := do
    if mayshrink then
      let k' ← adjustMaxchar k u mallocOk
      return .fresh k' u
    else return .fresh k u
  if len1 = len2 then                                                   -- :10616
    if len1 = 0 then return ← nothing                                   -- :10618-10619
    if len1 = 1 then                                                    -- :10620
      let u1 := s1.getD 0 0                                             -- :10625
      let pos := StrSearch.findChar s u1 true                           -- :10626
      if pos < 0 then return ← nothing                                  -- :10627-10628
      let u2 := s2.getD 0 0                                             -- :10629
      let k ← newObj slen maxchar mallocOk                              -- :10630-10632
      let d := copyUnits k s                                            -- :10634
      finish k (replace1charInplace k d pos.toNat u1 u2 maxcount)       -- :10635
    else
      let i := StrSearch.stringlibFind s s1 0                           -- :10648 (widened, :10642-10647)
      if i < 0 then return ← nothing                                    -- :10649-10650
      let k ← newObj slen maxchar mallocOk                              -- :10673-10675 (widening :10651-10672)
      -- :10679-10684 the copy and the first match, :10686-10696 the others
      finish k (s.take i.toNat ++ s2 ++
        StrSearch.replaceInplace s1 s2 (maxcount - 1) (s.drop (i.toNat + len1)))
  else
    -- `rkind`: the kind of `self`, widened to that of `str2` (:10702, :10714-10735)
    let rkind : Int := max (canonicalKind s).width (canonicalKind s2).width
    let n := StrSearch.stringlibCount s slen s1 maxcount                -- :10711 (widened, :10705-10710)
    if n = 0 then return ← nothing                                      -- :10712-10713
    if len1 < len2 ∧ ((len2 : Int) - len1) > (ssizeMax - slen) / n then -- :10738-10742
      throw replaceOverflow
    let newSize : Int := slen + n * ((len2 : Int) - len1)               -- :10743
    if newSize = 0 then return .empty                                   -- :10744-10747
    if newSize > ssizeMax / rkind then throw replaceOverflow            -- :10748-10752
    let k ← newObj newSize.toNat maxchar mallocOk                       -- :10753-10755
    if len1 > 0 then                                                    -- :10759
      finish k (StrSearch.replaceLoop s1 s2 n.toNat s)                  -- :10760-10787
    else
      finish k (StrSearch.interleave s2 n.toNat s)                      -- :10789-10807

/-- `PyUnicode_Replace(str, substr, replstr, maxcount)`, :12614-12624. -/
def pyUnicodeReplace (str substr replstr : CObj) (maxcount : Int) (mallocOk : Bool) : Py TRes := do
  let _ ← ensureUnicodeC str                                            -- :12620
  let _ ← ensureUnicodeC substr                                         -- :12620
  let _ ← ensureUnicodeC replstr                                        -- :12621
  match str, substr, replstr with                                       -- :12623
  | .str sid stp s, .str id1 _ s1, .str id2 _ s2 => replaceU sid stp s id1 s1 id2 s2 maxcount mallocOk
  | _, _, _ => .error (.typeError "unreachable")

/-- `str.replace(old, new, count=-1)`: the clinic wrapper `unicode_replace`
(clinic/unicodeobject.c.h:934-1006) and `unicode_replace_impl(self, old, new, count)`,
:12642-12648. The argument-count and keyword errors of `_PyArg_UnpackKeywords` are not modelled. -/
def unicodeReplace (sid : Nat) (stp : String) (s : Str) (old new : MArg) (count : Option Arg)
    (mallocOk : Bool) : Py TRes := do
  let (id1, s1) ← match old with                                        -- clinic :976-980
    | .str i _ t => pure (i, t)
    | a => throw (badArgument "replace" "argument 1" a)
  let (id2, s2) ← match new with                                        -- clinic :981-985
    | .str i _ t => pure (i, t)
    | a => throw (badArgument "replace" "argument 2" a)
  let c ← match count with                                              -- clinic :986-1000
    | Option.none => pure (-1)
    | some a => argSsizeObj a
  replaceU sid stp s id1 s1 id2 s2 c mallocOk                           -- :12647

/-! ## `split`, `rsplit` -/

/-- A piece of a split: `self` itself (`Py_NewRef(str_obj)` / `PyList_SET_ITEM(list, 0, str_obj)`)
or the characters `STRINGLIB_NEW` gets. -/
inductive Piece where
  | whole
  | sub (u : Str)

/-- `STRINGLIB_NEW(data, len)` of the four instantiations: `_PyUnicode_FromASCII` (:2138-2154),
`_PyUnicode_FromUCS1` (:2172-2192), `_PyUnicode_FromUCS2` (:2195-2218), `_PyUnicode_FromUCS4`
(:2221-2267). Each gives the empty singleton for no character (`PyUnicode_New(0, 127)` for ASCII,
:1281-1283), `unicode_char(c)` (:1834-1855) for one (the `LATIN1(c)` singleton below 256, else a new
string of the kind of `c`; ASCII and UCS1 pieces are below 256), and otherwise a new string of the
kind of `find_max_char`, the canonical kind. -/
def strNew (u : Str) : TRes :=
  match u with
  | [] => .empty
  | [c] => if c < 256 then .latin1 c else .fresh (kindOfMax c) [c]
  | _ => .fresh (canonicalKind u) u

/-- The objects a list of pieces holds. -/
def pieceObjs (sid : Nat) (ps : List Piece) : List TRes :=
  ps.map fun p => match p with
    | .whole => .same sid
    | .sub u => strNew u

/-- `STRINGLIB(split_whitespace)`, split.h:54-99, from position `i` (`rest = str + i`), with
`maxcount` before the `maxcount--` of :66. `isSp` is `STRINGLIB_ISSPACE`, `Py_UNICODE_ISSPACE`
for all four (asciilib.h:14, ucs1lib.h:14, ucs2lib.h:14, ucs4lib.h:14). -/
def splitWsM (isSp : Nat → Bool) (exact : Bool) (len : Nat) (maxcount : Int) (i : Nat)
    (rest : Str) : List Piece :=
  if maxcount > 0 then                                                  -- :66
    match h : rest.dropWhile isSp with                                  -- :67-68
    | [] => []                                                          -- :69 (then :85 fails)
    | c :: cs =>
      let j := i + (rest.length - (c :: cs).length)                     -- :70 `j = i`
      let w := c :: cs.takeWhile (fun x => !isSp x)                     -- :70-72
      let rest2 := cs.dropWhile (fun x => !isSp x)
      if j = 0 ∧ rest2 = [] ∧ exact then [.whole]                       -- :73-81 (`i == str_len`)
      else .sub w :: splitWsM isSp exact len (maxcount - 1) (j + w.length) rest2  -- :82
  else
    let r := rest.dropWhile isSp                                        -- :85-89 (`i < str_len`, skip)
    if r = [] then [] else [.sub r]                                     -- :90-91
termination_by rest.length
decreasing_by
  have h1 := StrSearch.dropWhile_length_le (fun x => !isSp x) cs
  have h2 := StrSearch.dropWhile_length_le isSp rest
  rw [h] at h2; simp at h2; omega

/-- `STRINGLIB(rsplit_whitespace)`, split.h:193-240: the same scan from the right on the
reversed characters (`j == str_len - 1 && i < 0` at :213 is the piece covering everything), the
pieces collected right to left and then `PyList_Reverse` (:233). -/
def rsplitWsM (isSp : Nat → Bool) (exact : Bool) (maxcount : Int) (s : Str) : List Piece :=
  ((splitWsM isSp exact s.length maxcount 0 s.reverse).map fun p => match p with
    | .whole => .whole
    | .sub u => .sub u.reverse).reverse

/-- The pieces of `split_char`/`split` or `rsplit_char`/`rsplit` (the loops build `pcs`, in list
order), then the `count == 0 && STRINGLIB_CHECK_EXACT(str_obj)` test (split.h:126, :174, :266,
:315): no piece added by the loop means the one left is `str_obj` itself. -/
def withWhole (exact : Bool) (pcs : List Str) : List Piece :=
  if pcs.length = 1 ∧ exact then [.whole] else pcs.map .sub

/-- `STRINGLIB(split)`, split.h:145-190, with `split_char` (:102-142) for a one-character
separator. -/
def stringlibSplitM (exact : Bool) (s sep : Str) (maxcount : Int) : Py (List Piece) :=
  if sep.length = 0 then .error (.valueError "empty separator")         -- :153-156
  else if sep.length = 1 then
    .ok (withWhole exact (StrSearch.splitChar (sep.getD 0 0) maxcount s))  -- :157-158, :114-135
  else .ok (withWhole exact (StrSearch.splitLoop sep maxcount s))       -- :164-183

/-- `STRINGLIB(rsplit)`, split.h:287-333, with `rsplit_char` (:243-284); `PyList_Reverse` at
:277, :326. -/
def stringlibRSplitM (exact : Bool) (s sep : Str) (maxcount : Int) : Py (List Piece) :=
  if sep.length = 0 then .error (.valueError "empty separator")         -- :295-298
  else if sep.length = 1 then
    .ok (withWhole exact (StrSearch.rsplitCharLoop (sep.getD 0 0) maxcount s)).reverse  -- :299-300, :255-275, :277
  else .ok (withWhole exact (StrSearch.rsplitLoop sep maxcount s)).reverse  -- :306-324, :326

/-- The default `maxcount` of a whitespace split, `(len1 - 1) / 2 + 1` in C division
(:10347-10349, :10440-10442). -/
def wsMaxcount (len : Nat) (maxcount : Int) : Int :=
  if maxcount < 0 then Int.tdiv ((len : Int) - 1) 2 + 1 else maxcount

/-- The default `maxcount` with a separator (:10379-10384, :10471-10476): `len1 / len2 + 1`,
`0` for an empty separator, and `len1` if the sum overflowed (it cannot: `len1 < PY_SSIZE_T_MAX`). -/
def sepMaxcount (len1 len2 : Nat) (maxcount : Int) : Int :=
  if maxcount < 0 then
    let m : Int := if len2 = 0 then 0 else (len1 / len2 : Nat) + 1
    if m < 0 then len1 else m
  else maxcount

/-- `split(self, substring, maxcount)`, :10335-10424 (`substring` `none` for `NULL`), or `rsplit`
(:10427-10516) for `rev`. -/
def splitCore (rev : Bool) (sid : Nat) (stp : String) (s : Str) (sep : Option Str)
    (maxcount : Int) : Py (List TRes) := do
  let exact := stp == "str"
  match sep with
  | Option.none =>
    let mc := wsMaxcount s.length maxcount                              -- :10347-10349, :10440-10442
    let ps := if rev then rsplitWsM isSpace exact mc s                  -- :10443-10467
      else splitWsM isSpace exact s.length mc 0 s                       -- :10350-10374
    return pieceObjs sid ps
  | some t =>
    let mc := sepMaxcount s.length t.length maxcount                    -- :10377-10384, :10469-10476
    if (canonicalKind s).width < (canonicalKind t).width ∨ s.length < t.length then
      return [.same sid]                                                -- :10385-10391, :10477-10483
    -- :10392-10398 `unicode_askind` widens `sep` (values kept); :10400-10419, :10492-10511
    let ps ← if rev then stringlibRSplitM exact s t mc
      else stringlibSplitM exact s t mc
    return pieceObjs sid ps

/-- `split(self, substring, maxcount)`, :10335-10424. -/
def splitU := splitCore false
/-- `rsplit(self, substring, maxcount)`, :10427-10516. -/
def rsplitU := splitCore true

/-- `ensure_unicode` (unicodeobject.c:105, `_PyUnicode_EnsureUnicode`,
Include/internal/pycore_unicodeobject.h:96-105) of `sep` unless it is
`NULL` (`none`). -/
def ensureSep : Option CObj → Py (Option Str)
  | Option.none => .ok Option.none
  | some o => do return some (← ensureUnicodeC o)

/-- `PyUnicode_Split(s, sep, maxsplit)` (:12868-12874), or `PyUnicode_RSplit` (:13063-13069) for
`rev`. -/
def pyUnicodeSplitCore (rev : Bool) (s : CObj) (sep : Option CObj) (maxsplit : Int) :
    Py (List TRes) := do
  let _ ← ensureUnicodeC s                                              -- :12870, :13065
  let t ← ensureSep sep                                                 -- :12870, :13065
  match s with                                                          -- :12873, :13068
  | .str sid stp v => splitCore rev sid stp v t maxsplit
  | .other .. => .error (.typeError "unreachable")

def pyUnicodeSplit := pyUnicodeSplitCore false
def pyUnicodeRSplit := pyUnicodeSplitCore true

/-- `str.split(sep=None, maxsplit=-1)` (or `str.rsplit` for `rev`): the clinic wrapper
(clinic/unicodeobject.c.h:1264-1331, :1390-1457; `maxsplit` by `_PyNumber_Index` and
`PyLong_AsSsize_t`, :1314-1325, :1440-1451) and `unicode_split_impl` (:12901-12913) or
`unicode_rsplit_impl` (:13081-13093): `None` splits on whitespace, a `str` (any subclass) by itself, anything else is a
`TypeError` with `%.100s` of its type name. -/
def unicodeSplitCore (rev : Bool) (sid : Nat) (stp : String) (s : Str) (sep : MArg)
    (maxsplit : Option Arg) : Py (List TRes) := do
  let m ← match maxsplit with
    | Option.none => pure (-1)
    | some a => argSsizeObj a
  match sep with
  | .none => splitCore rev sid stp s Option.none m                     -- :12904-12905, :13084-13085
  | .str _ _ t => splitCore rev sid stp s (some t) m                    -- :12906-12907, :13086-13087
  | .other tp => throw (.typeError s!"must be str or None, not {tpCut 100 tp}")  -- :12909-12912, :13089-13092

def unicodeSplit := unicodeSplitCore false
def unicodeRSplit := unicodeSplitCore true

/-! ## `splitlines` -/

/-- `ascii_linebreak`, :436-461: LF, VT, FF, CR and the three separators U+001C-U+001E. -/
def asciiLinebreak : List Nat := [10, 11, 12, 13, 28, 29, 30]

/-- The characters `_init_global_state` puts in `bloom_linebreak` (:14145-14158): LF, CR, the
three separators U+001C-U+001E, NEL, LS and PS (not VT and FF, which are below 128). -/
def bloomChars : List Nat := [10, 13, 28, 29, 30, 0x85, 0x2028, 0x2029]

/-- `BLOOM(bloom_linebreak, ch)`, :913, :915: the bit `ch & 63` (`BLOOM_WIDTH` 64, an `unsigned long`)
of the mask `make_bloom_mask` (:921-957) sets from `bloomChars`. -/
def bloom (ch : Nat) : Bool := (bloomChars.map (· % 64)).contains (ch % 64)

/-- `BLOOM_LINEBREAK(ch)`, :917-919, the `STRINGLIB_ISLINEBREAK` of all four instantiations
(asciilib.h:15, ucs1lib.h:15, ucs2lib.h:15, ucs4lib.h:15). -/
def bloomLinebreak (ch : Nat) : Bool :=
  if ch < 128 then asciiLinebreak.contains ch else bloom ch && isLinebreak ch

/-- `STRINGLIB(splitlines)`, split.h:336-389, from position `j` (`rest = str + j`). -/
def splitlinesM (exact keepends : Bool) (len : Nat) (j : Nat) (rest : Str) : List Piece :=
  if h : rest = [] then []                                              -- :356 `i < str_len`
  else
    let lb := StrSearch.lineBreak bloomLinebreak keepends rest          -- :360-372 (eol, i)
    if j = 0 ∧ lb.1.length = len ∧ exact then [.whole]                  -- :374-379 (`eol == str_len`)
    else .sub lb.1 :: splitlinesM exact keepends len (j + (rest.length - lb.2.length)) lb.2  -- :381-382
termination_by rest.length
decreasing_by exact StrSearch.lineBreak_snd_len bloomLinebreak keepends h

/-- `PyUnicode_Splitlines(string, keepends)`, :10300-10332, on a `str`. -/
def splitlinesCore (sid : Nat) (stp : String) (s : Str) (keepends : Bool) : List TRes :=
  pieceObjs sid (splitlinesM (stp == "str") keepends s.length 0 s)    -- :10307-10330

/-- `PyUnicode_Splitlines(string, keepends)`, :10300-10332. -/
def pyUnicodeSplitlines (string : CObj) (keepends : Int) : Py (List TRes) := do
  let _ ← ensureUnicodeC string                                         -- :10304-10305
  match string with
  | .str sid stp s => return splitlinesCore sid stp s (keepends != 0)   -- `if (keepends)`, split.h:370
  | .other .. => .error (.typeError "unreachable")

/-- `str.splitlines(keepends=False)`: the clinic wrapper (clinic/unicodeobject.c.h:1474-1526;
`keepends = PyObject_IsTrue(arg)`, :1517-1520, whose outcome, a `__bool__`/`__len__` that answers or
raises, is `truth`) and `unicode_splitlines_impl` (:13108-13112). -/
def unicodeSplitlines (sid : Nat) (stp : String) (s : Str) (truth : Option (Py Bool)) :
    Py (List TRes) := do
  let k ← match truth with                                              -- clinic :1507, :1514-1520
    | Option.none => pure false
    | some r => r
  return splitlinesCore sid stp s k                                     -- :13111

end PyLean.UnicodeObj.Jrs

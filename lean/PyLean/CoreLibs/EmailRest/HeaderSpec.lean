import PyLean.CoreLibs.EmailRest.Header

/-! What the functions of header.py do: every step in its order, and the outcome. Each statement holds for only one function. -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.EmailRest

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Lg (orV)
open PyLean.TextLibs.Op (over over_is Over fmt join oneOf OneOf oneOf_is)
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (raise tryX Tries tries_congr cs)

section
variable {U O : Type} (W : World U O)

/-- `a and m` as a value -/
abbrev AndV (h : O → U → Prop) (a : O) (m : U → (O → U → Prop) → Prop) (s : U) (k : O → U → Prop) : Prop := Go h (W.truth a) s fun b s => if b = true then m s k else k a s
/-- Is it None, or equal to None or `us-ascii`? -/
def NoCharset (h : O → U → Prop) (x : O) (s : U) (k : Bool → U → Prop) : Prop :=
  if W.isNone x = true then k true s else Go h (W.test "_ == _" [x, W.none]) s fun b s => if b = true then k true s else Go h (W.test "_ == _" [x, W.s "us-ascii"]) s k
theorem noCharset_is {h : O → U → Prop} {x : O} {s : U} {k : Bool → U → Prop} : Tries (noCharset W x s) k h ↔ NoCharset W h x s k := by unfold noCharset NoCharset; push []

/-- One part of a line and the encoded word after it. The end if no parts are left. The next part goes to the words, unless it is false, as unencoded; the first part of the line loses the white space at its left before. Then, if parts are left, the next three are charset, encoding, both lower-case, and the encoded text of a word. -/
def LinePartIs (h : O → U → Prop) (parts : O) (v : Bool × List (O × O × O)) (s : U) (k : (Bool × List (O × O × O)) ⊕ List (O × O × O) → U → Prop) : Prop :=
  after b := W.truth parts; if b = false then gives (.inr v.2) else
  let put' (u : O) (s : U) : Prop :=
    after c := W.truth u; let words := if c = true then v.2 ++ [(u, W.none, W.none)] else v.2
    after b := W.truth parts; if b = true then
      after x := W.call "_.pop(_)" [parts, W.int 0]; after c := W.call "_.lower()" [x]; after x := W.call "_.pop(_)" [parts, W.int 0]; after e := W.call "_.lower()" [x]; after x := W.call "_.pop(_)" [parts, W.int 0]; gives (.inl (false, words ++ [(x, e, c)]))
    else gives (.inl (false, words))
  after u := W.call "_.pop(_)" [parts, W.int 0]; if v.1 = true then after u := W.call "_.lstrip()" [u]; put' u s else put' u s
theorem linePart_is {h : O → U → Prop} {p : O} {v : Bool × List (O × O × O)} {s : U} {k : (Bool × List (O × O × O)) ⊕ List (O × O × O) → U → Prop} : Tries (linePart W p v s) k h ↔ LinePartIs W h p v s k := by
  part_e linePart LinePartIs []
/-- Word `n` and the one two before it are encoded, that is, have an encoding that is not false, and the text between is only white space: then that one is to be dropped. -/
def BlankIs (h : O → U → Prop) (words : List (O × O × O)) (drop : List Nat) (n : Nat) (s : U) (k : List Nat → U → Prop) : Prop :=
  match words[n]?, words[n - 1]?, words[n - 2]? with
  | some w, some b, some a =>
    if n ≤ 1 then gives drop else after x := W.truth w.2.1; if x = false then gives drop else after x := W.truth a.2.1; if x = false then gives drop else
    ask x := "_.isspace()" [b.1]; if x = true then gives (drop ++ [n - 1]) else gives drop
  | _, _, _ => gives drop
theorem blank_is {h : O → U → Prop} {w : List (O × O × O)} {d : List Nat} {n : Nat} {s : U} {k : List Nat → U → Prop} : Tries (blankBefore W w d n s) k h ↔ BlankIs W h w d n s k := by
  unfold blankBefore BlankIs
  generalize w[n]? = x; generalize w[n - 1]? = y; generalize w[n - 2]? = z
  rcases x with _ | x <;> rcases y with _ | y <;> rcases z with _ | z <;> push []
/-- A word without an encoding stays; `q` goes through quoprimime's `header_decode`; `b` gets `=` until its length is a multiple of 4 and goes through base64mime's `decode`, whose `binascii.Error` is a HeaderParseError; any other encoding is an AssertionError. -/
def DecodeOneIs (h : O → U → Prop) (l : List (O × O)) (w : O × O × O) (s : U) (k : List (O × O) → U → Prop) : Prop :=
  if W.isNone w.2.1 = true then gives (l ++ [(w.1, w.2.2)]) else
  after b := W.test "_ == _" [w.2.1, W.s "q"]; if b = true then after x := W.call "email.quoprimime.header_decode(_)" [w.1]; gives (l ++ [(x, w.2.2)]) else
  after b := W.test "_ == _" [w.2.1, W.s "b"]; if b = true then
    let dec (x : O) (s : U) : Prop := after y := W.call "email.base64mime.decode(_)" [x] except "binascii.Error" as e => raises "HeaderParseError" (cs "Base64 decoding error"); gives (l ++ [(y, w.2.2)])
    after n := W.num "len(_)" [w.1]; if n % 4 ≠ 0 then after p := W.call "_[:_]" [W.s "===", W.int (4 - n % 4)]; after x := W.call "_ += _" [w.1, p]; dec x s else dec w.1 s
  else after x := W.call "_ + _" [W.s "Unexpected encoding: ", w.2.1]; h (W.exc "AssertionError" [x]) s
theorem decodeOne_is {h : O → U → Prop} {l : List (O × O)} {w : O × O × O} {s : U} {k : List (O × O) → U → Prop} : Tries (decodeOne W l w s) k h ↔ DecodeOneIs W h l w s k := by part_e decodeOne DecodeOneIs []
/-- A str is made bytes by `raw-unicode-escape`. The first word begins a run; a word with another charset ends the run, which is put into the result, and begins the next one; a word of the same charset is added to the run, after a blank if the charset is None. -/
def CollapseIs (h : O → U → Prop) (v : List O × O × O) (p : O × O) (s : U) (k : List O × O × O → U → Prop) : Prop :=
  let go (w : O) (s : U) : Prop :=
    if W.isNone v.2.1 = true then gives (v.1, w, p.2) else
    after b := W.test "_ != _" [p.2, v.2.2]; if b = true then gives (v.1 ++ [W.tup [v.2.1, v.2.2]], w, p.2) else
    if W.isNone v.2.2 = true then after x := W.call "_ + _" [W.glob "b' '", w]; after y := W.call "_ += _" [v.2.1, x]; gives (v.1, y, v.2.2) else after y := W.call "_ += _" [v.2.1, w]; gives (v.1, y, v.2.2)
  after b := W.test "isinstance(_, str)" [p.1]; if b = true then after w := W.call "bytes(_, _)" [p.1, W.s "raw-unicode-escape"]; go w s else go p.1 s
theorem collapse_is {h : O → U → Prop} {v : List O × O × O} {p : O × O} {s : U} {k : List O × O × O → U → Prop} : Tries (collapseOne W v p s) k h ↔ CollapseIs W h v p s k := by part_e collapseOne CollapseIs []
/-- For an object with `_chunks`: the list of each text, encoded by `_encode` with the name of its charset, and that name. If `ecre` finds no encoded word: a list of one pair, the header itself and None. Else, for each line of `splitlines()`, `ecre.split` gives parts: unencoded text, charset, encoding and encoded text in turn. Unencoded text that is empty is left out; the first of a line loses the white space at its left; charset and encoding are made lower-case. Then unencoded words of only white space between two encoded ones are dropped. Each word is decoded, by q or b, where missing `=` of b are added and a `binascii.Error` is a HeaderParseError. All str are made bytes by raw-unicode-escape. Neighbours of the same charset are put together, with a blank between if the charset is None. The result is the list of pairs of bytes and charset, never empty. -/
def DecodeHeaderIs (n : Nat) (header : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after b := W.test "hasattr(_, '_chunks')" [header]; if b = true then
    after l := W.attr "_chunks" header
    ; OverP W h n l [] (fun l p s k => after t := W.text p.2; after e := W.call "_charset._encode(_, _)" [p.1, W.str t]; after t := W.text p.2; gives (l ++ [W.tup [e, W.str t]])) s fun l s => gives (W.lst l)
  else ask b := "ecre.search(_)" [header]; if b = false then gives (W.lst [W.tup [header, W.none]]) else
  after l := W.call "_.splitlines()" [header];
  Over W h n l [] (fun words line s k => after p := W.call "ecre.split(_)" [line]; While W h (LinePartIs W h p) n (true, words) s k) s fun words s =>
  Each (BlankIs W h words) (List.range words.length) [] s fun drop s =>
  Each (DecodeOneIs W h) ((words.zipIdx.filter fun x => !drop.contains x.2).map (·.1)) [] s fun l s =>
  Each (CollapseIs W h) l ([], W.none, W.none) s fun v s => gives (W.lst (v.1 ++ [W.tup [v.2.1, v.2.2]]))
theorem decodeHeader_only (n : Nat) : Only (fun a s R => DecodeHeaderIs W n a s (Ret R) (Err R)) (decodeHeader W n) := by same_e decodeHeader DecodeHeaderIs [linePart_is, blank_is, decodeOne_is, collapse_is]
/-- A Charset stays, anything else goes to `Charset`. -/
def AsCharsetIs (h : O → U → Prop) (c : O) (s : U) (k : O → U → Prop) : Prop := after b := W.test "isinstance(_, Charset)" [c]; if b = true then gives c else Go h (W.call "Charset(_)" [c]) s k
theorem asCharset_is {h : O → U → Prop} {c : O} {s : U} {k : O → U → Prop} : Tries (asCharset W c s) k h ↔ AsCharsetIs W h c s k := by part_e asCharset AsCharsetIs []
/-- `Header` with `maxlinelen`, `header_name` and `continuation_ws`, None, None and a blank if left out, all passed on as they are. For each pair of the sequence, in order: a charset that is neither None nor a Charset is made one, and `append` gets the text and the charset. The result is the Header. -/
def MakeHeaderIs (n : Nat) (a : O × Option O × Option O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after x := W.call "Header(maxlinelen=_, header_name=_, continuation_ws=_)" [a.2.1.getD W.none, a.2.2.1.getD W.none, a.2.2.2.getD (W.s " ")];
  OverP W h n a.1 () (fun _ p s k => if W.isNone p.2 = true then then! W.call "_.append(_, _)" [x, p.1, p.2]; gives () else AsCharsetIs W h p.2 s fun c s => then! W.call "_.append(_, _)" [x, p.1, c]; gives ()) s fun _ s => gives x
theorem makeHeader_only (n : Nat) : Only (fun a s R => MakeHeaderIs W n a s (Ret R) (Err R)) (makeHeader W n) := by same_e makeHeader MakeHeaderIs [asCharset_is]

/-- A charset that is None or left out is `USASCII`; one that is not a Charset is made one. The attributes are set in this order: `_charset`; `_continuation_ws`, a blank if left out; `_chunks`, a new empty list. A text that is not None goes to `append` with that charset and `errors`, `strict` if left out. Then `_maxlinelen`, 78 for None, and `_headerlen`, 0 without a header name, else its length and 2. A `maxlinelen` of 0 stays 0. -/
def HeaderInitIs (a : HeaderArgs O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let rest (s : U) : Prop :=
    let m := a.maxlinelen.getD W.none
    let name := a.headerName.getD W.none
    put "_maxlinelen" a.self (if W.isNone m = true then W.int 78 else m); if W.isNone name = true then put "_headerlen" a.self (W.int 0); gives () else after n := W.num "len(_)" [name]; put "_headerlen" a.self (W.int (n + 2)); gives ()
  let go (c : O) (s : U) : Prop :=
    put "_charset" a.self c; put "_continuation_ws" a.self (a.ws.getD (W.s " ")); put "_chunks" a.self (W.lst []);
    if W.isNone (a.s.getD W.none) = false then then! W.call "_.append(_, _, _)" [a.self, a.s.getD W.none, c, a.errors.getD (W.s "strict")]; rest s else rest s
  if W.isNone (a.charset.getD W.none) = true then go (W.glob "USASCII") s else AsCharsetIs W h (a.charset.getD W.none) s go
theorem headerInit_only : Only (fun a s R => HeaderInitIs W a s (Ret R) (Err R)) (headerInit W) := by
  same_e headerInit HeaderInitIs [asCharset_is]
/-- The text itself if it is false, else what `_nonctext` says of its item `i` -/
def EdgeIs (h : O → U → Prop) (self string : O) (i : Int) (s : U) (k : O → U → Prop) : Prop :=
  after b := W.truth string; if b = true then after c := W.call "_[_]" [string, W.int i]; Go h (W.call "_._nonctext(_)" [self, c]) s k else gives string
theorem edge_is {h : O → U → Prop} {x y : O} {i : Int} {s : U} {k : O → U → Prop} : Tries (edgeSpace W x y i s) k h ↔ EdgeIs W h x y i s k := by part_e edgeSpace EdgeIs [andV]
/-- One chunk of the text of a header. A text of `unknown-8bit` is encoded by ascii with surrogateescape and decoded by ascii with `replace`. For each chunk but the first, a blank goes before it if the charset changes between none or `us-ascii` and another one, unless there is one already: at the beginning of this text if it is the one without a charset, else at the end of the one before. -/
def StrChunkIs (h : O → U → Prop) (self : O) (v : List O × O × O) (p : O × O) (s : U) (k : List O × O × O → U → Prop) : Prop :=
  let go (t : O) (s : U) : Prop :=
    let fin (u : List O) (next : O) (s : U) : Prop := EdgeIs W h self t (-1) s fun l s => gives (u ++ [t], next, l)
    if v.1.isEmpty = true then fin v.1 p.2 s else
    EdgeIs W h self t 0 s fun sp s => NoCharset W h v.2.1 s fun b s =>
    if b = false then NoCharset W h p.2 s fun b s => if b = false then fin v.1 p.2 s else after b := W.truth sp; if b = true then fin v.1 p.2 s else fin (v.1 ++ [W.s " "]) W.none s
    else NoCharset W h p.2 s fun b s => if b = true then fin v.1 p.2 s else after b := W.truth v.2.2; if b = true then fin v.1 p.2 s else fin (v.1 ++ [W.s " "]) p.2 s
  after b := W.test "_ == _" [p.2, W.s "unknown-8bit"]; if b = true then after e := W.call "_.encode(_, _)" [p.1, W.s "ascii", W.s "surrogateescape"]; after t := W.call "_.decode(_, _)" [e, W.s "ascii", W.s "replace"]; go t s else go p.1 s
theorem strChunk_is {h : O → U → Prop} {self : O} {v : List O × O × O} {p : O × O} {s : U} {k : List O × O × O → U → Prop} : Tries (strChunk W self v p s) k h ↔ StrChunkIs W h self v p s k := by
  unfold strChunk StrChunkIs; push [ite_true, ite_false, noCharset_is, edge_is]
/-- `_normalize()` is called first, so the chunks change. Then the texts of the chunks, joined, where a text of `unknown-8bit` is encoded by ascii with surrogateescape and decoded by ascii with `replace`; before each text but the first there is a blank if one of it and the one before has a charset other than None and `us-ascii` and the other has not, unless a blank or one of `(`, `)`, `\` is there already, at the edge of the one that has not. -/
def HeaderStrIs (n : Nat) (self : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  then! W.call "_._normalize()" [self]; after l := W.attr "_chunks" self; OverP W h n l ([], W.none, W.none) (StrChunkIs W h self) s fun v s => Go h (W.call "_.join(_)" [W.s "", W.lst v.1]) s k
theorem headerStr_only (n : Nat) : Only (fun a s R => HeaderStrIs W n a s (Ret R) (Err R)) (headerStr W n) := by same_e headerStr HeaderStrIs [strChunk_is]
/-- What `other == str(self)` gives, with the other at the left -/
def HeaderEqIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := after t := W.text a.1; Go h (W.call "_ == _" [a.2, W.str t]) s k
theorem headerEq_only : Only (fun a s R => HeaderEqIs W a s (Ret R) (Err R)) (headerEq W) := by same_e headerEq HeaderEqIs []
/-- A charset that is None or left out is `_charset`; one that is not a Charset is made one. Anything but a str is decoded by the `input_codec` of the charset, `us-ascii` if that is false, with `errors`; for `unknown-8bit` by us-ascii with surrogateescape. Then the text is encoded with the `output_codec`, `us-ascii` if that is false, and `errors`, only as a test, unless the codec is `unknown-8bit`: a UnicodeEncodeError goes on if the codec is not `us-ascii`, and else the charset becomes `UTF8`. The pair of text and charset goes to the end of `_chunks`; nothing is stored if anything is raised. -/
def HeaderAppendIs (a : O × O × Option O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let errors := a.2.2.2.getD (W.s "strict")
  let store (t c : O) (s : U) : Prop := after l := W.attr "_chunks" a.1; then! W.call "_.append(_)" [l, W.tup [t, c]]; gives ()
  let by_ (c t o : O) (s : U) : Prop :=
    after b := W.test "_ != _" [o, W.s "unknown-8bit"]; if b = false then store t c s else
    after u := W.call "_.encode(_, _)" [t, o, errors] except "UnicodeEncodeError" as e => (after b := W.test "_ != _" [o, W.s "us-ascii"]; if b = true then h e s else store t (W.glob "UTF8") s); store t c s
  let test (c t : O) (s : U) : Prop := after o := W.attr "output_codec" c; after b := W.truth o; if b = true then by_ c t o s else by_ c t (W.s "us-ascii") s
  let dec (c i : O) (s : U) : Prop :=
    after b := W.test "_ == _" [i, W.s "unknown-8bit"]; if b = true then after t := W.call "_.decode(_, _)" [a.2.1, W.s "us-ascii", W.s "surrogateescape"]; test c t s else after t := W.call "_.decode(_, _)" [a.2.1, i, errors]; test c t s
  let go (c : O) (s : U) : Prop :=
    after b := W.test "isinstance(_, str)" [a.2.1]; if b = true then test c a.2.1 s else
    after i := W.attr "input_codec" c; after b := W.truth i; if b = true then dec c i s else dec c (W.s "us-ascii") s
  if W.isNone (a.2.2.1.getD W.none) = true then after c := W.attr "_charset" a.1; go c s else AsCharsetIs W h (a.2.2.1.getD W.none) s go
theorem headerAppend_only : Only (fun a s R => HeaderAppendIs W a s (Ret R) (Err R)) (headerAppend W) := by
  same_e headerAppend HeaderAppendIs [asCharset_is]
/-- What `isspace()` gives if that is true, else whether the text is equal to `(`, `)` or `\`. The Header is not looked at. -/
def NonctextIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after x := W.call "_.isspace()" [a.2]; after b := W.truth x; if b = true then gives x else OneOf W h a.2 ["(", ")", "\\"] s fun b s => gives (W.bool b)
theorem nonctext_only : Only (fun a s R => NonctextIs W a s (Ret R) (Err R)) (nonctext W) := by same_e nonctext NonctextIs [oneOf_is]
/-- One chunk of `encode`. Before each chunk but the first a transition is added if one of it and the one before has a charset other than None and `us-ascii`, unless there is white space where the one without a charset meets the other; between two that both have one always. Then its lines are fed: the first with no white space before it, an empty text if there is no line; and each later one after `newline()`, with `_continuation_ws` and a blank and the line without its white space at the left, if the charset has a header encoding, and else with its own white space and the rest of it. After more than one line, `newline()`. -/
def EncodeChunkIs (n : Nat) (h : O → U → Prop) (self fm : O) (v : O × O × O) (p : O × O) (s : U) (k : O × O × O → U → Prop) : Prop :=
  let feedAll (s : U) : Prop :=
    EdgeIs W h self p.1 (-1) s fun sp s => after l := W.call "_.splitlines()" [p.1]
    ; let later (s : U) : Prop :=
      after r := W.call "_[_:]" [l, W.int 1]
      ; Over W h n r () (fun _ x s k => then! W.call "_.newline()" [fm]; after e := W.attr "header_encoding" p.2;
          if W.isNone e = false then after w := W.attr "_continuation_ws" self; after y := W.call "_.lstrip()" [x]; after y := W.call "_ + _" [W.s " ", y]; then! W.call "_.feed(_, _, _)" [fm, w, y, p.2]; gives ()
          else after y := W.call "_.lstrip()" [x]; after a := W.num "len(_)" [x]; after b := W.num "len(_)" [y]; after w := W.call "_[:_]" [x, W.int (a - b)]; then! W.call "_.feed(_, _, _)" [fm, w, y, p.2]; gives ()) s fun _ s =>
        after m := W.num "len(_)" [l]; if m > 1 then then! W.call "_.newline()" [fm]; gives (p.2, W.bool false, sp) else gives (p.2, W.bool false, sp)
    after b := W.truth l; if b = true then after x := W.call "_[_]" [l, W.int 0]; then! W.call "_.feed(_, _, _)" [fm, W.s "", x, p.2]; later s else then! W.call "_.feed(_, _, _)" [fm, W.s "", W.s "", p.2]; later s
  if W.isNone v.2.1 = false then
    EdgeIs W h self p.1 0 s fun sp s => NoCharset W h v.1 s fun b s =>
    if b = false then after b := W.truth sp; if b = false then then! W.call "_.add_transition()" [fm]; feedAll s else NoCharset W h p.2 s fun b s => if b = false then then! W.call "_.add_transition()" [fm]; feedAll s else feedAll s
    else NoCharset W h p.2 s fun b s => if b = false then after b := W.truth v.2.2; if b = false then then! W.call "_.add_transition()" [fm]; feedAll s else feedAll s else feedAll s
  else feedAll s
theorem encodeChunk_is {n : Nat} {h : O → U → Prop} {self fm : O} {v : O × O × O} {p : O × O} {s : U} {k : O × O × O → U → Prop} : Tries (encodeChunk W n self fm v p s) k h ↔ EncodeChunkIs W n h self fm v p s k := by
  part_e encodeChunk EncodeChunkIs [noCharset_is, edge_is, laterLine]
/-- `_normalize()` is called first. The line length is `maxlinelen`, `_maxlinelen` if it is None or left out, and 1000000 if that is equal to 0. A `_ValueFormatter` is made of `_headerlen`, that length, `_continuation_ws` and `splitchars`, `;, ` and a tab if left out. Every chunk is given to it, with a transition between chunks where a blank is needed; a transition at the end if there are chunks. The value is `_str` of the formatter with `linesep`, a line feed if left out. If `_embedded_header` is found in it, a HeaderParseError with the repr of the value is raised, and else it is the result. -/
def HeaderEncode2Is (n : Nat) (a : O × Option O × Option O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  let go (m : O) (s : U) : Prop :=
    after z := W.test "_ == _" [m, W.int 0]; let m := if z = true then W.int 1000000 else m
    after l := W.attr "_headerlen" a.1; after w := W.attr "_continuation_ws" a.1; after fm := W.call "_ValueFormatter(_, _, _, _)" [l, m, w, a.2.1.getD (W.s ";, \t")]; after c := W.attr "_chunks" a.1
    ; let fin (s : U) : Prop :=
        after v := W.call "_._str(_)" [fm, a.2.2.2.getD (W.s "\n")]; ask b := "_embedded_header.search(_)" [v];
        if b = true then after x := W.call "_.format(_)" [W.s "header value appears to contain an embedded header: {!r}", v]; h (W.exc "HeaderParseError" [x]) s else gives v
      OverP W h n c (W.none, W.none, W.none) (EncodeChunkIs W n h a.1 fm) s fun _ s =>
        after c := W.attr "_chunks" a.1; after b := W.truth c; if b = true then then! W.call "_.add_transition()" [fm]; fin s else fin s
  then! W.call "_._normalize()" [a.1]; if W.isNone (a.2.2.1.getD W.none) = true then after m := W.attr "_maxlinelen" a.1; go m s else go (a.2.2.1.getD W.none) s
theorem headerEncode2_only (n : Nat) : Only (fun a s R => HeaderEncode2Is W n a s (Ret R) (Err R)) (headerEncode2 W n) := by same_e headerEncode2 HeaderEncode2Is [encodeChunk_is]
/-- `_chunks` becomes a new list. Neighbours whose charsets are equal are one chunk, their texts joined with a blank between; its charset is that of the first one. If the first charset is equal to None, its run is lost where another charset begins. -/
def NormalizeIs (n : Nat) (self : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  after c := W.attr "_chunks" self
  ; OverP W h n c (([], W.none, []) : List O × O × List O) (fun v p s k =>
      after b := W.test "_ == _" [p.2, v.2.1]; if b = true then gives (v.1, v.2.1, v.2.2 ++ [p.1]) else
      if W.isNone v.2.1 = true then gives (v.1, p.2, [p.1]) else after t := W.call "_.join(_)" [W.s " ", W.lst v.2.2]; gives (v.1 ++ [W.tup [t, v.2.1]], p.2, [p.1])) s fun v s =>
    if v.2.2.isEmpty = true then put "_chunks" self (W.lst v.1); gives () else after t := W.call "_.join(_)" [W.s " ", W.lst v.2.2]; put "_chunks" self (W.lst (v.1 ++ [W.tup [t, v.2.1]])); gives ()
theorem normalize_only (n : Nat) : Only (fun a s R => NormalizeIs W n a s (Ret R) (Err R)) (normalize W n) := by same_e normalize NormalizeIs [normalizeChunk]

/-- The attributes in this order: `_maxlen`, `_continuation_ws`, `_continuation_ws_len`, its length, `_splitchars`, `_lines`, a new empty list, and `_current_line`, an `_Accumulator` of `headerlen`. -/
def FormatterInitIs (a : O × O × O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  put "_maxlen" a.1 a.2.2.1; put "_continuation_ws" a.1 a.2.2.2.1; after l := W.num "len(_)" [a.2.2.2.1]; put "_continuation_ws_len" a.1 (W.int l); put "_splitchars" a.1 a.2.2.2.2; put "_lines" a.1 (W.lst []); after c := W.call "_Accumulator(_)" [a.2.1]; put "_current_line" a.1 c; gives ()
theorem formatterInit_only : Only (fun a s R => FormatterInitIs W a s (Ret R) (Err R)) (formatterInit W) := by same_e formatterInit FormatterInitIs []
/-- `newline()`, and then the lines joined with `linesep` -/
def FormatterJoinIs (a : O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := then! W.call "_.newline()" [a.1]; after l := W.attr "_lines" a.1; Go h (W.call "_.join(_)" [a.2, l]) s k
theorem formatterJoin_only : Only (fun a s R => FormatterJoinIs W a s (Ret R) (Err R)) (formatterJoin W) := by same_e formatterJoin FormatterJoinIs []
/-- `_str` with a line feed -/
def FormatterStrIs (self : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := Go h (W.call "_._str(_)" [self, W.s "\n"]) s k
theorem formatterStr_only : Only (fun a s R => FormatterStrIs W a s (Ret R) (Err R)) (formatterStr W) := by same_e formatterStr FormatterStrIs []
/-- The last part of the current line is taken off, and put back unless it is equal to a transition, a blank and an empty text. If the line has a length above 0, its text goes to the end of the last line if it is only white space and there are lines, and is a new line if not. In any case the current line is reset, which makes its initial size 0. -/
def NewlineIs (self : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let fin (s : U) : Prop := after c := W.attr "_current_line" self; then! W.call "_.reset()" [c]; gives ()
  let own (s : U) : Prop := after l := W.attr "_lines" self; after c := W.attr "_current_line" self; after t := W.text c; then! W.call "_.append(_)" [l, W.str t]; fin s
  let rest (s : U) : Prop :=
    after c := W.attr "_current_line" self; after n := W.num "len(_)" [c]; if n > 0 then
      after c := W.attr "_current_line" self; ask b := "_.is_onlyws()" [c]; if b = true then
        after l := W.attr "_lines" self; after b := W.truth l; if b = true then
          after l := W.attr "_lines" self; after x := W.call "_[_]" [l, W.int (-1)]; after c := W.attr "_current_line" self; after t := W.text c; after y := W.call "_ += _" [x, W.str t]; then! W.call "_[_] = _" [l, W.int (-1), y]; fin s
        else own s
      else own s
    else fin s
  after c := W.attr "_current_line" self; after e := W.call "_.pop()" [c]; after b := W.test "_ != _" [e, W.tup [W.s " ", W.s ""]];
  if b = true then after c := W.attr "_current_line" self; then! W.call "_.push(*_)" [c, e]; rest s else rest s
theorem newline_only : Only (fun a s R => NewlineIs W a s (Ret R) (Err R)) (newline W) := by same_e newline NewlineIs [cur, curText]
/-- A blank as white space with an empty text is pushed on the current line. -/
def AddTransitionIs (self : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := after c := W.attr "_current_line" self; then! W.call "_.push(_, _)" [c, W.s " ", W.s ""]; gives ()
theorem addTransition_only : Only (fun a s R => AddTransitionIs W a s (Ret R) (Err R)) (addTransition W) := by same_e addTransition AddTransitionIs [cur]
/-- For a charset without a header encoding: `_ascii_split` of white space, text and `_splitchars`. Else `header_encode_lines` of the text with `_maxlengths()` gives lines. Nothing more if there is none. The first is appended to the current line after the white space, unless it is None. Then the last one is taken; nothing more if there is none. `newline()`; the last one goes on the new current line after `_continuation_ws`; and each one between, after `_continuation_ws`, is a line of its own. Only an IndexError of the two `pop` is caught. -/
def FeedIs (n : Nat) (a : O × O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let last (l : O) (s : U) : Prop :=
    after x := W.call "_.pop()" [l] except "IndexError" as e => gives ();
    then! W.call "_.newline()" [a.1]; after c := W.attr "_current_line" a.1; after w := W.attr "_continuation_ws" a.1; then! W.call "_.push(_, _)" [c, w, x];
    Over W h n l () (fun _ x s k => after m := W.attr "_lines" a.1; after w := W.attr "_continuation_ws" a.1; after y := W.call "_ + _" [w, x]; then! W.call "_.append(_)" [m, y]; gives ()) s k
  after e := W.attr "header_encoding" a.2.2.2; if W.isNone e = true then after c := W.attr "_splitchars" a.1; then! W.call "_._ascii_split(_, _, _)" [a.1, a.2.1, a.2.2.1, c]; gives () else
  after m := W.call "_._maxlengths()" [a.1]; after l := W.call "_.header_encode_lines(_, _)" [a.2.2.2, a.2.2.1, m];
  after f := W.call "_.pop(_)" [l, W.int 0] except "IndexError" as e => gives ();
  if W.isNone f = false then then! W.call "_._append_chunk(_, _)" [a.1, a.2.1, f]; last l s else last l s
theorem feed_only (n : Nat) : Only (fun a s R => FeedIs W n a s (Ret R) (Err R)) (feed W n) := by same_e feed FeedIs [cur]
/-- A generator that never ends itself: first `_maxlen` less the length of the current line, then, again and again, `_maxlen` less `_continuation_ws_len`. Each is computed when it is asked for. An exception at a `yield` ends it. -/
def MaxlengthsIs (n : Nat) (self : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  after m := W.attr "_maxlen" self; after c := W.attr "_current_line" self; after l := W.num "len(_)" [c]; after x := W.call "_ - _" [m, W.int l]; then! W.call "yield _" [x];
  While W h (fun (_ : Unit) s k => after m := W.attr "_maxlen" self; after l := W.attr "_continuation_ws_len" self; after x := W.call "_ - _" [m, l]; then! W.call "yield _" [x]; gives (.inl ())) n () s k
theorem maxlengths_only (n : Nat) : Only (fun a s R => MaxlengthsIs W n a s (Ret R) (Err R)) (maxlengths W n) := by same_e maxlengths MaxlengthsIs [cur]
/-- White space and text together are split at each run of blanks and tabs, which are parts too. If the first part is not empty an empty one is put before it, and if it is empty it is taken off, so that white space and text come in turn. `_append_chunk` gets each pair, in order; a last part without a second is left out. `splitchars` is not looked at. -/
def AsciiSplitIs (n : Nat) (a : O × O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let go (p : O) (s : U) : Prop := after it := W.call "iter(_)" [p]; While W h (fun (_ : Unit) s k => NextOr W h it (fun s => gives (.inr ())) (fun w s => NextOr W h it (fun s => gives (.inr ())) (fun t s => then! W.call "_._append_chunk(_, _)" [a.1, w, t]; gives (.inl ())) s) s) n () s k
  after x := W.call "_ + _" [a.2.1, a.2.2.1]; after p := W.call "re.split(_, _)" [W.s "([ \t]+)", x]; after f := W.call "_[_]" [p, W.int 0]; after b := W.truth f;
  if b = true then then! W.call "_[:_] = _" [p, W.int 0, W.lst [W.s ""]]; go p s else then! W.call "_.pop(_)" [p, W.int 0]; go p s
theorem asciiPairs_is {h : O → U → Prop} {self it : O} {n : Nat} {b : Unit} {s : U} {k : Unit → U → Prop} :
    Tries (whileX W (fun _ => do
        match ← W.next it with
        | none => return .inr ()
        | some fws => match ← W.next it with
          | none => return .inr ()
          | some part =>
            do_ W "_._append_chunk(_, _)" [self, fws, part]
            return .inl ()) n b s) k h ↔
      While W h (fun (_ : Unit) s k => NextOr W h it (fun s => gives (.inr ())) (fun w s => NextOr W h it (fun s => gives (.inr ())) (fun t s => then! W.call "_._append_chunk(_, _)" [self, w, t]; gives (.inl ())) s) s) n b s k := by
  symm; apply while_iff; intro b s k
  unfold NextOr; push []
  refine tries_congr (fun x s => ?_) fun _ _ => Iff.rfl
  cases x with
  | none => push []
  | some x =>
    push []; refine tries_congr (fun x s => ?_) fun _ _ => Iff.rfl
    cases x <;> push []
theorem asciiSplit_only (n : Nat) : Only (fun a s R => AsciiSplitIs W n a s (Ret R) (Err R)) (asciiSplit W n) := by
  intro a s R; rw [run_iff]; obtain ⟨self, fws, string, u⟩ := a
  unfold AsciiSplitIs asciiSplit
  push [add, idx]
  refine tries_congr (fun x s => ?_) fun _ _ => Iff.rfl
  refine tries_congr (fun x s => ?_) fun _ _ => Iff.rfl
  refine tries_congr (fun x s => ?_) fun _ _ => Iff.rfl
  refine tries_congr (fun x s => ?_) fun _ _ => Iff.rfl
  split <;> refine tries_congr (fun _ s => ?_) (fun _ _ => Iff.rfl) <;> refine tries_congr (fun it s => ?_) (fun _ _ => Iff.rfl) <;> exact (asciiPairs_is W).symm
/-- Can the line be split before part `i` for `ch`? Yes if `ch.isspace()` and the white space of the part is not empty and begins with `ch`; or if the text of the part before is not empty and ends with `ch`. -/
def SplitHereIs (h : O → U → Prop) (self ch : O) (i : Int) (s : U) (k : Bool → U → Prop) : Prop :=
  let before (s : U) : Prop :=
    after c := W.attr "_current_line" self; after p := W.call "_[_]" [c, W.int (i - 1)]; after t := W.call "_[_]" [p, W.int 1]; after b := W.truth t; if b = true then after x := W.call "_[_]" [t, W.int (-1)]; Go h (W.test "_ == _" [x, ch]) s k else gives false
  ask b := "_.isspace()" [ch]; if b = true then
    after c := W.attr "_current_line" self; after p := W.call "_[_]" [c, W.int i]; after w := W.call "_[_]" [p, W.int 0]; after b := W.truth w; if b = true then after x := W.call "_[_]" [w, W.int 0]; after b := W.test "_ == _" [x, ch]; if b = true then gives true else before s else before s
  else before s
theorem splitHere_is {h : O → U → Prop} {x c : O} {i : Int} {s : U} {k : Bool → U → Prop} : Tries (splitHere W x c i s) k h ↔ SplitHereIs W h x c i s k := by
  part_e splitHere SplitHereIs [cur]
/-- For each of the split characters in their order: the parts from the last one down to number 1; the first place found is the result, none if there is none for any character. -/
def SplitPlaceIs (n : Nat) (h : O → U → Prop) (self : O) (s : U) (k : Option Int → U → Prop) : Prop :=
  after l := W.attr "_splitchars" self; OverE W h n l () (fun _ ch s k => after c := W.attr "_current_line" self; after m := W.num "_.part_count()" [c];
    EachE (fun (_ : Unit) (i : Nat) s k => SplitHereIs W h self ch (m - 1 - i) s fun b s => if b = true then k (.inr (.inr (some (m - 1 - i)))) s else k (.inl ()) s) (fun _ => .inl ()) (List.range (m - 1).toNat) () s k) (fun _ => none) s k
theorem splitPlace_is {n : Nat} {h : O → U → Prop} {x : O} {s : U} {k : Option Int → U → Prop} : Tries (splitPlace W n x s) k h ↔ SplitPlaceIs W n h x s k := by
  part_e splitPlace SplitPlaceIs [cur, splitHere_is]
/-- White space and text are pushed on the current line. Nothing more if its length is not above `_maxlen`. If it is, the place to split it is looked for: for each of `_splitchars` in their order, the last part, but not the first, that begins with that white space, or that comes after a text that ends with that character. If there is one, the parts from there on are taken off, the rest is a new line, and they are the current line. If there is none for any character, the last part is taken off; if `_initial_size` is above 0, which is so only on the first line, `newline()` leaves the header's name alone on its line, and empty white space becomes a blank; and the part is pushed again, so that the line stays too long. -/
def AppendChunkIs (n : Nat) (a : O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  after c := W.attr "_current_line" a.1; then! W.call "_.push(_, _)" [c, a.2.1, a.2.2]; after c := W.attr "_current_line" a.1; after l := W.num "len(_)" [c]; after m := W.attr "_maxlen" a.1; after b := W.test "_ > _" [W.int l, m];
  if b = true then SplitPlaceIs W n h a.1 s fun p s => match p with
    | some i =>
      after c := W.attr "_current_line" a.1; after r := W.call "_.pop_from(_)" [c, W.int i]; after l := W.attr "_lines" a.1; after c := W.attr "_current_line" a.1; after t := W.text c; then! W.call "_.append(_)" [l, W.str t]; after c := W.attr "_current_line" a.1; then! W.call "_.reset(_)" [c, r]; gives ()
    | none =>
      after c := W.attr "_current_line" a.1; after p := W.call "_.pop()" [c]; after p := W.pair p;
      let again (w : O) (s : U) : Prop := after c := W.attr "_current_line" a.1; then! W.call "_.push(_, _)" [c, w, p.2]; gives ()
      after c := W.attr "_current_line" a.1; after i := W.num "._initial_size" [c]; if i > 0 then then! W.call "_.newline()" [a.1]; after b := W.truth p.1; if b = true then again p.1 s else again (W.s " ") s else again p.1 s
  else gives ()
theorem appendChunk_only (n : Nat) : Only (fun a s R => AppendChunkIs W n a s (Ret R) (Err R)) (appendChunk W n) := by
  same_e appendChunk AppendChunkIs [cur, curText, splitPlace_is]
  refine tries_congr (fun x s => ?_) fun _ _ => Iff.rfl
  refine tries_congr (fun x s => ?_) fun _ _ => Iff.rfl
  refine tries_congr (fun x s => ?_) fun _ _ => Iff.rfl
  refine tries_congr (fun x s => ?_) fun _ _ => Iff.rfl
  refine tries_congr (fun x s => ?_) fun _ _ => Iff.rfl
  refine tries_congr (fun b s => ?_) fun _ _ => Iff.rfl
  split
  · have e : ∀ (H : O → U → Prop) (x : O) (k k' : Option Int → U → Prop), (∀ p s, k p s ↔ k' p s) → (SplitPlaceIs W n H x s k ↔ SplitPlaceIs W n H x s k') := fun H x k k' hk => by
      rw [← splitPlace_is, ← splitPlace_is]; exact tries_congr hk fun _ _ => Iff.rfl
    apply e; intro p s
    cases p <;> push []
  · exact Iff.rfl

/-- `_initial_size` is set, 0 if left out, and then the `__init__` of list makes the list empty. -/
def AccInitIs (a : O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := put "_initial_size" a.1 (a.2.getD (W.int 0)); then! W.call "super().__init__()" [a.1]; gives ()
theorem accInit_only : Only (fun a s R => AccInitIs W a s (Ret R) (Err R)) (accInit W) := by same_e accInit AccInitIs []
/-- The pair of white space and text goes to the end. -/
def AccPushIs (a : O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := then! W.call "_.append(_)" [a.1, W.tup [a.2.1, a.2.2]]; gives ()
theorem accPush_only : Only (fun a s R => AccPushIs W a s (Ret R) (Err R)) (accPush W) := by same_e accPush AccPushIs []
/-- The parts from `i` on, 0 if left out, are the result, and are taken off the list. -/
def AccPopFromIs (a : O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after r := W.call "_[_:]" [a.1, a.2.getD (W.int 0)]; then! W.call "_[_:] = _" [a.1, a.2.getD (W.int 0), W.lst []]; gives r
theorem accPopFrom_only : Only (fun a s R => AccPopFromIs W a s (Ret R) (Err R)) (accPopFrom W) := by same_e accPopFrom AccPopFromIs []
/-- Two empty texts if there are no parts, and else what `pop()` of list gives -/
def AccPopIs (self : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after n := W.num "_.part_count()" [self]; if n = 0 then gives (W.tup [W.s "", W.s ""]) else Go h (W.call "super().pop()" [self]) s k
theorem accPop_only : Only (fun a s R => AccPopIs W a s (Ret R) (Err R)) (accPop W) := by same_e accPop AccPopIs []
/-- `_initial_size` and the lengths of white space and text of each part, all added -/
def AccLenIs (n : Nat) (self : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after it := W.call "iter(_)" [self]; after z := W.num "._initial_size" [self]; For W h (fun (t : Int) x s k => after p := W.pair x; after a := W.num "len(_)" [p.1]; after b := W.num "len(_)" [p.2]; gives (t + (a + b))) it n z s fun t s => gives (W.int t)
theorem accLen_only (n : Nat) : Only (fun a s R => AccLenIs W n a s (Ret R) (Err R)) (accLen W n) := by
  intro self s R; rw [run_iff]; unfold accLen AccLenIs; push []
  refine tries_congr (fun it s => ?_) fun _ _ => Iff.rfl
  refine tries_congr (fun z s => ?_) fun _ _ => Iff.rfl
  exact for_iff (fun _ _ _ _ => by push []) _ _ _ _ _
/-- White space and text of each part, joined, and all of these joined, with nothing between -/
def AccStrIs (n : Nat) (self : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  OverP W h n self [] (fun l p s k => after t := W.call "_.join(_)" [W.s "", W.tup [p.1, p.2]]; gives (l ++ [t])) s fun l s => Go h (W.call "_.join(_)" [W.s "", W.lst l]) s k
theorem accStr_only (n : Nat) : Only (fun a s R => AccStrIs W n a s (Ret R) (Err R)) (accStr W n) := by same_e accStr AccStrIs []
/-- All parts are replaced by those that are given, by none for None or if left out; `_initial_size` becomes 0. -/
def AccResetIs (a : O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  then! W.call "_[:] = _" [a.1, if W.isNone (a.2.getD W.none) = true then W.lst [] else a.2.getD W.none]; put "_initial_size" a.1 (W.int 0); gives ()
theorem accReset_only : Only (fun a s R => AccResetIs W a s (Ret R) (Err R)) (accReset W) := by same_e accReset AccResetIs []
/-- False if `_initial_size` is not 0; True if the line is false, that is, has the length 0; else what `isspace()` of its text gives. -/
def AccOnlywsIs (self : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after z := W.num "._initial_size" [self]; if z ≠ 0 then gives (W.bool false) else after b := W.truth self; if b = false then gives (W.bool true) else after t := W.text self; Go h (W.call "_.isspace()" [W.str t]) s k
theorem accOnlyws_only : Only (fun a s R => AccOnlywsIs W a s (Ret R) (Err R)) (accOnlyws W) := by same_e accOnlyws AccOnlywsIs []
/-- The number of parts, by the `__len__` of list, as `len()` is the number of characters -/
def AccCountIs (self : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := Go h (W.call "super().__len__()" [self]) s k
theorem accCount_only : Only (fun a s R => AccCountIs W a s (Ret R) (Err R)) (accCount W) := by same_e accCount AccCountIs []
end
end PyLean.CoreLibs.EmailRest

import PyLean.UnicodeObj.CodecsWrap

/-! Wrong functions for the laws of CodecsWrap.lean, and the statements of the entries -/

namespace PyLean.UnicodeObj.Wrap

open PyLean PyLean.UnicodeObj

theorem wrong {β} {At : Env → Nat → List O → Py β → Prop} {p q : Fn β} (h : ∀ {E n a y}, At E n a y ↔ y = p E n a) (E : Env) (n : Nat) (a : List O) (d : q E n a ≠ p E n a) : ¬Law At q := fun l => d (h.1 (l E n a))
/-- Another list of arguments is seen. -/
def seen {β} (f : List O → List O) (p : Fn β) : Fn β := fun E n a => p E n (f a)
/-- The answer is changed. -/
def turned {α β} (f : α → β) (p : Fn α) : Fn β := fun E n a => (p E n a).map f
def by_ (b : Bytes) : O := { tp := "bytes", buffer := some (.ok b) }
def tx (t : Str) : O := { tp := "str", text := some t, decMap := .str t }
def no : O := { tp := "NoneType", isNone := true, truth := .ok false }
def yes : O := { tp := "bool", index := some (.ok 1) }
def false_ : O := { tp := "bool", index := some (.ok 0), truth := .ok false }
def int (i : Int) : O := { tp := "int", index := some (.ok i), truth := .ok (i ≠ 0) }
/-- errors is not looked at. -/
def noErrors (a : List O) : List O := match a with | d :: _ :: r => d :: no :: r | a => a
/-- final has the other default. -/
def finalIs (o : O) (a : List O) : List O := match a with | [d] => [d, no, o] | [d, e] => [d, e, o] | a => a
def W : Env := {}


theorem utf7Dec_here : Law Utf7DecAt utf7Dec := fun _ _ _ => utf7Dec_iff.2 rfl
/-- final is true when it is left out. -/
theorem utf7Dec_wrong1 : ¬Law Utf7DecAt (seen (finalIs yes) utf7Dec) := wrong utf7Dec_iff W 40 [by_ [43, 65]] (by decide +kernel)
/-- A piece at the end that was not used is counted. -/
theorem utf7Dec_wrong2 : ¬Law Utf7DecAt (fun E n a => (utf7Dec E n a).map fun r => (r.1, ((a.head?.bind (·.buffer)).bind (·.toOption)).elim 0 (·.length))) := wrong utf7Dec_iff W 40 [by_ [43, 65]] (by decide +kernel)
/-- errors is not looked at. -/
theorem utf7Dec_wrong3 : ¬Law Utf7DecAt (seen noErrors utf7Dec) := wrong utf7Dec_iff W 40 [by_ [255], tx (lit "replace"), yes] (by decide +kernel)
/-- It is UTF-8. -/
theorem utf7Dec_wrong4 : ¬Law Utf7DecAt (utf8Dec) := wrong utf7Dec_iff W 40 [by_ [43, 45]] (by decide +kernel)

theorem utf8Dec_here : Law Utf8DecAt utf8Dec := fun _ _ _ => utf8Dec_iff.2 rfl
/-- final is true when it is left out. -/
theorem utf8Dec_wrong1 : ¬Law Utf8DecAt (seen (finalIs yes) utf8Dec) := wrong utf8Dec_iff W 40 [by_ [65, 0xE2]] (by decide +kernel)
/-- A piece at the end that was not used is counted. -/
theorem utf8Dec_wrong2 : ¬Law Utf8DecAt (fun E n a => (utf8Dec E n a).map fun r => (r.1, ((a.head?.bind (·.buffer)).bind (·.toOption)).elim 0 (·.length))) := wrong utf8Dec_iff W 40 [by_ [65, 0xE2]] (by decide +kernel)
/-- errors is not looked at. -/
theorem utf8Dec_wrong3 : ¬Law Utf8DecAt (seen noErrors utf8Dec) := wrong utf8Dec_iff W 40 [by_ [255], tx (lit "replace"), yes] (by decide +kernel)
/-- It is Latin-1. -/
theorem utf8Dec_wrong4 : ¬Law Utf8DecAt (latin1Dec) := wrong utf8Dec_iff W 40 [by_ [0xC3, 0xA9]] (by decide +kernel)

theorem utf16Dec_here : Law Utf16DecAt utf16Dec := fun _ _ _ => utf16Dec_iff.2 rfl
/-- final is true when it is left out. -/
theorem utf16Dec_wrong1 : ¬Law Utf16DecAt (seen (finalIs yes) utf16Dec) := wrong utf16Dec_iff W 40 [by_ [65, 0, 66]] (by decide +kernel)
/-- A piece at the end that was not used is counted. -/
theorem utf16Dec_wrong2 : ¬Law Utf16DecAt (fun E n a => (utf16Dec E n a).map fun r => (r.1, ((a.head?.bind (·.buffer)).bind (·.toOption)).elim 0 (·.length))) := wrong utf16Dec_iff W 40 [by_ [65, 0, 66]] (by decide +kernel)
/-- errors is not looked at. -/
theorem utf16Dec_wrong3 : ¬Law Utf16DecAt (seen noErrors utf16Dec) := wrong utf16Dec_iff W 40 [by_ [0, 0xDC], tx (lit "replace"), yes] (by decide +kernel)
/-- A byte order mark is no such mark. -/
theorem utf16Dec_wrong4 : ¬Law Utf16DecAt (utf16LeDec) := wrong utf16Dec_iff W 40 [by_ [0xFE, 0xFF, 0, 65]] (by decide +kernel)

theorem utf16LeDec_here : Law Utf16LeDecAt utf16LeDec := fun _ _ _ => utf16LeDec_iff.2 rfl
/-- final is true when it is left out. -/
theorem utf16LeDec_wrong1 : ¬Law Utf16LeDecAt (seen (finalIs yes) utf16LeDec) := wrong utf16LeDec_iff W 40 [by_ [65, 0, 66]] (by decide +kernel)
/-- A piece at the end that was not used is counted. -/
theorem utf16LeDec_wrong2 : ¬Law Utf16LeDecAt (fun E n a => (utf16LeDec E n a).map fun r => (r.1, ((a.head?.bind (·.buffer)).bind (·.toOption)).elim 0 (·.length))) := wrong utf16LeDec_iff W 40 [by_ [65, 0, 66]] (by decide +kernel)
/-- errors is not looked at. -/
theorem utf16LeDec_wrong3 : ¬Law Utf16LeDecAt (seen noErrors utf16LeDec) := wrong utf16LeDec_iff W 40 [by_ [0, 0xDC], tx (lit "replace"), yes] (by decide +kernel)
/-- A byte order mark is dropped. -/
theorem utf16LeDec_wrong4 : ¬Law Utf16LeDecAt (utf16Dec) := wrong utf16LeDec_iff W 40 [by_ [0xFF, 0xFE, 65, 0]] (by decide +kernel)

theorem utf16BeDec_here : Law Utf16BeDecAt utf16BeDec := fun _ _ _ => utf16BeDec_iff.2 rfl
/-- final is true when it is left out. -/
theorem utf16BeDec_wrong1 : ¬Law Utf16BeDecAt (seen (finalIs yes) utf16BeDec) := wrong utf16BeDec_iff W 40 [by_ [0, 65, 66]] (by decide +kernel)
/-- A piece at the end that was not used is counted. -/
theorem utf16BeDec_wrong2 : ¬Law Utf16BeDecAt (fun E n a => (utf16BeDec E n a).map fun r => (r.1, ((a.head?.bind (·.buffer)).bind (·.toOption)).elim 0 (·.length))) := wrong utf16BeDec_iff W 40 [by_ [0, 65, 66]] (by decide +kernel)
/-- errors is not looked at. -/
theorem utf16BeDec_wrong3 : ¬Law Utf16BeDecAt (seen noErrors utf16BeDec) := wrong utf16BeDec_iff W 40 [by_ [0xDC, 0], tx (lit "replace"), yes] (by decide +kernel)
/-- The byte order is another one. -/
theorem utf16BeDec_wrong4 : ¬Law Utf16BeDecAt (utf16LeDec) := wrong utf16BeDec_iff W 40 [by_ [0, 65]] (by decide +kernel)

theorem utf32Dec_here : Law Utf32DecAt utf32Dec := fun _ _ _ => utf32Dec_iff.2 rfl
/-- final is true when it is left out. -/
theorem utf32Dec_wrong1 : ¬Law Utf32DecAt (seen (finalIs yes) utf32Dec) := wrong utf32Dec_iff W 40 [by_ [65, 0, 0, 0, 66]] (by decide +kernel)
/-- A piece at the end that was not used is counted. -/
theorem utf32Dec_wrong2 : ¬Law Utf32DecAt (fun E n a => (utf32Dec E n a).map fun r => (r.1, ((a.head?.bind (·.buffer)).bind (·.toOption)).elim 0 (·.length))) := wrong utf32Dec_iff W 40 [by_ [65, 0, 0, 0, 66]] (by decide +kernel)
/-- errors is not looked at. -/
theorem utf32Dec_wrong3 : ¬Law Utf32DecAt (seen noErrors utf32Dec) := wrong utf32Dec_iff W 40 [by_ [0, 0xDC, 0, 0], tx (lit "replace"), yes] (by decide +kernel)
/-- A byte order mark is no such mark. -/
theorem utf32Dec_wrong4 : ¬Law Utf32DecAt (utf32LeDec) := wrong utf32Dec_iff W 40 [by_ [0, 0, 0xFE, 0xFF, 0, 0, 0, 65]] (by decide +kernel)

theorem utf32LeDec_here : Law Utf32LeDecAt utf32LeDec := fun _ _ _ => utf32LeDec_iff.2 rfl
/-- final is true when it is left out. -/
theorem utf32LeDec_wrong1 : ¬Law Utf32LeDecAt (seen (finalIs yes) utf32LeDec) := wrong utf32LeDec_iff W 40 [by_ [65, 0, 0, 0, 66]] (by decide +kernel)
/-- A piece at the end that was not used is counted. -/
theorem utf32LeDec_wrong2 : ¬Law Utf32LeDecAt (fun E n a => (utf32LeDec E n a).map fun r => (r.1, ((a.head?.bind (·.buffer)).bind (·.toOption)).elim 0 (·.length))) := wrong utf32LeDec_iff W 40 [by_ [65, 0, 0, 0, 66]] (by decide +kernel)
/-- errors is not looked at. -/
theorem utf32LeDec_wrong3 : ¬Law Utf32LeDecAt (seen noErrors utf32LeDec) := wrong utf32LeDec_iff W 40 [by_ [0, 0xDC, 0, 0], tx (lit "replace"), yes] (by decide +kernel)
/-- A byte order mark is dropped. -/
theorem utf32LeDec_wrong4 : ¬Law Utf32LeDecAt (utf32Dec) := wrong utf32LeDec_iff W 40 [by_ [0xFF, 0xFE, 0, 0, 65, 0, 0, 0]] (by decide +kernel)

theorem utf32BeDec_here : Law Utf32BeDecAt utf32BeDec := fun _ _ _ => utf32BeDec_iff.2 rfl
/-- final is true when it is left out. -/
theorem utf32BeDec_wrong1 : ¬Law Utf32BeDecAt (seen (finalIs yes) utf32BeDec) := wrong utf32BeDec_iff W 40 [by_ [0, 0, 0, 65, 66]] (by decide +kernel)
/-- A piece at the end that was not used is counted. -/
theorem utf32BeDec_wrong2 : ¬Law Utf32BeDecAt (fun E n a => (utf32BeDec E n a).map fun r => (r.1, ((a.head?.bind (·.buffer)).bind (·.toOption)).elim 0 (·.length))) := wrong utf32BeDec_iff W 40 [by_ [0, 0, 0, 65, 66]] (by decide +kernel)
/-- errors is not looked at. -/
theorem utf32BeDec_wrong3 : ¬Law Utf32BeDecAt (seen noErrors utf32BeDec) := wrong utf32BeDec_iff W 40 [by_ [0, 0, 0xDC, 0], tx (lit "replace"), yes] (by decide +kernel)
/-- The byte order is another one. -/
theorem utf32BeDec_wrong4 : ¬Law Utf32BeDecAt (utf32LeDec) := wrong utf32BeDec_iff W 40 [by_ [0, 0, 0, 65]] (by decide +kernel)

theorem uniEscDec_here : Law UniEscDecAt uniEscDec := fun _ _ _ => uniEscDec_iff.2 rfl
/-- final is false when it is left out. -/
theorem uniEscDec_wrong1 : ¬Law UniEscDecAt (seen (finalIs false_) uniEscDec) := wrong uniEscDec_iff W 40 [by_ [65, 92]] (by decide +kernel)
/-- A piece at the end that was not used is counted. -/
theorem uniEscDec_wrong2 : ¬Law UniEscDecAt (fun E n a => (uniEscDec E n a).map fun r => (r.1, ((a.head?.bind (·.buffer)).bind (·.toOption)).elim 0 (·.length))) := wrong uniEscDec_iff W 40 [by_ [65, 92], no, false_] (by decide +kernel)
/-- errors is not looked at. -/
theorem uniEscDec_wrong3 : ¬Law UniEscDecAt (seen noErrors uniEscDec) := wrong uniEscDec_iff W 40 [by_ [92, 120], tx (lit "replace"), yes] (by decide +kernel)
/-- A warning that is an error is lost. -/
theorem uniEscDec_wrong4 : ¬Law UniEscDecAt (fun E n a => uniEscDec { E with warn := false } n a) := wrong uniEscDec_iff { warn := true } 40 [by_ [92, 113]] (by decide +kernel)

theorem rawEscDec_here : Law RawEscDecAt rawEscDec := fun _ _ _ => rawEscDec_iff.2 rfl
/-- final is false when it is left out. -/
theorem rawEscDec_wrong1 : ¬Law RawEscDecAt (seen (finalIs false_) rawEscDec) := wrong rawEscDec_iff W 40 [by_ [65, 92, 117]] (by decide +kernel)
/-- A piece at the end that was not used is counted. -/
theorem rawEscDec_wrong2 : ¬Law RawEscDecAt (fun E n a => (rawEscDec E n a).map fun r => (r.1, ((a.head?.bind (·.buffer)).bind (·.toOption)).elim 0 (·.length))) := wrong rawEscDec_iff W 40 [by_ [65, 92, 117], no, false_] (by decide +kernel)
/-- errors is not looked at. -/
theorem rawEscDec_wrong3 : ¬Law RawEscDecAt (seen noErrors rawEscDec) := wrong rawEscDec_iff W 40 [by_ [92, 117], tx (lit "replace"), yes] (by decide +kernel)
/-- A text is no data. -/
theorem rawEscDec_wrong4 : ¬Law RawEscDecAt (fun E n a => rawEscDec E n (match a with | o :: r => { o with text := none } :: r | a => a)) := wrong rawEscDec_iff W 40 [tx [65]] (by decide +kernel)

theorem utf16ExDec_here : Law Utf16ExDecAt utf16ExDec := fun _ _ _ => utf16ExDec_iff.2 rfl
/-- The byte order that was given comes back. -/
theorem utf16ExDec_wrong1 : ¬Law Utf16ExDecAt (fun E n a => (utf16ExDec E n a).map fun r => (r.1, r.2.1, ((a[2]?.bind (·.index)).bind (·.toOption)).getD 0)) := wrong utf16ExDec_iff W 40 [by_ [0xFE, 0xFF, 0, 65]] (by decide +kernel)
/-- byteorder is not looked at. -/
theorem utf16ExDec_wrong2 : ¬Law Utf16ExDecAt (seen (fun a => match a with | d :: e :: _ :: r => d :: e :: int 0 :: r | a => a) utf16ExDec) := wrong utf16ExDec_iff W 40 [by_ [0, 65], no, int 1] (by decide +kernel)
/-- final is true when it is left out. -/
theorem utf16ExDec_wrong3 : ¬Law Utf16ExDecAt (seen (fun a => match a with | [d] => [d, no, int 0, yes] | a => a) utf16ExDec) := wrong utf16ExDec_iff W 40 [by_ [65, 0, 66]] (by decide +kernel)
/-- errors is not looked at. -/
theorem utf16ExDec_wrong4 : ¬Law Utf16ExDecAt (seen noErrors utf16ExDec) := wrong utf16ExDec_iff W 40 [by_ [0, 220], tx (lit "replace")] (by decide +kernel)

theorem utf32ExDec_here : Law Utf32ExDecAt utf32ExDec := fun _ _ _ => utf32ExDec_iff.2 rfl
/-- The byte order that was given comes back. -/
theorem utf32ExDec_wrong1 : ¬Law Utf32ExDecAt (fun E n a => (utf32ExDec E n a).map fun r => (r.1, r.2.1, ((a[2]?.bind (·.index)).bind (·.toOption)).getD 0)) := wrong utf32ExDec_iff W 40 [by_ [0, 0, 0xFE, 0xFF, 0, 0, 0, 65]] (by decide +kernel)
/-- byteorder is not looked at. -/
theorem utf32ExDec_wrong2 : ¬Law Utf32ExDecAt (seen (fun a => match a with | d :: e :: _ :: r => d :: e :: int 0 :: r | a => a) utf32ExDec) := wrong utf32ExDec_iff W 40 [by_ [0, 0, 0, 65], no, int 1] (by decide +kernel)
/-- final is true when it is left out. -/
theorem utf32ExDec_wrong3 : ¬Law Utf32ExDecAt (seen (fun a => match a with | [d] => [d, no, int 0, yes] | a => a) utf32ExDec) := wrong utf32ExDec_iff W 40 [by_ [65, 0, 0, 0, 66]] (by decide +kernel)
/-- errors is not looked at. -/
theorem utf32ExDec_wrong4 : ¬Law Utf32ExDecAt (seen noErrors utf32ExDec) := wrong utf32ExDec_iff W 40 [by_ [0, 220, 0, 0], tx (lit "replace")] (by decide +kernel)

theorem latin1Dec_here : Law Latin1DecAt latin1Dec := fun _ _ _ => latin1Dec_iff.2 rfl
/-- A name that is no text is taken. -/
theorem latin1Dec_wrong1 : ¬Law Latin1DecAt (seen noErrors latin1Dec) := wrong latin1Dec_iff W 40 [by_ [65], int 5] (by decide +kernel)
/-- It is ASCII. -/
theorem latin1Dec_wrong2 : ¬Law Latin1DecAt (asciiDec) := wrong latin1Dec_iff W 40 [by_ [200]] (by decide +kernel)
/-- A text is taken. -/
theorem latin1Dec_wrong3 : ¬Law Latin1DecAt (seen (fun a => match a with | o :: r => (match o.text with | some t => by_ t | none => o) :: r | a => a) latin1Dec) := wrong latin1Dec_iff W 40 [tx [65]] (by decide +kernel)
/-- More arguments are dropped. -/
theorem latin1Dec_wrong4 : ¬Law Latin1DecAt (seen (·.take 2) latin1Dec) := wrong latin1Dec_iff W 40 [by_ [65], no, yes] (by decide +kernel)

theorem asciiDec_here : Law AsciiDecAt asciiDec := fun _ _ _ => asciiDec_iff.2 rfl
/-- errors is not looked at. -/
theorem asciiDec_wrong1 : ¬Law AsciiDecAt (seen noErrors asciiDec) := wrong asciiDec_iff W 40 [by_ [200], tx (lit "ignore")] (by decide +kernel)
/-- It is Latin-1. -/
theorem asciiDec_wrong2 : ¬Law AsciiDecAt (latin1Dec) := wrong asciiDec_iff W 40 [by_ [200]] (by decide +kernel)
/-- The characters are counted. -/
theorem asciiDec_wrong3 : ¬Law AsciiDecAt (fun E n a => (asciiDec E n a).map fun r => (r.1, r.1.length)) := wrong asciiDec_iff W 40 [by_ [65, 200], tx (lit "ignore")] (by decide +kernel)
/-- A name with a NUL is cut there. -/
theorem asciiDec_wrong4 : ¬Law AsciiDecAt (seen (fun a => match a with | [d, e] => [d, { e with text := e.text.map (·.takeWhile (· ≠ 0)) }] | a => a) asciiDec) := wrong asciiDec_iff W 40 [by_ [65], tx [97, 0]] (by decide +kernel)

theorem charmapDec_here : Law CharmapDecAt charmapDec := fun _ _ _ => charmapDec_iff.2 rfl
/-- The mapping is not looked at. -/
theorem charmapDec_wrong1 : ¬Law CharmapDecAt (seen (·.take 2) charmapDec) := wrong charmapDec_iff W 40 [by_ [0], no, tx [66]] (by decide +kernel)
/-- errors is not looked at. -/
theorem charmapDec_wrong2 : ¬Law CharmapDecAt (seen noErrors charmapDec) := wrong charmapDec_iff W 40 [by_ [1], tx (lit "ignore"), tx [66]] (by decide +kernel)
/-- None is a mapping without entries. -/
theorem charmapDec_wrong3 : ¬Law CharmapDecAt (seen (fun a => match a with | [d, e, m] => [d, e, if m.isNone then tx [] else m] | a => a) charmapDec) := wrong charmapDec_iff W 40 [by_ [65], no, no] (by decide +kernel)
/-- Without a mapping it is ASCII. -/
theorem charmapDec_wrong4 : ¬Law CharmapDecAt (fun E n a => if a.length < 3 then asciiDec E n a else charmapDec E n a) := wrong charmapDec_iff W 40 [by_ [200]] (by decide +kernel)

theorem readbufferEnc_here : Law ReadbufferEncAt readbufferEnc := fun _ _ _ => readbufferEnc_iff.2 rfl
/-- A text gives Latin-1. -/
theorem readbufferEnc_wrong1 : ¬Law ReadbufferEncAt (seen (fun a => match a with | o :: r => (match o.text with | some t => by_ t | none => o) :: r | a => a) readbufferEnc) := wrong readbufferEnc_iff W 40 [tx [0xE9]] (by decide +kernel)
/-- A name that is no text is taken. -/
theorem readbufferEnc_wrong2 : ¬Law ReadbufferEncAt (seen noErrors readbufferEnc) := wrong readbufferEnc_iff W 40 [by_ [65], int 5] (by decide +kernel)
/-- The characters of a text are counted. -/
theorem readbufferEnc_wrong3 : ¬Law ReadbufferEncAt (fun E n a => (readbufferEnc E n a).map fun r => (r.1, ((a.head?.bind (·.text)).map (·.length)).getD r.2)) := wrong readbufferEnc_iff W 40 [tx [0xE9]] (by decide +kernel)
/-- A text with a surrogate is ignored. -/
theorem readbufferEnc_wrong4 : ¬Law ReadbufferEncAt (seen (fun a => match a with | o :: r => { o with text := o.text.map (·.filter (· < 0xD800)) } :: r | a => a) readbufferEnc) := wrong readbufferEnc_iff W 40 [tx [0xD800]] (by decide +kernel)

theorem utf7Enc_here : Law Utf7EncAt utf7Enc := fun _ _ _ => utf7Enc_iff.2 rfl
/-- The bytes are counted. -/
theorem utf7Enc_wrong1 : ¬Law Utf7EncAt (fun E n a => (utf7Enc E n a).map fun r => (r.1, r.1.length)) := wrong utf7Enc_iff W 40 [tx [0x20AC]] (by decide +kernel)
/-- It is UTF-8. -/
theorem utf7Enc_wrong2 : ¬Law Utf7EncAt (utf8Enc) := wrong utf7Enc_iff W 40 [tx [43]] (by decide +kernel)
/-- A name that is no text is taken. -/
theorem utf7Enc_wrong3 : ¬Law Utf7EncAt (seen noErrors utf7Enc) := wrong utf7Enc_iff W 40 [tx [65], int 5] (by decide +kernel)
/-- A surrogate is an error. -/
theorem utf7Enc_wrong4 : ¬Law Utf7EncAt (fun E n a => if (a.head?.bind (·.text)) = some [0xD800] then utf8Enc E n a else utf7Enc E n a) := wrong utf7Enc_iff W 40 [tx [0xD800]] (by decide +kernel)

theorem utf8Enc_here : Law Utf8EncAt utf8Enc := fun _ _ _ => utf8Enc_iff.2 rfl
/-- errors is not looked at. -/
theorem utf8Enc_wrong1 : ¬Law Utf8EncAt (seen noErrors utf8Enc) := wrong utf8Enc_iff W 40 [tx [0xD800], tx (lit "ignore")] (by decide +kernel)
/-- The bytes are counted. -/
theorem utf8Enc_wrong2 : ¬Law Utf8EncAt (fun E n a => (utf8Enc E n a).map fun r => (r.1, r.1.length)) := wrong utf8Enc_iff W 40 [tx [0xE9]] (by decide +kernel)
/-- It is Latin-1. -/
theorem utf8Enc_wrong3 : ¬Law Utf8EncAt (latin1Enc) := wrong utf8Enc_iff W 40 [tx [0xE9]] (by decide +kernel)
/-- Surrogates pass. -/
theorem utf8Enc_wrong4 : ¬Law Utf8EncAt (seen (fun a => match a with | [d] => [d, tx (lit "surrogatepass")] | a => a) utf8Enc) := wrong utf8Enc_iff W 40 [tx [0xD800]] (by decide +kernel)

theorem utf16Enc_here : Law Utf16EncAt utf16Enc := fun _ _ _ => utf16Enc_iff.2 rfl
/-- errors is not looked at. -/
theorem utf16Enc_wrong1 : ¬Law Utf16EncAt (seen noErrors utf16Enc) := wrong utf16Enc_iff W 40 [tx [0xD800], tx (lit "ignore")] (by decide +kernel)
/-- The bytes are counted. -/
theorem utf16Enc_wrong2 : ¬Law Utf16EncAt (fun E n a => (utf16Enc E n a).map fun r => (r.1, r.1.length)) := wrong utf16Enc_iff W 40 [tx [65]] (by decide +kernel)
/-- There is no byte order mark when byteorder is left out. -/
theorem utf16Enc_wrong3 : ¬Law Utf16EncAt (seen (fun a => if a.length < 3 then [a.headD no, a.getD 1 no, int (-1)] else a) utf16Enc) := wrong utf16Enc_iff W 40 [tx [65]] (by decide +kernel)
/-- byteorder is not looked at. -/
theorem utf16Enc_wrong4 : ¬Law Utf16EncAt (seen (·.take 2) utf16Enc) := wrong utf16Enc_iff W 40 [tx [65], no, int 1] (by decide +kernel)
/-- A byteorder that is too large is cut. -/
theorem utf16Enc_wrong5 : ¬Law Utf16EncAt (seen (fun a => match a with | [d, e, _] => [d, e, int 0] | a => a) utf16Enc) := wrong utf16Enc_iff W 40 [tx [], no, int 2147483648] (by decide +kernel)

theorem utf16LeEnc_here : Law Utf16LeEncAt utf16LeEnc := fun _ _ _ => utf16LeEnc_iff.2 rfl
/-- errors is not looked at. -/
theorem utf16LeEnc_wrong1 : ¬Law Utf16LeEncAt (seen noErrors utf16LeEnc) := wrong utf16LeEnc_iff W 40 [tx [0xD800], tx (lit "ignore")] (by decide +kernel)
/-- The bytes are counted. -/
theorem utf16LeEnc_wrong2 : ¬Law Utf16LeEncAt (fun E n a => (utf16LeEnc E n a).map fun r => (r.1, r.1.length)) := wrong utf16LeEnc_iff W 40 [tx [65]] (by decide +kernel)
/-- The byte order is another one. -/
theorem utf16LeEnc_wrong3 : ¬Law Utf16LeEncAt (utf16BeEnc) := wrong utf16LeEnc_iff W 40 [tx [65]] (by decide +kernel)
/-- A byte order mark comes first. -/
theorem utf16LeEnc_wrong4 : ¬Law Utf16LeEncAt (utf16Enc) := wrong utf16LeEnc_iff W 40 [tx [65]] (by decide +kernel)

theorem utf16BeEnc_here : Law Utf16BeEncAt utf16BeEnc := fun _ _ _ => utf16BeEnc_iff.2 rfl
/-- errors is not looked at. -/
theorem utf16BeEnc_wrong1 : ¬Law Utf16BeEncAt (seen noErrors utf16BeEnc) := wrong utf16BeEnc_iff W 40 [tx [0xD800], tx (lit "ignore")] (by decide +kernel)
/-- The bytes are counted. -/
theorem utf16BeEnc_wrong2 : ¬Law Utf16BeEncAt (fun E n a => (utf16BeEnc E n a).map fun r => (r.1, r.1.length)) := wrong utf16BeEnc_iff W 40 [tx [65]] (by decide +kernel)
/-- The byte order is another one. -/
theorem utf16BeEnc_wrong3 : ¬Law Utf16BeEncAt (utf16LeEnc) := wrong utf16BeEnc_iff W 40 [tx [65]] (by decide +kernel)
/-- A byte order mark comes first. -/
theorem utf16BeEnc_wrong4 : ¬Law Utf16BeEncAt (utf16Enc) := wrong utf16BeEnc_iff W 40 [tx [65]] (by decide +kernel)

theorem utf32Enc_here : Law Utf32EncAt utf32Enc := fun _ _ _ => utf32Enc_iff.2 rfl
/-- errors is not looked at. -/
theorem utf32Enc_wrong1 : ¬Law Utf32EncAt (seen noErrors utf32Enc) := wrong utf32Enc_iff W 40 [tx [0xD800], tx (lit "ignore")] (by decide +kernel)
/-- The bytes are counted. -/
theorem utf32Enc_wrong2 : ¬Law Utf32EncAt (fun E n a => (utf32Enc E n a).map fun r => (r.1, r.1.length)) := wrong utf32Enc_iff W 40 [tx [65]] (by decide +kernel)
/-- There is no byte order mark when byteorder is left out. -/
theorem utf32Enc_wrong3 : ¬Law Utf32EncAt (seen (fun a => if a.length < 3 then [a.headD no, a.getD 1 no, int (-1)] else a) utf32Enc) := wrong utf32Enc_iff W 40 [tx [65]] (by decide +kernel)
/-- byteorder is not looked at. -/
theorem utf32Enc_wrong4 : ¬Law Utf32EncAt (seen (·.take 2) utf32Enc) := wrong utf32Enc_iff W 40 [tx [65], no, int 1] (by decide +kernel)
/-- A byteorder that is too large is cut. -/
theorem utf32Enc_wrong5 : ¬Law Utf32EncAt (seen (fun a => match a with | [d, e, _] => [d, e, int 0] | a => a) utf32Enc) := wrong utf32Enc_iff W 40 [tx [], no, int 2147483648] (by decide +kernel)

theorem utf32LeEnc_here : Law Utf32LeEncAt utf32LeEnc := fun _ _ _ => utf32LeEnc_iff.2 rfl
/-- errors is not looked at. -/
theorem utf32LeEnc_wrong1 : ¬Law Utf32LeEncAt (seen noErrors utf32LeEnc) := wrong utf32LeEnc_iff W 40 [tx [0xD800], tx (lit "ignore")] (by decide +kernel)
/-- The bytes are counted. -/
theorem utf32LeEnc_wrong2 : ¬Law Utf32LeEncAt (fun E n a => (utf32LeEnc E n a).map fun r => (r.1, r.1.length)) := wrong utf32LeEnc_iff W 40 [tx [65]] (by decide +kernel)
/-- The byte order is another one. -/
theorem utf32LeEnc_wrong3 : ¬Law Utf32LeEncAt (utf32BeEnc) := wrong utf32LeEnc_iff W 40 [tx [65]] (by decide +kernel)
/-- A byte order mark comes first. -/
theorem utf32LeEnc_wrong4 : ¬Law Utf32LeEncAt (utf32Enc) := wrong utf32LeEnc_iff W 40 [tx [65]] (by decide +kernel)

theorem utf32BeEnc_here : Law Utf32BeEncAt utf32BeEnc := fun _ _ _ => utf32BeEnc_iff.2 rfl
/-- errors is not looked at. -/
theorem utf32BeEnc_wrong1 : ¬Law Utf32BeEncAt (seen noErrors utf32BeEnc) := wrong utf32BeEnc_iff W 40 [tx [0xD800], tx (lit "ignore")] (by decide +kernel)
/-- The bytes are counted. -/
theorem utf32BeEnc_wrong2 : ¬Law Utf32BeEncAt (fun E n a => (utf32BeEnc E n a).map fun r => (r.1, r.1.length)) := wrong utf32BeEnc_iff W 40 [tx [65]] (by decide +kernel)
/-- The byte order is another one. -/
theorem utf32BeEnc_wrong3 : ¬Law Utf32BeEncAt (utf32LeEnc) := wrong utf32BeEnc_iff W 40 [tx [65]] (by decide +kernel)
/-- A byte order mark comes first. -/
theorem utf32BeEnc_wrong4 : ¬Law Utf32BeEncAt (utf32Enc) := wrong utf32BeEnc_iff W 40 [tx [65]] (by decide +kernel)

theorem uniEscEnc_here : Law UniEscEncAt uniEscEnc := fun _ _ _ => uniEscEnc_iff.2 rfl
/-- The bytes are counted. -/
theorem uniEscEnc_wrong1 : ¬Law UniEscEncAt (fun E n a => (uniEscEnc E n a).map fun r => (r.1, r.1.length)) := wrong uniEscEnc_iff W 40 [tx [0xE9]] (by decide +kernel)
/-- It is the raw form. -/
theorem uniEscEnc_wrong2 : ¬Law UniEscEncAt (rawEscEnc) := wrong uniEscEnc_iff W 40 [tx [10]] (by decide +kernel)
/-- A name that is no text is taken. -/
theorem uniEscEnc_wrong3 : ¬Law UniEscEncAt (seen noErrors uniEscEnc) := wrong uniEscEnc_iff W 40 [tx [65], int 5] (by decide +kernel)

theorem rawEscEnc_here : Law RawEscEncAt rawEscEnc := fun _ _ _ => rawEscEnc_iff.2 rfl
/-- The bytes are counted. -/
theorem rawEscEnc_wrong1 : ¬Law RawEscEncAt (fun E n a => (rawEscEnc E n a).map fun r => (r.1, r.1.length)) := wrong rawEscEnc_iff W 40 [tx [0x20AC]] (by decide +kernel)
/-- It is not the raw form. -/
theorem rawEscEnc_wrong2 : ¬Law RawEscEncAt (uniEscEnc) := wrong rawEscEnc_iff W 40 [tx [10]] (by decide +kernel)
/-- A name that is no text is taken. -/
theorem rawEscEnc_wrong3 : ¬Law RawEscEncAt (seen noErrors rawEscEnc) := wrong rawEscEnc_iff W 40 [tx [65], int 5] (by decide +kernel)

theorem latin1Enc_here : Law Latin1EncAt latin1Enc := fun _ _ _ => latin1Enc_iff.2 rfl
/-- errors is not looked at. -/
theorem latin1Enc_wrong1 : ¬Law Latin1EncAt (seen noErrors latin1Enc) := wrong latin1Enc_iff W 40 [tx [0x100], tx (lit "ignore")] (by decide +kernel)
/-- It is ASCII. -/
theorem latin1Enc_wrong2 : ¬Law Latin1EncAt (asciiEnc) := wrong latin1Enc_iff W 40 [tx [0xE9]] (by decide +kernel)
/-- It is UTF-8. -/
theorem latin1Enc_wrong3 : ¬Law Latin1EncAt (utf8Enc) := wrong latin1Enc_iff W 40 [tx [0xE9]] (by decide +kernel)
/-- The bytes are counted. -/
theorem latin1Enc_wrong4 : ¬Law Latin1EncAt (fun E n a => (latin1Enc E n a).map fun r => (r.1, r.1.length)) := wrong latin1Enc_iff W 40 [tx [0x100], tx (lit "ignore")] (by decide +kernel)

theorem asciiEnc_here : Law AsciiEncAt asciiEnc := fun _ _ _ => asciiEnc_iff.2 rfl
/-- errors is not looked at. -/
theorem asciiEnc_wrong1 : ¬Law AsciiEncAt (seen noErrors asciiEnc) := wrong asciiEnc_iff W 40 [tx [0xE9], tx (lit "ignore")] (by decide +kernel)
/-- It is Latin-1. -/
theorem asciiEnc_wrong2 : ¬Law AsciiEncAt (latin1Enc) := wrong asciiEnc_iff W 40 [tx [0xE9]] (by decide +kernel)
/-- It is UTF-8. -/
theorem asciiEnc_wrong3 : ¬Law AsciiEncAt (utf8Enc) := wrong asciiEnc_iff W 40 [tx [0xE9]] (by decide +kernel)
/-- The bytes are counted. -/
theorem asciiEnc_wrong4 : ¬Law AsciiEncAt (fun E n a => (asciiEnc E n a).map fun r => (r.1, r.1.length)) := wrong asciiEnc_iff W 40 [tx [0xE9], tx (lit "ignore")] (by decide +kernel)

theorem charmapEnc_here : Law CharmapEncAt charmapEnc := fun _ _ _ => charmapEnc_iff.2 rfl
/-- The mapping is not looked at. -/
theorem charmapEnc_wrong1 : ¬Law CharmapEncAt (seen (·.take 2) charmapEnc) := wrong charmapEnc_iff W 40 [tx [65], no, { tp := "dict", encMap := .map fun c => if c = 65 then .int 66 else .missing }] (by decide +kernel)
/-- errors is not looked at. -/
theorem charmapEnc_wrong2 : ¬Law CharmapEncAt (seen noErrors charmapEnc) := wrong charmapEnc_iff W 40 [tx [67], tx (lit "ignore"), { tp := "dict", encMap := .map fun c => if c = 65 then .int 66 else .missing }] (by decide +kernel)
/-- None is a mapping without entries. -/
theorem charmapEnc_wrong3 : ¬Law CharmapEncAt (seen (fun a => match a with | [d, e, m] => [d, e, { m with isNone := false }] | a => a) charmapEnc) := wrong charmapEnc_iff W 40 [tx [65], no, no] (by decide +kernel)
/-- The bytes are counted. -/
theorem charmapEnc_wrong4 : ¬Law CharmapEncAt (fun E n a => (charmapEnc E n a).map fun r => (r.1, r.1.length)) := wrong charmapEnc_iff W 40 [tx [67], tx (lit "ignore"), { tp := "dict", encMap := .map fun c => if c = 65 then .int 66 else .missing }] (by decide +kernel)

def BuildLaw (p : O → Py EMap) : Prop := ∀ o, CharmapBuildAt o (p o)
theorem charmapBuild_here : BuildLaw charmapBuild := fun _ => charmapBuild_iff.2 rfl
/-- What can be compared of a map: the items of a dict, or the byte of the characters below 100 -/
def look (r : Py EMap) : Py (Option (List (Nat × Nat)) × List (Option Nat)) := r.map fun m => match m with
  | .dict d => (some d, [])
  | .trie t => (none, (List.range 100).map (encodingMapLookup · t))
theorem build_wrong {q} (o : O) (d : look (q o) ≠ look (charmapBuild o)) : ¬BuildLaw q := fun l => d (congrArg look (charmapBuild_iff.1 (l o)))
/-- The empty text gives an empty dict. -/
theorem charmapBuild_wrong1 : ¬BuildLaw (fun o => if o.text = some [] then .ok (.dict []) else charmapBuild o) := build_wrong (tx []) (by decide +kernel)
/-- The places are counted from 1. -/
theorem charmapBuild_wrong2 : ¬BuildLaw (fun o => (charmapBuild o).map fun m => match m with | .dict d => .dict (d.map fun e => (e.1, e.2 + 1)) | m => m) := build_wrong (tx [66, 67]) (by decide +kernel)
/-- The first place of a character that is there twice counts. -/
theorem charmapBuild_wrong3 : ¬BuildLaw (fun o => charmapBuild { o with text := o.text.map (·.eraseDups) }) := build_wrong (tx [66, 66]) (by decide +kernel)
/-- What is no text is the error of the function inside. -/
theorem charmapBuild_wrong4 : ¬BuildLaw (fun o => match o.text with | none => CmBuild.buildEncodingMapC .other | some _ => charmapBuild o) := build_wrong no (by decide +kernel)

/-! ### encode and decode -/

/-- A search function that knows no name -/
def nobody : Codecs.World := { call := fun _ _ => ([], .ok .none), getattr := fun _ _ => .ok none, truth := fun _ => .ok true, callable := fun _ => true }
/-- One whose coders raise a ValueError that tells how many arguments there were -/
def teller : Codecs.World := { nobody with call := fun f a => ([], match f with | .obj 1 _ => .ok (.tuple 1 [.obj 2 "f", .obj 3 "f", .none, .none] true) | .obj 2 _ => .error (.named "Encoder" (toString a.length)) | _ => .error (.named "Decoder" (toString a.length))) }
def path1 : Codecs.Reg := { path := [.obj 1 "f"], cache := [], errors := [] }
def err (r : Left) : Option Codecs.NErr := match r.2 with | .error e => some e | .ok _ => none
theorem coder_wrong {fn} {codec : Codecs.World → Codecs.Reg → Codecs.Val → List Nat → Option Str → Left} {p q : Coder} (hp : ∀ W st o c e, CodedAt fn (codec W st o) st c e (p W st o c e)) (W : Codecs.World) (c e : Option O)
    (d : err (q W path1 .none c e) ≠ err (p W path1 .none c e)) : ¬∀ W st o c e, CodedAt fn (codec W st o) st c e (q W st o c e) :=
  fun l => d (congrArg err ((coded_iff.1 (l W path1 .none c e)).trans (coded_iff.1 (hp W path1 .none c e)).symm))

/-- Without an encoding it is ASCII. -/
theorem encode_wrong1 : ¬EncodeLaw (fun W st b c e => encode W st b (some (c.getD (tx (lit "ascii")))) e) := coder_wrong encode_here nobody none none (by decide +kernel)
/-- errors is dropped. -/
theorem encode_wrong2 : ¬EncodeLaw (fun W st b c _ => encode W st b c none) := coder_wrong encode_here teller none (some (tx (lit "x"))) (by decide +kernel)
/-- errors that is left out is given as strict. -/
theorem encode_wrong3 : ¬EncodeLaw (fun W st b c e => encode W st b c (some (e.getD (tx (lit "strict"))))) := coder_wrong encode_here teller none none (by decide +kernel)
/-- None is as if it was left out. -/
theorem encode_wrong4 : ¬EncodeLaw (fun W st b c e => encode W st b (c.filter (!·.isNone)) e) := coder_wrong encode_here nobody (some no) none (by decide +kernel)
/-- errors is converted first. -/
theorem encode_wrong5 : ¬EncodeLaw (fun W st b c e => match nameArg "encode" "argument 'errors'" e with | .error x => (st, .error ⟨x, []⟩) | .ok _ => encode W st b c e) := coder_wrong encode_here nobody (some (tx [0])) (some no) (by decide +kernel)
/-- The other half of the codec is asked. -/
theorem encode_wrong6 : ¬EncodeLaw decode := coder_wrong encode_here teller none none (by decide +kernel)

/-- Without an encoding it is ASCII. -/
theorem decode_wrong1 : ¬DecodeLaw (fun W st b c e => decode W st b (some (c.getD (tx (lit "ascii")))) e) := coder_wrong decode_here nobody none none (by decide +kernel)
/-- errors is dropped. -/
theorem decode_wrong2 : ¬DecodeLaw (fun W st b c _ => decode W st b c none) := coder_wrong decode_here teller none (some (tx (lit "x"))) (by decide +kernel)
/-- errors that is left out is given as strict. -/
theorem decode_wrong3 : ¬DecodeLaw (fun W st b c e => decode W st b c (some (e.getD (tx (lit "strict"))))) := coder_wrong decode_here teller none none (by decide +kernel)
/-- None is as if it was left out. -/
theorem decode_wrong4 : ¬DecodeLaw (fun W st b c e => decode W st b (c.filter (!·.isNone)) e) := coder_wrong decode_here nobody (some no) none (by decide +kernel)
/-- errors is converted first. -/
theorem decode_wrong5 : ¬DecodeLaw (fun W st b c e => match nameArg "decode" "argument 'errors'" e with | .error x => (st, .error ⟨x, []⟩) | .ok _ => decode W st b c e) := coder_wrong decode_here nobody (some (tx [0])) (some no) (by decide +kernel)
/-- The other half of the codec is asked. -/
theorem decode_wrong6 : ¬DecodeLaw encode := coder_wrong decode_here teller none none (by decide +kernel)

def DecodersHere : Prop := Law Utf7DecAt utf7Dec ∧ Law Utf8DecAt utf8Dec ∧ Law Utf16DecAt utf16Dec ∧ Law Utf16LeDecAt utf16LeDec ∧ Law Utf16BeDecAt utf16BeDec ∧ Law Utf32DecAt utf32Dec ∧ Law Utf32LeDecAt utf32LeDec ∧ Law Utf32BeDecAt utf32BeDec ∧ Law UniEscDecAt uniEscDec ∧ Law RawEscDecAt rawEscDec ∧ Law Utf16ExDecAt utf16ExDec ∧ Law Utf32ExDecAt utf32ExDec ∧ Law Latin1DecAt latin1Dec ∧ Law AsciiDecAt asciiDec ∧ Law CharmapDecAt charmapDec
theorem decodersHere : DecodersHere := ⟨utf7Dec_here, utf8Dec_here, utf16Dec_here, utf16LeDec_here, utf16BeDec_here, utf32Dec_here, utf32LeDec_here, utf32BeDec_here, uniEscDec_here, rawEscDec_here, utf16ExDec_here, utf32ExDec_here, latin1Dec_here, asciiDec_here, charmapDec_here⟩
def EncodersHere : Prop := Law ReadbufferEncAt readbufferEnc ∧ Law Utf7EncAt utf7Enc ∧ Law Utf8EncAt utf8Enc ∧ Law Utf16EncAt utf16Enc ∧ Law Utf16LeEncAt utf16LeEnc ∧ Law Utf16BeEncAt utf16BeEnc ∧ Law Utf32EncAt utf32Enc ∧ Law Utf32LeEncAt utf32LeEnc ∧ Law Utf32BeEncAt utf32BeEnc ∧ Law UniEscEncAt uniEscEnc ∧ Law RawEscEncAt rawEscEnc ∧ Law Latin1EncAt latin1Enc ∧ Law AsciiEncAt asciiEnc ∧ Law CharmapEncAt charmapEnc ∧ BuildLaw charmapBuild
theorem encodersHere : EncodersHere := ⟨readbufferEnc_here, utf7Enc_here, utf8Enc_here, utf16Enc_here, utf16LeEnc_here, utf16BeEnc_here, utf32Enc_here, utf32LeEnc_here, utf32BeEnc_here, uniEscEnc_here, rawEscEnc_here, latin1Enc_here, asciiEnc_here, charmapEnc_here, charmapBuild_here⟩
def CodersHere : Prop := EncodeLaw encode ∧ DecodeLaw decode
theorem codersHere : CodersHere := ⟨encode_here, decode_here⟩

end PyLean.UnicodeObj.Wrap

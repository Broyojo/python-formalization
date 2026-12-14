import PyLean.TextLibs.DifflibMdiff

/-!
`HtmlDiff.make_table` (`Lib/difflib.py:1995-2072`) and `HtmlDiff.make_file` (`Lib/difflib.py:1757-1782`):
the whole bodies, for every object state, line lists, descriptions, `context` truth value, int or float
`numlines` and charset. The callees enter by their own models, each characterised by its own entry:
`_tab_newline_replace` (`TabReplaceBody`), `_mdiff` (`MdiffBody`), `_line_wrapper` (`LineWrapperBody`),
`_collect_lines` (`CollectLinesBody`), `_convert_flags` (`ConvertFlagsBody`); `_make_prefix`
(`MakePrefixBody`) is spelled out.
-/

namespace PyLean.TextLibs.Difflib

open PyLean

/-- The separator row, `Lib/difflib.py:2048`. -/
def sepRow : Str := toStr "        </tbody>        \n        <tbody>\n"

/-- Row `i` of `make_table`, `Lib/difflib.py:2042-2053`: a `None` flag is the separator, or nothing at
`i == 0`; else `fmt % (next_id[i], next_href[i], fromlist[i], next_href[i], tolist[i])`, the indexing
left to right (`IndexError` for the first index out of range), a `None` cell printed `None`. -/
def rowAt (fl tl : List (Option Str)) (gl : List (Option Bool)) (nh nid : List Str) (i : Nat) : Py Str :=
  if gl[i]? = some none then .ok (if i > 0 then sepRow else [])
  else
    match nid[i]? with
    | none => .error (.indexError "list index out of range")
    | some a =>
      match nh[i]? with
      | none => .error (.indexError "list index out of range")
      | some b =>
        match fl[i]? with
        | none => .error (.indexError "list index out of range")
        | some c =>
          match tl[i]? with
          | none => .error (.indexError "list index out of range")
          | some d =>
            .ok (toStr "            <tr><td class=\"diff_next\"" ++ a ++ toStr ">" ++ b ++ toStr "</td>" ++ optS c ++
              toStr "<td class=\"diff_next\">" ++ b ++ toStr "</td>" ++ optS d ++ toStr "</tr>\n")

/-- `make_table(fromlines, tolines, fromdesc, todesc, context, numlines)` (`Lib/difflib.py:1995-2072`) for
every `HtmlDiff` state, every class attribute `_default_prefix == dp`, every list of lines, every
description, every `context` truth value and every int or float `numlines`:
* `_make_prefix` runs first: past the `str` limit, its `ValueError` with nothing changed; else
  `self._prefix = ['from<dp>_', 'to<dp>_']` and `_default_prefix == dp + 1`, kept whatever happens next;
* then `_tab_newline_replace` on the two lists; `_mdiff` with `context=numlines` when `context` is true,
  `None` otherwise, and the object's `linejunk`/`charjunk`, as `MdiffBody` characterises it (`mdiffOf` of what
  `ndiff` yields: the units' lines and numbers, the pairing, the context window and its separators); `_line_wrapper` around it exactly when
  `self._wrapcolumn` is truthy (not `None`, not `0`); `_collect_lines`; `_convert_flags` with `context` and
  `numlines`; each exception passing through in that order;
* the rows: for each index of the flag list, the separator for a `None` flag except at index 0, else the
  `fmt` row of `next_id[i]`, `next_href[i]`, `fromlist[i]`, `next_href[i]`, `tolist[i]`, the first
  `IndexError` ending the call;
* the header row of the two descriptions when either is non-empty;
* the table template with the rows, the header row and `self._prefix[1]`, then `\0+`, `\0-`, `\0^`, `\1`
  and `\t` replaced, in that order, over the whole table (descriptions included). -/
def MakeTableBody : Prop :=
  ∀ (h : HD) (dp : Int) (fromlines tolines : List Str) (fromdesc todesc : Str) (context : Bool) (numlines : NumL),
    makeTable h dp fromlines tolines fromdesc todesc context numlines =
      if (Nat.toDigits 10 dp.natAbs).length > 4300 then ((h, dp), .error (.valueError strLimitMsg))
      else
        let tp := toStr "to" ++ decS dp ++ [95]
        let h' : HD := { h with pfx := some (toStr "from" ++ decS dp ++ [95], tp) }
        ((h', dp + 1),
          match tabNewlineReplace h' fromlines tolines with
          | .error e => .error e
          | .ok (f, t) =>
            let d := mdiffOf (compareO h.linejunk h.charjunk f t).1 (compareO h.linejunk h.charjunk f t).2
              (if context then some numlines else none)
            let d := if h.wrapcolumn = none ∨ h.wrapcolumn = some 0 then d else lineWrapper h' d
            match collectLines h' d with
            | .error e => .error e
            | .ok (a, b, c) =>
              match convertFlags h' a b c context numlines with
              | .error e => .error e
              | .ok (a, b, c, nh, nid) =>
                match (List.range c.length).mapM (rowAt a b c nh nid) with
                | .error e => .error e
                | .ok rows =>
                  let hdr : Str :=
                    if fromdesc = [] ∧ todesc = [] then []
                    else toStr "<thead><tr><th class=\"diff_next\"><br /></th><th colspan=\"2\" class=\"diff_header\">" ++
                      fromdesc ++ toStr "</th><th class=\"diff_next\"><br /></th><th colspan=\"2\" class=\"diff_header\">" ++
                      todesc ++ toStr "</th></tr></thead>"
                  let table := toStr tblT0 ++ tp ++ toStr tblT1 ++ hdr ++ toStr tblT2 ++ rows.flatten ++ toStr tblT3
                  .ok (replace1 9 (toStr "&nbsp;")
                    (replace1 1 (toStr "</span>")
                      (replace2 0 94 (toStr "<span class=\"diff_chg\">")
                        (replace2 0 45 (toStr "<span class=\"diff_sub\">")
                          (replace2 0 43 (toStr "<span class=\"diff_add\">") table))))))

/-- `make_file(fromlines, tolines, fromdesc, todesc, context, numlines, charset=charset)`
(`Lib/difflib.py:1757-1782`) for every argument and every codec (`Charset`: what the registry gives for the
name, with callbacks that may raise or return anything): `make_table` runs first, with its effects on the
object and the class attribute kept whatever follows, and its exception passed on; then the file template
`doc` with the charset name, the styles, the table and the legend, and
`doc.encode(charset, 'xmlcharrefreplace').decode(charset)`:
* the name's lone surrogates (`UnicodeEncodeError`), then a NUL (`ValueError`);
* the lookup: `LookupError('unknown encoding: <name>')`, the "is not a text encoding" `LookupError` naming
  `codecs.encode()`, or the search function's exception;
* the encoder called on `doc` and `'xmlcharrefreplace'`: its exception, the 2-tuple `TypeError`, bytes, a
  bytearray (its `RuntimeWarning` raised when the filter says so), or the "instead of 'bytes'" `TypeError`;
* then `b''` decodes to `''` with no call; else the decoder on the bytes: its exception, the 2-tuple
  `TypeError`, the "instead of 'str'" `TypeError`, or its `str`, which `make_file` returns. -/
def MakeFileBody : Prop :=
  ∀ (h : HD) (dp : Int) (fromlines tolines : List Str) (fromdesc todesc : Str) (context : Bool) (numlines : NumL)
    (cs : Charset),
    makeFile h dp fromlines tolines fromdesc todesc context numlines cs =
      ((makeTable h dp fromlines tolines fromdesc todesc context numlines).1,
        match (makeTable h dp fromlines tolines fromdesc todesc context numlines).2 with
        | .error e => .error e
        | .ok t =>
          let doc := toStr fileT0 ++ cs.name ++ toStr fileT1 ++ toStr stylesT ++ toStr fileT2 ++ t ++
            toStr legendT ++ toStr fileT3
          let n := cs.name
          let encoded : Py (List Nat) :=
            match n.findIdx? isSur with
            | some i =>
              let run := ((n.drop i).takeWhile isSur).length
              .error (.named "UnicodeEncodeError" (if run = 1
                then s!"'utf-8' codec can't encode character '{surRepr n[i]!}' in position {i}: surrogates not allowed"
                else s!"'utf-8' codec can't encode characters in position {i}-{i + run - 1}: surrogates not allowed"))
            | none =>
              if n.contains 0 then .error (.valueError "embedded null character")
              else
                match cs.look with
                | .unknown => .error (.named "LookupError" s!"unknown encoding: {nameS n}")
                | .nonText => .error (.named "LookupError"
                    s!"'{name400 n}' is not a text encoding; use codecs.encode() to handle arbitrary codecs")
                | .fails e => .error e
                | .text c =>
                  match c.enc doc (toStr "xmlcharrefreplace") with
                  | .error e => .error e
                  | .ok .notPair => .error (.typeError "encoder must return a tuple (object, integer)")
                  | .ok (.bytes b) => .ok b
                  | .ok (.bytearray b) =>
                    if cs.warnRaises then .error (.named "RuntimeWarning"
                      s!"encoder {nameS n} returned bytearray instead of bytes; use codecs.encode() to encode to arbitrary types")
                    else .ok b
                  | .ok (.other ty) => .error (.typeError
                      s!"'{name400 n}' encoder returned '{ty400 ty}' instead of 'bytes'; use codecs.encode() to encode to arbitrary types")
          match encoded with
          | .error e => .error e
          | .ok [] => .ok []
          | .ok b =>
            match cs.look with
            | .text c =>
              match c.dec b with
              | .error e => .error e
              | .ok .notPair => .error (.typeError "decoder must return a tuple (object,integer)")
              | .ok (.str s) => .ok s
              | .ok (.other ty) => .error (.typeError
                  s!"'{name400 n}' decoder returned '{ty400 ty}' instead of 'str'; use codecs.decode() to decode to arbitrary types")
            | _ => .ok [])

/-! ### Proofs -/

theorem rowsGo_eq (fl tl : List (Option Str)) (gl : List (Option Bool)) (nh nid : List Str) (k : Nat) :
    ∀ is : List Nat, (rowsGo fl tl gl nh nid k is).map List.flatten =
      (is.mapM (rowAt fl tl gl nh nid)).map List.flatten := by
  intro is
  induction is with
  | nil => rfl
  | cons i r ih =>
    simp only [rowsGo, List.mapM_cons, rowAt]
    cases hgi : gl[i]? with
    | none =>
      simp only [reduceCtorEq, if_false, getIdx]
      revert ih
      cases nid[i]? <;> cases nh[i]? <;> cases fl[i]? <;> cases tl[i]? <;>
        cases rowsGo fl tl gl nh nid k r <;> cases r.mapM (rowAt fl tl gl nh nid) <;>
        simp [Except.map, bind, Except.bind, pure, Except.pure]
    | some x =>
      cases x with
      | none =>
        simp only [if_true]
        revert ih
        by_cases hi : i > 0 <;> simp only [hi, if_true, if_false] <;>
          cases rowsGo fl tl gl nh nid k r <;> cases r.mapM (rowAt fl tl gl nh nid) <;>
          simp [Except.map, bind, Except.bind, pure, Except.pure, sepRow]
      | some b =>
        simp only [reduceCtorEq, Option.some.injEq, if_false, getIdx]
        revert ih
        cases nid[i]? <;> cases nh[i]? <;> cases fl[i]? <;> cases tl[i]? <;>
          cases rowsGo fl tl gl nh nid k r <;> cases r.mapM (rowAt fl tl gl nh nid) <;>
          simp [Except.map, bind, Except.bind, pure, Except.pure]

theorem wc_if {β : Type} (w : Option Int) (A B : β) :
    (if wcTruthy w then A else B) = (if w = none ∨ w = some 0 then B else A) := by
  cases w with
  | none => rfl
  | some x => by_cases hx : x = 0 <;> simp [wcTruthy, hx]

theorem headerRow_eq (fromdesc todesc : Str) : headerRow fromdesc todesc =
    (if fromdesc = [] ∧ todesc = [] then []
     else toStr "<thead><tr><th class=\"diff_next\"><br /></th><th colspan=\"2\" class=\"diff_header\">" ++
      fromdesc ++ toStr "</th><th class=\"diff_next\"><br /></th><th colspan=\"2\" class=\"diff_header\">" ++
      todesc ++ toStr "</th></tr></thead>") := by
  unfold headerRow
  by_cases h1 : fromdesc = [] <;> by_cases h2 : todesc = [] <;> simp [h1, h2, toStr]

theorem tableBody_eq (h : HD) (tp : Str) (fromlines tolines : List Str) (fromdesc todesc : Str) (context : Bool)
    (numlines : NumL) :
    tableBody h tp fromlines tolines fromdesc todesc context numlines =
      match tabNewlineReplace h fromlines tolines with
      | .error e => .error e
      | .ok (f, t) =>
        let d := mdiffN f t (if context then some numlines else none) h.linejunk h.charjunk
        let d := if h.wrapcolumn = none ∨ h.wrapcolumn = some 0 then d else lineWrapper h d
        match collectLines h d with
        | .error e => .error e
        | .ok (a, b, c) =>
          match convertFlags h a b c context numlines with
          | .error e => .error e
          | .ok (a, b, c, nh, nid) =>
            match (List.range c.length).mapM (rowAt a b c nh nid) with
            | .error e => .error e
            | .ok rows =>
              let hdr : Str :=
                if fromdesc = [] ∧ todesc = [] then []
                else toStr "<thead><tr><th class=\"diff_next\"><br /></th><th colspan=\"2\" class=\"diff_header\">" ++
                  fromdesc ++ toStr "</th><th class=\"diff_next\"><br /></th><th colspan=\"2\" class=\"diff_header\">" ++
                  todesc ++ toStr "</th></tr></thead>"
              let table := toStr tblT0 ++ tp ++ toStr tblT1 ++ hdr ++ toStr tblT2 ++ rows.flatten ++ toStr tblT3
              .ok (replace1 9 (toStr "&nbsp;")
                (replace1 1 (toStr "</span>")
                  (replace2 0 94 (toStr "<span class=\"diff_chg\">")
                    (replace2 0 45 (toStr "<span class=\"diff_sub\">")
                      (replace2 0 43 (toStr "<span class=\"diff_add\">") table))))) := by
  unfold tableBody
  cases tabNewlineReplace h fromlines tolines with
  | error e => rfl
  | ok p =>
    obtain ⟨f, t⟩ := p
    dsimp only
    rw [wc_if]
    cases collectLines h (if h.wrapcolumn = none ∨ h.wrapcolumn = some 0 then
        mdiffN f t (if context then some numlines else none) h.linejunk h.charjunk
      else lineWrapper h (mdiffN f t (if context then some numlines else none) h.linejunk h.charjunk)) with
    | error e => rfl
    | ok q =>
      obtain ⟨a, b, c⟩ := q
      dsimp only
      cases convertFlags h a b c context numlines with
      | error e => rfl
      | ok r =>
        obtain ⟨a, b, c, nh, nid⟩ := r
        dsimp only
        rw [headerRow_eq]
        unfold spanChain
        have hr := rowsGo_eq a b c nh nid 0 (List.range c.length)
        revert hr
        cases rowsGo a b c nh nid 0 (List.range c.length) <;>
          cases (List.range c.length).mapM (rowAt a b c nh nid) <;>
          intro hr <;> simp only [Except.map, Except.ok.injEq, Except.error.injEq, reduceCtorEq] at hr <;>
          simp only [hr]

theorem mdiffN_eq (f t : List Str) (c : Option NumL) (lj : Option (Str → Py Bool)) (cj : Option (Nat → Py Bool)) :
    mdiffN f t c lj cj = mdiffOf (compareO lj cj f t).1 (compareO lj cj f t).2 c :=
  (mdiffBody_proven f t c lj cj).2

theorem makeTableBody_proven : MakeTableBody := by
  intro h dp fromlines tolines fromdesc todesc context numlines
  unfold makeTable makePrefix intStr
  by_cases hd : (Nat.toDigits 10 dp.natAbs).length > 4300
  · simp only [hd, if_true]
  · simp only [hd, if_false]
    rw [tableBody_eq]
    simp only [mdiffN_eq]

theorem makeFileBody_proven : MakeFileBody := by
  intro h dp fromlines tolines fromdesc todesc context numlines cs
  unfold makeFile
  generalize makeTable h dp fromlines tolines fromdesc todesc context numlines = r
  obtain ⟨st, res⟩ := r
  cases res with
  | error e => rfl
  | ok t =>
    obtain ⟨n, look, w⟩ := cs
    dsimp only
    unfold nameCheck
    cases n.findIdx? isSur with
    | some i => rfl
    | none =>
      dsimp only
      by_cases h0 : n.contains 0 = true
      · simp only [h0, if_true]
      · simp only [h0, if_false, Bool.false_eq_true]
        unfold csEncode csDecode
        cases look with
        | unknown => rfl
        | nonText => rfl
        | fails e => rfl
        | text c =>
          dsimp only
          cases c.enc _ (toStr "xmlcharrefreplace") with
          | error e => rfl
          | ok r =>
            cases r with
            | notPair => rfl
            | other ty => rfl
            | bytes b => cases b <;> rfl
            | bytearray b => cases w <;> cases b <;> rfl

/-! ### Witnesses against wrong functions, each run on CPython 3.15.2 (`HtmlDiff._default_prefix = 0`) -/

/-- `HtmlDiff()`: tabsize 8, no wrap column, no `linejunk`, `IS_CHARACTER_JUNK`. -/
def hd0 : HD := hdInit (.int 8) none none (some charJunkDefault)

/-- `make_table(['a'], ['a'], context=True, numlines=0)`: no change, so `No Differences Found` (a
`make_table` that ignores `context` shows the line). -/
theorem mtW_noDiff : (makeTable hd0 0 [[97]] [[97]] [] [] true (.int 0)).2 =
    .ok
    [10, 32, 32, 32, 32, 60, 116, 97, 98, 108, 101, 32, 99, 108, 97, 115, 115, 61, 34, 100, 105, 102, 102, 34, 32, 105, 100, 61, 34, 100, 105, 102, 102, 108, 105, 98, 95, 99, 104, 103, 95, 116, 111, 48, 95, 95, 116, 111, 112, 34, 10, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 99, 101, 108, 108, 115, 112, 97, 99, 105, 110, 103, 61, 34, 48, 34, 32, 99, 101, 108, 108, 112, 97, 100, 100, 105, 110, 103, 61, 34, 48, 34, 32, 114, 117, 108, 101, 115, 61, 34, 103, 114, 111, 117, 112, 115, 34, 32, 62, 10, 32, 32, 32, 32, 32, 32, 32, 32, 60, 99, 111, 108, 103, 114, 111, 117, 112, 62, 60, 47, 99, 111, 108, 103, 114, 111, 117, 112, 62, 32, 60, 99, 111, 108, 103, 114, 111, 117, 112, 62, 60, 47, 99, 111, 108, 103, 114, 111, 117, 112, 62, 32, 60, 99, 111, 108, 103, 114, 111, 117, 112, 62, 60, 47, 99, 111, 108, 103, 114, 111, 117, 112, 62, 10, 32, 32, 32, 32, 32, 32, 32, 32, 60, 99, 111, 108, 103, 114, 111, 117, 112, 62, 60, 47, 99, 111, 108, 103, 114, 111, 117, 112, 62, 32, 60, 99, 111, 108, 103, 114, 111, 117, 112, 62, 60, 47, 99, 111, 108, 103, 114, 111, 117, 112, 62, 32, 60, 99, 111, 108, 103, 114, 111, 117, 112, 62, 60, 47, 99, 111, 108, 103, 114, 111, 117, 112, 62, 10, 32, 32, 32, 32, 32, 32, 32, 32, 10, 32, 32, 32, 32, 32, 32, 32, 32, 60, 116, 98, 111, 100, 121, 62, 10, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 60, 116, 114, 62, 60, 116, 100, 32, 99, 108, 97, 115, 115, 61, 34, 100, 105, 102, 102, 95, 110, 101, 120, 116, 34, 62, 60, 97, 32, 104, 114, 101, 102, 61, 34, 35, 100, 105, 102, 102, 108, 105, 98, 95, 99, 104, 103, 95, 116, 111, 48, 95, 95, 116, 111, 112, 34, 62, 116, 60, 47, 97, 62, 60, 47, 116, 100, 62, 60, 116, 100, 62, 60, 47, 116, 100, 62, 60, 116, 100, 62, 38, 110, 98, 115, 112, 59, 78, 111, 32, 68, 105, 102, 102, 101, 114, 101, 110, 99, 101, 115, 32, 70, 111, 117, 110, 100, 38, 110, 98, 115, 112, 59, 60, 47, 116, 100, 62, 60, 116, 100, 32, 99, 108, 97, 115, 115, 61, 34, 100, 105, 102, 102, 95, 110, 101, 120, 116, 34, 62, 60, 97, 32, 104, 114, 101, 102, 61, 34, 35, 100, 105, 102, 102, 108, 105, 98, 95, 99, 104, 103, 95, 116, 111, 48, 95, 95, 116, 111, 112, 34, 62, 116, 60, 47, 97, 62, 60, 47, 116, 100, 62, 60, 116, 100, 62, 60, 47, 116, 100, 62, 60, 116, 100, 62, 38, 110, 98, 115, 112, 59, 78, 111, 32, 68, 105, 102, 102, 101, 114, 101, 110, 99, 101, 115, 32, 70, 111, 117, 110, 100, 38, 110, 98, 115, 112, 59, 60, 47, 116, 100, 62, 60, 47, 116, 114, 62, 10, 32, 32, 32, 32, 32, 32, 32, 32, 60, 47, 116, 98, 111, 100, 121, 62, 10, 32, 32, 32, 32, 60, 47, 116, 97, 98, 108, 101, 62] := by
  decide +kernel

/-- `make_table(['a', 'b', 'c'], ['a', 'b', 'c', 'd'], context=True, numlines=0)`: the separator before
the first shown row is skipped at index 0 (emitting it there, or swapping the `diff_add`/`diff_sub`
classes, would not give this), and the prefix of the table id is `self._prefix[1]`. -/
theorem mtW_sep : (makeTable hd0 0 [[97], [98], [99]] [[97], [98], [99], [100]] [] [] true (.int 0)).2 =
    .ok
    [10, 32, 32, 32, 32, 60, 116, 97, 98, 108, 101, 32, 99, 108, 97, 115, 115, 61, 34, 100, 105, 102, 102, 34, 32, 105, 100, 61, 34, 100, 105, 102, 102, 108, 105, 98, 95, 99, 104, 103, 95, 116, 111, 48, 95, 95, 116, 111, 112, 34, 10, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 99, 101, 108, 108, 115, 112, 97, 99, 105, 110, 103, 61, 34, 48, 34, 32, 99, 101, 108, 108, 112, 97, 100, 100, 105, 110, 103, 61, 34, 48, 34, 32, 114, 117, 108, 101, 115, 61, 34, 103, 114, 111, 117, 112, 115, 34, 32, 62, 10, 32, 32, 32, 32, 32, 32, 32, 32, 60, 99, 111, 108, 103, 114, 111, 117, 112, 62, 60, 47, 99, 111, 108, 103, 114, 111, 117, 112, 62, 32, 60, 99, 111, 108, 103, 114, 111, 117, 112, 62, 60, 47, 99, 111, 108, 103, 114, 111, 117, 112, 62, 32, 60, 99, 111, 108, 103, 114, 111, 117, 112, 62, 60, 47, 99, 111, 108, 103, 114, 111, 117, 112, 62, 10, 32, 32, 32, 32, 32, 32, 32, 32, 60, 99, 111, 108, 103, 114, 111, 117, 112, 62, 60, 47, 99, 111, 108, 103, 114, 111, 117, 112, 62, 32, 60, 99, 111, 108, 103, 114, 111, 117, 112, 62, 60, 47, 99, 111, 108, 103, 114, 111, 117, 112, 62, 32, 60, 99, 111, 108, 103, 114, 111, 117, 112, 62, 60, 47, 99, 111, 108, 103, 114, 111, 117, 112, 62, 10, 32, 32, 32, 32, 32, 32, 32, 32, 10, 32, 32, 32, 32, 32, 32, 32, 32, 60, 116, 98, 111, 100, 121, 62, 10, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 60, 116, 114, 62, 60, 116, 100, 32, 99, 108, 97, 115, 115, 61, 34, 100, 105, 102, 102, 95, 110, 101, 120, 116, 34, 32, 105, 100, 61, 34, 100, 105, 102, 102, 108, 105, 98, 95, 99, 104, 103, 95, 116, 111, 48, 95, 95, 48, 34, 62, 60, 97, 32, 104, 114, 101, 102, 61, 34, 35, 100, 105, 102, 102, 108, 105, 98, 95, 99, 104, 103, 95, 116, 111, 48, 95, 95, 116, 111, 112, 34, 62, 116, 60, 47, 97, 62, 60, 47, 116, 100, 62, 60, 116, 100, 32, 99, 108, 97, 115, 115, 61, 34, 100, 105, 102, 102, 95, 104, 101, 97, 100, 101, 114, 34, 62, 60, 47, 116, 100, 62, 60, 116, 100, 32, 99, 108, 97, 115, 115, 61, 34, 100, 105, 102, 102, 95, 99, 104, 97, 110, 103, 101, 100, 34, 32, 110, 111, 119, 114, 97, 112, 61, 34, 110, 111, 119, 114, 97, 112, 34, 62, 60, 47, 116, 100, 62, 60, 116, 100, 32, 99, 108, 97, 115, 115, 61, 34, 100, 105, 102, 102, 95, 110, 101, 120, 116, 34, 62, 60, 97, 32, 104, 114, 101, 102, 61, 34, 35, 100, 105, 102, 102, 108, 105, 98, 95, 99, 104, 103, 95, 116, 111, 48, 95, 95, 116, 111, 112, 34, 62, 116, 60, 47, 97, 62, 60, 47, 116, 100, 62, 60, 116, 100, 32, 99, 108, 97, 115, 115, 61, 34, 100, 105, 102, 102, 95, 104, 101, 97, 100, 101, 114, 34, 32, 105, 100, 61, 34, 116, 111, 48, 95, 52, 34, 62, 52, 60, 47, 116, 100, 62, 60, 116, 100, 32, 99, 108, 97, 115, 115, 61, 34, 100, 105, 102, 102, 95, 99, 104, 97, 110, 103, 101, 100, 34, 32, 110, 111, 119, 114, 97, 112, 61, 34, 110, 111, 119, 114, 97, 112, 34, 62, 60, 115, 112, 97, 110, 32, 99, 108, 97, 115, 115, 61, 34, 100, 105, 102, 102, 95, 97, 100, 100, 34, 62, 100, 60, 47, 115, 112, 97, 110, 62, 60, 47, 116, 100, 62, 60, 47, 116, 114, 62, 10, 32, 32, 32, 32, 32, 32, 32, 32, 60, 47, 116, 98, 111, 100, 121, 62, 10, 32, 32, 32, 32, 60, 47, 116, 97, 98, 108, 101, 62] := by
  decide +kernel

/-- `HtmlDiff(wrapcolumn=0)`: `0` is falsy, so no wrapping (testing `is not None` would wrap at 0 and hit
the recursion limit). -/
theorem mtW_wc0 : (makeTable (hdInit (.int 8) (some 0) none (some charJunkDefault)) 0 [[97, 98, 99]] [[97, 98, 99]]
    [] [] false (.int 5)).2 = .ok
    [10, 32, 32, 32, 32, 60, 116, 97, 98, 108, 101, 32, 99, 108, 97, 115, 115, 61, 34, 100, 105, 102, 102, 34, 32, 105, 100, 61, 34, 100, 105, 102, 102, 108, 105, 98, 95, 99, 104, 103, 95, 116, 111, 48, 95, 95, 116, 111, 112, 34, 10, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 99, 101, 108, 108, 115, 112, 97, 99, 105, 110, 103, 61, 34, 48, 34, 32, 99, 101, 108, 108, 112, 97, 100, 100, 105, 110, 103, 61, 34, 48, 34, 32, 114, 117, 108, 101, 115, 61, 34, 103, 114, 111, 117, 112, 115, 34, 32, 62, 10, 32, 32, 32, 32, 32, 32, 32, 32, 60, 99, 111, 108, 103, 114, 111, 117, 112, 62, 60, 47, 99, 111, 108, 103, 114, 111, 117, 112, 62, 32, 60, 99, 111, 108, 103, 114, 111, 117, 112, 62, 60, 47, 99, 111, 108, 103, 114, 111, 117, 112, 62, 32, 60, 99, 111, 108, 103, 114, 111, 117, 112, 62, 60, 47, 99, 111, 108, 103, 114, 111, 117, 112, 62, 10, 32, 32, 32, 32, 32, 32, 32, 32, 60, 99, 111, 108, 103, 114, 111, 117, 112, 62, 60, 47, 99, 111, 108, 103, 114, 111, 117, 112, 62, 32, 60, 99, 111, 108, 103, 114, 111, 117, 112, 62, 60, 47, 99, 111, 108, 103, 114, 111, 117, 112, 62, 32, 60, 99, 111, 108, 103, 114, 111, 117, 112, 62, 60, 47, 99, 111, 108, 103, 114, 111, 117, 112, 62, 10, 32, 32, 32, 32, 32, 32, 32, 32, 10, 32, 32, 32, 32, 32, 32, 32, 32, 60, 116, 98, 111, 100, 121, 62, 10, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 60, 116, 114, 62, 60, 116, 100, 32, 99, 108, 97, 115, 115, 61, 34, 100, 105, 102, 102, 95, 110, 101, 120, 116, 34, 62, 60, 97, 32, 104, 114, 101, 102, 61, 34, 35, 100, 105, 102, 102, 108, 105, 98, 95, 99, 104, 103, 95, 116, 111, 48, 95, 95, 116, 111, 112, 34, 62, 116, 60, 47, 97, 62, 60, 47, 116, 100, 62, 60, 116, 100, 32, 99, 108, 97, 115, 115, 61, 34, 100, 105, 102, 102, 95, 104, 101, 97, 100, 101, 114, 34, 32, 105, 100, 61, 34, 102, 114, 111, 109, 48, 95, 49, 34, 62, 49, 60, 47, 116, 100, 62, 60, 116, 100, 32, 110, 111, 119, 114, 97, 112, 61, 34, 110, 111, 119, 114, 97, 112, 34, 62, 97, 98, 99, 60, 47, 116, 100, 62, 60, 116, 100, 32, 99, 108, 97, 115, 115, 61, 34, 100, 105, 102, 102, 95, 110, 101, 120, 116, 34, 62, 60, 97, 32, 104, 114, 101, 102, 61, 34, 35, 100, 105, 102, 102, 108, 105, 98, 95, 99, 104, 103, 95, 116, 111, 48, 95, 95, 116, 111, 112, 34, 62, 116, 60, 47, 97, 62, 60, 47, 116, 100, 62, 60, 116, 100, 32, 99, 108, 97, 115, 115, 61, 34, 100, 105, 102, 102, 95, 104, 101, 97, 100, 101, 114, 34, 32, 105, 100, 61, 34, 116, 111, 48, 95, 49, 34, 62, 49, 60, 47, 116, 100, 62, 60, 116, 100, 32, 110, 111, 119, 114, 97, 112, 61, 34, 110, 111, 119, 114, 97, 112, 34, 62, 97, 98, 99, 60, 47, 116, 100, 62, 60, 47, 116, 114, 62, 10, 32, 32, 32, 32, 32, 32, 32, 32, 60, 47, 116, 98, 111, 100, 121, 62, 10, 32, 32, 32, 32, 60, 47, 116, 97, 98, 108, 101, 62] := by
  decide +kernel

/-- A `todesc` alone makes the header row (requiring both descriptions would not). -/
theorem mtW_todesc : (makeTable hd0 0 [] [] [] [116] false (.int 5)).2 = .ok
    [10, 32, 32, 32, 32, 60, 116, 97, 98, 108, 101, 32, 99, 108, 97, 115, 115, 61, 34, 100, 105, 102, 102, 34, 32, 105, 100, 61, 34, 100, 105, 102, 102, 108, 105, 98, 95, 99, 104, 103, 95, 116, 111, 48, 95, 95, 116, 111, 112, 34, 10, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 99, 101, 108, 108, 115, 112, 97, 99, 105, 110, 103, 61, 34, 48, 34, 32, 99, 101, 108, 108, 112, 97, 100, 100, 105, 110, 103, 61, 34, 48, 34, 32, 114, 117, 108, 101, 115, 61, 34, 103, 114, 111, 117, 112, 115, 34, 32, 62, 10, 32, 32, 32, 32, 32, 32, 32, 32, 60, 99, 111, 108, 103, 114, 111, 117, 112, 62, 60, 47, 99, 111, 108, 103, 114, 111, 117, 112, 62, 32, 60, 99, 111, 108, 103, 114, 111, 117, 112, 62, 60, 47, 99, 111, 108, 103, 114, 111, 117, 112, 62, 32, 60, 99, 111, 108, 103, 114, 111, 117, 112, 62, 60, 47, 99, 111, 108, 103, 114, 111, 117, 112, 62, 10, 32, 32, 32, 32, 32, 32, 32, 32, 60, 99, 111, 108, 103, 114, 111, 117, 112, 62, 60, 47, 99, 111, 108, 103, 114, 111, 117, 112, 62, 32, 60, 99, 111, 108, 103, 114, 111, 117, 112, 62, 60, 47, 99, 111, 108, 103, 114, 111, 117, 112, 62, 32, 60, 99, 111, 108, 103, 114, 111, 117, 112, 62, 60, 47, 99, 111, 108, 103, 114, 111, 117, 112, 62, 10, 32, 32, 32, 32, 32, 32, 32, 32, 60, 116, 104, 101, 97, 100, 62, 60, 116, 114, 62, 60, 116, 104, 32, 99, 108, 97, 115, 115, 61, 34, 100, 105, 102, 102, 95, 110, 101, 120, 116, 34, 62, 60, 98, 114, 32, 47, 62, 60, 47, 116, 104, 62, 60, 116, 104, 32, 99, 111, 108, 115, 112, 97, 110, 61, 34, 50, 34, 32, 99, 108, 97, 115, 115, 61, 34, 100, 105, 102, 102, 95, 104, 101, 97, 100, 101, 114, 34, 62, 60, 47, 116, 104, 62, 60, 116, 104, 32, 99, 108, 97, 115, 115, 61, 34, 100, 105, 102, 102, 95, 110, 101, 120, 116, 34, 62, 60, 98, 114, 32, 47, 62, 60, 47, 116, 104, 62, 60, 116, 104, 32, 99, 111, 108, 115, 112, 97, 110, 61, 34, 50, 34, 32, 99, 108, 97, 115, 115, 61, 34, 100, 105, 102, 102, 95, 104, 101, 97, 100, 101, 114, 34, 62, 116, 60, 47, 116, 104, 62, 60, 47, 116, 114, 62, 60, 47, 116, 104, 101, 97, 100, 62, 10, 32, 32, 32, 32, 32, 32, 32, 32, 60, 116, 98, 111, 100, 121, 62, 10, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 60, 116, 114, 62, 60, 116, 100, 32, 99, 108, 97, 115, 115, 61, 34, 100, 105, 102, 102, 95, 110, 101, 120, 116, 34, 62, 60, 97, 32, 104, 114, 101, 102, 61, 34, 35, 100, 105, 102, 102, 108, 105, 98, 95, 99, 104, 103, 95, 116, 111, 48, 95, 95, 116, 111, 112, 34, 62, 116, 60, 47, 97, 62, 60, 47, 116, 100, 62, 60, 116, 100, 62, 60, 47, 116, 100, 62, 60, 116, 100, 62, 38, 110, 98, 115, 112, 59, 69, 109, 112, 116, 121, 32, 70, 105, 108, 101, 38, 110, 98, 115, 112, 59, 60, 47, 116, 100, 62, 60, 116, 100, 32, 99, 108, 97, 115, 115, 61, 34, 100, 105, 102, 102, 95, 110, 101, 120, 116, 34, 62, 60, 97, 32, 104, 114, 101, 102, 61, 34, 35, 100, 105, 102, 102, 108, 105, 98, 95, 99, 104, 103, 95, 116, 111, 48, 95, 95, 116, 111, 112, 34, 62, 116, 60, 47, 97, 62, 60, 47, 116, 100, 62, 60, 116, 100, 62, 60, 47, 116, 100, 62, 60, 116, 100, 62, 38, 110, 98, 115, 112, 59, 69, 109, 112, 116, 121, 32, 70, 105, 108, 101, 38, 110, 98, 115, 112, 59, 60, 47, 116, 100, 62, 60, 47, 116, 114, 62, 10, 32, 32, 32, 32, 32, 32, 32, 32, 60, 47, 116, 98, 111, 100, 121, 62, 10, 32, 32, 32, 32, 60, 47, 116, 97, 98, 108, 101, 62] := by
  decide +kernel

/-- `_make_prefix` runs before `_tab_newline_replace`: with a `tabsize` that is no int the call raises, and
the prefix is already made and the class attribute bumped (prefixing after the tab pass would not). -/
theorem mtW_prefixFirst :
    let r := makeTable (hdInit (.other "X") none none (some charJunkDefault)) 0 [[97]] [[97]] [] [] false (.int 5)
    r.2 = .error (.typeError "'X' object cannot be interpreted as an integer") ∧ r.1.2 = 1 ∧
      r.1.1.pfx = some (toStr "from0_", toStr "to0_") := by
  decide +kernel

/-- The tab replace runs over the whole table, the descriptions included (`f\tx` becomes `f&nbsp;x`). -/
theorem mtW_tab : (makeTable hd0 0 [] [] [102, 9, 120] [] false (.int 5)).2 = .ok
    [10, 32, 32, 32, 32, 60, 116, 97, 98, 108, 101, 32, 99, 108, 97, 115, 115, 61, 34, 100, 105, 102, 102, 34, 32, 105, 100, 61, 34, 100, 105, 102, 102, 108, 105, 98, 95, 99, 104, 103, 95, 116, 111, 48, 95, 95, 116, 111, 112, 34, 10, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 99, 101, 108, 108, 115, 112, 97, 99, 105, 110, 103, 61, 34, 48, 34, 32, 99, 101, 108, 108, 112, 97, 100, 100, 105, 110, 103, 61, 34, 48, 34, 32, 114, 117, 108, 101, 115, 61, 34, 103, 114, 111, 117, 112, 115, 34, 32, 62, 10, 32, 32, 32, 32, 32, 32, 32, 32, 60, 99, 111, 108, 103, 114, 111, 117, 112, 62, 60, 47, 99, 111, 108, 103, 114, 111, 117, 112, 62, 32, 60, 99, 111, 108, 103, 114, 111, 117, 112, 62, 60, 47, 99, 111, 108, 103, 114, 111, 117, 112, 62, 32, 60, 99, 111, 108, 103, 114, 111, 117, 112, 62, 60, 47, 99, 111, 108, 103, 114, 111, 117, 112, 62, 10, 32, 32, 32, 32, 32, 32, 32, 32, 60, 99, 111, 108, 103, 114, 111, 117, 112, 62, 60, 47, 99, 111, 108, 103, 114, 111, 117, 112, 62, 32, 60, 99, 111, 108, 103, 114, 111, 117, 112, 62, 60, 47, 99, 111, 108, 103, 114, 111, 117, 112, 62, 32, 60, 99, 111, 108, 103, 114, 111, 117, 112, 62, 60, 47, 99, 111, 108, 103, 114, 111, 117, 112, 62, 10, 32, 32, 32, 32, 32, 32, 32, 32, 60, 116, 104, 101, 97, 100, 62, 60, 116, 114, 62, 60, 116, 104, 32, 99, 108, 97, 115, 115, 61, 34, 100, 105, 102, 102, 95, 110, 101, 120, 116, 34, 62, 60, 98, 114, 32, 47, 62, 60, 47, 116, 104, 62, 60, 116, 104, 32, 99, 111, 108, 115, 112, 97, 110, 61, 34, 50, 34, 32, 99, 108, 97, 115, 115, 61, 34, 100, 105, 102, 102, 95, 104, 101, 97, 100, 101, 114, 34, 62, 102, 38, 110, 98, 115, 112, 59, 120, 60, 47, 116, 104, 62, 60, 116, 104, 32, 99, 108, 97, 115, 115, 61, 34, 100, 105, 102, 102, 95, 110, 101, 120, 116, 34, 62, 60, 98, 114, 32, 47, 62, 60, 47, 116, 104, 62, 60, 116, 104, 32, 99, 111, 108, 115, 112, 97, 110, 61, 34, 50, 34, 32, 99, 108, 97, 115, 115, 61, 34, 100, 105, 102, 102, 95, 104, 101, 97, 100, 101, 114, 34, 62, 60, 47, 116, 104, 62, 60, 47, 116, 114, 62, 60, 47, 116, 104, 101, 97, 100, 62, 10, 32, 32, 32, 32, 32, 32, 32, 32, 60, 116, 98, 111, 100, 121, 62, 10, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 60, 116, 114, 62, 60, 116, 100, 32, 99, 108, 97, 115, 115, 61, 34, 100, 105, 102, 102, 95, 110, 101, 120, 116, 34, 62, 60, 97, 32, 104, 114, 101, 102, 61, 34, 35, 100, 105, 102, 102, 108, 105, 98, 95, 99, 104, 103, 95, 116, 111, 48, 95, 95, 116, 111, 112, 34, 62, 116, 60, 47, 97, 62, 60, 47, 116, 100, 62, 60, 116, 100, 62, 60, 47, 116, 100, 62, 60, 116, 100, 62, 38, 110, 98, 115, 112, 59, 69, 109, 112, 116, 121, 32, 70, 105, 108, 101, 38, 110, 98, 115, 112, 59, 60, 47, 116, 100, 62, 60, 116, 100, 32, 99, 108, 97, 115, 115, 61, 34, 100, 105, 102, 102, 95, 110, 101, 120, 116, 34, 62, 60, 97, 32, 104, 114, 101, 102, 61, 34, 35, 100, 105, 102, 102, 108, 105, 98, 95, 99, 104, 103, 95, 116, 111, 48, 95, 95, 116, 111, 112, 34, 62, 116, 60, 47, 97, 62, 60, 47, 116, 100, 62, 60, 116, 100, 62, 60, 47, 116, 100, 62, 60, 116, 100, 62, 38, 110, 98, 115, 112, 59, 69, 109, 112, 116, 121, 32, 70, 105, 108, 101, 38, 110, 98, 115, 112, 59, 60, 47, 116, 100, 62, 60, 47, 116, 114, 62, 10, 32, 32, 32, 32, 32, 32, 32, 32, 60, 47, 116, 98, 111, 100, 121, 62, 10, 32, 32, 32, 32, 60, 47, 116, 97, 98, 108, 101, 62] := by
  decide +kernel

/-! Codecs registered by a search function for the `make_file` witnesses (`HtmlDiff().make_file(['a'], ['b'],
charset=...)`, each run on 3.15.2, and against copies of `difflib.py` with `make_file` changed). -/

/-- `pfx-tag`: the encoder returns `b'A'` for `'xmlcharrefreplace'`, `b'B'` for any other handler; the
decoder returns the bytes as Latin-1 with `'!'` appended. -/
def tagC : TextCodec where
  enc _ e := .ok (.bytes (if e = toStr "xmlcharrefreplace" then [65] else [66]))
  dec b := .ok (.str (b ++ [33]))

/-- A decoder that raises `ValueError('d')`, with an encoder giving `b` (or a bytearray). -/
def rawC (b : List Nat) (ba : Bool) : TextCodec where
  enc _ _ := .ok (if ba then .bytearray b else .bytes b)
  dec _ := .error (.valueError "d")

def csOf (n : String) (l : Lookup) (w : Bool := false) : Charset := ⟨toStr n, l, w⟩

/-- `'A!'`: the document goes through the encoder with `'xmlcharrefreplace'` and its bytes through the
decoder. Rejects a `make_file` that substitutes character references itself (`'&#..;'` text, no codec
call), one that skips the decode (`b'A'`), and the strict handler (`'B!'`). -/
theorem mfW_codec : (makeFile hd0 0 [[97]] [[98]] [] [] false (.int 5) (csOf "pfx-tag" (.text tagC))).2 =
    .ok [65, 33] := by
  decide +kernel

/-- Empty bytes decode to `''` without the decoder, which would raise. -/
theorem mfW_empty : (makeFile hd0 0 [[97]] [[98]] [] [] false (.int 5) (csOf "pfx-empty" (.text (rawC [] false)))).2 =
    .ok [] := by
  decide +kernel

/-- The decoder's exception passes through (a `make_file` without the decode returns `b'A'`). -/
theorem mfW_decErr : (makeFile hd0 0 [[97]] [[98]] [] [] false (.int 5) (csOf "pfx-decerr" (.text (rawC [65] false)))).2 =
    .error (.valueError "d") := by
  decide +kernel

/-- A bytearray from the encoder, under `warnings.simplefilter('error')`: the `RuntimeWarning`. -/
theorem mfW_bytearray :
    (makeFile hd0 0 [[97]] [[98]] [] [] false (.int 5) (csOf "pfx-ba" (.text (rawC [65] true)) true)).2 =
    .error (.named "RuntimeWarning"
      "encoder pfx-ba returned bytearray instead of bytes; use codecs.encode() to encode to arbitrary types") := by
  decide +kernel

/-- A NUL in the name: `ValueError` from the argument check, before any lookup. -/
theorem mfW_nul : (makeFile hd0 0 [[97]] [[98]] [] [] false (.int 5) (csOf "a\x00b" .unknown)).2 =
    .error (.valueError "embedded null character") := by
  decide +kernel

/-- An unknown charset raises the `LookupError` after `make_table` has made the prefix (looking the codec up
first would leave the class attribute at 0). -/
theorem mfW_lookup :
    let r := makeFile hd0 0 [[97]] [[97]] [] [] false (.int 5) (csOf "nope" .unknown)
    r.2 = .error (.named "LookupError" "unknown encoding: nope") ∧ r.1.2 = 1 := by
  decide +kernel

/-! ### `_mdiff` witnesses (`list(_mdiff(a, b, context))`, each run on 3.15.2 and against copies of
`difflib.py` with `_mdiff` changed) -/

/-- `context=0` around a change at the third pair: the separator, then that pair. Rejects an `_mdiff` with no
context separator. -/
theorem mdW_sep :
    let r := mdiffN [[97], [98], [99]] [[97], [98], [120]] (some (.int 0)) none (some charJunkDefault)
    r.1 = [(none, none, none), (some (.int 3, [0, 45, 99, 1]), some (.int 3, [0, 43, 120, 1]), some true)] ∧ r.2 = .ok () := by
  decide +kernel

/-- `'- a'`, `'  b'`: the deletion is paired with the blank `('', '\n')` (rejects `num_blanks_to_yield`
set to `num_blanks_pending` instead of one less), and the line numbers count each side (rejects
numbering an unmarked line one low). -/
theorem mdW_blank :
    let r := mdiffN [[97], [98]] [[98]] none none (some charJunkDefault)
    r.1 = [(some (.int 1, [0, 45, 97, 1]), some (.str [], [10]), some true),
      (some (.int 2, [98]), some (.int 1, [98]), some false)] ∧ r.2 = .ok () := by
  decide +kernel

/-- `'- ab'`, `'+ abx'`, `'? ++'`: the intraline marker is the `'+'` of the `'? '` line (rejects marking every
span `'\0^'`). -/
theorem mdW_mark :
    let r := mdiffN [[97, 98], [99, 100]] [[97, 98, 120], [99, 100, 120]] none none (some charJunkDefault)
    r.1 = [(some (.int 1, [97, 98]), some (.int 1, [97, 98, 0, 43, 120, 1]), some true),
      (some (.int 2, [99, 100]), some (.int 2, [99, 100, 0, 43, 120, 1]), some true)] ∧ r.2 = .ok () := by
  decide +kernel

/-- `context=1` around a change at the fourth pair: the separator, one pair before and one after (rejects
writing `context - 1` fewer lines after the change). -/
theorem mdW_window :
    let r := mdiffN [[97], [98], [99], [100], [101], [102]] [[97], [98], [99], [88], [101], [102]] (some (.int 1)) none
      (some charJunkDefault)
    r.1 = [(none, none, none), (some (.int 3, [99]), some (.int 3, [99]), some false),
      (some (.int 4, [0, 45, 100, 1]), some (.int 4, [0, 43, 88, 1]), some true),
      (some (.int 5, [101]), some (.int 5, [101]), some false)] ∧ r.2 = .ok () := by
  decide +kernel

end PyLean.TextLibs.Difflib

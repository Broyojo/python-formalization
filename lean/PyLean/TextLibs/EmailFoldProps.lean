import PyLean.TextLibs.EmailFold
import PyLean.TextLibs.EmailRefute

/-!
Properties of header folding (`_refold_parse_tree` and below, Lib/email/_header_value_parser.py
:2820-3141, CPython 3.15.2), through `BaseHeader.fold` (Lib/email/headerregistry.py:225-253).

What folding promises. `BaseHeader.fold`: "The returned value is an ASCII-only string possibly
containing linesep characters, and ending with a linesep character" (headerregistry.py:236-238),
folded "according to RFC5322 rules" (:228): a line break is `policy.linesep` followed by a space
or tab. `policy.verify_generated_headers` (Doc/library/email.policy.rst:230-238) exists to refuse
"a header that is improperly folded or delimited, such that it would be parsed as multiple
headers or joined with adjacent data", and `header_store_parse` refuses a value with CR or LF
(Lib/email/policy.py:141-144).

The refuted statements are about address headers (`get_address_list`, the `value_parser` of
`AddressHeader`, headerregistry.py:338-345, which asserts that nothing is left) for values with
no CR or LF at all, which `msg[name] = value` accepts.
-/

namespace PyLean.TextLibs.Email

open PyLean.UnicodeObj

/-- No CR and no LF. -/
def noCrLf (s : Str) : Bool := !s.any (fun c => c == 10 || c == 13)

/-- `s` without its last `k` characters (`s[:-k]` for `k > 0`). -/
def dropEnd (k : Nat) (s : Str) : Str := s.take (s.length - k)

/-- Scanning left to right, every CR and LF of `s` is inside an occurrence of `ls` (fuel: one
step per character). -/
def noBareNlF (ls : Str) : Nat → Str → Bool
  | 0, _ => true
  | _ + 1, [] => true
  | f + 1, c :: cs =>
    if !ls.isEmpty && ls.isPrefixOf (c :: cs) then noBareNlF ls f ((c :: cs).drop ls.length)
    else if c == 10 || c == 13 then false else noBareNlF ls f cs

def noBareNl (ls s : Str) : Bool := noBareNlF ls (s.length + 1) s

/-- Every occurrence of `ls` in `s` is followed by a space or tab. -/
def contWspF (ls : Str) : Nat → Str → Bool
  | 0, _ => true
  | _ + 1, [] => true
  | f + 1, c :: cs =>
    if !ls.isEmpty && ls.isPrefixOf (c :: cs) then
      headIs isWsp ((c :: cs).drop ls.length) && contWspF ls f ((c :: cs).drop ls.length)
    else contWspF ls f cs

def contWsp (ls s : Str) : Bool := contWspF ls (s.length + 1) s

/-- `BaseHeader.fold` of an address header whose value `v` `get_address_list` reads whole: the
folded text, or the exception; `none` when the value does not parse whole (the header class
would fail its assertion first). -/
def foldAddr (cfg : Cfg) (pol : Pol) (n fuel : Nat) (name v : Str) : Option (FPy Str) :=
  match getAddressList cfg n v with
  | .ok (t, []) => some (headerFold cfg pol fuel name t)
  | _ => none

def foldAddrStr (cfg : Cfg) (pol : Pol) (n fuel : Nat) (name v : Str) : Option Str :=
  match foldAddr cfg pol n fuel name v with
  | some (.ok s) => some s
  | _ => none

def foldAddrErr (cfg : Cfg) (pol : Pol) (n fuel : Nat) (name v : Str) : Option FExc :=
  match foldAddr cfg pol n fuel name v with
  | some (.error e) => some e
  | _ => none

/-- `_ew.decode` for the one encoded word of the counterexample: `=?utf-8?q?b=0A?=` is
`('b\n', 'utf-8', '', [])` (checked on 3.15.2); everything else is rejected. -/
def cfgNl : Cfg :=
  { dec := fun s => if s = S "=?utf-8?q?b=0A?=" then .ok (S "b\n") (S "utf-8") [] [] else .caught }

theorem cfgNl_safe : DecSafe cfgNl := by
  intro s c m h
  simp only [cfgNl] at h
  split at h <;> cases h

/-- `email.policy.SMTP`: `max_line_length` 78, `utf8` false, `linesep` CRLF. -/
def polSMTP : Pol := { mll := 78, utf8 := false, linesep := [13, 10] }
/-- `email.policy.default`. -/
def polDefault : Pol := { mll := 78, utf8 := false, linesep := [10] }

/-! ## No bare CR or LF -/

/-- For every address-header value with no CR and no LF, every `_ew.decode` that raises nothing
`get_encoded_word` does not catch, every header name without CR or LF, and every policy whose
linesep is LF or CRLF, the folded header has a CR or LF only as part of a linesep. -/
def FoldNoBareNewline : Prop :=
  ∀ (cfg : Cfg) (pol : Pol) (n fuel : Nat) (name v out : Str),
    DecSafe cfg → (pol.linesep = [10] ∨ pol.linesep = [13, 10]) → noCrLf v = true →
    noCrLf name = true → foldAddrStr cfg pol n fuel name v = some out →
    noBareNl pol.linesep out = true

/-- `To: a@=?utf-8?q?b=0A?=` under the SMTP policy folds to `To: a@b\n\r\n`: the domain holds the
decoded `b\n`; the mailbox must be encoded (its text holds a newline) but its `AddrSpec` may not
be, so `_refold_with_ew` folds the mailbox on its own (`_refold_without_ew` for the addr-spec)
and keeps the result because CRLF does not occur in it (:2958). -/
theorem fold_bareLf :
    foldAddrStr cfgNl polSMTP 200 400 (S "To") (S "a@=?utf-8?q?b=0A?=") = some (S "To: a@b\n\r\n") := by
  decide +kernel

theorem foldNoBareNewline_refuted : ¬ FoldNoBareNewline := by
  intro h
  have := h cfgNl polSMTP 200 400 (S "To") (S "a@=?utf-8?q?b=0A?=") _ cfgNl_safe
    (Or.inr rfl) (by decide +kernel) (by decide +kernel) fold_bareLf
  exact absurd this (by decide +kernel)

/-! ## Continuation lines start with whitespace -/

/-- For every address-header value with no CR and no LF, every such `_ew.decode` and header
name, and every policy whose linesep is LF or CRLF, every line break of the folded header but the
last is followed by a space or tab. -/
def FoldContinuationFws : Prop :=
  ∀ (cfg : Cfg) (pol : Pol) (n fuel : Nat) (name v out : Str),
    DecSafe cfg → (pol.linesep = [10] ∨ pol.linesep = [13, 10]) → noCrLf v = true →
    noCrLf name = true → foldAddrStr cfg pol n fuel name v = some out →
    contWsp pol.linesep (dropEnd pol.linesep.length out) = true

/-- `x@yyy…,Bøb <a@b>` (66 `y`s, no space after the comma). -/
def vNoFws : Str := S "x@" ++ List.replicate 66 121 ++ S ",B" ++ [0xF8] ++ S "b <a@b>"

/-- The name-addr must be encoded and its angle-addr may not be, so it is folded on its own
(`_fold_as_ew` encodes `Bøb`); the result fits on a line but not on the current one, and the
current line ends in `,`, so the new line starts with no whitespace (:2961-2965). -/
theorem fold_noFws :
    foldAddrStr cfgCaught polDefault 400 800 (S "To") vNoFws =
      some (S "To: x@" ++ List.replicate 66 121 ++ S ",\n=?utf-8?q?B=C3=B8b?= <a@b>\n") := by
  decide +kernel

theorem foldContinuationFws_refuted : ¬ FoldContinuationFws := by
  intro h
  have := h cfgCaught polDefault 400 800 (S "To") vNoFws _ cfgCaught_safe
    (Or.inl rfl) (by decide +kernel) (by decide +kernel) fold_noFws
  exact absurd this (by decide +kernel)

/-! ## `startswith_fws` on an empty token list -/

/-- For every address-header value with no CR and no LF and every such `_ew.decode`, folding
does not raise `IndexError`. -/
def FoldNoIndexError : Prop :=
  ∀ (cfg : Cfg) (pol : Pol) (n fuel : Nat) (name v : Str),
    DecSafe cfg → noCrLf v = true →
    foldAddrErr cfg pol n fuel name v ≠ some (.base listIndexError)

/-- `Reply-To: WWW…W(` (76 `W`s). -/
def vEmptyComment : Str := List.replicate 76 87 ++ S "("

/-- The unclosed comment is an empty `Comment` heading the CFWS after the word; the part does
not fit, the line has no trailing whitespace, and `TokenList.startswith_fws` indexes the empty
comment (:157-158). -/
theorem fold_emptyComment :
    foldAddrErr cfgCaught polDefault 400 800 (S "Reply-To") vEmptyComment =
      some (.base listIndexError) := by
  decide +kernel

theorem foldNoIndexError_refuted : ¬ FoldNoIndexError := fun h =>
  h cfgCaught polDefault 400 800 (S "Reply-To") vEmptyComment cfgCaught_safe (by decide +kernel)
    fold_emptyComment

end PyLean.TextLibs.Email

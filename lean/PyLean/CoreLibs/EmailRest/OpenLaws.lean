import PyLean.TextLibs.EmailAccessAddr
import PyLean.CoreLibs.EmailRest.HeaderReg
import PyLean.CoreLibs.EmailRest.TextLaw
import PyLean.CoreLibs.EmailRest.Header

/-! Two statements that have no proof: a header line is read back, and an address is read back. An example of each is run in Lean, so that the worlds are known to be able to answer. -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.EmailRest

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (cs)

/-! ### decode_header -/

/-- An encoded word of a charset, `q` or `b`, and a payload -/
def ewLine (c : T) (b : Bool) (p : T) : T := cs "=?" ++ c ++ (if b = true then cs "?b?" else cs "?q?") ++ p ++ cs "?="
/-- `ecre.split`, `splitlines`, and the two decoders are functions; a variable that holds a list is a list of the state. -/
def wordOut (split lines : T → List T) (q b : T → T) : Out' (List Val) where
  attr n _ _ := .obj n
  setattr _ _ _ s := s
  call n a s := match n, a with
    | "ecre.search(_)", _ => (.ok (.bool true), s)
    | "_.isspace()", [.str t] => (.ok (.bool (!t.isEmpty && t.all fun c => c = 32 || c = 9)), s)
    | "_.splitlines()", [.str t] => (.ok (.lst ((lines t).map .str)), s)
    | "ecre.split(_)", [.str t] => (.ok (.obj "parts"), (split t).map .str)
    | "_.pop(_)", [_, .int 0] => (match s with | x :: r => (.ok x, r) | [] => (.error (.exc "IndexError" []), s))
    | "_.lstrip()", [.str t] => (.ok (.str (t.dropWhile fun c => c = 32 || c = 9)), s)
    | "_.lower()", [.str t] => (.ok (.str (t.map fun c => if 65 ≤ c ∧ c ≤ 90 then c + 32 else c)), s)
    | "email.quoprimime.header_decode(_)", [.str t] => (.ok (.str (q t)), s)
    | "email.base64mime.decode(_)", [.str t] => (.ok (.str (b t)), s)
    | "bytes(_, _)", [.str t, _] => (.ok (.str t), s)
    | "_[:_]", [.str t, .int i] => (.ok (.str (t.take i.toNat)), s)
    | "_ += _", [.str x, .str y] | "_ + _", [.str x, .str y] => (.ok (.str (x ++ y)), s)
    | _, _ => (.error (.exc "TypeError" []), s)
  num n a _ := match a with | [.str t] => t.length | _ => 0
  test n a _ := match n, a with
    | "_ == _", [.str a, .str b] => decide (a = b)
    | "_ != _", [.str a, .str b] => decide (a ≠ b)
    | "_ != _", [.none, .none] => false
    | "_ != _", _ => true
    | _, _ => false
  same _ _ := false
  isExc _ _ := false
  view v s := match v with | .obj "parts" => some s | _ => none
def wordW (split lines : T → List T) (q b : T → T) : World (Store (List Val)) Val := { (wordOut split lines q b).W with truth := fun v => fun u => (.ok (match v with | .obj "parts" => !u.s.isEmpty | v => v.truth), u) }
/-- For every charset name in lower case and all lines of encoded words of it, each with a blank before it, as `feed` writes them after the first: `decode_header` gives one pair, the payloads decoded and put together, and the name; if `ecre.split` splits a line with one word into the text before it, the charset, the letter, the payload and the text after it, every payload in base64 has a length that is a multiple of 4, and no payload between two others is only blanks. -/
def WordsAreRead : Prop := ∀ (split lines : T → List T) (q b : T → T) (header c : T) (ps : List (Bool × T)) (n : Nat),
  lines header = ps.map (fun p => 32 :: ewLine c p.1 p.2) → ps ≠ [] → ps.length + 3 < n → c ≠ [] → c.map (fun x => if 65 ≤ x ∧ x ≤ 90 then x + 32 else x) = c →
  (∀ p ∈ ps, split (32 :: ewLine c p.1 p.2) = [[32], c, if p.1 = true then [98] else [113], p.2, []] ∧ (p.1 = true → p.2.length % 4 = 0)) →
  (∀ p ∈ ps.tail.dropLast, p.2 = [] ∨ p.2.any (fun c => c != 32 && c != 9) = true) →
  (decodeHeader (wordW split lines q b) n (.str header) ⟨[], []⟩).1 = .ok (.lst [.tup [.str (ps.flatMap fun p => if p.1 = true then b p.2 else q p.2), .str c]])
def pairIn (r : Except Val Val) : Option (T × T) := match r with | .ok (.lst [.tup [.str a, .str b]]) => some (a, b) | _ => none
theorem wordsAreRead_example : pairIn (decodeHeader (wordW (fun t => if t = 32 :: ewLine (cs "x") false [65] then [[32], cs "x", [113], [65], []] else [[32], cs "x", [98], cs "QUJD", []]) (fun _ => [32 :: ewLine (cs "x") false [65], 32 :: ewLine (cs "x") true (cs "QUJD")]) (fun t => t) (fun _ => [66])) 9 (.str []) ⟨[], []⟩).1 = some ([65, 66], cs "x") := by decide +kernel

/-- Why no payload in the middle is only blanks: `=?x?q? ?=` between two words is dropped (header.py:108-113); no encoder writes it, `encode_q` has `_` for a blank. -/
theorem wordsAreRead_blank : pairIn (decodeHeader (wordW (fun t => if t = 32 :: ewLine (cs "x") false [65] then [[32], cs "x", [113], [65], []] else [[32], cs "x", [113], [32], []]) (fun _ => [32 :: ewLine (cs "x") false [65], 32 :: ewLine (cs "x") false [32], 32 :: ewLine (cs "x") false [65]]) (fun t => t) (fun t => t)) 9 (.str []) ⟨[], []⟩).1 = some ([65, 65], cs "x") := by decide +kernel

/-! ### str of an Address -/

open PyLean.TextLibs.Email (isSpecial isDotAtomEnd quoteString cfgCaught getMailbox Tok)
/-- An address with its three fields; `spec` is what its property `addr_spec` gives. -/
def addrOut (d u h spec : T) : Out' Unit where
  attr n _ _ := match n with | "display_name" => .str d | "username" => .str u | "domain" => .str h | "addr_spec" => .str spec | n => .obj n
  setattr _ _ _ s := s
  call n a s := match n, a with
    | "parser.SPECIALS.isdisjoint(_)", [.str t] => (.ok (.bool (!t.any isSpecial)), s)
    | "parser.DOT_ATOM_ENDS.isdisjoint(_)", [.str t] => (.ok (.bool (!t.any isDotAtomEnd)), s)
    | "parser.quote_string(_)", [.str t] => (.ok (.str (quoteString t)), s)
    | "_ + _", [.str x, .str y] => (.ok (.str (x ++ y)), s)
    | "_.format(_, _)", [_, .str x, .str y] => (.ok (.str (x ++ cs " <" ++ y ++ cs ">")), s)
    | _, _ => (.error (.exc "TypeError" []), s)
  num _ _ _ := 0
  test n a _ := match n, a with
    | "_ == _", [.str a, .str b] => decide (a = b)
    | _, _ => false
  same _ _ := false
  isExc _ _ := false
  view _ _ := none
def textIn (r : Except Val Val × Store Unit) : T := match r.1 with | .ok (.str t) => t | _ => []
/-- `str(Address(d, u, h))`, by the mirrored bodies of `addr_spec` and `__str__` -/
def strOfAddress (d u h : T) : T := textIn (addressStr (addrOut d u h (textIn (addrSpec (addrOut d u h []).W (.obj "self") ⟨(), []⟩))).W (.obj "self") ⟨(), []⟩)
/-- Letters, digits and the other signs that need no quotes, without `=` -/
def plainC (c : Nat) : Bool := 33 ≤ c && c < 127 && !isSpecial c && c != 61
def visible (c : Nat) : Bool := 33 ≤ c && c < 127 && c != 61
/-- For every display name of words of visible ASCII with one blank between them (or none), any user name of visible ASCII, with dots at any place (runs with a dot between two; a run may have dots itself), and domain of runs of plain characters with one dot between them, all without `=`: `get_mailbox` reads the text of the address completely, and the mailbox has the same three parts. -/
def AddressIsRead : Prop := ∀ (ds us hs : List T) (fuel : Nat), (∀ x ∈ ds ++ us, x ≠ [] ∧ x.all visible = true) → (∀ x ∈ hs, x ≠ [] ∧ x.all plainC = true) → us ≠ [] → hs ≠ [] →
  (strOfAddress (joinB [32] ds) (joinB [46] us) (joinB [46] hs)).length + 9 < fuel →
  ∃ m, getMailbox cfgCaught fuel (strOfAddress (joinB [32] ds) (joinB [46] us) (joinB [46] hs)) = .ok (m, []) ∧ m.localPart = .ok (some (joinB [46] us)) ∧ m.domain = .ok (some (joinB [46] hs)) ∧
    m.dispName = .ok (if ds = [] then none else some (joinB [32] ds))
theorem addressIsRead_example : strOfAddress (cs "A, B") (cs "c d.e") (cs "x.y") = cs "\"A, B\" <\"c d.e\"@x.y>" := by decide +kernel
end PyLean.CoreLibs.EmailRest

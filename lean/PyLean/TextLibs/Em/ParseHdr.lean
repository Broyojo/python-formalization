import PyLean.TextLibs.Em.ParseFeed
import PyLean.CoreLibs.ValMod

/-! The questions that `_parsegen` asks of the headers of a message (Lib/email/feedparser.py:256, 295, 305-306, 323-324, and :202 for a digest), from the results of the methods that it calls -/

set_option linter.unusedVariables false
namespace PyLean.TextLibs.Em.Pg

open PyLean PyLean.TextLibs.Em.Hd

/-- What the methods give for a message: `get_content_type()`, `get_content_maintype()`, `get_boundary()`, and `str(get('content-transfer-encoding'))`, or None if there is no such header -/
structure Hdr where
  ctype : Str
  main : Str
  boundary : Option Str := none
  cte : Option Str := none
def lowerT (t : Str) : Str := PyLean.CoreLibs.ValMod.lower t
/-- The tests of the body in their order -/
def infoOf (h : Hdr) : Info where
  kind := if h.ctype = c' "message/delivery-status" then .delivery else if h.main = c' "message" then .message else if h.main = c' "multipart" then .multi else .other
  digest := h.ctype == c' "multipart/digest"
  boundary := h.boundary
  badCte := !([c' "7bit", c' "8bit", c' "binary"].contains (lowerT (h.cte.getD (c' "8bit"))))
/-- FeedParser with the results of the methods, as a function of the default type and of the headers -/
def feedHdr (H : Bool → List Ev → Hdr) (only : Bool) (fs : List (List Str)) : Option Msg := feedParse (fun dig evs => infoOf (H dig evs)) only fs

/-! ### What it says -/
/-- What the answers mean. The encoding is good if there is no such header, or if its text in lower case is 7bit, 8bit or binary. -/
structure Asks (h : Hdr) (i : Info) : Prop where
  delivery : i.kind = .delivery ↔ h.ctype = c' "message/delivery-status"
  message : i.kind = .message ↔ h.main = c' "message" ∧ h.ctype ≠ c' "message/delivery-status"
  multi : i.kind = .multi ↔ h.main = c' "multipart"
  digest : i.digest = true ↔ h.ctype = c' "multipart/digest"
  boundary : i.boundary = h.boundary
  good : i.badCte = false ↔ ∀ t, h.cte = some t → lowerT t = c' "7bit" ∨ lowerT t = c' "8bit" ∨ lowerT t = c' "binary"
/-- What the methods promise: the main type is what stands before the slash, and a message without headers has its default type. -/
structure Methods (H : Bool → List Ev → Hdr) : Prop where
  main : ∀ dig evs, (H dig evs).main = (H dig evs).ctype.takeWhile (· != 47)
  plain : (H false []).ctype = c' "text/plain"
  digest : (H true []).ctype = c' "message/rfc822"
/-- m is a reading of the lines L by the grammar `Is`, with the types that the headers give -/
def Reads (H : Bool → List Ev → Hdr) (only : Bool) (L : List Str) (m : Msg) : Prop := ∃ I : Bool → List Ev → Info, (∀ dig evs, Asks (H dig evs) (I dig evs)) ∧ Is (asked only I) false L m
abbrev HFn := (Bool → List Ev → Hdr) → Bool → List (List Str) → Option Msg
def HdrLaw (f : HFn) : Prop := ∀ H, Methods H → ∀ only, ∀ fs : List (List Str), [] ∉ fs.flatten →
  ((∃ m, Reads H only fs.flatten m) ∧ ∀ m, Reads H only fs.flatten m → f H only fs = some m) ∧
  (∀ hs B d, Cut fs.flatten hs B d → f H true fs = some (.mk (parseHeaders false hs).1 false .other d (some B.flatten) [] none none))

/-! ### Proof -/
theorem asks_infoOf {h : Hdr} (e : h.main = h.ctype.takeWhile (· != 47)) : Asks h (infoOf h) := by
  have n1 : c' "message" ≠ c' "multipart" := by decide
  have dm : h.ctype = c' "message/delivery-status" → h.main = c' "message" := fun q => by rw [e, q]; decide
  have lw : lowerT (c' "8bit") = c' "8bit" := by decide +kernel
  constructor
  · unfold infoOf; dsimp only; repeat' split
    all_goals simp_all
  · unfold infoOf; dsimp only; repeat' split
    all_goals simp_all
  · unfold infoOf; dsimp only; repeat' split
    all_goals simp_all
  · simp [infoOf]
  · rfl
  · unfold infoOf; dsimp only
    cases h.cte with
    | none => simp [lw]
    | some t =>
      by_cases q1 : lowerT t = c' "7bit"
      · simp [q1]
      · by_cases q2 : lowerT t = c' "8bit" <;> simp [q1, q2]
theorem asks_one {h i j} (a : Asks h i) (b : Asks h j) : i = j := by
  obtain ⟨k, d, bo, c⟩ := i; obtain ⟨k', d', bo', c'⟩ := j
  have e1 := a.boundary.trans b.boundary.symm
  have e2 : d = d' := Bool.eq_iff_iff.2 (a.digest.trans b.digest.symm)
  have e3 : c = c' := by
    have := a.good.trans b.good.symm; dsimp only at this
    cases c <;> cases c' <;> simp_all
  have q1 := a.delivery.trans b.delivery.symm; have q2 := a.message.trans b.message.symm; have q3 := a.multi.trans b.multi.symm
  dsimp only at e1 q1 q2 q3
  have e4 : k = k' := by cases k <;> cases k' <;> simp_all
  rw [e1, e2, e3, e4]
theorem hdrLaw_proven : HdrLaw feedHdr := fun H M only fs h => by
  have A : ∀ dig evs, Asks (H dig evs) (infoOf (H dig evs)) := fun dig evs => asks_infoOf (M.main dig evs)
  have D : Default fun dig evs => infoOf (H dig evs) := by
    constructor
    · show (infoOf (H false [])).kind = _
      unfold infoOf; dsimp only; rw [M.main, M.plain]; decide
    · show (infoOf (H true [])).kind = _
      unfold infoOf; dsimp only; rw [M.main, M.digest]; decide
  have L := feedLaw_proven _ D only fs h
  refine ⟨⟨?_, fun m ⟨I, a, r⟩ => ?_⟩, L.2⟩
  · obtain ⟨m, hm⟩ := L.1.1; exact ⟨m, _, A, hm⟩
  · have : I = fun dig evs => infoOf (H dig evs) := by funext dig evs; exact asks_one (a dig evs) (A dig evs)
    subst this; exact L.1.2 m r

/-! ### Wrong functions -/
/-- A header x: is multipart/mixed with the boundary a and the encoding that stands behind the colon; b: is a text with it; no header is the default. -/
def tH (dig : Bool) (evs : List Ev) : Hdr := match evs with
  | [] => if dig then ⟨c' "message/rfc822", c' "message", none, none⟩ else ⟨c' "text/plain", c' "text", none, none⟩
  | .raw [98] v :: _ => ⟨c' "text/plain", c' "text", some [97], some v⟩
  | .raw [100] v :: _ => ⟨c' "message/delivery-status", c' "message", some [97], some v⟩
  | .raw [121] _ :: _ => ⟨c' "multipart/mixed", c' "multipart", some [97], none⟩
  | .raw _ v :: _ => ⟨c' "multipart/mixed", c' "multipart", some [97], some v⟩
  | _ => ⟨c' "text/plain", c' "text", none, none⟩
theorem tH_ok : Methods tH := by
  refine ⟨fun dig evs => ?_, rfl, rfl⟩
  unfold tH; split
  · cases dig <;> decide
  all_goals (dsimp only; decide)
theorem by_tagH {f : HFn} (fs) (h : [] ∉ fs.flatten) (n : tag (f tH false fs) ≠ tag (feedHdr tH false fs)) : ¬ HdrLaw f := fun L => by
  obtain ⟨m, hm⟩ := (L tH tH_ok false fs h).1.1
  exact n (by rw [(L tH tH_ok false fs h).1.2 m hm, (hdrLaw_proven tH tH_ok false fs h).1.2 m hm])
def withInfo (g : Hdr → Info) : HFn := fun H only fs => feedParse (fun dig evs => g (H dig evs)) only fs
def exH (h : String) : List (List Str) := [[c' h, c' "\n", c' "--a\n", c' "\n", c' "one\n", c' "--a--\n"]]
/-- `.lower()` forgotten -/
theorem hd_wrong1 : ¬ HdrLaw (withInfo fun h => { infoOf h with badCte := !([c' "7bit", c' "8bit", c' "binary"].contains (h.cte.getD (c' "8bit"))) }) := by_tagH (exH "x: 7BIT\n") (by decide) (by decide +kernel)
/-- binary forgotten -/
theorem hd_wrong2 : ¬ HdrLaw (withInfo fun h => { infoOf h with badCte := !([c' "7bit", c' "8bit"].contains (lowerT (h.cte.getD (c' "8bit")))) }) := by_tagH (exH "x: Binary\n") (by decide) (by decide +kernel)
/-- Another default than 8bit: the empty text -/
theorem hd_wrong3 : ¬ HdrLaw (withInfo fun h => { infoOf h with badCte := !([c' "7bit", c' "8bit", c' "binary"].contains (lowerT (h.cte.getD []))) }) := by_tagH (exH "y: 1\n") (by decide) (by decide +kernel)
/-- text/* taken for a multipart -/
theorem hd_wrong4 : ¬ HdrLaw (withInfo fun h => { infoOf h with kind := if h.main = c' "text" then .multi else (infoOf h).kind }) := by_tagH (exH "b: 7bit\n") (by decide) (by decide +kernel)
/-- message/delivery-status read as one message -/
theorem hd_wrong5 : ¬ HdrLaw (withInfo fun h => { infoOf h with kind := if h.main = c' "message" then .message else (infoOf h).kind }) :=
  by_tagH [[c' "d: 1\n", c' "\n", c' "b: 1\n", c' "\n", c' "b: 2\n"]] (by decide) (by decide +kernel)
/-- base64 let through -/
theorem hd_wrong6 : ¬ HdrLaw (withInfo fun h => { infoOf h with badCte := false }) := by_tagH (exH "x: base64\n") (by decide) (by decide +kernel)
def HdrLawHere : Prop := HdrLaw feedHdr
theorem hdrLawHere : HdrLawHere := hdrLaw_proven
end PyLean.TextLibs.Em.Pg

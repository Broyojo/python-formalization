import PyLean.CoreLibs.EmailMod.LawWorld
import PyLean.CoreLibs.EmailMod.MsgOne
import PyLean.CoreLibs.EmailMod.MsgThree
import PyLean.CoreLibs.EmailMod.Feed

/-! Laws of the email package that are false, each shown by one run of the mirrored body in a world that answers as Python does. -/

set_option linter.unusedVariables false

namespace PyLean.CoreLibs.EmailMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (raise tryX cs)

/-! ### `iter_attachments` of a multipart/related without parts -/

/-- The copy of the list of the parts, and what has been given -/
structure Related where
  parts : List Val
  given : List Val
def relatedOut : Out' Related where
  attr _ _ _ := .none
  setattr _ _ _ s := s
  call n a s := match n, a with
    | "_.get_content_type()", _ => (.ok (.str (cs "multipart/related")), s)
    | "_.split(_)", _ => (.ok (.tup [.str (cs "multipart"), .str (cs "related")]), s)
    | "_.get_payload()", _ => (.ok (.obj "payload"), s)
    | "_.copy()", _ => (.ok (.obj "parts"), s)
    | "_.pop(_)", _ => match s.parts with
      | [] => (.error (.exc "IndexError" [.str (cs "pop from empty list")]), s)
      | p :: r => (.ok p, { s with parts := r })
    | "yield from _", [.obj "parts"] => (.ok .none, { s with given := s.given ++ s.parts })
    | _, _ => (.ok .none, s)
  num _ _ _ := 0
  test n a _ := match n, a with
    | "_ == _", [.str a, .str b] => a == b
    | "_ != _", [.str a, .str b] => a != b
    | _, _ => false
  same _ _ := false
  isExc n e := match e with | .exc m _ => n == m | _ => false
  view _ _ := none
def related (parts : List Val) (n : Nat) : Except Val (List Val) :=
  let r := iterAttachments relatedOut.W n (.obj "self") ⟨⟨parts, []⟩, []⟩
  r.1.map fun _ => r.2.s.given
/-- With parts, those after the first are given, as the documentation says for a message without a parameter start. -/
theorem related_some (p : Val) (r : List Val) (n : Nat) : related (p :: r) n = .ok r := by rfl
/-- For every multipart/related without a parameter start and every list of its parts: `iter_attachments` ends without an exception. -/
def RelatedNeverRaises : Prop := ∀ (parts : List Val) (n : Nat), ∃ l, related parts n = .ok l
theorem relatedNeverRaises_refuted : ¬RelatedNeverRaises := fun h => by
  obtain ⟨l, h⟩ := h [] 1
  have : related [] 1 = .error (.exc "IndexError" [.str (cs "pop from empty list")]) := rfl
  rw [this] at h; cases h

/-! ### A quoted value that ends in a backslash -/

/-- `s.find(sub, from)` from here on, where i is the place of the text s -/
def findFrom (sub : T) : Nat → T → Int
  | i, [] => if sub.isEmpty then i else -1
  | i, c :: r => if sub.isPrefixOf (c :: r) then i else findFrom sub (i + 1) r
def countIn (sub : T) : T → Nat → Int
  | [], _ => 0
  | c :: r, k + 1 => countIn sub r k
  | c :: r, 0 => if sub.isPrefixOf (c :: r) then 1 + countIn sub r (sub.length - 1) else countIn sub r 0
/-- `s[i:j]`, where a negative number counts from the end -/
def slice (t : T) (i j : Int) : T :=
  let at_ := fun k : Int => (if k < 0 then k + t.length else k).toNat
  (t.take (at_ j)).drop (at_ i)
def blank (c : Nat) : Bool := c == 32 || c == 9 || c == 10 || c == 13
def textOut : Out' Unit where
  attr _ _ _ := .none
  setattr _ _ _ s := s
  call n a s := (.ok (match n, a with
    | "_[_:_]", [.str t, .int i, .int j] => .str (slice t i j)
    | "_ + _", [.str a, .str b] => .str (a ++ b)
    | "_.lower()", [.str t] => .str (t.map fun c => if 65 ≤ c && c ≤ 90 then c + 32 else c)
    | "_.lstrip()", [.str t] => .str (t.dropWhile blank)
    | "_.rstrip()", [.str t] => .str (t.reverse.dropWhile blank).reverse
    | "_.strip()", [.str t] => .str ((t.dropWhile blank).reverse.dropWhile blank).reverse
    | _, _ => .none), s)
  num n a _ := match n, a with
    | "len(_)", [.str t] => t.length
    | "_.find(_, _)", [.str t, .str x, .int i] => findFrom x i.toNat (t.drop i.toNat)
    | "_.find(_, _, _)", [.str t, .str x, .int i, .int j] => findFrom x i.toNat (slice t i j)
    | "_.count(_, _, _)", [.str t, .str x, .int i, .int j] => countIn x (slice t i j) 0
    | _, _ => 0
  test _ _ _ := false
  same _ _ := false
  isExc _ _ := false
  view _ _ := none
/-- The parameters that `_parseparam` finds in a text -/
def params (t : T) (n : Nat) : Option (List T) := match (parseParam textOut.W n (.str t) ⟨(), []⟩).1 with
  | .ok (.lst l) => some (l.map fun x => match x with | .str t => t | _ => [])
  | _ => none
/-- `utils.quote`, Lib/email/_parseaddr.py: a backslash before each backslash and each quote -/
def quoted (v : T) : T := v.flatMap fun c => if c = 92 || c = 34 then [92, c] else [c]
/-- What `_formatparam` writes for a value that is quoted -/
def written (name v : T) : T := name ++ cs "=\"" ++ quoted v ++ cs "\""
example : params (cs "text/plain; a=\"x;\\\"y\"; B = z") 60 = some [cs "text/plain", cs "a=\"x;\\\"y\"", cs "b=z"] := by decide +kernel
def two (v : T) : T := written (cs "a") v ++ cs "; " ++ written (cs "b") (cs "y")
/-- For every value: of two parameters written after each other, with their values quoted, `_parseparam` finds these two, with more passes than the text has characters. -/
def WrittenIsFound : Prop := ∀ (v : T) (n : Nat), (two v).length + 1 < n → params (two v) n = some [written (cs "a") v, written (cs "b") (cs "y")]
/-- With the value `x\` both are one parameter. -/
theorem written_joined : params (two (cs "x\\")) 20 = some [cs "a=\"x\\\\\"; b=\"y\""] := by decide +kernel
theorem writtenIsFound_refuted : ¬WrittenIsFound := fun h => by
  have := h (cs "x\\") 20 (by decide)
  rw [written_joined] at this; exact absurd this (by decide)

/-! ### Text after an end boundary without a start boundary -/

structure Rest where
  payload : T
  epilogue : T
  input : List T
def joined (l : List Val) : T := (l.map fun x => match x with | .str t => t | _ => []).flatten
def restOut : Out' Rest where
  attr n _ _ := .obj n
  setattr n _ v s := match n, v with | "epilogue", .str t => { s with epilogue := t } | _, _ => s
  call n a s := match n, a with
    | "_.join(_)", [.str _, .lst l] => (.ok (.str (joined l)), s)
    | "_.set_payload(_)", [_, .str t] => (.ok .none, { s with payload := t })
    | _, _ => (.ok .none, s)
  num _ _ _ := 0
  test _ _ _ := false
  same a b := match a, b with | .obj a, .obj b => a == b | _, _ => false
  isExc _ _ := false
  view o s := match o with | .obj "_input" => some (s.input.map .str) | _ => none
/-- The payload and the epilogue of a message without a start boundary, where `pre` are the lines up to the end boundary and `rest` those after it -/
def noStartGives (pre rest : List T) (n : Nat) : T × T :=
  let r := noStart restOut.W n (.obj "self") (pre.map .str) ⟨⟨[], [], rest⟩, []⟩
  (r.2.s.payload, r.2.s.epilogue)
/-- For every multipart in which an end boundary comes before any start boundary, the lines before it and those after it are in the payload and the epilogue. -/
def RestIsKept : Prop := ∀ (pre rest : List T) (n : Nat), rest.length < n → (noStartGives pre rest n).1 ++ (noStartGives pre rest n).2 = pre.flatten ++ rest.flatten
theorem restIsKept_refuted : ¬RestIsKept := fun h => absurd (h [cs "pre\n"] [cs "lost\n"] 3 (by decide)) (by decide +kernel)
end PyLean.CoreLibs.EmailMod

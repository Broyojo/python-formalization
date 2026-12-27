import PyLean.CoreLibs.EmailRest.PieceLaw
import PyLean.CoreLibs.EmailMod.Findings
import PyLean.CoreLibs.EmailMod.MsgTwo

/-!
An outside for the parser that answers as Message, compat32 and the patterns of feedparser.py do, and what a message holds after a run. The difftest compares whole runs of the mirrored bodies in it with CPython. How the content type and the boundary are read from the headers is a parameter.
Also an outside for `set_param`, `get_param` and what they call. These are the terms of the three statements at the end, which are open.
-/

set_option linter.unusedVariables false

namespace PyLean.CoreLibs.EmailRest

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (raise tryX cs)

structure Msg where
  unix : Option T := none
  heads : List (T × T) := []
  payload : Val := .none
  pre : Val := .none
  epi : Val := .none
  /-- The class of each defect and the line that it keeps -/
  defects : List (String × T) := []
  dtype : T := cs "text/plain"
  deriving Inhabited
structure Heap where
  msgs : List Msg := []
  stack : List Nat := []
  cur : Val := .none
  last : Val := .none
/-- How the content type (of a message with this default type) and the boundary are read from the headers -/
structure Kinds where
  ctype : List (T × T) → T → T
  bound : List (T × T) → Option T
def ref (i : Nat) : Val := .clo "msg" [.int i]
def unref : Val → Option Nat | .clo "msg" [.int i] => some i.toNat | _ => none
def Heap.get (h : Heap) (v : Val) : Msg := ((unref v).bind (h.msgs[·]?)).getD {}
def Heap.upd (h : Heap) (v : Val) (f : Msg → Msg) : Heap := match unref v with | some i => { h with msgs := h.msgs.modify i f } | none => h
def isNl (c : Nat) : Bool := c == 10 || c == 13
/-- The end of a line at the start of a text, and at its end -/
def nlHead : T → T | 13 :: 10 :: _ => [13, 10] | 13 :: _ => [13] | 10 :: _ => [10] | _ => []
def nlTail (t : T) : T := match t.reverse with | 10 :: 13 :: _ => [13, 10] | 13 :: _ => [13] | 10 :: _ => [10] | _ => []
/-- `(?P<end>--)?(?P<ws>[ \t]*)(?P<linesep>\r\n|\r|\n)?$` at the start of a text: the group `end` is there, and `linesep` -/
def bound? (t : T) : Option (Bool × Option T) :=
  let e := cs "--" |>.isPrefixOf t
  let r := (if e then t.drop 2 else t).dropWhile fun c => c == 32 || c == 9
  if r = [] then some (e, none) else if nlHead r = r then some (e, some r) else if r = [10] then some (e, none) else none
/-- `^(From |[\041-\071\073-\176]*:|[\t ])` -/
def headLine (t : T) : Bool := (cs "From ").isPrefixOf t || (t.dropWhile fun c => 33 ≤ c && c ≤ 126 && c != 58).head? == some 58 || t.head? == some 32 || t.head? == some 9
def found (t : T) : Val := if t = [] then .none else .clo "mo" [.str t]
def matcher : Val → T → Bool
  | .obj "NLCRE.match", t => nlHead t != []
  | .clo "boundarymatch" [.str sep], t => sep.isPrefixOf t && (bound? (t.drop sep.length)).isSome
  | _, _ => false
def lowerT (t : T) : T := t.map fun c => if 65 ≤ c && c ≤ 90 then c + 32 else c
def lstripIn (l : String) (t : T) : T := t.dropWhile fun c => (cs l).contains c
def rstripIn (l : String) (t : T) : T := (t.reverse.dropWhile fun c => (cs l).contains c).reverse
/-- `header_source_parse` of compat32, whose body is in Policy.lean -/
def sourceOf (lines : List Val) : Val :=
  let l := (lines.map fun v => match v with | .str t => t | _ => [])
  let f := l.headD []
  .tup [.str (f.takeWhile (· != 58)), .str (rstripIn "\r\n" (lstripIn " \t\r\n" ((f.dropWhile (· != 58)).drop 1 ++ l.tail.flatten)))]
def msgOut (K : Kinds) : Out' Heap where
  attr n o s := match n with
    | "_cur" => s.cur | "_last" => s.last | "_msgstack" => .lst (s.stack.map ref) | "_headersonly" => .bool false
    | "epilogue" => (s.get o).epi | "_payload" => (s.get o).payload
    | n => .obj n
  setattr n o v s := match n with
    | "_cur" => { s with cur := v } | "_last" => { s with last := v }
    | "epilogue" => s.upd o fun m => { m with epi := v } | "preamble" => s.upd o fun m => { m with pre := v } | "_payload" => s.upd o fun m => { m with payload := v }
    | _ => s
  call n a s := match n, a with
    | "_._new_message()", _ =>
      let i := s.msgs.length
      let d := if s.cur.isNone then false else K.ctype (s.get s.cur).heads (s.get s.cur).dtype == cs "multipart/digest"
      let s := match s.stack.getLast? with
        | some p => s.upd (ref p) fun m => { m with payload := match m.payload with | .lst l => .lst (l ++ [ref i]) | _ => .lst [ref i] }
        | none => s
      (.ok .none, { msgs := s.msgs ++ [{ dtype := if d then cs "message/rfc822" else cs "text/plain" }], stack := s.stack ++ [i], cur := ref i, last := ref i })
    | "_._pop_message()", _ => match s.stack.getLast? with
      | none => (.error (.exc "IndexError" []), s)
      | some i => (.ok (ref i), { s with stack := s.stack.dropLast, cur := match s.stack.dropLast.getLast? with | some j => ref j | none => .none })
    | "_.get_content_type()", [m] => (.ok (.str (K.ctype (s.get m).heads (s.get m).dtype)), s)
    | "_.get_content_maintype()", [m] => (.ok (.str ((K.ctype (s.get m).heads (s.get m).dtype).takeWhile (· != 47))), s)
    | "_.get_boundary()", [m] => (.ok (match K.bound (s.get m).heads with | some b => .str b | none => .none), s)
    | "_.is_multipart()", [m] => (.ok (.bool (match (s.get m).payload with | .lst _ => true | _ => false)), s)
    | "_.get(_, _)", [m, .str h, d] => (.ok (match (s.get m).heads.find? fun p => lowerT p.1 == h with | some p => .str p.2 | none => d), s)
    | "_.set_payload(_)", [m, v] => (.ok .none, s.upd m fun m => { m with payload := v })
    | "_.set_unixfrom(_)", [m, .str t] => (.ok .none, s.upd m fun m => { m with unix := some t })
    | "_.set_raw(*_)", [m, .tup [.str x, .str y]] => (.ok .none, s.upd m fun m => { m with heads := m.heads ++ [(x, y)] })
    | "_.header_source_parse(_)", [_, .lst l] => (.ok (sourceOf l), s)
    | "_.handle_defect(_, _)", [_, m, .exc c l] => (.ok .none, s.upd m fun m => { m with defects := m.defects ++ [(c, match l with | [.str t] => t | _ => [])] })
    | "headerRE.match(_)", [.str t] => (.ok (.bool (headLine t)), s)
    | "NLCRE.match(_)", [.str t] => (.ok (found (nlHead t)), s)
    | "NLCRE_bol.match(_)", [.str t] => (.ok (found (nlHead t)), s)
    | "NLCRE_eol.search(_)", [.str t] => (.ok (found (nlTail t)), s)
    | "boundaryendRE.match(_, _)", [.str t, .int k] => (.ok (match bound? (t.drop k.toNat) with | some (e, l) => .clo "bo" [.bool e, match l with | some l => .str l | none => .none] | none => .none), s)
    | "_.group(_)", [.clo "bo" [e, _], .str [101, 110, 100]] => (.ok e, s)
    | "_.group(_)", [.clo "bo" [_, l], _] => (.ok l, s)
    | "_.group(_)", [.clo "mo" [t], _] => (.ok t, s)
    | "_.startswith(_)", [.str t, .str x] => (.ok (.bool (x.isPrefixOf t)), s)
    | "_.join(_)", [.str _, .lst l] => (.ok (.str (joined l)), s)
    | "_ + _", [.str a, .str b] => (.ok (.str (a ++ b)), s)
    | "_.lower()", [.str t] => (.ok (.str (lowerT t)), s)
    | "_[_]", [.lst l, .int i] => (.ok (l.getD i.toNat .none), s)
    | "_[_]", [.str t, _] => (match t with | [] => .error (.exc "IndexError" []) | c :: _ => .ok (.str [c]), s)
    | "_[:_]", [.str t, .int k] => (.ok (.str (slice t 0 k)), s)
    | "_[_:]", [.str t, .int k] => (.ok (.str (t.drop k.toNat)), s)
    | n, a => (.ok (if n.startsWith "errors." then .exc ((n.takeWhile (· != '(')).toString) a else .none), s)
  num n a _ := match n, a with
    | "len(_)", [.str t] => t.length
    | "_.find(_)", [.str t, .str x] => findFrom x 0 t
    | _, _ => 0
  test n a _ := match n, a with
    | "_ == _", [.str a, .str b] => a == b
    | "_ in _", [.str a, .str b] => findFrom a 0 b != -1
    | "isinstance(_, str)", [.str _] => true
    | _, _ => false
  same _ _ := false
  isExc _ _ := false
  view _ _ := none
/-- The messages after a parser has been fed the pieces and closed; the root is the first of them. None after an exception, or if the numbers do not suffice -/
def parsed (K : Kinds) (n k : Nat) (pieces : List T) : Option (List Msg) :=
  match feedParse (msgOut K).W matcher n k (.obj "self") pieces ⟨{}, []⟩ with
  | (.ok _, s) => some s.s.msgs
  | _ => none

/-- The value of a parameter of the content type as simple headers have it, for the difftest and the example -/
def simpleKinds : Kinds where
  ctype h d := match h.find? fun p => lowerT p.1 == cs "content-type" with
    | none => d
    | some p => let t := lowerT (rstripIn " \t\r\n" (lstripIn " \t\r\n" (p.2.takeWhile (· != 59)))); if t.count 47 = 1 then t else cs "text/plain"
  bound h := match h.find? fun p => lowerT p.1 == cs "content-type" with
    | none => none
    | some p => let i := findFrom (cs "boundary=") 0 p.2; if i < 0 then none else some (rstripIn " \t\r\n" ((p.2.drop (i.toNat + 9)).takeWhile (· != 59)))
/-- A run that ends: so the law of the pieces is not empty. -/
example : ((parsed simpleKinds 20 3 [cs "A: b\n\nte", cs "xt\r", cs "\n"]).map fun l => l.map fun m => (m.heads, match m.payload with | .str t => t | _ => [])) = some [([(cs "A", cs "b")], cs "text\r\n")] := by decide +kernel

/-! ### Nothing is lost -/

def isWord (c : Nat) : Bool := (48 ≤ c && c ≤ 57) || (65 ≤ c && c ≤ 90) || (97 ≤ c && c ≤ 122)
/-- `w` is a word of the text: letters and digits with none before and none after them -/
def WordOf (w t : T) : Prop := w ≠ [] ∧ w.all isWord = true ∧ ∃ a b, t = a ++ w ++ b ∧ (a.getLast?.any isWord) = false ∧ (b.head?.any isWord) = false
def textOf : Val → T | .str t => t | _ => []
/-- All texts that a message holds itself -/
def Msg.texts (m : Msg) : List T := m.unix.toList ++ m.heads.flatMap (fun p => [p.1, p.2]) ++ [textOf m.payload, textOf m.pre, textOf m.epi] ++ m.defects.map (·.2)
/-- For every way to read type and boundary, in which the boundary stands in a value of the headers, and every text in which no line begins with a colon: if the parser ends and no part has the defect that its start boundary was not found, each word of the text is in a text that some message of the tree holds. -/
def NothingIsLost : Prop := ∀ (K : Kinds) (t : T) (n k : Nat) (l : List Msg),
  (∀ h b, K.bound h = some b → ∃ p ∈ h, b <:+: p.2) →
  (∀ x ∈ linesOf t, x.head? ≠ some 58) →
  parsed K n k [t] = some l →
  (∀ m ∈ l, ∀ d ∈ m.defects, d.1 ≠ "errors.StartBoundaryNotFoundDefect") →
  ∀ w, WordOf w t → ∃ m ∈ l, ∃ x ∈ m.texts, w <:+: x

/-! ### Parse and flatten -/

inductive Tree where
  | leaf (heads : List (T × T)) (text : T)
  | inner (heads : List (T × T)) (m : Tree)
  | parts (heads : List (T × T)) (b : T) (pre : Option T) (epi : T) (l : List Tree)
def headText (h : List (T × T)) : T := h.flatMap fun p => p.1 ++ cs ": " ++ p.2 ++ [10]
mutual
/-- The text that a generator writes for a tree in normal form -/
def Tree.flat : Tree → T
  | .leaf h t => headText h ++ [10] ++ t
  | .inner h m => headText h ++ [10] ++ m.flat
  | .parts h b pre epi l => headText h ++ [10] ++ (match pre with | some p => p ++ [10] | none => []) ++ cs "--" ++ b ++ [10] ++ flatAll b l ++ cs "\n--" ++ b ++ cs "--\n" ++ epi
/-- The parts, with a line of the boundary between two of them -/
def flatAll (b : T) : List Tree → T
  | [] => []
  | [m] => m.flat
  | m :: r => m.flat ++ cs "\n--" ++ b ++ [10] ++ flatAll b r
end
/-- A header that is one line of printable ascii, not longer than 78, with a name and a value that is not empty and does not begin or end with a blank -/
def GoodHead (p : T × T) : Prop := p.1 ≠ [] ∧ (∀ c ∈ p.1, 33 ≤ c ∧ c ≤ 126 ∧ c ≠ 58) ∧ p.2 ≠ [] ∧ (∀ c ∈ p.2, 32 ≤ c ∧ c ≤ 126) ∧ p.2.head? ≠ some 32 ∧ p.2.getLast? ≠ some 32 ∧ p.1.length + 2 + p.2.length ≤ 78
/-- No line of the text begins with `--` and the boundary. -/
def Free (b t : T) : Prop := ∀ x ∈ linesOf t, (cs "--" ++ b).isPrefixOf x = false
mutual
/-- The first Content-Transfer-Encoding, if there is one, is one that changes nothing; another one is a defect of a multipart (feedparser.py:323-326). -/
def PlainCoding (h : List (T × T)) : Prop := ∀ p, h.find? (fun p => lowerT p.1 == cs "content-transfer-encoding") = some p → lowerT p.2 = cs "7bit" ∨ lowerT p.2 = cs "8bit" ∨ lowerT p.2 = cs "binary"
/-- The normal form: good headers that name the kind; the main type of a text is not `multipart` or `message`; no carriage return in a text; a multipart has no coding or one that changes nothing (`PlainCoding`), a part, and a boundary that is not empty, has only letters and digits and begins no line of its preamble or its parts, and it is not a digest -/
def Tree.Normal (K : Kinds) : Tree → Prop
  | .leaf h t => (∀ p ∈ h, GoodHead p) ∧ 13 ∉ t ∧ (K.ctype h (cs "text/plain")).takeWhile (· != 47) ≠ cs "multipart" ∧ (K.ctype h (cs "text/plain")).takeWhile (· != 47) ≠ cs "message"
  | .inner h m => (∀ p ∈ h, GoodHead p) ∧ K.ctype h (cs "text/plain") = cs "message/rfc822" ∧ m.Normal K
  | .parts h b pre epi l => (∀ p ∈ h, GoodHead p) ∧ K.ctype h (cs "text/plain") = cs "multipart/mixed" ∧ PlainCoding h ∧ K.bound h = some b ∧ b ≠ [] ∧ b.all isWord = true ∧ l ≠ [] ∧ 13 ∉ epi ∧
      (∀ p, pre = some p → 13 ∉ p ∧ Free b p) ∧ allNormal K b l
def allNormal (K : Kinds) (b : T) : List Tree → Prop
  | [] => True
  | m :: r => m.Normal K ∧ Free b m.flat ∧ allNormal K b r
end
mutual
/-- The tree of the message `i` of the list -/
def treeAt (l : List Msg) : Nat → Nat → Option Tree
  | 0, _ => none
  | f + 1, i => (l[i]?).bind fun m => match m.payload with
    | .str t => some (.leaf m.heads t)
    | .lst c => (treesAt l f c).bind fun ts => match m.epi, ts with
      | .none, [t] => some (.inner m.heads t)
      | .str e, ts => some (.parts m.heads (cs "") (match m.pre with | .str p => some p | _ => none) e ts)
      | _, _ => none
    | _ => none
def treesAt (l : List Msg) : Nat → List Val → Option (List Tree)
  | 0, _ => none
  | _, [] => some []
  | f + 1, c :: r => ((unref c).bind (treeAt l f)).bind fun t => (treesAt l f r).map (t :: ·)
end
mutual
/-- The tree without the boundaries, which are in the headers too -/
def Tree.bare : Tree → Tree
  | .leaf h t => .leaf h t
  | .inner h m => .inner h m.bare
  | .parts h _ pre epi l => .parts h (cs "") pre epi (bareAll l)
def bareAll : List Tree → List Tree
  | [] => []
  | m :: r => m.bare :: bareAll r
end
/-- For every tree in normal form: the parser finds the same tree in its text, without a defect. So flatten after parse gives the text again. -/
def ParseOfFlat : Prop := ∀ (K : Kinds) (t : Tree) (n k : Nat) (l : List Msg), t.Normal K → parsed K n k [t.flat] = some l → (∃ f, treeAt l f 0 = some t.bare) ∧ ∀ m ∈ l, m.defects = []

/-! ### What `set_param` writes, `get_param` reads -/

/-- `utils.unquote` of a text -/
def unquoted (t : T) : T :=
  let un := fun (q : Nat) (t : T) => (unesc (t.drop 1).dropLast : T)
  if t.length > 1 && t.head? == some 34 && t.getLast? == some 34 then un 34 t else if t.length > 1 && t.head? == some 60 && t.getLast? == some 62 then (t.drop 1).dropLast else t
where unesc : T → T
  | 92 :: 92 :: r => 92 :: unesc r
  | 92 :: 34 :: r => 34 :: unesc r
  | c :: r => c :: unesc r
  | [] => []
/-- `utils.decode_params` for names without a `*`: every value but the first is unquoted and quoted again. -/
def decoded : List Val → List Val
  | [] => []
  | p :: r => p :: r.map fun v => match v with | .tup [.str n, .str v] => .tup [.str n, .str (cs "\"" ++ quoted (unquoted v) ++ cs "\"")] | v => v
/-- The outside, for a message whose only header is the content type; the state is its value. -/
def headOut : Out' (Option T) where
  attr n _ _ := .obj n
  setattr _ _ _ s := s
  call n a s := match n, a with
    | "object()", _ => (.ok (.obj "missing"), s)
    | "_.get(_)", _ => (.ok (match s with | some t => .str t | none => .none), s)
    | "_.get(_, _)", [_, _, d] => (.ok (match s with | some t => .str t | none => d), s)
    | "del _[_]", _ => (.ok .none, none)
    | "_[_] = _", [_, _, .str v] => (.ok .none, some v)
    | "_.replace_header(_, _)", [_, _, .str v] => (.ok .none, some v)
    | "_.split(_, _)", [.str t, _, _] => (.ok (if t.contains 61 then .tup [.str (t.takeWhile (· != 61)), .str ((t.dropWhile (· != 61)).drop 1)] else .tup [.str t]), s)
    | "utils.quote(_)", [.str t] => (.ok (.str (quoted t)), s)
    | "utils.unquote(_)", [.str t] => (.ok (.str (unquoted t)), s)
    | "utils.decode_params(_)", [.lst l] => (.ok (.lst (decoded l)), s)
    | "tspecials.search(_)", [.str t] => (.ok (.bool (t.any fun c => (cs " ()<>@,;:\\\"/[]?=").contains c)), s)
    | "_ % _", [.str f, .tup [.str a, .str b]] => (.ok (.str (if f = cs "%s=%s" then a ++ cs "=" ++ b else a ++ cs "=\"" ++ b ++ cs "\"")), s)
    | "_.join(_)", [_, .lst [.str a, .str b]] => (.ok (.str (a ++ cs "; " ++ b)), s)
    | n, a => ((textOut.call n a ()).1, s)
  num n a _ := textOut.num n a ()
  test n a s := match n, a with
    | "_ in _", _ => s.isSome
    | "_ == _", [.str a, .str b] => a == b
    | "_ != _", [.str a, .str b] => a != b
    | "_ != _", [_, _] => true
    | "isinstance(_, tuple)", [.tup _] => true
    | _, _ => false
  same a b := match a, b with | .obj a, .obj b => a == b | _, _ => false
  isExc c e := match e with | .exc d _ => c == d | _ => false
  view _ _ := none
/-- The same outside, in which the functions of message.py that the two bodies reach are their mirrored bodies -/
def world1 (n : Nat) : World (Store (Option T)) Val := { headOut.W with
  call := fun m a =>
    if m = "_parseparam(_)" then parseParam headOut.W n (a.getD 0 .none)
    else if m = "_formatparam(_, _, _)" then formatParam headOut.W (a.getD 0 .none, a[1]?, a[2]?)
    else if m = "_unquotevalue(_)" then unquoteValue headOut.W (a.getD 0 .none)
    else headOut.W.call m a }
def world2 (n : Nat) : World (Store (Option T)) Val := { world1 n with
  call := fun m a => if m = "_._get_params_preserve(_, _)" then paramsKept (world1 n) n (a.getD 0 .none, a.getD 1 .none, a.getD 2 .none) else (world1 n).call m a }
def world3 (n : Nat) : World (Store (Option T)) Val := { world2 n with
  call := fun m a =>
    if m = "_.get_params(header=_, unquote=_)" then getParams (world2 n) n ⟨a.getD 0 .none, none, a[1]?, a[2]?⟩
    else if m = "_.get_param(_, header=_)" then getParam (world2 n) n (a.getD 1 .none, ⟨a.getD 0 .none, none, a[2]?, none⟩)
    else (world2 n).call m a }
/-- `m.set_param(name, value)` for each pair, on a message with the content type `text/plain`, and then `m.get_param(name)` -/
def writeRead (n : Nat) (sets : List (T × T)) (name : T) : Except Val Val :=
  ((do eachX (fun _ (p : T × T) => setParam (world3 n) n ⟨.obj "self", .str p.1, .str p.2, none, none, none, none, none⟩) sets ()
       getParam (world2 n) n (.str name, ⟨.obj "self", none, none, none⟩) : LM (Option T) Val) ⟨some (cs "text/plain"), []⟩).1
example : (match writeRead 60 [(cs "a", cs "x;\"y"), (cs "b", cs "z"), (cs "A", cs "1; b=2")] (cs "b") with | .ok (.str t) => t | _ => []) = cs "z" := by decide +kernel
def GoodName (t : T) : Prop := t ≠ [] ∧ ∀ c ∈ t, isWord c = true ∨ c = 45
/-- A value of printable ascii that is not empty and does not end in a backslash -/
def GoodValue (t : T) : Prop := t ≠ [] ∧ (∀ c ∈ t, 32 ≤ c ∧ c ≤ 126) ∧ t.getLast? ≠ some 92
/-- After any parameters have been set, one after the other, `get_param` gives the value that was last set for a name that is the same in lower case, or None. -/
def WrittenIsRead : Prop := ∀ (sets : List (T × T)) (name : T), (∀ p ∈ sets, GoodName p.1 ∧ GoodValue p.2) → GoodName name →
  ∃ n0, ∀ n, n0 ≤ n → writeRead n sets name = .ok (match sets.reverse.find? fun p => lowerT p.1 == lowerT name with | some p => .str p.2 | none => .none)
end PyLean.CoreLibs.EmailRest

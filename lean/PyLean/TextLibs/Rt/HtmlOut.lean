import PyLean.TextLibs.Et.SerLaw
import PyLean.TextLibs.Rt.Val

/-! `xml.etree.ElementTree._serialize_html` (Lib/xml/etree/ElementTree.py:923-974) on every tree: the whole text that it writes, and that a reader of HTML gives the tree back. -/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace PyLean.TextLibs.Rt.Ht

open PyLean PyLean.TextLibs.Sh PyLean.TextLibs.Et
open PyLean.TextLibs.Op (over)
open PyLean.CoreLibs.Cli (raise tryX cs bind_run pure_run)

/-- A name or a value: a `str`, or a `QName` with this text -/
inductive Key where
  | str (t : T)
  | qname (t : T)
def Key.text : Key → T | .str t | .qname t => t
/-- A tree: an element with its tag (None for one that has only its contents), text, tail, attributes (a value may be None) and children; a comment; a processing instruction -/
inductive H where
  | el (tag : Option Key) (text tail : Option T) (attrs : List (Key × Option Key)) (kids : List H)
  | note (text tail : Option T)
  | pi (text tail : Option T)

/-! ### What is written -/

inductive Av where
  | none
  | text (t : T)
  | name (t : T)
/-- The pieces of a document -/
inductive Tok where
  | start (name : T) (decls : List (T × T)) (attrs : List (T × Av))
  | text (t : T)
  | raw (t : T)
  | stop (name : T)
  | note (t : T)
  | pi (t : T)
def voidNames : List T := ["area", "base", "basefont", "br", "col", "embed", "frame", "hr", "img", "input", "isindex", "link", "meta", "param", "source", "track", "wbr", "plaintext"].map cs
def rawNames : List T := ["script", "style", "xmp", "iframe", "noembed", "noframes", "plaintext"].map cs
/-- The names that qnames has: `q` -/
def nameOf (q : T → Option T) (k : Key) : T := (q k.text).getD []
def avOf (q : T → Option T) : Option Key → Av | Option.none => .none | some (.str t) => .text t | some k => .name (nameOf q k)
def isVoid (t : T) : Bool := voidNames.contains (lower t)
def isRaw (t : T) : Bool := rawNames.contains (lower t)
/-- The pieces of a tree in the order of the document. A void element has no end; the text of script, style and the like is raw. -/
def H.toks (q : T → Option T) (decls : List (T × T)) : H → List Tok
  | .el Option.none text tail _ kids => .text (text.getD []) :: tokss kids ++ [.text (tail.getD [])]
  | .el (some k) text tail attrs kids =>
    .start (nameOf q k) decls (attrs.map fun a => (nameOf q a.1, avOf q a.2)) :: (if isRaw (nameOf q k) = true then .raw (text.getD []) else .text (text.getD [])) :: tokss kids ++
      (if isVoid (nameOf q k) = true then [] else [.stop (nameOf q k)]) ++ [.text (tail.getD [])]
  | .note text tail => [.note (text.getD (cs "None")), .text (tail.getD [])]
  | .pi text tail => [.pi (text.getD (cs "None")), .text (tail.getD [])]
where tokss : List H → List Tok | [] => [] | x :: r => x.toks q [] ++ tokss r
def declT (x : T × T) : T := cs " xmlns" ++ (if x.2 = [] then [] else 58 :: x.2) ++ [61, 34] ++ x.1.flatMap (esc1 attribT) ++ [34]
def attrH (x : T × Av) : T := 32 :: x.1 ++ match x.2 with | .none => [] | .text t => [61, 34] ++ t.flatMap (esc1 htmlT) ++ [34] | .name t => [61, 34] ++ t ++ [34]
/-- How a piece is written -/
def Tok.out : Tok → T
  | .start name decls attrs => 60 :: name ++ decls.flatMap declT ++ attrs.flatMap attrH ++ [62]
  | .text t => escT t
  | .raw t => t
  | .stop name => cs "</" ++ name ++ [62]
  | .note t => cs "<!--" ++ t ++ cs "-->"
  | .pi t => cs "<?" ++ t ++ cs "?>"

/-! ### A reader of HTML -/

def opt (t : T) : Option T := if t = [] then none else some t
/-- ` name="value"` and ` name`: a value ends at the next quote, and may have line ends and `<` in it. -/
def rdAttrsH : Nat → T → Option (List (Key × Option Key) × T)
  | 0, _ => none
  | n + 1, s => match s with
    | 32 :: r =>
      let name := (upTo nameEnd r).1
      if name = [] then none else match (upTo nameEnd r).2 with
      | 61 :: 34 :: r => match (upTo [34] r).2 with
        | 34 :: r' => do
          let v ← unesc (ends (upTo [34] r).1)
          let l ← rdAttrsH n r'
          return ((.str name, some (.str v)) :: l.1, l.2)
        | _ => none
      | r' => do
        let l ← rdAttrsH n r'
        return ((.str name, none) :: l.1, l.2)
    | _ => some ([], s)
/-- Up to the next `</` -/
def upToEnd : T → T × T
  | [] => ([], [])
  | 60 :: 47 :: r => ([], 60 :: 47 :: r)
  | x :: r => (x :: (upToEnd r).1, (upToEnd r).2)
/-- After the attributes: `>`; nothing more for a void element; raw text for script and the like; else text and elements; and the end tag -/
def rdBodyH (kids : T → Option (List H × T)) (tag : T) : T → Option (Option T × List H × T)
  | 62 :: r =>
    if isVoid tag = true then some (none, [], r)
    else if isRaw tag = true then
      if (60 :: 47 :: tag ++ [62]).isPrefixOf (upToEnd r).2 = true then some (opt (ends (upToEnd r).1), [], (upToEnd r).2.drop (tag.length + 3)) else none
    else do
      let x ← rdText r
      let l ← kids x.2
      if (60 :: 47 :: tag ++ [62]).isPrefixOf l.2 = true then some (opt x.1, l.1, l.2.drop (tag.length + 3)) else none
  | _ => none
def rdKidsH : Nat → T → Option (List H × T)
  | 0, _ => none
  | n + 1, s => match s with
    | [] => some ([], [])
    | 60 :: r => if r.head? = some 47 then some ([], s) else
      let tag := (upTo nameEnd r).1
      if tag = [] then none else do
        let a ← rdAttrsH ((upTo nameEnd r).2.length + 1) (upTo nameEnd r).2
        let b ← rdBodyH (rdKidsH n) tag a.2
        let t ← rdText b.2.2
        let l ← rdKidsH n t.2
        return (.el (some (.str tag)) b.1 (opt t.1) a.1 b.2.1 :: l.1, l.2)
    | _ => none
def readHtml (s : T) : Option (List H) := match rdKidsH (s.length + 1) s with | some (l, []) => some l | _ => none

/-- What HTML can write: names without white space and special characters, no CR, a void element without contents, a script (style, ...) without children and without `</` in its text. An empty text is None. -/
def noEnd : T → Bool | [] => true | 60 :: 47 :: _ => false | _ :: r => noEnd r
def Plain (o : Option T) : Prop := ∀ t, o = some t → t ≠ [] ∧ 13 ∉ t
def H.Legal : H → Prop
  | .el (some (.str tag)) text tail attrs kids => Name tag ∧ (∀ a ∈ attrs, ∃ k, a.1 = .str k ∧ Name k ∧ (a.2 = none ∨ ∃ v, a.2 = some (.str v) ∧ 13 ∉ v)) ∧ Plain text ∧ Plain tail ∧
      (isVoid tag = true → text = none ∧ kids = []) ∧ (isRaw tag = true → noEnd (text.getD []) = true ∧ kids = []) ∧ legals kids
  | _ => False
where legals : List H → Prop | [] => True | x :: r => Legal x ∧ legals r
/-- The names that are looked up -/
def attrNames (a : Key × Option Key) : List T := a.1.text :: match a.2 with | some (.qname t) => [t] | _ => []
def H.names : H → List T
  | .el tag _ _ attrs kids => (match tag with | some k => k.text :: attrs.flatMap attrNames | none => []) ++ namess kids
  | _ => []
where namess : List H → List T | [] => [] | x :: r => names x ++ namess r
def H.big : H → Nat | .el _ _ _ attrs l => 1 + attrs.length + bigs l | _ => 1
where bigs : List H → Nat | [] => 0 | x :: r => big x + bigs r

/-! ### The values in the world, and the law -/

def oz : Option T → Z | none => .none | some t => .str t
def Key.z : Key → Z | .str t => .str t | .qname t => .tup [.the "QName", .str t]
def okz : Option Key → Z | none => .none | some k => k.z
def elz (a b c d : Z) (l : List Z) : Z := .tup [.the "Element", a, b, c, d, .list l]
def H.z : H → Z
  | .el tag text tail attrs kids => elz (okz tag) (oz text) (oz tail) (.list (attrs.map fun a => .tup [a.1.z, okz a.2])) (zs kids)
  | .note text tail => elz (.glob "Comment") (oz text) (oz tail) (.list []) []
  | .pi text tail => elz (.glob "ProcessingInstruction") (oz text) (oz tail) (.list []) []
where zs : List H → List Z | [] => [] | x :: r => x.z :: zs r
def nsZ (l : List (T × T)) : Z := .list (l.map fun x => .tup [.str x.1, .str x.2])
/-- `a <= b` for texts: by the first character that differs -/
def leT : T → T → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: s, b :: t => a < b || (a == b && leT s t)
def insD (x : Z) : List Z → List Z
  | [] => [x]
  | y :: l => match x, y with
    | .tup [_, .str a], .tup [_, .str b] => if leT b a = true then y :: insD x l else x :: y :: l
    | _, _ => x :: y :: l
/-- `f % x` for a format with one %s -/
def fill (x : T) : T → T
  | 37 :: 115 :: r => x ++ r
  | c :: r => c :: fill x r
  | [] => []
def noneT : Z → T | .str t => t | _ => cs "None"
/-- The world of `_serialize_html` for a dict `q` of names; `_escape_cdata` and the others run their own bodies, and so does `_serialize_html` for a child, at most `d` levels deep. -/
def htmW (q : T → Option T) (n : Nat) : Nat → World (Q T) Z
  | 0 => Et.base _
  | d + 1 => { Et.base _ with
    attr := fun m o => match m, o with
      | "tag", .tup [.the "Element", a, _, _, _, _] => give a
      | "text", .tup [.the "Element", _, a, _, _, _] => give a
      | "tail", .tup [.the "Element", _, _, a, _, _] => give a
      | "text", .tup [.the "QName", t] => give t
      | m, _ => no m
    test := fun m a => match m, a with
      | "isinstance(_, QName)", [.tup [.the "QName", _]] => give true
      | "isinstance(_, QName)", _ => give false
      | "_ in _CDATA_CONTENT_ELEMENTS", [.str t] => give (rawNames.contains t)
      | "_ in HTML_EMPTY", [.str t] => give (voidNames.contains t)
      | m, _ => no m
    call := fun m a => match m, a with
      | "_(_)", [.the "write", .str t] => fun s => (.ok .none, (s.1 ++ t, s.2))
      | "iter(_)", [.tup [.the "Element", _, _, _, _, .list l]] => push l
      | "iter(_)", [.list l] => push l
      | "_.items()", [.tup [.the "Element", _, _, _, a, _]] => give a
      | "_.items()", [.list l] => give (.list l)
      | "list(_)", [.list l] => give (.list l)
      | "sorted(_, key=lambda x: x[1])", [.list l] => give (.list (l.foldl (fun r x => insD x r) []))
      | "_ + _", [.str a, .str b] => give (.str (a ++ b))
      | "_ % _", [.str f, x] => give (.str (fill (noneT x) f))
      | "_.lower()", [.str t] => give (.str (lower t))
      | "_escape_cdata(_)", [x] => escapeCdata (escW T) x
      | "_escape_attrib(_)", [x] => escapeAttrib (escW T) x
      | "_escape_attrib_html(_)", [x] => escapeAttribHtml (escW T) x
      | "_[_]", [.the "qnames", .none] => give .none
      | "_[_]", [.the "qnames", .str t] | "_[_]", [.the "qnames", .tup [.the "QName", .str t]] => match q t with | some t => give (.str t) | none => no "KeyError"
      | "_serialize_html(_, _, _, _)", [w, e, qn, nss] => do serializeHtml (htmW q n d) n (w, e, qn, nss, .none); return .none
      | m, _ => no m }
abbrev HtmFn := (T → Option T) → Nat → Nat → Z × Z × Z × Z × Z → M (Q T) Z Unit
def htmReal : HtmFn := fun q n d => serializeHtml (htmW q n d) n
/-- What `f(write, elem, qnames, namespaces)` writes: the pieces of the tree one after the other, the declarations of the namespaces (sorted by their prefixes) in the first tag. -/
def HtmLaw (f : HtmFn) : Prop := ∀ (q : T → Option T) (n d : Nat) (t : H) (ns : List (T × T)) (nss : Z) (s : T) (r : List (List Z)), (nss = nsZ ns ∨ nss = .none ∧ ns = []) → t.big ≤ d → t.big ≤ n → ns.length < n →
  (∀ x ∈ t.names, (q x).isSome = true) → ∃ decls : List (T × T), decls.Perm ns ∧ decls.Pairwise (fun a b => leT a.2 b.2 = true) ∧ f q n d (.the "write", t.z, .the "qnames", nss, .none) (s, r) = (.ok (), (s ++ (t.toks q decls).flatMap Tok.out, r))
/-- For a tree that HTML can write, the reader gives the tree back from this text. -/
def HtmReads : Prop := ∀ (t : H) (q : T → Option T), t.Legal → (∀ x ∈ t.names, q x = some x) → readHtml ((t.toks q []).flatMap Tok.out) = some [t]
def HtmReal : Prop := HtmLaw htmReal ∧ HtmReads

/-! ### The run -/

section
variable (q : T → Option T) (n d : Nat)
theorem hput (t s : T) (r) : writeTo (htmW q n (d + 1)) (.the "write") (.str t) (s, r) = (.ok (), (s ++ t, r)) := rfl
theorem htext (o : Option T) (s : T) (r) : writeText (htmW q n (d + 1)) (.the "write") (oz o) (s, r) = (.ok (), (s ++ escT (o.getD []), r)) := by
  unfold writeText
  rcases o with _ | _ | ⟨x, t⟩
  · show _ = (Except.ok (), (s ++ [], r)); rw [List.append_nil]; rfl
  · show _ = (Except.ok (), (s ++ [], r)); rw [List.append_nil]; rfl
  · refine (bind_ok (s' := (s, r)) (a := true) rfl).trans ?_
    rw [if_pos rfl]
    refine (bind_ok (s' := (s, r)) (a := Z.str (escT (x :: t))) ?_).trans rfl
    exact cdata_run (x :: t) (s, r)
theorem htail (a b : Z) (o : Option T) (e : Z) (l : List Z) (s : T) (r) : writeTail (htmW q n (d + 1)) (.the "write") (elz a b (oz o) e l) (s, r) = (.ok (), (s ++ escT (o.getD []), r)) := by
  have := htext q n d o s r
  unfold writeText at this; unfold writeTail
  exact (bind_ok (s' := (s, r)) (a := oz o) rfl).trans this
theorem hidx (k : Key) (h : (q k.text).isSome = true) (s : T) (r) : idx (htmW q n (d + 1)) (.the "qnames") k.z (s, r) = (.ok (.str (nameOf q k)), (s, r)) := by
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 h
  have : nameOf q k = u := by unfold nameOf; rw [hu]; rfl
  rw [this]
  cases k with
  | str t => show (match q t with | some t => give (.str t) | none => no "KeyError" : M (Q T) Z Z) (s, r) = _; rw [show q t = some u from hu]; rfl
  | qname t => show (match q t with | some t => give (.str t) | none => no "KeyError" : M (Q T) Z Z) (s, r) = _; rw [show q t = some u from hu]; rfl
theorem hattr (a : Key × Option Key) (h : ∀ x ∈ attrNames a, (q x).isSome = true) (s : T) (r) :
    htmlAttr (htmW q n (d + 1)) (.the "write") (.the "qnames") (.tup [a.1.z, okz a.2]) (s, r) = (.ok (), (s ++ attrH (nameOf q a.1, avOf q a.2), r)) := by
  obtain ⟨k, v⟩ := a
  have hk : (q k.text).isSome = true := h _ (by simp [attrNames])
  unfold htmlAttr
  refine (bind_ok (s' := (s, r)) (a := (k.z, okz v)) rfl).trans ?_
  dsimp only
  cases k with
  | str t0 =>
    refine (bind_ok (s' := (s, r)) (a := false) rfl).trans ?_
    rw [if_neg Bool.false_ne_true]
    refine (bind_ok (s' := (s, r)) (a := Z.str t0) rfl).trans ?_
    refine (bind_ok (hidx q n d (.str t0) hk s r)).trans ?_
    rcases v with _ | ⟨t⟩ | ⟨t⟩
    · refine (bind_ok (s' := (s, r)) (a := Z.str (32 :: nameOf q (.str t0))) ?_).trans ?_
      · show ((.ok (Z.str (fill (nameOf q (.str t0)) (cs " %s"))), (s, r)) : Res _ _ _) = _
        rw [show cs " %s" = [32, 37, 115] by decide]; simp [fill]
      · rw [hput]; simp [attrH, avOf]
    · refine (bind_ok (s' := (s, r)) (a := Z.str (t.flatMap (esc1 htmlT))) (html_run t (s, r))).trans ?_
      refine (bind_ok (s' := (s, r)) (a := nameOf q (.str t0)) rfl).trans ((bind_ok (s' := (s, r)) (a := t.flatMap (esc1 htmlT)) rfl).trans ?_)
      refine (hput q n d _ s r).trans ?_
      rw [show cs " " = [32] from rfl, show cs "=\"" = [61, 34] from rfl, show cs "\"" = [34] from rfl]; simp [attrH, avOf]
    · have ht : (q t).isSome = true := h _ (by simp [attrNames])
      refine (bind_ok (s' := (s, r)) (a := Z.str (nameOf q (.str t))) (hidx q n d (.str t) ht s r)).trans ?_
      refine (bind_ok (s' := (s, r)) (a := nameOf q (.str t0)) rfl).trans ((bind_ok (s' := (s, r)) (a := nameOf q (.str t)) rfl).trans ?_)
      refine (hput q n d _ s r).trans ?_
      rw [show cs " " = [32] from rfl, show cs "=\"" = [61, 34] from rfl, show cs "\"" = [34] from rfl]; simp [attrH, avOf, nameOf, Key.text]
  | qname t0 =>
    refine (bind_ok (s' := (s, r)) (a := true) rfl).trans ?_
    rw [if_pos rfl]
    refine (bind_ok (s' := (s, r)) (a := Z.str t0) rfl).trans ?_
    refine (bind_ok (hidx q n d (.str t0) hk s r)).trans ?_
    rw [show nameOf q (.qname t0) = nameOf q (.str t0) from rfl]
    rcases v with _ | ⟨t⟩ | ⟨t⟩
    · refine (bind_ok (s' := (s, r)) (a := Z.str (32 :: nameOf q (.str t0))) ?_).trans ?_
      · show ((.ok (Z.str (fill (nameOf q (.str t0)) (cs " %s"))), (s, r)) : Res _ _ _) = _
        rw [show cs " %s" = [32, 37, 115] by decide]; simp [fill]
      · rw [hput]; simp [attrH, avOf]
    · refine (bind_ok (s' := (s, r)) (a := Z.str (t.flatMap (esc1 htmlT))) (html_run t (s, r))).trans ?_
      refine (bind_ok (s' := (s, r)) (a := nameOf q (.str t0)) rfl).trans ((bind_ok (s' := (s, r)) (a := t.flatMap (esc1 htmlT)) rfl).trans ?_)
      refine (hput q n d _ s r).trans ?_
      rw [show cs " " = [32] from rfl, show cs "=\"" = [61, 34] from rfl, show cs "\"" = [34] from rfl]; simp [attrH, avOf]
    · have ht : (q t).isSome = true := h _ (by simp [attrNames])
      refine (bind_ok (s' := (s, r)) (a := Z.str (nameOf q (.str t))) (hidx q n d (.str t) ht s r)).trans ?_
      refine (bind_ok (s' := (s, r)) (a := nameOf q (.str t0)) rfl).trans ((bind_ok (s' := (s, r)) (a := nameOf q (.str t)) rfl).trans ?_)
      refine (hput q n d _ s r).trans ?_
      rw [show cs " " = [32] from rfl, show cs "=\"" = [61, 34] from rfl, show cs "\"" = [34] from rfl]; simp [attrH, avOf, nameOf, Key.text]
end

theorem leT_refl : ∀ a, leT a a = true | [] => rfl | a :: s => by simp [leT, leT_refl s]
theorem leT_total : ∀ a b, leT a b = true ∨ leT b a = true
  | [], _ => .inl rfl
  | _ :: _, [] => .inr rfl
  | a :: s, b :: t => by
    rcases Nat.lt_trichotomy a b with h | rfl | h
    · left; simp [leT, h]
    · simpa [leT] using leT_total s t
    · right; simp [leT, h]
theorem leT_trans : ∀ {a b c}, leT a b = true → leT b c = true → leT a c = true
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, h, _ => by cases h
  | _ :: _, _ :: _, [], _, h => by cases h
  | a :: s, b :: t, c :: u, h, h' => by
    simp only [leT, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at *
    rcases h with h | ⟨rfl, h⟩ <;> rcases h' with h' | ⟨rfl, h'⟩
    · exact .inl (by omega)
    · exact .inl h
    · exact .inl h'
    · exact .inr ⟨rfl, leT_trans h h'⟩
def nz (x : T × T) : Z := .tup [.str x.1, .str x.2]
theorem ins_ns (x : T × T) : ∀ l : List (T × T), l.Pairwise (fun a b => leT a.2 b.2 = true) → ∃ l' : List (T × T), insD (nz x) (l.map nz) = l'.map nz ∧ l'.Perm (x :: l) ∧ l'.Pairwise (fun a b => leT a.2 b.2 = true)
  | [], _ => ⟨[x], rfl, .refl _, by simp⟩
  | y :: l, h => by
    rw [List.pairwise_cons] at h
    have e : insD (nz x) ((y :: l).map nz) = if leT y.2 x.2 = true then nz y :: insD (nz x) (l.map nz) else nz x :: nz y :: l.map nz := rfl
    rw [e]
    by_cases c : leT y.2 x.2 = true
    · obtain ⟨l', e1, p, o⟩ := ins_ns x l h.2
      rw [if_pos c, e1]
      refine ⟨y :: l', rfl, (p.cons y).trans (.swap ..), List.pairwise_cons.2 ⟨fun z hz => ?_, o⟩⟩
      rcases List.mem_cons.1 (p.mem_iff.1 hz) with rfl | hz
      · exact c
      · exact h.1 z hz
    · rw [if_neg c]
      have hxy : leT x.2 y.2 = true := (leT_total x.2 y.2).resolve_right c
      refine ⟨x :: y :: l, rfl, .refl _, List.pairwise_cons.2 ⟨fun z hz => ?_, List.pairwise_cons.2 h⟩⟩
      rcases List.mem_cons.1 hz with rfl | hz
      · exact hxy
      · exact leT_trans hxy (h.1 z hz)
theorem sort_ns : ∀ (l r : List (T × T)), r.Pairwise (fun a b => leT a.2 b.2 = true) → ∃ l' : List (T × T), (l.map nz).foldl (fun r x => insD x r) (r.map nz) = l'.map nz ∧ l'.Perm (r ++ l) ∧ l'.Pairwise (fun a b => leT a.2 b.2 = true)
  | [], r, h => ⟨r, rfl, by simp, h⟩
  | x :: l, r, h => by
    obtain ⟨r', e, p, o⟩ := ins_ns x r h
    obtain ⟨l', e2, p2, o2⟩ := sort_ns l r' o
    refine ⟨l', by rw [List.map_cons, List.foldl_cons, e, e2], p2.trans ((p.append_right l).trans ?_), o2⟩
    simpa using (List.perm_middle (a := x) (l₁ := r) (l₂ := l)).symm

theorem mem_hnames {k : H} : ∀ {l : List H}, k ∈ l → ∀ {x : T}, x ∈ k.names → x ∈ H.names.namess l
  | y :: r, h, x, hx => by
    rw [H.names.namess, List.mem_append]
    rcases List.mem_cons.1 h with rfl | h
    · exact .inl hx
    · exact .inr (mem_hnames h hx)
theorem hbig_pos : ∀ t : H, 0 < t.big | .el .. => by unfold H.big; omega | .note .. => by simp [H.big] | .pi .. => by simp [H.big]
theorem mem_hbig {x : H} : ∀ {l : List H}, x ∈ l → x.big ≤ H.big.bigs l
  | y :: r, h => by
    unfold H.big.bigs
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := mem_hbig h; omega
theorem len_hbig : ∀ l : List H, l.length ≤ H.big.bigs l
  | [] => by simp [H.big.bigs]
  | x :: r => by have := len_hbig r; have := hbig_pos x; simp only [H.big.bigs, List.length_cons]; omega
theorem zs_map : ∀ l : List H, H.z.zs l = l.map H.z | [] => rfl | x :: r => by rw [H.z.zs, zs_map r]; rfl
theorem tokss_map (q : T → Option T) : ∀ l : List H, (H.toks.tokss q l).flatMap Tok.out = l.flatMap fun x => (x.toks q []).flatMap Tok.out
  | [] => rfl
  | x :: r => by rw [H.toks.tokss, List.flatMap_append, tokss_map q r]; rfl

theorem hns (q : T → Option T) (n d : Nat) (ns : List (T × T)) (hn : ns.length < n) (s : T) (r) : ∃ decls : List (T × T), decls.Perm ns ∧ decls.Pairwise (fun a b => leT a.2 b.2 = true) ∧
    writeNs (htmW q n (d + 1)) n (.the "write") (nsZ ns) (s, r) = (.ok (), (s ++ decls.flatMap declT, r)) := by
  obtain ⟨l, e, p, o⟩ := sort_ns ns [] .nil
  refine ⟨l, by simpa using p, o, ?_⟩
  unfold writeNs
  refine (bind_ok (s' := (s, r)) (a := nsZ ns) rfl).trans ((bind_ok (s' := (s, r)) (a := Z.list (l.map nz)) ?_).trans ?_)
  · show ((.ok (Z.list ((ns.map nz).foldl (fun r x => insD x r) [])), (s, r)) : Res _ _ _) = _
    have e : (ns.map nz).foldl (fun r x => insD x r) [] = l.map nz := e
    rw [e]
  refine over_add (l := l) rfl nz rfl declT (by have := p.length_eq; simp at this; omega) ?_
  intro x _ c r
  obtain ⟨v, k⟩ := x
  refine (bind_ok (s' := (c, r)) (a := (Z.str v, Z.str k)) rfl).trans ?_
  dsimp only
  cases k with
  | nil =>
    refine (bind_ok (s' := (c, r)) (a := false) rfl).trans ?_
    rw [if_neg Bool.false_ne_true]
    refine (bind_ok (s' := (c, r)) (a := Z.str []) rfl).trans ((bind_ok (s' := (c, r)) (a := []) rfl).trans ?_)
    refine (bind_ok (s' := (c, r)) (a := Z.str (v.flatMap (esc1 attribT))) (attrib_run v (c, r))).trans ((bind_ok (s' := (c, r)) (a := v.flatMap (esc1 attribT)) rfl).trans ?_)
    refine (hput q n d _ c r).trans ?_
    rw [show cs "=\"" = [61, 34] from rfl, show cs "\"" = [34] from rfl]; simp [declT]
  | cons a k =>
    refine (bind_ok (s' := (c, r)) (a := true) rfl).trans ?_
    rw [if_pos rfl]
    refine (bind_ok (s' := (c, r)) (a := Z.str (58 :: a :: k)) rfl).trans ((bind_ok (s' := (c, r)) (a := 58 :: a :: k) rfl).trans ?_)
    refine (bind_ok (s' := (c, r)) (a := Z.str (v.flatMap (esc1 attribT))) (attrib_run v (c, r))).trans ((bind_ok (s' := (c, r)) (a := v.flatMap (esc1 attribT)) rfl).trans ?_)
    refine (hput q n d _ c r).trans ?_
    rw [show cs "=\"" = [61, 34] from rfl, show cs "\"" = [34] from rfl]; simp [declT]

theorem htm_run (q : T → Option T) (n : Nat) : ∀ (d : Nat) (t : H) (ns : List (T × T)) (nss : Z) (s : T) (r : List (List Z)), (nss = nsZ ns ∨ nss = .none ∧ ns = []) → t.big ≤ d → t.big ≤ n → ns.length < n →
    (∀ x ∈ t.names, (q x).isSome = true) → ∃ decls : List (T × T), decls.Perm ns ∧ decls.Pairwise (fun a b => leT a.2 b.2 = true) ∧ htmReal q n d (.the "write", t.z, .the "qnames", nss, .none) (s, r) = (.ok (), (s ++ (t.toks q decls).flatMap Tok.out, r)) := by
  intro d; induction d with
  | zero => intro t _ _ _ _ _ h; have := hbig_pos t; omega
  | succ d ih =>
    intro t ns nss s r hns' hd hn hl hq
    let W := htmW q n (d + 1)
    have special : ∀ (g : String) (f : String) (text tail : Option T), (g = "Comment" ∧ f = "<!--%s-->" ∨ g = "ProcessingInstruction" ∧ f = "<?%s?>") →
        htmReal q n (d + 1) (.the "write", elz (.glob g) (oz text) (oz tail) (.list []) [], .the "qnames", nss, .none) (s, r) = (.ok (), (s ++ fill (text.getD (cs "None")) (cs f) ++ escT (tail.getD []), r)) := by
      intro g f text tail h
      unfold htmReal serializeHtml writeNode; dsimp only
      refine (bind_ok (s' := (s, r)) (a := Z.glob g) rfl).trans ((bind_ok (s' := (s, r)) (a := oz text) rfl).trans ?_)
      have nt : noneT (oz text) = text.getD (cs "None") := by cases text <;> rfl
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [if_pos (show W.same (.glob "Comment") (W.glob "Comment") = true from rfl)]
        refine (bind_ok (s' := (s, r)) (a := Z.str (fill (noneT (oz text)) (cs "<!--%s-->"))) rfl).trans ?_
        rw [nt]
        exact (bind_ok (hput q n d _ s r)).trans (htail q n d _ _ _ _ _ _ r)
      · rw [if_neg (show ¬W.same (.glob "ProcessingInstruction") (W.glob "Comment") = true from Bool.false_ne_true), if_pos (show W.same (.glob "ProcessingInstruction") (W.glob "ProcessingInstruction") = true from rfl)]
        refine (bind_ok (s' := (s, r)) (a := Z.str (fill (noneT (oz text)) (cs "<?%s?>"))) rfl).trans ?_
        rw [nt]
        exact (bind_ok (hput q n d _ s r)).trans (htail q n d _ _ _ _ _ _ r)
    have sorted0 : ∃ decls : List (T × T), decls.Perm ns ∧ decls.Pairwise (fun a b => leT a.2 b.2 = true) := by
      obtain ⟨l, _, p, o⟩ := sort_ns ns [] .nil; exact ⟨l, by simpa using p, o⟩
    cases t with
    | note text tail =>
      obtain ⟨l, p, o⟩ := sorted0
      refine ⟨l, p, o, (special "Comment" _ text tail (.inl ⟨rfl, rfl⟩)).trans ?_⟩
      rw [show cs "<!--%s-->" = [60, 33, 45, 45, 37, 115, 45, 45, 62] by decide]
      simp [H.toks, Tok.out, fill, show cs "<!--" = [60, 33, 45, 45] by decide, show cs "-->" = [45, 45, 62] by decide]
    | pi text tail =>
      obtain ⟨l, p, o⟩ := sorted0
      refine ⟨l, p, o, (special "ProcessingInstruction" _ text tail (.inr ⟨rfl, rfl⟩)).trans ?_⟩
      rw [show cs "<?%s?>" = [60, 63, 37, 115, 63, 62] by decide]
      simp [H.toks, Tok.out, fill, show cs "<?" = [60, 63] by decide, show cs "?>" = [63, 62] by decide]
    | el tag text tail attrs kids =>
      have hb : H.big (.el tag text tail attrs kids) = 1 + attrs.length + H.big.bigs kids := by rw [H.big]
      rw [hb] at hd hn
      have hkl := len_hbig kids
      have hz : H.z (.el tag text tail attrs kids) = elz (okz tag) (oz text) (oz tail) (.list (attrs.map fun a => .tup [a.1.z, okz a.2])) (kids.map H.z) := by rw [H.z, zs_map]
      have hkids (s : T) (r) : over W n (H.z (.el tag text tail attrs kids)) () (fun _ e => do_ W "_serialize_html(_, _, _, _)" [.the "write", e, .the "qnames", W.none]) (s, r)
          = (.ok (), (s ++ (H.toks.tokss q kids).flatMap Tok.out, r)) := by
        rw [tokss_map, hz]
        refine over_add (l := kids) rfl H.z rfl _ (by omega) ?_
        intro k hk c r
        have hs := mem_hbig hk
        obtain ⟨l, p, _, e⟩ := ih k [] .none c r (.inr ⟨rfl, rfl⟩) (by omega) (by omega) (by simp; omega) (fun x hx => hq x (by cases tag <;> simp only [H.names, List.mem_append] <;> exact .inr (mem_hnames hk hx)))
        have : l = [] := by simpa using p
        subst this
        exact (bind_ok (a := Z.none) (s' := (c ++ (k.toks q []).flatMap Tok.out, r)) ((bind_ok e).trans rfl)).trans rfl
      unfold htmReal serializeHtml writeNode; dsimp only
      cases tag with
      | none =>
        obtain ⟨l, p, o⟩ := sorted0
        refine ⟨l, p, o, ?_⟩
        refine (bind_ok (s' := (s, r)) (a := Z.none) (by rw [hz]; rfl)).trans ((bind_ok (s' := (s, r)) (a := oz text) (by rw [hz]; rfl)).trans ?_)
        rw [if_neg (show ¬(htmW q n (d + 1)).same .none ((htmW q n (d + 1)).glob "Comment") = true from Bool.false_ne_true),
          if_neg (show ¬(htmW q n (d + 1)).same .none ((htmW q n (d + 1)).glob "ProcessingInstruction") = true from Bool.false_ne_true)]
        refine (bind_ok (a := ()) (s' := (s ++ escT (text.getD []) ++ (H.toks.tokss q kids).flatMap Tok.out, r)) ?_).trans ?_
        · refine (bind_ok (s' := (s, r)) (a := Z.none) rfl).trans ?_
          rw [if_pos (show (htmW q n (d + 1)).isNone .none = true from rfl)]
          exact (bind_ok (htext q n d text s r)).trans (hkids _ r)
        · rw [hz, htail]; simp [H.toks, Tok.out]
      | some k =>
        have hk : (q k.text).isSome = true := hq _ (by simp [H.names])
        have attrsRun (s : T) (r) : over W n (.list (attrs.map fun a => .tup [a.1.z, okz a.2])) () (fun _ x => htmlAttr W (.the "write") (.the "qnames") x) (s, r) =
            (.ok (), (s ++ (attrs.map fun a => (nameOf q a.1, avOf q a.2)).flatMap attrH, r)) := by
          rw [List.flatMap_map]
          refine over_add (l := attrs) rfl (fun a : Key × Option Key => Z.tup [a.1.z, okz a.2]) rfl _ (by omega) ?_
          intro a ha c r
          exact hattr q n d a (fun x hx => hq x (by simp only [H.names, List.cons_append, List.mem_cons, List.mem_append, List.mem_flatMap]; exact .inr (.inl ⟨a, ha, hx⟩))) c r
        have hattrs (s : T) (r) : ∃ decls : List (T × T), decls.Perm ns ∧ decls.Pairwise (fun a b => leT a.2 b.2 = true) ∧
            writeAttrs W n (.the "write") nss (H.z (.el (some k) text tail attrs kids)) (htmlAttr W (.the "write") (.the "qnames")) (s, r) = (.ok (), (s ++ decls.flatMap declT ++ (attrs.map fun a => (nameOf q a.1, avOf q a.2)).flatMap attrH, r)) := by
          obtain ⟨l, p, o, e⟩ := hns q n d ns hl s r
          refine ⟨l, p, o, ?_⟩
          have hn0 : ns = [] → l = [] := fun h => by subst h; simpa using p
          have tr : W.truth nss (s, r) = (.ok (decide (ns ≠ [])), (s, r)) := by
            rcases hns' with rfl | ⟨rfl, rfl⟩
            · cases ns with | nil => rfl | cons a b => rfl
            · rfl
          have decl : (do
              if (← W.truth nss) = true then writeNs W n (.the "write") nss
              over W n (.list (attrs.map fun a => .tup [a.1.z, okz a.2])) () fun _ x => htmlAttr W (.the "write") (.the "qnames") x : M (Q T) Z Unit) (s, r)
              = (.ok (), (s ++ l.flatMap declT ++ (attrs.map fun a => (nameOf q a.1, avOf q a.2)).flatMap attrH, r)) := by
            refine (bind_ok tr).trans ?_
            by_cases h0 : ns = []
            · rw [if_neg (by simp [h0]), hn0 h0]
              refine (attrsRun s r).trans ?_; simp
            · rw [if_pos (by simp [h0])]
              have : nss = nsZ ns := by rcases hns' with h | ⟨_, h⟩; exact h; exact absurd h h0
              rw [this]
              exact (bind_ok e).trans (attrsRun _ r)
          unfold writeAttrs
          refine (bind_ok (s' := (s, r)) (a := Z.list (attrs.map fun a => .tup [a.1.z, okz a.2])) (by rw [hz]; rfl)).trans ((bind_ok (s' := (s, r)) (a := Z.list (attrs.map fun a => .tup [a.1.z, okz a.2])) rfl).trans ?_)
          cases hA : attrs with
          | nil =>
            refine (bind_ok (s' := (s, r)) (a := false) rfl).trans ?_
            rw [if_neg Bool.false_ne_true]
            refine (bind_ok tr).trans ?_
            dsimp only
            by_cases h0 : ns = []
            · rw [if_neg (by simp [h0]), hn0 h0]; simp; rfl
            · rw [if_pos (by simp [h0])]; rw [hA] at decl; exact decl
          | cons a b =>
            refine (bind_ok (s' := (s, r)) (a := true) rfl).trans ?_
            rw [if_pos rfl]
            refine (bind_ok (s' := (s, r)) (a := true) rfl).trans ?_
            dsimp only
            rw [if_pos rfl]; rw [hA] at decl; exact decl
        obtain ⟨l, p, o, ha⟩ := hattrs (s ++ 60 :: nameOf q k) r
        refine ⟨l, p, o, ?_⟩
        refine (bind_ok (s' := (s, r)) (a := k.z) (by rw [hz]; rfl)).trans ((bind_ok (s' := (s, r)) (a := oz text) (by rw [hz]; rfl)).trans ?_)
        rw [if_neg (show ¬(htmW q n (d + 1)).same k.z ((htmW q n (d + 1)).glob "Comment") = true from by cases k <;> exact Bool.false_ne_true),
          if_neg (show ¬(htmW q n (d + 1)).same k.z ((htmW q n (d + 1)).glob "ProcessingInstruction") = true from by cases k <;> exact Bool.false_ne_true)]
        let u : T := s ++ 60 :: nameOf q k ++ l.flatMap declT ++ (attrs.map fun a => (nameOf q a.1, avOf q a.2)).flatMap attrH ++ [62] ++ (if isRaw (nameOf q k) = true then text.getD [] else escT (text.getD [])) ++
          (H.toks.tokss q kids).flatMap Tok.out ++ (if isVoid (nameOf q k) = true then [] else cs "</" ++ nameOf q k ++ [62])
        refine (bind_ok (a := ()) (s' := (u, r)) ?_).trans ?_
        · refine (bind_ok (hidx q n d k hk s r)).trans ?_
          rw [if_neg (show ¬(htmW q n (d + 1)).isNone (.str (nameOf q k)) = true from Bool.false_ne_true)]
          refine (bind_ok (s' := (s, r)) (a := Z.str (60 :: nameOf q k)) rfl).trans ?_
          refine (bind_ok (hput q n d _ s r)).trans ((bind_ok ha).trans ((bind_ok (hput q n d _ _ r)).trans ?_))
          refine (bind_ok (s' := (_, r)) (a := Z.str (lower (nameOf q k))) rfl).trans ?_
          have b2 : ∀ (c : T) (K : M (Q T) Z Unit), (do
              if (← (htmW q n (d + 1)).truth (oz text)) = true then
                if (← (htmW q n (d + 1)).test "_ in _CDATA_CONTENT_ELEMENTS" [.str (lower (nameOf q k))]) = true then writeTo (htmW q n (d + 1)) (.the "write") (oz text)
                else writeTo (htmW q n (d + 1)) (.the "write") (← (htmW q n (d + 1)).call "_escape_cdata(_)" [oz text])
              K : M (Q T) Z Unit) (c, r) = K (c ++ (if isRaw (nameOf q k) = true then text.getD [] else escT (text.getD [])), r) := by
            intro c K
            rcases text with _ | _ | ⟨x, t⟩
            · simp [escT]; rfl
            · simp [escT]; rfl
            · refine (bind_ok (s' := (c, r)) (a := true) rfl).trans ?_
              rw [if_pos rfl]
              refine (bind_ok (s' := (c, r)) (a := isRaw (nameOf q k)) rfl).trans ?_
              cases isRaw (nameOf q k) with
              | true => rfl
              | false =>
                rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true]
                exact (bind_ok (s' := (c, r)) (a := Z.str (escT (x :: t))) (cdata_run (x :: t) (c, r))).trans rfl
          refine (b2 _ _).trans ((bind_ok (hkids _ r)).trans ?_)
          refine (bind_ok (s' := (_, r)) (a := isVoid (nameOf q k)) rfl).trans ?_
          cases hv : isVoid (nameOf q k) with
          | true => rw [if_neg (by simp)]; simp [u, hv]; rfl
          | false =>
            rw [if_pos rfl]
            unfold writeEnd
            refine (bind_ok (s' := (_, r)) (a := Z.str (cs "</" ++ nameOf q k)) rfl).trans ((bind_ok (s' := (_, r)) (a := Z.str (cs "</" ++ nameOf q k ++ cs ">")) rfl).trans ?_)
            refine (hput q n d _ _ r).trans ?_
            rw [show cs ">" = [62] from rfl]; simp [u, hv]
        · rw [hz, htail]
          simp only [H.toks, u]
          congr 2
          simp only [List.flatMap_cons, List.flatMap_append, List.cons_append, Tok.out, List.append_assoc]
          cases isRaw (nameOf q k) <;> cases isVoid (nameOf q k) <;> simp [Tok.out]
end PyLean.TextLibs.Rt.Ht

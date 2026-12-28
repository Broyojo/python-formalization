import PyLean.TextLibs.Dom.ExpatMake
import PyLean.TextLibs.Dom.ExpatInfo

/-!
`FragmentBuilder` and `FragmentBuilderNS` (Lib/xml/dom/expatbuilder.py:576-707, 813-847), `parseFragment`, `parseFragmentString` (:927-956).

The text to parse goes into an external entity of a wrapper document, which is made as a text. Expat is the function `calls` from the wrapper document and the source to the calls that it makes.
-/

namespace PyLean.TextLibs.Dom.Xb

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Dom

/-- A call of the outer parser: a callback, or a reference to an external entity with the four arguments that expat gives. `parse x t` are the calls that the parser which `ExternalEntityParserCreate(x)` makes has for the text t. -/
inductive FEv | ev (e : Ev) | ref (context base sys pub : Option T) (parse : Option T → T → List Ev)
/-- The builder with the fields that FragmentBuilder adds: `originalDocument`, `context`, `fragment`, `_source` (none: None, or not there yet). `done`: its parser has had `Parse(.., True)`. -/
structure FB where
  b : B
  orig : Option Nat
  ctx : Nat
  frag : Option Nat := none
  source : Option T := none
  done : Bool := false
/-- What nodes hold beside the fields of the heap: the entities and the notations of a DocumentType, and `_ns_prefix_uri` where a node has it. Nothing in the parse changes them. -/
structure Side where
  decls : Nat → List Decl × List Decl
  nsp : Nat → Option (List (Option T × Option T))
def internalId : T := cs "http://xml.python.org/entities/fragment-builder/internal"

/-! ### The text of the wrapper document -/
/-- What the body reads of the DocumentType of `originalDocument` -/
structure Dtf where
  pub : Option T
  sys : Option T
  sub : Option T
/-- `ident`, `subset` (:626-635) -/
def identOf : Option Dtf → T
  | none => []
  | some x => if truthy x.pub = true then cs "PUBLIC \"" ++ orNone x.pub ++ cs "\" \"" ++ orNone x.sys ++ cs "\""
    else if truthy x.sys = true then cs "SYSTEM \"" ++ orNone x.sys ++ cs "\"" else []
def subsetOf (c : Ctx) : Option Dtf → Except E T
  | none => .ok []
  | some x => if truthy x.sub = true then .ok (orNone x.sub) else getDeclarations c
/-- `_FRAGMENT_BUILDER_TEMPLATE % (ident, subset, nsattrs)` (:576-589, :637) -/
def template (ident subset ns : T) : T :=
  cs "<!DOCTYPE wrapper\n  " ++ ident ++ cs " [\n  <!ENTITY fragment-builder-internal\n    SYSTEM \"http://xml.python.org/entities/fragment-builder/internal\">\n" ++ subset ++ cs "\n]>\n<wrapper " ++ ns ++ cs "\n>&fragment-builder-internal;</wrapper>"
/-- `FragmentBuilderNS._getNSattrs` (:820-847). The context and its ancestors, each with its `_ns_prefix_uri` if it has one; L are the prefixes that were seen. -/
def nsLoop : List (Option T × Option T) → List (Option T) → T → List (Option T) × T
  | [], l, a => (l, a)
  | (p, u) :: r, l, a =>
    if p ∈ l then nsLoop r l a else
    let name := if truthy p = true then cs "xmlns:" ++ orNone p else cs "xmlns"
    nsLoop r (l ++ [p]) (if a ≠ [] then a ++ cs "\n    " ++ name ++ cs "='" ++ orNone u ++ cs "'" else cs " " ++ name ++ cs "='" ++ orNone u ++ cs "'")
def nsChain : List (Option (List (Option T × Option T))) → List (Option T) → T → T
  | [], _, a => a
  | none :: r, l, a => nsChain r l a
  | some m :: r, l, a => let (l, a) := nsLoop m l a; nsChain r l a
/-- `while context: ... context = context.parentNode`: the node and its ancestors, at most n of them -/
def ancestors (h : H) : Nat → Option Nat → List Nat
  | n + 1, some c => c :: ancestors h n (h.nd c).parent
  | _, _ => []
/-- Every node is true, so the loop ends at a node without a parent. n is a bound for its passes. -/
def getNSattrs (w : Side) (n : Nat) (h : H) (c : Nat) : T := nsChain ((ancestors h n (some c)).map w.nsp) [] []
/-- `FragmentBuilder._getNSattrs` (:684-685): the empty text, whatever the builder is -/
def getNSattrs0 (_ : FB) : T := []
/-- `self.context.ownerDocument.doctype` (:654), as `_getDeclarations` reads it -/
def ctxOf (w : Side) (h : H) (c : Nat) : Ctx := match (h.nd c).doc with
  | none => .document
  | some d => .node ((h.nd d).doctype.map w.decls)

/-! ### The builder -/
/-- A new builder as a state: `initF` below. `_source` is set by parseString. -/
def newF (o : Opt) (ctx : Nat) (h : H) : FB := { b := new o h, orig := if (h.nd ctx).ty = 9 then some ctx else (h.nd ctx).doc, ctx := ctx }
/-- What `FragmentBuilder(context, options)` and `FragmentBuilderNS(context, options)` make: what `ExpatBuilder.__init__` sets, and three fields of their own -/
structure MadeF where
  m : Made0
  orig : Option Nat
  ctx : Nat
  frag : Option Nat
/-- `FragmentBuilder.__init__` (:602-609), for the class with namespaces or without; `options` is None when it is left out. The reset in `ExpatBuilder.__init__` is that of the class, so `fragment` is None. -/
def initF (cls : Bool) (context : Nat) (options : Option Opt) (h : H) : MadeF :=
  { m := initM cls options h, orig := if (h.nd context).ty = 9 then some context else (h.nd context).doc, ctx := context, frag := none }
/-- The options with the class, as the other bodies take them -/
def MadeF.opt (x : MadeF) : Opt := { x.m.opts with ns := x.m.cls }
def MadeF.fb (x : MadeF) : FB := { b := x.m.st, orig := x.orig, ctx := x.ctx, frag := x.frag }
/-- `FragmentBuilder.reset` (:611-613), `FragmentBuilderNS.reset` (:816-818) -/
def resetF (o : Opt) (f : FB) : FB := { f with b := reset o f.b, frag := none }
/-- `ExpatBuilder.external_entity_ref_handler` (:341-342): 1, and nothing else -/
def extRef (_context _base _systemId _publicId : Option T) (b : B) : Except E Int × B := (.ok 1, b)
/-- -1 after a parse without an exception -/
def answer (r : Except E Unit) : Except E Int := match r with | .ok _ => .ok (-1) | .error e => .error e
/-- The fragment, or the exception -/
def given (r : Except E Unit) (x : Option Nat) : Except E (Option Nat) := match r with | .ok _ => .ok x | .error e => .error e
def noBytes : E := ⟨"TypeError", [.s (cs "a bytes-like object is required, not 'NoneType'")]⟩
/-- One call of the parser that `ExternalEntityParserCreate(context)` has made. It has the handlers that the outer parser k had then, and keeps them: a Rejecter or Skipper reads and sets the handlers of `builder._parser`, the outer one (:516-523, :528-538). So it is in place there, and the next call does not go through it. Without a filter there is none, and the two parsers have the same handlers all the time.
So an end tag can come when the current node is the fragment itself; `_finish_end_element` (:396) asks it for its tagName. With namespaces no element is rejected at its start tag (xb-filter-start-ns), and this does not happen. -/
def endsFrag (o : Opt) (e : Ev) (s : B) : Bool := match e, s.cur with | .stop _, some c => !o.ns && !s.finE && (s.h.nd c).ty == 11 | _, _ => false
def noTag : E := ⟨"AttributeError", [.s (cs "'DocumentFragment' object has no attribute 'tagName'")]⟩
def subStep (o : Opt) (k : B) (e : Ev) (s : B) : S := match o.flt with
  | none => on o e s
  | some _ => if endsFrag o e s = true then fail noTag { s with cur := none } else match on o e { s with crut := [], pi := k.pi, com := k.com, chars := k.chars, cds := k.cds } with
    | (r, t) => match t.crut with
      | [] => (r, { t with crut := s.crut, pi := s.pi, com := s.com, chars := s.chars, cds := s.cds })
      | (false, _) :: _ => (r, { t with crut := (false, 0) :: s.crut, pi := false, com := false, chars := false, cds := false })
      | (true, _) :: _ => (r, { t with crut := (true, 0) :: s.crut, pi := s.pi, com := s.com, chars := s.chars, cds := s.cds })
def runSub (o : Opt) (k : B) : List Ev → B → S
  | [], s => ok s
  | e :: r, s => andThen (subStep o k e s) (runSub o k r)
theorem runSub_none {o : Opt} (h : o.flt = none) (k : B) : ∀ (l : List Ev) (s : B), runSub o k l s = run o l s
  | [], _ => rfl
  | e :: r, s => by
    have : subStep o k e s = on o e s := by unfold subStep; rw [h]
    unfold runSub run; rw [this]; congr 1; funext t; exact runSub_none h k r t
/-- `external_entity_ref_handler` (:687-707). The fragment is `document.createDocumentFragment()`; the `finally` puts the document and the current node back and drops the source. -/
def onRef (o : Opt) (context base sys pub : Option T) (parse : Option T → T → List Ev) (f : FB) : Except E Int × FB :=
  if sys = some internalId then
    match f.orig with
    | none => (.error (noneHas "createDocumentFragment"), f)  -- parseString has raised before in such a builder; `self.document` would be None here
    | some d =>
      let (n, h) := createDocumentFragment d f.b.h
      let s0 := { f.b with h := h, doc := d, cur := some n }
      match (match f.source with | none => (.error noBytes, s0) | some t => runSub o f.b (parse context t) s0 : Except E Unit × B) with
      | (r, s) => (answer r, { f with b := { s with doc := f.b.doc, cur := f.b.cur }, frag := some n, source := none })
  else match extRef context base sys pub f.b with | (r, b) => (r, { f with b := b })
def runFr (o : Opt) : List FEv → FB → Except E Unit × FB
  | [], f => (.ok (), f)
  | .ev e :: r, f => match on o e f.b with
    | (.ok (), s) => runFr o r { f with b := s }
    | (.error e, s) => (.error e, { f with b := s })
  | .ref x b sys y parse :: r, f => match onRef o x b sys y parse f with
    | (.ok _, f) => runFr o r f
    | (.error e, f) => (.error e, f)
def dtOf (h : H) (d : Nat) : Option Dtf := (h.nd d).doctype.map fun n => ⟨(h.nd n).pub, (h.nd n).sys, (h.nd n).sub⟩
/-- `FragmentBuilder.parseString` (:620-646). The exceptions of the lines before `try` leave the builder with its parser and its source. The parser stays after the parse, and expat refuses a second text: `calls true` are the calls of a parser that is done (an ExpatError, `parsing finished`). -/
def parseStringF (o : Opt) (w : Side) (calls : Bool → T → List FEv) (n : Nat) (string : T) (f : FB) : Except E (Option Nat) × FB :=
  let f := { f with source := some string, b := getParser o f.b }
  match f.orig with
  | none => (.error (noneHas "doctype"), f)
  | some d => match subsetOf (ctxOf w f.b.h f.ctx) (dtOf f.b.h d) with
    | .error e => (.error e, f)
    | .ok subset => match runFr o (calls f.done (template (identOf (dtOf f.b.h d)) subset (if o.ns = true then getNSattrs w n f.b.h f.ctx else getNSattrs0 f))) f with
      | (.error e, f) => (.error e, resetF o { f with done := true })
      | (.ok (), f) => (.ok f.frag, resetF o { f with done := true })
/-- `FragmentBuilder.parseFile` (:615-618): one `file.read()` without an argument, which can raise. The file is what `read` gives, by its argument. -/
def parseFileF (o : Opt) (w : Side) (calls : Bool → T → List FEv) (n : Nat) (file : Option Nat → Except E T) (f : FB) : Except E (Option Nat) × FB :=
  match file none with
  | .error e => (.error e, f)
  | .ok t => parseStringF o w calls n t f
/-- What is given to parseFragment: a name, for which `open` can raise, or a file object -/
inductive FSrc | path (name : T) (r : Except E (Option Nat → Except E T)) | file (f : Option Nat → Except E T)
/-- `parseFragment` (:927-944) -/
def parseFragment (ns : Option Bool) (w : Side) (calls : Bool → T → List FEv) (n : Nat) (src : FSrc) (c : Nat) (h : H) : Except E (Option Nat) × H × List Eff :=
  let m := if nsArg ns = true then initF true c none h else initF false c none h
  match src with
  | .path _ (.error e) => (.error e, m.fb.b.h, [])
  | .path name (.ok rd) => let (r, f) := parseFileF m.opt w calls n rd m.fb; (r, f.b.h, [.opened name (cs "rb"), .closed])
  | .file rd => let (r, f) := parseFileF m.opt w calls n rd m.fb; (r, f.b.h, [])
/-- `parseFragmentString` (:947-956) -/
def parseFragmentString (ns : Option Bool) (w : Side) (calls : Bool → T → List FEv) (n : Nat) (string : T) (c : Nat) (h : H) : Except E (Option Nat) × H :=
  let m := if nsArg ns = true then initF true c none h else initF false c none h
  let (r, f) := parseStringF m.opt w calls n string m.fb
  (r, f.b.h)

/-! ### The laws -/
/-- The four forms of the text for the identifiers -/
inductive Ident : Option Dtf → T → Prop
  | none : Ident none []
  | pub (x : Dtf) (p : T) : x.pub = some p → p ≠ [] → Ident (some x) (cs "PUBLIC \"" ++ p ++ cs "\" \"" ++ x.sys.getD (cs "None") ++ cs "\"")
  | sys (x : Dtf) (y : T) : x.pub = none ∨ x.pub = some [] → x.sys = some y → y ≠ [] → Ident (some x) (cs "SYSTEM \"" ++ y ++ cs "\"")
  | bare (x : Dtf) : x.pub = none ∨ x.pub = some [] → x.sys = none ∨ x.sys = some [] → Ident (some x) []
/-- Where the internal subset comes from: nothing without a doctype; the text that the doctype has; and else, for None and the empty text, the declarations made again -/
inductive Subset (c : Ctx) : Option Dtf → Except E T → Prop
  | none : Subset c none (.ok [])
  | text (x : Dtf) (t : T) : x.sub = some t → t ≠ [] → Subset c (some x) (.ok t)
  | again (x : Dtf) : x.sub = none ∨ x.sub = some [] → Subset c (some x) (getDeclarations c)
/-- The declarations that count: the first for each prefix -/
def firsts : List (Option T × Option T) → List (Option T × Option T)
  | [] => []
  | x :: r => x :: (firsts r).filter fun y => y.1 ≠ x.1
/-- `xmlns:p='u'`, or `xmlns='u'` for the prefixes None and "" -/
def nsText (x : Option T × Option T) : T := (match x.1 with | some (c :: p) => cs "xmlns:" ++ c :: p | _ => cs "xmlns") ++ cs "='" ++ x.2.getD (cs "None") ++ cs "'"
def under : List T → T
  | [] => []
  | a :: r => cs "\n    " ++ a ++ under r
/-- l are the node c, its parent, and so on up to a node without a parent. -/
inductive Up (h : H) : Nat → List Nat → Prop
  | top {c} : (h.nd c).parent = none → Up h c [c]
  | step {c p l} : (h.nd c).parent = some p → Up h p l → Up h c (c :: l)
/-- The attributes: from the context outwards over all ancestors, the first declaration for each prefix, one under the other behind a blank. A node without `_ns_prefix_uri` gives nothing. -/
def NsLaw (p : Side → Nat → H → Nat → T) : Prop := ∀ (w : Side) (h : H) (c : Nat) (l : List Nat), Up h c l → ∀ n, l.length ≤ n →
  p w n h c = match (firsts (l.map fun x => (w.nsp x).getD []).flatten).map nsText with
  | [] => []
  | a :: r => cs " " ++ a ++ under r
/-- What a reference does. Another entity: 1, and nothing changes. The one of the wrapper, in a builder between two calls (`Ok`), whose source is a text with the content t: -1, and a new DocumentFragment of the original document without a parent, which is `fragment`; its children are the nodes of the content, as in a document, with the original document as ownerDocument, new, and each Attr too. The builder has its Document and current node again, and no source; the tables and flags are as they were, and no node that was there has changed.
For any calls, any filter and any state: what the calls do that the parser made for the first argument, the context, has for the source, one after the other with the handlers that the outer parser had at the start (`runSub`), from the state with the new fragment as current node and the original document; their exception goes on; the Document and the current node are put back in both cases, and the source is dropped. A builder whose source is gone: TypeError, with the same end. -/
def RefLaw (p : Opt → Option T → Option T → Option T → Option T → (Option T → T → List Ev) → FB → Except E Int × FB) : Prop := ∀ (o : Opt) (x b y : Option T) (f : FB),
  (∀ sys parse, sys ≠ some (cs "http://xml.python.org/entities/fragment-builder/internal") → p o x b sys y parse f = (.ok 1, f)) ∧
  (∀ (d c lw : Nat) (t : Ct) (s : T) (parse : Option T → T → List Ev), o.flt = none → f.orig = some d → f.source = some s → parse x s = events t → Ok lw o f.b c → CtOk o t → ∃ g, p o x b (some internalId) y parse f = (.ok (-1), g) ∧
    g.frag = some f.b.h.top ∧ g.orig = f.orig ∧ g.ctx = f.ctx ∧ g.source = none ∧ g.b.cur = some c ∧ Same f.b g.b ∧ Good g.b.h ∧ (∀ y < f.b.h.top, norm (g.b.h.nd y) = norm (f.b.h.nd y)) ∧
    f.b.h.top < g.b.h.top ∧ norm { g.b.h.nd f.b.h.top with kids := [] } = norm { ty := 11, name := cs "#document-fragment", doc := some d } ∧
    Desc g.b.h (IsD d) (f.b.h.top + 1) g.b.h.top (g.b.h.nd f.b.h.top).kids (treeOf o f.b.info none t) ∧ AttsOk f.b.h.top d g.b.h) ∧
  (∀ (d : Nat) (s : T) (parse : Option T → T → List Ev) (r : Except E Unit) (u : B), f.orig = some d → f.source = some s → runSub o f.b (parse x s) { f.b with h := (createDocumentFragment d f.b.h).2, doc := d, cur := some f.b.h.top } = (r, u) →
    p o x b (some internalId) y parse f = (answer r, ⟨{ u with doc := f.b.doc, cur := f.b.cur }, f.orig, f.ctx, some f.b.h.top, none, f.done⟩)) ∧
  ∀ (d : Nat) (parse : Option T → T → List Ev), f.orig = some d → f.source = none →
    p o x b (some internalId) y parse f = (.error ⟨"TypeError", [.s (cs "a bytes-like object is required, not 'NoneType'")]⟩, ⟨{ f.b with h := (createDocumentFragment d f.b.h).2 }, f.orig, f.ctx, some f.b.h.top, none, f.done⟩)
/-- What `_getDeclarations` sees: the declarations of the doctype of the ownerDocument of the context. A Document has no ownerDocument. -/
inductive Sees (w : Side) (h : H) (c : Nat) : Ctx → Prop
  | document : (h.nd c).doc = none → Sees w h c .document
  | bare (d : Nat) : (h.nd c).doc = some d → (h.nd d).doctype = none → Sees w h c (.node none)
  | dt (d t : Nat) : (h.nd c).doc = some d → (h.nd d).doctype = some t → Sees w h c (.node (some (w.decls t)))
/-- parseString of a FragmentBuilder, for every builder, every filter and whatever expat does. The text becomes the source, and there is a parser. No original document (the ownerDocument of the context is None): AttributeError. The text that expat gets is the template with the identifiers, the internal subset and, with namespaces, the attributes; when the declarations cannot be made, their exception, before the parse, and the builder keeps the source and the parser. Then the calls run that expat makes for it (what it makes depends on whether this parser has parsed before, as does the next parse); when one raises, that exception goes on, ParseEscape too, after a reset; else the fragment is the result, and there is a reset. -/
def FragLaw (p : Opt → Side → (Bool → T → List FEv) → Nat → T → FB → Except E (Option Nat) × FB) : Prop := ∀ (o : Opt) (w : Side) (calls : Bool → T → List FEv) (n : Nat) (t : T) (f : FB),
  let g : FB := ⟨getParser o f.b, f.orig, f.ctx, f.frag, some t, f.done⟩
  (f.orig = none → p o w calls n t f = (.error ⟨"AttributeError", [.s (cs "'NoneType' object has no attribute 'doctype'")]⟩, g)) ∧
  ∀ d, f.orig = some d → ∃ i c r, Ident (dtOf f.b.h d) i ∧ Sees w f.b.h f.ctx c ∧ Subset c (dtOf f.b.h d) r ∧
    (∀ e, r = .error e → p o w calls n t f = (.error e, g)) ∧
    ∀ s, r = .ok s → ∀ a u, runFr o (calls f.done (cs "<!DOCTYPE wrapper\n  " ++ i ++ cs " [\n  <!ENTITY fragment-builder-internal\n    SYSTEM \"http://xml.python.org/entities/fragment-builder/internal\">\n" ++ s ++ cs "\n]>\n<wrapper " ++ (if o.ns = true then getNSattrs w n f.b.h f.ctx else []) ++ cs "\n>&fragment-builder-internal;</wrapper>")) g = (a, u) →
      p o w calls n t f = (given a u.frag, resetF o { u with done := true })
/-- parseFile: one read, without an argument; when it raises, that, and the builder is as it was; else the parse of what it gave. What the file gives for a read with an argument is not looked at. -/
def FragFileLaw (p : Opt → Side → (Bool → T → List FEv) → Nat → (Option Nat → Except E T) → FB → Except E (Option Nat) × FB) : Prop := ∀ o w calls n f (file : Option Nat → Except E T),
  (∀ e, file none = .error e → p o w calls n file f = (.error e, f)) ∧ ∀ t, file none = .ok t → p o w calls n file f = parseStringF o w calls n t f
/-- A FragmentBuilder can be used once. When expat refuses a second text (`calls true` is an exception at once), there is no fragment after the first. An ExpatBuilder drops its parser and can go on (xb-builder). -/
def OnceLaw (p : Opt → Side → (Bool → T → List FEv) → Nat → T → FB → Except E (Option Nat) × FB) : Prop := ∀ (o : Opt) w calls n (t u : T) (f : FB) (e : E) x, (∀ y, calls true y = [.ev (.bad e)]) →
  (p o w calls n t f).1 = .ok x → ∃ e1, (p o w calls n u (p o w calls n t f).2).1 = .error e1
/-- parseFragment and parseFragmentString: parseFile and parseString of a new builder for the context, with the default options, with or without namespaces, and with them when the argument is left out; its nodes are new. A name is opened first, with the mode rb; when `open` raises, that; the file is closed after the parse, also when the read or the parse raises. A file object is not closed. -/
def FragModLaw (p : Option Bool → Side → (Bool → T → List FEv) → Nat → FSrc → Nat → H → Except E (Option Nat) × H × List Eff) (q : Option Bool → Side → (Bool → T → List FEv) → Nat → T → Nat → H → Except E (Option Nat) × H) : Prop := ∀ (a : Option Bool) (b : Bool) w calls n c h, (a = some b ∨ a = none ∧ b = true) →
  (∀ name e, ∃ g, p a w calls n (.path name (.error e)) c h = (.error e, g, []) ∧ ∀ y < h.top, g.nd y = h.nd y) ∧
  (∀ name file, let r := parseFileF { ns := b } w calls n file (newF { ns := b } c h); p a w calls n (.file file) c h = (r.1, r.2.b.h, []) ∧ p a w calls n (.path name (.ok file)) c h = (r.1, r.2.b.h, [.opened name (cs "rb"), .closed])) ∧
  ∀ t, let r := parseStringF { ns := b } w calls n t (newF { ns := b } c h); q a w calls n t c h = (r.1, r.2.b.h)
/-- The constructor, and reset: the original document is the context when that is a Document, and else its ownerDocument, which may be None; there is no fragment; the rest is what ExpatBuilder does (`MakeLaw`, `NewLaw`, `ResetLaw`): the options are those given, and for None the default ones; the filter goes into a controller, and without one `_finish_start_element` is `id`; the reset is that of the class. -/
def FragNewLaw (i : Bool → Nat → Option Opt → H → MadeF) (rs : Opt → FB → FB) : Prop := (∀ cls c x h, let f := i cls c x h
    f.ctx = c ∧ ((h.nd c).ty = 9 → f.orig = some c) ∧ ((h.nd c).ty ≠ 9 → f.orig = (h.nd c).doc) ∧ f.frag = none ∧ f.m.cls = cls ∧ (∀ o, x = some o → f.m.opts = o) ∧ (x = none → f.m.opts = ⟨true, true, true, true, true, true, none⟩) ∧
    f.m.ctl = f.m.opts.flt ∧ (f.m.plain = true ↔ f.m.opts.flt = none) ∧ f.m.st = new { f.m.opts with ns := cls } h) ∧
  ∀ o f, rs o f = ⟨reset o f.b, f.orig, f.ctx, none, f.source, f.done⟩

theorem filter_firsts (l : List (Option T × Option T)) (p : Option T) : ∀ q : Option T × Option T → Bool, ((firsts l).filter q).filter (fun y => y.1 ≠ p) = ((firsts l).filter fun y => y.1 ≠ p).filter q := fun q => by
  rw [List.filter_filter, List.filter_filter]; congr 1; funext y; rw [Bool.and_comm]
theorem nsName_eq (p : Option T) (u : Option T) : (if truthy p = true then cs "xmlns:" ++ orNone p else cs "xmlns") ++ cs "='" ++ orNone u ++ cs "'" = nsText (p, u) := by
  unfold nsText orNone truthy
  match p with
  | none => rfl
  | some [] => rfl
  | some (c :: p) => rfl
/-- The text so far for the declarations k -/
def shown (k : List (Option T × Option T)) : T := match k.map nsText with | [] => [] | a :: r => cs " " ++ a ++ under r
theorem under_snoc : ∀ (l : List T) (x : T), under (l ++ [x]) = under l ++ (cs "\n    " ++ x)
  | [], x => by simp [under]
  | a :: l, x => by rw [List.cons_append, under, under_snoc l x, under]; simp only [List.append_assoc]
theorem shown_snoc (k : List (Option T × Option T)) (x : Option T × Option T) : shown (k ++ [x]) = if shown k ≠ [] then shown k ++ cs "\n    " ++ nsText x else cs " " ++ nsText x := by
  cases k with
  | nil => rw [if_neg (by simp [shown])]; simp [shown, under]
  | cons a r =>
    have : shown (a :: r) = cs " " ++ nsText a ++ under (r.map nsText) := rfl
    rw [if_pos (by rw [this, show cs " " = [32] by decide]; simp)]
    show cs " " ++ nsText a ++ under ((r ++ [x]).map nsText) = _
    rw [List.map_append, List.map_singleton, under_snoc, this]; simp only [List.append_assoc]
/-- The new ones of l, when the prefixes s were seen -/
def fresh (s : List (Option T)) (l : List (Option T × Option T)) : List (Option T × Option T) := (firsts l).filter fun y => y.1 ∉ s
theorem fresh_cons (s : List (Option T)) (x : Option T × Option T) (l) : fresh s (x :: l) = if x.1 ∈ s then fresh s l else x :: fresh (s ++ [x.1]) l := by
  unfold fresh; rw [firsts, List.filter_cons]
  by_cases h : x.1 ∈ s
  · rw [if_neg (by simpa using h), if_pos h, List.filter_filter]
    congr 1; funext y; by_cases q : y.1 = x.1
    · simp [q, h]
    · simp [q]
  · rw [if_pos (by simpa using h), if_neg h, List.filter_filter]
    congr 2; funext y; simp only [List.mem_append, List.mem_singleton, not_or, Bool.decide_and]
theorem nsLoop_ok : ∀ (m rest : List (Option T × Option T)) (s : List (Option T)) (k : List (Option T × Option T)), ∃ s', nsLoop m s (shown k) = (s', shown (k ++ (fresh s m))) ∧ fresh s (m ++ rest) = fresh s m ++ fresh s' rest
  | [], rest, s, k => ⟨s, by simp [nsLoop, fresh, firsts], by simp [fresh, firsts]⟩
  | (p, u) :: m, rest, s, k => by
    unfold nsLoop
    rw [List.cons_append, fresh_cons, fresh_cons]
    by_cases h : p ∈ s
    · rw [if_pos h, if_pos h, if_pos h]; exact nsLoop_ok m rest s k
    · rw [if_neg h, if_neg h, if_neg h]
      obtain ⟨s', e1, e2⟩ := nsLoop_ok m rest (s ++ [p]) (k ++ [(p, u)])
      refine ⟨s', ?_, by rw [e2]; rfl⟩
      rw [show k ++ (p, u) :: fresh (s ++ [p]) m = k ++ [(p, u)] ++ fresh (s ++ [p]) m by simp, ← e1, shown_snoc, ← nsName_eq]
      dsimp only; congr 1
      split <;> simp only [List.append_assoc]
theorem nsChain_ok : ∀ (c : List (Option (List (Option T × Option T)))) (s : List (Option T)) (k : List (Option T × Option T)), nsChain c s (shown k) = shown (k ++ fresh s (c.map (·.getD [])).flatten)
  | [], s, k => by simp [nsChain, fresh, firsts]
  | none :: r, s, k => by unfold nsChain; rw [nsChain_ok r s k]; rfl
  | some m :: r, s, k => by
    unfold nsChain
    obtain ⟨s', e1, e2⟩ := nsLoop_ok m (r.map (·.getD [])).flatten s k
    rw [e1]; dsimp only
    rw [nsChain_ok r s', List.map_cons, List.flatten_cons]
    show _ = shown (k ++ fresh s (m ++ _))
    rw [e2, List.append_assoc]
theorem ancestors_up {h : H} {c : Nat} {l : List Nat} (u : Up h c l) : ∀ n, l.length ≤ n → ancestors h n (some c) = l := by
  induction u with
  | @top c e => intro n hn; cases n with
    | zero => simp at hn
    | succ n => unfold ancestors; rw [e]; cases n <;> rfl
  | step e _ ih => intro n hn; cases n with
    | zero => simp at hn
    | succ n => unfold ancestors; rw [e, ih n (by simp at hn; omega)]
theorem nsLaw_proven : NsLaw getNSattrs := by
  intro w h c l u n hn
  have := nsChain_ok (l.map w.nsp) [] []
  unfold getNSattrs; rw [ancestors_up u n hn, show ([] : T) = shown [] from rfl, this, List.nil_append, List.map_map]
  unfold fresh; rw [show ∀ m, ((firsts m).filter fun y => y.1 ∉ ([] : List (Option T))) = firsts m from fun m => List.filter_eq_self.2 fun _ _ => by simp]
  rfl
theorem fragNewLaw_proven : FragNewLaw initF resetF := by
  refine ⟨fun cls c x h => ⟨rfl, fun e => if_pos e, fun e => if_neg e, rfl, ?_⟩, fun _ _ => rfl⟩
  cases x with
  | none => exact ⟨rfl, (fun o e => by cases e), fun _ => rfl, rfl, ⟨fun _ => rfl, fun _ => rfl⟩, rfl⟩
  | some o =>
    obtain ⟨ns, nd, en, wh, cd, co, fl⟩ := o
    cases fl with
    | none => exact ⟨rfl, (fun o e => by cases e; rfl), (fun e => by cases e), rfl, ⟨fun _ => rfl, fun _ => rfl⟩, rfl⟩
    | some f => exact ⟨rfl, (fun o e => by cases e; rfl), (fun e => by cases e), rfl, ⟨(fun e => by cases e), fun e => by cases e⟩, rfl⟩
/-- `newF` is the state that the constructor leaves. -/
theorem initF_fb (cls : Bool) (c : Nat) (x : Option Opt) (h : H) : (initF cls c x h).fb = newF (initF cls c x h).opt c h := by
  obtain ⟨_, _, _, _, _, _, _, _, _, e⟩ := fragNewLaw_proven.1 cls c x h
  unfold MadeF.fb; rw [e]; rfl
theorem frag_new (d : Nat) (h : H) : createDocumentFragment d h = (h.top, (alloc { ty := 11, name := cs "#document-fragment", doc := some d } h).2) := by
  unfold createDocumentFragment withDoc; exact Prod.ext rfl (upd_alloc _ _ (fun x => { x with doc := some d }))
theorem ref_run (o : Opt) (x b y : Option T) (f : FB) (d : Nat) (s : T) (parse : Option T → T → List Ev) (r : Except E Unit) (u : B) (h1 : f.orig = some d) (h2 : f.source = some s)
    (h3 : runSub o f.b (parse x s) { f.b with h := (createDocumentFragment d f.b.h).2, doc := d, cur := some f.b.h.top } = (r, u)) :
    onRef o x b (some internalId) y parse f = (answer r, ⟨{ u with doc := f.b.doc, cur := f.b.cur }, f.orig, f.ctx, some f.b.h.top, none, f.done⟩) := by
  unfold onRef; rw [if_pos rfl]
  split
  · rename_i e; rw [h1] at e; cases e
  · rename_i d' e; rw [h1] at e; cases e
    rw [h2]; dsimp only
    rw [show (createDocumentFragment d f.b.h).1 = f.b.h.top from rfl, h3]
theorem refLaw_proven : RefLaw onRef := by
  intro o x b y f
  refine ⟨fun sys parse h => if_neg h, fun d c lw t s0 parse hf ho hs hp K ok => ?_, fun d s parse r u h1 h2 h3 => ref_run o x b y f d s parse r u h1 h2 h3, fun d parse h1 h2 => ?_⟩
  · have RR : ∀ r u, run o (events t) { f.b with h := (alloc { ty := 11, name := cs "#document-fragment", doc := some d } f.b.h).2, doc := d, cur := some f.b.h.top } = (r, u) → _ := fun r u h => ref_run o x b y f d s0 parse r u ho hs (by rw [hp, frag_new, runSub_none hf]; exact h)
    generalize hh : (alloc ({ ty := 11, name := cs "#document-fragment", doc := some d } : Nd) f.b.h).2 = h
    have nd : h.nd f.b.h.top = { ty := 11, name := cs "#document-fragment", doc := some d } := by rw [← hh]; exact if_pos rfl
    have ht : h.top = f.b.h.top + 1 := by rw [← hh]; rfl
    have old : ∀ y < f.b.h.top, h.nd y = f.b.h.nd y := fun y hy => by rw [← hh]; exact old_alloc _ _ hy
    have K1 : Ok f.b.h.top o { f.b with h := h, doc := d, cur := some f.b.h.top } f.b.h.top := by
      refine ⟨rfl, by show _ < h.top; omega, by rw [← hh]; exact K.good.alloc _ rfl ⟨rfl, rfl, rfl⟩, by show childTypes (h.nd _).ty ≠ []; rw [nd]; exact (by decide : childTypes 11 ≠ []), by show (h.nd _).ty ≠ 2; rw [nd]; exact (by decide : (11 : Nat) ≠ 2), by show _ ∉ (h.nd _).kids; rw [nd]; exact List.not_mem_nil,
        K.crut, K.chars, K.pi, K.com, K.cds, K.cd, K.nsq, K.fin, fun x x1 x2 hx => ?_⟩
      have x2 : x < h.top := x2
      have : x = f.b.h.top := by omega
      subst this; have hx : (h.nd f.b.h.top).ty = 2 := hx; rw [nd] at hx; cases hx
    obtain ⟨s, r1, S⟩ := content_ok hf t _ f.b.h.top (f.b.h.top + 1) [] none ok K1 (Nat.lt_succ_self _) (by show _ ≤ h.top; omega) ⟨[], by show (h.nd _).kids = _; rw [nd]; rfl, .nil, fun _ x hx => by cases hx⟩
    rw [hh] at RR
    rw [RR _ _ r1]
    obtain ⟨l, k1, D⟩ := S.kids
    rw [List.nil_append] at k1
    have fk : ({ f.b with h := h, doc := d, cur := some f.b.h.top } : B).h.nd f.b.h.top = _ := nd
    refine ⟨_, rfl, rfl, rfl, rfl, rfl, K.cur, ⟨rfl, S.pre.same.info, S.pre.same.ents⟩, S.ok.good, fun y hy => ?_, by have := S.pre.top; exact Nat.lt_of_lt_of_le (by show _ < h.top; omega) this, ?_, ?_, by have A := S.ok.atts; rw [S.pre.same.doc] at A; exact A⟩
    · exact (S.pre.far y (by omega) (by omega) (by rw [fk]; exact List.not_mem_nil)).trans (congrArg norm (old y hy))
    · refine S.pre.self.trans ?_; rw [fk]
    · show Desc s.h _ _ _ (s.h.nd _).kids _; rw [k1]; exact D
  · unfold onRef; rw [if_pos rfl]
    split
    · rename_i e; rw [h1] at e; cases e
    · rename_i d' e; rw [h1] at e; cases e
      rw [h2]; rfl
theorem fragLaw_proven : FragLaw parseStringF := by
  intro o w calls n t f g
  refine ⟨fun h => ?_, fun d hd => ?_⟩
  · unfold parseStringF; dsimp only
    split
    · rfl
    · rename_i e; rw [h] at e; cases e
  have hh : (getParser o f.b).h = f.b.h := by unfold getParser install; split <;> rfl
  have I : Ident (dtOf f.b.h d) (identOf (dtOf f.b.h d)) := by
    cases dtOf f.b.h d with
    | none => exact .none
    | some x =>
      show Ident _ (if truthy x.pub = true then _ else if truthy x.sys = true then _ else _)
      rcases truthy_iff x.pub with ⟨p, h1, h2, h3, h4⟩ | ⟨h1, h3⟩
      · rw [if_pos h3, h4]; exact .pub x p h1 h2
      · rw [if_neg (by rw [h3]; decide)]
        rcases truthy_iff x.sys with ⟨p, g1, g2, g3, g4⟩ | ⟨g1, g3⟩
        · rw [if_pos g3, g4]; exact .sys x p h1 g1 g2
        · rw [if_neg (by rw [g3]; decide)]; exact .bare x h1 g1
  have J : Subset (ctxOf w f.b.h f.ctx) (dtOf f.b.h d) (subsetOf (ctxOf w f.b.h f.ctx) (dtOf f.b.h d)) := by
    cases dtOf f.b.h d with
    | none => exact .none
    | some x =>
      show Subset _ _ (if truthy x.sub = true then _ else _)
      rcases truthy_iff x.sub with ⟨p, h1, h2, h3, h4⟩ | ⟨h1, h3⟩
      · rw [if_pos h3, h4]; exact .text x p h1 h2
      · rw [if_neg (by rw [h3]; decide)]; exact .again x h1
  have C : Sees w f.b.h f.ctx (ctxOf w f.b.h f.ctx) := by
    unfold ctxOf
    split
    · rename_i e; exact .document e
    · rename_i d e; cases q : (f.b.h.nd d).doctype with
      | none => exact .bare d e q
      | some t => exact .dt d t e q
  have P : parseStringF o w calls n t f = match subsetOf (ctxOf w f.b.h f.ctx) (dtOf f.b.h d) with
      | .error e => (.error e, g)
      | .ok subset => match runFr o (calls f.done (template (identOf (dtOf f.b.h d)) subset (if o.ns = true then getNSattrs w n f.b.h f.ctx else []))) g with
        | (.error e, f) => (.error e, resetF o { f with done := true })
        | (.ok (), f) => (.ok f.frag, resetF o { f with done := true }) := by
    unfold parseStringF; dsimp only; split
    · rename_i e; rw [hd] at e; cases e
    · rename_i d' e; rw [hd] at e; cases e; rw [hh]; rfl
  refine ⟨_, _, _, I, C, J, fun e he => by rw [P, he], fun s hs a u hr => ?_⟩
  rw [P, hs]; dsimp only
  unfold template; rw [hr]; cases a <;> rfl
theorem ident_eq {x : Option Dtf} {i : T} (h : Ident x i) : i = identOf x := by
  cases h with
  | none => rfl
  | pub x p h1 h2 => rcases truthy_iff x.pub with ⟨q, g1, _, g3, g4⟩ | ⟨g1, _⟩
                     · unfold identOf; dsimp only; rw [if_pos g3, g4]; rw [h1] at g1; cases g1; rfl
                     · rw [h1] at g1; rcases g1 with g | g <;> cases g; exact absurd rfl h2
  | sys x y h1 h2 h3 =>
    have a : truthy x.pub = false := by rcases h1 with h | h <;> rw [h] <;> rfl
    unfold identOf; dsimp only; rw [if_neg (by rw [a]; decide)]
    rcases truthy_iff x.sys with ⟨q, g1, _, g3, g4⟩ | ⟨g1, _⟩
    · rw [if_pos g3, g4]; rw [h2] at g1; cases g1; rfl
    · rw [h2] at g1; rcases g1 with g | g <;> cases g; exact absurd rfl h3
  | bare x h1 h2 =>
    have a : truthy x.pub = false := by rcases h1 with h | h <;> rw [h] <;> rfl
    have b : truthy x.sys = false := by rcases h2 with h | h <;> rw [h] <;> rfl
    unfold identOf; dsimp only; rw [if_neg (by rw [a]; decide), if_neg (by rw [b]; decide)]
theorem subset_eq {c : Ctx} {x : Option Dtf} {r : Except E T} (h : Subset c x r) : r = subsetOf c x := by
  cases h with
  | none => rfl
  | text x t h1 h2 => rcases truthy_iff x.sub with ⟨q, g1, _, g3, g4⟩ | ⟨g1, _⟩
                      · unfold subsetOf; dsimp only; rw [if_pos g3, g4]; rw [h1] at g1; cases g1; rfl
                      · rw [h1] at g1; rcases g1 with g | g <;> cases g; exact absurd rfl h2
  | again x h1 =>
    have a : truthy x.sub = false := by rcases h1 with h | h <;> rw [h] <;> rfl
    unfold subsetOf; dsimp only; rw [if_neg (by rw [a]; decide)]
theorem sees_eq {w : Side} {h : H} {n : Nat} {c : Ctx} (x : Sees w h n c) : c = ctxOf w h n := by
  unfold ctxOf; cases x with
  | document e => rw [e]
  | bare d e f => rw [e]; dsimp only; rw [f]; rfl
  | dt d t e f => rw [e]; dsimp only; rw [f]; rfl
/-- The law leaves one function. -/
theorem frag_only {p} (L : FragLaw p) : p = parseStringF := by
  funext o w calls n t f
  obtain ⟨a1, a2⟩ := L o w calls n t f
  obtain ⟨b1, b2⟩ := fragLaw_proven o w calls n t f
  cases h : f.orig with
  | none => rw [a1 h, b1 h]
  | some d =>
    obtain ⟨i, c, r, i1, i2, i3, i4, i5⟩ := a2 d h
    obtain ⟨i', c', r', j1, j2, j3, j4, j5⟩ := b2 d h
    have e1 := (ident_eq i1).trans (ident_eq j1).symm
    have e2 := (sees_eq i2).trans (sees_eq j2).symm
    subst e1; subst e2
    have e3 := (subset_eq i3).trans (subset_eq j3).symm
    subst e3
    cases hr : r with
    | error e => rw [i4 e hr, j4 e hr]
    | ok s => rw [i5 s hr _ _ rfl, j5 s hr _ _ rfl]
theorem onceLaw_proven : OnceLaw parseStringF := by
  intro o w calls n t u f e x hc h
  have key : ∀ g : FB, g.done = true → ∃ e1, (parseStringF o w calls n u g).1 = .error e1 := fun g hg => by
    obtain ⟨b1, b2⟩ := fragLaw_proven o w calls n u g
    cases h : g.orig with
    | none => exact ⟨_, by rw [b1 h]⟩
    | some d =>
      obtain ⟨i, c, r, _, _, _, j4, j5⟩ := b2 d h
      cases hr : r with
      | error e => exact ⟨_, by rw [j4 e hr]⟩
      | ok s => exact ⟨e, by rw [j5 s hr (.error e) _ (by rw [hg, hc]; rfl)]; rfl⟩
  apply key
  obtain ⟨b1, b2⟩ := fragLaw_proven o w calls n t f
  cases hd : f.orig with
  | none => rw [b1 hd] at h; cases h
  | some d =>
    obtain ⟨i, c, r, _, _, _, j4, j5⟩ := b2 d hd
    cases hr : r with
    | error e => rw [j4 e hr] at h; cases h
    | ok s => rw [j5 s hr _ _ rfl]; rfl
theorem fragFileLaw_proven : FragFileLaw parseFileF := fun _ _ _ _ _ _ => ⟨fun _ h => by unfold parseFileF; rw [h], fun _ h => by unfold parseFileF; rw [h]⟩
theorem fragModLaw_proven : FragModLaw parseFragment parseFragmentString := by
  intro a b w calls n c h hab
  have hb : nsArg a = b := by rcases hab with rfl | ⟨rfl, rfl⟩ <;> rfl
  unfold parseFragment parseFragmentString; rw [hb]
  refine ⟨fun name e => ⟨(new { ns := b } h).h, by cases b <;> rfl, fun y hy => by cases b <;> exact old_alloc _ _ hy⟩, fun name rd => by cases b <;> exact ⟨rfl, rfl⟩, fun t => by cases b <;> rfl⟩
/-- `ExpatBuilder.external_entity_ref_handler`: 1 for all arguments, which it does not look at, and the builder is as it was. The body is constant. So is the one of `FragmentBuilder._getNSattrs`: the empty text. -/
def ConstLaw (p : Option T → Option T → Option T → Option T → B → Except E Int × B) (q : FB → T) : Prop := (∀ a b c d s, p a b c d s = (.ok 1, s)) ∧ ∀ f, q f = []
theorem constLaw_proven : ConstLaw extRef getNSattrs0 := ⟨fun _ _ _ _ _ => rfl, fun _ => rfl⟩

/-! ### Wrong functions -/
theorem extRef_wrong1 : ¬ConstLaw (fun _ _ _ _ s => (.ok 0, s)) getNSattrs0 := fun L => by
  have := L.1 none none none none (new {} h0); cases this
theorem getNSattrs0_wrong1 : ¬ConstLaw extRef (fun _ => cs " xmlns=''") := fun L => by
  have := L.2 (newF {} 0 h0); revert this; decide
/-- 0: a Document with the element 1, which has the element 2; the document 3 with the DocumentType 4 (internal subset empty) and the element 5 -/
def hF : H := ⟨fun x => if x = 0 then { ty := 9, kids := [1] } else if x = 1 then { ty := 1, doc := some 0, parent := some 0, kids := [2] } else if x = 2 then { ty := 1, doc := some 0, parent := some 1 }
  else if x = 3 then { ty := 9, kids := [4, 5], doctype := some 4 } else if x = 4 then { ty := 10, doc := some 3, parent := some 3, pub := some (cs "p"), sys := some (cs "s"), sub := some [] } else if x = 5 then { ty := 1, doc := some 3, parent := some 3 } else {}, 6⟩
/-- The ownerDocument also for a Document -/
theorem fragNew_wrong1 : ¬FragNewLaw (fun cls c x h => { initF cls c x h with orig := (h.nd c).doc }) resetF := fun L => by
  have := (L.1 true 0 none hF).2.1 rfl; cases this
/-- The context as original document -/
theorem fragNew_wrong2 : ¬FragNewLaw (fun cls c x h => { initF cls c x h with orig := some c }) resetF := fun L => by
  have := (L.1 true 1 none hF).2.2.1 (by decide); revert this; decide
/-- reset without `self.fragment = None` -/
theorem fragNew_wrong3 : ¬FragNewLaw initF (fun o f => { f with b := reset o f.b }) := fun L => by
  have := congrArg FB.frag (L.2 {} { newF {} 0 hF with frag := some 1 }); cases this
/-- reset that drops the source -/
theorem fragNew_wrong4 : ¬FragNewLaw initF (fun o f => { f with b := reset o f.b, frag := none, source := none }) := fun L => by
  have := congrArg FB.source (L.2 {} { newF {} 0 hF with source := some [] }); cases this

/-- The options are not handed on -/
theorem fragNew_wrong5 : ¬FragNewLaw (fun cls c _ h => initF cls c none h) resetF := fun L => by
  have := congrArg Opt.comments ((L.1 true 0 (some { comments := false }) hF).2.2.2.2.2.1 _ rfl); revert this; decide
/-- The filter is lost -/
theorem fragNew_wrong6 : ¬FragNewLaw (fun cls c x h => let f := initF cls c x h; { f with m := { f.m with ctl := none } }) resetF := fun L => by
  have := congrArg Option.isSome (L.1 true 0 (some { flt := some (always 1) }) hF).2.2.2.2.2.2.2.1; revert this; decide
/-- `_finish_start_element` is always `id` -/
theorem fragNew_wrong7 : ¬FragNewLaw (fun cls c x h => let f := initF cls c x h; { f with m := { f.m with plain := true } }) resetF := fun L => by
  have := (L.1 true 0 (some { flt := some (always 1) }) hF).2.2.2.2.2.2.2.2.1.1 rfl; cases this
/-- The class comes from the option -/
theorem fragNew_wrong8 : ¬FragNewLaw (fun _ c x h => initF ((x.getD {}).ns) c x h) resetF := fun L => by
  have := (L.1 false 0 none hF).2.2.2.2.1; revert this; decide

def wN : Side := ⟨fun _ => ([], []), fun x => if x = 2 then some [(some (cs "p"), some (cs "u"))] else if x = 1 then some [(some (cs "p"), some (cs "v")), (none, some (cs "w"))] else none⟩
theorem up2 : Up hF 2 [2, 1, 0] := .step rfl (.step rfl (.top rfl))
/-- Every declaration, also the hidden ones -/
def nsAll (w : Side) (n : Nat) (h : H) (c : Nat) : T := shown ((ancestors h n (some c)).map fun x => (w.nsp x).getD []).flatten
theorem nsattrs_wrong1 : ¬NsLaw nsAll := fun L => by have := L wN hF 2 _ up2 3 (by decide); revert this; decide +kernel
/-- Only the context -/
theorem nsattrs_wrong2 : ¬NsLaw (fun w _ h c => getNSattrs w 1 h c) := fun L => by have := L wN hF 2 _ up2 3 (by decide); revert this; decide +kernel
/-- The declaration that is furthest out -/
theorem nsattrs_wrong3 : ¬NsLaw (fun w n h c => nsChain ((ancestors h n (some c)).reverse.map w.nsp) [] []) := fun L => by have := L wN hF 2 _ up2 3 (by decide); revert this; decide +kernel
/-- Without the prefix None -/
theorem nsattrs_wrong4 : ¬NsLaw (fun w n h c => nsChain ((ancestors h n (some c)).map fun x => (w.nsp x).map (·.filter fun y => y.1.isSome)) [] []) := fun L => by have := L wN hF 2 _ up2 3 (by decide); revert this; decide +kernel

/-- a builder for the element 1, in the middle of the wrapper, with a source -/
def fR : FB := { newF {} 1 hF with source := some [] }
def oR : Opt := { ns := false }
def eR : E := ⟨"ValueError", []⟩
theorem ref3 (p) (L : RefLaw p) (parse : Option T → T → List Ev) (r) (u) (h : runSub oR fR.b (parse none []) { fR.b with h := (createDocumentFragment 0 fR.b.h).2, doc := 0, cur := some fR.b.h.top } = (r, u)) :
    p oR none none (some internalId) none parse fR = (answer r, ⟨{ u with doc := fR.b.doc, cur := fR.b.cur }, fR.orig, fR.ctx, some fR.b.h.top, none, fR.done⟩) := (L oR none none none fR).2.2.1 0 [] parse r u rfl rfl h
/-- 1 for the fragment too -/
theorem ref_wrong1 : ¬RefLaw (fun o x b sys y parse f => match onRef o x b sys y parse f with | (.ok _, g) => (.ok 1, g) | r => r) := fun L => by
  have := congrArg Prod.fst (ref3 _ L (fun _ _ => []) (.ok ()) _ rfl); cases this
/-- The state is put back only without an exception -/
def onRef_wrong2 (o : Opt) (x b sys y : Option T) (parse : Option T → T → List Ev) (f : FB) : Except E Int × FB := match onRef o x b sys y parse f with
  | (.error e, g) => (.error e, { g with b := { g.b with cur := g.frag } })
  | r => r
theorem ref_wrong2 : ¬RefLaw onRef_wrong2 := fun L => by
  have := congrArg (fun x => x.2.b.cur) (ref3 _ L (fun _ _ => [.bad eR]) (.error eR) _ rfl); revert this; decide +kernel
/-- The source stays -/
theorem ref_wrong3 : ¬RefLaw (fun o x b sys y parse f => let r := onRef o x b sys y parse f; (r.1, { r.2 with source := f.source })) := fun L => by
  have := congrArg (fun x => x.2.source) (ref3 _ L (fun _ _ => []) (.ok ()) _ rfl); cases this
/-- The fragment belongs to the document of the wrapper -/
theorem ref_wrong4 : ¬RefLaw (fun o x b sys y parse f => onRef o x b sys y parse { f with orig := some f.b.doc }) := fun L => by
  have := congrArg (fun x => x.2.orig) (ref3 _ L (fun _ _ => []) (.ok ()) _ rfl); revert this; decide +kernel
/-- Every external entity is the fragment -/
theorem ref_wrong5 : ¬RefLaw (fun o x b _ y parse f => onRef o x b (some internalId) y parse f) := fun L => by
  have := congrArg Prod.fst ((L oR none none none fR).1 none (fun _ _ => []) (by decide)); cases this

/-- A parser for another context than the one that expat gave does not know the entity -/
theorem ref4 (p) (L : RefLaw p) : (p oR (some (cs "c")) none (some internalId) none (fun x _ => if x = some (cs "c") then [] else [.bad eR]) fR).1 = .ok (-1) := by
  rw [(L oR (some (cs "c")) none none fR).2.2.1 0 [] _ (.ok ()) _ rfl rfl rfl]; rfl
/-- The parser is made for the base -/
theorem ref_wrong6 : ¬RefLaw (fun o x b sys y parse f => onRef o x b sys y (fun _ => parse b) f) := fun L => by
  have := ref4 _ L; revert this; decide +kernel
/-- The parser is made for None -/
theorem ref_wrong7 : ¬RefLaw (fun o x b sys y parse f => onRef o none b sys y parse f) := fun L => by
  have := ref4 _ L; revert this; decide +kernel
/-- The source is not looked at -/
theorem ref_wrong8 : ¬RefLaw (fun o x b sys y parse f => onRef o x b sys y (fun x _ => parse x (cs "a")) f) := fun L => by
  have := congrArg (fun r => r.1) (ref3 _ L (fun _ t => if t = [] then [] else [.bad eR]) (.ok ()) _ rfl); revert this; decide +kernel

def w0 : Side := ⟨fun _ => ([], [⟨cs "n", none, some (cs "y"), none, none⟩]), fun _ => none⟩
/-- expat, as far as the tests need it: the length of the text decides; a parser that is done refuses -/
def callsT (k : Nat) (done : Bool) (t : T) : List FEv := if done = true then [.ev (.bad eR)] else if t.length = k then [.ref none none (some internalId) none fun _ _ => []] else [.ev (.bad noBytes)]
def lenOf (c : Nat) : Nat := let f := newF oR c hF; match f.orig with
  | none => 0
  | some d => match subsetOf (ctxOf w0 hF c) (dtOf hF d) with | .ok s => (template (identOf (dtOf hF d)) s []).length | .error _ => 0
abbrev PS := Opt → Side → (Bool → T → List FEv) → Nat → T → FB → Except E (Option Nat) × FB
/-- What is looked at: the fragment, the field after it, whether the parser is there, and the second parse -/
def look (p : PS) (c : Nat) (k : Nat) : Option (Option Nat) × Option Nat × Bool × Bool × Bool :=
  let r := p oR w0 (callsT k) 9 [] (newF oR c hF)
  (match r.1 with | .ok x => some x | .error _ => none, r.2.frag, r.2.b.live, r.2.done, r.2.b.cur == some r.2.b.doc)
theorem frag_wrong (p : PS) (c : Nat) (k : Nat) (h : look p c k ≠ look parseStringF c k) : ¬FragLaw p := fun L => h (by rw [frag_only L])
/-- `return self.fragment` after the reset -/
theorem frag_wrong1 : ¬FragLaw (fun o w calls n t f => let r := parseStringF o w calls n t f; (r.1.map fun _ => r.2.frag, r.2)) := frag_wrong _ 1 (lenOf 1) (by decide +kernel)
/-- `self._parser = None` at the end, as the line that is commented out has it -/
theorem frag_wrong2 : ¬FragLaw (fun o w calls n t f => let r := parseStringF o w calls n t f; (r.1, { r.2 with done := false, b := { r.2.b with live := false } })) := frag_wrong _ 1 (lenOf 1) (by decide +kernel)
/-- The empty internal subset as it is, without `_getDeclarations` -/
def subsetOf_wrong (_ : Ctx) : Option Dtf → Except E T | none => .ok [] | some x => .ok (x.sub.getD [])
def parseStringF_with (sb : Ctx → Option Dtf → Except E T) (idn : Option Dtf → T) (rs : Opt → FB → FB) : PS := fun o w calls n string f =>
  let f := { f with source := some string, b := getParser o f.b }
  match f.orig with
  | none => (.error (noneHas "doctype"), f)
  | some d => match sb (ctxOf w f.b.h f.ctx) (dtOf f.b.h d) with
    | .error e => (.error e, f)
    | .ok subset => match runFr o (calls f.done (template (idn (dtOf f.b.h d)) subset (if o.ns = true then getNSattrs w n f.b.h f.ctx else getNSattrs0 f))) f with
      | (.error e, f) => (.error e, rs o { f with done := true })
      | (.ok (), f) => (.ok f.frag, resetF o { f with done := true })
theorem frag_wrong3 : ¬FragLaw (parseStringF_with subsetOf_wrong identOf resetF) := frag_wrong _ 5 (lenOf 5) (by decide +kernel)
/-- The system identifier alone when there are both -/
theorem frag_wrong4 : ¬FragLaw (parseStringF_with subsetOf (fun x => match x with | some d => if truthy d.sys = true then cs "SYSTEM \"" ++ orNone d.sys ++ cs "\"" else [] | none => []) resetF) := frag_wrong _ 5 (lenOf 5) (by decide +kernel)
/-- No reset after an exception -/
theorem frag_wrong5 : ¬FragLaw (parseStringF_with subsetOf identOf fun _ f => { f with b := { f.b with cur := none } }) := frag_wrong _ 1 0 (by decide +kernel)
/-- A builder that can go on -/
theorem once_wrong1 : ¬OnceLaw (fun o w calls n t f => let r := parseStringF o w calls n t f; (r.1, { r.2 with done := false, b := { r.2.b with live := false } })) := fun L => by
  obtain ⟨e, h⟩ := L oR w0 (callsT (lenOf 1)) 9 [] [] (newF oR 1 hF) eR (some 7) (fun _ => rfl) (by decide +kernel)
  have := congrArg (fun x => match x with | .ok _ => true | .error _ => false) h
  revert this; dsimp only; decide +kernel
/-- parseFile that takes a read that fails for an empty file -/
theorem fragFile_wrong1 : ¬FragFileLaw (fun o w calls n file f => parseStringF o w calls n (match file none with | .ok t => t | .error _ => []) f) := fun L => by
  have := congrArg (fun x => x.2.source) ((L oR w0 (callsT 0) 9 (newF oR 1 hF) (fun _ => .error eR)).1 eR rfl); revert this; decide +kernel
/-- `file.read(16*1024)` -/
theorem fragFile_wrong2 : ¬FragFileLaw (fun o w calls n file f => parseFileF o w calls n (fun _ => file (some 16384)) f) := fun L => by
  have := congrArg (fun x => x.2.source) ((L oR w0 (callsT 0) 9 (newF oR 1 hF) (fun n => if n = none then .ok (cs "a") else .ok [])).2 _ rfl); revert this; decide +kernel
/-- The source of the builder when the read raises: the parser is there already -/
theorem fragFile_wrong3 : ¬FragFileLaw (fun o w calls n file f => match parseFileF o w calls n file f with | (.error e, g) => (.error e, { g with b := getParser o g.b }) | r => r) := fun L => by
  have := congrArg (fun x => x.2.b.live) ((L oR w0 (callsT 0) 9 (newF oR 1 hF) (fun _ => .error eR)).1 eR rfl); revert this; decide +kernel
/-- The file stays open -/
theorem fragMod_wrong1 : ¬FragModLaw (fun ns w calls n src c h => let r := parseFragment ns w calls n src c h; (r.1, r.2.1, r.2.2.filter (· ≠ .closed))) parseFragmentString := fun L => by
  have := congrArg (fun x => x.2.2) ((L (some false) false w0 (callsT 0) 9 1 hF (.inl rfl)).2.1 [] (fun _ => .ok [])).2; revert this; decide +kernel
/-- Always with namespaces -/
theorem fragMod_wrong2 : ¬FragModLaw parseFragment (fun _ => parseFragmentString (some true)) := fun L => by
  have := congrArg (fun x => match x.1 with | .ok _ => true | .error _ => false) ((L (some false) false wN (callsT (template [] [] []).length) 9 2 hF (.inl rfl)).2.2 []); revert this; decide +kernel
/-- Text mode -/
theorem fragMod_wrong3 : ¬FragModLaw (fun ns w calls n src c h => let r := parseFragment ns w calls n src c h; (r.1, r.2.1, r.2.2.map fun | .opened n _ => .opened n (cs "r") | x => x)) parseFragmentString := fun L => by
  have := congrArg (fun x => x.2.2) ((L none true w0 (callsT 0) 9 1 hF (.inr ⟨rfl, rfl⟩)).2.1 (cs "a.xml") (fun _ => .ok [])).2; revert this; decide +kernel
/-- parseFragmentString without namespaces when the argument is left out -/
theorem fragMod_wrong4 : ¬FragModLaw parseFragment (fun a => parseFragmentString (some (a.getD false))) := fun L => by
  have := congrArg (fun x => match x.1 with | .ok _ => true | .error _ => false) ((L none true wN (callsT (template [] [] []).length) 9 2 hF (.inr ⟨rfl, rfl⟩)).2.2 []); revert this; decide +kernel
/-- parseFragment without namespaces when the argument is left out -/
theorem fragMod_wrong5 : ¬FragModLaw (fun a => parseFragment (some (a.getD false))) parseFragmentString := fun L => by
  have := congrArg (fun x => match x.1 with | .ok _ => true | .error _ => false) ((L none true wN (callsT (template [] [] []).length) 9 2 hF (.inr ⟨rfl, rfl⟩)).2.1 [] (fun _ => .ok [])).1; revert this; decide +kernel

/-! ### What is not so -/
/-- A fragment builder can have a filter that rejects or skips an element, as a builder can. Not so: the crutch is on the outer parser, so the end tag of the element goes to the builder, which takes the fragment itself for the element that ends. -/
def FragFilterSame (p : Opt → Option T → Option T → Option T → Option T → (Option T → T → List Ev) → FB → Except E Int × FB) : Prop := ∀ (F : Flt) (f : FB) (d : Nat) (n : T) (v : Int), F = always v → v = 1 ∨ v = 2 ∨ v = 3 →
  f.orig = some d → f.source = some [] → ∃ g, p (oF F) none none (some internalId) none (fun _ _ => [.start n [], .stop n]) f = (.ok (-1), g)
theorem fragFilterSame_refuted : ¬FragFilterSame onRef := fun L => by
  obtain ⟨g, h⟩ := L _ fR 0 (cs "c") 2 rfl (.inr (.inl rfl)) rfl rfl
  have := congrArg (fun x => match x.1 with | .ok _ => true | .error _ => false) h
  revert this; dsimp only; decide +kernel
/-- The parse of a fragment changes nothing of the document that the context is in. Not so: the text may begin with `<?xml version="1.0" encoding="utf-8"?>`, as the text of an entity may, and then `version` and `encoding` of that document are set. -/
def FragDocSame (p : Opt → Option T → Option T → Option T → Option T → (Option T → T → List Ev) → FB → Except E Int × FB) : Prop := ∀ (o : Opt) (f : FB) (d : Nat) (parse : Option T → T → List Ev), o.flt = none → f.orig = some d → d < f.b.h.top →
  norm ((p o none none (some internalId) none parse f).2.b.h.nd d) = norm (f.b.h.nd d)
theorem fragDocSame_refuted : ¬FragDocSame onRef := fun L => by
  have := congrArg Nd.enc (L oR fR 0 (fun _ _ => [.xmlDecl (some (cs "1.0")) (some (cs "utf-8")) (-1)]) rfl rfl (by decide))
  revert this; decide +kernel

/-! ### The entries -/
def RefHere : Prop := ConstLaw extRef getNSattrs0 ∧ RefLaw onRef
theorem refHere : RefHere := ⟨constLaw_proven, refLaw_proven⟩
def FragFilterHere : Prop := FragFilterSame onRef
theorem fragFilterHere_refuted : ¬FragFilterHere := fragFilterSame_refuted
def FragDocHere : Prop := FragDocSame onRef
theorem fragDocHere_refuted : ¬FragDocHere := fragDocSame_refuted
def FragHere : Prop := FragNewLaw initF resetF ∧ NsLaw getNSattrs ∧ FragLaw parseStringF ∧ OnceLaw parseStringF ∧ FragFileLaw parseFileF ∧ FragModLaw parseFragment parseFragmentString
theorem fragHere : FragHere := ⟨fragNewLaw_proven, nsLaw_proven, fragLaw_proven, onceLaw_proven, fragFileLaw_proven, fragModLaw_proven⟩
end PyLean.TextLibs.Dom.Xb

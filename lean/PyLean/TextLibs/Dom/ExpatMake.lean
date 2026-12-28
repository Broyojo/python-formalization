import PyLean.TextLibs.Dom.ExpatFile
import PyLean.TextLibs.Dom.ExpatFltWrong

/-!
The constructors of the builders, their parser with its settings and handlers, `makeBuilder` and `parse` (Lib/xml/dom/expatbuilder.py:112-196, 461-462, 718-729, 898-913, 959-964).
-/

namespace PyLean.TextLibs.Dom.Xb

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Dom

/-! ### The parser of a builder -/
/-- A pyexpat parser: a number for the object, what `ParserCreate` got, the settings, and the handlers that are set, each with the name of the method it is bound to -/
structure Psr where
  id : Nat
  sep : Option T := none
  prefixes : Bool := false
  buffer : Bool := false
  ordered : Bool := false
  specified : Bool := false
  handlers : List (String × String) := []
  deriving DecidableEq
/-- `_parser`, the parser whose `intern.setdefault` is `_intern_setdefault`, and the number for the next new parser -/
structure Pb where
  psr : Option Psr := none
  intern : Option Nat := none
  next : Nat := 0
  deriving DecidableEq
/-- `ExpatBuilder.createParser` (:152-154), `Namespaces.createParser` (:718-722) -/
def createParser (n : Nat) : Psr := { id := n }
def createParserNS (n : Nat) : Psr := { ({ id := n, sep := some [32] } : Psr) with prefixes := true }
def Psr.set (p : Psr) (h m : String) : Psr := { p with handlers := p.handlers ++ [(h, m)] }
/-- `if c: parser.h = self.m` -/
def Psr.setIf (p : Psr) (c : Bool) (h m : String) : Psr := if c = true then p.set h m else p
/-- `if self._options.cdata_sections: ... else: ...` (:187-192) -/
def Psr.setText (p : Psr) (c : Bool) : Psr :=
  if c = true then ((p.set "StartCdataSectionHandler" "start_cdata_section_handler").set "EndCdataSectionHandler" "end_cdata_section_handler").set "CharacterDataHandler" "character_data_handler_cdata"
  else p.set "CharacterDataHandler" "character_data_handler"
/-- `ExpatBuilder.install` (:175-196) and, in the classes with namespaces, `Namespaces.install` (:724-729) -/
def installP (o : Opt) (p : Psr) : Psr :=
  ((((((((((((((p.set "StartDoctypeDeclHandler" "start_doctype_decl_handler").set "StartElementHandler" "first_element_handler").set "EndElementHandler" "end_element_handler").set "ProcessingInstructionHandler" "pi_handler").setIf
    o.entities "EntityDeclHandler" "entity_decl_handler").set "NotationDeclHandler" "notation_decl_handler").setIf
    o.comments "CommentHandler" "comment_handler").setText o.cdata).set "ExternalEntityRefHandler" "external_entity_ref_handler").set "XmlDeclHandler" "xml_decl_handler").set "ElementDeclHandler" "element_decl_handler").set
    "AttlistDeclHandler" "attlist_decl_handler").setIf (o.ns && o.nsDecls) "StartNamespaceDeclHandler" "start_namespace_decl_handler"))
/-- `getParser` (:156-165). A parser object is true. -/
def getParserP (o : Opt) (b : Pb) : Psr × Pb := match b.psr with
  | some p => (p, b)
  | none =>
    let p := if o.ns = true then createParserNS b.next else createParser b.next
    let p := { p with buffer := true }
    let p := { p with ordered := true }
    let p := { p with specified := true }
    let p := installP o p
    (p, { psr := some p, intern := some p.id, next := b.next + 1 })
/-- The handler h is the method m, for a builder with these options -/
inductive Wants (o : Opt) : String → String → Prop
  | dt : Wants o "StartDoctypeDeclHandler" "start_doctype_decl_handler"
  | start : Wants o "StartElementHandler" "first_element_handler"
  | stop : Wants o "EndElementHandler" "end_element_handler"
  | pi : Wants o "ProcessingInstructionHandler" "pi_handler"
  | ent : o.entities = true → Wants o "EntityDeclHandler" "entity_decl_handler"
  | nota : Wants o "NotationDeclHandler" "notation_decl_handler"
  | com : o.comments = true → Wants o "CommentHandler" "comment_handler"
  | cdOn : o.cdata = true → Wants o "StartCdataSectionHandler" "start_cdata_section_handler"
  | cdOff : o.cdata = true → Wants o "EndCdataSectionHandler" "end_cdata_section_handler"
  | textC : o.cdata = true → Wants o "CharacterDataHandler" "character_data_handler_cdata"
  | text : o.cdata = false → Wants o "CharacterDataHandler" "character_data_handler"
  | ref : Wants o "ExternalEntityRefHandler" "external_entity_ref_handler"
  | xml : Wants o "XmlDeclHandler" "xml_decl_handler"
  | el : Wants o "ElementDeclHandler" "element_decl_handler"
  | att : Wants o "AttlistDeclHandler" "attlist_decl_handler"
  | ns : o.ns = true → o.nsDecls = true → Wants o "StartNamespaceDeclHandler" "start_namespace_decl_handler"
/-- getParser: the parser that the builder has, and nothing changes; or a new one, which the builder then has. A new one splits names at a blank and gives prefixes in the classes with namespaces, and not in the others; it buffers text, gives attributes as a list, and only those that are written; its handlers are those of `Wants` and no others; its table of texts is the one that `_intern` uses. -/
def ParserLaw (p : Opt → Pb → Psr × Pb) : Prop := ∀ (o : Opt) (b : Pb),
  (∀ q, b.psr = some q → p o b = (q, b)) ∧
  (b.psr = none → let r := (p o b).1; (p o b).2 = { psr := some r, intern := some b.next, next := b.next + 1 } ∧ r.id = b.next ∧
    (o.ns = true → r.sep = some (cs " ") ∧ r.prefixes = true) ∧ (o.ns = false → r.sep = none ∧ r.prefixes = false) ∧ r.buffer = true ∧ r.ordered = true ∧ r.specified = true ∧
    ∀ h m, (h, m) ∈ r.handlers ↔ Wants o h m)
/-- The handlers in the order in which they are set -/
def handlersOf (o : Opt) : List (String × String) :=
  [("StartDoctypeDeclHandler", "start_doctype_decl_handler"), ("StartElementHandler", "first_element_handler"), ("EndElementHandler", "end_element_handler"), ("ProcessingInstructionHandler", "pi_handler")] ++
  ((if o.entities = true then [("EntityDeclHandler", "entity_decl_handler")] else []) ++ ([("NotationDeclHandler", "notation_decl_handler")] ++ ((if o.comments = true then [("CommentHandler", "comment_handler")] else []) ++
  ((if o.cdata = true then [("StartCdataSectionHandler", "start_cdata_section_handler"), ("EndCdataSectionHandler", "end_cdata_section_handler"), ("CharacterDataHandler", "character_data_handler_cdata")] else [("CharacterDataHandler", "character_data_handler")]) ++
  ([("ExternalEntityRefHandler", "external_entity_ref_handler"), ("XmlDeclHandler", "xml_decl_handler"), ("ElementDeclHandler", "element_decl_handler"), ("AttlistDeclHandler", "attlist_decl_handler")] ++
  (if o.ns = true ∧ o.nsDecls = true then [("StartNamespaceDeclHandler", "start_namespace_decl_handler")] else []))))))
theorem handlers_wants (o : Opt) (h m : String) : (h, m) ∈ handlersOf o ↔ Wants o h m := by
  constructor
  · intro hm
    unfold handlersOf at hm
    rcases List.mem_append.1 hm with hm | hm
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .dt
      · exact .start
      · exact .stop
      · exact .pi
    rcases List.mem_append.1 hm with hm | hm
    · split at hm
      · cases List.mem_singleton.1 hm; exact .ent (by assumption)
      · cases hm
    rcases List.mem_append.1 hm with hm | hm
    · cases List.mem_singleton.1 hm; exact .nota
    rcases List.mem_append.1 hm with hm | hm
    · split at hm
      · cases List.mem_singleton.1 hm; exact .com (by assumption)
      · cases hm
    rcases List.mem_append.1 hm with hm | hm
    · split at hm
      · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact .cdOn (by assumption)
        · exact .cdOff (by assumption)
        · exact .textC (by assumption)
      · rename_i q; cases List.mem_singleton.1 hm; exact .text (by simpa using q)
    rcases List.mem_append.1 hm with hm | hm
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .ref
      · exact .xml
      · exact .el
      · exact .att
    split at hm
    · rename_i q; cases List.mem_singleton.1 hm; exact .ns q.1 q.2
    · cases hm
  · intro w; unfold handlersOf; cases w <;> simp_all
theorem set_handlers (p : Psr) (h m : String) : (p.set h m).handlers = p.handlers ++ [(h, m)] := rfl
theorem setIf_handlers (p : Psr) (c : Bool) (h m : String) : (p.setIf c h m).handlers = p.handlers ++ (if c = true then [(h, m)] else []) := by cases c; exact (List.append_nil _).symm; rfl
theorem setText_handlers (p : Psr) (c : Bool) : (p.setText c).handlers = p.handlers ++ (if c = true then [("StartCdataSectionHandler", "start_cdata_section_handler"), ("EndCdataSectionHandler", "end_cdata_section_handler"), ("CharacterDataHandler", "character_data_handler_cdata")] else [("CharacterDataHandler", "character_data_handler")]) := by
  cases c
  · rfl
  · unfold Psr.setText; rw [if_pos rfl, set_handlers, set_handlers, set_handlers, if_pos rfl]; simp only [List.append_assoc, List.cons_append, List.nil_append]
theorem install_handlers (o : Opt) (p : Psr) : (installP o p).handlers = p.handlers ++ handlersOf o := by
  unfold installP handlersOf
  simp only [set_handlers, setIf_handlers, setText_handlers, List.append_assoc, List.cons_append, List.nil_append, Bool.and_eq_true]
/-- The other fields of a parser -/
def Psr.rest (p : Psr) : Nat × Option T × Bool × Bool × Bool × Bool := (p.id, p.sep, p.prefixes, p.buffer, p.ordered, p.specified)
theorem set_rest (p : Psr) (h m : String) : (p.set h m).rest = p.rest := rfl
theorem setIf_rest (p : Psr) (c : Bool) (h m : String) : (p.setIf c h m).rest = p.rest := by cases c <;> rfl
theorem setText_rest (p : Psr) (c : Bool) : (p.setText c).rest = p.rest := by cases c <;> rfl
/-- `install` sets handlers and nothing else. -/
theorem installP_other (o : Opt) (p : Psr) : (installP o p).rest = p.rest := by unfold installP; simp only [set_rest, setIf_rest, setText_rest]
/-- What a new parser is, before its handlers are set -/
def newPsr (o : Opt) (n : Nat) : Psr := { (if o.ns = true then createParserNS n else createParser n) with buffer := true, ordered := true, specified := true }
theorem getParserP_none (o : Opt) (b : Pb) (h : b.psr = none) : getParserP o b = (installP o (newPsr o b.next), { psr := some (installP o (newPsr o b.next)), intern := some (installP o (newPsr o b.next)).id, next := b.next + 1 }) := by
  unfold getParserP; rw [h]; rfl
theorem parserLaw_proven : ParserLaw getParserP := by
  intro o b
  refine ⟨fun q h => by unfold getParserP; rw [h], fun h => ?_⟩
  have H : (installP o (newPsr o b.next)).handlers = handlersOf o := by rw [install_handlers, show (newPsr o b.next).handlers = [] by unfold newPsr; cases o.ns <;> rfl, List.nil_append]
  rw [getParserP_none o b h]
  dsimp only
  have R := installP_other o (newPsr o b.next)
  unfold Psr.rest at R; simp only [Prod.mk.injEq] at R
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := R
  have Q : (newPsr o b.next).id = b.next ∧ (o.ns = true → (newPsr o b.next).sep = some (cs " ") ∧ (newPsr o b.next).prefixes = true) ∧ (o.ns = false → (newPsr o b.next).sep = none ∧ (newPsr o b.next).prefixes = false) := by
    unfold newPsr; cases o.ns
    · exact ⟨rfl, (fun h => by cases h), fun _ => ⟨rfl, rfl⟩⟩
    · exact ⟨rfl, (fun _ => ⟨by rw [show cs " " = [32] by decide]; rfl, rfl⟩), fun h => by cases h⟩
  have a4 := a4.trans (show (newPsr o b.next).buffer = true from rfl)
  have a5 := a5.trans (show (newPsr o b.next).ordered = true from rfl)
  have a6 := a6.trans (show (newPsr o b.next).specified = true from rfl)
  have a1 := a1.trans Q.1
  generalize installP o (newPsr o b.next) = r at *
  refine ⟨by rw [a1], a1, fun e => ?_, fun e => ?_, a4, a5, a6, fun x m => by rw [H]; exact handlers_wants o x m⟩
  · rw [a2, a3]; exact Q.2.1 e
  · rw [a2, a3]; exact Q.2.2 e

/-! ### `_intern` (:112-113) -/
/-- `dict.setdefault(s, s)` of a table from texts to text objects; i is the number of the object s. -/
def intern (s : T) (i : Nat) (t : List (T × Nat)) : Nat × List (T × Nat) := match t.find? fun x => x.1 = s with
  | some x => (x.2, t)
  | none => (i, t ++ [(s, i)])
/-- The first object with a text stands for all of them. -/
def InternLaw (p : T → Nat → List (T × Nat) → Nat × List (T × Nat)) : Prop := ∀ (s : T) (i : Nat) (t : List (T × Nat)),
  (∀ a j b, t = a ++ (s, j) :: b → (∀ x ∈ a, x.1 ≠ s) → p s i t = (j, t)) ∧
  ((∀ x ∈ t, x.1 ≠ s) → p s i t = (i, t ++ [(s, i)]) ∧ ∀ k, p s k (p s i t).2 = (i, (p s i t).2))
theorem internLaw_proven : InternLaw intern := by
  have F : ∀ (s : T) i a j b, (∀ x ∈ a, x.1 ≠ s) → intern s i (a ++ (s, j) :: b) = (j, a ++ (s, j) :: b) := fun s i a j b h => by
    unfold intern
    have : (a ++ (s, j) :: b).find? (fun x => x.1 = s) = some (s, j) := by
      rw [List.find?_append, List.find?_eq_none.2 (fun x hx => by simpa using h x hx)]; simp
    rw [this]
  intro s i t
  refine ⟨fun a j b e h => by rw [e]; exact F s i a j b h, fun h => ?_⟩
  have e : intern s i t = (i, t ++ [(s, i)]) := by
    unfold intern; rw [List.find?_eq_none.2 (fun x hx => by simpa using h x hx)]
  exact ⟨e, fun k => by rw [e]; exact F s k t i [] h⟩

/-! ### The constructors -/
/-- What `ExpatBuilder(options)` (cls false) and `ExpatBuilderNS(options)` (cls true) make: `_options`, `_filter` with the filter in it, whether `_finish_start_element` is `id`, and the state -/
structure Made0 where
  cls : Bool
  opts : Opt
  ctl : Option Flt
  plain : Bool
  st : B
/-- `ExpatBuilder.__init__` (:138-150) with `FilterVisibilityController.__init__` (:461-462). The class says which reset runs, not the option. -/
def initM (cls : Bool) (o : Option Opt) (h : H) : Made0 :=
  let o : Opt := match o with | none => ({} : Opt) | some o => o
  let (c, p) := match o.flt with | some f => (some f, false) | none => (none, true)
  { cls := cls, opts := o, ctl := c, plain := p, st := reset { o with ns := cls } { h := h, doc := 0, cur := none, live := false } }
/-- `makeBuilder` (:959-964) -/
def makeBuilder (o : Opt) (h : H) : Made0 := if o.ns = true then initM true (some o) h else initM false (some o) h
/-- The constructors: the class is the one that was called, whatever `options.namespaces` says; the options are the object given, and for None those of a new `Options()`: namespaces, namespace_declarations, entities, whitespace_in_element_content, cdata_sections and comments on, no filter. A filter goes into a controller; without one there is none, and `_finish_start_element` is `id`. The builder is ready, with one new empty Document. makeBuilder takes the class from the option. -/
def MakeLaw (i : Bool → Option Opt → H → Made0) (mk : Opt → H → Made0) : Prop := ∀ (h : H), Good h →
  (∀ (c : Bool) (x : Option Opt), let m := i c x h
    m.cls = c ∧ (∀ o, x = some o → m.opts = o) ∧ (x = none → m.opts = ⟨true, true, true, true, true, true, none⟩) ∧ m.ctl = m.opts.flt ∧ (m.plain = true ↔ m.opts.flt = none) ∧
    Ready m.st ∧ m.st.doc = h.top ∧ m.st.h.top = h.top + 1 ∧ (∀ y < h.top, m.st.h.nd y = h.nd y) ∧ m.st.finE = false) ∧
  ∀ o : Opt, (mk o h).cls = o.ns ∧ mk o h = i (mk o h).cls (some o) h
theorem makeLaw_proven : MakeLaw initM makeBuilder := by
  intro h g
  refine ⟨fun c x => ?_, fun o => ?_⟩
  · have N := fun o : Opt => newLaw_proven o h g
    cases x with
    | none => exact ⟨rfl, (fun o e => by cases e), fun _ => rfl, rfl, ⟨fun _ => rfl, fun _ => rfl⟩, N { ns := c }⟩
    | some o =>
      obtain ⟨ns, nd, en, wh, cd, co, fl⟩ := o
      cases fl with
      | none => exact ⟨rfl, (fun o e => by cases e; rfl), (fun e => by cases e), rfl, ⟨fun _ => rfl, fun _ => rfl⟩, N ⟨c, nd, en, wh, cd, co, none⟩⟩
      | some f => exact ⟨rfl, (fun o e => by cases e; rfl), (fun e => by cases e), rfl, ⟨(fun e => by cases e), fun e => by cases e⟩, N ⟨c, nd, en, wh, cd, co, some f⟩⟩
  · unfold makeBuilder
    by_cases e : o.ns = true
    · rw [if_pos e]; exact ⟨e.symm, rfl⟩
    · rw [if_neg e]; exact ⟨(Bool.not_eq_true _ ▸ e).symm, rfl⟩

/-! ### `parse` of the module (:898-913) -/
/-- The argument: a str, which is a name, for which `open` raises or gives a file; or anything else, which is taken for a file object. A file is what `read(n)` gives, by its argument. -/
inductive Src | path (name : T) (r : Except E (Nat → List Rd)) | file (l : Nat → List Rd)
/-- What happens outside: the call `open(name, mode)` when it gives a file, and the end of its `with` -/
inductive Eff | opened (name mode : T) | closed
  deriving DecidableEq
/-- The parameter `namespaces=True`: none when it is left out -/
def nsArg (ns : Option Bool) : Bool := match ns with | none => true | some b => b
/-- `with open(file, 'rb') as fp` closes the file, whatever happens. -/
def parseM (ns : Option Bool) (src : Src) (xs : List XEv) (fin : List Ev) (h : H) : Except E Got × H × List Eff :=
  let m := if nsArg ns = true then initM true none h else initM false none h
  let o := { m.opts with ns := m.cls }
  match src with
  | .path _ (.error e) => (.error e, m.st.h, [])
  | .path name (.ok l) => let (r, s) := parseFileR o l xs fin m.st; (r, s.h, [.opened name (cs "rb"), .closed])
  | .file l => let (r, s) := parseFileR o l xs fin m.st; (r, s.h, [])
/-- parse, where `namespaces` that is left out is True: for a file object the parseFile of a new builder with the default options, with or without namespaces, and the file is not closed. For a name the same with the file that `open(name, 'rb')` gives, which is closed after it, also when the parse raises; when `open` raises, that. For a document whose start tag comes in the first buffer it is parseString of the module, which gives the document of the law. -/
def ParseLaw (p : Option Bool → Src → List XEv → List Ev → H → Except E Got × H × List Eff) : Prop := ∀ (a : Option Bool) (b : Bool) (h : H), (a = some b ∨ a = none ∧ b = true) →
  (∀ name e xs fin, ∃ g, p a (.path name (.error e)) xs fin h = (.error e, g, []) ∧ ∀ y < h.top, g.nd y = h.nd y) ∧
  (∀ name l xs fin, let r := parseFileR { ns := b } l xs fin (new { ns := b } h); p a (.file l) xs fin h = (r.1, r.2.h, []) ∧ p a (.path name (.ok l)) xs fin h = (r.1, r.2.h, [.opened name (cs "rb"), .closed])) ∧
  ∀ (D : Dc) (c : List Ev) (r : List (List Ev)) (fin : List Ev) (file : Nat → List Rd), file 16384 = .buf c :: r.map .buf → Good h → Misc D.before → CtOk { ns := b } D.after → ¬Twice D.decls → c ++ (r.flatten ++ fin) = D.evs → RootIn c →
    p a (.file file) D.xevs fin h = ((parseStringM b D.evs D.xevs h).1, (parseStringM b D.evs D.xevs h).2, [])
theorem parseLaw_proven : ParseLaw parseM := by
  intro a b h hab
  have hb : nsArg a = b := by rcases hab with rfl | ⟨rfl, rfl⟩ <;> rfl
  have A : ∀ name l xs fin, parseM a (.file l) xs fin h = ((parseFileR { ns := b } l xs fin (new { ns := b } h)).1, (parseFileR { ns := b } l xs fin (new { ns := b } h)).2.h, []) ∧
      parseM a (.path name (.ok l)) xs fin h = ((parseFileR { ns := b } l xs fin (new { ns := b } h)).1, (parseFileR { ns := b } l xs fin (new { ns := b } h)).2.h, [.opened name (cs "rb"), .closed]) := fun name l xs fin => by
    unfold parseM; rw [hb]; cases b <;> exact ⟨rfl, rfl⟩
  refine ⟨fun name e xs fin => ?_, A, fun D c r fin file hfile g m k nt e hr => ?_⟩
  · unfold parseM; rw [hb]; cases b
    · exact ⟨(new { ns := false } h).h, rfl, fun y hy => old_alloc _ _ hy⟩
    · exact ⟨(new { ns := true } h).h, rfl, fun y hy => old_alloc _ _ hy⟩
  · rw [(A [] _ _ _).1]; unfold parseFileR; rw [show 16 * 1024 = 16384 from rfl, hfile, ((fileLaw_proven { ns := b } D (new { ns := b } h) rfl (newLaw_proven _ h g).1 m k c r fin e).1 nt).1 hr]
    cases b <;> rfl

/-! ### What is not so -/
/-- A file gives what its text gives, however it is read. Not when the document element starts after the first buffer. -/
def FileSame (p : Opt → List Rd → List XEv → List Ev → B → Except E Got × B) : Prop := ∀ (o : Opt) (D : Dc) (b : List Ev) (r : List (List Ev)), o.flt = none → Misc D.before → CtOk o D.after → ¬Twice D.decls → b ++ (r.flatten ++ []) = D.evs →
  p o (.buf b :: r.map .buf) D.xevs [] (new o h0) = parseString o D.evs D.xevs (new o h0)
/-- `<!DOCTYPE r [<!ENTITY e "v">]><!--..--><r/>` -/
def docL : Dc := { decl := none, before := .nil, dt := some ⟨cs "r", none, none, some [.ent { name := cs "e", pub := none, sys := none, value := some (cs "v") } false], [cs "<!ENTITY e \"v\">"]⟩, after := .com (cs "x") (.el (nm "r") [] [] .nil .nil) }
def docL1 : List Ev := docL.pro ++ [.com (cs "x")]
def docL2 : List Ev := [.start (cs "r") [], .stop (cs "r")]
theorem docL_ok (o : Opt) (h : o.ns = false) : CtOk o docL.after := ⟨fun _ => by decide, (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h), by unfold atsOf; rw [h]; simp, by unfold atsOf; rw [h]; simp, trivial, trivial⟩
theorem docL_once : ¬Twice docL.decls := fun ⟨q, h⟩ => by simp [docL, Dc.decls, modelsFor] at h
theorem docL_split : docL1 ++ ([docL2].flatten ++ []) = docL.evs := rfl
def oN : Opt := { ns := false }
/-- the internal subset of the document that came out -/
def subOf (r : Except E Got × B) : Option (Option T) := match r.1 with | .ok g => (r.2.h.nd g.doc).doctype.map fun d => (r.2.h.nd d).sub | .error _ => none
theorem fileSame_refuted : ¬FileSame parseFile := fun L => by
  have := congrArg subOf (L oN docL docL1 [docL2] rfl trivial (docL_ok _ rfl) docL_once docL_split)
  revert this; decide +kernel

/-! ### Wrong functions -/
theorem file_two {p} (L : FileLaw p) (b : List Ev) (r : List (List Ev)) (e : b ++ (r.flatten ++ []) = docL.evs) : (RootIn b → subOf (p oN (.buf b :: r.map .buf) docL.xevs [] (new oN h0)) = some (some (cs "<!ENTITY e \"v\">"))) ∧
    (¬RootIn b → subOf (p oN (.buf b :: r.map .buf) docL.xevs [] (new oN h0)) = some none) := by
  obtain ⟨h1, h2⟩ := (L oN docL (new oN h0) rfl (newLaw_proven _ _ good_h0).1 trivial (docL_ok _ rfl) b r [] e).1 docL_once
  exact ⟨fun h => by rw [h1 h]; decide +kernel, fun h => by rw [h2 h]; decide +kernel⟩
theorem noRoot1 : ¬RootIn docL1 := fun ⟨n, a, h⟩ => by simp [docL1, docL, Dc.pro, Dtd.evs, Dl.ev, events] at h
/-- the extractor is asked at the end, with all of the text -/
theorem file_wrong1 : ¬FileLaw fun o l xs fin s => match andThen (feed o xs fin false l (getParser o s)) (setupSubset xs) with | (.ok (), s) => finish o s | (.error e, s) => if e = escape then finish o s else (.error e, s) := fun L => by
  have := (file_two L docL1 [docL2] docL_split).2 noRoot1
  revert this; decide +kernel
/-- it is never asked -/
theorem file_wrong2 : ¬FileLaw fun o l _ fin s => match feed o [] fin false l (getParser o s) with | (.ok (), s) => finish o s | (.error e, s) => if e = escape then finish o s else (.error e, s) := fun L => by
  have := (file_two L docL.evs [] (by simp)).1 ⟨cs "r", [], by simp [docL, Dc.evs, Dtd.evs, Dl.ev, events, nm, Nm.raw]⟩
  revert this; decide +kernel
/-- only the first buffer is read -/
theorem file_wrong3 : ¬FileLaw fun o l xs fin s => parseFile o (l.take 1) xs fin s := fun L => by
  have h := ((L oN docL (new oN h0) rfl (newLaw_proven _ _ good_h0).1 trivial (docL_ok _ rfl) docL1 [docL2] [] docL_split).1 docL_once).2 noRoot1
  have := congrArg (fun r => r.2.h.top) h
  revert this; decide +kernel
/-- an exception of `read` is the end of the file -/
theorem file_wrong4 : ¬FileLaw fun o l xs fin s => parseFile o (l.takeWhile fun | .exc _ => false | _ => true) xs fin s := fun L => by
  obtain ⟨t, h, _⟩ := (L oN docL (new oN h0) rfl (newLaw_proven _ _ good_h0).1 trivial (docL_ok _ rfl) docL1 [docL2] [] docL_split).2.2 docL_once (err "OSError" "x") [] (by decide)
  have := congrArg (fun r : Except E Got × B => match r.1 with | .ok _ => true | .error _ => false) h
  dsimp only at this; revert this; decide +kernel
theorem wants_com {o : Opt} {h m : String} (w : Wants o h m) (e : h = "CommentHandler") : o.comments = true := by cases w <;> first | assumption | exact absurd e (by decide)
theorem wants_text {o : Opt} {h m : String} (w : Wants o h m) (e : h = "CharacterDataHandler") (e2 : m = "character_data_handler") : o.cdata = false := by cases w <;> first | assumption | exact absurd e (by decide) | exact absurd e2 (by decide)
/-- a parser each time -/
theorem parser_wrong1 : ¬ParserLaw fun o b => getParserP o { b with psr := none } := fun L => by
  have := (L {} { psr := some { id := 0 }, intern := some 0, next := 1 }).1 _ rfl; revert this; decide
/-- no separator with namespaces -/
theorem parser_wrong2 : ¬ParserLaw fun o b => match b.psr with | some p => (p, b) | none => let r := (getParserP o b).1; let r := { r with sep := none }; (r, { psr := some r, intern := some b.next, next := b.next + 1 }) := fun L => by
  have := ((L {} {}).2 rfl).2.2.1 rfl; revert this; decide
/-- comments are always asked for -/
theorem parser_wrong3 : ¬ParserLaw fun o b => getParserP { o with comments := true } b := fun L => by
  have := (((L { comments := false } {}).2 rfl).2.2.2.2.2.2.2 "CommentHandler" "comment_handler").1 (by decide)
  have := wants_com this rfl; revert this; decide
/-- the handler for text without CDATA stays with cdata_sections -/
theorem parser_wrong4 : ¬ParserLaw fun o b => match b.psr with | some p => (p, b) | none => let r := ((getParserP o b).1.set "CharacterDataHandler" "character_data_handler"); (r, { psr := some r, intern := some b.next, next := b.next + 1 }) := fun L => by
  have := (((L {} {}).2 rfl).2.2.2.2.2.2.2 "CharacterDataHandler" "character_data_handler").1 (by decide)
  have := wants_text this rfl rfl; revert this; decide
/-- the table of texts is that of the first parser -/
theorem parser_wrong5 : ¬ParserLaw fun o b => match getParserP o b with | (r, c) => (r, { c with intern := b.intern }) := fun L => by
  have := ((L {} {}).2 rfl).1; revert this; decide
/-- the text itself comes back -/
theorem intern_wrong1 : ¬InternLaw fun s i t => (i, (intern s i t).2) := fun L => by have := (L [] 1 [([], 0)]).1 [] 0 [] rfl (fun _ h => by cases h); revert this; decide
/-- nothing is kept -/
theorem intern_wrong2 : ¬InternLaw fun s i t => ((intern s i t).1, t) := fun L => by have := ((L [] 1 []).2 (fun _ h => by cases h)).1; revert this; decide
/-- the last one counts -/
theorem intern_wrong3 : ¬InternLaw fun s i t => (i, (s, i) :: t) := fun L => by have := (L [] 1 [([], 0)]).1 [] 0 [] rfl (fun _ h => by cases h); revert this; decide
/-- the class follows the option -/
theorem make_wrong1 : ¬MakeLaw (fun _ o h => initM ((o.getD {}).ns) o h) makeBuilder := fun L => by have := ((L h0 good_h0).1 false none).1; revert this; decide
/-- the options given are not used -/
theorem make_wrong2 : ¬MakeLaw (fun c _ h => initM c none h) (fun o h => { initM o.ns none h with cls := o.ns }) := fun L => by
  have := congrArg Opt.comments (((L h0 good_h0).1 true (some { comments := false })).2.1 _ rfl); revert this; decide
/-- always with namespaces -/
theorem make_wrong3 : ¬MakeLaw initM (fun o h => initM true (some o) h) := fun L => by have := ((L h0 good_h0).2 { ns := false }).1; revert this; decide
/-- the filter is lost -/
theorem make_wrong4 : ¬MakeLaw (fun c o h => { initM c o h with ctl := none }) (fun o h => { makeBuilder o h with ctl := none }) := fun L => by
  have := congrArg Option.isSome ((L h0 good_h0).1 true (some { flt := some ⟨0, fun _ _ => .ret 1, fun _ _ => .ret 1⟩ })).2.2.2.1; revert this; decide
/-- the file is not closed when the parse raises -/
theorem parse_wrong1 : ¬ParseLaw fun b s xs fin h => match parseM b s xs fin h with | (.error e, g, _) => (.error e, g, []) | r => r := fun L => by
  have := congrArg (fun r => r.2.2) (((L (some true) true h0 (.inl rfl)).2.1 [] (fun _ => [.exc (err "OSError" "x")]) [] []).2); revert this; decide +kernel
/-- a file object is closed too -/
theorem parse_wrong2 : ¬ParseLaw fun b s xs fin h => match parseM b s xs fin h with | (r, g, _) => (r, g, [.opened [] (cs "rb"), .closed]) := fun L => by
  have := congrArg (fun r => r.2.2) (((L (some true) true h0 (.inl rfl)).2.1 [] (fun _ => []) [] []).1); revert this; decide +kernel
/-- always with namespaces -/
theorem parse_wrong3 : ¬ParseLaw fun _ s xs fin h => parseM (some true) s xs fin h := fun L => by
  have := congrArg (fun r => r.2.1.top) (((L (some false) false h0 (.inl rfl)).2.1 [] (fun _ => [.buf [.nsDecl none (some (cs "u")), .start (cs "u a") [], .stop (cs "u a")]]) [] []).1); revert this; decide +kernel
/-- without namespaces when the argument is left out -/
theorem parse_wrong4 : ¬ParseLaw fun a s xs fin h => parseM (some (a.getD false)) s xs fin h := fun L => by
  have := congrArg (fun r => r.2.1.top) (((L none true h0 (.inr ⟨rfl, rfl⟩)).2.1 [] (fun _ => [.buf [.nsDecl none (some (cs "u")), .start (cs "u a") [], .stop (cs "u a")]]) [] []).1); revert this; decide +kernel
/-- the file is opened as text -/
theorem parse_wrong5 : ¬ParseLaw fun a s xs fin h => match parseM a s xs fin h with | (r, g, l) => (r, g, l.map fun | .opened n _ => .opened n (cs "r") | x => x) := fun L => by
  have := congrArg (fun r => r.2.2) (((L none true h0 (.inr ⟨rfl, rfl⟩)).2.1 (cs "a.xml") (fun _ => []) [] []).2); revert this; decide +kernel
/-- another name is opened -/
theorem parse_wrong6 : ¬ParseLaw fun a s xs fin h => match parseM a s xs fin h with | (r, g, l) => (r, g, l.map fun | .opened _ m => .opened [] m | x => x) := fun L => by
  have := congrArg (fun r => r.2.2) (((L none true h0 (.inr ⟨rfl, rfl⟩)).2.1 (cs "a.xml") (fun _ => []) [] []).2); revert this; decide +kernel
/-- each read asks for 1024 -/
theorem fileRead_wrong1 : ¬FileReadLaw fun o file xs fin s => parseFile o (file 1024) xs fin s := fun L => by
  obtain ⟨t, h⟩ := (L (fun _ => [.exc (err "OSError" "x")]) oN ⟨none, .nil, none, .el (nm "r") [] [] .nil .nil⟩ (new oN h0) rfl (newLaw_proven _ _ good_h0).1 trivial ⟨fun _ => by decide, (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h), by decide +kernel, by decide +kernel, trivial, trivial⟩ docL2 [] [] rfl).1 (fun ⟨q, h⟩ => by simp [Dc.decls, modelsFor] at h) |>.1 ⟨cs "r", [], by simp [docL2]⟩ |> fun h => (⟨(), h⟩ : ∃ _ : Unit, _)
  have := congrArg (fun r : Except E Got × B => match r.1 with | .ok _ => true | .error _ => false) h
  dsimp only at this; revert this; decide +kernel

/-- `<r><!--x-->` in the first buffer, for a filter that answers FILTER_INTERRUPT or raises -/
def stopF (_ : Act) : Nat → List Rd := fun _ => [.buf [.start (cs "r") [], .com (cs "x")], .buf [.stop (cs "r")]]
def stopS (a : Act) : B := (run (stopO a) [.start (cs "r") [], .com (cs "x")] (getParser (stopO a) (new (stopO a) h0))).2
theorem stopEnds (a : Act) (x : E) (h : (run (stopO a) [.start (cs "r") [], .com (cs "x")] (getParser (stopO a) (new (stopO a) h0))).1 = .error x) :
    Ends (stopO a) [.start] [] true (stopF a 16384) (getParser (stopO a) (new (stopO a) h0)) x (stopS a) := .call _ _ _ (Prod.ext h rfl)
def parseFileEnd (o : Opt) (r : S) : Except E Got × B := match r with | (.ok (), s) => finish o s | (.error e, s) => if e = escape then finish o s else (.error e, s)
abbrev PF := Opt → (Nat → List Rd) → List XEv → List Ev → B → Except E Got × B
/-- the body with another end -/
def fileW (g : Opt → S → Except E Got × B) : PF := fun o file xs fin s => g o (feed o xs fin true (file 16384) (getParser o s))
/-- there is no `except ParseEscape` -/
theorem fileStop_wrong1 : ¬FileStopLaw (fileW fun o r => match r with | (.ok (), s) => finish o s | (.error e, s) => (.error e, s)) := fun L => by
  obtain ⟨u, e, _⟩ := (L _ _ _ _ _ _ _ (stopEnds (.ret 4) escape (by decide +kernel))).1 rfl
  have := congrArg (fun r : Except E Got × B => match r.1 with | .ok _ => true | .error _ => false) e
  revert this; dsimp only; decide +kernel
/-- there is a reset before any other exception goes on -/
theorem fileStop_wrong2 : ¬FileStopLaw (fileW fun o r => match r with | (.ok (), s) => finish o s | (.error e, s) => if e = escape then finish o s else (.error e, (finish o s).2)) := fun L => by
  have e := ((L _ _ _ _ _ _ _ (stopEnds (.exc (err "KeyError" "boom")) (err "KeyError" "boom") (by decide +kernel))).2 (by decide)).1
  have := congrArg (fun r : Except E Got × B => r.2.live) e
  revert this; dsimp only; decide +kernel
/-- any exception ends in a document -/
theorem fileStop_wrong3 : ¬FileStopLaw (fileW fun o r => finish o r.2) := fun L => by
  have e := ((L _ _ _ _ _ _ _ (stopEnds (.exc (err "KeyError" "boom")) (err "KeyError" "boom") (by decide +kernel))).2 (by decide)).1
  have := congrArg (fun r : Except E Got × B => match r.1 with | .ok _ => true | .error _ => false) e
  revert this; dsimp only; decide +kernel
/-- the new document is given back, after the reset -/
theorem fileStop_wrong4 : ¬FileStopLaw (fileW fun o r => match parseFileEnd o r with | (.ok g, t) => (.ok { g with doc := t.doc }, t) | r => r) := fun L => by
  obtain ⟨u, e, _⟩ := (L _ _ _ _ _ _ _ (stopEnds (.ret 4) escape (by decide +kernel))).1 rfl
  have := congrArg (fun r : Except E Got × B => match r.1 with | .ok r => r.doc | .error _ => 0) e
  revert this; dsimp only; decide +kernel
/-- each read asks for 1024 -/
theorem fileStop_wrong5 : ¬FileStopLaw fun o file xs fin s => parseFile o (file 1024) xs fin s := fun L => by
  have e := ((L {} (fun n => if n = 16384 then [.exc (err "OSError" "x")] else []) [] [] (new {} h0) _ (err "OSError" "x") (.read _ _ _ _)).2 (by decide)).1
  have := congrArg (fun r : Except E Got × B => match r.1 with | .ok _ => true | .error _ => false) e
  revert this; dsimp only; decide +kernel
/-- the read that raises takes the parser away -/
theorem fileStop_wrong6 : ¬FileStopLaw fun o file xs fin s => match parseFileR o file xs fin s with | (.error e, t) => (.error e, if e.cls = "OSError" then { t with live := false } else t) | r => r := fun L => by
  have e := ((L {} (fun n => if n = 16384 then [.exc (err "OSError" "x")] else []) [] [] (new {} h0) _ (err "OSError" "x") (.read _ _ _ _)).2 (by decide)).1
  have := congrArg (fun r : Except E Got × B => r.2.live) e
  revert this; dsimp only; decide +kernel

/-! ### Together -/
def FileHere : Prop := FileSame parseFile
theorem fileHere_refuted : ¬FileHere := fileSame_refuted
def ParseHere : Prop := FileReadLaw parseFileR ∧ FileStopLaw parseFileR ∧ ParseLaw parseM
theorem parseHere : ParseHere := ⟨fileReadLaw_proven, fileStopLaw_proven, parseLaw_proven⟩
def MakeHere : Prop := MakeLaw initM makeBuilder
theorem makeHere : MakeHere := makeLaw_proven
def ParserHere : Prop := ParserLaw getParserP
theorem parserHere : ParserHere := parserLaw_proven
def InternHere : Prop := InternLaw intern
theorem internHere : InternHere := internLaw_proven
end PyLean.TextLibs.Dom.Xb

import PyLean.TextLibs.Dom.WriteLaw
import PyLean.TextLibs.EmailBase
import PyLean.UnicodeObj.CodecsPyModel

/-! `xml.dom.xmlbuilder` (Lib/xml/dom/xmlbuilder.py): the attributes, the features of a DOMBuilder, and the bodies that only raise. An object is what an attribute lookup on it finds. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Dom.Bld

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Dom PyLean.UnicodeObj


/-- A value: None, a bool, an int, a text, or any other object by its identity and its truth value -/
inductive V | none | bool (b : Bool) | int (n : Int) | str (t : T) | obj (n : Nat) (t : Bool)
  deriving DecidableEq, Repr, Inhabited
/-- What `getattr(o, name)` finds: an attribute of the object or of its class; none if there is no such attribute -/
abbrev Ob := T → Option V
def Ob.set (o : Ob) (n : T) (v : V) : Ob := fun m => if m = n then some v else o m
/-- `%.100s` of a name of a class -/
def cut100 (c : T) : T := (CodecsPy.cutUtf8 100 (c.map Char.ofNat)).map Char.toNat
def noAttr (cls n : T) : E := ⟨"AttributeError", [.s (cs "'" ++ cut100 cls ++ cs "' object has no attribute '" ++ n ++ cs "'")]⟩

/-! ### Getters and setters -/
def getA (cls : T) (n : T) (o : Ob) : Except E V × Ob := (match o n with | some v => .ok v | none => .error (noAttr cls n), o)
def setA (n : T) (v : V) (o : Ob) : Except E V × Ob := (.ok .none, o.set n v)
def BLD : T := cs "DOMBuilder"
def SRC : T := cs "xml.dom.xmlbuilder.DOMInputSource"
def FLT : T := cs "DOMBuilderFilter"
abbrev Get := Ob → Except E V × Ob
abbrev Put := V → Ob → Except E V × Ob
def B_get_entityResolver : Get := getA BLD (cs "entityResolver")
def B_get_errorHandler : Get := getA BLD (cs "errorHandler")
def B_get_filter : Get := getA BLD (cs "filter")
def S_get_byteStream : Get := getA SRC (cs "byteStream")
def S_get_characterStream : Get := getA SRC (cs "characterStream")
def S_get_stringData : Get := getA SRC (cs "stringData")
def S_get_encoding : Get := getA SRC (cs "encoding")
def S_get_publicId : Get := getA SRC (cs "publicId")
def S_get_systemId : Get := getA SRC (cs "systemId")
def S_get_baseURI : Get := getA SRC (cs "baseURI")
def F_get_whatToShow : Get := getA FLT (cs "whatToShow")
/-- `acceptNode(element)` and `startContainer(element)`: `return self.FILTER_ACCEPT` -/
def F_acceptNode (_element : V) : Get := getA FLT (cs "FILTER_ACCEPT")
def F_startContainer (_element : V) : Get := getA FLT (cs "FILTER_ACCEPT")
def B_set_entityResolver : Put := setA (cs "entityResolver")
def B_set_errorHandler : Put := setA (cs "errorHandler")
def B_set_filter : Put := setA (cs "filter")
def S_set_byteStream : Put := setA (cs "byteStream")
def S_set_characterStream : Put := setA (cs "characterStream")
def S_set_stringData : Put := setA (cs "stringData")
def S_set_encoding : Put := setA (cs "encoding")
def S_set_publicId : Put := setA (cs "publicId")
def S_set_systemId : Put := setA (cs "systemId")
def S_set_baseURI : Put := setA (cs "baseURI")
/-- The value of the attribute n, whatever it is, or the AttributeError of a cls without one; the object stays as it is. -/
def Gives (f : Get) (cls n : String) : Prop := ∀ o : Ob, (∀ v, o (cs n) = some v → f o = (.ok v, o)) ∧
  (o (cs n) = none → f o = (.error ⟨"AttributeError", [.s (cs "'" ++ cs cls ++ cs "' object has no attribute '" ++ cs n ++ cs "'")]⟩, o))
/-- None comes back, the attribute n is v, and every other one is as before. -/
def Puts (f : Put) (n : String) : Prop := ∀ (o : Ob) (v : V), (f v o).1 = .ok .none ∧ (f v o).2 (cs n) = some v ∧ ∀ m ≠ cs n, (f v o).2 m = o m
/-- The getters and setters, in the order of the source -/
structure Access where
  bg : Get × Get × Get
  bs : Put × Put × Put
  sg : Get × Get × Get × Get × Get × Get × Get
  ss : Put × Put × Put × Put × Put × Put × Put
  what : Get
  accept : V → Get
  start : V → Get
def AccessLaw (a : Access) : Prop :=
  (Gives a.bg.1 "DOMBuilder" "entityResolver" ∧ Gives a.bg.2.1 "DOMBuilder" "errorHandler" ∧ Gives a.bg.2.2 "DOMBuilder" "filter") ∧
  (Puts a.bs.1 "entityResolver" ∧ Puts a.bs.2.1 "errorHandler" ∧ Puts a.bs.2.2 "filter") ∧
  (Gives a.sg.1 "xml.dom.xmlbuilder.DOMInputSource" "byteStream" ∧ Gives a.sg.2.1 "xml.dom.xmlbuilder.DOMInputSource" "characterStream" ∧ Gives a.sg.2.2.1 "xml.dom.xmlbuilder.DOMInputSource" "stringData" ∧
    Gives a.sg.2.2.2.1 "xml.dom.xmlbuilder.DOMInputSource" "encoding" ∧ Gives a.sg.2.2.2.2.1 "xml.dom.xmlbuilder.DOMInputSource" "publicId" ∧ Gives a.sg.2.2.2.2.2.1 "xml.dom.xmlbuilder.DOMInputSource" "systemId" ∧
    Gives a.sg.2.2.2.2.2.2 "xml.dom.xmlbuilder.DOMInputSource" "baseURI") ∧
  (Puts a.ss.1 "byteStream" ∧ Puts a.ss.2.1 "characterStream" ∧ Puts a.ss.2.2.1 "stringData" ∧ Puts a.ss.2.2.2.1 "encoding" ∧ Puts a.ss.2.2.2.2.1 "publicId" ∧ Puts a.ss.2.2.2.2.2.1 "systemId" ∧ Puts a.ss.2.2.2.2.2.2 "baseURI") ∧
  Gives a.what "DOMBuilderFilter" "whatToShow" ∧ (∀ x, Gives (a.accept x) "DOMBuilderFilter" "FILTER_ACCEPT") ∧ ∀ x, Gives (a.start x) "DOMBuilderFilter" "FILTER_ACCEPT"
def access : Access where
  bg := (B_get_entityResolver, B_get_errorHandler, B_get_filter)
  bs := (B_set_entityResolver, B_set_errorHandler, B_set_filter)
  sg := (S_get_byteStream, S_get_characterStream, S_get_stringData, S_get_encoding, S_get_publicId, S_get_systemId, S_get_baseURI)
  ss := (S_set_byteStream, S_set_characterStream, S_set_stringData, S_set_encoding, S_set_publicId, S_set_systemId, S_set_baseURI)
  what := F_get_whatToShow
  accept := F_acceptNode
  start := F_startContainer
theorem gives {cls n : String} (h : cut100 (cs cls) = cs cls) : Gives (getA (cs cls) (cs n)) cls n := fun o =>
  ⟨fun v e => by unfold getA; rw [e], fun e => by unfold getA noAttr; rw [e, h]⟩
theorem puts (n : String) : Puts (setA (cs n)) n := fun o v => ⟨rfl, if_pos rfl, fun m h => if_neg h⟩
theorem accessLaw_proven : AccessLaw access := by
  have b : cut100 (cs "DOMBuilder") = cs "DOMBuilder" := by decide +kernel
  have s : cut100 (cs "xml.dom.xmlbuilder.DOMInputSource") = cs "xml.dom.xmlbuilder.DOMInputSource" := by decide +kernel
  have f : cut100 (cs "DOMBuilderFilter") = cs "DOMBuilderFilter" := by decide +kernel
  exact ⟨⟨gives b, gives b, gives b⟩, ⟨puts _, puts _, puts _⟩, ⟨gives s, gives s, gives s, gives s, gives s, gives s, gives s⟩, ⟨puts _, puts _, puts _, puts _, puts _, puts _, puts _⟩, gives f, fun _ => gives f, fun _ => gives f⟩
/-- the getter of the errorHandler gives the filter -/
theorem access_wrong1 : ¬ AccessLaw { access with bg := (B_get_entityResolver, B_get_filter, B_get_filter) } := fun H => by
  have := congrArg (·.1.toOption) ((H.1.2.1 fun n => if n = cs "errorHandler" then some (.int 1) else some .none).1 (.int 1) (by decide)); revert this; decide
/-- the setter of publicId sets the systemId -/
theorem access_wrong2 : ¬ AccessLaw { access with ss := (S_set_byteStream, S_set_characterStream, S_set_stringData, S_set_encoding, S_set_systemId, S_set_systemId, S_set_baseURI) } := fun H => by
  have := (H.2.2.2.1.2.2.2.2.1 (fun _ => none) (.int 1)).2.1; revert this; decide
/-- acceptNode gives its argument -/
theorem access_wrong3 : ¬ AccessLaw { access with accept := fun x o => (.ok x, o) } := fun H => by
  have := congrArg (·.1.toOption) ((H.2.2.2.2.2.1 (.int 7) fun _ => some (.int 1)).1 _ rfl); revert this; decide

/-! ### New objects -/
/-- The attributes of `Options()`, all from the class (:22-41) -/
def defaults : List (T × V) := [(cs "namespaces", .int 1), (cs "namespace_declarations", .bool true), (cs "validation", .bool false), (cs "external_parameter_entities", .bool true), (cs "external_general_entities", .bool true),
  (cs "external_dtd_subset", .bool true), (cs "validate_if_schema", .bool false), (cs "validate", .bool false), (cs "datatype_normalization", .bool false), (cs "create_entity_ref_nodes", .bool true), (cs "entities", .bool true),
  (cs "whitespace_in_element_content", .bool true), (cs "cdata_sections", .bool true), (cs "comments", .bool true), (cs "charset_overrides_xml_encoding", .bool true), (cs "infoset", .bool false), (cs "supported_mediatypes_only", .bool false),
  (cs "errorHandler", .none), (cs "filter", .none)]
def look (l : List (T × V)) : Ob := fun n => (l.find? fun p => p.1 = n).map (·.2)
/-- `Options()`; `base` is what an attribute lookup finds on any object of a class without attributes of its own, such as `__class__` -/
def newOptions (base : Ob) : Ob := fun n => match look defaults n with | some v => some v | none => base n
/-- A DOMBuilder: its `_options`, and the three attributes, which are None in the class -/
structure Builder where
  options : Ob
  filter : V := .none
  errorHandler : V := .none
  entityResolver : V := .none
/-- `DOMBuilder.__init__` -/
def builderInit (base : Ob) (b : Builder) : Builder := { b with options := newOptions base }
/-- `DOMInputSource.__init__`: seven assignments of None -/
def sourceInit (o : Ob) : Ob := ((((((o.set (cs "byteStream") .none).set (cs "characterStream") .none).set (cs "stringData") .none).set (cs "encoding") .none).set (cs "publicId") .none).set (cs "systemId") .none).set (cs "baseURI") .none
abbrev Made := Builder ⊕ Ob
/-- `createDOMBuilder(mode, schemaType)`; `is1` and `is2` are the truth of `mode == 1` and of `mode == 2`, or what they raise -/
def createBuilder (base : Ob) (is1 is2 : Except E Bool) (schemaType : V) : Except E Builder := do
  if schemaType ≠ .none then throw (err "NotSupportedErr" "schemaType not yet supported")
  if ← is1 then return builderInit base { options := fun _ => none }
  if ← is2 then throw (err "NotSupportedErr" "asynchronous builders are not supported")
  throw (err "ValueError" "unknown value for mode")
def createSource : Ob := sourceInit fun _ => none
def onOpts : List String := ["namespace_declarations", "external_parameter_entities", "external_general_entities", "external_dtd_subset", "create_entity_ref_nodes", "entities", "whitespace_in_element_content", "cdata_sections", "comments", "charset_overrides_xml_encoding"]
def offOpts : List String := ["validation", "validate_if_schema", "validate", "datatype_normalization", "infoset", "supported_mediatypes_only"]
/-- The options of a new builder: namespaces is 1, ten options are True, six are False, errorHandler and filter are None, and all other names are those that every object has. -/
def Fresh (base o : Ob) : Prop := o (cs "namespaces") = some (.int 1) ∧ (∀ n ∈ onOpts, o (cs n) = some (.bool true)) ∧ (∀ n ∈ offOpts, o (cs n) = some (.bool false)) ∧ o (cs "errorHandler") = some .none ∧ o (cs "filter") = some .none ∧
  ∀ n, n ≠ cs "namespaces" → n ∉ onOpts.map cs → n ∉ offOpts.map cs → n ≠ cs "errorHandler" → n ≠ cs "filter" → o n = base n
def slots : List String := ["byteStream", "characterStream", "stringData", "encoding", "publicId", "systemId", "baseURI"]
structure New where
  binit : Ob → Builder → Builder
  sinit : Ob → Ob
  make : Ob → Except E Bool → Except E Bool → V → Except E Builder
  source : Ob
def news : New := ⟨builderInit, sourceInit, createBuilder, createSource⟩
/-- `DOMBuilder()` has new options and nothing else of its own; `DOMInputSource()` has None in each of its seven slots; `createDOMBuilder` refuses every schemaType but None before it looks at the mode, and makes a new builder for the mode 1 alone; a comparison of the mode that raises comes out. -/
def NewLaw (f : New) : Prop :=
  (∀ s b, Fresh s (f.binit s b).options ∧ (f.binit s b).filter = b.filter ∧ (f.binit s b).errorHandler = b.errorHandler ∧ (f.binit s b).entityResolver = b.entityResolver) ∧
  (∀ o, (∀ n ∈ slots, f.sinit o (cs n) = some .none) ∧ ∀ n, n ∉ slots.map cs → f.sinit o n = o n) ∧
  ((∀ n ∈ slots, f.source (cs n) = some .none) ∧ ∀ n, n ∉ slots.map cs → f.source n = none) ∧
  (∀ o a b s, s ≠ .none → f.make o a b s = .error (err "NotSupportedErr" "schemaType not yet supported")) ∧
  (∀ o b, ∃ x, f.make o (.ok true) b .none = .ok x ∧ Fresh o x.options ∧ x.filter = .none ∧ x.errorHandler = .none ∧ x.entityResolver = .none) ∧
  (∀ o e b, f.make o (.error e) b .none = .error e) ∧ (∀ o e, f.make o (.ok false) (.error e) .none = .error e) ∧
  ∀ o, f.make o (.ok false) (.ok true) .none = .error (err "NotSupportedErr" "asynchronous builders are not supported") ∧ f.make o (.ok false) (.ok false) .none = .error (err "ValueError" "unknown value for mode")
theorem fresh (base : Ob) : Fresh base (newOptions base) := by
  have A : look defaults (cs "namespaces") = some (.int 1) ∧ (∀ n ∈ onOpts, look defaults (cs n) = some (.bool true)) ∧ (∀ n ∈ offOpts, look defaults (cs n) = some (.bool false)) ∧
      look defaults (cs "errorHandler") = some .none ∧ look defaults (cs "filter") = some .none := by decide +kernel
  obtain ⟨a, b, c, d, e⟩ := A
  have up : ∀ {n v}, look defaults n = some v → newOptions base n = some v := fun h => by unfold newOptions; rw [h]
  refine ⟨up a, fun n h => up (b n h), fun n h => up (c n h), up d, up e, fun n h1 h2 h3 h4 h5 => ?_⟩
  have : look defaults n = none := by
    unfold look; rw [Option.map_eq_none_iff, List.find?_eq_none]
    intro p hp e; simp only [decide_eq_true_eq] at e
    have : ∀ p ∈ defaults, p.1 = cs "namespaces" ∨ p.1 ∈ onOpts.map cs ∨ p.1 ∈ offOpts.map cs ∨ p.1 = cs "errorHandler" ∨ p.1 = cs "filter" := by decide +kernel
    rcases this p hp with q | q | q | q | q <;> rw [e] at q <;> contradiction
  unfold newOptions; rw [this]
theorem slots_none (o : Ob) : (∀ n ∈ slots, sourceInit o (cs n) = some .none) ∧ ∀ n, n ∉ slots.map cs → sourceInit o n = o n := by
  constructor
  · intro n hn; simp only [slots, List.mem_cons, List.not_mem_nil, or_false] at hn
    unfold sourceInit Ob.set
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro n hn; simp only [slots, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    unfold sourceInit Ob.set; simp [hn]
theorem newLaw_proven : NewLaw news :=
  ⟨fun s b => ⟨fresh s, rfl, rfl, rfl⟩, slots_none, slots_none _, fun o a b s h => by show createBuilder o a b s = _; unfold createBuilder; rw [if_pos h]; rfl, fun o b => ⟨_, rfl, fresh o, rfl, rfl, rfl⟩, fun _ _ _ => rfl, fun _ _ => rfl, fun _ => ⟨rfl, rfl⟩⟩
/-- a new builder has validation on -/
theorem new_wrong1 : ¬ NewLaw { news with binit := fun s b => { b with options := (newOptions s).set (cs "validation") (.bool true) } } := fun H => by
  have := (H.1 (fun _ => none) ⟨fun _ => none, .none, .none, .none⟩).1.2.2.1 "validation" (by decide); revert this; decide +kernel
/-- the baseURI has no value in a new source -/
theorem new_wrong2 : ¬ NewLaw { news with sinit := fun o n => if n = cs "baseURI" then none else sourceInit o n } := fun H => by
  have := (H.2.1 fun _ => none).1 "baseURI" (by decide); revert this; decide +kernel
/-- the mode is looked at before the schemaType -/
theorem new_wrong3 : ¬ NewLaw { news with make := fun o a b s => match a, b with | .ok false, .ok false => .error (err "ValueError" "unknown value for mode") | a, b => createBuilder o a b s } := fun H => by
  have := congrArg (fun x : Except E Builder => match x with | .error e => some e | .ok _ => none) (H.2.2.2.1 (fun _ => none) (.ok false) (.ok false) (.int 1) (by decide)); revert this; decide

/-! ### Bodies that only raise, `_get_async`, `_set_async` and `parseWithContext` -/
/-- The error with a fixed text, or a value -/
structure Fixed where
  getAsync : V
  setAsync : Except E Bool → Except E V
  abort : Except E V
  load : V → Except E V
  loadXML : V → Except E V
  writer : Except E V
  context : V → V → Except E Bool → Except E V
/-- `if flag: raise NotSupportedErr(...)`; `flag` is given by its truth value, or what `bool(flag)` raises -/
def setAsync (flag : Except E Bool) : Except E V := do if ← flag then throw (err "NotSupportedErr" "asynchronous document loading is not supported") else return .none
/-- `parseWithContext(input, cnode, action)`; `legal`: the truth of `action in (1, 2, 3, 4)`, or what it raises -/
def parseWithContext (_input _cnode : V) (legal : Except E Bool) : Except E V := do
  if !(← legal) then throw (err "ValueError" "not a legal action")
  throw (err "NotImplementedError" "Haven't written this yet...")
def fixed : Fixed where
  getAsync := .bool false
  setAsync := setAsync
  abort := .error (err "NotImplementedError" "haven't figured out what this means yet")
  load := fun _ => .error (err "NotImplementedError" "haven't written this yet")
  loadXML := fun _ => .error (err "NotImplementedError" "haven't written this yet")
  writer := .error (err "NotImplementedError" "the writer interface hasn't been written yet!")
  context := parseWithContext
def FixedLaw (f : Fixed) : Prop := f.getAsync = .bool false ∧ f.setAsync (.ok true) = .error (err "NotSupportedErr" "asynchronous document loading is not supported") ∧ f.setAsync (.ok false) = .ok .none ∧ (∀ e, f.setAsync (.error e) = .error e) ∧
  f.abort = .error (err "NotImplementedError" "haven't figured out what this means yet") ∧ (∀ u, f.load u = .error (err "NotImplementedError" "haven't written this yet")) ∧ (∀ s, f.loadXML s = .error (err "NotImplementedError" "haven't written this yet")) ∧
  f.writer = .error (err "NotImplementedError" "the writer interface hasn't been written yet!") ∧
  ∀ i c, (∀ e, f.context i c (.error e) = .error e) ∧ f.context i c (.ok false) = .error (err "ValueError" "not a legal action") ∧ f.context i c (.ok true) = .error (err "NotImplementedError" "Haven't written this yet...")
theorem fixedLaw_proven : FixedLaw fixed := ⟨rfl, rfl, rfl, fun _ => rfl, rfl, fun _ => rfl, fun _ => rfl, rfl, fun _ _ => ⟨fun _ => rfl, rfl, rfl⟩⟩
def errOf (r : Except E V) : Option E := match r with | .error e => some e | .ok _ => none
/-- `_set_async(True)` passes -/
theorem fixed_wrong1 : ¬ FixedLaw { fixed with setAsync := fun _ => .ok .none } := fun H => absurd (congrArg errOf H.2.1) (by decide)
/-- the action is not looked at -/
theorem fixed_wrong2 : ¬ FixedLaw { fixed with context := fun i c _ => parseWithContext i c (.ok true) } := fun H => absurd (congrArg errOf (H.2.2.2.2.2.2.2.2 .none .none).2.1) (by decide)
/-- load gives None -/
theorem fixed_wrong3 : ¬ FixedLaw { fixed with load := fun _ => .ok .none } := fun H => absurd (congrArg errOf (H.2.2.2.2.2.1 .none)) (by decide)

/-! ### Features -/
/-- The argument `name`: a text, or an object of a class cls without the method `lower` -/
inductive Nm | text (t : T) | other (cls : T)
  deriving DecidableEq, Repr
abbrev lower := TextLibs.Email.lower
/-- `name.lower().replace('-', '_')` -/
def xform : Nm → Except E T
  | .text t => .ok ((lower t).map fun c => if c = 45 then 95 else c)
  | .other c => .error (noAttr c (cs "lower"))
def reprOf : Nm → T | .text t => unicodeRepr t | .other _ => []
/-- `hasattr(self._options, _name_xform(name))` -/
def supportsFeature (o : Ob) (name : Nm) : Except E Bool := do return (o (← xform name)).isSome
/-- `_settings` (:101-160) -/
def settings : List ((T × Bool) × List (T × Int)) :=
  let on (n : String) := ((cs n, true), [(cs n, (1 : Int))])
  let off (n : String) := ((cs n, false), [(cs n, (0 : Int))])
  [off "namespace_declarations", on "namespace_declarations", off "validation", off "external_general_entities", on "external_general_entities", off "external_parameter_entities", on "external_parameter_entities",
    off "validate_if_schema", off "create_entity_ref_nodes", on "create_entity_ref_nodes", ((cs "entities", false), [(cs "create_entity_ref_nodes", 0), (cs "entities", 0)]), on "entities",
    off "whitespace_in_element_content", on "whitespace_in_element_content", off "cdata_sections", on "cdata_sections", off "comments", on "comments", off "charset_overrides_xml_encoding", on "charset_overrides_xml_encoding",
    ((cs "infoset", false), []), ((cs "infoset", true), [(cs "namespace_declarations", 0), (cs "validate_if_schema", 0), (cs "create_entity_ref_nodes", 0), (cs "entities", 0), (cs "cdata_sections", 0),
      (cs "datatype_normalization", 1), (cs "whitespace_in_element_content", 1), (cs "comments", 1), (cs "charset_overrides_xml_encoding", 1)]),
    off "supported_mediatypes_only", off "namespaces", on "namespaces"]
def setting (k : T) (b : Bool) : Option (List (T × Int)) := (settings.find? fun p => p.1 = (k, b)).map (·.2)
/-- `setFeature(name, state)`; `state` is given by its truth value, or what `bool(state)` raises -/
def setFeature (name : Nm) (state : Except E Bool) (o : Ob) : Except E V × Ob :=
  match supportsFeature o name with
  | .error e => (.error e, o)
  | .ok false => (.error ⟨"NotFoundErr", [.s (cs "unknown feature: " ++ reprOf name)]⟩, o)
  | .ok true => match state with
    | .error e => (.error e, o)
    | .ok b => match xform name with
      | .error e => (.error e, o)
      | .ok k => match setting k b with
        | none => (.error ⟨"NotSupportedErr", [.s (cs "unsupported feature: " ++ reprOf name)]⟩, o)
        | some l => (.ok .none, l.foldl (fun o p => o.set p.1 (.int p.2)) o)
/-- `canSetFeature(name, state)` -/
def canSetFeature (name : Nm) (state : Except E Bool) : Except E Bool := do
  let k ← xform name
  let b ← state
  return (setting k b).isSome
def truth : V → Bool | .none => false | .bool b => b | .int n => n ≠ 0 | .str t => t ≠ [] | .obj _ t => t
/-- `options.n` in the branch for "infoset" -/
def opt (o : Ob) (n : String) : Except E V := match o (cs n) with | some v => .ok v | none => .error (noAttr (cs "Options") (cs n))
/-- `a and rest` -/
def andV (a : Except E V) (rest : Except E V) : Except E V := do let v ← a; if truth v then rest else return v
/-- `not (a or b or ...)` -/
def noneOf (o : Ob) : List String → Except E V
  | [] => .ok (.bool true)
  | n :: r => do if truth (← opt o n) then return .bool false else noneOf o r
/-- `getFeature(name)` -/
def getFeature (o : Ob) (name : Nm) : Except E V := do
  let k ← xform name
  match o k with
  | some v => return v
  | none =>
    if name = .text (cs "infoset") then
      andV (opt o "datatype_normalization") (andV (opt o "whitespace_in_element_content") (andV (opt o "comments") (andV (opt o "charset_overrides_xml_encoding")
        (noneOf o ["namespace_declarations", "validate_if_schema", "create_entity_ref_nodes", "entities", "cdata_sections"]))))
    else throw ⟨"NotFoundErr", [.s (cs "feature " ++ reprOf name ++ cs " not known")]⟩

structure Feat where
  xform : Nm → Except E T
  has : Ob → Nm → Except E Bool
  set : Nm → Except E Bool → Ob → Except E V × Ob
  can : Nm → Except E Bool → Except E Bool
  get : Ob → Nm → Except E V
def feat : Feat := ⟨xform, supportsFeature, setFeature, canSetFeature, getFeature⟩
/-- The name of the option for a feature: in lower case, with `_` for `-` -/
def key (t : T) : T := (lower t).map fun c => if c = 45 then 95 else c
/-- The features that can be switched on and off, and those that can only be switched off -/
def both : List String := ["namespace_declarations", "external_general_entities", "external_parameter_entities", "create_entity_ref_nodes", "entities", "whitespace_in_element_content", "cdata_sections", "comments", "charset_overrides_xml_encoding", "infoset", "namespaces"]
def offOnly : List String := ["validation", "validate_if_schema", "supported_mediatypes_only"]
def Settable (k : T) (b : Bool) : Prop := k ∈ both.map cs ∨ (b = false ∧ k ∈ offOnly.map cs)
def infoOff : List String := ["namespace_declarations", "validate_if_schema", "create_entity_ref_nodes", "entities", "cdata_sections"]
def infoOn : List String := ["datatype_normalization", "whitespace_in_element_content", "comments", "charset_overrides_xml_encoding"]
/-- The options after the feature k was set to b: for infoset nine options if b is true and none if not; for others the option k, with create_entity_ref_nodes too if entities is switched off -/
def after (o : Ob) (k : T) (b : Bool) : Ob := fun n =>
  if k = cs "infoset" then (if b = true ∧ n ∈ infoOff.map cs then some (.int 0) else if b = true ∧ n ∈ infoOn.map cs then some (.int 1) else o n)
  else if n = k ∨ (k = cs "entities" ∧ b = false ∧ n = cs "create_entity_ref_nodes") then some (.int (if b then 1 else 0)) else o n
/-- The five functions, for a text t as name whose key is k. The feature is supported if the options have an attribute k. `setFeature`: NotFoundErr without one, and state is not asked; what the truth of state raises; NotSupportedErr if k cannot have this state; else the options are as `after` says. When it raises, no option changes. `getFeature`: the attribute k, or NotFoundErr. For options without an attribute infoset (`Options` has one) and the name "infoset" the value is made of nine others: the first of four that is false, or whether all of five are false. An object without `lower` as name: AttributeError from each. -/
def FeatureLaw (f : Feat) : Prop :=
  (∀ t, f.xform (.text t) = .ok (key t)) ∧
  (∀ o t, f.has o (.text t) = .ok (o (key t)).isSome) ∧
  (∀ o t s, o (key t) = none → f.set (.text t) s o = (.error ⟨"NotFoundErr", [.s (cs "unknown feature: " ++ unicodeRepr t)]⟩, o)) ∧
  (∀ o t e, o (key t) ≠ none → f.set (.text t) (.error e) o = (.error e, o)) ∧
  (∀ o t b, o (key t) ≠ none → ¬ Settable (key t) b → f.set (.text t) (.ok b) o = (.error ⟨"NotSupportedErr", [.s (cs "unsupported feature: " ++ unicodeRepr t)]⟩, o)) ∧
  (∀ o t b, o (key t) ≠ none → Settable (key t) b → f.set (.text t) (.ok b) o = (.ok .none, after o (key t) b)) ∧
  (∀ t b, ∃ r, f.can (.text t) (.ok b) = .ok r ∧ (r = true ↔ Settable (key t) b)) ∧ (∀ t e, f.can (.text t) (.error e) = .error e) ∧
  (∀ o t v, o (key t) = some v → f.get o (.text t) = .ok v) ∧
  (∀ o t, o (key t) = none → t ≠ cs "infoset" → f.get o (.text t) = .error ⟨"NotFoundErr", [.s (cs "feature " ++ unicodeRepr t ++ cs " not known")]⟩) ∧
  (∀ o (a : String → V), o (cs "infoset") = none → (∀ n ∈ infoOn ++ infoOff, o (cs n) = some (a n)) →
    f.get o (.text (cs "infoset")) = .ok (match infoOn.find? fun n => truth (a n) = false with | some n => a n | none => .bool (infoOff.all fun n => !truth (a n)))) ∧
  (∀ c o s, let x : E := ⟨"AttributeError", [.s (cs "'" ++ cut100 c ++ cs "' object has no attribute '" ++ cs "lower" ++ cs "'")]⟩
    f.xform (.other c) = .error x ∧ f.has o (.other c) = .error x ∧ f.set (.other c) s o = (.error x, o) ∧ f.can (.other c) s = .error x ∧ f.get o (.other c) = .error x)

theorem setting_none (k : T) (b : Bool) (h : ¬ Settable k b) : setting k b = none := by
  unfold setting; rw [Option.map_eq_none_iff, List.find?_eq_none]
  intro p hp e; simp only [decide_eq_true_eq] at e
  apply h
  have : ∀ p ∈ settings, Settable p.1.1 p.1.2 := by unfold Settable; decide +kernel
  have := this p hp; rw [e] at this; exact this
/-- What `after` puts at n -/
def put (k : T) (b : Bool) (n : T) : Option Int :=
  if k = cs "infoset" then (if b = true ∧ n ∈ infoOff.map cs then some 0 else if b = true ∧ n ∈ infoOn.map cs then some 1 else none)
  else if n = k ∨ (k = cs "entities" ∧ b = false ∧ n = cs "create_entity_ref_nodes") then some (if b then 1 else 0) else none
theorem after_put (o : Ob) (k : T) (b : Bool) (n : T) : after o k b n = match put k b n with | some i => some (.int i) | none => o n := by
  unfold after put; split
  · split
    · rfl
    · split <;> rfl
  · split <;> rfl
def last (l : List (T × Int)) (n : T) : Option Int := (l.find? fun p => p.1 = n).map (·.2)
theorem fold_last (o : Ob) (n : T) : ∀ l : List (T × Int), (l.map (·.1)).Nodup → (l.foldl (fun o p => o.set p.1 (.int p.2)) o) n = match last l n with | some i => some (.int i) | none => o n := by
  intro l; induction l generalizing o with
  | nil => intro _; rfl
  | cons p r ih =>
    intro nd; simp only [List.map_cons, List.nodup_cons] at nd
    rw [List.foldl_cons, ih _ nd.2]
    unfold last; rw [List.find?_cons]
    by_cases h : p.1 = n
    · have : r.find? (fun p => decide (p.1 = n)) = none := by
        rw [List.find?_eq_none]; intro q hq e; simp only [decide_eq_true_eq] at e
        exact nd.1 (by rw [h, ← e]; exact List.mem_map_of_mem hq)
      simp [h, this, Ob.set]
    · have : ¬ n = p.1 := fun e => h e.symm
      simp only [h, decide_false]
      cases r.find? (fun p => decide (p.1 = n)) <;> simp [Ob.set, this]
def every : List T := (both ++ offOnly ++ infoOff ++ infoOn).map cs
theorem setting_table : ∀ k ∈ every, ∀ b, Settable k b → ∃ l, setting k b = some l := by
  intro k hk b h
  have : ∀ k ∈ every, ∀ b ∈ [true, false], (k ∈ both.map cs ∨ (b = false ∧ k ∈ offOnly.map cs)) → (setting k b).isSome = true := by decide +kernel
  exact Option.isSome_iff_exists.1 (this k hk b (by cases b <;> simp) h)
theorem setting_put : ∀ k ∈ every, ∀ b, Settable k b → ∀ l, setting k b = some l → (l.map (·.1)).Nodup ∧ ∀ n, last l n = put k b n := by
  intro k hk b h l e
  have A : ∀ k ∈ every, ∀ b ∈ [true, false], (k ∈ both.map cs ∨ (b = false ∧ k ∈ offOnly.map cs)) → (((setting k b).getD []).map (·.1)).Nodup ∧ (∀ p ∈ (setting k b).getD [], p.1 ∈ every) ∧ ∀ n ∈ every, last ((setting k b).getD []) n = put k b n := by decide +kernel
  have B := A k hk b (by cases b <;> simp) h
  rw [e] at B; obtain ⟨b1, b2, b3⟩ := B
  refine ⟨b1, fun n => ?_⟩
  by_cases hn : n ∈ every
  · exact b3 n hn
  · have l1 : last l n = none := by
      unfold last; rw [Option.map_eq_none_iff, List.find?_eq_none]
      intro p hp e; simp only [decide_eq_true_eq] at e; exact hn (by rw [← e]; exact b2 p hp)
    have sub : ∀ m, m ∈ infoOff.map cs ∨ m ∈ infoOn.map cs ∨ m = cs "create_entity_ref_nodes" → m ∈ every := by
      have : ∀ m ∈ infoOff.map cs ++ infoOn.map cs ++ [cs "create_entity_ref_nodes"], m ∈ every := by decide +kernel
      intro m hm; exact this m (by simp only [List.mem_append, List.mem_singleton]; rcases hm with h | h | h <;> simp [h])
    rw [l1]; unfold put
    have : ¬ (n = k ∨ (k = cs "entities" ∧ b = false ∧ n = cs "create_entity_ref_nodes")) := by
      rintro (x | x)
      · exact hn (by rw [x]; exact hk)
      · exact hn (sub n (.inr (.inr x.2.2)))
    split
    · rw [if_neg (fun x => hn (sub n (.inl x.2))), if_neg (fun x => hn (sub n (.inr (.inl x.2))))]
    · first | rfl | rw [if_neg this]
theorem settable_every {k : T} {b : Bool} (h : Settable k b) : k ∈ every := by
  unfold every; simp only [List.map_append, List.mem_append]; rcases h with h | h
  · exact .inl (.inl (.inl h))
  · exact .inl (.inl (.inr h.2))
theorem setting_some (o : Ob) (k : T) (b : Bool) (h : Settable k b) : ∃ l, setting k b = some l ∧ l.foldl (fun o p => o.set p.1 (.int p.2)) o = after o k b := by
  have hk := settable_every h
  obtain ⟨l, e⟩ := setting_table k hk b h
  obtain ⟨nd, p⟩ := setting_put k hk b h l e
  refine ⟨l, e, funext fun n => ?_⟩
  rw [fold_last o n l nd, p n, after_put]
theorem featureLaw_proven : FeatureLaw feat := by
  have has : ∀ o t, supportsFeature o (.text t) = .ok (o (key t)).isSome := fun _ _ => rfl
  have st : ∀ o t, o (key t) ≠ none → supportsFeature o (.text t) = .ok true := fun o t h => by
    rw [has]; cases e : o (key t) with | none => exact absurd e h | some _ => rfl
  have sf : feat.set = setFeature := rfl
  have ob : ∀ {α β : Type} (a : α) (f : α → Except E β), ((Except.ok a : Except E α) >>= f) = f a := fun _ _ => rfl
  have xt : ∀ t, xform (.text t) = .ok (key t) := fun _ => rfl
  refine ⟨xt, has, fun o t s h => ?_, fun o t e h => ?_, fun o t b h n => ?_, fun o t b h n => ?_, fun t b => ⟨(setting (key t) b).isSome, rfl, ?_⟩, fun _ _ => rfl, fun o t v h => ?_, fun o t h n => ?_, fun o a h ha => ?_, fun c o s => ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  · rw [sf]; unfold setFeature; rw [has, h]; rfl
  · rw [sf]; unfold setFeature; rw [st o t h]
  · rw [sf]; unfold setFeature; rw [st o t h]; simp only [xt]; rw [setting_none _ _ n]; rfl
  · rw [sf]; unfold setFeature; rw [st o t h]; simp only [xt]
    obtain ⟨l, e, f⟩ := setting_some o (key t) b n
    rw [e]; simp only [f]
  · constructor
    · intro h; apply Classical.byContradiction; intro n; rw [setting_none _ _ n] at h; cases h
    · intro h; obtain ⟨l, e, _⟩ := setting_some (fun _ => none) (key t) b h; rw [e]; rfl
  · show (match o (key t) with | some v => _ | none => _ : Except E V) = _; rw [h]; rfl
  · show (match o (key t) with | some v => _ | none => _ : Except E V) = _; rw [h]
    simp only [Nm.text.injEq, if_neg n]; rfl
  · have k : key (cs "infoset") = cs "infoset" := by decide +kernel
    show (match o (key (cs "infoset")) with | some v => _ | none => _ : Except E V) = _; rw [k, h]
    simp only [if_true]
    have op : ∀ n ∈ infoOn ++ infoOff, opt o n = .ok (a n) := fun n hn => by unfold opt; rw [ha n hn]
    simp only [infoOn, infoOff, List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil] at op
    obtain ⟨a1, a2, a3, a4, b1, b2, b3, b4, b5, _⟩ := op
    simp only [andV, noneOf, ob, a1, a2, a3, a4, b1, b2, b3, b4, b5, infoOn, infoOff, List.find?_cons, List.all_cons, List.all_nil, List.find?_nil]
    cases truth (a "datatype_normalization") <;> try rfl
    cases truth (a "whitespace_in_element_content") <;> try rfl
    cases truth (a "comments") <;> try rfl
    cases truth (a "charset_overrides_xml_encoding") <;> try rfl
    cases truth (a "namespace_declarations") <;> try rfl
    cases truth (a "validate_if_schema") <;> try rfl
    cases truth (a "create_entity_ref_nodes") <;> try rfl
    cases truth (a "entities") <;> try rfl
    cases truth (a "cdata_sections") <;> rfl

/-! ### Wrong functions -/
def o0 : Ob := look defaults
def okV (r : Except E V) : Option V := r.toOption
/-- infoset switches nothing on (only off) -/
theorem feature_wrong1 : ¬ FeatureLaw { feat with set := fun n s o => match setFeature n s o with | (r, o') => (r, if n = .text (cs "infoset") then o'.set (cs "comments") (.int 0) else o') } := fun H => by
  have := congrArg (fun x => x.2 (cs "comments")) (H.2.2.2.2.2.1 o0 (cs "infoset") true (by decide +kernel) (.inl (by decide +kernel))); revert this; decide +kernel
/-- a feature that cannot be switched on is passed over -/
theorem feature_wrong2 : ¬ FeatureLaw { feat with set := fun n s o => match setFeature n s o with | (.error e, o) => (if e.cls = "NotSupportedErr" then .ok .none else .error e, o) | r => r } := fun H => by
  have := congrArg (fun x => errOf x.1) (H.2.2.2.2.1 o0 (cs "validation") true (by decide +kernel) (by unfold Settable; decide +kernel)); revert this; decide +kernel
/-- the name is taken as it is: a '-' is no '_' -/
theorem feature_wrong3 : ¬ FeatureLaw { feat with xform := fun n => match n with | .text t => .ok (lower t) | n => xform n } := fun H => by
  have := congrArg Except.toOption (H.1 (cs "a-b")); revert this; decide +kernel
/-- every feature can have both states -/
theorem feature_wrong4 : ¬ FeatureLaw { feat with can := fun n s => do let k ← xform n; let _ ← s; return (setting k false).isSome } := fun H => by
  obtain ⟨r, e, h⟩ := H.2.2.2.2.2.2.1 (cs "validation") true
  have r1 : r = true := by have := congrArg Except.toOption e; revert this; cases r <;> decide +kernel
  have := h.1 r1; revert this; unfold Settable; decide +kernel
/-- entities switched off leaves create_entity_ref_nodes on -/
theorem feature_wrong5 : ¬ FeatureLaw { feat with set := fun n s o => match setFeature n s o with | (r, o') => (r, if n = .text (cs "entities") then (o.set (cs "entities") ((o' (cs "entities")).getD .none)) else o') } := fun H => by
  have := congrArg (fun x => x.2 (cs "create_entity_ref_nodes")) (H.2.2.2.2.2.1 o0 (cs "entities") false (by decide +kernel) (.inl (by decide +kernel))); revert this; decide +kernel
/-- an unknown feature is False -/
theorem feature_wrong6 : ¬ FeatureLaw { feat with get := fun o n => match getFeature o n with | .error e => if e.cls = "NotFoundErr" then .ok (.bool false) else .error e | r => r } := fun H => by
  have := congrArg errOf (H.2.2.2.2.2.2.2.2.2.1 o0 (cs "x") (by decide +kernel) (by decide)); revert this; decide +kernel

/-- What a feature was set to is what `getFeature` gives: for a new builder, after `setFeature(name, True)`, `getFeature(name)` is true. -/
def SetThenGet : Prop := ∀ t, (setFeature (.text t) (.ok true) o0).1 = .ok .none → ∃ v, getFeature (setFeature (.text t) (.ok true) o0).2 (.text t) = .ok v ∧ truth v = true
/-- Refuted by infoset: `Options.infoset` stays False, and the lines that look at the nine other options do not run. -/
theorem setThenGet_refuted : ¬ SetThenGet := fun H => by
  obtain ⟨v, e, h⟩ := H (cs "infoset") (by
    have : errOf (setFeature (.text (cs "infoset")) (.ok true) o0).1 = none := by decide +kernel
    have q := featureLaw_proven.2.2.2.2.2.1 o0 (cs "infoset") true (by decide +kernel) (.inl (by decide +kernel))
    exact congrArg Prod.fst q)
  have q : okV (getFeature (setFeature (.text (cs "infoset")) (.ok true) o0).2 (.text (cs "infoset"))) = some (.bool false) := by decide +kernel
  rw [e] at q; have : v = .bool false := Option.some.inj q
  subst this; cases h
end PyLean.TextLibs.Dom.Bld

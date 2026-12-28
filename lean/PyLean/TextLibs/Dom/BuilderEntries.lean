import PyLean.Registry
import PyLean.TextLibs.Dom.BuilderRun

/-! Entries of xml.dom.xmlbuilder; the difftest is textlibs_dom_builder.py. -/

set_option maxRecDepth 100000
namespace PyLean.TextLibs

namespace Dom.Bld
def AccessLawHere : Prop := AccessLaw access
def NewLawHere : Prop := NewLaw news
def FixedLawHere : Prop := FixedLaw fixed
def FeatureLawHere : Prop := FeatureLaw feat
def ParseLawHere : Prop := ParseLaw bodies
def OpenLawHere : Prop := OpenLaw bodies
def SaveLawHere : Prop := SaveLaw saveXML
theorem accessLawHere : AccessLawHere := accessLaw_proven
theorem newLawHere : NewLawHere := newLaw_proven
theorem fixedLawHere : FixedLawHere := fixedLaw_proven
theorem featureLawHere : FeatureLawHere := featureLaw_proven
theorem parseLawHere : ParseLawHere := parseLaw_proven
theorem openLawHere : OpenLawHere := openLaw_proven
theorem saveLawHere : SaveLawHere := saveLaw_proven
end Dom.Bld

open PyLean PyLean.Registry

def domBuilderEntries : List Entry := [
  { id := "dom-builder-access", pyFile := "Lib/xml/dom/xmlbuilder.py"
    pyFns := ["DOMBuilder._get_entityResolver", "DOMBuilder._set_entityResolver", "DOMBuilder._get_errorHandler", "DOMBuilder._set_errorHandler", "DOMBuilder._get_filter", "DOMBuilder._set_filter",
      "DOMInputSource._get_byteStream", "DOMInputSource._set_byteStream", "DOMInputSource._get_characterStream", "DOMInputSource._set_characterStream", "DOMInputSource._get_stringData", "DOMInputSource._set_stringData",
      "DOMInputSource._get_encoding", "DOMInputSource._set_encoding", "DOMInputSource._get_publicId", "DOMInputSource._set_publicId", "DOMInputSource._get_systemId", "DOMInputSource._set_systemId",
      "DOMInputSource._get_baseURI", "DOMInputSource._set_baseURI", "DOMBuilderFilter._get_whatToShow", "DOMBuilderFilter.acceptNode", "DOMBuilderFilter.startContainer"]
    statement := "Each getter gives the value of the attribute in its name, whatever it is, and changes nothing; for an object without one the AttributeError \"'<class>' object has no attribute '<name>'\". Each setter gives None, makes that attribute the value given, and changes no other. acceptNode and startContainer do not look at their argument and give FILTER_ACCEPT of the object."
    source := "Lib/xml/dom/xmlbuilder.py:60-73, 271-304, 324-331", status := .proven
    prop := ``Dom.Bld.AccessLawHere, thm := some ``Dom.Bld.accessLawHere
    notes := "Each body reads or writes one attribute. An object is what an attribute lookup finds on it, or in its class (the three of a DOMBuilder are None there, the filter constants numbers); the slots of a DOMInputSource can be deleted. Subclasses with descriptors or another name are out. Wrong functions refuted: access_wrong1-3 (the getter of another attribute, the setter of another attribute, acceptNode giving its argument)." },
  { id := "dom-builder-new", pyFile := "Lib/xml/dom/xmlbuilder.py", pyFns := ["DOMBuilder.__init__", "DOMInputSource.__init__", "DOMImplementationLS.createDOMBuilder", "DOMImplementationLS.createDOMInputSource"]
    statement := "DOMBuilder() gets new options: namespaces 1, ten options True, six False, errorHandler and filter None, and every other name as for any object; its own filter, errorHandler and entityResolver are not touched. DOMInputSource() sets its seven slots to None and nothing else, and createDOMInputSource() gives such an object. createDOMBuilder(mode, schemaType) raises NotSupportedErr for each schemaType but None before it compares the mode; for a mode equal to 1 it gives a new builder; for 2 NotSupportedErr, for others ValueError; what a comparison of the mode raises comes out, that with 1 first."
    source := "Lib/xml/dom/xmlbuilder.py:22-41, 57-58, 262-269, 373-382, 388-389", status := .proven
    prop := ``Dom.Bld.NewLawHere, thm := some ``Dom.Bld.newLawHere
    notes := "The mode is given by the truth of mode == 1 and mode == 2, or what they raise, so 1.0 and True are inside. Wrong functions refuted: new_wrong1-3 (validation on, baseURI not set, the mode looked at before the schemaType)." },
  { id := "dom-builder-fixed", pyFile := "Lib/xml/dom/xmlbuilder.py"
    pyFns := ["DocumentLS._get_async", "DocumentLS._set_async", "DocumentLS.abort", "DocumentLS.load", "DocumentLS.loadXML", "DOMImplementationLS.createDOMWriter", "DOMBuilder.parseWithContext"]
    statement := "_get_async() is False. _set_async(flag) raises NotSupportedErr for a true flag, gives None for a false one, and raises what bool(flag) raises. abort, load, loadXML and createDOMWriter raise NotImplementedError with their texts for all arguments. parseWithContext raises ValueError(\"not a legal action\") for an action not in (1, 2, 3, 4), NotImplementedError for one in it, and what the comparison raises."
    source := "Lib/xml/dom/xmlbuilder.py:54-55, 197-200, 341-359, 384-386", status := .proven
    prop := ``Dom.Bld.FixedLawHere, thm := some ``Dom.Bld.fixedLawHere
    notes := "Constant bodies, but for _set_async and parseWithContext, which have one test each. Nothing is changed by any of them. Wrong functions refuted: fixed_wrong1-3 (_set_async(True) passes, the action is not looked at, load gives None)." },
  { id := "dom-builder-features", pyFile := "Lib/xml/dom/xmlbuilder.py", pyFns := ["DOMBuilder.setFeature", "DOMBuilder.supportsFeature", "DOMBuilder.canSetFeature", "DOMBuilder.getFeature", "_name_xform"]
    statement := "The key of a name is the name in lower case with _ for -. supportsFeature: whether the options have an attribute with this key. setFeature(name, state): NotFoundErr(\"unknown feature: \" + repr(name)) if not, and then the state is not asked for its truth; what bool(state) raises; NotSupportedErr(\"unsupported feature: ...\") if the feature cannot have this state; else the option is 1 or 0. Eleven features can have both states and three (validation, validate_if_schema, supported_mediatypes_only) only 0. entities switched off switches create_entity_ref_nodes off too; infoset switched on sets nine other options, five to 0 and four to 1, and switched off none. When it raises, no option changes. canSetFeature says whether the state is possible, whether or not there is such an option. getFeature: the option, or NotFoundErr(\"feature ... not known\"); for options without an attribute infoset and just the name 'infoset' the first false one of four options, or whether five others are all false. A name without lower() is an AttributeError in each."
    source := "Lib/xml/dom/xmlbuilder.py:75-94, 101-178, 208-209", status := .proven
    prop := ``Dom.Bld.FeatureLawHere, thm := some ``Dom.Bld.featureLawHere
    notes := "True for options with any attributes and values, a new builder's among them. state is given by its truth value, or what bool(state) raises. Limits: a name is a str or an object without lower(); subclasses of str, bytes (their replace is a TypeError) and classes with a lower() of their own are out. The branch for infoset does not run for the class Options, see dom-builder-set-then-get. Wrong functions refuted: feature_wrong1-6." },
  { id := "dom-builder-set-then-get", pyFile := "Lib/xml/dom/xmlbuilder.py", pyFns := ["DOMBuilder.getFeature", "DOMBuilder.setFeature"]
    statement := "Refuted: if setFeature(name, True) passes on a new builder, getFeature(name) is true after it. For 'infoset' it is False."
    source := "Lib/xml/dom/xmlbuilder.py:37, 144-153, 162-178", status := .refuted, bug := some "textlibs-xmlbuilder-infoset-false"
    prop := ``Dom.Bld.SetThenGet, thm := some ``Dom.Bld.setThenGet_refuted
    notes := "True instead: dom-builder-features." },
  { id := "dom-builder-parse", pyFile := "Lib/xml/dom/xmlbuilder.py", pyFns := ["DOMBuilder.parse", "DOMBuilder.parseURI", "DOMBuilder._parse_bytestream"]
    statement := "The calls in order, each with any answer: parse(input) reads input.byteStream; if that is None it reads systemId, and if this is true reads it again and calls urlopen with it; then makeBuilder with a copy of the options that has the filter and the errorHandler of the builder, and parseFile of the new builder with the stream (None if there is no systemId), whose answer is the result. parseURI(uri) first calls resolveEntity(None, uri) of the entityResolver if that is true, else of a new DOMEntityResolver, and goes on as parse with the answer. _parse_bytestream(stream, options) is the last two calls. If a call raises, its exception comes out and no other call is made."
    source := "Lib/xml/dom/xmlbuilder.py:180-195, 202-205", status := .proven
    prop := ``Dom.Bld.ParseLawHere, thm := some ``Dom.Bld.parseLawHere
    notes := "Follows (BuilderRun.lean) says this for a list of calls with their answers; an answer may depend on all calls before it. The options and attributes of the builder are not changed by the bodies; that the objects called do so is out, and so is an object whose truth value raises. What makeBuilder and parseFile do belongs to expatbuilder. Wrong functions refuted: parse_wrong1-3 (the filter not handed on, urlopen also with a byteStream, the entityResolver not asked)." },
  { id := "dom-builder-resolve", pyFile := "Lib/xml/dom/xmlbuilder.py", pyFns := ["DOMEntityResolver.resolveEntity", "DOMEntityResolver._get_opener", "DOMEntityResolver._create_opener", "DOMEntityResolver._guess_media_encoding"]
    statement := "resolveEntity(publicId, None) is an AssertionError before anything else. Else it calls _get_opener(), open(systemId) of the answer, and _guess_media_encoding with a source that has the two ids and the stream, and gives a DOMInputSource with these and the encoding; characterStream and stringData are None. An error of urlparse(systemId) comes out after the calls. If the path is empty or ends with a slash the baseURI is None, else it is the URI with the path up to its last slash: / if it has no slash, one slash more than there are if only slashes stand before the last part, and just one slash after the text before it otherwise. _get_opener() gives _opener; if reading it is an AttributeError it calls _create_opener(), assigns the answer and gives _opener as read again; other errors come out. _create_opener() is build_opener(). _guess_media_encoding(source) is source.byteStream.info().get_param('charset'), None if that is None, else its lower(). If a call raises, its exception comes out and no other call is made."
    source := "Lib/xml/dom/xmlbuilder.py:212-255; Lib/posixpath.py:176-185", status := .proven
    prop := ``Dom.Bld.OpenLawHere, thm := some ``Dom.Bld.openLawHere
    notes := "As dom-builder-parse. What urlparse gives is a parameter: an error, or a text as path and the URI for each other path. Limit: a systemId for which urlparse gives no text, such as bytes, is out; so is python -O. Wrong functions refuted: open_wrong1-4 (every error of _opener passed over, the new opener not kept, the charset not in lower case, the whole systemId as baseURI)." },
  { id := "dom-builder-root-base", pyFile := "Lib/xml/dom/xmlbuilder.py", pyFns := ["DOMEntityResolver.resolveEntity"]
    statement := "Refuted: for a systemId whose path is one name behind the root, the baseURI has the path /. It is //."
    source := "Lib/xml/dom/xmlbuilder.py:230-233", status := .refuted, bug := some "textlibs-xmlbuilder-baseuri-slash"
    prop := ``Dom.Bld.RootBase, thm := some ``Dom.Bld.rootBase_refuted
    notes := "True instead: dom-builder-resolve." },
  { id := "dom-builder-save", pyFile := "Lib/xml/dom/xmlbuilder.py", pyFns := ["DocumentLS.saveXML"]
    statement := "d.saveXML(snode) for a Document d of a heap of minidom: WrongDocumentErr() without arguments if snode is a node whose ownerDocument is not d, d itself among them, and nothing changes. For None it is what d.toxml() gives or raises, for a node of d what snode.toxml() does; for sound trees that is the text of the tree, for None behind the declaration <?xml version=\"1.0\" ?>."
    source := "Lib/xml/dom/xmlbuilder.py:361-366", status := .proven
    prop := ``Dom.Bld.SaveLawHere, thm := some ``Dom.Bld.saveLawHere
    notes := "The trees and their text are those of dom-write-tree, toxml the body of dom-to-xml. Limits: snode is None or a node; toxml has no steps left only on a tree with a cycle. Wrong functions refuted: save_wrong1-3 (no check, the document written for a node of it, the Document itself taken)." }]

end PyLean.TextLibs

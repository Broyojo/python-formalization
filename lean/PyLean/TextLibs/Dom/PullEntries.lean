import PyLean.Registry
import PyLean.TextLibs.Dom.PullEnd

/-! Entries of xml.dom.pulldom; the difftest is textlibs_dom_pull.py. -/

set_option maxRecDepth 100000
namespace PyLean.TextLibs

namespace Dom.Pull
def StartLawHere : Prop := StartLaw pullDOM ∧ QueueLaw
def StartNSLawHere : Prop := StartNSLaw pullDOM ∧ Readings
def EventLawHere : Prop := EventLaw pullDOM ∧ QueueLaw
def SmallLawHere : Prop := SmallLaw small
def TreeLawHere : Prop := TreeLaw sax2dom
def StreamLawHere : Prop := StreamLaw stream
def EndsLawHere : Prop := EndsLaw ends
theorem startLawHere : StartLawHere := ⟨startLaw_proven, queueLaw_proven⟩
theorem startNSLawHere : StartNSLawHere := ⟨startNSLaw_proven, readings_proven⟩
theorem eventLawHere : EventLawHere := ⟨eventLaw_proven, queueLaw_proven⟩
theorem smallLawHere : SmallLawHere := smallLaw_proven
theorem treeLawHere : TreeLawHere := treeLaw_proven
theorem streamLawHere : StreamLawHere := streamLaw_proven
theorem endsLawHere : EndsLawHere := endsLaw_proven
end Dom.Pull

open PyLean PyLean.Registry

def domPullEntries : List Entry := [
  { id := "dom-pull-start", pyFile := "Lib/xml/dom/pulldom.py", pyFns := ["PullDOM.startElement", "PullDOM.buildDocument"]
    statement := "startElement(name, attrs) calls createElement(name) of the document; without a document it builds one: createDocument(None, name, None) of the factory, whose answer is the document and goes on the stack with a START_DOCUMENT event; then for each pending event createProcessingInstruction(target, data) or createComment(text) and its event, in order; then pending_events is None and the node is firstChild of the document. Then for each attribute createAttribute(name), value = v, and setAttributeNode, in this order; then the START_ELEMENT event, and the node on the stack. When a call raises, its exception comes out, no other call is made, and the attributes of the handler are those that it had at that call. A second document of one PullDOM (after clear()) is a TypeError after createDocument, as pending_events is None. A new event comes behind lastEvent, which moves to it."
    source := "Lib/xml/dom/pulldom.py:118-131, 170-192", status := .proven
    prop := ``Dom.Pull.StartLawHere, thm := some ``Dom.Pull.startLawHere
    notes := "For documents, nodes and factories of any kind: a script (Pull.lean, play) gives each call with its answer, and an answer may depend on all calls before it. The event list is modelled by what can be reached from firstEvent and the place of lastEvent in it (QueueLaw). Limits: the objects called do not change the PullDOM or raise from their truth value; attrs gives its items without an error; when buildDocument was left by an exception among the pending events, the handler is not used again (CPython has changed some of them in place). The AssertionError for an unknown pending event (:187-188) cannot come, as only the two kinds are put there. Wrong functions refuted: start_wrong1-3 (a value not set, the pending events lost, nothing on the stack)." },
  { id := "dom-pull-start-ns", pyFile := "Lib/xml/dom/pulldom.py", pyFns := ["PullDOM.startElementNS"]
    statement := "The namespace declarations that came before the tag go into the attributes, under the xmlns namespace, and are forgotten. With a uri the element is createElementNS(uri, tagName); a tagName of None is made from the prefix that the context has for the uri: prefix:name, or name for no prefix or an empty one; a uri that the context does not have is a KeyError before any call. Without a uri (None or empty) it is createElement(localname), whatever tagName is. A document is built as in dom-pull-start if there is none. Then for each attribute: with a uri createAttributeNS with the name xmlns or xmlns:n for a declaration, else prefix:n or n by the context, setAttributeNodeNS, value = v; without one createAttribute(n), setAttributeNode, value = v. A second document of one PullDOM (after clear()) is a TypeError after createDocument, as in dom-pull-start. An attribute whose uri is not in the context is a KeyError after the calls for those before it. At the end the START_ELEMENT event, and the node on the stack."
    source := "Lib/xml/dom/pulldom.py:57-112", status := .proven
    prop := ``Dom.Pull.StartNSLawHere, thm := some ``Dom.Pull.startNSLawHere
    notes := "The names are relations (QName, EName), and Readings proves that each uri and name has one or a uri that is not in the context. When a call raises: as dom-pull-start, with its limits. name is a pair of a uri or None and a text; attrs is an AttributesNSImpl, whose dict is changed by the declarations. Wrong functions refuted: startNS_wrong1-4 (the element and the attributes made without their namespaces, the declarations left out, no KeyError, a second document made as usual)." },
  { id := "dom-pull-events", pyFile := "Lib/xml/dom/pulldom.py"
    pyFns := ["PullDOM.endElement", "PullDOM.endElementNS", "PullDOM.comment", "PullDOM.processingInstruction", "PullDOM.characters", "PullDOM.ignorableWhitespace", "PullDOM.startDocument", "PullDOM.endDocument"]
    statement := "endElement and endElementNS take the last node off the stack and give the END_ELEMENT event with it; for an empty stack IndexError, and nothing changes. comment and processingInstruction with a document call createComment(s) or createProcessingInstruction(target, data) and give the event with the node; without a document they put the event with its texts at the end of pending_events, or raise AttributeError if that is None. characters and ignorableWhitespace call createTextNode in every case, and give CHARACTERS or IGNORABLE_WHITESPACE. startDocument reads the implementation of minidom for a factory of None and does nothing for another. endDocument puts END_DOCUMENT with the document behind lastEvent, but leaves lastEvent where it is, so that a later event takes its place, and then takes the last node off the stack, or raises IndexError when the event is in the list."
    source := "Lib/xml/dom/pulldom.py:114-116, 133-168, 194-196", status := .proven
    prop := ``Dom.Pull.EventLawHere, thm := some ``Dom.Pull.eventLawHere
    notes := "Calls, exceptions and limits as in dom-pull-start. endElement and endElementNS do not look at their arguments. Wrong functions refuted: event_wrong1-4 (endDocument moves lastEvent, a comment before the root dropped, white space as CHARACTERS, endElementNS leaves the node on the stack)." },
  { id := "dom-pull-small", pyFile := "Lib/xml/dom/pulldom.py"
    pyFns := ["PullDOM.__init__", "PullDOM.pop", "PullDOM.setDocumentLocator", "PullDOM.startPrefixMapping", "PullDOM.endPrefixMapping", "PullDOM.clear", "ErrorHandler.warning", "ErrorHandler.error", "ErrorHandler.fatalError"]
    statement := "A new PullDOM has the factory given, no document and locator, no events, an empty stack, no pending events, and a context with just the prefix xml. PullDOM.pop gives the last node of the stack and takes it off, or raises IndexError(\"list index out of range\"). setDocumentLocator and clear set the locator, and the document to None. startPrefixMapping(prefix, uri) gives the uri, which may be None (the parser gives that for xmlns=\"\"), this prefix in the context, None for an empty one, puts (prefix or 'xmlns', uri) at the end of the declarations, and keeps the context as it was before; endPrefixMapping takes back the context that was kept last, or raises IndexError. While the context is still the first dict, that one changes too. warning prints the exception and gives None; error and fatalError raise it, or TypeError for an object that is no exception."
    source := "Lib/xml/dom/pulldom.py:20-55, 198-208", status := .proven
    prop := ``Dom.Pull.SmallLawHere, thm := some ``Dom.Pull.smallLawHere
    notes := "The prefix and the uri are None or texts. An instance uses the pop of its list and not PullDOM.pop, which is called through the class here. Wrong functions refuted: small_wrong1-4 (the oldest context taken back, the empty prefix kept, error passes, the uri None taken for an empty text)." },
  { id := "dom-sax2dom", pyFile := "Lib/xml/dom/pulldom.py", pyFns := ["SAX2DOM.startElementNS", "SAX2DOM.startElement", "SAX2DOM.processingInstruction", "SAX2DOM.ignorableWhitespace", "SAX2DOM.characters"]
    statement := "Each does what the method of PullDOM does, and if that raises its exception comes out. Else startElementNS and startElement call appendChild of the last but one node of the stack with the last one, and raise IndexError if there are less than two; the others call appendChild of the last node of the stack with the node of the event at lastEvent. If no event has come yet, as for a processing instruction before the root, that is TypeError(\"'NoneType' object is not subscriptable\"), after the instruction was put in pending_events; for an empty stack IndexError."
    source := "Lib/xml/dom/pulldom.py:297-325", status := .proven
    prop := ``Dom.Pull.TreeLawHere, thm := some ``Dom.Pull.treeLawHere
    notes := "Stated over the methods of PullDOM, which dom-pull-start, dom-pull-start-ns and dom-pull-events pin. The TypeError for <?pi x?><a/> is known upstream (python/cpython#53698, open). Wrong functions refuted: tree_wrong1-3 (the new element given to the document, text not added, the processing instruction before the root passed over)." },
  { id := "dom-event-stream", pyFile := "Lib/xml/dom/pulldom.py", pyFns := ["DOMEventStream.getEvent", "DOMEventStream._emit", "DOMEventStream._slurp", "DOMEventStream.clear"]
    statement := "getEvent gives the first event of the queue and takes it off, without a call. For an empty queue it puts lastEvent back to the start, and then reads bufsize from the stream and feeds the parser with it until there is an event, which it gives; when the text read is empty it closes the parser and gives None, whatever events the close brings; an exception of a call comes out, and what the parser has done until then stays. Each stream has such a reading, or gives texts without end that bring no event. _emit is the first part alone, and a TypeError for an empty queue. _slurp calls parser.parse(stream), makes _emit the getEvent, and is _emit then. clear() takes the document from the PullDOM, drops that one, and sets parser and stream to None. After clear() each of getEvent, _emit and clear is an AttributeError."
    source := "Lib/xml/dom/pulldom.py:253-292", status := .proven
    prop := ``Dom.Pull.StreamLawHere, thm := some ``Dom.Pull.streamLawHere
    notes := "A call of the stream or parser gives any answer and may change the PullDOM in any way (FWorld), but not the stream object itself. The loop has fuel, and the law holds for every fuel that is larger than the number of rounds by two. That events of close() come out only with the next call is known upstream (python/cpython#145259). Wrong functions refuted: stream_wrong1-3 (the last event given, lastEvent not put back, the parser not closed)." },
  { id := "dom-pull-ends", pyFile := "Lib/xml/dom/pulldom.py", pyFns := ["DOMEventStream.__init__", "DOMEventStream.reset", "DOMEventStream.__next__", "DOMEventStream.__iter__", "DOMEventStream.expandNode", "parse", "parseString"]
    statement := "expandNode(node), for events that are whole subtrees, or subtrees within elements that are still open when the events end: each node is given to appendChild of its own parent (node for the outermost), when its event has come, and the end is an event whose node is node itself, which is not added, or no event; the result is None. __next__() is getEvent(), or StopIteration for a false answer; __iter__() is the stream. The constructor sets its three attributes, makes _slurp the getEvent for a parser without feed, and does what reset does: a new PullDOM, setFeature(feature_namespaces, 1) and setContentHandler(it) of the parser. parse(x, parser, bufsize) opens a str as a file in 'rb', takes xml.sax.make_parser() for a false parser and 16364 for a bufsize of None (both defaults are None), and gives DOMEventStream(stream, parser, bufsize); parseString(string, parser) does so for StringIO(string) and len(string). When a call raises, its exception comes out and no other call is made."
    source := "Lib/xml/dom/pulldom.py:213-251, 328-350", status := .proven
    prop := ``Dom.Pull.EndsLawHere, thm := some ``Dom.Pull.endsLawHere
    notes := "Calls as in dom-pull-start; getEvent is a call for __next__ and expandNode. The law of expandNode holds for every fuel from the number of events on. Limits: an END_ELEMENT without its start, which expandNode(node) meets for a node that is no element, such as the text node of a CHARACTERS event, is out of the law, though the difftest has it (IndexError); nodes are compared by identity. Wrong functions refuted: ends_wrong1-3 (every node added to the outermost one, None at the end of the iteration, a file opened as text)." }]

end PyLean.TextLibs

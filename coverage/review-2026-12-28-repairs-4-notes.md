# Limits that the English lacks (entry id: sentence to add)
- dom-pull-start-ns: "After clear() a second document is the TypeError of dom-pull-start, after createDocument." The law has no conjunct for no document with pending_events None.
- dom-pull-small: "The uri None, which the parser gives for xmlns=\"\", is out." The entry says only "the uri a text", but this is an ordinary document (seen on 3.15.2: startPrefixMapping(None, None)).
- dom-pull-ends: "The defaults of parser and bufsize are None." Also: the END_ELEMENT without its start, now a limit, is reached by expandNode on a text node.
- dom-pull-events: endElement and endElementNS are one definition with one conjunct; the notes say that the bodies are equal. An alias with its own conjunct would be better.
- dom-builder-fixed: the legal actions 1 to 4 are only in the English; the law has the membership test as a parameter.
- dom-builder-fixed: "Nothing is changed by any of them" is said, but not stated in the proposition.
- dom-builder-parse: "The options and attributes of the builder are not changed" is said, but not stated in the proposition.
- dom-builder-new: that the mode constants are 1 and 2 is only in the English; the law has the two comparisons as parameters.
- dom-builder-resolve: "Which text belongs to a path is a parameter; that params, query and fragment stay is not stated."
- textlibs-email-fold-tree, textlibs-email-header-fold: the limit "no MimeParameters" should say "so Content-Type: text/plain; charset=... is out", as it is a common case.
- textlibs-email-date-header-parse: "For a text not in RFC 5322 form the date is the one of the model of _parsedate_tz."
- textlibs-email-mime-parameters-law: the entry already says that get_parameter (row still withdrawn) and the size of the fuel are not proven right. Its verdict rests on that.
- PullEnd.lean: the docstring of startNS_wrong1 names another wrong function than its body.

# Patterns
- A law without the object in it loses "nothing changes" (_get_async, _set_async, DOMBuilder.parse).
- An opaque pair in World hides the computation of a text (urlparse/urlunparse in resolveEntity).
- Facts in the English that the proposition takes as parameters (legal actions, mode constants).

# Interpreter checks (3.15.2; all agreed with the statements)
Type name cut and hex separators; features, saveXML, async_, baseURI, createDOMBuilder; xmlns="" and clear() in pulldom; dates, dispositions, CTE, addresses, blank parameters, fold limits None/0/78; the %r messages of configure_handler for tuples of 0, 1, 2 and 3 members and iterables that raise.
A line break in a display name is refused by Address() with ValueError, as the entry says.

# Not checked line by line
- Most proofs; Lean and the difftests were not run. Proven/refuted was read from coverage/registry.tsv; the two new Dom lists are imported in TextLibs.lean.
- HvParam.lean after line 330, HvAddrHd.lean after line 150, HvAddrHdW.lean.
- The bodies of _refold_with_ew, get_parameter, get_phrase and dateT.
- The unchanged parts of the binascii, logging and minidom laws: taken from the old notes ("otherwise good") and the diff.
- The DocumentType with name None was not rerun; the old note had seen it on 3.15.2.

# Review J: expatbuilder (47), Document.cloneNode, FeedParser._parsegen

## Limits that the English lacks
- xb-document: "A builder that is used once. After a first document without a DTD, _finish_end_element stays id, and a second document keeps its white text; after an ExpatError the old parser stays." (both run on 3.15.2)
- xb-document: "xmlns=\"\" is outside: expat gives None as the URI, and the value of the attribute is None." (run on 3.15.2; better: put it into the model)
- xb-document: "A URI with a space is outside: the handler raises ValueError." The notes say that expat sees to names of two or three parts; it does not.
- xb-document: "The ownerDocument of an Attr, and the Text below it, are not said." (better: state them; the English says each node)
- xb-document: "external_entity_ref_handler is not in the model." and "parseString of the module: namespaces is True by default."
- xb-document: "The entities and notations are records (name, identifiers, notation, value), not nodes; their ownerDocument is not said."
- xb-filter-controller: "An int of more than 4300 digits: repr raises another ValueError." xb-filter-elements and xb-filter-nodes use the same table Says for what is raised. I marked only the two rows whose body makes the text; read strictly, _finish_start_element, _finish_end_element and the five handlers of xb-filter-nodes share the false case. One split in Says.other mends all.
- xb-filter-controller: ParseEscape is said, but no entry says that parseString turns it into the document as it is then.
- xb-element-info: "The content model below its type is not said; model is None by default."
- dom-clone-document: "The table of the DTD (_elem_info) is lost too: getElementById finds nothing in the copy by an ID that only the DTD declares." (run on 3.15.2; the notes name only _is_id and _magic_id_nodes) "The value of an internal entity is lost." (entities are a written limit)

## Not checked line by line
- Proof scripts: I read statements and definitions, not tactics. ExpatHeap.lean, ExpatElem.lean and most of ExpatLaw.lean not read.
- Mirrors of minidom used here (appendRaw, removeChild, unlink, appendChild, cloneNode_): from names, docstrings and earlier entries.
- Definitions Appended, Removed, Taken, Rest: from their docstrings.
- FeedParser: the body, Info/Hdr, the grammar Is and Parts read; the trim of _last and Default were not checked again against each feed.
- bugs/*.yaml: only that the files are there.

## Patterns
- One law for a whole document gives 29 rows. It is strong for the tree, but weak for what stands before and after a parse (reset, _initNamespaces, the end of parseString).
- The type of the input hides a case (uri : T), and the generator has no xmlns="".
- A sentence of the English with "each node" is wider than the relation (Att has no document).

## Easy bodies (12)
ElementInfo.__init__, __getstate__, __setstate__, getAttributeTypeNS, isIdNS, isEmpty; start_ and end_cdata_section_handler; Rejecter.start_element_handler; Namespaces._initNamespaces, start_namespace_decl_handler; ExpatBuilderNS.reset.

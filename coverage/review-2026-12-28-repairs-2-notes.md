Limits that the English lacks (entry: sentence to add)
- textlibs-binascii-{a2b-uu,b2a-uu,b2a-hex,a2b-hex,a2b-qp,b2a-qp}-exact: "Type names in the TypeErrors are at most 100 characters long; CPython cuts longer ones."
- textlibs-binascii-b2a-hex-exact: "sep is no str subclass with its own __len__."
- textlibs-email-extend-docstrings-law: "The name of a class in the AttributeError is at most 100 characters long."
- textlibs-email-content-type-law, -content-disposition-law, -cte-header-parse: "Texts with a quoted string, and phrases that begin with a period or with comments or white space, are not described." Better: state the function's own defect and attributes for the result of _find_mime_parameters on every rest; then no limit is needed.
- textlibs-email-cte-header-parse: exceptions from behind the token (an encoded word whose decoder raises something else) are in no clause, but the English says "another exception leaves the function".
- dom-document-write: "The DocumentType has a name; one with the name None raises TypeError after '<!DOCTYPE '." (now only in the notes of the older entry for the nodes)
- rt-logging-install-loggers-total: "The repr of propagate is at most 200 characters long and it has at most 4300 digits", or take int()'s exception from outside.
- rt-logging-configure-handler: "formatter, target, queue, listener and the members of handlers are no tuples."
- textlibs-email-address-init-law: that an exception of local_part or domain is not described is only in the notes; it cannot come up for a tree without defects as far as I see.

The special questions
- "get_token and parse_mime_parameters are named by result": this does not leave the two header rows open for the token (get_token has its own statement). parse_mime_parameters is itself still withdrawn (todo), so what stands behind the ; is only "what that function gives"; that gap belongs to its row.
- "Loop bounds are excluded only by difftest": get_bare_quoted_string, parse_message_ids, ReferencesHeader.parse (each says fuel or a reading exists), parse_content_type_header, parse_content_disposition_header, ContentTransferEncodingHeader.parse (imFuel). Each but the last says so.
- binascii: the strict modes belong to the base64 functions; none of these 8 rows has one.
- getElementById: declared IDs and setIdAttribute are both inside; both kinds on one Element is the refuted dom-declared-id-found.

Patterns
- Most HOLLOW rows are messages: uncut names (9), int()'s repr (1), a tuple as operand of % (1).
- The second kind is a relation for "the rest" (IMOk) that has no reading for some texts while the English says "every text"; no theorem says that each text has a reading. The older entries textlibs-email-cte and textlibs-email-find-mime-params have the same gap.

Leads (not developed)
- parse_message_id, get_msg_id: white space at a blank is taken by lstrip(), so line breaks behind a blank stay in the tokens.

Not checked line by line
- Proof terms; the difftests (not run); callees with their own rows (get_encoded_word, get_cfws, get_obs_local_part, get_domain, get_address_list, get_phrase).
- Lf/Entries (lf-file, lf-parts) and lg-config, dom-to-xml, dom-clone: statement text and its propositions, not each helper.
- minidom: the parser side of the DTD infos (expatbuilder) beyond isId and isIdNS.

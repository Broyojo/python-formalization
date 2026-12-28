import PyLean.Registry
import PyLean.TextLibs.Em.HvMsg
import PyLean.TextLibs.Em.Parts
import PyLean.TextLibs.Em.Heads
import PyLean.TextLibs.Em.HvAddr
import PyLean.TextLibs.Em.DocExt

/-! Registry entries for the parsers of single header values, the header classes that call them, the parts of a message and the header lines -/

set_option maxRecDepth 100000
namespace PyLean.TextLibs

open PyLean PyLean.Registry

theorem Em.Pt.findBodyLawHere : Em.Pt.FindBodyLawHere := Em.Pt.findBodyLaw_proven
theorem Em.Pt.attachmentsLawHere : Em.Pt.AttachmentsLawHere := Em.Pt.attachmentsLaw_proven
theorem Em.Hd.headersLawHere : Em.Hd.HeadersLawHere := Em.Hd.headersLaw_proven

def emHvEntries : List Entry := [
  { id := "textlibs-email-qcontent-law", pyFile := "Lib/email/_header_value_parser.py", pyFns := ["get_qcontent"]
    statement := "get_qcontent(v) for every text v: the text goes on up to the first blank, tab or double quote before which no backslash stands; a backslash and the character behind it stand for this character, a quoted blank or tab ends the text all the same, and a backslash that is left alone is lost. The token is a ptext ValueTerminal of this text, with one NonPrintableDefect that lists its characters up to the blank and DEL and one UndecodableBytesDefect if it has a surrogate; the rest is what follows. Every text can be read in this way. A v that begins with a blank or tab raises UnboundLocalError."
    source := "Lib/email/_header_value_parser.py:1213-1226, 1026-1034, 1036-1067", status := .proven
    prop := ``Email.QcontentLawHere, thm := some ``Email.qcontentLawHere
    notes := "The specification is the reading of v as a list of characters and quoted pairs (Reads), not the scan with an escape flag. Limit: v is a text. Wrong functions refuted in Lean: qc_wrong1 to 4 (the backslash kept; a quoted double quote as end; an empty text for a leading blank; no defects). Compared with CPython 3.15.2 by difftest/textlibs_email_hv.py." },
  { id := "textlibs-email-dtext-law", pyFile := "Lib/email/_header_value_parser.py", pyFns := ["get_dtext"]
    statement := "get_dtext(v) for every text v: as get_qcontent, with [ and ] as the end characters. The ObsoleteHeaderDefect for quoted pairs stands before the defects of the text, and it is there exactly if one of the pairs is a quoted backslash, not for other quoted pairs."
    source := "Lib/email/_header_value_parser.py:1581-1599, 1026-1034, 1036-1067", status := .proven
    prop := ``Email.DtextLawHere, thm := some ``Email.dtextLawHere
    notes := "That other quoted pairs give no defect is the finding of the entry textlibs-email-dtext-qp-defect. Limit: v is a text. Wrong functions refuted in Lean: dt_wrong1 to 3 (the defect for each quoted pair; only ] as end; the defects in the other order). Compared with CPython 3.15.2 by difftest/textlibs_email_hv.py." },
  { id := "textlibs-email-no-fold-literal-law", pyFile := "Lib/email/_header_value_parser.py", pyFns := ["get_no_fold_literal"]
    statement := "get_no_fold_literal(v) for every text v: [, the dtext and ] are the three elements of the NoFoldLiteral, and the rest is what stands behind the ]. An empty v, a v without [ at the start and a dtext without ] behind it raise HeaderParseError with the text that stands there; [ and a blank or tab raises the UnboundLocalError of get_dtext."
    source := "Lib/email/_header_value_parser.py:2087-2107", status := .proven
    prop := ``Email.NoFoldLawHere, thm := some ``Email.noFoldLawHere
    notes := "The dtext is that of textlibs-email-dtext-law, for every text. The UnboundLocalError is the finding of textlibs-email-msgid-no-fold-literal-space. Wrong functions refuted in Lean: nf_wrong1 to 3 (no test of the ]; the whole value in the message; the brackets not among the elements). Compared with CPython 3.15.2 by difftest/textlibs_email_hv.py." },
  { id := "textlibs-email-section-law", pyFile := "Lib/email/_header_value_parser.py", pyFns := ["get_section"]
    statement := "get_section(v) for every text v: * and all digits behind it are the two elements of the Section and its number is int() of the digits, for ASCII digits (up to 640) the decimal number; a 0 before other digits gives a defect, a single 0 none. Without * and without a digit behind it HeaderParseError is raised with the text that stands there. Digits are those of str.isdigit(), so int() can raise ValueError, and this leaves the function."
    source := "Lib/email/_header_value_parser.py:2442-2469", status := .proven
    prop := ``Email.SectionLawHere, thm := some ``Email.sectionLawHere
    notes := "The value for ASCII digits is stated with a positional sum. For other digits, and for more than 640, the statement refers to int() (pyInt, whose order of errors was put right after the difftest). Wrong functions refuted in Lean: sec_wrong1 to 4 (a defect for the section 0; only one digit; ValueError turned into HeaderParseError; the * in the message). Compared with CPython 3.15.2 by difftest/textlibs_email_hv.py." },
  { id := "textlibs-email-mime-version-law", pyFile := "Lib/email/_header_value_parser.py", pyFns := ["parse_mime_version"]
    statement := "parse_mime_version(v) for every text v, cut into optional CFWS, the run up to a point, blank, tab or (, optional CFWS, the point, optional CFWS, the run up to a blank, tab or (, optional CFWS and what is left: the elements are the parts in their order. major and minor are set exactly if their run is all digits, else the run is an xtext element with a defect that shows it. The defects for only CFWS, a missing minor number (only if there is a major number) and text behind the version stand in the order of the parts; an empty v gives only the defect for a missing version. A ValueError of int() leaves the function."
    source := "Lib/email/_header_value_parser.py:2232-2298", status := .proven
    prop := ``Email.MimeVersionLawHere, thm := some ``Email.mimeVersionLawHere
    notes := "The minor number does not end at a second point (1.0.1 has no minor number). Limit: v is a text; the CFWS parts are read by get_cfws, whose own entry says what it takes, and a comment so deep that get_cfws raises RecursionError is outside the statement. Wrong functions refuted in Lean: mv_wrong1 to 4 (always ValueError; the minor number dropped if the major one is bad; no defect for a missing minor number; a minor number that ends at a point). Compared with CPython 3.15.2 by difftest/textlibs_email_hv.py." },
  { id := "textlibs-email-msg-id-law", pyFile := "Lib/email/_header_value_parser.py", pyFns := ["get_msg_id"]
    statement := "get_msg_id(v) for every text v: optional CFWS, <, a left part, @, a right part, > and optional CFWS are the elements. The left part is a dot-atom-text, else a local part in the obsolete form with a defect; the right part is a dot-atom-text, else a literal in brackets, else a domain with a defect. Without @ the id ends behind the left part, with a defect, and with the > if it stands there. Without > at the end the token for it is there all the same, with a defect. A missing <, left part or right part raises HeaderParseError with the text that stands there; any other exception of a reader leaves the function. For <dot-atom@dot-atom> and <dot-atom@[dtext]> the elements are written out and there is no defect."
    source := "Lib/email/_header_value_parser.py:2109-2175", status := .proven
    prop := ``Email.MsgIdLawHere, thm := some ``Email.msgIdLawHere
    notes := "get_dot_atom_text, get_obs_local_part, get_no_fold_literal and get_domain have their own entries, which say what they take. Limit: v is a text; the CFWS parts are read by get_cfws, whose own entry says what it takes, and a comment so deep that get_cfws raises RecursionError is outside the statement. Wrong functions refuted in Lean: id_wrong1 to 5 (UnboundLocalError for all other texts; an id without a right part refused; no token for a missing >; the rest dropped; the literal as an obsolete form). Compared with CPython 3.15.2 by difftest/textlibs_email_hv.py." },
  { id := "textlibs-email-parse-message-id-law", pyFile := "Lib/email/_header_value_parser.py", pyFns := ["parse_message_id"]
    statement := "parse_message_id(v): if get_msg_id reads an id, it is the only element of a MessageID, and text behind it is no element but is shown in a defect. If get_msg_id refuses v, the result is an InvalidMessageID with the elements that get_unstructured makes of the whole v and one defect with the repr of the refusal. Any other exception leaves the function."
    source := "Lib/email/_header_value_parser.py:2178-2196", status := .proven
    prop := ``Email.ParseIdLawHere, thm := some ``Email.parseIdLawHere
    notes := "get_msg_id is fixed by textlibs-email-msg-id-law, get_unstructured by its own entry. Wrong functions refuted in Lean: pid_wrong1 to 3 (no defect for text behind the id; a refusal raised; the message in place of the repr). Compared with CPython 3.15.2 by difftest/textlibs_email_hv.py." },
  { id := "textlibs-email-parse-message-ids-law", pyFile := "Lib/email/_header_value_parser.py", pyFns := ["parse_message_ids"]
    statement := "parse_message_ids(v) reads v from the left: a comma is one element (a blank of type invalid-comma-replacement) and one defect; else get_msg_id reads one id, which is the next element; if it refuses, all the text from there on is one InvalidMessageID, a defect shows the refusal, and the list ends there; any other exception leaves the function. Every text has such a reading."
    source := "Lib/email/_header_value_parser.py:2198-2222", status := .proven
    prop := ``Email.ParseIdsLawHere, thm := some ``Email.parseIdsLawHere
    notes := "The specification is an inductive relation between a text and its list of elements and defects. The model bounds the loop by a number; that a text needs more is excluded only by the difftest, not in the statement. Wrong functions refuted in Lean: pids_wrong1 to 3 (no defect for a comma; a refusal raised; only the first id). Compared with CPython 3.15.2 by difftest/textlibs_email_hv.py." },
  { id := "textlibs-email-mime-version-header-parse", pyFile := "Lib/email/headerregistry.py", pyFns := ["MIMEVersionHeader.parse"]
    statement := "MIMEVersionHeader.parse(v, kwds) for every text v, with defects that are there before: they stay and those of the tree follow; parse_tree and decoded are the tree of parse_mime_version and its text. Without a minor number major, minor and version are None, also if there is a major number. With one, version is the two numbers as decimal texts with a point between them; if the major run was no number, major is None and version begins with None and a point. For d1.d2 with ASCII digits (up to 640 each) all of the kwds are written out. If the parser raises, nothing is set."
    source := "Lib/email/headerregistry.py:406-416", status := .proven
    prop := ``Email.MvHeaderLawHere, thm := some ``Email.mvHeaderLawHere
    notes := "Limit: v is a text. Wrong functions refuted in Lean: mvh_wrong1 to 4 (the major number alone; no version if the major run is bad; the version as it was written; earlier defects lost). Compared with CPython 3.15.2 by difftest/textlibs_email_hv.py." },
  { id := "textlibs-email-unstructured-header-parse", pyFile := "Lib/email/headerregistry.py", pyFns := ["UnstructuredHeader.parse"]
    statement := "UnstructuredHeader.parse(v, kwds) for every text v: parse_tree is what get_unstructured gives, decoded its text; the defects of the tree are not added to kwds, unlike in the other headers. If no encoded word in v decodes, decoded is v itself, character by character. If the decoder of encoded words raises only ValueError and KeyError, nothing is raised."
    source := "Lib/email/headerregistry.py:263-266", status := .proven
    prop := ``Email.UnstrHeaderLawHere, thm := some ``Email.unstrHeaderLawHere
    notes := "get_unstructured has its own entries. Limit: v is a text; what encoded words decode to is a parameter of the model. Wrong functions refuted in Lean: uh_wrong1 to 3 (the defects added; runs of blanks made one; blanks at the ends removed). Compared with CPython 3.15.2 by difftest/textlibs_email_hv.py." },
  { id := "textlibs-email-cte-header-parse", pyFile := "Lib/email/headerregistry.py", pyFns := ["ContentTransferEncodingHeader.parse"]
    statement := "ContentTransferEncodingHeader.parse(v, kwds), with defects that are there before: they stay, then those of the tree and of its elements follow. decoded is the text of the elements: the token that get_token reads and one element for each word or character behind it, each with a defect. If get_token refuses v, the elements are those of the whole v, and the first defect shows v. An empty v gives an empty text and the defect for a missing value. Another exception leaves the function with nothing set."
    source := "Lib/email/headerregistry.py:508-512", status := .proven
    prop := ``Email.CteHeaderLawHere, thm := some ``Email.cteHeaderLawHere
    notes := "The elements behind the token are described by the relation of the entry of parse_content_transfer_encoding_header. Limit: v is a text. Wrong functions refuted in Lean: ch_wrong1 to 4 (earlier defects lost; an empty value without a defect; decoded in lower case; a value without a token refused). Compared with CPython 3.15.2 by difftest/textlibs_email_hv.py." },
  { id := "textlibs-email-message-id-header-parse", pyFile := "Lib/email/headerregistry.py", pyFns := ["MessageIDHeader.parse"]
    statement := "MessageIDHeader.parse(v, kwds), with defects that are there before: they stay, then those of the tree follow. decoded is the text of the id that get_msg_id reads; text behind it is missing there and is only shown in a defect. If v is no id, decoded is the text of get_unstructured, which is v if no encoded word in it decodes, and the first defect shows the refusal. Any other exception leaves the function with nothing set."
    source := "Lib/email/headerregistry.py:528-532", status := .proven
    prop := ``Email.MidHeaderLawHere, thm := some ``Email.midHeaderLawHere
    notes := "Limit: v is a text. Wrong functions refuted in Lean: mid_wrong1 to 3 (decoded is v; earlier defects lost; an empty text if v is no id). Compared with CPython 3.15.2 by difftest/textlibs_email_hv.py." },
  { id := "textlibs-email-references-header-parse", pyFile := "Lib/email/headerregistry.py", pyFns := ["ReferencesHeader.parse"]
    statement := "ReferencesHeader.parse(v, kwds), with defects that are there before: they stay, then those of the list that parse_message_ids reads, then those of its elements. decoded is the text of the elements one after another, with a blank for each comma. An exception leaves the function with nothing set."
    source := "Lib/email/headerregistry.py:540-544", status := .proven
    prop := ``Email.RefHeaderLawHere, thm := some ``Email.refHeaderLawHere
    notes := "The reading of v is that of textlibs-email-parse-message-ids-law. Limit: v is a text. Wrong functions refuted in Lean: ref_wrong1 to 3 (commas kept; earlier defects lost; the defects of the list not added). Compared with CPython 3.15.2 by difftest/textlibs_email_hv.py." },
  { id := "textlibs-email-find-body-law", pyFile := "Lib/email/message.py", pyFns := ["MIMEPart._find_body"]
    statement := "_find_body(part, preferencelist) on a tree of parts gives exactly the positions that the search reaches, in its order: not an attachment (with nothing below it); a text part whose subtype is in the list, with the index of the subtype; in a multipart that is not related each part in order; in a multipart/related the related index first, then only the root: the part whose Content-ID is the start parameter, else the first one."
    source := "Lib/email/message.py:1021-1048", status := .proven
    prop := ``Em.Pt.FindBodyLawHere, thm := some ``Em.Pt.findBodyLawHere
    notes := "The specification is the set of positions and their order, not the recursion. Limits: start is a text or absent (no RFC 2231 tuple), and the parts below are MIMEPart objects. Wrong functions refuted in Lean: find_wrong1 to 5. Compared with CPython 3.15.2 by difftest/textlibs_email_parts.py." },
  { id := "textlibs-email-iter-attachments-law", pyFile := "Lib/email/message.py", pyFns := ["MIMEPart.iter_attachments"]
    statement := "iter_attachments() on a tree of parts: nothing for a message that is no multipart, for a multipart/alternative and for a payload that is no list. For a multipart/related all parts but those whose Content-ID is the start parameter, or, if start is not there or empty or no part has it, all but the first; without parts an IndexError. Else all parts in their order but the first text/plain, the first text/html, the first multipart/related and the first multipart/alternative that is no attachment."
    source := "Lib/email/message.py:1074-1127", status := .proven
    prop := ``Em.Pt.AttachmentsLawHere, thm := some ``Em.Pt.attachmentsLawHere
    notes := "The IndexError for an empty multipart/related is the finding of email-related-empty. Limits as in textlibs-email-find-body-law. Wrong functions refuted in Lean: att_wrong1 to 5. Compared with CPython 3.15.2 by difftest/textlibs_email_parts.py." },
  { id := "textlibs-email-parse-headers-law", pyFile := "Lib/email/feedparser.py", pyFns := ["FeedParser._parse_headers"]
    statement := "_parse_headers(lines) for lines as the parser gives them: each line that does not begin with a blank or tab, with the lines after it that do, is one header; its name is the text before the first colon, its value all text after it, without blanks, tabs, CR and LF at the left and without CR and LF at the right. A line with `From ` is the unix-from line without its line end if it is the first line, goes back to the input if it is the last, and is a MisplacedEnvelopeHeaderDefect elsewhere. A line that begins with a colon is an InvalidHeaderDefect. A line with a blank or tab after one of these, or before all, is a FirstHeaderLineIsContinuationDefect. All of this happens in the order of the lines; with a policy that raises defects, the first defect is raised, and what was before it is done."
    source := "Lib/email/feedparser.py:472-529", status := .proven
    prop := ``Em.Hd.HeadersLawHere, thm := some ``Em.Hd.headersLawHere
    notes := "The specification cuts the lines into headers and stops at the first defect that is raised. Limits: each line is not empty and has a colon or begins with a blank, a tab or From, which the caller sees to with its pattern (:236-248); the assertion and the IndexError for other lines are in the body and the difftest. set_raw and handle_defect are those of the policies of email.policy. Wrong functions refuted in Lean: heads_wrong1 to 5. Compared with CPython 3.15.2 by difftest/textlibs_email_parts.py." },
  { id := "textlibs-email-address-init-law", pyFile := "Lib/email/headerregistry.py", pyFns := ["Address.__init__"]
    statement := "Address(display_name, username, domain, addr_spec), each a text or None: a CR or LF in any of them is a ValueError before all else. Without addr_spec the three are kept as they are, with no other test. With addr_spec a username or domain that is not empty is a TypeError. Then get_addr_spec reads addr_spec: its exceptions leave the call; text that it leaves is a ValueError that shows both texts; then the first defect of the tree is raised. Else username is the local part and domain the domain of what was read. For dot-atom@dot-atom with printable characters username is the text before the @ and domain the text behind it (without characters that count as white space, which such a text can have)."
    source := "Lib/email/headerregistry.py:12-56", status := .proven
    prop := ``Email.AddrInitLawHere, thm := some ``Email.addrInitLawHere
    notes := "get_addr_spec, local_part and domain have their own entries; which other texts get_addr_spec takes, and what an exception of the two properties would do, is there and in the body. Limit: each argument is a text or None. Wrong functions refuted in Lean: ai_wrong1 to 5 (no test without addr_spec; addr_spec preferred to a username; an empty username as given; text behind the address dropped; no domain needed). Compared with CPython 3.15.2 by difftest/textlibs_email_hv.py." },
  { id := "textlibs-email-address-value-parser-law", pyFile := "Lib/email/headerregistry.py", pyFns := ["AddressHeader.value_parser"]
    statement := "AddressHeader.value_parser(v) for every text v is the tree of get_address_list, or its exception; the assertion never fails, since get_address_list leaves no text. For a list of elements with commas the tree has the tokens of each element and a token for each comma, with one defect for each element that is empty, has no content, or is no address; an exception of an element leaves the function."
    source := "Lib/email/headerregistry.py:329-333", status := .proven
    prop := ``Email.ValueParserLawHere, thm := some ``Email.valueParserLawHere
    notes := "The elements are those of the entry of get_address_list. Limit: v is a text. Wrong functions refuted in Lean: vp_wrong1 to 3 (a list with an empty element refused; no defect for it; the commas left out). Compared with CPython 3.15.2 by difftest/textlibs_email_hv.py." },
  { id := "textlibs-email-extend-docstrings-law", pyFile := "Lib/email/_policybase.py", pyFns := ["_extend_docstrings", "_append_doc"]
    statement := "_extend_docstrings(cls) for actual docstrings: only those that begin with + change. That of the class is made of the docstring of its first base without its last line, a line end, and its own lines after the first. That of an attribute is made in the same way from the first class, in the order of the bases and of their mros, that has the name with a docstring that is not empty. A class on the way that does not have the name is an AttributeError, even if a later one has it; if no class has a docstring, the text with the + stays. A text with + without a second line is an IndexError; a first base without a docstring is an AttributeError. The class comes first, then the attributes in the order of its dict; what was done before an error stays. The outcome exists for every class and is the only one."
    source := "Lib/email/_policybase.py:103-118", status := .proven
    prop := ``Em.Dx.ExtendLawHere, thm := some ``Em.Dx.extendLawHere
    notes := "The specification has relations for the joined text, for one attribute and for the row of attributes, and extend_only shows that they fix the result. Limits: docstrings are texts or None, each attribute with a + is an object of its own whose __doc__ can be set, and bases have the usual mro(). Wrong functions refuted in Lean: dx_wrong1 to 5 (a class without the name passed over; only the first class asked; the docstring of the base cut at its first line end; the + removed without a docstring; no error for one line). Compared with CPython 3.15.2 by difftest/textlibs_email_parts.py." }
]

end PyLean.TextLibs

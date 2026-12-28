# Missing limits (entry: sentence to add)
- dom-clone-document: "The internalSubset of the copy's DocumentType is None, whatever d has." Observed on 3.15.2. Also unsaid: ID-ness of attributes is not copied; links below the direct children are only in dom-clone.
- textlibs-email-parsegen: "Deep nesting raises RecursionError in CPython; the model has no such limit."
- textlibs-email-fold-tree: the limit on address lists speaks only of characters that are not ASCII. Add: "For a long ASCII address list that has to be folded, too, only the steps are said."
# Rows and entries
- Document.cloneNode also names dom-copy-refused, whose pyFns do not have it: no credit from there.
- _parsegen: only the three header tests are missing. The grammar (nested multiparts, missing boundaries, preamble, epilogue, message/*, delivery-status, digests, five defects) and "any feeds" (feedParse_eq) can stay.
- 3.15.2: a multipart with Content-Transfer-Encoding 7BIT, Binary or none has no defect; base64 has one.
# Not checked line by line
- Proofs in general; no Lean, audit or difftest was run. "Proven" is read from the registry and theorem names.
- parseHeaders (Em/Heads.lean); a2bB64, b2a64Core, encodeT; setParam and delParam; getValue and getQuotedString; most of the urllib model.
- The end of tailPart (comments, giving up); the proofs of FoldText, FoldPar, FoldMp. The rest of refoldWith, refoldWithout, foldAsEw and the RFC 2231 sections were read once against the source.
# Patterns
- A law over an arbitrary function hides tests that the body itself makes. Only results of callees may be parameters.
- If the difftest computes an input flag with the source's own expression, it does not test that expression.
- A copy law must list the fields that the copy loses, not only those that it keeps.

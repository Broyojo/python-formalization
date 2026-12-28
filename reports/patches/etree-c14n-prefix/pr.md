# gh-XXXXXX: Fix namespace prefixes in ElementTree.canonicalize()

- An attribute with a namespace now always gets a prefix, because the default namespace does not apply to attributes.
- A prefix is only used where the input has not declared it again with another URI.
- The declarations of an element are dropped at its end, so that they do not apply to its next sibling.
- The end tag repeats the name of the start tag instead of looking up the prefix a second time.
- An element in *qname_aware_tags* without text is written with its start tag.

If the input has several usable prefixes for an element, the innermost one is written, since the parser does not say which one was used.

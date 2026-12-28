# gh-XXXXXX: Fix renaming several attributes to names without a namespace in minidom

Attributes that `Document.renameNode()` renamed to a name without a namespace all had the key `(None, None)` in the namespace dictionary of their element, so renaming a second one removed the first. The key now uses the name of the attribute if it has no `localName`.

`localName` is still `None` after such a rename, as the existing tests expect. `getAttributeNodeNS(None, name)` now finds these attributes.

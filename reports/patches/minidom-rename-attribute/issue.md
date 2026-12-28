<!-- title: minidom: renameNode() of an attribute removes another attribute that was renamed before -->
### Bug report

```python
from xml.dom.minidom import parseString

doc = parseString('<r a="1" b="2"/>')
elem = doc.documentElement
doc.renameNode(elem.getAttributeNode('a'), None, 'x')
doc.renameNode(elem.getAttributeNode('b'), None, 'y')
print(elem.toxml())    # <r y="2"/>
```

Expected: `<r x="1" y="2"/>`. The attribute `x` is lost without an exception.

`renameNode()` sets `localName` to `None` if there is no namespace. An element also keeps its attributes in a dictionary under `(namespaceURI, localName)`, so every attribute renamed this way has the key `(None, None)`. `setAttributeNode()` then takes the first one for an older attribute with the same name and removes it.

This is not gh-159637, which was about names with a prefix.

### CPython versions tested on:

3.14, 3.15, CPython main branch

### Operating systems tested on:

Linux

---
Found while building a Lean 4 model of CPython (https://broyojo.com/python-formalization/). AI tools (Claude) helped investigate the findings and prepare this report. The examples were rerun on CPython 3.15.2 and main. Record: [textlibs-minidom-renamenode-drops-attribute](https://github.com/Broyojo/python-formalization/blob/main/bugs/textlibs-minidom-renamenode-drops-attribute.yaml)

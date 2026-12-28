<!-- title: xml.etree: canonicalize() writes wrong or malformed XML when a namespace has two prefixes -->
### Bug report

```python
import xml.etree.ElementTree as ET

# 1. The attribute loses its namespace.
print(ET.canonicalize('<a xmlns="u" xmlns:p="u" p:k="1"/>'))
# <a xmlns="u" k="1"></a>

# 2. The output is not well-formed.
print(ET.canonicalize('<a xmlns="u" xmlns:p="u" k="1" p:k="2"/>'))
# <a xmlns="u" k="1" k="2"></a>
```

Expected: the same documents, with `p:k`. For the first one, `ET.fromstring()` gives the attribute `{u}k` before and `k` after.

`C14NWriterTarget._qname()` takes any declaration of the namespace. It does not check that the default namespace does not apply to attributes, or that the prefix is declared again further in. The declarations of an element are also kept for its next sibling.

A related problem in the same class: an element in *qname_aware_tags* that has no text loses its start tag.

```python
print(ET.canonicalize('<a><q/></a>', qname_aware_tags={'q'}))
# <a></q></a>
```

### CPython versions tested on:

3.14, 3.15, CPython main branch

### Operating systems tested on:

Linux

---
Found while building a Lean 4 model of CPython (https://broyojo.com/python-formalization/). AI tools (Claude) helped investigate the findings and prepare this report. The examples were rerun on CPython 3.15.2 and main. Record: [textlibs-c14n-prefix-twice](https://github.com/Broyojo/python-formalization/blob/main/bugs/textlibs-c14n-prefix-twice.yaml)

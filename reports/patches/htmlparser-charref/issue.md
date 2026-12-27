<!-- title: HTMLParser(convert_charrefs=False) loses the rest of the document after "&#169A" -->
### Bug report

With `convert_charrefs=False`, a decimal character reference that has no semicolon and is followed by a letter a-f or A-F takes the rest of the document with it:

```python
from html.parser import HTMLParser

class Parser(HTMLParser):
    def handle_starttag(self, tag, attrs):
        print("start", tag)
    def handle_endtag(self, tag):
        print("end", tag)
    def handle_data(self, data):
        print("data", repr(data))
    def handle_charref(self, name):
        print("charref", repr(name))

parser = Parser(convert_charrefs=False)
parser.feed("<p>&#169ACME</p><b>more</b>")
print("close()")
parser.close()
```

Actual:

```
start p
close()
charref '169ACME</p><b>more</b>'
```

Expected, and what you get for `&#169XYZ` with the other letters:

```
start p
charref '169'
data 'ACME'
end p
start b
data 'more'
end b
close()
```

The `charref` regex requires a character other than `[0-9a-fA-F]` after the number, for decimal references too. In the [HTML standard](https://html.spec.whatwg.org/multipage/parsing.html#decimal-character-reference-state) a decimal reference ends at the first character that is not a digit, and `convert_charrefs=True` already works that way.

Beautiful Soup uses `convert_charrefs=False`, so with its `html.parser` backend the tags after such a reference become text:

```python
>>> BeautifulSoup("<p>&#169ACME</p><b>more</b><a href='x'>link</a>", "html.parser").find("a") is None
True
```

This only happens without the semicolon and before one of these letters, so it should be uncommon.

### CPython versions tested on:

3.14, 3.15, CPython main branch

### Operating systems tested on:

Linux

---
Found while building a Lean 4 model of CPython (https://broyojo.com/python-formalization/). AI tools (Claude) helped investigate the findings and prepare this report. The examples were rerun on CPython 3.15.2 and main. Record: [textlibs-html-parser-charref-letter](https://github.com/Broyojo/python-formalization/blob/main/bugs/textlibs-html-parser-charref-letter.yaml)

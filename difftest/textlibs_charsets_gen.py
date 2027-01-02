"""Writes lean/PyLean/TextLibs/Chs/Table*.lean from the table encodings of Lib/encodings.

    python3 difftest/textlibs_charsets_gen.py <Lib/encodings of CPython 3.15.2>

Each file is read, not imported: decoding_table is the str of the source, and encoding_map the pairs of its dict display in their
order, where the file encodes with it. The entries with the lines of each function are written too.
"""

import ast
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent.parent / "lean" / "PyLean" / "TextLibs" / "Chs"
PER_FILE = 6
FNS = ["Codec.encode", "Codec.decode", "IncrementalEncoder.encode", "IncrementalDecoder.decode", "getregentry"]


def load(path):
    src = path.read_text(encoding="utf-8")
    d = {"mod": path.stem, "map": None, "lines": {}}
    for n in ast.parse(src).body:
        if isinstance(n, ast.Assign):
            k = n.targets[0].id
            if k == "decoding_table":
                d["dec"], d["table"] = [ord(c) for c in n.value.value], (n.lineno, n.end_lineno)
            elif k == "encoding_map":
                d["map"], d["maplines"] = [(a.value, b.value) for a, b in zip(n.value.keys, n.value.values)], (n.lineno, n.end_lineno)
            elif k == "encoding_table":
                assert ast.unparse(n.value) == "codecs.charmap_build(decoding_table)", path
                d["built"] = n.lineno
        elif isinstance(n, ast.ClassDef):
            for f in n.body:
                if isinstance(f, ast.FunctionDef):
                    d["lines"][f"{n.name}.{f.name}"] = f.lineno, f.end_lineno, ast.unparse(f.body[0])
        elif isinstance(n, ast.FunctionDef):
            d["lines"][n.name] = n.lineno, n.end_lineno, ""
            kw = {k.arg: ast.unparse(k.value) for k in n.body[0].value.keywords}
            d["name"] = ast.literal_eval(kw["name"])
            d["readerFirst"] = list(kw).index("streamreader") < list(kw).index("streamwriter")
            assert [kw[k] for k in ("encode", "decode", "incrementalencoder", "incrementaldecoder", "streamreader", "streamwriter")] == [
                "Codec().encode", "Codec().decode", "IncrementalEncoder", "IncrementalDecoder", "StreamReader", "StreamWriter"] and len(kw) == 7
    enc = "encoding_map" if d["map"] else "encoding_table"
    for f, body in zip(FNS, [f"return codecs.charmap_encode(input, errors, {enc})", "return codecs.charmap_decode(input, errors, decoding_table)",
                             f"return codecs.charmap_encode(input, self.errors, {enc})[0]", "return codecs.charmap_decode(input, self.errors, decoding_table)[0]"]):
        assert d["lines"][f][2] == body, (path, f, d["lines"][f])
    assert sorted(d["lines"]) == sorted(FNS) and len(d["dec"]) == 256
    last = {c: b for b, c in enumerate(d["dec"]) if c != 0xFFFE}
    d["bare"] = [b for b, c in enumerate(d["dec"]) if c == 0xFFFE]
    d["hidden"] = [(b, last[c]) for b, c in enumerate(d["dec"]) if c != 0xFFFE and last[c] != b]
    return d


def rows(items, n, f):
    return ",\n    ".join(", ".join(map(f, items[i:i + n])) for i in range(0, len(items), n))


def runs(bs):
    out = []
    for b in bs:
        if out and out[-1][1] == b - 1:
            out[-1][1] = b
        else:
            out.append([b, b])
    return ", ".join(f"0x{a:02x}" if a == b else f"0x{a:02x}-0x{b:02x}" for a, b in out)


def esc(s):
    return s.replace("\\", "\\\\").replace('"', '\\"')


def lean(d):
    m = d["mod"]
    enc = "" if d["map"] is None else f"\n  enc := some [\n    {rows(d['map'], 8, lambda p: f'({p[0]:#x}, {p[1]:#x})')}]"
    first = "" if d["readerFirst"] else "\n  readerFirst := false"
    return f"""/-- {m}.py:{d['table'][0]}-{d['table'][1]}{f", and encoding_map, :{d['maplines'][0]}-{d['maplines'][1]}" if d['map'] else ''} -/
def {m} : File where
  name := "{d['name']}"{first}
  dec := [
    {rows(d['dec'], 16, lambda c: f'{c:#x}')}]{enc}
def {m}_Row : Prop := Row {m} [{', '.join(map(str, d['bare']))}] [{', '.join(f'({a}, {b})' for a, b in d['hidden'])}]
theorem {m}_row : {m}_Row := row _ _ _ (by decide +kernel)
"""


def entry(d):
    m, L = d["mod"], d["lines"]
    at = lambda f: f":{L[f][0]}-{L[f][1]}"
    enc = "encoding_map" if d["map"] else "encoding_table"
    say = [f"The table T is decoding_table of {m}.py, in Lean {m}.dec (Chs/{d['leanfile']}.lean). Codec.encode(input, errors='strict'), Codec.decode(input, errors='strict'), IncrementalEncoder.encode(input, final=False) and IncrementalDecoder.decode(input, final=False) follow the rule below with T."]
    say.append(f"Bytes without a character in T: {runs(d['bare']) or 'none'}{f' ({len(d['bare'])})' if d['bare'] else ''}.")
    if d["hidden"]:
        say.append("Characters that stand at two or more bytes, of which encoding gives the last: " + ", ".join(f"0x{a:02x} comes back as 0x{b:02x}" for a, b in d["hidden"]) + "; every other byte with a character comes back as itself.")
    else:
        say.append("No character stands at two bytes, so that every byte with a character comes back as itself.")
    if d["map"]:
        say.append("encode() uses the dict encoding_map of the file, and this says of every character the same as T.")
    order = "streamreader=StreamReader, streamwriter=StreamWriter" if d["readerFirst"] else "streamwriter=StreamWriter, streamreader=StreamReader"
    say.append(f"getregentry(): codecs.CodecInfo(name='{d['name']}', encode=Codec().encode, decode=Codec().decode, incrementalencoder=IncrementalEncoder, incrementaldecoder=IncrementalDecoder, {order}), with two new objects Codec() and the classes of this file.")
    return f"""  {{ id := "charset-{m.replace('_', '-')}", pyFile := "Lib/encodings/{m}.py", pyFns := [{', '.join(f'"{f}"' for f in FNS)}]
    statement := "{esc(' '.join(say))}" ++ chsRule
    source := "Lib/encodings/{m}.py{at('Codec.encode')}, {at('Codec.decode')}, {at('IncrementalEncoder.encode')}, {at('IncrementalDecoder.decode')}, {at('getregentry')}, T :{d['table'][0]}-{d['table'][1]}, {enc} :{d['maplines'][0] if d['map'] else d['built']}{'-%d' % d['maplines'][1] if d['map'] else ''}", status := .proven, prop := ``Chs.{m}_Row, thm := some ``Chs.{m}_row
    notes := chsShared ++ chsFrame ++ chsTried }}"""


def main():
    src = Path(sys.argv[1])
    ds = [load(p) for p in sorted(src.glob("*.py")) if "charmap_decode" in p.read_text(encoding="utf-8") and p.stem != "charmap"]
    groups = [ds[i:i + PER_FILE] for i in range(0, len(ds), PER_FILE)]
    for i, g in enumerate(groups):
        for d in g:
            d["leanfile"] = f"Table{i + 1}"
        (HERE / f"Table{i + 1}.lean").write_text(f"import PyLean.TextLibs.Chs.Row\n\n/-! Tables of Lib/encodings (CPython 3.15.2), written by difftest/textlibs_charsets_gen.py: {', '.join(d['mod'] for d in g)}. 0xfffe is a byte without a character. -/\n\nnamespace PyLean.TextLibs.Chs\n\n" + "\n".join(map(lean, g)) + "\nend PyLean.TextLibs.Chs\n", encoding="utf-8")
    (HERE / "Tables.lean").write_text("".join(f"import PyLean.TextLibs.Chs.Table{i + 1}\n" for i in range(len(groups))) + "\n/-! All table encodings, for the difftest; written by difftest/textlibs_charsets_gen.py. -/\n\nnamespace PyLean.TextLibs.Chs\n\ndef tables : List (String × File) := [\n  " + ",\n  ".join(f'("{d["mod"]}", {d["mod"]})' for d in ds) + "]\n\nend PyLean.TextLibs.Chs\n")
    (HERE / "TableEntries.lean").write_text("import PyLean.TextLibs.Chs.Tables\nimport PyLean.TextLibs.Chs.Frame\n\n/-! The entries of the table encodings, one for each file; written by difftest/textlibs_charsets_gen.py. -/\n\nnamespace PyLean.TextLibs\nopen PyLean.Registry\n\ndef chsTableEntries : List Entry := [\n" + ",\n".join(map(entry, ds)) + "\n]\nend PyLean.TextLibs\n")
    print(len(ds), "files", len(groups), "groups")


if __name__ == "__main__":
    main()

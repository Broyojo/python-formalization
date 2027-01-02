# rev35T: 70 table encodings, 350 rows, all FAITHFUL

HOLLOW: none.

Data (check.py, own parser, source read with ast, nothing imported):
- 70 files x 256 bytes = 17,920 table positions equal; 336 bytes without a character in 23 files; 59 hidden bytes in 4 files; 18 files encode with a dict encoding_map (4,590 pairs equal, 26 repeated keys, all in mac_arabic; the last wins). The dict and T agree for every character. decoding_map of the same 18 files agrees with decoding_table (it is not used by any function).
- 52 files use charmap_build; on 3.15.2 all 52 are an EncodingMap (trie), none the dict that charmap_build can fall back to.
- Bodies, argument defaults, CodecInfo keywords and their order (hp_roman8 alone names the writer first), names, line citations, and each per-file English claim: no difference. The checker was tried on a changed character, two swapped tables and a changed sentence; it reported each.
Behaviour (samp.py on 3.15.2): an oracle written from the English rule, 98,000 calls over all 70 files, 8 standard handlers, scripted handlers and a missing one: no difference, also in encoding, object, start, end, reason and in what the handler sees. Input and errors kinds by hand on cp1252.

Notes, not HOLLOW:
1. Missing limit: a handler that changes exc.object of an *encoding* error. C uses one exception object for the whole call and sets only start, end and reason again, so the next error has the changed object. cp1252 '\u4e00A\u4e00', first call sets e.object='\u4e01Zyz', second raises e: "can't encode character '\x79' in position 2". The rule says UnicodeEncodeError('charmap', input, p, q, ...) and the frame names only the exchange for decoding. CodecCallback.lean names it as not modelled; one sentence in chsFrame (and chpFrame) would mend it. The same holds for exc.encoding changed by a handler, both ways.
2. Each law is over the table constant that the mirror also uses: what ties a row to its file is that the constant equals the source. That is checked here and by the difftest sweep, not by the theorem.
3. "no method changes self" is not a conjunct (the mirror gives no state back); it is true, and the difftest asserts it.
4. coverage/registry.tsv does not have the charset-* ids yet (regenerate).

Possible CPython bugs: none found.
Not checked: lake build, Audit and difftests were not run; the theorems of UnicodeObj (CodecCharmap*Thm, CharmapBuild) were used as proven, their models read against the C only where these rows go; MemoryError; no comparison with main.

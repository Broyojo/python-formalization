# Pattern scan, 2026-12-28. 914 rows judged: 599 PASS, 73 IDS, 242 FAIL (verdicts.tsv)

Rows by directory (PASS/IDS/FAIL): Grammar 122/0/71, Lib 143/10/81, Modules 130/28/61, Objects 183/35/27, Python 17/0/1, Parser 4/0/1.
"Hits" are rows with status modelled. The judged rows of a pattern were chosen best first, so the rates are not rates of the pattern.

| pattern | hits | judged | IDS | FAIL |
|---|---|---|---|---|
| 1 only round trips / inverse / wf | 75 | 75 | 13 | 9 |
| 2 no mirror named or cited like the row | 361 | 163 | 7 | 21 |
| 3 success never stated | 1,116 raw; 86 with a mirror of like name | those 86 read, only faults and near faults recorded | 9 | 8 |
| 4, 5 grammar rules (gather, missing ':') | 276 | 193 | 0 | 71 |
| 6 proven entry lists the row, row lacks the id | 1,137 | 91 | 39 | 4 |
| 7 mirror only on the right side | 176 | about 120 read, the rest recorded under other patterns | 5 | 36 (kind opaque) |
| 8 twins sharing one definition | 74 definitions | all read | ISO week and Delta.toUs only | 0 |
| 9 narrow hypothesis without the other case | 1,963 raw, 270 narrow | 142 | 13 | 17 |
| 10 (new) theorem proven but in no entry | 49 mentions in notes of 38 entries | all rows of zipimport, pkgutil, _pyio, ceval, tokenize | 0 | 24 |

Pattern 10 is new and the cheapest to mend: the notes of an entry say "Second property X / x_proven" or "Also X", but registry
has only the entry's `prop`. The theorem exists; it only needs its own entry. unreg3.py lists 210 proven theorems that no
registered proposition reaches; most are superseded, the 24 rows are not.

Families, one mending statement each (rows):
1. operator, C and Python: a table row -> slot/op, `f = binaryOp slot name` (61). The weakest family: the dispatch statement
   holds for every slot, none says which slot a function uses. Decide first whether this counts as a fault.
2. Grammar rules with success clauses only: restate with AltsAre/PlainSpec of Peg/Rules/Spec.lean, which gives the
   failures and the order of alternatives (about 64 of 71; 45 `partial`, 16 to 19 last alternative missing).
3. zipimport.py: register the proven theorems of ZipProps, ZipImpProps, ZipCodeProps (16).
4. _struct.c complex rows: pack/unpack against the float rows, both byte orders (10).
5. binascii a2b_uu, b2a_uu, a2b_qp, hexlify family: value or refusal for every input (7).
6. _pyio.py: register ReadMoreSpec, FlushLoopSpec, MixSeekSpec, TruncateWSpec (4).
7. queue.py: qsize and _qsize = length, put refused at maxsize (4).
8. unicode interning wrappers: result and state for every str (4).
9. _csv.c join_append, writerow: `exists r, ... = .ok r` (6 with the reader rows).
10. ipaddress networks: netLt, netEq written out (3). Three main functions: the declared options (3). PyBytesWriter: success (3).
Largest single rows: float.fromhex (the parser is in no proven statement), zipimport._read_directory, array.byteswap (the identity passes).

Left unjudged, with a guess of the faults:
- omit.pkl: 1,046 rows of pattern 6. A script can add the omitted proven ids to all of them; about 200 to 250 need it.
- 83 grammar rules, low risk (2 to 5). 198 rows of pattern 2, mostly `Only`/`Exact` schemes (5 to 10).
- Pattern 3 where the mirror has another name, about 700 raw hits (10 to 30). Pattern 9, about 130 narrow rows (10 to 15).
- p10.txt: 274 rows with a helper of the body that no statement unfolds; about 95 read. The rest are mostly constants of
  messages (text only on the right side), not counted as faults here (5 to 15 real ones).
- Rows that no pattern reaches: unknown; the sample rate of 5.6% says 370 faults in the scanned files.
Estimate after this: 100 to 200 FAIL and 200 to 250 IDS remain. A guess, not a measurement; a new random sample would tell.

Method: most PASS verdicts rest on the full proposition and the mirror; 117 PASS rows were written in one batch by entry, after
reading the entry's proposition, not row by row against the C source. Nothing was run. Scripts are in this directory.

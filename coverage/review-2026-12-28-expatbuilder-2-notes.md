# Review M: the 46 rows of expatbuilder (17 withdrawn, 29 new): 38 FAITHFUL, 8 HOLLOW

## Limits that the English lacks
- xb-document: "namespaces is True by default in parseString of the module." (asked for in the last review too; that row is not one of these 46)
- xb-document: "What start_element_handler does with a filter is not said here." (better: state it, see the HOLLOW row)
- xb-filter-elements: "The parent c is an Element: elements at the top of a fragment are outside." The propositions ask (nd c).ty = 1, the English says only "below c".
- xb-make: "The options are compared by value; that the builder keeps the object itself, and reads it only in getParser, is in the difftest." The English says "the object given". On 3.15.2 a change of options.comments after the constructor counts.
- xb-parser: "The other arguments of ParserCreate (encoding, intern) are not said."
- xb-file: "The file is opened as 'rb'; namespaces is True by default; only a str is a name, a Path is taken for a file object." The first two are to be stated (HOLLOW rows).
- xb-file: the state after a read that raises: only the document is said, not that the parser stays.
- xb-file-subset: "16 KiB" is in the English, the proposition has buffers of any size.
- xb-fragment: the same two sentences as xb-file for parseFragment and parseFragmentString; "options is None by default".
- xb-subset, xb-subset-file: "parseString and parseFile of the extractor return None." The model's result has no value.
- xb-file, xb-fragment: that the file is closed after the parse, and not before it, is only the order in the list of effects.

## Stale citations in Lean comments (ExpatFrag.lean)
- subStep: crutches cited as :501-508, :521-530; they are at :516-523, :528-538. The comment names xb-ns-no-startcontainer; the entry is xb-filter-start-ns.
- identOf: :626-638 is :626-635; template: :639-640 is :637.

## The questions of the brief
- Skipper without a law for whole documents: not needed for its two rows. Each handler is an equation for any handlers below, and Walk joins them. What is missing is the link one step before: that the start tag asks the filter (ExpatBuilder.start_element_handler).
- The four bugs: the rows still say what 3.15.2 does (Opt.used; the split by RootIn; subStep; RefLaw for any calls, an XML declaration too).
- Internal subset with a parameter entity that is used: run on 3.15.2, the text between the brackets as it stands. Agrees.

## Run on 3.15.2
Defaults, subset with %p;, an extractor used twice and after an error, FILTER_INTERRUPT in parseFile, ExpatError in parseFile, startContainer with attributes in place, FragmentBuilder with options, ExternalEntityParserCreate(None).

## Not checked line by line
- Proof scripts (no build, no audit: the gate does that); ExpatSub, ExpatElem, ExpatLaw; the wrong functions beyond their statements.
- Definitions from earlier rows, by docstring: Att, Good, Appended, Removed, Taken, Rest; the mirrors of minidom (setValue, putAttr, unlink, removeChild).
- The difftest: file, fragment and recording parts read, the rest only searched. bugs/*.yaml: read, reproducers not run.

## Patterns
- Arguments of calls into the outside (open, read, ExternalEntityParserCreate) and default arguments stand in the difftest as asserts, but not in the propositions: 5 of the 8.
- A new function got the gap that its sister had: parseFile without ParseEscape, as parseString last time.
- Options passed beside the state hide a constructor that loses them.
- Said well: _setup_subset, reset, the 4300 digits, Attr documents and xmlns="" are all mended.

## Easy bodies (16)
_intern; createParser (2); external_entity_ref_handler of ExpatBuilder; FilterVisibilityController.__init__; reset of FragmentBuilder, ExpatBuilderNS, FragmentBuilderNS; FragmentBuilder.parseFile and _getNSattrs; _initNamespaces; start_namespace_decl_handler; getSubset, install and start_element_handler of the extractor; makeBuilder.

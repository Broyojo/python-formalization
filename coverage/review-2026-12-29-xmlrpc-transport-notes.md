# revAP notes

## One mistake behind all 17 HOLLOW rows
`noOwn` (Xr/Values.lean:40) puts the name of the class of self into the AttributeError uncut. CPython cuts at 100 bytes.
Seen on 3.15.2: subclasses with a name of 150 letters give 100 (all functions below but those marked *read*).
Repair: `cut100` (Dt/Example.lean:145) in `noOwn`, plus a difftest class with a name above 100 bytes (non-ASCII too).
The difftest has only short class names, so it cannot see this.

## Counted rows with the same mistake (old, not made by this branch)
Lib/xmlrpc/client.py, a missing attribute of self, class name above 100 bytes:
- run: ProtocolError.__repr__, Fault.__repr__, DateTime.timetuple, __str__, __repr__; Binary.__str__; ExpatParser.feed;
  Marshaller.dump_nil; Unmarshaller.getmethodname, start, end, end_nil, end_int, end_array, end_value, end_base64,
  end_methodName; GzipDecodedResponse.close
- *read* only: DateTime.encode; Unmarshaller.end_boolean, end_double, end_bigdecimal, end_string, end_struct, end_dateTime,
  end_dispatch
- not touched: end_params, Unmarshaller.data, ExpatParser.close with no _parser (it is caught)
- ExpatParser.close without _target, GzipDecodedResponse.__init__: through the same helper; not run
- Xs/{Base,Dispatch,Handler,Servers}.lean name the helper too: for the reviewer of server.py.

## Counted rows after the changed definitions
None found that became wrong by them: V.truth is right now for () and bytearray(); I read the diffs of Out, Help, Walk, Marsh, Unm.
Ut and Pyd rows that use V.truth or `%` were not gone through one by one.

## Limits that the English lacks
- xmlrpc-transport: "dict() of what getheaders() gives is a call for everything but the lists of pairs."
- xmlrpc-transport: "The three numbers of the module errno do not change while e.errno is compared." CPython builds the tuple
  first, the law reads them one by one (seen with an __eq__ that changes errno).
- xmlrpc-transport: "A list of headers does not change while send_headers goes through it."
- xmlrpc-transport: "That the {} of get_host_info is new is not in the proposition."
- xmlrpc-transport: "str() of the ProtocolError is not said."
- xmlrpc-multicall: "Every other object as a key of a result dict is equal to no text" (xmlrpc-unmarshaller has it).

## Not checked line by line
Proofs (no Lean was run), the difftest generators beyond reading, the last lines of Xr/Diff.lean, Ut/Runner.lean outside
of what _printDurations uses, Os/Fwalk.lean. The difftest was not run.

## Checked on 3.15.2 (all agree with the model)
Texts of unpacking, +, `**` of a non-mapping, a second context, no text as key, `%` of (), of a pair and of namedtuples, the slice
by a text, `%.3f` of None and a text, Fault(**x), MultiCallIterator, dumps of ten kinds, ServerProxy with seven URLs and eleven
answers, credentials, make_comparable of five kinds.

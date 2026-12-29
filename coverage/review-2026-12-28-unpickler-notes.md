# Review of 73 rows of Modules/_pickle.c (20 pickler, 53 unpickler)

71 FAITHFUL, 2 HOLLOW. By reading; one short probe on 3.15.2. No Lean, no difftest, no lake.

## HOLLOW
- 1514 _Unpickler_ReadInto: n = 0 with unread bytes has no law. The mirror is right (seen: loads of b"C\x00." gives b'').
- 4854 pickler_get_optional_attr: `Classes` lists only classes before Pickler. Seen on 3.15.2: class P(Pickler, Mixin) with
  Mixin.__getattr__ is asked for dispatch_table and reducer_override. With Mixin.__getattribute__ it is not asked.
  `sameSlot`, OptionalAttrLaw, the English of cpickle-attrs and the test (`where` is P or its base B) all miss it.

## Sentences to add
- cpickle-attrs: "A __getattr__ of any class in the MRO counts, also of one behind Pickler; a __getattribute__ only if it comes before."
- cunpickle-read: "The bytes double in size until there are n" is wrong for a short first read of more than 1 MiB; that stands only in the notes. Move it into the statement.
- cunpickle-values: "The view of a read-only object is dropped at once, which releases its buffer and may run __release_buffer__; that is not stated."
- cunpickle-object: "Which function takes the input (_Unpickler_SetInputStream or _Unpickler_SetStringInput) is an argument of the laws of pickle.load and pickle.loads." Better: instantiate them.
- cpickle-save: "In save_reduce every save is save(self, x, 0)": its parameter `save` has no pers_save flag.
- cpickle-containers: the last single pair of a dict, with nothing left behind the place, is left out too; there the C loop takes no empty batch, so the reason given does not fit it.

## Changed tests
- One change of a set per case: only the real table after it is recorded. Two changes of one set are untested; no row claims a test of it.
- After an __init__ that failed at its last argument the object is not used. Written for Pickler and Unpickler; the laws leave it out.
- UnicodeDecodeError text: concerns BINUNICODE and numbers of GET that are not UTF-8. No row claims it; the limit is written.
- __sizeof__: still compared in pickle_cw_diff.py (after a dump) and pickle_umemo_diff.py. No row of the 53 rests on it.
- Replaced letters only keep the reduced loop from opcodes that it lacks. Hides nothing.
- Second Unpickler.__init__: law says memo_len is kept and the places in the buffer stay; true. Marks, frames and unread data around it are a written limit.
- save_set without end: the law makes no claim there (a batch is not empty), and the limit names the bug record.

## Leads (not developed)
- A short first read of more than 1 MiB leaves a part of the new bytes object unwritten.
- After a failed getbuffer or a second __init__ the old places in the buffer stay.
- An unpickler whose __init__ failed at buffers has a file but no stack.
- batch_dict_exact_impl does not check the answer of PyDict_Next for the last single pair.

## Not checked line by line
- Proofs; that entries are proven is taken from the registry and from `thm`.
- CU/CallsWrong.lean, the later halves of CU/ReadWrong.lean and CU/OpsWrong.lean, CW/Wrong.lean, SaveWrong.lean, GlobalWrong.lean: names and English only.
- The test drivers CW/Diff.lean and CU/*Diff.lean beyond what these rows use; the proofs in Twins.lean and Heap.lean.

## Patterns
- Size 0 and "nothing left" fall between conjuncts that ask 0 < n.
- A fact of the interpreter put into a parameter (which slot a class gets) has to be right about the MRO, not only about the case tested.

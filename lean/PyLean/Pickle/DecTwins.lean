import PyLean.Pickle.DecGlob

/-!
Per-opcode twin agreement of the unpicklers, `Modules/_pickle.c` against
`Lib/pickle.py`, from every pair of related states (`DR`: same input position,
stack, marks, memo, heap and protocol). Each conjunct says the C handler and the
Python handler, run from related states, either both raise, or C raises where
Python's state is already doomed to fail at end of input, or both succeed into
related states. Exception classes and messages are not compared here; the cases
where they differ are on record in pickle-loads-twins-exact.
-/

namespace PyLean.Pickle

def HandConstTwins : Prop :=
  HSim pyLoadNone cLoadNone ∧ HSim pyLoadTrue cLoadTrue ∧ HSim pyLoadFalse cLoadFalse ∧
  HSim pyLoadEmptyList cLoadEmptyList ∧ HSim pyLoadEmptyDict cLoadEmptyDict ∧
  HSim pyLoadEmptySet cLoadEmptySet ∧ HSim pyLoadProto cLoadProto ∧ HSim pyLoadMark cLoadMark

theorem handConstTwins_proven : HandConstTwins :=
  ⟨sim_none, sim_true, sim_false, sim_emptyList, sim_emptyDict, sim_emptySet, sim_proto, sim_mark⟩

def HandBinIntTwins : Prop :=
  HSim pyLoadBinint cLoadBinint ∧ HSim pyLoadBinint1 cLoadBinint1 ∧ HSim pyLoadBinint2 cLoadBinint2 ∧
  HSim pyLoadLong1 (cLoadCountedLong 1) ∧ HSim pyLoadLong4 (cLoadCountedLong 4)

theorem handBinIntTwins_proven : HandBinIntTwins :=
  ⟨sim_binint, sim_binint1, sim_binint2, sim_long1, sim_long4⟩

def HandTextTwins : Prop :=
  HSim pyLoadShortBinstring (cLoadCountedBinstring 1) ∧ HSim pyLoadBinstring (cLoadCountedBinstring 4) ∧
  HSim pyLoadShortBinunicode (cLoadCountedBinunicode 1) ∧ HSim pyLoadBinunicode (cLoadCountedBinunicode 4) ∧
  HSim pyLoadBinunicode8 (cLoadCountedBinunicode 8) ∧ HSim pyLoadUnicode cLoadUnicode ∧
  HSim pyLoadString cLoadString

theorem handTextTwins_proven : HandTextTwins :=
  ⟨sim_shortBinstring, sim_binstring, sim_shortBinunicode, sim_binunicode, sim_binunicode8, sim_unicode,
    sim_string⟩

def HandStackTwins : Prop :=
  HSim pyLoadPopMark cLoadPopMark ∧ HSim pyLoadPop cLoadPop ∧ HSim pyLoadDup cLoadDup ∧
  HSim pyLoadTuple cLoadTuple ∧ HSim pyLoadEmptyTuple (cLoadCountedTuple 0) ∧
  HSim pyLoadTuple1 (cLoadCountedTuple 1) ∧ HSim pyLoadTuple2 (cLoadCountedTuple 2) ∧
  HSim pyLoadTuple3 (cLoadCountedTuple 3) ∧ HSim pyLoadList cLoadList ∧ HSim pyLoadFrozenset cLoadFrozenset

theorem handStackTwins_proven : HandStackTwins :=
  ⟨sim_popMark, sim_loadPop, sim_dup, sim_tuple, sim_emptyTuple, sim_tuple1, sim_tuple2, sim_tuple3, sim_list,
    sim_frozenset⟩

def HandFillTwins : Prop :=
  HSim pyLoadAppend cLoadAppend ∧ HSim pyLoadAppends cLoadAppends ∧ HSim pyLoadSetitem cLoadSetitem ∧
  HSim pyLoadSetitems cLoadSetitems ∧ HSim pyLoadDict cLoadDict ∧ HSim pyLoadAdditems cLoadAdditems

theorem handFillTwins_proven : HandFillTwins :=
  ⟨sim_append, sim_appends, sim_setitem, sim_setitems, sim_dict, sim_additems⟩

/-- The memo opcodes. `BINPUT`/`LONG_BINPUT` are stated for keys C keeps in its
array (below 32, or at most twice `len(memo)`); the other keys are the
divergence of pickle-memoize-twins. -/
def HandMemoTwins : Prop :=
  HSim pyLoadBinget cLoadBinget ∧ HSim pyLoadLongBinget cLoadLongBinget ∧
  HSim pyLoadMemoize cLoadMemoize ∧
  (∀ p c, DR p c → (∀ i p1, pyRead1.run p = .ok (i, p1) → i < 32 ∨ i ≤ p.memo.length * 2) →
    DOut (fun _ _ => True) (cLoadBinput.run c) (pyLoadBinput.run p)) ∧
  (∀ p c, DR p c →
    (∀ b p1, (pyUnpack 4).run p = .ok (b, p1) → leNat b < 32 ∨ leNat b ≤ p.memo.length * 2) →
    DOut (fun _ _ => True) (cLoadLongBinput.run c) (pyLoadLongBinput.run p))

theorem handMemoTwins_proven : HandMemoTwins :=
  ⟨sim_binget, sim_longBinget, dsim_memoize, sim_binput, sim_longBinput⟩

def HandGlobTwins : Prop :=
  HSim pyLoadGlobal cLoadGlobal ∧ HSim pyLoadStackGlobal cLoadStackGlobal ∧ HSim pyLoadReduce cLoadReduce

theorem handGlobTwins_proven : HandGlobTwins := ⟨dsim_global, sim_stackGlobal, dsim_reduce⟩

/-- The readers over a `bytes` input, framed or not. -/
def ReaderTwins : Prop :=
  (∀ n, MSim (fun a b => a = b ∧ b.length = n) (pyRead n) (cRead n)) ∧
  MSim (· = ·) pyReadline cReadline

theorem readerTwins_proven : ReaderTwins := ⟨sim_read, sim_readline⟩

end PyLean.Pickle

import PyLean.Pickle.DecGlob

/-!
Per-opcode twin agreement of the unpicklers, `Modules/_pickle.c` against
`Lib/pickle.py`, from every pair of related states (`DR`: same input position,
stack, marks, memo, heap and protocol). Each conjunct says the C handler and the
Python handler, run from related states, either both succeed into related
states, or both raise with related classes (`ExcRel`: the same class, or C's
`UnpicklingError` for Python's raw `IndexError` of an empty stack, a missing
MARK or an odd item list), or C raises one of its read errors (`ReadErr`, input
ran out) where Python goes on with nothing left to read. Messages are not
compared. The families where the classes differ otherwise are refuted below.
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
  (∀ p c, DR p c → (∀ b p1, (pyUnpack 8).run p = .ok (b, p1) → leNat b ≤ ssizeMaxN) →
    DOut (fun _ _ => True) ((cLoadCountedBinunicode 8).run c) (pyLoadBinunicode8.run p)) ∧
  HSim pyLoadUnicode cLoadUnicode ∧ HSim pyLoadString cLoadString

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

/-- `SETITEMS` and `DICT` are stated for states where an odd item list fails in
Python only at its missing last value; the rest is `setitemsOddExact_refuted`
and `dictOddExact_refuted`. -/
def HandFillTwins : Prop :=
  HSim pyLoadAppend cLoadAppend ∧ HSim pyLoadAppends cLoadAppends ∧ HSim pyLoadSetitem cLoadSetitem ∧
  (∀ p c, DR p c → (∀ l m' r, p.metastack = (l :: m') :: r → p.stack.length % 2 = 1 →
      ∀ e, setitemsGo l p.heap p.stack.reverse = .error e → IErr e) →
    DOut (fun _ _ => True) (cLoadSetitems.run c) (pyLoadSetitems.run p)) ∧
  (∀ p c, DR p c → (∀ m r, p.metastack = m :: r → p.stack.length % 2 = 1 →
      ∀ e, dictBuild p.heap [] p.stack.reverse = .error e → IErr e) →
    DOut (fun _ _ => True) (cLoadDict.run c) (pyLoadDict.run p)) ∧
  HSim pyLoadAdditems cLoadAdditems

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

/-! ## Where the classes differ -/

/-- A Python state and the C state related to it, at the start of `inp`, with
the given stacks and heap. -/
def wP (inp : Bytes) (stack : List DV) (mt : List (List DV)) (heap : Heap) : PySt :=
  { inp := inp, stack := stack, metastack := mt, heap := heap }

def wC (inp : Bytes) (stack : List DV) (mt : List (List DV)) (heap : Heap) : CSt :=
  { inp := inp, inputLen := inp.length, stack := stack ++ mt.flatten, marks := marksOf mt, heap := heap }

theorem wDR (inp : Bytes) (stack : List DV) (mt : List (List DV)) (heap : Heap)
    (hs : inp.length ≤ ssizeMaxN) : DR (wP inp stack mt heap) (wC inp stack mt heap) :=
  ⟨rfl, (by unfold RR; exact ⟨rfl, rfl, rfl, Nat.zero_le _⟩), rfl, rfl, rfl, rfl, rfl,
    (fun _ h => by cases h), Nat.le_refl _, rfl, rfl, hs⟩

/-- Neither `ExcRel` nor `ReadErr` relates a `TypeError` to an `UnpicklingError`
or an `UnpicklingError` to an `OverflowError`. -/
theorem not_rel {ep ec : PyExc} (hc : ¬ ReadErr ec) (hr : ¬ ExcRel ep ec) :
    ¬ (ExcRel ep ec ∨ ReadErr ec) := fun h => h.elim hr hc

/-- `GLOBAL` handlers raise the same class (or the stated mapping) from related states whenever
both raise. -/
def GlobalExactClass : Prop :=
  ∀ p c, DR p c → ∀ ep ec, pyLoadGlobal.run p = .error ep → cLoadGlobal.run c = .error ec → ExcRel ep ec

/-- An empty module line (`GLOBAL` followed by `\n\n`, the stream `b'c\n\n.'`): C's `len < 2`
check raises `UnpicklingError('pickle data was truncated')` (`Modules/_pickle.c:6379-6380`);
Python decodes the empty module name and `find_class` raises `ValueError('Empty module name')`
from `__import__('')` (`Lib/pickle.py:1665-1667, :1717`). -/
theorem globalExactClass_refuted : ¬ GlobalExactClass := by
  intro hs
  have h := hs _ _ (wDR [10, 10] [] [] [] (by unfold ssizeMaxN; decide))
    (.valueError "Empty module name") truncated (by rfl) (by rfl)
  unfold ExcRel at h; simp [truncated, unpicklingError, PyExc.className] at h

/-- `BINUNICODE8` handlers raise the same class from related states. -/
def Binunicode8Exact : Prop := HSim pyLoadBinunicode8 (cLoadCountedBinunicode 8)

/-- A length of 2**63: `OverflowError` in C (`calc_binsize` returns -1,
`Modules/_pickle.c:6038-6043`), `UnpicklingError` in Python (`Lib/pickle.py:1503-1507`). -/
theorem binunicode8Exact_refuted : ¬ Binunicode8Exact := by
  intro hs
  have h := hs _ _ (wDR [0, 0, 0, 0, 0, 0, 0, 0x80] [] [] [] (by unfold ssizeMaxN; decide))
  have e1 : (cLoadCountedBinunicode 8).run (wC [0, 0, 0, 0, 0, 0, 0, 0x80] [] [] []) =
      .error (.overflowError s!"BINUNICODE exceeds system's maximum size of {ssizeMaxN} bytes") := by rfl
  have e2 : pyLoadBinunicode8.run (wP [0, 0, 0, 0, 0, 0, 0, 0x80] [] [] []) =
      .error (unpicklingError s!"BINUNICODE8 exceeds system's maximum size of {ssizeMaxN} bytes") := by rfl
  rw [e1, e2] at h
  exact not_rel (by unfold ReadErr truncated unpicklingError; simp) (by unfold ExcRel; simp [unpicklingError, PyExc.className]) h

/-- `DICT` handlers raise the same class, or the stated mapping, from related states. -/
def DictOddExact : Prop := HSim pyLoadDict cLoadDict

/-- MARK, [], None, None, DICT: Python builds `{[]: None, ...}` and raises
`TypeError` (unhashable list, `Lib/pickle.py:1611-1615`); C first checks the
count and raises `UnpicklingError` (`Modules/_pickle.c:6144-6147`). -/
theorem dictOddExact_refuted : ¬ DictOddExact := by
  intro hs
  have h := hs _ _ (wDR [] [.none, .none, .ref 0] [[]] [.list []] (by unfold ssizeMaxN; decide))
  have e1 : cLoadDict.run (wC [] [.none, .none, .ref 0] [[]] [.list []]) =
      .error (unpicklingError "odd number of items for DICT") := by rfl
  have e2 : ∃ m, pyLoadDict.run (wP [] [.none, .none, .ref 0] [[]] [.list []]) = .error (.typeError m) :=
    ⟨_, rfl⟩
  obtain ⟨m, e2⟩ := e2
  rw [e1, e2] at h
  exact not_rel (by unfold ReadErr truncated unpicklingError; simp) (by unfold ExcRel; simp [unpicklingError, PyExc.className]) h

/-- `SETITEMS` handlers raise the same class, or the stated mapping, from related states. -/
def SetitemsOddExact : Prop := HSim pyLoadSetitems cLoadSetitems

/-- {} MARK [] None None SETITEMS: Python sets `d[[]]` first and raises
`TypeError` (`Lib/pickle.py:1836-1840`); C checks the count first and raises
`UnpicklingError` (`Modules/_pickle.c:6887-6891`). -/
theorem setitemsOddExact_refuted : ¬ SetitemsOddExact := by
  intro hs
  have h := hs _ _ (wDR [] [.none, .none, .ref 1] [[.ref 0]] [.dict [], .list []] (by unfold ssizeMaxN; decide))
  have e1 : cLoadSetitems.run (wC [] [.none, .none, .ref 1] [[.ref 0]] [.dict [], .list []]) =
      .error (unpicklingError "odd number of items for SETITEMS") := by rfl
  have e2 : ∃ m, pyLoadSetitems.run (wP [] [.none, .none, .ref 1] [[.ref 0]] [.dict [], .list []]) =
      .error (.typeError m) := ⟨_, rfl⟩
  obtain ⟨m, e2⟩ := e2
  rw [e1, e2] at h
  exact not_rel (by unfold ReadErr truncated unpicklingError; simp) (by unfold ExcRel; simp [unpicklingError, PyExc.className]) h

/-- Where C stops with "pickle data was truncated", Python raises
`UnpicklingError` too. -/
def LoadsTruncClass : Prop :=
  ∀ data : Bytes, DataOnly data → clsOf (cLoads data) = "UnpicklingError" →
    clsOf (pyLoads data) = "UnpicklingError"

/-- `J\x01\x02`: C raises "pickle data was truncated", Python a bare
`struct.error` from `unpack('<i', ...)` (`Lib/pickle.py:1413-1414`). -/
theorem loadsTruncClass_refuted : ¬ LoadsTruncClass := by
  intro h
  have := h [oBININT, 1, 2] (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

end PyLean.Pickle

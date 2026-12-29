import PyLean.Registry
import PyLean.Pickle.CW.Heap

/-! Modules/_pickle.c, CPython 3.15.2: the entries of the C unpickler's memo. -/

namespace PyLean.Pickle.CW.UM
open PyLean.Registry

def StoreAll : Prop := ResizeLaw resize ∧ GetLaw get ∧ PutLaw put ∧ CleanupLaw cleanup
theorem storeAll_proven : StoreAll := ⟨resize_law, get_law, put_law, cleanup_law⟩
def StoreWrong : Prop := ¬ResizeLaw wRz1 ∧ ¬ResizeLaw wRz2 ∧ ¬ResizeLaw wRz3 ∧ ¬GetLaw wGt1 ∧ ¬GetLaw wGt2 ∧ ¬GetLaw wGt3 ∧ ¬GetLaw wGt4 ∧ ¬PutLaw wPt1 ∧ ¬PutLaw wPt2 ∧ ¬PutLaw wPt3 ∧ ¬PutLaw wPt4 ∧
  ¬CleanupLaw wCu1 ∧ ¬CleanupLaw wCu2 ∧ ¬CleanupLaw wCu3
theorem storeWrong_proven : StoreWrong := ⟨wRz1_no, wRz2_no, wRz3_no, wGt1_no, wGt2_no, wGt3_no, wGt4_no, wPt1_no, wPt2_no, wPt3_no, wPt4_no, wCu1_no, wCu2_no, wCu3_no⟩
def ProxyAll : Prop := ClearLaw clear ∧ CopyLaw copy ∧ ReduceLaw reduce ∧ GetMemoLaw getMemo ∧ SetMemoLaw setMemo ∧ SetMemoAtLaw setMemoAt ∧ GetAttrLaw @getattr ∧ SetAttrLaw @setattr
theorem proxyAll_proven : ProxyAll := ⟨clear_law, copy_law, reduce_law, getMemo_law, setMemo_law, setMemoAt_law, getattr_law, setattr_law⟩
def ProxyWrong : Prop := ¬ClearLaw wCl1 ∧ ¬ClearLaw wCl2 ∧ ¬ClearLaw wCl3 ∧ ¬ClearLaw wCl4 ∧ ¬CopyLaw wCy1 ∧ ¬CopyLaw wCy2 ∧ ¬CopyLaw wCy3 ∧ ¬ReduceLaw wRu1 ∧ ¬ReduceLaw wRu2 ∧ ¬ReduceLaw wRu3 ∧
  ¬GetMemoLaw wMp1 ∧ ¬GetMemoLaw wMp2 ∧ ¬GetMemoLaw wMp3 ∧ ¬SetMemoLaw wSt1 ∧ ¬SetMemoLaw wSt2 ∧ ¬SetMemoLaw wSt3 ∧ ¬SetMemoLaw wSt4 ∧ ¬SetMemoLaw wSt5 ∧ ¬SetMemoAtLaw wHu1 ∧ ¬SetMemoAtLaw wHu2 ∧ ¬SetMemoAtLaw wHu3 ∧ ¬SetMemoAtLaw wHu4 ∧ ¬SetMemoAtLaw wHu5 ∧ ¬SetMemoAtLaw wHu6 ∧
  ¬GetAttrLaw @wLg1 ∧ ¬GetAttrLaw @wLg2 ∧ ¬GetAttrLaw @wLg3 ∧ ¬SetAttrLaw @wLs1 ∧ ¬SetAttrLaw @wLs2 ∧ ¬SetAttrLaw @wLs3
theorem proxyWrong_proven : ProxyWrong := ⟨wCl1_no, wCl2_no, wCl3_no, wCl4_no, wCy1_no, wCy2_no, wCy3_no, wRu1_no, wRu2_no, wRu3_no, wMp1_no, wMp2_no, wMp3_no, wSt1_no, wSt2_no, wSt3_no, wSt4_no, wSt5_no, wHu1_no, wHu2_no, wHu3_no, wHu4_no, wHu5_no, wHu6_no,
  wLg1_no, wLg2_no, wLg3_no, wLs1_no, wLs2_no, wLs3_no⟩

def limits : String := "Limits: one thread; an object is its number; memory does not run out. An index 0 for a memo of size 0, which an assigned empty dict leaves, is left out of the law and of the test (python/cpython#162334)."
def test : String := "Direct test: difftest/pickle_umemo_diff.py --cases 20000, seeds 1 to 4: sequences of LONG_BINPUT, MEMOIZE, LONG_BINGET, copy, clear, __reduce__, assignments to memo and attribute accesses on three real _pickle.Unpickler objects; every answer, exception with its text, the size of each memo and its items in order compared."

def registry : List Entry := [
  { id := "cunpickle-memo", pyFile := "Modules/_pickle.c"
    pyFns := ["_Unpickler_ResizeMemoList", "_Unpickler_MemoGet", "_Unpickler_MemoPut", "_Unpickler_MemoCleanup"]
    statement := "The memo of the C unpickler: an array with memo_size places, the number memo_len, and a dict beside it. Put: an index beyond the array that is more than 2 * memo_len goes to the dict, and nothing else changes; every other index goes to the array, which first grows to 2 * index places if it is too short; memo_len counts one more only if the place was free. Get: the array, then the dict; what the dict has for an index that the array has room for by now moves to the array, and memo_len does not count it; UnpicklingError 'Memo value not found at index N' if neither has it, and then nothing changes. ResizeMemoList: more places with nothing in them, all else as before. MemoCleanup: the array is replaced; size, count and dict stay."
    source := "Modules/_pickle.c:1641-1765", status := .proven, prop := ``StoreAll, thm := some ``storeAll_proven
    notes := s!"The error text is stated for indices below 2**63, the largest that an opcode or a key can give. The unpickler has run __init__; before it there is no array. MemoCleanup also drops the references of the old array, which is not modelled. {limits} {test}" },
  { id := "cunpickle-memo-wrong", pyFile := "Modules/_pickle.c"
    pyFns := ["_Unpickler_ResizeMemoList", "_Unpickler_MemoGet", "_Unpickler_MemoPut", "_Unpickler_MemoCleanup"]
    statement := "14 wrong functions do not have the laws of cunpickle-memo. ResizeMemoList: one place fewer; the old objects lost; memo_size as before. MemoGet: the dict not looked at; what is found there not moved; an object for a missing index; what moves counted. MemoPut: everything to the array; everything beyond the array to the dict; an object counted again; index + 1 places. MemoCleanup: the old array kept; the dict dropped; the count 0."
    source := "Modules/_pickle.c:1641-1765", status := .proven, prop := ``StoreWrong, thm := some ``storeWrong_proven, notes := "Pickle/CW/UMemoWrong.lean." },
  { id := "cunpickle-memo-proxy", pyFile := "Modules/_pickle.c"
    pyFns := ["_pickle_UnpicklerMemoProxy_clear_impl", "_pickle_UnpicklerMemoProxy_copy_impl", "_pickle_UnpicklerMemoProxy___reduce___impl", "Unpickler_get_memo", "Unpickler_set_memo", "Unpickler_getattr", "Unpickler_setattr"]
    statement := "Unpickler.memo is a proxy of this unpickler. clear(): nothing at any index, also not in the dict beside the array, the count 0, the same size; all other unpicklers as before. copy(): a new dict from index to object by rising indices, of the array only: what is in the dict beside it is not there. __reduce__(): (dict, (that dict,)). The setter, from a proxy: a new array, a copy at another address, with the same objects, so that what is stored in one of the two arrays later is not seen in the other, while count and dict stay those of this unpickler. From a dict: the items go into the old memo one by one; TypeError 'memo key must be integers', OverflowError for a key outside Py_ssize_t and ValueError 'memo key must be positive integers.' for a negative one end it, and the items before stay in the old memo; if none raises, the old array is dropped and the new one has as many places as the dict has items, all of them empty. So copy() is empty after memo = {0: 'a'}; only the count, and the items that went to the dict beside the array, are left. The memos of all other unpicklers stay. Any other object: TypeError with the name of its type cut after 200 bytes; a deletion: TypeError. __getattribute__ and __setattr__: an assigned persistent_load is kept in the unpickler and is the answer for that name, its deletion never raises, and all else goes the generic way."
    source := "Modules/_pickle.c:7724-7801, :7873-7984", status := .proven, prop := ``ProxyAll, thm := some ``proxyAll_proven
    notes := s!"That an assigned dict is lost is what the C code does, against Lib/pickle.py, where memo is a plain dict; it is known as python/cpython#111066. The body of Unpickler_get_memo only makes the proxy. The setter is stated for any function in place of _Unpickler_MemoPut that leaves an array of memo_size places. The unpicklers have run __init__. A proxy belongs to an object: type(u.memo)() is not covered. {limits} {test}" },
  { id := "cunpickle-memo-proxy-wrong", pyFile := "Modules/_pickle.c"
    pyFns := ["_pickle_UnpicklerMemoProxy_clear_impl", "_pickle_UnpicklerMemoProxy_copy_impl", "_pickle_UnpicklerMemoProxy___reduce___impl", "Unpickler_get_memo", "Unpickler_set_memo", "Unpickler_getattr", "Unpickler_setattr"]
    statement := "30 wrong functions do not have the laws of cunpickle-memo-proxy. clear: the dict kept; the count kept; all memos cleared; 32 places again. copy: with the items of the dict; indices from 1; an end at the first free place. __reduce__: another type; no argument; an empty dict. memo: always the proxy of one unpickler; that of another one; the address in 8 bits. The setter: the items of a dict in the new memo; the old memo unchanged after an exception; count and dict taken from the proxy's unpickler; the name of the type not cut; negative keys passed over; the address of the other unpickler's array, without a copy; the array of the other unpickler lost; and, over addresses, again count and dict from the other one, the old memo after an exception and the items in the new array; the dict beside the array dropped. getattr: the assigned one ignored; the answer for every name; an exception without one. setattr: every name the generic way; the deletion the generic way; the deletion dropped."
    source := "Modules/_pickle.c:7724-7801, :7873-7984", status := .proven, prop := ``ProxyWrong, thm := some ``proxyWrong_proven, notes := "Pickle/CW/UMemoWrong.lean." } ]
end PyLean.Pickle.CW.UM

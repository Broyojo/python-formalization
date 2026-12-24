import PyLean.CoreLibs.Functools.DescrProps
import PyLean.CoreLibs.Functools.LruPtr

/-!
The last C rows of Modules/_functoolsmodule.c (CPython 3.15.2): `placeholder_reduce` (:68-72), `partial_dealloc`
(:347-357), `partial_setvectorcall` (:574-587), `lru_cache_unlink_list` (:1694-1704) with the `cache_clear` that uses it
(:1795-1812), `lru_cache_dealloc` (:1730-1742) and `lru_cache_reduce` (:1814-1818).

Weak references are modelled as for `array_dealloc` (lean/PyLean/Sequences/ArrayModel.lean, `AWRef`), copied here: a
reference without a callback, or one whose callback acts on a world `W` and may raise.
-/

namespace PyLean.CoreLibs.Functools

open PyLean PyLean.CoreLibs.Functools.Descr

/-! ### `placeholder_reduce` -/

/-- `placeholder_reduce`, Modules/_functoolsmodule.c:68-72: `PyUnicode_FromString("Placeholder")`, a `str`, which pickle
takes as the name of a module global (Lib/pickle.py:614-617, Modules/_pickle.c:4813-4816). Its `MemoryError` is allocator
plumbing. -/
def placeholderReduceC (_self : Nat) : Reduced := .str placeholderReduce

/-- The singleton through the pickler, for every `vars(functools)` at pickling time (`ns`): the C type's `__module__`
is `functools` (its spec name is `functools._PlaceholderType`) and `repr` is `placeholder_repr`'s. -/
def pickleC (ns : NS) (attr : Nat → List Char → Option Nat) (s : PhState) (x : Nat) : Py Nat :=
  pickleRoundTrip ns attr "functools" placeholderRepr s x (placeholderReduceC x)

def notFoundMsg (r modName name : String) : String :=
  "Can't pickle " ++ r ++ ": it's not found as " ++ modName ++ "." ++ name

/-- Pickling the C `Placeholder` looks up the global `functools.Placeholder` at pickling time: for every module
namespace (so `functools.Placeholder` bound to the singleton, rebound to anything else, or deleted), attribute lookup,
class state and object `x`, `pickle.loads(pickle.dumps(x))` is `x` when `functools.Placeholder` is `x`, the
`PicklingError` "not the same object" when it is another object, and the `PicklingError` "not found" when it is
missing. Doc: the pickle docs for a `__reduce__` that returns a string ("the name of a global variable"). -/
def PlaceholderPickleC : Prop :=
  ∀ (ns : NS) (attr : Nat → List Char → Option Nat) (s : PhState) (x : Nat),
    pickleC ns attr s x =
      match nsLookup ns "Placeholder".toList with
      | none => .error (.named "PicklingError" (notFoundMsg "Placeholder" "functools" "Placeholder"))
      | some y => if y = x then .ok x
        else .error (.named "PicklingError" (notSameMsg "Placeholder" "functools" "Placeholder"))

theorem placeholderPickleC_proven : PlaceholderPickleC := by
  intro ns attr s x
  simp only [pickleC, pickleRoundTrip, placeholderReduceC, placeholderReduce, split_placeholder, locals_placeholder,
    Bool.false_eq_true, ite_false, walkPath, placeholderRepr, notFoundMsg]
  cases h : nsLookup ns "Placeholder".toList with
  | none => simp
  | some y =>
    by_cases hy : y = x
    · subst hy; simp [pure]
    · simp [hy]

/-! ### Weak references and the two deallocators -/

/-- A weak reference: without a callback, or with one, which acts on the world `W` and may raise. Its `Bool` argument
is whether calling the reference still gives the object. (A local copy of `Sequences.AWRef`.) -/
inductive FWRef (W : Type) where
  | basic
  | cb (f : Bool → W → W × Option PyExc)

/-- `PyObject_ClearWeakRefs(object)`, Objects/weakrefobject.c:1036-1117: the callback-less references at the head are
cleared (:1057-1066), then every other reference is cleared and collected (:1085-1103), and only then do the callbacks
run, in list order (the newest reference first, :1105-1111), each through `handle_callback` (:1016-1027), which reports
an exception to `sys.unraisablehook` and goes on. So each callback sees a dead reference (`false`). Result: the world
and the unraisable exceptions, in order. Scope: a reference that is itself dying (`_Py_TryIncref` fails, :1091) is
skipped; the `MemoryError` of `PyTuple_New` (:1076-1082) is out. -/
def clearWeakRefsF {W : Type} : List (FWRef W) → W → W × List PyExc
  | [], w => (w, [])
  | .basic :: rest, w => clearWeakRefsF rest w
  | .cb f :: rest, w =>
    let (w1, e) := f false w
    let (w2, es) := clearWeakRefsF rest w1
    (w2, e.toList ++ es)

/-- `FT_CLEAR_WEAKREFS(obj, weakref_list)`, Include/internal/pycore_weakref.h:46-52 (the default build): call
`PyObject_ClearWeakRefs` when the list is not `NULL`. -/
def ftClearWeakrefs {W : Type} (weakreflist : List (FWRef W)) (w : W) : W × List PyExc :=
  if weakreflist.isEmpty then (w, []) else clearWeakRefsF weakreflist w

/-- What a deallocator does after the weak references, as hooks: the `tp_clear` it calls (`partial_clear`, :324-333,
or `lru_cache_tp_clear`, :1715-1728), which only drops references, and `Py_DECREF(tp)`; either can drop a last
reference and run a finalizer, which is the finalization scope limit. `tp_free` releases memory no object refers to. -/
structure DeallocHooks (W : Type) where
  clear : W → W
  dropType : W → W

/-- `partial_dealloc`, Modules/_functoolsmodule.c:347-357: `PyObject_GC_UnTrack` (:352, no visible effect), then
`FT_CLEAR_WEAKREFS(self, partialobject_CAST(self)->weakreflist)` (:353), then `partial_clear` (:354), `tp_free` (:355)
and `Py_DECREF(tp)` (:356). -/
def partialDealloc {W : Type} (h : DeallocHooks W) (weakreflist : List (FWRef W)) (w : W) : W × List PyExc :=
  let (w1, es) := ftClearWeakrefs weakreflist w
  let w2 := h.clear w1
  (h.dropType w2, es)

/-- `lru_cache_dealloc`, Modules/_functoolsmodule.c:1730-1742: `PyObject_GC_UnTrack` (:1736), then
`FT_CLEAR_WEAKREFS(op, obj->weakreflist)` (:1737), then `lru_cache_tp_clear` (:1739), `tp_free` (:1740) and
`Py_DECREF(tp)` (:1741). -/
def lruCacheDealloc {W : Type} (h : DeallocHooks W) (weakreflist : List (FWRef W)) (w : W) : W × List PyExc :=
  let (w1, es) := ftClearWeakrefs weakreflist w
  let w2 := h.clear w1
  (h.dropType w2, es)

/-- `PyObject_ClearWeakRefs` as a loop: every callback runs on a dead reference, in list order, on the world the
previous one left, and an exception does not stop the loop. -/
def clearStepF {W : Type} (acc : W × List PyExc) : FWRef W → W × List PyExc
  | .basic => acc
  | .cb f => ((f false acc.1).1, acc.2 ++ (f false acc.1).2.toList)

theorem clearF_fold {W : Type} : ∀ (wl : List (FWRef W)) (w : W) (es : List PyExc),
    wl.foldl clearStepF (w, es) = ((clearWeakRefsF wl w).1, es ++ (clearWeakRefsF wl w).2)
  | [], w, es => by simp [clearWeakRefsF]
  | .basic :: rest, w, es => by
    simp only [List.foldl_cons, clearStepF, clearWeakRefsF]
    exact clearF_fold rest w es
  | .cb f :: rest, w, es => by
    simp only [List.foldl_cons, clearStepF, clearWeakRefsF]
    rw [clearF_fold rest (f false w).1 (es ++ (f false w).2.toList)]
    simp

theorem ftClear_fold {W : Type} (wl : List (FWRef W)) (w : W) :
    ftClearWeakrefs wl w = wl.foldl clearStepF (w, []) := by
  rw [clearF_fold wl w []]
  unfold ftClearWeakrefs
  cases wl with
  | nil => simp [clearWeakRefsF]
  | cons r rest => simp

/-- The witness world: a log of numbers. Callbacks `a` (raises `E1`), a basic reference, `b`, `c` (raises `E2`) log
`97`, `98`, `99` when the reference is dead (`0` when alive); `tp_clear` logs `67` and the release of the type `68`. -/
def deallocWitness : List (FWRef (List Nat)) :=
  [.cb (fun alive w => (w ++ [if alive then 0 else 97], some (.valueError "E1"))), .basic,
   .cb (fun alive w => (w ++ [if alive then 0 else 98], none)),
   .cb (fun alive w => (w ++ [if alive then 0 else 99], some (.typeError "E2")))]

def deallocWitnessHooks : DeallocHooks (List Nat) := ⟨fun w => w ++ [67], fun w => w ++ [68]⟩

/-- `partial_dealloc`, whole body, for every world, hooks and weak reference list: the callbacks of the weak
references to the `partial` all run first (:353), each on a reference already dead, in list order, in the world the
previous one left, with their exceptions reported to `sys.unraisablehook` in that order and none stopping the rest;
only then are the references dropped (`partial_clear`, :354) and the type released (:356). The witness pins the
order: `a b c`, then `tp_clear`, then the type, and both exceptions in order. -/
def PartialDeallocCallbacks : Prop :=
  (∀ (W : Type) (h : DeallocHooks W) (wl : List (FWRef W)) (w : W),
    partialDealloc h wl w =
      (h.dropType (h.clear (wl.foldl clearStepF (w, [])).1), (wl.foldl clearStepF (w, [])).2)) ∧
  partialDealloc deallocWitnessHooks deallocWitness [] = ([97, 98, 99, 67, 68], [.valueError "E1", .typeError "E2"])

theorem partialDeallocCallbacks_proven : PartialDeallocCallbacks := by
  refine ⟨fun W h wl w => ?_, by decide⟩
  simp only [partialDealloc, ftClear_fold]

/-- `lru_cache_dealloc`, whole body, the same law: the weak-reference callbacks (:1737) all run first, on dead
references, in list order, threading the world, each exception reported and none stopping the rest; then
`lru_cache_tp_clear` (:1739) and the release of the type (:1741). -/
def LruDeallocCallbacks : Prop :=
  (∀ (W : Type) (h : DeallocHooks W) (wl : List (FWRef W)) (w : W),
    lruCacheDealloc h wl w =
      (h.dropType (h.clear (wl.foldl clearStepF (w, [])).1), (wl.foldl clearStepF (w, [])).2)) ∧
  lruCacheDealloc deallocWitnessHooks deallocWitness [] = ([97, 98, 99, 67, 68], [.valueError "E1", .typeError "E2"])

theorem lruDeallocCallbacks_proven : LruDeallocCallbacks := by
  refine ⟨fun W h wl w => ?_, by decide⟩
  simp only [lruCacheDealloc, ftClear_fold]

/-! ### `partial_setvectorcall` -/

/-- `pto->vectorcall`: `NULL`, or `partial_vectorcall`. -/
inductive PVc where
  | vectorcall
  deriving Repr, DecidableEq

/-- `partial_setvectorcall`, Modules/_functoolsmodule.c:574-587. `fnVec` is `PyVectorcall_Function(pto->fn) != NULL`
(:577): the type of `pto->fn` has `Py_TPFLAGS_HAVE_VECTORCALL` and the object's slot is set
(`_PyVectorcall_FunctionInline`, Include/internal/pycore_call.h:90-107); a Python function or a bound method has one,
an instance of a class with `__call__` has none. Called at the end of `partial_new` (:320) and `partial_setstate`
(:861). -/
def partialSetVectorcall (fnVec : Bool) : Option PVc :=
  if !fnVec then none
  else some .vectorcall

/-- `partial_call`, Modules/_functoolsmodule.c:591-675, with the stored arguments passed on as the objects they are:
with a count of 0 the stored tuple is concatenated as it is (:662-669), so a `Placeholder` that a stale count from
`__setstate__` does not count reaches the callee itself (`phv`). `Partial.partialCallC` drops such an item; the two
agree whenever the count is not 0 or the tuple holds no placeholder (`partialCallCRaw_eq`). -/
def partialCallCRaw {α : Type} (phv : α) (func : Fn α) (pargs : List (PArg α)) (pkw : List (String × α))
    (ph : Nat) (args : List α) (kw : List (String × α)) : Py (Called α) :=
  if args.length < ph then .error (.typeError (missingMsg ph args.length))
  else
    let totKw := if pkw.isEmpty then kw else mergeKw pkw kw
    if ph ≠ 0 then
      match cMerge pargs ph args with
      | none => .error oobRead
      | some tot => callFn func tot totKw
    else callFn func (pargs.map (rawArg phv) ++ args) totKw

theorem partialCallCRaw_eq {α : Type} (phv : α) (func : Fn α) (pargs : List (PArg α)) (pkw : List (String × α))
    (ph : Nat) (args : List α) (kw : List (String × α)) (h : ph ≠ 0 ∨ phCount pargs = 0) :
    partialCallCRaw phv func pargs pkw ph args kw = partialCallC func pargs pkw ph args kw := by
  unfold partialCallCRaw partialCallC
  by_cases h0 : ph = 0
  · have hc : phCount pargs = 0 := by omega
    simp [h0, rawArgs_no_ph phv pargs hc]
  · simp only [ne_eq, h0, not_false_eq_true, ite_true]
    rfl

/-- A call of a C `partial`: `_PyObject_VectorcallTstate` (Include/internal/pycore_call.h:127-144) and `_PyObject_Call`
(Objects/call.c:332-367) read `pto->vectorcall` through `PyVectorcall_Function`; set, it is called (`offset` is
`PY_VECTORCALL_ARGUMENTS_OFFSET`, which the interpreter passes); `NULL`, the call goes to `tp_call`, which is
`partial_call` (:877). -/
def partialDispatch {α : Type} (vc : Option PVc) (phv : α) (offset : Bool) (func : Fn α) (pargs : List (PArg α))
    (pkw : List (String × α)) (ph : Nat) (args : List α) (kw : List (String × α)) : Py (Called α) :=
  match vc with
  | some .vectorcall => partialVectorcall phv offset func pargs pkw ph args kw
  | none => partialCallCRaw phv func pargs pkw ph args kw

/-- `partial_setvectorcall` and the dispatch it sets up, whole body: for every wrapped object, state and call, a C
`partial` over an object that supports vectorcall is called through `partial_vectorcall` and over one that does not
through `partial_call`; on a well-formed `partial` (type invariant, `partial_new` and `__setstate__` of a real tuple)
and distinct call keywords the choice makes no difference; and it does on the stale state `__setstate__` leaves
from a tuple subclass (stored `(1,)` with count 1, as from raw `(Placeholder, 1)` iterating as `(1,)`): `p(10)` is
`f(1, 10)` over a Python function and `f(1)` over an instance with `__call__` (3.15.2). -/
def PartialSetVectorcall : Prop :=
  (∀ (α : Type) (fnVec : Bool) (phv : α) (offset : Bool) (func : Fn α) (pargs : List (PArg α))
    (pkw kw : List (String × α)) (ph : Nat) (args : List α),
    partialDispatch (partialSetVectorcall fnVec) phv offset func pargs pkw ph args kw =
      if fnVec then partialVectorcall phv offset func pargs pkw ph args kw
      else partialCallCRaw phv func pargs pkw ph args kw) ∧
  (∀ (α : Type) (fnVec : Bool) (phv : α) (offset : Bool) (func : Fn α) (pargs : List (PArg α))
    (pkw kw : List (String × α)) (ph : Nat) (args : List α), PWf pargs ph → KwOk kw →
    partialDispatch (partialSetVectorcall fnVec) phv offset func pargs pkw ph args kw =
      partialCallC func pargs pkw ph args kw) ∧
  (setstateC none (.four (.base 0) (.sub (.iterates [.ph, .val (1 : Int)] (.ok [.val 1]))) .none .none) =
      .ok (.pobj none none (.base 0) [.val 1] [] 1) ∧
    partialDispatch (partialSetVectorcall true) (-1 : Int) true (.base 0) [.val 1] [] 1 [10] [] =
      .ok ⟨0, [1, 10], []⟩ ∧
    partialDispatch (partialSetVectorcall false) (-1 : Int) true (.base 0) [.val 1] [] 1 [10] [] =
      .ok ⟨0, [1], []⟩)

theorem partialSetVectorcall_proven : PartialSetVectorcall := by
  refine ⟨?_, ?_, by decide⟩
  · intro α fnVec phv offset func pargs pkw kw ph args
    cases fnVec <;> rfl
  · intro α fnVec phv offset func pargs pkw kw ph args hw hk
    cases fnVec
    · refine partialCallCRaw_eq phv func pargs pkw ph args kw ?_
      by_cases h0 : ph = 0
      · exact .inr (hw.1 ▸ h0)
      · exact .inl h0
    · exact partialVectorcall_spec phv offset func pargs pkw kw ph args hw hk

/-! ### `lru_cache_unlink_list` and `cache_clear` -/

section
set_option linter.unusedSectionVars false
variable {K V : Type} [DecidableEq K] [Inhabited V]

/-- C's `NULL` in a `next`: one past the last cell, which is no link while the links are the cells `0 .. n-1`. -/
def LS.nullLink (s : LS K V) : Nat := s.links.length

/-- `lru_cache_unlink_list`, Modules/_functoolsmodule.c:1694-1704: `link = root->next` (:1698); an empty ring gives
`NULL` (:1699-1700); otherwise the last link's `next` becomes `NULL` (:1701), so the detached list ends, and
`root->next = root->prev = root` (:1702), which assigns `root->prev` first; the result is the first link (:1703). -/
def LS.unlinkList (s : LS K V) : Option Nat × LS K V :=
  let root := s.root
  let link := (s.link root).next
  if link = root then (none, s)
  else
    let s1 := s.setNext (s.link root).prev s.nullLink
    let s2 := s1.setPrev root root
    let s3 := s2.setNext root root
    (some link, s3)

/-- The walk of `lru_cache_clear_list`, :1706-1713: from `link`, each link in turn while it is not `NULL`, following
`next` (fuel bounds the walk). These are the links whose references it drops. -/
def LS.walkList (s : LS K V) : Nat → Nat → List Nat
  | 0, _ => []
  | f + 1, i => if i = s.nullLink then [] else i :: s.walkList f (s.link i).next

/-- `_functools__lru_cache_wrapper_cache_clear_impl`, Modules/_functoolsmodule.c:1795-1812: unlink the list (:1800),
zero `hits` and `misses` (:1801-1802), clear the dict (:1803-1809; `PyDict_Clear` installs new keys, as `LS.clear`
has it), then `lru_cache_clear_list(list)` (:1810), which drops the references of the links walked: the result lists
them. Dropping a reference can run a finalizer (finalization scope limit). -/
def LS.cacheClearC (s : LS K V) : List Nat × LS K V :=
  let (list, s) := s.unlinkList
  let s := { s with hits := 0, misses := 0 }
  let s := { s with cache := DT.empty (s.cache.gen + 1) }
  let released := match list with
    | none => []
    | some l => s.walkList (s.links.length + 1) l
  (released, s)

/-- `ls` follows `next` from its first element and ends at `e`. -/
def Seg (s : LS K V) : List Nat → Nat → Prop
  | [], _ => True
  | [x], e => (s.link x).next = e
  | x :: y :: r, e => (s.link x).next = y ∧ Seg s (y :: r) e

/-- The ring of a wrapper is `ls`, oldest first (type invariant: what `lru_cache_append_link`, `lru_cache_extract_link`
and `lru_cache_prepend_link` keep): distinct cells of the heap, none the root; the root's `next` is the first and its
`prev` the last (both the root when empty); and `next` leads from the first through all of them back to the root. -/
def LRing (s : LS K V) (ls : List Nat) : Prop :=
  ls.Nodup ∧ s.root ∉ ls ∧ (∀ x ∈ ls, x < s.links.length) ∧ s.root < s.links.length ∧
  (s.link s.root).next = ls.head?.getD s.root ∧ (s.link s.root).prev = ls.getLast?.getD s.root ∧ Seg s ls s.root

theorem setNext_len (s : LS K V) (i n : Nat) : (s.setNext i n).links.length = s.links.length := by
  simp [LS.setNext]

theorem setPrev_len (s : LS K V) (i n : Nat) : (s.setPrev i n).links.length = s.links.length := by
  simp [LS.setPrev]

theorem link_setNext (s : LS K V) (i j n : Nat) :
    (s.setNext i n).link j = if j = i ∧ i < s.links.length then { s.link i with next := n } else s.link j := by
  unfold LS.setNext LS.link
  by_cases h1 : j = i
  · subst h1
    by_cases h2 : j < s.links.length
    · simp [List.getD_eq_getElem?_getD, List.getElem?_set, h2]
    · have : s.links.length ≤ j := by omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_set, h2, this]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_set, h1, Ne.symm h1]

theorem link_setPrev (s : LS K V) (i j p : Nat) :
    (s.setPrev i p).link j = if j = i ∧ i < s.links.length then { s.link i with prev := p } else s.link j := by
  unfold LS.setPrev LS.link
  by_cases h1 : j = i
  · subst h1
    by_cases h2 : j < s.links.length
    · simp [List.getD_eq_getElem?_getD, List.getElem?_set, h2]
    · have : s.links.length ≤ j := by omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_set, h2, this]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_set, h1, Ne.symm h1]

theorem walkList_links (s t : LS K V) (h : s.links = t.links) : ∀ f i, s.walkList f i = t.walkList f i
  | 0, _ => rfl
  | f + 1, i => by
    simp only [LS.walkList, LS.nullLink, LS.link, h]
    rw [walkList_links s t h f]
    simp [LS.link, h]

theorem walk_of_seg (t : LS K V) : ∀ (xs : List Nat) (x fuel : Nat), Seg t (x :: xs) t.nullLink →
    t.nullLink ∉ x :: xs → (x :: xs).length < fuel → t.walkList fuel x = x :: xs
  | [], x, fuel, hs, hn, hf => by
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp at hf; omega⟩
    have hx : x ≠ t.nullLink := fun e => hn (by simp [e])
    simp only [Seg] at hs
    simp [LS.walkList, hx, hs]
  | y :: r, x, fuel, hs, hn, hf => by
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    have hx : x ≠ t.nullLink := fun e => hn (by simp [e])
    simp only [Seg] at hs
    have ih := walk_of_seg t r y f hs.2 (fun e => hn (List.mem_cons_of_mem _ e)) (by simp at hf ⊢; omega)
    simp [LS.walkList, hx, hs.1, ih]

/-- A segment carries over to a heap that agrees on the `next` of every element but the last, whose `next` now
leads to `n`. -/
theorem seg_transfer (s t : LS K V) (e n : Nat) : ∀ (ls : List Nat) (hne : ls ≠ []), Seg s ls e →
    (∀ y ∈ ls.dropLast, (t.link y).next = (s.link y).next) → (t.link (ls.getLast hne)).next = n → Seg t ls n
  | [x], _, _, _, hl => by simpa [Seg] using hl
  | x :: y :: r, _, hs, hd, hl => by
    simp only [Seg] at hs ⊢
    have hx : (t.link x).next = (s.link x).next := hd x (by simp)
    refine ⟨by rw [hx]; exact hs.1, ?_⟩
    exact seg_transfer s t e n (y :: r) (by simp) hs.2
      (fun z hz => hd z (by simp only [List.dropLast_cons_cons]; exact List.mem_cons_of_mem _ hz))
      (by simpa [List.getLast_cons] using hl)

theorem dropLast_ne_last : ∀ (l : List Nat) (h : l ≠ []), l.Nodup → ∀ y ∈ l.dropLast, y ≠ l.getLast h := by
  intro l h hn y hy
  have hsplit := List.dropLast_concat_getLast h
  rw [← hsplit] at hn
  rw [List.nodup_append] at hn
  intro e
  exact hn.2.2 y hy (l.getLast h) (by simp) e

/-- `lru_cache_unlink_list` and `cache_clear`, whole bodies, for every wrapper state whose ring is `ls` (type
invariant `LRing`; the root's key and result are `NULL`: `tp_alloc` zero-fills the object and only `prev` and `next` are set, :1672-1679): an empty ring gives `NULL` and changes nothing;
otherwise the result is the oldest link, the root is left pointing at itself both ways, every other field is kept, and
the detached list, walked by `next` until `NULL` with any fuel above its length, is exactly the old ring, oldest first,
so `lru_cache_clear_list` drops every link once and stops. `cache_clear` releases exactly those links and leaves the
dict empty, the counters zero and the root as `LS.clear` (the model the twins share) leaves them. -/
def LruUnlinkList : Prop :=
  ∀ (K V : Type) [DecidableEq K] [Inhabited V] (s : LS K V) (ls : List Nat), LRing s ls →
    (s.link s.root).key = none → (s.link s.root).result = none →
    (ls = [] → s.unlinkList = (none, s)) ∧
    (ls ≠ [] →
      s.unlinkList.1 = ls.head? ∧
      s.unlinkList.2.link s.root = ⟨s.root, s.root, none, none⟩ ∧
      s.unlinkList.2.root = s.root ∧ s.unlinkList.2.cache = s.cache ∧ s.unlinkList.2.hits = s.hits ∧
      s.unlinkList.2.misses = s.misses ∧ s.unlinkList.2.links.length = s.links.length ∧
      (∀ fuel, ls.length < fuel → ∀ l, s.unlinkList.1 = some l → s.unlinkList.2.walkList fuel l = ls)) ∧
    s.cacheClearC.1 = ls ∧
    s.cacheClearC.2.link s.root = s.clear.link s.root ∧ s.cacheClearC.2.root = s.clear.root ∧
    s.cacheClearC.2.cache = s.clear.cache ∧ s.cacheClearC.2.hits = s.clear.hits ∧
    s.cacheClearC.2.misses = s.clear.misses

theorem root_link_clear (s : LS K V) (hr : s.root < s.links.length) :
    s.clear.link s.root = ⟨s.root, s.root, none, none⟩ := by
  simp [LS.clear, LS.link, List.getD, hr]

theorem lruUnlinkList_proven : LruUnlinkList := by
  intro K V _ _ s ls hring hk hres
  obtain ⟨hnd, hroot, hlt, hrl, hnext, hprev, hseg⟩ := hring
  have hrc := root_link_clear s hrl
  cases ls with
  | nil =>
    have hn : (s.link s.root).next = s.root := by simpa using hnext
    have hp : (s.link s.root).prev = s.root := by simpa using hprev
    have hu : s.unlinkList = (none, s) := by simp [LS.unlinkList, hn]
    have hroot' : s.link s.root = ⟨s.root, s.root, none, none⟩ := by
      revert hn hp hk hres
      cases s.link s.root
      intro hn hp hk hres
      simp_all
    refine ⟨fun _ => hu, fun h => absurd rfl h, ?_⟩
    simp only [LS.cacheClearC, hu]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first | trivial | rfl | skip
    show s.link s.root = _
    rw [hrc]; exact hroot'
  | cons x xs =>
    have hne : (x :: xs) ≠ [] := by simp
    obtain ⟨L, hL⟩ : ∃ L, L = (x :: xs).getLast hne := ⟨_, rfl⟩
    have hn : (s.link s.root).next = x := by simpa using hnext
    have hp : (s.link s.root).prev = L := by
      rw [hprev, hL, List.getLast?_eq_some_getLast hne]; rfl
    have hxr : x ≠ s.root := fun e => hroot (by simp [e])
    have hLmem : L ∈ x :: xs := hL ▸ List.getLast_mem hne
    have hLr : L ≠ s.root := fun e => hroot (e ▸ hLmem)
    have hLlt : L < s.links.length := hlt L hLmem
    obtain ⟨t, ht⟩ : ∃ t, t = ((s.setNext L s.nullLink).setPrev s.root s.root).setNext s.root s.root := ⟨_, rfl⟩
    have hu : s.unlinkList = (some x, t) := by
      simp only [LS.unlinkList, hn, hxr, ite_false, hp, ht]
    have hlen : t.links.length = s.links.length := by
      simp [ht, setNext_len, setPrev_len]
    have hnull : t.nullLink = s.nullLink := by simp [LS.nullLink, hlen]
    have hlink : ∀ j, t.link j =
        if j = s.root then { s.link s.root with prev := s.root, next := s.root }
        else if j = L then { s.link L with next := s.nullLink } else s.link j := by
      intro j
      rw [ht]
      simp only [link_setNext, link_setPrev, setPrev_len, setNext_len]
      by_cases hj : j = s.root
      · subst hj
        simp [hrl, Ne.symm hLr]
      · by_cases hjL : j = L
        · subst hjL; simp [hj, hLlt]
        · simp [hj, hjL]
    have hrootT : t.link s.root = ⟨s.root, s.root, none, none⟩ := by
      rw [hlink]
      simp only [ite_true]
      revert hk hres
      cases s.link s.root
      intro hk hres
      simp_all
    have hwalk : ∀ fuel, (x :: xs).length < fuel → t.walkList fuel x = x :: xs := by
      intro fuel hf
      have hsegT : Seg t (x :: xs) t.nullLink := by
        refine seg_transfer s t s.root t.nullLink (x :: xs) hne hseg ?_ ?_
        · intro y hy
          have hyL : y ≠ L := hL ▸ dropLast_ne_last (x :: xs) hne hnd y hy
          have hyr : y ≠ s.root := fun e => hroot (e ▸ List.dropLast_subset _ hy)
          rw [hlink y]; simp [hyr, hyL]
        · rw [← hL, hlink L, hnull]; simp [hLr]
      refine walk_of_seg t xs x fuel hsegT ?_ hf
      intro hm
      have := hlt _ hm
      simp [LS.nullLink, hlen] at this
    have hlenle : (x :: xs).length ≤ s.links.length := by
      have hsub : (x :: xs) ⊆ List.range s.links.length := by
        intro y hy; simpa using hlt y hy
      simpa using hnd.length_le_of_subset hsub
    have hcT : t.link s.root = s.clear.link s.root := by rw [hrootT, hrc]
    refine ⟨?_, ?_, ?_⟩
    · intro h; exact absurd h hne
    · intro _
      rw [hu]
      refine ⟨rfl, hrootT, ?_, ?_, ?_, ?_, hlen, ?_⟩
      · rw [ht]; rfl
      · rw [ht]; rfl
      · rw [ht]; rfl
      · rw [ht]; rfl
      · intro fuel hf l hl
        simp only [Option.some.injEq] at hl
        subst hl
        exact hwalk fuel hf
    · simp only [LS.cacheClearC, hu]
      refine ⟨?_, hcT, ?_, ?_, rfl, rfl⟩
      · have h2 := hwalk (t.links.length + 1) (by omega)
        have h1 := walkList_links { t with hits := 0, misses := 0, cache := DT.empty (t.cache.gen + 1) } t rfl
          (t.links.length + 1) x
        exact h1.trans h2
      · rw [ht]; rfl
      · rw [ht]; rfl

end

/-! ### `lru_cache_reduce` -/

/-- The value of `__qualname__`: a `str` with its text, or another object with its type's name; `id` is its identity. -/
inductive QV where
  | str (s : String) (id : Nat)
  | obj (tname : String) (id : Nat)
  deriving Repr, DecidableEq

def lruNoQualMsg : String := "'functools._lru_cache_wrapper' object has no attribute '__qualname__'"

/-- `lru_cache_reduce`, Modules/_functoolsmodule.c:1814-1818: `PyObject_GetAttrString(self, "__qualname__")`. The type
has no `Py_TPFLAGS_BASETYPE` (:1910-1911), and neither it nor `object` defines `__qualname__`, so
`PyObject_GenericGetAttr` (Objects/object.c) finds it only in the instance `__dict__`. `look` is that lookup: the
value, `none` when there is no dict or no such key, or the exception of a colliding key's `__eq__` that raises. -/
def lruCacheReduce (look : Py (Option QV)) : Py QV :=
  match look with
  | .error e => .error e
  | .ok none => .error (.named "AttributeError" lruNoQualMsg)
  | .ok (some v) => .ok v

def reduceTypeMsg (tname : String) : String := "__reduce__ must return a string or tuple, not " ++ tname

/-- `pickle.loads(pickle.dumps(f))` for a C `lru_cache` wrapper `x` with `repr` `r` and `__module__` `modName`: a `str`
from `__reduce__` goes to `save_global` (`pickleRoundTrip`), any other object is the `PicklingError` of
Lib/pickle.py:619-622 and Modules/_pickle.c:4818-4822, and an exception of `__reduce__` propagates. -/
def lruPickle (ns : NS) (attr : Nat → List Char → Option Nat) (modName r : String) (s : PhState) (x : Nat)
    (look : Py (Option QV)) : Py Nat :=
  match lruCacheReduce look with
  | .error e => .error e
  | .ok (.str q _) => pickleRoundTrip ns attr modName r s x (.str q)
  | .ok (.obj tn _) => .error (.named "PicklingError" (reduceTypeMsg tn))

/-- `__reduce__` of a C `lru_cache` wrapper, whole body, and pickling through it, for every instance `__dict__`
lookup, module namespace and attribute lookup: `__reduce__` returns the very object bound to the instance's
`__qualname__` (not the wrapped function's, and not converted), the `AttributeError` naming the type when there is
none, and the lookup's own exception when a key's `__eq__` raises. So pickling by name follows the instance's
current `__qualname__`: `pickle.loads(pickle.dumps(f)) is f` exactly when that `str` names `f` in its module (Doc:
lru_cache "the original underlying function is accessible through the `__wrapped__` attribute" and pickle's
"name of a global variable"); a non-`str` is the `PicklingError`. -/
def LruReduce : Prop :=
  ∀ (look : Py (Option QV)) (ns : NS) (attr : Nat → List Char → Option Nat) (modName r : String) (s : PhState)
    (x : Nat),
    (∀ e, look = .error e → lruCacheReduce look = .error e ∧ lruPickle ns attr modName r s x look = .error e) ∧
    (look = .ok none → lruCacheReduce look = .error (.named "AttributeError" lruNoQualMsg)) ∧
    (∀ v, look = .ok (some v) → lruCacheReduce look = .ok v) ∧
    (∀ q i, look = .ok (some (.str q i)) →
      lruPickle ns attr modName r s x look =
        if (splitDots q.toList).contains "<locals>".toList then
          .error (.named "PicklingError" ("Can't pickle local object " ++ r))
        else match walkPath ns attr (splitDots q.toList) with
          | none => .error (.named "PicklingError" (notFoundMsg r modName q))
          | some y => if y = x then .ok x else .error (.named "PicklingError" (notSameMsg r modName q))) ∧
    (∀ tn i, look = .ok (some (.obj tn i)) →
      lruPickle ns attr modName r s x look = .error (.named "PicklingError" (reduceTypeMsg tn)))

theorem lruReduce_proven : LruReduce := by
  intro look ns attr modName r s x
  refine ⟨fun e h => by subst h; exact ⟨rfl, rfl⟩, fun h => by subst h; rfl, fun v h => by subst h; rfl,
    fun q i h => ?_, fun tn i h => by subst h; rfl⟩
  subst h
  simp only [lruPickle, lruCacheReduce, pickleRoundTrip, notFoundMsg]
  split
  · rfl
  · cases hw : walkPath ns attr (splitDots q.toList) with
    | none => rfl
    | some y =>
      by_cases hy : y = x
      · subst hy; simp [pure]
      · simp [hy]

end PyLean.CoreLibs.Functools

import PyLean.TextLibs.Ct.Block
import PyLean.TextLibs.Ha.Rows

/-! The statements of the entries for Lib/multiprocessing/sharedctypes.py, and wrong functions for each row -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Ct

open PyLean PyLean.CoreLibs.Cli Cn
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Ha

def RawTypes : Prop := Law NewValueAt newValue ∧ Law RawValueAt rawValue ∧ Law RawArrayAt rawArray ∧ Law RebuildCtypeAt rebuildCtype ∧ Law ReduceCtypeAt reduceCtype ∧ Law CopyFAt copyF
theorem rawTypes : RawTypes := ⟨fun _ _ _ _ => newValue_iff, fun _ _ _ _ => rawValue_iff, fun _ _ _ _ => rawArray_iff, fun _ _ _ _ => rebuildCtype_iff, fun _ _ _ _ => reduceCtype_iff, fun _ _ _ _ => copyF_iff⟩
def Wraps : Prop := Law ValueFAt valueF ∧ Law ArrayFAt arrayF ∧ Law SynchronizedFAt synchronizedF
theorem wraps : Wraps := ⟨fun _ _ _ _ => valueF_iff, fun _ _ _ _ => arrayF_iff, fun _ _ _ _ => synchronizedF_iff⟩
def Properties : Prop := Law MakePropertyAt makeProperty ∧ Law PropGetAt propGet ∧ Law PropSetAt propSet
theorem properties : Properties := ⟨fun _ _ _ _ => makeProperty_iff, fun _ _ _ _ => propGet_iff, fun _ _ _ _ => propSet_iff⟩
def BaseLaws : Prop := Law BaseInitAt baseInit ∧ Law BaseEnterAt baseEnter ∧ Law BaseExitAt baseExit ∧ Law BaseReduceAt baseReduce ∧ Law GetObjAt getObj ∧ Law GetLockAt getLock ∧ Law BaseReprAt baseRepr
theorem baseLaws : BaseLaws := ⟨fun _ _ _ _ => baseInit_iff, fun _ _ _ _ => baseEnter_iff, fun _ _ _ _ => baseExit_iff, fun _ _ _ _ => baseReduce_iff, fun _ _ _ _ => getObj_iff, fun _ _ _ _ => getLock_iff, fun _ _ _ _ => baseRepr_iff⟩
def ArrayLaws : Prop := Law ArrayLenAt arrayLen ∧ Law ArrayGetAt arrayGet ∧ Law ArraySetAt arraySet ∧ Law SliceGetAt sliceGet ∧ Law SliceSetAt sliceSet
theorem arrayLaws : ArrayLaws := ⟨fun _ _ _ _ => arrayLen_iff, fun _ _ _ _ => arrayGet_iff, fun _ _ _ _ => arraySet_iff, fun _ _ _ _ => sliceGet_iff, fun _ _ _ _ => sliceSet_iff⟩

/-- The class for a structure can be made whatever the names of its fields are. -/
def AnyField : Prop := ∀ t w s, ∃ p, templateM (.str t) w s = (.ok p, s)
theorem anyField_refuted : ¬AnyField := fun h => by
  obtain ⟨p, e⟩ := h (cs "from") ⟨fun _ s => (.ok .none, s.attrs), fun _ _ => ([], none)⟩ s0
  have r : templateM (.str (cs "from")) (⟨fun _ s => (.ok .none, s.attrs), fun _ _ => ([], none)⟩ : World) s0 = (.error syntaxX, s0) := by
    show (if _ then raise syntaxX else _ : M V) _ _ = _; rw [if_pos (by decide +kernel)]; rfl
  rw [r] at e; injection e with a _; cases a

def nay : A := .ok (.bool false)
def yea : A := .ok (.bool true)

/-! ### _new_value, RawValue, RawArray, rebuild_ctype, reduce_ctype, copy -/
def rcW (z : A := int 4) (f : A := o 6) (i : List A := [nay]) : World := slW [("create_memoryview", .ok (mth "cm")), ("from_buffer", .ok (mth "fb")), ("__init__", .ok (mth "in")), ("_type_", o 20), ("_wrapper", o 21), ("_length_", int 3)]
  [("cm", [o 5]), ("fb", [f]), ("*", [o 7]), ("ctypes.sizeof", [z]), ("heap.BufferWrapper", [o 8]), ("ctypes.addressof", [int 4096]), ("isinstance", i), ("type", [o 9]), ("ctypes.pointer", [o 10]), ("len", [int 2])]
def rcA (n : V) : V × V × V := (.obj 3, .obj 2, n)
theorem rebuildCtype_wrong1 : ¬Law RebuildCtypeAt (fun a => sk "_ForkingPickler.register" (rebuildCtype a)) := refutedBy rebuildCtype_iff (rcA .none) rcW
/-- The length is dropped. -/
theorem rebuildCtype_wrong2 : ¬Law RebuildCtypeAt (fun a => rebuildCtype (a.1, a.2.1, .none)) := refutedBy rebuildCtype_iff (rcA (.int 3)) rcW
/-- The memory is not kept by the object. -/
theorem rebuildCtype_wrong3 : ¬Law RebuildCtypeAt (fun a => ns "_wrapper" (rebuildCtype a)) := refutedBy rebuildCtype_iff (rcA .none) rcW
theorem rebuildCtype_wrong4 : ¬Law RebuildCtypeAt (fun a => passL "OSError" (rebuildCtype a)) := refutedBy rebuildCtype_iff (rcA .none) (rcW (f := ose))
/-- The TypeError of sizeof() as it is -/
theorem newValue_wrong1 : ¬Law NewValueAt (fun t => do let z ← fn "ctypes.sizeof" [t]; let p ← fn "heap.BufferWrapper" [z]; rebuildCtype (t, p, .none)) := refutedBy newValue_iff (.obj 3) (rcW (err "TypeError"))
theorem newValue_wrong2 : ¬Law NewValueAt (fun t => argF "heap.BufferWrapper" (fun _ => [.int 1]) (newValue t)) := refutedBy newValue_iff (.obj 3) rcW
/-- Without `from e` -/
theorem newValue_wrong3 : ¬Law NewValueAt (fun t => sk "raise from" (newValue t)) := refutedBy newValue_iff (.obj 3) (rcW (err "TypeError"))
/-- Any exception of sizeof() is a bad typecode. -/
theorem newValue_wrong4 : ¬Law NewValueAt (fun t => passL "ValueError" (newValue t)) := refutedBy newValue_iff (.obj 3) (rcW (err "ValueError"))
def rvA : V × List V := (st "i", [.int 5])
theorem rawValue_wrong1 : ¬Law RawValueAt (fun a => sk "ctypes.memset" (rawValue a)) := refutedBy rawValue_iff rvA rcW
theorem rawValue_wrong2 : ¬Law RawValueAt (fun a => rawValue (a.1, [])) := refutedBy rawValue_iff rvA rcW
theorem rawValue_wrong3 : ¬Law RawValueAt (fun a => sk "in" (rawValue a)) := refutedBy rawValue_iff rvA rcW
/-- 'i' is an unsigned int. -/
theorem rawValue_wrong4 : ¬Law RawValueAt (fun a => rawValue (if a.1 = st "i" then st "I" else a.1, a.2)) := refutedBy rawValue_iff rvA rcW
/-- The text itself is taken for a type. -/
theorem rawValue_wrong5 : ¬Law RawValueAt (fun a => do let o ← newValue a.1; me o "__init__" a.2) := refutedBy rawValue_iff rvA rcW
def raA (v : V := .int 3) : V × V := (st "i", v)
theorem rawArray_wrong1 : ¬Law RawArrayAt (fun a => sk "ctypes.memset" (rawArray a)) := refutedBy rawArray_iff raA rcW
theorem rawArray_wrong2 : ¬Law RawArrayAt (fun a => argF "*" (fun l => [l.headD .none, .int 1]) (rawArray a)) := refutedBy rawArray_iff raA rcW
/-- The items of the initializer are not stored. -/
theorem rawArray_wrong3 : ¬Law RawArrayAt (fun a => sk "in" (rawArray a)) := refutedBy rawArray_iff (raA (V.list [.int 1, .int 2])) rcW
/-- The initializer is passed as one argument. -/
theorem rawArray_wrong4 : ¬Law RawArrayAt (fun a => argM "in" (fun l => [V.list l]) (rawArray a)) := refutedBy rawArray_iff (raA (V.list [.int 1, .int 2])) rcW
/-- True is no size. -/
theorem rawArray_wrong5 : ¬Law RawArrayAt (fun a => if a.2 = .bool true then fail (typeX (cs "object of type 'bool' has no len()")) else rawArray a) := refutedBy rawArray_iff (raA (.bool true)) rcW
theorem reduceCtype_wrong1 : ¬Law ReduceCtypeAt (fun a => sk "assert_spawning" (reduceCtype a)) := refutedBy reduceCtype_iff me1 rcW
/-- The class of the array, without the length -/
theorem reduceCtype_wrong2 : ¬Law ReduceCtypeAt (fun a => hear "isinstance" nay (reduceCtype a)) := refutedBy reduceCtype_iff me1 (rcW (i := [yea]))
theorem reduceCtype_wrong3 : ¬Law ReduceCtypeAt (fun a => andV (V.list [cls "rebuild_ctype", V.list [.obj 9, .obj 21, .int 1]]) (reduceCtype a)) := refutedBy reduceCtype_iff me1 rcW
theorem copyF_wrong1 : ¬Law CopyFAt (fun a => sk "[]=" (copyF a)) := refutedBy copyF_iff me1 rcW
/-- The object itself is given back. -/
theorem copyF_wrong2 : ¬Law CopyFAt (fun a => andV a (copyF a)) := refutedBy copyF_iff me1 rcW
theorem copyF_wrong3 : ¬Law CopyFAt (fun a => argF "[]=" (fun l => [l.headD .none, .int 1, a]) (copyF a)) := refutedBy copyF_iff me1 rcW
theorem copyF_wrong4 : ¬Law CopyFAt (fun a => passL "OSError" (copyF a)) := refutedBy copyF_iff me1 (rcW (f := ose))

/-! ### synchronized, Value, Array -/
def syW (i : List A := [nay]) (k : A := err "KeyError") : World := slW [("_type_", .ok (cls "<class 'ctypes.c_char'>")), ("_fields_", .ok (V.list [V.list [st "x", .obj 30], V.list [st "y", .obj 30]])), ("__name__", txt "P"), ("create_memoryview", .ok (mth "cm")), ("from_buffer", .ok (mth "fb")),
  ("__init__", .ok (mth "in")), ("RLock", .ok (mth "rl")), ("acquire", o 12)] [("isinstance", i), ("[]", [k]), ("type", [o 9, o 8]), ("get_context", [o 11]), ("rl", [o 13]), ("cm", [o 5]), ("fb", [o 6]), ("*", [o 7]), ("ctypes.sizeof", [int 4]), ("heap.BufferWrapper", [o 18]), ("Synchronized", [o 40]), ("SynchronizedArray", [o 41]), ("SynchronizedString", [o 42])]
def syA (l c : Option V := none) : V × Option V × Option V := (.obj 1, l, c)
/-- An object that is synchronized is wrapped once more. -/
theorem synchronizedF_wrong1 : ¬Law SynchronizedFAt (fun a => hear "isinstance" nay (synchronizedF a)) := refutedBy synchronizedF_iff syA (syW [yea])
theorem synchronizedF_wrong2 : ¬Law SynchronizedFAt (fun a => synchronizedF (a.1, none, a.2.2)) := refutedBy synchronizedF_iff (syA (some (.obj 2))) (syW [nay, yea])
theorem synchronizedF_wrong3 : ¬Law SynchronizedFAt (fun a => synchronizedF (a.1, a.2.1, none)) := refutedBy synchronizedF_iff (syA none (some (.obj 4))) (syW [nay, yea])
/-- An array of c_char is an array as any other. -/
theorem synchronizedF_wrong4 : ¬Law SynchronizedFAt (fun a => seeA "_type_" (o 9) (synchronizedF a)) := refutedBy synchronizedF_iff syA (syW [nay, nay, yea])
/-- The class is not kept for the next object. -/
theorem synchronizedF_wrong5 : ¬Law SynchronizedFAt (fun a => sk "[]=" (synchronizedF a)) := refutedBy synchronizedF_iff syA syW
/-- A property for the first field only -/
theorem synchronizedF_wrong6 : ¬Law SynchronizedFAt (fun a => seeA "_fields_" (.ok (V.list [V.list [st "x", .obj 30]])) (synchronizedF a)) := refutedBy synchronizedF_iff syA syW
/-- The default True in the place of None -/
theorem synchronizedF_wrong7 : ¬Law SynchronizedFAt (fun a => synchronizedF (a.1, some (dflt a.2.1 (.bool true)), a.2.2)) := refutedBy synchronizedF_iff syA (syW [nay, yea])
def vaA (l c : Option V := none) : V × List V × Option V × Option V := (st "i", [.int 5], l, c)
/-- The default False in the place of True -/
theorem valueF_wrong1 : ¬Law ValueFAt (fun a => valueF (a.1, a.2.1, some (dflt a.2.2.1 (.bool false)), a.2.2.2)) := refutedBy valueF_iff vaA (syW [nay, yea])
theorem valueF_wrong2 : ¬Law ValueFAt (fun a => valueF (a.1, [], a.2.2)) := refutedBy valueF_iff vaA (syW [nay, yea])
theorem valueF_wrong3 : ¬Law ValueFAt (fun a => valueF (a.1, a.2.1, none, a.2.2.2)) := refutedBy valueF_iff (vaA (some (.obj 2))) (syW [nay, yea])
theorem valueF_wrong4 : ¬Law ValueFAt (fun a => valueF (a.1, a.2.1, a.2.2.1, none)) := refutedBy valueF_iff (vaA none (some (.obj 4))) (syW [nay, yea])
/-- A lock without acquire() is taken. -/
theorem valueF_wrong5 : ¬Law ValueFAt (fun a => do let o ← rawValue (a.1, a.2.1); synchronizedF (o, a.2.2)) := refutedBy valueF_iff (vaA (some (st "x"))) (syW [nay, yea])
def arA (l c : Option V := none) : V × V × Option V × Option V := (st "i", .int 3, l, c)
theorem arrayF_wrong1 : ¬Law ArrayFAt (fun a => arrayF (a.1, a.2.1, some (dflt a.2.2.1 (.bool false)), a.2.2.2)) := refutedBy arrayF_iff arA (syW [nay, nay, yea])
theorem arrayF_wrong2 : ¬Law ArrayFAt (fun a => arrayF (a.1, .int 1, a.2.2)) := refutedBy arrayF_iff arA (syW [nay, nay, yea])
theorem arrayF_wrong3 : ¬Law ArrayFAt (fun a => arrayF (a.1, a.2.1, none, a.2.2.2)) := refutedBy arrayF_iff (arA (some (.obj 2))) (syW [nay, nay, yea])
theorem arrayF_wrong4 : ¬Law ArrayFAt (fun a => arrayF (a.1, a.2.1, a.2.2.1, none)) := refutedBy arrayF_iff (arA none (some (.obj 4))) (syW [nay, nay, yea])
theorem arrayF_wrong5 : ¬Law ArrayFAt (fun a => do let o ← rawArray (a.1, a.2.1); synchronizedF (o, a.2.2)) := refutedBy arrayF_iff (arA (some (st "x"))) (syW [nay, nay, yea])

/-! ### make_property and what it makes -/
theorem makeProperty_wrong1 : ¬Law MakePropertyAt (fun n => sk "[]=" (makeProperty n)) := refutedBy makeProperty_iff (st "x") syW
/-- A property that is there is made anew. -/
theorem makeProperty_wrong2 : ¬Law MakePropertyAt (fun n => hear "[]" (err "KeyError") (makeProperty n)) := refutedBy makeProperty_iff (st "x") (syW (k := o 50))
theorem makeProperty_wrong3 : ¬Law MakePropertyAt (fun n => andV (V.list [cls "property", st "value"]) (makeProperty n)) := refutedBy makeProperty_iff (st "x") syW
/-- A keyword is a name as any other. -/
theorem makeProperty_wrong4 : ¬Law MakePropertyAt (fun n => passL "SyntaxError" (makeProperty n)) := refutedBy makeProperty_iff (st "from") syW
def pgW (v : A := int 5) (q : A := o 3) (s : A := ok) : World := slW [("acquire", .ok (mth "ac")), ("release", .ok (mth "re")), ("_obj", q), ("value", v), ("raw", o 60)] [("setattr", [s])]
def pgA : V × String := (me1, "value")
theorem propGet_wrong1 : ¬Law PropGetAt (fun a => sk "ac" (propGet a)) := refutedBy propGet_iff pgA pgW
/-- The lock stays taken behind an exception. -/
theorem propGet_wrong2 : ¬Law PropGetAt (fun a => do let _ ← me a.1 "acquire"; let o ← rd a.1 "_obj"; let v ← rd o a.2; let _ ← me a.1 "release"; return v) := refutedBy propGet_iff pgA (pgW ose)
theorem propGet_wrong3 : ¬Law PropGetAt (fun a => propGet (a.1, "raw")) := refutedBy propGet_iff pgA pgW
theorem propGet_wrong4 : ¬Law PropGetAt (fun a => passL "OSError" (propGet a)) := refutedBy propGet_iff pgA (pgW ose)
def psA : V × String × V := (me1, "value", .int 9)
theorem propSet_wrong1 : ¬Law PropSetAt (fun a => sk "re" (propSet a)) := refutedBy propSet_iff psA pgW
theorem propSet_wrong2 : ¬Law PropSetAt (fun a => do let _ ← me a.1 "acquire"; let o ← rd a.1 "_obj"; let _ ← sets o a.2.1 a.2.2; let _ ← me a.1 "release"; return .none) := refutedBy propSet_iff psA (pgW (s := ose))
theorem propSet_wrong3 : ¬Law PropSetAt (fun a => propSet (a.1, a.2.1, .int 0)) := refutedBy propSet_iff psA pgW
/-- The attribute of self, not of the object -/
theorem propSet_wrong4 : ¬Law PropSetAt (fun a => seeA "_obj" (.ok a.1) (propSet a)) := refutedBy propSet_iff psA pgW

/-! ### SynchronizedBase -/
def biW : World := slW [("RLock", .ok (mth "rl")), ("_lock", o 2), ("acquire", o 14), ("release", o 15)] [("get_context", [o 11]), ("rl", [o 13])]
def biA (l c : Option V := none) : V × V × Option V × Option V := (me1, .obj 5, l, c)
theorem baseInit_wrong1 : ¬Law BaseInitAt (fun a => nk "get_context" (baseInit a)) := refutedBy baseInit_iff biA biW
theorem baseInit_wrong2 : ¬Law BaseInitAt (fun a => baseInit (a.1, a.2.1, none, a.2.2.2)) := refutedBy baseInit_iff (biA (some (.obj 2))) biW
theorem baseInit_wrong3 : ¬Law BaseInitAt (fun a => baseInit (a.1, a.2.1, a.2.2.1, none)) := refutedBy baseInit_iff (biA none (some (.obj 4))) biW
theorem baseInit_wrong4 : ¬Law BaseInitAt (fun a => ns "release" (baseInit a)) := refutedBy baseInit_iff biA biW
theorem baseInit_wrong5 : ¬Law BaseInitAt (fun a => asA "release" "acquire" (baseInit a)) := refutedBy baseInit_iff biA biW
def bW (l : A := o 2) : World := slW [("_lock", l), ("_obj", o 5), ("__enter__", .ok (mth "en")), ("__exit__", .ok (mth "ex")), ("__name__", txt "Synchronized")] [("en", [yea]), ("ex", [o 16]), ("type", [o 9]), ("str", [txt "c_int(5)"])]
/-- self is given, as other context managers do. -/
theorem baseEnter_wrong1 : ¬Law BaseEnterAt (fun a => andV a (baseEnter a)) := refutedBy baseEnter_iff me1 bW
theorem baseEnter_wrong2 : ¬Law BaseEnterAt (fun a => sk "en" (baseEnter a)) := refutedBy baseEnter_iff me1 bW
theorem baseEnter_wrong3 : ¬Law BaseEnterAt (fun a => passL "OSError" (baseEnter a)) := refutedBy baseEnter_iff me1 (bW ose)
def beA : V × List V := (me1, [.obj 7, .obj 8, .none])
theorem baseExit_wrong1 : ¬Law BaseExitAt (fun a => andV .none (baseExit a)) := refutedBy baseExit_iff beA bW
theorem baseExit_wrong2 : ¬Law BaseExitAt (fun a => baseExit (a.1, [.none, .none, .none])) := refutedBy baseExit_iff beA bW
theorem baseExit_wrong3 : ¬Law BaseExitAt (fun a => passL "OSError" (baseExit a)) := refutedBy baseExit_iff beA (bW ose)
theorem baseReduce_wrong1 : ¬Law BaseReduceAt (fun a => sk "assert_spawning" (baseReduce a)) := refutedBy baseReduce_iff me1 bW
/-- The lock is not passed on. -/
theorem baseReduce_wrong2 : ¬Law BaseReduceAt (fun a => andV (V.list [cls "synchronized", V.list [.obj 5]]) (baseReduce a)) := refutedBy baseReduce_iff me1 bW
theorem baseReduce_wrong3 : ¬Law BaseReduceAt (fun a => asA "_lock" "_obj" (baseReduce a)) := refutedBy baseReduce_iff me1 bW
theorem getObj_wrong1 : ¬Law GetObjAt getLock := refutedBy getObj_iff me1 bW
theorem getObj_wrong2 : ¬Law GetObjAt (fun a => return a) := refutedBy getObj_iff me1 bW
/-- The content in the place of the object -/
theorem getObj_wrong3 : ¬Law GetObjAt (fun a => do rd (← getObj a) "value") := refutedBy getObj_iff me1 bW
theorem getLock_wrong1 : ¬Law GetLockAt getObj := refutedBy getLock_iff me1 bW
theorem getLock_wrong2 : ¬Law GetLockAt (fun a => return a) := refutedBy getLock_iff me1 bW
theorem getLock_wrong3 : ¬Law GetLockAt (fun a => passL "OSError" (getLock a)) := refutedBy getLock_iff me1 (bW ose)
theorem baseRepr_wrong1 : ¬Law BaseReprAt (fun a => do let v ← rd a "_obj"; let c ← lift (typeVal a); let n ← rd c "__name__"; let n ← lift (strA n); let t ← lift (strA v); return .str (cs "<" ++ (n ++ (cs " wrapper for " ++ (t ++ cs ">"))))) := refutedBy baseRepr_iff me1 bW
theorem baseRepr_wrong2 : ¬Law BaseReprAt (fun a => andV (st "<Synchronized wrapper for x>") (baseRepr a)) := refutedBy baseRepr_iff me1 bW
theorem baseRepr_wrong3 : ¬Law BaseReprAt (fun a => seeA "__name__" (txt "SynchronizedBase") (baseRepr a)) := refutedBy baseRepr_iff me1 bW

/-! ### SynchronizedArray -/
def alW (q : A := o 3) (g : A := o 17) (x : A := .ok .none) : World := slW [("_obj", q)] [("len", [int 4]), ("[]", [g]), ("[]=", [g]), ("with end", [x])]
theorem arrayLen_wrong1 : ¬Law ArrayLenAt (fun a => andV (.int 0) (arrayLen a)) := refutedBy arrayLen_iff me1 alW
/-- The lock is taken, as in the other methods. -/
theorem arrayLen_wrong2 : ¬Law ArrayLenAt (fun a => withL a (arrayLen a)) := refutedBy arrayLen_iff me1 alW
theorem arrayLen_wrong3 : ¬Law ArrayLenAt (fun a => passL "OSError" (arrayLen a)) := refutedBy arrayLen_iff me1 (alW ose)
def agA : V × V := (me1, .int 2)
/-- Without the lock -/
theorem arrayGet_wrong1 : ¬Law ArrayGetAt (fun a => do let o ← rd a.1 "_obj"; lift (itemGet o a.2)) := refutedBy arrayGet_iff agA alW
theorem arrayGet_wrong2 : ¬Law ArrayGetAt (fun a => arrayGet (a.1, .int 0)) := refutedBy arrayGet_iff agA alW
theorem arrayGet_wrong3 : ¬Law ArrayGetAt (fun a => passL "IndexError" (arrayGet a)) := refutedBy arrayGet_iff agA (alW (g := err "IndexError"))
/-- What __exit__() answers is not looked at: the exception always goes on. -/
theorem arrayGet_wrong4 : ¬Law ArrayGetAt (fun a => do let v ← withL a.1 (do let o ← rd a.1 "_obj"; lift (itemGet o a.2)); return v) := refutedBy arrayGet_iff agA (alW (g := err "IndexError") (x := yea))
/-- Every exception ends with the lock. -/
theorem arrayGet_wrong5 : ¬Law ArrayGetAt (fun a => hear "with end" yea (arrayGet a)) := refutedBy arrayGet_iff agA (alW (g := err "IndexError"))
def asT : V × V × V := (me1, .int 2, .int 9)
theorem arraySet_wrong1 : ¬Law ArraySetAt (fun a => do let o ← rd a.1 "_obj"; let _ ← lift (itemSet o a.2.1 a.2.2); return .none) := refutedBy arraySet_iff asT alW
theorem arraySet_wrong2 : ¬Law ArraySetAt (fun a => arraySet (a.1, a.2.2, a.2.1)) := refutedBy arraySet_iff asT alW
theorem arraySet_wrong3 : ¬Law ArraySetAt (fun a => passL "IndexError" (arraySet a)) := refutedBy arraySet_iff asT (alW (g := err "IndexError"))
theorem arraySet_wrong4 : ¬Law ArraySetAt (fun a => do let _ ← withL a.1 (do let o ← rd a.1 "_obj"; lift (itemSet o a.2.1 a.2.2)); return .none) := refutedBy arraySet_iff asT (alW (g := err "IndexError") (x := yea))
def sgA : V × V × V := (me1, .int 1, .int 3)
theorem sliceGet_wrong1 : ¬Law SliceGetAt (fun a => do let o ← rd a.1 "_obj"; lift (itemGet o (sliceV a.2.1 a.2.2))) := refutedBy sliceGet_iff sgA alW
/-- `[start:]` -/
theorem sliceGet_wrong2 : ¬Law SliceGetAt (fun a => sliceGet (a.1, a.2.1, .none)) := refutedBy sliceGet_iff sgA alW
theorem sliceGet_wrong3 : ¬Law SliceGetAt (fun a => arrayGet (a.1, a.2.1)) := refutedBy sliceGet_iff sgA alW
theorem sliceGet_wrong4 : ¬Law SliceGetAt (fun a => do let v ← withL a.1 (do let o ← rd a.1 "_obj"; lift (itemGet o (sliceV a.2.1 a.2.2))); return v) := refutedBy sliceGet_iff sgA (alW (g := err "TypeError") (x := yea))
def ssA : V × V × V × V := (me1, .int 1, .int 3, .obj 9)
theorem sliceSet_wrong1 : ¬Law SliceSetAt (fun a => do let o ← rd a.1 "_obj"; let _ ← lift (itemSet o (sliceV a.2.1 a.2.2.1) a.2.2.2); return .none) := refutedBy sliceSet_iff ssA alW
theorem sliceSet_wrong2 : ¬Law SliceSetAt (fun a => sliceSet (a.1, .none, a.2.2)) := refutedBy sliceSet_iff ssA alW
theorem sliceSet_wrong3 : ¬Law SliceSetAt (fun a => arraySet (a.1, a.2.1, a.2.2.2)) := refutedBy sliceSet_iff ssA alW
theorem sliceSet_wrong4 : ¬Law SliceSetAt (fun a => do let _ ← withL a.1 (do let o ← rd a.1 "_obj"; lift (itemSet o (sliceV a.2.1 a.2.2.1) a.2.2.2)); return .none) := refutedBy sliceSet_iff ssA (alW (g := err "ValueError") (x := yea))

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Ct

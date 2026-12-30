import PyLean.TextLibs.Ha.Rest
import PyLean.TextLibs.Cs.Proxy

/-! Lib/multiprocessing/sharedctypes.py, CPython 3.15.2, over the outside: ctypes, the heap, the context, the locks, the two caches and self -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Ct

open PyLean PyLean.CoreLibs.Cli Cn
open PyLean.TextLibs.Bd (T)
open PyLean.Binary64 (F64)

/-! ### typecode_to_type -/
/-- The table (:25-33). c_longlong is c_long and c_ulonglong is c_ulong where both have 8 bytes. -/
def typecode : V → Option V
  | .str [99] => some (cls "<class 'ctypes.c_char'>") | .str [117] => some (cls "<class 'ctypes.c_wchar'>") | .str [98] => some (cls "<class 'ctypes.c_byte'>") | .str [66] => some (cls "<class 'ctypes.c_ubyte'>")
  | .str [104] => some (cls "<class 'ctypes.c_short'>") | .str [72] => some (cls "<class 'ctypes.c_ushort'>") | .str [105] => some (cls "<class 'ctypes.c_int'>") | .str [73] => some (cls "<class 'ctypes.c_uint'>")
  | .str [108] => some (cls "<class 'ctypes.c_long'>") | .str [76] => some (cls "<class 'ctypes.c_ulong'>") | .str [113] => some (cls "<class 'ctypes.c_long'>") | .str [81] => some (cls "<class 'ctypes.c_ulong'>")
  | .str [102] => some (cls "<class 'ctypes.c_float'>") | .str [100] => some (cls "<class 'ctypes.c_double'>") | _ => none
def noKeyX (v : V) (n : T) : X := typeX (cs "cannot use '" ++ (kindName v ++ (cs "' as a dict key (unhashable type: '" ++ (n ++ cs "')"))))
/-- `typecode_to_type.get(v, v)` -/
def typeOf (v : V) : M V := match noHash v with | some n => raise (noKeyX v n) | none => return (typecode v).getD v
def TypeOf {β : Type} (v : V) (s : S) (y : R β) (K : V → S → Prop) : Prop := (∀ n, noHash v = some n → y = (.error (builtinX "TypeError" [] (cs "cannot use '" ++ (kindName v ++ (cs "' as a dict key (unhashable type: '" ++ (n ++ cs "')"))))), s)) ∧
  (noHash v = none → (∀ c, typecode v = some c → K c s) ∧ (typecode v = none → K v s))
theorem typeOf_iff {β : Type} {v w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : TypeOf v s y K ↔ y = Then (typeOf v w s) k := by
  unfold TypeOf typeOf; cases noHash v with
  | some n => exact ⟨fun g => g.1 n rfl, fun g => ⟨fun _ e => (by cases e; exact g), fun e => by cases e⟩⟩
  | none => cases typecode v with
    | some c => exact Iff.trans ⟨fun g => (g.2 rfl).1 c rfl, fun g => ⟨fun _ e => (by cases e), fun _ => ⟨fun _ e => (by cases e; exact g), fun e => by cases e⟩⟩⟩ (h _ _)
    | none => exact Iff.trans ⟨fun g => (g.2 rfl).2 rfl, fun g => ⟨fun _ e => (by cases e), fun _ => ⟨fun _ e => (by cases e), fun _ => g⟩⟩⟩ (h _ _)

/-! ### `a * b` for a count b -/
def noIndex (n : Int) : Prop := n < -9223372036854775808 ∨ 9223372036854775807 < n
instance {n} : Decidable (noIndex n) := inferInstanceAs (Decidable (_ ∨ _))
def indexX : X := builtinX "OverflowError" ["ArithmeticError"] (cs "cannot fit 'int' into an index-sized integer")
/-- A text, bytes and a tuple are repeated: b must have an index. -/
def timesV (a b : V) (n : Int) : Except X V := match kdOf a with
  | .num i => .ok (.int (i * n)) | .flt x => asF n (F64.mul x) | .str t => if noIndex n then .error indexX else .ok (.str (List.replicate n.toNat t).flatten) | .raw t => if noIndex n then .error indexX else .ok (.dict (.cons (.meth (kindName a)) (.cons (.str (List.replicate n.toNat t).flatten) .nil)))
  | .tup l => if noIndex n then .error indexX else .ok (V.list (List.replicate n.toNat l).flatten) | .lst _ => .error badShape | .other => .error (noOpX "*" a b)
/-- An object on one of the sides is asked; else b is an int or a bool. -/
def mulM (a b : V) : M V := if isObj a = true ∨ isObj b = true then call "*" [a, b] else match numOf b with | none => raise badShape | some n => fun _ s => (timesV a b n, s)
def TimesV (a b : V) (n : Int) (r : Except X V) : Prop := (∀ i, kdOf a = .num i → r = .ok (.int (i * n))) ∧ (∀ x, kdOf a = .flt x → ((F64.ofInt n).isInf = true → r = .error (builtinX "OverflowError" ["ArithmeticError"] (cs "int too large to convert to float"))) ∧ (¬(F64.ofInt n).isInf = true → r = .ok (fltV (F64.mul x (F64.ofInt n))))) ∧
  (∀ t, kdOf a = .str t → (noIndex n → r = .error indexX) ∧ (¬noIndex n → r = .ok (.str (List.replicate n.toNat t).flatten))) ∧ (∀ t, kdOf a = .raw t → (noIndex n → r = .error indexX) ∧ (¬noIndex n → r = .ok (.dict (V.list [.meth (kindName a), .str (List.replicate n.toNat t).flatten])))) ∧ (∀ l, kdOf a = .tup l → (noIndex n → r = .error indexX) ∧ (¬noIndex n → r = .ok (V.list (List.replicate n.toNat l).flatten))) ∧
  (∀ l, kdOf a = .lst l → r = .error badShape) ∧ (kdOf a = .other → r = .error (typeX (cs "unsupported operand type(s) for *: '" ++ (kindName a ++ (cs "' and '" ++ (kindName b ++ cs "'"))))))
theorem timesV_iff {a b n r} : TimesV a b n r ↔ r = timesV a b n := by
  unfold TimesV timesV asF; cases kdOf a <;> simp [bigX, noOpX, V.list, typeX] <;> split <;> simp_all
def MulAt {β : Type} (a b : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := (isObj a = true ∨ isObj b = true → On (w.ask "*" [a, b] s) y K) ∧ (¬(isObj a = true ∨ isObj b = true) → (numOf b = none → y = (.error badShape, s)) ∧ ∀ n, numOf b = some n → ∀ r, TimesV a b n r → (∀ v, r = .ok v → K v s) ∧ ∀ e, r = .error e → y = (.error e, s))
theorem mulAt_iff {β : Type} {a b w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : MulAt a b w s y K ↔ y = Then (mulM a b w s) k := by
  unfold MulAt mulM; rw [ite_run, then_ite]; refine if_iff (on_iff h) ?_
  cases numOf b with
  | none => exact ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, fun _ e => by cases e⟩⟩
  | some n =>
    refine Iff.trans ⟨fun g => g.2 n rfl, fun g => ⟨fun e => (by cases e), fun _ e => (by cases e; exact g)⟩⟩ ?_
    rw [one_iff fun _ => timesV_iff]; dsimp only; cases timesV a b n with
    | ok v => exact Iff.trans ⟨fun g => g.1 v rfl, fun g => ⟨fun _ e => (by cases e; exact g), fun _ e => by cases e⟩⟩ (h _ _)
    | error e => exact ⟨fun g => g.2 e rfl, fun g => ⟨fun _ q => (by cases q), fun _ q => by cases q; exact g⟩⟩

/-! ### `isinstance(v, int)`: a bool is an int. -/
def isIntM (v : V) : M Bool := if isObj v = true then isInst v "int" else return (numOf v).isSome
def IsIntAt {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := (isObj v = true → IsInst v "int" w s y K) ∧ (¬isObj v = true → K (numOf v).isSome s)
theorem isIntM_iff {β : Type} {v w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : IsIntAt v w s y K ↔ y = Then (isIntM v w s) k := by unfold IsIntAt isIntM; rw [ite_run, then_ite]; exact if_iff (isInst_iff h) (h _ _)

/-! ### hasattr(v, 'acquire'), the attribute whose name is a parameter -/
/-- No value of the interpreter that is no object has this method. -/
def hasIt (v : V) : M Bool := if isObj v = true then Ut.hasT v (cs "acquire") else return false
def HasIt {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := (isObj v = true → Ut.HasT v (cs "acquire") w s y K) ∧ (¬isObj v = true → K false s)
theorem hasIt_iff {β : Type} {v w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : HasIt v w s y K ↔ y = Then (hasIt v w s) k := by unfold HasIt hasIt; rw [ite_run, then_ite]; exact if_iff (Ut.hasT_iff h) (h _ _)

/-! ### `exec(template % ((name,)*7), d)` and then `d[name]` -/
def keywords : List String := ["False", "None", "True", "and", "as", "assert", "async", "await", "break", "class", "continue", "def", "del", "elif", "else", "except", "finally", "for", "from", "global", "if", "import", "in", "is", "lambda", "nonlocal", "not", "or", "pass", "raise", "return", "try", "while", "with", "yield"]
/-- ASCII letters, digits and `_`, no digit at the start, and not `__debug__`, which has an error of its own -/
def isName (t : T) : Prop := t ≠ [] ∧ t ≠ cs "__debug__" ∧ (∀ c ∈ t, 97 ≤ c ∧ c ≤ 122 ∨ 65 ≤ c ∧ c ≤ 90 ∨ c = 95 ∨ 48 ≤ c ∧ c ≤ 57) ∧ ∀ c, t.head? = some c → ¬(48 ≤ c ∧ c ≤ 57)
instance {t} : Decidable (isName t) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))
def syntaxX : X := builtinX "SyntaxError" [] (cs "invalid syntax (<string>, line 5)")
/-- The property of a name: propGet and propSet are its two functions. A keyword is no name of an attribute. -/
def templateM (n : V) : M V := match n with
  | .str t => if keywords.any (fun k => decide (cs k = t)) = true then raise syntaxX else if isName t then return V.list [cls "property", .str t] else raise badShape
  | _ => raise badShape
def TemplateAt {β : Type} (n : V) (s : S) (y : R β) (K : V → S → Prop) : Prop := (∀ t, n = .str t → ((∃ k ∈ keywords, cs k = t) → y = (.error (builtinX "SyntaxError" [] (cs "invalid syntax (<string>, line 5)")), s)) ∧ ((¬∃ k ∈ keywords, cs k = t) → (isName t → K (V.list [cls "property", .str t]) s) ∧ (¬isName t → y = (.error badShape, s)))) ∧
  ((∀ t, n ≠ .str t) → y = (.error badShape, s))
theorem templateM_iff {β : Type} {n w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : TemplateAt n s y K ↔ y = Then (templateM n w s) k := by
  have e : ∀ t, (∃ k ∈ keywords, cs k = t) ↔ keywords.any (fun k => decide (cs k = t)) = true := fun t => by simp
  unfold TemplateAt templateM; cases n with
  | str t =>
    refine Iff.trans ⟨fun g => g.1 t rfl, fun g => ⟨fun _ e => (by cases e; exact g), fun q => absurd rfl (q t)⟩⟩ ?_
    dsimp only; rw [e, ite_run, then_ite]; refine if_iff Iff.rfl ?_; rw [ite_run, then_ite]; exact if_iff (h _ _) Iff.rfl
  | _ => exact ⟨fun g => g.2 fun _ e => (by cases e), fun g => ⟨fun _ e => (by cases e), fun _ => g⟩⟩
/-- d with p for the key n: a key that is there keeps its place. -/
def putKey (d : List (V × V)) (n p : V) : List (V × V) := if d.any (fun x => decide (x.1 = n)) = true then d.map fun x => if x.1 = n then (n, p) else x else d ++ [(n, p)]
def dictV (d : List (V × V)) : V := .dict (V.list (d.map fun x => V.list [x.1, x.2]))
/-- `v[i:j]` as a key -/
def sliceV (i j : V) : V := V.list [cls "slice", i, j, .none]
macro_rules | `(tactic| cz1) => `(tactic| first
  | with_reducible refine step_iff (fun _ h => nowM_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => typeOf_iff h) fun _ _ => ?_
  | with_reducible exact last_iff (mulAt_iff fun _ _ => Iff.rfl)
  | with_reducible refine step_iff (fun _ h => mulAt_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => isIntM_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => hasIt_iff h) fun _ _ => ?_
  | with_reducible refine step_iff (fun _ h => templateM_iff h) fun _ _ => ?_)

/-- rebuild_ctype (:140-147); a is type_, wrapper and length. -/
def rebuildCtype (a : V × V × V) : L V := do if a.2.2 = V.none then do let t := a.1; let _ ← fn "_ForkingPickler.register" [t, cls "reduce_ctype"] []; let b ← me a.2.1 "create_memoryview" [] []; let o ← me t "from_buffer" [b] []; let _ ← sets o "_wrapper" a.2.1; return o else do let t ← lift (mulM a.1 a.2.2); let _ ← fn "_ForkingPickler.register" [t, cls "reduce_ctype"] []; let b ← me a.2.1 "create_memoryview" [] []; let o ← me t "from_buffer" [b] []; let _ ← sets o "_wrapper" a.2.1; return o
def RebuildCtypeAt (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := (a.2.2 = V.none → let t := a.1; On (w.ask "_ForkingPickler.register" [t, cls "reduce_ctype"] s []) y fun _ s => MethK a.2.1 "create_memoryview" [] [] w s y fun b s => MethK t "from_buffer" [b] [] w s y fun o s => Put o "_wrapper" a.2.1 w s y fun s => y = (.ok o, s)) ∧ (¬(a.2.2 = V.none) → MulAt a.1 a.2.2 w s y fun t s => On (w.ask "_ForkingPickler.register" [t, cls "reduce_ctype"] s []) y fun _ s => MethK a.2.1 "create_memoryview" [] [] w s y fun b s => MethK t "from_buffer" [b] [] w s y fun o s => Put o "_wrapper" a.2.1 w s y fun s => y = (.ok o, s))
theorem rebuildCtype_iff {a w s y} : RebuildCtypeAt a w s y ↔ Gives (rebuildCtype a) w s y := by unfold RebuildCtypeAt rebuildCtype; cz

/-- _new_value (:39-47). `raise … from e` stands in the log with both exceptions. -/
def newValue (t : V) : L V := do match ← tryL (do let z ← fn "ctypes.sizeof" [t] []; return z) ["TypeError"] with | .inl e => (do let _ ← fn "raise from" [excObj (builtinX "TypeError" [] (cs "bad typecode (must be a ctypes type or one of c, b, B, u, h, H, i, I, l, L, q, Q, f or d)")), excObj e] []; fail (builtinX "TypeError" [] (cs "bad typecode (must be a ctypes type or one of c, b, B, u, h, H, i, I, l, L, q, Q, f or d)"))) | .inr z => (do let p ← fn "heap.BufferWrapper" [z] []; rebuildCtype (t, p, .none))
def NewValueAt (t : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z0 : R V => On (w.ask "ctypes.sizeof" [t] s []) z0 fun z s => z0 = (.ok z, s)) ["TypeError"] y (fun e s => On (w.ask "raise from" [excObj (builtinX "TypeError" [] (cs "bad typecode (must be a ctypes type or one of c, b, B, u, h, H, i, I, l, L, q, Q, f or d)")), excObj e] s []) y fun _ s => y = (.error (builtinX "TypeError" [] (cs "bad typecode (must be a ctypes type or one of c, b, B, u, h, H, i, I, l, L, q, Q, f or d)")), s)) fun z s => On (w.ask "heap.BufferWrapper" [z] s []) y fun p s => RebuildCtypeAt (t, p, .none) w s y
theorem newValue_iff {t w s y} : NewValueAt t w s y ↔ Gives (newValue t) w s y := by unfold NewValueAt newValue; repeat' (first | cz1 | exact rebuildCtype_iff | refine behind_iff (fun _ => rebuildCtype_iff) fun _ _ => ?_)

/-- RawValue (:49-57); a is typecode_or_type and args. -/
def rawValue (a : V × List V) : L V := do let t ← lift (typeOf a.1); let o ← newValue t; let p ← fn "ctypes.addressof" [o] []; let z ← fn "ctypes.sizeof" [o] []; let _ ← fn "ctypes.memset" [p, .int 0, z] []; let _ ← me o "__init__" a.2 []; return o
def RawValueAt (a : V × List V) (w : World) (s : S) (y : R V) : Prop := TypeOf a.1 s y fun t s => Behind (NewValueAt t w s) y fun o s => On (w.ask "ctypes.addressof" [o] s []) y fun p s => On (w.ask "ctypes.sizeof" [o] s []) y fun z s => On (w.ask "ctypes.memset" [p, .int 0, z] s []) y fun _ s => MethK o "__init__" a.2 [] w s y fun _ s => y = (.ok o, s)
theorem rawValue_iff {a w s y} : RawValueAt a w s y ↔ Gives (rawValue a) w s y := by unfold RawValueAt rawValue; repeat' (first | cz1 | exact newValue_iff | refine behind_iff (fun _ => newValue_iff) fun _ _ => ?_)

/-- RawArray (:59-73); a is typecode_or_type and size_or_initializer. -/
def rawArray (a : V × V) : L V := do let t ← lift (typeOf a.1); let b ← lift (isIntM a.2); if b = true then do let t ← lift (mulM t a.2); let o ← newValue t; let p ← fn "ctypes.addressof" [o] []; let z ← fn "ctypes.sizeof" [o] []; let _ ← fn "ctypes.memset" [p, .int 0, z] []; return o else do let n ← lift (lenZ a.2); let t ← lift (mulM t (.int n)); let o ← newValue t; let f ← rd o "__init__"; let _ ← starOnly f a.2 (.dict .nil) []; return o
def RawArrayAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := TypeOf a.1 s y fun t s => IsIntAt a.2 w s y fun b s => (b = true → MulAt t a.2 w s y fun t s => Behind (NewValueAt t w s) y fun o s => On (w.ask "ctypes.addressof" [o] s []) y fun p s => On (w.ask "ctypes.sizeof" [o] s []) y fun z s => On (w.ask "ctypes.memset" [p, .int 0, z] s []) y fun _ s => y = (.ok o, s)) ∧ (¬(b = true) → LenZ a.2 w s y fun n s => MulAt t (.int n) w s y fun t s => Behind (NewValueAt t w s) y fun o s => ReadP o "__init__" w s y fun f s => Behind (StarOnly f a.2 (.dict .nil) [] w s) y fun _ s => y = (.ok o, s))
theorem rawArray_iff {a w s y} : RawArrayAt a w s y ↔ Gives (rawArray a) w s y := by unfold RawArrayAt rawArray; repeat' (first | cz1 | exact newValue_iff | exact starOnly_iff | refine behind_iff (fun _ => newValue_iff) fun _ _ => ?_ | refine behind_iff (fun _ => starOnly_iff) fun _ _ => ?_)

/-- make_property (:153-160) -/
def makeProperty (n : V) : L V := do match ← tryL (do let p ← fn "[]" [(cls "prop_cache"), n] []; return p) ["KeyError"] with | .inl _e => (do let p ← lift (templateM n); let _ ← fn "[]=" [(cls "prop_cache"), n, p] []; return p) | .inr p => (return p)
def MakePropertyAt (n : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z1 : R V => On (w.ask "[]" [(cls "prop_cache"), n] s []) z1 fun p s => z1 = (.ok p, s)) ["KeyError"] y (fun _e s => TemplateAt n s y fun p s => On (w.ask "[]=" [(cls "prop_cache"), n, p] s []) y fun _ s => y = (.ok p, s)) fun p s => y = (.ok p, s)
theorem makeProperty_iff {n w s y} : MakePropertyAt n w s y ↔ Gives (makeProperty n) w s y := by unfold MakePropertyAt makeProperty; cz

/-- The class for a structure or union c (:120-126) -/
def classFor (c : V) : L V := do match ← tryL (do let k ← fn "[]" [(cls "class_cache"), c] []; return k) ["KeyError"] with | .inl e => (do let fs ← rd c "_fields_"; let ns ← forL fs ([] : List V) (fun ns f => do let m ← lift (elemM f 0); return (ns ++ [m])); let d ← forL (V.list ns) ([] : List (V × V)) (fun d n => do let p ← makeProperty n; return (putKey d n p)); let m ← rd c "__name__"; let m ← lift (plusM "+" (.str (cs "Synchronized")) m); let i ← lift nowM; let k ← fn "type" [m, V.list [cls "SynchronizedBase"], .dict (V.list [.int i, .int 0, dictV d])] (handling e); let _ ← fn "[]=" [(cls "class_cache"), c, k] []; return k) | .inr k => (return k)
def ClassForAt (c : V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z4 : R V => On (w.ask "[]" [(cls "class_cache"), c] s []) z4 fun k s => z4 = (.ok k, s)) ["KeyError"] y (fun e s => ReadP c "_fields_" w s y fun fs s => For fs ([] : List V) (fun ns f s (z2 : R (List V)) => ElemAt f 0 w s z2 fun m s => z2 = (.ok (ns ++ [m]), s)) w s y fun ns s => For (V.list ns) ([] : List (V × V)) (fun d n s (z3 : R (List (V × V))) => Behind (MakePropertyAt n w s) z3 fun p s => z3 = (.ok (putKey d n p), s)) w s y fun d s => ReadP c "__name__" w s y fun m s => PlusAt "+" (.str (cs "Synchronized")) m w s y fun m s => NowAt s y fun i s => On (w.ask "type" [m, V.list [cls "SynchronizedBase"], .dict (V.list [.int i, .int 0, dictV d])] s (handling e)) y fun k s => On (w.ask "[]=" [(cls "class_cache"), c, k] s []) y fun _ s => y = (.ok k, s)) fun k s => y = (.ok k, s)
theorem classFor_iff {c w s y} : ClassForAt c w s y ↔ Gives (classFor c) w s y := by unfold ClassForAt classFor; repeat' (first | cz1 | exact makeProperty_iff | refine behind_iff (fun _ => makeProperty_iff) fun _ _ => ?_)

/-- synchronized() behind the context (:112-127); a is obj, lock and ctx. -/
def syncIn (a : V × V × V) : L V := do let c := a.2.2; let b ← lift (isInst a.1 "ctypes._SimpleCData"); if b = true then do let r ← fn "Synchronized" [a.1, a.2.1, c] []; return r else do let b ← lift (isInst a.1 "ctypes.Array"); if b = true then do let t ← rd a.1 "_type_"; if t = cls "<class 'ctypes.c_char'>" then do let r ← fn "SynchronizedString" [a.1, a.2.1, c] []; return r else do let r ← fn "SynchronizedArray" [a.1, a.2.1, c] []; return r else do let t ← lift (typeVal a.1); let k ← classFor t; let r ← app k [a.1, a.2.1, c] []; return r
def SyncInAt (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := let c := a.2.2; IsInst a.1 "ctypes._SimpleCData" w s y fun b s => (b = true → On (w.ask "Synchronized" [a.1, a.2.1, c] s []) y fun r s => y = (.ok r, s)) ∧ (¬(b = true) → IsInst a.1 "ctypes.Array" w s y fun b s => (b = true → ReadP a.1 "_type_" w s y fun t s => (t = cls "<class 'ctypes.c_char'>" → On (w.ask "SynchronizedString" [a.1, a.2.1, c] s []) y fun r s => y = (.ok r, s)) ∧ (¬(t = cls "<class 'ctypes.c_char'>") → On (w.ask "SynchronizedArray" [a.1, a.2.1, c] s []) y fun r s => y = (.ok r, s))) ∧ (¬(b = true) → TypeVal a.1 w s y fun t s => Behind (ClassForAt t w s) y fun k s => Called k [a.1, a.2.1, c] [] w s y fun r s => y = (.ok r, s)))
theorem syncIn_iff {a w s y} : SyncInAt a w s y ↔ Gives (syncIn a) w s y := by unfold SyncInAt syncIn; repeat' (first | cz1 | exact classFor_iff | refine behind_iff (fun _ => classFor_iff) fun _ _ => ?_)

/-- synchronized (:108-127); a is obj, lock and ctx. -/
def synchronizedF (a : V × Option V × Option V) : L V := do let lock := dflt a.2.1 .none; let ctx := dflt a.2.2 .none; let b ← lift (isInst a.1 "SynchronizedBase"); if b = true then fail (builtinX "AssertionError" [] (cs "object already synchronized")) else do if (← is ctx) = true then do let c := ctx; syncIn (a.1, lock, c) else do let c ← fn "get_context" [] []; syncIn (a.1, lock, c)
def SynchronizedFAt (a : V × Option V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ lock, Arg a.2.1 .none lock → ∀ ctx, Arg a.2.2 .none ctx → IsInst a.1 "SynchronizedBase" w s y fun b s => (b = true → y = (.error (builtinX "AssertionError" [] (cs "object already synchronized")), s)) ∧ (¬(b = true) → Truth ctx w s y fun b5 s => (b5 = true → let c := ctx; SyncInAt (a.1, lock, c) w s y) ∧ (¬b5 = true → On (w.ask "get_context" [] s []) y fun c s => SyncInAt (a.1, lock, c) w s y))
theorem synchronizedF_iff {a w s y} : SynchronizedFAt a w s y ↔ Gives (synchronizedF a) w s y := by unfold SynchronizedFAt synchronizedF; rw [one_iff fun _ => arg_iff, one_iff fun _ => arg_iff]; repeat' (first | cz1 | exact syncIn_iff | refine behind_iff (fun _ => syncIn_iff) fun _ _ => ?_)

/-- Value and Array behind the raw object (:80-87, :94-101); a is obj, lock and ctx. -/
def wrapped (a : V × Option V × Option V) : L V := do let lock := dflt a.2.1 (.bool true); let ctx := dflt a.2.2 .none; if lock = V.bool false then return a.1 else do let i ← lift (inN lock (V.list [.bool true, .none])); if i = true then do if (← is ctx) = true then do let c := ctx; let l ← me c "RLock" [] []; let h ← lift (hasIt l); if h = true then synchronizedF (a.1, some l, some c) else do let t ← lift (pctA l); fail (builtinX "AttributeError" [] (t ++ cs " has no method 'acquire'")) else do let c ← fn "get_context" [] []; let l ← me c "RLock" [] []; let h ← lift (hasIt l); if h = true then synchronizedF (a.1, some l, some c) else do let t ← lift (pctA l); fail (builtinX "AttributeError" [] (t ++ cs " has no method 'acquire'")) else do let h ← lift (hasIt lock); if h = true then synchronizedF (a.1, some lock, some ctx) else do let t ← lift (pctA lock); fail (builtinX "AttributeError" [] (t ++ cs " has no method 'acquire'"))
def WrappedAt (a : V × Option V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ lock, Arg a.2.1 (.bool true) lock → ∀ ctx, Arg a.2.2 .none ctx → (lock = V.bool false → y = (.ok a.1, s)) ∧ (¬(lock = V.bool false) → InN lock (V.list [.bool true, .none]) w s y fun i s => (i = true → Truth ctx w s y fun b6 s => (b6 = true → let c := ctx; MethK c "RLock" [] [] w s y fun l s => HasIt l w s y fun h s => (h = true → SynchronizedFAt (a.1, some l, some c) w s y) ∧ (¬(h = true) → PctA l w s y fun t s => y = (.error (builtinX "AttributeError" [] (t ++ cs " has no method 'acquire'")), s))) ∧ (¬b6 = true → On (w.ask "get_context" [] s []) y fun c s => MethK c "RLock" [] [] w s y fun l s => HasIt l w s y fun h s => (h = true → SynchronizedFAt (a.1, some l, some c) w s y) ∧ (¬(h = true) → PctA l w s y fun t s => y = (.error (builtinX "AttributeError" [] (t ++ cs " has no method 'acquire'")), s)))) ∧ (¬(i = true) → HasIt lock w s y fun h s => (h = true → SynchronizedFAt (a.1, some lock, some ctx) w s y) ∧ (¬(h = true) → PctA lock w s y fun t s => y = (.error (builtinX "AttributeError" [] (t ++ cs " has no method 'acquire'")), s))))
theorem wrapped_iff {a w s y} : WrappedAt a w s y ↔ Gives (wrapped a) w s y := by unfold WrappedAt wrapped; rw [one_iff fun _ => arg_iff, one_iff fun _ => arg_iff]; repeat' (first | cz1 | exact synchronizedF_iff | refine behind_iff (fun _ => synchronizedF_iff) fun _ _ => ?_)

/-- Value (:75-87); a is typecode_or_type, args, lock and ctx. -/
def valueF (a : V × List V × Option V × Option V) : L V := do let o ← rawValue (a.1, a.2.1); wrapped (o, a.2.2)
def ValueFAt (a : V × List V × Option V × Option V) (w : World) (s : S) (y : R V) : Prop := Behind (RawValueAt (a.1, a.2.1) w s) y fun o s => WrappedAt (o, a.2.2) w s y
theorem valueF_iff {a w s y} : ValueFAt a w s y ↔ Gives (valueF a) w s y := by unfold ValueFAt valueF; repeat' (first | cz1 | exact rawValue_iff | exact wrapped_iff | refine behind_iff (fun _ => rawValue_iff) fun _ _ => ?_ | refine behind_iff (fun _ => wrapped_iff) fun _ _ => ?_)

/-- Array (:89-101); a is typecode_or_type, size_or_initializer, lock and ctx. -/
def arrayF (a : V × V × Option V × Option V) : L V := do let o ← rawArray (a.1, a.2.1); wrapped (o, a.2.2)
def ArrayFAt (a : V × V × Option V × Option V) (w : World) (s : S) (y : R V) : Prop := Behind (RawArrayAt (a.1, a.2.1) w s) y fun o s => WrappedAt (o, a.2.2) w s y
theorem arrayF_iff {a w s y} : ArrayFAt a w s y ↔ Gives (arrayF a) w s y := by unfold ArrayFAt arrayF; repeat' (first | cz1 | exact rawArray_iff | exact wrapped_iff | refine behind_iff (fun _ => rawArray_iff) fun _ _ => ?_ | refine behind_iff (fun _ => wrapped_iff) fun _ _ => ?_)

/-- copy (:103-106) -/
def copyF (o : V) : L V := do let t ← lift (typeVal o); let n ← newValue t; let p ← fn "ctypes.pointer" [n] []; let _ ← fn "[]=" [p, .int 0, o] []; return n
def CopyFAt (o : V) (w : World) (s : S) (y : R V) : Prop := TypeVal o w s y fun t s => Behind (NewValueAt t w s) y fun n s => On (w.ask "ctypes.pointer" [n] s []) y fun p s => On (w.ask "[]=" [p, .int 0, o] s []) y fun _ s => y = (.ok n, s)
theorem copyF_iff {o w s y} : CopyFAt o w s y ↔ Gives (copyF o) w s y := by unfold CopyFAt copyF; repeat' (first | cz1 | exact newValue_iff | refine behind_iff (fun _ => newValue_iff) fun _ _ => ?_)

/-- reduce_ctype (:133-138) -/
def reduceCtype (o : V) : L V := do let _ ← fn "assert_spawning" [o] []; let b ← lift (isInst o "ctypes.Array"); if b = true then do let t ← rd o "_type_"; let p ← rd o "_wrapper"; let n ← rd o "_length_"; return (V.list [cls "rebuild_ctype", V.list [t, p, n]]) else do let t ← lift (typeVal o); let p ← rd o "_wrapper"; return (V.list [cls "rebuild_ctype", V.list [t, p, V.none]])
def ReduceCtypeAt (o : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "assert_spawning" [o] s []) y fun _ s => IsInst o "ctypes.Array" w s y fun b s => (b = true → ReadP o "_type_" w s y fun t s => ReadP o "_wrapper" w s y fun p s => ReadP o "_length_" w s y fun n s => y = (.ok (V.list [cls "rebuild_ctype", V.list [t, p, n]]), s)) ∧ (¬(b = true) → TypeVal o w s y fun t s => ReadP o "_wrapper" w s y fun p s => y = (.ok (V.list [cls "rebuild_ctype", V.list [t, p, V.none]]), s))
theorem reduceCtype_iff {o w s y} : ReduceCtypeAt o w s y ↔ Gives (reduceCtype o) w s y := by unfold ReduceCtypeAt reduceCtype; cz

/-- The first function of the template (:163-168), for the name a.2: what is read from the property -/
def propGet (a : V × String) : L V := do let _ ← me a.1 "acquire" [] []; do match ← tryL (do let o ← rd a.1 "_obj"; let v ← rd o a.2; return v) ["BaseException"] with | .inl e => (do let _ ← me a.1 "release" [] (handling e); fail (e)) | .inr v => (do let _ ← me a.1 "release" [] []; return v)
def PropGetAt (a : V × String) (w : World) (s : S) (y : R V) : Prop := MethK a.1 "acquire" [] [] w s y fun _ s => Caught (fun z7 : R V => ReadP a.1 "_obj" w s z7 fun o s => ReadP o a.2 w s z7 fun v s => z7 = (.ok v, s)) ["BaseException"] y (fun e s => MethK a.1 "release" [] (handling e) w s y fun _ s => y = (.error (e), s)) fun v s => MethK a.1 "release" [] [] w s y fun _ s => y = (.ok v, s)
theorem propGet_iff {a w s y} : PropGetAt a w s y ↔ Gives (propGet a) w s y := by unfold PropGetAt propGet; cz

/-- The second function of the template (:169-174): an assignment to the property -/
def propSet (a : V × String × V) : L V := do let _ ← me a.1 "acquire" [] []; do match ← tryL (do let o ← rd a.1 "_obj"; let _ ← sets o a.2.1 a.2.2; return V.none) ["BaseException"] with | .inl e => (do let _ ← me a.1 "release" [] (handling e); fail (e)) | .inr v => (do let _ ← me a.1 "release" [] []; return v)
def PropSetAt (a : V × String × V) (w : World) (s : S) (y : R V) : Prop := MethK a.1 "acquire" [] [] w s y fun _ s => Caught (fun z8 : R V => ReadP a.1 "_obj" w s z8 fun o s => Put o a.2.1 a.2.2 w s z8 fun s => z8 = (.ok V.none, s)) ["BaseException"] y (fun e s => MethK a.1 "release" [] (handling e) w s y fun _ s => y = (.error (e), s)) fun v s => MethK a.1 "release" [] [] w s y fun _ s => y = (.ok v, s)
theorem propSet_iff {a w s y} : PropSetAt a w s y ↔ Gives (propSet a) w s y := by unfold PropSetAt propSet; cz

/-- SynchronizedBase.__init__ (:187-195); a is self, obj, lock and ctx. -/
def baseInit (a : V × V × Option V × Option V) : L V := do let lock := dflt a.2.2.1 .none; let ctx := dflt a.2.2.2 .none; let _ ← sets a.1 "_obj" a.2.1; do if (← is lock) = true then do let _ ← sets a.1 "_lock" lock; let l ← rd a.1 "_lock"; let f ← rd l "acquire"; let _ ← sets a.1 "acquire" f; let l ← rd a.1 "_lock"; let f ← rd l "release"; let _ ← sets a.1 "release" f; return V.none else do if (← is ctx) = true then do let c := ctx; let l ← me c "RLock" [] []; let _ ← sets a.1 "_lock" l; let l ← rd a.1 "_lock"; let f ← rd l "acquire"; let _ ← sets a.1 "acquire" f; let l ← rd a.1 "_lock"; let f ← rd l "release"; let _ ← sets a.1 "release" f; return V.none else do let c ← fn "get_context" [] [(cs "force", .bool true)]; let l ← me c "RLock" [] []; let _ ← sets a.1 "_lock" l; let l ← rd a.1 "_lock"; let f ← rd l "acquire"; let _ ← sets a.1 "acquire" f; let l ← rd a.1 "_lock"; let f ← rd l "release"; let _ ← sets a.1 "release" f; return V.none
def BaseInitAt (a : V × V × Option V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ lock, Arg a.2.2.1 .none lock → ∀ ctx, Arg a.2.2.2 .none ctx → Put a.1 "_obj" a.2.1 w s y fun s => Truth lock w s y fun b10 s => (b10 = true → Put a.1 "_lock" lock w s y fun s => ReadP a.1 "_lock" w s y fun l s => ReadP l "acquire" w s y fun f s => Put a.1 "acquire" f w s y fun s => ReadP a.1 "_lock" w s y fun l s => ReadP l "release" w s y fun f s => Put a.1 "release" f w s y fun s => y = (.ok V.none, s)) ∧ (¬b10 = true → Truth ctx w s y fun b9 s => (b9 = true → let c := ctx; MethK c "RLock" [] [] w s y fun l s => Put a.1 "_lock" l w s y fun s => ReadP a.1 "_lock" w s y fun l s => ReadP l "acquire" w s y fun f s => Put a.1 "acquire" f w s y fun s => ReadP a.1 "_lock" w s y fun l s => ReadP l "release" w s y fun f s => Put a.1 "release" f w s y fun s => y = (.ok V.none, s)) ∧ (¬b9 = true → On (w.ask "get_context" [] s [(cs "force", .bool true)]) y fun c s => MethK c "RLock" [] [] w s y fun l s => Put a.1 "_lock" l w s y fun s => ReadP a.1 "_lock" w s y fun l s => ReadP l "acquire" w s y fun f s => Put a.1 "acquire" f w s y fun s => ReadP a.1 "_lock" w s y fun l s => ReadP l "release" w s y fun f s => Put a.1 "release" f w s y fun s => y = (.ok V.none, s)))
theorem baseInit_iff {a w s y} : BaseInitAt a w s y ↔ Gives (baseInit a) w s y := by unfold BaseInitAt baseInit; rw [one_iff fun _ => arg_iff, one_iff fun _ => arg_iff]; cz

/-- SynchronizedBase.__enter__ (:197-198) -/
def baseEnter (o : V) : L V := do let l ← rd o "_lock"; let r ← me l "__enter__" [] []; return r
def BaseEnterAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_lock" w s y fun l s => MethK l "__enter__" [] [] w s y fun r s => y = (.ok r, s)
theorem baseEnter_iff {o w s y} : BaseEnterAt o w s y ↔ Gives (baseEnter o) w s y := by unfold BaseEnterAt baseEnter; cz

/-- SynchronizedBase.__exit__ (:200-201) -/
def baseExit (a : V × List V) : L V := do let l ← rd a.1 "_lock"; let r ← me l "__exit__" a.2 []; return r
def BaseExitAt (a : V × List V) (w : World) (s : S) (y : R V) : Prop := ReadP a.1 "_lock" w s y fun l s => MethK l "__exit__" a.2 [] w s y fun r s => y = (.ok r, s)
theorem baseExit_iff {a w s y} : BaseExitAt a w s y ↔ Gives (baseExit a) w s y := by unfold BaseExitAt baseExit; cz

/-- SynchronizedBase.__reduce__ (:203-205) -/
def baseReduce (o : V) : L V := do let _ ← fn "assert_spawning" [o] []; let v ← rd o "_obj"; let l ← rd o "_lock"; return (V.list [cls "synchronized", V.list [v, l]])
def BaseReduceAt (o : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "assert_spawning" [o] s []) y fun _ s => ReadP o "_obj" w s y fun v s => ReadP o "_lock" w s y fun l s => y = (.ok (V.list [cls "synchronized", V.list [v, l]]), s)
theorem baseReduce_iff {o w s y} : BaseReduceAt o w s y ↔ Gives (baseReduce o) w s y := by unfold BaseReduceAt baseReduce; cz

/-- SynchronizedBase.get_obj (:207-208) -/
def getObj (o : V) : L V := do let r ← rd o "_obj"; return r
def GetObjAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_obj" w s y fun r s => y = (.ok r, s)
theorem getObj_iff {o w s y} : GetObjAt o w s y ↔ Gives (getObj o) w s y := by unfold GetObjAt getObj; cz

/-- SynchronizedBase.get_lock (:210-211) -/
def getLock (o : V) : L V := do let r ← rd o "_lock"; return r
def GetLockAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_lock" w s y fun r s => y = (.ok r, s)
theorem getLock_iff {o w s y} : GetLockAt o w s y ↔ Gives (getLock o) w s y := by unfold GetLockAt getLock; cz

/-- SynchronizedBase.__repr__ (:213-214). The compiler makes the text piece by piece: `_obj` is read behind the str() of the name. -/
def baseRepr (o : V) : L V := do let c ← lift (typeVal o); let n ← rd c "__name__"; let n ← lift (strA n); let v ← rd o "_obj"; let t ← lift (strA v); return (V.str (cs "<" ++ (n ++ (cs " wrapper for " ++ (t ++ cs ">")))))
def BaseReprAt (o : V) (w : World) (s : S) (y : R V) : Prop := TypeVal o w s y fun c s => ReadP c "__name__" w s y fun n s => StrA n w s y fun n s => ReadP o "_obj" w s y fun v s => StrA v w s y fun t s => y = (.ok (V.str (cs "<" ++ (n ++ (cs " wrapper for " ++ (t ++ cs ">"))))), s)
theorem baseRepr_iff {o w s y} : BaseReprAt o w s y ↔ Gives (baseRepr o) w s y := by unfold BaseReprAt baseRepr; cz

/-- SynchronizedArray.__len__ (:223-224) -/
def arrayLen (o : V) : L V := do let v ← rd o "_obj"; let n ← lift (lenZ v); return (V.int n)
def ArrayLenAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_obj" w s y fun v s => LenZ v w s y fun n s => y = (.ok (V.int n), s)
theorem arrayLen_iff {o w s y} : ArrayLenAt o w s y ↔ Gives (arrayLen o) w s y := by unfold ArrayLenAt arrayLen; cz

/-- SynchronizedArray.__getitem__ (:226-228) -/
def arrayGet (a : V × V) : L V := do let v ← withL a.1 (do let o ← rd a.1 "_obj"; let v ← lift (itemGet o a.2); return v); return v
def ArrayGetAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := WithL a.1 (fun s (z11 : R V) => ReadP a.1 "_obj" w s z11 fun o s => ItemGet o a.2 w s z11 fun v s => z11 = (.ok v, s)) w s y fun v s => y = (.ok v, s)
theorem arrayGet_iff {a w s y} : ArrayGetAt a w s y ↔ Gives (arrayGet a) w s y := by unfold ArrayGetAt arrayGet; cz

/-- SynchronizedArray.__setitem__ (:230-232) -/
def arraySet (a : V × V × V) : L V := do let _ ← withL a.1 (do let o ← rd a.1 "_obj"; let _ ← lift (itemSet o a.2.1 a.2.2); return V.none); return V.none
def ArraySetAt (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := WithL a.1 (fun s (z12 : R V) => ReadP a.1 "_obj" w s z12 fun o s => ItemSet o a.2.1 a.2.2 w s z12 fun s => z12 = (.ok V.none, s)) w s y fun _ s => y = (.ok V.none, s)
theorem arraySet_iff {a w s y} : ArraySetAt a w s y ↔ Gives (arraySet a) w s y := by unfold ArraySetAt arraySet; cz

/-- SynchronizedArray.__getslice__ (:234-236) -/
def sliceGet (a : V × V × V) : L V := do let v ← withL a.1 (do let o ← rd a.1 "_obj"; let v ← lift (itemGet o (sliceV a.2.1 a.2.2)); return v); return v
def SliceGetAt (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := WithL a.1 (fun s (z13 : R V) => ReadP a.1 "_obj" w s z13 fun o s => ItemGet o (sliceV a.2.1 a.2.2) w s z13 fun v s => z13 = (.ok v, s)) w s y fun v s => y = (.ok v, s)
theorem sliceGet_iff {a w s y} : SliceGetAt a w s y ↔ Gives (sliceGet a) w s y := by unfold SliceGetAt sliceGet; cz

/-- SynchronizedArray.__setslice__ (:238-240) -/
def sliceSet (a : V × V × V × V) : L V := do let _ ← withL a.1 (do let o ← rd a.1 "_obj"; let _ ← lift (itemSet o (sliceV a.2.1 a.2.2.1) a.2.2.2); return V.none); return V.none
def SliceSetAt (a : V × V × V × V) (w : World) (s : S) (y : R V) : Prop := WithL a.1 (fun s (z14 : R V) => ReadP a.1 "_obj" w s z14 fun o s => ItemSet o (sliceV a.2.1 a.2.2.1) a.2.2.2 w s z14 fun s => z14 = (.ok V.none, s)) w s y fun _ s => y = (.ok V.none, s)
theorem sliceSet_iff {a w s y} : SliceSetAt a w s y ↔ Gives (sliceSet a) w s y := by unfold SliceSetAt sliceSet; cz

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Ct

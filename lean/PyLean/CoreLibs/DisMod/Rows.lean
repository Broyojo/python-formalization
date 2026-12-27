import PyLean.CoreLibs.DisMod.Laws

/-! What the registry names for Lib/dis.py, first part: functions of bytes and numbers, the arguments, the formatter; each with wrong functions. -/

namespace PyLean.CoreLibs.DisMod

open PyLean PyLean.CoreLibs.Cli PyLean.CoreLibs.InspectMod

/-! ### Opcodes -/

/-- Wrong `_deoptop`: the opcode itself always; 0 without an entry; a negative number is refused; a negative number without an entry comes back from the front. Wrong `_get_cache_size`: always 0; one for each that has any; a KeyError value of 1. Wrong `_is_backward_jump`: only JUMP_BACKWARD; without END_ASYNC_FOR; with FOR_ITER. -/
theorem opsWrong : (¬ OnlyP DeoptIs (fun op => do let _ ← place op; pure op) ∧ ¬ OnlyP DeoptIs (fun op => do let n ← place op; pure (((Tab.deoptmap.lookup n).getD 0 : Nat) : Int)) ∧ ¬ OnlyP DeoptIs (fun op => if op < 0 then .error ("IndexError", "list index out of range") else deoptop op) ∧ ¬ OnlyP DeoptIs (fun op => do let n ← place op; pure (dop n : Int))) ∧
    (¬ OnlyP CacheIs (fun _ => 0) ∧ ¬ OnlyP CacheIs (fun n => min 1 (cacheSize n)) ∧ ¬ OnlyP CacheIs (fun n => max 1 (cacheSize n))) ∧
    (¬ OnlyP BackIs (fun op => do pure ((← place op) = 74)) ∧ ¬ OnlyP BackIs (fun op => do pure ((← place op) ∈ [74, 75])) ∧ ¬ OnlyP BackIs (fun op => do pure ((← place op) ∈ [66, 68, 74, 75]))) :=
  ⟨⟨notOnlyP deoptE 129 (by decide +kernel), notOnlyP deoptE 42 (by decide +kernel), notOnlyP deoptE (-1) (by decide +kernel), notOnlyP deoptE (-1) (by decide +kernel)⟩,
    ⟨notOnlyP cacheE (nameOf 42) (by decide +kernel), notOnlyP cacheE (nameOf 42) (by decide +kernel), notOnlyP cacheE (cs "x") (by decide +kernel)⟩,
    ⟨notOnlyP backE 75 (by decide +kernel), notOnlyP backE 66 (by decide +kernel), notOnlyP backE 68 (by decide +kernel)⟩⟩
/-- Wrong `_get_jump_target` and `offset_from_jump_arg`: the caches are left out; a backward jump goes forward; the argument counts bytes; it counts from the instruction itself; an opcode that is no jump gives the argument. -/
theorem targetWrong : let f := fun i : Int × Option Int × Int => jumpTarget i.1 i.2.1 i.2.2
    ¬ OnlyP TargetIs (fun i => do let r ← f i; pure (r.map (· - 2 * cacheN (dop i.1.toNat)))) ∧ ¬ OnlyP TargetIs (fun i => f (68, i.2)) ∧ ¬ OnlyP TargetIs (fun i => f (i.1, i.2.1.map (· / 2), i.2.2)) ∧ ¬ OnlyP TargetIs (fun i => f (i.1, i.2.1, i.2.2 - 2)) ∧
    ¬ OnlyP TargetIs (fun i => do let r ← f i; pure (r.or i.2.1)) :=
  ⟨notOnlyP targetE (68, some 3, 4) (by decide +kernel), notOnlyP targetE (74, some 3, 20) (by decide +kernel), notOnlyP targetE (68, some 3, 4) (by decide +kernel), notOnlyP targetE (68, some 3, 4) (by decide +kernel), notOnlyP targetE (81, some 3, 4) (by decide +kernel)⟩
def OpsRow : Prop := OnlyP DeoptIs deoptop ∧ OnlyP CacheIs cacheSize ∧ OnlyP BackIs backward ∧ OnlyP TargetIs (fun i => jumpTarget i.1 i.2.1 i.2.2) ∧ (type_of% opsWrong) ∧ (type_of% targetWrong)
theorem opsRow_proven : OpsRow := ⟨deoptE, cacheE, backE, targetE, opsWrong, targetWrong⟩

/-! ### Bytes -/

/-- Wrong `pretty_flags`: a number instead of the names that are not known is left out; what is above bit 31 is; 0 gives nothing; the highest flag first. -/
theorem flagsWrong : ¬ OnlyP FlagsIs (fun f => join (cs ", ") ((flagsGo 32 0 f).filter fun s => s.head? ≠ some 48)) ∧ ¬ OnlyP FlagsIs (fun f => prettyFlags (f % 2 ^ 32)) ∧ ¬ OnlyP FlagsIs (fun f => if f = 0 then [] else prettyFlags f) ∧ ¬ OnlyP FlagsIs (fun f => join (cs ", ") (flagsGo 32 0 f).reverse) :=
  ⟨notOnlyP flagsE 1024 (by decide +kernel), notOnlyP flagsE (2 ^ 33 + 1) (by decide +kernel), notOnlyP flagsE 0 (by decide +kernel), notOnlyP flagsE 3 (by decide +kernel)⟩
def FlagsRow : Prop := OnlyP FlagsIs prettyFlags ∧ (type_of% flagsWrong)
theorem flagsRow_proven : FlagsRow := ⟨flagsE, flagsWrong⟩
/-- Wrong `_unpack_opargs`: EXTENDED_ARG is not given; it is not added; the caches are given as instructions; the start is the offset; an opcode without an argument gives its byte. -/
theorem unpackWrong : ¬ OnlyP UnpackIs (fun l => let g := unpack l; (g.1.filter fun u => u.op ≠ 67, g.2)) ∧ ¬ OnlyP UnpackIs (fun l => let g := unpack l; (g.1.map fun u => { u with arg := u.arg.map (· % 256) }, g.2)) ∧ ¬ OnlyP UnpackIs (fun l => ((List.range (l.length / 2)).map fun i => ⟨2 * i, 2 * i, l.getD (2 * i) 0, some (l.getD (2 * i + 1) 0 : Nat)⟩, none)) ∧
    ¬ OnlyP UnpackIs (fun l => let g := unpack l; (g.1.map fun u => { u with start := u.offset }, g.2)) ∧ ¬ OnlyP UnpackIs (fun l => let g := unpack l; (g.1.map fun u => { u with arg := u.arg.or (some (l.getD (u.offset + 1) 0 : Nat)) }, g.2)) :=
  ⟨notOnlyP unpackE [67, 1, 81, 2] (by decide +kernel), notOnlyP unpackE [67, 1, 81, 2] (by decide +kernel), notOnlyP unpackE [54, 1, 0, 0] (by decide +kernel), notOnlyP unpackE [67, 1, 81, 2] (by decide +kernel), notOnlyP unpackE [31, 7] (by decide +kernel)⟩
def UnpackRow : Prop := OnlyP UnpackIs unpack ∧ (type_of% unpackWrong)
theorem unpackRow_proven : UnpackRow := ⟨unpackE, unpackWrong⟩
/-- Wrong `findlabels`: a target comes twice; in the order of the offsets; only forward jumps; the exception is left out. -/
theorem labelsWrong : ¬ OnlyP LabelsIs (fun l => .ok (targets (unpack l).1)) ∧ ¬ OnlyP LabelsIs (fun l => do pure (sortSet (← labels l))) ∧ ¬ OnlyP LabelsIs (fun l => do pure ((← labels l).filter (· > 6))) ∧ ¬ OnlyP LabelsIs (fun l => .ok (addNew [] (targets (unpack l).1))) :=
  ⟨notOnlyP labelsE [76, 1, 76, 0] (by decide +kernel), notOnlyP labelsE [76, 3, 76, 0] (by decide +kernel), notOnlyP labelsE [76, 0] (by decide +kernel), notOnlyP labelsE [76, 0, 81] (by decide +kernel)⟩
def LabelsRow : Prop := OnlyP LabelsIs labels ∧ (type_of% labelsWrong)
theorem labelsRow_proven : LabelsRow := ⟨labelsE, labelsWrong⟩
/-- Wrong `_parse_varint`: one byte alone; the lowest digit first; the bit 128 counts. Wrong `_parse_exception_table`: the end is the size; the offsets are in code units; lasti is part of the depth; a broken entry is given too. -/
theorem tableWrong : (¬ OnlyP VarintIs (fun l => match l with | [] => none | b :: t => some (b % 64, t)) ∧ ¬ OnlyP VarintIs (fun l => do let (v, t) ← parseVarint l; pure (if l.length = t.length + 2 then v % 64 * 64 + v / 64 else v, t)) ∧ ¬ OnlyP VarintIs (fun l => do let (v, t) ← parseVarint l; pure (v + l.headD 0 / 128 * 128, t))) ∧
    (¬ OnlyP TableIs (fun l => (parseTable l).map fun e => { e with stop := e.stop - e.start }) ∧ ¬ OnlyP TableIs (fun l => (parseTable l).map fun e => { e with start := e.start / 2 }) ∧ ¬ OnlyP TableIs (fun l => (parseTable l).map fun e => { e with depth := 2 * e.depth + e.lasti.toNat }) ∧ ¬ OnlyP TableIs (fun l => parseTable (l ++ [0]))) :=
  ⟨⟨notOnlyP varintE [65, 2] (by decide +kernel), notOnlyP varintE [65, 2] (by decide +kernel), notOnlyP varintE [129] (by decide +kernel)⟩,
    ⟨notOnlyP tableE [131, 2, 5, 3] (by decide +kernel), notOnlyP tableE [131, 2, 5, 3] (by decide +kernel), notOnlyP tableE [131, 2, 5, 3] (by decide +kernel), notOnlyP tableE [131, 2, 5] (by decide +kernel)⟩⟩
def TableRow : Prop := OnlyP VarintIs parseVarint ∧ OnlyP TableIs parseTable ∧ (type_of% tableWrong)
theorem tableRow_proven : TableRow := ⟨varintE, tableE, tableWrong⟩
/-- Wrong `findlinestarts`: every item counts; a line that is None does not; each line only once; None at the start does not count. -/
theorem startsWrong : ¬ OnlyP StartsIs (fun l => l.map fun x => (x.1, x.2.2)) ∧ ¬ OnlyP StartsIs (fun l => (lineStarts l).filter fun x => x.2.isSome) ∧ ¬ OnlyP StartsIs (fun l => (lineStarts l).filter fun x => ((lineStarts l).map (·.2)).count x.2 = 1) ∧ ¬ OnlyP StartsIs (fun l => startsFrom (some none) l) :=
  ⟨notOnlyP startsE [(0, 2, some 1), (2, 4, some 1)] (by decide +kernel), notOnlyP startsE [(0, 2, none)] (by decide +kernel), notOnlyP startsE [(0, 2, some 1), (2, 4, some 2), (4, 6, some 1)] (by decide +kernel), notOnlyP startsE [(0, 2, none)] (by decide +kernel)⟩
def StartsRow : Prop := OnlyP StartsIs lineStarts ∧ (type_of% startsWrong)
theorem startsRow_proven : StartsRow := ⟨startsE, startsWrong⟩
/-- Wrong `_find_store_names`: only STORE_NAME; loads too; a name that is not there is passed over; each name once. Wrong `_find_imports`: the level and the fromlist are swapped; the flags are not shifted out; an import without a constant before it counts; the exception of the bytes comes at the end. -/
theorem storesWrong : (¬ OnlyP StoresIs (fun i => let g := storeNames i; (g.1.take 1, g.2)) ∧ ¬ OnlyP StoresIs (fun i => storeNames (i.1, i.2.map fun b => if b = 92 then 115 else b)) ∧ ¬ OnlyP StoresIs (fun i => ((storeNames i).1, none)) ∧ ¬ OnlyP StoresIs (fun i => let g := storeNames i; (g.1.eraseDups, g.2))) ∧
    (¬ OnlyP (ImportsIs (U := Nat)) (fun i => let g := imports i; (g.1.map fun p => (p.1, p.2.2, p.2.1), g.2)) ∧ ¬ OnlyP (ImportsIs (U := Nat)) (fun i => let g := unpack i.2.2; mapStop (fun t => importOf i.1 i.2.1 (t.1, t.2.1, 4 * t.2.2)) none (triples none none (opargs g.1))) ∧
     ¬ OnlyP (ImportsIs (U := Nat)) (fun i => imports (i.1, i.2.1, i.2.2.map fun b => if b = 92 then 93 else b)) ∧ ¬ OnlyP (ImportsIs (U := Nat)) (fun i => let g := unpack i.2.2; mapStop (importOf i.1 i.2.1) g.2 (triples none none (opargs g.1)))) :=
  ⟨⟨notOnlyP storesE ([cs "a"], [115, 0, 114, 0]) (by decide +kernel), notOnlyP storesE ([cs "a"], [92, 0]) (by decide +kernel), notOnlyP storesE ([cs "a"], [115, 3]) (by decide +kernel), notOnlyP storesE ([cs "a"], [115, 0, 114, 0]) (by decide +kernel)⟩,
    ⟨notOnlyP importsE ([7, 8], [cs "a", cs "b"], [93, 0, 81, 1, 72, 4]) (by decide +kernel), notOnlyP importsE ([7, 8], [cs "a", cs "b"], [93, 0, 81, 1, 72, 4]) (by decide +kernel), notOnlyP importsE ([7, 8], [cs "a", cs "b"], [92, 0, 81, 1, 72, 4]) (by decide +kernel),
     notOnlyP importsE ([7, 8], [cs "a", cs "b"], [93, 0, 81, 1, 72, 4, 81]) (by decide +kernel)⟩⟩
def StoresRow : Prop := OnlyP StoresIs storeNames ∧ (∀ U : Type, OnlyP (ImportsIs (U := U)) imports) ∧ (type_of% storesWrong)
theorem storesRow_proven : StoresRow := ⟨storesE, fun _ => importsE, storesWrong⟩
/-- Wrong `_make_labels_map`: without the entries; without the jumps; in the order in which they are found; an offset twice. -/
theorem mapWrong : ¬ OnlyP LabelsMapIs (fun i => labelsMap (i.1, [])) ∧ ¬ OnlyP LabelsMapIs (fun i => labelsMap ([], i.2)) ∧ ¬ OnlyP LabelsMapIs (fun i => do pure ((← labels i.1) ++ ends i.2)) ∧ ¬ OnlyP LabelsMapIs (fun i => do let l ← labelsMap i; pure (l ++ l)) :=
  ⟨notOnlyP labelsMapE ([76, 3], [⟨0, 2, 4, 0, false⟩]) (by decide +kernel), notOnlyP labelsMapE ([76, 3], [⟨0, 2, 4, 0, false⟩]) (by decide +kernel), notOnlyP labelsMapE ([76, 3], [⟨0, 2, 4, 0, false⟩]) (by decide +kernel), notOnlyP labelsMapE ([76, 3], []) (by decide +kernel)⟩
def MapRow : Prop := OnlyP LabelsMapIs labelsMap ∧ (∀ L : List Int, L.Pairwise (· < ·) → ∀ x n, labelAt L x = some n ↔ n ≠ 0 ∧ L[n - 1]? = some x) ∧ (type_of% mapWrong)
theorem mapRow_proven : MapRow := ⟨labelsMapE, labelAt_iff, mapWrong⟩

/-! ### Constants, names, arguments -/

/-- The repr of 3 raises; that of another number is one letter. -/
def rp (u : Nat) : R PStr := if u = 3 then .error ("ValueError", "bad") else .ok [97 + u]
def ga : Option (Int → R PStr) := some (pyIdx "tuple" [cs "a", cs "b"])
/-- Wrong `_get_const_value`: UNKNOWN for LOAD_SMALL_INT; the constants 0 to 6 of LOAD_COMMON_CONSTANT are given; UNKNOWN behind the end. Wrong `_get_const_info`: `<unknown>` for UNKNOWN; a repr that raises is empty; the text of an int is empty. Wrong `_get_name_info`: UNKNOWN if the name is not there; the index as the text; an empty str without names. -/
theorem constWrong : (¬ OnlyP (ConstIs (U := Nat)) (fun i => if i.1 = 93 then .ok .unknown else constValue i) ∧ ¬ OnlyP (ConstIs (U := Nat)) (fun i => if i.1 = 80 ∧ i.2.1 = 0 then .ok (.common 0) else constValue i) ∧ ¬ OnlyP (ConstIs (U := Nat)) (fun i => match constValue i with | .error ("IndexError", _) => .ok .unknown | r => r)) ∧
    (¬ OnlyP (ConstInfoIs rp) (fun i => do let r ← constInfo rp i; pure (r.1, if r.1 = .unknown then cs "<unknown>" else r.2)) ∧ ¬ OnlyP (ConstInfoIs rp) (constInfo fun u => if u = 3 then .ok [] else rp u) ∧ ¬ OnlyP (ConstInfoIs rp) (fun i => do let r ← constInfo rp i; pure (r.1, if i.1 = 93 then [] else r.2))) ∧
    (¬ OnlyP (NameInfoIs (U := Nat)) (fun i => match nameInfo i.1 i.2 with | .error _ => .ok (.unknown, []) | r => r) ∧ ¬ OnlyP (NameInfoIs (U := Nat)) (fun i => do let r ← nameInfo i.1 i.2; pure (r.1, dec i.2)) ∧ ¬ OnlyP (NameInfoIs (U := Nat)) (fun i => if i.1.isNone then .ok (.str [], []) else nameInfo i.1 i.2)) :=
  ⟨⟨notOnlyP constE (93, 5, none) (by decide +kernel), notOnlyP constE (80, 0, none) (by decide +kernel), notOnlyP constE (81, 5, some [7]) (by decide +kernel)⟩,
    ⟨notOnlyP (constInfoE rp) (81, 0, none) (by decide +kernel), notOnlyP (constInfoE rp) (81, 0, some [3]) (by decide +kernel), notOnlyP (constInfoE rp) (93, 5, none) (by decide +kernel)⟩,
    ⟨notOnlyP nameInfoE (ga, 7) (by decide +kernel), notOnlyP nameInfoE (ga, 1) (by decide +kernel), notOnlyP nameInfoE (none, 1) (by decide +kernel)⟩⟩
def ConstRow : Prop := (∀ U : Type, OnlyP (ConstIs (U := U)) constValue ∧ (∀ rep : U → R PStr, OnlyP (ConstInfoIs rep) (constInfo rep)) ∧ OnlyP (NameInfoIs (U := U)) fun i => nameInfo i.1 i.2) ∧ (type_of% constWrong)
theorem constRow_proven : ConstRow := ⟨fun _ => ⟨constE, constInfoE, nameInfoE⟩, constWrong⟩
def rs : Res Nat := { consts := some [1, 3], names := some [cs "a", cs "b"], vars := some [cs "x", cs "y"], labels := [(8, 1), (4, 2)] }
/-- Wrong `get_argval_argrepr`: `+ NULL` is not shown; the number of the name is not shifted; the offset is not looked up; `to` for END_ASYNC_FOR; a missing label is no AssertionError; the two locals are swapped; `bool()` is left out; the value of an operator is its text; the names are asked for a local. -/
theorem argWrong : let S := ArgIs rp rs; let f := resolve rp rs
    ¬ OnlyP S (fun i => do let r ← f i; pure (r.1, r.2.takeWhile (· ≠ 32))) ∧ ¬ OnlyP S (fun i => f (i.1, i.2.1.map (2 * ·), i.2.2)) ∧ ¬ OnlyP S (fun i => do let r ← f i; pure (r.1, if r.2.take 2 = cs "to" then cs "to " ++ (match r.1 with | .int n => dec n | _ => []) else r.2)) ∧
    ¬ OnlyP S (fun i => do let r ← f i; pure (r.1, if r.2.take 4 = cs "from" then cs "to" ++ r.2.drop 4 else r.2)) ∧ ¬ OnlyP S (fun i => match f i with | .error ("AssertionError", _) => .ok (.none, []) | r => r) ∧ ¬ OnlyP S (fun i => do match ← f i with | (.pair a b, s) => pure (.pair b a, s) | r => pure r) ∧
    ¬ OnlyP S (fun i => f (i.1, i.2.1.map (fun a => if i.1 = 54 then a / 32 * 32 else a), i.2.2)) ∧ ¬ OnlyP S (fun i => do let r ← f i; pure (if i.1 = 42 then .str r.2 else r.1, r.2)) ∧ ¬ OnlyP S (resolve rp { rs with vars := rs.names }) :=
  ⟨notOnlyP (resolveE rp rs) (91, some 1, 0) (by decide +kernel), notOnlyP (resolveE rp rs) (91, some 1, 0) (by decide +kernel), notOnlyP (resolveE rp rs) (76, some 1, 4) (by decide +kernel), notOnlyP (resolveE rp rs) (66, some 1, 8) (by decide +kernel), notOnlyP (resolveE rp rs) (76, some 9, 4) (by decide +kernel),
    notOnlyP (resolveE rp rs) (88, some 1, 0) (by decide +kernel), notOnlyP (resolveE rp rs) (54, some 16, 0) (by decide +kernel), notOnlyP (resolveE rp rs) (42, some 0, 0) (by decide +kernel), notOnlyP (resolveE rp rs) (82, some 0, 0) (by decide +kernel)⟩
def ArgRow : Prop := (∀ (U : Type) (rep : U → R PStr) (c : Res U), OnlyP (ArgIs rep c) (resolve rep c)) ∧ (type_of% argWrong)
theorem argRow_proven : ArgRow := ⟨fun _ => resolveE, argWrong⟩

/-! ### Constructors and fields -/

/-- `Formatter.__init__`, :443-462, with the file; `ArgResolver.__init__`, :557-561, where the labels may be None. -/
def fmtInit {U : Type} (i : U × (Nat × Nat × Nat) × Int × Bool × Bool) : U × Fmt := (i.1, { lineW := i.2.1.1, offW := i.2.1.2.1, labW := i.2.1.2.2, caches := i.2.2.2.1, positions := i.2.2.2.2 })
def resInit {U : Type} (i : Option (List U) × Option (List PStr) × Option (List PStr) × Option (List (Int × Int))) : Res U := { consts := i.1, names := i.2.1, vars := i.2.2.1, labels := i.2.2.2.getD [] }
/-- Each argument is kept in its field, but `line_offset`, which is dropped. -/
def FmtInitIs {U : Type} (i : U × (Nat × Nat × Nat) × Int × Bool × Bool) (r : U × Fmt) : Prop := ∀ file a b c off d e, i = (file, (a, b, c), off, d, e) → r = (file, ⟨a, b, c, d, e⟩)
/-- Each argument is kept in its field; the labels are an empty dict for None. -/
def ResInitIs {U : Type} (i : Option (List U) × Option (List PStr) × Option (List PStr) × Option (List (Int × Int))) (r : Res U) : Prop := (∀ a b c l, i = (a, b, c, some l) → r = ⟨a, b, c, l⟩) ∧ ∀ a b c, i = (a, b, c, none) → r = ⟨a, b, c, []⟩
deriving instance DecidableEq for Res
/-- `_Unknown.__repr__`, :186-187. -/
def unknownRepr (_ : Unit) : PStr := cs "<unknown>"
/-- `make`: the opcode is that with the name; a name that is no opcode is a KeyError. The other fields are the given ones. -/
def MakeIs {U : Type} (i : Instr U) (r : R (Instr U)) : Prop := (∀ n < 267, nameOf n = i.opname → i.opname.head? ≠ some 60 → r = .ok { i with opcode := n }) ∧ ((∀ n < 267, nameOf n = i.opname → i.opname.head? = some 60) → r = .error ("KeyError", "~"))
theorem names_ne : ∀ n < 267, ∀ m < 267, nameOf n = nameOf m → (nameOf n).head? ≠ some 60 → n = m := by decide +kernel
theorem makeE {U : Type} : OnlyP (MakeIs (U := U)) make := by
  intro i r; unfold MakeIs make opNum
  cases h : (List.range 267).find? (fun k => nameOf k = i.opname ∧ i.opname.head? ≠ some 60) with
  | none =>
    have h1 : ∀ n < 267, nameOf n = i.opname → i.opname.head? = some 60 := fun n hn e => by
      have := List.find?_eq_none.1 h n (List.mem_range.2 hn); simpa [e] using this
    exact ⟨fun k => k.2 h1, fun e => ⟨fun n hn a b => absurd (h1 n hn a) b, fun _ => e⟩⟩
  | some m =>
    have h1 := List.mem_range.1 (List.mem_of_find?_eq_some h)
    have h2 := List.find?_some h
    simp only [decide_eq_true_eq] at h2
    refine ⟨fun k => k.1 m h1 h2.1 h2.2, fun e => ⟨fun n hn a b => ?_, fun k => absurd (k m h1 h2.1) h2.2⟩⟩
    rw [names_ne n hn m h1 (a.trans h2.1.symm) (a ▸ b)]; exact e
/-- `baseopname`: the name of the base of the opcode. -/
def BaseNameIs (op : Int) (r : R PStr) : Prop := NoOp op r ∧ ∀ d n, DeoptIs op (.ok d) → At d n → r = .ok (cs (Tab.allNames.getD n ""))
theorem baseNameE : OnlyP BaseNameIs baseName := by
  intro op r; unfold BaseNameIs baseName; simp only [deopt_ok]
  rcases place_or op with ⟨m, hm⟩ | hm
  · cases hd : deoptop op with
    | error e => unfold deoptop at hd; rw [place_at op m hm] at hd; cases hd
    | ok d =>
      obtain ⟨n, hn⟩ := deoptop_at _ _ hd
      show _ ↔ r = (do let n ← place d; pure (nameOf n)); rw [place_at d n hn]
      exact ⟨fun k => k.2 d n rfl hn, fun e => ⟨fun k => absurd hm (k m), fun d' n' h h' => by cases h; rw [at_one h' hn]; exact e⟩⟩
  · have hd : deoptop op = .error ("IndexError", if -2 ^ 63 ≤ op ∧ op < 2 ^ 63 then "list index out of range" else "cannot fit 'int' into an index-sized integer") := by unfold deoptop; rw [place_none op hm]; rfl
    rw [hd]
    exact ⟨fun k => k.1 hm, fun e => ⟨fun _ => e, fun d n h => by cases h⟩⟩
/-- `end_offset`: behind the caches that the name of the opcode itself has; the base is not looked for, so for a specialized opcode it is `offset + 2`. -/
def EndIs {U : Type} (i : Instr U) (r : R Int) : Prop := NoOp i.opcode r ∧ ∀ n, At i.opcode n → r = .ok (i.offset + 2 + 2 * cacheN n)
theorem endE {U : Type} : OnlyP (EndIs (U := U)) endOffset := by
  intro i r; unfold EndIs endOffset
  rcases place_or i.opcode with ⟨n, h⟩ | h
  · rw [place_at _ n h]; show _ ↔ r = .ok (i.offset + 2 + cacheSize (nameOf n) * 2); rw [← cacheN_name n h.1, Int.mul_comm]
    exact ⟨fun k => k.2 n h, fun e => ⟨fun k => absurd h (k n), fun m hm => by rw [at_one hm h]; exact e⟩⟩
  · rw [place_none _ h]; exact ⟨fun k => k.1 h, fun e => ⟨fun _ => e, fun n hn => absurd hn (h n)⟩⟩
def oparg {U : Type} (i : Instr U) : Option Int := i.arg
def cacheOffset {U : Type} (i : Instr U) : Int := i.offset + 2
def isTarget {U : Type} (i : Instr U) : Bool := i.label.isSome
theorem fmtInitE {U : Type} : OnlyP (FmtInitIs (U := U)) fmtInit := fun i r => ⟨fun h => h _ _ _ _ _ _ _ rfl, by rintro rfl _ _ _ _ _ _ _ rfl; rfl⟩
theorem resInitE {U : Type} : OnlyP (ResInitIs (U := U)) resInit := by
  rintro ⟨a, b, c, l⟩ r
  cases l with
  | none => exact ⟨fun h => h.2 _ _ _ rfl, fun e => ⟨fun _ _ _ _ h => (by cases h), fun _ _ _ h => by cases h; exact e⟩⟩
  | some l => exact ⟨fun h => h.1 _ _ _ _ rfl, fun e => ⟨fun _ _ _ _ h => (by cases h; exact e), fun _ _ _ h => by cases h⟩⟩
theorem isTargetE {U : Type} : OnlyP (fun (i : Instr U) (r : Bool) => r = true ↔ i.label ≠ none) isTarget := by
  intro i r; unfold isTarget; cases h : i.label <;> cases r <;> simp [h]
def exI : Instr Nat := { opname := cs "FOR_ITER", opcode := 68, arg := some 3, argval := .none, argrepr := [], offset := 4, start := 2, startsLine := false, line := none, label := some 1 }
/-- Wrong ones: `make` keeps a wrong number, takes 0 for a name that is not there, or loses the label; `baseopname` is the name of the opcode itself, `end_offset` counts bytes, or the caches of the base; and so on. -/
theorem fieldsWrong : (¬ OnlyP (MakeIs (U := Nat)) (fun i => .ok i) ∧ ¬ OnlyP (MakeIs (U := Nat)) (fun i => match make i with | .error _ => .ok { i with opcode := 0 } | r => r) ∧ ¬ OnlyP (MakeIs (U := Nat)) (fun i => do pure { (← make i) with label := none })) ∧
    (¬ OnlyP BaseNameIs (fun op => do pure (nameOf (← place op))) ∧ ¬ OnlyP BaseNameIs (fun op => do pure (← baseName op).tail) ∧ ¬ OnlyP BaseNameIs (fun op => if op < 0 then .error ("IndexError", "list index out of range") else baseName op)) ∧
    (¬ OnlyP (EndIs (U := Nat)) (fun i => do let n ← place i.opcode; pure (i.offset + 2 + cacheN n)) ∧ ¬ OnlyP (EndIs (U := Nat)) (fun i => do let n ← place i.opcode; pure (i.offset + 2 + 2 * cacheN (dop n))) ∧ ¬ OnlyP (EndIs (U := Nat)) (fun i => do let _ ← place i.opcode; pure (i.offset + 2))) ∧
    (¬ OnlyP (fun (i : Instr Nat) r => r = i.arg) (fun i => some i.opcode) ∧ ¬ OnlyP (fun (i : Instr Nat) r => r = i.offset + 2) (fun i => i.start + 2) ∧ ¬ OnlyP (fun (i : Instr Nat) (r : Bool) => r = true ↔ i.label ≠ none) (fun i => i.arg.isSome) ∧ ¬ OnlyP (fun (_ : Unit) r => r = cs "<unknown>") (fun _ => cs "UNKNOWN")) ∧
    (¬ OnlyP (FmtInitIs (U := Nat)) (fun i => fmtInit (i.1, (i.2.1.2.1, i.2.1.1, i.2.1.2.2), i.2.2)) ∧ ¬ OnlyP (FmtInitIs (U := Nat)) (fun i => fmtInit (0, i.2)) ∧ ¬ OnlyP (FmtInitIs (U := Nat)) (fun i => fmtInit (i.1, i.2.1, i.2.2.1, i.2.2.2.2, i.2.2.2.1))) ∧
    (¬ OnlyP (ResInitIs (U := Nat)) (fun i => resInit (i.1, i.2.2.1, i.2.1, i.2.2.2)) ∧ ¬ OnlyP (ResInitIs (U := Nat)) (fun i => resInit (i.1, i.2.1, i.2.2.1, none)) ∧ ¬ OnlyP (ResInitIs (U := Nat)) (fun i => resInit (some (i.1.getD []), i.2))) := by
  exact ⟨⟨notOnlyP makeE { exI with opcode := 5 } (by decide +kernel), notOnlyP makeE { exI with opname := cs "no" } (by decide +kernel), notOnlyP makeE exI (by decide +kernel)⟩,
    ⟨notOnlyP baseNameE 129 (by decide +kernel), notOnlyP baseNameE 129 (by decide +kernel), notOnlyP baseNameE (-1) (by decide +kernel)⟩,
    ⟨notOnlyP endE { exI with opcode := 42 } (by decide +kernel), notOnlyP endE { exI with opcode := 129 } (by decide +kernel), notOnlyP endE exI (by decide +kernel)⟩,
    ⟨notOnlyP (f := oparg) (fun _ _ => Iff.rfl) exI (by decide +kernel), notOnlyP (f := cacheOffset) (fun _ _ => Iff.rfl) exI (by decide +kernel), notOnlyP isTargetE { exI with label := none } (by decide +kernel), notOnlyP (f := unknownRepr) (fun _ _ => Iff.rfl) () (by decide +kernel)⟩,
    ⟨notOnlyP fmtInitE (1, (2, 3, 4), 5, true, false) (by decide +kernel), notOnlyP fmtInitE (1, (2, 3, 4), 5, true, false) (by decide +kernel), notOnlyP fmtInitE (1, (2, 3, 4), 5, true, false) (by decide +kernel)⟩,
    ⟨notOnlyP resInitE (none, some [cs "a"], none, some [(1, 2)]) (by decide +kernel), notOnlyP resInitE (none, some [cs "a"], none, some [(1, 2)]) (by decide +kernel), notOnlyP resInitE (none, some [cs "a"], none, some [(1, 2)]) (by decide +kernel)⟩⟩
def FieldsRow : Prop := (∀ U : Type, OnlyP (MakeIs (U := U)) make ∧ OnlyP (EndIs (U := U)) endOffset ∧ OnlyP (fun (i : Instr U) r => r = i.arg) oparg ∧ OnlyP (fun (i : Instr U) r => r = i.offset + 2) cacheOffset ∧ OnlyP (fun (i : Instr U) (r : Bool) => r = true ↔ i.label ≠ none) isTarget ∧
      OnlyP (FmtInitIs (U := U)) fmtInit ∧ OnlyP (ResInitIs (U := U)) resInit) ∧ OnlyP BaseNameIs baseName ∧ OnlyP DeoptIs deoptop ∧ OnlyP TargetIs (fun i => jumpTarget i.1 i.2.1 i.2.2) ∧ OnlyP (fun (_ : Unit) r => r = cs "<unknown>") unknownRepr ∧
    (∀ (U : Type) (c : Res U) (x : Int), c.label (some x) = c.labels.lookup x ∧ c.label none = none) ∧ (type_of% fieldsWrong) ∧ (type_of% opsWrong) ∧ (type_of% targetWrong)
theorem fieldsRow_proven : FieldsRow :=
  ⟨fun U => ⟨makeE, endE, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, isTargetE, fmtInitE, resInitE⟩,
    baseNameE, deoptE, targetE, fun _ _ => Iff.rfl, fun _ _ _ => ⟨rfl, rfl⟩, fieldsWrong, opsWrong, targetWrong⟩
end PyLean.CoreLibs.DisMod

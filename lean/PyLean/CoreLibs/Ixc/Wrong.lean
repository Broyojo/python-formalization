import PyLean.CoreLibs.Ixc.Det

/-! Functions that the laws of Ixc refuse, each with one change: one call in a small world has another answer, or leaves another state, than the law does; and the cache in use. -/

namespace PyLean.CoreLibs.Ixc.Wrong
open PyLean.CoreLibs.Flp (T cs)
set_option synthInstance.maxSize 1000

/-- Objects are numbers: 1 is the str "sys", 2 "builtins", 3 and 4 other strs, 9 a str whose UTF-8 has a null character. The copy of a dict n is n + 100, each time a dict more. What is asked for as `no` is not given. -/
def W0 (no : List Mem := []) : World Nat Nat where
  memory m _ := m ∉ no
  noMemory s := { s with exc := some 90 }
  utf8 n s := if n = 9 then (none, { s with exc := some 91 }) else (some [97 + n], s)
  copyDict d s := if d = 50 then (none, { s with exc := some 92 }) else (some (d + 100), { s with out := s.out + 1 })
  interpId s := s
  sysCopy _ := 61
  builtinsCopy _ := 62
  isText n t := (n = 1 ∧ t = cs "sys") ∨ (n = 2 ∧ t = cs "builtins")
  size n _ := if n = 1 then -1 else 0
  hasSlots n _ := n = 3
  hashBuffer k := k.foldl (fun a b => a * 31 + b) 7
def v1 : Val Nat := ⟨1, none, 5, some (70, 0), 3⟩
def v2 : Val Nat := ⟨2, some 80, 6, none, 2⟩
def base0 (n : Nat) : Base Nat := if n = 1 then ⟨none, 5, some 70⟩ else if n = 2 then ⟨some 80, 6, none⟩ else if n = 4 then ⟨some 81, 9, some 77⟩ else ⟨none, 7, none⟩
/-- The table with a module of the file 4, whose dict was copied, a built-in one, and the entry 3:3 that was deleted -/
def t0 : Table Nat := [([101, 58, 100], some v1), ([100, 58, 100], none), ([99, 58, 99], some v2)]
def s0 : St Nat Nat := ⟨none, some t0, false, base0, 0⟩
def s1 : St Nat Nat := { s0 with table := none }
def se : St Nat Nat := { s0 with exc := some 95, locked := true }
/-- What of a state is compared -/
def Seen : Type := Option Nat × Option (Table Nat) × Bool × (Base Nat × Base Nat × Base Nat × Base Nat) × Nat
instance : DecidableEq Seen := inferInstanceAs (DecidableEq (Option Nat × Option (Table Nat) × Bool × (Base Nat × Base Nat × Base Nat × Base Nat) × Nat))
def sees (s : St Nat Nat) : Seen := (s.exc, s.table, s.locked, (s.base 1, s.base 2, s.base 3, s.base 4), s.out)
def see {A : Type} (x : A × St Nat Nat) := (x.1, sees x.2)
def see3 {A B : Type} (x : A × B × St Nat Nat) := (x.1, x.2.1, sees x.2.2)

def first := set_ (W0) 4 3 3 (some 82) 7 none 3 s1
/-- A module is put into the cache, is found there as the same value, is not replaced by a second call, and goes. -/
theorem cache_use :
    first.map see = some (some ⟨3, some 82, 7, none, 3⟩, sees ⟨none, some [([101, 58, 100], some ⟨3, some 82, 7, none, 3⟩)], false, fun n => if n = 3 then ⟨some 82, 7, none⟩ else base0 n, 0⟩) ∧
    (first.map fun r => (get_ (W0) 4 3 r.2).1) = some (some ⟨3, some 82, 7, none, 3⟩) ∧
    (first.bind fun r => (set_ (W0) 4 3 3 (some 83) 8 none 3 r.2).map (·.1)) = some (some ⟨3, some 82, 7, none, 3⟩) ∧
    (first.map fun r => (get_ (W0) 4 3 (delete_ (W0) 4 3 r.2)).1) = some none := by decide +kernel

theorem acquire_wrong1 : ¬Law { fns with acquire := fun s => s } := fun q => absurd (congrArg sees (acquire_det q s0)) (by decide +kernel)
theorem acquire_wrong2 : ¬Law { fns with acquire := fun s => { s with locked := !s.locked } } := fun q => absurd (congrArg sees (acquire_det q se)) (by decide +kernel)
theorem acquire_wrong3 : ¬Law { fns with acquire := fun s => { s with locked := true, exc := none } } := fun q => absurd (congrArg sees (acquire_det q se)) (by decide +kernel)
theorem release_wrong1 : ¬Law { fns with release := fun s => s } := fun q => absurd (congrArg sees (release_det q se)) (by decide +kernel)
/-- the table goes too; on a mutex that is held, as all three -/
theorem release_wrong2 : ¬Law { fns with release := fun s => { s with locked := false, table := none } } := fun q => absurd (congrArg sees (release_det q se)) (by decide +kernel)
theorem release_wrong3 : ¬Law { fns with release := fun s => { s with locked := false, exc := none } } := fun q => absurd (congrArg sees (release_det q se)) (by decide +kernel)
theorem alloc_wrong1 : ¬Law { fns with alloc := fun W s => if W.memory .value s.out = true then (some ⟨0, none, -1, none, 0⟩, s) else (none, W.noMemory s) } := fun q => absurd (congrArg see (alloc_det q (W0) s0)) (by decide +kernel)
theorem alloc_wrong2 : ¬Law { fns with alloc := fun W s => if W.memory .value s.out = true then (some ⟨0, none, 0, none, 0⟩, s) else (none, s) } := fun q => absurd (congrArg see (alloc_det q (W0 [.value]) s0)) (by decide +kernel)
theorem alloc_wrong3 : ¬Law { fns with alloc := fun _ s => (some ⟨0, none, 0, none, 0⟩, s) } := fun q => absurd (congrArg see (alloc_det q (W0 [.value]) s0)) (by decide +kernel)
theorem index_wrong1 : ¬Law { fns with index := fun _ => 0 } := fun q => absurd (index_det q v1) (by decide +kernel)
theorem index_wrong2 : ¬Law { fns with index := fun v => v.mIndex + 1 } := fun q => absurd (index_det q v1) (by decide +kernel)
theorem index_wrong3 : ¬Law { fns with index := fun v => v.origin } := fun q => absurd (index_det q v1) (by decide +kernel)
/-- m_init is not written -/
theorem fixup_wrong1 : ¬Law { fns with fixup := fun v s => setBase v.definition { s.base v.definition with mIndex := v.mIndex, mCopy := match v.mDict with | some (c, _) => some c | none => (s.base v.definition).mCopy } s } := fun q => absurd (congrArg sees (fixup_det q { v1 with definition := 4 } s0)) (by decide +kernel)
/-- m_index is not written -/
theorem fixup_wrong2 : ¬Law { fns with fixup := fun v s => setBase v.definition ⟨v.mInit, (s.base v.definition).mIndex, match v.mDict with | some (c, _) => some c | none => (s.base v.definition).mCopy⟩ s } := fun q => absurd (congrArg sees (fixup_det q { v1 with definition := 4 } s0)) (by decide +kernel)
/-- a value without a copy makes m_copy NULL -/
theorem fixup_wrong3 : ¬Law { fns with fixup := fun v s => setBase v.definition ⟨v.mInit, v.mIndex, v.mDict.map (·.1)⟩ s } := fun q => absurd (congrArg sees (fixup_det q { v2 with definition := 4 } s0)) (by decide +kernel)
/-- the copy does not get into the definition -/
theorem fixup_wrong4 : ¬Law { fns with fixup := fun v s => setBase v.definition ⟨v.mInit, v.mIndex, (s.base v.definition).mCopy⟩ s } := fun q => absurd (congrArg sees (fixup_det q { v1 with definition := 4 } s0)) (by decide +kernel)
theorem restore_wrong1 : ¬Law { fns with restore := fun _ _ s => s } := fun q => absurd (congrArg sees (restore_det q 1 ⟨some 3, 4, some 5⟩ s0)) (by decide +kernel)
/-- the new m_copy stays -/
theorem restore_wrong2 : ¬Law { fns with restore := fun d b s => setBase d { b with mCopy := (s.base d).mCopy } s } := fun q => absurd (congrArg sees (restore_det q 1 ⟨some 3, 4, some 5⟩ s0)) (by decide +kernel)
theorem restore_wrong3 : ¬Law { fns with restore := fun d b s => setBase d { b with mCopy := none } s } := fun q => absurd (congrArg sees (restore_det q 1 ⟨some 3, 4, some 5⟩ s0)) (by decide +kernel)
theorem delDef_wrong1 : ¬Law { fns with delDef := fun _ s => s } := fun q => absurd (congrArg sees (delDef_det q v1 s0)) (by decide +kernel)
theorem delDef_wrong2 : ¬Law { fns with delDef := fun v s => setBase v.definition { s.base v.definition with mCopy := none, mInit := none } s } := fun q => absurd (congrArg sees (delDef_det q v2 s0)) (by decide +kernel)
theorem delDef_wrong3 : ¬Law { fns with delDef := fun v s => setBase v.definition { s.base v.definition with mCopy := none, mIndex := 0 } s } := fun q => absurd (congrArg sees (delDef_det q v1 s0)) (by decide +kernel)
/-- the dict itself is kept -/
theorem initDict_wrong1 : ¬Law { fns with initDict := fun W v d s => match d with | none => ((0, v), s) | some d => ((0, { v with mDict := some (d, W.interpId s.out) }), s) } := fun q => absurd (congrArg see (initDict_det q (W0) v2 (some 30) s0)) (by decide +kernel)
/-- a failure is not seen -/
theorem initDict_wrong2 : ¬Law { fns with initDict := fun W v d s => match d with | none => ((0, v), s) | some d => let c := W.copyDict d s; ((0, { v with mDict := c.1.map fun x => (x, W.interpId c.2.out) }), c.2) } := fun q => absurd (congrArg see (initDict_det q (W0) v2 (some 50) s0)) (by decide +kernel)
/-- the ID is always 0 -/
theorem initDict_wrong3 : ¬Law { fns with initDict := fun W v d s => match d with | none => ((0, v), s) | some d => match W.copyDict d s with | (none, s) => ((-1, v), s) | (some x, s) => ((0, { v with mDict := some (x, 0) }), s) } := fun q => absurd (congrArg see (initDict_det q (W0) v2 (some 30) s0)) (by decide +kernel)
theorem delDict_wrong1 : ¬Law { fns with delDict := fun v => v } := fun q => absurd (delDict_det q v1) (by decide +kernel)
theorem delDict_wrong2 : ¬Law { fns with delDict := fun v => { v with mDict := none, mInit := none } } := fun q => absurd (delDict_det q v2) (by decide +kernel)
theorem delDict_wrong3 : ¬Law { fns with delDict := fun v => { v with mDict := none, definition := 0 } } := fun q => absurd (delDict_det q v1) (by decide +kernel)
theorem core_wrong1 : ¬Law { fns with core := fun W name path s => if path = name then (if W.isText name (cs "sys") = true then some (W.sysCopy s) else none) else none } := fun q => absurd (core_det q (W0) 2 2 0) (by decide +kernel)
theorem core_wrong2 : ¬Law { fns with core := fun W name _ s => if W.isText name (cs "sys") = true then some (W.sysCopy s) else if W.isText name (cs "builtins") = true then some (W.builtinsCopy s) else none } := fun q => absurd (core_det q (W0) 1 3 0) (by decide +kernel)
theorem core_wrong3 : ¬Law { fns with core := fun W name path s => if path = name then (if W.isText name (cs "sys") = true then some (W.builtinsCopy s) else if W.isText name (cs "builtins") = true then some (W.sysCopy s) else none) else none } := fun q => absurd (core_det q (W0) 1 1 0) (by decide +kernel)
theorem isCore_wrong1 : ¬Law { fns with isCore := fun W name path => if path = name then (if W.isText name (cs "sys") = true then 1 else 0) else 0 } := fun q => absurd (isCore_det q (W0) 2 2) (by decide +kernel)
theorem isCore_wrong2 : ¬Law { fns with isCore := fun W name _ => if W.isText name (cs "sys") = true then 1 else if W.isText name (cs "builtins") = true then 1 else 0 } := fun q => absurd (isCore_det q (W0) 1 3) (by decide +kernel)
theorem isCore_wrong3 : ¬Law { fns with isCore := fun _ name path => if path = name then 1 else 0 } := fun q => absurd (isCore_det q (W0) 3 3) (by decide +kernel)
/-- the copy of the value, and not m_copy of its definition -/
theorem getDict_wrong1 : ¬Law { fns with getDict := fun W v name path s => if v.origin = 1 then core_ W name path s.out else v.mDict.map (·.1) } := fun q => absurd (getDict_det q (W0) { v2 with definition := 1 } 3 4 s0) (by decide +kernel)
theorem getDict_wrong2 : ¬Law { fns with getDict := fun _ v _ _ s => (s.base v.definition).mCopy } := fun q => absurd (getDict_det q (W0) { v1 with origin := 1 } 1 1 s0) (by decide +kernel)
theorem getDict_wrong3 : ¬Law { fns with getDict := fun W _ name path s => core_ W name path s.out } := fun q => absurd (getDict_det q (W0) v1 3 4 s0) (by decide +kernel)
theorem delValue_wrong1 : ¬Law { fns with delValue := fun _ s => s } := fun q => absurd (congrArg sees (delValue_det q (some v1) s0)) (by decide +kernel)
theorem delValue_wrong2 : ¬Law { fns with delValue := fun v s => match v with | none => s | some v => setBase v.definition ⟨none, 0, none⟩ s } := fun q => absurd (congrArg sees (delValue_det q (some v2) s0)) (by decide +kernel)
/-- NULL deletes a definition at the address 1 -/
theorem delValue_wrong3 : ¬Law { fns with delValue := fun v s => setBase ((v.map (·.definition)).getD 1) { s.base ((v.map (·.definition)).getD 1) with mCopy := none } s } := fun q => absurd (congrArg sees (delValue_det q none s0)) (by decide +kernel)
theorem kind_wrong1 : ¬Law { fns with kind := fun W d c s => match d with | none => 0 | some d => kind_ W (some d) c s } := fun q => absurd (kind_det q (W0) none true s0) (by decide +kernel)
theorem kind_wrong2 : ¬Law { fns with kind := fun W d _ s => kind_ W d true s } := fun q => absurd (kind_det q (W0) (some 1) false s0) (by decide +kernel)
/-- m_init is looked at before m_slots -/
theorem kind_wrong3 : ¬Law { fns with kind := fun W d c s => match d with | none => 1 | some d => if (s.base d).mInit ≠ none then 1 else kind_ W (some d) c s } := fun q => absurd (kind_det q (W0) (some 3) true { s0 with base := fun _ => ⟨some 1, 1, none⟩ }) (by decide +kernel)
theorem key_wrong1 : ¬Law { fns with key := fun W a b _ s => match key_ W a b 0 s with | (some k, s) => (some (k.filter fun x => x ≠ 0), s) | r => r } := fun q => absurd (congrArg see (congrFun (congrFun (congrFun (congrFun (keys_det q (W0)) 4) 3) 58) s0)) (by decide +kernel)
theorem key_wrong2 : ¬Law { fns with key := fun W a b sep s => key_ W b a sep s } := fun q => absurd (congrArg see (congrFun (congrFun (congrFun (congrFun (keys_det q (W0)) 4) 3) 58) s0)) (by decide +kernel)
/-- a key without memory is no exception -/
theorem key_wrong3 : ¬Law { fns with key := fun W a b sep s => match key_ W a b sep s with | (none, t) => (none, { t with exc := none }) | r => r } := fun q => absurd (congrArg see (congrFun (congrFun (congrFun (congrFun (keys_det q (W0 [.key 4])) 4) 3) 58) s0)) (by decide +kernel)
theorem hash_wrong1 : ¬Law { fns with hash := fun _ k => k.length } := fun q => absurd (hash_det q (W0) [97]) (by decide +kernel)
theorem hash_wrong2 : ¬Law { fns with hash := fun W k => W.hashBuffer (k ++ [0]) } := fun q => absurd (hash_det q (W0) [97]) (by decide +kernel)
theorem hash_wrong3 : ¬Law { fns with hash := fun W k => W.hashBuffer (k.takeWhile (· ≠ 58)) } := fun q => absurd (hash_det q (W0) [97, 58, 98]) (by decide +kernel)
/-- the answer of strcmp() -/
theorem compare_wrong1 : ¬Law { fns with compare' := fun a b => if a = b then 0 else 1 } := fun q => absurd (compare_det q [97] [97]) (by decide +kernel)
theorem compare_wrong2 : ¬Law { fns with compare' := fun _ _ => 1 } := fun q => absurd (compare_det q [97] [98]) (by decide +kernel)
theorem compare_wrong3 : ¬Law { fns with compare' := fun a b => if a.isPrefixOf b then 1 else 0 } := fun q => absurd (compare_det q [97] [97, 98]) (by decide +kernel)
theorem nextMatch_wrong1 : ¬Law { fns with nextMatch := fun d v m => match v with | none => (1, m) | some v => nextMatch_ d (some v) m } := fun q => absurd (nextMatch_det q 1 (none : Option (Val Nat)) none) (by decide +kernel)
theorem nextMatch_wrong2 : ¬Law { fns with nextMatch := fun _ v _ => match v with | none => (0, none) | some v => (1, some v) } := fun q => absurd (nextMatch_det q 1 (some v2) none) (by decide +kernel)
theorem nextMatch_wrong3 : ¬Law { fns with nextMatch := fun d v m => match v with | none => (0, m) | some v => if v.definition = d then (0, some v) else (0, m) } := fun q => absurd (nextMatch_det q 1 (some v1) none) (by decide +kernel)
/-- def is stored in data, and its value is found -/
theorem findDef_wrong1 : ¬Law { fns with findDef := fun d t => each_ d t none } := fun q => absurd (findDef_det q 2 t0) (by decide +kernel)
/-- an entry that was deleted ends the search -/
theorem findDef_wrong2 : ¬Law { fns with findDef := fun _ t => each_ 0 (t.takeWhile fun e => e.2.isSome) none } := fun q => absurd (findDef_det q 2 [([1], none), ([2], some { v1 with definition := 0 })]) (by decide +kernel)
theorem findDef_wrong3 : ¬Law { fns with findDef := fun _ _ => none } := fun q => absurd (findDef_det q 2 [([1], none), ([2], some { v1 with definition := 0 })]) (by decide +kernel)
theorem init_wrong1 : ¬Law { fns with init := fun W s => if W.memory .table s.out = true then (0, { s with table := some (s.table.getD []) }) else (-1, W.noMemory { s with table := none }) } := fun q => absurd (congrArg see (init_det q (W0) s0)) (by decide +kernel)
theorem init_wrong2 : ¬Law { fns with init := fun W s => if W.memory .table s.out = true then (0, { s with table := some [] }) else (-1, { s with table := none }) } := fun q => absurd (congrArg see (init_det q (W0 [.table]) s0)) (by decide +kernel)
theorem init_wrong3 : ¬Law { fns with init := fun W s => if W.memory .table s.out = true then (0, { s with table := some [] }) else (0, W.noMemory { s with table := none }) } := fun q => absurd (congrArg see (init_det q (W0 [.table]) s0)) (by decide +kernel)
/-- the key is given also when no one asks for it -/
theorem find_wrong1 : ¬Law { fns with find := fun W _ path name s => find_ W true path name s } := fun q => absurd (congrArg see3 (find_det q (W0) false 4 3 s0)) (by decide +kernel)
theorem find_wrong2 : ¬Law { fns with find := fun W wants path name s => find_ W wants name path s } := fun q => absurd (congrArg see3 (find_det q (W0) true 4 3 s0)) (by decide +kernel)
/-- an entry that was deleted is none -/
theorem find_wrong3 : ¬Law { fns with find := fun W wants path name s => match find_ W wants path name s with | (some none, r) => (none, r) | r => r } := fun q => absurd (congrArg see3 (find_det q (W0) true 3 3 s0)) (by decide +kernel)
theorem get_wrong1 : ¬Law { fns with get := fun W path name s => get_ W name path s } := fun q => absurd (congrArg see (get_det q (W0) 4 3 s0)) (by decide +kernel)
theorem get_wrong2 : ¬Law { fns with get := fun W path name s => let r := get_ W path name s; (r.1, { r.2 with locked := true }) } := fun q => absurd (congrArg see (get_det q (W0) 4 3 s0)) (by decide +kernel)
theorem get_wrong3 : ¬Law { fns with get := fun W path name s => let r := get_ W path name s; (r.1, { r.2 with exc := none }) } := fun q => absurd (congrArg see (get_det q (W0) 9 3 s0)) (by decide +kernel)
/-- A name without UTF-8: with memory for the entry the key that is NULL is read from, and without it the call fails; the exception is the one of the memory then. -/
theorem set_nullkey : (set_ (W0) 4 9 4 (some 1) 8 none 3 s0).isNone = true ∧ (set_ (W0 [.entry]) 4 9 4 (some 1) 8 none 3 s0).map see = some (none, sees { s0 with exc := some 90, base := fun n => if n = 4 then ⟨some 81, 9, none⟩ else base0 n }) := by decide +kernel
abbrev sset (x : Option (Option (Val Nat) × St Nat Nat)) := x.map see
/-- a value that is there is replaced -/
theorem set_wrong1 : ¬Law { fns with set := fun W p n d i x m o s => set_ W p n d i x m o (match s.table with | none => s | some t => match key_ W p n 58 s with | (some k, _) => { s with table := some (store none t k) } | _ => s) } := fun q => absurd (congrArg sset (set_det q (W0) 4 3 4 (some 1) 8 none 3 s0)) (by decide +kernel)
/-- the definition stays as it was changed when there is no memory for the entry -/
theorem set_wrong2 : ¬Law { fns with set := fun W p n d i x m o s => match set_ W p n d i x m o s with | some (none, u) => some (none, setBase d ⟨i, x, none⟩ u) | r => r } := fun q => absurd (congrArg sset (set_det q (W0 [.entry]) 4 2 4 (some 1) 8 none 3 s0)) (by decide +kernel)
/-- the dict of the module itself is kept -/
theorem set_wrong3 : ¬Law { fns with set := fun W p n d i x m o s => set_ { W with copyDict := fun d s => (some d, s) } p n d i x m o s } := fun q => absurd (congrArg sset (set_det q (W0) 4 2 1 none 8 (some 30) 3 s0)) (by decide +kernel)
/-- m_copy is as it was before, also when the copy of the dict fails -/
theorem set_wrong4 : ¬Law { fns with set := fun W p n d i x m o s => match set_ W p n d i x m o s with | some (none, u) => some (none, setBase d (s.base d) u) | r => r } := fun q => absurd (congrArg sset (set_det q (W0) 4 2 1 none 8 (some 50) 3 s0)) (by decide +kernel)
/-- the mutex is held after a failure -/
theorem set_wrong5 : ¬Law { fns with set := fun W p n d i x m o s => match set_ W p n d i x m o s with | some (none, u) => some (none, { u with locked := true }) | r => r } := fun q => absurd (congrArg sset (set_det q (W0 [.value]) 4 2 1 none 8 none 3 s0)) (by decide +kernel)
/-- the entry goes, and not its value alone -/
theorem delete_wrong1 : ¬Law { fns with delete := fun W p n s => let u := delete_ W p n s; { u with table := u.table.map fun t => t.filter fun e => e.2.isSome } } := fun q => absurd (congrArg sees (delete_det q (W0) 4 3 s0)) (by decide +kernel)
theorem delete_wrong2 : ¬Law { fns with delete := fun W p n s => { delete_ W p n s with base := s.base } } := fun q => absurd (congrArg sees (delete_det q (W0) 4 3 s0)) (by decide +kernel)
theorem delete_wrong3 : ¬Law { fns with delete := fun W p n s => delete_ W n p s } := fun q => absurd (congrArg sees (delete_det q (W0) 4 3 s0)) (by decide +kernel)
theorem clearAll_wrong1 : ¬Law { fns with clearAll := fun s => some { s with table := none } } := fun q => absurd (congrArg (Option.map sees) (clearAll_det q s0)) (by decide +kernel)
theorem clearAll_wrong2 : ¬Law { fns with clearAll := fun s => (clearAll_ s).map fun u => { u with table := some [] } } := fun q => absurd (congrArg (Option.map sees) (clearAll_det q s0)) (by decide +kernel)
/-- a table that is NULL is no crash -/
theorem clearAll_wrong3 : ¬Law { fns with clearAll := fun s => match s.table with | none => some s | some _ => clearAll_ s } := fun q => absurd (congrArg (Option.map sees) (clearAll_det q s1)) (by decide +kernel)
end PyLean.CoreLibs.Ixc.Wrong

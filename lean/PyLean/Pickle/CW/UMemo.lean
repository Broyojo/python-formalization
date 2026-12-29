import PyLean.Pickle.CW.Object

/-!
Modules/_pickle.c, CPython 3.15.2: the memo of the C unpickler, `Unpickler.memo`, and `Unpickler.persistent_load`.

An object is a number. The memo is an array with room for `size` objects and, for indices far above the number of objects, a dict beside it. `len` counts the free places of the array that got an object.
-/

namespace PyLean.Pickle.CW.UM
open PyLean

structure Memo where
  /-- `memo`; `none` is NULL -/
  arr : Option (List (Option Nat))
  /-- `memo_size` -/
  size : Nat
  /-- `memo_len` -/
  len : Nat
  /-- `memo_dict`; `none` is NULL -/
  dict : Option (List (Nat × Nat))
  deriving DecidableEq, Repr
/-- What the array has at an index -/
def Memo.at (u : Memo) (i : Nat) : Option Nat := ((u.arr.getD [])[i]?).join
/-- What the dict has at an index -/
def Memo.far (u : Memo) (i : Nat) : Option Nat := (u.dict.getD []).lookup i
/-- What always holds: there is an array, and it has `memo_size` places. -/
def Ok (u : Memo) : Prop := u.arr.map List.length = some u.size

/-! ### The bodies -/
/-- `_Unpickler_NewMemo` -/
def blank (n : Nat) : List (Option Nat) := List.replicate n none
/-- `_Unpickler_ResizeMemoList`, :1641-1659; the caller has checked that `new_size` is larger. -/
def resize (u : Memo) (n : Nat) : Memo :=
  { u with arr := some ((u.arr.getD []) ++ List.replicate (n - u.size) none), size := n }
/-- `PyDict_SetItem` -/
def dSet (d : List (Nat × Nat)) (k v : Nat) : List (Nat × Nat) := (k, v) :: d.filter (·.1 ≠ k)
/-- `%zd` of a `size_t` -/
def zd (i : Nat) : String := toString (if i < 2 ^ 63 then (i : Int) else i - 2 ^ 64)
def notFound (i : Nat) : Exc := .py (.named "UnpicklingError" ("Memo value not found at index " ++ zd i))
/-- `_Unpickler_MemoGet`, :1662-1692 -/
def get (u : Memo) (i : Nat) : Except Exc Nat × Memo :=
  match (if i < u.size then u.at i else none) with
  | some v => (.ok v, u)
  | none => match u.dict with
    | none => (.error (notFound i), u)
    | some d =>
      if i < u.size then match d.lookup i with
        | some v => (.ok v, { u with dict := some (d.filter (·.1 ≠ i)), arr := u.arr.map (·.set i (some v)) })
        | none => (.error (notFound i), u)
      else match d.lookup i with
        | some v => (.ok v, u)
        | none => (.error (notFound i), u)
/-- `_Unpickler_MemoPut`, :1696-1736. With a memo of size 0 and index 0 the array does not grow, and what the C code does then is not modelled. -/
def put (u : Memo) (i v : Nat) : Except Exc Memo :=
  let store := fun u : Memo => { u with arr := u.arr.map (·.set i (some v)), len := match u.at i with | some _ => u.len | none => u.len + 1 }
  if u.size ≤ i then
    if u.len * 2 < i then .ok { u with dict := some (dSet (u.dict.getD []) i v) }
    else
      let u := resize u (i * 2)
      if i < u.size then .ok (store u) else .error stuck
  else .ok (store u)
/-- `_Unpickler_MemoCleanup`, :1751-1765: the old array goes, the new one takes its place; all else is left to the caller. -/
def cleanup (u : Memo) (r : Option (List (Option Nat))) : Memo := { u with arr := r }

abbrev Memos := Nat → Memo
def upd (h : Memos) (p : Nat) (u : Memo) : Memos := fun q => if q = p then u else h q
/-- An `UnpicklerMemoProxy` is the unpickler it belongs to. -/
structure Proxy where
  unpickler : Nat
  deriving DecidableEq, Repr
/-- `Unpickler_get_memo`, :7872-7877 -/
def getMemo (self : Nat) : Proxy := ⟨self⟩
/-- `UnpicklerMemoProxy.clear()`, :7724-7738. It answers None. -/
def clear (h : Memos) (x : Proxy) : Memos :=
  let u := h x.unpickler
  let new := blank u.size
  upd h x.unpickler (cleanup { u with dict := none, len := 0 } (some new))
/-- The loop of `copy` from the index `i` on -/
def copyFrom : Nat → List (Option Nat) → List (Nat × Nat)
  | _, [] => []
  | i, none :: l => copyFrom (i + 1) l
  | i, some v :: l => (i, v) :: copyFrom (i + 1) l
/-- `UnpicklerMemoProxy.copy()`, :7747-7776, in the order of the dict -/
def copy (u : Memo) : List (Nat × Nat) := copyFrom 0 (u.arr.getD [])
/-- `UnpicklerMemoProxy.__reduce__()`, :7785-7801 -/
def reduce (u : Memo) : String × List (List (Nat × Nat)) := ("dict", [copy u])

inductive Arg
  | delete
  | proxy (x : Proxy)
  /-- The items; `none` is a key that is no int. -/
  | dict (l : List (Option Int × Nat))
  | other (typeName : String)
  deriving DecidableEq, Repr
abbrev Put := Memo → Nat → Nat → Except Exc Memo
/-- The loop over the dict, :7911-7932. It puts the items into the memo that the unpickler has. -/
def putAll (P : Put) : List (Option Int × Nat) → Memo → Except Exc Unit × Memo
  | [], u => (.ok (), u)
  | (none, _) :: _, u => (.error (.py (.typeError "memo key must be integers")), u)
  | (some k, v) :: l, u =>
    if ¬(longMin ≤ k ∧ k ≤ longMax) then (.error (.py (.overflowError "Python int too large to convert to C ssize_t")), u)
    else if k < 0 then (.error (.py (.valueError "memo key must be positive integers.")), u)
    else match P u k.toNat v with
      | .error e => (.error e, u)
      | .ok u => putAll P l u
/-- `Unpickler_set_memo`, :7879-7955 -/
def setMemo (P : Put) (h : Memos) (self : Nat) (a : Arg) : Except Exc Unit × Memos :=
  let done := fun (u : Memo) (new : List (Option Nat)) (n : Nat) => { cleanup u none with size := n, arr := some new }
  match a with
  | .delete => (.error (.py (.typeError "attribute deletion is not supported")), h)
  | .proxy x => (.ok (), upd h self (done (h self) (((h x.unpickler).arr.getD []).take (h x.unpickler).size) (h x.unpickler).size))
  | .dict l => match putAll P l (h self) with
    | (.error e, u) => (.error e, upd h self u)
    | (.ok _, u) => (.ok (), upd h self (done u (blank l.length) l.length))
  | .other n => (.error (.py (.typeError ("'memo' attribute must be an UnpicklerMemoProxy object or dict, not " ++ cutName n))), h)

/-- `Unpickler_getattr`, :7957-7969. `a` is the assigned `persistent_load`; the generic lookup may run code and change it. -/
def getattr {ω : Type} (generic : Name → Option Nat → ω → Except Exc Nat × Option Nat × ω) (n : Name) (a : Option Nat) (s : ω) : Except Exc Nat × Option Nat × ω :=
  if n = .str "persistent_load" then match a with
    | some v => (.ok v, a, s)
    | none => generic n a s
  else generic n a s
/-- `Unpickler_setattr`, :7971-7984 -/
def setattr {ω : Type} (generic : Name → Option Nat → Option Nat → ω → Except Exc Unit × Option Nat × ω) (n : Name) (v : Option Nat) (a : Option Nat) (s : ω) : Except Exc Unit × Option Nat × ω :=
  if n = .str "persistent_load" then (.ok (), v, s) else generic n v a s

/-! ### The laws -/
/-- The array is longer, with nothing in the new places; all else stays. -/
def ResizeLaw (f : Memo → Nat → Memo) : Prop := ∀ u n, Ok u → u.size < n → Ok (f u n) ∧ (f u n).size = n ∧ (f u n).len = u.len ∧ (f u n).dict = u.dict ∧ ∀ k, (f u n).at k = u.at k
/-- The array first, then the dict. What the dict has for an index that the array has room for by now moves to the array, without being counted in `memo_len`. -/
def GetLaw (f : Memo → Nat → Except Exc Nat × Memo) : Prop := ∀ u i, Ok u →
  (∀ v, u.at i = some v → f u i = (.ok v, u)) ∧
  (u.at i = none → u.far i = none → (i < 2 ^ 63 → f u i = (.error (.py (.named "UnpicklingError" ("Memo value not found at index " ++ toString i))), u))) ∧
  (∀ v, u.at i = none → u.far i = some v → (u.size ≤ i → f u i = (.ok v, u)) ∧
    (i < u.size → ∃ w, f u i = (.ok v, w) ∧ Ok w ∧ w.size = u.size ∧ w.len = u.len ∧ (∀ k, w.at k = if k = i then some v else u.at k) ∧ ∀ k, w.far k = if k = i then none else u.far k))
/-- An index beyond the array that is more than two times `memo_len` goes to the dict. Every other one goes to the array, which gets two times the index as its size if it is too short. Only an object in a free place is counted. The state of size 0 with the index 0 is left out. -/
def PutLaw (f : Put) : Prop := ∀ u i v, Ok u → ¬(u.size = 0 ∧ i = 0) →
  (u.size ≤ i → u.len * 2 < i → ∃ w, f u i v = .ok w ∧ w.arr = u.arr ∧ w.size = u.size ∧ w.len = u.len ∧ ∀ k, w.far k = if k = i then some v else u.far k) ∧
  (i < u.size ∨ i ≤ u.len * 2 → ∃ w, f u i v = .ok w ∧ Ok w ∧ w.size = (if i < u.size then u.size else i * 2) ∧ w.dict = u.dict ∧
    w.len = (if (u.at i).isSome then u.len else u.len + 1) ∧ ∀ k, w.at k = if k = i then some v else u.at k)
/-- Only the array is another. -/
def CleanupLaw (f : Memo → Option (List (Option Nat)) → Memo) : Prop := ∀ u r, (f u r).arr = r ∧ (f u r).size = u.size ∧ (f u r).len = u.len ∧ (f u r).dict = u.dict
/-- The memo of this unpickler has nothing at any index, also not in the dict, and counts from 0; its room stays. All others stay. -/
def ClearLaw (f : Memos → Proxy → Memos) : Prop := ∀ h x, (∀ q, q ≠ x.unpickler → f h x q = h q) ∧
  Ok (f h x x.unpickler) ∧ (f h x x.unpickler).size = (h x.unpickler).size ∧ (f h x x.unpickler).len = 0 ∧ ∀ k, (f h x x.unpickler).at k = none ∧ (f h x x.unpickler).far k = none
/-- What the array has, by rising indices; what is in the dict is not there. -/
def Copied (u : Memo) (d : List (Nat × Nat)) : Prop := (d.map Prod.fst).Pairwise (· < ·) ∧ ∀ k v, (k, v) ∈ d ↔ u.at k = some v
def CopyLaw (f : Memo → List (Nat × Nat)) : Prop := ∀ u, Copied u (f u)
def ReduceLaw (f : Memo → String × List (List (Nat × Nat))) : Prop := ∀ u, (f u).1 = "dict" ∧ ∃ d, (f u).2 = [d] ∧ Copied u d
def GetMemoLaw (f : Nat → Proxy) : Prop := ∀ p, (f p).unpickler = p
/-- What the loop over the assigned dict does to the old memo -/
inductive Puts (P : Put) : List (Option Int × Nat) → Memo → Except Exc Unit → Memo → Prop
  | nil {u} : Puts P [] u (.ok ()) u
  | noInt {v l u} : Puts P ((none, v) :: l) u (.error (.py (.typeError "memo key must be integers"))) u
  | large {k : Int} {v l u} : (k < -2 ^ 63 ∨ 2 ^ 63 ≤ k) → Puts P ((some k, v) :: l) u (.error (.py (.overflowError "Python int too large to convert to C ssize_t"))) u
  | negative {k : Int} {v l u} : -2 ^ 63 ≤ k → k < 0 → Puts P ((some k, v) :: l) u (.error (.py (.valueError "memo key must be positive integers."))) u
  | fails {k : Nat} {v l u e} : k < 2 ^ 63 → P u k v = .error e → Puts P ((some k, v) :: l) u (.error e) u
  | step {k : Nat} {v l u w r z} : k < 2 ^ 63 → P u k v = .ok w → Puts P l w r z → Puts P ((some k, v) :: l) u r z
/-- From a proxy: a new array with the same objects; `memo_len` and the dict stay those of this unpickler. From a dict: its items go into the old memo, one after the other until one raises; if none does, that array is dropped, and the new one has as many places as the dict has items, and nothing in them. So `memo_len`, and the items that went to `memo_dict`, are all that is left of the assignment. -/
def SetMemoLaw (f : Put → Memos → Nat → Arg → Except Exc Unit × Memos) : Prop := ∀ P h p,
  f P h p .delete = (.error (.py (.typeError "attribute deletion is not supported")), h) ∧
  (∀ n, f P h p (.other n) = (.error (.py (.typeError ("'memo' attribute must be an UnpicklerMemoProxy object or dict, not " ++ cutName n))), h)) ∧
  (∀ x, Ok (h x.unpickler) → ∃ w, f P h p (.proxy x) = (.ok (), upd h p w) ∧ Ok w ∧ w.size = (h x.unpickler).size ∧ w.len = (h p).len ∧ w.dict = (h p).dict ∧ ∀ k, w.at k = (h x.unpickler).at k) ∧
  (∀ l r u, Puts P l (h p) r u → (∀ e, r = .error e → f P h p (.dict l) = (.error e, upd h p u)) ∧
    (r = .ok () → ∃ w, f P h p (.dict l) = (.ok (), upd h p w) ∧ Ok w ∧ w.size = l.length ∧ w.len = u.len ∧ w.dict = u.dict ∧ ∀ k, w.at k = none))
abbrev GetAttr := ∀ {ω : Type}, (Name → Option Nat → ω → Except Exc Nat × Option Nat × ω) → Name → Option Nat → ω → Except Exc Nat × Option Nat × ω
abbrev SetAttr := ∀ {ω : Type}, (Name → Option Nat → Option Nat → ω → Except Exc Unit × Option Nat × ω) → Name → Option Nat → Option Nat → ω → Except Exc Unit × Option Nat × ω
/-- An assigned `persistent_load` is the answer for that name; all else goes the generic way. -/
def GetAttrLaw (f : GetAttr) : Prop := ∀ (ω : Type) g a (s : ω), (∀ v, f g (.str "persistent_load") (some v) s = (.ok v, some v, s)) ∧
  ∀ n, (n = .str "persistent_load" → a = none) → f g n a s = g n a s
/-- `persistent_load` is kept in the unpickler. Its deletion never raises. All else goes the generic way. -/
def SetAttrLaw (f : SetAttr) : Prop := ∀ (ω : Type) g v a (s : ω), f g (.str "persistent_load") v a s = (.ok (), v, s) ∧ ∀ n, n ≠ .str "persistent_load" → f g n v a s = g n v a s

/-! ### The proofs -/
theorem ok_arr {u : Memo} (h : Ok u) : ∃ l, u.arr = some l ∧ l.length = u.size := by
  unfold Ok at h; cases e : u.arr with
  | none => simp [e] at h
  | some l => exact ⟨l, rfl, by simpa [e] using h⟩
theorem at_ge {u : Memo} (h : Ok u) {i} (hi : u.size ≤ i) : u.at i = none := by
  obtain ⟨l, e, hl⟩ := ok_arr h
  simp [Memo.at, e, List.getElem?_eq_none (by omega : l.length ≤ i)]
theorem at_set {l : List (Option Nat)} {i v k : Nat} (hi : i < l.length) : ((l.set i (some v))[k]?).join = if k = i then some v else (l[k]?).join := by
  by_cases c : k = i
  · subst c; simp [hi]
  · rw [if_neg c, List.getElem?_set_ne (fun a => c a.symm)]
theorem lookup_filter (d : List (Nat × Nat)) (i k : Nat) : (d.filter (·.1 ≠ i)).lookup k = if k = i then none else d.lookup k := by
  induction d with
  | nil => simp
  | cons a d ih =>
    obtain ⟨x, y⟩ := a
    by_cases c : x = i
    · subst c
      have : ((x, y) :: d).filter (·.1 ≠ x) = d.filter (·.1 ≠ x) := by simp
      rw [this, ih]
      by_cases e : k = x
      · rw [if_pos e, if_pos e]
      · have : (k == x) = false := by simpa using e
        simp only [if_neg e, List.lookup_cons, this]
    · have : ((x, y) :: d).filter (·.1 ≠ i) = (x, y) :: d.filter (·.1 ≠ i) := by simp [c]
      rw [this, List.lookup_cons, List.lookup_cons, ih]
      by_cases e : k = x
      · subst e; simp [c]
      · have : (k == x) = false := by simpa using e
        simp only [this]
theorem resize_law : ResizeLaw resize := by
  intro u n h hn
  obtain ⟨l, e, hl⟩ := ok_arr h
  refine ⟨by simp [Ok, resize, e]; omega, rfl, rfl, rfl, fun k => ?_⟩
  simp only [Memo.at, resize, e, Option.getD_some]
  by_cases c : k < l.length
  · rw [List.getElem?_append_left c]
  · rw [List.getElem?_append_right (by omega), List.getElem?_eq_none (by omega : l.length ≤ k)]
    cases d : (List.replicate (n - u.size) (none : Option Nat))[k - l.length]? with
    | none => rfl
    | some x => have := List.eq_of_mem_replicate (List.mem_of_getElem? d); subst this; rfl
theorem get_law : GetLaw get := by
  intro u i h
  obtain ⟨l, e, hl⟩ := ok_arr h
  refine ⟨fun v hv => ?_, fun h1 h2 hi => ?_, fun v h1 h2 => ⟨fun hs => ?_, fun hs => ?_⟩⟩
  · have : i < u.size := Nat.lt_of_not_le fun c => by rw [at_ge h c] at hv; cases hv
    simp only [get, if_pos this, hv]
  · have z : zd i = toString i := by unfold zd; rw [if_pos hi]; rfl
    have : (if i < u.size then u.at i else none) = none := by
      split
      · exact h1
      · rfl
    simp only [get, this]
    cases d : u.dict with
    | none => simp only [notFound, z]
    | some d' =>
      have : d'.lookup i = none := by simpa [Memo.far, d] using h2
      simp only [this, notFound, z, ite_self]
  · have a : ¬i < u.size := by omega
    cases d : u.dict with
    | none => simp [Memo.far, d] at h2
    | some d' =>
      have : d'.lookup i = some v := by simpa [Memo.far, d] using h2
      simp only [get, if_neg a, d, this]
  · cases d : u.dict with
    | none => simp [Memo.far, d] at h2
    | some d' =>
      have : d'.lookup i = some v := by simpa [Memo.far, d] using h2
      refine ⟨{ u with dict := some (d'.filter (·.1 ≠ i)), arr := u.arr.map (·.set i (some v)) }, by simp only [get, if_pos hs, h1, d, this], ?_, rfl, rfl, fun k => ?_, fun k => ?_⟩
      · simp [Ok, e, hl]
      · simp only [Memo.at, e, Option.map_some, Option.getD_some]; exact at_set (by omega)
      · simp only [Memo.far, d, Option.getD_some]; exact lookup_filter ..
theorem store_ok {u : Memo} (h : Ok u) {i v : Nat} (hi : i < u.size) : let w : Memo := { u with arr := u.arr.map (·.set i (some v)), len := match u.at i with | some _ => u.len | none => u.len + 1 }
    Ok w ∧ w.len = (if (u.at i).isSome then u.len else u.len + 1) ∧ ∀ k, w.at k = if k = i then some v else u.at k := by
  obtain ⟨l, e, hl⟩ := ok_arr h
  refine ⟨by simp [Ok, e, hl], by cases u.at i <;> rfl, fun k => ?_⟩
  simp only [Memo.at, e, Option.map_some, Option.getD_some]; exact at_set (by omega)
theorem put_law : PutLaw put := by
  intro u i v h hz
  refine ⟨fun h1 h2 => ⟨{ u with dict := some (dSet (u.dict.getD []) i v) }, by unfold put; rw [if_pos h1, if_pos h2], rfl, rfl, rfl, fun k => ?_⟩, fun h1 => ?_⟩
  · simp only [Memo.far, dSet, Option.getD_some, List.lookup_cons]
    by_cases c : k = i
    · simp [c]
    · have : (k == i) = false := by simpa using c
      simp only [this, if_neg c]
      exact (lookup_filter _ i k).trans (if_neg c)
  · by_cases c : i < u.size
    · obtain ⟨a, b, d⟩ := store_ok h (v := v) c
      exact ⟨_, by unfold put; rw [if_neg (by omega)], a, by rw [if_pos c], rfl, b, d⟩
    · have h2 : ¬u.len * 2 < i := by omega
      have lt : u.size < i * 2 := by omega
      obtain ⟨r1, r2, r3, r4, r5⟩ := resize_law u (i * 2) h lt
      have lt' : i < (resize u (i * 2)).size := by rw [r2]; omega
      obtain ⟨a, b, d⟩ := store_ok r1 (v := v) lt'
      refine ⟨_, by unfold put; rw [if_pos (by omega), if_neg h2]; dsimp only; rw [if_pos lt'], a, by rw [if_neg c]; exact r2, r4, ?_, fun k => ?_⟩
      · rw [b, r5, r3]
      · rw [d, r5]
theorem cleanup_law : CleanupLaw cleanup := fun _ _ => ⟨rfl, rfl, rfl, rfl⟩
theorem at_blank (n k : Nat) : ((blank n)[k]?).join = none := by
  cases d : (blank n)[k]? with
  | none => rfl
  | some x => have := List.eq_of_mem_replicate (List.mem_of_getElem? d); subst this; rfl
theorem clear_law : ClearLaw clear := by
  intro h x
  have e : clear h x x.unpickler = cleanup { h x.unpickler with dict := none, len := 0 } (some (blank (h x.unpickler).size)) := if_pos rfl
  refine ⟨fun q c => if_neg c, ?_⟩
  rw [e]
  exact ⟨by simp [Ok, cleanup, blank], rfl, rfl, fun k => ⟨by simpa [Memo.at, cleanup] using at_blank _ k, rfl⟩⟩
theorem copyFrom_mem (l : List (Option Nat)) : ∀ i k v, (k, v) ∈ copyFrom i l ↔ i ≤ k ∧ (l[k - i]?).join = some v := by
  induction l with
  | nil => intro i k v; simp [copyFrom]
  | cons a l ih =>
    intro i k v
    have tail : i + 1 ≤ k → ((a :: l)[k - i]?) = l[k - (i + 1)]? := fun h => by
      rw [show k - i = (k - (i + 1)) + 1 by omega]; rfl
    cases a with
    | none =>
      simp only [copyFrom, ih]
      constructor
      · rintro ⟨a, b⟩; exact ⟨by omega, by rw [tail a]; exact b⟩
      · rintro ⟨a, b⟩
        by_cases c : k = i
        · subst c; simp at b
        · exact ⟨by omega, by rw [← tail (by omega)]; exact b⟩
    | some w =>
      simp only [copyFrom, List.mem_cons, ih, Prod.mk.injEq]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨a, b⟩)
        · exact ⟨Nat.le_refl _, by simp⟩
        · exact ⟨by omega, by rw [tail a]; exact b⟩
      · rintro ⟨a, b⟩
        by_cases c : k = i
        · subst c; simp at b; exact .inl ⟨rfl, b.symm⟩
        · exact .inr ⟨by omega, by rw [← tail (by omega)]; exact b⟩
theorem copyFrom_sorted (l : List (Option Nat)) : ∀ i, ((copyFrom i l).map Prod.fst).Pairwise (· < ·) := by
  induction l with
  | nil => intro i; simp [copyFrom]
  | cons a l ih =>
    intro i
    cases a with
    | none => exact ih _
    | some v =>
      simp only [copyFrom, List.map_cons, List.pairwise_cons]
      refine ⟨fun k hk => ?_, ih _⟩
      obtain ⟨⟨a, b⟩, h1, rfl⟩ := List.mem_map.1 hk
      exact ((copyFrom_mem l _ _ _).1 h1).1
theorem copy_law : CopyLaw copy := fun u => ⟨copyFrom_sorted _ _, fun k v => by simp only [copy, copyFrom_mem, Nat.zero_le, true_and, Nat.sub_zero, Memo.at]⟩
theorem reduce_law : ReduceLaw reduce := fun u => ⟨rfl, _, rfl, copy_law u⟩
theorem getMemo_law : GetMemoLaw getMemo := fun _ => rfl
theorem puts_eq {P l u r z} (h : Puts P l u r z) : putAll P l u = (r, z) := by
  induction h with
  | nil => rfl
  | noInt => rfl
  | large h => unfold putAll; rw [if_pos (by unfold longMin longMax; omega)]
  | negative a b => unfold putAll; rw [if_neg (by unfold longMin longMax; omega), if_pos b]
  | fails a b => unfold putAll; rw [if_neg (by unfold longMin longMax; omega), if_neg (by omega)]; simp only [Int.toNat_natCast, b]
  | step a b _ ih => unfold putAll; rw [if_neg (by unfold longMin longMax; omega), if_neg (by omega)]; simp only [Int.toNat_natCast, b]; exact ih
theorem setMemo_law : SetMemoLaw setMemo := by
  intro P h p
  refine ⟨rfl, fun _ => rfl, fun x hx => ⟨_, rfl, ?_, rfl, rfl, rfl, fun k => ?_⟩, fun l r u hp => ⟨fun e he => ?_, fun he => ?_⟩⟩
  · obtain ⟨l, e, hl⟩ := ok_arr hx; simp [Ok, e, hl]
  · obtain ⟨l, e, hl⟩ := ok_arr hx; simp [Memo.at, e, ← hl]
  · subst he; simp only [setMemo, puts_eq hp]
  · subst he; exact ⟨{ cleanup u none with size := l.length, arr := some (blank l.length) }, by simp only [setMemo, puts_eq hp], by simp [Ok, blank], rfl, rfl, rfl, fun k => by simpa [Memo.at] using at_blank _ k⟩
theorem getattr_law : GetAttrLaw getattr := by
  intro ω g a s
  refine ⟨fun v => by simp [getattr], fun n h => ?_⟩
  by_cases c : n = .str "persistent_load"
  · rw [h c]; simp [getattr]
  · simp [getattr, c]
theorem setattr_law : SetAttrLaw setattr := fun _ _ _ _ _ => ⟨if_pos rfl, fun _ h => if_neg h⟩
end PyLean.Pickle.CW.UM

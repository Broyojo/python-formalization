import PyLean.TextLibs.EtC.MethodsLaw
import PyLean.TextLibs.EtreeProps
import PyLean.BytesObj.Seq.ListRows10

/-! Modules/_elementtree.c:1520-1533, 1776-2053, CPython 3.15.2: `e[i]`, `e[i:j:k]`, their assignment and deletion, over the array of the children. The shift and store loops are those of `EtreeModel.lean`. -/

namespace PyLean.TextLibs.EtC
open PyLean RangeSlice Etree Sequences
variable {ω : Type}

def noIndex (t : String) : Exc := .py (.indexError t)
def badKey : Exc := typeError "element indices must be integers"
/-- `element_getitem`, :1520-1533 -/
def getItem (self : Obj) (i : Int) : M ω Obj := do
  match ← now fun s => (s.get self).extra with
  | none => err (noIndex "child index out of range")
  | some x => if i < 0 ∨ i ≥ x.children.length then err (noIndex "child index out of range") else return x.children.getD i.toNat 0
/-- The items of the loops at :1849-1853 and :2017-2019; `cur` is a `size_t`. -/
def pick (l : List Obj) (start step slicelen : Int) : List Obj := (List.range slicelen.toNat).map fun (i : Nat) => l.getD (toU (toU start + (i : Int) * toU step)).toNat 0
/-- `element_subscr`, :1811-1864 -/
def subscr (E : IO ω) (self item : Obj) : M ω Obj := do
  if E.isIndex item = true then
    let i ← E.asSsize item
    let x ← now fun s => (s.get self).extra
    let n ← now (count self)
    getItem self (if i < 0 ∧ x.isSome = true then i + n else i)
  else if E.isSlice item = true then
    let (start, stop, step) ← E.unpack item
    match ← now fun s => (s.get self).extra with
    | none => E.newList []
    | some x =>
      let (start, _, slicelen) := adjustIndices x.children.length start stop step
      if slicelen ≤ 0 then E.newList [] else E.newList (pick x.children start step slicelen)
  else err badKey
/-- The children are now `l` -/
def putKids (self : Obj) (l : List Obj) : M ω Unit := upd self fun e => { e with extra := e.extra.map fun y => { y with children := l } }
/-- `element_setitem`, :1776-1808; no item is a deletion. The loop of :1800-1802 moves the later children one place down. -/
def setItem (E : IO ω) (self : Obj) (index : Int) (item : Option Obj) : M ω Unit := do
  match ← now fun s => (s.get self).extra with
  | none => err (noIndex "child assignment index out of range")
  | some x =>
    if index < 0 ∨ index ≥ x.children.length then err (noIndex "child assignment index out of range")
    else match item with
      | some v => do
        if (← now (isElem v)) = false then raiseTypeError E v else putKids self (x.children.set index.toNat v)
      | none => putKids self ((shiftDown x.children (index + 1) x.children.length (-1)).take (x.children.length - 1))
/-- The deletion of :1908-1956: a negative step is turned round, the loop moves the children between two that go, then the tail. -/
def delExt (l : List Obj) (start stop step slicelen : Int) : Py (List Obj) := do
  let (start, stop, step) := if step < 0 then (start + 1 + step * (slicelen - 1) - 1, start + 1, -step) else (start, stop, step)
  let mem ← BytesObj.Seq.delLoopL l.length step stop (slicelen.toNat + 1) l start 0
  let cur := start + slicelen * step
  let mem ← if cur < l.length then BytesObj.Seq.memmoveL mem (cur - slicelen) cur (l.length - cur) else pure mem
  return mem.take (l.length - slicelen).toNat
/-- `del e[start:stop:step]`, :1895-1961 -/
def delSlice (self : Obj) (start stop step : Int) : M ω Unit := do
  match ← now fun s => (s.get self).extra with
  | none => return ()
  | some x =>
    let (start, stop, slicelen) := adjustIndices x.children.length start stop step
    if slicelen ≤ 0 then return ()
    else match delExt x.children start stop step slicelen with
      | .ok l => putKids self l
      | .error e => err (.py e)
/-- `e[start:stop:step] = value` from :1975 on, when the items are read and there is a block -/
def storeSlice (E : IO ω) (self : Obj) (seq : List Obj) (start stop step : Int) : M ω Unit := do
  let kids ← now (kids · self)
  let (start, stop, slicelen) := adjustIndices kids.length start stop step
  let newlen : Int := seq.length
  if step ≠ 1 ∧ newlen ≠ slicelen then
    err (.py (.valueError s!"attempt to assign sequence of size {newlen} to extended slice of size {slicelen}"))
  else
    if newlen > slicelen then resize self (newlen - slicelen).toNat
    match ← now fun s => seq.find? fun v => !isElem v s with
    | some v => raiseTypeError E v
    | none =>
      let d := newlen - slicelen
      -- the new places of the array are not yet written
      let mem := if newlen > slicelen then kids ++ List.replicate d.toNat 0 else kids
      let mem := if newlen < slicelen then shiftDown mem stop kids.length d else if newlen > slicelen then shiftUp mem stop kids.length d else mem
      putKids self ((Sequences.storeLoop mem start step seq).take (kids.length + d).toNat)
/-- `e[start:stop:step] = value`, :1963-2046 -/
def setSlice (E : IO ω) (self value : Obj) (start stop step : Int) : M ω Unit := do
  let seq ← E.fast value "assignment expects an iterable"
  if (← now fun s => (s.get self).extra).isNone then createExtra self none
  storeSlice E self seq start stop step
/-- `element_ass_subscr`, :1867-2053 -/
def assSubscr (E : IO ω) (self item : Obj) (value : Option Obj) : M ω Unit := do
  if E.isIndex item = true then
    let i ← E.asSsize item
    let x ← now fun s => (s.get self).extra
    let n ← now (count self)
    setItem E self (if i < 0 ∧ x.isSome = true then i + n else i) value
  else if E.isSlice item = true then
    let (start, stop, step) ← E.unpack item
    match value with
    | none => delSlice self start stop step
    | some v => setSlice E self v start stop step
  else err badKey

/-! ## Laws -/

/-- The place of the index `i` in a list of `n`: a negative one counts from the end. -/
def place (i : Int) (n : Nat) : Int := if i < 0 then i + n else i
/-- `e[i]`: the index is made a number first, which may run code of the user, and then the children are read. The child is the object itself. A slice is a new list with the children at `a`, `a + step` and so on, where `a` and their number `n` come from `PySlice_AdjustIndices`. All else is no key. -/
def SubscrLaw (f : IO ω → Obj → Obj → M ω Obj) : Prop := ∀ E self item s, let z := f E self item s
  (E.isIndex item = true → Then (E.asSsize item) s z fun i s' => let l := kids s' self
    (∀ k c, place i l.length = (k : Nat) → l[k]? = some c → z = (.ok c, s')) ∧
    (place i l.length < 0 ∨ (l.length : Int) ≤ place i l.length → z = (.error (.py (.indexError "child index out of range")), s'))) ∧
  (E.isIndex item = false → E.isSlice item = true → Then (E.unpack item) s z fun (start, stop, step) s' => step ≠ 0 → let l := kids s' self
    let (a, _, n) := adjustIndices l.length start stop step
    l.length < 2 ^ 59 → ∃ r, z = E.newList r s' ∧ r.length = n.toNat ∧ ∀ k : Nat, k < n → ∃ p : Nat, (p : Int) = a + k * step ∧ p < l.length ∧ r[k]? = l[p]?) ∧
  (E.isIndex item = false → E.isSlice item = false → z = (.error (typeError "element indices must be integers"), s))
/-- The element with the children `l` in its block `y` -/
def withKids (s : S ω) (self : Obj) (y : Extra) (l : List Obj) : S ω := s.put self { s.get self with extra := some { y with children := l } }
/-- `del e[i]`: the same places as `e[i]`. A slice takes away the children at `a + k * step`, `k < n`, and the others keep their order; the array keeps its size. -/
def DelSubscrLaw (f : IO ω → Obj → Obj → Option Obj → M ω Unit) : Prop := ∀ E self item s, let z := f E self item none s
  (E.isIndex item = true → Then (E.asSsize item) s z fun i s' => let l := kids s' self
    (∀ (k : Nat) y, place i l.length = k → k < l.length → (s'.get self).extra = some y → z = (.ok (), withKids s' self y (l.take k ++ l.drop (k + 1)))) ∧
    (place i l.length < 0 ∨ (l.length : Int) ≤ place i l.length → z = (.error (.py (.indexError "child assignment index out of range")), s'))) ∧
  (E.isIndex item = false → E.isSlice item = true → Then (E.unpack item) s z fun (start, stop, step) s' => step ≠ 0 → let l := kids s' self
    let (a, _, n) := adjustIndices l.length start stop step
    (n ≤ 0 → z = (.ok (), s')) ∧
    (0 < n → ∀ y, (s'.get self).extra = some y → z = (.ok (), withKids s' self y (((l.zipIdx).filter fun (_, p) => !decide (∃ k : Nat, k < n.toNat ∧ (p : Int) = a + k * step)).map (·.1))))) ∧
  (E.isIndex item = false → E.isSlice item = false → z = (.error (typeError "element indices must be integers"), s))
/-- What `e[i:j:k] = v` does at the state `s`, when the parts of the slice are known and `xs` are the items of `v`. A step that is not 1 asks for as many items as there are places, and this comes before the types of the items; the array has grown already if an item has a wrong type. With step 1 and `a ≤ b` the items stand for the children from `a` to `b`. With `b < a` the answer is not that of a list (bug textlibs-etree-slice-backward-dup): the children from `b` on move, but the items are written at `a`. Limit: fewer than 2**59 children after it. -/
def Stored (E : IO ω) (self : Obj) (start stop step : Int) (xs : List Obj) (s : S ω) (z : Except Exc Unit × S ω) : Prop :=
  let x := (s.get self).extra.getD (block none); let l := x.children
  let (a, b, n) := adjustIndices l.length start stop step
  isElem self s = true → l.length + xs.length < 2 ^ 59 →
  (step ≠ 1 → (xs.length : Int) ≠ n → z = (.error (.py (.valueError ("attempt to assign sequence of size " ++ toString xs.length ++ " to extended slice of size " ++ toString n))), withKids s self x l)) ∧
  (step = 1 ∨ (xs.length : Int) = n → ∀ y, ((xs.length : Int) ≤ n → y = x) → (n < xs.length → Room x (xs.length - n).toNat y) →
    (∀ u w c, xs = u ++ c :: w → (∀ c ∈ u, isElem c s = true) → isElem c s = false → z = (.error (typeError ("expected an Element, not \"" ++ cut 200 (E.tpName c) ++ "\"")), withKids s self y l)) ∧
    ((∀ c ∈ xs, isElem c s = true) →
      (step = 1 → a ≤ b → z = (.ok (), withKids s self y (l.take a.toNat ++ xs ++ l.drop b.toNat))) ∧
      (step = 1 → b < a → z = (.ok (), withKids s self y ((l.take (b.toNat + xs.length) ++ l.drop b.toNat).take a.toNat ++ xs ++ l.drop a.toNat))) ∧
      (step ≠ 1 → ∀ r, r.length = l.length → (∀ k p : Nat, k < xs.length → (p : Int) = a + k * step → r[p]? = xs[k]?) → (∀ p : Nat, (∀ k : Nat, k < xs.length → (p : Int) ≠ a + k * step) → r[p]? = l[p]?) → z = (.ok (), withKids s self y r))))
/-- `e[i] = v`: first the place, then the type of `v`. `e[i:j:k] = v`: the slice is unpacked, then `v` is read to its end; both may run code of the user, and then the children are read, and `Stored` holds. -/
def SetSubscrLaw (f : IO ω → Obj → Obj → Option Obj → M ω Unit) : Prop := ∀ E self item v s, let z := f E self item (some v) s
  (E.isIndex item = true → Then (E.asSsize item) s z fun i s' => let l := kids s' self
    (∀ (k : Nat) y, place i l.length = k → k < l.length → (s'.get self).extra = some y →
      (isElem v s' = false → z = (.error (typeError ("expected an Element, not \"" ++ cut 200 (E.tpName v) ++ "\"")), s')) ∧
      (isElem v s' = true → z = (.ok (), withKids s' self y (l.take k ++ [v] ++ l.drop (k + 1))))) ∧
    (place i l.length < 0 ∨ (l.length : Int) ≤ place i l.length → z = (.error (.py (.indexError "child assignment index out of range")), s'))) ∧
  (E.isIndex item = false → E.isSlice item = true → Then (E.unpack item) s z fun (start, stop, step) s' => step ≠ 0 →
    Then (E.fast v "assignment expects an iterable") s' z fun xs s => Stored E self start stop step xs s z) ∧
  (E.isIndex item = false → E.isSlice item = false → z = (.error (typeError "element indices must be integers"), s))

/-! ## The arithmetic of a slice -/

/-- What `PySlice_AdjustIndices` gives for a list of `m`, if anything is chosen -/
theorem adj_facts (m : Nat) (start stop step : Int) (h0 : step ≠ 0) (a b n : Int) (h : adjustIndices m start stop step = (a, b, n)) :
    0 ≤ n ∧ (0 < step → 0 ≤ a ∧ a ≤ m ∧ 0 ≤ b ∧ b ≤ m ∧ (n = 0 ↔ b ≤ a) ∧ (0 < n → a + (n - 1) * step < b ∧ b ≤ a + n * step)) ∧
    (step < 0 → a < m ∧ -1 ≤ b ∧ (0 < n → b < a + (n - 1) * step)) := by
  unfold adjustIndices at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨ha, hb, hn⟩ := h
  by_cases hs : 0 < step
  · have ea : 0 ≤ a ∧ a ≤ m := by rw [← ha]; unfold adjustOne; dsimp only; (repeat' split) <;> omega
    have eb : 0 ≤ b ∧ b ≤ m := by rw [← hb]; unfold adjustOne; dsimp only; (repeat' split) <;> omega
    rw [ha, hb, if_neg (by omega)] at hn
    by_cases hab : a < b
    · rw [if_pos hab, Int.tdiv_eq_ediv_of_nonneg (by omega)] at hn
      have h1 := Int.ediv_mul_le (b - a - 1) (show step ≠ 0 by omega)
      have h2 := Int.lt_ediv_add_one_mul_self (b - a - 1) hs
      have h3 := Int.ediv_nonneg (show 0 ≤ b - a - 1 by omega) (show 0 ≤ step by omega)
      rw [hn] at h2; rw [show (b - a - 1) / step = n - 1 by omega] at h1
      exact ⟨by omega, fun _ => ⟨ea.1, ea.2, eb.1, eb.2, by omega, fun _ => ⟨by omega, by omega⟩⟩, fun h => by omega⟩
    · rw [if_neg hab] at hn
      exact ⟨by omega, fun _ => ⟨ea.1, ea.2, eb.1, eb.2, by omega, fun _ => by omega⟩, fun h => by omega⟩
  · have hs : step < 0 := by omega
    have ea : a < m := by rw [← ha]; unfold adjustOne; dsimp only; (repeat' split) <;> omega
    have eb : -1 ≤ b := by rw [← hb]; unfold adjustOne; dsimp only; (repeat' split) <;> omega
    rw [ha, hb, if_pos hs] at hn
    by_cases hab : b < a
    · rw [if_pos hab, Int.tdiv_eq_ediv_of_nonneg (by omega)] at hn
      have h1 := Int.ediv_mul_le (a - b - 1) (show -step ≠ 0 by omega)
      have h3 := Int.ediv_nonneg (show 0 ≤ a - b - 1 by omega) (show 0 ≤ -step by omega)
      rw [show (a - b - 1) / -step = n - 1 by omega, Int.mul_neg] at h1
      exact ⟨by omega, fun h => by omega, fun _ => ⟨ea, eb, fun _ => by omega⟩⟩
    · rw [if_neg hab] at hn
      exact ⟨by omega, fun h => by omega, fun _ => ⟨ea, eb, fun _ => by omega⟩⟩
theorem mul_range {step n k : Int} (h0 : 0 ≤ k) (hk : k < n) : (0 < step → 0 ≤ k * step ∧ k * step ≤ (n - 1) * step) ∧ (step < 0 → k * step ≤ 0 ∧ (n - 1) * step ≤ k * step) := by
  refine ⟨fun h => ⟨Int.mul_nonneg h0 (by omega), Int.mul_le_mul_of_nonneg_right (by omega) (by omega)⟩, fun h => ⟨?_, Int.mul_le_mul_of_nonpos_right (by omega) (by omega)⟩⟩
  have := Int.mul_nonneg h0 (show 0 ≤ -step by omega); rw [Int.mul_neg] at this; omega
/-- Each place that is chosen is one of the list. -/
theorem adj_places (m : Nat) (start stop step : Int) (h0 : step ≠ 0) (a b n : Int) (h : adjustIndices m start stop step = (a, b, n)) (k : Nat) (hk : (k : Int) < n) :
    0 ≤ a + k * step ∧ a + k * step < m := by
  obtain ⟨hn, hp, hm⟩ := adj_facts m start stop step h0 a b n h
  obtain ⟨r1, r2⟩ := mul_range (step := step) (Int.natCast_nonneg k) hk
  by_cases hs : 0 < step
  · obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hp hs; have := p6 (by omega); have := r1 hs; omega
  · obtain ⟨p1, p2, p3⟩ := hm (by omega); have := p3 (by omega); have := r2 (by omega); omega
theorem toU_place (a step : Int) (k : Nat) (h0 : 0 ≤ a + k * step) (h1 : a + k * step < 2 ^ 64) : (toU (toU a + (k : Int) * toU step)) = a + k * step := by
  have e : toU (toU a + (k : Int) * toU step) = toU (a + k * step) := by
    unfold toU
    rw [Int.add_emod, Int.emod_emod, Int.mul_emod, Int.emod_emod, ← Int.mul_emod, ← Int.add_emod]
  rw [e]; unfold toU two64; exact Int.emod_eq_of_lt h0 (by omega)
theorem dropIdx_filter {α : Type} (p : Nat → Bool) (l : List α) : ∀ j, BytesObj.Seq.dropIdx p l j = ((l.zipIdx j).filter fun (_, i) => !p i).map (·.1) := by
  induction l with
  | nil => intro j; rfl
  | cons x l ih => intro j; simp only [BytesObj.Seq.dropIdx, List.zipIdx_cons, List.filter_cons, ih]; cases p j <;> simp
/-- The loop for a positive step and at least one place takes away exactly the children at these places. -/
theorem delLoop_done (l : List Obj) (start step L : Nat) (stop : Int) (p : Nat → Bool) (hstep : 1 ≤ step) (hL : 1 ≤ L) (hlast : start + (L - 1) * step < l.length)
    (hs1 : ((start + (L - 1) * step : Nat) : Int) < stop) (hs2 : stop ≤ ((start + L * step : Nat) : Int)) (hp : ∀ j, p j = true ↔ ∃ k, k < L ∧ j = start + k * step) :
    ∃ mem, BytesObj.Seq.delLoopL l.length step stop (L + 1) l start 0 = .ok mem ∧
      ∃ mem2, (if ((start + L * step : Nat) : Int) < l.length then BytesObj.Seq.memmoveL mem (((start + L * step : Nat) : Int) - L) ((start + L * step : Nat) : Int) (l.length - ((start + L * step : Nat) : Int)) else pure mem) = .ok mem2 ∧
        mem2.take (l.length - L) = BytesObj.Seq.dropIdx p l 0 := by
  obtain ⟨hPpos, hPgap, hPend, hPlow⟩ := BytesObj.Seq.posFacts start step L hstep p hp
  have hmulL : L ≤ L * step := Nat.le_mul_of_pos_right L hstep
  obtain ⟨mem, h1, h2, h3, h4⟩ := BytesObj.Seq.delLoop_spec l start step L (start + (L - 1) * step) (start + L * step) stop p hstep hL rfl rfl hlast hs1 hs2 hPpos hPgap hPend L 0 start l (L + 1)
    (by omega) (by simp) hL (by omega) rfl
    (by rw [Nat.sub_zero, BytesObj.Seq.dropIdx_keep p (l.take start) 0 (fun t ht => hPlow _ (by simp only [List.length_take] at ht; omega))]) rfl
  refine ⟨mem, h1, ?_⟩
  by_cases hE : start + L * step < l.length
  · rw [if_pos (by omega), show ((start + L * step : Nat) : Int) - (L : Int) = ((start + L * step - L : Nat) : Int) by omega,
      show (l.length : Int) - ((start + L * step : Nat) : Int) = ((l.length - (start + L * step) : Nat) : Int) by omega, BytesObj.Seq.memmoveL_nat mem _ _ _ (by omega) (by omega)]
    obtain ⟨-, b2, -⟩ := BytesObj.Seq.blit_facts mem (start + L * step - L) (start + L * step) (l.length - (start + L * step)) (by omega) (by omega)
    obtain ⟨t1, t2⟩ := h3 hE
    refine ⟨_, rfl, ?_⟩
    have : (L - 1) * step + step = L * step := by rw [← Nat.succ_mul, show (L - 1).succ = L by omega]
    rw [show l.length - L = start + L * step - L + (l.length - (start + L * step)) by omega, b2, t1, t2, ← BytesObj.Seq.kept_noP p l (start + L * step) (l.length - (start + L * step)) (by omega) (fun t ht => hPend _ (by omega)),
      show start + L * step + (l.length - (start + L * step)) = l.length by omega, List.take_length]
  · rw [if_neg (by omega)]; exact ⟨mem, rfl, h4 (by omega)⟩
theorem delExt_eq (l : List Obj) (start stop step : Int) (h0 : step ≠ 0) (a b n : Int) (h : adjustIndices l.length start stop step = (a, b, n)) (hn : 0 < n) :
    delExt l a b step n = .ok (((l.zipIdx).filter fun (_, p) => !decide (∃ k : Nat, k < n.toNat ∧ (p : Int) = a + k * step)).map (·.1)) := by
  refine Eq.trans (b := .ok (BytesObj.Seq.dropIdx (fun j => decide (∃ k : Nat, k < n.toNat ∧ (j : Int) = a + k * step)) l 0)) ?_ (congrArg _ (dropIdx_filter _ l 0))
  obtain ⟨L, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n by omega)
  obtain ⟨-, hp, hm⟩ := adj_facts _ _ _ _ h0 _ _ _ h
  have p0 := adj_places _ _ _ _ h0 _ _ _ h 0 hn
  have pl := adj_places _ _ _ _ h0 _ _ _ h (L - 1) (by omega)
  -- both directions are one ascending walk from `A`, `D` apart
  have go : ∀ (A D : Nat) (B : Int), 1 ≤ D → A + (L - 1) * D < l.length → ((A + (L - 1) * D : Nat) : Int) < B → B ≤ ((A + L * D : Nat) : Int) →
      (∀ j : Nat, (∃ k : Nat, k < L ∧ (j : Int) = a + k * step) ↔ ∃ k, k < L ∧ j = A + k * D) →
      (do
        let mem ← BytesObj.Seq.delLoopL l.length D B (((L : Nat) : Int).toNat + 1) l A 0
        let cur := (A : Int) + ((L : Nat) : Int) * D
        let mem ← if cur < l.length then BytesObj.Seq.memmoveL mem (cur - ((L : Nat) : Int)) cur (l.length - cur) else pure mem
        return mem.take (l.length - ((L : Nat) : Int)).toNat : Py (List Obj)) = .ok (BytesObj.Seq.dropIdx (fun j => decide (∃ k : Nat, k < ((L : Nat) : Int).toNat ∧ (j : Int) = a + k * step)) l 0) := by
    intro A D B h1 h2 h3 h4 h5
    obtain ⟨mem, e1, mem2, e2, e3⟩ := delLoop_done l A D L B (fun j => decide (∃ k : Nat, k < ((L : Nat) : Int).toNat ∧ (j : Int) = a + k * step)) h1 (by omega) h2 h3 h4 (fun j => by rw [decide_eq_true_iff]; exact h5 j)
    have c : (A : Int) + ((L : Nat) : Int) * D = ((A + L * D : Nat) : Int) := by push_cast; rfl
    simp only [Int.toNat_natCast] at e1 e3 ⊢
    rw [show (l.length : Int) - (L : Int) = ((l.length - L : Nat) : Int) by have := Nat.le_mul_of_pos_right (L - 1) h1; omega]
    simp only [e1, c, bind, Except.bind, Int.toNat_natCast]
    rw [← e3]
    split at e2 <;> rename_i q <;> simp only [q, if_true, if_false] <;> rw [e2] <;> rfl
  unfold delExt
  by_cases hs : 0 < step
  · obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hp hs
    obtain ⟨p6, p7⟩ := p6 hn
    obtain ⟨A, rfl⟩ := Int.eq_ofNat_of_zero_le p1
    obtain ⟨D, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ step by omega)
    have cast : ∀ k : Nat, ((A + k * D : Nat) : Int) = A + (k : Int) * D := fun k => by push_cast; rfl
    have e1 : (((L : Nat) : Int) - 1) = ((L - 1 : Nat) : Int) := by omega
    rw [e1] at p6
    simp only [show ¬((D : Int) < 0) by omega, if_false]
    refine go A D b (by omega) (by have := cast (L - 1); omega) (by rw [cast]; exact p6) (by rw [cast]; exact p7) fun j => ?_
    constructor <;> rintro ⟨k, h1, h2⟩ <;> exact ⟨k, h1, by have := cast k; omega⟩
  · obtain ⟨p1, p2, p3⟩ := hm (by omega)
    have e1 : (((L : Nat) : Int) - 1) = ((L - 1 : Nat) : Int) := by omega
    obtain ⟨A, hA⟩ := Int.eq_ofNat_of_zero_le pl.1
    obtain ⟨D, hD⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -step by omega)
    have cast : ∀ k : Nat, ((A + k * D : Nat) : Int) = A + (k : Int) * D := fun k => by push_cast; rfl
    have hs' : step = -(D : Int) := by omega
    have e2 : a + 1 + step * (((L : Nat) : Int) - 1) - 1 = A := by rw [e1, Int.mul_comm]; omega
    have back : ∀ k : Nat, k < L → a + (k : Int) * step = A + ((L - 1 - k : Nat) : Int) * D := by
      intro k hk
      have : ((L - 1 : Nat) : Int) * step = (k : Int) * step + ((L - 1 - k : Nat) : Int) * step := by rw [← Int.add_mul]; congr 1; omega
      have h2 : ((L - 1 - k : Nat) : Int) * step = -(((L - 1 - k : Nat) : Int) * D) := by rw [hs', Int.mul_neg]
      omega
    have top := back 0 (by omega)
    have cl : ((A + L * D : Nat) : Int) = ((A + (L - 1) * D : Nat) : Int) + D := by
      have : (L - 1) * D + D = L * D := by rw [← Nat.succ_mul, show (L - 1).succ = L by omega]
      omega
    have c1 := cast (L - 1)
    simp only [show step < 0 by omega, if_true, e2, hD]
    simp only [Nat.sub_zero, Int.natCast_zero, Int.zero_mul, Int.add_zero] at top
    refine go A D (a + 1) (by omega) (by omega) (by omega) (by omega) fun j => ?_
    constructor
    · rintro ⟨k, h1, h2⟩; exact ⟨L - 1 - k, by omega, by have := cast (L - 1 - k); have := back k h1; omega⟩
    · rintro ⟨k, h1, h2⟩
      refine ⟨L - 1 - k, by omega, ?_⟩
      have := cast k; have := back (L - 1 - k) (by omega)
      rw [show L - 1 - (L - 1 - k) = k by omega] at this; omega
/-- One item written into the list -/
theorem set_one (l : List Obj) (k : Nat) (v : Obj) (h : k < l.length) : l.set k v = l.take k ++ [v] ++ l.drop (k + 1) := by
  rw [List.set_eq_take_append_cons_drop, if_pos h]; simp
theorem cut_one (l : List Obj) (k : Nat) (h : k < l.length) : (shiftDown l ((k : Int) + 1) l.length (-1)).take (l.length - 1) = l.take k ++ l.drop (k + 1) := by
  have e := shiftDown_eq l (k + 1) l.length k (by omega) (-1) (by omega)
  rw [show ((k + 1 : Nat) : Int) = (k : Int) + 1 by omega] at e
  rw [e]; apply List.ext_getElem?; intro p
  have g := splice_get l [] k (k + 1) p (by omega) h
  simp only [List.append_nil, List.length_nil, Nat.add_zero, Nat.sub_zero] at g
  rw [g, take_get, shiftDown_nat _ _ _ _ (by omega)]
  by_cases h1 : p < k
  · rw [if_pos (by omega), if_neg (by omega), if_pos h1]
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : p < l.length - 1
    · rw [if_pos h2, if_pos (by omega)]; congr 1; omega
    · rw [if_neg h2, List.getElem?_eq_none (by omega)]

/-! ## The stores -/
theorem store_places (mem xs : List Obj) (pos : Nat → Nat) (inj : ∀ i j, i < xs.length → j < xs.length → pos i = pos j → i = j) (bnd : ∀ i, i < xs.length → pos i < mem.length) : ∀ n, n ≤ xs.length → ∀ p,
    ((∀ i, i < n → pos i = p → ((List.range n).foldl (fun m i => m.set (pos i) (xs.getD i default)) mem)[p]? = xs[i]?) ∧
     ((∀ i, i < n → pos i ≠ p) → ((List.range n).foldl (fun m i => m.set (pos i) (xs.getD i default)) mem)[p]? = mem[p]?)) := by
  intro n
  induction n with
  | zero => intro _ p; exact ⟨fun i h => by omega, fun _ => rfl⟩
  | succ n ih =>
    intro hn p
    have ih := ih (by omega) p
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [set_getElem?, foldl_set_length n (fun _ i => pos i) (fun _ i => xs.getD i default) mem]
    refine ⟨fun i hi e => ?_, fun h => ?_⟩
    · by_cases c : i = n
      · subst c; rw [if_pos ⟨e.symm, bnd i (by omega)⟩]; simp [show i < xs.length by omega]
      · rw [if_neg (fun h => c (inj i n (by omega) (by omega) (by omega)))]; exact ih.1 i (by omega) e
    · rw [if_neg (fun e => h n (by omega) e.1.symm)]; exact ih.2 fun i hi => h i (by omega)
theorem storeLoop_places (l xs r : List Obj) (a step : Int) (h0 : step ≠ 0) (hl : l.length < 2 ^ 59) (bnd : ∀ k : Nat, k < xs.length → 0 ≤ a + k * step ∧ a + k * step < l.length)
    (h1 : r.length = l.length) (h2 : ∀ k p : Nat, k < xs.length → (p : Int) = a + k * step → r[p]? = xs[k]?) (h3 : ∀ p : Nat, (∀ k : Nat, k < xs.length → (p : Int) ≠ a + k * step) → r[p]? = l[p]?) :
    Sequences.storeLoop l a step xs = r := by
  have e : Sequences.storeLoop l a step xs = (List.range xs.length).foldl (fun m i => m.set (a + i * step).toNat (xs.getD i default)) l := by
    unfold Sequences.storeLoop
    apply foldl_range_congr
    intro m i hi
    have := bnd i hi
    rw [toU_place a step i (by omega) (by omega)]; simp only [ix, Int.toNat_natCast]
  have inj : ∀ i j, i < xs.length → j < xs.length → (a + (i : Int) * step).toNat = (a + (j : Int) * step).toNat → i = j := by
    intro i j hi hj e
    have := bnd i hi; have := bnd j hj
    have : ((i : Int) - j) * step = 0 := by rw [Int.sub_mul]; omega
    rcases Int.mul_eq_zero.1 this with h | h
    · omega
    · exact absurd h h0
  rw [e]; apply List.ext_getElem?; intro p
  obtain ⟨g1, g2⟩ := store_places l xs (fun i => (a + (i : Int) * step).toNat) inj (fun i hi => by have := bnd i hi; omega) xs.length (Nat.le_refl _) p
  by_cases c : ∃ k : Nat, k < xs.length ∧ (p : Int) = a + k * step
  · obtain ⟨k, hk, hp⟩ := c
    rw [g1 k hk (by omega), h2 k p hk hp]
  · rw [g2 (fun i hi e => c ⟨i, hi, by have := bnd i hi; omega⟩), h3 p (fun k hk e => c ⟨k, hk, e⟩)]
/-- Step 1 with `b < a`: the children from `b` on move up, but the items are written at `a`. -/
theorem splice_back (l xs : List Obj) (a b : Nat) (hab : b < a) (ha : a ≤ l.length) (hs : (l.length : Int) + xs.length < two64) :
    let mem := if (xs.length : Int) > 0 then l ++ List.replicate xs.length 0 else l
    (Sequences.storeLoop (if (xs.length : Int) > 0 then shiftUp mem b l.length xs.length else mem) a 1 xs).take (l.length + xs.length) = (l.take (b + xs.length) ++ l.drop b).take a ++ xs ++ l.drop a := by
  intro mem
  cases hx : xs with
  | nil => simp [mem, hx, storeLoop_nil]
  | cons c w =>
    rw [← hx]
    have hpos : 0 < xs.length := by rw [hx]; simp
    simp only [mem, if_pos (show (xs.length : Int) > 0 by omega)]
    have hpad : (l ++ List.replicate xs.length 0).length = l.length + xs.length := by simp
    rw [shiftUp_eq _ b l.length _ (by omega), storeLoop_one _ _ _ (by omega)]
    apply List.ext_getElem?; intro p
    rw [take_get, store_nat _ _ _ _ (Nat.le_refl _) (by rw [foldl_set_length _ (fun _ j => l.length - 1 - j + xs.length) (fun m j => m.getD (l.length - 1 - j) default), hpad]; omega),
      shiftUp_nat _ _ _ _ (by omega) hpad, show (0 : Nat) = default from rfl, pad_get, pad_get]
    have ht : ((l.take (b + xs.length) ++ l.drop b).take a).length = a := by simp; omega
    have hf : ∀ p, p < a → ((l.take (b + xs.length) ++ l.drop b).take a)[p]? = if p < b + xs.length then l[p]? else l[p - xs.length]? := by
      intro p hp
      rw [List.getElem?_take_of_lt hp]
      by_cases c : p < b + xs.length
      · rw [if_pos c, List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt c]
      · rw [if_neg c, List.getElem?_append_right (by simp; omega), List.getElem?_drop]; congr 1; simp; omega
    by_cases h1 : p < a
    · rw [List.append_assoc, List.getElem?_append_left (by omega), hf p h1, if_pos (by omega), if_neg (by omega)]
      by_cases c : p < b + xs.length
      · rw [if_pos c, if_neg (by omega), if_pos (by omega)]
      · rw [if_neg c, if_pos (by omega), if_pos (by omega)]
    · rw [List.append_assoc, List.getElem?_append_right (by omega), ht]
      by_cases h2 : p < a + xs.length
      · rw [if_pos (by omega), if_pos (by omega), List.getElem?_append_left (by omega)]
      · rw [if_neg (show ¬(a ≤ p ∧ p < a + xs.length) by omega), List.getElem?_append_right (by omega), List.getElem?_drop]
        by_cases h3 : p < l.length + xs.length
        · rw [if_pos h3, if_pos (by omega), if_pos (by omega)]; congr 1; omega
        · rw [if_neg h3, List.getElem?_eq_none (by omega)]

/-! ## The proofs -/
theorem kids_block (s : S ω) (self : Obj) : ((s.get self).extra.getD (block none)).children = kids s self := by unfold kids; cases (s.get self).extra <;> rfl
theorem place_eq (s : S ω) (self : Obj) (i : Int) : (if i < 0 ∧ (s.get self).extra.isSome = true then i + (kids s self).length else i) = place i (kids s self).length := by
  unfold place kids; cases (s.get self).extra <;> simp
theorem getItem_run (s : S ω) (self : Obj) (i : Int) : (∀ k c, i = (k : Nat) → (kids s self)[k]? = some c → getItem self i s = (.ok c, s)) ∧
    (i < 0 ∨ ((kids s self).length : Int) ≤ i → getItem self i s = (.error (.py (.indexError "child index out of range")), s)) := by
  unfold kids getItem
  cases c : (s.get self).extra with
  | none => refine ⟨fun k c h h' => by simp at h', fun _ => by simp [c, noIndex]⟩
  | some x =>
    simp only [Option.map_some, Option.getD_some, bind_run, now_run, c, ite_run, err_run, pure_run]
    refine ⟨fun k c h h' => ?_, fun h => by rw [if_pos (by omega)]; rfl⟩
    have := (List.getElem?_eq_some_iff.1 h').1
    subst h; rw [if_neg (by omega)]; simp [List.getD, h']
theorem subscr_law : SubscrLaw (ω := ω) subscr := by
  intro E self item s z
  refine ⟨fun h => ?_, fun h h' => ?_, fun h h' => by simp [z, subscr, h, h', badKey]⟩
  · simp only [z, subscr, h, if_true, bind_run, Then]
    rcases E.asSsize item s with ⟨_ | i, s1⟩
    · rfl
    · simp only [now_run, count_eq, place_eq]; exact getItem_run s1 self _
  · simp only [z, subscr, h, h', Bool.false_eq_true, if_false, if_true, bind_run, Then]
    rcases E.unpack item s with ⟨_ | ⟨start, stop, step⟩, s1⟩
    · rfl
    · intro h0
      have h0 : step ≠ 0 := h0
      simp only [now_run]
      cases c : (s1.get self).extra with
      | none =>
        have k0 : kids s1 self = [] := by simp [kids, c]
        simp only [k0, List.length_nil]
        rcases ha : adjustIndices ((0 : Nat) : Int) start stop step with ⟨a, b, n⟩
        have hn : n ≤ 0 := by
          by_cases hn : 0 < n
          · have := adj_places 0 start stop step h0 a b n ha 0 hn; omega
          · omega
        exact fun _ => ⟨[], rfl, (Int.toNat_of_nonpos hn).symm, fun k hk => absurd (show (k : Int) < n from hk) (by omega)⟩
      | some x =>
        have kx : kids s1 self = x.children := by simp [kids, c]
        simp only [kx]
        rcases ha : adjustIndices (x.children.length : Int) start stop step with ⟨a, b, n⟩
        simp only [ite_run]
        by_cases hn : n ≤ 0
        · rw [if_pos hn]; exact fun _ => ⟨[], rfl, (Int.toNat_of_nonpos hn).symm, fun k hk => absurd (show (k : Int) < n from hk) (by omega)⟩
        · rw [if_neg hn]
          refine fun hl => ⟨_, rfl, by simp [pick], fun k hk => ?_⟩
          have hk : (k : Int) < n := hk
          obtain ⟨b1, b2⟩ := adj_places _ _ _ _ h0 _ _ _ ha k hk
          have lt : (x.children.length : Int) < 2 ^ 64 := by omega
          refine ⟨(a + k * step).toNat, by omega, by omega, ?_⟩
          simp only [pick, List.getElem?_map]
          rw [List.getElem?_range (by omega), Option.map_some, toU_place a step k b1 (by omega)]
          simp [List.getD, show (a + k * step).toNat < x.children.length by omega]
theorem withKids_eq {s : S ω} {self : Obj} {y : Extra} (h : (s.get self).extra = some y) (l : List Obj) : putKids self l s = (.ok (), withKids s self y l) := by
  simp only [putKids, upd_run, h, Option.map_some, withKids]
theorem setItem_run (E : IO ω) (s : S ω) (self : Obj) (i : Int) (v : Option Obj) :
    (∀ (k : Nat) y, i = k → k < (kids s self).length → (s.get self).extra = some y →
      (v = none → setItem E self i v s = (.ok (), withKids s self y ((kids s self).take k ++ (kids s self).drop (k + 1)))) ∧
      ∀ c, v = some c → (isElem c s = false → setItem E self i v s = (.error (typeError ("expected an Element, not \"" ++ cut 200 (E.tpName c) ++ "\"")), s)) ∧
        (isElem c s = true → setItem E self i v s = (.ok (), withKids s self y ((kids s self).take k ++ [c] ++ (kids s self).drop (k + 1))))) ∧
    (i < 0 ∨ ((kids s self).length : Int) ≤ i → setItem E self i v s = (.error (.py (.indexError "child assignment index out of range")), s)) := by
  unfold setItem
  cases c : (s.get self).extra with
  | none => refine ⟨fun k y h h' => by simp [kids, c] at h', fun _ => by simp [c, noIndex]⟩
  | some x =>
    have kx : kids s self = x.children := by simp [kids, c]
    simp only [kx, bind_run, now_run, c]
    refine ⟨fun k y h h' hy => ?_, fun h => by rw [if_pos (by omega)]; rfl⟩
    cases hy; subst h
    rw [if_neg (by omega)]
    refine ⟨fun hv => ?_, fun d hd => ⟨fun q => ?_, fun q => ?_⟩⟩
    · subst hv; simp only [cut_one _ _ h', withKids_eq c]
    · subst hd; simp [q, raiseTypeError, toString]
    · subst hd; simp only [bind_run, now_run, q, ite_run, Bool.true_eq_false, if_false, Int.toNat_natCast, set_one _ _ _ h', withKids_eq c]
theorem delSubscr_law : DelSubscrLaw (ω := ω) assSubscr := by
  intro E self item s z
  refine ⟨fun h => ?_, fun h h' => ?_, fun h h' => by simp [z, assSubscr, h, h', badKey]⟩
  · simp only [z, assSubscr, h, if_true, bind_run, Then]
    rcases E.asSsize item s with ⟨_ | i, s1⟩
    · rfl
    · simp only [now_run, count_eq, place_eq]
      obtain ⟨g1, g2⟩ := setItem_run E s1 self (place i (kids s1 self).length) none
      exact ⟨fun k y a b c => (g1 k y a b c).1 rfl, g2⟩
  · simp only [z, assSubscr, h, h', Bool.false_eq_true, if_false, if_true, bind_run, Then]
    rcases E.unpack item s with ⟨_ | ⟨start, stop, step⟩, s1⟩
    · rfl
    · intro h0
      have h0 : step ≠ 0 := h0
      simp only [delSlice, bind_run, now_run]
      cases c : (s1.get self).extra with
      | none =>
        have k0 : kids s1 self = [] := by simp [kids, c]
        simp only [k0, List.length_nil]
        exact ⟨fun _ => rfl, fun _ y hy => (nomatch hy)⟩
      | some x =>
        have kx : kids s1 self = x.children := by simp [kids, c]
        simp only [kx]
        rcases ha : adjustIndices (x.children.length : Int) start stop step with ⟨a, b, n⟩
        simp only [ite_run]
        refine ⟨fun hn => by rw [if_pos hn]; rfl, fun hn y hy => ?_⟩
        cases hy
        rw [if_neg (by omega), delExt_eq _ _ _ _ h0 _ _ _ ha hn]
        exact withKids_eq c _
theorem withKids_put (s : S ω) (self : Obj) (x y : Extra) (l l' : List Obj) : withKids (withKids s self x l) self y l' = withKids s self y l' := by
  simp only [withKids, get_put, put_put]
theorem isElem_put {s : S ω} {self : Obj} (h : isElem self s = true) (e : Elem) (c : Obj) : isElem c (s.put self e) = isElem c s := by
  simp only [isElem, S.put]; split
  · rename_i q; subst q; exact h.symm
  · rfl
theorem find_bad {l : List Obj} {p : Obj → Bool} (u w c) (h : l = u ++ c :: w) (h1 : ∀ c ∈ u, p c = true) (h2 : p c = false) : l.find? (fun v => !p v) = some c := by
  subst h; rw [List.find?_append, List.find?_eq_none.2 (by intro v hv; simp [h1 v hv])]; simp [h2]
theorem storeSlice_run (E : IO ω) (self : Obj) (start stop step : Int) (h0 : step ≠ 0) (xs : List Obj) (s : S ω) (x : Extra) (hx : (s.get self).extra = some x) :
    Stored E self start stop step xs s (storeSlice E self xs start stop step s) := by
  have kx : kids s self = x.children := by simp [kids, hx]
  unfold Stored
  simp only [hx, Option.getD_some]
  rcases ha : adjustIndices (x.children.length : Int) start stop step with ⟨a, b, n⟩
  obtain ⟨f1, f2, f3⟩ := adj_facts _ _ _ _ h0 _ _ _ ha
  simp only
  intro he hs
  have self_eq : withKids s self x x.children = s := by simp only [withKids]; rw [← hx]; exact put_self he
  refine ⟨fun h1 h2 => ?_, fun h1 y hy0 hy => ?_⟩
  · rw [self_eq]; simp [storeSlice, kx, ha, h1, h2, toString]; rfl
  have hy1 : y.children = x.children := by
    by_cases g : (xs.length : Int) ≤ n
    · rw [hy0 g]
    · exact (room_children (hy (by omega))).1
  -- after the resize
  obtain ⟨s2, e2, s2y, s2k, s2e⟩ : ∃ s2, (if (xs.length : Int) > n then resize self (xs.length - n).toNat else pure ()) s = (.ok (), s2) ∧
      (∃ y', (s2.get self).extra = some y' ∧ ∀ l, withKids s2 self y' l = withKids s self y l) ∧ s2 = withKids s self y x.children ∧ ∀ c, isElem c s2 = isElem c s := by
    by_cases g : (xs.length : Int) > n
    · refine ⟨withKids s self y x.children, ?_, ⟨y, by simp [withKids, ← hy1], fun l => withKids_put _ _ _ _ _ _⟩, rfl, fun c => isElem_put he _ c⟩
      rw [if_pos g, resize_put (by rw [hx]; rfl) (by omega) (hy g)]
      simp only [withKids, ← hy1]
    · have : y = x := hy0 (by omega)
      subst this
      exact ⟨s, by rw [if_neg g]; rfl, ⟨y, hx, fun l => rfl⟩, self_eq.symm, fun c => rfl⟩
  have run : storeSlice E self xs start stop step s = (match xs.find? fun v => !isElem v s with
      | some v => raiseTypeError E v
      | none => putKids self ((storeLoop (if (xs.length : Int) < n then shiftDown (if (xs.length : Int) > n then x.children ++ List.replicate (xs.length - n).toNat 0 else x.children) b x.children.length (xs.length - n)
          else if (xs.length : Int) > n then shiftUp (if (xs.length : Int) > n then x.children ++ List.replicate (xs.length - n).toNat 0 else x.children) b x.children.length (xs.length - n)
          else (if (xs.length : Int) > n then x.children ++ List.replicate (xs.length - n).toNat 0 else x.children)) a step xs).take (x.children.length + (xs.length - n)).toNat)) s2 := by
    unfold storeSlice
    simp only [bind_run, now_run, kx, ha, ite_run]
    rw [if_neg (by omega)]
    rw [ite_run] at e2
    generalize (storeLoop _ a step xs).take _ = out
    split at e2 <;> rename_i g
    · rw [if_pos g, e2]; simp only [s2e]
    · rw [if_neg g]; cases e2; rfl
  rw [run]
  refine ⟨fun u w c e h2 h3 => ?_, fun hall => ?_⟩
  · rw [find_bad u w c e h2 h3]; simp only [raiseTypeError, err_run, toString, s2k]
  have : xs.find? (fun v => !isElem v s) = none := List.find?_eq_none.2 (by intro v hv; simp [hall v hv])
  rw [this]; simp only
  obtain ⟨y', s2y, s2w⟩ := s2y
  rw [withKids_eq s2y, s2w]
  refine ⟨fun h1 hab => ?_, fun h1 hab => ?_, fun h1 r r1 r2 r3 => ?_⟩
  · subst h1
    obtain ⟨p1, p2, p3, p4, p5, p6⟩ := f2 (by omega)
    obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le p1
    obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le p3
    have := splice_c x.children xs a b (by omega) (by omega) (by unfold two64; omega) n (by
      by_cases q : 0 < n
      · have := p6 q; omega
      · have := p5.1 (by omega); omega)
    simp only [Int.toNat_natCast] at this ⊢
    exact congrArg (fun l => (Except.ok (), withKids s self y l)) this
  · subst h1
    obtain ⟨p1, p2, p3, p4, p5, p6⟩ := f2 (by omega)
    obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le p1
    obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le p3
    have hn : n = 0 := p5.2 (by omega)
    subst hn
    have := splice_back x.children xs a b (by omega) (by omega) (by unfold two64; omega)
    rw [if_neg (by omega)]
    simp only [Int.sub_zero, Int.toNat_natCast, show ((x.children.length : Int) + (xs.length : Int)).toNat = x.children.length + xs.length by omega] at this ⊢
    exact congrArg (fun l => (Except.ok (), withKids s self y l)) this
  · have hn : (xs.length : Int) = n := by rcases h1' : h1 with _; omega
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), show ((x.children.length : Int) + ((xs.length : Int) - n)).toNat = x.children.length by omega,
      storeLoop_places x.children xs r a step h0 (by omega) (fun k hk => adj_places _ _ _ _ h0 _ _ _ ha k (by omega)) r1 r2 r3, ← r1, List.take_length]
theorem setSubscr_law : SetSubscrLaw (ω := ω) assSubscr := by
  intro E self item v s z
  refine ⟨fun h => ?_, fun h h' => ?_, fun h h' => by simp [z, assSubscr, h, h', badKey]⟩
  · simp only [z, assSubscr, h, if_true, bind_run, Then]
    rcases E.asSsize item s with ⟨_ | i, s1⟩
    · rfl
    · simp only [now_run, count_eq, place_eq]
      obtain ⟨g1, g2⟩ := setItem_run E s1 self (place i (kids s1 self).length) (some v)
      exact ⟨fun k y a b c => (g1 k y a b c).2 v rfl, g2⟩
  · simp only [z, assSubscr, h, h', Bool.false_eq_true, if_false, if_true, bind_run, Then]
    rcases E.unpack item s with ⟨_ | ⟨start, stop, step⟩, s1⟩
    · rfl
    · intro h0
      have h0 : step ≠ 0 := h0
      simp only [setSlice, bind_run, now_run]
      rcases E.fast v "assignment expects an iterable" s1 with ⟨_ | xs, s⟩
      · rfl
      simp only [ite_run]
      cases c : (s.get self).extra with
      | some x => simpa [c] using storeSlice_run E self start stop step h0 xs s x c
      | none =>
        simp only [Option.isNone_none, if_true, createExtra, upd_run, staticChildren]
        have := storeSlice_run E self start stop step h0 xs (s.put self { s.get self with extra := some (block none) }) (block none) (by simp)
        unfold Stored at this ⊢
        simp only [c, get_put, Option.getD_some, Option.getD_none] at this ⊢
        rcases ha : adjustIndices (([] : List Obj).length : Int) start stop step with ⟨a, b, n⟩
        rw [ha] at this
        intro he
        simp only [isElem_put he, withKids, get_put, put_put] at this
        exact this he
end PyLean.TextLibs.EtC

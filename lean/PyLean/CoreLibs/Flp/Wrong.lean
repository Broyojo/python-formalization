import PyLean.CoreLibs.Flp.Use
import PyLean.CoreLibs.Flp.Deep

/-! Functions that the laws of Flp refuse, each with one change. By Use.lean the law of a function gives its answer in the world W0; here one call of each shows another one. -/

namespace PyLean.CoreLibs.Flp.Wrong

/-- Calls of the outside: 0 hash, 1 ==, 2 repr, 3 lookup, 4 keys(), 5 a value, 6 an update, 7 a comparison, 8 repr of a dict -/
abbrev L := List (Nat × Nat × Nat)
abbrev R := St Nat L
def note (a b c : Nat) (s : R) : R := { s with out := s.out ++ [(a, b, c)] }
def dicts (o : Nat) : List (Nat × Nat) := if o = 400 then [(11, 31), (7, 32)] else if o = 402 then [(9, 0)] else []
/-- The objects are numbers, and the last digit is the text of a key: 1 and 11 are two equal keys. The hash is the rest by 5, so 1 and 6 have the same one. 50 to 59 are cells, 60 to 69 immortal, 100 and 101 frames, 200 and 201 proxies of 100 and 202 one of 101; 400 is a dict, keys() of 401 and `[]` of 402 raise. hash() of 98 and 99 raises, that of 98 a KeyError; repr() of 96 raises. -/
def W0 : World Nat L where
  none := 0
  names f := if f = 100 then [1, 2, 3, 4] else [1, 5, 1]
  kinds f := if f = 100 then [0x20, 0x40, 0x60, 0x30] else [0x20, 0x20, 0x20]
  nameHash n := (n % 5 : Nat)
  isCell o := decide (50 ≤ o ∧ o < 60)
  immortal o := decide (60 ≤ o ∧ o < 70)
  isFrame o := decide (o = 100 ∨ o = 101)
  proxy o := if o = 200 ∨ o = 201 then some 100 else if o = 202 then some 101 else none
  isDict o := decide (400 ≤ o)
  typeName _ := cs "t"
  isKeyError e := decide (e = 5)
  hash k s := if k = 99 then (.error (.out 8), note 0 k 0 s) else if k = 98 then (.error (.out 5), note 0 k 0 s) else (.ok (k % 5 : Nat), note 0 k 0 s)
  eq n k s := (.ok (decide (n % 10 = k % 10)), note 1 n k s)
  repr k s := if k = 96 then (.error (.out 8), note 2 k 0 s) else (.ok (cs "r"), note 2 k 0 s)
  find d k s := (.ok (d.findIdx? fun p => decide (p.1 % 10 = k % 10)), note 3 k 0 s)
  keys o s := if o = 401 then (.error (.out 9), note 4 o 0 s) else (.ok ((dicts o).map (·.1)), note 4 o 0 s)
  item o k s := match (dicts o).lookup k with | some v => if o = 402 then (.error (.out 9), note 5 o k s) else (.ok v, note 5 o k s) | none => (.error (.key k), note 5 o k s)
  update d o s := if o = 401 then (.error (.out 9), note 6 o 0 s) else (.ok (d ++ dicts o), note 6 o 0 s)
  compare d o op s := (.ok (1000 + 100 * op + d.length), note 7 o op s)
  reprDict d s := if d.length = 2 then (.error (.out 9), note 8 0 0 s) else (.ok (cs "{r}"), note 8 0 0 s)
/-- W0 is a world as Use.lean asks for it. -/
theorem P0 : Sound W0 where
  place d k s j s' h := by
    simp only [W0, Prod.mk.injEq, Except.ok.injEq] at h
    exact (List.findIdx?_eq_some_iff_getElem.1 h.1).1
  extra d k s r s' f h e := by simp only [W0, Prod.mk.injEq] at e; rw [← e.2]; exact h
  free f i := by
    show (if f = 100 then [0x20, 0x40, 0x60, 0x30] else [0x20, 0x20, 0x20]).getD i 0 ≠ 128
    split <;> (rcases i with _ | _ | _ | _ | i <;> simp)
/-- a = 21, b = 22 in a cell, c has an empty cell, the hidden d = 23, and two extra names -/
def s0 : R := { frames := fun f => if f = 100 then ⟨[some 21, some 50, some 51, some 23], some [(7, 27), (8, 28)], none⟩ else ⟨[some 60, none, none], none, none⟩, cells := fun c => if c = 50 then some 22 else none, reprs := [], out := [] }
/-- A cell in the place of a plain variable, and no value for the hidden one -/
def s1 : R := { s0 with frames := fun f => if f = 100 then ⟨[some 50, some 50, some 24, none], none, some [25]⟩ else ⟨[none, none, some 26], some [], none⟩ }
/-- What is compared of a state: the two frames, the cells 50 and 51, the open calls of repr() and the calls of the outside -/
structure Seen where
  f : Fr Nat
  g : Fr Nat
  a : Option Nat
  b : Option Nat
  reprs : List Nat
  out : L
  deriving DecidableEq
def st (s : R) : Seen := ⟨s.frames 100, s.frames 101, s.cells 50, s.cells 51, s.reprs, s.out⟩
deriving instance DecidableEq for Except
def obs {α : Type} (y : α × R) : α × Seen := (y.1, st y.2)
theorem differ {α : Type} {a b : α × R} (h : a = b) (n : obs a ≠ obs b) : False := n (congrArg obs h)
theorem differs {α : Type} {a b : α} (h : a = b) (n : a ≠ b) : False := n h

/-! ### framelocalsproxy_getval(), _hasval(): the cell itself; every cell is opened; only that of a free variable; an empty cell is a value; the hidden variable has none -/
theorem getval_wrong1 : ¬Law { fns with getval := fun _ f i s => slot f i s } := fun q => differs (getval_det q (W := W0) 100 1 s0) (by decide +kernel)
theorem getval_wrong2 : ¬Law { fns with getval := fun W f i s => (slot f i s).bind fun o => if W.isCell o then s.cells o else some o } := fun q => differs (getval_det q (W := W0) 100 0 s1) (by decide +kernel)
theorem getval_wrong3 : ¬Law { fns with getval := fun W f i s => (slot f i s).bind fun o => if kind_ W f i = 0x80 ∧ W.isCell o then s.cells o else some o } := fun q => differs (getval_det q (W := W0) 100 1 s0) (by decide +kernel)
theorem getval_wrong4 : ¬Law { fns with getval := fun W f i s => (getval_ W f i s).orElse fun _ => slot f i s } := fun q => differs (getval_det q (W := W0) 100 2 s0) (by decide +kernel)
theorem hasval_wrong1 : ¬Law { fns with hasval := fun _ f i s => (slot f i s).isSome } := fun q => differs (hasval_det q (W := W0) 100 2 s0) (by decide +kernel)
theorem hasval_wrong2 : ¬Law { fns with hasval := fun W f i s => hasval_ W f i s && kind_ W f i &&& 0x10 == 0 } := fun q => differs (hasval_det q (W := W0) 100 3 s0) (by decide +kernel)
theorem hasval_wrong3 : ¬Law { fns with hasval := fun W f i s => !hasval_ W f i s } := fun q => differs (hasval_det q (W := W0) 100 0 s0) (by decide +kernel)

/-! ### framelocalsproxy_getkeyindex(): read is not looked at, twice; only the same object; always ==; a failing hash() is no key; == after the same object was found without a value; the value for a write; the names of another hash are compared -/
theorem getkeyindex_wrong1 : ¬Law { fns with getkeyindex := fun W f k _ s => getkeyindex_ W f k true s } := fun q => differ (getkeyindex_det q (W := W0) 100 3 false s0) (by decide +kernel)
theorem getkeyindex_wrong2 : ¬Law { fns with getkeyindex := fun W f k _ s => getkeyindex_ W f k false s } := fun q => differ (getkeyindex_det q (W := W0) 100 3 true s0) (by decide +kernel)
theorem getkeyindex_wrong3 : ¬Law { fns with getkeyindex := fun W f k r s => match W.hash k s with | (.error e, s) => (.error e, s) | (.ok _, s) => (.ok (same_ W f k r s (W.names f).zipIdx false).2, s) } := fun q => differ (getkeyindex_det q (W := W0) 100 11 true s0) (by decide +kernel)
theorem getkeyindex_wrong4 : ¬Law { fns with getkeyindex := fun W f k r s => match W.hash k s with | (.error e, s) => (.error e, s) | (.ok h, s) => equal_ W f k h r (W.names f).zipIdx s } := fun q => differ (getkeyindex_det q (W := W0) 100 1 true s0) (by decide +kernel)
theorem getkeyindex_wrong5 : ¬Law { fns with getkeyindex := fun W f k r s => match getkeyindex_ W f k r s with | (.error _, s) => (.ok none, s) | y => y } := fun q => differ (getkeyindex_det q (W := W0) 100 99 true s0) (by decide +kernel)
theorem getkeyindex_wrong6 : ¬Law { fns with getkeyindex := fun W f k r s => match W.hash k s with | (.error e, s) => (.error e, s) | (.ok h, s) => match (same_ W f k r s (W.names f).zipIdx false).2 with | some x => (.ok (some x), s) | none => equal_ W f k h r (W.names f).zipIdx s } := fun q => differ (getkeyindex_det q (W := W0) 100 3 true s0) (by decide +kernel)
theorem getkeyindex_wrong7 : ¬Law { fns with getkeyindex := fun W f k r s => match getkeyindex_ W f k r s with | (.ok (some (i, _)), s) => (.ok (some (i, getval_ W f i s)), s) | y => y } := fun q => differ (getkeyindex_det q (W := W0) 100 1 false s0) (by decide +kernel)
theorem getkeyindex_wrong8 : ¬Law { fns with getkeyindex := fun W f k r s => getkeyindex_ { W with nameHash := fun _ => match (W.hash k s).1 with | .ok h => h | .error _ => 0 } f k r s } := fun q => differ (getkeyindex_det q (W := W0) 100 12 true s0) (by decide +kernel)

/-! ### framelocalsproxy_getitem(): the extra names are not looked at; the key instead of the text; a failing repr() is lost; None for a name without a value -/
theorem getitem_wrong1 : ¬Law { fns with getitem := fun W f k s => match getkeyindex_ W f k true s with | (.ok none, s) => undefined_ W k s | _ => getitem_ W f k s } := fun q => differ (getitem_det q P0 100 7 s0) (by decide +kernel)
theorem getitem_wrong2 : ¬Law { fns with getitem := fun W f k s => match getitem_ W f k s with | (.error (.msg _ _), s) => (.error (.key k), s) | y => y } := fun q => differ (getitem_det q P0 100 9 s0) (by decide +kernel)
theorem getitem_wrong3 : ¬Law { fns with getitem := fun W f k s => match getitem_ W f k s with | (.error (.out _), s) => (.error (.key k), s) | y => y } := fun q => differ (getitem_det q P0 100 96 s0) (by decide +kernel)
theorem getitem_wrong4 : ¬Law { fns with getitem := fun W f k s => match getitem_ W f k s with | (.error _, s) => (.ok W.none, s) | y => y } := fun q => differ (getitem_det q P0 100 3 s0) (by decide +kernel)

/-! ### add_overwritten_fast_local(): the old ones are lost; at the front; only when there is a tuple -/
theorem addOverwritten_wrong1 : ¬Law { fns with addOverwritten := fun f o s => s.on f fun r => { r with saved := some [o] } } := fun q => differ (congrArg (Prod.mk ()) (q.addOverwritten 100 21 s1)) (by decide +kernel)
theorem addOverwritten_wrong2 : ¬Law { fns with addOverwritten := fun f o s => s.on f fun r => { r with saved := some (o :: r.saved.getD []) } } := fun q => differ (congrArg (Prod.mk ()) (q.addOverwritten 100 21 s1)) (by decide +kernel)
theorem addOverwritten_wrong3 : ¬Law { fns with addOverwritten := fun f o s => s.on f fun r => { r with saved := r.saved.map (· ++ [o]) } } := fun q => differ (congrArg (Prod.mk ()) (q.addOverwritten 100 21 s0)) (by decide +kernel)

/-! ### framelocalsproxy_setitem(): a cell is replaced; the old value is not kept; an immortal one is; the same object is; a variable can be deleted; a missing name is deleted without an error; the key of an extra name is replaced; an exception of hash() is lost; the hidden variable is changed -/
theorem setitem_wrong1 : ¬Law { fns with setitem := fun W f k v s => setitem_ { W with isCell := fun _ => false } f k v s } := fun q => differ (setitem_det q P0 100 2 (some 29) s0) (by decide +kernel)
theorem setitem_wrong2 : ¬Law { fns with setitem := fun W f k v s => setitem_ { W with immortal := fun _ => true } f k v s } := fun q => differ (setitem_det q P0 100 1 (some 29) s0) (by decide +kernel)
theorem setitem_wrong3 : ¬Law { fns with setitem := fun W f k v s => setitem_ { W with immortal := fun _ => false } f k v s } := fun q => differ (setitem_det q P0 101 1 (some 29) s0) (by decide +kernel)
theorem setitem_wrong4 : ¬Law { fns with setitem := fun W f k v s => match getkeyindex_ W f k false s, v with | (.ok (some (i, _)), s), some v => (match slot f i s with | some o => (.ok (), addOverwritten_ f o (store_ W f i v s)) | none => setitem_ W f k (some v) s) | _, v => setitem_ W f k v s } := fun q => differ (setitem_det q P0 100 1 (some 21) s0) (by decide +kernel)
theorem setitem_wrong5 : ¬Law { fns with setitem := fun W f k v s => match getkeyindex_ W f k false s, v with | (.ok (some (i, _)), s), none => (.ok (), s.on f fun r => { r with fast := r.fast.set i none }) | _, v => setitem_ W f k v s } := fun q => differ (setitem_det q P0 100 1 none s0) (by decide +kernel)
theorem setitem_wrong6 : ¬Law { fns with setitem := fun W f k v s => match setitem_ W f k v s with | (.error (.key _), s) => (.ok (), s) | y => y } := fun q => differ (setitem_det q P0 100 9 none s0) (by decide +kernel)
theorem setitem_wrong7 : ¬Law { fns with setitem := fun W f k v s => match setitem_ W f k v s with | (.ok (), s') => (.ok (), s'.on f fun r => { r with extra := r.extra.map (·.map fun p => if (s.frames f).extra.any (·.any (·.1 = p.1)) ∧ some p.2 = v then (k, p.2) else p) }) | y => y } := fun q => differ (setitem_det q P0 100 17 (some 29) s0) (by decide +kernel)
theorem setitem_wrong8 : ¬Law { fns with setitem := fun W f k v s => match setitem_ W f k v s with | (.error (.out _), s) => (.error (.key k), s) | y => y } := fun q => differ (setitem_det q P0 100 99 (some 29) s0) (by decide +kernel)
theorem setitem_wrong9 : ¬Law { fns with setitem := fun W f k v s => setitem_ { W with kinds := fun f => (W.kinds f).map (· &&& 0xe0) } f k v s } := fun q => differ (setitem_det q P0 100 4 (some 29) s0) (by decide +kernel)
/-- A free variable: the place gets the value and the cell is lost for the other functions. -/
def W1 : World Nat L := { W0 with names := fun _ => [1], kinds := fun _ => [0x80] }
theorem setitem_wrong10 : ¬Law { fns with setitem := fun W f k v s => setitem_ { W with kinds := fun f => (W.kinds f).map (· &&& 0x70) } f k v s } := fun q => by
  let s : R := { s0 with frames := fun _ => ⟨[some 50], none, none⟩ }
  have h := (((q.setitem W1 100 1 (some 29) s).2 1 (note 0 1 0 s) rfl).1 0 rfl ⟨by simp, by unfold Hidden; decide⟩ (by simp)).2 29 rfl (by intro _ o h; cases h; rfl) { note 0 1 0 s with cells := fun c' => if c' = 50 then some 29 else s.cells c' }
    ⟨fun c h _ _ => (by cases h; rfl), fun h _ => (by cases h), fun h => (by cases h), fun o h _ n => (by cases h; exact absurd ⟨.inl rfl, rfl⟩ n)⟩
  exact differ h (by decide +kernel)

/-! ### framelocalsproxy_merge(): another object is taken as empty; the last key first; only the first key; the keys instead of the values; a failure is told without an exception -/
theorem merge_wrong1 : ¬Law { fns with merge := fun W f o s => if W.isDict o = false ∧ W.proxy o = none then (.ok (), s) else merge_ W f o s } := fun q => differ (merge_det q P0 100 3 s0) (by decide +kernel)
theorem merge_wrong2 : ¬Law { fns with merge := fun W f o s => match mapKeys_ W o s with | (.ok l, s) => (if W.isDict o = false ∧ W.proxy o = none then (.error none, s) else mergeLoop_ W f o l.reverse s) | _ => merge_ W f o s } := fun q => differ (merge_det q P0 100 400 s0) (by decide +kernel)
theorem merge_wrong3 : ¬Law { fns with merge := fun W f o s => match mapKeys_ W o s with | (.ok l, s) => (if W.isDict o = false ∧ W.proxy o = none then (.error none, s) else mergeLoop_ W f o (l.take 1) s) | _ => merge_ W f o s } := fun q => differ (merge_det q P0 100 400 s0) (by decide +kernel)
theorem merge_wrong4 : ¬Law { fns with merge := fun W f o s => merge_ { W with item := fun _ k s => (.ok k, s) } f o s } := fun q => differ (merge_det q P0 100 400 s0) (by decide +kernel)
theorem merge_wrong5 : ¬Law { fns with merge := fun W f o s => match merge_ W f o s with | (.error _, s) => (.error none, s) | y => y } := fun q => differ (merge_det q P0 100 401 s0) (by decide +kernel)

/-! ### keys(), values(), items(), len(), iter(), reversed(): the extra names are left out, or come first, or names without a value are there -/
theorem keys_wrong1 : ¬Law { fns with keys := fun W f s => keysLoop_ W f s (W.names f).zipIdx [] } := fun q => differs (q.keys W0 100 s0) (by decide +kernel)
theorem keys_wrong2 : ¬Law { fns with keys := fun W f s => ((s.frames f).extra.getD []).map (·.1) ++ keysLoop_ W f s (W.names f).zipIdx [] } := fun q => differs (q.keys W0 100 s0) (by decide +kernel)
theorem keys_wrong3 : ¬Law { fns with keys := fun W f s => W.names f ++ ((s.frames f).extra.getD []).map (·.1) } := fun q => differs (q.keys W0 100 s0) (by decide +kernel)
theorem keys_wrong4 : ¬Law { fns with keys := fun W f s => (keys_ W f s).eraseDups } := fun q => differs (q.keys W0 101 { s1 with frames := fun _ => ⟨[some 1, none, some 2], none, none⟩ }) (by decide +kernel)
theorem values_wrong1 : ¬Law { fns with values := fun W f s => valuesLoop_ W f s (W.names f).zipIdx [] } := fun q => differs (q.values W0 100 s0) (by decide +kernel)
theorem values_wrong2 : ¬Law { fns with values := fun _ f s => (s.frames f).fast.filterMap id ++ ((s.frames f).extra.getD []).map (·.2) } := fun q => differs (q.values W0 100 s0) (by decide +kernel)
theorem values_wrong3 : ¬Law { fns with values := fun W f s => keys_ W f s } := fun q => differs (q.values W0 100 s0) (by decide +kernel)
theorem items_wrong1 : ¬Law { fns with items := fun W f s => itemsLoop_ W f s (W.names f).zipIdx [] } := fun q => differs (q.items W0 100 s0) (by decide +kernel)
theorem items_wrong2 : ¬Law { fns with items := fun W f s => (items_ W f s).map fun p => (p.2, p.1) } := fun q => differs (q.items W0 100 s0) (by decide +kernel)
theorem items_wrong3 : ¬Law { fns with items := fun W f s => (s.frames f).extra.getD [] ++ itemsLoop_ W f s (W.names f).zipIdx [] } := fun q => differs (q.items W0 100 s0) (by decide +kernel)
theorem length_wrong1 : ¬Law { fns with length := fun W f s => (W.names f).length + ((s.frames f).extra.getD []).length } := fun q => differs (q.length W0 100 s0) (by decide +kernel)
theorem length_wrong2 : ¬Law { fns with length := fun W f s => lengthLoop_ W f s (W.names f).zipIdx 0 } := fun q => differs (q.length W0 100 s0) (by decide +kernel)
theorem length_wrong3 : ¬Law { fns with length := fun W f s => length_ W f s + if (s.frames f).extra = none then 0 else 1 } := fun q => differs (q.length W0 100 s0) (by decide +kernel)
theorem iter_wrong1 : ¬Law { fns with iter := fun W f s => .list (keys_ W f s) } := fun q => differs (q.iter W0 100 s0) (by decide +kernel)
theorem iter_wrong2 : ¬Law { fns with iter := fun W f s => .iter (values_ W f s) } := fun q => differs (q.iter W0 100 s0) (by decide +kernel)
theorem iter_wrong3 : ¬Law { fns with iter := fun W f s => .iter (keysLoop_ W f s (W.names f).zipIdx []) } := fun q => differs (q.iter W0 100 s0) (by decide +kernel)
theorem reversed_wrong1 : ¬Law { fns with reversed := fun W f s => .list (keys_ W f s) } := fun q => differs (q.reversed W0 100 s0) (by decide +kernel)
theorem reversed_wrong2 : ¬Law { fns with reversed := fun W f s => .iter (keys_ W f s).reverse } := fun q => differs (q.reversed W0 100 s0) (by decide +kernel)
theorem reversed_wrong3 : ¬Law { fns with reversed := fun W f s => .list (values_ W f s).reverse } := fun q => differs (q.reversed W0 100 s0) (by decide +kernel)

/-! ### framelocalsproxy_new(), _PyFrameLocalsProxy_New(): any object is taken; keywords are; they are looked at first; no argument or two; another text -/
theorem new_wrong1 : ¬Law { fns with new := fun W l n => new_ { W with isFrame := fun _ => true } l n } := fun q => differs (new_det q (W := W0) [3] 0) (by decide +kernel)
theorem new_wrong2 : ¬Law { fns with new := fun W l _ => new_ W l 0 } := fun q => differs (new_det q (W := W0) [100] 1) (by decide +kernel)
theorem new_wrong3 : ¬Law { fns with new := fun W l n => if l.length = 1 ∧ 0 < n then .error (typeError "FrameLocalsProxy takes no keyword arguments") else new_ W l n } := fun q => differs (new_det q (W := W0) [3] 1) (by decide +kernel)
theorem new_wrong4 : ¬Law { fns with new := fun W l n => match l with | a :: _ => new_ W [a] n | [] => new_ W [] n } := fun q => differs (new_det q (W := W0) [100, 101] 0) (by decide +kernel)
theorem new_wrong5 : ¬Law { fns with new := fun W l n => if l.length = 1 then new_ W l n else .error (typeError "FrameLocalsProxy expected 1 argument, got 0") } := fun q => differs (new_det q (W := W0) [100, 101] 0) (by decide +kernel)
theorem proxyNew_wrong1 : ¬Law { fns with proxyNew := fun _ o => .ok (.proxy o) } := fun q => differs (proxyNew_det q (W := W0) 3) (by decide +kernel)
theorem proxyNew_wrong2 : ¬Law { fns with proxyNew := fun W o => new_ W [o] 1 } := fun q => differs (proxyNew_det q (W := W0) 100) (by decide +kernel)
theorem proxyNew_wrong3 : ¬Law { fns with proxyNew := fun W o => new_ W [o, o] 0 } := fun q => differs (proxyNew_det q (W := W0) 100) (by decide +kernel)
theorem proxyNew_wrong4 : ¬Law { fns with proxyNew := fun W o => (proxyNew_ W o).map fun _ => .obj o } := fun q => differs (proxyNew_det q (W := W0) 100) (by decide +kernel)

/-! ### framelocalsproxy_richcompare(): two proxies of one frame differ; == and != exchanged; False instead of NotImplemented, twice; a dict is not compared; another comparison -/
theorem richcompare_wrong1 : ¬Law { fns with richcompare := fun W f o op s => match W.proxy o with | some _ => (.ok (.bool (op = 3)), s) | none => richcompare_ W f o op s } := fun q => differ (richcompare_det q P0 100 201 2 s0) (by decide +kernel)
theorem richcompare_wrong2 : ¬Law { fns with richcompare := fun W f o op s => richcompare_ W f o (if op = 2 then 3 else if op = 3 then 2 else op) s } := fun q => differ (richcompare_det q P0 100 201 2 s0) (by decide +kernel)
theorem richcompare_wrong3 : ¬Law { fns with richcompare := fun W f o op s => match richcompare_ W f o op s with | (.ok .notImplemented, s) => (.ok (.bool false), s) | y => y } := fun q => differ (richcompare_det q P0 100 3 2 s0) (by decide +kernel)
theorem richcompare_wrong4 : ¬Law { fns with richcompare := fun W f o op s => if op ≠ 2 ∧ op ≠ 3 ∧ W.proxy o ≠ none then (.ok (.bool false), s) else richcompare_ W f o op s } := fun q => differ (richcompare_det q P0 100 201 0 s0) (by decide +kernel)
theorem richcompare_wrong5 : ¬Law { fns with richcompare := fun W f o op s => richcompare_ { W with isDict := fun _ => false } f o op s } := fun q => differ (richcompare_det q P0 100 400 2 s0) (by decide +kernel)
theorem richcompare_wrong6 : ¬Law { fns with richcompare := fun W f o op s => richcompare_ W f o (if op = 3 then 2 else op) s } := fun q => differ (richcompare_det q P0 100 400 3 s0) (by decide +kernel)

/-! ### framelocalsproxy_repr(): no guard; another text for it; the proxy stays marked, behind an exception and behind an answer -/
theorem repr_wrong1 : ¬Law { fns with repr := fun W p f s => match repr_ W p f { s with reprs := [] } with | (r, s') => (r, { s' with reprs := s.reprs }) } := fun q => differ (repr_det q P0 200 100 { s0 with reprs := [200] }) (by decide +kernel)
theorem repr_wrong2 : ¬Law { fns with repr := fun W p f s => if p ∈ s.reprs then (.ok (.str (cs "...")), s) else repr_ W p f s } := fun q => differ (repr_det q P0 200 100 { s0 with reprs := [200] }) (by decide +kernel)
theorem repr_wrong3 : ¬Law { fns with repr := fun W p f s => match repr_ W p f s with | (.error e, s) => (.error e, { s with reprs := p :: s.reprs }) | y => y } := fun q => differ (repr_det q P0 200 100 { s0 with frames := fun _ => ⟨[some 21, some 22, none, none], none, none⟩ }) (by decide +kernel)
theorem repr_wrong4 : ¬Law { fns with repr := fun W p f s => match repr_ W p f s with | (.ok t, s) => (.ok t, { s with reprs := p :: s.reprs }) | y => y } := fun q => differ (repr_det q P0 200 100 s0) (by decide +kernel)
theorem repr_wrong5 : ¬Law { fns with repr := fun W p f s => if s.reprs ≠ [] then (.ok (.str (cs "{...}")), s) else repr_ W p f s } := fun q => differ (repr_det q P0 200 100 { s0 with reprs := [201] }) (by decide +kernel)

/-! ### framelocalsproxy_or(): the left operand is looked at too; the operands exchanged; the answer is the left one; an exception gives NotImplemented; the type of the right one is not looked at -/
theorem or_wrong1 : ¬Law { fns with or := fun W a b s => if W.isDict a = false ∧ W.proxy a = none then (.ok .notImplemented, s) else or_ W a b s } := fun q => differ (or_det q P0 3 200 s0) (by decide +kernel)
theorem or_wrong2 : ¬Law { fns with or := fun W a b s => or_ W b a s } := fun q => differ (or_det q P0 200 400 s0) (by decide +kernel)
theorem or_wrong3 : ¬Law { fns with or := fun W a b s => match or_ W a b s with | (.ok (.dict _), s) => (.ok (.obj a), s) | y => y } := fun q => differ (or_det q P0 200 400 s0) (by decide +kernel)
theorem or_wrong4 : ¬Law { fns with or := fun W a b s => match or_ W a b s with | (.error _, s) => (.ok .notImplemented, s) | y => y } := fun q => differ (or_det q P0 200 401 s0) (by decide +kernel)
theorem or_wrong5 : ¬Law { fns with or := fun W a b s => or_ { W with isDict := fun _ => true } a b s } := fun q => differ (or_det q P0 200 3 s0) (by decide +kernel)

/-! ### framelocalsproxy_inplace_or(): the exception comes out; it is lost; the answer is a new dict; an object of another type is a TypeError -/
theorem inplaceOr_wrong1 : ¬Law { fns with inplaceOr := fun W p f o s => match inplaceOr_ W p f o s with | (.ok (.lost e), s) => (.error e, s) | y => y } := fun q => differ (inplaceOr_det q P0 200 100 401 s0) (by decide +kernel)
theorem inplaceOr_wrong2 : ¬Law { fns with inplaceOr := fun W p f o s => match inplaceOr_ W p f o s with | (.ok (.lost _), s) => (.ok .notImplemented, s) | y => y } := fun q => differ (inplaceOr_det q P0 200 100 401 s0) (by decide +kernel)
theorem inplaceOr_wrong3 : ¬Law { fns with inplaceOr := fun W p _ o s => or_ W p o s } := fun q => differ (inplaceOr_det q P0 200 100 400 s0) (by decide +kernel)
theorem inplaceOr_wrong4 : ¬Law { fns with inplaceOr := fun W p f o s => match inplaceOr_ W p f o s with | (.ok .notImplemented, s) => (.error (typeError "argument must be dict or another FrameLocalsProxy"), s) | y => y } := fun q => differ (inplaceOr_det q P0 200 100 3 s0) (by decide +kernel)
theorem inplaceOr_wrong5 : ¬Law { fns with inplaceOr := fun W p f o s => match inplaceOr_ W p f o s with | (.ok (.obj _), s) => (.ok (.proxy f), s) | y => y } := fun q => differ (inplaceOr_det q P0 200 100 400 s0) (by decide +kernel)

/-! ### framelocalsproxy_contains(), __contains__(): the extra names do not count; a name without a value does; an exception is False; the answer the other way round -/
theorem contains_wrong1 : ¬Law { fns with contains := fun W f k s => match getkeyindex_ W f k true s with | (.ok none, s) => (.ok false, s) | _ => contains_ W f k s } := fun q => differ (contains_det q (W := W0) 100 7 s0) (by decide +kernel)
theorem contains_wrong2 : ¬Law { fns with contains := fun W f k s => match getkeyindex_ W f k false s with | (.ok (some _), s) => (.ok true, s) | _ => contains_ W f k s } := fun q => differ (contains_det q (W := W0) 100 3 s0) (by decide +kernel)
theorem contains_wrong3 : ¬Law { fns with contains := fun W f k s => match contains_ W f k s with | (.error _, s) => (.ok false, s) | y => y } := fun q => differ (contains_det q (W := W0) 100 99 s0) (by decide +kernel)
theorem contains_wrong4 : ¬Law { fns with contains := fun W f k s => match contains_ W f k s with | (.ok b, s) => (.ok !b, s) | y => y } := fun q => differ (contains_det q (W := W0) 100 1 s0) (by decide +kernel)
theorem containsMethod_wrong1 : ¬Law { fns with containsMethod := fun W f k s => match getkeyindex_ W f k true s with | (.ok none, s) => (.ok (.bool false), s) | _ => containsMethod_ W f k s } := fun q => differ (containsMethod_det q (W := W0) 100 7 s0) (by decide +kernel)
theorem containsMethod_wrong2 : ¬Law { fns with containsMethod := fun W f k s => match getkeyindex_ W f k false s with | (.ok (some _), s) => (.ok (.bool true), s) | _ => containsMethod_ W f k s } := fun q => differ (containsMethod_det q (W := W0) 100 3 s0) (by decide +kernel)
theorem containsMethod_wrong3 : ¬Law { fns with containsMethod := fun W f k s => match containsMethod_ W f k s with | (.error _, s) => (.ok (.bool false), s) | y => y } := fun q => differ (containsMethod_det q (W := W0) 100 99 s0) (by decide +kernel)

/-! ### framelocalsproxy_update(): the exception of the merge comes out; an object of another type is taken as empty; the answer is the argument; nothing is refused -/
theorem update_wrong1 : ¬Law { fns with update := fun W f o s => match merge_ W f o s with | (.error (some e), s) => (.error e, s) | _ => update_ W f o s } := fun q => differ (update_det q P0 100 401 s0) (by decide +kernel)
theorem update_wrong2 : ¬Law { fns with update := fun W f o s => if W.isDict o = false ∧ W.proxy o = none then (.ok (.obj W.none), s) else update_ W f o s } := fun q => differ (update_det q P0 100 3 s0) (by decide +kernel)
theorem update_wrong3 : ¬Law { fns with update := fun W f o s => match update_ W f o s with | (.ok _, s) => (.ok (.obj o), s) | y => y } := fun q => differ (update_det q P0 100 400 s0) (by decide +kernel)
theorem update_wrong4 : ¬Law { fns with update := fun W f o s => match update_ W f o s with | (.error _, s) => (.ok (.obj W.none), s) | y => y } := fun q => differ (update_det q P0 100 402 s0) (by decide +kernel)

/-! ### get(): the default for each exception; no default is a KeyError; the default is put in; a third argument; the default always -/
theorem get_wrong1 : ¬Law { fns with get := fun W f l s => match get_ W f l s with | (.error (.out _), s) => (.ok (.obj (l.getD 1 W.none)), s) | y => y } := fun q => differ (get_det q P0 100 [99, 29] s0) (by decide +kernel)
theorem get_wrong2 : ¬Law { fns with get := fun W f l s => match l with | [k] => (match getitem_ W f k s with | (.error e, s) => (.error e, s) | (.ok v, s) => (.ok (.obj v), s)) | l => get_ W f l s } := fun q => differ (get_det q P0 100 [9] s0) (by decide +kernel)
theorem get_wrong3 : ¬Law { fns with get := fun W f l s => setdefault_ W f l s } := fun q => differ (get_det q P0 100 [9, 29] s0) (by decide +kernel)
theorem get_wrong4 : ¬Law { fns with get := fun W f l s => get_ W f (l.take 2) s } := fun q => differ (get_det q P0 100 [9, 29, 30] s0) (by decide +kernel)
theorem get_wrong5 : ¬Law { fns with get := fun W f l s => match get_ W f l s with | (.ok _, s) => (.ok (.obj (l.getD 1 W.none)), s) | y => y } := fun q => differ (get_det q P0 100 [1, 29] s0) (by decide +kernel)
/-- A KeyError that hash() raises gives the default too. -/
theorem get_wrong6 : ¬Law { fns with get := fun W f l s => match W.hash (l.getD 0 W.none) s with | (.error e, s) => (.error e, s) | _ => get_ W f l s } := fun q => differ (get_det q P0 100 [98, 29] s0) (by decide +kernel)

/-! ### setdefault(): the default is not put in; None is the answer; the short call puts nothing in; each exception is taken for a missing name; an old value is replaced -/
theorem setdefault_wrong1 : ¬Law { fns with setdefault := fun W f l s => if l.length = 1 ∨ l.length = 2 then get_ W f l s else setdefault_ W f l s } := fun q => differ (setdefault_det q P0 100 [9, 29] s0) (by decide +kernel)
theorem setdefault_wrong2 : ¬Law { fns with setdefault := fun W f l s => match setdefault_ W f l s with | (.ok _, s) => (.ok (.obj W.none), s) | y => y } := fun q => differ (setdefault_det q P0 100 [9, 29] s0) (by decide +kernel)
theorem setdefault_wrong3 : ¬Law { fns with setdefault := fun W f l s => if l.length = 1 then get_ W f l s else setdefault_ W f l s } := fun q => differ (setdefault_det q P0 100 [9] s0) (by decide +kernel)
theorem setdefault_wrong4 : ¬Law { fns with setdefault := fun W f l s => setdefault_ { W with isKeyError := fun _ => true } f l s } := fun q => differ (setdefault_det q P0 100 [99, 29] s0) (by decide +kernel)
theorem setdefault_wrong5 : ¬Law { fns with setdefault := fun W f l s => match l with | [k, v] => (match setitem_ W f k (some v) s with | (.error e, s) => (.error e, s) | (.ok (), s) => (.ok (.obj v), s)) | l => setdefault_ W f l s } := fun q => differ (setdefault_det q P0 100 [7, 29] s0) (by decide +kernel)

/-! ### pop(): a variable gives its value; the default is not looked at; None for a missing name; the name stays; the value is not told; one text for the number of arguments -/
theorem pop_wrong1 : ¬Law { fns with pop := fun W f l s => match pop_ W f l s with | (.error (.msg "ValueError" _), _) => get_ W f l s | y => y } := fun q => differ (pop_det q P0 100 [1] s0) (by decide +kernel)
theorem pop_wrong2 : ¬Law { fns with pop := fun W f l s => if l.length = 2 then pop_ W f (l.take 1) s else pop_ W f l s } := fun q => differ (pop_det q P0 100 [9, 29] s0) (by decide +kernel)
theorem pop_wrong3 : ¬Law { fns with pop := fun W f l s => match pop_ W f l s with | (.error (.key _), s) => (.ok (.obj W.none), s) | y => y } := fun q => differ (pop_det q P0 100 [9] s0) (by decide +kernel)
theorem pop_wrong4 : ¬Law { fns with pop := fun W f l s => match pop_ W f l s with | (.ok v, s') => (.ok v, s'.on f fun r => { r with extra := (s.frames f).extra }) | y => y } := fun q => differ (pop_det q P0 100 [7] s0) (by decide +kernel)
theorem pop_wrong5 : ¬Law { fns with pop := fun W f l s => match pop_ W f l s with | (.ok _, s) => (.ok (.obj W.none), s) | y => y } := fun q => differ (pop_det q P0 100 [7] s0) (by decide +kernel)
theorem pop_wrong6 : ¬Law { fns with pop := fun W f l s => if 2 < l.length then (.error (typeError "pop expected 1 or 2 arguments"), s) else pop_ W f l s } := fun q => differ (pop_det q P0 100 [7, 8, 9] s0) (by decide +kernel)

/-- hash() is called again though there is no extra name -/
theorem pop_wrong7 : ¬Law { fns with pop := fun W f l s => match pop_ W f l s with | (.error (.key k), s) => (.error (.key k), (W.hash k s).2) | y => y } := fun q => differ (pop_det q P0 101 [9] { s1 with frames := fun _ => ⟨[none, none, none], some [], none⟩ }) (by decide +kernel)

/-! ### copy(): a proxy; no extra names; only the extra names; an exception gives what was there so far -/
theorem copy_wrong1 : ¬Law { fns with copy := fun _ f s => (.ok (.proxy f), s) } := fun q => differ (copy_det q P0 100 s0) (by decide +kernel)
theorem copy_wrong2 : ¬Law { fns with copy := fun W f s => match fill_ W f (keysLoop_ W f s (W.names f).zipIdx []) [] s with | (.ok d, s) => (.ok (.dict d), s) | (.error e, s) => (.error e, s) } := fun q => differ (copy_det q P0 100 s0) (by decide +kernel)
theorem copy_wrong3 : ¬Law { fns with copy := fun _ f s => (.ok (.dict ((s.frames f).extra.getD [])), s) } := fun q => differ (copy_det q P0 100 s0) (by decide +kernel)
/-- With two variables of one name the dict has one item, with the value of the first one. -/
theorem copy_wrong4 : ¬Law { fns with copy := fun W f s => match copy_ W f s with | (.ok _, s) => (.ok (.dict (items_ W f s)), s) | y => y } := fun q => differ (copy_det q P0 101 { s1 with frames := fun _ => ⟨[some 1, none, some 2], none, none⟩ }) (by decide +kernel)

/-! ### The ordinary use, in the world of plain strs -/
def W2 : World Nat Unit := { none := 0, names := fun _ => [1, 2], kinds := fun _ => [0x20, 0x40], nameHash := fun n => (n % 10 : Nat), isCell := fun o => o == 50, immortal := fun _ => false, isFrame := fun o => o == 100, proxy := fun o => if o = 200 then some 100 else none, isDict := fun _ => false, typeName := fun _ => cs "int", isKeyError := fun _ => false
                             hash := fun k s => (.ok (k % 10 : Nat), s), eq := fun n k s => (.ok (decide (n % 10 = k % 10)), s), repr := fun _ s => (.ok (cs "r"), s), find := fun d k s => (.ok (d.findIdx? fun p => decide (p.1 % 10 = k % 10)), s)
                             keys := fun _ s => (.ok [], s), item := fun _ _ s => (.ok 0, s), update := fun d _ s => (.ok d, s), compare := fun _ _ _ s => (.ok 0, s), reprDict := fun _ s => (.ok (cs "{}"), s) }
theorem plain2 : Plain W2 (· % 10) fun n => (n : Int) := ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
/-- `p['a'] = 9` and then `p['a']` through the other proxy: 11 and 21 are two strs with the text of the name 1. -/
theorem ordinary (s : St Nat Unit) (h : s.frames 100 = ⟨[some 5, some 50], none, none⟩) : ∃ s', setitem_ W2 100 11 (some 9) s = (.ok (), s') ∧ var W2 100 0 s' = some 9 ∧ getitem_ W2 100 21 s' = (.ok 9, s') := by
  refine set_get plain2 100 (fun i j n m a b c => ?_) 11 21 1 0 9 s rfl rfl rfl (by unfold Hidden; decide) (fun a => absurd a (by decide)) (by rw [h]; decide) rfl
  have two : ∀ {i n : Nat}, Named W2 100 n i → (i = 0 ∧ n = 1) ∨ (i = 1 ∧ n = 2) := fun {i n} a => by
    rcases i with _ | _ | i
    · exact .inl ⟨rfl, by simpa [Named, W2] using a.symm⟩
    · exact .inr ⟨rfl, by simpa [Named, W2] using a.symm⟩
    · simp [Named, W2] at a
  rcases two a with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases two b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first | rfl | (exact absurd c (by decide))
end PyLean.CoreLibs.Flp.Wrong

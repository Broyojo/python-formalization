import PyLean.Pickle.CW.UMemo

/-! Wrong functions that the laws of the C unpickler's memo refuse. -/

namespace PyLean.Pickle.CW.UM
open PyLean

/-- Two places, one object at 1, one at 5 in the dict -/
def m0 : Memo := ⟨some [none, some 7], 2, 1, some [(5, 9), (0, 8)]⟩
def h0 : Memos := fun p => if p = 0 then m0 else ⟨some [some 3], 1, 1, none⟩
theorem ok0 : Ok m0 := rfl
/-! ### The array -/
/-- One place fewer -/
def wRz1 : Memo → Nat → Memo := fun u n => resize u (n - 1)
/-- The old objects are lost. -/
def wRz2 : Memo → Nat → Memo := fun u n => { resize u n with arr := some (blank n) }
/-- `memo_size` stays. -/
def wRz3 : Memo → Nat → Memo := fun u n => { resize u n with size := u.size }
theorem wRz1_no : ¬ResizeLaw wRz1 := fun h => absurd (h m0 4 ok0 (by decide)).2.1 (by decide)
theorem wRz2_no : ¬ResizeLaw wRz2 := fun h => absurd ((h m0 4 ok0 (by decide)).2.2.2.2 1) (by decide)
theorem wRz3_no : ¬ResizeLaw wRz3 := fun h => absurd (h m0 4 ok0 (by decide)).2.1 (by decide)
/-- The dict is not looked at. -/
def wGt1 : Memo → Nat → Except Exc Nat × Memo := fun u i => ((get { u with dict := none } i).1, u)
/-- What is found in the dict stays there. -/
def wGt2 : Memo → Nat → Except Exc Nat × Memo := fun u i => ((get u i).1, u)
/-- A missing index gives the object 0. -/
def wGt3 : Memo → Nat → Except Exc Nat × Memo := fun u i => match get u i with | (.error _, r) => (.ok 0, r) | r => r
/-- What moves to the array is counted. -/
def wGt4 : Memo → Nat → Except Exc Nat × Memo := fun u i => let r := get u i; (r.1, if r.2 = u then u else { r.2 with len := u.len + 1 })
theorem wGt1_no : ¬GetLaw wGt1 := fun h => absurd (((h m0 5 ok0).2.2 9 rfl rfl).1 (by decide)) (fun e => by cases congrArg Prod.fst e)
theorem wGt2_no : ¬GetLaw wGt2 := fun h => by
  obtain ⟨w, e, _, _, _, _, k⟩ := ((h m0 0 ok0).2.2 8 rfl rfl).2 (by decide)
  have : m0 = w := congrArg Prod.snd e
  subst this; exact absurd (k 0) (by decide)
theorem wGt3_no : ¬GetLaw wGt3 := fun h => absurd ((h m0 9 ok0).2.1 rfl rfl (by decide)) (fun e => by cases congrArg Prod.fst e)
theorem wGt4_no : ¬GetLaw wGt4 := fun h => by
  obtain ⟨w, e, _, _, l, _⟩ := ((h m0 0 ok0).2.2 8 rfl rfl).2 (by decide)
  have : (wGt4 m0 0).2 = w := congrArg Prod.snd e
  subst this; exact absurd l (by decide)
/-- Everything goes to the array. -/
def wPt1 : Put := fun u i v => put { u with len := max u.len i } i v
/-- Everything beyond the array goes to the dict. -/
def wPt2 : Put := fun u i v => if u.size ≤ i then .ok { u with dict := some (dSet (u.dict.getD []) i v) } else put u i v
/-- An object in a place that is not free is counted again. -/
def wPt3 : Put := fun u i v => (put u i v).map fun w => if i < u.size then { w with len := u.len + 1 } else w
/-- The size of the array is the index and one. -/
def wPt4 : Put := fun u i v => (put u i v).map fun w => if u.size < w.size then { w with size := i + 1, arr := w.arr.map (·.take (i + 1)) } else w
theorem wPt1_no : ¬PutLaw wPt1 := fun h => by
  obtain ⟨w, e, _, s, _⟩ := (h m0 3 1 ok0 (by decide)).1 (by decide) (by decide)
  have := Except.ok.inj e; subst this; exact absurd s (by decide)
theorem wPt2_no : ¬PutLaw wPt2 := fun h => by
  obtain ⟨w, e, _, s, _⟩ := (h m0 2 1 ok0 (by decide)).2 (by decide)
  have := Except.ok.inj e; subst this; exact absurd s (by decide)
theorem wPt3_no : ¬PutLaw wPt3 := fun h => by
  obtain ⟨w, e, _, _, _, s, _⟩ := (h m0 1 1 ok0 (by decide)).2 (by decide)
  have := Except.ok.inj e; subst this; exact absurd s (by decide)
theorem wPt4_no : ¬PutLaw wPt4 := fun h => by
  obtain ⟨w, e, _, s, _⟩ := (h m0 2 1 ok0 (by decide)).2 (by decide)
  have := Except.ok.inj e; subst this; exact absurd s (by decide)
/-- The old array stays. -/
def wCu1 : Memo → Option (List (Option Nat)) → Memo := fun u _ => u
/-- The dict goes too. -/
def wCu2 : Memo → Option (List (Option Nat)) → Memo := fun u r => { cleanup u r with dict := none }
/-- The count starts at 0. -/
def wCu3 : Memo → Option (List (Option Nat)) → Memo := fun u r => { cleanup u r with len := 0 }
theorem wCu1_no : ¬CleanupLaw wCu1 := fun h => absurd (h m0 none).1 (by decide)
theorem wCu2_no : ¬CleanupLaw wCu2 := fun h => absurd (h m0 none).2.2.2 (by decide)
theorem wCu3_no : ¬CleanupLaw wCu3 := fun h => absurd (h m0 none).2.2.1 (by decide)
/-! ### The proxy -/
/-- The dict stays. -/
def wCl1 : Memos → Proxy → Memos := fun h x => upd h x.unpickler { clear h x x.unpickler with dict := (h x.unpickler).dict }
/-- The count stays. -/
def wCl2 : Memos → Proxy → Memos := fun h x => upd h x.unpickler { clear h x x.unpickler with len := (h x.unpickler).len }
/-- All memos are cleared. -/
def wCl3 : Memos → Proxy → Memos := fun h _ => fun q => clear h ⟨q⟩ q
/-- The array has 32 places again. -/
def wCl4 : Memos → Proxy → Memos := fun h x => upd h x.unpickler ⟨some (blank 32), 32, 0, none⟩
theorem wCl1_no : ¬ClearLaw wCl1 := fun h => absurd ((h h0 ⟨0⟩).2.2.2.2 5).2 (by decide)
theorem wCl2_no : ¬ClearLaw wCl2 := fun h => absurd (h h0 ⟨0⟩).2.2.2.1 (by decide)
theorem wCl3_no : ¬ClearLaw wCl3 := fun h => absurd ((h h0 ⟨0⟩).1 1 (by decide)) (by decide)
theorem wCl4_no : ¬ClearLaw wCl4 := fun h => absurd (h h0 ⟨0⟩).2.2.1 (by decide)
/-- With what is in the dict, as one would expect -/
def wCy1 : Memo → List (Nat × Nat) := fun u => copy u ++ u.dict.getD []
/-- Indices from 1 -/
def wCy2 : Memo → List (Nat × Nat) := fun u => (copy u).map fun e => (e.1 + 1, e.2)
/-- It ends at the first free place. -/
def wCy3 : Memo → List (Nat × Nat) := fun u => copyFrom 0 ((u.arr.getD []).takeWhile Option.isSome)
theorem wCy1_no : ¬CopyLaw wCy1 := fun h => absurd (((h m0).2 5 9).1 (by decide)) (by decide)
theorem wCy2_no : ¬CopyLaw wCy2 := fun h => absurd (((h m0).2 1 7).2 (by decide)) (by decide)
theorem wCy3_no : ¬CopyLaw wCy3 := fun h => absurd (((h m0).2 1 7).2 (by decide)) (by decide)
def wRu1 : Memo → String × List (List (Nat × Nat)) := fun u => ("UnpicklerMemoProxy", [copy u])
def wRu2 : Memo → String × List (List (Nat × Nat)) := fun _ => ("dict", [])
def wRu3 : Memo → String × List (List (Nat × Nat)) := fun _ => ("dict", [[]])
theorem wRu1_no : ¬ReduceLaw wRu1 := fun h => absurd (h m0).1 (by decide)
theorem wRu2_no : ¬ReduceLaw wRu2 := fun h => by obtain ⟨_, d, e, _⟩ := h m0; cases e
theorem wRu3_no : ¬ReduceLaw wRu3 := fun h => by
  obtain ⟨_, d, e, _, k⟩ := h m0
  have := (List.cons.inj e).1; subst this; exact absurd ((k 1 7).2 (by decide)) (by decide)
def wMp1 : Nat → Proxy := fun _ => ⟨0⟩
def wMp2 : Nat → Proxy := fun p => ⟨p + 1⟩
def wMp3 : Nat → Proxy := fun p => ⟨p % 256⟩
theorem wMp1_no : ¬GetMemoLaw wMp1 := fun h => absurd (h 1) (by decide)
theorem wMp2_no : ¬GetMemoLaw wMp2 := fun h => absurd (h 1) (by decide)
theorem wMp3_no : ¬GetMemoLaw wMp3 := fun h => absurd (h 256) (by decide)
/-! ### The setter -/
abbrev SetF := Put → Memos → Nat → Arg → Except Exc Unit × Memos
/-- The items of a dict go to the new memo, as one would expect. -/
def wSt1 : SetF := fun P h p a => match a with
  | .dict l => let r := putAll P l ⟨some (blank l.length), l.length, 0, none⟩; (r.1, match r.1 with | .ok _ => upd h p r.2 | _ => h)
  | a => setMemo P h p a
/-- After an exception the memo is as it was. -/
def wSt2 : SetF := fun P h p a => match setMemo P h p a with | (.error e, _) => (.error e, h) | r => r
/-- From a proxy the dict and the count come too. -/
def wSt3 : SetF := fun P h p a => match a with | .proxy x => (.ok (), upd h p (h x.unpickler)) | a => setMemo P h p a
/-- The name is not cut. -/
def wSt4 : SetF := fun P h p a => match a with
  | .other n => (.error (.py (.typeError ("'memo' attribute must be an UnpicklerMemoProxy object or dict, not " ++ n))), h)
  | a => setMemo P h p a
/-- Negative keys are passed over. -/
def wSt5 : SetF := fun P h p a => match a with | .dict l => setMemo P h p (.dict (l.filter fun e => match e.1 with | some k => 0 ≤ k | none => true)) | a => setMemo P h p a
def dictUse {f : SetF} (h : SetMemoLaw f) (l r u) (k : Puts put l (h0 0) r u) := (h put h0 0).2.2.2 l r u k
theorem wSt1_no : ¬SetMemoLaw wSt1 := fun h => by
  obtain ⟨w, e, _, _, _, _, k⟩ := (dictUse h [(some (0 : Nat), 4)] _ _ (.step (by decide) rfl .nil)).2 rfl
  have e' : (wSt1 put h0 0 (.dict [(some (0 : Nat), 4)])).2 0 = w := by rw [e]; rfl
  subst e'; exact absurd (k 0) (by decide)
theorem wSt2_no : ¬SetMemoLaw wSt2 := fun h => by
  have e := (dictUse h [(some (0 : Nat), 4), (none, 1)] _ _ (.step (by decide) rfl .noInt)).1 _ rfl
  exact absurd (congrArg (fun z => (z.2 0).at 0) e) (by decide)
theorem wSt3_no : ¬SetMemoLaw wSt3 := fun h => by
  obtain ⟨w, e, _, _, _, k, _⟩ := (h put h0 0).2.2.1 ⟨1⟩ rfl
  have e' : (wSt3 put h0 0 (.proxy ⟨1⟩)).2 0 = w := by rw [e]; rfl
  subst e'; exact absurd k (by decide)
theorem wSt4_no : ¬SetMemoLaw wSt4 := fun h => by
  have e := (h put h0 0).2.1 (String.ofList (List.replicate 201 'A'))
  have e1 := congrArg (fun z => match z.1 with | .error (.py x) => x.message.length | _ => 0) e
  exact absurd e1 (by decide +kernel)
theorem wSt5_no : ¬SetMemoLaw wSt5 := fun h => by
  have e := (dictUse h [(some (-1), 4)] _ _ (.negative (by decide) (by decide))).1 _ rfl
  cases congrArg Prod.fst e
/-! ### `persistent_load` -/
def gG : Name → Option Nat → Nat → Except Exc Nat × Option Nat × Nat := fun _ a s => (.ok 50, a, s + 1)
def gS : Name → Option Nat → Option Nat → Nat → Except Exc Unit × Option Nat × Nat := fun _ v a s => (match v with | some _ => .ok () | none => .error (.user 1), a, s + 1)
/-- The assigned one is ignored. -/
def wLg1 : GetAttr := fun g n a s => g n a s
/-- It is the answer for every name. -/
def wLg2 : GetAttr := fun g n a s => match a with | some v => (.ok v, a, s) | none => g n a s
/-- Without one there is an exception. -/
def wLg3 : GetAttr := fun g n a s => if n = .str "persistent_load" ∧ a = none then (.error (.user 1), a, s) else getattr g n a s
theorem wLg1_no : ¬GetAttrLaw @wLg1 := fun h => absurd (congrArg (·.2.2) ((h Nat gG (some 1) 0).1 1)) (by decide)
theorem wLg2_no : ¬GetAttrLaw @wLg2 := fun h => absurd (congrArg (·.2.2) ((h Nat gG (some 1) 0).2 (.str "memo") (by decide))) (by decide)
theorem wLg3_no : ¬GetAttrLaw @wLg3 := fun h => absurd (congrArg (·.2.2) ((h Nat gG none 0).2 (.str "persistent_load") (fun _ => rfl))) (by decide)
/-- Every name goes the generic way. -/
def wLs1 : SetAttr := fun g n v a s => g n v a s
/-- The deletion goes the generic way. -/
def wLs2 : SetAttr := fun g n v a s => if v = none then g n v a s else setattr g n v a s
/-- A deletion is dropped. -/
def wLs3 : SetAttr := fun g n v a s => if n = .str "persistent_load" ∧ v = none then (.ok (), a, s) else setattr g n v a s
theorem wLs1_no : ¬SetAttrLaw @wLs1 := fun h => absurd (congrArg (·.2.2) (h Nat gS (some 1) none 0).1) (by decide)
theorem wLs2_no : ¬SetAttrLaw @wLs2 := fun h => absurd (congrArg (·.2.2) (h Nat gS none none 0).1) (by decide)
theorem wLs3_no : ¬SetAttrLaw @wLs3 := fun h => absurd (congrArg (·.2.1) (h Nat gS none (some 1) 0).1) (by decide)
end PyLean.Pickle.CW.UM

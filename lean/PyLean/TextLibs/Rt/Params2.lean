import PyLean.TextLibs.Rt.Params

/-! `decode_params`, the second loop: the sections of each name are sorted, read and joined. -/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace PyLean.TextLibs.Rt.Par

open PyLean PyLean.JsonMod PyLean.JsonMod.Any PyLean.TextLibs.Gp PyLean.TextLibs.Ck PyLean.TextLibs.Em
open PyLean.JsonMod.DecObj (JM Exn Out raise lift bind_run pure_run)

theorem b_run {α β : Type} {m : JM St V α} {s s' : St} {a : α} (f : α → JM St V β) (h : m s = (.ok a, s')) : (m >>= f) s = f a s' := by rw [bind_run, h]
/-- The lists that were there are as before. -/
def Keeps (s s' : St) : Prop := s.its.length ≤ s'.its.length ∧ ∀ i < s.its.length, s'.its.getD i [] = s.its.getD i []
theorem Keeps.trans {a b c : St} (h : Keeps a b) (h' : Keeps b c) : Keeps a c := ⟨Nat.le_trans h.1 h'.1, fun i hi => (h'.2 i (Nat.lt_of_lt_of_le hi h.1)).trans (h.2 i hi)⟩
theorem Keeps.refl (a : St) : Keeps a a := ⟨Nat.le_refl _, fun _ _ => rfl⟩
/-- A new iterator that is used up -/
theorem keeps_new (s : St) (v r : List V) : Keeps s { s with its := (s.its ++ [v]).set s.its.length r } :=
  ⟨by simp, fun i hi => by rw [getD_set_ne (by omega), getD_app hi]⟩
def numT (a : Num) : V := .tup (.chain [.int a.1, .str a.2.1, .bool a.2.2])

theorem iter_cell (F n j : Nat) (s : St) : (Wd F n).op .iter [.it j] s = (.ok (.it s.its.length), { s with its := s.its ++ [s.its.getD j []] }) := rfl

theorem zero_run (F n k : Nat) : ∀ (l : List Sec) (m : Nat) (s : St), k < s.its.length → s.its.getD k [] = l.map secV → l.length < m → ∃ r,
    whileX (fun (_ : Unit) => do
      match ← (Wd F n).next (.it k) with
      | none => return .inr false
      | some x =>
        let y ← inGen (Wd F n) ((Wd F n).op .item [x, (Wd F n).int 0])
        let r ← inGen (Wd F n) ((Wd F n).op .eq [y, (Wd F n).int 0])
        if ← (Wd F n).truth r then return .inr true else return .inl () : Unit → JM St V (Unit ⊕ Bool)) m () s = (.ok (decide (∃ x ∈ l, x.num = some 0)), { s with its := s.its.set k r })
  | [], m, s, hk, hs, hm => by
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by simp at hm; omega⟩
    refine ⟨[], ?_⟩
    rw [whileX, bind_run, bind_run, show (Wd F n).next = tapeNext from rfl, next_nil hs, show s.its.set k [] = s.its from set_self hk hs]
    simp; rfl
  | x :: l, m, s, hk, hs, hm => by
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by simp at hm; omega⟩
    let s1 : St := { s with its := s.its.set k (l.map secV) }
    obtain ⟨r, ih⟩ := zero_run F n k l m s1 (by simpa [s1] using hk) (its_set hk) (by simp at hm; omega)
    have p : (do
        let y ← inGen (Wd F n) ((Wd F n).op .item [secV x, (Wd F n).int 0])
        let r ← inGen (Wd F n) ((Wd F n).op .eq [y, (Wd F n).int 0])
        if ← (Wd F n).truth r then return .inr true else return .inl () : JM St V (Unit ⊕ Bool)) s1 = (.ok (if x.num = some 0 then .inr true else .inl ()), s1) := by
      obtain ⟨num, v, e⟩ := x
      cases num with
      | none => rfl
      | some k => cases k with
        | zero => rfl
        | succ k => simp; rfl
    rw [whileX, bind_run, bind_run, show (Wd F n).next = tapeNext from rfl, next_cons (hs.trans (List.map_cons ..))]
    dsimp only
    rw [p]
    by_cases c : x.num = some 0
    · refine ⟨l.map secV, ?_⟩
      simp only [c, if_true, List.mem_cons, exists_eq_or_imp, true_or, decide_true]; rfl
    · refine ⟨r, ?_⟩
      simp only [c, if_false, List.mem_cons, exists_eq_or_imp, false_or]
      refine ih.trans ?_
      simp [s1, List.set_set]
theorem hasZero_ok (F n j : Nat) (l : List Sec) (s : St) (hs : s.its.getD j [] = l.map secV) (hm : l.length < F) :
    ∃ s', hasZero (Wd F n) F (.it j) s = (.ok (decide (∃ x ∈ l, x.num = some 0)), s') ∧ Keeps s s' := by
  obtain ⟨r, e⟩ := zero_run F n s.its.length l F { s with its := s.its ++ [l.map secV] } (by simp) getD_new hm
  refine ⟨_, ?_, keeps_new s (l.map secV) r⟩
  unfold hasZero
  rw [bind_run, iter_cell, hs]
  dsimp only
  refine Eq.trans ?_ (e.trans ?_)
  · congr 1
    funext u s
    rw [bind_run, bind_run]
    cases (Wd F n).next _ s with
    | mk a s => cases a with
      | error e => rfl
      | ok o => cases o with
        | none => rfl
        | some x =>
          first | rfl | (dsimp only; rfl)
  · rfl

def grow (acc : List Num) (x : Sec) : List Num := match x.num with | some k => acc ++ [(k, x.value, x.enc)] | none => acc
theorem grow_all : ∀ (l : List Sec) (acc : List Num), l.foldl grow acc = acc ++ l.filterMap fun s => s.num.map fun k => (k, s.value, s.enc)
  | [], acc => by simp
  | x :: l, acc => by
    obtain ⟨num, v, e⟩ := x
    rw [List.foldl_cons, grow_all l]
    cases num <;> simp [grow]
theorem grow_map {α β : Type} (h : α → β) : ∀ (l : List α) (acc : List β), l.foldl (fun a x => a ++ [h x]) acc = acc ++ l.map h
  | [], acc => by simp
  | x :: l, acc => by rw [List.foldl_cons, grow_map h l]; simp
theorem numbered_ok (F n j : Nat) (l : List Sec) (s : St) (hs : s.its.getD j [] = l.map secV) (hm : l.length < F) :
    ∃ s', numbered (Wd F n) F (decide (∃ x ∈ l, x.num = some 0)) (.it j) s = (.ok ((counted l).map numT), s') ∧ Keeps s s' := by
  refine ⟨_, ?_, keeps_new s (l.map secV) []⟩
  unfold numbered counted
  rw [bind_run, iter_cell, hs]
  dsimp only
  by_cases z : ∃ x ∈ l, x.num = some 0
  · simp only [z, decide_true, if_true]
    have := for_typed (Wd F n) rfl (fun l x => do if (Wd F n).isNone (← (Wd F n).op .item [x, (Wd F n).int 0]) then return l else return l ++ [x]) (fun a : List Num => a.map numT) grow secV s.its.length
      (fun d x s => by obtain ⟨num, v, e⟩ := x; cases num with
        | none => rfl
        | some k => simp only [grow, List.map_append]; rfl) l [] F { s with its := s.its ++ [l.map secV] } (by simp) getD_new hm
    rw [grow_all, List.nil_append] at this
    exact this
  · simp only [z, decide_false, if_false, Bool.false_eq_true]
    have := for_typed (Wd F n) rfl (fun l x => do
        let a ← (Wd F n).op .item [x, (Wd F n).int 0]
        let a := if ← (Wd F n).truth a then a else (Wd F n).int 0
        let b ← (Wd F n).op .item [x, (Wd F n).int 1]
        let c ← (Wd F n).op .item [x, (Wd F n).int 2]
        return l ++ [(Wd F n).tuple [a, b, c]]) (fun a : List Num => a.map numT) (fun a x => a ++ [(x.num.getD 0, x.value, x.enc)]) secV s.its.length
      (fun d x s => by obtain ⟨num, v, e⟩ := x; cases num with
        | none => simp only [List.map_append]; rfl
        | some k => cases k with
          | zero => simp only [List.map_append]; rfl
          | succ k => simp only [List.map_append]; rfl) l [] F { s with its := s.its ++ [l.map secV] } (by simp) getD_new hm
    rw [grow_map (fun x : Sec => (x.num.getD 0, x.value, x.enc)), List.nil_append] at this
    exact this

/-! ### The sort -/

def ins (x : Num) : List Num → List Num
  | [] => [x]
  | a :: l => if x.1 < a.1 then x :: a :: l else a :: ins x l
theorem put_num (x : Num) : ∀ l : List Num, putNum (numT x) (l.map numT) = some ((ins x l).map numT)
  | [] => rfl
  | a :: l => by
    show (match some (decide ((x.1 : Int) < (a.1 : Int))) with
      | some true => some (numT x :: numT a :: l.map numT) | some false => (putNum (numT x) (l.map numT)).map (numT a :: ·) | none => none) = _
    rw [put_num x l, ins]
    by_cases h : x.1 < a.1
    · have : (x.1 : Int) < (a.1 : Int) := by omega
      simp [h, this]
    · have : ¬(x.1 : Int) < (a.1 : Int) := by omega
      simp [h, this]
theorem sort_num : ∀ l r : List Num, sortNum (r.map numT) (l.map numT) = some ((l.foldl (fun r x => ins x r) r).map numT)
  | [], r => rfl
  | a :: l, r => by
    show (match putNum (numT a) (r.map numT) with | some r => sortNum r (l.map numT) | none => none) = _
    rw [put_num]; exact sort_num l _
theorem ins_mem (x : Num) : ∀ (l : List Num) (y : Num), y ∈ ins x l → y = x ∨ y ∈ l
  | [], y, h => .inl (by simpa [ins] using h)
  | a :: l, y, h => by
    rw [ins] at h; split at h
    · simpa using h
    · rcases List.mem_cons.1 h with rfl | h
      · simp
      · rcases ins_mem x l y h with h | h
        · exact .inl h
        · exact .inr (List.mem_cons_of_mem _ h)
theorem ins_ok (x : Num) : ∀ l : List Num, l.Pairwise (fun a b => a.1 ≤ b.1) → (ins x l).Pairwise (fun a b => a.1 ≤ b.1) ∧ ∀ k, (ins x l).filter (·.1 = k) = (l ++ [x]).filter (·.1 = k)
  | [], _ => ⟨by simp [ins], fun _ => rfl⟩
  | a :: l, h => by
    rw [List.pairwise_cons] at h
    obtain ⟨p, f⟩ := ins_ok x l h.2
    rw [ins]; split
    · rename_i lt
      refine ⟨List.pairwise_cons.2 ⟨fun y hy => ?_, List.pairwise_cons.2 h⟩, fun k => ?_⟩
      · rcases List.mem_cons.1 hy with rfl | hy
        · omega
        · have := h.1 y hy; omega
      · rw [show x :: a :: l = [x] ++ (a :: l) from rfl, List.filter_append, List.filter_append]
        by_cases c : x.1 = k
        · have : (a :: l).filter (·.1 = k) = [] := by
            rw [List.filter_eq_nil_iff]; intro y hy
            have : x.1 < y.1 := by
              rcases List.mem_cons.1 hy with rfl | hy
              · exact lt
              · have := h.1 y hy; omega
            simp; omega
          rw [this]; simp
        · have : [x].filter (·.1 = k) = [] := by simp [c]
          rw [this]; simp
    · rename_i ge
      refine ⟨List.pairwise_cons.2 ⟨fun y hy => ?_, p⟩, fun k => ?_⟩
      · rcases ins_mem x l y hy with rfl | hy
        · omega
        · exact h.1 y hy
      · rw [List.cons_append, List.filter_cons, List.filter_cons, f]
theorem sort_ok : ∀ l r : List Num, r.Pairwise (fun a b => a.1 ≤ b.1) → InOrder (r ++ l) (l.foldl (fun r x => ins x r) r)
  | [], r, h => ⟨h, fun _ => by simp⟩
  | x :: l, r, h => by
    obtain ⟨p, f⟩ := ins_ok x r h
    obtain ⟨p2, f2⟩ := sort_ok l _ p
    refine ⟨p2, fun k => (f2 k).trans ?_⟩
    rw [List.filter_append, f, ← List.filter_append]; simp

/-! ### The value of a name -/

def piece (x : Num) : PStr := if x.2.2 = true then hexPair x.2.1 else x.2.1
theorem seg_all : ∀ (l : List Num) (us : List PStr) (e : Bool), l.foldl (fun (d : List PStr × Bool) x => (d.1 ++ [piece x], d.2 || x.2.2)) (us, e) = (us ++ l.map piece, e || l.any (·.2.2))
  | [], us, e => by simp
  | x :: l, us, e => by rw [List.foldl_cons, seg_all l]; simp [Bool.or_assoc]
theorem split_ok (F n : Nat) (t : PStr) (s : St) : ∃ c l r, (g (Wd F n) "decode_rfc2231" [.str t] >>= fun q => (Wd F n).unpack 3 q >>= fun p => (Wd F n).text (p 2) >>= fun t => (pure (V.tup (.chain [p 0, p 1, .str (cs "\"" ++ t ++ cs "\"")])) : JM St V V)) s =
    (.ok (.tup (.chain [c, l, r])), s) ∧ Split t (.tup (.chain [c, l, r])) := by
  have q : cs "\"" = [34] := by decide
  have h : ∀ s1, dec2231P (utQ F (n + 2)) (.str t) s1 = if (splitN 39 2 t).length ≤ 2 then (.ok (.tup (.chain [.none, .none, .str t])), s1) else (.ok (strV (splitN 39 2 t)), s1) := fun s1 => by
    have h : dec2231P (utQ F (n + 2)) (.str t) s1 = (do
        if decide (((V.chain ((splitN 39 2 t).map .str)).items.length : Int) ≤ 2) = true then pure (V.tup (.chain [.none, .none, .str t]))
        else pure (strV (splitN 39 2 t)) : JM St V V) s1 := rfl
    rw [h, items_chain, List.length_map]
    by_cases h2 : (splitN 39 2 t).length ≤ 2
    · rw [if_pos (by simp; omega), if_pos h2]; rfl
    · rw [if_neg (by simp; omega), if_neg h2]; rfl
  have k : g (Wd F n) "decode_rfc2231" [.str t] s = ((dec2231P (utQ F (n + 2)) (.str t) { tape := [] }).1, s) := rfl
  rcases Mail.splitN_two t with ⟨h1, e⟩ | ⟨a, b, c, h1, h2, ht, e⟩
  · refine ⟨.none, .none, .str (34 :: (t ++ [34])), ?_, .inl ⟨h1, rfl⟩⟩
    rw [bind_run, k, h, if_pos e]
    dsimp only
    rw [bind_run, show (Wd F n).unpack 3 (.tup (.chain [.none, .none, .str t])) s = (.ok (fun i : Fin 3 => ([V.none, V.none, V.str t] : List V).getD i .none), s) from rfl]
    show ((Wd F n).text (.str t) >>= _) s = _
    rw [bind_run, text_val, q]; dsimp only
    rw [show [34] ++ t ++ [34] = 34 :: (t ++ [34]) by simp]; rfl
  · refine ⟨.str a, .str b, .str (34 :: (c ++ [34])), ?_, .inr ⟨a, b, c, h1, h2, ht, rfl⟩⟩
    rw [bind_run, k, h, e, if_neg (by simp)]
    dsimp only
    rw [bind_run, show (Wd F n).unpack 3 (strV [a, b, c]) s = (.ok (fun i : Fin 3 => ([V.str a, V.str b, V.str c] : List V).getD i .none), s) from rfl]
    show ((Wd F n).text (.str c) >>= _) s = _
    rw [bind_run, text_val, q]; dsimp only
    rw [show [34] ++ c ++ [34] = 34 :: (c ++ [34]) by simp]; rfl

set_option maxHeartbeats 2000000 in
theorem con_ok (F n j : Nat) (b : PStr) (l : List Sec) (new : List V) (s : St) (hs : s.its.getD j [] = l.map secV) (hj : j < s.its.length) (hm : l.length < F) :
    ∃ v s', conPass (Wd F n) F new (pairV b (.it j)) s = (.ok (new ++ [pairV b v]), s') ∧ Keeps s s' ∧ Joined l v := by
  obtain ⟨s1, e1, k1⟩ := hasZero_ok F n j l s hs hm
  obtain ⟨s2, e2, k2⟩ := numbered_ok F n j l s1 (by rw [k1.2 j hj, hs]) hm
  let r := (counted l).foldl (fun r x => ins x r) []
  have ord : InOrder (counted l) r := sort_ok (counted l) [] List.Pairwise.nil
  have rl : r.length < F := by
    have : ∀ (l r : List Num), (l.foldl (fun r x => ins x r) r).length = r.length + l.length := by
      have one : ∀ x (r : List Num), (ins x r).length = r.length + 1 := by
        intro x r; induction r with
        | nil => rfl
        | cons a r ih => rw [ins]; split <;> simp [ih]
      intro l; induction l with
      | nil => intro r; rfl
      | cons a l ih => intro r; rw [List.foldl_cons, ih, one]; simp; omega
    rw [show r.length = _ from this _ _]
    have : (counted l).length ≤ l.length := by unfold counted; split; exact List.length_filterMap_le _ _; simp
    simp; omega
  let s3 : St := { s2 with its := (s2.its ++ [r.map numT]).set s2.its.length [] }
  have k3 : Keeps s s3 := (k1.trans k2).trans (keeps_new s2 _ [])
  have seg := for_typed (Wd F n) rfl (segPass (Wd F n)) (fun d : List PStr × Bool => (strs d.1, d.2)) (fun d x => (d.1 ++ [piece x], d.2 || x.2.2)) numT s2.its.length
    (fun d x s => by
      obtain ⟨k, v, e⟩ := x
      obtain ⟨us, ex⟩ := d
      cases e with
      | true =>
        have : ((strs us ++ [V.str (hexPair v)], true) : List V × Bool) = (strs (us ++ [piece (k, v, true)]), ex || true) := by simp [piece, strs]
        exact Eq.trans rfl (congrArg (fun x => ((.ok x, s) : Out St V (List V × Bool))) this)
      | false =>
        have : ((strs us ++ [V.str v], ex) : List V × Bool) = (strs (us ++ [piece (k, v, false)]), ex || false) := by simp [piece, strs]
        exact Eq.trans rfl (congrArg (fun x => ((.ok x, s) : Out St V (List V × Bool))) this)) r ([], false) F { s2 with its := s2.its ++ [r.map numT] } (by simp) getD_new rl
  rw [seg_all] at seg
  simp only [List.nil_append, Bool.false_or] at seg
  have pieces : (r.map piece).length = r.length ∧ ∀ p ∈ r.zip (r.map piece), if p.1.2.2 = true then Pct p.1.2.1 p.2 else p.2 = p.1.2.1 := by
    refine ⟨by simp, fun p hp => ?_⟩
    rw [List.zip_map_right] at hp
    obtain ⟨⟨a, a'⟩, ha, rfl⟩ := List.mem_map.1 hp
    have : a = a' := by
      have : ∀ l : List Num, ∀ q ∈ l.zip l, q.1 = q.2 := by
        intro l; induction l with
        | nil => intro q h; cases h
        | cons x l ih => intro q h; rcases List.mem_cons.1 h with rfl | h; rfl; exact ih q h
      exact this r _ ha
    subst this
    show if a.2.2 = true then Pct a.2.1 (piece a) else piece a = a.2.1
    unfold piece; split
    · exact pct_hex _ _ (Nat.le_refl _)
    · rfl
  have jq : (Wd F n).op (.meth "join") [(Wd F n).str [], (Wd F n).list (strs (r.map piece))] s3 = (.ok (.str (r.map piece).flatten), s3) := by
    have join_flat : ∀ l : List PStr, joinT [] l = l.flatten := by
      intro l; induction l with
      | nil => rfl
      | cons a l ih => cases l with
        | nil => simp [joinT]
        | cons b l => rw [joinT, ih]; simp; simp
    have bad : ∀ (l : List PStr) (k : Nat), badItem k (strs l) = none := by
      intro l; induction l with
      | nil => intro k; rfl
      | cons a l ih => intro k; exact ih (k + 1)
    show emOp (.meth "join") [.str [], .list (.chain (strs (r.map piece)))] s3 = _
    unfold emOp
    simp only [items_chain, bad]
    have : (strs (r.map piece)).map (fun v => match v with | .str u => u | _ => []) = r.map piece := by simp [strs, List.map_map, Function.comp_def]
    rw [← join_flat]
    exact congrArg (fun x => ((.ok (.str (joinT [] x)), s3) : Out St V V)) this
  have srt : (Wd F n).prim "sort(key=x[0])" [(Wd F n).list ((counted l).map numT)] s2 = (.ok (.list (.chain (r.map numT))), s2) := by
    show (match sortNum [] (V.chain ((counted l).map numT)).items with | some r => pure (.list (.chain r)) | none => outside : JM St V V) s2 = _
    rw [items_chain, show ([] : List V) = ([] : List Num).map numT from rfl, sort_num]; rfl
  have out : ∃ v, conPass (Wd F n) F new (pairV b (.it j)) s = (.ok (new ++ [pairV b v]), s3) ∧ (if ∃ p ∈ r, p.2.2 = true then Split (escT2 (r.map piece).flatten) v else v = .str (quoted (r.map piece).flatten)) := by
    unfold conPass
    rw [bind_run, show (Wd F n).unpack2 (pairV b (.it j)) s = (.ok (.str b, .it j), s) from rfl]
    dsimp only
    rw [bind_run, e1]
    dsimp only
    rw [bind_run, e2]
    dsimp only
    rw [bind_run, srt]
    dsimp only
    rw [bind_run, iter_list F (n + 2)]
    dsimp only
    rw [bind_run, show forX (Wd F n) (.it s2.its.length) (segPass (Wd F n)) F ([], false) _ = _ from seg]
    dsimp only
    rw [bind_run, show (Wd F n).op (.meth "join") [(Wd F n).str [], (Wd F n).list (strs (r.map piece))] _ = _ from jq]
    dsimp only
    rw [bind_run, quote_val]
    dsimp only
    by_cases c : ∃ p ∈ r, p.2.2 = true
    · have ca : r.any (·.2.2) = true := by simpa using c
      obtain ⟨x, y, z, e, sp⟩ := split_ok F n (escT2 (r.map piece).flatten) s3
      refine ⟨_, ?_, by rw [if_pos c]; exact sp⟩
      rw [ca, if_pos rfl]
      rw [bind_run] at e ⊢
      revert e
      cases g (Wd F n) "decode_rfc2231" [.str (escT2 (r.map piece).flatten)] s3 with
      | mk a s' => cases a with
        | error e => intro e; cases e
        | ok q =>
          dsimp only
          rw [bind_run, bind_run]
          cases (Wd F n).unpack 3 q s' with
          | mk a s' => cases a with
            | error e => intro e; cases e
            | ok p =>
              dsimp only
              rw [bind_run, bind_run]
              cases (Wd F n).text (p 2) s' with
              | mk a s' => cases a with
                | error e => intro e; cases e
                | ok t =>
                  intro e
                  simp only [pure_run, Prod.mk.injEq, Except.ok.injEq] at e
                  obtain ⟨e, rfl⟩ := e
                  rw [← e]; rfl
    · have ca : r.any (·.2.2) = false := by rw [Bool.eq_false_iff]; simpa using c
      refine ⟨.str (quoted (r.map piece).flatten), ?_, by rw [if_neg c]⟩
      rw [ca, if_neg (by simp), bind_run, text_val]
      dsimp only
      rw [quoted_eq]; rfl
  obtain ⟨v, e, sp⟩ := out
  exact ⟨v, s3, e, k3, r, r.map piece, ord, pieces.1, pieces.2, sp⟩

/-! ### Both loops -/

theorem parts_len (b : PStr) (l : List Par) : (partsOf b l).length ≤ l.length := List.length_filterMap_le _ _
theorem firsts_len : ∀ l : List PStr, (firsts l).length ≤ l.length
  | [] => Nat.le_refl _
  | b :: l => by have := firsts_len l; have := List.length_filter_le (· ≠ b) (firsts l); simp [firsts] at *; omega
theorem zip_same : ∀ (G : List Grp) (vs : List V), G.length = vs.length → (G.map (·.1)).zipWith pairV vs = (G.zip vs).map fun p => pairV p.1.1 p.2
  | [], _, _ => by simp
  | g :: G, [], h => by cases h
  | g :: G, v :: vs, h => by simpa using zip_same G vs (by simpa using h)
theorem paramsReal_proven : ParamsReal := by
  refine ⟨fun F n s first l hF hd => ?_, unquoted_proven, cont_is⟩
  let W := Wd F n
  let d := s.its.length
  let k := s.its.length + 1
  let s1 : St := { s with its := s.its ++ [[]] ++ [l.map parV] }
  have gd : s1.its.getD d [] = [] := by simp [s1, d, List.getD_eq_getElem?_getD]
  have gk : s1.its.getD k [] = l.map parV := by simp [s1, k, List.getD_eq_getElem?_getD]
  obtain ⟨new, s2, e2, done, todo, h0, h1, h2, G, D, H⟩ := for_state W rfl (parPass W (.it d)) k
    (fun r new s => ∃ done todo, l = done ++ todo ∧ r = todo.map parV ∧ new = parV first :: plains done ∧ ∃ G, Dict { s with its := s.its } d k G ∧ Holds G done ∧ s.its.getD k [] = r)
    (fun _ _ _ ⟨_, _, _, _, _, _, _, _, h⟩ => h)
    (fun a r v s ⟨done, todo, h0, h1, h2, G, D, H, hc⟩ => by
      cases todo with
      | nil => cases h1
      | cons p todo =>
      simp only [List.map_cons, List.cons.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      let s' : St := { s with its := s.its.set k (todo.map parV) }
      have D' : Dict s' d k G := ⟨by simpa [s'] using D.d1, by simpa [s'] using D.k1, D.dk, by rw [getD_set_ne (Ne.symm D.dk)]; exact D.own, fun g hg => by
        obtain ⟨a1, a2, a3, a4⟩ := D.cells g hg
        exact ⟨by rw [getD_set_ne (Ne.symm a4)]; exact a1, by simpa [s'] using a2, a3, a4⟩, D.apart, D.names⟩
      have ck : s'.its.getD k [] = todo.map parV := its_set' D.k1
      cases hp : secOf p with
      | none =>
        have hm : contMatch p.1 = none := by unfold secOf at hp; simpa using hp
        refine ⟨_, _, pass_plain F n d v p hm s', done ++ [p], todo, by rw [h0]; simp, rfl, ?_, G, D', holds_plain H hp, ck⟩
        rw [h2]; unfold plains; rw [List.filterMap_append]; simp [hm]
      | some bx =>
        obtain ⟨b, x⟩ := bx
        have hm : contMatch p.1 ≠ none := fun h => by unfold secOf at hp; rw [h] at hp; cases hp
        obtain ⟨D2, c2⟩ := dict_put D' b (secV x)
        refine ⟨_, _, pass_sec F n d v p b x hp (fun b ds h => hd p (by rw [h0]; simp) b ds h) s' D'.d1 (fun v hv => by
          rw [D'.own, key_find] at hv
          cases hf : G.find? (·.1 = b) with
          | none => rw [hf] at hv; cases hv
          | some g => rw [hf] at hv; cases hv; exact ⟨_, rfl⟩), done ++ [p], todo, by rw [h0]; simp, rfl, ?_, _, D2, holds_sec H hp _, by rw [c2]; exact ck⟩
        rw [h2]; unfold plains; rw [List.filterMap_append]; simp [hm])
    (l.map parV) [parV first] F s1 ⟨[], l, rfl, rfl, rfl, [], ⟨by simp [s1, d], by simp [s1, k], by simp only [d, k]; omega, gd, by simp, by simp, by simp⟩, ⟨rfl, by simp⟩, gk⟩ (by simp; omega)
  obtain ⟨H, hk⟩ := H
  have ht : todo = [] := by cases todo with | nil => rfl | cons _ _ => cases h1
  subst ht
  rw [List.append_nil] at h0
  subst h0
  have open_ : ∀ K : V → V → List V → JM St V V, (do
      let first' ← W.op .item [.list (.chain ((first :: l).map parV)), W.int 0]
      let d ← W.prim "{}" []
      let it ← W.op .iter [← W.op .slice [.list (.chain ((first :: l).map parV)), W.int 1, W.none]]
      let new ← forX W it (parPass W d) F [first']
      K first' d new : JM St V V) s = K (parV first) (.it d) new s2 := fun K => by
    rw [bind_run, show W.op .item [.list (.chain ((first :: l).map parV)), W.int 0] s = (.ok (parV first), s) from rfl]
    dsimp only
    rw [bind_run, show W.prim "{}" [] s = (.ok (.it d), { s with its := s.its ++ [[]] }) from rfl]
    dsimp only
    rw [bind_run]
    have sl : W.op .slice [.list (.chain ((first :: l).map parV)), W.int 1, W.none] { s with its := s.its ++ [[]] } = (.ok (.list (.chain (l.map parV))), { s with its := s.its ++ [[]] }) := by
      show ((.ok (.list (.chain (cut (V.chain ((first :: l).map parV)).items 1 ((V.chain ((first :: l).map parV)).items.length : Int)))), { s with its := s.its ++ [[]] }) : Out St V V) = _
      rw [items_chain]
      have : cut ((first :: l).map parV) 1 (((first :: l).map parV).length : Int) = l.map parV := by
        unfold cut
        rw [show (1 : Int) = ((1 : Nat) : Int) from rfl, boundN ((first :: l).map parV).length 1 (by simp), boundN _ _ (Nat.le_refl _)]; simp [List.take_of_length_le]
      rw [this]
    rw [sl]
    dsimp only
    rw [bind_run, iter_list F (n + 2)]
    dsimp only
    have kk : (s.its ++ [[]]).length = k := by simp [k]
    exact b_run _ (by rw [kk]; exact e2)
  have tr : W.truth (.it d) s2 = (.ok (decide (flat G ≠ [])), s2) := by
    show ((.ok (decide (s2.its.getD d [] ≠ [])), s2) : Out St V Bool) = _
    rw [show s2.its.getD d [] = flat G from D.own]
  refine (open_ fun _ d new => do
    if ← W.truth d then
      let it ← W.op .iter [← W.op (.meth "items") [d]]
      let new ← forX W it (conPass W F) F new
      return W.list new
    else return W.list new) |> fun e => ?_
  have e : real F n (.list (.chain ((first :: l).map parV))) s = _ := e
  rw [bind_run, tr] at e
  dsimp only at e
  have gl : G.length = (bases l).length := by rw [← H.1]; simp
  by_cases z : G = []
  · subst z
    have b0 : bases l = [] := List.length_eq_zero_iff.1 gl.symm
    simp only [flat, List.flatMap_nil, ne_eq, not_true, decide_false, Bool.false_eq_true, if_false] at e
    exact ⟨[], s2, by rw [e, h2, b0]; simp; rfl, by rw [b0]; rfl, by rw [b0]; simp⟩
  · have nz : flat G ≠ [] := by cases G with | nil => exact absurd rfl z | cons g G => simp [flat]
    simp only [nz, ne_eq, not_false_eq_true, decide_true, if_true] at e
    let items := G.map fun g => pairV g.1 (V.it g.2.1)
    let s3 : St := { s2 with its := s2.its ++ [items] }
    let k2 := s2.its.length
    have it2 : ∀ K : V → JM St V V, (do let it ← W.op .iter [← W.op (.meth "items") [.it d]]; K it : JM St V V) s2 = K (.it k2) s3 := fun K => by
      rw [bind_run, show W.op (.meth "items") [.it d] s2 = (.ok (.list (.chain (pairsOf (s2.its.getD d [])))), s2) from rfl, show s2.its.getD d [] = flat G from D.own, pairs_flat]
      dsimp only
      rw [bind_run, iter_list F (n + 2)]
    rw [it2] at e
    obtain ⟨out, s4, e4, done, todo, g0, g1, g2, vs, hv, hn, hj, _⟩ := for_state W rfl (conPass W F) k2
      (fun r new' s => ∃ done todo, G = done ++ todo ∧ r = todo.map (fun g => pairV g.1 (V.it g.2.1)) ∧ s.its.getD k2 [] = r ∧ ∃ vs : List V, vs.length = done.length ∧ new' = new ++ (done.map (·.1)).zipWith pairV vs ∧
        (∀ p ∈ (done.map (·.1)).zip vs, Joined (partsOf p.1 l) p.2) ∧ k2 < s.its.length ∧ ∀ g ∈ G, s.its.getD g.2.1 [] = g.2.2)
      (fun _ _ _ ⟨_, _, _, _, h, _⟩ => h)
      (fun a r v s ⟨done, todo, g0, g1, g2, vs, hv, hn, hj, hk, hG⟩ => by
        cases todo with
        | nil => cases g1
        | cons q todo =>
        simp only [List.map_cons, List.cons.injEq] at g1
        obtain ⟨rfl, rfl⟩ := g1
        have hq : q ∈ G := by rw [g0]; simp
        have lt : ∀ g ∈ G, g.2.1 < k2 := fun g hg => (D.cells g hg).2.1
        let s' : St := { s with its := s.its.set k2 (todo.map fun g => pairV g.1 (V.it g.2.1)) }
        have hG' : ∀ g ∈ G, s'.its.getD g.2.1 [] = g.2.2 := fun g hg => by rw [getD_set_ne (by have := lt g hg; omega)]; exact hG g hg
        obtain ⟨v', s'', e, kp, J⟩ := con_ok F n q.2.1 q.1 (partsOf q.1 l) v s' (by rw [hG' q hq, H.2 q hq]) (by have := lt q hq; simp [s']; omega) (by have := parts_len q.1 l; omega)
        refine ⟨_, s'', e, done ++ [q], todo, by rw [g0]; simp, rfl, ?_, vs ++ [v'], by simp [hv], ?_, ?_, ?_, fun g hg => ?_⟩
        · rw [kp.2 k2 (by simpa [s'] using hk)]; exact its_set' hk
        · rw [hn, List.map_append, List.zipWith_append (by simp [hv])]; simp
        · intro p hp
          rw [List.map_append, List.zip_append (by simp [hv])] at hp
          rcases List.mem_append.1 hp with hp | hp
          · exact hj p hp
          · simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hp
            subst hp; exact J
        · have := kp.1; simp [s'] at this; omega
        · rw [kp.2 _ (by have := lt g hg; simp [s']; omega)]; exact hG' g hg)
      items new F s3 ⟨[], G, rfl, rfl, getD_new, [], rfl, by simp, by simp, by simp [s3, k2], fun g hg => by
        obtain ⟨a1, a2, _⟩ := D.cells g hg
        rw [getD_app a2]; exact a1⟩ (by
          have := firsts_len (l.filterMap fun p => (secOf p).map (·.1))
          have := List.length_filterMap_le (fun p => (secOf p).map (·.1)) l
          have : G.length ≤ l.length := by rw [gl]; unfold bases; omega
          simp [items]; omega)
    have ht : todo = [] := by cases todo with | nil => rfl | cons _ _ => cases g1
    subst ht
    rw [List.append_nil] at g0
    subst g0
    rw [bind_run, e4] at e
    rw [H.1] at hn hj
    exact ⟨vs, s4, by rw [e, hn, h2]; rfl, by rw [hv, gl], hj⟩
end PyLean.TextLibs.Rt.Par

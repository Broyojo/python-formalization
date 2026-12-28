import PyLean.TextLibs.Em.Addr2

/-!
The operators of `AddressList`, Lib/email/_parseaddr.py, on actual lists of addresses.

An address is a pair of texts. The state has the list objects (`lists k`), `dat k`, the list object that is `addresslist` of the AddressList `al k`, and the iterators: an iterator has the list object and the place in it, and looks at the list as it is at that moment. `AddressList(None)` is a new object with a new empty list, which is what the class does for a field that is None.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace PyLean.TextLibs.Rt.Ad

open PyLean PyLean.JsonMod PyLean.JsonMod.Any PyLean.TextLibs.Gp PyLean.TextLibs.Ck PyLean.TextLibs.Em
open PyLean.JsonMod.DecObj (JM Exn Out raise bind_run pure_run raise_run ite_run)

abbrev P := List Nat × List Nat
inductive O where
  | none | other | bool (b : Bool) | glob (s : String) | adr (p : P) | al (k : Nat) | lst (k : Nat) | it (k : Nat) | meth (name : String) (k : Nat)
  deriving Inhabited
structure St where
  lists : Nat → List P
  dat : Nat → Nat
  its : Nat → Nat × Nat := fun _ => (0, 0)
  top : Nat
abbrev Mk (α : Type) := JM St O α
def upd {α : Type} (f : Nat → α) (k : Nat) (v : α) : Nat → α := fun m => if m = k then v else f m
def lost {α : Type} : Mk α := raise (.py (.named "unmodelled" ""))
def newList (l : List P) : Mk Nat := fun s => (.ok s.top, { s with lists := upd s.lists s.top l, top := s.top + 1 })
/-- What a method of a list does to it: `remove` takes the first item away that is equal, and is a ValueError if there is none. -/
def method (name : String) (k : Nat) (x : P) : Mk O := fun s =>
  if name = "append" then (.ok .none, { s with lists := upd s.lists k (s.lists k ++ [x]) })
  else if name = "remove" then if x ∈ s.lists k then (.ok .none, { s with lists := upd s.lists k ((s.lists k).erase x) }) else (.error (.py (.valueError "list.remove(x): x not in list")), s)
  else (.error (.py (.named "unmodelled" "")), s)
def world : XWorld St O where
  none := .none
  bool := .bool
  int _ := .other
  str _ := .other
  bytes _ := .other
  tuple _ := .other
  list _ := .other
  glob := .glob
  isNone o := match o with | .none => true | _ => false
  getattr o n := match o with
    | .al k => if n = "addresslist" then fun s => (.ok (.lst (s.dat k)), s) else lost
    | .lst k => if n = "append" ∨ n = "remove" then pure (.meth n k) else lost
    | _ => lost
  setattr o n v := match o, v with
    | .al k, .lst j => if n = "addresslist" then fun s => (.ok (), { s with dat := upd s.dat k j }) else lost
    | _, _ => lost
  call f a := match f, a with
    | .meth n k, [.adr x] => method n k x
    | .glob n, [.none] => if n = "AddressList" then fun s => (.ok (.al s.top), { s with lists := upd s.lists s.top [], dat := upd s.dat s.top s.top, top := s.top + 1 }) else lost
    | _, _ => lost
  op n a := match n, a with
    | .slice, [.lst k, .none, .none] => fun s => (.ok (.lst s.top), { s with lists := upd s.lists s.top (s.lists k), top := s.top + 1 })
    | .iter, [.lst k] => fun s => (.ok (.it s.top), { s with its := upd s.its s.top (k, 0), top := s.top + 1 })
    | .contains, [.lst k, .adr x] => fun s => (.ok (.bool (decide (x ∈ s.lists k))), s)
    | _, _ => lost
  next o := match o with
    | .it k => fun s => match (s.lists (s.its k).1)[(s.its k).2]? with
      | none => (.ok none, s)
      | some x => (.ok (some (.adr x)), { s with its := upd s.its k ((s.its k).1, (s.its k).2 + 1) })
    | _ => lost
  unpack2 _ := lost
  truth o := match o with | .bool b => pure b | _ => lost
  isinst _ _ := lost
  callable _ _ := false
  text _ := lost
  decimal _ _ := lost
  format _ := lost
  excIs _ _ := false
  prim _ _ := lost
  exc c _ := .py (.named c "")
  unpack _ _ := lost

/-- One pass of the loop of the four operators on the list `cur` that it changes, where `x in` is asked of the list `ys` -/
def act (want : Bool) (name : String) (ys cur : List P) (x : P) : List P := if decide (x ∈ ys) = want then (if name = "append" then cur ++ [x] else cur.erase x) else cur
/-- The loop: it reads the list object `p`, asks the list of `al y`, and changes `z`, the list of `al c`, which is not `p`. -/
theorem loop_run (y c p z i : Nat) (want : Bool) (name : String) (hn : name = "append" ∨ name = "remove" ∧ want = true ∧ y = c) (hz : p ≠ z) : ∀ (r pre : List P) (n : Nat) (s : St), r.length < n →
    s.dat c = z → s.lists p = pre ++ r → s.its i = (p, pre.length) →
    ∃ s', forX world (.it i) (fun _ x => do
      let l ← world.getattr (.al y) "addresslist"
      if (← inB world x l) = want then
        let l ← world.getattr (.al c) "addresslist"
        let f ← world.getattr l name
        let _ ← world.call f [x]
        return ()
      else return ()) n () s = (.ok (), s') ∧ s'.dat = s.dat ∧ (∀ k, k ≠ z → s'.lists k = s.lists k) ∧
      s'.lists z = r.foldl (fun cur x => act want name (if s.dat y = z then cur else s.lists (s.dat y)) cur x) (s.lists z)
  | [], pre, n + 1, s, _, h1, h2, h3 => by
    refine ⟨s, ?_, rfl, fun _ _ => rfl, rfl⟩
    have : (s.lists (s.its i).1)[(s.its i).2]? = none := by rw [h3, h2]; simp
    have e : world.next (.it i) s = (.ok none, s) := by show (match (s.lists (s.its i).1)[(s.its i).2]? with | none => _ | some x => _ : Out St O (Option O)) = _; rw [this]
    rw [forX, bind_run, e]; rfl
  | x :: r, pre, n + 1, s, hr, h1, h2, h3 => by
    let s1 : St := { s with its := upd s.its i (p, pre.length + 1) }
    have : (s.lists (s.its i).1)[(s.its i).2]? = some x := by rw [h3, h2]; simp
    have e : world.next (.it i) s = (.ok (some (.adr x)), s1) := by
      show (match (s.lists (s.its i).1)[(s.its i).2]? with | none => _ | some x => _ : Out St O (Option O)) = _; rw [this]; simp only [s1, h3]
    let ys := if s.dat y = z then s.lists z else s.lists (s.dat y)
    have hys : s.lists (s.dat y) = ys := by simp only [ys]; split; rename_i h; rw [h]; rfl
    let s2 : St := { s1 with lists := upd s.lists z (act want name ys (s.lists z) x) }
    have hbody : (do
      let l ← world.getattr (.al y) "addresslist"
      if (← inB world (.adr x) l) = want then
        let l ← world.getattr (.al c) "addresslist"
        let f ← world.getattr l name
        let _ ← world.call f [.adr x]
        return ()
      else return () : Mk Unit) s1 = (.ok (), s2) := by
      have e1 : (do let l ← world.getattr (.al y) "addresslist"; inB world (.adr x) l : Mk Bool) s1 = (.ok (decide (x ∈ ys)), s1) := by rw [← hys]; rfl
      have up : upd s.lists z (s.lists z) = s.lists := by funext k; unfold upd; split; rename_i h; rw [h]; rfl
      rw [bind_run] at e1 ⊢
      rw [show world.getattr (.al y) "addresslist" s1 = (.ok (.lst (s.dat y)), s1) from rfl] at e1 ⊢
      dsimp only at e1 ⊢
      rw [bind_run, e1]; dsimp only
      by_cases h : decide (x ∈ ys) = want
      · rw [if_pos h]
        rcases hn with rfl | ⟨rfl, hw, hy⟩
        · show ((.ok (), { s1 with lists := upd s.lists (s.dat c) (s.lists (s.dat c) ++ [x]) }) : Out St O Unit) = _
          simp only [s2, act, h, if_true, h1]
        · have hx : x ∈ s.lists z := by subst hy; have : decide (x ∈ ys) = true := h.trans hw; simpa [ys, h1] using this
          have m : method "remove" (s.dat c) x s1 = (.ok .none, { s1 with lists := upd s.lists z ((s.lists z).erase x) }) := by
            unfold method; rw [if_neg (by decide), if_pos rfl]; rw [h1]; exact if_pos hx
          have g : world.getattr (.lst (s.dat c)) "remove" = pure (.meth "remove" (s.dat c)) := by show (if "remove" = "append" ∨ "remove" = "remove" then (pure (.meth "remove" (s.dat c)) : Mk O) else lost) = _; rw [if_pos (by decide)]
          rw [bind_run, show world.getattr (.al c) "addresslist" s1 = (.ok (.lst (s.dat c)), s1) from rfl]; dsimp only
          rw [bind_run, g, pure_run]; dsimp only
          rw [bind_run, show world.call (.meth "remove" (s.dat c)) [.adr x] s1 = _ from m]; dsimp only
          have : ("remove" = "append") = False := by simp
          simp only [s2, act, h, if_true, this, if_false]; rfl
      · rw [if_neg h]; simp only [s2, act, h, if_false, up]; rfl
    obtain ⟨s', e2, e3, e4, e5⟩ := loop_run y c p z i want name hn hz r (pre ++ [x]) n s2 (by simp at hr; omega) h1 (by simp [s2, upd, hz, h2]) (by simp [s2, s1, upd])
    refine ⟨s', ?_, e3, fun k hk => by rw [e4 k hk]; simp [s2, upd, hk], ?_⟩
    · rw [forX, bind_run, e]; dsimp only; rw [bind_run, hbody]; exact e2
    · rw [e5, List.foldl_cons]
      have : s2.lists z = act want name ys (s.lists z) x := by simp [s2, upd]
      rw [this]; by_cases h : s.dat y = z
      · simp only [show s2.dat y = z from h, h, if_true, ys]
      · simp only [show s2.dat y = s.dat y from rfl, h, if_false, ys]; simp [s2, upd, h]
  | _, _, 0, _, h, _, _, _ => absurd h (by omega)

/-! ### The laws -/

/-- The addresses of `b` that are not in `a`, each once: the first is taken, and its copies behind it are struck out. -/
def fresh (a : List P) : List P → List P
  | [] => []
  | x :: b => if x ∈ a then fresh a b else x :: fresh a (b.filter (· ≠ x))
termination_by b => b.length
decreasing_by
  · simp
  · simp; exact Nat.lt_succ_of_le (Nat.le_trans (List.length_filter_le _ _) (by simp))
/-- `a` without one address for each equal one in `b`: from the front, an address of `a` goes as long as `b` has a copy of it that is not used up. -/
def strike : List P → List P → List P
  | [], _ => []
  | x :: a, b => if x ∈ b then strike a (b.erase x) else x :: strike a b
theorem fresh_app (a : List P) (x : P) : ∀ (n : Nat) (b : List P), b.length ≤ n → x ∉ a → fresh (a ++ [x]) b = fresh a (b.filter (· ≠ x))
  | _, [], _, _ => by simp [fresh]
  | n + 1, y :: b, hn, hx => by
    simp only [List.length_cons] at hn
    by_cases hy : y = x
    · subst hy; rw [fresh, if_pos (by simp), fresh_app a y n b (by omega) hx]; simp
    · rw [show (y :: b).filter (· ≠ x) = y :: b.filter (· ≠ x) by simp [hy], fresh, fresh]
      by_cases ha : y ∈ a
      · rw [if_pos (by simp [ha]), if_pos ha, fresh_app a x n b (by omega) hx]
      · rw [if_neg (by simp [ha, hy]), if_neg ha, fresh_app a x n _ (by have := List.length_filter_le (· ≠ y) b; omega) hx]
        congr 2; rw [List.filter_filter, List.filter_filter]; congr 1; funext z; rw [Bool.and_comm]
theorem fold_fresh : ∀ (b a : List P), b.foldl (fun cur x => act false "append" cur cur x) a = a ++ fresh a b
  | [], a => by simp [fresh]
  | x :: b, a => by
    rw [List.foldl_cons, fold_fresh b, fresh]
    by_cases h : x ∈ a
    · simp [act, h]
    · simp only [act, h, decide_false, if_true, if_false]; rw [fresh_app a x _ b (Nat.le_refl _) h]; simp
theorem fold_filter (ys : List P) : ∀ (b a : List P), b.foldl (fun cur x => act false "append" ys cur x) a = a ++ b.filter (· ∉ ys)
  | [], a => by simp
  | x :: b, a => by rw [List.foldl_cons, fold_filter ys b]; by_cases h : x ∈ ys <;> simp [act, h]
theorem strike_cons (x : P) : ∀ a b : List P, strike a (x :: b) = strike (a.erase x) b
  | [], b => rfl
  | y :: a, b => by
    by_cases h : y = x
    · subst h; rw [strike, if_pos (by simp), List.erase_cons_head, List.erase_cons_head]
    · rw [show (y :: a).erase x = y :: a.erase x from List.erase_cons_tail (by simpa using h), strike, strike]
      by_cases hb : y ∈ b
      · rw [if_pos (by simp [hb]), if_pos hb, List.erase_cons_tail (by simpa using Ne.symm h), strike_cons x a]
      · rw [if_neg (by simp [h, hb]), if_neg hb, strike_cons x a b]
theorem strike_nil : ∀ a : List P, strike a [] = a
  | [] => rfl
  | x :: a => by rw [strike, if_neg (by simp), strike_nil a]
theorem fold_strike : ∀ (b a : List P), b.foldl (fun cur x => act true "remove" cur cur x) a = strike a b
  | [], a => by rw [strike_nil]; rfl
  | x :: b, a => by
    rw [List.foldl_cons, fold_strike b, strike_cons]
    have : ("remove" = "append") = False := by simp
    by_cases h : x ∈ a
    · simp [act, h]
    · simp [act, h, List.erase_of_not_mem h]

abbrev F := Nat → O × O → Mk O
/-- The addresses of the AddressList `k` -/
def St.of (s : St) (k : Nat) : List P := s.lists (s.dat k)
/-- The list objects of all AddressLists below `top` were made before. -/
def St.good (s : St) : Prop := ∀ k, k < s.top → s.dat k < s.top
/-- A new AddressList with these addresses; the lists of all AddressLists that were there are as before. -/
def Fresh (s : St) (r : Out St O O) (l : List P) : Prop := ∃ k s', r = (.ok (.al k), s') ∧ s.top ≤ k ∧ s'.of k = l ∧ ∀ j, j < s.top → s'.of j = s.of j
/-- `a + b`: a new AddressList with the addresses of `a` and behind them those of `b` that are not in `a`, in their order; an address that is twice in `b` stays twice. -/
def AddLaw (g : F) : Prop := ∀ (s : St) (n a b : Nat), s.good → a < s.top → b < s.top → (s.of b).length < n → Fresh s (g n (.al a, .al b) s) (s.of a ++ (s.of b).filter (· ∉ s.of a))
/-- `a - b`: a new AddressList with the addresses of `a` that are not in `b`, in their order. -/
def SubLaw (g : F) : Prop := ∀ (s : St) (n a b : Nat), s.good → a < s.top → b < s.top → (s.of a).length < n → Fresh s (g n (.al a, .al b) s) ((s.of a).filter (· ∉ s.of b))
/-- `a op= b`, for two AddressLists with two list objects: the result is `a` itself, whose addresses are then `h a b`; the list of no AddressList with another list object changes. -/
def Changes (h : List P → List P → List P) (g : F) : Prop := ∀ (s : St) (n a b : Nat), s.dat a ≠ s.dat b → (s.of b).length < n →
  ∃ s', g n (.al a, .al b) s = (.ok (.al a), s') ∧ s'.of a = h (s.of a) (s.of b) ∧ ∀ j, s.dat j ≠ s.dat a → s'.of j = s.of j
/-- `a += b`: behind the addresses of `a` come those of `b` that are not in `a`, each once, at its first place. -/
def IaddLaw : F → Prop := Changes fun a b => a ++ fresh a b
/-- `a -= b`: for each address of `b` only one equal one goes from `a`, the first that is left. So an address that is twice in `a` and once in `b` stays once, while `a - b` has none of it. -/
def IsubLaw : F → Prop := Changes strike
def ListsReal : Prop := AddLaw (fun n => alAddP n world) ∧ SubLaw (fun n => alSubP n world) ∧ IaddLaw (fun n => alIaddP n world) ∧ IsubLaw (fun n => alIsubP n world)
theorem setLoop_run (y c x : Nat) (want : Bool) (name : String) (hn : name = "append" ∨ name = "remove" ∧ want = true ∧ y = c) (n : Nat) (s : St) (hz : s.dat x ≠ s.dat c) (hl : (s.of x).length < n) (hx : s.dat x < s.top ∨ True) :
    ∃ s', setLoop world n (.al x) (.al y) (.al c) want name s = (.ok (), s') ∧ s'.dat = s.dat ∧ (∀ k, k ≠ s.dat c → s'.lists k = s.lists k) ∧
      s'.lists (s.dat c) = (s.of x).foldl (fun cur v => act want name (if s.dat y = s.dat c then cur else s.of y) cur v) (s.of c) := by
  let s1 : St := { s with its := upd s.its s.top (s.dat x, 0), top := s.top + 1 }
  obtain ⟨s', e, e2, e3, e4⟩ := loop_run y c (s.dat x) (s.dat c) s.top want name hn hz (s.of x) [] n s1 hl rfl rfl (by simp [s1, upd])
  exact ⟨s', e, e2, e3, e4⟩
theorem listsReal_proven : ListsReal := by
  refine ⟨fun s n a b hg ha hb hl => ?_, fun s n a b hg ha hb hl => ?_, fun s n a b hz hl => ?_, fun s n a b hz hl => ?_⟩
  · have ga := hg a ha; have gb := hg b hb
    let s1 : St := { s with lists := upd (upd s.lists s.top []) (s.top + 1) (s.of a), dat := upd (upd s.dat s.top s.top) s.top (s.top + 1), top := s.top + 1 + 1 }
    have h0 : ((upd s.lists s.top []) ((upd s.dat s.top s.top) a)) = s.of a := by simp [upd, St.of, show a ≠ s.top by omega, show s.dat a ≠ s.top by omega]
    have da : s1.dat a = s.dat a := by simp [s1, upd, show a ≠ s.top by omega]
    have db : s1.dat b = s.dat b := by simp [s1, upd, show b ≠ s.top by omega]
    have dc : s1.dat s.top = s.top + 1 := by simp [s1, upd]
    have old : ∀ j, j < s.top → s1.of j = s.of j := by
      intro j hj; have := hg j hj
      simp [St.of, s1, upd, show j ≠ s.top by omega, show s.dat j ≠ s.top by omega, show s.dat j ≠ s.top + 1 by omega]
    obtain ⟨s', e, e2, e3, e4⟩ := setLoop_run a s.top b false "append" (.inl rfl) n s1 (by rw [db, dc]; omega) (by rw [old b hb]; exact hl) (.inr trivial)
    refine ⟨s.top, s', ?_, Nat.le_refl _, ?_, fun j hj => ?_⟩
    · show (alAddP n world (.al a, .al b)) s = _
      unfold alAddP
      have e0 : ∀ f : Unit → Mk O, (do
        let newaddr ← g world "AddressList" [world.none]
        let l ← world.getattr (.al a) "addresslist"
        let l ← world.op .slice [l, world.none, world.none]
        world.setattr newaddr "addresslist" l
        setLoop world n (.al b) (.al a) newaddr false "append"
        return newaddr : Mk O) s = (setLoop world n (.al b) (.al a) (.al s.top) false "append" >>= fun _ => (pure (.al s.top) : Mk O)) s1 := by
        intro _; simp only [s1, ← h0]; rfl
      refine (e0 (fun _ => lost)).trans ?_
      rw [bind_run, e]; rfl
    · unfold St.of; rw [e2, dc] ; rw [dc] at e4; rw [e4, da]; simp only [show (s.dat a = s.top + 1) = False by simp; omega, if_false]; rw [fold_filter, old a ha, old b hb]
      have : s1.of s.top = s.of a := by unfold St.of; rw [dc]; simp [s1, upd, St.of]
      rw [this]; rfl
    · have := hg j hj
      have dj : s1.dat j = s.dat j := by simp [s1, upd, show j ≠ s.top by omega]
      unfold St.of; rw [e2, e3 _ (by rw [dj, dc]; omega)]; exact old j hj
  · have ga := hg a ha; have gb := hg b hb
    let s1 : St := { s with lists := upd s.lists s.top [], dat := upd s.dat s.top s.top, top := s.top + 1 }
    have da : s1.dat a = s.dat a := by simp [s1, upd, show a ≠ s.top by omega]
    have db : s1.dat b = s.dat b := by simp [s1, upd, show b ≠ s.top by omega]
    have dc : s1.dat s.top = s.top := by simp [s1, upd]
    have old : ∀ j, j < s.top → s1.of j = s.of j := by
      intro j hj; have := hg j hj
      simp [St.of, s1, upd, show j ≠ s.top by omega, show s.dat j ≠ s.top by omega]
    obtain ⟨s', e, e2, e3, e4⟩ := setLoop_run b s.top a false "append" (.inl rfl) n s1 (by rw [da, dc]; omega) (by rw [old a ha]; exact hl) (.inr trivial)
    refine ⟨s.top, s', ?_, Nat.le_refl _, ?_, fun j hj => ?_⟩
    · show (setLoop world n (.al a) (.al b) (.al s.top) false "append" >>= fun _ => (pure (.al s.top) : Mk O)) s1 = _
      rw [bind_run, e]; rfl
    · unfold St.of; rw [e2, dc]; rw [dc] at e4; rw [e4, db]; simp only [show (s.dat b = s.top) = False by simp; omega, if_false]; rw [fold_filter, old a ha, old b hb]
      have : s1.of s.top = [] := by unfold St.of; rw [dc]; simp [s1, upd]
      rw [this]; rfl
    · have := hg j hj
      have dj : s1.dat j = s.dat j := by simp [s1, upd, show j ≠ s.top by omega]
      unfold St.of; rw [e2, e3 _ (by rw [dj, dc]; omega)]; exact old j hj
  · obtain ⟨s', e, e2, e3, e4⟩ := setLoop_run a a b false "append" (.inl rfl) n s (Ne.symm hz) hl (.inr trivial)
    refine ⟨s', ?_, ?_, fun j hj => by unfold St.of; rw [e2, e3 _ hj]⟩
    · show (setLoop world n (.al b) (.al a) (.al a) false "append" >>= fun _ => (pure (.al a) : Mk O)) s = _
      rw [bind_run, e]; rfl
    · unfold St.of; rw [e2, e4]; simp only [if_true]; exact fold_fresh _ _
  · obtain ⟨s', e, e2, e3, e4⟩ := setLoop_run a a b true "remove" (.inr ⟨rfl, rfl, rfl⟩) n s (Ne.symm hz) hl (.inr trivial)
    refine ⟨s', ?_, ?_, fun j hj => by unfold St.of; rw [e2, e3 _ hj]⟩
    · show (setLoop world n (.al b) (.al a) (.al a) true "remove" >>= fun _ => (pure (.al a) : Mk O)) s = _
      rw [bind_run, e]; rfl
    · unfold St.of; rw [e2, e4]; simp only [if_true]; exact fold_strike _ _
end PyLean.TextLibs.Rt.Ad

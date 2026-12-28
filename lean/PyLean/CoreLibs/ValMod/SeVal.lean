import PyLean.CoreLibs.ValMod.Gw
import PyLean.CoreLibs.SelectMod.Maps

/-! SelectSelector.select of selectors on an actual map and the lists that select.select gives -/

namespace PyLean.CoreLibs.ValMod.Sel
open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.SelectMod
open PyLean.TextLibs.Op (over)
open PyLean.CoreLibs.Cli (raise cs bind_run pure_run raise_run tryX)

/-- A registered file: its number, and whether it is registered for reading and for writing -/
structure Reg where
  fd : Int
  rd : Bool
  wr : Bool
deriving DecidableEq
/-- The map, what select.select gives or raises, and the order in which a frozenset of these numbers is iterated -/
structure Cfg where
  map : List Reg
  ans : Except V (List Int × List Int)
  ord : List Int → List Int
def ev (rd wr : Bool) : Int := (if rd then 1 else 0) + (if wr then 2 else 0)
def keyV (r : Reg) : V := .tup [.name "SelectorKey", .int r.fd, .int (ev r.rd r.wr)]
def fset (l : List Int) : V := .tup [.name "frozenset", .lst (l.map .int)]
def intsOf (l : List V) : List Int := l.filterMap fun v => match v with | .int i => some i | _ => none
def asN : V → Nat | .int i => i.toNat | .bool b => b.toNat | _ => 0
/-- The state is the timeouts that select.select got. -/
def Wse (c : Cfg) : World (List V) V := { (vW (fun _ _ => none) cmps : World (List V) V) with
  attr := fun n v => match n, v with
    | "events", .tup [.name "SelectorKey", _, e] => pure e
    | n, .name "self" => pure (.name n)
    | "get", .name "_fd_to_key" => pure (.name "get")
    | _, _ => unmodelled
  call := fun n a => match n, a with
    | "max(_, _)", [.int a, .int b] => pure (.int (if b > a then b else a))
    | "_._select(_, _, _, _)", [.name "self", .name "_readers", .name "_writers", .lst [], t] => fun s => ((match c.ans with | .ok p => .ok (.tup [.lst (p.1.map .int), .lst (p.2.map .int), .lst []]) | .error e => .error e), s ++ [t])
    | "frozenset(_)", [.lst l] => pure (.tup [.name "frozenset", .lst l])
    | "_ | _", [.tup [.name "frozenset", .lst a], .tup [.name "frozenset", .lst b]] => pure (.lst ((c.ord (intsOf a ++ intsOf b)).map .int))
    | "_(_)", [.name "get", .int fd] => pure (match c.map.find? (·.fd == fd) with | some r => keyV r | none => .none)
    | "_ | _", [a, b] => pure (.int (asN a ||| asN b : Nat))
    | "_ & _", [a, b] => pure (.int (asN a &&& asN b : Nat))
    | _, _ => unmodelled
  test := fun n a => match n, a with
    | "_ in _", [.int x, .tup [.name "frozenset", .lst l]] => pure (decide (x ∈ intsOf l))
    | _, _ => unmodelled
  triple := fun v => match v with | .tup [a, b, d] => pure (a, b, d) | _ => unmodelled }
def size (c : Cfg) : Nat := match c.ans with | .ok p => (c.ord (p.1 ++ p.2)).length | _ => 0
/-- `t` is the argument timeout; the result and the timeouts that select.select got -/
def selF (c : Cfg) (t : Option Int) : Except V V × List V := runG (selSelect (gW (Wse c)) (size c + 1) (.name "self", t.map .int)) []

def item (p : Reg × Int) : V := .tup [keyV p.1, .int p.2]
/-- An order of a set: each number once -/
def IsOrder (o : List Int → List Int) : Prop := ∀ l, (o l).Nodup ∧ ∀ x, x ∈ o l ↔ x ∈ l
def SelLaw (f : Cfg → Option Int → Except V V × List V) : Prop := ∀ c t, IsOrder c.ord → (c.map.map Reg.fd).Nodup →
  (t = none → (f c t).2 = [.none]) ∧ (∀ i, t = some i → (f c t).2 = [.int (if i < 0 then 0 else i)]) ∧
  (∀ e, c.ans = .error e → (f c t).1 = if isExcV "InterruptedError" e = true then .ok (.lst []) else .error e) ∧
  ∀ r w, c.ans = .ok (r, w) → ∃ L : List (Reg × Int), (f c t).1 = .ok (.lst (L.map item)) ∧ (L.map fun p => p.1.fd).Nodup ∧
    ∀ k m, (k, m) ∈ L ↔ k ∈ c.map ∧ (k.fd ∈ r ∨ k.fd ∈ w) ∧ m = ev (decide (k.fd ∈ r) && k.rd) (decide (k.fd ∈ w) && k.wr)

section
variable {U : Type} (W : World U V)
def loopB (g r w : V) (l : List V) (fd : V) : M U V (List V) := do
  let x ← W.call "_(_)" [g, fd]
  let b ← W.truth x
  if b = false then do
    return l
  else do
    let b ← W.test "_ in _" [fd, r]
    let i ← andInt W b 1
    let b ← W.test "_ in _" [fd, w]
    let o ← andInt W b 2
    let e ← W.call "_ | _" [i, o]
    addReady W l x e
end
theorem ints_of (l : List Int) : intsOf (l.map .int) = l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons]; unfold intsOf at ih ⊢; rw [List.filterMap_cons]; dsimp only; rw [ih]
def hit (c : Cfg) (r w : List Int) (fd : Int) : Option (Reg × Int) := (c.map.find? (·.fd == fd)).map fun k => (k, ev (decide (fd ∈ r) && k.rd) (decide (fd ∈ w) && k.wr))
theorem bits : ∀ p q rd wr : Bool, (((asN (if p = true then .int 1 else .bool false) ||| asN (if q = true then .int 2 else .bool false)) &&& asN (.int (ev rd wr)) : Nat) : Int) = ev (p && rd) (q && wr) := by decide
theorem loop_one (c : Cfg) (r w : List Int) (l : List V) (fd : Int) (s : List V) : loopB (Wse c) (.name "get") (fset r) (fset w) l (.int fd) s = (.ok (l ++ (hit c r w fd).toList.map item), s) := by
  have a1 : ∀ s, (Wse c).call "_(_)" [.name "get", .int fd] s = (.ok (match c.map.find? (·.fd == fd) with | some r => keyV r | none => .none), s) := fun _ => rfl
  have a2 : ∀ (r : List Int) s, (Wse c).test "_ in _" [.int fd, fset r] s = (.ok (decide (fd ∈ r)), s) := fun r s => by
    show (Except.ok (decide (fd ∈ intsOf (r.map .int))), s) = _; rw [ints_of]
  unfold loopB hit
  rw [bind_run, a1]; dsimp only
  cases h : c.map.find? (·.fd == fd) with
  | none => simp only [Option.map_none, Option.toList_none, List.map_nil, List.append_nil]; rfl
  | some k =>
    dsimp only
    rw [bind_run, show (Wse c).truth (keyV k) s = (.ok true, s) from rfl]; dsimp only
    rw [if_neg (by simp), bind_run, a2]; dsimp only
    obtain ⟨fd', rd, wr⟩ := k
    generalize decide (fd ∈ r) = p
    have a3 : ∀ (b : Bool) (n : Int) s, andInt (Wse c) b n s = (.ok (if b = true then .int n else .bool false), s) := fun b n s => by cases b <;> rfl
    rw [bind_run, a3]; dsimp only
    rw [bind_run, a2]; dsimp only
    generalize decide (fd ∈ w) = q
    rw [bind_run, a3]; dsimp only
    have a4 : ∀ (a b : V) (s : List V), (match a with | .tup _ => False | _ => True) → (Wse c).call "_ | _" [a, b] s = (.ok (.int (asN a ||| asN b : Nat)), s) := fun a b s h => by
      cases a with
      | tup _ => exact h.elim
      | _ => rfl
    rw [bind_run, a4 _ _ _ (by cases p <;> trivial)]; dsimp only
    have a5 : ∀ (x : Nat), addReady (Wse c) l (keyV ⟨fd', rd, wr⟩) (.int x) s = (.ok (l ++ [.tup [keyV ⟨fd', rd, wr⟩, .int (x &&& asN (.int (ev rd wr)) : Nat)]]), s) := fun _ => rfl
    rw [a5]
    have a6 : (((asN (if p = true then .int 1 else .bool false) ||| asN (if q = true then .int 2 else .bool false)) &&& asN (.int (ev rd wr)) : Nat) : Int) = ev (p && rd) (q && wr) := bits p q rd wr
    rw [a6]; rfl
theorem loop_all (c : Cfg) (r w : List Int) (s : List V) : ∀ (l : List Int) (b : List V), listF (loopB (Wse c) (.name "get") (fset r) (fset w)) (l.map .int) b s = (.ok (b ++ (l.filterMap (hit c r w)).map item), s)
  | [], b => by simp [listF_nil, pure_run]
  | fd :: l, b => by
    rw [List.map_cons, listF_cons, loop_one]; dsimp only
    rw [loop_all c r w s l, List.filterMap_cons]
    cases hit c r w fd <;> simp
def tmoV : Option Int → V | none => .none | some i => .int (if i < 0 then 0 else i)
theorem sel_is (c : Cfg) (t : Option Int) : selF c t = ((match c.ans with
    | .ok (r, w) => .ok (.lst (((c.ord (r ++ w)).filterMap (hit c r w)).map item))
    | .error e => if isExcV "InterruptedError" e = true then .ok (.lst []) else .error e), [tmoV t]) := by
  let W := gW (Wse c)
  have a0 : ∀ s, atLeast0 W ((t.map V.int).getD W.none) s = (.ok (tmoV t), s) := fun s => by
    cases t with
    | none => rfl
    | some i =>
      show (Except.ok (V.int (if (0 : Int) > i then 0 else i)), s) = _
      unfold tmoV; rfl
  have b1 : ∀ s, W.attr "_readers" (.name "self") s = (.ok (.name "_readers"), s) := fun _ => rfl
  have b2 : ∀ s, W.attr "_writers" (.name "self") s = (.ok (.name "_writers"), s) := fun _ => rfl
  have b3 : ∀ s, W.call "_._select(_, _, _, _)" [.name "self", .name "_readers", .name "_writers", W.lst [], tmoV t] ⟨[], s⟩ = ((match c.ans with | .ok p => .ok (.tup [.lst (p.1.map .int), .lst (p.2.map .int), .lst []]) | .error e => .error e), ⟨[tmoV t], s⟩) := fun _ => rfl
  unfold selF runG selSelect
  dsimp only
  rw [bind_run, a0]; dsimp only
  cases h : c.ans with
  | error e =>
    have hT : tryX (do
        let a ← W.attr "_readers" (.name "self")
        let b ← W.attr "_writers" (.name "self")
        let l ← W.call "_._select(_, _, _, _)" [.name "self", a, b, (W.lst []), tmoV t]
        let p ← W.triple l
        return (true, p)) (on W "InterruptedError" fun _ => do return (false, (W.none, W.none, W.none))) ⟨[], []⟩ = (if isExcV "InterruptedError" e = true then .ok (false, (.none, .none, .none)) else .error e, ⟨[tmoV t], []⟩) := by
      unfold Cli.tryX
      rw [bind_run, b1]; dsimp only
      rw [bind_run, b2]; dsimp only
      rw [bind_run, b3, h]; dsimp only
      unfold on
      rw [show W.isExc "InterruptedError" e = isExcV "InterruptedError" e from rfl]
      cases isExcV "InterruptedError" e <;> rfl
    rw [bind_run, hT]
    by_cases hi : isExcV "InterruptedError" e = true
    · simp only [if_pos hi]; rfl
    · simp only [if_neg hi]
  | ok p =>
    obtain ⟨r, w⟩ := p
    have hT : tryX (do
        let a ← W.attr "_readers" (.name "self")
        let b ← W.attr "_writers" (.name "self")
        let l ← W.call "_._select(_, _, _, _)" [.name "self", a, b, (W.lst []), tmoV t]
        let p ← W.triple l
        return (true, p)) (on W "InterruptedError" fun _ => do return (false, (W.none, W.none, W.none))) ⟨[], []⟩ = (.ok (true, (.lst (r.map .int), .lst (w.map .int), .lst [])), ⟨[tmoV t], []⟩) := by
      unfold Cli.tryX
      rw [bind_run, b1]; dsimp only
      rw [bind_run, b2]; dsimp only
      rw [bind_run, b3, h]; rfl
    rw [bind_run, hT]; dsimp only
    rw [if_neg (by simp)]
    have c1 : ∀ (l : List Int) s, W.call "frozenset(_)" [.lst (l.map .int)] s = (.ok (fset l), s) := fun _ _ => rfl
    have c2 : ∀ s, W.call "_ | _" [fset r, fset w] s = (.ok (.lst ((c.ord (r ++ w)).map .int)), s) := fun s => by
      show (Except.ok (V.lst ((c.ord (intsOf (r.map .int) ++ intsOf (w.map .int))).map .int)), s) = _; rw [ints_of, ints_of]
    have c3 : ∀ s, W.attr "_fd_to_key" (.name "self") s = (.ok (.name "_fd_to_key"), s) := fun _ => rfl
    have c4 : ∀ s, W.attr "get" (.name "_fd_to_key") s = (.ok (.name "get"), s) := fun _ => rfl
    rw [bind_run, c1]; dsimp only
    rw [bind_run, c1]; dsimp only
    rw [bind_run, c2]; dsimp only
    rw [bind_run, c3]; dsimp only
    rw [bind_run, c4]; dsimp only
    have hn : ((c.ord (r ++ w)).map V.int).length < size c + 1 := by unfold size; rw [h, List.length_map]; exact Nat.lt_succ_self _
    obtain ⟨s2, h2⟩ := sim_over (Wse c) (size c + 1) (.lst ((c.ord (r ++ w)).map .int)) _ rfl hn ([] : List V) (body := loopB W (.name "get") (fset r) (fset w)) (body' := loopB (Wse c) (.name "get") (fset r) (fset w)) (fun b x _ => by unfold loopB andInt addReady; sim) [tmoV t] []
    rw [loop_all] at h2
    rw [bind_run]
    unfold loopB at h2
    rw [h2]; rfl
theorem find_reg (m : List Reg) (h : (m.map Reg.fd).Nodup) (k : Reg) (fd : Int) : m.find? (·.fd == fd) = some k ↔ k ∈ m ∧ k.fd = fd := by
  constructor
  · intro h1; exact ⟨List.mem_of_find?_eq_some h1, by simpa using List.find?_some h1⟩
  · rintro ⟨h1, rfl⟩
    induction m with
    | nil => cases h1
    | cons x m ih =>
      rw [List.map_cons, List.nodup_cons] at h
      rw [List.find?_cons]
      rcases List.mem_cons.1 h1 with rfl | h1
      · simp
      · have : (x.fd == k.fd) = false := by simp only [beq_eq_false_iff_ne, ne_eq]; intro e; exact h.1 (e ▸ List.mem_map_of_mem h1)
        rw [this]; exact ih h.2 h1
theorem selLaw_proven : SelLaw selF := by
  intro c t ho hm
  rw [sel_is]
  refine ⟨fun h => by rw [h]; rfl, fun i h => by rw [h]; rfl, fun e h => by rw [h], fun r w h => ⟨(c.ord (r ++ w)).filterMap (hit c r w), by rw [h], ?_, fun k m => ?_⟩⟩
  · rw [List.map_filterMap]
    have : ∀ l : List Int, l.Nodup → (l.filterMap fun fd => (hit c r w fd).map fun p => p.1.fd).Sublist l := fun l _ => by
      induction l with
      | nil => exact .slnil
      | cons a l ih =>
        have ih := ih (by simp_all)
        rw [List.filterMap_cons]
        unfold hit at ih ⊢
        cases h1 : c.map.find? (·.fd == a) with
        | none => exact ih.cons _
        | some k =>
          have := ((find_reg c.map hm k a).1 h1).2
          simp only [Option.map_some, this]; exact ih.cons₂ _
    exact (this _ (ho _).1).nodup (ho _).1
  · rw [List.mem_filterMap]
    unfold hit
    constructor
    · rintro ⟨fd, h1, h2⟩
      rw [Option.map_eq_some_iff] at h2
      obtain ⟨k', h3, h4⟩ := h2
      injection h4 with h4 h5; subst h4
      obtain ⟨h6, h7⟩ := (find_reg c.map hm k' fd).1 h3
      subst h7
      exact ⟨h6, List.mem_append.1 (((ho _).2 _).1 h1), h5.symm⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨k.fd, ((ho _).2 _).2 (List.mem_append.2 h2), by rw [(find_reg c.map hm k k.fd).2 ⟨h1, rfl⟩, h3]; rfl⟩

def withAns (c : Cfg) (g : List Int → List Int → List Int × List Int) : Cfg := { c with ans := c.ans.map fun p => g p.1 p.2 }
/-- looks only at the files that can be read -/
def se_w1 (c : Cfg) (t : Option Int) : Except V V × List V := selF (withAns c fun r _ => (r, [])) t
/-- takes the two lists the other way round -/
def se_w2 (c : Cfg) (t : Option Int) : Except V V × List V := selF (withAns c fun r w => (w, r)) t
/-- a file that is in both lists is only reported for reading -/
def se_w3 (c : Cfg) (t : Option Int) : Except V V × List V := selF (withAns c fun r w => (r, w.filter (· ∉ r))) t
/-- gives a negative timeout on -/
def se_w4 (c : Cfg) (t : Option Int) : Except V V × List V := ((selF c t).1, [match t with | none => .none | some i => .int i])
def total : Except V V → Int | .ok (.lst l) => (l.map fun v => match v with | .tup [_, .int m] => m | _ => 0).sum | _ => -1
def tmoI (l : List V) : List Int := intsOf l
/-- An order of a set for the examples: that of the last places -/
def once : List Int → List Int
  | [] => []
  | a :: l => if a ∈ l then once l else a :: once l
theorem mem_once (x : Int) : ∀ l : List Int, x ∈ once l ↔ x ∈ l
  | [] => Iff.rfl
  | a :: l => by
    unfold once; split
    · rename_i h; rw [mem_once x l, List.mem_cons]; exact ⟨.inr, fun h2 => h2.elim (fun e => e ▸ h) id⟩
    · rw [List.mem_cons, List.mem_cons, mem_once x l]
theorem nodup_once : ∀ l : List Int, (once l).Nodup
  | [] => List.nodup_nil
  | a :: l => by
    unfold once; split
    · exact nodup_once l
    · rename_i h; exact List.nodup_cons.2 ⟨fun h2 => h ((mem_once a l).1 h2), nodup_once l⟩
theorem ord_once : IsOrder once := fun l => ⟨nodup_once l, fun x => mem_once x l⟩
theorem se_no (f : Cfg → Option Int → Except V V × List V) (r w : List Int) (h : total (f ⟨[⟨5, true, true⟩], .ok (r, w), once⟩ none).1 ≠ ev (decide (5 ∈ r)) (decide (5 ∈ w))) (h5 : 5 ∈ r ∨ 5 ∈ w) : ¬SelLaw f := by
  intro hf
  obtain ⟨L, h1, h2, h3⟩ := (hf ⟨[⟨5, true, true⟩], .ok (r, w), once⟩ none ord_once (by simp)).2.2.2 r w rfl
  apply h
  have h4 := (h3 ⟨5, true, true⟩ _).2 ⟨by simp, h5, rfl⟩
  rw [h1]
  have h6 : L = [(⟨5, true, true⟩, ev (decide (5 ∈ r) && true) (decide (5 ∈ w) && true))] := by
    have h7 : ∀ p ∈ L, p = (⟨5, true, true⟩, ev (decide (5 ∈ r) && true) (decide (5 ∈ w) && true)) := fun p hp => by
      obtain ⟨h8, _, h9⟩ := (h3 p.1 p.2).1 hp
      have h10 : p.1 = ⟨5, true, true⟩ := by simpa using h8
      refine Prod.ext h10 ?_; rw [h9, h10]
    match L, h2, h4, h7 with
    | [], _, h4, _ => cases h4
    | [a], _, _, h7 => rw [h7 a (by simp)]
    | a :: b :: l, h2, _, h7 => rw [h7 a (by simp), h7 b (by simp)] at h2; simp at h2
  rw [h6]; simp [total, item]
theorem se_w1_no : ¬SelLaw se_w1 := se_no _ [] [5] (by decide +kernel) (by decide)
theorem se_w2_no : ¬SelLaw se_w2 := se_no _ [5] [] (by decide +kernel) (by decide)
theorem se_w3_no : ¬SelLaw se_w3 := se_no _ [5] [5] (by decide +kernel) (by decide)
theorem se_w4_no : ¬SelLaw se_w4 := fun hf => by
  have := (hf ⟨[], .ok ([], []), once⟩ (some (-1)) ord_once (by simp)).2.1 (-1) rfl
  have := congrArg tmoI this
  revert this; decide +kernel
/-- The law of the body itself -/
def SelReal : Prop := SelLaw selF
theorem selReal_proven : SelReal := selLaw_proven
end PyLean.CoreLibs.ValMod.Sel

import PyLean.CoreLibs.Imr.Laws

/-! Imr: the function as it is written has the law, and the law leaves one answer. -/

namespace PyLean.CoreLibs.Imr
open PyLean.CoreLibs.Flp (T cs)

section
variable {E B : Type}
theorem chain_one {next : B → Option B} : ∀ {l m : List B} {a : Option B}, Chain next a l → Chain next a m → l = m
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, h, k => by have h : _ = none := h; rw [h] at k; cases k.1
  | _ :: _, [], _, h, k => by have k : _ = none := k; rw [k] at h; cases h.1
  | x :: l, y :: m, _, h, k => by
    have e := h.1.symm.trans k.1
    cases e
    rw [chain_one h.2 k.2]
theorem chain_tail {next : B → Option B} : ∀ {k r : List B} {a : Option B}, Chain next a (k ++ r) → Chain next r.head? r
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => ⟨rfl, h.2⟩
  | _ :: k, _, _, h => chain_tail (k := k) h.2
theorem chain_nodup {next : B → Option B} : ∀ {l : List B} {a : Option B}, Chain next a l → l.Nodup
  | [], _, _ => .nil
  | x :: l, _, h => by
    refine List.nodup_cons.2 ⟨fun m => ?_, chain_nodup h.2⟩
    obtain ⟨p, q, e⟩ := List.append_of_mem m
    have t : Chain next (some x) (x :: q) := by
      have := h.2
      rw [e] at this
      exact chain_tail (k := p) this
    have := chain_one (h.1 ▸ h : Chain next (some x) (x :: l)) t
    rw [e] at this
    have := congrArg List.length this
    simp at this
    omega
theorem chain_same {next other : B → Option B} : ∀ {l : List B} {a : Option B}, Chain next a l → (∀ b ∈ l, other b = next b) → Chain other a l
  | [], _, h, _ => h
  | x :: _, _, h, e => ⟨h.1, by rw [e x List.mem_cons_self]; exact chain_same h.2 fun b m => e b (List.mem_cons_of_mem _ m)⟩
theorem chain_next {p q : B → Option B} : ∀ {l : List B} {a b : Option B}, Chain p a l → Chain q b l → a = b ∧ ∀ x ∈ l, p x = q x
  | [], _, _, h, k => ⟨h.trans k.symm, fun _ m => by cases m⟩
  | x :: l, _, _, h, k => by
    obtain ⟨e, f⟩ := chain_next h.2 k.2
    refine ⟨h.1.trans k.1.symm, fun y m => ?_⟩
    rcases List.mem_cons.1 m with m | m
    · rw [m]; exact e
    · exact f y m
variable [DecidableEq B]
/-- The link behind these entries -/
def linkOf : List B → Link B
  | [] => .base
  | [b] => .of b
  | _ :: b :: l => linkOf (b :: l)
theorem link_append (b : B) : ∀ k : List B, linkOf (k ++ [b]) = .of b
  | [] => rfl
  | [_] => rfl
  | _ :: c :: k => link_append b (c :: k)
theorem link_in : ∀ {k : List B} {b : B}, linkOf k = .of b → b ∈ k
  | [x], _, h => by cases h; exact List.mem_cons_self
  | _ :: c :: k, _, h => List.mem_cons_of_mem _ (link_in (k := c :: k) h)
theorem link_of : ∀ (x : B) (k : List B), ∃ b, linkOf (x :: k) = .of b
  | x, [] => ⟨x, rfl⟩
  | _, c :: k => link_of c k
/-- The entries in the middle are left out. -/
theorem set_is {next : B → Option B} : ∀ {k m r : List B} {a : Option B}, Chain next a (k ++ (m ++ r)) →
    Chain (set_ (linkOf k) r.head? a next).2 (set_ (linkOf k) r.head? a next).1 (k ++ r) ∧ ∀ b, b ∉ k → (set_ (linkOf k) r.head? a next).2 b = next b
  | [], m, r, _, h => ⟨chain_tail (k := m) h, fun _ _ => rfl⟩
  | x :: k, m, r, a, h => by
    have nd := chain_nodup h
    obtain ⟨b, e⟩ := link_of x k
    have hb := link_in e
    refine ⟨?_, fun c n => ?_⟩
    · refine ⟨by rw [e]; exact h.1, ?_⟩
      cases k with
      | nil =>
        cases e
        have t : Chain next r.head? r := chain_tail (k := m) h.2
        simp only [set_, linkOf, if_pos]
        refine chain_same t fun c n => if_neg fun q => ?_
        subst q
        exact (List.nodup_cons.1 nd).1 (by have n : _ ∈ r := n; simp [n])
      | cons y k =>
        have i := set_is (k := y :: k) (m := m) (r := r) h.2
        have e' : linkOf (y :: k) = .of b := e
        rw [e'] at i
        rw [e]
        have ne : x ≠ b := fun q => by
          subst q
          exact (List.nodup_cons.1 nd).1 (List.mem_append_left _ (link_in e'))
        have : (set_ (.of b) r.head? a next).2 x = next x := if_neg ne
        rw [this]
        exact i.1
    · rw [e]
      exact if_neg fun q => n (by rw [q]; exact hb)
variable (W : World E B)
theorem lib_is (b : B) : inImportlib_ W b = true ↔ Lib W b := by
  unfold inImportlib_ Lib
  simp
/-- k stays; m, the run of importlib that is going on, goes when the next entry goes. -/
theorem loop_is (always : Bool) : ∀ (rest : List B) (n : Nat) (k m : List B) (outer : Link B) (lib : Bool) (base : Option B) (next : B → Option B),
    rest.length ≤ n → Chain next base (k ++ (m ++ rest)) → (lib = true → outer = linkOf k) → (lib = true → always = true → m = []) →
    let r := loop_ W always n rest.head? (linkOf (k ++ m)) outer lib base next
    let kept := k ++ ((if lib = true ∧ Goes W always rest then [] else m) ++ stay W always rest)
    Chain r.2 r.1 kept ∧ ∀ b, b ∉ kept → r.2 b = next b
  | [], n, k, m, outer, lib, base, next, _, h, _, _ => by
    have e : loop_ W always n (none : Option B) (linkOf (k ++ m)) outer lib base next = (base, next) := by cases n <;> rfl
    simp only [List.head?_nil, e, Goes, and_false, if_false, stay]
    exact ⟨h, by intros; trivial⟩
  | x :: rest, n + 1, k, m, outer, lib, base, next, len, h, ho, hm => by
    have len : rest.length ≤ n := Nat.le_of_succ_le_succ len
    have nx : next x = rest.head? := by
      have t := (chain_tail (k := m) (chain_tail (k := k) h)).2
      cases rest with
      | nil => exact t
      | cons _ _ => exact t.1
    have un : loop_ W always (n + 1) (x :: rest).head? (linkOf (k ++ m)) outer lib base next =
        (let outer := if inImportlib_ W x = true ∧ lib = false then linkOf (k ++ m) else outer
         if inImportlib_ W x = true ∧ (always = true ∨ W.name x = cs "_call_with_frames_removed") then
           loop_ W always n rest.head? outer outer (inImportlib_ W x) (set_ outer rest.head? base next).1 (set_ outer rest.head? base next).2
         else loop_ W always n rest.head? (.of x) outer (inImportlib_ W x) base next) := by
      rw [← nx]; rfl
    rw [un]
    by_cases l : Lib W x
    · have l' := (lib_is W x).2 l
      -- What stays for sure, and the run that is going on, when x has been looked at
      obtain ⟨k', m', e1, e2, e3, e4⟩ : ∃ k' m' : List B, k ++ m = k' ++ m' ∧ (if inImportlib_ W x = true ∧ lib = false then linkOf (k ++ m) else outer) = linkOf k' ∧ (always = true → m' = []) ∧
          (∀ g : Bool, k ++ (if lib = true ∧ g = true then [] else m) = k' ++ (if g = true then [] else m')) := by
        cases lib with
        | false => exact ⟨k ++ m, [], by simp, by simp [l'], fun _ => rfl, fun g => by simp⟩
        | true => exact ⟨k, m, rfl, by simp [ho rfl], hm rfl, fun g => by simp⟩
      have h' : Chain next base (k' ++ (m' ++ x :: rest)) := by rw [← List.append_assoc, ← e1, List.append_assoc]; exact h
      dsimp only
      rw [e2, l']
      by_cases c : always = true ∨ W.name x = cs "_call_with_frames_removed"
      · rw [if_pos ⟨rfl, c⟩]
        have g : Goes W always (x :: rest) := ⟨l, c.imp id .inl⟩
        have s := set_is (k := k') (m := m' ++ [x]) (r := rest) (next := next) (a := base) (by simpa using h')
        have i := loop_is always rest n k' [] (linkOf k') true _ _ len (by simpa using s.1) (fun _ => rfl) fun _ _ => rfl
        have e : k ++ ((if lib = true ∧ Goes W always (x :: rest) then [] else m) ++ stay W always (x :: rest)) = k' ++ stay W always rest := by
          have := e4 true
          simp only [and_true, if_true, List.append_nil] at this
          simp only [g, and_true, stay, if_true, ← List.append_assoc, this]
        rw [e]
        simp only [List.append_nil, ite_self, List.nil_append] at i
        refine ⟨i.1, fun b n => (i.2 b n).trans (s.2 b fun q => n (List.mem_append_left _ q))⟩
      · rw [if_neg fun q => c q.2]
        have a : always ≠ true := fun q => c (.inl q)
        have i := loop_is always rest n k' (m' ++ [x]) (linkOf k') true base next len (by simpa using h') (fun _ => rfl) fun _ q => absurd q a
        rw [← List.append_assoc, link_append] at i
        have e : k ++ ((if lib = true ∧ Goes W always (x :: rest) then [] else m) ++ stay W always (x :: rest)) = k' ++ ((if true = true ∧ Goes W always rest then [] else m' ++ [x]) ++ stay W always rest) := by
          have gg : Goes W always (x :: rest) ↔ Goes W always rest := ⟨fun q => q.2.elim (fun q => absurd q a) fun q => q.elim (fun q => absurd (.inr q) c) id, fun q => ⟨l, .inr (.inr q)⟩⟩
          by_cases g : Goes W always rest
          · have := e4 true
            simp only [and_true, if_true, List.append_nil] at this
            simp only [gg.2 g, g, and_true, stay, if_true, ← List.append_assoc, this, List.append_nil]
          · have := e4 false
            simp only [Bool.false_eq_true, and_false, if_false] at this
            simp only [mt gg.1 g, g, and_false, stay, if_false, ← List.append_assoc, this]
            simp
        rw [e]
        exact i
    · have l' : inImportlib_ W x = false := Bool.eq_false_iff.2 fun q => l ((lib_is W x).1 q)
      have g : ¬Goes W always (x :: rest) := fun q => l q.1
      simp only [l', Bool.false_eq_true, false_and, if_false, g, and_false, stay]
      have i := loop_is always rest n k (m ++ [x]) outer false base next len (by simpa using h) (fun q => by cases q) fun q => by cases q
      rw [← List.append_assoc, link_append] at i
      simpa using i
end

theorem law : Law fns where
  nothing W n s h := by
    dsimp only [fns, trim_]
    rcases s with ⟨_ | e, tb, next⟩
    · rfl
    · exact if_pos (h.elim (fun h => by cases h) id)
  trim W n s e l he hv hc hn := by
    rcases s with ⟨exc, tb, next⟩
    cases he
    dsimp only [fns, trim_]
    rw [if_neg (fun q => q hv)]
    have i := loop_is W (W.isImportError e) l n [] [] .base false (tb e) next hn hc (fun q => by cases q) fun q => by cases q
    have hd : l.head? = tb e := by
      cases l with
      | nil => exact (show tb e = none from hc).symm
      | cons _ _ => exact hc.1.symm
    rw [hd] at i
    simp only [Bool.false_eq_true, false_and, if_false, List.nil_append] at i
    refine ⟨rfl, ?_, fun x h => if_neg h, i.2⟩
    simp only [if_true]
    exact i.1

/-- What has the law gives the answer of the function as it is written. -/
theorem trim_det {F : Fns} (q : Law F) {E B : Type} [DecidableEq E] [DecidableEq B] (W : World E B) (n : Nat) (s : St E B)
    (h : ∀ e, s.exc = some e → ∃ l, Chain s.next (s.tb e) l ∧ l.length ≤ n) : F.trim W n s = trim_ W n s := by
  by_cases c : s.exc = none ∨ W.verbose ≠ 0
  · exact (q.nothing W n s c).trans (law.nothing W n s c).symm
  · cases he : s.exc with
    | none => exact absurd (.inl he) c
    | some e =>
      have hv : W.verbose = 0 := Classical.byContradiction fun q => c (.inr q)
      obtain ⟨l, hl, hn⟩ := h e he
      obtain ⟨a1, a2, a3, a4⟩ := q.trim W n s e l he hv hl hn
      obtain ⟨b1, b2, b3, b4⟩ := law.trim W n s e l he hv hl hn
      obtain ⟨c1, c2⟩ := chain_next a2 b2
      have h1 : (F.trim W n s).exc = (trim_ W n s).exc := a1.trans b1.symm
      have h2 : (F.trim W n s).tb = (trim_ W n s).tb := funext fun x => by
        by_cases e' : x = e
        · rw [e']; exact c1
        · exact (a3 x e').trans (b3 x e').symm
      have h3 : (F.trim W n s).next = (trim_ W n s).next := funext fun b => by
        by_cases m : b ∈ stay W (W.isImportError e) l
        · exact c2 b m
        · exact (a4 b m).trans (b4 b m).symm
      cases hr : F.trim W n s
      cases hq : trim_ W n s
      rw [hr, hq] at h1 h2 h3
      cases h1; cases h2; cases h3
      rfl
end PyLean.CoreLibs.Imr

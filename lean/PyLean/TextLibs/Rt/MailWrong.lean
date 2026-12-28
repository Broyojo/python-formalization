import PyLean.TextLibs.Rt.Mail
/-! Wrong versions of the functions in Mail.lean that differ in a result on actual values. -/
namespace PyLean.TextLibs.Rt.Mail
open PyLean PyLean.JsonMod PyLean.JsonMod.Any PyLean.TextLibs.Gp PyLean.TextLibs.Ck PyLean.TextLibs.Em
open PyLean.JsonMod.DecObj (JM Exn Out raise lift bind_run pure_run)

local macro "no" h:term : term => `(absurd $h (by decide +kernel))
def noS : St := { tape := [] }
/-- What came out, as a value -/
def got (r : Out St V V) : V := match r.1 with | .ok v => v | .error _ => .glob "raised"

theorem parts_only {a b c a' b' c' : PStr} (h : 39 ∉ a) (h2 : 39 ∉ b) (h' : 39 ∉ a') (h2' : 39 ∉ b')
    (e : a ++ [39] ++ b ++ [39] ++ c = a' ++ [39] ++ b' ++ [39] ++ c') : a = a' ∧ b = b' ∧ c = c' := by
  have one : ∀ {x y u v : PStr}, 39 ∉ x → 39 ∉ u → x ++ 39 :: y = u ++ 39 :: v → x = u ∧ y = v := by
    intro x
    induction x with
    | nil => intro y u v _ hu e; cases u with
      | nil => simpa using e
      | cons p u => simp at e; simp [← e.1] at hu
    | cons p x ih => intro y u v hx hu e; cases u with
      | nil => simp at e; simp [e.1] at hx
      | cons q u =>
        simp only [List.cons_append, List.cons.injEq] at e
        obtain ⟨r1, r2⟩ := ih (fun m => hx (List.mem_cons_of_mem _ m)) (fun m => hu (List.mem_cons_of_mem _ m)) e.2
        exact ⟨by rw [e.1, r1], r2⟩
  simp only [List.append_assoc, List.singleton_append] at e
  obtain ⟨r1, r2⟩ := one h h' e
  obtain ⟨r3, r4⟩ := one h2 h2' r2
  exact ⟨r1, r3, r4⟩

/-- `RFC'en'a'b`, a text with one `'`, and `''x` -/
theorem de_at {f : V → JM St V V} (h : Decode2231Law f) :
    got (f (.str (cs "u'en'a'b")) noS) = .list (.chain [.str (cs "u"), .str (cs "en"), .str (cs "a'b")]) ∧
    got (f (.str (cs "it's")) noS) = .tup (.chain [.none, .none, .str (cs "it's")]) ∧
    got (f (.str (cs "''x")) noS) = .list (.chain [.str [], .str [], .str (cs "x")]) := by
  refine ⟨?_, ?_, ?_⟩
  · rcases h (cs "u'en'a'b") noS with ⟨a, _⟩ | ⟨a, b, c, h1, h2, e, r⟩
    · exact absurd a (by decide)
    · obtain ⟨rfl, rfl, rfl⟩ := parts_only (a := cs "u") (b := cs "en") (c := cs "a'b") (by decide) (by decide) h1 h2 (by rw [← e]; decide)
      rw [r]; rfl
  · rcases h (cs "it's") noS with ⟨_, r⟩ | ⟨a, b, c, h1, h2, e, r⟩
    · rw [r]; rfl
    · have := congrArg (List.count 39) e
      simp only [List.count_append] at this
      rw [show (cs "it's").count 39 = 1 by decide] at this; simp at this; omega
  · rcases h (cs "''x") noS with ⟨a, _⟩ | ⟨a, b, c, h1, h2, e, r⟩
    · exact absurd a (by decide)
    · obtain ⟨rfl, rfl, rfl⟩ := parts_only (a := []) (b := []) (c := cs "x") (by decide) (by decide) h1 h2 (by rw [← e]; decide)
      rw [r]; rfl

def with2 (o : Op → List V → Option (JM St V V)) (p : String → List V → Option (JM St V V)) : XWorld St V :=
  { mW with op := fun a l => (o a l).getD (mW.op a l), prim := fun a l => (p a l).getD (mW.prim a l) }
/-- All `'` split; the split is from the right; `<= 1` in place of `<= 2`; the empty charset makes it a text without one -/
theorem decode_wrong :
    ¬Decode2231Law (dec2231P (with2 (fun o l => match o, l with | .meth "split", [.str t, _, _] => some (pure (strV (splitCh 39 t))) | _, _ => none) fun _ _ => none)) ∧
    ¬Decode2231Law (dec2231P (with2 (fun o l => match o, l with | .meth "split", [.str t, _, _] => some (pure (strV ((splitN 39 2 t.reverse).reverse.map List.reverse))) | _, _ => none) fun _ _ => none)) ∧
    ¬Decode2231Law (dec2231P (with2 (fun _ _ => none) fun n l => match n, l with | "<=", [.int a, .int b] => some (pure (.bool (decide (a < b)))) | _, _ => none)) ∧
    ¬Decode2231Law (fun v s => match v with | .str (39 :: _) => (.ok (.tup (.chain [.none, .none, v])), s) | _ => dec2231P mW v s) :=
  ⟨fun h => no (de_at h).1, fun h => no (de_at h).1, fun h => no (de_at h).2.1, fun h => no (de_at h).2.2⟩

/-! ### _max_append -/

def linesS (l : List PStr) : St := { tape := [], its := [texts l] }
def after (r : Out St V V) : List V := (r.2.its.getD 0 []) ++ [got r]
theorem lines_only {most : Int} {extra t : PStr} {old a b : List PStr} (h : Appended most extra t old a) (h' : Appended most extra t old b) : a = b := by
  have strips : ∀ {sp ln : PStr}, (∀ c ∈ sp, UnicodeObj.isSpace c = true) → (∀ c r, ln = c :: r → UnicodeObj.isSpace c = false) → Email.lstrip (sp ++ ln) = ln := by
    intro sp ln h1 h2
    unfold Email.lstrip
    rw [List.dropWhile_append_of_pos h1]
    cases ln with
    | nil => rfl
    | cons c r => rw [List.dropWhile_cons, h2 c r rfl]; rfl
  rcases h with ⟨x, l, e, f, rfl⟩ | ⟨n, sp, ln, e, h1, h2, rfl⟩ <;> rcases h' with ⟨x', l', e', f', rfl⟩ | ⟨n', sp', ln', e', h1', h2', rfl⟩
  · obtain ⟨rfl, r⟩ := List.append_inj' (e.symm.trans e') rfl
    simp at r; rw [r]
  · have := n' x l e; omega
  · have := n x' l' e'; omega
  · rw [← strips h1 h2, ← strips h1' h2', ← e, ← e']
theorem ma_at {f : V × V × V × V → JM St V V} (h : MaxAppendLaw f) {old new : List PStr} {most : Int} {extra t : PStr} (e : Appended most extra t old new) :
    after (f (.it 0, .str t, .int most, .str extra) (linesS old)) = texts new ++ [.none] := by
  obtain ⟨n, a, b⟩ := (h 0 old most extra (linesS old) rfl).1 t
  rw [b, lines_only a e]; rfl

/-- It fits exactly and the blank stays; `extra` is not counted; a new line has no blank before it; the first line -/
theorem ma_cases {f : V × V × V × V → JM St V V} (h : MaxAppendLaw f) :
    after (f (.it 0, .str (cs " b"), .int 3, .str []) (linesS [cs "a"])) = texts [cs "a b"] ++ [.none] ∧
    after (f (.it 0, .str (cs "b"), .int 2, .str (cs "--")) (linesS [cs "a"])) = texts [cs "a--b"] ++ [.none] ∧
    after (f (.it 0, .str (cs " b "), .int 3, .str []) (linesS [cs "a"])) = texts [cs "a", cs "b "] ++ [.none] ∧
    after (f (.it 0, .str (cs " b"), .int 9, .str (cs "-")) (linesS [])) = texts [cs "b"] ++ [.none] := by
  refine ⟨ma_at h (.inl ⟨[], cs "a", rfl, by decide, rfl⟩), ma_at h (.inl ⟨[], cs "a", rfl, by decide, rfl⟩),
    ma_at h (.inr ⟨fun x l e => ?_, [32], cs "b ", rfl, by decide, ?_, rfl⟩), ma_at h (.inr ⟨fun x l e => by simp at e, [32], cs "b", rfl, by decide, ?_, rfl⟩)⟩
  · obtain ⟨_, r⟩ := List.append_inj' (s₁ := []) (t₁ := [cs "a"]) e rfl
    simp at r; rw [← r]; decide
  · intro c r e; cases e; decide
  · intro c r e; cases e; decide

/-- `<` in place of `<=`; `extra` is counted; the line keeps the blank; `strip` in place of `lstrip`; `extra` after the piece -/
theorem max_wrong :
    ¬MaxAppendLaw (maxAppendP (with2 (fun _ _ => none) fun n l => match n, l with | "<=", [.int a, .int b] => some (pure (.bool (decide (a < b)))) | _, _ => none)) ∧
    ¬MaxAppendLaw (fun a => match a with | (l, s, .int m, .str e) => maxAppendP mW (l, s, .int (m - e.length), .str e) | a => maxAppendP mW a) ∧
    ¬MaxAppendLaw (maxAppendP (with2 (fun o l => match o, l with | .meth "lstrip", [v] => some (pure v) | _, _ => none) fun _ _ => none)) ∧
    ¬MaxAppendLaw (maxAppendP (with2 (fun o l => match o, l with | .meth "lstrip", [.str t] => some (pure (.str (Email.strip t))) | _, _ => none) fun _ _ => none)) ∧
    ¬MaxAppendLaw (maxAppendP (with2 (fun o l => match o, l with | .add, [.str a, .str b] => some (pure (.str (b ++ a))) | _, _ => none) fun _ _ => none)) :=
  ⟨fun h => no (ma_cases h).1, fun h => no (ma_cases h).2.1, fun h => no (ma_cases h).2.2.1, fun h => no (ma_cases h).2.2.1, fun h => no (ma_cases h).2.1⟩
end PyLean.TextLibs.Rt.Mail

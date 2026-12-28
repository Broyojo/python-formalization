import PyLean.CoreLibs.ValMod.GnVal

/-!
`Generator._handle_text` and `BytesGenerator._handle_text` on actual payloads: Lib/email/generator.py:245-264, 446-456, with `_write_lines` of both, lines 151-160
-/

set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.ValMod.Gn

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (raise cs bind_run pure_run raise_run tryX)
open Csv (escB back8 low8)
open Hd (self' joinT)
open Hl (Ends cut)

/-! ### _write_lines -/

/-- What `write` does with a text: `StringIO` takes it, and the BytesGenerator encodes it with ascii and surrogateescape. -/
structure Wr where
  nl : T
  bin : Bool
def Wr.ok (w : Wr) (c : Nat) : Bool := !w.bin || back8 c
def Wr.low (w : Wr) (c : Nat) : Nat := if w.bin = true then low8 c else c
def Wr.err (_ : Wr) (t : T) : V := match escB t with | .error e => e | .ok _ => .none
def Wr.put (w : Wr) (t : T) : M T V V := fun s => if t.all w.ok = true then (.ok .none, s ++ t.map w.low) else (.error (w.err t), s)
def Bwl (w : Wr) : World T V := { vW (fun _ _ => none) cmps with
  call := fun n a => match n, a with
    | "NLCRE.split(_)", [.str t] => pure (.lst ((cut t).map .str))
    | "_[:_]", [.lst l, .int (-1)] => pure (.lst l.dropLast)
    | "_[_]", [.lst l, .int (-1)] => pure (l.getLastD .none)
    | "_.write(_)", [.name "self", .str t] => w.put t
    | _, _ => unmodelled
  attr := fun n _ => if n = "_NL" then pure (.str w.nl) else unmodelled }
def linesF (w : Wr) (t s : T) : Except V Unit × T := runG (writeLines (gW (Bwl w)) (t.length + 2) (self', .str t)) s
def isEnd (c : Nat) : Bool := c == 10 || c == 13
def res : Option V → Except V Unit | some x => .error x | none => .ok ()
/-- What is written for the text, and the exception: the text with `nl` for every line end; or, if a line has a character that is no byte, all before the first such line and the exception for that line. -/
def Lines (w : Wr) (t o : T) (x : Option V) : Prop :=
  ((∀ c ∈ t, w.ok c = true) ∧ x = none ∧ ∃ u, Ends w.nl t u ∧ o = u.map w.low) ∨
  ∃ a l b u, t = a ++ l ++ b ∧ (∀ c ∈ a, w.ok c = true) ∧ (∀ c ∈ l, isEnd c = false) ∧ (∃ c ∈ l, w.ok c = false) ∧ (∀ c, a.getLast? = some c → isEnd c = true) ∧ (∀ c, b.head? = some c → isEnd c = true) ∧
    Ends w.nl a u ∧ o = u.map w.low ∧ x = some (w.err l)
def LinesLaw (f : Wr → T → T → Except V Unit × T) : Prop := ∀ w t s, (∀ c ∈ w.nl, c < 128) → ∃ o x, Lines w t o x ∧ f w t s = (res x, s ++ o)

def runL (w : Wr) : List T → T → Except V Unit × T
  | [], s => (.ok (), s)
  | [l], s => if l.all w.ok = true then (.ok (), s ++ l.map w.low) else (.error (w.err l), s)
  | l :: r, s => if l.all w.ok = true then runL w r (s ++ l.map w.low ++ w.nl) else (.error (w.err l), s)
theorem line_split (nl : T) (t : T) : ((∀ c ∈ t, isEnd c = false) ∧ cut t = [t] ∧ Ends nl t t) ∨
    ∃ l e r, t = l ++ (e ++ r) ∧ (∀ c ∈ l, isEnd c = false) ∧ (∀ c ∈ e, isEnd c = true) ∧ e ≠ [] ∧ cut t = l :: cut r ∧ ∀ a b o, r = a ++ b → Ends nl a o → (a = [] → e = [13] → b.head? ≠ some 10) → Ends nl (l ++ (e ++ a)) (l ++ (nl ++ o)) := by
  fun_induction cut t with
  | case1 => exact .inl ⟨by simp, rfl, .nil⟩
  | case2 r ih => exact .inr ⟨[], [13, 10], r, rfl, by simp, by simp [isEnd], by simp, rfl, fun a b o _ h _ => .crlf h⟩
  | case3 c r h1 h2 ih =>
    refine .inr ⟨[], [c], r, rfl, by simp, by simp [isEnd]; exact h2, by simp, rfl, fun a b o hr h h3 => ?_⟩
    rcases h2 with rfl | rfl
    · exact .lf h
    · refine .cr ?_ h
      cases a with
      | nil => simp
      | cons x a => subst hr; intro h4; simp at h4; subst h4; exact h1 _ rfl rfl
  | case4 c r h1 h2 ih =>
    have h2' : c ≠ 10 ∧ c ≠ 13 := by omega
    have he : isEnd c = false := by simp [isEnd, h2']
    rcases ih with ⟨a, b, d⟩ | ⟨l, e, r', rfl, a, b, b2, d, f⟩
    · exact .inl ⟨by simpa [he] using a, by rw [b]; rfl, .other h2' d⟩
    · exact .inr ⟨c :: l, e, r', rfl, by simpa [he] using a, b, b2, by rw [d]; rfl, fun x y o h3 h4 h5 => .other h2' (f x y o h3 h4 h5)⟩
theorem glast (l : T) {r : T} (h : r ≠ []) : (l ++ r).getLast? = r.getLast? := by
  rw [List.getLast?_append]; cases hr : r.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.1 hr) h
  | some x => rfl
theorem runL_lines (w : Wr) (hw : ∀ c ∈ w.nl, c < 128) : ∀ (n : Nat) (t s : T), t.length < n → ∃ o x, Lines w t o x ∧ runL w (cut t) s = (res x, s ++ o)
  | 0, _, _, h => by cases h
  | n + 1, t, s, hn => by
    have okE : ∀ c, isEnd c = true → w.ok c = true := by
      intro c hc; unfold Wr.ok back8; simp [isEnd] at hc; rcases hc with rfl | rfl <;> simp
    have lowN : w.nl.map w.low = w.nl := by
      refine (List.map_congr_left (g := id) fun x hx => ?_).trans (List.map_id _)
      unfold Wr.low low8; rw [if_pos (hw x hx)]; simp
    have bad : ∀ {l : T}, ¬l.all w.ok = true → ∃ c ∈ l, w.ok c = false := by
      intro l h; simpa using h
    rcases line_split w.nl t with ⟨a, b, d⟩ | ⟨l, e, r, rfl, a, b, b2, d, f⟩
    · rw [b]
      by_cases h : t.all w.ok = true
      · exact ⟨_, _, .inl ⟨by simpa using h, rfl, t, d, rfl⟩, by unfold runL; rw [if_pos h]; rfl⟩
      · exact ⟨_, _, .inr ⟨[], t, [], [], by simp, by simp, a, bad h, by simp, by simp, .nil, rfl, rfl⟩, by unfold runL; rw [if_neg h]; simp [res]⟩
    · rw [d]
      have hr : runL w (l :: cut r) s = if l.all w.ok = true then runL w (cut r) (s ++ l.map w.low ++ w.nl) else (.error (w.err l), s) := by
        cases h : cut r with
        | nil => exact absurd h (Hl.cut_ne r)
        | cons x y => rfl
      rw [hr]
      by_cases h : l.all w.ok = true
      · rw [if_pos h]
        have h' : ∀ c ∈ l, w.ok c = true := by simpa using h
        have hl : r.length < n := by have := List.length_pos_iff.2 b2; simp at hn; omega
        obtain ⟨o, x, h1, h2⟩ := runL_lines w hw n r (s ++ l.map w.low ++ w.nl) hl
        refine ⟨l.map w.low ++ (w.nl ++ o), x, ?_, by rw [h2]; simp⟩
        rcases h1 with ⟨g1, g2, u, g3, g4⟩ | ⟨a', l', b', u, g1, g2, g3, g4, g5, g6, g7, g8, g9⟩
        · refine .inl ⟨?_, g2, _, f r [] u (by simp) g3 (by simp), by simp [g4, lowN]⟩
          intro c hc; simp at hc; rcases hc with hc | hc | hc
          · exact h' c hc
          · exact okE c (b c hc)
          · exact g1 c hc
        · refine .inr ⟨l ++ (e ++ a'), l', b', _, by simp [g1], ?_, g3, g4, ?_, g6, f a' (l' ++ b') u (by simp [g1]) g7 ?_, by simp [g8, lowN], g9⟩
          · intro c hc; simp at hc; rcases hc with hc | hc | hc
            · exact h' c hc
            · exact okE c (b c hc)
            · exact g2 c hc
          · intro c hc
            cases a' with
            | nil =>
              rw [List.append_nil, glast _ b2] at hc
              exact b c (List.mem_of_getLast? hc)
            | cons y a' =>
              rw [glast _ (by simp), glast _ (by simp)] at hc
              exact g5 c hc
          · intro _ _ h10
            obtain ⟨c, hc, _⟩ := g4
            cases l' with
            | nil => cases hc
            | cons y l' => simp at h10; subst h10; exact absurd (g3 10 (by simp)) (by decide)
      · rw [if_neg h]
        exact ⟨[], _, .inr ⟨[], l, e ++ r, [], by simp, by simp, a, bad h, by simp, fun c hc => b c (by cases e with | nil => exact absurd rfl b2 | cons y e => simp at hc; subst hc; simp), .nil, rfl, rfl⟩, by simp [res]⟩
def lineStep (w : Wr) : Unit → V → M T V Unit := fun _ x => do emit (Bwl w) self' x; emitNL (Bwl w) self'
theorem emit_run (w : Wr) (t s : T) : emit (Bwl w) self' (.str t) s = if t.all w.ok = true then (.ok (), s ++ t.map w.low) else (.error (w.err t), s) := by
  unfold emit do_; rw [bind_run, show (Bwl w).call "_.write(_)" [self', .str t] s = w.put t s from rfl]
  unfold Wr.put
  by_cases h : t.all w.ok = true
  · rw [if_pos h, if_pos h]; rfl
  · rw [if_neg h, if_neg h]
theorem nl_ok (w : Wr) (hw : ∀ c ∈ w.nl, c < 128) : w.nl.all w.ok = true ∧ w.nl.map w.low = w.nl := by
  constructor
  · refine List.all_eq_true.2 fun c hc => ?_; unfold Wr.ok back8; simp [hw c hc]
  · refine (List.map_congr_left (g := id) fun x hx => ?_).trans (List.map_id _)
    unfold Wr.low low8; rw [if_pos (hw x hx)]; simp
theorem cut_len (t : T) : (cut t).length ≤ t.length + 1 := by
  fun_induction cut t with
  | case1 => simp
  | case2 r ih => simp; omega
  | case3 c r h1 h2 ih => simp; omega
  | case4 c r h1 h2 ih => cases hq : cut r with
    | nil => simp [TextLibs.Url.consHead]
    | cons a l => rw [hq] at ih; simp [TextLibs.Url.consHead] at ih ⊢; omega
theorem runL_loop (w : Wr) (hw : ∀ c ∈ w.nl, c < 128) : ∀ (l : List T) (hl : l ≠ []) (s : T), (match listF (lineStep w) (l.map V.str).dropLast () s with | (.error e, s) => (.error e, s) | (.ok _, s) => emit (Bwl w) self' (.str (l.getLast hl)) s) = runL w l s
  | [], h, _ => absurd rfl h
  | [x], _, s => by rw [show ([x].map V.str).dropLast = [] from rfl, listF_nil]; exact emit_run w x s
  | x :: y :: r, _, s => by
    have ih := runL_loop w hw (y :: r) (by simp)
    rw [show ((x :: y :: r).map V.str).dropLast = .str x :: ((y :: r).map V.str).dropLast from rfl, listF_cons]
    unfold lineStep
    rw [bind_run, emit_run]
    unfold runL
    by_cases h : x.all w.ok = true
    · rw [if_pos h, if_pos h]; dsimp only
      rw [show emitNL (Bwl w) self' (s ++ x.map w.low) = (.ok (), s ++ x.map w.low ++ w.nl) from ?_]
      · exact ih _
      · unfold emitNL; rw [bind_run, show (Bwl w).attr "_NL" self' (s ++ x.map w.low) = (.ok (.str w.nl), s ++ x.map w.low) from rfl]; dsimp only
        rw [emit_run, if_pos (nl_ok w hw).1, (nl_ok w hw).2]
    · rw [if_neg h, if_neg h]
theorem lines_eq (w : Wr) (hw : ∀ c ∈ w.nl, c < 128) (t s : T) : linesF w t s = if t = [] then (.ok (), s) else runL w (cut t) s := by
  unfold linesF writeLines
  have h0 : ∀ a c, (gW (Bwl w)).truth (.str t) ⟨a, c⟩ = (.ok (!t.isEmpty), ⟨a, c⟩) := fun _ _ => rfl
  by_cases ht : t = []
  · subst ht; unfold runG; dsimp only; rw [bind_run, h0]; rfl
  have hte : (!t.isEmpty) = true := by cases t with | nil => exact absurd rfl ht | cons _ _ => rfl
  rw [if_neg ht]
  have nle := nl_ok w hw
  have hw1 : ∀ a c, (gW (Bwl w)).call "NLCRE.split(_)" [.str t] ⟨a, c⟩ = (.ok (.lst ((cut t).map .str)), ⟨a, c⟩) := fun _ _ => rfl
  have hw2 : ∀ a c, (gW (Bwl w)).call "_[:_]" [.lst ((cut t).map .str), (gW (Bwl w)).int (-1)] ⟨a, c⟩ = (.ok (.lst ((cut t).map .str).dropLast), ⟨a, c⟩) := fun _ _ => rfl
  have hw3 : ∀ a c, idx (gW (Bwl w)) (.lst ((cut t).map .str)) ((gW (Bwl w)).int (-1)) ⟨a, c⟩ = (.ok (.str ((cut t).getLast (Hl.cut_ne t))), ⟨a, c⟩) := fun a c => by
    show ((.ok (((cut t).map V.str).getLastD .none), _) : Except V V × G T) = _
    rw [List.getLastD_eq_getLast?, List.getLast?_map, List.getLast?_eq_some_getLast (Hl.cut_ne t)]; rfl
  have hw4 : ∀ u a c, (gW (Bwl w)).truth (.str u) ⟨a, c⟩ = (.ok (!u.isEmpty), ⟨a, c⟩) := fun _ _ _ => rfl
  obtain ⟨c', loop⟩ := sim_over (Bwl w) (t.length + 2) (.lst ((cut t).map V.str).dropLast) _ rfl (by have := cut_len t; simp; omega) ()
    (body := fun _ line => do emit (gW (Bwl w)) self' line; emitNL (gW (Bwl w)) self') (body' := lineStep w) (fun b x _ => by unfold lineStep emitNL emit do_; sim) s []
  rw [← runL_loop w hw (cut t) (Hl.cut_ne t) s]
  unfold runG; dsimp only
  simp only [bind_run, h0, hte, Bool.true_eq_false, ite_false, hw1, hw2]
  rw [loop]
  rcases listF (lineStep w) ((cut t).map V.str).dropLast () s with ⟨e | u, s2⟩
  · rfl
  · dsimp only
    simp only [hw3, hw4]
    have em : ∀ u c, emit (gW (Bwl w)) self' (.str u) ⟨s2, c⟩ = ((emit (Bwl w) self' (.str u) s2).1, ⟨(emit (Bwl w) self' (.str u) s2).2, c⟩) := by
      intro u c; unfold emit do_; rw [bind_run, bind_run]
      rw [show (gW (Bwl w)).call "_.write(_)" [self', .str u] ⟨s2, c⟩ = (((Bwl w).call "_.write(_)" [self', .str u] s2).1, ⟨((Bwl w).call "_.write(_)" [self', .str u] s2).2, c⟩) from rfl]
      rcases (Bwl w).call "_.write(_)" [self', .str u] s2 with ⟨_ | _, _⟩ <;> rfl
    cases hq : (cut t).getLast (Hl.cut_ne t) with
    | nil => rw [emit_run]; simp [pure_run]
    | cons x r => simp only [List.isEmpty_cons, Bool.not_false, ite_true, bind_run, hw3, hq, em]
theorem linesLaw_proven : LinesLaw linesF := by
  intro w t s hw
  rw [lines_eq w hw]
  by_cases ht : t = []
  · subst ht; exact ⟨[], none, .inl ⟨by simp, rfl, [], .nil, rfl⟩, by simp [res]⟩
  · rw [if_neg ht]; exact runL_lines w hw _ t s (Nat.lt_succ_self _)

/-! ### The text -/

def fromS : T := cs "From "
/-- `fcre.sub('>From ', t)`, `^From ` with MULTILINE: `b` is whether a line starts here. -/
def fcre : Bool → T → T
  | _, [] => []
  | b, c :: r => if b = true ∧ fromS.isPrefixOf (c :: r) = true then 62 :: c :: fcre false r else c :: fcre (c == 10) r
/-- Of the parts between the LFs each that starts with `From ` has a `>` before it, and nothing else is changed. -/
def Quoted (t u : T) : Prop := ∃ l l' : List T, t = joinT [10] l ∧ u = joinT [10] l' ∧ l ≠ [] ∧ (∀ x ∈ l, 10 ∉ x) ∧ l' = l.map fun x => if fromS <+: x then 62 :: x else x
theorem fcre_line : ∀ (x : T), 10 ∉ x → ∀ r, fcre false (x ++ 10 :: r) = x ++ 10 :: fcre true r
  | [], _, r => rfl
  | c :: x, h, r => by
    rw [List.cons_append, fcre, if_neg (by simp), show (c == 10) = false by simp at h ⊢; omega, fcre_line x (by simp at h; exact h.2)]; rfl
theorem fcre_last : ∀ (x : T), 10 ∉ x → fcre false x = x
  | [], _ => rfl
  | c :: x, h => by rw [fcre, if_neg (by simp), show (c == 10) = false by simp at h ⊢; omega, fcre_last x (by simp at h; exact h.2)]
theorem pre_line (x r : T) (h : 10 ∉ x) : fromS.isPrefixOf (x ++ 10 :: r) = true ↔ fromS <+: x := by
  rw [List.isPrefixOf_iff_prefix]
  constructor
  · intro h1
    by_cases hl : fromS.length ≤ x.length
    · exact List.prefix_of_prefix_length_le h1 (List.prefix_append _ _) hl
    · exfalso
      obtain ⟨z, hz⟩ := h1
      have : (x ++ 10 :: r)[x.length]? = some 10 := by simp
      rw [← hz, List.getElem?_append_left (by omega)] at this
      exact absurd (List.mem_of_getElem? this) (by decide)
  · intro h1; exact h1.trans (List.prefix_append _ _)
theorem fcre_joined : ∀ (l : List T), l ≠ [] → (∀ x ∈ l, 10 ∉ x) → fcre true (joinT [10] l) = joinT [10] (l.map fun x => if fromS <+: x then 62 :: x else x)
  | [], h, _ => absurd rfl h
  | [x], _, h => by
    have h1 := h x (by simp)
    show fcre true x = if _ then _ else _
    cases x with
    | nil => rfl
    | cons c x =>
      rw [fcre]
      by_cases h2 : fromS <+: c :: x
      · rw [if_pos ⟨rfl, List.isPrefixOf_iff_prefix.2 h2⟩, if_pos h2, fcre_last x (by simp at h1; exact h1.2)]
      · rw [if_neg (fun h3 => h2 (List.isPrefixOf_iff_prefix.1 h3.2)), if_neg h2, show (c == 10) = false by simp at h1 ⊢; omega, fcre_last x (by simp at h1; exact h1.2)]
  | x :: y :: r, _, h => by
    have h1 := h x (by simp)
    have ih := fcre_joined (y :: r) (by simp) fun z hz => h z (by simp at hz ⊢; exact .inr hz)
    show fcre true (x ++ [10] ++ joinT [10] (y :: r)) = (if _ then _ else _) ++ [10] ++ joinT [10] ((y :: r).map _)
    rw [← ih]
    generalize joinT [10] (y :: r) = z
    rw [List.append_assoc, List.singleton_append]
    cases x with
    | nil => rw [if_neg (by decide)]; show fcre true (10 :: z) = _; rw [fcre, if_neg (by simp [fromS, cs, List.isPrefixOf])]; rfl
    | cons c x =>
      have hx : 10 ∉ x := by simp at h1; exact h1.2
      rw [List.cons_append, fcre]
      have hp := pre_line (c :: x) z h1
      by_cases h2 : fromS <+: c :: x
      · rw [if_pos ⟨rfl, hp.2 h2⟩, if_pos h2, fcre_line x hx]; simp
      · rw [if_neg (fun h3 => h2 (hp.1 h3.2)), if_neg h2, show (c == 10) = false by simp at h1 ⊢; omega, fcre_line x hx]; simp
theorem fields_ex : ∀ t : T, ∃ l : List T, t = joinT [10] l ∧ l ≠ [] ∧ ∀ x ∈ l, 10 ∉ x
  | [] => ⟨[[]], rfl, by simp, by simp⟩
  | c :: t => by
    obtain ⟨l, h1, h2, h3⟩ := fields_ex t
    cases l with
    | nil => exact absurd rfl h2
    | cons x r =>
      by_cases hc : c = 10
      · subst hc; exact ⟨[] :: x :: r, by rw [h1]; rfl, by simp, by intro y hy; rcases List.mem_cons.1 hy with rfl | hy; simp; exact h3 y hy⟩
      · refine ⟨(c :: x) :: r, by rw [h1]; cases r <;> simp [joinT], by simp, ?_⟩
        intro y hy; rcases List.mem_cons.1 hy with rfl | hy
        · have := h3 x (by simp); simp; exact ⟨fun h => hc h.symm, this⟩
        · exact h3 y (by simp [hy])
theorem fcre_ok (t : T) : Quoted t (fcre true t) := by
  have h1 := fields_ex t
  obtain ⟨l, h1, h2, h3⟩ := h1
  exact ⟨l, _, h1, by rw [h1, fcre_joined l h2 h3], h2, h3, rfl⟩

/-- The generator and what the message has beside its payload -/
structure Par where
  w : Wr
  mangle : Bool
  /-- `policy.cte_type == '7bit'` -/
  seven : Bool
  /-- `msg.get_param('charset')`, None if there is none -/
  charset : V
  /-- What a copy of the message has after its transfer encoding was deleted and `set_payload(payload, charset)`: the payload, and the two headers -/
  recode : T → V → Except V (T × V × V)
/-- `payload` is what the message has; `copy` is what the copy has. -/
structure Tx where
  out : T
  payload : V
  copy : Option (T × V × V)
  munge : V
def sur (t : T) : Bool := t.any fun c => decide (0xD800 ≤ c) && decide (c ≤ 0xDFFF)
/-- `get_payload()` of a text with surrogates in a message without a charset: the bytes as ascii, U+FFFD for each other byte -/
def shown (t : T) : T := if t.all back8 = true then t.map fun c => if c < 128 then c else 0xFFFD else t
def noEnc (c : String) : V := .exc "AttributeError" [.str (cs ("'" ++ c ++ "' object has no attribute 'encode'"))]
def clsOf : V → String | .lst _ => "list" | .byt _ => "bytes" | _ => "?"
def txC (p : Par) (n : String) (a : List V) : M Tx V V := match n, a with
  | "_.get_payload()", [.name "msg"] => fun s => (.ok (match s.payload with | .str t => .str (if sur t = true then shown t else t) | v => v), s)
  | "_.get_payload()", [.name "copy"] => fun s => (.ok (match s.copy with | some c => .str c.1 | none => .none), s)
  | "type(_)", [v] => pure (.clo "class" [.str (cs (clsOf v))])
  | "_ % _", [.str t, .tup [.clo "class" [.str c]]] => pure (.str (t.take (t.length - 2) ++ cs "<class '" ++ c ++ cs "'>"))
  | "_ % _", [.str t, .clo "class" [.str c]] => pure (.str (t.take (t.length - 2) ++ cs "<class '" ++ c ++ cs "'>"))
  | "_has_surrogates(_)", [.str t] => pure (.bool (sur t))
  | "_has_surrogates(_)", [v] => raise (noEnc (clsOf v))
  | "_.get_param(_)", [.name "msg", .str _] => pure p.charset
  | "deepcopy(_)", [.name "msg"] => pure (.name "copy")
  | "del _[_]", [.name "copy", .str _] => pure .none
  | "_.set_payload(_, _)", [.name "copy", .str t, c] => fun s => match p.recode t c with | .ok r => (.ok .none, { s with copy := some r }) | .error e => (.error e, s)
  | "_[_]", [.name "copy", .str k] => fun s => (.ok (match s.copy with | some c => if k = cs "content-type" then c.2.2 else c.2.1 | none => .none), s)
  | "fcre.sub(_, _)", [.str _, .str t] => pure (.str (fcre true t))
  | "_._write_lines(_)", [.name "self", .str t] => fun s => match linesF p.w t s.out with | (.ok _, o) => (.ok .none, { s with out := o }) | (.error e, o) => (.error e, { s with out := o })
  | _, _ => unmodelled
def Btx (p : Par) : World Tx V := { vW (fun _ _ => none) cmps with
  call := txC p
  test := fun n a => match n, a with
    | "isinstance(_, str)", [.str _] => pure true
    | "isinstance(_, str)", [_] => pure false
    | "_ == _", [.str _, .str _] => pure p.seven
    | _, _ => unmodelled
  attr := fun n v => match n, v with
    | "_payload", _ => fun s => (.ok s.payload, s)
    | "_mangle_from_", _ => pure (.bool p.mangle)
    | "policy", _ => pure (.name "policy")
    | "cte_type", _ => pure (.str [])
    | _, _ => unmodelled
  setattr := fun n _ v s => if n = "_payload" then (.ok (), { s with payload := v }) else (.ok (), { s with munge := v }) }
/-- `super()._handle_text` is the body of the Generator. -/
def Bbt (p : Par) : World Tx V := { Btx p with call := fun n a => if n = "super(BytesGenerator, _)._handle_text(_)" then (do genText (Btx p) (self', .name "msg"); return .none) else txC p n a }
def textF (p : Par) (v : V) : Except V Unit × Tx := (if p.w.bin = true then bytesText (Bbt p) else genText (Btx p)) (self', .name "msg") ⟨[], v, none, .none⟩
/-- `u` was written: with `>` before each line `From ` if the generator has `mangle_from_`, and with its line ends -/
def Written (p : Par) (u : T) (r : Except V Unit × Tx) : Prop := ∃ v o x, (if p.mangle = true then Quoted u v else v = u) ∧ Lines p.w v o x ∧ r.1 = res x ∧ r.2.out = o
/-- A payload as a text, by what it has -/
def TextLaw (f : Par → V → Except V Unit × Tx) : Prop := ∀ p, (∀ c ∈ p.w.nl, c < 128) →
  (f p .none = (.ok (), ⟨[], .none, none, .none⟩)) ∧
  (∀ v, (∃ l, v = .lst l) ∨ (∃ b, v = .byt b) → f p v = (.error (if p.w.bin = true then noEnc (clsOf v) else .exc "TypeError" [.str (cs "string payload expected: <class '" ++ cs (clsOf v) ++ cs "'>")]), ⟨[], v, none, .none⟩)) ∧
  ∀ t,
    (sur t = false → Written p t (f p (.str t)) ∧ (f p (.str t)).2.payload = .str t ∧ (f p (.str t)).2.munge = .none) ∧
    (sur t = true → p.w.bin = true → p.seven = false → Written p t (f p (.str t)) ∧ (∃ v, (f p (.str t)).2.payload = .str v ∧ if p.mangle = true then Quoted t v else v = t) ∧ (f p (.str t)).2.munge = .none) ∧
    (sur t = true → (p.w.bin = true → p.seven = true) → (f p (.str t)).2.payload = .str t ∧
      if isNoneV p.charset = true then Written p (shown t) (f p (.str t)) ∧ (f p (.str t)).2.munge = .none
      else match p.recode t p.charset with
        | .error e => (f p (.str t)).1 = .error e ∧ (f p (.str t)).2.out = [] ∧ (f p (.str t)).2.munge = .none
        | .ok (u, a, b) => Written p u (f p (.str t)) ∧ (f p (.str t)).2.munge = .tup [a, b])
theorem wl_run (p : Par) (hw : ∀ c ∈ p.w.nl, c < 128) (B : World Tx V) (hB : ∀ t s, B.call "_._write_lines(_)" [self', .str t] s = txC p "_._write_lines(_)" [self', .str t] s) (v : T) (s : Tx) :
    ∃ o x, Lines p.w v o x ∧ do_ B "_._write_lines(_)" [self', .str v] s = (res x, { s with out := s.out ++ o }) := by
  obtain ⟨o, x, h1, h2⟩ := linesLaw_proven p.w v s.out hw
  refine ⟨o, x, h1, ?_⟩
  unfold do_
  rw [bind_run, hB, show txC p "_._write_lines(_)" [self', .str v] s = (match linesF p.w v s.out with | (.ok _, o) => (.ok .none, { s with out := o }) | (.error e, o) => (.error e, { s with out := o })) from rfl, h2]
  cases x <;> rfl
theorem fin_run (p : Par) (hw : ∀ c ∈ p.w.nl, c < 128) (u : T) (s : Tx) : ∃ v o x, (if p.mangle = true then Quoted u v else v = u) ∧ Lines p.w v o x ∧
    (mangled (Btx p) self' (pure (.str u)) >>= fun l => do_ (Btx p) "_._write_lines(_)" [self', l]) s = (res x, { s with out := s.out ++ o }) := by
  have h0 : ∀ s, (Btx p).attr "_mangle_from_" self' s = (.ok (.bool p.mangle), s) := fun _ => rfl
  have h1 : ∀ s, (Btx p).truth (.bool p.mangle) s = (.ok p.mangle, s) := fun _ => rfl
  have h2 : ∀ s, (Btx p).call "fcre.sub(_, _)" [(Btx p).s ">From ", .str u] s = (.ok (.str (fcre true u)), s) := fun _ => rfl
  obtain ⟨o, x, g1, g2⟩ := wl_run p hw (Btx p) (fun _ _ => rfl) (if p.mangle = true then fcre true u else u) s
  refine ⟨_, o, x, ?_, g1, ?_⟩
  · cases p.mangle with
    | true => exact fcre_ok u
    | false => rfl
  · unfold mangled
    cases hm : p.mangle <;> rw [hm] at h0 h1 g2 <;> simp only [Bool.false_eq_true, ite_true, ite_false] at g2 <;>
      simp only [bind_run, h0, h1, h2, pure_run, ite_true, ite_false, Bool.false_eq_true] <;> exact g2
theorem gen_str (p : Par) (hw : ∀ c ∈ p.w.nl, c < 128) (t : T) :
    let r := genText (Btx p) (self', .name "msg") ⟨[], .str t, none, .none⟩
    (sur t = false → Written p t r ∧ r.2.payload = .str t ∧ r.2.munge = .none) ∧
    (sur t = true → r.2.payload = .str t ∧ if isNoneV p.charset = true then Written p (shown t) r ∧ r.2.munge = .none
      else match p.recode t p.charset with
        | .error e => r.1 = .error e ∧ r.2.out = [] ∧ r.2.munge = .none
        | .ok (u, a, b) => Written p u r ∧ r.2.munge = .tup [a, b]) := by
  intro r
  have a1 : (Btx p).call "_.get_payload()" [.name "msg"] ⟨[], .str t, none, .none⟩ = (.ok (.str (if sur t = true then shown t else t)), ⟨[], .str t, none, .none⟩) := rfl
  have a2 : ∀ u, (Btx p).isNone (.str u) = false := fun _ => rfl
  have a3 : ∀ u s, (Btx p).test "isinstance(_, str)" [.str u] s = (.ok true, s) := fun _ _ => rfl
  have a4 : ∀ s, (Btx p).attr "_payload" (.name "msg") s = (.ok s.payload, s) := fun _ => rfl
  have a5 : ∀ u s, asks (Btx p) "_has_surrogates(_)" [.str u] s = (.ok (sur u), s) := fun _ _ => rfl
  constructor
  · intro hs
    obtain ⟨v, o, x, g1, g2, g3⟩ := fin_run p hw t ⟨[], .str t, none, .none⟩
    have hr : r = (res x, ⟨[] ++ o, .str t, none, .none⟩) := by
      show genText _ _ _ = _
      unfold genText; dsimp only
      simp only [bind_run, a1, a2, a3, a4, a5, hs, Bool.false_eq_true, Bool.true_eq_false, ite_false, pure_run]
      rw [bind_run] at g3; exact g3
    exact ⟨⟨v, o, x, g1, g2, by rw [hr], by rw [hr]; rfl⟩, by rw [hr], by rw [hr]⟩
  · intro hs
    have b1 : ∀ s, (Btx p).call "_.get_param(_)" [.name "msg", (Btx p).s "charset"] s = (.ok p.charset, s) := fun _ => rfl
    have b2 : (Btx p).isNone p.charset = isNoneV p.charset := rfl
    cases hc : isNoneV p.charset with
    | true =>
      obtain ⟨v, o, x, g1, g2, g3⟩ := fin_run p hw (shown t) ⟨[], .str t, none, .none⟩
      have hr : r = (res x, ⟨[] ++ o, .str t, none, .none⟩) := by
        show genText _ _ _ = _
        unfold genText recoded; dsimp only
        simp only [bind_run, a1, a2, a3, a4, a5, hs, b1, b2, hc, Bool.false_eq_true, Bool.true_eq_false, ite_false, ite_true, pure_run]
        rw [bind_run] at g3; exact g3
      exact ⟨by rw [hr], ⟨v, o, x, g1, g2, by rw [hr], by rw [hr]; rfl⟩, by rw [hr]⟩
    | false =>
      have c1 : ∀ s, (Btx p).call "deepcopy(_)" [.name "msg"] s = (.ok (.name "copy"), s) := fun _ => rfl
      have c2 : ∀ s, delItem (Btx p) (.name "copy") ((Btx p).s "content-transfer-encoding") s = (.ok (), s) := fun _ => rfl
      have c3 : ∀ s, (Btx p).attr "_payload" (.name "copy") s = (.ok s.payload, s) := fun _ => rfl
      have c4 : ∀ s, (Btx p).call "_.set_payload(_, _)" [.name "copy", .str t, p.charset] s = (match p.recode t p.charset with | .ok r => (.ok .none, { s with copy := some r }) | .error e => (.error e, s)) := fun _ => rfl
      cases hq : p.recode t p.charset with
      | error e =>
        rw [hq] at c4
        have hr : r = (.error e, ⟨[], .str t, none, .none⟩) := by
          show genText _ _ _ = _
          unfold genText recoded do_; dsimp only
          simp only [bind_run, a1, a2, a3, a4, a5, hs, b1, b2, hc, c1, c2, c3, c4, Bool.false_eq_true, Bool.true_eq_false, ite_false, ite_true, pure_run]
        rw [hr]; exact ⟨rfl, rfl, rfl, rfl⟩
      | ok q =>
        obtain ⟨u, a, b⟩ := q
        rw [hq] at c4
        have c5 : ∀ w1 w2 w3, (Btx p).call "_.get_payload()" [.name "copy"] ⟨w1, w2, some (u, a, b), w3⟩ = (.ok (.str u), ⟨w1, w2, some (u, a, b), w3⟩) := fun _ _ _ => rfl
        have c6 : ∀ w1 w2 w3, idx (Btx p) (.name "copy") ((Btx p).s "content-transfer-encoding") ⟨w1, w2, some (u, a, b), w3⟩ = (.ok a, ⟨w1, w2, some (u, a, b), w3⟩) := fun w1 w2 w3 => by
          show ((.ok (if cs "content-transfer-encoding" = cs "content-type" then b else a), _) : Except V V × Tx) = _; rw [if_neg (by decide)]
        have c7 : ∀ w1 w2 w3, idx (Btx p) (.name "copy") ((Btx p).s "content-type") ⟨w1, w2, some (u, a, b), w3⟩ = (.ok b, ⟨w1, w2, some (u, a, b), w3⟩) := fun w1 w2 w3 => by
          show ((.ok (if cs "content-type" = cs "content-type" then b else a), _) : Except V V × Tx) = _; rw [if_pos rfl]
        have c8 : ∀ v s, (Btx p).setattr "_munge_cte" self' v s = (.ok (), { s with munge := v }) := fun _ _ => rfl
        obtain ⟨v, o, x, g1, g2, g3⟩ := fin_run p hw u ⟨[], .str t, some (u, a, b), .tup [a, b]⟩
        have hr : r = (res x, ⟨[] ++ o, .str t, some (u, a, b), .tup [a, b]⟩) := by
          show genText _ _ _ = _
          unfold genText recoded; dsimp only
          rw [bind_run] at g3
          have d4 : ∀ s, do_ (Btx p) "_.set_payload(_, _)" [.name "copy", .str t, p.charset] s = (.ok (), { s with copy := some (u, a, b) }) := fun s => by unfold do_; rw [bind_run, c4]; rfl
          simp only [bind_run, a1, a2, a3, a4, a5, hs, b1, b2, hc, c1, c2, c3, d4, c5, c6, c7, c8, Bool.false_eq_true, Bool.true_eq_false, ite_false, ite_true, pure_run]
          exact g3
        exact ⟨by rw [hr], ⟨v, o, x, g1, g2, by rw [hr], by rw [hr]; rfl⟩, by rw [hr]⟩
theorem textLaw_proven : TextLaw textF := by
  intro p hw
  unfold textF
  cases hb : p.w.bin with
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    refine ⟨rfl, ?_, fun t => ⟨(gen_str p hw t).1, fun _ h => h.elim, fun hs _ => (gen_str p hw t).2 hs⟩⟩
    rintro v (⟨l, rfl⟩ | ⟨b, rfl⟩) <;> rfl
  | true =>
    simp only [ite_true]
    have a4 : ∀ s, (Bbt p).attr "_payload" (.name "msg") s = (.ok s.payload, s) := fun _ => rfl
    have a5 : ∀ u s, asks (Bbt p) "_has_surrogates(_)" [.str u] s = (.ok (sur u), s) := fun _ _ => rfl
    have a6 : ∀ s, (Bbt p).attr "policy" self' s = (.ok (.name "policy"), s) := fun _ => rfl
    have a7 : ∀ s, (Bbt p).attr "cte_type" (.name "policy") s = (.ok (.str []), s) := fun _ => rfl
    have a8 : ∀ s, (Bbt p).test "_ == _" [.str [], (Bbt p).s "7bit"] s = (.ok p.seven, s) := fun _ => rfl
    have a9 : ∀ u, (Bbt p).isNone (.str u) = false := fun _ => rfl
    have sup : ∀ t, (sur t = false ∨ p.seven = true) → bytesText (Bbt p) (self', .name "msg") ⟨[], .str t, none, .none⟩ = genText (Btx p) (self', .name "msg") ⟨[], .str t, none, .none⟩ := by
      intro t h
      have : ∀ s, do_ (Bbt p) "super(BytesGenerator, _)._handle_text(_)" [self', .name "msg"] s = genText (Btx p) (self', .name "msg") s := by
        intro s
        show ((genText (Btx p) (self', .name "msg") >>= fun _ => pure V.none) >>= fun _ => pure ()) s = _
        rw [bind_run, bind_run]; rcases genText (Btx p) (self', .name "msg") s with ⟨_ | _, _⟩ <;> rfl
      unfold bytesText andB; dsimp only
      cases hs : sur t with
      | false => simp only [bind_run, a4, a5, a9, hs, Bool.false_eq_true, ite_false, pure_run, this]
      | true =>
        have h7 : p.seven = true := by rcases h with h | h; (rw [hs] at h; cases h); exact h
        rw [h7] at a8
        simp only [bind_run, a4, a5, a6, a7, a8, a9, hs, Bool.false_eq_true, ite_false, ite_true, pure_run, this, Bool.not_true]
    refine ⟨rfl, ?_, fun t => ⟨fun hs => ?_, fun hs _ h7 => ?_, fun hs h7 => ?_⟩⟩
    · rintro v (⟨l, rfl⟩ | ⟨b, rfl⟩) <;> rfl
    · rw [sup t (.inl hs)]; exact (gen_str p hw t).1 hs
    · have h0 : ∀ s, (Bbt p).attr "_mangle_from_" self' s = (.ok (.bool p.mangle), s) := fun _ => rfl
      have h1 : ∀ s, (Bbt p).truth (.bool p.mangle) s = (.ok p.mangle, s) := fun _ => rfl
      have h2 : ∀ s, (Bbt p).call "fcre.sub(_, _)" [(Bbt p).s ">From ", .str t] s = (.ok (.str (fcre true t)), s) := fun _ => rfl
      have h3 : ∀ v s, (Bbt p).setattr "_payload" (.name "msg") v s = (.ok (), { s with payload := v }) := fun _ _ => rfl
      have hq : if p.mangle = true then Quoted t (if p.mangle = true then fcre true t else t) else (if p.mangle = true then fcre true t else t) = t := by
        cases p.mangle with
        | true => exact fcre_ok t
        | false => rfl
      obtain ⟨o, x, g1, g2⟩ := wl_run p hw (Bbt p) (fun _ _ => rfl) (if p.mangle = true then fcre true t else t) ⟨[], .str (if p.mangle = true then fcre true t else t), none, .none⟩
      have hr : bytesText (Bbt p) (self', .name "msg") ⟨[], .str t, none, .none⟩ = (res x, ⟨[] ++ o, .str (if p.mangle = true then fcre true t else t), none, .none⟩) := by
        unfold bytesText andB; dsimp only
        rw [h7] at a8
        cases hm : p.mangle <;> rw [hm] at h0 h1 g2 <;> simp only [Bool.false_eq_true, ite_true, ite_false] at g2 <;>
          simp only [bind_run, a4, a5, a6, a7, a8, a9, hs, h0, h1, h2, h3, Bool.false_eq_true, ite_false, ite_true, pure_run, Bool.not_false] <;> exact g2
      rw [hr]
      exact ⟨⟨_, o, x, hq, g1, rfl, rfl⟩, ⟨_, rfl, hq⟩, rfl⟩
    · rw [sup t (.inr (h7 trivial))]; exact (gen_str p hw t).2 hs
end PyLean.CoreLibs.ValMod.Gn

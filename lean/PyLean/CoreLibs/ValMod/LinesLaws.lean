import PyLean.CoreLibs.ValMod.Lines

/-! Statements about the names, the lines and the values of headers and about `_write_lines` on actual texts, and wrong functions -/

namespace PyLean.CoreLibs.ValMod.Hl

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (raise cs)
open Wo (joinT)

def nameF (rp : T → T) (t : T) : Except V Unit := (validateName (Wnm rp) (.str t) ()).1
/-- Nothing for a name, a ValueError with the `repr` of any other text -/
def NameLaw (rp : T → T) (f : T → Except V Unit) : Prop := ∀ t, (Named t → f t = .ok ()) ∧ (¬Named t → f t = .error (.exc "ValueError" [.str (cs "Header field name contains invalid characters: " ++ rp t)]))
def fetchF (fac : V → V → Except V V) (name v : V) : Except V V := (newFetch (Wfe fac) (.name "self", name, v) ()).1
/-- The value without any CR or LF goes to the factory; an object with an attribute `name` is given as it is. -/
def FetchLaw (f : (V → V → Except V V) → V → V → Except V V) : Prop := ∀ (fac : V → V → Except V V) (name : V),
  (∀ t : T, f fac name (.str t) = fac name (.str (t.filter fun c => c ≠ 10 ∧ c ≠ 13))) ∧ ∀ c l x, look "name" l = some x → f fac name (.obj c l) = .ok (.obj c l)
/-- What is in the file after the call, for a file that has `b` before -/
def writeF (n : Nat) (nl b t : T) : Except V T := match writeLines Wwl n (genV nl, .str t) ⟨[], b⟩ with | (.ok _, s) => .ok s.out | (.error e, _) => .error e
def WriteLaw (f : Nat → T → T → T → Except V T) : Prop := ∀ (nl b t : T) n, t.length + 1 < n → ∃ o, Ends nl t o ∧ f n nl b t = .ok (b ++ o)
def LineValues : Prop :=
  (∀ rp, NameLaw rp (nameF rp)) ∧ (∀ self, SourceLaw fun v => (sourceParse Wsr (self, v) ()).1) ∧
  -- there is only one such value, and only one such text
  (∀ t v v', Bare t v → Bare t v' → v' = v) ∧ FetchLaw fetchF ∧ WriteLaw writeF ∧ ∀ nl t o o', Ends nl t o → Ends nl t o' → o' = o
theorem bare_one {t v : T} (h : Bare t v) : v = ((t.dropWhile isLs).reverse.dropWhile isLe).reverse := by
  obtain ⟨a, b, h0, ha, hb, h1, h2⟩ := h
  have le_ls : ∀ c, isLe c = true → isLs c = true := by intro c hc; simp [isLe, isLs, cs] at *; omega
  cases v with
  | nil =>
    have h3 : t.dropWhile isLs = [] := by
      rw [← List.append_nil t]
      exact (Wo.dropW_split isLs t [] (fun c hc => by
        rw [h0] at hc; rcases List.mem_append.1 hc with h | h
        · exact ha c h
        · exact le_ls c (hb c (by simpa using h))) (by simp)).1
    rw [h3]; rfl
  | cons c r =>
    have h3 : t.dropWhile isLs = (c :: r) ++ b := by rw [h0]; exact (Wo.dropW_split isLs a _ ha (fun d hd => h1 d (by simpa using hd))).1
    have h4 : (b.reverse ++ (c :: r).reverse).dropWhile isLe = (c :: r).reverse := (Wo.dropW_split isLe b.reverse _ (fun d hd => hb d (List.mem_reverse.1 hd)) (fun d hd => h2 d (by rw [List.head?_reverse] at hd; exact hd))).1
    rw [h3, List.reverse_append, h4, List.reverse_reverse]
theorem lineValues_proven : LineValues := by
  refine ⟨fun rp t => ⟨fun h => ?_, fun h => ?_⟩, source_v, fun t v v' h h' => by rw [bare_one h, bare_one h'], fun fac name => fetch_v fac _ name, fun nl b t n hn => ?_, fun nl t o o' h h' => ends_one h h'⟩
  · unfold nameF; rw [(name_v rp t ()).1 h]
  · unfold nameF; rw [(name_v rp t ()).2 h]
  · obtain ⟨o, s', h1, h2, h3⟩ := writeLines_v nl t n hn ⟨[], b⟩
    exact ⟨o, h1, by unfold writeF; rw [h2]; simp only [h3]⟩

/-! ### Wrong functions -/

instance (t : T) : Decidable (Named t) := decidable_of_iff _ (nm_iff t).symm
def nameBad (ok : T → Bool) (t : T) : Except V Unit := if ok t = true then .ok () else .error (.exc "ValueError" [.str (cs "Header field name contains invalid characters: " ++ t)])
theorem name_no (ok : T → Bool) (t : T) (h : ok t ≠ decide (Named t)) : ¬NameLaw id (nameBad ok) := by
  intro hf
  obtain ⟨h1, h2⟩ := hf t
  unfold nameBad at h1 h2
  by_cases hn : Named t
  · have := h1 hn
    cases ho : ok t
    · rw [ho] at this; cases this
    · exact h (by rw [ho]; exact (decide_eq_true hn).symm)
  · have := h2 hn
    cases ho : ok t
    · exact h (by rw [ho]; exact (decide_eq_false hn).symm)
    · rw [ho] at this; cases this
/-- An empty text is let through. -/
theorem name_w1 : ¬NameLaw id (nameBad fun t => t.all isNm) := name_no _ [] (by decide)
/-- Only the first character is looked at. -/
theorem name_w2 : ¬NameLaw id (nameBad fun t => (t.head?.map isNm).getD false) := name_no _ (cs "a b") (by decide)
/-- A colon in the name -/
theorem name_w3 : ¬NameLaw id (nameBad fun t => !t.isEmpty && t.all fun c => decide (33 ≤ c ∧ c ≤ 126)) := name_no _ (cs "a:b") (by decide)
/-- Only letters, digits and the hyphen -/
theorem name_w4 : ¬NameLaw id (nameBad fun t => !t.isEmpty && t.all fun c => decide (48 ≤ c ∧ c ≤ 57 ∨ 65 ≤ c ∧ c ≤ 90 ∨ 97 ≤ c ∧ c ≤ 122 ∨ c = 45)) := name_no _ (cs "X_a") (by decide)

def twoO (r : Except V V) : Option (T × T) := match r with | .ok (.tup [.str a, .str b]) => some (a, b) | _ => none
def srcBad (g : T → List T → T × T) (v : V) : Except V V := match v with
  | .lst (.str l :: ls) => if 58 ∈ l then .ok (.tup [.str (g l (ls.map fun v => match v with | .str t => t | _ => [])).1, .str (g l (ls.map fun v => match v with | .str t => t | _ => [])).2]) else .error (bad "ValueError" "not enough values to unpack (expected 2, got 1)")
  | _ => .error .none
theorem src_no (g : T → List T → T × T) (n r : T) (ls : List T) (hn : 58 ∉ n) (h : twoO (srcBad g (.lst (.str (n ++ 58 :: r) :: ls.map .str))) ≠ some (n, (((r ++ ls.flatten).dropWhile isLs).reverse.dropWhile isLe).reverse)) : ¬SourceLaw (srcBad g) := by
  intro hf
  obtain ⟨v, h1, h2⟩ := (hf _ ls).1 n r rfl hn
  rw [h2] at h
  exact h (by rw [← bare_one h1]; rfl)
def nmOf (l : T) : T := l.takeWhile (· ≠ 58)
def rsOf (l : T) : T := (l.dropWhile (· ≠ 58)).tail
/-- Blanks at the end of the value are taken away too. -/
theorem src_w1 : ¬SourceLaw (srcBad fun l ls => (nmOf l, (((rsOf l ++ ls.flatten).dropWhile isLs).reverse.dropWhile isLs).reverse)) := src_no _ (cs "A") (cs " b \r\n") [] (by decide) (by decide)
/-- Only the first line -/
theorem src_w2 : ¬SourceLaw (srcBad fun l _ => (nmOf l, (((rsOf l).dropWhile isLs).reverse.dropWhile isLe).reverse)) := src_no _ (cs "A") (cs " b\n") [cs " c\n"] (by decide) (by decide)
/-- The line ends inside the value are taken away too. -/
theorem src_w3 : ¬SourceLaw (srcBad fun l ls => (nmOf l, ((rsOf l ++ ls.flatten).dropWhile isLs).filter fun c => !isLe c)) := src_no _ (cs "A") (cs " b\n") [cs " c\n"] (by decide) (by decide)
/-- The name without the blanks after it -/
theorem src_w4 : ¬SourceLaw (srcBad fun l ls => (((nmOf l).reverse.dropWhile isLs).reverse, (((rsOf l ++ ls.flatten).dropWhile isLs).reverse.dropWhile isLe).reverse)) := src_no _ (cs "A ") (cs " b") [] (by decide) (by decide)

def strO (r : Except V V) : Option T := match r with | .ok (.str t) => some t | _ => none
def fetchBad (keep : Bool) (g : T → T) (fac : V → V → Except V V) (name v : V) : Except V V := match v with
  | .str t => fac name (.str (g t))
  | v => if keep = true then .ok v else fac name v
theorem fetch_no (keep : Bool) (g : T → T) (t : T) (h : g t ≠ t.filter fun c => c ≠ 10 ∧ c ≠ 13) : ¬FetchLaw (fetchBad keep g) := by
  intro hf
  have := congrArg strO ((hf (fun _ v => .ok v) .none).1 t)
  exact h (Option.some.inj this)
/-- Only `\r\n` and `\n` are line ends. -/
def noLf : T → T | 13 :: 10 :: r => noLf r | c :: r => if c = 10 then noLf r else c :: noLf r | [] => []
theorem fetch_w1 : ¬FetchLaw (fetchBad true noLf) := fetch_no _ _ [97, 13, 98] (by decide)
/-- A blank for each line end -/
theorem fetch_w2 : ¬FetchLaw (fetchBad true fun t => joinT [32] (cut t)) := fetch_no _ _ [97, 10, 98] (by decide)
/-- Only the line ends at the end -/
theorem fetch_w3 : ¬FetchLaw (fetchBad true fun t => (t.reverse.dropWhile isLe).reverse) := fetch_no _ _ [97, 10, 32, 98] (by decide)
/-- An object with a name goes to the factory too. -/
theorem fetch_w4 : ¬FetchLaw (fetchBad false fun t => t.filter fun c => c ≠ 10 ∧ c ≠ 13) := by
  intro hf
  have := (hf (fun _ _ => .ok (.str [])) .none).2 "H" [("name", .none)] .none rfl
  cases this

def writeBad (g : T → T → T) (_ : Nat) (nl b t : T) : Except V T := .ok (b ++ g nl t)
theorem write_no (g : T → T → T) (nl t : T) (h : g nl t ≠ joinT nl (cut t)) : ¬WriteLaw (writeBad g) := by
  intro hf
  obtain ⟨o, h1, h2⟩ := hf nl [] t (t.length + 2) (by omega)
  injection h2 with h2
  exact h (by rw [ends_one h1 (cut_ends nl t)]; simpa using h2)
/-- The line ends stay as they are. -/
theorem write_w1 : ¬WriteLaw (writeBad fun _ t => t) := write_no _ [13, 10] [97, 10] (by decide)
/-- Every CR and every LF is replaced, so `\r\n` twice. -/
theorem write_w2 : ¬WriteLaw (writeBad fun nl t => t.flatMap fun c => if c = 10 ∨ c = 13 then nl else [c]) := write_no _ [10] [97, 13, 10] (by decide)
/-- A line end after the last line, also if the text has none -/
theorem write_w3 : ¬WriteLaw (writeBad fun nl t => (cut t).flatMap (· ++ nl)) := write_no _ [10] [97] (by decide)
/-- Only LF is a line end. -/
theorem write_w4 : ¬WriteLaw (writeBad fun nl t => joinT nl (fields 10 t)) := write_no _ [13, 10] [97, 13, 10] (by decide)
end PyLean.CoreLibs.ValMod.Hl

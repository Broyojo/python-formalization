import PyLean.TextLibs.Pyd.Find

/-! Lib/pydoc.py: HTMLRepr and the methods of HTMLDoc that write links, sections and lists (:556-729, 772-789, 1067-1069, 1155-1189), with the laws. The frame is that of Pdb/Out.lean; the other methods of self are calls. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- `(a ++ '%s' ++ b) % v`: a tuple is taken apart -/
def pct (a : String) (v : V) (b : String) : M V := do return .str (cs a ++ ((← pctM strM v) ++ cs b))
def Pct (a : String) (v : V) (b : String) (w : World) (s : S) (y : R V) : Prop := PctAt (fun v K => Str v w s y K) v s y fun t s => y = (.ok (.str (cs a ++ (t ++ cs b))), s)
theorem pct_iff {a v b w s y} : Pct a v b w s y ↔ y = pct a v b w s := by
  unfold pct Pct; rw [bind_run]; exact pctM_iff (f := strM) (F := fun v K => Str v w s y K) (fun _ _ _ h => str_iff h) fun _ _ => Iff.rfl
/-- The answer of a method that gives a text -/
def told (n : String) (a : List V) : M T := do text (← call n a)
def Told (n : String) (a : List V) (w : World) (s : S) (y : R V) (K : T → S → Prop) : Prop := On (w.ask n a s) y fun v s => IsText v s y fun t => K t s
theorem told_iff_ {n a w s} {y : R V} {K : T → S → Prop} {k : T → S → R V} (h : ∀ t s, K t s ↔ y = k t s) : Told n a w s y K ↔ y = Then (told n a w s) k := by
  unfold told; rw [bind_run, ask_run, then_then]; exact on_iff fun _ _ => isText_iff fun _ => h _ _

/-! ### HTMLRepr (:556-596) -/
def htmlReprInit : M V := do
  let _ ← call "Repr.__init__" [me]
  puts [(cs "self.maxlist", .int 20), (cs "self.maxtuple", .int 20), (cs "self.maxdict", .int 10), (cs "self.maxstring", .int 100), (cs "self.maxother", .int 100)]
  return .none
def HtmlReprInitAt (w : World) (s : S) (y : R V) : Prop := On (w.ask "Repr.__init__" [me] s) y fun _ s =>
  y = (.ok .none, s.put [(cs "self.maxlist", .int 20), (cs "self.maxtuple", .int 20), (cs "self.maxdict", .int 10), (cs "self.maxstring", .int 100), (cs "self.maxother", .int 100)])
theorem htmlReprInit_iff {w s y} : HtmlReprInitAt w s y ↔ y = htmlReprInit w s := by unfold htmlReprInit; simp only [bind_run, ask_run]; exact on_iff fun _ _ => Iff.rfl
def escPairs : List V := [st "&", st "&amp;", st "<", st "&lt;", st ">", st "&gt;"]
def escape (t : V) : M V := replaceM t escPairs
/-- &, < and > are replaced in this order. -/
def EscapeAt (t : V) (s : S) (y : R V) : Prop := ReplaceAt y s t [.str (cs "&"), .str (cs "&amp;"), .str (cs "<"), .str (cs "&lt;"), .str (cs ">"), .str (cs "&gt;")]
theorem escape_iff {t w s y} : EscapeAt t s y ↔ y = escape t w s := replace_iff _ _
def htmlRepr (x : V) : M V := call "Repr.repr" [me, x]
/-- `self.escape(cram(stripid(repr(x)), self.n))` -/
def shortRepr (n : String) (x : V) : M V := do
  let t ← reprM x
  let m ← getA (cs n) "HTMLRepr"
  call "self.escape" [← cram (.str (stripT t)) m]
def repr1 (x level : V) : M V := do
  if (← call "hasattr" [← call "type" [x], st "__name__"]).truth = true then
    let n ← asText (← readP (← call "type" [x]) "__name__") "split"
    let name := V.str (cs "repr_" ++ joinC 95 (wordsOf (n.length + 1) n))
    if (← call "hasattr" [me, name]).truth = true then call "call" [← call "getattr" [me, name], x, level] else shortRepr "self.maxother" x
  else shortRepr "self.maxother" x
def ShortRepr (n : String) (x : V) (w : World) (s : S) (y : R V) : Prop := Repr x w s y fun t s => ∀ u, StripT t u → Get s n "HTMLRepr" y fun m => Step (CramAt (.str u) m s) y fun c s => y = w.ask "self.escape" [c] s
theorem shortRepr_iff {n x w s y} : ShortRepr n x w s y ↔ y = shortRepr n x w s := by
  unfold shortRepr ShortRepr; simp only [bind_run, the_iff fun _ => stripT_iff]
  exact repr_iff fun _ _ => get_iff fun _ => step_iff (fun _ => cram_iff) fun _ _ => Iff.rfl
/-- The method `repr_` with the name of the type, whose words are joined by `_`, writes x when there is one; else the repr of x without its id, cut to maxother and escaped. -/
def Repr1At (x level : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "type" [x] s) y fun c s => On (w.ask "hasattr" [c, .str (cs "__name__")] s) y fun b s =>
  (b.truth = true → On (w.ask "type" [x] s) y fun c s => ReadP c "__name__" w s y fun n s => AsText n "split" s y fun n => ∀ ws, Words ws n →
    On (w.ask "hasattr" [me, .str (cs "repr_" ++ joinC 95 ws)] s) y fun h s => (h.truth = true → On (w.ask "getattr" [me, .str (cs "repr_" ++ joinC 95 ws)] s) y fun m s => y = w.ask "call" [m, x, level] s) ∧ (¬h.truth = true → ShortRepr "self.maxother" x w s y)) ∧
  (¬b.truth = true → ShortRepr "self.maxother" x w s y)
theorem repr1_iff {x l w s y} : Repr1At x l w s y ↔ y = repr1 x l w s := by
  unfold repr1 Repr1At; simp only [bind_run, ite_run, ask_run, the_iff (words_iff _ _ (Nat.lt_succ_self _))]
  exact on_iff fun _ _ => on_iff fun _ _ => if_iff (on_iff fun _ _ => readP_iff fun _ _ => asText_iff fun _ => on_iff fun _ _ => if_iff (on_iff fun _ _ => Iff.rfl) shortRepr_iff) shortRepr_iff
/-- `x.__class__.__name__` -/
def classOf (x : V) : M V := if plain x = true then return .str (typeName x) else do readP (← readA x "__class__") "__name__"
def ClassOf (x : V) (w : World) (s : S) (y : R V) (K : V → S → Prop) : Prop := (plain x = true → K (.str (typeName x)) s) ∧ (¬plain x = true → Read x "__class__" w s y fun c s => ReadP c "__name__" w s y K)
theorem classOf_iff {x w s y} {K : V → S → Prop} {k : V → S → R V} (h : ∀ v s, K v s ↔ y = k v s) : ClassOf x w s y K ↔ y = Then (classOf x w s) k := by
  unfold classOf ClassOf; rw [ite_run, then_ite, bind_run, then_then]; exact if_iff (h _ _) (read_iff fun _ _ => readP_iff h)
def reprInstance (x : V) : M V := tryX (shortRepr "self.maxstring" x) ["BaseException"] fun _ => do call "self.escape" [← pct "<" (← classOf x) " instance>"]
/-- Any exception, one of self.escape too, gives the name of the class. -/
def ReprInstanceAt (x : V) (w : World) (s : S) (y : R V) : Prop := Tried (ShortRepr "self.maxstring" x w s) ["BaseException"] y (fun _ s => ClassOf x w s y fun n s => Step (Pct "<" n " instance>" w s) y fun t s => y = w.ask "self.escape" [t] s) fun v s => y = (.ok v, s)
theorem reprInstance_iff {x w s y} : ReprInstanceAt x w s y ↔ y = reprInstance x w s := by
  unfold reprInstance; simp only [try_else, bind_run]
  exact tried_iff (fun _ => shortRepr_iff) (fun _ _ => classOf_iff fun _ _ => step_iff (fun _ => pct_iff) fun _ _ => Iff.rfl) fun _ _ => Iff.rfl

/-- How many characters belong to an escape behind the character c -/
def tailLen (c : Nat) : Nat := if c = 120 ∨ (48 ≤ c ∧ c ≤ 57) then 2 else if c = 117 then 4 else 0
/-- The escapes `\\[\\abfnrtv'"]`, `\\[0-9]..`, `\\x..` and `\\u....` at the start of a text -/
def unit : T → Option (T × T)
  | 92 :: c :: r =>
    if c ∈ [92, 97, 98, 102, 110, 114, 116, 118, 39, 34] then some ([92, c], r)
    else if tailLen c ≠ 0 ∧ (r.take (tailLen c)).length = tailLen c ∧ ¬10 ∈ r.take (tailLen c) then some (92 :: c :: r.take (tailLen c), r.drop (tailLen c)) else none
  | _ => none
/-- `re.sub(..., r'<span class="repr">\1</span>', t)`; open_ says that a run of escapes is not yet closed. -/
def spans : Nat → Bool → T → T
  | 0, _, t => t
  | n + 1, open_, t => match unit t with
    | some (u, r) => (if open_ = true then [] else cs "<span class=\"repr\">") ++ (u ++ spans n true r)
    | none => (if open_ = true then cs "</span>" else []) ++ match t with | [] => [] | c :: r => c :: spans n false r
/-- testrepr without its double backslashes has none left. -/
def raw (test rep : T) : Prop := 92 ∈ test ∧ ¬92 ∈ joinS [] (splitS [92, 92] rep.length rep)
instance (a b) : Decidable (raw a b) := inferInstanceAs (Decidable (_ ∧ _))
def reprString (x : V) : M V := do
  let test ← text (← cram x (← getA (cs "self.maxstring") "HTMLRepr"))
  let rep := UnicodeObj.unicodeRepr test
  if raw test rep then return .str (114 :: rep.head?.toList ++ ((← told "self.escape" [.str test]) ++ rep.head?.toList))
  else do let t ← told "self.escape" [.str rep]; return .str (spans (t.length + 1) false t)
/-- One escape: a letter, quote or backslash; two characters behind a digit or x, four behind u, none of which is a line end -/
def Unit_ (u : T) : Prop := ∃ c r, u = 92 :: c :: r ∧ ((c ∈ [92, 97, 98, 102, 110, 114, 116, 118, 39, 34] ∧ r = []) ∨ (((c = 120 ∨ (48 ≤ c ∧ c ≤ 57)) ∧ r.length = 2 ∨ c = 117 ∧ r.length = 4) ∧ ¬10 ∈ r))
/-- r is t where each longest run of escapes, taken from the left, stands in a span. The list has the escapes and the other characters in order. -/
def Spans : Bool → T → List (Bool × T) → T → Prop
  | o, t, [], r => t = [] ∧ r = (if o = true then cs "</span>" else [])
  | o, t, (true, u) :: l, r => Unit_ u ∧ ∃ t' r', t = u ++ t' ∧ Spans true t' l r' ∧ r = (if o = true then [] else cs "<span class=\"repr\">") ++ (u ++ r')
  | o, t, (false, u) :: l, r => (¬∃ u t', Unit_ u ∧ t = u ++ t') ∧ ∃ c t' r', u = [c] ∧ t = c :: t' ∧ Spans false t' l r' ∧ r = (if o = true then cs "</span>" else []) ++ c :: r'
theorem unit_iff {t u r} : unit t = some (u, r) ↔ Unit_ u ∧ t = u ++ r := by
  constructor
  · intro h; unfold unit at h; split at h
    · rename_i c q
      split at h
      · rename_i hc; cases h; exact ⟨⟨c, [], rfl, .inl ⟨hc, rfl⟩⟩, rfl⟩
      · split at h
        · rename_i hk
          simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
          refine ⟨⟨c, _, rfl, .inr ⟨?_, hk.2.2⟩⟩, by simp⟩
          unfold tailLen at hk ⊢
          by_cases h1 : c = 120 ∨ (48 ≤ c ∧ c ≤ 57)
          · simp only [h1, if_true] at hk ⊢; exact .inl ⟨trivial, hk.2.1⟩
          · simp only [h1, if_false] at hk ⊢
            by_cases h2 : c = 117
            · simp only [h2, if_true] at hk ⊢; exact .inr ⟨trivial, hk.2.1⟩
            · simp only [h2, if_false] at hk; exact absurd rfl hk.1
        · cases h
    · cases h
  · rintro ⟨⟨c, q, rfl, h⟩, rfl⟩
    show unit (92 :: c :: (q ++ r)) = _
    unfold unit; simp only
    rcases h with ⟨hc, rfl⟩ | ⟨h, hn⟩
    · rw [if_pos hc]; rfl
    · have nc : ¬c ∈ [92, 97, 98, 102, 110, 114, 116, 118, 39, 34] := by
        rcases h with ⟨rfl | ⟨h1, h2⟩, _⟩ | ⟨rfl, _⟩
        · decide
        · simp; omega
        · decide
      rw [if_neg nc]
      have k : tailLen c ≠ 0 ∧ q.length = tailLen c := by
        unfold tailLen
        rcases h with ⟨h1, h2⟩ | ⟨rfl, h2⟩
        · rw [if_pos h1]; exact ⟨by decide, h2⟩
        · exact ⟨by decide, h2⟩
      have e1 : (q ++ r).take (tailLen c) = q := by rw [← k.2]; exact List.take_left
      have e2 : (q ++ r).drop (tailLen c) = r := by rw [← k.2]; exact List.drop_left
      rw [e1, e2, if_pos ⟨k.1, k.2, hn⟩]
theorem unit_pos {u} (h : Unit_ u) : 2 ≤ u.length := by obtain ⟨c, r, rfl, _⟩ := h; simp
theorem spans_iff : ∀ (n : Nat) (o : Bool) (t r : T), t.length < n → ((∃ l, Spans o t l r) ↔ r = spans n o t)
  | 0, _, _, _, h => by omega
  | n + 1, o, t, r, h => by
    unfold spans
    cases hu : unit t with
    | some x =>
      obtain ⟨u, t'⟩ := x
      obtain ⟨h1, h2⟩ := unit_iff.1 hu
      have hl : t'.length < n := by have := unit_pos h1; rw [h2, List.length_append] at h; omega
      have ih := fun r => spans_iff n true t' r hl
      constructor
      · rintro ⟨l, hs⟩
        match l with
        | [] => obtain ⟨rfl, _⟩ := hs; cases hu
        | (true, v) :: l =>
          obtain ⟨q1, t2, r2, q2, q3, q4⟩ := hs
          have := unit_iff.2 ⟨q1, q2⟩; rw [hu] at this; cases this
          rw [q4, (ih r2).1 ⟨l, q3⟩]
        | (false, v) :: l => exact absurd ⟨u, t', h1, h2⟩ hs.1
      · intro e
        obtain ⟨l, hl⟩ := (ih _).2 rfl
        exact ⟨(true, u) :: l, h1, t', _, h2, hl, e⟩
    | none =>
      have no : ¬∃ u t', Unit_ u ∧ t = u ++ t' := fun ⟨u, t', q⟩ => by rw [unit_iff.2 q] at hu; cases hu
      cases t with
      | nil =>
        constructor
        · rintro ⟨l, hs⟩
          match l with
          | [] => simpa using hs.2
          | (true, v) :: l => obtain ⟨q1, t2, r2, q2, _⟩ := hs; exact absurd ⟨v, t2, q1, q2⟩ no
          | (false, v) :: l => obtain ⟨_, c, t2, r2, _, q, _⟩ := hs; cases q
        · intro e; exact ⟨[], rfl, by simpa using e⟩
      | cons c t' =>
        have ih := fun r => spans_iff n false t' r (by simpa using h)
        constructor
        · rintro ⟨l, hs⟩
          match l with
          | [] => cases hs.1
          | (true, v) :: l => obtain ⟨q1, t2, r2, q2, _⟩ := hs; exact absurd ⟨v, t2, q1, q2⟩ no
          | (false, v) :: l => obtain ⟨_, c2, t2, r2, _, q, q3, q4⟩ := hs; cases q; rw [q4, (ih r2).1 ⟨l, q3⟩]
        · intro e
          obtain ⟨l, hl⟩ := (ih _).2 rfl
          exact ⟨(false, [c]) :: l, no, c, t', _, rfl, rfl, hl, e⟩
/-- A text with backslashes whose repr has only double ones is written raw, between the quote of the repr; any other one as its repr with the escapes in spans. -/
def ReprStringAt (x : V) (w : World) (s : S) (y : R V) : Prop := Get s "self.maxstring" "HTMLRepr" y fun m => Step (CramAt x m s) y fun c s => IsText c s y fun test =>
  let rep := UnicodeObj.unicodeRepr test
  let Raw : Prop := 92 ∈ test ∧ ∀ ls, Split [92, 92] rep ls → ¬92 ∈ joinS [] ls
  (Raw → Told "self.escape" [.str test] w s y fun t s => ∀ q, q = rep.take 1 → y = (.ok (.str (cs "r" ++ q ++ (t ++ q))), s)) ∧
  (¬Raw → Told "self.escape" [.str rep] w s y fun t s => ∀ r, (∃ l, Spans false t l r) → y = (.ok (.str r), s))
theorem raw_iff {test rep : T} : (92 ∈ test ∧ ∀ ls, Split [92, 92] rep ls → ¬92 ∈ joinS [] ls) ↔ raw test rep := by
  unfold raw; rw [the_iff (splitS_iff (p := [92, 92]) (by decide) _ _ (Nat.le_refl _))]
theorem reprString_iff {x w s y} : ReprStringAt x w s y ↔ y = reprString x w s := by
  unfold reprString ReprStringAt; simp only [bind_run, ite_run, raw_iff, the_iff fun _ => spans_iff _ false _ _ (Nat.lt_succ_self _), forall_eq]
  refine get_iff fun _ => step_iff (fun _ => cram_iff) fun _ _ => isText_iff fun test => if_iff (told_iff_ fun t s => ?_) (told_iff_ fun _ _ => Iff.rfl)
  have : (UnicodeObj.unicodeRepr test).head?.toList = (UnicodeObj.unicodeRepr test).take 1 := by cases UnicodeObj.unicodeRepr test <;> rfl
  rw [this]; exact Iff.rfl
end PyLean.TextLibs.Pdb.Out.Dt.Pd

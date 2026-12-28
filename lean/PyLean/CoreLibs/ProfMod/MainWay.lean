import PyLean.CoreLibs.ProfMod.Main

/-! `main` of Lib/profile.py and Lib/profiling/tracing/__init__.py has its law, the law has one solution, and wrong functions do not have it. -/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PyLean.CoreLibs.ProfMod.M
open PyLean.CoreLibs.PstatsMod

/-! ### The directory -/

theorem base_append {h name : Txt} (hn : 47 ∉ name) (hh : h = [] ∨ h.getLast? = some 47) : basename (h ++ name) = name := by
  unfold basename
  rw [List.reverse_append, List.takeWhile_append_of_pos (by intro a ha; simp at ha ⊢; exact fun h => hn (h ▸ ha))]
  have : (h.reverse).takeWhile (· != 47) = [] := by
    rcases hh with rfl | hh
    · rfl
    · rw [← List.head?_reverse] at hh
      rcases hr : h.reverse with _ | ⟨a, l⟩
      · rfl
      · rw [hr] at hh; cases hh; rfl
  rw [this]; simp
theorem base_split (p : Txt) : ∃ h, p = h ++ basename p ∧ 47 ∉ basename p ∧ (h = [] ∨ h.getLast? = some 47) := by
  obtain ⟨_, _, h1, h2⟩ := strip_law ⟨p, 0, []⟩
  have h2 : p = basename p ∨ ∃ q, p = q ++ 47 :: basename p := h2.imp Eq.symm id
  rcases h2 with h | ⟨q, h⟩
  · exact ⟨[], by simpa using h, h1, .inl rfl⟩
  · exact ⟨q ++ [47], by simpa using h, h1, .inr (by simp)⟩
theorem dirname_head {h name : Txt} (hn : 47 ∉ name) (hh : h = [] ∨ h.getLast? = some 47) :
    dirname (h ++ name) = if h ≠ [] ∧ h ≠ List.replicate h.length 47 then (h.reverse.dropWhile (· == 47)).reverse else h := by
  unfold dirname
  rw [base_append hn hh, show (h ++ name).length - name.length = h.length by simp, List.take_left']; rfl
/-- A text is a part that does not end with a slash, and slashes. -/
theorem slashes (h : Txt) : h = (h.reverse.dropWhile (· == 47)).reverse ++ List.replicate (h.reverse.takeWhile (· == 47)).length 47 := by
  have h1 : h.reverse.takeWhile (· == 47) = List.replicate (h.reverse.takeWhile (· == 47)).length 47 :=
    List.eq_replicate_iff.2 ⟨rfl, fun b hb => by have := List.all_eq_true.1 (List.all_takeWhile (p := (· == 47)) (l := h.reverse)) b hb; simpa using this⟩
  have h2 := List.takeWhile_append_dropWhile (p := (· == 47)) (l := h.reverse)
  have h3 := congrArg List.reverse h2
  rw [List.reverse_append, List.reverse_reverse, h1, List.reverse_replicate] at h3
  exact h3.symm
theorem dir_way (p : Txt) : IsDir (dirname p) p := by
  obtain ⟨h, hp, hn, hh⟩ := base_split p
  have hd := dirname_head hn hh
  rw [← hp] at hd
  rw [hd]
  split
  · next hc =>
    have hs := slashes h
    refine ⟨(h.reverse.takeWhile (· == 47)).length, basename p, by rw [← hs]; exact hp, hn, .inr ⟨?_, ?_, ?_⟩⟩
    · rcases hh with h0 | h0
      · exact absurd h0 hc.1
      · rw [← List.head?_reverse] at h0
        rcases hr : h.reverse with _ | ⟨a, l⟩
        · rw [hr] at h0; cases h0
        · rw [hr] at h0; cases h0; simp
    · intro h0; rw [h0, List.nil_append] at hs
      exact hc.2 (by have := congrArg List.length hs; simp at this; rw [← this] at hs; exact hs)
    · rw [List.getLast?_reverse]
      intro h0
      have := List.head?_dropWhile_not (· == 47) h.reverse
      rw [h0] at this; simp at this
  · next hc =>
    refine ⟨0, basename p, by simpa using hp, hn, .inl ⟨rfl, ?_⟩⟩
    by_cases h0 : h = []
    · rw [h0]; rfl
    · exact Classical.not_not.1 fun h1 => hc ⟨h0, h1⟩
theorem dir_fun {d p : Txt} (h : IsDir d p) : dirname p = d := by
  obtain ⟨n, name, hp, hn, h⟩ := h
  rcases h with ⟨rfl, hd⟩ | ⟨h0, hd, hl⟩
  · rw [hp, show d ++ List.replicate 0 47 = d by simp, dirname_head hn, if_neg fun h => h.2 hd]
    rcases h1 : d.length with _ | k
    · exact .inl (List.length_eq_zero_iff.1 h1)
    · right; rw [hd, h1, List.replicate_succ']; simp
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [hp, dirname_head hn (.inr (by rw [List.replicate_succ', ← List.append_assoc]; simp)), if_pos]
    · rw [List.reverse_append, List.reverse_replicate, List.dropWhile_append_of_pos (by simp)]
      rcases hr : d.reverse with _ | ⟨a, l⟩
      · exact absurd (List.reverse_eq_nil_iff.1 hr) hd
      · rw [← List.head?_reverse, hr] at hl
        rw [List.dropWhile_cons_of_neg (by simpa using hl), ← hr, List.reverse_reverse]
    · refine ⟨by simp [hd], fun h => ?_⟩
      have h1 := (List.eq_replicate_iff.1 h).2
      apply hl
      rcases hr : d.getLast? with _ | a
      · exact absurd (List.getLast?_eq_none_iff.1 hr) hd
      · rw [h1 a (by simp [List.mem_of_getLast? hr])]

/-! ### The parts -/

variable {ω : Type} (W : World ω)
theorem compiled_way (c prog w) : Compiled W c prog w (compiled W c prog w).1 (compiled W c prog w).2 := by
  unfold compiled
  rcases h1 : W.opens prog w with ⟨e | f, v⟩ <;> dsimp only
  · exact .noFile _ _ h1
  · rcases h2 : W.read f v with ⟨e | src, u⟩ <;> dsimp only
    · rcases h3 : W.close f u with ⟨_ | e', x⟩ <;> dsimp only
      · exact .noRead _ _ _ _ _ h1 h2 h3
      · exact .noClose _ _ _ _ _ _ h1 h2 h3
    · rcases h3 : W.compile src prog c u with ⟨r, x⟩; dsimp only
      rcases h4 : W.close f x with ⟨_ | e', y⟩ <;> dsimp only
      · exact .made _ _ _ _ _ _ _ h1 h2 h3 h4
      · exact .noCloseMade _ _ _ _ _ _ _ _ h1 h2 h3 h4
theorem compiled_eq {c prog w r v} (h : Compiled W c prog w r v) : compiled W c prog w = (r, v) := by
  unfold compiled
  cases h with
  | noFile e _ h => rw [h]
  | noRead f v e u _ h h1 h2 => rw [h]; dsimp only; rw [h1]; dsimp only; rw [h2]
  | made f v src u _ x _ h h1 h2 h3 => rw [h]; dsimp only; rw [h1]; dsimp only; rw [h2]; dsimp only; rw [h3]
  | noClose f v e' u e _ h h1 h2 => rw [h]; dsimp only; rw [h1]; dsimp only; rw [h2]
  | noCloseMade f v src u r x e _ h h1 h2 h3 => rw [h]; dsimp only; rw [h1]; dsimp only; rw [h2]; dsimp only; rw [h3]
theorem names_way (c prog new) : Named c prog new (names c prog new) := by
  cases c
  · exact ⟨rfl, rfl, rfl, rfl, (fun h => nomatch h), fun _ => rfl⟩
  · unfold names; rw [if_pos rfl]
    refine ⟨?_, ?_, ?_, ?_, fun _ => ⟨fun k hk => ?_, ?_⟩, fun h => by cases h⟩
    · rw [get_set, if_neg (by decide), get_set, if_neg (by decide), get_set, if_pos rfl]
    · rw [get_set, if_neg (by decide), get_set, if_pos rfl]
    · rw [get_set, if_pos rfl]
    · rw [get_set, if_neg (by decide), get_set, if_neg (by decide), get_set, if_neg (by decide), get_set, if_pos rfl]; rfl
    · simp only [List.mem_cons, not_or] at hk
      rw [get_set, if_neg (Ne.symm hk.2.2.1), get_set, if_neg (Ne.symm hk.2.1), get_set, if_neg (Ne.symm hk.1), get_set, if_neg (Ne.symm hk.2.2.2.1)]
    · rw [keys_set, keys_set, keys_set, keys_set]; rfl
theorem names_fun {c prog new g} (hn : new.keys.Nodup) (h : Named c prog new g) : g = names c prog new := by
  have h' := names_way c prog new
  have hk : g.keys = (names c prog new).keys := by
    cases c
    · rw [h.2.2.2.2.2 rfl, h'.2.2.2.2.2 rfl]
    · rw [(h.2.2.2.2.1 rfl).2, (h'.2.2.2.2.1 rfl).2]
  refine dict_ext ?_ hk fun k => ?_
  · rw [hk]
    cases c
    · show [tx "__spec__", tx "__file__", tx "__name__", tx "__package__"].Nodup; decide
    · unfold names; rw [if_pos rfl]; exact nodup_set (nodup_set (nodup_set (nodup_set hn _ _) _ _) _ _) _ _
  · by_cases h1 : k ∈ [tx "__file__", tx "__name__", tx "__package__", tx "__spec__"]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl | rfl | rfl
      · rw [h.1, h'.1]
      · rw [h.2.1, h'.2.1]
      · rw [h.2.2.1, h'.2.2.1]
      · rw [h.2.2.2.1, h'.2.2.2.1]
    · cases c
      · have none_of : ∀ d : Dict Txt GV, d.keys = [tx "__spec__", tx "__file__", tx "__name__", tx "__package__"] → d.get k = none := by
          intro d hd
          rcases hv : d.get k with _ | v
          · rfl
          · have : k ∈ d.keys := by
              clear hd h h' hk
              induction d with
              | nil => cases hv
              | cons p d ih =>
                by_cases hp : p.1 = k
                · simp [Dict.keys, hp]
                · have : Dict.get d k = some v := by simpa [Dict.get, List.find?_cons, hp] using hv
                  simp only [Dict.keys, List.map_cons, List.mem_cons]; exact .inr (ih this)
            rw [hd] at this; exact absurd (by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
              rcases this with h | h | h | h <;> simp [h]) h1
        rw [none_of g (h.2.2.2.2.2 rfl), none_of _ (h'.2.2.2.2.2 rfl)]
      · rw [(h.2.2.2.2.1 rfl).1 k h1, (h'.2.2.2.2.1 rfl).1 k h1]
theorem globals_way (c prog new) : Globals c prog new (globals c prog new) := ⟨by cases c <;> simp [globals], names_way c prog new⟩
theorem globals_fun {c prog new g} (hn : new.keys.Nodup) (h : Globals c prog new g) : g = globals c prog new := by
  obtain ⟨x, n⟩ := g
  obtain ⟨h1, h2⟩ := h
  dsimp only at h1 h2
  rw [names_fun hn h2]
  cases c <;> cases x <;> simp_all [globals]
theorem prepared_way (c m a s w) : Prepared W c a s w m (prepare W c m a s w).1 (prepare W c m a s w).2.1 (prepare W c m a s w).2.2 := by
  unfold prepare
  cases m
  · rw [if_neg (by simp)]; dsimp only
    have h := compiled_way W c a w
    rcases h1 : compiled W c a w with ⟨e | code, v⟩ <;> rw [h1] at h <;> dsimp only at h ⊢
    · exact .failed _ _ _ (dir_way a) h
    · exact .script _ _ _ _ (dir_way a) h (globals_way ..)
  · rw [if_pos rfl]; exact .module _ rfl
theorem out_way (o w) : OutFile W w o (outFile W o w).1 (outFile W o w).2 := by
  cases o with
  | none => exact .no
  | some f =>
    unfold outFile; dsimp only
    rcases h1 : W.abspath f w with ⟨e | a, v⟩ <;> dsimp only
    · exact .fails _ _ _ h1
    · exact .yes _ _ _ h1
theorem out_eq {o w r v} (h : OutFile W w o r v) : outFile W o w = (r, v) := by
  cases h with
  | no => rfl
  | yes f a _ h => unfold outFile; dsimp only; rw [h]
  | fails f e _ h => unfold outFile; dsimp only; rw [h]
theorem rest_way (c p o s w) : Rest W c p o s w (rest W c p o s w).1 (rest W c p o s w).2.1 (rest W c p o s w).2.2 := by
  unfold rest
  have h := out_way W o.outfile w
  rcases h1 : outFile W o.outfile w with ⟨e | f, v⟩ <;> rw [h1] at h <;> dsimp only at h ⊢
  · exact .noOut _ _ h
  · rcases h2 : s.argv with _ | ⟨a, l⟩ <;> dsimp only
    · have h4 := fun x u h3 => Rest.nothing (W := W) (c := c) (p := p) (o := o) (s := s) (w := w) f v x u h h2 h3
      rcases h3 : W.usage p v with ⟨_ | e, u⟩ <;> exact h4 _ _ h3
    · have h3 := prepared_way W c o.module a s v
      rcases h4 : prepare W c o.module a s v with ⟨e | ⟨code, g⟩, s₁, u⟩ <;> rw [h4] at h3 <;> dsimp only at h3 ⊢
      · exact .notReady _ _ _ _ _ _ _ h h2 h3
      · rcases h5 : W.runctx code g f o.sort s₁ u with ⟨e | _, s', x⟩ <;> dsimp only
        · rcases h6 : W.broken e with _ | n <;> dsimp only
          · exact .raised _ _ _ _ _ _ _ _ _ _ _ h h2 h3 h5 h6
          · exact .pipe _ _ _ _ _ _ _ _ _ _ _ _ h h2 h3 h5 h6
        · exact .ran _ _ _ _ _ _ _ _ _ _ h h2 h3 h5
theorem main_way (c s w) : MainWay W c s w (main W c s w).1 (main W c s w).2.1 (main W c s w).2.2 := by
  unfold main; dsimp only
  rcases h : s.argv with _ | ⟨a, l⟩
  · rw [if_pos (by simp)]
    have h2 := fun x v h1 => MainWay.noArgs (W := W) (c := c) (s := s) (w := w) x v (by simp [h]) h1
    rcases h1 : W.usage (if c then parserC else parserP) w with ⟨_ | e, v⟩ <;> exact h2 _ _ h1
  · by_cases hl : l = []
    · subst hl
      rw [if_pos (by simp)]
      have h2 := fun x v h1 => MainWay.noArgs (W := W) (c := c) (s := s) (w := w) x v (by simp [h]) h1
      rcases h1 : W.usage (if c then parserC else parserP) w with ⟨_ | e, v⟩ <;> exact h2 _ _ h1
    · rw [if_neg (by simpa using hl)]
      simp only [List.drop_succ_cons, List.drop_zero]
      rcases h1 : W.parse (if c then parserC else parserP) l w with ⟨e | ⟨o, args⟩, v⟩ <;> dsimp only
      · exact .noParse _ _ _ _ h hl h1
      · exact .parsed _ _ _ _ _ _ _ _ h hl h1 (rest_way ..)
theorem main_law (c : Bool) : MainLaw c (main · c) := fun ω W s w => main_way W c s w
section
variable {W}
variable (hn : ∀ a b, (W.fromSpec a b).keys.Nodup)
include hn
theorem prepared_eq {c m a s w r s' v} (h : Prepared W c a s w m r s' v) : prepare W c m a s w = (r, (s', v)) := by
  unfold prepare
  cases h with
  | module g h => subst h; rfl
  | failed d e _ h h1 => rw [if_neg (by simp)]; dsimp only; rw [compiled_eq W h1, dir_fun h]
  | script d code _ g h h1 h2 => rw [if_neg (by simp)]; dsimp only; rw [compiled_eq W h1, dir_fun h, globals_fun (hn _ _) h2]
theorem rest_eq {c p o s w r s' v} (h : Rest W c p o s w r s' v) : rest W c p o s w = (r, (s', v)) := by
  unfold rest
  cases h with
  | noOut e _ h => rw [out_eq W h]
  | nothing f v x _ h h1 h2 => rw [out_eq W h]; dsimp only; rw [h1]; dsimp only; rw [h2]; cases x <;> rfl
  | notReady f v a l e _ _ h h1 h2 => rw [out_eq W h]; dsimp only; rw [h1]; dsimp only; rw [prepared_eq hn h2]
  | ran f v a l code g s₁ u _ _ h h1 h2 h3 => rw [out_eq W h]; dsimp only; rw [h1]; dsimp only; rw [prepared_eq hn h2]; dsimp only; rw [h3]
  | pipe f v a l code g s₁ u e n s' _ h h1 h2 h3 h4 => rw [out_eq W h]; dsimp only; rw [h1]; dsimp only; rw [prepared_eq hn h2]; dsimp only; rw [h3]; dsimp only; rw [h4]
  | raised f v a l code g s₁ u e _ _ h h1 h2 h3 h4 => rw [out_eq W h]; dsimp only; rw [h1]; dsimp only; rw [prepared_eq hn h2]; dsimp only; rw [h3]; dsimp only; rw [h4]
theorem main_eq {c s w r s' v} (h : MainWay W c s w r s' v) : main W c s w = (r, (s', v)) := by
  unfold main; dsimp only
  cases h with
  | noArgs x _ h h1 =>
    rw [if_pos (List.drop_eq_nil_of_le h), h1]; cases x <;> rfl
  | noParse a l e _ h hl h1 => rw [h, if_neg (by simpa using hl), List.drop_succ_cons, List.drop_zero, h1]
  | parsed a l o args v _ _ _ h hl h1 h2 => rw [h, if_neg (by simpa using hl), List.drop_succ_cons, List.drop_zero, h1]; exact rest_eq hn h2
end

/-! ### Wrong functions -/

/-- A world that keeps a log. The parser: `-m` first is the module, `-o` first an output file; `usage` raises never; the program with source 1 breaks the pipe. -/
def WM : World Log where
  usage p w := (none, w ++ [p.usage])
  parse p l w := (match l with | [111] :: f :: l => .ok (⟨some f, false, .int 2⟩, l) | [109] :: l => .ok (⟨none, true, .int 2⟩, l) | l => .ok (⟨none, false, .int 2⟩, l), w ++ [tx "parse"])
  abspath f w := (.ok (tx "/" ++ f), w ++ [tx "abs"])
  opens p w := (if p = [] then .error (.ext 1) else .ok 0, w ++ [tx "open" ++ p])
  read f w := (.ok 1, w ++ [tx "read"])
  compile s n b w := (.ok 8, w ++ [tx "compile" ++ n ++ if b then tx "+" else []])
  close f w := (none, w ++ [tx "close"])
  fromSpec a b := [(tx "__name__", .text a), (tx "__doc__", .none), (tx "__spec__", .spec a b)]
  runctx p g o s y w := (if y.path.length = 1 then .error (.ext 5) else .ok (), (y, w ++ [tx "runctx" ++ (if g.which = .module then tx "very" else []) ++ (g.names.keys.map fun k => (k.drop 2).take 1).flatten ++ o.getD (tx "-")]))
  broken e := if e = .ext 5 then some (some 32) else none
theorem nm : ∀ a b, (WM.fromSpec a b).keys.Nodup := fun _ _ => (by decide : [tx "__name__", tx "__doc__", tx "__spec__"].Nodup)
theorem main_one {c} {f} (h : MainLaw c @f) (s w) : f WM s w = main WM c s w := (main_eq nm (h _ WM s w)).symm
section
/-- Without arguments: the parser comes back -/
def wM1 (c : Bool) (s : Sys) (w : ω) : R Parser × (Sys × ω) := if s.argv.drop 1 = [] then (match W.usage (if c then parserC else parserP) w with | (some e, w) => (.error e, (s, w)) | (none, w) => (.ok (if c then parserC else parserP), (s, w))) else main W c s w
/-- `sys.argv` keeps the options -/
def wM2 (c : Bool) (s : Sys) (w : ω) : R Parser × (Sys × ω) := ((main W c s w).1, ({ (main W c s w).2.1 with argv := s.argv }, (main W c s w).2.2))
/-- The name of the output file as it is -/
def wM3 (c : Bool) (s : Sys) (w : ω) : R Parser × (Sys × ω) := main { W with abspath := fun f w => (.ok f, w) } c s w
/-- A broken pipe goes out. -/
def wM4 (c : Bool) (s : Sys) (w : ω) : R Parser × (Sys × ω) := main { W with broken := fun _ => none } c s w
/-- `sys.path` as before -/
def wM5 (c : Bool) (s : Sys) (w : ω) : R Parser × (Sys × ω) := main { W with runctx := fun p g o t y w => W.runctx p g o t { y with path := y.path.drop 1 } w } c s w
/-- The file is not closed. -/
def wM6 (c : Bool) (s : Sys) (w : ω) : R Parser × (Sys × ω) := main { W with close := fun _ w => (none, w) } c s w
/-- `dict(module.__dict__)`: a copy, so that the module in `sys.modules` does not see what the program sets -/
def wM8 (c : Bool) (s : Sys) (w : ω) : R Parser × (Sys × ω) := main { W with runctx := fun p g o t y w => W.runctx p { g with which := .own } o t y w } c s w
/-- `sys.modules['__main__']` stays the old module. -/
def wM9 (c : Bool) (s : Sys) (w : ω) : R Parser × (Sys × ω) := ((main W c s w).1, ({ (main W c s w).2.1 with newMain := s.newMain }, (main W c s w).2.2))
/-- The other module's `main` -/
def wM7 (c : Bool) (s : Sys) (w : ω) : R Parser × (Sys × ω) := main W (!c) s w
end
abbrev ss (l : List String) (path : List Txt := [[]]) : Sys := { argv := l.map tx, path := path }
theorem wM1_no (c : Bool) : ¬MainLaw c (wM1 · c) := fun h => by
  have := main_one h (ss ["p"]) []
  cases c <;> (revert this; decide +kernel)
theorem wM2_no (c : Bool) : ¬MainLaw c (wM2 · c) := fun h => by
  have := main_one h (ss ["p", "m", "x"]) []
  cases c <;> (revert this; decide +kernel)
theorem wM3_no (c : Bool) : ¬MainLaw c (wM3 · c) := fun h => by
  have := main_one h (ss ["p", "o", "f", "x"]) []
  cases c <;> (revert this; decide +kernel)
theorem wM4_no (c : Bool) : ¬MainLaw c (wM4 · c) := fun h => by
  have := main_one h (ss ["p", "a/x"] []) []
  cases c <;> (revert this; decide +kernel)
theorem wM5_no (c : Bool) : ¬MainLaw c (wM5 · c) := fun h => by
  have := main_one h (ss ["p", "a/x"]) []
  cases c <;> (revert this; decide +kernel)
theorem wM6_no (c : Bool) : ¬MainLaw c (wM6 · c) := fun h => by
  have := main_one h (ss ["p", "a/x"]) []
  cases c <;> (revert this; decide +kernel)
theorem wM7_no (c : Bool) : ¬MainLaw c (wM7 · c) := fun h => by
  have := main_one h (ss ["p", "a/x"]) []
  cases c <;> (revert this; decide +kernel)
theorem wM8_no : ¬MainLaw true (wM8 · true) := fun h => absurd (main_one h (ss ["p", "a/x"]) []) (by decide +kernel)
theorem wM9_no : ¬MainLaw true (wM9 · true) := fun h => absurd (main_one h (ss ["p", "a/x"]) []) (by decide +kernel)
end PyLean.CoreLibs.ProfMod.M

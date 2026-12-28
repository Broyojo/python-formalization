import PyLean.CoreLibs.ValMod.CkLaws
import PyLean.CoreLibs.EmailMod.Policy
import PyLean.CoreLibs.EmailMod.Gen

/-! `validate_header_name`, `header_source_parse`, `header_fetch_parse`, `Generator._write_lines` on actual texts: Lib/email/_policybase.py:21-25, 310-320, Lib/email/policy.py:124-135, 157-170, Lib/email/generator.py:151-160 -/

namespace PyLean.CoreLibs.ValMod.Hl

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (raise cs bind_run pure_run raise_run)
open Wo (joinT)

/-! ### The name of a header -/

/-- `[!-9;-~]` -/
def isNm (c : Nat) : Bool := decide (33 ≤ c ∧ c ≤ 126 ∧ c ≠ 58)
/-- `valid_header_name_re.match(t)`: the longest run of such characters, at the end of `t` or before one last line end -/
def nmM (t : T) : V := if t.takeWhile isNm ≠ [] ∧ (t.dropWhile isNm = [] ∨ t.dropWhile isNm = [10]) then .mat t 0 (t.takeWhile isNm).length [] else .none
/-- `rp` is `repr` -/
def Wnm (rp : T → T) : World Unit V := { vW (fun m a => match m, a with | "valid_header_name_re.match(_)", [.str t] => some (pure (nmM t)) | m, a => txt m a) cmps with repr := fun v => match v with | .str t => pure (rp t) | _ => unmodelled }
/-- What the library takes for a name: at least one printable ASCII character, none of them a blank or a colon; and the same with one line end after it -/
def Named (t : T) : Prop := ∃ n e, t = n ++ e ∧ n ≠ [] ∧ (∀ c ∈ n, isNm c = true) ∧ (e = [] ∨ e = [10])
theorem nm_iff (t : T) : Named t ↔ t.takeWhile isNm ≠ [] ∧ (t.dropWhile isNm = [] ∨ t.dropWhile isNm = [10]) := by
  constructor
  · rintro ⟨n, e, rfl, h1, h2, h3⟩
    have := Wo.dropW_split isNm n e h2 (by rcases h3 with rfl | rfl <;> simp [isNm])
    rw [this.1, this.2]; exact ⟨h1, h3⟩
  · rintro ⟨h1, h2⟩
    exact ⟨_, _, (List.takeWhile_append_dropWhile).symm, h1, Wo.takeW_all _ t, h2⟩
theorem name_v (rp : T → T) (t : T) (s : Unit) : (Named t → validateName (Wnm rp) (.str t) s = (.ok (), s)) ∧ (¬Named t → validateName (Wnm rp) (.str t) s = (.error (.exc "ValueError" [.str (cs "Header field name contains invalid characters: " ++ rp t)]), s)) := by
  have a1 : asks (Wnm rp) "valid_header_name_re.match(_)" [.str t] s = (.ok (truthV (nmM t)), s) := rfl
  have a2 : (Wnm rp).repr (.str t) s = (.ok (rp t), s) := rfl
  unfold validateName
  constructor <;> intro h <;> rw [nm_iff] at h <;> rw [bind_run, a1]
  · have : truthV (nmM t) = true := by unfold nmM; rw [ite_eq_left h]; rfl
    dsimp only; rw [this]; rfl
  · have : truthV (nmM t) = false := by unfold nmM; rw [ite_eq_right h]; rfl
    dsimp only; rw [this, ite_eq_left rfl, bind_run, a2]; rfl

/-! ### The lines of a header, as the parser has them -/

def isLs (c : Nat) : Bool := (cs " \t\r\n").contains c
def isLe (c : Nat) : Bool := (cs "\r\n").contains c
def srcT (m : String) (a : List V) : Option (M Unit V V) := match m, a with
  | "_.split(_, _)", [.str t, .str [58], .int 1] => some (pure (.lst (if 58 ∈ t then [.str (t.takeWhile (· ≠ 58)), .str (t.dropWhile (· ≠ 58)).tail] else [.str t])))
  | "_[_:]", [.lst l, .int 1] => some (pure (.lst l.tail))
  | "''.join(_)", [.tup l] => some (match Sm.joinV [] l with | some t => pure (.str t) | none => unmodelled)
  | "_.join(_)", [.str [], .tup l] => some (match Sm.joinV [] l with | some t => pure (.str t) | none => unmodelled)
  | "_.lstrip(_)", [.str t, .str u] => some (pure (.str (t.dropWhile u.contains)))
  | "_.rstrip(_)", [.str t, .str u] => some (pure (.str (t.reverse.dropWhile u.contains).reverse))
  | m, a => txt m a
/-- `a, b = v`: another number of items is a ValueError. -/
def Wsr : World Unit V := { vW srcT cmps with
  pair := fun v => match v with
    | .lst [a, b] => pure (a, b)
    | .lst [] => raise (bad "ValueError" "not enough values to unpack (expected 2, got 0)")
    | .lst [_] => raise (bad "ValueError" "not enough values to unpack (expected 2, got 1)")
    | .lst _ => raise (bad "ValueError" "too many values to unpack (expected 2)")
    | _ => unmodelled }
/-- `v` is what is left of `t` without the blanks, tabs and line ends before it and the line ends after it. -/
def Bare (t v : T) : Prop := ∃ a b, t = a ++ (v ++ b) ∧ (∀ c ∈ a, isLs c = true) ∧ (∀ c ∈ b, isLe c = true) ∧ (∀ c, v.head? = some c → isLs c = false) ∧ ∀ c, v.getLast? = some c → isLe c = false
theorem bare_ex (t : T) : Bare t ((t.dropWhile isLs).reverse.dropWhile isLe).reverse := by
  have h1 : t.takeWhile isLs ++ t.dropWhile isLs = t := List.takeWhile_append_dropWhile
  generalize hu : t.dropWhile isLs = u at h1
  have hh : ∀ c, u.head? = some c → isLs c = false := by rw [← hu]; exact Wo.dropW_head _ t
  have h2 : u.reverse.takeWhile isLe ++ u.reverse.dropWhile isLe = u.reverse := List.takeWhile_append_dropWhile
  have h3 : (u.reverse.dropWhile isLe).reverse ++ (u.reverse.takeWhile isLe).reverse = u := by rw [← List.reverse_append, h2, List.reverse_reverse]
  refine ⟨t.takeWhile isLs, (u.reverse.takeWhile isLe).reverse, by rw [h3, h1], Wo.takeW_all _ t, fun c hc => Wo.takeW_all _ _ c (List.mem_reverse.1 hc), fun c hc => ?_, fun c hc => ?_⟩
  · refine hh c ?_
    rw [← h3]
    cases hq : (u.reverse.dropWhile isLe).reverse with
    | nil => rw [hq] at hc; cases hc
    | cons a l => rw [hq] at hc; exact hc
  · rw [List.getLast?_reverse] at hc
    exact Wo.dropW_head _ _ c hc
/-- The name is the text before the first colon of the first line, the value the rest of all lines, joined, without the blanks and line ends around it. -/
def SourceLaw (f : V → Except V V) : Prop := ∀ (l : T) (ls : List T),
  (∀ n r, l = n ++ 58 :: r → 58 ∉ n → ∃ v, Bare (r ++ ls.flatten) v ∧ f (.lst (.str l :: ls.map .str)) = .ok (.tup [.str n, .str v])) ∧
  (58 ∉ l → f (.lst (.str l :: ls.map .str)) = .error (bad "ValueError" "not enough values to unpack (expected 2, got 1)"))
theorem join_flat (l : List T) : Sm.joinV [] (l.map .str) = some l.flatten := by
  induction l with
  | nil => rfl
  | cons a l ih => cases l with
    | nil => simp [Sm.joinV]
    | cons b l => simp only [List.map_cons] at ih ⊢; simp only [Sm.joinV, ih]; simp
theorem source_v (self : V) : SourceLaw fun v => (sourceParse Wsr (self, v) ()).1 := by
  intro l ls
  have a1 : idx Wsr (.lst (.str l :: ls.map .str)) (Wsr.int 0) () = (.ok (.str l), ()) := by
    rfl
  constructor
  · intro n r hl hn
    have hm : 58 ∈ l := by rw [hl]; simp
    have hs := Wo.dropW_split (· ≠ 58) n (58 :: r) (fun c hc => by simp; rintro rfl; exact hn hc) (by simp)
    refine ⟨_, bare_ex (r ++ ls.flatten), ?_⟩
    have a2 : Wsr.call "_.split(_, _)" [.str l, Wsr.s ":", Wsr.int 1] () = (.ok (.lst [.str n, .str r]), ()) := by
      show ((Except.ok (V.lst (if 58 ∈ l then _ else _)), ()) : R Unit) = _
      rw [ite_eq_left hm, hl, hs.1, hs.2]; rfl
    have a3 : Wsr.pair (.lst [.str n, .str r]) () = (.ok (.str n, .str r), ()) := rfl
    have a4 : Wsr.call "_[_:]" [.lst (.str l :: ls.map .str), Wsr.int 1] () = (.ok (.lst (ls.map .str)), ()) := rfl
    have a5 : Wsr.items (.lst (ls.map .str)) () = (.ok (ls.map .str), ()) := rfl
    have a6 : TextLibs.Op.join Wsr "" (Wsr.tup (.str r :: ls.map .str)) () = (.ok (.str (r ++ ls.flatten)), ()) := by
      show (match Sm.joinV [] ((r :: ls).map .str) with | some t => _ | none => _ : M Unit V V) () = _
      rw [join_flat]; rfl
    show (sourceParse Wsr (self, .lst (.str l :: ls.map .str)) ()).1 = _
    unfold sourceParse
    simp only [bind_run, a1, a2, a3, a4, a5, a6]; rfl
  · intro hn
    have a2 : Wsr.call "_.split(_, _)" [.str l, Wsr.s ":", Wsr.int 1] () = (.ok (.lst [.str l]), ()) := by
      show ((Except.ok (V.lst (if 58 ∈ l then _ else _)), ()) : R Unit) = _
      rw [ite_eq_right hn]
    have a3 : Wsr.pair (.lst [.str l]) () = (.error (bad "ValueError" "not enough values to unpack (expected 2, got 1)"), ()) := rfl
    show (sourceParse Wsr (self, .lst (.str l :: ls.map .str)) ()).1 = _
    unfold sourceParse
    simp only [bind_run, a1, a2, a3]

/-! ### A value that is asked for -/

/-- `linesep_splitter.split(t)`, `\n|\r\n?` -/
def cut : T → List T
  | [] => [[]]
  | 13 :: 10 :: r => [] :: cut r
  | c :: r => if c = 10 ∨ c = 13 then [] :: cut r else TextLibs.Url.consHead c (cut r)
theorem flat_head (c : Nat) (l : List T) : (TextLibs.Url.consHead c l).flatten = c :: l.flatten := by cases l <;> rfl
/-- `fac name value` is `self.header_factory(name, value)`. -/
def Wfe (fac : V → V → Except V V) : World Unit V := vW (fun m a => match m, a with
  | "linesep_splitter.split(_)", [.str t] => some (pure (.lst ((cut t).map .str)))
  | "_.join(_)", [.str [], .lst l] => some (match Sm.joinV [] l with | some t => pure (.str t) | none => unmodelled)
  | "_.header_factory(_, _)", [_, n, v] => some fun s => (fac n v, s)
  | m, a => txt m a) fun m a => match m, a with | "hasattr(_, 'name')", [.obj _ l] => some (look "name" l).isSome | "hasattr(_, 'name')", [.str _] => some false | m, a => cmps m a
theorem cut_flat (t : T) : (cut t).flatten = t.filter fun c => c ≠ 10 ∧ c ≠ 13 := by
  fun_induction cut t with
  | case1 => rfl
  | case2 r ih => simpa using ih
  | case3 c r h1 h2 ih => rcases h2 with rfl | rfl <;> simpa using ih
  | case4 c r h1 h2 ih => rw [flat_head, ih, List.filter_cons_of_pos (by simpa [not_or] using h2)]
theorem fetch_v (fac : V → V → Except V V) (self name : V) :
    (∀ t : T, (newFetch (Wfe fac) (self, name, .str t) ()).1 = fac name (.str (t.filter fun c => c ≠ 10 ∧ c ≠ 13))) ∧ ∀ c l x, look "name" l = some x → (newFetch (Wfe fac) (self, name, .obj c l) ()).1 = .ok (.obj c l) := by
  constructor
  · intro t
    have a1 : (Wfe fac).test "hasattr(_, 'name')" [.str t] () = (.ok false, ()) := rfl
    have a2 : (Wfe fac).call "linesep_splitter.split(_)" [.str t] () = (.ok (.lst ((cut t).map .str)), ()) := rfl
    have a3 : TextLibs.Op.join (Wfe fac) "" (.lst ((cut t).map .str)) () = (.ok (.str (t.filter fun c => c ≠ 10 ∧ c ≠ 13)), ()) := by
      show (match Sm.joinV [] ((cut t).map .str) with | some t => _ | none => _ : M Unit V V) () = _
      rw [join_flat, cut_flat]; rfl
    unfold newFetch
    simp only [bind_run, a1, a2, a3, Bool.false_eq_true, ite_false]; rfl
  · intro c l x h
    have a1 : (Wfe fac).test "hasattr(_, 'name')" [.obj c l] () = (.ok true, ()) := by show ((Except.ok (look "name" l).isSome, ()) : Except V Bool × Unit) = _; rw [h]; rfl
    unfold newFetch
    simp only [bind_run, a1, ite_true, pure_run]

/-! ### The lines that a generator writes -/

/-- `o` is `t` with `nl` in the place of each line end, `\r\n`, `\r` or `\n`. -/
inductive Ends (nl : T) : T → T → Prop
  | nil : Ends nl [] []
  | crlf {r o : T} (h : Ends nl r o) : Ends nl (13 :: 10 :: r) (nl ++ o)
  | cr {r o : T} (h1 : r.head? ≠ some 10) (h : Ends nl r o) : Ends nl (13 :: r) (nl ++ o)
  | lf {r o : T} (h : Ends nl r o) : Ends nl (10 :: r) (nl ++ o)
  | other {c : Nat} {r o : T} (h1 : c ≠ 10 ∧ c ≠ 13) (h : Ends nl r o) : Ends nl (c :: r) (c :: o)
theorem ends_one {nl t o o' : T} (h : Ends nl t o) (h' : Ends nl t o') : o' = o := by
  induction h generalizing o' with
  | nil => cases h'; rfl
  | crlf _ ih => cases h' with
    | crlf h => rw [ih h]
    | cr h1 _ => exact absurd rfl h1
    | other h1 _ => exact absurd rfl h1.2
  | cr h1 _ ih => cases h' with
    | crlf h => exact absurd rfl h1
    | cr _ h => rw [ih h]
    | other h1 _ => exact absurd rfl h1.2
  | lf _ ih => cases h' with
    | lf h => rw [ih h]
    | other h1 _ => exact absurd rfl h1.1
  | other h1 _ ih => cases h' with
    | crlf _ => exact absurd rfl h1.2
    | cr _ _ => exact absurd rfl h1.2
    | lf _ => exact absurd rfl h1.1
    | other _ h => rw [ih h]
theorem cut_ne (t : T) : cut t ≠ [] := by
  fun_induction cut t with
  | case1 => simp
  | case2 => simp
  | case3 => simp
  | case4 c r h1 h2 ih => cases hq : cut r <;> simp [TextLibs.Url.consHead]
theorem join_head (nl : T) (c : Nat) (l : List T) (h : l ≠ []) : joinT nl (TextLibs.Url.consHead c l) = c :: joinT nl l := by
  cases l with
  | nil => exact absurd rfl h
  | cons a l => cases l <;> rfl
theorem cut_ends (nl t : T) : Ends nl t (joinT nl (cut t)) := by
  fun_induction cut t with
  | case1 => exact .nil
  | case2 r ih => rw [Wo.joinW_cons _ _ _ (cut_ne r)]; exact .crlf ih
  | case3 c r h1 h2 ih =>
    rw [Wo.joinW_cons _ _ _ (cut_ne r)]
    rcases h2 with rfl | rfl
    · exact .lf ih
    · refine .cr (fun h => ?_) ih
      cases r with
      | nil => cases h
      | cons d r => injection h with h; subst h; exact h1 r rfl rfl
  | case4 c r h1 h2 ih => rw [join_head _ _ _ (cut_ne r)]; exact .other (by simpa [not_or] using h2) ih
/-- What the file has, and the items that are left -/
structure Wl where
  todo : List V
  out : T
def wlT (m : String) (a : List V) : Option (M Wl V V) := match m, a with
  | "NLCRE.split(_)", [.str t] => some (pure (.lst ((cut t).map .str)))
  | "_[:_]", [.lst l, .int (-1)] => some (pure (.lst l.dropLast))
  | "_[_]", [.lst l, .int (-1)] => some (match l.getLast? with | some v => pure v | none => raise (bad "IndexError" "list index out of range"))
  | "iter(_)", [.lst l] => some fun s => (.ok (.name "it"), { s with todo := l })
  | "_.write(_)", [_, .str t] => some fun s => (.ok .none, { s with out := s.out ++ t })
  | m, a => txt m a
def Wwl : World Wl V := { vW wlT cmps with next := fun _ s => match s.todo with | x :: r => (.ok (some x), { s with todo := r }) | [] => (.ok none, s) }
def genV (nl : T) : V := .obj "Generator" [("_NL", .str nl)]
theorem join_last (nl : T) (l : List T) (h : l ≠ []) : joinT nl l = (l.dropLast.flatMap (· ++ nl)) ++ l.getLast h := by
  induction l with
  | nil => exact absurd rfl h
  | cons a l ih => cases l with
    | nil => rfl
    | cons b l => rw [Wo.joinW_cons _ _ _ (by simp), ih (by simp)]; simp
theorem writeLines_v (nl t : T) (n : Nat) (hn : t.length + 1 < n) (s : Wl) : ∃ o s', Ends nl t o ∧ writeLines Wwl n (genV nl, .str t) s = (.ok (), s') ∧ s'.out = s.out ++ o := by
  refine ⟨_, ?_, cut_ends nl t, ?_⟩
  · exact if t = [] then s else ⟨[], s.out ++ joinT nl (cut t)⟩
  have hlen : ∀ t, (cut t).length ≤ t.length + 1 := by
    intro t
    fun_induction cut t with
    | case1 => simp
    | case2 r ih => simp; omega
    | case3 c r h1 h2 ih => simp; omega
    | case4 c r h1 h2 ih => cases hq : cut r with
      | nil => simp [TextLibs.Url.consHead]
      | cons a l => rw [hq] at ih; simp [TextLibs.Url.consHead] at ih ⊢; omega
  have a1 : ∀ t s, Wwl.truth (.str t) s = (.ok (!t.isEmpty), s) := fun _ _ => rfl
  by_cases ht : t = []
  · subst ht
    rw [ite_eq_left rfl]
    refine ⟨?_, by simp [cut, joinT, TextLibs.Url.joinWith]⟩
    unfold writeLines; simp only [bind_run, a1]; rfl
  · rw [ite_eq_right ht]
    refine ⟨?_, rfl⟩
    have a0 : (!t.isEmpty) = true := by cases t <;> simp at ht ⊢
    have a2 : ∀ s, Wwl.call "NLCRE.split(_)" [.str t] s = (.ok (.lst ((cut t).map .str)), s) := fun _ => rfl
    have a3 : ∀ l s, Wwl.call "_[:_]" [.lst l, Wwl.int (-1)] s = (.ok (.lst l.dropLast), s) := fun _ _ => rfl
    have a4 : ∀ l s, Wwl.call "iter(_)" [.lst l] s = (.ok (.name "it"), { s with todo := l }) := fun _ _ => rfl
    have a5 : ∀ u s, emit Wwl (genV nl) (.str u) s = (.ok (), { s with out := s.out ++ u }) := fun _ _ => rfl
    have a6 : ∀ s, emitNL Wwl (genV nl) s = (.ok (), { s with out := s.out ++ nl }) := fun _ => rfl
    have a7 : ∀ s, idx Wwl (.lst ((cut t).map .str)) (Wwl.int (-1)) s = (.ok (.str ((cut t).getLast (cut_ne t))), s) := fun s => by
      show ((match ((cut t).map V.str).getLast? with | some v => pure v | none => _ : M Wl V V)) s = _
      rw [List.getLast?_map, List.getLast?_eq_some_getLast (cut_ne t)]; rfl
    have loop : ∀ (l : List T) (m : Nat) (g : T), l.length < m → forX Wwl (fun _ line => do emit Wwl (genV nl) line; emitNL Wwl (genV nl)) (.name "it") m () ⟨l.map .str, g⟩ = (.ok (), ⟨[], g ++ l.flatMap (· ++ nl)⟩) := by
      intro l
      induction l with
      | nil => intro m g hm; cases m with
        | zero => simp at hm
        | succ m => unfold forX whileX; simp only [bind_run]; simp [Wwl, pure_run]
      | cons a l ih => intro m g hm; cases m with
        | zero => simp at hm
        | succ m =>
          have := ih m (g ++ a ++ nl) (by simp at hm; omega)
          unfold forX at this ⊢
          unfold whileX
          have hnx : Wwl.next (.name "it") ⟨(a :: l).map .str, g⟩ = (.ok (some (.str a)), ⟨l.map .str, g⟩) := rfl
          simp only [bind_run, hnx, a5, a6, pure_run]
          rw [this]; simp
    have hn' : (cut t).dropLast.length < n := by have := hlen t; simp; omega
    unfold writeLines TextLibs.Op.over
    simp only [bind_run, a1, a0, a2, a3, a4, Bool.true_eq_false, ite_false]
    rw [← List.map_dropLast, loop _ n _ hn']
    simp only [a7, a1, a5]
    rw [join_last nl _ (cut_ne t)]
    cases hq : (cut t).getLast (cut_ne t) with
    | nil => simp [pure_run]
    | cons c r => simp [bind_run, a7, hq, a5]
end PyLean.CoreLibs.ValMod.Hl

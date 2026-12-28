import PyLean.TextLibs.Mb.MhWrong
import PyLean.TextLibs.Mb.KeepRun

/-! Laws of `MH`: `get_sequences` gives back what `set_sequences` was given; `pack` keeps the messages in order and gives them the numbers from 1 on. -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace PyLean.TextLibs.Mb.Mh

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Ta hiding isWs
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)
open PyLean.TextLibs.Taf (catch_)
open PyLean.TextLibs.Mb.Law (bind_of low_of self_run set_run ret_run ite_run catch_ok lift_run)
open PyLean.TextLibs.Mb.Md (pj parts)
open PyLean.CoreLibs.HttpMod (isWs intOfStr intOf digits digitVal)

/-! ### Numbers -/

theorem str_nat (n : Nat) : str n = (Nat.toDigits 10 n).map Char.toNat := by
  unfold str Zf.dec cs; rw [show toString (n : Int) = Nat.repr n from rfl]; unfold Nat.repr; rw [String.toList_ofList]
theorem digits_all (n : Nat) : ∀ c ∈ Nat.toDigits 10 n, c.isDigit = true := fun c h => Nat.isDigit_of_mem_toDigits (b := 10) (n := n) (by decide) (by decide) h
theorem str_chars {n : Nat} {c : Nat} (h : c ∈ str n) : 48 ≤ c ∧ c ≤ 57 := by
  rw [str_nat] at h; obtain ⟨d, m, rfl⟩ := List.mem_map.1 h
  have := digits_all n d m; simp [Char.isDigit] at this
  exact ⟨this.1, this.2⟩
theorem str_ne (n : Nat) : str n ≠ [] := by
  rw [str_nat]; intro h; have := List.map_eq_nil_iff.1 h; exact absurd this Nat.toDigits_ne_nil
theorem digits_go : ∀ (l : T) (b : Bool) (a : Nat), (∀ c ∈ l, 48 ≤ c ∧ c ≤ 57) → (l ≠ [] ∨ b = true) → digits 10 b a l = some (l.foldl (fun a c => a * 10 + (c - 48)) a)
  | [], b, a, _, h => by rcases h with h | h; exact absurd rfl h; subst h; rfl
  | c :: l, b, a, h, _ => by
    have hc := h c List.mem_cons_self
    have v : digitVal c = c - 48 := by unfold digitVal; rw [ite_eq_left hc]
    unfold digits; rw [ite_eq_right (by omega), v, ite_eq_left (by omega), digits_go l true _ (fun x m => h x (List.mem_cons_of_mem _ m)) (.inr rfl)]; rfl
theorem str_value (n : Nat) : (str n).foldl (fun a c => a * 10 + (c - 48)) 0 = n := by
  rw [str_nat, List.foldl_map]
  have := Nat.ofDigitChars_toDigits (b := 10) (n := n) (by decide) (by decide)
  rw [Nat.ofDigitChars_eq_foldl] at this
  refine Eq.trans ?_ this
  congr 1; funext a c; rw [Nat.mul_comm]; rfl
theorem strip_none {p : Nat → Bool} {l : T} (h : ∀ c ∈ l, p c = false) : CoreLibs.HttpMod.stripBy p l = l := by
  have d : ∀ l : T, (∀ c ∈ l, p c = false) → l.dropWhile p = l := by
    intro l; cases l with | nil => intro _; rfl | cons c l => intro h; rw [List.dropWhile_cons, h c List.mem_cons_self]; rfl
  unfold CoreLibs.HttpMod.stripBy; rw [d l h, d _ (fun c m => h c (List.mem_reverse.1 m)), List.reverse_reverse]
/-- The int of the text of a number is the number. -/
theorem int_str {n : Nat} (h : n < 10 ^ 4300) : int_ (str n) = some (n : Int) := by
  have c := fun x => @str_chars n x
  unfold int_ intOfStr; rw [ite_eq_left (by rw [List.all_eq_true]; intro x m; have := c x m; simp; omega)]
  unfold intOf
  have s : CoreLibs.HttpMod.stripBy CoreLibs.HttpMod.asciiWs (str n) = str n := strip_none fun x m => by have := c x m; simp [CoreLibs.HttpMod.asciiWs]; omega
  rw [s]
  have g : CoreLibs.HttpMod.signOf (str n) = (false, str n) := by
    unfold CoreLibs.HttpMod.signOf; split
    · rename_i l e; have := c 43 (e ▸ List.mem_cons_self); omega
    · rename_i l e; have := c 45 (e ▸ List.mem_cons_self); omega
    · rfl
  have q : CoreLibs.HttpMod.noPrefix 10 (str n) = str n := by unfold CoreLibs.HttpMod.noPrefix; split; simp; rfl
  simp only [g, q]
  have len : (str n).length ≤ 4300 := by
    rw [str_nat, List.length_map]; exact (Nat.length_toDigits_le_iff (by decide) (by decide)).2 h
  rw [ite_eq_right (by have := List.length_filter_le (· ≠ 95) (str n); simp at this ⊢; omega), digits_go _ _ _ c (.inl (str_ne n)), str_value]; rfl
theorem digit_true : ∀ c : Nat, 48 ≤ c → c ≤ 57 → UnicodeObj.isDigit c = true := by
  intro c h g
  have : ∀ i : Fin 10, UnicodeObj.isDigit (48 + i.1) = true := by decide +kernel
  have := this ⟨c - 48, by omega⟩; rwa [show 48 + (c - 48) = c by omega] at this
theorem isdig_str (n : Nat) : isdig (str n) = true := by
  have a := str_ne n; have c := fun x => @str_chars n x
  unfold isdig UnicodeObj.unicodeIsDigit UnicodeObj.allShape
  match e : str n with
  | [] => exact absurd e a
  | [x] => have := c x (e ▸ List.mem_cons_self); exact digit_true x this.1 this.2
  | x :: y :: l => exact List.all_eq_true.2 fun z m => by have := c z (e ▸ m); exact digit_true z this.1 this.2
/-! ### The text of a line -/

/-- A row of numbers as it is written -/
def rowText (p : Int × Int) : T := if p.1 = p.2 then str p.1 else str p.1 ++ 45 :: str p.2
theorem pieces_flat : ∀ (rs : List (Int × Int)) (o : Option Int), (pieces o rs).flatten = (match o with | some p => str p | none => []) ++ ((rs.flatMap fun r => 32 :: rowText r) ++ [10])
  | [], o => by cases o <;> simp [pieces]
  | (a, b) :: r, o => by
    unfold pieces; rw [List.flatten_cons, List.flatMap_cons]
    have rt : rowText (a, b) = if a = b then str a else str a ++ 45 :: str b := rfl
    rw [rt]
    have sp : cs " " = [32] := rfl
    by_cases c : a = b
    · subst c; rw [ite_eq_left rfl, pieces_flat r none]; cases o <;> simp [sp]
    · rw [ite_eq_right c, List.flatten_cons, pieces_flat r (some b)]; dsimp only; rw [ite_eq_right c, show cs "-" = [45] from rfl]; cases o <;> simp [sp]
theorem wds_ws {c : Nat} (h : isWs c = true) (r : T) : wds (c :: r) = wds r := by cases r <;> simp [wds, h]
theorem wds_two (x d : Nat) (r : T) : wds (x :: d :: r) = if isWs x = true then wds (d :: r) else match wds (d :: r) with | w :: l => if isWs d = true then [x] :: w :: l else (x :: w) :: l | [] => [[x]] := by
  conv => lhs; unfold wds
  cases wds (d :: r) <;> rfl
theorem wds_word : ∀ (w : T) (c : Nat) (r : T), w ≠ [] → (∀ x ∈ w, isWs x = false) → isWs c = true → wds (w ++ c :: r) = w :: wds r
  | [], _, _, h, _, _ => absurd rfl h
  | [x], c, r, _, h, hc => by
    have hx := h x List.mem_cons_self
    show wds (x :: c :: r) = _
    rw [wds_two, ite_eq_right (by simp [hx]), wds_ws hc]
    cases wds r <;> simp [hc]
  | x :: y :: w, c, r, _, h, hc => by
    have hx := h x List.mem_cons_self
    have ih := wds_word (y :: w) c r (by simp) (fun z m => h z (List.mem_cons_of_mem _ m)) hc
    show wds (x :: (y :: (w ++ c :: r))) = _
    rw [wds_two, ite_eq_right (by simp [hx]), show wds (y :: (w ++ c :: r)) = _ from ih]
    simp [h y (by simp)]
/-- The numbers are none below 0, and none that str and int refuse for its length. -/
def Fits (k : Int) : Prop := ∃ n : Nat, k = n ∧ n < 10 ^ 4300
theorem row_chars {p : Int × Int} (h : Fits p.1) (g : Fits p.2) : rowText p ≠ [] ∧ ∀ c ∈ rowText p, (48 ≤ c ∧ c ≤ 57) ∨ c = 45 := by
  obtain ⟨n, e, _⟩ := h; obtain ⟨m, e', _⟩ := g
  unfold rowText; rw [e, e']; split
  · exact ⟨str_ne n, fun c m => .inl (str_chars m)⟩
  · refine ⟨by simp, fun c q => ?_⟩
    rcases List.mem_append.1 q with q | q; exact .inl (str_chars q)
    rcases List.mem_cons.1 q with q | q; exact .inr q; exact .inl (str_chars q)
theorem row_ws {c : Nat} (h : (48 ≤ c ∧ c ≤ 57) ∨ c = 45) : isWs c = false := by simp [isWs]; omega
theorem wds_rows : ∀ rs : List (Int × Int), (∀ p ∈ rs, Fits p.1 ∧ Fits p.2) → wds ((rs.flatMap fun r => 32 :: rowText r) ++ [10]) = rs.map rowText
  | [], _ => rfl
  | p :: rs, h => by
    obtain ⟨a, b⟩ := h p List.mem_cons_self
    obtain ⟨ne, ch⟩ := row_chars a b
    have ih := wds_rows rs fun q m => h q (List.mem_cons_of_mem _ m)
    rw [List.flatMap_cons, List.cons_append, List.cons_append, wds_ws (by decide), List.append_assoc, List.map_cons]
    cases rs with
    | nil => exact wds_word _ 10 [] ne (fun x m => row_ws (ch x m)) (by decide)
    | cons q rs =>
      rw [List.flatMap_cons, List.cons_append, List.cons_append] at ih ⊢
      rw [wds_word _ 32 _ ne (fun x m => row_ws (ch x m)) (by decide)]; rw [wds_ws (by decide)] at ih; rw [ih]
theorem row_part {p : Int × Int} (h : Fits p.1) (g : Fits p.2) : Part (rowText p) p.1 p.2 := by
  obtain ⟨a, b⟩ := p; obtain ⟨n, e, hn⟩ := h; obtain ⟨m, e', hm⟩ := g
  dsimp only at e e'; subst e e'; unfold rowText; dsimp only
  by_cases c : (n : Int) = m
  · rw [ite_eq_left c]; exact .inl ⟨isdig_str n, int_str hn, c.symm⟩
  · rw [ite_eq_right c]
    refine .inr ⟨?_, str n, str m, rfl, fun x => by have := str_chars x; omega, fun x => by have := str_chars x; omega, int_str hn, int_str hm⟩
    have d : UnicodeObj.isDigit 45 = false := by decide +kernel
    cases e : isdig (str n ++ 45 :: str m) with
    | false => rfl
    | true =>
      unfold isdig UnicodeObj.unicodeIsDigit UnicodeObj.allShape at e
      have q := str_ne n
      split at e
      · rename_i x y; have := congrArg List.length y; simp at this; exact absurd (List.length_eq_zero_iff.1 (by omega)) q
      · simp at e
      · have := List.all_eq_true.1 e 45 (by simp); rw [d] at this; simp at this
/-- What `set_sequences` writes for one sequence with keys -/
def lineOf (p : T × List Int) : T := p.1 ++ 58 :: ((runs (sortS p.2)).flatMap fun r => 32 :: rowText r) ++ [10]
theorem runs_fit {l : List Int} (h : ∀ k ∈ l, Fits k) : ∀ p ∈ runs (sortS l), Fits p.1 ∧ Fits p.2 := by
  obtain ⟨a, _, c⟩ := runs_ok _ (sortS_up l)
  intro p m; have := a p m
  exact ⟨h _ (sortS_mem.1 ((c p.1).2 ⟨p, m, Int.le_refl _, this⟩)), h _ (sortS_mem.1 ((c p.2).2 ⟨p, m, this, Int.le_refl _⟩))⟩
/-- A line that was written is read as the name and those of its keys that are messages. -/
theorem parse_line {all : List Int} {p : T × List Int} (hn : 58 ∉ p.1) (h : ∀ k ∈ p.2, Fits k) : parse all (lineOf p) = some (p.1, (sortS p.2).filter (· ∈ all)) := by
  have fit := runs_fit h
  obtain ⟨_, _, mem⟩ := runs_ok _ (sortS_up p.2)
  refine (parse_iff _ _ _ _).2 ⟨((runs (sortS p.2)).flatMap fun r => 32 :: rowText r) ++ [10], by unfold lineOf; simp, hn, fun m => ?_, fun w m => ?_, (sortS_up _).filter _, fun k => ?_⟩
  · rcases List.mem_append.1 m with m | m
    · obtain ⟨r, q, m⟩ := List.mem_flatMap.1 m
      rcases List.mem_cons.1 m with m | m; simp at m; have := (row_chars (fit r q).1 (fit r q).2).2 _ m; omega
    · simp at m
  · rw [wds_rows _ fit] at m; obtain ⟨r, q, rfl⟩ := List.mem_map.1 m; exact ⟨_, _, row_part (fit r q).1 (fit r q).2⟩
  · rw [wds_rows _ fit, List.mem_filter, mem, and_comm]; simp only [decide_eq_true_eq]
    refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨r, q, x⟩; exact ⟨_, List.mem_map_of_mem q, _, _, row_part (fit r q).1 (fit r q).2, x⟩
    · rintro ⟨w, m, a, b, x, y⟩; obtain ⟨r, q, rfl⟩ := List.mem_map.1 m
      obtain ⟨rfl, rfl⟩ := part_one x (row_part (fit r q).1 (fit r q).2); exact ⟨r, q, y⟩
/-- The lines of a text, each with its line end -/
def linesOf : T → List T
  | [] => []
  | c :: r => if c = 10 then [10] :: linesOf r else match linesOf r with | l :: m => (c :: l) :: m | [] => [[c]]
theorem linesOf_line : ∀ (w r : T), 10 ∉ w → linesOf (w ++ 10 :: r) = (w ++ [10]) :: linesOf r
  | [], r, _ => rfl
  | c :: w, r, h => by simp at h; show linesOf (c :: (w ++ 10 :: r)) = _; rw [linesOf, ite_eq_right (Ne.symm h.1), linesOf_line w r h.2]; rfl
theorem line_no {p : T × List Int} (hn : 10 ∉ p.1) (h : ∀ k ∈ p.2, Fits k) : 10 ∉ p.1 ++ 58 :: ((runs (sortS p.2)).flatMap fun r => 32 :: rowText r) := by
  intro m; rcases List.mem_append.1 m with m | m; exact hn m
  rcases List.mem_cons.1 m with m | m; simp at m
  obtain ⟨r, q, m⟩ := List.mem_flatMap.1 m
  rcases List.mem_cons.1 m with m | m; simp at m; have := (row_chars (runs_fit h r q).1 (runs_fit h r q).2).2 _ m; omega
/-- The names of the sequences are different, in ASCII, and without a colon and an end of a line; the keys fit. -/
structure Good (d : Sq) : Prop where
  once : (d.map (·.1)).Nodup
  name : ∀ p ∈ d, ∀ c ∈ p.1, c < 128 ∧ c ≠ 58 ∧ c ≠ 10 ∧ c ≠ 13
  keys : ∀ p ∈ d, ∀ k ∈ p.2, Fits k
theorem allPieces_flat : ∀ d : Sq, (allPieces d).flatten = ((d.filter fun p => p.2 ≠ []).map lineOf).flatten
  | [] => rfl
  | p :: d => by
    unfold allPieces; rw [List.flatMap_cons, List.flatten_append]
    have ih : (List.flatMap (fun p : T × List Int => if p.2 = [] then [] else (p.1 ++ cs ":") :: pieces none (runs (sortS p.2))) d).flatten = _ := allPieces_flat d
    rw [ih]; by_cases c : p.2 = []
    · rw [ite_eq_left c, List.filter_cons_of_neg (by simp [c])]; rfl
    · rw [ite_eq_right c, List.filter_cons_of_pos (by simp [c]), List.map_cons, List.flatten_cons, List.flatten_cons, pieces_flat]; unfold lineOf; simp [show cs ":" = [58] from rfl]
theorem lines_all : ∀ d : Sq, (∀ p ∈ d, 10 ∉ p.1) → (∀ p ∈ d, ∀ k ∈ p.2, Fits k) → linesOf (d.map lineOf).flatten = d.map lineOf
  | [], _, _ => rfl
  | p :: d, h, g => by
    have q := line_no (h p List.mem_cons_self) (g p List.mem_cons_self)
    rw [List.map_cons, List.flatten_cons]
    have e : lineOf p ++ (d.map lineOf).flatten = (p.1 ++ 58 :: ((runs (sortS p.2)).flatMap fun r => 32 :: rowText r)) ++ 10 :: (d.map lineOf).flatten := by unfold lineOf; simp
    rw [e, linesOf_line _ _ q, lines_all d (fun p m => h p (List.mem_cons_of_mem _ m)) fun p m => g p (List.mem_cons_of_mem _ m)]; rfl
/-! ### A directory in memory -/

/-- The files of the directory but .mh_sequences; the text of that one, if it is there; the lines that are not read yet -/
structure Mm where
  files : List (T × B)
  seqs : Option T
  todo : List T
def base (p : T) : T := (Md.psplit p).2
def data (u : Mm) (n : T) : Option B := (u.files.find? fun e => e.1 = n).map (·.2)
def FNF : PyExc := .named "FileNotFoundError" "ENOENT"
def FEE : PyExc := .named "FileExistsError" "EEXIST"
/-- The outside `X` with this directory: `link` gives a file a second name, which must be free, `unlink` takes a name away, the text of .mh_sequences is what was written since it was emptied, and is read line by line. No step fails but for a file that is not there, or is. -/
def memH (X : MhW Mm Nat) : MhW Mm Nat := { X with
  nameOf := fun _ => cs ".mh_sequences"
  isA := fun n e => e.className == n
  listdir := fun _ u => (.ok (u.files.map (·.1) ++ if u.seqs.isSome = true then [cs ".mh_sequences"] else []), u)
  openT := fun _ m u => if m = cs "x+" then (if u.seqs.isSome = true then (.error FEE, u) else (.ok 0, { u with seqs := some [] })) else match u.seqs with
    | none => (.error FNF, u)
    | some t => (.ok 0, { u with todo := linesOf t })
  osTrunc := fun _ u => (.ok 3, { u with seqs := some [] })
  osClose := fun _ u => (.ok (), u)
  writeT := fun _ t u => (.ok (), { u with seqs := some (u.seqs.getD [] ++ t) })
  nextLine := fun _ u => match u.todo with | [] => (.ok none, u) | l :: r => (.ok (some l), { u with todo := r })
  flush := fun _ u => (.ok (), u)
  fileno := fun _ u => (.ok 3, u)
  fsync := fun _ u => (.ok (), u)
  close := fun _ u => (.ok (), u)
  link := fun a b u => if (data u (base b)).isSome = true then (.error FEE, u) else match data u (base a) with
    | none => (.error FNF, u)
    | some d => (.ok (), { u with files := u.files ++ [(base b, d)] })
  unlink := fun a u => if (data u (base a)).isSome = true then (.ok (), { u with files := u.files.filter fun e => e.1 ≠ base a }) else (.error FNF, u) }
/-- The keys of the messages: the names that are numbers, as ints -/
def nums (u : Mm) : List Int := ((u.files.map (·.1)).filter fun e => isdig e).filterMap int_
/-- Each name for which isdigit is true is an int. -/
def Clean (u : Mm) : Prop := ∀ e ∈ u.files.map (·.1), isdig e = true → (int_ e).isSome = true
/-- Of these sequences the names with a message, with their messages sorted and each once -/
def shown (all : List Int) (d : Sq) : Sq := (d.map fun p => (p.1, (sortS p.2).filter (· ∈ all))).filter fun p => p.2 ≠ []
/-- After `set_sequences(d)`, `get_sequences()` gives the names of `d` in their order, each with those of its keys that are messages, sorted and each once; a name without one is left out. The messages stay. -/
def SeqLaw (G : MhFns) : Prop := ∀ (X : MhW Mm Nat) (n : Nat) (d : Sq) (s : Mbx Nat) (u : Mm), Good d → Clean u → d.length + 1 < n →
  ∃ u', G.setSeq (memH X) (n, d) (s, u) = (.ok (), s, u') ∧ u'.files = u.files ∧ (G.getSeq (memH X) n (s, u')).1 = .ok (shown (nums u) d)

section
variable {X : MhW Mm Nat} {s : Mbx Nat}
theorem sync_run (u : Mm) : syncClose (memH X).toLkW 0 u = (.ok (), u) := by
  unfold syncClose syncFlush
  cases h : (memH X).toLkW.hasFsync <;> rfl
theorem finally_run {S α : Type} {m : M S α} {c : M S Unit} {s s1 s2 : S} {r : Py α} (h : m s = (r, s1)) (g : c s1 = (.ok (), s2)) : finallyX m c s = (r, s2) := by unfold finallyX; rw [h]; dsimp only; rw [g]
theorem writes_run (f : Nat) : ∀ (l : List T) (u : Mm), u.seqs.isSome = true → ∃ u', (∀ (k : Mbx Nat × Mm → Prop) h, WritesIs (memH X) f h l (s, u) k ↔ k (s, u')) ∧ u'.files = u.files ∧ u'.seqs = some (u.seqs.getD [] ++ l.flatten)
  | [], u, h => ⟨u, fun _ _ => Iff.rfl, rfl, by obtain ⟨t, e⟩ := Option.isSome_iff_exists.1 h; simp [e]⟩
  | t :: l, u, h => by
    obtain ⟨u', a, b, c⟩ := writes_run f l { u with seqs := some (u.seqs.getD [] ++ t) } rfl
    exact ⟨u', fun k h => (tries_ok _ _ _ _).trans (a k h), b, by rw [c]; simp⟩
/-- What a method does, from a statement about every outcome -/
theorem run_of {S α : Type} {r : Py α × S} {a : α} {s : S} (h : ∀ k h, Tries r k h ↔ k a s) : r = (.ok a, s) := by
  have := (h (fun b t => b = a ∧ t = s) fun _ _ => False).2 ⟨rfl, rfl⟩
  rcases r with ⟨e | b, t⟩
  · rw [tries_error] at this; exact this.elim
  · rw [tries_ok] at this; rw [this.1, this.2]
theorem openSeq_run (n : Nat) (u : Mm) : ∃ u', openSeq (memH X) true (n + 1) (s, u) = (.ok 0, s, u') ∧ u'.files = u.files ∧ u'.seqs.isSome = true := by
  unfold openSeq; rw [bind_of (self_run _)]; dsimp only; simp only [ite_true]
  cases h : u.seqs with
  | some t =>
    have o : (memH X).openT (pj s.path (cs ".mh_sequences")) (cs "r+") u = (.ok 0, { u with todo := linesOf t }) := by simp only [memH, h]; rw [ite_eq_right (by decide)]
    refine ⟨{ u with todo := linesOf t }, ?_, rfl, by simp [h]⟩
    rw [bind_of (catch_ok (a := some 0) (s' := (s, { u with todo := linesOf t })) (by rw [bind_of (low_of o)]; rfl))]; rfl
  | none =>
    have o : (memH X).openT (pj s.path (cs ".mh_sequences")) (cs "r+") u = (.error FNF, u) := by simp only [memH, h]; rw [ite_eq_right (by decide)]
    have o' : (memH X).openT (pj s.path (cs ".mh_sequences")) (cs "x+") u = (.ok 0, { u with seqs := some [] }) := by simp only [memH, h, ite_true]; rfl
    refine ⟨{ u with seqs := some [] }, ?_, rfl, rfl⟩
    have c : catch_ ((memH X).isA "FileNotFoundError") (do let f ← low ((memH X).openT (pj s.path (cs ".mh_sequences")) (cs "r+")); return some f) (fun _ => return none) (s, u) = (.ok (none : Option Nat), s, u) := by
      unfold catch_ tryX; rw [bind_run, low_of o]; rfl
    rw [bind_of c]; dsimp only
    rw [bind_of (catch_ok (a := some 0) (s' := (s, { u with seqs := some [] })) (by rw [bind_of (low_of o')]; rfl))]; rfl
theorem setSeq_run (n : Nat) (d : Sq) (u : Mm) : ∃ u', setSequences (memH X) (n + 1) d (s, u) = (.ok (), s, u') ∧ u'.files = u.files ∧ u'.seqs = some (allPieces d).flatten := by
  obtain ⟨u1, h1, f1, _⟩ := openSeq_run (X := X) (s := s) n u
  obtain ⟨u2, h2, f2, t2⟩ := writes_run (X := X) (s := s) 0 (allPieces d) { u1 with seqs := some [] } rfl
  refine ⟨u2, ?_, f2.trans f1, by rw [t2]; rfl⟩
  unfold setSequences; rw [bind_of h1]
  refine finally_run (s1 := (s, u2)) ?_ (low_of (sync_run u2))
  have a : (memH X).osTrunc ((memH X).nameOf 0) u1 = (.ok 3, { u1 with seqs := some [] }) := rfl
  have b : (memH X).osClose 3 { u1 with seqs := some [] } = (.ok (), { u1 with seqs := some [] }) := rfl
  rw [bind_of (low_of a), bind_of (low_of b)]
  exact run_of fun k h => seqAll_iff.trans (h2 _ _)
theorem keys_run {u : Mm} (h : Clean u) : iterkeys (memH X) (s, u) = (.ok (sortI (nums u)), s, u) := by
  unfold iterkeys; rw [bind_of (self_run _)]
  have a : (memH X).listdir s.path u = (.ok (u.files.map (·.1) ++ if u.seqs.isSome = true then [cs ".mh_sequences"] else []), u) := rfl
  have e : ((u.files.map (·.1) ++ if u.seqs.isSome = true then [cs ".mh_sequences"] else []).filter fun e => isdig e) = (u.files.map (·.1)).filter fun e => isdig e := by
    rw [List.filter_append]; have d : isdig (cs ".mh_sequences") = false := by decide +kernel
    split <;> simp [d]
  have b : ints (u.files.map (·.1) ++ if u.seqs.isSome = true then [cs ".mh_sequences"] else []) = .ok (nums u) := by
    rw [ints_eq, e, List.find?_eq_none.2 fun x m => by have := List.mem_filter.1 m; have := h x this.1 this.2; cases q : int_ x <;> simp_all]; rfl
  rw [bind_of (low_of a), b, bind_of (lift_run _ _)]; rfl
/-- The lines of `d` are read behind those that gave `x`. -/
theorem lines_run {all : List Int} : ∀ (d : Sq) (n : Nat) (x : Sq) (u : Mm), d.length < n → (∀ p ∈ d, 58 ∉ p.1) → (∀ p ∈ d, ∀ k ∈ p.2, Fits k) → (d.map (·.1)).Nodup → (∀ p ∈ d, p.1 ∉ x.map (·.1)) → u.todo = d.map lineOf →
    ∃ u', seqLines (memH X) all 0 n x (s, u) = (.ok (x ++ shown all d), s, u') ∧ u'.files = u.files ∧ u'.seqs = u.seqs
  | _, 0, _, _, h, _, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | [], n + 1, x, u, _, _, _, _, _, t => by
    refine ⟨u, ?_, rfl, rfl⟩
    have a : (memH X).nextLine 0 u = (.ok none, u) := by simp only [memH, t]; rfl
    unfold seqLines; rw [bind_of (low_of a)]; simp [shown, ret_run]
  | p :: d, n + 1, x, u, h, h1, h2, h3, h4, t => by
    have a : (memH X).nextLine 0 u = (.ok (some (lineOf p)), { u with todo := d.map lineOf }) := by simp only [memH, t]; rfl
    rw [List.map_cons, List.nodup_cons] at h3
    have q := parse_line (all := all) (h1 p List.mem_cons_self) (h2 p List.mem_cons_self)
    have no := h4 p List.mem_cons_self
    unfold seqLines; rw [bind_of (low_of a)]; dsimp only; rw [q]; dsimp only; rw [enter_eq]
    have recur := fun y hy => lines_run (all := all) d n y { u with todo := d.map lineOf } (Nat.lt_of_succ_lt_succ h) (fun p m => h1 p (List.mem_cons_of_mem _ m)) (fun p m => h2 p (List.mem_cons_of_mem _ m)) h3.2 hy rfl
    by_cases c : (sortS p.2).filter (· ∈ all) = []
    · rw [ite_eq_left c, List.filter_eq_self.2 fun e m => by simpa using fun z : e.1 = p.1 => no (z ▸ List.mem_map_of_mem m)]
      obtain ⟨u', g, e, e'⟩ := recur x fun p m => h4 p (List.mem_cons_of_mem _ m)
      refine ⟨u', ?_, e, e'⟩
      rw [g]; unfold shown; rw [List.map_cons, List.filter_cons_of_neg (by simpa using c)]
    · rw [ite_eq_right c]
      have pe : putS x p.1 ((sortS p.2).filter (· ∈ all)) = x ++ [(p.1, (sortS p.2).filter (· ∈ all))] := by
        unfold putS; rw [ite_eq_right]; intro z; obtain ⟨e, m, y⟩ := List.any_eq_true.1 z; exact no ((of_decide_eq_true y) ▸ List.mem_map_of_mem m)
      rw [pe]
      obtain ⟨u', g, e, e'⟩ := recur (x ++ [(p.1, (sortS p.2).filter (· ∈ all))]) fun r m => by
        rw [List.map_append, List.mem_append]; rintro (z | z); exact h4 r (List.mem_cons_of_mem _ m) z
        simp at z; exact h3.1 (z ▸ List.mem_map_of_mem m)
      refine ⟨u', ?_, e, e'⟩
      rw [g]; unfold shown; rw [List.map_cons, List.filter_cons_of_pos (by simpa using c), List.append_assoc]; rfl
theorem mem_sortI {l : List Int} {k : Int} : k ∈ sortI l ↔ k ∈ l := (sortI_perm l).mem_iff
theorem shown_same {a b : List Int} (h : ∀ k, k ∈ a ↔ k ∈ b) (d : Sq) : shown a d = shown b d := by
  unfold shown; congr 1; refine List.map_congr_left fun p _ => ?_
  congr 1; refine List.filter_congr fun k _ => ?_; simp [h k]
theorem shown_full (all : List Int) : ∀ d : Sq, shown all (d.filter fun p => p.2 ≠ []) = shown all d
  | [] => rfl
  | p :: d => by
    have ih := shown_full all d
    unfold shown at ih ⊢
    by_cases c : p.2 = []
    · rw [List.filter_cons_of_neg (by simp [c]), ih, List.map_cons, List.filter_cons_of_neg (by rw [c]; simp [show sortS [] = [] from rfl])]
    · rw [List.filter_cons_of_pos (by simp [c]), List.map_cons, List.map_cons]; simp only [List.filter_cons, ih]
theorem getSeq_run {n : Nat} {d : Sq} {u : Mm} (g : Good d) (c : Clean u) (hn : d.length < n) (t : u.seqs = some (allPieces d).flatten) :
    ∃ u', getSequences (memH X) n (s, u) = (.ok (shown (nums u) d), s, u') ∧ u'.files = u.files ∧ u'.seqs = u.seqs := by
  have no : ∀ {c : Nat}, (c = 58 ∨ c = 10) → ∀ p ∈ d, c ∉ p.1 := by rintro c h p m q; have := g.name p m c q; omega
  have o : (memH X).openT (pj s.path (cs ".mh_sequences")) (cs "r") u = (.ok 0, { u with todo := (d.filter fun p => p.2 ≠ []).map lineOf }) := by
    simp only [memH, t]; rw [ite_eq_right (by decide), allPieces_flat, lines_all _ (fun p m => no (.inr rfl) p (List.mem_filter.1 m).1) fun p m => g.keys p (List.mem_filter.1 m).1]
  obtain ⟨u', h, e, e'⟩ := lines_run (X := X) (s := s) (all := sortI (nums u)) (d.filter fun p => p.2 ≠ []) n [] { u with todo := (d.filter fun p => p.2 ≠ []).map lineOf }
    (Nat.lt_of_le_of_lt (List.length_filter_le _ _) hn) (fun p m => no (.inl rfl) p (List.mem_filter.1 m).1) (fun p m => g.keys p (List.mem_filter.1 m).1) (g.once.sublist (List.filter_sublist.map _)) (by simp) rfl
  refine ⟨u', ?_, e, e'⟩
  unfold getSequences
  rw [bind_of (catch_ok (a := some 0) (s' := (s, { u with todo := (d.filter fun p => p.2 ≠ []).map lineOf })) (by rw [bind_of (self_run _), bind_of (low_of o)]; rfl))]
  dsimp only
  refine finally_run (s1 := (s, u')) ?_ (low_of rfl)
  rw [bind_of (keys_run (u := { u with todo := (d.filter fun p => p.2 ≠ []).map lineOf }) c), show nums { u with todo := (d.filter fun p => p.2 ≠ []).map lineOf } = nums u from rfl, h, List.nil_append, shown_same fun k => mem_sortI]
  rw [shown_full]
end
theorem seq_law : SeqLaw {} := by
  intro X n d s u g c hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨u1, h1, f1, t1⟩ := setSeq_run (X := X) (s := s) m d u
  obtain ⟨u2, h2, _⟩ := getSeq_run (X := X) (s := s) (n := m + 1) (u := u1) g (by unfold Clean; rw [f1]; exact c) (by omega) t1
  refine ⟨u1, h1, f1, ?_⟩
  show (getSequences (memH X) (m + 1) (s, u1)).1 = _
  rw [h2]; unfold nums; rw [f1]
end PyLean.TextLibs.Mb.Mh

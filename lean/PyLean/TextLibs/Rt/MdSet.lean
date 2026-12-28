import PyLean.TextLibs.Rt.MdAdd

/-! `Maildir.__setitem__` (Lib/mailbox.py:353-378) on an actual tree of files -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace PyLean.TextLibs.Rt.Mda

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Mb PyLean.TextLibs.Mb.Md PyLean.TextLibs.Ta
open PyLean.TextLibs.Tb (T M)
open PyLean.TextLibs.Wv (B low self_ set_ lift)
open PyLean.TextLibs.Taf (catch_)
open PyLean.TextLibs.Mb.Law (bind_of low_of self_run set_run ret_run ite_run catch_ok)
open PyLean.Binary64 (F64)

/-- The names that a directory can have, in the order of `listdir`, and the times of the directories -/
structure Look where
  names : List T
  mt : T → F64
/-- With `listdir`, `exists`, `isdir` (no name is a directory) and `getmtime` -/
def lW (C : Look) (W : MdW Dk T) : MdW Dk T := { W with
  listdir := fun d u => (.ok (C.names.filter fun e => (u (pj d e)).isSome), u)
  exists_ := fun p u => (.ok (u p).isSome, u)
  isdir := fun _ => pure false
  mtime := fun p u => (.ok (match u p with | some x => x.mtime | none => C.mt p), u) }
def vw (C : Look) (u : Dk) : View := ⟨fun d => C.names.filter fun e => (u (pj d e)).isSome, fun _ => false, fun p => (u p).isSome, fun p => match u p with | some x => x.data | none => [], fun p => match u p with | some x => x.mtime | none => C.mt p, fun p => match u p with | some x => x.atime | none => fl 0⟩
theorem reads (E : Env) (C : Look) (W : MdW Dk T) : Reads (dW E (lW C W)) (vw C) := by
  refine ⟨fun u => ⟨E.now, u, rfl, rfl⟩, fun p u => ⟨u, rfl, rfl⟩, fun p u => ⟨u, rfl, rfl⟩, fun p u => ⟨u, rfl, rfl⟩, fun p u => ⟨u, rfl, rfl⟩, fun p u h => ?_⟩
  have h : (u p).isSome = true := h
  refine ⟨p, u, u, u, ?_, ?_, rfl⟩
  · show (if cs "rb" = cs "rb" then (if (u p).isSome = true then (.ok p, u) else (.error noFile, u)) else if (u p).isSome = true then (.error isFile, u) else (.ok p, upd u p (some ⟨[], E.now, E.now⟩)) : Py T × Dk) = _; rw [if_pos rfl, if_pos h]
  · show (match u p with | some x => (.ok x.data, u) | none => (.error noFile, u) : Py B × Dk) = _
    show _ = (Except.ok (match u p with | some x => x.data | none => []), u)
    cases e : u p with
    | none => rw [e] at h; cases h
    | some x => rfl

theorem vw_inj {C : Look} {u u' : Dk} (h : vw C u = vw C u') : u = u' := by
  funext p
  have h1 : (u p).isSome = (u' p).isSome := congrFun (congrArg View.has h) p
  have h2 : (match u p with | some x => x.data | none => []) = match u' p with | some x => x.data | none => [] := congrFun (congrArg View.data h) p
  have h3 : (match u p with | some x => x.mtime | none => C.mt p) = match u' p with | some x => x.mtime | none => C.mt p := congrFun (congrArg View.mt h) p
  have h4 : (match u p with | some x => x.atime | none => fl 0) = match u' p with | some x => x.atime | none => fl 0 := congrFun (congrArg View.at_ h) p
  rcases e : u p with _ | ⟨a, b, c⟩ <;> rcases e' : u' p with _ | ⟨a', b', c'⟩ <;> rw [e, e'] at h1 h2 h3 h4
  · cases h1
  · cases h1
  · dsimp only at h2 h3 h4; rw [h2, h3, h4]

/-! ### The law -/

/-- The name of a file with an info: the key, and a colon and the info if there is one -/
def named (k i : T) : T := if i = [] then k else k ++ 58 :: i
/-- The end of a name from its last colon on; nothing without a colon -/
def tag (e : T) : T := if 58 ∈ e then 58 :: after 58 e else []
/-- The mailbox: its directories, and a table that is up to date, as `keys()` or `len()` leave it. No name has a slash. -/
structure Ready (C : Look) (s : Mdir) (u : Dk) : Prop where
  path : s.path ≠ []
  colon : s.colon = 58
  cur : s.cur = pj s.path (cs "cur")
  new : s.new = pj s.path (cs "new")
  toc : s.toc = Md.table (vw C u) s
  slash : ∀ e ∈ C.names, 47 ∉ e
  dirs : u s.cur = none ∧ u s.new = none
/-- The new name is unused: no file has the key `k`. -/
def Unused (C : Look) (s : Mdir) (u : Dk) (k : T) : Prop := ∀ d ∈ ["tmp", "new", "cur"], ∀ e, stem 58 e = k → u (inDir s.path d e) = none
/-- The refresh after `add` sees the new file: the table was read a short time before, or a directory has a later time than the table has noted. -/
def Seen (E : Env) (C : Look) (s : Mdir) : Prop := F64.gt (F64.sub E.now s.read) (F64.add (fl 2) s.skew) = false ∨ F64.gt (C.mt s.cur) s.mcur = true ∨ F64.gt (C.mt s.new) s.mnew = true
abbrev SetFn := MdW Dk T → Nat → T → MIn → DM Dk Unit
/-- Without a message for the key a KeyError, and the files are as before. Else the old file is gone, and there is one more, whose name is the same key; for a MaildirMessage it is in its subdir and has its info from the last colon on, for another message it is where the old one was and has its info. It has the bytes and the date of the new message. Every other file is as before, so nothing is left of the name that `add` gave. -/
def SetLaw (f : SetFn) : Prop := ∀ (E : Env) (C : Look) (W : MdW Dk T) (n : Nat) (key : T) (m : MIn) (b : B) (d : String) (i : T) (t : F64) (s : Mdir) (u : Dk), Msg E m b d i t → Ready C s u →
  let r := f (dW E (lW C W)) n key m (s, u)
  (place (vw C u) s key = none → r.1 = .error (missing key) ∧ r.2.2 = u) ∧
  ∀ (d0 : String) (e0 : T), d0 = "new" ∨ d0 = "cur" → 47 ∉ e0 → place (vw C u) s key = some (cs d0 ++ 47 :: e0) →
    Unused C s u (keyOf E s.count) → named (keyOf E s.count) i ∈ C.names → Seen E C s →
    r.1 = .ok () ∧ r.2.2 = upd (upd u (inDir s.path d0 e0) none) (if m.md.isSome = true then inDir s.path d (key ++ tag (named [] i)) else inDir s.path d0 (key ++ tag e0)) (some ⟨b, E.now, t⟩)
def SetReal : Prop := SetLaw fun W n k m => Md.setitem W n k m

/-! ### Places -/

theorem head_no {x : T} (h : 47 ∉ x) : x.head? ≠ some 47 := fun e => h (List.mem_of_mem_head? e)
theorem in_new {d : String} (h : d = "new" ∨ d = "cur") (p x : T) (hp : p ≠ []) (hx : 47 ∉ x) : pj (pj p (cs d)) x = inDir p d x := by
  rcases h with rfl | rfl <;> exact pj_in p hp _ (by decide) (by decide) (by decide) x (head_no hx)
theorem sub_eq {d : String} (h : d = "new" ∨ d = "cur") (x : T) (hx : 47 ∉ x) : pj (cs d) x = cs d ++ 47 :: x := by
  unfold pj; rw [if_neg (head_no hx), if_neg]; rcases h with rfl | rfl <;> decide
theorem in_sub {d : String} (h : d = "new" ∨ d = "cur") (p x : T) (hp : p ≠ []) : pj p (cs d ++ 47 :: x) = inDir p d x := by
  unfold pj inDir
  rw [if_neg (by rcases h with rfl | rfl <;> simp [cs])]
  by_cases c : p.getLast? = some 47 <;> simp [c, hp]
/-- The names in `d` that are messages with the key `x` -/
def cand (C : Look) (s : Mdir) (u : Dk) (d : String) (x : T) : List T := C.names.filter fun e => (u (pj (pj s.path (cs d)) e)).isSome && decide (e.head? ≠ some 46) && decide (stem s.colon e = x)
theorem find_last {α : Type} (q : α → Bool) : ∀ l : List α, l.reverse.find? q = (l.filter q).getLast?
  | [] => rfl
  | a :: l => by
    rw [List.reverse_cons, List.find?_append, find_last q l]
    by_cases h : q a = true
    · rw [List.filter_cons_of_pos h, List.getLast?_cons]; cases (l.filter q).getLast? <;> simp [h]
    · rw [List.filter_cons_of_neg h]; cases (l.filter q).getLast? <;> simp [h]
theorem place_cand (C : Look) (s : Mdir) (u : Dk) (x : T) : place (vw C u) s x = ((cand C s u "cur" x).map (pj (cs "cur")) ++ (cand C s u "new" x).map (pj (cs "new"))).getLast? := by
  have g : ∀ d : String, (((Md.names (vw C u) (pj s.path (cs d))).map fun e => (stem s.colon e, pj (cs d) e)).filter fun p => decide (p.1 = x)) = (cand C s u d x).map fun e => (stem s.colon e, pj (cs d) e) := by
    intro d; rw [List.filter_map]; congr 1
    unfold Md.names cand vw; dsimp only; rw [List.filter_filter, List.filter_filter]
    refine List.filter_congr fun e _ => ?_
    simp only [Function.comp, decide_eq_true_eq, and_true, Bool.decide_and, decide_true, Bool.and_true, ne_eq]
    cases (u (pj (pj s.path (cs d)) e)).isSome <;> simp [Bool.and_comm]
  unfold place places; rw [find_last, List.filter_append, g, g, ← List.getLast?_map, List.map_append, List.map_map, List.map_map]; rfl
theorem cand_mem {C : Look} {s : Mdir} {u : Dk} {d : String} {x e : T} (h : e ∈ cand C s u d x) : e ∈ C.names ∧ (u (pj (pj s.path (cs d)) e)).isSome = true ∧ stem s.colon e = x := by
  unfold cand at h; rw [List.mem_filter] at h; simp at h; exact ⟨h.1, by simpa using h.2.1.1, h.2.2⟩
theorem last_all {α : Type} {a : α} : ∀ {l : List α}, l ≠ [] → (∀ x ∈ l, x = a) → l.getLast? = some a := by
  intro l h g; rw [List.getLast?_eq_some_getLast h]; exact congrArg some (g _ (List.getLast_mem h))
/-- `dest` is not the path of another name. -/
theorem in_inj {p : T} {d d' : String} (h : d = "new" ∨ d = "cur") (h' : d' = "new" ∨ d' = "cur") {x y : T} (e : inDir p d x = inDir p d' y) : d = d' ∧ x = y := by
  unfold inDir at e; rw [List.append_assoc, List.append_assoc] at e
  have e := List.append_cancel_left e
  rcases h with rfl | rfl <;> rcases h' with rfl | rfl
  · exact ⟨rfl, by simpa [cs] using e⟩
  · simp [cs] at e
  · simp [cs] at e
  · exact ⟨rfl, by simpa [cs] using e⟩
/-- A new file does not change the place of another key, and is the place of its own if no file has that key. -/
theorem place_other {C : Look} {s s' : Mdir} {u : Dk} (R : Ready C s u) (h1 : s'.path = s.path) (h2 : s'.colon = s.colon) {d : String} (hd : d = "new" ∨ d = "cur") {nm x : T} (hn : 47 ∉ nm) (f : Option Fil) (hx : stem 58 nm ≠ x) :
    place (vw C (upd u (inDir s.path d nm) f)) s' x = place (vw C u) s x := by
  have g : ∀ d' : String, d' = "new" ∨ d' = "cur" → cand C s' (upd u (inDir s.path d nm) f) d' x = cand C s u d' x := by
    intro d' hd'
    unfold cand; refine List.filter_congr fun e he => ?_
    rw [h1, h2, in_new hd' _ _ R.path (R.slash e he), R.colon]
    by_cases q : inDir s.path d' e = inDir s.path d nm
    · obtain ⟨_, rfl⟩ := in_inj hd' hd q; simp [hx]
    · unfold upd; rw [if_neg q]
  rw [place_cand, place_cand, g _ (.inr rfl), g _ (.inl rfl)]
theorem place_new {C : Look} {s s' : Mdir} {u : Dk} (R : Ready C s u) (h1 : s'.path = s.path) (h2 : s'.colon = s.colon) {d : String} (hd : d = "new" ∨ d = "cur") {nm k : T} (hm : nm ∈ C.names) (f : Fil) (hk : stem 58 nm = k) (hh : nm.head? ≠ some 46) (hu : Unused C s u k) :
    place (vw C (upd u (inDir s.path d nm) (some f))) s' k = some (cs d ++ 47 :: nm) := by
  have hn := R.slash nm hm
  have all : ∀ d' : String, d' = "new" ∨ d' = "cur" → ∀ e ∈ cand C s' (upd u (inDir s.path d nm) (some f)) d' k, pj (cs d') e = cs d ++ 47 :: nm := by
    intro d' hd' e he
    obtain ⟨a, b, c⟩ := cand_mem he
    rw [h1, in_new hd' _ _ R.path (R.slash e a)] at b; rw [h2, R.colon] at c
    by_cases q : inDir s.path d' e = inDir s.path d nm
    · obtain ⟨rfl, rfl⟩ := in_inj hd' hd q; exact sub_eq hd _ hn
    · unfold upd at b; rw [if_neg q, hu d' (by rcases hd' with rfl | rfl <;> simp) e c] at b; cases b
  have me : nm ∈ cand C s' (upd u (inDir s.path d nm) (some f)) d k := by
    unfold cand; rw [List.mem_filter, h1, h2, in_new hd _ _ R.path hn, R.colon, upd_at]; exact ⟨hm, by simp [hh, hk]⟩
  rw [place_cand]
  refine last_all ?_ ?_
  · intro e
    obtain ⟨e1, e2⟩ := List.append_eq_nil_iff.1 e
    rcases hd with rfl | rfl
    · rw [List.map_eq_nil_iff.1 e2] at me; cases me
    · rw [List.map_eq_nil_iff.1 e1] at me; cases me
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx; exact all _ (.inr rfl) e he
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx; exact all _ (.inl rfl) e he
theorem place_none {C : Look} {s : Mdir} {u : Dk} (R : Ready C s u) {k : T} (hu : Unused C s u k) : place (vw C u) s k = none := by
  have g : ∀ d : String, d = "new" ∨ d = "cur" → cand C s u d k = [] := by
    intro d hd; refine List.eq_nil_iff_forall_not_mem.2 fun e he => ?_
    obtain ⟨a, b, c⟩ := cand_mem he
    rw [in_new hd _ _ R.path (R.slash e a)] at b; rw [R.colon] at c
    rw [hu d (by rcases hd with rfl | rfl <;> simp) e c] at b; cases b
  rw [place_cand, g _ (.inr rfl), g _ (.inl rfl)]; rfl
theorem real_ {C : Look} {s : Mdir} {u : Dk} (R : Ready C s u) (u' : Dk) : Real (vw C u') s.path := by
  intro d hd e he
  have he : e ∈ C.names.filter fun e => (u' (pj (pj s.path d) e)).isSome := he
  rw [List.mem_filter] at he
  have hs := R.slash e he.1
  show (u' (pj s.path (pj d e))).isSome = true
  simp at hd
  rcases hd with rfl | rfl
  · rw [sub_eq (.inr rfl) _ hs, in_sub (.inr rfl) _ _ R.path, ← in_new (.inr rfl) _ _ R.path hs]; exact he.2
  · rw [sub_eq (.inl rfl) _ hs, in_sub (.inl rfl) _ _ R.path, ← in_new (.inl rfl) _ _ R.path hs]; exact he.2

/-! ### Tables -/

section
variable {E : Env} {C : Look} {W : MdW Dk T}
theorem table_same {v : View} {s s' : Mdir} (h1 : s'.path = s.path) (h2 : s'.colon = s.colon) : Md.table v s' = Md.table v s := by unfold Md.table places; rw [h1, h2]
/-- A key that the table does not have: the table is made anew. -/
theorem lookup_new {s : Mdir} {u : Dk} {k : T} (hc : s.cur = pj s.path (cs "cur")) (hn : s.new = pj s.path (cs "new")) (h0 : getD_ s.toc k = none) (hd : u s.cur = none ∧ u s.new = none) (hf : Seen E C s ∨ Fresh (vw C u) s) :
    ∃ a b t, Md.lookup (dW E (lW C W)) k (s, u) = ((match place (vw C u) s k with | some p => .ok p | none => .error (missing k)), { s with toc := Md.table (vw C u) s, mcur := a, mnew := b, read := t }, u) := by
  have ex : ∃ a b t, refresh (dW E (lW C W)) (s, u) = (.ok (), { s with toc := Md.table (vw C u) s, mcur := a, mnew := b, read := t }, u) := by
    have H := reads E C W
    have viaR : Fresh (vw C u) s → ∃ a b t, refresh (dW E (lW C W)) (s, u) = (.ok (), { s with toc := Md.table (vw C u) s, mcur := a, mnew := b, read := t }, u) := fun hf => by
      obtain ⟨a, b, t, u', e, h⟩ := refresh_run H hc hn (u := u) hf
      rw [vw_inj h] at e; exact ⟨a, b, t, e⟩
    rcases hf with (hf | hf | hf) | hf
    · obtain ⟨t, u', e, h⟩ := rescan_run H hc hn u
      rw [vw_inj h] at e
      refine ⟨s.mcur, s.mnew, t, ?_⟩
      unfold refresh
      rw [bind_of (low_of (show (dW E (lW C W)).now u = (.ok E.now, u) from rfl)), bind_of (self_run _), ite_run, if_neg (by rw [hf]; simp), e]
    · refine viaR fun h _ => ?_
      have h : F64.gt (match u s.cur with | some x => x.mtime | none => C.mt s.cur) s.mcur = false := h
      rw [hd.1] at h; exact absurd (h.symm.trans hf) (by simp)
    · refine viaR fun _ h => ?_
      have h : F64.gt (match u s.new with | some x => x.mtime | none => C.mt s.new) s.mnew = false := h
      rw [hd.2] at h; exact absurd (h.symm.trans hf) (by simp)
    · exact viaR hf
  obtain ⟨a, b, t, e⟩ := ex
  refine ⟨a, b, t, ?_⟩
  unfold Md.lookup; rw [bind_of (self_run _)]; dsimp only; rw [h0]; dsimp only
  rw [bind_of (ret_run _ _)]; dsimp only
  rw [bind_of e, bind_of (self_run _)]; dsimp only
  rw [table_get]
  cases place (vw C u) s k <;> rfl
end

/-! ### The run -/

theorem split_sub {d : String} (h : d = "new" ∨ d = "cur") {x : T} (hx : 47 ∉ x) : (psplit (cs d ++ 47 :: x)).1 = cs d := by
  have a : ((cs d ++ 47 :: x).reverse.takeWhile fun c => decide (c ≠ 47)) = x.reverse := by
    rw [List.reverse_append, List.reverse_cons, List.append_assoc, List.takeWhile_append_of_pos (by intro c hc; simp at hc ⊢; rintro rfl; exact hx hc)]; simp
  unfold psplit; dsimp only; rw [a]
  have b : (cs d ++ 47 :: x).take ((cs d ++ 47 :: x).length - x.reverse.reverse.length) = cs d ++ [47] := by
    rw [List.reverse_reverse, show cs d ++ 47 :: x = (cs d ++ [47]) ++ x by simp, List.length_append, Nat.add_sub_cancel, List.take_left']; rfl
  rw [b]; rcases h with rfl | rfl <;> decide
theorem last_sub (q x : T) (h : 58 ∈ x) : last 58 (q ++ x) = after 58 x := by
  rw [last_after]; unfold after
  rw [List.reverse_append, List.takeWhile_append, if_neg]
  intro e
  have k := List.takeWhile_append_dropWhile (p := fun a => decide (a ≠ 58)) (l := x.reverse)
  have z : x.reverse.dropWhile (fun a => decide (a ≠ 58)) = [] := by
    have := congrArg List.length k; rw [List.length_append] at this; exact List.eq_nil_of_length_eq_zero (by omega)
  rw [z, List.append_nil] at k
  have m : 58 ∈ x.reverse.takeWhile (fun a => decide (a ≠ 58)) := by rw [k]; simpa using h
  have := tw_mem m; simp at this
theorem tag_sub {d : String} (h : d = "new" ∨ d = "cur") (x : T) : (if 58 ∈ cs d ++ 47 :: x then 58 :: last 58 (cs d ++ 47 :: x) else []) = tag x := by
  have : 58 ∈ cs d ++ 47 :: x ↔ 58 ∈ x := by rcases h with rfl | rfl <;> simp [cs]
  unfold tag
  by_cases c : 58 ∈ x
  · rw [if_pos c, if_pos (this.2 c), show cs d ++ 47 :: x = (cs d ++ [47]) ++ x by simp, last_sub _ _ c]
  · rw [if_neg c, if_neg (fun e => c (this.1 e))]
theorem tag_named {k : T} (hk : 58 ∉ k) (i : T) : tag (named k i) = tag (named [] i) := by
  unfold named; by_cases h : i = []
  · rw [if_pos h, if_pos h]; unfold tag; rw [if_neg hk]; rfl
  · rw [if_neg h, if_neg h]; unfold tag; rw [if_pos (by simp), if_pos (by simp), after_app]; rw [show ([] : T) ++ 58 :: i = [] ++ 58 :: i from rfl, after_app]
theorem stem_self {k : T} (h : 58 ∉ k) : stem 58 k = k := tw_self fun a m => by simp; rintro rfl; exact h m
theorem stem_named {k : T} (h : 58 ∉ k) (i : T) : stem 58 (named k i) = k := by
  unfold named; split
  · exact stem_self h
  · unfold stem; rw [List.takeWhile_append_of_pos (by intro a m; simp; rintro rfl; exact h m)]; simp
theorem named_dot (E : Env) (c : Int) (i : T) : (named (keyOf E c) i).head? ≠ some 46 := by
  obtain ⟨x, r, e⟩ := List.exists_cons_of_ne_nil (dec_ne E.now.truncInt)
  have hx := (dec_ok3 E.now.truncInt x (by rw [e]; simp)).1
  unfold named keyOf; rw [e]; split <;> simp [hx]
theorem dir_not {d d' : String} (h : d = "new" ∨ d = "cur") (h' : d' = "new" ∨ d' = "cur") (p x : T) : pj p (cs d) ≠ pj p (cs d' ++ 47 :: x) := by
  have g : ∀ y : T, y.head? ≠ some 47 → pj p y = (if p = [] ∨ p.getLast? = some 47 then p else p ++ [47]) ++ y := by
    intro y hy; unfold pj; rw [if_neg hy]; split <;> simp
  rw [g _ (by rcases h with rfl | rfl <;> decide), g _ (by rcases h' with rfl | rfl <;> simp [cs])]
  intro e; have e := List.append_cancel_left e
  rcases h with rfl | rfl <;> rcases h' with rfl | rfl <;> simp [cs] at e
theorem place_stem {C : Look} {s : Mdir} {u : Dk} (R : Ready C s u) {key e0 : T} {d0 : String} (h : place (vw C u) s key = some (cs d0 ++ 47 :: e0)) (h0 : d0 = "new" ∨ d0 = "cur") (hs : 47 ∉ e0) : e0 ∈ C.names ∧ stem 58 e0 = key := by
  rw [place_cand] at h
  have m := List.mem_of_getLast? h
  have g : ∀ d : String, d = "new" ∨ d = "cur" → cs d0 ++ 47 :: e0 ∈ (cand C s u d key).map (pj (cs d)) → e0 ∈ C.names ∧ stem 58 e0 = key := by
    intro d hd m
    obtain ⟨e, he, q⟩ := List.mem_map.1 m
    obtain ⟨a, _, c⟩ := cand_mem he
    rw [sub_eq hd _ (R.slash e a)] at q; rw [R.colon] at c
    have : e = e0 := by rcases hd with rfl | rfl <;> rcases h0 with rfl | rfl <;> simp [cs] at q <;> exact q
    exact this ▸ ⟨a, c⟩
  rcases List.mem_append.1 m with m | m
  · exact g _ (.inr rfl) m
  · exact g _ (.inl rfl) m
theorem setReal_proven : SetReal := by
  intro E C W n key m b d i t s u hm R
  have H := reads E C W
  have hd : d = "new" ∨ d = "cur" := by cases hm with | bytes => exact .inl rfl | email => exact .inl rfl | maildir _ _ _ _ h => exact h
  have t0 : getD_ s.toc key = place (vw C u) s key := by rw [R.toc, table_get]
  constructor
  · intro h
    obtain ⟨a, b', t', e⟩ := lookup_new (E := E) (W := W) (k := key) R.cur R.new (t0.trans h) R.dirs (.inr fun _ _ => R.toc)
    rw [h] at e; dsimp only at e
    show (Md.setitem (dW E (lW C W)) n key m (s, u)).1 = _ ∧ (Md.setitem (dW E (lW C W)) n key m (s, u)).2.2 = u
    unfold Md.setitem; rw [bind_run, e]; exact ⟨rfl, rfl⟩
  · intro d0 e0 h0 hs hp hu hin hseen
    obtain ⟨u1, l1, v1⟩ := lookup_run H (real_ R u) R.toc hp
    obtain rfl := vw_inj v1
    show (Md.setitem (dW E (lW C W)) n key m (s, u1)).1 = _ ∧ (Md.setitem (dW E (lW C W)) n key m (s, u1)).2.2 = _
    have kc := key_ok E s.count
    have kn : 58 ∉ keyOf E s.count := fun h => (kc 58 h).2 rfl
    have hst := stem_named kn i
    have hsl := R.slash _ hin
    have hdot := named_dot E s.count i
    have h3 : u1 (inDir s.path d (named (keyOf E s.count) i)) = none := hu d (by rcases hd with rfl | rfl <;> simp) _ hst
    have ad := (addReal_proven E (lW C W) n m b d i t s u1 hm R.path R.colon).2.2.2.2 (hu "tmp" (by simp) _ (stem_self kn)) h3
    have nk : keyOf E s.count ≠ key := by rintro rfl; rw [place_none R hu] at hp; cases hp
    have so : (u1 (pj s.path (cs d0 ++ 47 :: e0))).isSome = true := place_real (real_ R u1) hp
    rw [in_sub h0 _ _ R.path] at so
    generalize hD : inDir s.path d (named (keyOf E s.count) i) = dest at h3
    generalize hO : inDir s.path d0 e0 = old at so
    have ne : dest ≠ old := by rintro rfl; rw [h3] at so; cases so
    have ad : Md.add (dW E (lW C W)) n m (s, u1) = (.ok (keyOf E s.count), { s with count := s.count + 1 }, upd u1 dest (some ⟨b, E.now, t⟩)) := by rw [← hD]; exact ad
    have dd : upd u1 dest (some ⟨b, E.now, t⟩) s.cur = none ∧ upd u1 dest (some ⟨b, E.now, t⟩) s.new = none := by
      have q : ∀ d' : String, d' = "new" ∨ d' = "cur" → pj s.path (cs d') ≠ dest := by
        intro d' h'; rw [← hD, ← in_sub hd _ _ R.path]; exact dir_not h' hd _ _
      unfold upd; rw [if_neg (by rw [R.cur]; exact q _ (.inr rfl)), if_neg (by rw [R.new]; exact q _ (.inl rfl))]; exact R.dirs
    obtain ⟨a, b', t', l2⟩ := lookup_new (E := E) (C := C) (W := W) (s := { s with count := s.count + 1 }) (u := upd u1 dest (some ⟨b, E.now, t⟩)) (k := keyOf E s.count) R.cur R.new
      (by show getD_ s.toc _ = none; rw [R.toc, table_get, place_none R hu]) dd (.inl hseen)
    have pn : place (vw C (upd u1 dest (some ⟨b, E.now, t⟩))) { s with count := s.count + 1 } (keyOf E s.count) = some (cs d ++ 47 :: named (keyOf E s.count) i) := by
      rw [← hD]; exact place_new R rfl rfl hd hin _ hst hdot hu
    rw [pn] at l2; dsimp only at l2
    generalize hs2 : ({ s with count := s.count + 1, toc := Md.table (vw C (upd u1 dest (some ⟨b, E.now, t⟩))) { s with count := s.count + 1 }, mcur := a, mnew := b', read := t' } : Mdir) = s2 at l2
    have p2 : s2.path = s.path := by rw [← hs2]
    have c2 : s2.colon = s.colon := by rw [← hs2]
    have po : place (vw C (upd u1 dest (some ⟨b, E.now, t⟩))) s2 key = some (cs d0 ++ 47 :: e0) := by
      rw [← hD, place_other R p2 c2 hd hsl _ (by rw [hst]; exact nk)]; exact hp
    obtain ⟨u2, l3, v3⟩ := lookup_run H (s := s2) (u := upd u1 dest (some ⟨b, E.now, t⟩)) (by rw [p2]; exact real_ R _) (by rw [table_same (s := { s with count := s.count + 1 }) (by rw [p2]) (by rw [c2]), ← hs2]) po
    obtain rfl := vw_inj v3
    have rm : (dW E (lW C W)).remove old (upd u1 dest (some ⟨b, E.now, t⟩)) = (.ok (), upd (upd u1 dest (some ⟨b, E.now, t⟩)) old none) := by
      show (if (upd u1 dest (some ⟨b, E.now, t⟩) old).isSome = true then (.ok (), upd (upd u1 dest (some ⟨b, E.now, t⟩)) old none) else (.error noFile, _) : Py Unit × Dk) = _
      rw [if_pos (by unfold upd; rw [if_neg (Ne.symm ne)]; exact so)]
    have dis : Md.discard (dW E (lW C W)) key (s2, upd u1 dest (some ⟨b, E.now, t⟩)) = (.ok (), s2, upd (upd u1 dest (some ⟨b, E.now, t⟩)) old none) := by
      unfold Md.discard; refine catch_ok ?_
      unfold Md.remove; rw [bind_of l3, bind_of (self_run _)]; dsimp only; rw [p2, in_sub h0 _ _ R.path, hO]; exact low_of rm
    have at4 : upd (upd u1 dest (some ⟨b, E.now, t⟩)) old none dest = some ⟨b, E.now, t⟩ := by unfold upd; rw [if_neg ne, if_pos rfl]
    have ren : ∀ q, (dW E (lW C W)).rename dest q (upd (upd u1 dest (some ⟨b, E.now, t⟩)) old none) = (.ok (), upd (upd u1 old none) q (some ⟨b, E.now, t⟩)) := by
      intro q
      show (match upd (upd u1 dest (some ⟨b, E.now, t⟩)) old none dest with | some x => (.ok (), upd (upd (upd (upd u1 dest (some ⟨b, E.now, t⟩)) old none) dest none) q (some x)) | none => (.error noFile, _) : Py Unit × Dk) = _
      rw [at4]; dsimp only; congr 2
      funext x; unfold upd; by_cases h1 : x = dest
      · subst h1; rw [if_pos rfl, if_neg ne, h3]
      · rw [if_neg h1, if_neg h1]
    have hkey : 47 ∉ key := by
      obtain ⟨_, he⟩ := place_stem R hp h0 hs
      rw [← he]; exact fun h => hs ((List.takeWhile_sublist _).subset h)
    have tg : ∀ x : T, 47 ∉ x → 47 ∉ key ++ tag x := by
      intro x hx h
      rcases List.mem_append.1 h with h | h
      · exact hkey h
      · unfold tag at h; split at h
        · rcases List.mem_cons.1 h with h | h
          · cases h
          · unfold after at h; exact hx (List.mem_reverse.1 ((List.takeWhile_sublist _).subset (List.mem_reverse.1 h)))
        · cases h
    have bn : ∀ (d' : String) (x : T), d' = "new" ∨ d' = "cur" → 47 ∉ x → pj (pj s2.path (psplit (cs d' ++ 47 :: x)).1) (key ++ if s2.colon ∈ cs d' ++ 47 :: x then s2.colon :: last s2.colon (cs d' ++ 47 :: x) else []) = inDir s.path d' (key ++ tag x) := by
      intro d' x h' hx; rw [p2, c2, R.colon, split_sub h' hx, tag_sub h', in_new h' _ _ R.path (tg x hx)]
    have ap : pj s2.path (cs d ++ 47 :: named (keyOf E s.count) i) = dest := by rw [p2, in_sub hd _ _ R.path, hD]
    unfold Md.setitem
    rw [bind_of l1, bind_of ad, bind_of l2, bind_of (self_run _)]
    dsimp only
    rw [bind_of dis, ap]
    have fin : ∀ (d' : String) (x : T), d' = "new" ∨ d' = "cur" → 47 ∉ x → (low ((dW E (lW C W)).rename dest (pj (pj s2.path (psplit (cs d' ++ 47 :: x)).1) (key ++ if s2.colon ∈ cs d' ++ 47 :: x then s2.colon :: last s2.colon (cs d' ++ 47 :: x) else []))) : DM Dk Unit)
        (s2, upd (upd u1 dest (some ⟨b, E.now, t⟩)) old none) = (.ok (), s2, upd (upd u1 old none) (inDir s.path d' (key ++ tag x)) (some ⟨b, E.now, t⟩)) := by
      intro d' x h' hx; rw [bn d' x h' hx]; exact low_of (ren _)
    cases hm with
    | bytes b => have := fin d0 e0 h0 hs; constructor; exact congrArg (·.1) this; exact congrArg (·.2.2) this
    | email m => have := fin d0 e0 h0 hs; constructor; exact congrArg (·.1) this; exact congrArg (·.2.2) this
    | maildir m d i t h =>
      have := fin d _ hd hsl
      rw [tag_named kn] at this
      have e1 : (dW E (lW C W)).atime dest (upd (upd u1 dest (some ⟨E.flat m.id, E.now, t⟩)) old none) = (.ok E.now, upd (upd u1 dest (some ⟨E.flat m.id, E.now, t⟩)) old none) := by
        show (match upd (upd u1 dest (some ⟨E.flat m.id, E.now, t⟩)) old none dest with | some x => (.ok x.atime, upd (upd u1 dest (some ⟨E.flat m.id, E.now, t⟩)) old none) | none => (.error noFile, upd (upd u1 dest (some ⟨E.flat m.id, E.now, t⟩)) old none) : Py F64 × Dk) = _
        rw [at4]
      have e2 : (dW E (lW C W)).utime dest E.now t (upd (upd u1 dest (some ⟨E.flat m.id, E.now, t⟩)) old none) = (.ok (), upd (upd u1 dest (some ⟨E.flat m.id, E.now, t⟩)) old none) := by
        show (match upd (upd u1 dest (some ⟨E.flat m.id, E.now, t⟩)) old none dest with | some x => (.ok (), upd (upd (upd u1 dest (some ⟨E.flat m.id, E.now, t⟩)) old none) dest (some ⟨x.data, E.now, t⟩)) | none => (.error noFile, upd (upd u1 dest (some ⟨E.flat m.id, E.now, t⟩)) old none) : Py Unit × Dk) = _
        rw [at4]; dsimp only; congr 1
        funext x; by_cases h1 : x = dest
        · subst h1; rw [upd_at, at4]
        · exact if_neg h1
      have whole : (do let a ← low ((dW E (lW C W)).atime dest); low ((dW E (lW C W)).utime dest a t); low ((dW E (lW C W)).rename dest (pj (pj s2.path (psplit (cs d ++ 47 :: named (keyOf E s.count) i)).1) (key ++ if s2.colon ∈ cs d ++ 47 :: named (keyOf E s.count) i then s2.colon :: last s2.colon (cs d ++ 47 :: named (keyOf E s.count) i) else []))) : DM Dk Unit)
          (s2, upd (upd u1 dest (some ⟨E.flat m.id, E.now, t⟩)) old none) = (.ok (), s2, upd (upd u1 old none) (inDir s.path d (key ++ tag (named [] i))) (some ⟨E.flat m.id, E.now, t⟩)) := by rw [bind_of (low_of e1), bind_of (low_of e2)]; exact this
      constructor; exact congrArg (·.1) whole; exact congrArg (·.2.2) whole

/-! ### Wrong versions -/

local macro "no" h:term : term => `(absurd $h (by decide +kernel))
/-- One message, `a:2,S` in new; the new name is one with an info or without. -/
def c1 : Look := ⟨[cs "a:2,S", k0, k0 ++ cs ":2,F"], fun _ => fl 3⟩
def oldP : T := cs "p/new/a:2,S"
def sS : Mdir := { s0 with toc := [(cs "a", cs "new/a:2,S")] }
def mF : MIn := ⟨.email ⟨0, none, none, none⟩, some (cs "cur", cs "2,F", fl 9)⟩
def seeS (r : Py Unit × Mdir × Dk) : Bool × List (Option Fil) := (match r.1 with | .ok _ => true | .error _ => false,
  [oldP, cs "p/new/a", cs "p/cur/a:2,F", cs "p/cur/a:2,S", cs "p/new/" ++ k0, cs "p/cur/" ++ k0 ++ cs ":2,F", cs "p/tmp/" ++ k0].map r.2.2)
theorem ready1 : Ready c1 sS (fulls [oldP]) := ⟨by decide, rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide, by decide +kernel⟩
theorem unused1 : Unused c1 sS (fulls [oldP]) (keyOf e0 1) := by
  have q : inDir (cs "p") "new" (cs "a:2,S") = oldP := by decide
  have ne : stem 58 (cs "a:2,S") ≠ keyOf e0 1 := by decide +kernel
  intro d hd e he
  have g : inDir (cs "p") d e ≠ oldP := by
    intro h; rw [← q] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact dir_ne (.inl rfl) h
    · obtain ⟨_, rfl⟩ := in_inj (.inl rfl) (.inl rfl) h; exact ne he
    · exact absurd (in_inj (.inr rfl) (.inl rfl) h).1 (by decide)
  show (if inDir (cs "p") d e ∈ [oldP] then _ else none : Option Fil) = none
  rw [if_neg (by simpa using g)]
/-- A law leaves one outcome, here for a key that is there and one that is not. -/
theorem set_at {f : SetFn} (h : SetLaw f) {m : MIn} {b : B} {d : String} {i : T} {t : F64} (hm : Msg e0 m b d i t) (hi : named (keyOf e0 1) i ∈ c1.names) :
    seeS (f (dW e0 (lW c1 wZ)) 9 (cs "a") m (sS, fulls [oldP])) = seeS (Md.setitem (dW e0 (lW c1 wZ)) 9 (cs "a") m (sS, fulls [oldP])) ∧
    seeS (f (dW e0 (lW c1 wZ)) 9 (cs "z") m (sS, fulls [oldP])) = seeS (Md.setitem (dW e0 (lW c1 wZ)) 9 (cs "z") m (sS, fulls [oldP])) := by
  have hp : place (vw c1 (fulls [oldP])) sS (cs "a") = some (cs "new" ++ 47 :: cs "a:2,S") := by decide +kernel
  have hz : place (vw c1 (fulls [oldP])) sS (cs "z") = none := by decide +kernel
  have se : Seen e0 c1 sS := .inr (.inl (by decide +kernel))
  obtain ⟨a1, a2⟩ := (h e0 c1 wZ 9 (cs "a") m b d i t sS _ hm ready1).2 "new" (cs "a:2,S") (.inl rfl) (by decide) hp unused1 hi se
  obtain ⟨b1, b2⟩ := (setReal_proven e0 c1 wZ 9 (cs "a") m b d i t sS _ hm ready1).2 "new" (cs "a:2,S") (.inl rfl) (by decide) hp unused1 hi se
  obtain ⟨a3, a4⟩ := (h e0 c1 wZ 9 (cs "z") m b d i t sS _ hm ready1).1 hz
  obtain ⟨b3, b4⟩ := (setReal_proven e0 c1 wZ 9 (cs "z") m b d i t sS _ hm ready1).1 hz
  unfold seeS; dsimp only at a1 a2 b1 b2 a3 a4 b3 b4
  rw [a1, a2, b1, b2, a3, a4, b3, b4]; exact ⟨rfl, rfl⟩
/-- The place and the info of the old message are lost; those of a MaildirMessage are not taken; the old file stays; the file keeps the name that `add` gave; a key that is not there is added; the date is not set -/
theorem set_wrong :
    ¬SetLaw (fun W n k m => Md.setitem W n k { m with md := m.md.orElse fun _ => some (cs "new", [], fl 5) }) ∧
    ¬SetLaw (fun W n k m => Md.setitem W n k { m with md := none }) ∧
    ¬SetLaw (fun W n k m => Md.setitem { W with remove := fun p => if (cs "p/tmp").isPrefixOf p = true then W.remove p else pure () } n k m) ∧
    ¬SetLaw (fun W n k m => do let _ ← Md.lookup W k; let _ ← Md.add W n m; Md.discard W k) ∧
    ¬SetLaw (fun W n k m => catch_ (W.isA "KeyError") (Md.setitem W n k m) fun _ => do let _ ← Md.add W n m; return ()) ∧
    ¬SetLaw (fun W n k m => Md.setitem { W with utime := fun _ _ _ => pure () } n k m) :=
  have b := Msg.bytes (E := e0) [97, 10]
  have m := Msg.maildir (E := e0) ⟨0, none, none, none⟩ "cur" (cs "2,F") (fl 9) (.inr rfl)
  have i1 : named (keyOf e0 1) [] ∈ c1.names := by decide +kernel
  have i2 : named (keyOf e0 1) (cs "2,F") ∈ c1.names := by decide +kernel
  ⟨fun h => no (set_at h (m := mB) b i1).1, fun h => no (set_at h (m := mF) m i2).1, fun h => no (set_at h (m := mF) m i2).1,
   fun h => no (set_at h (m := mB) b i1).1, fun h => no (set_at h (m := mB) b i1).2, fun h => no (set_at h (m := mF) m i2).1⟩
end PyLean.TextLibs.Rt.Mda

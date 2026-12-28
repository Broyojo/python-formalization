import PyLean.TextLibs.Mb.MaildirWrong
import PyLean.TextLibs.Mb.KeepRun

/-! Laws of `Maildir`: the keys and messages are those of the files in new and cur; `clean` removes just the old files of tmp; what `set_info` and `set_flags` set is what `get_info` and `get_flags` give. -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace PyLean.TextLibs.Mb.Md

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Ta
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)
open PyLean.TextLibs.Taf (catch_)
open PyLean.TextLibs.Mb.Law (bind_of low_of self_run set_run ret_run ite_run catch_ok)
open PyLean.Binary64 (F64)

/-- What the directories hold: the names in one, whether a path is a directory, whether it is there, its bytes, its times -/
structure View where
  list : T → List T
  isdir : T → Bool
  has : T → Bool
  data : T → B
  mt : T → F64
  at_ : T → F64
/-- Without the file `p` -/
def View.del (v : View) (p : T) : View := { v with has := fun q => if q = p then false else v.has q, list := fun d => (v.list d).filter fun e => pj d e ≠ p }
/-- No step that reads fails or changes what the directories hold, and each gives what they hold. The clock may give anything. -/
structure Reads {U F : Type} (W : MdW U F) (V : U → View) : Prop where
  now : ∀ u, ∃ t u', W.now u = (.ok t, u') ∧ V u' = V u
  list : ∀ p u, ∃ u', W.listdir p u = (.ok ((V u).list p), u') ∧ V u' = V u
  isdir : ∀ p u, ∃ u', W.isdir p u = (.ok ((V u).isdir p), u') ∧ V u' = V u
  has : ∀ p u, ∃ u', W.exists_ p u = (.ok ((V u).has p), u') ∧ V u' = V u
  mt : ∀ p u, ∃ u', W.mtime p u = (.ok ((V u).mt p), u') ∧ V u' = V u
  open_ : ∀ p u, (V u).has p = true → ∃ f a b c, W.openF p (cs "rb") u = (.ok f, a) ∧ W.read f (-1) a = (.ok ((V u).data p), b) ∧ W.close f b = (.ok (), c)
/-- The names in a directory that are messages: those that do not begin with a dot and are no directory -/
def names (v : View) (d : T) : List T := (v.list d).filter fun e => e.head? ≠ some 46 ∧ v.isdir (pj d e) = false
/-- The messages, those of cur first: the key, and the path in the mailbox -/
def places (v : View) (s : Mdir) : List (T × T) := (names v (pj s.path (cs "cur"))).map (fun e => (stem s.colon e, pj (cs "cur") e)) ++ (names v (pj s.path (cs "new"))).map fun e => (stem s.colon e, pj (cs "new") e)
/-- The message for a key: of several files for one key the last one, so that in new before one in cur -/
def place (v : View) (s : Mdir) (k : T) : Option T := ((places v s).reverse.find? fun p => p.1 = k).map (·.2)
def table (v : View) (s : Mdir) : Dic := (places v s).foldl (fun d p => put d p.1 p.2) []
/-- If neither directory has a later time than the table has noted, the table is that of the files. -/
def Fresh (v : View) (s : Mdir) : Prop := F64.gt (v.mt s.cur) s.mcur = false → F64.gt (v.mt s.new) s.mnew = false → s.toc = table v s
/-- A file that listdir gives is there. -/
def Real (v : View) (P : T) : Prop := ∀ d ∈ [cs "cur", cs "new"], ∀ e ∈ v.list (pj P d), v.has (pj P (pj d e)) = true
/-- `keys` gives each key of a file once, and no other; `len` is their number, and `in` says whether there is such a file. Then `get_bytes` gives the bytes of the file for the key with `\n` for os.linesep, and a KeyError if there is none. -/
def KeysLaw (G : MdFns) : Prop := ∀ (U F : Type) (W : MdW U F) (V : U → View), Reads W V → ∀ (s : Mdir) (u : U),
  s.cur = pj s.path (cs "cur") → s.new = pj s.path (cs "new") → Real (V u) s.path → Fresh (V u) s →
  ∃ r s' u', G.keys W () (s, u) = (.ok r, s', u') ∧ V u' = V u ∧ r.Nodup ∧ (∀ k, k ∈ r ↔ ∃ e ∈ names (V u) (pj s.path (cs "cur")) ++ names (V u) (pj s.path (cs "new")), stem s.colon e = k) ∧
    (G.len W () (s, u)).1 = .ok r.length ∧ (∀ k, (G.has W k (s, u)).1 = .ok (decide (k ∈ r))) ∧
    ∀ k, (G.bytes W k (s', u')).1 = match place (V u) s k with | some p => .ok (unl W.linesep ((V u).data (pj s.path p))) | none => .error (missing k)

theorem put_keys (d : Dic) (k v : T) : (put d k v).map (·.1) = if k ∈ d.map (·.1) then d.map (·.1) else d.map (·.1) ++ [k] := by
  have e : (d.any fun p => decide (p.1 = k)) = decide (k ∈ d.map (·.1)) := by
    rw [Bool.eq_iff_iff]; simp only [List.any_eq_true, decide_eq_true_eq, List.mem_map]
  unfold put; rw [e]
  by_cases c : k ∈ d.map (·.1)
  · rw [ite_eq_left (by simpa using c), ite_eq_left c, List.map_map]
    refine List.map_congr_left fun p _ => ?_
    dsimp only [Function.comp]; split; next h => exact h.symm
    rfl
  · rw [ite_eq_right (by simpa using c), ite_eq_right c, List.map_append]; rfl
theorem put_get (d : Dic) (k v x : T) : getD_ (put d k v) x = if k = x then some v else getD_ d x := by
  have a : ∀ d : Dic, k ∈ d.map (·.1) → getD_ (d.map fun p => if p.1 = k then (k, v) else p) x = if k = x then some v else getD_ d x := by
    intro d; induction d with
    | nil => intro h; simp at h
    | cons p l ih =>
      intro h; unfold getD_ at ih ⊢; rw [List.map_cons]
      by_cases c : p.1 = k
      · rw [ite_eq_left c]
        by_cases y : k = x
        · rw [ite_eq_left y, List.find?_cons_of_pos (by simp [y])]; rfl
        · rw [ite_eq_right y, List.find?_cons_of_neg (by simp [y]), List.find?_cons_of_neg (by simp [c, y])]
          by_cases m : k ∈ l.map (·.1)
          · rw [ih m, ite_eq_right y]
          · congr 2; refine (List.map_congr_left fun q hq => ?_).trans (List.map_id l)
            rw [ite_eq_right fun z => m (List.mem_map.2 ⟨q, hq, z⟩)]; rfl
      · rw [ite_eq_right c]
        have m : k ∈ l.map (·.1) := by rw [List.map_cons] at h; rcases List.mem_cons.1 h with h | h; exact absurd h.symm c; exact h
        by_cases z : p.1 = x
        · rw [List.find?_cons_of_pos (by simp [z]), List.find?_cons_of_pos (by simp [z]), ite_eq_right fun q => c (z.trans q.symm)]
        · rw [List.find?_cons_of_neg (by simp [z]), List.find?_cons_of_neg (by simp [z])]; exact ih m
  have e : (d.any fun p => decide (p.1 = k)) = decide (k ∈ d.map (·.1)) := by
    rw [Bool.eq_iff_iff]; simp only [List.any_eq_true, decide_eq_true_eq, List.mem_map]
  unfold put; rw [e]
  by_cases c : k ∈ d.map (·.1)
  · rw [ite_eq_left (by simpa using c)]; exact a d c
  · rw [ite_eq_right (by simpa using c)]; unfold getD_; rw [List.find?_append]
    by_cases y : k = x
    · subst y; rw [List.find?_eq_none.2 fun q hq => by simpa using fun z => c (List.mem_map.2 ⟨q, hq, z⟩)]; simp
    · rw [ite_eq_right y]; simp [y]
theorem fold_keys : ∀ (l : List (T × T)) (d : Dic), (d.map (·.1)).Nodup → ((l.foldl (fun d p => put d p.1 p.2) d).map (·.1)).Nodup ∧ ∀ k, k ∈ (l.foldl (fun d p => put d p.1 p.2) d).map (·.1) ↔ k ∈ d.map (·.1) ∨ k ∈ l.map (·.1)
  | [], d, h => ⟨h, fun k => by simp⟩
  | p :: l, d, h => by
    have q : ((put d p.1 p.2).map (·.1)).Nodup := by
      rw [put_keys]; split; exact h
      rename_i c; exact List.nodup_append.2 ⟨h, by simp, fun a m b n => by simp at n; subst n; exact fun z => c (z ▸ m)⟩
    obtain ⟨a, b⟩ := fold_keys l _ q
    refine ⟨a, fun k => (b k).trans ?_⟩
    rw [put_keys, List.map_cons, List.mem_cons]; split
    · rename_i c; constructor
      · rintro (h | h); exact .inl h; exact .inr (.inr h)
      · rintro (h | h | h); exact .inl h; exact .inl (h ▸ c); exact .inr h
    · rw [List.mem_append, List.mem_singleton, or_assoc]
theorem fold_get (k : T) : ∀ (l : List (T × T)) (d : Dic), getD_ (l.foldl (fun d p => put d p.1 p.2) d) k = ((l.reverse.find? fun p => p.1 = k).map (·.2)).or (getD_ d k)
  | [], d => rfl
  | p :: l, d => by
    rw [List.foldl_cons, fold_get, put_get, List.reverse_cons, List.find?_append]
    cases l.reverse.find? fun p => p.1 = k with
    | some q => rfl
    | none => by_cases c : p.1 = k <;> simp [c]
theorem table_get (v : View) (s : Mdir) (k : T) : getD_ (table v s) k = place v s k := by unfold table place; rw [fold_get]; simp [getD_]

section
variable {U F : Type} {W : MdW U F} {V : U → View}
theorem scan1_run (H : Reads W V) (sub dir : T) : ∀ (l : List T) (s : Mdir) (u : U), ∃ u', scan1 W sub dir l (s, u) =
    (.ok (), { s with toc := ((l.filter fun e => e.head? ≠ some 46 ∧ (V u).isdir (pj dir e) = false).map fun e => (stem s.colon e, pj sub e)).foldl (fun d p => put d p.1 p.2) s.toc }, u') ∧ V u' = V u
  | [], s, u => ⟨u, rfl, rfl⟩
  | e :: l, s, u => by
    unfold scan1; rw [ite_run]
    by_cases c : e.head? = some 46
    · rw [ite_eq_left c, List.filter_cons_of_neg (by simp [c])]; exact scan1_run H sub dir l s u
    · rw [ite_eq_right c]
      obtain ⟨u1, h1, v1⟩ := H.isdir (pj dir e) u
      rw [bind_of (low_of h1), ite_run]
      by_cases d : (V u).isdir (pj dir e) = true
      · rw [ite_eq_left d, List.filter_cons_of_neg (by simp [d])]
        obtain ⟨u2, h2, v2⟩ := scan1_run H sub dir l s u1; rw [v1] at h2 v2; exact ⟨u2, h2, v2⟩
      · rw [ite_eq_right d, bind_of (set_run _ _), List.filter_cons_of_pos (by simp [c, d]), List.map_cons, List.foldl_cons]
        obtain ⟨u2, h2, v2⟩ := scan1_run H sub dir l { s with toc := put s.toc (first s.colon e) (pj sub e) } u1
        rw [v1] at h2 v2; rw [first_stem] at h2; exact ⟨u2, by rw [first_stem]; exact h2, v2⟩
theorem rescan_run (H : Reads W V) {s : Mdir} (hc : s.cur = pj s.path (cs "cur")) (hn : s.new = pj s.path (cs "new")) (u : U) : ∃ t u', rescan W (s, u) = (.ok (), { s with toc := table (V u) s, read := t }, u') ∧ V u' = V u := by
  unfold rescan; rw [bind_of (set_run _ _)]
  obtain ⟨u1, h1, v1⟩ := H.list s.cur u
  obtain ⟨u2, h2, v2⟩ := scan1_run H (cs "cur") s.cur ((V u).list s.cur) { s with toc := [] } u1
  have a : scanDir W true ({ s with toc := [] }, u) = scan1 W (cs "cur") s.cur ((V u).list s.cur) ({ s with toc := [] }, u1) := by unfold scanDir; rw [bind_of (self_run _)]; exact bind_of (low_of h1)
  rw [bind_of (a.trans h2)]
  obtain ⟨u3, h3, v3⟩ := H.list s.new u2
  obtain ⟨u4, h4, v4⟩ := scan1_run H (cs "new") s.new ((V u2).list s.new) { s with toc := (((V u).list s.cur).filter fun e => e.head? ≠ some 46 ∧ (V u1).isdir (pj s.cur e) = false).map (fun e => (stem s.colon e, pj (cs "cur") e)) |>.foldl (fun d p => put d p.1 p.2) [] } u3
  have b : ∀ d, scanDir W false ({ s with toc := d }, u2) = scan1 W (cs "new") s.new ((V u2).list s.new) ({ s with toc := d }, u3) := by intro d; unfold scanDir; rw [bind_of (self_run _)]; exact bind_of (low_of h3)
  rw [bind_of ((b _).trans h4)]
  obtain ⟨t, u5, h5, v5⟩ := H.now u4
  rw [bind_of (low_of h5)]
  refine ⟨t, u5, ?_, by rw [v5, v4, v3, v2, v1]⟩
  rw [set_run]; unfold table places names; rw [List.foldl_append, v3, v2, v1, ← hc, ← hn]
/-- After a refresh the table is that of the files. -/
theorem refresh_run (H : Reads W V) {s : Mdir} (hc : s.cur = pj s.path (cs "cur")) (hn : s.new = pj s.path (cs "new")) {u : U} (hf : Fresh (V u) s) :
    ∃ a b t u', refresh W (s, u) = (.ok (), { s with toc := table (V u) s, mcur := a, mnew := b, read := t }, u') ∧ V u' = V u := by
  unfold refresh
  obtain ⟨t, u1, h1, v1⟩ := H.now u
  rw [bind_of (low_of h1), bind_of (self_run _), ite_run]
  split
  · obtain ⟨u2, h2, v2⟩ := H.mt s.cur u1
    obtain ⟨u3, h3, v3⟩ := H.mt s.new u2
    have a : newer W true (s, u1) = (.ok (F64.gt ((V u).mt s.cur) s.mcur), { s with mcur := (V u).mt s.cur }, u2) := by
      unfold newer; rw [bind_of (self_run _)]; simp only [ite_true, Bool.false_eq_true, ite_false]; rw [bind_of (low_of h2), bind_of (set_run _ _), ret_run, v1]
    have b : newer W false ({ s with mcur := (V u).mt s.cur }, u2) = (.ok (F64.gt ((V u).mt s.new) s.mnew), { s with mcur := (V u).mt s.cur, mnew := (V u).mt s.new }, u3) := by
      unfold newer; rw [bind_of (self_run _)]; simp only [ite_true, Bool.false_eq_true, ite_false]; rw [bind_of (low_of h3), bind_of (set_run _ _), ret_run, v2, v1]
    rw [bind_of a, bind_of b, ite_run]; split
    · rename_i q; exact ⟨_, _, s.read, u3, by rw [ret_run, ← hf q.1 q.2], by rw [v3, v2, v1]⟩
    · obtain ⟨t', u4, h4, v4⟩ := rescan_run H (s := { s with mcur := (V u).mt s.cur, mnew := (V u).mt s.new }) hc hn u3
      exact ⟨_, _, t', u4, by rw [h4, v3, v2, v1]; rfl, by rw [v4, v3, v2, v1]⟩
  · obtain ⟨t', u4, h4, v4⟩ := rescan_run H hc hn u1
    exact ⟨s.mcur, s.mnew, t', u4, by rw [h4, v1], by rw [v4, v1]⟩
theorem place_real {v : View} {s : Mdir} (h : Real v s.path) {k p : T} (e : place v s k = some p) : v.has (pj s.path p) = true := by
  unfold place at e; obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 e
  have m := List.mem_reverse.1 (List.mem_of_find?_eq_some hq)
  unfold places names at m
  rcases List.mem_append.1 m with m | m
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 m; exact h _ (by simp) x (List.mem_filter.1 hx).1
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 m; exact h _ (by simp) x (List.mem_filter.1 hx).1
theorem lookup_run (H : Reads W V) {s : Mdir} {u : U} (h : Real (V u) s.path) (ht : s.toc = table (V u) s) {k p : T} (e : place (V u) s k = some p) :
    ∃ u', lookup W k (s, u) = (.ok p, s, u') ∧ V u' = V u := by
  obtain ⟨u1, h1, v1⟩ := H.has (pj s.path p) u; rw [place_real h e] at h1
  refine ⟨u1, ?_, v1⟩
  unfold lookup; rw [bind_of (self_run _)]; dsimp only; rw [ht, table_get, e]; dsimp only
  rw [bind_of (catch_ok (a := some p) (s' := (s, u1)) (by rw [bind_of (low_of h1)]; rfl))]; rfl
theorem there_run (H : Reads W V) {s : Mdir} : ∀ (l : List T) (u : U), Real (V u) s.path → s.toc = table (V u) s → (∀ k ∈ l, (place (V u) s k).isSome = true) → ∃ u', there W l (s, u) = (.ok l, s, u') ∧ V u' = V u
  | [], u, _, _, _ => ⟨u, rfl, rfl⟩
  | k :: l, u, h, ht, hl => by
    obtain ⟨p, e⟩ := Option.isSome_iff_exists.1 (hl k List.mem_cons_self)
    obtain ⟨u1, h1, v1⟩ := lookup_run H h ht e
    obtain ⟨u2, h2, v2⟩ := there_run H l u1 (by rw [v1]; exact h) (by rw [v1]; exact ht) (by rw [v1]; exact fun x m => hl x (List.mem_cons_of_mem _ m))
    refine ⟨u2, ?_, v2.trans v1⟩
    unfold there; rw [bind_of (catch_ok (a := true) (s' := (s, u1)) (by rw [bind_of h1]; rfl)), ite_run, ite_eq_left rfl, bind_of h2]; rfl
end
theorem keys_law : KeysLaw {} := by
  intro U F W V H s u hc hn h hf
  obtain ⟨a, b, t, u1, h1, v1⟩ := refresh_run H hc hn hf
  let s1 : Mdir := { s with toc := table (V u) s, mcur := a, mnew := b, read := t }
  have pl : ∀ v, places v s1 = places v s := fun _ => rfl
  have ht : s1.toc = table (V u1) s1 := by rw [v1]; rfl
  have hr : Real (V u1) s1.path := by rw [v1]; exact h
  obtain ⟨nd, mm⟩ := fold_keys (places (V u) s) [] (by simp)
  have some_ : ∀ k, (place (V u) s k).isSome = decide (k ∈ s1.toc.map (·.1)) := fun k => by rw [← table_get]; exact getD_some
  obtain ⟨u2, h2, v2⟩ := there_run H (s := s1) (s1.toc.map (·.1)) u1 hr ht (fun k m => by rw [v1]; exact (some_ k).trans (by simpa using m))
  refine ⟨s1.toc.map (·.1), s1, u2, ?_, v2.trans v1, nd, fun k => ?_, ?_, fun k => ?_, fun k => ?_⟩
  · show iterkeys W (s, u) = _
    unfold iterkeys; rw [bind_of h1, bind_of (self_run _)]; exact h2
  · refine (mm k).trans ?_
    unfold places; simp only [List.map_nil, List.not_mem_nil, false_or, List.map_append, List.map_map, List.mem_append, List.mem_map, Function.comp]
    constructor
    · rintro (⟨e, m, q⟩ | ⟨e, m, q⟩); exact ⟨e, .inl m, q⟩; exact ⟨e, .inr m, q⟩
    · rintro ⟨e, m | m, q⟩; exact .inl ⟨e, m, q⟩; exact .inr ⟨e, m, q⟩
  · show (len W (s, u)).1 = _
    unfold len; rw [bind_of h1, bind_of (self_run _), ret_run, List.length_map]
  · show (contains W k (s, u)).1 = _
    unfold contains; rw [bind_of h1, bind_of (self_run _), ret_run, getD_some]
  · show (getBytes W k (s1, u2)).1 = _
    have w : V u2 = V u := v2.trans v1
    unfold getBytes
    cases e : place (V u) s k with
    | some p =>
      obtain ⟨u3, h3, v3⟩ := lookup_run H (s := s1) (u := u2) (by rw [v2]; exact hr) (by rw [v2]; exact ht) (k := k) (p := p) (by rw [w]; exact e)
      obtain ⟨f, x, y, z, o1, o2, o3⟩ := H.open_ (pj s.path p) u3 (by rw [v3, w]; exact place_real h e)
      rw [bind_of h3, bind_of (self_run _), bind_of (low_of o1)]
      unfold finallyX
      have q : (do let b ← low (W.read f (-1)); return unl W.linesep b : DM U B) (s1, x) = (.ok (unl W.linesep ((V u).data (pj s.path p))), s1, y) := by rw [bind_of (low_of o2), v3, w]; rfl
      simp only [q, low_of o3]
    | none =>
      have l1 : ∃ x, lookup W k (s1, u2) = (.error (missing k), x) := by
        obtain ⟨a', b', t', u3, h3, v3⟩ := refresh_run H (s := s1) hc hn (u := u2) (by rw [w]; exact fun _ _ => rfl)
        have g : getD_ s1.toc k = none := (table_get _ _ _).trans e
        have g' : getD_ (table (V u2) s1) k = none := by rw [w]; exact g
        unfold lookup; rw [bind_of (self_run _)]; dsimp only; rw [g]; dsimp only; rw [bind_of (ret_run _ _)]; dsimp only
        rw [bind_of h3, bind_of (self_run _)]; dsimp only; rw [g']; exact ⟨_, rfl⟩
      obtain ⟨x, l1⟩ := l1
      rw [bind_run, l1]

/-! ### clean -/

/-- Without the files `ps` -/
def View.dels (v : View) (ps : List T) : View := { v with has := fun q => if q ∈ ps then false else v.has q, list := fun d => (v.list d).filter fun e => pj d e ∉ ps }
theorem dels_nil (v : View) : v.dels [] = v := by unfold View.dels; simp only [List.not_mem_nil, ite_false, not_false_eq_true, decide_true]; congr 1; funext d; exact List.filter_eq_self.2 fun _ _ => rfl
theorem dels_cons (v : View) (p : T) (ps : List T) : (v.del p).dels ps = v.dels (p :: ps) := by
  unfold View.dels View.del; simp only [List.filter_filter, List.mem_cons, not_or]
  congr 1
  · funext d; refine List.filter_congr fun e _ => ?_; simp [Bool.and_comm]
  · funext q; by_cases a : q = p <;> by_cases b : q ∈ ps <;> simp [a, b]
/-- The time of the last access can be asked for, and a file that is there can be removed; nothing else changes then. -/
structure Cleans {U F : Type} (W : MdW U F) (V : U → View) : Prop extends Reads W V where
  at_ : ∀ p u, ∃ u', W.atime p u = (.ok ((V u).at_ p), u') ∧ V u' = V u
  rm : ∀ p u, (V u).has p = true → ∃ u', W.remove p u = (.ok (), u') ∧ V u' = (V u).del p
/-- The paths of the files in tmp whose last access is more than 36 hours before `t` -/
def old (v : View) (t : F64) (d : T) : List T := (v.list d).filterMap fun e => if F64.gt (F64.sub t (v.at_ (pj d e))) (F64.ofInt (36 * 60 * 60)) = true then some (pj d e) else none
/-- After `clean` the directories hold what they held, but for the files in tmp that are older than 36 hours. -/
def CleanLaw (G : MdFns) : Prop := ∀ (U F : Type) (W : MdW U F) (V : U → View), Cleans W V → ∀ (s : Mdir) (u u0 : U) (t : F64), W.now u = (.ok t, u0) →
  let d := pj s.path (cs "tmp")
  (∀ e ∈ (V u).list d, (V u).has (pj d e) = true) → (((V u).list d).map (pj d)).Nodup →
  ∃ u', G.clean W () (s, u) = (.ok (), s, u') ∧ V u' = (V u).dels (old (V u) t d)
theorem cleanAll_run {U F : Type} {W : MdW U F} {V : U → View} (H : Cleans W V) (t : F64) (d : T) (s : Mdir) (v : View) : ∀ (l : List T) (u : U), (∀ p, (V u).at_ p = v.at_ p) → (∀ e ∈ l, (V u).has (pj d e) = true) → (l.map (pj d)).Nodup →
    ∃ u', cleanAll W t d l (s, u) = (.ok (), s, u') ∧ V u' = (V u).dels (l.filterMap fun e => if F64.gt (F64.sub t (v.at_ (pj d e))) (F64.ofInt (36 * 60 * 60)) = true then some (pj d e) else none)
  | [], u, _, _, _ => ⟨u, rfl, (dels_nil _).symm⟩
  | e :: l, u, ha, hh, hd => by
    obtain ⟨u1, h1, v1⟩ := H.at_ (pj d e) u
    rw [List.map_cons, List.nodup_cons] at hd
    unfold cleanAll; rw [bind_of (low_of h1), ha]; unfold fl
    by_cases c : F64.gt (F64.sub t (v.at_ (pj d e))) (F64.ofInt (36 * 60 * 60)) = true
    · obtain ⟨u2, h2, v2⟩ := H.rm (pj d e) u1 (by rw [v1]; exact hh e List.mem_cons_self)
      obtain ⟨u3, h3, v3⟩ := cleanAll_run H t d s v l u2 (fun p => by rw [v2, v1]; exact ha p) (fun x m => by
        rw [v2, v1]; show (if pj d x = pj d e then false else (V u).has (pj d x)) = true
        rw [ite_eq_right (fun q : pj d x = pj d e => hd.1 (q ▸ List.mem_map_of_mem m))]; exact hh x (List.mem_cons_of_mem _ m)) hd.2
      refine ⟨u3, ?_, ?_⟩
      · rw [ite_eq_left (by simpa using c)] ; simp only [bind_run, low_of h2]; exact h3
      · rw [v3, v2, v1, dels_cons, List.filterMap_cons_some (by rw [ite_eq_left c])]
    · obtain ⟨u3, h3, v3⟩ := cleanAll_run H t d s v l u1 (fun p => by rw [v1]; exact ha p) (fun x m => by rw [v1]; exact hh x (List.mem_cons_of_mem _ m)) hd.2
      refine ⟨u3, ?_, ?_⟩
      · rw [ite_eq_right (by simpa using c)]; exact h3
      · rw [v3, v1, List.filterMap_cons_none (by rw [ite_eq_right c])]
theorem clean_law : CleanLaw {} := by
  intro U F W V H s u u0 t ht d hh hd
  have v0 : V u0 = V u := by obtain ⟨t', u', a, b⟩ := H.now u; rw [ht] at a; injection a with _ a; rw [a]; exact b
  obtain ⟨u1, h1, v1⟩ := H.list d u0
  obtain ⟨u2, h2, v2⟩ := cleanAll_run H t d s (V u) ((V u).list d) u1 (fun p => by rw [v1, v0]) (by rw [v1, v0]; exact hh) hd
  refine ⟨u2, ?_, by rw [v2, v1, v0]; rfl⟩
  show clean W (s, u) = _
  unfold clean; rw [bind_of (low_of ht), bind_of (self_run _)]; dsimp only; rw [bind_of (low_of h1), v0]; exact h2

/-! ### Info and flags -/

/-- `m` keeps the path and the separator of the mailbox. -/
def Kp {U α : Type} (m : DM U α) : Prop := ∀ s, (m s).2.1.path = s.1.path ∧ (m s).2.1.colon = s.1.colon
section
variable {U F : Type} (W : MdW U F)
theorem kp_ret {α : Type} (a : α) : Kp (pure a : DM U α) := fun _ => ⟨rfl, rfl⟩
theorem kp_raise {α : Type} (e : PyExc) : Kp (raise e : DM U α) := fun _ => ⟨rfl, rfl⟩
theorem kp_self : Kp (self_ : DM U Mdir) := fun _ => ⟨rfl, rfl⟩
theorem kp_low {α : Type} (m : M U α) : Kp (low m : DM U α) := fun s => by unfold low; cases h : m s.2; exact ⟨rfl, rfl⟩
theorem kp_set {f : Mdir → Mdir} (h : ∀ s, (f s).path = s.path ∧ (f s).colon = s.colon) : Kp (set_ f : DM U Unit) := fun s => h s.1
theorem kp_bind {α β : Type} {m : DM U α} {f : α → DM U β} (a : Kp m) (b : ∀ x, Kp (f x)) : Kp (m >>= f) := fun s => by
  rw [bind_run]; have := a s; revert this; rcases m s with ⟨_ | x, s'⟩
  · exact id
  · intro h; have := b x s'; exact ⟨this.1.trans h.1, this.2.trans h.2⟩
theorem kp_ite {α : Type} {c : Prop} [Decidable c] {a b : DM U α} (h : Kp a) (g : Kp b) : Kp (if c then a else b) := by split; exact h; exact g
theorem kp_scan (sub dir : T) : ∀ l, Kp (scan1 W sub dir l)
  | [] => kp_ret ()
  | e :: l => kp_ite (kp_scan sub dir l) (kp_bind (kp_low _) fun _ => kp_ite (kp_scan sub dir l) (kp_bind (kp_set fun _ => ⟨rfl, rfl⟩) fun _ => kp_scan sub dir l))
theorem kp_scanDir (c : Bool) : Kp (scanDir W c) := kp_bind kp_self fun _ => kp_bind (kp_low _) fun _ => kp_scan W _ _ _
theorem kp_newer (c : Bool) : Kp (newer W c) := kp_bind kp_self fun _ => kp_bind (kp_low _) fun _ => kp_bind (kp_set fun _ => by split <;> exact ⟨rfl, rfl⟩) fun _ => kp_ret _
theorem kp_rescan : Kp (rescan W) := kp_bind (kp_set fun _ => ⟨rfl, rfl⟩) fun _ => kp_bind (kp_scanDir W _) fun _ => kp_bind (kp_scanDir W _) fun _ => kp_bind (kp_low _) fun _ => kp_set fun _ => ⟨rfl, rfl⟩
theorem kp_refresh : Kp (refresh W) := kp_bind (kp_low _) fun _ => kp_bind kp_self fun _ => kp_ite (kp_bind (kp_newer W _) fun _ => kp_bind (kp_newer W _) fun _ => kp_ite (kp_ret _) (kp_rescan W)) (kp_rescan W)
variable {W}
/-- A look-up that returns gives what the table then has; the path and the separator stay. -/
theorem lookup_post {k p : T} {s s' : Mdir × U} (h : lookup W k s = (.ok p, s')) : getD_ s'.1.toc k = some p ∧ s'.1.path = s.1.path ∧ s'.1.colon = s.1.colon := by
  have t : Tries (lookup W k s) (fun p s' => getD_ s'.1.toc k = some p ∧ s'.1.path = s.1.path ∧ s'.1.colon = s.1.colon) fun _ _ => True := by
    rw [lookup_iff]; unfold LookupIs
    have r : ∀ u, RefreshIs W (fun _ _ => True) (s.1, u) fun _ s' => match getD_ s'.1.toc k with | some p => getD_ s'.1.toc k = some p ∧ s'.1.path = s.1.path ∧ s'.1.colon = s.1.colon | none => True := by
      intro u; rw [← refresh_iff]; have q := kp_refresh W (s.1, u); revert q; rcases refresh W (s.1, u) with ⟨_ | x, s'⟩
      · intro _; rw [tries_error]; trivial
      · intro q; rw [tries_ok]; show match getD_ s'.1.toc k with | some p => _ | none => True
        cases e : getD_ s'.1.toc k with | none => trivial | some p => exact ⟨rfl, q.1, q.2⟩
    dsimp only
    cases e : getD_ s.1.toc k with
    | none => exact r s.2
    | some p =>
      dsimp only; show Tries (W.exists_ (pj s.1.path p) s.2) _ _
      rcases W.exists_ (pj s.1.path p) s.2 with ⟨x | b, u⟩
      · rw [tries_error]; show if W.isA "KeyError" x = true then _ else _
        split; exact r u; trivial
      · rw [tries_ok]; show if b = true then _ else _
        split; exact ⟨e, rfl, rfl⟩; exact r u
  rw [h, tries_ok] at t; exact t
/-- What the table has for the key after `set_info` -/
theorem setInfo_post {k i : T} {s s' : Mdir × U} (h : setInfo W k (.inl i) s = (.ok (), s')) : ∃ o, getD_ s'.1.toc k = some (stem s'.1.colon o ++ if i = [] then [] else s'.1.colon :: i) ∧ s'.1.colon = s.1.colon := by
  unfold setInfo at h; dsimp only at h; rw [bind_run] at h
  cases hl : lookup W k s with
  | mk r s1 =>
    rw [hl] at h
    cases r with
    | error e => simp at h
    | ok p =>
      obtain ⟨a, b, c⟩ := lookup_post hl
      have e : first s1.1.colon p ++ (if i ≠ [] then s1.1.colon :: i else []) = stem s1.1.colon p ++ if i = [] then [] else s1.1.colon :: i := by rw [first_stem]; by_cases c : i = [] <;> simp [c]
      dsimp only at h; rw [bind_of (self_run _)] at h; rw [e, ite_run] at h
      refine ⟨p, ?_⟩
      generalize en : (stem s1.1.colon p ++ if i = [] then [] else s1.1.colon :: i) = nw at h
      by_cases q : nw = p
      rw [ite_eq_left q] at h
      rotate_left
      rw [ite_eq_right q] at h
      rotate_left
      · rw [ret_run] at h; injection h with _ h; subst h; exact ⟨by rw [en, q]; exact a, c⟩
      · rw [bind_run] at h; revert h; unfold low
        rcases W.rename _ _ s1.2 with ⟨_ | _, u⟩
        · intro h; simp at h
        · intro h; dsimp only at h; rw [set_run] at h; injection h with _ h; subst h
          exact ⟨by dsimp only; rw [put_get, ite_eq_left rfl, en], c⟩
theorem after_app (c : Nat) (a i : T) : after c (a ++ c :: i) = if c ∈ i then after c i else i := by
  unfold after; rw [List.reverse_append, List.reverse_cons, List.append_assoc, List.takeWhile_append]
  by_cases h : c ∈ i
  · rw [ite_eq_left h, ite_eq_right]
    intro q
    have k := List.takeWhile_append_dropWhile (p := fun a => decide (a ≠ c)) (l := i.reverse)
    have z : i.reverse.dropWhile (fun a => decide (a ≠ c)) = [] := by
      have := congrArg List.length k; rw [List.length_append] at this; exact List.eq_nil_of_length_eq_zero (by omega)
    rw [z, List.append_nil] at k
    have m : c ∈ i.reverse.takeWhile (fun a => decide (a ≠ c)) := by rw [k]; simpa using h
    have := tw_mem m; simp at this
  · have q : i.reverse.takeWhile (fun a => decide (a ≠ c)) = i.reverse := tw_self fun a m => by simp at m ⊢; intro e; exact h (e ▸ m)
    rw [ite_eq_right h, ite_eq_left (by rw [q])]; simp
/-- `get_info` when the file of the table is there -/
theorem getInfo_run {k p : T} {s : Mdir × U} (h : getD_ s.1.toc k = some p) (ex : ∃ u, W.exists_ (pj s.1.path p) s.2 = (.ok true, u)) : ∃ x, getInfo W k s = (.ok (if s.1.colon ∈ p then after s.1.colon p else []), x) := by
  obtain ⟨u, ex⟩ := ex
  have l : lookup W k s = (.ok p, s.1, u) := by
    unfold lookup; rw [bind_of (self_run _), h]
    rw [bind_of (catch_ok (a := some p) (s' := (s.1, u)) (by rw [bind_of (low_of ex)]; rfl))]; rfl
  unfold getInfo; rw [bind_of l, bind_of (self_run _), ite_run, last_after]
  exact ⟨_, by split <;> rfl⟩
end
/-- The file for the key is there when it is asked for next. -/
def There {U F : Type} (W : MdW U F) (k : T) (s : Mdir × U) : Prop := ∀ p, getD_ s.1.toc k = some p → ∃ u, W.exists_ (pj s.1.path p) s.2 = (.ok true, u)
/-- After `set_info(k, i)`, `get_info(k)` is `i`; but if there is a separator in `i`, only what is behind the last one. After `set_flags(k, f)`, `get_flags(k)` is the characters of `f`, each once, sorted. After `add_flag(k, f)` it is so for those that `get_flags(k)` gave before and those of `f`. -/
def InfoLaw (G : MdFns) : Prop := ∀ (U F : Type) (W : MdW U F) (k f : T) (s s' : Mdir × U),
  (G.setInfo W (k, .inl f) s = (.ok (), s') → There W k s' → (G.info W k s').1 = .ok (if s.1.colon ∈ f then after s.1.colon f else f)) ∧
  (s.1.colon ∉ cs "2," ++ f → G.setFlags W (k, .inl f) s = (.ok (), s') → There W k s' → ∃ r, Flags f r ∧ (G.flags W k s').1 = .ok r) ∧
  ∀ g s1, G.flags W k s = (.ok g, s1) → s.1.colon ∉ cs "2," ++ g ++ f → G.addFlag W (k, .inl f) s = (.ok (), s') → There W k s' → ∃ r, Flags (g ++ f) r ∧ (G.flags W k s').1 = .ok r
theorem setInfo_back {U F : Type} {W : MdW U F} {k f : T} {s s' : Mdir × U} (h : setInfo W k (.inl f) s = (.ok (), s')) (t : There W k s') : ∃ x, getInfo W k s' = (.ok (if s.1.colon ∈ f then after s.1.colon f else f), x) := by
  obtain ⟨o, g, c⟩ := setInfo_post h
  obtain ⟨x, e⟩ := getInfo_run g (t _ g)
  refine ⟨x, e.trans ?_⟩
  rw [c]; by_cases z : f = []
  · subst z; have : s.1.colon ∉ stem s.1.colon o := fun m => by have := tw_mem m; simp at this
    simp [this]
  · rw [ite_eq_right z, ite_eq_left (by simp), after_app]
theorem setFlags_back {U F : Type} {W : MdW U F} {k f : T} {s s' : Mdir × U} (c : s.1.colon ∉ cs "2," ++ f) (h : setFlags W k (.inl f) s = (.ok (), s')) (t : There W k s') : ∃ r, Flags f r ∧ (getFlags W k s').1 = .ok r := by
  refine ⟨_, flags_sort f, ?_⟩
  obtain ⟨x, e⟩ := setInfo_back h t
  have n : s.1.colon ∉ cs "2," ++ sortN (uniq f) := fun m => c (by
    rcases List.mem_append.1 m with m | m; exact List.mem_append_left _ m; exact List.mem_append_right _ (((flags_sort f).2.2 _).1 m))
  rw [ite_eq_right n] at e
  unfold getFlags; rw [bind_of e, ite_run, ite_eq_left (by simp [List.isPrefixOf_iff_prefix])]; rfl
theorem kp_catch {U α : Type} {c : PyExc → Bool} {m : DM U α} {g : PyExc → DM U α} (a : Kp m) (b : ∀ e, Kp (g e)) : Kp (catch_ c m g) := fun s => by
  have q := a s; unfold catch_ tryX; revert q
  rcases m s with ⟨e | x, s'⟩
  · intro q; dsimp only
    cases c e with
    | false => exact q
    | true => have := b e s'; exact ⟨this.1.trans q.1, this.2.trans q.2⟩
  · exact id
theorem kp_lookup {U F : Type} (W : MdW U F) (k : T) : Kp (lookup W k) := by
  unfold lookup; refine kp_bind kp_self fun s => kp_bind ?_ fun r => ?_
  · split
    · exact kp_ret _
    · exact kp_catch (kp_bind (kp_low _) fun _ => kp_ite (kp_ret _) (kp_ret _)) fun _ => kp_ret _
  · split
    · exact kp_ret _
    · refine kp_bind (kp_refresh W) fun _ => kp_bind kp_self fun _ => ?_
      split; exact kp_ret _; exact kp_raise _
theorem info_law : InfoLaw {} := by
  intro U F W k f s s'
  refine ⟨fun h t => ?_, setFlags_back, fun g s1 hg c h t => ?_⟩
  · obtain ⟨x, e⟩ := setInfo_back h t; exact congrArg Prod.fst e
  · have kc : s1.1.colon = s.1.colon := by
      have q : Kp (getFlags W k) := kp_bind (kp_bind (kp_lookup W k) fun _ => kp_bind kp_self fun _ => kp_ite (kp_ret _) (kp_ret _)) fun _ => kp_ite (kp_ret _) (kp_ret _)
      have := (q s).2; rw [show getFlags W k s = _ from hg] at this; exact this
    have h : setFlags W k (.inl (uniq (g ++ f))) s1 = (.ok (), s') := by rw [← h]; show _ = (getFlags W k >>= _) s; rw [bind_of hg]
    have n : s1.1.colon ∉ cs "2," ++ uniq (g ++ f) := by
      rw [kc]; intro m
      rw [List.append_assoc] at c
      rcases List.mem_append.1 m with m | m
      · exact c (List.mem_append_left _ m)
      · exact c (List.mem_append_right _ (uniq_mem.1 m))
    obtain ⟨r, fr, e⟩ := setFlags_back n h t
    exact ⟨r, ⟨fr.1, fr.2.1, fun x => (fr.2.2 x).trans uniq_mem⟩, e⟩
end PyLean.TextLibs.Mb.Md

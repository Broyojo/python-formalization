import PyLean.TextLibs.Ta.FormatSpec

/-!
A header that was written is read with the same values.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Ta

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)

/-- The text has an encoding of at most `n` bytes, none of them 0, that is decoded to the same text. -/
def TextFits (C : Codec) (s : T) (n : Nat) : Prop := ∃ b, C.enc s = .ok b ∧ 0 ∉ b ∧ b.length ≤ n ∧ C.dec b = .ok s
theorem text_back {C : Codec} {s : T} {n : Nat} (h : TextFits C s n) : ∃ b, stn C (some s) n = .ok b ∧ nts C b = .ok s := by
  obtain ⟨b, h1, h2, h3, h4⟩ := h
  refine ⟨_, stn_spec.2.2 C s n b h1, ?_⟩
  rw [List.take_append, List.take_of_length_le h3, List.take_replicate, Nat.min_eq_left (by omega)]
  cases k : n - b.length with
  | zero => rw [List.replicate_zero, List.append_nil, nts_spec.1 _ _ h2, h4]
  | succ k => rw [List.replicate_succ, nts_spec.2 _ _ _ h2, h4]
/-- What a member with these values is when it was read. Its checksum is some number; what a header does not have is as `__init__` leaves it. -/
def readBack {F : Type} (dc : Bool) (name pre : T) (mode uid gid size mtime : Int) (ty : B) (link uname gname : T) (major minor ck : Int) : TI F :=
  let ty' := typeRead dc ty name
  ⟨nameRead ty' name pre, some mode, some uid, some gid, size, .int mtime, ck, ty', link, some uname, some gname, major, minor, 0, 0, [], none, none, none, none⟩
def isDevB (ty : B) : Bool := ty = [51] ∨ ty = [52]
/-- `_create_header`, then `_frombuf` -/
def HeaderLaw (F : Type) (w : Txt → Info → Int → T → T → Py B) (r : Txt → B → T → T → Bool → Py (TI F)) : Prop :=
  ∀ (W : Txt) (e er : T) (fmt : Int) (name link uname gname pre : T) (mode uid gid size mtime major minor : Int) (ck : Option Int) (ty magic : B), let C := W.codec e er
    C.Bytes → TextFits C name 100 → TextFits C link 100 → TextFits C uname 32 → TextFits C gname 32 → TextFits C pre 155 → InField 8 fmt uid → InField 8 fmt gid → InField 12 fmt size → InField 12 fmt mtime → (isDevB ty = true → InField 8 fmt major ∧ InField 8 fmt minor) →
    ty.length = 1 → magic.length = 8 → (∀ c ∈ ty ++ magic, c < 256) → ty ≠ [83] →
    ∃ b, w W ⟨some name, some (some mode), some (.int uid), some (.int gid), some (.int size), some (.int mtime), ck, some (some ty), some link, some (some uname), some (some gname), some major, some minor, some magic, some pre⟩ fmt e er = .ok b ∧ b.length = 512 ∧
      ∃ ck', ∀ dc, r W b e er dc = .ok (readBack dc name pre (mode % 4096) uid gid size mtime ty link uname gname (if isDevB ty = true then major else 0) (if isDevB ty = true then minor else 0) ck')
theorem header_law {F : Type} : HeaderLaw F createHeader frombuf' := by
  intro W e er fmt name link uname gname pre mode uid gid size mtime major minor ck ty magic; dsimp only
  intro hC hn hl hu hg hp iu ig is im dv t1 m8 tb t83
  obtain ⟨bn, wn, rn⟩ := text_back hn; obtain ⟨bl, wl, rl⟩ := text_back hl; obtain ⟨bu, wu, ru⟩ := text_back hu; obtain ⟨bg, wg, rg⟩ := text_back hg; obtain ⟨bp, wp, rp⟩ := text_back hp
  have mr : InField 8 fmt (andI mode 0o7777) := .inl (by rw [andI_12]; have : (8 : Int) ^ (8 - 1) = 2097152 := by decide
                                                         rw [this]; omega)
  obtain ⟨bm, wm, lm, rm⟩ := (number_law _ 8 fmt (by decide)).1 mr
  obtain ⟨bi, wi, li, ri⟩ := (number_law _ 8 fmt (by decide)).1 iu
  obtain ⟨bj, wj, lj, rj⟩ := (number_law _ 8 fmt (by decide)).1 ig
  obtain ⟨bs, ws, ls, rs⟩ := (number_law _ 12 fmt (by decide)).1 is
  obtain ⟨bt, wt, lt, rt⟩ := (number_law _ 12 fmt (by decide)).1 im
  have dev : ∀ x : Int, (isDevB ty = true → InField 8 fmt x) → ∃ b, (if some (some ty) = some (some [51]) ∨ some (some ty) = some (some [52]) then itn (.int x) 8 fmt else .ok (List.replicate 8 0)) = .ok b ∧ b.length = 8 ∧ nti b = .ok (if isDevB ty = true then x else 0) := by
    intro x hx
    have c : (some (some ty) = some (some [51]) ∨ some (some ty) = some (some [52])) ↔ isDevB ty = true := by simp [isDevB]
    by_cases d : isDevB ty = true
    · obtain ⟨b, h1, h2, h3⟩ := (number_law x 8 fmt (by decide)).1 (hx d); exact ⟨b, by rw [if_pos (c.2 d), h1], h2, by rw [if_pos d, h3]⟩
    · exact ⟨List.replicate 8 0, by rw [if_neg fun h => d (c.1 h)], rfl, by rw [if_neg d]; decide +kernel⟩
  obtain ⟨b1, w1, l1, r1⟩ := dev major fun h => (dv h).1
  obtain ⟨b2, w2, l2, r2⟩ := dev minor fun h => (dv h).2
  have P : partsOf (W.codec e er) ⟨some name, some (some mode), some (.int uid), some (.int gid), some (.int size), some (.int mtime), ck, some (some ty), some link, some (some uname), some (some gname), some major, some minor, some magic, some pre⟩ fmt = ⟨.ok b1, .ok b2, .ok ty, .ok bn, .ok bm, .ok bi, .ok bj, .ok bs, .ok bt, .ok bl, .ok bu, .ok bg, .ok bp⟩ := by
    unfold partsOf; simp only [Option.getD_some, wn, wl, wu, wg, wp, wm, wi, wj, ws, wt, w1, w2]
  obtain ⟨ds, d1, d2, d3, H⟩ := (header_spec W _ fmt e er hC).2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ P rfl t1 m8 tb
  let k : Block := ⟨bn, bm, bi, bj, bs, bt, ds ++ [0, 32], ty, bl, magic, bu, bg, b1, b2, bp, List.replicate 12 0⟩
  have kb : bn ++ bm ++ bi ++ bj ++ bs ++ bt ++ (ds ++ [0, 32]) ++ (ty ++ bl ++ magic ++ bu ++ bg ++ b1 ++ b2 ++ bp ++ List.replicate 12 0) = k.bytes := by show _ = bn ++ bm ++ bi ++ bj ++ bs ++ bt ++ (ds ++ [0, 32]) ++ ty ++ bl ++ magic ++ bu ++ bg ++ b1 ++ b2 ++ bp ++ List.replicate 12 0; simp only [List.append_assoc]
  have kok : k.Ok := ⟨stn_len wn, lm, li, lj, ls, lt, by show (ds ++ [0, 32]).length = 8; rw [List.length_append, d1]; rfl, t1, stn_len wl, m8, stn_len wu, stn_len wg, l1, l2, stn_len wp, rfl⟩
  dsimp only at H; simp only [Option.getD_some] at H d3; rw [kb] at H
  refine ⟨_, H, (k.fields kok).2.2.2.2.2.2.2.2.2.2.2.2.2.2, (oval ds : Int), fun dc => ?_⟩
  have nz : k.bytes ≠ List.replicate 512 0 := by
    intro h
    obtain ⟨d, hd⟩ : ∃ d, d ∈ ds := by cases ds with | nil => cases d1 | cons a _ => exact ⟨a, List.mem_cons_self⟩
    have m : d ∈ k.bytes := by rw [← kb]; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ hd))
    rw [h] at m; have := (List.mem_replicate.1 m).2; have := (d2 d hd).1; omega
  have ckr : nti (ds ++ [0, 32]) = .ok (oval ds : Int) := nti_digits (by intro h; rw [h] at d1; cases d1) d2 _ (.inr ⟨[32], rfl⟩)
  have cks := chksum_spec.1 (bn ++ bm ++ bi ++ bj ++ bs ++ bt) (ds ++ [0, 32]) (ty ++ bl ++ magic ++ bu ++ bg ++ b1 ++ b2 ++ bp ++ List.replicate 12 0) [] (by simp only [List.length_append, stn_len wn, lm, li, lj, ls, lt]) (by rw [List.length_append, d1]; rfl) (by simp only [List.length_append, List.length_replicate, t1, stn_len wl, m8, stn_len wu, stn_len wg, l1, l2, stn_len wp])
  rw [List.append_nil, kb] at cks
  rw [andI_12] at rm
  have t83' : typeRead dc ty name ≠ [83] := by unfold typeRead; split; · decide
                                               · exact t83
  exact ((frombuf_spec W e er dc).2.2.2 k kok nz).2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ckr cks (.inl (by rw [d3, Int.natCast_add]; rfl)) rn rm ri rj rs rt rl ru rg r1 r2 rp |>.1 t83'

/-! ### `tobuf`, then `frombuf` -/

/-- without `/` at the end -/
def bare (n : T) : T := (n.reverse.dropWhile (· = 47)).reverse
theorem bare_app (a b : T) : bare (a ++ bare b) = bare (a ++ b) := by
  unfold bare; congr 1; simp only [List.reverse_append, List.reverse_reverse]
  generalize b.reverse = l
  induction l with
  | nil => rfl
  | cons c l ih => rw [List.dropWhile_cons]; split
                   · next h => rw [ih, List.cons_append, List.dropWhile_cons, if_pos h]
                   · rfl
theorem bare_slash (a : T) : bare (a ++ [47]) = bare a := by unfold bare; simp [List.reverse_append]
/-- The name in the header: that of a directory has a `/` at its end. -/
def nameOut (ty : B) (name : T) : T := if ty = [53] ∧ name.getLast? ≠ some 47 then name ++ [47] else name
/-- The name has room: in 100 bytes; or, in ustar, in two parts, the first of which is not empty. -/
def NameFits (W : Txt) (e er : T) (fmt : Int) (n : T) : Prop := TextFits (W.codec e er) n 100 ∨ fmt = 0 ∧ ∃ b p m, W.enc e er n = .ok b ∧ 100 < b.length ∧ posixSplit W n e er = .ok (p, m) ∧ TextFits (W.codec e er) p 155 ∧ TextFits (W.codec e er) m 100 ∧ p ≠ []
/-- `tobuf` in format 0 or 1, then `frombuf` with the same encoding -/
def BackLaw (F : Type) (fits : Txt → T → T → Int → T → Prop) (w : Txt → TI F → Int → T → T → Py B) (r : Txt → B → T → T → Py (TI F)) : Prop :=
  ∀ (W : Txt) (e er : T) (fmt : Int) (t : TI F) (mode uid gid mtime : Int) (uname gname : T), let C := W.codec e er
    fmt = 0 ∨ fmt = 1 → t.mode = some mode → t.uid = some uid → t.gid = some gid → t.mtime = .int mtime → t.uname = some uname → t.gname = some gname →
    C.Bytes → C.dec [] = .ok [] → fits W e er fmt (nameOut t.type t.name) → TextFits C t.linkname 100 → TextFits C uname 32 → TextFits C gname 32 → InField 8 fmt uid → InField 8 fmt gid → InField 12 fmt t.size → InField 12 fmt mtime → (isDevB t.type = true → InField 8 fmt t.devmajor ∧ InField 8 fmt t.devminor) →
    t.type.length = 1 → (∀ c ∈ t.type, c < 256) → t.type ∉ ([[83], [76], [75]] : List B) → (t.type = [0] → t.name.getLast? ≠ some 47) →
    ∃ b, w W t fmt e er = .ok b ∧ b.length = 512 ∧ ∃ (n : T) (ck : Int), (if t.type = [53] then bare n = bare t.name else n = t.name) ∧
      r W b e er = .ok ⟨n, some (mode % 4096), some uid, some gid, t.size, .int mtime, ck, t.type, t.linkname, some uname, some gname, if isDevB t.type = true then t.devmajor else 0, if isDevB t.type = true then t.devminor else 0, 0, 0, [], none, none, none, none⟩
theorem fits_empty {C : Codec} (hC : C.Bytes) (hd : C.dec [] = .ok []) {n : Nat} : TextFits C [] n := ⟨[], hC.1, by simp, by simp, hd⟩
theorem back_law {F : Type} : BackLaw F NameFits tobuf frombuf := by
  intro W e er fmt t mode uid gid mtime uname gname; dsimp only
  intro hf h1 h2 h3 h4 h5 h6 hC hd hn hl hu hg iu ig is im dv t1 tb tk t0
  have t83 : t.type ≠ [83] := fun h => tk (by simp [h])
  have gi : getInfo t = ⟨some (nameOut t.type t.name), some (some (mode % 4096)), some (.int uid), some (.int gid), some (.int t.size), some (.int mtime), some t.chksum, some (some t.type), some t.linkname, some (some uname), some (some gname), some t.devmajor, some t.devminor, none, none⟩ := by
    rw [getInfo_spec]; unfold nameOut; simp only [h1, h2, h3, h4, h5, h6, numOf, Option.map_some]
  have ts := tobuf_spec W t fmt e er; dsimp only at ts
  rw [if_neg (by rw [h1]; simp), if_neg (by rw [h2]; simp), if_neg (by rw [h3]; simp), if_neg (by rw [h4]; simp), if_neg (by rw [h5]; simp), if_neg (by rw [h6]; simp), gi] at ts
  have m44 : mode % 4096 % 4096 = mode % 4096 := by omega
  have nameOk : ∀ m p : T, (p = [] ∧ m = nameOut t.type t.name ∨ p ≠ [] ∧ nameOut t.type t.name = p ++ 47 :: m) → (if t.type = [53] then bare (nameRead t.type m p) = bare t.name else nameRead t.type m p = t.name) := by
    intro m p h
    have no : t.type = [53] → bare (nameOut t.type t.name) = bare t.name := by intro c; unfold nameOut; split; · exact bare_slash _
                                                                               · rfl
    have nn : t.type ≠ [53] → nameOut t.type t.name = t.name := fun c => by unfold nameOut; rw [if_neg fun h => c h.1]
    have nk : t.type ≠ [76] ∧ t.type ≠ [75] ∧ t.type ≠ [83] := ⟨fun h => tk (by simp [h]), fun h => tk (by simp [h]), t83⟩
    rcases h with ⟨rfl, rfl⟩ | ⟨hp, hs⟩
    · unfold nameRead; simp only [ne_eq, not_true_eq_false, false_and, if_false]
      by_cases c : t.type = [53]
      · rw [if_pos c, if_pos c]; have := bare_app [] (nameOut t.type t.name); rw [List.nil_append, List.nil_append] at this; exact this.trans (no c)
      · rw [if_neg c, if_neg c]; exact nn c
    · have cnd : p ≠ [] ∧ t.type ≠ [76] ∧ t.type ≠ [75] ∧ t.type ≠ [83] := ⟨hp, nk⟩
      unfold nameRead; dsimp only; rw [if_pos cnd]
      by_cases c : t.type = [53]
      · rw [if_pos c, if_pos c, ← no c, hs]; have := bare_app (p ++ [47]) m; rw [List.append_assoc, List.append_assoc] at this; exact this
      · rw [if_neg c, if_neg c, ← hs]; exact nn c
  have tr : ∀ m p : T, (p = [] ∧ m = nameOut t.type t.name ∨ p ≠ [] ∧ nameOut t.type t.name = p ++ 47 :: m) → typeRead true t.type m = t.type := by
    intro m p h; unfold typeRead; rw [if_neg]; rintro ⟨_, c, d⟩
    have nn : nameOut t.type t.name = t.name := by unfold nameOut; rw [if_neg]; rw [c]; rintro ⟨h, _⟩; cases h
    rw [nn] at h; apply t0 c
    rcases h with ⟨_, rfl⟩ | ⟨_, hs⟩
    · exact d
    · rw [hs, List.getLast?_append]; cases m with
      | nil => cases d
      | cons a m => rw [List.getLast?_cons_cons, d]; rfl
  have step : ∀ (m p : T) (f : Int) (pr : Option T) (mg : B), f = fmt → pr.getD [] = p → mg.length = 8 → (∀ c ∈ mg, c < 256) → TextFits (W.codec e er) m 100 → TextFits (W.codec e er) p 155 → (p = [] ∧ m = nameOut t.type t.name ∨ p ≠ [] ∧ nameOut t.type t.name = p ++ 47 :: m) →
      ∃ b, createHeader W ⟨some m, some (some (mode % 4096)), some (.int uid), some (.int gid), some (.int t.size), some (.int mtime), some t.chksum, some (some t.type), some t.linkname, some (some uname), some (some gname), some t.devmajor, some t.devminor, some mg, pr⟩ f e er = .ok b ∧ b.length = 512 ∧ ∃ (n : T) (ck : Int), (if t.type = [53] then bare n = bare t.name else n = t.name) ∧
        frombuf W b e er = .ok (⟨n, some (mode % 4096), some uid, some gid, t.size, .int mtime, ck, t.type, t.linkname, some uname, some gname, if isDevB t.type = true then t.devmajor else 0, if isDevB t.type = true then t.devminor else 0, 0, 0, [], none, none, none, none⟩ : TI F) := by
    intro m p f pr mg ef ep l8 mb fm fp h; subst ef ep
    obtain ⟨b, hb, lb, ck, hr⟩ := header_law (F := F) W e er f m t.linkname uname gname (pr.getD []) (mode % 4096) uid gid t.size mtime t.devmajor t.devminor (some t.chksum) t.type mg hC fm hl hu hg fp iu ig is im dv t1 l8 (fun c hc => (List.mem_append.1 hc).elim (tb c) (mb c)) t83
    have same : createHeader W ⟨some m, some (some (mode % 4096)), some (.int uid), some (.int gid), some (.int t.size), some (.int mtime), some t.chksum, some (some t.type), some t.linkname, some (some uname), some (some gname), some t.devmajor, some t.devminor, some mg, pr⟩ f e er = createHeader W ⟨some m, some (some (mode % 4096)), some (.int uid), some (.int gid), some (.int t.size), some (.int mtime), some t.chksum, some (some t.type), some t.linkname, some (some uname), some (some gname), some t.devmajor, some t.devminor, some mg, some (pr.getD [])⟩ f e er := by cases pr <;> rfl
    refine ⟨b, by rw [same, hb], lb, _, ck, nameOk m _ h, ?_⟩
    show frombuf' W b e er true = _; rw [hr true]; unfold readBack; dsimp only; rw [tr m _ h, m44]
  have ln : ∀ {s : T} {n : Nat}, TextFits (W.codec e er) s n → ∃ b, W.enc e er s = .ok b ∧ b.length ≤ n := fun ⟨b, a, _, c, _⟩ => ⟨b, a, c⟩
  obtain ⟨lb, l1, l2⟩ := ln hl
  rcases hn with hn | ⟨h0, b, p, m, a1, a2, a3, a4, a5, a6⟩
  · obtain ⟨nb, n1, n2⟩ := ln hn
    rcases hf with rfl | rfl
    · rw [ts.1 rfl]
      have := ((ustar_spec W e er ⟨some (nameOut t.type t.name), some (some (mode % 4096)), some (.int uid), some (.int gid), some (.int t.size), some (.int mtime), some t.chksum, some (some t.type), some t.linkname, some (some uname), some (some gname), some t.devmajor, some t.devminor, none, none⟩).2 _ rfl).2 lb l1 |>.2 l2 |>.2 _ rfl |>.2 nb n1 |>.1 n2
      rw [this]; dsimp only
      exact step _ [] 0 none _ rfl rfl rfl (by decide) hn (fits_empty hC hd) (.inl ⟨rfl, rfl⟩)
    · rw [ts.2.1 rfl]
      have := ((gnu_spec W e er ⟨some (nameOut t.type t.name), some (some (mode % 4096)), some (.int uid), some (.int gid), some (.int t.size), some (.int mtime), some t.chksum, some (some t.type), some t.linkname, some (some uname), some (some gname), some t.devmajor, some t.devminor, none, none⟩).2 _ rfl).2 lb l1 |>.2 [] (if_neg (by omega)) |>.2 _ rfl |>.2 nb n1 |>.2 [] (if_neg (by omega))
      rw [this]; dsimp only
      obtain ⟨b, hb, r⟩ := step _ [] 1 none [117, 115, 116, 97, 114, 32, 32, 0] rfl rfl rfl (by decide) hn (fits_empty hC hd) (.inl ⟨rfl, rfl⟩)
      exact ⟨b, by rw [hb]; rfl, r⟩
  · subst h0; rw [ts.1 rfl]
    have := ((ustar_spec W e er ⟨some (nameOut t.type t.name), some (some (mode % 4096)), some (.int uid), some (.int gid), some (.int t.size), some (.int mtime), some t.chksum, some (some t.type), some t.linkname, some (some uname), some (some gname), some t.devmajor, some t.devminor, none, none⟩).2 _ rfl).2 lb l1 |>.2 l2 |>.2 _ rfl |>.2 b a1 |>.2 a2 |>.2 p m a3
    rw [this]; dsimp only
    exact step m p 0 (some p) _ rfl rfl rfl (by decide) a5 a4 (.inr ⟨a6, ((split_law W _ e er).1 p m a3).1⟩)
end PyLean.TextLibs.Ta

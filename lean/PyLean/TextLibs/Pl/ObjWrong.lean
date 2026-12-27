import PyLean.TextLibs.Pl.ObjLaws

/-! Wrong bodies for the laws of Pl/ObjLaws.lean -/

namespace PyLean.TextLibs.Pl.Obj

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (raise tryX cs bind_run pure_run raise_run)
open PyLean.TextLibs.Pl.Text (cut sepOf)

/-- One outside: `lower` for ASCII, the sum as the hash, a text as its own repr -/
def E0 : Env := { nt := false, low := List.map fun c => if 65 ≤ c ∧ c ≤ 90 then c + 32 else c, hash := fun t => (t.foldl (fun (a c : Nat) => a * 31 + c) 7 : Nat), rep := id }
/-- Paths made of one text each -/
def S0 (w : Bool) (l : List String) : PS := { heap := l.map fun t => { w, raw := some [cs t] } }
theorem is0 {w : Bool} {l : List String} {i : Nat} {t : String} (h : l[i]? = some t) : Is E0 (S0 w l) w i [cs t] :=
  ⟨{ w, raw := some [cs t] }, by unfold S0; simp [h], ⟨rfl, rfl, nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩⟩
/-- What a program gives, as texts; none for an exception -/
def look (m : PM Ob) (s : PS) : Option (List T) := match (m s).1 with
  | .ok (.str t) => some [t]
  | .ok (.lst l) | .ok (.tup l) => some (strs l)
  | .ok (.bool b) => some [[if b then 1 else 0]]
  | .ok (.int n) => some [[n.toNat]]
  | .ok _ => some []
  | .error _ => none
theorem Val.look {m : PM Ob} {s : PS} {v : Ob} (h : Val E0 m s v) : look m s = look (pure v) s := by obtain ⟨a, s1, e, _, rfl⟩ := h; unfold Obj.look; rw [e]; rfl
theorem Same.look {a b : PM Ob} {s : PS} (h : Same E0 s a b) : Obj.look a s = Obj.look b s := by obtain ⟨v, h1, h2⟩ := h; rw [h1.look, h2.look]
theorem Works.look {m : PM Ob} {s : PS} : Works s m ↔ (Obj.look m s).isSome = true := by
  unfold Obj.look; constructor
  · rintro ⟨a, s1, e⟩; rw [e]; cases a <;> rfl
  · intro h; rcases e : m s with ⟨_ | a, s1⟩
    · rw [e] at h; cases h
    · exact ⟨a, s1, e⟩
theorem Refuses.look {m : PM Ob} {s : PS} (h : Refuses E0 s m) : Obj.look m s = none := by obtain ⟨t, s1, e, _⟩ := h; unfold Obj.look; rw [e]
def W0 := world E0 12
theorem le12 : 12 ≤ 12 := Nat.le_refl _
theorem v0 {m : PM Ob} {s s1 : PS} {v : Ob} (h : m s = (.ok v, s1)) (l : Le E0 s s1) : Val E0 m s v := ⟨v, s1, h, l, rfl⟩

/-! ### The text -/

/-- `_from_parsed_parts` with these parts, whatever they are -/
def built (W : World PS Ob) (p d r : Ob) (t : List T) : PM Ob := W.call "_._from_parsed_parts(_, _, _)" [p, d, r, .lst (ofT t)]
/-- The names, joined, without drive and root -/
def namesOnly : B1 := fun W p => do W.call "_.join(_)" [← W.attr "sep" (← W.attr "parser" p), ← W.attr "_tail" p]
/-- `with_name` without a look at the new name -/
def noCheck : B2 := fun W (p, t) => do built W p (← W.attr "drive" p) (← W.attr "root" p) ((strs (← W.items (← W.attr "_tail" p))).dropLast ++ [textOf t])
/-- The parent with the drive as a part of the root -/
def driveInRoot : B1 := fun W p => do built W p (.str []) (← W.attr "anchor" p) (strs (← W.items (← W.attr "_tail" p))).dropLast
/-- `with_suffix` that puts the suffix after the name as another name -/
def suffixName : B2 := fun W (p, t) => do built W p (← W.attr "drive" p) (← W.attr "root" p) [textOf (← W.attr "name" p) ++ [92] ++ textOf t]
theorem roundB_wrong1 : ¬LawRoundB namesOnly driveB rootB tailB parent withName withStem withSuffix relativeTo := fun h => by
  have := ((h E0 12 (S0 false ["/a"]) false 0 _ le12 (is0 rfl)).1 rootB (by simp)).look; revert this; decide +kernel
theorem roundB_wrong2 : ¬LawRoundB pureStr driveB rootB tailB parent noCheck withStem withSuffix relativeTo := fun h => by
  have := ((h E0 12 (S0 false ["/a"]) false 0 _ le12 (is0 rfl)).2.2.1 (cs "b/c") (Works.look.2 (by decide +kernel)) tailB (by simp)).look; revert this; decide +kernel
theorem roundB_wrong3 : ¬LawRoundB pureStr driveB rootB tailB driveInRoot withName withStem withSuffix relativeTo := fun h => by
  have := ((h E0 12 (S0 true ["c:/a"]) true 0 _ le12 (is0 rfl)).2.1 driveB (by simp)).look; revert this; decide +kernel

/-! ### The parent and the name, joining -/

theorem Val.to {m : PM Ob} {s : PS} {a : T} (h : Val E0 m s (.str a)) (b : T) (e : a = b) : Val E0 m s (.str b) := e ▸ h
def selfB : B1 := fun _ p => pure p
/-- '/a/b.c' and the paths beside it -/
def SA : PS := S0 false ["/a/b.c", "x"]
theorem nameA : Val E0 (name W0 (.path false 0)) SA (.str (cs "b.c")) := (name_run (deep le12) (is0 rfl)).to _ (by decide +kernel)
theorem parentB_wrong1 : ¬LawParentB selfB name truediv pureEq := fun h => by
  have := (h E0 12 SA 0 _ _ le12 (is0 rfl) nameA (by decide)).2.look; revert this; decide +kernel
theorem parentB_wrong2 : ¬LawParentB parent stem truediv pureEq := fun h => by
  have := (h E0 12 SA 0 _ _ le12 (is0 rfl) ((stem_run (deep le12) (is0 rfl)).to (cs "b") (by decide +kernel)) (by decide)).2.look; revert this; decide +kernel
/-- `p / q` with the texts in the other order -/
theorem parentB_wrong3 : ¬LawParentB parent name (fun W (a, b) => rtruediv W (a, b)) pureEq := fun h => by
  have := (h E0 12 SA 0 _ _ le12 (is0 rfl) nameA (by decide)).2.look; revert this; decide +kernel
theorem parentB_wrong4 : ¬LawParentB parent name truediv (fun W (a, b) => do return .bool (W.same a b)) := fun h => by
  have := (h E0 12 SA 0 _ _ le12 (is0 rfl) nameA (by decide)).2.look; revert this; decide +kernel
/-- `joinpath` that takes the first argument only: right for one -/
def SR : PS := S0 false ["/a", "/b", "c"]
theorem rootR {i : Nat} {t : String} {x : T} (h : ["/a", "/b", "c"][i]? = some t) (e : (pts false [cs t]).2.1 = x) : Val E0 (rootB W0 (.path false i)) SR (.str x) := (root_run (deep le12) (is0 h)).of (by rw [e])
theorem tailR {i : Nat} {t : String} {x : List T} (h : ["/a", "/b", "c"][i]? = some t) (e : (pts false [cs t]).2.2 = x) : Val E0 (tailB W0 (.path false i)) SR (.lst (ofT x)) := (tail_run (deep le12) (is0 h)).of (by rw [e])
/-- The names of the other path come after those of the path even if that has a root. -/
def joinNames : B2 := fun W (p, q) => do built W p (← W.attr "drive" p) (← W.attr "root" p) (strs (← W.items (← W.attr "_tail" p)) ++ strs (← W.items (← W.attr "_tail" q)))
theorem joinB_wrong1 : ¬LawJoinB joinpath joinNames rtruediv rootB tailB := fun h => by
  have := (h E0 12 SR 0 1 _ _ le12 (is0 rfl) (is0 rfl) (joinNames W0 (.path false 0, .path false 1)) (by simp [W0]) [47] [47] [[97]] [[98]] (rootR rfl (by decide +kernel)) (rootR rfl (by decide +kernel)) (tailR rfl (by decide +kernel)) (tailR rfl (by decide +kernel))).2.look
  revert this; decide +kernel
theorem joinB_wrong2 : ¬LawJoinB joinpath truediv truediv rootB tailB := fun h => by
  have := (h E0 12 SR 0 2 _ _ le12 (is0 rfl) (is0 rfl) (truediv W0 (.path false 2, .path false 0)) (by simp [W0]) [47] [] [[97]] [[99]] (rootR rfl (by decide +kernel)) (rootR rfl (by decide +kernel)) (tailR rfl (by decide +kernel)) (tailR rfl (by decide +kernel))).2.look
  revert this; decide +kernel
theorem joinB_wrong3 : ¬LawJoinB (fun W (p, _) => withSegments W (p, [p])) truediv rtruediv rootB tailB := fun h => by
  have := (h E0 12 SR 0 2 _ _ le12 (is0 rfl) (is0 rfl) (withSegments W0 (.path false 0, [.path false 0])) (by simp [W0]) [47] [] [[97]] [[99]] (rootR rfl (by decide +kernel)) (rootR rfl (by decide +kernel)) (tailR rfl (by decide +kernel)) (tailR rfl (by decide +kernel))).2.look
  revert this; decide +kernel

/-! ### The name -/

theorem nameB_wrong1 : ¬LawNameB name parent noCheck pureEq := fun h => by
  have := (h E0 12 SA false 0 _ _ (cs "b/c") le12 (is0 rfl) nameA).look; revert this; decide +kernel
theorem nameB_wrong2 : ¬LawNameB name parent withStem pureEq := fun h => by
  have := (h E0 12 SA false 0 _ _ (cs "z") le12 (is0 rfl) nameA).1.look; revert this; decide +kernel
/-- '/' in a new name is refused on POSIX only. -/
theorem nameB_wrong3 : ¬LawNameB name parent (fun W (p, t) => do if (← W.test "_ in _" [← W.attr "sep" (← W.attr "parser" p), t]) = true then raise (.exc "ValueError" [.str []]) else noCheck W (p, t)) pureEq := fun h => by
  have := (h E0 12 (S0 true ["a"]) true 0 _ _ (cs "b/c") le12 (is0 rfl) ((name_run (deep le12) (is0 rfl)).to (cs "a") (by decide +kernel))).look; revert this; decide +kernel
/-- A path without a name gets one. -/
theorem nameB_wrong4 : ¬LawNameB name parent (fun W (p, t) => do if (textOf t).isEmpty || textOf t == [46] || (textOf t).contains 47 then raise (.exc "ValueError" [.str []]) else noCheck W (p, t)) pureEq := fun h => by
  have := (h E0 12 (S0 false ["/"]) false 0 _ _ (cs "b") le12 (is0 rfl) ((name_run (deep le12) (is0 rfl)).to [] (by decide +kernel))).look; revert this; decide +kernel

/-! ### Parts, stem and suffix -/

theorem wrongEq {i j : Nat} {t t' : String} {l : List String} (h : l[i]? = some t) (h' : l[j]? = some t') (e : (pts false [cs t] = pts false [cs t'])) : Val E0 (pureEq W0 (.path false i, .path false j)) (S0 false l) (.bool true) :=
  (pureEq_px (deep le12) (is0 h) (is0 h')).of (by rw [decide_eq_true e])
theorem partsB_wrong1 : ¬LawPartsB tailB pureEq := fun h => by
  have := ((h E0 12 (S0 false ["/a", "a"]) 0 1 _ _ le12 (is0 rfl) (is0 rfl)).1 ((Same.iff (tail_run (deep le12) (is0 rfl)) (tail_run (deep le12) (is0 rfl))).2 (congrArg (fun l => Ob.lst (ofT l)) (by decide +kernel)))).look; revert this; decide +kernel
theorem partsB_wrong2 : ¬LawPartsB (fun W p => do return .tup [← W.attr "root" p, ← W.attr "name" p]) pureEq := fun h => by
  have H : ∀ i t, ["b/a", "a"][i]? = some t → Text.nameOf (pts false [cs t]) = [97] → (pts false [cs t]).2.1 = [] → Val E0 (do return Ob.tup [← W0.attr "root" (.path false i), ← W0.attr "name" (.path false i)] : PM Ob) (S0 false ["b/a", "a"]) (.tup [.str [], .str [97]]) := fun i t e a b =>
    vb (a_root (deep le12) (is0 e)) fun s1 l1 => vb (a_name (deep le12) ((is0 e).le l1)) fun _ _ => by rw [a, b]; exact val_pure _
  have := ((h E0 12 (S0 false ["b/a", "a"]) 0 1 _ _ le12 (is0 rfl) (is0 rfl)).1 ⟨_, H 0 _ rfl (by decide +kernel) (by decide +kernel), H 1 _ rfl (by decide +kernel) (by decide +kernel)⟩).look; revert this; decide +kernel
/-- The texts from which the path was made -/
theorem partsB_wrong3 : ¬LawPartsB (fun W p => W.attr "_raw_paths" p) pureEq := fun h => by
  have := ((h E0 12 (S0 false ["a//b", "a/b"]) 0 1 _ _ le12 (is0 rfl) (is0 rfl)).2 (wrongEq rfl rfl (by decide +kernel))).look; revert this; decide +kernel
theorem stemA : Val E0 (stem W0 (.path false 0)) SA (.str (cs "b")) := (stem_run (deep le12) (is0 rfl)).to _ (by decide +kernel)
theorem suffixB_wrong1 : ¬LawSuffixB name stem suffix parent (fun W (p, t) => do withName W (p, .str (textOf (← W.attr "name" p) ++ textOf t))) pureEq := fun h => by
  have := ((h E0 12 SA false 0 _ _ le12 (is0 rfl) stemA).2 rfl (by decide +kernel) [120] (by decide) (by decide)).2.1.look; revert this; decide +kernel
theorem suffixB_wrong2 : ¬LawSuffixB name stem suffix parent withName pureEq := fun h => by
  have := ((h E0 12 SA false 0 _ _ le12 (is0 rfl) stemA).2 rfl (by decide +kernel) [120] (by decide) (by decide)).2.1.look; revert this; decide +kernel
theorem suffixB_wrong3 : ¬LawSuffixB name stem (fun W p => do return .str (textOf (← suffix W p)).tail) parent withSuffix pureEq := fun h => by
  have := ((h E0 12 SA false 0 _ _ le12 (is0 rfl) stemA).2 rfl (by decide +kernel) [120] (by decide) (by decide)).1.look; revert this; decide +kernel

/-! ### Order -/

/-- 'A' and 'a' on Windows -/
def SO : PS := S0 true ["A", "a"]
theorem orderB_wrong1 : ¬LawOrderB (fun W (a, b) => do return .bool (textOf (← W.call "str(_)" [a]) == textOf (← W.call "str(_)" [b]))) (fun c W => order W c) pureHash pureStr := fun h => by
  obtain ⟨a, b, c, ha, hb, hc, d, _⟩ := h E0 12 SO true 0 1 _ _ le12 (is0 rfl) (is0 rfl)
  have e1 : [[cond a 1 0]] = [[0]] := by have := ha.look; revert this; cases a <;> decide +kernel
  have e2 : [[cond b 1 0]] = [[0]] := by have := hb.look; revert this; cases b <;> decide +kernel
  have e3 : [[cond c 1 0]] = [[0]] := by have := hc.look; revert this; cases c <;> decide +kernel
  revert d e1 e2 e3; cases a <;> cases b <;> cases c <;> decide
theorem orderB_wrong2 : ¬LawOrderB pureEq (fun c W => order W c) (fun W p => do W.call "hash(_)" [← W.call "str(_)" [p]]) pureStr := fun h => by
  obtain ⟨a, b, c, ha, hb, hc, d, _, _, _, _, k, _⟩ := h E0 12 SO true 0 1 _ _ le12 (is0 rfl) (is0 rfl)
  have : b = true := by have := hb.look; revert this; cases b <;> decide +kernel
  have := (k this).look; revert this; decide +kernel
/-- The names from the end, as `PurePath.name` orders them -/
theorem orderB_wrong3 : ¬LawOrderB pureEq (fun c W (a, b) => do W.call c [.lst [← W.attr "name" a], .lst [← W.attr "name" b]]) pureHash pureStr := fun h => by
  obtain ⟨a, b, c, ha, hb, hc, d, _⟩ := h E0 12 (S0 false ["x/a", "y/a"]) false 0 1 _ _ le12 (is0 rfl) (is0 rfl)
  have e1 : [[cond a 1 0]] = [[0]] := by have := ha.look; revert this; cases a <;> decide +kernel
  have e2 : [[cond b 1 0]] = [[0]] := by have := hb.look; revert this; cases b <;> decide +kernel
  have e3 : [[cond c 1 0]] = [[0]] := by have := hc.look; revert this; cases c <;> decide +kernel
  revert d e1 e2 e3; cases a <;> cases b <;> cases c <;> decide

/-! ### `relative_to` -/

/-- A path is below another just if the text begins with the text of that. -/
def textStarts : B2 := fun W (p, q) => do W.call "_.startswith(_)" [← W.call "str(_)" [p], ← W.call "str(_)" [q]]
theorem boolOf {m : PM Ob} {b c : Bool} {s : PS} (h : Val E0 m s (.bool b)) (e : look m s = some [[if c then 1 else 0]]) : b = c := by rw [h.look] at e; cases b <;> cases c <;> first | rfl | cases e
theorem relativeB_wrong1 : ¬LawRelativeB relativeTo textStarts := fun h => by
  obtain ⟨b, hb, k⟩ := h E0 12 9 (S0 false ["/ab", "/a"]) false 0 1 _ _ _ le12 (is0 rfl) (is0 rfl) (tail_run (deep le12) (is0 rfl)) (by decide +kernel)
  have := boolOf (c := true) hb (by decide +kernel); subst this
  have := Works.look.1 k; revert this; decide +kernel
theorem relativeB_wrong2 : ¬LawRelativeB (fun W n (p, q, _) => relativeTo W n (p, q, some (.bool true))) isRelativeTo := fun h => by
  obtain ⟨b, hb, k⟩ := h E0 12 9 (S0 false ["/ab", "/a"]) false 0 1 _ _ _ le12 (is0 rfl) (is0 rfl) (tail_run (deep le12) (is0 rfl)) (by decide +kernel)
  have := boolOf (c := false) hb (by decide +kernel); subst this
  have := k.look; revert this; decide +kernel
/-- Only the parents count, not the path itself. -/
theorem relativeB_wrong3 : ¬LawRelativeB relativeTo (fun W (p, q) => do return .bool (← W.test "_ in _" [q, ← W.attr "parents" p])) := fun h => by
  obtain ⟨b, hb, k⟩ := h E0 12 9 (S0 false ["/a", "/a"]) false 0 1 _ _ _ le12 (is0 rfl) (is0 rfl) (tail_run (deep le12) (is0 rfl)) (by decide +kernel)
  have := boolOf (c := false) hb (by decide +kernel); subst this
  have := k.look; revert this; decide +kernel
/-- What the law of `walk_up` says of '/a/b' and '/a/c/d' or '/a/../c' -/
theorem walkCase {rel : World PS Ob → Nat → Ob × Ob × Option Ob → PM Ob} {isRel div eq : B2} (h : LawWalkB rel isRel div eq) (q : String) (lq : List T) (e : pts false [cs q] = ([], [47], lq)) (hk : lq.length + 1 < 9) :
    let s := S0 false ["/a/b", q]; let up := rel W0 9 (.path false 0, .path false 1, some (.bool true))
    if [47] = [47] ∧ dd ∉ lq.drop (Text.common [[97], [98]] lq) then
      Val E0 (do rootB W0 (← div W0 (.path false 1, ← up))) s (.str [47]) ∧ ∃ t, Val E0 (do tailB W0 (← div W0 (.path false 1, ← up))) s (.lst (ofT t)) ∧ Text.tidy t = Text.tidy [[97], [98]]
    else Refuses E0 s up :=
  (h E0 12 9 (S0 false ["/a/b", q]) 0 1 [cs "/a/b"] [cs q] [47] [47] [[97], [98]] lq le12 (is0 rfl) (is0 rfl) ((root_run (deep le12) (is0 rfl)).to _ (by decide +kernel)) ((root_run (deep le12) (is0 rfl)).to _ (by rw [e]))
    ((tail_run (deep le12) (is0 rfl)).of (congrArg (fun l => Ob.lst (ofT l)) (by decide +kernel))) ((tail_run (deep le12) (is0 rfl)).of (by rw [e])) hk).2.2
/-- One '..' too few -/
def fewer : World PS Ob → Nat → Ob × Ob × Option Ob → PM Ob := fun W n (p, q, up) => do relativeTo W n (p, ← W.attr "parent" q, up)
theorem walkB_wrong1 : ¬LawWalkB fewer isRelativeTo truediv pureEq := fun h => by
  have := id (walkCase h "/a/c/d" [[97], [99], [100]] (by decide +kernel) (by decide))
  rw [ite_eq_left (by decide +kernel)] at this
  obtain ⟨t, ht, e⟩ := this.2
  have L := ht.look
  have : t = [[97], [99], [100], [46, 46], [98]] := by
    have k : look (pure (.lst (ofT t))) (S0 false ["/a/b", "/a/c/d"]) = some t := by show some (strs (ofT t)) = _; rw [strs_ofT]
    rw [k] at L; have e : look (do tailB W0 (← truediv W0 (.path false 1, ← fewer W0 9 (.path false 0, .path false 1, some (.bool true))))) (S0 false ["/a/b", "/a/c/d"]) = some [[97], [99], [100], [46, 46], [98]] := by decide +kernel
    exact Option.some.inj (L.symm.trans e)
  subst this; revert e; decide +kernel
/-- '..' in the other path is not looked at: the names in common are found, and the rest counted. -/
def noDots : World PS Ob → Nat → Ob × Ob × Option Ob → PM Ob := fun W _ (p, q, _) => do
  let l := strs (← W.items (← W.attr "_tail" p)); let r := strs (← W.items (← W.attr "_tail" q))
  built W p (.str []) (.str []) (List.replicate (r.length - Text.common l r) dd ++ l.drop (Text.common l r))
theorem walkB_wrong2 : ¬LawWalkB noDots isRelativeTo truediv pureEq := fun h => by
  have := id (walkCase h "/a/../c" [[97], [46, 46], [99]] (by decide +kernel) (by decide))
  rw [ite_eq_right (by decide +kernel)] at this
  have := this.look; revert this; decide +kernel
/-- `walk_up` that is not looked at -/
theorem walkB_wrong3 : ¬LawWalkB (fun W n (p, q, _) => relativeTo W n (p, q, none)) isRelativeTo truediv pureEq := fun h => by
  have := id (walkCase h "/a/c/d" [[97], [99], [100]] (by decide +kernel) (by decide))
  rw [ite_eq_left (by decide +kernel)] at this
  have := this.1.look; revert this; decide +kernel
end PyLean.TextLibs.Pl.Obj

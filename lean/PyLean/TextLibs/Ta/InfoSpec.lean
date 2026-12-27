import PyLean.TextLibs.Ta.Info

/-!
What the filters and the small methods of `TarInfo` do.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Ta

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Wv (B low self_ set_ lift)
open PyLean.TextLibs.Sh (Only Go Ret Err run_iff tries_bind tries_pure tries_raise tries_ite tries_finally)

/-! ### The permissions -/

/-- What becomes of the permissions. Without `data` the bits of 0o755 that are set in it, and no other. With `data` for a file or a hard link (`file`): the owner may read and write; to run is allowed for each of the three who may in `m`, and only if the owner may; group and others may read if they may in `m`; nothing else. -/
def ModeIs (data file : Bool) (m r : Int) : Prop := ∃ n : Nat, r = n ∧ n < 512 ∧ ∀ i < 9, n.testBit i =
  let b := fun i => ((m.emod 512).toNat).testBit i
  if data = true ∧ file = true then (i = 8 || i = 7 || i = 6 && b 6 || (i = 3 || i = 0) && b 6 && b i || (i = 5 || i = 2) && b i)
  else (i != 4 && i != 1) && b i
def modeOf (data : Bool) (m : Int) : Int := if data = true then Zf.orI (if andI (andI m 0o755) 0o100 = 0 then andI (andI m 0o755) 0o7666 else andI m 0o755) 0o600 else andI m 0o755
theorem ModeIs.unique {d f : Bool} {m r r' : Int} (h : ModeIs d f m r) (h' : ModeIs d f m r') : r = r' := by
  obtain ⟨n, rfl, h1, h2⟩ := h; obtain ⟨n', rfl, h1', h2'⟩ := h'
  congr 1; apply Nat.eq_of_testBit_eq; intro i
  by_cases hi : i < 9
  · rw [h2 i hi, h2' i hi]
  · have a : (512 : Nat) ≤ 2 ^ i := by have := Nat.pow_le_pow_right (n := 2) (by omega) (Nat.le_of_not_lt hi); simpa using this
    rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]
def modeN (m : Nat) : Nat := (if (m &&& 0o755) &&& 0o100 = 0 then (m &&& 0o755) &&& 0o7666 else m &&& 0o755) ||| 0o600
theorem modeN_bits : ∀ m < 512, modeN m < 512 ∧ m &&& 0o755 < 512 ∧ ∀ i < 9, (modeN m).testBit i = (i = 8 || i = 7 || i = 6 && m.testBit 6 || (i = 3 || i = 0) && m.testBit 6 && m.testBit i || (i = 5 || i = 2) && m.testBit i) ∧
    (m &&& 0o755).testBit i = ((i != 4 && i != 1) && m.testBit i) := by decide +kernel
theorem and512 (x : Nat) : x &&& 0o755 = x % 512 &&& 0o755 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, Nat.testBit_and, show (512 : Nat) = 2 ^ 9 from rfl, Nat.testBit_mod_two_pow]
  by_cases h : i < 9
  · simp [h]
  · have a : (512 : Nat) ≤ 2 ^ i := by have := Nat.pow_le_pow_right (n := 2) (by omega) (Nat.le_of_not_lt h); simpa using this
    rw [Nat.testBit_lt_two_pow (x := 0o755) (by omega)]; simp
theorem andI_mod (m : Int) : andI m 0o755 = (((m.emod 512).toNat &&& 0o755 : Nat) : Int) := by
  unfold andI; rw [and512]
  have : (m.emod 4096).toNat % 512 = (m.emod 512).toNat := by
    have h1 : m.emod 4096 = m % 4096 := rfl
    have h2 : m.emod 512 = m % 512 := rfl
    rw [h1, h2]; omega
  rw [this]
theorem andI_nat (n : Nat) (k : Nat) (h : n < 4096) : andI (n : Int) k = ((n &&& k : Nat) : Int) := by
  unfold andI; have : ((n : Int).emod 4096).toNat = n := by have : (n : Int).emod 4096 = (n : Int) % 4096 := rfl; rw [this]; omega
  rw [this]
theorem modeOf_is (d f : Bool) (hf : d = true → f = true) (m : Int) : ModeIs d f m (modeOf d m) := by
  have hm : (m.emod 512).toNat < 512 := by have : m.emod 512 = m % 512 := rfl; rw [this]; omega
  obtain ⟨h1, h2, h3⟩ := modeN_bits _ hm
  cases d with
  | false => exact ⟨_, by unfold modeOf; rw [if_neg (by decide), andI_mod], h2, fun i hi => by simpa using (h3 i hi).2⟩
  | true =>
    cases hf rfl
    refine ⟨modeN (m.emod 512).toNat, ?_, h1, fun i hi => by simpa using (h3 i hi).1⟩
    unfold modeOf modeN; rw [if_pos rfl, andI_mod, andI_nat _ _ (by omega), andI_nat _ _ (by omega)]
    simp only [Int.natCast_eq_zero]
    split <;> rfl

/-! ### The attributes that a filter changes -/

section
variable {U F : Type} (W : PathW U F)
/-- The name that is used: without the `/` and separators at its start -/
def cut (n : T) : T := n.dropWhile fun c => c = 47 ∨ c = W.sep
/-- One of the parts of the name between the separators is `..`. -/
def Up (n : T) : Prop := ([46, 46] : T) ∈ (n.map fun c => if c = W.sep then 47 else c).splitOn 47
instance (n : T) : Decidable (Up W n) := inferInstanceAs (Decidable (_ ∈ _))
abbrev Res (α U : Type) := α → U → Prop
/-- The path of the archive is compared with that of the destination: the exception `e` with the path if it is not inside. -/
def InsideIs (h : Res PyExc U) (p dest : T) (e : T → FErr (TI F)) (s : U) (k : U → Prop) : Prop := Go h (W.realpath p) s fun t s => Go h (W.commonpath t dest) s fun c s => if c = dest then k s else h (fexc (e t)) s
/-- The new permissions, if they differ from the old. None stays. For data a directory and a symbolic link get None, and what is neither these nor a file or hard link is refused. -/
def PermIs (h : Res PyExc U) (t : TI F) (data : Bool) (s : U) (k : Option (Option Int) → Prop) : Prop := match t.mode with
  | none => k none
  | some m => if data = true ∧ ¬(isreg t = true ∨ islnk t = true) then (if isdir t = true ∨ issym t = true then k (some none) else h (fexc (specialErr t t.name)) s)
    else ∃ r, ModeIs data (isreg t || islnk t) m r ∧ k (if r = m then none else some (some r))
/-- For data and a link: a `linkname` with an absolute path is refused; `normpath` of it is the new one if it differs; it must lead to a place inside, seen from the directory of the member for a symbolic link, and from the destination for a hard link. -/
def LinkIs (h : Res PyExc U) (t : TI F) (dest name : T) (s : U) (k : Option T → U → Prop) : Prop :=
  Go h (W.isabs t.linkname) s fun a s => if a = true then h (fexc (absLinkErr t t.name)) s else Go h (W.normpath t.linkname) s fun n s =>
    let on := fun p s => InsideIs W h p dest (linkOutErr t t.name) s fun s => k (if n = t.linkname then none else some n) s
    if issym t = true then Go h (W.dirname (name.reverse.dropWhile fun c => c = 47 ∨ c = W.sep).reverse) s fun d s => Go h (W.join dest [d, n]) s on else Go h (W.join dest [n]) s on
/-- In this order: the real path of the destination; the name without separators at its start, which must not be absolute then; `normpath` of it only if a part is `..`; the place of the member, which must be inside; a link must not be the destination itself; the permissions; and for data the owner and the group, by number and name, None, and the link. Each attribute
is in the result only if it changes. -/
def AttrsIs (t : TI F) (dest : T) (data : Bool) (s : U) (k : Repl → U → Prop) (h : Res PyExc U) : Prop :=
  Go h (W.realpath dest) s fun dest s =>
    let n1 := cut W t.name
    Go h (W.isabs n1) s fun a s => if a = true then h (fexc (absPathErr t t.name)) s else
    let on := fun (n : T) (s : U) => Go h (W.join dest [n]) s fun p s => Go h (W.realpath p) s fun target s => Go h (W.commonpath target dest) s fun c s => if c = dest then
        let rest := fun (s : U) => PermIs h t data s fun mode =>
          let r : Repl := { name := if n1 = t.name ∧ n = n1 then none else some n, mode }
          if data = true then
            let r := { r with uid := if t.uid = none then none else some none, gid := if t.gid = none then none else some none, uname := if t.uname = none then none else some none, gname := if t.gname = none then none else some none }
            if islnk t = true ∨ issym t = true then LinkIs W h t dest n s fun l s => k { r with linkname := l } s else k r s
          else k r s
        if islnk t = true ∨ issym t = true then Go h (W.normpath n) s fun x s => if x = [46] then h (fexc (outsideErr t t.name target)) s else rest s else rest s
      else h (fexc (outsideErr t t.name target)) s
    if Up W n1 then Go h (W.normpath n1) s on else on n1 s
theorem lstrip_eq (n : T) : lstrip [47, W.sep] n = cut W n := by
  unfold lstrip cut; congr 1; funext c; simp [List.contains_iff_mem, List.elem_eq_mem]
theorem strip_eq (n : T) : leads W.sep n = decide (cut W n ≠ n) := by
  unfold leads
  cases n with
  | nil => simp [cut]
  | cons c r =>
    by_cases h : c = 47 ∨ c = W.sep
    · have : cut W (c :: r) ≠ c :: r := by
        intro e; have l := congrArg List.length e; unfold cut at l; rw [List.dropWhile_cons, if_pos (by simpa using h)] at l
        have := (List.dropWhile_suffix (l := r) fun c => decide (c = 47 ∨ c = W.sep)).length_le; rw [List.length_cons] at l; omega
      simp [h, this]
    · have : cut W (c :: r) = c :: r := by unfold cut; rw [List.dropWhile_cons, if_neg (by simpa using h)]
      simp [h, this]
theorem perm_iff {t : TI F} {data : Bool} {a : Repl} (ha : a.mode = none) {k : Repl → U → Prop} {h : Res PyExc U} {s : U} : Tries (permPart t data a s) k h ↔ PermIs h t data s fun x => k { a with mode := x } s := by
  unfold permPart
  unfold PermIs
  have ea : ({ a with mode := none } : Repl) = a := by cases a; simp at ha; simp [ha]
  cases t.mode with
  | none => simp only [tries_pure, ea]
  | some m =>
    dsimp only
    have one : ∀ {d f : Bool} (_ : d = true → f = true) {P : Int → Prop}, (∃ r, ModeIs d f m r ∧ P r) ↔ P (modeOf d m) := fun {_ _} hf {P} =>
      ⟨fun ⟨r, h1, h2⟩ => by rw [(modeOf_is _ _ hf m).unique h1]; exact h2, fun h => ⟨_, modeOf_is _ _ hf m, h⟩⟩
    have fin : ∀ r : Int, k (if some r ≠ some m then { a with mode := some (some r) } else a) s ↔ k { a with mode := if r = m then none else some (some r) } s := by
      intro r; by_cases e : r = m <;> simp [e, ea]
    cases data with
    | false =>
      simp only [Bool.false_eq_true, false_and, if_false, tries_bind, tries_pure]
      rw [one (by simp)]; exact fin _
    | true =>
      by_cases hr : isreg t = true ∨ islnk t = true
      · have : (isreg t || islnk t) = true := by simpa using hr
        simp only [hr, not_true, and_false, if_true, if_false, tries_bind, tries_pure, this]
        rw [one (fun _ => rfl)]; exact fin _
      · by_cases hd : isdir t = true ∨ issym t = true
        · simp [hr, hd, tries_bind, tries_pure]
        · simp [hr, hd, tries_bind, tries_raise]
theorem rstrip_eq (n : T) : rstrip [47, W.sep] n = (n.reverse.dropWhile fun c => c = 47 ∨ c = W.sep).reverse := by
  unfold rstrip; congr 2; funext c; simp [List.contains_iff_mem, List.elem_eq_mem]
theorem link_iff {t : TI F} {dest name : T} {a : Repl} (ha : a.linkname = none) {k : Repl → U → Prop} {h : Res PyExc U} {s : U} : Tries (linkPart W t dest name a s) k h ↔ LinkIs W h t dest name s fun l s => k { a with linkname := l } s := by
  have ea : ({ a with linkname := none } : Repl) = a := by cases a; simp at ha; simp [ha]
  unfold linkPart LinkIs InsideIs; rw [rstrip_eq]
  simp only [tries_bind, Go]; refine tries_congr (fun x s => ?_) fun _ _ => Iff.rfl
  simp only [tries_ite, tries_raise]; refine ite_iff Iff.rfl ?_
  simp only [tries_bind]; refine tries_congr (fun n s => ?_) fun _ _ => Iff.rfl
  have e : (if n ≠ t.linkname then { a with linkname := some n } else a) = { a with linkname := if n = t.linkname then none else some n } := by
    by_cases c : n = t.linkname <;> simp [c, ea]
  simp only [tries_ite, tries_bind, e, tries_pure, tries_raise, ne_eq, ite_not]
theorem owner_eq (t : TI F) {a : Repl} (h : a.uid = none ∧ a.gid = none ∧ a.uname = none ∧ a.gname = none) : ownerPart t a = { a with uid := if t.uid = none then none else some none, gid := if t.gid = none then none else some none, uname := if t.uname = none then none else some none, gname := if t.gname = none then none else some none } := by
  obtain ⟨h1, h2, h3, h4⟩ := h; cases a; simp at h1 h2 h3 h4; subst h1 h2 h3 h4
  unfold ownerPart
  by_cases c1 : t.uid = none <;> by_cases c2 : t.gid = none <;> by_cases c3 : t.uname = none <;> by_cases c4 : t.gname = none <;> simp [c1, c2, c3, c4]
def TargetIs (t : TI F) (dest : T) (data : Bool) (nm : Option T) (n : T) (s : U) (k : Repl → U → Prop) (h : Res PyExc U) : Prop := Go h (W.join dest [n]) s fun p s => Go h (W.realpath p) s fun target s => Go h (W.commonpath target dest) s fun c s => if c = dest then
        let rest := fun (s : U) => PermIs h t data s fun mode =>
          let r : Repl := { name := nm, mode }
          if data = true then
            let r := { r with uid := if t.uid = none then none else some none, gid := if t.gid = none then none else some none, uname := if t.uname = none then none else some none, gname := if t.gname = none then none else some none }
            if islnk t = true ∨ issym t = true then LinkIs W h t dest n s fun l s => k { r with linkname := l } s else k r s
          else k r s
        if islnk t = true ∨ issym t = true then Go h (W.normpath n) s fun x s => if x = [46] then h (fexc (outsideErr t t.name target)) s else rest s else rest s
      else h (fexc (outsideErr t t.name target)) s
theorem target_iff {t : TI F} {dest n : T} {data : Bool} {nm : Option T} {k : Repl → U → Prop} {h : Res PyExc U} {s : U} : Tries (fromTarget W t data dest n { name := nm } s) k h ↔ TargetIs W t dest data nm n s k h := by
  unfold fromTarget TargetIs
  simp only [tries_bind, Go]; refine tries_congr (fun p s => ?_) fun _ _ => Iff.rfl
  refine tries_congr (fun target s => ?_) fun _ _ => Iff.rfl
  refine tries_congr (fun c s => ?_) fun _ _ => Iff.rfl
  simp only [tries_ite, tries_raise, ne_eq, ite_not]; refine ite_iff ?_ Iff.rfl
  have tail : ∀ s, Tries ((do
      let a ← permPart t data { name := nm }
      if data = true then (if islnk t = true ∨ issym t = true then linkPart W t dest n (ownerPart t a) else pure (ownerPart t a)) else pure a : M U Repl) s) k h ↔ PermIs h t data s fun mode =>
          let r : Repl := { name := nm, mode }
          if data = true then
            let r := { r with uid := if t.uid = none then none else some none, gid := if t.gid = none then none else some none, uname := if t.uname = none then none else some none, gname := if t.gname = none then none else some none }
            if islnk t = true ∨ issym t = true then LinkIs W h t dest n s fun l s => k { r with linkname := l } s else k r s
          else k r s := by
    intro s; rw [tries_bind, perm_iff rfl]; unfold PermIs
    have go : ∀ x : Option (Option Int), Tries ((if data = true then (if islnk t = true ∨ issym t = true then linkPart W t dest n (ownerPart t { name := nm, mode := x }) else pure (ownerPart t { name := nm, mode := x })) else pure { name := nm, mode := x } : M U Repl) s) k h ↔
        (let r : Repl := { name := nm, mode := x }
          if data = true then
            let r := { r with uid := if t.uid = none then none else some none, gid := if t.gid = none then none else some none, uname := if t.uname = none then none else some none, gname := if t.gname = none then none else some none }
            if islnk t = true ∨ issym t = true then LinkIs W h t dest n s fun l s => k { r with linkname := l } s else k r s
          else k r s) := by
      intro x; simp only [tries_ite, tries_pure]
      rw [owner_eq t ⟨rfl, rfl, rfl, rfl⟩, link_iff W rfl]
    simp only [go]
  rw [tries_bind]
  by_cases hl : islnk t = true ∨ issym t = true
  · simp only [hl, if_true, tries_bind, tries_pure]
    refine tries_congr (fun x s => ?_) fun _ _ => Iff.rfl
    simp only [decide_eq_true_eq, tries_ite, tries_raise]; refine ite_iff Iff.rfl ?_
    have := tail s; simp only [hl, if_true] at this; exact this
  · simp only [hl, if_false, tries_pure, Bool.false_eq_true]
    have := tail s; simp only [hl, if_false] at this; exact this
theorem attrs_iff {t : TI F} {dest : T} {data : Bool} {s : U} {k : Repl → U → Prop} {h : Res PyExc U} : AttrsIs W t dest data s k h ↔ Tries (filteredAttrs W t dest data s) k h := by
  unfold AttrsIs filteredAttrs; dsimp only
  rw [strip_eq, tries_bind]; refine tries_congr (fun dest s => ?_) fun _ _ => Iff.rfl
  have e1 : (if decide (cut W t.name ≠ t.name) = true then lstrip [47, W.sep] (getPath t) else t.name) = cut W t.name := by
    rw [lstrip_eq]; unfold getPath; by_cases c : cut W t.name = t.name <;> simp [c]
  have e2 : (if decide (cut W t.name ≠ t.name) = true then ({ name := some (cut W t.name) } : Repl) else {}) = { name := if cut W t.name = t.name then none else some (cut W t.name) } := by
    by_cases c : cut W t.name = t.name <;> simp [c]
  simp only [e1, e2, tries_bind, Go]; refine tries_congr (fun a s => ?_) fun _ _ => Iff.rfl
  simp only [tries_ite, tries_raise]; refine ite_iff Iff.rfl (ite_iff ?_ ?_)
  · rw [tries_bind]; refine tries_congr (fun n s => ?_) fun _ _ => Iff.rfl
    have e3 : (if n ≠ cut W t.name then { ({ name := if cut W t.name = t.name then none else some (cut W t.name) } : Repl) with name := some n } else { name := if cut W t.name = t.name then none else some (cut W t.name) }) = { name := if cut W t.name = t.name ∧ n = cut W t.name then none else some n } := by
      by_cases c : cut W t.name = t.name <;> by_cases d : n = cut W t.name
      · simp [c, d]
      · rw [c] at d ⊢; simp [d]
      · simp [c, d]
      · simp [c, d]
    rw [e3]; exact (target_iff W).symm
  · refine Iff.trans ?_ (target_iff W).symm
    unfold TargetIs; simp only [and_true, Go]
theorem attrs_only : Only (fun (a : TI F × T × Bool) s R => AttrsIs W a.1 a.2.1 a.2.2 s (Ret R) (Err R)) fun a => filteredAttrs W a.1 a.2.1 a.2.2 := by
  intro a s R; rw [run_iff]; exact attrs_iff W

/-! ### `replace`, and what the filters give -/

/-- The attributes that are given are new; the others are those of the copy. -/
def Given (t : TI F) (a : Repl) : TI F := { t with name := a.name.getD t.name, mtime := a.mtime.getD t.mtime, mode := a.mode.getD t.mode, linkname := a.linkname.getD t.linkname, uid := a.uid.getD t.uid, gid := a.gid.getD t.gid, uname := a.uname.getD t.uname, gname := a.gname.getD t.gname }
def ReplaceIs (copy : Bool → TI F → M U (TI F)) (a : TI F × Repl × Bool) (s : U) (R : Sh.Res U PyExc (TI F)) : Prop := Go (Err R) (copy a.2.2 a.1) s fun r s => Ret R (Given r a.2.1) s
theorem replace_only (copy : Bool → TI F → M U (TI F)) : Only (ReplaceIs copy) fun a => tiReplace copy a.1 a.2.1 a.2.2 := by
  rintro ⟨t, a, d⟩ s R; rw [run_iff]; unfold ReplaceIs tiReplace; simp only [tries_bind, tries_pure, Go]
  refine tries_congr (fun r s => ?_) fun _ _ => Iff.rfl
  have : Given r a = _ := rfl
  rcases a with ⟨_ | _, _ | _, _ | _, _ | _, _ | _, _ | _, _ | _, _ | _⟩ <;> rfl
/-- The member itself if no attribute is to change; else `copy.copy` of it with the new attributes, another object (false) -/
def FilterIs (data : Bool) (a : TI F × T) (s : U) (R : Sh.Res U PyExc (Bool × TI F)) : Prop := AttrsIs W a.1 a.2 data s (fun r s => if r = {} then Ret R (true, a.1) s else Go (Err R) (W.copy false a.1) s fun t s => Ret R (false, Given t r) s) (Err R)
theorem filter_only (data : Bool) : Only (FilterIs W data) fun a => filterWith W data a.1 a.2 := by
  rintro ⟨t, dest⟩ s R; rw [run_iff]; unfold FilterIs filterWith; rw [tries_bind]
  have key : ∀ k : Repl → U → Prop, AttrsIs W t dest data s k (Err R) ↔ Tries (filteredAttrs W t dest data s) k (Err R) := fun k => attrs_iff W
  rw [key]; refine tries_congr (fun r s => ?_) fun _ _ => Iff.rfl
  simp only [ne_eq, ite_not, tries_ite, tries_pure, tries_bind]; refine ite_iff Iff.rfl ?_
  have h := fun R' => replace_only (U := U) W.copy (t, r, false) s R'
  unfold ReplaceIs at h; dsimp only [Go] at h ⊢
  rcases e : W.copy false t s with ⟨x | x, s1⟩
  · have : tiReplace W.copy t r false s = (.error x, s1) := ((h (.error x, s1)).1 (by rw [e, tries_error]; rfl)).symm
    rw [this, tries_error, tries_error]
  · have : tiReplace W.copy t r false s = (.ok (Given x r), s1) := ((h (.ok (Given x r), s1)).1 (by rw [e, tries_ok]; rfl)).symm
    rw [this, tries_ok, tries_ok]
end
end PyLean.TextLibs.Ta
